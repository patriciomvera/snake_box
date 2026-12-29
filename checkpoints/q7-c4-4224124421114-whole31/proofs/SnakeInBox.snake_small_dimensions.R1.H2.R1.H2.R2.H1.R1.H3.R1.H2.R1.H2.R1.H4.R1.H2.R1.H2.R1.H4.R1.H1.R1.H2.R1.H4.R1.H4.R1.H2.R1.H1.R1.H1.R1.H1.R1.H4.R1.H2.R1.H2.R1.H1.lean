import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154581) (lf 53332555735073) (lf 3539327)) (node (lf 5570453523) (lf 1646665) (lf 132507057873101) (lf 131951999451166)) (node (lf 102815008776331) (lf 53331750412361) (lf 8657969249) (lf 12483182650)) (node (lf 1333122667058085896) (lf 15101272265) (lf 3162439) (lf 1333122667058085896))) (node (node (lf 4765048839) (lf 11584834533905444192282) (lf 125359560868002) (lf 131951059927056)) (node (lf 30238650343447) (lf 1663051) (lf 16175177961) (lf 1876131)) (node (lf 120956816359564) (lf 132505178595473) (lf 3244303) (lf 16913031292)) (node (lf 6862972516324592599178) (lf 121510733373595) (lf 3490139) (lf 6862972516324592599178))) (node (node (lf 2885902347) (lf 4228341791) (lf 7584161895) (lf 128653061865496)) (node (lf 10330573015638421454868) (lf 8634004080183119200394) (lf 112434676543674628493180980) (lf 119858445107246)) (node (lf 18143888220177) (lf 1744981) (lf 3178789) (lf 138553095848026)) (node (lf 11745452199) (lf 68725987057693) (lf 3309933) (lf 11745452199))) (node (node (lf 5301985297) (lf 1679561) (lf 130307900137643) (lf 131951865233436)) (node (lf 50031738740763) (lf 1695823) (lf 139104664527069) (lf 1876022)) (node (lf 1482915) (lf 1777875) (lf 3506487) (lf 15704342630)) (node (lf 63225610002451) (lf 139103053717661) (lf 3449251) (lf 63225610002451)))) (node (node (node (lf 1597575) (lf 1396149973036613654) (lf 106390194929471084095471648) (lf 9663963152)) (node (lf 12013756563) (lf 7047094345) (lf 139104396091565) (lf 11678277678)) (node (lf 120409073868939) (lf 62128917192781) (lf 3227907) (lf 14631329882)) (node (lf 32438747488267) (lf 123709622395033) (lf 3195211) (lf 32438747488267))) (node (node (lf 13356032135) (lf 102816283967642) (lf 893029) (lf 86871619387416)) (node (lf 10256632912558071889926) (lf 58829979607051) (lf 64329148424243) (lf 15704809578)) (node (lf 2080595991) (lf 123709085524113) (lf 3375385) (lf 13825261646)) (node (lf 4094009387) (lf 120960977551514) (lf 3440993) (lf 4094009387))) (node (node (lf 11476885643) (lf 581699) (lf 7047274537) (lf 86871887822876)) (node (lf 14563877013) (lf 7315497035) (lf 7852597337) (lf 11677777966)) (node (lf 10625756950164884652048) (lf 6241853525) (lf 3162411) (lf 131956428636256)) (node (lf 1974447) (lf 139103322218715) (lf 3441009) (lf 1974447))) (node (node (lf 5301854215) (lf 1876173) (lf 129758144315562) (lf 10940039198)) (node (lf 85232590957988797898440714) (lf 5302214727) (lf 16980476124) (lf 933942)) (node (lf 125356406571170) (lf 1728663) (lf 3473723) (lf 131957099724906)) (node (lf 102816485367955) (lf 9298167940976811278492) (lf 3219847) (lf 102816485367955)))) (node (node (node (lf 1335443) (lf 1531963) (lf 123709823844560) (lf 102264245534736)) (node (lf 10182981059645284720658) (lf 14027399367) (lf 9298226494919463764140) (lf 12483584058)) (node (lf 8043618172539877081226) (lf 123709085573325) (lf 3350935) (lf 835651)) (node (lf 90068884478223274941366282) (lf 51133398212635) (lf 3490127) (lf 90068884478223274941366282))) (node (node (lf 110511187370119) (lf 33539064438813) (lf 1941733) (lf 10200989720)) (node (lf 10671562903) (lf 120410416455883) (lf 1666395641519685682) (lf 1335410)) (node (lf 1302678) (lf 1728595) (lf 3293467) (lf 138552290541646)) (node (lf 1417387) (lf 53332555817037) (lf 3309923) (lf 1417387))) (node (node (lf 95118293082253) (lf 1630403) (lf 15638233288) (lf 102265050841116)) (node (lf 50029859676187) (lf 14027432139) (lf 206716776808536) (lf 138550143057966)) (node (lf 417827) (lf 7852433429) (lf 3440943) (lf 1876070)) (node (lf 1974417) (lf 139103053766861) (lf 3359091) (lf 1974417))) (node (node (lf 114358941221000) (lf 56630151012359) (lf 62129722712109) (lf 13087522846)) (node (lf 120407194837147) (lf 114363102478534) (lf 1056831) (lf 113262180548666)) (node (lf 56628540153895) (lf 6510288981) (lf 3350935) (lf 138554572243056)) (node (lf 1482805) (lf 6510338127) (lf 3473789) (lf 1482805)))) (node (node (node (lf 2617319431) (lf 32439015923739) (lf 1859683) (lf 123154966773776)) (node (lf 954862087519248530) (lf 14564335817) (lf 13577380161132188991568) (lf 13825761358)) (node (lf 121506572230797) (lf 132505178595529) (lf 3514795) (lf 16107044931)) (node (lf 102816082649227) (lf 12765570287955624935450) (lf 3342675) (lf 102816082649227))) (node (node (lf 1138699) (lf 68723570745373) (lf 1612345848116297766) (lf 119856968712216)) (node (lf 711652314142883974) (lf 120410416439435) (lf 7852679253) (lf 102266258800686)) (node (lf 53328528793629) (lf 12470512450370236071954) (lf 3440927) (lf 14630568026)) (node (lf 15906218125) (lf 68725987057749) (lf 3457383) (lf 15906218125))) (node (node (lf 2080514059) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 123155772080156)) (node (lf 32437673615379) (lf 15906513101) (lf 14020102025498824900700) (lf 13825065014)) (node (lf 1466531) (lf 14832836821) (lf 3359031) (lf 16108003440)) (node (lf 63225610018867) (lf 123709890928797) (lf 3252619) (lf 63225610018867))) (node (node (lf 3422740499) (lf 113812943986823) (lf 68727060930605) (lf 10604027934)) (node (lf 120407060603019) (lf 13893189830) (lf 8658067569) (lf 15369453626)) (node (lf 56628540137479) (lf 6510288921) (lf 3227973) (lf 56628540137479)) (node (lf 1482931) (lf 6375989279) (lf 3408255) (lf 1482931))))) (node (node (node (node (lf 1138823) (lf 30239992635415) (lf 53332287299617) (lf 83572547584016)) (node (lf 10403094675) (lf 5973286983) (lf 139104127639757) (lf 10604134430)) (node (lf 120407194820747) (lf 62128917192783) (lf 3162371) (lf 138550948364346)) (node (lf 1400875) (lf 15101272217) (lf 3211591) (lf 1400875))) (node (node (lf 13355786375) (lf 12550815914) (lf 1876069) (lf 9664610320)) (node (lf 30238247673863) (lf 50033081294923) (lf 16175177937) (lf 835619)) (node (lf 1302559) (lf 132506252353741) (lf 3178773) (lf 119860592590926)) (node (lf 8633859947400709554314) (lf 120410684874907) (lf 3244381) (lf 8633859947400709554314))) (node (node (lf 5033385995) (lf 4228309039) (lf 62129454243913) (lf 131951596797976)) (node (lf 10330573015638421454856) (lf 8634058123378647646346) (lf 139104664330421) (lf 123156980039726)) (node (lf 53328528777241) (lf 5973385299) (lf 3309861) (lf 15369764960)) (node (lf 11745444006) (lf 105181121517887267174711324) (lf 3285391) (lf 11745444006))) (node (node (lf 3154370571) (lf 1745097) (lf 129758144512202) (lf 10469916700)) (node (lf 50031738707987) (lf 44535523139655) (lf 139104597410012) (lf 835638)) (node (lf 1482925) (lf 1777863) (lf 3522871) (lf 16107044966)) (node (lf 63225878437907) (lf 139103053652125) (lf 3506553) (lf 63225878437907)))) (node (node (node (lf 1204363) (lf 11437260579116744491030) (lf 106390194929471083827036192) (lf 10939924496)) (node (lf 14161240211) (lf 5436416009) (lf 139104127393965) (lf 442403)) (node (lf 6862900449933387776138) (lf 62128917192777) (lf 3260675) (lf 15033983072)) (node (lf 58827831894059) (lf 1008925627771322520) (lf 3244363) (lf 58827831894059))) (node (node (lf 891803995751907463) (lf 102816283967642) (lf 958565) (lf 10200834072)) (node (lf 87421443301523) (lf 99739700883462732043010058) (lf 63228563054643) (lf 16107044899)) (node (lf 86441664369572614550798358) (lf 132506252353681) (lf 3490073) (lf 128656685744206)) (node (lf 3020251149) (lf 120410617757850) (lf 3490145) (lf 3020251149))) (node (node (lf 13624369291) (lf 614467) (lf 7584161865) (lf 10940022812)) (node (lf 972861642219094152) (lf 6241787981) (lf 1693423836420964440) (lf 128654538260526)) (node (lf 1335331) (lf 7852466261) (lf 3244331) (lf 15033319520)) (node (lf 16174669969) (lf 123709890977949) (lf 3457393) (lf 16174669969))) (node (node (lf 5301985311) (lf 1876181) (lf 129207784521898) (lf 95668115193886)) (node (lf 87421711769747) (lf 12322848423588720623686) (lf 139104597410012) (lf 16912449590)) (node (lf 1368103) (lf 1630359) (lf 3522875) (lf 15704408170)) (node (lf 837768498751226002) (lf 9298154428528259072156) (lf 3375485) (lf 837768498751226002)))) (node (node (node (lf 1597587) (lf 33539064487979) (lf 15101296856) (lf 13087408144)) (node (lf 10182981059645553156114) (lf 14564270279) (lf 9298240007367613317292) (lf 1597475)) (node (lf 1286173) (lf 132505178595533) (lf 3416479) (lf 1597542)) (node (lf 102816082665643) (lf 50033349713947) (lf 3244369) (lf 102816082665643))) (node (node (lf 109960827576454) (lf 68723570860077) (lf 2007269) (lf 102264782405656)) (node (lf 10268893319) (lf 129206509478091) (lf 1666395090623021106) (lf 16912449571)) (node (lf 10671571094) (lf 63228026200147) (lf 3375389) (lf 123159932829786)) (node (lf 15906218155) (lf 68725987057755) (lf 3342691) (lf 15906218155))) (node (node (lf 112711552966797) (lf 1663171) (lf 1925227) (lf 13087506460)) (node (lf 32437539397651) (lf 14832738507) (lf 2072701) (lf 12482723894)) (node (lf 811043) (lf 14564368595) (lf 3522863) (lf 15704342629)) (node (lf 131953073684624) (lf 121510733389981) (lf 3391859) (lf 131953073684624))) (node (node (lf 1204243) (lf 12027628456416746422278) (lf 68726792478797) (lf 113260301500446)) (node (lf 102814874558611) (lf 114363102478534) (lf 778303) (lf 119859250413626)) (node (lf 30239724199943) (lf 53332287332377) (lf 3547567) (lf 16912449650)) (node (lf 4094074931) (lf 6510338079) (lf 3539325) (lf 4094074931)))) (node (node (node (lf 188423) (lf 11584834534455804051498) (lf 63229100089443) (lf 15369109520)) (node (lf 1237015) (lf 14027399305) (lf 1657395039200706664) (lf 14630469667)) (node (lf 86321998758028) (lf 114912858284177) (lf 3547567) (lf 16107724912)) (node (lf 129205167055019) (lf 12765570287405265141786) (lf 3359067) (lf 129205167055019))) (node (node (lf 221195) (lf 11658900734476825231388) (lf 1612345848116068390) (lf 123155503644696)) (node (lf 1253401) (lf 129206509461643) (lf 7852679221) (lf 11677491246)) (node (lf 18144022437905) (lf 14698586323) (lf 3490079) (lf 128657491050586)) (node (lf 1433647) (lf 53332555767837) (lf 3359083) (lf 1433647))) (node (node (lf 3154255883) (lf 1646787) (lf 1630362445917470762) (lf 15369207836)) (node (lf 50029859659795) (lf 14027432077) (lf 14020102025498824900668) (lf 14630469686)) (node (lf 1859747) (lf 16443449557) (lf 3408183) (lf 933989)) (node (lf 63225878454323) (lf 139103322218701) (lf 3375481) (lf 63225878454323))) (node (node (lf 5570224147) (lf 13490512007) (lf 110016382146554406048989228) (lf 15369224222)) (node (lf 120409073885339) (lf 1712209) (lf 8658067553) (lf 12483084346)) (node (lf 11678310562) (lf 5973286937) (lf 3260741) (lf 11678310562)) (node (lf 16443154611) (lf 1843297) (lf 3441023) (lf 16443154611))))) (node (node (node (node (lf 1204359) (lf 1396149973036711974) (lf 106390194929471084095537232) (lf 85771570872336)) (node (lf 10403111059) (lf 7047028807) (lf 139104127639725) (lf 138549069316126)) (node (lf 120409073901723) (lf 53331750412305) (lf 3187075) (lf 13825065027)) (node (lf 32438747504683) (lf 14564270233) (lf 3342663) (lf 32438747504683))) (node (node (lf 11208417415) (lf 12550815898) (lf 827491) (lf 138548129792016)) (node (lf 30238650327059) (lf 58829979639883) (lf 132506990739664) (lf 1335398)) (node (lf 2214846491) (lf 123709085556881) (lf 3277077) (lf 123159127523406)) (node (lf 8633913990596238000266) (lf 120960977617098) (lf 3318163) (lf 8633913990596238000266))) (node (node (lf 5033517067) (lf 4228309023) (lf 62129454243881) (lf 10201481240)) (node (lf 10268893333) (lf 5436448843) (lf 138554908639412) (lf 11677769774)) (node (lf 53328528777233) (lf 6241820755) (lf 3326245) (lf 15033221216)) (node (lf 1433773) (lf 123709890978005) (lf 3375473) (lf 1433773))) (node (node (lf 5301854219) (lf 1876169) (lf 129758144512170) (lf 138548935098396)) (node (lf 50031738707979) (lf 5436465227) (lf 16980541676) (lf 15704342582)) (node (lf 1876141) (lf 1777815) (lf 3359035) (lf 933990)) (node (lf 92487031301390908245950482) (lf 9298167940976811344076) (lf 3539321) (lf 92487031301390908245950482)))) (node (node (node (lf 1335435) (lf 1482905) (lf 106390194929469984315408416) (lf 95667175669776)) (node (lf 14161436819) (lf 7047159881) (lf 9298240007368016167084) (lf 1335350)) (node (lf 8043492070650799079562) (lf 62128917192721) (lf 3293443) (lf 1876035)) (node (lf 58827831861259) (lf 1794139) (lf 3342667) (lf 58827831861259))) (node (node (lf 84122371432583) (lf 33539064504349) (lf 1876195) (lf 10939990040)) (node (lf 10268893331) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 16107462768)) (node (lf 10671571094) (lf 8855378520966094717072) (lf 3522841) (lf 131955220676686)) (node (lf 7315234859) (lf 1810525) (lf 3514795) (lf 7315234859))) (node (node (lf 13624500363) (lf 680003) (lf 7584161833) (lf 95667980976156)) (node (lf 1269787) (lf 7315529805) (lf 206716776906856) (lf 131953073193006)) (node (lf 319523) (lf 7852499029) (lf 3309867) (lf 138553498501216)) (node (lf 1417361) (lf 139103053766869) (lf 3482023) (lf 1417361))) (node (node (lf 9961593105863934033926) (lf 1026937276964864194) (lf 1941613) (lf 10603642910)) (node (lf 87421711769739) (lf 114912858300615) (lf 139104597410012) (lf 12482797626)) (node (lf 30239724216359) (lf 118761350283414) (lf 3178813) (lf 138554169589866)) (node (lf 102266662445218) (lf 9298167940976408625308) (lf 3391869) (lf 102266662445218)))) (node (node (node (lf 873787397950750854) (lf 33539064487963) (lf 15101296848) (lf 113259361976336)) (node (lf 86321931657363) (lf 15638012103) (lf 1974385) (lf 1597603)) (node (lf 85835946946058649289785356) (lf 114912858316945) (lf 3449251) (lf 15704342595)) (node (lf 96218878664843) (lf 12765570287955625001034) (lf 3162451) (lf 96218878664843))) (node (node (lf 109961364447366) (lf 68723570860061) (lf 57731273482311) (lf 13087473688)) (node (lf 10671546515) (lf 129207314784459) (lf 2007157) (lf 16912769148)) (node (lf 18144022470681) (lf 63228026183699) (lf 3359007) (lf 14630559834)) (node (lf 1417357) (lf 53332555816989) (lf 3359079) (lf 1417357))) (node (node (lf 918828891648401546) (lf 1728707) (lf 59930565173291) (lf 113260167282716)) (node (lf 32437539397643) (lf 15906480331) (lf 68727329366077) (lf 548918)) (node (lf 1368227) (lf 14832804051) (lf 3162419) (lf 15705350250)) (node (lf 1466419) (lf 139103053766813) (lf 3424627) (lf 1466419))) (node (node (lf 1812111379) (lf 12027736542807803314182) (lf 68726792478765) (lf 119857371365406)) (node (lf 120407060603027) (lf 13960339658) (lf 210015311609918) (lf 123157785346106)) (node (lf 56628540203047) (lf 6510288969) (lf 3178821) (lf 56628540203047)) (node (lf 7852171315) (lf 6376087631) (lf 3359103) (lf 7852171315)))) (node (node (node (lf 319495) (lf 11584834534455804051482) (lf 106993846205060452603936802) (lf 9664512016)) (node (lf 17044108140563) (lf 15638143177) (lf 1657395039200706640) (lf 14631067738)) (node (lf 120956816408724) (lf 132506252353743) (lf 3383707) (lf 933955)) (node (lf 129204361715851) (lf 121510733439179) (lf 3391835) (lf 129204361715851))) (node (node (lf 352267) (lf 4228341815) (lf 1612345298024710182) (lf 15369175064)) (node (lf 48930482233367) (lf 129207314768011) (lf 8389566549) (lf 13087653934)) (node (lf 53328528793625) (lf 14698569875) (lf 3522847) (lf 131956025983066)) (node (lf 3154468903) (lf 68725987057741) (lf 3391851) (lf 3154468903))) (node (node (lf 3154370577) (lf 1679555) (lf 1630362445917274154) (lf 10469818396)) (node (lf 32437673615371) (lf 15906611405) (lf 14020102025498824769596) (lf 15033172022)) (node (lf 10773348927599370633250) (lf 16443482325) (lf 3424567) (lf 1876082)) (node (lf 32439284424723) (lf 123709890863261) (lf 3408249) (lf 32439284424723))) (node (node (lf 3422773267) (lf 13893165191) (lf 110016824881924623227781164) (lf 10604036126)) (node (lf 102815008776339) (lf 53331750412365) (lf 1056881) (lf 128655343566906)) (node (lf 11208507526) (lf 15101272277) (lf 3293509) (lf 11208507526)) (node (lf 1482901) (lf 53332555800657) (lf 3473791) (lf 1482901))))) (node (node (node (node (lf 1335431) (lf 1396149973036711958) (lf 106390194929471084095537184) (lf 86871082516496)) (node (lf 12013723795) (lf 5973352521) (lf 139104396091597) (lf 11677319203)) (node (lf 120409073868947) (lf 62127843434513) (lf 3195139) (lf 13826023502)) (node (lf 58827831877675) (lf 123709622493337) (lf 3162443) (lf 58827831877675))) (node (node (lf 13355901063) (lf 12550750362) (lf 860261) (lf 85772107743256)) (node (lf 30238650327047) (lf 50033081278475) (lf 64329148555347) (lf 15704342563)) (node (lf 2214846487) (lf 132506252353737) (lf 3211543) (lf 15369617486)) (node (lf 1417261) (lf 120960977617050) (lf 3375457) (lf 1417261))) (node (node (lf 10403029131) (lf 4228243487) (lf 7047274569) (lf 138548666662936)) (node (lf 14563877015) (lf 6241755211) (lf 134705476960436) (lf 15369355310)) (node (lf 53328528744465) (lf 7852433491) (lf 3522857) (lf 128657893703776)) (node (lf 1433745) (lf 123709890977997) (lf 3408241) (lf 1433745))) (node (node (lf 3154370567) (lf 1745101) (lf 1062978719843958954) (lf 10603487262)) (node (lf 85232590831888008332066826) (lf 5436465223) (lf 16980541660) (lf 16107044918)) (node (lf 1876149) (lf 1728711) (lf 3391803) (lf 16912449638)) (node (lf 92487031319405306755432466) (lf 9298167940976811344028) (lf 3187075) (lf 92487031319405306755432466)))) (node (node (node (lf 1597579) (lf 1474712) (lf 123709890961617) (lf 9664118800)) (node (lf 7748434236364146507923) (lf 7047028745) (lf 8855504637150434525356) (lf 12482723875)) (node (lf 8043618171440365453450) (lf 101553901283135817486237712) (lf 3326211) (lf 1876163)) (node (lf 90067113590792198824411146) (lf 51133398278219) (lf 3457359) (lf 90067113590792198824411146))) (node (node (lf 110510650499207) (lf 68723570860085) (lf 1908965) (lf 95667712540696)) (node (lf 87421443301511) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 933923)) (node (lf 1302682) (lf 8855446076609772716176) (lf 3244315) (lf 13825359950)) (node (lf 7315365933) (lf 53332555817045) (lf 3539297) (lf 7315365933))) (node (node (lf 95118293049483) (lf 811075) (lf 16108036324) (lf 10469425180)) (node (lf 32437673631771) (lf 7315628109) (lf 206716776906840) (lf 11677876270)) (node (lf 352291) (lf 6241820693) (lf 3408175) (lf 835685)) (node (lf 1974445) (lf 121510733455517) (lf 3506545) (lf 1974445))) (node (node (lf 1187857) (lf 1630279) (lf 68727060930667) (lf 102265185058846)) (node (lf 102815008792731) (lf 114363102478534) (lf 1056863) (lf 13087752250)) (node (lf 56628003282983) (lf 1777753) (lf 3309885) (lf 16107061360)) (node (lf 98968060313746) (lf 6510338139) (lf 3416479) (lf 98968060313746)))) (node (node (node (lf 73735) (lf 33539064422427) (lf 15101264080) (lf 119856431841296)) (node (lf 117108525703317) (lf 13490512009) (lf 62129722695761) (lf 13825064995)) (node (lf 85837127663781805736280076) (lf 123709085573321) (lf 3482023) (lf 15705071722)) (node (lf 129205167038635) (lf 12765570287955625000986) (lf 3277139) (lf 129205167038635))) (node (node (lf 109961364504713) (lf 68723570810909) (lf 1612345848116297798) (lf 113259898847256)) (node (lf 10671546503) (lf 129207314800843) (lf 8389566579) (lf 11677384750)) (node (lf 18144022470673) (lf 12470404363979179180050) (lf 3408159) (lf 15369715802)) (node (lf 1941677) (lf 68725718605853) (lf 3424615) (lf 1941677))) (node (node (lf 918828892453707914) (lf 1859779) (lf 59930564976683) (lf 119857237147676)) (node (lf 50031738724379) (lf 14832771277) (lf 68727329235005) (lf 1597494)) (node (lf 1400995) (lf 16443416787) (lf 3309875) (lf 16107044965)) (node (lf 32439284441139) (lf 139103322218709) (lf 3309941) (lf 32439284441139))) (node (node (lf 3422724115) (lf 13893181639) (lf 68727060930637) (lf 123155906297886)) (node (lf 102814874558603) (lf 13960339654) (lf 1056893) (lf 12483076154)) (node (lf 56628003266567) (lf 53332287234073) (lf 3195205) (lf 56628003266567)) (node (lf 7852236853) (lf 6376087583) (lf 3383707) (lf 7852236853)))) (node (node (node (lf 581639) (lf 11584834534455803985946) (lf 106994141352965631956762658) (lf 128652524994576)) (node (lf 30238247673875) (lf 14564270217) (lf 1657395039200673872) (lf 15033720928)) (node (lf 120956816408716) (lf 123709085573265) (lf 3211535) (lf 1597554)) (node (lf 129205167022219) (lf 121510733439131) (lf 3473755) (lf 129205167022219))) (node (node (lf 614411) (lf 4228341807) (lf 1908841) (lf 10201382936)) (node (lf 48929945346057) (lf 8043708269824413548682) (lf 8389566517) (lf 113261375242286)) (node (lf 53328528793617) (lf 981901281160872082) (lf 3178785) (lf 14630666330)) (node (lf 1360121175480811558) (lf 53332555702301) (lf 3457387) (lf 1360121175480811558))) (node (node (lf 5301854225) (lf 1745091) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 50029859659787) (lf 14832738445) (lf 14020102025498287898684) (lf 827446)) (node (lf 1417379) (lf 14832803989) (lf 3473719) (lf 16913309820)) (node (lf 63225878470707) (lf 139103322218653) (lf 3424633) (lf 63225878470707))) (node (node (lf 5570256915) (lf 927851487757353094) (lf 139104396091627) (lf 128653464518686)) (node (lf 120407194820755) (lf 62127843434573) (lf 1056865) (lf 131953878499386)) (node (lf 7046766601) (lf 14564368537) (lf 3342661) (lf 7046766601)) (node (lf 2007221) (lf 53332555800609) (lf 3506559) (lf 2007221))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd618183f105d5 0x1dde0a681530871 0xbd23bcc29904d9 0xa4417a477b85f6) (w 0x17430e477d85f2 0x1e062fb85b48eff 0x154229ac5f70a69 0x11043a247838bc2)) (q (w 0x1e1e1bc863e8f0b 0x1e263a483790c85 0x1d123c5c31505e9 0x33411247878f0e) (w 0x1e3e2f085de8f1b 0x1e462ef85e10b91 0x1bd23c9c4cd093e 0xe14136479581c2))) (q (q (w 0x177c2f085a88f2f 0x177e22084ca8b53 0x1e6639c80e10df5 0x1e6e28e85f509e9) (w 0x169a3cec5f70bb5 0x17dc2fa479f8bee 0x1e8e27a85a70f43 0x1e042ed47a58816)) (q (w 0x1e9e22085df086e 0x18723d4c5f70ac9 0x181a3d5c763061a 0x150a3d6c681061a) (w 0x9640ae857d0b4a 0x1ec628b85b88f5f 0x1e842ed47b3887a 0x1ed62ef84f50f43)))) (q (q (q (w 0xe923cec79d0ab1 0x95c23147b7856e 0x9bc17c47b984a6 0x1ef613e82f88f77) (w 0xb443bc47bf802a 0x1f0e16882f68f83 0x17d43e2c5f70b89 0xc5418d826c8f8f)) (q (w 0x1f262d484ce862b 0x70a3e5c29b0055 0x5d40df47cd8336 0x17fe2ff84f48f9f) (w 0x1f4627a851b0c01 0x214097453d8a7a 0x66c33747d38262 0x2bc09847d58cd6))) (q (q (w 0xfbc1f986748faf 0x1ccc1fb86768fb3 0x179c2aa47d98fb2 0x16d63e285b48aab) (w 0x110426887910935 0x7aa3edc4f708de 0x6cc27241eb83f2 0x1f7e23f84a48fbb)) (q (w 0x104c20a83530f81 0x118a3f0c3a9074e 0x8340b447e388fe 0x1f9e18e84168fcb) (w 0x4b23f4c0b10261 0x14742f547eb8162 0x1fbe2d685aa8fdb 0x105a2c7c5cd0b1d))))) (q (q (q (q (w 0x16b42c847f1864e 0x1fce28a855c8b23 0x523fac23d0cdd 0x166a3fbc0f501f2) (w 0x1fe62d3859b8bee 0x523fdc5ef0acd 0x523fec7090d3a 0x523ffc6b50e42)) (q (w 0x52400c69f0e16 0x3b4401c6ef0d22 0xc5c136480581d6 0x105c1ed83d7100f) (w 0xf1c40348098826 0x17ee2fd84f4900f 0x9b41ed83110829 0x20241c483871017))) (q (q (w 0x1f463e88562901b 0x203e1ed83d704d9 0xea2408c1b709d1 0x1e5a409c3d10562) (w 0xdac17c437f86fe 0x2056188826c8f2f 0x205e00780130215 0x9b4350c6a10029)) (q (w 0x94c12a83a49033 0x1d0c1f787369037 0x1d341f78740903b 0x10c421984e2903f) (w 0x14e63f985389043 0x208e36b868d0029 0x154a412c5cd0bf9 0xf4413645538a36)))) (q (q (q (w 0x20a62f785ec904f 0x4ba28cc5190a75 0x7140b4453b8202 0x90c0e286b89057) (w 0x1a4437c86d30fca 0x20be2ba8258905b 0x20c60ab81590445 0x20ce218843309c9)) (q (w 0x5a2418c8310fca 0x20c441ac75f0d6a 0x14442a24837841a 0x2ac096451182ba) (w 0x88a41cc0fd0a8b 0x664400483b8362 0x3f43fe483d8d86 0x11a241fc1050202))) (q (q (w 0x1f2420648418336 0x1f262f7859c881b 0xbda421c4f70d09 0x211e407884584ee) (w 0xc9c3838727101d 0x13fc36e4849863a 0x1d0c41586c29097 0x1e0c2ae482b8d3e)) (q (w 0x213615c83a48f07 0x127a427c4410875 0x1af400a45b58b6a 0x1a6400a48518d12) (w 0xfcc33e48538e0e 0x106c33f48558e8a 0x1d1a42cc68310af 0x21641f9874b0836)))))) (q (q (q (q (q (w 0x19ec1f9874290b7 0x1a7c1f9866890bb 0x218627f874490bf 0x1bec33e80cf0cb9) (w 0x13f427f874890c7 0x172e28b85ca90cb 0x19643a683b70e65 0x10c416c849290cf)) (q (w 0x21ae0ff820e90d3 0x176c436c5f70b75 0x12643c884d090df 0x8d40c5821e90e3) (w 0x21d60b1820e90e7 0x21de137833106d9 0x88c113808903dd 0x17562f085d490f3))) (q (q (w 0x5d43a481c90d85 0x156c26682050f0a 0x174c28e85130bb6 0x13cc27784af0ba2) (w 0x12dc3a387450836 0x1f142dd487b8e9a 0x11bc3c2845b0936 0x1240d181c90e92)) (q (w 0x13bc11282230306 0x106c43a87470d3e 0x7543a687470e8a 0x1d2c43d81df0dea) (w 0x20ec3f247c58dba 0x7540ef86f50f8a 0x1b743a1869f10f6 0x17dc2e847c58e96)))) (q (q (q (w 0x1f9613e82f68bef 0x19cc1d5836705f1 0x20ee1f983f10fb2 0xdb243dc27d0055) (w 0x1ce243ec25104aa 0x126243fc6db02ea 0x1714440c46f0882 0x174418c851d0d02)) (q (w 0xcc419d84ad04da 0x2cc17b836d05f6 0x1a0c25b84ef04fa 0x8aa441c67106fe) (w 0x7540ef866f01f6 0x174422f84af0306 0x133c2ed851d0b76 0xac4441862906f2))) (q (q (w 0x13bc13e82f90542 0x12dc33683f10ce6 0x17aa2ddc3f30d06 0x11bc26c845910da) (w 0x9dc17b83190d02 0xe9c1d683cf04da 0xae41588015067a 0x16ec3fb883b0542)) (q (w 0x217c42e87d909de 0x215433883f10ce6 0x16ee1f98683096e 0x9b418c88810d01) (w 0x19c427782d705f6 0x12b42fb85c48fef 0xbbc198833b0fee 0x1a0c25b83ab0752))))) (q (q (q (q (w 0x1fdc1b383aa8fef 0x13743f685d08fef 0x13bc0ef8235095e 0x41c08487be8fdb) (w 0x217c42e87d90fee 0x1fb433788550ce2 0x19b434184b70c92 0x50c20647f78d0a)) (q (w 0xbdc31482fb06f2 0x19cc277827d1106 0xfcc34184b707e2 0x21c112440d8782) (w 0xe9c1f6835906da 0x103400a8107067a 0xae4338885d0562 0x217c1f886730fee))) (q (q (w 0x19241e087ed0cde 0x1a0c25b867f0b76 0x1a14336885510b2 0x20ee3ec87c507e6) (w 0x110423684a50d01 0x17ac26684d9087e 0x12bc2e8851d0bb6 0xdac176808f03aa)) (q (w 0xe9c1f6835f1076 0x103400a833d020e 0x19c442f885d09de 0x1a0c25b87ed0cde) (w 0x1fdc15882b90cda 0x1a142dd86490782 0x19cc33f885510b2 0x1f643e283f307e2)))) (q (q (q (w 0xeac07883ec881b 0x95412e825f1036 0x414097425f84a6 0x2dc05a801487db) (w 0x124621884908b77 0x13bc237844110e1 0x40c05b80148fef 0x20ee098812f010a)) (q (w 0x892438c161041d 0x20a42ee488183f2 0x97c438883a9107 0x21c620687e9081a) (w 0x4c409780b7107d 0x12bc0ef86f3110b 0x133c2ed851d0ba2 0x12dc3f4863906f2))) (q (q (w 0x1b6c39c873f0836 0xfbc27788710e76 0x20ea2e8c40d0f8a 0x174440f86b50e42) (w 0xa843dd440d881a 0x1c941fa87328ba3 0x1eee2f385028d6b 0x1f160ae80010a82)) (q (w 0x133a25cc4b9099d 0x17bc2e9487186f2 0x221e25b86848ba7 0x140e28285030001) (w 0x692282c0f1025d 0x171a444c1c3038a 0x9c17b488b9052 0x223e25b84b0911b))))))) (q (q (q (q (q (q (w 0x70a448c1b10349 0x2224449c15502ae 0x5ee0aa817a9113 0x1b6244ac0071075) (w 0x1d3244bc6dd07e2 0xeaa44cc73107e2 0xfc4391489b809a 0xbe235ac6b507de)) (q (w 0xc64136489d8562 0xb741778493113f 0xeac1d483670676 0x13cc0ef82209143) (w 0x146e28d856a9147 0x19bc2b5c5f31146 0x541d6810709b2 0xbe41b3827d074a))) (q (q (w 0x60c45080cd0092 0x11ac25b846d0366 0x1084336868308c6 0x19cc3428671056e) (w 0x13bc3ec885d10be 0x22961f983f1081a 0x8d4453c4b709b9 0x1ef444c86550782)) (q (w 0x97c07f80f1002a 0x22a645283f109de 0x136c07582350cad 0x9f425b846d0ffa) (w 0x1c2421082f908c6 0x22a440e881f0d6a 0x22941f7840d09de 0xf0411a84dc9153)))) (q (q (q (w 0x2dc09848ab89de 0x195c07587fd115b 0xfbc40f84b71156 0x159428e85eb114a) (w 0x195425b88aa903f 0x207c15b80f11132 0xfc420680491152 0x14742f58157114a)) (q (w 0x26c10345658aca 0x229427985650266 0x159c289855b03be 0xda444d80148a27) (w 0x33409788a48ab7 0x144e0c185131146 0x22942b2c0b50265 0x207e09988a48acf))) (q (q (w 0x159c40f80b70ab5 0x156e452825f02ae 0x1bc400a82b70f79 0x156c082804901fe) (w 0x22941f8840d04be 0x22122adc1570a26 0x26c099456787de 0x156c2b386f2903f)) (q (w 0x144e45283ef0a26 0x228402480ff0f7d 0x108415b84630366 0x55c37086d90ab7) (w 0x103428986db04be 0x144e45283f107de 0x97c397875d0ab5 0x55c45283f1081a))))) (q (q (q (q (w 0xfbc289873f0a26 0xadc210846a8a27 0x156e397875d0d62 0x156a2b3c1750879) (w 0xfbc206873f04be 0x156e28988a507e2 0x1efe0ad842d0841 0x1a64442c5bb0265)) (q (w 0xaf41f882b71137 0x103428987bf08d6 0x17aa454c8a504be 0x22ac10e87a98f52) (w 0x1bc432a81df046a 0x22a4066810501e2 0xadc44b8899096e 0x13cc12f87bf08d6))) (q (q (w 0x144c45283f1081a 0x16ec098425f8ab6 0xfbc384869d0ab7 0x22661e084d8912f) (w 0x108423582bb112d 0x207435a87090d3a 0xfbc452851304be 0xaec17c425f881a)) (q (w 0x1a7c385836b0b76 0x124025846a8a27 0x22962368464912f 0x22a63ec85130261) (w 0x22ae35a825f081a 0x2002457c2b705f1 0x3fc08188b1816e 0x1d2a459c25f1156)))) (q (q (q (w 0x22cc09848b5896e 0x1bd42b584d89167 0x20041d28107075a 0x334277827d06ce) (w 0x1d2c36e874d116a 0x11b42358183112e 0xfe439282b708c6 0x1c2c3df88ab0cee)) (q (w 0xbe420688b304be 0x19dc1fc8725056e 0x22ac12f840d1166 0x118c0d988a08ad7) (w 0x22863df82b708d6 0x22ce1d583690265 0x19dc45083f90e49 0x97c3a1870b081a))) (q (q (w 0xeaa450c56b1156 0x228409988ab06d2 0xaf42dd48b58ad6 0x15ac4508133116a) (w 0x97c385869f1156 0xc3424f425f881a 0x94c1f8889a881b 0x11922b5c2b7057a)) (q (w 0x1a7c442489b88fe 0x15ae12982bd0ad6 0x15ac35a85130265 0xfbc34e88848a27) (w 0x15ac35a82bb0a26 0xfcc339451384a6 0xfe433b456b87e2 0xadc2b5c56b0e4a)))))) (q (q (q (q (q (w 0x77c37a48858fb2 0x12c34f855a9143 0x1a7e44282530a26 0x156c34c82b70d39) (w 0x12c34f83ef07e2 0x144e44282530a26 0xd8c015829f006d 0x1b741f9866c8057)) (q (w 0x11ac0ab883a806f 0x12409746998f7e 0x56c12b84208d3b 0x55c024855a8843) (w 0x9dc197455b825e 0x1ad234fc2f905ea 0x1c242ad48859152 0x1084235888507de))) (q (q (w 0x156e28987d9103a 0xe9440ec3cd104d 0x1c2c1f88706904f 0xe941e6826c910b) (w 0xbe4128836704ee 0x108423184830ad6 0x156c289825f10ba 0xbe444286989153)) (q (w 0x144c454813106d6 0xfcc33845138ab6 0x156e42f80151002 0x1a660b184c70fb9) (w 0xdb23eec35b098d 0x22a6009837f015a 0x21e4455c1fb09cd 0x6cc0d148798446)))) (q (q (q (w 0x68a45ac4e910f2 0xe7443c88b78d32 0xd9c19d82f90572 0x1b0c1f9866a90f3) (w 0x19dc02e86189173 0x22f625a84e69177 0x41c1d348bf875a 0x9f4136855b079a)) (q (w 0xbd417b82b104ee 0x15ac42e87d904be 0xdb4059855a9183 0xac4176837f1152) (w 0x230e2b5885d0fb2 0xbe4083827d0ab5 0x23162b587d90756 0xe9c11383cd116d))) (q (q (w 0x22dc1d088b4916f 0x217c2b58879118a 0x97c28987d910ba 0x42415c83aa916b) (w 0x144c12f8879116a 0x15ac42f885d0fb2 0x9dc40e884c90f3 0x3c15c82f906ce)) (q (w 0x94413b881c909b 0x19fa45ac2f9074a 0x139245bc74707e6 0x97c43a848f10d6) (w 0x9dc17b83190a26 0xac4129885d04da 0xbdc461856b0fb2 0x21341e6826d04ee))))) (q (q (q (q (w 0x217445a82b104a6 0x21ae2b587d904be 0x15a42dfc5cd0b7d 0x15a60c588a308be) (w 0x19ba2e6c74b0dea 0x17341f986830ad2 0xa8443583a7019a 0x21743ec825f116a)) (q (w 0xdc42a885b0ad6 0x21e445c8513116e 0x9b40bd87ca806f 0xbe417b855b0562) (w 0xda41b3833d0676 0x15ac426803704aa 0xde12f87d910ba 0x9b418c848f09d1))) (q (q (w 0x131c0db84e287e7 0xe7417b83f302c6 0xac412983670676 0x156e274825e87e7) (w 0x156c2e6c4a3091d 0x21742b587d90562 0x156e12f88110a26 0x230413e817d1111)) (q (w 0x213442f855b05ee 0x15ac01b83f304a6 0x97c28987d910ba 0x70c012817c8ab7) (w 0x13940fd84c68f97 0x1a6424781a5044a 0x1f0418c836d0f96 0xe84136827705ee)))) (q (q (q (w 0xac41f9855b079a 0x213442f851304a6 0x97c3ec885d0ad6 0xd9c45a4037806e) (w 0x21742b5803705f2 0x70a01bc25f0fb2 0x4c20d2c8890092 0x13a21f9c03706d6)) (q (w 0xb041d0855b85aa 0x12c289825f0d6a 0xb0c169855a8ad7 0x8722adc51304be) (w 0xd6c273469983be 0x2dc3ecc36d0f82 0xbdc12f8821006e 0x156c1d083a30ad6))) (q (q (w 0x214242ac3f30096 0x3fc42a80151126 0x215601b804b0ab6 0x21542b486911075) (w 0x156c01b8105019a 0x1f622b4c2a10096 0x1f6635486918b76 0x208401b85130ad2)) (q (w 0xe8c2b582f704be 0xfcc025855b0742 0x20ee0c5845c8ad3 0xdc20d86a50d21) (w 0x15ac17b825f1042 0x12c2ad83a10746 0x144c3ec856907e6 0xbdc12f8821006e)))))))) (q (q (q (q (q (q (q (w 0x156c1d083a30ad6 0x1a42289c3f30096 0x97c41080370d62 0xe841d1856b05ee) (w 0x15a61f9804b0ab6 0x15a4289868d0d21 0xe8c410856b05ee 0x97c025855b0742)) (q (w 0xdc09783f3006e 0x144e2f785bc84bf 0x225440083f110a5 0x1ad4459810301fe) (w 0xfcc01b825f05f2 0x94c17c8884806f 0x4c201bc3f3006e 0x146c10d425f804a))) (q (q (w 0x156e1ae84e887e7 0x15a612982550755 0x15d42b5c5e70b29 0x161e2f385868b2b) (w 0x16f612c82ab0aea 0x201a346c4b70e61 0x104c20b8691878a 0x1f6618e84108d6b)) (q (w 0x137a403c2b70755 0x11bc24e485588de 0x16de2f085b690b7 0x9b22f0c3c704d9) (w 0x115424d485d86b2 0x129222ac1bf0872 0xd6c136485f88a2 0xdf41c0826c90d7)))) (q (q (q (w 0x2216149826c90f3 0x178244ac87906d9 0x16e422a48b3878a 0x145428b85c50aa2) (w 0x15642ae855f0a3a 0x13cc27784410412 0x6740e1445582ea 0x145e14982f68a2b)) (q (w 0xbe228ec3171029 0x6dc434455184a2 0x157618e82ee8ab3 0x157e31a862d0029) (w 0x1cda2a8c2530aa1 0x74a316c72707ea 0xd4038481582c6 0x43dd8574806b))) (q (q (w 0x7743e2457584b2 0x16d421c47bb83ae 0x46a2dac44102ea 0x13bc2da404f809e) (w 0x1ff41fa88528b6b 0x22de193826c90d3 0x1b6245cc103025d 0x104a460c6db07ea)) (q (w 0x4c2461c41705ae 0x3fc09748c5810a 0x105414c8412918f 0xd6e1ad84e29193) (w 0xf9e1f3826707d1 0x173a1f4c30d0815 0xadc17744e38b5a 0x23361e484e69197))))) (q (q (q (q (w 0x233e35b805d0c1d 0x14da468c4e70da1 0xc9420a48d38bde 0x13d43d084ce91ab) (w 0x101a46bc4b70f43 0x1f242fc48d98f46 0xa8c153857491b7 0xe9402582c08547)) (q (w 0x11bc22c42a7874e 0x384120812a8583 0x2374469859c91bb 0x9b22cec0e10732) (w 0x22da469c389070e 0x3441cc48b78646 0xb6423348df854a 0x1f0614c87c104da))) (q (q (w 0x4aa470c1fb0445 0x189a471c241019e 0xe62472c603026e 0xa8417a48e78766) (w 0xe5c3fc840691d3 0x143c2b8858c91d7 0x118a476c001055a 0x23c615988ef8906)) (q (w 0x1262271c4e30b55 0x4ba2d5c4430616 0x1f4410348f381de 0x23d629e812a8fa3) (w 0x193247bc3030931 0x4f40a1866b01da 0x23ee09e862e91f3 0x13d229ec53d11b9)))) (q (q (q (w 0xf0446c45f98bf2 0x23461d988d091fb 0x17b62f685ef0bf1 0xecc46c45ef89b2) (w 0x23461d688d091ff 0x1ada2bfc57f04b1 0x20942dc4901848a 0x1b34220843709ea)) (q (w 0x209618e82f48b73 0x17d62fa879f0809 0x18023cfc897025d 0x13d411089038a36) (w 0x177c3c88498920b 0x1b2436684410f23 0x2426097866a920f 0x19aa2b1c5730ac5))) (q (q (w 0x203c209490b81a2 0x9bc17d82ee921b 0x244611a821c921f 0x82a489c80f09cd) (w 0x1fe420449158ac6 0xb7416c84108ff3 0x1f1e3e384f4922f 0x13042be85a50bad)) (q (w 0x110421b44c184b2 0x15e62bc82588baf 0x246624c888b09b1 0x19aa48dc2bb05e9) (w 0x16ec05688fb91f6 0x16ee35e8689002a 0xe92344c0e10441 0x4c248ec2b5078e)))))) (q (q (q (q (q (w 0x9bc179491f8136 0x2486070839885e7 0x13d22bec57d04b1 0x17d427a45fd8bfa) (w 0x16562ca82588beb 0x1682491c1d10c19 0x240c27a45a18b5a 0x16e62dc86c89207)) (q (w 0x1ae2480c9010cd5 0x13415f4925847a 0x872493c46508c6 0x1e8c20449039206) (w 0x13d446d83969253 0x10541ac841691b7 0x24b6043812c9257 0x131a3dfc2570f7d))) (q (q (w 0x5640f744c78866 0xcfe12a833e83df 0x68a0d0c1570341 0x94c15f41a382ae) (w 0x5f60aa817c857f 0x131213fc25104fd 0x5640f644c58866 0xb0e12982c283db)) (q (w 0x113a247c431091d 0x10c4249444f885e 0x1236218848c8927 0x7aa228c42f08a1) (w 0x10cc3ee41eb82b2 0x22460ab88908fbb 0x177a0c8c14f0321 0x92413a45df89fa)))) (q (q (q (w 0xabe12582ae84eb 0xaaa156c24b0559 0x5440f342ab8496 0x7960a881e483cf) (w 0x11ea23ec42908f9 0x93419b447b8852 0x9361268338866f 0x9ca0c7c14f031d)) (q (w 0x54c20f42738492 0x10760a9841c8673 0x173220fc4ff10e1 0xfdc46e45cd8862) (w 0x23761f788e690e3 0x1f2a3d3c4fd0f4d 0x14041f447cb9126 0x224e12588ec87d3))) (q (q (w 0xa8a015c3650055 0xfbc47f42a38496 0x23ae1f788ea91cf 0x2286c50d0001) (w 0x141c000450f8a1e 0x142628480008a0f 0x572000c50b0001 0x150c0ae450b8a82)) (q (w 0x6062a3818082bb 0x9622a0c57704b1 0x180427a42598af6 0x14ae2d6852a89eb) (w 0x602296c5730a59 0x179c2c041818ae6 0x151e2f385488a87 0x141a2a4c5e90b11))))) (q (q (q (q (w 0x17a42a045078bd2 0x14262ec85088a83 0x22b9c5d90af1 0x170c12c40018b86) (w 0x14c62d2853084b3 0x15f2286c5a50a19 0x15c428745778b4a 0x5560aa80148a1f)) (q (w 0x520b0c1610029 0x52c00a415b82b6 0x55e0ab80148297 0x520acc1590029) (w 0x19a400a415f82be 0x15e635280148ae3 0x522bdc6b10029 0x192c00a457d8d5a))) (q (q (w 0x162635480148b03 0x5a200ac60b0029 0x340b44007800e 0x460088168801b) (w 0xce20b4c69502d1 0x93c20e4339849e 0xce62128338883b 0x1a8220ec4250839)) (q (w 0x95c0ad45a58e1e 0x52e349814a82b7 0x17320b4c70f02d1 0x19c42b845ad85b2) (w 0x15e638985788ae3 0x15f22bdc71f0af5 0x194c2c0457d8e36 0x162638b85888b03)))) (q (q (q (w 0x21ca00ac6130029 0xfdc2ce45c3847e 0x173627d88e68b3b 0x217c248c1b70921) (w 0x179e06b89108bb3 0x17a6006800702b1 0x1afa300c7c90bf1 0x182e335860d00be)) (q (w 0x183622384490f5d 0x1272325c0490345 0x14342ab46698f8e 0x1a5627e86cc8d27) (w 0xe64350c0cd025d 0x1aa6243885e8d4b 0x237c1cc86a10cd5 0x1ab615285ff0b42))) (q (q (w 0x17f2358c4910949 0x1b2c36682c10b7e 0x239e076812e90e7 0x237a3e3c7c70931) (w 0xf7446a48ed876e 0x44003885091ff 0x8340e78911801a 0x33440f492f8d8e)) (q (w 0x24c63008398903f 0xe9a334c46f0cd1 0x24d606689338662 0x127a49bc2d10749) (w 0x1a9249cc59f0b96 0xe62352c4630542 0xa8436086a51216 0x2d40ab46a588c6))))))) (q (q (q (q (q (q (w 0xfdc44a866b016e 0x119415d82ed0d4a 0x156449c8463124e 0x1efc1ec864d06aa) (w 0xbec48c846f0d96 0x1b341d683c50d82 0x1b1c13683d70da2 0x12dc36684410d7a)) (q (w 0x9b41eb86d10d9e 0x1a9636486bd0d8e 0x249a151c3350545 0xc743df86bd0946) (w 0x225413782ea9217 0x21442cf80b70b1e 0x33407e81010732 0x8f433586b9025e))) (q (q (w 0x1ab415286b7048a 0xd541d6890b0d96 0xfd417d83d90c9a 0x1b04352831d0d7e) (w 0x1af4363826d078a 0x1b1c495826c8d4b 0x173a352c6a50d7a 0x12a41cb45cf8b42)) (q (w 0x137244ac4dd0bce 0x11b448c490b8952 0x1b243df8441124e 0x1b3c25b838d0d7a) (w 0x24ee1ab84e69273 0x124a49ec12b0cd5 0x118c235893f8366 0x1a9635284129283)))) (q (q (q (w 0x241a4a1c46d0931 0x1a92483c4b708de 0x1af4363826d06fa 0x11ec2bb85c08d4b) (w 0x241c366447b835e 0x177c43782c0920f 0x1b2a2efc4b70836 0xe8c17a486f88c6)) (q (w 0x251e1be8412928b 0x252623c84770f5d 0x12624a5c5db09a1 0xa841d2494d88de) (w 0x250615b8940929f 0x22561db80d71129 0x1ada4a8c8c30d49 0x177a4a9c6b9047a))) (q (q (w 0x118c36686cb054a 0xb5c21086c910be 0x1b3c36382dd05a6 0x241c43749558d4a) (w 0xb4416c83230842 0x1b1c4aa841505f6 0xc8e1b786a50d9e 0x105416cc2d909d1)) (q (w 0x1a9419186d107b6 0xc8e4a886c10d7e 0x21be25b836f0f41 0x11f2483c2d308c5) (w 0x11f622f8459035a 0x13a2488c6c71221 0x7c13a4951875a 0x12724aac77504eb))))) (q (q (q (q (w 0x255e3cd85c50606 0xeb44ab846d09d1 0x17d618185f492b3 0x1b2c152841b08b1) (w 0x1b244adc46d08fe 0x2564366895112bb 0x1afc36185f90a26 0x248e182892292bf)) (q (w 0x25862ff87ef080a 0x257c4b1c5f50d9a 0x1b0435f86c30d9e 0x106c13a495f8da2) (w 0x1b2c152845905d6 0x11b44ab86cd08fe 0x17fc289859112a2 0xff42a085830bf2))) (q (q (w 0xdd435d86c50762 0x143c2c2427586e2 0x255419a803b003e 0xe561ca83990eea) (w 0xf861f083e304d9 0x1af409c864d09d2 0x248c20443e38d8e 0x2556220849e9247)) (q (w 0x1fa433549578606 0x1b344ad892307c6 0x1fbc2e286c912ae 0x17e42ff879b0a26) (w 0x9d41bc862f0d7e 0x1b4436786c10d7e 0xd6a13ac6c312be 0x113424f435b86b2)))) (q (q (q (w 0x1334220841c87c7 0xf8c0ae81f3095e 0x11e423b85770b62 0xdd41b884d909ba) (w 0x17543c788290b96 0x17ec2fc85fd0bea 0x136223bc303096e 0x12dc23b892388de)) (q (w 0x11de2fc88290766 0xe341fd82e104e9 0x1b1435d868708ee 0x126422086c884eb) (w 0x1084493495b8606 0xb8436386bd0d96 0x10862368261071a 0x108415289570729))) (q (q (w 0x1aec34385a10b22 0x256c2ff82750502 0x1b444ac85fd0b96 0x1b1435d868708ee) (w 0xe56497862e84eb 0x9d4366842186f2 0x11de13a86cd12c2 0x1b42497c95d0da1)) (q (w 0x17e4289892f09d2 0x1b3423b83b3075a 0x255c364427584ea 0x9d613a86ce88ef) (w 0x24be14a82910949 0xf0e2b985a30785 0x12bc2568081066d 0x120415a84628103)))))) (q (q (q (q (q (w 0xcf407c88508b47 0xaba4abc3a50752 0x1b3a157c2eb007e 0x22f43d0495991ae) (w 0x25664ac86d1075a 0x16ec05b80b311f5 0xabc21a84cc8b77 0x162c1fe86c90836)) (q (w 0xdc435d86c50ae6 0xabe25b83bd06ea 0x2022c5c4410999 0x17543c78591055e) (w 0x20bc2b585fb0bfe 0x1aec36283bd096e 0x24f2157c37106ea 0x13a247dc09b0162))) (q (q (w 0x2554366893d88fe 0x2024adc6d1075a 0x1b14417856b117a 0x11624aec41b0d76) (w 0x2572163c2cf058e 0xb1c36585fb0baa 0x1b244ad86cb0836 0x17e42fe85130b96)) (q (w 0x9d41d682af0da2 0x25641fe837106ea 0x122427242758d9e 0x9d613a8962855f) (w 0x9d22cac5950101 0x172c23b42758842 0x9d613a86cd0bfa 0xea223bc4b71245)))) (q (q (q (w 0xa743ef4923857a 0x3dc11347df8532 0x234c2094959833e 0x257645b841492b7) (w 0x257e368886f082d 0x25724b0c197044d 0xe043f84963928e 0x258a4b3c32312cb)) (q (w 0x9d436186c70d7a 0x25a41e3896692d3 0x9d436182e10d4a 0x259613a86c312ca) (w 0x9d4361886f0825 0xc8a437c6d10d9e 0xb84352886f078e 0x12b2191c2750d86))) (q (q (w 0x11041a185b3083a 0x127c46b89490a22 0x12dc20b82fb07c6 0x17f42e585fb0baa) (w 0xf2c326823708f2 0xa0434386bb0d8a 0x9d436183230702 0xeb426e847709b2)) (q (w 0x1b342fc882910de 0x1b4436784b712ca 0x105c17d8938846f 0x11dc36582370d82) (w 0x9841c0886f075a 0x1b342fc88290646 0x1b4417086cf12ca 0x1a9211bc2750d86))))) (q (q (q (q (w 0xc8e464841505b2 0x172c3658943124d 0xbec22085fd0d5a 0x105c36686c90f7e) (w 0x1934360838112ce 0x203c1ed83df0792 0x1b1c35e8323075a 0x9d4361823705c2)) (q (w 0x11fc3df8926846f 0xf4c1e7826c84eb 0x11ac16e893e8647 0x120423143cf88c6) (w 0xd6416b877887a7 0x11e624084a487c7 0x7ba2d9c2b511dd 0x1a1e11182270112))) (q (q (w 0x151e2858547031d 0x1a9221dc43f0875 0x2542356c26304ce 0x21be22c877988da) (w 0x11e2151c3330545 0x2840954479916e 0xb7416a83a491df 0x24e616b826c924f)) (q (w 0xbca49fc3031299 0x8d444a42f38542 0x23e42dd8130912b 0x16ee09e866b1212) (w 0x1eda2dec0450b79 0x6cc0d048f986a6 0x20bc2c382ac9213 0x253624284e49287)))) (q (q (q (w 0x25961ae83570f6d 0x13a24b3c4e30939 0x23e24b4c26d0906 0xacc1e948f986b2) (w 0x1edc4a283a887a7 0x16a42034945856e 0x11b447484588b53 0x160c184854091d3)) (q (w 0x1b3422084d092d7 0x25b6364879b0bb6 0x9ca2a0c5410b05 0x252a4b5c40912d6) (w 0x25be220894b8f36 0x23641cac5bb0729 0x25c636185bb92da 0x24424b9c4b70999))) (q (q (w 0x127a4bac20d129a 0x12d44ba49778806 0x176c4b986d1099a 0x11041bc862f0f36) (w 0x25c421086c90d9a 0x25aa4b8c6c30d9e 0x110421c802112ee 0x1aec36286cd0b72)) (q (w 0x17142d3841b046e 0xdd42fd85b70f36 0x25ae36485bb06e2 0x112622481710871) (w 0x1b2c2dd842112d5 0x108636786c312e2 0x21722ddc26f086d 0x73441b485d85a6))))))))) (q (q (q (q (q (q (q (q (w 0x9e448d885092d7 0x1e2a13cc31b05ee 0x9e4136831b8566 0x9ca13cc6c70d7a) (w 0x12923c5c4390042 0xc4c44f491b85aa 0x1f7c1ad826c913f 0x12c097435b88fe)) (q (w 0x124616a84908fbf 0x217a48dc91b0d61 0xa5435844918922 0x16ac2de429585ee) (w 0x21cc28985cb08b6 0x1b1420d85f90bfa 0x1b3423782370d76 0x10fc35845bd8d96))) (q (q (w 0xbd413782b1086e 0xa2421b42b185ee 0xadc3de895690e7 0x1b041e0864d075a) (w 0x1afc36184210766 0x16f43644957846e 0xecc1de83b912ae 0x1b4436786c30842)) (q (w 0xc6419d826c8b7b 0x1af44a287b70626 0xecc36083ad0d8e 0x8dc35f86c30842) (w 0x102c17d82b0928b 0x1e6c2fd85a70b6e 0xecc36086c90836 0x1b2c36886c30842)))) (q (q (q (w 0x1652158c2370d7e 0x17e42e984b706ea 0x1b1415886c90836 0xecc1de83b90d76) (w 0x1b2c36886c30842 0x1b4436785bd128a 0x165623f89508563 0x10dc21f88e90949)) (q (w 0x102c17d82f704de 0x17ec2d385130b6e 0x1b2c20d879b0bf2 0x1b3c364896d0b2a) (w 0x1afc21082b10d86 0xff44aa45bd846e 0x1654366879b0b8a 0x165621086c30d92))) (q (q (w 0x16e6364841b0b71 0x9cc01084410871 0x16e4141882f0a86 0xec435d86c50d9a) (w 0x8dc3618421075e 0x1b242fd85b70836 0x23ec1c8886e8b73 0xdb41ab88d08723)) (q (w 0x9b41bc862f0722 0x1af417b83130632 0x106c1b786c10d8e 0xe3c23e43918d96) (w 0x15dc2e084c9095a 0xe441378437051a 0x174c2db85b9092a 0x17e42fd85190a26))))) (q (q (q (q (w 0x1b2c364841b0bfe 0x1aec36285bd0b2a 0xac426982370d7e 0x1b0436783af0762) (w 0x13a2146c6c30842 0x9e434f438f890e 0x22c23f84e712ca 0xadc2d983a908c6)) (q (w 0x8dc35f83ad0f6e 0x10843df82b1051a 0x13243c5843684f3 0x20bc2a1856b0102) (w 0xb1c35d86c506ea 0x17ec28985d30b6e 0x9e4365841b0bf2 0xa3411b838d0d86))) (q (q (w 0x16f41a486cf0d92 0x1aa413642798842 0xac6133848e851b 0xe463cd85c512a9) (w 0x108413c84010d92 0x9e41ca86cd0d86 0x147420a42798d86 0x100628e8516872b)) (q (w 0x9e4356851d12bd 0x1af436382370d7e 0x147417a44218d9e 0x150e407896888fb) (w 0x202a2b5c80f0829 0x1b1c11b86bf0d5a 0x145c13c84210d7a 0x1afc13c86ad0a3a)))) (q (q (q (w 0x105c35e86c7046e 0x1af436386ad0a3a 0x8de13c82370d7e 0x1b4213cc4ff0d85) (w 0x8da210c23709ee 0xa742b545958d2a 0x21e22b5c6c70d7a 0x1af42b584a5090e)) (q (w 0x8dc13c84170d8e 0x22da2b5c5950842 0x104c36386bd06fa 0x16542b588b707ae) (w 0x9e436386bd0842 0x146c10f4237846e 0x9b416e84a484f3 0x15ae0db84e48843))) (q (q (w 0xfa22cac1ff09c9 0x25222dcc30d12ce 0xe5a2dec4bf097a 0x2dc09945c181ae) (w 0x1a7e07588228d2b 0x1aa61bc80b10c61 0x252235ec23509bd 0x1a7a362c44b089a)) (q (w 0x1ac36c469f81da 0x36406e850e8d93 0xf741ec826c8d97 0x1e2e08283aa8d9b) (w 0x1b84008800d1045 0x202e1eb84e88f6f 0x1eda437c0fb044d 0x17c36c47b7800e)))))) (q (q (q (q (q (w 0x23a60cd822691a3 0x70a2a2c0ff0a89 0xa40e148fb82fa 0x17861ac85e0928b) (w 0x25461d4808b0749 0xbdc17c82d10585 0x40407e882292af 0x119416a82be92bf)) (q (w 0x1b843db496588d6 0x259e18f84148f6f 0x25a609787d70d3d 0xbd417b82d31109) (w 0x105c4b3892b110b 0x47c041812092db 0x132626484d88107 0x25c611380890445))) (q (q (w 0x70a4b9c20d0f6d 0x514324497582d6 0x25e640e83a692ef 0x7ba4bdc1df095d) (w 0x60c451497d83f6 0xea41aa89389147 0x5f444449398756 0x89a4bfc8fb0092)) (q (w 0x5540e149818332 0x2d43fe415582ae 0x24242314983816e 0x2d42af490988d6) (w 0xbd41488938930b 0xadc235493985f2 0x5dc0b787c4930f 0x262e20d84ac9313)))) (q (q (q (w 0x1506124854104e5 0x6fa258c5d30961 0x77c102498d8aa6 0x264644184cc931f) (w 0x1d124c9c30d0edd 0xc6414a499582ea 0xf3449d8978852b 0x8bc10d431984c6)) (q (w 0x14720ebc23d03ae 0x104c20b893b87b2 0x26660448132932f 0x116a4cdc48b09d1) (w 0xc7c4b6499d8836 0x267e087812e92db 0x268639f84b70e81 0x221228bc517101d))) (q (q (w 0x12ba442c3e306b2 0xb5423549a38836 0x1ac30349a588ca 0x17430a49a780c2) (w 0x26ae4d389a98ce6 0x19b24d6c307093d 0x1b724d7c2470486 0x33c32a4995932a)) (q (w 0x19824d8c6f10ce6 0x26ce37f8681019e 0x23da4dac3c1080d 0xfcc27a48f78a02) (w 0xed43fc839887e7 0x15323fcc4f309e2 0x188a4dbc18f0a1a 0x1c2bd49b9838e))))) (q (q (q (q (w 0x1a4ddc75d001a 0x1c40149bd838a 0x200a4dfc6f9001a 0x19b24e0c823047a) (w 0x90c49247f58fea 0x91412086d2924b 0x270e00889be8483 0x8fc4b981c50d6d)) (q (w 0x56411149c5847a 0x1f5c0808157138f 0x7140b48839025e 0x3400885709393) (w 0x9144e4867b137a 0x20b410681c50f6e 0x26bc48049c9938a 0x4043eb88509203))) (q (q (w 0x6c441c8901044e 0x1baa41cc9011222 0x24461d683b709d2 0x6c411387d712bd) (w 0x240441c824312e6 0x8344e2882d1392 0x1fd612087f4905b 0xe7e1cf8355067d)) (q (w 0x19ec003800d0ae1 0x131a41cc67b0022 0x257e27484e506ba 0x1fe24e2c33d06d9) (w 0x133a3fcc2a5060a 0x156c26345a98b52 0xc601880ca8ab7 0x88a4e4c48508c9)))) (q (q (q (w 0x156c26249cb83f2 0xc14186872c898b 0xecc1da86648ab7 0x40407e8800939b) (w 0x50c31749cf8dea 0xde4313464d8c9a 0x26fc11e87b693a3 0x1bd41da8650937f)) (q (w 0x1edc11e86f893a7 0x12447d49d58022 0x2d405b89c113af 0x1adc4e0c131025e) (w 0xbaa4ecc23d047e 0x1243e549db854a 0x3ae075856493bb 0x2d405b89d71005))) (q (q (w 0x1b4c4928131025e 0xb6c090492593b2 0x524ecc3dd082a 0x2d405b8101038e) (w 0x277e4928131025e 0x55a2b2c0fd0ac9 0x4142b48695118e 0xd9420b46958332)) (q (w 0x5043fc832d107a 0x96c12e85510e0e 0x55c2c485810392 0x26144c180cd01de) (w 0x1594098812f016e 0x20b40cc819b0d2a 0x277c03781bb124a 0x5544e581688d2b))))))) (q (q (q (q (q (q (w 0x4bc05b8101038a 0x24942b286950262 0x1fe6030860e8d2b 0x208a41ec04d02ad) (w 0x1b72428c8510486 0x1d024c1c6c30486 0x27364e686570782 0x180a346c68d0e5d)) (q (w 0x22b442849df80c2 0x159434a853b10a3 0x230c1f54695924a 0x106c37149258826) (w 0x278e097890093c3 0x240408080fd10a1 0x20b4321485193c6 0x173c24e49018392))) (q (q (w 0xa9423783070732 0x66c4ab86410c6e 0x71c48086030386 0x191c0138025076e) (w 0x33408286390c4e 0x13c409787d70262 0x173e428800309e6 0x66c480c2dd091d)) (q (w 0x278e4e584e709ca 0x7144de89e583fe 0x173c3eb863d0392 0x20b431845cf90a2) (w 0x914416862893cf 0x173e2e789e793ce 0x279c416853b0abd 0x173e4f385650b9e)))) (q (q (q (w 0x27a641c82450f6d 0x46c08e82df00a9 0x173c47989e693d7 0x279e0cd89648b9f) (w 0x16224f6c19b08d5 0x98c1f549ef915a 0x11b442049f184c2 0x219e4e688669083)) (q (w 0x1a024e6c9f11191 0x27aa4f8c6e7048a 0x19fa4f5c00b01e6 0x11dc26c82a11082) (w 0x41c33a83b70732 0x20a42ed859b019a 0x19f22cdc8810bba 0x166c420c4cd0882))) (q (q (w 0x1a0c44389eb0c92 0x1a140e281c703fa 0x27ce237867e8b37 0x27c427984f10b35) (w 0x21440e289e90392 0x2404273459b8d2a 0x27d60ff890189ca 0x1b8a4fbc9710336)) (q (w 0x13642f5886d133a 0x123436d846f1222 0x60c0cd81070dca 0x12dc2788971044a) (w 0x1ba432782450dd6 0x7a44f881fd13d6 0x27a44fb859b048a 0x1a540e381c50392))))) (q (q (q (q (w 0xde42dc448d90a2 0x1f6e3ed86e28b37 0x1b8c25b84411231 0x104c37482fb075a) (w 0x1b743ed836f082e 0x66c372846f0b36 0x173c27984f11396 0x7244f881c70c1e)) (q (w 0x1baa2cdc69510a2 0x183c09d859b13c6 0x173c42881c70392 0x166e0ff8163048a) (w 0x21442cd81c513d1 0xbd4339459b8d2a 0x127415082fb060e 0x17c443685cb08ba))) (q (q (w 0x11dc34145f18bd6 0x1f6e33f84f1075a 0x16e61bc81470b71 0x2ec3ed802b0825) (w 0x13cc2e785b90cee 0x12340ab85f10382 0x11bc0c181990ce2 0x27a433f89e50d0a)) (q (w 0x181c0e489f1038a 0x1a542cd8851038e 0x27a40fc822309e2 0xae34a8851038a) (w 0x7e401587d50445 0x27a42cd81bb0422 0xae34a8851038a 0x706192832904d9)))) (q (q (q (w 0x126a246c3030811 0x11fc27245b98882 0x17c615286748b9f 0xe9a3eac2a50731) (w 0x11bc3e347db81f6 0x62c22d47c789f2 0x24461d9867490a3 0x267627b84ff0e99)) (q (w 0x1ece20d87b30bf9 0x24c611f80d71261 0x1adc10889c10fe9 0x18a211ec23f047a) (w 0x99c196423f86f2 0x234c3f847f584c6 0x73c41c49c184c2 0xc7419589aa93c7))) (q (q (w 0xa56130829493d3 0x27ae13082c30ef9 0xca477c13511dd 0xa7c03849f1852e) (w 0x27de0e687b6853f 0x14724fcc3cb0fc1 0x105a4fdc41506fa 0x7040e949fd90f2)) (q (w 0x234430749ff916e 0x17861c085e091a3 0x280605580af1045 0x9022d6c1b70b59) (w 0x22c1cf42418b36 0x166e129885c873f 0x216a42ec3f71241 0x442f4485b89f2)))))) (q (q (q (q (q (w 0x229e27b88a68bd3 0x26fa42ac4f910a9 0xfd446f492193aa 0x23b61fa88ec91bf) (w 0xa9a246c5010919 0x140449f49bf9036 0x250e1258942927f 0x27924dbc14f136d)) (q (w 0x13f43da49d582c6 0xd600180348f6b 0x246246bc4f711ad 0x14042fa491989f2) (w 0x252621489488beb 0x1b1213ac25b04e9 0x10a42de46c5884e 0x16f60a689888853))) (q (q (w 0xafa306c4270c19 0x26262318465009a 0x16aa2f4c1690bd1 0xfc424645ab8a02) (w 0x11de27e8476891b 0x9d21f8c3f10be9 0x13f44aa427584c2 0x25560d9848e8beb)) (q (w 0x2796284852100d9 0x280e02583a10585 0x10e24e1c6f91385 0xadc49c4a058836) (w 0x28262208766940f 0x99c1aa832d0821 0x1340d04a0b84c6 0x1c92506c46508c6)))) (q (q (q (w 0x229a507c619060e 0x26942494a11846a 0x11043b249a588ca 0x3400881549427) (w 0x26f60e28169137a 0x118a50ac2a508bd 0x285e15b82f50946 0x286611e802b0cdd)) (q (w 0x26ac3054a1b8482 0x122426282ae8c17 0x28761ee8878855f 0x287e3ae84b70ebd) (w 0x443ff84b71375 0x288650f8007001a 0x56a511c19b08c9 0x10b4003800d0022))) (q (q (w 0x1dc425b876e944b 0x198c1db873e944f 0x151e0d485469453 0x216a515c0fb0751) (w 0x58c4fa488b9116 0x257c15884c693eb 0x6dc23242b19202 0xa841d54a2d934a)) (q (w 0x13dc2f688a6945f 0x28c60ef82068bdb 0x28ce11e802b0c65 0x9b251ac417006d) (w 0xe741784a37908a 0x261605b8984873b 0x18f400680110abd 0x162251cc63d000e))))) (q (q (q (q (w 0x1d54008800d000e 0x4400381569477 0x1ca40ba86d8947b 0x29060308852947f) (w 0x195a4a9c953046d 0x90c3694a43819e 0x3845214a45847a 0x188c030872e9487)) (q (w 0x1b4c0c586e4948f 0x292e27f89289493 0x160440083b50ff9 0x440038800949b) (w 0x50c3014a4f801a 0x11c02a4a51828a 0x1e92529c121023a 0x8f44c74a5589fe))) (q (q (w 0x35c0708648931f 0xfd41fb867294af 0x296e068865094b3 0x297609d813d0c31) (w 0x293a52fc00d0029 0x1c2bc4a4f8e86 0x29863a8800d0022 0x5d40df8783131d)) (q (w 0x1bd43a387450316 0x1e0e522874b0dba 0x11724ddc0111375 0x13d2531c46d0542) (w 0x174341498d931a 0x13e42fe4a658c46 0x8f44814a67847a 0x27260cb89c89207)))) (q (q (q (w 0x1bc2534c1750ec1 0x15da535c23d0056 0xee42bf4a6d8772 0xaf42354a6f877a) (w 0x29b61de8a6c857b 0x126a264c4c90809 0x116a26ac4cd09aa 0xecc2044a718b7e)) (q (w 0x29d615c82f494e7 0x1e6a53bc0dd0a05 0x29c45334a79847a 0x9e427a4a6788de) (w 0x29ee49782f684f3 0x11a253ec2b308d1 0x105a15ac481056a 0xf640e04469863e))) (q (q (w 0x234c53fc4170826 0xa44ab4a8191fe 0xa60e188fb0006 0xe62171c2e3086d) (w 0x294a22bc4df08ae 0xc345394a8383fa 0x29c2814a7389f2 0x2a1e18888d2950b)) (q (w 0x1042544c1b50235 0xed42e04a8b8a3a 0x2461a78090951b 0x70234cc23d0d31) (w 0x2a3e2098415070e 0x142a548c1df1205 0x7fc2734a938462 0x2a5e27e858a952b)))))))) (q (q (q (q (q (q (q (w 0x2a6611e83b51251 0x81219cc33910a1 0x4a41054a9b82da 0x142c06c8a76953b) (w 0x2a74119817302da 0x158c482821b03ae 0x75e11e84f50a36 0x1eea53bc0a51509)) (q (w 0x6140c4817302da 0x8f40c583f2950b 0x2a7e48f820887e7 0x2a8603380630a19) (w 0x105a551c32b0829 0x1042552c2fb06de 0x12449c4aa786de 0x62c10d4aa988d6))) (q (q (w 0x20ee152883a9557 0x3a2349c69303cd 0x1c92074c5090a5e 0x1f4349452f80be) (w 0x174310469382a2 0x2abe02e8604955b 0x156c30a83030c41 0x1856364866c8ab7)) (q (w 0x28f2558c06b0d05 0x188a51ec169001a 0x120c53e4ab380ba 0x44006810c8907) (w 0x188423f861e94fb 0x26ee3ae89ba956b 0x1a0255bc3030f49 0xecc30b4ab980d6)))) (q (q (q (w 0x24443424abb8c4a 0x1984068873c9223 0x17a451e822a957b 0xefc1dd857e8457) (w 0x1bc4035866e957f 0x1ac4d888f49583 0x2b0e02e86109363 0x136426e82cd08f5)) (q (w 0x1f24162839888f7 0x2b161d885f91252 0x47a563c2fb00e1 0x14086405180a2) (w 0x4452f410d8006 0x7ec2f44a5f800e 0xc00281109593 0x2b3607086d29597))) (q (q (w 0x2a2567c2531211 0x3cc40040a98a4e 0x1b1424f452781ee 0xe64151839695a3) (w 0xd641af80ca8547 0x3c009857886bf 0x1cac237872c872f 0x1c008858095a7)) (q (w 0x442be4ad5801a 0x1eba56bc00d000e 0x1ebe35587570e32 0x38e07180e50a19) (w 0x2462072c18b0d11 0x6c451e468988de 0x2b6e0ba8a0495b3 0x2b763b0858b0ed1))))) (q (q (q (q (w 0x2b7e37d858b0dfd 0x2b8609c813f0c09 0x1cb2571c1631201 0x4fc3084ab99572) (w 0x2b844bb860695cb 0xac522895292ef 0x189402f8684948b 0x2b9e09b865895c3)) (q (w 0x1ff2556caad0d01 0x2ba6008800d000e 0x4f430181cd1471 0x4e43134aeb827e) (w 0x50c3244aed827a 0x2b5a577caed0c52 0x26bc4d84ad78eb2 0x26c61bc8636935f))) (q (q (w 0x88a574c73715d1 0x186c52f4af1947a 0x189c0a3860495e7 0xde43234a5194a2) (w 0x2bde1bc863295eb 0x2be60e681d115ad 0x10244d883030f11 0x1e8e3d183fb080e)) (q (w 0x26c609f81470c51 0x26c4303813d0c05 0x26c656987308c07 0x1d0257dc47f1419) (w 0x184257ec70301c2 0x4ac02e861701c2 0xe2e133838a95ff 0x188a580c2f71355)))) (q (q (q (w 0x1dba581c72f060a 0x2402582c77111ae 0xd5c4df4b078ad6 0x139c27484c70916) (w 0x1214262894c86af 0x25364e986f2890b 0x4fc30d820d14bd 0x74e0db81d293a7)) (q (w 0x103252fcad10939 0xadc4844ad18882 0x188423785b89613 0x268a585c6250c3e) (w 0x2c363b78769144e 0x2c3e47188710cad 0x2b52588c46f0bdd 0x1eac42d4ad58cb6))) (q (q (w 0x215642a873c9627 0x280a0d0c69d0341 0x2c44c2469d85a6 0x87611e821c930b) (w 0x88210fc23d043d 0x8f410d4221847a 0x179e11e85e68437 0x2a324edc3f513b5)) (q (w 0x58c2424a0387de 0x11e61348478890b 0x2702477c24511dd 0x13ec44c49c184b6) (w 0x16e627e85b89133 0x2b421f7c3ef14e5 0x58c1574a7389fa 0xd4e1a98a0a855f)))))) (q (q (q (q (q (w 0x2a122a3c14f0a8d 0x8f44824a0b82a2 0x5460a887ba920b 0x225213cc23d04f1) (w 0x91c54e47bb847a 0x132627f84c8912b 0x291252fc4f714bd 0x97423c4a4589e6)) (q (w 0x270613289c088f3 0x2a6a518c23d1461 0xfd43ea4a858486 0x2a3611e8aaa8fab) (w 0x19a2072c23d01c9 0xfd4151466989f2 0x2a6e58687628547 0x2bc254ec1b31479))) (q (q (w 0x29cc39e4aab8bd2 0x1d1a539c7390c2e 0x11c40ae4ad188de 0x2b0e0678ac295e3) (w 0x11da586c8e71001 0x235c504488b9116 0x4ec3024a099296 0x239647286288c0b)) (q (w 0x2c5634281350cc9 0x2c5e34081350cc1 0x105a471c13511c5 0xf1c0e08b1991a6) (w 0x181258dca8f078a 0x2572302c8e5026a 0x20221c3c413070e 0x10061eb880f0802)))) (q (q (q (w 0x2c7632e80d70e71 0x28264a58a091425 0x25dc30c8ae70ced 0x28265048b0495cf) (w 0x1502582cb170c85 0x1962010c4390042 0x17c3964b17826a 0x13342208a60963f)) (q (w 0x9ca590cad71442 0x17c31045858b0a 0x8d4067821c9647 0x28461db8a10964b) (w 0x239432481410c0d 0x14bc30c46058c0a 0x239602f86108a5f 0x1f52593c16b1111))) (q (q (w 0x4fc1f44b2981ae 0x11042068b0a87d3 0x1d9c5898760881b 0x55c4d24b0b881a) (w 0x2cae0cd8a2c9627 0x13aa596c55102a9 0x3bc2c044eb88da 0x14f43914b2f81fa)) (q (w 0x67415e4b318de2 0x2cce1ea83a6857b 0xa32157c2af15f5 0xbda189c2670626) (w 0x1f543394b35913e 0x106c50a4b378cfe 0x29d61908a74942b 0x296433a83f90e45))))) (q (q (q (q (w 0x19ec1fc872694b3 0x19f41fc87289673 0x1a041fc872c9677 0x2423e8036967b) (w 0x2cfe030872688fb 0x2d0639c83f70cf9 0x2d0e3a083f70d09 0x2d1633d83f70e6d)) (q (w 0x2d1e39c83f50e51 0x2d2639e83f50e59 0x1a3634683f51341 0x26862b883f910a5) (w 0x2d2e34283f90e61 0x2d362b883f70ff9 0x2d3e39e83f70d01 0x2d4636083f70cd5))) (q (q (w 0x19f434185df0d01 0x2d4c1fb873e96a7 0x2d4e5a78b410bbe 0x2d5639d83f70cfd) (w 0x13a4247816306ad 0x1cba1abc0370792 0x216420d8b5787f2 0x12642e2886d0582)) (q (w 0x1caa42cc4ef08de 0x1a0a1fcc67f07f2 0xcc44c54b5796ae 0xa842e283a50bee) (w 0x110425b88590932 0x2d5c1fc846f09de 0x1cfc1fb868290b3 0xbce17987a696b3)))) (q (q (q (w 0xbbe128825305dd 0x1d7c50f846f0f21 0x1e4622084ef0eaa 0x1e9e00780130af9) (w 0x2d3600780131699 0xa361be83810519 0x1246248842f1235 0x1766358842f0bb1)) (q (w 0xbdc13b885f05ba 0x10bc21884a484ef 0x129620a8036885f 0x1ac637883f50de5) (w 0x2d6e3a083f50e61 0x268600780131341 0x1afe35f83f50d81 0x195a360c1b10341))) (q (q (w 0x21e232ac65507ea 0x195e20982d985b2 0xe924d0c0091341 0x17dc4c583310922) (w 0x2d2c25b84cf0bb6 0xe041b784ef071e 0x104459c89a110f2 0x2cec5ab83f9006e)) (q (w 0xa9e49b82a6874b 0xdc274891706ad 0x24de04d8a3086af 0xd8459e894f0bbd) (w 0xdc20883a506de 0xe961fc8b3b16ae 0x216419d88b71679 0xdc1d282fb054e))))))) (q (q (q (q (q (q (w 0xe9659d89a11672 0x21e42748361124d 0xd5a2efc03707f3 0xa9c19d8357916e) (w 0xe945a585df0822 0xe964d08b39006e 0x177e43c83611239 0x2ce44d083a50826)) (q (w 0x1e443ac43a5806e 0x10b44a087918ea2 0x104c01b836f10f2 0x129417d831d0622) (w 0xe9601b83a51036 0xe9442cc8210cad 0xe9640d8037094a 0x247633683f70db5))) (q (q (w 0x11421381750a8d 0x10dc21e84db08b2 0x112422d81df03b2 0x106c4d1826f08da) (w 0x20a45a082f710be 0x17743c0886d0bee 0xdbc1c084cf0bb6 0x296401b84ef0fb2)) (q (w 0x2d6425b891d168a 0x2d4a213c3a516aa 0x2d3c25b8a5905e6 0x2a9c5ac8b410836) (w 0xe945aa8037084e 0x17243c784cc85e7 0x11bc5a084410932 0xbcc17d831d169e)))) (q (q (q (w 0x296401b84ef16aa 0xbce1d28b59096e 0x109e12982b310f1 0x217c128848110f1) (w 0x1f641c084270aba 0xdc21382f48903 0x19ba2a3ca59168a 0x10421fbc6f307ee)) (q (w 0x2d0c17980370a8e 0x11f45a64547874a 0xdc1be842710f2 0xc442098b4514b2) (w 0xdc2a38b4305e6 0x2d32179c3a514b2 0x21e440444278012 0x109c179831108fb))) (q (q (w 0x296401b84a5168a 0x2ce44fe42f3874a 0xdc17983c71342 0xf1c2178a36874b) (w 0xbbc01b82f3078a 0x220c23b44a5874a 0x1d7c3ae87551642 0x28dc0b381650eb2)) (q (w 0x1efc17784a51282 0xf241d684ef074a 0xbcc01b83c5078e 0x12dc220879285df) (w 0x2d2c45b8b3d1676 0x13bc59c8b571342 0xbbc17d83c50792 0x1a221d2c2f3006e))))) (q (q (q (q (w 0x1d443aa84a58882 0x151e3ac875f143e 0xe5c38b84b70949 0x2439087a70e3e) (w 0x1efc4a085470d22 0xf241d683a5063a 0xbec1798037078e 0x73c51e42ef85de)) (q (w 0xdc18e8276874b 0xbbc5a28a5905e6 0xf1e3ce8a3084ef 0xdc18e884704ed) (w 0x109c5a28a5905e6 0x264423b427785de 0xbcc1d684ef096e 0x211c5a144a58882))) (q (q (w 0x29641798037094a 0xbbc5aa8427168a 0x2d0c25b8688894b 0x110425282fb0802) (w 0xdc5aa8277169e 0x2d1452c82f3075a 0xbbc5a08b59084e 0xf4c43c87e684ef)) (q (w 0x29642138b450f7e 0x105a1e9c2ef006e 0xdc40783cf0b36 0xbbc2138b4505e6) (w 0xf4c3df8a59108a 0x2d42200c2ef04ee 0x8241fb81750336 0x13342f285631462)))) (q (q (q (w 0x11b41b684650136 0xf3c25b891905da 0x147440483551686 0x110420082fb081e) (w 0x2d0413b83d3169e 0x13cc2778b590f7e 0x296417983ad006e 0xbbc213891d168a)) (q (w 0xbb6520801484ef 0x24007801310d1 0xbce456827685df 0xf4e1be88210a85) (w 0x9dc1b2c3650261 0x1cac1fa873a87ef 0x109e46385a48803 0x28d2252c39f0259))) (q (q (w 0x2dc1b643f787ee 0x172613b827d09e7 0x13ca0afc15f1625 0x9dc19f886904f6) (w 0x9ee01b838104c6 0xfd639783f50e7d 0x248a0adc15b02bd 0x6d402b415f8206)) (q (w 0x9da038c07100af 0xe7420843ed87da 0x193c2e186d2873b 0x4bc13b44f38dca) (w 0x17763f482768b87 0x1594179853b10d1 0x1a3432a87ed0d62 0x9dc40786cd16b6)))))) (q (q (q (q (q (w 0xeb446082ef0c5a 0x10041fa841b006e 0x12941b64689968e 0xfdc01b840f04ee) (w 0x170e4ee85c2894b 0x9ec2e184550d7d 0x2d24252809b016a 0x2d1c34483270522)) (q (w 0xdc460840104ee 0xe0c209427b87ee 0x2d241b787f688ab 0xbec01b89630826) (w 0x2d6c177862d07ee 0x2d405b88688d13 0x195c34446bf84ee 0x10041fb8037168e))) (q (q (w 0x9ee13d82ef0c5a 0xbec1b7879110f1 0xfdc01b831d0622 0x1a2620980368803) (w 0x1d7e07e81010af9 0xc4443c86cd0825 0x1e061fb8037062e 0x1fb437f875f025d)) (q (w 0xd543b88a270b92 0x1a244048661075a 0x147443c87810836 0x1b9c3b487630e36) (w 0xc7418887590ede 0x1d7e01b827707ee 0x1d943b3888b0ec1 0xfdc17d83ad0ebe)))) (q (q (q (w 0x15ea3c8c4010d12 0x1af438085650a76 0x11bc24c85c71052 0x9dc27786630ee6) (w 0x4ba2e3c3f705f6 0x16d23cec27712fe 0x55a2dac3f705f6 0x4bc3e988fb0202)) (q (w 0x1baa3cec2770f3a 0x171c20d85b51116 0x171e22083f705f6 0x1dac3b684b70f25) (w 0x1d7c3c884410b8e 0x17243ce86ad0f02 0x151c28e84ef06aa 0xbec2008689075a))) (q (q (w 0xfdc01b827b063a 0x171e419847c8a8f 0x9ec18885510a8e 0x23ea13dc3f7006e) (w 0x22cc4b145478332 0x1ab61fb8037064e 0x106c37787ed0b01 0x41407884b7075a)) (q (w 0x1c7c40d83971046 0x2400787170ad2 0xa9a078c27b04ee 0xfb437f436186c2) (w 0xeb41e586610fda 0x1dbc3b1841b0dce 0x9ec01b86ad0ed2 0xd861b08688872f))))) (q (q (q (q (w 0x3c43568a27072e 0x9ec13b88c707ee 0x1c843568770872f 0x1a921cbc27b072e) (w 0xcac0e4861b00c2 0x99413487270eb2 0xfdc01b84ef072e 0x231c45c857a872f)) (q (w 0x2b72356c27b04ee 0x222c37286fd078e 0x12541fb82fb09de 0xfb413d475f896e) (w 0x1e041d6875e8f03 0x129404d80b70d5a 0xe5c1fb88b30522 0x9dc01b88c701e2))) (q (q (w 0x231c078836104f6 0x3c613d83f704ee 0x2dc36885c30ffd 0x22cc14884a50b6a) (w 0x1bac39083f7006e 0xd8413b88c70ece 0x1db43b987670836 0x9ec1fb80f10e42)) (q (w 0xbcc21340f1872e 0x9ec07882771172 0xcec16c835681e3 0xf2440d8821054e) (w 0x9ec1fb803701e2 0xc5c2a888b281e3 0x1a22153c3f7006e 0x3c4153881b0802)))) (q (q (q (w 0xa9c40d847d04f6 0xdc078831104f6 0x2dc4bf42a787ee 0x1b1c0978131020a) (w 0x26ec3a8841b0b6a 0x59437087550eb2 0x3c418e82a702ce 0x9ec1fb8277006e)) (q (w 0x28c440f869881e3 0x229c2f985630a36 0x9dc32a823507ea 0x9ee4608b5b075a) (w 0xc9c2ac87bf1311 0xbbc358827b0d9a 0xb5c01b80f10c5a 0x2dc41e427b87ee))) (q (q (w 0x1efc2528465079e 0x15640788277118e 0xfdc45988b70522 0x83a153c037078a) (w 0x7241e7435782ce 0xa9c00782531212 0x3c413d87bf06ae 0x1f0406688a284f7)) (q (w 0x12bc04d8419025a 0x158c28d85f71462 0xdf426785e50bb6 0x1a340ef868906de) (w 0x9dc01b84ef07ea 0x18b413d80f107ee 0xa9e35888c105de 0xd8646388ad02b5)))))))))) (q (q (q (w 0xdc34483570bbd 0x9ec15380f11036 0xa9e499888e84f7 0x1efc179879f10d1) (w 0x9ec07882770aca 0x56a13dc27b07da 0x172415d8131016a 0x104c28e8355079e)) (q (w 0xc7407882770aa2 0x21e20adc3f7006e 0xfdc188815b0aa2 0x2dc40c415b806e) (w 0x118c09882bb016a 0x56c13584310e1e 0xc4407882770f7e 0xfdc01b827b062e))) (w 0x15b8bba 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(16,59485062437019639940388342522091995207),(20,1053962173465092266),(21,1531967),(24,7969898747490334834823),(26,7674746338161263214731),(27,1835103),(39,779209057533853835),(40,990887036314665105),(43,112160656171146),(56,7674764354758795935880),(64,111838108835827811588194388),(65,120956816351372),(72,10183021592041931055122),(84,14462490561363849658374),(113,122407096840672632358789126),(114,94904624852840169098043423),(116,1825580289944514897476308764278790),(117,10671595667),(120,1917023),(134,981871590655615111),(165,80273610948643),(168,2028404386284037923462673126735878),(170,873794544776331398),(171,873792345753075846),(172,873796743799586950),(173,2064479),(174,14905419600110310195234),(175,1058466873409265803),(176,873797843311214726),(180,13087703212),(189,1425575),(190,1368198),(192,1950115816007843848),(199,10994520702001000833034),(200,10994736874783114616842),(208,837765199746654367),(209,1053937981860438154),(210,1053944579131490459),(224,8412728724089973784721),(233,131957301559440),(235,1427417850506677007530128195947216313386287135),(242,11289920813158069854226),(243,11289920815357093109778),(245,12483715218),(246,12483723443),(247,12081062034),(269,1414163272303001642),(270,1414163272303001626),(271,1414163272302936090),(272,1414162721943142426),(277,1026923531458674842),(283,95663820357678),(286,516155),(287,711652310518538270),(288,516127),(294,1522279351851835410),(300,14794739153262386675778),(303,11208482951),(313,1468216364308684806),(314,9335137998014477091017),(315,1294431),(316,4722789854223926640666),(319,113263121064070),(326,76473450448213247966970050),(330,1135039612953682121),(335,977395481838755980),(337,57491443542417847953778846112267059206),(339,111833755868118620042059826),(341,12175256455500821782538),(342,12175328513094859710474),(343,9335137998015013798062),(344,1139542662825017516),(346,1085496717511073962),(350,1058470171944280203),(351,981897982156300426),(352,13356005721448725102666),(353,1053962173263995018),(355,1630361895557636173),(364,76472970819353783857455298),(369,108202698242201285848326219),(374,7600716163088030679087),(375,119860593451103),(393,76473450448203351556948162),(394,8412670175645416308881),(396,9335079442422892609690),(397,129206509478033),(401,8412710713539151020189),(411,1522266157712302098),(412,896375582583995310105178890287),(415,119860996235410),(425,8855450582408893153424),(429,76473450479740094625972418),(431,995412625906122888),(432,76171182131343340566995082),(434,1777823),(447,1026940025743884441),(451,8892357587952868016281),(453,1008925627301560472),(455,139104395952333),(456,4722875446258695798846),(458,8412728728488221728962),(462,68010158000120707809927366),(463,14832787611),(466,132506453442731),(481,2515266406971510306941989988876316),(483,1697920285397147670),(487,9298240006267967611082),(489,76473229073770815791104194),(496,9335079443521531822237),(497,1026942225639678146),(499,1135030266232520860),(500,106389641527148872540086289),(503,106390084321065885076029457),(504,4169401060405654708286),(505,38689574254271261716135983),(507,1704031),(508,76472970819353783991738562),(518,7464550728467797449364106854064225),(526,194620672491619),(527,206715971444761),(528,596757225045801650684908077250),(532,309520375071023889232731373602),(535,16175112400),(541,1612416766616059942),(548,1612345298024587305),(551,1966313),(552,1908936),(554,15101296793),(555,517286689427102108695301729244003095109658),(564,123709555335313),(571,14020088509202183315548),(572,8892389116998885998797),(573,4237315833064222388369022851401518292576829506),(574,9335079445721024921794),(576,72846451628440476129558735),(577,1139539912234213546),(578,16980467885),(582,12987016787981905813536),(583,1080994218401956012),(584,9298244509316631060680),(585,1135039063399170220),(594,121509323653215),(600,1878064824006098994),(604,1693423836353724501),(608,2515308503280075497729613917339700),(610,16443605172),(611,16443408564),(612,7708187196958208501421860941693008),(618,113652604423942872016683069),(625,3023201),(629,139104597278829),(633,777497073694557694128294322202),(634,237503102304318),(641,14351864145614343323654),(642,14698143901),(643,14499438098204019736582),(644,14647012050793696149510),(645,14315123789751604543522),(646,14942159955973048975366),(647,15089733908562725388294),(648,15089887040847405711394),(649,3416427),(650,129204361674891),(651,626466576952150700959834169538),(652,3514655),(653,3547451),(654,8412728724089973891266),(659,8264983604474263158880),(661,3514649),(662,3547417),(663,1008919575893114911),(664,3318043),(666,3383583),(668,2547999),(669,12550660235),(670,316941063171404971189557518358),(672,30226244894692669781499910),(673,76473229087284363116740802),(674,120407194804371),(675,102816082387078),(676,3219787),(680,1695939),(681,3547439),(682,3186995),(684,138554573168849),(685,1080977169931051089),(686,1085491219147604166),(687,684627416971264024),(689,3547447),(690,12550660243),(691,13208332681418425950255),(692,14698438810),(693,16980541613),(696,711649014735487006),(697,14647165200672710262850),(698,2028448957264014187361744988487686),(699,14942313105852063088706),(700,80273610948710),(701,80273610948722),(702,1080944184179867760),(703,15052993570294320398402),(704,702641815480746012),(706,1837511533753065478),(707,3187019),(708,1053922586415644778),(709,1693423836421038183),(711,3481935),(712,3514703),(714,16980476085),(717,1026942225639629000),(718,27808651491856696322809878),(720,3514715),(721,1085496717980950733),(722,125903880405126),(724,38689906309194081282752544),(725,13577312604388663763017),(726,15906717905),(729,1139539913509396685),(731,3449191),(732,202317723697255),(733,1612398074985767010),(734,2089335797133173826439968242941962),(735,3481963),(736,104575551798932480008347677),(739,1139534414676066498),(741,3481969),(742,4612122917624927993888),(743,139104597450987),(744,13892149319),(745,3416435),(746,3449203),(747,1612350795918622790),(748,9298244509316631068872),(751,8670996659068286476482),(752,8412728729038447386818),(755,11585118278274758623261),(756,125356406628524),(758,4612203984067756539964),(759,38690238436163497690366014),(760,8043492043707663343646),(762,202317723656272),(764,228707009282110),(765,230906032537662),(766,233105055793214),(767,235304079048766),(768,190773858123838),(769,711652313672720417),(770,711654513233231905),(773,113261375897744),(774,259998541189180248672323338274),(778,113260301303855),(790,125908712800351),(805,1053937981860438171),(806,6420169582762187407393),(811,9335079445721897377986),(820,4612194984015461744702),(835,12550832298),(840,68917073748282960456048834),(841,282270278373146871828672757766),(842,1302591),(846,128657693171867),(847,716158662817660982),(848,1302555),(850,8301953677456122576942),(852,716155360390094902),(858,8412728727938734350530),(862,114852675792881974466011165),(863,981897978598998111),(864,102266259726495),(866,309519165997612314212440637474),(868,113253321924639),(869,123615100291544634567647238),(870,8412728729037172129949),(954,12322934001327489499206),(955,196819561537571),(956,16979435613),(957,13893189713),(958,13893189833),(959,79171682689055),(961,1053965470590042159),(962,123152886472800),(963,123155503693913),(964,1080987066072694873),(965,986403780672577695),(966,12550815771),(967,3449209),(970,8264979067335235330075),(971,13893189783),(972,981886980193509403),(973,227057741840446),(975,129207784169611),(976,576524530286788670),(977,4868288382116490427160224107839520),(978,38689205319405182097276960),(980,3121467),(981,1080943082252017745),(982,8855148803293056737310),(983,594245071879327059109264850984),(984,3481959),(985,316947410622438425180156444710),(986,4280153588489666625598),(987,12081004598),(988,15839617219),(989,63145348290971402350547985950191345693),(990,13893189767),(991,227),(993,113813212455110),(994,2028404384168011861222355525255174),(995,37783101309060161110409278),(996,3416411),(997,11745443991),(998,129205167055014),(999,11142297325370740170794),(1000,4722789855323169898518),(1001,1302675),(1002,12765628834750780792858),(1003,10671562887),(1005,990912328639144093),(1006,16443449524),(1007,13624402059),(1008,8412728728488691384474),(1009,1139543212648317130),(1010,13960339591),(1011,132506252411087),(1012,1302681),(1013,10671571097),(1015,3514721),(1016,132506252411081),(1017,3449143),(1018,1080981022584717456),(1020,79170139242543),(1021,3416379),(1022,981864992377716826),(1023,1134987379708313724),(1024,1008886590141939808),(1025,837749804301860922),(1026,6862904954082770862138),(1027,1058466323049865370),(1028,9335079445721628926146),(1029,139104060448981),(1030,9335079445721024839833),(1031,9335079445721964413122),(1032,16980345005),(1033,1139531116141191322),(1034,131953543463056),(1035,878304192523108507),(1037,14765744323),(1038,9335079443522806939842),(1040,16980418780),(1041,80273610948662),(1042,132506252337354),(1043,76472970792326687528386754),(1044,3416445),(1045,123157382692910),(1046,1253439),(1047,14315123807345938333762),(1048,139100771680409),(1049,2072805),(1050,138550546104444),(1051,102815881175164),(1052,98967590518814),(1053,109411771653779054783848495),(1055,842260551895662682),(1056,13872663182547237085214),(1057,138549069357086),(1058,13960339657),(1060,9335137992517120303182),(1061,15033442358),(1062,1139536064748839051),(1063,1612350795918393382),(1064,13355929156955920621615),(1065,927821796849270862),(1066,940906973449409311594649436220),(1067,8633787858466026315806),(1068,1139534415548522690),(1069,1657393389933256784),(1070,12765561280205473407007),(1071,1085497267870892232),(1072,15033442406),(1073,837756402579324955),(1074,16107962497),(1075,1135030266030686301),(1077,9039931536143424225474),(1079,120409073991837),(1080,10551947470165694996502),(1081,13208332681419164295238),(1082,1417368),(1083,118757322809415),(1084,1026944424662892738),(1085,932336392398241927),(1086,14497112214),(1087,119852807610407),(1088,12550840474),(1090,1026942225639661762),(1091,1134993975368638494),(1092,1053944579131490442),(1094,114363102060679),(1095,1666400589322010674),(1096,128655344099466),(1097,262466865186225991416331452422),(1098,93693780387187691532574747),(1099,129207784136843),(1100,14020088509751603503133),(1101,1139543212648317098),(1102,120410416455878),(1103,8892357580805304344770),(1104,8264979077780931534899),(1106,129207784259693),(1108,8412661165696778182803),(1109,139102986346675),(1110,1302663),(1111,129207314800838),(1112,8264857500385557954656),(1113,8412728729038447247554),(1114,9335079442422691389642),(1115,8892357587952331268290),(1116,14698143883),(1117,1008893187614048303),(1118,16980344949),(1119,16979501149),(1121,15101264077),(1122,10671579283),(1123,14698143891),(1124,15101296841),(1125,1058466322915647686),(1126,139104597319899),(1127,95667175735327),(1128,113259361779743),(1129,8412728726838417309849),(1130,123709823754385),(1131,563013181648863294),(1132,38689205319407381657403424),(1133,38689094629935189986885658),(1134,12765709902292852490266),(1135,104576031414278396255133725),(1136,134702725243050),(1137,86441664356061265778647062),(1138,837748700830187551),(1139,10671595659),(1140,129205167055002),(1141,316941969902793790644325449754),(1142,104576695564619044209549341),(1143,86441664338046867269173273),(1144,1139539913509298381),(1145,12550660253),(1146,38689094494794762149904406),(1147,13577312604388730871887),(1148,1058466323519676623),(1149,11745443974),(1150,316950432568012044583183843357),(1151,123708816728209),(1152,1139544862251368620),(1153,4722789854223926706202),(1154,4722789853673566847002),(1155,1062978719844114637),(1157,940873120095320660024565923891),(1158,9335079445721628868802),(1159,113813010128967),(1160,9298140884736309698590),(1161,9335151504965538218178),(1162,15975159621249294188566),(1163,130307229155533),(1165,9298244509318241714379),(1167,1302551),(1168,102266662387775),(1170,9298172442927037055132),(1172,38689205319407381120532512),(1173,15101239504),(1174,98416962257043),(1175,132506990485703),(1176,316941063208429071974319644701),(1178,120960976576539),(1179,1396198905330753591),(1180,8412701699742960730266),(1181,68917073748277462763585693),(1182,139104396075228),(1183,111225787599529900205940815),(1184,76171182131347190535807180),(1185,262473514573395310948597170186),(1186,109413152407687),(1187,15101296853),(1188,2535581007851665260734022372622370),(1189,576517933217022014),(1190,8265123232005697019962),(1192,120960977551507),(1193,102266259095598),(1194,1080994218401956011),(1195,1053962173465280650),(1196,129205166907531),(1197,8412728728487684751513),(1198,8892357587952868163778),(1199,16980476084),(1200,129205167038618),(1201,1085492869623152834),(1202,8670987648019868237962),(1203,123709823770769),(1204,87421711753270),(1205,102814606041212),(1206,1026944423991722129),(1207,4722875446258695864382),(1208,12550750355),(1209,11543978038),(1210,11745443879),(1211,711654512695975969),(1212,76472970792326687394119834),(1213,13651113095330338922551),(1214,16443138194),(1215,1053944579131400326),(1216,102816082509963),(1217,123156980039743),(1218,87421308977176),(1219,1058470171944542378),(1220,8707921672962785788108),(1222,4722789855322632962086),(1223,1396179110363324454),(1225,1080926589241925649),(1226,123151745146919),(1227,8412728726288862822557),(1228,98416962224275),(1229,139102986543277),(1230,16913268865),(1231,8043618173089700003978),(1234,9298240006267967209642),(1235,86871082917935),(1236,927828394321231919),(1237,113260302041135),(1238,13577380161131920351249),(1239,34231393810884068181906870472183898134),(1240,9298240005716868702286),(1241,8855274911783164182555),(1242,871548477895258300936769241117),(1243,163425616307353245215308726278),(1244,11744985104),(1245,12081004658),(1246,15302295727),(1247,8634067138824709456076),(1248,132506252288153),(1249,102266662387770),(1250,986407078938722451),(1251,7158178967197911695494),(1252,1139539913509134509),(1253,12550840490),(1254,1135030815786868892),(1255,8264857502583775559738),(1256,702645111263797276),(1257,6346369091270420471839),(1258,1139542659670909103),(1259,96217670443142),(1260,123708816728212),(1261,12322906976431257542726),(1262,96217670541451),(1263,684626313499500568),(1264,63229100056630),(1265,132503232036894),(1266,193138595101796551330933850118),(1267,71032730812578761746538634),(1268,1085491219281461295),(1269,1053962173465305226),(1270,1058470170803527855),(1271,1053929733778129002),(1272,109411071762566),(1273,8633787863964255625246),(1274,139104328958133),(1275,12080783414),(1276,8412728727937257545882),(1277,8412728728488557273282),(1278,1026944424058912962),(1279,68917073707745065244672172),(1280,716156463526002742),(1281,12765583798204147130397),(1282,13208386729564038815782),(1283,8670996655768946098330),(1284,9298239947435236065342),(1285,247607957310063223079140941863),(1286,8707921672960638042284),(1287,8265069165717538734161),(1288,14020088509200706527261),(1289,7651336297),(1290,109412029908202684592807978),(1291,1085496717980950735),(1292,10603716638),(1293,1294399),(1294,8412728729038312980637),(1296,138550546104437),(1297,1062978719843836079),(1298,15235186860),(1299,138554572185712),(1300,981870489063276637),(1301,990912328102273181),(1302,1135039063265132714),(1303,120410617364555),(1304,1396179110363324438),(1305,10201063448),(1308,98967590469656),(1309,128654941454442),(1310,125356406571179),(1311,113254932537383),(1313,981870484633411611),(1314,1425471),(1315,113259362271279),(1316,1053944571010342955),(1317,3579091739247529934880),(1318,67707889381477186628796509),(1319,123157383315552),(1320,702645114417979425),(1321,8117486221324723585168),(1322,3579091737048506679328),(1323,711654509138894875),(1325,6862891406993494630427),(1326,1008885483583037465),(1327,911161652015245346499417505826),(1328,12081004646),(1329,1630433370859986986),(1330,86871083204655),(1331,37783101309056862575353898),(1332,1053900590612340775),(1333,13825065023),(1334,122408351372412926619615298),(1335,123315045737123898500644930),(1336,1914089222441812010),(1337,13577884622017230807130),(1338,1085487920612253835),(1339,117570471175457090184601610),(1340,227057741840443),(1341,1085497266528706761),(1342,68916815309192501853913243),(1343,8412728726287990104209),(1344,8412728714190879137937),(1345,8117486226273532616848),(1346,1396146124410445865),(1347,68917073730263064254103705),(1348,95118293155988),(1349,68917073743777711762563266),(1350,11585037196439035723823),(1351,8412728728487013326993),(1352,38689869402176441069002778),(1353,960671695881713977011655163933),(1354,16980345013),(1355,206715971575911),(1356,316941969976580762539573641245),(1357,13651725653608265285682),(1358,130307430187179),(1359,1396203299820462118),(1360,14942159963120948469778),(1361,132506252443793),(1362,15100223569),(1364,581900735574761486513669161099),(1365,125356876398764),(1366,1080950781652107311),(1367,702640709861367836),(1368,86869069652015),(1369,79172487995423),(1370,9335119933581074186256),(1371,316946805790553200696800821280),(1372,1080977170870698031),(1373,9298140877039728304144),(1374,8855419025868774957083),(1375,123314123386407213708361757),(1376,927843788423381039),(1377,6862837339606898417691),(1378,316941969976580760890507526170),(1379,79723989368913),(1380,134705476690092),(1381,981886983952621703),(1382,837719562094108699),(1383,8670987635374142374026),(1384,8634085101539662078048),(1385,8855491110951476633678),(1386,98967590502428),(1387,131953476337776),(1388,15302295723),(1389,108203104088588605979025455),(1390,13873032535991603069034),(1391,13873032509603324002362),(1392,1134993977180651599),(1393,1139544862251368629),(1394,6862837367096501084191),(1395,1008893188419747873),(1396,119858848432218),(1397,810731502320230431),(1398,702645111263338527),(1399,711654513232846881),(1400,1000289707918863523600560095266),(1401,98967590404112),(1402,1134990677303369817),(1403,837753100084912186),(1404,12080783472),(1405,76473450479738993033724076),(1406,9298140900131283918875),(1407,47524322875161557932398246693529968662),(1408,936857584748593199),(1409,927820695726727249),(1410,8855148809893817745441),(1411,139104597442794),(1412,71032730817082911062605962),(1413,911200040096166680830579449953),(1414,8264857503684092805216),(1415,708167594684214036332414230550),(1416,316950433269073898224575283262),(1418,9297870667660967288857),(1419,8264843959342521901081),(1420,8412728721890614984857),(1421,8412728727937257513105),(1422,981870487519322139),(1423,1080977167783026705),(1425,1080943082922958879),(1426,11585118260681968443421),(1427,1053944579131260967),(1428,104576031414278396255363101),(1429,9298240006267967332527),(1430,932341339932147846),(1431,6899798441129537486876),(1432,36225641522069693489464406637807919126),(1433,1139531116342124698),(1434,8892357580805170053314),(1435,856725236946700783730016108570),(1439,125907906191377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ee06581fd0131 0xfda179c47f1311 0x56c01b83578cae 0x12943cf86be872f) (w 0xe5c40787bf0522 0x56c1fb8277006e 0x3c6177862d01e2 0xf24410881b072d)) (q (w 0x3c6078803702b6 0x154413bc8331011 0x56c01b83f7081e 0x20841ab42ef81e2) (w 0x154401b815b05de 0x3c63cd803781e2 0x56e27e84f70ee1 0x1cea177c6010fa9))) (q (q (w 0x17c30b435790aa 0xdc59880370a7a 0x18ec52e8676872f 0x1fc436643c58c06) (w 0x98413183e487db 0x1c94177874687cb 0xfd60e8860e85df 0x217a177c03705dd)) (q (w 0x105a16ec2d705ba 0x5c410443f78652 0x109e17485d68803 0x29e2043c08703d5) (w 0x27cc34044a5806e 0x13be1068834899f 0x13ba2dac0371251 0x2b443a444ef839a)))) (q (q (q (w 0x1c8c181873c8b87 0x25405680ca8b93 0x19cc18186808bbb 0x17ce27e872c8bcb) (w 0x1cf22fbc4fd0ed1 0x13fc527460189fa 0x18b627e86808c07 0x1cca32ac1370029)) (q (w 0x71c1e2465789fe 0x1a361c0880e8d13 0x19943b688df0d09 0x5d430746998e62) (w 0x3bc3f546ad8c3a 0x1cac569845a8d63 0x170c3a6445b8e62 0x1afe0cc81568b87))) (q (q (w 0x1b1e3b181750dcd 0x1eba2fdc0370bf5 0xdc3d146d186e2 0x1c9640a820e8e1f) (w 0x19fa3a8c03711b5 0x1ea42f345f18be2 0xdc2d4475f9422 0x4ae01b812a8b53)) (q (w 0x101a205c0370815 0xdc1cc4407806e 0x102601b84088733 0xe6a202c0370809) (w 0xdc175439b806e 0x1e0601b88d885d7 0x1f423c8c03711ad 0xdc3d04793806e))))) (q (q (q (q (w 0x13d601b84f48f37 0x17fa2fcc0370bf1 0xdc2fe45ff806e 0x1e7601b89048bfb) (w 0x1eea3d0c03711e9 0xdc11b47a3806e 0x1e9601b87a4846f 0x17023d3c0371261)) (q (w 0xdc3e345c1806e 0x1ebe01b87b28f53 0x23ba3d9c0370f69 0xdc2f747b5806e) (w 0x1eee01b89528bdf 0x240a2f6c0370bd9 0xdc52a47c1806e 0x1f4601b8a4a8f8f))) (q (q (w 0x115a3ecc03714cd 0xdc1f94457806e 0x19a601b866887e7 0x13220ebc03703ad) (w 0xdc54c44c9806e 0x1fde01b898c8fdb 0x9e240cc0371589 0xdc5484279806e)) (q (w 0x20f601b896e903f 0x2c42423c0371411 0xdc5874855806e 0x21b601b8afe90d3) (w 0x26d2441c03711c5 0xdc4a5488b806e 0x229e01b89ae9147 0x2ada460c03711f9)))) (q (q (q (w 0xdc1c848d7806e 0x14f601b853c8723 0x1b3a01bc03707d1 0xfa6311868300ba) (w 0xbd246cca470d9d 0x8d437d48db9236 0x27a411b48e38cba 0x23d6035867091df)) (q (w 0x8da47ec8170ad1 0x72418e861b167e 0x23d4383490383a2 0x4ac4388a5a91eb) (w 0x241602e823690e3 0x1882115ca7d0455 0xddc2bf4909963e 0x2d42bd437386e6))) (q (q (w 0xdde4738131016e 0x171420482cf0939 0x143a48cc3090b4e 0x1d42ba409d813a) (w 0x2ac2bd4075869e 0x2a5410740ab815e 0x50c0588644815f 0x26ea1a7c3770cc6)) (q (w 0x248e0e6891d841a 0x4f409f86230c8a 0x188a1a7c34f0d06 0x249e09f89239246) (w 0x249c494c1310d05 0x4f44944927869e 0xd3e1a789270c8a 0x29fa493c3770d05)))))) (q (q (q (q (q (w 0x1d7447fc8ff10f2 0x24a61a7874b0e3e 0x188c322813b124d 0xac38049299252) (w 0x10042144931847a 0x133424c80bd06f6 0x1c743b28a13108e 0x158c26984950d5e)) (q (w 0x3c42ed85c509ea 0x191417d86e91262 0x15dc17f849c86f7 0x252426f823902ba) (w 0x113422584bf097a 0x228c3cd85c50bd6 0x1c743ad893101e2 0x10541b783ad0d5e))) (q (q (w 0xd3c3a5837b082e 0x8e639789290cc6 0x1d7420b868d0829 0xbfe1a7874b0e3e) (w 0xbfc0e083d7128d 0xd3c3a5871f0eba 0x24a433181410c46 0x25b411c87730c8a)) (q (w 0x1d2c38f875d09fa 0x198c0a08623069e 0x1dba11cc6451252 0x188c11c82ff83a2) (w 0x191449486630282 0x8e40e7891c8473 0x7340e288d886f7 0x100638f875d1012)))) (q (q (q (w 0x544380810112c1 0x1454367817302da 0x10043b9885b0ed6 0x158c2e2820902d6) (w 0xbec3c984f501e2 0x2ac0638039082e 0x1ba427e81310136 0x1d2c38e875b105a)) (q (w 0xdec3b78239069e 0x3c42f540c7834e 0x8e4063891c834f 0x188c09b8662818f) (w 0x234c48e81cd13b2 0xd3c3a5871f0eba 0x31c34182390192 0xf6428e8a4686f7))) (q (q (w 0x1b3c31181370cc6 0x104c20b81c5039a 0x1c7c3ae891d06f6 0x1a0c11c834f0e96) (w 0xe241fb40c7818e 0x2ae05581308473 0xdb21a7c18b0f39 0x66c47d437b84fe)) (q (w 0xafe16982be8803 0x8da225c9cb0d0d 0x16843ea44df8386 0x6bc0d6821e8a2b) (w 0xe3e1ed838e835f 0x104a2bbc1c10829 0x1a4151482d87be 0x234e0ef820a8547))))) (q (q (q (q (w 0x32a46cc3f71219 0x1fc448640998132 0x24a63dc8716921b 0x24ce00780130029) (w 0x21a643488710de5 0xb4623182d11311 0x136a438c0f10b89 0x237c2c041a7834e)) (q (w 0x237e004800f0e2e 0xe1a258c4b10bf1 0x101a1c3c9c10d9a 0xa6404c49478766) (w 0x16fc2fe409984c6 0x11bc27c81a68533 0x25261868408834f 0x252e5478239101d))) (q (q (w 0x257a4a7c3b50731 0x16442ff49538b2a 0x25b6066839892c3 0x13924b7c0f10bb5) (w 0x192c111498b8986 0xecc2da464b844a 0x264643c8410931b 0x268611e802b0da5)) (q (w 0x1ec1a1803f0ae9 0x168440c85c110ba 0x33c3d085ff0036 0xa1e2da8781050e) (w 0x1f12155c2c50555 0x87c01e801b030e 0x8f42fc87fb0f42 0x170606b83988aeb)))) (q (q (q (w 0x1f1627d83c10b69 0x23ea4a7c0d7129d 0x277409849a38306 0x26be3e98823025e) (w 0x4bc34fc8ad0d3d 0x1f5c45c8822936b 0x26ba2a2c6310a8a 0x12dc2f747d7915a)) (q (w 0xc9e19388b2935f 0xbd417b82930b35 0xf4e1c083d28b37 0x117a4eec9f50561) (w 0x166c20a42998532 0x8ae106822a93d3 0x27ce39e80e10dfd 0x219248ac91509e9))) (q (q (w 0x106c3a24a09839e 0x174c25b84ae943f 0x28244af85f90e9a 0x28d60b1822303aa) (w 0x144c42881cf0b85 0x282426285f909ca 0x6c451a86f502c6 0x13163a58747036e)) (q (w 0x260c2628a1f0e95 0x13160e287470d86 0x2052428c1df0f39 0x2a74225498393aa) (w 0x1c524a9c98312a6 0x1c56125824f08b2 0x260e15d819d08d5 0x28624f4c9e90fcd))))))) (q (q (q (q (q (q (w 0xadc5544245848a 0x8f4050853c9413 0x28d60ff89ba943f 0x3bc113888115b1) (w 0x29060fc8ad8946f 0x181a494c47f1251 0x126a4d6c681135a 0x126e3408685099e)) (q (w 0x19da4cdc3db1335 0x283c3a449119222 0x1934361455b8ab6 0x16a627f85a88c9b) (w 0x2a6a29ec23d0a79 0x17ec2e585d51616 0x13fc37a46c38bfa 0x1c9c383826c941f))) (q (q (w 0x552525c329063e 0x4c4042802713ae 0x286417c8551025e 0x12c0128802810b) (w 0x9611e812f0262 0xacc0978a83021d 0x70c0268891056e 0x1be44de81c5004a)) (q (w 0x963e9823d038e 0xbec24f84410df5 0x167c09885cb111a 0x12c37988030732) (w 0x1f4c09780cd0742 0x72437f8025075a 0xac11e82a109e2 0x965358a19010a)))) (q (q (q (w 0x90c012802b0d71 0x9612089a1047a 0x2b5a042c7c305f1 0x145c20a42b389fa) (w 0x172e27b88348a2f 0x1ae618e842f13d1 0x18623e1c4f70ee5 0x145c404488d89fe)) (q (w 0x1a1a28bc31d085e 0x2554247880982c6 0x227613e889c9123 0x2a721fcc3f90825) (w 0x99c23c49558862 0x29560808b2e88f3 0x222a192c3251495 0xf7c20a488b89f6))) (q (q (w 0x1f3e12187ce9497 0x251a4a4c5011291 0x140448c494789f6 0x9ae13583189233) (w 0x21b218cc42f10bd 0xc742404247848e 0xb7613082dc8903 0x26242fc01311bd)) (q (w 0x13e442a40998536 0x215627d88c089f3 0xdea1c8c4fd0721 0x13f426a437b8162) (w 0x103627f840c89ab 0x1b0a423c15b108d 0x8f414346c389fe 0x20f627e883c850f))))) (q (q (q (q (w 0x26ba134c26905b9 0x3c50442dd89ee 0x17de2fb8adc90db 0xc4a460c50111ad) (w 0x103c16c431384ba 0x103e106800685b3 0x196246bc20d15b1 0x131452748df81ae)) (q (w 0x26be27e8620898b 0x2aaa504c4f70c49 0x131c5834a599066 0x198252dc81107ae) (w 0x13f437f4a5d89fa 0x1eee4d587ba94cf 0x18ea535c1c502d1 0x262253ccaef162e))) (q (q (w 0x28436d4a7d8926 0x2843c94a7f8c72 0x1a643a04a838c76 0x1b7454186768d33) (w 0x1c8c07086f09507 0xed414347238ce6 0x25be4b78840850f 0xf12548c37f0bb9)) (q (w 0x25542354a99841a 0x51c3d2495588c6 0x28a65148772953b 0x137e0b5817509bd) (w 0x10861ac83e30841 0x1e4a553c3030dfd 0x23244354aa98136 0x1d7a416c3df105a)))) (q (q (q (w 0x11b418c475f83be 0x28640e488ef05ba 0x1a0c4078685075a 0x1a02435c67b0ce2) (w 0x210c50c886b12de 0x19ec338880f110e 0x8344f148438d06 0x195632a858090d7)) (q (w 0x2400780130ce2 0x186c09b865a91df 0x1814477880d0cf6 0x194c0e089fc92df) (w 0x2bcc09b8ad48383 0x18140e2820d1072 0x182a4f1c3df038e 0x25be4f183df12de))) (q (q (w 0x58c4f1c4c709c9 0x286640883d7036e 0x3460688a570ca1 0xf7c32d8653101d) (w 0x1be4377880e94af 0x7340e789ae8df3 0x290c06886f29557 0x290e0c5827881a3)) (q (w 0x21e255bcacd0db5 0x8421b447988f2 0x1bf420d86fa8043 0x27864f086e4958b) (w 0x1d2566c18b0f9d 0x1efc2354ad18516 0x11fc48382f295a7 0x1f045058278920f)))))) (q (q (q (q (q (w 0xc161828a9c9417 0x209221fc43f0b75 0xa743f344918922 0x210214ec44f08a2) (w 0x9c4ab444f910e 0xe641a2824c804f 0x17fc44985a10736 0x93601285011032)) (q (w 0x19721a2c0030a8d 0x13f407885db0b16 0x2a1c2094451896e 0x1ea43404501882a) (w 0x51c00a45478d0a 0x162e05a80b7130a 0x26322ddc6951435 0x26162dd884189f6))) (q (q (w 0xc9e4b1832713f9 0x4bc05b81010af5 0x297a2bdc5650262 0xc744f4487190e2) (w 0x7bc07e892c931b 0x26ea1f4c3e903f2 0xfa60f483e9039a 0xfa4496c1f903dd)) (q (w 0x26ee49884f487d3 0x248e367805d1245 0x1a0c09781010155 0x1e343d040ab9246) (w 0x1ba405083e91262 0x19142bd8683018e 0x1dbc27e80ab8156 0x1e362cd84168af7)))) (q (q (q (w 0x892491c3790c89 0xd6c48649e981f6 0x1f0c0e7838f0c96 0x15ec05584ff0e96) (w 0x2ae38f875d07d2 0x1d2c3e1871f0a2d 0x28d427343e989fe 0x297e0e88a468af7)) (q (w 0x1dba1f4c6cf07d2 0xce21f4c3e909fa 0x54428681af0b62 0x4bc066879d03ba) (w 0x5b402e805b0d06 0x1abc3fb8acd02e6 0x62c374875b0e3a 0x16fc4dd851b0aa6))) (q (q (w 0x1d920a8c9310bfa 0x154c38086e9159a 0xddc53243399376 0x6c4494a878d9e) (w 0x77402282c90412 0x1e9c35e82791416 0x1dcc51482350bce 0x1ba43ad871d0d5e)) (q (w 0x1c0433180d70672 0x13d428d85630e7e 0x11649885f91052 0x1d74022848308f9) (w 0x1b3c19c876b0e3e 0xb841f480ab150e 0x1b3c0558a650d82 0x822022c6cf148e))))) (q (q (q (q (w 0x1ba427a85631416 0x77638e875b1262 0x1dcc46c868d09cd 0x7340ee8235146a) (w 0x35c38f875d123e 0x2ac439f87010cc6 0x774035892683bb 0x11a42cd896683bb)) (q (w 0x1140ee872f063e 0xfa405586cf0eba 0x2b34126876e808b 0x42cb86e903a2) (w 0x2943b2871d0d5e 0x1e842a9801b00c6 0x1ba449880c709ea 0x1d2c1f486cf01c2))) (q (q (w 0x2ac3808683008a 0x1b3c3418ab30e7e 0xeb4408857a83bb 0xde42e687810ee6) (w 0x1fa432280c71262 0x1d2c1f481dd0e7e 0xb943f641dd808a 0xddc33183b50f4e)) (q (w 0x1ac0ee424d818e 0x93434143778d9e 0x1143a581dd06ee 0x1c04367873f07d2) (w 0x204448e40458156 0xf04282866283bb 0xeb402281dd0ee6 0x31c2da87a51246)))) (q (q (q (w 0x2c0a063c93109fe 0xb84063830305fe 0x291a063c6cf1562 0xb8422a88b30472) (w 0xfe20eec75d0e3e 0x93638f875d0792 0x1e6c25f84bd10e1 0x105420982fb06de)) (q (w 0x1f0c3b9871d0d5e 0x31c3a58931049a 0x82217fc76f008a 0x5b44518181017e) (w 0x12fc25e84290d8a 0x198c11a86bd09ba 0xeb445983cb0502 0x1c74357876f05fe))) (q (q (w 0x20a427a85630ee6 0x1c0412687c30bf2 0x1ba43ae871f1262 0x31c3a581dd0c8a) (w 0x297c36780ab008a 0x2c2205fc6cf05c2 0x6063df80c790da 0x2fc39780ab0eba)) (q (w 0x13f40a841dd808a 0xce2126c76b0e02 0xbfe3b5874b09fe 0xbfc28b87c302a1) (w 0x1c0438f824d0ede 0x2ac36781dd0ed6 0x259a0a8c0bf0e5e 0x13fc3a587c30792)))))))) (q (q (q (q (q (q (q (w 0x154c3e7876483bb 0x6043b589bb0316 0x1ba4367875d03ba 0x2fc39780ab0e02) (w 0x5443114045808a 0x1ec1cd4045808a 0x17fc2d080db0f42 0x2fe15088dc8157)) (q (w 0x5460ce800311f5 0x23820c0c3030f89 0x284c24f419d8336 0x26e40e4899283bb) (w 0x2741b9424d808a 0x7240ee876e813b 0x24c407885c5008a 0x1120eec24d09fe))) (q (q (w 0x11b44c440458392 0x105c17d849e849b 0xdbc2e281dd0e96 0x13f4220883d01e2) (w 0x1dba0eec7651262 0xc62022c1dd008a 0x191a0eec261090e 0x8d42f642ff8f22)) (q (w 0x69e25b81a68673 0x12d425b89130c8d 0xe041b78a330f66 0x114321863d0c6a) (w 0x77417f43778c7e 0x22dc319823d008a 0x18d443c837706fa 0xa320eec36f0c7a)))) (q (q (q (w 0x18d41be8377116e 0xac3cd428d8c7a 0x191c27b81dd06de 0x12dc02241dd851a) (w 0xa3432381dd05ff 0xa3643a864a83bb 0x18bc0ba820503aa 0x28cc27a85630392)) (q (w 0x191c31f84f70c62 0xeb4251841086ef 0x288c25b846d0bde 0x13dc0ee87bf008a) (w 0x277a1f4ca330c8e 0x120420886370656 0x1f3a214c1dd0c7a 0x136423684650306))) (q (q (w 0x154c2f58429075a 0x13dc3df84f501e2 0x18bc3188a330c8e 0xddc32382ff07d2) (w 0xfb431343778c7e 0x18f41d684dd046a 0x17ac20981dd0c6a 0x191c27b81dd01e2)) (q (w 0xbfc1bb8633047a 0x25844ed43778c8e 0x18d431e890c87d3 0x18fa1bbc1dd06ee) (w 0x171427e849f0882 0x77420b82fb01e2 0xddc32184fd1466 0x1394236883a83bb))))) (q (q (q (q (w 0xdde3ea859f0b7e 0xfb61d783b1105d 0x239c45680eb0abd 0x75e0c581d68853) (w 0x77c42889350961 0x11960ff8aea88ab 0xffc1b886c50991 0x12dc3c884cd0806)) (q (w 0x3c42f585db0b4e 0x13fc1a743ff89f6 0x225c3e586410c5e 0x18ec02281df0f7e) (w 0x12406681310c62 0x157c09781010c66 0x18ec57787d3115a 0x12740178ac688fb))) (q (q (w 0x11b41f081190abe 0x1654273895901e6 0x119448086431102 0xf140e681d1041e) (w 0x13fc31a863d15da 0x2962017c1230c76 0x3ce0e481c513aa 0x46612b825313d9)) (q (w 0x192c15881fb1201 0x102e27f840a88cb 0x12065578ac30f41 0x12f6486868d12c5) (w 0x172a264c4f70e41 0x13dc39844d982ce 0x7440308a0889bb 0x13ee27e86e689ef)))) (q (q (q (w 0x17a2219c4331591 0x157e0e781f91066 0x157c0e781f90b95 0x15ee05081dc8abf) (w 0x21e043899903d5 0x2aaa0f5c55f02b5 0x18b40fc82b300ba 0x2864418459b8abe)) (q (w 0x166c0fc8087041e 0x21e2af886503d6 0x13720f5c3c9074d 0x136426ec4f7131a) (w 0x1c1a26cc99d039e 0x13de12882530aba 0x136427b868d121a 0x157e26c8849085e))) (q (q (w 0x157c41084f70979 0x83430144f789b2 0x13fc3c1455f839e 0x283a27fc4f70422) (w 0x6ec2af84ff051a 0x192a146c4f7010e 0x74444644f7839e 0xdda27fc28d00c2)) (q (w 0x68c11186ef01ae 0x3c38b87090ca6 0xa3426c80870376 0x10541d684e1097a) (w 0x10c424485ad1496 0x2642043c4d909fe 0x16b404383c91036 0x13fc26c8431090e)))))) (q (q (q (q (q (w 0x13942ca84c6810f 0x21c26c84ff1016 0x68e1e4881a810f 0xa364d780610be5) (w 0xaca1bbc1ff0565 0x296a243c16702ca 0x2c1c432837703fe 0x1f4c4cf4489810e)) (q (w 0x21c244815a898f 0x56c0b384dc810f 0x136627e86428913 0x203c45b8a7b04e9) (w 0x24f43dc880b0792 0x1224043816708fe 0xf5c4ff89fc84eb 0x6ec0b3816307b6))) (q (q (w 0x235443c44898912 0x20540b384890826 0x1c6a244c1bb04ea 0x9d613a848909fa) (w 0x132427e89290e35 0x9d4107448988a6 0x289452c8afa84eb 0xa32264c0870376)) (q (w 0x121c0ad894b101a 0xa36043848904ea 0x1322243c20d0b95 0xa340e78487041a) (w 0xe6432b427584ea 0x8943e480cd0742 0x1f3c2198a0d0a9e 0x13a42e783ad039e)))) (q (q (q (w 0x218423f884b0376 0x1f8c150889b0306 0x21c13a899d10ca 0x72411b40878f7e) (w 0x9d643284f1010e 0x7240e289d50565 0xa362788087046e 0x7240e289f50565)) (q (w 0x10ce2788087046e 0x8dc0e481c506ed 0x2b4a1bbc4f1010e 0x77c11084878306) (w 0x14dc15087fb008a 0x13ec05088830b3a 0x13640a08433075a 0x35c0e389af041a))) (q (q (w 0x299c27383df14ba 0xddc4668601051a 0x7140e482b304ea 0xace2788087046e) (w 0xacc3168151098d 0xddc46684e707be 0x72414682750866 0x9d62788087046e)) (q (w 0x8dc13a81c902b5 0x1fe2043c4f1010e 0x13d20adc6d913ee 0xa362b18275810e) (w 0x21cc1f442b38416 0x26dc2a582710ae6 0x16dc1528299031e 0x242a0c7c0870bf6))))) (q (q (q (q (w 0x3c43e087510bd6 0x274c41c4377810e 0x1226468866c8867 0x2452264c0871551) (w 0x90c42881df037a 0x18451f44d9810e 0x26c26c44dd8d5a 0x13860978131019a)) (q (w 0x18402286870c22 0x26ac0b1815b0362 0x138437844f1839a 0x26ac0b180450d0e) (w 0x13c40b1815b0362 0x22fc3c0415b839a 0x6c604383790f36 0x1342203c087080d))) (q (q (w 0x21c26544d1810e 0x133604384cc8997 0x126224ec0870939 0x21c26d4499810e) (w 0x1026043840889b7 0x127a202c0870809 0x21c25c449f810e 0x138604387808973)) (q (w 0x23aa278c0870f25 0x21c35244f5810e 0x3c604380f089f7 0x17ea27ec0870f35) (w 0x21c2fc44ff810e 0x152e04385fe8a6f 0x1e722a7c0870bf9 0x21c3d0455f810e)))) (q (q (q (w 0x166e04387a28b2b 0x1eba252c0870949 0x21c3e0459d810e 0x115e04384568b3f) (w 0x1fb21f9c08707e5 0x21c3fb45ad810e 0x11ee043847a8b6b 0x9e22e5c0871031)) (q (w 0x21c56f4279810e 0x179e043881e8b9f 0x229a2f7c0871145 0x21c29e45f3810e) (w 0x17e604387508a7b 0x21421cbc087072d 0x21c2ba45fb810e 0x17f60438a1e8aeb))) (q (q (w 0xa1a14cc0870531 0x21c4d64287810e 0x126e043849a8bff 0x1c3a258c0870961) (w 0x21c1a74601810e 0x180e0438a82869f 0xbba311c0871485 0x21c43842ef810e)) (q (w 0x113e043844e8c4f 0x2aa182c0870609 0x21c1f440ab810e 0x75e04381d687d3) (w 0x120222ac08708a9 0xd4c19f4087810e 0x3f408089c686a7 0x66c11381190336))))))) (q (q (q (q (q (q (w 0x2bd43a64119915a 0xedc28a854a8903 0x2b6434345158b76 0x7244ea462d8b4a) (w 0x14543ff862d0c5f 0x162441f8a55019a 0x40459688530232 0x3f609780fd115a)) (q (w 0xedc11a8457043d 0x179c02240d781ae 0x87e0ef84f08233 0x115e2a7841b14e1) (w 0x18b601287290e56 0x18d637e859d0df5 0x1a0433b87ad0939 0x2a340fb84b08c6f))) (q (q (w 0x191613a851b03b6 0x20e0418111023d 0x1b4a088c4411409 0x195e37e86fb15b6) (w 0x2c32331c3ad09c1 0x23043784683915a 0x1b62352c6ff0dea 0xd3a357c6e71182)) (q (w 0xe7c1b646bd83be 0x1b3e3c886ea8d8b 0x1ba60a283f50dcd 0xdbc4d084e107e2) (w 0xfc434686dc87e3 0x1b8436b864f0db2 0x129c3d943f1875a 0x1b6c37385f90bae)))) (q (q (q (w 0xa4c136881d0626 0xeb436b86e104de 0x13fc2db835906de 0xf8c17b43138dc6) (w 0xfc418986e10dae 0x1b4c19c86eb019a 0xc4e4d083ad0c9e 0x50c33687eb0c61)) (q (w 0x1a3436e84e10272 0x1b8418983390dd6 0x26841b783ad0dae 0x198a189c6d30c9e) (w 0x1b8434686dd06de 0x25ac30743598dae 0xd640a181450c62 0x1b84269868d0dba))) (q (q (w 0x50c42a43598dae 0xdbc1ac86ce87e3 0x115c37143598c9e 0x23840ce81830dca) (w 0x139c27487dd08da 0x26841ac836f0d9e 0x266c1c78464833b 0x2574373438f8a86)) (q (w 0xe3c37584b70f66 0x1b8443c838106fa 0x6741ac836f0dae 0x1ba20cec6e31342) (w 0xdbc25b88550f66 0x1f721c7c9a10c9e 0xe3c37584e703fe 0xd64371819d0dba))))) (q (q (q (q (w 0xc4e189819d9342 0x26841acc36f0f21 0xe3c16c86ea871f 0x1b5c3708313082a) (w 0x11960c18298871f 0xb8a1c5c2610715 0x61c25d82ab0c1a 0x115c0408459031a)) (q (w 0x16dc34586e313c2 0x153c2df84ff0baa 0x20bc2c382590b2e 0xb8e22986d50dbe) (w 0x1f1a253c8c10dcd 0xb8e140836f05c6 0x1b941ad88cb0d5d 0x1b5c370829305c6))) (q (q (w 0x1b6c1b787c705f6 0x23e41ad86ae8527 0xb8e1b786d70dc2 0xb8c37289e108b1) (w 0x9b419d88270542 0x13a4236838b0526 0xed41df83bb0db6 0x13842df86eb075a)) (q (w 0x1b5c370854f07e2 0x67436989a106de 0xe3c36e81430176 0xf0419c40bb8c9e) (w 0x13a424589728527 0xdfc14986eb0626 0xe3c36e80bb0c62 0x1b5c370819d0da6)))) (q (q (q (w 0x19b205dc9a10c9e 0x67609c81430a8a 0x1052149ca1b06b1 0x1b8436b83df05b2) (w 0xa4e05d82930dd6 0x47c149869f0175 0x10541be826d05b6 0x2ec36b86e11192)) (q (w 0x47c1ef86ce823f 0x47e05d89a106de 0xd64375838507c1 0xeb4270813d0c62) (w 0x2ec1b786d70dc2 0x19b44d0811f0dba 0xdbc45e84fc8527 0x26841b786cf05b7))) (q (q (w 0x50c36e42938526 0x1b841f0880f0c9e 0x20f437142e38dae 0x74437383790627) (w 0xd664d081470c1e 0x504307868d07ed 0xd6436e83df0c9e 0x1b5c370863105c6)) (q (w 0xd6e0e6897285c7 0x1edc0e2815b0d6d 0x1b74406815b841a 0x1b841ad860f028a) (w 0x1b8a1bec2e30dae 0x73c373830d0722 0x1b7417189a112e6 0xdf61be864f07be)))))) (q (q (q (q (q (w 0xdf41c5c35b0c1d 0x280409842e385c6 0xb8c54a89f686fb 0xeee41684e6871f) (w 0x27640ff80c9041d 0x25ca064c41309ce 0x1b721dfc6311022 0xb8c1df81470192)) (q (w 0xefa064c38f0c1e 0x3241dd86dd028e 0x183c17186d70dc2 0x5041df40c9871e) (w 0xe3c30780c90c9e 0xc4c37340c985c6 0x1b84461895d06de 0x51e13389a10dae))) (q (q (w 0x1b740a189730c61 0x51430782e3839a 0x51e32781470dba 0x1b8454782e30c9d) (w 0x7c431342e38dae 0xd0437382fb13ee 0x1b742bb8aa3082a 0x1a2c17186310286)) (q (w 0x268436b86e10daa 0xb8e32780c90dd6 0x514318895b0db9 0x1b84171860f0282) (w 0x5160a3864f0dae 0x32436e819d07cd 0x1120a3c64f028a 0x51c461819d823e)))) (q (q (q (w 0x24ac17d862685c7 0x1b5434583eb0682 0x51406486eb1342 0x74437382e3028e) (w 0xa7a189c9f703e2 0x22e41fb832900ae 0x1b5c37083131166 0x15e1718147028a)) (q (w 0x183c0a087e90c61 0xe2a02bc64f00ae 0x193c09a8631026e 0x48202bc0570cda) (w 0x51602b8973036a 0x19b20a3c1cf12e5 0xcbc09f83e50a0a 0xb5c02b80c90dba))) (q (q (w 0x56c49d860f028e 0xd6c02b86d70dc2 0xf7458c4147828a 0x4fc473866c82b7) (w 0x5140a3815b0dba 0x183c37086d700ae 0x4fc336837d06b6 0x5140a3815b0dba)) (q (w 0x183c02b86d70dc2 0x25a402b414586b6 0xe520a3c35b0912 0x51404b86e10dae) (w 0x14740ad814700ae 0x51404b86d70dc2 0x19b20a2c14700ae 0x51436e813f12d2))))) (q (q (q (q (w 0x51602b835b0c1e 0x51e37086d711fd 0x1b740a283590c61 0xa7e4da805682b7) (w 0x4ec307814702b5 0x514318829f0cda 0x27ec209405780ae 0xf7418b89fc828b)) (q (w 0x1b840a2c1450d9a 0x1f5c336415b8dae 0x1b64030805f0d6e 0x1860a3860f02b6) (w 0x1cca0a3c7b10a9d 0xcc1af415b91be 0xb5e0098a90853f 0x32171c20d0021))) (q (q (w 0x4fc00a4313841a 0x71441c432f9002 0xd6633581c71532 0x158c1adc175131d) (w 0x19f4122827506fb 0x1f3c33e438b8cde 0x154c1c5844b0306 0x914022835904ea)) (q (w 0x4d432d43598192 0x4d40e0438b8c7a 0xf5c1ed838b03ba 0x706091860514f2) (w 0x9d42b189950411 0x8dc06480a1027a 0x7041ef82410d12 0x121c320438b8246)))) (q (q (q (w 0x217407285fb0542 0xbc31981df01c2 0x152c28d85c50b42 0xe2c31c827501e2) (w 0x8dc06483d5075a 0x7041ef82410d12 0x5d42bc41c18246 0x200c13a8563131e)) (q (w 0x22b411b85a5146e 0x1a5407581c711ce 0x4c42c588008717 0xe2c07583df115a) (w 0x7041ac88e70192 0x2d4458435987be 0xf6c43c88d88717 0x15e40ba8204871f))) (q (q (w 0x158c009800f0012 0x96c52284fb04ea 0x4bc07e810e840b 0x43e009800f040a) (w 0x60c2a987cf0af1 0x3f4111827509f6 0x7540ef86f90056 0x241e483db021e)) (q (w 0xe3c009800f04b6 0x43e06483591066 0x77c41e80bd09e1 0x254c30880bd847a) (w 0x184c25e86210c3a 0x81606481410c36 0x19744a980bd0ca1 0x196c06484bd0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x43c10283590ca6 0xca44fe40bd83ba 0x210c338867b0c0a 0xd640e083db017a) (w 0x43e5778676817b 0x8f40ef84f10191 0x4c4080809b0ca2 0x22b43e98581025e)) (q (w 0x2f408781430192 0x2002102c1c106b2 0xca645688b9118e 0x32606484d90c99) (w 0x3344e7809b038e 0x814456812f0262 0x7041ac80bd021e 0x7061ac80bd08fa))) (q (q (w 0x186431d81410cb1 0xd6405e81c114a2 0x2b9c0e0c7e9017b 0x8140e0896e840b) (w 0x816419894a8383 0x8340b44359817a 0x152c2d0885f090a 0x1c241eb83ad064a)) (q (w 0xe0c20b43258792 0x210c1208359064a 0x7060e080bd0472 0x1362120c4d312d5) (w 0xb6a092c127024a 0x173437584e1075a 0x1b6c08f86dd0b76 0xa4a16dc05706de)))) (q (q (q (w 0xa4e16d80bb0a0a 0x15c36c84a70db9 0xc96522823685b7 0xd6607f81031005) (w 0x5940b3802b1241 0x1d644818318871f 0x288427f878f152e 0x594218826514c2)) (q (w 0x996419838f02ce 0x2a5a18cc46f08ad 0x20cc51084ff0f1e 0x10bc3ac816702ca) (w 0x59c0b28a6105f6 0xbac21a84cc872b 0x255415b82a10e4e 0x165c040841b0eaa))) (q (q (w 0x17542c7837504b2 0x1f1c1dc83bd0f1e 0x28843e884ff0a9e 0x1cdc3868423085a) (w 0x20d413287431082 0x5941ca8a611066 0x2be2040c04502ce 0x29844e98167152e)) (q (w 0x13fc3c7841f0c7a 0x20cc51082650e86 0x206040816502ce 0x18f404087e90cf5) (w 0x1d0c27f878f083e 0x59c4198a2104ca 0x206a040c38f02ca 0x8da0b2c8170796))))) (q (q (q (q (w 0xcbc2b84167955a 0x19bc09e863284cb 0xcec28e839c871f 0x14721cac08104aa) (w 0x954280841706aa 0x138c1f7439d8102 0xc4a1dcc30d10b6 0xc4a1ddc081039a)) (q (w 0x20400188fb032a 0xae407c83aa832b 0x77c57286f4877b 0x91c02b81750416) (w 0x1fcc2a585190efe 0x5d4469424789fe 0x91c33e866d0cde 0x1141dd84ff0fe6))) (q (q (w 0x3c0a2809b044e 0x8dc026804b077a 0xb8401280b9032a 0x20400183690f2e) (w 0x2e40278312809b 0x2e406280810006 0x6543dd404f8006 0x2e402780f7009a)) (q (w 0x20447f404d8006 0x2e41dd804c809f 0x13742da404d8006 0x316040826c8173) (w 0xdfa07bc081101d 0x2043f041958102 0x9b604086b4848f 0x22d21b4c0811039)))) (q (q (q (w 0x204426437f8102 0xef604088a88777 0x21e21dfc0810a39 0x20445b43d78102) (w 0x46040801087bb 0x1a006c0810019 0x2044b140078102 0xfc6040895c87cf)) (q (w 0xc8a1f1c08107c5 0x2042a143238102 0xf8604083e08847 0x24e2216c0811109) (w 0x2042f4442f8102 0x10d604088268863 0x2032244c08112f1 0x204348448b8102))) (q (q (w 0x1376040889e894f 0x2a3a271c0811379 0x20454044fb8102 0x150e0408a3c8a3b) (w 0xb622a2c0810bbd 0x20434642d98102 0x160604088b28aef 0xe922c3c0811439)) (q (w 0x20436643a58102 0x169604088d88b17 0xe1a2efc0811219 0x20411543878102) (w 0x17a604089fc8457 0xc522fcc08115b1 0x20443643158102 0x186e04088d68c1b)))))) (q (q (q (q (q (w 0xfe2313c08113f1 0x20420743f98102 0x10860408420881f 0x281a23cc08108f1) (w 0x2043c6463d8102 0x196e0408b348c9b 0x1402331c0811515 0x20406345018102)) (q (w 0x19ae0408a40818f 0x12f2193c081064d 0x20458d44bd8102 0x1a360408b188cf7) (w 0x265a0a2c0810289 0x20416b46918102 0xb8e04082e285af 0x1782189c0810625))) (q (q (w 0x162c1f840818102 0x98612e826704c2 0x8dc0c589950b69 0x1bd411e87470392) (w 0x140c1168a9287e3 0x77c06a80d307e6 0x34e0b681730d7a 0x1fcc0d2816b153d)) (q (w 0x1b7437a823d09fe 0xbbc013813081ab 0x4144e7873310ce 0xac07980ef0202) (w 0x4bc06a80cd0422 0x11431788a0804f 0x16e43a240d58dba 0x171406a85c30e92)))) (q (q (q (w 0x91410680f10c06 0x72426280270dba 0x30456880c2804f 0x83441c40d58596) (w 0x51c21e40f3838a 0x9240e486bb02ea 0x1aea082c711049e 0x41608282430392)) (q (w 0x93c12485d70e21 0x1c64121816d828e 0x51c2eb4173820a 0x5ce0b986ba828f) (w 0x1c641278249028d 0x1c441708025020a 0x1c6411e816c804b 0x1c520a3c6ed020a))) (q (q (w 0xbac0b584970f9a 0x163c2df8437087a 0x92427f854f0b6e 0x1c440b9824f0496) (w 0x9438281050e32 0x1b540a3802b028e 0x19dc0508594804b 0x21dc259402b8c76)) (q (w 0xd9c1bf4105886e 0x42a0a3c2b705f2 0x7ba085c3a912a2 0x221c20f416d9156) (w 0x3c427085db017a 0x5ce1d68629047e 0x941d883af0981 0x8f646a83d683df))))) (q (q (q (q (w 0x4ec3a6804f0c49 0x1c843428b15027a 0x10dc14184ca8487 0x241c49e4245888e) (w 0x67e0cf889a8493 0x152a125c5bb0519 0x16ec13a424f8b76 0x3c62dd80f084eb)) (q (w 0xfa2146c5bb0f8d 0x16ec1fe83ed0506 0x106c23242eb804a 0xbbe2dd804512e2) (w 0x16ec10385390255 0x2b5c0e2816686cf 0xdfe2dd86b1041a 0x18821fec1970d0d))) (q (q (w 0x4e409b8749040a 0x10de3308681160a 0x140c2858171131d 0x10dc2ca80a7007a) (w 0x8c411a822d0ee2 0x13fc2cf85fb0fe6 0x1aac039801303be 0x3fc34080cd0eae)) (q (w 0x3d433081070dfe 0x16ec01286e70ec6 0x2ccc3b84073808a 0x8b62dd84f081ff) (w 0x1d8a0f6c1f903d9 0x1cc403876905de 0x1cc0f683ab0542 0x75c07f408d811a)))) (q (q (q (w 0x1d5c35586811366 0x4ba07fc0250dfe 0x1af407f823180e6 0x11411b86e703be) (w 0x1cc19e88070ed2 0xaca07fc5bb0dfe 0x4cc04d888902d6 0x1cc19e88070016)) (q (w 0x11437f81df01fe 0x87c02241338b76 0x25432180a10dfe 0x1cc19e81ed011e) (w 0x23e2dd81330d02 0x114047809b043d 0x157a047c5bb0dfe 0x26cc37f81df1346))) (q (q (w 0x1140028133011e 0x892047c6e701fe 0x1ce0478073011a 0x8da046c41b0ed1) (w 0x1ac310808f838e 0x1a04039872d00be 0x162a07fc2310b76 0x16ec27041338712)) (q (w 0x8c63488b1e83db 0x4ce34881330a01 0x24120b3c5bb02cd 0xc4458f42378b76) (w 0x8c41eb8587082a 0x1f4c34086210026 0x1652118c013009e 0x1f4c3408231157a))))))) (q (q (q (q (q (q (w 0x23a177c5bb01fe 0x18841c184691572 0x19841778b05026e 0x16ec3e986810462) (w 0xafc3df83ce811f 0x4c102800b09f6 0x8143b885150ed2 0x2af4330873d0026)) (q (w 0x23c2bd80ff0462 0x2c8c39687d30d02 0xbbe3e986810e5a 0x9bc2ce82031535) (w 0x1da429b85d312ae 0x1dc43af86ff1656 0x16ec3df87630e7a 0x8c433081670916))) (q (q (w 0x2c2bd82ef01fe 0x1f4c340808f0026 0x15ec1c182ef08d2 0x23e3e98681011e) (w 0x3fe2f483db0829 0xc3a0b3c5bb0b29 0x29dc2c9806500b2 0x941d783ed0ae6)) (q (w 0x6fe2dd81be8463 0x81a095c5bb0255 0x16ec10442078b76 0x82e2dd820a8413) (w 0x1732177c5bb0f21 0x16ec27e430f8b76 0xe262dd84fe8623 0x153a1edc5bb0a6d)))) (q (q (q (w 0x9428444378b76 0x6012800088cb 0x143a260c0250a19 0x941e144c5804a) (w 0x96601282588787 0x15fa265c025105d 0x9428144e1804a 0x13f6012850689e3)) (q (w 0x26da27fc0250d95 0x942de4503804a 0x14262dd87a88a0f 0x1f42286c5bb0b39) (w 0x94536450f8b76 0x14de2dd85ec8a2b 0x19a229cc02514dd 0x94550454b8b76))) (q (q (w 0x15ce0128a768a9f 0x2afa2bfc5bb0b69 0x940744587804a 0x11ee012847a81d3) (w 0x1a4a2c7c5bb0b95 0x940714593804a 0x16562dd883c81c7 0x13e22cec5bb108d)) (q (w 0x16ec2f744f98b76 0x16d62dd88548b3f 0xe422dcc5bb1181 0x16ec1cb43918b76) (w 0x16f62dd8868872f 0x1d21b9c02506e5 0x942ba4075804a 0xb762dd82dc8aeb))))) (q (q (q (q (w 0xa1a14cc5bb0531 0x16ec3e24287804a 0x173601289e48b97 0x1b0a258c5bb0961) (w 0x16ec30045d38b76 0x137e2dd84de8bc3 0x11422a3c5bb0a8d 0x16ec18244518b76)) (q (w 0x2ae2dd80aa860b 0xdda0c0c5bb0301 0x16ec04343778b76 0x942dd818e810f) (w 0xfb601283ec831f 0x132204ec0250139 0x16ec22a44c98b76 0xfa62dd83e888ab))) (q (q (w 0xffe01285bb07fd 0x75a0d3c5bb034d 0x16ec0d841d7804a 0x2e62dd80b88363) (w 0xce218cc5bb0631 0x16ec10f43398b76 0x17b62dd86a4843f 0x18d222bc5bb08ad)) (q (w 0x16ec15945ef8b76 0x18062dd86448567 0x34a16dc5bb05b5 0x9406a40d3804a) (w 0xae2dd802a804b 0x4c206ac5bb02e5 0x75411641738992 0x16ee0918a788993)))) (q (q (q (w 0x132068c12301a1 0x16ec087400b8016 0x43e04083d2809b 0xa1a1e9c16307f9) (w 0x125420641398272 0xff609185f2850f 0xd3a1cbc211072d 0xbec2a541e383c6)) (q (w 0x3c15c842e881b 0x10bc306897e8b77 0x3c00183450f7e 0xae456943458572) (w 0x1a12217c5bb0092 0x17ce33b86490b96 0x187c356850d0c39 0xcec21a85f300ba))) (q (q (w 0x9bc17d84dd008a 0x2094573877d05ea 0xae40078a7505f2 0x10bc2dd810301f2) (w 0x184215cc345064a 0x174467861f0d7a 0xeec375433b864a 0x146c07c80cd09e6)) (q (w 0x10bc2dd810904ea 0x143221ac345064a 0x5d426284430b0a 0x1bfc37d868f0cae) (w 0xeec3b644f38d7a 0x1bf432f81df164a 0x6c21a80a509e6 0xe240b3851b0b6e)))))) (q (q (q (q (q (w 0xe4170804504ea 0xd1419280f9019a 0x16ec084842f0572 0x19bc35e80448777) (w 0x82a21ac66d0cfe 0x19c0ba84f303c2 0x158c26c86fb0dfa 0x49c1c485b704ea)) (q (w 0x10d41dd8057008a 0xe4170842f0572 0x4240668345064a 0x132a081c5bb0206) (w 0x12e40f0812789e2 0xe0c46142b9840e 0x191a1a2c2430c8e 0x189409e83bb89de))) (q (q (w 0x1a141a2874d027e 0xeee12183ba868b 0xa442ee833f06d9 0xf2c2c583d90536) (w 0x19943a684130d1a 0xeec3128137027e 0xd141218647032a 0x140a1a2c6850e42)) (q (w 0x1ec421b43bb835a 0x10b4123442f940a 0x12dc54b424784da 0xc7425182d0885b) (w 0x5c1d8807485a3 0x304203840b0516 0x158429587ef0186 0x4f410383670076)))) (q (q (q (w 0x37c01240758142 0x4ac203840b002e 0x14ac28c87ef0186 0x13d200bc0a1027a) (w 0x79c06f83b10952 0x14942aa84f104b2 0x1dc1a880930a46 0x30c060828f0032)) (q (w 0x164a00cc1f5027a 0x741d882890572 0x4ac203840b01be 0x14a429685350b5e) (w 0x134410481f50032 0x5c2f18561083e 0xde409e80a100ea 0x66278850a802f))) (q (q (w 0x10ca012c25f1659 0xfec1e281cf041a 0x188409f868080eb 0x37e06685fa80ef) (w 0x15fa0f3c78f0711 0x208c19281f582ea 0x1c1a103c5790306 0x1b5a12fc1570aa2)) (q (w 0x66c40180e10bf6 0x10dc2df8a150e2e 0x97c10381570306 0xa2602287fd0af2) (w 0x200c41186a10bf5 0x16fc50a87170336 0xa243388045086e 0x1ff42bc825f0306))))) (q (q (q (q (w 0x112144c157040e 0x71c30942b98bf6 0x97c2b8805f06a3 0x15a212fc157040e) (w 0xae4411416582ca 0x200c0c18569019a 0x94c12a825f0f16 0x23f212fc1570512)) (q (w 0x20e2144c81b07aa 0x17c55a41ff83fe 0xccc1ba81268573 0x101c20482c5007e) (w 0x16843f7885d1406 0x8c41514127876a 0x13f4054423182ce 0xa8e1d982dc8153))) (q (q (w 0xbf418083030461 0x1a1a118c24f0b42 0x274c07942c58bf2 0xc4217ec1c7038a) (w 0xbbc12180bd117a 0x4f609e823f008a 0xbba057c0bd015d 0x22b447387ff06f2)) (q (w 0x11409e80eb015e 0x90e48f8a30827b 0x199425a80bd09cd 0x4f44e882ef0622) (w 0x82209ec143008a 0x19742b1814382ea 0x92c4c7430184ea 0x49609280568497)))) (q (q (q (w 0xd9e09e88751471 0x4941d8c1c70649 0x18a41fd8045078a 0xbc32343b5827a) (w 0x190c07883ff0b8a 0x7c41da838f03a2 0xf14314804506ce 0xbe1fd813d0c56)) (q (w 0xbc21483fb08f9 0x77431d402f827a 0xd9e0758682827b 0x273c09743b5805e) (w 0x4621fdc8ad0422 0x1bd40ad8659046a 0x1d3406480448233 0x1bd40ad80570232))) (q (q (w 0x50430c81c7005e 0xca4017813d0cb2 0xed4098809b07f6 0x15dc11e40c9805e) (w 0xdf413a41198b4a 0xd64022857902b7 0x13c2194c057118e 0x87c0c480a3013e)) (q (w 0x52c29f80450bf6 0x44c07588050292 0x15c0668329098e 0x1bc091802f027a) (w 0x88a037c12f115a 0x22b42b281bb040e 0x27c0fc8430813f 0x1bf2037c06f039a)))))))) (q (q (q (q (q (q (q (w 0x1c0c2e2885b15a6 0x11410f80f10dfe 0x26c01a82fb0656 0x4040248047139a) (w 0x22e409781190262 0x1bc00787df11ce 0x194201ac0c900ae 0x112037c6110282)) (q (w 0x26c037809f843e 0x4f402b80ed0262 0x28e0978035005e 0xf9c1c0829d0841) (w 0x50433041498fce 0x1254392414b8c42 0x131a0c4c0350376 0xc9c26340818102))) (q (q (w 0x52c1f380811186 0x324017813d0312 0x194a040c0a3006a 0x4f404086130282) (w 0x87a040c035005e 0x1bbc43e80450136 0x2bc17787208147 0x15c051836f008a)) (q (w 0xf5c13087248147 0xf7439240af8376 0x2bc209841707b2 0x6ec06480810146) (w 0x5043324081806a 0xedc22840af8c4a 0x50452a41898a6e 0x4bc09880b7002a)))) (q (q (q (w 0xbc09e853b0aca 0x28a01ac081006a 0x20601a832501fa 0x3ac4568161041d) (w 0xce422840a391ce 0x2f405781c90296 0x204051806f008a 0x4f401a832501fa)) (q (w 0x32420983ad005e 0xd419281c706ca 0x19c409d8612806b 0xbec1c8861c80df) (w 0x18840fe89d90bd2 0x71409d81c915e6 0x1814017813d00de 0x113a040c035038e))) (q (q (w 0x294c02283df03ce 0x20e434081fd13b2 0x181404081c50392 0xd43448035038e) (w 0x2be4ca82b28103 0x28410f89cb0ddd 0x19c40b4804504be 0x13c004800f0026)) (q (w 0x158c4ca8208816f 0x4f433b80a104ea 0x73409e8325016e 0x20401a802f00ae) (w 0x4d40508300816f 0x2dc017813d00ae 0x235205ec081064a 0x19c41c083d71086))))) (q (q (q (q (w 0x104c1fb88428193 0x13405e80c98192 0xfda026c035016e 0x8f420940b78702) (w 0x1bc0a289aa817b 0xf14302802f027a 0xd40408325009a 0xd627e8582805f)) (q (w 0x82412f84df0af1 0xdb404d80b30016 0x177413a83530ac6 0xe1c2c582910536) (w 0x104c1e58417028a 0x73c38d404d8706 0x2b4c38b816909f2 0x11412f820d096e))) (q (q (w 0x3c00982530e42 0xeb41ef804d0012 0x1982026c3830826 0xb12037c66508a2) (w 0xce43088081841a 0x19ba09ac1370c4a 0x4d434283390102 0x104c0e083ad00de)) (q (w 0x15c017804d0706 0x9fc1de86548103 0x230c0e78313081e 0xd5435c89c11086) (w 0x134477808107ba 0xe0c209841700ae 0x173a040c045005e 0x176c03784b70672)))) (q (q (q (w 0x93c2d0869901e2 0x734115413588d2 0x1efc2ac8989026a 0x104c1d688c30cf6) (w 0x11420b832b08d2 0x2b4c38b41358706 0x1c6c12f84b709f2 0x3c00982530e42)) (q (w 0xeb40e081350012 0x11420b832b0826 0x4de01783830102 0x147410681cd02d1) (w 0x2060178081026e 0x1a1c192815b1385 0x7345308543038e 0xbc02b8045041a))) (q (q (w 0x4ee1e082dc826f 0x19c209ec20d005d 0x240078013065e 0x52e09f861e8283) (w 0xbc056800b04c9 0x2e040813715ce 0xef2056c1b5081d 0x4402982d713e2)) (q (w 0x11c05682650116 0x2b9c017811d0242 0x11e09e8081026e 0x2b9c07c80f504c9) (w 0xe14059803080a7 0x99454483128063 0x32c14b836d067a 0xe14018800b00a6)))))) (q (q (q (q (q (w 0x504573802f0646 0x14e0238081026e 0x278c19f81b905c5 0xa5c362836d0236) (w 0xcc131838507ca 0x20409b8ae7005e 0x2c0298047027a 0x73c03a8a4e8067)) (q (w 0xc94092804480eb 0x293c29381c50dea 0x65416f811b0cee 0x2b9c02381410196) (w 0x4f4017800b0066 0x1012045c081026e 0x3c42ca85a70f56 0x1d40458077075a))) (q (q (w 0x2c01980cb06de 0x4f40408137005e 0x52c267400b808e 0x156c16e83d30a96) (w 0x1f92019c3ad008a 0x2cc13e86c507c6 0xb741e985c28117 0xdfc04580450066)) (q (w 0x6d40e7811b1596 0xd142078053075a 0x504023803107c2 0x2cc040813715ce) (w 0x992005c02f0016 0x1d2003c007001a 0x3609e8081026e 0x1d34312813f0d09)))) (q (q (q (w 0xce28a815c8063 0x100c1c8854b0ec1 0x1efc30d82ef145a 0x134c0068077008a) (w 0x8da023c137005e 0x11c30c8677038a 0x2b9c09e8095000e 0xbc0058081026e)) (q (w 0x20409b88ba800f 0x11e040813d1056 0x11c17e81d313c5 0x2b9c04b813d001a) (w 0x20409b80070062 0xbc3f4802f0016 0x2e2278680800f 0x15f2006c1cb0649))) (q (q (w 0x9fc362402f811e 0x12c1d182c28063 0xce25f8032808f 0x14e2fb81cf1475) (w 0x176c3b684b7041a 0x12d42b5407581e2 0x176c10680531476 0x14e022807501e2)) (q (w 0x9d42b18b270415 0x14c1bc864080eb 0x187c186828c80ef 0x1c0e481c70ed2) (w 0x14c107407780ee 0x8b403e82788103 0x135c29281850126 0x5fc1e182590066))))) (q (q (q (q (w 0x134414582cb069a 0x30c2058407083e 0x14a42d385db0182 0x1a9c1c680f106f2) (w 0x1dc19280070ea6 0x7c437280530c82 0x87c0f740338102 0x101c20f84d1051e)) (q (w 0x169c2ed80c3128e 0xcc39d80f10a52 0xde437280070ea6 0x2040f880530c82) (w 0x5c479867e8067 0x1b943a986a70e76 0x1bf432f80530c82 0x5c26489e8802f))) (q (q (w 0x197c37280330dfa 0x4b407689ee802f 0x26c050867f01d6 0x1904372865f002e) (w 0x6c43b6401780a6 0x5c1bc80070b6a 0x59a00bc0530c82 0x7c286403381b6)) (q (w 0x10c14c401d803a 0x64c19240418082 0x14e06881668087 0xc9203bc3d50cb1) (w 0x23a4192407d8392 0x22e17482c08103 0x11aa049c7950e65 0x256009825304be)))) (q (q (q (w 0x1b8a04bc30b0519 0x4e436d40ad8b2a 0x1b7c34586d30c9e 0x153c2ab40b38dba) (w 0x3060f9807903ca 0x1532061c0610c9d 0x1302065c1910982 0x12cc20e85b100d2)) (q (w 0x114c1d683a70662 0x3b60b2827681b7 0x3d61e481a307f1 0x12ac25482450041) (w 0x21741cd855f075e 0x3c42ed803f007a 0xe242db824f0b42 0x147c2a482ac81f3))) (q (q (w 0x46e2e6806d0156 0x1bfc37883030721 0x48618185f4823b 0x40c03987bd0af9) (w 0xdd423d4073856e 0xecc4c2830f06e2 0x10ba09bc0f10bd6 0x70c192413992ea)) (q (w 0xeb410a82a6827b 0x33425b82dd09b6 0x7ac59986588283 0x1de1e480768297) (w 0x56e18a88450189 0x12420b0c0f70cc5 0x17d20b4c31d052a 0x1d5c118417f8596))))))) (q (q (q (q (q (w 0x17244f9872d0d56 0x1bcc4c28702830b 0x64e55386f08323 0x9c4055806509e1) (w 0xfa428782a505d6 0x1bc40c986fd051a 0x19637b868f0df6 0x1aca0c9c3cf0751)) (q (w 0x53c0a986a70fb2 0x1bac1fb80f682a7 0x13a0dac8d10826 0x6e62fe83970e12) (w 0x234420983f70b01 0xff406686268383 0x72e091816502ce 0x23420e9c0270649))) (q (q (w 0x79636c806b0762 0x79e28084a70c99 0x1d0425b83c7083d 0x19320f5ca7f0c72) (w 0x12c20f7c967063e 0x232419641f3896a 0x8344e141f9882a 0x18440e6c1cd03fb)) (q (w 0x1baa107c38f027e 0x1b943738a490fb2 0x5c3a3421593c2 0x1d3c0eb8766802f) (w 0x1af444a814d02ea 0xe243f9821503be 0x8ae1ea84e8842b 0xc54038829705e1)))) (q (q (q (w 0x42c1e6836907a2 0x11b4150860f0456 0x278422b845f00ba 0xf6c289818b0dc6) (w 0x40c09182150512 0x1874028848e80e3 0x197402e83d50456 0x33406781751026)) (q (w 0x1c40ef86bd112a 0x5c10a83890fe6 0x22540358a3e80a3 0x14436481df0d7a) (w 0x14600b83890fe6 0x76c11d84c10add 0x6bc033806300f2 0x44c29e80e50c46))) (q (q (w 0x2cc36d8ab708ae 0x146c0c586e30d16 0x2252038c12504ea 0x1af407280b390fe) (w 0x134c028807103be 0x9d43f9851b042a 0xea2028c0170712 0x1c61ea822b14c6)) (q (w 0x14619280510089 0x39617c894511f5 0x39436c8441127d 0xc6416081830542) (w 0x144013801713c2 0x3c42e286e70dc6 0x1bac02283db0a26 0x12d4258804481cb))))) (q (q (q (q (w 0x1c427383310432 0x33c32783d51666 0x42e1ed8513019a 0x2a41d6809d03d9) (w 0xb2403c803f09d2 0x115c2af845f08da 0xf6c289868b0dbe 0x6201fc1670036)) (q (w 0x41403d81f7088a 0x16dc10e84b3095e 0x9d428d83890baa 0x111409c40198136) (w 0x1e40ed82130aea 0x60c0c681870032 0x1b8c4f08293007e 0x59c00d868b0dbe))) (q (q (w 0x5c072810b008a 0x663738051004e 0x274318820d09c5 0x71c307803700b2) (w 0x14f42c785a70036 0x1b7c028802701e2 0x2adc36d86e70d16 0x11bc0a040198032)) (q (w 0x175407885eb0ece 0xd1c19b403f8712 0x106c02cc4b3095e 0x29c27f8599007e) (w 0x36407083890baa 0x1fcc518815303be 0x17540ef8a9b0712 0x6400b80450712)))) (q (q (q (w 0x85c155845c807f 0x14e41ab850f091a 0x3c42f585a70b1a 0x11bc39a83db0a26) (w 0x5e400f884e813b 0x11bc2d5809d09fe 0x1e644f98afd0d36 0x5c07080dd007e)) (q (w 0x3c42e28051004e 0x7e00c83890b6e 0x142c25b844d0999 0x1d8c3a78767045e) (w 0x42cb80590836 0x6a40a7818d09e2 0x1142f381df0bf6 0x175407885db071a))) (w 0x3f8712 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,33),(5,13873086582487679655966),(6,16174424110),(8,12081004691),(10,657604719695413264),(11,15705309290),(12,594281949282409034750087135263),(14,63229100089351),(15,5111761502069503355869455934808091),(16,7261360160768999016160686343028808),(18,7637740268270436630666),(19,128657894269024),(20,1053962173465092266),(21,67705675754146449611554842),(23,72543850833281343355224119),(24,66801121454999589233016966),(25,409845160357314579),(26,1472695771055865862),(27,12987016787981636984849),(31,5111761497531714422241996392513542),(32,58830448975883),(33,102815948431406),(34,114),(35,1053958324973297819),(38,8301746488232354381879),(39,123708078530705),(40,72544183262012829342326815),(41,8043618171432110120982),(43,442401),(44,111838108831314865574789138),(48,15100780598),(50,4868357723081328795564011075928095),(55,1135039057962623004),(56,109417121713999877736587306),(57,1080993117883719792),(58,70729023424457031457062934),(59,1139532216457232412),(62,1974318),(64,129205166882862),(65,66498963696977144620089482),(66,13893214406),(67,56220806644775441016283158),(69,109412398870107956041080903),(70,8855491060922825105507),(71,8855450546118566215735),(72,10183021592041931055122),(73,8265123232001669980187),(74,1058470170333364358),(75,508960090112991264),(76,63173790476715710720688274),(79,3959873558),(81,106663299489944),(85,409868250168680467),(86,7584022582),(87,8264573720826032283670),(89,767588714134766426465648238619),(91,15101141137),(92,113259361722410),(93,119307481538614),(94,123709823664273),(95,12766061198457352970266),(96,282268767068293895154347270167),(97,15099936796),(98,116561924391106),(99,8670987648569691291822),(100,123705662513182),(101,262457192598933338477446643718),(104,981886983817388059),(105,2332742053813671624023010051375133),(106,8154172532891348377630),(107,940939013525403961419945697309),(109,33799845998950900726069968126327068540622629650442),(111,698121168120897578),(113,14942272559708702466054),(116,222846737750257574251306500102),(117,10671595667),(118,76472860111865544141389982),(120,413),(121,96217871884318),(122,16980386011),(123,1139534415615557826),(124,1282434423495988867918135156987270680606359563),(126,12550791327),(127,139103322112194),(129,14698537099),(134,981871590655615111),(135,9335110970919221928130),(136,13208386732862775025702),(140,139103321997457),(141,144294845125146091801228233523530016309254),(142,8855364999165317488698),(143,123709621690422),(144,1657386792192319567),(147,4783666391590919861918527405432458349958545414),(149,1288047087694594070),(153,1013423728632242329),(154,76170628544340006903423121),(155,309520072802662002024380063776),(157,563013182588461085),(158,11409866798),(161,1396172513025056790),(162,123708951249053),(163,139103993290959),(164,132506252337346),(165,9335038905074483724316),(168,15772016779),(169,1135035756541599779),(170,873794544776331398),(171,873792345753075846),(172,873796743799586950),(173,954876934147817617),(174,14905419600110310195234),(175,1058466873409265803),(176,76472860098352546236137666),(178,1013430325769355422),(179,17594266632214),(180,1135039612953829583),(182,139102986330258),(185,10670759986),(189,1425575),(190,1368198),(191,1657386792192286797),(192,4612194978516896579613),(194,326707297885622990689984342159083840995359),(196,5755947164180304060476),(199,9774940824157369249809953751065154881345405730826),(200,76170370253860637745037344),(201,76171182131347190535766170),(202,119310703411353),(206,15101272118),(207,9335137998015013806219),(208,837765199746654367),(209,139103322202307),(210,1053944579131490459),(211,563013182924087356),(215,1414190210337841178),(216,139094730735641),(218,68010047274610917791678495),(220,37388959456823103690532057796210532374),(223,166029410254886),(224,68010158000117958090080287),(229,557139213967941278391618232342),(230,102264850227258),(233,128657893621806),(235,2535566149850188328264132368547871),(238,15100739608),(241,4243233054552072863763),(242,13824868383),(243,1013430326574727321),(245,5111707007920773706026071016005663),(247,15101190289),(249,134697892593714),(250,56628540203050),(252,8855450586256848289936),(254,102266125361210),(255,134701718421534),(258,1139534413803233425),(259,783720353205665926),(260,170427993604118),(261,1396146124410372118),(263,6862900417491284271135),(269,1414163272303001642),(271,63225878470678),(272,1414162721943142426),(277,139104060399773),(284,123708548259985),(287,711652310518538270),(288,139100771524753),(289,1396203303377264695),(290,13873563895874768879689),(291,1013430326574727322),(292,9335137998015014060238),(293,63225878470694),(294,8670987648019868516461),(295,428),(303,94018043199622),(308,16175046861),(309,1139531116543754394),(310,1013430327178813634),(313,1468216364308684806),(314,432),(315,1139534415280070850),(317,65289816381322892860866696),(323,111230473617480518913024097),(324,1139531115335729310),(326,53332220182560),(330,1135039612953682121),(332,58830449360938),(335,66801010747487710352638086),(337,563013182588461147),(343,9335137998015013798062),(344,1139542662825017516),(346,1085496717511073962),(348,76473302495896159734325279),(350,1058470171944280203),(351,995415378242396298),(352,13356005721448725102666),(353,1053962173263995018),(355,1630361895557636173),(360,8892389113700351164625),(364,1139534415347196098),(365,1080987069696376886),(366,68727195140188),(374,7600716163088030679087),(377,76473450479738995181469900),(383,1024117),(386,436897547668365329),(391,563003285842886688),(392,950360),(396,4612203994514123972650),(397,129206509478033),(402,1425454),(403,1085491219952926914),(412,563013181514407965),(413,70729023419956734390951962),(423,481917599077490714),(424,13087662096),(425,72543851193611650849718416),(428,8080511661237051899962),(429,11437499296285878313007),(431,995412625906122888),(432,76171182131343340566995082),(435,123155973906528),(441,15052993577442018426905),(443,37783175028475312430604314),(445,65289742819552418518474886),(451,1085491218274820249),(452,420),(453,1008893737839968352),(455,6862900447730471485473),(456,7584145488),(458,8302021240249109831878),(459,65894057876106442438860822),(460,1558296054712582170),(461,1558295504352788506),(462,1013428677575827609),(463,14832787611),(466,16174710955),(472,1187886),(476,37783101309056312617992209),(477,32945368614000418885812230),(479,1013426478418354370),(493,416),(499,132506252443842),(502,14315123814493904920648),(503,106390084321065885076029457),(504,1085496168090648672),(505,481918149437308975),(506,16173678608),(512,129205167054982),(518,114907354636395),(527,206715971444761),(529,9335110970918752026818),(531,13208377720165357969483),(534,1693422187086487655),(539,424),(541,1612416766616059942),(543,1612416773058781282),(548,1612345298024587305),(549,1532074),(554,66499000275189672045895722),(555,517973337956999210),(557,896344759624742151614636867626),(562,1787947744971800582),(571,14020088509202183315548),(572,8892389116998886039746),(576,1135030261601239129),(577,1139539912234213546),(578,16980467885),(579,15772237867),(580,9335038905077571535002),(581,1139534414675984537),(582,12987016787981905813536),(583,1080994218401956012),(585,1135039063399170220),(588,1657386792527921232),(589,111230473644551597720403998),(590,202317723697232),(591,202317723664464),(594,3383355),(606,139104395993282),(608,1823976541990764550),(610,1841990940500246534),(613,1747451636638908488),(618,13873608936819516047421),(622,1085484072456282306),(624,1837523629186318408),(625,1474735),(629,139104597278829),(632,1751918947952836614),(635,1085496165607555246),(636,563013732679901276),(637,1013430875457790097),(639,15089702383366206349318),(640,1013430876330541209),(641,17531121683048928624328710),(642,14698143901),(643,255045873156951779398740230154),(644,563012083009781840),(645,14315123789751604543522),(646,517972787932479526),(647,53332488618016),(648,15089887040847405711394),(649,3416427),(651,1139543211977072834),(652,3514655),(653,3547451),(654,1013416579323601041),(663,1008919575893114911),(664,3318043),(668,15053106169082507141192),(672,30226244894692669781499910),(673,12081004715),(674,1058469622188810434),(675,76171181784504590567866398),(680,1695939),(681,3547439),(685,1080987069696835665),(686,1085491219147604166),(689,3547447),(691,13208332681418425950255),(692,14698438810),(697,14351814606019314769930),(700,80273610948710),(701,1013393482733314071),(702,1080944184179867760),(703,3154460710),(707,15052993577442286829597),(708,1053922586415644778),(711,436899196801646618),(712,3514703),(714,7584145496),(717,940939013525403965817992208413),(718,16913399896),(719,852056),(720,3514715),(721,1085496717980950733),(724,522470889263661088),(726,3579078221850168524829),(729,1139539913509396685),(731,3449191),(732,508960090113040416),(734,86446239720617418101612566),(735,3481963),(736,12765561280205473407005),(737,9298240005718076661856),(739,1139534414676066498),(741,563003285104230429),(742,23575750736072334194589702),(744,13892149319),(745,9298240005712707854386),(746,3449203),(747,1612350795918622790),(748,9298244509316631068872),(751,1139543211977146562),(752,8855364980473217122336),(754,8855364983771751915550),(755,517946946456313882),(756,123709018439874),(758,72543814246066556087255072),(759,8633913959253377761318),(760,8634058098081557733406),(761,76170591488721168286089246),(765,517946396431958042),(767,111230030553349177599451166),(768,4243233067197262110767),(773,113261375897744),(778,113260301303855),(781,1400985),(785,481918149437284378),(790,8634004031248475471914),(795,111230030850594452271890462),(798,1058466322848432282),(805,1053945129088696492),(811,108207494769468566795665455),(813,1085484072321990850),(821,1466539),(829,1013430325701976209),(835,12550832298),(840,1013428677307285661),(846,128657693171867),(848,1302555),(852,716155360390094902),(854,79167991635984),(860,16175079631),(862,4243233054552609906714),(863,7158178969948368552070),(864,102266259726495),(866,995414278193504406),(867,131948911910951),(868,113253321924639),(872,4868055632764935815341953088061480),(913,8043708259925788049435),(954,12322934001327489499206),(955,196819561537571),(956,16979435613),(957,13893189713),(962,123152886472800),(963,123155503693913),(964,1080987066072694873),(965,986403780672577695),(972,981886980193509403),(975,129207784169611),(982,8855148803293056737310),(984,3481959),(986,10551785325185745502233),(990,13893189767),(991,227),(997,11745443991),(998,129205167055014),(999,1360143716006092842),(1001,1302675),(1002,12765628834750780792858),(1005,990912328639144093),(1009,1139543212648317130),(1010,13960339591),(1012,1302681),(1013,10671571097),(1015,3514721),(1016,132506252411081),(1017,3449143),(1018,1080981022584717456),(1023,1134987379708313724),(1024,1008886590141939808),(1025,837749804301860922),(1028,12550774954),(1041,80273610948662),(1051,102815881175164),(1052,98967590518814),(1057,1013431425616298014),(1063,1612350795918393382),(1065,927821796849270862),(1067,8633787858466026315806),(1068,1139534415548522690),(1073,837756402579324955),(1077,132501755600926),(1079,120409073991837),(1085,932336392398241927),(1086,14497112214),(1087,119852807610407),(1091,1134993975368638494),(1092,1053944579131490442),(1093,12987070831177165439005),(1095,1666400589322010674),(1096,1080994218401956027),(1098,93693780387187691532574747),(1099,129207784136843),(1100,14020088509751603503133),(1102,120410416455815),(1106,129207784259693),(1110,1302663),(1111,129207314800838),(1116,14698143883),(1121,15101264077),(1122,10671579283),(1123,14698143891),(1127,95667175735327),(1128,113259361779743),(1133,9298244509318241714383),(1134,12765709902292852490266),(1137,837755300987322429),(1138,837748700830187551),(1142,104576695564619044209549341),(1144,1139539913509298381),(1146,113262785183791),(1147,13577312604388730871887),(1149,11745443974),(1152,1139544862251368620),(1156,1080977169931173919),(1159,113813010128967),(1160,9298167939323516395550),(1163,130307229155533),(1164,1855545175393804320),(1165,9298244509318241714379),(1167,1302551),(1170,9298172442927037055132),(1174,1466514),(1175,132506990485703),(1177,107212048482320),(1179,1396198905330753591),(1184,76171182131347190535807180),(1185,262473514573395310948597170186),(1188,12987016787981905428497),(1190,8265123232005697019962),(1191,12765583798203610259485),(1195,1053962173465280650),(1199,16980476084),(1202,8670987648019868237962),(1206,1558330689396105290),(1208,12550750355),(1209,11543978038),(1211,711654512695975969),(1213,13651113095330338922551),(1214,16443138194),(1216,102816082509963),(1217,1058470171138973835),(1218,563003285842821152),(1219,1058470171944542378),(1221,139104060350645),(1223,1396179110363324454),(1226,123151745146919),(1234,9298240006267967209642),(1235,86871082917935),(1236,927828394321231919),(1237,113260302041135),(1240,9298240005716868702286),(1241,8855274911783164182555),(1247,8634067138824709456076),(1250,986407078938722451),(1252,1139539913509134509),(1253,12550840490),(1254,1135030815786868892),(1258,1139542659670909103),(1259,96217670443142),(1262,139104328958124),(1264,128650578780214),(1267,71032730812578761746538634),(1268,120409074057373),(1269,1053962173465305226),(1273,8855419042361449373723),(1282,13208386729564038815782),(1288,14020088509200706527261),(1290,109412029908202684592807978),(1291,1085496717980950735),(1297,1062978719843836079),(1299,138554572185712),(1301,990912328102273181),(1303,120410617364555),(1304,1396179110363324438),(1311,113254932537383),(1316,1053944571010342955),(1318,67707889381477186628796509),(1321,8117486221324723585168),(1323,1139534415615557660),(1328,12081004646),(1332,1053900590612340775),(1333,13087703215),(1337,13577884622017230807130),(1342,623994324019996184319509495980),(1346,1396146124410445865),(1350,11585037196439035723823),(1354,16980345013),(1355,206715971575911),(1357,13651725653608265285682),(1361,132506252443793),(1362,15100223569),(1371,981886976972283931),(1373,9298140877039728304144),(1376,927843788423381039),(1378,1053944575104409658),(1383,8670987635374142374026),(1385,15772237994),(1389,108203104088588605979025455),(1392,1134993977180651599),(1393,1139544862251368629),(1396,119858848432218),(1400,1000289707918863523600560095266),(1403,837753100084912186),(1408,936857584748593199),(1422,981870487519322139),(1428,104576031414278396255363101),(1429,9298240006267967332527),(1430,932341339932147846),(1433,1139531116342124698),(1435,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c1d982ff09f1 0x142a04ec7390ece 0x15cc21581f70892 0x106c0d4818d095e) (w 0x16dc2f381df0bf6 0x2a60b383890baa 0x14e4246894900d9 0x1b623284c50a42)) (q (w 0x5c0a980a90089 0xbec17a81848153 0x23744c282a1008a 0x27405487710e7a) (w 0x59c05280a7007e 0x1440138017003e 0x7e00c824f0b42 0xea416a81c5091d))) (q (q (w 0x218c01fc3d50456 0x82054c0cd0246 0x143c24682cd092e 0xa0415083ad08b2) (w 0xd1c24483ab074e 0x12cc25783310856 0x3c42d381df0836 0x144c1c485d50b6e)) (q (w 0x48c144804507b6 0xfc4d94021819a 0x33409180a90042 0x139c25a8a968043) (w 0x71c30b8949075a 0x384010879913e6 0x8607885db0b4e 0x18fc10681c514c1)))) (q (q (q (w 0x8ec0938058807f 0x10ac0fb856d0b2e 0x63425785730002 0x17ec20d81a9029e) (w 0xe242ea85e703be 0x59c05380a5049e 0x59c050803f008a 0x6400f84d30042)) (q (w 0x1c0288027002e 0x1ca406d848c8003 0x1efc0ef8193056e 0x1a8c06c80dd019a) (w 0x175407885a70ec6 0xcc40f940198712 0xf54599801f89ce 0x33402281df0032))) (q (q (w 0x1e64371812310c6 0x120200cc0010e8a 0xeb4146845509ae 0x186c0e385e10ab6) (w 0x146c0ef81830436 0xadc0e289a504ea 0x43df80cd0326 0x269430d81ea8043)) (q (w 0x843df8001038a 0xa0c036402181c2 0x1b6416d80690eea 0x1bac0c982a1056e) (w 0x1b7c34586e7156e 0x93c2d385910042 0x40dd87bf094a 0x11406c80dd019a))))) (q (q (q (q (w 0xc240bf850e8043 0x2a5c2ca834b0996 0x13fc2cc8059084a 0x29c22087770ae6) (w 0x171406c80dd01c2 0x17542db80f10bb6 0x1fcc51881df0712 0x71c15c403f8712)) (q (w 0x26cc039822b0e5a 0x9ac0628281007e 0x15a400c84530246 0x1efc01085b3019a) (w 0xadc46840198002 0x193c1ea81c70752 0x8406780cd0032 0x2a5457440198002))) (q (q (w 0x71c30b8949075a 0x3840e2801913e6 0x11401080f10b4e 0xadc0e3852e8033) (w 0x52a010c0cd0326 0x77c0108077003e 0x33c36e80cd0f7e 0x400c8093008a)) (q (w 0xf40d480ca8033 0x179c2fd80a5029e 0x10b4375401f8036 0x1b9c37184a50bb6) (w 0x6ec00c8167003e 0x1b62010c00108a6 0x1b9c01081470242 0x59c2e2801f0dc6)))) (q (q (q (w 0x40dd8453094a 0x112010c0450032 0x8436e8167003e 0x6400081bb08a6) (w 0x46c186849e8043 0x79422082e101f2 0x1b8c00d84a50b8a 0x1b6c2c7868b0dbe)) (q (w 0x6ec0b3801f0dba 0x59c00f86e708a6 0x640dd800108a6 0x82a00cc0450042) (w 0x263a00fc06b147e 0x4063806b147e 0x641c487f3064a 0x38405940218f7e))) (q (q (w 0x77c1c487f3064a 0x1460de898e807f 0xc94010803f0bf6 0x11400c83890fe6) (w 0x2adc06386148043 0x166192803f8246 0x1312034c375012d 0x1a427089430156)) (q (w 0x1b6c2c7815b0682 0x19c031831b018e 0x1ac02e86d90c1e 0xc9422987bf00b2) (w 0x1b9c34586df0dae 0x8400080190dba 0x660e48001800e 0x218c0eb80710ecd)))))) (q (q (q (q (q (w 0x53443f81750e9e 0x77c06680e1112a 0x1fcc0c581230d7a 0x1141ed85130712) (w 0x8bc1f94021864a 0x744467405983b6 0x3040b340218042 0x82033c34f0c46)) (q (w 0x8600080170032 0x7c10580c710fd 0xe243f98129064a 0x7e0ef87bf01c2) (w 0xe242fd87f300a1 0x8400c801f064a 0x1efc01f401f808a 0x2fc17a403f864a))) (q (q (w 0x183c06383210db6 0xfc035805d0db2 0xabc12786eb0b42 0x6400f83250f7e) (w 0x92a000c0210002 0x1b7400c8325132a 0xeea000c0450002 0x12cc14c845903c2)) (q (w 0xe9c1d483310542 0x19424686f3075a 0x169c37a86d30de2 0x144c1c485d501e2) (w 0x7456286ff07b6 0x6600086fb0dfa 0x28144a482850b0d 0x173426280e90bde)))) (q (q (q (w 0x1d444481e102d6 0x1a3c37b838d0206 0xe242db80f10b4e 0x7456280410376) (w 0x7e17086fb0dfa 0xdc4a4837507d9 0x1bcc01985cd09e2 0x7400c82e1003e)) (q (w 0x1bdc56280410252 0x1bd436986fb0d1e 0x1bfc07885a70dfa 0x11406681bb0002) (w 0x1bf408886fa8033 0x115c2608af0803b 0x138c0c1803903e2 0x5ac0b881c31112))) (q (q (w 0x1bec34786f7003a 0x1bfc1c485b70dfa 0x1b4c0b380a5014e 0x6602280010032) (w 0x29c052803504e5 0x16dc08886fc803b 0x1bec36981750712 0x1bfc00c8325008a)) (q (w 0x7341c740198002 0x6409f86110246 0x184200cc0010dea 0x403e805d03a2) (w 0x132a00cc019003f 0x1bcc1a0858f00d2 0xc6c2b980c702b6 0x184409480631582))))) (q (q (q (q (w 0x1bbc09181bb00ba 0x6437a868f0dee 0x436986ff0f7e 0x2840fe86328043) (w 0x8419281c50da6 0x71c30840218002 0xdcc30d8632806b 0x17342628919006e)) (q (w 0x1bdc0b581790386 0x1bd436986fb0d1e 0x8240dd85a70002 0x1bbc31e86f30066) (w 0xec1708019019a 0x1fcc37f80f102ce 0x8400086d30712 0x640a183248033))) (q (q (w 0xe243f986d30df6 0xc9200cc0010042 0x2b04010c05f006a 0x409180190de2) (w 0x409186f5041e 0x9f414f4001803e 0xe741b689cd0033 0x4d41c1826d124a)) (q (w 0x15ec24581330a02 0x1bbc00081230136 0x5142de401f8da6 0x7c0b380cd0c7a) (w 0x93c28c86ef0002 0x1bc403580208067 0x245c4a040218066 0x151415b846301da)))) (q (q (q (w 0x1efc000812302ca 0xefc00c836c8067 0x104c1ce887d062e 0x15ec0f78383082e) (w 0x1baa00cc09b0002 0x168428d859b04ee 0x3c412782750bd6 0x47c03086db0c9e)) (q (w 0x8400080190dae 0x1c240a240378066 0x59c00080e101a2 0x1140108033006e) (w 0x40f3857a8067 0xa444e2827a806f 0x230c3fa832d0536 0x19ec1c1804d082e))) (q (q (w 0x26c00081230af6 0xe408f81c08073 0xee000812302ca 0xf7c07b80110131) (w 0x71453e8011841a 0x230c20b809b10fa 0x4d201fc57b0706 0x26a428e8041840a)) (q (w 0x104c01f832500d6 0x48c2bd838310fa 0xec3df809b0002 0x166c0da403f8066) (w 0x47c03086db0c9e 0x146c01d803f0dae 0x93c13a85eb0b42 0xcc0108001094a))))))) (q (q (q (q (q (q (w 0x87c0614033808a 0x1140008167019e 0xc9a019c0210066 0xcc0b287bf0b46) (w 0x201dc1230002 0xd201fc0330d72 0xb4420b403580be 0x1962bd80518706)) (q (w 0xcc01d87bf00a1 0x6e402940518002 0x4032805103ba 0xcc01f803b0f7e) (w 0xedc1bb40518042 0x2adc32786eb046a 0x8402880610db6 0xec3df82490002))) (q (q (w 0x252010c033007e 0x112019c009001e 0x95c01940218042 0x8600380208077) (w 0x64444816b0411 0x1b4c13a85630206 0xd4378403f8042 0x3341234035807e)) (q (w 0x674000801902ce 0x27a01fc00104da 0xd601f80350072 0xfc01a81c711a1) (w 0x5140004035800e 0x40f78086807f 0x47c067806680a3 0xdc34586e50c9e)))) (q (q (q (w 0x41368051003e 0xd4192803f0042 0xe40e54037800e 0xdc01a83250002) (w 0xdc01a83250d92 0x435c8035800e 0x7440e4860a806f 0xdc01a81230073)) (q (w 0x1bec2ca86fe806b 0x1461c1857a806f 0x9da00cc01902cd 0x193c06b86eb033a) (w 0x7c00c86e50db6 0x59c2d0851b0bd6 0x84127827501e2 0xfc01a80d10002))) (q (q (w 0x13c0004019800e 0x48c026857a803f 0x1c8a01fc00100c2 0xfc095839711ca) (w 0x6401a8123003e 0x7e003824f0a32 0x48c0b380410af5 0xd400f80d10002)) (q (w 0x1f541d680bc807f 0x1b6c36c824f0b42 0x84000803f0dca 0xd400f80d10032) (w 0xfac0e28010807f 0x104c20b88c30fea 0x1142bd80510676 0x8400081670136))))) (q (q (q (q (w 0xd400f80d10032 0x6401f88d1007e 0x660e88011800e 0xd7c14f802306d9) (w 0x1fc42ef892506aa 0x26c028857b0826 0x4400f80d102ce 0x234400c8001006a)) (q (w 0x400886b90032 0x462a88001800e 0x1ac02f83510649 0x6400887068033) (w 0x263c33740018002 0x433e832502ea 0x71c13a8563008a 0x26c0a186fa8023))) (q (q (w 0x158c0e383250262 0x26c04f801104ea 0xd62008c0110262 0x121c2fd4019915a) (w 0x33402282b70cde 0x1eb200fc0010c7a 0xeb428780218392 0x17542598331074e)) (q (w 0x215c33e40238712 0x19bc0ef83250046 0x34c0df40238002 0x8c0c580710c92) (w 0xf6c28982750aa6 0x19bc06686670cf2 0x3cc31440238002 0xc9401ac887083e)))) (q (q (q (w 0x433b80f10bb6 0x14c402d80e6807f 0x2a14447815d00fe 0x19e41c485d50ac6) (w 0x8cc11a80590cce 0x9d428d81df151a 0xfc00086850cde 0x181c33b838d0046)) (q (w 0x7c02280170002 0x83411f40238022 0x7143d68839051a 0x11435e83250392) (w 0x19dc00f80170046 0x7e00880010cde 0x8e098836b115d 0x4bc3e980250349))) (q (q (w 0x6600c812e804b 0x1af406689370259 0x9d42b18019007f 0x8c0128325002e) (w 0x7e00f80450206 0x407980d50105 0x192401085ac8047 0x15401140218cea)) (q (w 0x7143df88f11306 0xc943378021064a 0x176c19280350002 0x19f2010c00101e2) (w 0x84000866f06b6 0x7c33b82750ac6 0x8602280110002 0x7fc31b80d509d5)))))) (q (q (q (q (q (w 0x71407986770392 0x19dc1928035064a 0x7d433e40238002 0x433780358316) (w 0x3c42ed85c50046 0x440108045002e 0x544456825e8043 0xc4eb40238f96)) (q (w 0x1f4c0988023004a 0x229424e4003825e 0x1bfc3e7830d0306 0xc943df86fb055e) (w 0x171413a85530c22 0x3ac32e402381e2 0x29cc4a7835b0af2 0x22b456982a10576))) (q (q (w 0xabc19284850342 0x158c12785a10f7e 0x8c07885c504ea 0x247c05740238006) (w 0x8c37a81df064a 0x12dc09b40238006 0x644381830d0083 0x114c37b86f30c22)) (q (w 0x21fc48f820a809b 0xfbc3b3405183be 0x14e0ba86ad0d8e 0x14402984950081) (w 0x1d3c3b3824f0fde 0x9d42b1898f02ea 0xc2298325009a 0x4400f80210046)))) (q (q (q (w 0x166c1b38658809b 0x13437a87330e9a 0x146c12785a10046 0x4407885eb04ea) (w 0x2bda008c01f0042 0xbec00fc28d0fd2 0x1bec2b3826f05ee 0xfc1c485b7158a)) (q (w 0x1bd413a8563064a 0xc1928017007e 0x8400882750ac6 0x1240124003808a) (w 0x15fa008c12f0052 0x54459640218316 0x72415740238fa6 0x231c45688228093))) (q (q (w 0xc08180010cda 0x18041c98220809b 0x14e13a851b03b6 0x57428380e303c5) (w 0x166354813080ab 0x1b9c000866d015a 0x104375405b8dba 0x1b6c36f87bf055e)) (q (w 0x7240228453092a 0x6ba020c05b0dba 0xaa402980550d42 0xa640b781770a36) (w 0x278422b802104ea 0x114371868b0dbe 0x5c00883251492 0x19b436986db0082))))) (q (q (q (q (w 0xe001804d0002 0x19f434085e50721 0x1bea020c0010cee 0x1fa42f0404d823a) (w 0x231c456815480a7 0x15e202ac7bf057a 0xeb40af88c7115a 0x28fc3638175091a)) (q (w 0x1344c78055064a 0x93c13a87ef0ac6 0x5ca026c0030082 0x13437a805583be) (w 0x200a026c0030082 0x16e456857906b6 0x221c20f886b0c51 0x19dc032c4a50bb6))) (q (q (w 0x1efc02480010cde 0x72402d83248093 0x22e413a8563118e 0x4b2024c04d0092) (w 0x3ac05a894d01be 0x25940c1825f00a6 0x1363df8151115a 0x17b2029c7bf12c9)) (q (w 0x1e7c029405b95ee 0x1efc02680538d82 0x13600180490082 0x9d42b180510de5) (w 0x4b40c180de80a3 0xc940a8838b12ca 0x158c3df898f132a 0x22b4400406784ea)))) (q (q (q (w 0x19c37a406d82a2 0x1240018041009a 0x4032866e8083 0x1efc0e48052809b) (w 0x1363df8249009a 0x2654075806d0649 0x146c2cd898f0cb2 0x9d42f585a10ac6)) (q (w 0x1ccc3a684a5049e 0x402686770dea 0x12402087bf0492 0x244428740418006) (w 0x11c428840498bca 0xd2447b84e10976 0x1a422482c7095e 0x215c2dc848d0882))) (q (q (w 0x19cc33e868103be 0x1fbc33c86670cde 0x16dc07885c5049e 0xf6c28983890baa) (w 0x1543f4805a809b 0xc0008017009a 0x2654010404d8082 0x5c37a8027064a)) (q (w 0x1f2013c041009a 0x5c000866f006a 0xb9c00f83f0806b 0x16dc0e483250ace) (w 0x1bec37880350712 0xfc03e401f958a 0x158c00b8035003e 0x104001801f84ea)))))))) (q (q (q (q (q (q (q (w 0x82013c045004e 0xd6192802182ea 0x19b416d80590db9 0xde418240418002) (w 0x25cc0e886310c1e 0x1b6436e8041039e 0x1272001c003004e 0x1c1c18180f10b8a)) (q (w 0x10601d8002804f 0x13b4535820114a5 0xc9423681c5038e 0x26fc01f8027149a) (w 0x4c00782550012 0xeb413a856304ba 0x1c2c2a88707091a 0x4338824f0fde))) (q (q (w 0x1c6c02080170dde 0x11bc013404d8006 0x1c2c2a8804d0e42 0xc38d8041002e) (w 0x15440014027808a 0x9c020801e809b 0xa6200fc045009a 0x17542598331145e)) (q (w 0xdbc2cf40278712 0x106000867104ee 0x12942e280c90bfd 0x110402086730cde) (w 0x10600086810cfa 0x8c567404d8fd2 0x23c4456879f0b8e 0xf24087841280ab)))) (q (q (q (w 0x93424c40598346 0xdbc20b88c305f6 0x16e3df84410b2a 0x26c211829106d9) (w 0xd4c51887f505b2 0x23c37f811901fe 0x1efc02a805b0e36 0x3c42e282750ac6)) (q (w 0x1bea02ac04100b2 0x9d42b180550486 0x15600f80450082 0x158c01f8a69131d) (w 0xdbc13b403f84ea 0xc9401f86ef006e 0x11402080f50022 0x1cb45948768806f))) (q (q (w 0xe4437f873d0cc2 0x3d412785a1075a 0x3fa02cc0ff05f6 0x1f543b0405b90b2) (w 0x1bec39c8b1d0e52 0x28c02d83ad00b2 0x3d401b824f0b42 0x195a026c041009a)) (q (w 0xfc37f86fb0882 0x295a01fc3890b6e 0x7e415283ad0b82 0x1c243838717038e) (w 0x13412d825d0dde 0x10407a803f064a 0x11401b824f0b42 0x2a01bc01f00aa))))) (q (q (q (q (w 0x11400080f10bb6 0x10445c83608083 0xce01b87bf0066 0x1c0c0c4844109a9) (w 0x1360ba898f0dfe 0x1bec02aca110ecd 0x17142ed85eb009a 0x14413a80f10ac6)) (q (w 0x514011806f064a 0x7c0228041115a 0xcb2011c0370066 0x230c20b86c50522) (w 0x2c41c187eb0826 0x146552859e809b 0x3c42e28441093e 0x1bec02a873880b3))) (q (q (w 0x134051806f00b2 0x544456802f038e 0x14c07885eb0082 0x8c02287bf0082) (w 0x8e01b8033003e 0x97c23381b70925 0x3c009825304ba 0xdc01182570012)) (q (w 0x215c443897a8047 0xc92017c66f0cfa 0x40178025007e 0x40c02283890baa) (w 0x1a441b78594804b 0x19fc33a80d70c92 0x19bc340867d0d0a 0x146c12785a10002)))) (q (q (q (w 0x9407885eb04ea 0xc9401f80448067 0x4601280330022 0x151c18380c90c0d) (w 0x19f433f86730882 0xc1c28440258d02 0x1ffc42985890882 0x22e40e388ad002a)) (q (w 0xfc0ef83251536 0x175402288c70032 0x400880250712 0x69c28288e2802b) (w 0x1d8c3b08767008a 0x40088025002a 0x22b41cf837a802b 0xe0c3f580bd016e))) (q (q (w 0x440008025009a 0x230c19684168033 0x28c4e6859d06de 0x9401f8325038e) (w 0x6400a80010022 0x1442844011808a 0x1c4c39087170882 0x7c01180110e36)) (q (w 0x7c25e8011806e 0x72401a8716802b 0x1c4c0d1855d05e6 0x944129825d0dde) (w 0x4400f801504ae 0x4435c801e802b 0xc9a00cc0110072 0x8e0e486c1056a)))))) (q (q (q (q (q (w 0x9a42f487bf05a1 0x7c00c802307ce 0xbc02240198022 0x600083890baa) (w 0x6f4098809b0411 0x72419281d10172 0x435c82750ac6 0x54008801f0032)) (q (w 0x8423587168003 0x1c4c12f81c9064a 0x3c00982530dde 0x4400082570012) (w 0x460dd817a8003 0xc9200ac19b0649 0x23ec19240198332 0x8e4c083248043))) (q (q (w 0xc92017c9d50649 0x1f34192403393ce 0xde0e28324806b 0xc9201cca230649) (w 0x2cac19240298052 0x1060dd84f6807f 0xc92026c1bb0c95 0x3f419240518d7e)) (q (w 0x156200832480a7 0x7a02cc1bb040d 0x29341cc401f800e 0x15c36b800280b7) (w 0x1c0004003803e 0x171417d849e8003 0x18405d84a5082e 0x1b9c3718441008a)))) (q (q (q (w 0x7e00080030da6 0x104c37583ad0671 0x1b5c36980bb0bbe 0x400180610c9e) (w 0x4f2000c01f008a 0x2343b1400382d6 0x9bc21d891a803f 0x15e26e865b05ea)) (q (w 0x2032c2110001 0x5b4111405580aa 0x15400282270742 0x1efc00a846b007e) (w 0xe840b640678002 0x411382230112 0x204000406988d6 0x402189dc80db))) (q (q (w 0x1ce4be890080e3 0x1c4404822312e2 0xe8427440718002 0x9f444e82f91122) (w 0x400c810704be 0xe001811080eb 0x28aa03bc06700e1 0xb7422e83ad0542)) (q (w 0x9c20d876708de 0x3ec4f481d51536 0xe242ea84370b7e 0x17442eb40278002) (w 0x10dc3d8841b0532 0x11bc09d407f8306 0x1b4203fc07f0ece 0x7642398475048a))))) (q (q (q (q (w 0x115c513888b0892 0x1d8c3b8801f1536 0x9c037807f0dce 0x176c2d3801703a6) (w 0x175421b87b101e2 0x1fe00381830712 0x106c22d84270531 0x20621b85bf0f62)) (q (w 0x2043b381810e51 0x172c17282988103 0x2043968771003e 0x2041d889768103) (w 0x5c0e9802700de 0x115a013c07f0306 0x1ba03fc7450b86 0x11bc25b889910de))) (q (q (w 0x20600080030ece 0x20454d81d50445 0x10dc3d880f10bd6 0x74c00083890baa) (w 0x19c03b8027002e 0x19e1138000804f 0x1d1a03bc3190d09 0x7a4000407f80fe)) (q (w 0x20e0cb80008103 0x200ac0150001 0x41c00040878212 0x23e07d8000811b) (w 0x2049c1010001 0x88c000409581de 0x2661148000812f 0x204fc2250001)))) (q (q (q (w 0x6400040438086 0x28e41b80008033 0x2054c9710001 0x19428140238046) (w 0xbe01780008157 0x2019c0330001 0x1f6c0004035806a 0x2be4e58000815b)) (q (w 0x2058c44b0001 0xe400040b38d0e 0x2d644880008073 0x205cc78b0001) (w 0xfc00040bb9392 0x1060208000807f 0x2032c065031d 0x144000404d809a))) (q (q (w 0x2fe120800080a3 0x2029c0530001 0x27842594001833e 0x1e6052807900f6) (w 0x9e03e80270089 0x1202036c06d00e1 0x174a03dc7870632 0x1fc04f81d50762)) (q (w 0x1fe3df803f0306 0x29655d84770c49 0x150a03fc06d00fd 0x1ec3c440c1841a) (w 0x1ee0c1859d0182 0x29439c83b90ecd 0x1ec00b40a5850e 0x1ee3df803f0086))))))) (q (q (q (q (q (q (w 0x1ce43b3846f0545 0x1b8c18c86ea8183 0xe00180c08187 0xc54d81d50131) (w 0x1efc01f801703a6 0xe242ea84370f62 0x114013806d00fe 0x1ec00a807080db)) (q (w 0xbc059407b808a 0x1502017c7bf007e 0x10f418780a70686 0x163c12284ad0406) (w 0x2a6c00f877102ce 0x1a0439e86e7144e 0x1c400187570ec6 0x176c17080cd002e))) (q (q (w 0x175421b87b101e2 0x1b403d802f0712 0xe0038045004e 0x1b8c36d8a150db1) (w 0x1fe44b803280f7 0x17141d880a51211 0x1c402480f10bd6 0xc3df807f002e)) (q (w 0x25a001c02700da 0x112024c0a900e6 0x25a001c0070006 0x9f4362807182da) (w 0x120c02a8195000a 0x59c04d81d3002a 0x19dc36e80cd0056 0x74c3df803e8057)))) (q (q (q (w 0x1c001806d0056 0x10e40b580348057 0x1fc20c84370f62 0x1d243c2874503a6) (w 0x9c03680030056 0x1fc01180328007 0x9e4d8862c8047 0x8a001c07d0005)) (q (w 0x10fc17b40238f7e 0x14c001402b91b6 0x27c04085428007 0x27a019c04300a2) (w 0x160198005125a 0xce33e80770cfd 0x19fc3398a150ce9 0x1403340358cfa))) (q (q (w 0x1bac47686d8800b 0x1b6c03086e50c9e 0x18600a807480ab 0x1b637280c30dcd) (w 0xe0c13e839506d9 0x1ce0b3809b0af6 0x1cc019c0330d01 0x234028806100da)) (q (w 0x60c00280cd0006 0xd8c0b04051802a 0x6400a895713d6 0xc48082b10986) (w 0x6602880150086 0xc0b3861b0af5 0x60c00a806d019a 0x60c00280190066))))) (q (q (q (q (w 0x145c0b44019802a 0x6600a80030032 0x2d448b836f0621 0xf2448084e9096a) (w 0x187c18c861c80a3 0x19ec030cae10c42 0xcc0b3805f0af6 0xce028806d004e)) (q (w 0x60c066800300fa 0x5400c80050086 0x1d603d86e480a3 0x13ec11c810d0061) (w 0x17c0308383009e 0x15ec04d89dd004e 0xd4066816700ea 0x14403e84370b7e))) (q (q (w 0x60c00a80430032 0x1a200ac0050006 0x11e420840198f7e 0x6401f84a10946) (w 0xc23580390742 0xf2403840198f7e 0x1400a808d0006 0x1b9408886e6804f)) (q (w 0x4f4039816b0dc6 0xc621b87b10042 0x19f434084410935 0x5a407885c50062) (w 0x5400c80cd0006 0x1b9a018c027000a 0xe637286eb034e 0x45c08a87b50121)))) (q (q (q (w 0x148c0d481ab0072 0x53c01e84f10156 0x2cc0b181f10066 0xc0b380790036) (w 0x14640788533019a 0xc41c485d5049e 0x9c03780150032 0xc0128005011e)) (q (w 0x5400c8031004e 0x8200cc07d000a 0xc017831d0fca 0x6e00c80150052) (w 0x8c00a80370091 0x2ca010c0190036 0x1540b3857b041a 0x5400280cd0006))) (q (q (w 0x6c011824f0b42 0x8401280210032 0x6400d80230006 0x5f41c3810c8043) (w 0x3409e88d10af6 0xe066800302ce 0xcd40d6803d00c9 0xe6c22c82cf0666)) (q (w 0x17c401a8b3710ae 0x19f433f86730cea 0x16fc01080030cf2 0x8c12784370b42) (w 0x33400a80190036 0x14c0038045000a 0x23404385788007 0x36335809e800b)))))) (q (q (q (q (q (w 0x19a00ac0830a85 0x6cc158400d801a 0x7ec571401992be 0x7200dc163009a) (w 0x24bc32d4021850a 0xecc3c385a88047 0x1ce40a48745041a 0x1ac39484b7142e)) (q (w 0x1efc001867d0ece 0x7d40c180ae804b 0xfd2012c0250006 0xc012866d00ba) (w 0x941d280b2804b 0x9e106863e804b 0x834321842d0c8d 0x3c42ed80a1004e))) (q (q (w 0x34066802502ce 0x1bac21686e6804f 0x3c42ed80270dc6 0x3c42ed800b004a) (w 0x54059400b804a 0x60c0fa400b8016 0xd7401180c4802b 0x13941d082d3057e)) (q (w 0x11fc00087e309d2 0x28c31f40018f7e 0x54058402389a6 0x2843df80bb0046) (w 0x2c00680cd02ce 0x1ef402c40158006 0x225c04682b7130e 0x12643bc83988047)))) (q (q (q (w 0xbe433a82fb0542 0x213c137802305ee 0x1efc00086810882 0x93c2d0800d019a) (w 0x10dc3d880f10b8a 0x2f2011c0030cfa 0x6c433b80b71086 0x8c4d580bf0c52)) (q (w 0xc00a867d02ea 0x262c4af40158016 0x11843bd84988047 0x2c4220802308da) (w 0x437386e302b6 0x183c3df88f1001a 0x3c436c85c500ba 0x2c001866d00d6))) (q (q (w 0x4443d4001802a 0x51409a400b805a 0x1404e87450023 0x187431f81d10016) (w 0x17403587610e52 0xc0b380a10136 0x111c00e4005819a 0xc8456d850d0c12)) (q (w 0x5d40b485d9002e 0x1ec402b8267052a 0x2e0018175086e 0x2b6c28684430039) (w 0x560ba861f0c12 0x7c2b380210871 0x5d421b87b10d56 0x7e0888640803b))))) (q (q (q (q (w 0x7c0088111002d 0x1ec4005801d002a 0x28402e806b086e 0x5d4066806302ce) (w 0xc0068001000a 0x2b6c010850c8017 0x5d4005872b0d2e 0x1ac21b87b1000a)) (q (w 0x334000806302ce 0x17ca002c003001a 0x1a7402382c3015a 0x21417d831d0096) (w 0x9bc0e88b0105f2 0x2e0ba867f0a1a 0xb04150840d05e1 0x16fc006800b0d02))) (q (q (w 0x9bc3428857086e 0x5d4000867f0a1a 0x2e00180050cfa 0x4600181d1134d) (w 0x19cc008808b0d01 0x215c21b85bf0016 0x433f850d0d0a 0xc002867d02ea)) (q (w 0x187405f863e800b 0x104044892c8017 0x2cc0c1857e8023 0x560ba80110036) (w 0x59c02e80a10016 0x19f2005c003019a 0x34002800b002a 0x2ca002c0010006)))) (q (q (q (w 0xc008801b0032 0x10f2005c001001a 0x6f424e82a1121e 0x1b9c036846f0582) (w 0xe242db80f10b8a 0x1b8c4f083db0a26 0xaa006c6eb0dca 0x1b64005800d0642)) (q (w 0x1b8c02e806b0c1e 0x16dc00289e10cda 0x600180010712 0x2001c2e70721) (w 0x160978001800e 0x24c0ac8157012d 0x22b40008005118a 0x24000c0450002))) (q (q (w 0x1e12a8000800b 0x2004c2510001 0x4c000400b801e 0x3e1298000801b) (w 0x24ca008c8f50001 0x19c4008805f0762 0x4600280010e0e 0x16a009c03b0001)) (q (w 0x168409780cd012a 0x4c38b82a5049e 0x4405c87090e0e 0x400680050016) (w 0x213a00ac00f000e 0x16dc2be87070006 0x438981750712 0x1b5c006800b000a))))))))) (q (q (w 0xe00880530002 0x2a8c09783ad12d9 0x93c2d0801505da 0x4405c8709054a) (w 0xc00987170e0e 0x400680050016 0xc03e800f000e 0x7800905f2)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h55 h59 h60 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1334 82),Z2450,Z3886⟩,⟨(R u1 Z426 1),Z1799,Z2782,Z3977⟩,⟨Z658,Z2016,(R u63 Z3272 63),(R Z4062 u121 121)⟩,⟨(R (R Z995 u24 24) u28 28),(R u107 Z2254 107),Z3642,(R (R Z995 u24 24) u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1473 u61 61),(R (R Z2538 u115 115) u121 121),Z3914⟩,⟨Z518,Z1852,(R u88 Z2898 88),Z4004⟩,⟨(R (R Z723 u80 80) u94 94),Z2047,Z3385,Z4102⟩,⟨Z1070,Z2311,Z3739,Z1070⟩⟩,⟨⟨(R u1 Z211 1),(R u63 Z1569 63),(R u60 Z2652 60),Z3935⟩,⟨(R Z588 u28 28),Z1901,Z2990,Z4024⟩,⟨Z788,Z2117,Z3488,Z4132⟩,⟨(R u88 Z1156 88),Z2345,Z3816,(R u88 Z1156 88)⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1735 98),Z2736,Z3957⟩,⟨Z634,Z1958,Z3220,(R Z4043 u91 91)⟩,⟨(R u82 Z903 82),(R u123 (R u107 Z2199 107) 123),Z3578,(R Z4153 u115 115)⟩,⟨Z1251,Z2374,Z3861,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1366 u28 28) u59 59),Z2459,Z3898⟩,⟨(R u65 Z449 65),(R u34 Z1811 34),Z2794,Z3982⟩,⟨Z664,Z2025,Z3321,Z4084⟩,⟨Z1037,Z2267,Z3663,Z1037⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1498 u94 94) u125 125),(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨(R Z536 u43 43),Z1872,Z2922,Z4008⟩,⟨(R u7 Z735 7),Z2055,Z3432,(R Z4108 u115 115)⟩,⟨(R u18 Z1081 18),(R (R Z2326 u111 111) u125 125),Z3760,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),(R u60 Z2656 60),Z3940⟩,⟨(R u92 Z607 92),(R u34 Z1911 34),(R u60 Z3085 60),(R Z4028 u115 115)⟩,⟨(R Z801 u32 32),(R u34 Z2128 34),Z3517,Z4137⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2358,Z3828,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u7 Z318 7),(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨Z643,(R u7 Z1971 7),(R (R (R Z3227 u94 94) u125 125) u128 128),(R (R Z4047 u91 91) u121 121)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u123 (R u107 Z2212 107) 123),Z3594,Z4158⟩,⟨Z1267,Z2379,Z3868,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,(R (R Z2482 u111 111) u128 128),Z3902⟩,⟨(R Z483 u2 2),(R u98 Z1826 98),Z2804,Z3986⟩,⟨Z670,Z2039,Z3328,(R Z4091 u115 115)⟩,⟨Z1046,Z2285,Z3686,Z1046⟩⟩,⟨⟨Z176,Z1508,(R u98 (R u82 Z2586 82) 98),(R Z3923 u91 91)⟩,⟨(R u107 Z545 107),Z1880,(R (R Z2935 u59 59) u61 61),(R Z4012 u121 121)⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z2064,Z3447,Z4113⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2331,Z3773,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨Z287,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2697 u84 84) u115 115) u124 124),Z3945⟩,⟨Z622,(R u98 Z1932 98),(R u60 (R (R Z3096 u28 28) u59 59) 60),Z4033⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2137 34),Z3539,(R Z4142 u115 115)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2363,Z3833,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1765,Z2757,Z3968⟩,⟨Z648,(R (R Z2006 u71 71) u111 111),(R u63 Z3236 63),Z4053⟩,⟨Z926,(R u60 Z2235 60),Z3613,Z4164⟩,⟨Z1288,(R u63 Z2390 63),Z3877,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1464,Z2488,Z3909⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),(R Z2880 u55 55),Z3994⟩,⟨Z706,Z2043,Z3337,Z4095⟩,⟨Z1063,(R Z2300 u61 61),Z3706,Z1063⟩⟩,⟨⟨Z194,Z1520,(R (R Z2616 u55 55) u59 59),Z3930⟩,⟨(R Z559 u91 91),Z1893,(R u60 Z2968 60),Z4018⟩,⟨Z781,(R Z2088 u43 43),Z3463,(R Z4127 u115 115)⟩,⟨(R u82 Z1121 82),Z2341,Z3789,(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z302 7),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3952⟩,⟨Z630,(R u98 Z1943 98),(R Z3198 u61 61),(R Z4038 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2154 98),Z3572,Z4146⟩,⟨Z1239,Z2368,Z3854,Z1239⟩⟩,⟨⟨(R u1 Z420 1),Z1779,Z2768,Z3973⟩,⟨Z653,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 Z3266 63),Z4058⟩,⟨Z937,(R u60 Z2242 60),Z3635,Z937⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u63 Z2402 63),Z3882,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1355,Z2453,Z3895⟩,⟨(R u65 Z437 65),(R u34 Z1801 34),Z2787,(R Z3978 u121 121)⟩,⟨Z659,Z2019,Z3317,Z4064⟩,⟨Z1023,(R u107 Z2256 107),Z3644,Z1023⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2541,(R Z3915 u121 121)⟩,⟨Z520,Z1854,(R u88 Z2901 88),(R Z4005 u115 115)⟩,⟨Z724,Z2051,Z3412,Z4104⟩,⟨Z1072,Z2320,Z3745,Z1072⟩⟩,⟨⟨(R u1 Z212 1),(R u63 Z1571 63),Z2653,Z3936⟩,⟨(R Z590 u28 28),Z1903,Z3010,Z4025⟩,⟨Z790,(R u34 Z2119 34),Z3495,Z4134⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2354,Z3823,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z314 7),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),(R Z3958 u121 121)⟩,⟨Z637,Z1959,(R (R Z3224 u125 125) u128 128),(R (R Z4044 u91 91) u115 115)⟩,⟨(R u82 Z910 82),(R u123 (R u107 Z2204 107) 123),Z3579,(R Z4154 u115 115)⟩,⟨Z1254,Z2375,Z3863,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1367 u59 59),Z2460,Z3899⟩,⟨(R u65 Z450 65),(R u34 Z1812 34),Z2799,(R Z3983 u91 91)⟩,⟨Z665,Z2028,Z3323,Z4086⟩,⟨Z1038,(R Z2275 u124 124),Z3665,Z1038⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨Z539,Z1874,Z2932,Z4009⟩,⟨Z747,Z2057,Z3437,Z4109⟩,⟨(R u18 Z1082 18),(R (R Z2328 u111 111) u125 125),Z3762,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),(R u60 Z2664 60),Z3942⟩,⟨(R Z613 u80 80),(R u34 Z1916 34),(R u60 (R Z3092 u59 59) 60),Z4029⟩,⟨Z830,(R u34 Z2131 34),Z3521,(R Z4138 u121 121)⟩,⟨(R u88 Z1218 88),Z2359,Z3829,(R u88 Z1218 88)⟩⟩,⟨⟨(R u7 Z320 7),(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨Z645,(R Z1979 u55 55),(R (R Z3228 u94 94) u125 125),(R Z4049 u91 91)⟩,⟨Z917,(R u123 (R u107 Z2216 107) 123),Z3596,(R Z4159 u121 121)⟩,⟨(R Z1282 u91 91),Z2380,Z3873,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1452,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3905⟩,⟨(R Z484 u2 2),(R u98 Z1827 98),Z2805,Z3990⟩,⟨Z671,Z2040,Z3331,(R Z4092 u115 115)⟩,⟨Z1051,Z2294,Z3691,Z1051⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1509,(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨(R u107 Z547 107),Z1881,(R (R Z2938 u59 59) u61 61),Z4015⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2070,Z3451,Z4124⟩,⟨(R u82 Z1109 82),Z2332,Z3774,(R u82 Z1109 82)⟩⟩,⟨⟨Z293,(R u98 (R u65 Z1692 65) 98),Z2700,Z3948⟩,⟨Z624,(R u98 Z1936 98),Z3177,(R Z4034 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2145 98),Z3543,Z4143⟩,⟨(R u88 (R Z1231 u84 84) 88),Z2364,Z3835,(R u88 (R Z1231 u84 84) 88)⟩⟩,⟨⟨Z406,(R Z1768 u43 43),Z2761,Z3969⟩,⟨Z650,(R (R Z2007 u71 71) u119 119),(R u63 Z3246 63),Z4055⟩,⟨Z934,Z2236,Z3620,(R Z4166 u121 121)⟩,⟨(R u18 Z1293 18),(R u63 Z2392 63),Z3879,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1469 u61 61),Z2499,Z3911⟩,⟨Z512,(R u98 Z1838 98),(R (R Z2881 u24 24) u55 55),Z3997⟩,⟨(R (R Z718 u80 80) u94 94),Z2044,Z3339,Z4096⟩,⟨Z1064,(R Z2302 u61 61),Z3733,Z1064⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1526 u32 32),(R (R Z2619 u55 55) u59 59),Z3931⟩,⟨Z565,Z1894,(R u60 Z2969 60),Z4020⟩,⟨Z782,(R u107 Z2091 107),Z3465,Z4128⟩,⟨Z1129,Z2342,Z3801,Z1129⟩⟩,⟨⟨(R u7 Z303 7),(R u98 Z1730 98),(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨Z631,(R u98 Z1944 98),(R Z3199 u61 61),(R Z4040 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2157 98),Z3574,(R Z4147 u121 121)⟩,⟨Z1242,Z2369,Z3858,Z1242⟩⟩,⟨⟨(R u1 Z421 1),(R u107 Z1781 107),Z2776,Z3974⟩,⟨Z654,Z2011,(R u63 Z3267 63),(R Z4059 u115 115)⟩,⟨(R (R (R Z965 u84 84) u91 91) u115 115),(R u60 Z2243 60),Z3637,(R (R (R Z965 u84 84) u91 91) u115 115)⟩,⟨(R u82 Z1323 82),Z2435,Z3883,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u28 28) u59 59),Z2456,Z3896⟩,⟨(R u65 Z443 65),(R u34 Z1802 34),Z2788,Z3980⟩,⟨Z660,Z2020,Z3318,Z4079⟩,⟨Z1025,(R u107 Z2258 107),Z3651,Z1025⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3917⟩,⟨Z524,Z1866,(R (R Z2906 u119 119) u128 128),(R Z4006 u115 115)⟩,⟨(R u7 Z726 7),Z2052,Z3417,Z4105⟩,⟨Z1074,(R (R Z2323 u111 111) u125 125),Z3756,Z1074⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z1572 63),Z2654,(R Z3937 u121 121)⟩,⟨(R u92 Z594 92),(R u34 Z1906 34),(R (R Z3013 u121 121) u124 124),Z4026⟩,⟨Z792,(R u34 Z2122 34),Z3496,(R Z4135 u115 115)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2356,Z3826,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨(R u7 Z315 7),(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨Z638,(R u7 Z1962 7),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4045 u91 91)⟩,⟨(R u82 Z912 82),(R u123 (R u107 Z2206 107) 123),Z3589,(R (R Z4155 u115 115) u121 121)⟩,⟨Z1259,Z2376,Z3864,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u92 Z1432 92) 96),Z2461,Z3900⟩,⟨(R u65 Z452 65),(R u34 Z1813 34),Z2801,(R Z3984 u91 91)⟩,⟨Z666,Z2031,Z3325,Z4088⟩,⟨Z1043,Z2276,Z3670,Z1043⟩⟩,⟨⟨Z172,Z1506,(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨(R u107 Z542 107),Z1875,(R (R Z2933 u59 59) u61 61),Z4010⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2060,Z3439,Z4110⟩,⟨(R u18 Z1083 18),Z2329,Z3763,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),(R u60 Z2665 60),Z3943⟩,⟨Z618,(R u34 Z1917 34),(R u60 (R (R Z3093 u28 28) u59 59) 60),Z4030⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2134 34),Z3524,Z4140⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2361,Z3830,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨(R u7 Z323 7),(R u98 (R Z1745 u66 66) 98),Z2753,(R Z3964 u91 91)⟩,⟨Z646,Z1985,(R (R Z3229 u94 94) u128 128),Z4051⟩,⟨Z922,(R (R u107 Z2218 107) u111 111),Z3598,Z4161⟩,⟨(R (R Z1283 u91 91) u121 121),Z2381,Z3874,(R (R Z1283 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1453,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3906⟩,⟨Z486,(R u98 Z1828 98),Z2859,Z3992⟩,⟨Z692,Z2041,Z3333,Z4093⟩,⟨Z1052,(R Z2297 u61 61),Z3697,Z1052⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1510,Z2597,Z3927⟩,⟨(R u107 Z551 107),Z1886,Z2965,Z4016⟩,⟨Z778,Z2083,Z3460,Z4125⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2333,Z3784,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R u65 Z1694 65) 98),Z2707,Z3949⟩,⟨Z626,(R u98 Z1937 98),Z3195,(R Z4036 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2148 98),Z3553,Z4144⟩,⟨Z1235,Z2365,Z3837,Z1235⟩⟩,⟨⟨(R u1 Z411 1),(R Z1770 u43 43),Z2762,Z3971⟩,⟨Z651,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4056⟩,⟨Z935,(R u60 Z2240 60),Z3632,Z935⟩,⟨(R u18 Z1297 18),(R u63 Z2396 63),Z3880,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1470 u61 61),Z2511,(R Z3912 u115 115)⟩,⟨Z513,(R u98 Z1839 98),(R (R Z2883 u24 24) u55 55),Z3998⟩,⟨(R (R Z720 u80 80) u94 94),Z2045,Z3341,(R Z4097 u121 121)⟩,⟨Z1065,Z2307,Z3735,Z1065⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u63 Z1566 63),(R (R Z2620 u55 55) u59 59),Z3933⟩,⟨Z572,Z1898,(R u60 Z2977 60),Z4021⟩,⟨Z784,(R u107 Z2103 107),Z3467,Z4129⟩,⟨(R u7 Z1141 7),Z2343,Z3803,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1731 98),(R (R Z2724 u55 55) u61 61),(R Z3955 u115 115)⟩,⟨Z632,(R u98 Z1948 98),(R Z3200 u61 61),(R Z4041 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2160 98),Z3575,(R Z4148 u121 121)⟩,⟨Z1247,Z2370,Z3859,Z1247⟩⟩,⟨⟨(R u1 Z423 1),(R u107 Z1790 107),Z2779,(R Z3975 u115 115)⟩,⟨Z656,Z2013,(R u63 (R u60 Z3269 60) 63),Z4060⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R u107 Z2250 107),Z3639,(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2446,Z3884,(R u92 (R u82 Z1328 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1364 u28 28) u59 59),Z2458,Z3897⟩,⟨(R u65 Z446 65),(R u34 Z1810 34),Z2793,Z3981⟩,⟨Z663,Z2021,Z3319,Z4080⟩,⟨Z1032,Z2262,Z3661,Z1032⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z529,Z1867,Z2920,Z4007⟩,⟨(R u7 Z729 7),Z2054,Z3424,Z4107⟩,⟨Z1076,(R (R Z2325 u111 111) u125 125),Z3758,Z1076⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1573 63),(R u60 Z2655 60),Z3939⟩,⟨(R u92 Z601 92),(R u34 Z1910 34),(R (R Z3015 u121 121) u124 124),Z4027⟩,⟨Z795,(R u34 Z2125 34),Z3515,Z4136⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2357,Z3827,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u7 Z317 7),(R u98 Z1739 98),(R Z2749 u119 119),Z3961⟩,⟨Z640,(R u7 Z1965 7),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4046 u91 91)⟩,⟨(R u82 Z914 82),(R u123 (R u107 Z2210 107) 123),Z3591,(R Z4157 u115 115)⟩,⟨Z1260,Z2378,Z3866,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u92 (R (R Z1444 u84 84) u91 91) 92) u124 124),Z2472,(R Z3901 u91 91)⟩,⟨Z455,(R u34 Z1815 34),Z2802,Z3985⟩,⟨Z669,Z2034,Z3327,Z4090⟩,⟨Z1044,Z2281,Z3684,Z1044⟩⟩,⟨⟨Z174,Z1507,(R u98 (R u82 Z2583 82) 98),Z3922⟩,⟨Z543,Z1877,(R (R Z2934 u59 59) u61 61),(R Z4011 u121 121)⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z2063,Z3445,(R Z4111 u121 121)⟩,⟨(R u18 Z1094 18),Z2330,Z3764,(R u18 Z1094 18)⟩⟩,⟨⟨Z281,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2695 u84 84) u115 115) u124 124),(R Z3944 u91 91)⟩,⟨Z621,(R u34 Z1922 34),(R u60 (R (R Z3094 u28 28) u59 59) 60),(R Z4031 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2135 34),Z3538,(R Z4141 u115 115)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2362,Z3831,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨Z353,Z1746,Z2755,Z3965⟩,⟨Z647,(R (R Z2005 u111 111) u119 119),(R u63 Z3235 63),Z4052⟩,⟨Z924,Z2223,Z3603,(R Z4162 u121 121)⟩,⟨(R (R Z1285 u91 91) u121 121),(R u63 Z2385 63),Z3875,(R (R Z1285 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1455,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3908⟩,⟨Z498,(R u98 Z1829 98),Z2871,Z3993⟩,⟨Z695,Z2042,Z3335,Z4094⟩,⟨Z1058,(R Z2299 u61 61),Z3703,Z1058⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1519,(R (R Z2615 u55 55) u59 59),Z3928⟩,⟨(R u107 Z556 107),Z1892,(R u60 Z2966 60),(R Z4017 u91 91)⟩,⟨Z779,(R Z2086 u43 43),Z3462,Z4126⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2339,Z3787,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R u65 Z1695 65) 98),Z2710,Z3951⟩,⟨Z628,(R u98 Z1942 98),Z3196,(R Z4037 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2151 98),Z3560,Z4145⟩,⟨Z1236,Z2367,Z3848,Z1236⟩⟩,⟨⟨(R u1 Z414 1),(R u107 Z1777 107),Z2767,Z3972⟩,⟨Z652,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u63 (R u60 Z3265 60) 63),Z4057⟩,⟨Z936,Z2241,Z3633,Z936⟩,⟨(R u18 Z1306 18),(R u63 Z2398 63),Z3881,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1471 u61 61),Z2512,Z3913⟩,⟨Z515,(R u98 Z1840 98),(R (R Z2884 u24 24) u55 55),Z4000⟩,⟨(R (R Z721 u80 80) u94 94),Z2046,Z3384,(R Z4098 u121 121)⟩,⟨Z1069,Z2309,Z3738,Z1069⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u63 Z1568 63),Z2647,(R Z3934 u115 115)⟩,⟨Z574,Z1900,(R u60 Z2978 60),Z4022⟩,⟨Z786,(R Z2115 u121 121),Z3469,(R Z4130 u121 121)⟩,⟨(R (R Z1151 u24 24) u55 55),Z2344,Z3806,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨(R u7 Z309 7),(R u98 Z1732 98),(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨Z633,(R u98 Z1949 98),(R Z3201 u61 61),(R Z4042 u91 91)⟩,⟨(R u82 Z902 82),(R u98 Z2161 98),Z3577,Z4152⟩,⟨Z1248,Z2371,Z3860,Z1248⟩⟩,⟨⟨(R u1 Z424 1),(R Z1795 u115 115),Z2781,Z3976⟩,⟨Z657,Z2014,(R u63 (R u60 Z3270 60) 63),Z4061⟩,⟨(R u18 Z986 18),(R u107 Z2253 107),Z3641,(R u18 Z986 18)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2448,Z3885,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
