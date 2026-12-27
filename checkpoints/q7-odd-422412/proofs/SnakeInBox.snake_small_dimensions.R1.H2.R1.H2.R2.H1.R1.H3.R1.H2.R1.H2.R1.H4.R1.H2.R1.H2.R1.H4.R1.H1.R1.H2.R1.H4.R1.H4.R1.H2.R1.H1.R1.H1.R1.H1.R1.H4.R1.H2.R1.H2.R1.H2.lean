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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 933955) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695749628042) (lf 16443416787) (lf 3178789)) (node (lf 9961593105863934033926) (lf 7852204085) (lf 105181121517887267174711324) (lf 3457383)) (node (lf 1269787) (lf 1745091) (lf 7584161895) (lf 10939990040)) (node (lf 1368227) (lf 13758980237) (lf 1666395641519816754) (lf 1876131))) (node (node (node (lf 10134560903) (lf 131956025983066) (lf 10134560903) (lf 10134560903)) (lf 3288719403) (lf 6510288981) (lf 3424567)) (node (lf 10403111059) (lf 3825655833) (lf 139103053652125) (lf 3359091)) (node (lf 102815008792731) (lf 1646665) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 30239724216359) (lf 13960339658) (lf 1693423836420833336) (lf 119858445107246))) (node (node (node (lf 221195) (lf 1876082) (lf 221195) (lf 221195)) (lf 62125695672337) (lf 52233044189259) (lf 3260741)) (node (lf 30238247673875) (lf 1532061) (lf 53332287299617) (lf 3506557)) (node (lf 8043618171440365453450) (lf 14564270217) (lf 68727060930605) (lf 10469916700)) (node (lf 89464347826477860678582280) (lf 123709085573321) (lf 8658067569) (lf 1876022))) (node (node (lf 2080514059) (lf 1466419) (lf 120410617757850) (lf 3359067)) (node (lf 48930482233367) (lf 4228309023) (lf 125359560868002) (lf 102264245534736)) (node (lf 10671571094) (lf 120410416439435) (lf 13577380161132188991568) (lf 10604134430)) (node (lf 58827831894059) (lf 63228026183699) (lf 3514795) (lf 12483182650)))) (node (node (node (node (lf 1597575) (lf 123159127523406) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 14832803989) (lf 3326245)) (node (lf 114358941221000) (lf 1482901) (lf 123709890977949) (lf 3441003)) (node (lf 50029725442067) (lf 1745101) (lf 7047274537) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 8389566579) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 15369764960) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 53332287234073) (lf 3211577)) (node (lf 14161436819) (lf 12416524441) (lf 9298154428528259072156) (lf 3252619)) (node (lf 120409073885339) (lf 5973352521) (lf 129758144512170) (lf 10469425180)) (node (lf 56628540203047) (lf 53331750412365) (lf 14020102025498824900700) (lf 11677777966))) (node (node (node (lf 5033385995) (lf 16107044966) (lf 5033385995) (lf 5033385995)) (lf 132503030849705) (lf 12765570287955625001034) (lf 3211591)) (node (lf 30238650327047) (lf 1482909) (lf 106390194929471083827036192) (lf 3408255)) (node (lf 10537312397) (lf 58829174317131) (lf 132507057873101) (lf 95668115193886)) (node (lf 15637749927) (lf 123709085573265) (lf 8657969249) (lf 933942))) (node (node (lf 5301739527) (lf 63225475784723) (lf 68725987057755) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 581699) (lf 893029) (lf 119856431841296)) (node (lf 18144022437905) (lf 8634004080183119200394) (lf 132507057856721) (lf 442403)) (node (lf 90068884478223274941366282) (lf 14295916691) (lf 3244303) (lf 14631329882)))) (node (node (node (node (lf 1335443) (lf 128656685744206) (lf 1335443) (lf 1335443)) (lf 1450157) (lf 14564253847) (lf 3260715)) (node (lf 936845489248239752) (lf 30239992635415) (lf 121510733389981) (lf 3309933)) (node (lf 50029859659795) (lf 1630279) (lf 132506789159081) (lf 123155503644696)) (node (lf 1417385) (lf 5436465227) (lf 8389566517) (lf 1335410))) (node (node (node (lf 92918464454791) (lf 15033319520) (lf 92918464454791) (lf 92918464454791)) (lf 11812593830) (lf 14564368537) (lf 3473723)) (node (lf 117108257235091) (lf 1414164371814629418) (lf 6510338079) (lf 3449251)) (node (lf 120407194820747) (lf 14027399367) (lf 1941613) (lf 113260167282716)) (node (lf 96218610196615) (lf 62127843434513) (lf 16980549869) (lf 138550143057966))) (node (node (node (lf 13624254603) (lf 15704408170) (lf 13624254603) (lf 13624254603)) (lf 11879686289) (lf 121510733439179) (lf 3244363)) (node (lf 87421443301511) (lf 2072733) (lf 15101296856) (lf 3539327)) (node (lf 18144022454295) (lf 58829979607051) (lf 139104396091565) (lf 113260301500446)) (node (lf 12416524425) (lf 132506252353737) (lf 3227907) (lf 113262180548666))) (node (node (lf 3154370571) (lf 63225878437907) (lf 68725718605853) (lf 3490145)) (node (lf 119309428007061) (lf 1630403) (lf 1941733) (lf 9664512016)) (node (lf 53328528777241) (lf 6241755211) (lf 132506990739632) (lf 1597475)) (node (lf 129205167038635) (lf 5973385299) (lf 3424537) (lf 1597541)))) (node (node (node (node (lf 188423) (lf 123159932829786) (lf 188423) (lf 188423)) (lf 1941677) (lf 1728663) (lf 3522863)) (node (lf 5570224147) (lf 11437260579116744491030) (lf 139103322218701) (lf 3408241)) (node (lf 50031738707979) (lf 13893181639) (lf 59930565173291) (lf 128653061865496)) (node (lf 1876141) (lf 114912858300615) (lf 7852597305) (lf 102266258800686))) (node (node (node (lf 110512261243017) (lf 15705350250) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688749) (lf 123709622493337) (lf 3547567)) (node (lf 954862087250813074) (lf 12550758555) (lf 1843297) (lf 3375485)) (node (lf 6862900449933387776138) (lf 14564335817) (lf 68726792478797) (lf 15369207836)) (node (lf 3825541159) (lf 101553901283135817486237712) (lf 1056831) (lf 13825065014))) (node (node (node (lf 909820593553113227) (lf 16912449650) (lf 909820593553113227) (lf 909820593553113227)) (lf 16174686377) (lf 120960977617098) (lf 3211601)) (node (lf 10671546503) (lf 4228341815) (lf 63229100089443) (lf 9663963152)) (node (lf 86441664369572614550798358) (lf 120410416455883) (lf 9298240007367613317292) (lf 15369224222)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 3350935) (lf 15369453626))) (node (node (lf 5301854215) (lf 98968060313746) (lf 53332555702301) (lf 3342691)) (node (lf 972878684850667668) (lf 630857) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 319523) (lf 7315628109) (lf 64329148555347) (lf 14631067738)) (node (lf 129205167022219) (lf 7852466261) (lf 3440927) (lf 15704342595))))) (node (node (node (node (node (lf 1138823) (lf 1597554) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 14832836821) (lf 3195173)) (node (lf 1187857) (lf 1482931) (lf 123709890978005) (lf 3211625)) (node (lf 17044376608779) (lf 1679561) (lf 62129454243913) (lf 95667712540696)) (node (lf 1400995) (lf 14832771277) (lf 1666395641519685682) (lf 835619))) (node (node (node (lf 11208302727) (lf 14630666330) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 53332287332377) (lf 3473719)) (node (lf 12013723795) (lf 3825639449) (lf 9298167940976811344076) (lf 3391859)) (node (lf 120407194837147) (lf 5436416071) (lf 1630361895557480490) (lf 10469269532)) (node (lf 56628003282983) (lf 13960339654) (lf 1693423835615526968) (lf 123156980039726))) (node (node (node (lf 352267) (lf 16912449637) (lf 352267) (lf 352267)) (lf 11879702701) (lf 52233044189211) (lf 3293509)) (node (lf 30238650343447) (lf 2072763) (lf 106390194929471084095537232) (lf 3539325)) (node (lf 1286173) (lf 15638012041) (lf 110016824868412175078228012) (lf 138548935098396)) (node (lf 11879653543) (lf 132505178595529) (lf 8658067553) (lf 835638))) (node (node (lf 3154255883) (lf 32439284441139) (lf 1810525) (lf 3391835)) (node (lf 48929945346057) (lf 4228243487) (lf 1876069) (lf 9664225296)) (node (lf 18144022470681) (lf 129206509461643) (lf 13577380161132188991536) (lf 138549069316126)) (node (lf 58827026554891) (lf 12470404363979179180050) (lf 3547567) (lf 138550948364346)))) (node (node (node (node (lf 1204363) (lf 13825253454) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 9003002018649834406036) (lf 3309863)) (node (lf 936845489248239752) (lf 2007221) (lf 139103053766869) (lf 3457387)) (node (lf 32437539397643) (lf 1876173) (lf 7584161865) (lf 13087473688)) (node (lf 1384611) (lf 15906480269) (lf 7852679253) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 15033221216) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 6510288921) (lf 3359035)) (node (lf 7748434236364146507923) (lf 101716906541208) (lf 9298167940976408625308) (lf 3375481)) (node (lf 102815008776339) (lf 7047094345) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 56628003266567) (lf 53331750412361) (lf 1711438235534524524) (lf 128654538260526))) (node (node (node (lf 5033517067) (lf 933990) (lf 5033517067) (lf 5033517067)) (lf 11879702673) (lf 12765570287955625000986) (lf 3342663)) (node (lf 10256632912558071889926) (lf 2072757) (lf 106390194929469984315408416) (lf 3441023)) (node (lf 14832345237) (lf 58829979639883) (lf 132507057873069) (lf 10603642910)) (node (lf 12416589993) (lf 132505178595473) (lf 3162371) (lf 16912449590))) (node (node (lf 3154370577) (lf 32439284424723) (lf 53332555816989) (lf 3318163)) (node (lf 84122774184073) (lf 614467) (lf 958565) (lf 123154966773776)) (node (lf 53328528793625) (lf 8634058123378647646346) (lf 132507057856689) (lf 1335350)) (node (lf 102816082665643) (lf 14698569875) (lf 3178773) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 131955220676686) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 1777815) (lf 3309867)) (node (lf 1204243) (lf 11437260579666835947558) (lf 139103053766813) (lf 3342701)) (node (lf 32437673615371) (lf 56630151028807) (lf 131957033566376) (lf 10201374744)) (node (lf 1482921) (lf 5436465223) (lf 112434676543674628493180980) (lf 16912449571))) (node (node (node (lf 92919001325703) (lf 138553498501216) (lf 92919001325703) (lf 92919001325703)) (lf 11745444006) (lf 15101272265) (lf 3506491)) (node (lf 117108525670547) (lf 1414164371814629402) (lf 6376087631) (lf 3539321)) (node (lf 120409073901723) (lf 14564270279) (lf 68727060930667) (lf 119857237147676)) (node (lf 95668787273890) (lf 62128917192781) (lf 16980484317) (lf 12482723894))) (node (node (node (lf 11476885643) (lf 138554169589866) (lf 11476885643) (lf 11476885643)) (lf 16174686381) (lf 121510733439131) (lf 3342667)) (node (lf 10671562903) (lf 16980025501) (lf 15101296848) (lf 83572547584016)) (node (lf 2214846491) (lf 99739700883462732043010058) (lf 139104127393965) (lf 119857371365406)) (node (lf 15637881001) (lf 123709085524113) (lf 3260675) (lf 119859250413626))) (node (node (lf 5301854219) (lf 92487031319405306755432466) (lf 68725987057749) (lf 3514795)) (node (lf 119309428007049) (lf 1663171) (lf 2007269) (lf 128652524994576)) (node (lf 53328528777233) (lf 7315497035) (lf 132506990543024) (lf 1597603)) (node (lf 102816082649227) (lf 6241820755) (lf 3490073) (lf 1876163)))) (node (node (node (node (lf 319495) (lf 15369715802) (lf 319495) (lf 319495)) (lf 15906218125) (lf 1630359) (lf 3309875)) (node (lf 3422773267) (lf 1515577) (lf 123709890863261) (lf 3441009)) (node (lf 85232590957988797898440714) (lf 13490512007) (lf 59930564976683) (lf 131951596797976)) (node (lf 1876149) (lf 114363102478534) (lf 7852466233) (lf 11677491246))) (node (node (node (lf 900812294115631238) (lf 16107044965) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189333009) (lf 123709622395033) (lf 3178821)) (node (lf 954862087519248530) (lf 102816283967642) (lf 53332555800657) (lf 3391869)) (node (lf 8043492070650799079562) (lf 15638077641) (lf 68726792478765) (lf 10469818396)) (node (lf 3825606697) (lf 123709085573325) (lf 778303) (lf 14630469686))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 990912328639266970) (lf 3162451)) (node (lf 711652314142883974) (lf 4228341807) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 10671571094) (lf 129206509478091) (lf 1974385) (lf 10604036126)) (node (lf 58827026571307) (lf 1728595) (lf 3416479) (lf 12483084346))) (node (node (lf 5301985287) (lf 1482805) (lf 68725987057693) (lf 3359079)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 352291) (lf 14027432139) (lf 64329148424243) (lf 15033172003)) (node (lf 6862972516324592599178) (lf 7852499029) (lf 3490079) (lf 15705071722))))) (node (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 16443449557) (lf 3227941)) (node (lf 114910844559501) (lf 1515701) (lf 123709890977997) (lf 3359083)) (node (lf 32437673631771) (lf 1745097) (lf 62129454243881) (lf 10200989720)) (node (lf 1466531) (lf 15906513101) (lf 1666395090623021106) (lf 1335398))) (node (node (node (lf 13355786375) (lf 138553095848026) (lf 13355786375) (lf 13355786375)) (lf 3154468903) (lf 5973385241) (lf 3506487)) (node (lf 14161207443) (lf 11511025036863824265240) (lf 9298167940976811344028) (lf 3424627)) (node (lf 120407060603027) (lf 5973286983) (lf 130307900137643) (lf 10940022812)) (node (lf 56628540153895) (lf 13893189830) (lf 2072701) (lf 11677769774))) (node (node (node (lf 614411) (lf 16913309820) (lf 614411) (lf 614411)) (lf 132503030849709) (lf 51133398278219) (lf 3342661)) (node (lf 30238247673863) (lf 16980074677) (lf 106390194929471084095537184) (lf 3359103)) (node (lf 51129237069845) (lf 1663051) (lf 110016824881924623227781164) (lf 10603487262)) (node (lf 12416524455) (lf 114912858284177) (lf 1056881) (lf 15704342582))) (node (node (lf 2080514055) (lf 63225610018867) (lf 53332555817045) (lf 3473755)) (node (lf 48932092846103) (lf 1515697) (lf 827491) (lf 13087408144)) (node (lf 18144022470673) (lf 129207314768011) (lf 13577380161132188794928) (lf 11677319203)) (node (lf 58827831861259) (lf 12470512450370236071954) (lf 3383707) (lf 13825065027)))) (node (node (node (node (lf 1335435) (lf 15369617486) (lf 1335435) (lf 1335435)) (lf 1417387) (lf 1777875) (lf 3522857)) (node (lf 114361021636748) (lf 31339772796967) (lf 121510733455517) (lf 3178861)) (node (lf 50031738724379) (lf 1876181) (lf 7584161833) (lf 113259898847256)) (node (lf 1417379) (lf 1695823) (lf 7852679221) (lf 16107462768))) (node (node (node (lf 891803995751907463) (lf 128657893703776) (lf 891803995751907463) (lf 891803995751907463)) (lf 96768768688294) (lf 5973286937) (lf 3391803)) (node (lf 10182981059645553156114) (lf 1531963) (lf 6510338139) (lf 3408249)) (node (lf 120407194820755) (lf 7047159881) (lf 129758144315562) (lf 10469531676)) (node (lf 56628540137479) (lf 62128917192783) (lf 1711438235534524508) (lf 131953073193006))) (node (node (node (lf 10403029131) (lf 16912449638) (lf 10403029131) (lf 10403029131)) (lf 16174686383) (lf 12765570287955624935450) (lf 3162443)) (node (lf 87421443301523) (lf 1417373) (lf 123709890961617) (lf 3473791)) (node (lf 990878240020267148) (lf 50033081278475) (lf 139104127639757) (lf 102265185058846)) (node (lf 11879653513) (lf 132506252353741) (lf 3187075) (lf 12482797626))) (node (node (lf 5301854225) (lf 63225878470707) (lf 68725718605909) (lf 3375457)) (node (lf 101715094462601) (lf 680003) (lf 1876195) (lf 9664503824)) (node (lf 53328528793617) (lf 1679437) (lf 132507057660081) (lf 12482723875)) (node (lf 96218878664843) (lf 981901281160872082) (lf 3211543) (lf 15033983072)))) (node (node (node (node (lf 873787397950750854) (lf 13825359950) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906250925) (lf 1728711) (lf 3440943)) (node (lf 1812127763) (lf 11437260579666835947542) (lf 139103322218709) (lf 3285391)) (node (lf 50029859659787) (lf 56630151012359) (lf 128108407095464) (lf 15369175064)) (node (lf 1876137) (lf 5302214727) (lf 134705476960436) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 1876070) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 15101272217) (lf 3522875)) (node (lf 99516339658901) (lf 1414164371814563866) (lf 6376087583) (lf 3187075)) (node (lf 120409073868947) (lf 15638012103) (lf 62129722712141) (lf 123155772080156)) (node (lf 92370185240710) (lf 62128917192777) (lf 139104597410012) (lf 548918))) (node (node (node (lf 13624369291) (lf 16107061360) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 121510733373595) (lf 3457359)) (node (lf 10268893319) (lf 16979959965) (lf 15101264080) (lf 85771570872336)) (node (lf 2214846487) (lf 99740291179273090748661770) (lf 8855504637150434525356) (lf 123155906297886)) (node (lf 15637749897) (lf 132506252353681) (lf 3293443) (lf 123157785346106))) (node (node (lf 5301985291) (lf 102816485367955) (lf 53332555767837) (lf 3162467)) (node (lf 828746454143238280) (lf 1728707) (lf 57731273482311) (lf 131951059927056)) (node (lf 53328528744465) (lf 6241787981) (lf 132506722107568) (lf 13825064995)) (node (lf 129205167055019) (lf 7852433491) (lf 3244315) (lf 835651)))) (node (node (node (node (lf 581639) (lf 14630568026) (lf 581639) (lf 581639)) (lf 1433647) (lf 118761350283414) (lf 3359031)) (node (lf 5570453523) (lf 3825655861) (lf 139103322218653) (lf 3457393)) (node (lf 87421711769747) (lf 13893165191) (lf 1630362445917470794) (lf 10201481240)) (node (lf 1026919682631073954) (lf 114363102478534) (lf 1693423836420964440) (lf 13087653934))) (node (node (node (lf 900812294652502150) (lf 16108003440) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688745) (lf 1008925627771322520) (lf 3195205)) (node (lf 1237015) (lf 1532085) (lf 53332555800609) (lf 3416479)) (node (lf 8043618172539944263826) (lf 14027399305) (lf 59930564993069) (lf 128653330300956)) (node (lf 7046832169) (lf 132505178595533) (lf 210015311609918) (lf 15033172022))) (node (node (lf 918828891648401546) (lf 16174686353) (lf 120960977617050) (lf 3277139)) (node (lf 1253401) (lf 4228341791) (lf 106994141352965631956762658) (lf 95667175669776)) (node (lf 1302682) (lf 129207314784459) (lf 62129722695761) (lf 128653464518686)) (node (lf 58827831877675) (lf 63228026200147) (lf 3449251) (lf 128655343566906))) (node (node (lf 5301985311) (lf 3825639475) (lf 68725718556701) (lf 3408231)) (node (lf 972878684850667656) (lf 1646787) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 417827) (lf 14832738507) (lf 63228563054643) (lf 15033720928)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 3522847) (lf 16107044931))))) (node (node (node (node (node (lf 1335431) (lf 119860592590926) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 14564368533) (lf 3309861)) (node (lf 96766755176584) (lf 12416622741) (lf 139103322218715) (lf 3391851)) (node (lf 50029859676187) (lf 1876169) (lf 7047274569) (lf 102264782405656)) (node (lf 1859747) (lf 14027432077) (lf 2007157) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 15033213024) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674150) (lf 6510288969) (lf 3522871)) (node (lf 14161240211) (lf 12416622745) (lf 9298167940976811278492) (lf 3309941)) (node (lf 120407060603019) (lf 7047028807) (lf 129758144512202) (lf 95667980976156)) (node (lf 30239724199943) (lf 1712209) (lf 68727329366109) (lf 15369355310))) (node (node (node (lf 2885902347) (lf 15704342630) (lf 2885902347) (lf 2885902347)) (lf 11879702697) (lf 51133398212635) (lf 3162439)) (node (lf 30238650327059) (lf 16980074653) (lf 106390194929471084095471648) (lf 3383707)) (node (lf 10537361557) (lf 50033081294923) (lf 139104396091627) (lf 10940039198)) (node (lf 11342766217) (lf 132506252353743) (lf 1056865) (lf 16107044918))) (node (node (lf 3154255879) (lf 63225878454323) (lf 53332555817037) (lf 3490139)) (node (lf 84628054252200188107210772) (lf 1507504) (lf 860261) (lf 113259361976336)) (node (lf 53328528793629) (lf 8043708269824413548682) (lf 13577380161131920359472) (lf 11678277678)) (node (lf 90067113590792198824411146) (lf 14698586323) (lf 3211535) (lf 13826023502)))) (node (node (node (node (lf 1597579) (lf 13825261646) (lf 1597579) (lf 1597579)) (lf 15906218155) (lf 1777863) (lf 3244331)) (node (lf 114361021636744) (lf 31339772698647) (lf 139103053766861) (lf 3244397)) (node (lf 32437673615379) (lf 1026937276964864194) (lf 108807456308923179341512744) (lf 119856968712216)) (node (lf 1482915) (lf 44535523139655) (lf 8389566549) (lf 933923))) (node (node (node (lf 84122371432583) (lf 131956428636256) (lf 84122371432583) (lf 84122371432583)) (lf 11812593834) (lf 15101272277) (lf 3440955)) (node (lf 86321931657363) (lf 32439015923739) (lf 6510338127) (lf 3424633)) (node (lf 102815008776331) (lf 7047028745) (lf 129207784521898) (lf 13087506460)) (node (lf 88859811084653856798556166) (lf 53331750412305) (lf 1711438235534458972) (lf 11677876270))) (node (node (node (lf 11476770955) (lf 131957099724906) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 12765570287405265141786) (lf 3195211)) (node (lf 10268893331) (lf 2072749) (lf 123709823844560) (lf 3506559)) (node (lf 1302559) (lf 58829174300683) (lf 139104396091597) (lf 13087522846)) (node (lf 15637815465) (lf 123709085556881) (lf 3195139) (lf 13087752250))) (node (node (lf 5301985297) (lf 63225610002451) (lf 68725718605901) (lf 3440993)) (node (lf 119309428007063) (lf 811075) (lf 1908965) (lf 15369109520)) (node (lf 18143888220177) (lf 5436448843) (lf 132506990739664) (lf 12483584058)) (node (lf 129204361732267) (lf 1744981) (lf 3375385) (lf 1876035)))) (node (node (node (node (lf 1105927) (lf 138552290541646) (lf 1105927) (lf 1105927)) (lf 1417357) (lf 14161600663) (lf 3457327)) (node (lf 3422740499) (lf 11437260579666835849238) (lf 123709890928797) (lf 3375473)) (node (lf 50031738740763) (lf 12027628456416746422278) (lf 1925227) (lf 10201382936)) (node (lf 1482925) (lf 12322848423588720623686) (lf 7852597337) (lf 11677384750))) (node (node (node (lf 110512261177481) (lf 15704342629) (lf 110512261177481) (lf 110512261177481)) (lf 26941189365777) (lf 14564270233) (lf 3350935)) (node (lf 117108525703317) (lf 11584834533905444192282) (lf 6375989279) (lf 3219847)) (node (lf 120409073868939) (lf 13490512009) (lf 62129722712109) (lf 10469810204)) (node (lf 1384489) (lf 62128917192721) (lf 1056863) (lf 1597494))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 11879653521) (lf 120410684874907) (lf 3490127)) (node (lf 10671546515) (lf 1135009372759752860) (lf 1859683) (lf 86871082516496)) (node (lf 2080595991) (lf 99740291233316286277107722) (lf 9298226494919463764140) (lf 10604027934)) (node (lf 1400875) (lf 8265082710607389065360) (lf 3326211) (lf 12483076154))) (node (node (lf 3154370567) (lf 102266662445218) (lf 68725987057741) (lf 3309923)) (node (lf 972861642219094152) (lf 1859779) (lf 1612345848116297798) (lf 9664610320)) (node (lf 10625756950164884619280) (lf 7315529805) (lf 1085497268139327664) (lf 13825761358)) (node (lf 129204361715851) (lf 6241853525) (lf 3408159) (lf 1597542)))) (node (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 26941189349415) (lf 1777753) (lf 3408183)) (node (lf 10134659219) (lf 3825655849) (lf 139103053717661) (lf 3482023)) (node (lf 87421711769739) (lf 927851487757353094) (lf 1630362445917470762) (lf 138548666662936)) (node (lf 1368103) (lf 114363102478534) (lf 1693423836420964408) (lf 113261375242286))) (node (node (node (lf 1138699) (lf 933989) (lf 1138699) (lf 1138699)) (lf 62125695688721) (lf 1794139) (lf 3227973)) (node (lf 17044108140563) (lf 1532077) (lf 53332555735073) (lf 3441021)) (node (lf 8043618172539944263818) (lf 15638143177) (lf 68727060930637) (lf 131951865233436)) (node (lf 7046897705) (lf 114912858316945) (lf 1056893) (lf 827446))) (node (node (lf 918828892453707914) (lf 8855234388183685070992) (lf 120960977551514) (lf 3342675)) (node (lf 31338296188951) (lf 4228309039) (lf 106994141370980030466244642) (lf 9664118800)) (node (lf 1302678) (lf 129207314800843) (lf 62129722695729) (lf 131951999451166)) (node (lf 32438747488267) (lf 63227623530515) (lf 3482023) (lf 131953878499386))) (node (node (lf 9961593097067841011718) (lf 7852171315) (lf 105180088500219139439820828) (lf 3424615)) (node (lf 972878684850651272) (lf 1679555) (lf 1908841) (lf 10200834072)) (node (lf 811043) (lf 15906480331) (lf 1666395641519816786) (lf 1876003)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 3293473) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216e1d684af072d 0x21760bc817f09f1 0xe8242fc339061d 0xcc41d04861874e) (w 0x1ac3784863874a 0x219e363867a90cb 0x1c6a434c5011055 0xe82435c82f0856)) (q (w 0x1ac4357486d877e 0x1abc358869a90df 0x21ce2cf856710e3 0xc3a43ac1170fa9) (w 0x1ac43374437886e 0x14042ce48778d5e 0x207408b87da90f3 0x179436285bc90f7))) (q (q (w 0x21fe36386aa90fb 0x1b12440c6c70cd9 0x221633688838d8e 0x222626488878b7a) (w 0x21e427b88670d55 0x1b1c315488b8a02 0x21241db86f0911b 0x1d7c1db86d6911f)) (q (w 0x190c33586069123 0x1a02449c2fb0312 0x225e27e88958bbe 0x16f4441c8830d55) (w 0x187244dc8791133 0xd7c22c487f90fe 0xbcc17b8526913b 0x228618883a4913f)))) (q (q (q (w 0x54451c31d0749 0x229e1bd885e914b 0xdec1d148a98746 0x22b636386969157) (w 0x16f42b388af8d8a 0xefc1e2830e9163 0x21de43b85a0877f 0x17f2459c33d0059)) (q (w 0x1aa434748b58bc6 0x150e17d85430c7e 0x89a45bc1f50465 0x1b3c2de48b98352) (w 0x16f42f186d08d9f 0xe8a2fec5fd1177 0x2840ae48bd8622 0x1d32460c15f117f))) (q (q (w 0x57a461c74903ea 0x22a41d248c581a2 0x12b425887529153 0x206425a8754918f) (w 0xcd428a48c7918e 0x16fc2c885aa9193 0x19ee456867a9197 0x7bc456c245045d)) (q (w 0x233e2a3856e919b 0x134426983fd114d 0x18fa468c45f08ba 0x11fc17d86690d52) (w 0x234e2a3852688ff 0x135246ac2a70339 0x34c0af48d7878e 0x236e069815a91b3))))) (q (q (q (q (w 0x1d8a46ec5e50d71 0x19cc33848df85a2 0x195634f865491c3 0x1352471c25905cd) (w 0x19cc32b48e587a2 0x239e2ee86208caf 0x52474c2d90e99 0x1982092c125024e)) (q (w 0x178431946618d8e 0x23ae35e862c8c67 0x18cc33348ed8bee 0x1fa43bc80148c67) (w 0x23c633086b891df 0x23ce3ca88050029 0x23d63be87ed0029 0x23de3e7876f0029))) (q (q (w 0xb5a47cc11d023e 0x23f617388fb8422 0x125447fc3c1061d 0x240626884d50932) (w 0x16f247fc48511fd 0xeec26946cb8d96 0x10e4481c30f0932 0x189a482c9010876)) (q (w 0x125418748bb9176 0xaa446a49078932 0x10de218843691ab 0x4f230bc5df0c2d) (w 0xc3a09ec13f0016 0x4c09c413f8776 0x1e0400a4909801e 0x1162485c30f0f03)))) (q (q (q (w 0x206a486c2f305ea 0x2092487c829095a 0xa5a488c833095a 0x244e3de85a110fe) (w 0x17ec14b85e10c49 0x13c427985b4922b 0x17e647385f8922f 0xc3c2ca83850b69)) (q (w 0x1edc3b580149233 0x247634f86cc9237 0x8ba30cc5e30c31 0x123c187491f83da) (w 0x248e35e86ba9243 0x6722f0c5e10bf5 0x1dac3cb82bd048e 0x17ee10887b30f82))) (q (q (w 0x2352492c12f02b9 0x1ecc3e0876b057e 0x249e31d82fa91ab 0x1e5642287950339) (w 0x17660c485d90c11 0x182609580cd02b5 0x4cc097812b11dd 0x4bc09580149253)) (q (w 0x24b6475861e9257 0x24c614c892f8566 0x198a43bc8770995 0xc641d146638d7a) (w 0x215a49ac9071267 0x241a49bc817078e 0xf1c1e887e7101a 0x24ee2e387549273)))))) (q (q (q (q (q (w 0x2ea49ec5c70f79 0x24fe14484090296 0xe6c179837d061d 0x27c49f494189a6) (w 0x250e1b08458927f 0x159a4a2c50109f5 0x1e7400a467b8cf6 0x1ddc00a47678ece)) (q (w 0x12c43ad49478fce 0x13643ae49499056 0x20b24a6c7611297 0x12c4418894f89b2) (w 0x12c44144951929a 0x12c43a349538eb2 0x171c41549558efa 0x25660f9822e92af))) (q (q (w 0x15cc2b8833b0a29 0x1d6c082873a92b7 0x171c417495d8fb6 0xcfc2ba495f8b8a) (w 0x177c34e49618672 0x20cc23888188d3b 0x86429649638e6a 0xe142ac4965841a)) (q (w 0x1b1c342496789e2 0x168a4b5c6ab12d3 0xad24b6c56110e2 0x65c155496f83c2) (w 0xf6c20e49718322 0x8d411849738622 0x25de03587a292eb 0x155a4bcc6b10d49)))) (q (q (q (w 0x15c41158385041e 0x6a441787a30aea 0xa4c27f8869033e 0x176c355861f0b3e) (w 0x160435086a30bca 0x136441485bb0b6e 0x20cc2c4882d1056 0xe941bd836a92f7)) (q (w 0x9343d1497d8746 0x21a44bfc1a9105e 0x1aac30f859f0526 0x1a8435185e50bb6) (w 0x16ec2db858112f6 0x1624416882b09b2 0x1b1c350497b9066 0x260629885708d8f))) (q (q (w 0x15d42b883850aad 0xe8a4c1c19503a6 0x10541d24985863a 0x231c3a88461130f) (w 0xb24c4c4b1095e 0xbd420e402d863a 0x6a440e498b85e2 0x14042b0498d8f76)) (q (w 0x17943af86970a66 0x15fc18786a10786 0x10741d383db07ce 0x16dc18e80d50746) (w 0x1d3c21b87610b12 0x1d3409482ba931f 0x16040eb826104da 0x179434286a10a46))))) (q (q (q (q (w 0x1bf421585a10d56 0xe941a28359131e 0x12bc3a885b7063a 0x12c43b085890e96) (w 0x264e4b486b89323 0x1d7c29985a90a3a 0xc3c18c83a30786 0xfac22e8463091a)) (q (w 0xd141b08359002a 0x16dc4c881251312 0x1d444aa8953118e 0x16244a4874f095e) (w 0x1a82092c4b10ec2 0x23762c085ad11ba 0x21da4c4c5b704da 0x1bf41d3842b02e2))) (q (q (w 0x16dc18e898f0746 0x1d842c484af0ea2 0x12aa43bc47b0962 0xc0448684610246) (w 0x12ae17982f505fe 0xb5a4c7c47b1311 0x4cc0ae4991850a 0x36406b8014932b)) (q (w 0x11840b08361132f 0x266e27885569333 0x16dc299850112d9 0x4c406c801492db) (w 0x26760af815d0142 0x24a24cfc9230d59 0x26860af815d01b2 0x1a842c0826d0fa6)))) (q (q (q (w 0x10ac2d086ab0bca 0x58420c89989347 0x26960f5822e9333 0x67c0d482310f45) (w 0x22861a288a0934f 0xaec4d4c20d03f9 0x202425988189357 0x26be35a85ca935b)) (q (w 0x26c60c480010c02 0x16824d9c1db03c6 0x1af435149b58856 0x26e61508710936f) (w 0x1d8a4ddc3410075 0xd1428e49bd8b12 0x17342e58000937f 0x1736091815c8b97))) (q (q (w 0xa5a4e0c8eb0cf9 0x90c0ff49c38542 0x1a624e2c2310466 0xa41d149c79246) (w 0x272e2c485829393 0x1e8a4e6c20b03fd 0x60c11949cf8466 0x27164e289d18302)) (q (w 0x263a0d9c1810365 0x1c943b784d90b12 0x1e243b587850f22 0x263e47988f5002a) (w 0x340c181850576 0x5844cc80d901ae 0x1c4ce49d38956 0x4cc096898f13ab))))))) (q (q (q (q (q (q (w 0x12ac2e689d30262 0x20c42578814931f 0x1ef425787b893a7 0x205c257883293af) (w 0x276e099845c93b3 0x6a402b82330f3d 0xa5c4a38461033e 0x2f406c80d70832)) (q (w 0x4cc2f281610c3a 0x26242d087d10d56 0x136423d82a10856 0x204440787310e1a) (w 0x16242dd85b7095e 0x277e02b846093bb 0x36406b841911ea 0x1f5409982bb02c2))) (q (q (w 0xa844bd826104da 0x173446c89dd0e22 0x263c4e989d713b2 0x12b4257880692f7) (w 0xa844d1498f935a 0x1eec2db88d90e1e 0x136425688230b12 0x12b440f881d1046)) (q (w 0x16b422182b29347 0x17942ee86b90c5e 0x9b42c086a10d4a 0x9e2221c5bb0b6e) (w 0x58415d80d70506 0x258c291812103ae 0x110c3ea877d0882 0x20ac41684d90b12)))) (q (q (q (w 0x268c3de88311032 0xdaa220c97b1222 0xc741d283a3077a 0x20bc0ae892b025e) (w 0x1a2422085a90a66 0x1a942f285dd0d72 0x1fb42db85810d42 0x162422187d50efa)) (q (w 0x2064415882d09b2 0x263c4d187bd1062 0x25f2220c97b1222 0x24ae495812f063a) (w 0x35c1d2805711e9 0x58415d841b01b2 0x1f5422082611256 0x206426c85890886))) (q (q (w 0x20b43de882b1062 0x263c4d187ed0efa 0x148a220c97b1222 0xaec0eb85ad1326) (w 0x1ae42d644438b6e 0x110c13088dc9257 0x11742308463068a 0x14cc41744438b6e)) (q (w 0xc3c34483c30a3a 0x1a941a283590bba 0xf9c2bf83a50746 0x16243f683db082a) (w 0x26e42d048dd9062 0x25ee3f6841f086e 0x25de013823312ed 0x244c035819f139d))))) (q (q (q (q (w 0x10dc38880c30542 0x16dc4bb841d083e 0xc743de87ed0b76 0xf2c37584b71012) (w 0x14740eb8533105e 0xe8c41885890a46 0x202418e83a5068a 0x25fc4d34913896e)) (q (w 0xa842cf829710d2 0x107405e80d50e22 0x176c355861f12f6 0x244c34286870bca) (w 0x23d418e83a506b2 0x16dc2218135026e 0x20c42c487bd0b76 0x1a1625b880911ba))) (q (q (w 0x9b42dd81010565 0x244e3de88310faa 0x11744bbc4630b59 0x1ae431789130b6e) (w 0x1a8435285e50bba 0x1a143ea826d0b02 0x162425b880911ba 0x20b43de88310eaa)) (q (w 0x25444a988c71066 0x132a342c4411292 0x177423d81710cde 0x168409286af0e42) (w 0xe9c21b86fd0542 0x103c1d283a306b2 0x254c46385b7083e 0x1d3c3a584af0ea2)))) (q (q (q (w 0x49625887610b12 0x1c84265c47b0b59 0x9b43a684430252 0x1d22350c4b10b6e) (w 0x1abe0cf81a90466 0x13f405e83110839 0x1abc30f867d0532 0x1a842c086a30bb6)) (q (w 0x1d842c4874b0b76 0x25dc22c467d8962 0x19f40eb8523068a 0x231c2db86890d7e) (w 0x12c43b085891292 0xa8437e467d824a 0x10741ac80d510ee 0x54390831d074a))) (q (q (w 0x110c09a8129026e 0x1a942c0826d0e9a 0x254c463867d0bba 0x12bc3a8894912aa) (w 0x1d842c4874f0e96 0x1d7a092c1250962 0x1a241e1851d0a66 0xd141ac85dd061e)) (q (w 0x15fc1d283a30d4a 0x4941ed841507ce 0x1d743a787610b12 0x12bc25887510ec6) (w 0x254c4a489510d0a 0xc3a092c441118e 0xe6c2ac84418786 0x117c20a83e70712)))))) (q (q (q (q (q (w 0x9b415b444388c2 0x178c31a467d8b76 0x18d6361867d0bc7 0x118c09a85a90e9a) (w 0x105418e8459002a 0x110c0808053074a 0x1624298820f03ae 0x1d2c3b085270a5e)) (q (w 0x1d8c3a7835f09c2 0x231c4a989550ea2 0x12c425781250b6e 0x1a262c485ac8d0b) (w 0x228c4ec873108f6 0x12ac0968123002a 0x1a8634284af0b6e 0x1624351c5310b55))) (q (q (w 0x24443f484e10a4e 0x4942db86a1121e 0x16dc26546a1895a 0x1a9606c815e8997) (w 0x132c399811d11de 0x1a1425689110b12 0x1abe31585e50d72 0x1cc443bc5890995)) (q (w 0x1abc1af812313b2 0x12bc09280530d42 0x179435c81830d0a 0x266439846a18c56) (w 0x21dc4cc88168d5f 0x12bc25585cd0d5e 0xa8438746af8d0a 0x2f414a86af01a6)))) (q (q (q (w 0x12b42dd86a102c2 0x1ae413681830d0a 0x176c30f862b0bca 0xa844da45db8c5a) (w 0x10644ef80148c57 0x4040ae86848c5b 0x176e0eb85db0cfa 0x1a14350c0d702c1)) (q (w 0x21de0b086848d5f 0x1abc43b80d90c59 0x18b634284ab0306 0x1f4400a835f1145) (w 0x18b40998053025a 0x1a1425781250956 0x2682316c1830bb6 0x2f40b046af895a))) (q (q (w 0x18b435787d290ef 0x176e34284ad0bb6 0x110c029812d1149 0x13841af8527041e) (w 0x60c3e087b90c5b 0x4942ed87bb0956 0x176e34284af095a 0x12ac40a88410c59)) (q (w 0x60c34284af024a 0x12b42ed88230bb6 0xd7c270852e8bb7 0x18b640a88410f22) (w 0x18b2357c1a909f9 0x12b409288230956 0x18b62ed8685095e 0x22960c384ed09c1))))) (q (q (q (q (w 0x1ddc46ec99702c1 0xd94257835f1223 0x4942ed88a50a5e 0x1ae2489c6850956) (w 0x132c159888d911a 0x48c3e8873104da 0x162448981010266 0x14bc1af89d713b2)) (q (w 0x4942dd84ab114a 0x18b42ed8685095e 0x132e4cb815e8957 0x18b625687e90ef2) (w 0x18b2489c47b0b51 0x1de4270852f06c6 0x12ac487898f0fd2 0x49425686850bb6))) (q (q (w 0x265c1b183a48957 0x176e3be87ed0836 0x18b602980550a5d 0x57a342c5310a51) (w 0x4944bdc8c70bb6 0xe924bec98f0956 0x36447a497f86be 0x25f409681311327)) (q (w 0x162441849998956 0x26664cc815e9343 0x118c3ea86350b51 0x105447a8459026a) (w 0x268408085b7063a 0x18b441887bd1066 0x149c298852f03ae 0x1d5425b880906be)))) (q (q (q (w 0x12ac3f688a512fa 0xd7c1d281251332 0x26643aa84b71012 0x18d64be84ab024a) (w 0x14bc293820f0885 0x582221c8a506be 0x268623089998832 0x1d5422184b71011)) (q (w 0x12ac41487ed024a 0x11824d1c63512fa 0x268c0b0897d0832 0xd944cb49a78c6a) (w 0x18d44d18161134e 0x12ac3f6877d12fa 0x8fc2b34125824a 0x12bc48844ab876e))) (q (q (w 0x18d61af836505e6 0x2372488c5470a51 0xbcc1b286350efa 0x263c2ed81608c6b) (w 0x1de446e45db8c6a 0x263c1b185db095a 0x1d422edc2f30c6a 0x1d5231ac4af0962)) (q (w 0x18d631a8809096e 0x16d246ec8c706be 0x1df44ce497d8b0e 0x269e0fa822e9347) (w 0x132a4d6c26d0fa9 0xbcc2ed80550efa 0x73407e477d91ba 0x1ddc1af8778936b)))))))) (q (q (q (q (q (q (q (w 0x1df425684af0996 0x237417985db00aa 0x1dde2dd892e8bb7 0xa4a3bcc3b70acd) (w 0x151c2da477d925a 0x1bf4258871091bb 0x1ef4258874a925f 0x14bc0c1899c9373)) (q (w 0x9b42c249cf914a 0x275e029815c93a7 0x13860c382f709c1 0x5740c180530995) (w 0x25ee4bd898e8997 0x25ec25687e90995 0x231c48784e10a5e 0x122c49044cb8bb6))) (q (q (w 0x1f9a4bdc4591243 0xc3a4ecc7ed095e 0x105418c84590916 0x153431a83a505e2) (w 0x4944a984e10a4e 0x273a4eec4cb0bb6 0x57c20d83a513b2 0x132e26585db13ba)) (q (w 0x5447a84b10e9d 0xb0c09245db92aa 0x10dc067841c939f 0x14c44be49dd8026) (w 0xf0c2aa497d8afe 0x277e2ca830f0b6a 0x27863d184b10e91 0x1d544f1c06b0dd5)))) (q (q (q (w 0x279e09a845c93cb 0xc7418785db0916 0xe841d183590632 0x18d44a988c7024a) (w 0x107406a85da93d3 0xd641cc843713ba 0x27ae31a8953118e 0x105418c89211285)) (q (w 0x250e0078361074a 0x116417883191241 0x12c43ae49ed874a 0x24b415849ef905a) (w 0x1d3413681e11386 0x278a496c5bb0ec2 0x107405e892d0962 0x27ac45383c5125e))) (q (q (w 0x122c18783190746 0x6a426589ef1286 0x273c4a489e11372 0x254c4f6835905e6) (w 0xf1631a88c7024a 0x18c434fc69f0d15 0x78433e8523125b 0x278e41887d5125f)) (q (w 0x12c43b0892f0e99 0xf1422e810113c6 0x231c09289ed068a 0x25244a8863512a6) (w 0x278426589ef1372 0x64c4ef43c5939e 0xc3c45981b30322 0xe8c2ed835908a2))))) (q (q (q (q (w 0x10541f583e7074a 0x132c1e282f50832 0x231c4a986351286 0xa2c2da43c5824a) (w 0xf0c4ef85551167 0x8542da4949861e 0x65c1068595045e 0x11444a4c3a31292)) (q (w 0xd64179841507ce 0xc3c18c894892a3 0x834108822e9293 0x271415c82329373) (w 0x107405085db004e 0x250c26585b5080a 0xf1409289530c6a 0x7fa2edc8c708ba))) (q (q (w 0x15542b6822f0572 0x250c4aa83990bb6 0xd644a4895108ba 0x254c31a82f3118e) (w 0x4941e289b90996 0x25260e1822e8bb7 0xc744e281ff036a 0x26e42ed83a313d2)) (q (w 0x2544179894312aa 0x231c4a98635078a 0x6d22edc1250996 0x8bc11981c3004e) (w 0x8344e781fe93bf 0xe8c453841d13be 0x176c245830f0632 0x132c179835912a2)))) (q (q (q (w 0x254c31a894312aa 0xf161e28125118e 0xf141d2841513d9 0x49446389530c6a) (w 0x27140298232878b 0xf1420d815e8bb7 0x16d414585948c6b 0x115418488c786fe)) (q (w 0x4944c78369101a 0x231a4a1c0550996 0x243c1b5830906fa 0xf12463c4cb024a) (w 0x9b4159490f9346 0x177c3cc863112a3 0x7fc2b6868b045e 0x14c410c85550a3a))) (q (q (w 0x107445384050b6a 0x132c2dd800701b2 0x245c1e281330202 0x250c1d18359024a) (w 0x115422b890f095e 0x18d41a28055118e 0x544e8876692a7 0x154463812d12a6)) (q (w 0x1dbc4ce4953878a 0x4cc0808953125e 0xd1402a88c7078a 0x6a411787aa8edf) (w 0x155414981ff0ada 0x16d415087770432 0x10dc45384050e32 0x1f744cb826d083a)))))) (q (q (q (q (q (w 0x16ec3b787890eef 0xf1409981010996 0xe8c1ac8125122e 0x115c48784af1286) (w 0x18d402a88c708aa 0x1f6c49789528edf 0xd14265876f108e 0x15446381330202)) (q (w 0x784290476f878a 0x177c3d4868b125f 0x7fc2b68631045e 0x14c410c85550566) (w 0x107445384050b6a 0x1e143ed899704da 0x40426585bb09b2 0x49448b83c50266))) (q (q (w 0x12bc4a183a306b2 0x231c22a8457121e 0x1dbc31a834500aa 0x1e243bb88468edf) (w 0x40426585bb0ede 0x49448b83c50266 0x12bc4a183a306b2 0x231c22a8457121e)) (q (w 0xad23b7c63500aa 0x1dde0f08521125a 0x7fc2b6822f0f5e 0x16d429882190aaa) (w 0x265c20e88a7080a 0x16ec42887910fc2 0xf1409981010996 0xe8c1ac8125122e)))) (q (q (q (w 0x115c48784af1286 0xd1402a88c708aa 0x18c44b7492d8c6a 0x1a2c11785df0f2e) (w 0x155428e81ff0ada 0x10142da85310432 0x265c26c841d114e 0x1f143b587c30f66)) (q (w 0xd641d1892d0ede 0x245c48784af1286 0x231c099845508ae 0x4942dd810100aa) (w 0xd1431a83c50996 0x1a1a092c3c502ba 0x1a1e30f84cb8d7a 0x275447a84af128d))) (q (q (w 0x263c4d08131025a 0x18d41e28125074a 0xbcc1d289d8824b 0x57a092c635024a) (w 0x95c04343c5804e 0x1a2e2f182b08c6b 0x11823b5c5310add 0x196a3b7c2f305ea)) (q (w 0x231e31d865b8d6a 0x18ec326c6b50c99 0x205a487c2fb06a6 0x120c47f492d8b12) (w 0x250e26884d511ff 0x11824a9c3c7099d 0x60c4d5495586be 0x67c14b498f8576))))) (q (q (q (q (w 0x267629985ae932f 0x19fa4d0c5330ac9 0x1214187467f8d62 0x26ae201830e9347) (w 0x8ba4e7c3190735 0x14642b149d580a6 0x145228cc22709f2 0x27662b78573039e)) (q (w 0x27862178433061d 0xc3a4f1c3c70ae5 0x278420e49e98666 0x27be24189a293d7) (w 0x14624bec97d0a39 0x177c34b86150d02 0x188431185e50bba 0xa8428082970c3a))) (q (q (w 0x8fc0d485bb0b6e 0x17760fb82328a33 0xe8a2efc69f0a41 0x185626a85e58666) (w 0xe9209fc3c1027d 0x8644b3461d85e2 0x188e1e3839a8c43 0x1c0638587010029)) (q (w 0x18724b3c23505cd 0x12cc40d461d85e6 0xa1417349f1901a 0x95c01e808893e7) (w 0x26bc31d49f5811a 0x26c231dc2fb0002 0x13e24d7c26304d6 0x19ee28081a90cf6)))) (q (q (q (w 0x27de16182c10951 0x5233dc5b70cf5 0x12cc4a3418b8316 0xf4418749f991de) (w 0x27f6098815c93f7 0x27fe3dd84b30f71 0x280638684b30e1d 0x280e26a838309a1)) (q (w 0x572502c0a102bd 0x8441734a07825a 0x134c19c84d09413 0x101620285b49417) (w 0xde0ca8037061d 0x12962528309094d 0xe6a253c3b70991 0x1ac36f4a0d86be))) (q (q (w 0x8ba508c797141f 0xdf422e4a138496 0xf3c2694a1588c2 0x16f444185a0942f) (w 0x131250cc5891107 0x198c3644a1b910e 0x11262de8449143b 0xd1e1a3834d0c75)) (q (w 0x117422c805506d1 0x155e1c48556869b 0x287e29182af0b09 0x105e20b84110815) (w 0x1472510c2590ae1 0xcdc01e4a238a66 0x562512c1d1004a 0xc3a513c11705ba))))))) (q (q (q (q (q (q (w 0x15d2514c43b0872 0xf344fd4a2b89fe 0xd2c083844c93f7 0xc3c1c2852a945b) (w 0x562453c339114e 0x1bea517c2dd020a 0x224a518c6d302ca 0x11a42264a3384ca)) (q (w 0x25264a48232946b 0xea51bc3450741 0x18dc3294a3983a2 0x28ee00083550bae) (w 0xd6c51ec54d0a4d 0x140c1da8560947f 0x290e090815c9483 0x56245dc8bb0529))) (q (q (w 0xeb42b04a458bfa 0x29261d584c8948f 0x289a525c25705cd 0x1b242de45fd8bfa) (w 0x293623d8a1a8d93 0x11ac3d882c70e4d 0x1af436442c788d2 0x286a35dc5a90d76)) (q (w 0x191417d46bd88d2 0x293e17087968c8b 0x13dc2de891d0d01 0xe82340c7ad0a02) (w 0x2204261491d878e 0x18b40ae46c58d8a 0x29462f186d09103 0x1582529c5bd056e)))) (q (q (q (w 0x1404438c87910e2 0x1d2252ac7a90f5a 0xa6c1734a5782ba 0x296e161879894b3) (w 0x1d22313c6390c4d 0x241c2684a5d820e 0xc441d3839a94bf 0x298e02f808c94c3)) (q (w 0x15d4532c1d305cd 0xc40454a6784b2 0x19cc36085ae94d3 0x107c26846718ce2) (w 0x29ae31382988d83 0x29b61c48385099d 0x13da457c8af0b79 0x18fc17d4a6f8a02))) (q (q (w 0x15844e385a88c7f 0x29ce1b183a094e3 0x4fc53ac35b0741 0x29e608b82b694ef) (w 0x116253bca77061d 0x57a53dc35d090a 0xc441cf4a7d817a 0x29fe08b844c873f)) (q (w 0x16f2321c64305f5 0x8242a14a81896a 0x1b3636685bc9507 0xbea362c6c50b79) (w 0x97436e48c7918e 0x199e3398666950b 0x1eb2528ca510b79 0x1a043d44a879136))))) (q (q (q (q (w 0x2a1e54387a88d03 0x1e62527ca4f0e91 0x15c1b34a8985b2 0x582545c5290a4e) (w 0x29441594a8d8202 0x2a3e2da87b094a3 0x11a45408885098d 0x2a0644384c6910b)) (q (w 0x28762de8a1d0895 0x2a46269840309a9 0x2996510825914c9 0x16d2549c0a302b5) (w 0x13fc2ce4a95920e 0x229617b88a4952f 0x9e2279c4f30b29 0xbd41f64279830a))) (q (q (w 0x7ee0c181fa87db 0x7f20ffc18303fd 0xbcc1b341fd8306 0x6d60c081b486cf) (w 0xc7a2cac4ef1191 0x61413b431f85e2 0x8060c1820084ef 0x15521b5c2f306d5)) (q (w 0xbcc1b4455589e2 0x144e277851286d3 0x14522acc4f10ab1 0x60c4e6451589de) (w 0x7a60bd81e89193 0x143a43cc5c510f1 0x13ac2c9450f89ce 0xd5e17583568b27)))) (q (q (q (w 0xd4a1aac2eb06a9 0x5f4139435385d6 0x1516274854484e7 0xf921f1c2ed07c5) (w 0x5ec0f343e585da 0x6be0bc81ae83cf 0x137218bc2e9062d 0x5fc26d44dd82fe)) (q (w 0x137e0bf84de89b7 0x289a315c5c70c55 0x12b451a49cd896a 0x222e2e2888a944f) (w 0x129a4e8c9d113bd 0x1dbc22144a78b92 0x277e24b84d08887 0x24c251ac2eb1475))) (q (q (w 0x5ec4d9493185b2 0xd1e17583469367 0x26a235ec4ad0d79 0x12c444249a98306) (w 0x221648b89188963 0x22eac5d50001 0x173c00045d78bae 0x17462e880008b9f)) (q (w 0x622000c5d30001 0x180c0c445d38c02 0x180e30281888c03 0x7020c4c6070311) (w 0x18f417d41c18c1a 0xbee32082fa8c0b 0x17c22dec6d10b79 0x19cc2f945f18d62)))))) (q (q (q (q (q (w 0x70631c81c08be7 0x191a303c6b50ce9 0x1adc327460d8d6a 0x173e35b85ce8c73) (w 0x1812300c6b70c01 0x1aa42e846058d6e 0x180e35486028ba3 0x184231ec6a90c7d)) (q (w 0x1a5400046118d2a 0xbee34a82fa8003 0x17522ffc66b0bfd 0x19ac32145d58cd6) (w 0x175e31b85d68c7f 0x520c0c1810029 0x61c00a418f831e 0x60e0c18014830f))) (q (q (w 0x520c2c1850029 0x1d1c00a418d831a 0x19063c280148c6f 0x52321c7910029) (w 0x1c9400a46478f1a 0x19ae3c480148c9f 0x67200ac6db0029 0x340ce4007800e)) (q (w 0x46008819c801b 0x13720cec7730339 0xbbc26d44dd85de 0x137e17784de89b7) (w 0x136a26ec4e509b9 0x139426f44db89ca 0x19ce3f9878089bf 0x61a2cac1c90b29)))) (q (q (q (w 0x1fcc0ce418785ee 0x18de3a78636833b 0x190a320c7f70c81 0x1ffc32346439006) (w 0x193e397864e8c8f 0x52335c7fb0cd5 0xb6c4b740158dca 0x1a562e186bc8ceb)) (q (w 0x15d2258c5c30961 0x266c10a81910a2a 0xaca358c9d90d53 0x1c0c246b5821a) (w 0x198c36446b7801a 0x1b461a584488d7b 0x1d2436e806d0f3d 0x141c28488928db7))) (q (q (w 0x2c053898e8e4b 0x1dce45785648e8f 0x1eb230dc5d50c35 0x4040ae47818b8a) (w 0x27623c4c44d0f0b 0x1e143a4478d8a9e 0x1b3c3338a2d089a 0x8544cd47918696)) (q (w 0x1b3248cc56f0aea 0x1eac3d68a230d3e 0x155610c855492df 0x158251dc11f02b9) (w 0x11c451648af915e 0x2a6e1be83a09533 0x53404f82890171 0x126c50b40b982b6))))) (q (q (q (q (w 0x440038766953b 0x40443b4a9f801a 0x2a8e15088829543 0x1dca552c6bd0899) (w 0xf6c22e47738a66 0xdec22c4aa78202 0x24ae330892a9553 0x1e2629383450f11)) (q (w 0x1e843c48a5d0899 0x60a3c4c527068a 0x27ac3a480d901ae 0xd8c1cc8789096a) (w 0x24ac2938a8b0a52 0x125c39383ff0c42 0x29c429987ab114a 0x118c24187a1074e))) (q (q (w 0xc3c24a87b10f5a 0x1eb4280879d0f4e 0x12543d887af0b12 0x1ea43ce87a7061e) (w 0x11341f083468f13 0x1a43c284b30896 0x141c3cb82e10e92 0x198443e886f0b3e)) (q (w 0xb9c35c86bf0536 0x2a2c298856d0b52 0x16243b287a50f3a 0xf5436e88a50f5e) (w 0xf1c3cf84b30f52 0xc441cb40698f42 0x199406c865513d6 0x4ac097844d0ece)))) (q (q (q (w 0x1d243cc815d0202 0xd2c3cb82e105b2 0xfbc03487ab0f22 0x125c39383ff08c6) (w 0x12cc1d384950f62 0x1e843c483c70f3e 0x1e743d3830f0906 0x1e9c548830e80d3)) (q (w 0x112a034c0690f3a 0xd1e2d686b50af6 0x1d22332c57b0b59 0x83c2ac46bf82b2) (w 0x24ae293852f0f13 0x1582034c06909a1 0x14cc52a4a5d8a62 0x10bc0344a558b12))) (q (q (w 0x1a63ce87a7061e 0x288a52aca550f59 0x162426c887912d6 0x1e64136879692d7) (w 0x149c3d54aab8252 0x2abe22b83a0955b 0x1624551caa30f2d 0x277406a87669563)) (q (w 0x2ad621784d09567 0x14fe2a0853f1125 0x166417382350acd 0x84412f4ab78536) (w 0x2adc2d14ab985ce 0x1aac2ce86970d56 0x2aee2998560956f 0x24aa55ec34508b1))))))))) (q (q (q (q (q (q (q (q (w 0xae40fd492b86be 0x11c40868346957f 0x161c2c48a8e868f 0x22164598884951f) (w 0x1a2279c28b09e5 0xb643cb48b39406 0xd2c4b54ac18f32 0x276429387ad0f56)) (q (w 0xdf41c184e10f52 0x1a43d787a70712 0x138452a8aac9587 0xe9c1bd8385079a) (w 0x1ebc3d38ac309a6 0x221252ac41f00d2 0x1ec424c84d3070a 0x1a4184879d14aa))) (q (q (w 0x221645987a10f3e 0x107c21a8aa30e05 0x13cc2da48b38b12 0x2956168872689e7) (w 0x1512551c37d0a4d 0x2ab6291851d040e 0xf9254fc7a7153d 0x11ac52a4ac3918e)) (q (w 0x1b161d686c4958b 0x220c2ce81bf0a1d 0x21bc26c85790a1f 0x1a0c3478aad0d96) (w 0x1b441ee86050c7a 0x2b1e36484cb0696 0x1eac1a584d90a39 0x1e8a564c5310a8e)))) (q (q (q (w 0x9742b94acb958a 0x1b743d58acd8a8e 0xeac1d483af158e 0x1b3c47084c3074e) (w 0x1eb43d8879b0f4a 0x1e8c3d78acb0d8a 0x2b1e3d887a10f3e 0x127e24f84a1061d)) (q (w 0x15ca250c16714a9 0x131c1d383af150a 0xb9c1548a9e950b 0x8d41678acb8596) (w 0xeb42808acf8ace 0x128446c874895a3 0x2b443d68ac9150a 0x132c47086970f52))) (q (q (w 0x1e7c36486cf10fa 0x1e84562842b0e06 0x1e8c56387b10f5e 0x1a4e2ec86928943) (w 0x10124e9c9d30f31 0x95454f44058806 0x1014279425584b6 0x287e50f844e84b7)) (q (w 0x14342b381bb0b3d 0x1b2449185ac950b 0x16a2563c589158b 0x11a45634ac98a66) (w 0x12e41c684a095a7 0x2952250cad3087e 0xc142794ad382e2 0x2b4656887a895ab))))) (q (q (q (q (w 0x2a7a250c4a10f5d 0x15ba56bc2a9054e 0x15c256cc3350662 0xd3219dc5730676) (w 0x9541eb4adb8a9e 0xc14184856f0ae2 0xa2c2ce84ff09e6 0x2b2a12ac5b50b0e)) (q (w 0x1c0c0b986dd04ba 0x17343a443d795a6 0x1b2c437850e9597 0x1172287c6050d06) (w 0xb2454f46838246 0x6242a085aa95a7 0x19dc26d858104fa 0x2a142ce850b0c7e))) (q (q (w 0x21bc4bc85891432 0x1a7436489230d96 0x16242d54add8d9a 0xb2c12b8a9e95bf) (w 0x1b74570c2cf05ce 0x1202572c17315c7 0x2952240c63d0cd2 0x2741f1466995ca)) (q (w 0x149a573c5810afe 0x1d9a574c54906ba 0x116422f83eb024e 0x2bb6164800c95d7) (w 0x1b74577c25d05cd 0xd5a578c29b075e 0x13641abc397008a 0x196c5788ae709ea)))) (q (q (q (w 0x141c31e89270ca2 0x1e9450c85890b3a 0x1b2c43789790f36 0x11cc23b86cf0cae) (w 0xeb428787ad15e3 0x11dc3cd87a50756 0x1ea2287c58908e6 0x2bc625087af15e2)) (q (w 0x21e456e853315bd 0x16242878af10f5a 0x1e9423b84730f5e 0x21bc25087650f36) (w 0x143e36489230d96 0x12041eb83910991 0x15fc28e858b0692 0xc3c19087a909b2))) (q (q (w 0x1eac1a683db07ce 0x14c42a385510a9e 0x1e943d3879d04aa 0x118c25c838d0f36) (w 0x132c365886f12f2 0x1ec436788e10d92 0x120625087a10a1e 0x1ec4441829b0cd1)) (q (w 0x19a636788e10992 0x5c45728ad70e05 0x2a3c10c8a5515af 0x13243d884630cd2) (w 0x1eb436788e1075a 0x12063d7850f0902 0xb9c12c825315a5 0xd5c27a859f0536)))))) (q (q (q (q (q (w 0x194425d87a909b2 0x10843cd87a50c7a 0x1c9c2c48477084e 0xa743cb435788f6) (w 0x15842cf85410312 0x1eb454287a90a02 0x195c34e8ae706ae 0x1b3c366897910de)) (q (w 0x18fc493865b0d96 0x1e6c3d284770b12 0x12ec21084270eca 0x2f406986be86af) (w 0x159c1bc8a8289eb 0x1172287c5010ac2 0x10041068365157e 0x237427985270a52))) (q (q (w 0x145c28787ad0a8e 0x1ec4231879b0f4a 0x77452d4401914a 0x14c40d2851f0312) (w 0x16342cb8a8f09f2 0x18fc493865b15ce 0x13643b2879b0f4a 0xde41b8851c8ca3)) (q (w 0x19fc32887968cd3 0x1b2426586cb12f2 0x1eac26c86690f56 0x132c34e87a90802) (w 0xd5c3d886c90d9a 0x109c25087a108c6 0x1ebc24084bb0842 0x2b142c487ae86af)))) (q (q (q (w 0x1e7456d82548803 0x1c9c555845e8903 0x14741eb8585068a 0x1204298855107b6) (w 0x9563d584b904aa 0x124c39382cf07ad 0x2b343d584d904aa 0x1b2c43789790f52)) (q (w 0x1ec43d786c90996 0xe9c1d786dd0802 0x1b3c50d88e10986 0xd5c1c686c50f5a) (w 0x2b9a12ac4a10f42 0xd5c20043d7918e 0xae410681fa8803 0x2acc20e448188ba))) (q (q (w 0x1e74240892115b2 0x114427944818f4e 0xd741b2848107ce 0x151c45285270a52) (w 0xd2429e851c8903 0x10c0f346518ba6 0xd2428e85230a7a 0x9b432e861105f6)) (q (w 0x1e6c3d2858115ce 0x184632889268693 0x1d9c137803f0b95 0x2f406780d51176) (w 0x13ca328c7650f36 0x147415d853108a6 0x1e6401f834f1352 0x984137826d0b96))))) (q (q (q (q (w 0x10741ed83e70b0a 0xc540d286110ca2 0x163427b84f90622 0x1e5c1a485970b36) (w 0x25e426587a909b2 0x1eac36586c90cfe 0x1e6c3d287af0902 0x1084213841f0eca)) (q (w 0x1e8412a842b0e06 0xd2620087b10942 0x1c0c5638ad10f61 0x1b3434e82550856) (w 0x1ebc1a487ad06ae 0xd262c48ac884ab 0x9e21abc36508bd 0x128615d84018506))) (q (q (w 0x166e19c833f119d 0x184606a80cf0ecd 0x134a328ca2909a1 0x2ac438146bf93f6) (w 0x1ec426a841f0876 0x1d1e0548746918f 0x14bc29381f10ab1 0x3f449f80fe919f)) (q (w 0x26a655a86be927f 0x2216442843311c9 0x9543d188b309a1 0x248c4bb87b10f5e) (w 0x1ec43d785890d92 0xe1418484f29167 0x295650584d300d2 0x1a743d58a5d1515)))) (q (q (q (w 0xe9c28086cd0f22 0x13543d687a9114a 0x1c9c3d08433110a 0x241c24c849d090e) (w 0x1e9c3ce8a5508c6 0x9543d188b3071a 0x3fc04f80ba84ab 0x1234187479181fa)) (q (w 0xe243c4448d8922 0x7a2248c5270a5e 0x232301c6030c1e 0x19c4263408d842e) (w 0x48c52b467188f6 0xd144be47898e4e 0x221622e845f07b6 0x149a459c2cf15ad))) (q (q (w 0xe0c42f497d8a92 0x15242b7485f8806 0x28f61ae8a3c94ab 0x295e36589790afd) (w 0x1a252ec4ff09f5 0x175a541c3050612 0x1e6450f81e507c2 0x119c23282c70c8a)) (q (w 0x148c3b2879b0f4a 0x11ac16a8726943f 0x29564fd8a5485ab 0x1162545c0c302b1) (w 0xc3a547c38906fe 0x118c2d74aab8706 0x2ace1d68aba9563 0x130c2d483a70ed5))))))) (q (q (q (q (q (q (w 0x1dae234866d0d72 0xe8255dc345073d 0x1e243a44ac586be 0x243a3c4c16b02e2) (w 0xff444e490f8096 0x2b4610781fa9593 0xd52569c3450749 0x13ca56bc9270c9a)) (q (w 0x1daa56cc30f0a9a 0x1b2c43e886f152e 0x100c564476b8b12 0x25f61ad897c952f) (w 0x2b2653989850ecd 0xd7c44e8aaf08bd 0x14c451b851c95b7 0x158c102851e946f))) (q (q (w 0x18fc0dc81890a6e 0x162c2c685a309f2 0x2a1c28083b50766 0x1d943cd87a50f5a) (w 0x21f4355869709b2 0x1b2426586cb0cfe 0x18143244add8f52 0x2b961658a9e95bf)) (q (w 0x168c1db829b15c5 0x19b435587b10986 0x1404543887d0b12 0x2b92571c7a90f5a) (w 0x1dac3d88ae5859e 0xe9c5338ac50f42 0x1e7c43e866d0986 0x1e8c3d78ae304aa)))) (q (q (q (w 0x2b841548ae48ed7 0x131c1db86dd15c3 0x2bc42608ace95e3 0x1a5c35c86890f62) (w 0x10ac381887d0cda 0x13063d487ad0a02 0x2762567cac70f61 0x1122578c3190732)) (q (w 0x1844578841d07b6 0x149c3d0834506c6 0x107c56785470902 0x1dac260842b0e06) (w 0x1e9c27087a30f5e 0x1ec2224c2550f3e 0xe9c5338ae50d12 0x1ae43368ae30986))) (q (q (w 0x69427c448190fa 0x14e451944c18a12 0x16242d485810a76 0x1386146859e8987) (w 0x1ec42c0826d14b5 0x108433f84c10986 0x1b2c4bc8481084e 0x1ea426c887d0d72)) (q (w 0x1e943cd87650f2e 0x14f4569851c8987 0xc5c32486050c02 0x13dc27c8311003e) (w 0x1304261858d0b2e 0x132c24084270842 0x136436586c90cfe 0x1e5c3d484490f56))))) (q (q (q (q (w 0x1e7c3b2879b0f4a 0x11263d787a304aa 0x13da240c35f10c1 0xdf44d544c38622) (w 0x14f61ad886c8a13 0x184627c801f062d 0x11023b2c37f0add 0xf0c4e74441877a)) (q (w 0x166c202830e8ed7 0x1540ae44058a8e 0x1aa2430c3a50b37 0x1d9448c46a986fe) (w 0x1aa635489d88ecb 0x21b61d183351231 0x1a7428f8a41121d 0x1b24366896f0996))) (q (q (w 0x9543cd87a509b2 0x243e3d587ad0a66 0xd6427b84ff1231 0xd661d183a10622) (w 0x2baa4b7c32b09ed 0x118c451c35f1146 0x11a43d0847b0e4e 0x9543cf87a30892)) (q (w 0x273c48787a8939f 0x1124234847708e6 0x273e3d887af0f46 0xef41e183e7061d) (w 0x1e9c3ce8adb113a 0x112423487a108c6 0x28ce12a879f0f46 0x19fc26483a706b1)))) (q (q (q (w 0x136443e86cb0cda 0x112423487a10f52 0x1e7c3d587b10f46 0x109c1eb4a4184aa) (w 0x136436489b70b12 0x1e6c3d28a410f52 0x1124234847708e6 0x28cc3d587b10f46)) (q (w 0xf5e3d887af139e 0x102a4e7c1e50a45 0x2cc5438587081e 0xd6c18c830f07d2) (w 0x1e7456483a10746 0x11ac39384630f4e 0xe9c12a879f0892 0x1e8c43e866d0992))) (q (q (w 0xfa656e87a28167 0x13241f480b30f55 0x2ce3d1887d0cda 0x149c294836303f5) (w 0xb562a382d5058e 0x13dc27f8a370add 0x13241d383a30622 0x1b2c33684cb0cfe)) (q (w 0x1eac26c887d0d92 0x1ea445280b305aa 0xf5c3d187a10f5e 0x2ce12a879f0892) (w 0x1a5c25d84270a1d 0x229416a87ad10fa 0x1e6c3d285170f52 0x1e8c3d084650b4a)))))) (q (q (q (q (q (w 0xb5612a879f0892 0xfa63d484d90d01 0xc5c00f850109f1 0xfa419289270c1a) (w 0x119c3cd87a50f5a 0x9543d1844908ca 0x1ea4365867f09b2 0x111c0328a1e87d3)) (q (w 0x102e06984f50e92 0xf6c16389d30f2d 0x10ac381840b083a 0xe8c1e586dd084e) (w 0x1eac26c841f0f42 0x15fc2228aac858f 0xcb431f86910b2e 0x156c163831109ee))) (q (q (w 0x132c4db867f07d2 0x1b2436585e10cce 0x1eac3d484d90d9e 0x1e6c3d280b305aa) (w 0xf5c2d282550f3e 0x1e843d7846508ce 0x13ca059c7a30892 0x1eb2163c3090a9e)) (q (w 0x13dc27f855d0ade 0xe9c1d185310622 0x132c33f84c90a3a 0x21f436486cb0cda) (w 0x22741a287ab09b2 0x112423187a308b2 0x1ea405982550f3e 0xe9c55742d58f5e)))) (q (q (q (w 0x132c4db84c9110a 0x136443e86c90cda 0xd7c4c3432d8f56 0xb5405982550f3e) (w 0x118c3d182d5065a 0x1e7c05983d70892 0xb563d787a904aa 0x117c297862d157d)) (q (w 0x1e7c231835f12ca 0x112445280b304aa 0x165c30884f6865b 0x249c306865b15ce) (w 0x19a43cd87a5084e 0x1b2c26589b70cfe 0xcb43d584d90d92 0x2cc12a843f0f46))) (q (q (w 0xb541fb87af0f52 0x1e3418740b38892 0xcb60b68aca85ab 0x1364365867f06b1) (w 0x2b6c3d587a9121e 0x1ebc23b847308c6 0x11243d884690f42 0xd6612a879f0f46)) (q (w 0xf2c3d488a3121d 0x1e7c19686dd06b2 0x11cc059846304aa 0x1c9c23487a108ee) (w 0x1e8c22487b108f6 0xcb436e43598f5e 0xf5e5708702865b 0xd621f4c5010acd))))) (q (q (q (q (w 0x1e84235872705a2 0x168a205c7a30892 0x1e241eb44459132 0x1e8c05983590816) (w 0x102c4598727065a 0x2ce1ac80b30f46 0x134a196c589150d 0x2cc5418359827e)) (q (w 0x1e743d382550f3e 0x2a0c09f861487af 0x1e743d382550f3e 0x2cc1eb849b00d2) (w 0x102e09f85e487af 0x2a0c09f89d90659 0x1e9c12a879f0166 0x12a2196c41f0f3a))) (q (q (w 0x14c435d44499536 0x2cc2198589065a 0x1c9c3d887a108e2 0x18cc15a432d87ae) (w 0xcb422484ce89eb 0x1e743d38a83027e 0xf5c05982550f3e 0x12144638068865b)) (q (w 0x1e7c0598a83027e 0xcb43ce87a704aa 0x2cc541813f09a6 0x1e743d382550f3e) (w 0x4fc1d0432d8f5e 0x11264838ad887af 0x240a306c90709a5 0x1e9c12a879f1506)))) (q (q (q (w 0x1794059832d0f3a 0x1e7c0598a83027e 0x13543ce87a704aa 0x1e743d38a83027e) (w 0x2ce05982550f3e 0x1ec212ac5c70f45 0x2ca196c0b30b7e 0xcfc30646118f02)) (q (w 0x2782306c7a70f3a 0x1e74306856f0a9e 0x2cc12a84d50f4e 0x27ea306c611065a) (w 0x13443d3879d085e 0x184430689fb092a 0x9543d3879d065a 0x178c15a40b38166))) (q (q (w 0xc3c1c4856e84ab 0x183624384d2865b 0x18462c8858f0a7d 0x112a30ac28901f1) (w 0x47448d444b821a 0x1a0606987048c67 0x1a52348c1f50575 0x10ac34046dd8856)) (q (w 0x1e060eb822e8d03 0x1e26285850d0a7d 0xaea319c11f0c65 0x1f43dc478d83f2) (w 0x43c08985d68f3b 0x44408a85d48f4b 0x126c24b830e822b 0x1eb609984608f57)))))))) (q (q (q (q (q (q (q (w 0x246a442c2830575 0x22663e08011001a 0x226244ec5890afd 0x1b43dc4899800e) (w 0x22ce127822e9147 0x8ca463c56d045d 0x243e4a48903836a 0x8c24b2c02b0465)) (q (w 0x100c4d14987849a 0x117c05384589347 0x287e127823093a7 0xe8c1d2837b06d5) (w 0x14a41bf83669467 0x1f0444c4a378a5e 0x29061e484d29133 0x296e0ae88c50c65))) (q (q (w 0x95c543c2a905cd 0xe8c1be89e89537 0xb2444c49e98742 0xaf444c4aad859a) (w 0x85c02e4aaf857e 0xaa444c405d829a 0x9342b94abf854e 0x2b2e0cf82329593)) (q (w 0x1172567c1730e41 0x9b42c04ad99242 0x2b76107822e95b7 0x9160c8824512b5) (w 0x61233ec1d70cf9 0xffc55540a38146 0x7fa0c2c46108be 0x271448781b50322)))) (q (q (q (w 0x16aa555c90f00a6 0x9040c44ae18a76 0x2b960f984a095c7 0x8ca575c24d045d) (w 0xaca578c1830302 0x2b44293477d8efa 0x35c3804ad18a5e 0x2bd618884fc95e7)) (q (w 0xe941d083310309 0x2bde1af852e830b 0x68e0d581a31361 0x1b822bfc4d90afd) (w 0x2b7c18b4af9847e 0x26dc2c14adf85d2 0x19ee11f867a8b07 0xa4a57dc619044d))) (q (q (w 0x267c2cf4afd84da 0x2c0610c855895ff 0xa4a581c3b710a9 0x118c22f4b058542) (w 0x2c260d4882a960f 0x28aa1e1c3c310d9 0x98c158486d874e 0x125c09f4a2b85b2)) (q (w 0x572585c4d109aa 0x16244124b0d8282 0x17944834b0f9046 0x217c20189e88bcb) (w 0x2c4626c858093d3 0xdfe294837f0a5d 0x2c4e037807d0dad 0x2c563a8806b0dcd))))) (q (q (q (q (w 0xec42b34b179626 0xb8c16f874a9633 0x2c7603e87549637 0x117a584cb090f79) (w 0x1cc258fc35d090a 0x2c863e88751020a 0x1f7c3af81050e7d 0x2c9623d84c49647)) (q (w 0x1582593c54b0a51 0x17245234b298b82 0xdfc5808528948f 0x1a2e34585bc9657) (w 0x2cb60f385d50c25 0x190a597c24b0ded 0x2cc6420800d000e 0x2cce1238243000d))) (q (q (w 0x2cd612382431661 0x3400381830455 0x340038181033a 0x3400388f6966f) (w 0x6041154b398fb2 0x67459b4b3b8306 0x2cf609982ba966f 0x2cfe48d82d911ed)) (q (w 0x2d063e982d90f75 0x2a22474c8e90e95 0xb6c3cb4a8985be 0x1d6246aca8911aa) (w 0x2cea5a1c007118a 0xb845a18959033a 0x18243ac49599132 0x226417089590022)))) (q (q (q (w 0x182615482a7134a 0x2abc15f82df153d 0x182615482a70c12 0xb743d948d591aa) (w 0x83411742dd85c2 0x269646a8abf12b3 0x256454fc0111671 0x23544d282d90fb2)) (q (w 0x182615482a70c12 0x182246acb1b149d 0xb74474460985ca 0x26960088b3691d3) (w 0x293e22983ff07d9 0x1d64003800d0c6d 0x266a59bc7590022 0x2cee2b88575070a))) (q (q (w 0x72c5a1c1c50461 0x2d1e1f5841c968b 0x2d260e581c50455 0x1d0a122c5510489) (w 0x23d22a8c46908d6 0x2d2e3ea812f0256 0x2d360cc854b12b5 0x1c9e39381710e05)) (q (w 0x15d25a7c42b0df5 0xb6444c4b5193f6 0x11ac3954b399672 0xb643ec4b538faa) (w 0x240a5aac0111132 0x36459f80531692 0x1e5c0af815d01ae 0x15c25abc2d905b6)))))) (q (q (q (q (q (w 0x18fc5714b598a8e 0x176433c84dc95c7 0x2d6e1a583968cf3 0x2cfc5aec05313a1) (w 0x57c0ae80d701b2 0x2d7e5a282aa967f 0x2d7a08ec11d0d41 0x2d5c3d98a890c12)) (q (w 0x23dc029890296c3 0x57c0ae80d701b2 0x1ecc5448b610326 0x4ac350490396ae) (w 0x118450a83688d43 0x240c15c815c86d3 0x2bc4142819c9513 0x364097822f0486))) (q (q (w 0x2a240af815d1692 0x1b7a544c9030d42 0x15c0c14b5780de 0x1d9c16f891a96c3) (w 0x1ccc23d88248ecf 0x24b440a4b638aa2 0x1be42c486f696cb 0x2da62c4882296cf)) (q (w 0x1d9a5b5c06f0da5 0x2a244928b6d8d4a 0xaea481c9030d42 0x280c2544a8984f2) (w 0x13643e14b6f89a2 0x23c1c3805e96e3 0x57446a4b73810e 0x4bc0958b6c96eb)))) (q (q (q (w 0xb9a46acb7511aa 0x6c411845fb8bf6 0xaf40ce8af08363 0x249417382470486) (w 0xb8444c4b6d91aa 0x7d451b4b75966e 0x2de60fa852e96ef 0x2db25bdc027116d)) (q (w 0x2db635086a51206 0x2df618183050951 0x282a4b1cb6312c5 0x8c446a4b7d96fa) (w 0xaf45ba82e7038a 0x1d6a5bfcb6d057e 0x1d725c0c59f0a02 0xaf45ba4b838a66))) (q (q (w 0x23545bf8243048e 0x2d0c1554b7f96da 0x8ac0fa8b3a970b 0x23545a18aae970f) (w 0x87415685fb05c2 0x2dd22fdc2e111aa 0xaf42fd8243048e 0xc3a2fdcb6d11aa)) (q (w 0x8c246ac3cf07a6 0x17042d54aaf804e 0x2db61d684c69687 0x23725bac5010ac5) (w 0xd2c3a948dd8516 0x2e2e1a5844c9713 0x22ba5c6c12908b9 0x147a457c5c10a66))))) (q (q (q (q (w 0x11a43a94b8f83c2 0x16fc2e388329723 0x136444b86cc9727 0xb6c0868aa4912f) (w 0xab459f88e8954b 0xb6616d82d90f2e 0xb6e0cc821912b5 0xf6259fc42b0df9)) (q (w 0x8a25cac3050612 0xcf401d422983ae 0x7be0f7822e972f 0x2e6616682c9166d) (w 0x2e6e01980d501f9 0x2e761818a2911c9 0x2e7e12c8253166d 0x2e861e383d5162d))) (q (q (w 0x73c0e4c1c90461 0xf0e18183c29747 0x251a545c1631515 0x22620c0c1810c3a) (w 0x1ee25d2c25904a6 0x17a5d3c7c7075a 0x95c44c4ba980a2 0x12244684bab84a2)) (q (w 0x2ebe508874a975b 0x2ec6269842f027d 0x3fa5d9c9e109a9 0x228c36f4bb5816a) (w 0x268e21989a29147 0x2ede06680d11235 0x293a16ec5fb05b9 0x13c42ab40a7814e)))) (q (q (q (w 0x17ee01581b48aaf 0x29fa284c2f30a11 0x17044d04a4f896a 0x1ade00886b69343) (w 0x2672344c5bf0d11 0x664122499d8b82 0x29fe5aa8b38848b 0x2a62516c4b31459)) (q (w 0x17245b64a998966 0x2d56486834c9673 0x2aca176c2ed1585 0xbac56b4ab38b92) (w 0x2b5e0bd8b2c9587 0x226a596c1911699 0xc4fa489b8b8a 0x28662df8a1893eb))) (q (q (w 0x1b12538c5c114e1 0x171454246c58b92 0x14fe274853e950b 0x18423c4c4e70f11) (w 0x5e40d1461189d2 0x1c9627387248347 0xd9a55bc5c5156d 0x2d36293852900ae)) (q (w 0x2ce235bc19d0d6d 0x17141a44b39895e 0x2b960058ae48693 0x1b42362c4af0d89) (w 0x170c33846d18966 0x143e2e2850e8ce3 0x2db62e885e90101 0x2ee602a845506d5))))))) (q (q (q (q (q (q (w 0x2eee41981670e85 0x23a254fc7d9153d 0x14c4874bbd9206 0x2f0626c84f8977f) (w 0x266a5e1c35f0309 0x7fc117499b8606 0x2f1e0cf8230978b 0x2f2627784f10ae1)) (q (w 0xa924cdc99b0a29 0x2132152c6010c52 0xf6426746018a02 0x18a6182830907fe) (w 0x7ea5e5c4711339 0x2f36294852700ae 0x218a5e7c5cd05ad 0xdfc2ac4bd186be))) (q (q (w 0x14044254bd38a52 0x340088af097ab 0x91c0ce8b3317af 0xd2c2914bd98486) (w 0x2f7612689a697b7 0x2f7e16c8b7f0e99 0x2f7a01ec3430079 0xe2c02f4be185ba)) (q (w 0xafc15e89a48717 0x1b6e58b86da97c7 0x21125f2c49b13c1 0x2cc25f3c8410b12) (w 0x3400888f30b12 0x14a25f4cbe7000e 0x440c34beb83ea 0x2fb62768007001a)))) (q (q (q (w 0x2fbe37b83b11029 0x2fc642b858910a9 0x2fce3a084711045 0x2cda5fac5010b3d) (w 0x271c4d04bf784ae 0x2f4c10a8528938f 0x2fe611f86d6842b 0xe824cdc99b1675)) (q (w 0x16fc5634bfb80ae 0x278e12c89e2958f 0x4945ef8ac70ec1 0x1d8c5fec75508f6) (w 0x2ffe16087210586 0xb9c26881cd127d 0x300e13682949803 0x301616c8b7f0e0d))) (q (q (w 0x280421985090741 0x492603c4cd0e2a 0x24cc1874c0989aa 0x1c2c38a84831817) (w 0xe72606c125090a 0x301c6044c0f88a2 0x1c72603cc0d024a 0x159c34c89230d12)) (q (w 0x14c0c04c0d8b6e 0x57c0ae88c1004e 0x8fc381822f0462 0x1bf42808c0d046a) (w 0x1b4c387871f096a 0xf2447f89070e36 0x301c1d383c1078e 0x1c2c38a838d0e2e))))) (q (q (q (q (w 0x2bca0c0c12508c6 0x1c544f580d913fa 0x114c4cc49eb8e16 0xcc425b86fd13d6) (w 0x1c542428483061e 0x1c34500870b024a 0x12144f08c090302 0x1c5409281811402)) (q (w 0x4438041818e16 0x1c540038715001a 0x34003866a88a7 0x60a4ccc8390022) (w 0x251a4f5c011000e 0x2034008800d000e 0x203c0d487b895e7 0x30360378946980f))) (q (q (w 0x1cca560cac10165 0xb643bb4c11820a 0xb6416f87b28eef 0x305603786e09827) (w 0xa4a608c1171821 0x13640d48b8f0d0e 0x2692343c26d05be 0x67c1144c179792)) (q (w 0x1bdc03788149833 0x1ecc0f087c49837 0x307e2e38a80983b 0x1c742e3842b1435) (w 0x23ba610c1251062 0x308e32788f508d6 0x34008800711e9 0x5cc0b886d2984b)))) (q (q (q (w 0x30a62e38888984f 0x2f1257ec2d915f9 0x45c3904bc58006 0x12d43a84c2b821a) (w 0x41c3954c2d8966 0x5a40b586ea985f 0x30ce00680149863 0x1902612c8291849)) (q (w 0x20d40068011000e 0x2cc60088b30986b 0x16f261bc06b0ea5 0x30dc3744afb95f6) (w 0x1bdc0358760986f 0x30ee1e585749873 0x30f616c85c10d99 0x294261fc1051515))) (q (q (w 0x2c744044a5185b2 0x310610a822e963b 0xac4159804703d1 0xa040c441e985b2) (w 0x60a621c4eb0372 0x211a622c0cf01aa 0x14cc5c74c478352 0xb645bf87d09893)) (q (w 0x17041d887729897 0x13d627a844c989b 0x18fa2f8c5f10cdd 0x1e04158466f88e6) (w 0x13ee45e84fa989f 0x22f623b84730c89 0x2922628c3650a5d 0x11dc3374a49884e)))))) (q (q (q (q (q (w 0x314e33b84dc8cdf 0x31562c485910cf1 0x315e14f829d0bb1 0x16aa62cc345149d) (w 0x150a2ccc5630b32 0x1a7c28f454386f2 0x317623484c698b7 0x172a62fc3610741)) (q (w 0xb6443e4c618226 0x14cc62d8c3c98c7 0x319e1ea857298cb 0x260212ac2550b79) (w 0xd6c296498189fe 0x15241ae852c98d3 0x14b61e484d486bb 0x1354268849711a9))) (q (q (w 0x31b654e8a2918d7 0x243c001802b1465 0xe3c27b4c6f8466 0x16bc28d844c871f) (w 0x31c60cf822a8a37 0x31762e083b718b9 0x2b1216bc95905ad 0x3242e54c73870a)) (q (w 0x31de1dd8a2898eb 0x3e407a80231375 0x28a2011c2850512 0xb6462749bb870a) (w 0x254616c8950989f 0x1344269843911a9 0x31ee1368a5098f3 0x2fd263ecb4505cd)))) (q (q (q (w 0x11ac5404c7f8b8a 0x13fc61d4c8185b2 0x25841c4830e9907 0x13745c74c858ae6) (w 0x320e12e8c82990f 0xa5a644c25d1875 0x55c14c4c8b94b2 0x31860878c60991b)) (q (w 0x26ba63ac0c718e9 0x7640ef81a70342 0xb640f0868a991f 0x7426f84fc8d17) (w 0x1df616c877c89bf 0x1602648ca7d052d 0x19dc0c484db0b1a 0x1dc03885d49927))) (q (q (w 0x325e2a38572992b 0x135264cc3d509a5 0x32761d38c9b883e 0x622642c4031909) (w 0x107c2674c9f992a 0x13444dd825a9943 0x6124ddc48709a6 0xac2651c52f00a6)) (q (w 0x1a4c2a24ca583c2 0x22c628088b08d27 0x24ba653c511061d 0x16243a1492f8696) (w 0x186c1394ca98e82 0x186e035876284e7 0x46e2e885f50235 0x67c11182310165))))) (q (q (q (q (w 0x26c1394223846a 0x11a42d6427382fa 0x32ae03586f48beb 0x1d2a656c06b0da9) (w 0x1f43b04caf8f3a 0x67400689ea9963 0x32ce03586f693d7 0x4ea634c54d18d1)) (q (w 0x2cc265ac011001a 0xeb44444b319082 0x32e603e875e996f 0x32ee37c84690dd1) (w 0x20825c8cb910ec5 0xaea65ec73f020e 0x191235bc6b713d6 0x1cc265fc47908ea))) (q (q (w 0x1f43a64cc180de 0x2c845224cc38fa2 0x1ac3704b2180fa 0x330666086d4998b) (w 0x331e27584e70b39 0x2a04331836f0899 0x4ea664c4670d92 0x30ca09dc003000a)) (q (w 0x1eca619c0070022 0xbcc5684ccb822e 0x32e2f680ca999b 0x3da2f6c7890acd) (w 0x1902667c4030812 0x204a668c00f0026 0x193a669c8110a66 0x335600680070022)))) (q (q (q (w 0x3400380110c8d 0x20ec3fe889299af 0x86459d483b8f16 0x78453c48938ae2) (w 0x33662998a7094f3 0x27aa66dc2190ae1 0x1caa0e7c1cf0416 0x6a45e04cdd82ce)) (q (w 0x211c5fa884e99bf 0x1f6c5fa87de99c3 0x59c0b686d499c7 0x339e65c881299cb) (w 0x19d25fccbf90ebd 0x5b43704ce9820a 0x2eee5dd876299d7 0x65e0c9819704bd))) (q (q (w 0x2b3e6728acf0dad 0x1f7a676c9a10ec5 0x304c5604af995f2 0x59439a4c1396fe) (w 0x186e30d86f899df 0x23ba655ccab0ebd 0x33c6008800d000e 0x33ce0b581670df5)) (q (w 0x33cc37e81710e41 0x335e41e8cd699e7 0x1c3258dcb1b1641 0x206c6784b218856) (w 0x33d63778c3299e3 0x309c37d81750da9 0x114c0b88cd4984f 0x33e6215871e99ef)))))))))) (w 0x335a67dc42b0e0d 0x21aa67ec25104ba 0x13142638b21075a 0x435c8870972))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,6678478051239745732752),(22,932336392398241927),(27,7822338328240803946633),(30,1049431082355728518),(46,66498447057536491931697290),(52,8301953677456122576942),(70,114361021866129),(81,873796744135131270),(83,14832787611),(89,95663820357678),(92,66498742214450520209424524),(101,14462490561363849658374),(138,122407096840658888262115334),(141,1825580289944514897476308764278790),(142,10671595667),(146,1835103),(157,981871590655615111),(158,981886983952629915),(159,8412728724089973891266),(192,121506236194840),(193,873792345753075846),(194,8412701699742960730266),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(203,1080963428250927248),(206,107214464712872),(209,2089335797133173826439968242941962),(215,10847144907794660253702),(216,96768768680071),(217,11678318759),(218,11275657350),(224,130870057148278909912268808),(228,128104917229737),(231,1049464069583937707),(243,10994520702001000833034),(244,94911671576630320557309996),(247,129204428857517),(253,837765199746654346),(254,1053937981860438154),(255,1053944578930204810),(256,1053944579064422538),(266,9298240006267967250602),(273,51681207656487),(276,96768768655403),(290,139104395583661),(298,4722789855323438268442),(301,139104060408025),(313,282270278373146871828672757766),(315,12483723443),(316,12081062034),(338,247605237042488134778759692312),(355,139104395952333),(362,76473450448206100537344194),(363,9297996781648164020380),(364,516155),(365,132502963724456),(366,516127),(374,34458075586179676921987090),(381,14794739153262386675778),(395,1468216364308684806),(399,113263121064070),(406,596757225045801650684908077250),(413,132506990485680),(419,517286693199637728055689100903967705489437),(420,14020088509202183315548),(422,70730278001252019864174786),(425,12175256455500821782538),(426,12175328513094859710474),(427,1058466873409224843),(428,8412728728488221728962),(430,1085496717511073962),(435,981897982156300426),(436,8634062630277010899082),(437,1053962173263995018),(447,129207784546474),(453,1067447680156934282),(455,108202698242201285848326219),(463,114363102478407),(479,8412670175645416308881),(481,1135039612953682121),(482,11208482951),(491,8412728724089839632578),(497,1522266157712302098),(498,1522279351851835410),(500,13577380161131853250608),(502,119860996235410),(512,1466514),(514,76473450479740094625972418),(517,68917073730264713521602754),(523,9003002016999626956948),(539,1026940025743884441),(544,8892357580805304344770),(545,9298217484421070184602),(546,4722834908913844338744),(548,76473229087284363116740802),(549,104575551798932480008347677),(553,810742502202212376),(575,2028478672963555933725056765018140),(576,129207314800721),(582,8412710713539151020189),(584,9298240006267967611082),(591,9335079443521531822237),(592,102815746965650),(594,1135030266232520860),(595,106389641527148872540094481),(597,111225898279992692725637137),(600,37782510941179012079419423),(608,1612345298024587305),(609,1612398074985767010),(613,3416427),(621,194620672491619),(622,194621209362531),(623,108211921663782136047779847),(624,113643749932732747138621479),(633,139104060408020),(634,232760536037143350028437635098),(637,13208805619304965660710),(644,1026942225639629000),(647,500916249433730844048614312445708524388418),(649,16108036264),(650,15638003880),(652,2292177235514390813459393577926673),(653,63145347830456800377844449370605707290),(662,123709555335313),(670,129206509478033),(671,2535581007851665260734022372622370),(673,2515288693821595332952751874785324),(674,13429788193594314162220),(680,1134992874514653275),(682,131957302051020),(683,1135037413930541228),(684,1135039063399170220),(703,13651113095330943262802),(705,1878064824006098994),(713,13724936101522781667380),(714,15637995687),(716,940945655755223049760129097776),(717,13624402059),(734,237503102304318),(741,14351864145614343323654),(742,14698143901),(743,14499438098204019736582),(744,14647012050793696149510),(745,14315123789751604543522),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,1053944579131490459),(750,129204361674891),(751,1914089222441615402),(752,3514655),(753,3547451),(754,626466576952150700959834169538),(758,500916914291134984723719179815346684428322),(760,2892057),(761,3514649),(762,14020102025498824810587),(764,2547999),(765,13356040359),(766,316941063171404971189557518358),(767,3318049),(768,138546787524713),(769,2150183021712667094620374800023562),(770,14499591248083033849922),(771,3187043),(772,12416393279),(774,139103322202320),(776,309520375071023889232731373602),(778,972878686729740438),(779,3481903),(780,3547439),(781,1134993977180651567),(782,1695939),(784,138554573168849),(785,1085491219147604166),(787,3547447),(788,72543851184605551442641040),(789,1693417238075727897),(790,129207784136843),(793,716158662817660982),(794,92918464479368),(795,711649014735487006),(796,3219787),(797,2028448957264014187361744988487686),(798,14647165200672710262850),(799,14942313105852063088706),(800,80273610948710),(801,80273610948722),(802,15052993570294320398402),(803,1080944184179867760),(806,3187019),(807,702641815480746012),(808,8412728728487684751513),(810,3481935),(811,3514703),(813,3187027),(816,3383643),(817,3416411),(818,114852675792885822756905011),(819,3514715),(820,1630361895557636173),(821,1053922586415644778),(823,122408351372412926619615298),(824,37782916796577929243131933),(825,125903880405126),(826,1414189110826229786),(828,282281160255261575416230772770),(829,279805582334340743224279556113),(830,94906986144187786790887450),(831,3449191),(832,716155360390094902),(833,990912328638914717),(834,129207784259693),(835,284758853980834193189330411567),(836,208915598827612),(837,4722848419710780194863),(840,1058448728716075162),(841,2515296122368525333366585419956258),(842,4612122917624927993888),(846,3481969),(847,3481963),(848,12550660243),(849,1711498159119638644),(850,1302663),(852,76171219020332837100937416),(855,13208332681418425950255),(856,76171219020332837100945608),(858,11584965139944509423645),(859,8412557569709464420506),(861,38690238436163497690366014),(862,190773858123838),(863,8892357587952868163778),(864,15101296729),(866,4169401060405654708286),(867,3383667),(868,228707009282110),(869,230906032537662),(870,233105055793214),(871,235304079048766),(872,38689574245281106435366974),(877,113261375897744),(878,4612122917623182917657),(896,684627416971264024),(914,259998541189180248672323338274),(915,6420169582762187407393),(931,1053958323832209555),(946,9298244509318241714379),(947,783706608773414975),(949,132505044336841),(951,14698438810),(953,316950433158366405036788400176),(955,3984978645767281827866),(956,111225898279992692725645329),(958,2176968032516785356826),(960,11812593707),(962,1302555),(964,309519165997612314212440637474),(966,1058448728715903115),(968,65289816507438526236926088),(970,1135006073687965820),(974,113253321924639),(978,123615100291544634567647238),(981,8412728729037172129949),(982,986403780672577695),(1053,594245071879327059109264850984),(1069,12322934001327489499206),(1070,196819561537571),(1071,1026942225639678146),(1072,113812742332555),(1073,13893189833),(1074,79171682689055),(1075,3383655),(1076,123152886472800),(1077,4868288382116490427160224107839520),(1078,132502963167313),(1079,3449209),(1080,316947713075276781219874537552),(1081,38689906381257172073250864),(1082,8264979067335235330075),(1083,10671570967),(1084,1693417239149863000),(1085,981886980193509403),(1086,227057741840446),(1087,3088695),(1088,129207784169611),(1089,4722888952109372784696),(1090,102816485294234),(1092,38689205319405182097276960),(1093,4280153588489935061062),(1094,3121467),(1095,1080943082252017745),(1096,8855148803293056737310),(1097,1135039612953886896),(1098,3481959),(1099,316947410622438425180156444710),(1100,98967590600758),(1101,4280153588489666625598),(1102,1666400589322141778),(1103,15839617219),(1104,13892149319),(1105,113259361779743),(1106,227),(1107,581900735574752482063663251626),(1108,8412692695292820635842),(1109,113813212455110),(1110,132502896615594),(1111,37783101309060161110409278),(1112,38689795655751235984146480),(1113,132502896590993),(1114,3547423),(1115,129205167055014),(1116,91277699689437103546294314),(1117,38689094494807957900247062),(1118,123315045737123898500644930),(1119,10671546515),(1120,1302675),(1121,8670739917045080899614),(1122,10671562887),(1123,1085497816351367338),(1124,1053944579265749130),(1125,208915598770229),(1126,132506923163821),(1127,76171182131347189529133243),(1128,8412728728488691384474),(1129,1139543212648317130),(1130,8412728724089973784721),(1131,132506252411087),(1132,1302681),(1133,10671571097),(1134,1139543212648267957),(1135,86871955701790),(1136,3514721),(1137,16174743721),(1138,132506252411081),(1139,3449143),(1140,12483543103),(1141,3416379),(1142,2580767),(1143,981864992377716826),(1144,3121499),(1145,1134987379708313724),(1146,1008886590141939808),(1147,837749804301860922),(1148,6862904954082770862138),(1149,1135009372759793820),(1150,1135009373028253852),(1151,68917073748282960456048834),(1152,9335079445721628926146),(1153,12416442431),(1154,9335079445721024839833),(1155,9335079445721964413122),(1156,878304192523108507),(1157,64080595611984007657504902),(1158,14765744323),(1159,11745443974),(1160,1139543212648317098),(1161,114852675792886373586575389),(1162,10588710352276196474902),(1163,16980418780),(1164,9298244509318241714380),(1165,80273610948662),(1166,132506252337354),(1167,96768768712843),(1168,9335079443522806939842),(1169,3416445),(1170,12550660235),(1171,14315123807345938333762),(1172,842260551895662682),(1173,76171182131347190535807180),(1174,1135020363647705166),(1175,109411771653779054783848495),(1176,2176963526167573512214),(1177,13960339657),(1178,76472970819354333009273026),(1179,9298172437973059895374),(1180,9335137992517120303182),(1181,123155906568222),(1182,15033442358),(1183,995414277253963912),(1184,68917073707744516361486534),(1185,8412728727938734350530),(1186,1612350795918393382),(1187,927821796849270862),(1188,11745444009),(1189,8633787858466026315806),(1190,1053929181136314398),(1191,8634085096041432768608),(1192,1414193508872806426),(1193,1085491220020134095),(1194,1058466323049865370),(1195,15033442406),(1196,11812593837),(1197,1085497267870630056),(1198,837756402579324955),(1199,16107962497),(1200,132505715417264),(1201,1135030266030686301),(1202,109413152407687),(1203,1507377),(1204,3383659),(1205,37783175123059703584325706),(1206,309519165923816336767138267192),(1207,13208332681419164295238),(1208,12416557208),(1209,118757322809415),(1210,11745411121),(1211,1711489363026616436),(1212,3449203),(1213,76472970792326687528386754),(1214,1085496717980852429),(1215,129207314800838),(1216,132502963200105),(1217,76171219020309195453202601),(1218,13960339591),(1219,16174669990),(1220,309520072913306434920503533623),(1221,14497112214),(1222,119852807610407),(1223,8633918497494601515146),(1224,1135009373095297180),(1225,8264857500385557954656),(1226,14698373279),(1227,11437733460926311882774),(1228,1053941280395296874),(1229,76171219033846932370194600),(1230,1711436585461702748),(1231,3121529),(1232,13577366650333239574576),(1233,8412728729038447386818),(1234,8412526042313250930856),(1235,129205167063215),(1236,1085492869623152834),(1237,8412710712439907877058),(1238,8264979077780931534899),(1239,16616688732438838669006218255830958086),(1240,2028404384168011861222355525255174),(1241,2170465435547780508135207559380998),(1242,7969822199492084179094),(1243,3416435),(1244,1433773),(1245,9335079445721830146201),(1246,1134993975368638494),(1247,1630414672786972770),(1248,2941243),(1249,11437260579115939078166),(1250,1053944579131490442),(1251,14056981996249687916592),(1252,114363102060679),(1253,1666400589322010674),(1254,10551947470165694996502),(1255,13355924648406880313355),(1256,11745443991),(1257,120960977551507),(1258,96768768565387),(1259,11476918411),(1260,1085497267870892232),(1261,990912328639144095),(1262,8412661165696778182803),(1263,123709555384477),(1264,1026944424662892738),(1265,1085497267669557417),(1266,1008893187614048303),(1267,990912328639144083),(1268,1026942225639661762),(1269,1026919682631098536),(1270,9335079442422691389642),(1271,8412728729038447247554),(1272,125908712800351),(1273,1482928),(1274,7674746338161263214731),(1275,995415378645057723),(1276,8043708237934213775455),(1277,8892357587952331268290),(1278,14698143883),(1279,119860592631862),(1280,981897978665754648),(1281,15101264077),(1282,10671579283),(1283,14698143891),(1284,1507501),(1285,15101296841),(1286,1058466322915647686),(1287,79168461463583),(1288,95667175735327),(1289,11745443985),(1290,120410617782426),(1291,123709823754385),(1292,4612203984067488104504),(1293,38689205319407381657403424),(1294,38689094629935189986885658),(1295,132502896558225),(1296,132506990739625),(1297,13356005721448725102666),(1298,109413823348873),(1299,12765709902292852490266),(1300,8412728726838417309849),(1301,1414162722278776874),(1302,104576031414278396255133725),(1303,86441664356061815668711446),(1304,5756068777307792465944),(1305,1053962173465280650),(1306,262466865186225991416331452422),(1307,8670987648019868237962),(1308,900821639964467334),(1309,10671595659),(1310,1139539913509396685),(1311,1139539913509298381),(1312,123709823770769),(1313,12550660253),(1314,38689094494794762149904406),(1315,13577312604388730871887),(1316,106390194929471083222999072),(1317,12349415569),(1318,316950432568012044583183843357),(1319,12765561280205473407007),(1320,576512433309761562),(1321,38689094494809606832078874),(1322,596758131887771846590951170242),(1323,38689906390261073732845630),(1324,1441849),(1325,87421711753270),(1326,1612416766616059942),(1327,9335079445721628868802),(1328,113813010128967),(1329,62871669684270893469147274),(1330,16175169705),(1331,16174940329),(1332,7674638261116055158919),(1333,15975159621249294188566),(1334,130307229155533),(1335,1612350795918622790),(1336,37783212016548400826384464),(1337,129206576603275),(1338,129206576603341),(1339,71032804631083553853604034),(1340,777458686794480180998057615391),(1341,1058469622188753101),(1342,1302551),(1343,837768498281513023),(1344,38689205319407381120532512),(1345,1013427025824710702),(1346,13873608931871713525801),(1347,11812544665),(1348,842272097774551186),(1349,708130114515642441191771029529),(1350,10671538203),(1351,130306826453197),(1352,15101239504),(1353,98416962257043),(1354,76473561164708137047490754),(1355,1058466323519676623),(1356,104576695564619044209549341),(1357,11342651537),(1358,123708816728209),(1359,837768498281513018),(1360,10670530583),(1361,1062978719844114637),(1362,316941063208429071974319644701),(1363,120960976576539),(1364,990912328639324365),(1365,1053944579131400326),(1366,11275575350),(1367,96768768532615),(1368,1711489363026616428),(1369,111225787599529900205940815),(1370,15101296853),(1371,1855545175863656528),(1372,1080965077316993168),(1373,114363101438023),(1374,120960977616971),(1375,101716369547318),(1376,102266259095598),(1377,262473514573395310948597170186),(1378,129207314809039),(1379,563013181648896062),(1380,132506990543023),(1381,11745443879),(1382,1139543212648169617),(1383,711654512695975969),(1384,8670987639222433071242),(1385,13893156939),(1386,139104060408009),(1387,163425616307353245215308726278),(1388,76472970792326687394119834),(1389,13651113095330338922551),(1390,130303940485293),(1391,30226244894692669781499910),(1392,14020102025498824892461),(1393,153824246902122092289668271055942659096593),(1394,102816082509963),(1395,111838108835827811588194388),(1396,1085496717980950733),(1397,16174669994),(1398,1026915284316037259),(1399,16174743697),(1400,873794544776331398),(1401,927840490828922958),(1402,1612398074918617126),(1403,1058470171944542378),(1404,8855274904080005603375),(1405,38689094494803559316799526),(1406,11437499272096421175334),(1407,1715941834557816888),(1408,138554573168844),(1409,1080926589241925649),(1410,11437260579116744491033),(1411,120410080493661),(1412,123151745146919),(1413,8412728726288862822557),(1414,8043618173089700003978),(1415,138553095790682),(1416,13651113095330943262770),(1417,86871082917935),(1418,927828394321231919),(1419,113260302041135),(1420,111225898279992691517685777),(1421,34231393810884068181906870472183898134),(1422,1008919576832639023),(1423,1058469622188712090),(1425,8855274911783164182555),(1426,871548477895258300936769241117),(1427,1085496717980573866),(1428,13577366650333306880080),(1429,1135039063265132714),(1430,132506923172013),(1431,97318524043280),(1432,98967590600818),(1433,1026919682966675591),(1434,810745251450994802),(1435,810742502202261534),(1436,12987016787981905813536),(1437,9298244509318241452204),(1438,986391134678106271),(1439,711652310518538270),(1440,119859250413631),(1441,1711436585663078508),(1442,12416573609),(1443,986407078938722451),(1444,101716571013289),(1445,8264857502583775559738),(1446,8707921672962785788108),(1447,702645111263797276),(1448,72846340947976033335263408),(1449,8264979100320718872634),(1450,8634067138824709456076),(1451,79170139242543),(1452,1139543212648366256),(1453,100949253964441708053258310),(1454,96217670541451),(1455,101716906598552),(1456,914337388460916870),(1457,1135026963334570077),(1458,138552290484302),(1459,138548129734672),(1460,119855156994138),(1461,684626313499500568),(1462,193138595101796551330933850118),(1463,9298172442927037055132),(1464,63229100056630),(1465,6494028618853308776584),(1466,13577380161132188983344),(1467,71032730812578761746538634),(1468,1058470170803527855),(1469,1058448728514551943),(1470,1135030815786868892),(1471,1531967),(1472,113644856791426966202286110),(1473,8633787863964255625246),(1474,833264898922635416),(1475,623994626140594960057253593254),(1476,8043492043707663343646),(1477,104576031423286146071388186),(1478,990912328639144093),(1479,13355929156955920621615),(1480,9298140884736309698590),(1481,16913268865),(1482,1080981022584717456),(1483,941344690761965702),(1484,92369581219870),(1485,972878685924434055),(1486,8892357587951592947865),(1487,1085466478122352670),(1488,1085491219281461295),(1489,15637799081),(1490,132503232192566),(1491,1080977166776803382),(1492,918845935957803149),(1493,98967925956662),(1494,8412728727937257545882),(1495,95668115996726),(1496,8412728728488557273282),(1497,1026944424058912962),(1498,7969822201690302128264),(1499,716156463526002742),(1500,1053963822531436699),(1501,9298167906338033598497),(1502,12483764287),(1503,96217670443142),(1504,13208386729564038815782),(1505,8670996655768946098330),(1506,8633913992795529773191),(1507,11812593703),(1508,16175112368),(1509,14020088508102268903453),(1510,8707921672960638042284),(1511,9298145403734670540959),(1512,129207314800841),(1513,9298240006267967209642),(1514,7651336297),(1515,68915929865478614002499718),(1516,125356406612143),(1517,13355924648408021327914),(1518,132506923262127),(1519,10603716638),(1520,1294399),(1521,1026923531190263976),(1522,8412728729038312980637),(1523,16913309813),(1524,1135006073687965813),(1525,1062978719843836079),(1526,124806650757288),(1527,927820695726858321),(1528,138554572185712),(1529,981870489063276637),(1530,13872528067961144795192),(1531,6641625098238087536670),(1532,8855148803289835233310),(1533,114363102224523),(1534,1008893186338439197),(1535,123157852962846),(1536,1013428675763576985),(1537,93695994050526330485137430),(1538,10201063448),(1539,113254932537383),(1540,14497218655),(1541,8412670175095660576962),(1542,7600716159789226647569),(1543,8154447284910453022918),(1544,981870484633411611),(1545,11677712447),(1546,837748700830187567),(1547,8892141388229699272872),(1548,96768767647783),(1549,113259362271279),(1550,1053944571010342955),(1551,3579091739247529934880),(1552,8264825954843576746016),(1553,67707889381477186628796509),(1554,1008905284121591904),(1555,702645114417979425),(1556,3579091737048506679328),(1557,711654509138894875),(1558,113260301639771),(1559,6862891406993494630427),(1560,1008885483583037465),(1561,8412526040113757683728),(1562,98967590600806),(1563,981871589849776175),(1564,86871083204655),(1565,1085495067438088337),(1566,1909594969065898043),(1567,708130114515660468784554287129),(1568,9298240006267967234218),(1569,14905496164052754554914),(1570,873792346222944394),(1571,1053900590612340775),(1572,109412398870107956040917039),(1573,13825065023),(1574,309519165923775795572653817873),(1575,1414227051762114610),(1576,1058470171944239243),(1577,222109000056931),(1578,309520374665155002056405483554),(1579,15089887043596923011106),(1580,12766061180315008196639),(1581,1914089222441812010),(1582,871547570758171732196060299281),(1583,120410483581067),(1584,117570471193471488694116358),(1585,227057741840443),(1586,37783101309056862575353898),(1587,1085497267669303441),(1588,1139539912234213546),(1589,8412728726287990104209),(1590,8412728714190879137937),(1591,1053962173465092266),(1592,96768768688167),(1593,1067482319001608397),(1594,117570471175457090184601610),(1595,68917073730263064254103705),(1596,8412728728487013326993),(1597,4722884448507799199770),(1598,11812593833),(1599,1693417239149862968),(1600,316941969976580762539573641245),(1601,132505043869801),(1602,72846193342493847952310448),(1603,896375582583995310105178890287),(1604,132506722099345),(1605,11437773993322890969110),(1606,93694038664124370870591515),(1607,2028404386284037923464322595741730),(1608,11437697432129292918822),(1609,67133518563449852033142546417290903586),(1610,14942159963120948469778),(1611,1139543212648169648),(1612,132506252443793),(1613,15101198425),(1614,15100223569),(1615,2028404384168122559704495900844050),(1616,123709823778905),(1617,581900735574761486513669161099),(1618,11585037197538547351599),(1619,72846377841457033391915177),(1620,138548935041052),(1621,1080950781652107311),(1622,702640709861367836),(1623,113260301303855),(1624,86869069652015),(1625,79172487995423),(1626,564566551012904980684949651611),(1627,316946805790553200696800821280),(1628,1080950779504353327),(1629,9298140877039728304144),(1630,8855419025868774957083),(1631,123314123386407213708361757),(1632,927827294809350172),(1633,927843788423381039),(1634,837748699420811295),(1635,206716776783960),(1636,316941969976580760890507526170),(1637,837719562094108699),(1638,8670987635374142374026),(1639,995412625906122888),(1640,13087326310),(1641,8855491110951476633678),(1642,8412526040113757782044),(1643,1080962878159519856),(1644,37783212016547851070570576),(1645,132506721845421),(1646,6862891410292029530143),(1647,108203104088588605979025455),(1648,113647882534843212341526584),(1649,113647882318670430227349560),(1650,702640713216827423),(1651,1080977170870698031),(1652,11585037195888474447901),(1653,6862837367096501084191),(1654,911200037070355696843114283038),(1655,8264843959342521901073),(1656,981883686357368922),(1657,711654513232846881),(1658,810742502202146832),(1659,564555065922452715532454731809),(1660,1134990677303369817),(1661,837753100084912186),(1662,810745250981224560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d60b681750df9 0x5d436b816b0da5 0x221e669881682eb 0x33dc22981710e71) (w 0x33de1648b309643 0x22945e6c5471799 0x1b82680c2cf19ff 0x56403586e9022e)) (q (w 0x10f6184843c9a07 0x2bb2682c3a3162d 0x49c22d4aed859a 0x20541d786f688b7) (w 0x215c50c88549a0f 0x342e28084449a13 0x1f4a454c2f31151 0xb344cc4d0d96a6))) (q (q (w 0x30ca688c2c91a1f 0x3394619c6ef0592 0x22a41d24ce582da 0x17b62f685649153) (w 0x12aa689c0350c69 0xd7c56844ab8a02 0x1bd42998b749a2b 0x2c4268bc6f90de6)) (q (w 0x346642a884f17e2 0x1cce51789cd0e65 0xb9c16782cb17ed 0x2fde29986ba945f) (w 0x3352240c48112c5 0x223c4d04cd58e72 0x7ee4eb81fa911f 0x2ee24ebc25319b5)))) (q (q (q (w 0x75401e4bb986fa 0x86e10d838a807b 0x33f21c5c1791885 0xb641594c4384ae) (w 0xad616c82b48567 0xac215bc2d9056d 0xb6435a42b185b2 0x2d6e2598b5a8d6b)) (q (w 0x2a2a52ac30b14a9 0xbf45ce4a8b85c2 0x30061548c00973b 0x292261fc2e1187d) (w 0x170c48944af895e 0x29262e28b749227 0x8a256c4ad18b9 0x171425540238326))) (q (q (w 0x256e5e4895a8957 0x3152314c3fd0c51 0xb6427a4b7582fe 0x150e274854289eb) (w 0x1a4a62ac17d191d 0xb64529469389d2 0x5f60be89ae94a7 0xd1a12ac2d904a9)) (q (w 0xb8c646434785b2 0x17b62df85ec935f 0x2952609c5bb1825 0xc1c5ce4a5585fe) (w 0x300e16c8c02973b 0x17d2257c5c7095d 0x12cc5c545f58b86 0x317616c8ca49717))))) (q (q (q (q (w 0x29e25bac4eb16e9 0x17043b94a7985b2 0x32165e48c848ee7 0x27aa646cd191091) (w 0x82c0fe4c8f841e 0x1ba42558820994b 0x14cc4164cdb903a 0x346629b818899fb)) (q (w 0x23d2662c1051989 0x271c1a44d1b9476 0x1f4c238872a938f 0x24de03789369a3b) (w 0x347e2228a190c01 0x2b1a690c1690da9 0x348e418883312c6 0x1d0a518ca310df9))) (q (q (w 0x1cfa692c76302c6 0x2cc2693c75f02c6 0x3092694c2bf057a 0x28a426a4d2b8592) (w 0x120c24288d51a5b 0x58c6904d2f98f2 0x10e435f4d219462 0x102c4804d3189a2)) (q (w 0x2922205c495120e 0x43440e4d338a66 0x347c5ea4d358e76 0x266c4ad4d1f888a) (w 0x16ac2388ca89337 0x2da62d58b690b5e 0x2b3c3758cef0ea9 0xb5e4f982d69953)))) (q (q (q (w 0x2e5e26a8b9701fd 0x266a677cd1f1a11 0x1c6a0e4cb3b0392 0x7c56f4b3b9a4e) (w 0x58c39a4d0989f2 0x349e03688129a3f 0x2fa42cf85011869 0x192c18b4d3799ae)) (q (w 0x34ee03686f49a73 0x1d820f7c24303dd 0x4141594d3d80da 0x1f8467488509a7f) (w 0x11c43444ce98e82 0x256c56e81c89a83 0x1c840b786d68393 0x1b82518cd211462))) (q (q (w 0x91c1734add80da 0x350e0cf89c49a43 0x35166158c110ea5 0x129a6a3c10d1715) (w 0x1de468b44a782da 0x223c42347798a02 0x2f4a3bcc779109a 0x7d4620488f8306)) (q (w 0xd7c24889d29a2f 0x352e30e8af09a93 0x193a6a6c1d1011d 0x201a6a7c12b0242) (w 0x31426a8c7d10bfa 0x8344884c5183ee 0xef416a4911979a 0x11041d143bd8612)))))) (q (q (q (q (q (w 0xccc19b80fa9aa7 0x1d745c587509aab 0x356626c8bda9aaf 0x68a62fc3cb18bd) (w 0x12dc40341a384ce 0x2032616cc2d0ea6 0x203a6adc759096e 0x204a6aec75b096e)) (q (w 0x1c326afc75f096e 0x4926b0c6fd096e 0x20321ebc00907ae 0x12d43ad4d6380de) (w 0x12d43b14d65903a 0x12d440d4d67904a 0x12cc4074d698eb2 0x12cc4094d6b903a))) (q (q (w 0x12cc3744d6d9042 0x2d942598b0e9adf 0x18dc25b8946961f 0x1d8c25b881696cb) (w 0x18dc25a88ee9ae3 0x208425a875e9ae7 0x1e8425a87489aeb 0x1c3c25a86fc8e93)) (q (w 0x2f6448f800c9aef 0x1d844b5875e923f 0x12d44114d798eb6 0x35d46b2896b1af2) (w 0x207c25a875c9af3 0xf9c2aa84f29af7 0x15560928487069a 0x13646bec4b71029)))) (q (q (q (w 0x1a5c4b48a23129a 0x25362db85330ac2 0x35fe3ae84b71021 0x15fa6becd7d0ec1) (w 0x1a5c22c86c707b6 0x16244a68561068a 0x35fc29985b70a02 0x12d43b0494d9afa)) (q (w 0x2aec4454d819046 0xbc4179839a9117 0x2f9c29988709b07 0x14042db8839108a) (w 0x3c009864690e3 0x3c0098d729b0b 0x10bc21982d49ae7 0x1aa4277876485ab))) (q (q (w 0x246427786b08d53 0xc644ec83890d63 0x1aa41d04d878746 0x13bc278856e9b13) (w 0x362e269812489df 0x36363e884b30fa5 0x363e41284b3102d 0x2d96007801316c9)) (q (w 0x1e7e3cf84b30f41 0x7ea373cd6f0dcd 0xe1412d420b8416 0x35be26887a193c2) (w 0x12de3a584b70f71 0x11625b2c00916c9 0x1b1c2bf83db0d52 0x35c42c485a10d56))))) (q (q (q (q (w 0x10cc20f85b7058e 0xa846ad8b6513c2 0x49426784351ac2 0x35746be8d7f096e) (w 0x15fe554834c88b3 0x4942798a6d0aa9 0x357c55e896a89e7 0x133c22c841f081a)) (q (w 0x35fc6ae8d7d024a 0xf9c4fd8d5e88b3 0x11641d3857f129a 0x35745b28d5b024a) (w 0x96c2068a8e88b3 0x2536092855593c2 0xf9c279c9fb09e5 0x35c44a684cf0afe))) (q (q (w 0x2d946ad812508b2 0x27842068a7a88b3 0x2d9422c84d1129b 0x20f222cc1251ab6) (w 0x24ac438c83510e2 0x49420f89e109da 0xe9c1e383bb09a2 0x49422c890d1b16)) (q (w 0x25ae48b8d6e88b3 0x24340928d8b08b2 0x1d2c25a87ba88b3 0x248c35189d8951f) (w 0x35dc15085a10d5a 0x254c20f84350866 0x35a461681250b6e 0x11646c08589151e)))) (q (q (q (w 0x30b44458d789553 0x359426c8d750b12 0x4945548ca11b02 0x2c42445c4591af6) (w 0x1b1c43784f909c2 0x158434b869b10ce 0x14cc6b2850109b2 0x222c1d383c71aea)) (q (w 0x30b409285b71af6 0x11646c08589151e 0xbcc1ad89e089c3 0xbc42a489e08d37) (w 0x10cc34d862313b2 0x1a6c1d0488b92a6 0x2aa66168d69024a 0x12d63e984b50e99))) (q (q (w 0x13840928aa9099d 0x35ca554c4591ace 0x10bc34d89e107ae 0x13446b48c2d024a) (w 0x2aa46b384e10776 0xf5e22c8c2d024a 0x2402270c0091ae5 0xf5c1dd869b93c2)) (q (w 0x4946c58d6909c2 0x2eca1ebc459185a 0xf5c2428b651ab6 0xa843e04459824a) (w 0x10cc20781811282 0x120c26a8125086a 0x250622c812507ae 0x120c24284ef1815))))))) (q (q (q (q (q (q (w 0x11646c1812507ae 0x34dc4cf83489553 0x20f442288411072 0x302c0cd81950332) (w 0x22946c18aa91256 0x118c2db84591282 0x4942418485090e 0x24fc0c0445987ae)) (q (w 0xcf4266829b0542 0x4942418485061e 0x1ab449186889283 0x31140c082a10b3e) (w 0x14a42288365083a 0x14c42998d7f0922 0x35742c4850114e2 0xc3c6af8331114a))) (q (q (w 0x12dc5b28d7113f6 0x118c2db8d5b1afa 0xe9c2418485090e 0xf5c0928459099a) (w 0x11462808cd886cb 0x21145f388351072 0x162422844b7907a 0x36144018cd10ff6)) (q (w 0x12dc47f8009100a 0xd941e388a51256 0x494242848708c6 0xd9622c83a707ae) (w 0xd141468af50735 0x25a43638a230b02 0x16dc2d486b910ce 0x361a146c53309b2)))) (q (q (q (w 0x30b41eb8125078e 0x300a1cdc3651ad2 0x24d41cd445190fe 0x30b41eb8125078e) (w 0xe6e1b284e11ad2 0x16241a4828d15fd 0x30b41eb84630b6e 0xa362808365151e)) (q (w 0x49414689351acd 0x13846b48c2d07ae 0x3362146c3651af6 0xe9c2058d670b12) (w 0xe6c6ba8501051a 0xf5c23181251af6 0x36042708d69185a 0x235a146c3651aca))) (q (q (w 0x35a4452897d13c2 0xd940928c2d09c2 0x124428484d48737 0x35a41eb8125120e) (w 0x30b4499836509c2 0xd94146839b114a 0x6a40fa87488817 0x189c6018297096a)) (q (w 0x604150859f0d66 0x107429480bd188a 0x29c41b183990a62 0xffc6b384910b12) (w 0xe9c266813f1202 0xe6c6ba85010816 0x36044528d65051a 0x118c09285bb0b6e))))) (q (q (q (q (w 0x2a3c6b48c2d07ae 0x52146c36509c2 0x4c4fc4365981a 0xa321ccc009001e) (w 0x245c224439b8d4a 0x104c0af43d7885e 0x207a22cc28d0817 0x19ca25ac8110966)) (q (w 0x29c0ad44e1940e 0x116622c8c088b77 0xc74339c0d90839 0x63444746ad851a) (w 0x27e418d86728e93 0x10cc182828d07da 0x12cc411431b824a 0x61c3a444b3902a))) (q (q (w 0xd5e09883568ce7 0x224047821300bd 0x2264ca828c80bf 0xb9a109cc0f099d) (w 0x19d43d94749838a 0x57414646758f8a 0x219e46c828c908b 0x1a841cd892513f1)) (q (w 0x363c58789891b1a 0xe644f8828d120e 0x1364092846313fe 0x21fe6b584b50966) (w 0x133414685bb0839 0x21122ddc459024a 0x1464500484596ba 0xc6c42280d30f3e)))) (q (q (q (w 0x1b9c2dd80bd01ae 0xf441e983311ada 0x12d41468d6b10fe 0xc6e22c812513fe) (w 0x25b228cc43509a1 0x26a42688d6d083e 0x11641d381250542 0x363c4ff839913e2)) (q (w 0x1e7e28c81248dcf 0xa3406b80d913f1 0x28046b786e690ff 0x11640928d6b0f3e) (w 0xc6c1cc89f1096a 0x107c43889e08637 0x4941e383bb074e 0x134409244b588b2))) (q (q (w 0x1e7e06980fc8dcf 0x21c6095812f0c8d 0x1ab44c487df02ba 0x118c1ff885717e2) (w 0x278426c86e71202 0x213c42487ff027e 0xeec41e88550f8e 0x4941468459078e)) (q (w 0xb9c5c287a8911f 0x271c11a823f13e6 0x212c42688470de2 0x118c433888f0792) (w 0x1b9c22c8125074e 0x248c2d747a9896a 0x216429985610d32 0x1a6622c83a70b6e)))))) (q (q (q (q (q (w 0x24d61468aab02b9 0x19ee22c83a70cf5 0x2304487812f0305 0x25a6146893502ba) (w 0xe9c37c8b6719b1 0x271c3e5496d88b2 0x13644b6823f0cf6 0x140422c83a70d32)) (q (w 0x8fc2c488728d33 0x214437988530542 0x1ea428086990f8a 0x219c0c0888f0792) (w 0xffc35689691506 0x118c25b813f0b6e 0xf1c1d384b50dce 0x12de22c81250636))) (q (q (w 0x1a6614686a51269 0x136434c867b00d1 0x20d437788410586 0x12dc34d87c11072) (w 0xeec2db888f0c3a 0x49418d83c10792 0x7cc487431b88b2 0xf444f789a8896f)) (q (w 0x1f3a34cc459024a 0x162423184d91312 0x2434668891b0266 0x3c3fd876f1006) (w 0x1ea618d828d0012 0x1f7a439c40d0afd 0x1f1c23189890112 0x213c42a884909b2)))) (q (q (q (w 0x1b9a447c31b0d32 0x2fc4447887390e6 0x281c22c87a90d32 0x215a447c31b051a) (w 0xc6c44788050d32 0x1bbc03780688d33 0x20f45e483d5049a 0x1a64183830b101a)) (q (w 0x1a6622c81250b6e 0xa3450389fd0c85 0x25c44c8488f8636 0x1144670493585ce) (w 0x8d44e387c50fba 0x11641d385b7126a 0xc6a228c5890ab6 0x271c3e249698112))) (q (q (w 0x11641d384511282 0x122449a823508c6 0x223c4b481250636 0x16ec05e80d901a6) (w 0x1a6422c89ef0662 0xa340928a070f52 0x281c3d488730636 0x114618d8459051a)) (q (w 0x3643d8884511e5 0xcc437c85bb0cf6 0x49424189ef11aa 0x21343e5880508b2) (w 0x1364439828d140e 0x20144298859109a 0x1a6418d845908a2 0x27f41cd84e088a3))))) (q (q (q (q (w 0x114618d8451051a 0x15fc1f387a109e5 0x1144243890d122e 0x114618d8459024a) (w 0x4941e0861d13dd 0x12d437344e188b2 0xc6c22884e1121a 0xc6c270890d0d36)) (q (w 0x116409284510776 0x4cc06c8aaa896b 0x19ec3d3815d02be 0x1bbc598883509b2) (w 0x6643e08839107a 0xf2425a819b032a 0xa340928451078e 0x254218dc31b08b2))) (q (q (w 0x189c2f18c031542 0xa3425986890d86 0xa844ff8d8f08c6 0x2d82228c9ff1b1a) (w 0x16ec294849101b2 0xc6c1468a07114a 0x27bc4fd83310c42 0x120e092848308b2)) (q (w 0x66c0ca82ab11f9 0x2b441268490896b 0x12d4241800f05e6 0x11442448935114a) (w 0x6060c081250636 0x56c45381010cf9 0x300c2c080bd09ae 0x1aac31385e30d8e)))) (q (q (q (w 0x107c21785a10d66 0x12cc587826d0dce 0xa3409285b70542 0x28040c0831b08b2) (w 0x36344ff839913e2 0x281c352867288a3 0x103434184b48907 0xa3409286e7129a)) (q (w 0x604228831b121a 0xe6c44089f88303 0xc6c14686a1114a 0x2260c080890302) (w 0xd8c0af80d70ce5 0x4fc1ff84910d5a 0xc6c146861d09a2 0x60622c8125078e))) (q (q (w 0xeec0c0861d13c1 0x242a0c0c12508b2 0x57c1b180d701b2 0xc3427887f30a4e) (w 0xc6c14688a50302 0x49404483c10776 0x2ea044c86708b2 0x60607b80fd050e)) (q (w 0x1162143c5471699 0x224092839b9ade 0x16ec440887e881b 0x103448388a50662) (w 0x22422c828d024a 0xe661cc89f10636 0x121c48b890d0819 0xe661cc81250112)))))))) (q (q (q (q (q (q (q (w 0x57406b82b90281 0x149c294836302be 0x187448084ed09e2 0x116414684cd093a) (w 0xc6c1cc8089024a 0xa3448b839a851b 0xe6430e81250112 0x4fc54b86e6851b)) (q (w 0xa34243890d122e 0x116418d80890732 0x49643e8089824a 0xa362e285bf10ad) (w 0x1c6218dc6bd1715 0x1b437443998542 0x2246a880890bfa 0x1c4461887548737))) (q (q (w 0x3394612417582ea 0x2e2c04486bc881b 0x116606c80a288a3 0x128e18183050945) (w 0x224404831b1059 0xe0c1c489d88637 0x12ce12e89f28707 0xa5a25ac3d309a9)) (q (w 0x29ba270c29f034a 0x8340fd4395872a 0x15fe0448c6289e7 0x2a022d0cb830ebd) (w 0x33f441745b78112 0x19ee1548d208b77 0x19f6044891502b1 0x1a0e05780cf01ed)))) (q (q (q (w 0x1d7a19dc5470675 0x204a34cc751075a 0x171442746ad8b8a 0x1af62e288208d67) (w 0x1d7a361c5c71849 0x59400a46c78b8a 0x1e9e2e3882c8dcf 0x2241568ac103c2)) (q (w 0x1ec62e388188f53 0xaca3f9c5c51091 0x10cc48348099856 0x214c5168762906b) (w 0x1b7a422c8170e86 0x2f5a433c6f10352 0x334c28f4873800e 0x20ca43ec8171022))) (q (q (w 0x6a43e345bb8b76 0x224365487f9092 0x223e210883a8d97 0x2872435c08910d5) (w 0x2e243ae48a78112 0x350444686b49217 0xacc4468688922b 0x5660448158911b)) (q (w 0x1312264c0890991 0x22422644c58112 0x131e04484c6889b 0xe5a227c089089d) (w 0x22450d43978112 0x25a60448a189283 0x220a45dc0891175 0x2242de48838112))))) (q (q (q (q (w 0x1b2604486c88b7b 0x1b32367c0890d9d 0x22452946cd8112 0x25f60448a4492db) (w 0x19c21a3c089068d 0x22405946718112 0x222604488888167 0x112a4c4c0891549)) (q (w 0x224457444b8112 0x225e0448896915f 0x226a4cac08914ad 0x224545489b8112) (w 0x1aee04486ba933f 0x2b1a4e3c0891581 0x22452849f18112 0x13d604484f493f3))) (q (q (w 0x31324ffc089187d 0x2246144a018112 0x286e0448c1e9433 0x319250ec0891879) (w 0x22428d4a2d8112 0x1a2e044868a8a37 0x32023b9c0890ee5 0x22457d4a458112)) (q (w 0x88e044822294a3 0x952529c0891991 0x22463d42558112 0x29c60448cee94af) (w 0x2fda540c0891a15 0x2246914a838112 0x1cce04487329517 0x2c92547c0891a05)))) (q (q (q (w 0x2242224aa18112 0x2a960448b1a888b 0x32da526c0891499 0x2244584aa98112) (w 0x17f604485fc9163 0x1eba044c089094d 0x129e37b876100d6 0x2ca55ecc1b0f5d)) (q (w 0xe82560c06f045e 0x1f40594ac78eca 0x2bee08684f495eb 0x6440e585570aed) (w 0x2bfe03e874e8397 0x2ca587c9090edd 0x9341e386ef1ac6 0x2c6e5e484ef04ba))) (q (q (w 0x2d3257fcaff0fcd 0x30ba2b4c3cd0ad2 0x2ca4e6c159139a 0x32d435b4b2580d6) (w 0x8b611680b28d6f 0x108e21184290c89 0x57c06c80d70c85 0x321426a44299476)) (q (w 0xea423384c696c3 0x2e0e04386f696cb 0x2cc205fc0bf0bad 0x3343214b8583a6) (w 0x34c38e4b8981a2 0x2f5e214874102e2 0x9445f3c25719ed 0xaa41538b3097ef)))))) (q (q (q (q (q (w 0x16c605c2e71813 0x2f9e3a0805b17ce 0xb341648d131661 0x1c7437b874117ce) (w 0x1d840b5816d02ce 0x292c5984bd797ae 0xb3460480b517cf 0x3d401a8cf6981b)) (q (w 0xb346048c0d181f 0x5b40b386f70e82 0x30365eb815b0ec2 0x51e0a38c09181d) (w 0x24607b885f0121 0x1bdc3a082cd028d 0x30345eb816d02ce 0x30360af8760828f))) (q (q (w 0x30320a3cbd7028e 0x2f5c0a3871d02d6 0x2f5e2148760828f 0x31aa607cc8509a5) (w 0x210454eca9d13c2 0x307e0a388311006 0x1bdc38e816917ad 0x9646424c1f983e)) (q (w 0xb645bf87e09853 0x10b42708610985b 0x29c42cf856101c2 0x1e3c400884b17aa) (w 0x189c15085a50ab6 0x49435586970b7a 0x1c741d387c9185a 0x163c29f85ae885b)))) (q (q (q (w 0x1ae4286850b0b22 0xa8409284451106 0x1e3c40087c9185a 0x1354269841f08c6) (w 0x1c740a38831085a 0x135441a84d2885b 0x51c41888031082 0x235424a8ab489c3)) (q (w 0x20c4401884109c2 0x1d040b786f7028e 0x10b442c871d183e 0x16cc2bb442d8b8a) (w 0x2360468b3089c3 0x32644f984d51852 0x10b442a825d07aa 0x307c3a0816f0dee))) (q (q (w 0x51c41888030e3a 0x1ebc1d08c1a885b 0xe242b9825d049a 0x13542698a290a12) (w 0x20c45ce88031082 0x2e5a1c4c42d028e 0x2af2068c0f901a2 0x344604820d115a)) (q (w 0x1d040b287611802 0x10e426887ab0812 0xf544fd83c70dee 0x200c4208b9d0712) (w 0x34621681471062 0x6840be82bf0fc1 0x21442ee87af034e 0x67c1678859133a))))) (q (q (q (q (w 0x49431386b9052e 0x134423188bb0b7a 0x2f45c480ef007e 0x18243e485c502be) (w 0x20c4400883f0536 0x34442a842d028e 0x1e321c4ca090406 0x17fc0c445dd825e)) (q (w 0x20c14b8177053e 0x1ebc12f81d918aa 0x98c3c78801107e 0x97e09286b882ef) (w 0xa7c30182070b5e 0x874119819f052e 0xad4159826302ee 0x1e3c41f86270bc6))) (q (q (w 0x2f40a780dd028e 0x171401f8c2d0f92 0x2e2442c80d110aa 0x11c42de8517085a) (w 0x1d0447e88230326 0x40408f80530262 0xb9c2ee87e102ba 0x30240668401185a)) (q (w 0x34442a85c50712 0x5de2168b8910b2 0xe9c35c8ab109a5 0x21443b98533024a) (w 0xb9c11a885902ee 0x51c41883891812 0x21542e2842d185a 0x95c55e417781a2)))) (q (q (q (w 0x24141658b31166a 0xb9c401884102ee 0x51c41883891812 0x3360af842d019a) (w 0x5de26983bb1835 0x3d40b287410296 0x73437b8a290f5e 0x210412b8c01048e)) (q (w 0x3343b0842d1006 0x52e0a3883105ce 0x2cc4144843501f1 0x20c417382110296) (w 0x31e20a5c42d028e 0x1d040b286f70122 0x3cc1728217059a 0x20c4401884101e2))) (q (q (w 0x30240668761028e 0x162048c42d0296 0xbc321866718b2 0x4f407b80ab0d9e) (w 0x27bc20483ff1046 0x59437b83d311aa 0xb343f082770e82 0x210415f8217041a)) (q (w 0x135423187611006 0x30242e2809109a2 0x20c40a58609054e 0x34442a842d028e) (w 0x32cc3d74059819a 0x3343b0824304a2 0x2e0a048c42d1812 0x85c166874102ca))))))) (q (q (q (q (q (q (w 0x10b460480ed0122 0x16602c80cd0ec2 0x2054296853d1451 0x16f42f18ce900fa) (w 0x95c3d78d2905c6 0x59437b8b2f0b8a 0x10b440188410e82 0x3343b080d110aa)) (q (w 0x51c418805905ce 0x1ebc24d81768123 0x2cc460082471452 0x8440488c6d0592) (w 0x200c420805905ce 0x16621681471062 0x57a048c43b0969 0x7844b640cd9712))) (q (q (w 0x3c618f841c81a3 0x3ce09a80a506d1 0x51e0f98949123d 0x21ca0a5c37d06cd) (w 0x14410d4177919a 0x2ca028c3a10116 0x199c5c5408b8466 0x86e10382b4842f)) (q (w 0x13421c4c8d509a5 0x9b414c442d893a 0x17fe25a8a5e8bbb 0x297a05dc0bb01ed) (w 0x15c54440f791ca 0x1240d146098016 0x227c3fd41a38136 0x3c00980148f1b)))) (q (q (q (w 0x22b647682b4913f 0x1f4a476c10112f9 0x2d32399c733139a 0x1a5a4e6c52706f6) (w 0x2a262b38a5f824a 0x16aa058c0b101fd 0x160c364425f84be 0x267e083899e8b07)) (q (w 0x15ca478c8f10899 0x14c45104ab18796 0x2af65438be2956b 0x34c22efc5df0d99) (w 0x131259acb9d0f56 0xce405d4b8388d2 0x1a7c36640bb860a 0x14cc2e0825e8673))) (q (q (w 0x307e2348b3897c7 0x241a614c3b7098d 0x1132617cc790122 0x15ac1174c3188d6) (w 0x30f632b86ce8ad7 0x113261fc2a11105 0xd2c2ef4c458202 0x313623485b68bbf)) (q (w 0x316616c8b7f0f65 0x2641f880450c75 0x199c529844b149e 0x4144be86cf0032) (w 0x112e2db89410652 0x26c231dc36f06a5 0xad4021801903ba 0xb6436488eb12fa))))) (q (q (q (q (w 0x318e086844c9363 0x31962e1847b0b6d 0x243a618c10d1861 0x2d740af4c6b83ae) (w 0x2d76460891b02ba 0x574319c6a50c65 0x32062e6872898f7 0x1aea5aec6a516b9)) (q (w 0xf444f74ca18b12 0xe8c1998508996f 0x10cc1eb45098742 0xce619c852287af) (w 0x155a664c50909a5 0x16f22d9c2190b66 0x31c40594a6b94d6 0xce433f81e109f2))) (q (q (w 0x20bc4af88690d96 0xb6441584d912b6 0x334e1678b9299a3 0x78434581a30569) (w 0x13e40cf822b0f46 0x1b3443488eb112a 0x334426c882f0d92 0x644669882b12b6)) (q (w 0x20b441387eb0406 0x83410c82d90422 0x68c15f87d48347 0x9b44b641a39062) (w 0x84615086d28407 0xbac177851d0ff1 0x1fae66488d68457 0x328a434c2e117bd)))) (q (q (q (w 0x30c2fe4ca386be 0xd044d54cc985b2 0x11221a0c0f501f2 0x32124d5c4390876) (w 0x151c3c64c8590be 0x1d7c58c86d68f1b 0x253e4a7882a99a3 0x1d7c3b185a10ac5)) (q (w 0x2ea61c08ba88b43 0x1e8a5c8cb910ea9 0xb642fe47278e4e 0x25e43bc8c8c8bfb) (w 0x1de636686cb0d3a 0x1f523d1c25105cd 0x1ea63d48cd38b8e 0x2bc266cc24b05cd))) (q (q (w 0x57c0508029177e 0x2f7c1d2861d02ba 0x33be1e288f699c3 0x57c02a802711ed) (w 0x50267bc2d902ba 0x23241af815d0592 0x2f6467b823300ae 0x232646082d90fb2)) (q (w 0x15c11882d919dd 0x2dfc46088c9045e 0x23266258bdf19c2 0xb7c4648b7f0f31) (w 0xb7616e8c5905b2 0x335a3ccc8ab0749 0x179426948ab8b8a 0x23262df87948bcb)))))) (q (q (q (q (q (w 0x312e1e384ef0fd5 0x1baa66bc5bf10b1 0x17944804ce18b8e 0xb9a2f2c3c709de) (w 0xaf44644cef849a 0x33f61e384ee99ef 0x2b625a8cca716a1 0x1342653c30507ce)) (q (w 0x13c464745558aaa 0x340e1ed8b54991f 0x353a52ac30914a9 0x7c45934d0b825e) (w 0x2a862e18aa09a27 0x22e2690c48f058d 0x172461448b985be 0x2e0e2e18b829853))) (q (q (w 0x3212079c00b01e5 0xb0c67b4c859792 0xc361868ca699ef 0x2a3a4ecc4ef13b1) (w 0xf1c44542e385c6 0xb86170867c9117 0x72a1c1c3030705 0x67443941cb83a6)) (q (w 0x180e0bd86028cfb 0x2ea304c0550c11 0x170454140bb867a 0x21ce2e18a4c8b83) (w 0x3c2458c5c51161 0x16fc5b440f181a6 0x29c61468a70949b 0x112a3bcc5c70ef1)))) (q (q (q (w 0x1714540444b85b2 0xc2e18583829503 0x328a1c1c5bf1941 0x17245544a83801e) (w 0xef617f83bc951f 0x1e822b4c3c70ad1 0xa9c00347a1899a 0x43439a4aa98552)) (q (w 0x32860d18c2496d3 0x1bd2288c5110aed 0x10141a64ca38b8a 0x245c35f83cd07fa) (w 0x1dda1a6c60d121a 0x16fc37c43cd821a 0x33d40368b36994f 0x34de2df87e29a47))) (q (q (w 0x1f7a6a7c5c50e7d 0x2c5c4e34d518b8a 0xeb42998670938f 0x33cc68f87108ce3) (w 0x15662ac8b4c9a3f 0x27342b981cf0add 0x1d8a0e7c37f0a92 0x1bf43a987550dba)) (q (w 0xa8406188ba86ff 0x2114412456f8e22 0x1ef42b787548dbb 0x201c08b87d08adf) (w 0x2e442db48458ea2 0xfc41764d5b97c2 0x112e235844a85db 0x30fa0e7c1cf050d))))) (q (q (q (q (w 0x1d526aec5c70856 0x33c0554d5b9ab6 0x357e18e8a328157 0x159c2b183ad110d) (w 0x358e1648ca89ac3 0x323e2938c8f0a5d 0x133a6b2c3c717f5 0x21626b3c9d90866)) (q (w 0x6a40454bf397e6 0xe43c8408b833e 0x100c42f832c8073 0x35a61d687de865b) (w 0x131426483ab1179 0x11c10286029ad7 0x354a102c2b30562 0x26f43b043198632))) (q (q (w 0x1d8c5ef875d17c6 0x230c5a446038ebe 0x7140e98b870c06 0xafc1258cd9166e) (w 0xb0c156821d057a 0x230e05e88ba8c07 0x24526b6c5950745 0x2f7c4f8491584da)) (q (w 0x1d84483876308c6 0x2cda5efc7590e9e 0x193a6b7cb9f150e 0x4c3a786e78dce) (w 0x1ce26b8c009001e 0x24143ac86ef02ca 0x21026b9ca311ae2 0x22642e287d914ae)))) (q (q (q (w 0x206c41e81070586 0x6540cc87590e72 0x35d6243849d0336 0xb3c125867b1349) (w 0x23546a64d778596 0xb2c6bb870b08a6 0x12541258cd9059e 0x2eca6bbcd7502c6)) (q (w 0x35ee3978d7991aa 0x126424a849d1aee 0x12546bc4d779aea 0x35d46bb84990e9e) (w 0x33d40b28cd49aeb 0xb3c33d82cb166e 0x35d624e8d751462 0xaa45148039120d))) (q (q (w 0x125424e8193032a 0x35cc36d40398932 0x2ca20c9cd75093a 0x348c5794b298a66) (w 0x41c615872a9a47 0x1ce439789069857 0x1f3c4834d73893a 0x30ac3e94d758fb2)) (q (w 0x2a6c0ce4c119822 0x95c01b808e9857 0x35de0f08254806f 0x17de2fb88eb12a1) (w 0x2782665cccb0f75 0x342427b4d7994aa 0x1bec15087289a13 0xdbc1bb851c9afb))))))))) (q (q (q (q (q (q (q (q (w 0x6fc0dc84f886df 0x36062e186ba9aff 0x360e3ee84d90fb5 0x22e25b8cb710f89) (w 0x87c1164d8583c2 0x2294297421f846a 0x362e3d584d29b0f 0x151e2a38aa3050d)) (q (w 0x2a8e4fc8c5504a9 0x2472261c4ff0985 0xcfc46b46a98d52 0x2e02289c5130a2a) (w 0x34cc4284d8d937a 0x28ca699c84b10b2 0x2844aa4d8f8052 0xfcc1f24d91814a))) (q (q (w 0x28d4333844f089a 0xb742e48a530d9e 0xfce00184b687cb 0x324a2e4cc5717e9) (w 0x9f46494d938c7e 0x16ac29985410f12 0x16740df850b0cde 0x1cb439187371136)) (q (w 0x1ae435584730b12 0x17143658979024a 0x150462b87289927 0x324c21388bd0b56) (w 0x1c8c39b81250d72 0x315e2c485c50e5a 0x25e45738be309b5 0x4943558bf50d96)))) (q (q (q (w 0x19bc49386770cb6 0x11dc62b8969084e 0x1cb439b855108e6 0x1cd42c485a50b8a) (w 0x118c28c455193e2 0x1cea32dc9f10aa2 0x171409286ab17ea 0x196e32d8d7d0b12)) (q (w 0x1cb62698c7709a1 0x78445c8c9518a5 0x8e411e8c9e8e6f 0x1d7a39bcc490e6e) (w 0x22125fac763115e 0x420a3c14703e6 0x23da0f9c2c9059a 0xb64352890f03ee))) (q (q (w 0x8c43a481b498a7 0x22946204c578496 0x31060fa89a7049a 0x304c5bf88c118a5) (w 0x1e142264c5397c2 0x1a5c33082c91a3a 0x2a7c37083b11342 0x8d412382430496)) (q (w 0x304c5f0843f05ce 0xb6462987dd0696 0x33bc3ef466185ba 0x198616c8c130cc2) (w 0x1986330890317c1 0x2f6c3c3490396fe 0x2692629c17b02fe 0xb9c4f982bf03a6))))) (q (q (q (q (w 0x170c6264bc99792 0x2eca63bc903189b 0x190a649c9a9196e 0x57c0ae80d9025e) (w 0x2fcc2284c9f8d42 0x17b2228c82319ae 0xf1c3f54a5f94be 0x2fba677c8410fd7)) (q (w 0x1a7411a856517ee 0x30b4299838d0d9a 0x24bc0e2822c97ef 0xb0416687e11662) (w 0x75c5fb89f305ce 0x1b3434f85330bbe 0x335c42c8855185a 0x1dcc2858ae2845b))) (q (q (w 0xe9c20f85a30b22 0x290426984d10dee 0x118c237846d036e 0xb344ce8be31662) (w 0x1e3c4f982e70536 0x1b24491883f1002 0x335c61686cb10de 0x8d4699446d90b2)) (q (w 0x145c116881508da 0x335c61686cd0d3a 0x7745ba422d90aa 0x11fc1b886690a42) (w 0x1f841fd85010a16 0x26740de82c117c6 0x134c1d38773115e 0x248c11688230912)))) (q (q (q (w 0x30b436686c90d3e 0x12e40a1883f1002 0x216442a853319ae 0x8b64528d168287) (w 0xdc613c812b1525 0xdc21fdcc2d1841 0x6a44254371857a 0x11b63e48c2d14a2)) (q (w 0x2f9a1b8c371094d 0xb045b9446f857e 0xafc598825703a2 0x2c13a837108de) (w 0x30b42de42758802 0x100612b8c1a86e3 0xafc6048a4b1a51 0x11be3d7806b0dee))) (q (q (w 0x1d840ae812f0199 0xb043a040cd88de 0x16f445a899f08df 0x327c3b087c9185a) (w 0x11fe41180cd0e3a 0x16ba253cc2d11d9 0x14cc3048923160e 0xaf4428898f0d92)) (q (w 0xb0c42c84a71786 0x200c42085c508fe 0x30c42a8275185a 0x1f402c88150f92) (w 0x1c743d78c9f0ec2 0x289404744a7819a 0x13522d1c3a305ce 0x10ac38e45df8a12)))))) (q (q (q (q (q (w 0x2502476c8310c13 0xb0c42c499f985a 0x23b44cf847b144b 0x23b606680591062) (w 0x2a446948485006d 0x1d0447683d509a6 0x11fc25388030582 0xfea01bc7af1836)) (q (w 0x334418805908f6 0xb0c42c82c10e82 0xf1c562898e87f7 0xaec1fd80371aca) (w 0xde23f84a704ea 0x56413ac8b506e1 0x58c61687c90186 0x33438e81330ec2))) (q (q (w 0x40423f82c10e82 0xb0c66b4037806e 0x179201bc037019b 0x171c4188cd71006) (w 0x14c4231825a87f7 0x306a23fc77715f6 0x11fc07b448584ba 0x200c420834b03c2)) (q (w 0x1d0408683fb102a 0x171c4188cd705a2 0x21421fdc8230fc2 0x335c3d783fb1a02) (w 0x171442a43fb806e 0x321a1fdc3fb08ff 0x5f42ea821b0cee 0x574080896d04d6)))) (q (q (q (w 0x68403580630ec2 0x1e3c5288d85034e 0x7843e4883f1002 0x1a7c1b885e30c32) (w 0x5f20d3cc2d0d9a 0x1a2c6bb811900ce 0x20040d3823b046e 0x326210dc7c9107e)) (q (w 0x50c59883d50396 0x4343a082d1059a 0x145c4f982e71aee 0x212a0a1c21b0dee) (w 0x1f240a182351b0a 0xdc430c87e11046 0x1ebc2148c388287 0xa5c00c8a348397))) (q (q (w 0x2a8c135804b06e6 0x26242d7829b04aa 0x21645f988fd0d6a 0x1f2441f88010f1e) (w 0x1f843a0810d0286 0x16f42f186271046 0x12e61686c91246 0x65c0258c690d35)) (q (w 0x2144401884119de 0xdc0e587af0286 0x3242025c38d07f6 0x2004173829b1546) (w 0x1d0408687c9107e 0x16f431388230fc2 0x82c0254143985a 0xdc1fd8c390286))))) (q (q (q (q (w 0x1ebc60d81cb0f5e 0x5f414f82968097 0x9544fc8aa303b2 0x30b43e485bd0c4e) (w 0x1ec03a8801107e 0x1f843a0810d14fa 0x2f5a03accb11046 0x290203ac07500fa)) (q (w 0x1ee1e4852d0a12 0x21040258075102a 0x12e1fd80370f5e 0xb3451a8c310e81) (w 0x1e3c1738c091aee 0x1d661686cf0cce 0x9746c283e510a9 0x432e87c9046a))) (q (q (w 0x212c03a88010f1e 0x6403880c70e3a 0x25f46648a530c32 0x1f2461680590b7a) (w 0x20c41fd87af022e 0xdc3f087610096 0x1ebc3b08cb31046 0x11ac16887408003)) (q (w 0x10ac34a894110b2 0x236438e8059185a 0x20c41fd80011046 0xe4452240018096) (w 0x10a43a0846b1312 0x1f4000407580b2 0x1d43b041438f5e 0x12c41880010286)))) (q (q (q (w 0x1f843d7882307f6 0x10045984001806e 0xb3c60482e70596 0x11ec2e687408097) (w 0x43d7804b10b2 0xe342db88890c12 0x12e61685c700b2 0x23412e8d4d05cd)) (q (w 0x341c42a825d13e6 0xe3402583a7075a 0x34c2025c7af1962 0x306a03acb9d13de) (w 0xe3428c89ef0122 0x2dca046c8411006 0x15520a1c2e703a2 0x72e4018841090e))) (q (q (w 0x297c11a85cd1269 0x107c61f85910b1e 0x1e3c26984d1074e 0x1f43b088591002) (w 0x1f2461681cb19ae 0x12c418808d0e3a 0x21543d780370002 0x70407182968417)) (q (w 0x18443c481a1088a 0x8d42d685910b1e 0x122419089350b5e 0x2154105846313de) (w 0x189c42c88010f1e 0x335c36489230b7a 0x21044018c2d0396 0x23438e87c90542))))))) (q (q (q (q (q (q (w 0xdc000804b1062 0x121449a40e38f5e 0x306a0d0c1cb0912 0x23407181a11932) (w 0x41c6804b1062 0x3452025c7af006e 0x38e452808d9506 0x12c40a80371082)) (q (w 0x17140d341a18002 0x70642887e1047e 0x171c3f081e108d9 0xac20e5c8511062) (w 0x8dc033806302fa 0x1b2447581cb0476 0x20fc40088310b8e 0x21440f087c9185a))) (q (q (w 0x8d40d340638fc2 0x17942698c8519ae 0x215403183c709aa 0x21443f088030382) (w 0x205401b87af0342 0x23ac15a40638096 0x17140ae86c90202 0x215442881e1185a)) (q (w 0x2164515873680cf 0x414087874105a2 0x25f430b869f11d6 0x30c2e286cd0d92) (w 0x1e3c42a80670ec2 0x1f24616883f1002 0x69e42881e100b2 0x20c466b84871481)))) (q (q (q (w 0xb245c241c18b8e 0xb340d38c8915de 0x27fc08087411786 0x30b4401884102b2) (w 0x168a0d3c0590f92 0x68403383cb04ba 0x205401b87e10f5e 0x18c37b80dd0096)) (q (w 0x30c13a81a680cf 0x1bdc0e080670ec2 0x1f843e487af00c6 0x12c40a8001006e) (w 0x2f46748c0c80cf 0xa6c6048297059a 0x6a445c823505ce 0x186431385e31096))) (q (q (w 0x38c428837103c2 0x1ebc61688410382 0x205401b87e10f92 0x19c38e80010096) (w 0x403186f68003 0xde5b084d28003 0x4444be8099089d 0x289a025c6cf0cce)) (q (w 0xc4874063868a 0x1a84321406783ee 0x21040a3409981b2 0x26409780e38002) (w 0xc25b80008133 0x8cc0e18d28828f 0x5320d0c001045e 0xe841b5837d0702))))) (q (q (q (q (w 0x41c3a084b1074e 0x171c616897d1046 0xbb436841a780b2 0xca40d3881516ca) (w 0x208c258869508d2 0x4943368851107e 0x69e02c85c7185a 0x175c32c80650771)) (q (w 0x14e41fc86450c0a 0x14842d6899d0652 0x118c1a289410b6e 0x3cc4f3838d030a) (w 0x20fc400878f034e 0x75c42888031082 0x29405080930342 0x1ae40a38643013e))) (q (q (w 0x104366869f024a 0x2643b080bd12fa 0x289402c85c7185a 0x2ce412788548127) (w 0xe9c4e488151a0e 0x19b402c80010b6e 0x27e61685c7024a 0x13741d5831316b5)) (q (w 0x172c33b8339124e 0x4542328447102a 0x208c519811108ce 0x214441f88010f1e) (w 0x30b42e386cf0cae 0x14cc1268854822b 0x117c42c83450a42 0x10423181150586)))) (q (q (q (w 0x25f404f869f0202 0x5c0148aaf0d9a 0x2f40008c2d0126 0x6840eb88510b8e) (w 0x16404c8761028e 0x28c05086908127 0x24c5bd80998c86 0x24e0008803028e)) (q (w 0x45bd88030131 0x18b204fc0e30133 0x26604c809f114a 0x56404fc10708dd) (w 0x28e61686cf0bc2 0x28c071c8bf0ec1 0x2f402c80f31046 0x51c32180cd0132))) (q (q (w 0xcd448c88548147 0x27bc42c83a3133a 0x2854231848711fe 0x56404f882308ba) (w 0x178435c88bf0ec2 0x30b442086cf024a 0x26442880bd00b2 0x190c05080cd014a)) (q (w 0x24c4188803028e 0x28cc40a409f8146 0xb0c080813308a2 0x21446168a4302ba) (w 0x2dca051c0290006 0x1bdc59782c1057e 0x268442c40a58002 0xf1c161823510aa)))))) (q (q (q (q (q (w 0x20544e48aaf074e 0x30b4092869700da 0x28c3b088510002 0xc01080a50132) (w 0x3340498831013e 0x75c1c885208127 0x264597822e8133 0x287434f80010762)) (q (w 0x216429980930fc2 0x2f545944099902a 0x27e4288a1d0d3a 0x1f8442c88510132) (w 0x143433c40998126 0x8bc11a85631492 0x148451181d703ba 0x20fc3c783a1068a))) (q (q (w 0x232c50e869f0d3a 0x30b409286b90a66 0x27a051c00110b2 0x214404c80a3074e) (w 0x26604987e110b2 0x8c40cf8c8b0f91 0x2f46168565046a 0x270c3e4409f8002)) (q (w 0x17f43b08b890e3a 0x67c3218d911046 0x2abc117823103ee 0x28e00080bd185a) (w 0x4fc41884730b6d 0x27c2b3878907de 0x2104400878f074e 0x30b42de86271006)))) (q (q (q (w 0x17f40718642813f 0x27241d0882306c6 0x2f6413d809f158a 0x16442080a3046a) (w 0x216450e869d017a 0x24c3f085bd0c4e 0x2660008099185a 0x1c7204fc425187d)) (q (w 0x1e24308809f11b2 0x1d842b2850d0a16 0x1b41d88b1904f6 0x20043c78b2f17b2) (w 0x30b442c80011082 0x67c645409f8f92 0x2f43e4809f0462 0x189c42c8a1d0d3a))) (q (q (w 0x30b404987e10b7a 0x30b464540938002 0x8c40cf87c9017a 0x16f43138093046a) (w 0x26440a8001185a 0x2661d68c648127 0x2cc204fc2d70001 0x23745ac82cf1746)) (q (w 0x210419d80011242 0x2f542b340a39006 0x2cbc1268b02814b 0x251442540cd8002) (w 0x2fe05f842281c7 0x16d432285870b91 0x1f2429885370a6a 0x1e3c5ea84270ac2))))) (q (q (q (q (w 0x1b2c437883f1002 0xfdc23181250d2e 0x171c61688890b6e 0x3ce428884b00b2) (w 0x216408acbd5115d 0x3ce616885101e6 0x1e220a3c55f0b55 0x1f243f081e904c6)) (q (w 0x1e3c2b28541045a 0x1a5c000821d1002 0x30b436488eb024a 0x68642c85170ab6) (w 0x1ae40d08597028d 0x3cc44483f7024a 0x16dc400866f0c26 0x20fc2e38059185a))) (q (q (w 0x98c0f4414790b2 0x87411687c90fc2 0x1b2447585170002 0x2a142ec41a1985a) (w 0x159c10485a70342 0x22f430981470ac2 0x20fc400878f0cde 0x49434b86cb10de)) (q (w 0x171c02c8c2d0b6e 0x109c42c80f30ab6 0x171c02c8c2d1112 0x2004287884a828f) (w 0x30b40928697107e 0x51c21385a50a2e 0x22242db83f701e6 0x3ce02c85c7185a)))) (q (q (q (w 0x22242158c0b0e39 0x91402c85c7185a 0x3ce07988550002 0x10ac38e82cd1815) (w 0x3cc42c8c650e82 0x171c02c8c2d1112 0x934052885480b3 0x30b409286970002)) (q (w 0x16602c82350b8e 0xe8c0cf831101c5 0x41d688150462 0x86459840e3874e) (w 0xeb442a857313e6 0x1641d380cd102a 0xeb442a85751746 0x3341d38001102a))) (q (q (w 0x38c42a40f380b2 0x8c41d185950aea 0x171c365867f0002 0x16406683a7185a) (w 0x35b4118405981e6 0xb2c42c40cd8aea 0x90c42a8b310ee6 0x30b411a824d048e)) (q (w 0x38e1d388510002 0x27cc1678b451661 0x224a079c00105ce 0x107c2228a7109fe) (w 0x335c173829b185a 0x15c45e4809e828f 0x1eac2d9899d10aa 0x1ae40a384d108c6)))))))) (q (q (q (q (q (q (q (w 0x3cc42c8cd7024a 0x461688031082 0x38c42880591062 0x20c44018c0e81c7) (w 0x38c000824d00b2 0x133c483855681e7 0x15cc117820f01e6 0x44018841049a)) (q (w 0x3ce07180591062 0x335c09286b91339 0x2104231890710b2 0x1644188c2d1006) (w 0x134c079885510a2 0x38e02c883101c6 0xc0c1268b510391 0x326c54040f3860a))) (q (q (w 0x1644188c2d0542 0x407988551096 0x38c1818d2d0e3a 0x210440180591062) (w 0x51c1d38114828f 0x210442c80f310aa 0x16441880011006 0x3ce61680e310a2)) (q (w 0x2e2c368810905d9 0x118c2438823156e 0x14d4168874115aa 0x20545ea85610a62) (w 0xe9c1e883c110aa 0x214402c8831107e 0x49434b80e30642 0x3cc61686cf0cce)))) (q (q (q (w 0x20c41818bb281e7 0x3cc420880300b2 0x9344b040f381c6 0x13542e288550213) (w 0x45602c88310002 0x4540a3c3d108fd 0x16441880e301e6 0x1640a3883081c7)) (q (w 0x24c22a815a81e7 0x16441884870922 0x2d3208ac855114a 0x1a5c2b081478a62) (w 0x30b42808115024a 0xe9c18188a51096 0x3cc1e083d110aa 0x34f402c88311416))) (q (q (w 0xf4c37b83c1102a 0x3ce07180591062 0x164418810911c9 0xa8454041098002) (w 0x34b426a871d083e 0xc0c079810910aa 0x20c461688031082 0x27a079c84b00b2)) (q (w 0x1eac2b38d17046a 0x135426883a7120e 0x445288031082 0x38c02c88310ab6) (w 0x49420f869701e6 0x30b42e285011502 0x1eac4d4409f9096 0x21046058bdd126a))))) (q (q (q (q (w 0x20c446680f31006 0x412680e300b2 0x2d6405185688213 0x229402c8831192e) (w 0x21540848001049a 0x2fba04fc0e3013e 0x1a7421c80a514ee 0x21640498a1d01f2)) (q (w 0xb2c14487e10b8a 0x90c5988d2910aa 0xb9c33d8235049a 0xa6c150871d19b2) (w 0x20c400088031082 0x27c07980e300b2 0xc0c2a789d88003 0x600087c880b3))) (q (q (w 0x18f413483df0b09 0x1a4c346868f0b96 0x8240de855f0a8a 0x29441938045003a) (w 0x26dc36688951782 0x136419c83730d92 0x1c2c53a89e08127 0x29ba04fc70d0e2a)) (q (w 0x17143668895073e 0x1c2c386813f05ba 0x97a051c42f0e2a 0x1c7c29885890b7e) (w 0x29638a83bd13b2 0x67c191821f07d1 0xce427c8a6f03ae 0xd1434b88951a12)))) (q (q (q (w 0x28c09286cd0b16 0x1c6c2e285011136 0x1c5c00084d9014a 0xdb4219841f0e26) (w 0x1c3409f82dd13c2 0x1c6421787150e16 0x1c2c386813f013e 0x2c7a04fc42f0e2a)) (q (w 0x2f84383870f0266 0x162444d82d91206 0x1c5400084490e3e 0x2784219841f0e16) (w 0x1c5c21787150e16 0xc2c2a48d668147 0x2784051871b13f6 0x28e21787150e16))) (q (q (w 0x2f8a052c06f0e05 0xb0c38f40e38b12 0x107c602889b0b12 0x3ce38b80010e36) (w 0x176429b81dd0a3d 0x1a7c53783130c8a 0x19fc1408d7f0b16 0x1b2c222889b0d9a)) (q (w 0x1364079870705b2 0x1c6c2e285010002 0x107c38987090dfe 0x1c5438589e106da) (w 0x1c5c04f80a30e32 0x9b413382a481e7 0x25e45708d7f0b02 0x49436586b90cfe)))))) (q (q (q (q (q (w 0x1c7c2df89690b12 0x1bfc00084d900b2 0x16616c87170e26 0x1c1a084c29d0e49) (w 0x3cc21789fb00b2 0x1c2c4f080a30e32 0xb5202cc41f0e2a 0x1c2c21780f313f6)) (q (w 0x93405240a38e2a 0x2943518576814b 0x167457784ff0da6 0x220c35586b90536) (w 0x27c20f8b7f024a 0x1c2c21780f313f6 0x1c7c2df80590e2a 0x162400040598146))) (q (q (w 0x28c38f8059013f 0x28e5778b6a80b3 0x155c4ec83050631 0x28c3868953078e) (w 0x16438587150e06 0x224a051c29b057e 0x93415e89a51746 0x28e38a82bf0146)) (q (w 0xaf42d58ab508a5 0x28c2cf84ff057e 0x301409286ab0d72 0x28e38f809f0b7e) (w 0x1aec23188c7099d 0x45f585890a62 0x16fc02c81f5114a 0x2daa052cc050e3e)))) (q (q (q (w 0x222c267870d07aa 0x2732079c0590e2a 0x8d42b98cb7078e 0x14c429481d71172) (w 0x1ae407984630b52 0x22942de81250c32 0x1c7c2df870b0e2a 0x2943818705180a)) (q (w 0x1c5c051871f013e 0x1ae44bb84d08147 0x1c7c2df8059024a 0x27c051870705b2) (w 0x30f45ad409f8e3e 0x1c2c38a80f68147 0x204fc059013e 0x241c38f80a593e2))) (q (q (w 0x1c5425a84d108c6 0x3ce60280590e16 0x345c381823f1161 0x170438c8717114a) (w 0x1c7c38d80010b12 0x13442318c05013e 0x3cc36984d5074e 0x1c7a079c2c300b2)) (q (w 0x27bc483870f122a 0xc144ef86fb09a2 0x1c1402c870b0e2a 0x2ca08ac0f30e0e) (w 0x8fc15881c50452 0xb9c4f986d30556 0x1c2c38a811511aa 0x30142de85e304da))))) (q (q (q (q (w 0x1a5c2b382350e0a 0x3cc38380010afe 0x171438b83a70a02 0x16426a809f0e36) (w 0x2bf460c82b080b3 0x3ce16984a2813f 0x4560f0834b09e9 0x6862328467124d)) (q (w 0x28ec352811d0e01 0x98c1358736834f 0x1a2c30c869f04da 0x160a0dec5bd0d9a) (w 0x7061368203154e 0x9b452b81511175 0x301414d80010387 0xb0438381a70dfa))) (q (q (w 0x114c12b82e70e0a 0x1c7c2e182cd0592 0x5d20e4c71105a2 0x1c020e4c1c90b9a) (w 0x33cc4fe86a5140e 0x3420e4c7110392 0x274438c87030b8e 0x413688a50c5a)) (q (w 0x4040af87050e22 0x574097870700a6 0x33cc46086a50e02 0xbcc5bc41cb8e22) (w 0x171c38841e985ee 0x86612b8a688417 0x25f210dc5c70991 0x26a210fccad198a)))) (q (q (q (w 0x1fec114c0f7106a 0x8b62e3882d1072 0x179407b84870699 0x8b6116884e846f) (w 0x8b611685bf10a5 0x8b6116855b0d65 0x305211dc21d0f51 0x17943e884d307aa)) (q (w 0x97427042438f9e 0x241c266833f182a 0x179407b87d10486 0x7843ec87cf1aa2) (w 0x2012121c2c3045a 0x65446442458b7e 0x16fc49b424f8336 0x205a12fc55b194e))) (q (q (w 0x9a603782638b7e 0x9ae12c898305cd 0x33da13ac06f194d 0xafc121826b057e) (w 0x90c69b8243051a 0x2e4a116c22d03c2 0x8b6116823b0586 0xea11dc5c50f8d)) (q (w 0x107407d8d55004a 0x90e061805881f7 0x2a1c4f982db1191 0xaac4b8898284d7) (w 0x9ae173826b050a 0x9d6135825d04e9 0x9d4131c7eb04c5 0x2e4c1358253049e))))))) (q (q (w 0xbcc31187e684d7 0x20d407b827585e2 0x24e4277826b04ea 0x9d4114428184d6) (w 0x9d61358281122e 0xac2140c5f702b1 0x41368bc11382 0xb0c4ab8b0919a6)) (w 0x152c93d09fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,815243352043864208),(22,932336392398241927),(27,1085491219214647472),(28,9335065932722246852761),(30,128103306305670),(37,38688983868390008162607123),(40,71636529590043332133920904),(44,15100739608),(46,66498447057536491931697290),(47,7674764354758795935880),(49,12766061198457352970266),(51,15772016779),(52,8301953677456122576942),(58,8892357587952800907417),(61,125359426756753),(68,12987016787981636984849),(69,765668565663014951),(70,71032804635591001771557038),(72,123708548259985),(73,95792299224248597953014906984616354941461959855620130),(76,37783101264010418793480221),(79,6369444191570174390305752890138674),(81,38689574240771459292643390),(82,8389361726),(83,14832787611),(85,7748434236364347834515),(88,7969952807728494829704),(89,11677450286),(92,66498742214450520209424524),(93,63173790476715710720688274),(95,136129065463146919049809389030130734678022),(101,14462490561363849658374),(102,1085481873298555055),(104,4722848400468722704410),(113,563013182924087358),(120,65289742819552418518474886),(121,8265136760399785795741),(123,9335137994166656237762),(125,534853572365972554773314044048),(132,2129908049421764597126422304489506),(138,32342160285471893740707866),(141,1825580289944514897476308764278790),(142,10671595667),(146,27717009470),(157,981871590655615111),(158,981886983952629915),(159,8412728724089973891266),(161,6494028626000872611978),(163,8670987648019868516461),(165,995415378242396298),(172,10551816850933027127318),(186,1008893188151312417),(187,72846451628423431014703272),(190,2028404386284037923462673126735878),(192,65289816381322892860866696),(193,873792345753075846),(194,8412701699742960730266),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(201,76473413541212098682552353),(203,1080963428250927248),(206,107214464712872),(208,117269494288334069109948482),(209,128657894252640),(211,87421711745048),(215,10847144907794660253702),(216,96768768680071),(217,11678318759),(218,11275657350),(222,1427417852666936256187502511016552221766860831),(224,4462672369230480880070081273847850),(225,316947408962033279270964699167),(228,1008926723255050264),(229,1008892088638775320),(231,626470506330030860124707995828),(243,10994520702001000833034),(244,129205704024239),(247,15772016813),(249,125355601141907),(253,837765199746654367),(254,1053937981860438154),(255,1053944578930204810),(256,1053944579064422538),(257,4722884429266077171738),(258,6368939089060275454118814315561000),(261,123155503915032),(264,684626312023171088),(265,68010158000120707809927366),(266,9298240006267967250602),(267,15827788350986566361114),(268,936841640957542535),(269,1585320401054597152),(271,3772914467097519889358494768554006),(273,4161151015),(276,1139543212178546882),(277,199027308986435),(278,128651517878315),(283,9335137994166656262338),(285,16107184182),(289,1013393482733314071),(290,16913031297),(295,138553834438785),(298,70372703944730),(301,139104060408025),(303,76171218979789990798565423),(305,9298244506019236421710),(308,1135020364452454417),(309,1135039612953042991),(313,282270278373146871828672757766),(314,8892384609544524382255),(315,12483723443),(316,12081062034),(320,284744949562805006250505617430),(323,76473450479738995181469900),(326,16913399937),(338,626468088072117339452508332074),(344,172627285393450),(345,172627285393434),(346,172627285327898),(347,1414162721943142426),(355,139104395952333),(364,516155),(366,639039),(368,16926990787607296603275286),(369,708167595791243854139286085654),(381,14794739153262386675778),(389,16175046861),(390,1139531116543754394),(395,1468216364308684806),(397,4746638506656493238599231621021722),(399,113263121064070),(406,72846340947973834647601346),(412,4722848421910810181674),(416,564567458592812495182448738452),(419,7708172398800220013494626989596701),(420,14020088509202183315548),(425,12175256455500821782538),(426,12175328513094859710474),(427,1058466873409265803),(428,8412728728488221728962),(430,1085496717511073962),(434,7600716163088030679087),(435,981897982156300426),(436,8634062630277010899082),(437,1053962173263995018),(439,1630361895557537869),(447,623989487689222146228475920414),(449,563013182588420158),(452,8412728728488221622417),(453,1819518574713471015),(455,108202698242201285848326219),(458,13208377720165357969483),(459,1504246261309063238),(460,1053925882802413623),(461,36225641522074530447049402923450884118),(478,9335137994165448188104),(479,8412670175645416308881),(481,1135039612953682121),(482,11208482951),(486,32644945142695013541863453),(491,9335110970919289036994),(497,1522266157712302098),(502,119860996235410),(505,12550791307),(514,76473450479740094625972418),(517,1777823),(518,67706487500997273770532895),(523,9003002016999626956948),(534,139103322177693),(539,1026940025743884441),(542,1008925627301560472),(544,8892357580805304344770),(545,9298217484421070184602),(546,576517932814155832),(548,76473229087284363116740802),(549,21269676413706892252499262635289862173),(550,1558296054712582170),(551,1558295504352788506),(553,810742502202212376),(556,873796744672108682),(557,8117553796212875042955),(576,76170997614356407949959249),(577,76171182131343340566995082),(582,8412710713539151020189),(584,9298240006267967611082),(591,9335079443521531822237),(592,102815746965650),(594,1135030266232520860),(597,13577312601639481630737),(598,106390084321065885076029457),(599,1585320400450560032),(601,16174719121),(602,123709555286161),(608,1612345298024587305),(609,1612416773058781282),(610,12987084341976316444704),(611,12987084341976316379168),(613,3416427),(621,194620672491619),(623,108211921663782136047779847),(631,16175112400),(633,102266259726495),(637,13208805619304965660710),(647,500916249433730844048614312445708524388418),(648,8892393607402762928297),(649,128108205826216),(650,15638003880),(653,7708172342585058639872490431930394),(662,123709555335313),(670,129206509478033),(671,2535581007851665260734022372622370),(673,307042076882487431396084695084),(675,76473450479738995382894798),(680,67705601845583414087368732),(682,9335079445721897459906),(684,623994324019996184319509495980),(693,1085497817961980074),(695,67705675754164044549308466),(703,27717009467),(713,13724936101522781667380),(716,940945655755223049760129097776),(717,13624402059),(720,7464550728467797512414501032820766),(729,15906717917),(733,9298240005718076661856),(734,28992077886),(736,4612208498113751253054),(741,14351864145614343323654),(742,14698143901),(743,14499438098204019736582),(744,14647012050793696149510),(745,14315123789751604543522),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,1053944579131490459),(750,93695994050526330417889302),(751,1026944424931360975),(752,3514655),(753,3547451),(758,7464236253308889878523228207841314),(760,2892057),(761,3514649),(762,1711436585662947419),(764,2547999),(765,13356040359),(766,4722776342873476685846),(767,9335079445721628819601),(768,138546787524713),(769,842269348190101534),(771,3187043),(774,139103322202320),(778,972878686729740438),(779,3481903),(780,3547439),(781,1134993977180651567),(782,1695939),(784,138554573168849),(785,1085491219147604166),(787,3547447),(788,8855450582408893153424),(789,1693417238075727897),(790,129207784136843),(793,87421711769654),(794,92918464479368),(795,711649014735487006),(796,3219787),(797,12175256457150223441930),(798,14647165200672710262850),(799,14942313105852063088706),(800,80273610948710),(802,15052993570294320398402),(803,1080944184179867760),(806,3187019),(807,702641815480746012),(808,8412728728487684751513),(810,3481935),(811,3514703),(813,5755947164180303822876),(816,102262970736703),(817,3416411),(818,114852675792885822756905011),(819,3514715),(820,1630361895557636173),(821,1053922586415644778),(824,37783101309056311812685853),(825,76171182131329593450250374),(826,11585609222860608757786),(829,11745435801),(830,1026919682832433320),(831,3449191),(832,716155360390094902),(833,972863841443668104),(834,129207784259693),(835,284758853980834193189330411567),(836,208915598827612),(837,576519580135342127),(840,1058448728716075162),(842,4612122917624927993888),(844,8855364983771751915550),(845,9335079445721024921794),(846,3481969),(847,3481963),(848,12550660243),(850,1302663),(852,76171219020331187833528520),(854,131955220815950),(855,13208332681418425950255),(856,9298244509316631068872),(859,564566551271195428713596698780),(862,131956026122330),(863,8892357587952868163778),(864,15101296729),(865,1008905284121591937),(866,4169401060405654708286),(867,131951999590430),(868,27918336062),(869,28186771518),(870,28455206974),(871,28723642430),(877,113261375897744),(878,7018337715373481954044637315301468),(883,47153494062834282639138847),(914,259998541189180248672323338274),(915,8264925057129149480993),(918,8412728728487886078105),(921,708167595791297905581151739926),(931,1053958323832209555),(932,11812544679),(946,9298244509318241714379),(947,783706608773414975),(949,132505044336841),(951,14698438810),(953,4612194984014522073136),(956,623994323982733334472527593520),(958,2176968032516785356826),(960,11812593707),(962,1302555),(964,309519165997612314212440637474),(966,1139543212648063082),(968,65289816507438526236926088),(970,1135006073687965820),(972,13893214406),(974,113253321924639),(975,972878685253345416),(976,9335079445721696051394),(977,12349448337),(978,123615100291544634567647238),(979,128657893892202),(981,8412728729037172129949),(982,986403780672577695),(984,123159933100122),(1017,16107184230),(1028,11585266932798737309746),(1050,9335079445721964552386),(1053,594245071879327059109264850984),(1058,8043708259925788049435),(1069,12322934001327489499206),(1070,196819561537571),(1071,1026942225639678146),(1072,113812742332555),(1073,13893189833),(1074,79171682689055),(1075,79167991635984),(1076,10603716663),(1077,594273484145079397846572580896),(1078,132502963167313),(1079,3449209),(1080,8855279415932480438384),(1081,4612122915973915475997),(1082,8264979067335235330075),(1083,10671570967),(1084,1693417239149863000),(1085,981886980193509403),(1086,896344759624742151614636867626),(1087,131948911910951),(1088,129207784169611),(1089,576524529883922488),(1090,102816485294234),(1091,9298240005716868702286),(1094,4612203982966030221338),(1095,4868055632764935815341953088061480),(1096,8855148803293056737310),(1097,1135039612953886896),(1098,3481959),(1099,38689869460746876463071270),(1100,98967590600758),(1101,522479686094880830),(1102,1666400589322141778),(1103,107212048482320),(1104,13892149319),(1105,113259361779743),(1106,227),(1107,4722780864068645797914),(1108,1026940026280861894),(1109,1080962878159519873),(1110,157783878352922),(1111,4612194984016132833342),(1112,508963388110913584),(1113,132502896590993),(1115,129205167055014),(1116,11142297321521979711530),(1117,4722645736836559159318),(1118,123315045737123898500644930),(1120,1302675),(1121,5571493205101207019570),(1122,10671562887),(1124,1135006073687965825),(1127,76171182131347189529133243),(1128,8412728728488691384474),(1129,1139543212648317130),(1131,132506252411087),(1132,1302681),(1133,10671571097),(1134,1139543212648267957),(1135,86871955701790),(1136,3514721),(1137,16174743721),(1138,132506252411081),(1139,3449143),(1140,12483543103),(1141,3416379),(1143,981864992377716826),(1144,1715922041670549530),(1145,1134987379708313724),(1146,1008886590141939808),(1147,837749804301860922),(1148,6862904954082770862138),(1149,1135009372759793820),(1151,68917073748282960456048834),(1152,9335079445721628926146),(1153,8389353535),(1154,9335079445721024839833),(1155,9335079445721964413122),(1156,878304192523108507),(1157,8634058098081557733406),(1158,14765744323),(1159,11745443974),(1160,9335137998015013798062),(1161,14020088509751603503133),(1162,4612203982416274448413),(1163,16980418780),(1165,80273610948662),(1166,132506252337354),(1167,1026919682832400523),(1168,9335079443522806939842),(1169,3416445),(1170,12550660235),(1171,14315123807345938333762),(1172,842260551895662682),(1173,76171182131347190535807180),(1174,1135020363647705166),(1175,109411771653779054783848495),(1176,2176963526167573512214),(1177,13960339657),(1178,1135009372491186328),(1181,123155906568222),(1182,15033442358),(1183,995414277253963912),(1184,4722803382616941117472),(1185,8412728727938734350530),(1186,1612350795918393382),(1187,927821796849270862),(1188,11745444009),(1189,8633787858466026315806),(1190,8670996659068286476482),(1191,1053965465825337440),(1192,1414193508872806426),(1194,1058466323049865370),(1195,15033442406),(1196,11812593837),(1197,132506990280872),(1198,837756402579324955),(1199,16107962497),(1201,1135030266030686301),(1202,109413152407687),(1203,1507377),(1204,563013181245997112),(1205,1139534415548522690),(1206,576493191252230170),(1207,13208332681419164295238),(1209,118757322809415),(1210,11745411121),(1212,3449203),(1213,76472970792326687528386754),(1214,4722645723640808816662),(1215,129207314800838),(1216,132502963200105),(1217,76171219020309195453202601),(1218,13960339591),(1219,16174669990),(1221,14497112214),(1222,119852807610407),(1223,8633918497494601515146),(1224,1135009373095297180),(1225,8264857500385557954656),(1226,4722888963654916128830),(1227,11437733460926311882774),(1228,1053941280395296874),(1229,9298244509314483323048),(1230,1711436585461702748),(1233,8412728729038447386818),(1234,8412526042313250930856),(1235,129205167063215),(1236,1085492869623152834),(1237,76473229087284363452235929),(1238,8264979077780931534899),(1239,93693780387187691532574747),(1240,1427393350175690775158579862549573200995631122),(1241,2170465435547780508135207559380998),(1242,7969822199492084179094),(1243,3416435),(1244,1433773),(1245,9335079445721830146201),(1246,1134993975368638494),(1247,1630414672786972770),(1250,1053944579131490442),(1251,927843789497942160),(1253,1666400589322010674),(1254,8707921672962785812686),(1255,13355924648406880313355),(1256,11745443991),(1257,120960977551507),(1258,96768768565387),(1259,16175136941),(1261,990912328639144095),(1262,8412661165696778182803),(1264,1026944424662892738),(1265,1085497267669557417),(1266,1008893187614048303),(1267,990912328639144083),(1268,1026942225639661762),(1269,1026919682631098536),(1270,9335079442422691389642),(1271,8412728729038447247554),(1272,68727195009086),(1273,1482928),(1274,7674746338161263214731),(1275,995415378645057723),(1276,70372704010266),(1277,8892357587952331268290),(1278,14698143883),(1280,37783101309046415067316241),(1281,15101264077),(1282,10671579283),(1283,14698143891),(1284,1507501),(1285,15101296841),(1286,1058466322915647686),(1287,79168461463583),(1288,95667175735327),(1289,11745443985),(1291,123709823754385),(1292,436897547735777312),(1293,436899746759032864),(1295,132502896558225),(1296,132506990739625),(1297,13356005721448725102666),(1299,12765709902292852490266),(1300,8412728726838417309849),(1302,4612194984015730008106),(1303,1139511871398879262),(1304,711654513233231905),(1305,1053962173465280650),(1306,262466865186225991416331452422),(1307,8670987648019868237962),(1308,900821639964467334),(1309,10671595659),(1310,1139539913509396685),(1311,1139539913509298381),(1312,123709823770769),(1313,12550660253),(1314,38689205305889983759122461),(1315,13577312604388730871887),(1316,1657386792527913008),(1318,14020660522982594027628),(1319,12765561280205473407007),(1320,4722645732437975711782),(1321,38689205305888334693007386),(1322,1085496718383653069),(1323,576523978181894170),(1324,1441849),(1325,87421711753270),(1326,1612416766616059942),(1327,21270183513558949697748079168052396066),(1328,113813010128967),(1329,62871669684270893469147274),(1330,16175169705),(1331,16174940329),(1333,4722645736286467702806),(1334,130307229155533),(1335,1612350795918622790),(1336,1135039053398786104),(1337,129206576603275),(1340,94904624852840169098043423),(1341,1058469622188753101),(1342,1302551),(1343,837768498281513023),(1344,508963388647784504),(1345,8670996659618042208395),(1347,11812544665),(1348,4722875446807511941168),(1349,9298167939323382202430),(1350,10671538203),(1351,4169401058206027333664),(1352,15101239504),(1354,76473561164708137047490754),(1355,1058466323519676623),(1356,104576695564619044209549341),(1357,11342651537),(1358,1026944423119003793),(1359,837768498281513018),(1360,12987070831177165439005),(1362,4178636939805184104210838994542614),(1364,1026922431410020487),(1365,1053944579131400326),(1366,11275575350),(1368,1085497266461343889),(1369,111225787599529900205940815),(1371,1855545175863656528),(1372,1080965077316993168),(1373,114363101438023),(1374,1026923531190263961),(1375,101716369547318),(1376,792726998207676433),(1377,262473514573395310948597170186),(1378,129207314809039),(1379,9298244509318241714383),(1380,132506990543023),(1381,11745443879),(1382,1139543212648169617),(1383,711654512695975969),(1384,8670987639222433071242),(1385,13893156939),(1387,163425616307353245215308726278),(1388,76472970792326687394119834),(1389,13651113095330338922551),(1390,837748700830187551),(1391,30226244894692669781499910),(1394,102816082509963),(1395,111838108835827811588194388),(1396,1085496717980950733),(1397,16174669994),(1398,125355601141899),(1399,16174743697),(1400,873794544776331398),(1401,927840490828922958),(1402,95662813724703),(1403,1058470171944542378),(1404,8855274904080005603375),(1405,3394610777814538207261),(1406,11437499272096421175334),(1407,113262785183791),(1408,138554573168844),(1410,11437260579116744491033),(1412,123151745146919),(1413,8412728726288862822557),(1414,8043618173089700003978),(1415,986395533261389980),(1416,13651113095330943262770),(1417,86871082917935),(1418,927828394321231919),(1419,113260302041135),(1421,132506520920126),(1422,1008919576832639023),(1424,54408008319310178454085665),(1425,8855274911783164182555),(1426,95661672620049),(1427,1085496717980573866),(1429,1135039063265132714),(1430,132506923172013),(1433,1026919682966675591),(1434,8892357587951122882713),(1435,810742502202261534),(1436,12987016787981905813536),(1437,8855148809893817745441),(1438,986391134678106271),(1439,711652310518538270),(1440,119859250413631),(1441,1711436585663078508),(1442,12416573609),(1443,986407078938722451),(1444,101716571013289),(1445,8264857502583775559738),(1446,8707921672962785788108),(1447,702645111263797276),(1449,8264979100320718872634),(1450,8634067138824709456076),(1451,79170139242543),(1454,11745353782),(1455,101716906598552),(1457,1135026963334570077),(1458,106390194929469433955590176),(1459,138548129734672),(1460,8264843959346414444571),(1462,193138595101796551330933850118),(1463,9298172442927037055132),(1464,128650578780214),(1465,6494028618853308776584),(1467,71032730812578761746538634),(1470,1135030815786868892),(1471,1531967),(1472,113644856791426966202286110),(1473,12987070831177367224352),(1475,623994626140594960057253593254),(1477,12765628834750780792858),(1478,990912328639144093),(1479,13355929156955920621615),(1480,9298167939323516395550),(1481,16913268865),(1482,1080981022584717456),(1483,557138306461838821665126088838),(1484,92369581219870),(1485,972878685924434055),(1486,132506252288153),(1487,1085466478122352670),(1488,1085491219281461295),(1490,132503232192566),(1491,1080977166776803382),(1492,111611974221965),(1493,98967925956662),(1494,8412728727937257545882),(1495,95668115996726),(1496,8412728728488557273282),(1497,1026944424058912962),(1498,7969822201690302128264),(1499,716156463526002742),(1500,128657693171867),(1501,9298167906338033598497),(1502,12483764287),(1503,96217670443142),(1504,13208386729564038815782),(1505,8670996655768946098330),(1506,8633913992795529773191),(1507,11812593703),(1508,1085495615851724975),(1509,14020088508102268903453),(1510,76473450479738993033724076),(1511,9298145403734670540959),(1512,129207314800841),(1513,9298240006267967209642),(1516,125356406612143),(1517,13355924648408021327914),(1518,132506923262127),(1519,1013431425616298014),(1520,1294399),(1521,563013732679901246),(1522,8412728729038312980637),(1524,1135006073687965813),(1525,1062978719843836079),(1526,124806650757288),(1528,138554572185712),(1530,623994321178661605931961794590),(1532,8855148803289835233310),(1533,114363102224523),(1534,1008893186338439197),(1535,123157852962846),(1536,123709555024025),(1537,11437499272096421175318),(1539,113254932537383),(1544,8043618172539943247899),(1545,1425471),(1546,837748700830187567),(1547,8892141388229699272872),(1550,1053944571010342955),(1551,106390084321065885076414496),(1553,67707889381477186628796509),(1554,1008905284121591904),(1555,702645114417979425),(1556,12987016787981905428497),(1557,878300894927724689),(1559,9335079445720152088721),(1560,12765583798203610259485),(1561,774711505421729808),(1562,98967590600806),(1563,981871589849776175),(1565,1085495067438088337),(1567,4722888948809093013529),(1568,138554237214895),(1569,98967925956720),(1570,1558330689396105290),(1571,1053900590612340775),(1572,109412398870107956040917039),(1573,16175079631),(1574,4612122917624391122976),(1575,1414227051762114610),(1576,1058470171944280203),(1577,1630431714076123171),(1578,247607957310063223079140941863),(1579,11745239174),(1580,516150),(1581,1914089222441812010),(1582,1414189110826254383),(1583,1085487920612253835),(1584,117570471193471488694116358),(1585,12765561280205473407005),(1586,4612122911575868964893),(1587,1085497267669303441),(1589,11745148971),(1590,8412728714190879137937),(1591,1053962173465092266),(1592,96768768688167),(1593,1067482319001608397),(1594,117570471175457090184601610),(1595,563003285842821152),(1596,8412728728487013326993),(1597,10671595574),(1598,11812593833),(1599,1693417239149862968),(1600,120407193993244),(1601,132505043869801),(1604,132506722099345),(1606,13651725653608265285682),(1607,1058470170803470504),(1608,11437697432129292918822),(1609,8892357587952800989378),(1610,14942159963120948469778),(1612,132506252443793),(1614,15100223569),(1616,1053965470187978848),(1617,131951060066320),(1618,1053939631262097546),(1619,138548129832976),(1620,1008893188419747873),(1621,1080950781652107311),(1623,113260301303855),(1626,564566551012904980684949651611),(1628,1080950779504353327),(1629,9298140877039728304144),(1630,8855419025868774957083),(1631,123314123386407213708361757),(1632,927827294809350172),(1633,927843788423381039),(1635,206716776783960),(1636,38688983800832165461352473),(1637,981886976972283931),(1638,8670987635374142374026),(1639,995412625906122888),(1640,7464520993120554812133553014702110),(1641,123157785616442),(1642,810742502202245148),(1644,12349464721),(1645,111230030823565154772009007),(1646,6862891410292029530143),(1647,108203104088588605979025455),(1648,123154967044112),(1649,113647882318670430227349560),(1650,6346436645264831029279),(1651,1080977170870698031),(1653,6862837367096501084191),(1654,911200037070355696843114283038),(1656,981883686357368922),(1657,711654513232846881),(1658,810742502202146832),(1660,1134990677303369817),(1661,837753100084912186),(1662,132506520920271),(1663,9335137998012329345196),(1664,1139543212647989422),(1665,8634067138824441004115),(1666,936857584748593199),(1668,7261360160768999016160686343028808),(1669,842260551895662620),(1670,8265123232005697019962),(1671,1053941280126771306),(1672,128654136025194),(1673,1085496717980688557),(1675,9298240006267967332527),(1676,1000289707918863523600560095266),(1677,8264857503684092805216),(1679,8264852999535111446559),(1680,139104395944141),(1681,7600869300870537527440),(1682,9297870667660967288857),(1683,1080977167783026705),(1685,1008900885806555232),(1686,8412728721890614984857),(1687,8412728727937257513105),(1688,8892357587952868016281),(1690,981870487519322139),(1692,1837511533753065478),(1693,1080943082922958879),(1695,1414162721943052317),(1696,1711436585595789341),(1697,1053944579131260967),(1698,981871590654828571),(1699,104576031414278396255363101),(1700,76171182131347190535807123),(1701,932341339932147846),(1703,131951865372700),(1704,131953878638650),(1705,8892357580805170053314),(1707,856725236946700783730016108570),(1708,109412029908202684592807978),(1709,623989487689222133035544346654),(1710,522470887250124825),(1711,1053962173464789127),(1712,61149599567608198992587028488545640496),(1713,1008905832937685025),(1716,8855274878243026100282),(1717,67797767510161627584789409332214644768),(1719,8892141386029535010846),(1720,878288799226003489),(1721,1139534415615557660),(1722,9335065932722649645114),(1723,576519580135317530),(1724,72846451646456524242100418),(1725,68917073707742313915228188),(1727,1612345298024603689),(1728,4612208495364301094974),(1729,1053944575104409658),(1730,91277847448039477437923375),(1731,15772237994),(1732,9298244509316631093448),(1733,8412728721890346549405),(1734,931007077698989339636171997214),(1735,8634058125024424968327),(1736,1058466322848080019),(1737,33798507800422718754163973510229266571961156567074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c66986870001 0x9d4135893d0f4e 0x82c15089570a62 0xa942b8893d150e) (w 0x8b413587a70b8e 0x1b0a105c25904ea 0x82c152c2cf0596 0x2dca105c26b04ea)) (q (w 0x338417381d113fa 0x1ec403e806f1276 0xac4318869f125e 0xb0c1688cd304da) (w 0x412c8191127a 0x82c1168a650a62 0x9ac152826b0f4e 0x456086811484eb))) (q (q (w 0x1fa439782c30f9e 0xa96105826b0ff6 0xb4e0ce89171351 0x118c243811519e1) (w 0x266454f8cd505a6 0xb0c16882cf0596 0x45613a820b04d6 0xa9448389fb0a21)) (q (w 0x118c24384950b66 0x45412c819504ea 0x26a2152c26b05a2 0x45413a82d3832a) (w 0xd2c1e642d5854a 0x1fec3f487cf0e5e 0x82c2da853105aa 0xa9413582d10586)))) (q (q (q (w 0x15cc0ae8ba08417 0x96400780130282 0x9d410585b105a6 0x9ac16882c3022a) (w 0x243411b420b854a 0x9ac13a82a50416 0x243208ac115032a 0x121c468820b890e)) (q (w 0x257c080810d0d7a 0x328c03786ac84d7 0x6540cc88aa84eb 0x1ec35642a58336) (w 0x257c0358ca300fa 0x1fca03dc115054a 0x18bc47382990352 0x57c08080bd056e))) (q (q (w 0x9b411685b902ba 0x8ec00082c31aa2 0x45403d86c7022a 0xb3c16588aa80f7) (w 0xade4608b0c845b 0x1ee08a807b0519 0x974653806f04c5 0x456146819b13e6)) (q (w 0x452131c5c50e35 0x285c4f041158596 0x17143c687fe85a7 0x319a122c517048a) (w 0xf5401b42d584ba 0x2f3216dc25d05af 0x1ec10e8bed0586 0x45411682cf05db))))) (q (q (q (q (w 0x9a61e38268860b 0x152c16a825f0ae5 0xc1414688c904a6 0xda08ac07b022a) (w 0x96416b8ca704d2 0x1ec122828d022a 0x174c30384de84bf 0x24c4136800084d3)) (q (w 0x9ac11d87f30352 0xb446a782c31aa2 0x45612f8115032a 0x2f4061815f0d8d) (w 0x340208ac23b022a 0x454131423b8586 0x1ec10e825f0476 0x30bc4828274822b))) (q (q (w 0x91408a82a5051a 0x664127423b80f6 0x15b44f988c8849f 0x93c5148d2d1802) (w 0x98e12c8a8684bf 0x3e407f8021172d 0xb5420488c9054e 0x97c6988a29061e)) (q (w 0x865ce8263049e 0x275c01082cb05d9 0x9145ce851514aa 0x45411d826300f6) (w 0x45612e8ab08043 0x1ec10e82c31221 0x22940108b9312be 0x1ee0eb8d868043)))) (q (q (q (w 0x2cc12682470459 0xb9c11dc5b90042 0x2cc60b822c848b 0xb2c16785b90042) (w 0x8b45a28244845b 0x16e401080b30476 0x8ee1238c7c845b 0x2cc146824d18f9)) (q (w 0x91611685b90042 0x2322127cbc91125 0xa3412689f31372 0x16e401080b3045a) (w 0x2eac5ab4021848a 0x842de422d8f72 0x97e14c8627048b 0xc5431e896f0145))) (q (q (w 0xce40f38ad70c1e 0x84365867f0696 0x229c35c866483cf 0x9ae010812513f2) (w 0xb645a086610fc5 0xa366728b3684eb 0x2a22152c8a30e95 0x123422d42d58042)) (q (w 0x8446142d786c2 0x9b41128a6a85db 0xc1601082df0406 0xc4e433806f180d) (w 0x167218cc0210989 0x842b243238042 0xcd601085608653 0x16aa19dc0210b5d)))))) (q (q (q (q (q (w 0x84263433f8042 0xdc60108566869b 0x22ea1c0c0211281 0x84034439f8042) (w 0x496010812480d3 0x1b2a1d5c0211105 0x8436443b98042 0xf7e01086ce879b)) (q (w 0x25b21f2c0210d99 0x844be43e98042 0xd1e010834687f7 0x225a200c0210afd) (w 0x844ca44238042 0x10a601089f8884b 0x1a2a21cc0210a35 0x8452244518042))) (q (q (w 0x119e0108a5088b7 0x294a236c021198d 0x8412a446f8042 0x11fe0108ce284ab) (w 0x1112242c02114ad 0x8455244458042 0x128e01085fc891b 0xe6a253c021114d)) (q (w 0x845b2439b8042 0x80e01082028963 0x332225bc0211361 0x8419c44c58042) (w 0x112e010844a8673 0x1682263c02119a1 0x8443544c98042 0x34601080d0899b)))) (q (q (q (w 0x30fa26ec0211701 0x842b744df8042 0x13d60108d6a89c3 0x3582284c0211ab5) (w 0x846bb450d8042 0xc6e010831a8a23 0x363228cc02114bd 0x84025451b8042)) (q (w 0x24e01080928097 0x1662051c0210145 0x840de451f8042 0x70601081c0837b) (w 0x87a0e1c0210385 0x18a41f640218042 0x20644818832843f 0x15161618c408a43))) (q (q (w 0x2a2a127c24d049d 0x6444c145218a42 0x153e67c88328a97 0xf7a2abc1250d71) (w 0x85e4818471042e 0x40410b82c311e5 0x151433589291a16 0x1a940978d4b128e)) (q (w 0xad2095c15d0256 0x10e608684710872 0xe7a2a2c4850001 0x136462d456184da) (w 0x203c408856387ca 0x108c3ed456585ba 0x252c5c745678fba 0x2f022b4c75b0eba))))) (q (q (q (q (w 0x337c3d9456f8a02 0x346a2b9c7dd0fb6 0x2a3c3e845778d4a 0x1ee22bfc7df0faa) (w 0x3422c1c7c7151e 0x29c20e40d184da 0x16664f887ca8b2b 0x18343de81670701)) (q (w 0x1ca462c874b027a 0x97407782e6827b 0x5cc3e387050dbe 0x31641c086c502e2) (w 0x20d43de40ef883e 0x1ca43dc815f01de 0x1f043db885f027a 0x226a077c463083e))) (q (q (w 0x1f1c2538a6f0af2 0xc3c49083bd0f76 0x1edc3e083110666 0x19fc201841f08c6) (w 0xe8a09ec7c30772 0x4f43e087b710be 0x27c43e5810101de 0x1c12077cc5908c6)) (q (w 0x59c0b8874b11b6 0x1f2c41a87bd0702 0x1edc3e080ef13e2 0x1ca462c841f08c6) (w 0x4f60b8887281df 0xef623182c30b31 0x1f1a201c531067d 0x1f2c2c4889b0d7e)))) (q (q (q (w 0x1edc3e0842f0586 0x1f0c62c83bd083e 0x15e623d89f0877b 0x1f2a2cecc590e52) (w 0xef43de859d0586 0x1e22077c0ef077b 0xcfc191847d0546 0x1da42c489f112d2)) (q (w 0x3164394841f0f6a 0x1ecc20086b90d56 0xa8c3d087ca8547 0x10bc35f84d30f8e) (w 0x3bc1de843500b2 0x10f2151c7b70f82 0x1c941c7443d8606 0x7940ee858d0c76))) (q (q (w 0x2dc42b18ae70a3a 0x25e433f87690f86 0x19741f2869f0772 0x1efc493864d05f6) (w 0x1f1a0f2c5170f6a 0x79450c438f951e 0x160a23ec321083e 0x11f43e28405141a)) (q (w 0xe9c3db87c10666 0xcce3dd841f1432 0x1f0454b84050b05 0x1472202c41f0f6e) (w 0xd1420287c516e2 0xccc18783e712f6 0x1eec12d8531087a 0x118c235847908ea))))))) (q (q (q (q (q (q (w 0x4f41c0869f0f96 0x107c3db87c107ca 0x3741de87b318b2 0x1ca415187bd02e2) (w 0x59c46c874a81bb 0x259c194413d8632 0xed40f24333897e 0x1f1455f83331432)) (q (w 0x96c298854d0aa6 0x11d43dd8d210f8e 0x1f2c077813d08d6 0x100433686970af2) (w 0x374382843706da 0xef43d982a30f7a 0x1ca420f87b70f82 0x91c50840dd98b2))) (q (q (w 0xb2455682e71756 0x37420f89690536 0x134a077cbe10e96 0x1f043db849d0f42) (w 0x3be06e80ef0f96 0x4f618783870171 0x2e4077863301b9 0x134c217830f070e)) (q (w 0x3bc3db87c11416 0x166205cc43501ba 0x316405c8463093a 0xb0406e40b981ba) (w 0xb4434487ca81df 0x316409286b901ba 0x96e5d282e683cb 0x142c2a082671b25)))) (q (q (q (w 0x1f1c3c4889b01c6 0x1efc164833f04b6 0x6fc62c87b50ed2 0x11dc23983230536) (w 0xb443e5858912d2 0x1ef406e841f03ca 0x49435c86ab0172 0x1ecc62c83b912f2)) (q (w 0x5c43de40ef81de 0x1f0424f89070e52 0x28ec48d41bf8f6e 0xb4439441e5823a) (w 0x12d2151c17104b7 0x1ca40b786df106a 0x6fc15187bd093a 0x6fe3db87c10e0a))) (q (q (w 0x2afc17382cb1755 0xb3c44c42a3859e 0x5cc3de80390596 0x6fc3db82a30dbe) (w 0xb4c2ff41bf84b6 0x1f0439481710f7a 0xa8c38281bf0f6e 0x8b43cb42a385a2)) (q (w 0x2afc44c82e70cf6 0x1ef439682cb059e 0x1ca40b781730e0a 0x6fc15186df05a2) (w 0x1f0a0dfc7b70f82 0x1f1c0928ab70a02 0x134c35f841f074e 0x31643db87c11406))))) (q (q (q (q (w 0x15e4000422d8612 0x1ef40df87cb18b2 0x8b6394822d0547 0x1f0463c82a30e51) (w 0x1e2419d42a38f6e 0x49422285910d72 0x276c3dd84710756 0x1da417389350536)) (q (w 0x6fc3e58c590f6a 0x32643e383fd07de 0x1f042688389083e 0x1c140b887bd0f6e) (w 0x1462169c7290546 0xb4c11a8bab04f6 0x134c1f787c7074e 0x5c43de83891932))) (q (q (w 0x1ed43b482a30e0a 0x1f2c62c87b70f82 0x1ef2151c729037e 0x5bc0b987050ca2) (w 0x1edc3e082a30dbe 0x1b7a0b9c22d0e52 0x59438287bd18f2 0x5cc3a5816302ce)) (q (w 0x5ce39487b70f82 0x292116c0b90001 0x118c0df87cb18b2 0x10241a0417382e6) (w 0xb245d542a38612 0x23e04782d382e6 0x21a042c08505cd 0x216047808505a6)))) (q (q (q (w 0x2140b9805b157d 0xa9c5d5808680b7 0x5ca02dc05b010a 0x16e02d8035155a) (w 0x28ec0e68bb701e9 0x2ab433d8baf150e 0x2afa042c05b02e6 0x2160b98085059a)) (q (w 0x5ca047c49b1a59 0xa9602d82a514b6 0x2dc3e087b706b1 0x23c1528173010a) (w 0x2dc3db87c1027e 0x2161528173010a 0x1ef40b68a5b0e95 0x5cc02d86df010a))) (q (q (w 0x1f043db8a9c80b7 0x5ac63d874a810b 0x1ef402d870502e6 0xa9663d8172811f) (w 0x5a436f8085011d 0x16c38282a50e96 0x2ec4268405b82e6 0x126c1e08bb2811f)) (q (w 0x1f04047c08f0f56 0x2d743a541738f6e 0x1ee4037806d0f2e 0x1be04286df02e6) (w 0x1212042c89507c9 0x2da440c4173820a 0x3e451c8cce854b 0x59c39c42d38812)))))) (q (q (q (q (q (w 0x32199c8290eb2 0x193a1a0c2a70552 0x521acc8f502ce 0x2cda1b6c8f502da) (w 0x58c39c43878cf6 0x58c6bd43898e2a 0x125424c838900b2 0xb440a78a311a3e)) (q (w 0xeae06b89928713 0x12641dec9e10bfd 0x2a7c086848487fb 0x66c0ca87390586) (w 0x101616781bf05a2 0x2432081a91609 0x9143138013001e 0x1a617e8c1300d2))) (q (q (w 0x1a40ae812b0281 0x35d2034c013001e 0x1264034826d0586 0xff438582fd090e) (w 0x1a60df82d1080a 0x1a440d87e90779 0xe7a034c499090e 0xb641368a8101c2)) (q (w 0x84416186e1077b 0x1b9411486f50de2 0xff60df816f0dde 0xb0c15083bd0e55) (w 0x6fc114873f0e76 0xff4168872f0e72 0x2eca034c05900d2 0x1d3c3ac8a3107a6)))) (q (q (q (w 0xe2424c806917be 0x33cc3aa406985a2 0x21c0e882e6877b 0x1341658b2104ae) (w 0x1a94460864f02ba 0x1a41de8171059e 0x23d20e8c38905a2 0xf4e35289fd140e)) (q (w 0x1c9a1fec3ab02bd 0x2f450981bf060a 0x57c08080531696 0x74435283fd02ba) (w 0xe241688069077a 0x74616880690396 0x1bac388816f0e69 0xb4403481d1184e))) (q (q (w 0x32a40e8c8d900d3 0x1a45ce81928713 0x1bba0c9c38903a2 0x35cc4838bdf02ca) (w 0xe240e88d710326 0x2a7c08384848327 0x66c0cc881b0586 0x6fc2438039185e)) (q (w 0xe603480911ae6 0x2a6c16782cb0339 0x1a40488bdf0072 0xb2c61240398326) (w 0x7461418276837f 0x16c3dc838f0f79 0x27e136809e84ef 0xea019c03301e9))))) (q (q (q (q (w 0x2d45da814d01e6 0x3ce02781ed001a 0x23da0a6cc130165 0x2672096c12d0262) (w 0x2dfc53f42838aae 0xe260cc81950336 0x1e521c7c487122d 0x66c0cc8195014a)) (q (w 0x1b0444d40a588c6 0x6540cd8be9186a 0x20f2052c0a50332 0x2961c480a51636) (w 0x4341fec2c30fb1 0x35cc1e686631716 0x206c48b8463060e 0x20e4052838f0712))) (q (q (w 0xe9c4ba8370821b 0x67c18880b30746 0x14042b78a6f19be 0x66c3e08c3509b2) (w 0xee433f8199032a 0x33f441e83e50d3a 0xe2441c810d101a 0x75c57d83fc821b)) (q (w 0x4346478529068a 0x35cc0ca84ed0336 0x245c23184f1060e 0x4052838f1036) (w 0x4140ae8758814b 0xb4439c84850202 0xb0c3ec80010f82 0xc1e2998562821b)))) (q (q (q (w 0x226c49184bb0d11 0x4343ca8be9079a 0x20f40cd8199032a 0x29441483a709de) (w 0x6640ca8c350002 0xb043ec438f8336 0x20e429481d70382 0xbec32e8ae709b2)) (q (w 0x11dc4bc8739084e 0x319450c846308e6 0x13b45f48a1b0772 0x1f043f784f109c6) (w 0x2944148c4d1036 0xe3c61a810d0f2a 0x40cd81950332 0xc8c103810885f7))) (q (q (w 0x12f440d81c10386 0x1f64231847308ee 0xb0434485f5067e 0x30d43ca87ef0efe) (w 0xee443783cd1246 0x2fa405288290f82 0x6640cd810d0002 0x1d62084c2fb032a)) (q (w 0x18ac38a810911b2 0x20a43e083b910de 0x66c0868be9014a 0xcca084c1950332) (w 0x18ac38a810911b2 0x1f045f483b910de 0x65408680a51052 0xe2417d819b0332)))))))) (q (q (q (q (q (q (q (w 0x27e14d809e814b 0x42648484891219 0xd32086ccab0165 0x18da0cac6eb1976) (w 0x5ac383419986da 0x6f437c419b8e9a 0x1b8c37686d90de6 0x4fc10941bd8dc2)) (q (w 0x70605282f507ce 0x1cb426a83ff027d 0x108a0e1c0a505ea 0x246c320866b0352) (w 0xbee0528aec8427 0x8c404381c715d9 0x13e052804f0496 0xd04027867b01e5))) (q (q (w 0xc487805303da 0x13e052800f011e 0x29420884311151 0x218c16b804e810f) (w 0xc043890f00ae 0x13e0528419001e 0x15e1b0812708c1 0xa641368ceb0fa9)) (q (w 0x2194171805b0352 0xee447383df0bc2 0x1d340d485dc810f 0x239c043875b0e96) (w 0x2a6c17d40878772 0x2f41608001010e 0x2cc02b800f011e 0xe3416e80db009e)))) (q (q (q (w 0x13e05280030832 0x15e160867b138d 0x3b4079c1cd05cd 0x3b617d800301b6) (w 0x3b407f82cd0681 0x294209800301b6 0x36c027805681db 0x52431a82fb0006)) (q (w 0x36c07680eb05f6 0x29454e404f8006 0x29416689a480af 0x256c2a4899a81b7) (w 0x152c2a48a2081d7 0x2cda076c1d304b2 0x3aa07fcbe1164a 0xb1c07682cd05ca))) (q (q (w 0xec3cf80fe81db 0x93412c800719ea 0x2bbc16482cd05ce 0x1d9c6ae403b814a) (w 0x1c5f48899184a 0x2942298011001a 0x3ae16680ea81ff 0x94c12682c901fd)) (q (w 0x3b401d88e301d6 0x119a01dc303058e 0xc2c01d40eb8626 0x294187403b9406) (w 0x3fe052890081db 0x10da0a4c0a5120d 0x29446841c7814a 0xb1e052894283db))))) (q (q (q (q (w 0x248216bc0a50885 0x2944f642e3814a 0xc3e05289dc85cb 0x278209fc0a5027d) (w 0x2944fd4313814a 0x4605280108667 0x1a006c0a50019 0x29454a4007814a)) (q (w 0xe3e05289a88713 0x11221fec0a50d7d 0x2944f44405814a 0x61605281848823) (w 0x2b62209c0a512f5 0x2944824431814a 0x10f60528b32886f 0x1102221c0a511fd))) (q (q (w 0x2944d24441814a 0x114e0528bd88893 0x31e2235c0a51375 0x2946364473814a) (w 0x12560528cb488fb 0x253224dc0a513d5 0x2943d0449f814a 0x12fe052891e897b)) (q (w 0x27ba271c0a51069 0x2945f244ed814a 0x13c6052869a89df 0x5da285c0a50f55) (w 0x29433e4177814a 0x150605286b68a33 0x3da2a4c0a50bfd 0x29459a40f7814a)))) (q (q (q (w 0x15360528bb28a97 0xefa2a9c0a5185d 0x29454143bf814a 0x160e0528bac8aaf) (w 0x26aa2aac0a50aa9 0x2945544599814a 0xcb6052832c8b3b 0x2f0a2cfc0a51af1)) (q (w 0x2940e745a1814a 0x168e05285de839f 0x354a2d3c0a51579 0x2940f945a9814a) (w 0x16ae0528d8a83e7 0x1d22d6c0a50e59 0x2940464075814a 0x16be0528c92811b))) (q (q (w 0x8a22d8c0a51a61 0x2946974229814a 0x8de05282368b67 0x4f22dac0a51a59) (w 0x294151413d814a 0x23e052808e8547 0xd022dbc0a51615 0x2944d14341814a)) (q (w 0xc0c28583fc814b 0x119a181c2ff0612 0x93405981e11612 0x1f5416c882d046a) (w 0x16e6080851087fb 0x42dec26d08a1 0xb64059882d0b7f 0x2d1422445c38f7a)))))) (q (q (q (q (q (w 0x265a2e2c9f305ce 0x7fc4ea823110ee 0x68c1dc88e7045e 0x170c3de82d90536) (w 0xff417383fd0faa 0x8bc4dc81fe8347 0x176c0cf8c9087fb 0x1f5416c83b911ce)) (q (w 0x363c0af45c38f7a 0x2d2c40c89630636 0xb0c090812f0266 0x170c08082ad16fe) (w 0x91c0df431b82ba 0xa6c0dfc2cf05ce 0x8d428f45c38636 0x1ae428fc29b05ce))) (q (q (w 0x20bc2dd81250d2e 0xc6e18d85c31066 0x170e2e1824f0345 0x171e16c8b7f0fa9) (w 0xc6e2e385c30635 0xb3417382471a55 0x171e0b987d48b87 0x1ef400082c31359)) (q (w 0x8d4524882a8b93 0x16ec4f9882f0bbb 0x49427086970b92 0xc6c3de8869054e) (w 0x17264dc8c2489c3 0x13865a284e11941 0x1a5c2dd85dd05cd 0x21a427081bf024a)))) (q (q (q (w 0xc6e41787bd0636 0x1722127c2c3049d 0x9344f982e7168a 0xb241c3431b8636) (w 0x1e0419c4387859a 0x138616c82ef05d6 0x93433d82c901b5 0x6a404284fc8b93)) (q (w 0x13f22efc79b0bbb 0xba41dc867f178e 0x177c3fa824d05de 0x177e3fa82ef05d2) (w 0xb7c3e68bdd0f35 0x93c2efc5df05b2 0x179427087cc8bcb 0x13862ef87f9049a))) (q (q (w 0x13843cd82df0bb9 0x138617782e90fea 0xbbc1748a6f0fe9 0x1ff416f85dd810a) (w 0x21453742df89c2 0x24ac6398526810b 0xb7c3cd45df86be 0xbbc174808485bf)) (q (w 0xe3416e84e10ffa 0xb642ee40858fea 0xb763e684e10ffa 0x67c2ae88b70455) (w 0x1a7c27b84fd072e 0xee41f2867f0caa 0xb7c17782eb05d2 0x1f9427087fd0fea))))) (q (q (q (q (w 0xb745bf82dd010a 0x25cc2c240858f6a 0x35c479422b89ee 0x105417242dd81b2) (w 0x4e216fc35f074a 0x104a09cc45f13a6 0x2612172c0ed07ce 0x10ac1c042e98796)) (q (w 0xa0616c828085d7 0xc4a177c8ad02b1 0x15c37c4415942e 0x34940b581691066) (w 0xc8a270c8050ec6 0xc8e28384f7064a 0x9344f98b5f05cd 0xb2c1238a7e8bbb))) (q (q (w 0x2ef460982cf05ce 0x4b40ae45e596fe 0xb645bf827511d2 0x17945bf88e90d4a) (w 0xb662a388dc84eb 0x9121efc27507bd 0x9d4092424584ea 0x151e13a8a18824b)) (q (w 0x12ec0d083250145 0x73a25dc08504ea 0x17e40ac41cf85b2 0x29ca14ac275052a) (w 0x40424242d9877e 0x1f1c09a87df0bcb 0x9d41cf45f78002 0x9d44f888568bf3)))) (q (q (q (w 0x279c23182c30002 0x1f7a054c0a903a2 0x17dc0ae41d188a2 0x1f1c13681d088a3) (w 0x255442780010166 0x9d43ef85f707d6 0x27140cf825e83a3 0x25540058161017a)) (q (w 0x9b40e885f707d6 0x58613a80010fbe 0x1416681ff121d 0x17dc1f589550016) (w 0x31ac1f445fd83a2 0x17f459187df04da 0x744000800502c2 0x118c4f840058f8e))) (q (q (w 0x215c00083eb13ce 0x1613a80050586 0x5862fb815d19ce 0x584059869106d1) (w 0x9d42fb80050016 0x74613a8af482c3 0x58605483eb02c1 0x2ca1b4c4d9109d)) (q (w 0x1bd414d8cb919b2 0x1c6c061806d073e 0x9d43e3826d0ebe 0x2bc5918428873f) (w 0x1f1c136839f0156 0x1f7c00288130bee 0xfac054800102c2 0x10ec285400588a2))))))) (q (q (q (q (q (q (w 0x2ae13a83808153 0x16b21c0c5b71a4d 0x432054c5b70152 0x9d4592410d84ea) (w 0x134c1dd8d26873f 0x4c1c0831309de 0x15c460875f0dea 0x32f41fd43818026)) (q (w 0x14460875f0702 0x24543ef43eb84ea 0x339c059824b0b4e 0x154c42b84350a5a) (w 0xfac59d81650dea 0xe0439f88210026 0x9d400288c10ebe 0x52c45284908167))) (q (q (w 0x4c2a9800b08e6 0x154c42b8217109e 0x32f439f88210026 0x2cc12180050702) (w 0x34ec40988c10ebe 0x52e460875f1026 0xc4421182911919 0x213c1e689b71466)) (q (w 0x215c48a87df1a2e 0x9d445288491042 0xe0439f810d086e 0x2c121814b000a) (w 0x23043af80b30026 0x90c21a814b0a5a 0x16460875f0166 0x2ce2a6849909a5)))) (q (q (q (w 0x89a086c27507f5 0x9d40ac414b84ea 0x89e13a829682b3 0xa62148c2750525) (w 0x2144d9429384ea 0xa6613a8968852f 0xee21c0c2750d29 0x9d41e643b984ea)) (q (w 0xf9613a83e4879b 0x17521f5c0850ba1 0x2142eb43fb810a 0x1146042850e8877) (w 0x249a24cc0850c7d 0x214322450f810a 0x172e04285ca8b4f 0x14fa2e7c0850b9d))) (q (q (w 0x2143d2453f810a 0x17560428ad68ba3 0x108a2ebc275115d 0x9d4212442384ea) (w 0x17de13a8a1a884b 0x22f22fec27513e1 0x9d450045ff810a 0x181e13a87728c0b)) (q (w 0x31d2304c0851929 0x2140be460d810a 0x183e0428c6082fb 0x31522a1c0850a85) (w 0x9d42334611810a 0x184e0428cbe88cf 0x88a08dc0850235 0x9d4237422384ea))))) (q (q (q (q (w 0x9ce042827288df 0x2a02314c27514e1 0x9d42e0462f84ea 0x17b604285ec8b83) (w 0x21ca222c2750889 0x9d4547463184ea 0x18d613a88b08c67 0xe6a253c275094d)) (q (w 0x9d4399439b84ea 0x18f613a8ac08c77 0xe0a25bc085096d 0x9d45f1438384ea) (w 0xce613a83388c7f 0x3192225c0850895 0x2145b6464384ea 0x193613a87788c8b))) (q (q (w 0x137a266c2750999 0x9d41bf44df84ea 0x13d604284f486ff 0x3602045c2750115) (w 0x9d416a464f84ea 0x194613a8bf485ab 0x154232ac2750cb5 0x9d4025455184ea)) (q (w 0x26613a80988097 0x82135c27504d5 0x9d4049402184ea 0x9d40f34093810a) (w 0x2140d041e7810a 0x21604280be8343 0x28a05fc27505d9 0x9d407140a384ea)))) (q (q (q (w 0x84e13a821281c7 0x3aa043c275010d 0x9d42bc40eb84ea 0xc1e13a830685db) (w 0x15fa2b0c2750ac1 0x9d4141457984ea 0x158e13a85628507 0x97a2b3c2750acd)) (q (w 0x9d413b425f84ea 0x6f613a81bc84ef 0xbba175c27505d5 0x2fc0af427584ea) (w 0xbbe0a78d1e817f 0x8da2bfc14f1821 0x2c02742378416 0xbbe17783bc809f))) (q (q (w 0xf5a1dec20b08d5 0x19ec06d43d7814a 0x11ae2d28a4c81b7 0x1232225c1670895) (w 0xab41cd448d829e 0x181e1d386068737 0x196600783610309 0xe7e375839f0ea9)) (q (w 0x2aaa0c8c1910369 0xfcc45281850aae 0x6161b0800f0006 0x6f637a81bd0dad) (w 0x1d745fc889119d9 0x361a1f9c16d0ebe 0x155e32c805306c2 0x1d5439086430ec5)))))) (q (q (q (q (q (w 0x219c21186f08cb7 0x104c32d806b0de6 0xe9c220800107ce 0x32a443183a10622) (w 0x3c62f83a5123a 0x1964098812706c2 0xd860c2814d0aae 0x284437980d10dc1)) (q (w 0x19d21f3c14d00d6 0x4dc12285e30202 0x6140a685570cb2 0x140c69c84228cbb) (w 0x1db42b981a90876 0x198606887df0fb6 0x1f7439e826d1a7d 0x6432e80c70cc2))) (q (q (w 0xee408685e30cfe 0xfc1c68001048a 0x6140a681270202 0x196409b855706c2) (w 0x19760688000824f 0x1d2c3ae86658e9a 0x198413782928cdf 0x1f6c3ee80770352)) (q (w 0x19fc1228627060a 0x16c00081550772 0x155c1b0866f024e 0x6140a6803f071a) (w 0x196409881370202 0x4c610385d4824f 0x5561a58bdb0a3a 0x6165e0889507c9)))) (q (q (q (w 0x7b6163841103d9 0xc161e3856d1399 0x1c321a7c34f139d 0x172c2e943618542) (w 0xf161e28d4a8823 0xb3416482630519 0x30ca146c4b902ea 0x4041014557859a)) (q (w 0x80656882008bab 0x1ffa32cc0930ac5 0x119c27f855f0ae2 0x32942b18185041e) (w 0x60c0eb866b03fa 0x534320891b0352 0x1ae4234833a841f 0x12a464c455f824a))) (q (q (w 0x1eb417f83011486 0x23d22b8c2f305ea 0x1eb447785710abe 0x23cc30e8aff06ca) (w 0x14c40a682f511a6 0x157e17981870a4e 0x61c2af82c3119d 0x80410782f305fe)) (q (w 0x40c3818305e6 0x60c30e87e68403 0x45c10187b6841f 0x35643fd81f511ee) (w 0x60c0eb83e50d3e 0x23bc320820f0402 0x6444e2455f8002 0x1e14101419183fe))))) (q (q (q (q (w 0x7d447b891b03ff 0xf9434f8d590ff6 0x75c2af874f0002 0x8044778641041e) (w 0x80c00041f58306 0x1b462b86e48abf 0x60c100820f0c6e 0x426084876e841f)) (q (w 0x1dbc080855f1235 0x83c3d688f703ae 0x60c0fa82f305ea 0x24342498b0e83eb) (w 0x7fe0eb81fe841f 0x682111c2230309 0x238403984af0c1a 0x124e23487931086))) (q (q (w 0xf842d383510875 0x129c237844d0032 0xf7c3338107021a 0xc942e581a086a3) (w 0x4442238397003a 0x173c065439780e6 0x111e23483828197 0x237a253ccdd0e99)) (q (w 0xa84679816b0532 0x5ac59f800100b6 0x157e12e893482d7 0x137a2b8c2a10889) (w 0x162426f46378856 0x28ec479842b0cc3 0x16c08e82d10d4a 0x300a337c00102d6)))) (q (q (q (w 0xb0c395867594fa 0xa6412287430c4e 0x43378b4f0542 0x5ae02d817102d6) (w 0x1cec31381a9044d 0x15840004171848a 0x2bf406f82928cdf 0x33640a640df84da)) (q (w 0x189c0d480de8cf3 0x9b4234888c81bf 0xb44383871f022e 0x33cc37e80010582) (w 0x5ac0e4870f00b6 0x12e40e541c98972 0x5ae0b581c9034e 0x15da0d3c0590e21))) (q (q (w 0x72e0b581c9823a 0x1a941568b4b02b9 0x1f5415285448aef 0x72c2bb83d300b6) (w 0x138c20a41cb82d6 0x37c12242a58a92 0x281c09680010c82 0x151447c40df80b6)) (q (w 0x16c08080df056e 0x574352816b034e 0x56c3b7845881bf 0x17f21e9c133167a) (w 0xb0c479800108e2 0x87410083d311de 0x1a940ae8d0b0d42 0x361c3ee40df81be))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c3f186b9133a 0x118c0008485024a 0xf541e7831309a2 0x14c0268b7d13ea) (w 0x5741528101025e 0x3c2cd8a3b13fa 0x1360e5805b01be 0x1514370816f0e55)) (q (w 0x69c02d8101023e 0x37e0ae804d02d6 0x10cc19682590a25 0xf1c46b838f006e) (w 0x1bd40b7873e823f 0x84431786f08403 0xada108c4d5083e 0xcb609f842f058e))) (q (q (w 0xa8431742118422 0x135420f873b079f 0x804108816f065a 0x5ac0d3805b023e) (w 0x84606f804d0396 0x846108804d1981 0x64c196c5fd0df1 0x64e26884630002)) (q (w 0x65e49a819711f5 0xe141c4858709bd 0x10cc18981970166 0x8440b78193083e) (w 0x72c10e805b0ab6 0x64e0b581a7009a 0xada052c0a5056d 0xe3c0528a030b5e)))) (q (q (q (w 0x5ac0d381930402 0x29606f804d0396 0x64e372816f0e5d 0x1340b581a7014a) (w 0x65e1508560814b 0x1f3c4c58001017a 0xb4414c88048403 0x80420f82a10002)) (q (w 0x8060b581a700b6 0x1f7c2c8858f0bd9 0x2ae4352818a8423 0x77c0be42b7843a) (w 0x178c159825503b2 0x2be410841d9848a 0x5c0ec87e30eda 0xadc15581b70316))) (q (q (w 0x1aac34b846d09be 0x40416882c9024a 0x16ac18183a7027a 0x10bc219831309de) (w 0xb7200bc11d083e 0xfb4198841d0bfa 0x125c28580010912 0x134426a842d08c6)) (q (w 0x29408e8201002e 0x5ac0d3805b01be 0x1d0a00bc04d0396 0x1952052c6f902de) (w 0x342a06fc5fd08e2 0x57c06c801502de 0x69c49286a102ba 0x5e00b804d02d6))))) (q (q (q (q (w 0x262c00080bd0ac1 0x3661008192809b 0x4c00481f51425 0x69c06c813d801e) (w 0x5c0a6812b02d6 0xb9c11a860481b3 0xb4415587951332 0x63c0c580150a56)) (q (w 0x191c0c381f5128e 0xc0c1c2837b0d4a 0x47421983130b56 0x5be1668a3b011e) (w 0x23cc35c83490cd5 0x1a9432381250922 0x12241b38333114a 0x10b42318001092e))) (q (q (w 0x5bc2688a0309aa 0x5be08e808f1476 0x403485fd0149 0x5ac0d380d902de) (w 0x1a60e584d108c6 0x1a2052c9150ca9 0x25644c840698816 0x33641258057054a)) (q (w 0x53409580d900d2 0x24d200bc1cb002e 0x2034c0570496 0x7145c38b3b0caa) (w 0xafc0b18cd503a6 0x69c27080690c06 0xa14125801702d6 0x366152805719b2)))) (q (q (q (w 0x4c0fa8b490555 0xa1406c8009001e 0x5a437240d999b2 0x8ec2ab41938e9e) (w 0x28c40b581a702d2 0x15820b4c01701b2 0xa6c000829901c2 0x2e643a6824705ce)) (q (w 0x28c40b482c111be 0x5ac0d3805b01b2 0xa6c2e140d9802e 0x269c3ea80010ac2) (w 0x1d5418d824b0186 0x16c06c817505de 0x36600b816b034e 0xa6c160866f0fa9))) (q (q (w 0xb9c0d387550186 0x38600b816b00b6 0x97a0b4c6090311 0x30c0cb41b79612) (w 0xb043a787cf0002 0x69c02d80e100ae 0x672070c01702d6 0x89a0cbc0570592)) (q (w 0x30c12286271612 0x65c0d382a10eaa 0x3841288257029a 0x36400b816b00b6) (w 0x58c061817081c3 0x3840b581a700b6 0x285a0b1c0d9029a 0x1d3c219831317be)))))) (q (q (q (q (q (w 0x134425a8bde82e3 0xbbc0b1817182e2 0x12d2070c01701c2 0x105426841638866) (w 0x16c15080e0832f 0x2c5a070c16b034e 0x5ac0d38193011e 0x53407081751462)) (q (w 0x192200bc01701b2 0x22c32040d98b9e 0x354027822703ea 0xa6c313841d017a) (w 0x1a0c49f8245043e 0x152c2858331067a 0x134424484d5011e 0xb340ce40e1886a))) (q (q (w 0x10d407082c91802 0x1d0c32a873e81c3 0x5960b2832c82d7 0x5ac0b285fd0ec5) (w 0x10d4268803908c6 0x59602d801701c2 0x5d60018341172d 0x64e18f830f0dcd)) (q (w 0x64c2ce80d501f5 0x300428a89d702ea 0x312c5ce8bdf1406 0x594199840907fe) (w 0x135402d80e11ae2 0x400b843509a2 0x199c2fe86dc81f7 0x18845a6852d07be)))) (q (q (q (w 0x118c50185b3114a 0x13541ea852d09a2 0x1fea0b2c4350002 0x7d42c485c11b0e) (w 0x4c17988050ffe 0xe40b28009001e 0x13541ea84d108c6 0x5c21a80fb0002)) (q (w 0xb241668c2a8073 0x5c07d803908fa 0xb2416687948073 0x85431f899881f7) (w 0x5d624d825d1886 0x6a43be81510ac1 0xb9c224829b029a 0x2a7c5f4826d02ea))) (q (q (w 0x16c16082d101f6 0x2a6c61a8b37059a 0x416488a5059a 0x59c61240fb802e) (w 0x20a8ccd5166e 0x5441678bbb05da 0xe43aa80170552 0x5d63d180fb0e42)) (q (w 0x5c0ba8a9b166d 0x54454d801682eb 0x1cd20a8c03901f6 0x54c24241938b8e) (w 0x16c0ba8193094e 0x54407d8039057e 0x11ec1c141518002 0x5441538aee82a7))))) (q (q (q (q (w 0x59c39f4175802e 0x20c9c82f0ebe 0x5441658bbb0aa2 0x59c01c81750326) (w 0x4142a2417581f6 0x16c0ba87350faa 0x2ff20bac03901f6 0x28bc5dd41938072)) (q (w 0xa9c0ba87210326 0xe407d801702a2 0x358c07dc151057a 0xdb43a741518072) (w 0x5d6004800f0026 0x3542ce8033000d 0x33c02781988067 0xe407d8ca9002e))) (q (q (w 0xaa42068b98809f 0x3ca067cca9059a 0x3ec65481f30552 0x3ca0c9c0170072) (w 0x64c0cc82fb0682 0x3ec65482cd0066 0x3ce00b81510072 0x13c07980cf01e9)) (q (w 0x32a400b82cd0066 0xce0a8803901f6 0x32a4129828d1849 0x340cc40f384b2) (w 0xa341cf4007800e 0x32a400b80f301b6 0x360a8803901f6 0x20cc37c816d0ec5)))) (q (q (q (w 0x5c06a804e81b7 0xb9c0e682fa809f 0x32a401980af0332 0x13c07e803901f6) (w 0xb34003404f802e 0x2bc0a8804f1736 0x3ec65480170066 0x2824003404f8072)) (q (w 0x32a40a88033015e 0x1e00b803901f6 0xe92019c3f30379 0xcc58b835b081e) (w 0x1694092869713ca 0x16c160867b029a 0x5d40e38ca9001a 0x5c027803901f6))) (q (q (w 0x54400b80cf000e 0x32a2003c03901f6 0x3ec00380db05a2 0x1e00b88d90072) (w 0x532006c51b0ebd 0x351424240179166 0xe600286468067 0x1652027c5d90b4d)) (q (w 0x115c1b540af863e 0xaa468740cf80aa 0x2a6c131864c81ab 0x35417382351a22) (w 0x214c176873d0592 0x36e16187dc81ab 0x1f14168873d02e6 0x1f72079c8d90eba))))))) (q (q (q (q (q (q (w 0x9b439e80f58582 0x3cc42980d505da 0xa4a06ac0010f8a 0x3ce12286271a86) (w 0x3ee06a842b0e31 0x213c37983b70a8d 0x546003824d0496 0x5ce2a3886d0889)) (q (w 0x211c0a8862f109e 0x35438c82a1000e 0x214a07dc0fb0f8a 0x10ac00382d10702) (w 0x54639e80d50e32 0xa54170861104e9 0x1f120bac0c30542 0x64e06a87190c6e))) (q (q (w 0x2b407381250bdd 0x1e1c03b860f0bd6 0xa8407d814d000e 0x1c643e280c30856) (w 0x16442c7810f01aa 0x5340ba88530326 0x1f143ae883701f6 0xb4400380d50e32)) (q (w 0x173439e80f50e7a 0x2b639e8151103e 0x1f7408581df0569 0x214c475843b0586) (w 0x18c41e6832b0c26 0x1e1c2a384450156 0x3ec0a68007106e 0x314056842b0542)))) (q (q (q (w 0x35438c87c50182 0x164c13f85f88183 0x3a2062c4990d4e 0xcac197821b0be2) (w 0x10ac1508445018a 0x1f1406a87190182 0x11e423a8837000e 0x10ac26f80ad08f6)) (q (w 0x2ac3e280d50e32 0x1c06a87190856 0x3541758718818b 0x5144a840e9800e) (w 0x187c2f988eb01ce 0x214c06d8c030c4a 0x30406280e908f6 0x1c64150842b015a))) (q (q (w 0x2b600387c501aa 0x432060c2310299 0x7421140c58222 0x12419c40d58036) (w 0x6e40a54047808e 0x7ac0a640498376 0x39e4dc814c81b7 0x532074c57f0219)) (q (w 0xfec30540f597ba 0x21d440c40fb835e 0xbcc0fa852e8217 0xed42a341118026) (w 0x158c4c08184828b 0x1f1a0a5c1d7033e 0x1ee439487c50ce2 0x5d6117814c82a3))))) (q (q (q (q (w 0x1ecc394844b0f75 0x11320c9c7bf0ed2 0x1ef20ccc5f70722 0x124c3e541938326) (w 0xf7c086819908d2 0x67602b86e08333 0x1ca20d7c60d0ba5 0x11dc1a641bb80de)) (q (w 0x1e41fd41bd8752 0xf6c2c284db0cee 0x71e28b846308ba 0x17da0e5c10901fd) (w 0x1f443ea87df075a 0x139c2748a46839b 0x169c21084f483a7 0x15520ecc1bd095e))) (q (q (w 0x11320efc4870416 0x7ae3e9857f1a1a 0x5320f9c76b05c9 0x3422100c23518e2) (w 0x11942be857b0646 0x10c527844f07d2 0x199c09286ab008a 0x8461dc867f07be)) (q (w 0x12c2f3863906a9 0x114210ac6450102 0x86e34b8421084e 0x1f5c09281cd0c66) (w 0x7363ef87d1075a 0x2ce4257842108a1 0x8ee0e983ad0c66 0x1f8c3e985890be9)))) (q (q (q (w 0x662129c1250d72 0x6661ef8667022e 0x97e09286b90be9 0x9d61b785350669) (w 0x5320c2cacb0309 0x162419f427f8466 0xefc49980ec851b 0xaae20f862e852b)) (q (w 0xace1e383c30d51 0x494319821b0bed 0xbe41ba84508437 0xb766b487d0856f) (w 0xc5402580730b95 0x28c2fb834b0976 0x1f4416e87dd0a8e 0x28e3eb876d0fb6))) (q (q (w 0x1e4a170c49108bd 0x5ec0bf8787145a 0x1f2c25a814882f7 0x15a0bfc8a309a2) (w 0x13141cd82e58fd2 0x6e40bc80fa85d7 0x134425a84ec81f7 0x160a0dcc8a302f3)) (q (w 0x424086848d0202 0x10e439842ef829e 0xc6c0a642f99022 0x64c168819885f7) (w 0x1ecc3dc87bb0f7a 0x1c8c2e486fe8327 0x3ec14941998f16 0x3ee1368c03021e)))))) (q (q (q (q (q (w 0xc0e2d684430b45 0x248c33188eb05f1 0x29041e485a285f3 0x134c50583d8861f) (w 0xb2454d8a9e8627 0x1b8418fc2cd062b 0xcae253819b02da 0x1f2a196c99d0fc5)) (q (w 0x1f143e38c1d145a 0x2b4416432f96e2 0xcbe2de832e8667 0xefc02f83370739) (w 0x4e424582e3091e 0x1ac1a286df05a2 0x132c0f08b710a46 0x53c197820f079a))) (q (q (w 0xb4439d405f824e 0x3444d781050352 0xee4473805f04da 0x301a02fc333065e) (w 0x344171c9af00fa 0x239c02f879d04da 0x144202fc3330772 0x26344d7432f9996)) (q (w 0x9b40688a79066f 0x239c2f1805f065e 0x17e19983b9048a 0x34611e823902f9) (w 0x17e0a6805f0001 0x5f61d28965121d 0x5f43dc85011565 0xc1c51181d7068a)))) (q (q (q (w 0x17c18d833316e2 0x49434b87c70f86 0x1f2c00083cd0996 0x8f6082825a82fb) (w 0x99c25b85050309 0x9540eb8429012e 0x4343b487bf0f86 0xccc0be823d0002)) (q (w 0xa3204bc7c700be 0x49435c884d0a66 0x16041fa83e282fb 0x5f426c81858b0a) (w 0x25e406485d10cbe 0x9b408781170772 0x7742b1423d82f6 0x13642c0838b0a6e))) (q (q (w 0xa4c00d83fb01f6 0x8740bd823d1806 0x44c1dc897911ce 0x9b4646826d021e) (w 0xccc00083b912f2 0x251200dc09700be 0xa0a07dc1ad003a 0x2074426884908d2)) (q (w 0x2ce4614808082f7 0xfac21d85e90bfe 0x25c00d85448103 0x53c168895c8037) (w 0xddc2ae8d08835b 0x118c28e85f71672 0x118422e8321068a 0xf6c27583f50862))))) (q (q (q (q (w 0x9b426c85850b02 0x25e433f81250cda 0x41e684cb0772 0x776080814f041e) (w 0x774107c2d11645 0x15fa0d6c14f035a 0x15140d681dd85a2 0xc6c19980970036)) (q (w 0x2ce200dc00700be 0xb841af880f038e 0x44c08088a504da 0x19b44248783021e) (w 0xb441dc8979024a 0x1f0c0a7895d0002 0x17e00d882b10f6 0x9b404bc1d70561))) (q (q (w 0x7bc5e982450bc6 0x2f4a0d6c01b114a 0xc9404041c7812e 0x1ee413b807910b6) (w 0x1f2c170834506be 0x1efc3b487c71996 0xf7c3368657035a 0x6c10e88a50802)) (q (w 0x20608781130202 0x3ee1dc867f01f5 0x17da040c0810001 0x143c0d6c3b3056e) (w 0xa3c63f862f07f2 0xc5c0c2894509ca 0x18342e8864b0cbe 0x324280823b10ba)))) (q (q (q (w 0x16940878113022e 0x49435586970cda 0x9b41dc89790cfe 0x8c41658452847b) (w 0x145c11e8293033e 0x83c13683b911ce 0x53c18680ed0642 0x28f4080876f00be)) (q (w 0x96c00d88a50102 0x2040ee8081020a 0x9b40e3405f8002 0x7bc45282d10f7a) (w 0x9142f181050e6a 0x17e00d805f0002 0x7bc5e981d704a9 0x20600d805f114a))) (q (q (w 0x145c16f823b0f71 0x1f0c3e380810b4a 0x10043368697090a 0x206000805f0036) (w 0x17c04085450f79 0x109c12085428103 0x2241b8833508ca 0x8541db84ad1852)) (q (w 0x64c280838d0422 0x6420086970cda 0x11bc3b487bf0f86 0x43424287bd0f76) (w 0x12143e38517043a 0x4040805f0036 0x1f4603829280bf 0x229404682e28103)))))))) (q (q (q (q (q (q (w 0xee4473826d0036 0x64e242805f029a 0x239c0a68117066d 0x64c242826d0772) (w 0x32ba0c9c00100be 0x71e0a78ccb011a 0x109c0a241dd829a 0x2b0c025843a828b)) (q (w 0xa541f781450b4e 0x14f404687bb08de 0x1ee436f807700e2 0x22940ee807d00d6) (w 0x1efc3db814d0a2e 0x17c3de87c70ed2 0x6e00381930036 0x13644ae85c90e2d))) (q (q (w 0x6642e8865f030a 0x156c0a780c90186 0x43c08b810504da 0x43e5e3829280bf) (w 0xee4473897900be 0xccc02fc26d049a 0x75c1f441858036 0x9b40c2822f0327)) (q (w 0xce20c2c01b049a 0x6440eb802b15a6 0x228c093822f0462 0xae5b8824d1996) (w 0xfbc1b9832715bd 0x158c19c84231782 0x3340eb819f0882 0x64451822f0462)))) (q (q (q (w 0x19fc015810d00da 0x1efc5b886df0772 0xccc0c287c30f6e 0xae000801b049a) (w 0x9b402f81931165 0x6164c0856280bf 0x1f0c50f814b1165 0x2bba02fc24d00be)) (q (w 0x17c000414b8536 0xae199801b0056 0x284202fc5bf0299 0x53c5e08caf1906) (w 0x2140654191829a 0x194c03e8352810b 0x1da408b81130ba2 0x7843e1856306e6))) (q (q (w 0xf9c08a87b88197 0x6440d580cb00fa 0xee419c85310cfe 0x5340f08b710ac6) (w 0xac000805f0f86 0x313a015c01b0666 0x178c00d826d049a 0x239c087405f848a)) (q (w 0x17c00040cb8772 0xd7c0f982d680bf 0x5ca087cae90ede 0x93408788a30296) (w 0x1724382842b0202 0x332c45281050e52 0x17e02f801b0056 0x178c11781d70569))))) (q (q (q (q (w 0x17c00d824d048a 0xa4c046898c80bf 0x239c0ab814d0102 0x9b445281170772) (w 0x4015805f090a 0x53445281c68103 0x1eec03183a0821f 0x1ee436f808d0796)) (q (w 0x199c087807d00d6 0x229448883df0f96 0x6c02f8081029a 0x16f40a6402b8056) (w 0x17e3de83330636 0x172438880c30195 0x2c72031c7bd049a 0x1cd4031814d011a))) (q (q (w 0x22940a781050216 0xac02f87bd04da 0x12143de401b8036 0x1c000801b0056) (w 0x147413781308037 0xf6c1a285850672 0x1f4c231845d08be 0x1ecc3e880a31672)) (q (w 0x25e4092866d0faa 0x1f7c1e684cb0772 0x1f6c3ee80d51b06 0xc9c309402b8036) (w 0x46c2b38bc11852 0x9bc0cf86450876 0x10fc09380f3138a 0x494336876d0fae)))) (q (q (q (w 0x11c10e83b90cfe 0x1f6c3ee80d51b06 0x109c0d0405f871a 0x19142e580891852) (w 0xe3402f87d3018a 0x11c0ab80d50056 0x1f6c3b687d71b06 0x19b43ee87d50f66)) (q (w 0x87400d87df024a 0x1912015c0010202 0x1f6a023c4ad01f6 0x346202fc7dd0ade) (w 0xfc13d856307f6 0x8cc4e2845303ae 0x17c0cf81a50462 0x1f743ed876d0fae))) (q (q (w 0x3243ef83b90cfe 0xac3d9810d018e 0xc5a015c0010036 0xfe06480c701b2) (w 0x1dc1378265052d 0x17e1dc88e70526 0xee433f856f0fb9 0x43ed87b30352)) (q (w 0x6c3ef802b029a 0x66c18f84a68057 0xac0b686e1029e 0x1b82015c01b0faa) (w 0x330c03584ff1912 0x2f02031c14f0ae6 0x8bc0cf81d7030a 0x18c0a6824d0462)))))) (q (q (q (q (q (w 0x19fc3ee87db0002 0xae015801b0772 0x143a031ca59044d 0x1f4c1f7846f028a) (w 0x14f4306808d052a 0x1b840ab80711986 0x1f3c0a7821d00d6 0xac3ea876d0fae)) (q (w 0x6c3d987df114a 0x51401f89448103 0x7aa044c3b90cfe 0x1144bf86e1062a) (w 0x2514044831100c2 0x1f543ed876d071a 0xee433f86670fbe 0x7bc3d980c30e0e))) (q (q (w 0xf7c0158081029a 0x7640e640898036 0x1f4403980a38876 0x1f6c3b687d70112) (w 0x19b401585170faa 0x1ecc06380c9024a 0x1a5c0d640898036 0x92c37040d9824a)) (q (w 0x143c30680610462 0x18bc1fc858901b2 0x1db43eb847f028a 0x428b87d50fb6) (w 0x53409286ab0fbe 0xa3c0cf802b0102 0x18600d87b30112 0x1db416880470fc5)))) (q (q (q (w 0x87433687d50fb6 0x178431d87d3018a 0x4043e785a107be 0x434020838d0056) (w 0x6c3d987df024a 0xa84383404780c2 0x6a40438227063e 0x168431d8047029a)) (q (w 0x1ecc3ed87cf029e 0xf7c2f080010056 0x43408083b911ce 0x28a023c01b00c2) (w 0x1b8412580cb04de 0x330c0368079029a 0x43402080470fa2 0x1db43eb814f00c2))) (q (q (w 0x145c3ea87b30fb6 0x49433680010056 0x53c3ea832b0036 0xd7c09c40478036) (w 0xe9c2fb84631a1a 0x172411780cd03ee 0x11c3ea814f049a 0x1ecc06187070056)) (q (w 0x1c451a40618036 0x1f4c3f1846f144e 0x534046891102ae 0x1f543b6838d00c2) (w 0x11c452802b0a2e 0x31c06483df0cce 0x5da030c01b0f66 0x1b43708a9b13e6))))) (q (q (q (q (w 0x11c01587cf049a 0x1f443d980c30e0e 0x1f440e8801b00c2 0x18a015c01b00c2) (w 0x1ecc1268231033e 0xac1dc88e7008e 0x13fc27d402b8036 0x1ac3708c890796)) (q (w 0xac0a681a91986 0x1f6c0a783b90cfe 0x1c023801b0f66 0xae18e82d28037) (w 0x2dbc0e1841d16fa 0x16b40b28435058e 0x2f412184370152 0x1ecc3e7801b029e))) (q (q (w 0x1861e78706808f 0x4042d0808f0c75 0x1f3c00d8047021a 0x1852040c3df0bc2) (w 0x19ec0f78a9f054e 0x1ecc1218435017a 0x1122044c1d10036 0x92c0f781b1050a)) (q (w 0x1b84051cc5719b2 0x1f4403e806d029a 0x29b449540818102 0x3161af85270396) (w 0x6c0a78109093e 0xac20e40c7914a 0x70c4c583c1027e 0xc3c21a84d509a2)))) (q (q (q (w 0xae05e801b0486 0x178c1a380ff0f95 0xf7c12286b90cce 0x1bc3dd8729024a) (w 0x6c01587b70172 0x23a064c0c70102 0x6c08b857f0fd2 0x20406380c9021a)) (q (w 0xc0c12140c78002 0x2d1c0c040c98036 0x2e541ec833d0662 0x10d407084d51406) (w 0x6c0a782430b66 0x2e40dc40cb817a 0x6c0a781090196 0x52400880ba819b))) (q (w 0x156405dc2cb093a 0x2f44c5867b03de 0x90c21a8a0309aa 0x3ee2a9816481b3) (w 0x53403e8b1508fa 0x10d44c584d101b2 0x2f400d814f0486 0x36606380cd114a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(2,8855450546118566215735),(3,33),(6,113648325283739071741886494),(8,98967590600851),(10,657604719695413264),(11,132502560841774),(13,15033909279),(16,56220806644775441016283158),(17,815243352043864208),(21,932347381138317335),(22,932336392398241927),(25,8043492070648114012215),(27,1085491219214647472),(28,72543850833281343355224119),(29,132505648341149),(30,128103306305670),(31,193140409412957761349448032266),(35,932347381339643927),(36,1360118426701742121),(37,409868250168680467),(38,972884725855617079),(39,247613398103517349159771635746),(40,71636529590043332133920904),(43,123708078530705),(44,15100739608),(45,442401),(46,66498447057536491931697290),(47,19109822904840388723010964683852341270),(48,56220658931242052975280183),(49,1396212645199396886),(51,15772016779),(52,76170628544355401341272209),(55,15100780598),(58,1085491219952844953),(61,15772237867),(64,1058448170906026015),(66,136129065463146915423031930185143363387398),(67,554663030919919803778461982742),(68,8670807427608782037015),(69,93465401024551),(70,8670987648569691291822),(71,123708951249053),(72,123708548259985),(73,168799163856272483143475468774585410043938),(75,172634801659954),(76,4612194978516896579613),(79,777520043248326983419626479671),(81,15772016785),(82,47152719168965050863411255),(83,14832787611),(84,1013423728632242329),(85,53332488683552),(86,15704342625),(87,66801121454999589233016966),(88,7969952807728494829704),(89,139103322112194),(92,123709621690422),(93,5132006769542414184906328661762198),(95,87414932955186),(96,11812519982),(98,4868360205007475859943340109152414),(99,8855495615104952827935),(100,66196326449748049052033047),(101,594277415146538791853212557335),(102,72543629778625820803457047),(103,1053958324973297819),(104,2292159891054181044835429782732806),(106,63229100089351),(108,594282250111591631031411925015),(109,102815948431406),(110,119307481538614),(111,702630269064978523),(112,8301746488232354381879),(113,68727195181163),(115,1417262),(116,8043618171432110120982),(117,927820691297132586),(118,116561924391106),(119,14563565622),(120,65289742819552418518474886),(121,70729023424457031457062934),(122,132506923261998),(123,1139543211977146562),(125,8301908618368896934033),(127,1139534415280070850),(132,1013430325769355422),(134,17594266632214),(136,1058470170333364358),(142,10671595667),(143,132506252337346),(146,413),(147,14698537099),(149,12550791327),(150,8080511661237051899962),(157,981871590655615111),(158,13087662225),(159,1013426478418354370),(161,6494028626000872611978),(162,62128917127200),(163,8670987648019868516461),(166,1425454),(168,594281948618191176394491740192),(169,563013182588461085),(170,60149737269758787654810196241998233606),(172,1288047087694594070),(176,1080984319642722416),(177,15101141137),(178,76170628544340006903423121),(180,247603725626923168463912689682),(181,1135039057962623004),(183,8301908618918719848592),(184,123705662513182),(186,11812552750),(188,1013430327178707089),(189,9298239996914131845217),(190,1134970335600140390),(191,68010047274610917791678495),(193,873792345753075846),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(202,871585958248666644077842006032),(203,123709823664273),(206,8301908633762126053392),(209,8892384608998594437216),(211,10201333784),(215,2028377149487147582856308617043978),(217,11678318759),(218,11275657350),(219,8264573720826032283670),(221,15099936796),(222,12987070831176561827872),(223,1139533863376511072),(224,8302021240249109831878),(228,123155973906528),(231,9335137998015014060238),(233,1657386792058101839),(239,16980386011),(242,87421711597622),(243,9774940824157369249809953751065154881345405730826),(244,129205704024239),(246,1013430326574727322),(247,15772016813),(250,94018043199622),(253,837765199746654367),(254,1053937981860438154),(255,770202955172765751),(256,93461777072167),(257,517946396431958042),(258,6368939089060275454118814315561000),(261,139103322202307),(265,70727547518295753483665455),(267,4612167953620597448730),(268,936841640957542535),(269,2515298597342020327991738079240224),(271,72543851193611650849718416),(273,517972787999858737),(275,1396146674501730326),(276,139104395993282),(277,7505377983706775189520537713655858),(278,15101272118),(283,139104395993307),(289,1013393482733314071),(290,432),(295,132506856153263),(297,9298140900130680479802),(301,16978984988),(303,68727262158939),(305,16174620825),(308,487303293079914278590975320297710477918215),(309,4612203982968177778714),(313,34456525915544701768908806),(314,111234531356220838533414989),(315,1080987069696376886),(316,12081062034),(319,11409866798),(320,34758794277436860271902742),(321,68727060914268),(323,76473450479738995181469900),(328,1396146674501828646),(329,1396146124410372118),(331,264949393471234821048244518918),(332,68727194976312),(337,8154420253965228908694),(338,139103321997457),(341,119304595759160),(345,1135039612953829583),(355,1013430327178813634),(361,547234787217611050929297162374),(362,62129386946608),(363,1135036313412165786),(364,8670924591576965587083),(365,132506252230801),(366,8855364999164914704442),(370,1013429773463068762),(372,132505043869831),(373,37388959456823103690532057796210532374),(374,68727195050013),(375,557139213967941278391618232342),(380,1032512722525215793708379258939),(381,128657893621806),(386,72846451619433276740608177),(387,4612203994514123972650),(389,16175046861),(391,15101190289),(393,8855450586256848289936),(396,1585320401323098144),(397,128657894269024),(401,13873563895874768879689),(404,1657386792527724592),(406,114857250860134581490384954),(409,15705309290),(410,1657386792527921232),(412,58830449360938),(413,208915598770268),(419,940939013525403965817992208413),(423,13355924648407215857675),(424,1282438506385870561152142138621458365651607581),(427,1058466873409265803),(428,67705601940171652054917151),(430,1085496717511073962),(432,927825091356991543),(434,7600716163088030679087),(436,8855491060922825105507),(437,1053962173263995018),(440,1657386792259289136),(447,76170591758938250271784990),(448,563003285842886688),(451,788216806745776158),(455,132506252443842),(458,13208377720165357969483),(459,454633859523945114543345161980447652306971),(460,1053925882802413623),(461,65894057876106442438860822),(469,1008893737839968352),(476,420),(478,139103322202265),(481,1135039612953682121),(482,7637740268270436630666),(486,416),(487,508963388647727129),(491,9335110970919221928130),(495,428),(498,424),(499,70729023419956734390951962),(509,1823976541990764550),(510,1053944579198673034),(512,3383355),(513,208923115102324),(514,9335110970918752026818),(520,247603725516224686323537100806),(521,9335038905077705801922),(523,9003002016999626956948),(529,517972787932479526),(530,63779392733266),(534,139103322177693),(539,1139534414675984537),(540,940939013525403961419945697309),(541,1841990940500246534),(542,98967926202503),(544,1085484072456282306),(546,6980042808),(547,563013182588461147),(550,1558296054712582170),(551,1558295504352788506),(557,3579078221850168524829),(563,26391433527334),(565,1711487715638222956),(569,1013430875457790097),(576,76170997614356407949959249),(577,76171182131343340566995082),(578,63225878470682),(584,9298240006267967611082),(586,65893098771575330949005467),(589,98967590625448),(592,102815746965650),(593,409860003831472150),(594,1135030266232520860),(597,13577312601639481630737),(598,106390084321065885076029457),(599,1585320400450560032),(600,12986944727088460570656),(601,16174719121),(605,960673812940915499691307376719),(606,1139534415347196098),(607,98967791927435),(608,1612345298024587305),(609,1612416773058781282),(611,911196410293036462894704099358),(612,911200040096166688525549699102),(613,3416427),(614,8855364980473217122336),(622,13872663175949965525022),(631,1013431426757443741),(632,1139534414676066498),(633,102266259726495),(644,76170591758938245439946782),(645,1013431425616593053),(646,7464550728467797728579036809797680),(647,1747451636638908488),(648,58827831894042),(652,98967791960232),(655,14021182889409192493113),(656,1135030266030686304),(671,309519165997517732022256468002),(672,65893357062023359596052636),(674,3959873562),(675,53332220182560),(676,1139534415279964305),(677,1085491218274820249),(678,123709018439874),(679,1135030261601239129),(687,9298244482924861915281),(689,517973337956999210),(690,8634004031248475471914),(691,8633913959253377761318),(692,896339316432751875460639875102),(693,1085497817961980074),(695,13208386732862775025702),(696,57180510674969),(697,108207494769468566795665455),(700,72543814246066556087255072),(703,981886983817388059),(714,995414278193504406),(716,9335110970919087521945),(718,101716369547399),(719,8892389116998886039746),(720,1058466322848432282),(723,1837523629186318408),(724,1085484072321990850),(727,1085491219952926914),(728,1085491220019953817),(729,1013430325701976209),(730,1013424279059447961),(731,1013428677307285661),(732,85219332284463),(733,9298240005718076661856),(738,11812593836),(741,1751918947952836614),(742,14698143901),(743,1769933346462318598),(746,698121168120897578),(747,563012083009781840),(748,15089887040847405711394),(749,1053944579131490459),(750,16174669976),(751,9298240006267967594703),(752,3514655),(753,3547451),(754,85219869155383),(762,1711436585662947419),(763,53332488618016),(765,13356040359),(766,8389550172),(767,15053106169082507141192),(768,138546787524713),(769,842269348190101534),(771,941321049181347888),(774,14351814606019314769930),(779,3481903),(780,3547439),(781,1134993977180651567),(782,1695939),(785,1085491219147604166),(787,3547447),(788,138554571948088),(789,1693417238075727897),(790,129207784136843),(791,62129319903288),(793,508960090113040416),(794,62129319837744),(797,86446239720617418101612566),(798,96768432398353),(800,80273610948710),(801,563003285104230429),(803,1080944184179867760),(807,563013732344275036),(808,76171181784504590567866398),(811,3514703),(812,20605366676720917908702815054700265506),(813,76170591488721168286089246),(814,481917599413035034),(816,563013181245939737),(818,56220880265122948694917146),(819,3514715),(820,1630361895557636173),(821,1053922586415644778),(825,76171182131329593450250374),(826,11437697461266552389687),(828,12349218862),(829,11745435801),(831,3449191),(832,716155360390094902),(834,129207784259693),(836,208915598827612),(844,8855364983771751915550),(847,3481963),(850,1302663),(855,13208332681418425950255),(856,9298244509316631068872),(877,113261375897744),(931,1053958323832209555),(932,11812544679),(946,9298244509318241714379),(962,1302555),(968,65289816507438526236926088),(970,1135006073687965820),(972,13893214406),(974,113253321924639),(982,986403780672577695),(1028,11585266932798737309746),(1053,594245071879327059109264850984),(1058,8043708259925788049435),(1072,113812742332555),(1080,8855279415932480438384),(1084,1693417239149863000),(1086,896344759624742151614636867626),(1087,131948911910951),(1088,129207784169611),(1090,102816485294234),(1091,9298240005716868702286),(1095,4868055632764935815341953088061480),(1096,8855148803293056737310),(1098,3481959),(1100,98967590600758),(1102,1666400589322141778),(1103,107212048482320),(1104,13892149319),(1105,113259361779743),(1106,227),(1116,11142297321521979711530),(1120,1302675),(1122,10671562887),(1132,1302681),(1133,10671571097),(1136,3514721),(1138,132506252411081),(1139,3449143),(1143,981864992377716826),(1144,1715922041670549530),(1145,1134987379708313724),(1146,1008886590141939808),(1147,837749804301860922),(1157,8634058098081557733406),(1158,14765744323),(1159,11745443974),(1160,9335137998015013798062),(1161,14020088509751603503133),(1165,80273610948662),(1166,132506252337354),(1172,842260551895662682),(1174,1135020363647705166),(1178,1135009372491186328),(1186,1612350795918393382),(1187,927821796849270862),(1188,11745444009),(1189,8633787858466026315806),(1191,1053965465825337440),(1201,1135030266030686301),(1205,1139534415548522690),(1212,3449203),(1215,129207314800838),(1218,13960339591),(1219,16174669990),(1222,119852807610407),(1223,8633918497494601515146),(1228,1053941280395296874),(1229,9298244509314483323048),(1242,7969822199492084179094),(1244,1433773),(1246,1134993975368638494),(1247,1630414672786972770),(1250,1053944579131490442),(1253,1666400589322010674),(1256,11745443991),(1265,1085497267669557417),(1267,990912328639144083),(1273,1482928),(1275,995415378645057723),(1278,14698143883),(1281,15101264077),(1282,10671579283),(1283,14698143891),(1287,79168461463583),(1289,11745443985),(1297,13356005721448725102666),(1299,12765709902292852490266),(1307,8670987648019868237962),(1311,1139539913509298381),(1312,123709823770769),(1315,13577312604388730871887),(1326,1612416766616059942),(1328,113813010128967),(1329,62871669684270893469147274),(1331,16174940329),(1335,1612350795918622790),(1341,1058469622188753101),(1342,1302551),(1350,10671538203),(1352,15101239504),(1356,104576695564619044209549341),(1357,11342651537),(1359,837768498281513018),(1360,12987070831177165439005),(1368,1085497266461343889),(1371,1855545175863656528),(1373,114363101438023),(1378,129207314809039),(1379,9298244509318241714383),(1380,132506990543023),(1382,1139543212648169617),(1383,711654512695975969),(1384,8670987639222433071242),(1389,13651113095330338922551),(1390,837748700830187551),(1394,102816082509963),(1396,1085496717980950733),(1397,16174669994),(1399,16174743697),(1400,873794544776331398),(1401,927840490828922958),(1403,1058470171944542378),(1404,8855274904080005603375),(1406,11437499272096421175334),(1407,113262785183791),(1408,138554573168844),(1412,123151745146919),(1416,13651113095330943262770),(1417,86871082917935),(1419,113260302041135),(1427,1085496717980573866),(1429,1135039063265132714),(1430,132506923172013),(1435,810742502202261534),(1436,12987016787981905813536),(1439,711652310518538270),(1441,1711436585663078508),(1442,12416573609),(1445,8264857502583775559738),(1449,8264979100320718872634),(1450,8634067138824709456076),(1454,11745353782),(1457,1135026963334570077),(1459,138548129734672),(1463,9298172442927037055132),(1464,128650578780214),(1465,6494028618853308776584),(1467,71032730812578761746538634),(1470,1135030815786868892),(1473,12987070831177367224352),(1477,12765628834750780792858),(1478,990912328639144093),(1479,13355929156955920621615),(1480,9298167939323516395550),(1482,1080981022584717456),(1484,92369581219870),(1486,132506252288153),(1487,1085466478122352670),(1488,1085491219281461295),(1490,132503232192566),(1491,1080977166776803382),(1492,111611974221965),(1500,128657693171867),(1503,96217670443142),(1506,8633913992795529773191),(1509,14020088508102268903453),(1511,9298145403734670540959),(1512,129207314800841),(1519,1013431425616298014),(1524,1135006073687965813),(1525,1062978719843836079),(1528,138554572185712),(1533,114363102224523),(1535,123157852962846),(1536,123709555024025),(1537,11437499272096421175318),(1539,113254932537383),(1546,837748700830187567),(1551,106390084321065885076414496),(1553,67707889381477186628796509),(1560,12765583798203610259485),(1562,98967590600806),(1563,981871589849776175),(1565,1085495067438088337),(1570,1558330689396105290),(1571,1053900590612340775),(1572,109412398870107956040917039),(1573,16175079631),(1576,1058470171944280203),(1577,1630431714076123171),(1579,11745239174),(1582,1414189110826254383),(1585,12765561280205473407005),(1591,1053962173465092266),(1595,563003285842821152),(1600,120407193993244),(1604,132506722099345),(1606,13651725653608265285682),(1612,132506252443793),(1614,15100223569),(1623,113260301303855),(1637,981886976972283931),(1638,8670987635374142374026),(1639,995412625906122888),(1642,810742502202245148),(1644,12349464721),(1645,111230030823565154772009007),(1647,108203104088588605979025455),(1656,981883686357368922),(1661,837753100084912186),(1663,9335137998012329345196),(1664,1139543212647989422),(1665,8634067138824441004115),(1666,936857584748593199),(1669,842260551895662620),(1670,8265123232005697019962),(1673,1085496717980688557),(1675,9298240006267967332527),(1680,139104395944141),(1681,7600869300870537527440),(1690,981870487519322139),(1696,1711436585595789341),(1698,981871590654828571),(1699,104576031414278396255363101),(1700,76171182131347190535807123),(1701,932341339932147846),(1707,856725236946700783730016108570),(1708,109412029908202684592807978),(1711,1053962173464789127),(1719,8892141386029535010846),(1721,1139534415615557660),(1727,1612345298024603689),(1729,1053944575104409658),(1730,91277847448039477437923375),(1731,15772237994),(1732,9298244509316631093448),(1736,1058466322848080019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec394834702fd 0x3643db80b900de 0x1ae433385e3019a 0x6c20083df048a) (w 0x2e600080c70102 0xa4c0cf80970465 0x178c1dc88e704da 0x4140dd8097848a)) (q (w 0x6c177810d029a 0xb942bf40cd8002 0x6c08684a30736 0x20406380b9019a) (w 0x229457485ae8103 0x53c00d80810212 0x204625801a8173 0x152c03486e0818f))) (q (q (w 0x17840a6863b00da 0x1f441ef808900fa 0x2e445281cf0036 0x1672044c081018e) (w 0xc1415182d3165a 0x10d40b284d516de 0x90c5ce854b0b62 0xa02066c14f017a)) (q (w 0x334044854b0afe 0x2e445280c7039e 0x3a206cc01b0102 0x33406c805905d6) (w 0x2e445281cf0036 0x1660448081018e 0x1ca43e5847104d5 0x16403787bb1996)))) (q (q (q (w 0x22940e7801b0112 0x16604080c70172 0x206004800f0221 0x16600088a500b2) (w 0x162044c2f70101 0x40402e4059800e 0xac1dd8407021a 0x134409f8127061e)) (q (w 0x17600d848909a6 0x1743e8806d0339 0x26fa02ec7b30036 0xc440c483a50a6e) (w 0x9cc6c185671afe 0x3364370806507f6 0x67c113829b04fa 0x43404d8103138a))) (q (q (w 0x189c093802b01e6 0x132c1dc867f048a 0x1f6c3b687d7079a 0x19602c87dd0f66) (w 0x92c62b89b91789 0x1f4403686e10137 0x1f7c02e872b00ca 0x4040f6405d80b2)) (q (w 0x8b400d802b021a 0x2032c01b058e 0x19402e80cb012e 0x17404d88a280bb) (w 0x176003805900ca 0x82032c08f0035 0x1442010c01b061e 0x3243e28729020a))))) (q (q (q (q (w 0x19402c8021008e 0x86003805d029a 0x53400d80cb05dd 0x5343ce802100ba) (w 0x86003802100ba 0xe3a02ec01b1896 0x25e00d80210912 0x1b6c04dc24d1269)) (q (w 0x1d40a782370abe 0x25c00d805d0042 0x1f6c03087de8043 0x18621a824280bb) (w 0x3fa015c02b0219 0x1ca421c87cb045a 0x11c01587c50f76 0x43433385e30d72))) (q (q (w 0x1641ef8245024a 0x194010857f0036 0x15c00d402b800e 0x53c0708242808f) (w 0x2112032c01b00de 0x1940ac839b15ba 0xac010814f008e 0x11e00383df0bc2)) (q (w 0x53c08680fb0485 0x84023857f0036 0x2e2c231819680cb 0x1eec3dc83df0cce) (w 0x16400d80650f8a 0x84023857f0056 0x12a416780ba80cb 0x1354501867b172a)))) (q (q (q (w 0x90c03083e709a2 0x6c08680bd0002 0x11c2bf802b00b2 0x19445180650042) (w 0x205a015c0070056 0x6a02cc80705f2 0x1072032c02b05b6 0xffc66782d3004a)) (q (w 0x134447280f716de 0x43405e80610486 0x8401580470afe 0x19445180650036) (w 0x1c00d802b1896 0x1b92010c61d0037 0x1f4036814d1426 0x3c004801303ea))) (q (q (w 0x9401087e6804b 0xb441bf401b8036 0x173c2f34021870e 0x46400cc01900fe) (w 0x56c3a2874d0ea6 0xe3400d80bd012a 0x342012c1010106 0x22e4024823904d2)) (q (w 0xa4c13e826d055e 0x4640a681a9044e 0x1d6c3a9875f0042 0x5743ab87450e9a) (w 0x91431386190036 0xae08083b90cfe 0x11e00d815d0e99 0x14c43b18b910675)))))) (q (q (q (q (q (w 0x9741e58ab1159a 0x1ae400d815d0056 0x9428b8101024a 0x57402385a11a8a) (w 0x92c1fe40258202 0x10404a80188057 0x6a46c2823500c6 0x49c0158019829a)) (q (w 0x1d141c68083008e 0x57400d875b0eba 0x8400c40418202 0x18643ad80411a8a) (w 0x20c02382450c4e 0x943ae8745071a 0x66080815d0036 0x19e44bf81c50bf5))) (q (q (w 0x8610e824b0462 0x23426b86af0eb5 0x6c1dc867f029a 0x864bf80210622) (w 0x104c1e580290ce5 0x36445628bd112fe 0xd7c010815f0832 0x12143a64021824e)) (q (w 0x9600c80010036 0x1294430841705b1 0xb2c144828b0282 0x95c1288a9f0592) (w 0x6a4113829b05ce 0x57c05080bd0fb6 0x189c051814d02ba 0x15140128021048a)))) (q (q (q (w 0x6c33240218032 0x5341998019004b 0xa601081270056 0x1974020c6a50259) (w 0x49c015814d0666 0x8400c802902ba 0x2d1414284be8053 0xae0a686790056)) (q (w 0x9601580250665 0xb241658b530659 0x95c12887df153e 0x1f6a023c2e704ba) (w 0x11c14d82270352 0x1ae412286270fa6 0x2f40158333024a 0xac012851102be))) (q (q (w 0x8419980190052 0x1d3403d82028033 0x1684080800106be 0x2b2444840218036) (w 0x14742fb8531074e 0x118422e834508c6 0xee44bc858507b6 0x1d6a012c3cd0996)) (q (w 0x9b40a680251296 0x178c62e801b0e9a 0x1d341368101048a 0xe1c37e40258036) (w 0x26f4176862b0e42 0x9b462e40298ec6 0x6c01287548057 0x6401080010666))))) (q (q (q (q (w 0x8600d874d0a8a 0x960af841b12fd 0x57446083c50bb5 0x106020815c808f) (w 0xccc12285e30056 0x49c0128047029a 0xca010c0210002 0xa400d874d05a2)) (q (w 0x6c09286ab029a 0x116c1688720804b 0x1d543a68d011122 0xce10e801b0ea6) (w 0x3b45cf83430ae9 0x3f407c80b7016a 0x2bf414d80e50dfa 0x1d6c04381a9017a))) (q (q (w 0xec20f801b0e9a 0x1d7c20f83a70e42 0x12b45c18c77068e 0x199c01280330ec6) (w 0x178c31383df11c2 0x1d3409286b9048a 0x1b5c01087530eaa 0x9600080190036)) (q (w 0x1d540a682d10051 0x24c35740338036 0x15a426c81a90077 0x132c1dc867f0eb6) (w 0x7843a28757079a 0x351462e80328093 0x9142f1826d090a 0x6c3a681250d56)))) (q (q (q (w 0x8401280010666 0x19c35281f4804b 0xc5df403393a2 0x23040af8033008e) (w 0x1a14194400382ba 0x1f7c45c83b703ae 0x22943ed891115f2 0x91430c86e1029a)) (q (w 0x1b52019c1250d2e 0x186168873f0956 0x184320811d0e75 0xd141b18cdb1862) (w 0xb3c0fd86a51b0e 0x199c4528911029a 0xcc092869707be 0x29f40db40338006))) (q (q (w 0xcc3ea826d029a 0x162412f40338006 0x263453e829280c3 0x17940ad406384da) (w 0x1961368293017a 0x6a4426806100c5 0x94c122862700ca 0x940198003029a)) (q (w 0x1cd203dc0190042 0x206441983470392 0x199c019807b0faa 0x1ae412285e307be) (w 0x840128019024a 0x151c46c8cfa8033 0xc441d183a70043 0x19fc6c187db0d5e))))))) (q (q (q (q (q (q (w 0x178c0a6802b0772 0xccc01587d5048a 0x9142f18003029a 0xe00080250032) (w 0x5746378053008d 0x962dc815c8033 0xce46080671a95 0x2444029c24d0b89)) (q (w 0x281c352891a80f7 0xc093801b0e96 0x30c40f2872880ff 0x2d743d98ad1068a) (w 0x2204352801b0e96 0x6c3a587bb114a 0x20e1ef86670f7a 0x532043c68102bd))) (q (q (w 0xccc00c808d804a 0x6c3a587b30106 0x86a001c00300fe 0xa203fc7570b4a) (w 0x6c3a684010d56 0x1bf44da8b988053 0x2f414d80e505ce 0x5340d4829315fa)) (q (w 0x189c3a6826d0052 0x196c20f801b048a 0x1d7c34c863300fe 0x6c3aa87510eb6) (w 0xb7410d40298a2e 0x1f5c3e887db0fbe 0x236426640838b4a 0x281c3528af08127)))) (q (q (q (w 0x190204ac8a518a2 0x118c1ab8a070d4a 0x301c43f81a91672 0x20c0328095029a) (w 0xf7c12288e10c4e 0x20e00180290a2e 0x5340df829b017d 0x91431380651612)) (q (w 0xa404187d504da 0x314424140838006 0xc0418029114a 0x23dc0d480648107) (w 0x25e35280958c82 0x27f41228627140e 0x20c0a680030052 0x1ee167807a8053))) (q (q (w 0x1bf416682c91add 0x26f4176862b0e42 0x20e3b184010d56 0x1ec00d874d0eaa) (w 0x27cc5e740a1914a 0x532051c1ef049a 0x189c50380a3012e 0x27f4452807b048a)) (q (w 0x1422014c0290142 0x1d6c3af869900fe 0x145c00d87550ea2 0x34342ea815a80f7) (w 0x7d4049811d01ae 0x19c3528a3703ae 0x229451b407f914a 0x25e67d85788127))))) (q (q (q (q (w 0x24e27988810125 0xa403d88a500fe 0x18c3e9407f8006 0x1752031c2450c4e) (w 0xeac51b815b03ae 0x194584814d00ce 0x2861228627114a 0x28e03386a511e9)) (q (w 0x1ec03f80a10fa9 0x1d3203dc0290006 0x94a03fc01b0106 0x73c12682e7013e) (w 0x9142f18627114a 0x73c03f88a50126 0x28c0a6407f914a 0x19439a8b09023a))) (q (q (w 0x199c31385e3068e 0x10041ef82450d72 0x1d543ea88191066 0x22940e7801b00fe) (w 0xa6001802900f6 0x176203dc7850909 0x291c2d3858d0a6e 0x1304334858107ee)) (q (w 0x18cc59c8501028a 0x1d6c3af826d1296 0x1d5c3a2874d0ea2 0x49434b83df11c2) (w 0x132c1dc89790cfe 0x236404b407f879a 0x6c199807f00f6 0x2c4203dc0290006)))) (q (q (q (w 0x2e3a03fc80f125a 0x2c240f08c490076 0xc6c415894f029a 0x209c3ea877b105e) (w 0x132c1dc867f0666 0xee014807b079a 0xb3c02480530299 0x1d343aa80830b4a)) (q (w 0x1092024c3330036 0x17dc2cb84631a06 0x840d140538a8e 0x2bac0a686af0726) (w 0x1043e98d5903ae 0x132c1dc867f0666 0x1f6c3e88049079a 0x67c4c340219b06))) (q (q (w 0x840158065029a 0x178c31383330092 0xa40018021848a 0x2dca014c0010076) (w 0x1643e840318062 0x1efc10d87c28077 0x1ee42d287c70a2e 0xa400187bd174e)) (q (w 0x1ef404c8c808093 0x1eea02cc7c70f72 0x1243e5805918ee 0x1ef45d3801b0e96) (w 0x33fa024c0030052 0x6c3a582cf16ba 0x1ee3218c8080b3 0x299c36f84b31131)))))) (q (q (q (q (q (w 0x2c9c03d83a7075e 0x6c3a58b5d09e6 0x1eea03dc7bd114a 0x1ee43de807b00c2) (w 0x12402c87cb0002 0x1ef2024c0290006 0x6c3a58277010e 0x7c13885ca80b3)) (q (w 0x13e427b850f0456 0x14c1fb86690d02 0x1da43df85f70a8e 0xee44bc867f01de) (w 0x1ef41ef88e1095e 0x132c5b8834f0f86 0x298a00fc7b9079a 0x1b7c12e89fd05a2))) (q (q (w 0x7c16783a7075e 0xccc3dc87bd1a42 0xd2c618825a803f 0xf7c333801f0f76) (w 0x1ee43de87b300b2 0x124199801b0e96 0x56a00fc0030052 0x31dc3dd81230d02)) (q (w 0x5443de8ba704ee 0x12400d874b0f7a 0xa400f87cb0006 0xebc57786de80a7) (w 0x1a0414c85470536 0xbb4394812302b6 0x289c3408a8c80b3 0x1643dd834b0702)))) (q (q (q (w 0x1f2c02983df0cce 0x1d2c3dc87bd003e 0xa402483330036 0x132001c0010006) (w 0xca411a82e70536 0x18cc092841f0d2e 0x7e3f383ad0f9e 0x308a014c0890005)) (q (w 0x245aa804985a2 0xbfc009800f05ea 0x18743f38b3908c6 0xa41ef88e10fda) (w 0x7a026c0030ffe 0x187402688050a66 0x1ffc01483330fda 0x1874001401f8006))) (q (q (w 0x7c0148020809b 0x198200fc001009a 0x151a010c6fd167e 0xf7c47083190902) (w 0x136575814c8053 0x15c2029c1d703c2 0x10dc07f86fd083e 0x202202cc01b0e9e)) (q (w 0xef42cc8753085a 0x69410240618e9e 0x2bf4263858d0352 0x1bf4150817109ba) (w 0x1aac31385e300c2 0x9b420082450d2e 0x1d4428b874d0eae 0x1d7c3ad850100b2))))) (q (q (q (q (w 0x13a02cc0010036 0xcd455b8537064a 0x162c2c680b3074e 0x69453782750b02) (w 0x1d5c2b7894b04da 0x14043a687450e9e 0x19fc09286970eba 0xf3426583b912f2)) (q (w 0x164000801b0eb6 0x2364027c01b0ebe 0x13c40198ccc80b3 0x18651f86a51102) (w 0x82c24383d709a1 0xe9c0a3833480f7 0x18bc20f84d51406 0x1072041c8a50a02))) (q (q (w 0x12f405e84050662 0x2cc10f8c03172a 0x1ffc00287df054a 0x1640d382a10106) (w 0x189c45280610972 0x1ec0928697048a 0x19d43ed4005809e 0x91431382a1000a)) (q (w 0x13c02c84b9034e 0x252002c01f0002 0x10dc462800f0026 0xac623806480c3) (w 0xae12285e30c4e 0x1f3c02e841f01fd 0x91431380610056 0x13c0ef8019029a)))) (q (q (q (w 0x88c16a405d8002 0x22a030c7dd0a02 0x189c030806503fe 0x351c4274061848a) (w 0x1f7c410873f1026 0xf7c333846300c2 0x18605983a703be 0x211a03dc96b0165)) (q (w 0x207469a880f1716 0x1ec23180610fb6 0x1741ef866702de 0x13c152805903be) (w 0x1f6c280857280b3 0xee433f802b0fbe 0x118c6318d7280c3 0x1fec09e83130696))) (q (q (w 0xbfc3e787e90fce 0x1840a6805905fa 0xf7c333804f03be 0x7c002800100ba) (w 0x14fc19083d8800b 0x2d0c0bc80c50b6a 0xfc420f86fd14f6 0xa7c150829d07b6)) (q (w 0x9b400689cb10f2 0x1d143a788a5137a 0x1ae4355874d0ec6 0x1d6c1dc8979024a) (w 0x13e000801b0ebe 0xa8437e805701c1 0x1d343a780a5001a 0x1d7c09286ab0ec6)))))))) (q (q (q (q (q (q (q (w 0x13c3a980010036 0x27f4241400d8036 0x144528081001a 0x37c3f1404f803e) (w 0x1660d480650fbe 0x16402ecd411099 0x91409286270d72 0xcc0b5814d00c6)) (q (w 0x400686a5011e 0xce002804f003e 0xf6202cc8d900d1 0x280c26a85950662) (w 0x34c21a88db09a2 0x19664e844480c7 0x1a5c28082a106e2 0x17440e4069824a))) (q (q (w 0x5ac49a823500d2 0x16403181a702de 0x12e403386a50072 0x24c09286b9001a) (w 0xcc00088a5001a 0x36002804f003e 0xbfc0fa8b010a55 0x24007801305e6)) (q (w 0x36002800d05ee 0x1d6c4a589bd15b5 0x1840a640338e9a 0x25e400d8033008e) (w 0xe609380010772 0x16dc37e841f079d 0x1d4c21c87210152 0x1d7c3ad87630eba)))) (q (q (q (w 0xf7c333801b0e9a 0x49435c82450bc6 0x18400040478072 0xe40238019029a) (w 0xec40b886d68033 0x1d743a885010ca2 0x175a01cc75f0eb6 0x251c33585010762)) (q (w 0x164352801511e6 0x9b40a68c8d13fa 0x4503804100c2 0x6401c83b912f2) (w 0x92c0a640158036 0x213407180008083 0x5600a8849108e 0x58c35280a701e1))) (q (q (w 0x18c21a88db032e 0x11e00c801b0072 0x107c50183d909a9 0x5bc5be82a10c52) (w 0x53425c81a700b2 0x6c00c803900c2 0x560008047002a 0x14cc2eb851f00c9)) (q (w 0x1fdc40287fb0a02 0x1a5c35c80150ffe 0x1400f800d024a 0x3600f8229000b) (w 0xa1c575808d0ff5 0x1f3c10581f50c46 0x4c17982ff0e9e 0xbdc00482f1001e))))) (q (q (q (q (w 0x1400f801b001a 0x14625801e801b 0xf445ef838e802b 0xb6c36d824d006e) (w 0x1400f80150036 0x13cc1ae85ae802b 0x24d200cc0750bba 0xf44285830511b2)) (q (w 0xe3c185854d114a 0x1400f80150032 0xcc0004015801a 0x6600d83b912f2) (w 0xe6415080530e0d 0x8940af80bd044e 0x24d42af823501d6 0x1d42ee85cd029a))) (q (q (w 0x6462582450c4e 0x11e46c80188067 0xe3c27788e50a15 0x5340158c14809f) (w 0x13c01d809b0abe 0x6462583cd0002 0x7c00a80470066 0x1fea006c00d000a)) (q (w 0x2bac0a680250a5e 0xbcc3a787cf03ea 0xbdc004800f0026 0x16002801b001a) (w 0x532006c21d0365 0x9340a640158492 0x9610e81fc8033 0x532015c2470299)))) (q (q (q (w 0x8743a340339292 0x11e487814c8077 0x532027cae50299 0x2ddc0a64053887a) (w 0x17610e898e80b3 0x532030c5190299 0x2fac0a6406396ba 0x19e301814c80cb)) (q (w 0x532034cc6f0299 0x15ac0a640759a2e 0x2060f4814c80f7 0x532041c12b0299) (w 0x1c00f4087849e 0x22e611844c803f 0x7c02d87b70005 0x1600380048007))) (q (q (w 0x18c2a4823f0dbd 0xe9c2fe83710f96 0x134426a869708c6 0x1bc3db80dd0802) (w 0x1f1c3e185010002 0x6c3a580030f66 0x118c2fe401b800a 0x37407b84d10f96)) (q (w 0x14001806f0f6e 0x9fa001c01b0002 0xda44244005833e 0xc4452e87648037) (w 0x7e22085a90742 0x16e4b185f70a41 0x20ea031c3a71575 0xab4001408d8a76)))))) (q (q (q (q (q (w 0x229416180748127 0xb0c00140958006 0x16002856e812f 0x29ba04dc2c10005) (w 0x225426c83391142 0x54a04fc1d707ca 0x27e04f884d0a66 0x14e429d8323111d)) (q (w 0x2fc455084c104ca 0x215c00d8c8d0ac6 0x5ac04f87c71092 0x19b419982fb0136) (w 0xf9444a81250d56 0x27e0eb83b912f2 0x27a033c16700cd 0xe5419c409f800e))) (q (q (w 0x1a7c44a84d910fa 0x26440740a187ca 0x2860508099909a 0x6c32183910671) (w 0x286050881310ae 0x284033c067159d 0xccc17d809b02d6 0x27e001809f03ae)) (q (w 0x28641585bb0ac5 0x14a051c00502f9 0x9c38d80410046 0x2fc413f862b02ea) (w 0x28c3e381610c8e 0x225409286ab024e 0x1432011c00307ca 0x1a5c280856f0402)))) (q (q (q (w 0x2641f28895024a 0x14e0338002804f 0x99448984210119 0x6f42578aa10982) (w 0x215c00d8c8d17e2 0x9c3e388131092 0x225409286b90cda 0x14c1dc897907ca)) (q (w 0xbec011809b02d6 0x25404b809f0666 0x9e18387628047 0xa029c0a11059) (w 0xb140014067857a 0x2660f88002811b 0xa04fc1f90005 0x4d400140a1826e))) (q (q (w 0x29609480028147 0xa053c1330005 0x48400140a9825e 0x2d615d80028167) (w 0xa05bc0db0005 0xae400140b9857e 0x2fe49480028177 0xa062c9f70005)) (q (w 0x279c001403b8076 0x13e0278002818f 0xa064c0931695 0x2e34001405980b2) (w 0x3365ff80028197 0xa068cd0b0005 0x17400140d390e2 0x35e2a0800280bb))))) (q (q (q (q (w 0xa06cc0f50005 0x1eb4001406580ca 0x376250800281b7 0xa070cd130005) (w 0x2214001407580ea 0x3a604981e681cb 0xa040c0810005 0x21c00140838106)) (q (w 0x21e04981548007 0x39c019c03300c1 0x8c000406181ca 0x2dc444e87ca8047) (w 0xc06c80228127 0x10841a840238046 0x1e4c4128843084e 0x2d8c0b586890156))) (q (q (w 0x49435c80cd0136 0x75c02980230666 0x14e04b88a500ea 0x2ae15382a90935) (w 0x20744268533088d 0x1f0c18387ca81cb 0x14e003805281d7 0x215a002c00501c9)) (q (w 0x144108bf10bea 0x229403a833305f6 0xf9444a81250d72 0x4011809700a6) (w 0x8e0e9880a800b 0x162029c62d00b1 0xe5a027c053009e 0xeb43198b3918a6)))) (q (q (q (w 0xf7c32b81250cda 0x1a5c01183e50d3e 0x1e40434023824a 0x166443856480a7) (w 0x13a043c0d90009 0x21c001404f914a 0x2340194003800a 0x2b1c26183a2800b)) (q (w 0x14e26c80528067 0x34405f8217128d 0x21e50280a90202 0x302001c0830005) (w 0x1d72015c02b0e92 0x126a013c75b004e 0xae05b80670056 0x1d743a88d590ea5))) (q (q (w 0xac030408d8eb6 0x1f2c54c87b880c3 0x1eec03787c50e52 0x1f1407587c680df) (w 0xc740e0841c816f 0x43405e8243086a 0x9e013875e8183 0x11cc048813b015d)) (q (w 0x133a02bc43500ae 0x1d403d856d0b3e 0x1940ba8455012e 0x19645280030a5e) (w 0x1601582cf0009 0x1f0c3e2856f0f8d 0x11c13f80c1033e 0x132203ac3e5112a))))))) (q (q (q (q (q (q (w 0x1d43ad875f0a02 0x8d415981250d2e 0x194080800302ea 0x1d600280610056) (w 0x1ee60080671a45 0x24612184350b66 0x1f143e580e30f8d 0x2bc0738090815f)) (q (w 0x1d40808003021a 0x184002802b00ca 0x1d400280030072 0x134030802b00ca) (w 0x261402340058056 0x1a40018095078e 0x1ea023c0050056 0x90c21a80570172))) (q (q (w 0xc037810d017a 0xf7c33380610202 0x25c0028047009e 0x13c00180970072) (w 0x4ea01cc005008e 0x5412181b50a96 0x5c13f81751146 0xe0808003021a)) (q (w 0xf84103804301d1 0x113c28e837907ba 0x242c0468d571296 0x1d6c3ae87510ea6) (w 0x1a7c01c80030eae 0x13c1ef83e50cce 0x4040158005008e 0x20c003800100c2)))) (q (q (q (w 0x28c05086408007 0x336c0838a26800b 0xd145d482190c36 0x59c2fb83a70742) (w 0x5ac066852112c6 0x49434b83df0cce 0xae1e48984802b 0xe63448471186d)) (q (w 0x5401580438c36 0x126c0b581250d72 0x2642ef809b0ce6 0x25c00188a5013e) (w 0xe9c1e4805a802b 0x1745fd8127000e 0x49c021402b8136 0x1ae404d805d02d6))) (q (q (w 0x9e400a802b024a 0x153a00ac0970006 0x1e42015c9630d12 0xac05580350162) (w 0x14840b38029083e 0x1ae404c8011019a 0x312014c09b024a 0x2904548849106fa)) (q (w 0x26c0b580290792 0x5aa014c8a51a92 0x1ae404d861b0072 0x22946a48029024a) (w 0xa410680248053 0x25c00180150016 0x27c12b8030802b 0x19cc04d80990936))))) (q (q (q (q (w 0x25c00a8b17013e 0x1f402c40258006 0xc0128029804e 0x9600a809703ae) (w 0x4412b800b0285 0x9404d8b170132 0x540148003002a 0x2e04b81d70006)) (q (w 0x2c04b88a51655 0x38c06f881e8023 0x214c3008cde802b 0x118c0634025909a) (w 0x323401280150bfa 0x2d401d8261015e 0x2c04b809b01ba 0xee44bc83e5112a))) (q (q (w 0x3352005c0030022 0x26643ca8cf11796 0x26c01e80508023 0xf2c5588c8905d2) (w 0x205c37c80159536 0x75402840258f2a 0x30ec1e58ab101ae 0x312c37540298136)) (q (w 0x168401486e904be 0xd8406182268057 0x2c5c5798a9b0e1a 0x2d9c015403180fa) (w 0x9401885a10052 0x22e403e806b046a 0xee447383e50c2e 0x92015c0030352)))) (q (q (q (w 0x35c012c25908d6 0x1ac018835f0a62 0x14bc294809b00fa 0xc0d4802b03ae) (w 0x239c09286b901c2 0x1684014402b8772 0x1ac40786f10053 0x30d412c800300fa)) (q (w 0xe62018528806b 0x2294070802b0069 0x32bc0148a0e8057 0x25c001802b174a) (w 0xa600588a501c2 0x1d544f185251239 0x1d8c16b875304be 0x1d545d080368057))) (q (q (w 0xac58b8a9b0042 0x2cdc09286b90072 0x1d2c4de8763173e 0x38404b80030052) (w 0xa42010c00b114a 0x17a014c265053a 0x19640f181db035e 0x214c26c84230982)) (q (w 0xf9444a87931086 0xee447381a90052 0x49c130805c8057 0xf2c26c81950b02) (w 0xc243588333074e 0x238400f83c30566 0x25e41f2889507be 0x5a201ac0030772)))))) (q (q (q (q (q (w 0x158c23382090eea 0x136413784c1052e 0xd4408807f1016 0x162403b807d00d6) (w 0xf9444a80290056 0x6a41dc897911ce 0xf2c6c4402b8006 0x1ac40786f10786)) (q (w 0xae001802b00fa 0x35429d80450821 0xa5a01ac5630672 0xa41378035003a) (w 0x6a426086af0b02 0x26f43ae87631296 0xac3a287570eb6 0x25e447383e5112a))) (q (q (w 0x17f200ec0030772 0xacc21d87bd0bfe 0x27403b8071195e 0x2dc42c485810646) (w 0x1f0c3a580930f96 0x25e400e87690f7e 0xf941dc86ab112a 0x2c0018021024a)) (q (w 0x2e0338007012e 0x23c200ec327007d 0xd1440e846b08e2 0x14bc57b873b0a62) (w 0x203c05d809b0a52 0xc3ad884d00fa 0x86452800b0202 0x2bdc29880250929)))) (q (q (q (w 0xc405d809b0a52 0x229403380e10352 0xee447381250d72 0xc010806b00fa) (w 0x5436f40218016 0x8444c8ba50f72 0x2294070807d00d6 0xe200ac00300ce)) (q (w 0x543b189bd0176 0x229400581250d72 0x229405d8b2a802b 0x5600580150043) (w 0x1d540b18bdf032d 0x5604b8014804b 0x97413180b91335 0x2a6c006802c8053))) (q (q (w 0x23c0b2400d805e 0x140bd882b0057 0x1bc438b8029001a 0x1ac03e8847101e) (w 0xc08680c3017a 0x141c01f40058202 0xf2c66f84230db2 0x6a415986b10666)) (q (w 0x225400f83090786 0x3600181a907ca 0x337c2118503007d 0x7e0d486f30db2) (w 0x6c357801d09f1 0x6a41f288950f16 0xa62b787188037 0xa4015856f0665))))) (q (q (q (q (w 0x2254006801b003e 0x30c035807d07ca 0x6a40808071021a 0xc0058015000a) (w 0x337c00e8422801b 0x6a400688110eea 0x1f41f28895000a 0x40400a8071021a)) (q (w 0x196a002c0030016 0x2ee4067836b0196 0x1e641d383c700aa 0x13fc6448d05074a) (w 0xc441f2889519be 0x360d4875d0846 0xd1411086070739 0x343af80271446))) (q (q (w 0x252c1f2869f0016 0x1d7421183110ec6 0x143ad81a9002a 0x190c390400b8006) (w 0x2c4c1c980250136 0x1d4400181a90846 0x543ae87630016 0x1604b80050eb6)) (q (w 0xca41a28a6109f9 0x14cc51182250442 0x49434b87c7016e 0xf3426583b90cfe) (w 0x1f2c3e287c316e2 0x2c1e580328017 0x1f436f87b9012e 0x2dc43a587c300d6)))) (q (q (q (w 0x541dc867f000a 0xe4c31a40058006 0x1600380048017 0x251c3238c1f11e9) (w 0x12006c8ef11e6 0x28dc056401582ba 0x61c04b8795010e 0x60c0c5818f031a)) (q (w 0x29c50280a90192 0x143528005002a 0x1e54298864e8037 0x61c04b852917d2) (w 0x62c0c7818d1846 0x2cc05480c90306 0x1a9400280a7140a 0x17da00ec005002a))) (q (q (w 0x308c109844d00c6 0x2a408080bf0192 0xf7c3338a050166 0x29c00e8d5f014e) (w 0x1400180150152 0x28da001c0070036 0x281405481870306 0x6e0028015014e)) (q (w 0x2a4335808711e5 0x1a94002401d940a 0x1a9400e401b8036 0x1400a80970036) (w 0x62c00880d28037 0x281405980a9031a 0x5405381250d72 0x25c0104011800a))))))))) (q (q (q (q (w 0x47c00d4015802a 0x1a9400840038006 0x25c001801500ce 0x24001c001000a) (w 0x2617a8002800b 0xa008c2f10005 0x3c00140158602 0x4e0098002801f)) (q (w 0xa00dc2f30005 0x1fc4001401d8ee2 0x1400981f4803f 0x2bfc0014021801e) (w 0x5d4020889e804b 0x1f9c3a7802500da 0x9e01080050006 0x32014c0890005))) (q (q (w 0x1fb41d685f70092 0xf7c47087e70c8e 0x14007802701b6 0xc00d80090026) (w 0x404059808a801b 0xd2c1ef866702ba 0x1fa43f380290ff6 0x14007802701b6)) (q (w 0x6c00480030026 0x118c1ac85f68057 0x1fb4230890d014a 0xc0078013000a) (w 0x212016c0090036 0x56402584bb0c1a 0x18cc2fb84b10046 0xb43f4834b000e)))) (q (q (q (w 0x1784470807300f2 0x1f9c3f683ad07be 0x2043fd874f0c8e 0xc00f801d004a) (w 0x760098005001e 0x243440284630505 0xc04087fb0416 0x12c0298000803f)) (q (w 0xf34265874f000e 0xc04087fb0696 0x1d3c00f87e900e6 0x1f9c012801d0006) (w 0x4c00187f70c8e 0x32000c005001e 0xaac5b74007800e 0xb9c04d80970536))) (q (q (w 0x6c004801501b6 0x3411a800a801b 0x432387e7128a 0x6a41dc867f000e) (w 0x3c00280030fee 0x20c00187b70026 0x118c62240018002 0xac1b28c9902ba)) (q (w 0x1fa41a583df0cce 0x1fec3f3802701b6 0x1400780010052 0x6c00480030026) (w 0x227c00c863c800f 0x1f9c0008007002e 0xe9400280210006 0x1b0022))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4097 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1075,(R u98 Z2151 98),Z3488⟩,⟨(R u7 Z323 7),(R u18 Z1303 18),Z2354,Z3789⟩,⟨Z618,(R u98 Z1732 98),(R u60 Z2652 60),Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4129,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u7 Z1132 7),(R u60 Z2235 60),Z3575⟩,⟨(R u65 Z443 65),(R u60 Z1404 60),Z2375,Z3833⟩,⟨Z647,Z1799,(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨Z922,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u60 (R Z3094 u59 59) 60),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4148 u121 121),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1198,Z2278,Z3637⟩,⟨Z515,(R u96 (R u94 Z1529 94) 96),Z2453,Z3878⟩,⟨Z669,(R u98 Z1840 98),Z2768,(R Z3958 u121 121)⟩,⟨Z995,Z2042,(R u63 Z3266 63),(R Z4043 u91 91)⟩⟩,⟨⟨(R u7 Z302 7),Z1235,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨Z572,(R u63 Z1572 63),(R (R Z2538 u115 115) u121 121),Z3902⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1893,(R Z2880 u55 55),(R Z3978 u121 121)⟩,⟨Z1038,Z2083,Z3337,(R Z4062 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4105,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1089 18),(R u98 Z2161 98),Z3496⟩,⟨(R (R Z401 u71 71) u80 80),(R u94 (R u82 Z1331 82) 94),Z2359,Z3805⟩,⟨Z625,(R u98 Z1739 98),(R u60 Z2656 60),Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R u60 Z2966 60),Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1176 u71 71) u95 95),Z2241,Z3582⟩,⟨(R u65 Z452 65),(R u96 Z1437 96),Z2380,Z3854⟩,⟨Z654,(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),(R Z3944 u91 91)⟩,⟨Z935,Z2013,(R Z3198 u61 61),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4154 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1215,(R Z2297 u61 61),Z3644⟩,⟨Z529,(R u96 (R u94 Z1538 94) 96),Z2460,Z3882⟩,⟨(R u94 Z714 94),Z1855,Z2782,Z3963⟩,⟨(R u82 Z1000 82),Z2046,(R u63 Z3272 63),(R (R Z4047 u91 91) u121 121)⟩⟩,⟨⟨(R u7 Z307 7),Z1245,Z2332,Z3745⟩,⟨Z590,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨Z782,Z1901,Z2897,(R Z3983 u91 91)⟩,⟨Z1046,(R u107 Z2094 107),Z3385,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u107 Z2205 107),Z3522⟩,⟨(R Z405 u80 80),Z1355,Z2364,Z3816⟩,⟨Z631,Z1746,Z2692,Z3931⟩,⟨(R u82 Z906 82),(R u7 Z1962 7),(R u60 Z2978 60),(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z173,(R Z4138 u121 121),Z173,Z173⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u107 Z2253 107),Z3594⟩,⟨Z489,(R (R Z1469 u30 30) u61 61),(R u63 Z2392 63),Z3861⟩,⟨Z659,(R u98 Z1826 98),Z2753,Z3949⟩,⟨Z949,Z2021,(R u94 Z3221 94),Z4033⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4159 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1222 96),Z2307,Z3665⟩,⟨Z543,(R u96 (R u94 Z1542 94) 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3886⟩,⟨Z725,Z1872,Z2794,Z3969⟩,⟨(R u82 Z1010 82),Z2054,Z3321,Z4053⟩⟩,⟨⟨(R u7 Z314 7),Z1254,Z2339,Z3762⟩,⟨Z607,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),(R Z3912 u115 115)⟩,⟨Z790,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z3990⟩,⟨Z1058,(R u34 Z2119 34),Z3434,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4124,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 (R u82 Z1120 82) 94),(R u123 (R u107 Z2212 107) 123),Z3543⟩,⟨(R u1 Z421 1),(R Z1367 u59 59),Z2369,Z3827⟩,⟨Z638,(R u107 Z1777 107),Z2707,Z3935⟩,⟨(R u82 Z912 82),Z1985,(R u60 Z3086 60),Z4018⟩⟩,⟨⟨⟨Z187,Z4144,Z187,Z187⟩,Z1186,Z2262,Z3620⟩,⟨(R Z509 u66 66),(R u94 Z1481 94),Z2435,Z3873⟩,⟨Z665,(R u98 Z1836 98),Z2761,Z3954⟩,⟨(R u18 Z972 18),Z2034,(R u63 Z3236 63),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4166 u121 121),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u96 Z1226 96),(R (R Z2323 u111 111) u125 125),Z3690⟩,⟨(R u107 Z556 107),(R u63 Z1566 63),Z2499,Z3898⟩,⟨Z747,Z1880,Z2805,Z3974⟩,⟨Z1025,Z2060,Z3328,Z4058⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1285 u91 91) u121 121),Z2344,Z3774⟩,⟨(R Z614 u80 80),(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z2920,Z3998⟩,⟨Z1069,(R u34 Z2131 34),Z3463,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4098 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,(R u98 Z2154 98),Z3489⟩,⟨Z353,(R u94 (R u82 Z1319 82) 94),Z2356,Z3794⟩,⟨Z620,(R u98 Z1735 98),Z2653,Z3922⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4130 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u7 Z1135 7),Z2236,Z3577⟩,⟨(R u65 Z446 65),(R u60 Z1410 60),Z2376,Z3835⟩,⟨Z648,(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3941⟩,⟨Z924,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u60 (R Z3096 u59 59) 60),Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4151,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u96 Z1210 96),Z2280,Z3639⟩,⟨Z518,(R u96 (R u94 Z1530 94) 96),Z2456,Z3879⟩,⟨Z671,(R u98 Z1841 98),Z2778,Z3960⟩,⟨(R u82 Z997 82),Z2043,(R u63 Z3267 63),(R (R Z4044 u91 91) u115 115)⟩⟩,⟨⟨(R u7 Z303 7),Z1236,Z2329,Z3735⟩,⟨Z574,(R u63 Z1573 63),Z2541,Z3904⟩,⟨Z778,Z1894,(R Z2881 u55 55),Z3980⟩,⟨Z1039,(R Z2086 u43 43),Z3339,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2166,Z3505⟩,⟨(R Z402 u71 71),(R u94 (R u82 Z1332 82) 94),Z2361,Z3806⟩,⟨Z626,(R u98 Z1740 98),(R u60 Z2664 60),Z3927⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),(R u60 Z2968 60),Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4135 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1177 u95 95) u119 119),(R u60 Z2242 60),Z3589⟩,⟨Z455,(R (R Z1444 u91 91) u124 124),Z2381,Z3858⟩,⟨Z656,(R u34 Z1811 34),(R Z2749 u119 119),Z3945⟩,⟨Z936,Z2016,(R (R Z3199 u30 30) u61 61),Z4029⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4155 u115 115) u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1216 96),(R Z2299 u61 61),Z3651⟩,⟨(R Z536 u43 43),(R u96 (R u94 Z1539 94) 96),Z2461,Z3883⟩,⟨(R u94 Z716 94),Z1866,Z2783,(R Z3964 u91 91)⟩,⟨(R u82 Z1007 82),Z2047,Z3317,(R Z4049 u91 91)⟩⟩,⟨⟨(R u7 Z308 7),Z1247,Z2333,Z3756⟩,⟨Z593,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨Z784,Z1903,Z2898,(R Z3984 u91 91)⟩,⟨Z1051,(R u107 Z2103 107),Z3412,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1114 82),(R u123 (R u107 Z2206 107) 123),Z3524⟩,⟨Z406,(R Z1363 u59 59),Z2365,Z3817⟩,⟨Z632,Z1752,(R (R Z2695 u115 115) u124 124),Z3932⟩,⟨(R u82 Z907 82),(R u7 Z1965 7),Z2990,Z4015⟩⟩,⟨⟨⟨Z175,Z4140,Z175,Z175⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u107 Z2254 107),Z3595⟩,⟨Z492,(R (R Z1470 u30 30) u61 61),(R u63 Z2396 63),Z3864⟩,⟨Z660,(R u98 Z1827 98),Z2755,Z3951⟩,⟨(R (R Z965 u91 91) u115 115),Z2025,(R u94 Z3223 94),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4161,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1223 96),Z2309,Z3670⟩,⟨(R u107 Z545 107),(R u94 Z1545 94),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3895⟩,⟨(R u7 Z726 7),Z1874,Z2799,Z3971⟩,⟨(R u82 Z1011 82),Z2055,Z3323,Z4055⟩⟩,⟨⟨(R u7 Z315 7),Z1260,Z2341,Z3763⟩,⟨Z611,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨Z792,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),Z3992⟩,⟨Z1063,(R u34 Z2122 34),Z3437,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4126,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1121 82),(R u123 (R u107 Z2216 107) 123),Z3560⟩,⟨(R u1 Z423 1),Z1394,Z2370,Z3828⟩,⟨Z643,(R u107 Z1781 107),Z2710,Z3936⟩,⟨(R u82 Z914 82),(R (R Z2005 u111 111) u119 119),(R u60 Z3087 60),Z4020⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4145,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1188,Z2267,Z3632⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),Z2446,Z3874⟩,⟨Z666,(R u98 Z1837 98),Z2762,(R Z3955 u115 115)⟩,⟨(R u18 Z981 18),Z2039,(R u63 Z3246 63),(R Z4040 u91 91)⟩⟩,⟨⟨Z287,Z1227,(R Z2324 u111 111),Z3697⟩,⟨(R Z559 u91 91),(R u63 Z1568 63),Z2511,Z3899⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1881,Z2859,(R Z3975 u115 115)⟩,⟨Z1027,Z2064,Z3331,(R Z4059 u115 115)⟩⟩,⟨⟨(R u7 Z319 7),Z1288,Z2345,Z3784⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),Z2922,Z3999⟩,⟨Z1070,(R u34 Z2134 34),Z3465,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R u98 Z2157 98),Z3491⟩,⟨Z395,(R u94 (R u82 Z1325 82) 94),Z2357,Z3801⟩,⟨Z621,(R u98 Z1736 98),Z2654,(R Z3923 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u7 Z1141 7),(R u60 Z2239 60),Z3578⟩,⟨(R u65 Z447 65),(R Z1415 u32 32),Z2378,Z3837⟩,⟨Z651,(R u34 Z1801 34),Z2736,Z3942⟩,⟨Z926,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3177,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4152,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1212,Z2281,Z3641⟩,⟨Z520,(R u94 Z1533 94),Z2458,Z3880⟩,⟨Z678,Z1852,Z2779,Z3961⟩,⟨(R u82 Z998 82),Z2044,(R u63 (R u60 Z3269 60) 63),(R Z4045 u91 91)⟩⟩,⟨⟨(R u7 Z305 7),Z1239,Z2330,Z3738⟩,⟨Z575,(R u96 (R u94 Z1643 94) 96),(R u34 (R u18 Z2551 18) 34),Z3905⟩,⟨Z779,Z1898,(R Z2883 u55 55),Z3981⟩,⟨Z1043,(R Z2088 u43 43),Z3341,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4107,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u123 (R u107 Z2199 107) 123),Z3515⟩,⟨(R (R Z403 u71 71) u80 80),Z1343,Z2362,Z3810⟩,⟨Z628,(R u98 Z1742 98),(R u60 Z2665 60),Z3928⟩,⟨(R u82 Z902 82),Z1958,(R u60 Z2969 60),Z4010⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4136,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1178 u71 71) u119 119),(R u60 Z2243 60),Z3591⟩,⟨(R Z484 u2 2),Z1447,(R u63 Z2385 63),Z3859⟩,⟨Z657,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3947⟩,⟨Z937,Z2019,(R (R Z3200 u30 30) u61 61),Z4030⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4157 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1217 96),(R Z2300 u61 61),Z3661⟩,⟨Z539,(R u96 (R u94 Z1540 94) 96),Z2472,Z3884⟩,⟨(R Z719 u80 80),Z1867,Z2787,Z3965⟩,⟨(R u82 Z1008 82),Z2051,Z3318,Z4051⟩⟩,⟨⟨(R u7 Z309 7),Z1248,Z2335,Z3758⟩,⟨Z599,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨Z786,Z1905,Z2901,Z3985⟩,⟨Z1052,(R Z2115 u121 121),Z3424,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4111 u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1115 82),(R u123 (R u107 Z2210 107) 123),Z3539⟩,⟨(R u1 Z417 1),(R Z1364 u59 59),Z2367,Z3823⟩,⟨Z633,Z1765,(R (R Z2697 u115 115) u124 124),Z3933⟩,⟨(R u82 Z909 82),(R u7 Z1971 7),(R (R Z3015 u121 121) u124 124),Z4016⟩⟩,⟨⟨⟨Z184,(R Z4142 u115 115),Z184,Z184⟩,Z1182,(R u107 Z2256 107),Z3596⟩,⟨Z497,(R (R Z1471 u30 30) u61 61),(R u63 Z2398 63),Z3866⟩,⟨Z663,(R u98 Z1828 98),Z2756,Z3952⟩,⟨(R (R Z967 u91 91) u115 115),Z2028,(R (R Z3224 u125 125) u128 128),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4162 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2311,Z3684⟩,⟨(R u107 Z547 107),(R u94 Z1546 94),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3896⟩,⟨(R u7 Z729 7),Z1875,Z2802,Z3972⟩,⟨(R u82 Z1012 82),Z2057,Z3325,Z4056⟩⟩,⟨⟨(R u7 Z316 7),Z1267,Z2342,Z3765⟩,⟨(R Z612 u80 80),(R u98 (R u65 Z1694 65) 98),Z2597,Z3914⟩,⟨Z795,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128),Z3993⟩,⟨Z1064,(R u34 Z2125 34),Z3445,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4127 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,(R (R u107 Z2218 107) u111 111),Z3572⟩,⟨(R u1 Z426 1),(R u60 Z1398 60),Z2371,Z3829⟩,⟨Z645,(R u107 Z1790 107),(R (R Z2721 u55 55) u61 61),(R Z3937 u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2006 u71 71) u111 111),(R u60 (R Z3092 u59 59) 60),Z4021⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4146,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1189,(R Z2275 u124 124),Z3633⟩,⟨Z512,(R u96 (R u94 Z1527 94) 96),Z2448,Z3875⟩,⟨Z667,(R u98 Z1838 98),Z2763,Z3956⟩,⟨(R u18 Z983 18),Z2040,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4041 u91 91)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1228 96),(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z565,(R u63 Z1569 63),Z2512,Z3900⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z1886,Z2871,Z3976⟩,⟨Z1032,Z2070,Z3333,Z4060⟩⟩,⟨⟨(R u7 Z320 7),(R u18 Z1290 18),Z2348,Z3786⟩,⟨(R Z616 u80 80),(R u98 Z1730 98),(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z2932,Z4000⟩,⟨Z1072,(R u98 Z2145 98),Z3467,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R u98 Z2158 98),Z3495⟩,⟨(R (R Z400 u71 71) u80 80),(R u82 Z1328 82),Z2358,Z3803⟩,⟨Z622,(R u98 Z1737 98),(R u60 Z2655 60),Z3924⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1944 98),Z2965,Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1151 u55 55),(R u60 Z2240 60),Z3579⟩,⟨(R u65 Z450 65),(R u96 Z1432 96),Z2379,Z3848⟩,⟨Z653,(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3943⟩,⟨Z934,Z2011,Z3194,Z4027⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4153 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1213 96),Z2285,Z3642⟩,⟨Z524,(R u94 Z1536 94),Z2459,Z3881⟩,⟨(R u94 Z703 94),Z1854,Z2781,Z3962⟩,⟨(R u82 Z999 82),Z2045,(R u63 (R u60 Z3270 60) 63),(R Z4046 u91 91)⟩⟩,⟨⟨(R u7 Z306 7),Z1242,Z2331,Z3739⟩,⟨Z588,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z781,Z1900,(R Z2884 u55 55),Z3982⟩,⟨Z1044,(R u107 Z2091 107),Z3384,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4108 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1109 82),(R u123 (R u107 Z2204 107) 123),Z3521⟩,⟨(R (R Z404 u71 71) u80 80),Z1349,Z2363,Z3813⟩,⟨Z630,(R u98 (R Z1745 u66 66) 98),Z2670,Z3930⟩,⟨(R u82 Z903 82),Z1959,(R u60 Z2977 60),(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z172,Z4137,Z172,Z172⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u107 Z2250 107),Z3593⟩,⟨Z486,Z1464,(R u63 Z2390 63),Z3860⟩,⟨Z658,(R u34 Z1815 34),(R (R Z2752 u119 119) u125 125),Z3948⟩,⟨Z940,Z2020,(R (R Z3201 u30 30) u61 61),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,(R Z2302 u61 61),Z3663⟩,⟨(R u107 Z542 107),(R u96 (R u94 Z1541 94) 96),(R (R Z2482 u111 111) u128 128),Z3885⟩,⟨Z724,Z1868,Z2793,Z3968⟩,⟨(R u82 Z1009 82),Z2052,Z3319,Z4052⟩⟩,⟨⟨(R u7 Z310 7),Z1251,Z2337,Z3760⟩,⟨Z601,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z788,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z3986⟩,⟨Z1053,Z2117,Z3432,Z4088⟩⟩⟩,⟨⟨⟨⟨Z88,Z4113,Z88,Z88⟩,(R u94 (R u82 Z1119 82) 94),(R u107 Z2211 107),Z3540⟩,⟨(R u1 Z420 1),(R Z1366 u59 59),Z2368,Z3826⟩,⟨Z634,(R Z1768 u43 43),Z2700,(R Z3934 u115 115)⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R u60 Z3085 60),(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z186,Z4143,Z186,Z186⟩,Z1185,(R u107 Z2258 107),Z3613⟩,⟨Z498,(R Z1473 u61 61),(R u63 Z2402 63),Z3868⟩,⟨Z664,(R u98 Z1829 98),Z2757,Z3953⟩,⟨Z970,Z2031,(R u63 Z3235 63),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1225 96),Z2320,Z3686⟩,⟨(R u107 Z551 107),(R u94 Z1551 94),Z2488,Z3897⟩,⟨(R u7 Z735 7),Z1877,Z2804,Z3973⟩,⟨Z1023,Z2059,Z3327,Z4057⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1283 u91 91) u121 121),Z2343,Z3773⟩,⟨(R Z613 u80 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2615 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨(R Z802 u32 32),(R u34 Z1917 34),(R Z2911 u128 128),Z3994⟩,⟨Z1065,(R u34 Z2128 34),Z3462,(R Z4092 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1130,Z2223,Z3574⟩,⟨(R u65 Z434 65),(R u60 Z1403 60),Z2374,Z3830⟩,⟨Z646,(R Z1795 u115 115),(R (R Z2722 u55 55) u61 61),Z3939⟩,⟨Z917,(R (R Z2007 u71 71) u119 119),(R u60 (R Z3093 u59 59) 60),Z4022⟩⟩,⟨⟨⟨Z194,(R Z4147 u121 121),Z194,Z194⟩,Z1192,Z2276,Z3635⟩,⟨Z513,(R u96 (R u94 Z1528 94) 96),Z2450,Z3876⟩,⟨Z668,(R u98 Z1839 98),Z2767,Z3957⟩,⟨(R u18 Z985 18),Z2041,(R u63 (R u60 Z3265 60) 63),(R Z4042 u91 91)⟩⟩,⟨⟨(R Z298 u66 66),Z1231,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z571,(R u63 Z1571 63),Z2513,(R Z3901 u91 91)⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z1892,Z2872,Z3977⟩,⟨Z1037,Z2074,Z3335,Z4061⟩⟩,⟨⟨(R u7 Z322 7),(R u18 Z1297 18),Z2351,Z3787⟩,⟨(R Z617 u80 80),(R u98 Z1731 98),Z2647,Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z4002⟩,⟨Z1074,(R u98 Z2148 98),Z3473,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
