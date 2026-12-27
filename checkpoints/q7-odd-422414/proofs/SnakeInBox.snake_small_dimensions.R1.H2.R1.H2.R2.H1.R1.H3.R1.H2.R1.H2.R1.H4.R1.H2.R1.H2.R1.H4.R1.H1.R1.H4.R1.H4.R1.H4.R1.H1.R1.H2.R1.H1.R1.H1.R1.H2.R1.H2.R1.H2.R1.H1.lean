import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119857371365406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 368681) (lf 7315628109) (lf 134156727894194)) (node (node (lf 122887) (lf 126458199326806) (lf 122887) (lf 122887)) (lf 15906218155) (lf 7852433491) (lf 3162391)) (node (lf 100615582834835) (lf 12416639155) (lf 6376087583) (lf 3293523)) (node (lf 8043618172539877081226) (lf 175930450870328) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 13355786375) (lf 14631067738) (lf 13355786375) (lf 13355786375)) (lf 56628540153895) (lf 1504253957957533710) (lf 16712114357)) (node (node (lf 7674638256168252850312) (lf 128657893703776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 131953275011216) (lf 118211661586583) (lf 3260709)) (node (lf 1253401) (lf 8120639529) (lf 15101198496) (lf 3318163)) (node (lf 17044242358287) (lf 5839069255) (lf 1630362445917274154) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 117659958689846) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 132506252353737) (lf 16712007864)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 53332287332377) (lf 3326259)) (node (lf 50029859676187) (lf 1414163272303001626) (lf 1876195) (lf 3211625)) (node (lf 53328528793629) (lf 7047028807) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 126456320278586) (lf 42333143965709) (lf 42333143965709)) (lf 7181000715) (lf 120410953392339) (lf 3187075)) (node (lf 30238650343447) (lf 12685058227) (lf 14698496154) (lf 3440961)) (node (lf 102814874558611) (lf 12685107381) (lf 127558852821158) (lf 3482023)) (node (lf 123705863954585) (lf 6107521035) (lf 132506990739664) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 126454441230366) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 15906513101) (lf 2007157)) (node (node (lf 79174434898054) (lf 136353804124246) (lf 79174434898054) (lf 79174434898054)) (lf 12684992653) (lf 16443416787) (lf 3244315)) (node (lf 118208171548823) (lf 12282290327) (lf 1843297) (lf 3424599)) (node (lf 103914386186389) (lf 581699) (lf 128108608430249) (lf 3383707))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 56628540137479) (lf 7583965261) (lf 70926621122649)) (node (node (lf 3422740499) (lf 15435874405) (lf 3422740499) (lf 3422740499)) (lf 63225610018867) (lf 14430027926) (lf 3309863)) (node (lf 101715094462613) (lf 101717107875993) (lf 63229100089443) (lf 3514795)) (node (lf 10551960966121102983182) (lf 5839052807) (lf 129758144512170) (lf 15369109520))) (node (node (node (lf 9597722763) (lf 15369420854) (lf 9597722763) (lf 9597722763)) (lf 11879653513) (lf 1080987069898653896) (lf 1999036)) (node (node (lf 86321931657363) (lf 136355146301546) (lf 86321931657363) (lf 86321931657363)) (lf 8929061901273753084066) (lf 1794139) (lf 3473719)) (node (lf 32437673615379) (lf 12685107371) (lf 1892455) (lf 3391851)) (node (lf 6509830175) (lf 5973286921) (lf 16175177933) (lf 10201374744))) (node (node (node (lf 95118293082253) (lf 136351925076026) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 120410819158163) (lf 3285391)) (node (lf 47832447000599) (lf 12416622741) (lf 53332555817037) (lf 3547567)) (node (lf 120409073885339) (lf 12685058205) (lf 1908841) (lf 3424627)) (node (lf 123705863938193) (lf 120410282221707) (lf 1085497268139327664) (lf 15369207836)))) (node (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 5436432455) (lf 13724904574675183108148)) (node (node (lf 79724190736521) (lf 126458467762266) (lf 79724190736521) (lf 79724190736521)) (lf 20267221030) (lf 1761367) (lf 3473695)) (node (lf 118208171532435) (lf 3825655849) (lf 53332287299617) (lf 3359067)) (node (lf 846764701413228692) (lf 11953940565911115726914) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 127005875298439) (lf 7584096337) (lf 13872528070710125199448)) (node (node (lf 5570453523) (lf 16107044965) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 48934106603545) (lf 3359023)) (node (lf 828750302635278484) (lf 136901614182553) (lf 133606435250403) (lf 3309923)) (node (lf 10805829787) (lf 118210990497927) (lf 129207784521898) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 133053121708086) (lf 10403045515) (lf 10403045515)) (lf 15637749897) (lf 50033618231379) (lf 25636634718)) (node (lf 810733705035423890) (lf 1482805) (lf 52232909905947) (lf 3391803)) (node (lf 50031738740763) (lf 12550824091) (lf 56631493189671) (lf 3539307)) (node (lf 2214797329) (lf 15638077641) (lf 8855504637150434525356) (lf 131951596797976))) (node (node (node (lf 2080514063) (lf 15704342595) (lf 2080514063) (lf 2080514063)) (lf 1417261) (lf 133605361344659) (lf 3449251)) (node (lf 30238650327047) (lf 16443154581) (lf 53332555767837) (lf 3293509)) (node (lf 120407194820747) (lf 1532063) (lf 66527500755017) (lf 3178869)) (node (lf 319523) (lf 119860459298954) (lf 1666395641519816754) (lf 133051376877596)))) (node (node (node (node (lf 4764852231) (lf 12483584058) (lf 4764852231) (lf 4764852231)) (lf 1026919682631073954) (lf 6375956495) (lf 136905641320629)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 12617996333166656897094) (lf 3244321)) (node (lf 118209782145159) (lf 66524279136281) (lf 106390194929471083827036192) (lf 3490139)) (node (lf 1302559) (lf 1876173) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 900812294115631238) (lf 16643981347) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 62128917192777) (lf 136905641238713)) (node (node (lf 14161191059) (lf 16643981413) (lf 14161191059) (lf 14161191059)) (lf 92487031301390908245950482) (lf 66526426882121) (lf 3506479)) (node (lf 1269787) (lf 33539064487979) (lf 827491) (lf 3424615)) (node (lf 720663361889681550) (lf 126457260597382) (lf 13429720636300764741676) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 7181017131) (lf 50033618214931) (lf 8657969249)) (node (lf 17044108140563) (lf 4094107701) (lf 12765570287955624935450) (lf 3522875)) (node (lf 85232590957988797898440714) (lf 4094124077) (lf 1612345298024710182) (lf 3342701)) (node (lf 88521357631641) (lf 1663051) (lf 1657395039200706664) (lf 10469269532))) (node (node (node (lf 2080497675) (lf 119861129461846) (lf 2080497675) (lf 2080497675)) (lf 7315365933) (lf 1089990970819895442) (lf 3383707)) (node (lf 84022336846697872777953286) (lf 1396146674501828646) (lf 794719) (lf 3440975)) (node (lf 6862900449933387776138) (lf 8657543225) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 1368227) (lf 6241755211) (lf 134706483716275) (lf 100066161770526))))) (node (node (node (node (node (lf 1138823) (lf 123155906297886) (lf 1138823) (lf 1138823)) (lf 434217) (lf 14027432139) (lf 134156727763122)) (node (node (lf 253967) (lf 128657222615126) (lf 253967) (lf 253967)) (lf 12685025453) (lf 6241853525) (lf 3211543)) (node (lf 118207768879251) (lf 12416639143) (lf 778327) (lf 3342675)) (node (lf 1286173) (lf 1441222253529727008) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 3691307015) (lf 1504253957554880526) (lf 16443416757)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 131953274978448) (lf 14430126278) (lf 3309861)) (node (lf 48930482233367) (lf 8120639513) (lf 15101198496) (lf 3375457)) (node (lf 52228882915351) (lf 6912811079) (lf 1630361895557480490) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 119858981978166) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 123709085524113) (lf 136905574121656)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 66526963769417) (lf 3359031)) (node (lf 32437539397643) (lf 1414163272302936090) (lf 1908965) (lf 3309929)) (node (lf 18144022437905) (lf 5973352521) (lf 15906726093) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 58827831861259) (lf 133605092925651) (lf 3195139)) (node (lf 47830836387863) (lf 12148170901) (lf 120410617757850) (lf 3473729)) (node (lf 120407060603027) (lf 103916399599773) (lf 1044962122311188646) (lf 3539313)) (node (lf 123705863954577) (lf 7181262859) (lf 132506990739632) (lf 119857237147676)))) (node (node (node (node (lf 1335435) (lf 128653464518686) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 14027432077) (lf 66528306159701)) (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 14295916693) (lf 3359007)) (node (lf 100615582834823) (lf 828762948696850582) (lf 53332555800657) (lf 3473751)) (node (lf 103914386186381) (lf 614467) (lf 136905372803273) (lf 3408255))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 88859811120682653817520134) (lf 6510223433) (lf 66528306077753)) (node (node (lf 5570224147) (lf 15436914790) (lf 5570224147) (lf 5570224147)) (lf 63225878454323) (lf 118211594469526) (lf 3326247)) (node (lf 101715631349911) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 10551960966121102950414) (lf 6912794631) (lf 1062978719843958954) (lf 126453501706256))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 1008921229187940496) (lf 1933500)) (node (node (lf 117108257235091) (lf 133057014022256) (lf 117108257235091) (lf 117108257235091)) (lf 8929043885775664726162) (lf 51133398278219) (lf 3506487)) (node (lf 50029859659795) (lf 12685107355) (lf 57731273482311) (lf 3441003)) (node (lf 2214830105) (lf 14027399367) (lf 16175177901) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498123) (lf 133605361377491) (lf 3293443)) (node (lf 30238650327059) (lf 16443187381) (lf 53332555816989) (lf 3178821)) (node (lf 102815008776339) (lf 12684992669) (lf 66528037642343) (lf 3473779)) (node (lf 123705863905425) (lf 129206375243915) (lf 1990771) (lf 126454307012636)))) (node (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 1482925) (lf 5436432399) (lf 13724918087123332661300)) (node (node (lf 97316511015053) (lf 128657491050586) (lf 97316511015053) (lf 97316511015053)) (lf 20267221006) (lf 48934106587207) (lf 3490079)) (node (lf 118209782145171) (lf 3825655833) (lf 106390194929471084095537232) (lf 3391835)) (node (lf 846764701413228684) (lf 1679561) (lf 8855486620552901755048) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 819747502366670982) (lf 6510223377) (lf 13872528070710125199416)) (node (node (lf 10134659219) (lf 16108003440) (lf 10134659219) (lf 10134659219)) (lf 63225610002451) (lf 53332287348809) (lf 3408175)) (node (lf 828746454143238280) (lf 833265998702641304) (lf 1053968771944571042) (lf 3342691)) (node (lf 10805829783) (lf 127007083520135) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 8560118009301034123400) (lf 63227757764691) (lf 8658034801)) (node (lf 954862087250813074) (lf 3825639475) (lf 50033349713947) (lf 3440955)) (node (lf 50031738707987) (lf 846779546229620890) (lf 1612345848116297798) (lf 3178861)) (node (lf 6509830169) (lf 14027399305) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 2080514063) (lf 16107044931) (lf 2080514063) (lf 2080514063)) (lf 4094009387) (lf 1089990970954121427) (lf 3482023)) (node (lf 47830836371463) (lf 1499191) (lf 12839352759550854397980) (lf 3342661)) (node (lf 120409073901723) (lf 1499295) (lf 66527500754985) (lf 3277173)) (node (lf 352291) (lf 128656552321162) (lf 1666395641519685682) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 6375923727) (lf 16443662549)) (node (node (lf 7674566190327676371080) (lf 15033213024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 12617996333166656897046) (lf 3178789)) (node (lf 6715326495144419672198) (lf 3825639449) (lf 1843408) (lf 3539291)) (node (lf 18144022454295) (lf 1876181) (lf 59930564976683) (lf 10939924496))) (node (node (node (lf 900812294652502150) (lf 16644333688) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766631) (lf 132506252353741) (lf 16712106216)) (node (node (lf 10403111059) (lf 16644874360) (lf 10403111059) (lf 10403111059)) (lf 92487031319405306755432466) (lf 48934106505241) (lf 3522863)) (node (lf 17044376608787) (lf 33539064487963) (lf 860261) (lf 3457383)) (node (lf 1318945) (lf 1646665) (lf 13429734148748914294828) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 58827831877675) (lf 63227757748243) (lf 1056881)) (node (lf 30238247673875) (lf 7852204085) (lf 12765570287405265141786) (lf 3277117)) (node (lf 87421711769747) (lf 4094124061) (lf 128108608643271) (lf 3285391)) (node (lf 88521357631633) (lf 6107537483) (lf 1657395039200706640) (lf 10940022812))) (node (node (node (lf 122891) (lf 123159664394326) (lf 122891) (lf 122891)) (lf 11879686315) (lf 1744981) (lf 3293449)) (node (lf 84023517438318590189256710) (lf 1396146674501828630) (lf 6510338079) (lf 3457359)) (node (lf 8043618172539944263826) (lf 8657543201) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 1400995) (lf 7315497035) (lf 134706483585203) (lf 102265185058846))))) (node (node (node (node (node (lf 1204359) (lf 10604027934) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 15906480331) (lf 1099011914909499570)) (node (node (lf 87420906365067) (lf 131955757547606) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 7852466261) (lf 3277079)) (node (lf 87421443301511) (lf 12282388647) (lf 6376054815) (lf 3359063)) (node (lf 103914654638235) (lf 175930450870304) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 6912663591) (lf 1712209) (lf 9150688575524852891828)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 118211594469526) (lf 3326245)) (node (lf 48932092846103) (lf 101717107974297) (lf 15101198496) (lf 3440993)) (node (lf 52228882882575) (lf 56630687899719) (lf 130307900137643) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 132505178546321) (lf 1999084)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 53332287234073) (lf 3408183)) (node (lf 50029725442059) (lf 1414162721943142426) (lf 1941733) (lf 3342697)) (node (lf 2214846489) (lf 7047094345) (lf 15906726061) (lf 119856968712216))) (node (node (node (lf 95117487743115) (lf 131953878499386) (lf 95117487743115) (lf 95117487743115)) (lf 90068884532266470469812234) (lf 118211795902611) (lf 3227907)) (node (lf 30238247673863) (lf 16443154611) (lf 120410617757850) (lf 3506497)) (node (lf 102814874558603) (lf 12685107373) (lf 127558852591782) (lf 3359091)) (node (lf 88521223381137) (lf 58829979607051) (lf 132506990543024) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 15906480269) (lf 66528306159669)) (node (node (lf 10035389081661512728588) (lf 14630559834) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 15906218125) (lf 16443416725) (lf 3408159)) (node (lf 118207768879239) (lf 1515577) (lf 53332555800609) (lf 3490135)) (node (lf 6936696433977169445004) (lf 680003) (lf 136905372803241) (lf 3441023))) (node (node (node (lf 13356032135) (lf 15704342563) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 7583965257) (lf 70926621024345)) (node (node (lf 3422773267) (lf 15704342629) (lf 3422773267) (lf 3422773267)) (lf 63225475784723) (lf 53332287348821) (lf 3162411)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 10551960965571011592206) (lf 56630687883271) (lf 129758144315562) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 128655075131446) (lf 11476770955) (lf 11476770955)) (lf 12416524425) (lf 1080978823225868432) (lf 16376496316)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 8929061900174174208146) (lf 51133398278171) (lf 3522871)) (node (lf 32437673615371) (lf 103916399648923) (lf 57731273482279) (lf 3457387)) (node (lf 2214830097) (lf 15638012103) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 918828891648401546) (lf 15033172035) (lf 918828891648401546) (lf 918828891648401546)) (lf 837764100167843978) (lf 120410953375891) (lf 3326211)) (node (lf 47830836371475) (lf 12685058197) (lf 51133398294557) (lf 3195205)) (node (lf 120407194820755) (lf 851282596235411612) (lf 62129454243913) (lf 3506547)) (node (lf 725166411895472272) (lf 129207314768011) (lf 64329148424243) (lf 128653330300956)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 1876141) (lf 5436399631) (lf 16712114419)) (node (node (lf 114908697059469) (lf 131956025983066) (lf 114908697059469) (lf 114908697059469)) (lf 20267188238) (lf 48934106587159) (lf 3522847)) (node (lf 118208171532423) (lf 8120639543) (lf 106390194929471084095537184) (lf 3440987)) (node (lf 846763051944411276) (lf 1745097) (lf 9150634525732254580904) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 16241279011) (lf 92919001391241) (lf 92919001391241)) (lf 1035920284480454790) (lf 7583965201) (lf 13872528070710125068344)) (node (node (lf 10403094675) (lf 16241279077) (lf 10403094675) (lf 10403094675)) (lf 63225878437907) (lf 66526963769431) (lf 3440943)) (node (lf 828750302635278472) (lf 1116994424628740264) (lf 1089997568963535010) (lf 3359079)) (node (lf 10671579287) (lf 127008023044231) (lf 62129722712141) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 12482797626) (lf 13624270987) (lf 13624270987)) (lf 1400875) (lf 63227623530515) (lf 8658034785)) (node (lf 954862087519248530) (lf 4094074931) (lf 12765570287955625001034) (lf 3473723)) (node (lf 50031738707979) (lf 1548349) (lf 1612345848116297766) (lf 3244397)) (node (lf 6509830161) (lf 15638012041) (lf 62129722695761) (lf 136349643374616))) (node (node (node (lf 139279) (lf 16241279043) (lf 139279) (lf 139279)) (lf 3020251149) (lf 981902380739747986) (lf 3514795)) (node (lf 47832447049751) (lf 31339772796967) (lf 12839366271999003951132) (lf 3359055)) (node (lf 120409073868947) (lf 12483739806) (lf 66528037642313) (lf 3309941)) (node (lf 417827) (lf 128657491845258) (lf 1666395090623021106) (lf 10603487262)))) (node (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 3691323431) (lf 1504253957957566534) (lf 16443662517)) (node (node (lf 7674638247921714299016) (lf 15369764960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318323159184) (lf 12617996333166656798742) (lf 3195173)) (node (lf 7896026202252887867526) (lf 8120639541) (lf 15101198496) (lf 3178845)) (node (lf 18144022454287) (lf 125358554317000) (lf 1630362445917470794) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 7046897705) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 12013723795) (lf 128658296356966) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 66526426882073) (lf 3277107)) (node (lf 17044376608779) (lf 33539064422427) (lf 893029) (lf 3506535)) (node (lf 18144022470681) (lf 5436416071) (lf 16175177963) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 12483076154) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3959775243) (lf 63228026183699) (lf 1056865)) (node (lf 47830433718291) (lf 7852236853) (lf 14698561738) (lf 3350935)) (node (lf 87421711769739) (lf 11658617006051033448476) (lf 128108608413863) (lf 3375473)) (node (lf 123705863954589) (lf 7181279307) (lf 1657395039200673872) (lf 100066027552796))) (node (node (node (lf 2080497671) (lf 14362124374) (lf 2080497671) (lf 2080497671)) (lf 12684992683) (lf 5973385299) (lf 3375377)) (node (lf 84023517546404981246148614) (lf 1396146674501730326) (lf 6376087639) (lf 3490127)) (node (lf 8043618172539944263818) (lf 8657510433) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 1466531) (lf 6241787981) (lf 133605898215603) (lf 10603749406))))) (node (node (node (node (node (lf 1335431) (lf 15369224222) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 13758980237) (lf 133605831098546)) (node (node (lf 87420906365063) (lf 133055269191766) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 7852499029) (lf 3293463)) (node (lf 100615985504407) (lf 12282388631) (lf 778271) (lf 3408215)) (node (lf 86322065875085) (lf 175930450837536) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 13355835527) (lf 1335397) (lf 13355835527) (lf 13355835527)) (lf 6912532487) (lf 6510223437) (lf 2039929)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 32439284441139) (lf 14430126230) (lf 3162407)) (node (lf 84122774184073) (lf 136901614297269) (lf 1859683) (lf 3490145)) (node (lf 10551960966121102983190) (lf 6912925767) (lf 129758144512202) (lf 123154966773776))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 132506252353681) (lf 16376496316)) (node (node (lf 7748434236364146507923) (lf 133056611369066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 66526963769369) (lf 3424567)) (node (lf 50031738724379) (lf 12685107379) (lf 2007269) (lf 3359083)) (node (lf 2214846481) (lf 7047159881) (lf 130307900154029) (lf 123155503644696))) (node (node (node (lf 95118293049483) (lf 133053390143546) (lf 95118293049483) (lf 95118293049483)) (lf 102815948431499) (lf 133605361361107) (lf 3260675)) (node (lf 47830433718279) (lf 12685090997) (lf 53332555817045) (lf 3522881)) (node (lf 120407060603019) (lf 12685107357) (lf 127008761233574) (lf 3391859)) (node (lf 123705863938201) (lf 129207314784459) (lf 132506722107568) (lf 10469810204)))) (node (node (node (node (lf 89070240874630) (lf 133051511095326) (lf 89070240874630) (lf 89070240874630)) (lf 1482921) (lf 1062963875027697804) (lf 64329148440629)) (node (node (lf 10035389081661512728584) (lf 15369715802) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 2886000655) (lf 134154714497172) (lf 3440927)) (node (lf 118209782161559) (lf 3825655861) (lf 53332555735073) (lf 3539287)) (node (lf 720662262378037388) (lf 811075) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 9740205152083657170950) (lf 15704809578) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127004935774343) (lf 5436416017) (lf 66527500640313)) (node (node (lf 5570256915) (lf 15705350250) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 66526426882133) (lf 3309867)) (node (lf 720660063086346376) (lf 136901614280857) (lf 106994141370980030466244642) (lf 3260771)) (node (lf 88521357615255) (lf 127008023060679) (lf 1062978719843958954) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 131953610063926) (lf 13624254603) (lf 13624254603)) (lf 15637881001) (lf 1728595) (lf 1056863)) (node (node (lf 117108525703317) (lf 136355683172466) (lf 117108525703317) (lf 117108525703317)) (lf 8929061901273685835922) (lf 51133398212635) (lf 3359035)) (node (lf 50029859659787) (lf 12550824107) (lf 57731273252903) (lf 3506539)) (node (lf 6509830173) (lf 13490512009) (lf 15906480301) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 1053944578930204834) (lf 133605092909203) (lf 3350935)) (node (lf 47832446984211) (lf 16443220149) (lf 51133398229021) (lf 3227973)) (node (lf 102815008776331) (lf 1532087) (lf 62129454243881) (lf 3539315)) (node (lf 1335331) (lf 128657491853515) (lf 1666395641519816786) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 12482723875) (lf 2617368583) (lf 2617368583)) (lf 1876149) (lf 5033746447) (lf 136905641320661)) (node (node (lf 114908697043081) (lf 133055537627226) (lf 114908697043081) (lf 114908697043081)) (lf 166029074677774) (lf 47834326425623) (lf 3178785)) (node (lf 118209782210711) (lf 66524279136297) (lf 106390194929471084095471648) (lf 3473755)) (node (lf 846764701413179532) (lf 1745101) (lf 9150666052578913616040) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 16241680498) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 62128917192781) (lf 13872528070709319761976)) (node (node (lf 12013707411) (lf 16242221170) (lf 12013707411) (lf 12013707411)) (lf 92484965266054652776169490) (lf 53332287348761) (lf 3457327)) (node (lf 828750302635262088) (lf 1531963) (lf 1089999767986790562) (lf 3408231)) (node (lf 10671546511) (lf 117661167575174) (lf 62129722712109) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (lf 3959791659) (lf 63228026216531) (lf 1056889)) (node (lf 1237015) (lf 7852171315) (lf 12765570287955625000986) (lf 3506491)) (node (lf 85232590831888008332066826) (lf 4094124085) (lf 1612345848116068390) (lf 3309933)) (node (lf 87046200935750735069642768) (lf 1044949476249747592) (lf 13577380161132188991568) (lf 86871887822876))) (node (node (node (lf 2080497675) (lf 16643981379) (lf 2080497675) (lf 2080497675)) (lf 7315234859) (lf 1089988771796639890) (lf 3547567)) (node (lf 47832446984199) (lf 31339772698647) (lf 6510338139) (lf 3408207)) (node (lf 120409073868939) (lf 4094107681) (lf 66528037642281) (lf 3342709)) (node (lf 811043) (lf 5436448843) (lf 134706483716307) (lf 10940039198)))) (node (node (node (node (lf 11208302727) (lf 14630469667) (lf 11208302727) (lf 11208302727)) (lf 6912548903) (lf 1504253957957566478) (lf 16712114389)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 131953275011240) (lf 12617996332616565440534) (lf 3227941)) (node (lf 7896026205551422750854) (lf 3825541145) (lf 1843360) (lf 3244381)) (node (lf 18144022421519) (lf 1630279) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 12214362166) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 132505178579089) (lf 16712106168)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 66526963769429) (lf 3309875)) (node (lf 32437673631771) (lf 1414163272303001642) (lf 958565) (lf 3539303)) (node (lf 2214846493) (lf 5973286983) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 15944059559947) (lf 15369453626) (lf 15944059559947) (lf 15944059559947)) (lf 7181131819) (lf 102157552558725185994768402) (lf 3162371)) (node (lf 17044108140551) (lf 12416622771) (lf 14698561690) (lf 3375425)) (node (lf 120407194837147) (lf 103916399665309) (lf 127558852821190) (lf 3457393)) (node (lf 88521357598865) (lf 7181393995) (lf 132507057856721) (lf 102265050841116))) (node (node (node (lf 2080497671) (lf 15369683030) (lf 2080497671) (lf 2080497671)) (lf 11611234445) (lf 6241820755) (lf 3522833)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 778331) (lf 3539279)) (node (lf 8043618171440365453450) (lf 175925887434784) (lf 136905372803303) (lf 3449251)) (node (lf 1859747) (lf 7315529805) (lf 134156727894226) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e2468c46b0945 0x13e420e48d38a7a 0xe3c2a948d58862 0x7dc2aa48d78712) (w 0x1e2439a48d983e2 0x1a2e3c4868a8e6b 0x1ad246dc1a70dbe 0x237e39c88dd8efe)) (q (w 0x238644f856b114d 0x69a471c7890dbd 0x13dc0e488e582a2 0x239e44c881110d2) (w 0xe1c373c6770dcd 0xe1c33a86e491d3 0x1dfc3be48eb8d26 0x216a477c6e111db))) (q (q (w 0x14c42af48f182a2 0x23d63c486b091e7 0x1c963be877f0e49 0x1c8a3bec56b0c61) (w 0x1e1c32848f78d16 0x1e243bd46798cf2 0x23ee3c4878691f3 0x146447ec6510e46)) (q (w 0x240639a877a91ff 0x1cea367c7890d9d 0x24162ac89038ce6 0x194447dc8fb0ef5) (w 0x1ac647186b0920f 0x165a47cc8f90d85 0x1e243ae4909848a 0x243633b86949217)))) (q (q (q (w 0x1a7c487c7790ea9 0x243c37749118b72 0xa422dcc3910b72 0x13ac3f7490f844a) (w 0x1e443284913912a 0x194433b8792922b 0x1d8434846958d2a 0xd6c3f749178d6e)) (q (w 0x246e08684a89233 0xa4a48ec1510351 0x24863fd891f84be 0x248e0e481c70f4d) (w 0x1464317c62f0bb9 0x1b7c391875d070e 0x7f4162800e924b 0x24a618a82f8924f))) (q (q (w 0xee2495c3cb0951 0xb7c163492d8796 0x9f41408646925f 0x24ce36786de9263) (w 0x16b249ac5bd0bc1 0x185430149378b7a 0x24ee2de85a69273 0x1c9a49ec58b0c75)) (q (w 0x24fe37287278e52 0x200a37dc7610df5 0x19743e349418cba 0x1bf639486fc9287) (w 0x19c436349458d72 0x23de47b85168ce3 0x1b42388c7890e21 0x251e34686d18f0a))))) (q (q (q (q (w 0x216a4a4c36710b5 0x1974445494b8cba 0x2086410800e929b 0x3a412c825001d) (w 0x56c0ae88199032 0xe4433786f2929f 0x1e3432849518d4a 0x13fc28188788f1b)) (q (w 0x255633986b692a7 0x21ea4abc6e3052a 0x5ea4acc4f90a06 0x1ffa0bdc17d0012) (w 0x1b0a0bec5070a06 0x23bc31a46c38f12 0x257636186de92b7 0x19d4365495f85fa))) (q (q (w 0x15142a3864492c3 0x1c263bf870892c7 0x1e2438249658d1e 0x1a3a4b3c77b0e0b) (w 0x258417f49698ce2 0x205400749618d26 0x1adc3b0878e902b 0x25ae14a86b78ca2)) (q (w 0x222235dc6770d75 0x214a4b6c841062a 0x25be4228841096a 0x229a33ac6750d25) (w 0x25c64228693862a 0x1a8415d86690d79 0x21fc40e82188cd3 0x207637583908d7b)))) (q (q (q (w 0x19be102866f0d49 0x18fa352c0bf09bd 0x11b425349738c2a 0x2446488820492eb) (w 0x18024bbc6d10d89 0x14c42d449798c2a 0x25f63c486f492f7 0x20424bfc7850e25)) (q (w 0x10ec28d49818cae 0x190430f858b073a 0x195c44449838c7e 0x261e30a863a930b) (w 0x10844c4c6fb0d21 0x22142bf88809317 0x194c32c88a6931b 0x26462e485e4931f))) (q (q (w 0x264e32e8657114d 0x1be2363c8dd0d8d 0x238c3c348dd8efe 0x1faa3c3c651070a) (w 0x219a471c86106b6 0x20424cac7f106b6 0x23ac0d549978a0e 0x2666294880a91d7)) (q (w 0x14a4450499b901e 0x1f940a0888a933b 0x15042a385fe933f 0xa5448b81aa9343) (w 0x269623284a69347 0x179a11ac1f90469 0x16524d3c23f048a 0x26a62f285e307a2)))))) (q (q (q (q (q (w 0x2184404813f0fd5 0x1e4639487909357 0x23324d6c6950355 0x263e4c788a30caa) (w 0x26be2a185470c79 0x14da4d8c6730ebd 0x16b24d9c0590b5a 0x1d1a4dac27d0516)) (q (w 0x97c1a147478f12 0x193c4ab8386936f 0x26ee28388029373 0x1b4c4dec77f0ed1) (w 0x270627f888a937f 0xcd23b2c7890ec9 0xa723c4c20d0426 0x8944dc49c3848e))) (q (q (w 0x1d9c3c286c49373 0xf5e12783d6938b 0x24ce1c189330681 0x197a4e3c6c7052d) (w 0x434d89c98f02 0x96413089cb840a 0x273e2b48632939b 0x22824e8c60b0c69)) (q (w 0x1e143b349d389f2 0x26ee27c89ba93ab 0x275e2f889c505f5 0x1cde3b387850e6d) (w 0xe123b3c3151191 0x24ecc2930d62 0x209232fc6610cbe 0x23e431b466182da)))) (q (q (q (w 0xc543ea48f985fa 0x97c43449db8626 0x277e27c88a493bb 0x137a4f0c4f91089) (w 0x13e44e049e382e6 0x19de33b86d89383 0x14d236cc2250ab1 0x1b2229ac1ff0a82)) (q (w 0x1642d846738ce6 0x27142f949e580ae 0x14c02a85b093cf 0x27ae18a838693d3) (w 0x17c24f6c5bd0b51 0x242c37a49ef8c12 0x242e30486448deb 0x24ce327835b1265))) (q (q (w 0x27c630483550c91 0x19124bbc97705f1 0xac449949f38b7a 0x1a4e27c86929267) (w 0xbea4fac2b10be9 0x242a4fbc38312ba 0x19224fcc5ef0b66 0x5d426f49fb8c12)) (q (w 0x1d363b0874c93fb 0xbbc32249ff8daa 0x19cc39d4a018c96 0x280e15883408ce7) (w 0xd0a502c25f0b41 0x1d224ffc5a113fe 0x13e441247498f0a 0x28262448476940f))))) (q (q (q (q (w 0xd54505c5b30c95 0x1da43bf874a941b 0x283e2f7859d0ed3 0x1782508c677067d) (w 0x13e444f4a138b02 0x285e3278386942b 0x18ea50cc61f0c91 0x11ac2724a1b8ad2)) (q (w 0x1dfe3bf8738943b 0x17842f2824b0b29 0x287e0ee85208b2b 0x12a420183cb0739) (w 0x1b1c1484a218a36 0x288e25e86348d8f 0xa86151820d0541 0x147a151c9f90b39))) (q (q (w 0x1b0c3ae49f98366 0x155c33982fc944b 0x28a6304863a944f 0x28ae18685690c81) (w 0x18ec31f824f0b25 0x28be1f684e4945b 0x3a518c74d0b41 0x13fc44747bb8f76)) (q (w 0x44e486ea9467 0xabc4e546eb8722 0x81c00742a7854e 0x2726220839c840f) (w 0x1f1251ac4ff1085 0x25441024a3789fe 0x28e61aa864a92a3 0x211411286c705fd)))) (q (q (q (w 0x14ce2a085329477 0x138251ec46b094d 0x119c26f4a3f87ce 0x18ec127863e9483) (w 0xbec4ae83869487 0x19a6334820492bb 0x291628280e3034d 0x18d23c2c7850d19)) (q (w 0x145247dc65111f6 0x25fc3c54a4791fa 0x292e32884d51493 0x29361ed83e10dd5) (w 0x293e1e883cb0ac9 0xfca528c5310bfd 0x294e26f84dd00b2 0x295617d89690355))) (q (q (w 0x295e17285fb0c49 0x256e32b895b0705 0x146c28f81e90899 0x18c252cc397072a) (w 0xea52dc5690c12 0x179a52ec021079e 0x1e143894a5f8afe 0x116422886ea8e27)) (q (w 0x1e3e3c786508f0b 0x1cee39d87618ec2 0x2722530c323070d 0x50426c49c98876) (w 0x4fc0d34a6387be 0x299e2e185a694cb 0x145a534c4310bb5 0x25a417d4a6b8862))))))) (q (q (q (q (q (q (w 0x175a536c1a712d3 0x160c2b04a6f8862 0x10ac28c4a71845a 0x29d611f823494e7) (w 0x1e4632887910e19 0x194253bc69511c9 0x1bcc1c8478b8f16 0x29e630d85fe8de7)) (q (w 0x1c3253dc5df0c75 0x19dc3c9470d8e52 0x29fe328834514fb 0x1b32540c3b90945) (w 0xbec3c986cd8dd2 0x3a418c8a838ca2 0x128c01584a6950b 0x2a260dd8520950f))) (q (q (w 0x2a1c5404a8b884a 0x2a361cf84a29503 0x1df2547c32b0c81 0x102428d4a91920e) (w 0x2a562e1839c9527 0x12623afc7610ebd 0x3d40d34761874e 0xe9c3c88498952f)) (q (w 0x2a6e53d851a9533 0x190254ec56b0aa5 0x2a7e2c385610482 0x2a862c3822d0ac1) (w 0x144a377c6ef0721 0xeda551c43111fa 0x2a962af8561005a 0x24262af89090acd)))) (q (q (q (w 0x1912553c57f0c75 0x5441a24aa98c2a 0x2ab6018809a9557 0x180a557c3e709b9) (w 0xe42558c619057a 0x241c31b46f18de2 0x1c963928630920f 0x154c2ac823b0af9)) (q (w 0x1c6639487189567 0x154a394ca7d0ca1 0x3d417d4a7d8ad2 0x2ade067848e956b) (w 0xfc2394c7290681 0x2ae62d485a700b6 0x191239cc8dd0e71 0x292426b48dd8c36))) (q (q (w 0xe9c20e4a498ca2 0x2af61d388d49577 0x178255fc4030a35 0x1cc0d44ac18afe) (w 0x2b1618983869587 0x262e039898b0351 0xb32299c1ff0a65 0x7e411942cd83fa)) (q (w 0x18962a386248467 0xb2a29bc1ff0a6d 0x7ec13642cb83fa 0x9be0fd826e84db) (w 0xb22167c1fd059d 0x7f416342c983fa 0x17462a285d0858f 0x165a2c9c5430b25))))) (q (q (q (q (w 0x7f449745978a86 0x295e2a38a56925f 0x15e23bec6530ef9 0x14fc30845798a76) (w 0x9960f982648c23 0x15f22bdc53b0af5 0x14fc309457d8a76 0xaee0fa82ba8c27)) (q (w 0xada15cc1f50571 0x14f42dd42b783ea 0x117e1c6845e8b77 0x14b2115c1f10455) (w 0x7dc295452d83ee 0x14be0fb852e8a57 0x2392563c1031349 0x7fc4d948e58a02))) (q (q (w 0x27360f989cc9367 0x1e12526c38b1499 0x141c4c54785871a 0x260e4d789829317) (w 0x2492c6571249 0x19b4000466b8cd6 0x198e33180008cdb 0x2332c6650001)) (q (w 0x1a6c10240018cce 0x1a6e34e82048ccf 0x81234ec69f0409 0x1a8c102469f8d42) (w 0xe463768390840b 0x19fa328c7930ca1 0x1e04396467f8dd2 0x1a063c086808d43)))) (q (q (q (w 0x1ab2351c7810d4d 0x1e0c33146a78f02 0x1a6e3c1869a8cc7 0x19921c8c7830721) (w 0x1de434e46658ef2 0x1ab63bc86ee8d3b 0x2374c75b0e5d 0x1d6c34f40018eb6)) (q (w 0x19ee390867a8d3f 0x1c02343c7210d0d 0x1c8433546ed8e42 0x1bbe39086f08cd7) (w 0x1b02355c6dd0d55 0x1b7433646c18dba 0x7e60fc800e8cdb 0x3a105c20b001d))) (q (q (w 0x7bc00741ff83fe 0x7ee0fd800e83df 0x3a0fec1fd001d 0x209c00742098412) (w 0x1bc63fb800e8dbb 0x3a380c82b001d 0x20cc0074721906e 0x1cbe3ed800e8e5b)) (q (w 0x3a3adc83b001d 0x1e6c0074779905e 0x1e0038218801f 0x862005c00b0431) (w 0xe3c296400d801a 0x14ae1c7852a8433 0x862296c38f0a5d 0x14e429542198a72)))))) (q (q (q (q (q (w 0x14b629c852c8a57 0x295a297c5410a6d 0x141454b45378912 0x1e0e02b89b28f03) (w 0x1e4e25c84af0ddd 0x2aea3cdc231058d 0x29ec32247db87be 0x209e2338a528fef)) (q (w 0x7f200fc01f0469 0x136a415c00b000e 0xd6c1c1482f87be 0x20de1ef8a4a9067) (w 0x20ee23a80c50c01 0x26ce2b8857312a1 0x1afa525c6790dbd 0xfa42704a578cd6))) (q (q (w 0x18d44b3849a952f 0xd6c09f834092cf 0x2b262e485949577 0x2b2e30084890c0d) (w 0x2b3621189890351 0x1914324828b0ba1 0xea41d086ea959f 0x2b4e336873295a3)) (q (w 0xe1a56ac1e90a41 0x1a540d34ad79496 0xe1c477863695b3 0x2b76227860295b7) (w 0xe7c2b4821b0ac9 0x2b8621a85da95bf 0x1672522c1411489 0x113c26f4ae38e92)))) (q (q (q (w 0x1372573c13915cb 0x26f437c4ae98806 0x3a44b34aeb8bde 0x2bb6525838292cf) (w 0x1922577c6fb0845 0xac45364af18912 0x2bce1b3864894db 0x259a57ac0d70951)) (q (w 0xe8452649678632 0x17ba57cc3a915ef 0x2bf62938afb8c12 0x14aa57fc9d50bdd) (w 0x5cc2704ad395a6 0x2c0e30f8ace9603 0x1912582c13909c1 0xf6426e4b078c3e))) (q (q (w 0x113c2534b09889e 0xc34304863e9617 0x2c3e1d38552961b 0x1892588c2ef0c95) (w 0x26f438a4b1385de 0x64c05a80d28e2b 0x2c4c3254b15832e 0x113c2514b138c8a)) (q (w 0x10942f04b17873e 0x167413b85ba9633 0x2c762e486449637 0x167258fc23d0af1) (w 0x4242534b218a52 0x186c2318ab69647 0x2c963378758956f 0x11e2593c1d30705))))) (q (q (q (q (w 0x2ca625484a3017e 0x16042af4b2b875e 0x2caa597c3af165b 0x113c26b4b2b872a) (w 0x2cce1ca8b129663 0x12a259ac3af0abd 0xebc2544b37821e 0x2cee1c98ab89673)) (q (w 0x2cf61e683cb0bc1 0x2cfe2f283d10bc5 0xe725a0c1090951 0x542114b438b92) (w 0x169a5a2c3a9093a 0xb6c3084b478a62 0x118c2ff42db8c6e 0x2d2e11685649693))) (q (q (w 0x18c25a4c61b1691 0x187430042db85b6 0x17245294b4d857a 0xfe420e4b4f8b7a) (w 0x543364b5187fa 0x2d4e210841d0086 0x59c5aac3ed09c1 0x2d6614185e296af)) (q (w 0x2c7e3188b1f0c69 0x13ce356871f09e5 0x2d6e2df83e70b4d 0x26a5aec4070135) (w 0x15ac2ee4b5f83ca 0x2d8e1cf84a896c3 0x2d9620083f90b39 0x128a5b3c66f0e89)))) (q (q (q (w 0x9f41364b698ab6 0x2db60bb8b5496d7 0x15825b7c03504a5 0x192a5b8c567079a) (w 0xed42544b738696 0x2dde1d8839c96eb 0x69a5bccb3d0945 0x16f45bc48f791ee)) (q (w 0x1874160860096f3 0x1384061847696f7 0xe5c1f38aaf16fb 0x2e064e4851a96ff) (w 0x11d25c1c9c90a41 0x2ca25c2c3f10012 0x2c2a5c3c3950796 0x113c2f94b0b81ae))) (q (q (w 0x2e2e1ec84e09713 0x2c4a5c6ca931625 0xfcc2704b8f8b92 0x294c23b80090186) (w 0x2e4e21a85dc9723 0x2e5647d89f10705 0x2e5e32886e70646 0x2dd25ccc6090c79)) (q (w 0x4542544b9b822a 0x23f647e8516973b 0x28a25cfc2470c81 0xb41194ba18b0a) (w 0x113c1ec82a29747 0x157a151c4df09c2 0x2a7c5d1c5611746 0x19041818ba2974b)))))))) (q (q (q (q (q (q (q (w 0x18f2181c561153e 0x10fc2f04ba7861a 0x3b424f4ba98b7e 0x162c1ce4bab88b6) (w 0x171c02b826c975b 0x2cd22e3c5a70b62 0x4645ba4b358b0a 0x2ec62df85e0975f)) (q (w 0x13725d9cafd0c75 0x26d43254b7d96fa 0x2bec31d49b58b8a 0x2ed60b184de95f7) (w 0xc0a5dbc48914a5 0xc9c31e4bb98afe 0xf9c5334bbb8c42 0x2ef61b2864a94cf))) (q (q (w 0xd843244bbf8b8a 0x170c5b94bc18c42 0x26f42f74bc3947e 0xc9c31f4bc58f1a) (w 0x17141b5864a978f 0x2f2e30f863a9793 0x178a5e6c587151d 0x2e7e2de858d173e)) (q (w 0xcc45e7c0350269 0x16be1ec85ae97a3 0x146a5e9c9c91269 0x27543c54bd5884a) (w 0x2f6622b876097af 0x2f625d8c9c91761 0x18645e347918f22 0xc0e2988302978f)))) (q (q (q (w 0x191a5edc28b0c91 0x3840d34bdd8b66 0x2f8620284dc97bf 0x2aa25f1c5cb0c8d) (w 0x119c5f2c39d0b92 0x20ee41d85fe97cf 0x9b25f4c0a70cd5 0x187c5164beb8502)) (q (w 0xb5c3094bed872a 0x2e925f7c5ef0bea 0xe725f8c641065a 0x2c1c1ce4b039606) (w 0xe742e18b12960f 0x32e06580c697e7 0x8862b982210aa9 0x15925fac0f50355))) (q (q (w 0x30426f4bf78ad2 0x11bc08984a697f3 0x2ff623784a697f7 0x179a474c8e90e55) (w 0x18243014bff848e 0x18141a684de9803 0xd3630d84670c92 0x1dd2302c2a50be9)) (q (w 0x11a426f4c038dde 0x30162388bb488d3 0x17ca392c7250a31 0xe5c5c74c078c12) (w 0x161c1988640971f 0x302e22b849a9813 0x1262606c15b0371 0x1b043794c0f88ae))))) (q (q (q (q (w 0x18fa15bc2d7056e 0x38452a46c18c42 0x304e37e874e9823 0xd0a383caff0e0d) (w 0x1b3417e4aff8cee 0x187c53d8b06982b 0x305e4e4843b0882 0x1b260cc4310bb9)) (q (w 0x51c26b4407880e 0x242629889089837 0x2fe01480bf03f1 0x307633386a704c9) (w 0x307e27583670fb9 0x23a619188e90a31 0xd6c39586e70709 0x308e0ad88149843))) (q (q (w 0x16c2612c32310a5 0xf7c26c4c278a62 0x308e0ae8c229853 0x30ae0a5814f0cd5) (w 0xe0a616c3ff0b75 0x264218dc3570636 0x2c40a4991887e 0x19ba617c849001a)) (q (w 0x1c6174c318642 0x138406184dc985f 0x30d61ef85a29867 0x30de2d4840507e1) (w 0x30ba601cc0305b5 0x197448a4c2f9092 0x27c1248a5c9873 0x15ac56d4a5d8136)))) (q (q (q (w 0x18dc480855695b7 0x64c05a81969203 0xa0c143864a9877 0x30fe14185e4987b) (w 0x31060a085010351 0x10a420e83fb0bad 0x1cd43ae873d0dfa 0x310e15885f08e7b)) (q (w 0xbf2622c7370bdd 0x182418685ef138a 0x15624e2c63b0c82 0xa4a339c2fd0ce6) (w 0x100c2254c478d76 0x193c18989f69893 0xc4c4ae49f786b6 0x257e4af838692bb))) (q (q (w 0x7f2625c1151049 0xb941634c4d817a 0x314630385ff189f 0x181a629c46b0c0d) (w 0x315623585ff05ca 0x181a62bc2731395 0x31562358c55058e 0x281a4aec64f12b9)) (q (w 0x27044dd817102da 0x257e189895e98b3 0x316e08a81111041 0x157c2b382450465) (w 0x317e0e987c498bb 0xe12630c25f0521 0x4c2631c35b039a 0x5c43304c658192)))))) (q (q (q (q (q (w 0x2144ba88248cc3 0x26ec0db8959010e 0x113c29389f498cf 0x287427285b113be) (w 0x2dd40444a1d92b2 0x97c4508a1d00aa 0x23d43b2829304aa 0xe1c4dc86df113e)) (q (w 0x2564327831303a2 0xdc442d837313c2 0x1e9c4dd81b700de 0x9c48d4c6998ce) (w 0x31a43e3895918d7 0x1542704c699382 0x27046338c690112 0x287412a8a3a98cf))) (q (q (w 0x285429488a107da 0x27542fa852718ba 0x277c15882fb0d8a 0x216c227846b0942) (w 0x44450380d706e2 0x4243e38313022a 0x26ec1b989e112b2 0x270463381b909be)) (q (w 0x25dc1a04a1d9376 0x28ee253895892ef 0x89444f83b50acd 0x18fc4b84c678436) (w 0x182463382f9061a 0x26f42fa85f30a4e 0xac41a086d30ce2 0x28ec227846b13be)))) (q (q (q (w 0x31640da87e506b6 0x216c50e813902be 0x26ec1b9837113c2 0x169a50ec9591382) (w 0x287251dc5b117d6 0x4443dd4a1d89f2 0xebc1ce4beb8f86 0x89c10f89ca98b3)) (q (w 0x31b629485ee98d3 0x17ca637c9bf0be5 0x1a9c3334c718562 0x31ce4ea85f28d4f) (w 0xbe263ac6bb0521 0x1ac41484c778562 0xe3c29c89ca98f3 0x31f627c889c98f7))) (q (q (w 0xbe263fc3cd0951 0x1a4a640c6df0d86 0xdcc4f0830d0c82 0x158450a46939376) (w 0x17d410d82250a4e 0x6c427089c0942b 0xbe2641c9bb143a 0x1b7c3618765142a)) (q (w 0x6ec3278693070e 0xdc442d82b1143a 0x1a4e4dd837313c2 0x275419f89f10be5) (w 0x97c14886b30da2 0x281c29789d318ce 0x31fc1ce83e907ce 0xac4230844f0d26))))) (q (q (q (q (w 0x11ac4ef837110b6 0x27844e08c7d094e 0x320c27c89bb06e6 0x2872349c9c112ea) (w 0x1a4e4dd86930366 0x18fc52182e70665 0x9401385668d67 0x26ee0af84e0804b)) (q (w 0x27062d984250bb5 0x47600180090239 0x227a349c69312b1 0x2bc426f4959844a) (w 0x277e2bf856093a7 0x17824f0c2b113ed 0xd9432349f78b16 0xb7c2a1882b0b8a))) (q (q (w 0x18fc521863b125e 0x185430085ff018a 0x16a420285b0940f 0x1d40418798880b) (w 0x287604189ac942b 0x1e9a4acc9591089 0x4fc3f74c67886a 0x16a263ec865101a)) (q (w 0x28c4914c838b82 0x3d452a4c858376 0x29be32c8a6e990f 0x1c82508ca110ca1) (w 0x322645b800b000e 0x217c00580071031 0xe9c4044c8b801a 0x1c00586f0991b)))) (q (q (q (w 0x323e403800d100e 0x159a648cb71076d 0x14c42b04c938a62 0x325e1cf8566992b) (w 0x14dc5edcbdb0c89 0x1d8625a87609933 0x170610a85c11351 0x1f1264dc3970895)) (q (w 0x178a64ec899098e 0xf7c20e4c9f8b7a 0x328e1ef841e9943 0x1c5a652c39f0845) (w 0x1c5e26a839f15de 0x191a577c4650739 0x14a44254ca78c2a 0xf841ed87849953))) (q (q (w 0x129c543811a9957 0x32066408380995b 0x32be21e84430739 0x4e1e48013005d) (w 0x9d4009867b0409 0x191a009c08d011e 0xe5464d402f86d6 0x9d62b585d8811f)) (q (w 0x15842af83cb134d 0xa6c64743c98b1e 0xdc097467b8532 0x16f458889f29937) (w 0x32c62bf85e29623 0x192a659c5cb187d 0xa0c59f4cb58b96 0x202a65bc5cb196a))))))) (q (q (q (q (q (q (w 0x19744ec825f136a 0x1fec1aa88031892 0xdac3eb81cd06ca 0x32dc3258799142a) (w 0x2da42f14cb98b96 0x19e464185c102fa 0x318c12f86df1016 0x122430f898113b2)) (q (w 0x285465c89c90c8a 0xa0c13e8355041a 0x1e640e683650ff6 0x172c325836b0fae) (w 0x1bf420f45c1900e 0x2da627f83df122a 0x73c2758c210a2d 0x1640bc4c218cba))) (q (q (w 0x1edc56384dd09be 0x1c9425a84c70ffe 0x182440885e30ad2 0x200458386450912) (w 0xe740e7865d1842 0x111c21f86931006 0xa0c3fd87d70b82 0x32dc325836506d6)) (q (w 0x17062e58807084a 0x1c9631083610c8d 0x18ea610c9bd0be9 0xd9c0f64c838c42) (w 0x190c3248331196f 0x32ee5eb85f09973 0x2f1422784a30ffd 0x23fc4cd83cb096e)))) (q (q (q (w 0x17242128809073a 0x74c2f185e70ac2 0x2e0434988030cba 0x91c407852f0f6e) (w 0x185430f82410662 0x2e7c52186410c12 0x201c5e08c8f0b1a 0xac44cd8cba997b)) (q (w 0xcac2b087f91012 0x2e7c320852f0482 0x185440786090b1a 0x1a4c32e8cbd0ff6) (w 0x290a65dca430a12 0x201c5c08cbd8c3e 0x192265dccbb1006 0x191a65fc62105ce))) (q (q (w 0x32fc31f4cc18b7a 0x32ec6478cc38c42 0x331631086449977 0x137a663c4450739) (w 0x1ce42a94cc982d2 0x311662285528e73 0x11e459480050771 0x33361b486489997)) (q (w 0x1afc11582030571 0x5c056866b0d52 0xa44149833f0686 0xe0436f88f50d9e) (w 0xfc1a1420384be 0x333e47a86cf0526 0x97c1c082030dbe 0x333e12f8cce8407))))) (q (q (q (q (w 0xeda668c25f0b3d 0x16c1364cd3894e 0x2e8c1e68cd299ab 0xb0c05e8cd5041a) (w 0x334e2988005018a 0x192c2f28283191d 0x8341364cd78b06 0x20ec30e8cd70b2e)) (q (w 0x16941f883970806 0x1bc41d983b5154a 0x335e298805b19a6 0xe7453cc46714f1) (w 0xecc66b83e719b3 0x14c44038cd30de2 0x11d2669c34f00b6 0x1bc266bc3b7000a))) (q (q (w 0x335a66dc3b508de 0x1bc266bc39d07ce 0xe4c1d98ab908e2 0x181c5658cdb19ae) (w 0x201c2d2805b19a6 0xfb437845a58a62 0xa525c2cb8508e2 0x28542118cd3928a)) (q (w 0xf644f4804f013a 0xfc45fc86f099af 0x1714647823f19ae 0x2e142ff860705ca) (w 0xf3c5b8817d0436 0xe541e583af0766 0x169420285a9073e 0x101466c8b858a62)))) (q (q (q (w 0x2fe629888070b4a 0xfc40018b49076d 0x10145c2839d17f2 0x169629888070b4a) (w 0x201c54a85311691 0x300a5c2c5a5168e 0x1dec2eb842d0852 0x126438587051362)) (q (w 0x122c09987b7097a 0x17fc329824f089e 0x16f430d880d0b2e 0x840158a9508f6) (w 0x1ffc55283b70ad2 0x201c40084ff170a 0x14c42f588050ffa 0x2d1c2d98811073e))) (q (q (w 0x29e454a45d78b4a 0x14c42d28b47100e 0x179c40645d78bae 0x1e6450a8421086a) (w 0x2d345d14705813a 0x1bf4382823f191e 0x27a402682910d72 0x9545a38281073e)) (q (w 0xf341e585a50b62 0x86c1d7817d079e 0x13629885d716e2 0x11c430380c109c5) (w 0x1edc25e89668d73 0x113c05f80b90266 0x1fe451d82c50c0e 0x323c3298241045a)))))) (q (q (q (q (q (w 0xa042de861d101a 0x182429885b1168e 0x13437886b91076 0xf3c5b887ff02fa) (w 0x175c1ca83af0766 0x13629888110b4a 0xece30082bd140d 0x323c2e2893112f5)) (q (w 0x281c30082bd1542 0x1a4a2d2c5310c2a 0x169402645d78a36 0x31745a68c8e809b) (w 0x159c122800304d6 0x9ae02688f30a62 0x187430082c104d9 0x9141408c8f0583))) (q (q (w 0x13447985310ace 0x84c16046b984d6 0x1bc2160c26b0a62 0xb0c62e47058f36) (w 0x1c162b38705000a 0x185435c8b3b0b2d 0x1c1430384710c02 0xb04647826904d6)) (q (w 0x23cc2988567048a 0x17042f2479b809a 0x23d43ae8b929263 0x9404e87990522) (w 0x194c1e883d50de2 0x24c440685970f36 0x1c1430086151022 0x323c13d827f04d2)))) (q (q (q (w 0x95413586b90582 0x159c122821b0ad2 0x27602688f30a62 0xbe436489b10bb1) (w 0xa409987b70632 0x194c2b3821b18ba 0xaf416f82e30ff2 0xf5430e8601054a)) (q (w 0x20444068597191e 0x15a42d285bd0b8a 0x1344798567048a 0x14c404e85a90b66) (w 0x27602c8180809b 0x2042134c3090951 0xc4c56b426b8c82 0x1e3a13fc1d30cba))) (q (q (w 0x1efa160c529120a 0x1f1a2d2c869097a 0x229a35cc4b5097a 0x12de35c87d5096e) (w 0x1ae643d84c70f85 0xb942fd80c50599 0x1c161d385568bf7 0x1cde2a987370be9)) (q (w 0x1e6e1ca83970899 0x12de25b86b91111 0x1ae625183cd1501 0x1ffa482c3b90951) (w 0x10340364931821e 0x10362238a1480db 0x17fc05e8307189d 0x259e5658463094e))))) (q (q (q (q (w 0x2f7a53cc04d101d 0xdcc3fd4a95837a 0x7544014b3b86de 0x176a491c9230f32) (w 0x18746664b859416 0x2fe62e1864a97bf 0x16b2601c431109d 0x1d7460c4c4f84aa)) (q (w 0x33409b4cd78cf2 0x336e04181aa99b3 0x6b266ec0830351 0x1dc3364cdf8d2a) (w 0x188c1ce4ce18de6 0x3fc08288148c47 0x14860f1852099c7 0x338a203c04f080d))) (q (q (w 0x344154107820e 0x302e27e8c0a9057 0x298a3c1c5410f05 0x13fc3ed4a6389fe) (w 0x338e2838ac28fb7 0x2f6248ec5011239 0x14145d54bd989fe 0x6f60de8a449757)) (q (w 0x30e2522c50517e9 0x7dc63d4bf589f6 0x29ae32c8a6a9873 0x2c9a63dc65304e9) (w 0xe6c5f64b278cba 0x1e4627f87908737 0x2a424f0c1cb13c1 0x140c5a24a918ca6)))) (q (q (q (w 0x2a8e32c8aa2968b 0x26ca5f6c1f118d1 0x195c53049b38a76 0x303e27e8c0e94c3) (w 0x2b12535c4f914d5 0x13e45514ac58cb6 0x20de27f88369547 0x2d8256dc65b15b5)) (q (w 0xd6c3c34b618ca6 0x217e42f8c8a98d3 0x5e6001800502f1 0x1552645ccaf0a39) (w 0x1ccc2964ce58a52 0x33a620183f099cf 0x33ae2a185450bc5 0x33b62b08b710b2d))) (q (q (w 0x33562d48cd50b4d 0x1e125b3cb670af5 0x15ac46443a5874a 0xdb43244cef917a) (w 0x2c006875a99e3 0x159a45dc8bb000e 0x12242534c919922 0x24c649887b699e7)) (q (w 0x7fa67ac4570bdd 0x1504003800b001a 0x33de00681f88a83 0x18ca36dc69f0db5) (w 0x11ac5434cf98ad6 0x37e06f866c99f7 0x192267ec16909c1 0x187c31f4cff8a6e))))))))) (q (q (q (q (q (q (q (q (w 0x340e1e886409a03 0x136407804d1015 0xc6425e80e911f1 0x341615882fa91f3) (w 0x341e48a86fd0845 0x3426248811517d5 0x1eea685c9570701 0x1c3e5800b001a)) (q (w 0x31bc1a24d0d8f96 0x138426e8139089e 0x2c003877898df 0xe02687c8af001a) (w 0x7ea358c2930d62 0xa52688c00d000e 0x4fc3f148df91be 0x34560d4891d1a27))) (q (q (w 0x14a466887690be1 0x15fc5d147698562 0x27fe12f89fe9a2f 0xe7268cc3df1115) (w 0x5446894d1b887e 0x3d407087c29a27 0x289e1128a269a3b 0x347e41e825f1099)) (q (w 0x2092690c65511f9 0x348e005800d000e 0x1f5a692c65511fd 0x3282693c14702a2) (w 0x13fc4174ca189fe 0x1ef40718840905f 0x3843e64d299a3a 0x328c4264d2b844a)))) (q (q (q (w 0xa4c48b891c9947 0x227644e8d22922f 0x2c00680070e01 0x346444d239156) (w 0xa4c4a2841e9913 0x34b61ec85a0928b 0x1942697c071122d 0x8944614c7598ea)) (q (w 0xf2c4684d3190a6 0x2b362838acc9a67 0x108a69ac3cb0a35 0xbf269bc3a70106) (w 0x10462b4d3981ea 0x176269dc2950522 0x31e41c04d3d91a6 0x34fe041880298f3))) (q (q (w 0x350618981c50705 0x29c6a1c2af05fd 0x40c08681fa9a8b 0x352631089929a8f) (w 0x15e24d1c0831345 0x15e631a8633078e 0x18ea638c45718e1 0x22f26a5c5470a86)) (q (w 0x108420f83a707be 0x353e123829e9a9b 0x354632d86571199 0x27c04d8249053d) (w 0x1f340e288088493 0x355618a8ad69aa7 0x29b26abc3a70841 0x27a536c8411a52))))) (q (q (q (q (w 0x23a26acc28d050e 0x19743498889096e 0x2b0a474c7c310f6 0xc8c5934ac382a2) (w 0x23be4778380964f 0xa4414a804104c9 0x29ce2618a729ab7 0x35762af83cb1549)) (q (w 0xa4414980170455 0x358613b88d29abf 0xe1c1ac83571861 0x16cc5344c31870a) (w 0x35965b8839c9ac7 0x359e33386a31abd 0x291c6af84870ef9 0x199c35d84bf0d46))) (q (q (w 0x30c41ac86510de6 0xc8418e838504be 0x35846af46a3870e 0x1bcc37786ab0eae) (w 0x15dc2ba84bf0802 0x17742ed85190a2e 0x1b8c37289b10e4e 0x1cee39d85548d57)) (q (w 0xeda2dcc4010b71 0x965b88567004a 0x2e8a6b0c74d0b3d 0x53432f4d69847e) (w 0x35b621888fe9ad7 0x147a57fcaff0ca1 0x7245764d6f83ce 0x68c1a04d7189f6)))) (q (q (q (w 0x6ec28f41a39a0a 0xe0a6bac3831ae7 0x1ca454186df0336 0x1b3c0d14d778cf2) (w 0x21ea0d1c2b10d86 0x35e60dd81c90a3e 0x35ee3038acb08e9 0x251e1a189470359)) (q (w 0x1af26bec0f10cbd 0x25b26bfc36906d6 0x273a6c0c30d12e6 0x138443c49cf8c12) (w 0x290a6c1c13902a2 0x13ac60d4d858c2a 0x120624086129837 0x361e198858d0c81))) (q (q (w 0x36266c385cb0d79 0x14926c5c7330a55 0xb943244d8d888e 0x290c6bf4d8f85c2) (w 0x7940364d7f8c92 0xb940c881950c9a 0x2406080b70426 0x1b2164c2cf0592)) (q (w 0x6440ca81e5051a 0x314400480c1016e 0x192432585f90bf6 0x18245c4406d8592) (w 0xb3e30489f28593 0x18ca2fcc15514fd 0x9d42b585b31216 0x364630a86489713)))))) (q (q (q (q (q (w 0x197a6c9c6cf1405 0x149c6684d9584ba 0x15641e0857c9b2f 0x351439443c18aaa) (w 0x15f632886cd055e 0x15626a2c1e31b19 0x1824621441b8836 0x2e9431d88870a4e)) (q (w 0xc0e420857f0606 0xc5e18b821d05f1 0x2e9614b81a105fd 0x310e111821d1871) (w 0x199c6b5c1491ad5 0x1b440be878a9b33 0x3ac6be4d9b8686 0x88c10e82a69afb))) (q (q (w 0x28426cec25704ba 0x8744e54a1184be 0x14b42ac49cb8446 0x19b467382209b3f) (w 0xe02673c2af054e 0x19746d0c6510dce 0x368e43d869312da 0x28426d2c65d0701)) (q (w 0x281c4bc8883054a 0x15a42aa85271b4f 0x1dfc11286150c7a 0xa526d4c8410f1a) (w 0x8143358dab802a 0xcfc17f825d04ae 0xc3c6d488870562 0x1b346d2830d0622)))) (q (q (q (w 0x15f436886e70d76 0x21f4435878b0ca2 0x21ec32e86931036 0x215c6d18841044a) (w 0x19743498da08afb 0x31844414da190f6 0x369c6d4c5311b4b 0x369e44086510d76)) (q (w 0x36866d0830d12e5 0x12062f884810be9 0x19bc35087770a56 0x36be1878dad8cce) (w 0x95c1c08db18622 0x1b444ea86e7067e 0xac4508878b0ca2 0x206c43e8da1110e))) (q (q (w 0x1974349884110ae 0x281a6d0c62710f6 0x36846d14db38a62 0xce4148457d8afa) (w 0x1aec3668da19252 0x368e32e82250ca2 0x14c430089cf0ac1 0x168c021891e939f)) (q (w 0xce415389cf1106 0xd6443e886b054a 0x1b425b4db59036 0x273c2b085690c6e) (w 0xd5443d865d0a62 0x215c2be835b0fc2 0x2fa2036c96d1112 0x97c2d18a7f008e))))) (q (q (q (q (w 0x36d4541806d1106 0x81433386a10432 0x368410d8223043a 0x1d2435d86cd11da) (w 0x17ac3c586510f1a 0x22041ab83590cba 0x15f4444896d1b46 0x215c420869310f6)) (q (w 0x1b6435887d1036 0x117c335825d0bf1 0x17c42fa860b0156 0x17e6376878b13aa) (w 0x23a45628c2d0b41 0x19ac09081d3008e 0x29fc6b580a701f6 0x1d642fc852b04be))) (q (q (w 0x199c33786870d42 0x31dc18b8223040a 0x2a0c3a486e70d9a 0x221c158878b0ca2) (w 0x21f44358da300da 0x197434988411036 0x15f41ab835910f6 0x1b64b6888910ae)) (q (w 0x89463d8a251251 0x1b1e36389288bf3 0x17ca376ca1b0aa9 0x19ac05588e993f6) (w 0xa4414a825d002a 0x31dc17f8311040a 0x1b346c888870562 0x1e2c32889d50d76)))) (q (q (q (w 0x206c43e886b044a 0xd5443d865d0d26 0x36c250dc35706b2 0xac41ac82f918c2) (w 0x2fa650585a0944b 0x2bc4744c2d808e 0x97c53f8c2d0cd6 0x1a843bb84810a56)) (q (w 0x87410286670cde 0x1aec3668a250446 0x1e2c328874913aa 0x286c6c888870562) (w 0x1a4c40d887d10d6 0xd641aa887b0cba 0x15f4036862706ae 0x3342036c84110ae))) (q (q (w 0x293c509457d8b6e 0x15a42ec888491d3 0x25ec2b089ed0b66 0x18342f84a138a62) (w 0x286e39882050a56 0x19aa512c015054d 0x29ba630c07d00ee 0x95c1484da18eba)) (q (w 0x36c606282c69b47 0x17926dac61b0c91 0x36ac17e4db78b7a 0x23d4361873519ce) (w 0x31e436f825d04ae 0x206c43e886b0702 0x31e2673c2250cae 0x195c6738dab84be))))))) (q (q (q (q (q (q (w 0x195c64082b1044a 0x6ec5c14ce7844a 0x1d745c48387110a 0x1ad447a88ed0dbe) (w 0x221c324861b0522 0x195c43f82b10672 0x1ad66738355044a 0x16cc2de85f91109)) (q (w 0x1b244aa8da50c96 0x339c1aa86b51252 0x15dc51245f9844a 0x27b431982fd110a) (w 0x95c30486c311da 0x1b7c370825504ba 0xe046858c790c02 0x206c43e886b0a62))) (q (q (w 0xac444382a50cae 0x1ad46d588828d6b 0x25b42fc88810cae 0x215c420806d1112) (w 0x195c47789ce8d6b 0x86420c85a28dc3 0x333c33c866b0e62 0xe0435886df0e8e)) (q (w 0x220c20cc2af0562 0x86c1118d9d0dc2 0xa9415888870d6a 0x195c40d887d10d6) (w 0x22244b685f91102 0x1ac642b884100da 0x19ac50d8a13110d 0x29c12a825d04ae)))) (q (q (q (w 0x26c417d8341067e 0x1b8c36186cf0eca 0x21ac44183810dbe 0x17e4440881b10fa) (w 0x320410e82230436 0x36343d146b58cae 0x1b3c36f83808dc3 0x1ac435a825f067e)) (q (w 0x1b4444896d0cae 0x23ca358c8571082 0x1af41ce85891a6a 0x220443f8bc90b86) (w 0x192c444896d0bf2 0x1f84324861d0c36 0x1ac41aa806d06b6 0x215c42082b1110e))) (q (q (w 0x1ad66b983868b13 0x195c14888f50dbe 0x1d4437386b48e8f 0x1a8410c86b599a2) (w 0x220c3a3821d0cce 0xce432585b30b12 0x195c40d887d0562 0x2104444896d0bf2)) (q (w 0x1ac41ab835906aa 0x35922c4c06d10ae 0x3ea3a3c5310c36 0x18d40d28123014e) (w 0x275c1c38293068a 0x1b9c35d86770ef6 0x17c43b7876517ae 0x1a842958747110e))))) (q (q (q (q (w 0x87410286670d0e 0x21f4363821b0446 0x220432b881b10fe 0xe1a091c6091106) (w 0x26c436f85db1516 0x147a0d2c6c90d86 0x35f43ff868783ba 0x69418b82fb0cce)) (q (w 0x170c442812304ba 0x192c32485b30b7a 0x206c43e886b1106 0x2b52091c5f90cae) (w 0x30b433548ef888e 0x2a0c53f8749014e 0x273e40d886b0f16 0x86432585b30d69))) (q (q (w 0x15e235ac6570bd6 0xf642d0874b11da 0x192c30485b318de 0x1ffa2bcc9530c92) (w 0x7740f389d79a52 0x16cc0d282fb0a3e 0x1ad444385790c96 0x1b1c10e85f90cae)) (q (w 0x273c420888904be 0x199c33786a10e8a 0x1b1c111821d040a 0x1f842c4812304be) (w 0xd541ac835b06ae 0x21f44b686570d62 0x1b442088571036 0x5f466f41239112)))) (q (q (q (w 0x35f433341a58ffe 0x162629389ee8af3 0x220c2de89ed0c8e 0x27541a2825504be) (w 0x95c2bc45f98da2 0x21ac53f81a504ba 0x20c0be881b10fa 0x35fc3f041a58ffe)) (q (w 0x369a2bcc615027e 0x18ec2b4817d0e76 0xd546c846b18c2a 0x1ac46ce8d9a8d6b) (w 0x210440d887d10d6 0x149c35a87ff0af2 0x1912358c2a512f2 0x185431f832f1b12))) (q (q (w 0x367436582fc8d8f 0x7140d389470cea 0x20c36387c31a52 0x1ac4327865b110a) (w 0x210440d887d10d6 0x1ac635a87ff0af2 0xbec44286c71a51 0x19c436f83810cb6)) (q (w 0x1ac41a086d30d9e 0x21042bc86b51b02 0x1b7c6ba45798ffe 0x68e1588d770346) (w 0x34a40e2895d1505 0xd6c3f08d6f0f86 0x210415887ff0346 0x4fc6b787e08347)))))) (q (q (q (q (q (w 0x15842c48aa68d63 0x8944de8881131a 0x280c4bb86d30436 0x162644282b10d62) (w 0x1f84363c1e90a3d 0x29b4038813f0f46 0x1f0c69481c514aa 0x1492369c8410562)) (q (w 0x1a340f381a9081a 0xd6c1bd85f90fc2 0x1b4c358858906aa 0x68c327865b110a) (w 0x68e42082b10ffe 0x210444382b10349 0x8120d2c7ff0d62 0x3ac1488c6104ae))) (q (q (w 0x19d40d381a905ee 0x280c36a86d712aa 0x694327837d06f2 0xc3c18987c30d62) (w 0x15e444381a30622 0x206c43e886b0ffe 0x48c036884110ae 0x6960f0851e8347)) (q (w 0x10641bccdb31105 0x31e411282231102 0xdee420881b10d6 0x342c6d4841b1101) (w 0x25e4293837b1b3a 0x206c43e886b054a 0x19e439a88f51082 0x22021bdc3810dbe)))) (q (q (q (w 0xde6112825f06f2 0x21041bd8c81067e 0xdee1c086df0d9e 0xdf60dd81d10dc1) (w 0x18546d486ed1101 0x2a9c44044198a4e 0xa944bc8419044a 0xbe220cc8850c2a)) (q (w 0x1cd420c833f06f2 0x1b7c47a86c30d9e 0x196c442837d06fe 0x36040d287c306f6) (w 0x68c42088570d6a 0x117a1bcc12300da 0x17c42fa860f09a2 0x36b439887030a56))) (q (q (w 0x97412b866b0cda 0x280c19f80a704be 0x1b3c3b286791a0a 0x894111821d0d86) (w 0xac41c08c810dbe 0xd6c34387e086f7 0x220418188828833 0x31dc19f822504be)) (q (w 0x1b7c36186cf0eca 0x6943e1837d06fe 0x21ac1bd865b110a 0xac4313881b10fa) (w 0x1f0a181c4191082 0x221c1818313034a 0x210442b81a306f2 0x35c2036c12300da))))) (q (q (q (q (w 0xdcc3ff41238cba 0xc0e2988c908347 0xde6193832b0d79 0xdee13d82870b59) (w 0x17942f385cd1759 0x106e21f8cc686fb 0x97c19f437d86fa 0x13460e481a288bf)) (q (w 0x15e617582e70c8d 0x1b7c4448a610f85 0x1a4c43d865d0cf2 0x173629485f48b13) (w 0x24422fccb5b160d 0xe1c13a84370642 0x1d74492835906ae 0x197433c87870dbe))) (q (q (w 0x183e01b813284eb 0x1a4c358c3550f0d 0x192c367c87b0cba 0x86c18546d38b7a) (w 0x32d236ac0d7052a 0x14c45a646e184fa 0x1c0e13e864a8ddb 0x206c43e82751101)) (q (w 0x222443d869310ae 0x9d636988850b32 0x1b7c47a84310d55 0x1b4179887d10d6) (w 0x1d1a355c5490b32 0x192c32487358b86 0x8b4355838506aa 0x1bb432e887f0d7a)))) (q (q (q (w 0x1c0c4bd46ab80da 0x221444486ab0b8a 0x2f1423f85148d57 0x1bcc295860b097e) (w 0x30c421b84390e66 0x19e436f8723124a 0x9d42a486ab110e 0x21ac2cc86d3110a)) (q (w 0x1a4c42b881b10fa 0x9d6444887b0cba 0xd412985df0141 0x1d43d1829b03ca) (w 0xd54037821b0c96 0x1e1c48f82910fc2 0x194435d825f18d2 0x1b419488570cba))) (q (q (w 0x1d43d142538d7a 0x172c4d48299123e 0x194435d887f041a 0x2d34129447f90ae) (w 0x2c942dd425380da 0xd641ab83210d57 0x19e436f8787070e 0x14a466885a307f6)) (q (w 0x162423f8253110e 0x222440d887d0ba6 0x1e2c3a4888104be 0x21ec32e88570d26) (w 0x10dc21c86a284a7 0x1dec1298885124a 0x21ac29986790dbe 0x1b4179881b10fa)))))))) (q (q (q (q (q (q (q (w 0x222443d865d0d26 0x16ea129c88310ae 0xc846b3447f87f6 0x1aec1ac8357070e) (w 0x19e432887870dbe 0x1b4179881b10fa 0x222443d865d0d26 0x16262a4885704be)) (q (w 0x1a8e2c084450bcd 0x9d412985891105 0x9d62de8aa884a7 0x16c1aa8cb504d9) (w 0x14d44f685a70f0e 0x16e2de865d04ea 0xde213ac43f160d 0x162630a897317c6))) (q (q (w 0xa441fd821f0d55 0x1d244aa8cd10b46 0x221c294878b0f1e 0xd541ac83570b12) (w 0x1b440d887d0f0e 0x220c42b825f0ba6 0x16e32e888100b6 0xa0c10fc3790c81)) (q (w 0x15fc2de8c9f0c96 0x2a921fdc06d00b6 0x157c35e85cb167a 0xd546c8852f1542) (w 0x15fc5dd83fb0f0e 0x21ec32e869300b6 0x358c66a405b80da 0x25cc29a86790eba)))) (q (q (q (w 0x21ec32e869306f2 0x171432543fb80da 0x16c44283fb0b13 0x18845e686bc80b7) (w 0xe721fdc06d0c8e 0x87c2c286d39432 0x1b443f83fb0b86 0x94c367805b0b12)) (q (w 0x87e32e86b080b7 0x19bc15a87770901 0xa4411c804317da 0x25541c385a3123e) (w 0x1e3c36f874913aa 0x221c29486790f16 0x97c40d887d10d6 0xd641ab8d9107f7))) (q (q (w 0x220c31388810f0e 0x2a8436086bc8b13 0x16241bc8d910a5e 0x21ec32e806d043e) (w 0x1902360c8570d26 0x197435b46cf861a 0x86c5b886d28e07 0x192c2e787030522)) (q (w 0x16243608d910a5e 0x16c441825f043e 0x1a4c42b887f04a6 0x190202dc87b0cba) (w 0x168a10fc32d0b0a 0x94e294878b0e92 0x21ec03684d100b5 0x13461b9817c80b7))))) (q (q (q (q (w 0x20c48e458980da 0x1b4e0a88cdc8d83 0x1f0a381cd8310ad 0xd6c19187e11ade) (w 0x1cee32b8385070e 0x146a2c7c58f0739 0x195c5254747888e 0x215c444873b1112)) (q (w 0xf64381473b80b6 0x1094041841f0352 0x1b41b987ff0a36 0x16cc6968b7c8e07) (w 0x2106324864b0c3e 0x16c345897d0e05 0xe74681851a8e07 0xd541868a1917f2))) (q (q (w 0x221e43f8385070e 0x260c1868a3906fd 0x221c32d88850b7a 0x1a54369488780b6) (w 0x16c1c284190ffe 0x1c0c36f885710f2 0x1b5c33a86c08d2b 0x1b4e12f81510686)) (q (w 0xde62e583791305 0x220c42b86d30345 0x1b4e443806d10f2 0x34bc2068ad50f45) (w 0x10643f087ff122e 0x196c44286d306b6 0x215c43c825f0d2a 0x1b7c443888300b6)))) (q (q (q (w 0xe12206c73b0e06 0x2d9a20cc7030dbe 0x17642ed8239078a 0x22141c383fb0522) (w 0x1d442d983790d76 0xd5c35a88410c96 0x21f420c835506b2 0x16c3ae86271036)) (q (w 0x215c036840d04be 0x1c0c36f88871106 0x187c5c043fb8e76 0x22141bc840d8c8a) (w 0x21fc39d83fb0cb6 0x281202dc05b00da 0x162402d437987be 0xfee0f5851e80b7))) (q (q (w 0x1b402d8d790345 0x68e03a829280b7 0x159215dca570575 0x1a240ac4419873e) (w 0x2b415d41598cca 0x311c32842bb83ea 0x3d44b487808b13 0xd7636d835c8d2b)) (q (w 0x199a35ac3a70db1 0x17f450346d3861e 0x16462c886408bfb 0xa0c65846d7873a) (w 0x10c43d746db8516 0x20c3fc47038866 0x276c61287bc8e77 0x1e8e10d84188ea3)))))) (q (q (q (q (q (w 0x124469480e90f6d 0x21060718cda8fc3 0x18fa43fc00b1a21 0x20ea441c621065e) (w 0x125426b483b8c2a 0x1d7c2ee48878e32 0x245e112896a8ebf 0x11f41fb807d19c1)) (q (w 0x135c26c8c4108ba 0x291c4bf83c3121a 0x13ac3c588fd0ca2 0x16f446443c38282) (w 0x221c56c447d919a 0x1baa443ca47122a 0xe9c1604947886e 0x22dc644495d844a))) (q (q (w 0x25ae03a87b092d3 0x1e724b6c07513b1 0x3524bbc7b3062a 0x22524c6c0b5091a) (w 0x1d4a4e7c7ef0282 0x270c32049ef8cbe 0x21ee32e887a940b 0x197a509c90d1881)) (q (w 0x104c26c84d5015e 0x221a512c08100f6 0x237c2ab4a4b82a2 0x8946698d5691bf) (w 0x29b633a8bf494af 0x29b40d4833d0b11 0x14fc29d86308b13 0x2a2e59f8c4894db)))) (q (q (q (w 0x20443fc831515d9 0x2b562bf86409543 0x2c9643c80f51085 0x251a5c4c6751881) (w 0x12cc44388fd0296 0xfdc26c4947895a 0x1e2c47e897f07ef 0x1a40c94bad89d2)) (q (w 0xc0028180979b 0x2f8e0a8883c97af 0x2f325fac06b031d 0x30ec04e4bcd86d6) (w 0x33c0c74c25881e 0x30c6066812c985b 0x30ee06683690321 0x1622623c9dd1191))) (q (q (w 0x2c7a2c4c1c90cba 0xca45e74c79874e 0x320634180fc979f 0x32262e2836b194d) (w 0x1622663c0cd0261 0xe2c56645898106 0x195c6aa4ccf8712 0x30ac0768ad899a7)) (q (w 0xbfa615c07d18c2 0x196c3c349c7938e 0x325e2938c9699bf 0x1ca2612cc250325) (w 0x7543cb4ce18562 0x186431f4ce7839e 0x8943824d0b865e 0xc5425a86368e0b))))) (q (q (q (q (w 0xc5445d46378cba 0x343974d11985e 0x18f2696c00b000e 0x217a31ec3310b0e) (w 0x4c2697c36b06d2 0x97c61a4d55819e 0x1c006872c9ac7 0x115c2fa4d658016)) (q (w 0x73c6344d718562 0x90c00f4d758cba 0x54c0aa866a803f 0x35de198854082ab) (w 0x35fe213842b0f09 0x291a36bc39b0dad 0x113c2714947928e 0x360622986ea89c7))) (q (q (w 0xe9624d83a50939 0x1bcc2b8c57105b5 0x30ac33684e70eea 0xe940cf80ed148e) (w 0x1dec25a807d00ee 0xe963c687090cf2 0x291c289819d07ed 0x1c8c4bf83a509d2)) (q (w 0x67625a86790f16 0x298a1d2c25f1555 0xf9426d43f789d6 0x9ec43f43e5829e) (w 0x3392555c24b14c7 0x284c38d4c2b844a 0x1eb21fbc3f70382 0x1c6e431880b1586)))) (q (q (q (w 0x21844328cf910d1 0x219412f88c49427 0x33e604187fa9587 0x334238dc71b1125) (w 0x36263f58d838a52 0x1eda6cdc1d30fa1 0x1eda6d2c1c903a6 0x369e3e287bf0d82)) (q (w 0x3400580071041 0x35964598d649b53 0x36ae43286c11129 0x21a26d4c88f1b51) (w 0x25e26dcc7bf098e 0x16f466a4dbb9056 0x19e03381949b7b 0x33de005800719ed))) (q (q (w 0x241a599cb330b29 0x173c5db4dbf8ad6 0x173e324864b0c4a 0x20325dbccf30c49) (w 0x50442c4cf38862 0x15ac3af4dc18fbe 0x370e5f68c748ebf 0x34b26e2c5290545)) (q (w 0xf4c01d47e98fd2 0x263201dc099013e 0x424684498d85e2 0x1f8617987e09a13) (w 0x355a696c3671a5d 0x196c5c94d2f8a06 0x306e27b8c1a9aaf 0x2ec21f2c50107c9))))))) (q (q (q (q (q (q (w 0x140c69b45018732 0x268e28389a29763 0x29ca69bc65b070d 0x33ac4d444f989f2) (w 0x29ce29d8b669353 0x16e2282c505190d 0x7d46ce45b98a7a 0x1cd62a3873496cf)) (q (w 0x2102643c1e50a3d 0x14f435548418a06 0x13ee27d88f68d57 0xa9a27ec4fd1a99) (w 0x8541be42a783ea 0x23de2838a1c86fb 0x341a4aec50312b9 0x13fc5124a1d89fe))) (q (q (w 0x4e0f98012944b 0x13e21e1c4f70785 0x13fc61444f78caa 0x30a630d8ace89f3) (w 0xdf2534c65b14d1 0xdac65a437d8532 0x7060e083c299d7 0x21aa1e1c433083d)) (q (w 0x341e1c48875181e 0x21fa6a6cc7b1129 0x36243f642818502 0x16cc6c1487f8fe2) (w 0x36260a387ec9b07 0x17a22a5c54b0c61 0x169442b45e98ad2 0x367621a8d2e8b4b)))) (q (q (q (w 0x215e42b84b510b5 0x254257ac39f15e9 0x31d22b6c56f0ada 0x11ac26e454d8a9a) (w 0x371e495844c92a3 0x35364488d4d1131 0x202a6e4c25f14fd 0x215c4344dcb9242)) (q (w 0x349c68988009b9b 0x374636088029b9f 0x16826e9c35513fd 0x44c4ba4dd59a32) (w 0x376612182349baf 0x20326edc1d30f7d 0x377e0e48ddd86e6 0x35c087849d00b5))) (q (q (w 0x378e1b988089bc3 0x7246f1856b19ad 0x22440e088c099af 0x21bc45488090fd6) (w 0x29dc44841c19052 0x24926f1c8611012 0x335e66b84310cf2 0x379606481e50259)) (q (w 0x2f340c883690019 0x16a6f3c0c9006a 0x16a6f4c4b5094e 0x19d46d54deb8936) (w 0x15442114ded922a 0x2b0c2d18083052e 0x37be1ec83ed118a 0x13826f8cd750fdd))))) (q (q (q (q (w 0xdcc4068ded1bde 0x1e2c37e86bb0e92 0x22fc1b789150ca2 0x36ac4064ded99ae) (w 0x36ae48a867506e6 0x21946d581671be1 0x37b61b78cd71bda 0x11b46f7cbb100b5)) (q (w 0x1bf427084df07b2 0x36ac1b9880d122a 0x56c4894dab8e5a 0x33744064df182da) (w 0x245452386751be2 0x2ec0618de90272 0xdbc6f6872d1b56 0x335c6ef8cd7117e))) (q (q (w 0x36e44728c9c99af 0x327606b810f0f6e 0x24c606b8ad91261 0x1f5a66ec4630c05) (w 0x20226d5c1cf0392 0x7243784db98392 0x37b66d581611bbf 0xc6c48383591365)) (q (w 0x19e436f8323164e 0x21a436088109367 0x245433a83731132 0x168c2a88c74964f) (w 0xfb44648c4711aa 0x1d2459384e107b2 0x233448a878b0dfa 0x154666b836f1186)))) (q (q (q (w 0xa442b789dd1a79 0x31845f68757040a 0x54448e8bad00ee 0x21dc41c83731022) (w 0x19e43ae80a51172 0x194435d89150cea 0x21a466f835706b2 0x11b455e88888eaf)) (q (w 0x226461984df07b2 0x1d6c48a86fd0eae 0x230c466836f0aa2 0xd5c2b6455199ae) (w 0x15b61c285dd06b2 0x35c3888b31094d 0x10c453584fb0e46 0x1a444d8856c89f7))) (q (q (w 0x251a2b6c68b0dbe 0x20e44448ad901e6 0x13ac27d88b910ee 0x5dc40887f31132) (w 0x335c466816f02ca 0x1c462a8803d0272 0x10e621c84b311fd 0x3cc07684e70dd5)) (q (w 0x57440888e71496 0x22646ba8bad0fe6 0x4e445c88771072 0x10e448a8675007a) (w 0x35d43f9475790d2 0x22243ab8167128f 0x13ec408475790d2 0x1c443ab813906e6)))))) (q (q (q (q (q (w 0x335c44c88cd0aa2 0x10c42b686c089f7 0x21a445c88771072 0x1fcc0ae88111132) (w 0x13ec27384eb09d2 0x154438888c31132 0x233227dccd7119a 0x59c3f9835b19be)) (q (w 0x335c388886909f6 0x221c44444fb8aa2 0x115c1ab82b88adb 0x10426d8aff14fe) (w 0x1bcc35f866d0086 0x247407984e70dde 0x56c40888e70ada 0x10e433a87190fe6))) (q (q (w 0x222448a8d75175a 0x4e445c88771072 0x129c44c8869014a 0x30c05d88cd05e6) (w 0xdbc2a884fb0eb6 0x251c434404399ae 0x1d6c1b7804302c6 0x10e2a88cd709f6)) (q (w 0x10c0e483731021 0xe54482404399ae 0x7dc2fa42b988f2 0xae4253443983ea) (w 0x154622b85cc89f7 0x203c0cec19d1239 0x173636088088adb 0x15b235fcbd910c2)))) (q (q (q (w 0x1afc4608867106a 0x12d46838a6d06e6 0x2454386867500b6 0x15b61b7878d11da) (w 0x1fd43fe89b30ff5 0x245433a8cdb1b4e 0x139c06b8117021e 0x13ec35fca4709d2)) (q (w 0x45c6f147118012 0x2bc423c475781ae 0x5441a184a706aa 0x97c3ab83731012) (w 0x1c440048861117a 0x3272388c6510cee 0xae46f44887822e 0x1c4415cc4c7110e))) (q (q (w 0x2448a86750ada 0x2f246de456d86de 0x702444c7f10e23 0xdcc4448bd90e22) (w 0x2454523870d09d6 0x70602d84b50a6a 0x2427d86bf0ead 0x2448a86750572)) (q (w 0x10c1b7856d0382 0x1ff44d987b68383 0x1efa275c7fb0fea 0x1d5c2758a7714c2) (w 0x19e436f80d7021e 0x13ae52384e909ce 0x205a2b6c321070d 0x1afe0f981f514fe))))) (q (q (q (q (w 0x132c35f8b450f09 0x127424d83bd099a 0x33e421146bf80b6 0x674405471187be) (w 0x20720cec82d10e2 0x3b432f87710ae2 0x215440b8b3b01e6 0x133c5f4457194da)) (q (w 0x97c5088a7f06aa 0x19d42b8819d0eaf 0x29b43c58749122a 0x13a4273878d11da) (w 0x6761b984b5148e 0x218445e83a51011 0xdcc6bd82a5033a 0x349453684e90d7e))) (q (q (w 0x1c344768677148e 0x1e3432884b50dfa 0xf4004805b122a 0x32821d2c5330bd6) (w 0x1d5a3b8c8370a16 0x2b241ce4757854a 0x12a41ef8ca49113 0x1c6a482c86319f2)) (q (w 0x91c14d830b0eae 0x179c2e58a750016 0x258c4448c7f0bc2 0x13ac2128905169a) (w 0x14cc0218a471a4a 0x1d2448a86fd0cea 0x1c4443149478f16 0x1c461cf89150dfa)))) (q (q (q (w 0xe7c48a86fd0ee1 0x1bc04d47718952 0x18c01b81e5123a 0x1c6c405892d1112) (w 0x1dc445787ed0f9e 0x12a422787111836 0x251c26388871bd2 0x19d438c837312ce)) (q (w 0x7041d28533122a 0x24d20e0c04306de 0x23b421289f314b6 0xee21d2c78d1a4a) (w 0x16c44384a9167a 0xe9433a84b5098e 0x70402185bd122a 0xef415b41c186de))) (q (q (w 0x115c60785f5178a 0x1e344de89150e1a 0x16c0898904856f 0x146427384e9056e) (w 0x19e439182f30a2a 0x215442e89150dfa 0x21844318529014a 0x327438884a8856f)) (q (w 0xdcc15b84c71b9a 0x19d4284881910ce 0x1b0440742b7922a 0x173602d85cd17b2) (w 0x29d4185830d070d 0x11944448c7f0bce 0x13ac27d84a7018a 0x10941b989630b9a)))))))))) (q (q (q (q (w 0x1c8c36f80430a32 0x245438686750cf2 0x17361b781c1056e 0x1de43908d830c89) (w 0x2e3c1ce84650912 0x1c463c5874912c6 0x4bc09981e51385 0x172c2f380b910fe)) (q (w 0xf3c23c8da70b66 0xe545c38b3d18fe 0x2e3c577487f8952 0x21fc38888ab0e02) (w 0x37a42278c1b06e6 0x12d4263805b110e 0x1c643a482b70b9a 0x10c48a878b0cea))) (q (q (w 0x15c215bc36f0382 0x16c59d849b07ca 0xb0c303844f08de 0x14cc430881910c6) (w 0x1b0437845718bd6 0x1de43ab8d7a8b9b 0xe443a08c788e23 0x182424c83bb0712)) (q (w 0x2b2c300844f1112 0x258c38882c30c0e 0x14cc02185d300b6 0x1094536878b0e92) (w 0x139c27485710a32 0x1c3438c87230a2a 0xadc33c877b122a 0x1732388c36f0382)))) (q (q (q (w 0xdcc27584a708de 0x139c27485710e22 0x1c8c15b81c10a2a 0x1c3433a86790ef6) (w 0x13ae1b789150e32 0x16c5fd85cd1031 0x19d427584b506e6 0xadc1b781c1122a)) (q (w 0x13ae37089ec856f 0xdbc29a85719b7a 0xe922e6c043056e 0x7ec4f646e1896a) (w 0x1b8402d471183fe 0x2fec15b836f0086 0x10c15b85cd0e22 0xc8c51141c18382))) (q (w 0x17842b48b0e856f 0x14a42cf85b31122 0x1dfc3a4842504be 0x1e343c588ff1126) (w 0x225c42c8891074a 0x704021805b096a 0x5cd86de 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,3033037474736217297268485768767508926985019406),(15,15436406921),(18,1040455773099180175),(23,134156257697949),(29,435805674616520401644369838214),(33,614090803521052000414520320094),(38,1040418382992457758),(45,14362820694),(51,6936754980772325261451),(54,117660227911766),(71,123159598211216),(78,8043694749126906568850),(95,116009685147786),(101,64383048328715367900954771),(111,1012654900665982928595003260938),(131,716156463526002742),(142,963870386017198219),(145,53330340937759),(170,122407096840672632358789126),(172,1825580289944514897476308764278790),(188,837756402579759239),(189,981886983952629915),(190,14362591327),(206,1434555024691750657350636455564911517413671117923280936970),(209,20267221009),(210,15100797081),(222,10551947485558790660121),(224,337598327712468192241194065188245518114848),(247,80273610948643),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(257,21269960392203468707601260970154311714),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,194621209362531),(271,1121523314298642585),(272,13208413748962376736809),(277,10847144912192706764806),(281,100066833784966),(282,126455112851590),(292,72543223797119520225738892),(297,38689869460746878073782314),(306,10994736881380184383498),(308,118210789040295),(309,1044936279223894046),(310,102266125508746),(311,128655344107691),(314,75264524664629064541733009),(319,53332622630937),(320,1067478468093370536),(336,16107577488),(337,111838994743435552883564642),(339,2028404386284037923462673126735878),(347,13872528070710125060121),(348,214033263731720670139230861824177076381892149169037344),(349,282270278373146871828672757766),(352,38689869460746878073749542),(355,837769598330101906),(356,1666466566462398514),(357,1089971177462849682),(358,1089973376486105234),(359,16175161461),(365,931043344366741608341088960596),(385,8966176092743229816966),(395,1396182408629731369),(397,11806492700365566509081),(422,1094498968963555515),(430,247606446115881701997610811420),(444,1630362445917413435),(445,129206173704365),(446,1121528812594897041),(456,14499591248083033849922),(461,136905305669845),(466,596758128050367123722571808800),(473,9187577560622870315189),(480,891425031574052344718489354278),(481,12322861942083848118286),(484,1085494518957547689),(491,7674750867052342616200),(498,12765628834200420605963),(507,3948040130967558660110),(509,15100747921),(514,129207784546474),(515,111611974123661),(518,1121528814205960417),(524,127558852329543),(525,1085492868750647441),(540,203417369329699),(559,1414189110893436978),(564,120410818691219),(574,1117023007769755754),(575,1639371844329496620),(576,112443752355270242096021554),(603,1117015867252736089),(616,14362796127),(625,120410080493651),(629,132506923581613),(633,247616118703174372530829410332),(635,1585333595798052896),(636,1558304301117038618),(637,73148498570861897797746822),(638,100953940049925980071526414),(640,8892389116998885998797),(642,26296202859679909463449614),(656,123709018071185),(661,194620672491619),(662,194621209395299),(663,16242262243),(665,15705358563),(666,16242229475),(667,136355885244595),(672,124806650757288),(677,930969599633468174883711811655),(678,4722839417462012493866),(680,111829881547431942942285874),(694,1441222257623244832),(696,132506923581626),(700,15839207605),(701,13282196222757367775272),(702,13355951674954057474093),(708,436900844995567647),(711,8892380107599735521449),(712,136902688047273),(713,1080992019110232232),(714,74962293209726508034818248),(715,1117024664621220008),(722,9150548933144977547322),(727,1062978719843696715),(732,32947139713123221101887532),(733,1639371844329504812),(736,1085482420772519966),(739,8670987640872774353051),(742,2765621836168703711986639137259330237205561376),(743,74962330094201406200643757),(744,1080994218401956012),(747,1704031),(756,1085497266528452713),(764,616566986052672832370374303944),(765,134704335896755),(766,9187573052623585460403),(770,1666430276136091730),(775,7416419864085382987921),(776,1675403390463148084),(777,1675405039931916340),(785,1103507266723184821),(786,1117027414004367540),(791,111225898316026437010325561),(795,13872496536165609562167),(798,1121530463137374361),(808,28992077918),(815,14351864145614343323654),(816,8265127720761850642528),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,31133455732197912253612054),(826,3514655),(827,3547451),(828,27717009502),(829,8892141388778314014750),(831,3547409),(832,3186967),(835,15100797085),(837,3383583),(841,1835103),(842,26296202859679909463449626),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,3187043),(849,1085494517279621265),(850,120406859243667),(851,11031603344631304355874),(853,33853944681719847509622818),(854,14647165200672710262850),(856,103912439529504),(857,1121530460318908568),(858,1612345298024849463),(859,20335034462),(860,128108541436114),(861,3547439),(862,963869287847886934),(863,255945293936302634780997791509830982327793862916096010),(864,1288079525166710815),(865,3383607),(867,15100780689),(870,3547447),(871,16712007737),(872,3416379),(873,117269494108169190139822114),(874,11142662183469264855054),(875,75264487744119319022731433),(876,1612345298024710199),(877,1121528813870096557),(878,80273610948709),(883,3547457),(884,3285347),(885,2028448957264014187361744988487686),(886,1094503917570941109),(887,14942313105852063088706),(888,711649014735487006),(889,15052993570294320398402),(890,3023183),(893,3481935),(894,3514703),(896,1035908187906162790),(897,131951059804241),(898,1612345848116207671),(899,1544798451580813394),(900,3449175),(902,3514711),(904,1085496712611577990),(905,2842911),(906,3039579),(907,60147527928094857838018574),(908,3514715),(909,5801348568476083368658189708673056),(912,1089951383434608754),(914,136905036882101),(915,3514721),(916,4722789854223926706202),(918,1080944184179867760),(919,702641815480746012),(922,9039999101135031689382),(923,34760454700612563551961138),(924,1508763056686776390),(925,100066161770511),(926,108505815185859776881467462),(931,16175079569),(932,3416427),(934,3481963),(936,136351656902713),(941,1116972981198831736),(943,4722911480553876996176),(944,103367622153040726390923346),(946,3383667),(947,1117021357562339383),(948,35063092006408789804146743),(952,4361089485486469023031883207483474),(956,1053922586415644778),(958,13872496542763753201752),(959,3449191),(960,10551929453568162258970),(961,1090000867430719627),(962,2028466291749516060052333485178886),(963,70375052902432),(964,136351858475181),(965,27918336094),(966,28186771550),(967,28455207006),(968,4722884453457749278807),(969,122408203798455938494070850),(973,131955691233424),(977,127558851551271),(989,684627416971264024),(1005,12322906983029065572432),(1008,711652309847171095),(1012,810742502202245148),(1019,136905574195409),(1034,819735405792378934),(1036,837749804301860922),(1038,14315123807345938333762),(1040,981864992377716826),(1042,1008886590141939808),(1043,1094503367010066636),(1045,1026919683100868776),(1047,1558304301049856026),(1049,11806492700365767835677),(1051,576519582350270546),(1053,9187573047676253159636),(1056,1288077324331507737),(1067,8265105217604838694970),(1071,837768498281513018),(1085,123159664664662),(1089,16711590041),(1091,389324238247520598628920235367629267927064),(1092,74962293182703809685225672),(1102,1008905284121591904),(1117,1116991675178483832),(1128,133605361377478),(1129,1639370194860736556),(1130,1504264404458881094),(1131,196819561537603),(1132,196819561537571),(1133,11843233051280771596310),(1134,16309387477),(1135,468430990793293838),(1136,9150621011627119288416),(1137,1035930179346415677),(1138,10551947470165694996502),(1139,708176663915671796788658708502),(1140,1085497268072161446),(1141,38689094467773164385648654),(1142,3449209),(1143,132506251927697),(1144,8264979067335235330075),(1145,1094503917638443206),(1146,3383599),(1147,70370891915286),(1148,38690090808156164995727385),(1149,4722911482202540408888),(1150,4722803383716721328160),(1151,4722803383716452892704),(1152,316949223900487379383126261798),(1153,3481959),(1155,4722911475605470642232),(1156,614091710584585833374241325254),(1157,1933429),(1158,3547423),(1159,166033168457770),(1160,269902968788123804504984715298),(1161,8855419025868775497821),(1162,28723642462),(1163,576517383460937742),(1164,1080949679992578107),(1165,118210788794503),(1166,10551947470165694996494),(1167,166033436925966),(1168,11142671176919859576846),(1169,123155906691105),(1170,124523824041332733221928992),(1171,1094477525801844870),(1172,1396182408629731366),(1173,118211527385238),(1174,126457864577158),(1175,837771247731761298),(1176,3712072192162342348069982219485208),(1177,284754923200821343185275166746),(1178,132506923630800),(1179,132506923385002),(1180,136905506832562),(1181,132506923581642),(1182,136905574195401),(1183,2892097),(1184,123155906568222),(1185,123155503915032),(1186,423382350404337678),(1187,6847351380669821784799718886896615834846060559241278328153427695234646048),(1188,1008910230916694074),(1189,123157785616442),(1190,123159933100122),(1191,6862904954082770862138),(1192,133605361377482),(1193,14631485535),(1194,3481903),(1195,21542256654),(1196,1035951071812124711),(1197,4464634531777025081376),(1198,4722884455657577832503),(1199,4722614201742019207190),(1200,1292563332980850710),(1201,229),(1202,2810143),(1203,1094498968695120058),(1204,1089970077414260850),(1205,133050571571215),(1206,576493740471091217),(1207,9150593984536427307062),(1208,1117015865104793657),(1209,16712097976),(1210,120410952876179),(1211,1116992772810154000),(1212,136905506963634),(1213,1094504467595583658),(1214,3383631),(1215,3416411),(1216,136350046101534),(1217,136905372737720),(1218,136353804197974),(1219,16712098024),(1220,2744607),(1221,2951794321361710825489),(1222,134700644655253),(1223,136355549806721),(1224,132504909906065),(1225,16644833409),(1226,1089973374874959933),(1227,136350046027871),(1228,8633787858466026315806),(1229,8929278060856559296542),(1230,8634085096041432768608),(1231,8265123215508995563547),(1232,16309330130),(1233,20892868665366),(1234,118211795402899),(1235,132505111175335),(1236,9150670557827942449320),(1237,8486340030308973068315),(1238,4722789838828884639758),(1239,16711983288),(1240,3481969),(1242,15772237997),(1243,1414189110893436954),(1244,3800457151938784657422),(1245,120410080534685),(1246,3449203),(1247,3039547),(1248,1657454969027035249),(1249,101716705247376),(1250,616564261504849560192244039702),(1251,2029367051181713702926),(1252,1085492869623087313),(1253,2028404385075001391855655121469450),(1254,264949393987766173110248816646),(1255,8855419025868774957083),(1256,113643749955256794804297784),(1257,120410818969754),(1258,3416435),(1259,7896026205551489368087),(1260,576493740471091214),(1261,136349642858551),(1263,1121528813870399654),(1264,34760122461037210118594582),(1265,120410617634975),(1266,129207784136843),(1267,1400683263504826418),(1268,129207784038539),(1269,1441222257623359520),(1270,132506923581610),(1271,13466420430076284846086),(1272,958525),(1273,16376537323),(1274,13651108582383788974135),(1275,1121528814205796553),(1276,15100797079),(1277,1540213),(1278,120410617634963),(1279,3984978645767349035034),(1280,1933493),(1281,11585073225236054728730),(1282,1121523862443753616),(1283,1121529913650462902),(1284,1103514963975757970),(1285,1540205),(1286,892989),(1287,35063092006408789468790858),(1288,4722848419710847377458),(1289,7626800101776549144912080545464376),(1290,10604380175),(1291,175928236245024),(1292,16711852220),(1293,549957784193497929607120731413282958934050),(1294,576510785049116686),(1295,123709018071197),(1296,8412728725739442626710),(1298,963221926042033300958429331471),(1299,3837386676579871416342),(1300,16712007797),(1301,16710967353),(1302,9187577558973267345608),(1303,1058466323049431179),(1304,1914089222441615402),(1305,15369715807),(1306,119858982019126),(1307,119856968753176),(1308,1933373),(1309,1058470170803519626),(1310,133605361377430),(1311,129207314784410),(1312,133605361361050),(1313,16712106153),(1314,10551929453568162258958),(1315,4722803383716721393696),(1316,4722789871818260496410),(1317,2596388618048186549767325564010527),(1318,247615514018863101733507317766),(1319,127007620407462),(1320,1099011915513651410),(1321,128657559011532),(1322,232749654376493142173167042574),(1323,3800452665383265427470),(1324,131956496572573),(1326,62871485144761566481203340),(1327,1121528813870252208),(1328,175929980878873),(1329,1026919682966642856),(1330,86441664356061815668711446),(1331,129207784661197),(1332,202317723697249),(1333,1585329197751697440),(1334,1693423836756484184),(1335,1657386792527921249),(1336,1085494518957400233),(1337,297137347494716228791800496162),(1338,126455716831366),(1339,38689094625413994817773590),(1340,1058472916629209118),(1341,1121530463809020113),(1342,1612416766616289350),(1343,4722789853673566847002),(1344,126458267320520),(1345,4722789852024635015190),(1346,38690090763120168722120729),(1347,14430126215),(1348,15101198369),(1349,72846488503905427805044880),(1350,14430126151),(1351,136904768413865),(1352,4464634545523806421080),(1353,15906644173),(1354,86441664338046867269173273),(1355,120410281820299),(1356,4722830405314217173074),(1357,1121530463809020129),(1358,13208413754460270772294),(1359,136904701657257),(1360,614073271440088721703009779742),(1361,62128917282904),(1362,1044962122311319752),(1363,136905574195431),(1364,16712098028),(1365,1049464069583937707),(1366,62870046267194771252543623),(1367,129207314825421),(1368,1121529911972389045),(1369,7302553858654636807934968194465862),(1370,11437373169657520209951),(1371,1094492921246490777),(1372,1062978719844090060),(1373,1414162721943052317),(1374,12322934004627232448586),(1375,15101173963),(1376,1121528814205984976),(1377,1080992565912535083),(1378,1441214006856777753),(1379,118211795427475),(1381,133605831123122),(1382,2730433392477196206094),(1383,134156526633164),(1384,2028456387322249135360833805762570),(1385,262474119589653374185372729350),(1386,136905372786872),(1387,70375052869664),(1388,4722789838828884672534),(1389,4464621029226359226400),(1390,134156727500883),(1391,127000640020519),(1392,1657395039200706577),(1393,1878060425422848074),(1394,14698102867),(1395,14697521179),(1396,120410617815245),(1397,1508769654561849426),(1398,576512433376919584),(1401,16376094877),(1402,14428987415),(1403,2028466291749552949036331521163270),(1404,247615514129584100224161562642),(1405,13651712138403350593618),(1406,1666466567536140370),(1407,4722789854223926640666),(1408,120410080764063),(1409,9187559541276088565960),(1410,14698496027),(1411,1121526064889823432),(1412,14697521227),(1413,14429085719),(1414,16711065657),(1416,16175161525),(1417,136355684122836),(1418,64080005226082965445083276),(1419,14429085767),(1420,132506990739537),(1421,901329760518984575619112189995),(1422,16376537293),(1423,7627077366491404415415201427030088),(1424,13355960682703672369226),(1425,118211594150041),(1426,8043744286519219970071),(1428,1089990971021230278),(1429,1089998118048161993),(1430,1085494518957547718),(1431,1085494518957662409),(1433,74962330125735952260038864),(1434,1121523315976626377),(1435,118210789040281),(1436,127008023060630),(1438,132506990485703),(1439,132506990485680),(1440,118210788843673),(1441,1085497817626738888),(1443,1094504467595583690),(1444,133605831139541),(1445,1044962120432017577),(1446,133605830877365),(1447,132507057742034),(1448,1504253958830006342),(1449,8296332500252484392701897606357010),(1450,129207314366603),(1451,129207314391179),(1452,1085497268139172013),(1453,1085496717980950733),(1454,62871706699349633019265160),(1455,62869935586730328995233928),(1456,1657391190909968464),(1457,14429634631),(1458,1630361895557636173),(1459,30225580726326077035995175),(1460,576519582283071502),(1461,103916332474506),(1462,129207314636939),(1463,70124486732194071539032209),(1464,127008761258150),(1465,15839223963),(1466,127008022642823),(1467,8412683688093364576391),(1468,1085496717242679497),(1469,133605830910133),(1470,1089991520709935306),(1471,1090000317138518221),(1472,132506453811412),(1473,1085492869623087264),(1474,1657428025556213840),(1476,15827716260403152658446),(1477,14698102859),(1478,1117025763596075213),(1479,136355684163789),(1480,8929278094399113953484),(1481,1657395039200673809),(1482,96718788480640441486082080),(1483,4722911470107509391385),(1484,136904768422005),(1485,127008022716551),(1486,118210788843655),(1487,136905372819625),(1488,136904701452405),(1489,1044962122311057576),(1490,767614100285683726121861111835),(1491,136905574121529),(1492,1085496718383489169),(1493,12618090908207934595091),(1494,38689205319406831163146266),(1495,127008022913159),(1496,1504258906229653535),(1497,13651712138410866925650),(1498,120410617389203),(1499,9150688575523980214422),(1500,136905372786914),(1501,136904768413877),(1502,15839223981),(1503,15772115117),(1504,16711639221),(1505,129207314784443),(1506,4722888963654916227154),(1507,136905506611381),(1508,15772000413),(1509,16712007893),(1510,779210707002671249),(1511,6752269527285920612497),(1512,9187239745015581425809),(1513,8892389116999087431892),(1514,1843281),(1515,981886983952621703),(1517,1999021),(1518,16376103021),(1519,16308936861),(1520,130306826453197),(1521,6863008500583537827867),(1522,9187573055923261440200),(1523,75264598474123358187970760),(1525,48060409819999336426815512),(1526,255045873673483131460744527882),(1527,112443752355270242096283730),(1528,1121523866068074649),(1529,9150675060877680083144),(1530,7563885732483294199953),(1531,127006881923177),(1532,15772262588),(1534,133605092409491),(1535,1085495067505270953),(1536,133604757094517),(1537,1080963972637270070),(1538,133605360902291),(1539,1666466560019677234),(1540,136904701190297),(1541,12618090910408166268950),(1542,5903674262249538740366),(1543,12618090910408166268998),(1544,232749654376493142173167067150),(1545,2974031),(1546,1950089428668301334),(1547,1121528813669064913),(1548,1657395039200673889),(1550,2150183023526277184971203076702218),(1551,57128644878783260614418486),(1552,1896078671618916402),(1553,6715331001493094449206),(1554,39216647955993635042601702099306913932),(1555,1094503917571096746),(1556,1094506666551582924),(1557,13208386729564038815799),(1558,7859033637662647066764),(1559,819754099772031030),(1560,55617266144289887205113992),(1561,14698496147),(1562,1630361895557619754),(1563,8670987648019666911370),(1564,29922832695026112912244742),(1565,815239504021635225),(1566,1450157),(1567,1085497266528559277),(1568,10551947455322220896270),(1569,29922943411521552621125642),(1570,35063091988392191936053318),(1571,1117021362931564587),(1572,1008921229120831632),(1573,67707778714526292569571424),(1574,98416425255046),(1575,129758144315435),(1576,8966135548799832473746),(1577,1094498968963571890),(1578,73450582456316567458594962),(1579,16616688737389691836617105506075492358),(1580,8523422700980582056135),(1581,8043748777478558138458),(1582,1040455772025569414),(1583,981868288160776225),(1585,1441222253462396945),(1586,6789122481387425939603),(1587,1008885488952279121),(1588,576512433309614109),(1589,118207768813703),(1590,13651113095330943262802),(1591,66196141630987508627423274),(1592,111829918476942290041921591),(1593,1878064824006098994),(1594,70375052754982),(1595,11437499272096421175334),(1597,1657391190910009447),(1598,8855274911783164182555),(1599,128107534688406),(1600,118477903405421912725274630),(1601,16712007861),(1602,67707520536664406315245599),(1603,123705595469969),(1604,1121529913650028701),(1605,1026944424326987921),(1606,1035914781552861214),(1607,810742502202261534),(1608,1040455773099180166),(1609,1094503917571063974),(1610,1094503917638443174),(1611,127004733890631),(1612,136353603281069),(1613,7416311777694326096017),(1615,132506923630768),(1616,1504261105521393734),(1617,827014675118119710667733123086),(1619,136905507045564),(1620,8486321992267675230262),(1621,247615514129579596624601300998),(1622,7933045807683017572498),(1623,1026944424327389329),(1624,1121528814205984944),(1625,132505111339181),(1626,16174776493),(1627,6973711521513819275408),(1628,616567892599247385530509541520),(1629,1121528809910419486),(1630,16711852201),(1631,16711622837),(1632,134156593750204),(1633,2039989),(1634,16712040629),(1635,6789217058629136621718),(1636,120410617634973),(1637,73148498570861901959028936),(1638,16376045725),(1639,301758769300455438),(1640,1630362445917470779),(1641,66526762164256),(1642,1062978719843827884),(1644,6789217058629136621704),(1645,1288081172622204950),(1646,1099011914171326642),(1647,62128715694112),(1648,38689869402176441069002778),(1649,1288047087694594065),(1650,13208386729564038815782),(1651,85771571437601),(1652,119860794843274),(1653,16174653597),(1654,9150666051479267508390),(1655,9150639029324163661929),(1656,1098980575740788892),(1657,1080950778497736734),(1658,13651113095330339184727),(1659,1026919682631073959),(1660,102265185058831),(1661,133605361377415),(1662,120410080764061),(1663,136353603354803),(1664,16711852216),(1665,136903225057464),(1666,11437499272096421175318),(1668,968361341193633816),(1669,136905506594969),(1670,810742502202212376),(1671,1053941280395296874),(1672,9150404814659709632569),(1673,981870484633411611),(1674,708167594684214036332414230542),(1675,9187564043226314096808),(1676,1008926170479853643),(1677,8892357580805304287377),(1678,963853886832238615),(1679,1053944579600334891),(1680,4464548966684787605536),(1681,1035926881885814886),(1682,4464548966684519170080),(1683,711654509138894875),(1684,963870386016215063),(1685,8486186851288941322263),(1686,103915124400186),(1687,1504258906229702670),(1688,1117019163639873575),(1689,1094495120404390089),(1690,15101141191),(1691,175929444204576),(1692,11437373169657520111647),(1693,50180385245267462592221979176201240582),(1695,123155906297871),(1696,11806492700915456532505),(1697,11437247068317056942099),(1698,132506251944081),(1699,968367938397724810),(1700,134705208270977),(1701,2040037),(1702,111230326070596813047300186),(1703,131953811923116),(1704,16644964481),(1705,1035914785915191329),(1706,7859141725703172726934),(1707,202317723664401),(1708,8744693534779314937998),(1709,11143175551487534530598),(1710,1044962122311319761),(1711,11143157534889733341224),(1712,1914089222441812010),(1713,1630361895557619771),(1714,1080962878159519856),(1715,6125540270295956658545212006924322),(1716,8560329705972183736487),(1717,117570471193471488694116358),(1718,4722875442960160981024),(1719,15100780697),(1720,111829881506892948957519927),(1721,1843233),(1722,53332622663709),(1723,9187500967539676381337),(1724,117653515804703),(1725,8966135553199758000274),(1726,117570471175457090184601610),(1727,2028481148239060909712996319707142),(1728,156546505898354161178027518096747805097990),(1730,16712097961),(1731,136905372278937),(1732,8633778846318163615771),(1733,224307486441571),(1734,132506251952273),(1735,1482931),(1736,16712097980),(1737,15237528551830545948698),(1738,117570471193476436697694214),(1739,1630427866926506043),(1740,16616688732437931716369072554770653190),(1741,1080947480969617441),(1742,12322934004626560786446),(1743,108211921663782136048042022),(1744,1855545176132223073),(1745,166030215585830),(1746,86871619936289),(1747,86446239720618525666312216),(1748,981883686357368922),(1749,86871888371745),(1750,503637843795665278203456558679590902759458),(1751,4125801216374089959042716313193170709441216546),(1752,950361788171845811),(1753,1121529913650503862),(1754,16309199036),(1755,132506923434160),(1756,1035914782559707169),(1757,75264598415575460902961320),(1758,1085496717980680364),(1759,38690090848697360352739384),(1760,8043618171433854951451),(1761,21269737268364250137556007399157022730),(1762,111838994743435552883564647),(1763,8855405544213125972112),(1764,4722848419710780194842),(1765,11142887365098558701582),(1766,9150593984536695742522),(1767,981871590654828571),(1768,86446460955412531660677152),(1769,6973355707450805149722),(1770,109416051798313061766135850),(1771,120410953146515),(1772,126455045496966),(1773,837753100084658209),(1774,131953677172766),(1775,5829828728713110102049),(1776,846807208674009653027745235014),(1778,55616380669045303061651592),(1779,564549020739889268130908872841),(1780,7748470262960195641433),(1781,103371053621235555769139222),(1782,56523111936245023673950241),(1783,12323388913819731968031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c47f84251665 0x1d2412f859f0b66 0x15c444985290f16 0x2244021853510b2) (w 0x245433a82b9112e 0x28045db86448573 0x167c2d982b90226 0x15c4449825f0a52)) (q (w 0x2244021878b0e92 0x173444b853510b2 0x3342089c36f0382 0x18242d986310a9a) (w 0x12d41aa86490c96 0x1e2c3a486790ef6 0x224c3c382b984be 0x16c25a8859074a))) (q (q (w 0x1b7c5ca43a59122 0x16243c3454d8cf2 0x21641b988010b13 0x7061b781c10b9b) (w 0x18c64f6827d1b79 0x1f343e98dc50f9d 0x35c0878dea8dc3 0x8d64d382348eaf)) (q (w 0xc2c0628d8f0599 0xc8c3708757046a 0x137c2a6844f061a 0x1c340e088ff084a) (w 0x1d243c689bd122a 0x10c29a85710f16 0xbc45db475786de 0xd5418686490266)))) (q (q (q (w 0x12a41e78385070e 0x258c370839d021e 0x16c26f8461171e 0x1d243ab84b5098e) (w 0x1e343c586df137a 0x14d402185710cf2 0x1922178c1c106de 0xc2c29b86b18d62)) (q (w 0x1b862a6830d046a 0x1c3402d849b01ae 0x113c1b7846b122a 0x12d447f842509be) (w 0xdbc26f846b00b6 0xbc602181c105e2 0x131c6f4888700b5 0xc340914757896a))) (q (q (w 0x97c15c8afe8247 0xae63bc88190e02 0x16426e8a090d61 0xbc409c805b0572) (w 0xc2a358c36f0226 0x2e3c5294701846a 0x10c17886b10186 0x2e5c49846b18226)) (q (w 0xd5467f830a90ff 0x21fc37048ab861a 0xdcc52984910272 0xb9c1b646e1971e) (w 0x23fc21286e090ff 0x10c08986b105e2 0x1e1c45583868227 0x12a436f892d046a))))) (q (q (q (q (w 0xdcc4988679094e 0x44c25a84c700b6 0xdbc02182f10272 0x10c29a836f0ae2) (w 0x21846e488bc8227 0xf415286bf033a 0x14cc2f582b91af6 0x1bec3848139175a)) (q (w 0xe9452388ff0f1e 0x12d43c688ed14da 0x30c303419d80b6 0x14cc0ce83a58182) (w 0xdbc08982f10086 0xdcc4a38180833b 0xbc41b785cd1692 0x1ac6299819d0226))) (q (q (w 0x369c1e78b5f0e35 0x258c49688890ee2 0x5ec0c0804b00a2 0x113c23184a906e6) (w 0x19444868757110e 0x17340ce82f10086 0x1ac4263836f0226 0x14cc08982f1074a)) (q (w 0x14dc64c8cf0833b 0x35c2a6830d0616 0x59c26e844f0936 0x109411a82b900b2) (w 0x4e43c688ff0e12 0x16c2998b4d096a 0xbc4089819d06de 0x16426e42358086)))) (q (q (q (w 0x8d42358c5303fa 0x44c299819d074a 0xc34380419d85e2 0x8d647f88fb084a) (w 0x24da15cc3951501 0xbc4388805900ae 0x8d20cec19d0086 0x5d43018de90c12)) (q (w 0x67406080bb0186 0x70408982f10086 0x7540e987948227 0x202c6b187fa833b) (w 0x1e2c3a488011336 0x36e41b785710392 0x14d4089804306e6 0x36ac0b28dec8383))) (q (q (w 0x1c241d38de0846b 0xbc625a8da50f1a 0x54c1ac83571b85 0x97c1528a7f1422) (w 0x2004299880b1af6 0x187456e45378ffa 0xe9c33d8499057a 0x14dc2de8bcf1352)) (q (w 0xbc453681c90ff6 0x248c0dd805b096a 0x19e43bd8da50a12 0xf46dc878d0e12) (w 0x1074304854a857b 0x16cc286850f0c8a 0xf7c1bc88370b46 0x202c12f84a7089e)))))) (q (q (q (q (q (w 0x1e2c3a486790ef6 0xbc6400878f0df6 0x14de4448c7f1269 0xbc429b892b1a35) (w 0x72440387fb156e 0x10c6ef82bd021e 0x36ac28489231b4a 0x14de08983731b72)) (q (w 0x113c237876100b5 0xb0c08080c9018e 0xdbc3c687090a6e 0xdcc6d28dab1b72) (w 0xbc229bc1c10226 0x43c0e487fb126e 0x377c04e8057057a 0x8d46dc8da50086))) (q (q (w 0x300431a409d8226 0x376409642bd861a 0x30c6f482bd0616 0x27406080bb016a) (w 0x369411a86790ef6 0x6ec0e0853706e6 0x73c397409d8226 0x15c46e2880a816b)) (q (w 0x1e2c4de8749101e 0x14d41b781c90f1a 0x2741b98db90086 0x12d454c40c18226) (w 0x137c227846b00b6 0xdcc060836f1b72 0x377a060c113013a 0x36ac060816702c6)))) (q (q (q (w 0x276089809d06e6 0x2fb2060c45b1b01 0x162443441138556 0xdcc40881c906de) (w 0x1bf45d841c1813a 0xaae0b9817c846b 0x33c215ec50300b5 0xaac15e42f197b6)) (q (w 0xe74549864a8557 0xdcc0bc45378d26 0x352c29b818506de 0x12a423083b10a3e) (w 0x1a4c1558119094e 0xdbc1b98bd68557 0x2afc27042ab8556 0x352c23083b1073a))) (q (q (w 0x134408c84a70952 0x2002155c2ab0d26 0xdcc2a5c4ff0a0e 0x33ec26842ab8556) (w 0xec4657844c8b13 0x294c254851b08c2 0xe5c5c645cd8d26 0xaac34989630b9a)) (q (w 0xaae2c484d10232 0x2dda2c4c507100d 0x173654384a908c2 0x2032358c5071011) (w 0x141c3db46bf8a0e 0x17341cb8b808dc3 0x134434985890232 0x1732155c3730556))))) (q (q (q (q (w 0x1c062358aaf1342 0x173451f83e70b8d 0xaac38085350b12 0xdcc1b784d10232) (w 0xaae2a584d1175e 0xaaa268c4ff1121 0x13fc3d242ab86e6 0x1bc628386f08b8f)) (q (w 0x3372380c3ed09b9 0xa2c2e747118c36 0x118458985d10426 0xdac03345cf94a6) (w 0x7b4069800b02ce 0x19e0048bbb151e 0x13722e7cb8d0b9d 0x141c40545d187d2))) (q (q (w 0x1cbe283880e8e37 0x4ba3abc4611501 0x5b423447618916 0x150c2a285e088d3) (w 0x1dc60b88a968a87 0x201e1f4817709c1 0x21621e6c3cd0771 0x255c69b488789fe)) (q (w 0x1bc423689fc9157 0x141c3fd48af900e 0x17462e88a5291db 0x294a482c4ff0fc5) (w 0x375c37887018e02 0x16242a5839d08c2 0x1a4c220843b02fa 0x2e12496c5d70556)))) (q (q (q (w 0x276447a83550eba 0x11846578a15123e 0x193c38d85d104be 0x16240be84250d26) (w 0x43c6e345d18a96 0x32bc2d681ed1526 0x1384230805702ce 0x1bc42e883ed09ba)) (q (w 0x175c34981bb1bae 0xaac2a5858902fa 0xdbc476892d0d7e 0xaae1b986930a3e) (w 0x141e15585070ff1 0x1a4a2e8cae914a5 0x26fc50145cf8b9e 0x18241aa85f3125b))) (q (q (w 0x1384322864b0272 0x2cd41ce84031526 0x280a498c2b10d26 0x14dc27083550272) (w 0x341249bc3930806 0x24ac68180d7061a 0x1b3433b8937073a 0x1ac429485f50ede)) (q (w 0x1cbc15885cf1262 0x113c297871b0a0e 0x5f42e884611392 0x24c62c485d70d26) (w 0x100c5498b7309c1 0x5f43498b35073a 0xcc09949378b12 0x7b4003810d0662))))))) (q (q (q (q (q (q (w 0x13841b38365131a 0x100c4578537145a 0x147c65789c90726 0x1a4c0be85890bae) (w 0x1b9c50b40339782 0xc343048c6d0ede 0xe741e88d030c76 0x6ec49b86b10066)) (q (w 0x24c4476851f0b9e 0x113c297871b0e5e 0x5f42e884611392 0xce34985d70b12) (w 0x137c38080bb0de1 0x118454384a70a6f 0x5f4349843b1392 0x2abc29b471b8b12))) (q (q (w 0x14de0be8a87094e 0x100c5498c4f18dd 0xc5428348af8d26 0x1b244d885da9263) (w 0x16cc49580d71a0a 0x265c5898bf31262 0x16240be84250c9e 0x22ba498c72f0a0e)) (q (w 0x22be3498a931216 0xc34682860913cd 0xf4468180d70c76 0x24c4457839d1256) (w 0x1afc283872f0562 0x14dc230844f0e36 0x5f401985890bae 0x1ac4112895e8d7f)))) (q (q (q (w 0x2fc08685650dc2 0x17341e883cb01ae 0x2db45e186f1073a 0x11b423086bf11da) (w 0xcc28f85370376 0x5f4349864f0bae 0x173a019c5070b12 0x2ec65645079392)) (q (w 0x14de15584df094e 0x1bc2019c0330a95 0x33ec29b84a70206 0x11ac26f84dd00b2) (w 0x275a019c17d0066 0xcc2a5417d8fc2 0x14de09589728067 0x224a2a5c1cd0f29))) (q (q (w 0x6bc26f458989fe 0x209a2e6c033094e 0x140c03645cf872e 0x72c0e887968a07) (w 0x152e2a587b48d63 0x1afe0fc820719d9 0xaac51a80751371 0xcc0f185c70376)) (q (w 0x13fc44b46e18d26 0xd6c12f896c89ff 0x1c6e0b88b548de3 0x2342397c3710065) (w 0x355c42747e198b2 0xdc444348278f3a 0x147c34946f18de2 0x22be5cd8032912f))))) (q (q (q (q (w 0x78c48286f10b8d 0x1a4c32781bb03ba 0x1624349851f0066 0xcc0d286928b13) (w 0x18543598d908b8f 0x1acc53d864c8de3 0x175c15589c90c3e 0x5bc39646b38d26)) (q (w 0xf2c251416b82d6 0x11ac230850682df 0x175c34989630ba2 0x27e401945078b12) (w 0x164c32048d18d26 0x82419988af11db 0x1914177836d041a 0x10243b881730c96))) (q (q (w 0x24ac5108b0309c2 0x17443cd846d11a2 0x147c0ee81e30d66 0x1a4c2838d4b0b8e) (w 0x16242eb80330556 0xbbe459839c82e7 0x140a036c37100d9 0x5ce39782ab02e6)) (q (w 0x4bc09a82e901a9 0x140e2de8ab881ab 0xe7451084090b4d 0x5cc349853108c6) (w 0x141e2eb892b094e 0x50c0f8838f15a5 0x31dc2fa80db01ca 0x13fc4f082b11266)))) (q (q (q (w 0x1b7c36187650a0e 0x129c2688387089e 0xdc40d986e1110e 0x6ec0ee89050626) (w 0x1a4c2cc80330c9e 0x28d4519895302e6 0x171c44b8a370556 0x13842308a2081b7)) (q (w 0x225c0d881b30b9a 0xaf434989630066 0xce06d803306e2 0x1f7a06dc6b10a95) (w 0x2a82072c7bf0396 0x8c25441438066 0x6fc3cb4023804e 0x7244504027838e))) (q (q (w 0xaae0ea87ac82e7 0x202a15ec1c91001 0x6fc3f1417382e6 0x7143da44d19002) (w 0x141e0e987ce89ff 0x236a2a5c033148d 0x16260198d4101c2 0x2a9a155c2ab1141)) (q (w 0x7443d345c78c32 0x13e20cec19d0f8e 0x1adc14b45cd8e26 0x222a2e8c033044a) (w 0x163454742bd857a 0x193e6a58a2c8baf 0x13fa349c0231559 0xdcc42244ff837e)))))) (q (q (q (q (q (w 0x1ace21888948d63 0x226235bcdd11115 0xec448d46e18cae 0x19e601986788e5f) (w 0x200a283c5071141 0x1d966d587e5037e 0x221e0648103025d 0x1f8a44bc5bd167d)) (q (w 0xdc66c47e3839e 0x23460318a5c915f 0x1e1a46dc751070d 0xcc57647878066) (w 0x1edc0e587d6920b 0xc4c3e244ff89fe 0xcc2e681a89217 0xa6414d885e8b9b))) (q (q (w 0x12a422787169237 0x231238bc033094e 0x108c21083df0862 0x38466d49318066) (w 0xcc427880d0fa2 0x89469588089267 0x22fc112884e926f 0x1e36019878c928f)) (q (w 0x1e624a9c03319a5 0x20424abc7d7039a 0x1fe24afc8a70392 0x29224cbc8450392) (w 0x16f4325499b8066 0x269e2a08dba9343 0x255a4d9c58d0bc1 0x148c2238027804e)))) (q (q (q (w 0xcc0d349578376 0x6ae01981aa834f 0x146224cc0330931 0xcc28a45198066) (w 0x6a601981a88a2b 0x13620d6c0330359 0xcc26b44d98066 0x135601984d489af)) (q (w 0x144a28bc0330a2d 0xcc24e45138066 0x127e019849e893b 0x136a24dc0330935) (w 0xcc49244db8066 0x107e019841e924b 0x1072210c0330841 0xcc211441d8066))) (q (q (w 0x26b601989ac8847 0x2952475c03311d5 0xcc53249b98066 0x275e0198a82937f) (w 0x23ea4ecc0331509 0xcc32848fb8066 0x1e2e019878a8ca3 0x1e3a48ac0331229)) (q (w 0xcc5a9478f8066 0x27860198a7e93bb 0x2d424f3c03315b1 0xcc47f4a178066) (w 0x1cf6019873c91ff 0x2f12160c0330581 0xcc13f4a238066 0x28b60198c6884ff))))) (q (q (q (q (w 0x2a4247ec03311f9 0xcc54a4a338066 0x28de0198ca2946b 0x34524a2c0331289) (w 0xcc3944a478066 0x29260198d248e53 0x284252ac0331a41 0xcc1294a118066)) (q (w 0x296e0198c7484a7 0x245a525c0331495 0xcc52b49178066 0x29960198afe94af) (w 0x304253fc0331ae9 0xcc66f4a838066 0x2a460198ce0950b 0xf0a54ac0331b7d))) (q (q (w 0xcc48343c38066 0x2a660198cda920f 0x2b5a04ec0330139 0xcc0214aa18066) (w 0x2ab60198d6c8087 0x29da3afc0330ebd 0xcc2a64a778066 0xce01981c08a9b)) (q (w 0x25a20e0cb891229 0x187c3fb4aaf848e 0x146c45b8c168fef 0x2b4e4b18be49593) (w 0x1fe256bc70d0939 0x24ba0becd2902fa 0x352c5c043018602 0x185449e8ad295b3)))) (q (q (q (w 0xe9c39c8422927b 0x146c53d8aa88e73 0x29ee5648ad90c2e 0x212a4b2c965093d) (w 0x141644088090a0a 0x2ae256ec1391315 0x6aa574c43b0bbe 0x9e45394aed80e6)) (q (w 0x2a62577c5dd0bb6 0x24345764af1921a 0x2bd657a842095ff 0x1bca587c063031d) (w 0xcca260c4c1098a 0xe7c21044c585d6 0xf7c12f8944964f 0xa5456f84209663))) (q (q (w 0x24fe49f851895bf 0x1e8e14a87a30841 0x2cce3258a930899 0x1d7428b84010bb5) (w 0x17ea21bc4370e46 0x17ee31f830b06de 0x145e21384e90a2d 0x164a59dc9890841)) (q (w 0x9ec5574b4598fe 0x2d462188518955f 0x315a5a9c2390521 0x29c022801b0472) (w 0x6ac0d482950526 0x2d7e16c890d0d76 0x8b42c1832916dd 0x2db630f8aa6845b)))))))) (q (q (q (q (q (q (q (w 0x2dbe560828714bd 0x234a49fc93f070d 0x8f45394b7384be 0x2d4e5a98d6694e7) (w 0x1b9c1c38b5f0709 0xc3c1ab838096bf 0x95c12e866b040a 0xa54149821d0446)) (q (w 0x19445bbc6e70d76 0x56c0dc806f170b 0x21d445a8b87814a 0xdcc428865d106a) (w 0x73c3f8837110ce 0x2e260e4880f0376 0x2e3604380850e41 0x2e5628986790e45))) (q (q (w 0x61c5cbc41b0135 0x2eb645b812f019e 0x62404d89c10c95 0x19e43ae812f030e) (w 0x1c840188bad1196 0x2e245c681b902ba 0x1fc40ea87b10cba 0x203c0e987d3039e)) (q (w 0x233a4e0c1bb0392 0x2e2618683150c82 0xd5c1ac82af1395 0x2e241c082fb05fa) (w 0x1d7421885dd0ad2 0x194433c86e70d9a 0x197441a8875116a 0x414390803d01ae)))) (q (q (q (w 0x203c0e987d301fe 0x26ea4e5c8cb0392 0x33c5cb4b8987da 0x219c4e5818f024e) (w 0x1c84031815d06e2 0x270407f8105171a 0x1fc43d8837310a2 0x73c0ea880f0fa6)) (q (w 0x6ec45b81c903a6 0x195425a8b948e43 0x272e04181ac9383 0x6b45c6c6751229) (w 0x2e5e65584d8972b 0x1c863908d731149 0x2eb6031815d031d 0x27825d7c15f09bd))) (q (q (w 0x146c4524bc384be 0x15325e2c4250862 0x19c469c454d8cae 0x25fc26d4bd78d1e) (w 0x17d438a84da97b3 0x2f9622b899a8e2b 0x1a5213ac44504e9 0x160c44444458562)) (q (w 0xe4c1cb843b0a02 0x163e2c78bd28a03 0x136a34ac4250839 0x24b4638488988ae) (w 0x2fa665d8810925b 0x1af25f9c5291191 0x136a35ec05b1782 0x26d446247138e26))))) (q (q (q (q (w 0x2fee26d83d907be 0x6a24f7c9ef0b75 0x127a600c6ff121a 0x1bec386841d1612) (w 0x2bb2364c6c90d96 0x227259dc0731676 0x196c4514c118cba 0x8546084c1b8cba)) (q (w 0x21a2627c2170422 0x2c844614c578cae 0x233a590c8c9119e 0x197444f4c598cae) (w 0x31a632d88ca98c3 0x2112637c65d1141 0x32cc6084c718cba 0x359263ac64b1402))) (q (q (w 0xac44324c798cb6 0x31a45288c289933 0x31e2528c44f08ae 0x30a64da864905ce) (w 0x32766a4832f0c85 0x2322651c65d1149 0x195c45d4ca58cae 0x248c0d4894099a7)) (q (w 0x336632b87d499af 0x77466dc6570fe5 0x33760a381511302 0x219266fc45f1b11) (w 0x337c4494ce18cb6 0x33c632d87ee99bf 0x203267fc65b1129 0x196c3e84d078cb6)))) (q (q (q (w 0x346e32d88849a2b 0xad622e82b50e29 0x96e131825b13dd 0xad2131c65d1135) (w 0x18545c842b582a6 0x3044195892e8e2b 0x25e42ff82df018a 0x19743d340c59326)) (q (w 0x26dc4a542df80ea 0x243433b8cd71602 0x182429485ef0ede 0x31bc227813906aa) (w 0x1374270864b0c8a 0x112c2048c4916b6 0x306c0478ad31946 0x97c637408f9326))) (q (q (w 0x306c1aa86310686 0x2b2462c43439296 0x1f540748852925f 0x33744ff49b78cae) (w 0x254c3d949ef98ae 0x84410a8cd293ff 0x195c4294ac9842e 0x335e32b88c299a7)) (q (w 0x3382690c37118ad 0x22fa692c14706e2 0xdcc4274d298cb6 0x21060e288409a7b) (w 0x107a383c7070931 0x1c2437d849b1956 0x1a3c34883a90742 0x350603981ab1676)))))) (q (q (q (q (q (w 0x358e31f8a431851 0x52c38f84f509ad 0x107c1ed8a4d0d5a 0x354238fc97f0df6) (w 0xac46034d639ac6 0x33f40c28ce10c92 0x13742278c1b0a3e 0x33f615882fe980f)) (q (w 0x115c3ed852915d5 0x35b61b98d0695d7 0x12a26bac1e30a3d 0x31e229bcb290a6e) (w 0x34a46558c0917f6 0x346c1d383a90742 0x25fc37d841f0a6e 0x262c3468691073e))) (q (q (w 0x33c44e780731882 0x220c68387af0f36 0x35440f083fb03ce 0x109432d88b11062) (w 0x306c28f81bb0a36 0x12c438f453799fe 0x350434686910926 0x38c039818315da)) (q (w 0x20c432e8d0703da 0x146c21288b110e6 0x33fc60d851f0376 0xe841d485371a2a) (w 0x31a2249c65b0f5e 0x1bc4304835b125a 0xdcc6b18ce1109e 0xf641ef88c506e2)))) (q (q (q (w 0x14dc67f865b1aa2 0x306c28f81dd19e2 0x18402f87848e3f 0x19fc4bf808d09b6) (w 0x1d420f86ff0dee 0x109445888310e3e 0xea467f81bb0a36 0x33c432d87af0742)) (q (w 0x306c28f849303ba 0x124c0ee8cf11a4a 0x17e67f8c1b0a3e 0xf641ef8c291189) (w 0x290c346897f09b6 0x187c52881bd0c7e 0x32bc6838cf1139e 0x17c0f186c7087a))) (q (q (w 0x22cc6a883a71a52 0x306c28f851b0cb6 0x17e29b8d1519fe 0x294407189650379) (w 0x341c678861f0736 0x78c363843d195e 0x306c28f851b1aa2 0x2360718b3a80c3)) (q (w 0x15020dec0750841 0x1bc4558824f0516 0x261c41d8aa91b22 0x113c22b8c6912e6) (w 0x78e2488cff1aa2 0x13540a284ef0dd5 0x12ec2588a4d09b6 0x127c24c80dd01ce))))) (q (q (q (q (w 0x1be44bf870903c6 0x77467881bd0dee 0x1ebc3cd808d1a0e 0x21cc418805f00c2) (w 0x109432d88b31162 0x306c28f81bb0a36 0x17e29b8d1519fe 0xd6c0a38a031a79)) (q (w 0x1bfc33b837119c2 0x147c0ee81bd19e2 0x33fc60d851b084a 0xd9c67040618cb6) (w 0x7b44c5819502a2 0x2e406180611a0e 0x102c5548c6908f2 0x24ac253844d1526))) (q (q (w 0x147c0dd84251aa2 0x17c442853719fe 0x146c3cd865b0f5e 0x27e468340619836) (w 0x1ebc03080d71676 0x147c0dd851b084a 0x31e2030c65b1836 0x35445e0864906ca)) (q (w 0xb9c2e28c78811b 0x354432486451606 0x32bc30f863f1486 0x22cc6a88443087a) (w 0x31e206ecc1b0a36 0x1bc45e3832b0516 0x2ca44b98aa91b22 0x3743cd8061073e)))) (q (q (q (w 0x354429b805f110a 0x17e60d851b0cb6 0x1cb45ed863900cd 0x45c193811918f2) (w 0x146c4598caf1aa2 0x18660d851f0256 0x138409c898b1ad9 0x1842548a21073e)) (q (w 0x147c0dd84251bae 0x146c4598caf0f5e 0x18602f8c1b0cb6 0x28841cf8add09c1) (w 0x7840958d070952 0x6ec21280610666 0x22cc65787af0a3e 0x17c65f865b0a36))) (q (q (w 0x213a030cd511836 0xcb46838c7d088a 0x6ec60d8d5103c2 0x7b2033cce1061a) (w 0x2efc033833306e6 0x2df42018b911792 0x185463480611a36 0x354465f8c7917b6)) (q (w 0x22cc657805f0a3e 0x18632d8c1b0a36 0x19e3b88b9b0e59 0x1b440878a03109d) (w 0x338c01c868d0266 0x19c68381ed02f2 0xd9409c898d19c2 0x30cc5be835506d6))))))) (q (q (q (q (q (q (w 0x2a4c201864b09c2 0x1884226859318f2 0x18fc3208d0318d2 0x6ec6a8806112e6) (w 0x32bc3d7805f0a3e 0x196c60d851b1166 0x4cc086820680c3 0x2df41b6898d100e)) (q (w 0x100c32584e11866 0x340c128844d1526 0x146c0f383310c82 0x8341078c1b0a3e) (w 0x19e6a88a430c2a 0x6bc1b6892b1665 0x147c28d84e11602 0x27e451040dd9836))) (q (q (w 0x83c28f81ed01ba 0x22cc6578067041a 0x1bfa06ecc1b0a36 0x288420f80d715fe) (w 0x213a073c07307b2 0x12a44ea8119180e 0x338c103839f0d1a 0x30cc09c81671316)) (q (w 0x77468380e709c2 0x147c0dd842501ba 0x22cc65787af00be 0x31a432d8c1b0a36) (w 0x35440308a430c2a 0x1b2411282fc81bb 0x15940748d29074e 0x2a3c1868241109e)))) (q (q (q (w 0xbbc1e583d11a06 0x37468d8b7d0806 0x290c30a80671a2a 0x22cc6a88caf00c2) (w 0x306c28d84250cb6 0x23443f405f80be 0x19245ed863f1486 0x354402f8a590c3e)) (q (w 0x2240dc405f9836 0x14a4112867280c3 0x31c46378c610626 0x16a033c65d0f8e) (w 0x27e4253408986e2 0x97c4d08c6e811b 0x1b44501834506aa 0xc4c1588d050d8a))) (q (q (w 0x2344a587c718e2 0x129c1b880d7022e 0x115c22780891646 0x18ea06ec65d00be) (w 0x3482073caa70d72 0x4664c9851f19ba 0x19a095c61f15b1 0xe7c2f58b791656)) (q (w 0x4ac25380d70946 0x106c4e1406781ce 0x2b0456a8cb10db6 0x2c8c32580671502) (w 0x45c073861f1a96 0x19c5a1412b894e 0x352c30f81170256 0x2240738b23094e))))) (q (q (q (q (w 0x17c22b80dd0232 0x14ca033c4c9089e 0x18542ff857f13e6 0x22653d8ca3130e) (w 0x34206ec8dd1701 0x123c30180b71b1e 0x147c0f08b810c36 0x2b244c98c590d0e)) (q (w 0x17c22780670112 0x147c0d884de80cf 0x146a05bc9930dc2 0x352c068cb810fee) (w 0x113c03380b70267 0xdf4545414580be 0x187c1b68cb30506 0x2d3c3228a010c96))) (q (q (w 0x137426f89e302be 0x35242bc864282f3 0x5140bc894c832b 0x17c2278067016e) (w 0x264c0bc805e80cf 0x18242948a0e828b 0x11dc597863b18c2 0x328c63785b3072a)) (q (w 0xf644c989870a5e 0x16f42e483f30012 0x5e45e5839c82f3 0x6be4c985c9189e) (w 0x2c04324887f0c85 0x313c4c9839d0c3e 0x18ec4c941bd9376 0x31843b48c7083c7)))) (q (q (q (w 0x2c0459785d71296 0x182431087151822 0x6bc0de839503c6 0x264c4c38ca30a5e) (w 0x31bc2e485cb0b66 0xac439b41af8b7a 0x31c443d894b074e 0x11846518bc10a52)) (q (w 0x2f9c6088c6106e6 0x162c2c6857f073a 0x16f463781af0ad2 0x19c02f85cb0b92) (w 0x6be0a28c4f1326 0x168c05680470225 0x1d341a1833f0aaa 0x1dbc3b586771206))) (q (q (w 0x31142f7825f0712 0xd9429482711296 0x18246378c1106aa 0x2d6c500864b1946) (w 0x2f9c29a8c61163a 0x162c2c6857f160e 0x98c62789930ad2 0x6f65ac864a8227)) (q (w 0x109420d82df083d 0x1dac1ec86fb0bc2 0x187c1b685f31376 0xac4322864b0c12) (w 0x6f460885d718e2 0x328c0ca8c4f1296 0x5140d78113130e 0xdc44c9805f00ce)))))) (q (q (q (q (q (w 0xa0c20d8a048227 0x178c322864b0c3e 0x313c4c9805f0bc2 0x6566658472828b) (w 0x78e32281af8c3e 0x15fc2c581131552 0x5164c9805f028a 0x3164c980c512e5)) (q (w 0x235c26d83ab02a9 0x1c643ba855311b2 0x1d2c3a786130efe 0x328c294859d141e) (w 0xb445e0894b018a 0x3184299847b0c3e 0x16342bf839d1822 0x313c02f85690b16))) (q (q (w 0x31bc1ef89930c4e 0x14a45148a0e84c7 0x264c4c38ca307be 0xe741d7847285bf) (w 0xb7c6308b6d0abe 0x31bc13189870a5e 0x16cc2e585c90b7a 0x264c033805f028a)) (q (w 0x516089894d189e 0x98e2de852f1771 0x91c60882830c95 0x188432082631962) (w 0x2242f58aa70afe 0xbbe02f8993028a 0x140c20189b318e9 0x3112193c9930b4e)))) (q (q (q (w 0x30441d382830bd2 0x1914500887b0c12 0x14a4033812b0c96 0x17ac29a832718de) (w 0x51404482ef18c2 0xcae02f81131326 0x191443d860915d5 0xcac212812b8256)) (q (w 0xc9c6378c61129a 0x2242f582ef0a6a 0x17c0898993028a 0x3184095894c8657) (w 0xbbc29a832718de 0x264c0a280890bd6 0x163458c805f0226 0x4ae02f89930656))) (q (q (w 0x154c1d380e710f5 0x15a4304874b0efe 0x14a416f8a0f0b3a 0x16cc2de8c6f07be) (w 0x2241778c610256 0x264c089894d028a 0x2e02044c06700be 0x151c4e441138a8a)) (q (w 0x4cc044412b9582 0x1244552413380be 0x147c1b889ee828b 0xd541ef80890266) (w 0x19143248ca50b66 0x4cc370805f13e6 0x1c6408c84da85bf 0xf7c29485ef0eda))))) (q (q (q (q (w 0x152429a8503194a 0x17c2f58b8f00ce 0xb7c30481330dc2 0x466099811885df) (w 0xd5408c892d1a41 0xdcc66986090c96 0x46616f81330dc2 0x335c08c85df0289)) (q (w 0x4cc2f5852f05de 0x46602f80890882 0x122408c808d1309 0x2b24044805f1392) (w 0x348208cc13305be 0x2344c289b71a0a 0x149c2f7876f0d9a 0x272408c84890a06))) (q (q (w 0xdcc66987510a36 0x2b2428f81e100ce 0x22409985eb171e 0x23616f860900be) (w 0xe4448187411565 0xf1c1c583dd0ed6 0x283c2f7853b0c5a 0x14a41d38c450e0e)) (q (w 0x1564147859e8233 0x1bec481874d1a5e 0x4941bf42df874e 0x127c24c86290faa) (w 0x46416f86e30e16 0x19c2e983a70a52 0x4cc28f81e10376 0x335a033c08900be)))) (q (q (q (w 0x16cc2ef8067028a 0x26141aa8ca50a5e 0x118432489f30c8a 0x1094220847b0912) (w 0x132405b851b1702 0x4cc56485eb011a 0x374a033c08900be 0x16cc3248cdd07be)) (q (w 0x173c46e861b0dc2 0x19c62c80890a3e 0x17c5c08133194a 0x315c04481331592) (w 0x372046c3710266 0x19c62c808d0b7a 0x22402f81331592 0x2c841ef86e080cf))) (q (q (w 0x177c2b1874914a6 0xe7c34684890b66 0x2cec57686490c96 0x111c0f687b306ce) (w 0x260428d8b81084a 0x2b2428f81bb00ce 0x329402f8993171e 0x315c17e821b0a5e)) (q (w 0x264c02f892f1a0a 0x334c66c80e10ea2 0x32da044c0671302 0x16f428d864b088e) (w 0x24bc6828c570112 0x336407089930a3e 0x334c3a880671302 0x1c445c0408980be))))))))) (q (q (q (q (q (q (q (q (w 0x23432b8088811b 0x264c56482fb054a 0x3364070875100be 0x226033898119a6) (w 0x6ec57687470f65 0x38402f89930a3e 0x19c4c08cd319b2 0x22436586750cae)) (q (w 0x27cc24484a28113 0x107c1ef808d994a 0x262c348839f0df6 0x6ec37081411882) (w 0x19c4c080730a3e 0x146c2128ac91702 0x338a05bc99300be 0xf6409c841f1312))) (q (q (w 0x2dc23084dd09be 0x6ec28d8b81084a 0x1ecc03981e70fe6 0x2b2428f81eb0cae) (w 0x19c4c0899300be 0xf7c1cf808c816f 0x1a4437d841f0842 0x2e040dd8981123a)) (q (w 0x19c1b78c57084a 0x22428d8ac90a3e 0x22602f8993016e 0x192a046c6570f65) (w 0x118426f8b4f030a 0x23403980890dc2 0x146c5c0844703da 0x147c0338981016e)))) (q (q (q (w 0x22602f89931592 0xf6409c8c01083d 0x335a05bc4dd09be 0x262c1d380dd954a) (w 0x23404489850272 0x27cc233852f088e 0x2dc24486450bbe 0x26040dd84250882)) (q (w 0x2b2428f89c900ce 0x37208cc05f1326 0x1d244ea82a30a52 0x13841ec841f0dee) (w 0x14bc65285df0232 0x119c4f98645125e 0x19c4c080b70912 0x110421280890376))) (q (q (w 0x2b2402f89c90a3e 0x79c66d40dd9326 0x6ac62080e319b2 0x24ba08cc1bb1326) (w 0x2374304852719ea 0x32942de89f30a06 0x275437d841f07be 0x1b8408c868d0d22)) (q (w 0x109421d89c901ba 0x2b2428f80671302 0x2244c2805f1326 0x232044c9930a36) (w 0x260404480730e8e 0x226033805f1326 0x23631385c117d1 0x37603380831281))))) (q (q (q (q (w 0x23403987a9182d 0x17c06e851b088e 0x18ea046c08900ce 0x162c2f140dd9a92) (w 0x225a08cc08900be 0x2eec5c88c11187a 0xe4c1ca858b127a 0x49602f80890bae)) (q (w 0x2eec60885cb0379 0x4ce02f80890bae 0x318429a8275011d 0x2f9c099857f0bbe) (w 0x22402f8125016e 0x19c4a08963011a 0x18545044145884a 0x318461984dd154e))) (q (q (w 0x1bec20f8d2f07b2 0x5146388a450d22 0x234044805f084a 0x51624880671282) (w 0x2b0449a85c90e29 0x6165538b6d0afe 0x1bec24f8b090845 0x3d434786910e12)) (q (w 0x4e456641bd948a 0x9d626e84df07b2 0x6a2151c5bd0bf1 0x1cfc270890d0272) (w 0x14a439c855307b2 0x328c29a82a318de 0x4cc2b4827517ce 0xe9c0de8c71024a)))) (q (q (q (w 0x12440a2818518c2 0x258c046808900be 0x31d2092c0671282 0x30441418991011e) (w 0x14d42e4864b1402 0x31842308be7073a 0x234099857f0d72 0x22402f85d712c6)) (q (w 0x192c1418118811f 0x162c5dd8c110b96 0x22402f85d7011e 0x108a047c12510f6) (w 0x12a4270839f07b2 0x6ac0d480d70272 0x1dbc3b5890d0df6 0x2f6c5218c108233))) (q (q (w 0x14a449d8c6e8267 0x17bc2938bb918c2 0x4ca0a2c08900be 0x4ce324863f05ce) (w 0x31845cf852918dd 0x17c1b28bb91822 0x17ca0c2c5270112 0x32b20dec9b91616)) (q (w 0x17bc198844f13fa 0x252c1b281851822 0x31c418681bd0562 0x19c4a08119011e) (w 0x328c3108609011a 0x49443d81330c2a 0x31b4637408f8112 0x318429a82a3089e)))))) (q (q (q (q (q (w 0x190456a858b0d72 0x250408c896300be 0x328c304808d00ce 0x49443d81330c2a) (w 0x5e40a241858112 0x17245a7839d089e 0x61431c808f0c96 0x182430f86151946)) (q (w 0x49443d81190266 0x258c046808900be 0x250a047c0671282 0x333208cc941038a) (w 0x4646c38c111a92 0x17c047876519d6 0x258c068808900ce 0x13f2047c08900be))) (q (q (w 0x187c34889f30df6 0x146c5c08a45084a 0x318444888811096 0x175c108808f011a) (w 0x17c033820d1976 0x79c3ee40d18112 0x5f463881410a3e 0x6ac52281a9164a)) (q (w 0x32ec2eb808f011a 0x22402f8067041a 0x25341ef8c6e824b 0x108c212851b126a) (w 0x49434886fb1a5e 0x1634047808d074e 0x32e2092c08900be 0x146c28f861f088e)))) (q (q (q (w 0x19c43d805b1702 0x22402f858d0422 0x2a7c5cf852e8267 0x3420a2c58d130e) (w 0x2240a28133024a 0x262421140d180be 0x31bc07083df0356 0x250c1cf894d18e2)) (q (w 0x187c1988b291702 0x3445cf8a430c82 0x175c108808f011a 0x261c033820d1976) (w 0x346044805f0b1a 0x19c02f8d870231 0x6ec28f80d10112 0x33ac60840d181a2))) (q (q (w 0x33ac4418c10824b 0x17c6b987650232 0x466068808900ce 0x16cc346852915c5) (w 0x19341ef891d1946 0xda4637894b1b22 0x30446a48b111782 0x17c2bf8ceb18c2)) (q (w 0x464068808d0112 0x23c4a680671282 0x4cc06e81248267 0x376068808900be) (w 0x168c5b288d904b5 0x1dfc1d582b50b3a 0x173456685290e92 0x328c346868f199e))))) (q (q (q (q (w 0xf7c0628a4702a2 0x2f0463785331296 0x174c1098d491622 0x19c4a08119011a) (w 0x15a406e808f129a 0x22402f857f18c2 0x21ec0f18a80818b 0x31bc1ef85290e72)) (q (w 0x2aa46518535064e 0x31840628c110b96 0x17c2b4858b0afe 0x2534068808d0112) (w 0x19744cf40c5811e 0x115c594887a824b 0x2534566839f09b6 0x22406289871946))) (q (q (w 0x4940d4868d12fe 0x464046808f01ba 0x31ba06ec0671282 0x3741ec83df136a) (w 0x2534044863b0c3e 0x2a0a06ec0c5011e 0x31c44a5830d0562 0x2eec5e086431286)) (q (w 0x3746088d49193a 0x22406289871946 0x250408c80d1011a 0x172c20640c580ce) (w 0x224062821501bb 0x320c687412580be 0x1032099c5bd0bbe 0x4ce28d813312c6)))) (q (q (q (w 0x224062861f1535 0x17c062811300be 0x1bdc4ea8afa8227 0xe9c39c84230ad2) (w 0x5e622b83df0a52 0x6160a887131239 0x6f6691872510c1 0x4ae5538b6d0255)) (q (w 0x113c22b80e70d79 0x348c0de8621030a 0x29ec09983df0256 0x46409280671976) (w 0x314089808d01a2 0x2b32073c05f0112 0x5440c2805b162e 0x39c0bc83df066e))) (q (q (w 0x4940338cbb0266 0x31453d80d10232 0x616044808d00be 0x146c0dec425083d) (w 0x6a434886fb03c7 0x1104540425b87be 0x5e4095851b0d7a 0x494099811301ce)) (q (w 0x17c0628a7b01a2 0x1f7a073c089011a 0x6ba0bcc7e90e4a 0x146c073864d0882) (w 0x96c0a081791a5a 0x4cc089812b030a 0x23403381251976 0x17ac08c80d1011e))))))) (q (q (q (q (q (q (w 0x17c04480c514f6 0x1924173898280cf 0x17c06280890c42 0x23406e8da8811b) (w 0x3440628067111e 0x17e02f8089011e 0xe72033c457093d 0x744550408988d2)) (q (w 0x169c2018ab8811b 0x3160e28588811f 0x126a068c9b10f1d 0x18ba06ec4bd01c6) (w 0x39e3c78aa11362 0x108a089c70d093d 0x46637e81ad092e 0x127a092cc730f15))) (q (q (w 0x4ae26d81ad082e 0x1ffa099c1411469 0x5e66bc805b06e2 0x24520c2ca310f1d) (w 0xa8e33a81af80be 0x160c2f342b5834e 0x1ac21f80a285bf 0xc9e064818e85df)) (q (w 0x152a195c3550321 0x156c31d433380be 0x83c109829e8687 0xe4604181a886ff) (w 0xe6e31d84c50c81 0x1942206c74d0f1d 0x206c43e841796be 0x1b43ff817910d6)))) (q (q (q (w 0x1b43ff808300be 0x10f632d8aa080db 0x1922220c2d50cd1 0x16cc63d44438c42) (w 0xf0617a83c0888b 0x14ba234c6fd1229 0xf7c0c244739342 0x124e1b28cb4830b)) (q (w 0x20ba258c3d9083d 0x12cc37944bb88ae 0x11a43ed44c5895a 0x14de36f8a6089fb) (w 0x151e21684290de5 0xd6c2b1c05f0f0d 0x24522c4c1cd0af3 0x17361d3859395ae))) (q (q (w 0x175e29682270ab1 0x168a2efc05f0f15 0xc54434440d881a 0x17e602f8aa08bd3) (w 0x184e1048207053d 0x2192314c1bf0fe5 0x26a2316c89502a2 0x2782317c20d0b96)) (q (w 0x1c844a946398562 0x1fc2321c37310a2 0x147c3d881dd0b12 0x19a61b888671a8a) (w 0x219c463825f14b5 0x23042b882250ce7 0xdcc42883710a6a 0x25f41e1467f80be))))) (q (q (q (q (w 0x1ec44b586df07b2 0x2abc20d83870b5a 0x178418682eb0a5e 0x2ee455382630bc6) (w 0x19fc5b6857f15aa 0x1c8445b8669114a 0x98e32188cf00be 0x9544be84b10b59)) (q (w 0xd541c2896d0dbe 0x3442ed44b18c96 0x25ac25886698b66 0x98c465805f0f62) (w 0x17c33444b18e42 0x15ea334c2631196 0x1bbc2dc87430402 0x29ac20083c70906))) (q (q (w 0x1c9c2ed85dd0a32 0xe1437186e51362 0x2294334864b06aa 0x21d45e284b11aea) (w 0x232c321805f116a 0x15242cc872104c6 0x192c13e85a88403 0x25a4146864a8963)) (q (w 0x7642c381390326 0x110c3e98561068a 0x19dc189821b05ea 0x2a8452d87f106aa) (w 0x97c5168a850ca2 0x2144100852f118e 0x190c467805f06e6 0x219c39082631196)))) (q (q (q (w 0x16444b4420186e2 0x28645e48621073a 0x2654186864917f2 0x22dc5428aa106aa) (w 0x19cc3908643119e 0x214410088c1044a 0x17c13188cb06e6 0x1aec48f420186e2)) (q (w 0x6a2131c05f0ca2 0xc3c18883591b32 0x2a843c3890d01e2 0xa3602f8651135a) (w 0x35f41a083570ccd 0x35ac36943458342 0xa9c1a289e713ae 0xd1602f86510cee))) (q (q (w 0x22d443a8083082d 0x8044078721106a 0x1fc1a2420180be 0xa341ac831100f2) (w 0x19e436f8385070e 0x100c5ae428d80be 0x164659384a8882f 0x1122321c1e51935)) (q (w 0x92c49a466994b2 0x71454146739b6e 0x5840c6467f8626 0x1a4604184228d1f) (w 0x1e6235ec3d91609 0x200a362c80d1726 0x1b266d287c7038a 0x126a369c99d113d)))))) (q (q (q (q (q (w 0x1b863c6870915ca 0x11e2033c3a700cd 0x1be631f86f18912 0x1a4237fc3eb0b59) (w 0x228a383ca991312 0x248a381c70318ce 0xea385c1bb0132 0x247201dc00300ca)) (q (w 0x10d42104065971a 0xf161e28a728e27 0x127238ac0730f39 0x1c243c6471f81d2) (w 0x1c9622784988e43 0x137a28ac4b50a29 0xe9c392473788c2 0xa062a282808e4b))) (q (q (w 0x180a2a2c0730f65 0x17fa39cc61b08ce 0x196c1c2473f8c2a 0x8b614d822c8cb7) (w 0x2d423a3c1db1759 0x195404e474b8cb2 0x10de32c8436813b 0xea2b6c6570ad9)) (q (w 0x150c2ca403b841a 0x846108858e8a87 0x1d7a1ccc3990a01 0x172432545018ca6) (w 0x16560ed851e8b1f 0x19a2060c38d0181 0x9dc5b94657872a 0xe1602f83848cd3)))) (q (q (q (w 0x2a5204ec6270139 0x196455646538ca6 0x195e1cb86568cb3 0x1d2a059c0b3023d) (w 0x47e69b86e50e4e 0x1b961b283610a81 0x107a3a7c3150ff1 0xd2c26f475f9716)) (q (w 0x1da62308b808697 0x1f923b5c3d90d29 0x13b4377476d828e 0x4e40c944ed89de) (w 0x1d43d7476f89b6 0x1e2e1ef88588ee3 0x216a3cdc40307dd 0x2aac2f047a99bb6))) (q (q (w 0x10142df808f0bca 0x5ec02581968b7f 0xc8c434417b8302 0xc6447d45e18f7e) (w 0x1f4e0a8882e8f63 0x1f6e5238dc10351 0xb1623782c50c0d 0xaea028c0510301)) (q (w 0xa2c415418185a6 0x1fa64bc8d911552 0x1fc60dd81930ec9 0x20f23fbc74f1021) (w 0xc5446645e98bd2 0x16fc2814807909e 0x106c1e5844a8b7f 0x112e2f185e70b92))))) (q (q (q (q (w 0xe42407c6591199 0x2aa21c8c9150cea 0x107a145cd910516 0x203240dc59d1826) (w 0x40c063482b8106 0x5ee0bd8190818f 0x1922417c3a70931 0xf2c1ce861b068e)) (q (w 0x16c241ac51b0946 0x2022140c5a70502 0x16b241dc84b01ea 0x7343d3485196d6) (w 0x21923d3cce70fca 0x18641d948678862 0x2ec0ff86068767 0xfb425384df189a))) (q (q (w 0x18664a8846b150e 0x77e01881df025d 0x20421d9c3b30501 0xe72435c7b70646) (w 0x33ec02d48758b1e 0x12f42e6487b896a 0x1a3a440c7ff02fa 0x22043db468f8192)) (q (w 0x129c2ae85fa9103 0x1576087832d0952 0x15ac69786f50bb9 0xe9c07a8a268bf7) (w 0x225e03a8a56911f 0x229642689eb1191 0x4ba459c3df083d 0x1f7a174c13505d2)))) (q (q (q (w 0x344c42c81411a4e 0x46633a8118916f 0x842460c25f14c9 0x1e72108c5bd11ba) (w 0x71c3d248c7838e 0x233e5f188429197 0x2d7a46bcd85134d 0x21cc02f87af038e)) (q (w 0x1f12496c8311162 0x17c43c8899056e 0x20340df87ee856f 0x6bc08c8bd890f3) (w 0x46604183df0bbe 0xa86142809b0541 0x24be40884bd0f6d 0x229a407c80f114d))) (q (q (w 0x73c3ea87b307f6 0x1eca49ec1cb039a 0x199a4a0c8a703aa 0x250e18783111b46) (w 0x252e12e807b0ba1 0x15524a6c0ef1a85 0x12c24b2c23d0472 0xb9c4d344b18b8a)) (q (w 0x36444b98d851a96 0xe9629883a485cf 0x1f1a4b4c463094d 0x1f924b5c7b5039e) (w 0x25b64b581d30396 0x25f6431852910c1 0x23fa4c0cca91099 0x97c4874983896a)))))))) (q (q (q (q (q (q (w 0x262637e8422930b 0xbf24c5c05f08d1 0x17c390498d8ea2 0xb9e14582e68e43) (w 0x264e3948b6714c9 0x26563d781c71019 0x1e52463c8c70ff1 0x26760e281c71ade)) (q (w 0x34cc2358c4909b9 0x21c08281b8933f 0x34c17681929367 0x1772069c00900c6) (w 0x1c45af40d181a2 0x22d467a887c85db 0x21f629f8539111a 0x204245ac8cb1001))) (q (q (w 0x228a465c7d5038a 0x19424dbc80d0392 0x1c3424d49cf85da 0x27ae1928c3093c7) (w 0x13fa4f7cd730ec9 0x29224fcc02707f6 0x93c67640e781ce 0x9442cb49fd8ac2)) (q (w 0x2140dc43d587aa 0x12846284a0382ba 0x15044ef4a0598ba 0x35a42b049df99ee) (w 0x16345ff86409413 0x5be0b78a808b1b 0x128a501c1db1405 0x1bd45c943438686)))) (q (q (q (w 0x7dc61a882c8deb 0x23e44534a0f83e6 0x1bca47cc8450f8e 0x152c47f84e70856) (w 0x245439385170982 0xc7e18f8aa08983 0x74c19184c7127d 0x279c05584da898f)) (q (w 0x152e48a87190296 0xbea49fc3ff1221 0x1b3407089e70676 0xc6417e4a218ca2) (w 0x12f625e871e9453 0x4aa38fc4cb0839 0x3572095c45901da 0x1592516cb6f0afe))) (q (q (w 0x275a518c24b047e 0x17c4f389050676 0x70e0e18aec93cf 0x6b237ac6f50e25) (w 0x11542fa4a3582a2 0x1d5432f86ad055a 0xab62dd86ab0ea6 0x28ca22ac7511209)) (q (w 0x273c3db45bb8c12 0x1f043dc81bb03ba 0x118c0b741dd8f92 0x3282356c51b1702) (w 0xc1c163446988d2 0x363c2538835017a 0x2e0421d871108c6 0x1c463e583078a36))))) (q (q (q (q (w 0x192a41ac7cb1701 0x16cc3da87bf06ce 0x96c40d814102a2 0x140c3e7852907be) (w 0x80428f81bb0f8a 0x10941cb87110a6a 0x1e543db80730f9a 0x96e41a851b088e)) (q (w 0x96c40dc461016d 0x147c0dd87b700e6 0x146c2238795084a 0xe543ab425b906a) (w 0xae441a4757906a 0x167413b82ac8573 0xeac27780410ada 0x1b9c4de874d0746))) (q (q (w 0x1e3c234883716d2 0x14a420686510f1a 0x1dd45f742ad87be 0xab44de83a309da) (w 0x113c3c68469106e 0x140c3e785290572 0x1ed402f87570f8a 0x146c212825b0d0e)) (q (w 0x14d441a839708f6 0x1f243e087b90f9a 0x80428f81bb0ba6 0x26343de425b8e22) (w 0x159c06b81170436 0x19441cf86cd0952 0x17c2cc84690a5e 0x27cc0d98bb6822f)))) (q (q (q (w 0x45e08b87cf1622 0x2db408b81dd03d9 0x1c443e5851f1702 0x22e045805f04b6) (w 0x129c54380bb0f75 0x10ec23087370e02 0x45e3e5851b1702 0x1e54212808b0f89)) (q (w 0x22e08b851b088e 0x35d43da85890f29 0x45e1b887bf0d0e 0x6ce0458a850fa1) (w 0x1ed436382ed0f29 0x1f043dc81b306b6 0x194408b87b70f92 0x6ce3df8d7300be))) (q (q (w 0x19e20eec05f08a9 0x206c3e2425b80be 0x32bc3da80830382 0x1edc02f87cb0d8e) (w 0x45c28d84251ae6 0x176c17687628383 0xab41b38a0a855b 0x147c3ca81ed084a)) (q (w 0x1ee40e08d730a36 0x1edc02f87c90f82 0x22c3e881b3022e 0x1cc57a8aec8117) (w 0x6ce2d98d96822f 0x10720e0cc930401 0xab625985111956 0x1bf41d385cd093e)))))) (q (q (q (q (q (w 0x1f4215cc9150e1a 0x18dc3ea857f1832 0x1f34176c5650ad2 0x19e415c875d0ef6) (w 0xbb632e82ec8877 0x111e286849509ad 0x293404083a90841 0x1444256850d09aa)) (q (w 0x13a440e44558966 0x29c223447b89ce 0xe9c4178455093e 0x34bc04082b8888f) (w 0x1c642238511092a 0xae648a86fd0e1a 0x32aa223c71f0a25 0x289421183df0bae))) (q (q (w 0x109c287881d0d42 0x1c9c48184470856 0x115c0d7878f0e32 0x6bc37e83a708a2) (w 0x19743e487c10f72 0x2c432f44ad8f8e 0x252c17e82ff1286 0x1ea43de80d7044a)) (q (w 0x1ee41b88373094e 0x1aec22787c90f82 0x19746d286510d9a 0x2c625687c30f8e) (w 0x2c404082270529 0x1f1c32e86510d76 0x34240db88d08163 0x1f0c25384a302de)))) (q (q (q (w 0x1ee42a480b10572 0x36944b5865d0f92 0x113c0dd819d0f8e 0x8741ac82a68163) (w 0x95452d8a6513c2 0xf64269808100ba 0x6bc37e841d0842 0x34c3a341b7807a)) (q (w 0x297421281b681a7 0x19743e487c1073e 0xdcc3de83710f52 0x3694042815d0376) (w 0x25ac0ce80630f8e 0x28ea0dbc44f0946 0xf641ef87cf0a62 0x89e0d786fd0846))) (q (q (w 0x12ac1da8b870f75 0x1ea43de81b71a12 0x1f043dc837106e6 0x36944b5865d0f92) (w 0x1f3422781bb0f8e 0x47450141b78162 0xab46bf8446823b 0x1ee4113808100f6)) (q (w 0x1c8c22b82010f92 0x197448a86fd0cf2 0x250c6ca8a5a844f 0x125c176821b05fa) (w 0x1ea4113839f0752 0x1f243e087b906e2 0x1aec05887cd08b2 0x1dec3ae86510d9a))))) (q (q (q (w 0x19743e187bd0cf2 0x36944b581b7023a 0x2dda058c19d0f8e 0x104428941b780f6) (w 0xe8432f847b09aa 0x115424d8499003a 0x1c8c37e870d0e32 0x194433c8915036e)) (q (w 0x1ee45c2401d8cba 0x6de32e87c90f82 0x6da113cd910401 0x745f581b900de) (w 0x1f043dc87bb014a 0x6de6d281bb0f92 0xac014843b0f85 0x21c0dc80d71a12))) (q (q (w 0x1f243dc81b70022 0x6ec1b987bd0cba 0x18c0c941b79b4a 0x6de0dd81b7055b) (w 0x16cc2de8a690fa1 0x136c1ef87cf0c96 0x19e448a875d0e32 0x6de0db81390cba)) (q (w 0x80430482b10249 0x16cc3a88aa90c8a 0x19443738a690702 0xae632e86790eba) (w 0xe742c1848902dd 0x2cfc2f286450bc6 0x743 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,3033037474736217297268485768767508926985019406),(14,136129065503738977774861004440590107287570),(15,15436406921),(17,14429577351),(18,1040455773099180175),(19,86871888756769),(23,134156257697949),(25,9150620989088540393569),(29,53199119357152700186869899),(33,74962256289190918019350625),(38,1040418382992457758),(40,8043618172539877081231),(45,14362820694),(47,129),(48,48362899542837422277607558),(50,4722776342873476685838),(51,12618090917005437362198),(54,14362787926),(68,8412701698093558784147),(69,123709487775768),(70,70372502478865),(71,1062978719844090065),(78,1035928528602734689),(88,67706561197859240770019352),(89,7896026205551422775430),(90,5756041752418271895585),(91,8080619704189144260622),(95,116009685147786),(96,2332724718724998253256490438705158),(98,4722636729085937795097),(99,64987511238522682488291475),(101,64383048328715367900954771),(104,70376328331344),(105,524934939556557586977948573835),(106,64078972100324597892792456),(109,85772108693537),(110,12618117929806504124441),(111,1012654900665982928595003260938),(114,837755302798901281),(115,4722911480553474228256),(131,716156463526002742),(137,1932092074401251350),(139,100955858443749600448995345),(140,481935193746432026),(142,64684246680384153739993227),(143,508960090112852000),(145,101711335620639),(146,576524531696025650),(149,856757880895007686583421976595),(153,10551947467966604615705),(161,74960116142588953004081182),(162,136905372786857),(170,122407096840672632358789126),(172,1825580289944514897476308764278790),(181,8855279415932480438384),(183,126458267320529),(185,1053965468711075873),(188,14362001441),(189,539798683504857145659517730962),(190,963870386419859479),(192,282270278373169389826809610246),(194,576520133112717354),(202,8929260079450714431688),(206,123155504037921),(209,20267221009),(210,15100797081),(211,1288047087694594070),(212,1288047087694594062),(213,1288047087694561294),(214,1288046537603203086),(215,428),(217,1630433372470599739),(219,31240042615630895408290882461637025816),(222,183632468197390),(224,1058472919313989746),(225,1288046537536094225),(238,1116992773347049504),(239,5866753748655930482823),(241,183633541939214),(247,80273610948643),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(256,1982578),(257,21269960392203468707601260970154311714),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(264,8966203116540755804329),(268,194621209362531),(271,1121523314298642585),(272,13208413748962376736809),(275,16711647346),(277,10847144912192706764806),(278,8892371075658583056529),(281,100066833784966),(282,1932100870829850655),(292,72543223797119520225738892),(297,4722884455657577725994),(301,413),(305,7181131790),(306,10994736881380184383498),(308,118210789040295),(309,1044936279223894046),(310,102266125508746),(311,128655344107691),(314,8080619698691586121742),(319,6510010393),(320,1058470170803470504),(325,16712097965),(326,30225580726326075895054367),(336,72543223819644666194804872),(337,287),(339,2028404386284037923462673126735878),(341,1053965467771551777),(342,6936696433977169420427),(346,17594266632214),(347,113648177610738079072419930),(348,450656117650424830878137409591),(349,282270278373146871828672757766),(350,1008926173902356513),(352,4722884455657577693222),(354,1094498968694907027),(355,837769598330101906),(356,1666466566462398514),(357,1089971177462849682),(358,1089973376486105234),(359,16175161461),(365,931043344366741608341088960596),(367,1085494517749383337),(371,2040051),(372,815239503753166984),(374,62481180300613335944115188516277116952),(375,72845344589573134576918664),(376,134152902312092),(384,102266997989522),(385,8966176092743229816966),(387,1094507215904841943),(395,1396182408629731369),(397,11806492700365566509081),(399,70371495903257),(403,5903665253401217884300),(405,720662262378037309),(409,53332488683552),(417,9187577554025263587538),(418,1115127104275570395223909618900013957127421958),(421,120410617651387),(422,1094498968963555515),(430,247606446115881701997610811420),(444,1630362445917413435),(445,129206173704365),(446,1121528812594897041),(447,16107610289),(450,21475328032),(456,70370891915290),(460,9150670557277851328681),(461,1121523862779265176),(464,72846488521923124916519081),(466,1094503917570711699),(473,9187573052624592257192),(480,59822521210098784730594229708680224808),(481,1504255606821888014),(482,297137347494756763937762803746),(484,1085494518957547689),(486,128108541304966),(490,136355549880457),(491,7674750867052342616200),(498,12765628834200420605963),(507,3948040130967558660110),(509,15100747921),(514,129207784546474),(515,111611974123661),(518,576519582752784426),(523,7564079388915934544008),(524,127558852329543),(525,1085492868750647441),(526,183623811153990),(527,183623811153934),(528,183623811121166),(529,183623408467982),(539,1855545175393804320),(540,203417369329699),(542,7583760416),(544,2312442301262406305528384630046738),(545,16711647413),(546,1657454963121332327),(547,7140235163120835929147448484298822),(549,72846340947975483579490480),(559,1414189110893436978),(564,576519582283071558),(569,133057082056892),(573,117269494288334069109948482),(574,1117023007769755754),(575,1639371844329496620),(576,112443752355270242096021554),(585,16174768301),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(600,15772434605),(603,1117015867252736089),(605,12765664871794137030682),(606,12618117929805699014681),(608,1010197761372883686389249736729),(610,123314123386405015691821122),(611,576527279267119129),(616,981871590655082529),(618,1558296054712647754),(620,1558296054712582170),(621,1558295504352788506),(625,120410080493651),(629,132506923581613),(633,247616118703174372530829410332),(635,1585333595798052896),(636,1558304301117038618),(637,73148498570861897797746822),(638,4722848424660730306640),(639,86871888822305),(640,66528037625936),(641,1085496717980942540),(642,4665484102188652763256395961466894),(643,1053965468308422689),(650,106390195037559124419862560),(651,12987084341976249245728),(652,12987084341976047943712),(656,123709018071185),(661,194620672491619),(662,194621209395299),(663,16242262243),(665,15705358563),(666,16242229475),(667,226507515756569),(672,124806650757288),(673,9150670557827942711496),(674,1116971880478400527),(675,15053052125886106181698),(677,4722776351119813894163),(678,66526359519264),(680,111829881547431942942285874),(686,9187528014428556943513),(689,491552),(694,175929980952608),(696,132506923581626),(700,3959685149),(701,13282196222757367775272),(702,13355951674954057474093),(710,136905372598441),(711,16174915772),(712,1504320483108716558),(713,576509136654090262),(714,123705729720465),(715,1117024664621220008),(722,9150548933144977547322),(727,1062978719843696715),(732,32947139713123221101887532),(733,1103448436743397464),(735,8892389114799929901236),(736,1085482420772519966),(739,1121529914053157045),(742,576517383058546710),(743,133606368043221),(744,576517380843585550),(751,416),(752,1116994972370288697),(756,1116994974383554617),(764,458784),(765,38690090848697359882911758),(766,9187573052623585460403),(770,1666430276136091730),(775,7416419864085382987921),(776,1675403390463148084),(777,1080961227147001990),(780,133606435152087),(785,1103507266723184821),(786,1117027414004367540),(788,1116978477548183583),(790,8855419042361449373723),(791,1117025214175510701),(792,1085496717980704954),(795,13872496536165609562167),(796,4722884429266077171738),(798,1121530463137374361),(801,7416298266895443984529),(807,1121530463741853896),(808,3539072),(809,544997684231733304),(811,131955691233437),(812,62128917250080),(813,175929444237344),(815,14351864145614343323654),(816,8265127720761850642528),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,1639370192847331371),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,132506923434153),(826,3514655),(827,3547451),(828,3383424),(829,8892141388778314014750),(831,247725469376651278),(832,3186967),(835,15100797085),(837,3383583),(839,56826413324833400894414988),(840,183623408467999),(841,64987437370481044064665735),(842,183632468197446),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,3187043),(849,1085494517279621265),(850,120406859243667),(851,11031603344631304355874),(853,33853944681719847509622818),(854,8966203113792178233559),(856,123155973406774),(857,1080983763846643793),(858,1612345298024849463),(859,86446461225662594498912288),(860,128108541436114),(861,3547439),(862,14697455643),(863,74962256293718157952106630),(864,1288079525166710815),(865,3383607),(866,111230030553349179210268702),(867,15100780689),(868,123155906756641),(870,3547447),(871,16712007737),(872,3416379),(873,8634112177563386011744),(874,11142662183469264855054),(875,75264487744119319022731433),(876,1612345298024710199),(877,1121528813870096557),(878,80273610948709),(880,8080367529002049134614),(882,124807254859944),(883,3547457),(884,3285347),(885,2028448957264014187361744988487686),(886,1094503917570941109),(887,14942313105852063088706),(888,1103514964244193426),(889,15052993570294320398402),(890,4722875446806840483854),(892,9187568539678109270162),(893,3481935),(894,3514703),(895,1062978718434410635),(897,131956428898385),(898,1612345848116207671),(899,333304857480126486),(900,3449175),(901,67706339863979995392180257),(902,3514711),(905,1504264402646474766),(906,819734300642762767),(907,7932775542222855159822),(908,3514715),(909,129207314407563),(912,343),(914,1540347077950373975),(915,3514721),(916,576493741612089370),(918,1080944184179867760),(919,118210990121095),(922,9039999101135031689382),(923,120410953392282),(924,133605361361074),(925,100066161770511),(926,13245338767805148405830),(927,136905506963666),(931,716158662347989131),(932,3416427),(933,1585329197751664672),(934,3481963),(935,819742001720664094),(936,136351656902713),(941,1116972981198831736),(943,1504322682400407566),(944,7859263322892843270280),(946,123155906789409),(947,1117021357562339383),(948,8892357587952801079507),(949,183632469254214),(950,8264843959346414444571),(951,856711332602670283501880361034),(952,131951059927055),(956,1053922586415644778),(958,13872496542763753201752),(959,3449191),(960,10551929453568162258970),(961,1090000867430719627),(962,2028466291749516060052333485178886),(963,8590426144),(964,136351858475181),(965,981886980529414202),(966,3440768),(967,3473536),(968,4722884453457749278807),(969,122408203798455938494070850),(973,128657491894475),(977,12323785255884297994254),(979,123155772473377),(980,1008908581313396769),(984,4722911482202137485337),(989,684627416971264024),(1001,12765628834200420835359),(1005,86446239720617418101612558),(1008,73450766964291902170104012),(1009,981870487184031777),(1012,9187573048776301379752),(1016,8264988108623579283489),(1019,1116992773749678110),(1027,1117024661197946937),(1031,9150666047623862616096),(1034,819735405792378934),(1036,837749804301860922),(1038,14315123807345938333762),(1040,981864992377716826),(1042,1008886590141939808),(1043,13577884602226021564470),(1045,131951999451151),(1047,1540287703315832914),(1049,11806492700365767835677),(1053,8486322015906839584791),(1056,157236001497113),(1064,8707921659766699933834),(1067,8265105217604838694970),(1071,837768498281513018),(1075,1080966171660525626),(1077,1116979579207491614),(1082,1085492868750573756),(1084,1080950782457413665),(1085,73450324053236762993762393),(1086,1666464917665529957),(1087,851282596570955932),(1088,529893348768790968096718118942),(1089,16711590041),(1091,7932820613957418115208),(1092,12765664862997775466522),(1095,3837386685925720252447),(1099,463918595744129041),(1102,1008905284121591904),(1106,96723216208173270867722272),(1109,508937546768842766),(1111,60755311652693745165607057),(1113,1504261105521393678),(1114,981871589849776161),(1115,8043618172539943247899),(1117,1116991675178483832),(1120,576519580202524698),(1123,819742003264143393),(1125,1116979579208007713),(1127,8043618185727237677083),(1129,1639370194860736556),(1130,1504264404458881094),(1131,1121529913180324012),(1132,196819561537571),(1133,11807033199947460640800),(1134,16309387477),(1135,468430990793293838),(1136,9150621011627119288416),(1137,1035930179346415677),(1138,10551947470165694996502),(1139,708176663915671796788658708502),(1140,1085497268072161446),(1141,4722618702043044560910),(1142,9187559539075186098344),(1143,132506251927697),(1144,8264979067335235330075),(1145,1094503917638443206),(1146,3383599),(1147,70370891915286),(1148,5030592233854947294684041630638118),(1149,576527280542253112),(1150,576514084792041504),(1151,576514084523606048),(1152,316949223900487379383126261798),(1153,3481959),(1154,70372771168288),(1155,576527279736946744),(1156,614091710584585833374241325254),(1157,981868287690743863),(1158,3547423),(1159,166033168457770),(1160,269902968788123804504984715298),(1161,8855419025868775497821),(1162,3506304),(1163,70375656841230),(1164,1080949679992578107),(1165,8892168412026620747834),(1166,10551947470165694996494),(1167,166033436925966),(1168,11142671176919859576846),(1169,123155906691105),(1170,15200662114420499546144),(1171,1094477525801844870),(1172,1396182408629731366),(1173,118211527385238),(1174,15975961310915394265102),(1175,9150296712869919252510),(1176,100954161428872561898864654),(1177,86447051359343370377756704),(1178,132506923630800),(1179,8486213926214093299735),(1180,136905506832562),(1181,132506923581642),(1182,136347495178269),(1183,269902968788146322503121567778),(1184,1117015862554853409),(1185,960732748074450556284108587042),(1186,43985431511054),(1187,1080990366620844071),(1188,1008910230916694074),(1189,576517381112127499),(1190,11437373171306787553299),(1191,6862904954082770862138),(1192,133605361377482),(1193,8120623136),(1194,3481903),(1195,1085491215858892833),(1196,1035951071812124711),(1197,4464634531777025081376),(1198,4722884455657577832503),(1199,1117015863494377505),(1200,1292563332980850710),(1201,229),(1202,1612345298024603689),(1203,1094498968695120058),(1204,133605092925590),(1205,1008892088638775320),(1206,123155772538913),(1207,9150593984536427307062),(1208,1117015865104793657),(1209,16712097976),(1210,120410952876179),(1211,1116992772810154000),(1212,136905506963634),(1213,1094504467595583658),(1214,8634112156672665083962),(1215,3416411),(1216,8634112154473641828406),(1217,4722911471756710117408),(1218,1360145918250672183),(1219,16712098024),(1220,235850210787342),(1221,335),(1223,136355549806721),(1224,132504909906065),(1225,316942875637788182250130825242),(1226,1080950781652107297),(1227,1008906382692761633),(1228,8633787858466026315806),(1229,576511335945879578),(1230,1013396237485088799),(1231,8966126546550326435984),(1232,16175161532),(1233,20892868665366),(1234,118211795402899),(1235,9187573048773214306472),(1236,9150670557827942449320),(1237,8486340030308973068315),(1238,576478346570022926),(1239,16711983288),(1240,3481969),(1241,5903674260600472608903),(1242,15772237997),(1243,1080987066475348001),(1244,16926990841650492131688462),(1245,120410080534685),(1246,3449203),(1247,10551803340134145040406),(1248,544988887400505424),(1249,101716705247376),(1250,616564261504849560192244039702),(1251,2029367051181713702926),(1252,1085492869623087313),(1253,157232243359766),(1254,264949393987766173110248816646),(1255,38689315873739144752783377),(1256,113643749955256794804297784),(1257,120410818969754),(1258,3416435),(1259,576491542320398358),(1260,4722911466257004249113),(1261,136349642858551),(1262,1012735900393173226457181380626),(1263,75264524642111064458494120),(1265,1932092624492707862),(1266,129207784136843),(1267,2176968032515577339926),(1268,129207784038539),(1269,55315034689386229911437448),(1270,132506923581610),(1271,10604478497),(1272,958525),(1273,16376537323),(1274,13651108582383788974135),(1275,1121528814205796553),(1276,123705662603297),(1277,1540213),(1278,9150666051479267647654),(1279,1116971876116332560),(1280,1933493),(1281,716158662482206859),(1282,4929197530297747504654025319661702),(1283,1121529913650462902),(1284,1044962122311057585),(1285,1540205),(1286,892989),(1287,199027308847139),(1288,576519580202524722),(1289,7626800101776549144912080545464376),(1290,10604380175),(1291,183624683593798),(1292,16711852220),(1293,549957784193497929607120731413282958934050),(1294,576510785049116686),(1295,123709018071197),(1296,316931088352774505984667410457),(1297,576524531696156754),(1299,3837386676579871416342),(1300,11437526291493953937430),(1301,16710967353),(1302,9187564043226314358957),(1303,1058466323049431179),(1304,127006882013353),(1306,10551947470165627813902),(1307,100953939833753197487767566),(1308,1933373),(1309,1058470170803519626),(1310,133605361377430),(1311,129207314784410),(1312,133605361361050),(1313,16712106153),(1314,10551929453568162258958),(1316,544988887132012576),(1317,316941969902793790093026131999),(1318,247615514018863101733507317766),(1319,127007620407462),(1321,128657559011532),(1322,544988887400448032),(1323,463918595744129038),(1324,131956496572573),(1325,8590278694),(1326,62871485144761566481203340),(1327,1121528813870252208),(1329,1026919682966642856),(1330,576493741612023834),(1331,129207784661197),(1332,202317723697249),(1333,1585329197751697440),(1334,1693423836756484184),(1335,1657386792527921249),(1336,1085494518957400233),(1337,297137347494716231541116469282),(1338,126455716831366),(1339,4722776342873476685846),(1340,1058472916629209118),(1342,1612416766616289350),(1343,6510043165),(1344,126458267320520),(1346,7583793184),(1347,14430126215),(1348,15101198369),(1350,14430126151),(1352,4722884429816101527578),(1355,120410281820299),(1356,157232310509590),(1358,13208413754460270772294),(1359,136904701657257),(1361,62128917282904),(1362,1044962122311319752),(1363,136905574195431),(1364,16712098028),(1370,11437373169657520209951),(1371,1094492921246490777),(1372,1062978719844090060),(1373,1414162721943052317),(1374,12322934004627232448586),(1375,15101173963),(1377,1080992565912535083),(1378,1441214006856777753),(1379,118211795427475),(1381,133605831123122),(1383,134156526633164),(1384,2028456387322249135360833805762570),(1385,1121529914053001416),(1386,136905372786872),(1389,4464621029226359226400),(1391,12323785255326086463502),(1392,1657395039200706577),(1395,14697521179),(1396,72846451650959024357851345),(1399,500916914189722934589693033385873897750562),(1400,238046415151126),(1401,16376094877),(1403,2028466291749552949036331521163270),(1404,247615514129584100224161562642),(1406,1666466567536140370),(1410,14698496027),(1411,1121526064889823432),(1414,16711065657),(1415,5903665253400882323595),(1416,16175161525),(1417,136355684122836),(1418,64080005226082965445083276),(1421,901329760518984575619112189995),(1423,7627077366491404415415201427030088),(1425,118211594150041),(1427,183631797157902),(1428,1089990971021230278),(1429,1089998118048161993),(1430,1085494518957547718),(1431,1085494518957662409),(1432,481935193276899342),(1434,1121523315976626377),(1435,118210789040281),(1436,127008023060630),(1438,132506990485703),(1439,132506990485680),(1440,118210788843673),(1442,8855486620552029077654),(1443,1094504467595583690),(1444,133605831139541),(1445,1044962120432017577),(1446,133605830877365),(1449,6125540270296067348021251699720226),(1450,129207314366603),(1451,129207314391179),(1453,1085496717980950733),(1455,1072094763337013057207394361358),(1456,1657391190909968464),(1457,14429634631),(1460,576519582283071502),(1462,136905372786901),(1463,1121528813870252205),(1464,127008761258150),(1466,127008022642823),(1467,8782600301256811077245609877585934),(1468,1085496717242679497),(1469,133605830910133),(1470,1089991520709935306),(1471,1090000317138518221),(1472,132506453811412),(1473,1085492869623087264),(1476,1058466319626903691),(1477,14698102859),(1479,136355684163789),(1480,8929278094399113953484),(1482,576477796478664718),(1483,57491139286466450171145560656651173894),(1484,136904768422005),(1485,127008022716551),(1486,118210788843655),(1488,136904701452405),(1489,1044962122311057576),(1490,767614100285683726121861111835),(1491,136905574121529),(1492,1085496718383489169),(1493,12618090908207934595091),(1495,120410617405597),(1496,1504258906229653535),(1497,13651712138410866925650),(1498,120410617389203),(1500,136905372786914),(1501,136904768413877),(1502,15839223981),(1503,15772115117),(1505,576519580135342106),(1508,15772000413),(1510,779210707002671249),(1511,6752269527285920612497),(1512,9187239745015581425809),(1513,8892389116999087431892),(1514,1843281),(1515,10588822942266880737311),(1517,1999021),(1518,16376103021),(1519,16308936861),(1520,130306826453197),(1522,4722884447410435317786),(1524,1085462078800461854),(1526,255045873673483131460744527882),(1528,1121523866068074649),(1529,9150638968851158327395),(1530,7563885732483294199953),(1531,127006881923177),(1532,15772262588),(1534,133605092409491),(1537,1080963972637270070),(1538,133605360902291),(1540,136904701190297),(1541,12618090910408166268950),(1542,5903674262249538740366),(1543,12618090910408166268998),(1546,1950089428668301334),(1550,2150183023526277184971203076702218),(1551,57128644878783260614418486),(1552,1896078671618916402),(1553,6715331001493094449206),(1554,39216647955993635042601702099306913932),(1555,1094503917571096746),(1557,13208386729564038815799),(1558,7859033637662647066764),(1559,819754099772031030),(1560,55617266144289887205113992),(1561,14698496147),(1562,1630361895557619754),(1563,8670987648019666911370),(1564,29922832695026112912244742),(1565,815239504021635225),(1566,1450157),(1567,1085497266528559277),(1569,29922943411521552621125642),(1571,1117021362931564587),(1572,1008921229120831632),(1573,67707778714526292569571424),(1576,8966135548799832473746),(1577,1094498968963571890),(1578,73450582456316567458594962),(1581,8043748777478558138458),(1582,1040455772025569414),(1583,981868288160776225),(1585,1441222253462396945),(1586,6789122481387425939603),(1589,118207768813703),(1595,11437499272096421175334),(1597,1657391190910009447),(1598,8855274911783164182555),(1599,128107534688406),(1600,118477903405421912725274630),(1602,67707520536664406315245599),(1603,123705595469969),(1604,1121529913650028701),(1605,1026944424326987921),(1606,1035914781552861214),(1607,810742502202261534),(1608,1040455773099180166),(1610,1094503917638443174),(1611,127004733890631),(1612,8855274888140710928435),(1615,132506923630768),(1616,1504261105521393734),(1619,136905507045564),(1621,247615514129579596624601300998),(1623,1026944424327389329),(1625,132505111339181),(1626,16174776493),(1629,1121528809910419486),(1630,16711852201),(1632,134156593750204),(1633,2039989),(1634,16712040629),(1635,6789217058629136621718),(1636,120410617634973),(1638,16376045725),(1640,1630362445917470779),(1642,1062978719843827884),(1647,6369256037377223101650926905475099),(1649,1288047087694594065),(1650,13208386729564038815782),(1652,119860794843274),(1653,16174653597),(1654,9150666051479267508390),(1655,9150639029324163661929),(1657,1080950778497736734),(1659,1026919682631073959),(1660,102265185058831),(1661,133605361377415),(1662,11437499272096353927190),(1664,16711852216),(1665,136903225057464),(1666,11437499272096421175318),(1668,968361341193633816),(1669,136905506594969),(1670,810742502202212376),(1671,1053941280395296874),(1672,9150404814659709632569),(1675,9187564043226314096808),(1676,1008926170479853643),(1678,963853886832238615),(1679,1053944579600334891),(1685,8486186851288941322263),(1686,103915124400186),(1687,1504258906229702670),(1688,1117019163639873575),(1690,15101141191),(1691,175929444204576),(1692,11437373169657520111647),(1693,50180385245267462592221979176201240582),(1694,131952066560054),(1695,123155906297871),(1699,968367938397724810),(1702,111230326070596813047300186),(1703,131953811923116),(1705,1035914785915191329),(1706,7859141725703172726934),(1707,202317723664401),(1708,8744693534779314937998),(1709,11143175551487534530598),(1710,1044962122311319761),(1711,11143157534889733341224),(1712,1914089222441812010),(1714,1080962878159519856),(1715,6125540270295956658545212006924322),(1719,15100780697),(1720,111829881506892948957519927),(1721,1843233),(1722,15100797073),(1723,9187500967539676381337),(1726,117570471175457090184601610),(1730,16712097961),(1733,224307486441571),(1734,132506251952273),(1735,1482931),(1737,15237528551830545948698),(1741,1080947480969617441),(1742,12322934004626560786446),(1743,108211921663782136048042022),(1744,1855545176132223073),(1746,86871619936289),(1749,86871888371745),(1750,503637843795665278203456558679590902759458),(1751,4125801216374089959042716313193170709441216546),(1752,950361788171845811),(1753,1121529913650503862),(1754,16309199036),(1755,132506923434160),(1756,1035914782559707169),(1758,1085496717980680364),(1765,11142887365098558701582),(1766,9150593984536695742522),(1767,981871590654828571),(1770,109416051798313061766135850),(1774,131953677172766),(1775,5829828728713110102049),(1778,55616380669045303061651592),(1779,564549020739889268130908872841),(1783,12323388913819731968031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc2de83790f9d 0x1f4414d89910742 0x1d343de87cb0572 0x34341aa865d0f1e) (w 0x1ca215cc36b06d2 0x1f0c00e82af02a6 0x1f243e087b90572 0x36941b987bd0cba)) (q (w 0xdc43d481b706aa 0x36944b583730162 0x266a058c19d0f8e 0x6de32e801d02a6) (w 0x80215cc06b14b9 0xbb43e643a1940e 0x2fc24f839f074e 0x1c3426f80d7089e))) (q (q (w 0x19e448a875d0ef6 0xdcc3de815f0cba 0x301410040bf9b4a 0x1eec0528b7685db) (w 0x2fc0dc806f010e 0x1f243e087b90ca2 0xdcc3de815f0cba 0xdc43d481bb1b4a)) (q (w 0x1f0c08e80b10f8a 0x1f1c6d2896b06e6 0x21c3dd40bf833a 0x342425381b908da) (w 0x47439b80d2823b 0x2c43e2815f017e 0x6ec0ce8da512d6 0x314c10040bf8f8e)))) (q (q (q (w 0x18e45738124823b 0x2924401443b8562 0x15ac47c44559022 0x229c4ac889f1146) (w 0x3a442744ab931e 0x195428c44ad8fa2 0x135e070808a89a7 0x181c10044e982fa)) (q (w 0x13be22b84d489db 0x36b2287c9c90bc9 0x24e41004511937a 0x14660418a348a27) (w 0x34722c4c9af0dad 0x1cc6ce44d789ae 0x173602f85cc8baf 0x2262303c435112d))) (q (q (w 0x195602f88c916d2 0x1e1a32ecbfd0401 0x17c432891910f2 0x2dbc2e389de8daf) (w 0x165c12781368b8f 0x10b42ee424f87aa 0x1c061fd8026885b 0x19e43ae85750859)) (q (w 0x17c1c8442d80be 0x19e607480be8723 0xe02388c1c70f55 0x17c068438180be) (w 0xa141418b1481a3 0x1e640e28794850b 0x7440e387b68e3f 0x7c44e341d18e3e))))) (q (q (q (q (w 0x23120fac1f303ea 0xf8426d471f99de 0x52c0954757829e 0x1d8e57c841e8257) (w 0x8023c3c97b0401 0x17ac166446b88d6 0x187630e8200859b 0x802300c6010401)) (q (w 0x180c10045ff8bfe 0x14c629882008c07 0x802312c5eb0c49 0x17ac29747bb924e) (w 0x17de2fb82008a5f 0xb2a1c3c05f070d 0x17ac23c42cb8bd6 0x185630a820088f3))) (q (q (w 0x18d230dc61b0401 0x17c319463580be 0x118e23182008c67 0x11da233c4670401) (w 0x11c410044778bd6 0x11be237820088e3 0x17622edc05f0bb5 0x185c10045d980be)) (q (w 0xb0e16182008c2f 0x17721c1c05f0705 0x17c4d645dd80be 0x1f0e02f88ea8f83) (w 0x14d23c1c5eb0f05 0x17c4e845358bd6 0x1f2e52082008f8f 0x8023eac05f13ad)))) (q (q (q (w 0x17c4ec481b9552 0x20de46e8200906b 0x2ca244bc5eb1625 0x2d2410048d18bd6) (w 0x23ae479820091bb 0x2c7a479c05f11f5 0x2adc10048f980be 0x194602f865091f7)) (q (w 0x1e3a3c6c05f0f19 0x17c16d478f80be 0x2456565820085b7 0x2caa493cb470401) (w 0x17ac5c849398bd6 0x25ee2f58b7c92d7 0x1e424c6c5eb16fd 0x17ac5c7479180be))) (q (q (w 0x24264848200931f 0x80218dc05f0635 0x3154100434d869a 0x23fe02f88fe935b) (w 0x1cf24d7c05f18c5 0x17c160473d80be 0x271e02f8a228583 0x80a4bcc9790401)) (q (w 0x33ec100420380be 0x23f602f88fc93a3 0x8024ebcca70401 0x3144100496792ce) (w 0x1ca602f872893b3 0x8024f0ca3d0401 0x17c50e4a0796f6 0x284602f8a10943b)))))) (q (q (q (q (q (w 0x8024b9c9730401 0x2d3410046ed8dda 0x28966d982009447 0x94a519cc270401) (w 0x1cd4100425380be 0x28d602f8a5a8e6b 0x292a0a1c05f0285 0x17c5364a3d80be)) (q (w 0x245e02f89169483 0x299247bc05f11ed 0x17c4ae4a4780be 0x284e02f8a1292bb) (w 0x2a42480c05f1201 0x17c4834a4b80be 0x10e02f8042920f 0x13ea528c05f14ed))) (q (q (w 0x17c01944fb8bd6 0x31602f80c48067 0x236a2e8c05f0ba1 0x173c10048db80be) (w 0x25464a882008b9f 0x80252dcc890401 0x17c4cd47e18fc2 0x17f62fe82009337)) (q (w 0x2d7a28bc05f0a2d 0x17c5f24a6180be 0x29b602f8aee94cb 0x65253bc05f16ed) (w 0x1cfc10041958bd6 0x261e4c382008e7f 0x23253dcad30401 0x17c31c408d80be)))) (q (q (q (w 0x20ce02f88328c73 0x1032541cc950401 0x17c0c2440d80be 0x11ce2f58472830b) (w 0x145227ec05f09f9 0x17c370451580be 0x2a2e02f8b948dc3 0x1be22c9c05f0b25)) (q (w 0x17c36246f98bd6 0x49602f81248d8b 0x1bc239cc7390401 0xa2c10046f18bd6) (w 0x269e4d382008517 0x80246bc8d70401 0x84410046198c32 0x2a3e5ef82008423))) (q (q (w 0x24123f4c7e90401 0x17c440490580be 0x17ee02f85fa9103 0x2f0a548c05f15c1) (w 0x17c3d84a9380be 0x19602f80648f63 0x80254acd850401 0xb14100487b90f6)) (q (w 0x229602f88a4858b 0x252a1d9c3b30401 0x36d4100494b80be 0xc7e02f831e9537) (w 0x23024e7c05f139d 0x17c4c948c180be 0xe961d282009327 0x39a263c05f098d))))) (q (q (q (q (w 0x17ac43e40e780be 0x130602f84c08bd7 0x80243eca050401 0x25a410042e785ce) (w 0x267e4cf820092d3 0x152a502c05f1441 0x17c37a454b80be 0x260e02f89828deb)) (q (w 0x802181c3030401 0x17c23446ad8d5a 0xc1e183820088d3 0x10ea223c05f088d) (w 0x171c100405f80be 0x80668582008877 0x8142bd8277121d 0x10041e386ef0e86))) (q (q (w 0x26c44aa85db0bba 0x9de45c88771072 0x19022bdc91910c9 0x14a461a455d8aba) (w 0x1d0e18989048b8f 0x192c32485c90c45 0x14a46b04217842e 0x12d444c46238f1e)) (q (w 0xb0443048779116 0x2664668491990c6 0x1762510c8091016 0x20f21e2c5db078a) (w 0x2a8643188611856 0x1202554c1d30161 0xac43ea4aab8ee6 0x213c557c313155b)))) (q (q (q (w 0xac45494ab18fa2 0x180c30488f29567 0x2ade03f81ac8c07 0x1e720a3c14714c9) (w 0x1c846054ac187f6 0x2b2e0e587dc9593 0x73c0e68ac11089 0x26c03181069583)) (q (w 0xfec4cb4acd8372 0x308c1938814932f 0x25604a8085010e 0x1c3442584190939) (w 0x1b44b781af0b9a 0x424125823f0c82 0x6e414f8d4f01ae 0x106c04a83fb179a))) (q (q (w 0x4d211fc849019e 0x5740838c3d1a9e 0x2124067841b047e 0x30bc123812c847f) (w 0x1d1c1b4836b020e 0x25404c823f032e 0x308c0c381de847f 0x8fc03181070372)) (q (w 0x41c0ef4095812a 0x2b340318c23030e 0x4ba04ac0950136 0x21c08388150192) (w 0x30ba04ac095010a 0xd46118bcd1876 0x6ec4cb80950062 0x41c56087dc820f))))))) (q (q (q (q (q (q (w 0x41c56587bc820f 0x74c3638844847f 0x41e11f81070f7a 0x1a1c422423f918e) (w 0x41c3ce823f03aa 0x8fc0e687dc847f 0x1b7a083c1070f3a 0xa7e1c0823f84b6)) (q (w 0x26404d841b1a9d 0x21260678c8a8833 0x4ba04bc0970a49 0x113c2ff45259092) (w 0x146c21281169093 0x6bc0be86750dfa 0x1fe408387150f82 0x1b1c34381e70f3a))) (q (q (w 0x311c19f47158a3e 0x265e141862e918f 0x33ac3d383550709 0x85465989c90836) (w 0x1b9c2e588370c96 0x4e452549c98ca2 0x241417a85f09583 0x2184431897d19ca)) (q (w 0x2b2e3c689bd0efe 0x292c2f9813909c5 0x1e9c56544e38562 0x32cc1be840309c6) (w 0x1e344de860919d6 0x2e042c58b070ad2 0x1b6c13e853513da 0x124c2e5864b06aa)))) (q (q (q (w 0x2f6c10a861f1392 0x172c32582830bc6 0x73c28f885a89c7 0x1f7c2f489050376) (w 0x138c4cb8cb49597 0x311c18a8380932f 0xac433b833f0dce 0x32d41b283550ca2)) (q (w 0xbcc56589c909c6 0x32d41b5836506aa 0xd941ba4acb89c6 0x21a2566c2f3196a) (w 0xe1c4ad86df1b26 0x6d428f8131096e 0x2b3426f81390362 0x8341798213066a))) (q (q (w 0x1234304836506aa 0x2cfc4c7839d0912 0x85456585cb13e6 0x27242718cb50506) (w 0x17a456084de8363 0x77c072495b85e6 0x7fc09c81b51496 0x1e9c3b2808909be)) (q (w 0x256c0d881bb0a3e 0xe7424684890946 0x16a41f6855b13e6 0x2cfc2f18acb0b5a) (w 0xdac141827d132e 0x263c65a835506ca 0x172c10a89c909c6 0x21a442b88f28113))))) (q (q (q (q (w 0x35c072c7d50562 0xbcc10983350262 0x302c15b41b1841a 0x1b2c361870d0ef6) (w 0x1ea425b86791a0a 0xbcc03681bb0362 0x6c60dd851f0112 0x6d61ca85cb112d)) (q (w 0x1e9c21f82990bc9 0x84c312839d005e 0x1fca13ec5cb042a 0xac40924299927a) (w 0x23cc0728857092a 0x9f4246802f0532 0x1b42e581b1036a 0x3960dd851f05e6))) (q (q (w 0x2ef4072860917b5 0x20dc28740e58b96 0x106a0d8c5cb042a 0x6c43d38c3f106e) (w 0x39465a836b0506 0x2c8a072c5cb042a 0x4240dd81310916 0x1d9461f896d0836)) (q (w 0xdac2e582150f4e 0x147c1068213066a 0x39465a81bb05e6 0xdac18a829881cb) (w 0x216a072ccb501ca 0x337a0d8c7df039e 0xac452586311422 0x19dc0d8828b0a6a)))) (q (q (q (w 0x1b6c1aa80890ca2 0x35cc072836506d6 0x2cb2044c5cb0c96 0x261446140e5967a) (w 0x1b7c41941b590d2 0x34e463b87fa842b 0x1d141e0848084fb 0xc4434f866f0ee6)) (q (w 0x1b6c23942b7861e 0xf063b6888a86cb 0x25ca044c0890ac5 0x28e40444473861a) (w 0x5041c840898b96 0x2dc44044141837e 0x194a271c21b044a 0x1b34328450f896a))) (q (q (w 0x18c61b981068c4b 0x312a33cca5d0945 0x11e425346c38222 0x1d1611182fe8db7) (w 0x1db644f81cf0fd5 0x26b408e80bd13c1 0x205405d89e090af 0x254426f805913a2)) (q (w 0x3941ce40bb88d6 0x14c45ad85bd106e 0x206e2de881a81cb 0x114e2298487138d) (w 0x1e32392c72509bd 0x189417f493d937a 0x3c0ea882492a3 0x256e1ac8dac801f)))))) (q (q (q (q (q (w 0xe6a4cbcc970be9 0xc541c149ad828a 0xc408581349393 0xe9c2b589009473) (w 0x86c51a4a5d844a 0x2b2e6ef88249583 0x204425a87210935 0x10f44324acd8ffe)) (q (w 0x13c02c818e95a7 0x44e08981ae809f 0x1d9256bc1e5161d 0x193a027c1bb009e) (w 0x1fdc21e464f8c2a 0x127c0364ad9901a 0x113c06b839f0942 0x2b7612f85d08943))) (q (q (w 0xe72250c70d0941 0x258c006439d92c6 0x2e4b1800a801b 0x2c1a003c963000d) (w 0x258c5e94ae192c6 0x2b964b18b8295c7 0x32ba484c9631211 0x258c5c04ae792c6)) (q (w 0x1f864b187e095d7 0x298a20dc9630835 0x258c67b4a6392c6 0x1da64b1876895db) (w 0x235a4d3c963134d 0x258c3f448d792c6 0x21d64b188748fd3 0x16fa225c9630895)))) (q (q (q (w 0x258c4ef45bf92c6 0x1ab64b186ac93bf 0x10ea183c963060d 0x258c6f3443b92c6) (w 0x10664b1841895df 0x392292c9630a49 0x3a451440e592c6 0x28a64b88ab492c7)) (q (w 0x17e23b1c7630841 0x97c20642f785ee 0x2bd642a838f0716 0x1a4457cc3710ff9) (w 0xe240d78af50dfa 0xd544d04af58716 0x27d257fc9c915f7 0x1a421c6c38d071e))) (q (q (w 0x262e1c583891316 0x22466a49f595f2 0x2bd443889f50a62 0x21c657a88710b7a) (w 0xe36438893d0719 0x1ff41c6837110a9 0x240c3c7438d9316 0xe3c438c55910ab)) (q (w 0xe3443782250712 0xe3e1398c1c871b 0x10943d0852110d9 0x108c46a841d00ea) (w 0x1e3c4c586fb0ffa 0xe34439838b0712 0xe241b9883e8713 0x27b45318db68713))))) (q (q (q (q (w 0xe2e2988a710dda 0xe261c4898b0ff9 0xb941a78c370501 0x9142ff84ed13b2) (w 0x14c4002800311d6 0x2422172c1c10462 0x245428d85fd15d2 0xe364758531072a)) (q (w 0xb941c68b7508e9 0x70411880050052 0xb942988c5c85cb 0x14c418284ec871b) (w 0xc1448a45218382 0xc161c681c10a62 0x1484182826908e9 0x9a6004838d0382))) (q (q (w 0xe4c1b783f11475 0x23ac12285310b2e 0xc1613481c1071a 0x16141d98abf0739) (w 0xe2a122c2450a62 0x14c4122830515d2 0x9161c688eb0382 0x91448a82c303f1)) (q (w 0x704172838d04d2 0x34d41ce41f98a62 0x7e42988405048b 0xd1c52c836c84d3) (w 0x171430d86491b1e 0x1e1c134891513da 0x186c17842698a62 0xf2c226839d0d8e)))) (q (q (q (w 0x9a41a7851b1b1e 0x9a60fc85c30b7a 0x170c13489150489 0x146a0fcc1f90a62) (w 0x23e29881f9011e 0x7e603c814f0351 0x3661c480d901bd 0x37e0928b0d0fa9)) (q (w 0x612122c41b0bc9 0x11bc0fd42698b66 0xb966b986c88587 0x602065c4650195) (w 0x291417f8d39007e 0xe2448686cd0f02 0xbc60e588328303 0xb0a182cb390739))) (q (q (w 0x249c1f584a716ea 0x237418284050b86 0x201c48242c38a62 0xc1612d86df0cb6) (w 0x7c417b884714c1 0x194447b8083052a 0xd1e1c4878f12aa 0x10c441383fb12b1)) (q (w 0x254c42585010ad6 0x25544d882951a62 0xd3e21e87510f1e 0x140421883fb1089) (w 0xe2e3a888531096 0x9da1c6c3fb0ea1 0x203c2188a6b0906 0x254c188838d12e2)))))))) (q (q (q (q (q (q (q (w 0xd3c03a89770716 0x1c9c3c7843d05b2 0x197a13bc305035e 0xd3e1c4808100f6) (w 0x23321c5c3711019 0xece427838d92a6 0x76c606427784ee 0x130418f866e889b)) (q (w 0xdbc42745218712 0xa9430486008b2f 0xfc50b86ea8bcb 0x293450e84d509b6) (w 0xe2422b84b9095e 0x134e25a84d28bfb 0x10ac0fc8d7d08f5 0x6bc47f83330cea))) (q (q (w 0xefc23445ff8712 0x1bae1c4850b08f6 0x2b422dfcb110b7d 0xed40e046ed8712) (w 0x24ca014cb750052 0x1ebc3f786c70d92 0xdbc42781c30266 0x454151880d0fa2)) (q (w 0x4ce44a80d7021a 0x2dd20e1cbf7120d 0x93409841338266 0x93606481e7110e) (w 0x5de0ba81770e59 0x312151c57b1209 0x1b5a062c80d0af6 0x58e0b1816d02ea)))) (q (q (q (w 0x5d6238816d89be 0x10562c9841511fd 0x1f02238ccc910f1 0x1e06406882b01ea) (w 0x1e023c3c2631189 0xdc41b7884f08e2 0x64443c47a1910a 0x2e43c083710376)) (q (w 0xdbc42788850f42 0x23da3d0c16306e2 0x11b4253847101ae 0x1e861b8880d0f42) (w 0x129c44280f50b2d 0xdc440688f701ae 0x1ff41b884708ffb 0x21e43c085968ffb))) (q (q (w 0x11b43d0888506ce 0x23da2cbc3710ffa 0x22143e880e3038a 0x25c29240e3901a) (w 0x79c496818f012f 0x20ac36b86510192 0x165c0b180e30202 0x101c27040e3901a)) (q (w 0x6440c78289012e 0x2aea04bc0c903ce 0x21e44df868d0da2 0x25a144c80d0fde) (w 0x21940b182890d4a 0x1cc33f40978b2e 0xac428f81e90f5e 0x31f40624289909e))))) (q (q (q (q (w 0x3d404b87d10512 0x2194071884f0562 0x221440681750b2e 0x20c44158a60812f) (w 0x19441c4880d1162 0x203404b88a30392 0x25c236816c812f 0x6e40378a76812f)) (q (w 0x38e1c481bb018b 0x3161c480c50ca1 0x7840b6ca7f1145 0x20c406281d90fde) (w 0x25d444241e19162 0x219405281e08513 0x58c04b80ff0b2e 0x25a0b1c0971a7a))) (q (q (w 0xc4c2fc409786e6 0x35c256828883c3 0x21940b180971562 0x219204bc1750b2e) (w 0x22cc462416386e2 0xe141b8857a82eb 0x2192144c1bb03b2 0x1b7c1448371018a)) (q (w 0x22c441880a504b6 0x3161b9884f01fe 0x228a144c4cb105d 0x56c04b8913034a) (w 0x8a46cf4407818a 0x10bc40e8cab0d42 0xfec3d787711a5e 0x231437683a5117e)))) (q (q (q (w 0x136427c83e107b6 0x114437e87191206 0x51c4cd81af0f1e 0x20c40528b23110a) (w 0x30c09c88951162 0x25c002816b10ca 0x213c062815b0fde 0x5b41c4840706e6)) (q (w 0x5ac0ad88650fde 0xb0a04bc005018a 0x16543d740c58222 0xc4c13f808d1146) (w 0x25c3e88373109e 0x1fbc0e582a2811b 0xdcc4278313066e 0x148204bc0970fa2))) (q (q (w 0x23404b41478636 0x25e1128962811b 0x1972046c08d02c5 0x40463241638206) (w 0xe41e9852282d7 0x135a01cc887049a 0x2c6c61a416d87f6 0x11bc063422987be)) (q (w 0x9361c489cc818f 0x1992151c3890f25 0xe24000431b8712 0xf4e1c4866a8003) (w 0x13ca1f0c3890cd9 0xe2437744078712 0x135e1c4881c885f 0x197a279c3890de5)))))) (q (q (q (q (q (w 0xe2433145218712 0x16561c489dc8a4b 0x80a2cbc38917d9 0xe2469d42038712) (w 0x198e1c48d7c8cbf 0x16e2153c389054d 0xe240ac45b98712 0xaee1c482ba82b3)) (q (w 0x29820aac38902a9 0xe2453b46658712 0xd161c483448cd7 0x1312146c3890519) (w 0xe242a344c58712 0x19b61c489ce8a8f 0x130233fc3891325 0xe240db44c18712))) (q (q (w 0x761c4801c836f 0x19421c4c38908f5 0x11ee4278947182a 0x11c4251839f0e0d) (w 0x35c1ec8371101a 0x27440bb89e109ca 0xdc4499417788d6 0x11c61b781af0cea)) (q (w 0x109440681170f5d 0x45e28d81a507f6 0x11c40d786750dfa 0x7241c544719ae6) (w 0xdc4415438b9146 0xb0c0d786fd1262 0x228c0bb88950772 0x139623884a9073e)))) (q (q (q (w 0xebc173804304ed 0x12a41c588a309ca 0x193c13b404388e2 0x4cc1b783b109cb) (w 0xe2c0bb84a90086 0x424406404388e2 0xe2c13f88f70fa2 0x213c02180d71146)) (q (w 0x45c0f087d08087 0x1bf4021851f0376 0xdbc42781af0cea 0x45e0cc88b68087) (w 0x13a2099c5091551 0x84c14241778332 0xe1419e829283c3 0x1aec19ec1a9050b))) (q (q (w 0x6bc32886750dce 0x248c4ce80268717 0x11c609f8a46804f 0x135a274c46b09bd) (w 0x2154672464f8a42 0x1a9609c83908d1b 0x1d7411e835714d9 0x96c06885f90ac6)) (q (w 0x6bc2f689e28ddf 0xc6407487b10faa 0x105620a87c081d3 0x17b63fd88410f7d) (w 0x1df441786091091 0xcfc02283408de7 0x228c64387d08e0f 0x21e44ca81c9038a))))) (q (q (q (q (w 0x1484333477d901a 0x1e4e29889d88f03 0x1fea3d0c0ff0899 0xddc19f47b18392) (w 0x194433886771a0a 0x29923fec2b10f1a 0x130407e480f8a1a 0xe9c4c481ae81fb)) (q (w 0x209e64c884e903b 0x2494186856904d5 0x9ae12d85f901a2 0x1d2c16c83c714e5) (w 0x1b7c3918385070e 0x85e1b48216878f 0xad403f814b07c1 0x211c26080d90f82))) (q (q (w 0x6bc33a81f91026 0x107c1fc88fc81b3 0x109e0d786fd084e 0xf1a16fc29b05bd) (w 0xe142ee85db04f2 0x1acc210474b8dbe 0x14841c446b39262 0x20fe2928c809067)) (q (w 0x198c2ff84bf09ad 0x21060d7867503f2 0x2126086803105d1 0x199a436c0cf0739) (w 0x9742f885210a7e 0x21be0f982b104ae 0x291c12b825d054d 0xd0632886770682)))) (q (q (q (w 0x129a276c44f09d9 0x228206ac0d50ec2 0x143447948739182 0x22164ac8a3490f3) (w 0x216a459c3af0739 0x266a131c8a104c6 0x11e2276c1ff09da 0x12a40108a870ec2)) (q (w 0x6e43d3815f000a 0x22de0dd811518d6 0xc061808c31058d 0x1c0c38f8ca11a99) (w 0x192c43a8bf90b66 0x89c1ce89410c66 0x1d740d786fd0c12 0x1924186825b0ef6))) (q (q (w 0x8409a812f0312 0x1e9c0dd839f076a 0x227a1dac72f12d2 0x12a2319c7ab03aa) (w 0x1e9c0af88b7076a 0x6ec08a8c6b0372 0xb54054865e876b 0x7dc29c8ac30ade)) (q (w 0x243c2ab82f905fa 0x22f22acc2250ab2 0xa7c2ac889108d2 0x1e3435d86cd0efe) (w 0xdf4212837b0ca2 0x26c04c84170f12 0xc340af839d0832 0x3543b0839f030e))))))) (q (q (q (q (q (q (w 0x2c8c25481df026a 0x1cbc0dc8011000a 0xdc40d283b50062 0x4546358373020e) (w 0x1a1407d40d58376 0x102c04c40fb8002 0x2e6c06a41df8142 0xdee28f819c81ab)) (q (w 0x147c3d48ab30a0d 0xdc41b9810701aa 0x45401181b90272 0x33a450f437d8376) (w 0x67406d800302be 0xdf451d81b901aa 0xdc45cd85350006 0x36e0dd81150046))) (q (q (w 0x12a467482b907e1 0x147c4b6815f0573 0xdc41be8a3b01b6 0x6ec29a80230372) (w 0x2e6c06a81150006 0x57c00182b881b7 0x6e428f80d512da 0xae60dd8115010e)) (q (w 0x16b41aa88c10a0d 0x7841bf826d162a 0xe5c035840903be 0x1ea44b681bb0892) (w 0xdf62318a8683c3 0x1ac04d841b03c1 0x841d8837d073a 0x4e44b682b9173a)))) (q (q (q (w 0x21c1b881b90a3e 0x35408a80030376 0x3541bd40db81b6 0xf5a06ac0db0376) (w 0x1a41ce80070762 0x6ec34940db80d6 0x784291892283c3 0x1b220f0c0d50376)) (q (w 0x6ec0f082b98a46 0x6ec15c41e181aa 0x33c06d42b981aa 0xc44248135025e) (w 0xae4086851d1246 0x36e06a81bb03c2 0x6ec06d85230ec9 0x36e444f40db81aa))) (q (q (w 0xae63d8885a83c3 0xdee0dd851f1245 0x1b1c27f437d81aa 0x3541be80310d92) (w 0xa0c204864a86fb 0x212409a8247000e 0x8c397839d03be 0xdf4086812f019e)) (q (w 0x248c06d87650d92 0x8e06a8d730376 0x3563b2846d1769 0x2b2c06dc16709c1) (w 0x4363b2802301aa 0x20c15884e312a1 0x35c0878945020e 0x1094123813504be))))) (q (q (q (q (w 0x2c01b809b0132 0x2f340b9852f073a 0xfa427480cd019e 0x13c0b383ed00aa) (w 0x6ec06a8acb00c6 0x248c3b286c90046 0x35cc08683d90572 0x3560888974809f)) (q (w 0x2d02086cae70a45 0x1bf45c58423073e 0x34240dc806f035e 0x8c41281d3017e) (w 0x13c6b981bb01aa 0x6e402a89ba86fb 0x2aba1dac1bb0212 0x2fc0ce8a0301ae))) (q (q (w 0x1ea41b9810709d2 0x13c6b9837d076a 0x21405a882486fb 0x25b43d381090372) (w 0x6ec06a802306fa 0x19821bec04f1ae6 0xdf40b8815f016a 0x8c02780d51ae6)) (q (w 0x30c591896c809f 0x197206ac04f02fe 0x1f941e0835b1496 0x25b40848023104a) (w 0x1f643f380e282e3 0x2d40528651039e 0x3541b9810702e2 0x4240d8804f0046)))) (q (q (q (w 0x11742fa40b592da 0x874111852710de 0xddc3f68c7713ca 0x1b344de81cf06ae) (w 0x292c31c86510f1a 0x35609c8ab30562 0x103c6ac85c90491 0x5c604d8037073a)) (q (w 0xd544608a7f0fd9 0xe7420485ad0c96 0x3544b481711256 0x41c0d8804f0fc6) (w 0x12c02c813906e6 0x2d404281b900ae 0x6ec4b681090f4e 0x10242d6887281ab))) (q (q (w 0x4e40b8892b073a 0x6e402b804b00b2 0x4243d380b5010a 0x1f941ad81bb12da) (w 0x25a2025c1b101aa 0x1f941ad804b1496 0x6e4083813901aa 0x42405a808506e6)) (q (w 0x6ec4b681b10f4e 0x118c2988a808097 0x2c41898aad12ce 0x41c50180d70212) (w 0x222c42d839506e6 0x1b0c4d2882480af 0x13c011805700b3 0x9ec01d40578096)))))) (q (q (q (q (q (w 0x18c084805d04de 0xee0ae8a03010a 0x6ec02b83ef00b2 0xe5c025804f0046) (w 0x2acc0a980e280af 0x1b740f788190ef2 0x129c23284631042 0x16602780230ca2)) (q (w 0x7fc3bc8ab312cd 0x16409c815b129e 0x12c1b981070046 0x4240998c5a80b3) (w 0x15a46d0872c80bb 0x13ec31d8d1704b6 0x82c2d583350b66 0x119424481ff03f6))) (q (q (w 0x4bc0988b23006a 0x8c0dd8969019e 0x1741cb83f106e6 0x2d60998c5e8163) (w 0x13c02e80590162 0x2d202cc0570096 0x13c02c8a030212 0x34a02bc0570096)) (q (w 0x42402e805982ba 0x13c05a405d8376 0x34e0ad83268163 0x3444304887909d9) (w 0x292c4d386010eb6 0x63c0cb813906aa 0x20841b981070376 0x8c40c81ff009e)))) (q (q (q (w 0x103c12f826881ab 0x206420283f50ef2 0x34c41081ff03f6 0x280c02780230376) (w 0x38c328413180d6 0x284441688ad02e3 0x4c4058417f8562 0x12c027805700ba)) (q (w 0x206406987a88163 0x62432541318376 0x343c598806f0372 0x82410385ab01aa) (w 0x7fc0fd820b03fa 0x13c01181bb1042 0x34c05a40d59406 0x100c204813101aa))) (q (q (w 0x6ec03580b1084a 0x15c02e8a030046 0x3082058c04b009e 0x5fc51d878d0a4e) (w 0x2e4158819106aa 0x56c253844f08de 0xdcc08381bb014a 0x2d6501804f07e2)) (q (w 0xcd2069c04f0db5 0x81c1e781350fd2 0x34c5a0839d0416 0x2d441081ff0266) (w 0xdcc02780230376 0x24444340b59406 0x20643d48131089a 0x280c01181bb016a))))) (q (q (q (q (w 0x12c027805700ba 0x56c0b8405d8162 0x8c5018825014a 0x226c4118373020e) (w 0x246025805d10b6 0x24408480590d85 0x12c0dd805700ba 0x6ec0ad806080af)) (q (w 0x424011800f0046 0x1bf4359400f833a 0x12a41cf81af04c6 0x6e403785c30b92) (w 0x574027819d0212 0x12c0dd8057001e 0x6bc37e859080bb 0x174207842500de))) (q (q (w 0x5740dc804900aa 0x3c0ce81090376 0x18ca02ec0570096 0xe745a083af122e) (w 0x1240c780cf00ba 0xdcc0dc810700de 0x4240dd800f02ba 0x35cc0258057033a)) (q (w 0x292c1bb8aac801f 0x1340e387ac8093 0xe5c4f984488097 0x2bba02bc4790de2) (w 0xb0a02ec8870186 0xda4005405780ae 0x25fc3b7806186d6 0x5cc65083df0dee)))) (q (q (q (w 0x174565806300ae 0x10940dd844f179e 0x13c15e89230eca 0xf2c01183b9073e) (w 0x3c6b986c9021e 0x35cc364810f094e 0x3c1ba4057801e 0x2cdc1ba405780ae)) (q (w 0x15c0078d730d92 0x24600782e480af 0x13ca058c0571511 0x183430580b58cde) (w 0x41c15882210be2 0x2a741cf83a3166e 0x236429485b50b6e 0x14f43c6877f0ad6))) (q (q (w 0xee402e84a481a7 0xfac1c98acb1a8e 0x6ec2d38ab90b52 0x17649187650046) (w 0x14a41ef80d30b39 0x5cc222805c81a7 0x257c15e853501a6 0x27543a4825b0eba)) (q (w 0x2c415c81e10bbe 0x26dc027800f0122 0x150a02ec0b1001e 0x16742d98897072a) (w 0x140c0b9852907be 0x1d2415e8535131e 0x2c402e81e10bbe 0x17602b800f009e))))))))) (q (q (q (q (q (q (q (q (w 0x91c0288bcd0015 0x4d4051809b05d2 0x6ec25483b9079e 0x2b2c031804f00ae) (w 0x27bc011809102c6 0x34e007892300ba 0x49c04d806f122d 0xd403040d580c6)) (q (w 0x63c0cb80510136 0x43c08380d50263 0x784565806301a6 0x15c01181bb1246) (w 0x58c027800f13de 0x6ec28e809100ba 0x1ae4320405d80ae 0x41c556830d0df2))) (q (q (w 0x8c27d80d7021e 0x129c32181948123 0x24408180c9158e 0x24636489230eca) (w 0x129c1ce80c317e9 0x30e08180c9158e 0x6ec29180910571 0x13c007805700ba)) (q (w 0x30a02ec05d05ce 0x32408181bb0c86 0x24401c89228123 0x40c00780230376) (w 0x157201cc00f13de 0x33c23c4091865a 0xd5406b8197094e 0x30e0dd8a4b0092)))) (q (q (q (w 0x30c09c80610325 0x6ec6048091020e 0x2b2c03182b9009e 0x248c3b280230072) (w 0x246007805d0162 0x54c0f8801b01f5 0x30c4948d0502a2 0x124408382b1062a)) (q (w 0x18c01e82b90242 0x1d9401180391596 0xaf432886cd1246 0x6e00780b1009e) (w 0x11e4067806102f5 0x6ec0878bcf094e 0x2b2c4918765009e 0x8c00780390162))) (q (q (w 0x24400d895e807b 0x6e01e80b1001e 0x13c02b81bb0261 0x8c01c8acb00c6) (w 0x3c05889230eca 0x98c2188b30807b 0x28cc14d81730f0e 0x1bc02a805300c2)) (q (w 0x6ec09380a30136 0x13c15e82b900ae 0xe4565806300ba 0xf400d89230046) (w 0x6e00780b10eca 0xd405182470269 0x15c0dd801b00c2 0x8c01c8acb00c6))))) (q (q (q (q (w 0x3c05887651246 0xe741438c248037 0x27c01a80370016 0x6c3f880510136) (w 0x18c01e80cd019e 0x2c43b289231596 0x3c02780230376 0x1b2200dc03900ae)) (q (w 0x3e007801b0162 0x3c0dd81650559 0x58406480c68037 0x3c0118acb0f76) (w 0x6a01bc7650d92 0xdc3b2892306ce 0xd7c0c6401b801e 0xb2c1a94037819a))) (q (q (w 0x99c01ec36f0073 0xd8c3478acb02ca 0x8c0dd821300d2 0x248c3b286c9001e) (w 0xdc01e404f8036 0x6c1b381bb001e 0x1b243b281650012 0xd243f84009801e)) (q (w 0x1d9400781650012 0x3401a812e8013 0x58408180c9006e 0x8c0dd80091596) (w 0x248c3b286c9001e 0xafc0654009809e 0x190c01a839d001a 0x221c0b081030192)))) (q (q (q (w 0x24031806b1596 0x1b243b28923009e 0x35cc00780230376 0x1082004c00f06e2) (w 0x10c432c86ef077e 0x360d786fd12a6 0x51a007c27f1a11 0x12a200dc25b0dbe)) (q (w 0x34443208d17079a 0x1be42534023861a 0x17e43ad830d12f2 0x2054004815f12a6) (w 0x1cb201bc1fd03fe 0x17e448b800d0046 0x7bc0ff88150012 0x1bc10482070416))) (q (q (w 0x76c00780370372 0x20941b98819102a 0x241c3400d86e2 0x15a45d4400f847e) (w 0x149c2d6855507e2 0x2246de85bd04da 0x92c0ef4023844a 0x2d141288589006f)) (q (w 0xc3400482770d9e 0x15a45b18556807b 0x13e3c6877f044a 0x13c4c286411149) (w 0x1524004803d0046 0x1aec12d86df061a 0x3c3c6877f0ca2 0x6e40af837106e6)))))) (q (q (q (q (q (w 0x3404381db022a 0x8e0048562801f 0x6c3de80310129 0x204c423802306b2) (w 0x240078843108a 0x4540dc815f06e6 0x3e006808703b6 0x97c0c28a0d1181)) (q (w 0x57c5cd8891117a 0x21c0ed81b90272 0x16f413b401b822a 0xd041aa864b044e) (w 0x2a3c5e48007046e 0x28ea011c0110012 0x18e429a8255186e 0x6c5ba88a90046))) (q (q (w 0x4e40af800f06e6 0x45404381db0372 0x212a00dc371001a 0x3c1b9801b1736) (w 0x10fc272400f801a 0x118c1ce806b0136 0xdcc04381db0012 0x21c200dc3b10042)) (q (w 0xe7c00d89d90a4e 0x2e6c43082250952 0x6e1b9883d022a 0x246451d841707e1) (w 0x12a429a839f0042 0x2e6c43082250036 0x6e40af800f107a 0x76c0068087022a)))) (q (q (q (w 0xe72006c37106e6 0x106c2f38c7f17ea 0x2341958a84801f 0x2e40ad81db0012) (w 0x3c049818e8037 0x76c23280b90036 0x34088844d02b6 0x6e170818c801f)) (q (w 0x34088800f094d 0x1d1c2458058801b 0x34501810903b6 0x27cc3cd803a801f) (w 0x106c3a384df091a 0xdc40ed800f0cf2 0x424031815d010a 0x64a007c00d1406))) (q (q (w 0x8604f82490506 0x214010865700b1 0x76c501810902ba 0x36006800f00c6) (w 0x2b145698a051019 0x96c36f83130e86 0x863328650801f 0x240dd876108e9)) (q (w 0x23243b386028047 0x5cc1b9884d0a26 0x2e5c0db403b8a12 0x1c6401d84b30a1a) (w 0x2134456882d035e 0x5e41b8886306e6 0x224c28481730012 0xdc418080110077))))) (q (q (q (q (w 0x57c011813906e6 0x73c3f681bb1366 0x5cc08282ab0062 0x72011c5090a0e) (w 0x8c22b804901de 0x26cc09c815f1126 0xdcc42688ad105a 0x73c3f6837110c6)) (q (w 0x240bc85070556 0x8e28481730376 0x115c02481530039 0xcfa01ec00902f2) (w 0x199c4a1825705ea 0xc3c1bb866b069e 0xe02027c6bb0622 0x54c02787d50676))) (q (q (w 0x96c36f85df0da2 0x88c01d40518ca2 0x113c3ea82fd054a 0x177c368801d009e) (w 0x224c01e86510d9a 0xdcc426837110c6 0x1424004817902e6 0xbea00ec82d115a)) (q (w 0x2534157867f06ee 0x19443668051003a 0xdcc42688ad105a 0x280c06b837110c6) (w 0x5cc15581cf0fda 0x224c284800902f2 0x232200ec0230ef2 0xe7404d84b51a06)))) (q (q (q (w 0xfa409381290936 0x137c2708ad7089e 0x30b450180d7010a 0x6bc386815d00c6) (w 0x1fb40118779003a 0x5e428382ab039e 0x2428481730376 0x1bc3358650803b)) (q (w 0x218c00e80a50f42 0x1fb41b98371109a 0x5cc28382ab039e 0x7628488ad105a) (w 0x1c8c52885171081 0x95c2dc402384b6 0x184416b87d48077 0xb0201ec42f0eea))) (q (q (w 0x103200cc0170032 0x29f2028c045008e 0xd645a940538a4e 0x15e1ac838480ab) (w 0x1ad202cc5310b7d 0x175c3e6405d90aa 0x227a030c7950fa2 0x2002034c5cd082a)) (q (w 0x1ae3ff88090f22 0x1a60348c8d0b25 0x2072042c3e50a41 0x30403c81a9008e) (w 0x1bec50b842b105e 0x23fc079890d0e12 0x19443c6878f0666 0x2162023c3a70b9a))))))) (q (q (q (q (q (q (w 0x222a043c2b108ae 0xcbc663409191e2 0x25607a8cfc8127 0xe2407680f30109) (w 0x232441c8457147a 0x373443b88e71022 0x21602d84b3096a 0x19a04dc4851499)) (q (w 0x7c414b409f81ea 0x1c64840a383e6 0x18741b48cc08163 0x20bc1d384468173) (w 0x226446688c30862 0x31e5eb8a448187 0x32e29683e10e65 0x22e2066c0f511ed))) (q (q (w 0x104c26c40d39482 0x17a42fc40d591fa 0x28042a040fb82a2 0x198c375410399d6) (w 0x22e442988c90bfe 0x43e0d7867503f2 0x1d4c29c82291159 0x247442e86648223)) (q (w 0x20c05181af0cea 0x271a08ac6510d76 0xf84399852b059e 0x1f4c3ab80f302e6) (w 0xae422b812b0a32 0x152408a800902f2 0x19d40cc85df12fe 0x20c05181af0e1a)))) (q (q (q (w 0xe42093c6510d76 0x49c15e8859050a 0x194437386bb0106 0x152c29041278332) (w 0x211c42684d707be 0x4a60d7867503f2 0x4a401186630221 0x35408784e709ee)) (q (w 0x7e450787270a2e 0x19d40d4807f056a 0x4640b94023835e 0x240bc805901ab) (w 0x45415c81510332 0x21d2087c1270332 0x44654d84a9075e 0x1944093c0830cc9))) (q (q (w 0xaf4446881f0253 0x49a087c10f0332 0x4be328881710ba 0x9a098c1510721) (w 0x66408a81bb1b1a 0x23bc3d24027821e 0x7146b787c48267 0x1f6a0a3c19909a2)) (q (w 0x207c041866d0266 0x51c0d78675111a 0xaf2013c10f004e 0x2d2a087c199028e) (w 0x2a3c42f41338b06 0x40c2b8414799d6 0x10c407341038b7a 0x56e42d886502a7))))) (q (q (q (q (w 0x54c445415d90d2 0x5740988899112a 0x198c3334131804e 0x2a4436387a482c3) (w 0xd5408b864b0b66 0x1b9c44a865b0722 0x45412d875d0ca2 0x1e7a013c0270262)) (q (w 0x1b544e541158cda 0xddc39482a51a7e 0x1aec0e48199061a 0x17d2098c651121a) (w 0x3cc19c83e11b16 0x34fc4e583810526 0x5e42a481990262 0x1aec37381c91046))) (q (q (w 0x58e0048651121a 0x58c08380f50091 0x275409587d30eae 0x177c486870d0e32) (w 0x24422b8651035e 0x5e40cc82b9057a 0x12601380090392 0x58e3cf83fb0f7d)) (q (w 0x1ccc295845309e9 0x3cc29083e10e3a 0x4ac3e987570a32 0x1c34328890d0a92) (w 0xfe42ef89d50872 0x115c0d7871909b6 0x544004817914ca 0x194448689ca82cb)))) (q (q (q (w 0x6fc0e4816482f7 0x71c0e2804902c6 0x321c3e24165804e 0x594268817f916a) (w 0x12401381c50332 0x10c41e385dc8093 0x14ec29e85d882cb 0x1e7c64387be830b)) (q (w 0x71c0cc89ef0572 0xfc20c6c027038a 0xc0c51984050006 0xa54149821b04aa) (w 0x14c404186510d76 0x66406a418f8012 0x3560a8800902f2 0x27bc0258c870f9d))) (q (q (w 0x35408c81c50332 0x5e40c68151031e 0x12601380490012 0x27bc024817f0579) (w 0x9e01381c50332 0x2a0c5b8886d049d 0x1af41e140498a62 0x216c3cf839100e6)) (q (w 0xe2a025c1af0dfa 0xd542b140d5942a 0x16f40bfc64b0233 0x63e1e986ae831b) (w 0x5920c9c18d02b9 0x20c1c541958eba 0x4a20c9c193032f 0x6520cec89b1046)))))) (q (q (q (q (q (w 0xa4202bc6df00ae 0x1a9427041b78436 0x6bc37e81e2838f 0x9c0e383d90106) (w 0x109428e41938326 0x77e2bc87dc83b7 0x1f2c23383a50f25 0x146c1e88d5c83c7)) (q (w 0x7be2988a67073a 0x12bc37641e383c6 0x137c22781130936 0x272c09c814d0292) (w 0x7ee0d7870d0cea 0x1d94364822d0205 0x7f60c981991246 0x7ec09c84290ebd))) (q (q (w 0x6bc37e86751396 0x15dc24a890683f7 0xce4295822b0bea 0xf4c1c087310d52) (w 0x66c07680f30262 0xa4c14a825d03f6 0x1b7c4de86bb1a7e 0x228c12d878d0ca2)) (q (w 0x16642a482f303fa 0x257c15c8179004e 0x72444d88230012 0x2ab2098c1930332) (w 0x4c4083897101ea 0x72400482b902f2 0x1d82098c1930332 0x299c024419b8062)))) (q (q (q (w 0x3941ba85310462 0x9c5ab82ed104a 0x6643b286c90376 0x35cc09881930392) (w 0x46432440e58326 0x2cbc1ce41198912 0x263c529811912d6 0x466072852f004e)) (q (w 0x20c02b88f50525 0x21a445388cd188e 0x65c0ad41319072 0x46407285490262) (w 0x14ec29e8a6e8233 0x724041826282b7 0x23e208cc0e50232 0x18243a082170776))) (q (q (w 0x192434d87dd1a22 0xd541ac835b196a 0xc8440980d30ba6 0x2a3413a40d3863a) (w 0x168a0c9c46b0106 0x4e43a48c471716 0x232429383910bbe 0x9c072819912be)) (q (w 0x22ec67587f283f7 0x29c41c88a23027e 0x6644af811903f6 0x257c2a4813110d2) (w 0xa32098c0e50332 0x6644af88b91072 0x4c6098885310d2 0x3cc21584f10c9d))))) (q (q (q (q (w 0xccc213813b027a 0x20c1c888f71306 0x1f7c0c9805b1b9a 0x21740988119004e) (w 0x12a09dc85b102e 0x160c099844b1236 0x4ec54785cf028e 0x12e07280270232)) (q (w 0x6642358cf9016d 0x134c093872a816f 0x219421880b700b6 0x217440b885b0096) (w 0x65c09880270232 0x72469f8262804f 0x9e0728199004e 0xdd2025c0f10355))) (q (q (w 0x1802013c0270332 0x7c414840b78a4e 0x172c30e8d108233 0x4a2093c64b0c92) (w 0x4ba098c8b91072 0x147c013412f832e 0xe42013c12f0376 0x34644444133822e)) (q (w 0x14843a9413b9116 0x274114854b0022 0x25f428b83df03f2 0x21a442d8863107a) (w 0x96c3918859102e 0x224a09ec1af0cea 0x51e0d786750d82 0xb341aa81230615)))) (q (q (q (w 0xb43788ccd0c92 0x12a42538033000a 0xb43e9888a805b 0x6bc38c84a7089e) (w 0x19d40a38a9901ae 0xb629a85bf035e 0x66403488e510ed 0x20ca019c1af0cea)) (q (w 0x115c03b83bd0872 0x6bc3868065181e 0x23fc199878d137a 0x207c023889080cb) (w 0x19d40cc808500ca 0x26f42f581af0e32 0xcc07680f30f1a 0x4ea019c02700b6))) (q (q (w 0x1c640a380330122 0x14d42df805b035e 0xb6013802d004e 0x210c42288cf0045) (w 0x1d24099813d005a 0x16fc0d785df0e32 0xb62e980270a6a 0x15c2019c35b08e1)) (q (w 0x19601380478a6a 0x27400183f3038d 0x65c434885b107a 0x9c016898f00ca) (w 0x1a611f8afe805b 0x17a03bc02d10d2 0x1dc4f9805f8c12 0x14d44f685bf04aa)))))))) (q (q (q (q (q (q (w 0x21a203bc02d004e 0x544011408592a6 0x2b72011c1af0e32 0x8c44888930106) (w 0x19d404286b705e6 0x6642ef8749035e 0x14a44614023804e 0xd5448289c90ece)) (q (w 0x17d42f986090c92 0x96c36f8a53089e 0x214158878d137a 0xb403b8023131e) (w 0x9da011c5d3004e 0x20ac19e402d85e6 0x19d412d86df0332 0x1de32886bb035e))) (q (q (w 0x2072091c43116c1 0x113c1ec81130342 0xe9c09c84df09c2 0x54c03b815c8267) (w 0x212a011c0230262 0x8c0ce407792a6 0x146c2a281bc8047 0xcc37e87f30d8e)) (q (w 0x169c12a83d9035e 0xce29a85bd13da 0xce42cf847f0819 0x19bc3ac87770902) (w 0x1e344de835706b2 0x259409dc5630263 0x14a42e988391172 0x1e343bf88c31192)))) (q (q (q (w 0x1d242fc88690066 0xce01380230bbe 0x192c2d98bd50bb5 0x96c3ae8a8506aa) (w 0xce0118033119a 0x4f63f58d6f0f99 0x1f6c09c89d315d5 0x1e7c6b7807319c6)) (q (w 0x1ce0d7867507f6 0x16c4c7876914a5 0x66467c85ed0fb6 0x1cc336879f0d8e) (w 0x21740d7867506aa 0xfec08a4073902e 0x1cc48281158bc2 0x194011885d102e))) (q (q (w 0x9e449f4065832e 0xc741908c7b0bba 0x217408a40738ad6 0x27ec5094115902e) (w 0x158c1aa8115028f 0x96c3bd80650046 0x1cc3e64115804e 0xc8c3e887c90f72)) (q (w 0x54e6b787ea82a3 0x15ec3ec87e700e5 0x16640a881531ade 0x96c3ae835b0bf2) (w 0x9c03280330ac6 0x16ea0a8c1150046 0x16cc2da864d0546 0x1f3463d805b040a))))) (q (q (q (q (w 0x1f4404587c90f72 0x19b43cb408b8f9e 0x22c3ec87e707f6 0x1d741aa83230642) (w 0xc840458d6f04b6 0xd5412d875d0646 0x17e41ac835706b6 0x8c08a81510ac6)) (q (w 0x8e01380650066 0x26444d083f110a1 0xc336879f1236 0x2bfc05c883d013a) (w 0x1b7c40b885d0b7a 0x48c316400384b6 0x218443481170006 0x842001c25b0eba))) (q (q (w 0x1cc0a340338732 0xcc316856306aa 0x216c5478bc910be 0x217408b85990006) (w 0x1d744308869102e 0x3f2001c25b0ef6 0xf8454c8bb10d06 0xbcc04e80110a4a)) (q (w 0x3ec0d786fd0cea 0x21a440b885d07be 0x21640a5814f10c2 0x8c0018863004e) (w 0x1ab42d24003804e 0x21a46b785e10a9a 0xd54222864a80cb 0x194316856300e7)))) (q (q (q (w 0x96c3ae800310b6 0x45c013886910c2 0x7a408640038046 0xe0cb800280cb) (w 0x138427483d91bdd 0x8c0d786fd10c2 0x2ec4461408b804e 0x13a402d81af0dfa)) (q (w 0x3ee09c8b0507b2 0x684227849b00b5 0x21ec19e84df09d2 0x96c36f8139013a) (w 0x1aec0d7870d0cea 0x68428240fd8ca2 0x27244f3833b09d2 0x4e40cc884b062a))) (q (q (w 0x14ca086c25b0dbe 0x45605d885715fe 0x45402d84b50e49 0x1b7c09c80fd021a) (w 0x3f60d7870d04b6 0x6ba086c13d113d 0x13841ec810d046a 0x113c235805b01ba)) (q (w 0x8c01380fd09be 0x6bc386813f0272 0xc09c808b01f6 0xcf207ec0270046) (w 0x16c25a86e10342 0x19d412d86df09d2 0x3ec32886bb035e 0x8c00181390116)))))) (q (q (q (q (q (w 0x355c3cb4115804e 0x26ac3da856b07f6 0x4fc0cc87e50fde 0x227a08bc25b0eba) (w 0x79c03041238266 0x45c091851f00ca 0x37423386fd004e 0x113c011846b00b6)) (q (w 0x6bc386813909be 0x4e404580fb022a 0x3f401380230006 0xfec3d540038722) (w 0x1eba011c89f0f9a 0x18642788a302da 0x14e2df80531269 0x1962de8b790a85))) (q (q (w 0x186c4f9408b933e 0x3ee41b8aea81bb 0xe22045c46b0115 0x12d441740fd8d42) (w 0x137c274844f00b6 0x19c07985fc822b 0x19d43c883a70256 0x6bc38c870d0dfa)) (q (w 0x6644af802703c2 0x5e40e4889b1046 0x66415e80030012 0x19c44c41178006) (w 0x321c6a941239186 0x4ae0df87110fd6 0x45e0018d73022d 0x1bc09ec3df1039)))) (q (q (q (w 0x1dfc02980a11142 0x5ca029c3a70f1a 0x106c27e861b13e6 0xa6c01a8053084a) (w 0x6ec6758a8f113a 0xaf44f7800902f2 0x1e12029c9230d92 0x1fc03c85cd0972)) (q (w 0x5e426d881d033e 0x664029413f8012 0xa8c16d40538392 0x266c26c845107b6) (w 0x6bc38c825b0ef6 0x51e37487730e62 0x285c09f82a30511 0x1c3437e8731028e))) (q (q (w 0x5e41d381af0e32 0x285c09f41478012 0x5e41d384f907be 0x51c296413f8012) (w 0x228c2b58a9d027e 0x240bc83a700a6 0x226c4118199057a 0x6bc38c86fd0392)) (q (w 0x78408b878d0efe 0x2440cc895f004e 0xc6b980030392 0x24099817880a7) (w 0x272a048c19903c2 0xc456541178cea 0x30cc26e876102ce 0x20741ec897b09c2))))) (q (q (q (q (w 0x6ec08b80d7033e 0x248c3b286c9035e 0x9c0f080530122 0xc00481790332) (w 0x137c0c589a0822f 0x1bc227809914a6 0x240bc81ad093e 0x6ec177870d0cea)) (q (w 0x13840c3812c8133 0x10941ec8329190a 0x3d4697881d020e 0xa6c04c80d7033e) (w 0x45c547889d006a 0x6bc37e81bb19d6 0x24449187650d92 0x7840e483a700a6))) (q (q (w 0x240bc8199004e 0x10a42ee40998006 0x2adc24f80790182 0x1d740048179035a) (w 0x6bc386867504b6 0x66c5654079885a 0xf644bd8c3309ba 0x1e406b819f103a)) (q (w 0x1b240dd86d316ae 0x226c41189230eca 0x1dfc54e856b0392 0x6640f083a70f1a) (w 0x14b203cc00902f2 0xa8c52987310b32 0x10740188429082e 0x13740b383d91596)))) (q (q (q (w 0x127c037844f09be 0x19d40dd81ad0b9a 0x1b240d7870d0dfa 0x1e343bf8a9d1246) (w 0xbb40048179074e 0x14b208bc1990eca 0x151c39883e107c6 0x10a437984af0546)) (q (w 0x3cc0768d2f103a 0x149c03c8117033e 0xe9c04c88a3153a 0x1bf412d877b02f2) (w 0x1e343bf81af0e1a 0x6644af81e10012 0x9c048889b1046 0x1e602980030392))) (w 0xc03c81990255 0x1dac26e4091804e 0x26624f844f0a3a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,136351924355103),(3,98967590600839),(4,1761313),(5,98967590600843),(6,1008924524702572689),(7,8855274911776385531929),(9,3033037474736217297268485768767508926985019406),(12,517972787932028935),(13,54710497992602620552970380),(14,128649974784033),(15,15436406921),(16,450378656582459406),(17,1035883995830878224),(18,1040455773099180175),(19,136354945515551),(20,1058472920454586482),(22,1117024664418705440),(23,134156257697949),(25,9150670557277851033714),(27,70427492918818678030581896),(28,465521978768795551508016021619),(29,32947139713123221101830187),(30,2373324204182447391987775830417430),(33,1080982120619196528),(35,1085496718249115763),(36,41210936229538909918150507829535121522),(37,10551785325735635435527),(38,1040418382992457758),(39,8783060814951166975283641163456530),(40,58830448975883),(41,136354073100319),(42,50180425894266592825299672786744459298),(43,1020098864315165366542743650336),(44,1085496718316486770),(45,14362820694),(46,56631426211895),(47,9039890947661952901162),(48,72542264296176517663350800),(50,74962293205222907535048912),(51,12618090917005437362198),(52,1085496710933176352),(53,69521278372114504304230430),(54,14362787926),(57,1657391190909968445),(59,1035927977974349856),(60,136354475753503),(66,1116994966062030880),(67,65893319875754501448589363),(68,16174653495),(69,5030634339837428231991517588357234),(70,131952066846832),(71,1058472921126355058),(72,136351924928543),(73,9187293788211378331798),(74,93695994163116321102151711),(75,11437526317885521584153),(76,846851940479159139021550567446),(77,2373289539141448770144299003297798),(78,1035928528602734689),(79,103367400792108542871396383),(81,20267163662),(88,69823804974935439404499110),(89,7896026205551422775430),(90,247613398103517349159771635746),(91,134152364900451),(92,1085496714960543858),(93,986406528108871734),(95,123155503128600),(96,2332724718724998253256490438705158),(97,479174403896440060133177216232841372434519),(98,8671010164365583343730),(99,26296202859673312393682958),(101,34458297014635613919461382),(102,47832447057951),(104,7584153680),(105,4192877697478427909117352947576066609531789366),(106,711647909921423391),(108,55009703870673182154547225),(109,120410080518283),(110,132506923475058),(111,9186996507748172447766),(113,71947690556316422744263195372386787346),(114,1117021915707818015),(115,544997683829014560),(116,4464630028179209642009),(125,132506990682226),(126,13097638705629074513992),(129,1085496715296178333),(131,12214255649),(134,1035883995830911000),(135,119852807495711),(136,8892371093252044144754),(137,47834259308566),(138,846817182422706425268989124705),(140,20267221027),(142,1017933926738837618),(143,508960090112852000),(145,846825948758500339643409162262),(146,63779392602162),(147,74962292993527333614665785),(148,54977863352351),(151,12482510879),(152,492748808054210104164257477494990757494818),(157,492748808054210104164257477493889970749472),(158,481941791085092878),(160,6107160605),(161,9150404802557564420126),(162,136905372786857),(170,14942272559708702466054),(172,222846737750257574251306500102),(173,202317723639905),(176,2028377149487147582856308617043978),(177,1013412174632255504),(178,8357263916845346266568618143924256),(181,6789226065828391362707),(183,126458267320529),(184,3225284457851123344638234713137170),(185,1053965468711075873),(186,100954161428880808236154894),(187,8301854571868054609943),(188,14362001441),(189,2080587798),(190,963870386419859479),(191,1933344),(192,71946777681972486200700469567958466566),(194,24696987749),(198,16175161376),(199,1346594981489491974),(202,1020098864315165366541737017376),(209,20267221009),(210,15100797081),(211,1288047087694594070),(212,1288047087694594062),(213,1288047087694561294),(215,428),(216,1008908581581832225),(217,1630433372470599739),(218,91283050001895239558455351),(219,20268245034),(224,1058472919313989746),(225,8523287566047618203704),(232,86871620321313),(237,15100805201),(238,1116992773347049504),(239,819740898048262176),(240,1035951070201561121),(241,581901642232232713185347944562),(247,71032915311551844871471218),(250,30238918754318),(255,124804368777350),(256,136901345615986),(257,282282671486147433461166030882),(258,14905419600110310195234),(266,1855515485828022301),(267,132504574402717),(268,194621209362531),(271,1121523314298642585),(275,16711647346),(278,8892371075658583056529),(281,100066833784966),(290,1085497266796888209),(292,72543223797119520225738892),(294,32342455257716895141478406),(297,517972787932512298),(301,413),(305,1053965470590042126),(306,10994736881380184383498),(309,5829680087381794095134),(315,1117024664419745824),(318,767579045237236939775961128998),(319,6510010393),(320,1058470170803470504),(325,16711524466),(332,136349911810081),(335,491576),(336,72543223819644666194804872),(339,247605841542286926641138581510),(347,4126125166018348756271647798104106132606124066),(348,1008908581716049953),(349,34456525915544701768908806),(350,1008926173902356513),(352,517972787932479526),(353,1058472920454709362),(354,1017931725836279922),(355,837769598330101906),(356,1666466566462398514),(358,837768498751094899),(359,16175161461),(367,1085494517749325969),(371,2039922),(372,815239503753166984),(376,1441184320109912089),(379,30239187271703),(385,8671010163816297185394),(386,1117024661197520928),(387,132506252402802),(395,1396182408629731369),(397,1787947744971800582),(399,2751725593),(409,53332488683552),(417,9187577554025263587538),(418,136122750940485778154724214206602305159174),(419,12214075423),(421,120410617651387),(422,1017933926604693618),(423,213857293451279),(430,247606446115881701997610811420),(434,9187564043226381131891),(444,1630362445917413435),(445,10604380193),(447,16107610289),(448,21475328056),(449,175925887434784),(450,21475328032),(451,21475295264),(452,14315123814493904920648),(453,32437740757006),(454,1117024656499859488),(455,2150183024433192946639856491315210),(456,2147737626),(461,1121523862779265176),(462,14228750536),(464,1121525514999611506),(473,1117024661197946912),(482,7464223873909382567510261274869794),(484,1085494518957547689),(489,1823976541990764550),(490,136355549880457),(496,1841990940500246534),(507,3948040130967558660110),(509,15100747921),(515,30226576990133590396829724),(518,58830449360938),(525,132505379938449),(526,183623811153990),(527,183623811153934),(529,183623408467982),(531,53331481591822),(534,8121098313),(539,1855545175393804320),(541,9187564043225106022514),(542,7583760416),(544,2312442301262406305528384630046738),(545,16711647413),(553,517967839459205205),(554,74961665669069155716038686),(559,1414189110893436978),(561,118211795902578),(565,120410953375858),(569,16711041081),(571,963886882650996851),(573,8855473083357954768918),(574,1117023007769755754),(585,16174768301),(588,1540279456911474758),(590,1540279456911376406),(592,1932160251974828183),(597,614090803521236674389132181591),(598,8855256894083166822423),(600,15772434605),(603,1117015867252736089),(605,12765664871794137030682),(606,12618117929805699014681),(608,15052993577442152284185),(610,15052993577442018517068),(611,66526963695641),(618,1558296054712647754),(619,1747451636638908488),(629,132506923581613),(631,12765664863547799822410),(635,1585333595798052896),(640,66528037625936),(647,4464621029226963460152),(648,573055446647536724749984978595671617896482),(650,12987052816778924843040),(652,1288079525166702614),(656,1751918947952836614),(661,194620672491619),(663,15705333875),(664,129208120270962),(665,15705358563),(666,15436898419),(667,226507515756569),(672,124806650757288),(678,66526359519264),(680,111829881547431942942285874),(689,491552),(694,175929980952608),(696,132506923581626),(700,3959685149),(702,13355951674954057474093),(710,136905372598441),(711,16174915772),(714,123624987840963526472687634),(715,31133529438102815655477258),(722,9150548933144977547322),(727,1062978719843696715),(732,4021867640762111950892),(735,132506923581658),(736,1085482420772519966),(739,13355960682153648021546),(742,56630755123222),(743,128657559036018),(744,56628540162062),(748,202317723697256),(749,202317723697232),(751,416),(754,124252666609715),(756,1116994974383554617),(757,1666451723256750181),(763,134705409843314),(764,458784),(765,4464621029226292314126),(767,2028481148239097677074515515138071),(768,134155586650226),(770,1666430276136091730),(771,508963388580618257),(775,7416419864085382987921),(776,1675403390463148084),(777,1080961227147001990),(778,16712114290),(779,136905641074802),(780,129207314866290),(781,16443416690),(785,517973337956999210),(786,311),(788,1116978477548183583),(790,8855419042361449373723),(791,1117025214175510701),(792,10670751777),(794,1693419988130136120),(795,13872496536165609562167),(796,517946396431958042),(798,1121530463137374361),(807,247613398103517339262421909510),(808,432),(809,544997684231733304),(810,9150639022727563444238),(813,175929444237344),(815,6125535306748698934758688518455302),(818,15975330746489054158862),(819,14315123789751604543522),(820,1639370192847331371),(821,130869909587840966938738702),(822,450378656582459409),(823,15089887040847405711394),(824,3449143),(825,132506923434153),(826,3514655),(827,3547451),(829,8892141388778314014750),(832,3186967),(835,15100797085),(837,3383583),(838,517972787999858726),(840,183623408467999),(842,183632468197446),(846,14647165183078376472610),(847,14794739135668052885538),(848,3187043),(849,1085494517279621265),(850,10402136095),(851,11031603344631304355874),(853,33853944681719847509622818),(854,1085493969134739570),(856,123155973406774),(858,1612345298024849463),(860,128108541436114),(861,3547439),(862,14697455643),(863,74962256293718157952106630),(866,13577884589031882031134),(867,15100780689),(868,123155906756641),(870,3547447),(871,16712007737),(875,1080966175754780784),(876,1612345298024710199),(882,124807254859944),(883,3547457),(886,247614305093047990154204168202),(890,508963937195270158),(893,3481935),(894,3514703),(895,1062978718434410635),(896,1013396788047192097),(898,1612345848116207671),(899,1414163272303001611),(901,67706339863979995392180257),(902,3514711),(905,1504264402646474766),(906,123707273224246),(907,7932775542222855159822),(908,3514715),(909,129207314407563),(912,343),(915,3514721),(916,32989308665882),(922,9039972078437486870642),(923,120410953392282),(924,120410818887794),(925,100066161770511),(926,1616854395612930118),(927,136904365981810),(929,32989040082969),(930,1396146124410241031),(932,3416427),(933,8357263916845346266568620559843360),(934,3481963),(935,819742001720664094),(936,136351656902713),(945,6774572423133787505701352387002382),(946,123155906789409),(950,1035951070067343393),(952,131951059927055),(958,131951999451169),(959,3449191),(960,247603725516224686323537100806),(961,1062974317032202355),(963,1080992560946044942),(964,136351858475181),(965,981886980529414202),(966,420),(967,424),(969,71032915243979706371031154),(977,12323785255884297994254),(980,1008908581313396769),(992,17594266599438),(993,252219173399347214),(995,13872496542212319518776),(1002,30790016974870),(1008,8523382168583935721586),(1009,981870487184031777),(1019,1116992773749678110),(1022,4243016879570600337430),(1027,1117024661197946937),(1031,34760196392147388622708762),(1037,136905372819570),(1038,56630687907854),(1043,8855274924974552252467),(1045,131951999451151),(1047,1540287703315832914),(1050,544983387359035417),(1051,15839436914),(1053,8486322015906839584791),(1055,212942008510136900825406062598),(1064,8707921659766699933834),(1071,837768498281513018),(1075,1080966171660525626),(1077,1116979579207491614),(1082,132505379864764),(1086,4685796232327918672635962653196402),(1087,851282596570955932),(1088,64684246675877803252834334),(1089,16711590041),(1090,1035951071812124714),(1092,12765664862997775466522),(1095,3837386685925720252447),(1102,1008905284121591904),(1106,11807033228536776048672),(1109,508937546768842766),(1111,60755311652693745165607057),(1113,1040449725651321031),(1117,1116991675178483832),(1120,58827899101210),(1123,777501306705948881646967545906),(1125,1116979579208007713),(1128,981902930495455347),(1129,1639370194860736556),(1131,136901278662770),(1133,1441288232415461408),(1135,468430990793293838),(1136,9150621011627119288416),(1137,1035930179346415677),(1140,1085497268072161446),(1142,9187559539075186098344),(1145,66528238829624),(1147,2147737622),(1149,968391028410359922),(1150,53332488618016),(1152,36573843430029008950460454),(1153,3481959),(1154,4026990624),(1155,66527433523256),(1157,981868287690743863),(1158,3547423),(1159,166033168457770),(1160,269902968788123804504984715298),(1163,6912663566),(1164,70730646787462470421659686),(1165,8892168412026620747834),(1167,166033436925966),(1168,11142671176919859576846),(1169,123155906691105),(1172,1396182408629731366),(1174,15975961310915394265102),(1175,9150296712869919252510),(1178,132506923630800),(1179,8486213926214093299735),(1180,1040451375120064627),(1181,132506923581642),(1182,371),(1184,1117015862554853409),(1185,960732748074450556284108587042),(1187,1080990366620844071),(1188,1008910230916694074),(1189,56628808704011),(1190,11437373171306787553299),(1193,8120623136),(1194,3481903),(1195,1085491215858892833),(1196,1035951071812124711),(1197,4125801216374089959042716460785138797541392418),(1198,517972787932618807),(1199,1117015863494377505),(1200,1292563332980850710),(1201,11437526309087280939033),(1202,1612345298024603689),(1206,123155772538913),(1207,9150593984536427307062),(1208,1117015865104793657),(1209,16711614578),(1211,1116992772810154000),(1212,136904365719666),(1214,8634112156672665083962),(1216,8634112154473641828406),(1217,544988887064903712),(1218,1360145918250672183),(1219,16712007794),(1222,1058466323318284403),(1223,136355616759923),(1224,132504909906065),(1227,111834161457776018038775858),(1228,8633787858466026315806),(1232,16175161532),(1233,20892868665366),(1236,9150670557827942449320),(1238,9187564043776405455000),(1239,175925820104721),(1240,3481969),(1241,5903674260600472608903),(1242,15772237997),(1243,1080987066475348001),(1244,16926990841650492131688462),(1245,120410080534685),(1246,3449203),(1248,544988887400505424),(1249,101716705247376),(1250,616564261504849560192244039702),(1251,63779392733266),(1252,1441218405239021600),(1253,157232243359766),(1258,3416435),(1259,136905036890226),(1261,136349642858551),(1263,9187564043223227007144),(1264,120410952876146),(1266,129207784136843),(1268,129207784038539),(1269,55315034689386229911437448),(1270,132506923581610),(1271,10604478497),(1272,958525),(1273,16376537323),(1275,1121528814205796553),(1276,123705662603297),(1278,9150666051479267647654),(1279,1116971876116332560),(1283,124257364779122),(1284,1044962122311057585),(1285,1540205),(1288,58827899101234),(1290,10604380175),(1292,16711852220),(1293,549957784193497929607120731413282958934050),(1295,123709018071197),(1296,896339319089276680710371368990),(1298,1121525515335155826),(1299,3837386676579871416342),(1300,6288161063098064325695458599387167),(1301,16710967353),(1302,9187564043226314358957),(1303,1058466323049431179),(1304,127006882013353),(1306,344102),(1307,100953939833753197487767566),(1308,6789226065828122861703),(1311,129207314784410),(1313,16712106153),(1316,544988887132012576),(1319,127007620407462),(1322,544988887400448032),(1323,463918595744129038),(1324,131956496572573),(1325,1121525511442636914),(1326,36574175471422336863240247),(1327,1121528813870252208),(1331,129207784661197),(1332,202317723697249),(1335,1657386792527921249),(1338,126455716831366),(1340,1058472916629209118),(1341,1121528812595118194),(1343,6510043165),(1345,1058473471284396146),(1346,7583793184),(1349,17044175241230),(1351,12147990642),(1352,202317723697169),(1353,58827831918618),(1354,16711491698),(1355,120410281820299),(1356,157232310509590),(1357,14295728242),(1359,136904701657257),(1360,886435798775119776134854410298),(1361,62128917282904),(1362,1044962122311319752),(1363,136905574195431),(1365,120906233092572646318964786),(1369,517972784979566618),(1370,11437373169657520209951),(1374,12322934004627232448586),(1375,15101173963),(1376,1368106),(1377,1080992565912535083),(1378,1441214006856777753),(1380,517963990832963606),(1381,8264852994036614610977),(1382,74961296734192629461532694),(1383,134156526633164),(1385,1080966169043075104),(1386,136905372786872),(1388,9150666024536668110878),(1389,4464621029226359226400),(1391,12323785255326086463502),(1392,136905037021384),(1393,1085496718383653076),(1394,132506252378272),(1395,123709286916241),(1398,98967590600871),(1400,238046415151126),(1401,16376094877),(1403,2028466291749552949036331521163270),(1405,16175161405),(1406,1666466567536140370),(1407,11807001703885046210592),(1416,16175161525),(1427,183631797157902),(1431,1085494518957662409),(1434,1121523315976626377),(1436,127008023060630),(1450,129207314366603),(1453,1085496717980950733),(1457,14429634631),(1462,136905372786901),(1463,1121528813870252205),(1468,1085496717242679497),(1476,1058466319626903691),(1484,136904768422005),(1488,136904701452405),(1489,1044962122311057576),(1490,767614100285683726121861111835),(1491,136905574121529),(1493,12618090908207934595091),(1495,120410617405597),(1497,13651712138410866925650),(1500,136905372786914),(1501,136904768413877),(1503,15772115117),(1508,15772000413),(1510,779210707002671249),(1511,6752269527285920612497),(1512,9187239745015581425809),(1517,1999021),(1518,16376103021),(1520,130306826453197),(1524,1085462078800461854),(1528,1121523866068074649),(1529,9150638968851158327395),(1532,15772262588),(1537,1080963972637270070),(1540,136904701190297),(1543,12618090910408166268998),(1551,57128644878783260614418486),(1557,13208386729564038815799),(1559,819754099772031030),(1562,1630361895557619754),(1564,29922832695026112912244742),(1569,29922943411521552621125642),(1571,1117021362931564587),(1572,1008921229120831632),(1582,1040455772025569414),(1595,11437499272096421175334),(1606,1035914781552861214),(1607,810742502202261534),(1608,1040455773099180166),(1611,127004733890631),(1615,132506923630768),(1626,16174776493),(1629,1121528809910419486),(1630,16711852201),(1632,134156593750204),(1633,2039989),(1634,16712040629),(1638,16376045725),(1640,1630362445917470779),(1642,1062978719843827884),(1653,16174653597),(1654,9150666051479267508390),(1657,1080950778497736734),(1664,16711852216),(1665,136903225057464),(1670,810742502202212376),(1675,9187564043226314096808),(1676,1008926170479853643),(1679,1053944579600334891),(1685,8486186851288941322263),(1686,103915124400186),(1687,1504258906229702670),(1688,1117019163639873575),(1691,175929444204576),(1692,11437373169657520111647),(1695,123155906297871),(1702,111230326070596813047300186),(1706,7859141725703172726934),(1709,11143175551487534530598),(1710,1044962122311319761),(1711,11143157534889733341224),(1714,1080962878159519856),(1715,6125540270295956658545212006924322),(1719,15100780697),(1720,111829881506892948957519927),(1721,1843233),(1722,15100797073),(1723,9187500967539676381337),(1734,132506251952273),(1735,1482931),(1741,1080947480969617441),(1749,86871888371745),(1750,503637843795665278203456558679590902759458),(1751,4125801216374089959042716313193170709441216546),(1752,950361788171845811),(1756,1035914782559707169),(1765,11142887365098558701582),(1766,9150593984536695742522),(1767,981871590654828571),(1770,109416051798313061766135850),(1774,131953677172766),(1778,55616380669045303061651592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2640cf81db1a5d 0x240bc81bb074e 0x2440d7870d0dfa 0xe029800300f2) (w 0x24d431d861f0835 0x1e64e18ad480a7 0x15fc6ae8a2d14be 0x277c5dd8d168123)) (q (w 0x2662bf8b6f05be 0x26604c8b6d0835 0xe72076c58d0875 0x28c33240f38c3e) (w 0x34b411340a38d76 0x4ae1888386822f 0x1a42025c07f0095 0xcb44b9407f8756))) (q (q (w 0x4ce0b38a96825b 0x15fc029852f0131 0x17e451585528133 0x1dfc4258981074e) (w 0x1d743a5413f8f1a 0x113c4e2414784b6 0x159425180d70436 0x5462c283af1672)) (q (w 0x171431f818910fd 0x286439b8461091e 0x54e1ce8ae10c3e 0xd0a0aeca67166a) (w 0x17c42fa8609089e 0x1f41ac834482cf 0x2acc0108a85029a 0x8612d86df0256)))) (q (q (q (w 0x20a463b8a2b0aa9 0x1dfc33881f103ee 0x2f84322416d8f1a 0x17d4304844f159e) (w 0x118445941878be2 0x18fa0c4c4a70952 0x86c0e1418b8c2e 0x247c00e82628327)) (q (w 0x66e3048124832f 0x2282074c0e90f7d 0x7dc065401d803a 0x5e407a817a8197) (w 0xaea0bdc1070012 0xeb4126419d85a6 0x15bc15982a9146a 0x2a8417f8919033f))) (q (q (w 0x20f4430885d044a 0x1e343bf867110c6 0xbfc0ce82fc835b 0x1f601f822500fa) (w 0x6aa0cec1a1122d 0x243436681a700fa 0x3ee2de80fa80fb 0x4942d0860917b9)) (q (w 0x177c3a484cd099e 0x25bc21280ec8343 0x3b6422833311fa 0x69e4bc8db10e7d) (w 0x245a0dec2c70c01 0x15ac38241c3942a 0x245a0e3c78d0efe 0x181c3d941db8ee2))))) (q (q (q (q (w 0x32a0e3c1db038e 0x16cc2d741db81ee 0x7a650a8dca83cf 0x16c2d280e910d1) (w 0x7de0ff86be81d3 0xe720bcc00902f1 0x252c0ed41f98b16 0x115c06f41db8d6a)) (q (w 0x1614079863e81bf 0x2c62a080b081e7 0x7ee2938d710a61 0x14020c9c39f0325) (w 0x2044401880d19e6 0x11c0fec0031012 0x2e433d824483ff 0x16f44018dab1246))) (q (q (w 0x96c36f8aff01ba 0xc40881fd03fe 0x218428788648173 0x22246a640dd90b6) (w 0x16a42d885b307b2 0x38c09c863904aa 0x3bc49485eb03e2 0x1c6436689bd01ae)) (q (w 0x19443c687d50eba 0xc5429a825b035e 0x7fe15881790012 0x218443288670a01) (w 0x57c0b8420790b6 0x3bc11288a90eda 0x1f5406b802d02f2 0x1b3449481f1062a)))) (q (q (q (w 0xb20b8c2b10ca2 0x2e4103817103fe 0x1314077859482e3 0x2264061812307b6) (w 0x2af41d383d91376 0x1c3401681790532 0x10c40d787230dfa 0x22e446688c304b6)) (q (w 0x2e40b888a71072 0x254a05cc5350ae2 0x17a443480dd02f2 0x121c2dc40c385e6) (w 0xe041ac8a691546 0x76a06ec4b50aea 0x22fc4a3847b129a 0x1d74366877f01ba))) (q (q (w 0x1e3448388f30dbe 0xbcc061825b0ca2 0xb40bc84b5062a 0x193a06ec5990172) (w 0x1ec39e84af0972 0x1c1448080ef01ee 0x23841d38a2711be 0x226c44f88a312b2)) (q (w 0x5e418a80dd1046 0x1ad206ec2f3005a 0x1b343bf894d0196 0x20403d86510f1a) (w 0x10c4016817914ae 0x229c46688c31a62 0x166417980dd10d2 0x106c03240b98172)))))) (q (q (q (q (q (w 0x16f441b808b08d6 0x22e35a889e80cb 0x23ca065c18d0171 0x22a06ec4b5059e) (w 0xc543c680dd0efe 0x5e405c85710a4e 0x174461408b8196 0x149c06581790116)) (q (w 0x13a045c0b90ae2 0xc5414f404f929a 0x32e3fb85f88173 0x22c6b9800305e6) (w 0x5c62f282f88247 0x8e0e681cb0045 0x254c0bc8d75038d 0x1faa0e3c08b0246))) (q (q (w 0x14240e380230d0e 0x8e04589530246 0x15c429a883715c9 0x6ec04580230b7a) (w 0x1a1c14c402392a6 0x204404582f304ee 0x2b8a091c0230006 0x14d42aa88370ad2)) (q (w 0x166423e85710a4e 0x1e343bf88c30ba6 0x48c01182f31a62 0xb2435c40238116) (w 0x235a045c6410c7e 0x1fea091ca5b0402 0x2f4464741c7825e 0x3dc32f40938126)))) (q (q (q (w 0x243c17f894d03e6 0x73619c81cb844a 0x245c4878041071d 0x36b20edc81710c2) (w 0xac41ac81cb1052 0x4ac21e82d903b6 0x1aec12d86df150a 0x1e344de86510d9a)) (q (w 0x14fc29c85f08397 0x1d540b6869c83ff 0x9e41ff88d303b6 0x15a406885d90a7a) (w 0x1aec12d875d0d9e 0x4ac21e82d90ca2 0x5b612d86df150a 0x2534103c0f70a41))) (q (q (w 0x252c186808b00da 0x209c63b82ff1286 0x22c445f8865128e 0x1aec179816d1062) (w 0x1e344de86510d9a 0x8c2cc82e702db 0x994054818e8413 0x10400a81f304e6)) (q (w 0x243c63b82f905fa 0x36b20c7c225122e 0xd6463b8357043a 0x63c43088290562) (w 0x324309420b8702 0x95c6d64211826e 0x63c1c04221867e 0x29a40f38abc831f))))) (q (q (q (q (w 0x81c33341e790b6 0x253412b81ff05fe 0xc4418781e70562 0x1040f98255031e) (w 0x16641128917121e 0xc3c11040418a6a 0xac410583770622 0x10443088291152)) (q (w 0x5e401186270b32 0x251c0278c768083 0x10441888b110ca 0x96c3ae86df05e6) (w 0x194433b86cd0d76 0x1e344de81af0dfa 0x5e2020c20902f2 0x48c05f404f80ba))) (q (q (w 0x13c44f876d03a6 0x8c17983a10a4e 0x1eda020c2090082 0x58a027c7d71ade) (w 0x21743fd800f0cda 0x22c036400f902e 0xbcc21e81cb061a 0x7fc313859900bb)) (q (w 0x22e011878d137a 0x203417f866d00c1 0x7fc0458831128e 0x1424179800f0562) (w 0x26f432886cd0082 0xc3c0ed40618f1a 0x21945698a850256 0x1aec12d86df10ba)))) (q (q (q (w 0x189c02e408b8ca2 0x1763c689bd03fe 0x31dc18981a50fa1 0x22c158805d128e) (w 0x1042cc82f300c2 0x17601186510d9a 0x10602e8d730081 0x253417f80150a41)) (q (w 0x36b43338225122e 0x1c1c19f81f304ae 0x82c1bb8311061e 0x5615881ff02f2) (w 0x106011804105cd 0x155c09285691731 0x12a4253839f089e 0x194436682ff01ae))) (q (q (w 0x1b402ec78d0efe 0x35c07780e280c3 0x2784036408b82f2 0x732092c0d701ea) (w 0x17e448782d90622 0x194436686bb0ac6 0x62c0fc864082c7 0xf6434a89f68397)) (q (w 0x2d6c2de893b15c2 0x76e1798374839b 0x16fa0f3c6b510c1 0x11c02041cd839a) (w 0x8e02080231036 0x742020c369191d 0x1c02023c1bb1b1a 0x7e602381d19ade))))))) (q (q (q (q (q (q (w 0xa3c1e9803f0c71 0x31dc18b866b040a 0x3dc077835906ae 0x1f540bc829f0d9a) (w 0x201421e82b10ca2 0x1d3c40687fb0fea 0x1442103c2f31022 0x1e34188830f06b2)) (q (w 0x2334104c43d150a 0x16644a988391172 0x21415880230a92 0xd7413c8a68810b) (w 0x241c3ae82dd0aee 0x73c12d829f11e6 0x21744328dcd10b6 0xc540428009102e))) (q (q (w 0x18e4147866a8417 0x7fc0f880e30272 0x26f406b80ef18ee 0x19443c687d50d9a) (w 0x82c071c2b102f2 0x21401180e5040e 0x69407441f1862a 0x8c072820701d3)) (q (w 0x38c0f880850012 0x8c0728207062a 0x116c2fa41f1810a 0x1a84111852b07a6) (w 0x22c102866705fe 0xcfc383813904ae 0x1b3433b89bd0e52 0x1e341bb8311061e)))) (q (q (q (w 0x22e415880e30ca2 0x5e40f888691072 0x15242cc8207010a 0x1fca042c02301ca) (w 0x63404241f194fe 0x1fcc1ad8384840f 0x17a406e885a8417 0x1d12110c17910d2)) (q (w 0xc5c50d422981ee 0x1a240ab81830532 0x95c114831b07a6 0x1ca419f870703e6) (w 0x116c3048cc106aa 0x7fc2fa81fb0be2 0x1e343668677137a 0x5e42a485990ca2))) (q (q (w 0x55e2b885270562 0x39404282070442 0x3a2110c2f30046 0x8c07287fb0012) (w 0x55a074c221040e 0x81c042802301ca 0x31443e408581d2 0x31629880290586)) (q (w 0x14c42b8843d1199 0xf12074c023010a 0x1d7421b83591222 0x22e441c825b060a) (w 0x3a4188830f119a 0x16644a98869114e 0x21429885710a92 0x23a074c2f30046))))) (q (q (q (q (w 0x29e406280e903c6 0x214179802301ca 0x23cc3668170818b 0x15a454140e98ca2) (w 0x14c407489070436 0x2a0c1218ba281d3 0x2bb20abc53107aa 0x4d417487890482)) (q (w 0x317425086ca82e3 0x3fc08282fd0f26 0x29e410d817101ae 0x55c06281bb01ca) (w 0x8c04285310ae2 0x1cd40de41e385e6 0x83409a8cd501fe 0x78c67689fd041e))) (q (q (w 0x3140dd80e514f2 0x214298857102ae 0x3a20dec2f30046 0x2418a81bd096e) (w 0x3a60428023018a 0x1e4c0fb8b8908e9 0x4dc07f8105019e 0x2fc0de830d026a)) (q (w 0x3a4453829903a6 0x240dd80e514f2 0x14c42b88157018a 0x147c1798023010a) (w 0x2342042c0c50376 0x18fc320861f0ab6 0x2140a88152818b 0x187c5ed40cf8046)))) (q (q (q (w 0xe72072c939073a 0x3cc32040e9997a 0x192c38d885081e7 0x33a082c5c307ce) (w 0x8c042815d0a4e 0xd543a187d0819f 0xe746b28a191106 0x2e8c2b4858514de)) (q (w 0x16cc12d875d05e6 0x2e8c2c28ae10962 0x8c04282f3153e 0x5466618540826b) (w 0x2140ed8105026a 0x6f618680f282a7 0x8c0428865087a 0x17c43048a4283c7))) (q (q (w 0x1e344de81e30562 0x2e842f841f7810a 0x78c2e282b115c2 0x1e340fb89bd02a6) (w 0x76c08281350a4e 0x17e209ac0850046 0x187c31f8153861a 0x3352103c5c3073a)) (q (w 0x81e49c82070962 0x225444184ad01bd 0x2e8c2b485d91aca 0x83e12d875d05e6) (w 0x16cc10782b103c5 0x21466a85c3153e 0x12c4179806d0046 0x4d40428023040e)))))) (q (q (q (q (q (w 0x3a649c80e8840f 0x219421e830d0189 0x59a062c0850046 0x1e344de80c50562) (w 0x31629380850046 0x2254441890b0879 0x78c0fb81fb0a82 0x8c062806d0a4e)) (q (w 0x26f41798135040e 0x271a0b3c0850f1a 0x10f422b830d1732 0x10f20f1c86510b2) (w 0x17c444a8609174e 0x161c0f182b103f6 0x59c2e18cc50a82 0x1b4293878d137a))) (q (q (w 0x81c0428023018a 0x36ba0b3c2f3026a 0x225440f843d0256 0x15242cc82b103f6) (w 0x205c0b2886483c7 0x1d744de85eb03c6 0x152412d878d0dbe 0x1b404286270046)) (q (w 0x3140b3827105e6 0x822062c135040e 0x208c44d88a30562 0x15242cc80c510b6) (w 0x31604280230c4e 0x22464f805300f1 0x8c04280c50afe 0x366c4418d6480f3)))) (q (q (q (w 0x1d7425885b314de 0x15a42c2825b15c2 0x3165338a9f1746 0x15a42ec8827041d) (w 0x33542d98a9f1746 0xbcc12d875d02f2 0x31425880850046 0x1e4011808505e6)) (q (w 0x3cc5e48d76818b 0x4d64418009131a 0x18844418ccd12d9 0x74c60480be82cf) (w 0x78e03c8023010a 0xac42278baf0361 0x18ec30485f1138e 0x15042e28ae10b0a))) (q (q (w 0x244c6816703c6 0xdd43c689bd0a4e 0x8c03c82f3018a 0x7ec3f141e3810a) (w 0x7de0bc80230362 0x26f42f88087138d 0x171401740878f1a 0x21c304863d0a82)) (q (w 0x7dc0b381d3017e 0x149c3c689bd03c6 0x5e40118085018a 0x6f4071402f80f2) (w 0x2a7c258889c817f 0x1e4011808502ce 0x4d43b240c5805e 0x2144c680bf0d92))))) (q (q (q (q (w 0x216c03c80090046 0x7ea05fc0c5005e 0x31405f888b127a 0x5e4011802f10b6) (w 0x414043402f80f2 0x2444e1852701e6 0x14c31d89230c12 0xbc2bf8089193e)) (q (w 0x21403c800902f2 0x2bb4058402f8046 0x5742588a9f1986 0x2c1f8828080a7) (w 0x3352005ca9f1986 0x12c4029800b0b86 0x187c527839c8017 0x1904521851b0482))) (q (q (w 0x57c1b640538b0e 0x14c51f8bf903b6 0xbc661800b0a82 0x9f2029c0850046) (w 0x694186821b0c4a 0xe6c320806d149e 0xe7406785850a36 0x2f6c4da861f07ce)) (q (w 0x2140178053041a 0x21a029c2f30046 0x290c03680798c12 0xbcc005852701d2) (w 0x246011808500a6 0x161c320830d1209 0x5440488bf906aa 0x2c601180850016)))) (q (q (q (w 0x14c293808700d9 0x2442e186450c12 0x8c042800b02a2 0x24058408785e6) (w 0x1e45ed4087810e 0x21c072806d0a4e 0x8c042800b00a6 0x2afc4da400b85e6)) (q (w 0x2e01780870016 0x205c4328867028d 0x14e15c81c6805f 0x2a14095830f12b5) (w 0x28940424079887a 0x2e00582f30046 0x96c36f89c9118d 0xac400586510cee))) (q (q (w 0x1a7c1598aaa8047 0x9cc00c8085849a 0x196c18782950522 0x2b4c112856b0ade) (w 0x25f4550886310ca 0xbcc40b885d10c2 0x194435d825b0dbe 0x2c3c689bd0efe)) (q (w 0x254c0b688c8810f 0x282c1e240918016 0x261445f8077087a 0x4641aa835706b2) (w 0xac4048825f1422 0x96c3ae82f3010e 0x271a03bc6510d76 0x125c12685f505ae)))))))) (q (q (q (q (q (q (q (w 0x15bc07b80ef0522 0x21940d682250db2 0x21844be8aa110c6 0x194435d82f310ba) (w 0x2c3c689bd0efe 0x5418a818e810f 0x1aec12d86df117a 0x26f432886770d9a)) (q (w 0x5e4043800b0f1a 0x22c41d401580ee 0x26143fe81190272 0x7fc00a825f1566) (w 0x1dc0bc80870562 0x26f432886bb05e6 0x9c56c40158f1a 0x1fd402b8802804f))) (q (q (w 0x189c12d8549025e 0x14c1798015004e 0x14c097880c80a7 0x462007c00f00a7) (w 0x84027407783e6 0xc3c1ad83591b5a 0x4ac69b8a85158a 0x7fc313825b0dbe)) (q (w 0x863c689bd0562 0xd5c1ac8c43030d 0x2e940a681490c5a 0x2b0c4068ab31422) (w 0x3c1588021118a 0x1e344de86cd0a92 0x14c1798015004e 0x2c32886bb00ee)))) (q (q (q (w 0x862a4802e801f 0x1efc01081a510b5 0x544328953158a 0x86007825b0dbe) (w 0x25c2013c05f0c91 0x152469b895302ca 0x1dc12d875d0dbe 0xc141ac86510d76)) (q (w 0x2312017c38d05e6 0x7fc12d86df00f2 0x1dc3c689bd0562 0x191a027c6510d76) (w 0x16cc29080af0336 0x199c1e28223007e 0x4ac69b8291123e 0x7fc12d875d0dbe))) (q (q (w 0x1aec03b878d137a 0xd54559825f0ca2 0xac4508835906ae 0x286423b84de80a7) (w 0xf7c0d084ee80bf 0x34036805f112a 0x1fbc04681a30f5e 0x4e41aa835b00a6)) (q (w 0x13c12f8ab31422 0x1524179802f0c4e 0x6bc38c86510d76 0x254c029402f8562) (w 0xbcc452838d00a7 0x5d203cc25b0dbe 0x1b1c44a84250ee2 0xd6c3f78027143e))))) (q (q (q (q (w 0x97c508805306aa 0xbc03c8627009e 0x6bc37e80150a92 0x84158800f0016) (w 0x122c0648476801f 0x29a2010c4df0322 0x15dc306835d0b6e 0x373431b83810c6a)) (q (w 0x1b7c17988690bd2 0x217412d877b0eba 0x9e42d800b10c6 0x4e40af84bb10b1) (w 0x2f3442f402f90c6 0x9c01788831812 0x6c40e781d50f3e 0x1c6415c885b0f52))) (q (q (w 0x5e400481bb035e 0x54432851f0016 0x1aec03b800f0376 0x8743c040158ca2) (w 0xa441ab835901de 0x2acc508803f0ffa 0x1aec00e819704be 0x8a43c689bd03fe)) (q (w 0x2c32886cd0562 0x540dd851f02f2 0x3c32886bb00ee 0x69c1708442801f) (w 0x3c179801592f2 0x254c1738868804f 0x9c061403f801e 0x23ca013c00b0a66)))) (q (q (q (w 0x17a46e6829f13e2 0xfc00482f310d2 0x185431e8116809f 0x1ea40d88027009e) (w 0x107a013c03f001e 0x2a4403a84350b36 0x35cc013404f8346 0x2f745344027807e)) (q (w 0x23cc1c0860906aa 0x22140da84b5062a 0x96c3ae86df05e6 0x97c0bc86510d76) (w 0x2c016801d004e 0xfc4c288be807f 0x194435d802d003a 0x229a016c00b004e))) (q (q (w 0x1aec03b895300ae 0x1524013825b0ca2 0x270201fc38d005a 0x184466884870baa) (w 0x1a7c35087730432 0x23cc1ab83590cce 0x18dc25a83810aee 0x257c3fb87f5100a)) (q (w 0x1b7c0bc82f31006 0x177c3a4825b0ef6 0x1a7410c857c80a7 0x15e34b86990d42) (w 0xde42d083dd080d 0x3bc1a7407984be 0xf426b891f010f 0x15d424380790b6a)))))) (q (q (q (q (q (w 0x194435d890711e6 0x56c55185df0e92 0xf612d875d096a 0x15c153883503ad) (w 0x13c03d803d1136 0x88c1ad835706b2 0xa441c0891f043a 0x5e42a48077062a)) (q (w 0x1aec12d875d0dbe 0x1d240d786fd0ca2 0xf600e825f0bbe 0xf644dd8c351131) (w 0x19bc39982190b46 0x20e445c835706b2 0xe0417a845e80af 0xa64148821d00ae))) (q (q (w 0x1d2412f8053007a 0x177c36f86bb0cee 0xc013825b0ca2 0x74007802d0a92) (w 0x1f52016c00b007e 0xf61538667010e 0x1ec10e835706b2 0x1e1c51a829f0102)) (q (w 0x20c445888071586 0x2c01f8179005a 0xb9a016c2f3004e 0xb6016800f801e) (w 0x27fa01fc1930979 0x194435d83fb0346 0x1b7c452825f11b6 0xb401382f304b6)))) (q (q (q (w 0xb46b9800f0016 0x9e0d98560801f 0x2322016c4b50a99 0x254c32886bb036a) (w 0x68c3d940538016 0x1e632886bb001a 0x8410281551131 0x17e44ed831103b2)) (q (w 0x4e403c806d0452 0x2acc1aa835906ae 0x76c17980230562 0x20e446488b910d2) (w 0x254c32886cd188e 0x15c2b140238016 0x76c01185f90622 0x1d2462388c910d2))) (q (q (w 0x152400589530bbe 0x21a445381f100a6 0x25f40f3402392a6 0x14e005817901c6) (w 0x2a407b824d1469 0x15cc49482fd05ae 0x373431b822511e6 0xc5442e885b10c2)) (q (w 0x1944366825b0ef6 0x1ec10e803c80af 0x28d441488a9002e 0xd641ab8985123e) (w 0x1aec18a81790172 0x15c00e825f0ca2 0x8c00e81790012 0xf245d1403d8016))))) (q (q (q (q (w 0xbc4d98c5d076e 0x3c00582f30a5e 0x173c3c5859c805f 0x2a941ce85b30a4e) (w 0x2c35185e31322 0x2a3c48d4057801e 0x1e7c2b4802f00ae 0x1ea40d881d50c6e)) (q (w 0x240dd81db10b6 0x6bc38c801d02f2 0x177c3a4825b0ef6 0x8c01e800b001e) (w 0x334415280b6805f 0x19141aa85b31422 0x9c47440578c92 0x28d443a821b0b02))) (q (q (w 0x1d2405c83551536 0x38c00e825f0bbe 0x76c18a803d005e 0x9e0058023001e) (w 0xbe32886bb0369 0xac401ec3771421 0x186c02b407981c6 0x21e3518991073a)) (q (w 0x21c14d8a8f1175 0x250414c802f00f2 0x177c3a4802710d2 0x2240058023003a) (w 0x276a011c1db001e 0x1b7c10585f91ade 0x8c4a9886904b6 0x243a011c0231ae6)))) (q (q (q (w 0xadc2fc402784b2 0x189c00785d312fa 0x26f43bf885d102e 0x194435d80270f1a) (w 0x2c43188610046 0x2c1798533002a 0x51468b402f8046 0x1e4297898680f3)) (q (w 0xbcc01780878afe 0xbe011800f0016 0xbcc112809500c1 0x18615886510d9a) (w 0x88c4148c390261 0x5240a68ba506b2 0x22f412f8a931422 0x1b3435d862700c2))) (q (q (w 0x7fc2ef87490ca2 0x1863c689bd0562 0x89402e816300d9 0x26f415881ff05e6) (w 0x224202ec30d0f1a 0x55408480ff00be 0x76403780170372 0x238c102891f146a)) (q (w 0x284409c835506b2 0x20a43e6825f1526 0x18465d805d117a 0xc3418783130622) (w 0x2c15881ff0bf2 0x194435d80890ba6 0x3c017878d137a 0xbcc29980150046))))))) (q (q (q (q (q (q (w 0xbcc04380230016 0x5e011800f0016 0x2c179852f00f1 0xada017c00f0046) (w 0x25f44308053004e 0x174c40b885d0572 0x2c00e8627001e 0x26f43bf86510d76)) (q (w 0x17600b80230f1a 0x22455a80531975 0x1dfc32886cd001e 0x5c0bc80230f1a) (w 0xac401e805d0562 0x5c005801d00ba 0x5400b81bb0a3e 0x8c00582f30a66))) (q (q (w 0x15fc4c3802f0017 0x2e00780230016 0x1b3418c803f12c5 0x3e0d7870d0ca2) (w 0x176406883ff0cd1 0x1d6429585f10c56 0x359c33783390e66 0xc843ae86bb137a)) (q (w 0x19443c6835706b2 0x56542843d04b6 0x10f435d835700a9 0x1d9200bc651150a) (w 0x120c20340238206 0x200c218826a805f 0x34201ec12f101a 0x39c429843d1456)))) (q (q (q (w 0xfe005884f1806 0x10c40738839028d 0xf41b9803e80a7 0xf601e800b0d62) (w 0x2044435892f0ca5 0x1f741ad8a84807f 0x2c427883d0e2a 0x26c40394055807a)) (q (w 0x2024406878f150a 0x340a02ec0031022 0x296428d839d02a6 0xe2c0f4803d14ce) (w 0xf43638a15038e 0x1743c789550a6a 0xd6c09487d680bf 0x1dc0e38a85030a))) (q (q (w 0x26c44aa805f0dae 0x11cc2fc405f8f1e 0x71a02ec05f00ba 0x373c1c8405f81aa) (w 0x71c01e805f0d8e 0x153c389405d80ba 0x28543cc86c5052a 0x2a141ad87d70d8e)) (q (w 0x71c02e8809101a 0x1e3c4d889550df6 0x17602a8373007a 0xc342918d0115cd) (w 0x54026405f887a 0x1fd42a4801704be 0x2c40887fb100a 0x17402a83730006))))) (q (q (q (q (w 0x5602a80031bba 0x1b1c02f81eb0f69 0xc7c11c8295142a 0x17e21e878f12aa) (w 0x17c6d681290099 0xd6c1ac825f0672 0x2a140c2801706ae 0xf400581c700ee)) (q (w 0x26c4313805d0a92 0x1e344de878f12aa 0x5602a8373002a 0x20ac36b86c71259) (w 0x541b98651101a 0x1e6200ac03d00aa 0xfec01f40178dea 0xc404801502f2))) (q (q (w 0x285400b403d83fa 0x3234404856b007a 0xc408801502f2 0x28d4229803a802f) (w 0x15942af821b0a4e 0x2040608499073e 0x10042b487a300f6 0x1bec3868a6901a2)) (q (w 0x10b44e0875d12aa 0x29e412d878f035e 0x20143fa87fb0b32 0x5e440184b519e6) (w 0xd5c14f403b802a 0x16dc2bb8d67063a 0x2554534825f01a2 0xec0b9878f1362)))) (q (q (q (w 0x2044005880319e6 0x20143fa87fb002a 0x5e00b85490006 0xdcc00b8d730029) (w 0x37740058015020e 0x2c00a81070006 0x7c53a870a802f 0xaf42278a2e803f)) (q (w 0x1c341d380670226 0x6a01dc179035e 0x35c18582cd05c6 0x27944f4801f0076) (w 0xcb40f087650376 0x14d400581070d92 0xf6406d401b9596 0x97c2e38253057a))) (q (q (w 0x2b2c031801b02e6 0x1e3c3a682b90eca 0xcb40dd8a3903c2 0x2c00a81070d92) (w 0xd4476401b802e 0x4040648de50c1e 0x1b2419687650036 0x5c0058015020e)) (q (w 0x41c364832d12e6 0x147c00b800b002a 0x5200dc0150376 0x149c302401f86f6) (w 0x1bfa01dcc910616 0x86c14882550b86 0x4cc15e84570076 0x240dd8d55073a)))))) (q (q (q (q (q (w 0x26f43c78955065a 0x41c10f81790f1a 0x1b2400b801b0016 0xee00f80150eca) (w 0x200c28c8b550579 0x3442d984310f06 0x32442b285690bb2 0x2b2c01d80d70612)) (q (w 0x19d415c825b0eba 0x41c10f83b7035e 0x5c3be801b0016 0x5400486c9003e) (w 0xcb43b281bb02d6 0x1b2400b800b020e 0x27ac166403b802a 0x8c408580310616))) (q (q (w 0x2c08381bb000a 0x97c0db8566800b 0xedc01d81730a5e 0x1e3c4aa821f000a) (w 0x1d9400f801b0012 0x41c364832d0572 0x4b400b800b002a 0x5c00581070d92)) (q (w 0x540dd851f002a 0x6e0058630802f 0x323a00ac015002e 0x27ac33d862f179e) (w 0x1fe404e80310216 0x546b788030016 0x22ba00bc0031022 0x32d46478217064a)))) (q (q (q (w 0x5400587f9045a 0xdac020401f8006 0x1fe400b822d003e 0x5e00a800b0006) (w 0x5c00fc86b0bf1 0x79400f40178006 0x2d200bc003002e 0xc841ac84c3097e)) (q (w 0x109c2b18455063a 0x20143fa88110bf2 0x1e6450a88030866 0x7a01dc0030ff6) (w 0xc00b803b1ade 0xc2bc87fa802f 0x5e00180170fae 0x412e807b0525))) (q (q (w 0x20bc05580f90d0a 0x19442e6870d0d76 0x440bc800b035e 0x2044401809d096a) (w 0x1fd43fd800b0ff2 0xc404801702f2 0x600b81d10242 0x4008c0470d91)) (q (w 0x3242000c017002a 0x5cc297825f1582 0x14011801f8012 0x1d943fd829f061a) (w 0xc3fc8923045a 0x1582002c0150016 0x15a4297801f0462 0x141bb890701ba))))) (q (q (q (q (w 0x2c3fc87fb002a 0x20440bc8803096a 0x8ec51a40058006 0x80c1ac83571ace) (w 0x97c32886bb120e 0x1aa405683d2803f 0x2844460807b0102 0xddc19089211abe)) (q (w 0x14026825f003e 0x20440058803096a 0x5e440287f50ff6 0xc32886bb0a92) (w 0x44000801703a2 0x1aaa000c015002e 0x4c41ee8a1105a6 0x97c2fc89650b46))) (q (q (w 0x9c440589991442 0x542e98cbb0ae2 0x20143fa87fb0c4e 0x240c2ef87491012) (w 0x4bc17385350f1e 0xa2c65d40038002 0x32ec2e08b6e800b 0x4bc0008003002a)) (q (w 0x15c40cb82b88007 0x20c32886bb0a6a 0x6ec28f80150006 0x33ac65d40118006) (w 0xc00880150eca 0xc00a81f90002 0x4404c80008023 0x7e44914011802a)))) (q (q (q (w 0xe4c53d4017802a 0x1b2419681cb0316 0x41c00b80110a3e 0x2c00080030376) (w 0x29fc3ee4001802a 0xf6442189bb0007 0x213468f85a30b8e 0x1e3c3a685711302)) (q (w 0x2c41e88451096 0x41b98535002a 0x5e08481888023 0x109416f80d30709) (w 0x16c4b78983005a 0x1b7c3bd80110a92 0x214c41e884504b6 0x1ef200fc0150016))) (q (q (w 0x5c3ee875105e2 0x1b7c4c7801f001a 0x54005883d04b6 0x41b980110002) (w 0x295427b802e8023 0x1c8c21389af1492 0x96c03a84330dbe 0x211c42288530f3a)) (q (w 0x441b9800b107a 0x3e2008c0010992 0x14dc3408889014e 0x2b241c483a90822) (w 0x25bc4c18515181e 0x1c64386884700b6 0x96c39184f7035e 0x5e0058853108a))))))))) (q (q (q (q (q (q (q (q (w 0x10cc1aa89a1146d 0x343ce838500ea 0x1b7c37d87dd002e 0x210c12d878f14fe) (w 0x664005883d108a 0xdcc00880150002 0x8543ee40118002 0x20f438a875104b6)) (q (w 0x41b981a50016 0x400586310022 0x1d42198b268023 0x34084879d0952) (w 0x5e005884500b6 0x5c1d381cd027d 0x400a86870036 0x1e3c37d884b0a6a))) (q (q (w 0x213200bc00b0022 0xc7c2b889810276 0x1e3c3a680170f7a 0x6c31385d30a6a) (w 0x44238813107a 0x5e00580150022 0x30245f8836513bd 0x2b5455382eb0afe)) (q (w 0x5c2bf89ad002a 0x41b980150022 0x20f408381de8023 0x41b980110016) (w 0x57c39081148023 0x292200bc0110002 0xd5c14a84c70026 0x1d42b684330346)))) (q (q (q (w 0x214c423879d070a 0x1aec12d867d0dbe 0xd3c21140138ca2 0x12641c484590996) (w 0x16c4b783a70a2a 0x1c3427b8013001a 0x1e3c0d787230df6 0x204c41e884304b6)) (q (w 0x2c4228853108e 0x214c4228001002e 0x29fc42240178016 0x2c41e80170fba) (w 0x2c53f883c802f 0x40d281dc8037 0x7e38a87dd06b6 0x2c41e884b002e))) (q (q (w 0xb7a00bc00106e6 0x30bc4c18013084a 0x20f400a8a8f19d6 0x4405d805b10a6) (w 0x20f400180170016 0x862001c00b108a 0x103427b80ed01fa 0x4c1ef8727001a)) (q (w 0x1644268d1f035e 0x5400b85490022 0x44298847107a 0x2c0018843108a) (w 0x2c422801b0fba 0x20f400f800106e6 0x18c400083730016 0x206c001c0010016))))) (q (q (q (q (w 0x15a006c0150022 0x21343c7874d0c2a 0x20f40088003001a 0x600083730016) (w 0xd840004003866e 0x360b480008017 0x2008c3530001 0xdbc000401386ce)) (q (w 0x5e1b88000802b 0x200dc3510001 0xc4a4401f8692 0xbe5df80008047) (w 0x201dc34d0001 0xc6ad403d983e 0x1065038000807f 0x562023c00306b9))) (q (q (w 0xd2c000404d8006 0x15e372800080ab 0x202cc2c50001 0x124c000405b95e6) (w 0x17e001818080bb 0x2021c0430001 0xc22040018072 0xe001807c8073)) (q (w 0x2a405589810be9 0x2fcc461406181d6 0x1ce07080d880cf 0x12e07a804b00bd) (w 0x1f5202fca291089 0x1e3433882f9126e 0x1f040ce81a880eb 0x1f6152801080f7)))) (q (q (q (w 0x21e00080a50cbd 0xfe13986a7007d 0x1fe4112890f0256 0x1b7c2cc83471012) (w 0xb643c7895500ee 0x1d740c28a85087a 0x64043408b84b6 0x243c48b812b04aa)) (q (w 0x20243fc880b044a 0xb640c2808b068e 0x2a1421e807706aa 0x1e3c36f875d12aa) (w 0x12c4647408784b6 0x19d4415807a8117 0x22fc427880d035e 0xc3c17c407b810e))) (q (q (w 0x27c0bc40878552 0xaf40f081af0e1a 0x243b280130042 0x2366b981bb0d92) (w 0x401a80bd1bc9 0x954186808b0022 0x16640468291031e 0x255412d86df0a6a)) (q (w 0x248c3c686710f1e 0x8943b280130d92 0x60838d7303c2 0xb04346819f0aa1) (w 0x17ac15e8001003a 0x7840098021044a 0x6ec6b987650d92 0x1df408381790012)))))) (q (q (q (q (q (w 0x603d85df13aa 0x1d9436480130041 0x7600481bb1ae6 0x27b42de801f0c95) (w 0x1742010c0010a6a 0x19c15b407b8106 0x158c4a982731172 0x174c03d81f30bf2)) (q (w 0x1e344de878f1206 0x188c2d9817e80cf 0x1f612a807c80f7 0x89403d82f906aa) (w 0x2044405874f0286 0x19c41a388090ff2 0x245a010c0210f1a 0x2245f4407b8106))) (q (q (w 0x8431383470ff2 0x71408640218002 0x41a045cdb9037e 0x1ee010808b00f6) (w 0x3744018d6f12ad 0x204404b874f0f6e 0x1e34338810702f2 0x14d42758cbb1012)) (q (w 0x2344ae880a811b 0x5e4083807b1012 0xa42000c0010042 0x2a1469b8311007e) (w 0x2c22182768043 0x89451a403f8002 0x1e3c4aa829280f7 0xfc5888000811b)))) (q (q (q (w 0x98410e81608123 0x23414a87c104b2 0xb44041878f12aa 0x202445e88a91052) (w 0x32ea04ac0910002 0x1fda04bc2130106 0xa9417c809700ce 0x1ec48b82550022)) (q (w 0x2c112878d0ce2 0x24401f8001012a 0x9640308596807f 0x23414a87c104c2) (w 0x1e344de878f12aa 0x212c42382d10e76 0x24401f884d0ff2 0x22c404403f8002))) (q (q (w 0x2c6c7801080c3 0x95403d40018002 0xfc03081070002 0x461c887f88003) (w 0x2fa201fc6a50001 0x8440684eb15fe 0x1b7c4aa8671010e 0x166412d878f0f1a)) (q (w 0x202411288050fea 0x1fe201fc535007e 0xfe01f80010d4a 0x254c2fc823d0109) (w 0x1dfc61589bd0032 0x21c51a82590f1a 0xa5432886cd044a 0x266411286510d76))))) (q (q (q (q (w 0x20243fa88051016 0x4401f80010d4a 0xa52008c0010272 0x1f0432886bb05ee) (w 0x65440140198106 0xa4c3cc825907f6 0x2b144a9804f0f6e 0x15243ae86df0fea)) (q (w 0x194435d825b0022 0x203440581af0dfa 0x1e4065403f8032 0x18600880190a5e) (w 0x33cc135403f807e 0x2b143db83fb1a7e 0x2854406825b0dbe 0x64030803f00cf))) (q (q (w 0x194442380a28033 0x1cec00c87f9007f 0x1a45f440198032 0x36b2030c0190112) (w 0x26f4139802105ea 0xc4418786df0d76 0x1944542878d011a 0x20344a985f904b6)) (q (w 0x16643fa880500c2 0x4600885490032 0x46008806100cd 0x4200ccafb0705) (w 0x15c3254011868e 0x1fe439d803e8043 0x2bf455340118022 0x1e7201fc4571772)))) (q (q (q (w 0x130441f40618cda 0x19e053814f07c2 0x22c2008c0150021 0x1a629d853d0bb2) (w 0x35cc00e800d0ec9 0x116c4cb8baa803b 0x86c111804d0566 0x272c0468295008a)) (q (w 0x1c3433a80f51a7e 0x26f432886bb035e 0x1dc28f81790f1a 0x6ec26486510d76) (w 0x11600881bf0392 0x37c046813900f9 0xaf40118d3f1396 0x19d407a8d730eca))) (q (q (w 0x7240228179035e 0x42011c011020e 0x9cc023401d803a 0xe04154821d011a) (w 0x25c469f805f1a72 0x6fc0e481071ae6 0x1aec03b86cd0dce 0x96c3ae80690ca2)) (q (w 0x8e008802302f2 0x2bdc3b183fd09a9 0x18a2022c3a90dda 0x12bc4af88cb1ade) (w 0x44c2f5803f008a 0x1c644de814b029e 0x2a2c22b8ac90dfa 0x7408781af0f1a))))))) (q (q (q (q (q (q (w 0x24011808303ea 0x440bc810701ea 0x4e40bd80108047 0x8e00a80230002) (w 0x28241508a310a81 0xacc04d403f8142 0x17d424c841d0776 0x149c1cf83b70bde)) (q (w 0x115c1198ba30aca 0x26f40d7870d0dfa 0x18c10840458f1a 0x18e0dd82490142) (w 0x115c0048bb31ab9 0x1e344de80231002 0x18a03cc01102f2 0x1141068331006a))) (q (q (w 0x248c40287f50012 0x1bc40086c90eca 0x1aec3d1808100f2 0x15a40d786fd0ca2) (w 0x33cc00e817901a2 0x44401880d020e 0xac04940358046 0x2841bf82a1007e)) (q (w 0x6ec03c80350062 0x1bc36487651246 0x1bf432886bb0f46 0x740688569035e) (w 0x20344018cf30022 0xd3c3b1402b8046 0x27043e380ef0712 0x1fdc566842d096a)))) (q (q (q (w 0x1bf43bd802b1022 0x200422b81af04b6 0x5e40048107003a 0x203440287f50022) (w 0x54011880319e6 0x2004407806a803b 0x5e40048139001a 0x3400a8000801b)) (q (w 0x44000c7651006 0x16a006c01d0046 0xae31a801d8c12 0x12d401580150e9d) (w 0x96c3bd80991022 0x248c011880302f2 0x400680110eca 0x2b7a000c0110046))) (q (q (w 0x148c50a86c5084a 0x40dd89f90d8e 0x194435d81af0dfa 0x8c008825b0eba) (w 0x540e18106801b 0x4400089f90d8e 0x7e4011800d1012 0x25c2000c0110002)) (q (w 0x9dc2a4843d00a6 0x600b8000801b 0x17e44bb804f100d 0x1b9c0d786fd114a) (w 0x96c3ae86510d76 0x8e00082e68023 0x429883af18b9 0x186c2e1839d04ee))))) (q (q (q (q (w 0xae00086490c96 0x14c416180590235 0xac1aa83048063 0x9da015c6c90046) (w 0x1b24011802b0052 0x1cec0d5402b8002 0x1274387890d0096 0xc0c62e821b073e)) (q (w 0x1b4000853114f2 0x213c4a380c6806b 0x12ac08f880d1056 0x1c3a01fc6c90ea2) (w 0x7041cf849d15e2 0x1042588007045e 0xfc2988a79006a 0xac036817d096e))) (q (q (w 0x1e36480230002 0x2de42d6841b1891 0x186c2fb801f0ce6 0x1744f9864b0a82) (w 0x16f403285bf1622 0xa4018401f8002 0x6200fc001003e 0x6654c868b0dbe)) (q (w 0x12dc00c854d1021 0x1b24003801f02fa 0x7ba003c0230ea2 0x14c4047803b0c32) (w 0x4c0f640198002 0x118c2d98ae70c96 0x147c212816f0bb6 0x34dc37189b10a36)))) (q (q (q (w 0x1c00c80090002 0x16fa00fc0230ea2 0x10c2de80330042 0x8c0008619003e) (w 0x20c3e1401f800e 0x2042014c92f0043 0x84406880915b6 0x35cc07d87510052)) (q (w 0x6400f806d02fa 0x540118001000e 0x1f740a08842800f 0xa638a80bb003f) (w 0x10a00fc715003d 0x442015c001001a 0x241447b835501ae 0x401187510056))) (q (q (w 0xc60be88f68057 0x128a015c6c90056 0x21d41d78b2f0bee 0x34ac455403580b6) (w 0xb54126403b8042 0x8dc48285d100ea 0x1f243e687cf1a1a 0x23dc07580e101e2)) (q (w 0x10401d80430112 0x4003802b0a66 0x1b2401187510106 0x210c03987c0800f) (w 0x1c3de88450176 0xc436480010106 0x9fc40140078d92 0x1e00387b70ff2)))))) (q (q (q (q (q (w 0x4014817711ed 0xae00083068053 0x35cc0188029000d 0xac4064029800e) (w 0x1fe43db8313087a 0x1400788108057 0x3c4408808801f 0x20340028811125e)) (q (w 0x4015806d087a 0x35cc3fc87b70626 0x5c00a80070052 0x15c2e289d6800b) (w 0x41008a9511ae 0x1e00083a1000a 0x8418a8d311345 0x1c006400f81ea))) (q (q (w 0x63400a80070766 0x86066806c801b 0x16f4019829d1351 0x6400283fb0002) (w 0x213c21a85fa8053 0x3c429884b0f3a 0xbc00c8029142a 0x41fd861900da)) (q (w 0x3e003800d000a 0x8400086ad04ed 0x34000800f011e 0x34007801f000e) (w 0x3e18a8d30801b 0x5400680070195 0x140008122800f 0x9401b8048801b)))) (q (q (q (w 0x429880051506 0x5c405981368033 0x227400c822f0482 0x14c40ab84b10082) (w 0x248c00481bb000a 0x27bc00989a1001a 0x223a004c001000e 0xc5400481e111c2)) (q (w 0x257c0bc81070392 0x4c4d089b7001a 0x2972004c00713de 0x200c40487f7096a) (w 0x26844db800914f2 0x27bc009800d12be 0x1c0bc81070002 0x1c0dd80150a3e))) (q (q (w 0x260098226800f 0x36036873b0279 0x96c3ae80690251 0x663c7895500ee) (w 0x4235801b09bd 0x1542c787e08037 0x4235801b0e72 0x195200dc0190042)) (q (w 0xf7c2ff87170a16 0x20e446488990106 0x7e06b89531172 0x34fc68c8b630845) (w 0x23dc06b801f1142 0x1c011878f0df6 0x49a00dc0210036 0x17416f8c2f0016))))) (q (q (q (q (w 0xb4336842512ee 0x405d806d1306 0x211442388130032 0x2e00d802310a6) (w 0x1f7400988fb0069 0x4002873b07ee 0x4e4218007109a 0x10944bb82df024d)) (q (w 0x260c016866d007a 0x210c009806d01da 0x211c42288530016 0x8c000801b1026) (w 0x258454c400b8032 0x4c00789b88027 0x408e82a50106 0x409280070a66))) (q (q (w 0x3e010800b0046 0x1cec40e86bd0721 0x2ec036800b1096 0x230a007c00f0002) (w 0x8dc01c4013862a 0x227401389291392 0x228444f8959114e 0x22400f889b1046)) (q (w 0x1b7c47b827701d6 0x25543c6867104b6 0x14cc00080410f1e 0x17e400180128033) (w 0x194400c806d01ea 0x8c00580070002 0x1fc0334003801e 0x1cec0d487c107be)))) (q (q (q (w 0x1e3c37d88471026 0x212c421884d0922 0x212c0d78675001a 0xc422884d1086) (w 0x32c007800b000e 0x22001c0150046 0x2600189ef0002 0xf8c0288c970d21)) (q (w 0x1bec4e580ad009a 0x86c11189590f1e 0xc54411805f1a72 0x60c0b984c90392) (w 0x3d4004895f13de 0x6bc33a878d0ce2 0xc0bc8107000e 0x9e412c8dd48017))) (q (q (w 0x1b7c1c082d5008e 0x874411889b04b6 0x72418a805f1a72 0x257c4f7818302e6) (w 0x19c42ef87490012 0x5e408380070f1a 0x23ca005c00b0006 0x12d43fb89ef003a)) (q (w 0x244af800b1006 0xe00a800302f2 0x26409884700c1 0x1c00083070021) (w 0xc011800507f6 0x1c44bb85f88003 0x403680f50f82 0xc011800507f6)))))))) (q (w 0xc00283fb0012 0x401180ca8003 0x5c00a80031ae6 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  intro h23 h24 h32 h39 h55 h59 h61 h95 h96 h97 h108 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3971,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z890 18),(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z4118,(R u39 (R u23 Z319 23) 39),(R u39 (R u23 Z319 23) 39)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3422⟩,⟨Z541,(R u95 Z1368 95),(R u63 Z2398 63),Z3704⟩,⟨Z670,(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2679,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,(R (R u39 Z1983 39) u55 55),(R u126 Z3004 126)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R (R Z1232 u87 87) u96 96),Z2211,Z3493⟩,⟨Z565,(R u32 Z1412 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3756⟩,⟨Z735,(R u39 Z1751 39),(R (R Z2724 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4039,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),Z2054,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,Z2236,Z3561⟩,⟨Z622,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨Z781,(R u34 Z1802 34),Z2783,Z3926⟩⟩,⟨⟨⟨Z262,Z4059,Z262,Z262⟩,(R u23 Z1039 23),Z2091,Z3318⟩,⟨Z518,(R u82 Z1319 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3616⟩,⟨Z650,(R u126 Z1533 126),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨Z810,(R u39 Z1867 39),(R (R Z2906 u119 119) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3975,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),(R u98 Z1943 98),Z2965⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4122,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u82 Z1119 82),(R u98 Z2151 98),Z3445⟩,⟨Z545,(R u95 Z1384 95),Z2435,Z3719⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),Z2683,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,Z937,(R u39 Z2014 39),Z3083⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1239,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3505⟩,⟨Z594,Z1428,Z2499,Z3763⟩,⟨(R Z748 u31 31),(R u39 Z1764 39),(R (R Z2748 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4043,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1008 82),(R Z2058 u103 103),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,Z1283,Z2276,Z3577⟩,⟨Z630,(R u95 Z1475 95),Z2594,Z3803⟩,⟨(R u32 Z787 32),(R u34 Z1814 34),(R u126 Z2793 126),Z3932⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,Z1058,Z2097,Z3324⟩,⟨Z522,(R u82 Z1328 82),Z2331,Z3620⟩,⟨Z654,(R u126 Z1545 126),Z2647,Z3837⟩,⟨Z818,Z1887,(R Z2911 u128 128),Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R u82 Z909 82),(R u39 Z1959 39),(R Z2990 u62 62)⟩,⟨⟨Z380,Z4127,Z380,Z380⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2170,Z3464⟩,⟨Z551,(R u32 Z1399 32),Z2453,Z3733⟩,⟨(R Z720 u110 110),(R u34 (R Z1729 u2 2) 34),Z2693,Z3885⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,Z963,(R u39 Z2019 39),(R Z3092 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4145,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,Z2227,Z3536⟩,⟨(R Z614 u108 108),Z1440,Z2525,Z3773⟩,⟨(R u95 Z753 95),Z1781,(R (R Z2752 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4047,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1012 82),Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z506 u66 66),Z1288,Z2289,Z3591⟩,⟨Z634,(R u95 Z1485 95),Z2610,Z3809⟩,⟨(R u32 Z794 32),(R u98 Z1837 98),Z2802,Z3936⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4093,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1076,Z2109,Z3333⟩,⟨Z529,(R u82 Z1334 82),Z2342,Z3639⟩,⟨Z659,(R u127 (R u95 Z1595 95) 127),Z2655,Z3842⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3986,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R Z916 u66 66) 82),(R u39 Z1973 39),Z2995⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,Z1224,(R Z2191 u59 59),Z3471⟩,⟨Z558,Z1404,Z2460,Z3739⟩,⟨Z724,(R u98 Z1740 98),Z2700,Z3897⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4013,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),Z2028,Z3112⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1259,Z2231,Z3542⟩,⟨Z618,Z1452,(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R Z772 u111 111),(R (R Z1795 u97 97) u103 103),(R Z2778 u62 62),Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1027 23),Z2077,(R u63 Z3272 63)⟩,⟨Z513,(R u18 Z1299 18),(R Z2300 u61 61),Z3596⟩,⟨Z643,(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨Z804,Z1852,(R (R Z2881 u24 24) u55 55),Z3941⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4114,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1094 18),(R Z2115 u97 97),Z3341⟩,⟨Z533,(R (R Z1363 u31 31) u59 59),(R u63 (R u39 Z2390 39) 63),Z3683⟩,⟨Z665,(R u32 Z1619 32),Z2670,Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z2947,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3972,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z891 18),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z4119,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,(R u82 Z1113 82),(R u34 Z2128 34),Z3424⟩,⟨Z542,(R u95 Z1372 95),(R u63 (R u39 Z2399 39) 63),Z3706⟩,⟨Z671,(R u32 (R Z1629 u31 31) 32),Z2680,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z934 23),(R (R u39 Z1984 39) u55 55),(R u126 Z3010 126)⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,(R (R Z1233 u87 87) u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3495⟩,⟨Z572,(R u32 Z1413 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3758⟩,⟨Z737,(R u39 Z1752 39),(R (R Z2726 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4040,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),Z2055,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,Z2240,Z3572⟩,⟨Z626,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨Z782,(R u34 Z1810 34),(R u126 Z2787 126),Z3929⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,Z1043,Z2093,Z3319⟩,⟨Z519,(R u82 Z1322 82),(R (R Z2327 u110 110) u125 125),Z3617⟩,⟨Z651,Z1534,(R Z2643 u119 119),Z3832⟩,⟨Z812,(R u39 Z1868 39),(R (R Z2907 u119 119) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),(R u98 Z1944 98),Z2968⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R u82 Z1120 82),(R u98 Z2152 98),Z3460⟩,⟨Z546,(R Z1391 u123 123),Z2446,Z3721⟩,⟨Z705,(R u34 (R u1 Z1666 1) 34),Z2690,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,(R u39 Z2016 39),Z3086⟩,⟨⟨(R u1 Z421 1),Z4142,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1242,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨Z597,Z1429,Z2511,Z3764⟩,⟨(R Z749 u31 31),(R u39 Z1765 39),(R Z2749 u119 119),Z3912⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),(R Z2059 u103 103),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z489,Z4162,Z489,Z489⟩,Z1285,Z2281,Z3578⟩,⟨Z631,(R u95 Z1476 95),Z2597,Z3805⟩,⟨(R u32 Z789 32),(R u98 Z1826 98),(R u126 Z2794 126),Z3933⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,Z1059,Z2102,Z3325⟩,⟨Z524,(R u82 Z1329 82),Z2333,Z3632⟩,⟨Z656,(R u126 Z1546 126),Z2652,Z3839⟩,⟨Z821,Z1888,Z2912,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z910 82),(R u39 Z1962 39),(R Z2991 u62 62)⟩,⟨⟨Z382,Z4128,Z382,Z382⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2172,Z3465⟩,⟨Z554,(R u32 Z1400 32),Z2456,Z3735⟩,⟨(R Z721 u110 110),(R u98 Z1735 98),Z2696,Z3886⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,(R Z964 u87 87),(R u39 Z2020 39),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1251,Z2228,Z3538⟩,⟨(R Z615 u108 108),(R Z1441 u96 96),(R Z2537 u97 97),Z3774⟩,⟨(R u95 Z756 95),Z1782,Z2753,Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1021,Z2067,(R u63 Z3269 63)⟩,⟨(R Z509 u66 66),(R u18 Z1290 18),Z2294,Z3593⟩,⟨Z637,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨(R u32 Z796 32),(R u98 Z1838 98),Z2859,Z3937⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4095,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1081 18),(R Z2111 u97 97),Z3335⟩,⟨Z530,Z1341,(R Z2354 u62 62),Z3641⟩,⟨Z660,(R u127 (R u95 Z1598 95) 127),Z2656,Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1901 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,Z917,(R u39 Z1976 39),(R u126 Z2997 126)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,Z1227,(R Z2193 u59 59),Z3488⟩,⟨Z559,(R u32 Z1406 32),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3741⟩,⟨Z725,(R u98 Z1742 98),Z2710,Z3899⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4014,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z974 18),Z2051,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1260,Z2232,Z3543⟩,⟨Z619,Z1453,(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨Z777,Z1799,(R Z2779 u62 62),Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1032,Z2080,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z515,(R u18 Z1303 18),(R Z2302 u61 61),Z3602⟩,⟨Z645,(R u32 Z1503 32),Z2623,Z3823⟩,⟨Z805,(R u39 Z1854 39),(R (R Z2883 u24 24) u55 55),Z3942⟩⟩,⟨⟨⟨(R u39 (R u23 Z316 23) 39),Z4115,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,(R u82 Z1103 82),Z2117,Z3357⟩,⟨Z534,(R (R Z1364 u31 31) u59 59),(R u63 Z2392 63),Z3684⟩,⟨Z667,(R u32 Z1622 32),Z2671,Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z2948,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R Z2963 u125 125)⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,(R u82 Z1114 82),(R u34 Z2131 34),Z3427⟩,⟨Z543,(R u95 Z1378 95),(R u63 Z2401 63),Z3716⟩,⟨Z700,(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2681,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z935 23),Z2011,Z3015⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1235,(R (R Z2218 u108 108) u111 111),Z3496⟩,⟨Z575,Z1423,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3760⟩,⟨Z742,Z1754,Z2736,Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),Z2056,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,Z2241,Z3574⟩,⟨Z627,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),(R u126 Z2788 126),Z3930⟩⟩,⟨⟨⟨Z276,Z4061,Z276,Z276⟩,Z1048,Z2094,Z3321⟩,⟨Z520,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z652,(R u126 Z1535 126),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z814,Z1872,(R (R Z2909 u119 119) u128 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),(R u98 Z1950 98),Z2969⟩,⟨⟨(R Z377 u24 24),Z4125,(R Z377 u24 24),(R Z377 u24 24)⟩,(R u82 Z1121 82),(R u98 Z2163 98),Z3462⟩,⟨Z547,Z1394,Z2448,Z3722⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),Z2691,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,Z952,(R u39 Z2017 39),Z3088⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1245,Z2224,Z3517⟩,⟨Z612,Z1430,Z2512,Z3765⟩,⟨(R Z750 u31 31),Z1766,(R (R Z2750 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4045,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1010 82),(R Z2060 u103 103),(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,Z1286,Z2283,Z3579⟩,⟨Z632,Z1479,Z2598,Z3806⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),Z2795,Z3934⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4085,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1070 u87 87),Z2103,Z3327⟩,⟨Z525,(R u82 Z1331 82),Z2336,Z3633⟩,⟨Z657,(R Z1547 u96 96),Z2653,Z3840⟩,⟨(R Z824 u96 96),Z1898,Z2922,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z912 82),(R u39 Z1965 39),(R u126 Z2992 126)⟩,⟨⟨Z383,Z4129,Z383,Z383⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2174,Z3467⟩,⟨Z556,(R u32 Z1401 32),Z2458,Z3737⟩,⟨(R Z722 u110 110),(R u98 Z1736 98),Z2697,Z3895⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,(R Z966 u87 87),(R u39 Z2021 39),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1254,Z2229,Z3539⟩,⟨(R Z616 u108 108),(R Z1442 u96 96),(R Z2538 u97 97),Z3784⟩,⟨(R u95 Z762 95),Z1792,Z2756,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1023,Z2074,(R u63 Z3270 63)⟩,⟨(R Z510 u66 66),(R u18 Z1293 18),(R Z2297 u61 61),Z3594⟩,⟨Z638,Z1500,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u32 Z797 32),(R u98 Z1841 98),Z2871,Z3938⟩⟩,⟨⟨⟨(R u39 (R u23 Z310 23) 39),Z4097,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,(R u18 Z1082 18),(R Z2112 u97 97),Z3337⟩,⟨Z531,Z1343,(R Z2355 u62 62),Z3680⟩,⟨Z663,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2664,Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1904 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z922 23),(R (R u39 Z1979 39) u55 55),(R u126 Z2998 126)⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,(R (R Z1229 u87 87) u96 96),(R Z2195 u59 59),Z3489⟩,⟨Z562,(R u32 Z1407 32),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3742⟩,⟨Z726,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,(R u18 Z985 18),Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2233,Z3559⟩,⟨Z620,Z1455,(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨Z778,(R u34 Z1800 34),(R u126 Z2781 126),Z3923⟩⟩,⟨⟨⟨Z244,Z4057,Z244,Z244⟩,(R u23 Z1037 23),Z2083,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z516,(R u18 Z1306 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3613⟩,⟨Z646,(R Z1525 u62 62),Z2630,Z3826⟩,⟨Z807,(R u39 Z1855 39),(R (R Z2884 u24 24) u55 55),Z3944⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4116,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1107 82),(R u34 Z2119 34),Z3392⟩,⟨Z536,(R (R Z1366 u31 31) u59 59),(R u63 Z2394 63),Z3686⟩,⟨Z668,(R u32 Z1625 32),Z2673,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z2958,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z331,Z4121,Z331,Z331⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3428⟩,⟨Z544,(R u95 Z1379 95),(R u63 (R u39 Z2402 39) 63),Z3718⟩,⟨Z702,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2682,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z936 23),(R u39 Z2013 39),Z3071⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1236,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3498⟩,⟨Z593,Z1424,Z2488,Z3762⟩,⟨(R Z747 u31 31),(R u39 Z1763 39),(R (R Z2747 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),Z2057,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,Z1282,Z2242,Z3575⟩,⟨Z628,(R u95 Z1474 95),(R u98 (R u82 Z2587 82) 98),Z3801⟩,⟨(R u32 Z785 32),(R u34 Z1813 34),Z2789,Z3931⟩⟩,⟨⟨⟨Z281,Z4062,Z281,Z281⟩,Z1057,Z2096,Z3323⟩,⟨Z521,(R u82 Z1325 82),Z2330,Z3619⟩,⟨Z653,(R u126 Z1536 126),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z816,Z1886,(R (R Z2910 u119 119) u128 128),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3978,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z907 82),(R Z1955 u110 110),Z2975⟩,⟨⟨(R Z378 u24 24),Z4126,(R Z378 u24 24),(R Z378 u24 24)⟩,(R u23 Z1141 23),(R (R Z2166 u108 108) u110 110),Z3463⟩,⟨Z548,(R u32 Z1395 32),Z2450,Z3724⟩,⟨(R Z719 u110 110),(R u34 (R u1 Z1669 1) 34),Z2692,Z3884⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4008,(R Z165 u2 2),(R Z165 u2 2)⟩,Z953,(R u39 Z2018 39),Z3091⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,Z2226,Z3524⟩,⟨(R Z613 u108 108),Z1436,Z2513,Z3771⟩,⟨Z751,Z1780,(R Z2751 u125 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1011 82),Z2064,(R u63 Z3235 63)⟩,⟨⟨Z498,Z4165,Z498,Z498⟩,Z1287,Z2285,Z3589⟩,⟨Z633,(R u95 Z1484 95),Z2604,Z3808⟩,⟨(R u32 Z793 32),(R u98 Z1829 98),(R u126 Z2799 126),Z3935⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,(R Z1071 u87 87),Z2106,Z3328⟩,⟨Z528,(R u82 Z1332 82),Z2338,Z3635⟩,⟨Z658,(R u127 (R u95 Z1592 95) 127),Z2654,Z3841⟩,⟨Z830,(R (R Z1899 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3985,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z914 82),(R u39 Z1971 39),Z2994⟩,⟨⟨Z392,Z4130,Z392,Z392⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2185,Z3469⟩,⟨Z557,Z1403,Z2459,Z3738⟩,⟨(R Z723 u110 110),(R u98 Z1739 98),Z2699,Z3896⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,Z970,Z2025,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1256,Z2230,Z3540⟩,⟨(R Z617 u108 108),Z1447,(R Z2539 u97 97),Z3786⟩,⟨(R u95 Z767 95),(R (R Z1794 u97 97) u103 103),Z2757,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1025 23),Z2076,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z512,(R u18 Z1297 18),(R Z2299 u61 61),Z3595⟩,⟨Z640,(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨Z799,(R Z1850 u108 108),(R Z2880 u55 55),Z3940⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4099,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u18 Z1083 18),(R Z2114 u97 97),Z3339⟩,⟨Z532,Z1349,(R u63 Z2385 63),Z3682⟩,⟨Z664,(R u32 Z1618 32),Z2665,Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z2946,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z924 23),(R (R u39 Z1982 39) u55 55),(R u126 Z3003 126)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R (R Z1230 u87 87) u96 96),(R Z2196 u59 59),Z3491⟩,⟨Z564,(R u32 Z1411 32),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3745⟩,⟨Z729,Z1746,(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4036,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),Z2053,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2235,Z3560⟩,⟨Z621,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),Z2782,Z3924⟩⟩,⟨⟨⟨Z249,Z4058,Z249,Z249⟩,(R u23 Z1038 23),Z2086,Z3317⟩,⟨Z517,(R u82 Z1316 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3614⟩,⟨Z648,Z1532,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨Z808,(R u39 Z1866 39),Z2897,Z3945⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4117,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1108 82),(R u34 Z2122 34),Z3399⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),(R u63 (R u39 Z2396 39) 63),Z3688⟩,⟨Z669,(R u32 (R (R Z1627 u24 24) u31 31) 32),Z2678,Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
