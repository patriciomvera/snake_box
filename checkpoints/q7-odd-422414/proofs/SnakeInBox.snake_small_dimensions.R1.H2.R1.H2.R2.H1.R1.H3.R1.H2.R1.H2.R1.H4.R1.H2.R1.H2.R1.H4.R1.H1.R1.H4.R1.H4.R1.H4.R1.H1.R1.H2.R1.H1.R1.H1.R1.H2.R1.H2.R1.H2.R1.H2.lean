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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 1035920284480454790) (lf 7852499029) (lf 3473723)) (node (lf 79174434898054) (lf 12685090997) (lf 53332287299617) (lf 3391859)) (node (lf 118209782145171) (lf 12685107357) (lf 129758144512170) (lf 10469810204)) (node (lf 18144022454287) (lf 128656552321162) (lf 16376496316) (lf 133053390143546))) (node (node (lf 13355786375) (lf 129204227498123) (lf 14430027926) (lf 3408207)) (node (lf 5570256915) (lf 12416639143) (lf 133606435250403) (lf 3359103)) (node (lf 17044376608787) (lf 811075) (lf 16175169744) (lf 15369224222)) (node (lf 53328528793629) (lf 5436432455) (lf 3326211) (lf 136353804124246))) (node (node (lf 1812062219) (lf 32439284441139) (lf 51133398278171) (lf 3473755)) (node (lf 99516339658901) (lf 101717107875993) (lf 1612345848116297798) (lf 15033565280)) (node (lf 87421711769739) (lf 118210990497927) (lf 134156727763122) (lf 1335397)) (node (lf 123705863905425) (lf 132505178546321) (lf 3522845) (lf 15435874405))) (node (node (lf 95117487743115) (lf 133603213598867) (lf 53332555702301) (lf 3457383)) (node (lf 47830836371463) (lf 12685107379) (lf 132506789404841) (lf 123155503644696)) (node (lf 8043618172539944263818) (lf 14027399305) (lf 9150688575524852891828) (lf 12214640694)) (node (lf 1417385) (lf 118211795902611) (lf 3457327) (lf 136355146301546)))) (node (node (node (lf 1335431) (lf 12416524425) (lf 134154714497172) (lf 3350935)) (node (lf 114908697043081) (lf 16443220149) (lf 106390194929471083827036192) (lf 3539315)) (node (lf 6715326495144419672198) (lf 1532087) (lf 200118431940684) (lf 16107405340)) (node (lf 10551960966121102983182) (lf 7315497035) (lf 1056863) (lf 15704342595))) (node (node (lf 11208417415) (lf 12684992683) (lf 53332287348809) (lf 3539279)) (node (lf 14161191059) (lf 828762948696850582) (lf 827491) (lf 3473791)) (node (lf 32437539397651) (lf 1679561) (lf 64329148424243) (lf 133051511095326)) (node (lf 6509830173) (lf 1504253957957566534) (lf 3514795) (lf 126458467762266))) (node (node (lf 5033385995) (lf 32439284424723) (lf 12765570287955625000986) (lf 3293533)) (node (lf 954862087519248530) (lf 136901614182553) (lf 128108608643271) (lf 1966224)) (node (lf 102814874558603) (lf 126457260597382) (lf 66528306159701) (lf 15704809578)) (node (lf 319523) (lf 1080978823225868432) (lf 3473695) (lf 1966181))) (node (node (lf 112710479126669) (lf 8929061900174174208146) (lf 794719) (lf 3309929)) (node (lf 84023517438318590189256710) (lf 12550824107) (lf 136905372803241) (lf 128653061865496)) (node (lf 85837127663781805736280076) (lf 6107537483) (lf 66527500640313) (lf 16107618358)) (node (lf 1876141) (lf 120410953375891) (lf 3309875) (lf 1876141)))) (node (node (node (lf 89070240874630) (lf 1400875) (lf 47834326425623) (lf 3522881)) (node (lf 936836693155233928) (lf 31339772796967) (lf 15101198496) (lf 3342709)) (node (lf 48932092846101) (lf 499769) (lf 15906726061) (lf 10940039198)) (node (lf 10805829787) (lf 7315628109) (lf 1056865) (lf 119861129461846))) (node (node (lf 92918464454791) (lf 15906218125) (lf 66526426882073) (lf 3408215)) (node (lf 12013756563) (lf 8120639543) (lf 1876195) (lf 10470162460)) (node (lf 32437673615371) (lf 1630279) (lf 1666395641519685682) (lf 12482723875)) (node (lf 88521357631633) (lf 1712209) (lf 3277077) (lf 136354072559706))) (node (node (lf 10403045515) (lf 92484965266054652776169490) (lf 14698561690) (lf 3490145)) (node (lf 17044108140551) (lf 33539064487979) (lf 127558852591782) (lf 86871619387416)) (node (lf 120407194820755) (lf 7047028807) (lf 16712114419) (lf 16241680498)) (node (lf 1368227) (lf 63227623530515) (lf 3178789) (lf 16643981413))) (node (node (lf 2080497675) (lf 4094074931) (lf 6376087583) (lf 3457387)) (node (lf 118207768879251) (lf 4094124085) (lf 9150666052578913616040) (lf 86871887822876)) (node (lf 103914386186381) (lf 58829979607051) (lf 13872528070709319761976) (lf 117660227125306)) (node (lf 3691307015) (lf 981902380739747986) (lf 3424567) (lf 3691307015)))) (node (node (node (lf 4764852231) (lf 58827831861259) (lf 12617996332616565440534) (lf 3227973)) (node (lf 1812127763) (lf 1396146674501828630) (lf 63229100089443) (lf 3449251)) (node (lf 828750302635278484) (lf 1441222253529727008) (lf 8855504637150434525356) (lf 117658348077086)) (node (lf 720663361889681550) (lf 15906513101) (lf 3227907) (lf 126458199326806))) (node (node (lf 110512261177481) (lf 319503) (lf 53332287234073) (lf 3539287)) (node (lf 46732801187861) (lf 8120639513) (lf 1892455) (lf 12214992950)) (node (lf 50031738707979) (lf 6912925767) (lf 134706483585203) (lf 14630469667)) (node (lf 123705863954577) (lf 123709085556881) (lf 3293463) (lf 128657893703776))) (node (node (lf 13624500363) (lf 102816485367955) (lf 53332555817045) (lf 3309923)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 1621353597059760200) (lf 102264782405656)) (node (lf 120409073868947) (lf 14027399367) (lf 16443662517) (lf 12214362166)) (node (lf 160535408967714) (lf 63228026183699) (lf 3326245) (lf 133056342933606))) (node (node (lf 122887) (lf 7852236853) (lf 1843297) (lf 3244397)) (node (lf 100615582834823) (lf 103916399665309) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 846764701413228684) (lf 129206375243915) (lf 16712106168) (lf 15369453626)) (node (lf 127005875314855) (lf 5973385299) (lf 3211577) (lf 127005875314855))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416524455) (lf 16443416787) (lf 3506491)) (node (lf 86871016292486) (lf 12416622741) (lf 106390194929471084095537232) (lf 3424627)) (node (lf 118208171532423) (lf 12685058205) (lf 129758144315562) (lf 15369207836)) (node (lf 18144022421519) (lf 128657491845258) (lf 1999036) (lf 136351925076026))) (node (node (lf 10134610055) (lf 837764100167843978) (lf 118211594469526) (lf 3440975)) (node (lf 5570453523) (lf 12282388647) (lf 1053968771944571042) (lf 3383707)) (node (lf 17044376608779) (lf 827469) (lf 16175136976) (lf 126454441230366)) (node (lf 2214846489) (lf 5436432399) (lf 3350935) (lf 123159932829786))) (node (node (lf 2885804043) (lf 63225610018867) (lf 51133398212635) (lf 3490139)) (node (lf 117108525703317) (lf 136901614297257) (lf 1612345848116297766) (lf 1179749)) (node (lf 120407194837147) (lf 127007083520135) (lf 1099011914909499570) (lf 15435874339)) (node (lf 725166411895472272) (lf 132506252353681) (lf 3359007) (lf 15436914790))) (node (node (lf 112709673787531) (lf 6863008549520194945170) (lf 12839352759550854397980) (lf 3539303)) (node (lf 47832447049751) (lf 12685107371) (lf 136904835915977) (lf 10201374744)) (node (lf 8043618172539877081226) (lf 15638012041) (lf 2039929) (lf 15369420854)) (node (lf 1482921) (lf 133605361361107) (lf 3522863) (lf 16242311282)))) (node (node (node (lf 1204363) (lf 15637881001) (lf 1761367) (lf 3375425)) (node (lf 720655664502898824) (lf 16443154581) (lf 1843408) (lf 3178869)) (node (lf 7896026202252887867526) (lf 1532063) (lf 16175177963) (lf 133051376877596)) (node (lf 10551960966121102950414) (lf 6241787981) (lf 25636634718) (lf 1966147))) (node (node (lf 13355901063) (lf 15906218155) (lf 66526963769431) (lf 3277139)) (node (lf 10403111059) (lf 1515577) (lf 860261) (lf 3506559)) (node (lf 50031738724379) (lf 1745097) (lf 63228563054643) (lf 136350046027806)) (node (lf 6509830169) (lf 1504253957957566478) (lf 3547567) (lf 128657491050586))) (node (node (lf 9597722763) (lf 63225878470707) (lf 12765570287955624935450) (lf 3318163)) (node (lf 1237015) (lf 833265998702641304) (lf 128108608413863) (lf 16241524850)) (node (lf 120407060603019) (lf 1646665) (lf 66528306159669) (lf 1966115)) (node (lf 352291) (lf 1728595) (lf 3490079) (lf 1966309))) (node (node (lf 918828891648401546) (lf 8929061901273685835922) (lf 6510338079) (lf 3342697)) (node (lf 84023517546404981246148614) (lf 12550824091) (lf 132506789159081) (lf 16107372568)) (node (lf 85837127663781805736230924) (lf 7181279307) (lf 13872528070710125199448) (lf 133053121708086)) (node (lf 1876149) (lf 133605092909203) (lf 3326259) (lf 1876149)))) (node (node (node (lf 1105927) (lf 3959775243) (lf 12617996333166656897094) (lf 3547567)) (node (lf 936836693155217544) (lf 31339772796951) (lf 15101198496) (lf 3252619)) (node (lf 84122774184073) (lf 4094107681) (lf 16175177933) (lf 100066161770526)) (node (lf 10805829783) (lf 14027432139) (lf 3162371) (lf 123159664394326))) (node (node (lf 92919001325703) (lf 1062952877763674252) (lf 66526963769429) (lf 3424599)) (node (lf 14161240211) (lf 66524279136281) (lf 1908965) (lf 10604380190)) (node (lf 50029859659787) (lf 5839069255) (lf 1666395090623021106) (lf 12483584058)) (node (lf 123705863954589) (lf 6510223437) (lf 3162391) (lf 15033213024))) (node (node (lf 13624270987) (lf 92487031301390908245950482) (lf 14698496154) (lf 3514795)) (node (lf 30238650343447) (lf 33539064487963) (lf 127008761233574) (lf 10200834072)) (node (lf 102815008776331) (lf 5973352521) (lf 136905641320661) (lf 16643981347)) (node (lf 1400995) (lf 63228026216531) (lf 3195173) (lf 16644874360))) (node (node (lf 122891) (lf 7852171315) (lf 778327) (lf 3506539)) (node (lf 87421443301511) (lf 4094124061) (lf 1925227) (lf 10469269532)) (node (lf 6936696433977169445004) (lf 99740291233316286277107722) (lf 136905641238713) (lf 119859250413626)) (node (lf 6912663591) (lf 1089988771796639890) (lf 3473719) (lf 6912663591)))) (node (node (node (lf 2617434119) (lf 10994736881380117200906) (lf 118211661586583) (lf 3293509)) (node (lf 3422740499) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 828750302635278472) (lf 581699) (lf 132507057856721) (lf 119857371365406)) (node (lf 1318945) (lf 14027432077) (lf 3260675) (lf 128657222615126))) (node (node (lf 900812294115631238) (lf 2886000655) (lf 66526963769369) (lf 3359067)) (node (lf 10182981059645284720658) (lf 11511308765289750364184) (lf 57731273482311) (lf 12483428410)) (node (lf 85232590831888008332066826) (lf 5839052807) (lf 133605898215603) (lf 14631067738)) (node (lf 88521223381137) (lf 132505178579089) (lf 3244315) (lf 16107962464))) (node (node (lf 7453250302387237781643) (lf 133603213615283) (lf 53332555817037) (lf 3342691)) (node (lf 47830836371475) (lf 1414163272303001626) (lf 1621361843598295112) (lf 10201096216)) (node (lf 120409073868939) (lf 15638012103) (lf 16712114389) (lf 117659958689846)) (node (lf 1384611) (lf 102157552558725185994768402) (lf 3211559) (lf 136354877866086))) (node (node (lf 253967) (lf 12416622771) (lf 53332555800657) (lf 3342701)) (node (lf 118207768879239) (lf 12685107381) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 846763051944411276) (lf 129207314768011) (lf 16712007864) (lf 126456320278586)) (node (lf 127004935774343) (lf 7852433491) (lf 3359035) (lf 127004935774343))))) (node (node (node (node (lf 1138823) (lf 11342766217) (lf 14295916693) (lf 3522875)) (node (lf 79724190736521) (lf 16443187381) (lf 106390194929471084095537184) (lf 3473779)) (node (lf 118209782210711) (lf 12684992669) (lf 129207784521898) (lf 126454307012636)) (node (lf 17044242358287) (lf 5436448843) (lf 1933500) (lf 14362001475))) (node (node (lf 11208351879) (lf 1053944578930204834) (lf 53332287348821) (lf 3457359)) (node (lf 10403094675) (lf 12282388631) (lf 1089997568963535010) (lf 3408255)) (node (lf 32437673631771) (lf 827477) (lf 132506990739664) (lf 128653464518686)) (node (lf 6509830175) (lf 5436399631) (lf 3449251) (lf 14630559834))) (node (node (lf 5033287691) (lf 63225878454323) (lf 50033349713947) (lf 3539291)) (node (lf 810733705035423890) (lf 136901614297241) (lf 1612345848116068390) (lf 15436218470)) (node (lf 102814874558611) (lf 127008023044231) (lf 133605831098546) (lf 15436374118)) (node (lf 1008894837821505688) (lf 1080987069898653896) (lf 3408159) (lf 15704342629))) (node (node (lf 112711552835723) (lf 8929061901273753084066) (lf 6510338139) (lf 3178857)) (node (lf 47832446984199) (lf 12685107355) (lf 136904835915945) (lf 15369175064)) (node (lf 1286173) (lf 1044949476249747592) (lf 70926621122649) (lf 126456051843126)) (node (lf 1876137) (lf 120410819158163) (lf 3162419) (lf 16644964472)))) (node (node (node (lf 1335435) (lf 15637749897) (lf 48934106587159) (lf 3440961)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 15101198496) (lf 3277173)) (node (lf 7896026205551422750854) (lf 1499295) (lf 132507057873101) (lf 136349911810076)) (node (lf 10551960965571011592206) (lf 7315529805) (lf 8658034785) (lf 16241279043))) (node (node (lf 13356032135) (lf 12684992653) (lf 53332287348761) (lf 3293523)) (node (lf 12013723795) (lf 3825655861) (lf 893029) (lf 3539327)) (node (lf 32437673615379) (lf 1745101) (lf 1666395641519816786) (lf 12214255651)) (node (lf 10625756950164884652056) (lf 1504253957957533710) (lf 3383707) (lf 16107913306))) (node (node (lf 10403029131) (lf 63225610002451) (lf 12765570287405265141786) (lf 3375457)) (node (lf 17044108140563) (lf 1116994424628740264) (lf 127558852821190) (lf 16644178040)) (node (lf 120409073885339) (lf 5436416071) (lf 13724904574675183108148) (lf 1966243)) (node (lf 417827) (lf 50033618231379) (lf 3522847) (lf 16241279077))) (node (node (lf 1171471) (lf 1482805) (lf 6376087639) (lf 3391851)) (node (lf 87421443301523) (lf 846779546229620890) (lf 8855486620552901755048) (lf 133051108442136)) (node (lf 86322065875085) (lf 7181393995) (lf 13872528070710125199416) (lf 136351656640566)) (node (lf 1026919682631073954) (lf 133605361344659) (lf 3359031) (lf 1026919682631073954)))) (node (node (node (lf 1543626759) (lf 7181131819) (lf 12617996333166656897046) (lf 3178821)) (node (lf 1204243) (lf 31339772698647) (lf 15101198496) (lf 3375481)) (node (lf 6789122479188201341064) (lf 499745) (lf 16175177901) (lf 102265185058846)) (node (lf 10671579287) (lf 15906480331) (lf 3187075) (lf 14362124374))) (node (node (lf 92919001391241) (lf 352295) (lf 53332287332377) (lf 3473751)) (node (lf 14161436819) (lf 3825639449) (lf 1941733) (lf 1179683)) (node (lf 50031738740763) (lf 6912811079) (lf 134706483716307) (lf 14362001443)) (node (lf 88521357598865) (lf 6510223433) (lf 3211543) (lf 15369764960))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 120410617757850) (lf 3539297)) (node (lf 47830836387863) (lf 33539064422427) (lf 1908841) (lf 10939990040)) (node (lf 120407194820747) (lf 7047094345) (lf 136905641320629) (lf 16644333688)) (node (lf 1466531) (lf 50033618214931) (lf 3260709) (lf 128658296356966))) (node (node (lf 2080497671) (lf 3825639445) (lf 6376054815) (lf 3539307)) (node (lf 100615985504407) (lf 4094074909) (lf 1630362445917470794) (lf 10940022812)) (node (lf 720662262378037388) (lf 129207314784459) (lf 16712106216) (lf 123157785346106)) (node (lf 6912532487) (lf 1089990970819895442) (lf 3506487) (lf 6912532487)))) (node (node (node (lf 4764917767) (lf 102815948431499) (lf 14430126278) (lf 3342661)) (node (lf 5570224147) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 828750302635262088) (lf 614467) (lf 132506990739664) (lf 123155906297886)) (node (lf 18144022470681) (lf 15906480269) (lf 3285391) (lf 16107880534))) (node (node (lf 900812294652502150) (lf 166029074677774) (lf 1794139) (lf 3391835)) (node (lf 86321931657363) (lf 101717107974297) (lf 57731273482279) (lf 14362476630)) (node (lf 85232590957988797898440714) (lf 6912794631) (lf 134156727894226) (lf 15033172003)) (node (lf 123705863938201) (lf 132506252353737) (lf 3375389) (lf 133055940280416))) (node (node (lf 147339658502154) (lf 133603213631667) (lf 53332555816989) (lf 3408231)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 136905372803303) (lf 117657945423896)) (node (lf 6862900449933387776138) (lf 13490512009) (lf 16712114357) (lf 119858981978166)) (node (lf 1417379) (lf 120410953392339) (lf 3309867) (lf 16108044394))) (node (node (lf 87420906365067) (lf 12685058227) (lf 53332555800609) (lf 3285391)) (node (lf 118209782161559) (lf 103916399599773) (lf 130307900137643) (lf 119857237147676)) (node (lf 846764701413179532) (lf 128657491853515) (lf 136905574121656) (lf 128655343566906)) (node (lf 127005875298439) (lf 7852466261) (lf 3391803) (lf 127005875298439))))) (node (node (node (node (lf 1204359) (lf 15637749927) (lf 16443416725) (lf 3277117)) (node (lf 114908697059469) (lf 12685058197) (lf 106390194929471084095471648) (lf 3506547)) (node (lf 118209782145159) (lf 851282596235411612) (lf 1941613) (lf 128653330300956)) (node (lf 10551960966121102983190) (lf 6241755211) (lf 16376496316) (lf 15435874371))) (node (node (lf 13355835527) (lf 1053936882281627786) (lf 66526426882133) (lf 3490127)) (node (lf 12013707411) (lf 12282290327) (lf 1089999767986790562) (lf 3441023)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 1990771) (lf 16107421726)) (node (lf 2214830105) (lf 5033746447) (lf 3482023) (lf 15369715802))) (node (node (lf 2885902347) (lf 63225475784723) (lf 12765570287955625001034) (lf 3244381)) (node (lf 954862087250813074) (lf 136901614280857) (lf 1612345298024710182) (lf 15704653930)) (node (lf 120407060603027) (lf 117661167575174) (lf 2007157) (lf 15704342563)) (node (lf 1335331) (lf 1008921229187940496) (lf 3440927) (lf 15705350250))) (node (node (lf 95118293082253) (lf 8929043885775664726162) (lf 6510338135) (lf 3211625)) (node (lf 84022336846697872777953286) (lf 103916399648923) (lf 136905372803273) (lf 126454038577176)) (node (lf 85837127663781805736280084) (lf 1663051) (lf 70926621024345) (lf 128655075131446)) (node (lf 1482925) (lf 133605361377491) (lf 3277107) (lf 136355683172466)))) (node (node (node (lf 1335443) (lf 1044936279962468488) (lf 48934106488855) (lf 3506497)) (node (lf 936836693155233932) (lf 1499191) (lf 1843360) (lf 3309941)) (node (lf 1253401) (lf 12483739806) (lf 15906726093) (lf 10603487262)) (node (lf 88521357615255) (lf 5436448781) (lf 1056889) (lf 16643981379))) (node (node (lf 84122371432583) (lf 15906349229) (lf 66526426882121) (lf 3359063)) (node (lf 14161207443) (lf 3825655833) (lf 958565) (lf 10201727000)) (node (lf 50029859659795) (lf 125358554317000) (lf 1666395641519816754) (lf 12215148598)) (node (lf 88521357631641) (lf 1504253957554880526) (lf 3178765) (lf 133055537627226))) (node (node (lf 13624254603) (lf 63225878437907) (lf 14698561738) (lf 3440993)) (node (lf 30238247673875) (lf 1531963) (lf 127558852821158) (lf 85772107743256)) (node (lf 102815008776339) (lf 5973286983) (lf 13724918087123332661300) (lf 16241279011)) (node (lf 811043) (lf 63227757764691) (lf 3293473) (lf 16242221170))) (node (node (lf 2080497675) (lf 3825639475) (lf 778331) (lf 3441003)) (node (lf 100615582834835) (lf 1548349) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 103914386186389) (lf 6107521035) (lf 13872528070710125068344) (lf 12482797626)) (node (lf 1368103) (lf 1089990970954121427) (lf 3408183) (lf 1368103)))) (node (node (node (lf 2617368583) (lf 7181000715) (lf 12617996333166656798742) (lf 3195205)) (node (lf 5570207763) (lf 1396146674501828646) (lf 1859683) (lf 3424633)) (node (lf 720660063086346376) (lf 466977) (lf 132507057627309) (lf 10603749406)) (node (lf 10671546511) (lf 13758980237) (lf 3195139) (lf 15369683030))) (node (node (lf 110511187435657) (lf 352271) (lf 66526963769417) (lf 3490135)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 2007269) (lf 1335440)) (node (lf 50031738707987) (lf 56630687899719) (lf 134706483716275) (lf 14362632278)) (node (lf 123705863954585) (lf 132506252353741) (lf 3277079) (lf 126458870415456))) (node (node (lf 13624369291) (lf 133602945179827) (lf 120410617757850) (lf 3162467)) (node (lf 47832447000599) (lf 32439015923739) (lf 66527500755017) (lf 100065759117336)) (node (lf 120409073901723) (lf 7047159881) (lf 16443662549) (lf 102266795671606)) (node (lf 1859747) (lf 63227757748243) (lf 3309861) (lf 16108011622))) (node (node (lf 2080497671) (lf 7852204085) (lf 778271) (lf 3178861)) (node (lf 118208171548823) (lf 1423171021246464028) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 846764701413228692) (lf 120410282221707) (lf 136905574121656) (lf 12483076154)) (node (lf 10847144912192639614982) (lf 1744981) (lf 3522871) (lf 10847144912192639614982)))) (node (node (node (lf 9597689991) (lf 129205167038635) (lf 14430126230) (lf 3293515)) (node (lf 3422773267) (lf 12416639155) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 1269787) (lf 680003) (lf 16175169768) (lf 10604027934)) (node (lf 2214846493) (lf 1062963875027697804) (lf 3293443) (lf 133055269191766))) (node (node (lf 1138699) (lf 1466419) (lf 51133398278219) (lf 3440987)) (node (lf 117108257235091) (lf 136901614297269) (lf 56631493189671) (lf 14630912090)) (node (lf 87421711769747) (lf 127008023060679) (lf 134156727894194) (lf 15033720928)) (node (lf 123705863938193) (lf 123709085524113) (lf 3490077) (lf 136354475212896))) (node (node (lf 86321394720907) (lf 133602945163411) (lf 53332555767837) (lf 3424615)) (node (lf 30238650327047) (lf 1414162721943142426) (lf 132506789404873) (lf 119856968712216)) (node (lf 8043618172539944263826) (lf 15638077641) (lf 16443416757) (lf 123157516910646)) (node (lf 1482915) (lf 133605092925651) (lf 3440943) (lf 133056611369066))) (node (node (lf 87420906365063) (lf 16443154611) (lf 53332555735073) (lf 3482023)) (node (lf 118208171532435) (lf 12685107373) (lf 129758144512202) (lf 123155772080156)) (node (lf 1302559) (lf 119860459298954) (lf 1999084) (lf 16107651130)) (node (lf 819747502366670982) (lf 5973385237) (lf 3440955) (lf 819747502366670982))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13023f4c3e70839 0x130a3f5c31b0642 0x170a3f6c1c9039e 0x1fbe30585c38d46) (w 0x1a642ef47f1830e 0x1fce09a81868bbf 0x1cac3c18465034a 0x16ac30847f58f62)) (q (w 0x197c34c85c68c23 0x1fe634c86968fef 0x4d43ba47fb8c1a 0x1ffe25084cc8ffb) (w 0x193e34b86990c9d 0x1a5e0d2846b0911 0x16b62d686a10b15 0x1934350c6a30d41))) (q (q (w 0x200e24488018b16 0x19822fdc6a30bf5 0x201e26388058b4e 0x162c350c6a10d29) (w 0x202e10384f09013 0x1c22406c5ab0b99 0x162a407c7ad08ba 0x16ac35648118d56)) (q (w 0x1c222e6c5cd0b16 0x3ec210481385e6 0x205e09a8188902b 0x4240cc1a50d81) (w 0x1792130c1d504c2 0x76412985d10d36 0x1796158829684a7 0xd2240dc3590841)))) (q (q (q (w 0x9ec131481d86b2 0x8a41158580903f 0xb642fd860a9043 0x142c28e48238632) (w 0x209e2858502904b 0x13fa414c5510a81 0x139c2ba482b8a16 0x20be39b8010905b)) (q (w 0x183c328c6530ca1 0x189633f86249063 0x1b82419c5910e39 0x194c31348358b22) (w 0x16962d285f08c4f 0x180a31dc6a30c75 0x1a7c2fe46038b52 0x180e30186428bfb))) (q (q (w 0x1e8a41bc5910ee9 0x1cec00848398b22 0x1cfe39f80108e77 0x1752399c7330021) (w 0x2ec0ec85b10cfa 0xc9c2d1861c8177 0x1a9c2c545b18bb2 0x20ee2d385e08d4f)) (q (w 0x20f623484730f25 0x57e0b0800b02bd 0x58623b84730e31 0x15ba2f6c6a30bd9) (w 0x16a42fa483f8ff6 0x210e2e5829b1083 0x211625a84b70afd 0x18ba319c6990c65))))) (q (q (q (q (w 0x16942e3462f8d46 0x172c420829c8d47 0x1cbe39780109083 0x162c2f0867f0d51) (w 0x178e2d585e28bc3 0x211e3ad82b10f41 0x1d7c3ad842b0ed9 0x18be317864c9093)) (q (w 0x1efa2d4c5a90b95 0x174a425c75f0562 0x17e60ec85f90d3a 0x175412a859d0bcd) (w 0x1e5c39b81ec8b3b 0x213630a83268e6f 0x168e0ec85a30bb1 0x176619382750c3a))) (q (q (w 0x15e2427c0af08a1 0xfa420f48518aa2 0x21562a8853e90a7 0x18f242bc4a10a01) (w 0x163c39548598d3e 0x21761db848a90b7 0x15ec2ad84e7065e 0x163c3d0485f8af2)) (q (w 0x218e2a8857490c3 0x1482432c6250b91 0x163c3df48678a26 0x177c2f848698b22) (w 0x17c634c86228bbf 0xaee3e885f90575 0x1ca42fcc4990e49 0x21b624c87b890d7)))) (q (q (q (w 0x21be37f81270f45 0x107a438c81d0a45 0x744100487387c2 0x21d610385228403) (w 0x148428f835f09dd 0x1aae32986aa89df 0x17340c545cb8b96 0x12cc25b857690ef)) (q (w 0x8a4117850290f3 0x21f610a82dc90f7 0x1a0a43fc4770e39 0x220e2ff88818d32) (w 0xb32442c46f0f45 0x17ba443c1e103ce 0x8f2444c6810d3e 0x1a6c2c945df8bbe))) (q (q (w 0x76400185d11117 0x15b2447c217111b 0x10ec2b7489189aa 0x225634f86809127) (w 0x8f243fc46910fd 0x1a7c32e4897842a 0xac43f0465d8d02 0x16542c980028d03)) (q (w 0x16560a8873e8b27 0x226615782b10ddd 0x1ef244dc2150f05 0x11a43af489d88d2) (w 0x22860ab8450913f 0x1812442c4691109 0xacc44945ab8b56 0x224e0f984c68c0b)))))) (q (q (q (q (q (w 0x12960eb84b10949 0x14122d3c5a70be5 0x14022f9c05500ae 0x151c29748a38a16) (w 0x229e2a3857e914b 0x22a62a382ef0b05 0x14ca455c50b0afd 0x141c45348ad8496)) (q (w 0x151c2c148af8a5a 0x22ce0ac84509163 0x1804338c67f0ce1 0x1614144857e8cff) (w 0x169e2d38660916b 0x13e2330c24b05b5 0x19fc16e48b7842a 0x1a7c336467f89f2))) (q (q (w 0x22e6234873e8cdb 0x161245dc40307e5 0x22fe17788bd8a0e 0x1a0e34186990cdd) (w 0xb62460c52d09ea 0x137c28e48c38b56 0x231e23487b6918b 0x197a464c55b0b05)) (q (w 0x6cc24846998d32 0xe4c1ac832e9197 0x15ba466c48b0842 0x22bc27a48cf8862) (w 0x23460c9848e915f 0x15ea469c5470ae9 0x13b246ac2ab09aa 0x235e2ba85790416)))) (q (q (q (w 0x4246cc67109f1 0x222c30a46d58daa 0x223230ac3270006 0x42445c2410492) (w 0xef419741db83b6 0x237624b853e91b7 0x16122d8c5b103b1 0x12c425148df85de)) (q (w 0x79401c832e8947 0x23861f3841e8073 0x1142471c37508a5 0x82c2bc48e587c6) (w 0x16740ec48e78aea 0x1a7e34f85c48b3b 0x1a862c586a10add 0x1a92474c8010909))) (q (q (w 0x162c22388eb90b2 0xda41b7861491db 0xd7c1ac84d091df 0x113c02b838091e3) (w 0x1a8c0c548f388a2 0x14e42b046a38532 0x20fc18c48f584fe 0x6fc1e4483f8b1e)) (q (w 0xcb4195848b091e 0x13ec16b853291ef 0x13542a3856a91f3 0x23f626e852291f7) (w 0x18be20b862f0911 0x185231ec69f0c79 0x162a34fc3d5079a 0x135429146a98d52))))) (q (q (q (q (w 0x240615c857111ff 0x112a46dc3b711b5 0x61a481c36d024e 0xf741bf4905824a) (w 0x7c01e4907865e 0x62200fc093011e 0x172e03d858b0b96 0x14fa484c50f09fd)) (q (w 0x1384267425d84ba 0xed4244490b83f2 0x162c3558636921b 0x243e2e687f28d57) (w 0xc9a352c6a50b15 0x155c29e461d8c3a 0x244e28d85749223 0x1ab231bc6530c6d))) (q (q (w 0x162c16f89158b56 0x24661a4841c922f 0x1ab42fbc6130bed 0x107a48dc58b0532) (w 0x23a248ec41d0056 0x66c248491f8356 0x246648e89189243 0x15ea491c3310839)) (q (w 0xce420949258586 0x24a60718186924f 0x24ae19c86ab0825 0x15ea496c9130915) (w 0x24be27284cf0406 0x24c627281f9099d 0xd1a30cc619064d 0x24ce26684cf005a)))) (q (q (q (w 0x202e266880b09a5 0x15fa49ac4dd0ae9 0x4d416f49378aa2 0x24ee1ba844e9273) (w 0xc9a276c20709d9 0x20242b8461b8c36 0x193e327856a9013 0x190a49ec4db0981)) (q (w 0x24542c546438ca6 0x24fe26a84c0922b 0xb6a4a0c0c30811 0x1641bf4915922a) (w 0x197a4a1c50109fe 0x155c2bf45f18be2 0x162c47584488cbf 0x251619c83a891d7))) (q (q (w 0x14724a3c3930915 0x75c251494989ba 0x9a60ea82688947 0x15820ffc1d103fd) (w 0x75c2534561896e 0x99e0ea8266894f 0x892111c1d30445 0x74c113422583a6)) (q (w 0x9ae0ea826a844f 0x98a132c1d504c9 0x12d428c426383aa 0x13c625984f08a33) (w 0x23d240fc1d5103d 0x12ac26c48f5896e 0x1536257854c89b3 0xdca34bc5910d2d))))))) (q (q (q (q (q (q (w 0x72c10d4373863a 0x136e25584da8437 0x9522a7c4af0a9d 0x7341284255839a) (w 0x1426256850884a3 0x7da1edc31f07b5 0x73c24e41f78392 0x126e0e7849a893b)) (q (w 0x21ca24fc1cf093d 0x1634302494b81e2 0x1fce23887f28c0b 0xaea129c1cd04a5) (w 0x72c44742bb8ea6 0x119e233862e911f 0x1a7a317c31d11dd 0x21e442f469f863e))) (q (q (w 0x167e2cf800290bf 0xa2d0c5a10005 0x166400145978b2e 0xe2cd80028b33) (w 0x7622cdc5d103b1 0x17540ec45d18ba6 0x7662eb81d88ba7 0x162a193c617064d)) (q (w 0x194c2df458b8d5a 0x170630985c08b7f 0x16ca2eac69b0cad 0x1a742cb45b38d36) (w 0x174634e85d08b2f 0x1662193c69d064d 0x1a4c30c45998d26 0xe33e80028baf)))) (q (q (q (w 0x16e22e9c67d0ba5 0x192c2e745b98c96 0x184e325861e8b9f 0x192230bc64b0c59) (w 0x192c2cf46198c96 0x186e325861a8b3f 0x16822f5c6090bd5 0x74400845a18c12)) (q (w 0x77e0ef801083a3 0x420ebc1d70021 0x74c00841c7838e 0x7560ea801083a7) (w 0x420eec1dd0021 0x1c4400846098e82 0x18b63a280108c3f 0x42324c7510021))) (q (q (w 0x1bd4008464b8e9a 0x195e3aa80108ca7 0x4233ec7490021 0x240f640118d6e) (w 0x3600681ec8013 0x1272007c00f03d9 0xc8424d41ed8642 0x1276190849e8937)) (q (w 0x126a0f6c4a903d9 0x12a424e449b8952 0x127e25884a6893b 0x24a2253c40311e9) (w 0xdb44a2469388ea 0x1a76489857e8d37 0x752356c3e311e5 0x113235bc00d0012))))) (q (q (q (q (w 0xbcc18c46f586da 0x1d061b688ec8e23 0x182a2d8c4d70b61 0x167c2f447458b5a) (w 0x1d261bb84528bd3 0x1d36179812505b5 0x1d4629f84030a89 0x1d561d788650311)) (q (w 0x15fc2c1822f0a31 0x38406d85a08a33 0xccc30a48798316 0x6fc24848ed8676) (w 0x17362e6818691df 0x13d246ec23f11b9 0xf2c22848f58cda 0x188a4a2c11f1253))) (q (q (w 0xc62311c52d1102 0x18941d747458e8a 0x253e2018582929b 0x18ba4a8c3010b05) (w 0x255619d89538666 0x125c4abc5470a59 0x19a630d866892b3 0x13624adc8950a59)) (q (w 0x114a4aec5d10cce 0x156c28c415782ae 0x258608f845292bf 0x113a4b1c55b0afd) (w 0x259e1e5896586ce 0x15e24b4c3cb083d 0x13024b5c2ab0a8e 0xa242c2496d8672)))) (q (q (q (w 0xa26144856092df 0x161231fc8810c7d 0x1072144c57f0512 0x13d24b8c3310796) (w 0x144c2bf49738a12 0x25de07b841e92eb 0x25062ab83df1281 0xc624bcc5a30cf5)) (q (w 0x2bc1fa497b8356 0xcfc4bec421083a 0x260626f84cc92ff 0xcac4bf4983867e) (w 0x261619f84cc92ff 0x10824c3c0fd0841 0xd6428e4989867e 0xd7c28f498b86b6))) (q (q (w 0x3dc210498d8a42 0xd140fe84d2931f 0x264e289832e9323 0xcec20b8015075d) (w 0x265e25084fe932b 0x26662b882770a99 0x13424cdc3df0a79 0x155c4cd499d83f2)) (q (w 0x26664cc856a9337 0x267e12b85590a7d 0x2686285851311e5 0x268e1c583870751) (w 0x52c4d2c37b08a5 0x26a626c856a934f 0x191e2eb864708c5 0xf6a4d5c4970999)))))) (q (q (q (q (q (w 0x26b6297852d0146 0x26be286837509fd 0x2324d8c3970119 0xcc421049b38376) (w 0xe441c384f4936b 0x26de2d1866a8723 0x83a4dcc2290445 0xd6c26749bb806a)) (q (w 0xd1421049bd89a6 0x142c4c5841c937f 0x156412d853e9383 0x114c05983f29387) (w 0xcb41ba893b138b 0x271e46d848a9277 0x14924e4c8db0921 0xd644be49cb8a0e))) (q (q (w 0x13544e549cd8656 0x25a606589689397 0x114a4e7c3cb0a61 0x144c14449d186ce) (w 0x27561c0845293a7 0x23cc1f9800b0166 0x1a84454831893af 0x162c30882b91153)) (q (w 0x276e155831893b3 0x26fa4eec5470aed 0x40c21049df8206 0x2006400848693c3) (w 0x7fa4f1c4e311a5 0xd9c45749e5805a 0x22be22884530796 0x279626789e50999)))) (q (q (q (w 0xa844f249e7925e 0xa86267892f0af6 0x27a61eb80db0831 0x26124f5c4e7065d) (w 0x41c4df498589c6 0x27164e2844e93db 0x21ee288887b0b09 0x11424abc9570ae9)) (q (w 0x137415049ef828e 0x157415f857693e3 0x24261ba890893e7 0x14444fac2ff0b09) (w 0x27e617d858293ef 0x220429649fb8aba 0xc142c249fd8d4e 0x156c2ba49ff8a22))) (q (q (w 0x280e27289249403 0x281628584e90a3d 0x2092503c0350235 0x22543524a0991b6) (w 0x28361e989269417 0x8bc2c146ab8d56 0x28462838580941f 0x113a509c0d3030d)) (q (w 0x19c0454a15872a 0x286628a8580942f 0x286e1978513126d 0x2642cf4a1d87c6) (w 0x2886286832e943f 0x279a511c22b0445 0xcba4f3c57b058a 0x258c197495f92be))))) (q (q (q (q (w 0x2fe05f80b692c7 0x94a512c0e30315 0x13542684a2784de 0xfac080841e9453) (w 0x28b61f5841e9457 0x1142517c5470a81 0xf8c2c1854305ce 0xf9422842e78aae)) (q (w 0x28c61f689ee8a87 0x274a327c64f0911 0xb242bd49d3865a 0xf4c20a4a3389ca) (w 0x28de09f8198946b 0x187251cc3d30825 0x17ae13982510bd6 0x1a8a51dc55d0af1))) (q (q (w 0x256c3184a3d81a6 0x256e2d582dc8c63 0x258a51fc5f70535 0xedc1de855b1226) (w 0xe5c0354a4191b6 0x290e0958448872f 0x742405c4a11015 0x1bda522c029015e)) (q (w 0x2ea523c45d0602 0x4441ff8275012e 0x18ec18c81670892 0x195432686110b82) (w 0xffc2ec409785e6 0x2ee0b48167071e 0x1db2088c13f0e5d 0xdb422541678572)))) (q (q (q (w 0x4460a0811082d3 0x94a13ac36d0eb9 0x4c42d0438f813e 0x4cc2cf43ff825a) (w 0xe3428445c1825e 0xbc415a8318871b 0x18ee1dd88668bb3 0x1d8c007800d0e5d)) (q (w 0x2cc2274a498012 0xdb427d4a4b88a6 0x14041ca837e949b 0x1d8e3b18a48949f) (w 0x7a524c5911021 0x7e049820d06c6 0x294609384710311 0xa6a529c65d0a59))) (q (q (w 0x151c155852d1112 0x131a444c5750af6 0xf1a2d3c29b0b4e 0x40c39f4a558726) (w 0x296605681d494af 0x14f452dc27f04c5 0xf9c2a24a5d8a8a 0x14f413f854494bf)) (q (w 0x98c2a24a6187ce 0x22e2530c3e714c2 0x221443f815502a2 0x40c07f873a94c7) (w 0x134c10381fe94cb 0x6ac36f4a67899a 0x29ae05e811894d3 0x1cfa2cac1550b29)))))))) (q (q (q (q (q (q (q (w 0x20f403f807d10a6 0x29b6360887f032e 0x2212537c0271029 0x142c3dd4a6d94da) (w 0x12643dc837b09fe 0x14cc24b8a67118e 0x92c14c85ef112a 0xf2c1f3841b113a)) (q (w 0x22e4065830b0eea 0x1b84157810301fe 0xc3444f883d01ee 0x29b40cc845110fe) (w 0x20f245cc87f110a 0xd1426948c7883e 0x29b60f781f30f6e 0xa5c15585791095))) (q (q (w 0x14c424b854714da 0x17fc2d288810a66 0xf9c44e824b05b6 0x1bfc17988c70796) (w 0x47c0a18a63032a 0xc2c44f87751172 0x20f4442887f061a 0x141451184fe8bff)) (q (w 0x17fe23485fe9173 0x231e36e80ff0da9 0x2232511c33f065d 0x12642964a6383ea) (w 0x29c6125853094db 0xa5a539c8950a61 0x12a44464a758496 0xd6c210488d8642)))) (q (q (q (w 0x29e611a82d894ef 0x182c2f685fb052e 0x1bfc15782f30632 0x1b040da81b10dc2) (w 0x66c2c487750496 0x2274186889f0616 0x21fc2ff841f07ce 0x17fa2c4c469110a)) (q (w 0x162643f85890326 0x96012802709a5 0x42a2ffc14308a5 0x20f2085c0050016) (w 0x7cc3db45898b12 0x21fe472832e907b 0x23fa442c4dd099d 0x12643d5489d8762))) (q (q (w 0x23fe24c852e913f 0x147212ec55104b9 0xbfc2c04a7b89ce 0x9ec25986b70a22) (w 0x15e44738575103e 0x154429f853d016a 0x14041ca850494fb 0x2a0603d887694ff)) (q (w 0x1c2241ec83d0ebd 0x1dfc3938a83824a 0x66c0498818950b 0x2a2607186a2950f) (w 0x2a2e3eb8339075d 0x1922461c8c30b15 0x2a363e7800d0012 0x1de400680090e65))))) (q (q (q (q (w 0xce43914a8f801e 0x24006861e9523 0x2a4e390800f0e42 0x134a54ac9bd068d) (w 0x12842674a978942 0x283e507857e9533 0x10ac4934a9b894e 0x2a7619683c6924f)) (q (w 0x2a7e3d8843b0dbd 0xea2550c50b0a3d 0xcc41d74aa386da 0xcc44a68640954b) (w 0xf841974641888e 0x2a9e2a88580929b 0x1a7a554c4990ec9 0x422555c36f06d2))) (q (q (w 0xcba084c41f123a 0x1602556c3b9077e 0xcac54e4aaf860a 0x13341ac8874953b) (w 0x45a558c4eb099e 0x25bc4554ab3806e 0x137428f496f8a16 0x2ade28a8520956b)) (q (w 0x263255cc5150b09 0x189c1d54abb8a2a 0x2af6237836d1022 0x4ac243809711d1) (w 0x6a438f870f08ba 0x15c0ae40978b22 0x252c0aec44f08a2 0x10ac21d87190da2)))) (q (q (q (w 0x1cac28f84d50c9e 0x258c2bf84030a8e 0x6a42c880970e36 0xeec2c4871d065e) (w 0x1c5437886b30786 0x2aec2c282ff060a 0x25e28a87210762 0x193e2ae82fb0b01)) (q (w 0x15d248fc591123d 0xc040e14abb8aba 0x70e2be85830592 0x1c62505ca0b0a5d) (w 0x10b44fe83cb083a 0xcbc401886b06b2 0x133c28983b10e46 0x16440d5851f0a46))) (q (q (w 0x1b444e385890e3a 0x80c1648729093e 0x15ec2a385510ab6 0x2a4c2748a0511ce) (w 0x282a55fc72113f6 0x1c4c391824b10d6 0x127c10182c3099e 0x151c2748a050af6)) (q (w 0x2afc38a85510e52 0x239c23c85890b22 0x2afe2ad88e69417 0x282c38e8721138e) (w 0x2b0614085829417 0x142c2c04ac38aba 0x15745618578958b 0x282e5058a931587)))))) (q (q (q (q (q (w 0xcba563c36d0e35 0x5342284ac98782 0x17c62f884c09597 0xd22529ca530981) (w 0x2b361fa897d000e 0x13da567c3030b05 0x107c1a34ad1842a 0x2b5602c822295a7)) (q (w 0x7844f2835b15a5 0x2d412f80ad15aa 0x88a569c4a1000e 0xe4c29084f103c2) (w 0xd1449984fd06fe 0x164569861f0686 0xf8c4884ad78942 0xd0c56b8375065e))) (q (q (w 0x12843908ad30c3e 0xfc2488c2e900b2 0x187a569c347000e 0x2b4a56bc34507d6) (w 0x187a569c32f06ea 0xca41a1894307da 0x15143a88ad715a6 0x1c8427e80591222)) (q (w 0x142c39343438942 0xd0c488c50109fb 0x13f44cb43438942 0x95c53e43438686) (w 0x208442b44fd8a7e 0x95c4988a930a22 0x12842a88a7d0a7e 0x2086245858884af)))) (q (q (q (w 0x2a4a12bc2570685 0x141108a67133e 0x1ffc25084d3040e 0x96c111422184ae) (w 0x2a4c12dc5590a7e 0x128426982070456 0xd0e11082570ffe 0x88425081e704b5)) (q (w 0x1c9c04b85208443 0x81c1a182211526 0x95c3ff84a109a6 0x58a110c4a11222) (w 0xa9c210425780ae 0x126440386a884b7 0x1e0c21886d8854f 0x10ac21886e08687))) (q (q (w 0x1bbc21687be900f 0x10ec36e4807900e 0x10ec36849118f26 0x14e405a826895a7) (w 0xce4262453984fe 0x130432e853295af 0x201c48887a08cbb 0x10741ad8918900f)) (q (w 0x2b661a484209223 0x1aa56dc0fd0e31 0xa9452d406b873a 0xf7c20f853d015a) (w 0x884394439d8ea2 0x6760ce8a1294b7 0x284e184830d0e29 0x2b3a40cc8190d65))))) (q (q (q (q (w 0x143c2c24add8ab2 0x2b86060811c95bf 0x622571c07b0315 0x1bc2d04ae580f6) (w 0x157c1974ae78c3a 0x3b4079872e95d3 0x12460dc849095d7 0x13b21cbc04f072d)) (q (w 0x3d457544ed8966 0x1ade00786b681eb 0x240a51ac46d1469 0x11bc34d490388de) (w 0x205e23888168d37 0x27a2506c46f1419 0x11d451249e988ea 0x29262358a48944b))) (q (q (w 0x25ea446c1cf1119 0x11bc355497b8b22 0x265623989948d57 0x16c2531c1c914c5) (w 0x11d443c45b18956 0x24062c7890090f3 0x1d0251cc46d1471 0x1de4547474188de)) (q (w 0x2a3e556848c8ef3 0xdfa575c4990985 0x12d428f4aed8726 0x26f42784aef8966) (w 0x1d2443f4af1899e 0x140456a84fe95e7 0xcde19b869e95ab 0x195a57ac3070b05)))) (q (q (q (w 0x1f4c004800d001e 0x2a5654a84d28fa7 0x1b4257bc403083d 0xf4c2964adb95b6) (w 0x3400781d695f3 0x742258c4b10012 0x174c3034afb801e 0x2bf61f3891c8c0f)) (q (w 0x2bfe09181210b41 0x5aa580c0d10b41 0xce4263405d80ba 0x1ca4110872482d7) (w 0x2c0e12582988443 0x2c164088627075d 0x2c1e2058103118d 0x1b94006800f0da9))) (q (q (w 0x19f2584c6e50012 0x1f1c007800d0012 0x3c00481d29617 0x2c3e09286fc961b) (w 0x14ba588c189102e 0x92c24c8ad10d06 0x2c4e26e89e48d07 0x19fa58ac5510aed)) (q (w 0x19a426d467f842a 0x2c5e1b687a28cd3 0x2c3a58cc3bb065d 0x34c36e4b0f826a) (w 0x8543b34b1b81c6 0x16344004b1d8eae 0x3c004873e963f 0x16344014b21801a))))))) (q (q (q (q (q (q (w 0x4ac09a86f09647 0x2a8e2378aa2964b 0x1d6a37ac46f0de9 0x2c6e58d86d701aa) (w 0x2c9e0f980d30dcd 0x18b23dac7b51641 0x1f0c006800f0012 0x2a360078a8c9643)) (q (w 0x1f6a594c36709f1 0x1fa2595c76d03e6 0x11dc3aa4b2d86b2 0x2cbe1ac848a8eab) (w 0x2cc619c807b075d 0x2372599c0e30535 0x15b42f284c30a8e 0x23763fc85a50d32))) (q (q (w 0xc6259ac07b0e39 0xa7259bc2af0346 0x2cee04c8b398492 0x29c259ec55d10d1) (w 0x12cc2ba4a7187a6 0xdb43ea44b3896e 0x2cfe1d683ab0672 0x1c8a5a0c58f0fc9)) (q (w 0xeb25a1c6e70346 0xae44bd4b458672 0x243621b890c968f 0x2d2626683591265) (w 0xcba417c145105d 0x941a34b4b937a 0x13da012c9bd09a6 0x4c42c944d38ce2)))) (q (q (q (w 0x2d3e1d88802969b 0x123a4adc95b0b15 0x6943a24b51837a 0x19c39b446b88d6) (w 0x2d560cd848e96a7 0x66c0d2848f0f25 0x245414985cc96af 0x15143a883f096b3)) (q (w 0x1e844038b2296b7 0x164a5aec7930b12 0xc1439b4b5f81be 0x13845504b618606) (w 0x22462a3889096c7 0x290a5b2c55111cd 0xfec2a74a4388ba 0xb24274857a87f7))) (q (q (w 0x2da61e1849496cf 0x9fc2c14b6b8382 0x6ec0354b6d84fa 0x9fc0bb817b0b0e) (w 0x2c05880a703ce 0x1aa132c26b04ca 0x5dc0bd81bb0462 0x297400580b1014e)) (q (w 0x160c2c285370a72 0x151c4e7406b84ca 0x8c62a388aa82f7 0x160a132c139122d) (w 0x17ec330426b8aa2 0x17ee22e88008a6f 0x164c03a80df0315 0x166c2d4812d0262))))) (q (q (q (q (w 0x6942358a4916b2 0x273c156846a939f 0x131c10a849c939f 0x3a400a801d047a) (w 0x9242cd85d50b66 0xa5c14d8a750482 0xd4426d4b5983e6 0x24525b7c4c3098e)) (q (w 0x162c2fb82491676 0x2dc60dc8b689677 0x2dce11e81850539 0x2d325bac1f11119) (w 0x2dde2cd8b4d825a 0x230a5afc0d916bd 0x16444e748c3842a 0x1a645a38b5896f3))) (q (q (w 0x1a9c30885e30bee 0x21fa5bdc5910b16 0x142c0a1898d11c6 0xc640d4879d0df6) (w 0x2dea5bec5910f2e 0x1e143d0884716f2 0x1e4c2c487350f2a 0x25ec5ac4b798eb6)) (q (w 0x1e6c11f88c292f7 0x125c5bdca7d10aa 0x15442bb84d50986 0x1d6c353869903e6) (w 0x1354550879c96ff 0x7642cf801d098a 0xb6414e879b0426 0x2dfc3cf824b1186)))) (q (q (q (w 0x1a644bd82ab055a 0x17f430885e30bee 0x273c2c586a71676 0x1cd43ca87850d4a) (w 0x7cc3c985910b12 0x25ee3b88b790eb6 0x8543cd850b10ad 0x3a400a823d0422)) (q (w 0x9043ce81d90b72 0x17dc5a385e50536 0x11ac59d86110bc6 0x1dc439a87950b16) (w 0x1e4c2c885890eb6 0x29d42fb858a939f 0x1d6c3b889cf0f3e 0x273e3c985910b12))) (q (q (w 0x7b45be84fb0f35 0x4e402485d50f22 0xb74120888b0b36 0x184438c823505b2) (w 0x162c23585fd0cda 0x1e543c285270d4a 0x16442c487710e6a 0x2cee3ad81f10f26)) (q (w 0x92c35285fd14f1 0x1dc44e78b3b0f3e 0x1e4c2c885890eb6 0x25ec3d088470f32) (w 0x141c55a879c939f 0x12843cd821509ee 0x1a943368b7b092e 0x16243c985910f32)))))) (q (q (q (q (q (w 0xfec2994b3b8ee2 0x1a4424d83fb8a5e 0x2de62cd85a30baa 0x8d414b4b7b855a) (w 0x22542fb82d916f6 0x230c352858b0bfa 0x1e5459d879f0496 0x16243ad87710e6a)) (q (w 0x2cee2b187930b22 0x273a5bec4a114f9 0x15324bdc97b1676 0x10ec302891f0802) (w 0x168c037869116b2 0xb4411e80151116 0x1a642f2829b14ea 0x1a9c2f185f70ff2))) (q (q (w 0xbc42c881f30b16 0x54039888a8c0b 0x179414d82d1047a 0x247e39a87950f0a) (w 0x128429f8891099d 0x273e1c485089123 0x1e6c59dc4fb09ee 0x19ec11f82d11122)) (q (w 0xbc439a87950b46 0x15c4035880696b3 0x128444884cf09aa 0x1bec17787930b22) (w 0x1e843b8897b05e6 0x12450f406b908e 0x1e6c10a84fb122e 0x7b45ac891b00d6)))) (q (q (q (w 0x7c40ec859b0baa 0x17dc3fc891f03de 0x162c353866d0bc6 0xbc42c885270d4a) (w 0x1e8442386050f32 0x1d6c2c4879312f6 0x1e143ca87350ee2 0x167c109826480d7)) (q (w 0x14cc2a4809d07b6 0x185c35288950a5e 0x2d741c684f884cb 0x167c08781ab0092) (w 0x245c5a6809901d2 0x19ec132849b042a 0x166c2d185b90baa 0x17dc53a81f103b2))) (q (q (w 0x1a942c5891b0cda 0x1814035879f0496 0x1d6c39a87950f0a 0xbc43c985910b12) (w 0x211c3d0877112f6 0x996458853080d7 0x1e7c1c6c31114e9 0x7cc2c585f704d6)) (q (w 0xbbc3c985910b12 0x16e6188829687b7 0x124302c8bd09f1 0x167c05082649123) (w 0x126c10a89171122 0x168c2ea869107f6 0xe340f881d90b36 0x162c33688950bee))))) (q (q (q (q (w 0x9ac3cf824b0d4a 0x1cd43ca878507b6 0xbbc3c985910b12 0x25ec035856305e2) (w 0x14ba035c75b0ee2 0x19640ec849b0a96 0x1d4037859e84cb 0x196605a826287b7)) (q (w 0x1482448c5570b05 0x124418748bd8a16 0x1ac3ce86bd0786 0x12842ab8b4a80d7) (w 0x247e0d9848e8923 0x1c62477c3c311dd 0x125c452497b9636 0x1e6c28588a30b02))) (q (q (w 0x225416f8211042a 0x6fc24748a58bfa 0x2d2e0db848e943f 0x1c62235c59108d5) (w 0x128454a4b59861a 0xafc161873696bb 0x148c28b89ea96ff 0xeec56449eb8a42)) (q (w 0xb624f5c9eb1593 0x27c5134b81842a 0x2d62513c2dd05b2 0x2d3c4804b83834a) (w 0x1a543d086dd100e 0x16243c985910b5a 0x2e164d78962969f 0x155c19783bb0d79)))) (q (q (q (w 0x1e5c45e898d1156 0x8a455c4b878a16 0x13fc02c82231713 0x142c5c384a51146) (w 0x88e1e088c480b3 0xc3438c81250b95 0x2d8c2c28b610df6 0x1ac3b8850b00b2)) (q (w 0x1663c985910b12 0x1e72248c50f0921 0x289c18c405980b2 0x15c41fe854c8b97) (w 0x10cc23143fd8ada 0x2c7c591836d06d6 0xff426a85230762 0x1864348850709f2))) (q (q (w 0xc440ec85a30b0a 0x172c17782f305e2 0x1ac14787350f2a 0x16b434a860b042a) (w 0x1a94336858b0b56 0x153629387710b22 0x175a462c9790a11 0x19e426083f7066a)) (q (w 0x142426a83bb065e 0x147c290898d0d7a 0x2b4427d85070712 0x1e142a6879f0932) (w 0x8543d087970f2a 0x1a64352866d0f32 0x16443b885890d4e 0xcd63cd879d0f26))))))))) (q (q (q (q (q (q (q (q (w 0x153656889cf09f5 0x4a412949798cda 0x1532094c2d905ba 0x19ec09486010ce2) (w 0xc0c2d184970df6 0x1cd43ca826d133e 0x1dc410a806b051e 0x18444ed41298a4e)) (q (w 0x2b440188675041e 0x141c4788347092e 0x147c29184cf09a2 0x148a107c4e103f2) (w 0x160a2a6c4df0782 0x83c39b85590252 0xcba094c06b0ee2 0x16142c185130aae))) (q (q (w 0xcba300c79705de 0x145429083bb0cbe 0x15343cb86010252 0x1bec0928b588253) (w 0x5da300c06b0ee2 0x2d840dd89cf8182 0xb7439b811f0c02 0x1dc410a806b041e)) (q (w 0x8fc2af828c96b3 0x47c03488a5065e 0xaf4060817702fa 0x6ec3cb806b0ee2) (w 0x2d8430082dc851b 0x5e2452c77105de 0x47c30080670376 0x1dc410a82dd16b2)))) (q (q (q (w 0x5f420385608c03 0x1cdc28a8067155e 0xbcc37d81bb051a 0x16ac48588a50c02) (w 0x127c2c586a5169e 0x1af42a681290f3e 0x1e4c2c8858900d6 0xcd43b8879b042a)) (q (w 0x258a02cc0590f3a 0x263435e81298776 0xa363cb850b117a 0x15444288a1916fd) (w 0x8fc1558822866b 0x18063b8885510a2 0x168c1c4867b0a11 0x914411cad109f6))) (q (q (w 0x126435288c30cda 0x1cd43ca86010f3e 0x1a92300c771042a 0x19ec3cf849912f2) (w 0xbbc17885a3066a 0x1e6c25182150c02 0x1cd43ca8799051a 0xa362c8806b0ee2)) (q (w 0xa3419ac4dd1541 0x145410787368c03 0x27cc3b88ab50d7a 0x83e3cd806b09ba) (w 0x1cdc28a898b1265 0x9ac24f8931099a 0x27cc300820f05de 0x16442c4828d09ba))))) (q (q (q (q (w 0x1643ce806b0f26 0xb14271857a80b3 0x1ac5c18058841f 0x6c5a640598f26) (w 0x1ec11e818910ee 0x1aa441d88110b52 0x18063358b6e851b 0x288429048a58b46)) (q (w 0x286603d881692f3 0xcba510c3db03b1 0xf0c2454b4f89d6 0x16602c879d0d7a) (w 0x2d662bf855b138d 0x123a45bc36d116d 0xac437b41c18382 0x9562f4825496c3))) (q (q (w 0x4f62cc85bb0279 0x9560e6809f04a9 0x9c417bc60705ed 0x181e19c88928bd3) (w 0x2dfe03880770279 0x2ad229dc53b14f9 0xed42334b83845e 0xeb2233c3330852)) (q (w 0x200c43b8627081e 0x1a41974b879022 0x2e3603d87129717 0x59e44c81670dad) (w 0x102c58d80d70da1 0x2e4606a8ae2971f 0x15e2586c00d1619 0x11225c9c55d058e)))) (q (q (q (w 0x2b9a5cac643081a 0xf641fc838500ea 0x2034224844b14a2 0x162c474885906a6) (w 0x49c22e86a51002 0x1f9428587e087f3 0x20445ca85cc95cf 0xce41534b9591d2)) (q (w 0x1f3c5464b9783e6 0x1b3415886b8951b 0x164c33b4b998632 0x118422f861c9737) (w 0x2e7617a85a288c3 0x29425cfc5910f25 0x2842c94a51901a 0x1cc1d1844b088e))) (q (q (w 0x4d45ca40a180f2 0x12bc255856a972b 0x2e8e4c68a549743 0x1cac38982b10e89) (w 0x2e9e26e857a974b 0x2ea63c880e30eb9 0x21645d5c3850895 0x2eb622d86a51002)) (q (w 0x5e2417c149105d 0xbbc1194baf80ce 0x2ec609a87568467 0x2eba5d9c06902e9) (w 0x30408a4bb5860a 0x3041818176976f 0x226e44d87e09773 0x281a4d4c3391351)))))) (q (q (q (q (q (w 0x16d40754a078582 0x2ef606081189777 0x166c0c482d50519 0x6942c88a490b52) (w 0x1d52146c2f100f6 0x173216ac31b063a 0x1d41ed85c101b6 0x2efe13681d88b83)) (q (w 0x24522efc5df0539 0x6a43584bc18496 0x2f1624b84c69787 0x2f1e16385550af1) (w 0x15c256bc1f315ad 0x2f262c882b10856 0x167a5e5c5d50b35 0xbe439b40438086))) (q (q (w 0x2d865b0870c979b 0x2f3e3b182b10fa5 0x34004800f0ca5 0xb24272857697a3) (w 0xc1418187788aef 0x2f5610a8a4c97a7 0x2f5e21483b51005 0x34004800f0c95)) (q (w 0x92c1e9853297b3 0x4dc09c859e97b7 0xecc1da869e97bb 0x11561e5845497bf) (w 0x105a5f0c3cf0c29 0x266219bc415066e 0x1a3c30e84d789ae 0x23a42e085a108b2)))) (q (q (q (w 0x1bc19b818301b6 0x16b434a842b00ea 0x2eaa19bc6a70c66 0x116c47484830302) (w 0x1a943268859066e 0x24e20c0c42b0b5a 0x11744814337842a 0x4cc1b8844c8b83)) (q (w 0x1df42e086f886e3 0x24e60f98aea9207 0x17040d08a510c89 0x191621586a08b83) (w 0x26663bf82150fb9 0x2b42528c07b0e29 0x6ac3754bab8932 0x6940d586d097c7))) (q (q (w 0x1b6450c86d097cb 0x2439d4be78dbe 0x2f625f4c00f001a 0xce43eb4bd98f96) (w 0x1dfc50c87ac97d7 0x2fa63d38be897db 0x28ea5f7c43b0f05 0x2fbc36c42bf857e)) (q (w 0x2fbe35b88549477 0x2bea5f8c50b15a9 0x158257dc00d0012 0x49c3b94af795ee) (w 0x230c3f04bf38df2 0x12644574bf58f06 0x1c0e3818bd0915f 0x10b6375842d0f39))))) (q (q (q (q (w 0x2f4637e88b70e0d 0x22c04783610079 0x2c1e07b8b06807b 0x2f4a5c7c28f171d) (w 0x11cc5a24bd38602 0x290e2328a42968b 0x2cc21b8c47106e1 0x11a4486447188e6)) (q (w 0x13be57784ee88d3 0x124223ac4751511 0x6ec2474491896e 0x2a262398b90921b) (w 0x2cfa256c4ad1189 0x734445446d88da 0x23160f489ea9117 0x2e5a4f5c4771501))) (q (q (w 0x11bc5824a8188e6 0x28623780a095df 0x11a21fcc46507f1 0x11bc0b444658b1a) (w 0x11a62ab851882d3 0xfe2582c3051571 0xcb44ea41a18342 0x1e121fcc45107e6)) (q (w 0x275618d878d1472 0x2ba2115c22b1619 0x2cc60f5858313a6 0x1c1a59fc5071755) (w 0x12ec2b54b918256 0x149626a85248977 0x1dc2295c52b09f5 0x4ac3d443438686)))) (q (q (q (w 0x10ac3ba4b978e0a 0xf9c22747718ee2 0x176c00081f69757 0x60e685d104a6) (w 0xe7a129c215122d 0x10ac3dd406580ca 0x1e0a2e8c7e50f3a 0x11743d84bf78ee2)) (q (w 0x2fee50c871c97f3 0x8025fec2ef0cfd 0x6ac36c4bff840a 0x69418687269803) (w 0x301615582a89807 0x32c07e841700b1 0x1ea40d087d8980f 0x1e1c3e087230e0a))) (q (q (w 0x243c3d441a18e86 0x452604c77b0e46 0x3a605c0bd0376 0xd45da81770606) (w 0x107c02c4c0d817a 0x105402c4c0f8856 0x20442d48bec9823 0x8f425f83ae9827)) (q (w 0x1f744cc84fb00f6 0x256a25fc36706f6 0x1c240c482f3046e 0x304c25f8452982b) (w 0x178c336830d0e4e 0x20442c586a50c4e 0x1c9a25fc7d70612 0x20442d4830d17da))))))) (q (q (q (q (q (q (w 0x52c60a872697db 0x20442d48bed02aa 0xc2425f811f0efe 0x304e2388058897f) (w 0x114c228836707d2 0xc3439388110c4e 0x203a5f6c64b17da 0x1c9a60ac151027e)) (q (w 0x23a42d48c1515ca 0x2cc607811f1022 0x12fc3258bed0156 0x12fe60187d70612) (w 0x1b4451d87f3153d 0x2b6a51dc0cb01fa 0x150254fc0cb0b9a 0x6ec0b94adb87be))) (q (q (w 0x6a40d286f095cb 0x300e0d2872297db 0x51460ac1a50c3d 0x16c44044c1797da) (w 0x16b430582b90bb2 0x276e17789da8b63 0x10e0ec80150085 0x2b6225fc4bf0fc9)) (q (w 0x187256cc3f50656 0x73c2994c1988b6 0x2b6420f4c1b839a 0x6060c08816983b) (w 0x28643914c1f8e52 0x308e506877b1843 0x1f643c0874f183d 0x27545d0830d1846)))) (q (q (q (w 0x18dc2d480590856 0xc2435387f91022 0x1c5c2d8871493ab 0x16a45718be70e1e) (w 0x32c08280fd1022 0x307e474845b08b2 0x3022611c00b183a 0xfd2604c0cb020a)) (q (w 0xb7420f82ef129e 0x30241868723026a 0x2c3bd87d5042a 0x253e2c585ab1846) (w 0x303a611c1051475 0x2b6621d8c2315b2 0x20442d489d5129e 0x2fc24a7c3090016))) (q (q (w 0x309638589d593fe 0x309450689d50341 0x23a431b845d061a 0x16421584a51022) (w 0x307460f8c088343 0x20442d48ad90016 0xc244a781a10016 0x16c436841a1897e)) (q (w 0x16c638a870f0e2e 0x16c448789010db1 0x1fe406580fd1812 0x23a422d84590d4e) (w 0x1cc22d8cb230762 0x253e0e581cd122e 0x10fc4a789950d3d 0x105c20a834d0882))))) (q (q (q (q (w 0x29441d7499580b2 0x60439249d586da 0x21320c0c7470f12 0x36c2c9868b09ae) (w 0x1dbc3988a1301c2 0x110c30244d79742 0x854461891705de 0x16a426b81810c0b)) (q (w 0x2e84352866d1022 0x116c22c86a70ff2 0x606186842b11d2 0x1dec3ea83370e45) (w 0xc345ad823f0302 0x2c8c5d0845b132a 0x18dc3fc85ab11d2 0x1a9c2c5842b0c4e))) (q (q (w 0xfc00580591022 0x2a8a19bc4a30a4e 0x1812345c74108f6 0x219c1974605847e) (w 0x10841b68aa490cf 0x148a552c77d14a2 0x307e4338c0994ee 0x2c8c2d883b1108a)) (q (w 0x27543be4c25897e 0x275619888110c4e 0xcc440886270d15 0x1b4046468b8842) (w 0x17c01b81bb102e 0x1b1c392881d10ce 0x1a2c3e387070dd2 0x10841e589d51486)))) (q (q (q (w 0x309421d8c23181e 0x16a4321830d073a 0x68419b84a31022 0x20920d0c4bf0612) (w 0x1fe41d888ab11f6 0xd2219bc6a71646 0x16461184211316 0xcdc2d4842b0876)) (q (w 0x68425f850b1022 0xd342f541a18612 0xf4c51c853313fa 0x1a9c44088110c6e) (w 0x1640808aa48bd7 0x122422c845b0bd6 0x16b4326828f090a 0x1dbc3bb88110c4e))) (q (q (w 0x1dec3be8499012a 0x28ec4ea84208bd7 0xc342f5843b17ee 0x16a423c87330f02) (w 0x286439445eb9022 0x1f1e02c8c21141a 0x307420f83e1183d 0xc3442287c70b62)) (q (w 0x193425f84890762 0x204431b85a90b5a 0x1f1e18481a10bd6 0x19f43248b3f0afd) (w 0x274c19783e10806 0x23ee352866d108a 0x25324e6c9cd1811 0x23ec3e1862d13a6)))))) (q (q (q (q (q (w 0x1646118c0f139a 0x17ac3e3842b0876 0x68425f88110b52 0xdc426b45eb8612) (w 0xfac02c8a13082a 0x1df412f85450796 0x149c251877b0e66 0x18b650c861e89af)) (q (w 0x181633e860516b5 0xc6c19386671351 0x219c2a384130696 0x15143a8853f0796) (w 0x164422860504be 0x1a9433684a3097e 0x135c24483b11742 0x1934242845908b6))) (q (q (w 0x1a5440886370c86 0xc240d085eb0b5a 0x107c1f5862c8697 0x135c1a5830d0b62) (w 0x12fc242845908b6 0x1a5432685eb0342 0x190c31b85a90b5a 0x1cca1a5c3091022)) (q (w 0xc3402c8a2b0c5a 0x20442d4834b0856 0xd2e2f583090342 0x2fc426bcb891145) (w 0xd2c18484a50b63 0x10ac19b45eb897e 0x75c0e988a28c0b 0x12fc30280588c5b)))) (q (q (q (w 0x18b4515834b0612 0x68425f834b0bd6 0xd2e15c88ce8343 0x1ea428e84d512d9) (w 0x85424c84f70a0e 0x1eac34c866d0762 0xcdc35386a51006 0x10ac3d787730f52)) (q (w 0xc240d084bf00b2 0x18161d885208bd7 0x85427b85071006 0x1eac24c86a50cda) (w 0x12fc25287730b62 0x16a456c87af0f52 0x2bdc2bf47c39022 0x141c3e18101116a))) (q (q (w 0x1eac10a849909ee 0x12fc352866d0b62 0x1ebc25287730f52 0x17ae18481a10bd6) (w 0x160c2a383110c89 0xadc1c7464585de 0x19143a288c305ba 0x16ac19b87ab042a)) (q (w 0x149c3b987a50b16 0x1f0e14780590856 0x1f1e2d6860b1151 0xae436f80fd183d) (w 0xcdc251899b0f8e 0x22a63d388030762 0x10841ef881d183d 0x22a421d8c23181e))))) (q (q (q (q (w 0x1f0c3d388110b52 0x6842f588a9897e 0x8a45f841a18612 0x22bc37448cf9146) (w 0x304247dc6e70dda 0x8024a6c0cb01fa 0x2db4134420190ea 0x253410082a9016a)) (q (w 0xf2c15582b911f6 0x200c1d884510f8e 0x220440886370342 0x16c4352866d0d4e) (w 0x21d618484bf094a 0x3f453b88710841 0x274c42288fb065e 0x10ec02c845107ba))) (q (q (w 0x220433688750856 0x12fc2d886a70d4a 0x21c60d08309094a 0x145400684eb0a45) (w 0x80415484a70afe 0x211457987c70556 0x18dc02c84150196 0xf2c18483e71022)) (q (w 0x21d6251899f08a2 0x7440ea8c050f8d 0xcdc1d880cb10ea 0x10ac31b8803082a) (w 0xfb41f380591022 0x21c418484510796 0xd9219bc4bf0342 0x16201cc4eb0072)))) (q (q (q (w 0x10ac21d8c0f1846 0x21d6155846a90e3 0x1ccc10a864512b5 0x186c5df46458cfa) (w 0xc6c1a68515060e 0xfdc209857f0b06 0x113c4e283cb1176 0x16432280570296)) (q (w 0x204431b811f129e 0x2e8447488030716 0x12fc19b85ad0d2a 0xaa247dc3090bd6) (w 0x274c479494d8402 0x12fc19b88fb0166 0x276454f48fb8bd6 0xcbc205811f1812))) (q (q (w 0x274c18688f307ba 0xa04183494f908a 0x200c1d8894e92db 0x12fc2f588fb066e) (w 0x2074604832e91f7 0x10841ee89d3108a 0x1641868a9f083e 0x47c47d842b0876)) (q (w 0x17ac18484bf066e 0x12fc25283090b62 0x1dec12987d48bd7 0xfc11f89950302) (w 0x128c293864516b6 0x1894319811f175a 0x1f0c47488030d52 0x10ac35387f91742)))))))) (q (q (q (q (q (q (q (w 0x2cc2a2418180b2 0x128c0c082538162 0xc242f58337097e 0x266c1868c248303) (w 0x6042f583091152 0x26cc36347c38946 0x219c3458be706ba 0x1340288845103a)) (q (w 0x1084186815f02c6 0x21c461183cb07be 0xcdc25f858b101a 0xc242f588a90302) (w 0xcdc12987c30876 0x2bd20afc4a30bd6 0xaac15484a71536 0xf2c20a80cb0f8e))) (q (q (w 0x191402b814b089e 0x200c31983b10402 0x267c215811f0d4e 0x57c18480590946) (w 0x60625f83370bd6 0x297c0ea8057089d 0x57c129818107ce 0x57e19b85eb0946)) (q (w 0x1a841d882ab1299 0x15441341819006 0x12fc19b862d00ae 0x151c0c0415f82be) (w 0x2cc0ac8541181e 0x12fc0af80b10156 0x57e0d085eb066e 0x1c520c0c1ab0d5d)))) (q (q (q (w 0x1c6c435872517aa 0x16c40d286a50cda 0x12fc1868c030612 0x305a0d0c4a502be) (w 0x301a0eacbed0292 0x2f9435386330672 0xc5446142018856 0x128c3928b5b047e)) (q (w 0x142c50384ee866f 0x8040d28715066e 0x11e440c819b00b2 0x12ea100cc0317ca) (w 0x11fc2bf83a90a8e 0x1d0427d850708fa 0x107c1e5836d116e 0x16b434a8725042a))) (q (q (w 0x1aa431286a50cda 0x29dc41243378e36 0x206c58c44a790ce 0x1c544a08337094e) (w 0x80407e81a50e42 0x11e440c8be5097e 0x57c1868c0317da 0xfac4938058894f)) (q (w 0x3bc05e80b70796 0x1a9c31984a704be 0x2f945f68c030612 0x129e0d0815f061a) (w 0x69438a8827066d 0x95c02a820101fa 0x300c5f284bf182a 0x15ba100c15f03aa))))) (q (q (q (q (w 0x45212bc2ab145e 0x303c12b82a917fe 0x2c405580a50166 0x7542d686950402) (w 0x684253830d17ca 0x194a052c15f0336 0x22bc39240b18352 0x1620d0c7290b62)) (q (w 0x19b40d041d590a6 0x69435386a51102 0x300c25f84a50612 0x6860af80a5061a) (w 0xf9c02c842b1255 0xc2460184510796 0x57c052830d0342 0x52c0a38c148343))) (q (q (w 0x2941868bed0342 0xf5c5f040a582be 0x68650c878282bf 0x9dc12283cf0a61) (w 0x21e415d83850c3a 0x3542388b8717ae 0x189c3e8878f0ea6 0x2b8c03d86a71102)) (q (w 0x298a100c8110b52 0x2fd411e8257848a 0x178c3e8878f1136 0x4b42d887830b16) (w 0x1e0c03d828d0312 0x12fc40885a90612 0x6943e8878f0ea6 0x195c01f830d0e56)))) (q (q (q (w 0x2943f384a50fb6 0x16a418481a084ef 0xc3439581a51022 0x14120d0c0a50f62) (w 0x8d419c837b178a 0x289c3d082111136 0x2b8c23580cb11c2 0x16a434c85ab051a)) (q (w 0x1d4c40886a70b16 0x149c0d287d10f1e 0x9dc0d083090f06 0xc3439587db051e) (w 0x75213bc0a50cae 0x11ac06581310402 0x1ec14689eb0312 0x20442d483090f06))) (q (q (w 0x1f443c78753051e 0x9dc186872b034a 0x68405287e70fb6 0x806313847083ab) (w 0xa363ed87a11022 0xd9c146810111c1 0x7540d083ed08ae 0x9dc052830d0e56)) (q (w 0x75623980588343 0x1c6a13bca0f15e9 0x1c82146c46f08ee 0x11dc39342bb88ee) (w 0xe1623786be866f 0x113a1e7c4770c3d 0x155c56d446f86f6 0x11de202811688e7)))))) (q (q (q (q (q (w 0xd22253c1510a85 0x11bc47944bb86b6 0x17ae44186608a87 0x11442a180ab079d) (w 0x236c1ee891d083e 0xaec0b08589076e 0x5861468821066e 0x1792146cb8f12f5)) (q (w 0x63c22842bb8486 0x1ab20c7c161083e 0x69c3584337865a 0x150e07f8a2c879f) (w 0x187e0e881db15e1 0x1fa2322c1551349 0x123c2c446539446 0x16240dc83848caf))) (q (q (w 0xe162c4848f02c2 0x53e0a781530c95 0x3220a9c3590839 0x32608b811b0506) (w 0x2332345c50b1285 0x64c0c7845307ba 0x21140b086570322 0x58418581d50b12)) (q (w 0xf3c3574161870a 0x1b640d386f8831f 0x7560b08ba48327 0xe1601380230841) (w 0x1ee21e7c19f0d61 0x69438d4589834a 0x16262c487248caf 0x1ab638d819f0df9)))) (q (q (q (w 0x1ba2390c1a30d9d 0x584474478f8356 0x2cdc06987f08f87 0x60436047f182c2) (w 0x5a631e81688303 0x5840f985e10479 0x195e32b87a28bc3 0x235a40ec4e91249)) (q (w 0x67c39048218966 0x209e5fd87a28e43 0x2052433c58f0f61 0x5842d648158682) (w 0x1e3e3c787b88b5b 0x2fb437f819f0e39 0x2f4078811690d7 0x220e285898c90e3))) (q (q (w 0x1bf2454c2b70b35 0xdc57048af8352 0x235e02f808e919b 0x58447481a90e11) (w 0x1d160b0874491d3 0x1c8436881a70de1 0x1b140f986b88e43 0x249606989ea91f7)) (q (w 0x5a60b081690311 0x107c21083cb0c81 0xdb43ee464182c2 0x2b8a493c161075e) (w 0x1da439386eb01a6 0xac446e492b82c2 0x7cc593872291bb 0x1f5c0f98768929b))))) (q (q (q (q (w 0x1a9e0b086a6929f 0x210e0b0884315c5 0x25ee38481a90f75 0x26563df81a50e55) (w 0x26963af81a50e25 0x1c92475c16111d5 0x142c2c249a9958e 0x27362588bee9367)) (q (w 0x1aca4eac4e90a39 0x124c1e183cf879e 0x5840c349d98336 0x62e0b0818a830f) (w 0x1222209c1610825 0x584242448982c2 0x6260b08188890b 0x112a0c6c1610319))) (q (q (w 0x584224444b82c2 0x111e0b084468893 0x120a243c161090d 0x58420b448382c2) (w 0x10660b08418882f 0x113220ac1610829 0x5841d5444d82c2 0xeb60b083ac8757)) (q (w 0xeba1d4c1610751 0x58443b43af82c2 0x1a8e0b086a290ef 0x246a482c1611209) (w 0x584350491b82c2 0x162e0b0858a8d43 0x2042352c1610d49 0x584354481182c2)))) (q (q (q (w 0x245e0b089168d53 0x268a2e6c1610b99 0x58454549a382c2 0x200e0b08802941b) (w 0x27f2153c161054d 0x58440049fd82c2 0x6760b0819c9003 0x2452509c1611621)) (q (w 0x584591491582c2 0x28ae0b08b1e9447 0x17ea461c1611185 0x5845ca45fb82c2) (w 0x28ee0b08bac945f 0x28f24adc16112b5 0x5845e04a3d82c2 0x20260b088089517))) (q (q (w 0x29254dc16115c5 0x58425f40a582c2 0x243e0b0890e897f 0x6823e3c1610f8d) (w 0x156c34e416182c2 0x122c3e78a408343 0x286e4228a1a8d3b 0x1c4a520c637082d)) (q (w 0x207a146cb1b051a 0x12cc4e3429f853e 0x15444168a1a953f 0xce42f883ae905b) (w 0x122c48989368be3 0x1a7634e8a9f0aa6 0x1d92489c3390831 0x11d63cc872308ea))))))) (q (q (q (q (q (q (w 0x2a961db851b1285 0x5d2563c80d1535 0x10e430e4ad980be 0xa141654435886a) (w 0x10e619883ac8597 0x19256dc07b0759 0xc2429c40658a2e 0x121a28bc5790552)) (q (w 0x62229cc3b308b6 0xecc3de4ae1824a 0x138416089ba95c7 0x156c49a41f983f2) (w 0xd6c27685169377 0xb14210841f0af6 0x148c1058a8c86b7 0x21404383031816))) (q (q (w 0x2c1405e817502ee 0x1b2c09f81990fc6 0x6ac37681a90e16 0x13b60d287290336) (w 0x2bce03f807d0c91 0x23257ac5ad0c99 0x30c0b68b119592 0xbc3f187cf022e)) (q (w 0x2bcc0cc81410c92 0x6a438586cb09da 0x69439481ab0dda 0xdec2ff44ed8336) (w 0x44c0618b109633 0x17c0a087e302ea 0x3b40798af30c92 0x1bb438586cb09da)))) (q (q (q (w 0x6940d581a90e52 0x632089c19b0f9e 0x16a440844ed80f6 0x112a588c18d15e7) (w 0x2d543de4b1f9556 0x5040ba41138226 0x50c2284b2380be 0x2cde10a8916964f)) (q (w 0x2cca3e3c58f0f8d 0x113259fc5c70b4a 0x18fc2264b5b90b2 0xf4c475463f8a66) (w 0x4a61e08128970f 0x28e25a7cb4f1411 0xec41d44b898c6e 0x2e561e9844c971f))) (q (q (w 0x1caa2f5c5eb14e1 0x27ec39b4a719416 0x18f42264ba580b2 0x2e6e5cd85088c7b) (w 0x18a6314880d0311 0x1eea5d6c5910f69 0x7a45d64bbf8b22 0x1e0a5e0c1eb03ca)) (q (w 0x163c3f34bc58b1e 0x2f5e2c887b697ab 0x1d7a5f0c5910f71 0x2adc5d64be78b22) (w 0x92c3bf4bed916a 0x2cf4163857c97df 0x2fd62c887bc97e3 0x1f4a5fdc58f0fc1))))) (q (q (q (q (w 0x6244194bff8b1e 0x163c3864c059032 0x4ac09a885b0366 0x1eac5c08b908367) (w 0xf64127863e90b7 0x2e4633b85088c7f 0x1eca10cc2191735 0x4dc31f4b9b8b22)) (q (w 0x301e2a889d68c7f 0x2d45d682c3103d 0x21a442a853d04f6 0x207e2c886c084f7) (w 0x30140ab887d106d 0x14b4344880d0b56 0x47c17785470932 0x16142bf8be10796))) (q (q (w 0x29544d7844f08a6 0x286c5fa83c70732 0x21f64348bbf153a 0x233c16e821517c1) (w 0x2a7641b8bbf05de 0x163c37780d70ed9 0x2f140d9867e980b 0x7940f48bfe8cff)) (q (w 0x163c3b64bff83d6 0x303e2c787da9813 0x1dfa608c30b1789 0xc343b44c178616) (w 0x30860d18a88983f 0x188a318c6310825 0x188e1e9869b0932 0x1b22611c1b9091d)))) (q (q (q (w 0xbfc5ec4c258382 0xa042888bd8984f 0x2d042c1857f12be 0x2ab42ad857911ce) (w 0x1f2c5a083bf0772 0xee63648bbf0916 0x169a1dfc0810331 0x2f5c157849903e6)) (q (w 0x16443708be717c2 0x1f2e18580588b4f 0x2f82468c8d1083d 0xb7c17782151366) (w 0x2c0c2f785fd0cc2 0x1b845f382af0496 0x32c08288d1106e 0x1f2c4bb841f0616))) (q (q (w 0x16441dc83d30796 0x24d4488857485bf 0x123c0d98c108bdf 0x156c54f4b4190d2) (w 0x27044bf85a6953f 0x32c20e83310a4e 0x169e2f78a9f083e 0x25dc2d38ab51231)) (q (w 0x264a54fc41f020a 0x156c0828a9f0b4e 0x17bc4bb841f0966 0xf4c16f8b410f96) (w 0x41621e83cb0772 0x14f426e88ab0945 0x1a745fa88630aa2 0x169e32f89c685bf)))))) (q (q (q (q (q (w 0x15040538b6d0189 0x6dc4e385570812 0x21a45ea891f091e 0xf2c08282df17fe) (w 0x64422840a78772 0x3164348867091e 0x4164e381a10915 0x29c06281a18966)) (q (w 0x2e8a4c9c3b90796 0x156c1838ab7118a 0x26842bf88b50b0a 0x113c22888a10286) (w 0x3144c988391143 0x29e1dc83cb014e 0x228643488a10771 0x2f5c2a384991181))) (q (q (w 0xcac1f989830aea 0x127c5fa8be10a0e 0x2c1b3886910c6 0x264e28585130702) (w 0x2f044c98a01065d 0x15f2500c8690a26 0x156c0ab858312da 0x17fc5e08869065e)) (q (w 0x2efe2ba88689747 0x20dc5eb868317cd 0x2eb40ab8983103a 0x2efc2a3855d180e) (w 0x127c5008ba30656 0x141c434886317ea 0x142c5f085130a2a 0xce4125865c82af)))) (q (q (q (w 0x12645f38b9f106e 0xc341ee8bf513f6 0xcbc50e8bad17ae 0x135427384e909ba) (w 0x144c2858be102ae 0x21a405383b90a2a 0x95a0abc8a11782 0x130c27d809f0092)) (q (w 0x20143388a9d05b2 0xc6c34486850b56 0x20dc529852d042a 0x2eb417782ff0932) (w 0x16145fa854717c2 0x2f5c4ba89af116a 0x13744b18a1d094a 0x21a426a84e709d2))) (q (q (w 0x207a12bcb9b1782 0x15fc2ad851d1592 0x22840ab82571782 0x55e43483b9014e) (w 0xfba12bc51f0771 0x15fc28ec55b159a 0x139c0ab89370cbb 0x21a41dc825709ba)) (q (w 0x21a413d885084af 0x113419e8bdc84f7 0x1a3c26087ed0fd6 0x19cc2a786990c86) (w 0x126427a88c10cde 0x27ec41b827b17ea 0x128c1fb855b04da 0x13741978bad17ae))))) (q (q (q (q (w 0xee426a84e709d2 0xdb443485631782 0x234c460454f97c2 0x218c5fa836d0932) (w 0xcfc1f7467390d2 0x2f5c4dd84cd065e 0x153c431849f0ce6 0x1454289850b17c2)) (q (w 0x29c1dc82570a0e 0x55c41c8bc110d2 0x142c24f89f084af 0xb7c29383ef956a) (w 0x13361dc886904ae 0x1a2c1c989d517d9 0x294a2a7c86909fe 0x2e7c2a383390a4a))) (q (q (w 0x12640538a9f0afe 0x149c252854f17c2 0x95c16f84cd17ae 0x14961dc815710d2) (w 0x15fc5cf85470c45 0x20e429283b1153e 0x12942a78be117ae 0x95c16f8527099a)) (q (w 0x14961dc815710d2 0x130419c85ef173d 0x13542a3866f0d32 0x126433988c109ea) (w 0x141c2858be106da 0xb7c2668bd70a4a 0x21a40ab883904ae 0x271a0abc0a70772)))) (q (q (q (w 0x12dc46d4257896a 0x6840ab42df9292 0x102c49944b78772 0x123c185867e899b) (w 0xbbc1b68157096e 0x15fc2c18bfb0a0e 0x12dc43383b91156 0x190c5a0844c8a4b)) (q (w 0xdb424c852d0d0e 0x12e4252868b17f6 0xee429389d3014e 0x14942a384b710ce) (w 0x19be25b8b408c47 0xbbc33785eb1821 0xc3460485470b0a 0x17ae29284b710ce))) (q (q (w 0x303c2f5851b0999 0x12dc293849f0c46 0x17ae1dc8157077a 0x100c2f588d110c1) (w 0x2ffc0ab83b911b6 0x30422f5c4b70a4a 0x23444308c051606 0x125c29686890bee)) (q (w 0x236c2f584030d16 0xc3460481670916 0x2ffc24781b7014e 0x55c25b852713a6) (w 0x149629285470772 0xc9c40286671279 0xd5c18e836b0d0a 0x230429684ab0ace)))))))))) (q (q (q (q (w 0x126419c8a530c62 0x131c11d84f6864f 0x18944028671168a 0x1594366423b8672) (w 0xc9c11d86350826 0x308c05383390932 0x303a053c157096e 0x141c28d80a7099a)) (q (w 0x15fc4308bfb093e 0xfdc20183dd1156 0x122c4e383b1077a 0x149c292843d018a) (w 0x55c1dc84b717fe 0x6cc1b68bfc814f 0x155c43385070b06 0x55c24783370cbe))) (q (q (w 0x12dc5fd80a717aa 0x12dc5ff83b9138e 0xc2c25b8bc502ae 0x31428585a6818b) (w 0x12dc5ff80a717aa 0x1b32053c1570772 0x21a424583c30b1e 0x18a41d540c58772)) (q (w 0x113c2288367023e 0x29c03d883282af 0x68606283b90342 0x147a0d9cb3d0ae9) (w 0x8ee06283b909ce 0xcac416888313ad 0xc9e1dc80c50652 0x27cc5d685150a3d)))) (q (w 0x12de1dc80c5103a 0x2f5c252812910f9 0x287425b84dd0a36 0x3141dc832702ae) (w 0x29c41988450342 0x1298762 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458149445197621268733991),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(15,8597119575042276073612),(18,1040455773099180175),(28,596751179678757247349001887889),(30,50780788066544879878111366),(33,247607957051754753504219119631),(44,14362820694),(46,5760867891106229390697611940495370),(50,8892267504963996197003),(53,117660227911766),(75,1085482420772519966),(80,963221926042033300958429331471),(82,74961887142613322904313953),(83,1302657),(88,5756041752418271895585),(93,25942769225122153660684405521167855158816384720922),(95,64383048328715367900954771),(98,2031745),(100,64078972100324597892792456),(122,716156463526002742),(130,136905372762337),(132,7933045807683017572498),(133,963870386017198219),(136,6715331001493094449206),(137,16241279009),(148,67707926536208750071521312),(158,1825580289944514897476308764278790),(167,1080966725577695366),(169,118211594559689),(171,8080619704189144260622),(174,8080619762471717273746),(175,19109680895795185690677187267669344262),(176,74961887142624318423302241),(179,136351656902713),(180,32342160285446053338234894),(181,1612345298024849446),(189,1666466566462398514),(192,123155504037921),(195,1288047087694594070),(196,1288047087694594062),(197,1288047087694561294),(198,1288046537603203086),(199,85772108693537),(201,837755302798901281),(206,10551785325185745502233),(208,1056783),(217,1121523865597943937),(224,15100747921),(225,616567892599247385530509541520),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,74960116142588953004081182),(235,124804368777350),(236,222108060123170),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,194621209362531),(251,1324114369164140550),(252,8892371075658583056529),(255,100066833784966),(256,1932100870829850655),(263,1121523314298642585),(268,2211047588938464956220782579695622),(269,1342130966965346314),(272,1040418382992457758),(273,1085497268072161425),(274,128655344107691),(275,128654404575370),(277,1067478468093370536),(280,16175161461),(281,1062944631224893501),(285,15839338625),(296,11289668611578937106450),(297,133605830647955),(298,282270278373146871828672757766),(299,132507057791188),(301,118210789040295),(302,1121529913046163639),(304,1094477525801844870),(305,837769598330101906),(306,8195009592078595304595242908794914),(307,1089971177462849682),(308,1089973376486105234),(309,16712097980),(314,981884781506158646),(315,134152902312092),(317,73753441132048876070862977),(324,136355684122836),(326,963870386419859479),(335,102266997989522),(336,136904768807138),(339,4722884455657577693222),(349,11437526324480443850790),(351,16711606453),(357,1103483625746530456),(362,301758769300455438),(367,75264672261104051878109396),(371,1094498968963555515),(379,3689623566208507068444),(403,120410886185089),(410,136905372819687),(411,133606368043221),(417,9150548933144977547322),(421,13872528070710125060121),(429,75264487744112170787610774),(440,12765628834200420605963),(441,12175328519691929477130),(450,14429577351),(454,11437499273196134129702),(455,4206308038458818846747),(456,1630361895557636173),(459,111611974123661),(462,1094498968695120058),(468,183623811153990),(469,183623811153934),(470,183623811121166),(471,183623408467982),(476,1966209),(479,48362899542837422277607558),(487,86871888756769),(493,14942159955973921456143),(503,136905439977703),(508,73148646149317537614151818),(509,112443752355270242096021554),(510,931043344366741608341088698420),(511,123615100291544634567647238),(521,1540279456911474758),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(534,1080981568514433113),(538,123314123386405014953541657),(540,183631797157902),(547,1558296054712647754),(548,1558296054712647706),(549,1558296054712582170),(550,1558295504352788506),(554,120410080493651),(560,123314123386407213708361757),(562,1585333595798052896),(563,4722803379867155169302),(564,1094506666551582924),(565,53330340937759),(566,100953940049925980071526414),(567,129207314825355),(568,1504258906229653535),(569,133605092925618),(570,4665484102188652763256395961466894),(571,7859263322892843270280),(577,12987084341976316444752),(578,12987084341976316444704),(579,12987084341976316379168),(580,12987084341976047943712),(584,9039999101135031689382),(589,194620672491619),(590,194621209395299),(591,16242262243),(593,15705358563),(594,16242229475),(595,120410818732179),(598,59928484413474),(600,124806650757288),(601,2040037),(603,127558382706817),(605,128108541304966),(607,74962256289190918019350625),(617,1914089222441812010),(619,132506923581613),(620,197919140266056),(621,197920146923592),(630,157232243359766),(631,1117025214578606248),(632,1117024664621220008),(638,9187577560622870315189),(644,24428519500),(651,9187428909396083916950),(652,134156526633164),(654,75264672265604352098066632),(661,109412029908191688335450154),(667,15237528551830545948698),(668,12987084341976249245728),(669,9187573052623585460403),(673,133605092483219),(678,132506654941329),(679,72846488553454370964586625),(688,1117027414004367540),(699,1121530463137374361),(708,1053965468711075873),(709,3539072),(713,14351864145614343323654),(714,8265127720761850642528),(715,14499438098204019736582),(716,14647012050793696149510),(717,213311967100962),(718,34458075469069042502090770),(719,14942159955973048975366),(720,15089733908562725388294),(721,224856839192610),(722,3449143),(724,3514655),(725,3547451),(726,3383424),(728,132506923581626),(729,3186967),(732,1396149423280898086),(735,3514653),(736,3948040130967558660110),(737,3383583),(741,53175488824959289673200832312542314528),(742,576478346570055702),(743,3318049),(744,1117024664017354841),(745,220458792681506),(746,3187043),(747,14647165200672710262850),(748,11806492700365566509081),(751,2029367051181713702926),(752,576517380843585550),(753,3547439),(754,1396182408629731366),(756,3689623566208439959580),(758,3383607),(759,1121530463808839890),(760,3837386691975114735630),(761,129207784136843),(763,3547447),(764,8633787858466026315806),(765,4722803382066648186909),(766,3416379),(767,120410080534685),(768,15054155518791203438630),(769,2842939),(770,16175169617),(771,1612345298024849463),(772,80273610948709),(776,3547457),(777,3318091),(778,2028448957264014187361744988487686),(779,3318099),(780,3318109),(781,14942313105852063088706),(782,15052993570294320398402),(783,74962256293718157952106630),(786,3481935),(787,3514703),(790,1085496712611577990),(791,247615514018863101733507317766),(793,3449175),(795,3514711),(797,16174915729),(798,1292583126337929242),(799,4243192539749424783379),(800,7932775542222855159822),(801,3514715),(802,129207314407563),(803,247616118703174372530829410332),(804,1089951383434608754),(805,131951194357894),(807,136905036882101),(808,3514721),(809,73450766964291902170104012),(811,1008926173902356513),(812,950361788171845811),(814,75264561558118312076533960),(815,16309387477),(816,11585073225236054728730),(820,36271648855100501573304386),(822,3416427),(824,3481963),(830,1053922586415644778),(832,1117021357562339383),(837,1085496717980942540),(841,10551929453568162258970),(843,1585320401054597151),(844,3449191),(845,12322906983029065572432),(846,136905372737650),(847,2028466291749516060052333485178886),(848,576527280542253112),(849,16926990841650492131688462),(850,3408000),(851,3440768),(852,3473536),(853,4722884453457749278807),(854,981871590655082529),(859,1026919683100868776),(874,684627416971264024),(890,1558304301049856026),(897,810742502202245148),(904,11806492700365767835677),(912,86871888822305),(919,819735405792378934),(921,837749804301860922),(923,963869287847886934),(925,981864992377716826),(927,1008886590141939808),(928,576519582350270546),(930,70372771168288),(932,120410281820299),(934,1414162721943052317),(936,133605831123122),(938,2730433392477196206094),(945,819754099772031030),(952,8265105217604838694970),(956,837768498281513018),(967,1053965468308422689),(986,1008905284121591904),(993,576514084792107040),(995,66526359519264),(997,14362599510),(1001,1116991675178483832),(1012,133605361377478),(1014,196819561537571),(1015,2629919),(1016,38687840084672552508801049),(1017,10551947470165694996502),(1018,708176663915671796788658708502),(1019,2941215),(1020,3449209),(1021,3088705),(1022,8264979067335235330075),(1023,1094503917638443206),(1024,576514084792041504),(1025,576514084523606048),(1026,3481959),(1027,1117015867252736089),(1028,576527279736946744),(1029,614091710584585833374241325254),(1030,3547423),(1031,1080983767806124125),(1032,3506304),(1033,131951864815675),(1034,118210990121095),(1035,10551947470165694996494),(1036,123155906691105),(1037,118211527385238),(1038,136905372393641),(1040,1121530463741853896),(1041,896300930898080210301864984610),(1042,132506923630800),(1043,86446461225662594498912288),(1044,136905506832562),(1045,132506923581642),(1047,7896048723000072126550),(1048,2892097),(1049,123155906568222),(1050,123155503915032),(1051,123157785616442),(1052,123159933100122),(1053,3481903),(1054,1035951071812124711),(1055,4464634531777025081376),(1056,1292563332980850710),(1057,2066283055127843823638),(1058,229),(1059,1117010367546572857),(1060,9150593984536427307062),(1061,1117015865104793657),(1062,14315123807345938333762),(1063,120406859243667),(1064,16712097976),(1065,120410952876179),(1066,136905506963634),(1067,1094504467595583658),(1068,3416411),(1069,6369256037377223101650926905475099),(1070,16175079629),(1071,136905372737720),(1073,16712098024),(1074,2744607),(1077,123155906789409),(1078,8634085096041432768608),(1079,8265123215508995563547),(1080,7932820613957418115208),(1081,118211795402899),(1082,101711335620639),(1083,576478346570022926),(1084,8296213655892576140887563882840074),(1085,15772237997),(1086,4584379233759277629898090475216910),(1087,8966144560948097646746),(1088,3449203),(1089,16175161545),(1090,1121528813870399654),(1091,136351858475181),(1092,616564261504849560192244039702),(1093,30225580726326077035724806),(1094,445884951620042758),(1095,32342455320772237928316934),(1096,16309199036),(1097,1612345298024710199),(1098,3416435),(1099,1360145915297710094),(1100,136349642858551),(1101,1117021362931564587),(1102,16174096465),(1103,8634058074443668545626),(1105,132506923581610),(1106,886401339703400408729478545442),(1107,1933429),(1108,1747463182584586274),(1109,16376537323),(1110,13651108582383788974135),(1111,981870487184031777),(1112,1540213),(1113,120410617634963),(1114,1933493),(1115,1630362445917413435),(1116,1058470170803519626),(1117,1103514963975757970),(1118,16175161552),(1119,892989),(1121,576519580202524722),(1122,1121528812594897041),(1123,48060409819999336426815512),(1124,16711852220),(1125,123709018071197),(1126,60755311652693745165607057),(1127,1085496717980704954),(1130,16710967353),(1131,7674566196924947480715),(1132,1914089222441615402),(1133,1085492869623087313),(1134,1042418960044743255793500348454),(1135,1933373),(1136,133605361377430),(1137,129207314784410),(1138,133605361361050),(1139,16712106153),(1140,8855139787297709064280),(1141,576511335945879578),(1142,2028456387322249135360833805762570),(1143,132506251927697),(1144,127007620407462),(1145,128657559011532),(1146,1878060425422848074),(1147,131956496572573),(1148,7505387856700126030729720984199195),(1149,126456052187175),(1150,136905372786896),(1151,13651113095330943262770),(1152,13873037025297109286937),(1153,856725236208822016331158601759),(1154,10551803340134145040406),(1155,68916704768357243251392650),(1156,129207784661197),(1157,1085494518957400233),(1158,123705595469969),(1159,4722776342873476685846),(1160,128108541436114),(1161,1540287703248683030),(1162,576493741612089370),(1163,576493191252230170),(1164,126458267320520),(1165,576491542320398358),(1166,14430126215),(1167,15100797085),(1168,15101198369),(1169,14430126151),(1170,576490991020924953),(1171,12323506033797517328398),(1172,14698102867),(1173,10552618574138595016736),(1174,1121530463809020129),(1175,136904701657257),(1176,1121523315976364201),(1177,1044962122311319752),(1178,136905574195431),(1179,16712098028),(1180,13208386729564038815799),(1181,1090000317138518221),(1183,1612416766616289350),(1184,1094492921246490777),(1185,1062978719844090060),(1186,14697521179),(1187,15101173963),(1188,1121528814205984976),(1189,118211795427475),(1190,8486213926214093299735),(1191,131956831862823),(1192,16376094877),(1193,2028466291749552949036331521163270),(1194,247615514129584100224161562642),(1195,13651712138403350593618),(1196,1666466567536140370),(1197,576493741612023834),(1198,3874275677621411282978),(1199,9187559541276088565960),(1200,14698496027),(1201,1121526064889823432),(1202,14698561611),(1203,14697521227),(1204,14429085719),(1205,16711065657),(1206,851282596570955932),(1207,16175161525),(1208,14429085767),(1209,13430860047556111073354),(1211,118211594150041),(1212,8892389114798990295240),(1213,131956428996641),(1214,1089990971021230278),(1215,1089998118048161993),(1216,1085494518957547718),(1217,1085494518957662409),(1218,1121523315976626377),(1219,118210789040281),(1220,127008023060630),(1221,132506990485703),(1222,16175169737),(1223,118210788843673),(1224,1040455773166428295),(1225,4888647568184636471786239052226642),(1226,1117015863494377505),(1227,1094504467595583690),(1228,131957100331051),(1229,133605831139541),(1230,1044962120432017577),(1231,133605830877365),(1232,132507057742034),(1233,183624683593798),(1234,1008906382692761633),(1235,129207314391179),(1236,1053962170175938590),(1237,127558852591715),(1238,916177787583101432530488442964),(1239,1085496717980950733),(1240,62871706699349633019265160),(1241,16175161532),(1242,14429634631),(1243,198468560125986),(1244,103916332474506),(1245,136905372786901),(1246,127008761258150),(1247,127008022642823),(1248,1085496717242679497),(1249,133605830910133),(1250,1089991520709935306),(1251,132506453811412),(1252,1085492869623087264),(1253,132505110683753),(1254,9187573048773214306472),(1255,6936791011218813042841),(1256,14698102859),(1257,136355684163789),(1259,8929278094399113953484),(1260,1085491215858892833),(1261,1441255797023572000),(1262,136904768422005),(1263,127008022716551),(1264,118210788843655),(1265,136904701452405),(1266,1044962122311057576),(1267,1121523866068074649),(1268,12618090908207934595091),(1269,70370891915286),(1270,127008022913159),(1271,120410617389203),(1272,136905372786914),(1273,136904768413877),(1274,15839223981),(1275,15772115117),(1276,16376094901),(1277,16711639221),(1278,576524531696156754),(1279,15772000413),(1281,136904701305001),(1282,136905372819625),(1283,6752269527285920612497),(1284,8892389116999087431892),(1285,1121528809910419486),(1286,12323506031598225670158),(1287,1999021),(1288,16376103021),(1289,86446239585456102966550542),(1290,130306826453197),(1291,6383294111765278867592),(1292,1288079525166710815),(1293,1121529914053001416),(1294,75264598474123358187970760),(1295,15100780689),(1296,30225580694789333429927951),(1297,544988887132012576),(1298,10551929453568162258958),(1299,777460802746696892727100358698),(1300,127006881923177),(1301,544988887400448032),(1302,133605092409491),(1303,316941969902793790093026131999),(1304,133605360902291),(1305,136904701190297),(1306,12618090910408166268950),(1307,5903674262249538740366),(1308,12618090910408166268998),(1309,4722803382066446860314),(1310,16926990841650492131713038),(1311,1950089428668301334),(1312,1932092624492609558),(1313,12765583798204147130397),(1314,116009685147786),(1315,57128644878783260614418486),(1316,28723388447),(1317,14698496147),(1318,1630361895557619754),(1319,8670987648019666911370),(1320,102265185058831),(1322,1008921229120831632),(1323,67707778714526292569571424),(1324,98416425255046),(1325,1058472916629209118),(1326,8966135548799832473746),(1327,1094498968963571890),(1328,73450582456316567458594962),(1329,31133529501157608485175306),(1330,8043748777478558138458),(1331,1040455772025569414),(1332,981868288160776225),(1333,6789122481387425939603),(1334,13651113095330943262802),(1335,118207768813703),(1336,1085462078800461854),(1337,1878064824006098994),(1338,11437499272096421175334),(1339,128107534688406),(1340,1414163272303001639),(1341,1121528814205796553),(1342,1121529913650462902),(1343,129207784546474),(1344,4722884455657577832503),(1345,1080949676435562523),(1346,1080966175754780699),(1347,8265078170719313207327),(1348,1288077324331507737),(1349,4722884429816101527578),(1350,1089970077414260850),(1351,1026944424326987921),(1352,1035914781552861214),(1353,810742502202261534),(1354,1040455773099180166),(1355,1094503917571063974),(1356,1094503917638443174),(1357,157232310509590),(1360,16175161576),(1361,1504261105521393734),(1362,72846451650959024357851345),(1363,136905507045564),(1364,8486321992267675230262),(1365,247615514129579596624601300998),(1366,1026944424327389329),(1367,134156257697949),(1368,1085494518957547689),(1369,7416311777694326096017),(1370,136905372827879),(1371,16174940333),(1372,16174776493),(1373,16712007861),(1374,576519582283071502),(1375,16711852201),(1376,16376078517),(1377,2039989),(1378,134156593750204),(1379,238046415151126),(1380,1085492868750647441),(1381,120410617634973),(1383,16376045725),(1384,1630362445917470779),(1385,5829855740962542395422),(1386,1062978719843827884),(1387,1612345848116207671),(1388,5903665253400882323595),(1389,183623811121183),(1390,16308936861),(1391,15772262588),(1392,10551803340134145040398),(1393,1089994262777045069),(1394,56825306493165181198278796),(1395,136355347628138),(1396,1103507266723184821),(1397,13208386729564038815782),(1398,119860794843274),(1399,576510785049116686),(1400,9150666051479267508390),(1401,2351232),(1402,2891904),(1403,9150688575523980214422),(1404,13651113095330339184727),(1405,1026919682631073959),(1406,133605361377415),(1407,123615100178952994481725446),(1408,1012654900665982928595003260938),(1409,11437499272096421175318),(1410,16174653597),(1411,968361341193633816),(1412,810742502202212376),(1413,1053941280395296874),(1414,1026919682631098536),(1415,981870484633411611),(1416,576477796478664718),(1417,9187564043226314096808),(1418,136905507012792),(1419,1008926170479853643),(1420,1058466319626903691),(1421,963870386016215063),(1422,1053944579600334891),(1423,57491139286466450171145560656651173894),(1424,1035926881885814886),(1425,5903674262249404506251),(1426,711654509138894875),(1427,120410617405597),(1428,1630414672786972714),(1429,1117019163639873575),(1430,1094495120404390089),(1431,15101141191),(1432,9150675064174335721653),(1433,11437373169657520111647),(1434,123155906297871),(1435,576519580135342106),(1436,11437247068317056942099),(1437,1639509283148939306),(1438,134705208270977),(1439,10588822942266880737311),(1441,1035914785915191329),(1442,1504258906229702670),(1443,1441218407722090521),(1444,1044962122311319761),(1445,15100797081),(1446,117570471193471488694116358),(1447,72846451628440475592655017),(1448,15100780697),(1449,64684172933940255078326358),(1450,1843233),(1451,117653515804703),(1452,1121528814205960417),(1453,1878051077896093722),(1454,8966176092743229816966),(1455,117570471175457090184601610),(1456,1116992773615460380),(1457,132506923622569),(1458,16712097961),(1459,136905372278937),(1460,132506251952273),(1461,132506251894929),(1462,1482931),(1463,13283268087715086483494),(1464,132506251944081),(1465,767614100285683726121861111835),(1466,3652703053163916312586),(1467,247607957310049702933336121350),(1468,7504788693721075031212815026634786),(1469,61479228978963046655695383447306911778),(1470,1121529913650503862),(1471,1825580289944514910987658006249487),(1472,1414189110893436978),(1473,1121528813870096557),(1474,616566986052672832370374303944),(1475,4722884447410435317786),(1476,15827824379233628250182),(1477,8412670170694258139277),(1478,100066161770511),(1479,183632468197446),(1480,26039132236),(1481,16711590041),(1482,12765664862997775466522),(1483,8486484144393913065499),(1484,96723215973965199523151904),(1486,1842027227269840925),(1487,123159664664662),(1488,1693423836756484184),(1490,1121513966503526486),(1491,136905372786872),(1492,8043744286519219970071),(1493,133605361377482),(1494,1008905284121591937),(1495,6936754982421794078865),(1496,6863008500583537827867),(1497,7563885732483294199953),(1498,779210707002671249),(1499,55617266144289887205113992),(1500,815239504021635225),(1501,118477903405421912725274630),(1502,6789217058629136621718),(1505,85771571437601),(1507,136905506594969),(1508,13872496536165609562167),(1509,195170025242658),(1510,64684505060910222651138134),(1511,9150404814659709632569),(1512,109416420733220924303040540),(1513,103915124400186),(1515,126458870636646),(1516,131953476337832),(1517,111829881506892948957519927),(1518,122407096840672632358789126),(1519,2028481148239060909712996319707142),(1520,128657893892202),(1521,131951596675105),(1522,86871619936289),(1523,123157517180982),(1524,981883686357368922),(1525,131956831084615),(1526,8892393616199325646977),(1527,1080966172868272179),(1528,9187523506978356928641),(1529,8043618171433854951451),(1530,133055940403314),(1531,9150593984536695742522),(1532,9150566911255912357917),(1536,837753100084658209),(1537,1035914782559707169),(1539,75264672229569507496722636),(1541,55616380669045303061651592),(1542,564549020739889268130908872841),(1545,12323388913819731968031),(1546,5829828728713110102049),(1547,16107429946),(1548,1010189298781447905145468289090),(1549,203417369329699),(1550,73148498570861897797746822),(1551,16107429942),(1552,157236001497113),(1553,15100797073),(1554,16107970713),(1555,1080967826968576168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c49a85511175 0x2d141b38bd71496 0x28942e486250756 0xee41d8812917ce) (w 0x29c41981a1018a 0x144c60341298816 0x26ec26e8949104a 0x259c1d744cd926a)) (q (w 0x172431986250832 0x149651280e30b8e 0x11441b3811f0ea9 0x142c5c24565889e) (w 0x203408f81888acf 0x13041b3866308a6 0x159c5f084990be2 0x159450e8bf5094a))) (q (q (w 0x2f9c19384b709aa 0x13345eb83390a4a 0x3141dc840b0252 0x29c41988450342) (w 0x18ec43e8bec8253 0x287419784a50a26 0x13744888bd707ba 0x207442281a1096e)) (q (w 0x8ea193c0c50772 0x139c4f98bad0a2a 0x3141dc881d064e 0xeba11dc129173e) (w 0x1084229833106ce 0x62c0c480cb023e 0x1a24342880d0c4a 0x283c4738bac864f)))) (q (q (q (w 0x12644158be0896f 0x14b424b89f117ae 0x12da266c0c50772 0x12de2c185790502) (w 0x2f5c502849917c1 0xee417f89f1175a 0x14c2292c497018a 0x17ae35185a792d2)) (q (w 0xb241e588b30211 0xbfc2928bad0a5a 0xaac2f5824b106e 0x20cc193823b17ce) (w 0x15742a381a1014e 0x2e7c25b855117ea 0x2f82084c0c50252 0x12942b383cb14da))) (q (q (w 0x2e9c273891117ae 0xc9c42283b90af6 0x151c0d080a71066 0x2e7c25b855117ea) (w 0x133211dc0c50252 0x268419783cb1326 0x15cc08485850a26 0x156c2a88bf50476)) (q (w 0x2e7c19384b70a8e 0x68406283b90252 0x4260538833108a 0x4a641981a31069) (w 0x2d9c5d68b3d159d 0x4244358b050252 0x41406280a70772 0x41606283b9108a))))) (q (q (q (q (w 0x1724455862508d9 0x271c51283b10ab6 0x1ea43cc87650916 0x79408281a117ae) (w 0x29c0f08a0b103a 0x1bda084c0c50772 0x2f9c093848f037a 0x28940c48ba9051a)) (q (w 0x207408281a10316 0xee405381e11416 0xdb45f0423b818a 0xec424588251072) (w 0x17243128b45075e 0x4140d083390476 0x8ee06283b909d2 0x123c2ad83c30385))) (q (q (w 0x2e7c02c89c70916 0xee427481e5014e 0x281424f41c3818a 0xc9e2748863125e) (w 0xc9c0e1823b0211 0xeba084c3b9018a 0x34c1b6818b10ca 0xcc441c8be717c2)) (q (w 0xb244be89c7106a 0x2814473857b0ab6 0x79408281a10212 0x29c0f08a0b103a) (w 0x3141dc84e910c6 0xee45b381288213 0x123c08480c5014e 0x2eb2084c1090336)))) (q (q (q (w 0x2e4c5d641c3960a 0x2d544358129160a 0x42406280a70772 0x171424c88f48253) (w 0xdb440b8bf50a0e 0x2f8441b826b0b0e 0x2cf44b789fb0606 0x13745828bd7175a)) (q (w 0x4240d080c50772 0x20e405388330252 0x6cc0e1423b820a 0x42406283b90476) (w 0xe443f682188367 0xcf431f84f509f6 0x1d5424c866d0d32 0x17142e382d502d2))) (q (q (w 0x9ec509813517ea 0x2f84251883706da 0x79c59e896f13f6 0x29c41981290342) (w 0x13540d981051072 0x3141dc84dd17ae 0x2e7c32e891882d3 0x2f841b684990be2)) (q (w 0x24dc5fa84a50a9e 0x2f5c0b48bad0a2a 0xee426a84e709ba 0x20e408481a1018a) (w 0x16444374169820a 0xf4c4be8b9e8387 0x20e43aa8331089a 0x3140b4886317ea)))))) (q (q (q (q (q (w 0x70c0c485c510b2 0x4a40d081050366 0x2f820d9c0a71066 0x6cc1b3836d10f6) (w 0x20e406285750ab6 0x28f20d9c169020a 0x2f9c41b82ab0496 0x27cc4fd857d106a)) (q (w 0x6cc5d68b3d17e2 0x3140b4886317ea 0x20cc09481090342 0x14545ac4169814e) (w 0x3140b481e90367 0x2aec58541c38772 0x2d6210cc50b0a36 0x8662458219108a))) (q (q (w 0x3140b4855b1259 0xee40b482570772 0x188444a89568477 0xce42f883af09aa) (w 0x95e1e9836d0932 0x9ee09a863d102d 0xb56590864f0ef5 0xb7e49a89bb05bd)) (q (w 0xf2c1e985ef1749 0x2c8416a855d04f6 0x1a7410c836d05be 0x4a40e180a71416) (w 0x5a411d81a10212 0x1d5216ac3b9018a 0x4d413d805912e2 0xb5412b836d059e)))) (q (q (q (w 0x70c0538a0b0432 0x5a434e81090252 0x9ee06281a10772 0xe4624583b10755) (w 0xdb40c485c90c4a 0x2e941de891888db 0xb5412b82df0916 0x4240e182190476)) (q (w 0x6841dc81690d3a 0x193c37c4257818a 0xef428e42d58e06 0x2f4c24582570b0e) (w 0x9ec236812705aa 0x282c10c823b05be 0x4140d080a70386 0x1a7429381290212))) (q (q (w 0x29e1dc80c502d2 0x15742c1828110bd 0x4a61dc8169018a 0x1e9c09481b317d1) (w 0x4140848169014e 0x1062053c3b9018a 0x129c19740c587a6 0x1dd438886fe820b)) (q (w 0xe4c4a14109814e 0x68c3f8412989fe 0x10c406a841482d3 0x6ce31b84188343) (w 0x189c0c68411075d 0x86653986a48387 0x11340c683a70831 0x676093819c8477))))) (q (q (q (q (w 0x2d5c02c830b0e31 0x9ee46c86a884af 0x16a416ac0a71021 0x32c1d3c18705bf) (w 0x47c3e5871904ae 0xef6564879c8773 0x5b435e846d8126 0xcc3cb81170186)) (q (w 0xce02c83b9105e 0x45a1dcc16d0115 0x24c048816d0046 0x30c1de44a7805e) (w 0xa145a944b78f2e 0x160c25b811d02fa 0xcc172802f094e 0x2f32019c059105e))) (q (q (w 0x6ec019417d85fa 0x182c2f48318894f 0x32c0c586a30b86 0x1e5408e81170556) (w 0xb3c3ad82570e6a 0x1c6403580a702ca 0x17c23644cd80da 0x2f4061879703b6)) (q (w 0x11b60dd8035099a 0xef404983651715 0x8c013811b0416 0x1e5c26680c308da) (w 0x148a011c0350376 0xeec049436589c2 0x2f40ba43bd80d2 0x45c0658a9a88db)))) (q (q (q (w 0x1a5c0618655101a 0x1e7404883b11592 0x1e4c0dd82570f2e 0x8c38c8035121a) (w 0x146e1778176899b 0x168460c451d8632 0x5c020809f027a 0x61c14c829b090e)) (q (w 0x170c2f686510316 0xec428e860b0c1e 0x1e8404884370866 0x45c15582c90196) (w 0x1e1439a8795023a 0x594167875b04ae 0xd448687930376 0x1c64253806b014e))) (q (q (w 0x24425b84cd0046 0x1f2c01a81bb0046 0x5c0be8bae802f 0x8e0dd803300d6) (w 0x5f401189cf0e6d 0x6ec019806b002e 0x8e05387c2802f 0x622019c4c90ae9)) (q (w 0xb2c2bd409f80f6 0x19c4354413d8aea 0x61e05a826682fb 0x160a164c2710b39) (w 0xa445b742cb8aba 0x12de3138810894f 0x15e2266c9b3093d 0x14762ad858313b6))))))) (q (q (q (q (q (q (w 0x5c37d8b9d08c1 0x211c40384650632 0x1cd43ca851d0f42 0x1e5c56482570f0a) (w 0x182c3ce83c30f26 0x200c40085ad0c9a 0x95c3ce83c30f26 0x1e7200bc6bd0762)) (q (w 0x160a28ec017117a 0x1cdc19782fb0abe 0x24e43cc836509be 0x148426a85130a2a) (w 0x1e5c3ad806b0a46 0x1e6c00b879f0f3a 0x29c28e86a9100a 0x9ee1b6827a802f))) (q (q (w 0x1e5c35e8ac90a45 0x211c2748b148a3b 0x13a600b879d0556 0x1e74292c2ff1571) (w 0x13ac28e454f80d6 0x1cdc2c28513065e 0x1e743cb85590aae 0x5e2c1854f002e)) (q (w 0xbec39b84e90e89 0xbbc053854f00d6 0x1bd200bc257002e 0x10c16e406b87a6) (w 0x20442d485cd0312 0x187216ec6a50bfa 0x1a6a274c4250852 0x1a5448044eb896e)))) (q (q (q (w 0x153e52088108a3b 0x7d4263455f8672 0x67c3884567893a 0x15f617d8c268ae7) (w 0x161e15e82c117b1 0x40608081070c95 0x13ea083c0a70d49 0xac43c1417d82fa)) (q (w 0x17c60cf870c8bd7 0x183e3d681350efd 0x188e0f0851509dd 0x25e2314c24b122d) (w 0x25dc37646319592 0x20fc215843b0f3e 0xa242a382ef0806 0x158c08988ab0b0a))) (q (q (w 0x142c186876b0562 0xdac23146358fc6 0x13e424383f704f6 0x148c28383b11592) (w 0x1a341fe84d50a3e 0xbc40ec85d30c32 0x1b2c32687110632 0x16b4308866d0ff2)) (q (w 0x8542c586a50d4e 0x1d3c3e686350fbe 0xc2c3c081130f9e 0xc343b582b1014e) (w 0x2dc436543fd8fc6 0xff61fe87bd0fc6 0x1e444585b91185 0x162c2f085f700e6))))) (q (q (q (q (w 0x1f343c687df042a 0x1f642d881f30f02 0xc343b5830b094a 0xff43f383ef014e) (w 0x1614114850087df 0xfbe1f787e287fb 0x2d342cd82f10b95 0x21dc11e81890036)) (q (w 0x178c2d6860b042a 0x29c2c585ab101a 0x2b8c30e4463851e 0xec419988790916) (w 0x241c1d583af0f3e 0xfdc4d3845106ce 0x220c3188453065a 0x49409886cb0e16))) (q (q (w 0x28640c487af023e 0x162c408880d0c4e 0x1d3c3e6878d00f6 0xfbc39481130f9e) (w 0xc3a2dcc7e3014e 0xfbc394807b08c6 0x1e343e6874f0226 0x118e3c085b90fbe)) (q (w 0x10822dcc3931361 0xfbc39444398872 0x18660dd8ab28b97 0x5ca318c8f70789) (w 0x1ec1d74635828a 0x18fe1b389608c7b 0x2f9437081a30e39 0x195643687b68c9f)))) (q (q (q (w 0x1a9c31989290829 0x31619c80c48cbb 0x1eea331c8ff0e0d 0x100c1fa442d885a) (w 0x2a6c432863c8ccf 0x20640a48ad88cdf 0xf2339c19b10d6 0x205a030c00500c2)) (q (w 0x35c20b467f95e6 0x1a1631986a68d07 0x1212343c3cb0825 0xf7422846898856) (w 0x1a1e19c86868d1f 0x1502115c4b50455 0x14f225ac55707c6 0xcb4234469b8aa2))) (q (q (w 0x1a760d88b2288d3 0x182052c58d0149 0x7945a7406183c2 0x1af6255895c83cb) (w 0x161201cc32b0071 0x6c424746fb8a26 0x57e18f815e8e07 0x23a2318c32b0c61)) (q (w 0x163c46e4735814e 0x2962b180a48b1f 0x18c201cc3c10071 0x3f41ad43c1865a) (w 0xbfc17d84b086b7 0x1cde15887128c63 0x130a3aac0e31225 0xb94228475b8956)))))) (q (q (q (q (q (w 0x1e061ee89c685cb 0x1bfa3c2c367171d 0x47c0bc47938256 0xdb43b94797889a) (w 0x1e7e1c9837c8f33 0x14823d0cc010ee9 0x1e0a286c50d0252 0x1a823d3c6d90572)) (q (w 0x4d437a47cb8566 0x284c5f981888deb 0x58e02881628fb3 0x1ada12ac26f04a9) (w 0x21541358937045e 0x66c0bc886a8fbf 0x1fae39b872a8fcf 0x1f922f5c5eb0ead))) (q (q (w 0x1a2a3f6c7690562 0xd641e3468b8a1a 0x147c29185131592 0x20442d4809e8fe3) (w 0x9ac1178936813f 0x20760dd8870845f 0x2bd240fc07b0e4d 0x3c405b482d814e)) (q (w 0x20ce19c8412905f 0xcbc2ab82e10b05 0x20d6245841d06b2 0x8ae27f822b0a09) (w 0x13fe3b280e30e45 0x1212282c9b90a05 0x2f0c360483797c6 0x13f62aa84fc9073)))) (q (q (q (w 0x296405581d70a89 0x24741bd841f08a2 0x45a2aacbab07ce 0x8aa423c02f036a) (w 0xce427f44fd89fa 0x1caa27fc4150826 0x2ea430c6d10572 0x1bec19740bb86a6)) (q (w 0x10ac57e805886a7 0xa34218855e90cb 0x2f431a48678e32 0x219e43386d08c6b) (w 0x108420f84cb0a2d 0x1982265c0fd058a 0xdb41d545178c06 0x46c14181168c07))) (q (q (w 0x49c59286f88507 0x70a434cb0f0ee6 0x38c35c41c38b52 0x8544ad486d8b9a) (w 0x142c32f81e490df 0x21e65d8875c83cb 0x1b7a43ecb651399 0x29c3c887b10696)) (q (w 0x1c9c0cf87088697 0xb540e18b5a8f23 0x70e03d836d020e 0x228639584310da1) (w 0x1efa459c2851581 0x6a437786cd0382 0xbcc4ad48bb834e 0x6c436648c18256))))) (q (q (q (q (w 0xab42cd48d18e1a 0x84c03985e091a7 0x237606e8b3891b3 0x23f21fec51107f9) (w 0x2732474cab50732 0x21445b284b30502 0x128412944b384d6 0x21461ef841e84a7)) (q (w 0x1b82286c9af0a19 0x1bfa47ac6cf0352 0x23fe47a81ab034e 0x8bc135825d060d) (w 0x12643bd425d933e 0x2aa43b349018efa 0x244e2158802920f 0x12da48bc627075d))) (q (q (w 0x177410d4929814e 0x177605386848437 0x1aba259c22f0965 0x24b60d1868596a2) (w 0x2cb41f38a55089d 0x1fc0798198927b 0x31c14381789287 0x1e52063c00b00be)) (q (w 0x12a43d287cd15f2 0x68c3954287895e 0x6943dd47958dde 0x18dc20a49498e4e) (w 0x8ce119831892af 0x21aa4aec2bd176d 0x82c578496796aa 0x8342784969899e)))) (q (q (q (w 0x1f40cc420d86c6 0x106c52e43638282 0x1374431497194ce 0x2bec258888492eb) (w 0x54e0a98918910b 0x10721b1c1b106c5 0x29343a340338066 0x2dda4bcc1cb039e)) (q (w 0xc44513497d8bb2 0x1ca4492876a9327 0x29c23183ef0612 0x1872231c6ed0356) (w 0x1f0c4018459076a 0x20443288539086a 0xad417a8744886b 0x1c2c09185930b36))) (q (q (w 0x62406680d1143e 0x1b2c406807b13d6 0x1e343e683ef0e52 0x44c053858b0e9e) (w 0xfbe37684630f7a 0xfbc3f18b6b0d95 0x173404e844c88c7 0x1bb64088643025e)) (q (w 0x5dc15582ef0e89 0xe454647298232 0x24c197802700ce 0x1f3c01783bd0122) (w 0x19454640278376 0x14c01b8035065e 0x192402f808f0126 0x30c0608ac9004e)))))))) (q (q (q (q (q (q (q (w 0x1ca40dd87cf017a 0x32c3f183ef0376 0x1ec0c4811f13d6 0x29c40885a90226) (w 0x2e417a805c804f 0x187423081d90b5e 0xecc57f859f0b26 0x18f41d5834d003a)) (q (w 0x2744091809900f6 0x9c38581270f5e 0x1ec4f58189023e 0x20442df85a90c4e) (w 0x29c3e6878d0e9e 0x1b2c23181130f7a 0xd5c2b48668804f 0x9e01385ca8073))) (q (q (w 0x34c2e682d30531 0xa6a02ec58b0bee 0x10c434140658566 0x44e21f83a88173) (w 0x8ee1ea80db0475 0x2d221abcb490a45 0x17ea1f7c8fd09ba 0xb4c48d44638352)) (q (w 0x15a605385cd0e8a 0x16be15c84310f8d 0x23e22e5c1350319 0x11441e5845306ce) (w 0x91c1e885328b9b 0x19dc33c85930bae 0x11400c8509095a 0x178c575823d06a2)))) (q (q (q (w 0x225435488050b16 0x12640be83890d4a 0x91e0b387448033 0x122c4e383df02a5) (w 0x142622183aa87a3 0x98a25bc4b71545 0x107c41a80ad054a 0xedc23983df16da)) (q (w 0x1aba152c48b138e 0x91a1dbc48b0786 0x29c2d64247814e 0xede1db86ea8baf) (w 0x9a2fdc507116d 0x2aac1d44649952e 0x1064334c4290902 0x18dc31383390abe))) (q (q (w 0x137437546799022 0x134426a8bc90dde 0x1a54352c6e70d07 0x1122365c5ad0cf2) (w 0x256a224c47d081a 0xcec1d646ef862a 0x11f4223862f00f2 0x1c2e2148481084a)) (q (w 0x1ca622c845b1099 0x1c2c20c80990891 0x19e2224c3391066 0x12042068b4500f2) (w 0x189c31b86430892 0x44c24144499022 0xdb42b38aaa8227 0x21342ea80a1075e))))) (q (q (q (q (w 0x44c1da83b308fe 0x1aa43218651100a 0xce41e683d305aa 0x1b6c36982d50c4e) (w 0x28637085910dc6 0xa7446980a30b25 0x32c0f988d90536 0xc3420f87a10dae)) (q (w 0x1b8c36d86d30616 0x2f942c585f70796 0x28436e86e10b22 0x1ba445e88368143) (w 0xeb41b6843f0762 0x28403c833d075e 0x164416a86270ca2 0x65c46b40a18dc2))) (q (q (w 0x1b7420f8153160e 0x1b4c25c80a10892 0x2f9447a85910dc6 0xf2c0cd81810dc2) (w 0x16c10886ee8143 0x189c1d48367088a 0x31c34e40a385aa 0x23c1d880a2818f)) (q (w 0xc2c3d085910662 0x2f9403e81410336 0x23d40c0805f0dc2 0x2452051c3cb083a) (w 0x189c1d78315088a 0x22e20cbc24b05aa 0xd9c1b686e90942 0xea616a8627075e)))) (q (q (q (w 0x6640368197004e 0xcc41a286d5027e 0x1b5c0518b070846 0x1644185830d0f42) (w 0x66c3708be511ea 0x28e05086e70796 0x44a085c10b06c5 0x1e4039866917be)) (q (w 0x9c37186d30752 0x189c2d6864d07a6 0xa6a089c5911022 0x1a0c0f78197862e) (w 0xc2c08983310822 0x162c2fb80a10dce 0x1b7436b85ad0d2a 0x23d4051810b0b22))) (q (q (w 0x2860c086e117ca 0x28e10981390ddd 0x44e22d83b30905 0x1ca422383a10905) (w 0x104c00e83330b26 0x18dc321870b082a 0x2044051864d0c4e 0x180a051c5910b5a)) (q (w 0x26cc374874108fe 0x9a1d4c5910dd6 0x189c1d4426b84d6 0x231c0cc806d1022) (w 0x1b4c36a80950146 0x16440cd86e30db6 0x1b2c36e43a997ca 0x32c583802b0052)))))) (q (q (q (q (q (w 0xea4009807f0332 0x1b5c2c886e30da6 0xae5f2819b061a 0xac0bcc05f02f1) (w 0x142c375402b8336 0x11341b686e90b0a 0x47c2c888110c86 0x100c0a9402b8056)) (q (w 0x15fc28f832f09c2 0x1ba20a9c98d0a42 0x54c283850b116e 0x19c437286eb0c76) (w 0xc0c58485910d52 0x4dc48a4153860a 0x54c36e80a30492 0x164437186db0da6))) (q (q (w 0xbbc5f2830d0dae 0x28418587a10056 0x1b845f288f5061a 0x4dc475402b8302) (w 0x23a050c5910146 0x29f4013413780d2 0xcc419c86a482a7 0x32c1e58a450832)) (q (w 0x204434a863708a2 0x1b5c0a185910b5a 0x29d21d4cbe5061a 0x9a208c24b14f2) (w 0xc5c20884459462 0x66403f86d5062a 0x162c1d485f70b56 0xc3436b81430b22)))) (q (q (q (w 0xc2c3d0819b17ca 0x1b74085802b0dbe 0x1b845f288f5061a 0x1fc36a410b8302) (w 0x2c1c20f819907d2 0xea434780c68753 0xac36f81430216 0x66c0c08be511ea)) (q (w 0x297c013410b8dc2 0x18a44a282188753 0x35c3b444498496 0x163424444818dd6) (w 0xede06983b68907 0x111a244c545004d 0x236c290454587a6 0x163644582d88acf))) (q (q (w 0x172a2c8c829004d 0x29c2af45ad80f6 0x1f8455e87b08abf 0x28b401345cb814e) (w 0x13c4105811c8c07 0x7041e74669841a 0x27e053809e8cf3 0x1a7a341c0d70215)) (q (w 0x1aba09cc3b50272 0x177a34fc6b30346 0x177e0e581cd0392 0xdbe099836f0899) (w 0xeaa11dc12f0475 0x215c01346a592aa 0x1b4e569872a8d97 0x9a21f3c3e7004d))))) (q (q (q (q (w 0x156401342698a4e 0x14fe29f80268ab3 0x9a29ec53d004d 0x128401345418a82) (w 0x158629385608943 0x127a130c261004d 0x14d4013449f8a4e 0x99e29382668a6b)) (q (w 0x12121fac52707e9 0x15440134485814e 0x155e2ab80268aa3 0x15c22b7c0a70add) (w 0x29c2b54571814e 0x15b6053856c8ad7 0x9a1efc3df004d 0x149c1f943e387c6))) (q (q (w 0xfb61f6802687e7 0x121a1f5c3eb004d 0x154c0134487814e 0x97e12f80268aa7) (w 0x21da18cc0a70631 0x149c25246d5814e 0x1b6e4728026894b 0x9a36ec0a71235)) (q (w 0x197c01346e5926e 0x11a623480268cbf 0x9a144c5270511 0x1ffc01346ef9336) (w 0x1a8605386a08e17 0x162a3a0c941004d 0x29c353458b814e 0x1aa605386a88d4f)))) (q (q (q (w 0x9a3a7c751004d 0x149c4bf4751932e 0x1e363f480268ed7 0x27123d7c52713ad) (w 0x149c49d47bd8a4e 0x1aae05386aa8f87 0x9a3e6c52713a5 0x29c2ec47cf9016)) (q (w 0xb9e17380268bb3 0x200a3f1ca61004d 0x21fc01347e9814e 0xa9e05382a68fff) (w 0x9a401c0a713f9 0x2bf4013480b90aa 0x200605388009023 0x9a414caa7004d))) (q (q (w 0x2c54013439d873a 0x20de52e8026906b 0x9a42ac0a71229 0x270c013485791c2) (w 0x21fe0538aee90ef 0x9a45bc0a71185 0x2df401348c3933e 0x12462488026918f)) (q (w 0x28ba0eac0a703a9 0x29c5d048d7814e 0x239605389ea91c3 0x256a47ac0a71475) (w 0x29c23348f9814e 0x24560538a8088cf 0x2bda48dc0a71515 0x149c59849258a4e))))))) (q (q (q (q (q (q (w 0x20260538808926f 0x9a25fc0a7097d 0x29c487447388e6 0x24ee2938c1c921f) (w 0x5a20b0c0a702c1 0x29c2f04169814e 0xcde19b80268bc3 0x9a4a0cbab004d)) (q (w 0x163c01346538ca6 0x23ae05388ea8b1f 0x9a2a1c543004d 0x29c29c453b8a76) (w 0x25160538b868a73 0x9a1fcc52707f1 0x218c013469b8d36 0x255650d802690c7))) (q (q (w 0x18a22b9c0a70ae5 0x29c16e4629814e 0x1c46053871085bb 0x9a4adc0a71731) (w 0x29c0be497f9532 0x9ee053827a82fb 0x13aa266c5270999 0x29c34444eb814e)) (q (w 0x1976053865c8d13 0x153a4cbc0a71621 0x29c10c454f814e 0x12d625a80268433) (w 0x9a333c5270ccd 0x29c436422f845e 0x21f643e802690db 0x9a2aac555004d)))) (q (q (q (w 0x2b7401341e583ca 0x1f7e3ef80269337 0x1d12460c0a71181 0x29c4334745814e) (w 0x267e0538b3690cf 0x19fa3e5c0a70f95 0x2d94013467f814e 0x219643280269363)) (q (w 0x236227ec4fd004d 0x224401348d9814e 0x21be053886e9123 0xa1a129c253004d) (w 0x29c21a42878a4e 0x25c64b88026886b 0x9a259c4b3004d 0x24f4013485190a2))) (q (q (w 0x25f6053897c927b 0x61a119c0a70465 0x25d401341878a4e 0x97612e80268a4f) (w 0x1bb202ec0a700b9 0x29c23146ed814e 0x244e053891288c7 0x624bacb5d004d)) (q (w 0xf440134019814e 0x12de05384b687a3 0x44a152c2a5004d 0x29c2244113814e) (w 0x9e5e38026814f 0x5d2224c8130efd 0x132c2bd48138376 0x1efa265c2c506b6))))) (q (q (q (q (w 0x126452649b997f2 0x271615787449387 0x16142c1851315d1 0x126426941eb83d6) (w 0x10ac3d844d38d52 0x9ec3b949cd8f46 0x1df4153877a939f 0x1c942fc8ad093a7)) (q (w 0x9e410c49d58e46 0x162c2d582451702 0x276e0d5802a93af 0xabc4f5c24b0db9) (w 0x27ee375876913e7 0x1a824fec24b133d 0x1ae22a0c5410a8e 0x177451a4a018382))) (q (q (w 0x6240228b94940b 0xd3439485930266 0x36c0708a230046 0xb5432185a9140a) (w 0xe4c2aa88f29427 0x1bda50dc94107ce 0x28043af4a1d834e 0x17c07a4a018352)) (q (w 0x2692511c199011a 0x11b439749a58382 0x21c03e807f0222 0x211a517c08b145b) (w 0x3d40cc811102da 0x28b65168a2f00be 0x4440b680f5108d 0x28b40468a2300be)))) (q (q (q (w 0x28b605e81169447 0x1f403f80f50e5e 0x2ee43b140f59446 0xbc01a8111176a) (w 0x4460cd89a501ea 0x4460888a010ded 0x26960888a1d0dad 0x1b5c0d58a1f0ebd)) (q (w 0x44635c89a50222 0x2a3a4d2c5d70c15 0x22424a4a018186 0x125650081168113) (w 0xb62500ca1f0d71 0xbbc4ad4a1d9136 0x236c5648b051072 0x16140f4828f156e))) (q (q (w 0x162c30885150cbe 0x47c48d48db845e 0x1d14148852e9447 0x1dec3be890115d6) (w 0x28be35388810d32 0x246c298811f08a9 0x20e451744558496 0x2adc462839308aa)) (q (w 0x1a9c4408547160a 0x271c273896309aa 0x2e0c11484a51146 0x149428a858505de) (w 0x283c0f4855b11b6 0x1dd21c9c5150a3e 0x1d140cd81a9091e 0x188a22ac6f90bd6)))))) (q (q (q (q (q (w 0xac420848c58726 0x16ac16c85f71136 0xbfc177858b0496 0x115446d83931572) (w 0xc1417f82ef051e 0xc3a22ac3931572 0x28be1478ab905fe 0x20fc30585370f05)) (q (w 0x123c08c88070466 0x114408f8191032a 0xa3c0f382cd145e 0x8b417f82ef03c2) (w 0x100c20385470452 0x22ac4c687cd065e 0x2ae40f484550a2a 0x11420c8c8db0726))) (q (q (w 0x8ce14785eb1446 0x65448d88470325 0x41422881d7023e 0x66c247883910d6) (w 0x100c20e82330322 0x1324455832f080e 0x1154281850106f6 0x8a4462898d0a3e)) (q (w 0x2ae417782ff060a 0x7a446d83930f9a 0x1dc435041918a2a 0x64e36e824b0f06) (w 0x79c16681190196 0xd2a0cac1e1051e 0x17b431b8695146a 0x201c3418b030bea)))) (q (q (q (w 0x5c0cd81950f42 0x66c2478191051e 0xcac28a8288832b 0x20e41dd85208467) (w 0x79c2b0832f155e 0x1c32144c51503d2 0x92c10c434b9176 0x1a840c98771081a)) (q (w 0xa242038aaf0696 0x5c28a81950466 0x64e0cd848f051e 0x27d40c98547141d) (w 0x197c2b341938a2a 0x2b220cac51503d2 0x65441c85210cbe 0x7a40c98ab9060a))) (q (q (w 0x10144bb41938a2a 0x2b2407b819b0232 0x20e4435852111fe 0xb34182851503d2) (w 0xa3c24781e103ce 0x64e0c98ab90336 0x64c18282b10695 0x6a43ba41939572)) (q (w 0x22dc42d41e98df2 0x1294125891b119e 0x162c2d581e9045e 0xc145c182ef0322) (w 0x16145aa819305fe 0x78458941938a2a 0xa264c589808467 0x1c521c9c60b0e21))))) (q (q (q (q (w 0xfea22acb3314ea 0x168c346866b094e 0x1d12253c2ad0ba6 0x1ddc39884a711be) (w 0x220434c81930a2a 0x7cc45244c98d4e 0x1a9c34c81f30eb6 0x151c29781cd0486)) (q (w 0x145426482ff0b02 0x240217fc6a71102 0x135c2b182ff0a4a 0xbbc3a242ff894a) (w 0x145455c89f50bd6 0xbfc4fa877a8993 0x64c28a828f0992 0x1c14179891a85ff))) (q (q (w 0x227c25344c9972e 0x72c10887a51146 0x198416c82b10256 0x12940c982f30e22) (w 0x162c2d586110496 0x132435388810d32 0x14060c88b0505fe 0x198a29bc4990e0d)) (q (w 0x14542c0854709ae 0xac429b84a68ac3 0xbbc11487451146 0x140437987010ac2) (w 0x1a9c34c88810992 0x64c25282ff0496 0x2d8217fc191160a 0x422264c745156a)))) (q (q (q (w 0x229c29745019096 0x14de3538881092e 0x228c44d82b10e89 0x2e0c11482d90a6e) (w 0xb3c1258ab905de 0x16ac17f81930a2a 0x2e0c26642298b16 0x15b2119c233099b)) (q (w 0xc6430687f9114e 0x147c26a87830bd6 0x15863c987a28a6f 0x2ae417782290a6d) (w 0x64c17f823313ea 0xc62114c28f0a2a 0x8ce158856d0ff6 0x200411989b90991))) (q (q (w 0x2c140c98191051e 0x14841d8851f09aa 0x1efa0c8c5150c46 0x147c26a81910466) (w 0x8a411781930a2a 0x151c28a857e8323 0x237c11481950322 0x49c04f41918a2a)) (q (w 0x17dc2c54127833e 0x65618681108327 0x107a114c0ff14ad 0xc5420842ff87ea) (w 0x13260f8829c8823 0x1f8c1d480ad10ad 0x1cbc0558856815b 0x250422880571022))))))))) (q (q (q (q (q (q (q (q (w 0xa2419740ab87ce 0x12844d7850b0cbe 0x14de28586e48513 0x1a9a2b3c68708a1) (w 0x145c52145819102 0x1dfc38487690892 0x174e193813c8a2f 0x1cfa2f6c2b10631)) (q (w 0x15c0ba460d982a 0x6cc16a404f809e 0x66c027886a8367 0x19862a88820809f) (w 0xcc420d8419002d 0x178220dc3cb0196 0x18dc20d4663842a 0xcbe422832e8837))) (q (q (w 0x32007c845001d 0x2114004400d908a 0x1a0e42289628013 0x2822343c84512bd) (w 0x21144e4468d908a 0x1d6e42287ce8dcb 0x1ffa35bc8450d6d 0x21145564771908a)) (q (w 0x1f3e42289c68f27 0x194a3f1c8451619 0x21145644653908a 0x41642281048ff7) (w 0x1e023ffc84515f5 0x211443e4781908a 0x1f7e42287de9043 0x1fc21a9c84506a5)))) (q (q (q (w 0x211444247f1908a 0xf4642283d0907f 0x3032152c8450549 0x211424a485b908a) (w 0xa264228288892b 0x105a032c0d700c9 0x112c55583a101ca 0x18dc23f83b511d6)) (q (w 0xeb223fc2d50c86 0x8540be43ad8d4a 0x1a963b78321063a 0x18f4422c30b0e2d) (w 0xc6c16a86a50c4e 0xbbc4d946a5863a 0x22b2442c5ed10fb 0x18f218fc31f0642))) (q (q (w 0xc7618e831b1252 0x64456a4845908a 0x1a943c488450942 0x1a9635287890a16) (w 0xc7e3528581063d 0x1c5c18f830b0edd 0x2014354431f863a 0xc84352c4c70b03)) (q (w 0xc7c3c381f30636 0xe54197431b8f16 0xc6c1868758863f 0xc6c18e87168637) (w 0xba4527822a8637 0x14f4244883704fe 0x1c002870b040e 0x9fe32481fd0942))))) (q (q (q (q (w 0x122c29d8aa50eb5 0x1c2c250832b0e9e 0xc744df83f0863b 0x7f4003802904fe) (w 0x1284533427f8c92 0xa8c244431d84fe 0x1d3a190c6490942 0xc7432484a10546)) (q (w 0xa8c12d83f08547 0x2c18e86490642 0xc241bf88b884b7 0x81c25084f10652) (w 0x96c324831d0e16 0x13f44a3832e8547 0x81e10384a109c6 0x81c1518aa51179))) (q (q (w 0x81e38586490942 0x81c3a7825f03a1 0x192413f831d04b6 0x2cbc19742078942) (w 0x81c2508a7f04b7 0xb8447b830684bf 0x14442ab858316da 0x1b2c12f874f1146)) (q (w 0x155c13b425f8942 0xd641e4832f143e 0x97c174848b16da 0x97e103850f0a16) (w 0x143c12f874f04b5 0x122a103c2070942 0x4a625082070252 0x6220ffc92f03fd)))) (q (q (q (w 0x2c02103c0710266 0x1b72066c31b019a 0x148212dc21912d6 0x141c13d425f8ff6) (w 0x15bc2a586bc84ff 0xecc24342a38ae2 0xba61ee832e85c3 0x2fa18ec3eb03a5)) (q (w 0x10412a40bf87c2 0x1a4c512829d1666 0x95618d880d0bee 0x1b743a282710b45) (w 0xc6c0d582af086a 0xe560d387108643 0xc721e4c989065d 0x1eb218ec41f137e))) (q (q (w 0xc72244c02308ba 0x29fc287875106f2 0xc7625086ef0792 0x164a1bcc7ed0e89) (w 0xf2618d807900e6 0xc6c04f804716bd 0x13f6185872689e3 0x8f4168877f09e2)) (q (w 0x26c138859b0792 0x253c3f6829b052e 0x16943e4874b0ed2 0xde4354883b0d4e) (w 0x14ee0d88a3689e3 0x14f618d85a30869 0x9522b8c3090ed1 0x1b542c580750472)))))) (q (q (q (q (q (w 0x151c29f407581c6 0x268c30a4693847e 0x21fc223844d0082 0xf4c21784270c5e) (w 0x5ac3a140418636 0x120a0b5c1c9039e 0x2d7c394442f8856 0x8c2d483b5040e)) (q (w 0x113618d82d50fd2 0x11ec394834f096d 0xc6c476434f8636 0xa41a286488907) (w 0x193c4954029937e 0x6743648709143e 0x1c9c37583090ed2 0x1eb407d810305be))) (q (q (w 0xb7e5148808833b 0x1af20cec19d137d 0x24a456d427984f2 0x21c41048118868b) (w 0x192a104c0bd037a 0x1d120adc15902b6 0x11240b444b78892 0x8dc57041698e4e)) (q (w 0xb5447c85a90c2b 0x1124384877f0e4e 0x56408f862f8f22 0x2b820a3c14702a2) (w 0x23e42d482450086 0x1d2c16a83a710aa 0x1c243bf87270f92 0x10e18d87910892)))) (q (q (q (w 0x18442d58a270631 0x5660a3845082a3 0xe943f443ed87da 0x1b5421686cb8a9e) (w 0x6943ce86eb01aa 0x2d40ac442d8f76 0x1c2e5658790816b 0x207c38bc0e30da9)) (q (w 0x2a14021474f8e4e 0x20ec51088968087 0x1d3a3a8c31b0d52 0xc2c18487690e16) (w 0x5dc3c847598f3a 0x2a43a7830b0336 0xc243b4879d0eb2 0x23923acc1470616))) (q (q (w 0xfa420f870b0196 0x1d6618587270eb2 0x107c3ce80e30ae1 0xc2c39388e50196) (w 0x1d6c185870a8eb7 0x1e443a785708eb7 0xfa43ac879d0602 0x23922b8c30b0eb6)) (q (w 0x35637580d50346 0x1e723a7c4990fb9 0x125206ac72701aa 0x1b240ba80898112) (w 0x3bc02180bd037a 0x15c40a3809501aa 0xe5c22940d587da 0x5dc0ba822d0112))))) (q (q (q (q (w 0x1d32044c0bd037a 0x1e4448285c50bfa 0x2221cbc7270e12 0x1dfc0a38397109e) (w 0x6fc36440898ae2 0x2a140b44397891e 0x38c04486eb072e 0x1dfc06a87690496)) (q (w 0x1e7439383ed0ae2 0x35621687268113 0x2243dd81a511c9 0x5a6393879d01c6) (w 0xdc6058a170b0d 0x1c04186c90376 0x204a041c0ef0016 0x20c19786c900d2))) (q (q (w 0x10c05e80b707ca 0x3540b4876901de 0x15c40a380950112 0x562041c0b507da) (w 0x1042041c08307d2 0x6bc0bb4089862e 0x1d1425b82ef017a 0x2d60a380830ae2)) (q (w 0x8d42cf80e50539 0x76418882d90426 0x1a9c2d281070bfa 0x1b2205bc31b055a) (w 0x1d2c05b40ef836a 0x214c3ce41478f92 0x22405a814702b3 0x17f43bf80950496)))) (q (q (q (w 0x15c435385a5020e 0x307c04180ed07da 0xc3404140b58106 0x32c24081588107) (w 0x1dfc05a808313f6 0x1da2041c3ed0ae2 0x4ac28b40b593d6 0x6dc38487bb028f)) (q (w 0x1c220acc2cf035e 0x1eec53582cf028e 0x2d41558159091e 0x1eb43ce83d301da) (w 0x2ea05acc170106 0x175c3a281478b7a 0x203c0d48487090a 0x4ac22487c90e96))) (q (q (w 0xc6c3d6877f0e12 0x1c0e0808082b3 0x6dc0cc81698016 0x3b404181590f76) (w 0x243404041598616 0xa6a0dac00b000e 0x25d40f781ff0fda 0xe20dbc7690942)) (q (w 0x157c14d8369084a 0x1f5c4a78a0d15ae 0x201416a86270f92 0x1da435385a50d52) (w 0x125c53341ff8636 0x26644938a4d0662 0x16940ff81b70fba 0x1aa435386270ce2))))))) (q (q (q (q (q (q (w 0x1b40da87bb05aa 0xc2c0ac81af0332 0x3b404187ad000e 0x2d641680b50f3a) (w 0x11fa05bc293016d 0x10341d681130272 0x189c07280a3079a 0xc62089c31b05aa)) (q (w 0x1eec05b81130a36 0x2040ac80bd121a 0xc2c0cc877f00da 0x175c305864d01de) (w 0x1d2c04a800b000e 0x3b404187ad0f92 0x25605a87690f3a 0x4ac24480bb08c5))) (q (q (w 0x1c2422484b7101e 0x1dfc3d687c90e96 0x216c40e40b58636 0x150a05ac083016a) (w 0x5a43dd80b50112 0x41c35385fd0b4a 0xc2c0cc877f0102 0x1c2eb85bd01de)) (q (w 0x2543b480ed0016 0x2d2c3dd4095861a 0x25409f8083101e 0x12dc0a38462816b) (w 0x11244bd87350bae 0x1c2405a8c250f76 0x25408f814f027e 0x1eb43e4874b000e)))) (q (q (q (w 0xc7204ac31b0106 0x1c0c36440b581fe 0x1e7424083210f76 0x20c3d687c90e96) (w 0x254375830d0ed2 0x3fc29d86c8816f 0x69c25b40b7816e 0x1da415782cf0e12)) (q (w 0x3be04a86eb061a 0x2f8c089c5d90a79 0x175c30587030f76 0x1c07780b70102) (w 0x1bac3e4874b0016 0x20604187ad012a 0x305a04ac1f300c9 0x3c430140818102))) (q (q (w 0x17b43f78a24816f 0xec1b0849281df 0xeda01dc8710412 0xdb44b941398382) (w 0x53e1f5882e828f 0x16620acc31b111d 0xc6c00141698636 0x69e18d859e8007)) (q (w 0x191a0dac31b0b41 0xc6c30d41b78636 0x82618d884c83ff 0x164a1b0c31b0c39) (w 0xc6c2cb43698636 0xfb618d83fe879b 0xf6a1ffc31b14c5 0xc6c5af43db8636))))) (q (q (q (q (w 0x104618d888a881b 0x1182216c31b1699 0xc6c5bf44618636 0x121e18d8bdc88ff) (w 0x13a216ec31b05b9 0xc6c05d44898636 0x10d618d84348177 0x25f201cc31b0071)) (q (w 0xc6c05044958636 0x28e18d80a28143 0x163200cc31b0031 0xc6c39444e98636) (w 0xc6e18d8a128a2f 0x253c28dca3f0b15 0xcc4337453d8ed2 0xc2c393870b083a))) (q (q (w 0x215c22b80cb06ce 0x56e1f3881102b6 0xb542d4830b1255 0x15c65aa8c250612) (w 0x13f63dd81a509f9 0x189c493830b103d 0x1eb41a4831d05aa 0x161e210833102b6)) (q (w 0xcfc25984bf09e1 0x108427e87bb0b0e 0x198427844bf8ae2 0x67418483410b0f) (w 0x13f40ad8421097e 0x3dc393419d8ae2 0x13f419088e50dd6 0x1eb43a587c90f76)))) (q (q (q (w 0x1da40ce80cb02b6 0x1c9c0dc86c882b7 0x56c247819b11ca 0x56e184819d0196) (w 0x276a0cec17f10d1 0x12ac01c41b988f2 0x206449683ce8073 0x12fe09288f8879f)) (q (w 0x6da27ec24d0539 0x1a5c4d18429084a 0x193435486251002 0xed413c45718bae) (w 0x244c350880908d6 0xf9c228446b834a 0x164e1b482088b1b 0x27a2cbc58115d5))) (q (q (w 0x14a44ab4599823e 0x35c3e586dd05aa 0x1b2c36a40d78566 0x1c5461086d88a53) (w 0x1686542862e8b3f 0x16f616c804705b5 0x68c3dd890d0dd5 0x1c9c3c886c9034a)) (q (w 0x2f4017864a8b8b 0x186e0dd81190236 0x187642a8293074d 0x14ea317c4a1106d) (w 0x69438a464781da 0x1a5e0768a2c8cc3 0x251200cc01909a5 0x10d407546cb88fa)))))) (q (q (q (q (q (w 0xce448b82d481d7 0x1c2e5f787688e07 0x6d20f5c30303d5 0x1b541d38077025e) (w 0x1cb43b08435019a 0x33616a85a9040e 0xecc1d583871001 0xc621c3c2d50c4e)) (q (w 0x94612882b504e2 0x28aa15ac9270f59 0xda428b43ab8a12 0x1ca602481b48a13) (w 0x82239ac3cd1775 0x81c206844d0866 0x23923acc2d50b52 0x30c197475b81a6))) (q (q (w 0x1e1e257859a8edf 0x92c109852f06d2 0x84c20847898396 0x162c2d582db11f2) (w 0x1e2e25089e485b7 0x3260648477083d 0xcba3c8c86f0f71 0x11dc1fa479d867e)) (q (w 0x1c2108021123a 0x29bc0cc88390286 0x98a3e5c19b0206 0x1b2214fc29f176e) (w 0x8408b816f06a6 0x205442888390336 0x29bc0cc87cb0842 0x3223e5c19b0206)))) (q (q (q (w 0x66400388470772 0x29bc5a587cb005e 0x22a064c19b0206 0x6021cdc0910736) (w 0x27f43c743b9891e 0x444064848f0f42 0x66408f830b061a 0x1f2e0cd8103070a)) (q (w 0x140a18aed1195 0x6640648181031e 0x129400287cb1172 0x40c1c2830b13be) (w 0x4dc1bf418f8336 0x123c47f814315da 0xc2c3e588b9031e 0x66c25283850332))) (q (q (w 0x277c0648103000a 0x66c1cd83c4826f 0x1f2e1ef891c831f 0x1a404687fb031d) (w 0x841a087cb065e 0x1fc24788ff13c2 0x4de09b80c90336 0x4dc0cd80c90771)) (q (w 0x4de60187b68193 0x20620c7c6610ee9 0xee6064819b091e 0xbc3278a1f0e41) (w 0xcba1dcc0c90772 0x30c1c288150736 0x193c1dc80fb022e 0x2d540cd881910d6))))) (q (q (q (q (w 0xfa44f740c98192 0x52c22940fb90d6 0x21ac06480fb0c1a 0xcbc01b808a870b) (w 0x13c02983770186 0x66c07d860d00be 0x2064435864f0192 0x214a01bcb55070a)) (q (w 0x1e4c249404f81fe 0xebc198898e81f7 0x1b416a862713a2 0x6ac0858b070332) (w 0x66c02780c90e7e 0x17fa1c2c03716aa 0x66c07b819900a6 0xd8c06589f28737))) (q (q (w 0x4442c6810b0302 0xe141cd87a1061a 0x1cfa1c2c03716aa 0x3dc0cc807d0162) (w 0x3241c288ff1072 0xdc5aa819b009e 0x50c0588594870b 0x13c5aa838502aa)) (q (w 0x180a01bc0c9006e 0x1bfc2b082f31236 0x23fc07b80c90e7e 0x16ac2fb8088809f) (w 0xe162c5854302ab 0xc34088804f0162 0x13e0f480370192 0x125c3c483d90a65)))) (q (q (q (w 0x1c1c53a85f303e2 0x22040d482f10626 0x18a42c586a70bee 0x47c4fe824b1236) (w 0xbbc4cc88f88163 0xcbc1cc85030b0a 0x2144047881b0ff6 0x7a401b88af0162)) (q (w 0x15c08f830d0222 0x1f40cc8055009a 0x23fc07b8839009e 0x140c3c840b18336) (w 0x23c40d832f0732 0x1540268057023e 0x20e4027807d0332 0xbcc0cd88ff01ee))) (q (q (w 0x1560f480b10dfe 0xbcc02a891b10a1 0x44408f80b10dfe 0x13c03e830d0332) (w 0x23fc0f4883901ee 0x128448c404f8336 0xabc4f5839d07be 0xd8c06580f70056)) (q (w 0x1dd4195830d0222 0x21cc39f402b8f46 0x32401580558452 0x892015c04f006e) (w 0x17c07b805b00c2 0x15e0a0836300fa 0x66c015837d00aa 0xcb402780370192)))))))) (q (q (q (q (q (q (q (w 0xf7c04487328057 0x17dc2d5841f07c2 0xc3408880c90b16 0x3dc0dc8a6480ab) (w 0x1860dc8a6880b7 0xac01b805b00a9 0xd8c07b806080ab 0xac027803700aa)) (q (w 0x1560a080c68057 0x16e0cd80f700b6 0x11b2044c03700c1 0x85413f40b1827e) (w 0x29fc1c1867d073e 0x1cec0eb81d30e66 0xdc064819b0162 0x162a063c06906c6))) (q (q (w 0x31c044415582aa 0x13c01b802b00b6 0x1ccc05887a08113 0x32432540c78336) (w 0x2c4030422586c6 0x1a404487fb044a 0xdc015805b0336 0x5541f54061809e)) (q (w 0x2261868111083e 0xb32112c03705fd 0x76c1ae811b0fbe 0x8944c7832f03be) (w 0x22439d81d70372 0xc3401b80c90336 0x214438408986c6 0x1ccc3d080c70a76)))) (q (q (q (w 0xd8c064819b0112 0x13c01b802b00b6 0xe1439f405b80c2 0xc3408880c906c6) (w 0x186027805b0eea 0x18407b80550451 0x13c0cd802b00b6 0x66c09f83be8057)) (q (w 0x3dc06480110192 0x144c36440118302 0x189c21c405b8056 0xe7c1d8806d05aa) (w 0x664025805300b6 0x60407b819b0282 0x14e015804f0022 0x206c53b85230d91))) (q (q (w 0x5d40618053065e 0x440a081990096 0xac0c080f70336 0x27aa008cb55009e) (w 0xf12015c91b0626 0xfd4333832d1156 0x21c4059885a8097 0x12e025831c809f)) (q (w 0x14e18283030019 0xdb431088590f2e 0x17c02585891546 0xf2c503804f0c1a) (w 0x206443583b10336 0xd2419880370cae 0x193c07e83590192 0x3f420f801116aa))))) (q (q (q (q (w 0x12e0088b550c9e 0x12e0258011061d 0x2d543278987061d 0x2484025c04b0022) (w 0xcbc0598bb2809f 0x3c405e894b083e 0x2f4078819b0c32 0x16c01d881880b7)) (q (w 0x3c400880c90336 0x24a01dc01112ce 0x12c0cd8053006a 0x32401d860d00be) (w 0x44027886b1032 0x1f9c0b1808e80a7 0x2064306805f00a6 0x3240cd804f10d6))) (q (q (w 0xec0258011006e 0xdc027864e806f 0x5240bc40118022 0x53a01bc0110336) (w 0x18341308145017a 0x21ac32780110192 0x206418080368077 0xde008803b10d6)) (q (w 0xee06082f902e5 0x12e184826705d9 0x18d43068149043a 0x66c0f3806705fa) (w 0x21ac32780110192 0x12a027c0371032 0xc040cd80110076 0x21ac0a4800b006e)))) (q (q (q (w 0x1f9a005c0110c9e 0x440a4800b05c6 0xd408b400b90d6 0x3c405e803b001e) (w 0x66c005860d028a 0x21ac32780110192 0x2fa005c04f1032 0xd4197800f04b2)) (q (w 0x51407880bd0c32 0x17c034860d10e2 0x21ac40c804f0016 0x44064819b0c9e) (w 0x2e008830b16aa 0xabc53289eb0159 0x460658b070642 0xde2eb860b0225))) (q (q (w 0x15ec58984bb0841 0x9ea01dc2ab179e 0x19f417884ad042a 0x192c01d87451146) (w 0x71c0e981d70016 0xee0ee81db03be 0x47c0a1873b11ea 0xc7c229404b8016)) (q (w 0x1fec12f852314ee 0x192c39d841f07ba 0x66403683870076 0x6c400580110096) (w 0x18240eb87330e5e 0xc2c39f830d038e 0x285c01084208023 0x24081807f0362)))))) (q (q (q (q (q (w 0x2443fd84f08077 0x12e43a282ef04d6 0x266c239803b0062 0x2c53a8297047e) (w 0x7cc03f81b1061a 0x26d426240318326 0xee353869903e6 0xec255831105b5)) (q (w 0x664018811f0026 0x4403f81b10206 0x1b5c01780f48063 0x1d7c3968761006e) (w 0xc3400580310eba 0x6c408181990286 0x21ba018c01100fe 0x1f5410a827b117e))) (q (q (w 0x47c0a189df0f52 0x40c03f81b10332 0x9ac28584f0806f 0x2c16d82ef0b0a) (w 0x293c45c403b8026 0xec31484a50422 0xc3401b89bf0f82 0x66408f81430062)) (q (w 0x44081807f0362 0x277c3b240378616 0x44018830d006e 0x2341dd85868063) (w 0x2c1ef832f00d2 0x84186807f0362 0x125c35240378682 0x10841988037106e)))) (q (q (q (w 0x40c4ef877b03e6 0xdfa01bc30d0eae 0x844e988b90b72 0xdc21084a50662) (w 0x1d5c4ef877b03e6 0x40c0cc81430062 0xc340d8801100fe 0x2ecc19740118616)) (q (w 0x2043fd852314ee 0x4fc0d883e10152 0x3fc20f801101fe 0x101402a40118022) (w 0xd8c07b81b10d3a 0x1e7c02b40218022 0x1a7422884071156 0x6c4010808f0ff6))) (q (q (w 0x17c0a0807d0616 0xf0402a40218022 0xd8c07b807d011e 0x44010805f0362) (w 0x1dfc02e87268023 0xfc2010c2af138a 0xc6005819b08ee 0x16443f086810a81)) (q (w 0x11e42c4830d0ece 0x11f458f80a0806f 0xb5432180370852 0xc2c3be87c50e8e) (w 0x11e42c4800b04ae 0xc2c14f80130f56 0x50c018811f061a 0x6a4383819b1286))))) (q (q (q (q (w 0x162407986c7005e 0x28a018c4790f1e 0xc41e9802b01ba 0x250c08f81430f56) (w 0xc343b387c50e8e 0x6a4383830b0efa 0x2c12b878f0d8e 0xae23c85890336)) (q (w 0x1b7414d81f10821 0x1f142c585f7062e 0xc2c3be830d0ece 0x1c1c1b180cb007e) (w 0x11e42c486c70352 0x1a5a015c02b0cfa 0x4fc05e8ae5010a 0xa04105800e8063))) (q (q (w 0x2140438c0b0a46 0x1f7401880b1045a 0x1c1c01580ed0c8e 0x16243c786c70352) (w 0x1d62007c19b08f2 0x175c326890f0a72 0x1fa444e88088057 0xde17785ec8063)) (q (w 0x26b453a84bd0935 0x196c230845b05ee 0x7642d1861703fe 0x90c2d382988077) (w 0x1d1c458856d0076 0x22542eb86950f8a 0x10dc2c585f7020e 0xbbc215879b0866)))) (q (q (q (w 0x135429187dc8077 0x200445883b10ada 0x1a543a282ef0076 0x1240be403b8bae) (w 0x125c49f404b808e 0x14e250868a809f 0x181a02ac6bd0ad5 0xc6c5c440578b02)) (q (w 0x14a43db405b9492 0x1aac38d405d8abe 0x153a02fc7190e46 0xda202ec05d1522) (w 0x124381406186e2 0x20cc0af80710312 0x18cc31289a3076a 0x8c3f480e1101a))) (q (q (w 0x157c2c586a70d52 0xf4c3b940678672 0x1ff43d140698496 0x1fe1638bbc80fb) (w 0x1a9c34c816b00cd 0x36c0708060810b 0x1d4c1e988d70a2e 0x27343fa872b0fc2)) (q (w 0x164214842b17ee 0x21e1b4866480c3 0x2260e581c90479 0x2892046c0091529) (w 0x6d432d408f967e 0x38c4724093893a 0x28e47087d08143 0x2a640083a30895))))))) (q (q (q (q (w 0x6740bf886b013d 0xc145b187d28163 0x164a05fc9b30606 0xc436a843300ee) (w 0x17ac3c184650eb2 0x21e429c87770e62 0x194403e8135025e 0x30616a85a9040e)) (q (w 0x31e58288b50961 0x1e0c3ab84650eb1 0xb5432885390eee 0x1134206834e8193) (w 0x81c3e8876d0fc2 0x1f1206ec2d50b52 0x3c633b84a9028e 0x9b40ac801d10fd))) (q (q (w 0x1df43bc89cf06da 0x22f41b285070a2a 0xd8207ac7770a42 0xec407a40fd8866) (w 0x1f409787830756 0x16a404f8a9b102e 0x3fe03d82d50c4e 0x196c24d82311005)) (q (w 0xdbc0708589036a 0xf4c11d85ad0dea 0x3fc0058257031e 0x5fc08388590972) (w 0x22416a86370b52 0x40e2c585e300f6 0x1524178823303ed 0xd842cd85db09b2)))) (q (q (w 0x6d41b483cd0cd6 0x7431e41138036 0x99430981a706e6 0x44c44b823d05ae) (w 0x27c54d8131025a 0x1dcc3d88465070e 0x40c3d287a30cae 0x19442f1807b0112)) (w 0x162c44a85a90c4e 0x12e40bf810705aa 0x207 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458149445197621268733991),(1,1805962143481282566),(4,98967590600839),(5,1761313),(6,98967590600843),(7,128649974784033),(8,1008924524702572689),(11,14362787926),(12,284758551601791832739608313890),(15,8597119575042276073612),(16,8855274911776385531929),(17,53332488683552),(18,1040455773099180175),(19,136901345615986),(20,1058472920454586482),(21,20106601917395091085069371887065497631),(24,8891875632415135694880),(25,9187577554025263587538),(27,1441255792728006688),(28,472926894779105337),(29,4746383463504526401792493467656224),(30,50780788066544879878111366),(32,3858483556694910338239653052797115670122872838),(33,8855274911783164207122),(37,58830448975883),(39,1612416774937829446),(41,1085496718316486770),(42,930967483828753349902627930146),(43,56631426211895),(44,14362820694),(45,20106906160968600185674331471334342687),(46,69521499480803324899622934),(47,69521278372114504304230430),(48,258934065163822349791323311469768757400969406971584544),(50,11437526309087280939033),(51,2332732150294759442171190384525343),(52,65893319875754501448589363),(53,12765664871794137030682),(58,4206249493862887456799),(62,8265123232001669980187),(63,9187293788211378331798),(64,16107430035),(65,16107921555),(66,4665238966182449475760085958656031),(67,1625818158386462726),(68,20267163662),(70,69823804974935439404499110),(71,26296202859673312393682958),(73,34458297014635613919461382),(74,11437526317885521584153),(75,1085482420772519966),(79,2147737626),(80,47832447057951),(81,206724829847640),(82,1035928528602734689),(83,8080196385067437056042),(84,104575662479396918909943823),(85,986406528108871734),(86,8338914727845095194738),(88,1008926175781945375),(90,8671010164365583343730),(91,118207768846450),(92,12618117929805699014681),(93,386577386038335467288713041531779894452250),(95,9150670557278253588600),(96,41210956484709903032618051183141183515),(98,12618090917005437362198),(99,1085497267803455645),(100,41209840848158165379289596765569015831),(102,55009703870673182154547225),(106,1080987070233821336),(107,4464630028179209642009),(110,337598991596143347338865185251930189062167),(117,555387015516306246437834652217511396917254),(119,36573216047057574356574222),(120,14316303832913359364172),(122,40047679149443762340739534952520105998),(125,123709286514833),(126,123314898163171308555829320),(127,5030634338628281024408255870533663),(128,1080982120351064202),(129,614091105789585085987336118303),(130,986400482003247251),(131,416),(132,96722330548270654896406560),(133,123155503128600),(136,12214255649),(137,11053888564015691425077620468964590510436822171658),(147,6107160605),(148,1058472921126355058),(155,1035951070201561121),(156,1013389634442616855),(158,1121523862779265176),(163,13430860047556111196236),(168,1072090532096617398152890499104),(169,1121525514999611506),(170,63225878470689),(171,8080619704189144260622),(172,3948053620326769246214),(173,131955825270898),(174,8080619762471717273746),(176,9150620989089882620001),(179,136351656902713),(180,1787947744971800582),(181,196828017123363),(189,1666466566462398514),(190,58830449360938),(195,950359589014364275),(196,1288047087694594062),(197,1288047087694561294),(198,1288046537603203086),(199,1008908581716049953),(200,16174653495),(201,311),(202,10670751777),(203,1396146123605024790),(206,981886983817388059),(208,12618117929806504124441),(211,1823976541990764550),(217,47834259308566),(218,1841990940500246534),(219,30226576990133590396829724),(224,15100747921),(225,481935193746432026),(232,91819019944070),(234,9150404802557564420126),(235,124804368777350),(236,222108060123170),(242,8892389113149185663090),(244,1008908581581832225),(245,132504574402717),(246,194621209362531),(251,1324114369164140550),(252,8892371075658583056529),(255,1824012830304206920),(256,1932100870829850655),(259,1288079523354763275),(260,1747451636638908488),(262,136355549880457),(263,1121523314298642585),(268,63779392602162),(269,1819512527466618890),(272,1040418382992457758),(273,1085497268072161425),(275,128654404575370),(277,1058470170803470504),(279,16711524466),(280,16175161461),(285,104584702257691367991140371),(291,1116992773347049504),(296,792374110107909430037184716818),(297,1058472916428152946),(298,71946777681972486200700469567958466566),(299,14362001441),(301,9186996507748172447766),(302,1121520564311392370),(303,132506990575761),(304,842271545871089778),(305,837769598330101906),(306,8195009592078595304595242908794914),(308,837768498751094899),(309,16711647346),(314,981884781506158646),(315,134152902312092),(316,4317011047288834334754),(321,815239503753166984),(323,1666451723256750181),(324,1085496718316494962),(326,963870386419859479),(336,136904768807138),(337,930967483791859861755208859682),(338,132506252402802),(339,517972787932479526),(346,12323506033806040154126),(349,11437526324480443850790),(351,16711606453),(356,34458075482583139919085586),(357,16711647413),(362,428),(365,3689619063158836772870),(366,2028389531003455741867140741021714),(367,8523287566047618203704),(368,1585320401323008032),(370,120410617651387),(371,1017933926604693618),(372,986406530055766216),(379,3689623566208507068444),(396,175925887434784),(398,1058472920454709362),(403,136905372786857),(407,14228750536),(410,136905372819687),(411,128657559036018),(417,9150548933144977547322),(418,5369282591),(421,136349911810081),(425,132505379864764),(427,1085495069049110742),(429,9187559539076192723097),(433,716158662482206859),(434,132506654998697),(436,1751918947952836614),(444,1117024661197520928),(451,53331481591822),(454,11437499273196134129702),(455,4206308038458818846747),(456,183633541939214),(457,1855515485828022301),(458,1441184320109912089),(459,16107970717),(467,17594266632214),(468,1017933926738837618),(470,6774572423133787505701352387002382),(471,183623408467982),(475,1013393482733314071),(478,8892253969423082332296),(484,213857293451279),(486,1769933346462318598),(487,86871082541087),(488,1085493969134739570),(493,1823976542863245327),(497,120410819158130),(499,120410953375858),(502,15089702383366206349318),(503,1121528813870399702),(505,963886882650996851),(508,70730241085215083955568755),(509,112443752355270242096021554),(510,15772434605),(511,3800479667736824397834),(518,14351814606019314769930),(521,1540279456911474758),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(525,1932160251974828183),(534,14351832620417824284678),(535,12987052816778589241376),(538,15052993577442152284185),(546,120407060537458),(547,1558296054712647754),(548,131953878859837),(550,2028481148239097677074515515138071),(554,767579045237236939775961128998),(560,15052993577442286829597),(561,53332421509149),(562,1585333595798052896),(563,436896997509955606),(564,131957100552306),(565,299612320694526914468918870047),(567,129207314825355),(568,1504258906229653535),(570,4665484102188652763256395961466894),(571,7859263322892843270280),(575,222846737750271085600548470799),(576,1080963976328306711),(577,247614305093047990154204168202),(578,1585320401323098144),(579,14942272559708702466054),(580,15052993577442018517068),(584,9039972078437486870642),(586,6490618679009301973763125131026438),(589,194620672491619),(590,194621209395299),(591,15705333875),(592,129208120270962),(593,15705358563),(594,15436898419),(595,61484056204830836266097729245289046050),(598,59928484413474),(600,124806650757288),(601,2039922),(602,120410818887794),(603,1080966175619743776),(607,270248416054075421),(612,1396146124410241031),(613,1121528263040491673),(614,9187564043226381131891),(617,517973337956999210),(619,132506923581613),(620,197919140266056),(621,197920146923592),(628,777456570030584209828567138310),(629,481941791085092944),(630,157232243359766),(631,1117025214578606248),(632,1117024664419745824),(638,11437499269896189689875),(639,103371643899066700337438802),(640,792356586808438597562869219360),(642,8707921659766699933834),(644,2028481148843671343907465085403142),(646,132506923581645),(651,14315123814493904920648),(652,134156526633164),(653,30790016876566),(654,15201202598604197003289),(658,16174768301),(659,136905372786802),(660,3579064714897765163030),(661,109412029908191688335450154),(666,134705409843314),(667,136905372819570),(668,1585320401255899168),(670,1080990366620385302),(671,134155586650226),(672,7748434218219788238904),(674,12765664863547799822410),(678,132506654941329),(680,16712114290),(681,136905641074802),(682,129207314866290),(683,16443416690),(684,16443154546),(687,56630755123222),(690,8080619698691586121742),(691,12618559319405035716695),(692,2176968032515577339926),(694,1693419988130267192),(695,1693419988130136120),(696,2028481147936829441292492695920668),(697,1441184320109928477),(699,1121530463137374361),(702,131954080440488),(708,1053965468711075873),(709,432),(710,120410952908914),(711,127243907139973097386860582),(713,247613398103517339262421909510),(715,517972787999858726),(716,10402136095),(717,213311967100962),(718,34458075469069042502090770),(719,10552375366564174291002),(720,131953878876316),(721,224856839192610),(722,3449143),(724,3514655),(725,3547451),(727,66526292213785),(728,132506923581626),(729,3186967),(734,1414163272303001611),(735,3514653),(736,3948040130967558660110),(737,3383583),(738,16107421729),(741,9150639022727563444238),(742,7505387888133931411227947395670043),(743,3318049),(744,1117024664017354841),(745,9187564043776405455000),(746,3187043),(747,413),(748,1441184319908610073),(750,343),(751,30238918754318),(752,56628540162062),(753,3547439),(754,1396182408629731366),(756,3689623566208439959580),(757,1116994974383554617),(758,1441218405239021600),(759,1121530463808839890),(760,1116978477548183583),(763,3547447),(764,8633787858466026315806),(765,1630433364417404987),(766,3416379),(767,120410080534685),(768,15054155518791203438630),(770,16175169617),(771,1612345298024849463),(774,8264852994036614610977),(775,1080983769818849307),(776,3547457),(778,10551803346181526118429),(781,72542338285846139801575562),(782,18136064266755552825303066),(783,74962256293718157952106630),(785,136355616964781),(786,3481935),(787,3514703),(788,517946396431958042),(790,1085496712611577990),(791,71032915243979706371031154),(792,124807254859944),(793,3449175),(795,3514711),(797,16174915729),(798,183623408467999),(799,14697455643),(800,7932775542222855159822),(801,3514715),(802,129207314407563),(804,1058472919313989746),(805,131951194357894),(807,123155906756641),(808,3514721),(809,8523382168583935721586),(810,8634112177563386011744),(811,1008926173902356513),(812,950361788171845811),(814,986372986695770134),(815,15839436914),(817,481941788937347086),(819,1103501769634365555),(820,74962256302711064495333524),(822,3416427),(823,333304857480126486),(824,3481963),(825,8264983605023549251617),(828,1013396788047192097),(831,409860003831472142),(832,1117021357562339383),(833,136905037021384),(834,123705595396120),(835,1121528264315732168),(836,12987052816778924843040),(837,132506923581658),(838,1085496718383653076),(839,120410953392282),(841,124252666609715),(844,3449191),(845,136904365981810),(847,86871620321313),(848,66528238829624),(849,16926990841650492131688462),(851,420),(852,424),(853,517970588104065111),(854,981871590655082529),(859,98968060395688),(862,472934040799182882),(869,34760196392147388622708762),(873,9150296712870456139806),(874,17594266599438),(877,120410818691186),(878,30790016974870),(882,132506252378272),(886,409868250168680467),(887,124259244089458),(890,12765628834200420835359),(893,16174915772),(897,56630687907854),(901,1080966177365057587),(904,1441184320109936669),(907,391843406298734606),(916,15089774440959975768070),(922,212942008510136900825406062598),(923,819742001720664094),(927,1008886590141939808),(928,968391028410359922),(930,4026990624),(932,120410281820299),(934,1414162721943052317),(935,1080992561147732067),(936,264949393729511753329133477906),(938,12618036865013211652127),(940,164713282907300587378293729459386179641367),(941,30238717501465),(945,819754099772031030),(949,1040451375120064627),(951,918844285683703957),(952,986400482003206258),(956,837768498281513018),(960,1085491219953017043),(962,183632469254214),(963,213313107951650),(965,8671014676762847412338),(966,120410953269362),(970,1116979579208007713),(972,981886980529414202),(974,1040449725651321031),(976,1008908581313396769),(979,1116994972370288697),(983,8634062632476437217395),(986,1008905284121591904),(990,986405980367044723),(993,1058466323318284403),(995,66526359519264),(998,136355616759923),(999,16175079636),(1001,1116991675178483832),(1004,86446239720617418101612558),(1007,1121520564110164082),(1009,98967590625448),(1012,53332220182560),(1013,1116992773749678110),(1014,136355549462585),(1016,1085495068579233991),(1017,10551947470165694996502),(1019,2941215),(1020,3449209),(1021,132505379938449),(1023,98967590600871),(1024,53332488618016),(1025,63779392733266),(1026,3481959),(1027,1117015867252736089),(1028,66527433523256),(1029,136904365719666),(1030,3547423),(1032,120410952753266),(1036,123155906691105),(1039,16107421711),(1040,136901278662770),(1041,896300930898080210301864984610),(1042,132506923630800),(1043,86446461225662594498912288),(1044,136905036890226),(1045,132506923581642),(1048,2892097),(1049,1540287703315832914),(1050,136904768422002),(1052,123155772473377),(1053,3481903),(1054,1035951071812124711),(1055,9187564043223227007144),(1056,1292563332980850710),(1057,2066283055127843823638),(1060,9150593984536427307062),(1061,1117015865104793657),(1064,118211795402866),(1066,32989308665882),(1067,120410952876146),(1070,16175079629),(1071,136905372737720),(1072,1116979579207491614),(1073,16712007794),(1074,66195551420748845068066905),(1075,64684246675877803252834334),(1077,123155906789409),(1078,6715263409007521685530),(1079,58827899101210),(1082,101711335620639),(1083,124257364779122),(1084,8043618185727237677083),(1085,15772237997),(1086,16175161405),(1088,3449203),(1089,16175161545),(1090,11807001703885046210592),(1091,136351858475181),(1092,616564261504849560192244039702),(1094,445884951620042758),(1096,14295728242),(1097,1612345298024710199),(1098,3416435),(1099,1360145915297710094),(1100,136349642858551),(1101,1117021362931564587),(1104,9150296712869919252510),(1105,132506923581610),(1106,886401339703400408729478545442),(1108,1747463182584586274),(1109,16376537323),(1111,981870487184031777),(1113,1515701),(1115,58827899101234),(1118,16175161552),(1120,50031738830877),(1121,124257096343666),(1123,1121525515335155826),(1124,16711852220),(1126,60755311652693745165607057),(1128,1116981228945211420),(1129,1747451634826797090),(1130,16710967353),(1132,56628808704011),(1134,11437373171306787553299),(1137,129207314784410),(1138,2147737622),(1139,16712106153),(1140,136905372786893),(1143,132506251927697),(1144,127007620407462),(1145,128657559011532),(1148,32989308600346),(1149,126456052187175),(1150,136905372786896),(1151,123155772538913),(1152,8634112156672665083962),(1153,856725236208822016331158601759),(1155,8634112154473641828406),(1156,129207784661197),(1157,1085494518957400233),(1158,123705595469969),(1159,409860003831472150),(1160,128108541436114),(1161,544988887064903712),(1162,517972787932618807),(1167,15100797085),(1169,14430126151),(1170,9150688560678224183411),(1175,136904701657257),(1176,1121523315976364201),(1177,1044962122311319752),(1178,136905574195431),(1179,9150670538033914617971),(1180,13208386729564038815799),(1181,69521278376613707965841523),(1182,8265127751551800180850),(1184,120410953302130),(1185,5903674260600472608903),(1187,15101173963),(1188,131956429013025),(1190,8486213926214093299735),(1191,131956831862823),(1192,16376094877),(1193,2028466291749552949036331521163270),(1194,1121528812595118194),(1196,1666466567536140370),(1197,11807033199946923212832),(1198,55315034689386229911437448),(1200,14698496027),(1202,14698561611),(1203,10604478497),(1204,9150666051479267647654),(1206,851282596570955932),(1207,16175161525),(1208,4685796232327918672635962653196402),(1210,8671010163816297185394),(1212,199027308847139),(1215,1058473471284396146),(1217,1085494518957662409),(1218,1121523315976626377),(1220,127008023060630),(1224,1040455773166428295),(1225,94904883147789598147919914),(1226,1117015863494377505),(1227,17044175241230),(1228,131957100331051),(1229,12147990642),(1230,1044962120432017577),(1231,58827831918618),(1232,132507057742034),(1234,321),(1235,129207314391179),(1236,1053962170175938590),(1237,127558852591715),(1238,916177787583101432530488442964),(1239,1085496717980950733),(1240,16711491698),(1241,16175161532),(1242,14429634631),(1243,198468560125986),(1245,136905372786901),(1246,127008761258150),(1248,1085496717242679497),(1249,13355960682153648021546),(1250,32989040082969),(1253,132505110683753),(1254,9150593986729276547159),(1256,14698102859),(1258,896339319089276680710371368990),(1259,517972786523103285),(1260,1085491215858892833),(1262,136904768422005),(1263,127008022716551),(1265,136904701452405),(1266,1044962122311057576),(1267,1121523866068074649),(1268,12618090908207934595091),(1269,517946396499173398),(1270,127008022913159),(1272,136905372786914),(1275,15772115117),(1276,16376094901),(1278,517972784979566618),(1279,15772000413),(1280,123707273224246),(1281,136904701305001),(1282,517963990832963606),(1283,6752269527285920612497),(1285,1121528809910419486),(1286,12323506031598225670158),(1287,1999021),(1288,16376103021),(1290,130306826453197),(1292,1288079525166710815),(1293,120410953359474),(1294,777501306705948881646967545906),(1295,15100780689),(1298,10551929453568162258958),(1301,544988887400448032),(1305,136904701190297),(1308,12618090910408166268998),(1315,57128644878783260614418486),(1317,14698496147),(1318,1630361895557619754),(1320,102265185058831),(1322,1008921229120831632),(1325,1058472916629209118),(1331,1040455772025569414),(1336,1085462078800461854),(1338,11437499272096421175334),(1339,128107534688406),(1341,1121528814205796553),(1345,1080949676435562523),(1346,1080966175754780699),(1347,8265078170719313207327),(1348,1288077324331507737),(1353,810742502202261534),(1354,1040455773099180166),(1357,157232310509590),(1360,16175161576),(1367,134156257697949),(1368,1085494518957547689),(1370,136905372827879),(1372,16174776493),(1375,16711852201),(1377,2039989),(1378,134156593750204),(1379,238046415151126),(1383,16376045725),(1384,1630362445917470779),(1386,1062978719843827884),(1387,1612345848116207671),(1391,15772262588),(1392,10551803340134145040398),(1395,136355347628138),(1400,9150666051479267508390),(1409,11437499272096421175318),(1410,16174653597),(1417,9187564043226314096808),(1419,1008926170479853643),(1420,1058466319626903691),(1421,963870386016215063),(1422,1053944579600334891),(1424,1035926881885814886),(1427,120410617405597),(1428,1630414672786972714),(1429,1117019163639873575),(1433,11437373169657520111647),(1434,123155906297871),(1437,1639509283148939306),(1441,1035914785915191329),(1442,1504258906229702670),(1443,1441218407722090521),(1444,1044962122311319761),(1445,15100797081),(1448,15100780697),(1450,1843233),(1456,1116992773615460380),(1457,132506923622569),(1459,136905372278937),(1460,132506251952273),(1462,1482931),(1463,13283268087715086483494),(1464,132506251944081),(1465,767614100285683726121861111835),(1466,3652703053163916312586),(1468,7504788693721075031212815026634786),(1469,61479228978963046655695383447306911778),(1472,1414189110893436978),(1478,100066161770511),(1479,183632468197446),(1480,26039132236),(1481,16711590041),(1482,12765664862997775466522),(1491,136905372786872),(1492,8043744286519219970071),(1508,13872496536165609562167),(1509,195170025242658),(1511,9150404814659709632569),(1512,109416420733220924303040540),(1516,131953476337832),(1517,111829881506892948957519927),(1521,131951596675105),(1524,981883686357368922),(1525,131956831084615),(1527,1080966172868272179),(1531,9150593984536695742522),(1537,1035914782559707169),(1545,12323388913819731968031),(1549,203417369329699),(1553,15100797073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda2064c0c90ee9 0x1d9c104836d0dda 0xb542d482070ec2 0xac20680f0822f) (w 0x37422c8465022e 0x25e432885390152 0x62403b83a7040e 0xd4a054c2d50b52)) (q (w 0x70c2c440dd9122 0x5fc005825700a6 0x5fc07f818f026a 0x2d1c36f40f18206) (w 0x22443a0861105de 0x144c568832f0cea 0x125c19f851f0a0e 0x2fa4270890b133a))) (q (q (w 0x14c4cd8b050f56 0x108419f835281ff 0x32c5d481179122 0xac42f6856905de) (w 0x4fe2c586110eba 0x273410a899308d5 0x4fc14780ff00b2 0x14c3d581070bfa)) (q (w 0x1dcc3d287390972 0x1e8c0bf86570f62 0x2c6058810301e2 0x4bc35d83c301e9) (w 0x2c403d809f11ca 0x3d609a809e81e3 0x2da41e740f181e2 0x2c40bf80f10336)))) (q (q (q (w 0x7040b3857281e3 0x1afa07fc6b90dee 0x2d4436f410391de 0x4fe0bf86ad0346) (w 0x16a403d81030fb1 0x2c4078813f05aa 0xbc057810c8163 0x195a057c11d0232)) (q (w 0x2492078c17f027e 0x2672086c58303d6 0x266c3bc411989c2 0xd54151413f960a) (w 0x1e8c4e68bc9085e 0x5063d882b10e72 0x31e28580c70b61 0x5163bf80f50f59))) (q (q (w 0x10dc22641498162 0x5fc2e2402b8056 0x2c60a480b1029f 0x52635d81c10db1) (w 0x57e2c5880d09d9 0x19a2015c02b121d 0x12844bf89bd0ede 0x22ac201845082c7)) (q (w 0x47c3e68883065e 0x1dfc0b9c0b1013e 0x7642a5880282eb 0xfb40d3865b0936) (w 0x269c1e5864b0026 0x4c40968a8508a2 0x5fc27984b9023e 0x27c04187c90e96))))) (q (q (q (q (w 0x1f940ba81730162 0xa24058417382e6 0x5e63bf817582e6 0x224235842d1151) (w 0x38434a85e30146 0x14a404f85d70b16 0x194a0c0c42b00f6 0x60402c41a98dde)) (q (w 0x128425c89090352 0x5e40b987e50162 0x5d43dd417382ea 0xcc41a2417382e6) (w 0x5e62cc845282eb 0x1ec16a86270721 0x5cc058817906ce 0x6a61d8848c82e7))) (q (q (w 0x18ba0d8c24d08fd 0x6e636d83e304a6 0xcbc245835f1691 0x6e40e1c4a11212) (w 0x193c0fc80c68373 0x5cc0bf881910d6 0x31e0b981a50f76 0x44442580e313d5)) (q (w 0x63c12b80c7038f 0x5cc0bf81a50016 0x7f44848162818f 0x1cfc144830f0942) (w 0x66c05889a7088a 0x6940bf886b0c9e 0x5cc5aa80c702e6 0xda43c38802818f)))) (q (q (q (w 0x7f40e8803f111a 0x36c07082a91836 0x22cc5b688810196 0x9dc35388e504da) (w 0xf741f2840300b2 0xcba0b1c3cb0162 0x23cc0b187af1306 0x31c24f80b10f9a)) (q (w 0x241ee8a9482c7 0x5ce0f5832f0ffe 0x5cc19589830f5d 0x127c3e68b0511e6) (w 0xba20b9c49f1216 0x7460a584510e92 0x2c4063817302c5 0x1c34125874c82c7))) (q (q (w 0x23ca0e9c7830eda 0x127c4c187cd05d2 0x2d841d28ae083b7 0x10ac3e384130bd6) (w 0xf2c0ed80591226 0x14040e987cd11e6 0x16a42eb860b0162 0x162c2d582d50c6e)) (q (w 0x2c20eec0c702c6 0x2ba0efc0c703b6 0x2f3c1b283c70376 0xbbc3a282ab02ce) (w 0x101420181eb0b06 0x2c1447987af0656 0x58c0ee81df0f9a 0x2be06380b102fe)))))) (q (q (q (q (q (w 0x1f243ee8113112d 0x2241c38131025a 0x1ec04f88e508ca 0x19342c585e30972) (w 0x1f943bf87bb0bae 0x95a057c0af018e 0x2c0bf818f038e 0x44c0b987ba8227)) (q (w 0x5fc057886b034a 0x267a057c0c70162 0x113c08f83670a56 0x44e1e5821508a2) (w 0xf9c03d89230ac9 0x226c4e884fa82e7 0x27c083811f0cda 0x5fc4ca87e1092e))) (q (q (w 0x1c320e3c0b1018e 0x230c09287d3160a 0x2bc0e3890b013e 0x1f943c1817f132a) (w 0xbcc30e8572838f 0x7762eb860b024a 0xf9c4d08a1b0a41 0x77c050805883bf)) (q (w 0x5fc4ca80af0162 0x1620e3c1c70eda 0x77e06580e310ae 0x164a0e3c1c70fc9) (w 0x48c07083b508be 0x244c01183870242 0x2fdc03d809f11ca 0x2c437c817300b2)))) (q (q (q (w 0x1cc43bb81c7015e 0x1fc408c41218eea 0x48419b813f09c2 0x1dfc06380b1015e) (w 0x2bc0b980b08233 0x16425c81808243 0x4fe0e381190242 0x1ed437081f90d81)) (q (w 0x1bfc4cd8b050b5e 0x16409f809f024a 0x4640e380af0242 0x5fc041815c8233) (w 0x46409f87ba8243 0x9b458287b48233 0x225c18a88b70002 0xa3c25c81f9166a))) (q (q (w 0x1eec2c585e30f66 0x21ac40c8589034a 0x5fc08c864f031e 0x1dc2000c0af018e) (w 0x2be2a6863b023e 0x62a08cc6bd1011 0x5fc187413f81be 0x14fa000c00102bb)) (q (w 0x15645e74173892e 0x6062c285830a2a 0x122c1d881750841 0xd120bac8e50196) (w 0x122c1d888e5081e 0x10b42cd41c78002 0x1ec0fec1890112 0x1f1c15b88e501c2))))) (q (q (q (q (w 0x5d402c81c70146 0xb542d485d70d2a 0x1dfc3f2858b0bc6 0x122a0b1c00102c6) (w 0xcdc3e741c79436 0x58c105c001018e 0x704375421d8162 0x1f942d782258d92)) (q (w 0x71c10e80590002 0x58e05881630002 0x58c0cd848f0001 0x17ac0928b6082c7) (w 0xbbc1e1874510da 0x16420185830916 0x1f340ed88f30f5e 0x40b180c70162))) (q (q (w 0x7040ee86b8838f 0x1d142f5816716c2 0x6c20edc1630002 0x1b7436a83a70e62) (w 0x59c1db816513d6 0x71c5008b510363 0x58c00080b1087a 0x71c22481da838f)) (q (w 0x28040de81b0838f 0x2c421e848f038e 0x82c0d8c1630002 0x77438441c78162) (w 0x3fe2eb860b01fe 0x28043f681df0ad1 0x58c000877f01fe 0x2d540e380b10362)))) (q (q (q (w 0x240c3ba40018002 0x67404f40b18ee6 0x1e8c58b8b9481ff 0x4c1b4867682c7) (w 0x81c05281470dda 0x1d5c480853906da 0x1cc43c187750efa 0x16a42eb864d0ee6)) (q (w 0x28643d541b185aa 0x24ea0e3c2d50b52 0xaa2059c1610166 0x160c13482ef10ea) (w 0x1c0168667159e 0x1e210841f0166 0xf2c00386f50f45 0x32c16a8643083e))) (q (q (w 0xb542d481c71536 0x2732003c4a50d16 0x16a40bf805d0fe6 0x306c284402d85aa) (w 0x28e41e9806f069a 0x220416a86370cfe 0x1763f480230d4e 0x17439c80670f51)) (q (w 0x190c2d4817f00c2 0x1a9c440828705aa 0x16401680db01c2 0x1f40b1402d8002) (w 0xb5432181c7005a 0x4252868b00b2 0x2a2003c001000e 0x1c3ae875f10f2))))))) (q (q (q (q (q (q (w 0x190c33680ff0362 0x129434582d5020e 0xbcc25f40078002 0x17625285b0805b) (w 0xe040bc40618002 0x1dd43ab80a5000a 0x275c2cd406f8f06 0x2941b487d10fc2)) (q (w 0xe0431e8005003a 0x4c4096845306ce 0x189c472809f023e 0x1a9c4408c1b05aa) (w 0x7f2059c8f30796 0x2cd44eb889703ea 0x2cc3dc87b30f6e 0x16a40bf88f30796))) (q (q (w 0x1bc2c585e305aa 0x400387cd00c2 0x134c16b82dc8167 0x160c2bf82ef0a0e) (w 0x14b412782450a8e 0x241c47983cb0a66 0x1d943b0872d0ece 0x1a9c440806f0166)) (q (w 0x400387cd00c2 0x1be4d28884800f 0x36e00380b38f06 0x36c4558547014d) (w 0x1294451868b0422 0xaa053c0070002 0x7740e586fd0e02 0x2c428081d30c52)))) (q (q (q (w 0x175c305828f033a 0x162c2d582d50c86 0x17b42f486dc8057 0x1cc43c185eb0192) (w 0x182c14787730eee 0xae01581650bae 0xb5432181350151 0x1eac03d86628153)) (q (w 0x209c14780a90f52 0x19b416a85a90056 0xae000817f020e 0x168c0ff846105c1) (w 0x14ba054c2f503b2 0x2a417b854b04e2 0x17b423287c70866 0x1e0c3ba85eb1202))) (q (q (w 0x182c14787770e62 0x1a9c44085d70c9a 0x1a0424c87da8163 0x160c17787450bda) (w 0xf2c29985310a8e 0x22042eb860b11e6 0x1f34058824b0d4e 0x400380a70056)) (q (w 0xae08f85cc800f 0x1cd2053c28f09e1 0x7f4098812d0bb2 0x4c472881f013e) (w 0x182c0bf828f014a 0x178c16a85a90bae 0x102c3e4874b0b16 0x6cc0c287028163))))) (q (q (q (q (w 0x114422983cb06ce 0x162064c339023e 0x1f5c05885d1010a 0x43f2877f0f92) (w 0x400384f1000e 0x1d42003c0070f76 0x4c4096824507fe 0x1d4c3e8886f116e)) (q (w 0x287c36640858fc2 0x228c108802d0e1a 0xb4459d40b1894a 0x168c33d869107f6) (w 0x36e353888105e2 0x12643a987d1010a 0x1e0c05887db0fc2 0x126406d8744810b))) (q (q (w 0x41c33680848163 0x69a042c001000e 0x2143f24045808a 0x1c145a886e6810b) (w 0x5860e086ba81ff 0x1643e6878111e5 0x5fc528859f0fb2 0x16a40b086bb143e)) (q (w 0x586030800705aa 0x58e24c82151045 0x1c1c38286f30e02 0x1ad4361816282f3) (w 0x5e447786c70d8a 0x18400382f305e2 0x58400081070cda 0xb630a802c82c7)))) (q (q (q (w 0xadc16a85a902f2 0x23bc34241798e8a 0x58c3a282b902f2 0x4083866d02c2) (w 0x1860308085000e 0xae437541618efe 0x5e61cb844882c7 0xb616a85a90059)) (q (w 0x58c0168b510e11 0x18404281790e8a 0x1412003c161000e 0x18631d89b306fe) (w 0x1d5c05280050d76 0x175c305850b110a 0x792042c7830c1e 0x1de4307816190ba))) (q (q (w 0x2143ba899b13fe 0x16d40754085833a 0xf340da8a9b08e2 0x16a414780a50026) (w 0xdb406082d50c4e 0x1dec3c187310eee 0x43b9812f0266 0x214307877d08f2)) (q (w 0xd0a042c001000e 0x2d443d387c707a2 0x2143ba860f0f06 0x216003819d0002) (w 0x29400280610d7d 0x182c285888510f2 0xbc40a840058bae 0x4c10a807b03fa)))))) (q (q (q (q (q (w 0x1862f1828f014a 0x103421983870411 0xac42b487c7030a 0x4c4232806110f2) (w 0x19342c587a50e72 0x1eac16a85a90bae 0x4d43d88135000a 0x3ea002c1350f5a)) (q (w 0x40c3d64061837e 0x21409a800500fa 0x160038001033a 0x114c2c683671825) (w 0x1c16a86270ef6 0x11c43ed40858002 0x163402c82d50c4e 0x30608f896106ce))) (q (q (w 0x6141e5841500b1 0xadc0fe84510b1a 0x4c43287c70146 0x175c34a811f014a) (w 0x178c16a86370b52 0x61423a40eb8b16 0x17b42b482d30b1a 0x47c0bf87650562)) (q (w 0x128a07dc5d70c16 0x40e05580ad110a 0x40c02c842b0acd 0x182c08f80eb01f6) (w 0x3ae16a86370bae 0xb5207dc0ff0f6d 0x114c1b380fb0402 0xf2c1f380590342)))) (q (q (q (w 0x1c00080eb08a2 0xb5431b8125023e 0x1408f80850182 0x7f2075c001000e) (w 0x6dc20086a1056e 0x11441e58413069a 0x19741c5818501c2 0x10ac48986890146)) (q (w 0x49421e858d00b2 0x16a42eb86950c9a 0x162c2f182d50c6e 0x1408f80850182) (w 0x1eda07fc001000e 0x6f435741038192 0x2a0c081848f00c2 0x1640d083e30002))) (q (q (w 0x11441e5800707ce 0x3fc16a8637023e 0x1408f80850182 0x27c0758001000e) (w 0x1b9c0e086c4800b 0x29dc3f840078f6e 0xbbc37d8421065e 0x11e42eb860b0bda)) (q (w 0x1eec09c86c8810b 0x13c41240c18ed2 0x24f445e404f8d16 0x3fe32f87ce81d7) (w 0x20ca081c5d50a2d 0x16341e580590856 0x384020412588a2 0x1aac19c823b018a))))) (q (q (q (q (w 0x190c31b86270b52 0x2654000813705aa 0x6943d9873d02fe 0x195c002800b04ae) (w 0x2d0a020c00502fe 0x67c3628705121a 0x145aa8040818b 0x4d61b687028083)) (q (w 0x13c04887b900da 0x13e19c86a70d32 0x13ac2ab88ab0b11 0xd402783b10ff6) (w 0x66c582899b0f6a 0x195c4b3800b04ae 0x6940bf88190c9e 0x4dc02081a50f76))) (q (q (w 0x2d54002817f0002 0x32412b4041800a 0x13e0bf81370016 0x1832048c5a909d9) (w 0x113c23b814b005e 0xd9c3de84531496 0x24406581830e06 0x21ac32782d50336)) (q (w 0x4dc020804f1032 0x2c12b817f0002 0x5c44d94091800a 0xf2c04588f308a2) (w 0x95c0c6841900da 0xef431b85a90016 0x5b408a408b8336 0xd9c1608a8708a6)))) (q (q (q (w 0x2d1438181110762 0x22c065818301c6 0x2444cd87b5006a 0xb54313819b160a) (w 0x13c40c886b0c9e 0x4dc0d283390082 0x2c12b817f0002 0x140d287bb000a)) (q (w 0xd40bf80c4806b 0x113a000c001000a 0x10641e5848d0f0a 0x60c0d48b44809f) (w 0x95c0cd8339009e 0xb5431b86270016 0x10400280350002 0xcba002c3350003))) (q (q (w 0x44c288e91376 0x4002849f07de 0x23f44dd87fa800b 0x40028526806b) (w 0x1dc09f4041828a 0x22e19e863c809f 0x81c0a3867706d2 0x16a4313866d0a72)) (q (w 0xdb408386ed0c9a 0x24043be85d705aa 0x1a2c07a87310ef6 0x402084b3094a) (w 0x9141c384ac8123 0x16ac03d8b8115a2 0x1eac24c80db0b16 0x1ce43b985630d16)))))))) (q (q (q (q (q (q (q (w 0x19b43d484a50f4a 0x2440208001020e 0x1dfa020c0010966 0x1043d6804101ea) (w 0x10403e809e8083 0x2f641bd887a8083 0x20c4f682bf0c96 0x1f600080411406)) (q (w 0x74403181c5003d 0x1b2404189910c96 0x1a1c24f84cb0762 0x7e000817f09c6) (w 0x144026803d0d91 0xddc0e88453038a 0x24c44c8817f0c96 0x1041f480010d0e))) (q (q (w 0x132c271801f02ae 0x1f424f804100f6 0x127c1508001000a 0x7e002800100fa) (w 0x168416289a70c35 0x2a2406586c90dd6 0xb542d4817f11ca 0x14020800100b2)) (q (w 0xddc343403d803e 0x35422983f9041e 0x27c0bf811f0106 0x104000801f007a) (w 0x12cc0004005800a 0x9cc256401f800a 0xd9c296853309ea 0x240422884530796)))) (q (q (q (w 0x1a3c3fd88bd0efa 0xf635388810e62 0x11c407087290911 0x1aec01e805900ce) (w 0x23941c3811f0132 0x1ddc0bf8a51013e 0x1dec16a86270e62 0xd4a01ec1070cda)) (q (w 0x18f2026c2ef1192 0x32c2298367136a 0x27c4728627023e 0x7dc44b405185aa) (w 0x114c1b387030faa 0x3840b583cd0bb6 0x178c08f8131025a 0x162c04f88e50d32))) (q (q (w 0x16c402880590d4e 0xf4252828f00f6 0x1462448066807b 0xf600f803d0081) (w 0x1f2437580d10929 0x1ec04f88e50112 0x162c30585e306b6 0xf43bf80010bae)) (q (w 0x1f240284063803e 0x1b540c480e107da 0x19e16a85a9070e 0x1440b283b30ae1) (w 0x27a40bf87c90086 0x6d416a86370672 0x27a4033807700e2 0x1f5c16a86370672))))) (q (q (q (q (w 0x164353869902d6 0x10f401e877f00c6 0x283201ec01f0082 0x189c2d481890c7e) (w 0x15442f7404385aa 0xcc43c6405187ce 0x215c1b380cb0cde 0x18f2031c3e708ae)) (q (w 0x108c198894106ce 0x144090814b0202 0x47c0c485c90c4a 0x14603d83e700c6) (w 0x139c3ef82c31069 0xcdc12e89550606 0x154429b85830946 0x1ec02880590086))) (q (q (w 0x10401e801f0002 0x1ee432a802a803f 0x12943ba85b1013e 0x1043dd86a71102) (w 0x7c00281070cda 0x1302002c0010966 0x241c19c80b111aa 0x158c3b287610ece)) (q (w 0x7e353869902d6 0x2222002c00502b9 0x107406581ef0796 0x138c19f898909a2) (w 0x15e40b7896c8057 0x1a3c1ee84090a22 0xcbc341855b1192 0x1064848985007b)))) (q (q (q (w 0x14cc2a383cb0065 0x28542bf40338a5e 0x14cc2a383cb0a32 0xb437b40438a5e) (w 0xcc44e8863c805b 0x10841ee879c80a3 0x154c2bc4063883e 0x1c60f782de80cf)) (q (w 0x1de26f8ab10f15 0x1ee203ec0d70db1 0x128403b400f801e 0x20e0e7809280ef) (w 0x2c12b80e302bd 0x69c10d40918222 0x37c0c285e1008e 0x142c07f404781b2))) (q (q (w 0x13e42a38a108127 0x19b422084430432 0xec447e40c5820e 0x1d7c01188011092) (w 0x125c4b2817c8193 0x34610a80ad07ce 0x35640586590d35 0x20a06bc2630a7d)) (q (w 0x1f43c1408381ca 0x187a03ec0590686 0x2c12b40f583ae 0x406273832e81ff) (w 0x20e30388d90105 0x23208ac3d304b5 0x2f6c250408d8962 0xcc40384121892e)))))) (q (q (q (q (q (w 0x1dfc0aa80a680e3 0x20a09cc4a50b62 0x1f5c4a7853d11ba 0x162c35385f70d32) (w 0x3fc158828f0efe 0x20e2798139014e 0x181421741398fca 0x3ac3fd88bc827f)) (q (w 0x1eda075c50b0cbe 0x1bc09c41458c0e 0x130c26a8aa08297 0x1f6c59586a70d32) (w 0x125c147814b02a3 0x1a820aec1390b62 0x5120afc42b0462 0xac4353815f0d32))) (q (q (w 0x3fc09c85b1092e 0x15c3ed414582ba 0x125c0ae80ff028a 0x2fda02bc1390b62) (w 0x1b42f041458022 0xb6c08f82d70332 0x179414d80cb01ca 0xac42c585f703e6)) (q (w 0x576349829680db 0x58e48f82b1096d 0x16c4252865f0dc9 0x66c02b80830a16) (w 0x135434640838296 0x125c25284c30cbe 0x1f6c2798ae70b62 0xa3c59586a70d32)))) (q (q (q (w 0x15e02b81390106 0x15ec2bc817b1221 0x12bc254852e8107 0x237407283688273) (w 0x23641558083002e 0x1c2c53a829d11a6 0x1f243eb877f129e 0x162c2fb828f0e96)) (q (w 0x15c25986a71102 0x8601081488107 0x131410c84d513b9 0x108420f83310796) (w 0x162c2fb829d0196 0x5a0a4c6a70d32 0x52e06580e310ae 0x15ea0b5c09b0535))) (q (q (w 0x29ea080c0670202 0x20ac3418367171e 0xc3a0b6c9af0a16 0x109401c416f851e) (w 0x5c6303877a8073 0x20a0b6c16d0d15 0x20c02b853700ba 0x176418813e80af)) (q (w 0x2212041c3031525 0x2da434f405d80ba 0x2d4433c413f8336 0x12da0bdc13f02f3) (w 0x1c9c0c1c6c90022 0x6161588057018e 0xac40c285d10f8d 0x58c39341858fca))))) (q (q (q (q (w 0x1f940c28057018e 0x6160aa877e82c7 0x2d2c03e416382c6 0x1c345bd871080fb) (w 0x182c25c84f3017e 0x1a9c44081390bae 0x2cc03787530496 0x1dd2059c16300ae)) (q (w 0x3fc3c185eb02be 0x63607284c8817f 0x4ec0b282650695 0x6340b481a70b76) (w 0x215416c85bd0396 0xf5c2a38ac505de 0x4e429981210a5e 0x1a9c2fb85ab1102))) (q (q (w 0x3fc25c84f30b16 0x4ee2d884970496 0x31c0b180b3017e 0x1f205fc28f00ae) (w 0x15c06387150016 0x4ea03ec0bf0166 0x2cc0b18057018e 0x16c43bf407d80fa)) (q (w 0x2ce02b807d0942 0xa418e80b512e1 0xbc408c40b58942 0xac43a2874b0ba2) (w 0x244c1aa8808817f 0x5c05f87bb0ba2 0x12e405fc2b1051e 0x296c05a84a10b62)))) (q (q (q (w 0xa3c02b807d018e 0x16c43f240b38166 0x2cc02b807d0942 0x2cc0dc81288167) (w 0x15c0638a5b016a 0x572059c07d051e 0x2d62c586a10bee 0x20240f784d512fd)) (q (w 0x279205ac4a1016a 0x1284106897f040a 0x221c10187fe8233 0x17d209dc11b0506) (w 0xa6c3178a670836 0x4ec06580ed01e6 0x66c0638a5b03de 0x12842d881190166))) (q (q (w 0x4ee147805700fa 0x2b54076849101ad 0x25a40f181e10236 0x31c52d813b15e2) (w 0x16c408c80b30336 0xa3c02b807d0942 0x35c40380b481af 0x15c059800b0562)) (q (w 0x2c641f840b580fa 0x3cc061862f01ea 0xaac08d811d01da 0xd2c0d5810b01ae) (w 0x31c52d80b50f7e 0x464059800b0336 0x15c03e84a10b62 0x2cc0cd848f051e))))))) (q (q (q (q (q (q (w 0x1f4015803c80fb 0x156c507402b80ae 0xcba01ec76b065e 0x191428240b3957e) (w 0x2d628783750b0a 0x1f402084970055 0x2714375402b80ae 0x2f644648b9305de)) (q (w 0xa3c4f284e3065e 0x15c03e892f07fa 0x31e56184b08187 0x1f40b780b50186) (w 0x14bc2a388e681af 0x1a9c440877f0496 0x278c29740ed80fa 0x1dfc288824b0d06))) (q (q (w 0x1a9c076888101ae 0x5bc05a80c3092e 0x1b2205ac07d00ae 0xaac0c140c38022) (w 0x143c197855b0af2 0x35c1fe8ad481af 0x120408a40d78ed6 0xa3c5ec87ad1726)) (q (w 0x15c03e892f17de 0x35c1fe828f002e 0x2d403e805702de 0x2ce3b580b281af) (w 0x22043bf824b0065 0x125c03e80570d4e 0x1dfc09087ac8067 0x35c02b8033002e)))) (q (q (q (w 0x1a9c440828f016a 0xce02b807d066a 0xff45f18b9317b1 0xcc02b807d125e) (w 0x2e4c56788fe816b 0x28cc08540d78aba 0xcc02b807d0356 0xf2c59381e881db)) (q (w 0x151c29788030496 0x144434184e30aea 0x1f0c06b80ed0962 0x1a9c44084970016) (w 0xcc14780b5061e 0x22ba076c07d00ae 0x3fc02b81e90242 0x14bc034880281e7))) (q (q (w 0x2aba034c6a71102 0x151c2bb84b10a22 0x35c0d5810b00d2 0x1a9c44080ed01e6) (w 0x15c03e80b5092e 0xca05ac03301fe 0xcd405a877502aa 0x232019c05700fa)) (q (w 0xff44978ac30ffe 0xdfc11540418082 0x364978ac3001a 0x104006850f15a9) (w 0x23c4197400d87fa 0x239c24582030ab6 0xc1a020c4e50af6 0x238c56f816f0286))))) (q (q (q (q (w 0x2b0c00684b10082 0x10603e80570066 0xaac0f7819308a9 0x15ec00b88f11696) (w 0xac271848b027a 0x21ec2ad8375065e 0xcc02081e1141e 0xae147805700fa)) (q (w 0x5c020c54700d1 0x3424b80b311ce 0x15c03e802b051e 0x2d615587448167) (w 0x2b7c17784e50af6 0x1f400680c70166 0x1a400b40d780ae 0x15fc2a3802b092e))) (q (q (w 0x3406380b30a1e 0x1a6147805700fa 0x1a6034800b01ad 0x5c24b8041141d) (w 0x340158069007a 0x36147805700fa 0x1a4006894710f5 0x231c03e400d8066)) (q (w 0x36006828f00ae 0x2872015c74f0fad 0x16ac2eb860b0bda 0xce125800d0b16) (w 0xe3201ec00d0fb9 0x10612588b703e6 0x17dc3bf803d0fae 0x14393403d8b16)))) (q (q (q (w 0x10a010c02100af 0x4b430782f116ea 0x27f445b8b730262 0x92c3ee89990e4e) (w 0x1a9c44085f70042 0x86006858b0bc6 0x1c243f280c3017d 0x12e4147837905e6)) (q (w 0x23241f984508087 0xdb4062854480d3 0x4400b80690f5a 0xbcc38480810d92) (w 0x27f445b811f05de 0xa3c02187dd042a 0x10e12582d50c86 0x22dc17983970e11))) (q (q (w 0x3401e80430fba 0x863bf824b0042 0x5dc20280bd07e5 0x1ac3b9403d88a2) (w 0x10e3be811f0286 0xb2a010c1850041 0x1a640580d504fa 0x1f5c3f2831500d9)) (q (w 0x66c07f87270f92 0x1ae000877f014e 0x1fb43938183017d 0x43bf828f0fca) (w 0x1ec203ec06b0972 0x13ec1b385ff149a 0xbc42d1865b03da 0x104a040c7530fa2)))))) (q (q (q (q (q (w 0x150435e83cb0666 0x2e0411f8241014f 0x16ac40480ff062a 0xb5431b80b38b16) (w 0x1d2c3f287ed0ba2 0x3403e800b001e 0xa3c03584b90efe 0x84259406b8042)) (q (w 0xf22035c06b00fb 0x2e205ec8d30492 0x184384407180e2 0x11a41bc82f30d92) (w 0x1ac3bf8021051e 0x1ac5aa807d001a 0x1864c1810c8043 0xc42d9842b01d1))) (q (q (w 0x179400d80010b36 0x92c36e858b0bee 0x7cc15d401b8042 0x1cc43bb877b05ee) (w 0x1f621587c680d7 0x20f447d8011002e 0x5bc147806b14ea 0x162c2fb82b10e8a)) (q (w 0x514018406b82ca 0x17fa05cc7750d76 0x5c0a087cd0702 0x121c1b4803f00c2) (w 0x166c0ec86290132 0x32c0e481f1046a 0x92c5818a750272 0x1ac25c80b905e2)))) (q (q (q (w 0xb54328816f051e 0x162c2fb85d70d2a 0x1d1417786a71102 0x3424f82b10042) (w 0x1ddc05486f8807f 0x26400d40618e62 0x2c0c4fe87010de6 0x10dc03082f305e2)) (q (w 0xc401d843b0866 0x1d14006803f0212 0x182c16a86510562 0x842c585f70bae) (w 0x1aec0a287c68037 0x1afc2fd8584807f 0xa3c00880ad0d8e 0xf22035c16f001a))) (q (q (w 0x20f42cd889711ba 0x1f439e87b30f72 0xa3c251806b002e 0x162c2fb85e3001a) (w 0xbc417781070cda 0x1d140b7801b007e 0x26ac568406b8562 0x153429186c706b2)) (q (w 0x16141a9850709be 0x34448803f00d6 0xbbc083866d02de 0x6c15880210e8a) (w 0x1ae1e48896807f 0xbcc38380d117a1 0x5c2c2850700c2 0x1f1c03e8433086e))))) (q (q (q (q (w 0xbbc00d803f0212 0x1d14328860b0cda 0xa3c16a85d7020e 0x13a200dc2b1001a) (w 0x236403c859b05e2 0x4400b88dd0792 0xa3c59587530fa2 0x22da01fc6cd0fb6)) (q (w 0x1c341798711017a 0xa3c5958897007e 0x1f843e8878302de 0x175c305889b0ea6) (w 0x162c2d585f70bc6 0x1b32030c00d0036 0x940cc40798022 0x2c0c46881ef0196))) (q (q (w 0x962c585f714ea 0xf40ec84870f61 0x6340128899035e 0xbc408f8079002e) (w 0xcc12589fd05de 0x1e0c0b7828f093e 0x17dc3a987e10fa2 0x184006801b0b16)) (q (w 0x153406e402582ca 0x1d1436682ef00f3 0x924148806a8153 0x162c2f188b70b36) (w 0x940548081055a 0x1f843e8878302de 0x41c336889b0ea6 0x12e4010800d0036)))) (q (q (q (w 0x2bc3d8402580c2 0x2304019895b10de 0x184012870d05e6 0x1f8444d85d70c16) (w 0x34147801b0f06 0x24040b8401b8042 0x9600680ff02aa 0xa6c139809b0b39)) (q (w 0x2fdc0f986a10bca 0xac439887770ef6 0x2ca019c58b0bee 0x3fc0cd80a300da) (w 0x73415885d70d2a 0x1b43db4061916e 0x66c030842b0f66 0xcc18a800f01fe))) (q (q (w 0x1a9c31b8699004a 0x6c005816f05aa 0x2ac44f24033801a 0x10c4a18a67068e) (w 0x84006828f093e 0xcdc3cc84f48087 0x24cc1978507092e 0x342a6851f0c76)) (q (w 0x1aec26a80430042 0x1dd43d081e91792 0x3fc005819b02de 0x1a5416a8643001e) (w 0x34083866d0bae 0x5ca021c01b0066 0x141c45b8ad1047e 0x1862c1857f05de))))))))) (q (q (q (q (q (q (q (q (w 0x1a5421580a71791 0x6b2035c2b10bae 0x76405985cf0862 0x8fc120806b0f66) (w 0x3c07f88b7039a 0x59418a806b8562 0x1dc44e6406d8972 0x4ac2a6863b0166)) (q (w 0x21bc03581cd023e 0xac400780ff116e 0x1b441c83150972 0x4019804302aa) (w 0x6c01082d50c6e 0xfc44b4033801a 0x17dc2f1828f1656 0x226c3c1858b0b56))) (q (q (w 0x155c030403f801a 0x5542a6863b065e 0x1e0c366834b007e 0x3c083866d0066) (w 0x5bc010800d0036 0x6e5b886ba801f 0x1c4448f8b710d61 0x5bc2eb860b0036)) (q (w 0x6e1588021001e 0x3c0b78c230d99 0x3e0078b550036 0x136a00dc24305ed) (w 0x6c14b4033936e 0x6e2c585f70e8a 0x1d1400d82f51149 0x1cc42b18901094e)))) (q (q (q (w 0x220434c81f30eee 0x343bd800f0d4e 0x3414784a300d2 0xc9c589403f801e) (w 0x10c24f88628087 0xa3c01f806b89ba 0xfe0078021001a 0x1342ff83290701)) (q (w 0x121c50587a906c6 0x8e40ec862903fa 0x1b1438282f1046a 0x7240f981f10196) (w 0x29d458187110e8a 0x178c2eb860b0322 0x4e42c585f7101a 0x8435388810496))) (q (q (w 0x136006800f007e 0x23741b483110b79 0x234c0a4801701ca 0x7cc020829d0e8e) (w 0x162c2d585f7051e 0x1a9c440824b0272 0xc4445b40418556 0x92c02680410faa)) (q (w 0x1a4007803f001a 0x3c006828f0946 0x84006828f00d6 0x127c021403f801e) (w 0x84007800d051e 0x1a9c34c80248083 0xa3c2518069007e 0x104006c00f001a))))) (q (q (q (q (w 0x3c00684dd10c6 0x1c4032400d8042 0x18dc2c585f70566 0x2b84367400f85aa) (w 0x118c05d84848043 0xbcc388845d0256 0x182c16a86510b7e 0x343b440258bae)) (q (w 0x10602b830d007f 0xfc18683970b41 0x1ec010403f8082 0x171401f40219512) (w 0x13600681948083 0x2a4a01fc03f0082 0x3e44ae8623140e 0x3438980a5005e))) (q (q (w 0x1cac01f8b510e3a 0xaf4466402f8002 0x7e455c8a9303d6 0x401f800d0e26) (w 0x10418280828083 0x4389802f03f2 0xc2017c03f001a 0x1cac477871d0da6)) (q (w 0xfc017804190c2 0x6ec020402f8002 0x1acc000803f005e 0x70438e402f8002) (w 0x8c1d980fc8083 0x1c7423284611456 0xadc35985a30382 0x1cac16a87450ca2)))) (q (q (q (w 0x1c54179871f0e1e 0xbcc3a288610002 0x438a802f0de2 0x15e2d18460805f) (w 0x1c0c18a804911f1 0x16dc001821300e6 0x18dc419809d01ce 0x3fc00682d50abe)) (q (w 0x1c74052842b0026 0x1c5400687130e56 0x1c8c01780ff0e1e 0xbc0bc810f0002) (w 0x19609f864e8027 0x4e017803f0026 0x57c26a849f06ad 0x1cac215803f1012))) (q (q (w 0x2c07f83170002 0xe3a034c0010e3a 0xc5445b886f04e6 0x1a411083170d42) (w 0x1cac006871d0856 0x407f871f0e2a 0x194009802f02f2 0x1d5a000c03f005e)) (q (w 0x4e5a8800d005a 0x1400982c510bd 0x12009c03f0002 0x287c357402d82ea) (w 0xb542d480211512 0x4c16a85a90b3e 0x160168059000a 0xdac45b826f0959)))))) (q (q (q (q (q (w 0x85405884fb01b6 0x16c439285f913aa 0x1c3c38a8563007e 0x41c33687230e3e) (w 0x400284b3094a 0x861178a0a8027 0xfc505809711f9 0x1600280010026)) (q (w 0x126456889cb0981 0x16c40c7803f0b12 0x4dc19c8b450762 0x19b416a8627094a) (w 0x3fc3548805020e 0x123c01f800500f6 0x282a009c0050336 0x4c01f886b160a))) (q (q (w 0xfc0bd8001000a 0xd40004013800a 0x2062009c03f0026 0x2552016c03f02f6) (w 0xb1408080670652 0xb4009848f0c9e 0x4002819b0222 0x12b2000c03f001a)) (q (w 0x1bdc3888005856e 0xe241b3875d0bfe 0x2c7456884fb1386 0x19c42d889070ece) (w 0x1db42eb86a90c16 0x343ab872d0eca 0x418684a5007e 0x212412280548027)))) (q (q (q (w 0x75c2a389df0a5e 0x88c08286450afe 0x12e42d8850b092e 0x220434a80010026) (w 0x194423287cd0d4e 0x1cb43af85d705aa 0xfc006876d0eae 0xbe07b8062805b)) (q (w 0x1ebc1fb81ff03b1 0x1a2403e838b056e 0x11943e680591226 0x1d843af82d50ca2) (w 0xfc006876d0e5a 0xe5436b402d805a 0x4401786f702ce 0x175c30587cd005a))) (q (q (w 0x401f800d0eae 0x4e000830d0026 0x4c186800d0d71 0x26407340138002) (w 0xe8428e85b3172a 0x28141d885170676 0x212448986891472 0x18dc3b0803f00b2)) (q (w 0x193423282d50c86 0x343b6875f0bae 0xbe00886b8805b 0x1d7401286f7005a) (w 0x1d5c39687610ebe 0x4c000817f001a 0x1bda009c001061a 0x28040b385d70726))))) (q (q (q (q (w 0xc345a5800d0eae 0x340ca80130002 0xbc02c40138002 0x5b400f402d801a) (w 0x1d5c026802d0672 0x1294000803f123e 0x1aa433886250eca 0x20fa00fc00d0026)) (q (w 0x137451989e7099a 0xfc5d38935050a 0x4c00f84dd0ba6 0x7e000830d007e) (w 0x241c3b381130a59 0x1d742bc85470b62 0x1cb4252803f004a 0x220435486710ec2))) (q (q (w 0xbcc3a282ab0d4e 0x4c3ab801f0dee 0x1d7a016c00d0222 0x3435c802d16e2) (w 0x4186803f0002 0xbcc05a8ba6805b 0xfc00687570dee 0x7c0098001061a)) (q (w 0x4e000804d005a 0x40a185dd0249 0xf241d7401f8026 0x104c28b83d5087e) (w 0x16442483390d12 0x18dc23286b90022 0x1aa416a864d0c4a 0x1d84396875d0bae)))) (q (q (q (w 0x7c006875f0eda 0x343b6875f0002 0x8c15b8056803f 0xb61da82f30e8a) (w 0x1cb405588490fd2 0x1bdc3b6875f0ec2 0x4c0068757003e 0x1d5c012875c805f)) (q (w 0x9600687610e5a 0x1d7c00f86f7005e 0x2d2c123401f801a 0x280437b82f30002) (w 0x1d5c3b2801f005f 0x7e000830d001a 0x1d8c48983b106c9 0x1db401f899b160a))) (q (q (w 0x3400980ab00b2 0xb4489404d803e 0x164424804d0dee 0x1cb43ab80130156) (w 0x343af876d0ec2 0x32408181ec805b 0x1944008817d08ca 0x2c7416a86b906da)) (q (w 0x12e400980530ece 0x1db43b0803f003e 0xb43ae875f0002 0xb401286f7001a) (w 0x4186800d0ebe 0xc340068757005e 0x400681950002 0xfc00985370023))))))) (q (q (q (q (q (q (w 0x19c42a88060803f 0x4400f87670d52 0xc3400687570026 0x3616780018002) (w 0x2008c2fb0001 0x9840004013843e 0x960a68000803f 0x2016c2ed0001)) (q (w 0xc24000402f8602 0x1361858000807f 0x202ac2eb0001 0x27dc000405785c6) (w 0x186173800080b3 0x2032ca470001 0x3417b406790ee 0x1ae172800080d3))) (q (q (w 0x2036c6730001 0x254400040718c62 0x206292800080e7 0x1d2041c00d04a9) (w 0x15f40004075801a 0x28e0ad8000812f 0x942000c9f90001 0x3402340a5801a)) (q (w 0x29e00682c8808f 0x14ca006c00d0035 0x36404d809d120e 0x1cac3aa87da8037) (w 0x5c27f88490856 0x27606980cc8137 0x20a02dc42b00b5 0x23a027c0e3009e)))) (q (q (q (w 0x253436e40838562 0x2a635385a5052e 0x1c9c4a787ed1665 0x1b540238188815b) (w 0x1a9c2d280ac808f 0x2b627880ff0222 0x11a057c23f0059 0x1d2c16a85a9103e)) (q (w 0x13cc3eb87690e4e 0x37c17a81588163 0x3429e87450036 0x22544028019094e) (w 0x1f7408386a9054e 0x1f5c4a780b10056 0x1d2c3e487270ed2 0xa5a006c0ad0ac6))) (q (q (w 0x32015c243055a 0xbc01e400d8b8a 0x66c5aa886b0c9e 0x15c2c2403d8016) (w 0x3425288a30a16 0x152c26c856c815b 0x103444684370cca 0x13e400380490f8e)) (q (w 0x141c00d80d309ee 0x8d42c286d50312 0x17b43ea82ef0472 0x2cac0f981f10562) (w 0x182c16a85a90392 0x1aa433885d70d2a 0x1782003c6a71102 0x12ac0ac40b180f6))))) (q (q (q (q (w 0x11c00d80df0b2e 0x220416a85a90daa 0x72c35385a50056 0x8f2058c0b1046e) (w 0x76406f815907b6 0xac42f2829b049a 0x1d0c3e087db0faa 0x20ec003802b0162)) (q (w 0x1e35385a50d52 0x161417780050631 0x134c0be85070712 0x14ba002c5d70c16) (w 0x1cd42a585e7014a 0x7419c81590006 0x182c11b86d50036 0x1cb435388810bae))) (q (q (w 0x8d42638767042e 0x1aa440289070ec2 0x1db43b380050eca 0x1c3968765120e) (w 0xbbc10880ae800f 0x17e40f98005052e 0x1cac392873703aa 0x1c38787230e26)) (q (w 0x1605686a70b4a 0x143428588830d05 0x2960f980b0800f 0x2c843ad8b670dcd) (w 0x2e42052c191014a 0x5f40fa838906d2 0x1aa441d823d09a6 0x2dbc19e8086815b)))) (q (q (q (w 0x12c0568235054e 0x27c472807b0132 0x1cb43b289070ece 0x1aa44028563014a) (w 0x1c4c0c88a70810f 0x142b18007010e 0x11a002c00d094a 0x20ec16a85a90112)) (q (w 0xdc01640078d52 0x180201bc7e30d6e 0x6c06f8217036a 0x1a9c44086d50bc2) (w 0x1264354880503e6 0x1aa441d8089000e 0x68c07d400780f6 0x65a023cc03033e))) (q (q (w 0x3fc08880e303e6 0x1402386a70b4a 0x1c745a889d8808f 0x25439b86d102be) (w 0x169408880ff0e56 0x135c50587230d4e 0x24543924087894a 0x4440238723010e)) (q (w 0x16006800501fe 0x1400882cb09e1 0x344b78004801b 0x21e06c84fc808f) (w 0x48c38281bb00fd 0x32c069840d0dce 0xb542d486d50312 0x21c1ed407f8e86)))))) (q (q (q (q (q (w 0x1a42f640878472 0x1fc20687db0246 0x1b1404386d50312 0x1f0439181d90b36) (w 0x16a4002826d0e86 0x16942eb860b05aa 0x1c50540698d4e 0x562003c1e70ac6)) (q (w 0xa6c00c824d003a 0x29c43f582a70bca 0x2c4387871f0e4a 0x79c03481f3000e) (w 0x1694006800504da 0x131a003c0470d4e 0x12c0d383ff003a 0x16a436a81890036))) (q (q (w 0x2204354880505aa 0x64263400d8d4e 0x7640068239046e 0x1d9438989070ece) (w 0x2014003872d0ec2 0x1413680470d52 0x123c0368226800f 0x2db4000802d0516)) (q (w 0x140f3801112de 0x1c2e280070336 0x1604f87128003 0x29c2003c5990001) (w 0x182c39384d7110a 0x1e25280070bae 0x1c00085990e25 0x3600c82a6800f)))) (q (q (q (w 0xa6c126801d034d 0x76401982b10bca 0x85c2c585f70056 0x1a6449c8351001a) (w 0x1c940f982a70d4e 0x1664391870f0e3e 0x47c00280070002 0x14415a40058002)) (q (w 0xb5431384210662 0x20340c4811f0196 0x1b5407180170b16 0x9b401b87d2800f) (w 0x13dc27c8049111a 0x138417785850a0e 0xa5411a84cf0632 0x3608f819103de))) (q (q (w 0x19dc31581471359 0x22342578323064a 0x85c0ac840d0006 0x10c006823d0056) (w 0x175c305849f000e 0x19b435388810bee 0x22406f80d9020e 0x162c40681890bc6)) (q (w 0xc2001c6d501c6 0x1b1c0e087b90076 0xc37486810fc2 0x127c02186d501a6) (w 0xe002807b000e 0x24dc54940078e4e 0x127c0f784cf09c2 0xebc03189a8801b))))) (q (q (q (q (w 0xa5c1268159003a 0x1bc417a800d047a 0x17dc2f1871f021a 0x1c9416a86270b16) (w 0x32c17786fb0322 0xa3403e80408033 0x7543f580190e32 0x1acc24f80430a9a)) (q (w 0x14001819114e2 0x3414d4019800e 0x1fac2c585f70032 0x10c2a681d505de) (w 0xc0c886b3093e 0x13e2003c007000a 0x540ec824d008a 0xa6c01582970a0e))) (q (q (w 0xbbc11c82370b0a 0x1402187eb03aa 0x17dc38f870f093e 0x1c94083866d0b16) (w 0xc39380070006 0x14413a863c8007 0x114a003c4210662 0x1d740ac84ad1652)) (q (w 0xe1c03e805b056e 0x2c6c07081c10ebe 0x1b540658007002e 0x2643b0872d0d72) (w 0x16a43138189023e 0x41c16a86d50cda 0x127c00280430eda 0x1da400187670e26)))) (q (q (q (w 0xe0018b8d0006 0xc0c8806f14e1 0x21f43a240078e4e 0x1d4c3e88b78801b) (w 0xac415682931102 0x12e4279800d0d4e 0x21f418c400d91ca 0x1c0068004802b)) (q (w 0xc2858ab50006 0x238c031400d800a 0xe1c23287590f5a 0x47c3e487e50182) (w 0x38c04f8089002e 0x1b5432685e30196 0x1400185d70b16 0x5a00cc00d000e))) (q (q (w 0x1ec00c401b8e2e 0x4c0164019800e 0x107c0c3809717b2 0x47c3758b931466) (w 0x203406580d30312 0x1c001858b0daa 0x6c00c8005001a 0x1e003807b000e)) (q (w 0x1d8a006c0710b09 0x1645b189b30022 0x1c00280030ed2 0x27c44ac89348007) (w 0x10d439a400587a6 0x1e04c8133036a 0x21aa001c03f0005 0x4e5aa803d004a)))))))) (q (q (q (q (w 0xa00cc5c50005 0x53c00140138026 0xeb41c584468037 0x7619d848312a6) (w 0x26543ca8b510be1 0xa1c002801d084e 0x220409781330366 0xf4c50286270c86)) (q (w 0x3c416a86a7132e 0x6c03d85df0026 0x3fc08880e30016 0x24400140058006) (w 0xfc0028001023e 0x1c6c365805e800b 0x3fc005811f004a 0x4c01f80008027))) (q (q (w 0x1ca000c86b0e3a 0x6e2b780138a8e 0x10ac00d803f0e6d 0x175c34a80350e56) (w 0x2064002871d01fe 0x400c800310d6 0x62000c003000a 0x134001800102f6)) (q (w 0x299a001c4b30003 0x13c400084a1067e 0x16142ab850f065e 0xde2002c0010b06) (w 0x193c001800505de 0x1401484f0800b 0x16000864f0006 0x20340278b8d0315)))) (q (q (q (w 0x7bc19884170c72 0x128452d897514ce 0x23a00cc0170002 0x1c9c40f8769129e) (w 0x18e200dc64f02ce 0x19241988417158e 0x19c1fe800903f6 0x6c2508a5b0032)) (q (w 0x1400b828d100e 0x1632780030002 0x270428187fb14a9 0x155c29a8057117a) (w 0x3ac34588ab0b0a 0x52004c0010a16 0x5654d85c30c16 0x201c00a87c70e55))) (q (q (w 0x193c0028009051a 0x70a002c00302ce 0x128409480610aaa 0x3434540198002) (w 0x1554051850b02c2 0x20a006c0050002 0x207c3f28769129e 0x5c5aa80930e4e)) (w 0x40028019001a 0x296a002c03f0006 0x6c00111ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,249),(2,15771877528),(3,136129065503736493431120983146534126411782),(4,132506923565271),(5,1761313),(6,1058472916628537366),(7,8522940745993075220505),(8,1548469),(9,1286261),(10,8892389020228909260822),(11,14362787926),(12,15772475617),(15,98415552807026),(16,1121528808970534942),(17,53332488683552),(19,136901345615986),(20,1058472920454586482),(23,1548445),(28,3874253153576967307321),(31,183),(38,159),(41,1085496718316486770),(42,1466523),(46,596758434229425259153239498784),(48,124259512524914),(50,6973688968326947758134),(53,14698561725),(56,15235260584),(57,1999005),(58,513458189967294495),(59,8892389116447519326322),(60,1085494516406952050),(62,544988887064707104),(64,1974445),(66,596752086520452672543437283360),(69,1504258905356886023),(70,8523359631341660733606),(71,26296202859673312393682958),(77,6937198172229856566662895749570642),(78,55009703870661087459483671),(79,2147737626),(80,47832447057951),(81,16107888754),(83,4206308042307042295826),(84,8486213926214160539698),(85,986406528108871734),(91,118207768846450),(100,596756922666741252740086153248),(119,36573216047057574356574222),(127,704545),(136,12214255649),(139,8892371093252044144754),(147,6107160605),(154,481941791085092878),(165,8080493622092819062807),(168,74962293205222905319719010),(169,1121525514999611506),(171,8080619704189144260622),(172,3948053620326769246214),(176,1085496717913432178),(179,136351656902713),(181,11437233557519047376915),(192,74962292993527333614665785),(196,1288047087694594062),(200,16174653495),(224,15100747921),(234,9150404802557564420126),(274,16107970584),(303,132506990575761),(309,16711647346),(316,4317011047288834334754),(326,963870386419859479),(338,132506252402802),(362,428),(407,14228750536),(425,132505379864764),(434,132506654998697),(468,1017933926738837618),(471,183623408467982),(475,1013393482733314071),(499,120410953375858),(523,1540279456911376406),(550,2028481148239097677074515515138071),(563,436896997509955606),(567,129207314825355),(590,194621209395299),(592,129208120270962),(593,15705358563),(602,120410818887794),(631,1117025214578606248),(632,1117024664419745824),(653,30790016876566),(659,136905372786802),(666,134705409843314),(682,129207314866290),(695,1693419988130136120),(711,127243907139973097386860582),(722,3449143),(724,3514655),(736,3948040130967558660110),(741,9150639022727563444238),(747,413),(751,30238918754318),(752,56628540162062),(754,1396182408629731366),(758,1441218405239021600),(786,3481935),(790,1085496712611577990),(793,3449175),(799,14697455643),(800,7932775542222855159822),(807,123155906756641),(809,8523382168583935721586),(815,15839436914),(837,132506923581658),(844,3449191),(848,66528238829624),(849,16926990841650492131688462),(851,420),(852,424),(873,9150296712870456139806),(874,17594266599438),(887,124259244089458),(893,16174915772),(897,56630687907854),(928,968391028410359922),(930,4026990624),(945,819754099772031030),(995,66526359519264),(1013,1116992773749678110),(1019,2941215),(1020,3449209),(1021,132505379938449),(1032,120410952753266),(1036,123155906691105),(1039,16107421711),(1040,136901278662770),(1044,136905036890226),(1054,1035951071812124711),(1056,1292563332980850710),(1057,2066283055127843823638),(1060,9150593984536427307062),(1061,1117015865104793657),(1064,118211795402866),(1075,64684246675877803252834334),(1096,14295728242),(1097,1612345298024710199),(1104,9150296712869919252510),(1138,2147737622),(1161,544988887064903712),(1188,131956429013025),(1191,131956831862823),(1203,10604478497),(1217,1085494518957662409),(1226,1117015863494377505),(1229,12147990642),(1239,1085496717980950733),(1240,16711491698),(1241,16175161532),(1242,14429634631),(1250,32989040082969),(1280,123707273224246),(1298,10551929453568162258958),(1325,1058472916629209118),(1336,1085462078800461854),(1357,157232310509590),(1387,1612345848116207671),(1419,1008926170479853643),(1429,1117019163639873575),(1433,11437373169657520111647),(1434,123155906297871),(1450,1843233),(1478,100066161770511),(1508,13872496536165609562167),(1509,195170025242658),(1525,131956831084615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2ac37b81270eb9 0x4051401b9402 0xbbc0658116803b 0x59c00e874511ca) (w 0x239200ec0010006 0x193c00e8025851a 0x260c29a841c803b 0xae0398353067e)) (q (w 0x1784054827102b1 0x1b8c37386e90e8a 0x239406c80d301be 0x59c03d8005003a) (w 0x1b52002c64f0006 0x1d7c055875d013a 0x403d80050dae 0x1632780250c9e))) (q (q (w 0x149c39586d30f8d 0x1b4438982af0002 0x1c7432780010146 0xabc28d401d800a) (w 0x29c054402d8da2 0x7cc01680cf138a 0x193c000801d0e46 0x1c4c157871f0e1e)) (q (w 0x29c200ec0050da2 0x5c393819100fa 0x1c7438982af003a 0x1632780050da2) (w 0x400d83b711c9 0x7600082a48037 0x2d54012801b0009 0x74393401b800a)))) (q (q (q (w 0x84007872a803b 0x3c4338722801f 0x1c9c010872b1142 0x1b44000801d002e) (w 0xfc002801b0e26 0x1743954005809a 0x3e28587130e3a 0xea4014846f003d)) (q (w 0x6e00084a107ce 0x296c00680e30ed1 0x3600d80170002 0x1844d78077065d) (w 0xfc00680010942 0x1c42888828801b 0x401389b11042 0x6e0008153000a))) (q (q (w 0x224a00ec0010aa9 0x2fac3eb8a250fee 0x2f2a00fc727103e 0x7c047849d055a) (w 0x207c3a5894f0f92 0x6a00fc0010e4e 0x7c00b4021807e 0x1da400684f3003a)) (q (w 0x11bc408862c803b 0x1400083e7016e 0x2f2413c856e803f 0x1f6c158842b01de) (w 0x1fe403d85df08ce 0x960718a9b0b8e 0x2b5c4218039082d 0xecc01281f30672))))) (q (q (q (q (w 0x1a6404d83cb02ae 0x1ec54d85c70c66 0x7400f801701c6 0x210a012c00d0042) (w 0x38c012884b107a 0x8400e801f002e 0x7c00b800f001a 0x1ae2006c021003a)) (q (w 0x4285865f04be 0x3601f801d001a 0x1da400ec075002d 0xfc00087270146) (w 0x860008052803f 0x6c345849702a1 0xac400a40258042 0x110c381401581c6))) (q (q (w 0x2e344248023013e 0x543af875d0eca 0x840048017004a 0x3600f800d0036) (w 0x340078009002d 0x5a004c01f0036 0x734053400d8142 0x7cc2c785e50956)) (q (w 0x2601f8008801f 0x4285816109dd 0x1408782250032 0x2caa004c01b0012) (w 0xfc00440158562 0xbc4d989488013 0x66c247800912ce 0xbc13540098012)))) (q (q (q (w 0x5c5c681348033 0x4051801c8037 0x154228401f8ed2 0xd92010c00107ce) (w 0x1bec32940238ff6 0xf9c01084b500d6 0x8600f800d0002 0x1134320847b0b95)) (q (w 0x1f843d8807b06da 0x9604287d10ea6 0x9e00080cb10a2 0x2cd458b89b5075d) (w 0x239406580270f72 0x2400186a90c4a 0x86006801f0042 0xd943b180110301))) (q (q (w 0x244c03e83b10102 0x7c00080ab002e 0x84001876d0ebe 0xbc3a0802a8023) (w 0x145c685c10dee 0x1d7400487670002 0xec41b28180804f 0x324489807d00ca)) (q (w 0x443ae8027002e 0x4010875f0eda 0x2a6a008c01f0006 0x54351401f9082) (w 0xea411f807b003e 0x52c00484a30002 0x3400880030002 0x1c0c31f809e801b)))))) (q (q (q (q (w 0x5c0088765171a 0x3600680010156 0x32c00086ef0049 0x179405385ec802b) (w 0x1ecc39e883d0f7e 0x239427880d9002a 0x1a9c2d285d70c16 0x400e84a30002)) (q (w 0x3400180110012 0xdb40458006802b 0x1cb45c681890daa 0x102c35486250ec2) (w 0x6c3b2875d0ece 0x1d743b282d50b52 0x2400a875f0ece 0x3a003c00d0022))) (q (q (w 0x1e2004c5a50002 0x5ac2f2400d8002 0x3439181f30012 0x1a9c17785a50d66) (w 0x1fac395872703aa 0xfc00180070e26 0x259c00080188007 0x224401140078006)) (q (w 0x25240c8899b011a 0xac459981ef107a 0x2064005802f034a 0x1c4ca800112ce) (w 0x3fc08886a70b4a 0x4c35040098006 0x1c7421587eb12ce 0x3fc00389950012)))) (q (q (w 0x1b22001c03f0006 0x140e08001054a 0x1ae4000801d0006 0x1acc00180050382) (w 0x2d5400180050382 0x26803f0006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z966 u87 87),(R u34 Z2134 34),Z3594⟩,⟨(R (R Z349 u87 87) u103 103),(R u82 Z1325 82),Z2453,Z3835⟩,⟨Z554,(R u126 Z1536 126),(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨Z726,(R (R Z1901 u97 97) u103 103),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z118 65),Z1059,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3682⟩,⟨(R u1 Z424 1),(R u95 Z1372 95),Z2525,Z3880⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3974⟩,⟨Z781,(R u39 Z1959 39),Z3327,Z4122⟩⟩,⟨⟨(R u1 Z205 1),Z1236,Z2283,Z3738⟩,⟨Z497,Z1428,(R (R Z2615 u55 55) u59 59),(R Z3909 u8 8)⟩,⟨Z646,Z1781,(R (R Z2961 u123 123) u125 125),Z4003⟩,⟨Z821,Z2056,Z3458,Z4141⟩⟩,⟨⟨Z276,Z1280,Z2344,Z3789⟩,⟨Z530,(R u95 Z1474 95),Z2680,Z3931⟩,⟨Z668,(R u98 Z1838 98),Z3015,Z4042⟩,⟨(R u82 Z906 82),Z2094,Z3540,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1010 82),(R (R Z2166 u108 108) u110 110),Z3613⟩,⟨Z392,(R u82 Z1332 82),Z2460,Z3841⟩,⟨Z559,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2779 u22 22) u56 56) u62 62),(R Z3957 u56 56)⟩,⟨(R Z748 u31 31),(R u34 Z1911 34),(R u63 Z3235 63),Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),Z2228,Z3688⟩,⟨(R u65 Z441 65),(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z624,(R u98 Z1735 98),Z2922,Z3978⟩,⟨(R u32 Z793 32),(R (R u39 Z1979 39) u55 55),Z3337,Z4127⟩⟩,⟨⟨(R u1 Z212 1),Z1247,(R Z2299 u61 61),Z3747⟩,⟨(R Z510 u66 66),Z1440,Z2623,(R (R Z3914 u8 8) u56 56)⟩,⟨Z652,(R (R Z1795 u97 97) u103 103),Z2968,Z4008⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2060 u103 103),Z3464,(R Z4145 u56 56)⟩⟩,⟨⟨Z288,Z1286,(R u63 (R u39 Z2390 39) 63),Z3799⟩,⟨Z534,(R u95 Z1484 95),Z2691,Z3935⟩,⟨Z695,(R u39 Z1854 39),Z3091,(R Z4046 u56 56)⟩,⟨(R u82 Z912 82),Z2103,Z3560,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1023,Z2185,Z3619⟩,⟨(R Z404 u88 88),Z1343,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3849⟩,⟨Z581,(R u32 (R u24 Z1617 24) 32),(R u126 Z2788 126),Z3962⟩,⟨(R u95 Z753 95),(R u34 Z1922 34),(R u63 (R u32 Z3274 32) 63),Z4114⟩⟩,⟨⟨Z173,(R u82 Z1121 82),Z2233,Z3718⟩,⟨(R u65 Z449 65),(R u32 Z1401 32),(R u98 (R u82 Z2577 82) 98),(R Z3896 u8 8)⟩,⟨Z632,Z1746,(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨Z805,Z2011,Z3417,Z4131⟩⟩,⟨⟨(R u65 Z231 65),Z1256,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3762⟩,⟨Z517,Z1452,(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨Z657,(R u34 Z1802 34),(R u126 Z2992 126),Z4012⟩,⟨(R u82 (R u65 Z859 65) 82),Z2074,Z3488,Z4149⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1293 18),(R u63 Z2398 63),Z3806⟩,⟨Z542,(R u32 Z1501 32),Z2699,Z3940⟩,⟨Z705,Z1872,(R Z3096 u59 59),Z4054⟩,⟨(R u23 Z934 23),(R Z2112 u97 97),Z3575,(R u23 Z934 23)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1043,(R Z2196 u59 59),Z3635⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),Z2499,Z3861⟩,⟨(R Z614 u108 108),(R u32 (R Z1629 u31 31) 32),Z2802,Z3970⟩,⟨(R Z772 u111 111),(R u98 Z1943 98),Z3321,Z4118⟩⟩,⟨⟨Z186,(R u24 (R u23 Z1135 23) 24),Z2241,Z3724⟩,⟨Z478,(R u32 Z1413 32),Z2594,(R Z3901 u8 8)⟩,⟨Z638,(R u39 Z1763 39),Z2948,Z3997⟩,⟨Z812,Z2052,Z3428,Z4136⟩⟩,⟨⟨(R u65 Z239 65),Z1267,Z2330,Z3773⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),(R (R Z2670 u20 20) u56 56),Z3924⟩,⟨Z663,(R u98 Z1826 98),(R u126 Z2998 126),Z4036⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2083,Z3496,Z4155⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),(R u18 Z1306 18),Z2435,Z3813⟩,⟨Z546,Z1532,(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨(R Z721 u110 110),Z1888,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4058⟩,⟨Z952,(R u34 Z2119 34),Z3582,Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z998 82),(R u98 Z2151 98),Z3595⟩,⟨(R (R Z352 u87 87) u103 103),(R u82 Z1328 82),Z2456,Z3837⟩,⟨Z556,(R u126 Z1545 126),(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨Z729,(R (R Z1904 u97 97) u103 103),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z125 65),(R Z1070 u87 87),(R (R Z2222 u111 111) u123 123),Z3683⟩,⟨(R u1 Z426 1),(R u95 Z1378 95),(R Z2537 u97 97),Z3881⟩,⟨Z620,(R u34 Z1724 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3975⟩,⟨(R u32 Z783 32),(R u39 Z1962 39),Z3328,Z4124⟩⟩,⟨⟨(R u1 Z206 1),Z1239,Z2285,Z3739⟩,⟨Z498,Z1429,(R (R Z2616 u55 55) u59 59),(R Z3910 u8 8)⟩,⟨Z648,Z1782,(R Z2963 u125 125),Z4005⟩,⟨(R Z824 u96 96),Z2057,Z3460,Z4142⟩⟩,⟨⟨Z277,Z1282,(R Z2354 u62 62),Z3792⟩,⟨Z531,(R u95 Z1475 95),Z2681,Z3932⟩,⟨Z670,(R u98 Z1841 98),Z3071,Z4043⟩,⟨(R u82 Z907 82),Z2096,Z3543,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1011 82),Z2170,Z3614⟩,⟨(R Z400 u88 88),(R u82 Z1334 82),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3842⟩,⟨Z562,(R u127 (R u95 Z1595 95) 127),(R u126 Z2781 126),Z3958⟩,⟨(R Z749 u31 31),(R u34 Z1916 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4095 u56 56)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),Z2229,Z3703⟩,⟨(R u65 Z443 65),Z1394,(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z628,(R u98 Z1736 98),Z2932,Z3979⟩,⟨(R u32 Z796 32),(R (R u39 Z1982 39) u55 55),Z3339,Z4128⟩⟩,⟨⟨(R u65 Z221 65),Z1248,(R Z2300 u61 61),Z3756⟩,⟨Z512,(R Z1441 u96 96),Z2630,(R Z3915 u8 8)⟩,⟨Z653,Z1799,Z2969,(R Z4009 u56 56)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3465,(R Z4146 u56 56)⟩⟩,⟨⟨(R Z296 u66 66),Z1287,(R u63 Z2392 63),Z3800⟩,⟨Z536,(R u95 Z1485 95),Z2692,(R Z3936 u56 56)⟩,⟨Z697,(R u39 Z1855 39),(R Z3092 u59 59),Z4047⟩,⟨(R u82 Z914 82),Z2106,Z3561,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨Z88,(R u23 Z1037 23),(R Z2191 u59 59),Z3620⟩,⟨(R Z405 u88 88),Z1344,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3854⟩,⟨Z593,(R u32 Z1618 32),(R u126 Z2793 126),Z3964⟩,⟨(R u95 Z756 95),(R u98 Z1932 98),Z3317,Z4115⟩⟩,⟨⟨Z175,(R Z1126 u88 88),Z2235,Z3719⟩,⟨(R u65 Z450 65),Z1404,(R u98 (R u82 Z2583 82) 98),(R Z3897 u8 8)⟩,⟨Z633,(R u39 Z1751 39),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨Z807,(R u39 Z2013 39),Z3422,Z4133⟩⟩,⟨⟨(R u65 Z233 65),Z1259,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3763⟩,⟨Z518,Z1453,(R (R Z2646 u119 119) u123 123),Z3920⟩,⟨Z658,(R u34 Z1810 34),Z2994,Z4013⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,Z3489,Z4150⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),(R u18 Z1297 18),(R u63 (R u39 Z2399 39) 63),Z3808⟩,⟨Z543,(R u32 Z1503 32),Z2700,Z3941⟩,⟨Z718,Z1877,Z3112,Z4055⟩,⟨(R u23 Z935 23),(R Z2114 u97 97),Z3577,(R u23 Z935 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1048 u22 22),Z2211,Z3639⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),Z2511,Z3866⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1663 1) 34),Z2897,Z3971⟩,⟨Z777,(R u98 Z1944 98),Z3323,Z4119⟩⟩,⟨⟨(R Z190 u66 66),(R u23 Z1141 23),Z2242,Z3733⟩,⟨(R Z483 u2 2),(R Z1418 u20 20),Z2597,(R Z3902 u8 8)⟩,⟨Z640,(R u39 Z1764 39),Z2958,Z3998⟩,⟨Z814,Z2053,Z3445,(R Z4137 u56 56)⟩⟩,⟨⟨Z244,Z1268,Z2331,Z3774⟩,⟨Z525,(R (R Z1470 u31 31) u61 61),(R (R Z2673 u20 20) u56 56),Z3926⟩,⟨Z664,(R u98 Z1828 98),(R u126 Z3003 126),Z4039⟩,⟨(R u82 Z901 82),Z2086,Z3500,Z4156⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),(R u82 Z1316 82),Z2446,Z3817⟩,⟨Z547,(R u126 Z1533 126),(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R Z722 u110 110),Z1898,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4059⟩,⟨Z953,(R u34 Z2125 34),Z3589,Z953⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z999 82),(R u98 Z2152 98),Z3596⟩,⟨Z380,(R u82 Z1329 82),Z2458,Z3839⟩,⟨Z557,(R u126 Z1546 126),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨Z735,(R u34 Z1906 34),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z126 65),(R Z1071 u87 87),Z2224,Z3684⟩,⟨(R u65 Z437 65),(R u95 Z1379 95),(R Z2538 u97 97),Z3882⟩,⟨Z621,(R u34 Z1726 34),(R (R Z2911 u88 88) u128 128),Z3976⟩,⟨(R u32 Z787 32),(R u39 Z1965 39),Z3333,Z4125⟩⟩,⟨⟨(R u1 Z207 1),Z1242,Z2294,Z3741⟩,⟨(R Z506 u66 66),Z1430,(R (R Z2619 u55 55) u59 59),(R Z3912 u8 8)⟩,⟨Z650,Z1792,(R (R Z2964 u123 123) u125 125),Z4006⟩,⟨(R Z826 u96 96),(R Z2058 u103 103),Z3462,Z4143⟩⟩,⟨⟨Z283,Z1283,(R u63 Z2385 63),Z3793⟩,⟨Z532,(R u95 Z1476 95),Z2682,Z3933⟩,⟨Z671,(R Z1850 u108 108),Z3083,Z4044⟩,⟨(R u82 Z909 82),Z2097,Z3553,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1012 82),Z2174,Z3616⟩,⟨Z401,Z1337,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3847⟩,⟨Z564,(R u127 (R u95 Z1598 95) 127),Z2782,Z3959⟩,⟨(R Z750 u31 31),(R u34 Z1917 34),(R u63 Z3270 63),Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),Z2230,Z3704⟩,⟨(R u65 Z446 65),(R u32 Z1395 32),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z630,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R Z799 u8 8),(R (R u39 Z1983 39) u55 55),Z3341,(R Z4129 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z1251,(R Z2302 u61 61),Z3758⟩,⟨Z513,(R Z1442 u96 96),(R (R Z2641 u119 119) u123 123),(R Z3916 u8 8)⟩,⟨Z654,(R u34 Z1800 34),(R Z2990 u62 62),(R Z4010 u56 56)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2065,Z3467,Z4147⟩⟩,⟨⟨Z300,Z1288,(R u63 Z2394 63),Z3803⟩,⟨Z539,(R Z1498 u125 125),Z2696,Z3937⟩,⟨Z702,(R u39 Z1866 39),(R Z3093 u59 59),Z4048⟩,⟨(R u82 (R Z916 u66 66) 82),Z2109,Z3572,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u23 Z1038 23),(R Z2193 u59 59),Z3632⟩,⟨Z406,Z1349,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3858⟩,⟨Z612,(R u32 (R u24 Z1620 24) 32),(R u126 Z2794 126),Z3965⟩,⟨(R u95 Z762 95),(R u98 Z1937 98),Z3318,Z4116⟩⟩,⟨⟨Z184,(R u24 (R u23 Z1130 23) 24),Z2236,Z3721⟩,⟨(R u65 Z452 65),(R u32 Z1406 32),(R u98 (R u82 Z2586 82) 98),(R Z3898 u8 8)⟩,⟨Z634,(R u39 Z1752 39),Z2946,Z3995⟩,⟨Z808,(R u39 Z2016 39),Z3424,Z4134⟩⟩,⟨⟨(R u65 Z237 65),Z1260,(R (R Z2327 u110 110) u125 125),Z3764⟩,⟨Z519,Z1455,Z2647,Z3921⟩,⟨Z659,(R u34 Z1811 34),Z2995,Z4014⟩,⟨(R u82 (R u65 Z864 65) 82),Z2077,Z3493,Z4153⟩⟩,⟨⟨(R u23 Z317 23),(R u18 Z1302 18),(R u63 Z2401 63),Z3809⟩,⟨Z544,(R u32 Z1512 32),(R (R Z2721 u55 55) u61 61),Z3942⟩,⟨(R Z719 u110 110),Z1886,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4056⟩,⟨(R u23 Z936 23),(R Z2115 u97 97),Z3578,(R u23 Z936 23)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1057,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3641⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2512,Z3868⟩,⟨(R Z617 u108 108),(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z3972⟩,⟨Z778,(R u98 Z1950 98),Z3324,(R Z4120 u56 56)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2276,Z3735⟩,⟨Z486,Z1423,Z2598,(R Z3907 u8 8)⟩,⟨Z643,(R u39 Z1765 39),(R (R Z2959 u123 123) u125 125),Z3999⟩,⟨Z816,Z2054,Z3451,Z4138⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z1274,Z2333,Z3786⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),Z2678,Z3929⟩,⟨Z665,(R u98 Z1829 98),(R u126 Z3004 126),Z4040⟩,⟨(R u82 Z902 82),Z2091,Z3524,(R Z4158 u56 56)⟩⟩,⟨⟨Z328,(R u82 Z1319 82),Z2448,Z3823⟩,⟨Z548,Z1534,Z2736,Z3951⟩,⟨(R Z723 u110 110),(R (R Z1899 u97 97) u103 103),(R (R Z3123 u108 108) u128 128),Z4060⟩,⟨Z963,(R u34 Z2131 34),Z3591,Z963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1000 82),(R u98 Z2163 98),Z3602⟩,⟨Z383,(R u82 Z1331 82),Z2459,Z3840⟩,⟨Z558,(R Z1547 u96 96),Z2753,Z3956⟩,⟨(R Z747 u31 31),(R u34 Z1910 34),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4091⟩⟩,⟨⟨(R u65 Z127 65),(R Z1072 u87 87),Z2226,Z3686⟩,⟨(R u65 Z440 65),(R u95 Z1384 95),(R Z2539 u97 97),Z3883⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),Z2912,(R Z3977 u56 56)⟩,⟨(R u32 Z789 32),(R u39 Z1971 39),Z3335,Z4126⟩⟩,⟨⟨(R u1 Z211 1),Z1245,(R Z2297 u61 61),Z3745⟩,⟨(R Z509 u66 66),Z1436,(R (R Z2620 u55 55) u59 59),(R Z3913 u8 8)⟩,⟨Z651,(R (R Z1794 u97 97) u103 103),Z2965,Z4007⟩,⟨Z830,(R Z2059 u103 103),Z3463,Z4144⟩⟩,⟨⟨Z287,Z1285,(R u63 Z2388 63),Z3794⟩,⟨Z533,Z1479,Z2690,Z3934⟩,⟨Z694,Z1852,Z3088,Z4045⟩,⟨(R u82 Z910 82),Z2102,Z3559,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1021 u88 88),Z2179,Z3618⟩,⟨(R Z403 u88 88),Z1341,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3848⟩,⟨Z565,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u126 Z2787 126),Z3961⟩,⟨Z751,(R u34 Z1918 34),(R u63 (R u32 Z3271 32) 63),Z4099⟩⟩,⟨⟨Z172,(R u82 Z1120 82),Z2231,Z3716⟩,⟨(R u65 Z447 65),(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),(R Z3895 u8 8)⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨Z804,(R (R u39 Z1984 39) u55 55),Z3372,Z4130⟩⟩,⟨⟨(R u65 Z227 65),Z1254,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3760⟩,⟨Z515,Z1447,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨Z656,(R u34 Z1801 34),(R Z2991 u62 62),Z4011⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,Z3473,Z4148⟩⟩,⟨⟨(R u23 Z314 23),(R u18 Z1290 18),(R u63 (R u39 Z2396 39) 63),Z3805⟩,⟨Z541,Z1500,Z2697,Z3938⟩,⟨Z703,(R u39 Z1867 39),(R Z3094 u59 59),Z4051⟩,⟨Z917,(R Z2111 u97 97),Z3574,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u23 Z1039 23),(R Z2195 u59 59),Z3633⟩,⟨(R u1 Z415 1),(R (R Z1363 u31 31) u59 59),Z2488,Z3860⟩,⟨(R Z613 u108 108),(R u32 (R u24 Z1623 24) 32),Z2795,Z3967⟩,⟨(R u95 Z767 95),(R u98 Z1938 98),Z3319,Z4117⟩⟩,⟨⟨Z185,(R u24 (R u23 Z1132 23) 24),Z2240,Z3722⟩,⟨Z455,(R u32 Z1407 32),(R u98 (R u82 Z2587 82) 98),(R Z3899 u8 8)⟩,⟨Z637,Z1754,Z2947,Z3996⟩,⟨Z810,Z2051,Z3427,Z4135⟩⟩,⟨⟨(R u65 Z238 65),Z1265,(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z522,Z1464,Z2655,Z3923⟩,⟨Z660,(R u34 Z1813 34),(R u126 Z2997 126),Z4034⟩,⟨(R u82 (R u65 Z866 65) 82),Z2080,Z3495,(R Z4154 u56 56)⟩⟩,⟨⟨(R u39 Z318 39),(R u18 Z1303 18),(R u63 (R u39 Z2402 39) 63),Z3810⟩,⟨Z545,(R (R Z1525 u22 22) u62 62),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R Z720 u110 110),Z1887,(R (R Z3119 u123 123) u128 128),Z4057⟩,⟨(R Z941 u20 20),Z2117,Z3579,(R Z941 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1058,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3668⟩,⟨(R u1 Z423 1),(R u95 Z1368 95),Z2513,Z3875⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3973⟩,⟨(R u32 Z780 32),(R Z1955 u110 110),Z3325,Z4121⟩⟩,⟨⟨Z194,Z1235,Z2281,Z3737⟩,⟨Z489,Z1424,Z2610,(R Z3908 u8 8)⟩,⟨Z645,Z1780,(R (R Z2960 u123 123) u125 125),Z4000⟩,⟨Z818,Z2055,Z3456,Z4139⟩⟩,⟨⟨Z275,Z1277,Z2342,Z3787⟩,⟨Z529,(R (R Z1473 u31 31) u61 61),Z2679,Z3930⟩,⟨Z667,(R u98 Z1837 98),(R u126 Z3010 126),Z4041⟩,⟨(R u82 Z903 82),Z2093,Z3539,Z4159⟩⟩,⟨⟨Z331,(R u82 Z1323 82),Z2450,Z3830⟩,⟨Z551,(R u126 Z1535 126),(R (R Z2747 u119 119) u125 125),Z3952⟩,⟨Z724,(R (R Z1900 u97 97) u103 103),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),(R Z4061 u56 56)⟩,⟨(R Z964 u87 87),(R u34 Z2132 34),Z3593,(R Z964 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
