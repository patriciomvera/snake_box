import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2577395 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369617486) (lf 155655) (lf 155655)) (lf 133602945163411) (lf 972895731106496662) (lf 3277107)) (node (lf 14161436819) (lf 103916399648939) (lf 860261) (lf 3359083)) (node (lf 417827) (lf 127007486173319) (lf 110016382146554406048989228) (lf 245784)) (node (lf 129204361715851) (lf 62127843418129) (lf 1990875) (lf 15704809578))) (node (node (node (lf 13356032135) (lf 126458467762266) (lf 13356032135) (lf 13356032135)) (lf 16443187381) (lf 16711885013) (lf 3522875)) (node (lf 47832447049751) (lf 12685107373) (lf 127008828350631) (lf 3424627)) (node (lf 56628003282983) (lf 15638143177) (lf 132506990739664) (lf 16241279000)) (node (lf 12685025453) (lf 63227757748243) (lf 210015311609918) (lf 128654538260526))) (node (node (node (lf 24740957921293) (lf 131957099724906) (lf 24740957921293) (lf 24740957921293)) (lf 100617327796375) (lf 14698569883) (lf 3359055)) (node (lf 10330573028832560971784) (lf 811075) (lf 136905372803303) (lf 3441021)) (node (lf 6715398561535624495238) (lf 8634058124478226456770) (lf 16309313747) (lf 16643981340)) (node (lf 11745444006) (lf 8929206034056095482002) (lf 3383707) (lf 136351656640566))) (node (node (lf 5436219409) (lf 12416639157) (lf 6376054863) (lf 3473755)) (node (lf 120409073868947) (lf 1630279) (lf 1630362445917274154) (lf 11677319184)) (node (lf 15637881001) (lf 15906611405) (lf 1117027413064843444) (lf 16241279006)) (node (lf 1466419) (lf 52232775721043) (lf 3227941) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 133054732320846) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 1777753) (lf 3359031)) (node (lf 29139004497941) (lf 12550824107) (lf 1908965) (lf 3506539)) (node (lf 1466531) (lf 8486466154191170060422) (lf 1080994218402152652) (lf 12214255640)) (node (lf 8633859947400709554314) (lf 14027448521) (lf 1794235) (lf 16643981347))) (node (node (node (lf 221195) (lf 136354072559706) (lf 221195) (lf 221195)) (lf 1499191) (lf 51133398278219) (lf 3178821)) (node (lf 100065692762246) (lf 4228341791) (lf 127558852591782) (lf 3252619)) (node (lf 56628003266567) (lf 58829979639883) (lf 1085497268139327664) (lf 11677319196)) (node (lf 1433647) (lf 120410953392339) (lf 3162371) (lf 102266795671606))) (node (node (node (lf 2080514055) (lf 136355548954736) (lf 2080514055) (lf 2080514055)) (lf 828762948696850582) (lf 6241869909) (lf 3490127)) (node (lf 50029859676187) (lf 1859779) (lf 136904835915945) (lf 3359103)) (node (lf 3288670247) (lf 5436448843) (lf 2007157) (lf 12214255646)) (node (lf 62125695688721) (lf 5704933397) (lf 3244315) (lf 117660227125306))) (node (node (lf 44533509398537) (lf 136901614297257) (lf 1810649) (lf 3514795)) (node (lf 119859250946194) (lf 56630687948871) (lf 130307900137643) (lf 1597456)) (node (lf 58827831877675) (lf 5436465223) (lf 13872528070710125068344) (lf 12214255651)) (node (lf 32439284424723) (lf 48934106488855) (lf 3309863) (lf 15435874371)))) (node (node (node (node (lf 1597579) (lf 15369683030) (lf 1597579) (lf 1597579)) (lf 7852204085) (lf 66526426882073) (lf 3506487)) (node (lf 47830433718291) (lf 33539064504349) (lf 57731273252903) (lf 3375473)) (node (lf 1482921) (lf 5973352521) (lf 1974385) (lf 13825064984)) (node (lf 4094009387) (lf 16174948553) (lf 1711438234930479196) (lf 11677491246))) (node (node (node (lf 5033385995) (lf 16108003440) (lf 5033385995) (lf 5033385995)) (lf 30239992635415) (lf 12765570287955624935450) (lf 3293509)) (node (lf 963870385950048390) (lf 11732412989545260630046) (lf 62129454243913) (lf 3449251)) (node (lf 96218610196615) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 13825064988)) (node (lf 3154468903) (lf 120410819158163) (lf 3293443) (lf 117659958689846))) (node (node (lf 3154370571) (lf 31339772813337) (lf 6241820701) (lf 3408215)) (node (lf 50029725442059) (lf 1745091) (lf 8855486620552901755048) (lf 3473791)) (node (lf 7046832169) (lf 7315496973) (lf 8121131093) (lf 13825064990)) (node (lf 11879702701) (lf 14564368595) (lf 3522845) (lf 126456320278586))) (node (node (lf 5570453523) (lf 1531963) (lf 1859683) (lf 3408231)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 827408)) (node (lf 90067113590792198824411146) (lf 114363102478534) (lf 136905641107641) (lf 1597603)) (node (lf 92487031301390908245950482) (lf 12617996333166656897046) (lf 3309867) (lf 16107044931)))) (node (node (node (node (lf 319495) (lf 133055269191766) (lf 319495) (lf 319495)) (lf 12685058227) (lf 136903762043093) (lf 3391803)) (node (lf 47830433718279) (lf 4094124061) (lf 1612345298024710182) (lf 3482023)) (node (lf 1876149) (lf 14564270279) (lf 13577380161131920359472) (lf 1875992)) (node (lf 7315267629) (lf 63227757764691) (lf 1711431637323710524) (lf 119858445107246))) (node (node (node (lf 13624369291) (lf 128658296356966) (lf 13624369291) (lf 13624369291)) (lf 11437260579116744491030) (lf 121510733439131) (lf 3162443)) (node (lf 48932092846101) (lf 12617973936) (lf 66528037642313) (lf 3219847)) (node (lf 100617059360903) (lf 120410282221707) (lf 16443662563) (lf 15435874332)) (node (lf 96768768688294) (lf 8929206034056162730178) (lf 3449251) (lf 126456051843126))) (node (node (lf 5301985311) (lf 66524279136281) (lf 121510666338508) (lf 3539287)) (node (lf 32437673615371) (lf 1745101) (lf 59930565173323) (lf 229392)) (node (lf 12416524455) (lf 15906480331) (lf 134706483601589) (lf 1875998)) (node (lf 16174686383) (lf 16443449557) (lf 3490079) (lf 136351925076026))) (node (node (lf 12013723795) (lf 11584834534455804051498) (lf 8634112179769926238370) (lf 3539303)) (node (lf 2080595991) (lf 127008023060679) (lf 7315742797) (lf 16107044880)) (node (lf 102815948431499) (lf 13960339654) (lf 136905573990584) (lf 14362632278)) (node (lf 133602945179827) (lf 119311441748119) (lf 3440943) (lf 16644595832))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126457662455886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6863008549520194945170) (lf 118761685926038) (lf 3309875)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 893029) (lf 3391851)) (node (lf 811043) (lf 127008023044231) (lf 132507057873101) (lf 286744)) (node (lf 129205167022219) (lf 62127843385361) (lf 1990843) (lf 16107044899))) (node (node (node (lf 13745036271623) (lf 128657491050586) (lf 13745036271623) (lf 13745036271623)) (lf 12685058197) (lf 16711885001) (lf 3309887)) (node (lf 47832446984199) (lf 103916332548268) (lf 127558852821190) (lf 3473779)) (node (lf 56628540153895) (lf 1663051) (lf 132506990739632) (lf 16643981336)) (node (lf 15906250925) (lf 63228026183699) (lf 1056889) (lf 131953073193006))) (node (node (node (lf 42333143965709) (lf 133056611369066) (lf 42333143965709) (lf 42333143965709)) (lf 828762948696850582) (lf 14698504347) (lf 3408207)) (node (lf 1269787) (lf 1630403) (lf 132506789404873) (lf 3473789)) (node (lf 8486285992611741450374) (lf 8634004080183119200394) (lf 16309313715) (lf 286750)) (node (lf 1450033) (lf 1744981) (lf 3211535) (lf 12482797626))) (node (node (lf 26939175837705) (lf 136901614297269) (lf 6376054815) (lf 3490139)) (node (lf 120409073868939) (lf 47834058006599) (lf 1630361895557480490) (lf 12214255632)) (node (lf 1400875) (lf 14832738445) (lf 2039929) (lf 16643981342)) (node (lf 32439284441139) (lf 48934106587207) (lf 3260709) (lf 14630469699)))) (node (node (node (node (lf 1597575) (lf 136353267253326) (lf 1597575) (lf 1597575)) (lf 3825639475) (lf 66526426882133) (lf 3408183)) (node (lf 46731190542357) (lf 12550758555) (lf 1941733) (lf 3539307)) (node (lf 1859747) (lf 5436416071) (lf 1080994218402152620) (lf 12482723864)) (node (lf 8633913990596238000266) (lf 132505178595529) (lf 133056612221114) (lf 16644333688))) (node (node (node (lf 352267) (lf 15436914790) (lf 352267) (lf 352267)) (lf 34638441930803) (lf 51133398278171) (lf 3195205)) (node (lf 117657878806662) (lf 4228309039) (lf 127008761233574) (lf 3375481)) (node (lf 56628540137479) (lf 50033081278475) (lf 1990771) (lf 12214255644)) (node (lf 26941189349415) (lf 133605092925651) (lf 3187075) (lf 12214362166))) (node (node (node (lf 3154370577) (lf 136355683172466) (lf 3154370577) (lf 3154370577)) (lf 101167352037526) (lf 51133398294557) (lf 3162451)) (node (lf 32437539397651) (lf 11953940565911115726914) (lf 136905372803273) (lf 3383707)) (node (lf 3825541159) (lf 6241755211) (lf 8121131123) (lf 12482723870)) (node (lf 62125695672337) (lf 7852466261) (lf 3277083) (lf 119859250413626))) (node (node (lf 1204243) (lf 16711622837) (lf 1810641) (lf 3309923)) (node (lf 119859250946186) (lf 47834057990151) (lf 15772442827) (lf 13825064976)) (node (lf 58827831894059) (lf 52232104534087) (lf 13872528070709319761976) (lf 12215148598)) (node (lf 63225878470707) (lf 52232641470535) (lf 3457321) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 7852171285) (lf 66526426865689) (lf 3522871)) (node (lf 30238650343447) (lf 4094124085) (lf 1612345848116297798) (lf 3408241)) (node (lf 1876137) (lf 7047094345) (lf 13577380161132188991568) (lf 14362001432)) (node (lf 3020251149) (lf 1080978823360118984) (lf 1711438234930479164) (lf 13087653934))) (node (node (node (lf 5033517067) (lf 16242221170) (lf 5033517067) (lf 5033517067)) (lf 11437260579666835947558) (lf 12765570287405265141786) (lf 3342661)) (node (lf 31337759301653) (lf 1548473) (lf 62129454243881) (lf 3473785)) (node (lf 127005338443943) (lf 120410416455883) (lf 1666395641519816754) (lf 14362001436)) (node (lf 11142112670088899674150) (lf 133605361377491) (lf 3326211) (lf 119858981978166))) (node (node (lf 5301854219) (lf 66524279136309) (lf 6241755165) (lf 3424599)) (node (lf 50031738724379) (lf 1679561) (lf 9150634525732254580904) (lf 3506559)) (node (lf 7046897705) (lf 100344827939109294114947084) (lf 8121131061) (lf 14362001438)) (node (lf 132503030849709) (lf 14832804051) (lf 3359007) (lf 128655343566906))) (node (node (lf 10134659219) (lf 33539064487979) (lf 63229100089443) (lf 3424615)) (node (lf 10478164998020038606868) (lf 118211393167559) (lf 1941613) (lf 1875984)) (node (lf 102816082665643) (lf 114363102478534) (lf 136904835801273) (lf 13825064995)) (node (lf 92487031319405306755432466) (lf 12617996333166656798742) (lf 3326251) (lf 16107724912)))) (node (node (node (node (lf 581639) (lf 136353804124246) (lf 581639) (lf 581639)) (lf 16443154611) (lf 14564384969) (lf 3440955)) (node (lf 47832447000599) (lf 4094074909) (lf 128108608643271) (lf 3539313)) (node (lf 1026919682631073954) (lf 15638012103) (lf 132507057856721) (lf 15435874328)) (node (lf 11879686315) (lf 63228026200147) (lf 1056863) (lf 11677769774))) (node (node (node (lf 13624500363) (lf 131956831289446) (lf 13624500363) (lf 13624500363)) (lf 101717107957927) (lf 14832853195) (lf 3244363)) (node (lf 10330428896601853558792) (lf 581699) (lf 66528037642281) (lf 3375485)) (node (lf 127005875364007) (lf 129207314800843) (lf 16443662547) (lf 15704342556)) (node (lf 96768768688294) (lf 8043744303020015894674) (lf 3482023) (lf 128655075131446))) (node (node (lf 9961593105864873558022) (lf 66524279119897) (lf 6376087639) (lf 3359067)) (node (lf 50029859659787) (lf 1876173) (lf 59930564976683) (lf 245776)) (node (lf 15637749927) (lf 14832771277) (lf 136905641074869) (lf 15435874334)) (node (lf 16174686381) (lf 16443482325) (lf 3522847) (lf 13825065027))) (node (node (lf 14161207443) (lf 11584834534455804051482) (lf 8929260084949279064226) (lf 3178857)) (node (lf 10551960982613777399830) (lf 118210990497927) (lf 7315742765) (lf 16241278992)) (node (lf 129205167038635) (lf 13893189830) (lf 136904768684216) (lf 14631067738)) (node (lf 102816485367955) (lf 119311441649815) (lf 3522863) (lf 117661569302606))))) (node (node (node (node (node (lf 1138823) (lf 128656685744206) (lf 1138823) (lf 1138823)) (lf 8929043885775664726162) (lf 118761685827734) (lf 3375413)) (node (lf 1220629) (lf 12685107371) (lf 958565) (lf 3441003)) (node (lf 1368227) (lf 7896134315035445444742) (lf 132507057873069) (lf 1335320)) (node (lf 6862972516324592599178) (lf 14027448525) (lf 1925339) (lf 16107462768))) (node (node (node (lf 22541666230281) (lf 131956025983066) (lf 22541666230281) (lf 22541666230281)) (lf 16443220149) (lf 1117012018962530504) (lf 3350935)) (node (lf 118209782145171) (lf 4228341815) (lf 127558852821158) (lf 3506547)) (node (lf 30239724199943) (lf 50033081294923) (lf 132506990543024) (lf 245788)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 1056881) (lf 133052584837166))) (node (node (node (lf 112711552835723) (lf 136355146301546) (lf 112711552835723) (lf 112711552835723)) (lf 101167352135846) (lf 990912328639266970) (lf 3440975)) (node (lf 17044376608779) (lf 1663171) (lf 132506789404841) (lf 3506557)) (node (lf 8486322021408760414342) (lf 8634058123378647646346) (lf 16309182643) (lf 1335326)) (node (lf 62125695688749) (lf 5973385299) (lf 3490073) (lf 13087752250))) (node (node (lf 44531361882121) (lf 12416639145) (lf 6375989279) (lf 3539291)) (node (lf 102264984453258) (lf 56630151028807) (lf 15906726091) (lf 12482723856)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 13872528070710125199448) (lf 11677319203)) (node (lf 63225610018867) (lf 52232775721031) (lf 3309861) (lf 14631329882)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 4094074931) (lf 48934106603545) (lf 3424567)) (node (lf 14228299922) (lf 846779546229620890) (lf 2007269) (lf 3260781)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 1067481769849749676) (lf 548888)) (node (lf 1417261) (lf 16174948559) (lf 7852630109) (lf 100067235512366))) (node (node (node (lf 614411) (lf 15705350250) (lf 614411) (lf 614411)) (lf 31339772796967) (lf 12765570287955625001034) (lf 3227973)) (node (lf 117659959222418) (lf 4228309023) (lf 1908841) (lf 3408249)) (node (lf 88859811084653856798556166) (lf 58829979607051) (lf 64329148424243) (lf 12482723868)) (node (lf 3288719403) (lf 118211795902611) (lf 3195139) (lf 13087719478))) (node (node (lf 5301854225) (lf 100617260679318) (lf 6241869901) (lf 3277139)) (node (lf 50029725442067) (lf 1646787) (lf 136905372803241) (lf 3408255)) (node (lf 7046766631) (lf 6241787981) (lf 7852679253) (lf 548894)) (node (lf 62125695639569) (lf 5973385237) (lf 3391773) (lf 12483076154))) (node (node (lf 1812127763) (lf 16711622825) (lf 1777873) (lf 3342691)) (node (lf 981886983751221386) (lf 56630151012359) (lf 15772442795) (lf 14362001424)) (node (lf 58827026554891) (lf 12322848423588720623686) (lf 136905641238745) (lf 12482723875)) (node (lf 63225610002451) (lf 52232641470487) (lf 3162411) (lf 15704342595)))) (node (node (node (node (lf 1597587) (lf 128657222615126) (lf 1597587) (lf 1597587)) (lf 93091568025198314593337364) (lf 66526426767385) (lf 3211577)) (node (lf 47830836387863) (lf 33539064438813) (lf 1612345848116297766) (lf 3441009)) (node (lf 1482925) (lf 7047159881) (lf 13577380161132188991536) (lf 14630469656)) (node (lf 7315234859) (lf 1728595) (lf 1711438234930348092) (lf 113261375242286))) (node (node (node (lf 11476770955) (lf 16643981413) (lf 11476770955) (lf 11476770955)) (lf 11437260579666835947542) (lf 121510733439179) (lf 3211591)) (node (lf 48929945346069) (lf 1548465) (lf 66527500755017) (lf 3539321)) (node (lf 100616656707719) (lf 129206509478091) (lf 1666395641519685682) (lf 14630469660)) (node (lf 97318524510375) (lf 120410953375891) (lf 3350935) (lf 12214640694))) (node (node (lf 3154370567) (lf 31339772715033) (lf 14832853205) (lf 3473751)) (node (lf 32437673615379) (lf 1745097) (lf 9150666052578913616040) (lf 3539327)) (node (lf 89464347826477860678582280) (lf 14027432139) (lf 136905641320661) (lf 14630469662)) (node (lf 11879702697) (lf 16443416787) (lf 3408159) (lf 131953878499386))) (node (node (lf 14161191059) (lf 34638576115755) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 10478164998020038606860) (lf 127007486189767) (lf 7584194667) (lf 15435874320)) (node (lf 96218878664843) (lf 114363102478534) (lf 136905574121688) (lf 13825761358)) (node (lf 102816619602099) (lf 12617996332616565440534) (lf 3359023) (lf 16241942642)))) (node (node (node (node (lf 11208417415) (lf 14630559834) (lf 11208417415) (lf 11208417415)) (lf 12685090997) (lf 16711885015) (lf 3473723)) (node (lf 30238650327059) (lf 4094009373) (lf 128108608643239) (lf 3359091)) (node (lf 1368103) (lf 14564335817) (lf 132507057856689) (lf 15704342552)) (node (lf 12684992683) (lf 63228026216531) (lf 1056831) (lf 15369355310))) (node (node (node (lf 909820593553113227) (lf 133056342933606) (lf 909820593553113227) (lf 909820593553113227)) (lf 101717107957911) (lf 14832853147) (lf 3342667)) (node (lf 10330573011789929414664) (lf 614467) (lf 108807751456828358694338600) (lf 3391869)) (node (lf 127005338427527) (lf 120410416439435) (lf 16443662515) (lf 16107044892)) (node (lf 11812593834) (lf 8929188018558074372242) (lf 3514795) (lf 131953610063926))) (node (node (lf 3288473613) (lf 66524279021593) (lf 6376087631) (lf 3391835)) (node (lf 50031738740763) (lf 1876181) (lf 1630362445917470794) (lf 286736)) (node (lf 12416589993) (lf 15906513101) (lf 1117027414004498644) (lf 15704342558)) (node (lf 16174686377) (lf 9003002018649834406036) (lf 3178789) (lf 13826023502))) (node (node (lf 12013756563) (lf 11584834534455803985946) (lf 8929278099347788546210) (lf 3309929)) (node (lf 319523) (lf 127008023109831) (lf 7584194637) (lf 16643981328)) (node (lf 102816082649227) (lf 1712209) (lf 1121530463204868280) (lf 15435874339)) (node (lf 102816619585683) (lf 118211661586583) (lf 3244337) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 131955220676686) (lf 1204359) (lf 1204359)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3522869)) (node (lf 15944596496403) (lf 12685107355) (lf 1876195) (lf 3457387)) (node (lf 1400995) (lf 8486430125394151096454) (lf 132507057627309) (lf 11677319192)) (node (lf 8633913991695816810658) (lf 132505178595533) (lf 1925307) (lf 16241680498))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 9002857885867424759956) (lf 1794139) (lf 3547567)) (node (lf 118209782145159) (lf 4228341807) (lf 1044962122311188646) (lf 3539315)) (node (lf 56628540203047) (lf 58829979623499) (lf 132506722107568) (lf 1335324)) (node (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 8658034801) (lf 136351119769646))) (node (node (node (lf 13691363466) (lf 133057014022256) (lf 13691363466) (lf 13691363466)) (lf 101167352135830) (lf 1810525) (lf 3457359)) (node (lf 32437673631771) (lf 1728707) (lf 136904835915977) (lf 3539325)) (node (lf 1384489) (lf 1679437) (lf 1099011914909499570) (lf 11677319198)) (node (lf 62125695688745) (lf 6241820755) (lf 3522841) (lf 113262180548666))) (node (node (lf 44533509398541) (lf 16711622839) (lf 14832836817) (lf 3318163)) (node (lf 119857170497674) (lf 56630687899719) (lf 15906726059) (lf 548880)) (node (lf 58827026571307) (lf 1695823) (lf 13872528070710125199416) (lf 11678277678)) (node (lf 63225878454323) (lf 52232775720983) (lf 3326245) (lf 1876163)))) (node (node (node (node (lf 1335435) (lf 14362124374) (lf 1335435) (lf 1335435)) (lf 4094107701) (lf 66526426882121) (lf 3473719)) (node (lf 1237015) (lf 1548349) (lf 1892455) (lf 3285391)) (node (lf 1417385) (lf 7047028807) (lf 1080994217999302828) (lf 1597464)) (node (lf 3288703019) (lf 16174948557) (lf 7852499005) (lf 102266258800686))) (node (node (node (lf 2885902347) (lf 16107044965) (lf 2885902347) (lf 2885902347)) (lf 34638307680279) (lf 12765570287955625000986) (lf 3260741)) (node (lf 117659959222406) (lf 4228243487) (lf 66528037642343) (lf 3424633)) (node (lf 100617059377319) (lf 99739700883462732043010058) (lf 63228563054643) (lf 1597468)) (node (lf 34637770743847) (lf 133605361361107) (lf 3260675) (lf 113261912113206))) (node (node (lf 5301985297) (lf 1515577) (lf 6241869853) (lf 3359063)) (node (lf 32437539397643) (lf 1679555) (lf 136904835670185) (lf 3441023)) (node (lf 3825606697) (lf 7315628109) (lf 7852679221) (lf 1597470)) (node (lf 11215841098488869093392) (lf 7852499029) (lf 3490077) (lf 15369453626))) (node (node (lf 3422773267) (lf 1116994424628740264) (lf 14765719760) (lf 3359079)) (node (lf 15944730714125) (lf 56630687883271) (lf 15772246187) (lf 14630469648)) (node (lf 58827831861259) (lf 114912858300615) (lf 136905641238713) (lf 12483584058)) (node (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3244331) (lf 15705071722)))) (node (node (node (node (lf 873787397950750854) (lf 131955757547606) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416622771) (lf 14564384981) (lf 3359035)) (node (lf 30238247673863) (lf 4094124077) (lf 1612345848116068390) (lf 3457393)) (node (lf 1876141) (lf 14027399367) (lf 13577380161132188794928) (lf 827416)) (node (lf 4094042157) (lf 50033618231379) (lf 1711438234393477180) (lf 117659421818926))) (node (node (node (lf 11476885643) (lf 16644874360) (lf 11476885643) (lf 11476885643)) (lf 11437260579666835849238) (lf 14832853203) (lf 3342663)) (node (lf 48932092846103) (lf 1515697) (lf 66527500754985) (lf 3187075)) (node (lf 127005875314855) (lf 113813212455051) (lf 1666395090623021106) (lf 1875996)) (node (lf 96768768688294) (lf 133605092909203) (lf 3416479) (lf 15369420854))) (node (node (lf 5301854215) (lf 66524279136297) (lf 14832853197) (lf 3490135)) (node (lf 50029859659795) (lf 1876169) (lf 1925227) (lf 196624)) (node (lf 11879653543) (lf 14832738507) (lf 136905641320629) (lf 827422)) (node (lf 132503030849705) (lf 14832836821) (lf 3440927) (lf 133053390143546))) (node (node (lf 10403111059) (lf 34638576050203) (lf 106994141352965631956762658) (lf 3506535)) (node (lf 10478164998020038557708) (lf 113812943986823) (lf 62129722712109) (lf 15704342544)) (node (lf 129204361732267) (lf 13960339658) (lf 136905574121656) (lf 14362001443)) (node (lf 100617462112403) (lf 119311441748167) (lf 3408175) (lf 16643981379)))) (node (node (node (node (lf 13355901063) (lf 15369715802) (lf 13355901063) (lf 13355901063)) (lf 12416622741) (lf 136903762043081) (lf 3506491)) (node (lf 30238650327047) (lf 12685107381) (lf 128108608413863) (lf 3391859)) (node (lf 30239724216359) (lf 15638077641) (lf 132506789224625) (lf 16107044888)) (node (lf 15906218155) (lf 50033618214931) (lf 778303) (lf 126455514972206))) (node (node (node (lf 15944059559947) (lf 136354877866086) (lf 15944059559947) (lf 15944059559947)) (lf 101717107859607) (lf 14698569931) (lf 3457357)) (node (lf 10330573028832560988168) (lf 680003) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 127005875298439) (lf 129206509461643) (lf 134706483585203) (lf 16241279004)) (node (lf 11812593830) (lf 8929206032956583854226) (lf 3547567) (lf 133053121708086))) (node (node (lf 5435957261) (lf 11511025036863824265240) (lf 6376087583) (lf 3440987)) (node (lf 85232590957989897410068490) (lf 1026937276964864194) (lf 1630362445917470762) (lf 1335312)) (node (lf 15637815465) (lf 14027432077) (lf 1103514964915290292) (lf 16107044894)) (node (lf 1080961229026328744) (lf 1761367) (lf 3195173) (lf 14362001475))) (node (node (lf 14161240211) (lf 11584834533905444192282) (lf 827491) (lf 3342697)) (node (lf 352291) (lf 118211393151111) (lf 7584194605) (lf 229400)) (node (lf 129205167055019) (lf 62127843434513) (lf 1990891) (lf 15436374118)) (node (lf 133603213631667) (lf 118761685926086) (lf 3162419) (lf 13825253454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124a426c3b307fd 0x1252427c2bb0582 0xb7a428c0fd0206 0xdf41bb4853863a) (w 0xdec18b837690ab 0x216602586f490af 0x174a42dc6cb0cdd 0x1ac42fc485d8d96)) (q (w 0x19cc35885d68bf3 0x218635886ae90bf 0x218e35786b10d29 0x1aaa2fac6cb0be9) (w 0x12bc2b2485d90ba 0x170436485a090cb 0x21a636586aa90cf 0x1aaa435c6cb0d91))) (q (q (w 0x2194249886d90b6 0x1b2c30b486f895e 0x18c433385e48c2f 0x19d2438c2cb021a) (w 0x21d624c88738b76 0x1aaa43bc8590eb5 0x21e62d0886b90d6 0x21a4304487b90ca)) (q (w 0x21f60ad84d490d3 0x214a43fc2ff06f5 0x22061bc885386aa 0x1a42441c35506f1) (w 0x1b2636488858d96 0x176a443c5a10a32 0x49c0d948898b7e 0x6cc2fa86909117)))) (q (q (q (w 0x223636985a08beb 0x223e2d085bf0da9 0xb841bc45db8bb6 0x2206440837a9123) (w 0x2082449c33d06f5 0x17fa44ac80d05fa 0x4340f885dd0d6e 0xc6c24f84d28bff)) (q (w 0x226619b8370912f 0x164a44dc2210ac1 0x22762d185530526 0x227e293835d0a45) (w 0x22860e384bb0a29 0x144c337c8850cdd 0x13d425784971147 0x218c28a48a58b46))) (q (q (w 0x13d4257856b114f 0x74c0de48a98b46 0x80e10b82029157 0x1292456c38d0a41) (w 0x1de400b48af8276 0x170435d48b18fc2 0x22d634c86469167 0x1832324c6690c91)) (q (w 0x22cc2e948b78b72 0x22e622d87548ba7 0x196a45dc2a50e95 0x1afc30c465b8d96) (w 0x5a45ec5d50c33 0x1aea3bdc7e50ef6 0x1dbc00b48bf8cb6 0xe2416f476f8f8a))))) (q (q (q (q (w 0x230e17e83709183 0x1682460c4571181 0x223c30946cf8d9e 0x231609d81b8911f) (w 0x3407448c783b2 0xe1416f40e981d6 0x1d4423187fa81d7 0x119423087529193)) (q (w 0x1b2c30448c99192 0x18462de86108c13 0x194a465c5d9046e 0xfcc2eb86538d62) (w 0x193e365864e919b 0x15a41f988cf8d56 0x234e45b85d691a3 0x7ac2ec86110471))) (q (q (w 0x1eb43b580168c23 0x17ee2df85fa8ed7 0x93246ac1750379 0x1afc35e48d78276) (w 0x16f62de85d891b3 0x46a2ecc15b0235 0x1de408d48db83a2 0x18a416547799022)) (q (w 0x237e156874691bb 0xaac3a448e18f1a 0x239647088e3855e 0x16d608685b50bcd) (w 0x17622f3c1d511b5 0x15e42bd848d0aae 0xed420145d9820a 0x239e0bf81b891b7)))) (q (q (q (w 0x23a616182c7080d 0x182a475c1d90571 0x23be13d88ed8c32 0x22cc32048f18472) (w 0x23d609d81be91e7 0x1b2c32048f783b2 0x23ee35f865c91f3 0xbf41bc46518ca2)) (q (w 0x23fe179837891fb 0x168c42481d90f4d 0xe743aa49018b4a 0x21cc32a49038ec2) (w 0x1832482c3f3092e 0x169438f45f98bf2 0x1d1c23187968c1b 0x24261618308920f))) (q (q (w 0x242e3ac84631021 0xd5c22b80e90079 0x1d1c154878e807b 0xabc153874a921b) (w 0x1ac4322490f921a 0x1e5423287469223 0x22e645c87529227 0x22e4231845f1019)) (q (w 0x245609d84a89173 0x245e3a784630fc1 0xec48cc13b0381 0xc261bc83770612) (w 0x246e41e839d1041 0x240e2c485831205 0x247616182c90955 0x74c292819f0371)))))) (q (q (q (q (q (w 0x117c414491f871a 0x12bc24b49218ec6 0x24963ad875f1247 0x249e3b184651015) (w 0x24a63b184631035 0x2494495c66f0a31 0x24963ad875f095e 0x1d9e3b38793002d)) (q (w 0x1dd63ee8775002d 0x1d84496c4730eb9 0x24964928762925f 0x50a498c17d0379) (w 0xc7c2694143820a 0x81a499c5250a46 0x6fa49ac21b0a7a 0x1ce249bc12f03aa))) (q (q (w 0x24e63e8875b018e 0x15da369c6690da5 0x149a49dc489091a 0x1a5a49ec31d0642) (w 0xd7428746978b76 0x1b2c340450f8916 0x9f24a0c6ab127f 0x9ba4a1c29902d6)) (q (w 0x1a82137c10f022a 0x221434046a18d62 0x1a724a2c5150d03 0xbfc1bc46cb8d96) (w 0x252649f86ba928f 0x1a724a5c6cb0d21 0x1aac2b548b39166 0x145c34084e0929b)))) (q (q (q (w 0x16542dc86c08d03 0x122c28645b98d5e 0x254646c86ac929f 0x6f24a9c5670b22) (w 0x1adc2d4495582e6 0x43400185dd12af 0x59e0b3816d12b3 0x1a7a0b6c54b0ec5)) (q (w 0x1b2c355495b8d7e 0xf9c11a495d8a66 0x16dc355860b0ad2 0x166c34e869f0b82) (w 0x21a42b443e78b3e 0x14d41f683e1046a 0xf9e2cf859b07ce 0xfb634f86bf0ce1))) (q (q (w 0xa2dbc32309b9 0x24222d4c5ab0b52 0x236434945ab862e 0x182e00f83788b83) (w 0x14d234ec25907cd 0x23b411c469f8a96 0x21a42b548ed84f2 0x16ac1bb4869846e)) (q (w 0x66c0c545ab86f6 0x258615182b892bf 0x43c088896383ba 0x1f640b587a692cb) (w 0x25a61c582de92cf 0x25ae2cf81eb04fd 0x16522dfc5bf0c41 0xa642ca46218a96))))) (q (q (q (q (w 0x25be093849892db 0x11ee085848708f5 0x183a4b8c6170d75 0xcfc1bd45bb8b76) (w 0x25d619d837a92e7 0x15aa1f3c54b07cd 0x22143204977895e 0x22160bf81bc8c83)) (q (w 0x1d7a4bcc1eb0a6d 0x1a64343497b83b2 0x6f24bec61d0d0f 0x6f24bfc19d0342) (w 0x16ec33a498182ae 0x19d60f5827a8b77 0x9f24c1c16b09c1 0x26160b584e112fa))) (q (q (w 0x137a341c6bf0d05 0x149a4bec27d12fa 0xf541de4987856e 0x262e13282b89313) (w 0x9e24c6c38b06f1 0x1adc325498f8b7e 0x18e24c8c6290c97 0x115446046398d6e)) (q (w 0x264e1c6846e9183 0x165a4bbc59b12ed 0x784123499589ea 0x266617a8378932f) (w 0x100c179841705bd 0xbcc202499b880e 0xdbc202499d8836 0xb7c1e883d308de)))) (q (q (q (w 0x145a4cfc99d1336 0x1ac433949a189ea 0x269617e837a9347 0x11ba4d3c45705bd) (w 0xb7a4d4c41708aa 0xbcc1b849ab87ae 0x26be01b81bc935b 0x26c600e80210809)) (q (w 0x1484292815f09a5 0x105c20d82de9367 0x26de17f8406936b 0x10141aa831705bd) (w 0x17e40d949b988de 0x108c16f45f9846e 0x26f61e982de9377 0x15d42bd82210abd))) (q (q (w 0x269e22a89a6937f 0x25f24e0c4110ad1 0x10d41b9497d8b3e 0x271617989c387fe) (w 0x271e22a82df0712 0x1a424e4c33306e5 0xe41bb46098c12 0x125c2dd82369397)) (q (w 0x15e40b084d0939b 0x19bc24b49cf8aea 0x7024e8c59b0a32 0x1a1c27049d38302) (w 0x275e18c837893ab 0xdc2075c38901d5 0x5640a149d9871a 0x5a4edc24d048e))))))) (q (q (q (q (q (q (w 0x18a2382c70f0e0a 0x18a6165800312ae 0xb7a4abc2250ac1 0x12344df49dd8722) (w 0x5ac4be49df8aea 0x1e54230879693c3 0x2034069873288c3 0x1e5c22d879893c7)) (q (w 0x279e227859693cb 0x11e24f4c59b09ea 0xc641824479890e 0x27b601c837a93d7) (w 0xdc24f7c3b30805 0x12c37149f18676 0x3ea4fac78d13e7 0x179a4fbc463012a))) (q (q (w 0x7dc12349f984c2 0x17522f3c5e713f2 0x99c26a49f98d7e 0x914255831b02c2) (w 0x15a24fdc13b094a 0x152c435c5a110d6 0x27fe47d86cc93fb 0x18a2500c5a1085a)) (q (w 0x9f2192c3250656 0xcae06389f7117a 0x1432501c41d0805 0x13d426e450d86c2) (w 0x281e2608526940b 0x282606e82a901f5 0x282432ec9f90cb9 0x18a24fcc0dd0862)))) (q (q (q (w 0x149a1cbc39f072e 0x10844dd439f895a 0x27761c789dc9377 0xca4505c0c90861) (w 0x14840d1850c941b 0x15fc1df4a0f8a4e 0x31c07d4a118b0a 0xbf42034a138552)) (q (w 0x26064c081c0942b 0x8d250bc32306ed 0x134370488f911e 0x286e2ed80fa9433) (w 0x3ea469c8d30469 0x131425248cd919a 0x1b4c32b4a1d826e 0x287e1f986d38b42))) (q (q (w 0x1682510c5db1411 0x1af435f86cd8d9a 0xb2a512c5911447 0xab450f46338c66) (w 0xdf42374a1f8142 0x28a61c68376944f 0x15d2451c8a30925 0x19a432b4a2b8a36)) (q (w 0x1b8402687468caf 0x28be2df86d4945b 0x144a518c5a104fe 0x184a519c86510c6) (w 0xa6439446138c4e 0x28de1c68378946b 0x100a51cc37d0a25 0x9ea51dc3ff003e))))) (q (q (q (q (w 0xddc3ca4a3d8532 0x1afc35e8596947f 0x1abc358865e8d7b 0x1ac630982388d5f) (w 0x290651d830707fd 0x273a521c40907fd 0x10742374a45883a 0x29262018796948f)) (q (w 0x914123801d0285 0xab40ff878c9497 0xf544e74a4d921e 0x294605080fa949f) (w 0x294e1b0835d08dd 0x293e16f89bb149d 0x124a364c6c90b41 0x1ec1234a55895e))) (q (q (w 0x296609b84a494af 0x1642316c62d0595 0x29762898a5b8b82 0x128c25280210609) (w 0x298618084aa94bf 0x21f6251887d0955 0x15d2531c4ad0a25 0xcfc1bb4a658982)) (q (w 0x1e3412c870694cf 0x29ae19a837694d3 0x15ec536c15b09a1 0xdd6170837494df) (w 0xb2a538c0dd0861 0x1b442d046318c62 0x12fa539c6990da3 0x5362498499029a)))) (q (q (q (w 0x1e5253ac41d1481 0x26441654a77945a 0x198e33486629323 0x1e8a517ca2f0b41) (w 0x1c1a53cc79f10f6 0x29f653c8a7b8822 0x1d1a53fc38d1365 0x105c5204a4d949a)) (q (w 0x9ea230c79308c2 0x29543d14a2f945e 0x24443394a818f3e 0x244614782b88ce7) (w 0xdb4323ca730c8d 0x16844ff842e94e7 0x2a0e174836c93ff 0x1482542c2fd07fd))) (q (q (w 0x47424a4a878982 0x2a2e133878c9513 0x99c2bc48df91be 0x11ee164847a951b) (w 0x81a23cc10b08f1 0x4140a042078212 0x1576246855c8283 0x157a1ddc2c70775)) (q (w 0x42c23e455f891a 0xc16161830488fb 0xefa102c1090409 0x41c0c243bf858e) (w 0x61e0838186830b 0x6220c5c1070315 0xb1c1dc4189820e 0xef616383bc8773)))))) (q (q (q (q (q (w 0x5121e0c2c70781 0x122444b4145820a 0xc1e1618306912f 0x158244dc48d1135) (w 0xb141a24561891a 0xd0e1628342868b 0x214a1a0c2c50681 0x12242684853858a)) (q (w 0x135624484d489a3 0x142a284c48b0a11 0x1224269450b8916 0x80e084820289a7) (w 0x262249ac1091269 0x41c4af4989858e 0x27ae16189ea92bf 0x28424abc3db12ad))) (q (q (w 0x169c4324a11858e 0xcc615e833090cb 0x12f2197c2bd065d 0x120425f44bd8902) (w 0x7ce08081f2897f 0x7ba0f8c10103e1 0x120c28041ef8202 0xe9615f83a48a03)) (q (w 0x5c21d3c2bf074d 0x3f4096417181fe 0xbc615d82f0825b 0x11d223bc10308ed) (w 0x117c50444758206 0x22862d388a09413 0x2942437c5a710dd 0x4042ff4a51855a)))) (q (q (q (w 0x179e00985e68bff 0x23c2184c0110611 0x23a44cd48f1854a 0x59e07f81669337) (w 0xcaa192c2bd0649 0xafc1cb432b8552 0x267e474899e872f 0xa2d8c5b10005)) (q (w 0x16b400145b38b66 0xe2d780028b5b 0x4322d7c5dd0219 0x178408645dd8bbe) (w 0x17862f1810c8bbf 0x552086c5e50219 0x181410a41558bd6 0x85630382148bc7))) (q (q (w 0xb2a158c6230561 0x18bc16545e58c56 0xd4e31f83528597 0x17322d0c6d50b41) (w 0x1a640aa45cd8d7e 0xd4e34c835282ab 0x173a2e2c6690b89 0x189c2e345cf8cd2)) (q (w 0x174631385d08b8f 0x17b210ac6270429 0x1ae42d645eb8d6e 0x177635c85dc8b5b) (w 0x177a2f2c6b90bc9 0x1aa431645df8d52 0x1816347868c8bdb 0x1782001c68f0005))))) (q (q (q (q (w 0x1a3c16545e18d1e 0x16c633385b08597 0x17ca303c6670c61 0x18942d945f38c4a) (w 0x41608280168b67 0x5a085c10b002d 0x42400b4107820e 0x188e3a280168213)) (q (w 0x5a312c77f002d 0x1e1400b46278f0e 0x18b639380168c57 0x5a317c78b002d) (w 0x1b7c00b46318f02 0x26004811a802f 0x46a007c00f0235 0x1dc408d40138026))) (q (q (w 0x11de16084768237 0x11da23ac2c108e9 0x11fc23a447788fe 0x18fe164847888eb) (w 0x225a23ec48708f9 0x12344ab466782b6 0x42e164810a8cd3 0x188a08dc7e70235)) (q (w 0x1fac31246238e9e 0x189e3fa86268c4b 0x18b2315c7f30c55 0x1fe4317462d8e5e) (w 0x18c63f786308c5f 0x294200bc6e9002d 0xa9c4a1468d88c6 0x1a6622f89f88d1f)))) (q (q (q (w 0xc2201ec3630079 0x118c50f4309800a 0x103c205860686c7 0x103e11380128817) (w 0xfd2354c35708dd 0x23ec329843301f2 0x2a0a35bc6cd0d9e 0x1afe3ca86b98652)) (q (w 0x1e8425784f50a25 0x293c3d386d58afe 0x23ec32146df8f46 0x1d1c06989f68dd3) (w 0x1afa393c7070e52 0x149a35fc37d071a 0x253c0d1810f09a6 0x1c9a3a2c9b30e5f))) (q (q (w 0x1e64526888d0b7a 0x1c9e3cb89e50f1e 0x28f23b8c2a51515 0x1864394877f81a6) (w 0x13cc53f47818d9a 0x1aec4f485970f46 0x9ec30c86170d9a 0x111c39480d30532)) (q (w 0x222450447858f3a 0x1e8c36a87470d36 0x1e14237899306fa 0x1e7c2bf87a10f4e) (w 0x80a3c2c08f03c2 0x1e142bc8787847a 0x100c5208079149a 0x1e7416f8727082e)))))))) (q (q (q (q (q (q (q (w 0x160c3c785470f32 0x1c9e2bf879308f2 0x34c14c88ef0469 0x100c3cb87290136) (w 0x1e34101870700f2 0x10842bc8267049e 0x1c9c2ce85a30f4e 0x151c2c181e10f1e)) (q (w 0x1e4c3ce82df08f2 0x243a393c57f0f32 0x1afc53e47858b06 0x1e5c4f286d1116a) (w 0x11bc2d1879f0f32 0x1f9e22f87468f17 0x13d4289869110ce 0x29044c987a3095e))) (q (q (w 0x168c1be87850f16 0x15541ed87a708de 0x1e7c393854907b2 0x1e643c9879d05be) (w 0x1b7a393c57f0f42 0x1b4445a86970d7e 0xeac3cb857f0f42 0x1e7c3c9879d05be)) (q (w 0x113c39446df86fa 0x190c19488fb085a 0x293c4c986bf0f2a 0x1e1436f85a30f4e) (w 0x1e843cc879f08de 0xf441e983950afe 0x1c9c1d589e50f2e 0x16043c9879d05be)))) (q (q (q (w 0x3c00481088dbf 0xe3c36a87a28e4f 0xcdc1bb46d586fa 0x1e3c3f387808f17) (w 0x11e42a3858303c2 0x1e142bf87990f26 0x225e3f387988fd7 0xc8c19483730f29)) (q (w 0x23be3a380dd0866 0x111c21780d30e51 0xfbc17088ee9287 0x23ba4abc4090f2e) (w 0x250c237895707ee 0x1a5c32b86630daa 0x15fc3d086d1111a 0x26e236ac3950f4e))) (q (q (w 0xddc1fb83fd06ae 0x27943ca838506f2 0x160c3c786d508ba 0x1e7c3ce87930fd6) (w 0x1e143cc86df05b2 0xd8415b85248dab 0x1fae2bc838f08de 0x1e02477c79d139e)) (q (w 0x1e3c477841d13ca 0x11e42a3858303c2 0x15fc3cc86df0f26 0x1b324a1c6d50f0a) (w 0xca4500495791f6 0x27a647786de9373 0xfc404d89db0f19 0x1ec040888d0cae))))) (q (q (q (q (w 0x27941dd8707000e 0x27a4204841d0f2e 0xb6436a8943072a 0x149236ac7850dbe) (w 0x22f44fb494386c2 0x1ca43a380d30efe 0x1fac20e87970e0e 0x16942d187a30f4e)) (q (w 0x151c2c181e10f1e 0x1b8402687948fd7 0x168c47787a693b7 0x1e52477c6df0daa) (w 0x113c04a86990652 0xe3c394874706f2 0x160c3c785a50f46 0xeec38380071212))) (q (q (w 0x1e9c477841d0f2e 0x1e1436a87eb0b46 0x1b7c16c879308f2 0x1b562bf87a10f32) (w 0x53c3f5c31110e1 0x159c2b283cd0326 0x3d413e85130a2a 0x16fc34b886101e6)) (q (w 0x1b1c36186c10ba2 0x34c25784f50b2a 0x283c39487a30532 0x1e6c3ce844706b6) (w 0x1e841a387650f22 0x117453e8796879b 0xe3c1c287951482 0x82426983cd08de)))) (q (q (q (w 0x1e142b0878f0222 0xb643cf87930b06 0x1e9c2a4857f0dbe 0x29e422e8794879b) (w 0x29e2477c38f070a 0x27a620487990fce 0x27e625a84b710e1 0x16442b282970892)) (q (w 0x219c46c86ab0b26 0x26cc27987e70d9a 0x82448788ef13d2 0x10242c185610f1e) (w 0x1e6c3ce87a7079a 0xb643cf87650f22 0x15243cc86df068e 0x191c35c43cd8daa))) (q (q (w 0x1e54520845d0f2e 0x191e237837d070a 0x1aec433845d147d 0xd6c39482990b2a) (w 0x191c3cc844706ae 0x1b7c3cf87930f0a 0x15242bf87a10f32 0x191e2c1878f0daa)) (q (w 0x1aec394844f12d9 0x10744f2890f10ce 0xf342c1878f0c8e 0x14ec36a85490f32) (w 0x1b2428b43cd8daa 0x1d961fc82468c8f 0x2922477c5a30f4d 0x166c50989f7011e)))))) (q (q (q (q (q (w 0x136c2cc496d8b3a 0x23ec46c827d0862 0x25b438345998c32 0x16642ea84690e8e) (w 0x111c39480d30532 0x16742cd85490f42 0x16642ea496d8f1e 0x3744fb844f0532)) (q (w 0x1e5c3a387070e52 0x160c3c7896d148e 0x23bc2d287a3071e 0x152436f857f0f42) (w 0x180a36fc59d0b36 0x14ec36f496d8b62 0xf363cc86d5079a 0x1b562b488cf07e1))) (q (q (w 0x1e8a36fc33306ed 0x27a61c788cf8b4a 0x1a321e6c5810799 0x28343a34a018192) (w 0x1e5250fc88d0cc6 0x11744f28a3d950a 0x149c0d1894e9493 0x1a1c3684a4f8a42)) (q (w 0x29463d087a3140a 0x29ce1ff82e114e5 0xebe1d783ab13c9 0x10c447d890f0d99) (w 0x1e3c223872901a6 0x22fc2184a7d8652 0x113c069859714ff 0xb8443e4a838532)))) (q (q (q (w 0x1924238836d1517 0x2a3e3ce888d14a2 0x1c1c22780950d31 0x1e5c548c7290e8e) (w 0x2a562aa8a649527 0x1e1454983ab14e5 0x2a4a539c46f06fa 0xca453e8a73082e)) (q (w 0xb7c2bf87a10f2a 0x160c3c787930f3a 0x1b32539c5810f32 0x13d42cb88d90f0a) (w 0x29f63d082990f46 0x126c2a381e1145d 0xe344ec8a4f0f0a 0xf6c223832314fa))) (q (q (w 0x1ca4069829907a6 0xf4c54287971522 0x27dc2e985968937 0x1c1c14c844f01a6) (w 0x2a122e9c7290e8e 0x174c3cb8a7d8756 0x264c3c287a309ea 0x174a24dc7a10936)) (q (w 0x1e843d184f50f0a 0x1e642c1878f0afe 0x91453445d38b02 0x151c2b5849d049e) (w 0x1e0443381e10d56 0x16043cc85830f1e 0xe345278785095a 0xf643cb87a70ba6))))) (q (q (q (q (w 0x102420b83d11376 0xf342bf8a730936 0x1e3c3c9879d05be 0x126e2c087990b06) (w 0x279422e84171479 0x16043cc849b075e 0x1e4c3ce82df079a 0x126e3648512875f)) (q (w 0xdda2e9c44f1419 0x1ec1dd46c986ae 0x28f62e085928f03 0xca451f4a698a2e) (w 0x230c3ca4a3f8646 0x1d9a539c3230652 0x2a4600780130012 0x2a5e256811d0951))) (q (q (w 0x2a661d7838514ed 0x1ca454dc0c913ed 0xca45474a9d8e0e 0xdf41c783850f2a) (w 0x15fc3d083af079a 0x28fc3d04a8f8f0a 0x2a7e547857f147f 0x149413d82b7132d)) (q (w 0x24c3d185bf0f1a 0x13cc27a8665011e 0xa6454184310d32 0x1d1c39480dd089e) (w 0x1e145478a9f0e0e 0x160c3c7857f0f42 0x2a7e2608a0e951f 0x1ca43d184f51505)))) (q (q (q (w 0x2a863d0879d153e 0x28fc5508a471525 0x160c3c78a8f1532 0x244251fc3cd0afe) (w 0x13d43234a8f849e 0x2a4e0ab82448c8f 0x1e622edc5db13ed 0x23f251fca3f0b02)) (q (w 0x279422e8795070a 0xc0c20349e58f32 0x28fc2c089e49533 0x2a521d7c3cd075e) (w 0x1e8c3d389e58842 0x1e4c16f85a50b46 0x28fe1d783cd0f3a 0x1e8c2d18a9f0f4d))) (q (q (w 0xf342bf879d0b4a 0x2a861d78a3f13d2 0x15dc2ea85490b31 0x2a7406e844f0532) (w 0x1e5c3a38729056e 0x1e9c260841d113e 0x1e642d285a30f46 0x160c2c0846f0f1e)) (q (w 0x167451f89e91542 0x1e841e683af0b36 0x8bc29a43af8afe 0x22cc2c8422f87ea) (w 0x152c23984f50a62 0x27a62e085128b33 0xe7435f86e90859 0xe343ca832908ba))))))) (q (q (q (q (q (q (w 0x28fe170836c8d7f 0x164454ec8d90ce1 0x2a0623984f51502 0x10ba550c0931435) (w 0x19441f84aa3917e 0x104404a8aa5885e 0x23cc1b64aa7873a 0x23ce27a83290b22)) (q (w 0x1b52524ca490f31 0x9b454846d58136 0x10ba554c79d04d6 0x1c1c06489f70cba) (w 0x2a2c4794aab8e8e 0x1e743c987a108fa 0x1e8c3d287a70a96 0x34c551859491e7))) (q (q (w 0x243c4334a8b8532 0x1e3c14c85950d76 0x161c3c74aad8b0e 0x16645458aaf8f42) (w 0x152c54045998a96 0x1e82540c79f0f46 0xffc1708a81155a 0x1e7c2cc839d0f2e)) (q (w 0xfba2ccc7a30a96 0xb8435d864f14f6 0x11f427a887d0b22 0x2a2c3c785870f42) (w 0x152c3ce8793073a 0x1e8c1d787a50f4e 0x2ac61bf86e0955b 0xebc487858711e6)))) (q (q (q (w 0x13d455748f38f46 0x2abe2ca85910532 0x2a143ca88f310cd 0x1aec2cc8aad0f2e) (w 0x1e9c2a587a3155e 0x166622383af0f4a 0x1662479c2590acd 0x1ca41e983d70fce)) (q (w 0x1e7416f84550f32 0x1b042c845998f26 0x14c44d986a109e6 0x161c3d084730d7e) (w 0x1e741ce8a8b0f1e 0xebc3d287a70a96 0x43c26946bf8f3e 0x2ab64d98a4f0a1a))) (q (q (w 0x26cc55684e506ed 0x1e5c5208aad871a 0xf4c1eb84470d7e 0xb7c22a87990e52) (w 0x1afe2cc87930f3a 0x8ac27c86070561 0x14d42b3859105c6 0x218435d836d1432)) (q (w 0x197c32d88b50d42 0x287c256842d0cc2 0xe343ca8a5f0652 0x1e443cd879306fa) (w 0x152c3cb839d1516 0x8ae1d787a5088e 0x10b429884d90b21 0x196c36582b191b2))))) (q (q (q (q (w 0x13662a586ab0d5a 0x12b426c8a7b0ac9 0x1e8423e822b149e 0xe74545878f0b0e) (w 0x1ca422383c30f2e 0x1e9c2a584550f32 0x1e7416f83af0f4a 0x8ae35f85990f26)) (q (w 0x1afc1158a8514ed 0x1e7416f83d307ae 0x2ab4230422b8f26 0xf5c2cc822b1492) (w 0x1e7416f845507a6 0x1dc43c7422b8f26 0x111c46f8aaa88c3 0xde226cc39d0e52))) (q (q (w 0xd1400285999212 0x1e6426c87968d7f 0x15e41d787a508aa 0xb7c1eb83db0456) (w 0x10ba26cc7930f3a 0x1dc62ca877f0a5a 0x1b3435d861911f6 0x1e6e069829910ce)) (q (w 0xdb2230c78f08c2 0xca455885130c82 0x11842c387a109ea 0x1e8c4e78a850f2a) (w 0x1ca41d787a50f3a 0xb842ba84ad0af2 0x1414292446187fe 0x1b3a320caa9056e)))) (q (q (q (w 0x11cc24989a311be 0x29d41c686410f42 0xb842308a650f3e 0xf4c22384d907fe) (w 0xebc3d284550f32 0x8ac2ba84ad0af2 0x1e7416f83d707b6 0x11543cc87e70f26)) (q (w 0x8ae3c9879d05be 0xfd2230c0c9154d 0x286a26cc37b05c2 0x22d620187e7811e) (w 0xae246fc4bb10e1 0x96436a4a19849e 0x16e62dc85688dab 0x287e23885490a61))) (q (q (w 0x1ca43a3844f08c1 0x250450244618e0e 0x25062a5847310ca 0xfca524c3a91481) (w 0x241a53dc6531122 0x113c5404aad882e 0x22d448785870f42 0x2a1439487470192)) (q (w 0x11843cb83ff05c2 0x2aba45aca771326 0x3242a5844f1546 0x264c3d187290e8e) (w 0x1e9c45a839514ee 0x22d611583af0f4a 0x219c35d8a350b25 0x1e544c987a309ea)))))) (q (q (q (q (q (w 0x1e3c487854b145a 0x1e642c285890f42 0x1e943d3822b116a 0x113c54548b5875e) (w 0x13fc27e8870946b 0x2a062c4879889ff 0x176a545c90f08c2 0x1ca43a38aaf818e)) (q (w 0x11843cc85890f1e 0x105c3cb87071516 0x1e4c3ce82df116a 0x11861d787a50f4e) (w 0x11cc45148b5912e 0x1e8c3cf84f5095e 0xb844898993150a 0xdf448383a907fe))) (q (q (w 0x16143d08aad08de 0x1e943d38461116a 0x1e4c3ce82df075e 0x113c55544618456) (w 0xe4c23748b58e52 0x2aae1ca84029517 0x2ab612785490af1 0x113c256854914b9)) (q (w 0x99c394857b0af2 0x161c3d084f51563 0x23861be890f11c2 0x1e6e394844f0f35) (w 0x1dc622780d30ee1 0x1d1c3c680c91541 0x13d455887070e52 0x1e6c3c785870f42)))) (q (q (q (w 0x10843d188e106fa 0x24c0f5888e8f37 0x99c38387470f1a 0x264c3cd48e1849e) (w 0x11bc1d787a514ee 0x1e7416f84210456 0x144a3cdc4610f26 0x12b42a48aa1947a)) (q (w 0x1ca42bd85790532 0x264c3d184f511c2 0x1e843c7890f14ee 0x1e6c3cc85850b12) (w 0xebc3d2846f06fa 0xb7c23084210456 0x15ea3c7c7930f3a 0x12b4054879b84ce))) (q (q (w 0x11cc22288a300ee 0x28ec3cf82e106de 0xea454283ff0806 0x16143d0890709ea) (w 0x264c3d1846f06fa 0x1e3c48988970842 0x1e7416f822b08c2 0x8ae1d787a50f26)) (q (w 0x1186064844f085d 0x101a3c7c587121d 0x1e7454848e185c2 0x26464c883a69523) (w 0x2ac6256811d0949 0xffa559c4f50b21 0x10b455ac2e1072a 0xffc03d83be956f))))) (q (q (q (q (w 0x11f42514ab9880a 0xe9e32683a69577 0xe9255ec3590685 0xe96299853100e2) (w 0x101254cc0a71531 0xd2c26e4abf85c2 0x152c559434b869e 0x2b0604783f0869f)) (q (w 0x2b0e255831b0949 0x812562c3030809 0x1f41234ac78432 0x2b2e1908a4e9593) (w 0x1e82566c2e907dd 0xbe455c4acf8b0e 0x130c5274ad185aa 0x23c55544c385a6))) (q (q (w 0x2b4e0ff82449557 0x50256ac2670571 0x2b5e25284a30042 0x9341258217040d) (w 0x2b6e1e8885295b3 0xb7a56ec24f0aed 0x106416f4adf8996 0x131c2514ae1883e)) (q (w 0x2b960538ac495c7 0x2b9e251831914bd 0x2994574c3db137d 0x132c4df4aeb8982) (w 0x140c2904aed85aa 0x2bc62af857895df 0x26fa579c49f0495 0x5c257ac2d5063e)))) (q (q (q (w 0x14c22f5c5af0bd6 0x93257bc6cf0d42 0x125a57cc0a503fa 0x98c2bc4afb895a) (w 0x2bfe112855e95fb 0x8aa580c0c31435 0x291a581c2d505b2 0x157a582c35506ae)) (q (w 0x101a583c4d10222 0xe745664af395e6 0x2bbe4ee8aee959b 0x2bf2566c6d31599) (w 0x24c07d4afd8aae 0x2c2e15082b89613 0x14a2586c1ff1495 0xc8c1ba4529856e))) (q (q (w 0x1dc614c877086eb 0x196c1f783750859 0x1e2c16f4b0f8c9e 0x2c4e19d83769623) (w 0x128a58ac50305bd 0x156c2bc4b1785fa 0x76c5548a911633 0x2c6e191837a9553)) (q (w 0x18e646e86390661 0x2c7626684c10285 0x224625688910925 0x2ae22bec5490af9) (w 0x101a58fc2d505e6 0x179431a4b21872a 0x12dc09184948bcb 0x8b611685669647))))))))) (q (q (q (q (q (q (q (q (w 0x1452587c39d161d 0x15dc15c84ad0386 0x2c9e1ab89aa964b 0x15aa539c37d14e5) (w 0xc6c1b84a97952e 0xedc05284029653 0x2cb61ac85209657 0xdc2597c35906ed)) (q (w 0xe1c4b44b31866a 0x2cce11e854692d3 0xb7c1c584cb149d 0x26b61c589ac966b) (w 0x151c2c180790405 0x149a59bc4030af2 0x2a5c11b4b3982ba 0x1cbe1ac872e952f))) (q (q (w 0x26ca596cb2d149d 0xc6c527472f8e5e 0xd5c4de4b3b86f2 0x2cf630081ee937b) (w 0x293a59fc43f06f5 0xc4c2494b41895a 0x2d1609f8a609687 0x29461bb832314a1)) (q (w 0xefa180c30106f1 0xbf44b94b4787a2 0x101403d8a849693 0x1dc50a4b4b85fa) (w 0xc8443e4b4d80fe 0x195c3524b4f8946 0x2b8e17a8ae28d4b 0xb7a5a8c6970a25)))) (q (q (q (w 0xe741f849999332 0x2d561ce83ee96a7 0x29e243cc8790ad5 0xedc1ff4b578a96) (w 0x1abc2b34b5985e6 0x152c1ce86d48d5f 0x2d6e2c187a48dab 0xde417086d316a9)) (q (w 0x1e9c4d98b568da7 0x2c0c075841d05fa 0x1e4c3ce8a2d0f2a 0x1b2422c4b578812) (w 0x2d5c2798a2496bb 0x106c3d3854b06f2 0x1e5458180eb083a 0x113c3c9879d145a))) (q (q (w 0x1e5a5abc7290f32 0x3ac2048b570da6 0x1e7451687951606 0x11ba369c7990f26) (w 0x2c0c07586d316ba 0x28b43ca87930f3a 0x2d5e36f89b48da7 0x1e545818b5f81d6)) (q (w 0x2d863c9879d145a 0x26ea5b1c43b06e1 0x2c0c0758b658dbe 0x1e4c3ce8a2d0f2a) (w 0x2c0c169842496cf 0xdc419d8aba96d3 0x2da411583210632 0x2d9c3d3854b14f2))))) (q (q (q (q (w 0x28b43ca8b0301d6 0x102429587930f3a 0x293a53cc6d316c2 0x8ac190831913e2) (w 0x1e4c3ce8b0301d6 0x2c0c0758a790dbe 0x1e4c3ce8a2d0f2a 0x3ac47f4a798da6)) (q (w 0x1e7451687951606 0x2aee22b822b0f26 0x16143d0847314a1 0x1e7458180eb0f3e) (w 0x1b4c51687950f26 0x294417a8b6294a3 0x29e423784570456 0x1e4c3ce8b0301d6))) (q (q (w 0x29463698a2d0f2a 0x1e4c5b0cb131669 0x3ac5894b638f3a 0x2c4e3c9879d1606) (w 0x124c29883e30ac9 0x1b3c4d186a110c2 0x283c3cf84ad08e6 0x152c58987a10986)) (q (w 0x2aec3cb8b630f4e 0x11bc22b822b14a2 0x2c0c07586d314f2 0x1e4c3ce8a2d0f2a) (w 0x11644eb846e87c7 0x28b43ca8b0301d6 0xebc16987930f3a 0x1e942c083e30f4a)))) (q (q (q (w 0x78412243e387c6 0x275e2df827c8da7 0x22d2516c6c905bd 0x1e9420e8797073a) (w 0x168c3d38423075e 0x2d7245ac79907c6 0x3ea528c5251552 0xb84049849310be)) (q (w 0x1e841bc878d08e6 0xf6c2bc864104ce 0x1e945288a5308b2 0x132c266879f079a) (w 0x168c3d384ad0982 0x1d1c06487071326 0xe3445a87290f32 0xf8c53b85a50f46))) (q (q (w 0x149c15b857a879b 0x22d42d187a7079a 0x29dc2d287a3071a 0x130425143cd87c6) (w 0x1e743c98b648c83 0x26ea3c6ca77079a 0x1e4c3c6885f870a 0xf8c4778a770f3a)) (q (w 0x22d62c089be8f1b 0x1e8a528c26d0af5 0x115422b85a516c2 0x29e63ce879308de) (w 0x23bc53c838d119d 0xf8c1e6878d14ee 0xf8e1ed8afe879b 0x157a3c6c1c30571)))))) (q (q (q (q (q (w 0x23be2bb88cf87b2 0x29a253cc55f0aed 0x1e3c1e64a698b3a 0x2aee14e88709553) (w 0x2c4e2a9855109fd 0x167425d825d0ad5 0x2d86069842e96bb 0x2d8e00e807b0209)) (q (w 0x6f25b3c2990b2d 0x2dae13e8b6982c6 0xbfc20283d11101 0x12ec27f4b6d936e) (w 0x1643d744bb8972 0x35406c85b296df 0x2dce02686e296e3 0x1edc009800f0ed5))) (q (q (w 0x2dde2a5853096eb 0x1eba5bac00916e9 0xf441dd4b79809a 0x26040a281c096f7) (w 0x2dfe0ec81be96fb 0x257e0df895f0381 0x2bbe2108aef1375 0x14925c0c1330949)) (q (w 0xf443c04b8389ce 0x2536327894c8f03 0xfba5c2c3550689 0x2dd2328c4330ca2) (w 0x21b424b4b758f6e 0x56c0a2486d8ad6 0x2e2609981b8970f 0x2e2e150829f16e9)))) (q (q (q (w 0x7025c6c0d30d1d 0xa644f04b8f823a 0x1a3c4b8899493c3 0x2b2c39749718532) (w 0x2ba657485749597 0x2c1e4df8b07139d 0x22025c8c94b0a25 0xe2c1b84b9387ee)) (q (w 0xfb61f68530972b 0x18ea5cbc21b0409 0x13cc28b4b998bbe 0xffc5b184049737) (w 0x12b408e8868973b 0x1262434c4a30956 0x6f22ddc2370b76 0x74c4994b9f833e))) (q (q (w 0x147c0de4ba1821e 0x2e960ec81bc9747 0x145424a81ab09bd 0x166c34b88730d0e) (w 0x2e9e5a384048357 0xde25d4c0790211 0x2b6c2024b85970a 0xc641834adb86f2)) (q (w 0xed45d5c4070806 0x2ebe0e5810c975b 0x11125d8c4c1170d 0x4e44af4bb38686) (w 0x2ede09d824a976b 0x2ee608381050381 0xddc17e803b16f9 0x56c0a04bbb86f2))))) (q (q (q (q (w 0x26ca5dec4a30956 0xf442024bbf965e 0x17e24dbc2ff136e 0xbf425545f98b3e) (w 0x2f0e17e8bbc9783 0x4440ac8207048d 0x101a5e2cad90286 0x4844ac4ba7974e)) (q (w 0x11cc29841218252 0x2f1e0e486e48253 0x14525e4c2f3160d 0x15e42568549147a) (w 0x24ec41b4a3d8af6 0xaec2f282f09797 0x2f364ad85348bcb 0x8ca5e7c5fb0365))) (q (q (w 0x940aa4bd183d6 0x122458b882a804b 0x2b6c50a4155890e 0x2e4a56dc2fd134a) (w 0x76c5854b9387a2 0x2f5619184e297a7 0x10125ebc2fd0951 0x19c25ecc3210636)) (q (w 0x2f6e24c84e30d06 0x14d25eec2b30af1 0x22dc3508235155a 0x7ac1f34aad8b3e) (w 0x215642a851687cf 0x6cc13c811d0da5 0x164a5efc5fb0b7e 0xbdc4c6495192a2)))) (q (q (q (w 0xe2e1c58b3a931b 0x9e259dc4c10949 0xa4e15281e30526 0x2c52152c4eb0689) (w 0xd5c1a24b15927a 0x2f8e18d890897c3 0x24225f2c4f50b25 0x151c2c54be78632)) (q (w 0xfc020895897d3 0x33404380f297d7 0x2fbe239853297db 0x2fc637c804d0ebd) (w 0x1b945f9c04d0e95 0x13c02c86da97eb 0x1d4402586ea97ef 0x244c1e64bf997ee))) (q (q (w 0x2ff620e88c897f7 0x1cc25ffc37f0a31 0x30063e38751018e 0x1f543af80c70e79) (w 0x30165fc8bfa9807 0x17c24c7c98f0b41 0x189a2f8c1710b62 0x189e419800f0012)) (q (w 0x301e0ea81d10011 0x30260ea81d10e4d 0x1dba605c7590025 0x30363e7800f0012) (w 0x1d6400780090c45 0x2dd41568c0b9816 0x22ee45d874896eb 0x2408381050371))))))) (q (q (q (q (q (q (w 0x1ea2607c11b001e 0x304645d82ad0552 0x812606c0131819 0x303a609c28d0b06) (w 0x30564aa8c0f8026 0x25fc6074c178eb2 0x306e1e983be9833 0x4e40e04c1d8872)) (q (w 0xca453f8994983f 0x159a53fc59f0b3a 0x25442b3495d92ba 0x8ec1464c218b3a) (w 0x12bc6104c238372 0xd744a74c2189ea 0x6e2612c5230a4e 0x152c51a4c27850a))) (q (q (w 0x30ae56183049853 0xeea616c39d1469 0x5640df4c2f880a 0x1414499415982ba) (w 0xca45414c31822e 0x30d6223846e9867 0x149a61bcbd909a5 0x181c5d74c3993ba)) (q (w 0x16d43368476975f 0x30f6194836c9877 0x2261fc1390499 0xb7a620c26b04da) (w 0x152c4214c43875a 0x311e2a586fa988b 0x2e9a624c04f0dad 0x161c0c44ba78b06)))) (q (q (q (w 0x167c2ce86d49897 0x167c55246d58822 0x304a552c44f073a 0x1ee2626c28d00f2) (w 0x4c40df4c4f88e6 0x314609e81c08263 0x314e0de817d0ed5 0x31563b582ad0c45)) (q (w 0x1674194837f0d01 0xb4c16a84588d03 0x1ef4156875e98af 0x113c2c487b298b3) (w 0x31762c3875c98b7 0x2a262fc4f50eb9 0x6fa630c4031476 0x11f42524c63827a))) (q (q (w 0x3172632c5870b06 0x6fa62ec5a51342 0x15fc23d4c67803a 0x45460b4c6989e2) (w 0xc845364c17821e 0x29ba635c5770af2 0x31ac2af83d905aa 0x83c1a687ea94df)) (q (w 0x16442898197029e 0x65e2d285150b26 0x9123f5cbf90e8d 0x12bc28a4c6d836a) (w 0x31c620388c898df 0xb5416689dd0985 0x31d61aa82de98e7 0x11ba63bc4c10a45))))) (q (q (q (q (w 0x9b42bb4c7993ba 0x85c47588e498f7 0xca43aa4c7d83ea 0x3206194843098ff) (w 0x320e279828f0b2d 0x9c451188f51175 0x1b1c2df8b8d0e8e 0x1b2c11788669177)) (q (w 0x8be2c886bb0c9e 0x2582642c9dd160d 0x32142ad856f0b0e 0x43c3a787590ada) (w 0x1d7418f84d102be 0xdf42278a5d09ea 0x1d7c25685a50a92 0xa740b385f0990f))) (q (q (w 0xcc1d0820d04e6 0x14c4299859305de 0x23643a984dd09be 0x1a4c1ff893f0d96) (w 0x228c28982e10d22 0x16143ae892f09ea 0x1d343a18c870eaa 0x12b42a4837d0eae)) (q (w 0x13440a383d50ada 0xe343af85a5063e 0x1d3c07585550ec2 0x51e392875b0eb2) (w 0x1c92139c4f51145 0x124a643c555190e 0x1d7449786b90ce6 0x124a339c2e908ba)))) (q (q (q (w 0x5dc3a343ed87da 0x146c5fc8c0b09e2 0x51c2ad8c87099a 0x1d3c1b68323190a) (w 0x15b418f837d0eb2 0x11ec0a3875108ba 0x8c412487488a37 0x14d41fa81e1011e)) (q (w 0xc1a118c11d073a 0x9261df8ab9000e 0x125a35cca7507aa 0x256c32989a30462) (w 0x19ca118c6430c8a 0x1d4c17482310a36 0xdf43a787610d72 0x15bc25684270a92))) (q (q (w 0x11743ad856d063e 0x126a0a3c1470ea2 0x137a118c5a509ea 0x1324252449b82d6) (w 0x15be12387488a37 0x1c03d8247170d 0xa642c4874a8c87 0x1916392844f0eaa)) (q (w 0x30412d8b650ec5 0x73403485b50112 0x171c34b85150396 0x19142c986c70d86) (w 0xdfc3aa86330ea2 0x1b6c22784510706 0x11bc20487250e02 0x1d643a7837d069a)))))) (q (q (q (q (q (w 0x111c3ab874d0e86 0x1d542c2875c8183 0xdfc36d464589ea 0xc6c1bc87510ce7) (w 0x1694289837d09a2 0x12b43af875d09ea 0x160c45d874a8d73 0x15fc3ae85810eaa)) (q (w 0x22ee2d281a10e4a 0x22e422e8a850ea1 0x1b0c34b86b91176 0x1d7c2d284f50b26) (w 0x16043aa810f051e 0x149235cc57f0eba 0x155429d86b913ba 0x6942a487590e9e))) (q (q (w 0x2c2a35cc56d0342 0x99c12248bb84ce 0x11cc43a86d0990b 0x321e0e881bc90eb) (w 0x32263ec84110e15 0x322e3e084110e11 0x3042646c31f09a9 0x6944994c8f84e2)) (q (w 0x10dc1ff4c91822e 0x14fc04082069927 0xc7c536453f8436 0x134264ac46f18f2) (w 0xe4a5d1c31f1746 0x11bc64bc2d505b2 0x3a264ccae9137e 0x86c12240e984e2)))) (q (q (q (w 0x327629f82469937 0x99c5468c9f8806 0x91c03e89349943 0x2ac00280e49947) (w 0x99c5468ca300ee 0x10243a984110ec6 0xc6c16f4ca38e02 0x26a421c845707fe)) (q (w 0x7540db443988de 0x10e448c8ba3025e 0x29c0528623006e 0x99c546879b193e) (w 0x228a21cc7590e9e 0x11bc27a82e106fa 0x10f4497875d07fe 0x12bc2c085850882))) (q (q (w 0x125221ec1d90ebe 0x1a44426885b125e 0x13d4452851305c2 0x6f2220c4af0eba) (w 0xdc48c875b087a 0x1fc201443d8ec6 0x10e421e80e5014a 0x9c420480e91946)) (q (w 0x3a664782a90b3a 0x100c51d80a50c45 0x4e40538ad88873 0x10e41d983b50c46) (w 0xfb4257875e8873 0x10dc0b6892f18f2 0xb8409d875b0b0a 0x1d643a7840515b2))))) (q (q (q (q (w 0xe5421c800d0ec6 0x10f61d987610752 0x31e41be84410ebd 0x1d3c2c2843708de) (w 0x4ec3ad83a90eb2 0x22cc2c94441823a 0x12bc27a8b509353 0x14c41be875f0d46)) (q (w 0x1d74497846f18f2 0x16742c2843702da 0xe543b187590e9e 0x11f25a8c2a90ec2) (w 0x2d443ad84ab0b0a 0xea421e83fd0882 0x1d8c3a7859d0766 0x111221ec2710552))) (q (q (w 0x228a19cc4570672 0x24bc25784f506fe 0x293c3ad87510ebe 0xc5c17c831b05e6) (w 0x702220c75d05c2 0xb7c22a84450076 0x1d3c2c085850882 0x1b6c3b183390eb2)) (q (w 0x115419e844496a3 0x161422082df1482 0xce45a8813b0b02 0x1b6c21c843d07fe) (w 0x10243b184110ea6 0x3a4647859d04e2 0xaa438087590e9e 0xec48c8a74887b)))) (q (q (q (w 0x1154237844506de 0xffc19c831b05be 0x10dc64a44418f36 0xea429f82450276) (w 0x1d643a784390882 0x10e63cd8a8d04ce 0x1ec220c1390155 0x14fc123824516a3)) (q (w 0x16142c0892e8a7f 0x2f542224c95892a 0x1654299844704ea 0x1d843ae892f0532) (w 0xaa42ce85810b0a 0x19c4341895b11b2 0x47409d875b192a 0x1e449a42758552))) (q (q (w 0x14fc13a824b048a 0xaa413887250872 0x12b4546854904ce 0xc6c52042758f36) (w 0x9d421e453f87fe 0x3a60748c8f0812 0x23aa13aca9d0929 0x29bc21ec1d91832)) (q (w 0x25fc15c4a9d9276 0x6946074bd583a2 0x1745ff4c9f8a4a 0x2e641984ca38b3a) (w 0x297428c84f5039a 0x13d451e43318b3a 0xcc418880670c72 0x1b0c34b84091946)))))))) (q (q (q (q (q (q (q (w 0x51a033c59d0b2a 0x69429289dd0aaa 0x23ac26082250546 0xf24033875f03b2) (w 0x10c01f80410112 0x3d40798b610862 0x1b1c35d85d10cb6 0x9c422782990b2a)) (q (w 0x1d643a7859f0b3a 0x34c3ab874d0e86 0x12b42a482a90e4a 0x91403c820680cf) (w 0x19c3cd41478496 0x1d543808409151a 0xaa464780e90db6 0xc460b181b680cf))) (q (q (w 0x10c02088df0acd 0x218407980f50172 0x188436386c10ba2 0x1d5c3a6874302da) (w 0xcc63b18413082a 0x23431f83ab0a8d 0x15fc12282270276 0xcc43b08b2b03f2)) (q (w 0x1c9420488eb0ebe 0x1c043b184110ea6 0x3ac1bb46398412 0x1d441d58323147b) (w 0x13d453f85471506 0x1d842bf875d0c7e 0x1d3c2cf859d0662 0x1d8c20887530eb2)))) (q (q (q (w 0xaa4069844f0532 0x1044fc85669733 0x3d40b680b90086 0x1744430876101e6) (w 0x253c36386c10afe 0x1d7c4998a531906 0x91409d875b1732 0x1d6431c82b50432)) (q (w 0x104c3ab874d0e86 0x102436d844f0532 0x1d8c3aa872501a6 0x323c074870100ce) (w 0x454088859d0552 0x10c4c846398412 0xcc45f680f516c2 0x1aec3af85d10cb6))) (q (q (w 0x8942ca88eb0d8e 0x1d3410486390a92 0x113c20984150eae 0x1c043b184110532) (w 0x1b6c3aa80d300ce 0x16742cf80e90e4a 0xe9c5b046398552 0x174432d82cb17da)) (q (w 0x2a0c36386bb064e 0x15fc3ae84f5132a 0x1d342cf859d0ec2 0xa6422782a90eae) (w 0x2240f382148597 0x188419886c704b6 0x34c2ce82cb02da 0x1d8c20984150822))))) (q (q (q (q (w 0x8561548299089e 0x6940dc813b1265 0x23ac151810f033a 0x18e410a875f03b2) (w 0x1b6c380875900ce 0x1d541388c8f0e4a 0x2e82033c0e90552 0x1d7c198c8f5173e)) (q (w 0x1c9436d8759042a 0x99460582b70eaa 0x1c04033826704c2 0x19e1548c8f01d2) (w 0x196c1b68ab50865 0x243a074c59f11f2 0x6f2033c27100ce 0x6040de421582ee))) (q (q (w 0x7740ed8c0a874f 0x26461c68bf88c73 0x2ad6136826b1815 0x2c525ccc57f0ec1) (w 0x15ec612857707b2 0x34c1948650962b 0x16042a38755072a 0x23c04d856e9907)) (q (w 0x124c33b865707e6 0x1d441748c83125e 0x12b42b6835906ee 0x76444f85250e4a) (w 0x26ec1c78409156a 0x10743a987010eb2 0x1d6c3ae874f08f2 0x51c141824488f3)))) (q (q (q (w 0x23946138c108adf 0x1a9429b4c278ade 0x6fa352c39d16a6 0x328e0af8c8382b6) (w 0x32965f18ba306f1 0x215a1c5c2d30715 0x3092653c2d3068a 0xab43ae4ca9899a)) (q (w 0xffc18d857a9957 0x303c0b98c22995b 0x308e15c826504c2 0x89a657c9f50e91) (w 0x165404281e10a92 0x186446c80f304f6 0x1b8a042c2990b9a 0xb2423e4cb196f2))) (q (q (w 0x2d8e1638b6288fb 0x30721fcc3f90f01 0x122c286478180fe 0x29b62448a6c8a1b) (w 0x26f2593c2c5164d 0x117c53849bd858e 0x26862d289a094e3 0x1882393c0130e4d)) (q (w 0x16944ca46218b46 0x2d4e22d8b52932b 0x283260ec0a7187d 0x117c2304a0d88ba) (w 0x174e22e85d288c3 0x32b2576c2d715d9 0x116c5534c3f883e 0x2b3622e8acc954f)))))) (q (q (q (q (q (w 0x25c25ddc0051775 0x3fc2f849718b4a 0x16e62ce85b88be3 0x31aa5c9c2c71725) (w 0x43c6184c6b9276 0x32a60878ca89863 0x27f243dc5a710f5 0x169452e49fd8b46)) (q (w 0x13fe24184fe94bb 0x12ea328c45b0ca1 0x120c58944bb8902 0x2c4e0058b6c8907) (w 0x27e2090c0fd0241 0x119435b49f98902 0xa9e1538bde8d6f 0x2b60568007015d))) (q (q (w 0x2d52057c11b0e4d 0x107c58f472788b6 0x2d562c48ba6883f 0x2e821a7c5a7069d) (w 0x86463e4b6d822e 0x26e622e89b89743 0x2c3a5d3c9811949 0x1f3c6064b0f88b6)) (q (w 0x303609c8ad897bf 0x31f6002800701c9 0x303a652c45109fd 0x11cc24a4cad844a) (w 0x32d613782b89967 0x32de010849f170d 0x12240d28c0f1521 0x62a65cc5270a4a)))) (q (q (q (w 0x16043aa4cbb833e 0x32fe13082b8997b 0x303a660cbe306e1 0x2a32661c26504c2) (w 0x315c63c4cc59376 0x139c0de49f193e2 0x9c44878525198f 0x332e169894e9993)) (q (w 0xb4c529847909a5 0x6941518219129e 0x111c35e447984e2 0xc842b58c790d5a) (w 0x99c269876305aa 0x167423c82b9049e 0x12b43ac80670b3e 0xaa4392829909e6))) (q (q (w 0x243c0df813b025e 0x188a23ccc8f04e2 0x4e423c8011002a 0x323c1548cc9037e) (w 0x9c448785250a4e 0x6fc0978c0e88f3 0x33360c581bc8d7b 0x6fa667c2e9092d)) (q (w 0x13bc0de4cd1823a 0xae410c824699a7 0x24ca66accc3181e 0x45c0cf897f15aa) (w 0x6fc09d8937037a 0x9941308a9099af 0x81c003814299b3 0x337610c856f19b7))))) (q (q (q (q (w 0x337e244848b0a45 0x323c670ccd71985 0xaa4138890f0eb2 0x6744628b6c99c7) (w 0x4bc49948c5834a 0x33963ac81bf0276 0x339e13881bf121d 0x3324665cccb09a5)) (q (w 0x4bc672813b0a4e 0x243c15c88c519ce 0x338c1548c8f04e2 0xd74663894e9993) (w 0xae44628ce51992 0x243c1548c8f19c6 0x2a7461348c584e2 0x15e426684c1044a))) (q (q (w 0x9c4487846d0af6 0x323c46282670572 0x2bf435c82a2953b 0x99c236857b0af2) (w 0x99c15c8479153a 0x323c1548271118a 0x1ae609d8c6a88f3 0x4a462cca71211)) (q (w 0x25fc6564a9d926e 0x243c0df86b9126e 0x2f2c56a847904e2 0x32b62b18c8f04ce) (w 0x2412664c6b90495 0x13b423e49058b3e 0x129456184d499c7 0x12bc4a683f289ab)))) (q (q (q (w 0x25362cf859d05d2 0x302a436c59d10d9 0x91c15c821911aa 0x1140d34ce5825e) (w 0x9841598c0b02ea 0x21b44da8abe808b 0x13cc672824f008a 0x1d64097811d00ce)) (q (w 0x1d6c6568763095e 0x11e43af81bf0276 0x1160088c8f0552 0x81c1d989e70ea9) (w 0x91c15c828f0432 0x2364430856b049e 0x11428986930d2a 0x19c138859d1756))) (q (q (w 0x32b43b184af0272 0x19cc0df813b0eb6 0x323c39284790ebe 0x11600682a90ea2) (w 0x34c07483290eb9 0xecc1d587551422 0x5b43b049e78552 0x151c1fc89e6957f)) (q (w 0x11c42a48abf0b02 0x216c430849510ca 0x47403386910d2a 0x1d6c6568763095e) (w 0x11e43af86730276 0x323c12082a90e4a 0xf4c54549e7837e 0x1d72545c2d505b2))))))) (q (q (q (q (q (q (w 0x279c28984f5074e 0x12bc2ce800d008a 0x4ec3ad8cad0ec6 0x1d7c3398c8f037e) (w 0x116154875108f2 0x10cc5b0844b0649 0x1aac17282ed0cb6 0x93c069856b10da)) (q (w 0x2041da82470eaa 0x1ac0528bab072a 0x167c2ce80450c46 0x1d0c09c811d00ce) (w 0x32b43b184af0eae 0x323c0df813b0eb6 0x1d4439284790ebe 0xb42d840458552))) (q (q (w 0x96c324810d06da 0x73433b80910132 0x248c482886d0396 0x1143a982e9124a) (w 0x1d4433987010db6 0x474033859f0b3a 0x12bc3ab87430e9a 0x4ec3ad8cad0ec6)) (q (w 0x11e43af8c8f037e 0x32f43b040458552 0x219407b816d089e 0x2cc2e886ab17d6) (w 0x19e442d80910132 0x1d340338923120a 0x97425787570e86 0x2ce154876304b6)))) (q (q (q (w 0x144c28a8381175d 0x1aac43285510906 0xc96257859d0d22 0xc9c196839716c1) (w 0x1d543ae844f1506 0x120c3b08c950afe 0x1d342cf859d02da 0x1d8c25787570e86)) (q (w 0x32942ca43978552 0x219435688d90b26 0xc9432d885b072e 0xa3c05982ef05ce) (w 0x93c12e825b0572 0x1d3408e80670b3a 0x11e43af87570e86 0x4ec3ad8cad0ec6))) (q (q (w 0x1b6c3808c8f037e 0x1d52059c2a90e4a 0x16e43ae844f12ea 0xb841cb82991842) (w 0x196c43682e705de 0x16742b586ab10b6 0xaa43b184af00ce 0xb9c0e6802485cf)) (q (w 0x1c94059856b0d66 0x19c2ce87010db6 0x32b43b184af023a 0x323c0df813b0eb6) (w 0x11415484790ebe 0x165c1c189e8804b 0x1d5427a844f0596 0x2afc2bf85810eba))))) (q (q (q (q (w 0x12bc2ce816d0aa2 0x1c9436d8701004a 0x4ec3ad82b9051e 0x1d7c6568763191e) (w 0x93c15481bf08f2 0x164c2278644804b 0x219435688d90b2a 0x11603382a90b3a)) (q (w 0x112059c44f1329 0xae4392828f004a 0x1d6c6568763049e 0x11e43af81bf0276) (w 0x1d52012c2a9191e 0x15fc2c0875d0166 0x1c9414c8045157e 0x942b586ad11b2))) (q (q (w 0x1d7c3b1875b095e 0xaa42ce81bf0276 0x32b423c8c8f00ce 0x15da012c271121e) (w 0x9c448740458982 0xb2e1ce86508167 0xcf419d8bb50c45 0x229c43242e786ee)) (q (w 0x16743b1816d095e 0x940e180670552 0xe5e52d8514864b 0x13d40e1859d0182) (w 0xaa401285850eba 0x91400e85988183 0x1e6c10d8423048e 0x33121d3c2610aee)))) (q (q (q (w 0x30416682d30a92 0xc941d384ad09a2 0xdf42888c8f091e 0x7540e88c0b0eb2) (w 0x1d7427a85810ec2 0x1b6c1bf87510b0a 0x30615480b3004a 0x92c184801f1751)) (q (w 0x27ec56184ab123a 0x11f4060875b0276 0xdf428885850b02 0x74460582610eb2) (w 0xdfc3a88c8f03aa 0xaa405980250db6 0x7dc18080aa8183 0x98409d82450496))) (q (q (w 0xc060ea81d11816 0x242418c8c5708dd 0x2cc180860b06f2 0xc261548c8f004a) (w 0x1d74497827717b5 0xcfc17083230596 0x188c1bc83770ec2 0x179c08e813903f2)) (q (w 0x1d6c184824b048e 0xf7c06087550602 0x9843ac837d00ce 0x323c0ea81d11816) (w 0x9436d837f0ea2 0x267a060c2a90166 0x4e43118377066e 0x9843ac824b0bce)))))) (q (q (q (q (q (w 0xb2e0ea81d11816 0x11bc1ed824117d1 0xfec31f82df0382 0xec1fe82f305fa) (w 0xb9c008833f066e 0x182c311837906ee 0x3043a982cb014a 0x1d6436d837f0ea2)) (q (w 0x323c154827106fa 0x2492060c0b3004a 0x13443cd803b171e 0xbcc17e83fb0c46) (w 0x323c154859d014a 0x75406085110386 0xb2e17080b3004a 0x242421d831908dd))) (q (q (w 0x323c15483010612 0xb2c059860b004a 0xb2e305837906ee 0xb9e2bb821b048d) (w 0x47410d8c6b1249 0x70c2ce824b048e 0x9845db80c10a22 0x940ea81d11816)) (q (w 0xc0664780b30552 0xb2e165837905c2 0xc061f9808f0601 0x12b425785770ec5) (w 0xc962c287548613 0x11f219bc2990c41 0x7dc31183a793a6 0x2454122801f03f2)))) (q (q (q (w 0x98409d84a5176e 0x2cc0ea81d11816 0x112e64782a9004a 0xe642c28a350ea9) (w 0x167427a84ff0eba 0x8243a1874d0b3e 0x2cc0ea81d11816 0xa6453482a9004a)) (q (w 0x1d8420e87530e4a 0x1d8c2a485570f36 0x12bc25984b10612 0x3040e1844b0eb6) (w 0x7540e88c0b04c2 0xaa464780250166 0x7e41224309895a 0x98424b811d157e))) (q (q (w 0x2cc0ea81d11816 0x112e64782a9004a 0xca434082770865 0x1d543ae8483072a) (w 0x11c42c0857f0a8e 0x474380849516ba 0x1d342cf81f9048a 0x302c13086db0e86)) (q (w 0x152432d8c8f03a2 0x2cc0ea844b05ca 0x1a54430876310ca 0x1464348885b00ce) (w 0x167406080250386 0xaa416587510612 0x19c3b18865157e 0xc2428c869510c2))))) (w 0xaa4012859d0386 0x2e58182 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(18,11811676219),(30,995408230074368139),(34,1121530463808970936),(51,5973205051),(66,69289822828910869462288996357571321882),(86,14362787991),(87,1026919683100868776),(89,11677458491),(96,62127843303483),(116,8377170021388231641408110347149338),(117,1026937277300465858),(130,873790146729820294),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,14905419600110310195234),(141,107214464712872),(144,2089335797133173826439968242941962),(148,13651113095330943262802),(150,10847144907794660253702),(152,96768768680071),(160,819750800968704134),(161,1035923583082487942),(162,1035927981128999046),(163,8929061902373466046630),(166,7302553858654636807934968194465862),(170,125908511481958),(172,12416573609),(179,2170465435547780508135207559380998),(182,136347294523422),(184,10994520702001000833034),(194,837765199746654346),(195,1053944579064430763),(196,1053937981860438154),(197,1053944578930204810),(203,4237642502641024136902981601790237691821367330),(213,8620303888645783627377463232553007),(247,11289668611578937106450),(248,11289920813158069854226),(249,11289920815357093109778),(257,837771247731761298),(258,1089971177462849682),(259,1089973376486105234),(266,129204428857517),(277,918844286824349742),(278,930969599633468175430514532391),(279,21270000976831531061399413917523427383),(280,4169446102999400841278),(292,4908912642396202648349303235002568),(311,136351858475181),(313,316946806159533126414877982790),(314,1715928639545819174),(329,1414162722278776874),(338,1022436975872401546),(339,1072111691360620170398830813226),(344,567652471836961079992657672206893076668498),(357,936862529530355771),(370,9150521871411750363195),(371,9187523484988258820246),(376,12027664488512367419398),(384,846785142493988471763244671035),(386,963883583378350214),(387,1035941177416278150),(388,62129453916219),(392,96768768655403),(402,15771320350),(405,26296350451642499535708185),(407,12175256455500821782538),(408,74962293173671869002670253),(411,14020070494802264154141),(412,986403780873633931),(416,1053962173398221003),(417,1053955576194228362),(418,1053962173263995018),(421,1630361895557636173),(423,14020070494803673833564),(425,128452353245149422426865676),(433,4722762847470307696671),(442,114363101438023),(453,132506856317129),(459,38689906381259372707414064),(463,132505111232617),(466,916177787583101432530488442964),(467,1089995916138823819),(471,133604085973038),(476,1089990970954121427),(477,981902380739747986),(478,1089988771796639890),(479,1089990970819895442),(480,1089990970954113170),(486,95663820357678),(497,134706416558269),(499,36574249222369283047620663),(502,35063091988392191936053318),(508,119861331779735),(517,122408203798455938494070850),(519,4949472500775224442290482588057747),(527,9187568539678377894089),(540,5050862274336400129035089678123038),(542,8892357565410195136680),(544,7896030718497972740242),(560,1558295504352436253),(570,194620672491619),(571,194621209362531),(573,16242229475),(574,16242262243),(589,13355929156955920621615),(605,299615645683329272013247643682),(606,13282196222757367775272),(607,13282196226605859799080),(609,1085496168560591049),(616,1080992019110232232),(617,1117020816129196200),(618,9150666051479267508390),(620,103370795438876117806235670),(639,279807395206457740615961870370),(640,13429734148749316948012),(644,131957302051020),(645,131957302050988),(646,130307833176236),(647,131957301846188),(653,1121523315976249510),(660,1085497268139327673),(671,70428415467721786926940354),(686,136355885498580),(687,134706416484532),(688,136355885252788),(695,8929075413172348158118),(702,1121523865061097589),(716,8486466158589753491590),(720,237503102304318),(724,14351864145614343323654),(725,1035945575932575878),(726,14499438098204019736582),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,1630414672786972770),(733,255045269358192319330250965014),(734,3514655),(735,3547451),(736,3121521),(738,3514649),(739,3547417),(742,3416349),(743,3514653),(744,3547421),(745,12765628834200219279389),(748,9187573042176412975271),(749,38689094607401245508583449),(750,14499591230488700059682),(751,14647165183078376472610),(752,14794739135668052885538),(753,124523639335178673135697940),(754,247614002861602096447494873094),(757,2028384577127457100133599765872650),(758,14647165200672710262850),(760,163425616307353245215308726278),(761,3350827),(762,13613976375965979590694),(764,235225534455054903770786086934),(765,3547439),(767,282280554095039643588122443794),(770,3285357),(771,14942313105852063088706),(772,3023159),(773,114363102060679),(774,16107184152),(776,86744670587742212663328790),(777,3547447),(779,3383611),(780,3416379),(784,1711434386572542012),(785,80273610948638),(786,1035908187906162790),(787,8929034874177625145458),(788,2028448957264014187361744988487686),(789,1080944184179867760),(790,80273610948636),(791,1116972981198831736),(792,1053922586415644778),(793,15052993570294320398402),(796,132503232192542),(799,15705358563),(800,1121528813870399686),(801,70428415445186744212054163),(803,38689795673765634493628464),(804,3514703),(805,3187027),(807,3383639),(809,3449175),(811,3514711),(813,3383643),(814,2842911),(817,3514715),(819,136355079839911),(820,136355885326525),(823,3023207),(825,62127843434526),(826,94904919870141509616984090),(832,2292179712603247737977171568050193),(833,3416427),(835,3481963),(838,1288077325875011610),(839,11585037195888474431514),(843,3481969),(844,3394610777814538117142),(846,299616552599009877521898815513),(847,1666398390298755122),(848,3449203),(850,284755831186615783449415794710),(852,118761216123083),(855,12802616914434971205688),(856,15975159621249294188566),(859,2596373760651725951946609912168479),(860,75264635363083714307678375),(862,8412539555311223431340),(863,4746653365566915466453483746058440),(868,121509995208909),(869,3383667),(870,228707009282110),(871,230906032537662),(872,233105055793214),(873,101167352037427),(874,36574249204354884806565913),(879,120410483581133),(884,2842959),(898,80273610948632),(915,12618090910408166268998),(919,614091105900292577526392905928),(930,614091105900292577526392914120),(946,8006855317920656318642),(947,783706608773414958),(949,819735405792378934),(951,837749804301860922),(952,63145348290971401981518527232611934237),(954,927821796849270862),(956,963869287847886934),(957,981864992377716826),(959,11584965139944509423645),(960,133055739748507),(962,16308879423),(963,837771247530205330),(965,114363102503051),(966,12617973809),(967,15772008511),(973,136904768684215),(1011,5571493222693795520538),(1013,13825851422),(1062,1094495120471548102),(1063,196819561537603),(1064,196819561537571),(1065,1026940026280878283),(1066,111228813266389900884541488),(1067,13893189833),(1068,126450682683423),(1069,3383655),(1070,3088671),(1071,9187505488733436240066),(1072,3449209),(1073,3088753),(1074,13872496542763753201752),(1075,227057741840446),(1076,38386042693122816755359914631568482326),(1077,38690090862203211029659704),(1079,36574286196931022469922886),(1080,2028448957264014187371642338213922),(1081,3481959),(1082,316947410622438425180156444710),(1083,15435874351),(1084,38690090808160015501213752),(1085,36574286196931022201487422),(1086,74962256293719262832951494),(1087,118211393175687),(1088,8412692695292820635842),(1089,113813212455110),(1090,129205167063215),(1091,38689795660254835611516976),(1092,3547423),(1093,91277699689437103546294314),(1094,235304079048766),(1095,38689094494807957900247062),(1096,13208918209852317950050),(1097,120410416398475),(1098,8043712770668483002454),(1099,119858445148206),(1100,936862535705477259),(1101,136355885252793),(1102,1711434386102509621),(1103,132506722082992),(1104,13577348635934796931113),(1105,316946806196426614562297086022),(1106,36574175489444981240283174),(1108,36574175489444981777039408),(1109,132502896615594),(1110,132506990739663),(1111,1044962122311065775),(1112,963850593868234838),(1113,3121523),(1114,9187523509179930837204),(1115,3449143),(1116,14631485535),(1117,1121499123834814637),(1118,2580767),(1119,3121499),(1120,8412710713539755106498),(1121,1040449725382910154),(1122,579425459663930110100766802054),(1123,1085494516071653546),(1124,14362984543),(1125,10588710352276196474902),(1126,232759326963731768409197854742),(1127,134706416525492),(1128,2596448045819238029366477877346326),(1129,10588710352276196573206),(1130,96768768712843),(1131,1040432131183337622),(1132,3416445),(1133,986407080079573139),(1134,14315123807345938333762),(1135,164715443065075300034506988143020549177378),(1136,118211594076231),(1137,12214329391),(1138,12215238719),(1139,1058448728581857446),(1140,14430003350),(1141,132503769120943),(1142,153522700935644899692954042390),(1143,9187568547375093317812),(1144,18136064257745605194104854),(1145,113643749955257345633607705),(1146,127005875372207),(1147,132506654793903),(1148,3383631),(1149,3416411),(1150,127008023118031),(1151,118211460325577),(1152,136351321169966),(1153,102810176348190),(1154,257522661258232982507863982102),(1155,117659421892654),(1156,1035945575462789254),(1157,15369683039),(1158,102266258841646),(1159,12483674175),(1160,12349472829),(1161,113261375381550),(1162,1044962120432017583),(1163,14362894431),(1164,127005875364010),(1165,8929260079443331440723),(1166,15503745190),(1167,1085481321395232934),(1168,136354072559711),(1169,13208413754460270542886),(1171,136353267253343),(1172,136353804124255),(1173,13245338767805148430384),(1174,1053905541636317214),(1175,1089999759597133854),(1176,102816149790859),(1177,74962293209726508034556072),(1178,134702658117778),(1179,12282355881),(1180,126456320278555),(1181,16711983288),(1182,132505715417264),(1183,3383659),(1184,36574249303445074409619530),(1185,1085489020191482032),(1186,13392912720395093475376),(1187,118211460325511),(1188,3121515),(1189,3039601),(1190,2454451367623817491130021256298518),(1191,130307833036972),(1192,1697927436048367676),(1193,38690090862210908685041720),(1194,102816149790893),(1195,190773858123838),(1196,2028404384168011861222355525255174),(1197,3416435),(1198,316949224343263289145656016946),(1199,1053944579131490442),(1200,837770697841705132),(1201,8892168414225845551273),(1202,132503634903209),(1203,9150422825756194070571),(1204,8892357580805304344770),(1205,94904920018759747295854618),(1206,11326598117525976858630),(1207,13208332681418425950255),(1208,34156102421708652494954522),(1209,129206509420683),(1210,129207314800838),(1211,113643491664804369251631160),(1212,13651108582383788974135),(1213,97318524026910),(1214,267427390867306544109615136794),(1215,12685009069),(1216,11745444009),(1217,13355929156954310008879),(1218,267427389981714209783853473818),(1219,132506722107577),(1220,1103514963975757970),(1221,103366375375017),(1222,132505044328583),(1223,38689094494810157191938090),(1224,16174948399),(1225,132505916866767),(1226,1711429987989159996),(1227,101167351906355),(1228,69823878752919930499858626),(1229,8412683686994054316182),(1230,118211393167510),(1231,8412683685344585539734),(1232,1657386792460615728),(1233,3449191),(1234,127008023109834),(1235,1026942225773822146),(1236,1670905838284144700),(1237,8412710712439907877058),(1238,1085485721589465289),(1239,96768768565387),(1240,118761685573767),(1241,74962293209726508034818248),(1242,1026940026482163906),(1243,968391031765778567),(1244,38689574245281106435366974),(1245,1121521666105114818),(1246,1026942225236975816),(1247,9187568547375831777492),(1248,113643749955257344492765209),(1249,66801232180508277658476742),(1250,66801232180508277658476745),(1251,564567459146313913631591989442),(1252,986402681496641734),(1253,114363102093451),(1254,257522660594037598166517596182),(1255,75264635363109006095352008),(1256,279805884750263087619675389990),(1258,1914089222441615402),(1259,15975159623998677270554),(1260,132505044336838),(1261,113261374980127),(1262,1085492868750647490),(1263,1121529363693240532),(1264,267427390867306543559053910042),(1265,981902372282785819),(1266,1121529914053157077),(1269,977398780709625990),(1270,113812742299787),(1271,1094495120471548054),(1272,40047760303843396544525760412719300802),(1273,100059182391327),(1274,100067235512351),(1275,10551929457416385806361),(1276,2454431560583041301546289728946210),(1278,4464630031477811691576),(1279,38689094629935189986885658),(1280,10551947485560401289245),(1281,136903627784342),(1282,1630365194696540234),(1283,1121528813870252208),(1284,1288079525166702614),(1285,104575551798932479471247389),(1286,104576031414278396255133725),(1287,8892384613399460028624),(1288,129206845071506),(1289,10551960980964509982742),(1290,1040449725517127830),(1291,13960339531),(1292,12617908281),(1293,4722789855321559089174),(1294,1085494518957400233),(1295,1666466567536140370),(1296,38689094625415645897154582),(1297,209465555796030),(1298,4722888959806357078078),(1299,14765719633),(1300,16174932170),(1301,9187577559523492823249),(1302,68916926133791926685073602),(1303,38689094494810157191938074),(1304,38689094494809606832078874),(1305,2596448045819939095722619451408464),(1307,16174932166),(1308,13577744960948678787176),(1309,118761685926023),(1310,1026937277166207170),(1311,12323321309246243070026),(1312,69521204589670402503540930),(1313,118211594469465),(1314,75264635363109006095343816),(1315,136903963369680),(1316,569518614729860658275137683650),(1317,8486331036855090659496),(1318,1094473127419174958),(1319,1085496168627699916),(1320,136904768684201),(1321,15906570445),(1322,13208413754460270772294),(1323,950360688727310483),(1324,1044962122311065769),(1325,1661898639029403740),(1326,4280153591239116816464),(1327,70126220951341723301773506),(1328,1040455772629418119),(1329,13577853047339735679056),(1330,1121530463808970968),(1331,129206576603275),(1333,129206576603341),(1334,1080992019110232231),(1335,616567288431679170616388649127),(1336,12765561280205473407007),(1337,571993284332598846165803950126),(1338,75264118741673954950840514),(1339,13825851438),(1340,9187568547374757773492),(1341,127247117292271189629788182),(1342,8966158070098450620623),(1343,279806791038781414021211324442),(1344,102816014876718),(1345,38689611147776452572176413),(1346,1040450275608510671),(1347,1121528814205984976),(1348,1612380482799722594),(1349,1080982672120635598),(1350,136905573990583),(1351,11811659833),(1352,810743601982406702),(1353,828762948696940713),(1354,9187573055923462799573),(1355,511836192119654995928174046706467483344918),(1356,1040449725516931207),(1357,86441553801714655652192281),(1358,8412539555311156297875),(1359,75264524655623515829674192),(1360,38689906381259372707315772),(1361,14056842373115293614106),(1362,284753715345052500817548099606),(1363,299616249518986732073845473305),(1364,129204293976110),(1365,118761684885527),(1366,8539511002563154806072669454614550),(1367,316941063023831018599813980185),(1368,127008760471591),(1369,14020102020550821240924),(1370,136901614207006),(1371,856719797112265680849350508615),(1372,8929206035155875692742),(1373,16617053857906804222989030829341294621),(1374,1067481768373346442),(1375,136355683147806),(1376,12618253041644019048530),(1378,1040450275608019079),(1379,1089975025887764626),(1380,828762947153215635),(1381,5030634339535196795101158823264459),(1382,316947410474810426097557692478),(1383,102816015007790),(1384,8929264583050610270409),(1385,1094477526137757862),(1386,136901815623856),(1387,8560329705972183711912),(1388,8929061901822569136274),(1389,1040456872678252694),(1390,136905574121529),(1391,75264524651118265860980930),(1392,9187505488733838868674),(1393,1121523315976560841),(1394,1040450275608289415),(1395,70126220951343373106135234),(1396,9187568547375831818456),(1397,75264561580636860640370904),(1398,1121529364297220297),(1399,75264524660127665212825794),(1400,9187568538578664751284),(1401,70428452356703584194584726),(1402,9187568545176003158217),(1403,38689906390261073732845630),(1404,968376736504135827),(1405,1612416766616059942),(1406,1121529912375042229),(1407,134706416484541),(1408,5719067175283471933462),(1409,117109666349102),(1410,136903627743435),(1411,616567288431679170618536394952),(1412,86441664369585258934517785),(1413,102816686669997),(1414,73450729886136926427529384),(1415,1022601344229814078840305811543),(1416,68916594074383651178037387),(1417,1026938926433222791),(1418,5050916750045616617199726799225004),(1419,1044962122311327951),(1420,1121515068766748853),(1421,13893156939),(1422,9187564044322335940742),(1423,8929206035155875651785),(1424,118210788769875),(1425,13208413748962376736809),(1426,911199133549168778855748345964),(1427,1026942225639629000),(1428,1049453076279804105),(1429,1094493471136735379),(1430,1085496168627699915),(1431,130306088231117),(1432,1058460275534569670),(1433,73753441132041179422449815),(1434,616566985978854322080776290498),(1435,616567893005251421379734683830),(1436,1085495067505270953),(1437,1121528813870399654),(1438,14757656497436332810258),(1439,120410684907718),(1440,1085496167017054313),(1441,13208332681419164295238),(1442,1040455772629557383),(1443,1089990971155439762),(1444,1058472920455176331),(1445,1040450275608486035),(1446,1040449725315375251),(1447,74962256293719262833090758),(1448,7896156823686122627223),(1449,12618090910408166268950),(1450,968382784086392978),(1451,68916852369337478341583042),(1452,8966090515553747280019),(1453,102816015073326),(1455,68916852369337478610018498),(1456,104575551798932480008347677),(1457,116009685147786),(1458,75264044972715907047088322),(1459,14020102016151365050397),(1460,11812593707),(1461,94907170881826359653916698),(1462,9150670557827942441133),(1463,927841582420713503),(1464,123615100291544634567647238),(1465,100060860170271),(1466,819754099772031039),(1467,1666398390298886226),(1468,927841582420582417),(1469,981904030141407378),(1470,1035927981598785670),(1471,16174669990),(1472,1044962122311000233),(1473,1085496716772638891),(1474,8634058125027915120778),(1475,1049465169229701254),(1476,1040428282691272873),(1477,851283146125410358),(1478,11585037213481465929757),(1479,11745443879),(1480,13688060625574446301264),(1481,1026940026482221263),(1482,1085481323207401670),(1483,1103514961828012178),(1484,15771516958),(1485,13577871061738244931632),(1486,7969961822627082592394),(1487,130303940485293),(1488,1085470326681657407),(1489,8597218681173656813736),(1490,16174669994),(1491,70428415458710187276583046),(1492,873796744135131270),(1493,8486470663288824971398),(1494,69521315270132641979064454),(1496,9187564044322872811654),(1497,579422437386256546727319519370),(1498,8633913996643820191879),(1499,1040432681274695830),(1500,873794544776331398),(1501,7933036814229268979851),(1502,8523413684433464967302),(1503,614091105752709606742278381768),(1504,1040455773166624934),(1505,69823804979453883109982342),(1506,599232499111764944048062873734),(1507,837731656990597167),(1508,41377130306210330752672156457958498503),(1509,15369437304),(1510,1878064824006098994),(1511,15975159617400802197542),(1512,93695994050526330485137446),(1513,132503702012077),(1514,12349464749),(1515,1044962121573064870),(1516,128107534688406),(1518,136905573990589),(1519,837768498281513018),(1520,1053963823470960778),(1521,1049465171377447046),(1522,14020102020550821240892),(1523,1035947225669755014),(1525,16616688715103144019930474951534026758),(1526,85837127803408787347546131),(1527,13651113095330943262770),(1528,16107044943),(1529,102259883458577),(1530,12482895930),(1531,647215),(1532,1687599),(1533,113261375111214),(1534,136903761969247),(1535,111225898279992691517685777),(1536,113262180548635),(1537,131953878499355),(1538,13825851454),(1539,1026919682966675591),(1540,68915929865480813361356946),(1541,98967590600734),(1542,73146875099735434166681735),(1543,8412526042313250930856),(1544,12483739711),(1545,56826413423925238221193362),(1546,8412557569709732913320),(1547,842269899086995486),(1548,8412566576908987654312),(1549,1089992620489990290),(1550,968374537145409671),(1551,100617059385479),(1552,299616552525276953219219030072),(1553,68915708536079325194477722),(1554,1085496168627437740),(1555,73146985784706226575425599),(1556,316949224306275218258162835485),(1557,69823804974949734867583110),(1558,316947713149000699972029997085),(1559,65894427117316265315844242),(1560,9150670557278186635437),(1561,316945295002213565533790887965),(1562,14497218653),(1563,9150634525731381903510),(1564,8892375604000108069040),(1565,282281160255261575416230772770),(1566,100949253964441708053258310),(1567,1121514518809747640),(1568,1121521663957368967),(1569,68916704768357243050016915),(1570,1089999760805240938),(1571,133049028091920),(1572,5301985304),(1573,842268799374024842),(1574,56826413423925238221193367),(1575,8486321992267675230262),(1576,127005338452103),(1577,56523997474556495677931574),(1578,819735405792378943),(1579,14832845001),(1580,131953610063935),(1581,842273192117977117),(1582,13577645873508324343838),(1583,128650444644382),(1584,972895731106365586),(1585,127005405601927),(1586,1044962120163614886),(1587,96768768532615),(1588,1062978720112394410),(1589,9187577558973266985127),(1590,6789226075725338370219),(1591,111225898316026438285582384),(1592,945869184734249055),(1593,1085496168560754889),(1594,8412670175645147922626),(1595,1121528814205984944),(1596,8892357585203820658882),(1597,136905574121641),(1598,12483518599),(1599,981843547941068830),(1600,104576031423286146071388186),(1601,128104917229737),(1602,136901480038566),(1603,11745468586),(1604,1116994968142667834),(1605,1116992769119412278),(1606,1117024664621293736),(1607,12214329403),(1608,74962293182682366792278184),(1609,995415928669397190),(1611,131955691233486),(1612,75264561576133810768773326),(1613,1103483076057931942),(1614,9039854957905986379926),(1615,596756015381968140324941717672),(1616,9187451444436852465814),(1617,15637799081),(1619,1053962173465305226),(1620,1121528814071316649),(1621,128649974505527),(1623,12215238710),(1624,113261911916575),(1625,13208386729564038815782),(1626,1116996073896149165),(1627,128106460790951),(1628,72845455328595368381579310),(1629,1067481767030907018),(1631,103366375415984),(1632,70428415458710739180142726),(1633,8412548564159745613996),(1634,9187577552374452469943),(1635,130307899916463),(1636,75264635363083714307678358),(1637,74962145626768368505028776),(1638,8633913992795529773194),(1639,13208337187767973437478),(1640,11812593703),(1641,129206240805039),(1642,68915524019094593882882198),(1643,1085468127322824877),(1644,833266548055834670),(1645,599232499111751435999570624679),(1646,4908912633630383511871285630451880),(1647,16175112368),(1648,8892357565960152285359),(1649,16242204843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577395,get4 s2577395 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577395 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6c55c87810871 0x2bf4268855b187e 0x291c20e879b151a 0xba4180443984c2) (w 0x123c17284390ea6 0x323c03382710b3e 0x7540e88c0b0a22 0xaa416587510166)) (q (w 0xc2428c86910c9e 0x167406080250386 0xb962c2895e8597 0x2ac5a980050eaa) (w 0x23c546841d0ea6 0x1d8c0b685648603 0x86c0fb87610602 0x4ec5db824503f2))) (q (q (w 0x193c43082cb0eb6 0xc2428c86910d2a 0x70c03382710b3a 0x74460582610182) (w 0xaa401280b303aa 0xe9c5d442cb991e 0x2454122801f03f2 0x4ec48e8bb709aa)) (q (w 0xaa40e88c0b04c2 0xb2c2888c8d191e 0xc0601280b303aa 0xca4340827701d1) (w 0x2ac1d580eb0ea2 0x3040e183f900f6 0x4e416586db0eb2 0x302c13081f9048a)))) (q (q (q (w 0x323c01281d503a2 0xaa43aa82c70166 0x15fc3ae84f5048e 0x125423885470b02) (w 0x1d840fc8245023a 0x21842b2854902da 0x1464348869510b6 0x1674180875b095e)) (q (w 0x98406081c300ce 0x2cc0ea81d11816 0xaa43b18c8f004a 0x2e8c236879a80cf) (w 0xb2c122813b036a 0x744605826100ce 0xaa401280b303aa 0x11b454640c1991e))) (q (q (w 0x302c03380c10436 0x9405981d503a2 0x19e1658c8f0552 0x30641e84af1095) (w 0x301c00780131771 0x3a60e881d50236 0x301c00780130c49 0x18ba13bc1d503a2)) (q (w 0x20dc004800f0026 0x74413082670597 0x30ac255430182ba 0xe9e34b8b9a8613) (w 0x206221cc57f0c7d 0x15642a3444b8a96 0x120e2a4854688f3 0x94059806712f5))))) (q (q (q (q (w 0x337c67040258552 0xa04121406783b2 0xa7c607812f0372 0x337c03388eb1616) (w 0x2ce012874b03b2 0x56c61281d91109 0xa7c607824396fe 0x76466f88eb1616)) (q (w 0x6e2154c0250e96 0x16e60b9826f1762 0x22aa2f3c9551569 0xca451f464582e6) (w 0xe342368751080a 0x1644279852506fa 0x1aac35688f911b2 0x1b5422785670ea6))) (q (q (w 0x16243b0875502da 0x1d2c2cf859d0b06 0x30942568763004a 0x1d74380824f0e92) (w 0x305c55a8725110a 0x764012874b0166 0x2adc1b640b38552 0xe3423687510652)) (q (w 0x1644279852506fa 0x1ab447c865b11b2 0x5b422785670d56 0x160c2c487610eaa) (w 0x943a5859f0b3a 0x2ad461284ad0ec6 0x1d7405980ad049e 0x19c39281d9110a)))) (q (q (q (w 0x1d2c32280250e96 0x90c6054067804a 0x23ac0ec8b0b053e 0x19e012874b00ce) (w 0x308c150829f1539 0x6fa059c1d919be 0xa3c4754243847e 0x13941ac894e8553)) (q (w 0x69417487c713b2 0x1f445f188eb120a 0x2dfc08e813b047e 0x23c2938525095a) (w 0x943e481d918ce 0x2f7c11288ea8ca3 0xf7466b89371986 0x94235846d13ba))) (q (q (w 0x32e233bc1d919be 0x32244758579044a 0x1944097823f0812 0x2cc3e4867716fe) (w 0x7640d48025014a 0x1cc03d8077002a 0x23ac6518b8a80e7 0x316c2a589528167)) (q (w 0x2dd43df826b0f82 0x93c0b085b90b06 0x149425684f30166 0xab40ec859d0a4e) (w 0x2de22dccc1100ce 0xab437185b9071a 0x1cc0ec8c6700ce 0x1cc03382ad0e56)))))) (q (q (q (q (q (w 0x90e0ec824280e7 0x16522dcc1d919ad 0x152c2278461117e 0xeac1d487d70f96) (w 0x33141ff87d9072a 0xe3423689dd060e 0x942ce8391071e 0x253c50883fe8ca3)) (q (w 0x134c16982d5127a 0x107454646778cce 0x194429385250cee 0x441478cdf0156) (w 0x2f7c39682250276 0x319c3b781bf025e 0x90c47585b903b2 0x1946012806700e6))) (q (q (w 0x16e4328829f0d79 0x76466f824311d6 0x90c6298c108487 0xab40ec8c6700e6) (w 0x764098407380ce 0x337c66589328263 0x5fc0ec8c2503b2 0x31045bf813d037a)) (q (w 0x23ac0ec8cdf0c8a 0xab460881311716 0x199c1bc413180ce 0xe3429381bf0487) (w 0x76466f801304d6 0x5cc098817d18aa 0xab46088b8b11d6 0x58405945b980ce)))) (q (q (q (w 0x7642dc838d0a4e 0x16e66088067055a 0x1ecc2a586af0ba5 0x1efc156859d0b12) (w 0x4c13585830f82 0x12b4156824f02c2 0x30440ec8cdf0166 0x1cac3d7813118aa)) (q (w 0x7646128067055a 0x30440be81730f76 0x19e03382ad0b72 0x6f2059c15b1849) (w 0x304444281d900ce 0xa7c607406783b2 0x337c66a41318542 0x19c097807303b2))) (q (q (w 0x19e03381d919ae 0x6fa039c43b1325 0x22ea033c1d900ce 0xf6457f45b983b6) (w 0x133456a879b0aee 0x7fc057865183ba 0x16e4133893b1742 0x19de033890f11ca)) (q (w 0x15dc1ec85830abd 0x2b5414f82670f36 0x18e41578a908d5f 0x1abc0ee85b90f03) (w 0x91c122801d163a 0x243c47282670cee 0x312c146486d80ce 0x229e0068077110b))))) (q (q (q (q (w 0x128c45fc58708f9 0x155c45380ab07f6 0x7740a1886d053e 0x2c743cd85770d5e) (w 0x19dc1238245003a 0x239448782670b72 0xabc311467780ce 0x1fac15789da8d5f)) (q (w 0x229c055803b134a 0x740a1890f022a 0x4444728245048e 0x2342ae822690db) (w 0x26943f582af1606 0x1674436828d0072 0x229c05581110286 0x91400e890f022a))) (q (q (w 0x1d9a046c8e5048e 0x160c04642278d5e 0x91400e82270cee 0x23941308247114e) (w 0x243c08a8ba1053e 0x2fe453b408d80ce 0x15760ee898a844f 0x19c0ed81dd0f01)) (q (w 0x19c3c746af811a 0x1e3e1578c0a8f03 0x23403388e519b2 0x8ac49e846e8fd7) (w 0x2774292850708b2 0x1e4c08b859d1606 0x1fac3578067055e 0x24564c8852490db)))) (q (q (q (w 0x264452749258e8e 0x1b044308567095a 0x160c3b0816d0b22 0x141c22787630b3a) (w 0x243c392892509e6 0x1d1c3f5824f0d5e 0x1d5433b878100ce 0x1e3c548467790da)) (q (w 0x19c48786771616 0x309a33bc6af011a 0x43c2c18c2502b6 0x1e0433b82650572) (w 0x23403388e5121e 0xabc3cf408d8d5e 0x104438046778eb6 0x243c2c4808c8d5f))) (q (q (w 0x2c5c3cf406780ce 0x159c3ca84ad095e 0x1b0432d8861141a 0x2a9c2c887970d76) (w 0x1e6427a844f0192 0x161c2c487a108fa 0x237a046c52b0b3a 0x16742b48567082a)) (q (w 0x19c04687a28f03 0x2d6c394890f0e8e 0x10d41ff408d921e 0x23604687068f1f) (w 0x15dc22784ad072d 0x1e842af879909ea 0x1ca42c385830b12 0x167458187a3022a))))))) (q (q (q (q (q (q (w 0x29e21cbc1c304ce 0x4440ab815f15a6 0x1674581839703be 0x324552439784ce) (w 0x56c2b747eb8f32 0x2c0c2af857710db 0x237e14f82670b3a 0x2b4c1d784230bb1)) (q (w 0x22ec14f8a9111be 0xe5e133839715aa 0x13d423982750b25 0xba448242758b3a) (w 0x9d456745d98822 0x47409b8677095e 0x1e9c47287a3121e 0x2a9a46fc7a5051e))) (q (q (w 0x25ee0648925889e 0x2a443c288df0add 0x93c15c8b0b053e 0x23941cb87a7011a) (w 0x145a3c2c067121e 0x196c34b843114e6 0x2a9c35d86c30f2e 0x13d4064844f0b22)) (q (w 0x16243d087a50f32 0x167439485870b06 0x19c3d1890f0b3e 0x1c1c0e187a70e8e) (w 0x262e1c184fe91bf 0x2b4a4e9c29d0219 0xd3a4edcb0d02ae 0x1374214c5310852)))) (q (q (q (w 0x1a4c49f86cb11b2 0x13d423985150d22 0x161c2c487a10f32 0x276c3d284af0b3a) (w 0x1e140e188df0cee 0xe5c3d3808d049e 0x19c3d188e5121e 0x2542c487ea811b)) (q (w 0x2a34204841d0f2e 0x1ca42a4854b0f4e 0x1d1c0468b5b0e0e 0x20ca046c90f11ca) (w 0x189a1cbc8370a96 0x3c009862f0a96 0x69a33bc3970012 0x2552284c509008e))) (q (q (w 0x98433b878583a2 0x2342c1826504ce 0x237e20185988fd7 0x330a4f3c7850119) (w 0x27a613388370602 0x28124fdc0e91985 0x24fc36588d90852 0x11cc2b386ab0d5a)) (q (w 0x207c415882d095e 0x161c2ce88311066 0x93c03389e913f6 0x1fac046858304c2) (w 0x4c085442993ce 0x121e2438009001e 0x1352214c5890851 0x19c21487eb8276))))) (q (q (q (q (w 0x279c2438267011a 0x2ba046c26104ca 0x4c082442983ea 0x27a608d800f13cf) (w 0x157a4fdc1d11615 0x152c4234a1187aa 0x1d042278828946b 0x3d42e886c6947f)) (q (w 0x29a614e8041132a 0x1eea539c1b50571 0x1b543b14a799956 0xab43aa87010ec2) (w 0x14cc4a585148dab 0x252e2ce8473095e 0x1caa0c8c1910bd5 0xa7454ec725055a))) (q (q (w 0x1d5415687b2853b 0x113c553c589154b 0x2a74561cc11156f 0x2c362a587c0959f) (w 0xab455f4b5b8f7e 0x75415c4b5b96b6 0x2c143a94b5d84da 0x1644064890316b6)) (q (w 0x198c35d8431085a 0x13841a28689127e 0x167c2ce816302fa 0xc8c5678a9d11ca) (w 0x13d42c48aa50b06 0x3164608858714f2 0x240c3a9468980ce 0x167c218842d0192)))) (q (q (q (w 0x1d4c04d8b5296f3 0x2e6e38087490ec2 0x1efc3d8809516a5 0x194c5cd82ad0e12) (w 0x2a942c18b790cbe 0x1e025cdcc110b12 0x1d843b1839b04b2 0x3fc23f87010e92)) (q (w 0x138450280c9057e 0x24fc4308431085a 0x164435d86c10cb6 0x10245cd8b0516b6) (w 0xd1c1aa835708de 0xa6c14e859f0b3a 0x160c1918acf153a 0x29e427a8589154a))) (q (q (w 0x19c62c8c110b0e 0x15e45ad85909743 0x2e6c32d84090d76 0x46410d899f16f2) (w 0x2a460982b7051a 0x1400689310072 0x1a245d08341068a 0x162453c8aa509ea)) (q (w 0x167419185870b06 0xa3c0338c5911ca 0xd066088acf153a 0x167449881c310a9) (w 0x1ebc15687508d13 0x24c664587b090ab 0x1b5615686d50ea5 0x1e0412e804912b1)))))) (q (q (q (q (q (w 0x10c41cd8327065a 0x1c243df87c10746 0x1eac3b487b50dc6 0x167c15684610192) (w 0x1b0443086bb0cb6 0x25662ce84f50b22 0xe04021832706a5 0x9642b484130f02)) (q (w 0x1c0436d87490ec6 0x16743a687430eae 0x21844ac806718b2 0x2d6c2c886c30d82) (w 0x2a7414d829d0b3a 0x16245528583159e 0x30442c38a7909ea 0x291214ec06718b2))) (q (q (w 0x2dd21a9c067134a 0x2c1c146855b02e6 0x2a1400a8ba900ee 0xe5443f8c610806) (w 0x164435d865b08c2 0xd042ce83530a92 0x23941478b5d09ea 0x215420f841d0f6e)) (q (w 0x2a7415686e3009a 0x2b3c2c38a79154a 0x162414e806718b2 0x2df23c0cc110b06) (w 0x1e04002817d134a 0x13442a834111ca 0x1e0660882ad0dc6 0x10bc32f865309b1)))) (q (q (q (w 0x1e043d88095073a 0x1c243df804d10aa 0x167c15680c90dc6 0x160c1a08acf153a) (w 0x13666088589154a 0x152434b8a630ae9 0x11b41fa822f0caa 0xdec1bb82e106fa)) (q (w 0x1422117c59f0b3a 0x142615b8ab502e6 0x2b3c481809b045d 0x161c53c84f50682) (w 0x1c0414e806718b2 0x160c26c87610e92 0x14243c6422f9822 0xa3c1be838518ba))) (q (q (w 0x13d434484d9053a 0x31641a0858714f2 0x142660888e500ce 0x291c344c3db160d) (w 0x1b0c34b85091186 0x2b3c2ce85490b22 0x161c53c84f50682 0x10743ac806718b2)) (q (w 0x13641178753083e 0x30442c18589053a 0x8bc3a9841f06a6 0x30442c185890682) (w 0x8be26c8759053a 0x10742bc82b70bcd 0x32621a0cc1111ca 0x1984204869714c6))))) (q (q (q (q (w 0x31642ce8b791736 0x1624552858300ce 0x12b452e43539822 0x10741a08c990a92) (w 0x1d441bf832906a6 0x13643ac86db045e 0x29e455284f5053a 0x31642c385830b12)) (q (w 0x30445678a9d00ce 0xdfc15686e2845f 0xa760338c590ce6 0xd06268831f1651) (w 0x1ee21a9c46d06ed 0x159a26cc75b055a 0x161c53c4509895e 0x19c62c8c1109ea))) (q (q (w 0x19862c38c108bcf 0x1efa3c0c1bd11c9 0x29e44978473055a 0x5c42f9863290ff) (w 0x3cc21781930792 0xaf4012859f01ea 0x12cc26c41938066 0x1ec431985b5162e)) (q (w 0x3241ce839b14d2 0x11f43df8aa508c2 0x1eac60885830b12 0x196c15687b50ed2) (w 0x8bc53c89950d76 0xe04256806718b2 0x1a5c28b85150626 0x8bc2ce89950d86)))) (q (q (q (w 0x8240e1866114f2 0x1b8c0ea81d116ea 0x31642f38781153a 0x2adc15688e500ce) (w 0x31521e4ca9d1822 0x17ce0e083790042 0x23924acc02106f1 0x24bc26c45f38be6)) (q (w 0x64c3a988c309be 0x10bc21889030646 0x1d5c53c88e30b3e 0x30442c48aa50b06) (w 0x15dc5dd86d48327 0xa340fd821b0be6 0x160c2c481930186 0xdf41898381095a))) (q (q (w 0x24fc34b85170a2a 0x1aec36185d10cb6 0x1b6c56789950d8e 0x2dd454e83c90e92) (w 0xadc0e881d5056a 0x23942ce87810386 0x8bc0338c591822 0xc4e3308a790bce)) (q (w 0x145c00d818f0be1 0x24fc34b836d09c2 0x1b0c06880cd11f2 0x113c4ca8a7f0d76) (w 0x238c012859f0b3a 0x179c117806718b2 0xc4c42a8329053a 0x2a9454e866114f2)))))))) (q (q (q (q (q (q (q (w 0x2faa066cc110b12 0x3d407980870112 0x37c00185ca81a3 0xdb61d98a3a8627) (w 0x3321e4c74d0199 0x3361e482ad0f56 0x1b1c2e8805f01e9 0x32455343c9932a)) (q (w 0x19c62c8acf0792 0x3340bf8a79045e 0x1b8c54e874911ca 0xbf43d843c99822) (w 0x11842518855073a 0x21fc55287b90652 0x12b42c185890f7e 0x137c270851308e2))) (q (q (w 0x1b0c32d893f0d2e 0x31642ce89950d76 0x58c2f3822f00ce 0x2394066817f14f2) (w 0xf246088a9d0e92 0xf266088a9d156e 0x2a74380809701a1 0xab43ab87430e9a)) (q (w 0x1a5c28b81cd159e 0x167436386c30ba2 0x179c117806718b2 0x2b3c4ca45cb8792) (w 0x29e4117806718b2 0x239460880cd02fe 0x2a7456181928be7 0x19cc1c1838110aa)))) (q (q (q (w 0x174432d893f06fa 0x17cc36386bb0b96 0x179c117806718b2 0x239460880cd02fe) (w 0xab436d83c9055a 0x160c49741938792 0x30441be88c309b2 0xca402d44d98ea6)) (q (w 0x16b418985c300b7 0x1d344718025012e 0xf24156806d0e86 0x1aec49f84e10062) (w 0x29e42f381630be6 0x239460880cd02fe 0xf2415687010326 0x194031851680db))) (q (q (w 0x17142ce80bb01ee 0x16c27040638b9e 0x8bc4ca86bb127e 0x179c0b1806718b2) (w 0x3044066817f14f2 0x1d342d685c311ca 0xf2415688e30e86 0xcbc14e89a080b7)) (q (w 0x3d40688043039a 0x16cc31e805b0626 0x1d5c3a1874d004a 0x138436186970b9e) (w 0x8bc4ca86bb127e 0x179c0b1806718b2 0x3044066817f14f2 0xf2415686db11ca))))) (q (q (q (q (w 0x19602e851680b7 0x16d431e832f053a 0x104021825104aa 0x21c5f680f700c6) (w 0x1d5c3a1859d00b6 0x1b0c34b85cf00da 0x265435d893f09c2 0x58c0338c59045e)) (q (w 0x3340bf8a790bce 0xf2415686db11ca 0xfc07a405b9822 0x17c4d040318062) (w 0x1b0c34b80f500ba 0x29e40338c59132a 0x173c47280cd02fe 0xab436d8c11045e))) (q (q (w 0x1034319405d8792 0x19c62c838309b2 0x215403287570e9a 0x16d42e480df0652) (w 0x2f412882550bbe 0x3bc020804300c6 0x19c62c80250b3a 0xab43ab874314f2)) (q (w 0x173c01883230b8a 0x1d4a011c0230002 0xc3c1f9875b134a 0xe0c28983150962) (w 0xca419388550c0e 0x177c08685c901be 0x167c2ce81cd0396 0x1d340338c59004a)))) (q (q (q (w 0xc8c32b87570e86 0x19cc1bb88548083 0x22402089a106fa 0x17401180f70116) (w 0x1b6c018805b0002 0x173c03683c9055a 0xc8c26f86c30d2e 0x265435d893f09c2)) (q (w 0x58c0338c59045e 0x3340bf8a790bce 0x2adc54e88e51822 0x2652000ca9d1822) (w 0x2a7400086c5156e 0x29e4117806718b2 0x239460880cd02fe 0x61e482ad0e02))) (q (q (w 0x1d7a011c5870e95 0x17044d0403180ce 0x2b4c00e82468083 0x10a4123405b83fe) (w 0x91202ec01d026a 0x1d64605842904c6 0x18e20e80aa80bf 0x11b4032c37917f1)) (q (w 0x19c635806d893e 0x21e3a38577151a 0x7c04bc3fb0155 0x1d2c2c3847d0956) (w 0x57c03384d1004a 0x943a581fd15a6 0x9142bc83210496 0x1d2c15082670572)))))) (q (q (q (q (q (w 0xf140cb40bb804a 0x1aec2b285670a62 0x24fc43086a10d22 0x24bc25784df0d0a) (w 0x16743ab87430e9a 0x2f63b0875d09ea 0x33601285830e95 0x1c92068c59d12b9)) (q (w 0x1ab446c834f089e 0xefa06fc0670ebe 0xa34201807f1516 0x2c5c26a823b047e) (w 0x12b425787530eb6 0x15a42b384090822 0x11f40b6875501be 0x1d842c385890eba))) (q (q (w 0x1c04127859d0b06 0x99c3b180670ebe 0x1d2c1308c0b0542 0x1a043a840ef804a) (w 0x1d4c36d82fd0392 0x1d6c20884ad0946 0x37c05e85690ace 0x1d843aa854b09ea)) (q (w 0x16742c1858919c6 0x1c0412780250e96 0x58c3b180670ebe 0x5cc0bd87470eba) (w 0x984605826701de 0x26aa06fc0250e96 0x100c20388e90632 0x2f60b680bc81df)))) (q (q (q (w 0x37e000826501bd 0x233a07bc2f706e5 0x2ac12382e703fe 0x157a0bdc41d0aee) (w 0x20c9c1ff03ea 0x943a580df02f6 0x45402e824482f7 0x15dc1ec88cf0326)) (q (w 0x1d2c3ac817b00b6 0x5ee00080df004a 0x8be09f806718d5 0x302c0af856f0571) (w 0x9140fa805b0176 0x406f856d045e 0x16e0bd80250e96 0x406f80630495))) (q (q (w 0x37c043405b80b6 0x5ec02d856d0002 0x2ee2838524810f 0x15b406f80670d71) (w 0x16c000817b010e 0x21e2b78ad480b7 0x4440ad815f15a6 0x1e6c06f80250e96)) (q (w 0x296a0bdc05b0002 0x8be3928515089e 0x16243ae875509ea 0x17c58581c30b0e) (w 0x37c012874b0b3a 0x2a342a480670ebe 0x16c000879b095a 0x240c29a405f82f6))))) (q (q (q (q (w 0x100434887530d96 0x127c28a81e10482 0x29bc0e1828d07aa 0x45458582a10abe) (w 0x943a5859d0eb2 0x1524033875f01be 0x43cd84ad151a 0xa32128c76100b6)) (q (w 0x9446058429053e 0x4012874b0eb2 0x70c117417b82f6 0x13d40bd82870572) (w 0x160c2c4875d0eaa 0x943a5859d0b0e 0x1524033875f01be 0x43cd84ad151a))) (q (q (w 0x302a02dc05f00b6 0xa8414f8a6f026e 0x943a5875900ce 0xa3402fc00101be) (w 0x91412380770b06 0x943a5805b03fa 0x188202dc00101be 0x5ee2cf844f1546)) (q (w 0x7f41468077048d 0x5ee1ce817a845f 0x9d2128c4f51295 0x4dc3ad8275895e) (w 0xa8414f875f1816 0x4012874b00ce 0xa1e2a5811d051e 0x1d8213ac54b04e9)))) (q (q (q (w 0xa0c122875d050e 0x943a585870b06 0x16c3b1800101be 0x1d8c2578030853b) (w 0x1a4428a403180b6 0x125415c885b0386 0x1d74497811d09ea 0x37c2ce8587048a)) (q (w 0x1d2c000829d0b06 0x1e344a542f7804a 0x37c2c3875d09ea 0x160c3b0805b0ec6) (w 0x784012874b053a 0xc4033875f05ee 0xbde0e486da8063 0x2c5c3a986af161d))) (q (q (w 0x12b41be837f0ea2 0x1b0c34b85150a2e 0x1b6c227834f0d76 0x167415c81c30e4a) (w 0x1d8402d876301be 0x160c23e80310eb6 0x13d42c48755053a 0x161c3ae80250e96)) (q (w 0x943a580670ebe 0x16c2c1876102da 0x1d42018c0250e96 0x4bc0df405b809e) (w 0xc4e6658c24853b 0x91218ac0a5048d 0x6d40c443738276 0xf1615c85870336))))))) (q (q (q (q (q (q (w 0x37c012874b00be 0x1d2a02fc0cd0062 0xc406f8025078a 0x18842278324878b) (w 0x1abc43286ad11b2 0x1d6c31183150ea6 0xa1c09b81350eba 0xa7c392816d1816)) (q (w 0x1d8c1e2828f033a 0x37c012874b00be 0x19c3af80310002 0x37c12280cd0ec2) (w 0xa24018405f8002 0x17e012874b00be 0x10a209ac03b06ed 0xa1e123824b026e))) (q (q (w 0x409b80bd0eb5 0x60c033875f02c6 0xc4012874b00be 0x2f606687610ac6) (w 0xc401282890e95 0x2f40ef82b8819b 0x37c0668245050a 0x5e40be80670002)) (q (w 0x943a5803100be 0x2b540ab81de817b 0x37c1448285048a 0x17c0bc817d00ce) (w 0x4012874b0062 0x1882018c0bd0ec6 0x125202fc5a31446 0x149a05ec92f095e)))) (q (q (q (w 0x23bc3cd40cd871a 0x60e2a48a8c81bf 0x1d42144c1d51711 0x233c2bd43c585d2) (w 0x1324200c5770793 0x7ac11a440d84da 0x13664d485328993 0x15dc63d826b090d)) (q (w 0x1c4c23187008a2f 0x115422b89988b83 0x17044da89c48b87 0x1c6422a845705be) (w 0x117c38045c18e1e 0x17062e085c58e2a 0x1c642e088c10b89 0x119438045c18e1e))) (q (q (w 0x17062e085c98e22 0x1c6400780130e09 0x18c22e5c7190012 0x20b4009800f0012) (w 0x4c00481068b9f 0x3c00487748bcf 0x9122f9c8010026 0x24341e6463183ee)) (q (w 0x198606387348c7b 0x1cea340c4c115ad 0x944c246c5818e 0x1b8e23988208dab) (w 0x1a62330c0dd0cc1 0x5140df47058652 0xc4608e83108f03 0x1e3605080930e25))))) (q (q (q (q (w 0x100a42ac1271399 0x945e8487f811e 0x23960028ccc91c7 0x23e606980dd0e49) (w 0x243622e845f0ea1 0x1f224aec0c90e59 0x2616385874b012a 0x1e3438480950f61)) (q (w 0x26a600780169333 0x3c00980090c49 0x4c31349ab9056 0x1b94025874a8c4f) (w 0x1bdc025875c939b 0x6ce0d9816b1447 0x296e377804b0ea9 0x1d82534cbcf0b41))) (q (q (w 0x1d8a53cc6fb0096 0x1b4253fc6fd0096 0x8da54ec0250b4a 0x31c5844aa38142) (w 0x28be0128a2e954b 0xc2553c65d08c1 0x12242ba4ab7855e 0x13d424d4ac3891a)) (q (w 0x2c2e03c8402959f 0x2c3e2d2837f0c8d 0x2ca6376804b0ea5 0x19ac23b4b5b8f2e) (w 0x298609e8a6096eb 0x2de62528ca309a9 0x95e12b82530b69 0x2d8a5cdc68709bd)))) (q (q (q (w 0xcf41bb4ba1867a 0x36606c85a89747 0x146a5d7c02510cd 0x31c399451b8266) (w 0x31dc0cf8c249763 0x13d45cd8a9c979f 0x275e4eb85a097a3 0x2f6e0eb81d30ef1)) (q (w 0x137c4a4c9490b25 0x2fa61918a2897c7 0x22e2603c9f90929 0x10c260bc8c90676) (w 0x2daa26dc59709b6 0x4cc0df4b6b804a 0x309e1c286de9847 0x2daa615c11d0371))) (q (q (w 0x266450d4b6b8b7e 0x940ec88170b4a 0xe345034c4b81ba 0x1fec5f48a7098a7) (w 0x205c39985d3089e 0x2dac33285a10b4a 0x37440a80251896 0x29c62bf8581101a)) (q (w 0x29c45b5c2990e65 0x1d4c3e485811172 0x16f44cc8a0894e3 0x374012827b0c3e) (w 0x7ac5b58753101a 0x4744764be98f62 0x940de81bf02c6 0x15dc40d48ed9332)))))) (q (q (q (q (q (w 0x12b412782590a92 0x1aec28a84c90b26 0x186c30b8697116e 0x26645d8827b0c3a) (w 0x205c2d284f50e26 0x7ac01281c303b2 0x20640f588ed0f62 0x2dac40a87c90f62)) (q (w 0x29c440c8be90b0a 0x2a7230dc7530f92 0x9ac2bc48ed8d2e 0x27c2d44a718aae) (w 0x2fa62c088b896d7 0x312e10c821711d5 0x30e262ac0eb08dd 0x9433a4c598996))) (q (q (w 0x316e0f58a2e8ceb 0x8da14ac2950b5d 0x186433a4c5d99a2 0x126418784be98f7) (w 0x13e44fc44bf892a 0x323e02586ec9917 0x36264ac0f90471 0x13d428a40d981aa)) (q (w 0x47c06c85ae9933 0xa4c64a8297024a 0x16fc3098a3104f2 0x1e5a06cc0250b42) (w 0xa4e3a9861b191e 0x263a30dc09d16d5 0xdda4c7c02502d6 0x1442d84b27964e)))) (q (q (q (w 0x26643a94b6b80aa 0x32965b5810c992b 0x2b7a655c40908dd 0x2b7e29285270a0e) (w 0x2f42656c16b04f1 0x86c5374cb988e6 0x11cc29b4cbd98d6 0x5860b08a589987)) (q (w 0x912443c4af110d 0x260a52cc219043a 0x4bc0a349838652 0x285e50b84e09997) (w 0x292a58acb150a45 0x333613384c103b2 0x1a7a66ac54b0e7d 0x25b40f94cd7873a))) (q (q (w 0x25b60b98c2483e7 0xfd266cc04d1015 0x7ca670c2bb057e 0x1a320f9c10100de) (w 0x25ba469c0a111a6 0x68463b4ce385d2 0x32436c41a1834a 0x339e02586f899cb)) (q (w 0x1b62674c13111d5 0x1343984ceb8096 0x13342144ced8db2 0x13437d4cef8b72) (w 0xe742304cf19012 0x33d61ed819299e7 0x15e267bc04b0df9 0x2dbc3a443e387c6))))) (q (q (q (q (w 0x266404d870096df 0x3c2f34cf987be 0x3c07345e78236 0x20cc3134cfb8026) (w 0xec2748abc8c4f 0x2af6082824489d3 0x1dd267ec009001e 0x3244124cff80b2)) (q (w 0x12c3774d018e7a 0x34160638a1a9a07 0x341e02c8c011435 0x18f2684c04b0dc9) (w 0x34c3984d0b939a 0x4dc0a34d0d8ffa 0x121424085649a1f 0x344e260857a9a23))) (q (q (w 0x345640680a10f65 0x128a06bc0d70c51 0x292a314c2c90586 0x1c0734d178852) (w 0x4c4d44d19800a 0x3743d449a98012 0x34760ad81469a37 0x2af267ec0af19f9)) (q (w 0x259c4224abd8212 0x347e0c9857892cf 0x348639883290e75 0x15e2691c4a90eb5) (w 0x543124d258aae 0x13d44034d278022 0x4c3164d29900a 0x18aa316c00f0012)))) (q (q (q (w 0x34ae00780090026 0x1e0c41787f110e1 0x148c0d28c249a5b 0x34c62ab85769a5f) (w 0x10ca291c1a50a45 0x179a06dc0db065a 0x49c659432d8336 0x201402c875c9a67)) (q (w 0x34de02586f69a6b 0x1f443ea85090fb1 0xbde17b875e9a73 0x210269dc0c70d1d) (w 0x33f269ec7d502d6 0x77a67ec11b0026 0x1f5269fc111022a 0x31ec2ea4bc7978e))) (q (q (w 0x1b9406386d898f7 0x350e60181c91a83 0x1d7a5d8cbb10f91 0x30c3f34d4599ce) (w 0x3c004877a8fcf 0x20c46954d478026 0x341e55b8d069a57 0x9ea6a3c81f1a8d)) (q (w 0x26a24f1c7c913c6 0x30044fb49a98de6 0x27dc36b4d498e22 0x12c3794d4b8096) (w 0x2d605a80f29a9b 0x37a6a7c38d0a49 0x4440ab815f15a6 0x27f43134ad384ca))))))))) (q (q (q (q (q (q (q (q (w 0x354e52c81469aa3 0x355640d844b0b29 0x1b3a6abcbcb015d 0x42c5a74a7b94f6) (w 0xbf454280a51126 0x1a62449ca99142a 0x1d9454646998646 0x151a3b2c53b0a8a)) (q (w 0x128a6acc577093a 0x1e6a6adc3ff0ada 0x14e46ad83fb093e 0x1d941238c851ab2) (w 0x9041fd84aa8a73 0x14f4546857715e6 0x14e63b285390a86 0x148e0ed85230571))) (q (q (w 0x1d9611f83fd0955 0x21f2579cb4f0809 0x3743724d598a82 0x356e07d804b0dde) (w 0xb2a275c4eb1349 0xc8c2224d519aa2 0x99c17380de9abb 0x35864fe88469abf)) (q (w 0x2bce17e815515e5 0x358e66a88650e71 0x2a145688ba11185 0x2c5c5a7887d191a) (w 0x135424782fd02aa 0x259c65c884895a3 0x1f64425883f108a 0x2bce2478af29743)))) (q (q (q (w 0x256656c89591789 0x2c8265cc1111a1d 0x16e468b4d0f85c2 0x128a68bc2671276) (w 0x35844244d658912 0xb541908af09ac3 0x292c0fa80df09a2 0x21ec4154af184ce)) (q (w 0x34ac16584290cee 0x4dc2b74d6783ea 0x194613286509ad3 0x2ae26b5c2830571) (w 0x35b617e8a8507aa 0x10126b7c49f06f1 0x161c4224d7185fa 0x46c00489e69ae7))) (q (q (w 0x12bc43c49e7801e 0x292c0ab82b89aeb 0xb144404d77848a 0x35ee17e89a51af3) (w 0x309229cc2670a71 0x43c0ee84c5898a 0x224e1d988929afb 0x27aa6bfc6511a2d)) (q (w 0x15da4f5c01f07f6 0x35e41bd4d818a7a 0x360e260879a9af3 0x361669f822515a9) (w 0x361e49d8a6f028d 0x336e5258cdb028d 0x1bdc37c84f518dd 0x210451a8bee9b13))))) (q (q (q (q (w 0x13d46224d8b908e 0x20e42a58be4988b 0x1c026c6c83b107a 0x180a6c7c6d70096) (w 0x13437e460396d6 0x284c50487349b23 0x23c4cb827e9b27 0x36566c9816b01f2)) (q (w 0x12926cbc9950e39 0x18b209bc13702be 0xa7c15c462d8e6e 0x258e08789629b33) (w 0x366e162833f1579 0x3676162833d1579 0x15da6cfc9951049 0x16aa6d0c0df1b0a))) (q (q (w 0x260c3984da38072 0x21e24c1c7350e76 0x1dbc31584af004a 0x20a26d2c6250c5e) (w 0x1f643a0884b0ee2 0x293655b8a4c9b4f 0x9ea67cc22919f1 0x9413e427b804a)) (q (w 0x9fe012827e84fb 0x1dfa13cc02504f1 0x2b0c45a477f804a 0x31ce16b8c72916b) (w 0x30f213bc82b04ed 0x117c06d4c3d88ba 0xb9e13182e681b7 0x2c22453c079114d)))) (q (q (q (w 0x4442064b09855a 0x2a961568aa4881b 0x31ba666c4cd1999 0x12246774c6f8b4e) (w 0x24ce66f893299df 0x23216bc2d715e9 0xf44545408d956e 0x17ae07f85ea9517)) (q (w 0x31620c8c0ff0321 0xab44694af585aa 0x31666a182f691a7 0x2152518c0251461) (w 0x45c56f48558556 0x275e01289d695bf 0x1dc206fc26701bd 0x24ec5374771804a))) (q (q (w 0x32f649d8cbc94df 0x2c52042c0250109 0xab45514b1599be 0x132601284c89547) (w 0x32b222ec45d1901 0xc7416b4c81804a 0xc76040864285af 0x1a92321c2cd15e9)) (q (w 0x1694323445b88b6 0x21246c5883a8c8f 0x205c51a89c08d4b 0x179a57ac71f1092) (w 0x99468e4cad833e 0x164a68ecc370222 0x236422885650976 0x1b3402f825b10c2)))))) (q (q (q (q (q (w 0x9414c89fd0d9e 0x9744c544bb8a96 0x145428c85530aa2 0xac24c5c5650ad6) (w 0x3092158c8fb12b6 0x7ba6a1c1c30a46 0x14cc1d0820b0c06 0x1b3c350822915ee)) (q (w 0xe640f389f883df 0x2bdc29984f909f6 0x1a1c2a584730936 0xe6636786a10da2) (w 0xe860b6804b188d 0x164c22984511575 0x1c9427a834f04b6 0x1d0c3a6875d0e02))) (q (q (w 0xd3c07885928c07 0x352c6758d3709ea 0x54c6a284b90c06 0x34441d0886b0aca) (w 0x168435586bb1112 0x8a078cab710ce 0x1d3438087250976 0x16143e540238e86)) (q (w 0x31c55dc5870c07 0x8c6a58ceb0192 0x2adc2d088891a8a 0x29fc5948a7901e2) (w 0x3c62088d8e8047 0x8e53f80231652 0xe6457b89030e95 0x1d0c55b875b125e)))) (q (q (q (w 0x59a1ccc75d0e9a 0x70c53480910132 0x4741708c2507e6 0xe6425284a30a46) (w 0x1b3c329847d0eba 0x54c256824f1a22 0x1d3443386ab0aca 0x24655b886b04b6)) (q (w 0x1d2c2c287710ea9 0x219c35d80910b0e 0x1b3447d85a10b7e 0x2463808725156e) (w 0x14cc15f810103dd 0x26636786a115ee 0x128c17080f907e5 0x11f469b847310b2))) (q (q (w 0x22246a586cf0ca6 0x31c04c8abb0b42 0x2446758d4b0192 0x22244358565095a) (w 0x219c2d083a10d56 0x249438d4091956e 0x26649c88210e72 0x8e53c80910045)) (q (w 0x8a048cc2d0e29 0x8e53f8b2901e2 0x1d52078c3c50eb5 0x160c2c0874b171a) (w 0x16fc2bf80f98eba 0x7be3928ab70b42 0xe6602585830dc9 0xe8637e84110dad))))) (q (q (q (q (w 0x16f46a580c70731 0x7bc55b888d19d6 0x8c0f78c8f0046 0xbdc6a7805a8047) (w 0x342202dc6db0386 0x16f46a581ef818e 0xe6655b888d19d6 0x13438843c59652)) (q (w 0x137c0d78494924b 0x25450941af88e6 0x30b614c832a9577 0x21a513c447144d) (w 0x2bc40888ad302b6 0x99c0d48d7f1b42 0x13cc02d40878046 0x24bc0b5849b054e))) (q (q (w 0x36146c3405b8eba 0x161402d4ad3998a 0x1aec14c87710eaa 0x1c9434386630b7e) (w 0x219c3b0874b0eb6 0xe64368888d0b42 0x2adc0118267010e 0x1d7c2568c9880b7)) (q (w 0x99c0d48da105ee 0x240c2048ac0810f 0x21c2dc8d83050e 0x1a5c133893b0eba) (w 0x161c44686570da2 0x16243774903956e 0x35142568c990392 0x2b0613381a91b42)))) (q (q (q (w 0x23c00e8a7b0609 0x1904252840908da 0x16e42608d83050e 0x352c0648ac118e6) (w 0x16f44818ceb1a6e 0x11f4368888d0d2e 0x8c133893b0b0e 0x350a182c05b156e)) (q (w 0x5ac04382a70982 0x1d542c282670eba 0x16fc35d82990ee2 0x1d2c39286970cc6) (w 0x22342d088670ec2 0x16c18283990da2 0x8e5948ab70046 0x16fc02dc0f90e49))) (q (q (w 0x15fc55b85a1078a 0x1bda011c0230b06 0x21e0b58d3d0392 0x216c49f81af10cd) (w 0x6be27a8c6f0d22 0x1bfa182c041069d 0x152c2088c890122 0xe663b888248123)) (q (w 0xa641e2c44f00bd 0x240e34b8c6e8c83 0x29ee3e5844f0e59 0x20643b08a9b0e7d) (w 0x10443bc4ac18e42 0xb2a647cd510b96 0xb2a64cc2a1053e 0x323e1278261191e))))))) (q (q (q (q (q (q (w 0x1d543a587710e49 0x4440af80de9a7b 0x2d4c17488209a87 0x13d46374d4b87e6) (w 0x227423f8c3a9a9f 0x30ee27a8acf1142 0x17fa670cce10fbd 0x2b3c44e806f08fe)) (q (w 0x13d44c7816b04fa 0x227606989708bff 0x354640a84110e39 0x252c00f84a70f3d) (w 0x92c0fe81e10156 0x1e842a584f5048a 0x1e8c1e6863d0f4e 0x7540ab815f0f4a))) (q (q (w 0x362e23e82650386 0x9146c7c281036d 0x47436984d89b43 0x9d42a584f508e6) (w 0x1e9c3d0879f0da7 0x36a63d287a3079a 0x36a46d5c12f1b41 0xa3c08781110546)) (q (w 0x9940118d8b0572 0x8c6c582b91ad2 0x21926b4c2650222 0x2192431cc6f10c6) (w 0x3240bd495192a2 0x13d42398be282f7 0x206440b88151026 0x7545544be38896)))) (q (q (q (w 0x1e62554cd690046 0x5ee3d2872902f6 0x5ea473c12f11cd 0x1e9c3cb87470b0a) (w 0x8c15188e7079a 0xa3c6b4810f0222 0x5ee1328aa90572 0x8bc1228441048d)) (q (w 0x944415444198da 0x10a41cb88331062 0x152c431425183c2 0x359c220486389ea) (w 0x10a4128882c91cf 0x2aa6276891884a3 0x240a6b3c13b09aa 0x219415c86b30386))) (q (q (w 0x152c04684f50822 0x1e843cb879f0e0e 0x1e943d183cd0f4e 0x1bd402688029ad3) (w 0xe0018b3c9b17 0x2cf640b84110e3d 0x27ec0e182510881 0x8c6b4808d0572)) (q (w 0x1a946a7882a9b5b 0x70c22081e10852 0x74415b88e71aa2 0x1b344ad88670d22) (w 0x21e44fe80c091cf 0x204c208871a8183 0x152c56088269b5f 0x10442a587209583))))) (q (q (q (q (w 0x36bc25785670896 0x93c6d8caf50182 0x219c35588e70572 0x8c6b4817b1b5a) (w 0x27ec214844091cf 0x323a220c8370572 0x110415b808d12aa 0x5ec0118d6911ce)) (q (w 0x1f4420888628883 0x1c2c3e487d70faa 0xa646c648638fa6 0x31bc622887a91cf) (w 0x323e0128d6311ce 0x323c6a88d4f1b5d 0x300c4fb875e991f 0x16f464788170e3e))) (q (q (w 0x223434886ab0d76 0x218e431802510ce 0xb8434b8a3906e1 0x23443e383230d66) (w 0x12bc4a6894110ca 0x261464484f50a96 0x1f243eb87d50fa2 0x36c2468c0250fa6)) (q (w 0x93c46888670d56 0x234643181c30572 0x2544a6c0251a09 0x1c8c3ec87630e82) (w 0x11044688a399036 0x193c5a986028883 0x10442a588650d56 0x1f5c3ea87d1130a)))) (q (q (q (w 0x180e3ec870b0f92 0x16f4327c5851581 0x262468c87b111a 0x20f43ad88130b0a) (w 0x16141cc409991a2 0x175430c88fb11b2 0x300c3af873d13ee 0x26442388170e3e)) (q (w 0xcdc3904099804a 0xa646aa43378dfe 0x111c19b84110e66 0x1aec28c837d08de) (w 0x9425788670d22 0x2646d78b3d0812 0x9406040998c06 0x21744fb43378c06))) (q (q (w 0x1c7c601875f15ea 0x193c2b34399902e 0x219c44686ab0b7a 0xe6419b8daf095e) (w 0x2640e182b9049e 0x1d0219bc603004a 0x206c3918763155e 0x180c01283370733)) (q (w 0x2a0219bc4410b0e 0x1d1c3d2872912f6 0x1e5c38387a70c7a 0x18f2220c47d0fd6) (w 0xcdc22085871ace 0x159a19bc17b0046 0x29642b74197832e 0x21944d544418276)))))) (q (q (q (q (q (w 0x10442c986c110c2 0x19dc69585cb09ea 0xa7c15085cf0ef2 0x152c4a8464f851e) (w 0x1f543e884f51912 0x1ca63e987c90fae 0x185412f8abb157d 0x311c10881cb0bba)) (q (w 0x34446b1814f0896 0x219c35580c110f6 0x12bc428888d0b7a 0x97e01286cf1346) (w 0x284c23983e914a9 0x104437f87010e42 0xfa42258be487d3 0x219c35d825f1aa2))) (q (q (w 0x22342de86cf1346 0x2aec39e43e9804a 0x205c2eec71f0ebe 0x1aec2de8d8d07d2) (w 0x1ca40128867111a 0xfa6147864f10c6 0x25464c894d0fb1 0x206c3a087230ec6)) (q (w 0x12ec38d43e987d2 0x97c3be87e9107a 0x9443386ab1ac6 0x1c842c2809084bf) (w 0x105427f40918822 0x73412d84130977 0x1bb438985930ace 0x244428884f0896)))) (q (q (q (w 0x268c12f8daf095e 0x219c36786ab0d76 0x1d7a048c603004a 0x205c38f8c030bb6) (w 0x180c01280990122 0x161c30180250732 0x2a42048c28f07d2 0x26631e829f0542)) (q (w 0xcdc15a809111ea 0x246011822902f6 0x18f20bdcb9f181d 0x24dc098425f91ee) (w 0xc4e1898932866f 0x337c2ae8cbf1829 0x76466f833703b2 0x276421d8c788733))) (q (q (w 0x199c16682d5127a 0x337c1c685270e8a 0x13fe14c86fe87d3 0x1f22301cc890822) (w 0x180e30187330532 0x157465f8331181d 0x19c1e681d919be 0xc4a198c0910046)) (q (w 0x259449981a5198e 0xe6419882b30882 0x24403383cd03b2 0x3046b040918046) (w 0xe66504875e8663 0x110625787d5104a 0x16ac1bc855918e9 0xb8431f8547194e))))) (q (q (q (q (w 0x15fc006807b0f8e 0x2ac2ec89050b02 0x914123811d0272 0x261464481f9095e) (w 0x1f145ef87d10e16 0x943e787c90faa 0x18b45578c0a8ab3 0x17665ef87790b96)) (q (w 0x29ec27a8d930ebd 0x180c6a885950b26 0x1aec2de84410aca 0x219c44685490d56) (w 0x15fc03d863f0a8e 0x4e404780ab0b02 0x17640fc8245048e 0x176c3ad44418ab2))) (q (q (w 0x1104409871b1272 0x75415b8a390ab2 0x2442c1863d03a2 0x150c12244418046) (w 0x75422087eb0276 0x2442c1863d056e 0x1a428944418046 0x1f4c05f88a909ea)) (q (w 0x1acc2bf85c70d2e 0x3224257856b0d6a 0x1f4438589850dca 0x943ec87c90faa) (w 0x8c4513899480d3 0x35442048603017f 0x1d6a2accd75095e 0x1f4438d87391576)))) (q (q (q (w 0x17743ea45c79026 0x2aec3b145d9902e 0x206c39187d90e82 0x16f42e385d90ab2) (w 0x1a4433888d0d76 0x160c2bf82b9049e 0x151a034c0910882 0x7e452c824716a2)) (q (w 0x18fc4bf82a3044a 0x8c2c1863d0afe 0x1a603482b30122 0x1a22acc3830c0d) (w 0x160c31e844111ea 0x28fa034c0910046 0xc4a220cb670b02 0x76447589651922))) (q (q (w 0x309464183128b8f 0x176c5cf8b6c8bb7 0x8c2c1863d03b2 0x177604880690afe) (w 0x8c2ee858304bd 0x1d72011c09100d2 0x36240258761035e 0x29fc6a28877095e)) (q (w 0x1a655b88670d22 0x78442d8a890489 0x14544a580918d22 0x12bc2a5847309ea) (w 0x1e9c3cf87a50f42 0xadc03487a3079a 0x2f9437b41af8386 0xbdc67381c9188e)))))))) (q (q (q (q (q (q (w 0x2adc43386bb00d2 0x21240e486fc84bf 0x1a415c828f04be 0x97e257887680d3) (w 0x97c28a8c450acd 0x177643386ab0d22 0x72437a8c470a11 0x219c3558d450bba)) (q (w 0x1a453f824f011a 0x24446d44603835e 0x180c1e6808d0c2b 0x180e2c18587035e) (w 0x1b0a327c12f036d 0x113c18247299206 0x229441e88950e72 0x24ac491430585c2))) (q (q (w 0xb841828839095e 0xc161bb837b06fa 0x216c24a847319e1 0x362c2578c6f0d22) (w 0x13437b474789ea 0xc143a388050f2f 0x1c40248002860b 0x19c44ad82b10d4a)) (q (w 0x21043f88783108e 0xdec02688068007 0x113c001849905c2 0x34ac41284730412) (w 0x210441d873d0df2 0xe41828847146a 0x6d414680e7004e 0x94418a8245023a)))) (q (q (q (w 0xc413883df0452 0x19bc24c40038386 0xdec1be82e11342 0xe466c80e786ee) (w 0x18bc08e81b5051a 0x10a460e8315048a 0x20fc42286fd08e6 0xc42588371092)) (q (w 0x70c0ea82b50b12 0x180c4fd80310046 0x9d4415800e8007 0x46c2e78627157a) (w 0xc54122811d025e 0x11cc26c4251983a 0x9d441542b18a96 0x4bc2e786270852))) (q (q (w 0x94414081b7023a 0x36ac6954251851e 0x36ac64c425184a2 0xc15c829f04a2) (w 0xe30189fb0046 0xa128c9550595 0x353c6954003811a 0x7540e182770b9e)) (q (w 0x1d7c05e875a811b 0xa7c580828c817b 0x23c08e81b5017a 0x2340fa8247048a) (w 0x1b3c4d188670d22 0x19dc5f2427593f6 0x368409785cf1a56 0x9d415c828f053e))))) (q (q (q (q (w 0x9d64fd88670d76 0x326412387e70519 0xa0641b81d50852 0xa7c64c812f0add) (w 0x137c0b182810572 0x21143b1847309ea 0x9d44258849107e 0x1b34341860313f6)) (q (w 0x74404642758006 0x159c25789aa811b 0x1e14140cd2b0cee 0xc43386ab0c06) (w 0x9d41328261049e 0xc18082508007 0x180c13a826104ca 0x1852001c5870b06))) (q (q (w 0x336a034c1af00d2 0x2320d7c14702ae 0x7545ef8d2b11da 0x244637408d83a2) (w 0x11cc25784f51296 0x1f543e987d10a96 0x1ce2048c0250fae 0x1d72128c7d111ce)) (q (w 0x13d43e9873b1426 0x1684444825118de 0x9d643386bb0d22 0x1b344ad86a5011e) (w 0x34a41be8ba2860b 0x12bc6378bff0a32 0x1aec34882511b12 0x4e4084858b10ce)))) (q (q (q (w 0x1a941828ad911d2 0x70c01181e103ee 0xc366895b011a 0xc3c31b82f08c07) (w 0x1340248b71092a 0x1be43ea847310ea 0x211c3f888411076 0x9d450d86cf1346)) (q (w 0xc1408e80bd0202 0x180c1238245011e 0x1b3c4d1806907be 0xc01181c30122) (w 0x18ec213832e8123 0x5bc25985df0b16 0x145426e838102d2 0x8245e886910d0e))) (q (q (w 0x2a7427a8647161e 0x1bf42398baf004a 0x20fc3ec88450596 0x212c3c488351092) (w 0x70c0ea81d10122 0x1f42034c00300d2 0x1f5c3ea87d30da6 0x238424b4091804a)) (q (w 0x81c08e82410102 0x1cea0b7c219028e 0x179213ac7d31426 0xd341b4830b0aa2) (w 0x13d44ca82310b26 0x125c23f82750036 0x23c08e80bd092a 0x12bc0b78247048a)))))) (q (q (q (q (w 0x1aec2d0888907be 0x24436789a310ce 0x47460340bd851e 0x79c57b8245078e) (w 0x13e427d847303c2 0x1a943ea805f0b26 0x1e0c3f88a351082 0x268c6c680bd108e)) (q (w 0x1b3436786bb12b6 0x246147809110ce 0x125425984b110e1 0xd2c0b48d53023a) (w 0x165c26f854f0a9a 0x1aec43986870b26 0x2ebc54e84f508e6 0x212441f87d9108a))) (q (q (w 0x212c3c487f7106a 0xc15c828f0122 0x3512034c0690046 0x23431e890f0bba) (w 0x70c130824f0006 0xc045d0409180d2 0x24603480030122 0x43427083490c0d)) (q (w 0x2284289841502d6 0x311439088430fae 0xf2c242854b0aa6 0x12bc42788510ace) (w 0x79c645849a817b 0x1f542b384730826 0x28d4420871f0d4a 0x2f442387830fe2)))) (q (q (w 0x268c140818d04a2 0x1aac35d868312b6 0x1b3436783310d22 0xc31e890f10ce) (w 0x1a41328261049e 0x52401985ea817b 0x125426e84df18de 0x83442d893f0d2e)) (q (w 0x34e406886ab0d66 0x13d42398c21031a 0x1f445ef854b095e 0x1f5c3ea87cd0fa6) (w 0xd1804a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491007),(1,74962256289193120330940510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(17,1117010367614025822),(18,516155),(24,516126),(30,995408230074368139),(32,1715933587616432176),(34,1121530463808970936),(45,1414263889360969758),(46,68915671629080378624761991),(47,4464630031478080127036),(49,1121515614361501830),(50,13960265775),(51,1974335),(52,5030636817228811678225297694523486),(54,1049465721334325295),(57,1085487921216741579),(66,8458230325794783869908324549107738),(67,72544183090806216125177899),(70,4868357730334884087097842048376926),(72,5030636817228811678224747536056414),(75,977390530680995974),(76,851275998359699502),(86,14362787991),(87,1026919683100868776),(89,8892384582609375928487),(90,703177750891737809656326856727),(93,1085481873164337325),(94,41210976806738425268017130166106923102),(95,940899716020594301898169237564),(96,41210976781947583926384232969246588984),(102,132506722099376),(104,22655974095507974265949651385494360911906387460142),(107,136128068440738034159215693611858126782470),(108,174241189120177733403786993010358222077983),(109,12765628834200420605963),(111,1121529363692970164),(115,512568231187484075031473291302),(116,125356406612143),(117,1026937277300465858),(119,8412710711340798935190),(120,1035941169831927838),(123,936862535504175239),(124,11585649781645064257565),(130,873790146729820294),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,14905419600110310195234),(141,107214464712872),(144,2089335797133173826439968242941962),(148,13651113095330943262802),(150,10847144907794660253702),(152,8412566580757278351528),(154,114363102224523),(155,1040455771018895529),(160,819750800968704134),(161,1035923583082487942),(162,1035927981128999046),(163,8929061902373466046630),(166,7302553858654636807934968194465862),(170,125908511481958),(172,12416573609),(176,1040455771153162409),(179,2170465435547780508135207559380998),(182,136347294523422),(183,59487861686870414517395828986201571431),(184,10994520702001000833034),(189,8744783610621227032744),(193,136903694671989),(194,837765199746654346),(195,1053944579064430763),(196,1053937981860438154),(197,1053944578930204810),(200,247606446115881703097323814922),(201,1103498469489172659),(203,284384107951089109192711361750684151359496743438270498),(208,1121528813870096557),(213,8620303888645783627377463232553007),(215,599232499111769452597506089134),(217,91282532736386614472073254),(247,837695371294777371),(248,11289920813158069854226),(249,282270278373146871828672757766),(257,837771247731761298),(258,1089971177462849682),(259,1089973376486105234),(266,129204428857517),(275,1687726),(277,918844286824349742),(278,930969599633468175430514532391),(279,6936818046012461760659),(280,4169446102999400841278),(289,1117020814652858535),(292,4908912642396202648349303235002568),(296,7707914884910832174187430684860518),(299,123617129618052973334986786),(303,1035894442332856367),(311,136351858475181),(313,316946806159533126414877982790),(315,1035926882221416550),(316,1414163272303001642),(317,1414163272303001626),(318,1414163272302936090),(319,1414162721943142426),(320,511825890825898186263412883142650931126328),(323,69823878640316744065187990),(324,127005338452137),(329,117660227911766),(330,960671695881713977011655163933),(334,100617126535337),(338,1022436975872401546),(339,1072111691360620170398830813226),(340,132503500611645),(344,316949224306338277450448338994),(357,1116991675178483832),(363,136905439715529),(370,986390584720933002),(371,1121523862846480534),(376,12027664488512367419398),(379,131944684052510),(387,1035941177416278150),(388,8523413693231168536710),(392,96768767647783),(393,74962293200719305290121384),(394,968375087236792467),(398,8597218682273772396691),(402,15771320350),(405,26296350451642499535708185),(406,1026919682966642856),(408,41210976806737212578782457340136767544),(411,8412566580757748121775),(412,986403780873633931),(416,8855486620551492485288),(417,1053955576194228362),(418,1053962173263995018),(421,1630361895557636173),(423,14020070494803673833564),(425,14564319434),(433,4722762847470307696671),(438,1094495120471548039),(441,1040432681274720431),(442,114363101438023),(453,132506856317129),(459,136355684065397),(460,10552618535651190988822),(463,132505111232617),(464,136345415245840),(466,916177787583101432530488442964),(467,15680799886141133815856),(471,133604085973038),(476,1089990970954121427),(477,981902380739747986),(478,1089988771796639890),(479,1089990970819895442),(480,1089990970954113170),(482,36574249217867882644865053),(484,9187582063672540201140),(486,95663820357678),(497,9187568541327712297144),(499,36574249222369283047620663),(500,5030634339535196754563264350126247),(502,35063091988392191936053318),(508,119861331779735),(512,1121529363692978356),(517,122408203798455938494070850),(518,136905439895721),(519,4949472500775224442290482588057747),(527,9187568539678377894089),(532,8412557571359201657000),(540,16309338339),(542,8892357565410195136680),(544,940909392223399262485257609245),(549,1089988765688963158),(557,34760233285634986286137366),(558,12765628834750780792858),(560,1558295504352436253),(570,194620672491619),(571,194621209362531),(572,8966135550450710519986),(573,16242229475),(574,16242262243),(577,1094498968359288949),(579,124806650757288),(605,20106865618429895479477583801879904281),(606,13282196222757367775272),(607,891425031574052344718489354278),(609,1085496168560591049),(610,8892384612846214152361),(612,11437499272096421175318),(616,1080992019110232232),(617,1117020816129196200),(618,9150666051479267508390),(620,38689906390266571559239730),(621,63145347830451359732031829871780257818),(628,130305953980587),(629,1058472921260548303),(639,4094124056),(640,13429734148749316948012),(644,113643749955257346237980728),(645,131957302050988),(646,130307833176236),(647,131957301846188),(651,1121530463204958380),(653,1121523315976298665),(657,132506721910957),(660,1085497268139327673),(668,1121529913381937335),(671,70428415467721786926940354),(684,1002765587665289297588407255057),(686,132503769112745),(687,134706416484532),(688,136355885252788),(695,8929075413172348158118),(702,1121523865061097589),(716,8486466158589753491590),(720,237503102304318),(724,14351864145614343323654),(725,1035945575932575878),(726,14499438098204019736582),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,1630414672786972770),(732,1121528810917257389),(733,255045269358192319330250965014),(734,3514655),(735,3547451),(736,14831837208),(737,69823878793458374527279298),(738,14630510616),(739,74962293200719305961308335),(740,13825204248),(741,98967590600728),(742,3416349),(743,1053941280395296874),(744,3547421),(745,12765628834200219279389),(748,10552618591732659781726),(749,74962293200719305290145964),(751,14647165183078376472610),(752,14794739135668052885538),(753,124523639335178673135697940),(754,247614002861602096447494873094),(755,1026919682631098536),(758,14647165200672710262850),(760,163425616307353245215308726278),(761,927840490828922958),(762,13613976375965979590694),(764,235225534455054903770786086934),(765,3547439),(767,2329664131359017568602444135509862214365636837915731787816),(770,3285357),(771,14942313105852063088706),(772,3023159),(773,114363102060679),(774,16107184152),(776,86744670587742212663328790),(777,3547447),(779,3383611),(780,3416379),(781,117570471175457090184601610),(784,1711434386572542012),(785,80273610948638),(786,1035908187906162790),(787,1089970077414260850),(788,15571148995),(789,1080944184179867760),(790,98967590600732),(791,1116972981198831736),(792,828762948898177171),(793,15052993570294320398402),(796,132503232192542),(798,102266259095598),(799,15705358563),(800,36574249217867882644856861),(801,1121528813668868272),(802,132503701938349),(803,4169446097500903030832),(804,3514703),(805,3187027),(807,824255500577489065),(808,1121529364296949929),(809,3449175),(811,3514711),(813,3383643),(814,2842911),(816,119850727104539),(817,3514715),(819,136355079839911),(820,136355885326525),(825,62127843434526),(826,11585073225236054728730),(832,75264524642109965081100456),(833,3416427),(835,3481963),(836,5050926655077383331691285249196232),(838,1288077325875011610),(839,11585037195888474431514),(843,3481969),(844,7489792475123534782486),(846,299616552599009877521898815513),(847,1666398390298755122),(848,3449203),(850,916150591401302634678472015922),(852,118761216123083),(855,66526426882078),(856,15975159621249294188566),(859,2596373760651725951946609912168479),(860,75264635363083714307678375),(862,8412539555311223431340),(863,4746653365566915466453483746058440),(866,1053900590880645147),(868,121509995208909),(869,3383667),(870,228707009282110),(871,230906032537662),(872,233105055793214),(874,32644945066126123295170586),(879,120410483581133),(881,8486484121854260568154),(884,2842959),(898,32342160285471893740576790),(915,12618090910408166268998),(916,14056963981851245731888),(919,614091105900292577526392905928),(930,614091105900292577526392914120),(946,69823804979456082334638231),(947,783706608773414958),(949,819735405792378934),(951,837749804301860922),(952,7708172398800219968447085843800093),(954,927821796849270862),(956,963869287847886934),(957,981864992377716826),(959,1414180314733232157),(960,8486322025807343845510),(962,12550791341),(963,837771247530205330),(965,114363102503051),(966,117651435413527),(967,8154447287659701821638),(971,128649974636575),(973,136904768684215),(1013,74962256293718160435437736),(1062,1094495120471548102),(1063,196819561537603),(1064,196819561537571),(1065,1026940026280878283),(1066,31435871654542306642878486),(1067,13893189833),(1068,126450682683423),(1069,3383655),(1071,9187505488733436240066),(1072,3449209),(1074,13872496542763753201752),(1075,227057741840446),(1076,38386042693122816755359914631568482326),(1077,38690090862203211029659704),(1078,73148609120704910645952681),(1079,36574286196931022469922886),(1080,2028448957264014187371642338213922),(1081,3481959),(1082,316947410622438425180156444710),(1083,15435874351),(1084,38690090808160015501213752),(1085,36574286196931022201487422),(1086,74962256293719262832951494),(1087,118761685925911),(1088,8412692695292820635842),(1089,113813212455110),(1090,56826413405907541311045770),(1091,316949224232528776009104212016),(1092,3547423),(1093,91277699689437103546294314),(1094,235304079048766),(1095,38689094494807957900247062),(1096,13208918209852317950050),(1097,5030639293108779559533449582338231),(1099,119858445148206),(1100,936862535705477259),(1101,136355885252793),(1102,34156102421726245486452765),(1103,132506722082992),(1104,13577348635934796931113),(1105,316946806196426614562297086022),(1106,36574175489444981240283174),(1107,6936818040514165268627),(1108,36574175489444981777039408),(1109,132502896615594),(1110,132506990739663),(1111,1044962122311065775),(1112,963850593868234838),(1113,3121523),(1114,1121523865262686420),(1115,3449143),(1116,14631485535),(1117,1121499123834814637),(1118,2580767),(1119,16242204859),(1120,8412710713539755106498),(1121,1040449725382910154),(1122,579425459663930110100766802054),(1123,1085494516071653546),(1124,14362984543),(1125,10588710352276196474902),(1126,232759326963731768409197854742),(1127,134706416525492),(1129,3209985700644520189978),(1130,96768768712843),(1131,1040432131183337622),(1132,3416445),(1133,986407080079573139),(1134,14315123807345938333762),(1135,569517707814103489922412494982),(1137,11437499272096421175334),(1138,8633913992795529773191),(1140,14430003350),(1141,132503769120943),(1143,9187568547375093317812),(1144,18136064257745605194104854),(1145,113643749955257345633607705),(1146,127005875372207),(1148,6107389979),(1149,3416411),(1150,127008023118031),(1151,118211460325577),(1152,136351321169966),(1155,117659421892654),(1156,1035945575462789254),(1157,15369683039),(1158,13825204315),(1159,12483674175),(1161,113261375381550),(1162,132506990280751),(1163,14362894431),(1164,127005875364010),(1165,8929260079443331440723),(1166,15503745190),(1167,1085481321395232934),(1168,136354072559711),(1169,13208413754460270542886),(1170,113251778232337),(1171,136353267253343),(1172,136353804124255),(1174,1053905541636317214),(1175,1089999759597133854),(1176,1117010367546597430),(1177,9150670557827942449320),(1178,134702658117778),(1179,12282355881),(1180,126456320278555),(1181,16711983288),(1182,132505715417264),(1183,3383659),(1184,36574249303445074409619530),(1185,1085489020191482032),(1186,13392912720395093475376),(1187,118211460325511),(1188,1634877041265180732),(1191,130307833036972),(1193,38690090862210908685041720),(1194,102816149790893),(1195,190773858123838),(1196,4908912639373555927299068930474130),(1197,3416435),(1198,837719562362544155),(1199,1053944579131490442),(1200,837770697841705132),(1201,1085469777127178409),(1202,132503634903209),(1203,9150639005139001606187),(1204,8892357580805304344770),(1205,94904920018759747295854618),(1206,72846414752945833545949355),(1207,13208332681418425950255),(1208,34156102421708652494954522),(1209,129206509420683),(1210,129207314800838),(1211,113643491664804369251631160),(1212,13651108582383788974135),(1214,267427390867306544109615136794),(1215,12685009069),(1216,11745444009),(1217,896339318646770991871876784156),(1218,117660226895895),(1219,132506722107577),(1220,1103514963975757970),(1221,4193041014237967155953513137992385532415647761),(1222,132505044328583),(1223,38689574254271261716135983),(1224,16174948399),(1225,132505916866767),(1226,1711429987989159996),(1227,101167351906355),(1228,117659958239255),(1229,8412683686994054316182),(1230,118211393167510),(1231,8412683685344585539734),(1232,1657386792460615728),(1233,3449191),(1234,127008023109834),(1235,1026942225773822146),(1236,98967590600720),(1238,1085485721589465289),(1239,96768768565387),(1240,118761685573767),(1241,74962293209726508034818248),(1242,1026940026482163906),(1243,968391031765778567),(1244,38689574245281106435366974),(1245,1121521666105114818),(1246,1026942225236975816),(1247,9187568547375831777492),(1248,113643749955257344492765209),(1249,66801232180508277658476742),(1250,66801232180508277658476745),(1251,564567459146313913631591989442),(1252,986402681496641734),(1253,114363102093451),(1254,12482723887),(1255,75264635363109006095352008),(1256,279805884750263087619675389990),(1257,122105197404640455812202525),(1258,1914089222441615402),(1259,4722789854223926640666),(1260,132505044336838),(1261,73450729886136926427553966),(1262,1085492868750647490),(1263,1121529363693240532),(1264,267427390867306543559053910042),(1265,777492239024431990288211738674),(1266,1121529914053157077),(1267,1026919682631073959),(1268,8412526040113757872262),(1269,119310837670039),(1270,113812742299787),(1271,1094495120471548054),(1272,40047760303843396544525760412719300802),(1273,100059182391327),(1274,100067235512351),(1275,10551929457416385806361),(1276,2454431560583041301546289728946210),(1277,102816686661805),(1278,4464630031477811691576),(1279,38689094629935189986885658),(1280,10551947485560401289245),(1281,136903627784342),(1282,1630365194696540234),(1283,1121528813870252208),(1284,1288079525166702614),(1285,104575551798932479471247389),(1286,104576031414278396255133725),(1287,8892384613399460028624),(1288,134706416476340),(1289,10551960980964509982742),(1290,1040449725517127830),(1291,13356379571894910541866),(1292,12617908281),(1293,4722789855321559089174),(1294,1085494518957400233),(1295,1666466567536140370),(1296,38689094625415645897154582),(1297,15704342575),(1298,4722888959806357078078),(1300,16174932170),(1301,9187577559523492823249),(1302,68916926133791926685073602),(1303,4722789854223926706202),(1304,4722789853673566847002),(1305,2596448045819939095722619451408464),(1306,1090003059340124272),(1307,16174932166),(1309,118761685926023),(1310,1026937277166207170),(1312,69521204589670402503540930),(1313,118211594469465),(1314,75264635363109006095343816),(1315,136903963369680),(1316,569518614729860658275137683650),(1317,8486331036855090659496),(1318,133602676686911),(1319,1085496168627699916),(1320,136904768684201),(1321,15906570445),(1322,13208413754460270772294),(1323,950360688727310483),(1325,14630469679),(1326,4280153591239116816464),(1327,70126220951341723301773506),(1328,1040455772629491847),(1329,13577853047339735679056),(1330,1121530463808970968),(1331,129206576603275),(1332,38689094494803559316799526),(1333,129206576603341),(1334,1080992019110232231),(1335,75264561576132708304060583),(1336,136905506881717),(1337,846777896760860839),(1338,75264118741673954950840514),(1339,13825851438),(1340,16241279023),(1341,119859250438202),(1342,8966158070098450620623),(1343,16643981359),(1345,38689611147776452572176413),(1346,1040450275608510671),(1347,1121528814205984976),(1349,131955691249870),(1350,136905573990583),(1351,11811659833),(1353,828762948696940713),(1354,9187573055923462799573),(1355,511836192119654995928174046706467483344918),(1356,1040449725516931207),(1357,86441553801714655652192281),(1358,233104049160251),(1359,75264524655623515829674192),(1360,38689906381259372707315772),(1361,11437373169657520111647),(1362,86441664356074460052430873),(1363,1292583126337576989),(1364,1058472921260286127),(1365,118761684885527),(1366,8539511002563154806072669454614550),(1368,127008760471591),(1369,14020102020550821240924),(1370,136901614207006),(1372,8929206035155875692742),(1373,86441664482177448642060313),(1374,7158165463545855164550),(1377,16711983320),(1378,1040450275608019079),(1379,1089975025887764626),(1380,828762947153215635),(1381,5030634339535196795101158823264459),(1382,316947410474810426097557692478),(1383,13355951674954057474095),(1384,5030636817228700979763500968902807),(1385,338961451468475029525447489255939620921518),(1386,136901815623856),(1387,8560329705972183711912),(1388,8929061901822569136274),(1389,1040456872678252694),(1390,136905574121529),(1391,75264524556531677361733805),(1392,9187505488733838868674),(1393,1121523315976560841),(1394,1040450275608289415),(1395,70126220951343373106135234),(1396,9187568547375831818456),(1397,75264561580636860640370904),(1398,1121529364297220297),(1399,75264524660127665212825794),(1400,616567288431679148076333121704),(1401,74962256293718162583183510),(1403,38689906390261073732845630),(1404,968376736504135827),(1405,1612416766616059942),(1406,1121529912375042229),(1407,134706416484541),(1409,117109666349102),(1410,136903627743435),(1411,616567288431679170618536394952),(1412,10551960978765486702617),(1413,972895731106341011),(1414,1116992770998689846),(1415,34156102430726847872761873),(1416,68916594074383651178037387),(1417,1026938926433222791),(1418,75264524646595972656660652),(1419,1044962122311327951),(1420,1121515068766748853),(1421,13893156939),(1422,9187564044322335940742),(1423,8929206035155875651785),(1424,118210788769875),(1425,13208413748962376736809),(1426,911199133549168778855748345964),(1427,8412710712440176369864),(1428,14362001455),(1429,1094493471136735379),(1430,1085496168627699915),(1431,130306088231117),(1432,1058460275534569670),(1433,73753441132041179422449815),(1434,616566985978854322080776290498),(1435,616567893005251421379734683830),(1436,1085495067505270953),(1437,1121528813870399654),(1439,120410684907718),(1440,1085496167017054313),(1441,13208332681419164295238),(1442,1040455772629557383),(1443,1089990971155439762),(1444,1058472920455176331),(1445,1040450275608486035),(1446,1040449725315375251),(1447,74962256293719262833090758),(1449,12618090910408166268950),(1450,968382784086392978),(1451,68916852369337478341583042),(1452,8966090515553747280019),(1453,14362722390),(1454,136901815558313),(1455,68916852369337478610018498),(1456,104575551798932480008347677),(1457,116009685147786),(1458,75264044972715907047088322),(1459,14020102016151365050397),(1460,11812593707),(1461,14942159963120948469778),(1463,113261911916591),(1465,100060860170271),(1466,222109000056931),(1467,1666398390298886226),(1468,9150666051479267565734),(1469,981904030141407378),(1470,1035927981598785670),(1471,16174669990),(1472,1044962122311000233),(1473,1085496716772638891),(1474,8634058125027915120778),(1475,1049465169229701254),(1476,1040428282691272873),(1477,851283146125410358),(1478,11585037213481465929757),(1479,11745443879),(1480,13688060625574446301264),(1481,1026940026482221263),(1482,1085481323207401670),(1483,1103514961828012178),(1484,15771516958),(1485,1914089222441812010),(1486,7969961822627082592394),(1487,130303940485293),(1488,5030636817228811678226396602105950),(1490,16174669994),(1491,70428415458710187276583046),(1492,873796744135131270),(1493,8486470663288824971398),(1494,69521315270132641979064454),(1495,227057741840443),(1496,963872580610285595),(1497,579422437386256546727319519370),(1498,8633913996643820191879),(1499,1040432681274695830),(1500,873794544776331398),(1501,7933036814229268979851),(1502,8523413684433464967302),(1503,614091105752709606742278381768),(1504,1040455773166624934),(1505,69823804979453883109982342),(1506,599232499111764944048062873734),(1507,1080966169043017775),(1508,41377130306210330752672156457958498503),(1509,15369437304),(1510,1878064824006098994),(1511,75264524655624065786445995),(1513,132503702012077),(1514,12349464749),(1515,1044962121573064870),(1516,128107534688406),(1517,8892294512816187367510),(1518,136905573990589),(1519,837768498281513018),(1520,1053963823470960778),(1521,40214015230224041072210711570341658666),(1522,14020102020550821240892),(1523,1035947225669755014),(1524,16309207135),(1525,16616688715103144019930474951534026758),(1526,85837127803408787347546131),(1527,13651113095330943262770),(1528,16107044943),(1529,102259883458577),(1530,12482895930),(1531,647215),(1532,1687599),(1533,113261375111214),(1534,136903761969247),(1535,111225898279992691517685777),(1536,113262180548635),(1537,131953878499355),(1538,13825851454),(1540,68915929865480813361356946),(1541,98967590600734),(1542,73146875099735434166681735),(1543,8412526042313250930856),(1544,12483739711),(1545,56826413423925238221193362),(1547,129206979223647),(1548,8412566576908987654312),(1549,1089992620489990290),(1551,100617059385479),(1553,127005405601961),(1554,1085496168627437740),(1555,14698537165),(1556,316949224306275218258162835485),(1557,96768768688167),(1558,3209999204295301636121),(1559,65894427117316265315844242),(1560,9150670557278186635437),(1561,316945295002213565533790887965),(1562,14497218653),(1563,9150634525731381903510),(1564,8892375604000108069040),(1565,4237642543514947281423974719777342669803847714),(1566,12322906976431257542726),(1567,1121514518809747640),(1568,1121521663957368967),(1569,68916704768357243050016915),(1571,133049028091920),(1572,5301985304),(1573,132503299317935),(1574,56826413423925238221193367),(1575,8486321992267675230262),(1576,127005338452103),(1577,1121528813870244016),(1578,8412706208291061620930),(1579,14832845001),(1580,1080966168439021595),(1581,38689869402176441069002778),(1582,93698245062211730210742294),(1583,128650444644382),(1584,972895731106365586),(1585,127005405601927),(1586,1044962120163614886),(1587,96768768532615),(1588,1062978720112394410),(1589,9187577558973266985127),(1590,6789226075725338370219),(1591,13577348635934797389872),(1592,945869184734249055),(1593,132506856513737),(1595,1121528814205984944),(1596,8892357585203820658882),(1597,10588949045255738941466),(1598,12483518599),(1599,981843547941068830),(1600,11585037196439035723823),(1601,128104917229737),(1602,136901480038566),(1603,11745468586),(1606,1117024664621293736),(1609,995415928669397190),(1610,117659958689815),(1611,131955691233486),(1612,1116996623987441784),(1613,1103483076057931942),(1614,9039854957905986379926),(1615,596756015381968140324941717672),(1616,9187451444436852465814),(1617,15637799081),(1618,2028404384168122559704495900844050),(1619,1053962173465305226),(1620,1121528814071316649),(1621,14765654105),(1622,1067478468093370536),(1623,12215238710),(1624,113261911916575),(1625,13208386729564038815782),(1626,1116996073896149165),(1627,128106460790951),(1628,8929264565456276480169),(1629,1067481767030907018),(1630,75264561576132708304052391),(1631,103366375415984),(1632,70428415458710739180142726),(1633,13651108587333000773682),(1634,9187577552374452469943),(1635,130307899916463),(1636,75264635363083714307678358),(1637,73146875104243433854066857),(1638,9187564044322940010673),(1639,13208337187767973437478),(1640,11812593703),(1641,129206240805039),(1642,133049028091932),(1643,13651135613328006242354),(1645,599232499111769452597506064552),(1646,4908912633630383511871285630451880),(1647,16175112368),(1648,1540348726613663766),(1649,108202661326189092844003375),(1650,50029859659792),(1651,131948911910943),(1652,72846193189353316532215976),(1653,3154370588),(1654,13824679964),(1655,9187564044323208487091),(1656,133054732320799),(1657,12765664862997775114269),(1658,1103503417291497651),(1659,136347495292959),(1660,5838921751),(1661,8412697181297912905883),(1662,8412544060560386654376),(1663,7600716159789226647583),(1664,1080983764852793371),(1665,119852807610399),(1667,62266542475461254954868758),(1668,102258474082335),(1669,102266259095610),(1670,981897973699403803),(1671,118207566995527),(1673,1121528813870317752),(1674,8043744286519219970071),(1675,75264524637584925044097192),(1676,14631002247),(1677,6863008500583537827867),(1678,614091408094853985887965339798),(1679,75263602219316446341030067),(1680,1053955568609878044),(1681,1044943976342011934),(1682,1121529912375050421),(1683,126456924520550),(1684,1080992567254687822),(1685,1080962878159519856),(1686,594245071879327059109264850984),(1687,1085496168627544240),(1688,1121529913448792245),(1689,108203104088588605979025455),(1690,128656685744175),(1691,128649974374431),(1692,7626800101776549144912080545464376),(1693,11585037195888474447901),(1694,7708172398803540702154620414967838),(1695,131953543487662),(1696,102256661979152),(1697,1121529360404586665),(1698,16107044911),(1699,981883686357368922),(1700,86445796998721719008477215),(1701,6937153602757642903437406078885910),(1702,15368314911),(1705,8929075414271926919334),(1707,6789212565475876470904),(1708,614091710584567817325323550918),(1709,708167595791018682405261402134),(1710,990912328638873675),(1711,1121529363692970134),(1713,113647956303801260178079772),(1714,127008962789574),(1717,102816686694576),(1718,74055635715979087561023695),(1719,1049465720730673319),(1720,1040450275608486038),(1721,136351992184938),(1722,316949224232528776009641082936),(1723,8486349051803691532462),(1724,1026940026280861894),(1725,8523422702080295076047),(1726,132506856513705),(1727,75264561580636308132782254),(1728,1121529913448792243),(1729,1121528813870317751),(1730,9187582062569740214446),(1731,616567288431679147526644490420),(1735,6973711531410632073382),(1736,136347495555103),(1737,10552519446561636474902),(1738,427442177175568931695280264371881933922335),(1739,14020579400460645400600),(1740,102816686710960),(1741,71032029768737871476441222),(1742,66196326490279354777616518),(1743,114856808282388700995469372),(1745,8486466158036507517062),(1746,337599989490859269897237404605286579896376),(1747,517286693199934869029998259528541598892094),(1751,1035945570160394329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577395 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c05f829919a9 0x102435d854b1086 0x219c35585670662 0x2f40d480d1095e) (w 0x93c001826104ca 0x1aec128414980d2 0x114c512427590ce 0x79c4fc873d09f2)) (q (w 0x1a943ea85670826 0x1fc451a88410e3e 0x9d40a488470f06 0x1aac4ad8281031a) (w 0x34443386cd0662 0x93c00180bd0352 0x2f6034826504c2 0xd2c1e7854f10e1))) (q (q (w 0x34614c8b670b26 0x1e2425984b10e82 0x11cc27a88350fee 0x1a1c5d786bb031a) (w 0x30ac24a4149953a 0x1a1c26f81630292 0x2a7427a847310e6 0x1f644228ba10596)) (q (w 0x2f44258849107e 0x1a413082650122 0x160453d40698006 0xc8c50540918b2e) (w 0x16041b887cb14f6 0xb841be837f0f8e 0x216c34b84970a26 0x24435d86c30cb6)))) (q (q (q (w 0xc437281b7023a 0xa745ef819d0e5a 0x1a404682b9051e 0x943e984f5095e) (w 0x1f1a05ec003121e 0x3242e984311636 0xb843e5872d14f6 0x1a4432d885b092e)) (q (w 0x13d425781c318de 0x196c2304149823a 0x2442a386bb072a 0xae414782250e5a) (w 0x9143e580310292 0x18fc05e81f90b02 0x943e984f500d2 0x17fc04840bd8006))) (q (q (w 0x70c0e282b9051e 0x14ac27a8c6f1142 0x16842df82291446 0x1a0c43386bb0d22) (w 0xe0c0e741498d9a 0x177c08685fd0c0e 0x2fc2048d75029e 0x8c41a682a3031a)) (q (w 0x12144ca83cf095e 0x13d414785930aa6 0x151c1fc80be839f 0x16040e781f9048e) (w 0xae414785930a92 0x12bc27a8c6f0386 0x23c4cb827a839f 0xc0650980c704eb))))) (q (q (q (q (w 0x208c0478a090eb9 0x2340fc8581048e 0xc043ae43058fa6 0x1cec2d085bf1112) (w 0x1f4c18282b9051e 0x21440a483cd039e 0x1a4435d89a3109e 0x168443386cf1112)) (q (w 0xc31f84af017a 0xa5c15340bd80d2 0x1d6a0a4c16b1876 0x91c410808f1412) (w 0xf3413b81f90b02 0x1df429581c30292 0x1ce20a4c889004a 0x26542c08821089e))) (q (q (w 0x1aec0a482b9051e 0x168443386970d0e 0x1f4441c8025153a 0x2f60348003017a) (w 0x2d9c22785811041 0x73e0b582a68293 0x24e413ac2751425 0x9de39c87d10eb6)) (q (w 0x91c412808f0731 0x1f5404681f90b02 0x73c14c873c811b 0x21040e1808d0c7a) (w 0x1f5401285a11112 0x1d7c6018274811b 0x16842df88890e7a 0xae414787d5004a)))) (q (q (q (w 0x1a400180bd011a 0xe545998402811b 0x15242c087cb08c2 0x1a5432d88610ace) (w 0x22a463784090d22 0x2f627a84af049e 0x73e2a884510b21 0x10c213ac3810ab1)) (q (w 0x18cc3e580c9064e 0x15ac2c784150b02 0x1a5432d88610ace 0x16d413a85130d22) (w 0x1f3427a829b021a 0x2f40e6876d0f86 0x1cb40e780910e96 0x13d4257824f0dca))) (q (q (w 0x9845ef818d0e16 0x1a431f802304ca 0x432048c003011a 0x154c37281cd04ea) (w 0x145428985670aa2 0x1b0c360869710c2 0x1db45ef818d0122 0x93c00187cd0f86)) (q (w 0x12bc046826504c2 0x18436c409189ea 0x9411880bf0532 0x1a5c35d85150812) (w 0x9454e88671aea 0x23412784f50122 0x113c05a4061895e 0x1cec47c8d930532)))))) (q (q (q (q (q (w 0x17442c088230eba 0x942d08d751112 0xc03087d30e3a 0x186046824f00d2) (w 0x219c35d81490e71 0x1f4441c802509ea 0x186034800300c2 0x113c06984db13ad)) (q (w 0x210414c8581104a 0x1b3447d88670d76 0x1843ea873d004a 0x1d02030c0690006) (w 0x9443386bb0882 0x212442284f50fb2 0x186001806900c2 0x267c4a380a51b35))) (q (q (w 0xdf43e38377066a 0x70c3e7851917fe 0xe6c12e84ba80d3 0x21842308d3910ca) (w 0x1a434886950cb6 0x12bc2a5876d0f86 0x16143e587d50fa2 0x1a4394859080d3)) (q (w 0x7440ea8bdf0412 0x152c3e887d50386 0x34e405c886480d3 0x1b042e8886101e6) (w 0xae414786210d8e 0x1f2c53d80c900d2 0x1d2c3728d0b0b0a 0x1cb403080230e16)))) (q (q (q (w 0x1f443ea87d70a96 0x34fc0d740698006 0x24608782a2811b 0xae40b78a4b0222) (w 0x1dc4377408d811a 0x21431340b58df6 0x23ec3b8844f01a6 0x262c05b85668173)) (q (w 0x1d5438a854b1426 0x1a5c05a80b9104e 0x282205ac8fb153a 0x1cd43928567016e) (w 0x2de6b18cd50dfe 0xad40e881d50169 0x34f43b040b58386 0x5bc123808f1b26))) (q (q (w 0x161405b80b50572 0x12bc4278851011a 0x16fc4448a9d10e6 0x219c35d86ab0b42) (w 0x2d601286cd11f6 0x2d439c829904ed 0x8c2d088890b7e 0x1a4012800300c2)) (q (w 0x113c2c28824816b 0x2e614c873d00be 0x9405a88470e7a 0x1842bf806100d2) (w 0x125c687846080d3 0x161408e823f0f96 0x219c48781770372 0x1d2c355865b10b6))))) (q (q (q (q (w 0x2f7c2a584af1a72 0x8c3eb87d10e5a 0x994130824f00c2 0x2d603482b70006) (w 0x159a05ec54b14f1 0x219c35580bd04be 0x1ce46148820817b 0xe541708923107a)) (q (w 0x47411f8403080a 0x18f40bb81b90b0a 0x10243558281017a 0x2a74060886710e6) (w 0x18401180b5004a 0xc1328261049e 0x2e2034c069056e 0x211c3ea873d004a))) (q (q (w 0x15fc001806100d2 0x444665406980c2 0x1842c28da6816b 0x219c35d85a10b7e) (w 0x1f6401286cd11f6 0x1842bf80690006 0x2bcc0ad8ad08007 0x2fe4030cb171782)) (q (w 0xc2c3806988fa 0x11f40308a770046 0x2e601180030b0e 0x2e43f5813711e9) (w 0x2e6001858708fa 0x1a45fc84eb00c1 0x2e431e80030046 0x2f61328cb880d3)))) (q (q (q (w 0x1a43f58aa908f9 0x1a600180b9017a 0x2e614c80c704f5 0x1c943aa844f1139) (w 0x2a1205fc74b0eba 0xde423683891ab2 0x2fe424782fd02aa 0xc03485830c7a)) (q (w 0x75426a40c18046 0x4ec12288f50a86 0x52615b81be826f 0x1a4060813b026e) (w 0xf143aa40038006 0xa64034c7610e4a 0x351a060c74b0e4a 0x18b43138bdf0c82))) (q (q (w 0x5be05f875e826f 0x2ca0d7ca7f0f4d 0x2f4c525824503ba 0x38c03441cd8b0e) (w 0x5e4090828d041a 0xb843118875004e 0x100c1ff8a3b014a 0x21ac6058409031a)) (q (w 0x93c13082650566 0x7840388395039a 0x5b449785330a62 0x1d743ab87610e9a) (w 0xf34366895b0eb6 0xc01180670b0e 0x15744368526804f 0x10a2034c11103ba))))))) (q (q (q (q (q (q (w 0xe340348a4b1a9a 0xc5e98067079a 0xc03383cd17f2 0x23fc2694027804e) (w 0xadc5fc838d0a4e 0x19c1e6802704ca 0x3572013c0030046 0x34da034c0c3072a)) (q (w 0x152c299892f08e6 0x1d82038c6cd12b6 0x1c439f87d70172 0x259452581e110ee) (w 0x19c31e85a10b7e 0x12b44c8852680e3 0x219c355854b0ace 0x34ec3b041218c7a))) (q (q (w 0x48439f87d71086 0x16fc038824f056e 0x1c6033863d0b42 0x336c1c681f712b1) (w 0x23c4b28a4b17f2 0x18f444685bd1ab6 0x19c03885850182 0xadc61881368183)) (q (w 0x1614060826104ca 0x9c001806700e2 0x23f45fc4027835e 0xc01380719322) (w 0xbf451b40278046 0x19c01383cc8183 0xea461c40278006 0x115c63982de8243)))) (q (q (q (w 0x258a09bc58508aa 0x275a0bcc11104ca 0x1d5414c816b11f2 0x6be3a587250eba) (w 0x34246ca8991130d 0x288c6ad808f186e 0x22342d085bd0b7e 0xc0bc80670046)) (q (w 0x18f42bf8581035e 0x18020d7c0270b06 0x84c0f885010c0a 0x165c2ca816506a2) (w 0x9f407a80f317da 0x1c7414c80b9089e 0x1c431e41658e76 0x8c01381af0b06))) (q (q (w 0x5ec49940238006 0x337c19b855d197e 0x9e001802303b2 0x5e44998b9f0bb5) (w 0x5e44998cc703b2 0xc011802703b2 0x34740908baa804f 0x4e411f83e911d2)) (q (w 0x176c2e381bf0a0e 0x5e44998cdf0b16 0x99405a412183b2 0x76447a8026816b) (w 0xdea001c0030046 0x292a011c2c3058a 0x13437240279526 0x1c0402686d6835f))))) (q (q (q (q (w 0x73e08e895e839b 0x7c647c86610ea9 0x1ce20a4c11d0291 0x1d72106c75b1426) (w 0x5cc2f342138f2e 0x9de100831484bf 0x143a140c0a511b5 0x6f463483770346)) (q (w 0x2b620c0c181067e 0x16aa0d1c24d0102 0x18c4009429b8676 0xc06204887e854f) (w 0x330a182c2e91011 0xc1441e430b873a 0xa72182cb5307e6 0xc8c2d5429d83ae))) (q (q (w 0xcc60eb864e865f 0xde219bc08114ad 0x11743a8434992d2 0x1624172434b8eba) (w 0x107457242e5800a 0xb9609c82e4869b 0xd463ae84631029 0x2b4a1b4c3331375)) (q (w 0x13d44a2438184ce 0xe021ccc59b159e 0x1cc51443819216 0x2c61389bb0702) (w 0x160446482e51216 0x16042c2847d168a 0x2c1a039c5891192 0xbec16f845718f2)))) (q (q (q (w 0xdb42028ac30752 0x29c20e834d0806 0x22e4039c00b00e6 0x1d5423287fc85f7) (w 0x101417f834d921a 0x1cc17d80a7083a 0xe344c6872e80e7 0xbdc1cc42fb9452)) (q (w 0x1d6c3b084af08e6 0x1cc494874b0ebe 0x2f8a1b6c58506a2 0x16142cd87330532) (w 0x118c3e4816b0f92 0x24a448582fb06da 0x16141a8890700e6 0x11f45a285811192))) (q (q (w 0xb9446485850b02 0xf841f283ec85f7 0xbee2c482fa86db 0x1aca1c0cbf91225) (w 0x219423984f50356 0x20cc4188397095e 0x8ac41b882b105a 0x6ae204859b136a)) (q (w 0x2c0d583851391 0x10144ce858100e6 0x2ed417d80a705fe 0x11944004073800a) (w 0x119440141ab8eb2 0x30341c043998eb6 0xbec053800700e6 0x119440340738b02)))))) (q (q (q (q (q (w 0x57412f43c58ebe 0x1ca12fc1bf0382 0xe344a340738b12 0xb94039838105f6) (w 0xb9623e84aa80e7 0x4fc54c83030766 0x28f2039c2fb00e6 0x13c400413f8016)) (q (w 0x1ce2c2807285f7 0x117c3ad43b39172 0x29c58943c79042 0xece039834d0766) (w 0xf2e3ac845f103d 0x1dd2039c0730766 0x1dea1d9c62308ca 0x29b21e7c62308be))) (q (q (w 0xf863cd8c8518ae 0xf96412845f0ebd 0x2fc22f8d030f31 0xff41bc40bf912e) (w 0xfa600883ab01d6 0x441fd88991369 0x9040e080be87db 0xf422c83db0a8e)) (q (w 0x160c09a83ed08de 0xf3c1e583e90afe 0xfb61a68073014a 0x110607488d5001d) (w 0x110223cc1f908f1 0x11061e580bf126e 0x110224dc5551489 0xfa41f680eb08f2)))) (q (q (q (w 0xf2c2c1857f0c7e 0xd341e7801107ca 0x160445c8073014a 0x3ac1d5899a87d3) (w 0x105c44d43ed870a 0x2cac13b8547083a 0x2c42100c201076e 0x266a13bc8e90756)) (q (w 0x8041e782770f16 0xf2c1f6857f0c7e 0xfa44ce88e900e6 0x16041a685811172) (w 0x1d844a0875e8403 0x118c31142778eb6 0x118c3ad43e99162 0x118c3af44419026))) (q (q (w 0x1b2c0944479902e 0x219443786ab07d6 0x1d84497816d06da 0xdb64948463095e) (w 0x218434886bb032d 0x28142098685127e 0x13d4257859b1282 0xdb41a8419788e6)) (q (w 0x54621899a86db 0xe5452143eb933a 0x2954094856505c2 0x1b0442d86cb10c2) (w 0x12bc239859b0d76 0x9dc22f88268827 0x9de1f283c71282 0x12ce411845f0eb9))))) (q (q (q (q (w 0xd3a25dc45f0ddd 0xe5c41b85018826 0x143e4188833105a 0xe5c41b84130b21) (w 0x150e27a88330b36 0x20122a6c4651011 0x1d822a7c75d08ca 0xe54094454d8a9a)) (q (w 0x15665248b068aa7 0x4a2280c54b0a01 0x163e2cd85911166 0x21842b3824f0119) (w 0x1aec360808d90b6 0x12bc100859b0b22 0x16d620d8b1e8b2f 0x1d822a9c55307fd))) (q (q (w 0x65a2e3c82708be 0x203c40c8713065e 0xdb422587770fbe 0x110423c83511252) (w 0x161410080731192 0xcbe1ba886e832f 0x20b41cb84731282 0xb141b8436d9066)) (q (w 0x17765ab83758586 0x177e204858506da 0x20b41cb84f51465 0xdea2f5c4af0b36) (w 0x17ac07588530586 0x10242c285df06fa 0x1fe45af45df882e 0x177e20b85df106e)))) (q (q (q (w 0x2d7c00880150c55 0x105c03985df1062 0xdd44158b568bbf 0x177c4158d2701d6) (w 0x65c1008073082e 0x17f60de8b028bbf 0x1cfc2df868f1605 0x11cc34d81c10fae)) (q (w 0x22944518513023a 0x17fe257859b09ea 0x17f2300c59b1541 0x17f62cd81c30392) (w 0x4740e0804b1605 0x1d7437b85fd13a2 0x16242cd84af0bfe 0x97469645ff8b0a))) (q (q (w 0x82c0ca84f9082a 0x9f42c985650ace 0x16fc46c86ab0172 0x124c33c867110b6) (w 0xe920cac2990b36 0x5a42f086cb0c9a 0x164c4be81e70d76 0x5a6239859b0562)) (q (w 0x2241d286cb0bc5 0x34b4325825b03ce 0x5a427d84f911ba 0x11cc0ca84b7096a) (w 0x28d442387d50532 0x20bc38f88410ebe 0x17fc39e87830fe2 0x111406180e5006e)))))))) (q (q (q (q (q (q (q (w 0xea41ff82e106de 0x162421382010786 0x65c14083df0b0a 0x2262ef846f06fa) (w 0x13d430082990e6d 0x20b43e78397095e 0x22407540e59062 0x177c237837d01ca)) (q (w 0x22610085890b0a 0x5a616382c307fd 0xffc179850f05bd 0x111c22b8455086e) (w 0x2c0a0cac1690b0a 0x17f44f080e7171e 0x111406180370e82 0x13d4239833d0752))) (q (q (w 0x1f6431786fd01d6 0x20dc42488451096 0x166c0ca846f0112 0x16142c4820100e6) (w 0x65c2ef81690502 0x9442fe80408113 0x1bd41d48445006e 0x166c237837d01d6)) (q (w 0x20e441581690b12 0x10619e883b0b0a 0x18940208457138d 0x5a4044883f1056) (w 0x80403985df0502 0xa643984041832e 0x21bc4a0836b0f8e 0x2262a584730812)))) (q (q (q (w 0x1a4417086cb0aa5 0x11bc1be85131146 0x104c22385930112 0x11cc2a5850109ea) (w 0x153c2a68927095e 0x65c0208399078a 0x16142c482010b36 0x156c1338d868083)) (q (w 0xe2407589cf0113 0x242c61389bb08de 0x1042c48201122e 0x3ac0448a4481cf) (w 0x291c56181690712 0x162410080e7083a 0x33044df40e78082 0x245c48580eb1376))) (q (q (w 0xffc5618bc8832b 0x10dc21d8195083a 0x1cc073845708aa 0x1562073c0410402) (w 0x10dc29f419582d2 0xb5c4df846f032f 0x2ff40b4819505aa 0x10407388c90356)) (q (w 0x2941e740418402 0x22e40398899080e 0x541e740e7869a 0x2cc425941958022) (w 0x22e41ca83f70252 0x29ac25941e7869a 0x39c170886f08e6 0x159435586cb03ce))))) (q (q (q (q (w 0x105c4da80eb0a96 0xd3445c859b0812 0x1cc0ca85c70796 0x162a073c3c7095e) (w 0x804020834d12e6 0x13d45c8812883cf 0xff45e242518b36 0x12cc2c3818103ce)) (q (w 0xe541d683cf04a2 0xdf41e384af1172 0xf94073846f01d6 0xf2c0398195069a) (w 0x80402085c70a96 0x72425d82f683cf 0x23434a425187ca 0x225c12885190d22))) (q (q (w 0x12bc2cd858b0302 0xd34237837d078e 0x2941e785c70a96 0x39c0f3840300e6) (w 0x10445c820107ca 0x12cc2398272811b 0xffc170808d0b0e 0x39c237837d03ce)) (q (w 0x8042e388b90b36 0x1041e383e5095e 0x39e2338b26811b 0x165a0f3c9bd06ed) (w 0xcfc0c08c6909e6 0x100c05283cf026a 0x161c073854b03ce 0x23422385010966)))) (q (q (q (w 0xf2c2e385b500e6 0x22e41e3834d07ca 0x2da12dc2010082 0x21844e686210532) (w 0x1a4c34a888911b2 0x225c12885190d36 0x100c05283cf0302 0x96c1be80eb07a6)) (q (w 0x1404259858701ce 0x166c257808d088e 0x171c1e583e5078e 0x80445c834d0b6a) (w 0x2360398041032a 0x2c1a05bc3a718d1 0xd342da8a450112 0x248420e83cb0402))) (q (q (w 0x22602088b9011a 0x13d445184ad01bd 0x2242c384b308e6 0x291c1ff837d05c2) (w 0x2c1c1ed83d50ab6 0x234490841d148a 0xf941e585c70b6a 0x10445c83c7069a)) (q (w 0xe4a020c2010b36 0x305c565408985ae 0x242c48b89bb06a6 0x23645c838d0dbe) (w 0x264c22a838b05bd 0xe3436f8917011a 0x1cc14d890b1172 0x2cb2046c8b90082)))))) (q (q (q (q (q (w 0x1e3a073c72f0912 0x80616f89ad05e6 0x96e52784890e89 0xde417989b306c2) (w 0x9ce582837684bb 0x39c1bb429b85be 0xe3420e841b01cf 0xac62c2808d0082)) (q (w 0x293c4d6848905bd 0x5a422b84550876 0xe342c282b11326 0x26d2158c08d0082) (w 0xe3420e841b177e 0x6541e5808d0082 0x33121a9c2b100e6 0x6544c9845907b6))) (q (q (w 0x97413983cb00e6 0xac41e5808d071a 0x9ce02083531326 0x100c0528a67079d) (w 0x9cc2bf85b503ce 0xac41e583531326 0x1041c68073011a 0x12242458520811b)) (q (w 0xac60f3840284e7 0x2eb21a9c08d1191 0x2345fc436b814a 0x160402081211226) (w 0x16241a9808d069a 0x106c4da89b30a06 0x6ac0208a4708de 0xd341b583b30022)))) (q (q (q (w 0x486039808d06a6 0x161421b853f141d 0x440908457136a 0x6ac1a6836b0766) (w 0xd4c046804100e6 0x1f1c2278b668243 0x29221c9c7fd0e62 0xecc00889dd136a)) (q (w 0x1cc0d5834d06d6 0xe3c1c88353011a 0x1b52020c0410242 0x2ec43e487330532) (w 0x2524270408d88c6 0x1c940b5816d0532 0x166c046874b0ec2 0x2f43f58907011b))) (q (q (w 0xf4403b84450646 0x22e403984250156 0x2d3c17a847909ea 0x48602088c91216) (w 0x11121a9c3d10849 0x2321b5c33d1396 0x232448383770646 0x2edc0b087ea811b)) (q (w 0xd4427a8121011a 0x11e42c2858108fa 0x11bc45c80410b12 0x11bc4858b648243) (w 0x48446488b9122e 0x242c48b88b90b86 0xa9a090c0411192 0x149424f81db056e))))) (q (q (q (q (w 0x2341bb84f3165a 0x16241a8890b06f2 0xdac1f4847d143a 0x16042c284c306a6) (w 0x22e402081211326 0x6e2046c0731192 0x4ec48f818b03b2 0x130c1a9836b011a)) (q (w 0x22e402085890b0a 0x23609088c91326 0x2345438b2f1375 0x232448589171326) (w 0x2e52046c1210082 0xb7c63982f5182e 0x484046845708aa 0x232445c89171216))) (q (q (w 0x35945a7408d8082 0xa9e16283688243 0x42c5e042f586ee 0x42e17e8b4b173a) (w 0xd4e04688fd0081 0xda600880150765 0x2f45fc87eb17f5 0x167c2c0847d0b12)) (q (w 0x1d2a1b5c3530082 0xdaa1cbc7c708ca 0x2134574436b8b0a 0x115416f82f9098e) (w 0x2b0c523816908ae 0x234020836b083a 0xe4e694839286d7 0xdae1a9836b0699)))) (q (q (q (w 0x1d4439880b90f8d 0xe9e09d8380874b 0xd342c4800d15b2 0x11121e1c04106a6) (w 0x149c59682b71592 0x2ec0094413876a 0x93412581f7056e 0xed46388413093e)) (q (w 0x11bc4da83c30766 0x234139807306d2 0xd342c2847d143a 0x2ee1b5804106a6) (w 0x2ec1fd83a70955 0x104237858508fa 0x16041a9808d069a 0xda409b8353069a))) (q (q (w 0xd4c1b58273069a 0x244a046c04100e6 0x10409d80bb9322 0x2ea09bc08d071a) (w 0x4dc252851f037e 0xd34020858508fa 0x1b6a05dc08d071a 0x2ea09bc6eb08ca)) (q (w 0x2341c6834d0b02 0x321449a85788177 0x6fc05a8c8d056e 0x2fe45fd813b115e) (w 0x162405d80410b3e 0x11b4140858508fa 0x16041a688c9011a 0xea407540b5869a))))))) (q (q (q (q (q (q (w 0x18420e8a8502d2 0x2ec046858508fa 0x2d4020848f02aa 0x1843b285788503) (w 0x13ac23e4353950a 0x26d46b6840506a6 0x55417e8281032a 0x10405d848f00e6)) (q (w 0xa0604680b5070a 0xd4e2cf85f51341 0x72417b84630dd9 0x27dc385436b88f2) (w 0x5ac44487c90e96 0xdac4d083530d36 0x246456c8907023a 0x167c00680370156))) (q (q (w 0x2341be804100e6 0xe9e06180bb08f2 0x11121e1c4630e95 0x22e405a833d074e) (w 0x111403e8c84874f 0x138408e832309aa 0x13d402080bb06a6 0xdf44d08691127e)) (q (w 0xf0c3e44413811a 0xe9c20983e88787 0x1cc1b5816b017a 0x2ec23c88b90082) (w 0xdc22240bd8786 0x12ac1b7891912be 0x23405e89070276 0xd4445c8041016a)))) (q (q (q (w 0x2ac0d140bd88fa 0x5ac1a9811d0347 0x11e41be807306d6 0x3ac1d883c30176) (w 0x242c05a808d122e 0x4ec0d143539172 0x2f41d88353120e 0x16242c280eb06a2)) (q (w 0xa0445c89171216 0x10405a808d00e6 0x68e5a4847c817b 0x2a140b488c11835) (w 0x10424781551696 0x2302140c08d08ce 0xa0445c89171216 0x2f605e80b5011a))) (q (q (w 0x2ec449841d1099 0xbf42478155017a 0x29f205dc0b50082 0x2ec0ca80eb136a) (w 0x104247807302aa 0x2f404680b5070a 0x32e2020c0bd17d2 0x1a3c395407382c2)) (q (w 0x1ad406185bf12d6 0x12b41fb85650672 0x244c56b8bbd02d6 0x152c20480410b36) (w 0x232400889b5000a 0xa64395408d8356 0x236434f859303d6 0x1aac35683950d96))))) (q (q (q (q (w 0x12b465b856518e2 0x149429381bf09e6 0x34054808d03b2 0x1024020859b000a) (w 0x32ec292408d8a96 0x2341c081d9037a 0x11bc4648a47124e 0x2366be83970a9e)) (q (w 0x1043a484650f5d 0xa645f283c4816b 0x24c1cc8725011a 0x1b2c46c84c917de) (w 0x1ad435586ad0c26 0x152c2e482590ad2 0x291c23789270812 0x7ac2a788c90b36))) (q (q (w 0x2eca046c397016a 0x2a405dc00d00ee 0x2f61d48a3b0806 0x104236816918f2) (w 0x5861c781ab1192 0x1112140c00b06d1 0x318403b80bb06aa 0x2ee46480410806)) (q (w 0x1a5c1198ab10a25 0x1a7c35386a30c26 0xce62cf859b04b2 0xadc1d98175034d) (w 0xd7c5298ac5156a 0x2240478bdd0af2 0x2ab429a80930a92 0x144c34886950d96)))) (q (q (q (w 0xce449388b5095a 0x2fec05d8395076a 0x166c5fc8c970b92 0x2d40f588c90b3e) (w 0x5841e284f506fa 0x234236854f072e 0x15342c4858508fa 0xaf4068872482eb)) (q (w 0x72c24084b101fe 0x137c502846502a2 0x1aec1d289a10a26 0x1b2c2df86970d0e) (w 0xe5429b86a70d46 0x7ac2cd81370176 0x13d41be8397016a 0xf14236854f08e6))) (q (q (w 0x2340b081750732 0x15342c4858508fa 0x12b408e84a6811b 0x2d412c85c88177) (w 0xb1419989b481a3 0x4dc1bb808c826f 0x20c209bc08d04e6 0x10242ee882b06da)) (q (w 0x11f4046813700c2 0x177209bc41d0b0a 0x10740468137106e 0xf9c12c8700826f) (w 0x54602084630e92 0x1d840a882f51251 0xa4c48583c308c6 0x16240468041026e)))))) (q (q (q (q (q (w 0x2c00a80a8826f 0xe1402080eb1336 0x20da0b0c0eb058e 0x58441588310bd6) (w 0x11f420e841700c2 0x5861c6837d0812 0x1d8c38081eb0d39 0x217c3a4876102da)) (q (w 0x245c48583c308c6 0x10409b81610526 0x4de2c28589011a 0xdbc222807718c1) (w 0x5861d4840307fe 0x4dc046846f0082 0x3ac072882a82eb 0x11bc1be858902ea))) (q (q (w 0x161423e806102d2 0x39604681371326 0x3aa0bac0770889 0x39441b816182c2) (w 0x5a4046846f0082 0x2b0c0b040e5826e 0x11bc020816901ca 0x1292072c137011a)) (q (w 0x187408e869714c6 0x5862cd827b11e2 0x47428986090471 0xdbc25184ab095a) (w 0x166c0b080c3088a 0x13620b0c37d0b3e 0x11044e7892f0a92 0x11e427a890b0b36)))) (q (q (q (w 0x298a17ac76106a2 0x262455685750d2a 0xbd40b083950762 0x24a43928cf90532) (w 0x1d243b081eb02a2 0x11e423180eb09ea 0x245c48583c306a2 0xdf41c480e50526)) (q (w 0x11f409b846f1326 0x1042cd85890b0a 0x5443b0408d811a 0x10414983c308c6) (w 0x4de0258c0a81cb 0x1043a4845f0f65 0x1204093819082a3 0x12642c984dd0066))) (q (q (w 0x137c0f581e50926 0x2fbc17084f31646 0xf1c1bc89b308e6 0x24fc36588d91af6) (w 0x15a435586ad10b6 0x105c20d85c504b2 0x22e42cd89930812 0x152c0a883cb069a)) (q (w 0x23425985c71242 0xd3419782768067 0xf1c23983e50a96 0xcc0308cab0b8e) (w 0x12cc490834d1172 0x2fba019c47d011a 0x1b2c4308495045a 0x144c348869510b6))))) (q (q (q (q (w 0x13d41e384af08e6 0xdf41c683e500c2 0x166c259847d0066 0x152c0a8834d1172) (w 0xce04685c71242 0x58616283351369 0xcfc0b089470215 0x64603088c30592)) (q (w 0xf2c45c816106ed 0x117c3a5422d869a 0x8b423742778f96 0x652116c08d0066) (w 0x105c0b089b5027e 0x4fe1e5834d1172 0x12a42e284ad11e5 0xbf40a8859b173a))) (q (q (w 0x4fc45c8169069a 0x14c436586ab1692 0x1845428471072a 0xd3449085c71172) (w 0x17120b0c08d027e 0x317217ac15104b2 0xe142cf83eb011e 0x41c63389b6865f)) (q (w 0x6040b480eb065e 0x225c669838d18d2 0x146427981c304a2 0x1acc30986970a26) (w 0x166c17a85670d6a 0x4fc0a883cb1172 0xe140b083c7095e 0x171c2a5803306fa)))) (q (q (q (w 0x8b41c683e51242 0x2a2019c08d069a 0x2d2c5e08405003a 0x10741a6804105fa) (w 0x97c44b413f9172 0x5441e5811d024e 0x8b62cf85ba82c3 0x93c11681610b15)) (q (w 0xb8445184ad0af6 0x156c4cd83ff011e 0xf1c4e7847307aa 0x12cc23e84f5027e) (w 0xb5c0a885c70b36 0x3ac1f2838506fa 0xf2c45c841d02d2 0x13ac09f4161869a))) (q (q (w 0x274209fc34d1172 0x328c44b812704a2 0x5441a684ad0682 0x2da116c3c707ca) (w 0x8dc2fc860f02c6 0x167c2cd812704a2 0x2de1e383e502a2 0x2df40bb81590bcd)) (q (w 0x15ec12780b7112e 0x10741e58041045a 0x23c170836f1172 0x156c4cd83ff1476) (w 0x58409f89cf07aa 0xdf41c2816901d6 0x107452382d71326 0xf2c1a688b90066))))))))) (q (q (q (q (q (q (q (q (w 0x2c0ca4033811a 0x2de67c8c94811b 0xd3209fc5810065 0x22e41e584171af6) (w 0x106c1a680e7027e 0x58609f88b9148e 0x23c3098861152d 0x281450a868b0d0a)) (q (w 0x48419184710a82 0x167c2cd88c305fa 0x6fc1d741218812 0xb84491811d024e) (w 0x6f41d7417786e2 0xc8c270816302d6 0x70c42d893f02ee 0xf1c4bb88a90d56))) (q (q (w 0x5841f284f50242 0xcc1a6858304ee 0x96420d84090966 0x22e452389210b8a) (w 0x486237813f02a2 0x8d42b381e10905 0x218417a859f0b36 0x144c34d86950c26)) (q (w 0x126c27a8921095e 0x23c54283c70c7e 0xfb41f289b50756 0xe341c4838501d6) (w 0x166c259812106fa 0x2340a883cb069a 0x486019813f1172 0x251c461833f0215)))) (q (q (q (w 0xcc2bf81208217 0x13d42c783988067 0xf141ca8549098e 0x2bb461f85790af6) (w 0xcc22380d1124e 0x159a068c24f0a9a 0x184c43082370176 0xd3c04786c70d82)) (q (w 0x31cc17c83c5080a 0xcc223859f0b36 0x2d62a5854f016a 0x6ac4da853f149d) (w 0x2ee01984570502 0x1b2c3558b410acd 0xf1405d83950252 0x115c223859b0a02))) (q (q (w 0x153c1cc80330a96 0x26d422a82df016a 0xcc22b82810356 0x26fc2638196816b) (w 0x11f42a680b5124e 0x115416f854f01a2 0x115c14081ab136a 0x80205ac5850066)) (q (w 0x115c139846902d2 0x150c41540bb88aa 0x271416f40d1905a 0x20dc3fc82de8243) (w 0xca094c41d0836 0xbf44e1413f88d2 0x20c456180d082c3 0x5a40b085850242))))) (q (q (q (q (w 0x115422b84470176 0x2d601980b5027e 0x2d205dc41d02d1 0x119c64940b58b02) (w 0x115c14082df062e 0x2d40d5803308aa 0x16142a185ce81a3 0x45c4188ac302aa)) (q (w 0x5a446081190226 0x3441c68467088e 0x2d62c080b50066 0x34605a858901c9) (w 0x2bb4267843b0681 0x24a44dd89bf098e 0x115422b82df01a2 0x232448b80331216))) (q (q (w 0x97205ac581016a 0x22e4019838d11fa 0x34605a83cb069a 0xf940308501078d) (w 0x111c259847d01a2 0x22e41a685c71242 0x26ca072c0b50066 0x4861ab83611186)) (q (w 0x184c264858704ed 0x13cc2c886c702c3 0x3bc17a89b3011e 0xb7c4da83d30216) (w 0x111c2cd838d0242 0x2342a581511172 0xd3449080330796 0x23e43aa4121816a)))) (q (q (q (w 0x16fc11a827f0126 0x170435a82590c26 0xcc2cf840910ca 0x1a7a0bbc0b502a2) (w 0x184c36582351556 0xbd42b386b50d56 0x9dc0b181eb02ee 0xd5c1b0858718d2)) (q (w 0x54445c859f0b36 0xf1c25780330a96 0x1ad20bbc0b507ca 0x166c17a856702c2) (w 0x3bc04780b502a2 0x12bc0bb82df07a6 0x2342a58191078e 0xf9449080330796))) (q (q (w 0xd342da80e50242 0x11ac05a85c71172 0x2d405f40e58066 0x3be2cd8952817f) (w 0xedc46f8ba90a8d 0x160c05f8bbb079e 0x3bc2a4863f0082 0x23f41e384af05ea)) (q (w 0x13d445c834d01ca 0x23406883e50966 0xcc22380b51242 0x22e41a6813f128e) (w 0xd3445c88ff016a 0x2fe019846b016a 0x2fe05f857f01c9 0x15e4068c3db1459)))))) (q (q (q (q (q (w 0x2fc20e834d049e 0x2d41e5808d1172 0x23c15840e58066 0x125433c8613046e) (w 0xd34019859f024e 0x2fc20e81510796 0x1492077c0b51172 0xcc48f850d03b2)) (q (w 0x3bc44b80b5069a 0xf1c2e3847301ca 0x2ba45c384ad0966 0x251c47e80330796) (w 0x22e41a680bf083a 0x273a072c041016a 0xf2c07280ef8d12 0x2fc20e88fd0066))) (q (q (w 0x39605a88b9069a 0x1041d583db166d 0x22e405f841d0066 0x18fc0728a2d016a) (w 0x23445c834d11fa 0x39605a80330796 0x161c27881350309 0xb7c08a835706c2)) (q (w 0x2152090c3db0abe 0x100c1ff808f05c2 0x93c36482df07a6 0x54444b81210af2) (w 0x394085847b078e 0x107457484ad069a 0xf2c04688b9017e 0x6e209ac033016a)))) (q (q (q (w 0x2e1c09a81d91706 0xf2c019804115d2 0x3944a3808d0216 0x22e405f841d069a) (w 0x4d6072857f016a 0x42c09a80d1139d 0xf2c1a6803301ca 0x2d445c841d011a)) (q (w 0x251c05440d1817e 0x34458f8b59133a 0x2fc20e834d0082 0x273a020c0b51172) (w 0x3ac1e983db150a 0x1074020838d0712 0xd341e5808d017e 0xce01980b51172))) (q (q (w 0x9f2020c4110e21 0x102461a408d9a1a 0x2fe1ba8b34816b 0x1294068c1571951) (w 0x29d2072c6810982 0x42e20e8a950756 0x4d61e983db0a8d 0xdea09fc17d16f9)) (q (w 0xc5c1ff4151868a 0x5de019886682c3 0x6162178d9f1045 0x30120c8ccb71739) (w 0x160c4af85831822 0x15fc1398a0f0322 0x19cc323419588d6 0xcc3a8875d0ebe))))) (q (q (q (q (w 0xe4c02686d8832f 0x19842ea88d9010a 0x304448081971b26 0x62c0de80330386) (w 0x19a444d8561022a 0x23c5d48547026a 0xc1c1db84a10806 0x257c5ce89b1020a)) (q (w 0x315c2bf84470352 0x304460281950b06 0x16944ab40858b06 0x1f4c39687d50ba6) (w 0x30443a587cb0f8e 0x160c2bf80850066 0x16946194085832a 0x117439d419789ea))) (q (q (w 0x9f414c87310e6a 0x364c2ea861911f6 0x1d7a0d5c0330cc2 0x1d443ae8725032e) (w 0x6aa0cbc0330eaa 0x100c0de808f02c6 0x4142bd83b7056e 0x15fc4af89b10322)) (q (w 0x15fc0cb8c050b06 0x1f1a0c8c5831822 0x8b63a58201835e 0x111c0ca80850322) (w 0x7640c340858b06 0x294c01e85250336 0x11ac63083d308b2 0x6462c1857f001a)))) (q (q (q (w 0x2120cac5a312ad 0x1aec0c241918322 0x9f430f86170cc6 0xa6467641858066) (w 0x116401e8163030a 0x111c630839507a6 0x65c330800d0b06 0x2140c8822d0afe)) (q (w 0x199c126403d8b06 0x21620184050a8a 0x1d8c47c819508b9 0x15fc3aa87510eba) (w 0x208a0c2c033004a 0x259c0b585a302ca 0x596330802517f6 0x59414e88c709a5))) (q (q (w 0x58c2e6861911b2 0x6146c981ab0baa 0x15fc2958085011e 0xcc28882290b06) (w 0x290429d8a8c810b 0x11ac2bf8273153e 0x9cc507808502cb 0xf42358c570afe)) (q (w 0x16944244085888e 0xcc00181858b46 0x2a3429e83e08323 0xf404281910a72) (w 0x1f642d18002810b 0x5960b280330b06 0x16942c881830321 0x1aec0b287d509ea))))))) (q (q (q (q (q (q (w 0x1f4c3968a0d0cb6 0x2143a587cb0f8e 0x160c2bf8447007a 0x1694403403d98ae) (w 0x596374845c810b 0x197401980dd085d 0x76460241839412 0xf6234803c832b)) (q (w 0xa0cbc25910d1 0x96c6d240038066 0xc3b58259032e 0x119c20e85a30e1e) (w 0x4a4204808f004a 0xb3c0b488e90f8a 0xb0c1688011002a 0xf4164800b059a))) (q (q (w 0xf6019857f0b06 0x34920cbc35b1285 0x6ae0ed8639156a 0x2eba116c0790f0d) (w 0x317c3af42358066 0x9761948a0484a3 0x9de01988cb01f5 0x345a13fc8bd04fd)) (q (w 0x1d42140c79b099a 0x1642158c73108c2 0xb2669488070b4a 0x1312166cb0b18c1) (w 0x4f425542cf821e 0x9743af42d78606 0x5f408342f58eba 0xf4c1eb8a40820f)))) (q (q (q (w 0xc0e01986ce85f3 0x1d2218bc03313fd 0x31fc3ae432f96e6 0xce61fc82468667) (w 0xf452082f90491 0x3ee01980fa8493 0x10c217cc03307dd 0xcc217433f8066)) (q (w 0xd46019842c869b 0xfd21a9c03307e5 0xcc1f843558066 0xd6e019843286af) (w 0x284a1afc03313f9 0xcc44743618066 0xdae019886a86d3 0x1b321b6c0330b41))) (q (q (w 0xcc446436f8066 0xe0601986d086e3 0x286a1c2c0331461 0xcc3b8438f8066) (w 0xe5e0198a828727 0x2d821ccc0330799 0xcc11843a58066 0xe9e01988748463)) (q (w 0x21ea1d8c03315ed 0xcc58443b38066 0xede0198a24876b 0x17a1e1c0330c79) (w 0xcc517405f8066 0xf1e0198aa4878b 0x136a1e5c033161d 0xcc4c743cd8066))))) (q (q (q (q (w 0xf5e0198646879f 0x29a206cc03301b1 0xcc4eb43e18066 0xf9e0198c5a87cb) (w 0x352a1f4c0331ae9 0xcc6c943eb8066 0xfc601985d887df 0x2aea1f9c0331ab5)) (q (w 0xcc04c43f58066 0xfde01988788133 0x3382209c0331a0d 0xcc18244158066) (w 0x10960198886860b 0x2882213c0331199 0xcc106442d8066 0x11426083c88067))) (q (q (w 0xddc1ac86be841b 0xcfa1e4c38d0a4a 0xddc54d83230cba 0x10be064859d1032) (w 0x23c332888901f5 0xc8c582899f067e 0x247c1cc44318b3a 0x10bc21883768867)) (q (w 0xe3439087610192 0x269c413873f088e 0x10ba218c8330fea 0x209c3b0873f089e) (w 0x264c4dd87210dbe 0x10c452387f51066 0x108c576442f871a 0x10be3b08cf1085e)))) (q (q (q (w 0xe62218c9a70491 0x6f41cc443b99a2 0x11562668a508883 0x115222bc26b1631) (w 0x444266826d11de 0x118e358867888bf 0x1d22232c65706a5 0xa9a05bc999016e)) (q (w 0x119e1c6837704e6 0x278a23cc48b0a51 0x23c2df824703c2 0xa6423081830cca) (w 0x99c3998753089e 0x167414987c9101a 0x11b40d285248307 0x355a241c1db15aa))) (q (q (w 0xce42a3449383f2 0x133424184930673 0x16042b182670aee 0x273407c89828943) (w 0x6fc27983af07e6 0x16042ce83c90a4a 0x103a07cc5830afe 0x133407c81db056a)) (q (w 0x24ec2bb831d13ba 0x16fc4448075058e 0xd5c32a86870cb2 0x12842a38b7b016e) (w 0x60c204857f0c7e 0x107421185810b06 0x3e6236898680eb 0x1d603a83c98ae6)))))) (q (q (q (q (q (w 0x15fc2c083f300b5 0x327c475405b8b06 0xe64207c1d91896 0x22242df805b094f) (w 0x11b405b83570cb2 0xf2449d8577099a 0x10242ce818300ea 0x12842c18581083a)) (q (w 0x19202dc57f0c7e 0x175c329835305c2 0x23e414c88f080cb 0x1d243aa8725024e) (w 0x2734032803307de 0x11b405b840f075e 0xf2449d8577099a 0xa4c1ca854703c2))) (q (q (w 0x102431f84a100b6 0x15fc2c08423083a 0x3e4022405b8b06 0xdda02dc05b0982) (w 0x4dc00b4065965a 0x24009800f075e 0x148c61281dd03b2 0x155c24684230afe)) (q (w 0x16e02d85710ada 0x1d3a03ac1db15bd 0x543ee8017009a 0x31e400580178022) (w 0x16e02d89931586 0x1eec3d788fb0ba5 0x234c2ea872b0f66 0x108423740f981f6)))) (q (q (q (w 0x113c0b2413780b6 0x1d2c3928c3d11f2 0x1d743a880f10eaa 0x2084227870481e3) (w 0xd5417488390e72 0x194c0f08547072a 0xfbc33085d701f2 0x5960d7863f0b3a)) (q (w 0x78c095812317d5 0x9dc2e680f517da 0x1754227829901f2 0x1bac3d787fd1a1a) (w 0x1c443e38d490e62 0x200c3ff87db0ee6 0x160c14980f102ca 0x2a3405b857f0b02))) (q (q (w 0x15e412789e50b3a 0xb5416889930216 0x10842aa813706fa 0x10ea02dc42f00b6) (w 0x167443984971322 0x145f040f185d2 0x283a07cc59906ee 0xe62085c4cb0afe)) (q (w 0xa643e8412380b2 0xe44085412b8e72 0x42e2178ac300b6 0x1c0a281bb1809) (w 0xae409a80f90406 0x32b40d2845915aa 0x4540ed8525032e 0x2a7c31f85830b3a))))) (q (q (q (q (w 0x3e467f41378afe 0x155c0048013001e 0x7640d585790732 0x4dc2868525056e) (w 0x1154561859d153e 0x10bc2bf810b00b6 0x46c55e89dd18c2 0x2b0c0048013001e)) (q (w 0x14ec2aa8a7108aa 0x1162004c42f0af2 0x240ed80f9832e 0x10bc02d85790aaa) (w 0x18fc16685468013 0x116454f855507a6 0x1154561846b026e 0x24133857f0216))) (q (q (w 0x16c21781db032e 0xb7c15b8196826f 0x121c057811b026a 0x11545618009026e) (w 0x10bc02d8a710216 0x3012004c42f0b02 0x11a4004410b8b3a 0x3374525400980b6)) (q (w 0x19541aa405b9a2e 0x1d6a078c0f105d2 0xe6208dc6f5009a 0x7641c686f305f6) (w 0x4de2ce8cdf04e6 0x147c15b846d0af5 0x2bb44d3846e82cb 0x5945fc837508ce)))) (q (q (q (w 0x59609b80090a56 0x60e4d3899317f1 0x49c3ee846319c5 0x276404d847303d6) (w 0x1f143f78d270ed6 0xb140b487e10e1e 0x2c1618011002a 0x2fe20c1c59d0306)) (q (w 0x594321818308ce 0x161423e858901ca 0xe6409b80090a56 0x86c66d41658b3a) (w 0x99c6c18a8d1496 0x60c233810a8307 0x14ac22f858902ca 0x269c4c941658012))) (q (q (w 0x190c1c6837508ce 0x6ee4bf8ad48357 0x1d443888c2d0f8d 0xcac39c42038e62) (w 0x1c6c09587d10eb6 0x2dc149820301e2 0x12b40d381630752 0xf542ba8a2b17ba)) (q (w 0xd0c0238445072a 0x6ec3c0800518fa 0x11bc16c8457181e 0x16142c489a718f2) (w 0x190c004852b08be 0x4dc0b281d90356 0x2b5457f8a8c808f 0x2c16881bf028a)))))))) (q (q (q (q (q (w 0x24295845f008e 0x5d2023c16503b2 0x253c0558359063a 0x11a410c8525048e) (w 0x303c61288e508da 0x99c56a84831aa6 0x76422f85850b12 0x277403a40f1883a)) (q (w 0x2dfc0a2800b11ca 0x1624023842101e2 0x24295845f0b0a 0x11e0b281d9026e) (w 0x269c61c89bb0179 0x4ec314889f14be 0x6ac02384c1094a 0x4dc0b281d90c86))) (q (q (w 0x24295858508fa 0x1d60068c60808f 0x30e44dd845702f5 0x31dc314852706ba) (w 0x2f666f84c1081a 0x33a2078c1730b15 0x6f407888e51882 0x32a405e8cdf028a)) (q (w 0x11b42bc40bd837e 0x23ac15182251706 0x14ac02380bd02fe 0x9ac60740f18012) (w 0x3c40de412b84da 0x2f410a8cdf0256 0x3c602380090a56 0x3c41cc85051229)))) (q (q (q (w 0x24541cc41378b3a 0xac20b2c0f10b3a 0x5d63fd87fd073a 0xddc48480750689) (w 0x264c05f83d306f2 0x16741cc804717f2 0xd145148bf880eb 0x149c2b98075000a)) (q (w 0x141c0d282b91322 0x4dc23e868102ca 0x11c004852b021e 0x3c41cc8cdf0c86) (w 0xf8c23740bf8b3a 0x2fe421e8398826f 0x14ac22f893b0b3a 0x1494281858a82cb))) (q (q (w 0x1084236801505be 0x91c09c8a8d0156 0x190c0788d53044a 0x24ec0ec88eb1896) (w 0xbbc2d9417b808e 0xc346c186330eb6 0x23c1ab83550812 0x7843a48267048e)) (q (w 0x19d401f80430116 0x3d45f680f304f6 0x197c2e885bf0ca6 0x113c14c83a50cca) (w 0x1d0c3a5839d11f2 0x1c943a687010eae 0x59201fc7550db6 0x5ec2af83db1326))))) (q (q (w 0x2429581830af2 0xe7a021c17904ce 0x2084525849503b2 0x3ce577858a8117) (w 0xd5c297808b0982 0x474021840908da 0x1ecc1338179190a 0x268c05c867503c2)) (q (w 0x17542eb86190ca6 0x1c541fa8299012a 0x14ac3f2881f0e6a 0x2401f866107be) (w 0x8b808e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491007),(1,16644497536),(4,136905371951218),(7,1026919682631073931),(9,1026919682631073939),(11,13826023558),(17,1695939),(18,516155),(19,8486331036855090684078),(24,516126),(25,1288155944110743574),(30,1094496220117393614),(31,75264524583541175195721758),(32,927808049665204302),(33,75264524574549373869285505),(34,1121530463808970936),(35,136905372688513),(45,5050919227134547044952727841259688),(46,68915671629080378624761991),(47,544998783004950588),(48,74962330121229603585056975),(49,1121515614361501830),(50,1085496168627699919),(51,1974335),(52,990912320115400731),(54,1049465721334325295),(56,132506655055919),(57,8929264587446643253417),(58,22747306789301114972434860997485558931588033593473),(66,131955220815950),(67,72544183090806216125177899),(68,9187568551772603138252),(69,75264524439394649360752699),(70,94908720547948935797760042),(72,103916332548265),(75,977390530680995974),(76,103915527143470),(86,14362787991),(87,1026919683100868776),(89,8892384582609375928487),(90,13959405657),(91,14362787863),(92,1414162721943052317),(93,16711868611),(94,616567288468590667664624844975),(95,9187564016284923699329),(96,132506655056079),(102,132506722099376),(104,1121528814071259303),(107,136128068440738034159215693611858126782470),(108,21269676336944938004379873687386734623),(109,12765628834200420605963),(111,1121529363692970164),(114,75264524655623515695136942),(115,74962293200719307437891784),(116,125356406612143),(117,1026937277300465858),(119,616567288431679170618871972040),(120,9187564016284923715713),(121,5050919227134621007588102126452922),(123,936862535504175239),(124,1085489020862628016),(125,1288063580369010710),(130,873790146729820294),(131,7158178969948368552070),(132,873796743799586950),(133,13825851521),(134,14905419600110310195234),(141,15435874383),(144,333516933496323013727782344449327743123630),(145,95662813724703),(148,977399330868134008),(149,9187505471139035340972),(150,10847144907794660253702),(152,8412566580757278351528),(154,1094498969097773234),(155,9187568538578396356792),(159,8486344547104015343750),(160,819750800968704134),(161,1035923583082487942),(162,1035927981128999046),(163,8929061902373466046630),(164,12416573479),(166,7302553858654636807934968194465862),(168,8634058125027982229642),(170,125908511481958),(172,12416573609),(176,972895731106586825),(178,75264524529496884518068339),(179,2170465435547780508135207559380998),(180,14497276099),(182,136347294523422),(183,8855491117552639533086),(184,10994520702001000833034),(186,12766128801387346026574),(187,27717009470),(188,132503634895017),(189,5050919227133956735631570119286913),(192,8855495627750747005067),(193,616567288468509585279213224104),(194,16644964481),(195,1053944579064430763),(196,1053937981860438154),(197,1053944578930204810),(200,16644964535),(201,1103498469489172659),(202,132504977023038),(203,132505983885488),(208,1121528813870096557),(209,8929264587998345420939),(213,9187564041576577097904),(215,102259883458591),(217,91282532736386614472073254),(221,1121496924341788845),(230,647192),(231,1053944579131260967),(243,8412710709141641486536),(247,837695371294777371),(248,14630215707),(249,282270278373146871828672757766),(256,113262180384799),(258,1089971177462849682),(259,1089973376486105234),(262,9187568552323835166900),(265,15704342607),(275,1687726),(277,918844286824349742),(278,102266997989527),(279,6936818046012461760659),(280,508965588744929342),(282,27717009467),(289,1117020814652858535),(292,569519219266561946583702241474),(296,131957099700254),(299,123617129618052973334986786),(301,74962293200719307437867208),(302,13355951674954057736271),(303,8412557572458780418214),(311,136351858475181),(313,16175112400),(314,122407908650548009959440401),(315,18740416487081879984619542),(316,1414163272303001642),(317,1414163272303001626),(318,1414163272302936090),(319,1292565532004139034),(320,75264524637600868231209134),(323,69823878640316744065187990),(324,127005338452137),(329,117660227911766),(330,960671695881713977011655163933),(333,616563056268892239941934317762),(334,132503433502889),(338,1022436975872401546),(339,9187505489833484738763),(340,132503500611645),(356,114856808354500722469601358),(357,1116991675178483832),(359,1085496168560328873),(363,1040455773166362759),(370,1089999768187879590),(371,1121523862846480534),(376,12027664488512367419398),(378,109416642166175515877695518),(379,131944684052510),(380,1540279456911474758),(384,118211593576471),(385,28186771518),(386,846824135369716858559388114966),(387,1035941177416278150),(388,8523413693231168536710),(389,111829881547431942942285874),(392,96768767647783),(393,74962293200719305290121384),(394,968375087236792467),(395,4722780864068645797914),(402,15771320350),(405,26296350451642499535708185),(406,1026919682966642856),(407,12214460470),(408,1085468127255675049),(409,1053962164874338334),(411,116010826260627),(412,604188189753717388217981264050),(415,1558296054712582170),(416,8855486620551492485288),(418,1053962173263995018),(420,8892357580805170053314),(421,104580717400684026562592794),(422,1558296054712647706),(423,14020070494803673833564),(424,1558296054712647754),(425,1540279456911376406),(426,1540278906820018198),(427,1540279456911474710),(429,1558295504352788506),(431,544998782736515128),(432,1288061931101593622),(433,4722762847470307696671),(436,4722645736836559159318),(437,4722911482202137542712),(438,28992077886),(439,27918336062),(440,28723642430),(441,1040432681274720431),(442,13960339651),(448,28455206974),(450,576493191252230170),(453,132506856317129),(455,576494839244472342),(457,940939013525417476616874319901),(459,4722852921662146830365),(460,11677450286),(464,136345415245840),(466,12765561280206010277917),(467,38689869460746876463071270),(472,4722888963654916128830),(473,4464634545523806371902),(474,1288059732078313497),(475,576524531226345534),(476,1089990970954121427),(477,981902380739747986),(478,1089988771796639890),(479,1089990970819895442),(480,1089990970954113170),(481,12483674158),(482,576493741612089370),(483,10551803352778528759833),(485,4169446089253357748241),(486,7708172342584394489531290641326106),(487,4722848401019082522671),(491,508965587134169136),(496,4722645732437975711782),(498,576493741612023834),(499,4722884429816101527578),(500,38690090848697359949873208),(501,846820508149126327687409426454),(502,73450656225275166661820566),(503,1288149344155066390),(504,1288161449186115696),(505,86446239720565742061740054),(507,4722911475605067776056),(508,119861331779735),(512,1121529363692978356),(517,122408203798455938494070850),(518,136905439895721),(521,7600896298270924726294),(522,188030850195478),(527,9187568539678377894089),(530,38690090848697359413002288),(531,26599578080276728162500630),(532,8412557571359201657000),(534,4722776344524556066838),(536,569521334997426736627015286978),(537,8892262983769765953582),(540,16309338339),(544,96768432259118),(549,1089988765688963158),(555,136903694917813),(557,34760233285634986286137366),(558,12765628834750780792858),(559,136905439977641),(560,1558295504352436253),(562,1932092624492609558),(570,194620672491619),(571,194621209362531),(572,1085495068914745529),(573,16242229475),(574,16242262243),(579,124806650757288),(585,73449032767664997121982584),(589,616567590663134074275762970824),(595,596756015381945621776511254574),(606,13282196222757367775272),(607,891425031574052344718489354278),(612,11437499272096421175318),(616,1080992019110232232),(617,1117020816129196200),(618,9150666051479267508390),(628,130305953980587),(639,4094124056),(644,113643749955257346237980728),(645,131957302050988),(646,130307833176236),(651,1121530463204958380),(653,1121523315976298665),(657,132506721910957),(671,70428415467721786926940354),(686,132503769112745),(687,134706416484532),(695,8929075413172348158118),(702,1121523865061097589),(724,14351864145614343323654),(725,1035945575932575878),(726,14499438098204019736582),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,1089990971021189321),(731,1630414672786972770),(732,1121528810917257389),(734,3514655),(735,3547451),(741,98967590600728),(743,1053941280395296874),(745,12765628834200219279389),(749,74962293200719305290145964),(754,247614002861602096447494873094),(755,1026919682631098536),(758,14647165200672710262850),(760,163425616307353245215308726278),(761,927840490828922958),(765,3547439),(771,14942313105852063088706),(773,114363102060679),(774,16107184152),(776,86744670587742212663328790),(777,3547447),(780,3416379),(781,117570471175457090184601610),(785,80273610948638),(788,15571148995),(789,1080944184179867760),(790,98967590600732),(791,1116972981198831736),(799,15705358563),(801,1121528813668868272),(802,132503701938349),(804,3514703),(808,1121529364296949929),(809,3449175),(811,3514711),(813,3383643),(814,2842911),(816,119850727104539),(817,3514715),(819,136355079839911),(825,62127843434526),(826,11585073225236054728730),(832,75264524642109965081100456),(833,3416427),(835,3481963),(838,1288077325875011610),(844,7489792475123534782486),(847,1666398390298755122),(848,3449203),(850,916150591401302634678472015922),(852,118761216123083),(855,66526426882078),(856,15975159621249294188566),(859,2596373760651725951946609912168479),(860,75264635363083714307678375),(862,8412539555311223431340),(866,1053900590880645147),(869,3383667),(881,8486484121854260568154),(915,12618090910408166268998),(947,783706608773414958),(949,819735405792378934),(951,837749804301860922),(954,927821796849270862),(956,963869287847886934),(959,1414180314733232157),(962,12550791341),(965,114363102503051),(966,117651435413527),(973,136904768684215),(1013,74962256293718160435437736),(1066,31435871654542306642878486),(1067,13893189833),(1068,126450682683423),(1069,3383655),(1071,9187505488733436240066),(1072,3449209),(1081,3481959),(1086,74962256293719262832951494),(1088,8412692695292820635842),(1089,113813212455110),(1090,56826413405907541311045770),(1092,3547423),(1093,91277699689437103546294314),(1096,13208918209852317950050),(1101,136355885252793),(1107,6936818040514165268627),(1109,132502896615594),(1110,132506990739663),(1111,1044962122311065775),(1114,1121523865262686420),(1115,3449143),(1117,1121499123834814637),(1118,2580767),(1119,16242204859),(1121,1040449725382910154),(1122,579425459663930110100766802054),(1127,134706416525492),(1129,3209985700644520189978),(1131,1040432131183337622),(1134,14315123807345938333762),(1137,11437499272096421175334),(1141,132503769120943),(1146,127005875372207),(1148,6107389979),(1149,3416411),(1156,1035945575462789254),(1159,12483674175),(1162,132506990280751),(1164,127005875364010),(1165,8929260079443331440723),(1166,15503745190),(1167,1085481321395232934),(1170,113251778232337),(1174,1053905541636317214),(1175,1089999759597133854),(1176,1117010367546597430),(1178,134702658117778),(1181,16711983288),(1182,132505715417264),(1187,118211460325511),(1191,130307833036972),(1194,102816149790893),(1196,4908912639373555927299068930474130),(1197,3416435),(1198,837719562362544155),(1199,1053944579131490442),(1200,837770697841705132),(1204,8892357580805304344770),(1206,72846414752945833545949355),(1207,13208332681418425950255),(1208,34156102421708652494954522),(1210,129207314800838),(1212,13651108582383788974135),(1215,12685009069),(1216,11745444009),(1218,117660226895895),(1224,16174948399),(1225,132505916866767),(1226,1711429987989159996),(1232,1657386792460615728),(1233,3449191),(1234,127008023109834),(1235,1026942225773822146),(1236,98967590600720),(1239,96768768565387),(1240,118761685573767),(1241,74962293209726508034818248),(1242,1026940026482163906),(1244,38689574245281106435366974),(1245,1121521666105114818),(1246,1026942225236975816),(1248,113643749955257344492765209),(1254,12482723887),(1257,122105197404640455812202525),(1258,1914089222441615402),(1260,132505044336838),(1261,73450729886136926427553966),(1262,1085492868750647490),(1263,1121529363693240532),(1267,1026919682631073959),(1268,8412526040113757872262),(1269,119310837670039),(1270,113812742299787),(1271,1094495120471548054),(1272,40047760303843396544525760412719300802),(1273,100059182391327),(1274,100067235512351),(1277,102816686661805),(1280,10551947485560401289245),(1281,136903627784342),(1282,1630365194696540234),(1283,1121528813870252208),(1284,1288079525166702614),(1288,134706416476340),(1290,1040449725517127830),(1291,13356379571894910541866),(1292,12617908281),(1295,1666466567536140370),(1297,15704342575),(1300,16174932170),(1309,118761685926023),(1310,1026937277166207170),(1312,69521204589670402503540930),(1314,75264635363109006095343816),(1315,136903963369680),(1317,8486331036855090659496),(1318,133602676686911),(1320,136904768684201),(1321,15906570445),(1325,14630469679),(1326,4280153591239116816464),(1328,1040455772629491847),(1330,1121530463808970968),(1333,129206576603341),(1334,1080992019110232231),(1335,75264561576132708304060583),(1336,136905506881717),(1337,846777896760860839),(1338,75264118741673954950840514),(1343,16643981359),(1346,1040450275608510671),(1347,1121528814205984976),(1349,131955691249870),(1350,136905573990583),(1351,11811659833),(1361,11437373169657520111647),(1363,1292583126337576989),(1369,14020102020550821240924),(1372,8929206035155875692742),(1377,16711983320),(1379,1089975025887764626),(1382,316947410474810426097557692478),(1383,13355951674954057474095),(1386,136901815623856),(1387,8560329705972183711912),(1388,8929061901822569136274),(1389,1040456872678252694),(1390,136905574121529),(1392,9187505488733838868674),(1393,1121523315976560841),(1395,70126220951343373106135234),(1396,9187568547375831818456),(1397,75264561580636860640370904),(1398,1121529364297220297),(1399,75264524660127665212825794),(1400,616567288431679148076333121704),(1404,968376736504135827),(1405,1612416766616059942),(1406,1121529912375042229),(1409,117109666349102),(1410,136903627743435),(1411,616567288431679170618536394952),(1414,1116992770998689846),(1417,1026938926433222791),(1418,75264524646595972656660652),(1422,9187564044322335940742),(1424,118210788769875),(1425,13208413748962376736809),(1426,911199133549168778855748345964),(1428,14362001455),(1430,1085496168627699915),(1431,130306088231117),(1436,1085495067505270953),(1437,1121528813870399654),(1439,120410684907718),(1441,13208332681419164295238),(1443,1089990971155439762),(1445,1040450275608486035),(1446,1040449725315375251),(1449,12618090910408166268950),(1450,968382784086392978),(1453,14362722390),(1454,136901815558313),(1457,116009685147786),(1459,14020102016151365050397),(1460,11812593707),(1461,14942159963120948469778),(1463,113261911916591),(1466,222109000056931),(1467,1666398390298886226),(1468,9150666051479267565734),(1470,1035927981598785670),(1472,1044962122311000233),(1473,1085496716772638891),(1474,8634058125027915120778),(1475,1049465169229701254),(1476,1040428282691272873),(1477,851283146125410358),(1478,11585037213481465929757),(1481,1026940026482221263),(1483,1103514961828012178),(1484,15771516958),(1485,1914089222441812010),(1486,7969961822627082592394),(1490,16174669994),(1491,70428415458710187276583046),(1492,873796744135131270),(1499,1040432681274695830),(1500,873794544776331398),(1504,1040455773166624934),(1505,69823804979453883109982342),(1507,1080966169043017775),(1509,15369437304),(1510,1878064824006098994),(1511,75264524655624065786445995),(1513,132503702012077),(1514,12349464749),(1515,1044962121573064870),(1516,128107534688406),(1517,8892294512816187367510),(1519,837768498281513018),(1523,1035947225669755014),(1527,13651113095330943262770),(1528,16107044943),(1529,102259883458577),(1530,12482895930),(1531,647215),(1532,1687599),(1535,111225898279992691517685777),(1536,113262180548635),(1537,131953878499355),(1538,13825851454),(1540,68915929865480813361356946),(1541,98967590600734),(1543,8412526042313250930856),(1544,12483739711),(1545,56826413423925238221193362),(1548,8412566576908987654312),(1551,100617059385479),(1553,127005405601961),(1554,1085496168627437740),(1558,3209999204295301636121),(1559,65894427117316265315844242),(1566,12322906976431257542726),(1567,1121514518809747640),(1568,1121521663957368967),(1571,133049028091920),(1572,5301985304),(1573,132503299317935),(1574,56826413423925238221193367),(1575,8486321992267675230262),(1576,127005338452103),(1577,1121528813870244016),(1578,8412706208291061620930),(1579,14832845001),(1580,1080966168439021595),(1584,972895731106365586),(1585,127005405601927),(1586,1044962120163614886),(1587,96768768532615),(1589,9187577558973266985127),(1590,6789226075725338370219),(1593,132506856513737),(1596,8892357585203820658882),(1597,10588949045255738941466),(1600,11585037196439035723823),(1601,128104917229737),(1602,136901480038566),(1603,11745468586),(1606,1117024664621293736),(1611,131955691233486),(1612,1116996623987441784),(1613,1103483076057931942),(1614,9039854957905986379926),(1616,9187451444436852465814),(1617,15637799081),(1618,2028404384168122559704495900844050),(1619,1053962173465305226),(1620,1121528814071316649),(1622,1067478468093370536),(1623,12215238710),(1624,113261911916575),(1625,13208386729564038815782),(1626,1116996073896149165),(1627,128106460790951),(1630,75264561576132708304052391),(1631,103366375415984),(1634,9187577552374452469943),(1636,75264635363083714307678358),(1638,9187564044322940010673),(1639,13208337187767973437478),(1640,11812593703),(1643,13651135613328006242354),(1647,16175112368),(1650,50029859659792),(1651,131948911910943),(1652,72846193189353316532215976),(1653,3154370588),(1654,13824679964),(1655,9187564044323208487091),(1657,12765664862997775114269),(1658,1103503417291497651),(1659,136347495292959),(1660,5838921751),(1661,8412697181297912905883),(1662,8412544060560386654376),(1664,1080983764852793371),(1673,1121528813870317752),(1674,8043744286519219970071),(1676,14631002247),(1677,6863008500583537827867),(1679,75263602219316446341030067),(1680,1053955568609878044),(1681,1044943976342011934),(1684,1080992567254687822),(1685,1080962878159519856),(1687,1085496168627544240),(1688,1121529913448792245),(1689,108203104088588605979025455),(1690,128656685744175),(1695,131953543487662),(1696,102256661979152),(1697,1121529360404586665),(1698,16107044911),(1699,981883686357368922),(1705,8929075414271926919334),(1707,6789212565475876470904),(1711,1121529363692970134),(1717,102816686694576),(1719,1049465720730673319),(1720,1040450275608486038),(1721,136351992184938),(1723,8486349051803691532462),(1724,1026940026280861894),(1725,8523422702080295076047),(1726,132506856513705),(1727,75264561580636308132782254),(1728,1121529913448792243),(1729,1121528813870317751),(1730,9187582062569740214446),(1731,616567288431679147526644490420),(1735,6973711531410632073382),(1736,136347495555103),(1739,14020579400460645400600),(1740,102816686710960),(1742,66196326490279354777616518),(1745,8486466158036507517062),(1751,1035945570160394329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577395 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c021893b01e5 0x18a4004852b008e 0x28244ae40f38982 0x287c25140f581f6) (w 0xd5420482e114ca 0x175c4ad865316a6 0x3cc05b80f50baa 0xfc1ef859d0982)) (q (w 0x3ce004839d008e 0x5d417484610e71 0xd420d3c39d07be 0x264c4ec84470646) (w 0xd5420482e1034e 0x175c47d865316a6 0xe7407980f50baa 0x24023803f0b3a))) (q (q (w 0x11c04587ca81e7 0x19942df877e8117 0x1bfc123846103c2 0x2dc4c2809504ce) (w 0x22c1ce80f3011e 0x11c00483df007e 0x11b402584a6807f 0x99c0bc8043048e)) (q (w 0x204437682930ea6 0x2a32045c03f0b3a 0x92204ac267193a 0xf544ee8c7903ce) (w 0x5a42bd85790982 0x3ce20e8aed1586 0x3e60b480f918f1 0x264c0d3c0f11809)))) (q (q (q (w 0x3cc15b80f907a6 0x10742018ac3012a 0x14ac023859d0116 0x2fc620408b8012) (w 0x15d42bc851f0152 0xf4c1ea8a47151a 0x1ec1e083bf05ba 0x24295804707f2)) (q (w 0x10c14940958116 0x14ac0bd81648087 0x76407882670012 0x59420e83fe82cb) (w 0x2b546a9813b060e 0x337c32180f104ce 0x2fe41cc81d918ce 0x22c004852b0b3a))) (q (q (w 0xf6c5464165812a 0x9cc0ec80f101f2 0x3e60238993071a 0x15e400982b7017d) (w 0xd1416f812108ae 0x2a40068377160a 0x28ec22f80f90306 0x315c1ba80950116)) (q (w 0x264c575847b008e 0x14ac0b2838d04e6 0x10e01f80430012 0x1f241bb844f0d31) (w 0x10c20e87330ea6 0x22c0478165071a 0x284453a4043807e 0x60c475822501f2))))) (q (q (q (q (w 0x117c1338d83151a 0x1074004852b15da 0x1ecc63d83c68117 0x1f2c06382990116) (w 0x1cd440687150eaa 0x2401f80430fca 0x2f4072403f808e 0x15ec2c382b708fa)) (q (w 0x3182021c41d0982 0x2f4c09b8403114e 0x1d2045c41d01e6 0x161c04582b7032e) (w 0xe344a380f91326 0x10c20e8aed1586 0x11c004852b007e 0x3cc15b81a680eb))) (q (q (w 0x1674021807514ea 0x2bb40b4803f008e 0x10e20e80090a56 0x33bc1408ccd19d1) (w 0x10c1338d830f36 0x14ac20e845f1586 0x229a021c03f0012 0x2ac009829f11d6)) (q (w 0x10a41238c8500ba 0x99c2dc86511276 0x22e1bc810a80eb 0x2bb42bd89090a3e) (w 0x15ec577847c812b 0x24ec2608681123a 0x11b45f3808a817b 0x1d422f8141017a)))) (q (q (q (w 0x24295803f0086 0x1d40a080bd012a 0x24295845f0086 0x2212045c03f0572) (w 0x11c04580051a32 0x116a045c03f17a6 0x14ac3aa875b125e 0x109c67286ee812b)) (q (w 0xb842ce80950096 0x161c5948bf906f2 0x1142bc840908da 0x22c0f08d570436) (w 0x1d405b80470ac6 0x2f4c2ce83990086 0x24295845f007e 0x28041ce8aa68117))) (q (q (w 0x351c605862d012b 0x22c14f8b8b0ef2 0x10c03a804708be 0xfc5e980090a56) (w 0x2b0c23684788117 0x32b448a40bd8912 0x2bc67d828c81e7 0xacc05e80f3017e)) (q (w 0x22c136826b056e 0x1d4023859d0732 0x24295803f0086 0x11c0ec80f0808f) (w 0x14ac01f804300ea 0x169469540438012 0x22e136826b008f 0x1d7c3de8095102d)))))) (q (q (q (q (q (w 0x211c2d288250e7a 0x10c2c185890b4a 0x161c0688c64812b 0x23d41cc40bd8982) (w 0x15e205fc1c30392 0xb92068c2631936 0x7dc18a40f18b0e 0x1400680aa81e7)) (q (w 0x42e444836c81f3 0x1aea090c79b0005 0x5ac1c2413782ee 0x5ee5c2837a82cb) (w 0x91c09c81fd0209 0x4ec25541058496 0x65e010817a8307 0x234a0d3c39d062d))) (q (q (w 0x21120f3c1eb018e 0x19741ad420388e6 0x117210ac0c91402 0x130431442498cc6) (w 0xd401d83648503 0xfbc07a87ca806b 0x84002815081eb 0x2841c74151963a)) (q (w 0xace32b83548563 0xdba166c1370b25 0x36c06b42d1979a 0x23ec226844906b6) (w 0xdbc4dc82eb05c6 0xec206bc3290d6e 0x138a06dc48508fe 0x35a171c0ff0206)))) (q (q (q (w 0xe7435b80db0576 0xca41b7868305c6 0x36e06483b481af 0x34c2171c9d50701) (w 0xa843bc42e584d6 0x9ac15c42eb853e 0xbee343838085df 0xb3627a85a50599)) (q (w 0xc1e376804d0ea5 0x2032186c2ad0ea5 0x204102431d8b12 0xd0e2c382928103) (w 0xc721b2c2e1074d 0x1c4c3a9873301b6 0xa4c3d883710b7a 0xc363d885a5061a))) (q (q (w 0xc763bc8bdb1845 0xe460df851d0949 0xc765ed89550639 0x206c260857704d6) (w 0xc76110831c873f 0x2b9c1ec896900c9 0xa4c1cf831d1a26 0x206c26088110fc2)) (q (w 0xa4c2c3830d102e 0xc340ec8816863b 0x5da1d7c1bd073f 0x93c2b386ab00ce) (w 0x309425682eb11d6 0xebc0b9839f059e 0xc742d1844b0686 0xc7618688170526))))) (q (q (q (q (w 0x158c0bf81730bb5 0x205c1498ba503b2 0xdc218ec31d061a 0xbac15c43438c92) (w 0x5fc0b98ca90256 0x7640de81d91022 0x205c149831d1036 0xbae14988bf061a)) (q (w 0x2d6a186c25906d5 0xa4e149858305d6 0x6f2171c32905c5 0x168c3b142eb92da) (w 0xe74194835a863b 0x1d443aa875d0ec2 0xe7e232837086d7 0x152c1db43af85d2))) (q (q (w 0x291c20e8430876b 0x34ac10e82468793 0xa8409788310852 0xa3411d89fa87c7) (w 0x91a11dc3e302e6 0x8ec2148d2b04c2 0x205a11dc12f1062 0x69c18b82e11642)) (q (w 0x99c0c24317874e 0x161c1238841062e 0x20942c1844f108e 0xc5e061883b01c6) (w 0x34ac18b82610209 0x20c43f987850852 0x1cf4097813b023a 0x29cc11741058476)))) (q (q (q (w 0xc5e13381908477 0xc5c0018cbd048d 0x4ec082859d0b06 0x97a18bc24b020b) (w 0x20c418b81f5020a 0x34aa082c105049a 0x97a126c26104ca 0x454082823f1062)) (q (w 0x7d4604424d849a 0x20c40df824503fa 0x209212fc24d0fe6 0x29c315431781ae) (w 0x89469543e3814a 0x91409786b90476 0x4143f98ba90c56 0x8ee126819113f6))) (q (q (w 0x10a46048d8f16b9 0x1c00e824503ea 0x20c43f989fb0476 0x8ee0c8824d020a) (w 0xdec42b83fb160d 0x1be402688071b46 0x156c2ab828d0072 0x27ec35c8d2b053e)) (q (w 0x97c120813b025e 0x8ec002817d0ebe 0x20c4082824d0322 0x91c0478360820b) (w 0x4143ea8221126a 0x98463581908477 0x3e420e879a849b 0x175c4d18495095a))))))) (q (q (q (q (q (q (w 0x93465e823b048e 0x3408e883b04c2 0x220445a40f98322 0xba425682e1100e) (w 0x268c40b84950932 0xd8407c85d707c6 0x32f4123808f0e7a 0x99c6c386b90ab6)) (q (w 0x1f5441887f30322 0x20ec4238473020a 0x2104082858b023a 0x416227873a81f3) (w 0x1d5211dc2fb09c5 0x97e39383531a2a 0xe1217dc6b106d9 0x22f405c438583d6))) (q (q (w 0x211c004884a87df 0xc21fac5a50b46 0xc8468f43f9855a 0x7fc20084d105aa) (w 0x74c057440f83ea 0x7d419881b903a7 0x42405d80aa8373 0x94452e40bb83fa)) (q (w 0x1d543af8725089e 0x108e11e8d6a8213 0x108c6a180f1081d 0x29c12081ff00ea) (w 0x1d611e80bb003e 0x29e3af82510a29 0x208a05dc17d0371 0x35fa078c82717de)))) (q (q (q (w 0x2ec0fa81ff041a 0x90403a823d1276 0x6e623683788177 0x3c629a839d01e1) (w 0x291a106c3d5077d 0x33d405d80ab0112 0x18c2bc819305b2 0x7fc0fe8075000a)) (q (w 0x8342bc4089847a 0x18c2bc4193968e 0x2ac0d18bc0841b 0xa0c15c815f081e) (w 0x2ec00281ff0802 0x8f412080750112 0x100203ac1fd03ea 0x32f2044c269099a))) (q (q (w 0x9a4044824b050e 0x1d40fa81ff015e 0x2be047838e8113 0x33f205dc0250859) (w 0x68e2b182671796 0x23c12381e10789 0x7fe1ba87dc83fb 0x7e42ab833915f9)) (q (w 0x15b419c423d84c6 0xa1e14087f284d3 0x1dba19cc09b06a5 0xcec19e895f003a) (w 0x3ac3c5433b804a 0x1e4c3ce8b030456 0xdc48c8da28457 0xc9c25885e486eb))))) (q (q (q (q (w 0x126400d839d0736 0x216c1a6833f092a 0x113c16486bb0cb6 0x1ff406184730e62) (w 0x162414685491012 0xa7c12688050b06 0x27ec40185f30b0e 0x1e54403813b025e)) (q (w 0x47403382af0ffe 0x25c0dc424d8062 0x2c1c20f8ba6812f 0x7409d80970242) (w 0x1ae42ad82c98006 0x162415c80031a7e 0x167408c829f0b06 0x1d9a193c23f00ce))) (q (q (w 0x29bc263813b0456 0xc9c2c1800301be 0x19c157859d00ee 0x90411f824d0062) (w 0x4ec04c422b803a 0xc06f8a6f02b6 0x8ac2c1828d053e 0xc403382af0b3a)) (q (w 0xa1404cc23f0482 0x6d40cd81de82b7 0x2640ad82b902ae 0xa04cc067047e) (w 0xa0adc59d190a 0x56a0cdc59d00ea 0x182a04cc19b0132 0x3024068806310be)))) (q (q (q (w 0x1f140ad81bf00f2 0x243c01287c70f9e 0x56e2ce80030132 0x943e7833b0591) (w 0x2b540da855b0aae 0x19c13386b9044a 0x66e487859d0006 0x2945d38be70241)) (q (w 0x741bb83790336 0x89456a81b50276 0xc03382670d72 0x156c075890f0b3a) (w 0x1ae401287cf0f8a 0x243c2ce800304ce 0x2f545ef40a580ce 0x99c0ad812f014a))) (q (q (w 0x243c01287c70006 0x266000859d0132 0x92c123821b14dd 0xc1338cc9176e) (w 0x4bc21440a58b06 0x56e125824713f6 0x404c80670149 0x167400140a58b3a)) (q (w 0x127c06f419b8002 0x224087837915e2 0x29340fa8b0301d6 0x66c133824b048e) (w 0x2943ca879d0f26 0x404c8067055e 0x361a052c59d0062 0x2edc123821b0a7a)))))) (q (q (q (q (q (w 0x243c00182671992 0x19c04c8001014a 0x14f465e40998b3a 0x92c1238cc9176e) (w 0x1cc2052c00304ce 0xdc42de87c706c2 0x29404787510132 0x8f44bf86bc8337)) (q (w 0x24ec2bf85810c7e 0xc13382b911ea 0x1ae41128d8683bf 0x23d415c81df1aa6) (w 0x22020efc00304ce 0x2e9c162812117ce 0xc133893b0b56 0xb246ce83408457))) (q (q (w 0x8ac18a80970242 0x1ae40da8d870ab6 0x24ec00e82410276 0x8ae0ea800304ce) (w 0x3440dc801f012d 0x8ac642814700f2 0x3a204bc00304ce 0x124c64286b90aae)) (q (w 0x77c0ea81d1012e 0x24ec2b180a50336 0xdea04bc00304ce 0x2e3436c40a59106) (w 0x186437286f70dde 0x5bc1f985d50096 0xe642c0857f011e 0x5be24f81b881d3)))) (q (q (q (w 0xc1338a8d0aee 0xb841cf8b288337 0x10241ec81b91af6 0xfc20dcc08f0732) (w 0xdc434885bd0a32 0xf5454281df82ee 0xde4052837d05be 0x48425684c7093e)) (q (w 0x70c013819b0372 0x90400182671276 0xd843af41b98046 0x3ea115c73d0faa) (w 0x14640e486db18b2 0xdc434885bd0456 0xde41be839902ee 0x3ee09084ad093e))) (q (q (w 0x10840cd80e90abd 0x3a6001808f01f6 0xae407480911495 0x90400182670372) (w 0xc6c2819a8123 0x7404881110286 0x3a61f783608123 0x1084005801f1101)) (q (w 0x24ec49a8a8d041a 0x321403c812184ce 0xa048c0910006 0x1bba090c0790242) (w 0x1b644b8844f0b02 0x316402586f90dee 0x1d720a1c2f7178e 0x1864640827b0d8a))))) (q (q (q (q (w 0x27340cdc1b30bee 0x78408e828f0286 0xc20e8ca08287 0x6e667587248367) (w 0x27340dc82990335 0xf9211ecad50386 0x26140cd808718b2 0x269c22282a701f6)) (q (w 0xcdc03e8ae30b16 0x81c65e847d002a 0x8f414782190286 0x92c08e83991276) (w 0xc133824703c2 0x77a00ac0910366 0x12b424f837906fa 0xae414783c4810f))) (q (q (w 0x273404381c318b2 0x357c0d981e10732 0x54123857f197a 0xc13380910496) (w 0x26404b839917f2 0x4440ab8960802b 0x3602043c265021e 0x43c1518ad502be)) (q (w 0x21c6428111028e 0x21e00a818504ca 0x52048cce70731 0x2f540484097830a) (w 0x1e6a048c2670ebe 0xf8c5d389090632 0x3ac0c081b506f2 0x156c12380f915aa)))) (q (q (q (w 0x4e410d8557044a 0x99c49d86b90276 0x23c07440f98fe6 0x99c642824b03c2) (w 0x31ac42f8d6e81d3 0x3e46c28a8d0aee 0x99c49d875f01d2 0x244695873d0fe6)) (q (w 0x21c04c88070faa 0x29416f4087812e 0x32141908a6c8123 0x25e0fc8a7105ca) (w 0x5600a85a5010d 0x168c67b4087807e 0x168c16540f9863a 0x21e04380f881f7))) (q (q (w 0x99c64281210495 0x2562043c0870006 0x86c17380450a3e 0x99c12081f703f2) (w 0xddc2728b2c8243 0x156c4b48a870287 0x9c6668287008a 0x99c49d85110242)) (q (w 0x8940228a4a8243 0x99c0908ad50432 0x740d089e8808b 0x542090c2471496) (w 0x14942bf8581070e 0x148c0d081a500b6 0x158c56a81211aae 0x279a02dc2671276)))))))) (q (q (q (q (q (q (q (w 0x99c49d805b03b6 0x50c2904045808a 0x1141c683790cce 0x5404c8399010e) (w 0x12c1d08b28808b 0x540bc804480b7 0x21e2d1880a808b 0x26460241218006)) (q (w 0x7f41c74045808a 0x312c05782468287 0x300402282670132 0x306400a80030ea2) (w 0x337c0018ad502f2 0x2be00a804503b2 0x2bc00a803f0241 0x334121891e807f))) (q (q (w 0x9946078267071a 0x2be0ec8cdf04c2 0x76466f81110d79 0x24f418d89f0828f) (w 0x140c66284d305aa 0xe3429280cd19be 0x2a34134858a82a3 0x54431f83130356)) (q (w 0x51c6078c4b044a 0x3340ff8525034a 0x2bc47588f5071a 0x1140ec8cdf007e) (w 0x350c2074015802a 0x99c56a8d7713b6 0x2ac61f8b06807f 0x162411780630326)))) (q (q (q (w 0x32fc04b855b036a 0x4e409d89e9053e 0x1d4122812f0d72 0x99c49d89fb02b6) (w 0x33600a8191008b 0x12c37c82310ded 0x12b4237837d0212 0x157c06f88cf07b6)) (q (w 0x37e1cc85491b0a 0x31ac546806d0aed 0x99c04c839901be 0x64406685870b12) (w 0x1d4125406d802a 0x3361338075990a 0x160c00a819100da 0x160c00a406d802a))) (q (q (w 0x229c0318d8281bf 0xa7c65f88eb004e 0x91c06f865113d2 0x3342dc808900ba) (w 0x1b400a82671276 0x18e2d18c98804f 0x17445380710155 0x7d412282471aee)) (q (w 0x2f4c03180fb0232 0x2cc2b7405d8006 0x174088855d03ba 0x9c04c83990b0e) (w 0x176036801517a6 0x23ac03182850661 0xc036801500ba 0x2bc090405d804e))))) (q (q (q (q (w 0xa031c02700da 0x174031839901f2 0x542c180270132 0x1d7c4d0875c802b) (w 0x1762668526804f 0x4a2031c48b1959 0xaac445406d882e 0x2ae0b48b9c80e3)) (q (w 0x2902057c2731365 0x2b0c57440b382d2 0x37e0b4853e819b 0x9da07dc2d50935) (w 0x169c2124109855a 0x4861ef825e8223 0x3ba094cac3160d 0x22c0c240ef9586))) (q (q (w 0x2f614080bc8117 0x3ea097c5a707d1 0x168c1da40fb85ba 0x51e00283748273) (w 0xa0a8c4c11629 0x168c6c8415b863a 0x56e001815b002a 0x1d0441485d31089)) (q (w 0x5e62d186fc82d3 0x6064d4804d1815 0x520c8c1a302b5 0x68e2d2819b97e2) (w 0x520d2c5a50e79 0xebc08d41ab860e 0x102400a81a30356 0x31aa08dc15b083a)))) (q (q (q (w 0x91c1258cbd0a7a 0x56c133811b011e 0x57c1518ad48237 0x134404b81ab821e) (w 0xd9c64b831f0252 0x56c133857b002a 0x6ae0d5815a8253 0x4de14781370b29)) (q (w 0xae40e88bf70785 0x25c0d58191026e 0x2a342a480150346 0x111c0ad82670af6) (w 0x25e08d812908de 0x21cc0478ccf0065 0xe04123811d0b7a 0x361c10d80d106e2))) (q (q (w 0x12b454680150346 0x25c0ad82670af6 0x13400a40338236 0x31c14c8142812f) (w 0x68c13380970db2 0x10dc62b409782b6 0x1d3c52383c901be 0x158c5e580970ea6)) (q (w 0xcc133857b06ce 0x540ad811b0252 0x6ba019c01517ea 0xcc0188015004a) (w 0x23ec1c983248067 0x5dc1b786bb0c32 0x1c940d1857f0ec2 0x25c1eb875c812f)))))) (q (q (q (q (q (w 0x66c1bf8033017e 0x2fcc00a804d002a 0x13b44af4097802a 0x27ac0028c1f0956) (w 0x302449a80d1041a 0xdcc5db88f500f2 0x9448787c50276 0x158c5e5801506ce)) (q (w 0xf0a03cc15b04ce 0x1b6c074813b17f2 0x1e404b86d90dca 0x56c00a83670066) (w 0xd9c5fc86e08067 0xcc03a813b002a 0x301203cc15b04ce 0x99c01980750276))) (q (q (w 0x25e00a836702b6 0x22ec56a829f0321 0x13401840bf82b6 0x1e600a8079012e) (w 0xcc0ad8045007d 0x160c537403f80f2 0x1d403c803f053e 0xce0ad82670066)) (q (w 0x54201fc1d10375 0xd9c0ca40458342 0x1e60198067002a 0x22201fc03f02b5) (w 0x99c2b18bcb0b72 0x3012044c15b0066 0xfc00a836700ce 0x2b5410c80890546)))) (q (q (q (w 0x560ad803300f2 0x149a022c2810089 0x1e4019879b08da 0x2e0c0c5406782b6) (w 0x2a34106846d001a 0x2fc0c88225037a 0xcc03384cd163a 0x91400e807915aa)) (q (w 0x56c1338015048e 0x43c01f8a4a80cf 0x2b5400a804500ce 0x56c133803300f2) (w 0x256c078891a802b 0x54000403385a2 0x5040ab82ce807f 0x2e040af8b88808b))) (q (q (w 0x1e612c882880cf 0x74a044c0151821 0x83c4e9409783ae 0x37e00a8292817f) (w 0xd2202ec1d700b9 0x32dc1bc40e985e6 0x3ac46183b881e3 0x43e4d383d3137a)) (q (w 0x1f2c06488f90e59 0x2a3c33a411b8cc2 0x22dc2ea86190992 0x18441b041298bae) (w 0x50668d87b2826f 0x6920a1c6af0ec5 0x5439541518086 0x56e37f825902af))))) (q (q (q (q (w 0x57e0a9814b0929 0x6463e984730fa1 0xd6a0cacc4f0f75 0x335c37e40dd81ba) (w 0xcc1b7419b8dde 0x1d54185875c8067 0x160c45f41a18eb6 0x6ae32b83568347)) (q (w 0x1cc209fc005027d 0x8dc026811d17ae 0x184c39286d90126 0x12b4284873906da) (w 0x169c0bb86ab0ace 0x1bfc20887330a96 0x55c3a0815b06be 0x1c45b58b7482af))) (q (q (w 0x71c652407182d6 0x1c65678071038a 0x2cea0adc2310ebd 0x2c4a0d7c9e7090e) (w 0x2f045e181b3803a 0x133459c857a8377 0x2ce0b080b2838b 0x24617e81550121)) (q (w 0x137a0aac2b50261 0x1efa081c0ff0206 0x285a0b0c01507f2 0x30920e3c3810d0e) (w 0x36c39041d3836a 0x543df87610e7e 0xdc42de8589104e 0x8da0ebc16107ea)))) (q (q (q (w 0xf1c39041db84b2 0xdb444480150f7e 0x1cfc3b083f502c2 0x104419c41618fae) (w 0xdec01d817a83bb 0x77e2608bce8077 0x3c629380f1037d 0x3c20b0c1d702c1)) (q (w 0x7e404b41d783b2 0x26d204bc37311ea 0x1c4438c870f14d6 0x43413a86d683eb) (w 0x8442a8814f031e 0x4bc118851509c2 0x1c0c25784f50766 0x1a4420487170e1a))) (q (q (w 0x168c1c0868702ee 0x107439180990e3a 0x2bc38f412f8646 0x106c20e8359025e) (w 0x1c3c38880eb136a 0x4be38d84170e32 0x1c643878a3d0e21 0x105c6bd812f082e)) (q (w 0x3ac0fa87190e22 0x105c38c870f0e22 0x16040b0412f839a 0x63e2a582cc829f) (w 0x152c0fac58302c1 0xb5407441f78e46 0xe3428680af01d3 0x1c1c62487111326))))))) (q (q (q (q (q (q (w 0x2f4c097870f0e32 0x328c69741fd849e 0x23ac0ec829f181e 0x1c641278bd303fa) (w 0x34bc65a8c2483fb 0x5820ffc01503b2 0x23c2c1840506ca 0x7fc3838127046e)) (q (w 0x1aac0fe8567095a 0xfe41b681770c26 0x168c09780150e12 0x7dc38d871d0e46) (w 0x15fc0b041f78b0e 0x111c27f859483fb 0x7360e68710840f 0x5dc35d82071326))) (q (q (w 0x9439185a3025e 0x2ca0fbc1f70e16 0x264c2378c790756 0x294c2bf825a8167) (w 0x160401e838d015e 0x7dc2a581610166 0x1c64387812f0e46 0x2cc2c0803d01d2)) (q (w 0x1c640fb854b02c2 0xf6391812f0e1e 0x2be387871901d1 0x734387838d0536) (w 0x4d2059c03d0e32 0x160c11640e98872 0xf6c501857901d2 0x7344c980b307a6)))) (q (q (q (w 0x10ca059c03d025e 0x1c240a285cb10aa 0xb84127801508ae 0x280c1ff8579011e) (w 0x251c38d83d307b6 0x7144c983670132 0x12b414d812f071a 0xe3405780b3019a)) (q (w 0x1c6401e81cd1326 0x73201ec12f0e1e 0x30f201ec03d0182 0x43c54240af8686) (w 0x306239825c8167 0x58438a844f0271 0x1c7427a85830b12 0x1c7c01f86ff0b0e))) (q (q (w 0x1c42074c723007a 0x315c077804d0166 0x3a4097870f0e32 0x2ce38086d7007a) (w 0x10d402680f70e21 0x2f641ff807b0152 0x33405989a70636 0x3a400a870f0e32)) (q (w 0x1c0436b846b025e 0x5cc2e540b38b06 0x15ec1cc826d037a 0xf5c25681c30392) (w 0x161c22b871d0462 0x1c64026871101d6 0xf438f803f0e1e 0x1b5c237837d01d2))))) (q (q (q (q (w 0x2ce09780b30e02 0x7ac2d282990789 0x1c7c074c161019b 0x31c00a8709007a) (w 0x2cc38586ff0e02 0x1aec2bf8d9681df 0x3bc2d2829902ee 0x4bc23784470dfe)) (q (w 0x1c2c01f803d0e3e 0x3ec07440ef8166 0x3ac00a87090e3e 0x3bc37f8701018e) (w 0x1c64387803d039a 0x1322074c0b30e16 0x5842eb824f116e 0xea41d580f50326))) (q (q (w 0x2d2c6b88a85011e 0x3bc075870101d2 0x4bc3878719039a 0x1c2c00a8709007e) (w 0x2ec38040e98166 0x2a1404783a90e2a 0x1c3c38c80eb1ae2 0x169c059870b025e)) (q (w 0x3a4391803d0e3e 0x23c1f640bb839a 0x1b5c3808361124a 0x1c2c38787190dfe) (w 0xfc059836d1112 0x1c7c07487230b4e 0x2da41c240ef807a 0x1c040e480c70732)))) (q (q (q (w 0x14640e186ff0dae 0x3bc0b082350d22 0xdf405d871b095e 0x169c059870b007e) (w 0x3a4391803d0e3e 0x1c2205dc0150e12 0x1c040638015019a 0x1c7c059870b0dfe)) (q (w 0xe541d240cd807a 0x23c4f784030e2a 0x5841b8838f0cc6 0x1c7c2d3803f019a) (w 0x111c0748723007a 0x1bfc38080c708de 0x2cc385812f0176 0x2ce5d28398807b))) (q (q (w 0x17c1f3842b05a1 0x9e205dc54b03d6 0x16fc066c8e30622 0x362074c1eb0c26) (w 0x7a403840d982d6 0x17ec34381eb03c6 0x1c61b6838101b2 0x36638f809b0f79)) (q (w 0xe7438a84111051 0xe3a077c35306aa 0x1be207bcceb03de 0x16943de40fb8b4a) (w 0x14ac2c5410f802a 0x4d62d287f2825f 0x12c0c9c5a50ebd 0x160c23e41c581f6)))))) (q (q (q (q (q (w 0x736049803c8393 0x3e607c80430389 0x3620e2c47302c1 0x9fa06cc0150b4a) (w 0x45c02341e3818e 0x1f520f4c1190226 0x31c09441ef8b4a 0x7de0e6878c8253)) (q (w 0x102420e8b530525 0x8361ce8214840f 0x3c2094c129078d 0x540268087071a) (w 0x3e41cc818503b2 0x21e18e81790b3a 0x3e41cc81d90325 0x3e41cc81bd0b3a))) (q (q (w 0x3e405940f18b3a 0x13404240b38b3a 0x167407c8440810b 0x54409b81ee82f3) (w 0x10740b081f7012a 0x21c00a857b05ca 0x11c045810f01e2 0x5e40ea80b303a2)) (q (w 0x6162ce80f90732 0x3c44dd80a50109 0x2cc07d81e9026a 0x4740c28015196e) (w 0x167409b420f810e 0x4de059810f01e2 0x7bc04a85891571 0x5840fb8151026e)))) (q (q (q (w 0x32dc1078a7108ae 0x3c400a811d030a 0x2cc0e88047021e 0x3e41cc817903aa) (w 0xe640e080870b3a 0x582023c59d01f2 0x366453881ef0252 0x2ce0878093010e)) (q (w 0x64c05982850545 0x21c15a81510c1a 0x2ce023819d0116 0x58c0f581e306c1) (w 0xbf404240f1808e 0x162462b8ab909a2 0x25407d84570af6 0x58407881ef002a))) (q (q (w 0x2d7415c832d14e2 0x43c0a8819303ee 0x11c04381e90166 0x4a62ce80f90732) (w 0x4a423780eb0109 0x4d415c832d08ae 0x7a40c980fb16ba 0xe6404380b3008e)) (q (w 0x422042c59d01f2 0x43c0fb824f0292 0x21c0a88193018e 0x214045817303de) (w 0x167407c8399008e 0x7ba042c0870086 0xa3c04a81a50656 0xa4c02381630572))))) (q (q (q (q (w 0x2ce043860d002a 0x5cc0f78c2d0349 0x64c30680b30116 0x58c2ce80f90732) (w 0x2400a8293008e 0xd2004c52b010e 0x2542bf818b0a16 0x7a44dd846908da)) (q (w 0x540ec81d1026a 0x21c2ce80f90732 0x64a01ac085008e 0xd400440b38166) (w 0x260428087083a 0x69201ac043010d 0x5cc0f7819303ce 0xa4c059824f0116))) (q (q (w 0x5401a810f083a 0x21c2ce80f90732 0x240b08085008e 0x6940788192806b) (w 0x364087800902c2 0x21c042841d0526 0xe6401a81d9002a 0x7640f7859d01f2)) (q (w 0x167407c8399006a 0x21c042841d012a 0xd60858009802a 0x2d3417e89ed0c5d) (w 0x1f041fc80348087 0x71411d4035802a 0x5fc422803b0b02 0xd9c04c883f02c6)))) (q (q (q (w 0x2417f837b0646 0x11c0d981c0808f 0x25d40764047906e 0x21617f8007000a) (w 0xdec002844302f5 0x11e023808505fe 0x2be40e0817d0c5d 0xb841d38d72810b)) (q (w 0x1fe004807f080e 0x161c1bd83651089 0x47403f862f0072 0x2642c18161010a) (w 0x24021883f06ce 0x2df40bd8ca71212 0x1dc00680070b0e 0x1f0203fc48f01c2))) (q (q (w 0x2d3446b881b0562 0x1f43b1807f107e 0xd9c04c80c300ee 0xd434640778012) (w 0x1d8c0a3881b0f82 0x30c628862f0086 0x30c1588762806b 0x10e00483670132)) (q (w 0x2640e0811d05f5 0x78400a87c106ce 0x1f60048c99051a 0xdb203fc1970381) (w 0x10c3e040858012 0x1f4023881b002a 0x5401a8b7d18a2 0x2df201ac07d00ee))))))))) (q (q (q (q (q (q (q (q (w 0x10e2478007045e 0x329c16580f31211 0x10c4bf8b7d02f6 0x340038981091e) (w 0xd2021c5870b12 0x5ec17e881b0142 0x1f042c385891302 0x20fc006828306e6)) (q (w 0x27ec16540358086 0x260401a828d03f6 0x321c165403580ee 0x25fc165404383f6) (w 0xd4021828d043a 0xd63b180771302 0x4fa021c07f0c5d 0x3232001c0090006))) (q (q (w 0x11e25183790a3e 0xdf41eb81d91091 0x6f40e183670132 0xd4203bc587108a) (w 0x195c33182f9016a 0x1dc1bb832306e2 0xb8417e881b073a 0x10c0de8003008e)) (q (w 0x161c414816108fa 0x260401a85890b06 0xe00483670132 0x13744dc858d0761) (w 0xca401f83810d0e 0x2d0c05740358012 0x17c42f782ed0bda 0x268c194823b02e2)))) (q (q (q (w 0xe6c01580090606 0x13e427d80350746 0xe0411d868709ba 0x11cc414803f0652) (w 0x5842c388450b12 0x20d43fb883f0b06 0xc40581a904e2 0xc5c42040038012)) (q (w 0xd6004803f0ebe 0x2422684fd076d 0x11e0fc81608087 0x58203bc55702c1) (w 0x14ac23e407d8a8e 0x21e295820480ff 0x15aa045c52b077d 0x242b240958012))) (q (q (w 0x2d600485668167 0xef206cc52b0771 0x14ac1e040ed8a56 0x3ce004859081e3) (w 0x164a07cc0090a29 0x2428c40fb8012 0x42e29589de8213 0xd8a087c00906d1)) (q (w 0x240bb41298012 0x4de0048302826b 0xdc20a3c00906dd 0x241c041498012) (w 0x5c6004838e82a3 0xe5a0bbc0090725 0x2456641798012 0x64e2958ad8830b))))) (q (q (q (q (w 0x2ffa0cec009074d 0x14ac62341a58012 0x71600489c08367 0xf320f1c52b0819) (w 0x241e741e78012 0x7be2958cbc83d3 0xf920fcc00907c1 0x241f342058012)) (q (w 0x1862958060841f 0xfda108c52b0d49 0x245b342158012 0x8b600484128433) (w 0xc12117c52b0b69 0x14ac03942358a56 0x8f62958ac680e7 0x2e5a0d3c009034d))) (q (q (w 0x2406b423f8a56 0x8ee004823a81af 0xdaa120c00905c5 0x2459242438a56) (w 0x29e00480a6848b 0xb42123c52b168d 0x240b2424b8012 0x9360048ab282cb)) (q (w 0xca12dc0090619 0x202019c52b0012 0x240e340818a56 0x25e04b8160838f) (w 0x2ea057c009015d 0x2403840bb8012 0x2600480f680e3 0x1aea045ca8b0115)))) (q (q (q (w 0x9240a440f7826a 0x2d20b0c03f089e 0x79c13e42498a96 0x34e069844f0532) (w 0x2e6a0f3c2410f5d 0x201412ec15108e6 0x137a12fc0991006 0x54434382410dc6)) (q (w 0x9860b184f3007e 0x7640df8b871849 0x142c132c005002a 0x1624133c18b030e) (w 0x97c0cf84e704c2 0x986279816309ce 0x208c01f81050271 0xf2442242698b12))) (q (q (w 0x1fbc279848b04d2 0x253c1ae82d304c2 0x294a134c4e7033e 0x9a440a81850812) (w 0x16244a7803f1046 0x13cc0b1825f033e 0x61627382611072 0x253c22282d901d9)) (q (w 0x340cf84e70a1a 0x67c13340ed806e 0x1faa0c2c4e7030a 0xfec031851d01a2) (w 0x60c03981bf0326 0x3403f813b115e 0x1ce273819f030e 0xfc0be8d350731)))))) (q (q (q (q (q (w 0xe42068c4e7025e 0x67c0c4850b00fe 0x60e273818501a2 0x218405a824f11d5) (w 0x152c08280f30d82 0x77c6128845095a 0xa142858183036a 0x208c068818b0312)) (q (w 0x139c0c2819f09e6 0x3ce12782a881a3 0x16fc0c1c8e304f2 0x211434f86a70c26) (w 0x7640df81df023a 0xe543dd81eb02c6 0xdc076844500e6 0x61c3e9850d0a16))) (q (q (w 0x139c06885890316 0x3460c284e9033e 0x64e59d81b503bd 0x60a0e9c1d30949) (w 0x3cc07d418383d6 0x2c343e080f3816a 0x16fc43086bb0306 0x21409b81350c26)) (q (w 0x218435d80f281f7 0x1f6409b81350a96 0x6fc08e808901f6 0x64c0e984ad0a3a) (w 0x4bc28580ed00e6 0x1fc274816309e6 0x139c0cf8187030a 0x1f1c12087ca80e7)))) (q (q (q (w 0x202c0b487628113 0x93c2378409042a 0xfc0a486630572 0x11425284ad0a3a) (w 0x140c2807f01ca 0x14340be82850b12 0x1cc285894f06ba 0xe62022c19f09ce)) (q (w 0x540224073807e 0x3b61208828808b 0x4dc43082491016 0x58c27982b9049e) (w 0x12b40c9858901a2 0x1fc0c481d30a3a 0x62c142850b030a 0xfc0cf84e7008a))) (q (q (w 0x34604487d2808b 0x414079c2410e61 0x34841a840fb889e 0x3cc39d412f874a) (w 0x4bc32d86bb0432 0x6fc24e807d072a 0x9940ec81ff01f6 0x142c0b184f301a2)) (q (w 0xb6444d814f007e 0x18c0c58217129e 0x139c0cf818702b2 0x812068c04503ea) (w 0x1f2c39a829903e2 0x7d40a7816301a2 0x11c63640d1808a 0xa7404b80630626))))) (q (q (q (q (w 0x142c0fa81870916 0x37a023c19f09ce 0x102c204808f080a 0x32dc3358095046e) (w 0xe4423b84ad023a 0x11c4132848f03a6 0x1aac309868709be 0x1ecc09a808502a2)) (q (w 0x13cc3f1881d1046 0x142c0c3818b02c6 0x139c0cf894f068e 0x11c0fa814f007e) (w 0x1eea04bc04501a2 0x30bc03e40f383ce 0x8cc11b81e1011e 0x184c2a4840901e6))) (q (q (w 0xfc04280b5012a 0x32dc24e800d029e 0x12b428e81bf023a 0x142c0c3816309e6) (w 0x253c16c81f50316 0x34402384e7033e 0x363558097008a 0x61c00681d91849)) (q (w 0x67c273850b03ea 0x99401f8135008a 0x139c28581870316 0x3602281f5033e) (w 0x22604482410119 0x2243e98105025d 0x312c112807d072a 0x320c5c38063093a)))) (q (q (q (w 0x58c27981bf184a 0x62c002850b030e 0x16fc147819f09ce 0xfc0a48663010a) (w 0x76402281f5029e 0x67c285818711d6 0x93c02381f509ce 0x1c5203ec045001a)) (q (w 0x11c03e87b304b2 0x1140a7800d049e 0x202c0768844801b 0x139c0b184f3001a) (w 0x36022814f007e 0x1dc0c984c10a2d 0xd740c3805d00c6 0x67c285800d129e))) (q (q (w 0x994273804503ea 0x142c0fa81870316 0x362738045033e 0x139c4a78387165d) (w 0x1f42006c00d033e 0x142a022c7d3033a 0x36273819f001a 0x592023c4af1965)) (q (w 0x181c05f405d83d6 0x63c25c845308a2 0x3092031c153049a 0x18c3de81d917a6) (w 0x1eac3b487b50f76 0x2cc2c384ad049e 0xd7c09a86ab0d76 0x43958409161a))))))) (q (q (q (q (q (q (w 0x18e657841d0f82 0x1eec0ca81630475 0xbfc191833516fa 0x27d456d80a506ee) (w 0x1d243d78361011e 0x5242de846d065e 0x1cac3d687b7136a 0x18e03187a90002)) (q (w 0x16243d483610e91 0x2d4c3d985bd0e56 0x420481490cae 0x18c05b80630526) (w 0x23c6b880b68003 0x1de439815080c7 0x1d2a03ec39d0495 0x5c2044caa311c6))) (q (q (w 0xf4406c408d8142 0x25e3508136812b 0x522059c1eb0199 0x76450340bf8566) (w 0x34607b8994819b 0x97206cc3f90f6d 0x1b408540ed89ea 0x122416e82db106e)) (q (w 0x122c24488ac80db 0x16fc05c873681e7 0x53c3e781eb010a 0x5406c87b70b12) (w 0x207c06987368173 0x16fc09a86bb0172 0x3640a388fb010a 0x113c39b40f7802a)))) (q (q (q (w 0x3ee00a80d90272 0x1b456180b7040d 0x1f3c0fa80fb106e 0x36409b865301ee) (w 0x302c05c881f002a 0x13d408c81170226 0x1cda036c0f31062 0x161c3e781fd02ee)) (q (w 0x5406c81350d76 0x2140a385bf11f6 0x1b4416801501b2 0x44c60580b9103e) (w 0x602036c119022e 0x200408b81130232 0x7c59f406d80da 0x2e600a807b0162))) (q (q (w 0x141bd81fd0689 0x3c400a80b1003e 0x1ec05c83bb05b2 0x7c1fe837a803f) (w 0xff40bd40b1887e 0x1bda058c01f0162 0x1b9c37886dd00e2 0x1aa41a240718dca)) (q (w 0xbdc08887628173 0xdec27781c081b3 0x3ce1528bc081e3 0x2411580d90eb5) (w 0x29140a485bd0b0e 0xf54078839901e6 0xdf41c480eb071a 0x25d41bc837b014a))))) (q (q (q (q (w 0xd9c04c8b630162 0x7c1fe82c7011e 0x14054401f80da 0x7e03d8015003e) (w 0x21f203dc06d01d5 0x1b44ee409980da 0x3660368d788163 0x3a009c06d0025)) (q (w 0x1b4570400f80da 0x3c60368ada81d7 0x25a2079c06d1725 0x1b44de40f780da) (w 0x416036813081f7 0x269a085c06d0bcd 0x1b4095411180da 0x45e036832c8227))) (q (q (w 0x6ea08cc06d13cd 0x1b40d7412b80da 0x4c60368348825f 0x55209cc06d18a9) (w 0xa4414a406d80da 0x33c06581e90b52 0x47c092805d03d6 0x33e04d81da8197)) (q (w 0xb8424884ad1a45 0x33c0ee8215023a 0x214309870104b2 0x50c01881490cae) (w 0x4aa018c5630ea6 0x28420a411f8392 0x1643ed811f0fbe 0x2dda08fc1a90452)))) (q (q (q (w 0x1d32092c2bf0582 0x195c0b587c3023e 0xb0415e81490476 0xbaa08fc4d70556) (w 0x1aac12780b5095a 0x1b2c0ec810511d6 0x47c2a581250f22 0x2d626b81f51afa)) (q (w 0xdf462980af0fb5 0x1f8c06681d9007e 0x7d403f85890d02 0x135c6be82290576) (w 0x8ea057c0b50fee 0xb0415e83c302d6 0x8ea05ac7c3004a 0x9416082bd16d2))) (q (q (w 0x2bc3e180b503b2 0x2a1400f8d70815f 0xafc1608978803f 0x2bc2c387ec816b) (w 0x2bc0fe87ec819b 0xafc15e80dc815f 0x2d4156809681bb 0x3343e140af815e)) (q (w 0x2d2057c74d015e 0x3743a64097812e 0x49c03b8498816b 0x268c668849880ef) (w 0xfe416082bb026e 0x3360ec80af0fd2 0x3343c882ab00ed 0xb0415d80af0fd2)))))) (q (q (q (q (q (w 0x5443438a0480ef 0x33620e801e815f 0x7c17e80a501d5 0x96012809681bb) (w 0x1fb204bc3f90291 0xaf42c380af815e 0xfe403b87f10582 0x47c01287c2823f)) (q (w 0x2d40a787e2804b 0x161c3e180970cc6 0xb0415e80af004a 0x961fc80770fe2) (w 0xbf400f841701b1 0x9400a87aa80ef 0x188c5dc8122804b 0x9643b140978eea))) (q (q (w 0xbf40948292815f 0xfc0a440b585c2 0x21601f808481b3 0x1ef208fc03f0269) (w 0x5c40498123802a 0x43a049c03f0ebe 0x300c049410f807e 0x2102049c5890e3e)) (q (w 0xfc0d3412588e6 0x1d7c68081708253 0x1d7c0fb803f0126 0xfc04640938246) (w 0x48e01f8170811b 0xfc11b413583ee 0x52601f82328287 0x59a0aac03f0471)))) (q (q (q (w 0xfc1af4159804a 0x4de01f813682cb 0x5420a3c03f028d 0x942d84151807e) (w 0x5a601285b282cf 0x16a20b8c02511b9 0x942d64181804a 0x61601285f08307)) (q (w 0x6720c3c03f0461 0xfc02f4189807e 0x62e01f83ca80bf 0x186a0cec02516d5) (w 0xfc0fc419f804a 0x6be01281f2834f 0x35a07ac03f01e9 0xfc16640d7807e))) (q (q (w 0x72601f823a8377 0x92a0e9c03f0481 0xfc12d41db807e 0xce01f803283bb) (w 0x55a0adc03f02b5 0xfc0e34157807e 0x2ee01f80ba838f 0x10a004c03f0011)) (q (w 0xfc0c74043807e 0x3b601f80ec831f 0x34205fc03f017d 0xfc12e40d1807e) (w 0x11601f804483bf 0x32a038c03f00e1 0xfc0674025804a 0x25e01f80968197))))) (q (q (q (q (w 0x2da01fc03f00f9 0x54197407d802a 0x7c1238a14819f 0x7ce1ca80be83cf) (w 0x2694002803716f9 0x1112002c015067a 0x44088807b0752 0x1419e837710ae)) (q (w 0x48c3488026800b 0x70c0ec80b7023e 0x540618585135e 0x1419e837706fa) (w 0x111405b81f2804f 0xdec17088570222 0xa4c008833d004e 0x1b6a002c015000a))) (q (q (w 0x5b2013c6f900e2 0x6cc37e40378096 0x2fc1494037806e 0x11141d48395016e) (w 0x4400a811100f6 0xdec170837710ae 0x1743724071867a 0x1cc02589f50dee)) (q (w 0x38c0618015029e 0x7ce002858500e2 0x1d743a5805d029d 0x7b40aa405d8e92) (w 0x16140f9805c83f3 0x30c0028073002a 0x6aa002c07101c6 0x77408780d90a5a)))) (q (q (q (w 0x36202ec2590136 0x3c406f40718cae 0x3c60c085ae8137 0x158c02f844f02ad) (w 0x43e0ce810c80bf 0x1cf20c1c1830c69 0xc04264415782ae 0x4740aa416582ca)) (q (w 0x7040ae81168357 0x102400f4117837e 0x7c60f8820e82bb 0x5520dbc1b700e5) (w 0x73e0428613039e 0x7ce0ec81930379 0x26c45c38a510289 0x6fc0394145802a))) (q (q (w 0x6400d8188837f 0x7fe05081548033 0x1ca0b9c17300e5 0x59c2f442059156) (w 0x35c3d9412d825a 0x33cc39540d78f76 0x6f403942078f66 0x5760ae80de837b)) (q (w 0x26e04780a10135 0x39a0e0c1c100e5 0x3d2073c38d0716 0x85606c85bd03ee) (w 0x5043dd81610e55 0x7f410a87b30f5e 0x52c07e812c8283 0x13240aa805301aa)))))))) (q (q (q (q (q (q (w 0x123c0fb822d0246 0x15c09b88b703d6 0x7dc600812280a7 0x1eba029c20100a6) (w 0x16fc0bb4057819e 0x36404286bb0cc6 0x33e39587b3023e 0x85400a87a9002a)) (q (w 0x14c0a780150282 0x26c029c01500ae 0x35608d81228137 0x1dc02940fd8136) (w 0x1f64065870a825b 0x73c4af81eb023a 0x1409b88b70b0a 0x3f4096805301be))) (q (q (w 0xe34013409b8136 0x161402d80b506f2 0x4b402980150096 0x9e04d807301fa) (w 0x14c05080cd01bd 0x1064048405b804e 0x7e011848f003e 0x268407c83830979)) (q (w 0x60433f85af0396 0x13d412a804902d2 0x1f4c38586e50112 0x7b408e87d50f9a) (w 0x7cc08081e503d6 0x2403981cf12be 0x47c3488563091e 0xa40028137116e)))) (q (q (q (w 0x1fc571801f01be 0x16c07e81230b0a 0x18a00fc053004e 0x7c00a80530002) (w 0x8c1b0872a8047 0x7c06c85bd0f52 0x34c3dd401f802a 0x53c3d981fd0e56)) (q (w 0x21435d86630b7e 0x1ea400f811f01b2 0x7c0a74023802a 0x8c06f80a101aa) (w 0x202a00fc05300ee 0x7cc07240238082 0xbc2013c01500fe 0x28404f809d0306))) (q (q (w 0x540fb87a88053 0x1042c280f48083 0x33a029c0d90b7a 0x161400a805303ee) (w 0x14e0fe858501aa 0x16e09180c719d9 0x75a031c8eb00e5 0x16da03bc38d002a)) (q (w 0xb84086837b09ee 0x6bc0c8804502be 0x82c372804902ce 0x3144af811d0286) (w 0x7dc0e7812300de 0x268c0428613000a 0x1f340a38683026e 0x1ea400f87d10eda))))) (q (q (q (q (w 0x80402987d3002a 0x16a022c7d50e5a 0x7ac0a7404983ee 0x1402981f7039e) (w 0x51402387c080b7 0x53c4af8001023a 0x1ef43958361016e 0x1402d87b90f76)) (q (w 0x4dc4d180d90b7a 0x11400a8053003e 0x140248044800b 0x1600a80051962) (w 0x5400481f713e5 0x27d2002c00500e6 0x1dc039800903ee 0x3502002c015000a))) (q (q (w 0x260918c01009a 0x2400fc1f700ad 0x1caa002c015000a 0x4d43dd87b301a6) (w 0x198c2df86bb0082 0x364042811f0246 0x1408d801500a6 0x592004c74b000b)) (q (w 0x37c23a866d04ae 0xfc2998297072a 0x123c2a580bb0d3e 0x1a84042861303d6) (w 0x152c5f7403f826e 0x1ca020c8031016 0x58c0b58045974a 0x14e208805c8093)))) (q (q (q (w 0x1d743aa80d30e49 0x36433180050e96 0x47c35d80850b7e 0x16e0f881fc80af) (w 0x17639282990b0a 0x16e392829900b5 0x176002805d0e95 0x83c50280690a6d)) (q (w 0x4dc350892d03d6 0x53c3ae81470d06 0xa6410c8755088e 0x1d74128872501a6) (w 0x143a5875f0eb6 0x2142df80d90cc6 0x1a602e811f0d76 0x1d740f5804904f1))) (q (q (w 0x1c9414c80850b7e 0x1d540a780050e96 0x16fc35d872501a6 0x364042811f0cc6) (w 0x174002874b0eba 0x1d52034c0690093 0x1d0c3ab8585007e 0x2e6426b87630e96)) (q (w 0x57201fc069000a 0x1de12c81dd038a 0x1aac03b816d029d 0x143b18701023e) (w 0x238c08e8b7880ef 0x1dc113814f00fe 0x96404286130e96 0x1de00287630e02)))))) (q (q (q (q (q (w 0x1c9403b80d30ea9 0x47c33185bf0d76 0xfc3ae80d9010a 0xfe00280690e96) (w 0x1ca044c17f00e5 0x7640394091827a 0x27e0be80728137 0x1ca05ac13b00e5)) (q (w 0x4cc03940bb83aa 0x31e0da8072818b 0x1ca065c1d100e5 0x6a456b40cf92fe) (w 0x37e5be807281ab 0x1ca07acbb900e5 0x328c03940fd93f6 0x4160828072821b))) (q (q (w 0x39208dc1a91a7d 0x146c03940e58352 0x4ce16b8072825b 0x1ca09dcc6300e5) (w 0x314403941138226 0x19e0338072827b 0x1ca095c1a90255 0x4fc039406d80da)) (q (w 0xe0018072827f 0x1ca074c0e900e5 0x41c039414196f2 0x2ce0598072820f) (w 0x1ca0a2ca6100e5 0x64c039414b8c8a 0x45e08b807282bb 0x6da039c28900e5)))) (q (q (q (w 0x58c08e8245056a 0x7a413c8155049e 0x47c34881eb0992 0x53c04285bf0c26) (w 0x33e414c81bb0a92 0x94406682930e4a 0x1d2c00a80770ebe 0x1de2c280050eba)) (q (w 0x9c0b681dd0ec5 0x4444c98409029e 0x1d3c03b8c730e02 0x9e0348585000a) (w 0x9c002805b0e95 0x198c2df80d280b7 0x36404287250d76 0x1a63ae8755023e))) (q (q (w 0x9e02d802700ad 0x238c012809b01d1 0x1c9414c814f0c26 0x1d743b1870104b2) (w 0x1404287430eae 0x1a4004805d007e 0x2602e80050012 0x12b42a48add0165)) (q (w 0x6ec30985bf0386 0x13c042818b02b6 0xccc0bc40258ebe 0xa64012814f0eaa) (w 0x94436d86730e4a 0x1d2c3ae87510ebe 0x2402e8027000a 0x113c06840098092))))) (q (q (q (w 0x140048748804b 0x12b42be4005802a 0xb841ca849703b6 0x55404784050806) (w 0x4dc4d180850c26 0x9e092883a8013 0xddc1708afb1659 0x5ea01fc0f70262)) (q (w 0xe241bc4049918a 0x98c08b404f8132 0x1ff4011823480af 0xfac1748dae8047) (w 0x12011c02301de 0x161c002405b84e2 0x1a62c4800480bb 0x1203bc1fb0009))) (q (q (w 0x2240024099853e 0x2ce07180048113 0x12066c0e10009 0xa3400240d38516) (w 0x38e0fa800481c3 0x12074c2850009 0x27c00240f782e6 0x4461508004813f)) (q (w 0x1202dc05b0309 0x3134002411796aa 0x4c66098004824b 0x1207ec0fd0009) (w 0x2f40024105820a 0x17b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119309226369078),(1,9150620991289979502638),(2,186),(4,5050854846392788943917650935169062),(6,1941675),(7,98967590600843),(9,98967590600851),(10,183),(11,13826023558),(12,63229100089351),(15,113261911728151),(17,56829527426905171605481086088020418582),(18,508965587872350237),(19,8855491124144945102947),(20,193140409412957761349448032266),(24,117655864795166),(25,70730646931578211273465906),(26,72544183234952194754797647),(27,136347294523439),(29,1053962173465280683),(30,1761304),(31,886437914542995161665095131174),(32,916150590958427589092915658802),(33,63779258458189),(34,16174628910),(35,108203325485551235583762470),(36,70730646931632093517660294),(39,9150666051479267827910),(41,544998782669348889),(43,1121498024323104814),(45,1697298636805591089158),(46,235),(47,544998784414474300),(48,74962256293718162583183475),(49,132503769120814),(50,1085496168627699919),(51,1040455770146414638),(52,219),(54,103916399558702),(56,343),(57,127005002899502),(58,1121499123901980838),(59,12148170899),(60,9150566894760553275417),(61,116562259992770),(62,1753111),(63,15705333875),(64,950359589014364275),(66,432),(67,819754100241612915),(68,15771983918),(69,8855419056111653896307),(70,47832447049754),(72,127004801294382),(73,1966192),(74,981904030141407347),(75,927848185665241222),(76,1548469),(77,16174686254),(79,11476754478),(82,13893214406),(83,13577884630810639073310),(85,972895730300936330),(86,14362787991),(87,1116924047360507929),(88,132505379938498),(89,14698111115),(90,127005875298350),(91,14362787863),(92,8634058129976053031050),(93,11879653422),(94,136905372786857),(95,47834259308566),(96,109412029935226482185691215),(98,127004935774254),(99,97318256042030),(101,11879686190),(102,14698111123),(103,12684992558),(104,62129588371516),(105,1400987),(106,8560329705972183662639),(107,579421831557859770564293869599),(108,428),(109,10551947467966604615705),(110,1121523315238363330),(111,1035927981262946350),(112,103366039781530),(113,114),(114,75264524655623515695136815),(115,1117025214444388559),(116,1548459),(117,1121515618656944322),(118,517976086736068650),(119,103372308143959300899389462),(120,247603725516224686323537100806),(121,119311441748175),(122,873778601320824878),(123,11611234350),(124,1657386792527921200),(125,121510196502728),(126,12349448238),(129,199018853261347),(130,103915661361198),(131,7158178967747667476526),(132,1657386792259289136),(133,98967590625448),(134,15637749806),(135,247603725626923168463912689682),(136,1548461),(137,1121498023853391918),(139,118210788769938),(140,98967590600871),(141,131953543487535),(143,413),(144,103371201177185291808202822),(145,2080587798),(146,6936795525814429106327),(148,517964540790104090),(149,8523413693780991590447),(150,1121523315976249390),(151,9187564043223227007144),(152,6936795525814429106322),(153,1040455773166034990),(154,3691241498),(155,420),(156,990910679506084034),(157,127005405274158),(158,127005002620974),(159,1035930730847363118),(160,9150666051479267491886),(161,1396146674501730326),(162,1040455772629164078),(163,416),(164,1396146674501828646),(165,132503701921838),(166,7302553858654636807934968194465862),(168,424),(170,1396146124410372118),(171,136355548913692),(172,264949393471234821048244518918),(174,75264524655623515695046702),(175,1612345298024603689),(176,481935193209544730),(180,1841990940500246534),(182,136347294523422),(183,1049465721334653095),(184,1747451636638908488),(186,12766128801387346026574),(189,1053962173465280650),(192,1751918947952836614),(195,62129588469840),(196,517972787932479526),(197,508965587066945553),(199,544998784414605372),(202,8634112154473641828406),(203,8634058125025498710151),(205,111834788881261705122168848),(206,1823983689890258962),(207,14351814606019314769930),(208,916146359718112981084990226462),(209,1859771),(210,13577312602188029493265),(211,26391433527334),(213,1396207697397170198),(217,66528306159632),(220,385052),(222,11812552750),(223,11812519982),(224,11409866798),(227,936862529195171882),(228,58830449360938),(230,118201191227415),(233,486447589735653418),(238,544999332492271641),(239,517973337956999210),(241,136904701190259),(243,69823509831548701609443443),(247,75264487744095128089059443),(251,3691241495),(252,11437499269896189689875),(255,11437373169107428753439),(257,9150638968851158327395),(258,132502762373166),(259,104580126996799920915529759),(262,34759975013195857113899037),(264,916150591327488634579128811570),(265,15704342607),(279,981902930159935603),(286,851280397144834163),(287,1103481976277581939),(289,856725237389638826925274415130),(296,131957099700254),(303,70730646877534465519370282),(311,136351858475181),(329,14362787926),(375,136901815607472),(376,12027664488512367419398),(378,109416642166175515877695518),(379,131944684052510),(388,8523413693231168536710),(393,74962293200719305290121384),(418,1053962173263995018),(421,104580717400684026562592794),(423,14020070494803673833564),(427,1540279456911474710),(607,891425031574052344718489354278),(618,9150666051479267508390),(734,3514655),(743,1053941280395296874),(745,12765628834200219279389),(777,3547447),(785,80273610948638),(790,98967590600732),(811,3514711),(817,3514715),(833,3416427),(835,3481963),(838,1288077325875011610),(848,3449203),(949,819735405792378934),(1068,126450682683423),(1081,3481959),(1096,13208918209852317950050),(1115,3449143),(1174,1053905541636317214),(1176,1117010367546597430),(1207,13208332681418425950255),(1224,16174948399),(1273,100059182391327),(1281,136903627784342),(1292,12617908281),(1297,15704342575),(1300,16174932170),(1325,14630469679),(1343,16643981359),(1361,11437373169657520111647),(1414,1116992770998689846),(1425,13208413748962376736809),(1446,1040449725315375251),(1463,113261911916591),(1531,647215),(1532,1687599),(1554,1085496168627437740),(1584,972895731106365586),(1620,1121528814071316649),(1659,136347495292959),(1664,1080983764852793371),(1684,1080992567254687822),(1685,1080962878159519856),(1689,108203104088588605979025455),(1698,16107044911),(1699,981883686357368922),(1726,132506856513705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577395 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1203ac0750009 0x4fc002406d80da 0xe0018004827f 0x12083c1070009) (w 0x68c002414b8296 0x4360868c24800b 0x20fa0a7c09b0625 0x3b43dc415b8406)) (q (w 0x59e0cb81c082cb 0x67c014867b0299 0x5ae694825e829b 0x43604d810d029d) (w 0x32a4089810500c5 0x4160a580638136 0x196239889100c9 0x7dc06d80790285))) (q (q (w 0x1d6c076875c80f3 0x4e407d83768227 0x1ee1d680f300f6 0x3ce41080ed1045) (w 0x23c0fb80010805 0x55c064812300f6 0x58c04980f3045e 0x41c04981130092)) (q (w 0x1a402e809f02c6 0xa4c05b80ee8093 0xec17082ff00f7 0x17406c86570092) (w 0x12602e80e700d2 0x84c02680c10de9 0x1240b581510d0e 0x58c04980f30226)))) (q (q (q (w 0x3dc086806900ba 0x3cc412404980ba 0x21c10b82b8809b 0x59c06f408f847a) (w 0x2dc01140c1827e 0x7401081170526 0x30406f80070382 0x36432b80490006)) (q (w 0x74a001c06900ba 0x1d743a8875504a2 0x1cac2e987ae800f 0x38a00ec7b30f76) (w 0x5943de40038006 0x44c3af40218f76 0x12607686f48047 0xa4a060c05d0181))) (q (q (w 0x3b439d408d811a 0x48c68080c90e72 0x134011802103ee 0xc0b180f700c6) (w 0xadc0f780e0809b 0x37e0de81c1056a 0x1d443aa892d05e9 0x11406f40ef8eb6)) (q (w 0xc02e8069009a 0x4d4010404d81c6 0x22407b80630046 0x134061800302c6) (w 0x72060c0690182 0x3bc06c8663026a 0x30c0a886870182 0x414026806900ba))))) (q (q (q (q (w 0xe071800300ba 0xa026c19b0dd9 0x2ec0df4003802a 0x3dc04c810b018a) (w 0xec170807a8177 0x17432b807f00c2 0x38c001806901b2 0x31c50c81428077)) (q (w 0x2143098141023a 0x1a4003801d03ee 0x198c03f81630176 0xc02e803b01b2) (w 0x44408c401d81c6 0x1403384d50132 0xee001801d01c2 0x13c170807100f5))) (q (q (w 0x17403f806100d2 0x9bc07e404f8006 0x2ba038c0770026 0x3184000814900f2) (w 0x62c1094079807a 0xa4c0ba804d006a 0x70c045815700f2 0x198c2de81e1011e)) (q (w 0x1a84042861301b2 0x1a40278071026e 0x1fc26a811d0076 0x74001807300ba) (w 0x50c498401d81c6 0x21432b861306ae 0xe5403e829301b2 0x11ac23683dd0156)))) (q (q (q (w 0x6fc08e849f0162 0x88410f800d0a4a 0x1b461282b9049e 0xc6be809b0216) (w 0x22404f80f7003a 0xd606b87ae801b 0x1ecc39580c902c1 0xee3a487bb0f5e)) (q (w 0x3600680450039 0x763aa844f0251 0x188a022c0d30019 0x4f4030876b011a) (w 0x4f404b406d80fe 0xc06680b300da 0x174022800d0186 0x30c00f812280db))) (q (q (w 0x1c9200fc04f001a 0x1d743aa875102c2 0x174036804f003e 0x6f2006c00d0186) (w 0x38c006809b008a 0x3a4177400d802a 0x3407b812d0216 0x7e044807f0006)) (q (w 0x10241be80b906ed 0x195c34881210212 0x1a404980d9023e 0x129425681c3013e) (w 0x1fc06384ab05c2 0x3406e82930112 0x1bba022c003003e 0x69401e86d901b6)))))) (q (q (q (q (q (w 0x16f434880f91a52 0x36408f80070076 0xc2403480930386 0x31c25284ad008a) (w 0x22403f8163003e 0x13d407c401f8006 0x2fc1ce8823104a 0x1c34880350142)) (q (w 0x70c25682e1023e 0x129425580690526 0x2440a281330276 0x22403f81630006) (w 0x2a40f3401f803e 0x351c012862c808b 0xa3c0678d2b0b9e 0x14033805d0262))) (q (q (w 0x960018069003e 0x8fc2bb816f0af1 0x70404c826b01c2 0x7c001800d004a) (w 0xc06e800c804b 0x4c06581bc809f 0xc02e807f00ce 0x20a036c025003e)) (q (w 0x15e40278095015a 0x384111821d044a 0x34012806d00ee 0xd2012c069003e) (w 0x3c07a403583fe 0x33c009400f8222 0x1fc033800f801e 0x20450140138006)))) (q (q (q (w 0x3400980e1024a 0x382009c05d003e 0x17403f8067001e 0x16a007c01f0006) (w 0x28c0038243005e 0x21c0aa803500d6 0x4640c6800f03c2 0x184c1498309023a)) (q (w 0x36404280130cc6 0x17403f80670076 0x94034801f0006 0xc2405b81aa800f) (w 0x86c10b8579083a 0x184c04c80e103c2 0x174002803b010a 0x340348025000e))) (q (q (w 0x112002c01f0006 0x1a341034007969a 0x3c00e8724801f 0xa4c06c85bd0cc6) (w 0x30c0018069000e 0x113c1a54007800a 0x48a007c7550e4a 0x1a3414980c3039a)) (q (w 0x3642de8663001e 0x1a402e80c30076 0x7c09e8005000e 0x4ba002c0e30006) (w 0x1fc0ae80bd040a 0x1e001805d01c6 0x174003811500c5 0x1d2002c00d000a))))) (q (q (q (q (w 0x3400280b500ae 0x113c52d40038006 0x35140258048800b 0x58c01180079446) (w 0x208a006c05d0006 0x351453f818f00be 0x77401e400f851e 0x56c14984030812)) (q (w 0xdc2998033032a 0x38409281e10102 0x1a840068069001e 0x3e001805d026e) (w 0x81c0aa81b1000d 0x280c05b82930342 0x288c00280d0800f 0x166a2828f0372))) (q (q (w 0x1a8445b8663000d 0x78404080d9026e 0x1a400280e1024a 0xc006800f00ba) (w 0x7941298148800b 0x6643b9810e800f 0x2c8c0ac81df034e 0x1043ff847303da)) (q (w 0x15402c80e7100a 0x22dc0a88873000e 0xc09381370d42 0xc42c800319ee) (w 0x13ec01680f0801b 0x3e0ef81c90032 0x7b4007801b02b1 0x2c8c4b78533000e)))) (q (q (q (w 0x1d8c3ae892d024e 0x1d0c3ab875b02da 0x22dc0a88873001a 0x1e00181370d42) (w 0x17400380e716dd 0x22006c0050006 0x93c050829301d6 0x22dc093814902aa)) (q (w 0x2a8a004c003026e 0x12fc18782f102a6 0x4e093896f092a 0x18dc00984730ded) (w 0x4e0ce81690cfa 0xb64004810103da 0x21cc2b18511007e 0x49c09b88b702a2))) (q (q (w 0x12c028805900aa 0x56400740098006 0x1bc105815f001f 0x534091814302aa) (w 0x11cc6998189061e 0x2440287ff0ee6 0x49c02a805900a2 0x54443985630a22)) (q (w 0x260018137116e 0x19200cc00310b2 0xc0a888731322 0x6e5fc875b0eba) (w 0x34001805d0032 0x27cc3a44005800a 0x160018005001b 0x55200cc0ed0ded))))))) (q (q (q (q (q (w 0x58c07081e103ee 0x4dc45b804b0032 0x3a00cc1270132 0x84459181ed00aa) (w 0x20bc42480271082 0x21cc10480190f06 0x216409b86a102a2 0x6608d82ee801f)) (q (w 0xa2007c099001e 0x26400c401d861e 0x1d7409380470ec6 0x21cc007875b0ebe) (w 0x15e4586400f82a2 0x78410d82170a66 0x264010816301c2 0x65400081370d42))) (q (q (w 0x14001805d001e 0x3e09381a68003 0xbba00cc09d03f1 0x2164001401f8132) (w 0x7e0e1801e8043 0x4a011c0210eb5 0x6402a80590096 0x3fc2b181270a22)) (q (w 0x21cc007801b0056 0x8c09b88b702a2 0x402e80070006 0x40028007003e) (w 0x6001800d00ba 0xa2002c00901cd 0x1b7469981890962 0x1252003c1270dee)))) (q (q (q (w 0x1e0c013896f003a 0x1c093815110e6 0x1640a88873000a 0x30c02881230096) (w 0xc000805d0042 0x34cc00e8188800b 0x49c00288050ee6 0x1640a888730042)) (q (w 0x30c02e80510246 0xd12002c0030002 0xdec052803900d2 0x49c3ae818905c2) (w 0x143ad805d0002 0x2fdc00140018006 0x3400280010ea2 0x37403040018006))) (q (q (w 0x1e5fc8002800b 0x3e41be81ad038d 0x47c34884f5030e 0x3542568d450013) (w 0x11240b8400d83c6 0xd3c25c80430302 0x1bf40d986ef03da 0x12040818069009a)) (q (w 0x154028800909ea 0x4dc350811f0d76 0x1bdc00681470d06 0x17403f80050096) (w 0x35140018001000e 0x83437740058006 0x12c51486d90646 0x1fc095829300d2))))) (q (q (q (w 0x1c001800500ba 0xbdc05340058002 0x1fc0f180d5095a 0x2401887628013) (w 0x4003807f0256 0x1402e811f0d22 0x14c38040098006 0x1d4c00480e50ec6)) (q (w 0x1402e807f0256 0x60008003000e 0x43a489f30005 0x1a40bd4001802a) (w 0x4071400380ba 0x2002c00b0003 0x4400040078586 0x1400b80008013))) (q (w 0x480070006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h7 h55 h59 h61 h62 h79 h80 h95 h96 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577395 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4107,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1277,(R Z2218 u111 111),Z3559⟩,⟨(R u65 Z452 65),Z1478,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,Z2776,(R (R Z3919 u76 76) u79 79)⟩,⟨Z1065,Z2027,(R u127 (R u125 Z3162 125) 127),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1329 82),(R u112 Z2261 112),Z3596⟩,⟨Z531,(R u96 Z1528 96),Z2636,Z3837⟩,⟨Z924,(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),(R Z3937 u76 76)⟩,⟨(R u82 Z1113 82),Z2080,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4029⟩⟩,⟨⟨⟨Z261,Z4158,Z261,Z261⟩,Z1381,(R u125 Z2321 125),Z3680⟩,⟨(R Z591 u16 16),(R u34 (R u1 Z1669 1) 34),Z2678,Z3876⟩,⟨Z964,Z1899,(R u125 Z2955 125),(R Z3959 u78 78)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2116,Z3341,Z4048⟩⟩,⟨⟨(R u7 Z363 7),(R u96 Z1421 96),(R u63 Z2399 63),Z3738⟩,⟨Z663,Z1746,(R (R Z2724 u55 55) u61 61),(R Z3900 u72 72)⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R Z3017 u126 126),(R Z3978 u79 79)⟩,⟨Z1235,Z2171,Z3491,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4111,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1288,Z2223,Z3572⟩,⟨Z471,(R u125 Z1491 125),(R u98 (R u82 Z2583 82) 98),Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),Z1796,(R Z2800 u126 126),(R Z3923 u76 76)⟩,⟨Z1072,(R u112 Z2042 112),(R u127 (R u125 Z3166 125) 127),Z4013⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4131,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1341,Z2281,Z3632⟩,⟨(R (R Z559 u76 76) u79 79),(R u63 Z1569 63),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z936,Z1866,(R Z2911 u128 128),(R Z3943 u78 78)⟩,⟨Z1129,Z2091,Z3317,Z4034⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4163,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1391 u123 123),(R u62 Z2335 62),Z3686⟩,⟨Z622,(R u98 (R u65 Z1695 65) 98),Z2682,Z3880⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z2965,(R Z3964 u79 79)⟩,⟨Z1192,(R u34 Z2126 34),Z3445,Z4054⟩⟩,⟨⟨Z372,Z1429,(R u112 (R u80 Z2474 80) 112),Z3763⟩,⟨(R (R Z667 u78 78) u79 79),Z1763,Z2736,(R Z3905 u72 72)⟩,⟨Z1032,(R u7 Z1965 7),(R Z3094 u59 59),Z3983⟩,⟨Z1247,Z2179,Z3505,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4117,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1303 18),Z2233,Z3578⟩,⟨Z516,Z1506,Z2604,Z3826⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2859,(R Z3928 u76 76)⟩,⟨(R u18 Z1081 18),(R u112 Z2054 112),(R u62 (R Z3198 u61 61) 62),Z4020⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4146,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1355,(R Z2300 u61 61),Z3639⟩,⟨(R Z564 u79 79),(R Z1574 u32 32),Z2653,Z3861⟩,⟨Z949,Z1875,(R (R Z2933 u59 59) u61 61),(R Z3949 u78 78)⟩,⟨(R u7 Z1141 7),Z2097,Z3325,Z4039⟩⟩,⟨⟨(R u7 Z314 7),Z1397,(R u62 Z2348 62),Z3718⟩,⟨Z627,(R u98 Z1732 98),Z2696,Z3884⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),(R u62 Z2977 62),(R Z3969 u79 79)⟩,⟨(R u96 Z1210 96),(R u98 Z2145 98),Z3458,Z4059⟩⟩,⟨⟨(R u1 Z426 1),Z1447,Z2488,Z3786⟩,⟨Z681,Z1768,(R Z2749 u119 119),(R Z3910 u72 72)⟩,⟨Z1044,(R (R Z2005 u111 111) u119 119),Z3113,Z3992⟩,⟨Z1259,(R Z2193 u59 59),Z3524,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4121,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1319 82),Z2252,Z3591⟩,⟨Z521,(R u62 Z1510 62),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R Z2884 u55 55),(R Z3933 u76 76)⟩,⟨(R u18 Z1089 18),Z2067,(R u62 (R Z3202 u61 61) 62),Z4024⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4153,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1367 u59 59),Z2309,Z3661⟩,⟨Z581,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2664,Z3868⟩,⟨Z960,Z1887,(R u125 Z2943 125),(R Z3955 u78 78)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2111,Z3333,Z4044⟩⟩,⟨⟨(R u7 Z320 7),Z1404,(R (R Z2380 u78 78) u126 126),Z3724⟩,⟨Z632,(R u98 Z1739 98),Z2706,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3001,(R Z3974 u79 79)⟩,⟨(R u96 Z1217 96),(R u98 Z2157 98),Z3465,Z4063⟩⟩,⟨⟨(R u65 Z446 65),(R Z1469 u61 61),Z2537,Z3792⟩,⟨(R u7 Z735 7),Z1780,(R u62 Z2761 62),(R Z3914 u72 72)⟩,⟨Z1057,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z3996⟩,⟨Z1265,Z2200,Z3539,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4108,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1282,(R (R Z2219 u111 111) u123 123),Z3560⟩,⟨Z455,(R u125 Z1480 125),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,Z2782,(R Z3920 u76 76)⟩,⟨Z1069,Z2030,(R u127 (R u125 Z3163 125) 127),Z4009⟩⟩,⟨⟨⟨Z146,Z4128,Z146,Z146⟩,(R u82 Z1331 82),(R u112 Z2266 112),Z3611⟩,⟨Z532,(R (R Z1551 u78 78) u126 126),(R (R Z2641 u119 119) u123 123),Z3839⟩,⟨Z926,Z1852,(R (R Z2907 u119 119) u128 128),(R Z3938 u76 76)⟩,⟨(R u82 Z1115 82),Z2083,(R u63 (R u62 Z3265 62) 63),Z4030⟩⟩,⟨⟨⟨Z262,Z4159,Z262,Z262⟩,(R Z1388 u95 95),(R u125 Z2322 125),Z3682⟩,⟨Z618,(R u98 (R u65 Z1689 65) 98),Z2679,Z3877⟩,⟨Z966,Z1901,(R u125 Z2956 125),(R Z3961 u79 79)⟩,⟨Z1182,Z2117,Z3384,Z4051⟩⟩,⟨⟨Z365,Z1424,(R u63 Z2401 63),Z3739⟩,⟨Z664,Z1751,(R (R Z2726 u55 55) u61 61),(R Z3901 u72 72)⟩,⟨Z1023,(R u98 Z1949 98),Z3071,(R Z3979 u79 79)⟩,⟨Z1236,Z2172,Z3493,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1290 18),Z2226,Z3574⟩,⟨Z472,(R u125 Z1493 125),(R u98 (R u82 Z2586 82) 98),Z3809⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),(R Z2801 u126 126),(R Z3924 u76 76)⟩,⟨Z1074,Z2043,(R (R u125 Z3175 125) u126 126),Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4142,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1342,Z2283,Z3633⟩,⟨(R (R Z560 u76 76) u79 79),(R u63 Z1571 63),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z937,Z1867,Z2912,(R Z3944 u78 78)⟩,⟨Z1130,Z2093,Z3318,Z4036⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4165,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R Z1392 u95 95) u123 123),Z2336,Z3697⟩,⟨Z624,(R u34 (R Z1729 u2 2) 34),Z2690,Z3881⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R u62 Z2966 62),(R Z3965 u79 79)⟩,⟨Z1198,(R u34 Z2131 34),Z3446,Z4055⟩⟩,⟨⟨Z406,(R u96 Z1433 96),(R u112 (R u80 Z2476 80) 112),Z3773⟩,⟨(R (R Z668 u78 78) u79 79),Z1764,(R u125 Z2743 125),(R Z3906 u72 72)⟩,⟨Z1038,Z1969,(R Z3096 u59 59),Z3984⟩,⟨Z1248,Z2181,Z3512,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1308 18),Z2239,Z3579⟩,⟨Z518,(R u62 Z1507 62),(R (R Z2615 u55 55) u59 59),Z3827⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R Z2880 u55 55),(R Z3929 u76 76)⟩,⟨(R u18 Z1082 18),(R Z2060 u72 72),(R u62 (R Z3199 u61 61) 62),Z4021⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4148,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1363 u59 59),(R Z2302 u61 61),Z3641⟩,⟨Z568,(R u96 (R u80 Z1644 80) 96),Z2654,Z3862⟩,⟨Z950,Z1880,(R (R Z2934 u59 59) u61 61),(R Z3950 u78 78)⟩,⟨(R Z1151 u55 55),Z2102,Z3327,Z4040⟩⟩,⟨⟨(R u7 Z315 7),Z1398,(R u62 Z2349 62),Z3719⟩,⟨Z628,(R u98 Z1735 98),Z2697,Z3885⟩,⟨(R u18 Z985 18),Z1929,(R u62 Z2978 62),(R Z3970 u79 79)⟩,⟨Z1212,(R u98 Z2148 98),Z3460,Z4060⟩⟩,⟨⟨(R u65 Z434 65),Z1452,Z2499,Z3787⟩,⟨(R Z694 u16 16),Z1777,Z2753,(R Z3911 u72 72)⟩,⟨Z1051,(R (R Z2006 u71 71) u111 111),Z3117,Z3993⟩,⟨Z1260,(R Z2195 u59 59),Z3525,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4122,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1323 82),(R u112 Z2254 112),Z3593⟩,⟨Z522,(R u62 Z1519 62),Z2623,Z3832⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2897,(R Z3934 u76 76)⟩,⟨(R u82 Z1103 82),Z2070,(R u63 Z3235 63),Z4026⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1369,(R u125 Z2310 125),Z3665⟩,⟨(R Z586 u16 16),(R u34 (R u1 Z1663 1) 34),Z2665,Z3873⟩,⟨Z961,Z1892,(R u125 Z2944 125),(R Z3956 u78 78)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2112,Z3335,Z4045⟩⟩,⟨⟨(R u7 Z326 7),Z1410,(R u63 Z2394 63),Z3733⟩,⟨Z633,(R u98 Z1740 98),Z2710,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3007,(R Z3975 u79 79)⟩,⟨(R u96 Z1223 96),(R u98 Z2160 98),Z3467,Z4079⟩⟩,⟨⟨(R u65 Z447 65),(R Z1470 u61 61),Z2538,Z3793⟩,⟨(R Z747 u16 16),Z1781,(R u62 Z2762 62),(R Z3915 u72 72)⟩,⟨Z1058,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z3998⟩,⟨Z1267,Z2205,Z3543,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4109,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1285,(R (R Z2221 u111 111) u123 123),Z3563⟩,⟨Z459,(R u125 Z1482 125),(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨(R u82 (R u65 Z859 65) 82),Z1794,Z2783,(R Z3921 u76 76)⟩,⟨Z1070,(R u112 Z2039 112),(R u127 (R u125 Z3164 125) 127),Z4010⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,(R u82 Z1332 82),(R Z2273 u76 76),Z3613⟩,⟨Z554,(R u63 Z1566 63),(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨Z934,Z1854,(R (R Z2909 u119 119) u128 128),(R (R Z3940 u78 78) u79 79)⟩,⟨(R u82 Z1120 82),Z2086,(R u63 (R u62 Z3266 62) 63),Z4031⟩⟩,⟨⟨⟨Z283,Z4160,Z283,Z283⟩,(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3683⟩,⟨Z620,(R u98 (R u65 Z1692 65) 98),Z2680,Z3878⟩,⟨Z967,Z1903,(R u125 Z2957 125),(R Z3962 u79 79)⟩,⟨Z1186,(R u34 Z2119 34),Z3437,Z4052⟩⟩,⟨⟨Z366,(R u96 Z1425 96),(R u63 Z2402 63),Z3741⟩,⟨(R (R Z665 u78 78) u79 79),Z1752,(R u125 Z2734 125),(R Z3902 u72 72)⟩,⟨Z1025,Z1955,(R Z3092 u59 59),Z3981⟩,⟨Z1239,Z2175,Z3495,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1293 18),Z2227,Z3575⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3814⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R Z2804 u126 126),(R Z3926 u76 76)⟩,⟨Z1076,(R u112 Z2045 112),(R u62 Z3194 62),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4144,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1343,(R Z2297 u61 61),Z3635⟩,⟨(R (R Z561 u76 76) u79 79),(R u63 Z1572 63),Z2647,Z3859⟩,⟨Z940,Z1872,Z2922,(R Z3945 u78 78)⟩,⟨(R u7 Z1132 7),Z2094,Z3319,Z4037⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1393 u95 95) u123 123),(R u62 Z2337 62),Z3703⟩,⟨Z625,(R u98 Z1730 98),Z2691,Z3882⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),(R u62 Z2971 62),(R Z3967 u79 79)⟩,⟨Z1201,(R u34 Z2132 34),Z3452,Z4057⟩⟩,⟨⟨(R u1 Z417 1),(R u96 Z1438 96),(R u112 (R u80 Z2479 80) 112),Z3774⟩,⟨(R Z670 u79 79),Z1765,(R u125 Z2744 125),(R Z3907 u72 72)⟩,⟨Z1039,(R Z1979 u55 55),Z3111,Z3985⟩,⟨Z1251,Z2183,Z3517,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1311,Z2243,Z3582⟩,⟨Z519,Z1508,(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R Z2881 u55 55),(R Z3930 u76 76)⟩,⟨(R u18 Z1083 18),Z2064,(R u62 (R Z3200 u61 61) 62),Z4022⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4149,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1364 u59 59),Z2307,Z3644⟩,⟨Z569,(R u96 (R u80 Z1646 80) 96),Z2655,Z3864⟩,⟨Z951,Z1881,(R (R Z2935 u59 59) u61 61),(R Z3951 u78 78)⟩,⟨Z1156,Z2103,Z3328,Z4042⟩⟩,⟨⟨(R u7 Z317 7),Z1402,(R u112 Z2356 112),Z3721⟩,⟨Z630,(R u98 Z1736 98),Z2699,Z3886⟩,⟨Z995,(R u98 Z1932 98),Z2994,(R Z3971 u79 79)⟩,⟨(R u96 Z1213 96),(R u98 Z2151 98),Z3462,Z4061⟩⟩,⟨⟨(R u65 Z441 65),Z1458,Z2511,Z3789⟩,⟨(R Z695 u16 16),Z1778,(R u62 Z2755 62),(R Z3912 u72 72)⟩,⟨Z1052,(R (R Z2007 u71 71) u119 119),(R (R Z3118 u123 123) u128 128),Z3994⟩,⟨Z1262,(R Z2196 u59 59),Z3536,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1325 82),(R u112 Z2255 112),Z3594⟩,⟨Z524,(R u62 Z1520 62),Z2624,Z3833⟩,⟨Z917,(R u98 Z1836 98),Z2898,(R Z3935 u76 76)⟩,⟨(R u82 Z1107 82),Z2076,(R u63 Z3236 63),Z4027⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4155,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1370,(R u125 Z2312 125),Z3670⟩,⟨(R Z587 u16 16),(R u34 (R u1 Z1666 1) 34),Z2671,Z3874⟩,⟨Z962,Z1893,(R u125 Z2945 125),(R Z3957 u78 78)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2114,Z3337,Z4046⟩⟩,⟨⟨(R u7 Z356 7),Z1414,(R u63 Z2396 63),Z3735⟩,⟨Z634,(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),(R Z3898 u72 72)⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R Z3012 u126 126),(R Z3976 u79 79)⟩,⟨(R u96 Z1226 96),Z2166,Z3488,Z4080⟩⟩,⟨⟨(R u65 Z449 65),(R Z1471 u61 61),Z2539,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R u62 Z2767 62),(R Z3916 u72 72)⟩,⟨Z1063,Z2011,(R Z3123 u128 128),Z4005⟩,⟨Z1273,Z2211,Z3547,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3570⟩,⟨Z460,(R u125 Z1483 125),(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),Z1795,Z2795,(R Z3922 u76 76)⟩,⟨Z1071,Z2040,(R u127 (R u125 Z3165 125) 127),Z4012⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,Z1337,Z2276,Z3620⟩,⟨Z558,(R u63 Z1568 63),(R Z2644 u123 123),Z3841⟩,⟨Z935,Z1860,(R (R Z2910 u119 119) u128 128),(R Z3942 u78 78)⟩,⟨Z1126,Z2088,(R u63 Z3269 63),Z4032⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4162,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R (R Z1390 u95 95) u123 123),Z2329,Z3684⟩,⟨Z621,(R u98 (R u65 Z1694 65) 98),Z2681,Z3879⟩,⟨Z970,Z1905,(R Z2962 u123 123),(R Z3963 u79 79)⟩,⟨Z1189,(R u34 Z2122 34),Z3439,Z4053⟩⟩,⟨⟨Z369,(R u96 Z1427 96),(R u112 Z2472 112),Z3756⟩,⟨(R (R Z666 u78 78) u79 79),Z1754,(R u125 Z2735 125),(R Z3904 u72 72)⟩,⟨Z1027,Z1958,(R Z3093 u59 59),Z3982⟩,⟨Z1242,Z2177,Z3496,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1299 18),Z2231,Z3577⟩,⟨Z512,Z1500,Z2594,Z3823⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R Z2805 u126 126),(R Z3927 u76 76)⟩,⟨(R u18 Z1077 18),(R u112 Z2051 112),(R u62 Z3196 62),Z4018⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4145,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1353,(R Z2299 u61 61),Z3637⟩,⟨(R (R Z563 u76 76) u79 79),(R u63 Z1573 63),Z2652,Z3860⟩,⟨Z948,Z1874,Z2932,(R Z3948 u78 78)⟩,⟨Z1140,Z2096,Z3323,Z4038⟩⟩,⟨⟨(R u7 Z310 7),Z1394,(R u62 Z2339 62),Z3716⟩,⟨Z626,(R u98 Z1731 98),Z2693,Z3883⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R u62 Z2972 62),(R Z3968 u79 79)⟩,⟨(R Z1203 u32 32),(R u34 Z2134 34),Z3456,Z4058⟩⟩,⟨⟨(R u1 Z423 1),(R Z1444 u76 76),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3784⟩,⟨Z676,Z1766,(R u125 Z2746 125),(R Z3908 u72 72)⟩,⟨Z1043,Z1985,Z3112,Z3986⟩,⟨Z1256,(R Z2191 u59 59),Z3521,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4120,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1316 82),(R u112 Z2250 112),Z3589⟩,⟨Z520,(R u62 Z1509 62),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R Z2883 u55 55),(R Z3932 u76 76)⟩,⟨(R u18 Z1087 18),Z2065,(R u62 (R Z3201 u61 61) 62),Z4023⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4150,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1366 u59 59),(R u125 Z2308 125),Z3651⟩,⟨Z575,(R u96 (R u80 Z1649 80) 96),Z2656,Z3866⟩,⟨Z952,Z1882,(R (R Z2938 u59 59) u61 61),(R Z3954 u78 78)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2106,Z3331,Z4043⟩⟩,⟨⟨(R u7 Z318 7),Z1403,(R u112 Z2357 112),Z3722⟩,⟨Z631,(R u98 Z1737 98),Z2700,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2995,(R Z3973 u79 79)⟩,⟨Z1215,(R u98 Z2154 98),Z3463,Z4062⟩⟩,⟨⟨(R u65 Z443 65),Z1461,Z2512,Z3791⟩,⟨(R Z697 u16 16),Z1779,Z2757,(R Z3913 u72 72)⟩,⟨Z1053,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z3995⟩,⟨Z1264,Z2198,Z3538,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1328 82),Z2257,Z3595⟩,⟨Z529,(R u96 Z1527 96),Z2630,Z3835⟩,⟨Z922,(R u98 Z1837 98),Z2904,(R Z3936 u76 76)⟩,⟨(R u82 Z1109 82),Z2077,(R u63 Z3246 63),Z4028⟩⟩,⟨⟨⟨Z249,Z4156,Z249,Z249⟩,Z1375,(R u125 Z2319 125),Z3675⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1668 1) 34),Z2673,Z3875⟩,⟨Z963,Z1894,Z2948,(R Z3958 u78 78)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2115,Z3339,Z4047⟩⟩,⟨⟨(R u7 Z357 7),(R Z1415 u32 32),(R u63 Z2398 63),Z3737⟩,⟨Z644,(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),(R Z3899 u72 72)⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R Z3016 u126 126),(R Z3977 u79 79)⟩,⟨(R Z1231 u72 72),Z2170,Z3489,Z4081⟩⟩,⟨⟨(R u65 Z450 65),(R Z1473 u61 61),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,(R u62 Z2768 62),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1064,Z2021,(R u127 (R u125 Z3161 125) 127),Z4006⟩,⟨Z1274,(R (R Z2217 u111 111) u123 123),Z3553,Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
