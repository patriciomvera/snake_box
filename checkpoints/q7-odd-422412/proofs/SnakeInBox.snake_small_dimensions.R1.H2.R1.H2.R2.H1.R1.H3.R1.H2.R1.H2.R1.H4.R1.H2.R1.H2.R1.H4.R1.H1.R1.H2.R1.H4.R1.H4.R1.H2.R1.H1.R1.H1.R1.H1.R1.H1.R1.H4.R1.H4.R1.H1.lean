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
private def s2526713 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1515697) (lf 1056831) (lf 141838208024582)) (node (lf 6107127827) (lf 132505178595533) (lf 3424615) (lf 6107127827)) (node (lf 129204361715851) (lf 6241869853) (lf 131953073193006) (lf 129204361715851)) (node (lf 16443154611) (lf 132507057873069) (lf 16443154611) (lf 16443154611))) (node (node (lf 11476885643) (lf 1035941177416278150) (lf 3391773) (lf 11476885643)) (node (lf 10470228112) (lf 118211795902611) (lf 3359091) (lf 10470228112)) (node (lf 3288719403) (lf 16242262243) (lf 1687630) (lf 3288719403)) (node (lf 101167352037526) (lf 63228563054643) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 12013707411) (lf 1663051) (lf 3408183) (lf 12013707411)) (node (lf 127005875314855) (lf 1761367) (lf 3359103) (lf 127005875314855)) (node (lf 11879702673) (lf 66527500754985) (lf 1982578) (lf 11879702673)) (node (lf 16711622837) (lf 8121131061) (lf 16711622837) (lf 16711622837))) (node (node (lf 118209782161559) (lf 14027432139) (lf 3211591) (lf 118209782161559)) (node (lf 12416589993) (lf 136903762043093) (lf 133050571571216) (lf 12416589993)) (node (lf 63225878470707) (lf 1630362445917470794) (lf 63225878470707) (lf 63225878470707)) (node (lf 4094124061) (lf 136905573990584) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 9799024774) (lf 1745097) (lf 1056881) (lf 9799024774)) (node (lf 102814874558611) (lf 132505178595473) (lf 3309929) (lf 102814874558611)) (node (lf 4094009387) (lf 121510733389981) (lf 1490998) (lf 4094009387)) (node (lf 16443220149) (lf 13577380161132188991568) (lf 16443220149) (lf 16443220149))) (node (node (lf 385041) (lf 7047028807) (lf 3522847) (lf 385041)) (node (lf 1482925) (lf 1089990970819895442) (lf 3375481) (lf 1482925)) (node (lf 97318524510375) (lf 1612345848116068390) (lf 133054732320846) (lf 97318524510375)) (node (lf 66524279136309) (lf 1666395090623021106) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 14161436819) (lf 12175256455500821782538) (lf 3522871) (lf 14161436819)) (node (lf 819750800968704134) (lf 119311441748167) (lf 3473791) (lf 819750800968704134)) (node (lf 16174686381) (lf 136905372803303) (lf 133056342933606) (lf 16174686381)) (node (lf 1531963) (lf 134706416484532) (lf 1531963) (lf 1531963))) (node (node (lf 963853893275631750) (lf 1695823) (lf 3359063) (lf 963853893275631750)) (node (lf 1400875) (lf 136903762043033) (lf 1245208) (lf 1400875)) (node (lf 133602945179827) (lf 15906726091) (lf 133602945179827) (lf 133602945179827)) (node (lf 12685107357) (lf 1990875) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 11208417415) (lf 56630687948871) (lf 3195139) (lf 11208417415)) (node (lf 981870491076804746) (lf 1728595) (lf 3441003) (lf 981870491076804746)) (node (lf 12684992683) (lf 778331) (lf 136351656640566) (lf 12684992683)) (node (lf 11437260579666835849238) (lf 132507057660081) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 385031) (lf 14027399367) (lf 3211559) (lf 385031)) (node (lf 56628540153895) (lf 7852433491) (lf 3473785) (lf 56628540153895)) (node (lf 11812593830) (lf 127558852821158) (lf 1785946) (lf 11812593830)) (node (lf 66524279021593) (lf 16309313715) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 3691192343) (lf 120410416439435) (lf 3473723) (lf 3691192343)) (node (lf 3825541159) (lf 118761685926086) (lf 100065222246416) (lf 3825541159)) (node (lf 132503030800529) (lf 136904835915945) (lf 133057014022256) (lf 132503030800529)) (node (lf 11584834533905444192282) (lf 13872528070710125068344) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 10268893321) (lf 114363102478534) (lf 3359067) (lf 10268893321)) (node (lf 58827026554891) (lf 1794139) (lf 113260167282716) (lf 58827026554891)) (node (lf 1089971177462849682) (lf 1941613) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 4228341815) (lf 1794235) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 221195) (lf 127008023060679) (lf 3482023) (lf 221195)) (node (lf 1288081174635429910) (lf 63227757748243) (lf 3408241) (lf 1288081174635429910)) (node (lf 15906250925) (lf 63229100089443) (lf 131953878499386) (lf 15906250925)) (node (lf 101717107859607) (lf 132506990543024) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 936845489248239752) (lf 15638077641) (lf 3440943) (lf 936845489248239752)) (node (lf 10847144907794660253702) (lf 14832836821) (lf 3391869) (lf 10847144907794660253702)) (node (lf 11879702701) (lf 66528037642343) (lf 136354072559706) (lf 11879702701)) (node (lf 12416639129) (lf 8121131123) (lf 12416639129) (lf 12416639129))) (node (node (lf 3691175943) (lf 6241755211) (lf 3178821) (lf 3691175943)) (node (lf 7046897705) (lf 1777753) (lf 1179664) (lf 7046897705)) (node (lf 32439284441139) (lf 1080992019110232232) (lf 32439284441139) (lf 32439284441139)) (node (lf 846779546229620890) (lf 136905641107641) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 3959660571) (lf 1712209) (lf 3318163) (lf 3959660571)) (node (lf 96218878664843) (lf 12765570287405265141786) (lf 136349911810076) (lf 96218878664843)) (node (lf 4094074931) (lf 7315742765) (lf 4094074931) (lf 4094074931)) (node (lf 516151) (lf 1711438234930479164) (lf 516151) (lf 516151))))) (node (node (node (node (lf 1138823) (lf 12617973936) (lf 778303) (lf 1138823)) (node (lf 3959644171) (lf 114912858316945) (lf 3457383) (lf 3959644171)) (node (lf 1053937981860438154) (lf 6241820701) (lf 102266795671606) (lf 1053937981860438154)) (node (lf 12685090997) (lf 132507057627309) (lf 12685090997) (lf 12685090997))) (node (node (lf 13624369291) (lf 1035945575462789254) (lf 3408159) (lf 13624369291)) (node (lf 160532187676712) (lf 133605361377491) (lf 3391859) (lf 160532187676712)) (node (lf 34637770743847) (lf 1892455) (lf 126457662455886) (lf 34637770743847)) (node (lf 100617260679318) (lf 1666395641519816786) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10403111059) (lf 58829979623499) (lf 3424567) (lf 10403111059)) (node (lf 100617059360903) (lf 12617996333166656897046) (lf 3383707) (lf 100617059360903)) (node (lf 16174686383) (lf 57731273269289) (lf 2031736) (lf 16174686383)) (node (lf 16711622825) (lf 136905641320661) (lf 16711622825) (lf 16711622825))) (node (node (lf 118209782145171) (lf 15906480331) (lf 3342663) (lf 118209782145171)) (node (lf 15637815465) (lf 119311441764505) (lf 136349106503696) (lf 15637815465)) (node (lf 63225610002451) (lf 1630362445917470762) (lf 63225610002451) (lf 63225610002451)) (node (lf 4094009373) (lf 136904768684216) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 319495) (lf 1745101) (lf 8658034801) (lf 319495)) (node (lf 120407060603027) (lf 132505178579089) (lf 3342697) (lf 120407060603027)) (node (lf 4094042157) (lf 121510666338508) (lf 126456051843126) (lf 4094042157)) (node (lf 9002857885867424759956) (lf 13577380161132188991536) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 647185) (lf 5973352521) (lf 3178789) (lf 647185)) (node (lf 12081004712) (lf 1089990970954113170) (lf 3408249) (lf 12081004712)) (node (lf 96768768688294) (lf 1612345298024710182) (lf 136353267253326) (lf 96768768688294)) (node (lf 31339772715033) (lf 16443662515) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 1220629) (lf 120410416455883) (lf 3359035) (lf 1220629)) (node (lf 1035923583082487942) (lf 119311441748119) (lf 3506559) (lf 1035923583082487942)) (node (lf 132503030833297) (lf 132506789404873) (lf 136354877866086) (lf 132503030833297)) (node (lf 11584834534455804051498) (lf 2039929) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 963870385950048390) (lf 5436465223) (lf 3424599) (lf 963870385950048390)) (node (lf 58827026571307) (lf 136903762026649) (lf 126454038577176) (lf 58827026571307)) (node (lf 102816485367955) (lf 15906726059) (lf 102816485367955) (lf 102816485367955)) (node (lf 12685058205) (lf 1990843) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 13355901063) (lf 12027664488512367419398) (lf 3293443) (lf 13355901063)) (node (lf 10478164998020038606868) (lf 63227757764691) (lf 3457387) (lf 10478164998020038606868)) (node (lf 15906218155) (lf 778327) (lf 1523770) (lf 15906218155)) (node (lf 11437260579116744491030) (lf 132506789224625) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 647215) (lf 14564270279) (lf 3309863) (lf 647215)) (node (lf 30239724199943) (lf 6241853525) (lf 3187075) (lf 30239724199943)) (node (lf 11745444006) (lf 127558852591782) (lf 126458467762266) (lf 11745444006)) (node (lf 12416639157) (lf 16309182643) (lf 12416639157) (lf 12416639157))) (node (node (lf 5838675991) (lf 129206509461643) (lf 3522875) (lf 5838675991)) (node (lf 7046766631) (lf 118761685926038) (lf 102264245534736) (lf 7046766631)) (node (lf 16174686353) (lf 136905372803273) (lf 136355548954736) (lf 16174686353)) (node (lf 103916399648939) (lf 13872528070709319761976) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14563877015) (lf 13960339658) (lf 3391835) (lf 14563877015)) (node (lf 58827831861259) (lf 51133398212635) (lf 1277980) (lf 58827831861259)) (node (lf 1089973376486105234) (lf 7584194667) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 4228341807) (lf 133056612221114) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 352267) (lf 127008023109831) (lf 3514795) (lf 352267)) (node (lf 1286297) (lf 12470404365078758055954) (lf 3441009) (lf 1286297)) (node (lf 15906349229) (lf 133606435250403) (lf 133053390143546) (lf 15906349229)) (node (lf 100617327796375) (lf 132506722107568) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1204243) (lf 15638143177) (lf 3457327) (lf 1204243)) (node (lf 100617059377319) (lf 16443449557) (lf 3416479) (lf 100617059377319)) (node (lf 132503030849709) (lf 62129454243913) (lf 1884262) (lf 132503030849709)) (node (lf 16711622839) (lf 7852679253) (lf 16711622839) (lf 16711622839))) (node (node (lf 5838921751) (lf 7315497035) (lf 3195205) (lf 5838921751)) (node (lf 11879653543) (lf 66526426882073) (lf 126453501706256) (lf 11879653543)) (node (lf 63225610018867) (lf 1117020816129196200) (lf 63225610018867) (lf 63225610018867)) (node (lf 1548349) (lf 136904835801273) (lf 1548349) (lf 1548349))) (node (node (lf 6107144219) (lf 62127843434513) (lf 3514795) (lf 6107144219)) (node (lf 129204361732267) (lf 14698569931) (lf 102266258800686) (lf 129204361732267)) (node (lf 4094107701) (lf 7584194637) (lf 4094107701) (lf 4094107701)) (node (lf 516143) (lf 1711438234930348092) (lf 516143) (lf 516143))))) (node (node (node (node (lf 1204359) (lf 178126521466952) (lf 210015311609918) (lf 1204359)) (node (lf 6107127819) (lf 132505178595529) (lf 3539303) (lf 6107127819)) (node (lf 1053944578930204810) (lf 12839352759550854397980) (lf 113261912113206) (lf 1053944578930204810)) (node (lf 12416622741) (lf 130307833036972) (lf 12416622741) (lf 12416622741))) (node (node (lf 13624500363) (lf 5436416071) (lf 3440927) (lf 13624500363)) (node (lf 1417385) (lf 120410953375891) (lf 3424627) (lf 1417385)) (node (lf 3154468903) (lf 1612345848116297798) (lf 128656685744206) (lf 3154468903)) (node (lf 1515577) (lf 1666395641519816754) (lf 1515577) (lf 1515577))) (node (node (lf 12013723795) (lf 58829979639883) (lf 3473719) (lf 12013723795)) (node (lf 127005875364007) (lf 12617996333166656798742) (lf 3408255) (lf 127005875364007)) (node (lf 132503030849681) (lf 66528037642281) (lf 128658296356966) (lf 132503030849681)) (node (lf 16711622809) (lf 136905641320629) (lf 16711622809) (lf 16711622809))) (node (node (lf 118209782145159) (lf 14832771277) (lf 3244363) (lf 118209782145159)) (node (lf 15637881001) (lf 136903762043081) (lf 100065759117336) (lf 15637881001)) (node (lf 102816619602099) (lf 1630362445917274154) (lf 102816619602099) (lf 102816619602099)) (node (lf 12685107381) (lf 1121530463204868280) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 581639) (lf 14228750536) (lf 3162371) (lf 581639)) (node (lf 102814874558603) (lf 132505178546321) (lf 3359083) (lf 102814874558603)) (node (lf 7315267629) (lf 6376087639) (lf 128655075131446) (lf 7315267629)) (node (lf 11437260579666835947558) (lf 13577380161132188794928) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 5301985297) (lf 7047094345) (lf 3227941) (lf 5301985297)) (node (lf 1368103) (lf 1744981) (lf 3424633) (lf 1368103)) (node (lf 96768768688294) (lf 128108608413863) (lf 1753174) (lf 96768768688294)) (node (lf 66524279136281) (lf 134706483716307) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 810733705035423890) (lf 129206509478091) (lf 3391803) (lf 810733705035423890)) (node (lf 1035927981128999046) (lf 119311441649815) (lf 3539327) (lf 1035927981128999046)) (node (lf 11879653521) (lf 132506789404841) (lf 131957099724906) (lf 11879653521)) (node (lf 11584834534455804051482) (lf 13872528070710125199448) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 10268893333) (lf 114912858300615) (lf 3490135) (lf 10268893333)) (node (lf 58827831877675) (lf 136903761928345) (lf 131951596797976) (lf 58827831877675)) (node (lf 102816619585683) (lf 15772442795) (lf 102816619585683) (lf 102816619585683)) (node (lf 12684992669) (lf 1925339) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 13356032135) (lf 12027736546106405347334) (lf 3326211) (lf 13356032135)) (node (lf 8117414155484147122316) (lf 63228026200147) (lf 3539307) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 778319) (lf 126456320278586) (lf 12685025453)) (node (lf 101717107957927) (lf 132506990739664) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5436219409) (lf 15638012103) (lf 3162411) (lf 5436219409)) (node (lf 56628540203047) (lf 14564368595) (lf 3219847) (lf 56628540203047)) (node (lf 1450033) (lf 127008761233574) (lf 128657491050586) (lf 1450033)) (node (lf 136901614297269) (lf 1099011914909499570) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 47832447000599) (lf 1053962173263995018) (lf 3350935) (lf 47832447000599)) (node (lf 3825606697) (lf 118761685827734) (lf 113259361976336) (lf 3825606697)) (node (lf 8855234388183685070992) (lf 136905372803241) (lf 136355683172466) (lf 8855234388183685070992)) (node (lf 12685107379) (lf 136905641238745) (lf 12685107379) (lf 12685107379))) (node (node (lf 14563877001) (lf 13960339654) (lf 3490139) (lf 14563877001)) (node (lf 10994520702001000833034) (lf 12765570287955625000986) (lf 128653330300956) (lf 10994520702001000833034)) (node (lf 1482805) (lf 62129722712109) (lf 1482805) (lf 1482805)) (node (lf 516155) (lf 7852630077) (lf 516155) (lf 516155)))) (node (node (node (lf 614411) (lf 118211393151111) (lf 3547567) (lf 614411)) (node (lf 1286289) (lf 120410953392339) (lf 3457393) (lf 1286289)) (node (lf 15906218125) (lf 15705358563) (lf 136351925076026) (lf 15906218125)) (node (lf 101167352135846) (lf 1990771) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 3422773267) (lf 15638012041) (lf 3522863) (lf 3422773267)) (node (lf 127005338443943) (lf 16443482325) (lf 3473789) (lf 127005338443943)) (node (lf 11879702697) (lf 62129454243881) (lf 1917034) (lf 11879702697)) (node (lf 136901614297257) (lf 7852679221) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 118207768879251) (lf 6241787981) (lf 3227973) (lf 118207768879251)) (node (lf 12416524455) (lf 66526426865689) (lf 128652524994576) (lf 12416524455)) (node (lf 63225878454323) (lf 1117024664621220008) (lf 63225878454323) (lf 63225878454323)) (node (lf 4094124085) (lf 136905574121688) (lf 4094124085) (lf 4094124085))) (node (node (lf 50031738724379) (lf 62127843418129) (lf 3359079) (lf 50031738724379)) (node (lf 102816082649227) (lf 990912328639266970) (lf 113261375242286) (lf 102816082649227)) (node (lf 12416622771) (lf 7584194605) (lf 12416622771) (lf 12416622771)) (node (lf 1548473) (lf 1711438234393477180) (lf 1548473) (lf 1548473))))) (node (node (node (node (lf 1204363) (lf 1679561) (lf 1056889) (lf 1204363)) (node (lf 6107389979) (lf 114912858284177) (lf 3178857) (lf 6107389979)) (node (lf 1417261) (lf 121510733455517) (lf 117659958689846) (lf 1417261)) (node (lf 16443187381) (lf 1974385) (lf 16443187381) (lf 16443187381))) (node (node (lf 139271) (lf 5973286983) (lf 3490079) (lf 139271)) (node (lf 1482921) (lf 981902380739747986) (lf 3252619) (lf 1482921)) (node (lf 11142112670088899674150) (lf 1612345848116297766) (lf 131955220676686) (lf 11142112670088899674150)) (node (lf 31339772813337) (lf 1666395641519685682) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 14161207443) (lf 58829979607051) (lf 3506487) (lf 14161207443)) (node (lf 127005875298439) (lf 12617996332616565440534) (lf 3441023) (lf 127005875298439)) (node (lf 11879686289) (lf 13282196226605859799080) (lf 131956831289446) (lf 11879686289)) (node (lf 9150418326558640242840) (lf 136905641074869) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 819738705199775878) (lf 15906513101) (lf 3162451) (lf 819738705199775878)) (node (lf 15637749897) (lf 119311441666201) (lf 117657945423896) (lf 15637749897)) (node (lf 100617462112403) (lf 1630361895557480490) (lf 100617462112403) (lf 100617462112403)) (node (lf 12685107373) (lf 1990891) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 2617434119) (lf 1630279) (lf 3187075) (lf 2617434119)) (node (lf 120407060603019) (lf 1080978823225868432) (lf 3391851) (lf 120407060603019)) (node (lf 11879686315) (lf 6376087631) (lf 131953610063926) (lf 11879686315)) (node (lf 11437260579666835947542) (lf 13577380161131920359472) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 385035) (lf 7047159881) (lf 3309861) (lf 385035)) (node (lf 30239724216359) (lf 6241820755) (lf 3449251) (lf 30239724216359)) (node (lf 11812593834) (lf 127558852821190) (lf 136353804124246) (lf 11812593834)) (node (lf 66524279119897) (lf 16309313747) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 1237015) (lf 129207314800843) (lf 3440955) (lf 1237015)) (node (lf 3288670247) (lf 118211661586583) (lf 85771570872336) (lf 3288670247)) (node (lf 16174686377) (lf 136904835915977) (lf 136355146301546) (lf 16174686377)) (node (lf 11584834534455803985946) (lf 13872528070710125199416) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 101715094462613) (lf 114363102478534) (lf 3539287) (lf 101715094462613)) (node (lf 58827831894059) (lf 977398781112287384) (lf 136349643374616) (lf 58827831894059)) (node (lf 133603213631667) (lf 1062978719843958954) (lf 133603213631667) (lf 133603213631667)) (node (lf 851282596235411612) (lf 1925307) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 900812294652502150) (lf 118211393167559) (lf 3449251) (lf 900812294652502150)) (node (lf 221207) (lf 63228026216531) (lf 3375473) (lf 221207)) (node (lf 11879686285) (lf 1859683) (lf 128655343566906) (lf 11879686285)) (node (lf 101717107957911) (lf 132506990739632) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 14027202705) (lf 14564335817) (lf 3408175) (lf 14027202705)) (node (lf 56628540137479) (lf 16443416787) (lf 3375485) (lf 56628540137479)) (node (lf 62125695688745) (lf 1908841) (lf 131956025983066) (lf 62125695688745)) (node (lf 12416639145) (lf 2007157) (lf 12416639145) (lf 12416639145))) (node (node (lf 3691175955) (lf 1679437) (lf 3547567) (lf 3691175955)) (node (lf 7046832169) (lf 118211594469526) (lf 119856431841296) (lf 7046832169)) (node (lf 1466419) (lf 1117024664621465768) (lf 1466419) (lf 1466419)) (node (lf 12685107371) (lf 136905641238713) (lf 12685107371) (lf 12685107371))) (node (node (lf 1269787) (lf 13893189830) (lf 3244381) (lf 1269787)) (node (lf 102816082665643) (lf 12765570287955624935450) (lf 131951865233436) (lf 102816082665643)) (node (lf 3825639475) (lf 7315742797) (lf 3825639475) (lf 3825639475)) (node (lf 4228309039) (lf 1711438234930479196) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 5033517067) (lf 963883583378350214) (lf 3383707) (lf 5033517067)) (node (lf 1253521) (lf 133605092925651) (lf 3482023) (lf 1253521)) (node (lf 1433647) (lf 16242229475) (lf 119860592590926) (lf 1433647)) (node (lf 101167352135830) (lf 64329148424243) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 5570453523) (lf 8560262142083443769480) (lf 3359031) (lf 5570453523)) (node (lf 100616656707719) (lf 9003002018649834406036) (lf 3539325) (lf 100616656707719)) (node (lf 132503030849705) (lf 66527500755017) (lf 1966192) (lf 132503030849705)) (node (lf 12416622745) (lf 8121131093) (lf 12416622745) (lf 12416622745))) (node (node (lf 100615582834823) (lf 7315628109) (lf 3293509) (lf 100615582834823)) (node (lf 15637749927) (lf 66526426767385) (lf 131951059927056) (lf 15637749927)) (node (lf 32439284424723) (lf 59930564976683) (lf 32439284424723) (lf 32439284424723)) (node (lf 4094124077) (lf 136905574121656) (lf 4094124077) (lf 4094124077))) (node (node (lf 3959644179) (lf 62127843385361) (lf 3408231) (lf 3959644179)) (node (lf 129205167055019) (lf 1810525) (lf 1425454) (lf 129205167055019)) (node (lf 12685058227) (lf 132507057873101) (lf 12685058227) (lf 12685058227)) (node (lf 1548465) (lf 1056863) (lf 1548465) (lf 1548465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f22abc2370419 0x12bc21c45598986 0xce42a1455b8902 0x12bc256455d8a76) (w 0x12b4257849a8abf 0x12b604385128937 0xf32173c2e70419 0x130420245618672)) (q (w 0x130c2544563883e 0x159e26184c08acb 0x158419285590951 0x130c22545698672) (w 0x117c23c842e8897 0x120a2b5c2050146 0x15be195856d8832 0x10142b3c5670951))) (q (q (w 0x10fa2b9c5610ae3 0x37c1ae45658aca 0x15de10e82768aeb 0x9d42bcc2610aad) (w 0x15f613082748af7 0x13042bfc4c3092d 0xa0c143820c8983 0xa1e20e84288507)) (q (w 0x10122c0c0b5024d 0x107426644cb8996 0x10a62148583880a 0x9da2c2c20f04e9) (w 0x94413b457b8af6 0x162618885308b0f 0x4de09b83450715 0x162e118823705a9)))) (q (q (q (w 0x11f61c4857f08f9 0x3ec2bfc13b025d 0x11dc253845c8b1b 0xf8a182c305040a) (w 0x107c25b445d85d2 0x105e20b8442883f 0x1132221c4c308e1 0x11c6211844d8976)) (q (w 0x9ba23bc443096d 0x131c202458f8436 0x160e2c18448898f 0x10ea173c2e305cd) (w 0x130c21f443b8832 0x16462b28190887f 0x109c0c8841b088d 0x11ae257846a8b27))) (q (q (w 0x11a625484c308d1 0x4ba21ec41d0879 0x12ec25c459581f2 0x106e20d84268b2f) (w 0x2aa213c2e907c1 0x80a2ccc13d0272 0x1134220459b8286 0x167e0c981cd0b3b)) (q (w 0x50c2d0c0c50261 0x169625d84728b47 0x9d22d3c21b04e9 0x101c2a145a9842e) (w 0x7ec0fa84fa8b57 0x16b6062813289f7 0x14f22d7c3130a59 0x16ce2a085b18632))))) (q (q (q (q (w 0x16d6279807b0a61 0xa8617182a105a5 0xe641cb823906b5 0x6041d581728b6f) (w 0x2ec09e81308b73 0x8dc11d839a8b77 0xa3e130828e8b7b 0x16fe13a8277046e)) (q (w 0x14c224ec4190939 0x12322e0c4f30602 0x3bc0e7448d8986 0x2a40e345c383c2) (w 0x12bc25241c7814a 0x1282227c44f094b 0x99c1c244c38986 0x3942e2c39b072e))) (q (q (w 0x172626184968b8f 0x172e25184bb0881 0x12aa20fc41f0941 0x3dc09744a18b2e) (w 0x1736259840c8957 0x173e05180010856 0x128a2e8c0eb01e2 0x130c25445d38976)) (q (w 0x172c0c745d5874a 0x11fa2e5c403074a 0x2251c4a30976 0x88a206c40f081a) (w 0x165c24c440f8462 0x72c2ce81928933 0x15941e9459d82c2 0x103c13945658322)))) (q (q (q (w 0x43c082440f84ee 0x53c0f782028baf 0x176e05280a70bb3 0x114a2eec2850419) (w 0xee41fd441d883a 0x177e05a832a88a7 0x1112225c44b096d 0x94c13b44198832)) (q (w 0x93e127827684a7 0x10aa18ac3150a41 0x119e05184670966 0x124a2f0c02909b1) (w 0x127e2288493893e 0x178e0888115025d 0x120a2f2c0db025d 0x5840e644198832))) (q (q (w 0x123e25d848e8907 0x127c1b145e78882 0x6dc101449f839e 0x17ae20e81ca8bd3) (w 0xff22f6c3370649 0xdcc1c645ef86e6 0x120625784808be3 0xf3a257c21b04ed)) (q (w 0x38c1ad45918b22 0xb5a2f9c3950732 0x61c1e445f5843a 0xf420c3c3dd07c6) (w 0x100c24f45f785b6 0x17e613682d0893f 0x6422fdc02304e5 0xd6220cc3290832)))))) (q (q (q (q (q (w 0x17f61ee83e101ca 0x11622ffc1010265 0x116610280010b9a 0x57e0ac815f0b9d) (w 0xf7a2e6c0ef093d 0x8cc10f4601866e 0x180e0118276843f 0x262302c02909a1)) (q (w 0x1662303c31300a6 0x59c0cf46098366 0x108a305c5990c12 0x159c1e8460d8976) (w 0xcca2b3c3b9080a 0xe5a307c2390462 0xdcc1b04611829e 0x18561a4839a8c27))) (q (q (w 0x185e04381f50131 0xbda239c60d08e5 0x262122c24500f6 0xb5a306c1f500f2) (w 0x179409946198436 0x186e14485e08bcb 0x2622c1c583031d 0x36c065461d8852)) (q (w 0x10a621486168c3f 0x12ec262c4c50809 0x18861fb84b98972 0x11b223ec47d0649) (w 0x1074266446d88f6 0x189620281d10c47 0xb4a224c4570891 0x9ba22bc2d10026)))) (q (q (q (w 0x732313c20f04f2 0x884168462983c2 0x44065422188ae 0x26222bc19d033e) (w 0x1304202462b80b6 0xcbc2ba83348983 0x18b61a483dc8aeb 0xf8c317c0df06b1)) (q (w 0x9c610782708c63 0x101222fc45f0409 0xa0413944c98992 0xd1a31ac24d0c67) (w 0x34e192832b01a6 0x11d231ac6350419 0x188c202447588f6 0x76c101447b839a))) (q (q (w 0x18de10d82d08c47 0xc9a31cc3490729 0x6ec1f0463b815a 0x158620585608c7b) (w 0x185a150c05d0541 0x102c09b46178622 0x15a62058568826f 0x167a315c1f90c55)) (q (w 0x104c000459f83e2 0x105620a80008827 0x28a000c4110001 0x10b405144118856) (w 0x28e21780a28857 0x1012102c45b0409 0x12ec2104405899a 0x10b625984348843))))) (q (q (q (q (w 0x812000c4b50001 0x129c2154205896a 0x104e23c84128857 0x1052217c47908bd) (w 0xc4c315441588aa 0x7ce0f985c2886b 0x464052835b0735 0x116e2f98455870a)) (q (w 0x131222fc07d0c51 0x8ac2b544798b4a 0xcfc1a0856a8457 0x12ce260838c894f) (w 0xe1225ac24b04e5 0x4661ca839b0232 0xe2225dc3c30c59 0x11c15344c18982))) (q (q (w 0x170e0d28622899b 0x672259c3730965 0x165c23f462381b6 0xfec23b82f48c53) (w 0xbd223bc1e100fa 0xe7e1fd845f073e 0x11da22fc42f0911 0xdec2b544778602)) (q (w 0xe041cb437b86fa 0x18ae1db83e086fb 0xe7e180807d073d 0xb5a31fc1bb07c5) (w 0xcdc1ca4641841e 0x19161b983f68c87 0xb5416880470551 0x8641a5832e8553)))) (q (q (q (w 0x192610c832e8c8f 0x192e1cc8239072d 0xa6a326c20f065d 0xfe1d283a3007e) (w 0x97e12f825906c1 0xcc214dc3b90c89 0xc92327c335046a 0x5fc0b846438c86)) (q (w 0x82410c82a88ca3 0x81c1a581188433 0x194e0b7819c8697 0xc2618483070419) (w 0x32232ac1bb0405 0x195e198832f002a 0x68c0d0817d02e5 0x15e615a85788cb3))) (q (q (w 0x83232dc3530419 0x192232ec2e505c2 0xbac106434f869e 0xaf40c342eb85da) (w 0xae4132855685db 0x8241a9818684cb 0x19260e283e28aaf 0x3d6208842d01e9)) (q (w 0x10b626384a50745 0xf7432fc3370651 0x198e0da83e08cc3 0xf22332c1890791) (w 0x198a333c359014e 0x8dc1a54663878a 0xd2e0288098846f 0x115a334c1e70405))))))) (q (q (q (q (q (q (w 0xc6c1a7466b82de 0x9c612082708637 0x8321a7c1e1073d 0xdfc106439f896a) (w 0x19b610d832e896b 0x32a337c3c707c1 0xc92338c3550692 0xf92339c3370b0a)) (q (w 0x85c15443e5876e 0x81423046758412 0xd040588326840b 0xcdc09a838a8cef) (w 0x9ba33cc3df0406 0x98c1ca467b846a 0x177614085dc8cfb 0x462131c26308a9))) (q (q (w 0x98c2f944558cfa 0x9d411a811884c7 0x19f617d82768be7 0x15d2129c21b04a5) (w 0xb0a33fc32f0476 0x55c0ce42c3852e 0x1a0e20e81ce8d03 0xf8a342c349065d)) (q (w 0xaec1e446878386 0xf7a345c3df0d13 0x1f417a468d8312 0x4402380088d1f) (w 0x1a4e0f083fc8d23 0x1a560e780e9025d 0x87416a82b50af5 0xcc28245f58bea)))) (q (q (q (w 0x1fc04184148d2f 0x20404284128d33 0x5160a2812e8d37 0x1a762f280cd0265) (w 0x175e09885d70265 0x952266c2b50999 0x37c066469f84c2 0x1a860f280aa819b)) (q (w 0x4d42f846a383ce 0x13fc05681328d4b 0x1aa60d185088d4f 0x1aae17e80430011) (w 0x17ba2e6c1e10b99 0x112e0f081f30896 0x11441b8856d0c85 0x14f42d981f30b9a))) (q (q (w 0x11462c483ed07d2 0x16bc03180650011 0x16bc2bb86aa8c87 0x9961328589062a) (w 0x17f2176c2ed07b9 0x1aa20c3c1870cce 0xea4056815702c2 0x125c2ac84c3064e)) (q (w 0x15aa2bbc3ff0712 0xe8a333c3bd0776 0xfb42c443a38946 0x1aae13b83148d53) (w 0xcd419b80ad0ac9 0xfa41904565865e 0x13a42a181ad0aca 0x100c1ff82e305c2))))) (q (q (q (q (w 0x142416c804f07da 0x86c31b85870c86 0xc542d786190b12 0x16bc10d86370af6) (w 0x99413742e3862a 0x16bc168858705ae 0x144a132c3150b12 0x63c0b0856587e2)) (q (w 0x150c0d6804f0806 0x161c32185090cba 0x92c17384e905ae 0xb442c4831504ca) (w 0xee41e846ad8b5e 0xb641ff843f0952 0x19742a181ad0d5a 0xb5c2c386430a12))) (q (q (w 0x99412582e709d2 0xc542c4854105a2 0x9962c483e90b5e 0x1142173c3e90b11) (w 0x1dc04584f30c36 0x16241f88513062a 0x9b6136826287a3 0xe4421fc113025d)) (q (w 0x4ec2db4391870a 0x182c0974451814a 0xe4422881050d3a 0xbf41e884ff08b6) (w 0xee42b4853f04da 0xb6432e82b90a86 0x150410b820f05a6 0x14ec17385b30416)))) (q (q (q (w 0x99410e800905c6 0x16241f885af062a 0xee40d685ca84db 0xf742b685ec835b) (w 0x172c0c783b7088a 0x128c1d243918806 0xf8419b83b7064a 0x150c1c881a507c6)) (q (w 0x190c2848161035a 0x144c136804f059a 0x2415084e907e2 0x99410e820f0b12) (w 0x16cc2a083150b5e 0x6b6171853b05ce 0xc1c1fd81e109e5 0xe4c097426d85fe))) (q (q (w 0x37c31780cb0543 0xbf401085fb033a 0x55c0b0850904da 0x150410e83ff074a) (w 0xc5410b81ad04a2 0x165c2e985890b5e 0x16cc19b832508fe 0x14ec132820f05ce)) (q (w 0xb841f1862b05c6 0x4bc27f42ff8b5e 0x13ca1c8c0e901de 0x1dc03c82fd060e) (w 0xd8c1fa81ce87a3 0x123c242841d0806 0xe4c1c843f588fe 0xc942fe83f504e6)))))) (q (q (q (q (q (w 0x1624128853b066e 0x4ba1c8c3b7062a 0x12f427f849d0d4a 0xffc1b983f90b9a) (w 0x1a9c19543f583c2 0x12dc20e855903e6 0xa427f44a3897e 0x384055813b097b)) (q (w 0x128c1fc8371072e 0xfd429f828909b2 0x17ec279827903c2 0xf1c17e8021011e) (w 0xffc1ee82ed076e 0x14ec17385b3041e 0xbfc1e882e105c6 0x16bc18a826504a2))) (q (q (w 0x38629e81ad0b12 0x23c0c2806f0099 0x165c13682fd057e 0xf5c1c8832508fe) (w 0xbfc1e880e1066e 0x16cc29e820f07fe 0x1c171853b05ce 0x99410b81ad04a2)) (q (w 0xb841698589062a 0xd04233404d8b5e 0xc9401f80ed02ba 0x156426181cf039a) (w 0x12fc25b81e1083a 0xffc183826d09e6 0x162417883130806 0x12f201fc3b9055a)))) (q (q (q (w 0x1be19580ad0266 0x38627f8143025d 0x1bc242841d03e6 0xfd429f828909b2) (w 0x23c2fd84f304f2 0xee401f82fd0042 0x144c1e8804d0a86 0x16cc0d6825107e2)) (q (w 0xb8c29d85890a7a 0x150418a8265041e 0x862c483ed05ce 0x16bc1328217073e) (w 0x199a01fc3150b12 0x11f41fa833d0676 0x3a4076803f04f2 0x83c1ff81e1093e))) (q (q (w 0x14ec2d982570a82 0x14f41b983f10a26 0x85c010820d07da 0xb8c17385af04ca) (w 0x2201fc3150b12 0xc2417e808f0116 0x84106824b043a 0xc542d78265042e)) (q (w 0xfc29f404d8b12 0x144c02684f300f2 0x92c319858907e2 0x99410b8021041a) (w 0x862c483150b5e 0x162414e857b0629 0xfe01085af0592 0x144c2ae83730aed))))) (q (q (q (q (w 0xa7414883f1030e 0x162401082a30a82 0x16cc29d853f0b5e 0xb3c29d86a90a7a) (w 0x9e414086ab0436 0x83401f82a3062a 0x16242d78021053a 0x9da01fc31504e6)) (q (w 0x16bc18a803f042e 0x162417d8020807f 0x1140044021807e 0x13634f8274807f) (w 0x1be13a857905a9 0x322045c0c50341 0x23e197833501be 0x32628980ef0a79))) (q (q (w 0xcd20c2c3f107da 0x86c04741ad8436 0x3740b9819e811f 0x37632c80cb014e) (w 0x84a0f9c161074d 0x174c1d34205840a 0x87621e8126842f 0x1862125c1610319)) (q (w 0x1be10d84af00de 0xb5212bc1490cd1 0x1362132c23b046a 0xee41e7402d805a) (w 0x12841fc426d8abe 0xa8e14285f2853b 0x7c40ac81dd0395 0x7762de84b482b3)))) (q (q (q (w 0xfe20f8c2350445 0x8cc111423586e6 0xab618c83a48467 0x135215fc3530729) (w 0x1012164c0330052 0x44408242e38bd6 0xbb625580aa85cf 0xbf60fc81f50a05)) (q (w 0xbfe0ec83eb02e1 0x4ca183c5e30155 0x17541e743098186 0x100414e83ce8627) (w 0x4b40ca81d8853b 0xdcc19c829c862b 0xa5c1dc8476853b 0x4cc07d85d6865f))) (q (q (w 0x996132835a8683 0x2aa0d1c0c30345 0x13821c8c1c10386 0xfbc08143958772) (w 0xe7e18c850a8207 0xe9e09780fd0011 0x4c21e8c1f90a11 0xf9c18f43dd8022)) (q (w 0x8ec317431f86de 0xfd61ef83e106df 0xf2415d82090c61 0x97411543ff87ea) (w 0xe2408580d502f6 0x10241c583f907ee 0x5ee094819c81ab 0xe5a115c3390715)))))))) (q (q (q (q (q (q (q (w 0x44409743898692 0x10f60e183de8807 0xc92146c28d0419 0xdcc26043258746) (w 0x3bc1b143a38812 0xd461a8833088cf 0x67223bc1bb0cd1 0x15bc264447d8376)) (q (w 0x8e41ae447f8632 0x128608d85b6893f 0x128e2a182db09d1 0xa8611c82a106b1) (w 0x672251c4a30a59 0x107c1fc44af8302 0x12d63148326883f 0x6840ce804502e5))) (q (q (w 0xf7c15d81dc897b 0x6720eec3e30b8a 0x4c225fc4bd03aa 0x130e07184c181be) (w 0x7c60f882a104e9 0x1712150c2070545 0x3dc18a42a386aa 0x80c0db81b30156)) (q (w 0x55c1db818a862b 0x24c0e683fb0096 0x784210844d0b2e 0x24e16584cc8097) (w 0xafa1fdc4090be1 0x101c2294285850a 0x108620485ee857f 0x68a161c30d0585)))) (q (q (q (w 0xc3c12241a380ca 0xc36204844a848b 0x15ca187c0a50545 0x101c2b3444b8816) (w 0xb96172867488a7 0x7c214dc40b0535 0xf6c1cb41f18bca 0xb9e173812a899b)) (q (w 0x80a26ac319064d 0x6cc05544e18366 0xdac0974503836e 0xe16103838486d7) (w 0x4c42b3c0bb0155 0x15be05681308ad3 0x2ac101817f033d 0x19542db45038a06))) (q (q (w 0x16ec09781130bc6 0x32a2b9c131018a 0x12fc2bbc173000a 0xe141ad457982fe) (w 0x161e06283f4870b 0x6822c4c5bb0155 0x193c1ae45978b0e 0xd241ef435d8662)) (q (w 0x136413d85208b5f 0xf7c0c0819e8b67 0x17362ff83208b97 0x150429882c30a59) (w 0x179607b857e8bab 0x16260f381e50b11 0x4c218ac143062a 0xc5428945eb8332))))) (q (q (q (q (w 0x1a8a18ac1f50086 0xf422f7c59b0986 0x50c2f54315862a 0x17c60a185728bd7) (w 0x144a00bc23d002d 0x7942b4423d83ea 0x17ac2cd85f1047a 0xe9c17e45eb8286)) (q (w 0x50c1ee83150bd6 0xc5614480a085fb 0x2ec17e81430a05 0xf440a1857307a2) (w 0x11da17ec1430262 0xaec33243a78292 0xd5432a863f07be 0x40c0ec4503829e))) (q (q (w 0x13fa081c0070086 0x17a217ec2fd03f6 0x1840cf4573829e 0xc6425a83f88bd3) (w 0xdea25ac40106e6 0x36c329427f84fe 0x3141ae45eb8cd6 0x17ce0b280aa8be3)) (q (w 0xf222fdc1390cd1 0xee42a845ff856e 0x13e418085388c17 0x18a609482028c37) (w 0xce41d285c90715 0x3d22e4c4010632 0x8e433d41098212 0xce41e7462b86b2)))) (q (q (q (w 0x18c600a82748c5f 0x67a1fdc49907f5 0x2fe00880bf0be6 0xc4a24cc2cd00d1) (w 0xb6c16143138802 0x5bc0b283c885b7 0x764021819e8c67 0xce425a464382da)) (q (w 0xe142e244b58772 0x18e031819e870b 0x9ca327c0c50339 0x3042f94653804a) (w 0x80a332c19f0342 0x12e415f466783a6 0x1a2c31f42bf880e 0x19ae34483e28973))) (q (q (w 0x5840c7467587be 0x107e20f83a48cf7 0xf7c21e81c10155 0x195e1a48656887b) (w 0x6322cfc0550b3d 0xc6405a84670bce 0x117a2f3c16103ee 0x35c1a3825b0562)) (q (w 0xd9c1d483a50452 0x179c09383270656 0x15b421d831901de 0x11042e984450926) (w 0x7dc05a8161031a 0x16c02884e681af 0x106605a84188563 0x141a125c1f50495)))))) (q (q (q (q (q (w 0x10ee15884e500a6 0x117e05a805109d5 0x135a272c02909b9 0x87420244e78052) (w 0x141e01484e2843b 0x13222f3c2890735 0x642344c1f50812 0x1e41a5469f80b6)) (q (w 0x11ee0fa847a8d4b 0x1752353c0330a41 0xa5c0f945d588da 0x102413d84b283e7) (w 0x1aa62b883ce84f7 0x1aae09780e906c9 0x262007c00f0171 0x124c1b146ad809e))) (q (q (w 0x1a4612886908d5f 0x158a358c0830819 0x2f41a846b383ea 0xe2408985c4817b) (w 0xdcc357868886a3 0x1a0e34184048d6b 0xc9a09dc13b0155 0xb6425d46b7894e)) (q (w 0xff41af82f68d73 0x1aee0f680aa86bf 0x1a5620e81f50d29 0xf8235dc1eb0d75) (w 0x103235ec3c50382 0x5f42cd46bf80b2 0x7d424146c182fe 0x1b0e0b0847a8907)))) (q (q (q (w 0xd1a362c40b0c5d 0xd1e193832b0452 0x64a2f3c1530bcd 0x1fc35846c7812e) (w 0x2cc05784110d63 0x72c0ac86c703be 0x101420e84490c4a 0x15c35f415983ea)) (q (w 0x7d407782e283bf 0xc4017841285c7 0xe6c1c1865a8827 0xa2c14646258732) (w 0x6041ff428b8c4a 0xea2312c3f5051b 0x60c0ce43a98632 0x2ec25e465b82fe))) (q (q (w 0x7760ee83968d7f 0x6ec1a4814308ad 0x1b2607b85c48d8f 0xe2207fc0ff061d) (w 0x137a08ac11b022a 0xa426746cb8052 0x1a6e018869a899f 0xe6a366c4090a7d)) (q (w 0x546144835502a2 0x1b3e27b807b0a6d 0xf8a368c0c10979 0x17cc22b46d38692) (w 0xc00280908dab 0x23404480088daf 0x18ce31983e08113 0x149a2f6c5ed07c5))))) (q (q (q (q (w 0x171236cc52506e6 0xf7a36dc3970236 0xa4c22c46dd878a 0x116608d83968527) (w 0x216042824705f1 0x149a123c0b509a9 0x18bc28e46df8066 0x2aa317c5150a32)) (q (w 0x2a40aa46e18292 0xac26c46e3814e 0x1b9e04f85e08dcb 0x12f2374c3150731) (w 0x108c35646eb8cb6 0x12e03c804b033e 0xb4a356c0330a45 0x45c04a46ed8576))) (q (q (w 0x80a04ac1ed0406 0x1ba208bc14908b2 0xb5222cc1ed0236 0x21c26946e98cfe) (w 0x134e04c802909ae 0x12e2377c1eb09c1 0x1772378c1bb0b96 0x86c13a82d5056a)) (q (w 0x86c37442b58c32 0x864348858e8c33 0x19fc2ba849f0c6e 0x8661ae821b0cda) (w 0x37632c863101b9 0x1b5224fc0a70da1 0x140a2bac1bb074e 0xfc42e04503836e)))) (q (q (q (w 0x18c60ea82028b1f 0x80a32cc21b05a9 0x19fe0ce845701b6 0x2940a7834d0b89) (w 0x1a462818574869b 0x87e00982cd043d 0x12f2368c3490c7d 0x15dc25e46d587fe)) (q (w 0x182c156457788ae 0x8d2374c5510a9a 0x15242a282358772 0xdcc31045498a8e) (w 0x30407183308de7 0x176605285d88183 0x1bd615d82cd05dd 0x112a128c2510011))) (q (q (w 0x39c00b46f78772 0x39e0fa81cc802f 0x7420e6c1f5039d 0x7d40e541cf83ea) (w 0x21618880848397 0x40a0e8c1b50b95 0x7e41a54103808a 0xd2e0fc86a48623)) (q (w 0x8aa2e5c3550d8d 0x7dc20c422b8816 0x10660fa86828817 0xd3a25cc1bb0971) (w 0x7e434f434f83ea 0x19ee0fa867a8d07 0xa2a259c4090965 0x1ba42a3428b8296))))))) (q (q (q (q (q (q (w 0x44c055469f8aa6 0x9d414782768d4b 0x1b1e1b9853c851f 0xf041df81b104fd) (w 0xf341e9838b071e 0xf0604e85e084ff 0xa429085e709b1 0x48c19343cd8066)) (q (w 0x16d2091c31906c6 0x14c303860d0aca 0x27c04e84e909e6 0x7ec265841b0bc2) (w 0x14c30643d38a5a 0x123409185628c0f 0xdcc11584970ab2 0xd3e1a785308247))) (q (q (w 0x11e21fdc3fb0535 0x147414b868f03ea 0x11e627c85390c36 0x150c2a085c1057d) (w 0x29c07184b88c37 0x1ba61b9822a8d1f 0x4aa37cc13d09fd 0x2ec25e819d03a6)) (q (w 0x1be410180a709fe 0x107a0e9c1b707a6 0xc64056841f8d02 0x12d625a83b906e6) (w 0x126e115849b0ac1 0xfea2b0c1390be5 0x150429f853d0b66 0x24436b8023081e)))) (q (q (q (w 0x15840bd864303b2 0x144c2e08141026a 0xa6a011c54303ea 0x150429f853d096e) (w 0x17042a180230ac6 0xee424d40238402 0x14fc29e853b06e6 0x150c25181350a82)) (q (w 0x1502011c0230136 0x694255823d08a6 0x6e405585430946 0x74c01184e10406) (w 0x1ba2011c3d309fe 0x24629e853b092e 0x15940fa85630a7e 0x150c10181350046))) (q (q (w 0x114c0fa856482f7 0x6e425181a50a82 0x17c4011817b0a86 0xf4c27f81d30642) (w 0x14fc37b853a8047 0x128c11e817b8a82 0x144c19784f287f7 0xcbe29685410a62)) (q (w 0x150c1f683fb0136 0xfbc28943fb87de 0xfee1fd8022881f 0xd7424dc36d0b59) (w 0x13fc01183fb018a 0xf3a011c1d307a6 0xdcc181844b01aa 0x14f42ae82bf0772))))) (q (q (q (q (w 0x15242a0853f09e6 0x158c24b84a9096e 0x76c35186bb047a 0xfb419743038a86) (w 0xfb423c432f8d76 0xcbc35d852f0aaa 0x12fa181c30307de 0xc0c197c0c50cb6)) (q (w 0x7f40e983d309fe 0x10fc05540238046 0x50c0d981d38b6e 0x8c2b984ff0b36) (w 0x168c27f430387a6 0x8c1e9830307f7 0xf4c2c484fe8607 0xe142db444b8606))) (q (q (w 0xf4c1b584fe870b 0x7fc2db811b070a 0xc0c0fe844b0bb6 0x7b42b440238046) (w 0xcbc0ff802303d6 0xc0c0fe83d309fe 0x12a42ae827e8047 0x14fc26c84e9092e)) (q (w 0x13fc0a0823d0ac6 0xf4c01183eb0946 0x13fa181c543026a 0xa3c2d9432f8b32) (w 0xca413c820f047e 0x13da11fc339071e 0x1512025c5190096 0x1204025823f0de6)))) (q (q (q (w 0xedc2b184c7092e 0xfa41f3818b0b82 0x2b4038807300da 0xcbc0b4819d033e) (w 0x5041008135047a 0xfac27f813d06ae 0xc0c04d83d30046 0xec40ce404b8a86)) (q (w 0x4f402585f1018a 0xf4c01184ff0402 0xfac11e404b83fe 0x181c274406d8046) (w 0x14b427984cb0836 0xd41d140718a26 0x1364274853d04fe 0x125c19c8071013a))) (q (q (w 0x150c25185630952 0x8aa038c53f0a76 0x62e1b983a3006a 0xfac1f3806d00e1) (w 0x62c29e406d8046 0x158c24b809f09b2 0x150c29f853b0672 0xfac1f3806d047a)) (q (w 0x13fc02585a10046 0x12841c2404b87a6 0x1b60a1859b0bb6 0x1714038c4c10709) (w 0x62c21f84508317 0xf4c27f823f8286 0xfec011804b07ce 0x62a011c04b07a6)))))) (q (q (q (q (q (w 0x50c2cd806d03da 0x12e1f383eb09fe 0x150c29e855d0245 0x1b62a0853f0a76) (w 0x55c2ac863b0339 0x1b427f4123892e 0x8d429e406d826a 0x158c25b85410a7e)) (q (w 0x76c2a181fb046b 0x7ec2b842798406 0x14fc1dc855d079e 0x9e42a181a50a82) (w 0x1aa213fc4ff00da 0x14fc2a183b90aba 0xfbc13f428f8a82 0x234004430387d6))) (q (q (w 0x18c0ce812903b2 0x7fc05085f30346 0x2362fd813d0282 0x107a0d1c0bb0255) (w 0xee418c83730176 0x14fc29d853d0156 0x150c0f281db0a82 0x17ec011808d0406)) (q (w 0x6cc176408d8606 0xc0c0468609036e 0x13fa046c3ef07d6 0x5bc036c06d04f2) (w 0x8c04681b90bd2 0x9e42fd856684f3 0x17a403081a102ca 0xfbc011808d0372)))) (q (q (q (w 0x1724091822a80c3 0xee418c833906e6 0x146c28c85170a2a 0x158c048408d83ea) (w 0x4d40ab869f0123 0x84a091c4c50ba6 0x1a64193822908c6 0xc6423f802b004e)) (q (w 0x15342a384df0a32 0x187426384810aa2 0x67402780ad0122 0x5041608123033e) (w 0x8c09a808d00da 0xbc4124408d80c2 0xcf421583f308ca 0xd8413e80ed01e6))) (q (q (w 0x1ad424b84930716 0xdcc259827b02ea 0xc6435981f50d12 0x14742a780ab09c6) (w 0x2342aa85530a96 0x4d409e81410272 0x1452046c06100da 0x146c28c8517096a)) (q (w 0x1904194409183ea 0x5cc056819b0092 0x13d2024c17f097a 0x145c055860d03da) (w 0x8941df820481e7 0xe8c1fc825d04d6 0x48e00683730842 0x3cc30681eb09e9))))) (q (q (q (q (w 0x2ec19481230a2e 0x67c0ce804f015a 0xa1c16083390092 0x12042b184b7080a) (w 0x1260ed8091098e 0x67415780ad0d6d 0xc640ab815d085a 0xafc1fc837706f2)) (q (w 0x182c2a6869f0a32 0x12042a480490aa2 0x131426384b70ba6 0x1260ed80910ac6) (w 0xc9c19e833b0ad5 0x97c07686eb015a 0xff41b183bd0776 0x12dc2b6849307f2))) (q (q (w 0x1acc34483730632 0x154c2a5851d0a9e 0x80c0ed80490aaa 0x234011806100da) (w 0x33c00f80f48093 0xc9c1b083630456 0x5e42ac848d093a 0x18bc18984a90962)) (q (w 0xdcc18c829d020e 0x145405583b90672 0x7d428d85190a2e 0x6dc13f811f051e) (w 0x1240d280610366 0x170421040498a86 0x27401a84d880db 0x2360308512806b)))) (q (q (q (w 0xd42e0869309e5 0xfa40fa83a306e6 0x158c24e84b70716 0xdcc04681f50d12) (w 0x14ec29e83390092 0x13ca01ac5430a7e 0xd41f68541069e 0x158c25b8405083a)) (q (w 0x2340fa84c50b4a 0x23605281ee8093 0x12601a83e70091 0x352048c0a70d7d) (w 0x6bc16f82dd06f6 0x13a40bd83b90362 0xce425b828f0a82 0x1a2429d8563093a))) (q (q (w 0x12404d851303ea 0xd41f3853f00c2 0x163c37940358a86 0xfbc29e85410772) (w 0x186406f82188093 0x122030c66d035a 0x1402024c4ff03f6 0xc8403080490dbe)) (q (w 0x126011803507de 0x1242f880c10b41 0x12601a83ef0642 0x13cc28981e10469) (w 0x144c0f0861a8183 0x3041f680cf89e6 0x127a060c04909f6 0x126c19040d5836e))))))))) (q (q (q (q (q (q (q (q (w 0x35406080f38be2 0x1702024c0350092 0x14f403c830d07d2 0x39a060c4f30a26) (w 0x13fa06ac1e100f2 0x1241f383eb0182 0x4f41ae40e78a7e 0x3140ce85a10762)) (q (w 0x3d4100813081eb 0x12407380c501eb 0x30429f4049806a 0x13fc1e080488183) (w 0x39e09e85a08093 0x3d4024803501e6 0x150c01a8049018a 0xe6c2d4835a806b))) (q (q (w 0x178427f4049862a 0x67406f83cc81e7 0x12435340f588ae 0xe940ab80f5036e) (w 0x13141dc83190ba6 0x13fc29d85410a7a 0x54c04e809f05fa 0xd401183ef01e6)) (q (w 0x13a416e84a68093 0x6940dc8453079e 0x96c0ab815d01ea 0x119c1bc83a506ce) (w 0x14f41dc831901de 0x12a4289853b0a82 0x13142e9848f0ac6 0x33a079c2fd09fe)))) (q (q (q (w 0xbf407983ed0782 0x150c02484ff006a 0x91415a85208093 0x132c30e8475009e) (w 0x14c42da85c109e6 0xbf41f783f10a7a 0xf0401180350092 0x61420c404989fe)) (q (w 0x78403c8513019e 0xbf427f851309e6 0x13fc1e08049006a 0x1f41f485308093) (w 0x14f40f080ef0832 0x33e27f851309e6 0x3ce05381b70bb1 0x1241f583e7019d))) (q (q (w 0x74a024c4ff0782 0x50c2c4857309c2 0x62a067c0350092 0x50c07985b7087e) (w 0x50c07985b706d6 0x3ce01a8049019e 0x2aa048c1b70121 0x3cc11f83810dde)) (q (w 0x50c06780910b6e 0xed2067c0350092 0x162c106829f0dda 0x6640ca82650736) (w 0x6dc22883830262 0xf9c025831d0316 0x50c08f8023019e 0x50c2d080350092))))) (q (q (q (q (w 0x115a011c0350092 0xa5c1d440358c46 0x12e09f81a28093 0x9ba067c5dd04e9) (w 0xa242c240f38bba 0x48e14c829281eb 0x2aa09fc3210669 0x9ca0aec5990b2a)) (q (w 0x94c190417984c6 0x616227848282f7 0xc3a0c5c3190649 0x195c1a4833101b6) (w 0x68e12a8276832b 0x154a0d7c0210ac5 0x8401184070812 0x8e01080228363))) (q (q (w 0x6de10382090615 0x2620dcc6c70a7d 0xc420e9c0210b26 0x13bc27c851100f6) (w 0x10241fb407b8042 0x17f2103c6d90a4e 0x842634219857a 0x24e049819e844b)) (q (w 0xbda04cc0210131 0x8417a42358042 0x91601082c4847f 0xbe2124c021058d) (w 0x8422942538042 0x976010860c84b7 0x101212fc0210b05 0x8426242638042)))) (q (q (q (w 0x9ae01084ca84cb 0x1872137c0210991 0x8423f42798042 0x9fe010831084f7) (w 0xafa147c0210c41 0x8423d42938042 0xa76010834a8533 0xb8a157c02106bd)) (q (w 0x8425942b58042 0x5660108158857b 0x106210ec0210439 0x8436142bf8042) (w 0xb1601084d28583 0x19aa010c0210851 0x4ca163c5af0692 0xd5434341338336))) (q (q (w 0xb7e0e0866e85bb 0xd540e1868b05b9 0x11b412242e3814e 0xbd60b480aa85db) (w 0x9ca049c0930769 0xcc27f42f788aa 0x15d42bc845685f3 0xc2e2f186548607)) (q (w 0x2ac0f2859b0205 0x67c23e80bf00d2 0x6ec1d385030be6 0x6d425783e0817f) (w 0x4fe1f7813e861b 0x282188c16700c5 0x7ac36085e9028a 0xc4e31f8022828b)))))) (q (q (q (q (q (w 0x9da192c1af096d 0x3f4099404d809a 0xcbe0b680088267 0xb6c1dc84690bed) (w 0x6160c281f285b7 0x94a0f9c3190a9d 0xa1431a425388e6 0x61603e8184850b)) (q (w 0x9e2198c4710399 0xc0d1434b8b6a 0x125a00ac671002a 0x11b4124434f835e) (w 0xc9619283f88493 0xe6210bc21704c9 0x60c34643578512 0xd6e0e086dc8307))) (q (q (w 0x9ba1aec1c10405 0x1024192435f8926 0x1b24097432586e6 0x6fe0df859a86c3) (w 0xbb610882ed04d5 0x190a1b5c3b9051d 0xb642f643778c52 0xc6411282ed0902)) (q (w 0x62405542ed8422 0x6cc1fa81b086f7 0x6ce1af83668363 0xd6206ac47101a9) (w 0xf7c053835f8476 0xfa404943838daa 0x82411d8632871f 0x5940b7867506b2)))) (q (q (q (w 0x12c09d812c8413 0x16c429d404b82ca 0x14b4176853c825b 0x199c095413b8a82) (w 0x65c318423b8b32 0x1a3c09f820885db 0x66c0b780bf05da 0xcbc009806500be)) (q (w 0x3f4025405f832e 0x5bc16386908097 0x17c0cb804b02ca 0x4cc02f404b8336) (w 0x14fa032c6a709fe 0x5ec0d640bf8b66 0x6e42e0828e81fb 0xfbc1f881fb076e))) (q (q (w 0x1cc36684ff07c2 0x82407e80690136 0x19d40ea820301c6 0x194025800302de) (w 0x65c0cd805f0476 0x88a025c16d02ca 0xd5433a405f859a 0x19943124065837a)) (q (w 0x2ac0de80650342 0x196025816502de 0x14f2010c1f50041 0x68a07ec513056a) (w 0x24c33141338416 0x24e0da8169078a 0x1b4c15d85bd05dd 0xe44101413f8b5e))))) (q (q (q (q (w 0x59609786a301ee 0xa54121833b0409 0xc9c195800d052e 0x110c2ac823f046a) (w 0x13c41808207096e 0x147c03b80890632 0xfc40ec83b70a52 0x7940d8852507d6)) (q (w 0x17ec29180ab07de 0x13f429380c50176 0x22605682fd03f6 0x5b603984990b7d) (w 0xc4c0c382e503e1 0x44062814102da 0x161c1e3816f8046 0xfc4101802309fe))) (q (q (w 0xbf420081e507d6 0x31427f417b8332 0xfac0c3c02307fe 0x7ec200804302f6) (w 0x66c0cc808905fa 0x7940c340438022 0x100402183eb03b2 0x6640cd82fd03f6)) (q (w 0x194a044c1d70087 0x40c0aa8009006e 0x36c094810f09fa 0x66402180890406) (w 0x10e17e81fb0022 0x226200847d0045 0x5ee200804b0045 0x8f40bd80430111)))) (q (q (q (w 0xa340cf404387a2 0x6ec2cb808b0342 0x17ca044c3eb0046 0x6840cf85fb0176) (w 0x10c17e808882f7 0x7ec27f840107a2 0x6041d586d48113 0x6ec2cb808b033e)) (q (w 0xf4404484fb0046 0x10e20082fd0086 0x165c04583ab0c49 0x8c0dd81a1033e) (w 0x24c2f185688113 0x16841f383e9063a 0x24e01181bb0406 0x1bac2c381890da9))) (q (q (w 0x6ec2d082030126 0x8cc2bd40938046 0x18aa0c3c1f10626 0x5b4189816f04a2) (w 0x1b541e3818700c6 0x66c06285870252 0x50401181bb0022 0x4c0b6416f827a)) (q (w 0x12f4022830d0b7e 0x8c0dd816f08fa 0xf142cc416d8282 0x5b417a847d0b0e) (w 0x1484049813d0272 0x22601181bb0112 0x9e2049c57d04ed 0x27428984f300f2))))))) (q (q (q (q (q (q (w 0x35412e416d809e 0x13fc0b685e081ab 0x78403e829882db 0x5be27983ed0a62) (w 0x10dc22681e10395 0x5bc29e80ef024e 0x51c055412789e6 0xf9c06040db81b6)) (q (w 0x14c296806f0aee 0x67c0ab84ff01aa 0x80c046851309e6 0x13a404e81a101b6) (w 0x8c0dd816d013e 0x195409a812680a7 0x2b404e805302fe 0x5b40cf81570342))) (q (q (w 0x13fc28980230376 0x22429084ff0bc2 0x832029c6cd0086 0xdbc23e40898126) (w 0x2360b486bd06b6 0x1954060c1530bc1 0x49e02980db8cb6 0x524101807308b1)) (q (w 0x16e431e81270156 0x6ec23e81a1008a 0x3f2093c5ab00a6 0x5241f3865503b6) (w 0x1140ab80ab02e6 0x11f40d080db0046 0x14c09380230376 0x16bc1c980dc81b7)))) (q (q (q (w 0x59c0b4818103a2 0x115206ec1bb0336 0x177431c827306d2 0xd42e585af078e) (w 0x115a06ec1bb01ba 0x19540bf81890b5e 0x5206ec1bb01ba 0xe641f383e90502)) (q (w 0x45c08a811b0606 0x1b840dd86550156 0x16ac011401581ba 0x13fc06d80150047) (w 0xf9c187401580a6 0x540a7802305c6 0x8a00ac52100a6 0xc5413a40db8376))) (q (q (w 0xd4c31e807300be 0x6240f580c3033e 0x166c32d86c10306 0x8c0a180db0b42) (w 0x16ec06d859b060e 0x5602980150a42 0x19fc2f5868f0411 0x12e2029c1bb0caa)) (q (w 0x794055819d01be 0x8c0dd81e703aa 0x169c034405f87d6 0x554081809f006e) (w 0xcb4301800880d3 0x43c25c864303b2 0x67c06380690152 0x1a3c02981bb033a))))) (q (q (q (q (w 0xd3c1c540538caa 0x14c02586f1066e 0xfac02f8655026a 0x14fc29083ef0372) (w 0x5401186cd0086 0x76403b827880a7 0x2ac0f284e10252 0x194027819d0176)) (q (w 0x6ec02985fb02f6 0x5402180230d9a 0x11f402581a080a7 0x5202fc1bb0097) (w 0x1cc37a406987d6 0x1b442d78685046e 0xfbc2cd80350642 0x140c05581e509c2))) (q (q (w 0xe9c032819f00d2 0x8c02980150376 0xd60fb8580802b 0x74a029c1fb0589) (w 0x101c16d406583f2 0x1ce0b4838e80d3 0xdaa063c1450b35 0xf1403940db880e)) (q (w 0x3761d682d080e7 0x175a06fc1ef0ca9 0x3f6184833506da 0x8c23b86a10ca9) (w 0x43e01980148207 0x4c07e411589fe 0x193c045805f007e 0xfe01181bb018a)))) (q (q (q (w 0x16642dc83830619 0x45401f83e707ba 0x11f40d0804500be 0xf7a045c0230376) (w 0x2440c0830d06be 0x45401f81bb0daa 0x246011805f08fa 0x22c2cc82e70ca9)) (q (w 0xfc048808d00be 0x1140048023022a 0x8c0dd847d0342 0x2ac09c830a808b) (w 0x11405d8023011a 0x4ea045c115007e 0x18c289853b03ea 0x67c027800906ee))) (q (q (w 0x22c1ff86250312 0x6ec1fa80150d9a 0x1140618023007e 0x5043724063822a) (w 0xfbc36a81890406 0x1141fa806307ce 0x45401181bb007e 0x1b9400a403f802a)) (q (w 0x2ec0a08102808b 0x8c0dd804b022a 0x6240ae404b808a 0x195401f83f50176) (w 0x11401181bb0282 0x4ac07c81ee80c7 0x195404e80630cb6 0x11401f80230282)))))) (q (q (q (q (q (w 0x35427940638096 0x6840ab804f013a 0x144c01181bb08fa 0x29404e80de8117) (w 0x22c065861f014e 0x8c022804b00c6 0x22a022c03f0006 0x5202fc02300be)) (q (w 0xb627f805f005a 0xc3410f85cd0669 0x39c09c859905ea 0x11f40d0802d0b42) (w 0x8c0dd801504d2 0xbe2016c045007e 0x54022802d018a 0x31c0808008805b))) (q (q (w 0xca4108852d0622 0x14ec00a8183066e 0x30c05681430b42 0xb42cd83e70dd6) (w 0x43c27f80230376 0x163405540098096 0x13fc01683e705c6 0x1a5200ac023021e)) (q (w 0x24279848500fa 0xfb4298801503d6 0x13fc0a1859b03b6 0x8c0dd802d021e) (w 0x972004c04b0a26 0x4b41938485050e 0x18f402780730a82 0x67c05684f3066e)))) (q (q (q (w 0x196c0f581830312 0x14ec289859b0d82 0x50c2d08009063a 0x12c08784ff005a) (w 0xc3c18380230376 0x13fc0a1859b0012 0x8c0dd802d021e 0x562f1859a8013)) (q (w 0xafa011c00907a1 0xbac324402d810e 0x11615c8218807f 0xb425b85a5055d) (w 0xb604381af04ca 0x113433d85c30905 0x12e21284170846 0x17e06c80d1064d))) (q (q (w 0x18e1c482670c29 0x1432039c34d0dc1 0x934079408b873e 0x14f40968612811b) (w 0x12426e40918a7e 0x1754135404989b6 0xc0668130814f 0x4bc088810503ba)) (q (w 0x191a05dc59b0286 0x464106823101ba 0x12ec316820d0636 0x30e1a480630cba) (w 0x6b404780110be9 0x22610d80888023 0x2aa047c3490175 0xd8426186a3037e))))) (q (q (q (q (w 0x2b40d640c58bca 0xac29685910a42 0x150402880690772 0x136428484e90a86) (w 0xfac19085ab0046 0x69407281c7070a 0x2405081e90b36 0xae0628361066e)) (q (w 0x4bc2cd80f70721 0xae015830f0d46 0xfac212826d0a81 0x13a42a185b504fe) (w 0x241c885ab0a12 0xac04f809d066e 0x12ac1788361034a 0x1ac2015c3610bde))) (q (q (w 0x1a60fa8099004e 0x132015c1430055 0xd42012c277004a 0xfa42a040c58692) (w 0x32e1dc8324818f 0x3361ba80ed06c5 0xee4068c3eb0a81 0x3761f3854081ab)) (q (w 0x58420481e10531 0x396077815881bf 0x2cc0b1815b0ba1 0x10040c8818f015e) (w 0xfac19040af81a2 0x2ce2d58009032a 0x794101815309b1 0x53c15140e78d9a)))) (q (q (q (w 0x16ac12b80e70156 0x39e36680c90052 0x105c07381a5015d 0x84a057c0c90a7a) (w 0x179c1a184d70092 0xc6419b83470656 0x118c0ca853b048e 0x10542a08321090e)) (q (w 0x55c2b685d3081a 0x110401d83eb07e2 0x64417f81d9088a 0x10040d281fd0382) (w 0x3c4074811f0012 0x16ac1e583870a7a 0x80a01dc5210d9a 0x13640a981510d42))) (q (q (w 0x49403b803b04ae 0xcc04c85210062 0x10042d580af084a 0xee36680c90052) (w 0x1502024c0090a11 0xa4410783eb0316 0xb4c16a83b70a76 0xba421380b3066e)) (q (w 0x16ac27481c508ba 0x16c2968051009e 0x14f436680490076 0x91a01dc0c9023e) (w 0x2be30080350ab6 0xb5a059c05b0091 0x83c059852d0766 0x15041ad83370652)))))))) (q (q (q (q (q (q (q (w 0x12040c9804f015e 0xd405a8439082e 0x6042d7853b0092 0x10042d580ab0382) (w 0x5240a7813502ae 0xd6366803b0a7a 0x14ec205827106c9 0x124c30a833706e2)) (q (w 0x111414485e706ae 0xa40c7852109b2 0x1b3420080510066 0x71427480490b56) (w 0x80c0d2853d0b56 0xd601d8157006a 0x5441ab811b0155 0xa429084d902a6))) (q (q (w 0x5fc057c5ab0066 0xc8201ac6cd006a 0x241a4819506b6 0x83435c82448167) (w 0x2b4199860f041e 0x76435283568193 0x1484014807709b2 0x144c028803300ca)) (q (w 0x7040e280d709d2 0xe1c01a8203034a 0x12405a83cb0a7a 0xd62d582e30a82) (w 0x1e426c809d09e5 0x13a402880650052 0x16ac10181a5038a 0x12405a85130092)))) (q (q (q (w 0xd6060803507d6 0x112423580c90d05 0x4fc24a8491034a 0xfc1b1852d0876) (w 0xc8403183710186 0x1cc1cb839b062e 0x241a481950166 0x1e4198829c807f)) (q (w 0x7940f5851309e6 0x2bc031c1db0092 0xfc29d803509d2 0xec29e85ab0092) (w 0xd636686e7023e 0x1af416f85570419 0xc7c2fc82208077 0xf5c15b82030222))) (q (q (w 0xe241cc8397041a 0x2ac0a483810c96 0xd432e82dd0076 0x13cc0c28530807f) (w 0x144c0ed81ed07da 0x52412b85410406 0xec10680ab0786 0xd41a983d706aa)) (q (w 0xfc29683b70092 0x1ce0a4837c807f 0xfc039839107c5 0x3040ee403f806a) (w 0xfc1ec83d500e6 0x304101403f806a 0x2be05581890722 0x82c05483e70791))))) (q (q (q (q (w 0x2bc1aa86108153 0xd401f837f0152 0x103a054c43d007f 0x11bc224819302c2) (w 0x2d401a84010586 0xfc1c885af0a76 0xd2057c2d90092 0xfb429840b387ce)) (q (w 0xd40598541015e 0xcc0468520815f 0x11142b68329041e 0xfbc28981610326) (w 0x16bc29d80b50802 0xe4405483370092 0xb8406e8035007e 0xd4057852d0cba))) (q (q (w 0xa1404f82c8811b 0xd4c105837f05de 0x13a2054c0350152 0x124054842700a2) (w 0x2a6046803f0722 0x2a432e82eb0561 0xe441f08049011a 0x167c274408d807e)) (q (w 0x1974175807d0a5a 0xfb40b083e10a62 0x2d401f83e70a82 0x95c28980490a76) (w 0x9840f684f303b6 0xe241018111063e 0x52401a83810732 0x185c298403f811a)))) (q (q (q (w 0x106c02a80a987da 0xf9c2a0824b088e 0x71427483ef0a26 0x5241c4853b016a) (w 0x23401a80490702 0xd202ac03f034a 0xb5402785130152 0xca410780550a5a)) (q (w 0x1114223856d0836 0xf9c28985410496 0xfc0d283db07de 0xe2419b853b016a) (w 0x2340a4838100e6 0x16ac36680350092 0xfe200859c806b 0x156366803501c1))) (q (q (w 0x1ce05880b702bd 0xed429882910109 0x73c0ab807307d2 0x12c22685a50a82) (w 0x3a404c80650846 0x14f407b8513020e 0x14ec1cb83d7034a 0x50c0898389063a)) (q (w 0x714274805101f6 0x13fc02a81110b36 0x1b340248401006a 0x2b41a0404b8b56) (w 0x19ec222856d09aa 0x14f407b851301f2 0xe5c19b81a501f6 0x50c08983890a76)))))) (q (q (q (q (q (w 0x166c0e284e900a2 0xd427f80550222 0x14c2042c5ab0092 0x21c042808d818e) (w 0x13fc07b85130096 0x12e3668055006a 0x80c1f082dd06f5 0x1b340a185ab0722)) (q (w 0xfa042c03509fe 0x50c02a80e90ade 0x12402d803509fe 0x2a607f86a2807f) (w 0x152025c04b0109 0xd427f81430152 0x13342cd40858b56 0xd427f81110226))) (q (q (w 0x2a602580550b56 0x4fc04283e70175 0x2405483910406 0x2be2d5803509fe) (w 0x144c03c833104b9 0x80c27981db010a 0x1241c8809b00b6 0x16ac36680a9015e)) (q (w 0x126296805501d2 0x13fc057c1430d99 0x2ea024c049006a 0x2a406183eb0722) (w 0x12436683e70286 0x16ac01a84ff0012 0x13a403180aa8093 0x12402582e905c6)))) (q (q (q (w 0xe44101805501d2 0x14b2025c5ab0152 0x214289804b007e 0x2a41c8820303b6) (w 0x1b3402485410b56 0xd601a84ff015e 0xe741e4403f84c6 0x12e1ce83208093)) (q (w 0x5c202ac3af0a81 0xd41e74063873a 0x2a614f8540810b 0xe32057c39d0555) (w 0xd41c540b1806a 0x2de01a825e8167 0x6ba05dc39d0551 0xd411240c1806a))) (q (q (w 0x32601a82648187 0x9ba06bc03504d5 0xd413c40e1806a 0x3b601a827a81cf) (w 0xa62077c39d0729 0xd415740f3806a 0x3e601a821c81ef 0xb0207dc035057d)) (q (w 0xe7403040fd806a 0x3fe1ce869e80c3 0x1942010c0350041 0xd41a54101873a) (w 0x4161ce85fe8207 0x6ca087c0350b21 0xd433c4111806a 0x4561ce86748227))))) (q (q (q (q (w 0xb208bc035042d 0xd4322402d806a 0xd41ce80a68233 0xd601a80e4814f) (w 0x12da052c0a50b8d 0x3dc0e640e58182 0x1f603e830103c2 0x3de07083190d5d)) (q (w 0x10ea093c33909a9 0x632094c04f0cb2 0x35a007c18f001e 0x394210412b8492) (w 0x4e61b980f681cb 0x144c30b808704a5 0x4c33e413b8a62 0x4fe004804700d6))) (q (q (w 0xc13b80dd04a9 0x2bc004806b0026 0x11c09f82a70416 0xfbc027813a8027) (w 0x4c16782770482 0x4c167824f0522 0x4c167827680d7 0xb3c02640af85f6)) (q (w 0x96012869c809b 0xb2c16781330175 0x2ee03580af0026 0x26c13480430205) (w 0x13c05d800300ce 0x11e0578009008e 0x9427f406781a2 0x10c06b841b00a6)))) (q (q (q (w 0x19b2001c00304d2 0xc044823900aa 0x19c13a80a90506 0x11c03580af009e) (w 0xe0048013059e 0xc057806b0099 0x1cc0c840038026 0x962e0802c8027)) (q (w 0x39c20b80830025 0x12ac28980c3016e 0x4e08385090a76 0x14400980c50afd) (w 0x6941c881c509d2 0x50c004850903f2 0x1b6c351808e8027 0x2418780130b36))) (q (q (w 0x1c436d40138286 0x50c20180130286 0x3a407d402d8b36 0x7ac2798079025e) (w 0xd3435180ab0a26 0xb42cd81db0286 0xfc42984015802a 0xee4046402b8056)) (q (w 0x144032810f010e 0xcdc0df80ad09d2 0x7e42e280ab0262 0x4c2a180090a12) (w 0x50c05281fd034a 0xb60158513002a 0x1e428480fd018d 0x10c01285308087))))))) (q (q (q (q (q (q (w 0x71c04d84f303c2 0x14f40158513005a 0x24009850903f2 0x3543624013802a) (w 0xe442a180c30abe 0x4c29f850903f2 0x12ac0d280090a76 0x163c07240158402)) (q (w 0x7e410181db03d2 0x14f4009853f0a12 0x44a012c0150012 0x424192802b876e) (w 0x3440488139003e 0x8ac0598543067a 0x5d429d81c90372 0x32424780c1092e))) (q (q (w 0x7fc055853d0a7e 0x17ec0128135027a 0x14240fc811f002a 0x39a00ac0090026) (w 0x26c17980bf0252 0x13cc18282bd013a 0x56c05181e30216 0x9642178433001e)) (q (w 0x30c20b8323023e 0x14fc004850903f2 0x8bc15983450d56 0x32c12d808505b2) (w 0x30c2af83b901b6 0x14240fc80c9091e 0x80c0d2853f0012 0x150c0e18164801f)))) (q (q (q (w 0x150a007c203001e 0x76c35180cb017a 0x7e429e804b001e 0x5429f80090a12) (w 0x3e06880130372 0x9c091864d0255 0x14b402d84350032 0x9f4068804b0cda)) (q (w 0x136405f8337045a 0x4d40a080b3057a 0x30420d8497001e 0x2428481f901ae) (w 0x6e400a853d0a7e 0xc64066400f8026 0x6ac0d380b90822 0x31c0b0867b0326))) (q (q (w 0x1a401380010862 0x26c04e84e909b2 0x20c03f853109e6 0x1424073802104ba) (w 0x35c20d85130012 0x32424780c3082e 0x144a00ac53d0a7e 0x1f4298401981be)) (q (w 0x13cc03c8019018e 0x5402884e90136 0x30423a841d096e 0x2428480d7007e) (w 0x47c289853d0a7e 0x3c004850903f2 0xc32c400f8026 0x24c32e40038c6e))))) (q (q (q (q (w 0x39a001c0030436 0xf8a009c4e900a2 0x13c03740158cba 0x1a6c04c40198a5a) (w 0x8601180d6803f 0x302012c023007d 0x8c05b40278046 0xfe18c854c805b)) (q (w 0xb4a021c02301cd 0x8c0c8404780ba 0x14e011818c809b 0x30a02ac0230325) (w 0x8c064405d8046 0x19e01180e080cb 0xa4a034c02301d9 0x8c07c406b8046))) (q (q (w 0x1c6011811080df 0x29a039c023022d 0x8c06540798046 0x1fe011813880fb) (w 0x392041c0230255 0x8c07b40858046 0x4e0118012810f 0x20a00fc023003d)) (q (w 0x3bc271402380b6 0x58c02a40898052 0x1ac18084f2811b 0x24620980a2811f) (w 0x10a000c00108c1 0x3403440818102 0x12b4298400b8016 0x24e00784fe801b)))) (q (q (q (w 0xd204cc09b09e5 0x3201ac4ff02c2 0x3c01a40a587da 0x29400485090a7a) (w 0x4c0f08098806b 0x14240b0803501e6 0x31c00640358012 0x1b9c27f400d806a)) (q (w 0x24284800f0026 0x144c01a80dd001a 0x15c0008212801b 0x11a007c05b00b2) (w 0xee41564013854a 0x1b8a01ac5230a56 0x47c0084047823e 0x1cc19b83e48023))) (q (q (w 0xb4c10782910652 0x112402a804f05aa 0x16602e8481004a 0x115201fc03f0a8d) (w 0x33c139820f0cbe 0xfbc00640738bba 0x2961f8800c8133 0x14f429d81b9010d)) (q (w 0x2a60b5800c814f 0x32056c1e50019 0x76400640af83d2 0x2de068800c8167) (w 0x3205cc6690019 0x7cc2a5400d85fe 0x2f603f850a8177 0x34a049c0990125)))))) (q (q (q (q (w 0x2fe0ef800f090e 0xc64060c67305ed 0x18c0be82028187 0x2f428740638202) (w 0xc0403540bd8a1a 0x142414b802280d7 0x14e2011c52d0a62 0xc04273407b80f6)) (q (w 0x3a404c80a6818b 0x1b6036853c818f 0x1f603e808f0a69 0x2bc052809f00f5) (w 0x1f40358536811f 0x76c05784f3011e 0x1ae05280210836 0x1ec29e85c10535))) (q (q (w 0x55c07f809d013e 0x8420d806b0166 0x1742528027096e 0x1f4283406b814a) (w 0x1ee0ed80af0d96 0x174252812d0749 0x1ec05981570112 0x26406380a500d6)) (q (w 0x76c036406b8126 0x27c276406d815e 0x1b428786cf04fe 0x534101406d815e) (w 0x117c016407b8386 0x142402e841700a6 0x51c05c802d834a 0x27c0ab807b0156)))) (w 0x8420d806d0166 0x29404c8027096e 0xdb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,179771359182854),(1,136904701567183),(4,183),(5,63229100089351),(6,6936795525814429106322),(7,2878016373708214689802),(8,8523413693780991590447),(9,986407080079597715),(10,1121523864994152632),(11,128103306305670),(12,127007485247511),(15,1824115085355114518),(16,428),(17,981902378725695558),(18,432),(19,413),(21,111230362729872484297744492),(22,8486335539903216369711),(26,916150590958427589092915658802),(29,1121528812863586485),(31,8855491124144945102947),(33,213014),(34,9187559539076595622088),(35,1080963428250681391),(36,134704402956403),(37,15705333875),(38,1396146674501730326),(41,1396146674501828646),(42,1396146124410372118),(44,5050854846392788943917650935169062),(46,420),(47,1612345298024603689),(48,74962256293718162583183475),(49,819753550284472435),(50,416),(51,424),(52,517972787932479526),(53,9150666050926558789747),(54,5050914272048072971520226723242031),(55,26391433527334),(56,58830449360938),(57,108207753240111714069700646),(60,981902374229180438),(63,517976086736068650),(64,6107086867),(65,47834259308566),(66,62129588371516),(67,517973337956999210),(69,8634112154473641828406),(70,11437499269896189689875),(72,234213022099636242),(73,46),(74,8117396149881932038292),(76,235),(81,222104838832168),(82,219),(83,1080992568865349674),(84,12148170899),(86,1548469),(87,1548445),(88,1657386792527724592),(89,103366039781530),(91,114),(93,9150639029324633497699),(94,72544183289032224123830314),(95,59485386977857125768589656700469043210),(96,108207753240109515046445154),(97,886437914542977147261284081767),(98,981863889845477405),(99,131956831772787),(122,132505043869767),(127,916150591327488634579128811570),(130,134704335847539),(138,1121523862913581171),(140,1711431637659377756),(147,108203325485551235583762470),(155,13577348635934796931113),(168,1121528812259319953),(188,74962293200719307437891784),(219,14832845001),(239,213858702778378),(291,108203104088588605979025455),(323,3547423),(325,1121528812594897041),(336,132506856317129),(379,1085496168627699919),(419,891425031574052344718489354278),(430,136901815607472),(520,213308745809960),(521,27179474962),(522,224851335921670),(523,3449143),(525,3514655),(538,157236001693722),(557,74962293200719307437867208),(576,3449191),(583,3416427),(585,3481963),(594,3449203),(615,85771571027996),(626,128652524994607),(694,3481959),(706,13960339527),(736,14631010397),(743,1918659564040838266886),(744,32340684347767820887670790),(751,13208332681418425950255),(755,132506722099345),(770,100065222246447),(777,1630365194696540234),(787,113813010128967),(814,136903762043084),(816,108208048433055081739894822),(827,13208413748962376736809),(833,1396163716999208998),(843,113261911916591),(850,130304208887976),(851,1687599),(854,126457662455855),(869,131951059927087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x133c27280c50109 0x1ee36580af03b6 0x70c10180e30229 0xd6402483de80fb) (w 0xb404a81b7008a 0xac08c402d8136 0x71429e85c106e6 0x2ac01680a10d96)) (q (w 0x340ab804100fa 0x294036807b0166 0x2640138497096e 0xae04980c700d6) (w 0xa426d81510d59 0x56c0d48052805b 0x11614484d88083 0x1cc150820b08b6))) (q (q (w 0x242024c0670ada 0x1744043806f021a 0xd418c81630cee 0xcc01480490a4a) (w 0x19c2b680410062 0x2d402e84a5082e 0x179c27140358126 0xcdc01980290a56)) (q (w 0x2d401a80bb064e 0xd604980670ada 0x136c150828902f1 0xd401980290a46) (w 0x742e740358126 0x21c038800b06f2 0x26401a85088017 0x197402c401d8056)))) (q (q (q (w 0x1540d2805b0a5a 0x17420b80b500a6 0x36434140418126 0xc9c1a382290426) (w 0x1982024c0b50bbe 0xb4c16a8105041e 0x13c02d852d0cba 0x14b2027c093016a)) (q (w 0xca40418337002a 0x9d200ac0670ada 0x3d400a4045808a 0x12418c83a109ba) (w 0x104c20a848908c6 0x1040268163034a 0xe1c039820b009e 0x105c033856d0796))) (q (q (w 0xcc01880b500ba 0x560498029005e 0x17c005c5d10015 0x13402a803d02ee) (w 0x1a411480bf0086 0x542928319048e 0x2d40188033005e 0x19c2b683cb070e)) (q (w 0x56049805d082e 0x1d4111801304a9 0xe40028007002e 0x46c352811d001a) (w 0x9d417b83990416 0xa240a5828b04e6 0x148c26d80ab0542 0x540198029005a))))) (q (q (q (q (w 0xac00e80990126 0x181414480c2800b 0x15b404c850d0d2e 0x24c002850b00ce) (w 0x1fc29e40058056 0x27c09384ee800f 0x18c02880470a7a 0x2cc0ab80a900aa)) (q (w 0x19c2b6800701d2 0x2d4056805d082e 0x58c018800a800f 0xfc2a680ff0cee) (w 0x15b40ba80070aa6 0x1e02e84a500ce 0x2940ef801f0a65 0x3ac07880a30822))) (q (q (w 0x152c1b98137014e 0x5d400385470a8a 0x9c24b80210836 0x1a42c286a6800f) (w 0xdc29e853b016a 0x2b4003835d008e 0x2e114800e800f 0x24c04c80070a11)) (q (w 0x2d40374007800a 0x4e02b808c801b 0x54c00bc0ad06b9 0x24c01484db003b) (w 0x5e09a8016803f 0x1c002801f0069 0x7426e401f8132 0x118c24580490632)))) (q (q (q (w 0xc40198029082a 0xf2c05a83870026 0x15b4002800d0036 0x7c02e841700ce) (w 0x1c04c80350126 0x1c0028035002e 0x49403440058132 0x9d4120820f06ce)) (q (w 0x1a5c302828904e6 0x22c28580670926 0x1c04c80050a1a 0x27c27540058126) (w 0x10c028802909b6 0x3a003c0770126 0x91c03484e3067e 0x2d422d853d0512))) (q (q (w 0x197401d400d8542 0x1cc105800d002a 0x24c05a80670ada 0x1a419d800e801b) (w 0x2c193400f848e 0x19c2b6803f0bbe 0x3c29e4013816a 0x15b40068013016a)) (q (w 0x10c014803300ce 0x106c21a852d005e 0x26400380770042 0x1a2006c093000a) (w 0x3429282470016 0x19c2b68007016a 0x26401780430066 0x16049800500ee)))))) (q (q (q (w 0x2c412086270655 0xdcc30981250242 0x9c24b850f017a 0x194247805d0902) (w 0x1e286850b0116 0x141400382890181 0x142c014803309a2 0x17424080050116)) (q (w 0x182002c0930132 0x10d400c40038006 0x1e01282870086 0x852005c6a70125) (w 0x14c411380810002 0xc8c05280790046 0x25c018802f04d2 0x2640258003000e))) (q (w 0x604980050016 0x8c014820f0089 0x264052804b0022 0x1400580930002) (w 0x5b80090a12 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h48 h55 h59 h61 h62 h79 h80 h95 h96 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 (R u80 Z1649 80) 96),(R u63 Z3236 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z631 15),Z2040,Z3787,(R u15 Z631 15)⟩,⟨Z1065,(R u62 Z2339 62),Z4030,Z1065⟩,⟨(R u82 Z1323 82),Z2783,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1795 u97 97),Z3452,(R u65 Z237 65)⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z2094,Z3833,(R (R u80 (R Z825 u79 79) 80) u112 112)⟩,⟨(R u7 Z1132 7),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4105 u48 48) u112 112),(R u7 Z1132 7)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2932,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),Z1852,Z3574,(R u65 Z440 65)⟩,⟨Z952,Z2170,Z3880,Z952⟩,⟨(R u96 Z1216 96),Z2656,(R (R Z4138 u48 48) u112 112),(R u96 Z1216 96)⟩,⟨(R u96 Z1433 96),(R u62 Z2978 62),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z548,(R u98 Z1932 98),Z3644,Z548⟩,⟨(R u82 Z1007 82),Z2252,Z3915,(R u82 Z1007 82)⟩,⟨Z1248,(R (R Z2721 u55 55) u61 61),Z1248,Z1248⟩,⟨(R u62 Z1510 62),(R (R Z3120 u123 123) u128 128),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1736 98),(R u63 (R u62 Z3266 62) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z650,Z2047,Z3799,Z650⟩,⟨(R u18 Z1081 18),Z2364,(R (R Z4041 u48 48) u112 112),(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R Z2880 u55 55),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u34 Z1802 34),Z3467,(R u15 (R u7 Z308 7) 15)⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3858,(R u82 Z910 82)⟩,⟨Z1156,(R (R Z2619 u55 55) u59 59),Z4111,Z1156⟩,⟨Z1398,(R (R Z2938 u59 59) u61 61),Z1398,Z1398⟩⟩,⟨⟨(R u65 Z452 65),(R Z1874 u33 33),Z3579,(R u65 Z452 65)⟩,⟨(R Z964 u81 81),Z2198,Z3884,(R Z964 u81 81)⟩,⟨(R u96 Z1223 96),Z2678,Z4155,(R u96 Z1223 96)⟩,⟨Z1447,(R (R Z3016 u114 114) u126 126),Z1447,Z1447⟩⟩,⟨⟨(R Z560 u79 79),Z1958,Z3716,(R Z560 u79 79)⟩,⟨Z1023,Z2259,(R (R Z3931 u48 48) u112 112),Z1023⟩,⟨Z1265,(R u125 Z2734 125),Z1265,Z1265⟩,⟨(R u96 Z1529 96),(R u127 (R u125 Z3162 125) 127),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1763,Z3319,(R u65 Z128 65)⟩,⟨(R Z666 u79 79),Z2064,Z3805,(R Z666 u79 79)⟩,⟨(R u82 Z1107 82),(R u63 (R u15 Z2398 15) 63),Z4048,(R u82 Z1107 82)⟩,⟨(R Z1366 u59 59),Z2901,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u98 Z1826 98),Z3500,(R u15 (R u7 Z317 7) 15)⟩,⟨Z926,(R u34 Z2125 34),Z3862,Z926⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R Z4124 u48 48) u112 112),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1414,(R u125 Z2956 125),Z1414,Z1414⟩⟩,⟨⟨(R u15 Z518 15),Z1893,Z3594,(R u15 Z518 15)⟩,⟨(R u18 Z972 18),(R (R Z2217 u111 111) u123 123),Z3901,(R u18 Z972 18)⟩,⟨Z1227,Z2682,Z4162,Z1227⟩,⟨(R Z1473 u61 61),(R Z3094 u59 59),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z2007 u71 71) u119 119),Z3733,(R u80 Z596 80)⟩,⟨Z1039,Z2276,Z3949,Z1039⟩,⟨(R Z1285 u81 81),Z2753,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u63 Z1566 63),(R u127 (R u125 Z3166 125) 127),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1780,Z3335,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u15 Z747 15) u16 16),Z2080,Z3827,(R (R u15 Z747 15) u16 16)⟩,⟨(R u82 Z1115 82),Z2499,Z4061,(R u82 Z1115 82)⟩,⟨Z1375,(R (R Z2909 u119 119) u128 128),Z1375,Z1375⟩⟩,⟨⟨(R Z402 u71 71),(R u98 Z1837 98),Z3539,(R Z402 u71 71)⟩,⟨(R Z940 u17 17),(R u98 Z2154 98),Z3874,(R Z940 u17 17)⟩,⟨(R u96 Z1210 96),Z2652,Z4131,(R u96 Z1210 96)⟩,⟨(R u96 Z1426 96),(R u62 Z2966 62),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u15 Z529 15),(R u34 Z1910 34),Z3632,(R u15 Z529 15)⟩,⟨(R u18 Z985 18),Z2223,(R (R Z3909 u48 48) u112 112),(R u18 Z985 18)⟩,⟨Z1236,(R Z2696 u114 114),Z1236,Z1236⟩,⟨(R Z1494 u95 95),Z3113,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u15 Z621 15),Z2011,Z3756,(R u15 Z621 15)⟩,⟨Z1052,(R Z2302 u61 61),Z3959,Z1052⟩,⟨(R u18 Z1293 18),(R u62 Z2762 62),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u62 (R Z3199 u61 61) 62),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z3246 63),(R u65 Z24 65)⟩,⟨(R u15 Z632 15),Z2041,Z3789,(R u15 Z632 15)⟩,⟨(R Z1072 u81 81),(R u62 Z2348 62),Z4034,(R Z1072 u81 81)⟩,⟨(R u82 Z1325 82),Z2795,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1796 u97 97),Z3462,(R u65 Z238 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2102,Z3835,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1140,Z2594,Z4108,Z1140⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1860,Z3575,(R u65 Z443 65)⟩,⟨Z960,(R Z2193 u59 59),Z3881,Z960⟩,⟨(R u96 Z1217 96),Z2657,(R (R Z4139 u48 48) u112 112),(R u96 Z1217 96)⟩,⟨(R u96 Z1438 96),Z2994,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z554,(R u98 Z1937 98),Z3651,Z554⟩,⟨(R u82 Z1009 82),Z2253,Z3916,(R u82 Z1009 82)⟩,⟨Z1251,(R (R Z2722 u55 55) u61 61),Z1251,Z1251⟩,⟨(R u62 Z1520 62),(R (R Z3122 u123 123) u128 128),(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u98 Z1739 98),(R u63 Z3269 63),(R u7 (R u1 Z100 1) 7)⟩,⟨Z651,Z2053,Z3800,Z651⟩,⟨(R u18 Z1087 18),(R (R Z2376 u112 112) u126 126),Z4044,(R u18 Z1087 18)⟩,⟨Z1337,(R Z2881 u55 55),Z1337,Z1337⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R u34 Z1810 34),Z3488,(R u15 (R u7 Z309 7) 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2116 u97 97),Z3859,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2620 u55 55) u59 59),Z4112,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1402,(R u125 Z2945 125),Z1402,Z1402⟩⟩,⟨⟨Z459,Z1880,Z3589,Z459⟩,⟨(R Z966 u81 81),Z2200,Z3885,(R Z966 u81 81)⟩,⟨Z1224,Z2679,Z4156,Z1224⟩,⟨(R Z1469 u61 61),Z3071,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R Z564 u79 79),(R u7 Z1965 7),Z3719,(R Z564 u79 79)⟩,⟨Z1027,Z2265,Z3934,Z1027⟩,⟨Z1267,(R u125 Z2735 125),Z1267,Z1267⟩,⟨(R u96 Z1538 96),(R u127 (R u125 Z3163 125) 127),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1768 u33 33),Z3325,(R u65 Z129 65)⟩,⟨(R Z694 u16 16),Z2067,Z3806,(R Z694 u16 16)⟩,⟨(R u82 Z1109 82),(R u63 (R u15 Z2401 15) 63),(R (R Z4056 u48 48) u112 112),(R u82 Z1109 82)⟩,⟨(R Z1367 u59 59),Z2904,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R u98 Z1827 98),Z3505,(R u15 (R u7 Z320 7) 15)⟩,⟨Z934,(R u34 Z2128 34),Z3866,Z934⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z4127,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1421 96),(R u125 Z2957 125),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u15 Z519 15),Z1894,Z3596,(R u15 Z519 15)⟩,⟨(R u18 Z974 18),(R (R Z2219 u111 111) u123 123),Z3902,(R u18 Z974 18)⟩,⟨(R u96 Z1228 96),Z2690,Z4163,(R u96 Z1228 96)⟩,⟨Z1478,(R Z3096 u59 59),Z1478,Z1478⟩⟩,⟨⟨(R u80 Z598 80),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3735,(R u80 Z598 80)⟩,⟨Z1043,Z2285,(R (R Z3952 u48 48) u112 112),Z1043⟩,⟨(R Z1286 u81 81),(R u62 Z2755 62),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u63 Z1568 63),(R (R u125 Z3175 125) u126 126),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z1789,Z3337,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2086 u33 33),Z3828,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u82 Z1120 82),Z2525,Z4062,(R u82 Z1120 82)⟩,⟨Z1381,(R (R Z2910 u119 119) u128 128),Z1381,Z1381⟩⟩,⟨⟨Z406,(R u98 Z1839 98),Z3540,Z406⟩,⟨Z948,(R u98 Z2157 98),Z3875,Z948⟩,⟨Z1212,Z2653,(R (R Z4135 u48 48) u112 112),Z1212⟩,⟨(R u96 Z1427 96),(R u62 Z2971 62),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R u15 Z531 15),(R u34 Z1911 34),Z3633,(R u15 Z531 15)⟩,⟨(R u82 Z997 82),Z2233,Z3912,(R u82 Z997 82)⟩,⟨Z1239,(R Z2697 u114 114),Z1239,Z1239⟩,⟨Z1500,Z3117,Z1500,Z1500⟩⟩,⟨⟨(R u15 Z622 15),Z2021,Z3763,(R u15 Z622 15)⟩,⟨Z1053,(R u125 Z2319 125),Z4018,Z1053⟩,⟨(R u18 Z1299 18),(R u62 Z2767 62),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u62 (R Z3200 u61 61) 62),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u65 Z25 65)⟩,⟨(R u15 Z633 15),Z2043,Z3792,(R u15 Z633 15)⟩,⟨(R Z1074 u81 81),(R Z2351 u48 48),Z4038,(R Z1074 u81 81)⟩,⟨(R u82 Z1328 82),(R (R Z2804 u114 114) u126 126),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1800 34),Z3463,(R u65 Z239 65)⟩,⟨(R u82 Z906 82),Z2103,Z3837,(R u82 Z906 82)⟩,⟨(R u7 Z1141 7),(R (R Z2615 u55 55) u59 59),Z4109,(R u7 Z1141 7)⟩,⟨Z1394,(R (R Z2934 u59 59) u61 61),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z446 65),Z1866,Z3577,(R u65 Z446 65)⟩,⟨Z961,(R Z2195 u59 59),Z3882,Z961⟩,⟨Z1218,Z2665,Z4153,Z1218⟩,⟨(R u96 Z1439 96),Z2995,(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨Z558,(R u98 Z1942 98),Z3665,Z558⟩,⟨(R u82 Z1011 82),Z2257,Z3923,(R u82 Z1011 82)⟩,⟨Z1262,(R (R Z2724 u55 55) u61 61),Z1262,Z1262⟩,⟨(R u96 Z1527 96),(R Z3123 u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3317,(R u7 (R u1 Z101 1) 7)⟩,⟨Z652,Z2056,Z3801,Z652⟩,⟨(R u18 Z1089 18),(R u63 Z2394 63),Z4045,(R u18 Z1089 18)⟩,⟨(R Z1363 u59 59),(R Z2883 u55 55),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u7 Z310 7),(R u34 Z1811 34),Z3491,(R u7 Z310 7)⟩,⟨Z917,Z2117,Z3860,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2630,(R (R Z4115 u48 48) u112 112),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1404,Z2946,Z1404,Z1404⟩⟩,⟨⟨(R Z506 u66 66),Z1881,Z3591,(R Z506 u66 66)⟩,⟨(R Z967 u81 81),Z2205,Z3886,(R Z967 u81 81)⟩,⟨(R u96 Z1225 96),Z2680,Z4158,(R u96 Z1225 96)⟩,⟨(R Z1470 u61 61),(R Z3092 u59 59),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u80 Z592 80),Z1985,Z3722,(R u80 Z592 80)⟩,⟨Z1032,Z2269,Z3936,Z1032⟩,⟨Z1273,(R u125 Z2744 125),Z1273,Z1273⟩,⟨(R u96 Z1540 96),(R u127 (R u125 Z3164 125) 127),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1769 u33 33),Z3327,(R u65 Z130 65)⟩,⟨Z722,Z2070,Z3809,Z722⟩,⟨(R u82 Z1113 82),(R u63 (R u15 Z2402 15) 63),Z4059,(R u82 Z1113 82)⟩,⟨Z1369,(R (R Z2906 u119 119) u128 128),Z1369,Z1369⟩⟩,⟨⟨(R u7 Z363 7),(R u98 Z1828 98),Z3517,(R u7 Z363 7)⟩,⟨Z935,(R u98 Z2145 98),Z3868,Z935⟩,⟨Z1182,(R (R Z2646 u119 119) u123 123),Z4128,Z1182⟩,⟨Z1424,(R Z2962 u123 123),Z1424,Z1424⟩⟩,⟨⟨Z522,(R Z1903 u97 97),Z3613,Z522⟩,⟨(R u18 Z981 18),(R (R Z2221 u111 111) u123 123),Z3906,(R u18 Z981 18)⟩,⟨Z1231,Z2691,Z4165,Z1231⟩,⟨(R u125 Z1480 125),Z3111,(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u80 Z609 80),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3739,(R u80 Z609 80)⟩,⟨(R Z1044 u17 17),(R Z2299 u61 61),Z3956,(R Z1044 u17 17)⟩,⟨Z1288,Z2757,Z1288,Z1288⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u62 Z3195 62),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z1790,Z3339,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2091,Z3829,(R u96 (R u80 Z817 80) 96)⟩,⟨(R u82 Z1121 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4063,(R u82 Z1121 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2912,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1841 98),Z3543,(R u1 Z423 1)⟩,⟨Z950,(R u98 Z2160 98),Z3877,Z950⟩,⟨(R u96 Z1213 96),Z2654,(R (R Z4136 u48 48) u112 112),(R u96 Z1213 96)⟩,⟨Z1429,(R u62 Z2972 62),Z1429,Z1429⟩⟩,⟨⟨Z542,(R u34 Z1916 34),Z3635,Z542⟩,⟨(R u82 Z998 82),Z2239,Z3913,(R u82 Z998 82)⟩,⟨Z1242,(R Z2699 u114 114),Z1242,Z1242⟩,⟨(R u62 Z1507 62),(R (R Z3118 u123 123) u128 128),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨Z628,Z2027,Z3784,Z628⟩,⟨Z1063,(R Z2324 u111 111),Z4022,Z1063⟩,⟨(R u82 Z1316 82),(R u62 Z2768 62),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R u62 (R Z3201 u61 61) 62),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1735 98),(R u63 (R u62 Z3265 62) 63),(R u65 Z28 65)⟩,⟨(R u15 Z634 15),Z2044,Z3793,(R u15 Z634 15)⟩,⟨Z1076,Z2362,Z4039,Z1076⟩,⟨(R u82 Z1329 82),Z2859,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),(R u34 Z1801 34),Z3465,(R u15 (R u7 Z305 7) 15)⟩,⟨(R u82 Z907 82),(R Z2112 u97 97),Z3854,(R u82 Z907 82)⟩,⟨(R Z1151 u55 55),(R (R Z2616 u55 55) u59 59),Z4110,(R Z1151 u55 55)⟩,⟨Z1397,(R (R Z2935 u59 59) u61 61),Z1397,Z1397⟩⟩,⟨⟨(R u65 Z447 65),Z1872,Z3578,(R u65 Z447 65)⟩,⟨Z963,(R Z2196 u59 59),Z3883,Z963⟩,⟨(R u96 Z1222 96),(R Z2673 u50 50),Z4154,(R u96 Z1222 96)⟩,⟨Z1444,Z3007,Z1444,Z1444⟩⟩,⟨⟨(R Z559 u79 79),(R u98 Z1943 98),Z3697,(R Z559 u79 79)⟩,⟨(R u82 Z1012 82),Z2258,Z3929,(R u82 Z1012 82)⟩,⟨Z1264,(R (R Z2726 u55 55) u61 61),Z1264,Z1264⟩,⟨(R u96 Z1528 96),(R u127 (R u125 Z3161 125) 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1746,Z3318,(R u1 Z102 1)⟩,⟨Z653,(R Z2063 u112 112),Z3803,Z653⟩,⟨(R u82 Z1103 82),(R u63 Z2396 63),Z4046,(R u82 Z1103 82)⟩,⟨(R Z1364 u59 59),(R Z2884 u55 55),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R u34 Z1813 34),Z3495,(R u15 (R u7 Z314 7) 15)⟩,⟨Z922,(R u34 Z2122 34),Z3861,Z922⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z4122,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1410,(R u125 Z2955 125),Z1410,Z1410⟩⟩,⟨⟨Z512,Z1892,Z3593,Z512⟩,⟨(R u18 Z971 18),Z2211,Z3896,(R u18 Z971 18)⟩,⟨(R u96 Z1226 96),Z2681,Z4160,(R u96 Z1226 96)⟩,⟨(R Z1471 u61 61),(R Z3093 u59 59),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z594,(R (R Z2005 u111 111) u119 119),Z3724,Z594⟩,⟨Z1038,(R Z2271 u112 112),Z3938,Z1038⟩,⟨Z1274,(R Z2749 u119 119),Z1274,Z1274⟩,⟨(R Z1551 u126 126),(R u127 (R u125 Z3165 125) 127),(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z1777,Z3333,(R Z191 u66 66)⟩,⟨(R u15 (R u7 Z735 7) 15),Z2076,Z3826,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u82 Z1114 82),Z2488,Z4060,(R u82 Z1114 82)⟩,⟨Z1370,(R (R Z2907 u119 119) u128 128),Z1370,Z1370⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1836 98),Z3538,(R u80 Z399 80)⟩,⟨Z937,(R u98 Z2151 98),Z3873,Z937⟩,⟨Z1189,Z2647,Z4129,Z1189⟩,⟨(R u96 Z1425 96),Z2965,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u15 Z524 15),Z1905,Z3620,(R u15 Z524 15)⟩,⟨(R u18 Z983 18),(R (R Z2222 u111 111) u123 123),Z3908,(R u18 Z983 18)⟩,⟨Z1235,(R Z2695 u114 114),Z1235,Z1235⟩,⟨(R u125 Z1482 125),Z3112,(R u125 Z1482 125),(R u125 Z1482 125)⟩⟩,⟨⟨Z618,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3745,Z618⟩,⟨Z1051,(R Z2300 u61 61),Z3957,Z1051⟩,⟨(R u18 Z1290 18),(R u62 Z2761 62),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u63 Z1571 63),(R u62 (R Z3198 u61 61) 62),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z1794 u97 97),Z3341,(R u1 Z213 1)⟩,⟨(R u96 (R u80 Z820 80) 96),Z2093,Z3830,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1129,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4104,Z1129⟩,⟨(R (R Z1390 u95 95) u123 123),Z2922,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),Z1850,Z3572,(R u1 Z426 1)⟩,⟨Z951,Z2166,Z3879,Z951⟩,⟨Z1215,Z2655,(R (R Z4137 u48 48) u112 112),Z1215⟩,⟨(R u96 Z1432 96),(R u62 Z2977 62),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z546,(R u34 Z1922 34),Z3639,Z546⟩,⟨(R u82 Z1000 82),Z2243,Z3914,(R u82 Z1000 82)⟩,⟨Z1247,Z2710,Z1247,Z1247⟩,⟨(R u62 Z1509 62),(R (R Z3119 u123 123) u128 128),(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨(R u15 Z630 15),Z2030,Z3786,(R u15 Z630 15)⟩,⟨Z1064,Z2329,(R (R Z4025 u48 48) u112 112),Z1064⟩,⟨(R u82 Z1319 82),Z2782,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R u63 Z3235 63),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
