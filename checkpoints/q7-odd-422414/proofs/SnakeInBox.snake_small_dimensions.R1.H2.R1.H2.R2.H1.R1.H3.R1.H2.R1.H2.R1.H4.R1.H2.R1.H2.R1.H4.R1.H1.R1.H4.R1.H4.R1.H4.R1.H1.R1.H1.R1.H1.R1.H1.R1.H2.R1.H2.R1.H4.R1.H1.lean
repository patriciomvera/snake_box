import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15704342563) (lf 548871) (lf 548871)) (lf 62125695688745) (lf 133605361344659) (lf 2072701)) (node (node (lf 3154239495) (lf 16241942642) (lf 3154239495) (lf 3154239495)) (lf 101167352135846) (lf 68725718605909) (lf 3457327)) (node (lf 12550627467) (lf 4094107697) (lf 108807751456828358694338600) (lf 3359079)) (node (lf 11879653543) (lf 6107521035) (lf 16175177937) (lf 548880))) (node (node (node (lf 2617368583) (lf 11677769774) (lf 2617368583) (lf 2617368583)) (lf 32439150206995) (lf 16443482325) (lf 8658067577)) (node (node (lf 82814444134824463330082835) (lf 126458467762266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825541145) (lf 778327) (lf 3440955)) (node (lf 352291) (lf 598083) (lf 1630362445917470794) (lf 3178861)) (node (lf 58827831894059) (lf 7315529805) (lf 134706483716275) (lf 12214255640))) (node (node (node (lf 40133852274697) (lf 128655075131446) (lf 40133852274697) (lf 40133852274697)) (lf 133603213598867) (lf 118211594469526) (lf 3514795)) (node (node (lf 30238247673875) (lf 16912449637) (lf 30238247673875) (lf 30238247673875)) (lf 1414163272302936090) (lf 827491) (lf 3293509)) (node (lf 1876149) (lf 6912811079) (lf 68726792478797) (lf 3539315)) (node (lf 3288703019) (lf 1504253957957566534) (lf 68727329169461) (lf 11677319196))) (node (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (lf 16443187381) (lf 1117012018962530504) (lf 3178789)) (node (node (lf 31337759301641) (lf 138555109113976) (lf 31337759301641) (lf 31337759301641)) (lf 8389107771) (lf 15638257891) (lf 3408215)) (node (lf 127005875314855) (lf 7047028807) (lf 9298226494919463764140) (lf 3473789)) (node (lf 26941189349415) (lf 63227757764691) (lf 66528306077785) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 3288702993) (lf 8929206032956583854226) (lf 14020102025498824769596)) (node (node (lf 95667109314694) (lf 16913031292) (lf 95667109314694) (lf 95667109314694)) (lf 100617260679318) (lf 68725718556701) (lf 3195187)) (node (lf 120409073868939) (lf 175930450870320) (lf 136904835915945) (lf 3506535)) (node (lf 12416589993) (lf 129207314784459) (lf 16174948529) (lf 827408))) (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (lf 63225878470707) (lf 47834326425623) (lf 1056889)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (lf 136901614297257) (lf 1777873) (lf 3277117)) (node (lf 1400995) (lf 1646787) (lf 15906726115) (lf 3285391)) (node (lf 90068884478223274941366282) (lf 14832738507) (lf 134156727894194) (lf 14362001432))) (node (node (node (lf 13423149193) (lf 138550679928886) (lf 13423149193) (lf 13423149193)) (lf 1482805) (lf 66526426882121) (lf 3293455)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 103916399583387) (lf 1876195) (lf 3244363)) (node (lf 56628003282983) (lf 6912794631) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 7315267629) (lf 1504253957554880526) (lf 139104933028083) (lf 1597468))) (node (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339772796967) (lf 12765570287955625001034) (lf 3309861)) (node (lf 10330573028832560988180) (lf 4094074909) (lf 15504007335) (lf 3539287)) (node (lf 6715398561535624495238) (lf 14027399367) (lf 1925351) (lf 3408255)) (node (lf 1360113478899417102) (lf 50033618214931) (lf 13872528070710125199416) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 16912449571) (lf 1204363) (lf 1204363)) (lf 7583703057) (lf 7852466261) (lf 139104127525053)) (node (node (lf 10035389090457605750792) (lf 126458199326806) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 66524279136309) (lf 16980353243) (lf 3359031)) (node (lf 10478164998020038606868) (lf 581699) (lf 9150666052579048063176) (lf 3309929)) (node (lf 15637881001) (lf 981896882577490058) (lf 64329148555347) (lf 16107044880))) (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 15704342629) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136351858458792) (lf 106993846205060452603936802) (lf 3440961)) (node (lf 1384611) (lf 1745097) (lf 15772442827) (lf 3457393)) (node (lf 129205167038635) (lf 15906611405) (lf 2007157) (lf 15435874328))) (node (node (node (lf 5033287691) (lf 119859250413626) (lf 5033287691) (lf 5033287691)) (lf 4094107701) (lf 66526426767385) (lf 3522833)) (node (node (lf 14429642899) (lf 133056611369066) (lf 14429642899) (lf 14429642899)) (lf 103366643826842) (lf 1892455) (lf 3440975)) (node (lf 56628003266567) (lf 127007083520135) (lf 132507057873101) (lf 3506553)) (node (lf 12684992683) (lf 7583965257) (lf 139104664576181) (lf 1875996))) (node (node (node (lf 42333143965709) (lf 1876163) (lf 42333143965709) (lf 42333143965709)) (lf 1396146674501828630) (lf 121510733439179) (lf 3309863)) (node (lf 50029725442067) (lf 8389107741) (lf 66528037642343) (lf 3473755)) (node (lf 3288670247) (lf 15638077641) (lf 1974385) (lf 3539327)) (node (lf 96218744414351) (lf 120410953392339) (lf 136905641238745) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (lf 131953275011240) (lf 16443416787) (lf 139104060407996)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 66524279136297) (lf 16980353229) (lf 3506487)) (node (lf 1237135) (lf 1630403) (lf 9150666052578913616040) (lf 3441003)) (node (lf 32438747504683) (lf 5436448843) (lf 1666395641519816754) (lf 229400))) (node (node (node (lf 13355901063) (lf 119858981978166) (lf 13355901063) (lf 13355901063)) (lf 133603213615283) (lf 118761685926086) (lf 3350935)) (node (node (lf 46732801155093) (lf 16241279077) (lf 46732801155093) (lf 46732801155093)) (lf 33539064422427) (lf 8634112179769926238370) (lf 3547567)) (node (lf 1482921) (lf 1876181) (lf 1941613) (lf 3391859)) (node (lf 6862972516324592599178) (lf 6375956551) (lf 68727329415253) (lf 16643981336))) (node (node (node (lf 10403029131) (lf 128655343566906) (lf 10403029131) (lf 10403029131)) (lf 12416622771) (lf 16711885015) (lf 3522841)) (node (node (lf 14429905047) (lf 136355548954736) (lf 14429905047) (lf 14429905047)) (lf 1548349) (lf 1612345848116297798) (lf 3162451)) (node (lf 88859811120682653817520134) (lf 1035937878814244998) (lf 139104396091565) (lf 3375485)) (node (lf 12684992653) (lf 16174948553) (lf 9150688575524852891828) (lf 16241279004))) (node (node (node (lf 1140973579) (lf 15705071722) (lf 1140973579) (lf 1140973579)) (lf 101717107957911) (lf 120960977617050) (lf 3309867)) (node (lf 50031738707987) (lf 103916332548268) (lf 66527500754985) (lf 3514795)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 13577380161132188991568) (lf 1335312)) (node (lf 792729753094504590) (lf 120410819158163) (lf 136905574121688) (lf 14631067738))))) (node (node (node (node (node (lf 548875) (lf 15704809578) (lf 548875) (lf 548875)) (lf 3288719377) (lf 8929206034056162730178) (lf 68727329366109)) (node (node (lf 9961448974183116652550) (lf 16643981379) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 101167352135830) (lf 51133398294557) (lf 3506479)) (node (lf 14698111115) (lf 175925887434800) (lf 108807751488355205353373736) (lf 3408231)) (node (lf 12416524455) (lf 7181262859) (lf 16175177905) (lf 1597456))) (node (node (node (lf 4764852231) (lf 15369355310) (lf 4764852231) (lf 4764852231)) (lf 63225878454323) (lf 9003002018649834406036) (lf 8658067569)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 8120639529) (lf 14832836817) (lf 3473723)) (node (lf 417827) (lf 630851) (lf 1630362445917470762) (lf 3244397)) (node (lf 58827026554891) (lf 7315628109) (lf 134706483585203) (lf 12482723864))) (node (node (node (lf 9740205152083657170950) (lf 131953610063926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 6863008549520194945170) (lf 1777753) (lf 3547567)) (node (node (lf 47830433718291) (lf 16913309820) (lf 47830433718291) (lf 47830433718291)) (lf 1414162721943142426) (lf 860261) (lf 3342661)) (node (lf 1026919682631073954) (lf 56630687899719) (lf 68726792478765) (lf 3277173)) (node (lf 4094009387) (lf 1504246260973486094) (lf 112434528969722038816768052) (lf 12214255644))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 12685058197) (lf 1794139) (lf 3195173)) (node (lf 48929945346057) (lf 68723570860085) (lf 128108608643271) (lf 3424599)) (node (lf 100617059360903) (lf 5973352521) (lf 1974507) (lf 3539325)) (node (lf 26941189349391) (lf 63228026200147) (lf 66528306077753) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 7583703085) (lf 1744981) (lf 14020102025498287898684)) (node (node (lf 44533509398543) (lf 119861129461846) (lf 44533509398543) (lf 44533509398543)) (lf 1515577) (lf 68725718491165) (lf 3277107)) (node (lf 981886983751221386) (lf 175930450837552) (lf 136905372803273) (lf 3539303)) (node (lf 11879653513) (lf 120410282221707) (lf 132507057856721) (lf 1875984))) (node (node (node (lf 10134560903) (lf 133052584837166) (lf 10134560903) (lf 10134560903)) (lf 63225610002451) (lf 12617996333166656897094) (lf 1056881)) (node (node (lf 12013756563) (lf 138553095848026) (lf 12013756563) (lf 12013756563)) (lf 101717040857256) (lf 14765719760) (lf 3350935)) (node (lf 1466531) (lf 1679555) (lf 15906726091) (lf 3375473)) (node (lf 90068884532266470469812234) (lf 15906480331) (lf 134156727763122) (lf 14630469656))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 3825639475) (lf 48934106505241) (lf 3375377)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 102816351084699) (lf 1908965) (lf 3293515)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 110016824868412175078228012) (lf 3375481)) (node (lf 7315365933) (lf 1712209) (lf 136905641320661) (lf 14362001436))) (node (node (node (lf 1155085) (lf 827459) (lf 1155085) (lf 1155085)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3326245)) (node (lf 10330573028832560988168) (lf 8389107765) (lf 15503777959) (lf 3359067)) (node (lf 8486285992611741450374) (lf 14564270279) (lf 1925295) (lf 3441023)) (node (lf 1360113478899384334) (lf 63227757748243) (lf 13872528070710125068344) (lf 548899)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (lf 97318457409704) (lf 7852499029) (lf 139104597410012)) (node (node (lf 10035389090457605734408) (lf 128657222615126) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3825655849) (lf 139103053766869) (lf 3408183)) (node (lf 10478164998020038606860) (lf 614467) (lf 9150666052579048063144) (lf 3342697)) (node (lf 15637749897) (lf 1053954476615417994) (lf 64329148555315) (lf 16241278992))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 102816619602099) (lf 119311441748167) (lf 3285391)) (node (node (lf 15944596496403) (lf 15705350250) (lf 15944596496403) (lf 15944596496403)) (lf 1531963) (lf 106994141352965631956762658) (lf 3473729)) (node (lf 1417379) (lf 1876169) (lf 15772442795) (lf 3482023)) (node (lf 102816082649227) (lf 14832738445) (lf 68727597867123) (lf 15704342552))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 7852204085) (lf 14564384981) (lf 3522835)) (node (node (lf 118209782145171) (lf 136355146301546) (lf 118209782145171) (lf 118209782145171)) (lf 103366643761306) (lf 57731273482279) (lf 3457359)) (node (lf 56628540137479) (lf 127008023044231) (lf 139104127639757) (lf 3539321)) (node (lf 15906218155) (lf 5436416017) (lf 139104933028053) (lf 15435874332))) (node (node (node (lf 11543879818) (lf 15435874371) (lf 11543879818) (lf 11543879818)) (lf 1396146674501730326) (lf 121510733439131) (lf 3162411)) (node (lf 32437539397643) (lf 95509714816837451367415836) (lf 62129454243913) (lf 3490139)) (node (lf 3825541159) (lf 14027399305) (lf 62129722695761) (lf 196624)) (node (lf 11745452199) (lf 133605092925651) (lf 136905641238713) (lf 14362001443)))) (node (node (node (node (lf 873787397950750854) (lf 13087653934) (lf 873787397950750854) (lf 873787397950750854)) (lf 1466419) (lf 14832836821) (lf 1139544861982818492)) (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (lf 66524279136281) (lf 1135028616763703500) (lf 3522871)) (node (lf 10403111055) (lf 1663171) (lf 1925227) (lf 3457387)) (node (lf 58827026571307) (lf 6241755211) (lf 1666395641519685682) (lf 286744))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 102816619585683) (lf 118761685926038) (lf 3416479)) (node (node (lf 12080816274) (lf 16242221170) (lf 12080816274) (lf 12080816274)) (lf 32439015923739) (lf 8929260084949279064226) (lf 3178821)) (node (lf 1876137) (lf 1026937276964864194) (lf 68727060930667) (lf 3424627)) (node (lf 8633859947400709554314) (lf 5033746447) (lf 68727329415221) (lf 16912449560))) (node (node (node (lf 11476770955) (lf 131953878499386) (lf 11476770955) (lf 11476770955)) (lf 12685058227) (lf 136903762043081) (lf 3375389)) (node (node (lf 118209782145159) (lf 138554572243056) (lf 118209782145159) (lf 118209782145159)) (lf 4094124085) (lf 1612345848116297766) (lf 3277139)) (node (lf 100617059377319) (lf 1035945575395639430) (lf 139104127393965) (lf 3391869)) (node (lf 15906349229) (lf 131955422757064) (lf 9298262528114529304756) (lf 16643981340))) (node (node (node (lf 1140973575) (lf 16107044931) (lf 1140973575) (lf 1140973575)) (lf 101717107859607) (lf 120960977551514) (lf 3359023)) (node (lf 50031738707979) (lf 138551150198964) (lf 66528037642313) (lf 3162467)) (node (lf 7046832169) (lf 1663051) (lf 13577380161132188991536) (lf 11677319184)) (node (lf 1450033) (lf 133605361377491) (lf 136905574121656) (lf 1876003))))) (node (node (node (node (node (lf 548883) (lf 16107044899) (lf 548883) (lf 548883)) (lf 7583703087) (lf 8043744303020015894674) (lf 14020102025498824900700)) (node (node (lf 11745222795) (lf 16644595832) (lf 11745222795) (lf 11745222795)) (lf 828762948696850582) (lf 51133398229021) (lf 3522863)) (node (lf 14698373275) (lf 1441222253529727024) (lf 136905372803303) (lf 3424615)) (node (lf 11342766217) (lf 58829979607051) (lf 16175145169) (lf 14362001424))) (node (node (node (lf 2617434119) (lf 126455514972206) (lf 2617434119) (lf 2617434119)) (lf 63225475784723) (lf 1761367) (lf 1056893)) (node (node (lf 10403111059) (lf 131956025983066) (lf 10403111059) (lf 10403111059)) (lf 8120639513) (lf 1810649) (lf 3506491)) (node (lf 811043) (lf 630857) (lf 1630362445917274154) (lf 3309933)) (node (lf 58827831861259) (lf 7315496973) (lf 133605898215603) (lf 548888))) (node (node (node (lf 11275411590) (lf 133053121708086) (lf 11275411590) (lf 11275411590)) (lf 8929043885775664726162) (lf 66526426882133) (lf 3383707)) (node (node (lf 30238247673863) (lf 128658296356966) (lf 30238247673863) (lf 30238247673863)) (lf 103916399648939) (lf 893029) (lf 3211591)) (node (lf 1368103) (lf 6912925767) (lf 68727060930637) (lf 3309941)) (node (lf 7315234859) (lf 1504253957957566478) (lf 112434676543674628493180980) (lf 12482723868))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 16443220149) (lf 52233044189267) (lf 3227941)) (node (lf 48932092846103) (lf 68723570860077) (lf 15638257863) (lf 3473751)) (node (lf 127005875364007) (lf 7047094345) (lf 1974503) (lf 3359103)) (node (lf 25841409253391) (lf 63227623530515) (lf 66527500640313) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 3288670225) (lf 6241820755) (lf 139104664527069)) (node (node (lf 10035244958226898321416) (lf 14362124374) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3825655861) (lf 14832853205) (lf 3391797)) (node (lf 51129237069845) (lf 1441222253529727024) (lf 136905372803241) (lf 3211625)) (node (lf 15637815465) (lf 129207314768011) (lf 1085497268139327664) (lf 15435874320))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (lf 92484965266054652776169490) (lf 12617996333166656897046) (lf 3162371)) (node (node (lf 14161240211) (lf 15435874405) (lf 14161240211) (lf 14161240211)) (lf 136351858475188) (lf 1859683) (lf 3375425)) (node (lf 1859747) (lf 1745091) (lf 15906726059) (lf 3408241)) (node (lf 102816082665643) (lf 14832771277) (lf 1099011914909499570) (lf 827416))) (node (node (node (lf 1812062219) (lf 13087752250) (lf 1812062219) (lf 1812062219)) (lf 4094074931) (lf 66526426882073) (lf 3457297)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 846779546229620890) (lf 1941733) (lf 3359055)) (node (lf 30239724199943) (lf 127008023060679) (lf 110016824881924623227781164) (lf 3424633)) (node (lf 7315234829) (lf 7583965261) (lf 136905641320629) (lf 14630469660))) (node (node (node (lf 15944059559947) (lf 1876035) (lf 15944059559947) (lf 15944059559947)) (lf 30239992635415) (lf 12765570287955624935450) (lf 3162407)) (node (lf 1269787) (lf 4094009373) (lf 1044962122311188646) (lf 3391835)) (node (lf 8486322021408760414342) (lf 15638012103) (lf 1892527) (lf 3473791)) (node (lf 1360112928808026126) (lf 63228026183699) (lf 13872496542763149099064) (lf 1597475)))) (node (node (node (node (lf 1597579) (lf 100067235512366) (lf 1597579) (lf 1597579)) (lf 131953275027628) (lf 14564368595) (lf 139104597409980)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 3825655833) (lf 139103053766861) (lf 3424567)) (node (lf 1269911) (lf 680003) (lf 8855486620552901755048) (lf 3359083)) (node (lf 8560118009301034123400) (lf 1053962173196812426) (lf 63228563054643) (lf 16643981328))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 100617462112403) (lf 119311441748119) (lf 3293443)) (node (node (lf 29139004497941) (lf 16107044965) (lf 29139004497941) (lf 29139004497941)) (lf 33539064487979) (lf 106994141370980030466244642) (lf 3506497)) (node (lf 1482915) (lf 1745101) (lf 15772246187) (lf 3539313)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 66528306159701) (lf 16107044888))) (node (node (node (lf 5033385995) (lf 15369453626) (lf 5033385995) (lf 5033385995)) (lf 7852236853) (lf 136903762043093) (lf 3424537)) (node (node (lf 12282159239) (lf 138554169589866) (lf 12282159239) (lf 12282159239)) (lf 846779546229620890) (lf 57731273252903) (lf 3490127)) (node (lf 88858040197222780681601030) (lf 1035945575462789314) (lf 139104127639725) (lf 3187075)) (node (lf 12685025453) (lf 7583965201) (lf 139104933028021) (lf 15704342556))) (node (node (node (lf 13691363466) (lf 15436636262) (lf 13691363466) (lf 13691363466)) (lf 1396146124410372118) (lf 120960977617098) (lf 3195179)) (node (lf 50029725442059) (lf 139100906021045) (lf 62129454243881) (lf 3539291)) (node (lf 2751782921) (lf 15638143177) (lf 62129722695729) (lf 229392)) (node (lf 11745452175) (lf 118211795902611) (lf 136905641107641) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (lf 32439284441139) (lf 16443449557) (lf 1056863)) (node (node (lf 5570256915) (lf 14630559834) (lf 5570256915) (lf 5570256915)) (lf 3825639449) (lf 6376087639) (lf 3359035)) (node (lf 10335993998) (lf 1728707) (lf 59930564976683) (lf 3506539)) (node (lf 58827831877675) (lf 7315497035) (lf 1666395090623021106) (lf 1335320))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133603213631667) (lf 972895731106496662) (lf 3449251)) (node (node (lf 14228553877) (lf 16643981413) (lf 14228553877) (lf 14228553877)) (lf 1414163272303001642) (lf 8929278099347788546210) (lf 3227973)) (node (lf 1482925) (lf 1630279) (lf 62129722712141) (lf 3473779)) (node (lf 8633913990596238000266) (lf 6375956495) (lf 68727597867093) (lf 286748))) (node (node (node (lf 10403045515) (lf 133053390143546) (lf 10403045515) (lf 10403045515)) (lf 16443154611) (lf 16711885013) (lf 3391773)) (node (node (lf 963870385950048390) (lf 136355683172466) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094124077) (lf 1612345848116068390) (lf 3342675)) (node (lf 96218610196615) (lf 1646665) (lf 9298240007368016167084) (lf 3416479)) (node (lf 8707709976289488486540) (lf 1728595) (lf 9298276040562678857908) (lf 16912449564))) (node (node (node (lf 3154255887) (lf 16107724912) (lf 3154255887) (lf 3154255887)) (lf 100617327796375) (lf 120410617757850) (lf 3408175)) (node (lf 12550627475) (lf 138551150198956) (lf 66528037642281) (lf 3309923)) (node (lf 7046897705) (lf 6107537483) (lf 13577380161132188794928) (lf 12214255632)) (node (lf 3288719405) (lf 120410953375891) (lf 136905573990584) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107462768) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688721) (lf 8929188018558074372242) (lf 14020102025498824900668)) (node (node (lf 11745222791) (lf 16912449603) (lf 11745222791) (lf 11745222791)) (lf 101167352037526) (lf 68725718605853) (lf 3162419)) (node (lf 120409073868947) (lf 175930450870328) (lf 136904835915977) (lf 3457383)) (node (lf 15637749927) (lf 99740291233316286277107722) (lf 16175145137) (lf 14630469648))) (node (node (node (lf 4764917767) (lf 128654538260526) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 48934106587159) (lf 8658034801)) (node (node (lf 12013723795) (lf 133055537627226) (lf 12013723795) (lf 12013723795)) (lf 136901614297269) (lf 1810641) (lf 3522875)) (node (lf 1368227) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 3342701)) (node (lf 90067113590792198824411146) (lf 14027432139) (lf 134156727894226) (lf 1597464))) (node (node (node (lf 13422895238) (lf 136351656640566) (lf 13422895238) (lf 13422895238)) (lf 8929061900174174208146) (lf 48934106603545) (lf 3227913)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 103916399648923) (lf 958565) (lf 3162443)) (node (lf 30239724216359) (lf 5839052807) (lf 68727060930605) (lf 3342709)) (node (lf 4094042157) (lf 1504253957957533710) (lf 112434676557187076642734132) (lf 548892))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 1499191) (lf 51133398278219) (lf 3260709)) (node (lf 48932092846089) (lf 68723570860061) (lf 15504007367) (lf 3490135)) (node (lf 127005875298439) (lf 7047159881) (lf 1974447) (lf 3383707)) (node (lf 1360113478899417126) (lf 63228026216531) (lf 13872528070710125199448) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 7583703081) (lf 7852433491) (lf 139104664395965)) (node (node (lf 10035389090457605750796) (lf 15369683030) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 31339772813337) (lf 14832853197) (lf 3424565)) (node (lf 10478020865789331144716) (lf 1597507) (lf 136904835670185) (lf 3228009)) (node (lf 12416524425) (lf 1053962173263995074) (lf 1990771) (lf 15704342544))) (node (node (node (lf 13355786375) (lf 138550143057966) (lf 13355786375) (lf 13355786375)) (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 3187075)) (node (node (lf 14161436819) (lf 15436914790) (lf 14161436819) (lf 14161436819)) (lf 136351858475176) (lf 63229100089443) (lf 3408193)) (node (lf 10773348927599370633250) (lf 1679561) (lf 130307900334251) (lf 3441009)) (node (lf 102815948431499) (lf 15906513101) (lf 133605831098546) (lf 1875992))) (node (node (node (lf 2885804043) (lf 117660227125306) (lf 2885804043) (lf 2885804043)) (lf 7852171315) (lf 66526426865689) (lf 3490065)) (node (node (lf 12282159251) (lf 131957099724906) (lf 12282159251) (lf 12282159251)) (lf 103366643826858) (lf 2007269) (lf 3408207)) (node (lf 56628540203047) (lf 118210990497927) (lf 139104396091627) (lf 3449251)) (node (lf 11879686315) (lf 5436448785) (lf 139104664576213) (lf 827420))) (node (node (node (lf 24740957921293) (lf 1597541) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3211559)) (node (lf 32437539397651) (lf 8389107757) (lf 1908841) (lf 3440987)) (node (lf 1384489) (lf 14564335817) (lf 131957100691630) (lf 3506559)) (node (lf 11879702695) (lf 102157552558725185994768402) (lf 13872528070709319761976) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (lf 131953275027624) (lf 14832804051) (lf 139104597278908)) (node (node (lf 3422740499) (lf 133055269191766) (lf 3422740499) (lf 3422740499)) (lf 8120639543) (lf 16980353237) (lf 3473719)) (node (lf 1269903) (lf 811075) (lf 9150634525732254580904) (lf 3391851)) (node (lf 1400875) (lf 1679437) (lf 1666395641519816786) (lf 16912449552))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 133602945179827) (lf 118211661586583) (lf 3326211)) (node (node (lf 46731190542357) (lf 16108003440) (lf 46731190542357) (lf 46731190542357)) (lf 33539064487963) (lf 133606435250403) (lf 3522881)) (node (lf 1417385) (lf 1876173) (lf 1062978719843958954) (lf 3359091)) (node (lf 129205167022219) (lf 5436432399) (lf 66528306159669) (lf 16241279000))) (node (node (node (lf 9597722763) (lf 126456320278586) (lf 9597722763) (lf 9597722763)) (lf 93091568025198314593337364) (lf 14564384969) (lf 3490073)) (node (node (lf 14429642887) (lf 133057014022256) (lf 14429642887) (lf 14429642887)) (lf 102816283967642) (lf 56631493189671) (lf 3539279)) (node (lf 88859811084653856798556166) (lf 963880284776317062) (lf 139104396091597) (lf 3219847)) (node (lf 15906250925) (lf 16174948557) (lf 9298276040563618513076) (lf 16107044892))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 101717107957927) (lf 990912328639266970) (lf 3244331)) (node (lf 50031738724379) (lf 139100906021037) (lf 66527500755017) (lf 3318163)) (node (lf 7046766631) (lf 14564270217) (lf 62129454063665) (lf 286736)) (node (lf 11745419407) (lf 133605361361107) (lf 136904835801273) (lf 14630469667)))) (node (node (node (node (lf 1543626759) (lf 119858445107246) (lf 1543626759) (lf 1543626759)) (lf 63225610018867) (lf 14564368533) (lf 25636634718)) (node (node (lf 5570453523) (lf 15369715802) (lf 5570453523) (lf 5570453523)) (lf 8120639541) (lf 778331) (lf 3391803)) (node (lf 319523) (lf 1859779) (lf 58830516477995) (lf 3539307)) (node (lf 32438747488267) (lf 6241787981) (lf 134706483716307) (lf 11677319192))) (node (node (node (lf 13745036271623) (lf 126456051843126) (lf 13745036271623) (lf 13745036271623)) (lf 133602945163411) (lf 118761685827734) (lf 3482023)) (node (node (lf 1237015) (lf 16644874360) (lf 1237015) (lf 1237015)) (lf 1414163272303001626) (lf 1876069) (lf 3260741)) (node (lf 1876141) (lf 5839069255) (lf 62129722712109) (lf 3506547)) (node (lf 1417261) (lf 6375923727) (lf 68727597867061) (lf 1335324))) (node (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (lf 12685090997) (lf 16711885001) (lf 3522845)) (node (node (lf 31337759301653) (lf 138554706460786) (lf 31337759301653) (lf 31337759301653)) (lf 4094124061) (lf 1612345298024710182) (lf 3359063)) (node (lf 100616656707719) (lf 5436416071) (lf 8855504637150434525356) (lf 3441021)) (node (lf 1433647) (lf 50033618231379) (lf 2039929) (lf 11677319203))) (node (node (node (lf 3154239499) (lf 16241279043) (lf 3154239499) (lf 3154239499)) (lf 828762948696850582) (lf 1810525) (lf 3440943)) (node (lf 14698111123) (lf 138551150149804) (lf 108807456308923179341512744) (lf 3342691)) (node (lf 7046766601) (lf 7181393995) (lf 13577380161131920359472) (lf 12482723856)) (node (lf 3288719401) (lf 133605092909203) (lf 136904768684216) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dea471c3fb0871 0x1362472c211040a 0x136a473c311062e 0xcea474c11f024a) (w 0x8443ca48eb86de 0x23be472857e91db 0x1ab4478c7670e01 0x23d63a7867e91e7)) (q (w 0x1ada47bc7670d59 0x3b416846b78c86 0x23ee3a7874c91f3 0x84418548fd8d62) (w 0x24063b3867a91ff 0x187a481c4f10bcd 0x1d92482c6450eca 0x23c43a549078ece))) (q (q (w 0x1a763b3869c9213 0x137c485c63f0e0d 0x241e483874a921b 0x23dc33d490f8c3e) (w 0x244614582828cf7 0x1caa489c3a711d5 0x245e3b289158ece 0x152c33287490e45)) (q (w 0x193e37c864e8a97 0xb4a48cc14f03cd 0x1caa48dc0ed032e 0x814185491d9202) (w 0x24863b7861e923f 0x248e30f86430ee1 0x23ba492c2df0fad 0x6840f4492789e2)))) (q (q (q (w 0x4ac120801a9253 0x19843aa86869257 0x472117c12f045e 0xa5c137468781b2) (w 0x24be1708304925b 0x15ea498c2610bb9 0x10fa100c20109fa 0x1c02499c36906de)) (q (w 0x13ac21f4701922a 0x23e616c88f889d7 0x185249ac2590485 0x1ab249bc1d103a6) (w 0xc1c15e89398d3a 0x21943fa801a9277 0x24fe3228758927b 0x1b524a0c7330da5))) (q (q (w 0x250e34186d58df2 0x1aba4a2c63d0d29 0xc244a3c75b0eba 0x252e3b386ea9293) (w 0x1a7a320c6410d49 0x1904379494d8eba 0x21a43fc801a8c83 0x204c444801a8ff3)) (q (w 0x21343f4801a929f 0xc9c31c86c28fd3 0x1dac30f49518cd6 0x248e491869a92a7) (w 0x255624c84970675 0x255e24f84a11115 0x7ac4acc63f0d01 0xbe430a495b8d66))))) (q (q (q (q (w 0x4fc0a084cd099e 0x3fc081801a92bb 0xc6c18e847492bf 0x258e3b3869092c3) (w 0x1ab24b2c8fd0bd5 0x25a6139896792c6 0x184a4b5c21b057d 0x1b8a4b6c4cd099e)) (q (w 0x1d9c36f496f8e9e 0x25c632186e88dbf 0x1f9641a87e50035 0x1a044b9c7330ed9) (w 0x25d60f586818c3e 0x7ac342c6430d09 0x25bc36849778dd2 0x20dc14b889892f3))) (q (q (w 0x25f624a833a92f7 0x1a2a4bfc75d0eb5 0x8c633382310c66 0x18ce44787f50285) (w 0x1852345c6bb064d 0x50a3fac4cd099e 0x19aa409c8c31026 0x17f231cc12f0c72)) (q (w 0x133c2d4466b8b92 0xb4403182ce9303 0x261602f82d69307 0x10ea4c3c1050239) (w 0x4ac144498987fa 0x3f43fc498b824e 0x4724c6c1050202 0x2646080898f810a)))) (q (q (q (w 0x264e18c831d0881 0x1a4a2a5c54b025d 0x17242d44995929a 0x26663b386cc932f) (w 0x1b844cdc75d0dd9 0xcec1eb84aa933b 0x17fc2e9850b12aa 0x18a444c499f8bfa)) (q (w 0x268e2e485f89343 0x25c634d8971085d 0x269626e890b0dc9 0x228234ac8f50d29) (w 0x1f7247ac8c907ce 0x1d924d3c2e105be 0x26a630f830911ee 0xb7c3e949ab85e2))) (q (q (w 0xb7c42e49ad90ae 0xbc441749af8fb2 0xbc446a49b18f82 0x13c426e49b38faa) (w 0x1f8440d801a936b 0x264c4c5801a936f 0x132426785a69317 0xfd61fa843a9373)) (q (w 0x1dba4ddc12702d5 0x133c2fd49bd8df2 0x8ec14149bf8996 0x270e31f87309383) (w 0x1d2c38ac7670e29 0xb9c0d082c0938b 0xabc09c82ac938f 0xabe101830a855b)))))) (q (q (q (q (q (w 0x1874101895b0615 0x1cee3a7873a9393 0x1d9c39b46a18d42 0x84a4e6c6ad1397) (w 0x251c18349cf8312 0x274e0a789c893a3 0x1caa4eac7150eb1 0x1d7434949d79396)) (q (w 0x276e10d82ce93b3 0x24fc39b49dd832e 0x24fe3a585ee8e6f 0x1d34304863d0ebd) (w 0x96412f82d08ebf 0x278649c82be93bf 0x1d5431649e3860e 0x4bc003866113cb))) (q (q (w 0x27a60cd81a313cf 0x1ce24f5c5b50bd5 0x272c3a549ed8eba 0x27c60d081ec93df) (w 0x1c0e39c875d0e05 0xc2239cc29711a5 0xb844f9c1e90cf6 0x1a4fac61d0406)) (q (w 0x1cb2316c62f0c5a 0x16cc2cd462f92fe 0x27e63ae867c93ef 0xa5c3dc49fb8d3e) (w 0x24e416049fd852a 0x187417083071273 0x217c0d0882c93ff 0x280e14b88149403)))) (q (q (q (w 0x1a9a502c10508f1 0x2fc08e46438c86 0x28260a784de940f 0x12ee09684c90975) (w 0xc2a505c63f0d2d 0x13c42f74a0d852e 0x245648a86cc941f 0x184a31fc63f0d65)) (q (w 0xb7c4f14a118b62 0x18fc39849e38c3a 0x284e16c86168c7f 0x26541374a158b62) (w 0x286611489e2942f 0x25f250dc2971109 0x287623a897d8926 0x9c250fc41d0bb1))) (q (q (w 0x288e1838a2192ce 0x28962cb85391421 0x11e2513c47305a5 0x1ccc38d4a29820e) (w 0x184a516c6a31457 0x1c1a517c61904ca 0x9942ec4a0b9416 0xafa518c6190c26)) (q (w 0x28b41604a338452 0x1d7438b4a2d8a4a 0x101a51bc693146b 0x190c15e4a398832) (w 0x247648e81e89477 0x9ba4fcc9f90e2d 0x108430c4a3d829e 0xc6c18e847c947f))))) (q (q (q (q (w 0x1b663aa86d89483 0xc9c1f78a438d76 0x291e27784d8948b 0x23fa363c7550d8d) (w 0x80c3c848ff8c3a 0x77c1028a499052 0x29264728a489497 0x182a526c61d141d)) (q (w 0x1b7c3954a4f8a76 0x294617f82d08dbf 0x1c1429383b909bd 0x19fc31d863d0e2e) (w 0x12bc0d081ed0cfa 0x18ee1fd847c8773 0x1c1231ec53b0af9 0x123c19d47178e9e))) (q (q (w 0xdc01d844094a7 0x295e20d833a94ab 0x11e252cc36b0875 0x3fc08e4a5b8752) (w 0x86609e821894bb 0x297e22984570675 0x10fc1d383690675 0x117c19d4a618956)) (q (w 0x27664ec86ec94c7 0x166a532c1370561 0x27be2d985eb13de 0x176a533c4170675) (w 0x29a62fc85ff04c2 0x294a535c25b05f1 0x11342f54a6d891a 0x85c09b821494df)))) (q (q (q (w 0x85e0c482aa842b 0x9ca512ca250a41 0x17fa505c4dd1416 0xaaa538c28b09de) (w 0x64428a4a7384b2 0x149253ac5f90bfa 0x25640f44a779456 0x26ea351c6a314f3)) (q (w 0xa2453dc2830306 0x1e9c3ce801a94fb 0x29fe24f87f88f3b 0x182a540c49f113d) (w 0x9ca541c6450eb2 0x279435d46958d2a 0xfc4f2c327000e 0x3ac05b80b30082))) (q (q (w 0x15ac25c404181d2 0x89c4f340b78ada 0x9942ee4a85843a 0x127c4544a878c1e) (w 0x4c6098801a9513 0x29a2545c3d90675 0x20e2546c5f9099e 0x127c3d54a8f893e)) (q (w 0x2a4e25685a89523 0x223a54ac23d0511 0x128449e4a978942 0x2a6e11e82d69533) (w 0x18624a8c951025d 0x10743094a9d85b2 0x2a862508864953f 0x1e12551c4a11125))))))) (q (q (q (q (q (q (w 0x128440e4aa58942 0x2aa62508894954f 0x1f2a555c5c90c25 0x20aa556c88b01ee) (w 0x9cc11488c9029e 0x1ab4322869104e2 0x2a9a322c61d0616 0x207a348caa50406)) (q (w 0x1ec2557c81d093a 0x99417f4ab1829e 0x132425c4ab38c1e 0x18ec05480dc8973) (w 0xdac1ab4ab588fa 0x2ade1fd843a86af 0x11ea55cc00b0111 0x2af624a8abb8712))) (q (q (w 0x11e455fc4210b4d 0x27841844ac187ee 0x2b0e248861693c3 0x2b16287845b0bf1) (w 0x2b1e2fc81910bf9 0xc2a52cca590881 0x4ba4b3c27112ce 0x296c23e42318462)) (q (w 0x2b2611e85ae94b7 0x241e30f89070bd5 0x266c3b44acb8b66 0x2b3e30f8469159b) (w 0x2b461be838113c9 0xe4a569c4590875 0x2b5623c847500ca 0x2b5e31282f1060d)))) (q (q (q (w 0x2b6612e85a30bb1 0x25963148965060d 0xb422b0c3b10ac1 0x18ac30f4adb820a) (w 0x149c15d859c95bb 0x11a454186ea8577 0x2b7e29d85209507 0x2b861f483df13c9)) (q (w 0x2a2a531c45d14c5 0x1ccc3784a8b87ae 0x149c234871b8e36 0x9941674ae386fe) (w 0xfc41c84ae584ba 0x1cfa573c31b0676 0x2ba637985970df2 0x9c2575c23d0b51))) (q (q (w 0x1db430f49239246 0x2bbe369873315db 0xb4a578c2d1102d 0x153c4174af385b2) (w 0x2bd631386211052 0x26ea57bc1b71535 0x26f43734af98302 0x1da430f4afb8c3e)) (q (w 0x1d6c3ae876895fb 0x2bfe302875b8c3e 0x181a361c6c3064d 0x25cc3834b018eb2) (w 0x13c44b9c4d90c3e 0x24242f74b039052 0x209441484f109b2 0x2c1e2c585f8960b))))) (q (q (q (q (w 0x1362584c5290b4d 0x1b9a380c5790e02 0xf6c2554b0b8df2 0x1f02587c563161b) (w 0x10845874b11890e 0x2c24589c335083a 0x2c5e1e583c0962b 0x187c16186430ee1)) (q (w 0x2c6e1ac84389633 0x257e3f0881b12bd 0x1a6a58ec6b715ad 0xb9c3e0469b8d72) (w 0x10e401c843a963f 0x2c8e226879e9643 0x2c6a592c2e7057d 0xaa42ff4b1b9642))) (q (q (w 0x2ca622c8a74964f 0x1812595c4590955 0x1d943b387591622 0x20bc31185b10c3e) (w 0x15444148b09093e 0x208c40d833b0aa6 0x240a584c539162a 0xdc4dd4b2d921e)) (q (w 0x2cc61408283165f 0xa041418139165d 0x2c2423a881e965f 0x2c5419d83b10756) (w 0x29d2584c8231036 0xd142154b158832 0xec41d784aa9667 0xfcc22c833b166b)))) (q (q (q (w 0x1dbc311861e966f 0x1b9e21586e70df2 0x1b9a3b7c3dd103a 0xebc41784ab0886) (w 0x20741ee85530762 0x298c58a46e7954e 0xd143734b158676 0x2cdc4148b15103a)) (q (w 0x2094411881b1612 0x105c58384aa8dcf 0x154419d8a630832 0x2c2440d88230dce) (w 0x1d3c3b58adc8aa3 0x205414d85ef0e9a 0x1d361ea877a8dcf 0x1d943b3872b0af2))) (q (q (w 0xfec40f849f0c3e 0x12ac230882d09e2 0x20b457a8b090a72 0x2b761d783b1066a) (w 0x1aea48bc9170c3d 0x1aee19386fb0eaa 0x20942a88add1051 0x105420b84aa95bb)) (q (w 0x2b74411881b0676 0x112435d4b399612 0x1c04215837d096a 0x1b9436683450782) (w 0x1cc439587330ece 0x207459c83cb0af2 0xfdc1f9881f155e 0x13c456e833b0816)))))) (q (q (q (q (q (w 0x20843ef88191052 0x146c2c7881b1046 0x2bd458483dd0a72 0x158c4128551105a) (w 0x154627884d886fb 0xc9a35dc0a90505 0x1d7457e46bd8d7a 0x1b36160869f8d3e)) (q (w 0xdf2380c26505a1 0x14142fc437d8ad2 0x2b7620c85f88e63 0x206c57ac4591635) (w 0x20bc4aa8aaa9613 0x2ce640d88230c46 0x2cee1c4848f08e9 0x12645554b3d903e))) (q (q (w 0x61c28a4b3f905e 0x23ba5a1c5ff1683 0xf7c00f8ad109e6 0x1cac215842f07d2) (w 0x1d3c37187650ece 0x1b4c1e383c10ed6 0x1b4e1a2876d0e66 0x29d4371c5b10c11)) (q (w 0x1d3436984431362 0x208c41087df1032 0x1d943b387590c02 0x20a459c88250c3e) (w 0x16aa369cb1106fa 0x1b4a3a6c5cd046e 0x2cf4584881d154e 0x2cfc411881b0676)))) (q (q (q (w 0xdf4411881b0676 0x1b0636083268da7 0x169a3b6c2a50f3d 0x240c26c85b1095a) (w 0x1d9c3a7874b0e0a 0x13c431387650ed6 0x16bc12e85dc8e0b 0xa94582476b8b4e)) (q (w 0x12b4414882d0c4e 0x2c1641186010ed6 0xcf422080d90dcd 0x13c4313849f160a) (w 0x2cf44128829105a 0xcec58d84430f3e 0x1b9e36988231036 0x189c24e834512e5))) (q (q (w 0x2094414882d09e2 0x1b4c300876b095a 0x2cf4373881d1046 0x1b9e411881b0676) (w 0x127c221890f0bcd 0x255430985b11636 0x189c411881b06fa 0x20a4369882d09e2)) (q (w 0x25ce373882f104a 0x187a50ec3891439 0x20b431387058e0a 0xd1440e882d1646) (w 0x207c4b9881d155e 0x2094373882f143a 0x1b4c411881b0676 0x5dc28146d39052))))) (q (q (q (q (w 0x1b4a373c4d909be 0x290c19346d38ac6 0x287637c86f292e7 0x298c521c56314e9) (w 0x172c19a881b1046 0x42423e4b058da6 0x1bae47b86ea9613 0x23de4128b2d1051)) (q (w 0x23da59ec81b1635 0xcd41ed4b3f9646 0x1b4a5a3c4ab168b 0x114c3694b139626) (w 0x20a41a287049693 0x207422188250ac6 0x1c16582882d1692 0x209440e83451605))) (q (q (w 0x184a5a4c82d1607 0x12b45a44b4b892e 0x206c58d85630b4e 0x1c163828b13160a) (w 0x2c6a589c4930c25 0x206c5538b4988a6 0xafa382c6d30e0a 0x1544414469f8d3e)) (q (w 0x173c5a54b4d904a 0x2d46310882f169f 0x1b4c582882d0e0a 0x2b3423546d386fa) (w 0x2b3607b87058c3e 0xf02582c9550c25 0x15a43694b53868a 0x105420b8b0e8da7)))) (q (q (q (w 0x2c0a5aac6d3066a 0x2c0e40f849f0ac6 0x1bce37989bd0c3d 0x127c4dec0ed0e09) (w 0x2b3440b4b57903e 0x127c3e08b5705ae 0x123c23f83dd103e 0x20bc3118b550676)) (q (w 0x206c1be859f160a 0x14cc2b188291046 0x10fa5abc6d30b4a 0x1cac4934b5981ae) (w 0xf2c30f87650ece 0x127c31189278956 0xa6c141881496b7 0x1d9c3a585ef0516))) (q (q (w 0x10d43cf861f0eca 0x127c5818b5b0886 0x188c2d284ad103e 0x1b4c2cf8b05105e) (w 0x158c41484f106fa 0x2d5c411881b104a 0x1b94591842a9607 0xd145a687070e66)) (q (w 0x2c0c1fd881d154e 0x1b4c256882507ba 0x1dbc41447078ac6 0x20741a28aa70ac6) (w 0x20b453a8b290886 0x167c582882f0e0e 0x1b4c1be881b1046 0x5aa383c563104a)))))))) (q (q (q (q (q (q (q (w 0x5ae14182890306 0x2b43b7c0890239 0x2c00880a91607 0x1b4c40d8b55080a) (w 0x2d3615289649647 0x26c411e8a03060d 0x1bb423580f7102e 0x1da43b3875d0d5a)) (q (w 0x1f0423f861f0eca 0x2ca441686ed8932 0xfcc19d83dd0b46 0x1da640f88231036) (w 0x1d645aac9b10c11 0x2d5e41787650ece 0x10fc144803b02d5 0x11fc5ab861e82d7))) (q (q (w 0x206c1f9833b0932 0x1da42d485b11046 0x158c40f849f1646 0x249a3b4c7070da6) (w 0xa942f74927893e 0x187c3b287670e96 0x13c449384430f3e 0x20942d18b29105a)) (q (w 0x208c40f849f1052 0x2d6e01d828896af 0xc2a5aec33d078d 0x23943cf8b5f852a) (w 0x1f840b58b61902a 0x5ae3b287670d5a 0x1ab40b580d916c1 0x20a430f87650ece)))) (q (q (q (w 0x5ae40f849f0ac6 0x110c22c88f71059 0x2d5c2d485b102d6 0x207c24f8b230ed2) (w 0x5ae38385630da6 0x86c1658b19102d 0x205a3b2c0ed032e 0x1a9c08289b10582)) (q (w 0x1dc441686b90b92 0x16c4076861f167e 0x11ec3b285a9032e 0xcec1c4848f0a6e) (w 0xfec1fb881d154e 0xdf440d882302d6 0x5ae38385630da6 0x5ac59c86271059))) (q (q (w 0x5ae1be85631052 0x12e21bec31f0975 0x4ac12344b9825a 0x5a60938168848f) (w 0x1762202c31d0809 0x133c2ed44bb899e 0x12f609684bc8bb3 0xd521adc31906b5)) (q (w 0x4ac12243558632 0x102618e8408848b 0x6f20dcc1290371 0x4a40dd41bd8252) (w 0xe4618d83908377 0x101a201c31d0805 0x49c0b64407863a 0xd6618c835882db))))) (q (q (q (q (w 0x90a2ebc4cf0bad 0x133c49842438256 0x177626785dc8bb7 0xe4a2afc4cd0abd) (w 0xc6c1c743938636 0xe5618d8394871f 0x144a353c31b1225 0x132c28845138996)) (q (w 0x145626585148a23 0x157228cc4cb0a31 0x132c28b455d899a 0x1c1e09589348a2f) (w 0x287a3b2c31d1471 0x4b405b4767899e 0xd5e18c8356816f 0x2a1a3b4c4cf15b1))) (q (q (w 0x4840d447e18842 0x240e31389028353 0x171227fc4c309fd 0xc441a545c5898e) (w 0xe1e18983868697 0x14020d5c1210355 0x130c28145018986 0x171e26385c68a07)) (q (w 0x8b22e1c4c70b85 0x47c0aa422d8246 0x1536262854c82ab 0xfba2a4c4c50a91) (w 0x4840d343ef862a 0x56608f8158834f 0x12ca0abc11f02ad 0x49425844b3824a)))) (q (q (q (w 0x12d609284b48963 0x8ba100c6270401 0x4844f4422f8246 0x24c61898ad09227) (w 0x267a49ac31515c1 0x18944d5499f937e 0x18d631a80069357 0x1a31bc637000d)) (q (w 0x194c05040078c62 0x18c6330812e8143 0x4ba329c663025d 0x199c09746618cca) (w 0x4be334812e8cc7 0x95a332c68d04ad 0x1afc19342578d1e 0x187e3b8861e864f))) (q (q (w 0x199232ec75d0cb9 0x1d3c32a46658eba 0x95e3a782568cab 0x195a326c7330c99) (w 0x1ae432846578df2 0x196635c86588ca3 0x28232fc6b90cbd 0x1d5437d40a18d72)) (q (w 0x19a63aa866c8ccf 0x1a22336c7550ce5 0x1d5c33a46738eae 0x194e3ab86528ceb) (w 0x1c3a323c7490c8d 0x1d2400346898e92 0x19863a48660800f 0x198a346c7490d79)))))) (q (q (q (q (q (w 0x1ca419346638e52 0x192637b8648864f 0x18d2347c6f70d95 0x1bdc36046358dee) (w 0x18de35586368d73 0x6a093c1270035 0x4b400d4135826a 0x4a6094801a825b)) (q (w 0x6a095c12b0035 0x1fbc00d41338266 0x1af63ff801a8d57 0x6a35fc80b0035) (w 0x1efc00d46c1900e 0x1bde407801a8d97 0x6a37cc8030035 0x340a1401b8ef2))) (q (q (w 0x4e0098142801b 0x50a00bc0170285 0xc5c25941438fe2 0x12c618b84b08967) (w 0x12ca25ac3170969 0x130425844b38982 0x12d626084b48963 0x12f237dc31f0971)) (q (w 0x132405b44bd8992 0x1c3e20c8768816f 0x4b2394c4cf0fc1 0xc3c355412d863e) (w 0x50e43881428d57 0x1afa35ec8750d79 0x21f436046bf9102 0x1b2e3e486ca8d83)))) (q (q (q (w 0x1be237bc8850ded 0x1e0c00d46f990f2 0x1cce312892e8037 0x5aa3a4c2851029) (w 0xdfc5a9416b8ad2 0x1d5657689410e9f 0x209c40f881d155e 0x2c6c31088250796)) (q (w 0x1084255882f105a 0x169c20e85cf0b96 0x1d5e0b5881b0972 0x14e429d8b05105d) (w 0x208c40d84f10af2 0x209a3aec16b104e 0xfcc40e816b0eaa 0x209440d88230676))) (q (q (w 0x189c2c088288ed3 0x16142fc477196a2 0x1dc44168b150ef3 0x2abc25583cb0ed2) (w 0x105c1f984150832 0x206c411833b0eae 0x266c3674757903e 0x1dc61e5874e8ed3)) (q (w 0x169a3c1c0f71649 0x1efe0b5881b0972 0x1d5c1fb848d15a9 0x5ac40d88230676) (w 0x1f8605785a88eaf 0x1fbe009800d0255 0x1f862d387e10809 0xf2c1eb875d1051))))) (q (q (q (q (w 0x1fc624f881e8ebb 0x270c3ae86ed0955 0x1bb61ee849f15da 0x2b5c1838a13105d) (w 0x187c35b8a030f82 0x1ffe1bf846e8ebb 0xa94401c2df060d 0x1d7411e88170f82)) (q (w 0x1e7c24f861f0d6e 0x12e42d486ed094a 0x207c3ab816b1036 0x1f02376c7bf104a) (w 0x1d7623f846b01ee 0x1f02376c6ed1059 0x201e57e894d0f06 0x11fc405c37f159d))) (q (q (w 0xf7424f83d70956 0x209c3ab882314ea 0x29f440a480f82d6 0x2484585842d0192) (w 0x1e7c00580a9015e 0x116440e8aaf080a 0x1efc1ee880f0886 0x207c3ab83350dda)) (q (w 0x20a42ab8b048ddb 0x188431387bf905e 0x20ba407c8231036 0x2cdc582892f8c4a) (w 0x208c40d80af080a 0x16a4407882d066a 0x5ac40d84b90b4e 0x20a2376c7570dda)))) (q (q (q (w 0x126425583d7124e 0x20b419a88230ed6 0xd8e1b18950901f 0x209440d84b9101d) (w 0x15ba407c16b0eae 0x127c47b492787ae 0xa9418548f787ae 0x27a635b879f11ca)) (q (w 0x209441489030ea6 0x7ec1844a1f8886 0x179c2778a398b1a 0x187c48286b70e96) (w 0x155c30c82d9093e 0x1dac24c88f7143e 0xcd440d84b91046 0x20b42d8816b0eae))) (q (q (w 0x207c376880f0886 0x13dc27c8950901f 0x241459e8aae89ef 0xbc430448f78eb2) (w 0x16c423f87c111ee 0x1bb440785c9105e 0x127c3aa881c91ef 0x23dc25583cb1636)) (q (w 0x206c413881f104a 0x150c290475582d6 0x1ae449a812f070a 0xa3c0a984d70686) (w 0x9d421783df02e6 0x2054064842d1246 0x28d4585869b047a 0x2bf4490861f102e))))))) (q (q (q (q (q (q (w 0x2074557879f100e 0x86c3aa844308b2 0x1f7c40c88210b5e 0xe5c412881b0972) (w 0x5ac413881f0eae 0x1bb440785c9105e 0x1d6424f8904851f 0x11fc3e082e70c12)) (q (w 0xa0406a8af88687 0x2c7c30443858506 0x18c0dd475588fe 0xb44167813d100f) (w 0x203e4aa87290bba 0x23de00580a914f9 0x6ea50fc1d105fd 0xb5c543c2d103a2))) (q (q (w 0x2b4600880ad159f 0x203a56cc9050d59 0x205a407c81b1046 0x2554417880f0686) (w 0x207c19a88231036 0xd0e2d185b102d6 0xd0c407c9270955 0x1d5c376828f02d6)) (q (w 0x182447c846a8687 0x241457e87591336 0x11fc41783dd103e 0x249e35b830891f3) (w 0x23e640f849f11f1 0x1d644a5849f0eb9 0x207c47c88170eaa 0x15f23aac82f07ba)))) (q (q (q (w 0x18fc2be475d922e 0x17243aa880e91f3 0x16c40b587570686 0xd0e376828f0b46) (w 0xa2c50184350505 0x24143a585eb08c2 0xcd424f882d0886 0x168c2d8881f0eae)) (q (w 0x1d561a186ed051e 0x10b406488f71029 0x10143cf89211616 0x1d5422c881d155e) (w 0xf742d183430886 0x1bb43ab8335051e 0xd0e314882c851f 0xd0c3aac5c9125d))) (q (q (w 0x1e7a147c6ed051e 0x1dac30c82d9169a 0x169c2d88823105a 0x205c17082be8ddb) (w 0x2a9c57e894d020a 0x1bb42e48b2b105e 0xeac1d384ab0886 0x16bc23a80ed0436)) (q (w 0x206c25c8a5b0b4e 0x11ea376c48f066a 0x2b860828a038716 0x203a57cc4610955) (w 0x2bec599480f891e 0x20744078443154e 0x209437683dd07f6 0xa3e3ab828f02d6))))) (q (q (q (q (w 0x18943df46ed8686 0x1d54411881b0c56 0xa3e3ab828f0dda 0x9c2376c771104d) (w 0x25e41e447558d36 0x1efe20b8abe8eaf 0x203e2d484190b5d 0x20a255fc99d08dd)) (q (w 0x2c7e56f8b158aca 0x20bc1bf8aed1456 0x127c413881f095a 0x123424b87bf103e) (w 0x2c9607c81a69647 0x14e45a58b1f105d 0x12b45768a2b0a42 0x15945a34b1f86fe))) (q (q (w 0x2c7c59bc41d051e 0x2c8c4138ad5103e 0xa3c40d88230676 0x28ac5764b1f82d6) (w 0x2ce6413882915be 0x2c7c2d38b23166d 0x206c411833b051e 0x15941ed4b1f82d6)) (q (w 0x18b259ec28f166f 0x1ae43458679164a 0xd1c19f81c50746 0x149c234846f009e) (w 0x28741e283c10a42 0x2bb449089411456 0xdfc3ef88191042 0x105459e84aa964b)))) (q (q (q (w 0x208c19d8b23163e 0x2c7e0b5828f1036 0x2cf630b81db0abd 0x3c43e04b3f9696) (w 0x1bf41a3804d0c6a 0x12cc1e283c108de 0x24845928941143a 0xdfc3ef881915da)) (q (w 0xfcc56a881e964b 0x2c7c40d8aa7093e 0xcec147816b1646 0x18e258fc81b1046) (w 0x172c39842ef85de 0x354067812c9647 0x2d4648b8578968f 0xf545a9c9c30af9))) (q (q (w 0x182c3bd88e50ec2 0x14ec58886011362 0x209c14785651052 0x2a4202476182d6) (w 0x3540b3828696af 0x2bbe57783c496c3 0xf5447cc8f90611 0x2d9656c830a96c7)) (q (w 0x2d9e18588fd0bdd 0x4c00b800d136d 0x2dae1ee85aa96d3 0x2c9423484830f81) (w 0x8c03c833f126a 0x266c36a83c50782 0x1dec57e892106fe 0x1f7c41084ab0796)))))) (q (q (q (q (q (w 0x118424c8827072e 0xcd414784d10b1e 0x20bc40e8b1f02d6 0xf542be416b8ec2) (w 0x1dec4728b62964b 0x14e42ab82d91052 0x5ac2e48aab0c2e 0x2c7c3b0882f0932)) (q (w 0x2d8e06c843e82d7 0x2db616c88e51351 0x20a25b7c00b0215 0x23945b24b6d96da) (w 0x20b4152882916e3 0xa3c2b28b738f3e 0x2aac1d78b2a96eb 0x20bc24c816b16ea))) (q (q (w 0x25420b5cb1f0ec2 0x86c5494761833a 0x2dde379846c9527 0x2de611f80cf0505) (w 0x1d72488c21b1221 0x29244d4475d8a76 0x2df619a846096f7 0x18642d882d912c9)) (q (w 0xa9456b87c096ff 0x2e0e4d88b7a9703 0x2a6a5c2c3dd08f1 0x2e0a543c23d150e) (w 0xe9c23a4b878aca 0x155c5b686169713 0x2dd45c38aab0b92 0xa3c0b5881f091e)))) (q (q (q (w 0xd4c220416b963e 0x3fc4db80d716db 0xfec52d84750716 0x5ac3f8848f154e) (w 0x2c8a0b5c28f163e 0x18ac0b54b1f88ba 0x1b420b5c28f162a 0xf1a58ac5970e76)) (q (w 0x24c25bac07b0692 0x158c3764b8787da 0x209440d8b1b103a 0x1adc18346ed893e) (w 0x1db63b683069717 0x1db25c6c75b0c11 0x26c430487630d6e 0x20b423f882f0b66))) (q (q (w 0xcec24b816b1056 0x29d23b6c81b1046 0x208c19d84210836 0x2a0a5c7c76d1036) (w 0x209c541c53b06fe 0x10e25c8c9b10ad2 0x2e425c9c81d09ca 0x17e45c9882f07ce)) (q (w 0x125c20d847f171e 0x123440f8421082e 0x20ac40d88230676 0x1fc4414876d02d6) (w 0x206c411833b091a 0x11a450e8708971f 0x2e461bf834509b2 0xf9c2b18827095e))))) (q (q (q (q (w 0x2e4c57a881c9727 0x5ac41585f909de 0x123440f841708fe 0x106c5c78731104a) (w 0x206c411833b0842 0x2b641834b938eda 0x2e4c57a8aae972b 0x106c3b68b8f0e62)) (q (w 0xcec2468421082e 0xf223b6c81b1046 0x1db45864aaf9282 0xbc44a48608971f) (w 0x2b2a5c9c5b3090e 0x1d7c2f54b97854a 0x1d7e2d9848705e2 0x15a447d8a0f1049))) (q (q (w 0x76c186855f0d62 0x20bc30b861305b2 0x1f0415288e50ebe 0xb645ca4b999052) (w 0x1e7a5cec6171737 0x2e3c221841d1732 0x1db440d88230676 0x2e660b5882b105a)) (q (w 0x1c425cfc5b10b2d 0x27b42cb4ba18d72 0x2e765ce882e9747 0x1134152875f0f81) (w 0x25e4215475f8f3e 0x209c41283450ee2 0x113425585630aca 0x1c923b8c3e70f3e)))) (q (q (q (w 0x2c6a2a4c5490d72 0xf7440d87258aca 0x20ac3b68771103a 0x18044d8477182d6) (w 0x165c2578826974b 0x185c30c85b10a9e 0xc1c16c8ba5105e 0x241457e86ad13da)) (q (w 0x2e942b28824974b 0x1db43b8879f054a 0x1b923b8c16b1056 0x12bc21585211456) (w 0x2e961f3837f068a 0x153c4138565104a 0x1d7c41786130a72 0x110c0b5882b0eda))) (q (q (w 0x1dc4229881d083a 0x1d7e40d88230676 0x1dc61528b971739 0x1d7e416875f1731) (w 0x2b7a5cbc5691049 0x16cc2578903138a 0x2e661f88b1a938b 0x2e025cec10508f5)) (q (w 0x2944db4b8195b2 0x11e4032843b1642 0x2ea61f88ba788ea 0x2eae3cf844d1699) (w 0x2eb630085b31362 0x184c16c85b11755 0x2eb4417854f0c32 0x5ac415881b15aa))))))))) (q (q (q (q (q (q (q (q (w 0x11343b84bab8eda 0xcec5d584190f3e 0x5ac415881b1046 0x2ea440e4bab8eda) (w 0x208c19d8b8f1756 0x207c416876d1036 0x2e6c5614b8f8ebe 0x1e7c1528b81105e)) (q (w 0x1d7c40f8b8f083a 0x20b440d88230676 0x1fc45d48aa68ebf 0x2e042298aa69703) (w 0x206c411833b0ebe 0x30c498475f8eda 0x2e3e2d9882e9703 0x2e6e2a3854512a1))) (q (q (w 0x2ea615282e112c9 0xcec22e876d161d 0x2eae3af881b1046 0x207436783e71745) (w 0x16c420c8af50dda 0x161441285f9095e 0x20ac25583db0aca 0x208c19d845d02d6)) (q (w 0x207c3af876d1036 0x2b72376cbab104e 0xf6c56a8bab8b0a 0x1bb422e84ab161e) (w 0x208c19d875f0eda 0x2cf430946ed9036 0x11ea3b6c5d30ebf 0x184a587c37b01da)))) (q (q (q (w 0xdec23a4b3d8ba6 0x16c42fe4bad87ba 0x15fa5d7c6090516 0x2ece1858bb18c7e) (w 0x23da5d8cbb10611 0x25fc5aa48f7815e 0x99425d4b5595fa 0x3b410d82d0976b)) (q (w 0x2ee639d86ee976f 0x1102574cae908d1 0x2ed430c4bbb806a 0x208c5b44bb58c26) (w 0x2ef635b86d696d3 0x2a7a5dfc6390e4d 0x3dc5784a9f8836 0x2a7c5da4bc181da))) (q (q (w 0xcf41ee8438953f 0x10e405484089787 0x7c1e44bc5887e 0x169a5e3c347085e) (w 0x16a25e4c5cf07e6 0x27c1f74bcb8ba2 0xe1a5e6c5990b2e 0x2f3e1e383c100a2)) (q (w 0x10fa5b6c0db16d9 0xe6c2904bd1867a 0xfec5d34bd38746 0x1a263448722974f) (w 0x1c4a03cc0790c6d 0xd3421c4bd58c72 0x25ce4b98bcc97af 0x2f6616b82f70375))))) (q (q (q (q (w 0x2f6e30b85a305a1 0x2cbe2ee85db165d 0x10fa5eec2650bb9 0x96c1224bdf86a6) (w 0xb5c5f1c2d317c3 0x2f9e1a7833a97cb 0x9c25f4c21b04e1 0x86c11e88150536)) (q (w 0x2fb6356830a97d7 0x2fbe23d80ad080d 0xcd424783891676 0x16ac076896a97e3) (w 0xa8c399496b88f2 0xb844d44bf3841e 0xa944d8830697eb 0x187c35b882d0f3e))) (q (q (w 0x2b460578ad097ef 0x83c1824bf9880e 0x16fc2de8b9b0546 0x15e25fdc60b0c12) (w 0x1bb25fec3cd0a8a 0x2ffe25583d907ae 0x300619883691789 0x300e198834d1789)) (q (w 0x301619783310935 0x166a603cbff1705 0x155c5184c0987ba 0x270c472857c9817) (w 0xe4c23d4c0d95da 0x101c00880ad181f 0x16c44834c1195aa 0x110c3cf8771054a)))) (q (q (q (w 0x187a3b8c82d17fe 0x20ac3b8882913d2 0x2bcc1834771905a 0x1e7c29382a5032e) (w 0x3dc4128817095e 0x20742368c0301da 0xf9c50e8a350d6e 0x202c4908afd0c3e)) (q (w 0x255423f882d06fe 0x1f04252881b1046 0x2fdc3b88491103e 0x158c5b947719056) (w 0xa023b8c771104e 0x285418349e9847a 0x1adc1528a15920e 0x2fdc4168af38c3e))) (q (q (w 0x2dce5ff879f0886 0x239429c8a9d0611 0x1adc5fb83cb181a 0x12ac5b988290c3e) (w 0x110c579879e953b 0x2a765fb882d153a 0x1d0c40583df0b89 0x9542b18663104e)) (q (w 0xc1c0bd8a490412 0xa9448385ef0616 0x20843cf877b089a 0x11fc2c786010fbe) (w 0x187c35b895311f6 0x124440f8771105a 0x2faa1efcbf7153a 0xf7421d85af017e)))))) (q (q (q (q (q (w 0x158c41384b91016 0x292416f88170aca 0x1e7c152830b060e 0x129423f882d1036) (w 0x2074248881f0f82 0x1adc4a9894507be 0x2fdc3b88a9d0c3e 0x198433b81a887bf)) (q (w 0x1dc606b8bde8973 0x2b9c4db834f16b1 0xdb453449b7871a 0x2f3c363868a953b) (w 0x2b9e1a7843e8d8f 0x11ec55e83fd136d 0x184a4dbc82308f2 0xdec5124af38aae))) (q (q (w 0x289623c847b07ba 0xa241438259048d 0x2dce06a816716b3 0x2d725f5c4430bf9) (w 0x2d7608e843f00ee 0xcea5fbc28b0bf5 0x6e222ac45b08aa 0x36c5ef41b980c6)) (q (w 0x30562108a689827 0x23aa60bc5050e62 0x29a2475c41b075a 0x11d260cc3310a16) (w 0xb841834bef97de 0x307617083089837 0xdc0c1827b02d1 0x17ea0b4c43f09da)))) (q (q (q (w 0x186260fc5d5054e 0x185a610c55505ee 0x14da611c5d505ea 0x2af42a986190592) (w 0x2ac1224c258712 0xdf2613c2cf05a6 0x23944d54c298ad2 0xdc453448e58f82)) (q (w 0xdec5f74c2b8662 0xd1437683c10662 0x20a2616c81d17e2 0x20bc4118c1911ca) (w 0x207c603848f0dda 0x19b40d348e587be 0xdf429b4c078c62 0x45417c8bdf03a2))) (q (q (w 0xe245f8810512be 0x2af430986190baa 0x239424883df0aa6 0x30b45cb4c2f903e) (w 0x12ac1e589210daa 0x30b640f88e50922 0x30b44998115136d 0x12442558c2f0dda)) (q (w 0x15ba4dbc81f11ca 0x2fbc08a895f17be 0x12ac19a83a708f6 0x207c472849117fe) (w 0x1cec2cb495f936e 0x20942578bdf92a6 0x17e42ff85b102d2 0xdc41b483dd1822))))) (q (q (q (q (w 0x257c3768ad50662 0x12ac4db8827097a 0x20ac40d88e50922 0x291a472c81f07be) (w 0x20942c68345095e 0x2e0c4d5856503f6 0x209c4a987170f82 0xf7452d495f905e)) (q (w 0x1a9c1d5895e936f 0x2fc4247845d17de 0x207c40d882314c6 0xf7c4728459103a) (w 0x28e45bd495f9056 0x184c30c85f105b2 0x257c5f786a70756 0x116424789050d5a))) (q (q (w 0x207c4728a6308ba 0x1a9e1ef88231036 0x17f2472c23b0511 0x9942ec495f854e) (w 0x2dee2848b269473 0x1bb25c1c1cf0425 0x1e7a616c331066a 0x20841e886c3088e)) (q (w 0x1dc08e4c2f9032 0x2fc0768c2f078e 0x137404a80250c6e 0x20941a2842b0862) (w 0x11ac23480550ad2 0x287438b8bfd1622 0x254c39586d51616 0x20a427789051242)))) (q (q (q (w 0x2064411856314d2 0x20bc61683df0fbe 0x156353882b07ce 0x2561d383a91655) (w 0x2ff628a81390bb1 0xdb42b185691652 0x15440e8a69178a 0xf7c35384631046)) (q (w 0x32440a4055985a 0x17f41538c2f8f3e 0x143c5b44c318baa 0x30ce2a985550dda) (w 0x166c10d826d0e91 0x51405f85b10be6 0x1d261bd853684db 0x11fc5b48469126e))) (q (q (w 0x30cc1368613158e 0x13bc26e83e71862 0x30be1548c2e84db 0x14dc07b837b08dd) (w 0x30840e887c1102e 0x1f02619c5550c32 0x11fc307846b1782 0x86c6178b691866)) (q (w 0x17e42ff85b10b36 0x10c413683e71862 0x2c2c50e87170e76 0xdf41a2892112a6) (w 0x1a9c1f38569104a 0x9b602a83df1056 0x241439582110afd 0x20a459583cb0ef6))))))) (q (q (q (q (q (q (w 0x13bc1b6856312aa 0x2f1402a88231036 0x207461686a708c6 0x2dc202ac3df04da) (w 0x20a41ef85ff0516 0x181202ac0550ac6 0x1d64588880b0b22 0xdfc41589051672)) (q (w 0x209c414853b0d4e 0x208c534850500aa 0x9b64178c2d07be 0xcf41a28bc51039) (w 0x13642778a8c8b23 0x12bc4a987170b22 0x20ac231826d104a 0xf7c3538055104e))) (q (q (w 0xf2c255426d985a 0x9b44aa88ef0ef7 0x2414395881b1046 0x13bc28285071052) (w 0xadc57848ef87be 0x3b410d830705b2 0x16c41f3846f0b36 0x1ab42ff828b0bf2)) (q (w 0x254c39d8a1d120a 0xdfc477882b1242 0xf7c02a88270d4e 0xcf458b8b2a856f) (w 0x2074601816912aa 0x208c49086d5056e 0xdfc40d84bd08c6 0x9b43538055104e)))) (q (q (q (w 0x5a61ef88ef0bfe 0x71437386890a99 0x149c1b283a10ae6 0x28d41e084d90a42) (w 0x254c57e86d50e2e 0x209425785911242 0x30b4136860102d2 0x208402a882706fe)) (q (w 0x1a9c23183df0bbe 0xf8c5c340559056 0x9b601c835682d3 0x2bec15bc3e71665) (w 0x116440e8b970ae7 0x20ac35380550886 0x120c4f2459187be 0xcfc3e0868981ea))) (q (q (w 0x10b4215846f0186 0x1b545858a1d178e 0x209c1bf880b1242 0x20743cf83e70b22) (w 0x110c5318459072e 0x206c41586a700aa 0x1f7c40c88211046 0xdb421c405587be)) (q (w 0x17344af45918da6 0x1b4e4e886088d4f 0x23be11e81b1059d 0x11d24afc1db0c2d) (w 0x2aaa578c3b10756 0x2bc422a4afb892a 0xeb419d4b1787f6 0x2ce611e82d09667))))) (q (q (q (q (w 0x2da62e682390b55 0x2bee22a8b1715f5 0x185258bc345172d 0x1ab456b4b718ab2) (w 0xa2c41787c1120a 0x1540b5845f0bfa 0x16c45aa4b8787be 0x2cc25aac82f170e)) (q (w 0x2c4440f4b87847a 0x2ffa588cb55105e 0x1f025cbc16b08be 0x1b541d186c70912) (w 0x20644108921181a 0xf2c231882f06ba 0x20742558b170a36 0x2e5c4148b11174e))) (q (q (w 0x5ac22f8b5508fe 0x3032363c3df00aa 0xf2c36388270a76 0x11fc5cb88290956) (w 0x5ac22f882f16aa 0x2d8a363c3df00aa 0x1724588c5f906da 0x1540b5845f0d8e)) (q (w 0x14cc16b4b1787be 0x16a407680f7102e 0x248c50e821b08d6 0x2fc58b88151242) (w 0xdb42c8843f07ba 0x207c3e085fd0516 0x17e41b884ab0922 0x1540b5845f0b92)))) (q (q (q (w 0x18c22c8c6c707be 0xba40b884b50cce 0xc2c26e84d905da 0x254c3568717060e) (w 0x164440e8345120a 0x13bc2c787df1042 0x141c41285fd0516 0x117c2e485f90f82)) (q (w 0x1b1c1ef805502d6 0x141c285856f0a36 0x117c36385c90bf2 0x11fc1ef805502d6) (w 0x17242fc83710956 0x1540b5845f0d8e 0x174c53a405587be 0x106419d43df8662))) (q (q (w 0x143428289ba8b23 0x167412785c68d8f 0x155430a47df8b2e 0x1db63b6833a9043) (w 0xcea58bc3710bf1 0x166259ec97d167a 0x2ed25aac5bb043e 0x18225b1c33b0aa6)) (q (w 0x83c31c4b978b66 0x52c26d4ba78416 0x92c117414b89f2 0x1ae43a285c28497) (w 0x2ffe1d48a569783 0x30361ff80d30875 0x10ea616c5cb0b4d 0xea45334c2f87fe)))))) (q (q (q (q (q (w 0x30c610d85a894cf 0x288a1fcc3f908f1 0x10542044c338452 0x30de585873e986b) (w 0x2ed261cc5b10b35 0x157a61dc3350aae 0xf9c2164c3d866a 0x31061f3842a987f)) (q (w 0x10c2621c5b312c9 0xb02622c469133a 0x123c5f746418c82 0x2d8a623ca6308b2) (w 0x86c1404b6392aa 0x312e2ea85fc9893 0x23ae30988eb0bf1 0x152626c62500a9))) (q (q (w 0x18342fc4c4f8c56 0x125c2c5861298a3 0x208c40d8a8b0ba6 0x315636a871c98a7) (w 0x2a2c2e98c530bf1 0x1b82629c8231036 0x12bc2d88ba39746 0x20944138613056e)) (q (w 0x20a42b285630aae 0x207441583e70c56 0x298c22c84a502d6 0x154411881b08be) (w 0x315e2218c4d105e 0x207c62b834300a9 0x10ec06c82aa98af 0x2ba41ee83e7103a)))) (q (q (q (w 0x20ac2c684af0312 0x16c42e485d50c1a 0x209441385f906fe 0x15942b1899f0a16) (w 0x255423f8c4f1052 0x315c255881b1046 0xd0c40f8c4d105e 0x18ac4144c4f80aa)) (q (w 0x20bc2548c5318af 0xd0c02a8c4f189a 0x105456a4c4d80aa 0x313e2ab854f0676) (w 0x11e416b80af080d 0x7540dd82f9020a 0x17c431588290b1a 0xe2c30c86130baa))) (q (q (w 0x5ac5f88bef0756 0x117c531845908ba 0x20bc24888231036 0x314e02a8c4d0c4a) (w 0x206c0b58c4f153d 0xd0a627c4911046 0x2fba629c05518a6 0x298c22c845d074e)) (q (w 0x313c313882898b3 0xdbc0b58c59105a 0x1894417849118a6 0x313402a88231036) (w 0x12ac248892e9053 0x313e4148c4d00aa 0x152497c92f00a9 0x2c1c59e4c5398ae))))) (q (q (q (q (w 0x2a2c1eb83d90ba6 0x208c40d892f18a6 0xd0c6278829189a 0x10742ec405580aa) (w 0xa1c06782468687 0x3dc235481b8502 0xdc0548126925f 0x18c433681aa989b)) (q (w 0x313e0d982d28cdb 0x211a629c19703d1 0x77c0444c57854a 0x316e108884298b3) (w 0x1cca62ec0630251 0xbc44244ad995b2 0x3186173860a98bf 0x2e6a631c37f08d9))) (q (q (w 0x20da632c4fb09fa 0x15142be4c678942 0x31ae0db82d698d3 0x182231fc63f0c79) (w 0x31b6175830704a6 0x31be0fe81ff0c61 0xc1a638c3a10a99 0x4ba639c2db053a)) (q (w 0x11f263ac1fd03fe 0x96c16b4c77820a 0x4c3f24c7985a6 0x1f0a63dc83d002e) (w 0x31ea63ec49918be 0x10542d34c7b801a 0x10542024c7f883a 0x320e12d86169903)))) (q (q (q (w 0x294a117c09f045d 0x2b423a4a538836 0x6d41c94c8588f6 0x321e16b8a5b08fa) (w 0x149a5abc41516ad 0x1d5c15b4c8986fe 0x2afc15b4757868a 0x26742154abf87ce)) (q (w 0x3f43f24c8b88de 0x20f463d4c8d8202 0x323e12082d098f7 0x2d9e10284f116cd) (w 0x24262f7890909b9 0x16a2648c1d70c31 0xb3a649c2390b9a 0x271a64ac2d30156))) (q (q (w 0x2fc3aa49c781ee 0x25f64be84788eab 0x29d260acc150bf1 0x165a5feca6917fa) (w 0x9741224c978e06 0x10e4626843e9933 0x326e20d8478989b 0x7a2381c7030b31)) (q (w 0x68448e4c9d8d0a 0x326c19d491d8c7a 0xa545114c9b94b6 0x96c17f4a238c3a) (w 0x288a650c1d5193f 0x9f416b4a2385be 0x259e14a89669947 0x10fa652c9690615)))))))) (q (q (q (q (q (q (q (w 0x29c0954ca7986a 0x11ec20b8b329953 0x9741214b3388fa 0x181a655c5af0b4e) (w 0x25a41834cad8a86 0x32be1b5835892d3 0xff4658c4410876 0x32d61fd85ae9967)) (q (w 0xfec2d3825d0b5d 0x32e60e189e6996f 0xfec65b82430b5d 0x32f60d98be49977) (w 0x30724b3c61d12cd 0x25a231fc2110c7e 0x32924b4c61d13fa 0xb7c1844cbf852a))) (q (q (w 0x285e50b82be9983 0x1e724fcc9f90a49 0x226a661c7a901a2 0xd3419d4cc593ee) (w 0x33261ee859c998f 0x4e40c182470505 0x279a665cb591376 0x293a666c1510292)) (q (w 0x165a667c2f11292 0x1a842cd4cd1895e 0x334e114859a8d43 0x166a66ac9bf117d) (w 0x1a140f34cd793da 0x336e114826e99b3 0x2d7a66ec2950c89 0x19ec0f34b5f840a)))) (q (q (q (w 0xc5c26089e699bf 0xdd41b6843e99c3 0x1ab44b1826e99c7 0x339e03e81ea99cb) (w 0xaaa674c4e70df5 0x33ae2fe8ac704be 0x32ba676c60f1471 0x32be220843b006a)) (q (w 0xe2423d83b10a6d 0x332c0198b5899df 0x2f462218bd099e3 0x110421d834d1935) (w 0x17c43094cf39326 0x1446671851099eb 0x27d267bc443087d 0x27b42ce49f58342))) (q (q (w 0x33ee1018c1c99f3 0x33f607f80a90239 0x33fe06a80cf1279 0xb5a5eccbd905a1) (w 0x1ab410d890118a6 0x81430e8b5f12ce 0x101c20b847a98a7 0x372681cb091a03)) (q (w 0x472682c0090022 0x5146244d0799fe 0x1a1432181e7057a 0xa0406a8ca89893) (w 0xb8c15e4d09850e 0x156c30c42e3843a 0x229c2d988aa9a17 0x288e1148a229a1b))))) (q (q (q (q (w 0x2d2e2e48b4b0fc1 0x181a687c4af1145 0x1bc4f34d118a76 0x12bc2cc406f80da) (w 0x344e2e48aea93cf 0x96c29b82c50485 0x154c30986150752 0x11c416285369a2b)) (q (w 0x289a238c6130c2a 0xb1c23d46118c22 0x14ac29686110c2e 0x1f842fd870708e2) (w 0xc7419d845506ea 0x16a42d380af1a2a 0x3352238cc7f0b92 0x11c40a0813b0556))) (q (q (w 0xbdc30a44718bbe 0x96426587ef0aaa 0x17f456385f90e0e 0x169c18e80af08e2) (w 0xf1a238c5c90b52 0xf542bf452d868a 0x1a0634081ec8c23 0x1f82513c48f08f5)) (q (w 0xcec5138d1588b2 0x31fc1ba84cb063a 0x90c16585350b4e 0x2bc1ba85150272) (w 0x25d268bc5a90b4e 0x33bc68a4975829e 0xc7463f83750676 0x4c2677c4cb0b4e)))) (q (q (q (w 0x10cc08b803d0202 0x31fc18e87e1086a 0x169c05781390486 0x4e412181050b52) (w 0x2d042d485a7015e 0x345c28a8cef0326 0x298a0c9c4cb06ea 0x2a5c0828a531576)) (q (w 0xc7422f84590fc2 0x289a55dcc7f0b4e 0x25c413a4cef8712 0x223c0a783450192) (w 0x25c641e88af0f5e 0x25c4531810519dd 0x86c22f856b051e 0x1c1c55d8443063a))) (q (q (w 0x16a405781930bf6 0x20a20c9c5a707f6 0x64c68a428f947a 0x64e2b1856918fe) (w 0x17f2414c62b11b5 0x25c62d48ac714e6 0xd141e441938326 0x4141694a3d918e)) (q (w 0x28ee51d861e94e7 0x18d433c4abb85c2 0x3435f41a7834e 0xb5a33cc8bb0026) (w 0x15b40b64d15820a 0x1da41e2416d83f2 0x346608082d29a2f 0x346e23984170811)))))) (q (q (q (q (q (w 0x34762d4880f0bb5 0x309a68fc25f059d 0x105c2024d2185ee 0x11f452d83929a47) (w 0x28fe51f84ba9a4b 0x184a693c08703f1 0x96468f495f92be 0x6240c181f89a3f)) (q (w 0x175e51f85d69a53 0x22251fc4590561 0x2dc2d44d2b82ca 0x2cac4d1849a9a5b) (w 0x34c62b68cb09a5f 0x12ca699c9990789 0xf0269ac6390dfe 0x34a40b64d3786fe))) (q (q (w 0x21c042801a9a73 0x295401d8ca69a77 0x35c043811c9a7b 0x4a41fe8d249a7f) (w 0x6cc0828a411a7e 0x2b1c1554d41836a 0xcf455786f09a87 0x3644c54aaf88d2)) (q (w 0x351e0b182889a8b 0x10fa6a4c0af05ad 0xeac52f4d4b88b2 0x353e01a811c9a9b) (w 0x1dba6a8c24505a1 0x35c6a7476f9952 0x354e276856e9a9f 0x23426a8c9df1aa1)))) (q (q (q (w 0x16cc3c94d558b66 0x16cc4534d578f2e 0x356e2b286fa9ab3 0x172430a4d5d8ac6) (w 0x3586257883e9abf 0xb3a6b1c3b10abd 0x16c45b54d6585ea 0x18546b1861696d7)) (q (w 0x339667283049ac7 0x17ec2fe83751681 0x10741988b429683 0xd8a20ecb410bb2) (w 0x71c0bc8251073e 0x15ec30386050af2 0x13c42bd43638c46 0x16326b3c2051687))) (q (q (w 0x255430c4d698a16 0x127c1bf8aee9ad7 0x16342b2851695df 0x35be54584aa9adb) (w 0x175430d825f0bf5 0x35ce34286e89ae3 0xd6264bcc9709b1 0x10246bacbc50016)) (q (w 0x188c29d8b509aef 0x6441ba851896a3 0x1341604d798bee 0x684480869d03d2) (w 0x35f60d085229af7 0xa0a6bfc94303d5 0x1cac3084d819a3a 0xbec09e82fc9b07))))) (q (q (q (q (w 0x12bc4868aec85f7 0x243607b8b7685fb 0x2dde423844d0f41 0x21c06a81630079) (w 0x361e0938d089b0b 0x168c6c4c0af048d 0xd1426e4d8b84ba 0x2d161988b449b1b)) (q (w 0x363e60a8a690956 0x364607f8103024d 0x24f26c9c25d0501 0x1cdc3034d959316) (w 0x123c1c584768e6f 0x10e41b68b1a9b2f 0x366e1ac843e9b33 0xf9c61f8c370b39))) (q (q (w 0x40407e8d949b3b 0x17fa6cfc0d90d0e 0x27026d0c43906da 0x6cc65449c1819e) (w 0x294a6d1c2d105a6 0x2a3c41b8da588ae 0x369e41e88350942 0x2da25ec31f0979)) (q (w 0x10944ab40b7863e 0x2d5e21a8b569b53 0x346a676c42119d9 0x13342b04d1b815a) (w 0x33fe06c8cfe8ac3 0x299a5ffc31b17fd 0x173c5894a67863a 0x30763128c1c9627)))) (q (q (q (w 0x1fba31ec6230c79 0x18845cb47ef802e 0x293e3118a4e972f 0x351a61fc49d187d) (w 0x127c3a74d4781b6 0x30061b78c008e9f 0x306215bc49f056d 0x1a1c6834c198666)) (q (w 0x33860928ce09a0f 0x36826b3c6271acd 0x258456a4da188b6 0x1dae4dc876a9b57) (w 0x2dca1efc33907bd 0x131c5e04b738016 0x15ce24f85729783 0x2cca31fc62b0c7d))) (q (q (w 0x4840d34b339482 0x2d064df8b40834f 0x2b2a596c6271659 0x127c5714acb8c42) (w 0x2f1e2508bc695c7 0x1b4a5c9c6211725 0x13145cd46d38c4a 0x2afe24f8abe9737)) (q (w 0x3112645c49d1915 0x130c6324c45893a 0x31b63128c6c98cb 0x3332634c62318d1) (w 0x130c27b4ccd823e 0x30464b08c1089ef 0x326a623c45d188d 0x264c5304c9b9482))))))) (q (q (q (q (q (q (w 0x2e462508b9094c3 0x31023f7c1430fdd 0x12546124c41893a 0x33ee3128cfa984b) (w 0x2d7a65ec0111979 0x127c4054b5f8c56 0x1d5e25087569017 0x2aea5fac62517e9)) (q (w 0x12845d24abb8c4a 0x2d9e3158b66974b 0x34ba48ec6231239 0xb7c4d44d2f88b2) (w 0x203c2ee85a89b5b 0x2eee0188bba9b5f 0x1b4a6d8c16316b1 0x36d64308db385e2))) (q (q (w 0x2dba6dbc4af09b5 0x36e608e8b6f8012 0x36ee29f853d12a1 0xe426dec6ff0969) (w 0x96c1414dbf874e 0x370e0578cb09b83 0x26ea6e2c0ab048d 0x23326e3c2470016)) (q (w 0xc41434dc9868a 0x37364bf8a4e9b97 0x16ba6e7c1651681 0x8fc1444dd1815a) (w 0x9746e24dd3819e 0xa1a6e2c11d0506 0x33c0944dd59b9e 0x376604386c09baf)))) (q (q (q (w 0x376e46684f111c1 0xcc419a84171619 0xfc03d8090961b 0x1ee5ea8500807f) (w 0x16a2280c4bb0c29 0x14142fd4ddd89d2 0x37864dd82869bbf 0x378e6848163024d)) (q (w 0x37962fd825d0505 0x379e46484f111b9 0x37a646284f111a5 0x1bda6f5c2f90c2d) (w 0x22fc0068013002e 0x24f467f89929bdb 0x16cc44d4def801e 0xd144644df1912e))) (q (q (w 0x37d605282d09be7 0x3472403c80705a1 0x156430c4df7847a 0x36bc0b086fa9bf3) (w 0x165a6fdc23d13d2 0x175c5b84dfd87ce 0xf5431e4dff8ab2 0x2e1c0c089e89c03)) (q (w 0x22ec2d988c29c07 0x16cc33c4e05917e 0x4c00b86f7129e 0xb3a703ce05001a) (w 0x4b2704c1f904ee 0x13240068013002e 0x383611987ee9c17 0x1762707c017024d))))) (q (q (q (q (w 0xf543c94e118832 0x236c2d988d69c27 0x1aa633186a89c2b 0x385e42285b3108d) (w 0x20da70cc56d0df5 0x13c42f44b7796ee 0x2cc05a806e9c37 0x169a089c1130222)) (q (w 0xfec5904e1d87f6 0x2c261c68b089c3f 0x18be527862f0c79 0x14da710c9c30c79) (w 0x8f41674c299852 0x27a401b82829c47 0x38341414e25847a 0x1852713c03702be))) (q (q (w 0x346c30b45d78bae 0xdac52b4e298e1e 0xdae21d84411326 0x12ea52bc4ef0c21) (w 0x30f66b185d7187a 0x372a4ebc9d70b31 0xdbc2ff4dcb8066 0x30dc2cd4e2b86e2)) (q (w 0x8f411985d8986f 0x1c0e38184da9c5b 0x175a717c9ed0b31 0x2e42718cc3d03ae) (w 0x34c1414e3387ce 0xa1c0b08e0c9c6b 0x1d6c5cb4e378506 0x2dac3044e398c42)))) (q (q (q (w 0x241450e875908d6 0x36c1434b6b9242 0x38f61a284de9c77 0x38fe2fd83430bfd) (w 0x1662720c22904e1 0xaa470547378e6e 0x10645904e43854e 0xb422ecc3430bb2)) (q (w 0x1c045754e4585ea 0x18c033863a8e03 0x329630e8ca49c8f 0x187417882111761) (w 0xbc44fe86d29763 0xc244a38b969c93 0x305417882030f72 0x47404287730f3e))) (q (q (w 0xd3c1b684370f3a 0xcec3cc861d08fe 0x1ebc2478a5f091a 0x11cc24887bb0f4e) (w 0x2a441fd87b707fa 0x3922725c4a10f52 0x2ec2726c7b90b66 0x13bc3da8e4f87aa)) (q (w 0x1dcc7268a691832 0x392c21f80d90f42 0xcec3cc83fb0f6e 0x297c24887bb091a) (w 0x1e9c3d78a91091e 0x392e23f84a10f52 0x16c4726c28b1b65 0x394e2fc85ff1ca3)))))) (q (q (q (q (q (w 0x53c70e80b70f3d 0x16cc17889690f6e 0x394c3dc8e490b62 0x2fc06c87b10f42) (w 0x10e421d834d06da 0xcec52f87bb1c96 0x123c24887a90f32 0x1ebc54884a1091a)) (q (w 0x330a724c47f0f4e 0xc12661c42501ae 0x5c3ce4e4b92b6 0x1ebc00687af0026) (w 0xf7435082c29ca7 0xb0e23d847501da 0x19ee0f4867b0609 0x1a8600b800d0251))) (q (q (w 0x24a272ac4af1c65 0x17ea4fcc1a113f2 0x6845164e578b92 0x17e42518612945b) (w 0x133c2e98a8a9cb3 0x9ba72cc58d1cb2 0x12bc0a78d7d146e 0x103c5d04a378452)) (q (w 0xd840bd8503073a 0x137c293859d0b32 0x68451b81e709b6 0x28ac4858959095e) (w 0x9bc34989ed0d2e 0x282a349c14f0452 0x127c69b4a0b829e 0x1ffe24f87fe946f)))) (q (q (q (w 0x1b425d0c0130035 0x3435e4d37928a 0x396e4578013002e 0xb0233cc0170cf1) (w 0x250c1e246a38d46 0x524489494383d2 0x336430f4e5d82a2 0x211c0a788ca99b3)) (q (w 0x296c1b584789cbf 0xdd44714e6187f6 0xdbc4714e6386da 0x138c6cc4e6586d2) (w 0xcec5ff87bf11c6 0x296c520863b1cc6 0x2bb2731c3fb08f2 0x13c65c4e678c46))) (q (q (w 0xc1265cc1eb03ce 0x16c45494e6999be 0x1c5c2f4892d09b6 0x2f2a549c8fb128a) (w 0x8141844e6b8472 0x39be11382749cdb 0x131c0b98253025d 0x39ce0678de29ce3)) (q (w 0x2faa669c3e719a5 0x132c2fc4beb8b62 0xdfc4624e75899e 0x39de1e383c5068a) (w 0x236256cc62515b1 0x2d9273cc62b0c52 0xcb43b54b65852e 0x6e2196c31f063a))))) (q (q (q (q (w 0x6e629b8c250ad6 0x2d7a612c23d0b55 0x6ea510c2951442 0x299273dc0b70a66) (w 0xf543ae4a65827a 0x19042364e7d8c46 0xbbe17582ee8c83 0x170c73fcba70e8d)) (q (w 0x51c27f4e8184a6 0x16cc2df8d349d07 0x3a1627d86c29a6b 0x79c0f4802102b1) (w 0x55e01281569d0f 0xa6614c82910c71 0x3a1e31886691d0d 0x1196232840d1489))) (q (q (w 0x148a514c4011451 0x272c4b94a459456 0xb04587852692e7 0x472587c69d0e2a) (w 0x8443084e8981da 0x22542d88d109d17 0x1abc2b38d2d12fe 0xb843128865060e)) (q (w 0x34462b58893109e 0x3444746c2950f51 0x203c2024d11906e 0x12bc6644e8f8b5e) (w 0x15ac664c8931a4a 0x2fc076811d010a 0x241472082bf12ae 0x1ab44b1869d1396)))) (q (q (q (w 0x8a41708625060e 0x3a344488837112e 0x34442b6884f106e 0x182c28e846c9a23) (w 0x3a4e2b388949d23 0x146c30581c50351 0x2bc23c8d2508fe 0x19dc0438085127a)) (q (w 0x9405f8007023a 0x2ab4077826f04e2 0x77c3f988630f96 0xaf402980ed0436) (w 0x258c34e897f057e 0xa5418386ad0d5e 0x344410d88370f52 0x9642782e10c4a))) (q (q (w 0x171a0d4c55714c5 0x19a4318440f881e 0x12bc2b688908b8f 0x29ae0ed8a6a8cef) (w 0x11e4604c5b11811 0x17246964d119586 0x3a5e6d687ca9d2b 0x17a274cc2111b59)) (q (w 0x2d0c27885391422 0x3a545358aaa9423 0x1e141088a111132 0x15b44488567112a) (w 0x23ec012889b10ca 0xc1c35989c30d62 0xb7c41b87a9052a 0x2242508c84f0f96)))))))))) (q (q (q (q (w 0x2142b6856b1992 0x2fc0768aad023a 0x225c1148e411466 0x258c34e89cb1422) (w 0x1ea414a83070d5a 0x213c3e582df106e 0x13c46b788949423 0x110c35888fb0bd2)) (q (w 0x22644bd8965060e 0x22442d885cf0b92 0x2194447856d0c2e 0x1f2c16f80251136) (w 0x3442535ca11109e 0x2414519895701da 0xc1c356869d1396 0x29ac44b8e8d0452))) (q (q (w 0x9444d88371422 0x284642787cb05be 0x3a4a535c5c90c2d 0x28465088cc98c56) (w 0x3a62688c2290d3d 0x1e142b3889512ae 0x226c42787cb0922 0x28ca012ca11004a)) (q (w 0x92508c6ad0d3a 0x189c70d40259992 0x3a561028bf49993 0x140a74cc0810c59) (w 0x3a6e26d84df06c2 0x224274ec2030f09 0x337c3994e9f8ad2 0x150c2598d7c9d43)))) (q (q (q (w 0x18b431a86310dfa 0xaf41718229044e 0x51c34e87151af6 0x1ccc75086ad029a) (w 0x137a2a1c1a105c2 0x1bf425a83bf877e 0x23c4139801f0c6a 0x67c114822712c6)) (q (w 0x3a846728e4b0d5a 0xb843128ad90e66 0x1fcc4318e8d029e 0x3a7c74e851b1136) (w 0x3a3475044b5906e 0x53c746854295b3 0x224c0d08e9d15b2 0x1fcc4468863096a))) (q (w 0x226c012881d106e 0x51c54244b5909e 0x51e0cc819f029a 0x52a2a1c1a11475) (w 0x89c54286371b7a 0x1477 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(18,963872587053916246),(31,10035389090458142646279),(32,3122240455364105195389349438561857214248787978),(42,11677712430),(55,16616688715103144019930474951534026758),(60,123615100178945846850740230),(61,2434149150677748454006948261855266),(74,136903627743435),(80,130869245464505973024653331),(91,1859759),(137,3166841946425577600608726120151796729356886022),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,873791246241448070),(153,873793445264703622),(154,873797843311214726),(161,107214464712872),(163,2028404386284037923464322595741730),(165,13208413748962376736809),(170,10846928735012546469894),(171,10847144907794660253719),(172,10847144912192706764806),(180,284756435538809090376894529542),(181,133604085973038),(182,55012618834602977764950150),(201,9187577560622870315190),(211,163425616307353245215308726278),(212,76473745654671820283650242),(213,10994736881380184383498),(220,5132034008455146133830219586699419),(221,1053937981860438154),(222,1053944578930204810),(256,13577348635934796931113),(266,16107577518),(267,101717040857265),(268,131953543487656),(278,11289668611578937106450),(279,282280555164959807612756787240),(280,2312442300355490579888528234397714),(289,837769598330101906),(290,1089971177462849682),(291,1089973376486105234),(293,282280554205729115229634494482),(299,127243722429311588778786836),(310,119311374540951),(327,767588415002580724163533004850),(332,123617129618052973334986786),(342,16644513974),(343,1441222253261217809),(347,12618090917005437370455),(349,7505387856700126030729720984199195),(353,544759813427198308464242081834),(369,11585118260682304167978),(375,15089999657227509891106),(381,16912982202),(382,38689869460746878073749542),(403,14794739153262386675778),(406,138555110088899),(417,1135041812513890484),(421,12027736550504451858438),(426,126458200129735),(427,119311374540934),(428,126457260597382),(429,126458200121478),(433,34714767393885933500583382057903757640672481845282),(437,8412710711340798935190),(446,16242229475),(450,8486331036855090684078),(451,12175328519691929477130),(455,128657491853515),(456,119860459298954),(457,128656552321162),(458,128657491845258),(476,284758551601769308144737239054),(479,13208332681420103532559),(495,9335174029561080512725),(503,12470404365078758055954),(506,972895731307430035),(508,990912328840200339),(513,1089990970954121427),(514,981902380739747986),(515,1089988771796639890),(516,1089990970819895442),(519,13724936103172250427444),(526,5111783787408652626005323712725159),(554,9187505488733838868674),(562,2028476197083329784508317662986258),(568,9335174031210683580598),(600,194620672491619),(601,194621209362531),(602,1135024766325276758),(604,2150183021712667094620374800023562),(605,1117027414004367540),(606,16242262243),(629,1040450275608158358),(635,2454431560583041301546289728946210),(639,13282160193960348811304),(640,76473708765686721662124212),(641,13282196226605859799080),(648,9150666052579047956630),(649,1117024664621465768),(650,1080992019110232232),(651,1117020816129196200),(652,1117024664621220008),(662,12322888963682485272590),(673,38689574254271261716135983),(676,2271899778577775247328590166507564),(677,2515288693821595256373964144181282),(678,13429788193594314162220),(680,13208413754460270772294),(686,1135039063399415980),(687,1080994218401956012),(688,1135037413930541228),(697,4722884453457749278807),(712,9039931532844889342146),(737,13724918087124272185396),(738,13724936101522781667380),(739,10884029392041627942946),(747,9335169527061367193780),(748,9298262528113656627335),(749,1135043461982617785),(750,1135043461982617780),(776,13577380161131920097297),(783,28992077918),(790,14351864145614343323654),(791,37783101309053563100954672),(792,14315123789751604543522),(793,963869287847886934),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,1094495120404332698),(798,13577366650333239574576),(799,4612194984014522048529),(800,232760536037143348928926007322),(801,3547451),(802,4908912629093553817875230354702358),(803,3252489),(804,3318031),(806,3481873),(807,3514641),(808,3547409),(809,14499591230488700059682),(810,3449113),(811,3514649),(812,3547417),(814,3416349),(815,3547421),(816,14647165183078376472610),(817,14794739135668052885538),(818,126034796609696959604080660),(819,3187043),(820,3186983),(821,1139547611231617208),(822,2150183023526277184971203076702218),(825,3219763),(826,3219755),(827,7895994656711577985110),(828,8929251051358054056050),(829,38687840089184949303066638),(832,4722789847075960176654),(834,3547439),(835,118209782169742),(836,136128400889713847613745612530154444308486),(837,14315123807345938333762),(838,14647165200672710262850),(839,3318091),(840,117659421892657),(841,163354646046384696539016463816118745096239),(842,1364621477110136854),(845,3547447),(846,3383611),(847,4722789854223926706202),(848,68915929865476964667949194),(849,18136064226218758803505166),(851,1121529912375042229),(852,11695686131284848214050),(853,80273610948675),(859,3547457),(860,14942313105852063088706),(861,950360688727310483),(862,1035908187906162790),(863,1089951383434608754),(864,1080944184179867760),(865,15052993570294320398402),(867,9187564044322335940742),(869,80273610948636),(870,4722789854223926640666),(873,563013731270230072),(874,3514703),(876,3187027),(879,3023191),(881,14020628948305098539068),(883,7302553858654636807934968194465862),(885,2842945),(886,918844286824349742),(889,23287824478),(891,1116972981198831736),(892,1053922586415644778),(893,15705358563),(896,73450582312183786861117594),(897,35063091988392191935791142),(898,4722789871818260496410),(899,837771247731761298),(903,136355885244595),(906,3383659),(907,3449191),(909,2974043),(914,8892303539259110392002),(916,136355885326525),(920,1121530463808970968),(921,1441220604195176496),(923,316950433269082905973854011442),(924,1117021357562339383),(925,3449203),(932,1062978719843696715),(934,1121529911972389045),(935,12322906983029065572432),(938,1950141655537868850),(939,34760417753075723381850126),(941,25569525854),(942,38690238422652149052342320),(943,9335151511563212128460),(944,145657470096019569166547312004427082432546),(946,1103514963975757970),(947,1117027414004408500),(948,2842959),(949,9298276039463033012434),(950,5132066196407620016681475903127746),(951,7158142940600452857990),(952,127008090284167),(956,1121530463808848081),(957,14765719633),(961,11585118278274758623261),(974,80273610948632),(991,133605831188693),(1007,921139219441970303187357958226),(1008,9003105606939157643476),(1010,819735405792378934),(1012,837749804301860922),(1015,1026919683100868776),(1016,119858445148206),(1018,16980418748),(1020,981864992377716826),(1023,1558304301049856026),(1025,1441222253462618141),(1027,70729097265498520043225259),(1029,576519582350270546),(1031,133605831123122),(1033,1135006073687965820),(1037,8929061902373466046630),(1040,1139544861915447469),(1044,138554572284028),(1137,1094495120471548102),(1138,842273746773524627),(1139,196819561537603),(1140,196819561537571),(1141,626472924513747514806054297794),(1142,136347495833649),(1143,8966176069101918019757),(1144,3383655),(1145,2941249),(1146,8929260079443331440723),(1147,1035943925054292115),(1148,4722875449006535180336),(1149,3449209),(1150,3088705),(1151,1441214009541328913),(1152,3383599),(1153,13872496542763753201752),(1154,27717009502),(1155,4722911482202540408888),(1156,316949223900487379383126261798),(1157,3481959),(1158,38689094629935189449990173),(1159,25301090398),(1160,100615380738099),(1161,2170465435547780508135207559380998),(1162,3023183),(1163,24764219486),(1164,11142297321521979711530),(1165,103366642720795),(1166,309519165923712734181814820878),(1167,1441222257086496815),(1168,28723642462),(1169,4722789852024635015190),(1170,131948912025659),(1171,238052857839664),(1172,11142315338119512449038),(1173,8965991420966902775942),(1174,1396182408629731366),(1175,104575551798932480008347677),(1176,247615514018863101733507317766),(1177,118211527385238),(1178,2028466291749516060052333485178886),(1179,139104596893867),(1180,1445688469694529562),(1181,4722636731286638968874),(1182,963850593868234838),(1183,15200693644016407478328),(1184,3481935),(1185,28412708573288342992797710),(1186,3449143),(1187,3121473),(1188,209465555517488),(1189,3383643),(1190,3416379),(1191,1134987379708313724),(1192,2028448957264014187371642338213922),(1193,28186771550),(1194,1139536064882999490),(1195,14631485535),(1196,3481903),(1197,1445681871819423758),(1198,16980418746),(1199,139104597278893),(1200,14765744323),(1201,3383607),(1202,544999332492312632),(1203,3505129099475332309014),(1204,9150012935513577930774),(1205,777500098112323837167787278395),(1206,16980418780),(1207,3449175),(1208,9187577560622266253494),(1209,562165746292053944971454513336003915743298),(1210,38689426680315922522431502),(1211,1544761063621574670),(1212,2810191),(1213,1117010367546572857),(1214,76472970792326687394119834),(1215,3416445),(1216,133606032556210),(1217,103366643826827),(1218,842270997189091467),(1219,120409073827982),(1220,986407080079573139),(1221,7932924192900087103622),(1222,102814740168794),(1223,96217603424395),(1224,102816082477195),(1225,14430003350),(1226,2580791),(1227,1139547611231699122),(1228,3383631),(1229,3416411),(1230,2842967),(1231,9335174030109896622264),(1232,136353804197974),(1233,1139547611231748312),(1234,1544791853705510950),(1235,16911933499),(1236,70375052902448),(1237,68725785362461),(1238,126456320278589),(1239,133053390143549),(1240,138550142541870),(1241,138554169442365),(1242,13208413754460270542886),(1243,120410281820243),(1244,16309330130),(1245,1035923583082487942),(1246,5719067175285485690962),(1247,16711983288),(1248,102816686727315),(1249,3481969),(1250,309521584070648513799190675530),(1251,94905289007702009469853725),(1252,3505133601425021083662),(1253,3383667),(1254,3039553),(1255,101716705263788),(1256,209465555517496),(1257,31133344988682524920258574),(1258,3121515),(1259,1661892041892446258),(1260,2842935),(1261,103366643761203),(1262,103366642786347),(1263,102816753819802),(1264,4722636731286236299290),(1265,3505147117172510924826),(1266,2028448957264014187361744988487686),(1267,13651113095330943262770),(1268,1094477526137757862),(1269,113643749955256794804297784),(1270,3416435),(1271,316950433453550335714759475250),(1272,11142315338119445266446),(1273,4722636725238720970766),(1274,37782879894063338901086222),(1275,13651153631026661179442),(1276,32644945066125572801159182),(1277,2580783),(1278,16643465271),(1279,4612113892831339560986),(1280,9150422825756194070571),(1281,990912328303329419),(1282,120960977617083),(1283,10335928343),(1284,13208332681418425950255),(1285,31435871654542306642878486),(1286,1441222257623359536),(1287,113643749955255696299327544),(1288,11843327642267988451354),(1289,139104597278781),(1290,792358097817877920942008238136),(1291,18136064262251954405949466),(1292,34760122461037761619271706),(1293,136352528539703),(1294,3514715),(1295,138551150149803),(1296,4169211886128809058326),(1297,34760122461037210118594582),(1298,7505387898412236316570225952514146),(1299,120410282213530),(1300,1094495670428459155),(1301,3481963),(1302,32644945066126123295170586),(1303,139104060407989),(1304,76473708765686722736128212),(1305,11585073225236054728730),(1306,3416427),(1307,1504261105521393734),(1308,1135041812513849533),(1309,267898457993624269404040377557231543195676208783245318),(1310,827016490277817630130642173966),(1311,977399329055998120),(1312,14698438810),(1313,75264635340591007958499528),(1314,1914089222441812010),(1315,1612416766616289350),(1316,16107552817),(1317,16106528815),(1318,113643491664804369251631160),(1319,14020088508102268911676),(1320,9298001285247925584026),(1321,8412710713540291920066),(1322,118211594215559),(1323,13577853047339735187473),(1324,118211594494102),(1325,120410617782426),(1326,120406590775438),(1327,1026940026482163906),(1328,68916889258322026401718422),(1329,1121521666105114818),(1330,16644513965),(1331,1026942225236975816),(1332,76171514204269013838266580),(1333,1139547611231649980),(1334,1026942225773822146),(1335,113643749955257344492765209),(1336,136903694032953),(1337,120409141239978),(1338,75264635363109006095352008),(1339,1914089222441615402),(1340,1914056233065988110),(1341,69519986937908557633470598),(1342,8486326530506415587462),(1343,981864992377716831),(1344,15369715807),(1345,2596457948433337590067969590444092),(1347,73450877460088965743984778),(1348,136354072559711),(1349,1085492868750647490),(1350,9298280542513307254996),(1351,119858982019126),(1352,14630510616),(1353,8539496120686536751460354921783334),(1354,1094477526070509718),(1355,15369683039),(1356,963850593868234847),(1357,1094477526070542490),(1358,623997044361353740367232049351),(1359,9335169527061367455961),(1360,14362894431),(1361,128657222615135),(1362,14362075152),(1363,117659421892654),(1364,131955757547615),(1365,1139547611231781084),(1366,981902372282785819),(1367,60147527928094857838018574),(1368,1035858154019414040),(1369,134705007009964),(1370,73450324125320197769977990),(1371,1094495120471548054),(1372,95667377791114),(1373,563001634427650090),(1374,1139539913039519898),(1375,34760417753075723381850138),(1376,1094498968963555482),(1377,139104597270716),(1378,1121530462063894697),(1379,136905573990569),(1380,1094498968359362743),(1381,4612231017210527285304),(1382,38689094629935189986861085),(1383,8633918497494601515146),(1384,1053958323832209555),(1385,136903627784342),(1386,8634067138824709439682),(1387,175930249510941),(1389,120409141239986),(1390,1121523865061335251),(1391,13356005721448725102666),(1392,990912328303599755),(1393,3948044635120968810538),(1394,134702725243050),(1395,972895730502123655),(1396,287236849347507371761057022026),(1397,1099011914909311159),(1398,28455207006),(1399,576519582283071502),(1400,130306826453197),(1401,1139544862318362829),(1402,9187514494833246404802),(1403,8966176068551893532811),(1404,9150575970139932065992),(1405,626472924476817990714052501698),(1406,27918336094),(1407,4722929496601989464156),(1408,15200693646216236204092),(1409,7785309707913831465094),(1410,9335151509363786055874),(1411,9187577559523492823249),(1412,1058466323049701515),(1413,3514711),(1414,131955892592851),(1415,1022604971449958754996294475818),(1416,9187577545778120958135),(1417,1139544312226996437),(1418,1508769654561849426),(1419,1121530462131069129),(1420,4722789853673566847002),(1421,8486475169637500256450),(1422,238052656480285),(1423,1121529914053157077),(1424,118761685926023),(1425,9187573055923462799573),(1426,13577380161132188532753),(1427,1121523865061089449),(1428,75264635363109006095343816),(1429,136903963369680),(1430,4464634545523806421080),(1431,623996742240588306150480822446),(1432,8486331036855090659496),(1433,8412701700842472407194),(1434,15906570445),(1435,127007620432072),(1436,1094478076094898330),(1437,129207314825421),(1438,626472924218563573681246240962),(1439,76473561182725833756418252),(1440,9187577558973266985127),(1441,111225898316026438285582384),(1442,16107872465),(1443,124806851911818),(1444,8486470664938361258178),(1445,76473745663678469648367830),(1446,544999332492312601),(1447,139104530301141),(1448,4612194984016132948048),(1449,15680308985535077679152),(1450,13651153627726985224245),(1451,119861331779735),(1452,8929061901822569136274),(1453,896316943107276935),(1454,100953275899619970961358928),(1455,1441214006856900633),(1456,127005942538375),(1457,626472622208501129054197973186),(1458,576527279065587760),(1459,4464621029226359226415),(1460,1121529911972421813),(1461,4929066279031579845472555744329754),(1462,1040449725516931207),(1463,119859250946183),(1464,1139544862318100653),(1465,1089998115900416135),(1466,12322888963682014994439),(1467,1117010367546597430),(1468,133603012305043),(1469,1121523315305275561),(1470,1117012018962473160),(1471,76473598058191879439843384),(1472,16617195862012337758510131421466779654),(1473,97318457401512),(1474,120960977158227),(1475,73450729886136926427529384),(1476,990912328639324365),(1477,238052857839672),(1478,4722929496601049923644),(1479,9297942706013082640430),(1480,264950604278852041718247383122),(1481,4612231017210325631005),(1482,70375052902456),(1483,14020088512500852293692),(1484,69521315274641193637052610),(1485,2535581007851665260734022372622370),(1486,120960977551547),(1487,1666466560019808338),(1488,68915413320611903080284176),(1489,1544798451580813394),(1490,34760602292582301121052759),(1491,15089945614031377539106),(1492,4612231017759880208409),(1493,9187564034979104710865),(1494,120960976576587),(1495,940909693458729988909940834361),(1496,37783101295544413486030865),(1497,4722875446807511892016),(1498,9335169527061367455956),(1499,103366642786331),(1500,3039579),(1501,118211594018951),(1502,2744641),(1503,13466573562360965169186),(1504,297140974714950986839901093940),(1505,118761684885575),(1506,8929206035155875692742),(1507,12619077197077225750535),(1508,1139544311555875029),(1509,1139544311555596466),(1510,916177787583101432530488442964),(1511,827043686533885362014318592070),(1512,118207567044679),(1513,1630361895557636173),(1514,13318999609771288756258),(1515,1040450275608510665),(1516,76473192009122789901680778),(1517,76473524199153047258488986),(1518,1135043461982617789),(1519,4722888963654916227154),(1520,1089975025887764626),(1521,73146911988722182323912850),(1522,8929066404872709161106),(1523,68916704772860842610278535),(1524,1396214294534086678),(1525,136901546647641),(1526,226507985715248),(1527,8929215044004330766538),(1528,1090000317138518221),(1529,11806479223655571611689),(1530,68725785452592),(1531,136905574121529),(1532,73148646126798443791212718),(1533,4237577170420660731499775367793933014593404962),(1534,5111783787408652626005325860470984),(1535,1026942225639629000),(1536,1089990971021205705),(1537,8929264583050610270409),(1538,138553297944777),(1539,2028384577127457100133599765872650),(1540,1666466566462398514),(1541,626472622208528150652499165389),(1542,1094493471136735379),(1543,8634067138824306376842),(1544,73148646153823890047664332),(1545,1040450275608289415),(1546,76171514204269013838307544),(1547,623997044361412295409798979800),(1548,9298280542513911234761),(1549,1441222257891827768),(1550,175930249535536),(1551,1139547610493149365),(1552,1139539913106481325),(1553,1139547609687875765),(1554,1099011913835569335),(1555,8929070911221921120426),(1556,1090000867967975594),(1557,76171514204266814009647305),(1558,1121529913046376658),(1559,1094493471136465043),(1560,134156727894067),(1561,38689869249053503781265430),(1562,1089990971155439762),(1563,1544798451580682290),(1564,1666466560019677234),(1565,9335169527061703000269),(1566,626472622208523650349258932396),(1567,12618090910408166268950),(1568,12618090910408166268998),(1569,4612231017210124402744),(1570,27808651550416138681237526),(1571,75264561522083467676434626),(1572,1072111691360620170398830813226),(1573,1139547609419415733),(1574,7969961822627082592394),(1575,846779546028163211),(1576,9335174027911947329752),(1577,3793191915570621799613903627534350),(1578,2974031),(1579,1116992766971658265),(1580,78624343506991),(1581,1080963969751326737),(1582,873792346357121158),(1583,1135007165749575709),(1584,114852675792881974466011165),(1585,12765628835850359627802),(1586,2535600816102142132265419658395682),(1587,117659958763574),(1588,13577366650331427610672),(1589,1058448728715903115),(1590,1711543788650594357),(1591,14315123789751940145186),(1592,13429788193594314203180),(1593,1441222253462593561),(1594,14905419600110645796898),(1595,120410617757883),(1596,102816485294234),(1597,819754099772031030),(1598,995408229805039670),(1599,133605831155925),(1600,981904030141407378),(1601,1139544860908757171),(1602,120960977551507),(1603,66196437098682903925309578),(1604,1630361895557619754),(1605,27506309415048039130251290),(1606,842273196279382070),(1607,1094478076094660755),(1608,1139531664621707437),(1609,1121529913046163637),(1610,103366643761299),(1611,35063091988392191936053318),(1612,1103514961828012178),(1613,8412701705241055789210),(1614,1950085030084952078),(1615,138551150141612),(1616,138551150141617),(1617,6899906535768877908119),(1618,3505133605823738855446),(1619,73148055835491134084399250),(1620,873796744135131270),(1621,8966135548799832473746),(1622,114852675792886373519163437),(1623,1035946125889290383),(1624,1035946125889290374),(1625,8486488680432355401862),(1626,1094498968963571890),(1627,1094498968963571893),(1628,3367548648892260790728930442054176270729756678),(1629,73450582456316567458594962),(1630,8929066404873044705419),(1631,4722614207239979999254),(1632,1441222253462552605),(1633,118207634554904),(1634,916151799293568587393648967730),(1635,69823878766432928203858114),(1636,13872496542763753201720),(1637,599232499111764944048062873734),(1638,2089335797133173826439968242941962),(1639,38690238422652148917862429),(1640,13651113095330943262802),(1641,111829918476942290041921591),(1642,15369437304),(1643,1878064824006098994),(1644,4722789847626051567654),(1645,11437499272096421175334),(1646,4908912629093553817874680128938006),(1647,1445681871819456550),(1648,29922832695026112912244742),(1649,128107534688406),(1650,38687840089188797795139622),(1651,1360113478899384337),(1652,15705333959),(1653,1121530462130905270),(1654,134706416558269),(1655,129207314784410),(1656,599232499111764944048062873743),(1657,69823878784448976383066262),(1658,9335174027362258616537),(1659,118210788769881),(1660,1878064273109434418),(1661,1441220604195102737),(1662,120410684416142),(1663,100615448510550),(1664,73148092724475682144600210),(1665,599229175598864247485581377675),(1666,117659959222411),(1667,824243403734728790),(1668,873799495061913738),(1669,1139531665762648237),(1670,9298249004114326233178),(1671,8634058074443668545626),(1672,38689869402176441069002778),(1673,9335174031210079281335),(1674,120409074057386),(1675,1562800753113382926),(1676,103366643761291),(1677,133055739748507),(1678,9298276039463032791218),(1679,102816753819818),(1680,76473487157030168680571050),(1681,995415378779332754),(1682,1053962723422060682),(1683,792729753094504583),(1684,833262149740863630),(1685,8523220012604440264838),(1686,1099011912761753775),(1687,616567590367932118753854750924),(1688,968389380350853254),(1689,1860038328519835662),(1690,2535600817310809674953263623241762),(1691,2744631),(1692,55919534564749182701256838),(1693,96217066496016),(1694,73148055835466941607329927),(1695,118209245298823),(1696,986406528444915883),(1697,9187577545776107536564),(1698,968374534997622918),(1699,968374537145409671),(1700,950362337122140307),(1701,136903627686038),(1702,8744783630964809621698),(1703,118210855911559),(1704,73146948904731627220058258),(1705,72544183298063618205401254),(1706,8929278042715825545322),(1707,1135040155125456912),(1708,8929205985121787617370),(1709,16175153379),(1710,1974499),(1711,1139547611231781052),(1712,8486321992267675230262),(1713,9335151511563211866284),(1714,1139513522210095274),(1715,13577348635934797389871),(1716,9187564045973885362352),(1717,9335115476166841483452),(1718,74962293209714411527602344),(1719,8892357585203820658882),(1720,9335174027362191507637),(1721,2810159),(1722,599232500292505206097326964883),(1723,599232500292505206097327055048),(1724,131957033476281),(1725,124825538748690652589318155),(1726,13355929156955920621615),(1727,1508732266602610702),(1728,76171477315281164491440278),(1729,15200693639618360639505),(1730,891813343278465159),(1731,7158165463545855164550),(1732,1089987120784113843),(1733,134704335896755),(1734,1612345848116207654),(1735,76171514204273412153311448),(1736,986394982230483078),(1737,1103483076057931942),(1738,6752183951195412414550),(1739,986403780873633931),(1740,8597218685024632193218),(1741,8486475169636828758150),(1742,284755831186615783449415794710),(1743,7932942225440269975638),(1744,1121514518809747640),(1745,58639839069350577686372486),(1746,8412710713540292042946),(1747,995414826875084854),(1748,14630510679),(1749,1053963273782313164),(1750,576512433309745181),(1751,9298276039463032750258),(1752,73146875099735434166681735),(1753,563013731270197277),(1754,76169189346985196162318365),(1755,13208386729564038815782),(1756,981886983415644295),(1757,18777556488058129388781529378379333666),(1759,119860794843274),(1760,851281496925184150),(1761,8486470646242636619910),(1762,74055635513298410416554126),(1763,599232499111751435999570624679),(1764,1135033558256771143),(1765,101167351849095),(1766,15385147569556775731260),(1767,75264635363083714307678375),(1768,1094498966211616915),(1769,133602945056915),(1770,75264635363083714307678358),(1771,7158160953349493571718),(1772,8855225365589321138288),(1773,9298276032309361516649),(1774,1099011915244781735),(1775,1121530463808970936),(1776,69520023853914703256535174),(1777,7158165463547801387146),(1778,9187523484988258820246),(1779,9150675058121249792105),(1780,9150639029324163661929),(1781,9335151500564874297516),(1782,1116991675178483832),(1783,878302542450212950),(1784,9298249001915302977622),(1785,1089997561311977543),(1786,846779546229465235),(1787,76171477315281164759933111),(1788,1139543211641372845),(1789,5111781311830583955540573393682601),(1790,13651113095330339184727),(1791,76473708765689468830515373),(1792,13577366650333239312401),(1793,73450729886136926427553966),(1794,1135043461781430389),(1795,76171477310752275358351477),(1796,465521978879489530049099808910),(1797,124806650757288),(1798,8412557571359201657000),(1799,564559297457987292910505246854),(1800,1135041812513841332),(1801,133048558297169),(1802,9298249016208954138736),(1803,9150675031733708955702),(1804,15705333935),(1805,113643749955257346237980728),(1806,1099011914909573335),(1807,1094495120471548039),(1808,15680295474736128458800),(1809,1094478076094898346),(1810,1094477526137757831),(1811,68915671629080378624761991),(1812,76473708765672976156090523),(1813,136903225057464),(1814,9298262511619103187123),(1815,1878064824006230066),(1816,626472622208523650349258932401),(1817,284758551638698846532672381015),(1818,968375087236792467),(1819,69823878640316744065187990),(1820,4612231017210527318076),(1821,968375087236694151),(1822,1612345298024849446),(1823,9298280542513306992820),(1824,11437499272096421175318),(1825,1121521114201645228),(1826,1139513522210095258),(1827,1094495120404078731),(1828,14831837208),(1829,38687840089184949303033870),(1830,833234658325659677),(1831,4612194982366260994065),(1832,1103483621920702493),(1833,98967590600728),(1834,34760565385583354886971479),(1835,1139547611231748280),(1836,76473745654671270796083376),(1837,1035926881885814886),(1838,2170472873464402218495466168180754),(1839,9150620988537844391975),(1840,8966144560948835467414),(1841,8966167083895043580058),(1842,1094495120404390089),(1843,233104854622302),(1844,38687840089184949303066662),(1845,1139544311555645621),(1846,1441222257086529583),(1847,11437247068317056942099),(1848,14905496164052754554914),(1849,7158165463547801428106),(1850,16711983320),(1851,827014676889007141744320053262),(1852,16644964481),(1853,124806113878154),(1854,4612194984015461482513),(1855,13761780040724289822754),(1856,2434178864865948503441732438204450),(1857,891350682082698669771368816679),(1858,1010195646232350740450671951938),(1859,411078048925814595148352666896638757109794),(1860,10067492891),(1861,1657395039200673809),(1862,117653516001335),(1863,8966135553199758000274),(1864,517286689427102108695301729244003095109658),(1865,117659489140822),(1866,563012082136997935),(1867,7895782975982809866288),(1868,117570471139428292293156874),(1869,891425031574052344718489354278),(1870,117653515935791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224a542c14f19cd 0x225256cc8910ad2 0x159444a4ce78ac6 0x224c0d081e7040a) (w 0x103c2ce4dbd896e 0x1d1c258840f8b32 0x3a7e31886390cce 0x339a750c4b708e1)) (q (w 0x339e01384dd09e2 0x90a751c19903cd 0x339c1394243815e 0x6644b188f11476) (w 0xc1473486ad033e 0x223443188931d3a 0x28ee0a786290fe6 0x339e0d08e9d1cd1))) (q (q (w 0x28ee0a786291476 0x28ea752ce9d19c9 0x53c3148ea50452 0x3a9616f87ca9477) (w 0x339c4494a3b9476 0x28ec44886290ad2 0x9440e889912f6 0x149a673c84f106e)) (q (w 0x18d437e84b3077a 0x1ab438a8d7b120a 0x89c11483050cf6 0x15a44498e9d077b) (w 0x218c673814d028e 0x224431487f3111a 0x207444c897b1476 0x12ce4278837004a)))) (q (q (q (w 0x24ea33dca3b15b1 0x18a4259867b0342 0x9440e889912f6 0x213c752884f106e) (w 0x19ee74688368967 0xef437ecea11125 0x39a40a7814d1122 0xef641b87f310c6)) (q (w 0x392c6de83bf1121 0x265c25683bd028e 0x1fcc44688630436 0x24144788901106e) (w 0x22420a3c3050d5a 0xef60a781a10dfa 0x20dc0a38ce5057a 0x51e18286ad0d3a))) (q (q (w 0x225410d8d5d132d 0xaf41de826e877f 0x1ab44b1869d077e 0x19ec0a3862b0606) (w 0x12d441b884f1d4a 0x9440e84b31d3a 0x53c0d08ad8828f 0x258c34e8cdb057a)) (q (w 0x207474e83030d5a 0x3a3475288370452 0x20dc4278147112e 0x12f42764025804a) (w 0xaa431941478ad2 0x68415e43bd854e 0xaf404d824a877f 0x16c45c6424b8582))))) (q (q (q (q (w 0x2d0412e841c8967 0x98412f8614896b 0x1bf6257859c8cf7 0x175428a83750bf9) (w 0x514142493b983e 0x25ee11b8bca850b 0x17a42f784110b89 0x17165df854c8823)) (q (w 0x149a51dc39d0a99 0x2b662578afd146a 0x3a6a5c6c4ef1cad 0xa025dfc6390e26) (w 0x24f260fc25b04be 0x3fc0818cff1b62 0x3a941844ce5804a 0x2ab41604ce78c52))) (q (q (w 0xef44cf4aad9d4a 0x223c2ab855914c6 0x356c5a54d7b90ca 0x56c40d4b4b8ac6) (w 0x36f603e87849ab7 0x392e170862513e6 0x207444981a10d22 0x39a644d85670ac6)) (q (w 0x392a750c2110f09 0x207444981a11d3a 0x213c44d85670ac6 0x226c5fa884e9d4f) (w 0x3a9e75388951d42 0x224c31e83d50f09 0x88412b4ea98ad6 0x10c14e85c10172)))) (q (q (q (w 0x191c330868d000e 0xe941e183870d92 0x13cc27a815109aa 0x7ac048808f0afa) (w 0x189403e83d51d16 0x266448086b105c2 0x1acc32689c30d5a 0x67c0cc8785183a)) (q (w 0x224c2b488911c96 0x118c3f9888d10c6 0x1acc4e18ea9103a 0x392a003c957183a) (w 0x3aa440e80070342 0x3a8460e86b31386 0x226c7538e69112a 0x18a474b4007909e))) (q (q (w 0x3a5a021c84f1132 0x66644a80b98c56 0x190c55642218ace 0x225c25785270e3e) (w 0x224c5a5837f0342 0x15942b18d7b1122 0x213c4458007004a 0x10c110881d0332)) (q (w 0x22547508199909e 0x3a7440e42218ace 0x6660cc822104af 0x159c110cea11129) (w 0x149a021c04304ae 0x17d41bd8c490e3e 0x174c2578d6f17de 0x184c0d082d9112e)))))) (q (q (q (q (q (w 0x224444986191556 0x15942b18d7b103a 0x213c432888f0ace 0x213a12bc491004a) (w 0x10c12b88950172 0x27ca05cc0070332 0x95e0d08dbd1d4a 0x17c425543879126)) (q (w 0x35ec72c86130b0a 0x2e40fd822110ca 0x940cc84910086 0xe1c40e4043800e) (w 0x2e630e85670ac6 0x270c0ccce8b0f09 0x339c44886b309e2 0x225430e8569070f))) (q (q (w 0x15b41c343a58172 0x95c40e43878c3a 0x18741d28893070e 0x213c02180b9112a) (w 0x339433b8a2484af 0x257c1de4387912e 0x224a1d2c5c91cae 0xf0a1c3c56b070e)) (q (w 0x12ac5f783cb06f6 0x224453184d507be 0x7ac449856917e2 0xe1c40e8dbd1252) (w 0x270c0cc84ef074a 0x24044cc87151396 0x3a9418486ad0d66 0x255c24882571132)))) (q (q (q (w 0x219444780b9112a 0x18740038025109e 0x159c34840078086 0x1e02180070442) (w 0x1aca021c1a10d45 0x16cc3ee40b99c42 0x1f40f441998fb2 0x95e0ea82fe8443)) (q (w 0x249a1c3c2031419 0x287c16b43a585b2 0xc5421843bd85a2 0x83418543c38622) (w 0xbce35482f28b83 0x1c5c323c3451411 0x168c2d281928cc3 0x1a8e5f5859a8cef))) (q (q (w 0xaba354c4211c59 0x1dca364c9050d5a 0x1e82427c77d052a 0x26a2493c9fd18ae) (w 0x4c3504a1f840a 0x17243f046a18286 0x201e40382ce944b 0x1e4a33cc8bb0cf1)) (q (w 0x1f44f94aad80fa 0x202a5f5c2031697 0xbdc6fc4c4987ce 0x1e5414b877c98af) (w 0xc24183820319cb 0x1f5c17888da99cf 0x36f6102862e9af7 0xc54433880b10ed))))) (q (q (q (q (w 0x11a404e862c9bf3 0x20403f83b708da 0x53c6bf852c876f 0x388610d869e9aff) (w 0xa1a67ac55719e9 0xc2c0a28e4b8516 0x14142ff4e5783d6 0xc1c48f8d7a9cb3)) (q (w 0x4c7068e449cd3 0x3400b8ba09c8b 0x1f6c17888e09743 0x3a762e985fc9d2f) (w 0x23ba500ca0111a5 0xb7c3ba48ef85ee 0x2f061b28bc09d43 0x3a96314820516c9))) (q (q (w 0x17f250fc62b143d 0x1bac2344ea79c5a 0x3aae1a285509d53 0x3ab637d81670259) (w 0x1af2757c14f1b19 0x17fa758c0150032 0xa5c6f64a47948e 0x5c3604eb398f6)) (q (w 0x254275ac013001a 0x3ade44e87f710ce 0x201445a887b12a1 0x3aee2e68dde9d73) (w 0x17ea75ec3e113c9 0x37941a145a18b42 0x2b7a6f2c5ff0bf6 0x53c6db4c5598aa)))) (q (q (q (w 0x2374349885e9d7f 0x1a4e44188bd11a6 0x215c42d8e1b10bd 0x217c0d088d29d83) (w 0x3b1613285a89d87 0x233a763c3dd1015 0x10f2764c85b0342 0xe34098443d8886)) (q (w 0x343fc4ecb8636 0x3ad2766c0170026 0xd144634eb5916e 0x3b3644f8ecc9d9f) (w 0x1e1a5d0c78b1741 0x307c40d4ed180fa 0x22646f886089da7 0x1fbc4cb4ed59136))) (q (q (w 0x110401d8cb09daf 0x13842d04ed9850e 0x3b6e63f876a8b43 0x3b7646d8acb11ad) (w 0x3b7e43081a111a9 0x3b865ac81671b29 0x23dc5ac803b1995 0x3b7676e88d89dc7)) (q (w 0x3b963f7800d14f9 0x4c0a1800d1c1d 0x24fe482893e8287 0x17243358b570b4d) (w 0x2d062e48b409c1f 0x36aa773c4f1127d 0x186425d855b0832 0x245c3084ee98c2e))))))) (q (q (q (q (q (q (w 0x371c40d4917840e 0x38544f34dc79662 0x3552775c8d7119e 0x14ec57f4d558a76) (w 0x42e004810a9ddb 0x3422777ca4f1149 0x3982778cd8702ce 0x3bce1fd81031372)) (q (w 0x22277ac5a509d9 0x184044405d80ba 0x2dcc5818ee09def 0x2c0e06c843b084a) (w 0x398a5b9c07d0f29 0x47c7384e638996 0x37be00a8dee9ce3 0x14b26cfc4251b3d))) (q (q (w 0x18ac745452d8942 0x37d60538df49d17 0x247a380c2330e01 0x189c5a1491f8c56) (w 0x2cfe24b8b3e9687 0x3702615c3331855 0x130c03d4dc184be 0x37fe09e8dfe80f7)) (q (w 0x301a586c4151619 0x13142a44c078242 0x34d60928d348a93 0x1712232c31508c9) (w 0x127473b45c5898a 0x10764df841c9cef 0x12d26fdc1391bf5 0x127c1db44b5937e)))) (q (q (q (w 0x2fee3158bfa876f 0x318a6f7c0191bdd 0x173c59f4c63893e 0x30ae1b78c2a967f) (w 0xe1a69ac4c71a69 0x12746ce43878c52 0x2d963148b64893b 0x6e23aec6230eb9)) (q (w 0x18468141b98aa6 0x375e06a8dd69b3b 0x3b8646c8eeb118d 0x101c20b8335181d) (w 0x31044314c0f9a4a 0x367a775c31110fe 0x36408b81051a7a 0x2eec01a8ca69a7b))) (q (q (w 0x329e20c86129777 0x3b6277cc1df0add 0x36726c4c2831b12 0x12442554efb8022) (w 0x3bfe23f877a9dfb 0x169a780c3d50efd 0x12bc24e4f03863a 0xe461c88c289e0b)) (q (w 0x376a783c0f70fb9 0x2282784c93f1596 0x3c2e2178c3f068a 0x1e5a786c53b1685) (w 0xf542964f0f80fa 0x1e544658b731e23 0x24761ea891c9e27 0x22821e1c3c310c5))))) (q (q (q (q (w 0x236278ac7d301ee 0x8ec0954f139e26 0x3c6622687b49e2f 0x24fe49f8f091bcd) (w 0x3c26448844d0f61 0x182c30384870331 0x3b720ccc6071ab2 0x39c2f3493f927e)) (q (w 0x194447d80910bd2 0xf5430887350e5e 0x16cc25787369ab3 0x3b7606c82828e6f) (w 0x2f4c20985bb12a1 0x25461738c610c0e 0x2c6a630c3fb08f1 0x3c6e1fd8b3b14be))) (q (q (w 0xd8a6adc1391ab5 0x81c48e43639736 0x3c761fd8474923b 0xa2278fc37f13f1) (w 0xcea77acd791dea 0xdfc3204bd797ae 0x3c8e50e8c629e43 0x1992755c4af1d55)) (q (w 0x124423a4f25816a 0x28b616c8a2c9e4f 0x2d9a4c4c0d31311 0x7cc5724f29854a) (w 0x34b46fb8daf13d2 0x7ce196823d016e 0x2bdc37d87011b5d 0x29ec54a4701847a)))) (q (q (q (w 0x4043804a7b847a 0x3cb61c6856e9e57 0x3cbe40088771735 0xcb40968df71b0d) (w 0xa240578b589e63 0x3a3c307847a9e67 0xb5c37d806715d6 0x391279acaf705a2)) (q (w 0x3cd279bc2d305ee 0x6bc7224f35847a 0x4479a4e459e6e 0x65c16c89f29e6b) (w 0x4a279bc2d705a2 0x3ce616982d10476 0x3cee08080fd0d95 0x1b0266fccdf0611))) (q (q (w 0x262a79ec10101fa 0x104279fc0ff19fe 0xc1c18582551cfe 0xa1c2c7828b0bd2) (w 0x15440a284c116b2 0x95627888e9136a 0x1cbc35b88f111f6 0x16aa397c7350e56)) (q (w 0x21434348e987e6 0x8fc20085ae9cff 0x3f408086f69e83 0xcc420a8d9a9e87) (w 0xf9c37e4d9b8812 0x30fc6f9842e8dfb 0x366e6cd8cb09be7 0x32c22e0c2a30b81)))))) (q (q (q (q (q (w 0x23dc2d74f4591ee 0x1ab450a4f47847e 0x446814a15920a 0x29045398f3900ce) (w 0x313e6278f389e93 0x3ce6008838d1a05 0x3d2e169805f0d0d 0x1aea7a6c12b17b1)) (q (w 0x97464146bb815e 0x1c063808f309907 0xb4420087291849 0x3cd27a7c23d0e02) (w 0x2a6c2b18bd91c8e 0x18408e4f35847a 0x1c047a78a289ea3 0x28a60818f3e8e03))) (q (q (w 0x28a279fc56714f9 0x97c17c4a29884a 0x37460558dd09e9f 0xa127a9c4af1911) (w 0x3d2c7a442858516 0x1c0679a87009e97 0x304a1f5c3eb1d79 0x3cd64ab8ebd88b2)) (q (w 0x4147aac4a1000d 0x3af675e8f351eaf 0x37aa4f0c61d13c1 0x17242488deb92be) (w 0x2ff459a8d6a9e6b 0x2d627accd6f0676 0xb1c1444f5b8016 0xd3c73a8f591eb6)))) (q (q (q (w 0x10fc23983f10076 0x36c22c843b1c3e 0x3d6e75e800f1eae 0x1de45944f5d92ae) (w 0x346c2048b2b0832 0xec1a78b6f152a 0x116421d843f1cea 0x3af47ad8f5d01b6)) (q (w 0x13bc7454ebd8016 0x33bc5548a631b1e 0x3d6e5528a970ac6 0x3d760058009181d) (w 0x65c53982f71eb6 0x1acc48089c303d2 0x2a5c006830b0d5a 0xaa454a8aa70d22))) (q (q (w 0xcc043828b054e 0x35408e80771b96 0x3d5475e800f0c3a 0xcec04a8a269eb7) (w 0x10fc73a83f1069e 0x3d6c06d84590876 0x255c513cebd001e 0x10fc01a8d069eb7)) (q (w 0x36a47ad80db08b2 0x289e0048ebd144e 0x11e475ecb0d080d 0xbfc2b184911eb7) (w 0x24040f4819714e6 0xabc7ae82030d5a 0x277c5328a95154e 0x372c01980870516))))) (q (q (q (q (w 0x3d54082811d00ee 0x354513800b0c3a 0x24e46604f5d954a 0x12bc58786ac9273) (w 0x1f6c46e82df1982 0x68449c4b0f8c3a 0x37de6fb8e249273 0x18646848a6505f1)) (q (w 0x297c52985dd15e2 0x26e452a845308ae 0x387c65b8e1d1592 0x289c007800907f6) (w 0xfc45f34cb79eba 0x3c52f8b21087e 0x2d6408286869ebf 0x36c0058163010e))) (q (q (w 0x3d8e01d843e9ec3 0x32dc7ae8f610add 0xbc46214f658df6 0x36261588d889ecf) (w 0x1ecc3dd89a70e6d 0x1cde30e87a30f6e 0x3da642e89e30fb1 0x3dae43089e30fb9)) (q (w 0x27be30e8f6913de 0x27bc15287370f61 0x20b41018b0e8e6f 0x217c46588d31402) (w 0x27d43c94b0f8f2a 0x217446888df155a 0x1e5c03e83b89ed3 0x1f121dcc86111aa)))) (q (q (q (w 0xee462182e105e2 0x26c462143b99ed2 0x27fa7b6c82b105e 0x215c46288cd0342) (w 0xa0c1458f6d0772 0x14e458787370436 0x84c7af8d6d1876 0x115c6c4813d0282)) (q (w 0x3b423984a90886 0xec34383dd087e 0x33c40a2815f14aa 0x36c513800b16b2) (w 0x3d942b386fb196e 0xeac2c647379eba 0xac423d81910726 0x273c4ef84a50952))) (q (q (w 0x353c6e5843f14ca 0x159c39b8105023a 0x36c51380091eca 0x35e414347379eba) (w 0xfec25e84ed0aca 0x59c5b68c1306a6 0x1cde7ae80db0e6e 0xfec59d89b91ebd)) (q (w 0xa2c16c830493ff 0x65c5ac828714e6 0x1a140f581e9028a 0x1f474587350d6e) (w 0x22bc45b878b09e2 0x2c30e88bf1046 0x27fc7b08a49144e 0x208e7ae80db0e6e)))))))) (q (q (q (q (q (q (q (w 0x27ba4f0c9a713c1 0x278442f87a3054a 0x7ac03e8d5693c3 0x1ab44808f6d0bd6) (w 0x187418586b111f6 0x1f44e449ef9492 0xa2c4f78795105a 0x110c4f0821b0506)) (q (w 0x3b8c5ac843f028a 0x2d8c076810507ba 0xcbc19a8cef1676 0x3d8452488231ebe) (w 0x27fc513800f0016 0x158c7ae80db0e6e 0x1cde39b85690e6e 0xfcc5f3482392ae))) (q (q (w 0x3c52f8b21087e 0x27be5b7868693c3 0x22824ffc8230e6e 0x2a544f74be7893e) (w 0x1cdc2b78163010e 0x3a2a4f7c82301b6 0x2c5dd4cb789e2 0xb2c694800c9777)) (q (w 0x378c6a38a650466 0x2eec34389ff0ade 0x3c005800913de 0x208c06d8737144e) (w 0x2c124f7c7371502 0x22926bcc32f0aa6 0xec67b4d89893e 0x2a4454a82a516ce)))) (q (q (q (w 0x2a2441180db13fe 0x2d9a67bc737144e 0xd4145843f0886 0xcbc0b58cf71b96) (w 0x27846c48a271512 0x33de39b882301b6 0x58c0438a9513fd 0x36c39b8be719ee)) (q (w 0x33de39b8a811046 0x2c841c883350811 0x29345a184430a72 0x1ac435988fb1386) (w 0x292414582cb0616 0x34f42b58d090512 0x2f9c6c4868713fe 0x27bc67b8bbb1512))) (q (q (w 0x3c00580090c3a 0x208c06d8737144e 0x57c2e8800c93df 0x2a545758df714ca) (w 0x36c51389ff1c4a 0x35f442845d19046 0x17bc24f84d31146 0x240438a88fb03d6)) (q (w 0x187418586ad0d62 0x35f624f878699ef 0x14e467b8df78406 0x3b944e781910b1a) (w 0x2f9c544832f02d6 0x8dc54a828b00ee 0x10fc2218dcb14ca 0x17440198289006a))))) (q (q (q (q (w 0x36c4f083d70df6 0x27bc4118737144e 0x174637d85d1010e 0x27da67bc49f1a19) (w 0x22ac45382af139a 0x38a424f861d0f0e 0x297c3768b2107ba 0x86c544800f0c3a)) (q (w 0x1adc1578d7c939b 0x33dc7b685eb0ea6 0x163459085570886 0x273419a83d70812) (w 0x6242b3803d069e 0xb1c3f78191031e 0xa24532828b0466 0x1a1c4ff8d3d1a12))) (q (q (w 0x2a042e88bbb1512 0x3c00580090c3a 0x208c06d8737144e 0x17464f7856313de) (w 0x3c0048ef51de1 0x10241a9816701b6 0x2c39b8c1308a6 0x159441185d116da)) (q (w 0x269c1df45d18ba2 0x208e6da87c48e6f 0xb5a4e6c4a119fd 0x15bc7aa89ef8366) (w 0x3d524ffc9cd0206 0x263a4ffc9ff047a 0x27fc2b78a990206 0x27fe2e886fb1e82)))) (q (q (q (w 0x289e0818af71ea9 0x15ac53e49cd939a 0x2db62e8823f15ef 0x27345b68a271531) (w 0x32c24e6c5d113fe 0x27fe1fd85d101b2 0x289e41189a70da5 0x23a24e6c9ff1399)) (q (w 0xa945d948e98b9e 0x255a4ffc61d09e2 0x12aa5b6c9cd01b2 0x114c2ed4bbb92aa) (w 0x8fc1ff85ae8bb7 0x2de42ed85aa9a1b 0x176e11f83ff181a 0xc1c47f8ea10efd))) (q (q (w 0x18742b789911b6b 0x29343a986b71c53 0x11645448a91054a 0x36546c48be70886) (w 0x36a44ab8cb107fe 0x1d4e4e685d116da 0x5141438d290561 0x38a435688f1136a)) (q (w 0x18c4bd8a89054a 0x2144c78c051a5e 0x2f9c255856f1c92 0xffc6ca83f31b12) (w 0xcbc19e8da91962 0x1d4c21f835919c6 0x2db44e689570ba2 0x2a24794816a8ea7)))))) (q (q (q (q (q (w 0x38a6221845908ae 0xbe40a28a65050d 0x14e44788615136a 0x1cbc1858b430d5a) (w 0x18046978a89054a 0xd64602832f19c6 0x38a421f84ab067a 0x8dc2d18a911492)) (q (w 0x18742b58a7b14fa 0xffc1f98d8917ce 0x17445b689571962 0x10fa3a9c753139a) (w 0x1d4c49983590952 0x27342e88b6d12ae 0x1bec2d28af68ea7 0x2db44ab8cb10ea6))) (q (q (w 0x2f622d2c9cd0ba2 0x1d943af47538476 0x440848d02939b 0x2db6680847c95ef) (w 0x3ba2659c0d31965 0x2ed42af813d03b6 0x34062488ad507e2 0x144c681c04506f1)) (q (w 0x34be22c8e748a27 0x3342714c38b08e9 0xa945134ea187ba 0x17a41088d56944f) (w 0x13c430e82a513fe 0xc7418c84389dc7 0x76c3b38ac29dcb 0x3ba62488a9f027a)))) (q (q (q (w 0x2fba1fcc0ff07f1 0x2a6277ac3350756 0x2db66428b6d0206 0x3ba477a852b0abd) (w 0x16942488b6d153e 0x14ac6084ee98ba2 0x12ac1d38b45176a 0x16942488b6d1dd2)) (q (w 0x128444c452b8ba2 0xff4030898a9dd3 0x28a4658811d08f6 0x1aec6924f2981b2) (w 0x184c54c85f501fe 0x298c5f883ab0716 0x12445b6896d12c2 0x33c52e4f5d8ba2))) (q (q (w 0x15ac52eca990112 0xf7c1d38c11071a 0x2db42958f5d0956 0x16942e884911e52) (w 0x4c41588d8687bf 0x16947ad452b826a 0x3d6e2e88a990206 0x3d7619783a715f1)) (q (w 0x1ea42788df11ab1 0x84425088911132 0x3fc08e8077154a 0xf7c2d2861d019e) (w 0xbfc7a44d599552 0x128409c8137000e 0x169425284a70a26 0xcec081835b07be))))) (q (q (q (q (w 0x547ad848d091e 0x2a5c2e88d591532 0x4dc5328de08a27 0x332c53e8f4b193e) (w 0x32c41fe852b1cfe 0x109406c8a291bde 0xf7c2d285d10a26 0x1f2c5d8889a8a27)) (q (w 0x356655484a107aa 0x35626f0cc2b07b5 0x365c5318d8f09de 0x540818aa51d7a) (w 0x3cca6acca971532 0x15ac0fb8d2511ca 0x33c07f811d0112 0x16942e88d590022))) (q (q (w 0xd626acc51307be 0x39d421f83f1153a 0x356406c84591962 0x16942e883df0a26) (w 0x23244d68c4287bf 0x10645fe4513919a 0x356630e8db4953b 0x2b414481f70d0d)) (q (w 0x32c46cd80af11ee 0x16941ef895701b2 0x1c047aa41f78ba2 0x23dc6088a990206) (w 0x25842e88ad5082a 0x7dc2b3856312ae 0xf7c1978b7c87bf 0x16960818a0287bf)))) (q (q (q (w 0xf7c531870194ba 0x17442b384a512c2 0xf7e54b895703ee 0x3d52501c2f112c9) (w 0x17447a08a991e56 0x357425589570922 0x3b5252ec1f707be 0x1abc4bf8b7d8942)) (q (w 0x4147a482d90612 0x174430e8a5d1eaa 0x12ac4ab849108fe 0x7dc1ef85670d22) (w 0xde4593804494bb 0x6454c4d8f8a16 0x363c52e4db5802a 0x12ac247848d0676))) (q (q (w 0xd6c4ab81f707be 0xf7e2e88db5152e 0x128444b8cc51131 0x86c18486ad1396) (w 0x3d547a482d705b2 0x17e43098b6d00ce 0xf7420c83f70206 0x16041fc8ad51532)) (q (w 0x158c2b386910b0a 0x123425483d70c3a 0x36d454b83df1516 0xf7e4ab81f70ba2) (w 0x16341fcc36d06b1 0x327c650843f03b6 0x29f47948491094a 0x17c0428cf114e6))))))) (q (q (q (q (q (q (w 0x32cc1fd86871b2a 0x32c421281f71452 0x1a461ef85d101b2 0x22aa52ec49f10a1) (w 0xb7c5a54cc5893e 0x1e1c3e681a11bee 0x127c4518851103e 0x159c47b8d9b14f6)) (q (w 0x32c40fb861d0ac6 0x1a441ef85d101b2 0x128c7948a808d23 0x3646f7843f14be) (w 0x1a441ec83d706b2 0x17440fb83df084a 0x247c102895a83ef 0x19c54d8ebc87bf))) (q (q (w 0x2c345688f5d0726 0x3d54082847908f6 0x255c0fb856d0ad2 0x17442b687008d23) (w 0x298c380c95703ee 0x36d454b84ab0d22 0x377460f48f78ba2 0xb440d782ff1566)) (q (w 0x15b411e8a871536 0x2df2543c1050ad2 0x255c248847f0c3a 0x2a1c7a482d91292) (w 0x2a9c1028f55020a 0x7dc2e8861d0ada 0x23dc4ab84911552 0x29a45438f549293)))) (q (q (q (w 0xcec4a4845f0a0e 0x23dc248848f091a 0x36d454b895703ee 0x23de0fb85650ba2) (w 0x11ea4a4ce291b55 0x1a1c543c56d1dee 0x17440fb88f71452 0x50409d82b09567)) (q (w 0xd34275833b050e 0x123c24684a5087e 0x7dc06c8def1566 0x3052559c8f7084a) (w 0xcec1a6850711c6 0x3b94248848f091a 0x2acc22c8e751656 0x3cda559c8f703ee))) (q (q (w 0x367c11e807700ba 0xbe202ec5d10c3a 0x184c30b855b1b82 0x15740df8eb68ab7) (w 0x15c5a5c3b5093e 0x2d2a02bc39700c2 0x15c343806500b2 0x176c2de85bf14fe)) (q (w 0x5ac02e855b198a 0xe5c22b80d90ba2 0x2a042128def14be 0x13f42f585b10ad2) (w 0x1ac447d85ef09f6 0x7dc2b68a490616 0x2a4415284430c3a 0x2cac5448d890956))))) (q (q (q (q (w 0x4ba02bcab311ee 0x1e1a02ec6b90336 0x15f42adc49f07aa 0x2a7c5a5c5390bb7) (w 0x270c2f5805719ee 0xc2c35886b311f6 0x362430e856d1492 0x2a4415281f70886)) (q (w 0x23dc5958a890956 0x18fc42840579566 0x2df624f83d51146 0x10ec0088ad11605) (w 0x34ac1444b0381b2 0x8f4080898499e3 0x2df46c449859b3e 0x440578cf096fb))) (q (q (w 0x346c20b84090d0e 0x7dc2e884a50876 0x15c47b8ab301b2 0x15a44c28b7c99e3) (w 0x33c46068a7f1afa 0xd344aa8cc50ba2 0x37bc06c84a5087e 0x2a040fb88f7084a)) (q (w 0x1f3202bcab300ae 0x2b5c3ba48f7893e 0x33c62b281f69567 0xebc54f405780ae) (w 0x11ea695c45914be 0x129c4c48d9500c2 0x174451486870952 0x363e21280d900ae)))) (q (q (q (w 0x10226cfc4a900ad 0x15b42b48b03168a 0x363c6cf843b00ae 0x2c0e67881f701b2) (w 0xe9c5a285691821 0x7dc2e88cf116da 0x129c581895700ae 0x28a46304b0380ae)) (q (w 0x13b413d811c96db 0x17e4081859f150e 0xdc41b48e2b1532 0x1c046d583db0802) (w 0x2db425485690d22 0x33c402b81f70ba2 0x100602b84a71606 0x362c5828b7d1989))) (q (q (w 0x35f42b484eb0512 0xfcc4c2833b166a 0x3034499843b1b2a 0x2a044ab8d9f01b2) (w 0x37bc58180570ba2 0x7dc67884011b52 0x7de30e8c3280af 0x181a200c14509d9)) (q (w 0x2b522e8c61d13a2 0x2cd468046919712 0x65c6144701976a 0xb0e1d38b350586) (w 0xcec3a087551265 0x16cc11482c313ee 0x1c0654587008587 0x2caa3aac2111765)))))) (q (q (q (q (q (w 0x27464b083fb0d22 0x115c45f88850675 0x11647724a9988b2 0x27d64fa88309607) (w 0xee2289c5131195 0x20b21dcc693029e 0x27d440a46939eda 0x15c42488410efa)) (q (w 0x15c3be881500fa 0x144c1dc8f6c93eb 0xee658789f513fa 0x1e8470b82f11699) (w 0x15c42488470f86 0x1f4c7b388cc961f 0x280c3ba4b4d9192 0x2d344e98d570f2e))) (q (q (w 0x232c4e9879496db 0x2c3c4fe869316da 0x296c21a811d00ee 0x159c2b283b9020a) (w 0x15c42218a5f1876 0x264c08a84768773 0x84a349c31d0636 0x4fc2668d6d0ace)) (q (w 0x84e34983b90276 0x1afc4a789c50d79 0xe2c36086f70df2 0xf5431f43b986f6) (w 0x2124420877d1062 0x35ec4b249c59086 0x1f448e4b6d9c2a 0x16cc1148860923b)))) (q (q (q (w 0x18747b685eb1ed2 0x247446c4b7d93ea 0x234c3ca882d10be 0x16cc7b5491d91c2) (w 0x3db42f58b7d1ed2 0xc2c35888fb123a 0x3b408289f513fa 0x24724faca490c3a)) (q (w 0x1ac416888fb0bde 0x4dc18582ff048a 0x13bc28c89fd0272 0x2a1c01984ed161e) (w 0x296c08e83fd0866 0x18742b78a4913ea 0x146625e844300ae 0x2db452688fd1ab1))) (q (q (w 0x247650c885e91fb 0x23f44fac8dd0fb6 0x4144e289fd0a26 0xee2289c05701da) (w 0x47423d83fd010e 0x14642b6851314b6 0x45464d43b98886 0xb7c0214513886a)) (q (w 0x1df440a883100fa 0x15f228cc7c31082 0x2ab47648cdb1e02 0x205630e81eb03ce) (w 0x20544158cdb102d 0x17bc2bd88d8902b 0x20540a284ed09de 0x24044b188fb1386))))) (q (q (q (q (w 0xc2c35686b10d66 0x15bc524851913fa 0x146625e80570c3a 0x205610883d513fd) (w 0x211c41f877d0f42 0x216a40bc0571086 0x2a1e46b87d71432 0x23243e98a1910ad)) (q (w 0x2c3c52689f4961f 0x2a1c6ac86b111f6 0x14642b6881713fa 0x11ec21980ed020a) (w 0x28c429c83ab15e2 0x110c52f85130772 0x38121dcc69308a6 0x1ac447d85eb12da))) (q (q (w 0x22fc3c58eb311fe 0x50409d813f116e 0x15c30e82130772 0x33a465542138886) (w 0x144c08280ff0882 0x84c1fd89b91936 0x33dc501421380ae 0x6453f43b9998a)) (q (w 0x28c2289c00f002a 0x23fc35989c31696 0xee46058d890422 0x2a2422984430c3a) (w 0x2a3c4fe8d7d11ee 0x2a042898a5f00ae 0x53c49645198426 0x5ac5f389f58436)))) (q (q (q (w 0x159c2b28d5d0b52 0x259435685b112c6 0x2a3c66282f115ae 0x2bca518c8f700ae) (w 0x2a1e518855716fe 0x3cba2edc61d0bb5 0x16f42df85db0a76 0x2c125becd7d0422)) (q (w 0x16c45be8cc51696 0x17bc2f584fd09f6 0x1ac435988fb1386 0x2a1c6c4821111fe) (w 0x27f42898a5f0a32 0x2a3c5408a891afa 0x110c02b861d0426 0xf541088b528427))) (q (q (w 0x25941838d570d66 0x23f45a645198c3a 0xcdc6778f1b020a 0x22dc5b388ae91fb) (w 0x15ac47e8a5f0dda 0x2584221861d0ad2 0x297c1fd8b3a8ddb 0x23f6229896d16c6)) (q (w 0x2372376c5630dd9 0xfec0768105123a 0x211c3ed8b3b19de 0x114c47e86ed1532) (w 0x15c109892712c2 0x23f62b48be68ddb 0x247635888fb149a 0x35f42b18d8911fe))))))))) (q (q (q (q (q (q (q (q (w 0x2a4414d82130886 0x1bb45448057151e 0x110c48e8ad68427 0x15c5478a910536) (w 0x369a376ccc51512 0x280c3e8491d80ae 0x1b2a501c8c31c0a 0x6444088891ece)) (q (w 0x280c529800f002a 0x294a543c4910886 0x12441fd832d1372 0x2a64724829b150e) (w 0x228a529c453091e 0x362429d8a87893e 0x2d2e30e8df89677 0x20066328a4f1001))) (q (q (w 0x2d2c4008a311b11 0x25942df85bd0772 0x11fc357897f0c16 0x1ac447d85ef05e2) (w 0x255466288f715ae 0x18742218a810a26 0x39245298a890536 0x36222f7c213123a)) (q (w 0x17bc37688018ac6 0x2a0428988f712aa 0x84e109891d14a6 0x14622f7c057124d) (w 0x1bb617889651aaa 0x27ac2be85b71b75 0x270c27e84fb0bd6 0x1ac43598bb311f6)))) (q (q (q (w 0x1e5c10888ff07aa 0x235440888871182 0x18745b686ed11be 0x12c45e688d08b6f) (w 0x174433386d90a76 0x130c2f084f10d16 0x16cc7098578923b 0x27ae30e85e91aaa)) (q (w 0x2e248ec8771239 0x28c610888ff07aa 0x1f5c3ee87750faa 0x2d3608a847894a7) (w 0x1b4a5a9c2130955 0x1f4470e82f11c0a 0xcec26484cf1186 0x2d4c23f848f091a))) (q (q (w 0x2db61098ee50bde 0x2db4248896d1775 0x355a5b6c2131dca 0x14642e885e11d16) (w 0x2d365a6843a8a33 0x229c5cd821f1e49 0x121c27e88670fee 0x18242f4844f08a2)) (q (w 0xbc430e8cf70772 0x1ac447d86af12fe 0x15c547829715ae 0x12dc6184b7d998a) (w 0x2d45f385dd0cca 0x17a463284f10492 0x122430188670fee 0x3314544861d090e))))) (q (q (q (q (w 0x219c3fb8c648493 0x16f42df849f1d16 0x16a22eecd891512 0x35743f88be713ea) (w 0x15c54785670aca 0x258c4bf860b1676 0x1ab435785b119ee 0x23dc1788ad70da6)) (q (w 0x15c54782970c3a 0x144c5dd8cc51512 0x11fc5b68a810426 0x156c4ff49f596a6) (w 0x158c2ee455b8422 0x1acc4bf89c30c16 0x2b5c3698d7d0d5e 0x15c54782970c3a))) (q (q (w 0x23dc178847f1512 0x144c5dd8cc516a6 0x27d45b68a810426 0xcd41fb8daa8427) (w 0x2a845368af893eb 0x2be61098a9712ae 0x11e2012c4a10049 0x29b457c83f71eae)) (q (w 0x84c4ab8a971542 0xcd420a8daa96a7 0x2a8453684ab15f2 0x2be61098a9712ae) (w 0x11e45b6c1050049 0x255c02b84ab082a 0x2d4c57c8bf10676 0x2a5c4ab8aa114da)))) (q (q (q (w 0x4d46d742138426 0x249c56b41358256 0x3446174af980ae 0x4d6096813496a7) (w 0x66630e82f10331 0x355c3cb8db30ee9 0x4d65a9813496ff 0x2ab25c4c07d13a5)) (q (w 0x53c4e984df095e 0x127e24f88a69777 0x27822adc55b1b11 0x2786199832f01ae) (w 0x302e22b8329026a 0x30be16f81a117d5 0x30bc52e807d18a5 0x2a1c3f880bf022a))) (q (q (w 0x15a42b68d89087e 0x2a3c30e8565069a 0x23dc4ab845700ae 0x40452e4c319afa) (w 0x1dc05f811d185e 0x53c4e98203197e 0x158c2b38a870fe2 0x23dc02b8a8f0c3a)) (q (w 0x2d4c4f08a7f0ab6 0x30ce6be895708ae 0x1fc415788f31775 0x18742b18567150e) (w 0x23ce6be8057151e 0x30cc5e2833d0ab6 0x2a446be8c3117ce 0x255c54484570bde)))))) (q (q (q (q (q (w 0x18ba2adc2130662 0x385430445ef8422 0x32dc5ddc8db1af6 0x1abc359897f1386) (w 0x216a618c61d0616 0x18ba619c8d71446 0x20aa317c3d505e2 0x30c45bf4b8f971e)) (q (w 0x314e40a8e149863 0x294c108862f1135 0x2a8c5528aa90942 0x3186250889a8c5f) (w 0x1f2a632cbeb154d 0x37343574c9b8942 0x128444b4ce99552 0x1bec2988ab499e3))) (q (q (w 0xdac3b5834d0206 0xfec70f88e31816 0xccc198832f00ae 0x2e244644c0b88ae) (w 0x1f4a5c7c5b3171e 0x1b4c17889b11712 0x36ca4d8cb7f171e 0x2e3e02b87c31c2e)) (q (w 0x34062b385651361 0x178470a89c31d15 0x2be42db86d30d66 0x2e3c6808a5305e2) (w 0x2e3e02b892716fe 0x15944178b891199 0x20be02b88490ace 0xde401b81850089)))) (q (q (q (w 0x13bc1a684ed087e 0xf546188bb3119a 0x2e3c41788db0422 0x249c5bf861d097a) (w 0x12ac605847f00ae 0x84c2ad84571dfa 0x26c46ed8e8a806f 0x1acc4bf89c31776)) (q (w 0x205c524830b0d5e 0xdc2b485630ad6 0x15c493861d16fe 0x3bf42558c0b08fe) (w 0xde109855b08ae 0x20b44658b7313a5 0x15c42385670aca 0x15a446541858f2a))) (q (q (w 0x3a2c5cd88d309ea 0x182c0c288d9149e 0x16e42dd897f1386 0x2be436986af0d66) (w 0x23743ca87db05e2 0xdc406888311c2 0x3bf4255847f1816 0x156c1ae861d08ae)) (q (w 0xde02b8213124e 0x1f441b89d31121 0x159c2b28aa70942 0x2e24448418580ae) (w 0x15ac2508817154e 0x249c0c2862f0ad2 0x2c922dccaa500ae 0x61455485bb8422))))) (q (q (q (q (w 0x12ac22189650c06 0x249c30e85b908fe 0xbc45528ee900ae 0x318457c86b31386) (w 0x22422dcc0371936 0x1d7c2b4862f8942 0x23ec2f58a4d0b62 0x187455488ff0d62)) (q (w 0x6147748057124e 0x16e42488efd0886 0x156c1978037154a 0xde02b8213124e) (w 0x1742109c2f1149d 0x15a459d455b85e2 0x16e64ab84590e62 0x16e453a8d5d0b51))) (q (q (w 0x17f456382ab04b2 0x1b4c4bf85b10c16 0xc1c23f8c050d5e 0xbc414a84591656) (w 0x2a446628a8f12ae 0x15c30e8a8111ee 0x3b9466345b9806e 0x333c55145eb91c6)) (q (w 0x17ac64d8c611552 0x15942b4856d1492 0x29cc655482d8c3a 0x4c417f86fb1c8e) (w 0x173415581371d96 0x368408a85f9156a 0x3b9457a836b1b32 0x15c1fd8e1f16a6)))) (q (q (q (w 0x123c2468e75105a 0x1b4a098c47f094a 0x17fc2fc828b0b62 0x20be7278aa8905b) (w 0xbc441684ef0a16 0x326c5528c610676 0x123473a81311542 0x4c623f84a5091e)) (q (w 0x2a924b2c07d1e6d 0x15c6334185830a 0x128625087a89363 0x26c425082950309) (w 0x2aa41088e00830b 0x1acc4e18aa5030a 0x26c4250829515ae 0x2db467741859936))) (q (q (w 0x318453181851546 0x2cac4b084ab152e 0xdc02b85b90262 0x4ec15589be8263) (w 0x14a42af41858282 0x18544aa813d0a16 0x33ac4b885130556 0x12443358ac70bf2)) (q (w 0x15c0c284a50932 0x2e342bd455f8b92 0x1acc79a89c304be 0x11ec1838211020a) (w 0xeac16c82951552 0x128453185390aae 0x255c5508aa51362 0x2cac2558aab14d6))))))) (q (q (q (q (q (q (w 0xdc0c2861d0abe 0x2f12098c13100ae 0x12bc26c8417067a 0x2cec60b8be715ea) (w 0x331424f8513150e 0x2a044ab8c1509de 0x157c2b48a428abf 0x16c4478897f0c16)) (q (w 0x2b5c36986ad0d5e 0x18746628c0505e2 0x23dc54084a508fe 0x392402b8a8f052a) (w 0x297408a8da28abf 0x279c1ee822906d6 0x2a04543856f19a2 0x272c5f389570a26))) (q (q (w 0x35f46c488ff0d5a 0x392402b8a8f052a 0x65c1678a5c8b73 0x9bc0f38cdb0436) (w 0x16e42b587f1029e 0x23fc356890112c6 0x183c4798d890422 0xdb45f385f90b62)) (q (w 0x2f14601833d069e 0x157c24c849712aa 0x2a3c4ab849f052a 0x15c54085131afa) (w 0x1e3a2afce49094a 0xbc452785b99d16 0x23cc745879691e7 0x1abc359897f1386)))) (q (q (q (w 0x15c4e28c331ab2 0x28e467548f394a6 0x271414a88f29473 0x35c08a856f1b46) (w 0x30642838ce3017e 0x392423f8ee514da 0x28e40c28c1509de 0x12942af8491091a)) (q (w 0x33a418348f380ae 0x29b417882951832 0x326c63089b11546 0x11fc30e88f31542) (w 0x157c2488e49094a 0x216a479c057030a 0x210a4d8c77f1d16 0x26c2521c77d1d16))) (q (q (w 0x259c322821b05a2 0xc2c35989c31486 0x191652480570c3a 0x1f0c3be8e4f1085) (w 0x15ac32282951092 0x141c67180bf022a 0x39247728a6d1832 0x28e40c28c1509de)) (q (w 0x15c2528491091a 0x20ba322c55f11e6 0x2a946308a6d1832 0x13bc3228aa11936) (w 0x129402b8185182a 0x4c401b855f0922 0x19160fa82d68abf 0x101c0578cfd15a2))))) (q (q (q (q (w 0x2fc47aa810508f2 0x255c550845d14c6 0x157c59584ab152e 0x218201bc131006e) (w 0x1f1442c885b0426 0x36246de87f08263 0xbc458d85650ada 0xcec66288f7082e)) (q (w 0x2a044ab83cb12aa 0xeb4251847f0a26 0x113c4f2455f806e 0xb6408980410136) (w 0x1fc430a814d11ee 0x331429c853d0b3e 0x18f42be84ed0ada 0x47c5f384c309fa))) (q (q (w 0x197432a89c3028a 0x32944ff89671766 0x23fc35786b10d66 0x84453f8a910096) (w 0x2d4c6be8439017e 0xda44f089331b12 0xd741ec8c0106e2 0xf2c30e82970abe)) (q (w 0x15c5478a8712ae 0x11fc5a580370946 0x129c01b40419512 0x1cb44bf82128227) (w 0x13bc6c48b3b0af2 0x108457a85f90e62 0xcec66288f7082e 0x2a1c1e5861d12aa)))) (q (q (q (w 0x128c23f85131502 0x255c0208037075a 0x18144a388fe875b 0x16c42e48cc51676) (w 0x36246be85f90516 0xf6460083711c56 0x11fc2518041075a 0x1064ab80370c3a)) (q (w 0x3a0a1d6c3f30e49 0x1ae44e489d30e22 0x150422888671da2 0xee45c985e9098a) (w 0xeb424f8cf70332 0x23ec2b387f10406 0x2be435786b112fe 0x15c4544861d198a))) (q (q (w 0x35f44ab83d714be 0x2a042898a8b0816 0x27f454888f7006e 0x2c6a0ccc057151e) (w 0x6642b28581194e 0xdc1eb8a8b14be 0x6662898a8112ae 0x27f410880b911fd)) (q (w 0x2a3c01b83cb1afa 0x362466280b980ae 0xeb654380410332 0x51427580bf1949) (w 0x297417b8013032a 0x15b43f88215185e 0x15c5478a8112ae 0x8445d984ef11ee)))))) (q (q (q (q (q (w 0x362401b83cb1afa 0x1dc40238a7f0c3a 0x2f9c6b58b0504ca 0xf6c5a98815075e) (w 0x255c01b84a91afa 0xa6c6c485131502 0x6641568057151e 0x2ed210aca8900ae)) (q (w 0xdc5a283db075e 0x2a1c0208199042a 0x29fa0ccca91075a 0x8564ab80d101ae) (w 0x116459183f315e9 0x15945d58af4875b 0xdc5188d891516 0x35f42898a81150e))) (q (q (w 0x6645488459052a 0x128e02b8a8f12ae 0x13ae2e48ceb14d5 0x174c6758b070c35) (w 0x150601b80571516 0x85453f8ad10875 0x25922afc95708b2 0x157c0088101048a)) (q (w 0x15b430c87f105f2 0xaac09b84eb0ee2 0x17fc1ed83af1ae2 0x35f41088bb309de) (w 0x2a4414a80370796 0x33142a08d89151e 0x187454085130946 0x1040cc895708b2)))) (q (q (q (w 0x3a8457a455f80ae 0x17e42d8855f17ce 0x2ecc35684ef1396 0x15046c4821111fe) (w 0x128c66284eb093e 0x11645488d7d052a 0xdc1e5861d0332 0x144c5408a8712ae)) (q (w 0x6660208057151e 0xdc1ec80b91b11 0x2f9c2008cbe8173 0x1d7c2cf88150422) (w 0x2fc54880b9198a 0x187460089330872 0x15c5478a8712ae 0xdbc1b8832f0082))) (q (q (w 0x35f41ec8d8906d2 0x2e654480370332 0xa2c2758a311989 0x35f405c8e2b1802) (w 0x6641ec836f1b12 0x15c4ab8a870082 0x3dc5874041806e 0x2e645087d310ae)) (q (w 0xa540ccc2f10f31 0x1cd435b88ff0612 0xdc1e5861d0c7a 0xfc4348436f8422) (w 0x129c34984019516 0x4d2251c041006e 0x1a4c25483fb1292 0x157e0208037094e))))) (q (q (q (q (w 0x24406080c500f1 0x5dc106817f12d2 0x1ae4361871109fe 0x114422785e90916) (w 0x19342db8e151776 0x1ac4359897f11f6 0x35ec3da8af90d5e 0x201443d88b50fae)) (q (w 0x1874251884311b2 0x134402b89270796 0xdc25487710abe 0x1e4200879080f3) (w 0x10401b84a70d26 0x10470f855e80f3 0x2a2a0bfc0370952 0x1a4c25483d91732))) (q (q (w 0x25ca251c037094e 0x113c6d986ad0916 0x385457c84af08a2 0x1ed446b88c70b6e) (w 0x236443d88b50fae 0x10423180790946 0x5fc02b8927084a 0x1e420088ce80f3)) (q (w 0x10401b84a70d26 0x12bc2b288ae80f3 0xc9c4e586db179a 0x122424586ad08a2) (w 0x1ebc6d98af91406 0x22dc45d8e050fa2 0x12fc43688bf1166 0x15c493817f00f2)))) (q (q (q (w 0x1e6212804108c6 0xfec1968a6d0d21 0x5fe02080371cca 0x29b452f83f11699) (w 0x236c1ec83d71516 0xdc03c88891186 0xda421c40798082 0x234431f885c864f)) (q (w 0x122448e44018f26 0x2e5c27d85450a76 0x118c4f586ed0a32 0x15c452982f10082) (w 0x234c1b787948947 0xf2c4e284010946 0x25fc35689cb006e 0x270c35888fb0d5e))) (q (q (w 0x249c5298af90d66 0xb5a1b7c57100ae 0xe4c0338a7317c2 0x11ec23c83a707fa) (w 0x15c253836f020a 0x1e42128041006e 0xba4792436f82fe 0x14f43618639043e)) (q (w 0x13f42f0857d0a7e 0x1abc3598bb31386 0x23fc2288211089e 0x1f743dd87970b6e) (w 0x15c401b83cb0c3a 0x2304443881111aa 0x15c424829711be 0xdbc470817f00f2)))))))) (q (q (q (q (q (q (w 0xccc19b83da82ff 0xdc03c857102fe 0xfc4695870080f3 0x25844b6869107f6) (w 0x10401b80790922 0x29b47328c2a80f3 0x3b9473a80370922 0x25459b417f88b2)) (q (w 0x2bd421d811508ee 0x11640bf8ee5006e 0xe9c08a847a86df 0xdbc1f88ee50676) (w 0x116473a80371856 0x1e4020817f13a2 0x1004272843e8803 0x3b945458bfd14d2))) (q (q (w 0x30ac1b783f11cea 0x1040bf89d1006e 0x354a1b7c07908b2 0x175415581831a52) (w 0xf6c3af83711c56 0x11ec04a839300ce 0x15c08a8119086e 0x1a442a089d1097a)) (q (w 0x39d4772803706de 0x10403c817f08b2 0x1dc428a85fe812b 0xbe409b81330556) (w 0x4146b5861304ca 0x1db423d83af0b4a 0xff404a893314c2 0xdbc2a08691168a)))) (q (q (q (w 0x116473a8ee502fe 0x10401b805700f2 0x25617885ee80f3 0x5fe45b887d0675) (w 0xdbe02b80790049 0xc7c18e80191955 0xe4c6828f508803 0x15c253847b074e)) (q (w 0x1040828079006e 0x39442fc404186de 0x1e601b83711c56 0x176c12485dd144d) (w 0xdc5458d890422 0xb8402085131502 0x1ac447d86af14ba 0xa6c56b86b31386))) (q (q (w 0x23dc02b8a8f1512 0x2d12124cd7d198a 0x92419883f30e4a 0x255c28980370952) (w 0x272c23289f68493 0x30422884c50916 0xee42ad8a270d5a 0x36a447b8ad71446)) (q (w 0x8a467b829b198a 0x297402b8a8f093e 0x92654882491512 0x2d605a821d0cc9) (w 0x2d475b84f311f9 0x12242e682ab02de 0x17fc2fc84870c06 0x13bc6348547105a))))) (q (q (q (q (w 0xf2c5d882110bb6 0x255c22c8041006e 0x270c3578d7d11ee 0xb8430e83070d66) (w 0x15c5478a91052a 0xf641d68a8a816b 0x255c01b80b51b12 0xd6205ac5131502)) (q (w 0x167425884d11a9e 0x10fc31b83dd0dfe 0x3cc08f88670876 0x2fc06080c501da) (w 0x7dc50c8cdb0f06 0x2d424f8c010452 0x1ab44b1869d1396 0xa54170830711ee))) (q (q (w 0x2a3c52e824908b2 0x18746628a9112ae 0x10428d803700ae 0x297c70f8134816b) (w 0xfec1c4838d1372 0x4d602089611e3a 0x15c08980b5004a 0x210c16188d6843b)) (q (w 0x1044b08a8b00ae 0x15a40204249806e 0x3b8c16188c886df 0x1ac447d83cb0492) (w 0xf7430e82e1060e 0x12a45a6836f07e2 0x9260208961006e 0x8a466d84d30b39)))) (q (q (q (w 0x23743ed88d91762 0x205c12488cb0f2a 0xf741f88a8b06de 0x2d44b083cb169a) (w 0x12a410e8f550226 0x1ab44e58963006e 0x249c30e82e1060e 0x38c049424980ae)) (q (w 0x15241398209039a 0x2f342588ee309a6 0x1a2c2f486670db2 0x272c47d864d0746) (w 0x1744227845112c6 0x1ab435886b31046 0xbc456b85b31886 0x212c3bf87c510ba))) (q (q (w 0x92442f883110a6 0x146c01b83cb0c3a 0x109405a84630082 0x15c493821d1eaa) (w 0x2a2c62984b08127 0xfc437f859b0b3a 0x11e431b89cb07ba 0x31407680f30d5a)) (q (w 0x7dc50c83070182 0x218446f82df0452 0x204444387970fba 0x187404988e11092) (w 0x1044b0851b006e 0x8747aa8113016a 0x18da049c057124e 0x3144f186c301e6)))))) (q (w 0x113c22883a30182 0x1b4c2e881f70fa2 0x21b43fd84bf1752 0x15c41e822905c2) (w 0x230c70288551176 0x15c4938093117e 0x93843a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14362820694),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(18,117660227911775),(27,1704031),(31,10035389090458142646279),(32,1917023),(33,32340979549718945017839630),(42,11677712430),(43,1499231),(46,145657470096019569166547280476480911769634),(55,16616688715103144019930474951534026758),(60,75263602169742759606059037),(61,297137347494716228791800496162),(73,1135043458022236185),(74,37783101309053563100700689),(80,130869245464505973024653331),(90,138553096355935),(91,1859759),(92,599232500292370035978245963831),(133,981886983751221383),(137,1810527),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,114857251103395487123472442),(153,873793445264703622),(154,76171477315277868372779103),(161,1026919682631073959),(163,1089998668676251814),(165,13208413748962376736809),(170,10846928735012546469894),(171,10847144907794660253719),(172,10847144912192706764806),(180,284756435538809090376894529542),(181,133604085973038),(182,55012618834602977764950150),(191,1080980472493310064),(194,16711983286),(201,9187577560622870315190),(204,8389107736),(211,163425616307353245215308726278),(212,76473745654671820283650242),(213,10994736881380184383498),(220,626468692609219500911581560987),(221,1053937981860438154),(222,1053944578930204810),(249,9298276039460415529135),(256,13577348635934796931113),(265,14020088508102268911645),(266,119856901996639),(267,101717040857265),(268,131953543487656),(270,1135043461848186975),(272,1360113478899417105),(278,11289668611578937106450),(279,282280555164959807612756787240),(280,2312442300355490579888528234397714),(289,950361788171845811),(290,1089971177462849682),(291,1089973376486105234),(293,52174511276858908223245567086349860904),(298,34349280746259093481084544600124608639971890094150),(299,138551150149809),(310,119311374540951),(322,824256598410469415),(327,767588415002580724163533004850),(332,123617129618052973334986786),(342,16644513974),(343,1441222253261217809),(347,12618090917005437370455),(349,7505387856700126030729720984199195),(369,11585118260682304167978),(375,15089999657227509891106),(377,2515266397298923014271456770277404),(381,16912982202),(382,38689869460746878073749542),(403,972895731106586825),(406,138555110088899),(417,1135041812513890484),(421,12027736550504451858438),(426,126458200129735),(427,119311374540934),(428,126457260597382),(429,126458200121478),(433,2329668603827925542803029412029136331589442111276283396130),(437,8412710711340798935190),(439,1892447),(446,16242229475),(450,8486331036855090684078),(451,1441218404903411729),(455,128657491853515),(456,73148720008353628869181578),(457,128656552321162),(458,128657491845258),(466,238056952037424),(475,7890714018136336801451453955981327),(478,1135009922515615898),(479,11585037196439035723823),(481,1540348726613663766),(495,508937547372871694),(501,19109680895795185690677187267669344262),(503,12470404365078758055954),(506,972895731307430035),(508,128108541304966),(512,133603750527158),(513,1089990970954121427),(514,981902380739747986),(515,1089988771796639890),(516,1089990970819895442),(519,921139219441970303187357696050),(520,7627107077052457967525339045756980),(526,623997044361407791257462669479),(542,968389381894357081),(554,9187505488733838868674),(568,9335174031210683580598),(590,34760233285634986286137366),(591,133055537627231),(592,14362075160),(601,9039481125595769438268),(602,623997044361407791257462661287),(604,2150183021712667094620374800023562),(605,1117027414004367540),(606,16242262243),(629,9335174031209676865718),(635,2454431560583041301546289728946210),(640,76473708765686721662124212),(641,13282196226605859799080),(648,9150666052579047956630),(649,14631329887),(650,1080992019110232232),(651,1117020816129196200),(661,9150458859502760444038),(662,1504258906229702670),(673,38689574254271261716135983),(677,2515288693821595256373964144181282),(678,13429788193594314162220),(680,13208413754460270772294),(685,4612208495364166582301),(686,1135039063399415980),(688,1135037413930541228),(697,4722884453457749278807),(712,9039931532844889342146),(720,9187573050425635963059),(722,120960977576075),(732,1657453313316962408),(733,1657395039200706577),(736,1441222257623244817),(737,13724918087124272185396),(738,307042983687456028022492430370),(739,10884029392041627942946),(747,9335169527061367193780),(748,9298262528113656627335),(757,601708682971479263127449272524),(776,13577380161131920097297),(783,28992077918),(790,14351864145614343323654),(791,126458199326815),(792,14315123789751604543522),(793,963869287847886934),(794,14942159955973048975366),(796,15089887040847405711394),(797,1094495120404332698),(798,13577366650333239574576),(800,232760536037143348928926007322),(801,3547451),(802,842270998598467727),(803,13208332681419566800943),(804,3318031),(807,3514641),(808,3547409),(809,14499591230488700059682),(811,3514649),(812,3547417),(815,3547421),(816,15532622434706970304559),(817,14794739135668052885538),(820,3186983),(821,1139547611231617208),(822,2150183023526277184971203076702218),(825,3219763),(826,3219755),(827,9187573052623585460403),(828,1089970077414260850),(829,139104060121269),(832,4722789847075960176654),(834,3547439),(835,118209782169742),(836,136128400889713847613745612530154444308486),(837,14315123807345938333762),(838,14647165200672710262850),(839,3318091),(842,1364621477110136854),(845,3547447),(847,4722789854223926706202),(848,1026919682631098536),(849,111834825621627465345155122),(851,1121529912375042229),(852,9298262516566905512115),(853,80273610948675),(859,3547457),(860,14942313105852063088706),(861,116010826260627),(862,1035908187906162790),(863,1089951383434608754),(864,1080944184179867760),(865,15052993570294320398402),(867,9187564044322335940742),(868,576512433108410385),(869,80273610948636),(870,4722789854223926640666),(873,563013731270230072),(874,3514703),(879,3023191),(881,14020628948305098539068),(883,7302553858654636807934968194465862),(885,2842945),(889,23287824478),(891,1116972981198831736),(892,1053922586415644778),(893,15705358563),(894,111829881547431942942285874),(897,35063091988392191935791142),(898,4722789871818260496410),(899,837771247731761298),(903,136355885244595),(906,3383659),(907,3449191),(909,2974043),(914,8892303539259110392002),(916,136355885326525),(919,502287681838259554976542576677974474285126),(920,1121530463808970968),(921,1441220604195176496),(923,11585690244223527698479),(924,1117021357562339383),(925,3449203),(932,1062978719843696715),(934,1121529911972389045),(935,12322906983029065572432),(937,626468388938756412872705859722),(938,4722875446807511891985),(939,34760417753075723381850126),(941,25569525854),(942,4612194984015461744688),(943,9335151511563212128460),(944,145657470096019569166547312004427082432546),(946,1103514963975757970),(947,1117027414004408500),(948,2842959),(949,9298276039463033012434),(950,5132066196407620016681475903127746),(951,7158142940600452857990),(952,127008090284167),(956,1121530463808848081),(957,14765719633),(974,80273610948632),(991,133605831188693),(1007,921139219441970303187357958226),(1008,9003105606939157643476),(1010,819735405792378934),(1012,837749804301860922),(1015,1026919683100868776),(1016,119858445148206),(1018,16980418748),(1020,981864992377716826),(1023,1558304301049856026),(1024,129207246913631),(1025,1441222253462618141),(1027,8633923006042299809964),(1029,576519582350270546),(1031,133605831123122),(1033,1135006073687965820),(1034,4464621029226828734481),(1037,8929061902373466046630),(1040,1139544861915447469),(1044,138554572284028),(1046,9187523502576551821372),(1063,12214280208),(1137,1094495120471548102),(1138,842273746773524627),(1139,196819561537603),(1140,1139544310817661106),(1141,626472924513747514806054297794),(1142,136347495833649),(1143,9335147005211651268781),(1144,3383655),(1146,8929260079443331440723),(1147,14630510620),(1148,4722875449006535180336),(1149,3449209),(1152,3383599),(1153,13872496542763753201752),(1154,27717009502),(1155,4722911482202540408888),(1156,316949223900487379383126261798),(1157,3481959),(1158,38689094629935189449990173),(1159,25301090398),(1160,100615380738099),(1161,2170465435547780508135207559380998),(1162,3023183),(1163,4722875446808451342353),(1164,11142297321521979711530),(1165,103366642720795),(1167,175929444204591),(1168,28723642462),(1169,4722789852024635015190),(1170,131948912025659),(1171,16644489273),(1172,11142315338119512449038),(1173,8965991420966902775942),(1174,1396182408629731366),(1175,104575551798932480008347677),(1176,247615514018863101733507317766),(1177,118211527385238),(1178,2028466291749516060052333485178886),(1179,139104596893867),(1180,316944991036607069319193665562),(1181,626472924366146514227314466984),(1182,963850593868234838),(1183,41875712504042078660114793304267882552),(1184,3481935),(1185,28412708573288342992797710),(1186,3449143),(1187,3121473),(1188,1053963273782313099),(1189,3383643),(1190,3416379),(1191,1134987379708313724),(1192,19084608424911073897227272737965378333444705984738815713230877),(1193,28186771550),(1194,1139536064882999490),(1195,14631485535),(1196,3481903),(1197,1445681871819423758),(1198,16980418746),(1199,139104597278893),(1200,14765744323),(1201,3383607),(1202,56523849801498869098733585),(1205,777500098112323837167787278395),(1206,16980418780),(1207,3449175),(1208,9187577560622266253494),(1210,38689426680315922522431502),(1211,1544761063621574670),(1212,2810191),(1213,1139544311555612853),(1214,76472970792326687394119834),(1215,3416445),(1216,133606032556210),(1217,103366643826827),(1218,8966085996559346000006),(1219,120409073827982),(1220,986407080079843475),(1221,7932924192900087103622),(1222,102814740168794),(1223,96217603424395),(1224,102816082477195),(1225,14430003350),(1226,2580791),(1227,1139547611231699122),(1228,3383631),(1229,3416411),(1230,2842967),(1231,9335174030109896622264),(1232,136353804197974),(1233,1139547611231748312),(1234,1544791853705510950),(1235,16911933499),(1236,70375052902448),(1237,68725785362461),(1238,126456320278589),(1239,133053390143549),(1240,1657456616750776378),(1241,138554169442365),(1242,13208413754460270542886),(1243,120410281820243),(1244,16309330130),(1245,1035923583082487942),(1246,5719067175285485690962),(1247,16711983288),(1248,102816686727315),(1249,3481969),(1251,94905289007702009469853725),(1252,3505133601425021083662),(1253,3383667),(1254,5132048865247069985325532231336082),(1255,101716705263788),(1258,3121515),(1259,1661892041892446258),(1260,2842935),(1261,103366643761203),(1262,103366642786347),(1263,102816753819802),(1265,3505147117172510924826),(1266,2028448957264014187361744988487686),(1267,13651113095330943262770),(1268,1094477526137757862),(1270,3416435),(1271,842270998598467723),(1272,11142315338119445266446),(1273,4722636725238720970766),(1274,1094503367077224661),(1275,13651153631026661179442),(1276,32644945066125572801159182),(1277,2580783),(1278,16643465271),(1279,36574175471426184684109849),(1280,9150639005139001606187),(1282,120960977617083),(1283,10335928343),(1284,13208332681418425950255),(1285,31435871654542306642878486),(1286,1441222257623359536),(1287,113643749955255696299327544),(1288,11843327642267988451354),(1289,139104597278781),(1290,76472675234545006568734776),(1291,18136064262251954405949466),(1293,136352528539703),(1294,3514715),(1295,62128715694127),(1296,4169211886128809058326),(1298,76473745663672971553325268),(1300,986406528176316550),(1301,3481963),(1302,57125729955436995786694682),(1303,139104060407989),(1305,11585073225236054728730),(1306,3416427),(1307,1504261105521393734),(1309,13429788193594314154028),(1310,827016490277817630130642173966),(1311,977399329055998120),(1312,14698438810),(1313,1657456616482340918),(1314,1914089222441812010),(1315,108208048306936699987705926),(1316,16107552817),(1317,16106528815),(1319,14020088508102268911676),(1320,9298001285247925584026),(1322,118211594215559),(1323,13577853047339735187473),(1324,118211594494102),(1325,120410617782426),(1326,119859250454586),(1327,1026940026482163906),(1328,68916889258322026401718422),(1329,1121521666105114818),(1330,16644513965),(1331,1026942225236975816),(1333,1139547611231649980),(1334,1026942225773822146),(1335,113643749955257344492765209),(1336,136903694032953),(1337,120409141239978),(1338,75264635363109006095352008),(1339,1914089222441615402),(1340,1914056233065988110),(1341,73450729886136376067539078),(1342,8486326530506415587462),(1344,15369715807),(1345,2596457948433337590067969590444092),(1346,11142297321521979711505),(1348,136354072559711),(1349,1085492868750647490),(1350,9298280542513307254996),(1351,119858982019126),(1352,14630510616),(1353,8539496120686536751460354921783334),(1354,1094477526070509718),(1355,15369683039),(1356,977399330868134008),(1357,1094477526070542490),(1358,41875732793879927379801613683744465096),(1359,9335169527061367455961),(1362,14362075152),(1364,131955757547615),(1365,1139547611231781084),(1366,133048557756431),(1367,60147527928094857838018574),(1368,1035858154019414040),(1369,175930249510928),(1371,1094495120471548054),(1372,95667377791114),(1373,563001634427650090),(1374,1139539913039519898),(1375,34760417753075723381850138),(1376,1094498968963555482),(1377,139104597270716),(1378,1121530462063894697),(1379,136905573990569),(1380,1094498968359362743),(1381,4612231017210527285304),(1382,38689094629935189986861085),(1383,8633918497494601515146),(1384,1053958323832209555),(1385,136903627784342),(1386,8634067138824709439682),(1387,175930249510941),(1388,38689869460746878073782314),(1389,120409141239986),(1390,1121523865061335251),(1391,13356005721448725102666),(1392,990912328303599755),(1393,3948044635120968810538),(1394,134702725243050),(1395,972895730502123655),(1396,287236849347507371761057022026),(1397,1099011914909311159),(1398,28455207006),(1399,576519582283071502),(1400,130306826453197),(1401,1139544862318362829),(1402,9187514494833246404802),(1403,8929210537655118815371),(1404,1441288228589789213),(1405,626472924476817990714052501698),(1406,27918336094),(1407,4722929496601989464156),(1408,15200693646216236204092),(1409,16711868611),(1410,9335151509363786055874),(1412,1058466323049701515),(1413,3514711),(1414,16107872467),(1416,9187577545778120958135),(1417,1139544312226996437),(1418,1508769654561849426),(1419,1121530462131069129),(1420,4722789853673566847002),(1421,8486475169637500256450),(1422,238052656480285),(1423,1121529914053157077),(1424,118761685926023),(1427,1121523865061089449),(1428,75264635363109006095343816),(1429,136903963369680),(1430,4464634545523806421080),(1431,623996742240588306150480822446),(1432,8486331036855090659496),(1433,8412701700842472407194),(1434,15906570445),(1436,1094478076094898330),(1438,626472924218563573681246240962),(1439,9335147007963584700620),(1440,76473745663680668939780263),(1441,13577348635934797389872),(1442,16107872465),(1443,124806851911818),(1444,8486470664938361258178),(1446,990912329042026706),(1447,139104530301141),(1448,4612194984016132948048),(1449,133605160050835),(1450,13651153627726985224245),(1451,119861331779735),(1452,8929061901822569136274),(1453,896316943107276935),(1454,100953275899619970961358928),(1455,1441214006856900633),(1456,127005942538375),(1457,626472622208501129054197973186),(1458,66526762164272),(1459,4464621029226359226415),(1460,1121529911972421813),(1461,4929066279031579845472555744329754),(1463,119859250946183),(1464,1139544862318100653),(1465,136347495292943),(1466,12322888963682014994439),(1467,1117010367546597430),(1468,133603012305043),(1469,1121523315305275561),(1470,5111766448990156860917573885337625),(1472,16617195862012337758510131421466779654),(1473,97318457401512),(1474,120960977158227),(1475,73450729886136926427529384),(1477,238052857839672),(1480,264950604278852041718247383122),(1482,70375052902456),(1486,120960977551547),(1487,1666466560019808338),(1488,98967590600720),(1489,1544798451580813394),(1490,34760602292582301121052759),(1491,15089945614031377539106),(1493,9187564034979104710865),(1494,120960976576587),(1495,940909693458729988909940834361),(1497,4722875446807511892016),(1499,103366642786331),(1500,3039579),(1502,2744641),(1503,487304290122605574901487157182466651111458),(1504,2434178864865653283477311055216692),(1505,118761684885575),(1506,8929206035155875692742),(1507,12619077197077225750535),(1508,1139544311555875029),(1509,1139544311555596466),(1511,827043686533885362014318592070),(1512,118207567044679),(1513,1630361895557636173),(1514,13318999609771288756258),(1515,571997214891525551191091675330),(1516,76473192009122789901680778),(1517,76473524199153047258488986),(1518,1135043461982617789),(1519,4722888963654916227154),(1520,1089975025887764626),(1521,73146911988722182323912850),(1522,8929066404872709161106),(1523,126458467762271),(1524,1396214294534086678),(1525,576493740806717457),(1526,226507985715248),(1527,8929215044004330766538),(1528,1090000317138518221),(1529,11806479223655571611689),(1530,68725785452592),(1531,136905574121529),(1532,73148646126798443791212718),(1533,517282369375258677201055587897399556145186),(1535,1026942225639629000),(1536,1089990971021205705),(1537,8929264583050610270409),(1538,138553297944777),(1539,247605539200129040543652315146),(1540,1666466566462398514),(1542,1094493471136735379),(1543,73148646149317537614151818),(1544,73148646153823890047664332),(1545,1040450275608289415),(1546,76171514204269013838307544),(1548,9298280542513911234761),(1549,1441222257891827768),(1550,175930249535536),(1551,103916131229862),(1552,1139539913106481325),(1553,1139547609687875765),(1554,1099011913835569335),(1555,8929070911221921120426),(1556,1090000867967975594),(1557,1135044011537080521),(1558,1121529913046376658),(1559,4722848400468521230353),(1562,1089990971155439762),(1563,1544798451580682290),(1564,1666466560019677234),(1565,9335169527061703000269),(1566,626472622208523650349258932396),(1567,12618090910408166268950),(1568,12618090910408166268998),(1570,27808651550416138681237526),(1571,75264561522083467676434626),(1572,4722884455656839667799),(1573,1139547609419415733),(1574,7969961822627082592394),(1575,58639839069354977142194310),(1576,9335174027911947329752),(1578,12359881541468409315402),(1579,1139543211641364653),(1580,78624343506991),(1581,1080963969751326737),(1582,873792346357121158),(1583,1135007165749575709),(1584,138552827412575),(1585,1558304301117038618),(1586,64683951392833294903361553),(1589,1058448728715903115),(1590,1711543788650594357),(1591,14315123789751940145186),(1592,13429788193594314203180),(1593,1441222253462593561),(1594,14905419600110645796898),(1595,120410617757883),(1596,102816485294234),(1597,819754099772031030),(1598,995408229805039670),(1599,133605831155925),(1600,981904030141407378),(1601,139102986346675),(1602,120960977551507),(1603,66196437098682903925309578),(1604,1630361895557619754),(1605,27506309415048039130251290),(1606,842273196279382070),(1607,1094478076094660755),(1608,1139531664621707437),(1609,1121529913046163637),(1610,103366643761299),(1611,35063091988392191936053318),(1612,1103514961828012178),(1613,14362075164),(1614,1950085030084952078),(1615,138551150141612),(1616,138551150141617),(1617,6899906535768877908119),(1620,873796744135131270),(1621,8966135548799832473746),(1622,114852675792886373519163437),(1623,1035946125889290383),(1624,1035946125889290374),(1625,8486488680434569994374),(1626,1094498968963571890),(1627,1657391190909968401),(1628,3367548648892260790728930442054176270729756678),(1629,73450582456316567458594962),(1630,8929066404873044705419),(1632,1441222253462552605),(1633,118207634554904),(1634,138553095848031),(1636,13872496542763753201720),(1637,599232499111764944048062873734),(1638,2089335797133173826439968242941962),(1641,111829918476942290041921591),(1642,15369437304),(1643,1878064824006098994),(1644,4722789847626051567654),(1645,11437499272096421175334),(1646,4908912629093553817874680128938006),(1647,4722636725238720970790),(1648,29922832695026112912244742),(1649,128107534688406),(1650,136351656124432),(1651,11807033199945849471023),(1653,1121530462130905270),(1654,134706416558269),(1655,129207314784410),(1656,133055269191775),(1657,69823878784448976383066262),(1658,76473745654669620723523789),(1659,9298249004114326233183),(1660,1878064273109434418),(1661,1441220604195102737),(1662,120410684416142),(1663,100615448510550),(1665,70125667467947571359842438),(1666,117659959222411),(1667,824243403734728790),(1668,873799495061913738),(1669,1139531665762648237),(1670,1094498968694874259),(1671,8634058074443668545626),(1672,38689869402176441069002778),(1673,9335174031210079281335),(1674,120409074057386),(1675,1562800753113382926),(1676,103366643761291),(1677,133055739748507),(1678,9298276039463032791218),(1679,102816753819818),(1680,76473487157030168680571050),(1681,995415378779332754),(1682,1053962723422060682),(1683,792729753094504583),(1684,833262149740863630),(1685,626470808303195313005045358786),(1686,1099011912761753775),(1687,16711983319),(1688,968389380350853254),(1689,1860038328519835662),(1690,37783396502000237560561704),(1691,2744631),(1692,55919534564749182701256838),(1693,96217066496016),(1694,73147945028910507017592978),(1695,118209245298823),(1696,986406528444915883),(1697,9187577545776107536564),(1698,968374534997622918),(1699,968374537145409671),(1700,950362337122140307),(1701,136903627686038),(1702,8744783630964809621698),(1704,73146948904731627220058258),(1705,72544183298063618205401254),(1709,8929061902373466005673),(1710,1974499),(1711,1139547611231781052),(1712,8486321992267675230262),(1713,9335151511563211866284),(1714,1139513522210095274),(1715,13577348635934797389871),(1716,9187564045973885362352),(1717,9335115476166841483452),(1719,8892357585203820658882),(1720,9335174027362191507637),(1721,2810159),(1722,599232500292505206097326964883),(1723,599232500292505206097327055048),(1724,9335151508814030282946),(1725,138554572144701),(1726,14630510608),(1727,255044061059643067450268180494),(1728,76171477315281164491440278),(1729,15200693639618360639505),(1730,891813343278465159),(1731,7158165463545855164550),(1732,131956025983071),(1734,1612345848116207654),(1736,986394982230483078),(1737,1103483076057931942),(1738,6752183951195412414550),(1739,986403780873633931),(1740,8597218685024632193218),(1741,73148498570861897797746822),(1742,599229175598796675348692066443),(1744,1121514518809747640),(1745,58639839069350577686372486),(1746,8412710713540292042946),(1749,1053963273782313164),(1750,576512433309745181),(1751,9298276039463032750258),(1752,73146875099735434166681735),(1753,563013731270197277),(1755,13208386729564038815782),(1756,981886983415644295),(1759,119860794843274),(1761,8486470646242636619910),(1762,74055635513298410416554126),(1763,599232499111769452597506064552),(1764,1135033558256771143),(1765,101167351849095),(1767,75264635363083714307678375),(1768,133605830647955),(1769,133602945056915),(1770,75264635363083714307678358),(1771,873798944500670602),(1772,8855225365589321138288),(1774,1099011915244781735),(1775,1121530463808970936),(1776,9298280542513844068556),(1777,7158165463547801387146),(1778,76171514204269010885206166),(1779,9150675058121249792105),(1780,9150639029324163661929),(1781,1139544860908798132),(1782,1116991675178483832),(1783,13087727702),(1785,846824135369212455401122619414),(1786,103366643605651),(1789,623996742166819330510323900585),(1790,13651113095330339184727),(1791,9335169527061702738093),(1793,73450729886136926427553966),(1795,76171477310752275358351477),(1796,465521978879489530049099808910),(1797,124806650757288),(1798,8412557571359201657000),(1799,76473745663672971553079447),(1800,1135041812513841332),(1801,133048558297169),(1804,15705333935),(1805,113643749955257346237980728),(1806,1099011914909573335),(1807,1094495120471548039),(1808,6604510890821396422682),(1809,1094478076094898346),(1810,1094477526137757831),(1811,68915671629080378624761991),(1813,136903225057464),(1814,9298262511619103187123),(1815,1878064824006230066),(1816,626472622208523650349258932401),(1817,284758551638698846532672381015),(1818,968375087236792467),(1819,69823878640316744065187990),(1820,4612231017210527318076),(1821,968375087236694151),(1822,1612345298024849446),(1823,9298280542513306992820),(1824,11437499272096421175318),(1825,1121521114201645228),(1826,76472970648196653763477643),(1829,100616455241785),(1830,833234658325659677),(1833,98967590600728),(1834,34760565385583354886971479),(1835,792372905794208221731897073678),(1836,1121528813870317752),(1837,1035926881885814886),(1838,2170472873464402218495466168180754),(1839,9150620988537844391975),(1840,8966144560948835467414),(1841,1094502817254269082),(1842,1094495120404390089),(1843,233104854622302),(1844,11807051246230196125743),(1845,1139544311555645621),(1846,1441222257086529583),(1847,11437247068317056942099),(1848,1819518574713471015),(1849,7158165463547801428106),(1850,16711983320),(1851,100953940049925980071526414),(1852,16644964481),(1853,124806113878154),(1854,4612194984015461482513),(1855,968374536943911051),(1856,2434178864865948503441732438204450),(1858,1010195646232350740450671951938),(1859,411078048925814595148352666896638757109794),(1860,10067492891),(1861,202317723664401),(1862,117653516001335),(1863,8966135553199758000274),(1864,517286689427102108695301729244003095109658),(1865,117659489140822),(1866,563012082136997935),(1867,138555109081149),(1868,117570471139428292293156874),(1869,891425031574052344718489354278),(1870,1139547609419653304),(1871,4125806661722910743014263376384913609589063714),(1873,11142099159290017587238),(1874,544997683627483183),(1875,623997043402050974995499638963),(1876,11843233084270147420234),(1877,108203325485551235583762519),(1878,8634098644228005576842),(1879,13208337187767973240879),(1880,126456924520550),(1881,9150404814659709632569),(1882,1080962878159519856),(1884,594245071879327059109264850984),(1885,9187573055923462537397),(1886,1090003065582018706),(1887,108203104088588605979025455),(1888,7626800101776549144912080545464376),(1889,9150639005135377129515),(1890,1094498966950027442),(1891,950329897300754523),(1892,8855491099955487432747),(1893,8670956114573656211590),(1894,981883686357368922),(1895,1080990361923018823),(1896,119852807610383),(1897,8929075414271926919334),(1899,626472924476817994559859818664),(1900,8486470663287348846742),(1901,9298276039463033053394),(1902,118209849516210),(1903,9298212957725321977899),(1904,7505115550093248009750285254524978),(1906,14497276099),(1907,38690090848697360352739384),(1908,136353804124255),(1909,12618662935181008764995),(1910,38690238436166247341867100),(1911,940906973449409311594649436220),(1912,8523269561548874596490),(1913,1094495120403906699),(1914,8929291605748087439565),(1916,131957100691503),(1917,73148092724462484783751307),(1919,14496276561),(1921,134156727894211),(1922,284758551601751309691830812694),(1923,1134975281925677083),(1924,1035945570160394329),(1925,846820508149126330986011484182),(1926,111225787635561995961163824),(1927,138546786983951),(1928,12322934004626560786446),(1929,100954456603872458485456943),(1930,1035947767908229147),(1931,7158178974346951868550),(1932,1080930438539321431),(1933,601709891971126388097375862978),(1934,1094495670428688586),(1935,32644945142686766466457614),(1936,264947581558443092731974991898),(1937,1932103070188789786),(1939,139102919475402),(1942,8855473103705027756171),(1944,623996742166607659126263726214),(1945,8929174493463661822102),(1946,9335174031209609511092),(1947,56523849801498869098733582),(1948,73148683042805687247913099),(1949,102814740168732),(1950,1080966725309087856),(1951,8892366572059559641222),(1952,1094498968963309715),(1953,1116995522328051832),(1954,69521167552047272040751238),(1955,8966153571994233585811),(1956,599229175598801197092744413318),(1958,5132029044302060292531397067882630),(1959,103916332589228),(1961,13355960682153648021546),(1962,14362820703),(1964,41377130281450925208906836815962980540),(1969,972895728220422279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272c0768b8513ed 0xc1c3cc86ad13c6 0x1ee430e892705c2 0x1edc02b87a10452) (w 0x87404987bb0f46 0x2d32049c113016a 0x15c01283fb08b2 0x9604980b50226)) (q (w 0xdbc17d83f11eb1 0xdc22c8c2b169a 0x17e2060cf5512c2 0xce42658a971532) (w 0x3162ef84cf066e 0x2d404980250182 0x8145d940258226 0x15ac6c487f109e2))) (q (q (w 0x18742b48be70ac6 0xa6c02080370796 0x2a445448057151e 0x39941fd8b1a8127) (w 0x205431740b5806e 0x2aa455285690183 0x128477483f71516 0x44c09a8479152e)) (q (w 0xdc04981051482 0x2002049c041004a 0x10447b855b16fa 0x15c547829b198a) (w 0x6dc10a40e399ee 0xe9c1d7843b1852 0x2a04020833b0812 0xdc4ab8c010a26)))) (q (q (q (w 0x2a440718a88826b 0x6dc09440e38126 0x10402b8be105ae 0x24cc29a80d714e6) (w 0x1040828a41006e 0x91452841cd8676 0x15c0e68141027e 0x1040828cef1482)) (q (w 0x11ec23c83fd07e2 0x6d463241f7820a 0x27dc10d82d7032e 0xbc457c86ad1396) (w 0x10430e8c9b154a 0x7dc6308cf11dd2 0x414089847907ba 0x24e012809301c6))) (q (q (w 0x272441684871da1 0x23dc6be84ef05e2 0xa54102814f1766 0x2f9c6c487f108b2) (w 0x33145488957151e 0xdc1e580570c3a 0x24c2b585630ad2 0x1e464d40e38082)) (q (w 0x1e6062847f14da 0x14c416b85a30325 0x1e423c847b0a6a 0x33bc53180b518c2) (w 0x15c07181051482 0x940498569018a 0x2a7457a40798082 0x1164615856314ea))))) (q (q (q (q (w 0x31401b89570a26 0x378205ac0410ad2 0x33bc02080370ac6 0x24c03c80b5020a) (w 0x2e2012c041004a 0x27fc5444079829e 0x13ac5f38d891492 0x15c2b485630ad6)) (q (w 0x2a4401280410796 0x24e01b84a9094e 0x15ac2b480790fe1 0x1ab44b1826f0082) (w 0x187447b82df060e 0x15c5478a5d0452 0x15c5478295093e 0x2d146ba813480f3))) (q (q (w 0x1042b185691802 0x1e401b84a912ae 0x3c6a03cca910126 0x25b44b080371cca) (w 0x9402080790922 0x2aa40608ee88127 0x124402b856309d6 0xdc25484a100f2)) (q (w 0x942b48093154a 0x33743f240938082 0x11ec1c68cc30fd2 0x15c05f811501ae) (w 0x15e01280410922 0xebc0dc81d11851 0x2d8c1ed8b331eb2 0x2d14695893314c2)))) (q (q (q (w 0x12444b68961006e 0xdf4012804100f2 0x2af40e6847a816b 0xff405a811500ae) (w 0x15a45a68b451492 0xdc69585630ad6 0x1e4248896d12c2 0x15e04980250082)) (q (w 0x11e429a8d491d79 0x3d545a2810517de 0x158c03c8491006e 0x28ca012c041004a) (w 0x9201bce41132a 0x2414012c09300ae 0x189c31088da8083 0x235463188aa80af))) (q (q (w 0x24e78388aa80f3 0x228a05ac3a9071d 0xc421f40b99dde 0x188c46c4031806a) (w 0xc41ac40c18c42 0x31606c8687087e 0x1902071c02517e9 0x44e01280f705ce)) (q (w 0xae4527413586fe 0x28743ac852518c6 0x399c49089051456 0xdfc012853b0c46) (w 0x6d617080b88327 0x32a20dcc07d1285 0x38845b541cd81ae 0x2fac3ba41f7804a)))))) (q (q (q (q (q (w 0xb841bf81a10226 0x24bc3758cfa8227 0x9408987d50f1e 0x6841708bea8227) (w 0xf7408988a30f0e 0x15423f85651636 0x18940128c050ace 0xdfc4d386408227)) (q (w 0x235445580931dbe 0x159c02a847f0226 0x44e2b180250566 0x2c6a10ac0310111) (w 0x53c340421d9d8e 0x1bcc03c4249804a 0xb0e2868b268537 0x1f5217dc2e103ed))) (q (q (w 0x2f5a0c9c7d70326 0x94541436f9372 0xbec07b8192871b 0xbee060819388fe) (w 0x3014062810b06b1 0xbea085c0d9087e 0x1d6c0da42fb8226 0x44c060847f05f6)) (q (w 0x3dc0fb42fb804a 0x11fc3eb83a385ce 0x33821d4c1130182 0x136426e87c302a6) (w 0x151c2df83410216 0xffc27880fb01f2 0x7dc305860917f6 0xb845f98b1b0fa6)))) (q (q (q (w 0x15a43e787bd0f8e 0x11fc1d182fb180a 0x2bf44bf861f0d6e 0x44c06089530e2e) (w 0x1f6c01283a90566 0x44c060847f0746 0x1a3c1a08bce81f3 0x16fc2b4812f1142)) (q (w 0x182419283d10a8e 0x1b545f98bfb0c16 0x2bf449086b712fe 0x219c28d847f0c3e) (w 0x9417087f7113a 0xbec45488a50182 0x64a07cc0f90226 0x1b8a07dc5690226))) (q (q (w 0x11fc6028a7505c2 0x9457e897f1cea 0x3ee08980f901f6 0x29d20c9c56d00a9) (w 0x189407d41f79cea 0x17e427185a681f7 0x3074102819285f7 0xbec21c4193804a)) (q (w 0xe8e20b842105f7 0x6d43b186b70325 0x44c452847f0ad2 0x12cc0fb419381f6) (w 0x2294311847f180a 0x3ec0c982e10226 0xa6a07cc02501f2 0x18ac23f85690126))))) (q (q (q (q (w 0x9408980f911b6 0x2c6c1ee8acc81f7 0x22ac23f8c050fba 0x3ec08988db0c56) (w 0x3e6252802501f2 0x6a07dca1f00a9 0xdfc56f411380fa 0x202c49787d48327)) (q (w 0x36465541b5804a 0x6d214dcb530876 0x6d60128afd1336 0x1f344518c2f0f0d) (w 0xa6c1ee83a9836a 0x15423f85650df6 0xeb601282b30ace 0x15b41ee83a900a9))) (q (q (w 0x1e1a1d4c02506de 0x22a445088a5196e 0x9448281b50e56 0xea437d829b07ba) (w 0x126423f83ad0566 0x3c820dac0f9092e 0x234c50080f705be 0x9415986290fb6)) (q (w 0xeb631488a88753 0xea214dc3dd0535 0xeb473c847f0ace 0x29c2d741b5836a) (w 0xc1a1d7c43b1956 0x1adc493891f124a 0x1f5a1dcc0250c3e 0x24bc78a87db04aa)))) (q (q (q (w 0x10ec19e83dd08d6 0x158c1dc80d9087e 0x266c35b874b0e2e 0x2bf430f890512a6) (w 0xacc23f856b00aa 0x6d42b48b530c02 0x39e212ac02501f2 0x9560da82550ac6)) (q (w 0x158c2b580fb1149 0x95401287cd05be 0x36c57340fb836a 0x9561028304836b) (w 0x1bec2d4827912e1 0x19ac4aa850719c6 0xee62e485f91cea 0x19ea21bc0f901f6))) (q (q (w 0x36423882ab0a52 0x39d44aa844f99c6 0x19ac2e48ac70bf2 0x3ee07c80fb086e) (w 0x169c21bc36f0df5 0xeba228c331065e 0x115c4aa43af886e 0xacc232c95d086f)) (q (w 0x22ca07cc0f901f6 0xc2a07dc9b91d8e 0x2c0c1964477924e 0x3e46f78400865b) (w 0x26a207cc4250566 0xe1c420449f804a 0x15440588d30f1e 0x9430f86b7004a))))))) (q (q (q (q (q (q (w 0x189431488e08943 0x21642b2821c8947 0x2cba258c4a308fe 0x1284259caeb047a) (w 0x2c6c37d83dd0ace 0x12c4251847f0aca 0x1c92250c0f9180a 0x129460284a1082e)) (q (w 0x1dac25681928943 0x1d641ee84b18e2a 0x216c1788131071a 0x128c42c88610f8a) (w 0x944938b948263 0x3a5a271c4a309a7 0x946bd8c7d1d4a 0x261479844fb89c6))) (q (q (w 0x126c27d8c0d1826 0x3e4098856d02d6 0x12842528c0508fe 0x844559879689f7) (w 0x35ec30f86b70616 0x94251892709c6 0x12ca271c56f03e6 0x13ec27141f383e6)) (q (w 0x11fc07c84a10262 0x10e42738b1a8263 0x4c420b87bf08a6 0x3a944184131980a) (w 0x3e42b5810b00aa 0x129458d83ff004a 0x2c72250c569180a 0x2d22259c61f052e)))) (q (q (q (w 0x128442d44e3882e 0x4c42b180f910be 0x13ee35b84768943 0x29ea27ec0250c3e) (w 0x36427fca951ec6 0x128c52584fd0a27 0x1294602856b02d6 0x14661ea8bb289fb)) (q (w 0x15a4250856309f9 0x12cc41c41318262 0x159437d84e303e6 0x214445584a3180a) (w 0x4c43e688a901f2 0x128c57e41f3804a 0x7cc05c897f004a 0x22ac3e682f108fe))) (q (q (w 0x9450f40b98262 0x22942b5816b03e7 0x1f3417880b90ac6 0x2e660281311156) (w 0x16c42fe828b15ad 0x252c35b87590c12 0x189417884690dea 0x216443087c506fe)) (q (w 0xef2098c02510a2 0x11644b885a3137a 0x9437d8c9307ba 0x87610e88d48943) (w 0x1e1a250c4a115e9 0x1f3417889a90406 0x159c0b584a11156 0x45427f44a1804a))))) (q (q (q (q (w 0x324c250823d077a 0x2bd41ee81310ace 0x3e422c85650df6 0x128660280b908fe) (w 0x1e5c1bf807d0791 0xcf44a0862511aa 0x454235843f0de2 0x25c42d183bd01da)) (q (w 0x9464983dd08b2 0x13f631288aa8967 0x128427e85130965 0x11fc098856702d6) (w 0x2bd41ee86fb01f2 0x2e460284590aca 0x2561ea80948263 0x21843e2885b0efe))) (q (q (w 0xf540dc44a190b2 0x35ec3ea877506fe 0x1a40cb86d31b66 0x17fc2d7876f0516) (w 0x13942738119022a 0xbec21c843b0b62 0x6e60128a4b0ee2 0x1e3c4678a570bf1)) (q (w 0x11a4304837f0b62 0x1acc4a5897f1386 0xbc418486ad0d5e 0x247a17dca4b004a) (w 0xdfc14a84399d52 0x1f543e187d70f32 0xf74012862505f6 0x34cc35641b98372)))) (q (q (q (w 0xdfc5af83d500fa 0x236c42487bb0f2e 0x6e601281b911aa 0x109406c89851b29) (w 0x1dc425081b905f7 0x5ac2b6845916a6 0x301407c847f0ada 0x126c1d98131016a)) (q (w 0x2d605c84590746 0x5ac0dcc9471cd9 0x13f42b682f10426 0x22ac3e688a3114a) (w 0x4c4602847f016a 0x943128afc816b 0x236c315821c8747 0x3b4235899b0746))) (q (q (w 0x116401284a1077a 0x168c2e68af507ba 0x87657a845903ee 0x228c45280950f0d) (w 0x2d410e88ab0f9a 0x2e460280f908fe 0x4c62b180b58262 0x8763c6814f0ef9)) (q (w 0xe8e1788beb19be 0x1f4c3ba807d0491 0x189452583a30f86 0x42e289810a8747) (w 0x53c5af807d12b5 0x236c42487bb0f2e 0x292c08583a3119a 0x15ac0cb8c0502d6)))))) (q (q (q (q (q (w 0x4c40fb859f0a6e 0xffc533849b0762 0x2d42b48af509c6 0x301405c84591cea) (w 0x8e40d687ee816b 0x2aba05cc2d305a2 0x9421d843f07ba 0x59c06d8a948217)) (q (w 0xe8e40588588263 0x24aa1d9c9d5149d 0xa0224dc5af1642 0x128611e8e4302c2) (w 0xf220dcc1b9149d 0x941bf880b1786 0x13fe31288288967 0x2a4a289c1b30251))) (q (q (w 0x53c4214529852e 0x18a44054535918e 0x214423f83b910be 0x125c1d783dd10b2) (w 0xebe42a84370932 0x14f629486b10615 0x216c2a0c4f1040a 0x15a442b814f0ac6)) (q (w 0x18a414b856b00aa 0x1516012883110be 0x19ac562844f0bf1 0x25542a285c9089f) (w 0x2d41d78855086e 0x18a407d43af81f2 0x1e3207dc89f117e 0x254a2a2c0250d92)))) (q (q (q (w 0x1ca44c14547804a 0xf741a7880b0df2 0x2fc2d485af087e 0x251449682730436) (w 0x11fc2a2814f0a8e 0xe1a2a2cb530df6 0x1e1c0a7820312b6 0x15162a28ed11142)) (q (w 0x27f42a286c90f29 0x11fc07d843712aa 0x159402a8025016a 0x151601283af0ace) (w 0x42c0f580bf0d29 0x1e545b9837f0406 0x27f431488d31cbe 0x1542a283ad0217))) (q (q (w 0x159c2b280fb086e 0x151601280b508fe 0x2504259807d0ef9 0x211c420862915da) (w 0x3ec21b85451072 0x2d423f856700aa 0x86c4b244b3804a 0x4041028a210f1e)) (q (w 0x15163d986f9119e 0x288410d8ed11e6d 0x22943d5898d040a 0x1543b885451016) (w 0xd3421f80bf0ada 0xf741ff8e79004a 0x3ec4aa843706de 0x12cc24b849908fe))))) (q (q (q (q (w 0x1bd21a6c0b5075e 0xdbc1ee846909f6 0x210c1bf8437040a 0xd3441c883d1082) (w 0x126423f856d00aa 0x12cc73c80b5092e 0x2fc5f4434d804a 0x187c1b585af0d36)) (q (w 0x9423f880b07ba 0x1ca40808da289f7 0xdac2d38b210936 0x1d541ea878e8937) (w 0x2314467878f09e2 0x13c410885188a8b 0x202c45088a50f0e 0x13ec46945458a8a))) (q (q (w 0x126c1ee85451152 0x39e424c89fd0ade 0x11fc07d84370df6 0x945b240fb816a) (w 0x12cc07d83ae8937 0x270c52140fb869a 0x20fc42184f115da 0x12cc73c80fb108e)) (q (w 0x14f207dc025069a 0x814759814f09e2 0x4ec09f88af117e 0x12644aa817f0282) (w 0x2a143c8434d892e 0x19d436243af918e 0x5341c0834b0356 0xf141e381e9038a)))) (q (q (q (w 0xf5403e857d03d6 0x14a20d5c0250f1a 0x2dcc0f5434b89e2 0xebc0d5814f0696) (w 0x1acc48089991386 0x292418586ad0d62 0x15473c842513fa 0x15020d5c02506ba)) (q (w 0x22844528297029e 0x3e41a681ab1152 0x15ac02a8e790a36 0x2d407d85690ac6) (w 0x14643be41ab804a 0x210c2788205124e 0x39e40d58847107e 0x15a42b1856b00aa))) (q (q (w 0x1c1207dc02501f6 0x11641dc41ab804a 0xd367058ed68697 0xd2e05a834b01f5) (w 0x172422c844f12a9 0x3ec1a584710992 0x18a41d140fb816a 0x11441ee834b90be)) (q (w 0xd2c37d829a8747 0xf7421c429b8aca 0x942b6836f00aa 0xd2c4878ec08697) (w 0x1e8c15283a30b62 0x216442f862906fe 0x2554012829b10b6 0x11fc24c849708ca)))))))) (q (q (q (q (q (q (q (w 0x3e442880b510aa 0x388c0da8c5c8537 0x1ca44aa84371672 0xd2e6868aeb099e) (w 0x941bf8d1708d1 0x4c460682fa86df 0xd2c26486fb086e 0xa6e14d80fb016a)) (q (w 0x18e59c80631c45 0x10fc4d8833d0e5d 0x216c278862901b2 0x30342b488570ac6) (w 0x217c05a860108ca 0xa6e07c80fb0536 0x10dc60681b505f5 0x2d41a584c912aa))) (q (q (w 0x255214dc0fb0536 0x21542e484651622 0x2d414d80fb01f2 0xbdc2508e0a8697) (w 0x4c4096806305ea 0x172461283ff1a26 0xee65ab82828747 0x1bec4778e430cd6)) (q (w 0x344c11e8c250746 0x3ec14d834b0b92 0x2fc21e40fb816a 0x18a40128923120e) (w 0x2b243f283191436 0x86c00780150032 0xc742d385b10b5e 0x169c2e48885063e)))) (q (q (q (w 0xc7c18e884d065a 0x35da07cc0f901f6 0x3ee07c8b1b09c6 0x11b214dc0250855) (w 0x942354319804a 0xd2e0128468865b 0x10c21d1c025085d 0x94216442b804a)) (q (w 0x10be012846e885b 0xf1a1e2c0250789 0x941e043c7804a 0xf2601283c88783) (w 0x2b2a218c0251355 0x944914439804a 0x113e0128906887b 0x2bf2228c0250c3d))) (q (q (w 0x944904465804a 0x11ae0128aec88d3 0x2c62236c02515d1 0x945ba446f804a) (w 0x12ce0128b5c8943 0x28f202ac02500a9 0x9414744e3804a 0x13ee0128aba851f)) (q (w 0x24ba28cc0251219 0x945a84529804a 0xbf601282fc8a7b 0x36b22a0c02517bd) (w 0x945964545804a 0x156e01289428a93 0x38e22afc02515fd 0x9434f4579804a))))) (q (q (q (q (w 0x16fe01286408b6f 0x399a2e8c0251cf9 0x9474845db804a 0x150e01285428bbb) (w 0x3a522f0c0250eb9 0x9456c45ef804a 0x18160128cd88c07 0x35fa30ec02512e9)) (q (w 0x94366461f804a 0x18de0128ea48c5f 0x24fa31fc0251a21 0x947734641804a) (w 0x19560128eec8c9b 0x3c2a32ec025122d 0x941e14665804a 0x199e0128df28787))) (q (q (w 0x10ba012c0251429 0x97c33c467581da 0x174c56385fd0c2e 0x22ec2ab85590676) (w 0x29b407d467b9102 0x174c33d861281f7 0x26bc07b80428cf7 0x1482340c7d910ba)) (q (w 0x135c0a483cf0b8a 0x7ac1e483c505d2 0x1a144a08a2b0606 0x318c37a86f10d6e) (w 0x2ab434082d301da 0x19e40df81cf0f26 0x18342c681fb0312 0xdfc145826119da)))) (q (q (q (w 0x229c3ec899f0bf2 0x124425284a70a16 0x20242b8847f12aa 0x1594464856311a2) (w 0x189446f85671056 0x33320a4c8bb1102 0xa7472e44d78336 0x1a1418181e903d6)) (q (w 0xf241f486d70d6e 0xfa61a2837f1916 0x7a40f5829d09ad 0x1b5c35b86850606) (w 0xfa41e480f101ea 0x2fe450288a706fe 0xd1455687d905f2 0x225c16c81d50f6e))) (q (q (w 0x35c430c844308ba 0x161c2c184ab1656 0x21fc45c81fb0b12 0x1594464856311a2) (w 0x189446f85671056 0x6a42c643e98292 0x19ea0d4ca8b1ade 0x298a26bc33108ba)) (q (w 0x135c6b781a919ea 0x189446f814907d2 0x3c0a0a4c8bb1102 0x155c19d83e9863e) (w 0x135e4b68aab0b92 0x3242c1c2951415 0x162658583a28b0f 0x226a33ccd5d0b4d)))))) (q (q (q (q (q (w 0x34dc1e3467b8c4a 0x1f41a280c904e2 0x22bc44787af107a 0x1a061e58a8b0f16) (w 0x6242c683ab1739 0x1a040c28a630556 0xa2c2fb82590e0e 0x2122340c4590436)) (q (w 0x18943dd468f8c4a 0x1a4e31288cc8d23 0x372234ac9a50535 0x1a4c0a786950c4a) (w 0x17ec277867b0d1e 0x1a0622c84430d02 0xa6c37486430e6d 0x189446a8dc910c2))) (q (q (w 0x5ac3408aeb0cf6 0x2bc2b285630ace 0x35742d487e10436 0x110c1f4867907ba) (w 0x19e622f84d708b2 0x230a1dcc3b90b59 0x189444445ad8c4a 0x53c4bb83a28d03)) (q (w 0x27ec1df46958192 0x26dc14d43bf9252 0x10c4b780ed0126 0x21840f489a70cfe) (w 0xef234ec8d51dbe 0x38b47128c811b22 0x3d1c34e8ac913d2 0x1e5c10186951092)))) (q (q (q (w 0x1bec22186251b92 0x3c3a34fc6930cf6 0x1a4434f86af8c4a 0x159c0b5868114c6) (w 0x117c26b84590aca 0x19e42fa85cd099e 0x135c340416b8ac6 0x5ac73a83d91516)) (q (w 0x12aa0b5c16b0956 0x172c3bc816b08ba 0x5ae0a4816b08ba 0x135e06483450b05) (w 0x17fc10bc2170b19 0x1a4434784d709de 0x1e4049886089af 0x218203cca1d0c4a))) (q (q (w 0x1a9431288d50e6e 0x3a3c564821b00f2 0x11fc26b8f47080a 0x173433d869300aa) (w 0x5240b587bf0fc2 0x159c3df833b166a 0x5242b18d5d0aca 0x1e60b586810b5a)) (q (w 0x1e2049c62511a9 0x5ac252816b180a 0x1a040b58149016a 0x158c37d87be80f3) (w 0x52403c8a8b163e 0x1e62d6868102d6 0x4dc0c485610b19 0x135e1a2842a816b))))) (q (q (q (q (w 0x3541adc35b1a05 0x80c021456181b2 0x218446a8797134e 0xd401483788b07) (w 0x41431285828b97 0x160e2e5811d01da 0x3cfc0958ef306b5 0x3d042b086af0b06)) (q (w 0x159c02a80b50556 0x17342b18d5d0aca 0xf6428585f90bfe 0x16b403c8a6d08be) (w 0x1e60b581490d02 0x125c2488d5d0fc1 0x142c4aa45838b92 0x160c22c8e750bf2))) (q (q (w 0x1e42c1c5c907d2 0x36aa0b5c14902d6 0x12ac19a858515ba 0x25842b18e751ade) (w 0xdfc73b88928cf3 0x2284296888a8d1f 0x15f40e5807a8d23 0x984708469f8afe)) (q (w 0x152352c7311cb2 0x364c2fe46c58ada 0xd5c27646c9854e 0xf6a1abc50916f6) (w 0x38d2366c619166a 0x34c1fa4235846a 0x17f4285859087eb 0x328c0fc45918bfe)))) (q (q (q (w 0x1452369c1b30212 0x8443c946d999c6 0x1b8e0b981e68db7 0x1ea376c00b1e89) (w 0x1b8c74346f382fa 0x1adc3428e568dc7 0x1c060808c6a8dff 0x1c1630580410eb1)) (q (w 0x92237c1a108dd 0xbc473640258c52 0x1c463bd83c08e0f 0x1c5611d80a505ad) (w 0x184c392c5810955 0x2522397c4150e5b 0x1cde17f8491139a 0xa0a3aac9150789))) (q (q (w 0x15ac692475b8552 0x1d8e2d98a6e8ebb 0x3f47128d3d050d 0x4dc0b6477b81ae) (w 0x19aa0b6cc9f1942 0x6aa3c1ce0f15f6 0xf9c21747f187ce 0x1c6e38d85209003)) (q (w 0x20460038c230c65 0x21e440ac4af1721 0xdfc3578756902f 0x15446688d509fa) (w 0x159c2b28563188e 0x1e42c785ad0d02 0x116433d844309fe 0x2fe450248238946))))))) (q (q (q (q (q (q (w 0x1d5c34e84fd1053 0x1543cb86af0406 0x110c03c858f0ace 0x117c5ff837b08ba) (w 0x208c2b28dc9119a 0x13fc2d6868114c6 0x158c25184590cf6 0x101a34ec62509fe)) (q (w 0x5dc32946af99fa 0x137c1b286e70e1a 0x208e6b9842a8dcf 0xcb421580ed140d) (w 0x1b3c368899b12de 0xf045d6842a905b 0x1a5c34c89411616 0xf9c58a8a368d33))) (q (q (w 0x12ac2d884fd0796 0x16b460a85f90cf2 0x19ec1a2869d0b1e 0x24c2b28693095e) (w 0x128c27f80790ac6 0x29b471984fc905f 0x13bc2c284ab08fe 0x1a4c04984af105e)) (q (w 0x19ec2b285631832 0x1e42c785ad0d02 0x24e34e84a309fe 0x3ec6b78bab0955) (w 0x306427ec5651636 0x1a7404980790b1e 0x13fc2d686810946 0x24e314885e80f3)))) (q (q (q (w 0x235a251c62911b9 0xf9c45244ff8c56 0x16fa2d6c62b112a 0x22943eb885b05be) (w 0x3dc42d45bf8c56 0x18ac2df88a50fae 0x19ee3158eb48b7f 0x39e2340c22910b5)) (q (w 0x18a4469469388be 0x20be3148dec8d3b 0x5fa37bc6290ded 0x18a43ed487f8c56) (w 0x18ac42d48c181ee 0x23de31587d691e7 0x1ed247ec62b1149 0x18ac44a48ff8c56))) (q (q (w 0x28941f384fe920b 0x241e482807911fa 0x1a72486c105159d 0x128a487c87914c6) (w 0x21d453141498292 0x1bda48bc6291196 0x1bde00780150032 0x211a48ecd5d18fd)) (q (w 0x248631487b90192 0x2e94491c565122d 0x243c2218a9f0a72 0x114c4d0891d0292) (w 0xce42b18dab075a 0x1e420d8335082a 0x1244608491d88ba 0x2a7c23f834a925f))))) (q (q (q (q (w 0xf9c37085391336 0xeb41bf82b7174a 0x297c48b89a1125e 0x1a7437b844300f2) (w 0x4ec09f882e922f 0x126461d493f8282 0x251e31488469287 0x250c2b18565122d)) (q (w 0x52448e8079127e 0x137c0f28c88922f 0x159c4858a2b00aa 0x1d5c1a284af0dca) (w 0x21a4758837f056e 0x243c00788650aca 0x11640a4844314c6 0x267415b41e5922e))) (q (q (w 0xdfc1f388af0696 0x22cc44f856508fe 0x24bc0f2896d111e 0x52448e844300f2) (w 0xc0a0f2c91708b2 0x1ec441f88af852a 0x1ecc4578840921f 0x86c1c2890f095e)) (q (w 0x1adc4f685970b36 0x22be0fd86e90dc2 0x6040648287107d 0x2fc15b8e5b0f62) (w 0x159c1f388af0cce 0x53c4ad8302915f 0x7142e2490f852a 0xc0c0f48521053a)))) (q (q (q (w 0x1cf435b86851456 0xe1410d85990e82 0x12bc03e890f106e 0x224c3f9837f02de) (w 0x20443d488910f0a 0x15c403c8601115e 0x20460fd856700aa 0x19942578e2f0dc1)) (q (w 0x2fc52d888b1146 0x3b4c1438bf9058e 0xe1410d87ef0302 0x20e2457c1d5066e) (w 0x254e3d58ed10d2a 0x254c4abc82905f1 0x204445781fb00aa 0x6a41cb82d903aa))) (q (q (w 0x17d419b832b0be2 0x18642b38af30b62 0x15942ab8499145e 0x245c22c81e500f2) (w 0xd14221891d0292 0x1c414888a915f 0xb640ea8811115e 0xe5c2b285b10bea)) (q (w 0x17c40d484430292 0x28bc30c856715e6 0x126419b832b0aae 0x245c22c807903ca) (w 0x255c45048af923a 0x6a40ea8811115e 0x16c42f885f505b2 0x2bcc51786190ace)))))) (q (q (q (q (q (w 0xe5c2b284990aae 0x1e40f283370656 0x11640a4891d0886 0x211a0a4c563122e) (w 0x23ec4a285ed051e 0x80c3ca41a98886 0x17b62f6830303cb 0x1ac414789630e96)) (q (w 0x184c2d884430352 0x15403c861905b2 0x163c0b58947124e 0x19c1da41a98292) (w 0x3b456782d700b6 0x86c2d783dd085e 0xcec2778a1d0352 0x6444f4837f0df6))) (q (q (w 0x24742b382f9030e 0x145c09b893f0dee 0x1a74517837509a2 0x1864254858f02d6) (w 0x17b202dc0790292 0x249c02d86b50ea2 0x28bc22182f913d2 0x186416c86130b62)) (q (w 0x61c0c8813709de 0x13442b380550a2e 0x5242c7816b06ea 0xb1c17c405b80f2) (w 0x16c1d68cb51cc6 0x1864517891d08c2 0x145c09b86fb00f2 0x5242c7816b09a2)))) (q (q (q (w 0x18a4465405b86ea 0x16c0d4c565030f 0x16e0a4858f02d6 0x380c10d83bf0125) (w 0xa3e02a81fb070a 0xa3c4a3890f0f71 0x20bc0c4862916e6 0x7ec0ea818700aa)) (q (w 0x16c2c685650ace 0x1e4517861905b2 0x163c0b5869d0952 0xd1434a405b8292) (w 0x26844a384431246 0x5ac37b893f14be 0x1ee40f281490b1e 0x5242c7816b16e6))) (q (q (w 0x163c0b581e4851f 0x2e741d643858292 0xf24049837b06fe 0x1b9434289411252) (w 0x3c7c1d643bf8dd2 0xf745648ad50126 0x61c1a283bf0536 0xa3c1c285651aba)) (q (w 0x14e434e844316e6 0x16c2ab8a5f1342 0x5ac37b893f00f2 0x18a402a81490b1e) (w 0x16e25285630ace 0x16ac2d0828b0605 0x1adc50e834b07ba 0x1bec290871f0e3a))))) (q (q (q (q (w 0x289429c82d9095a 0x116455585c914d6 0x39e422e887f0932 0x146c03c805b0d26) (w 0x19ea0a4c37f08c6 0x19c417b815902de 0x47c0cb863505a6 0x47403b81eb03d2)) (q (w 0xa3e03c80ed01ea 0xb6408880df0605 0x166a088c05b11fe 0x14e42d8852513ba) (w 0xa3c08886190c2e 0x117443f84991846 0x1adc52580790d26 0x28ac37a865f0d0a))) (q (q (w 0x30c05f873b0de2 0x1bbc4b78c3f0192 0x23fc22183e70696 0x16c73c8459120a) (w 0x23cc0d085be8223 0x2f1c77582b70222 0x1bc4377894112de 0x52427f83e70696)) (q (w 0x241422188f71496 0xdfc2318e7908b2 0x15b4463411180b6 0x25bc15b81498c56) (w 0x13fc1f3834b0dde 0x39e422c89050886 0x3864512428f80b6 0x44402a828f070b)))) (q (q (q (w 0x16c73c845d08b2 0xdfc231851b00f2 0x117422c83848223 0x146c03c805b1cf2) (w 0x18ac463428f88c6 0x8404d81a6870b 0x127429382bb038a 0xd145d284df009a)) (q (w 0x21ec46384e3095e 0x1b94515890b1282 0x1b844cd842f13da 0x26e1bf83e7085a) (w 0x77c221856d0c56 0x1164482828f09fe 0x3a220d3c05b1cf2 0x5243ab8abf00ee))) (q (q (w 0xa3c27f81a7017e 0x39e422c89050886 0x38da0a4c37f00b6 0xb5c17b8e0d0552) (w 0x17dc27641a785a6 0x322c0b38ef1067a 0x3b479e80fd0202 0x110c0cb8ec9034e)) (q (w 0x69e2c784bd07ce 0x266c47b8689085d 0x156c0f483d30cfa 0x1a4c43f8a4b072e) (w 0x1f402d8e7908ba 0x22d44218791034e 0x324315880510f6 0x23fc05f80c3018e))))))))) (q (q (q (q (q (q (q (q (w 0x117443f832b066e 0xdfc28d80790d26 0xf9c0a480550222 0x16c73c8459120a) (w 0x14245fb80e8834f 0x23dc33d85b1021a 0xb4c10d82f70b36 0x1ba432c88ff05ae)) (q (w 0x241421686e113da 0x308c076844308b2 0x39e422e887f0932 0x23cc03c805b0d26) (w 0x15408881970342 0x1b844cd842f0292 0xf9c22181a7085a 0x16c73c8459120a))) (q (q (w 0x8843c840e986fe 0x1a14074862b1496 0xf9c0d3842d0dd2 0x39e422c89050886) (w 0x3a60a4805500b6 0xc0c14584e10bf5 0x126453582d90b92 0x1a4c22e887f00f2)) (q (w 0x1adc02d8a4b1cf2 0x14e425685210e3e 0x3a427f8aab144a 0x117443f849908b2) (w 0x1e402d86931cf2 0x52402a837f08c6 0x43651284fe81d3 0x18ac3c8807d0eae)))) (q (q (q (w 0x15407486fb070a 0x110c231837f0292 0x39e422e8459120a 0x3a628d807900b6) (w 0x23cc07682d90085 0x2fbc5ce847b14d6 0x1e424c8a4b08b2 0x39e422e869310fe)) (q (w 0x2f1c316411180b6 0x31c44b786d50e42 0x3bc079867f0d06 0x27e4494855b037e) (w 0x23cc76482f90086 0x241422180790c02 0x201428d8e7908b2 0xb6402d88f710f6))) (q (q (w 0x2aac51786191052 0x1f4088837b0756 0x146c22c81df1496 0x12643c880e911fa) (w 0x1174349887f00f2 0x1912021c05b1cf2 0x2aac20386af015e 0x2e7450281050756)) (q (w 0x3ce5d1829a81df 0x51414a8229142d 0x45c6f181f91086 0xf7452d80ed01fe) (w 0xe141a284af01e6 0xb640e881d50ada 0x13fc17c85b10bea 0x2aac51786130c32))))) (q (q (q (q (w 0x23fc48284430756 0x3bc47985a50656 0x23f4315804300aa 0x1a4c43f849901d2) (w 0x1e473c845908ba 0x320c69640f380b6 0x3cc5f785c91e6a 0x1164021805501de)) (q (w 0x117443f84990656 0x3a447e86931cf2 0x10e315807900b6 0x210a074c56b00a9) (w 0xa540a2821b0502 0x27b418181eb0b36 0x1ba437086b70d0a 0x15a41c240ef8c56))) (q (q (w 0x1e4403e80ef056e 0xf9c2b580551492 0x16c42fa82d911fa 0x184c30c84ff17e2) (w 0x18ac46785531556 0x23fc22c89050886 0x39e422e887f0932 0x16c02180790d26)) (q (w 0x16e4bc842a8087 0xf9c3a784af1629 0x3ce5dc8cd281df 0xf9c1e087690695) (w 0x15a44674111868a 0x23f4315814986fe 0x1c40368934834f 0x19444cd808f085e)))) (q (q (q (w 0x1f41e286d70d9e 0x69c2b680551492 0x12ac1e588b5100a 0xe1419f834711fa) (w 0x23dc3158791068a 0xa74037406d8086 0x244047830302ea 0x1a1432882d903d6)) (q (w 0x65c36b82d30d6e 0xdfc03e855b078a 0x15b446780551492 0x3dc07888f30ad2) (w 0x1e4447b806d01da 0x18ac45a887b100a 0x23f402184ab0796 0xd141c2834711fe))) (q (q (w 0x233c03e80e880db 0x382a038ca37078e 0x13ac3a6819103b6 0x268c5128aab14d6) (w 0xf741f384ff0cd6 0x23f40218e7900f2 0x12144f241a7884a 0x24c4217834b01ea)) (q (w 0x30c063844b088e 0x25bc0d3842b0536 0x1c436786d11336 0x1b43c88b4511ee) (w 0x18ac45a887b100a 0x23f402184ab0796 0x15a4568406d91fe 0x52421741a78ada)))))) (q (q (q (q (q (w 0x266c0d388f301ee 0xf2c03888f70d9e 0x18ac47e80430956 0x1024005835907ba) (w 0x10ec1ed8b351556 0x39e403c843f1266 0x18ac3c8806d112a 0x52602184ab168a)) (q (w 0x65c1bf807d0ab5 0xb5c46780551492 0xd6447985690ada 0x2f146008e410436) (w 0x1a6c14a827109fe 0x36436b884309d6 0x2fc038811501ae 0x1e43c88b450292))) (q (q (w 0x10c25583cb1cf2 0x1b444a88ff11fa 0xbdc33d41498c56 0x39e403c8c230c2e) (w 0xaa40ed867a834f 0x2aac53584eb0d4e 0x52419e8bc50cd6 0x1e40368895168a)) (q (w 0x10c255862b1cf2 0x175412f8ac280db 0x91c5ad8a288293 0x11ec59a861905ee) (w 0x10fc4998a6107b6 0x12ac45b898901b2 0x257c2e4862b0086 0x1e403681490cf6)))) (q (q (q (w 0x1b40a482ab1cf2 0x14b2123c0791cf2 0xe1403e8303177a 0x15ac2b480551492) (w 0x308447b88f305be 0x24145f783a71822 0x19ec4af85c9048e 0xf2c73c828b0292)) (q (w 0x12ac3c8807900da 0x1b020a4c62b0086 0x32145f785a50ee2 0x38ac1ed8515074e) (w 0x39e40a4866b0bfe 0x10c255807900da 0x24cc36641498c56 0x11ec5ce811505f2))) (q (q (w 0x91e03c80430956 0x12f40338d391aa5 0x3b2c36081890306 0x35c1b483711c56) (w 0x5fc06c80d10232 0x4e412383a714c2 0x1e456385c9026e 0x10c25588b71cf2)) (q (w 0x91e0a4862b00da 0x9cc2b5814f00a9 0x3241c283450d32 0x2c9c14588430ad2) (w 0x5fc60883711c56 0x91c4828bef074e 0x52456385c911fe 0x12ac1e5862b1cf2))))) (q (q (q (q (w 0x52603c806d0086 0x17f456381a71e9d 0x5242e98ac312be 0x1b473c804300f2) (w 0xdbc03e86c480db 0x268c25e8907119e 0xd141c285070ad2 0x255423f8e790086)) (q (w 0x125c31588b710fa 0x1e4036849111fa 0x31c4984149920a 0x10ac223809702ff) (w 0x310447f859b0696 0x17e427f85b10b5a 0x22d440280431346 0x21f44aa835d08fe))) (q (q (w 0x124447e862b116e 0x39e4482807900da 0x111c078817e834f 0x3104088832d0856) (w 0x11fc45a88050b5a 0x22dc43e895506ba 0x23dc24888fd0c56 0x434482807900da)) (q (w 0xe1447f84d9095a 0x1c5c0d384ef0a0e 0x1b444cd89ed12de 0x39e40a480710d9e) (w 0x124447e849712aa 0x22dc43e879100da 0x23ca038c62b00f2 0xb7c42181971c46)))) (q (q (q (w 0xc0c1d781e905b2 0x1c2c03e86b70d0a 0x15ac26c80551492 0x141c25686fb070a) (w 0x268c1458a2509de 0x12444aa8e790cd6 0x22dc43e8791092e 0x1b447b862b0086)) (q (w 0xb6441040f180f2 0xa9c52483030cf6 0x17f42b586b70516 0x13642d888cf0e16) (w 0x23f423f8c971722 0x143c27780430922 0x1e403689551cf2 0x43631588b710fa))) (q (q (w 0x10ac0a884471701 0x2c2c0f584e31882 0x1c2c38486850daa 0xf220a4c8b5100a) (w 0xe441bd8061105a 0x23f424c847f0a6e 0x54603c806d0922 0x24dc0d885f31035)) (q (w 0x1b2433d855502a2 0x1f40a484dd028a 0x233c2b580551492 0x23f41ae810d095e) (w 0x13fc02187910922 0x143c277837d070a 0x1e403689551cf2 0x43631588b710fa))))))) (q (q (q (q (q (q (w 0x43402a85871085 0x13bc40a88cf0ad6 0x124447e847f0c56 0xe1427f807900da) (w 0x6c42e58db8821b 0x15840a8835b0cf6 0x10c4828e790552 0x21f44aa80710796)) (q (w 0x13fc2d6862b116e 0xdf403c806d0922 0x32441183ae8293 0x292403e81491086) (w 0x17fc3c8856b00aa 0x4342fc860d0baa 0x3c424884ff0b5a 0x39e4482862b11fe))) (q (q (w 0x52603c806d0086 0x5461bf84af08d9 0x17e42d88149119e 0x39e40218385021a) (w 0x23fc48288fd08fe 0x3c427f85ad0c56 0x43603c806d0922 0x15b41e4807d00a9)) (q (w 0xdfc1a586f11282 0x16b40868569119e 0x23f423f80f109fe 0x1e403687910922) (w 0xb402240f18c56 0x17fc1bc8147031e 0xd141c285071346 0x1c41e580f1067a)))) (q (q (q (w 0x1b44aa8e790086 0x18ac45b887d00f2 0x65c3a4402d920a 0x292403e81e90792) (w 0x12bc467856b00aa 0x1a144a0873b0b2e 0x1e4437a86f10dde 0xb440db876e808b)) (q (w 0xdfc16988cf0ad6 0x14a41a580ed11e6 0x23f423f8045065a 0xdf41c284ff11ee) (w 0x16c41a7833d1806 0xdb42fc860f0c1a 0x125c24880f9178a 0x1b473c802d12aa))) (q (q (w 0x10c31588b710fa 0x3dc01b404580f2 0x210c6a888f305be 0x2fc06c80d1022a) (w 0xa2c02283dd06d6 0xdb42fc85ff0c1e 0xb407c84ff178a 0x125c24c88fd11ee)) (q (w 0x22dc03689550922 0x1e473c862b10fa 0x183410b402d8086 0x267c2fc85d5006f) (w 0x10c03c847f0752 0x30046cc84ab005a 0x11623180431636 0x11fc13989d90631))))) (q (q (q (q (w 0x35bc14a814f06fe 0x20c43d1885910ae 0x159458d8331008a 0x257402a802d0ac6) (w 0x10c21d80bf00f2 0x1c21d80d9008b 0xb42b3858f0086 0x17e43078d5080db)) (q (w 0x42c4a340719b42 0x35bc08a847f00e2 0x36406883310666 0x10c21d8b1b1b32) (w 0x158c2b380550b1e 0x1c6016856500f2 0x1b546318eff0789 0xdfc33e86831336))) (q (q (w 0x186423f8c6281e3 0x1ab42ac82f71296 0xba416183030c66 0x53c68f8ccd106e) (w 0x7ac0cb81a30336 0x80c03e80f103d2 0x22444cf87850516 0x1c44d0888d1126)) (q (w 0x1e403685630aca 0xf9c18a83dd0086 0xb42b3805507da 0xb42b3804480db) (w 0x1c4021843b01b2 0x163c1ee806d0f96 0x3b94432404587ce 0xf9c021804500db)))) (q (q (q (w 0x1cc46cc85f8808b 0x24c37b807081e3 0xda038c9a11182 0x267c5458d6f0be6) (w 0x174c2ea80431cea 0x267c6a1803780f2 0xde2085c04300f2 0xd44aa84a70be6)) (q (w 0x22430c86150052 0x18cc683855905ee 0x277c08582c31c8a 0x2194003899f0ace) (w 0xb403c8043111e 0x3b9401b80f08053 0x42e021843b01b2 0x11407680710052))) (q (q (w 0xa61ee802d07ce 0x25041e4862916e5 0x249c49082710d2e 0xea40498ac9128e) (w 0x1a742d7837f0436 0x159c02a85630df6 0x15940c3834508fe 0x2d3c6b780f91342)) (q (w 0x24fc016804300f2 0x5ac25184630dee 0x11601683dd0052 0x16ac0518c830175) (w 0x1c624b85cf0846 0x118c26886fb0fc1 0x35bc30681a9084a 0x10c251854f00e2)))))) (q (q (q (q (q (w 0x1bdc49f8079008a 0xb41ee802902d6 0x268407c872480e3 0x5ac251804500e2) (w 0xb402184630052 0xe9c2b18daa8053 0xeb424884750956 0x19e2022c04300f2)) (q (w 0x174c3bc40718922 0x28e73a8d6f0956 0x14b426c82e90dcd 0x1adc4a0890b0606) (w 0x86c2cc87410e7a 0x12bc08e8b6f059e 0x172c0df8ed1068a 0x222c450856103f6))) (q (q (w 0xd6c76680551706 0x159c08585650b1a 0xdc307860d0586 0x17e445185b10baa) (w 0x2554253850b0ac6 0x1fdc44e87cd0146 0x39d44cf828b00e2 0x1e402185df0ae2)) (q (w 0xf74014804502d6 0x3c9c4344037805a 0xf7403c80370636 0x174c2fc40298052) (w 0x28e6bb8402806f 0xd2a05dc5650059 0x3ac41bf84af0e36 0x1244007887910d2)))) (q (q (q (w 0x162c255847f12aa 0x153c29c84cd0a16 0x4346288724821b 0xb4014816b0aca) (w 0x21e2086c0790086 0x21a407781498ac6 0x35bc43a806d00e2 0xf2c2fc85b1099e)) (q (w 0x1c601b816b0956 0x21e2077c37f08d9 0x54643a886902a2 0x42c05080c31115) (w 0x2cc204821b01da 0x333464a82cf05a6 0x7ac17481a310a2 0x1eac18181e91252))) (q (q (w 0x219c3e6889d1da2 0x1d0435b868501de 0x163c01484af0b2e 0x124423f802d02d6) (w 0x28603c860f0b62 0xc0c2cd89db1359 0x1bd437786b70e76 0x284450837f0696)) (q (w 0x11fc016816b0052 0x1e430785b10922 0x166c5dc832c8143 0xb3c169821b01da) (w 0x14a437583028167 0x228c059885905be 0x2e0c0df80a10faa 0x16340fd8189139e))))) (q (q (q (q (w 0x1542b181511516 0xa42ff85670516 0x124423f803702d6 0x1c430784cf0b62) (w 0x1e4021802d021a 0xb42b280430bf2 0x325c2578148806f 0x267c43a806d068a)) (q (w 0x141427785b10be6 0x21d440b806c80e3 0x11fc248895510d2 0x141403885630c26) (w 0xdc27784cb0a16 0x10c03c816b021a 0x44201bc029005a 0x5bc4d085c50742))) (q (q (w 0x346c08a882f06d6 0x185416b82f705ea 0x66c29c821b049e 0x14842ce8121032e) (w 0x12bc049859715c6 0x159c0c383a900aa 0x24fc2b886010aca 0x1e4016858f1286)) (q (w 0x1bbc39d86f11456 0xdc34e837f0696 0xb42b1847f0052 0x184a038c037075a) (w 0x1c439640a18b02 0x1c603c8043005a 0x10643a78b1b1341 0x35bc4a083cb07b2)))) (q (q (q (w 0x165c23f873d0956 0x1a741bf84af08da 0x16c42b28563030e 0xb402183ad00e2) (w 0xdc49f86f70052 0x35bc20c80a080e3 0x118c24880450956 0xdc49f86f700e2)) (q (w 0x11603c8043005a 0x185c460837f1459 0x2d3c2e783ad0a72 0x128c03c849713ea) (w 0x1c601b869d008a 0x11fc24883a90759 0xb402a80711ade 0x10c01b893f0dee))) (q (q (w 0xb4049856700f2 0xd1402d4071806e 0x2bac4d0874f1242 0x27d42e78bc9075a) (w 0xa42558d6f0796 0x10c016893f0dee 0x61c02284a300f2 0x2ec37d80370d3a)) (q (w 0x2b44202404380e2 0x31144908ac90ace 0x3e41bf89a1068a 0x11fc2488497075a) (w 0x1a7437d80710086 0x128c03c802d0052 0xdc05d8187008a 0x3e2014c02d0ac6)))))))) (q (q (q (q (w 0x6400d402d8922 0x31442c64037802a 0x29f4055811c8087 0x33c008800b0112) (w 0x16e0208bec808b 0xcb2038c1011c89 0xf9c215407987ce 0x2864e1846a8127)) (q (w 0x126a055c2d9093d 0x2c2c21540b38422 0x3be102805a8177 0x1192085c68f0789) (w 0xa424f410d99ae 0x5464a0846a8223 0x9b42ff416b878a 0x2e2c228417f850e))) (q (q (w 0x62653b846a830f 0x2c020c7ca2b08d5 0x69e29d86230082 0x11420d4c0af0489) (w 0x85e0a7826f0d36 0x8c2123c07d0c39 0x9cc126826d812e 0x1adc34d830704de)) (q (w 0x16c228820f0416 0x32242ca842e851f 0x17546b142b786fe 0x3a3418542bb827a) (w 0xa435688370422 0xc0e01480410f0a 0x3a4a1acc2691d35 0xd0c72c435b8606)))) (q (q (q (w 0x12445ce43439bbe 0x1f410181ea86df 0x53c22886850f0a 0x225441b85651122) (w 0xa41ad881d0606 0x6261bf81888607 0x105c23980ad0809 0xdc62b3805486b7)) (q (w 0x158c6ae8ec5100d 0x1ffa1bcc239027a 0xdf641c884107ce 0x20fa1c2c437153d) (w 0xea64238627141e 0x1b0a1d6c1510e9d 0x127a1d7c3d1079a 0xb7c08843bf8422))) (q (q (w 0x100e2c48468879b 0x322441c4405868a 0x108e10880e2882f 0x157a21bc2e10e09) (w 0x24d414d44638b66 0x2cac22c80fa88db 0x21f479e8c4e8947 0xbdc75a44a782c6)) (w 0x56c25384dd85ea 0x94f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14362820694),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(18,1139531660124684344),(20,129),(22,139104530178263),(24,118761685377159),(27,13087326224),(31,10035389090458142646279),(32,3383424),(33,626472924403049029917168238768),(34,126456119541907),(42,1425454),(43,138554572284025),(45,8590393392),(46,145657470096019569166547280476480911769634),(49,1094478076094898315),(54,14497112150),(55,16616688715103144019930474951534026758),(56,9335079424828693086347),(60,12765664863547799822362),(61,297137347494716228791800496162),(73,12618090910408099020822),(74,4612194984015327109137),(77,39881505112516378977911500244181696534),(80,3022976),(81,73148498570862451714842824),(85,12684623920),(89,66528037232657),(90,623994626214584623076549796009),(91,1859759),(92,73450656103665879947215002),(93,1932092074401251350),(96,136355549028477),(98,8486475169636829028506),(113,8389091376),(116,1925166),(119,70376327938095),(120,75264635367604908268863682),(121,104878595014158172287361079),(124,133605495619799),(125,69521647338553068435865794),(133,100953940049993600305070094),(134,576524531696025650),(136,491568),(137,657601420891381775),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,8966158069546815512711),(153,873793445264703622),(154,37782879880570133010530333),(161,1026919682631073959),(163,1089998668676251814),(164,16174833770),(165,13208413748962376736809),(168,2744448),(170,10846928735012546469894),(171,10847144907794660253719),(172,10847144912192706764806),(180,284756435538809090376894529542),(181,70374113493006),(182,623978908260229533159916683398),(191,75264192524140601371189414),(194,16711983286),(195,8590426168),(196,576520133112717354),(199,2973824),(201,13356005721448725102683),(204,8389107736),(211,563013732679901244),(212,1089987120515678387),(213,576511335945879578),(218,972895730502393991),(220,38690238422652148917960751),(221,1053937981860438154),(222,1053944578930204810),(230,968380584526274698),(242,136347495309359),(249,7583793199),(251,9187577558973267247304),(256,13577348635934796931113),(265,14020088508102268911645),(266,972895728690126986),(267,4722830384421281349679),(268,131953543487656),(270,1035927973007777808),(272,1360113478899417105),(278,11289668611578937106450),(279,282280555164959807612756787240),(280,2312442300355490579888528234397714),(282,968375087236817043),(289,950361788171845811),(290,1089971177462849682),(291,4722830383871055749137),(292,4722830383870988599310),(293,52174511276858908223245567086349860904),(298,11806492730052850417711),(299,138551150149809),(310,2312442300355490579888528234397719),(322,824256598410469415),(327,2596430713752214895135509665071138),(332,123617129618052973334986786),(333,1540279456911474758),(342,16644513974),(343,1441222253261217809),(347,896373164769245056595105497114),(349,9335174029561348718773),(353,1121528812863414441),(369,11585118260682304167978),(375,15089999657227509891106),(377,2515266397298923014271456770277404),(381,8966085996559346057350),(382,4722884455657577693222),(385,14362787926),(396,1558296054712582170),(403,972895731106586825),(406,1558296054712647706),(417,76171514204273961841655988),(421,1558296054712647754),(422,76473745663674068514472104),(426,126458200129735),(427,616563963369094313988234461318),(428,59822521210098784730594229708680224808),(429,121510397894811),(433,2329668603827925542803029412029136331589442111276283396130),(437,8412710711340798935190),(439,139102919409851),(440,1974318),(444,1094507213153018030),(446,856725237389530740534217719834),(450,626472622208505632654161010882),(451,1441218404903411729),(454,316950433158366403938015133756),(455,128657491853515),(456,73148720008353628869181578),(457,128656552321162),(458,128657491845258),(465,1540279456911376406),(466,238056952037424),(468,931005871429744064899861381174),(470,4722848424660730306640),(471,15053052125886106181698),(473,13392899209596144156732),(475,7890714018136336801451453955981327),(476,604188189753717388217981264050),(478,1135009922515615898),(479,70376327970833),(480,183623811153990),(481,188030850195478),(482,183623811153934),(483,183623811121166),(484,183623408467982),(486,3959816221),(495,508937547372871694),(500,16376553667),(501,19109680895795185690677187267669344262),(503,12470404365078758055954),(506,972895731307700371),(508,128108541304966),(512,133603750527158),(513,576509136654090262),(514,576517383058546710),(515,1089988771796639890),(516,1089990970819895442),(519,921139219441970303187357696050),(520,7627107077052457967525339045756980),(523,109415830275254040306040874),(526,623997044361407791257462669479),(529,68727060520977),(533,1540278906820018198),(534,1540279456911474710),(535,1558295504352788506),(536,8389001245),(539,576529479028670523),(540,563016481593032760),(542,576491542320398358),(551,576527280542253112),(552,3539072),(554,9187505488733838868674),(561,4722929499351238410332),(562,3408000),(564,3506304),(565,3473536),(566,465522895143708307142464802077541291606022),(567,4722848400468722704410),(568,9335174031210683580598),(571,1441288232415264816),(589,8120623152),(590,34760233285634986286137366),(591,8590426160),(592,1504258905759424519),(593,75264118800223499019944130),(595,76473413370054423262584944),(600,68626507063708111711061391168284483675),(601,12323397936965328486480),(602,623997044361407791257462661287),(604,2150183021712667094620374800023562),(605,1117027414004367540),(606,16242262243),(617,136351656706108),(619,1540287703248683030),(622,9335133469124001595504),(625,100954161410866409458188302),(629,9335174031209676865718),(635,2454431560583041301546289728946210),(637,68723436568618),(638,75264524628593670855655618),(640,76473708765686721662124212),(641,13282196226605859799080),(648,9150666052579047956630),(649,7158178969948368552070),(650,1080992019110232232),(652,4722780864068108902429),(661,9150458859502760444038),(662,1504258906229702670),(666,8855473083357954695207),(670,563012083009781840),(672,576524531696156754),(673,4722848401019082522671),(674,70372703993885),(675,3440768),(676,544999334170386520),(677,2515288693821595256373964144181282),(678,13429788193594314162220),(680,13208413754460270772294),(685,2951812344557387202574),(686,1135039063399415980),(697,4722884453457749278807),(700,563016481593065532),(705,1139547611231822045),(712,616566985757439349450776002744),(722,120960977576075),(731,576493741612089370),(732,1657453313316962408),(733,1657395039200706577),(736,1441222257623244817),(737,13724918087124272185396),(738,307042983687456028022492430370),(739,10884029392041627942946),(744,563012083009323025),(747,9335169527061367193780),(748,9298262528113656627335),(749,28455182449),(750,63145347830456800377835441619514777626),(752,563012083009585200),(757,601708682971479263127449272524),(759,68727060521007),(769,4722884455657577725994),(770,576487143736950822),(776,13577380161131920097297),(782,4722830383871055749134),(783,31133049948863736691679246),(790,14351864145614343323654),(791,576493741612023834),(792,14315123789751604543522),(793,963869287847886934),(794,14942159955973048975366),(795,66528037232687),(796,15089887040847405711394),(797,1094495120404332698),(798,13577366650333239574576),(799,4722884429816101527578),(800,5111781311528574055189794104475704),(801,3547451),(803,13208332681419566800943),(804,3318031),(806,4722911480553876947000),(807,3514641),(809,14499591230488700059682),(810,4722929496602325114972),(811,3514649),(814,576522881690099729),(816,15532622434706970304559),(817,14794739135668052885538),(818,103371644061172647422779414),(819,103372086837060417840930838),(820,3186983),(821,1139547611231617208),(822,2150183023526277184971203076702218),(825,3219763),(826,1558330689328922698),(827,9187573052623585460403),(828,1121528813132144856),(832,8855274888140710928435),(834,3547439),(835,118209782169742),(837,14315123807345938333762),(838,14647165200672710262850),(840,100953792421997815033102350),(845,3547447),(847,4103511361042210280158765329497078970909524002),(848,1026919682631098536),(849,111834825621627465345155122),(850,76171514204273961841918163),(851,1121529912375042229),(852,9298262516566905512115),(853,80273610948675),(859,3547457),(860,14942313105852063088706),(861,116010826260627),(862,1035908187906162790),(863,1089951383434608754),(864,1080944184179867760),(865,15052993570294320398402),(866,1892398),(867,9187564044322335940742),(869,80273610948636),(873,542274261241364605049249054859),(874,3514703),(876,8855486620552029077654),(877,133048558297137),(879,3023191),(881,411078048925822023393198867443441444667426),(886,8486470648443270512787),(889,297137347494716231541116469282),(892,1053922586415644778),(893,15705358563),(894,111829881547431942942285874),(895,130872972157224901929197582),(896,129205167079563),(897,35063091988392191935791142),(899,11806492736653476880413),(903,136355885244595),(904,1504323236316921926),(906,842273747041968275),(907,3449191),(916,136355885326525),(919,9335151512112028360915),(921,1441220604195176496),(923,329433212765968109785490082213854163648651),(924,1117021357562339383),(925,3449203),(935,12322906983029065572432),(937,626468388938756412872705859722),(938,202865264640014),(941,1121496924475957398),(942,986403778860368010),(943,9335151511563212128460),(944,145657470096019569166547312004427082432546),(945,930969599781064652067789275161),(946,1103514963975757970),(947,1117027414004408500),(949,9298276039463033012434),(950,5132066196407620016681475903127746),(951,7158142940600452857990),(952,127008090284167),(957,7932942225992777425031),(961,5132066197314093011453614564507799),(974,80273610948632),(991,133605831188693),(1007,921139219441970303187357958226),(1008,9003105606939157643476),(1010,819735405792378934),(1012,837749804301860922),(1015,1026919683100868776),(1016,4722884447410435317786),(1018,16980418748),(1020,981864992377716826),(1024,12765664862997775466522),(1025,1441222253462618141),(1027,8633923006042299809964),(1029,576519582350270546),(1031,133605831123122),(1033,1135006073687965820),(1063,12214280208),(1137,1094495120471548102),(1138,842273746773524627),(1139,196819561537603),(1140,1139544310817661106),(1141,626472924513747514806054297794),(1142,136347495833649),(1143,9335147005211651268781),(1144,3383655),(1146,8929260079443331440723),(1148,4722875449006535180336),(1149,3449209),(1152,3383599),(1153,13872496542763753201752),(1156,316949223900487379383126261798),(1157,3481959),(1158,8634062617630748295306),(1160,100615380738099),(1161,2170465435547780508135207559380998),(1162,3023183),(1164,11142297321521979711530),(1165,103366642720795),(1167,175929444204591),(1170,131948912025659),(1171,16644489273),(1172,11142315338119512449038),(1173,8965991420966902775942),(1174,1396182408629731366),(1175,76473487368719694414119116),(1179,139104596893867),(1180,316944991036607069319193665562),(1181,626472924366146514227314466984),(1182,963850593868234838),(1184,3481935),(1185,1139547061408899277),(1186,3449143),(1188,1053963273782313099),(1190,3416379),(1191,1134987379708313724),(1192,19084608424911073897227272737965378333444705984738815713230877),(1194,1139536064882999490),(1196,3481903),(1199,139104597278893),(1200,14765744323),(1201,3383607),(1205,777500098112323837167787278395),(1206,16980418780),(1207,3449175),(1212,2810191),(1213,1139544311555612853),(1214,76472970792326687394119834),(1215,3416445),(1216,133606032556210),(1218,8966085996559346000006),(1219,120409073827982),(1221,7932924192900087103622),(1222,102814740168794),(1223,96217603424395),(1224,102816082477195),(1225,14430003350),(1227,1139547611231699122),(1228,3383631),(1229,3416411),(1231,9335174030109896622264),(1233,1139547611231748312),(1235,16911933499),(1238,126456320278589),(1241,138554169442365),(1242,13208413754460270542886),(1245,1035923583082487942),(1247,16711983288),(1248,102816686727315),(1249,3481969),(1251,94905289007702009469853725),(1253,3383667),(1255,101716705263788),(1259,1661892041892446258),(1263,102816753819802),(1266,2028448957264014187361744988487686),(1267,13651113095330943262770),(1268,1094477526137757862),(1270,3416435),(1271,842270998598467723),(1272,11142315338119445266446),(1273,4722636725238720970766),(1278,16643465271),(1280,9150639005139001606187),(1282,120960977617083),(1284,13208332681418425950255),(1286,1441222257623359536),(1288,11843327642267988451354),(1289,139104597278781),(1293,136352528539703),(1294,3514715),(1298,76473745663672971553325268),(1300,986406528176316550),(1301,3481963),(1305,11585073225236054728730),(1306,3416427),(1307,1504261105521393734),(1309,13429788193594314154028),(1311,977399329055998120),(1312,14698438810),(1313,1657456616482340918),(1314,1914089222441812010),(1315,108208048306936699987705926),(1316,16107552817),(1317,16106528815),(1319,14020088508102268911676),(1322,118211594215559),(1324,118211594494102),(1325,120410617782426),(1327,1026940026482163906),(1329,1121521666105114818),(1330,16644513965),(1333,1139547611231649980),(1334,1026942225773822146),(1336,136903694032953),(1337,120409141239978),(1340,1914056233065988110),(1341,73450729886136376067539078),(1349,1085492868750647490),(1350,9298280542513307254996),(1354,1094477526070509718),(1356,977399330868134008),(1357,1094477526070542490),(1365,1139547611231781084),(1366,133048557756431),(1368,1035858154019414040),(1371,1094495120471548054),(1372,95667377791114),(1376,1094498968963555482),(1377,139104597270716),(1379,136905573990569),(1380,1094498968359362743),(1383,8633918497494601515146),(1384,1053958323832209555),(1385,136903627784342),(1387,175930249510941),(1389,120409141239986),(1391,13356005721448725102666),(1392,990912328303599755),(1394,134702725243050),(1397,1099011914909311159),(1399,576519582283071502),(1400,130306826453197),(1401,1139544862318362829),(1403,8929210537655118815371),(1405,626472924476817990714052501698),(1410,9335151509363786055874),(1412,1058466323049701515),(1413,3514711),(1414,16107872467),(1417,1139544312226996437),(1419,1121530462131069129),(1421,8486475169637500256450),(1424,118761685926023),(1428,75264635363109006095343816),(1429,136903963369680),(1432,8486331036855090659496),(1436,1094478076094898330),(1438,626472924218563573681246240962),(1439,9335147007963584700620),(1440,76473745663680668939780263),(1441,13577348635934797389872),(1442,16107872465),(1443,124806851911818),(1450,13651153627726985224245),(1451,119861331779735),(1452,8929061901822569136274),(1455,1441214006856900633),(1456,127005942538375),(1457,626472622208501129054197973186),(1459,4464621029226359226415),(1460,1121529911972421813),(1464,1139544862318100653),(1465,136347495292943),(1467,1117010367546597430),(1468,133603012305043),(1475,73450729886136926427529384),(1487,1666466560019808338),(1488,98967590600720),(1491,15089945614031377539106),(1495,940909693458729988909940834361),(1497,4722875446807511892016),(1499,103366642786331),(1503,487304290122605574901487157182466651111458),(1504,2434178864865653283477311055216692),(1506,8929206035155875692742),(1508,1139544311555875029),(1509,1139544311555596466),(1512,118207567044679),(1513,1630361895557636173),(1514,13318999609771288756258),(1516,76473192009122789901680778),(1517,76473524199153047258488986),(1518,1135043461982617789),(1521,73146911988722182323912850),(1522,8929066404872709161106),(1525,576493740806717457),(1527,8929215044004330766538),(1528,1090000317138518221),(1536,1089990971021205705),(1537,8929264583050610270409),(1539,247605539200129040543652315146),(1540,1666466566462398514),(1543,73148646149317537614151818),(1544,73148646153823890047664332),(1546,76171514204269013838307544),(1548,9298280542513911234761),(1549,1441222257891827768),(1550,175930249535536),(1551,103916131229862),(1552,1139539913106481325),(1553,1139547609687875765),(1554,1099011913835569335),(1555,8929070911221921120426),(1556,1090000867967975594),(1557,1135044011537080521),(1558,1121529913046376658),(1562,1089990971155439762),(1563,1544798451580682290),(1564,1666466560019677234),(1565,9335169527061703000269),(1566,626472622208523650349258932396),(1567,12618090910408166268950),(1568,12618090910408166268998),(1571,75264561522083467676434626),(1572,4722884455656839667799),(1573,1139547609419415733),(1574,7969961822627082592394),(1575,58639839069354977142194310),(1578,12359881541468409315402),(1579,1139543211641364653),(1580,78624343506991),(1581,1080963969751326737),(1583,1135007165749575709),(1585,1558304301117038618),(1590,1711543788650594357),(1591,14315123789751940145186),(1593,1441222253462593561),(1594,14905419600110645796898),(1595,120410617757883),(1596,102816485294234),(1597,819754099772031030),(1601,139102986346675),(1603,66196437098682903925309578),(1604,1630361895557619754),(1606,842273196279382070),(1607,1094478076094660755),(1608,1139531664621707437),(1609,1121529913046163637),(1610,103366643761299),(1612,1103514961828012178),(1614,1950085030084952078),(1615,138551150141612),(1620,873796744135131270),(1621,8966135548799832473746),(1622,114852675792886373519163437),(1623,1035946125889290383),(1624,1035946125889290374),(1625,8486488680434569994374),(1626,1094498968963571890),(1628,3367548648892260790728930442054176270729756678),(1629,73450582456316567458594962),(1630,8929066404873044705419),(1632,1441222253462552605),(1633,118207634554904),(1636,13872496542763753201720),(1637,599232499111764944048062873734),(1642,15369437304),(1645,11437499272096421175334),(1647,4722636725238720970790),(1650,136351656124432),(1651,11807033199945849471023),(1653,1121530462130905270),(1654,134706416558269),(1655,129207314784410),(1657,69823878784448976383066262),(1660,1878064273109434418),(1661,1441220604195102737),(1662,120410684416142),(1663,100615448510550),(1666,117659959222411),(1668,873799495061913738),(1669,1139531665762648237),(1670,1094498968694874259),(1671,8634058074443668545626),(1673,9335174031210079281335),(1674,120409074057386),(1676,103366643761291),(1678,9298276039463032791218),(1680,76473487157030168680571050),(1681,995415378779332754),(1682,1053962723422060682),(1683,792729753094504583),(1684,833262149740863630),(1686,1099011912761753775),(1687,16711983319),(1688,968389380350853254),(1690,37783396502000237560561704),(1693,96217066496016),(1695,118209245298823),(1696,986406528444915883),(1698,968374534997622918),(1699,968374537145409671),(1701,136903627686038),(1702,8744783630964809621698),(1709,8929061902373466005673),(1710,1974499),(1711,1139547611231781052),(1712,8486321992267675230262),(1713,9335151511563211866284),(1714,1139513522210095274),(1715,13577348635934797389871),(1716,9187564045973885362352),(1717,9335115476166841483452),(1719,8892357585203820658882),(1724,9335151508814030282946),(1725,138554572144701),(1728,76171477315281164491440278),(1729,15200693639618360639505),(1730,891813343278465159),(1731,7158165463545855164550),(1734,1612345848116207654),(1738,6752183951195412414550),(1739,986403780873633931),(1740,8597218685024632193218),(1741,73148498570861897797746822),(1742,599229175598796675348692066443),(1745,58639839069350577686372486),(1746,8412710713540292042946),(1749,1053963273782313164),(1751,9298276039463032750258),(1752,73146875099735434166681735),(1755,13208386729564038815782),(1759,119860794843274),(1761,8486470646242636619910),(1762,74055635513298410416554126),(1763,599232499111769452597506064552),(1764,1135033558256771143),(1765,101167351849095),(1767,75264635363083714307678375),(1768,133605830647955),(1769,133602945056915),(1770,75264635363083714307678358),(1771,873798944500670602),(1772,8855225365589321138288),(1774,1099011915244781735),(1777,7158165463547801387146),(1778,76171514204269010885206166),(1779,9150675058121249792105),(1780,9150639029324163661929),(1781,1139544860908798132),(1783,13087727702),(1786,103366643605651),(1789,623996742166819330510323900585),(1790,13651113095330339184727),(1791,9335169527061702738093),(1795,76171477310752275358351477),(1796,465521978879489530049099808910),(1797,124806650757288),(1798,8412557571359201657000),(1800,1135041812513841332),(1801,133048558297169),(1805,113643749955257346237980728),(1806,1099011914909573335),(1807,1094495120471548039),(1809,1094478076094898346),(1810,1094477526137757831),(1811,68915671629080378624761991),(1813,136903225057464),(1816,626472622208523650349258932401),(1818,968375087236792467),(1821,968375087236694151),(1822,1612345298024849446),(1823,9298280542513306992820),(1824,11437499272096421175318),(1825,1121521114201645228),(1826,76472970648196653763477643),(1829,100616455241785),(1830,833234658325659677),(1833,98967590600728),(1834,34760565385583354886971479),(1837,1035926881885814886),(1839,9150620988537844391975),(1840,8966144560948835467414),(1841,1094502817254269082),(1844,11807051246230196125743),(1845,1139544311555645621),(1846,1441222257086529583),(1847,11437247068317056942099),(1848,1819518574713471015),(1849,7158165463547801428106),(1850,16711983320),(1853,124806113878154),(1855,968374536943911051),(1856,2434178864865948503441732438204450),(1858,1010195646232350740450671951938),(1861,202317723664401),(1863,8966135553199758000274),(1868,117570471139428292293156874),(1869,891425031574052344718489354278),(1870,1139547609419653304),(1871,4125806661722910743014263376384913609589063714),(1873,11142099159290017587238),(1875,623997043402050974995499638963),(1877,108203325485551235583762519),(1878,8634098644228005576842),(1879,13208337187767973240879),(1881,9150404814659709632569),(1882,1080962878159519856),(1884,594245071879327059109264850984),(1885,9187573055923462537397),(1887,108203104088588605979025455),(1889,9150639005135377129515),(1892,8855491099955487432747),(1895,1080990361923018823),(1896,119852807610383),(1900,8486470663287348846742),(1901,9298276039463033053394),(1902,118209849516210),(1904,7505115550093248009750285254524978),(1906,14497276099),(1912,8523269561548874596490),(1913,1094495120403906699),(1914,8929291605748087439565),(1916,131957100691503),(1917,73148092724462484783751307),(1922,284758551601751309691830812694),(1924,1035945570160394329),(1926,111225787635561995961163824),(1928,12322934004626560786446),(1929,100954456603872458485456943),(1930,1035947767908229147),(1931,7158178974346951868550),(1932,1080930438539321431),(1933,601709891971126388097375862978),(1934,1094495670428688586),(1937,1932103070188789786),(1942,8855473103705027756171),(1945,8929174493463661822102),(1948,73148683042805687247913099),(1949,102814740168732),(1950,1080966725309087856),(1952,1094498968963309715),(1953,1116995522328051832),(1956,599229175598801197092744413318),(1958,5132029044302060292531397067882630),(1961,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x383475a825f0505 0x3cf2270c15b116e 0x12d477044ed82c6 0xc1c14582830436) (w 0x151c228873b0d6e 0x13b454d856b05b2 0x59427081d10052 0x58c62744a7894e)) (q (w 0x58c79e84a710fa 0x3762270c287094f 0x26442538d2911ca 0x151c39d8ee089db) (w 0x7ec02d44ff9c62 0x30f416284ec8a0b 0x138411988b71c1a 0xa42a3873b1dc2))) (q (q (w 0x129c54a856b0ada 0x13fc69344ed8436 0x3b8427681ad05ee 0x15b42b585470e76) (w 0x8cc10d84a7152a 0xa44c8823b0d82 0x16c0fd8d2689db 0x3ad40d6828b0052)) (q (w 0x8cc27084ed0552 0x129c4c8823b0d82 0x27ba253c4a70512 0x33c06a86c11e7a) (w 0x129c13c84e1894e 0x2bdc1c5873689db 0x7e404d81d5114a 0x1ed444a8085089a)))) (q (q (q (w 0x15ac46780d91a12 0x2fc0ef887d0ada 0x8cc38a88d909da 0x8f446b84a704fa) (w 0x34646f1409b89c2 0x129c43e87150136 0x6cc6eb409b89da 0x26e253887d0136)) (q (w 0x101438b8443148d 0x13861a284af0a8e 0x13b4253887d1ce5 0x10741328dce89ff) (w 0x9f40ad82cd1c8a 0x26c27684a7116e 0x15b40048f3d1536 0x2292132c4ff0366))) (q (q (w 0x1d94676849d1292 0x6342ff85fb0886 0x12bc16981d51d6a 0x7e410d8233119e) (w 0x231c13282810ad6 0x225454d856d11ae 0x2fc06c8f3d010a 0x2404d84ed094e)) (q (w 0x26e27f81b30022 0x99646a84870fa9 0x217a0c7c18f0a4d 0x6dc5f142cd852e) (w 0xa4232441d8e02 0x129e10281e6893b 0x5640b9817501d5 0xc5c290887681d7))))) (q (q (q (q (w 0x104c2e141598626 0xb8421b860702e7 0x15f20bac0410eb2 0x2b4469244ed8eaa) (w 0x3462083c011020e 0xdd475344ff836e 0x8f471f85150662 0x9e42b3856d0466)) (q (w 0xf9c3518c3e86eb 0x27b44b78a410ff2 0x2fc10d84650a8e 0x8ec35f812b04f2) (w 0x4540148cff047a 0x145664e84508a1f 0x384420384150bf9 0x1496102863c8a2f))) (q (q (w 0x342a049c3450125 0x25543b6852985ee 0x51c2848507001a 0x12642944509801e) (w 0x286050857e8a53 0x11a287c0d50a1d 0x228a1bbc19506ee 0x1f522a7c8a713ce)) (q (w 0xe3c034455f93ce 0xcd420d84790232 0x36411d85170202 0x1fbc28781af0ac6) (w 0x8cc4df8e3f0a1a 0x207a1c7c23d04f2 0x207441388251e0a 0x10143c2441b9056)))) (q (q (q (w 0x23d421645618f1a 0x80c2184581880a 0x15842c0889b0f96 0x365c20d854712de) (w 0x110c01480150676 0xe3c0ec82d28b03 0x40405f821b0b02 0x159c285823b0a2e)) (q (w 0x143c0d7856301b2 0x26fc71f850d0fde 0x8f413c82330686 0x1aa42c284aa83b3) (w 0x8f471f81d90bfa 0x4420ecc2790466 0xe3e169834385b2 0x1a140f4807d0ac1))) (q (q (w 0x15947a4841b08a2 0xe3c0cb82c5036e 0xa4221837703f6 0x764038850d0586) (w 0x26fc2b380d90202 0x9e405f823d0436 0x766287800904fa 0x3a2a162c02908d1)) (q (w 0x1e3461f83778dbe 0x1e3a1c7c8c91142 0x242c74584d9095e 0x19941a286e51386) (w 0x1e4c1bb86668837 0xdde1c7841b114e 0x1e1425789d71d15 0xddc44b88931122)))))) (q (q (q (q (q (w 0xa7429f8c068837 0x28ac186857d1912 0x1d0439e86b71386 0x1e1425783d50b32) (w 0x225c44988911116 0x153a186c0290f52 0x199229fc59b07ce 0x14fc39f854f9616)) (q (w 0x199c4bc874e8ac3 0x158446888a71c26 0x23d461b8c3e8ac3 0xc342b088c91142) (w 0x313c16c841b0986 0x15bc0fd81df0136 0x51c023816f032a 0x110c22f85b100e2))) (q (q (w 0x17fc2fd8e3f02fe 0x12c00a80090566 0x30e2023c9bf0202 0x110c39585fd1396) (w 0x1e3447a838f1d16 0xdd2025c8c71192 0x6cc0fc818d00e2 0x9e44df850f04fa)) (q (w 0x14fc4f6846482ff 0x8f410d80290b62 0x17f42218376831b 0x11c277804b031a) (w 0x143c119827d01b2 0x8f405f827903b2 0x1384467418d8436 0x13bc0258029031a)))) (q (q (q (w 0x8cc13e80d9008e 0x2fc13c81d90a1e 0x1d3a0c6c21b047a 0x1e4c7098e8b122a) (w 0x63446888a711ae 0x36402384ef0096 0x9e413e850f03b2 0x86c11e8233017e)) (q (w 0x235c0f9882a8097 0xa4524849e831b 0xb4c1bac2d9061b 0xd5c2b687ef035e) (w 0x40425e80090096 0x143c0ec80d9137e 0x8f4119827904fa 0x1f40bf881c8097))) (q (q (w 0x1cac4cc83c500ee 0x1e141bf8e8b07aa 0x12c44988951116 0x8f410d804709de) (w 0x9f413c80bf0466 0x11e28780d903b2 0x11c2b5837509fd 0x2812023c50f03b2)) (q (w 0x38fc28b850714da 0x26fc796835700e2 0x9f413c82330476 0x12f40ec80150012) (w 0x36457b81011e72 0x12e2878047047a 0x12c36981d50e6d 0x3d246ce8af70716))))) (q (q (q (q (w 0x36408080471e72 0x24119823b047a 0x1022023c1d90a1e 0x6bc0ee404b8832) (w 0x76622e8e9c82ff 0xf1a13cc2f10ee9 0xd94379435787aa 0x60c4ef86a086eb)) (q (w 0xe2e1538eba86ef 0x8dc2e683b90d4d 0x3241d14237854e 0xee60238286871f) (w 0x106e01d80391529 0x12f638a81d11be9 0x7441bb8e0b1301 0x97c0c1823d1536))) (q (q (w 0x4b418e8ac886ef 0x39ec56444e18252 0x4438a80a9097a 0xa241bb8b38897b) (w 0x29ea1bbc23d0506 0xddc6e880b709d2 0x8f400584bd0512 0x143e09e8d20897b)) (q (w 0x145e2488a5f1add 0x19c3af870f05ad 0x124423c847b15c2 0xee414045618212) (w 0x1606101878e8773 0x41404380d50239 0x161e15483b88b0b 0x37d408e458982be)))) (q (q (q (w 0x165e1028ec88b17 0x169a2cdc4531531 0x159c1bc45a18b92 0x16b619a8b3e86f3) (w 0x16922dfc4951875 0x2c65945a5891e 0x172e3128c1a8b87 0x31322e7c62b1cd9)) (q (w 0xcdc6bc45d59dca 0xec61d88ef48bdb 0x4d22fbc0091309 0x18ac3834135890e) (w 0x191631087628c7b 0x1702328c0110ea5 0x3b9458d45c18c52 0x196673a8c148c53))) (q (q (w 0x35aa32fcee51b31 0x188c1c646678fea 0x6e631181b8871b 0x12e205ac1910169) (w 0xc742c841918242 0x164631186548973 0xfaa311c62b1765 0x4420e43eb862a)) (q (w 0x3ee77280fa883b 0xc2202bc0570c81 0xcac2f646418052 0x1936313864c8bdb) (w 0x10da231c62108c5 0xa9c49d44378c4a 0x19560848efa8c4b 0x15a069c0d30dd9))))))) (q (q (q (q (q (q (w 0x5740fc40578bbe 0xbd4705467b810e 0x130c26d467d85ee 0xb961728cac89b7) (w 0x12441c28d4d08f5 0x145e1f88516870b 0x1ae233fc3f10c51 0x184a241c4850906)) (q (w 0x133c26688bb01f2 0x42e08586908d07 0x1e1c4528f111141 0x5141dc46899116) (w 0x1a4603e87908d1f 0x23d2349c1511e21 0x14fe08689ed0a7e 0x217a34ac295030d))) (q (q (w 0x16ba34bc7a3054a 0x20c234cc3ff0482 0xa5c46c42cd859a 0x85c3d0469d9086) (w 0x76c55542178f62 0xbc443041db94d6 0xa6a351c9a70f8a 0x2bcc52f429b868a)) (q (w 0x4ca353c96d1ade 0x3243d846a9836a 0x1abe14d842d107e 0x18c235aca630bfd) (w 0x5e43058c6d0392 0x642305c309060e 0xafc15e80530382 0x7061458edc8323)))) (q (q (q (w 0xafe03181bb1c45 0x10f2364ce2514f5 0x2ddc1d446cd817e 0x1f4103861e8753) (w 0x210450688d2840f 0x1b3e014805a8c3f 0x202a368c1d51921 0x21a423f86d38052)) (q (w 0x1b41f388790922 0x357c440849110d2 0x75c09f833b03aa 0x141c36884970932) (w 0x1b472a88748dbf 0x13bc434888110f2 0x7ec308878c8dc3 0x1bc44e188c70052))) (q (q (w 0x13bc1bf8e550696 0x1b7c37089550a16 0x4fc368847f0922 0xf9c0ea81d71abe) (w 0x3dc16988588c23 0xa43f846e581da 0x18443ea86e50dcf 0x1b4423f81d5039e)) (q (w 0xa40208d828c23 0x229427781fb0f0e 0x357c37089550a16 0x4fc23f81d503ae) (w 0x1b4424886110dbe 0x1b96014846a8c23 0x1b944a08e130e9d 0x1b4424888a711ae))))) (q (q (q (q (w 0x75c6af88c911a2 0x2554285861103aa 0x75c6af86df0dc2 0x1b4423f849103aa) (w 0x2f1444b4611827e 0x86c0a287028dd3 0x16c42f982cf0772 0x224c1818615095e)) (q (w 0x2f1427780071122 0x25541b686110dd2 0x73c09f86df0dc2 0x75c6af849708fe) (w 0x1846368849103aa 0x20e441880290a31 0x242c37245198f86 0xd2a370ceaf0dbf))) (q (q (w 0x228447a885701e6 0x2112079c5190dc2 0x15407988c90dc2 0x2f1427f8dc7000e) (w 0x141c1b6856b0722 0xc6c2d885f312aa 0x1844614861506f6 0x4fc09b813d09de)) (q (w 0x126424b847f039e 0x12440ea81d71abe 0x266c24e40f38da2 0x17fc145805a839f) (w 0x3ce07981fb0052 0x210c3be807d1e21 0xa42824519907e 0x125c07985008a0b)))) (q (q (q (w 0x4f40eb81d50da2 0x1406368849101f2 0x25522f9c37f0789 0x2552308c7d10f92) (w 0x172456346d18a0e 0x1bae10183cc8dc3 0x1eaa376c1a10c5d 0x3aac35e46ef852a)) (q (w 0x235c74587928de7 0xc1c2e7869c8def 0x9dc01e47038052 0x38ac1b483730266) (w 0x12ac08b83db0652 0x22041f3810c8267 0x4cc531886910ca 0x4dc0258ad300e2))) (q (q (w 0x16c42948029027e 0x86c64a855912be 0x74c167804705a6 0x1aa2099c2f70c32) (w 0x424497876d14c6 0x4fc2e9813312c2 0x1564610895f0a52 0x18640e982d3192a)) (q (w 0x1bf4463410985ee 0x225446b88a5119e 0x18642ac8b448267 0x1d9c25584bb05ee) (w 0x42609e895f0212 0x17d400789bb0771 0xdce09f813714c6 0x15540d884ff0721)))))) (q (q (q (q (q (w 0x42424882f70a52 0x298c079817e8363 0x14a409f801500b2 0x17d41dc405985ee) (w 0x1d40ee80f303de 0x15bc0d682d300b2 0x14a409e85d70c2a 0x13b20bfc1b105ee)) (q (w 0xf5437c87f906fe 0x1dc69d80870422 0x15bc04d8dd51c12 0x32541678029008e) (w 0x2204624886483df 0x378c1c8c86910f2 0xa409f836b14ca 0x46c0fc436b88fe))) (q (q (w 0x7bc2b7836b04fa 0x46e16982cf192a 0x228c4458eab1141 0x1c408d41ef9152) (w 0x74c24b8c950812 0x5fc29c860d03ae 0xbdc08484910362 0x46e09b813f0a52)) (q (w 0x4320bfca5f1805 0x75e1f387f1176e 0x16c4014847f05ee 0x3bc40e436b8212) (w 0x17fc145836b112a 0x4f425d8a630a0e 0x46c2b684970a52 0x42409f89550052)))) (q (q (q (w 0xd442848a6486d7 0x1c4778812b04ee 0xdac49b82cf192a 0x46c17b8137027a) (w 0x42409f89550362 0x1b8c48d8c6286d7 0x11ac02d8a1d12b2 0x63410282c505d2)) (q (w 0x235c3ec882b11a2 0x6fc1b588b91012 0x134423f82f704ce 0x4240d8811b0ada) (w 0x14242eb418d8052 0x3d340e9816706a2 0x4f41698e450ca2 0x15b40d882f7026e))) (q (q (w 0x42409f89550236 0x65c76881e886d7 0x9dc1a885088977 0x141c02c85ff0256) (w 0x14a409e85d714c6 0x255408d81b105ee 0x1661b58109027e 0x16429c85bb0f0d)) (q (w 0x256425d82cf192a 0x207c102846b1386 0x124417b818d114a 0xa4084811b0ada) (w 0x6c4248847f0722 0x37ba02cc0290212 0x5fc4aa418d884a 0x4fc08d8059031a))))) (q (q (q (q (w 0x16608484910a52 0x125c4aa8a8b1ad1 0x22040eb88648237 0x3cc08d88691dca) (w 0x15942d8856706e6 0x1646ff855916e2 0x4fc084847f0922 0x16617b85290052)) (q (w 0x13846af8a651c49 0x388c03184bd03a6 0x3e202cc2f700b2 0xb7c31740f38c76) (w 0xa943cc410981ee 0x5fe2c78c188237 0xa4c6378ea30c61 0x1fc124418d851a))) (q (q (w 0x32c737419f833e 0xe641d085208363 0x39d412f834c83af 0x97e535866b0dc2) (w 0x76c5358d1305f1 0x12bc42b427792f6 0x358442042f990b2 0xd460d08918869b)) (q (w 0xdae16b856d1b85 0x19821b9c02902a1 0xf2412485470a3e 0x292a1c8c34502a2) (w 0x76c12f43998ac6 0x14c1a489e484bf 0xd7c1f683e31912 0x12bc63183c903ae)))) (q (q (q (w 0x25041bf85f31016 0x11a450e846b1456 0x233417887d280a7 0x22e46fe888c86bf) (w 0xf8e26384c1113a 0x23421f6c53f08c9 0x232446e88df1e1a 0x1e3437e878e8977)) (q (w 0x16a283c78709c3 0x2c6d845099492 0x155610883cc8a7f 0x3a3c05680a906ed) (w 0x862054c23d1592 0x18c35142198272 0x3b6c590456f85b2 0xa8c2f283628ba7))) (q (q (w 0x15b43e04363853e 0x46c70d87d31cd2 0x15c402086ad0e96 0x1f6c2d986010c4e) (w 0x46c32287988bcb 0xf5403e85f28237 0x19461e58b2a8c77 0x18a2330c2110f1d)) (q (w 0x1d1c0ba4327864e 0x13ec5d3859302eb 0x28ac29d82e30a46 0x69c22886430bb6) (w 0x2e9c0ba46a985c2 0x164c5e0857a82eb 0xb8c29184fb0d52 0x190c2ed8a2b1386)))))))) (q (q (q (q (q (q (q (w 0xb840d3841308a2 0xb8e29d8437073e 0xe7c17183650ec1 0x1ccc2f0857b0526) (w 0x114435b85db1386 0x10dc17081a70826 0x147c1e042e38a76 0x7c1d143658daa)) (q (w 0x2741f78635078e 0xd942ce8adf08ce 0x2034361836106ce 0x2c2c36a88bd1106) (w 0x27b42ed8a2b08d2 0x104c2b880c108ca 0x14ec21b82e1034e 0x7e36e885f034a))) (q (q (w 0xc945e984af00f5 0x176c5158577003e 0x14ec0ba8ba7086e 0x4bc42f85710182) (w 0x22f4107880d0416 0x7c1d7853c803f 0x2e9c0ba82291466 0x220c40682e30d52)) (q (w 0x3042288643117a 0xb840d384130ae2 0x217c469853b086e 0x7c14685ca803f) (w 0x15c406084510d6e 0x159c46c401f90be 0xa43ca849f0422 0x1ee42f82b91402)))) (q (q (q (w 0xeba060caad0a29 0x375c14441758b7a 0xb8e2b388d68573 0x79a192c3010495) (w 0xb740e1885d0d1e 0x20ac0fe849f1056 0x79e014846b12b2 0xd960ff82a100b5)) (q (w 0x20ac1b3c2030d9d 0x225c29680ea873f 0x2fc06c866901ce 0x18c401f809103d6) (w 0x195c36a89590dfe 0x11ac22881e70c9e 0xa7442288dd08d2 0xa2c14a82a1054a))) (q (q (w 0x22e44048aad073e 0x1e4c41582030052 0x158c46b403f8f6e 0x30201fc03f1c26) (w 0x22e442e81a1064a 0xa41b284510c86 0x237414a884503ce 0x20ac01f88d1054a)) (q (w 0x7aa01fc7b70516 0xa42288685155a 0xfc1dc81451056 0x237414a88450516) (w 0x1e4a01fc7b7054a 0xfe415803f0406 0x1adc01f82af0f25 0xfe014882b08a2))))) (q (q (q (q (w 0x1bda048c3a10a95 0xa46f380410e56 0x32f416b88d7008e 0xfc0d985670ada) (w 0x1a5442240c18202 0x368c16c80cf0f6e 0x1afc0528029007e 0x2322060c8810182)) (q (w 0x8c42b6809f09ae 0x61c0b8824d038e 0xa5402d827304e2 0x2fc01f88b91012) (w 0x114434d84691616 0x1edc42288970052 0xacc01f8d8501ae 0xae060802b0072))) (q (q (w 0x143a01cc44d071d 0x161a04fc1ad00b2 0x2b947068c3d02b6 0x16a060cd63059e) (w 0x61a073c62b0db6 0x2e9c17781a704a6 0x79e2b3803e81d7 0x15b401f423191ae)) (q (w 0x1edc14a80e684a7 0x1d3c37442318462 0xc9612988c9114e 0x199a1b2c56b007d) (w 0xa2c16c85391c56 0x220402d849f0afa 0xa4020872b0796 0x379c37b405b8db6)))) (q (q (q (w 0x104395857100b6 0xfc17182530052 0xa94226802480b7 0x232427886f6871f) (w 0x311a1cfc57104a6 0x1d3c1e088a706f6 0x22ec22c8897068a 0x234412988c91102)) (q (w 0xc921d0c03f0ad6 0x17fc4aa849106da 0x15ac46883a10956 0xa2c1cf88dd03b2) (w 0xfc44088bb01ce 0x1b54020872b00b6 0xfc171802908d2 0xfe01f82e31c26))) (q (q (w 0x1cac01f86db0975 0xa412988d70082 0x293c0b981a680b7 0x202407583010e8e) (w 0x1d6401f88df1172 0x3792073c0290082 0x15ec42e84ef0056 0xa7415080e701c6)) (q (w 0xa4020872b0516 0x237c29d8231108a 0x1f62015c5df007e 0x16c3db802b15ae) (w 0x1041b286ad11a2 0xfc46f802911ae 0x124423d402b83ce 0x8941f2859c807f)))))) (q (q (q (q (q (w 0x1c84391862d0d1a 0x15d402dc54d0b8a 0x14401181c902f6 0x36dc0f6860506c2) (w 0x11ac48584510d0a 0x63c1ce846513da 0x359c02a40e7895e 0x14e4020872b0ad6)) (q (w 0x282075c7b90c4e 0x1eec177854902ea 0x1e943cd82d90c32 0x81427886270f5a) (w 0xa8c22886b70612 0x15ac02a820516ce 0x1ee4313844301d6 0x115c78d80f908b2))) (q (q (w 0x3ae3d887af0f4e 0x2d8c3dd85b30a91 0x1ee43d387af0056 0x114c22b844301d6) (w 0x1ed2075c4590f62 0x3ae2b480eb0ac6 0x179c24082991d09 0x66c69a8591089e)) (q (w 0x8043a581930312 0x28ac020872b0a76 0x18620b9c62708d6 0xf1429c86d7074a) (w 0x8141ea807d09da 0x5d6313837f0ee6 0x4146618e610709 0x25540ba87ab0ac2)))) (q (q (q (w 0x1ed43cf87b30f72 0x1e9c075856d0aca 0x5d622c84570f5e 0x1ee409886370f41) (w 0x64e2b287b508b2 0x10e41458b61124d 0x2b843ce81930056 0x115c2218a6d020e)) (q (w 0x1ee43d787a714be 0x64e075879f08b2 0xa8c24083d100b9 0x118c2f08189053e) (w 0x14ec10286270872 0x377421a8a9480bb 0x1e740318bdd184a 0xac098823d097a))) (q (q (w 0x1eac0b987a100ba 0x1ed40ba87bb0326 0x1e6c2b685650f3e 0x114c22187ad0f4a) (w 0x297c1cb84590f72 0x3ac3d987af0f4e 0xfec4b5405d89a2 0x5ce2b287b48263)) (q (w 0x4c40154175834e 0x1ee40ba85b10b66 0x1e9c53687a308b2 0x114432184570f5e) (w 0x4c607587b300ba 0x1e8c09882e70f31 0xfec4be413180ba 0x5d622b8459070a))))) (q (q (q (q (w 0x1e620c4c6ed0d89 0x1e8c3d9818905be 0x5d407680eb00ba 0x1ebc3d381310f76) (w 0x4c431381728263 0x24e2098c4590f72 0x8143cc82df01ee 0x1743d1856d0f3e)) (q (w 0x3ac3d981310f56 0x1e6202ec1730052 0x3ac3d981a1026a 0xf74258802a8263) (w 0x84c1c684630eb2 0x4d629d848705e2 0x1cac0b9ce8b0ee5 0x1ed427886270082))) (q (q (w 0x1743d884590f72 0x6264aa8c3a82eb 0x13dc170840d0c11 0x179c17285990446) (w 0x15043a587590e76 0x18842d980410a8e 0xac25781890f76 0x1e9c3d787a50f36)) (q (w 0x64e3dc87b1072e 0xb8412581a106e1 0x5f431082e5052e 0x163c3d6844f0bce) (w 0x1e9c52f81750326 0x190c22184570f5e 0x1043ac874b08a2 0x3ac3d987a30c42)))) (q (q (q (w 0x79e22c87b900ba 0x38743d5813106e1 0x1bec3dd81e70b62 0x1740ba87a30326) (w 0x1e9c52f80eb0f66 0x110c22c84570f5e 0x10d414189268263 0x113c10d828b0b5e)) (q (w 0xa416c84430a86 0x1a9c30c879f0b62 0x4c44aa85570ace 0x115c22187a30326) (w 0x3ac37d87b314be 0x5d422c87b900ba 0x4c63d787a708a6 0xa2c56484350d91))) (q (q (w 0x16c4014844f124e 0x25540c485670d4e 0x1bec52f84570886 0x11643dc805d01d6) (w 0x1ebc3d3845302ea 0x37ec5c341898262 0x166410d81c08327 0xa2c0c9802b095e)) (q (w 0x1ec42a3844f0e76 0x1ee43dd86210f66 0x249c22741938ace 0x1ee43dd86210326) (w 0x4c40ba805d0886 0x64e22c818901d6 0x86c3cf8927042d 0xac57585a90ace))))))) (q (q (q (q (q (q (w 0x18840c985b10b66 0x5d409881890f76 0x1ee4075805d0df6 0x80c3b9405d88b2) (w 0x1ab40cc830901d7 0x18842b3879f0082 0xc9a098c7bb0f72 0x5d62558d6f07e6)) (q (w 0x1ebc59583d909f9 0x626098805d0f4e 0x36415585630169 0x1ad407c85cd156e) (w 0x142c60c83d90bf2 0x1ebc0c480fb065e 0x1594098805d0f4e 0x3ee0a88a36816b))) (q (q (w 0x2d42b2802d02e9 0xb602e87a70f5e 0x1dcc014807d00a5 0x1e7c3d687a50f36) (w 0x11fc3d8802b0ace 0xb42b187b30f56 0x1ebc02e8d6f0922 0x19fa098c0b50f4e)) (q (w 0x54602e81310662 0x17409883310c51 0x14840e2805a8313 0xd24242804f0b82) (w 0x1adc39d8a2b0682 0x11ac07d880b15de 0x12bc0c784510a8e 0x1d143ef405b86fe)))) (q (q (q (w 0x16c39d83410906 0xf742a380fb1016 0x158c3d984af0312 0x1e6401481510f56) (w 0x125c25583cb0ee6 0x1e6c3d881310816 0x18042b887ad0f4a 0xb4015805d016a)) (q (w 0x2ac6d1402d8aca 0xa400489910202 0x11a436a84b280b7 0x174055c3d50052) (w 0x1dcc108805b1986 0x2d63d3802d0f6a 0xcf43d983d501f5 0x4143d5843f0ad6))) (q (q (w 0x84402d8cc3016a 0x1ed402e87a70ee6 0x91a02dc029005a 0x1e8410280b58052) (w 0x1dc43d8802d0f6a 0xa2c077413180ba 0xb43da81310ef6 0x1e7402d879f0052)) (q (w 0x2ae408e413181fa 0x54602d8cc30262 0x4740a880310f39 0x1dcc661805d0262) (w 0x40408c80aa8063 0x23c020864a8157 0x1f4102802907aa 0xb43da806900d6))))) (q (q (q (q (w 0xf5403e816a80d3 0x1ed4014806906f6 0xdbc3d54069805a 0x17442ad87bb06fe) (w 0xb43da83d500fa 0x65c03381b70f66 0x4043b980ab00d2 0x16c3cf82050062)) (q (w 0xc601687b500ba 0x1dcc3cc82110a89 0x1e8c014802d0f6a 0x1b444d140318062) (w 0x8443b9405b84be 0x1a601484d280bb 0x1ae1708baf0b95 0x23e05b8e1d01f1))) (q (q (w 0xaf2055c4710055 0x4661148cdb03c2 0x210a098ccb50055 0x22a20a8c7b50192) (w 0x10ac1f387ab089a 0x124423c416b8746 0x64e68e802a8313 0x666420834d082d)) (q (w 0x175a0dbc5af0055 0x12444b041c58b1e 0x12b42ca81b683c3 0x116431441e787ba) (w 0x149a100c31d0652 0xaa0d2c1a50706 0xa420242139b5e 0x81e1ea8206842f)))) (q (q (q (w 0x952111c8ed11b1 0xa405042258052 0x8c66f488ce8143 0x5e4114828d0321) (w 0x91e01486cc8323 0xaa129c07d0439 0x8e4015425587f6 0xa662d3802a8473)) (q (w 0xaa171c5ab0055 0x24ac01542e5896e 0xc262cf802a85df 0xc12185c0290615) (w 0x163c12243058052 0xc962c78408848b 0x17a2194c5c90055 0xfdc01543418052))) (q (q (w 0xdb62c7840686cb 0xaa1b7c3ff0055 0xa42be43838b46 0xe76014857a871b) (w 0x18221cfc0290c0d 0x8f401543a18052 0x906120802a847b 0xc1a11fc23f0055)) (q (w 0xa42bf43078052 0xebe2c78764874b 0x2a321e3c58f0ecd 0x2b2401543d18b1e) (w 0xf96560802a87b3 0x10f21f7c76b0055 0x2aac01543f38052 0xfee54a802a87ef)))))) (q (q (q (q (q (w 0xaa1ffc5ad0055 0xa402044059792 0x101e014844e8083 0x151a204c02908a1) (w 0x2de4015440b8052 0x105e3df802a881b 0xaa21bc80f0055 0x238c015443d9626)) (q (w 0x11462c78c10889f 0x2fba229cafb0055 0x163c61544638b1e 0x119e2c78c0088cb) (w 0xaa234c7e10055 0x163c5f8446b97b6 0x1206014857288e3 0x27ca241c02918e5))) (q (q (w 0x32ec01544858052 0x127e2c78cca892f 0xaa256c58f16b1 0x324c01544b19a26) (w 0x12de2c78cbc8967 0x196225dc0291981 0xa417e44d38b1e 0x135e647802a85fb)) (q (w 0xaa276c0290a81 0x34b401544f7932e 0x147e70f802a8a2b 0x37fa293ce1d0055) (w 0x163c703452d8b1e 0x14f6575802a8a77 0xaa2a0ce230055 0x357c015454593d2)))) (q (q (q (w 0x15262c78dc48a8f 0x17622a5cbcb0055 0x163c61e454d8b1e 0x15865b4802a8ab7) (w 0x16da2b9ccab0055 0x398c01545778052 0x15f6730802a8af7 0x17722bfce6b0055)) (q (w 0xa42a145878052 0x1646535802a8a87 0xaa2c9c66b0055 0x3a3c015459592f6) (w 0x104601484108b3f 0xaa25ac58f0969 0xa430145a39b02 0x16a601486048b4f))) (q (q (w 0x1872157c029055d 0xa431745ab8052 0x16be0148bea8b5b 0x24222dbc58f184d) (w 0xa431f45bd8052 0x15e2c780568b83 0x371a2e4c02912a1 0xa432e45cd8b1e)) (q (w 0x175e78d802a8ba3 0xaa2eccb410055 0x163c6ad45db9de6 0x17862c786548bbb) (w 0xaa2f3ca7b0055 0x3d0401545e99a1a 0x1816474802a8c07 0xec2303c02919bd))))) (q (q (q (q (w 0x163c2df43b18b1e 0x18262c78f328b7f 0xaa30ec58f1b35 0x374401545f78bee) (w 0x3e607c802a8c43 0x11da124c0290491 0x3c7401544778052 0x18e031802a8c4f)) (q (w 0xaa05cc0b90055 0xbec015462b91de 0x17ae2f5802a85f7 0xaa0d5c0290355) (w 0x100401544eb89d6 0x18be33b802a8803 0x250a31fc58f0d49 0xa434f464f8b1e))) (q (q (w 0x51e2c781468cab 0x303a32bca9b0055 0x163c49746598b1e 0x199e01486fe8cbb) (w 0xaa051c58f0145 0x1684015466b944a 0xfa61f4802a8b43 0xaa33bc7830055)) (q (w 0x163c64c45838b06 0xa3e014828e8cff 0x339a346c0291005 0xa40c7468f8052) (w 0x1a5659c802a831f 0x10721bcc3790055 0xa41d6441d8b1e 0x100e0148402875b)))) (q (q (q (w 0x38fa1c5c38b0055 0x163c1c2469f8b1e 0xdde1bb802a870b 0x30d2352c58f17c9) (w 0x12f401546a78b1e 0x436014810c897b 0x39a2349c0290d25 0x163c02546a98052)) (q (w 0x8de11b802a8097 0x143a20dc41b0055 0x30b4015450f8b1e 0x4ce2c781328d7f) (w 0xaa0edc1db0055 0xafc01540f381e6 0x4260148108857f 0x61a1dfc029077d))) (q (q (w 0xa447c41878052 0x16ee01485ba8d9b 0xaa237c02908dd 0x1a6401546d18dc2) (w 0x1b26364802a8d33 0x187a305c0290c15 0xa40cf461f8052 0x15be2b7802a833f)) (q (w 0x1422077c02901dd 0xa402945098052 0xe46014839080a7 0xfb62c7802907d9) (w 0x14fa1f1c58f07c5 0x97c015453f8b1e 0x1b5e55b802a84bf 0xaa0d4c58f0351))))))))) (q (q (q (q (q (q (q (q (w 0x9dc01545d38ba6 0x2a6054802a84ef 0x27a36dcdd30055 0x163c060409f8b1e) (w 0x39e01480e68183 0x3ea0bac1750055 0x16c01540fb8052 0xa6014806a80b7)) (q (w 0x216a015c08f0055 0xa3c452406b924a 0x23e41c87f7113a 0x10bc132c37f04c9) (w 0xb1450e808f065a 0x50c2948a5e811f 0x249c047857f0d06 0x29541ee86a708b2))) (q (q (w 0x58c01d815d0baa 0x2c00482b3028a 0x159c05b80ed001e 0x23e69f81050ad6) (w 0x16c420382230d9d 0x62c0fc82cb0a2a 0x10cc493803d0092 0x3c221845908ae)) (q (w 0x14140ca403d8ace 0x249c1ed8529001a 0xd3c01782ad0a22 0xf421f84eb0956) (w 0xc9407c857f0d06 0x159c05b800b161a 0x23c69f81050ada 0x88a017c08701ae)))) (q (q (q (w 0x129449386cf004a 0xbc5908ad30886 0x302017c0d70ace 0x16416382cb0fea) (w 0x34fc01783fb1a8e 0x23c2b5856701ae 0x28fc2fc82b0805f 0xb2c2a68d290db2)) (q (w 0xa1c1fd8d4704b2 0x23c2b685671a7e 0xf6017808701ae 0x7e410c82570b6d) (w 0x57658683248183 0x249c02b83b50b35 0x2b4c22184a50952 0x1cc2ae815d1642))) (q (q (w 0x159c00580c1035a 0x15ac00483950ada 0x21c06b803d011e 0x15e69f8105005e) (w 0x1e5c3c381350ee9 0x26cc6bd82110f2a 0x174c58686cf030e 0x8443c34073924e)) (q (w 0x61c4d98d7b146e 0x23e16286d50d9e 0x17fc14a84ef1485 0x104047872b0516) (w 0x1164328843f067a 0xf402b80f900e6 0x2dc06b8031005e 0x34fc082856b0ace))))) (q (q (q (q (w 0xf60208758805f 0x15e2438f230589 0x6dc1ee81cf085d 0x1be44c6837f01da) (w 0xbc095812d0ad6 0x61a039c0fd0202 0x330c646808f852a 0x1cc082861d01b2)) (q (w 0xbc07e810105b2 0x144c09582cf0ada 0x1ce080802f01fa 0xb64698808f1985) (w 0x3234039831d059e 0xbc07e81011a8a 0x330c14a83f28183 0x86c6988135817e))) (q (q (w 0x3234039831d0182 0xbc07e81011a8a 0x287451582b68183 0xa5416286e507e6) (w 0x264c0db80bf1986 0x3b406081970596 0x4b42b586f9131a 0x35146468073063a)) (q (w 0x1ce01780fd0202 0x63c257856d0d79 0x1cc1bf86a5032e 0x1a92060c02f04ce) (w 0xbc06087f91a82 0x264a060c26700e6 0x4d610d812b026a 0xb5c0db831d0251)))) (q (q (q (w 0x4b403980c1026a 0x15ac37c40c1805e 0x2f2060c02f0182 0x10ec058841f04c6) (w 0x2f62d983408163 0x474096c1f506d5 0xbc03980c101a2 0x135c1b780b08183)) (q (w 0x1f92058c0d10482 0xbc09641359a8a 0x4d403980d1023a 0xaa060c02f0182) (w 0x954502816d0c1e 0x39fc25b8085005e 0x3040d982d305ae 0x2140b6402b80e6))) (q (q (w 0x39fc0d982d305ae 0xbe01780730182 0x4c694867700d1 0x12dc00a8683016e) (w 0x21416c802b18f2 0xbc17b8e7f1322 0x1cc06081b305a6 0xb9c2c382c08027)) (q (w 0x49a015c0f7090e 0xbe69f8993131e 0x2912039c9270d9d 0x1022060c6e5095e) (w 0x1bec11b412d8d0a 0x104356415d8716 0x216417e885682db 0xe341ba839c8317)))))) (q (q (q (q (q (w 0x6de09c8624832b 0x216442b8ebf1061 0x8663a1840e839f 0x10e2111c22908dd) (w 0x8de4238443124e 0x249c11b80251091 0x8de42384a50886 0x1254231425788b2)) (q (w 0x210a131c3350712 0x11dc108820306e2 0x13b2147c0410d5a 0x158c579834d0b62) (w 0x2102156c4990aca 0x65c02881950b4e 0x16dc31a85390aa6 0x1bc097808d0c32))) (q (q (w 0xa7407082d905da 0x210c10886cf0222 0x308c63d816f055a 0x177c53184990a52) (w 0x20cc3f1883b051e 0x192c1f38835107a 0x310401380410e56 0x30fc3d080c30f86)) (q (w 0x110c41c82c51616 0x43a028c2570606 0x120c15080df00de 0x20c416f80f70d1a) (w 0x20cc3f1883b00a2 0x9c020865b0d5a 0x1e8406187c31882 0x20e41628b0b187e)))) (q (q (q (w 0x1df412b83030886 0x11d420a846280a3 0x211c1c787a080df 0x14424882570606) (w 0x159462d8640811b 0x186435782d90efa 0x20f40468a630762 0x1442488443106a)) (q (w 0xb1458580410d5a 0xc0c21482570606 0x22c32040df84ae 0xf041e482d90efa) (w 0x23453183b10c32 0xb1435686d501be 0xdec41a883d0082 0x95c028849100de))) (q (q (w 0x68c03f81ec80df 0xfac2b6814500aa 0xd1c19f842d028e 0x20fc5858685067a) (w 0x17c416284090806 0x98c3098841042e 0x23453183970762 0x20ec028849100de)) (q (w 0x110c41a883d0fc6 0x2e9a028c2570606 0x20c442183cd0906 0x20fc3618a050aca) (w 0x1f8c41d8217067e 0x100c02086ad1066 0xe5c21683e107ba 0x20d4531848f0f42))))) (q (q (q (q (w 0x2c2c61f8839107a 0x95c1818443058a 0x55474d406f8f86 0x19a4386883f069a) (w 0x210c31886530aca 0x8341018209053a 0x1df42188ad70422 0x1f0c3f1883b08e2)) (q (w 0x102c38b80410d5a 0xbc4305408d8bbe 0x121c37380f50c5a 0x30c063808d1072) (w 0x20ec0378a630f42 0x20d441e88330fc6 0x1043ac86ad0f86 0x95c18180511092))) (q (q (w 0x5b41824051846e 0x2361ee829880df 0x11e203dc07b0579 0x101a061c5730c42) (w 0x3a640c640c7852e 0x27c40cf81b1060e 0x234c4658e5f10be 0x99c44188bd101a)) (q (w 0x102434d86850d6e 0x31c2218d6e81bf 0x15409f830301be 0x30c12a82670ace) (w 0xb6421e85631aba 0x315c200895f0b62 0x1564248861904ce 0x23ac2c640c38aca)))) (q (q (q (w 0xfa40ea8b3d0a16 0x76c1948547092a 0x30e2ac813f0186 0x8a432085430b01) (w 0x1dfc1018110818f 0x159c02a80c701bf 0xb642b184090d6e 0x1564248861918ae)) (q (w 0xbdc0e240c38186 0x184430d40c7827a 0x3d6356868c81c3 0x3dc34682df1421) (w 0x43e45187d510b2 0x103a097c2df0b81 0x18e43a1871306b2 0x51e14682930cc6))) (q (q (w 0x15464481e300a5 0xb6430c847f0ace 0x21440a386cf030e 0x214c42587e710b2) (w 0x15640df86010ae2 0x28ac205873b0e2e 0x2efa029c0c30dca 0x136c0a7816f83fe)) (q (w 0x1b3c2b38055029e 0x102c38b81bf0ae2 0x51c13484da831b 0x1664091821f031a) (w 0x14c17b86150b62 0x15640df86010ae2 0x14e205873b0e2e 0x143c0cb85810b51))))))) (q (q (q (q (q (q (w 0xbe42b38055029e 0x177c1338053095e 0xb640c340538ac6 0x14b406382cd031b) (w 0xd9c3c640c78ab2 0x71614a87b0833f 0x14c2b38055033e 0x1f4a029c267018e)) (q (w 0x51a063cf15025e 0x48444e85631a1e 0x28cc15e829701ee 0x18042b882df0d1a) (w 0x190c35b8229037e 0x102c39d87170812 0x4be0618053018e 0x157a0cfc4af0fa9))) (q (q (w 0x156430a85b10ac6 0xa5c0cf814683ab 0x75416c81870ac6 0x31c09787bd0f9e) (w 0x8a420587170e76 0x6fc300857100a6 0x76a029c5650186 0x27f40c340c78b06)) (q (w 0x9ca063c053018e 0xc0c34d814f084e 0x3e4204840700aa 0x159435e86d30ace) (w 0x21a40a488851436 0x99c00780150032 0x11fc02985470186 0xb6430a85b10c32)))) (q (q (q (w 0x1e52061c559018e 0x14142c6412f86ce 0x23ec097834109de 0x159c02a85b10816) (w 0x185421080c31516 0xb642a3813f0c32 0x27f40298559018e 0x31c16c80530a8e)) (q (w 0x55c13740538ab2 0x29c2be40c384e2 0x29e24b81310c42 0x21241f78e4d0d69) (w 0x296c23f84910f86 0x20d42bd83e508f2 0x1bec29385b104aa 0x95450240c7907a))) (q (q (w 0x31a097c83d014e 0x147c2f587e51612 0x95441a8a5b08aa 0x20f405381310482) (w 0x20f408280a6818f 0x31c24883ee814f 0x4bc0538255082e 0xd4c2eb86fa814f)) (q (w 0x20f441a8441069e 0x31e06b80a704aa 0x19406380ff0fc9 0x19612a862708f2) (w 0x31e41a883d1b4a 0x3cc05281030fc9 0x1b5c27386fb0a62 0x194063851f089e))))) (q (q (q (q (w 0x17d41e34065814e 0x29e05f83a2814b 0x3a7a063c101096d 0xa941b340f385ba) (w 0x52614b8306825f 0x25b201ec03d149d 0xd8c66441578922 0x1f420cfc4450892)) (q (w 0xf9c40986d3090e 0x50409f8633113e 0x1324267853d0276 0x22fc29d819e837f) (w 0x25fc4e1844307a2 0x1274372848111f6 0x15a445b8e5b0816 0xce40df88b30ac6))) (q (q (w 0x21b43fd84cb097e 0x4fc3198813113e 0x133c29e813b0282 0x166c1e8419f8992) (w 0x132c19c8337117e 0x1f4424382f10af2 0x50409d8813033e 0x133c29e889f027e)) (q (w 0xa9466a419f8992 0xb643d781870516 0x1334267819f0c2a 0xb7c07088c2833f) (w 0x133c19982d905c2 0x132423440e1899a 0x1e2a0dfc339099e 0x1ba0eac0e1077e)))) (q (q (q (w 0x80c5d0406f8516 0x76e09f813b0282 0x83645b83710222 0x75642a80e103aa) (w 0x76c1b8419f833e 0xa2c4df8eb2846f 0x95e09f813b0282 0x95c131c0e1030d)) (q (w 0x19143d7428f833e 0x230c0c687f48533 0x102c47d82570532 0x6fc0cf8185117e) (w 0x4ec0a0813f0c66 0xa3e1478854837f 0x4c02a81db0935 0x22fc41e828f0533))) (q (q (w 0x6160df819f030a 0x22fc14b826310a9 0x34bc45f82991a5e 0x372c02f8d86833f) (w 0xbfc158823b14e6 0x4140ab8687077a 0x21c409f813b0282 0x20f40ea8d2f030a)) (q (w 0xbc43e8419f833e 0x6fe0ab8813030e 0x4fc0c2826704ae 0x6120eac13b0282) (w 0x4fc09d8141037e 0xce435d836c837f 0x1324267853d140a 0x204c0ed84308477)))))) (q (q (q (q (q (w 0x50409f813b02ae 0x8320edc1850fa2 0x1542b588b3007a 0xbc411d847f03b6) (w 0x204c0df828b0fa2 0x4fc0cf818502ae 0x75441e813b0282 0x2154070811082af)) (q (w 0x8445d040e182ae 0x4ec0708237116e 0x14fa070c13f0282 0x3bc42d40db81b6) (w 0x2ee05d82c48277 0xa0209fca490c81 0xc9407c41418516 0x10241298c9c82af))) (q (q (w 0x38419d41858b52 0x6fe0708954833f 0x2a2a0eac0e114bd 0x38459441db81c2) (w 0x8de0708a62841b 0x3200bc0e1002d 0x384582400d81c2 0x95e07084548477)) (q (w 0x114a131c0e10ed9 0x3844be428f81c2 0xa860708cf28533 0x3832156c0e11add) (w 0x38471342c181c2 0xbb6070857c859b 0x175a182c0e10d41 0x38405c432581c2)))) (q (q (q (w 0xcb607084fc8173 0x12e2038c0e100e1 0x384251433381c2 0x50e0708142866f) (w 0x145a19cc0e10709 0x38402d433b81c2 0x386070817480b7 0x61c08884131d01)) (q (w 0xee201ec1a7007a 0x5d609e82a7059a 0xc4c02a81a1031d 0xd0642581a7862e) (w 0xb842e581911839 0x53c36f84de8323 0x159443985671032 0x19b21a3c3170622))) (q (q (w 0x1f43c043538386 0xf041ea878086b3 0x21ec189831106c7 0xd1e16286d5068e) (w 0x15bc43d83b315bd 0x11fc2488565110e 0xd1c41983170626 0x195c1a0436b90ee)) (q (w 0xdac081847b00ce 0x15a443b83471066 0x212c11e890c8207 0x21dc1a38833034e) (w 0x40e2b681030ad2 0x154438486d506c5 0x21ec18b83130622 0x14e40ac41a78ace))))) (q (q (q (q (w 0x2b7c443849107ee 0x56643b83170626 0x55433886490105 0xc4426c84df09ea) (w 0xd1c0018001062e 0x1b541e083c907aa 0x56438c871d0e2e 0xc4c18881a71106)) (q (w 0x21cc2b3887b03be 0xd8a041c56b0206 0xc4c18886e51282 0x40c2b1887a8207) (w 0x63c0cb8d148207 0xc5c1898341047a 0x21dc04183471066 0x124c13140838206))) (q (q (w 0x110c23f87108207 0x2c2c50e846d0696 0xc4c18882c50daa 0x43f5886b0646) (w 0x218c19083150006 0x21da001c08310ce 0x5662b383410ac6 0xca412f8af304ad)) (q (w 0xa2c36441a781f2 0x220c5ab8443004a 0x3e427b83d90956 0x8f43028d5d03b6) (w 0xc2b3830f0106 0x5642b283471066 0x84c0ed8b2a804b 0x1bec1bc843701f2)))) (q (q (q (w 0x940ac823d0ac6 0x20cc18785650006 0xf02001c083068e 0x97c1e5888718aa) (w 0xc4c18884591656 0x3e4001887b062e 0x1a52012c8770106 0x89421782d901da)) (q (w 0x1c7c38e86b7143a 0x390c02c888715be 0x13a440c85450516 0x9405486fb016e) (w 0xc5418b831310ee 0xc43d808310ce 0x1ba012c3471066 0x176417f406f85b2))) (q (q (w 0x2cc41408139026e 0x2a4299854100de 0x8142b4823d0106 0x20cc012856b1032) (w 0x1be001887b068e 0xd1c419823d1db9 0x9ec6a5413780de 0x15ac2b489bb0076)) (q (w 0x4dc154806f004a 0xa22012c3471066 0x8f4037802501b2 0xdda012c3471066) (w 0x127405f899b0cea 0xc5418983110176 0x20c43383471066 0x21cc172887680df)))))))) (q (q (q (q (q (q (q (w 0x242c515855115be 0x168c076842f0de2 0xc5c189831106ee 0x8f4001887b062a) (w 0x9444183471066 0x3640418867110e 0xd1c419806f10c6 0xd1c06c883280df)) (q (w 0x4dc05d8862826f 0x4de05f83150622 0x18a0acc4e907f5 0x1654355814305ee) (w 0x1bc0b381590d32 0xfec11e82830306 0x5661a38833026e 0x16f436a84430e21))) (q (q (w 0x21cc2a884f10e12 0xc4c18880f902b2 0x944418083062e 0xa0c14583fb028a) (w 0xd1c419823d026e 0x39ea012c00310f6 0x19f42a0806300b2 0x1bc04180250152)) (q (w 0xfec11e82830306 0x961a38833026e 0x1bd410886b70975 0x3b421787c70f02) (w 0x21ec18a83130d0e 0x219c012884b0006 0xe1a388330106 0x2fc4cd86750239)))) (q (q (q (w 0xc43180bb093a 0x219c18a83130622 0xdcc1e440038106 0xc440018077004b) (w 0x33e424e40038626 0x18e0018315062e 0xd6418983110049 0xb740c3406f9032)) (q (w 0x19bc3398653045a 0x239c0bb81550bc6 0x102c127871709be 0xc5c188806309da) (w 0x1400087eb10d6 0x1bc0ef8347062a 0x644188730006 0x4002c56d00dd))) (q (q (w 0x2fc22c83c28003 0x51427782890bf2 0x16c438b84df11ce 0x13b42058b0b0436) (w 0x1443982c500c6 0xc18a83170622 0x61a388330002 0xe0ba85890609)) (q (w 0x32002c60d0955 0x26c42d40638b12 0x20e641824480df 0x4de02086ad0e05) (w 0x18b20acc92701dd 0x1fe000808100fe 0x65c15a82cf10b5 0x934637807f03da))))) (q (q (q (q (w 0x9bc24d821b012e 0x14d446c869d04e6 0x56445a88051086 0x1b944ac840b128a) (w 0x1dfa040c13705b2 0x152204bc4f11d16 0x5d40314159819e 0x59e1ff866a80c7)) (q (w 0x3ec1e4808b0615 0x1adc372894106fe 0x38f43fe408b8812 0x3592092c11f024a) (w 0x61a006c00d0582 0x3fc3ae417780d6 0x2c3b780af0022 0x89607f80110032))) (q (q (w 0x6465482a10b85 0x3fc057800b0022 0x233c0968928815f 0x3fc11282d0825b) (w 0x2c0448986845b 0x23c3da424d8022 0x34541268dd71086 0x8b416c80110032)) (q (w 0x321c02a422d83be 0x8b607f8011045a 0x15b476781510175 0x4400580890136) (w 0x33f41fe889507ba 0x233a044c225045a 0xa2c0bb4225895e 0x2240578e35045b)))) (q (q (q (w 0x4740088ab8815f 0x11f2126c0cf01fe 0x15b4271837b0d76 0xb1436a81770516) (w 0x225408e80770112 0x33c07f824d015e 0x292c14a86ce815f 0xa5434687d681ff)) (q (w 0x1ab43da80af1086 0x226044885b0082 0x15da057c295055d 0x93607b868d1222) (w 0x1ab415987d700d6 0xa54346424f8082 0x13dc2a582b084c7 0x2294067824e84f7))) (q (q (w 0x1ab413140898112 0x210c3eb87b50082 0x1d6c46c40898112 0x61c42182a5019e) (w 0xb4416c84dd011e 0x22442d80fd0f6a 0x210c037813e849f 0x35ec020808f0d5a)) (q (w 0x1be04487b5049e 0x1540a880131129 0x210c14a80ff07e6 0x2c037821b1e2e) (w 0x216c3da80110032 0x4489406f8112 0x3fe00086348113 0x1a2a09fc0010d71)))))) (q (q (q (q (q (w 0x4316424f8002 0xa860008cb88503 0x1722159c001076d 0x407342e58002) (w 0x102434d82728003 0x39e42180550a6a 0x4c02a83670f21 0x1ed4187c843052a)) (q (w 0x4c284431181b2 0x11643da88d9054a 0xc5620d830e8627 0x1bc18a82fb061d) (w 0xc443da8313087e 0x29613080a485f7 0xcda0abc1571a45 0x78419d430f8402))) (q (q (w 0xc4e0f083388623 0x444183821119c9 0x93a18ac4090d6e 0x2f444da424f8502) (w 0x80c11043178c9a 0xc8636f8db68443 0x1952191c28b030d 0x444395817d05b6)) (q (w 0x28602080a10d9e 0xcde3dd82a511c1 0x240c14d85b10119 0x242c39d8146811b) (w 0x102c36784af05ba 0x126c07181110dca 0xa6e40288b5119e 0x30219cc2810c61)))) (q (q (q (w 0xb9c36540018002 0x2904060c0ed0b5a 0x1fa40cb81e1129e 0x4a418d831d18ee) (w 0x961a2802485cf 0x1b3a19dc6811085 0x357410943418516 0x98412c82e28427)) (q (w 0x73652081cc84b3 0xcac212859b00d9 0x1f742f287d680db 0x10fc353844084c3) (w 0x264c52c819e85c7 0x7e00f88e08657 0x7ec0fcc1f900a9 0x7360e68d14868f))) (q (q (w 0x2fc661829504e5 0xd662a983f68697 0x16c430783a111a9 0xbf21b1c2d908fe) (w 0x152010c0210046 0xb840474023835a 0x9d410d81e6835b 0x1b8a0f3c14f0c8e)) (q (w 0xd9435f436b85ba 0x16c410d83ec86df 0x27b419d813286e7 0x1ab40c84133893a) (w 0x64624e894d0082 0xb8401e433b8bde 0x20c44208843007b 0x30a1bac83b0fc6))))) (q (q (q (q (w 0x165c0f540c38b8e 0xa9434641ed83da 0x130c262839c870b 0xb6c10780c28713) (w 0xb7c18a438b85ba 0x52218ac7c31086 0x129c402438b8716 0xa5c00f4395823e)) (q (w 0x18dc1c5401f8d3a 0x20fc114849b052e 0x1ab446388ad0ffa 0xe2e20589450082) (w 0xad42918a3b031d 0x18e43938747081e 0x102c39d82db05ba 0x6740e48522831f))) (q (q (w 0x5ec0b883208393 0x12bc0c386cf031e 0xe940e58090831f 0xa7c15183011686) (w 0x1eb43cd87b109e2 0x1d7a048c2a50f6a 0x1d1c20842a38756 0x13141cf42b58c72)) (q (w 0x29641924397898e 0x24c454432584aa 0xdfc012439f9196 0xa4c107830a8743) (w 0x8d615382348747 0x95e1ac825704bd 0x17721acc45b02fd 0x15ac37d43a58552)))) (q (q (q (w 0xa3c07843ab8b42 0x17e2078c2550652 0xca414783b18cbe 0x7240a3428f84aa) (w 0x13620e4c4af031e 0x64446a43b394e2 0x13ec46641919162 0xede1ee8b9e876b)) (q (w 0xa6a0fbc62903ee 0x2bc430941c98392 0x16742d883dd0ebe 0x15c424429b8b32) (w 0xf0e0d087d4877f 0x2142086c5b10219 0x1f5a1e3c8570126 0x11f21edc8db0056))) (q (q (w 0x90c2d040c18182 0x46c3ed424389ee 0x1dd401587868237 0xf541d6402b8f2e) (w 0x234c01c87b287c3 0x22ac1ea80fa8073 0xf9646d87971b92 0x1520adc15b00a9)) (q (w 0x21c02a416382c6 0x6ee0ef81ba810f 0x1520d9c1b300a9 0x21402a416582ca) (w 0x7d60fa8054810b 0x26ea0f8c1f100a9 0x77c4e743eb83be 0x2de05b805487ef))))))) (q (w 0x1521fec1df093d 0x77c5ec4411896e 0x10566c280548827 0x15220fcd2900a9) (w 0x4219bc6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,20605366676720917908702815054700265506),(1,9187320822454533054599),(2,1139545411805708496),(3,14362820694),(6,76471457997162163891142791),(9,14429937839),(11,98967590600851),(13,80273610948624),(15,623996742056138865518175526967),(16,517972787932028935),(17,102815948431406),(18,56630687907854),(20,114859759901112008570535995),(21,940939013525975979596590833680),(22,16174997528),(23,7932888173449453944978),(24,1761304),(27,13087326224),(28,103372308216011947134992439),(30,309521281802300121994276331554),(31,139102919409818),(32,413),(33,626472924403049029917168238768),(34,126456119541907),(35,1121499123834839191),(37,1103501769634365555),(40,119309226369078),(41,139104395567159),(42,1425454),(43,563008783400542234),(44,139100771770541),(45,9335174024612338483314),(46,7583703064),(49,1121499123834781831),(50,986406528108871734),(52,16644489276),(53,131953878499389),(54,14430003320),(55,16107331696),(56,1139513522344231051),(57,16644489264),(60,12765664863547799822362),(61,6369290704535133238451958136061979),(63,1751926095852224527),(64,1117024664419745839),(65,9335043393282626437235),(66,9597706286),(67,9597673518),(68,264949393471234821048244518918),(69,481935192605786129),(70,7627032830268672713277070407041111),(71,4026982425),(72,911196412949277546863993004089),(73,12618090917005437362198),(74,4612194984015327109137),(75,13577641374308958527546),(77,1080966727188471920),(79,1139513521807401075),(80,297139765346391497843291848738),(81,69521278381151396816289907),(82,134704738541683),(83,1540314091594899526),(84,8338910223695779127410),(85,9335174026812032729202),(87,1441182120482643985),(88,968376734557823090),(89,66528037232657),(90,463901001410535441),(91,1859630),(92,6936818041063652671602),(93,47834259308566),(94,13872514559911175979064),(96,4442367699072356643938626420826154),(97,421967084667289578646179748031015021772834),(98,8486475169636829028506),(99,842273197621600371),(105,1035946124077547667),(109,7932937721842857205875),(111,102258608390191),(112,72846267124965993877094514),(113,8389091376),(115,72544035498902454085812246),(116,1925166),(117,3288719384),(119,7583760431),(120,76473745654661923806396530),(121,33798608172834084806772845579677294219875745857570),(122,226503355203613),(124,121510666362994),(125,58829979648070),(127,1823976541990764550),(129,5132066196407619976145230966096066),(131,1053962721878720659),(132,50031738830877),(133,100953940049995807582715918),(134,134697892593714),(135,70730204065604703808323639),(136,491568),(137,657601420891381775),(140,6369444173129812637842476311650351),(141,13873068504864365666332),(146,196828017123363),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,72544182757539843632652302),(151,66523607801873),(152,1017933926738837618),(153,4868357730336064831845895062315120),(154,968354193495605302),(155,1117024661197520943),(157,1080966169043075119),(159,1824012830304206920),(160,100617260679225),(161,98967590600871),(163,33801217365467661710479232388333880489371964375074),(164,175929981108279),(165,13208413748962376736809),(168,1080963973643952151),(170,10846928735012546469894),(171,995415378645115026),(172,74053569468954403520233587),(173,100616656707630),(174,75264524655616365983866994),(177,100616522227758),(178,127005875298350),(179,626472924366164551717917212786),(180,284756435538809090376894529542),(181,103372308143959300899389462),(182,321),(183,3991996744684384869592982791661288652735299618),(185,202317723664408),(186,1121499123834855559),(187,131953878499384),(191,9298280541962477576307),(194,1035927973074952234),(195,491576),(196,139102919475354),(197,70730646787462470421659686),(198,1548344),(199,492749472769627473792103545274663564673058),(200,76170960229920369300398126),(201,9298276030114432434290),(202,61146921975065661993044060364001869858),(204,896339319089546933522122850346),(207,116561924391106),(210,1630361895557357579),(211,76473745654661374050582642),(212,950359589014364275),(213,50583642456090),(214,68723436609561),(216,11437373171306787553299),(217,102815813951534),(218,972895730502393991),(219,9335174029561080242357),(220,4612194984015327363119),(221,1053936882281431087),(222,1053944578930204810),(223,139103053611202),(224,118209782366265),(226,126450682765367),(228,2268364313744760512468502519635505475591025647773425262626),(230,66196621566119241565003914),(231,7261682063565781206096727329161263),(234,119311441690818),(235,1630361895557537869),(236,139104932765880),(237,132505379938498),(240,16980336835),(242,136347495309359),(243,886458763679773548573985464342),(246,91282754872004453815599118),(247,7261716727097430492021553269448794),(248,94019452526638),(249,7583793199),(250,11476787246),(251,7505108120034717828284770050531426),(252,792727004046802990),(256,136904634458307),(259,4169428079252425007121),(262,9187577558973267239112),(265,9298276038360434098290),(266,972895728690126986),(267,56630755123222),(268,990463861641951598581708652594),(270,1035927973007777808),(272,166029410254865),(273,4243233054552609906714),(274,8855491060922825105507),(278,131953879097456),(279,282280555164959807612756787240),(280,9150666053128802877545),(282,1121514516997644435),(283,136903761952962),(284,102816485367922),(285,1139544861982654658),(286,102816619585650),(287,100617327632498),(288,102816350888050),(289,76473745587089785239273586),(290,819754100241612915),(291,83016886444082),(292,463901001343385614),(293,52174511276858908223245567086349860904),(294,96720817753091287584038941),(295,247613398103517339262421909510),(297,1035927973007777807),(298,120410953375858),(299,76473745627640875797987442),(300,115461137539186),(303,1139547609688113266),(304,1135043461646278684),(305,1441184320042803225),(306,1135035755199684683),(310,2312442300355490579888528234397719),(315,9335174021863827759218),(316,8389107728),(317,9335070416529591173234),(320,1751918947952836614),(322,824256598410469415),(327,76473745605122327905321074),(332,9335038905077571535002),(333,7505118023555179703296150748282930),(336,411077715827796721407849408258558233034758),(337,76473561182727483963441355),(342,1085488470972596418),(343,175925618925585),(345,963221926042033300957154263055),(346,511805285337479959051515517612377982173218),(347,896373164769245056595105497114),(348,7158160957199126675594),(349,9335174029561348718773),(351,70729097265501268822294642),(352,842273747646120104),(353,1121528812863414441),(354,428),(358,6899911046515666509959),(369,8043748798918967836787),(370,284382826427598206187929266003379983757773406944378909),(371,986382336437338246),(374,986406526230118514),(375,7158178972145177116786),(377,2515266397298923014271456770277404),(380,8634112156672665083962),(381,1080982120619196528),(382,517972787932479526),(385,14362787926),(386,98967590625448),(387,21475328056),(388,134705409843314),(389,21475295280),(390,16107552828),(391,1121522765482557640),(392,9335137989218182783180),(393,76473708662093485073186931),(394,1117024661197512758),(395,886430053425704782943010357286),(396,1558296054712582170),(400,517972787999858726),(401,1515580),(402,71032878391039899322204274),(403,1035946675981140177),(404,139104933027954),(405,968390482211733654),(406,9187564034979238838466),(409,9187564034978970435768),(411,138555109113913),(412,247603725516224686323537100806),(413,37783175123059153626947639),(416,1515568),(417,1548336),(419,765703205647949870),(421,11437949682642196029478),(422,8634112154473641828406),(424,91277847448039477437923375),(425,2150183024433192946639856491315210),(426,126458200129735),(427,1504264402646474766),(428,9298280541962410467443),(429,121510397894811),(431,138553900974141),(433,14020629006585658056810),(434,120410819158130),(435,3758481425),(437,3367551376800415157656411500290138221190660130),(438,963886882650996851),(439,1121520566727778418),(440,1974318),(441,74055340563570306096980055),(442,594281947880438507037965303862),(443,842273745968218226),(444,132503701987442),(446,856725237389530740534217719834),(449,134704335839346),(450,1441218405171699737),(451,1441218404903411729),(452,202317723639856),(453,72544035498873317229379643),(454,1657386792527724592),(455,1139531660124676121),(456,3948067150367910387726),(457,128656552321162),(458,1360219032015683619),(459,208915598712892),(460,15770984495),(462,1657386792527921200),(463,846825948758500339643409162262),(464,481941791085092878),(465,175929444196393),(466,9187316318855106994291),(468,931005871429888218022766116918),(469,9335174024062179860594),(470,481941791085092944),(471,1103499570611110003),(472,9187577553474769576146),(473,108208048306892169431007289),(474,9298194897142962077738),(475,1666466566462398562),(476,1121499123901980838),(478,1135009922515615898),(479,76169041732499659815100442),(480,183623811153990),(481,1053874751552184348),(482,183623811153934),(483,846820508149446098104359534614),(484,183623408467982),(486,3959816221),(488,9298280537014675341427),(492,1017928977057505394),(493,7708172398804795323937215912566843),(495,508937547372871694),(496,4169446102449443758097),(497,1666451723256750181),(498,76171182108824787976282199),(500,16376160370),(501,1035920284480225327),(502,70730646931578211273465906),(503,9298276030116244635762),(505,30790016974870),(506,972895731307700371),(507,101716705247279),(508,128108541304966),(509,842273746773524594),(510,569508639874070957905364803631),(511,1139542662825287794),(512,107214867447922),(513,48384350666774),(514,1139534964968824946),(515,66528238829624),(516,432),(517,420),(518,101167351881842),(519,921139219441970303187357696050),(520,6899902023371278147630),(521,76473192009122788559372335),(522,891813340661211182),(523,124259646742642),(525,896319142465953906),(526,8670811987839701573747),(527,833259400894464046),(528,7158165463545855164462),(529,68727060520977),(533,1540278906820018198),(534,1540279456911474710),(535,1558295504352788506),(536,8389001245),(539,124259109585010),(552,70730278001254219290083443),(561,8117553798412569755763),(562,1135044009322422387),(563,981902930294153331),(565,76472675608380615521681522),(571,175938504933424),(576,517970588104065111),(577,175925820301337),(578,270242369075757070),(589,8120623152),(590,416),(592,1504258905759424519),(595,1360149213027319846),(598,6863013045421294633075),(600,9335174021861613166706),(601,1121520564580032626),(602,623997044287575753677247668339),(606,102816619323506),(617,9298280537015010918515),(624,916146359717649097129231532048),(635,1139547610090455154),(637,68723436568618),(639,129205234262155),(640,1139529467410391213),(641,13282196226605859799080),(643,916146359718112981084990226448),(644,16107552824),(649,7158178969948368552070),(652,100954161410904892364996655),(658,13577366650333239574575),(660,139101979762861),(661,9150458859502760444038),(666,8855473083357954695207),(670,1099002566443196530),(672,846779546565165170),(673,481918149437308975),(674,842274297670320242),(676,74053569468954403721560179),(679,129665780637790831972638742),(682,62126366629905),(685,626472622134709627167352127603),(688,1121511768487010418),(699,32989308665882),(705,1139547611097440370),(706,986391135013691527),(709,846779544618819726),(712,1139547609687883890),(713,1139547609419415666),(719,8338910223695174844530),(720,1139547610090717298),(722,14698520715),(724,26391433527334),(725,463901001410535438),(727,32988503293969),(731,6936818044912748806259),(732,1657453313316962408),(733,202317723697169),(735,9335169526510470668403),(736,517946946456313882),(737,1035948325248360595),(738,307042983687456028022492430370),(739,10884029392041627942946),(741,175930249535544),(742,569508639911113083534869594227),(743,175929444237359),(744,62129386676241),(746,972895730300936330),(749,986406525961592946),(752,8080637777418975797363),(755,69520134534379144305754226),(756,1017931725567844466),(758,139104597401805),(759,68727060521007),(761,1504261105521393678),(763,968376736503914610),(769,1017933924591100018),(771,270242369075757094),(772,7785363769252576936051),(782,69521278376613707965841523),(783,11807033228536776048688),(785,508963937866678320),(788,1035946675981140168),(789,9335110950026084720754),(791,9187537010630480781426),(792,14315123789751604543522),(795,66528037232687),(797,12322934006825852723217),(798,1441220607818981405),(799,76171514199764863649734771),(800,21475328048),(801,3547451),(807,1139547061341495411),(808,136903963369553),(812,70730241085215083955568755),(814,76473192153257771737383027),(815,1049465171511795922),(816,128650444619825),(817,14794739135668052885538),(818,103371644061172647422779414),(819,15975704609030874193934),(821,76473745587107379573063794),(828,1121528813132144856),(829,792729753094529159),(830,1139535512979595432),(831,1103481976277581939),(834,3547439),(835,118209782169742),(836,100954161410924692097417230),(838,175925820325917),(839,1441288232414707759),(840,131948911910927),(841,508963388580306958),(842,846779546565034098),(843,136351924568121),(845,3547447),(846,1117024661197946937),(847,9298280537012527595635),(849,16912957501),(850,6899902032168378056819),(852,1441290435330244655),(855,12618608874393092939858),(859,3547457),(861,116010826260627),(862,1035908187906162790),(864,1080944184179867760),(866,1892398),(867,9187564044322335940742),(868,69520134538887693346193522),(870,508966136889966640),(871,458800),(872,1139547609419292786),(874,3514703),(876,8855486620552029077654),(877,100616455217266),(882,424),(883,517964540790104090),(885,32438747373585),(887,119852807692343),(889,59487618127104029553023029330987278423),(892,1053922586415644778),(893,15705358563),(894,111829881547431942942285874),(896,129205167079563),(907,3449191),(916,136355885326525),(919,9335151512112028360915),(921,1441220604195176496),(924,1117021357562339383),(925,3449203),(943,9335151511563212128460),(952,127008090284167),(957,7932942225992777425031),(974,80273610948632),(1010,819735405792378934),(1020,981864992377716826),(1024,12765664862997775466522),(1027,8633923006042299809964),(1063,12214280208),(1138,842273746773524627),(1142,136347495833649),(1144,3383655),(1152,3383599),(1157,3481959),(1160,100615380738099),(1164,11142297321521979711530),(1167,175929444204591),(1171,16644489273),(1172,11142315338119512449038),(1174,1396182408629731366),(1182,963850593868234838),(1184,3481935),(1186,3449143),(1191,1134987379708313724),(1196,3481903),(1201,3383607),(1207,3449175),(1219,120409073827982),(1221,7932924192900087103622),(1222,102814740168794),(1224,102816082477195),(1228,3383631),(1231,9335174030109896622264),(1238,126456320278589),(1241,138554169442365),(1248,102816686727315),(1249,3481969),(1251,94905289007702009469853725),(1272,11142315338119445266446),(1284,13208332681418425950255),(1289,139104597278781),(1294,3514715),(1300,986406528176316550),(1301,3481963),(1306,3416427),(1317,16106528815),(1330,16644513965),(1336,136903694032953),(1337,120409141239978),(1340,1914056233065988110),(1368,1035858154019414040),(1377,139104597270716),(1379,136905573990569),(1383,8633918497494601515146),(1385,136903627784342),(1387,175930249510941),(1389,120409141239986),(1391,13356005721448725102666),(1401,1139544862318362829),(1412,1058466323049701515),(1413,3514711),(1419,1121530462131069129),(1429,136903963369680),(1432,8486331036855090659496),(1442,16107872465),(1443,124806851911818),(1450,13651153627726985224245),(1455,1441214006856900633),(1465,136347495292943),(1503,487304290122605574901487157182466651111458),(1514,13318999609771288756258),(1540,1666466566462398514),(1551,103916131229862),(1553,1139547609687875765),(1573,1139547609419415733),(1580,78624343506991),(1583,1135007165749575709),(1585,1558304301117038618),(1591,14315123789751940145186),(1594,14905419600110645796898),(1595,120410617757883),(1596,102816485294234),(1601,139102986346675),(1606,842273196279382070),(1610,103366643761299),(1615,138551150141612),(1620,873796744135131270),(1623,1035946125889290383),(1624,1035946125889290374),(1645,11437499272096421175334),(1650,136351656124432),(1653,1121530462130905270),(1655,129207314784410),(1661,1441220604195102737),(1662,120410684416142),(1663,100615448510550),(1666,117659959222411),(1674,120409074057386),(1682,1053962723422060682),(1698,968374534997622918),(1710,1974499),(1713,9335151511563211866284),(1734,1612345848116207654),(1738,6752183951195412414550),(1749,1053963273782313164),(1755,13208386729564038815782),(1759,119860794843274),(1771,873798944500670602),(1781,1139544860908798132),(1783,13087727702),(1786,103366643605651),(1821,968375087236694151),(1824,11437499272096421175318),(1825,1121521114201645228),(1829,100616455241785),(1833,98967590600728),(1848,1819518574713471015),(1861,202317723664401),(1871,4125806661722910743014263376384913609589063714),(1877,108203325485551235583762519),(1878,8634098644228005576842),(1884,594245071879327059109264850984),(1887,108203104088588605979025455),(1889,9150639005135377129515),(1895,1080990361923018823),(1896,119852807610383),(1900,8486470663287348846742),(1912,8523269561548874596490),(1916,131957100691503),(1924,1035945570160394329),(1929,100954456603872458485456943),(1930,1035947767908229147),(1931,7158178974346951868550),(1932,1080930438539321431),(1949,102814740168732),(1950,1080966725309087856),(1953,1116995522328051832),(1958,5132029044302060292531397067882630),(1961,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577046 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc2213c1df0d8d 0x77c2e6442983be 0x10e60ef85e68867 0x15221ec1df1e99) (w 0x2e402a44419322 0x11160ef8ace8173 0x112069c1df01a5 0x77c403404583be)) (q (w 0x26e04d80548893 0x152083c1df020d 0x161402a444f8cf6 0xafe0ef82be88a7) (w 0x1b22186c1df0619 0x77c284445583be 0x27e04f805488af 0x15210ac1df0429))) (q (q (w 0xbc02a445b8a26 0x4e0098054805f 0x39a063c0c700a9 0xe9402a40e783be) (w 0xe961d5805483bf 0xad202ac0db00a9 0x1d2c107820b05b6 0xa5c020849b030e)) (q (w 0xad61ea862281b7 0xad21d5c6a3030d 0x216c3bf84f10422 0x1a343ed42b590ae) (w 0x3a2234c0410d5a 0x2062b182670102 0x17fc2fe8c090cbd 0x95c14780f888db)))) (q (q (q (w 0x48406682a084af 0x53c48c82750362 0x246402783528363 0x13e3f388570b56) (w 0xb740d887fd1d3d 0x3bc128804f0452 0x1ab410281f30746 0x102434d86850082)) (q (w 0x16620d8c40b0e76 0x11b2128c4c70982 0x6c4145830308b2 0x13a0d8c26701de) (w 0x8140f983a3051a 0x1ab4429885b0276 0x13e20486850082 0x1cec12885df0361))) (q (q (w 0xa543da41b18816 0x8a40d8853519b6 0x180428d8267009e 0x20407484090d36) (w 0xa2c07781768363 0x10042f682370b26 0x99c07481b10652 0x2d7c3dd40818102)) (q (w 0x1a8c04780308363 0x6c60d888da84eb 0xa3e07480410d5a 0xa3c2f78cfb0f21) (w 0x3a402780410d5a 0x13e2b180810a36 0x2063dd86a3011d 0x30a147c2110d9d))))) (q (q (q (q (w 0xb7416d8171023e 0x1a6c0c386cf19b6 0x102c39d82510812 0x46439940c38452) (w 0xb8435b869b0c86 0x5c6102839c8233 0x3ca027c569009d 0x3bc0f983a3051a)) (q (w 0x40e198810281e7 0xce21a9c38b1195 0x54c04c820b05b6 0x39043678187023e) (w 0x944204869b19b6 0xe8c205873b0452 0x69404cc0410d5a 0x20140e488c6823f))) (q (q (w 0x94424e8a350e2e 0x54e205873b0452 0x1e8c3bf8295051d 0x89446341c990b6) (w 0x1ecc13187d4844b 0x30e0e280c284c7 0x124414d8263095e 0x102c39d80410d5a)) (q (w 0x98e0e48229009e 0xa6e46684230f19 0x1eec0d282950131 0x12bc2ce849d146a) (w 0xce6114840b0e76 0xce40d6805d01c5 0x98c0c8c1910536 0x1ed214dc1c9009e)))) (q (q (q (w 0x98c14d88db035a 0x11641d842638392 0x13c39c810e8537 0x11b4145810e8673) (w 0x1eca087c04f08b2 0x43c18180930192 0x99c46288a30672 0x1cec11482c51616)) (q (w 0x47a087c04f0816 0x198c3a1840f052e 0xe8c128849d146a 0x12bc2ce80410d5a) (w 0xb6c114840b0e76 0x3d4c3fb411f85ba 0x1ec2e043398242 0x190c02086ad0292))) (q (q (w 0x47c114804f0812 0x28d413383530672 0x1bbc04c407b893a 0xa6c18186fd034a) (w 0x16742cc83dd0b62 0x102c39d8267095e 0x30c114849d146a 0x724300810f00f6)) (q (w 0x1ac0a4407b84c6 0x180403d88cf02a6 0x72402780410d5a 0x724027819100f7) (w 0x26413a81328133 0x13c133826300f6 0x1a241ea84e080f7 0x8ac10c40998216)))))) (q (q (q (q (q (w 0x84061c0890cc6 0xa340f684a70386 0x53c27884f50b9e 0x73c42c885b0276) (w 0x1f9c429885705f2 0x1a1402086ad04ce 0x102c39d87170812 0x1eca087c07b009e)) (q (w 0x1ab44678b5f009e 0x47e027807b0082 0x53c1a8830119b5 0x26b4099c2290a86) (w 0x43c114811f0a86 0x1ec204869b0d0a 0xeec0f6410f8c02 0x21840a78a0915be))) (q (q (w 0x215c17c885910b6 0x102c38b84090d0a 0x1ec027849d146a 0x4cc1da413b821e) (w 0x47c0a4c2290342 0x1a6c03d810f0276 0x1b1403dc4090d0a 0x47e0908394821f)) (q (w 0x1ab442d8b5f0f45 0x187a090c10f0082 0x233a09dc8cf040a 0x94402086ad01e6) (w 0x47c205873b0452 0x1852079c4090d0a 0x14e4140809d021a 0x18c40ca814d009a)))) (q (q (q (w 0xe8c48f84a71252 0x10439586ad040a 0x47c205873b04a2 0x88c0d084090d0a) (w 0x150c16e82db05b2 0xb7c3eb86370452 0x99c09b813b009b 0x150a04ec0410d5a)) (q (w 0x2742ef80f3009a 0x43c03d84d10c02 0x1360908229009e 0x944467833b11a9) (w 0x1ee205873b0452 0x1ec0d084fb0361 0x1ab40908229009a 0x136027810f0082))) (q (q (w 0x13dc121825b0575 0x1ee026804f04ce 0x27603d86c50df5 0x1f41ea851d0789) (w 0x36a079c2210b76 0x26b43e787bd09e2 0x61c346846902ee 0x1b1402086ad124e)) (q (w 0x99c02686010392 0xeaa04ec04f013a 0x13c04e8267003e 0x1ed43cd803c803f) (w 0xb840d683970f66 0x72404080410eb2 0x177c027809d0103 0x221200fc04d003e))))) (q (q (q (q (w 0x11da04ec87d0c6e 0x36e02086ad1496 0xc32086c01f04ce 0x6fc2c8810f85b2) (w 0x1bec090c05b08be 0x134133807b0802 0x7e027801f021a 0x43402685df0101)) (q (w 0x36aa00fc01f009e 0x13624885bf0622 0x7a03dc371003d 0x1fc4f840818aca) (w 0x150c637822704d2 0xa3420486850222 0x1dfc346877480ff 0x1ec02083670d5a))) (q (q (w 0xb7c347410d852e 0x217c02086ad0fb6 0x436133807b021a 0x140a09bc21f05e5) (w 0x7fc09b414d97aa 0x61c367826f038e 0x246209bc4090d36 0x5ba0a9c19b03fa)) (q (w 0x61c367813705d2 0x7c2b882f9028e 0x214c3f385df0c02 0x102c39d8717029e) (w 0x434204868502a6 0x4de027885910ae 0x1eca078c0f1034d 0x102434d86850266)))) (q (q (q (w 0x4dc03d4133852a 0xabc0a7878c826f 0x1043568cdb00f6 0x51e09b84090d36) (w 0x150a0c8c459133d 0x4cc46287d305be 0x4dc114814700f6 0x320c1214137809e)) (q (w 0x4dc2c184f7028f 0x7c02782670df6 0x43600f8565021a 0xc1c36782eb02dd) (w 0x102c38b80410d5a 0xa341498bbe826f 0x21840a78153026e 0x214c42c82f910ae))) (q (q (w 0x1a1400f85710fce 0x43420587170812 0x4cc08c401f809e 0xe1c3bf4119918a) (w 0x1ec02086ad003e 0x52408c88d4803f 0x102434d8685003e 0x7e03d804f021a)) (q (w 0x9cc17581ff04d9 0x1ab418386cf04de 0x466204869b0082 0x54c08c82950f45) (w 0x215c430807b029e 0x7c3f3885310b2 0x13c08684090d0a 0x150c091807e803f))))))) (q (q (q (q (q (q (w 0xd44101879680ff 0x102434288d5119a 0x1ec00f804f021a 0x33ec03f878e821b) (w 0x43417083970b96 0x1d64356801f00f6 0x7e040804f0082 0x13e46a866101c5)) (q (w 0xa3a03dc3350205 0x1fe42d877f0d2e 0x2060778285094d 0xa941c283670ee9) (w 0x7a2071c0410d5a 0x40e76187950406 0x3bc34282db06d5 0x436102840903e6))) (q (q (w 0x43208cc2d90909 0xba086c2df0786 0x187406c85c31452 0x15406c84ad02ca) (w 0xac40de841e805f 0xc54418413394ca 0x170c0174137803e 0x217c34b82b48293)) (q (w 0x13c41c7817282a7 0x5be1e687da82cb 0x12440b2417391da 0x4441c2805c82cb) (w 0x10435686a304c2 0x5941c787b0832b 0x1c0b981950922 0x5240a980410e56)))) (q (q (q (w 0x8443ba4165826e 0xa2c03f86cf0d1a 0x364658861d0d76 0x102435b813700aa) (w 0x25c42b405582ca 0x3aac2dc407f90be 0x242c4e184f101d2 0x44204bc1730dca)) (q (w 0x1e340b2c211135a 0x270c03f8097032b 0x3c2433240978dca 0x5ae0b58345073e) (w 0x15602a8097000d 0x25e0fd8e4b0d9d 0x85a0d2c06f0959 0x5140d280bf1e32))) (q (q (w 0x3b3c07488cf05fa 0x231c09b8149000e 0x12020d3c05511b2 0x229401780071e32) (w 0x1bc46388d9034e 0x1d7a02ac13700aa 0x12ac2328327076e 0x1cec22c81f7065e)) (q (w 0xa442441a78816 0x1ab43ac847f0922 0x20c41a68041034e 0x7c22c814901d2) (w 0xa742e3414980aa 0x1b3c08881550396 0x8441ea84a10b76 0x136427a87a30efe))))) (q (q (q (q (w 0xd14074818b05f2 0x270c00f87e710a6 0x556372890b1282 0x3a4346834d0765) (w 0x7c02887c3068a 0x102435b86e51216 0x10540ac801a80a3 0x12403b83d50bea)) (q (w 0x941e084ab06aa 0xdec1d3832f0b4a 0x37ac03d84630cba 0x25040db81e10922) (w 0xd1407481df0dca 0x15d41724049800e 0x1e243ba879709e6 0x83c105821109b2))) (q (q (w 0x1a8c0278111095e 0x3a409283450092 0x242c003815500a2 0x1043ac86e51456) (w 0x1260ca80550292 0x14608882110ef9 0x7c41887c305be 0x52604987f880f7)) (q (w 0x7c403a836303b9 0xcbc595800505fa 0x3a428081450d0e 0x28c2fc833d06d2) (w 0x10fc1e88609015a 0x5c1fa8ad30db2 0xbc06c8011046a 0x77c020875908b2)))) (q (q (q (w 0x110c53886ce800b 0x1dfc24082111d16 0x5e020872b10a2 0x1e1c3ba82df0499) (w 0xa2c2a485fa80eb 0x3a2c367807709de 0x1ab403a82110d26 0x28e00b80410e56)) (q (w 0x24c3e685550f0d 0x1c00b80a3017e 0xb14585807b000a 0x1d2002c04900aa) (w 0x7c41f80d902ca 0x5e20486b710ae 0x284462833f01f5 0x1e3410883d501d2))) (q (q (w 0x215c2ef8017000e 0x12400288a10ffa 0x8b42ff400580aa 0x69405f84030886) (w 0xbf426c814509de 0x3a476788cf044a 0xbc37280071216 0x14421806f118e)) (q (w 0x9da002c01f00aa 0x96409940178922 0x3b6465783250bb6 0x19412a80d91bde) (w 0x1dca017c01f084a 0x13c40468e8b089a 0x270c3a58b0b02e6 0x1bec3728041058a)))))) (q (q (q (q (q (w 0x3a400381530093 0xbe0ca8005005e 0x23640bb82a50f69 0x12440a3402f805e) (w 0x7c1ba884909ee 0xf43cb40558bbe 0x19843bf87770f12 0x5c35181110422)) (q (w 0xf605b80e90bbe 0x82424584891d71 0x67c3c8802906ba 0x108424185a5046e) (w 0x1adc3ac81790f6a 0x1041e6828b11b6 0x1f5c0bb80170812 0x180c01e887d10b6))) (q (q (w 0x3a405b836f00aa 0x167a014c005005e 0xa943ed402f8436 0xc410886cf079a) (w 0x102435b80d900ea 0xa437289c300fe 0x3c542bb403d826e 0x167c024821b135a)) (q (w 0x1fc37d803d000e 0x1407486e51386 0x844015403d8052 0x1adc351804f0c82) (w 0x1043ac84090c86 0x9ea015c2c5143a 0x1b6c11f80498306 0x1bec015803d081a)))) (q (q (q (w 0x3a437289c300fe 0xf609b8029000a 0x10bc2bb819d045d 0xdfc07b8109053e) (w 0x2364467864102f2 0x5dc45a885b114a 0x7c01e806b0fae 0xb1450e84090d6e)) (q (w 0xf6002802901d2 0x15dc424821b09ed 0x1f0c16f85df06ea 0x1bec07b801f1062) (w 0x20c407488390f86 0xf40148005003e 0x59c2f48156809f 0x1bec1d283ff04ee))) (q (q (w 0xac3bf405581d2 0xf6c467402b8422 0x444015885b114a 0x1407480550d46) (w 0x1024321804f0052 0xb1450e80410eb2 0xec2564005807a 0x36406982e30c3a)) (q (w 0xae26a85d08053 0x1f41ab84d503d5 0xee42b877f1d16 0xd5c0f5802b1359) (w 0xec16f877500fa 0x25041868a4b1386 0x1ac00286e512b2 0x1b14002c005061a))))) (q (q (q (q (w 0x1a442b4812c8057 0xee42d80051496 0x8141c4810d03e5 0x216201ec6e51386) (w 0x15a401e877f01e6 0x14268801f023e 0x25644e182c50daa 0xac01d802b0dca)) (q (w 0xae6c68856800b 0xc3c248850b09a5 0x141f881db055a 0xdc4002403b88b2) (w 0x1f541c287b2807b 0x1bac3ea404f90b2 0x244415e40558f1e 0x8843ba82df0d1a))) (q (q (w 0x10435680550342 0x19620486430d0a 0x1f0a035cb730205 0x20c4493804101ea) (w 0x16fc6d54075803e 0x16ba03dc0050ac6 0x1e8c3b982d90342 0x1c20c838f1586)) (q (w 0x1ec027804d08a2 0x142df84910ac6 0x13602086ad007a 0x61c08882a501d5) (w 0x13601e804d0d46 0xf403dc20302dd 0x136026885f0f2a 0x1fe3bf8697055d)))) (q (q (q (w 0x215c42c807d0741 0x1dca046c77f10a2 0x28607181a10442 0x1c2b1808d00aa) (w 0x1d401e80050052 0x1d602684090d0a 0x8843c381090ee9 0x152046c4090d0a)) (q (w 0x1fc04681a10ad2 0xf402086ad00ea 0x1ec3ca404d809a 0x13601e804d10be) (w 0x1d63d580930f61 0x22a03dc54f0589 0x2164240834501ca 0x214442b83c70f46))) (q (q (w 0x22e1628b0b0efe 0x1df2046c18f0fa9 0x1f0c16f81110406 0x28e01e801f1062) (w 0x17f4214825d0865 0x1522056c0050586 0x2343e940a5814a 0x104356868d0f9e)) (q (w 0x1ea046c6e51456 0x2b41438443017e 0x36401d8ad281c7 0x29201dc0a3009a) (w 0xa645798115022e 0x117422f823706da 0x13400284910cf2 0x19422180a6814b)))))))) (q (q (q (q (q (q (q (w 0x1e343bf80ad068a 0x4440c382030516 0xec00380a50d46 0x28c0028563008a) (w 0xf402682c51616 0x2fc032808a8077 0xa4003844300f6 0xec00285630146)) (q (w 0x2340454045807a 0x49402280ad0516 0x142b886010ac6 0x1c372890b0bbe) (w 0xf401d80a30052 0x1940154045809a 0xfb42d885fb09de 0x2fc141821b0ac6))) (q (q (w 0x38c221814500f6 0x1a8c0c3828b015a 0xec0148007008a 0xf400286e51216) (w 0x142b280a3009a 0x1fc050804e8053 0x1024356868500d6 0x142b183710082)) (q (w 0x357420b866a8057 0x57407883291bd6 0x1401580290ac6 0x37c01e403b8146) (w 0x357400b80458d46 0x1401580290146 0x6843c4824a809b 0x5e40fe82030c86)))) (q (q (q (w 0x61c088840900aa 0x5c351804d009f 0xf42b1801f1aba 0xa4002802b0146) (w 0x5c01d8044802f 0xf42b1801f009e 0x5c01d86a30052 0x6840604017800a)) (q (w 0x7842b1888910f2 0x213418d831d000a 0x5c00a800f0032 0x2fc1fe4029807a) (w 0x20d46a280070126 0x641628b0b003e 0xf443a8015001e 0x1e00b802910d2))) (q (q (w 0x21e444489c70f91 0x21a400385630b42 0x1024321803d0052 0xc7418f80050056) (w 0x142b28017109a 0x8c439c80bc800b 0x1d2c42088d311aa 0x6a469240078082)) (q (w 0x1463c82d70822 0x7e1198004802f 0x12014c2390009 0xbbc002402b85ea) (w 0xf608280048077 0x12022c1010009 0xb1c002404d8596 0x15607e8004809f))))) (q (q (q (q (w 0x12032c2cf0009 0xb54002406b85a6 0x1fe168800480f7 0x12045c2d70009) (w 0x8c002408d847a 0x24e0d980048047 0x12050c2410009 0xbdc00240a3835e)) (q (w 0x29e1648004814b 0x12056c98d0009 0xfec00240bd87b2 0x37e61180048183) (w 0x12071c46b0009 0x12c400240e5991a 0x3c664a800481d7 0x1207ac4b30009))) (q (q (w 0x29cc00240f78826 0x3f6472800481f7 0x12080c2c10009 0xb3400241039612) (w 0x42629e8004820b 0x12086c5410009 0x158400241178a8a 0x4b62f08004824b)) (q (w 0x12099c4390009 0x11040024137887a 0x54e4e08004828f 0x120aacf430009) (w 0x2e400241599e76 0x5761de80048173 0x120b2cf3d0009 0x16dc002416f888a)))) (q (q (q (w 0x5de380800482e7 0x120bcc77b0009 0x1124002407180e2 0x26e04d80048307) (w 0x120c5c6950009 0x37d40024107820e 0x6561bc8004831f 0x120cec41d0009)) (q (w 0x13fc002419f8a52 0x69663b80048343 0x120d3c67d0009 0xee400241a988a6) (w 0x11e0238004835b 0x120d7c58b0009 0x1a9400241b186ee 0x6de56d80048367))) (q (q (w 0x120dec4bd0009 0x16400241c78836 0x72615f800480b3 0x120e5c4550009) (w 0x27c00240a98152 0x73e2fb8004813f 0x120eec62b0009 0x116c00241df9a2a)) (q (w 0x2c6058800483c3 0x12009c0130009 0x5d400240c7818e 0x7b678b800482eb) (w 0x12001c0030009 0x261c002406380c6 0x36006800483ef 0x120fec2fb0009)))))) (q (q (q (q (q (w 0x1444214005839a 0x13c239859080a3 0x296052800c839b 0x56e154815b0359) (w 0x358a0ffc4b50359 0x3c607880650cfe 0x1fa0f7c1ef1149 0xa9c0d642098436)) (q (w 0x56c01181f1060a 0x8c00181e082b7 0x19640fa8cfc8007 0xf400bcd25002e) (w 0x8e00980e9018e 0x3b40ac80570159 0x354043811c83eb 0x5260a486bc8417))) (q (q (w 0x24c0ad8dd703ed 0x11c0a381ec82b7 0x56e0d4815b03be 0x11e20a9c1530841) (w 0x11ea0d4c48d06ca 0xdc4107c6130546 0xbc432042118922 0x5b410bc7c31092)) (q (w 0x13dc0e685a082db 0x82616c8208839b 0x86603f83731ac5 0x3a419481cd0421) (w 0x2c5c10640b7816e 0xf40098016839b 0xb640344017818e 0xc0c04f821900d3)))) (q (q (q (w 0x31e011801301d2 0x1c1f28ad704c1 0x1adc1818927018e 0x8c00980e90812) (w 0xeec1bf8038800f 0x11fc25583cb0216 0x3b41be86e71002 0x2c2c36a8303000e)) (q (w 0x242c0f782c5143a 0x4c01180e90dca 0xe637986f8800f 0xf9c00384430d5d) (w 0x1b94585890b03de 0x8c0748303058a 0x38a003c3710026 0x8e248818900d2))) (q (q (w 0x3243dc80b30ee5 0x5441d4806982a2 0x2ce020874b0606 0x2ec0c3834506bd) (w 0x8c1f783dd0166 0x3a449386fb0352 0x4c1818007007a 0xea4421402386e2)) (q (w 0x1fc16c83068177 0x2cc05d82710436 0x1adc34d874b124e 0xdc400984090082) (w 0x1a401782708167 0x2ec204869b0606 0x4c020874b124e 0x3a437d8023000e))))) (q (q (q (q (w 0x1e1b880b300aa 0x8e320808f00b9 0x110c5638ceb0171 0x21c0fb80bf085a) (w 0x349401d83dd0706 0x51a017c0130606 0x57202ec0131a0a 0x5c07a80b7005e)) (q (w 0x2c2c02e86fb000e 0x91a00bc0e9058a 0x1d414a808f0412 0x664043811d017e) (w 0xc0c0d9819703c2 0x1b9451582c51616 0xbe0748013002e 0xb6403a808f00a1))) (q (q (w 0x2c2c08e81af017e 0x8c0cc4069858a 0x22c03f819705b2 0x1b9451584090d6e) (w 0x8c10d80988047 0xbc037806900ee 0x102c39d82c50daa 0x4c18180e9002e)) (q (w 0x1dcc1f087b28047 0x1bbc14a87b50f62 0x317c028402f848e 0x21c08e802f0f86) (w 0x1742cf821b0076 0x1c37d802302ce 0x4c18180e9002e 0xbc050815c805f)))) (q (q (q (w 0x4c01180f502ce 0x1c07486fb002e 0x1bbc147401786e2 0x93a011c8a50f0e) (w 0xe043d9844b088e 0x200415b86af0736 0x8ac01183e70dce 0x742d883ed0246)) (q (w 0x65c05381e11ac6 0x1b945158b0b00aa 0x3b41628a1d06fa 0xf4205873b07c6) (w 0x4c181801701d2 0x7ec2274023813e 0x23c3208e530f3a 0x1adc07882d90056))) (q (q (w 0x11404f80230812 0xb1450e837d00aa 0x5c074803d01da 0x2002011c0130606) (w 0x2b5a017c6e704ca 0xee45587cd0dde 0x1adc1628a1d005e 0xdc401140518812)) (q (w 0x3b4181837d00a2 0x5c01e82c5143a 0x23a011c01301d2 0x1dd202ec7b31366) (w 0x15c3eb87d307c2 0xc0c01d805d07ca 0xdc40b384090d6e 0xf400386fb0046))))))) (q (q (q (q (q (q (w 0x4c074801701da 0x21041df87c28077 0xdc40b3803b1072 0x5c076803d0046) (w 0x3a437d80070026 0x1e5418b878c800f 0x8e0b18126802f 0x6ac1ae87f302d1)) (q (w 0x11fc0df80790632 0x156a01dc2c5143a 0x3f2027c01f009e 0x375c0f0811d03e2) (w 0x15e003820b0126 0xb64035405d8116 0x9f40fc81fb0222 0x1740f68147010a))) (q (q (w 0x15e003820b00ae 0x154011804d0571 0x1360038057008a 0x24f202ec0d50511) (w 0x15402281550072 0x21c04b81f88073 0x1b94485803901aa 0xe604d801301d2)) (q (w 0xe4046805d0a55 0x11402a8023009a 0xe61b8800700ae 0x2fc06a814919fd) (w 0x1b3c0438346809b 0x2c2c026828903da 0xc011828b058a 0x15c022805502a6)))) (q (q (q (w 0x56c07486fb0152 0x1b1400380130072 0x87c146826e8007 0x87c148826e800f) (w 0x5ec0cd814c8047 0x1b9201cc5ab0492 0x79c215404d94f2 0x1664115808880af)) (q (w 0x92401c85b30296 0xd84205873b16aa 0x242c75f814f05fa 0x417e405d8dca) (w 0x1b3c0be80c28003 0x1cec01081e30936 0x66c20587171d7e 0x1a6c0a780070002))) (q (q (w 0x9c07f40218812 0xa5c49682730456 0x7ac1028c750072 0x1a6c34280070042) (w 0xd8400081a30812 0xbf420587171d7e 0xe241504001829e 0x1ab40f983a3040a)) (q (w 0x102434280410e56 0xaa40b081ac800f 0x9e08282868043 0xe614f82e9060d) (w 0x1632015c02b0575 0x284c18340698aae 0x6d4145804b037e 0x75430e80270876))))) (q (q (q (q (w 0x5c445a402780b2 0x1a7a025c4c3098a 0x6b421383eb0272 0x4a40c7808080df) (w 0x7cc16c8065032e 0x156a03ac1ed0006 0x7e02c8183003e 0x3940b28b5f0f39)) (q (w 0x1fa03cc055008a 0x472040c245021e 0x2160018c591952 0x20400880f70016) (w 0x65c08c40818006 0x20203fc1df00fe 0xbc40dc40818056 0x91409e81ba810f))) (q (q (w 0x5ba044c16f0366 0x1b02047c003010a 0x18f43cc407580ea 0x1aa414a87bb0f6a) (w 0xb640cb80fa8127 0x1adc34285cf03d2 0x2661a08178812f 0x10240a7869b0695)) (q (w 0x159409a86bd0c3a 0x27e06c861c8137 0x141a050c1bb00d5 0xd1402b40a78406) (w 0x1e6c257800080af 0x63d687b30f62 0x2ce083812d0cb1 0x1af205bc05f0365)))) (q (q (q (w 0x2e63f281130722 0x47205bc0b70111 0xe640c240bb98b2 0x65c00185690187) (w 0x674042808b018f 0x1d41a181a0810b 0x158c52584090d0a 0x33c05d40758006)) (q (w 0x21403a80cf8022 0x10c15640758006 0xcc4233850b07ee 0x1164040832d0322) (w 0x87413940438006 0x15940cc80af0103 0x1a6c51a80731496 0x249c204849d0d6e))) (q (q (w 0x19c05f803f0086 0x6cc08e81970146 0xc03a8137016e 0x2d1459540438062) (w 0x1ce22c84d307a2 0x10240b686b70125 0x121c04340859496 0x28e0428002810f)) (q (w 0xd9c0c382790f2d 0xccc072c28b01c7 0x5fc187862907ae 0xc22c80a30aca) (w 0x249c07140a38086 0x10c00180a301e3 0x292c04982168087 0x85c2d581c48147)))))) (q (q (q (q (q (w 0x1adc071884f0406 0x2dc08e40f58812 0xc03a804301ba 0x4406880ba8087) (w 0x10c008808e816f 0x1594186401180ea 0xfc035809f05b2 0x3644c5806100be)) (q (w 0xfe2021c687016e 0x312039c07309ca 0x10fc039863f06b2 0x1ce06c845915a6) (w 0x38c33382a503c9 0x1dc02180730812 0x10e01880d90d0e 0x49c0a0818d00f5))) (q (q (w 0x1ce00881ed0252 0x6040ed8069046d 0x6b40ec899f0a1a 0xc01082a91df2) (w 0x7e087801e8043 0x124432e83af0e5d 0x4bc3d440698312 0x442047c8990f0a)) (q (w 0xb6410d809f814e 0x47402f806b0116 0x1a4047816b017e 0x1cec00f864f0aca) (w 0x84162840b1616 0x1ea02fc00300e2 0x1dc0cb811d008e 0x6b40a281eb0b52)))) (q (q (q (w 0x1b3c34282d90516 0x11e5258409061a 0x11c2b280e500dd 0xa943ca40478006) (w 0x38c21882030ee6 0xcdc020874b0236 0x23c037c0e300d3 0x10c039805f008e)) (q (w 0x33c00180750022 0x6ca008c0030022 0x224008800b018e 0x4400580090006) (w 0x6b402c80e48087 0x35408e803300c6 0x10245258666808f 0x35408e80770ac6))) (q (q (w 0x17e00180110086 0xc4c5328c9f0141 0x8541718e3b0512 0xcc01a800b0012) (w 0x27a005c0d5023a 0x86c2b2806b05b2 0x16407b801f0376 0x23c037840b0e76)) (q (w 0x11c02f800b0166 0x2402180d5023a 0x1a72004c0030022 0x80c1a1400b81e6) (w 0x4ac094801b00ca 0x2402a80450006 0x37c2528c4a8023 0x115c16c828b02e6))))) (q (q (q (q (w 0x15a40618197061a 0x7c02c8062803f 0x158c042401f8ac6 0xd60ff82828067) (w 0xcc2b180e30516 0xc2b48115003e 0x36a00fc0090022 0x7c019c0030ac6)) (q (w 0x244789808e8087 0x1cac18684570132 0x292c16280410daa 0x180402185690ac6) (w 0x24008851b0006 0x10c419b4011803e 0x158c525826101c6 0x46001801f0022))) (q (q (w 0x7e37c81f5129d 0x18643b8803b1da1 0x74c11b8185009a 0x60c032819f032e) (w 0x914025830d05b2 0x292c03c802b003a 0x102435b805501da 0x2401e80410e56)) (q (w 0x24f2015c0030022 0x10e37c809b0172 0x116421f834f0659 0x324040404781ae) (w 0xdf400080af052a 0x159402180470606 0x1a6c35b86010056 0x441628a1d0812)))) (q (q (q (w 0x3b4022803d00aa 0xc0a000c0030012 0x5b402880af005a 0x38c051884f0406) (w 0x3b420486b70002 0x240018011007a 0x6c0a083668003 0x404031802b824e)) (q (w 0x154022802100b2 0x400180110012 0x59424380948043 0x56437c801b129e) (w 0x6e02a8045015a 0x1540228ef10069 0x6c06a80e50012 0x7a00dc0030012))) (q (q (w 0x240108055008a 0xc84448401f8022 0xc84450402d9126 0x13bc016802f1146) (w 0x6b40bc869f028a 0xb140718a1d0516 0x159401e80ed02ea 0x4010801b003e)) (q (w 0x600180110012 0x14c0c1847f0105 0x1e1c3be82d918c6 0x36c1b381870f1e) (w 0x3b449382c5143a 0xc008803d00aa 0xaa00dc0090002 0x15402280030256))))))))) (q (q (q (q (q (q (w 0x13c144401f8012 0xec1c7402180b2 0x3b43b987950f0e 0xf4205873b07c6) (w 0x16d4454402b8012 0xf4c1e7803b027e 0x42c0e186171ce2 0x1f411085b103d6)) (q (w 0xb6413f821b07da 0x80c1b386410516 0x9c04783e30056 0x1b5435b86850e76) (w 0x193c16284090816 0x340af80210aca 0x6ec00f801d01aa 0x114076801b00b2))) (q (q (w 0xc008803d00aa 0x23a008c0090002 0x38c145817900d2 0x44078801f01e2) (w 0x600480030002 0x4ec367800b19c9 0x1adc16286d51496 0x10439584090d0a)) (q (w 0x14bc1ad807a8013 0xaac30a8029024a 0x164c368825f034e 0x8da005c0ab0652) (w 0x15c3d840118bda 0x25bc4a28003052a 0xc43d4401b8e2e 0x50a00dc2950036)))) (q (q (q (w 0x67c060813302be 0x2cac0ea84350426 0x10dc0ab81db01c2 0x35740ca80bd0262) (w 0x23400181bd0aca 0x8dc12f401d8002 0x4194858315e6 0xf412a8188803f)) (q (w 0x390c5a381ca8043 0xc0ee80eb0ad2 0x9e000808d02ee 0xf40ef8dd70361) (w 0x572014c001011a 0x35740ca80a9007a 0x35c17380048057 0x95405882ed0206))) (q (q (w 0x2fc1954005807a 0x155c10d838307e6 0x101430c86170306 0xb6000800300a6) (w 0x86c10e807d00fd 0xf4001827104e6 0x1ec41038772805f 0xba01ac1510192)) (q (w 0x146400180350036 0x1ab435889631332 0x8dc181800b0146 0xf467780051496) (w 0x42b185690006 0x129c12981e8800b 0x14e46df8537032e 0x18bc184838d02ee))))) (q (q (q (q (w 0x73419389011386 0x2cac32886ad0d66 0x7f407c8b5f040a 0x158c2b4803108b2) (w 0x1600280010006 0x419480110015 0x3bc0a880e68017 0x33413580068023)) (q (w 0xa3408f81510196 0x102c00886850036 0x15a400283030812 0x5b2002c0030ac6) (w 0x5b2003c00104ae 0x210c10280070016 0xc2b48563000a 0x124410740058066))) (q (q (w 0x214003c0010652 0x2e01e8003000a 0x213c3d882030169 0x159400f80e3052a) (w 0x2122005c0030016 0xf5400387350a4a 0x210401e8843012e 0xc3be807d0406)) (q (w 0x7c2188848800f 0x1f0c3be8203000e 0x1e00180050016 0x2e00180050012) (w 0xe4c682806103ed 0xfc1568461065e 0xf40d480210922 0x249c00580e30002)))) (q (q (q (w 0x1e0018005000e 0x400181211df1 0x10435680928017 0x2e00180050016) (w 0xb643be83d50d99 0x6fc11d85910a72 0x4194805b08be 0x460018843040a)) (q (w 0x20e400880871091 0x2c42087c31086 0x1c00180051df2 0x38c03e884e8017) (w 0x2c2b2801f01ea 0x24001400b8006 0xb2004c00b000a 0xd9c0c3877d05b2))) (q (q (w 0x249c003800301f2 0x42b286fb0016 0x2ac2008c0050012 0x86c1f9826f0192) (w 0x1a6c00180530306 0xacc637401b8812 0xe401283ad08fe 0x20e441f837f071e)) (q (w 0x21043d088470f86 0xb6400d87e31076 0x1b3c0c386ad143a 0x441818041058a) (w 0x249c0038003000a 0x38c00580090aca 0x1600589270006 0x129a003c323022d)))))) (q (q (q (q (q (w 0x1ab40068901032e 0x30448f814502be 0x70406981fd1316 0x2340bb800301b2) (w 0x262b4800103ba 0xa0c02a8ead0091 0x73c06c816f0182 0x4002808d0006)) (q (w 0x1e27480068017 0x6dc033872908f5 0x3ac01e802903be 0x2c37d81090152) (w 0x1404685630aca 0x17d42ea400d8002 0x3ab40e381090326 0x3041418055024e))) (q (q (w 0xc0e780d902de 0x292008c001011a 0x14cc060810d02be 0xa429580a901aa) (w 0x2340bb80270012 0xfa004c001037a 0xf401481df00ce 0x2a200dc001011a)) (q (w 0x72416c801b000e 0x164004800b1df2 0x1e0018001000a 0x1f422c88f1002d) (w 0xc2c1ef85d50d5a 0x8140a2828b038e 0x34c06082831b2a 0xc21280d903fa)))) (q (q (q (w 0x1a42004c001011a 0x292c48081eb01de 0x51414586a90d5a 0x2a45a380c10506) (w 0x5dc2b480290012 0x260008003011a 0xbfc3038145183d 0x65c0e882d91496)) (q (w 0x404681df036e 0x43c0c5400b8006 0x302001c0030002 0x11402a8b471d5a) (w 0x4400580a90006 0x1400080070012 0x74006802a8007 0xc0008005011a))) (q (q (w 0x2001c00f0003 0x540004005863a 0x2600c8000800f 0x2005c31b0001) (w 0x21bc000400d8fda 0x1b5431d8036801f 0x15a443c86c1058a 0xc00481a510d2)) (q (w 0x1c00580050002 0x80404e40118d8a 0x56000801110ca 0x1b0400a8207006d) (w 0x1c004801110ea 0xda00ac0010006 0x44c00180010d26 0x1b0400a813510ca))))) (q (q (q (w 0xc003801110ea 0xda00ac0010012 0x21e443283ad07aa 0x21a400a80e90026) (w 0x1b040088875034a 0x1c00480010006 0x21d2008c0050016 0x1712009c0250aca)) (q (w 0x13e402e852103ae 0x15c46db84af0046 0x102c38b84090d36 0x1b42f9849d146a) (w 0x21a41bf83c90692 0x53c16286d5034a 0x159443a82490336 0x442b18879026a))) (q (q (w 0x1c000800f001a 0x2c00280030012 0x110c4938406801b 0x3e41f484ab0b62) (w 0x1b46a285df001a 0x69443485f30796 0x158c43c82c50daa 0xc00380010022)) (q (w 0x3600580050012 0xdfc006801310c9 0x158c43c81a510d2 0x2c00280010022) (w 0x2400180070226 0x1106e2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h79 h80 h95 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4007,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1189,Z2109,Z3177⟩,⟨⟨(R u39 Z319 39),Z4098,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1389 u95 95) u123 123),Z2335,Z3540⟩,⟨(R u79 Z658 79),(R u32 Z1617 32),Z2671,Z3784⟩,⟨(R u82 Z997 82),(R u39 Z1867 39),(R u119 Z2888 119),(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1241,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨⟨Z429,Z4127,Z429,Z429⟩,(R u32 Z1411 32),(R u63 (R u39 Z2399 39) 63),Z3593⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1714 34),(R (R Z2721 u55 55) u61 61),Z3810⟩,⟨Z1038,(R u34 Z1917 34),Z2947,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,Z1280,(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨Z515,Z4151,Z515,Z515⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3639⟩,⟨(R u82 Z914 82),(R u39 Z1752 39),Z2761,Z3841⟩,⟨(R u18 Z1077 18),(R (R u39 Z1979 39) u55 55),Z2984,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1329 82),(R Z2273 u76 76),Z3488⟩,⟨⟨Z573,Z4167,Z573,Z573⟩,(R u32 Z1504 32),(R u119 Z2621 119),Z3718⟩,⟨Z952,(R u34 Z1802 34),Z2804,Z3877⟩,⟨Z1130,Z2067,Z3085,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1196 32),Z2115,(R Z3200 u61 61)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4102,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R (R Z1393 u95 95) u123 123),Z2348,Z3555⟩,⟨Z664,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2682,Z3791⟩,⟨(R u82 Z1007 82),Z1886,(R u119 Z2895 119),(R Z3910 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1248,Z2185,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1429,(R u112 (R u80 Z2479 80) 112),Z3602⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1730 98),(R u119 Z2727 119),Z3823⟩,⟨Z1046,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4049,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1288,Z2231,Z3388⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,Z1481,(R u98 (R u82 Z2577 82) 98),Z3665⟩,⟨Z924,(R u39 Z1765 39),Z2776,Z3854⟩,⟨(R u18 Z1089 18),(R (R u39 Z1984 39) u55 55),Z2992,(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z244,Z4084,Z244,Z244⟩,Z1343,(R Z2297 u61 61),Z3495⟩,⟨(R Z588 u16 16),(R u32 Z1512 32),(R u119 Z2633 119),Z3724⟩,⟨Z964,(R u98 Z1826 98),(R u127 (R u119 Z2843 119) 127),Z3882⟩,⟨(R (R Z1153 u31 31) u55 55),Z2077,(R Z3093 u59 59),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4015,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1202 32),(R u34 Z2131 34),Z3223⟩,⟨⟨(R Z378 u16 16),Z4118,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1398,(R u112 Z2358 112),Z3572⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1663 1) 34),Z2694,Z3799⟩,⟨(R u82 Z1011 82),(R Z1900 u103 103),Z2920,(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1260,(R Z2196 u59 59),Z3321⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R (R Z1446 u76 76) u96 96),Z2511,Z3616⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),(R u119 Z2738 119),Z3829⟩,⟨Z1058,(R u98 Z1948 98),Z2965,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4055,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1299 18),Z2243,Z3399⟩,⟨⟨(R u79 Z551 79),Z4159,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1496 u95 95) u125 125),Z2594,Z3683⟩,⟨Z936,Z1782,Z2782,Z3863⟩,⟨(R u82 Z1107 82),(R u39 Z2017 39),Z2998,(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z262,Z4090,Z262,Z262⟩,(R (R Z1364 u31 31) u59 59),Z2307,Z3505⟩,⟨Z625,(R u32 Z1516 32),Z2652,Z3738⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),Z2859,Z3886⟩,⟨Z1167,Z2091,Z3111,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1234 u72 72) u96 96),(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1403,(R u112 Z2369 112),Z3578⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 (R u65 Z1689 65) 98),Z2699,Z3805⟩,⟨Z1025,(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1268,(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z475,Z4147,Z475,Z475⟩,Z1455,Z2537,Z3620⟩,⟨(R u82 Z907 82),(R u98 Z1742 98),Z2753,Z3835⟩,⟨Z1070,(R u39 Z1969 39),Z2971,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4060,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1316 82),(R u112 Z2255 112),Z3439⟩,⟨⟨(R u79 Z557 79),Z4163,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1500,(R (R Z2615 u55 55) u59 59),Z3697⟩,⟨Z941,(R Z1795 u103 103),Z2794,Z3873⟩,⟨(R u82 Z1119 82),(R u112 Z2054 112),Z3015,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4094,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1370,(R (R Z2325 u111 111) u125 125),Z3524⟩,⟨Z637,(R (R Z1547 u78 78) u96 96),Z2656,Z3763⟩,⟨(R u18 Z981 18),Z1850,(R Z2880 u55 55),(R Z3899 u72 72)⟩,⟨(R Z1176 u95 95),Z2097,(R (R Z3118 u123 123) u128 128),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4008,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1190 32),Z2111,Z3194⟩,⟨⟨(R Z321 u15 15),Z4099,(R Z321 u15 15),(R Z321 u15 15)⟩,(R (R Z1390 u95 95) u123 123),Z2336,Z3542⟩,⟨(R u79 Z659 79),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2673,Z3786⟩,⟨(R u82 Z998 82),(R u39 Z1868 39),(R u119 Z2889 119),(R Z3905 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1242,Z2166,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1412 32),(R u112 Z2472 112),Z3594⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1715 34),(R (R Z2722 u55 55) u61 61),Z3813⟩,⟨Z1039,(R u34 Z1922 34),Z2948,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4046,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1282,Z2223,Z3339⟩,⟨⟨Z516,Z4152,Z516,Z516⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3641⟩,⟨(R u82 (R Z916 u66 66) 82),Z1754,Z2762,Z3847⟩,⟨(R u18 Z1081 18),(R (R u39 Z1981 39) u55 55),Z2989,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1331 82),Z2276,Z3489⟩,⟨Z574,Z1507,Z2623,Z3719⟩,⟨Z960,(R u34 Z1810 34),(R u127 (R u119 Z2834 119) 127),Z3879⟩,⟨Z1132,Z2070,Z3086,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1197 32),Z2117,(R Z3201 u61 61)⟩,⟨⟨Z363,Z4114,Z363,Z363⟩,Z1394,Z2349,Z3559⟩,⟨(R Z669 u78 78),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2690,Z3792⟩,⟨(R u82 Z1008 82),Z1887,Z2897,(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1251,(R Z2191 u59 59),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1441 u76 76) u96 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3613⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1731 98),(R u119 Z2729 119),Z3826⟩,⟨Z1048,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,(R u18 Z1290 18),Z2232,Z3392⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,Z1490,(R u98 (R u82 Z2583 82) 98),Z3668⟩,⟨Z926,Z1770,Z2778,Z3858⟩,⟨(R u18 Z1094 18),Z2011,Z2994,(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z247,Z4087,Z247,Z247⟩,Z1349,(R Z2299 u61 61),Z3496⟩,⟨(R Z590 u16 16),(R u32 Z1513 32),(R u119 Z2639 119),Z3733⟩,⟨Z966,(R u98 Z1827 98),(R u127 (R u119 Z2847 119) 127),Z3883⟩,⟨(R (R Z1154 u31 31) u55 55),Z2080,(R Z3094 u59 59),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4016,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1229 u72 72) u96 96),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z379 u16 16),Z4119,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1399 32),Z2361,Z3574⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1666 1) 34),Z2695,Z3800⟩,⟨(R u82 Z1012 82),(R Z1901 u103 103),Z2921,(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1262,Z2198,Z3324⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,Z1447,Z2512,Z3617⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),(R u119 Z2739 119),Z3830⟩,⟨Z1063,(R u98 Z1949 98),Z2966,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1303 18),(R u112 Z2250 112),Z3410⟩,⟨⟨Z554,Z4160,Z554,Z554⟩,(R (R Z1497 u95 95) u125 125),Z2598,Z3684⟩,⟨Z937,Z1792,Z2787,Z3864⟩,⟨(R u82 Z1109 82),(R u39 Z2018 39),Z3003,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4091,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R (R Z1366 u31 31) u59 59),Z2309,Z3517⟩,⟨Z626,Z1525,Z2653,Z3739⟩,⟨(R u18 Z972 18),(R u98 Z1838 98),Z2871,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u119 Z1168 119),Z2093,Z3112,Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4021,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1235,(R u98 Z2154 98),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4123,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1404,(R Z2380 u78 78),Z3579⟩,⟨(R u79 Z761 79),(R u98 (R u65 Z1692 65) 98),Z2700,Z3806⟩,⟨Z1027,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3331⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z4148,(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,Z1464,Z2538,Z3632⟩,⟨(R u82 Z909 82),(R u98 (R Z1745 u66 66) 98),Z2755,Z3837⟩,⟨Z1072,(R u39 Z1971 39),Z2972,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4061,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1319 82),Z2257,Z3451⟩,⟨⟨Z558,Z4164,Z558,Z558⟩,(R u32 Z1501 32),(R (R Z2616 u55 55) u59 59),Z3703⟩,⟨Z948,(R Z1798 u103 103),Z2799,Z3874⟩,⟨(R u82 Z1120 82),(R (R Z2060 u72 72) u103 103),Z3016,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4095,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1375,(R (R Z2326 u111 111) u125 125),Z3536⟩,⟨Z638,(R (R Z1549 u78 78) u96 96),Z2664,Z3765⟩,⟨(R u18 Z983 18),Z1852,(R Z2881 u55 55),(R Z3900 u72 72)⟩,⟨Z1182,Z2102,(R (R Z3119 u123 123) u128 128),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4009,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1191 32),Z2112,(R Z3198 u61 61)⟩,⟨⟨(R u79 Z340 79),Z4100,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1391 u123 123),Z2338,Z3543⟩,⟨(R u79 Z660 79),(R u32 (R Z1628 u31 31) 32),Z2678,Z3787⟩,⟨(R u82 Z999 82),Z1872,(R u119 Z2891 119),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1245,Z2170,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z443 65),Z4129,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1413 32),(R u112 (R u80 Z2474 80) 112),Z3595⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3816⟩,⟨Z1043,(R u34 Z1924 34),Z2958,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4047,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1285,Z2226,Z3341⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,Z1478,(R u34 (R u18 Z2560 18) 34),Z3644⟩,⟨Z917,(R u39 Z1763 39),Z2767,Z3848⟩,⟨(R u18 Z1083 18),(R (R u39 Z1982 39) u55 55),Z2990,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1332 82),Z2277,Z3491⟩,⟨Z575,Z1509,(R u119 Z2626 119),Z3721⟩,⟨Z961,(R u34 Z1811 34),(R u127 (R u119 Z2837 119) 127),Z3880⟩,⟨Z1141,Z2074,Z3091,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1199 32),(R u34 Z2122 34),Z3220⟩,⟨⟨(R Z374 u16 16),Z4116,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u32 Z1395 32),(R u112 Z2356 112),Z3564⟩,⟨Z678,(R u32 (R Z1632 u16 16) 32),Z2691,Z3794⟩,⟨(R u82 Z1009 82),Z1898,(R Z2911 u128 128),(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1256,(R Z2193 u59 59),Z3317⟩,⟨⟨(R u65 Z450 65),Z4141,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1443 u76 76) u96 96),Z2488,Z3614⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1732 98),(R u119 Z2730 119),Z3827⟩,⟨Z1051,(R u98 Z1942 98),(R Z2962 u123 123),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4052,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1293 18),Z2233,Z3395⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),Z3680⟩,⟨Z934,Z1780,Z2779,Z3860⟩,⟨(R u18 Z1095 18),(R u39 Z2014 39),Z2995,(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z249,Z4088,Z249,Z249⟩,Z1355,(R Z2300 u61 61),Z3498⟩,⟨Z618,(R u32 Z1514 32),(R Z2644 u123 123),Z3735⟩,⟨Z967,(R u98 Z1828 98),(R u127 (R u119 Z2850 119) 127),Z3884⟩,⟨(R (R Z1155 u31 31) u55 55),Z2083,(R Z3095 u59 59),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4017,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1232 u72 72) u96 96),(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1400 32),Z2363,Z3575⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R u1 Z1668 1) 34),Z2696,Z3801⟩,⟨Z1021,(R Z1904 u103 103),Z2932,(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1264,Z2200,Z3325⟩,⟨⟨Z471,Z4145,Z471,Z471⟩,Z1452,Z2513,Z3618⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),(R u119 Z2742 119),Z3832⟩,⟨Z1064,Z1955,Z2968,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4058,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1306 18),Z2252,Z3434⟩,⟨⟨(R u79 Z555 79),Z4161,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1498 u125 125),Z2604,Z3686⟩,⟨Z938,(R Z1793 u103 103),Z2788,Z3866⟩,⟨(R u82 Z1113 82),(R u39 Z2021 39),Z3004,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4092,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3519⟩,⟨Z627,Z1533,Z2654,Z3741⟩,⟨(R u18 Z973 18),(R u98 Z1839 98),Z2872,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u119 Z1171 119),Z2094,Z3113,Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4023,Z88,Z88⟩,Z1236,(R u98 Z2157 98),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z424 1),Z4125,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1406 32),(R u63 Z2394 63),Z3589⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),Z2710,Z3808⟩,⟨Z1032,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,Z1274,(R Z2220 u123 123),Z3333⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z4149,(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,(R (R Z1469 u31 31) u61 61),Z2539,Z3635⟩,⟨(R u82 Z910 82),Z1746,Z2756,Z3839⟩,⟨Z1074,(R u39 Z1973 39),Z2977,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1323 82),(R u112 Z2261 112),Z3452⟩,⟨⟨(R Z562 u76 76),Z4165,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u32 Z1502 32),(R (R Z2619 u55 55) u59 59),Z3706⟩,⟨Z949,Z1799,Z2801,Z3875⟩,⟨Z1126,Z2064,Z3017,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4096,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1381,(R (R Z2328 u111 111) u125 125),Z3538⟩,⟨(R u79 Z656 79),(R (R Z1550 u78 78) u96 96),Z2665,Z3773⟩,⟨(R u18 Z985 18),(R u39 Z1854 39),(R Z2883 u55 55),(R Z3901 u72 72)⟩,⟨(R u32 Z1184 32),Z2103,(R (R Z3120 u123 123) u128 128),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4010,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1192,Z2114,(R Z3199 u61 61)⟩,⟨⟨(R u79 Z343 79),Z4101,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3553⟩,⟨Z663,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2681,Z3789⟩,⟨(R u82 Z1000 82),Z1877,(R u119 Z2892 119),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,Z2174,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1424,(R u112 (R u80 Z2476 80) 112),Z3596⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3817⟩,⟨Z1044,(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4048,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,Z1286,Z2227,Z3353⟩,⟨⟨Z521,Z4154,Z521,Z521⟩,Z1479,(R u34 (R u18 Z2561 18) 34),Z3661⟩,⟨Z922,(R u39 Z1764 39),Z2768,Z3849⟩,⟨(R u18 Z1087 18),(R (R u39 Z1983 39) u55 55),Z2991,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1341,Z2281,Z3493⟩,⟨Z585,Z1510,(R u119 Z2632 119),Z3722⟩,⟨Z963,(R u34 Z1813 34),(R u127 (R u119 Z2841 119) 127),Z3881⟩,⟨(R (R Z1151 u31 31) u55 55),Z2076,(R Z3092 u59 59),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1200 32),(R u34 Z2125 34),Z3222⟩,⟨⟨(R Z377 u16 16),Z4117,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1397,(R u112 Z2357 112),Z3566⟩,⟨(R Z692 u16 16),Z1659,Z2693,Z3795⟩,⟨(R u82 Z1010 82),(R Z1899 u103 103),Z2912,(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1259,(R Z2195 u59 59),Z3318⟩,⟨⟨(R u65 Z452 65),Z4142,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1445 u76 76) u96 96),Z2499,Z3615⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z2733,Z3828⟩,⟨Z1057,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4054,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1297 18),Z2239,Z3397⟩,⟨⟨(R u79 Z550 79),Z4158,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3682⟩,⟨Z935,Z1781,Z2781,Z3861⟩,⟨(R u82 Z1103 82),(R u39 Z2015 39),Z2997,(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z261,Z4089,Z261,Z261⟩,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3500⟩,⟨Z624,(R u32 Z1515 32),Z2647,Z3737⟩,⟨Z970,(R u98 Z1836 98),(R u119 (R Z2855 u103 103) 119),Z3885⟩,⟨(R u119 Z1162 119),Z2086,(R Z3096 u59 59),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1233 u72 72) u96 96),(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1401 32),(R u112 Z2367 112),Z3577⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 (R u1 Z1669 1) 34),Z2697,Z3803⟩,⟨Z1023,Z1905,(R (R Z2933 u59 59) u61 61),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1265,Z2211,Z3327⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,Z1453,Z2525,Z3619⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),(R Z2751 u125 125),Z3833⟩,⟨Z1069,(R u39 Z1962 39),Z2969,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4059,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1311,(R u112 Z2254 112),Z3437⟩,⟨⟨(R u79 Z556 79),Z4162,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1499 u95 95) u125 125),Z2610,Z3688⟩,⟨Z940,(R Z1794 u103 103),Z2793,Z3868⟩,⟨(R u82 Z1115 82),(R u112 Z2051 112),Z3013,(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,Z1369,(R Z2324 u111 111),Z3521⟩,⟨Z628,Z1535,Z2655,Z3756⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),Z2878,(R Z3898 u72 72)⟩,⟨(R u119 Z1174 119),Z2096,Z3117,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1239,(R u98 Z2158 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z426 1),Z4126,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1407 32),(R u63 (R u39 Z2396 39) 63),Z3591⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1695 65) 98),Z2719,Z3809⟩,⟨Z1037,(R u34 Z1916 34),Z2946,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,Z1277,(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,(R (R Z1470 u31 31) u61 61),Z2541,Z3637⟩,⟨(R u82 Z912 82),(R u39 Z1751 39),Z2757,Z3840⟩,⟨Z1076,(R u39 Z1976 39),Z2978,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1325 82),(R u112 Z2266 112),Z3458⟩,⟨⟨Z568,Z4166,Z568,Z568⟩,(R u32 Z1503 32),(R (R Z2620 u55 55) u59 59),Z3716⟩,⟨Z951,(R u34 Z1800 34),Z2802,Z3876⟩,⟨Z1129,Z2065,Z3071,Z3981⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4097,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1388 u95 95),Z2329,Z3539⟩,⟨(R u79 Z657 79),(R (R Z1552 u78 78) u96 96),Z2670,Z3774⟩,⟨(R u18 Z986 18),(R u39 Z1866 39),(R Z2884 u55 55),(R Z3902 u72 72)⟩,⟨(R u32 Z1187 32),Z2106,(R (R Z3122 u123 123) u128 128),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
