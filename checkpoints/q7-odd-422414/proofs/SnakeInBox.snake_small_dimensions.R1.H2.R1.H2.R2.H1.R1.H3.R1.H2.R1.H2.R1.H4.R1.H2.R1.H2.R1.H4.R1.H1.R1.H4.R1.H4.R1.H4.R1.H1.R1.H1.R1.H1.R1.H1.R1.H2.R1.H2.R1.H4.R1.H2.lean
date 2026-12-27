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
private def s1872345 : Store4 := (node (node (node (node (node (lf 548871) (lf 127008023044231) (lf 3195139) (lf 548871)) (node (lf 7748434236364146507923) (lf 6241853525) (lf 3441003) (lf 7748434236364146507923)) (node (lf 127005875298439) (lf 106994141370980030466244642) (lf 1523740) (lf 127005875298439)) (node (lf 12685058227) (lf 1974385) (lf 15704997994) (lf 12685058227))) (node (node (lf 2617368583) (lf 1663051) (lf 3326247) (lf 2617368583)) (node (lf 48929945346069) (lf 119311441649815) (lf 3506547) (lf 48929945346069)) (node (lf 1400875) (lf 1612345298024710182) (lf 1335363) (lf 1400875)) (node (lf 3825541145) (lf 134706483716307) (lf 16107044931) (lf 3825541145))) (node (node (lf 1812062219) (lf 100344827939109294114947084) (lf 3293509) (lf 1812062219)) (node (lf 10478164998020038606860) (lf 1117012018962530504) (lf 196624) (lf 10478164998020038606860)) (node (lf 15906218155) (lf 136904835670185) (lf 1425475) (lf 15906218155)) (node (lf 1548349) (lf 139104664576181) (lf 14630559834) (lf 1548349))) (node (node (lf 1171471) (lf 131955422757064) (lf 3440987) (lf 1171471)) (node (lf 1417379) (lf 68725718605901) (lf 1425432) (lf 1417379)) (node (lf 132503030849709) (lf 62129722712109) (lf 14631223386) (lf 132503030849709)) (node (lf 1859779) (lf 136905573990584) (lf 16913309820) (lf 1859779)))) (node (node (node (lf 1138823) (lf 1035945575395639430) (lf 3449251) (lf 1138823)) (node (lf 14228553877) (lf 14832836821) (lf 3285391) (lf 14228553877)) (node (lf 3825541159) (lf 8929278099347788546210) (lf 14630469660) (lf 3825541159)) (node (lf 16443187381) (lf 1657386792527724592) (lf 16912957564) (lf 16443187381))) (node (node (lf 11208351879) (lf 7181262859) (lf 3195187) (lf 11208351879)) (node (lf 1269787) (lf 118211594469526) (lf 3424633) (lf 1269787)) (node (lf 102815948431499) (lf 15504007335) (lf 14631067738) (lf 102815948431499)) (node (lf 101717040857256) (lf 134156727894194) (lf 16644595832) (lf 101717040857256))) (node (node (lf 10403045515) (lf 15906513101) (lf 3440975) (lf 10403045515)) (node (lf 10403111055) (lf 1558296054712582170) (lf 1523728) (lf 10403111055)) (node (lf 15906349229) (lf 1630362445917470794) (lf 1425509) (lf 15906349229)) (node (lf 139100906021037) (lf 9150688575524852891828) (lf 131956025983066) (lf 139100906021037))) (node (node (lf 11745222795) (lf 120410953392339) (lf 3318163) (lf 11745222795)) (node (lf 1482925) (lf 14832853197) (lf 1597464) (lf 1482925)) (node (lf 100617462112403) (lf 139104127639757) (lf 15704965226) (lf 100617462112403)) (node (lf 1745091) (lf 1711436585663037500) (lf 136354877866086) (lf 1745091)))) (node (node (node (lf 1204363) (lf 14564270279) (lf 3293455) (lf 1204363)) (node (lf 12282159251) (lf 1761367) (lf 3457393) (lf 12282159251)) (node (lf 12416524455) (lf 1876195) (lf 15704342556) (lf 12416524455)) (node (lf 101717107859607) (lf 132507057856721) (lf 14631329882) (lf 101717107859607))) (node (node (lf 13356032135) (lf 1053962173263995074) (lf 3408193) (lf 13356032135)) (node (lf 12550627467) (lf 66526426882073) (lf 3219847) (lf 12550627467)) (node (lf 129205167022219) (lf 66528037642343) (lf 15704342563) (lf 129205167022219)) (node (lf 103916399648939) (lf 68727597867123) (lf 14362124374) (lf 103916399648939))) (node (node (lf 13624369291) (lf 183623811153934) (lf 3359063) (lf 13624369291)) (node (lf 352291) (lf 120960977617098) (lf 14630469648) (lf 352291)) (node (lf 96218744414351) (lf 15906726091) (lf 16107552880) (lf 96218744414351)) (node (lf 1597507) (lf 1693419988130267224) (lf 15435874405) (lf 1597507))) (node (node (lf 3422740499) (lf 120410953375891) (lf 3408231) (lf 3422740499)) (node (lf 1368103) (lf 16980353229) (lf 15435874328) (lf 1368103)) (node (lf 133603213631667) (lf 8855504637150434525356) (lf 16912924796) (lf 133603213631667)) (node (lf 1745101) (lf 139104664527037) (lf 136355146301546) (lf 1745101)))) (node (node (node (lf 1597587) (lf 14027399305) (lf 3178789) (lf 1597587)) (node (lf 14429642887) (lf 1540279456911376406) (lf 3359091) (lf 14429642887)) (node (lf 15637815465) (lf 1892455) (lf 1425571) (lf 15637815465)) (node (lf 101167352037526) (lf 1666395641519816786) (lf 15435874371) (lf 101167352037526))) (node (node (lf 11275411590) (lf 5436448843) (lf 3547567) (lf 11275411590)) (node (lf 120409073868939) (lf 16711885015) (lf 3441021) (lf 120409073868939)) (node (lf 1417261) (lf 136904835915977) (lf 16644333688) (lf 1417261)) (node (lf 103366643826858) (lf 139104933028083) (lf 131955757547606) (lf 103366643826858))) (node (node (lf 24740957888523) (lf 7583965257) (lf 3490135) (lf 24740957888523)) (node (lf 1400995) (lf 120410617757850) (lf 16107044880) (lf 1400995)) (node (lf 792729753094504590) (lf 15772246187) (lf 1523894) (lf 792729753094504590)) (node (lf 811075) (lf 136905641238713) (lf 16108003440) (lf 811075))) (node (node (lf 14161207443) (lf 8043744303020015894674) (lf 3309929) (lf 14161207443)) (node (lf 100616656707719) (lf 1777873) (lf 286748) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 1925351) (lf 14631256154) (lf 8929043885775664726162)) (node (lf 6912925767) (lf 139104597409980) (lf 138554572243056) (lf 6912925767))))) (node (node (node (node (lf 548875) (lf 1035945575462789314) (lf 3260675) (lf 548875)) (node (lf 15944596496403) (lf 14564368595) (lf 3457387) (lf 15944596496403)) (node (lf 8486285992611741450374) (lf 133606435250403) (lf 548892) (lf 8486285992611741450374)) (node (lf 16443154611) (lf 62129722695761) (lf 16107651184) (lf 16443154611))) (node (node (lf 11208302727) (lf 6107537483) (lf 3162411) (lf 11208302727)) (node (lf 48929945346057) (lf 118761685926086) (lf 3539315) (lf 48929945346057)) (node (lf 1342096881098178570) (lf 15638257863) (lf 1597603) (lf 1342096881098178570)) (node (lf 8120639513) (lf 134706483585203) (lf 16107724912) (lf 8120639513))) (node (node (lf 2885804043) (lf 14027432139) (lf 3440973) (lf 2885804043)) (node (lf 1269911) (lf 1794139) (lf 1335312) (lf 1269911)) (node (lf 12685025453) (lf 9150666052579048063176) (lf 1597614) (lf 12685025453)) (node (lf 4094074909) (lf 139104933028053) (lf 15369715802) (lf 4094074909))) (node (node (lf 1140973579) (lf 1728595) (lf 3473755) (lf 1140973579)) (node (lf 1417385) (lf 51133398229021) (lf 1490968) (lf 1417385)) (node (lf 1466419) (lf 59930564993069) (lf 1491045) (lf 1466419)) (node (lf 598083) (lf 136904768684216) (lf 128658296356966) (lf 598083)))) (node (node (node (lf 1204359) (lf 1646665) (lf 3482023) (lf 1204359)) (node (lf 1237015) (lf 16443449557) (lf 3375473) (lf 1237015)) (node (lf 7046766631) (lf 827491) (lf 827420) (lf 7046766631)) (node (lf 16443220149) (lf 1657386792259289136) (lf 14362001475) (lf 16443220149))) (node (node (lf 13355835527) (lf 129207314784459) (lf 3277107) (lf 13355835527)) (node (lf 50029725442067) (lf 1777753) (lf 3449251) (lf 50029725442067)) (node (lf 129205167038635) (lf 15503777959) (lf 1335397) (lf 129205167038635)) (node (lf 136351858475188) (lf 134156727763122) (lf 16912449603) (lf 136351858475188))) (node (node (lf 11476787339) (lf 15906611405) (lf 3457359) (lf 11476787339)) (node (lf 10335993998) (lf 1558295504352788506) (lf 548880) (lf 10335993998)) (node (lf 8707709976289488486540) (lf 1630362445917274154) (lf 1876142) (lf 8707709976289488486540)) (node (lf 103916332548268) (lf 9298262528114529304756) (lf 133055537627226) (lf 103916332548268))) (node (node (lf 11745222791) (lf 133605092925651) (lf 3514795) (lf 11745222791)) (node (lf 1876141) (lf 16980353243) (lf 14362001432) (lf 1876141)) (node (lf 133602945179827) (lf 139104127639725) (lf 16107618416) (lf 133602945179827)) (node (lf 1679561) (lf 1711436585662906428) (lf 138553901154406) (lf 1679561)))) (node (node (node (lf 1335435) (lf 15638012103) (lf 3522833) (lf 1335435)) (node (lf 14429642899) (lf 48934106587159) (lf 3482023) (lf 14429642899)) (node (lf 15637749927) (lf 1908965) (lf 16107044892) (lf 15637749927)) (node (lf 100617327796375) (lf 132506789224625) (lf 827459) (lf 100617327796375))) (node (node (lf 7305658333200028598407) (lf 981896882577490058) (lf 3440961) (lf 7305658333200028598407)) (node (lf 14698111115) (lf 14564384981) (lf 3375485) (lf 14698111115)) (node (lf 8633913991695816810658) (lf 62129454243881) (lf 15704809578) (lf 8633913991695816810658)) (node (lf 103916399648923) (lf 66528306159669) (lf 15369683030) (lf 103916399648923))) (node (node (lf 13624500363) (lf 183623811121166) (lf 3408215) (lf 13624500363)) (node (lf 417827) (lf 990912328639266970) (lf 1875984) (lf 417827)) (node (lf 11745452199) (lf 15906726059) (lf 16241770610) (lf 11745452199)) (node (lf 581699) (lf 1693419988130267192) (lf 15436914790) (lf 581699))) (node (node (lf 3422773267) (lf 133605092909203) (lf 3424615) (lf 3422773267)) (node (lf 1324080283297005574) (lf 1135028616763703500) (lf 15704342552) (lf 1324080283297005574)) (node (lf 133602945163411) (lf 1974507) (lf 1523779) (lf 133602945163411)) (node (lf 1876181) (lf 139104664395965) (lf 138554169589866) (lf 1876181)))) (node (node (node (lf 873787397950750854) (lf 15638143177) (lf 3195173) (lf 873787397950750854)) (node (lf 14429905047) (lf 1540278906820018198) (lf 3391859) (lf 14429905047)) (node (lf 12416524425) (lf 1612345848116297798) (lf 1491107) (lf 12416524425)) (node (lf 100617260679318) (lf 1666395641519816754) (lf 15436636262) (lf 100617260679318))) (node (node (lf 13422895238) (lf 6241755211) (lf 3178821) (lf 13422895238)) (node (lf 981886983751221386) (lf 136903762043081) (lf 3473789) (lf 981886983751221386)) (node (lf 7315234859) (lf 136904835915945) (lf 16912769148) (lf 7315234859)) (node (lf 103366643826842) (lf 136905641320661) (lf 133055269191766) (lf 103366643826842))) (node (node (lf 24740957921293) (lf 7583965201) (lf 3539287) (lf 24740957921293)) (node (lf 1466531) (lf 1810525) (lf 16241278992) (lf 1466531)) (node (lf 1450033) (lf 1062978719843958954) (lf 1491011) (lf 1450033)) (node (lf 1630403) (lf 136905641107641) (lf 16241279077) (lf 1630403))) (node (node (lf 12013756563) (lf 8929188018558074372242) (lf 3342697) (lf 12013756563)) (node (lf 127005875314855) (lf 14765719760) (lf 1335324) (lf 127005875314855)) (node (lf 8929061900174174208146) (lf 1925295) (lf 1523813) (lf 8929061900174174208146)) (node (lf 127008023060679) (lf 139104597278908) (lf 136355683172466) (lf 127008023060679))))) (node (node (node (node (lf 548883) (lf 963880284776317062) (lf 3293443) (lf 548883)) (node (lf 29139004497941) (lf 14832804051) (lf 3506539) (lf 29139004497941)) (node (lf 8486322021408760414342) (lf 8634112179769926238370) (lf 1597468) (lf 8486322021408760414342)) (node (lf 12685090997) (lf 1657386792527921232) (lf 16241868914) (lf 12685090997))) (node (node (lf 13355786375) (lf 7181393995) (lf 3309867) (lf 13355786375)) (node (lf 10330573028832560988180) (lf 118761685926038) (lf 3277173) (lf 10330573028832560988180)) (node (lf 102816082665643) (lf 15638257831) (lf 14362632278) (lf 102816082665643)) (node (lf 136901614297269) (lf 133605898215603) (lf 16241942642) (lf 136901614297269))) (node (node (lf 2885902347) (lf 14832738507) (lf 3359055) (lf 2885902347)) (node (lf 1269903) (lf 1558296054712647754) (lf 1425424) (lf 1269903)) (node (lf 15906250925) (lf 8855486620552901755048) (lf 14362722390) (lf 15906250925)) (node (lf 8389107741) (lf 139104933028021) (lf 126458467762266) (lf 8389107741))) (node (node (lf 1140973575) (lf 63228026216531) (lf 3490139) (lf 1140973575)) (node (lf 1482921) (lf 68725718605853) (lf 1523736) (lf 1482921)) (node (lf 1378130076700524562) (lf 139104396091627) (lf 1876150) (lf 1378130076700524562)) (node (lf 11953940565911115726914) (lf 2072701) (lf 131956831289446) (lf 11953940565911115726914)))) (node (node (node (lf 1335431) (lf 7047028745) (lf 3547567) (lf 1335431)) (node (lf 47830433718291) (lf 14564368533) (lf 3408241) (lf 47830433718291)) (node (lf 7046897705) (lf 860261) (lf 1875996) (lf 7046897705)) (node (lf 101717107957927) (lf 16175177937) (lf 14362894422) (lf 101717107957927))) (node (node (lf 11208417415) (lf 120410282221707) (lf 3350935) (lf 11208417415)) (node (lf 12550627475) (lf 66526426882121) (lf 3506553) (lf 12550627475)) (node (lf 102816082649227) (lf 1044962122311188646) (lf 15435874339) (lf 102816082649227)) (node (lf 136351858475176) (lf 133605831098546) (lf 16913031292) (lf 136351858475176))) (node (node (lf 13624270987) (lf 8707854109071898132620) (lf 3490127) (lf 13624270987)) (node (lf 1335331) (lf 121510733439179) (lf 1597456) (lf 1335331)) (node (lf 11879702695) (lf 1630361895557480490) (lf 15436464230) (lf 11879702695)) (node (lf 138551150149804) (lf 9298276040562678857908) (lf 136354072559706) (lf 138551150149804))) (node (node (lf 95667109314694) (lf 133605361361107) (lf 3162467) (lf 95667109314694)) (node (lf 1876149) (lf 139103053766861) (lf 14630469656) (lf 1876149)) (node (lf 133603213615283) (lf 139104396091565) (lf 16241836146) (lf 133603213615283)) (node (lf 1745097) (lf 1711436585126035516) (lf 131957099724906) (lf 1745097)))) (node (node (node (lf 1597579) (lf 14564335817) (lf 3522841) (lf 1597579)) (node (lf 118209782145171) (lf 1540279456911474758) (lf 3506545) (lf 118209782145171)) (node (lf 12416589993) (lf 1941733) (lf 16241279004) (lf 12416589993)) (node (lf 101167352135846) (lf 1085497268139327664) (lf 1597541) (lf 101167352135846))) (node (node (lf 13745036271623) (lf 1053954476615417994) (lf 3506497) (lf 13745036271623)) (node (lf 14698373275) (lf 136903762043093) (lf 3391869) (lf 14698373275)) (node (lf 8633859947400709554314) (lf 108807751488355205353373736) (lf 16107462768) (lf 8633859947400709554314)) (node (lf 102816351084699) (lf 68727329415221) (lf 126458199326806) (lf 102816351084699))) (node (node (lf 7453250302387237781643) (lf 183623408467982) (lf 3424599) (lf 7453250302387237781643)) (node (lf 811043) (lf 120960977617050) (lf 15435874320) (lf 811043)) (node (lf 11745452175) (lf 15772442827) (lf 16644423800) (lf 11745452175)) (node (lf 614467) (lf 1693419988130136120) (lf 15704342629) (lf 614467))) (node (node (lf 10403111059) (lf 133605361344659) (lf 3457383) (lf 10403111059)) (node (lf 100617059377319) (lf 1810649) (lf 16107044888) (lf 100617059377319)) (node (lf 133603213598867) (lf 1974503) (lf 1597626) (lf 133603213598867)) (node (lf 1026937276964864194) (lf 139104127525053) (lf 133057014022256) (lf 1026937276964864194)))) (node (node (node (lf 1105927) (lf 14564270217) (lf 3211559) (lf 1105927)) (node (lf 118209782145159) (lf 119311441748167) (lf 3424627) (lf 118209782145159)) (node (lf 15637881001) (lf 1612345848116297766) (lf 1523875) (lf 15637881001)) (node (lf 1515577) (lf 1666395641519685682) (lf 15704342595) (lf 1515577))) (node (node (lf 13423149193) (lf 6241787981) (lf 3195205) (lf 13423149193)) (node (lf 51129237069837) (lf 16711885013) (lf 3539325) (lf 51129237069837)) (node (lf 11879686315) (lf 136905372803273) (lf 1491118) (lf 11879686315)) (node (lf 103366643761306) (lf 136905641320629) (lf 136353804124246) (lf 103366643761306))) (node (node (lf 11543879818) (lf 16174948557) (lf 3359067) (lf 11543879818)) (node (lf 1859747) (lf 68725718605909) (lf 229400) (lf 1859747)) (node (lf 3288670225) (lf 1941613) (lf 1597622) (lf 3288670225)) (node (lf 1663171) (lf 136905574121688) (lf 16242221170) (lf 1663171))) (node (node (lf 14161240211) (lf 8929206032956583854226) (lf 3359083) (lf 14161240211)) (node (lf 100617059360903) (lf 1859683) (lf 1425436) (lf 100617059360903)) (node (lf 7852171315) (lf 1892527) (lf 1876154) (lf 7852171315)) (node (lf 118210990497927) (lf 139104060407996) (lf 138554706460786) (lf 118210990497927))))) (node (node (node (node (lf 9518817198302440800262) (lf 1035937878814244998) (lf 3416479) (lf 9518817198302440800262)) (node (lf 46731190542357) (lf 16443416787) (lf 3539307) (lf 46731190542357)) (node (lf 1384489) (lf 8929260084949279064226) (lf 14362001436) (lf 1384489)) (node (lf 12416622741) (lf 1657386792527921200) (lf 16644522104) (lf 12416622741))) (node (node (lf 10134610055) (lf 6107521035) (lf 3162419) (lf 10134610055)) (node (lf 10330573028832560988168) (lf 118761685827734) (lf 3375481) (lf 10330573028832560988168)) (node (lf 96218878664843) (lf 15504007367) (lf 14630469667) (lf 96218878664843)) (node (lf 136901614297257) (lf 134156727894226) (lf 16643981379) (lf 136901614297257))) (node (node (lf 10403029131) (lf 15906480331) (lf 3408207) (lf 10403029131)) (node (lf 1237135) (lf 1558296054712647706) (lf 1490960) (lf 1237135)) (node (lf 12684992653) (lf 1925227) (lf 14631157850) (lf 12684992653)) (node (lf 139100906021045) (lf 9298276040563618513076) (lf 128657491050586) (lf 139100906021045))) (node (node (lf 1215980696489771014) (lf 63228026183699) (lf 3539291) (lf 1215980696489771014)) (node (lf 1876137) (lf 14832853205) (lf 548888) (lf 1876137)) (node (lf 102816619602099) (lf 132507057873101) (lf 15436529766) (lf 102816619602099)) (node (lf 1646787) (lf 1711436585663037532) (lf 133056342933606) (lf 1646787)))) (node (node (node (lf 1597575) (lf 14027399367) (lf 3383707) (lf 1597575)) (node (lf 47830433718279) (lf 16443482325) (lf 3441009) (lf 47830433718279)) (node (lf 7046766601) (lf 958565) (lf 15435874332) (lf 7046766601)) (node (lf 101717107957911) (lf 16175145169) (lf 14630469699) (lf 101717107957911))) (node (node (lf 13355901063) (lf 129207314768011) (lf 3375425) (lf 13355901063)) (node (lf 14698111123) (lf 48934106505241) (lf 3187075) (lf 14698111123)) (node (lf 129205167055019) (lf 1908841) (lf 15436374118) (lf 129205167055019)) (node (lf 136351858458792) (lf 2007157) (lf 119861129461846) (lf 136351858458792))) (node (node (lf 11476885643) (lf 183623811153990) (lf 3539279) (lf 11476885643)) (node (lf 319523) (lf 121510733439131) (lf 14362001424) (lf 319523)) (node (lf 11879702671) (lf 15906726115) (lf 15704899690) (lf 11879702671)) (node (lf 175925887434800) (lf 2039929) (lf 138553095848026) (lf 175925887434800))) (node (node (lf 10035389090457605734408) (lf 133605361377491) (lf 3359079) (lf 10035389090457605734408)) (node (lf 1026919682631073954) (lf 16980353237) (lf 1875992) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 139104127393965) (lf 16644489336) (lf 102816619585683)) (node (lf 1876169) (lf 139104664527069) (lf 133056611369066) (lf 1876169)))) (node (node (node (lf 1335443) (lf 15638077641) (lf 3522845) (lf 1335443)) (node (lf 12282159239) (lf 1540279456911474710) (lf 3539313) (lf 12282159239)) (node (lf 11879653513) (lf 2007269) (lf 1425443) (lf 11879653513)) (node (lf 101167352135830) (lf 1990771) (lf 1876163) (lf 101167352135830))) (node (node (lf 40133852274697) (lf 1053962173196812426) (lf 3522881) (lf 40133852274697)) (node (lf 120409073868947) (lf 14564384969) (lf 3416479) (lf 120409073868947)) (node (lf 8633913990596238000266) (lf 136905372803303) (lf 16241680498) (lf 8633913990596238000266)) (node (lf 846779546229620890) (lf 112434676557187076642734132) (lf 128657222615126) (lf 846779546229620890))) (node (node (lf 15944059559947) (lf 1712209) (lf 3473751) (lf 15944059559947)) (node (lf 1368227) (lf 120960977551514) (lf 15704342544) (lf 1368227)) (node (lf 11745419407) (lf 15772442795) (lf 16912859260) (lf 11745419407)) (node (lf 680003) (lf 1693419987324829752) (lf 15705350250) (lf 680003))) (node (node (lf 12013723795) (lf 8929206034056162730178) (lf 3506535) (lf 12013723795)) (node (lf 96218610196615) (lf 1810641) (lf 16241279000) (lf 96218610196615)) (node (lf 6863008549520194945170) (lf 1974447) (lf 14362820694) (lf 6863008549520194945170)) (node (lf 1630279) (lf 139104597410012) (lf 136355548954736) (lf 1630279)))) (node (node (node (lf 1543626759) (lf 8560262142083443769480) (lf 3309863) (lf 1543626759)) (node (lf 963870385950048390) (lf 119311441748119) (lf 3473779) (lf 963870385950048390)) (node (lf 8560118009301034123400) (lf 1612345848116068390) (lf 1597475) (lf 8560118009301034123400)) (node (lf 3825639449) (lf 1666395090623021106) (lf 15705071722) (lf 3825639449))) (node (node (lf 1138699) (lf 7315529805) (lf 3260741) (lf 1138699)) (node (lf 10478164998020038606868) (lf 16711885001) (lf 3383707) (lf 10478164998020038606868)) (node (lf 12684992683) (lf 136905372803241) (lf 1523886) (lf 12684992683)) (node (lf 102816283967642) (lf 139104664576213) (lf 138552827412566) (lf 102816283967642))) (node (node (lf 13691363466) (lf 16174948553) (lf 3391835) (lf 13691363466)) (node (lf 10773348927599370633250) (lf 51133398294557) (lf 1335320) (lf 10773348927599370633250)) (node (lf 7583703057) (lf 68727060930667) (lf 14362787926) (lf 7583703057)) (node (lf 1728707) (lf 136905574121656) (lf 16644874360) (lf 1728707))) (node (node (lf 14161436819) (lf 1744981) (lf 3391851) (lf 14161436819)) (node (lf 127005875364007) (lf 63229100089443) (lf 1490972) (lf 127005875364007)) (node (lf 12416622771) (lf 131957100691630) (lf 15436562534) (lf 12416622771)) (node (lf 127007083520135) (lf 3162371) (lf 127007083520135) (lf 127007083520135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6a2ffc15f0989 0x11ba300c1d303b2 0x103421b4603897e 0x10de25584a8881b) (w 0x12ac24746058866 0xcc41e8448f8952 0x181e30184a687a3 0x182619883d10636)) (q (w 0xc84305c40b08e9 0x183e25f848a8c1b 0x184606d81750035 0x32a213c4af084d) (w 0x6241e646138136 0x11be307846e8c2b 0xfe230bc17f02ed 0x6a30cc13f0282))) (q (q (w 0x6a30dc58d0a4a 0x14f42ae851b00d2 0x112e249844a8c3b 0x1172226c46b0899) (w 0x14a400d461f897e 0x187c25945298b22 0x14ec2d6801a8c43 0x15d428e801a8a77)) (q (w 0xbc417781f48a3b 0xc5c0e583f88b5b 0x188e07580ed062a 0x18960ee81df05a1) (w 0x189e18a831707ed 0x114222ac4ab08a9 0x146c00d4629897e 0x1154224451b8aba)))) (q (q (q (w 0x18b625b84b48c57 0x14962d9852501dd 0x16ce18a831707f1 0xea2317c3b907c1) (w 0x12c0df4631862e 0x18d605a80ca8c67 0x18de06b80db0335 0x2d405880ad0a51)) (q (w 0x18ee03480ca8c73 0x77c154463d8162 0xee41d4463f83b6 0x190e25f84448c83) (w 0x114c22fc4b708bd 0xf72323c2c70c8b 0x182c22b46498772 0x193625584488c97))) (q (q (w 0x193e2f382650b89 0x194627e81c50aad 0x6a329c331063d 0x6a32ac5190a86) (w 0xe9a31bc63f0c6e 0x40a32bc311062e 0xc5c1ef465981ae 0x5bc0cb465b8626)) (q (w 0x102e20584908cbb 0x6aa23ec4bf08f9 0x12720d5c1ad01ca 0x12fc24c41ad8956) (w 0x127623e84b28933 0xf5a32fc4990915 0x102425c4661894e 0x6a204c4a907d6))))) (q (q (q (q (w 0x6ea331c0990126 0xffa332c17f030a 0x1c20c83ff895e 0x12dc24d466781be) (w 0x101c23883208cd3 0x126c25b8470880f 0x19ae1cf83210937 0xfa2246c62d0919)) (q (w 0x2d416a466d875e 0x19c604580ca8cdf 0xc1e06e8311060d 0x1112339c33107ad) (w 0xa2c1e4460f8c1e 0xb3e16781bc8ceb 0xf2233bc4930905 0x19e61fe83f70316))) (q (q (w 0x9ea23fc4b708fd 0xa3c1fe44b7850e 0x7740ef82d88cf7 0x19fe2ff85508cfb) (w 0x122a340c35f07d9 0xa3404446838c52 0xe22040c081030e 0x12ac239408986be)) (q (w 0xa3617481f4830f 0x1a1601680310551 0xb52343c28903e9 0xadc0fa4689848a) (w 0x83c0fa468b8566 0x1a3617d82a70486 0x6ba347c2bf03e9 0x6241e5469181c6)))) (q (q (q (w 0xa32349c3dd07c6 0xac41ea428d85ce 0x1a5e0bf81a88d2b 0xf741f0811d0689) (w 0x65c08886588d33 0x6a34ec19b0d37 0xfb226fc4e909be 0x10ea207c40f0966)) (q (w 0xffe0f2800707fe 0x21c0418037006a 0xc1201ac0a5014e 0xf3201bc37d06f6) (w 0x7d2274c3f30316 0xc5c349425f84be 0x5c40cd469f87ba 0x1a8e0b881be8d43))) (q (q (w 0x732352c3b907ed 0xc12353c3f30316 0x84410243058622 0x1aa614783a6840b) (w 0x1aae1a082bb07b9 0x1ab61ee811d07c1 0xeb2344c68905b1 0x5a40cb46af82e2)) (q (w 0x88c11383fe8d63 0x1ace15c82a487ff 0xb5416880510469 0x60c1d183c880a3) (w 0x1ade05a81ba8d6b 0x103e162840f08b9 0x1a3a22ec35f0691 0x97412f468f857a)))))) (q (q (q (q (q (w 0x120c249846284bf 0x1ae61a682c50907 0x1aee0c1818b0371 0x1a8a35ec1710751) (w 0xe441ee46bf8262 0xe14237831a8723 0x116623584588d83 0xdcc361c26105f5)) (q (w 0x1b1e17284fc8d8b 0x7c4145828f0d89 0x1b2e10382a28d93 0x1b36151802f0549) (w 0x1382367c34f0759 0x6e429f46d18562 0x1b3436546d38382 0x1b560d383e28d97))) (q (q (w 0xbea36bc2b90d31 0x5c429f46d98572 0xb432c46db8a7a 0x1b7e0ca81970dbb) (w 0x1b72367c6db0d9d 0x1b760ca819701ca 0x81a370c2870d31 0x7e414a46e38062)) (q (w 0x92c12482fa8dcb 0x9ac15c81f50dcf 0x1f4351853e8dd3 0x150c16182790a7a) (w 0xea4369866c8dd7 0x12cc29e853f02e2 0xaac14a8451097e 0x92c124855705f6)))) (q (q (q (w 0x1514131835d06d2 0x1b82228c353069e 0x1142336c1f50d1e 0x1ba4336854503f2) (w 0x15342a585430d9e 0xa141c882fa88a3 0xd9c0fa868f050e 0x1b3c2a1854b08a2)) (q (w 0xf3435d853e86cf 0x1b6c1d443918a96 0xe460f8839108a3 0x1b4e1b4834f06a6) (w 0x26c0cd86e3054d 0x150c29e853f02e2 0x11b4257843a8dc7 0xd9c369443b83ca))) (q (q (w 0xa0c14282fa88db 0x11b42a5854303ea 0xab421d46d38d9e 0x1b0414a82230602) (w 0x115c22281f9049e 0x12442458493097e 0x15143698257070a 0x9fc136826b0a8e)) (q (w 0x1544198846d03ea 0x152c2a485170a82 0xd741a383970a86 0xd9c2aa86cf04c6) (w 0xc6a13fc3730a9a 0x1e40cb42ad8662 0xef40b583a88603 0x9fe1bc827e868f))))) (q (q (q (q (w 0xf721b3c33707b9 0xae43654385850e 0x65a222c5430877 0xba4168446d87b6) (w 0x1a92248c5470456 0xd1225fc55705e2 0x1b4e1f186cf8226 0x1a8425a80f1080d)) (q (w 0x6fc1d780c307d6 0xbf41ab83ab0ca2 0xf9429f86af02e2 0x7e429e86c70a9a) (w 0x12442a684450a8a 0x12fc2a5854303ea 0x9fc2a5854303ea 0x110622081e4880f))) (q (q (w 0xf32222c1a309c1 0x12461d383ad0306 0x40a25ac09b0a79 0x65c0ca80e5012e) (w 0x5c41d58615079a 0xf9428c853d0a7e 0x14fa081c54b080e 0xaa410380310d42)) (q (w 0x12fe2a1853d0136 0x14f417e86af0a7d 0x155436885550c12 0xfdc0fc83af0a8a) (w 0x155c25f85450b5a 0x150c2a6827f0206 0x40e2a884070a96 0xc6c190810b0669)))) (q (q (q (w 0x40e1b98102880f 0xb62232c46b08c9 0x7c4130446b8172 0x40e3648102897f) (w 0x40c304c6db0755 0x1b2617783f68207 0x1ba62a682ad0aa1 0x11ca376c0b50a7d)) (q (w 0x16b41fb44738c9a 0x1bbe0fc824e8c9b 0x1b12081c3790205 0x40c0f88283050a) (w 0x1f40df853e8de3 0x1b8a379c54304f2 0x7d417486f305ea 0xd5c2a585430de2))) (q (q (w 0x6fa37ac103074a 0x17237bc53f0162 0x14fc12681b9028e 0xd5c1aa83a505f2) (w 0x7d4371810304fe 0x150c37886f30dea 0x40c1d283570a96 0x40c1ab83a50dee)) (q (w 0x115c3688294874b 0x7e437484750926 0x98c1d2826f0a8a 0xdcc08182fd0a9a) (w 0x11d63758546874b 0x124e17486ed05ad 0x1b5c336828308ea 0xd5c1d285550d32))))))) (q (q (q (q (q (q (w 0x150c2a583a106aa 0x32a1aac3730206 0x4403c807d00da 0x150c37882790016) (w 0xf941c843a18206 0xb2c05481be8723 0x12a425584610a7e 0x19341d783a307a2)) (q (w 0x155415583910aae 0x91412186d905f6 0x98c13f835b0442 0xd541b985510a9a) (w 0xe8413581f50a8e 0x90e2a585430206 0xfaa1aac6e30741 0xd521c8c4b30ca2))) (q (q (w 0xc40cd435585ea 0x6c33182a70a7a 0x150c28c853f0262 0x4ac098805c874b) (w 0xd6417c853f049a 0x90c1aa86db074a 0xe84135827303ea 0x40c13f85430a96)) (q (w 0x7d411584928487 0x150c2a5824304da 0x78418341038206 0x9ae06e83048487) (w 0x9e20bdc0db02f5 0xc5c1e4426d83be 0x9fe18b83ca84f3 0x822182c0dd0611)))) (q (q (q (w 0x76c101420983b6 0x5e606d81788407 0x4ca13ec1df04f9 0x36409b413381b2) (w 0x4d606c8134826f 0x9da119c1dd0465 0x77c13d427783be 0x41606b810484f7)) (q (w 0xf1a103c1db040d 0x36c0bb4307862e 0xc2618b861482ef 0xdc21aac3170799) (w 0x77411a4359862a 0x8c60ee8230846b 0xd0a11bc1dd046d 0xc4c1a243438626))) (q (q (w 0xdc606d8616868b 0x19d21d0c1df096d 0x37401b43a5862e 0x8160ed8204806f) (w 0x13a21e3c3170d69 0xc3419a43c9851e 0xede18783b6866b 0x3ca069c0d302c9)) (q (w 0x34409140f3819e 0x5960ea83fe8247 0x1a1e5c405000d 0x100c00343cd8802) (w 0xffe20c80de800f 0x79206fc41b01bd 0x10fc0f24401887a 0x906221824083cb))))) (q (q (q (q (w 0x1052201c4390825 0x10e420b44058872 0x105625784228827 0xf3220bc4b10851) (w 0x12c406f43cd8962 0x1006258840081bf 0x792003c489000d 0x11a420841e58912)) (q (w 0xf2e23483ca8823 0x108220cc4690881 0x35c00d441b885a 0x37606e801a81af) (w 0x6a066c0cd0035 0x36c00d40d981b2 0x386070801a81b7 0x6a210c5210035))) (q (q (w 0x14bc00d44238a56 0x10b629b801a8853 0x6a21cc5350035 0x14e400d443d89f6) (w 0x1106299801a887f 0x3ba00dc4c30035 0x4c077400d801a 0x5e00b80ee8027)) (q (w 0x9aa077c52301dd 0xc44182444383c2 0xde1888036860b 0xf221e3c287078d) (w 0x78406e43c9862e 0x33628f80cc81bb 0x108a0e8c1d10841 0x165c07744218b2a)))) (q (q (q (w 0x108e2cd842881df 0x10e2214c5a50859 0x141421e442d8b46 0x10f62d4843e8873) (w 0x6a21fc59f0881 0xde4081401b899a 0x110611286ee8207 0x150c13586db0759)) (q (w 0x114223ac10308d3 0x40c1358475050e 0x12262a1854b03ea 0x1102249c45f088d) (w 0xac10344a984ae 0x12be03f83a88957 0x40c2a1826b08a1 0x4c00680da88a3))) (q (q (w 0xe9c257826c8963 0x97612e837e895f 0x3a425bc04f0269 0xf241aa81bb0372) (w 0x1e434e44c38b5a 0x4fc0e644cd8016 0x2a435181bb09d3 0xb1c30f839089f7)) (q (w 0x130c2ab83bd09f6 0x14f417d82db0b5a 0x151c2a585430a7e 0x9741d18263075e) (w 0x1224228847503e2 0x4440d743918206 0xa7c0cb819b0312 0x4d2261c53d0582)))))) (q (q (q (q (q (w 0x6fc0dd84fb827e 0x147e008807d0a33 0x130c15c826d0a7e 0x12240f881030722) (w 0xe4622884750746 0x2d4228c22d05ad 0x65c016865508eb 0x14f416083db032a)) (q (w 0xea412e82fb0a7e 0x40c2a1826b0db6 0x9bc24482e903e2 0x40c234839104ea) (w 0x6ec11684fa84bb 0x1b6c29f82d7037e 0x12a42a7426b8dda 0x11a631582548723))) (q (q (w 0xeb2244c2850d51 0x9b2261c3a9050e 0x191416544fb8a3e 0xa1414786088a43) (w 0xeac14586c28a47 0x7d429183750db6 0x14ae2a1825d0a96 0x974297c37504c1)) (q (w 0x148c295828305f6 0x148e2a1854b03ea 0x14ae1fd814906b1 0x24406e45338d92) (w 0x102c1c44535812e 0x13142ff84bb04b6 0x1b1c1f2865107da 0x9741ba855106be)))) (q (q (q (w 0x9b225dc1030a9e 0x12341f4453780f2 0x3432a43e98712 0xeaa29cc013002e) (w 0x18140e7459584c6 0x7042ff81a307aa 0x19341fe82b1075e 0x150c17d824909c2)) (q (w 0x154429182f10a96 0x1554160825d06ea 0x1816291854503e2 0x14fc36d84fb0755) (w 0x7c408186050772 0x96c1c444fb8a46 0x155c16184fa8c0b 0xdbc25b44fb8976))) (q (q (w 0xbc41fe81bb0372 0x65c07d81ae8c13 0x18240e3809b0d42 0x40c29e853f0db6) (w 0x26c153425d84ba 0x155c12e85228c13 0x1b6212ec4fb0976 0x13ec12e86a50492)) (q (w 0x148c25d855705e2 0x976112854e8493 0x12ee0b98091032d 0x151c174810304d5) (w 0x1512081c5230492 0x6b422442498d96 0x13ee24982c484d7 0x1b2c2a283730721))))) (q (q (q (q (w 0xf4a1c8c54d0a86 0xfac25c8437088a 0x154c1d882db0ca2 0x7d417785570206) (w 0x154419885430a96 0xdcc2a744458a9a 0x922291c39905fe 0x12cc24c852304ca)) (q (w 0xec4142865107d6 0x155c2a681030aa6 0xb6c173854705de 0x7d41448555088a) (w 0xb12124c5430a96 0xd7c11283e70c42 0xa92222c3790a9e 0x11141328545096a))) (q (q (w 0x155416d85570762 0xa242a881030aa6 0xbbc1738547050a 0x9242a1854b03ea) (w 0x1a62124c24906ea 0x152c0fa828f0512 0x1252222c2490a86 0x103a24ac2c508ca)) (q (w 0x153c291c35f044a 0xa8a30ac65106f2 0x185230bc5450646 0xf7430b855704ca) (w 0xbbc14482db088a 0xb9c2a3828f050a 0x154c2a1854b03ea 0x11162a882490206)))) (q (q (q (w 0xc6c162846508ed 0xbfc30ac22503f2 0x185e13283730a9e 0xcbc30b843b0a89) (w 0xb6c081855307ba 0x15341738547050a 0xa3c144844506ce 0x9242a1854b03ea)) (q (w 0xb9e22582548493 0x12f41b3c40d039d 0x12f612486c2888b 0x185e04b80910ca9) (w 0xb940e2840907a9 0x19cc2a643d58762 0xd642198379086e 0xfdc0e08149039e))) (q (q (w 0x17fc1ea855707f6 0x13842a884fd0346 0x7d425e82ab0516 0x155412485430a96) (w 0xe62204c1030aa6 0xf5427e44338cd2 0x138415881a30c9b 0x12a431582948cc7)) (q (w 0xdd42a7854d03f2 0x138415882fb06e6 0x7dc30444a984ca 0xe6424f844b049e) (w 0xa1c1fb85570762 0x1b2c11282ff04c6 0xdd41c6854f0a9a 0x154c2a1853d06e6)))))))) (q (q (q (q (q (q (q (w 0xe3617d82570206 0x1512336c3750d95 0x152c0fa84a9071a 0x40c2a982490a86) (w 0xd2433b8456871b 0x8940fc82ff052a 0xdd42a684a984ca 0xfdc1ae83650a9e)) (q (w 0x154c12486630aae 0x151414582ab0206 0x152c0fa838d0566 0xe362aa84090a86) (w 0x102614186ed05a9 0x150c2a581f5097a 0x12f61c685470492 0xb5a331c2690d95))) (q (q (w 0x93c1108675816a 0x98c14a84570896 0x151415881f90cde 0x14fc12b84e10cc6) (w 0xdd42a6854305f6 0x152c0fa84bd0812 0x151c2aa82490a86 0x924362438d871a)) (q (w 0x150c2a581f5057a 0x9942194409871a 0x10ec1c88545088e 0xf7417f83af050e) (w 0x9841ba838f0a9a 0xaf4081855305f6 0x9242a1854b03ea 0x10242a78547071a)))) (q (q (q (w 0x1441c783848723 0xaf417d86c504c2 0x7d41c682490722 0xfda124c5430a96) (w 0xe461e1838d8a56 0x9e2204c07f0999 0x6b423044338316 0x133601582a8897b)) (q (w 0x10ce1fb843307f9 0x113a295c54b0a71 0x1e413e4539881a 0xea2331c2a70546) (w 0x8ec12743c18782 0x91c11a423b847a 0x7ec151423d809a 0x6fc0e481348d53))) (q (q (w 0xd5418486dc8d6b 0x1b1e0c081788d8b 0x9ea364c1bf037a 0x147a368c2d700fa) (w 0x7ec331451f80fe 0x7b417946d783da 0x8d416b46dd83d6 0x9ec008807d0dc7)) (q (w 0x5c40ca46e980a2 0x1bb60e4852a8dd7 0xa9a377c3af07bd 0x5fc0bd46f183fa) (w 0x7d2379c19b0332 0x1a4a15ac2bb056a 0x1b4416846f5851e 0xf140d283de8da3))))) (q (q (q (q (w 0xdac0e483fc8def 0x6f403d81788df3 0xde412141798372 0x7b410b86928df7) (w 0xffc20a81228d27 0x1bf60b7819a882b 0x1b5237fc18b04fd 0x7c412447018676)) (q (w 0x95c17d470383da 0x1c1e01782048e0b 0xea2372c2650dc9 0x4ac0dc446d88da) (w 0x5241fd470982e2 0x92c12382d08e17 0xbb617686a48e1b 0x1c36137870d0569))) (q (q (w 0xbb2387c1710375 0xfe2176c2b50e1a 0x614376470d86da 0x1b7e0b886de8ddb) (w 0x18261ee82130c11 0x1c460f683c30d31 0xe641cf817d076d 0xe461c881f4876f)) (q (w 0x10ce0fa83690865 0x1c4e13980950549 0x34a1ddc3bb074d 0xa0c13e442b8856) (w 0x1c5e22c84a08e2b 0xd6238cc3af0739 0x99414b471b83e2 0x1c7e13282948e3b)))) (q (q (q (w 0x1c8616286450535 0xf82219c5ad0865 0x13ec2204723878a 0x11342424725844a) (w 0x1ca60a283f88e4f 0x5ea395c28b04fd 0x1cb60ca81990122 0x1cbe016807901ad)) (q (w 0x15ba398c12d0379 0x4bc0df47338346 0x1cde1b3844e8e6b 0x15c239cc04f01b1) (w 0x894164473b838a 0x1cfe09881be8e7b 0x6fa3a0c0b505b1 0x146a3a1c1bd0302))) (q (q (w 0x1d162b280170026 0x1cee178873b09fd 0xe9a3a2c00d0e89 0x9b23a3c28b0506) (w 0x6041fd47498506 0x1c7c13286468e97 0x14de14185368c8f 0x19823a6c2250699)) (q (w 0x11a437246618c52 0x1484372446983f2 0x2b428d452184ca 0x15943a2474f8162) (w 0xf5c303831e8e8b 0x1d460d183310c0f 0x6e23a9c14507f9 0xf23aac1bd00f6)))))) (q (q (q (q (q (w 0x1bd41ee47578236 0x1d6624d83988deb 0x1d6e151872f054d 0x73224dc49b0735) (w 0x1d7e0a1875d8302 0xa9a3b0c193037d 0x1dc06d47638e2a 0x1d9e10882068ecb)) (q (w 0x1b223b4c2a9054a 0x196c2ef46c9825a 0x86c10982a68bbf 0xd3423f84708ed7) (w 0x6140d4476d8642 0x1bfa3b7c3e10d5a 0xac3b346ff87e6 0xd0a3b3c2a9054a))) (q (q (w 0x24430d43438ed6 0x1ad40dd4771812e 0x9ec14282d68d6b 0x4404f477388d6) (w 0x25c3b2409f8012 0xff23bac199032a 0x16c333436f86de 0x20c05f405780ae)) (q (w 0xbfc1cd405b8156 0x1dde1dc86bc8ccf 0x6041ad81b102ed 0xda41fb83f9048a) (w 0xb340d8835a82ef 0xb3a166c3f707f2 0x6cc16b42cf87ea 0xd441a982cf07f6)))) (q (q (q (w 0x12bc1ef8371059a 0x77c0fa82b50436 0xea41d3807f02ee 0x177a0bbc7470772) (w 0x5dc07680e70352 0x7241fc4177879e 0x5fc18984b106d6 0xf8435683dd06e2)) (q (w 0xe9c0ef807f02ee 0x94a0bbc3b90752 0x96c1c542b583f2 0x8ac17482d6859b) (w 0x1ab434b83e08457 0x7e412a42cf8752 0x2d40de43518bca 0x14f4357855286a7))) (q (q (w 0x48c1e5842486d3 0x4c006842886e3 0x3428e43cb8bba 0x6fa1fac57d0026) (w 0xdf408245df816a 0x124c128410582b2 0x1a5e00b83f48927 0x1a023a3c0b10379)) (q (w 0x11160e282e5088a 0xc261d484c30611 0x6e23bcc07b0335 0x1834231477b830a) (w 0x1df60e481788c1b 0x8d616c86890469 0xfda16cc67b04f1 0x4ac28f467b8e16))))) (q (q (q (q (w 0x5fc3bd451f837e 0x45408881588e17 0xb6616c83068ef7 0x81a183c2b9035d) (w 0x84403d819b01fe 0x18dc03e82a9054a 0xcac34e477f8136 0xaa403d819b0efe)) (q (w 0xcae04d863700fa 0x1b63b380ff00d9 0x6243bfc0370751 0xbca3c1c3070f03) (w 0x6ba324c6d90c92 0x1dac13e86490f02 0x81c0f581ed041e 0x444008863f054e))) (q (q (w 0x63429f80ff0ed2 0x192619580b30136 0x1924141878304f9 0x2cc008863f0ed2) (w 0x3fc088809b0656 0x1622324c18d0a7e 0x50c0a283f9088a 0x15e41fa85810b06)) (q (w 0x56c3b483a30a02 0xdec0ac837d06ee 0x1bcc0bf853f0ef6 0x13c05986490336) (w 0x67419580110092 0x55c0cd40498136 0x1a431b876700fe 0xdf402486130136)))) (q (q (q (w 0x118c305831e8093 0x126024853e863f 0x6bc07e817f0335 0xdec09b432b8a7e) (w 0x44429f806b02b2 0x4de00480e3022a 0x12409b809b0655 0xcc15d8756826f)) (q (w 0xf6c1d342bb854e 0x9bc05d432b854a 0x1bcc06580370656 0x4dc29f80fd00d6) (w 0x18fc02480090016 0x89412740498136 0x12602485588177 0x4de03580690035))) (q (q (w 0x6a40bf8185036d 0x6c096832b8ef6 0x12404c809b0186 0xc43b1401b826e) (w 0x1b8413e43f58d0a 0xc1c15d82a503fa 0xdf41bb81af09a6 0x66c0bf81b50ef6)) (q (w 0x131c31b80fd0d42 0x6c06580b1016a 0x6fa00dc049026e 0xaee0b7819b02a2) (w 0x131a040c0810549 0x2b404980cb0576 0x32a00dc0490036 0x111604c82bb80d6))))))) (q (q (q (q (q (q (w 0x111406c82710469 0x4bc09680b50cfa 0x24c0aa80ca89a7 0x124096844501b2) (w 0x7dc17384628c93 0x26c31b42e7858a 0x192400c855d0dc3 0x1926024812d088a)) (q (w 0x1d9e05686370e9d 0x96c231844b049d 0x7dc112856b0596 0xa94153837704c6) (w 0x6ac2b485610572 0x124269812f0036 0x134e07e819a8037 0x2a409687670036))) (q (q (w 0x12432481b50186 0xcc10e87568037 0x1ac30e421d854e 0x1a4309832a8c3b) (w 0x1c2c0d4432b8162 0x12400d861d0ef6 0xd141c2827c8c93 0xdf41bb81fd054a)) (q (w 0x5c410e8307035e 0x3f4385877b016a 0x18dc035844509a6 0x6c19586490136) (w 0x3140de43858092 0x2c03686fc8c93 0x1b415c81aa80db 0x32c00d832b054a)))) (q (q (q (w 0xe140498049015a 0x1b403f81be80db 0x12400d8385015a 0xc415c82a68037) (w 0x6bc05880ad0c6e 0x4440c6870b037e 0x6c29e809b0092 0x81c29782fa80db)) (q (w 0xa0c14282a70056 0x1a8413e81ed03e2 0x1240d980cb0dfa 0x6c29e809b0336) (w 0xb5c11e86788657 0x39c0e682eb06f2 0x1a7a11ec1af01c6 0x14ac15381c90646))) (q (q (w 0x1a8411e81a70572 0x14f40cd81b302fe 0x1a7c10984aa847b 0xae429582a70392) (w 0x66c0bf86a1034e 0x91c34543238a7a 0xbac16b86790d1a 0x6bc07180e7039a)) (q (w 0x1a8431f823d0646 0x14f40cd81b302fe 0x6cc065832b04d2 0x14f4024809b0336) (w 0x190c12a423d8036 0x151c0e78225085e 0xdd41bc867f0a9e 0x18dc026846b040e))))) (q (q (q (q (w 0xaa40fb82110056 0x32c030823d054a 0x1bf40ce81c10366 0x14f404d819b0092) (w 0x1b4324823d8036 0x1c0c13e42478092 0x26c35086fd016a 0x19342a942698a7a)) (q (w 0xfec2aa85570a8e 0x10ec15582f5074a 0x7f41008269054a 0x2c405a8637043a) (w 0x18fc0ce82470c26 0x5fc02486fd0d42 0x6c29e809b0336 0x18da036c06d047a))) (q (q (w 0x66a100c04b0056 0x2c40da86370d0a 0x26c15482010c26 0x2b40b78080843b) (w 0x14aa040c09b043a 0x14f40b7851f0cca 0x26c05686fd0222 0x6c29e806d0102)) (q (w 0x8ac345421d8092 0xc1c07180e7026a 0x1a840cd827d02fe 0x18dc15380290506) (w 0x18fc065804b0402 0x14f403680810136 0x80610e80490036 0x62409a83570751)))) (q (q (q (w 0x110a115c1af01d2 0x694236852b0256 0xa9c141827d0456 0x66c08081110062) (w 0x2c405a81b50c6e 0x1b4040821d0402 0x6c024853d0136 0x12627d82548037)) (q (w 0x159a036c3b907f1 0x92c1ac408185fe 0x8761d785948403 0x8061fc820107f5) (w 0xf7c1f0821b0d9d 0xa2c0f686d28457 0xe1a11ec22b04fe 0xcf41ca42478662))) (q (q (w 0x9a63ac831a8497 0x1c82145c42707fd 0xac4272432384ca 0xac4271432b8b0e) (w 0xac421e43858ade 0x3f4019438789be 0x1dd21ffc06b012e 0x1fc0bd442781ae)) (q (w 0x11b60c183a308d7 0x12fa255c35f07d1 0x60c0ca44bf83da 0x147e31b861a89f7) (w 0xb4e174822d05a5 0xe7a297c207054d 0x1656132871d0e2e 0x184c05880ad0a3d)))))) (q (q (q (q (q (w 0x24432e46498136 0xbfc30682ca8c9b 0xdec2cf460d844a 0x108c13281f90c1a) (w 0x1d3c35780ff0b4a 0x35c06e861b03be 0x2c431c80ad0ece 0x32c32ec0f10152)) (q (w 0x6f409687648d1b 0x784182469f8376 0xde0f08036860b 0x14da367c1df0e5d) (w 0xa3c37f429f853e 0x1b4e04d87708a6f 0x14f2258c0170961 0x274269461d8c3a))) (q (q (w 0x146312805089a7 0x1c42248c6570921 0x3441b841f383e6 0x8ae32d822a86e3) (w 0x12c2374c6250dd1 0x4436444b181de 0x1a5e2be86968d93 0xd5626183550751)) (q (w 0x1bca266c0270999 0x18433846ff81fa 0x1c461bb856a8ce3 0x1ac2397c3770a7d) (w 0x89423446b18122 0x1d9e03f87688eb3 0x6620bdc07b02f5 0x3fc1154771804e)))) (q (q (q (w 0x1e0e03e83ac8f03 0x1e1604881730335 0x32c0cb818302f5 0x1e1e3c0819882f7) (w 0x3623c4c37d0a7d 0x1ac216478b8122 0xcc433082988f1b 0xa14361466183f2)) (q (w 0x3ca361c1ed03e2 0xca41d4478f883a 0x1e4e19b83de8f23 0x1e563ba80fd01ad) (w 0x32a0e5c1cb07f5 0x53c0a687798ef2 0x1b4c31f414f8122 0x179a3cbc00f0c36))) (q (q (w 0x6c0cb479983f2 0x1e7603a81ba8f37 0xc223cfc4b70375 0x9941cc430982e2) (w 0xdb416c870c8f43 0x5640c681b88f47 0x4c00b80dc8f4b 0x12c23d3c311001a)) (q (w 0x5c06b47a982ce 0x1eb6143827e8f57 0x157a3d7c25b09b5 0xcc41e94385870a) (w 0x1ec6158866087a7 0x2fc041808500ad 0x9bc1d340578182 0x1a0424680888183))))) (q (q (q (q (w 0x1bee37d835a891b 0x65a3d9c1710371 0x1ed60b886eb005a 0xb407c87a9032d) (w 0xb6616c83f8805b 0xaa431f82110d0d 0x1c6c13c4211854a 0x624343c20105b2)) (q (w 0x197e32f839a8e37 0xf8a3b8c0290ee1 0xe723dbc217042a 0x59c13f47b98e2e) (w 0x126c18e47bb82e2 0x1ef612d848c8937 0x1efe343814505b1 0x18523c7c0df0f1d))) (q (q (w 0x2540cb461584ca 0x1f0e07f81948f83 0x1ea23e2c6290e39 0x1f1e0cb819901f6) (w 0x876163821d07d5 0xf8a3e4c1f90641 0x1e9a3e5c3df0e56 0x1b323e6c1a5034e)) (q (w 0x9fe395827f050e 0x137a3e7c1c70375 0x3623e8c091012e 0x3bc3e9c017001a) (w 0x66c0cb81850222 0x185617f86148fab 0xf7a377c32f0ddd 0x1d642bb47d78772)))) (q (q (q (w 0x16042c2857f0af2 0x5c00684228eb3 0xf2a3ecc5d30026 0x5b41e043cb802e) (w 0x1f6e048879482db 0xc4e18b831307b9 0x7840ef81e90921 0xeae0b883aa83d3)) (q (w 0xd5e01b83570269 0x1cb2348c0e90d21 0x9640f247dd872e 0x96614580d283cb) (w 0x32a145c1510d19 0x57c16647df8152 0xeb4261826c8fc3 0x18b422f821c8987))) (q (q (w 0x1ef617287bc843b 0xcb21fdc3b907f5 0xfe23f1c379060a 0xe7a3f2c189030a) (w 0x86c1f047e785fe 0xf1637b83c5068a 0x6520b5c16b0781 0x1cb21e0c181030a)) (q (w 0x13a40df46f781ea 0x98c1d544e98376 0x74c0eb829a8fd3 0xa3e14787ba8fd7) (w 0x1f4a399c73309c5 0x12ba3e9c0ef0026 0x1e7c0dc44af8772 0xf2e2ee83ca8f3f))))))))) (q (q (q (q (q (q (q (q (w 0x151c2a986e50a99 0x144c0e285f88fdb 0xcde19b83e28fdf 0x1fc600987a90f9d) (w 0x1c223f9c3c307c1 0x1eec1f047098392 0x1fd60fc82ac8f77 0x4c00680170859)) (q (w 0x1fde12283fc802f 0x19ae0fc82ff0cd5 0xf9a3fcc72708b9 0xf4c2c343e78c42) (w 0x5a1e9c57f0b06 0x69439140178bb2 0x1fee25886408e47 0x66415480310ed1))) (q (q (w 0x3bc00687aa8ffb 0xa7c1d340ef8026 0x8aa3d5c3b90c5e 0xa8410247ff8772) (w 0x8f4396402f805e 0x1a042e442a18cb6 0x109c08087748e5b 0x1e6e04d879a884f)) (q (w 0x19223cbc0150f2d 0x1dc3ce46498522 0x14ce177853280ef 0x1e8a349c1ef0d25) (w 0xa0c361479d81d2 0x105606884148d87 0x8f23d1c13f0fa9 0x643cb423d8cb6)))) (q (q (q (w 0xefe1df85328f2f 0x1dca10ac2150d25 0x25c3c54533809a 0xa140f886e28d27) (w 0x14cc371c23504f6 0x2d41fa86488f17 0x1d8a1fac09b018a 0x108a266c4cd0056)) (q (w 0x11ac3fe476385fe 0x44299446b832e 0x200617f85948fab 0x15da401c2330df5) (w 0xb94280432b8656 0x1bec2f748058af2 0x1c740fc85c4900f 0x1fac2c548098532))) (q (q (w 0x16dc15884f29017 0x91c24783d0901b 0xf460b780da848f 0x13c2003c0070855) (w 0x1922215c5b50562 0x6643ca80fd00d2 0x26c3cd801b02de 0x1bda407c2910f2e)) (q (w 0x1aa40fa40e581ca 0x1bde232873c8d53 0xb423fac2ff0fe9 0x5bc3e0481185d6) (w 0x204e04886fc8f83 0xd5437581530d75 0x5c401b877f0612 0x1a6c350415383d2))))) (q (q (q (q (w 0x8bc1bf41e982e2 0x5bc04a869c8613 0x66c03f86f2812b 0x5bc34d86fc86ab) (w 0x6f40e487f08d37 0x205409487f0902b 0x6ec0b780d88fe3 0x2b421c4815837a)) (q (w 0x2b421648178162 0x1b4c31b48198162 0x1a4309481b815e 0x5cc13a83ac903b) (w 0x2b4058843c84eb 0x7b4141852e903f 0x9943f3452f84fa 0x1c743cc82988fcf))) (q (q (w 0x14be29787688f33 0x1dca119c2450465 0xd4c40a80530022 0x1cc440a42458cfa) (w 0x4411787728cfb 0x6f40258612845f 0x1ad606d86b48e63 0x1d2a180c07f0601)) (q (w 0x2cc40d474b8306 0x1ec3c148158522 0x1cc639882448f07 0x13320e5c67b0395) (w 0x4b40df44cd8016 0x5cc13983ac9037 0x20861d0838c82e7 0x1dce00880b90ee5)))) (q (q (q (w 0xb4201cc039043d 0x76c15142d1845a 0x13431b41db83be 0x1da406582d704e2) (w 0x982138c09b102a 0x68c1ea4215842a 0x1146059845087ab 0x18ca028c2d100a1)) (q (w 0xb4632481710162 0x1812246c15f0919 0x714340460582be 0x13243f085828c67) (w 0x131c3f0856a8c6f 0x20560aa81be8ed3 0x16042c186330b11 0x1dbc1fd48238a02))) (q (q (w 0x714246476f8772 0x17cc39e85ce891b 0xb1c39685c6904b 0x1cb6316845f104a) (w 0x1aa236ac33f0da9 0xf9c39e46578cae 0xc4c34c43e786be 0x1a04310873c8d33)) (q (w 0x1aa6112845c8c43 0xb3a378c09d0de1 0x1dac22183a9031e 0xc4c31785ad0672) (w 0x1f92167c3b907ba 0x26c0bb81a9069e 0x195c221434f8ed6 0xea60f681eb074e)))))) (q (q (q (q (q (w 0x188c32bc2b70b59 0x1af40b886c48c47 0xdd422183770a7a 0xa1433646c58e5e) (w 0x19b617a86dd0d8a 0x11f424882fd0d51 0x208c29184b304c6 0x16242808583038a)) (q (w 0xdf408146c58b02 0x148c2b548238dba 0xb6c39d85690ae2 0x1244131837f02a6) (w 0x1b1417988230886 0x1b2a179c2db0cda 0x122415982a3064e 0xa1636e82f3050a))) (q (q (w 0x40a151c37b0a7d 0xa14159c6dd06f6 0x40c0a98560850b 0x54e14285790dba) (w 0x40e36e83770205 0x1324142c25b0919 0x162428082f38b06 0xb4428f43278b02)) (q (w 0xfaa168c2910136 0x15a42b883e70fde 0x187c10384b309a6 0x2a406182c7054e) (w 0x1a641d7832709d2 0xdfc21d82630572 0xae434c83a3077a 0xa1426840c38876)))) (q (q (q (w 0x173c28485c70b92 0x1b7416d88230186 0x30e159810302a6 0xb9a081c6110a31) (w 0x54e15282a704c6 0x276080809d0d41 0x1842103c49d0d01 0x652152c3ad0d9a)) (q (w 0xace0b887cd01f6 0xb9e0df812d01b1 0x18bc355834f07b9 0xd3e1bb853c864f) (w 0x1a7a1d1c37d0a79 0x1b3415283c90162 0x1252152c211074e 0xcc4152876904c6))) (q (q (w 0xbd42b785650ad6 0x158429e8567044a 0xd3c1d184430ad2 0x156406182db05e2) (w 0xa941bd853c854b 0xb3e15c82ce854b 0xa921a7c7a70ff5 0x16b2167c0c3059e)) (q (w 0xc441dc82b9064e 0x30c15282cf02ee 0x15fc198863682ef 0x1cbc2c1853f06fa) (w 0x98c16284630816 0x16042c382250752 0x14fc054881c854b 0xf4c253861f0e7a))))) (q (q (q (q (w 0x68c15283af0f12 0x14742c0858709ca 0x16b439786f10e26 0x30c2be82db0c46) (w 0x1ce2152c57902ee 0x195c38787b30de2 0x1af418b83c90b5a 0x124c162417382e6)) (q (w 0x1c4c16842cf844a 0xc442218657013a 0xa940bb80c302e6 0x1c3c02787b2854b) (w 0xa8e15182a4809f 0x195c38986f105a1 0x30c0b983110b5a 0x16b20b9c1770546))) (q (q (w 0x15f41dc86230c12 0xa8e061817302ee 0x71c0e482b30f4d 0x1ddc04e80dd009e) (w 0x2761dc83ab04e6 0x1f34317829f032d 0xeac04e84430e12 0xa8c1dc877702e2)) (q (w 0x276061817702e6 0x5400c86af0a35 0x15d40f081df001e 0x98c14d409d813a) (w 0x25c10480388187 0x9c26640398136 0x5ce0c481a8804f 0x5de0d284fb07c1)))) (q (q (q (w 0xcec38082050659 0x2e43b081588353 0x1dac1a24205825a 0xa960af84da8547) (w 0x93a159c0b10e7d 0x1d40df42d18e0a 0xbac274407582de 0x2dc03c8234864f)) (q (w 0xe7c25e82ca816f 0x3f40b780d6865b 0xab21d4c199032e 0x1d7c0ac43bd8c16) (w 0xb0616086e68793 0xf4e229845f0589 0x734175882100a1 0xfae307825087cf))) (q (q (w 0xe7c1cc817d04b1 0x5bc29980da84b3 0x2d4122813f037e 0x12260d8819a8877) (w 0x1a52248c2250091 0x5f420a43b18762 0xfd40cc44938276 0x125604c80ad0f6a)) (q (w 0x96c15684730175 0x1d7c0718104893b 0xbb431741058eba 0x1bdc25042ed8f56) (w 0x99416544cd8736 0x147e38b829a89f7 0x1dca133c2670595 0x146209ac13500a6))))))) (q (q (q (q (q (q (w 0xbac3744519816a 0x8403983708acb 0x1042ca834d0276 0xbfc0fc84a90642) (w 0x112c2d085e506a2 0xb2c22b86770c16 0x99414b845308be 0x1843ef4021844a)) (q (w 0x1632020c4690a42 0xf0c1ee407383b6 0xe7425e82c6852f 0x4ca1a8c1630152) (w 0x2c43f84133826a 0x11a6132829a826b 0x12f600580970de5 0xf8a10ec2e50439))) (q (q (w 0xf8a304c1990e0e 0xcda0b9c3dd02e6 0x12da19bc7930e56 0x1f94385866506ca) (w 0x15bc339856686cb 0x16b417a821e896f 0x68402b461185ee 0x68617281c5039e)) (q (w 0x3f42d188190cf9 0x71c0e480168c3f 0x65a30fc0f50c3e 0x17643d48017030a) (w 0x3f440c462381ea 0xb9413284908c6f 0x18421d85c903f2 0x17b440780cb0b72)))) (q (q (q (w 0x18dc35185f506f6 0x168c311813f0a26 0x17e407f85e501fa 0x3f433e40ff8c3e) (w 0x3f440c80ff0b46 0x10ee37e878c81ff 0x5c0a1813f02b2 0x12460c2863d01fe)) (q (w 0x18f407f843b0ef5 0x10611280408877 0x3fc24884890875 0xea631e85a30752) (w 0x17b411282ff0659 0x32c1bd85e50152 0x5bc216806b06fa 0x1724132863d02c6))) (q (q (w 0x203c2dc83a906a6 0x66c07f86a10bea 0xaec216432d81fe 0x66c31e816f036a) (w 0x206a07fc0ff065a 0x24404b842d1032 0x3fc0c782bb81fe 0x1dcc11683e6865b)) (q (w 0x56401081430b92 0x13d42dc80690562 0xdec2f6809b0eea 0xcb404585a306fa) (w 0x64c0b380750bee 0xaec0b885f501fe 0x843a387948043 0xcb407f85a300ea))))) (q (q (q (q (w 0x8409686928043 0x1f6a010c0ff0b46 0xaee19680ff0b46 0x1fc411e818b0f01) (w 0x17640c980f5036e 0x1a8c010832d01fe 0x4b41be80091032 0x1442e441b78576)) (q (w 0xaac1d085370b2a 0x5c08c83e307be 0x17b417f81bd0286 0xdec0ac816302ce) (w 0x17d42f281b7032a 0x1a42dc86a306fa 0x3fc045809b1032 0x440048021065a))) (q (q (w 0xf4a00bc2bb025a 0x1672010c71f04ca 0x6de0ea81d90692 0x1d1a11ec3eb0711) (w 0x86c3dd42bb8262 0x5c43e5834503da 0x63c1bb837d02ce 0xdf43b1843e8437)) (q (w 0x5bc32a432d86f6 0x99428f839e8753 0x108c0fc87410a52 0x22c0b1837d065a) (w 0x1b4c06d81dd03be 0xea40b8816f0852 0x9ec14183e083bb 0x7e423442838f5a)))) (q (q (q (w 0xdbe0e4836e865b 0xce400685ad0722 0xea600787e30676 0x7721b7c2f106dd) (w 0x199c2e341dd812e 0x8c402a43d38b96 0x7c414482d5018e 0x26c0b782830162)) (q (w 0x12c40ee812906e6 0x59c32d87cb067e 0x151a02ac171031e 0x15142a7854d1002) (w 0x7d416982318aa6 0x6f2144c2ab002a 0x58c1448055028e 0x5bc14180b10116))) (q (q (w 0xdcc04d8377067a 0xcfc25881dd0252 0x59c19b865b0f96 0xbea02ac171031e) (w 0x1541f0828f071e 0x63c0b381710f96 0xdcc337823080ab 0x6f4353802f0fc6)) (q (w 0xbe155809b0116 0x4c41ba82450461 0xaac1d0802f0362 0x38c19f86d507be) (w 0x26c0588055026a 0x5c40b1865b06ee 0x64c0c7808b02de 0x1f82017c1dd0012)))))) (q (q (q (q (q (w 0x135438e80558d06 0x135a0a3c5e70b8a 0x182c3f0831b05fe 0x20240fc84570816) (w 0x136c02a87988463 0x1560a382310b96 0x133c17f865f0fc1 0x1542dd85b70b6a)) (q (w 0x67c1b084148463 0x19dc0e783890e9a 0x128c24f840d0816 0x133c17f825b0736) (w 0x16ec2db85b50b5e 0x9941e9419f89d6 0x11644044289873a 0x1102147c2890942))) (q (q (w 0x172c3d787990c56 0x1c72147c28f0bde 0x179c2e2864f0f72 0x8c4186819f051e) (w 0x56c00b867d0382 0xec083811f06fe 0xafc1d781350fc6 0xf7c3e586090556)) (q (w 0xfc00a800907c6 0x1c6201dc65b0162 0xaac24583e10932 0x135432781470fc2) (w 0x86a01fc5e50bce 0x4b40ac8119026a 0x63c32d81dd0326 0x41c3f084c4820f)))) (q (q (q (w 0xa24063849f0816 0x26c01d832f075e 0x63c0c981dd005e 0x5c40b181670116) (w 0xf8415580548233 0xec197803f0232 0x7740b381930136 0x5c4045818f005e)) (q (w 0x5c2a8405582c6 0x110202ac02f00aa 0x136c3d787e10c1e 0x1542f785cb0bea) (w 0x26c01d832f007e 0x63c0c981dd005e 0x58c0b881670116 0x155c3de84fc807f))) (q (q (w 0x17fc262854f0a8e 0x4a40de81c10aa2 0x6a41be81350962 0x2c41828009007e) (w 0x774017809b0cb6 0x5c40b3818f0326 0x1840838544807f 0x96c245864304a2)) (q (w 0x16bc26782250fc2 0xcbc01f85b70b72 0x59c0b881630076 0xbc0c9818f0116) (w 0xe7201dc1dd0136 0x102c334838b0dde 0x7e414d845708a6 0x131412d83790a9a))))) (q (q (q (q (w 0x15142a382650bfe 0xec1bd85510aa6 0x63c045817102c6 0x19ba01dc09b005e) (w 0x1f2c1418339051a 0x196c18481a9026a 0x64c0c7816702de 0xc1401780150012)) (q (w 0x26c3b980b1045e 0xfe0ee803b02e2 0xfc102814307cd 0x9142998773045a) (w 0x26c058803b045e 0x240b3816f02e2 0x9f2017c02f03ba 0x4a40a5403b850e))) (q (q (w 0x15615e87f2807f 0x1f4a083c25b04a5 0x66208cc1110cca 0x4fc03b4147805e) (w 0x1e9c318419f80ea 0x1a8c09f81190353 0x7760c2811102e2 0x36406e81df0d5d)) (q (w 0x1de3d98077040b 0x1e40cf83570d5d 0x1c3a03ac01100ea 0x5c40cb819b03ba) (w 0xdc19481e8833f 0x1d40cd819f0f06 0x1df203ac1710016 0xf1c0df41dd81d2)))) (q (q (q (w 0xb5c23a8053071a 0x86e05c82eb05aa 0x32a0a3c1470329 0x8c6035822d812e) (w 0x69c0a34245816a 0x1f4a07cc0f904a3 0xee41d341a98352 0xa360f883be8507)) (q (w 0x14fa147c6ed0a7d 0x2c04a42bf86d2 0xb4e1748450812b 0x1d6a03bc04f00ed) (w 0x2c34d41db83b6 0x8be05a822e85d3 0x2da14bc2bd052d 0xc4c37a40118022))) (q (q (w 0xaf60748364816f 0xf12182c0b10e61 0x2e43ea4309834a 0xcde05683f4861b) (w 0x56219dc33b0885 0x1e9a19fc06b01ee 0x206a0e3c1c9038e 0xb7c20c43618172)) (q (w 0x2741fb436585c6 0xda618b83150bba 0x161a1c5c74b0961 0xeb21c6c4e50346) (w 0x12c2139c27302ea 0x19041fd86a50292 0xfec0a486a4871f 0x1d3439382548737)))))))) (q (q (q (q (q (q (q (w 0x14040e285888743 0x94c2398652877f 0xf1637880e084a7 0x115a1e3c68f07c5) (w 0x1ed40f443bd877a 0x85c1c9834483d3 0xd160a18752842f 0x51a1c9c1430e51)) (q (w 0xf642ba81dd064a 0x50c036813d0726 0xbc40a280eb03ea 0xc9619c834505de) (w 0x167c03986150b35 0xe4e19785910b4a 0x17940ad82cd09a9 0x185416284630816))) (q (q (w 0x16b419e832f044a 0xb6c17583250726 0x51403680eb068a 0x153a19ec2650286) (w 0x6f41ec80b10f2a 0x15a42c083f90eaa 0x2a40de858087c3 0x4f419e83e087cf)) (q (w 0x51403683250726 0xd1416d82eb0286 0x11c433483d2867b 0x6e418d83af02c6) (w 0xbfc2bc81f907f2 0x4f419e85c70b8a 0xd14192832f05d6 0xcf60a1814500da)))) (q (q (q (w 0x51c39e80f1063d 0x6f40bc83d90152 0xcbc2c281f907f2 0x172c2f785e700da) (w 0xc9409e80e9067a 0xbac0a1814500da 0x16ea0bcc34505b6 0x3c424d431f8cc6)) (q (w 0xf640dc814702c6 0x157c1fc82ff075e 0xcbc2bb85b50b6e 0x84c0bc831f0cc6) (w 0x3ac19283930b5a 0x1b417782db027a 0xd141758143028a 0x200c15d853e82f3))) (q (q (w 0xbc409e817906f6 0xbac0a1814500da 0x8944034179868a 0x1ebc07f42138442) (w 0x112c15f824f06ee 0x2a40c782c908c6 0xf8c2b681bd0372 0x179c2c281f90426)) (q (w 0x172c16d813d0486 0x50c0a2806d05d6 0x382109c34502f2 0x6343f181ff026a) (w 0x38c2b687550372 0x1b42d2813d01d6 0xf8c2c28143028a 0x3ac2d285ad0426))))) (q (q (q (q (w 0x5140368179068a 0x42c3c742138286 0x73c3f083210386 0x127c206840b0c16) (w 0xa240fc82ff0946 0xdf40b080ff0b8a 0x8cc37d85470b8e 0x4d431c801d09a2)) (q (w 0x6f40dc8163031e 0x56c29385c10af2 0x4f409c80eb01c6 0xd141ee83af05d6) (w 0x6740a1814500da 0x160207fc17907c6 0xdec0b0c57f05fe 0x6e429f837d0387))) (q (q (w 0x8ce1ce839902c6 0x88411286fb07cd 0x8ca144c2c7058a 0x1b41448461035a) (w 0x4f407f82650467 0xd141ee83af05b6 0x3fe0bc8143028a 0x6f40dc826506a1)) (q (w 0x4f407f85010a12 0xf741d782eb05b6 0x3fe0a1834502f2 0x514036813d03b9) (w 0x84c07f85590286 0x51403682ef04ee 0x3fe1a282eb0286 0x16d42db82ff0999)))) (q (q (q (w 0x58c2a2837d06f6 0x16ec0de81b90152 0x4f407f85770b5e 0xebc175806d05b6) (w 0x5140a1817907ba 0x53c20440ff868a 0x5cc01c82110a5e 0x16b410781fb03fa)) (q (w 0x3fc14880730cc6 0x3ac071806d02f2 0xbc41778143028a 0x16b201cc34505d6) (w 0x1ab2039c50d0a0a 0x63401940ff8772 0x1edc107821901c2 0xbec062826103ce))) (q (q (w 0x166c1be8654818b 0x16342cf85a50082 0xaac347800f0b22 0xec3598135018a) (w 0x19ec1b780eb01c6 0x6f43aa836d0df2 0xff40a081b9005e 0x1a3c1e2403b8392)) (q (w 0x189405c85650722 0xdbc07583c30076 0x1d541b686f90cf6 0x7241fe8141037a) (w 0xff41b684be8077 0xe9417d82790392 0xee074867b0076 0xf6c0078659028d)))))) (q (q (q (q (q (w 0x2e607580e30d1e 0xdac09582bb1005 0xec17581c906de 0x1a3c01c803e818b) (w 0xdbc0758015008e 0xf6c0a3403f8392 0x17c0a58039029a 0xdfc09281bd007e)) (q (w 0xdbc07482d907f2 0x8f201fc0c50392 0x96c21f8529044a 0x18409b806b02be) (w 0xdfc00b87870f4a 0x11e3aa81b9005e 0x66407e81570d19 0x562070c69100bf))) (q (q (w 0xdfc07081930192 0x4d40de81b9008e 0xd741f781450282 0xec17580c5007e) (w 0xfe07180eb0392 0x87a023c68b0dad 0x7dc32a819b0046 0x93c17b80ad036a)) (q (w 0x118c030844b0196 0x89412d82c5059e 0x15442a784c50466 0x38c13281350c2e) (w 0x3141be82db0392 0xdbc34783ef075e 0x3ac2d6803f0672 0xec17780e904f2)))) (q (q (q (w 0x8e01f837d0a8a 0x6340ff83a90d21 0x1d5409a842701b6 0x3a401186190372) (w 0x31401f81c901c6 0x154c01d80eb0b5a 0xbac2a3803f06fa 0x8e01d803f06fa)) (q (w 0x3c00a80190ca9 0xfc1be80230033 0x31614887968047 0x8c06280470b59) (w 0xbac1b780eb007e 0x97c12540238076 0xe400c82ef0b5a 0x1c341ba83770172))) (q (q (w 0xec011879d06da 0x660e4836f01d6 0x81403686910f69 0x1ecc02780750282) (w 0x1aba00cc1c90032 0x11f426d845d05fa 0x148c259826304ca 0x133c1bb84d90c66)) (q (w 0x131c26484c5101e 0x8e0e282e5044a 0xee11c823f0691 0xfe08681090639) (w 0x3fc1898185069d 0x15a2023c3fb0c5e 0x11ec19a406d8102 0x6fc1be876680eb))))) (q (q (q (q (w 0x11e1cd80468103 0x13540e0815f039d 0x68c34a83af0402 0x2e61c084ad086a) (w 0x2b4065816f1029 0x108c2bf85670a9a 0x3162bf854d0c7a 0x13c405c83770bc9)) (q (w 0x32c05482cb08ca 0x16d407e86a10c9e 0x9142e28225101e 0x314035837b0bc6) (w 0x159c2bf80190a9a 0x69c3d4819a8173 0x6405c85e9028e 0x31407e857f0ba6))) (q (q (w 0x15a05cc5670a9a 0xb940e281a102ba 0x15c05c85ea80af 0xb2c233840d0826) (w 0x193c2f180a9044a 0x1a841bd80cb0b8a 0x7407e806b048a 0x174426a850f018a)) (q (w 0x203c2da852d0b32 0x159c2bf854d09e2 0xd241c1831a80af 0x176c3d085b08173) (w 0x316187830b0b82 0x5f4038c071000d 0x36e3e2842e8193 0x67a070c00b0dfd)))) (q (q (q (w 0x1abc261807d00f2 0x13c1df407d82e2 0x25c21c40ff8382 0xf542aa41098122) (w 0x13a2086c4fd09c2 0x185c03b80b10782 0x14fc0b886a1012e 0x62c3f486b8826f)) (q (w 0x2c435184e90242 0x4f61128171009e 0x4f432a80ad0205 0xc0c2a781370202) (w 0x13f429f855305ca 0xf940f082fd06fa 0x1e6c03e41038746 0x4de29f855302e2))) (q (q (w 0xb0c1d1810306fa 0x153c29185508207 0x1514132837906ea 0xdf427e82e50ca2) (w 0x43209ec3e50206 0x8940a982ab0572 0x153a086c4fd05ca 0x1924030810d06f2)) (q (w 0x6c04d81990202 0x40c1be853f027a 0xa2c0df41038746 0x1243388720821b) (w 0xfc0ae81ce8093 0x6b4011805b04b2 0x118420684130c16 0x103c09d846708c6))))))) (q (q (q (q (q (q (w 0x71417286b9058a 0x101a011c22505fe 0x11e423f81870d52 0x95420c84470892) (w 0x10403082af0562 0xb7417082ff0196 0x8940fc82650092 0x66c07e865c807f)) (q (w 0x4f60fc832280b7 0x10fc21482650045 0x334210837b00fa 0x108c29a86d30fa2) (w 0x24440781030586 0x64c1e44023812e 0x4b4058867d037e 0x50604b801500d2))) (q (q (w 0xf940a080230211 0x128423282c48047 0x10fc3f38265044a 0x5bc211861b0852) (w 0x3b43d1410982c6 0x4240df84e90376 0x506407819f06f6 0x1a841bd810900b5)) (q (w 0x203c08181410cba 0x426172802307ca 0x17bc21882650e59 0x67431081cf0b6e) (w 0x56c1bb8199002e 0x2a402d81b502b2 0x714172880f0586 0x1ac1bd80fd0d42)))) (q (q (q (w 0x32c1f280230212 0x426011810900d6 0x140c285803f09b9 0x67c28a837b0a22) (w 0x506287880f0a0e 0xe7c02183b500e1 0x9543a6829b0732 0x112c33b8455035a)) (q (w 0xbfc165846308c2 0x14542888265044a 0x7407e86a106f6 0x7e40a080a9102e) (w 0x143c27c85030a0e 0x203c011863d0212 0xa1426340238206 0xb941bd85690e22))) (q (q (w 0xbca011c02309fe 0xb0c402850106ee 0xdec2c040718046 0xa6a011c02300e2) (w 0x104c22a80bf0142 0x191c163846708c2 0x1ff42a2407184ca 0x153a050c26304ca)) (q (w 0x15140e6866b0576 0x196432a852f01c6 0x1dc40b1816701e2 0x2840cb819905d2) (w 0x153429e82c30196 0xd6a050c3970a7e 0x18b409883ed06ba 0x88411284530a9e))))) (q (q (q (q (w 0x7e413280490536 0x22c25a86170a8a 0x194429f854d0a7a 0x8c27e82e507ca) (w 0x2fe08183970486 0x154433f8737020d 0xfc2a784c506e6 0x67400d854503f2)) (q (w 0x2fc06580a100c2 0x15042a481030a9a 0x8c27083e50ca2 0x110c0988692807f) (w 0x154c09b86a3033e 0x28629f85430a7a 0x8c08182c3007e 0x151423887c8807f))) (q (q (w 0xbf43cd821d01e2 0x154c09b86db0d42 0x13f4081854d0586 0x2c430b80a90ca2) (w 0x14f41f2853f007e 0x7e403840bf8046 0x151400d84948213 0x2c432a80bf0212)) (q (w 0x138401f80a9015a 0xf9427e865105ca 0x14fc081854d0a7a 0x9c30940238046) (w 0x151404d80950a5e 0x2841cb853f0a7a 0xfe30782cc804f 0x34406a874d0a61)))) (q (q (q (w 0x73c0e0867c812b 0x67415a844f081a 0x203c32685e70b76 0x1ebc056856d06fa) (w 0x18403580690852 0x169433e40bf8b4a 0x10a2068c56d045a 0x35631e868d0dfa)) (q (w 0x2fa081c1a30f61 0x15b434980cb054a 0x6fc2d2855306c2 0x17f401185cb0b0a) (w 0x3d4349819a817f 0x1f4c2a9856d025a 0x6fc09f80bf0f9e 0x16142d285dd0376))) (q (q (w 0x19f403580d0817f 0x16142d285530ada 0x34605f85850362 0x42603580690851) (w 0x4de2fd810309ed 0x1dec06a81470116 0xdf42f38109045a 0x203c0b780f50b76)) (q (w 0x7241e585530ada 0x161406881bd0302 0x4dc2f340d1817e 0x3541be808b005e) (w 0x5bc12285bb0212 0x16142a9856d101e 0x17f401185cb017e 0x6400640bf81a2)))))) (q (w 0xdec0ac87bf01f2 0x59c01180fd0bfa 0x15b42e584290212 0x6cc05a80b10aa6) (w 0x16142ee807b036a 0x3dc0bf0702 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(8,1053962721878532243),(9,1026919682631073931),(11,1080966727188471920),(12,139100771770541),(13,1761465),(16,34760011924706101771714630),(17,1024091),(19,1035947772740845654),(22,68915671629080378624761991),(23,1121499123834839191),(26,3122240455364105195389349438561857214248787978),(27,1859759),(28,1139547609419358381),(29,1630361895557537869),(31,1508768004555800593),(32,45338961468627338333454423),(35,1139547611231650008),(36,46547038665948186133741638),(39,1094478076094898315),(40,1053963273782313099),(42,139104932765880),(43,15436267622),(45,6899906540167461298326),(47,842274297670394006),(54,1053968768856645731),(56,2332704912893443053711115734433817),(57,139103053611036),(58,15053083657681976754216),(59,8965964399369407094918),(61,133052920381553),(62,8966135553199758074039),(64,532370740631906624527999852678),(68,13577366650333239574576),(74,199027308847139),(78,133605495619799),(79,117659959222411),(80,1035947772740845682),(91,9298280542513307295960),(92,7343118675746135497015423893323846),(93,1504261105521393734),(95,133051242659953),(96,1099011914909573335),(97,1540347076876484630),(98,1666464917665529957),(100,35363515423647907258122246),(102,80273610948643),(105,168228769128466),(107,873790146729820294),(108,873792345753075846),(109,11843327659312365101078),(110,124804368777350),(111,14499591230488700059682),(112,8929061901823173116039),(114,8929061902373466005673),(119,1026919682631073959),(121,161630893957126),(124,1121499123834757255),(127,1135040709042200637),(129,4464621029226291863574),(130,623978908260229533159916683398),(131,1504264402646474766),(134,56523849896095908864639110),(140,68915671633577930871070874),(145,163830185680906),(153,73148646149317538956542123),(154,9335079424828693086347),(158,34760417757580972276662294),(163,1121499123901980838),(176,1053968769125081187),(178,247615514018863101733507317766),(181,1139544311555612853),(182,1139544311555645621),(187,1121515066753458342),(189,74055635513298410416554126),(195,3449191),(207,1094477526070411414),(212,8965928365623847772328),(213,16644513974),(214,3449203),(219,199027308986435),(225,1035930180621590627),(227,1139535512979595432),(229,1139544860908798132),(232,80273610948675),(237,972895730300936330),(238,9335142475223409205418),(242,121198982830933380784816194),(244,73450729886136926427529366),(249,9335174029561080512725),(256,9335151511563211866284),(257,126458200129735),(258,73449143448125039587704966),(259,13392899209596144156732),(260,126458200121478),(266,9298280542513844068556),(267,1049465171041722536),(269,76473708756678423365509259),(277,9187577558973266985127),(279,8929282597998741119115),(280,100617059254407),(282,1053962723422060682),(283,128657491845258),(285,183624683593798),(288,126941195970631135958482956),(290,986391135013691527),(291,36574286196933771584536624),(292,13691846830),(296,1121499123834757286),(297,36574175471417937675730958),(302,128654538137675),(303,1085492868750647490),(307,12765664862996902658067),(308,35063091988392191936053318),(309,3039567),(310,981902380739747986),(312,8486493186235368398982),(313,1094498968694907027),(314,1094498968963309715),(317,1089988771796639890),(318,1089990970819895442),(319,9298262528113656627335),(321,1139547611231699154),(322,4612194984015327109137),(326,1139544312495554773),(327,1139514621990125736),(331,139104932921557),(335,119861331779735),(336,5111783787408652625982233968566452),(337,8855486620552029077654),(342,13208413754460270772294),(345,129205167079563),(346,1504258906229702670),(349,129205234262155),(350,9335137971623983227054),(352,9150652531333597339848),(360,1504323236316921926),(361,14698520715),(371,58639802135330033620893830),(372,8486344547653704138899),(374,5132066197314093011453614564507799),(384,116010826260627),(386,73148092607368896418242694),(387,977399329055998120),(388,76473745650164369345388712),(390,8929210537654111821963),(403,8154447271714434203802),(405,136353804664921),(406,12618090917005437362198),(411,8929192508411927126171),(413,1121524965713928361),(415,792729753094529159),(417,9150666052579047956630),(419,1121529913046130869),(425,120409141239978),(426,8929174493463661822102),(427,124806113878154),(428,1080994218401956012),(434,122407429003680743806222365),(435,238048294404144),(436,1139536614437609586),(439,139101979762861),(440,2435168399753973153798),(450,136353804632153),(451,9150242661980829327447),(453,9335079442970366541992),(454,16644522041),(455,626472924476817994562544238760),(464,32342381646398030214414350),(465,1892534),(469,1099011913835569335),(472,113643639274792352479641625),(475,921139219441970303187357958226),(477,1121529913046376658),(478,12655011432248984223814),(479,16912957501),(483,9187523509178924023992),(486,14499438098204019736582),(488,7158178974346951868550),(500,37783212016548399215509552),(511,891813343278465159),(512,14499591248083033849922),(513,3547409),(514,3547417),(518,3547457),(520,3318031),(523,3219763),(525,3350823),(529,1035908187906162790),(531,8523269561548874596490),(532,1089951383434608754),(533,1035945570160394329),(537,626472622208501129054197973186),(539,3449209),(542,1116972981198831736),(543,1053922586415644778),(544,12322906983029065572432),(545,15705358563),(546,118209245298823),(549,3481935),(550,3514703),(554,3449175),(556,3514711),(558,13356005721448725102666),(559,3416411),(565,599232500181689616621871988886),(566,134704335896755),(567,3023207),(574,3383659),(577,2974043),(582,37783101309053563100700689),(583,3088753),(585,35365102064323975211974666),(590,299615645609533296217413959697),(596,34760602292582301121052759),(597,37783212016547849459695664),(599,76473745663672971553325268),(603,113648177664763679797346360),(605,133603012305043),(606,1089973376687325319),(617,968374537145409671),(623,80273610948632),(628,1135009922515615898),(637,12765664862997775466522),(652,8634062617630748295306),(653,100065357152390),(654,102264380407942),(656,34760417753075723381850138),(658,963869287847886934),(660,981864992377716826),(661,98967724851368),(663,73148498570861897797746822),(666,124806851911818),(668,2744641),(669,1134987379708313724),(714,34760233285634986286137366),(729,16980418748),(751,120409074057386),(768,196819561537603),(769,3383655),(770,202317723697169),(771,36573843430029008950460454),(773,3481959),(774,284758551601751306392154980378),(776,76473118406817720896602248),(777,118209782169742),(779,100616992120970),(780,139104596893867),(781,963850593868234838),(782,12215009423),(787,16980418780),(788,3383639),(793,14020088508102268911645),(794,120409073827982),(796,102814740168794),(797,96217603424395),(798,102816082477195),(799,14430003350),(800,1139547611231699122),(801,3383631),(802,2842967),(803,34760011924706101771681818),(805,2941271),(806,102816686727315),(809,13208413754460270542886),(810,95667310641286),(812,1035923583082487942),(816,36574175471422336863240214),(818,102816753819802),(820,3416435),(821,34760565381070958495154214),(823,120960977617083),(825,13872496541113814548536),(826,120960977551547),(827,3481963),(828,76473708765686722736128212),(830,58639839069354977142194310),(831,16107552817),(834,118211594215559),(835,626472622208523650349258932396),(836,120410617782426),(837,1026940026482163906),(838,6899870505321450553478),(839,1121521666105114818),(840,16644513965),(843,102266662387880),(844,9187577558973267247304),(846,8486326530506415587462),(847,58639839069350577686372486),(848,1094477526070509718),(849,1094477526070542490),(850,1139547611231781084),(851,134705007009964),(854,136905573990569),(855,1094498968359362743),(856,101167352160403),(857,136903627784342),(858,5132029044302060292531397067882630),(859,120409141239986),(861,134702725243050),(862,1099011914909311159),(863,8966176068551893532811),(864,34156139369264188121284678),(865,16107872467),(867,1089975025887764626),(868,8929066404873044705419),(870,118761685926023),(871,116009685147786),(872,8929215044004330766538),(873,100615448510550),(876,136903963369680),(877,16308920494),(879,73450729886136926427529384),(880,968374534997622918),(881,73148646149317537614151818),(882,12618090917005437370455),(883,15906570445),(884,73148646153823890047664332),(885,1094477526137757862),(889,8929061901822569136274),(893,1090000867967975594),(894,842273746773524627),(897,1745070),(900,9335147005211651268781),(903,1094478076094898330),(906,1089990971155439762),(907,3039575),(909,5132063722038993922395282962063532),(913,1139547609419407541),(914,32342566118351713927315536),(919,1974458),(921,16644489273),(922,1058448728716075162),(923,184172224643120),(928,120410617757883),(929,102816485294234),(930,100067639132328),(932,981904030141407378),(934,1630361895557619754),(935,102816552280198),(936,36574175471422335722242073),(939,13423288457),(940,599233709661055685143284088846),(942,138551150141612),(943,138551150141617),(944,6899906535768877908119),(946,873796744135131270),(948,202326247129192),(950,32342566145363964701524006),(951,9335174031209676865718),(952,101167351849095),(954,873799495061913738),(956,824250001341440142),(957,833262149740863630),(959,1099011912761753775),(962,133602945056915),(964,1892538),(965,599233709255209286277610487951),(968,1099011915244781735),(970,7158165463547801387146),(971,13087727702),(973,14429905074),(975,8633923006042299809964),(979,124806650757288),(980,8412557571359201657000),(985,1094478076094898346),(986,1094477526137757831),(992,968376736571383955),(993,1040432681274720431),(995,69823878640316744065187990),(998,1121521114201645228),(1000,100615448510488),(1001,1026919682631098536),(1003,1139547611231748280),(1004,1035926881885814886),(1006,6863017558368784269427),(1008,202317723664401),(1009,1089998668676251814),(1011,111829881547431942942285874),(1013,188022327369750),(1014,103372086837130242600665175),(1016,76472970648196653763477643),(1018,108203325485551235583762519),(1019,1139540461855793340),(1020,12359881541468409315402),(1023,76473745663680668939780263),(1025,73148720008353628869181578),(1028,103371644061172647422779414),(1029,188030850195478),(1030,1053959968669909081),(1031,118210050842799),(1032,139102919475402),(1033,102816619479187),(1037,842270998598467723),(1038,968374536943911051),(1039,1116995522328051832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872345,get4 s1872345 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872345 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15b4214809700b5 0x161405880ad0aa6 0x154a03dc07b017e 0x1ee03d85f506ee) (w 0x2fe092801903b9 0x1ea434380f504a1 0x34610081b90d76 0x41a06ac2d30f29)) (q (w 0x30404e403f807e 0x1c6c10040c1806e 0xd640f582c0820f 0x1a1c0c182008213) (w 0xac42e641378f3e 0xa6414d826509da 0x1f5c19d82828283 0x52e17582d4828b))) (q (q (w 0x15ba0a6c3ad00f5 0x8c4363414f8d46 0x54e0de800b029e 0x54c21e816f0add) (w 0x50438b87e682a7 0x50c0e6821b0b9a 0x22c0c981f902b2 0x1a431e83770b7a)) (q (w 0x1d0c0de86c9103a 0x17c40b1807b0bd2 0x6fc0a7815306f6 0x8d403f85de8283) (w 0x50e011858880ff 0x1ea0a9c26f00f5 0xe5c13e415d874e 0x5e61dc807a82e7)))) (q (q (q (w 0x1ea0c0c39704f5 0x5d403d417182e2 0x60e357807a82eb 0x1ea0c2c6db00f5) (w 0x1a9403d41a18d7e 0x6e6350807a8363 0x1ea0eec3970cf1 0x12ec03d41e1851a)) (q (w 0x7ae1cb86e883cf 0x1ea0fdc3970da1 0xe5c21941ff8dbe 0x83e1cb86f28403) (w 0x2da108c3970d91 0x190403d40b7872e 0x8663bf807a8427 0x1ea10ec7b500f5))) (q (q (w 0x1ecc03d421f8d7a 0x8ce375807a845b 0x9fa0bdc39702f5 0xeac03d4239872e) (w 0x8fe1cb8758847b 0x1bea0b6c16d00f5 0x5ac03d4243872e 0x92e1a3807a82d7)) (q (w 0xa82128c3970fd9 0xe5c2354259872e 0x9de3c8807a84df 0x1ea13cc3971005) (w 0xe5c072427b8ffe 0x9f61cb830c81cb 0x1ea13fc397066d 0xe5c10a427584ea))))) (q (q (q (q (w 0xa261cb8354842b 0xc12145c3970a5d 0x27403d428d872e 0x13e027807a813b) (w 0x1ea150c70900f5 0xe5c11742a58ede 0xafe1cb84bc845f 0x1ea160c3970fc5)) (q (w 0xe5c09942c58d46 0xb1e1cb86e28267 0x1ea164c4af00f5 0xbb403d42838506) (w 0xb3e387807a859b 0x1ea0d4c1a900f5 0x67c03d4205840a 0x1de03b807a833f))) (q (q (w 0x1ea16ac3970e29 0xe3c03d42d98776 0x9ce139807a85bb 0x1ea0f4c1e900f5) (w 0xe5c06240ff81fe 0x3861cb80e0818b 0x1ea023c04700f5 0x1e1403d407d80fa)) (q (w 0x2fe1cb80be85c3 0x1ea068c39701a1 0xe5c08340c18182 0x4de1cb8136820f) (w 0x1ea0a2c14500f5 0xe5c3c5407b829e 0xb960488778829f 0xbb62b080230ae1)))) (q (q (q (w 0xda4077836f0d15 0x1a1416a82ed02da 0x3f401880f703b6 0xdc007800b0012) (w 0xd2a018c445016a 0x158411282cb0906 0x5641ae81210ad2 0xf402e8117049a)) (q (w 0xa74345803306de 0x2a400782f9056e 0x98c1bd8009046e 0x2ea019c369013a) (w 0x56c2b485610e6e 0x341fe811f0382 0x95c130836f0dce 0x940d583430e66))) (q (q (w 0xa9417d81f703fa 0x5b41b48033054e 0x2c3618173013a 0xdec1be8377006e) (w 0x2640188445016a 0x91c2b5400b80d6 0xcfc0ad85670ade 0x5740da838b075e)) (q (w 0x15aa012c627029a 0x158417f856f093a 0x942b48567098e 0xdbc02e824d06ba) (w 0xbd417c86270d16 0x1b3435981f70556 0xdc007800b0552 0x2411b837d06ee)))))) (q (q (q (q (q (w 0x2641bd8445016a 0x6d42d980d08017 0x134c007c0190366 0x264222800b0372) (w 0x2e018837b06ee 0xa8c18383dd035d 0x5fc0da82390ef6 0x11140cc81b909a6)) (q (w 0x264018837d06ee 0x2c176800b00d6 0x17ca005c445016a 0x1d3a012c5c70046) (w 0x2c05680b10dc2 0xce1be84228063 0x146a01ec1550101 0x2c01e405d8dc2))) (q (q (w 0x17401880930196 0xfcc060403d8016 0x2c0a9866f020a 0x6fc40e821100d2) (w 0xc401e812d037a 0x6fc03481048103 0xf440e812d037a 0x125a005c00b0062)) (q (w 0x1da40af809386ce 0x159c2b58331098e 0x1dec166807b0e66 0xdf41b480370026) (w 0x2043a18211002a 0x18f403483770382 0x6f400581c9103a 0x2e018803d025a)))) (q (q (q (w 0x111431f863b01ad 0xd2c11285468063 0x8c2a3403d890a 0x50c2bc407b8aae) (w 0x1fe0aa807e8103 0x99a003c17d000d 0x89401040998156 0x77416d82eb0a8e)) (q (w 0x1c0c1bc854f0212 0x155416082b103ee 0x152c0d380fb023a 0x138429e83750a8a) (w 0x66c08086548043 0x4d43328617015a 0x152c010852b0f52 0x36c0e740218a7a))) (q (q (w 0x4dc10d81c10a8e 0xac40d183790cfe 0x4d407d81470aaa 0x1f1c045861709c2) (w 0x152c2a283750042 0x10fa010c37d0a7a 0x2b431c84fb044a 0x1d742ef40ab8152)) (q (w 0xdf403d813306a6 0x1472010c3790042 0x189a057c0af0166 0x73433e40c185d6) (w 0x165c06080b5048a 0x39c3a2852b0afa 0x1c2060c0eb01da 0xb6c0e080490152))))) (q (q (q (q (w 0x1784313807307f2 0x170c0118265044a 0x175c0fc84ef0182 0x203c1bd87d90a4a) (w 0x14ac2be821f06fa 0xc5c0f783110e8a 0x3ac07680e7062a 0x7b4143869880e3)) (q (w 0x1ce03c829f04da 0x97a03cc07103e9 0x1c434740c180e2 0x4e038801281a3) (w 0x802006c0710019 0x1c43d440d780e2 0xb6038802c81b7 0x1f4a073c0710f8d))) (q (q (w 0x1c43f840eb80e2 0x3de038813481db 0x3ba082c0710c21 0x1c408c40ef80e2) (w 0x45e03882dc8213 0x51a038c071078d 0x3a607481a5005a 0x466127825b0995)) (q (w 0x3fc2d0820708b9 0xb6c17583750b56 0x16742ad81d903aa 0x14c162857281ff) (w 0x156c07f80b305ae 0x5c428c40ff86f2 0x3fc1bc855b0ae6 0x113408c40ff86fa)))) (q (q (q (w 0x7540e982ad08ee 0x4661bb85a103b2 0xbac0d8835d036d 0x7640ea845d0b56) (w 0x1044033411f8b3a 0xc8419980f3083e 0x40ec81d30636 0x93c12a825b0006)) (q (w 0x12042428187089a 0x74c08c85a7023e 0x16641bb85a103aa 0x19e2a0837b01fe) (w 0x93a07fc3770a81 0x11c12b85ab0ff2 0x7540e982b90db2 0x27407f85a103b2))) (q (q (w 0x1502023c59d00ce 0x19c023807d006e 0xdec2a040478ab6 0x8c2c74047808e) (w 0x156a08cc5ab00ce 0xdf42a0411f8136 0x16641de87ea826b 0x162c2d381d903a6)) (q (w 0x1684045811f026a 0x6e208fc04701fe 0x72402741378652 0x9cc0b581d101de) (w 0x44408c8101026e 0x47c0dc8171032e 0xaac16841378ab6 0xcc423b8607089a))))))) (q (q (q (q (q (q (w 0x27409b8599055a 0x19c0ec81d503a6 0x6e407880470b4e 0x5c408f8197033a) (w 0x11e07f85a10ab6 0x8b4027801906ad 0x19c023807d038e 0x5c40cb81110232)) (q (w 0x15cc2ad811f0372 0x107420b80d2808f 0xe7c08580f30766 0x19a419086010732) (w 0xa5422b84530c16 0x203c2c584e70562 0x7640e985990ae6 0x156c0eb80050002))) (q (q (w 0x4d402385a70a82 0x180408580f2800b 0x40ec81d30642 0x106c1c180748003) (w 0xc8400081b70216 0x112c3058677049e 0x74c1348399093e 0x78c0eb81d903aa)) (q (w 0x42c2494001808e 0x18040db834d073e 0x182c33b86690642 0x7540e9845708a6) (w 0x75c001859303b2 0x32a001c59d008e 0x9540b1806100b6 0x11dc24f844d073e)))) (q (q (q (w 0xf74197831b0c16 0x202c14a808b0556 0xdec00083af0006 0x4d440785990b16) (w 0x75c0ec81d503a6 0x156c1e78541008e 0x32000c0050ae6 0x5c2c1400381f2)) (q (w 0xddc2c140058aa2 0x132412d80ba802f 0x1564002837b0b02 0x11e2bf81f90a7e) (w 0x1d3404c813b06e1 0x19403182250952 0x13242c08161047e 0xb0c14883730a02))) (q (q (w 0x114c22f84570cee 0x11c000857f0dca 0x15fc37284570896 0xf5c24787e0808f) (w 0x13e2c3838d0662 0x122c30181c30635 0x18e2bf853f0fc2 0xefc11082631021)) (q (w 0x18a40e7824f052a 0x125c245840d0c86 0x14e412740658af2 0x7ec0e08221039e) (w 0x1624175829707fa 0xcbc1c4808906ba 0x7e4148806300ca 0x1412d815f0afe))))) (q (q (q (q (w 0x15e42ac837b0b02 0x2440bd40658a7e 0x1f740f5815701aa 0xbac18480550396) (w 0x156429f837b0aea 0x354197807080ab 0x9641af86b10d82 0x15fc2ba80550b12)) (q (w 0x160400284c904b6 0x14fc2ac837b02c2 0x13240278065033a 0x15e42bf81f90522) (w 0x1564023872f000a 0xa2c0598030808f 0x9bc0b4819900ba 0x26c3cd801b01c2))) (q (q (w 0x14fa018c53f0ab2 0xa2411a405582ae 0x32c31d837b00aa 0x156429f80e1015e) (w 0x122c3f0801680ab 0xc841f18603065e 0x7e429f80f10322 0x17626485590aee)) (q (w 0xb4c05b821505f5 0x5640318039065e 0x1a5c1bb8127000a 0x584264805d02ee) (w 0x25c063851d06f6 0x7e429f80550122 0x11c19582ab0afe 0x1562ac80310aee)))) (q (q (q (w 0x31c28e812702b1 0x17629f85590122 0x1843f3826b04a9 0x83c0cd82e502c6) (w 0x15640fc82bf00ba 0xd942124063844a 0x2a402281230092 0x18c078860d0eda)) (q (w 0xe428084e5055e 0x99415581f90af6 0x58400082250272 0x1c8c34b837b0b02) (w 0xcac02a85790102 0xc42bb80470556 0xc62bf853f0ab2 0x9ec04080af0195))) (q (q (w 0x1e5403480fd06ee 0x1564018857503ce 0x62410c40398a7e 0x15d429f81af02fe) (w 0x40c00b40458062 0x664045809b0aee 0x15642bf853f008a 0x194a00bc58709ca)) (q (w 0x26c30182a703ee 0x1f84155832b0916 0x5c0788331009e 0x14264857f0b0e) (w 0x147200bc5590e5e 0x20413a80af0c76 0x110c01c818d0426 0x3f4018801706f6)))))) (q (q (q (q (q (w 0x12aa01cc5590a7e 0x8ac2c483bf075e 0x57c01c819104f6 0x1324397800504b6) (w 0xc400b837b0b02 0xf7201cc53f0ab2 0xbec1d7805d042e 0x34416d83e90d2e)) (q (w 0xb4c246835f0496 0x15d40408589077e 0x1412d815f0a02 0x110c2c084c90e5e) (w 0x147429f801706f6 0xc401c82e1012e 0xbac16440458ab2 0x7840b58047822e))) (q (q (w 0x110c397809b008a 0x1564018801706f6 0x78402340458a7e 0x1260498088808f) (w 0x6940238589077e 0x1140cc819d0036 0xdec2c084430072 0x140af825b002e)) (q (w 0x156401884c90e5e 0x5e29f837d0a7e 0xb6403c834100e1 0x51404080af0d12) (w 0x66404b837b0886 0x3d42ba81a701ca 0xc629f8559002e 0x15dc19586610009)))) (q (q (q (w 0x22c04d8377071a 0x156400b80f50332 0x15fc01cc5870a7e 0x11e02784c8808b) (w 0x6c195872f000a 0x1e242bf8031008a 0x11c2bf40318ab2 0x69c195853f06fa)) (q (w 0x1400d80170ab2 0x1cbc01c80458ab2 0x1cc06a80d08073 0xc04236809b0d5a) (w 0x15fc01c8199032a 0x14fc00b80f50aea 0xc439780450ab2 0x9da00bc53f06fa))) (q (q (w 0x3ec09481a90316 0xb3c0b88233058a 0x77c18084270162 0xdf41244031802e) (w 0xc40c081ed03e2 0x68c1d840318602 0x12e42708555086e 0x13f431a8633005e)) (q (w 0x14413e854f05b6 0x3dc03d8557045e 0x38c018816f084e 0x15142a180170042) (w 0x3dc2ef807a805f 0xbc0cb86170252 0xdf400b802101c6 0x1d8409480ee805f))))) (q (q (q (q (w 0x195403b80b10316 0x8740cb87c301f6 0x8f40b8823303ce 0xbe00b8031005e) (w 0xbc018c3750009 0x153c1428030805f 0x52427e82db0486 0x1341468675098a)) (q (w 0x3dc309807b0aae 0x38c094827f0202 0x39c0cc8185084e 0x1e6c00587c10f2e) (w 0x5c01782910136 0x38c175875c805f 0x195432c8271051a 0x9fc30980270052))) (q (q (w 0x2c3e0819903d2 0x5c148809b0f36 0x9f431a4027805e 0x94c2aa4029802e) (w 0x90c12d83f107be 0x4c4030804d098a 0x1406580170576 0x994335854f06e6)) (q (w 0x15140fc80290a8e 0x5c058854d004e 0x24017869d02c6 0xc4014807a8063) (w 0x4cc2ef4029804e 0x11dc22c832d0a8e 0xacc2a782ff0642 0x44c014808b0326)))) (q (q (q (w 0x5c004865901c6 0x1534013854503f2 0x5a004c0f1005e 0x1fdc12140298c6a) (w 0x153c095836b04f2 0x151c0e482650cd6 0xb40b1802900f6 0x185c32a81970ee2)) (q (w 0x151400b80f10012 0x26017854d004e 0xe7c2a382630295 0xdcc2a782ff0fce) (w 0x19a425383b10aae 0x1414c84530c52 0x138408181a30562 0x155404580b102c6))) (q (q (w 0x51c0cc8775032a 0x7e42a180170012 0xbc2a680270a8a 0x87c35382d68013) (w 0x284162844300a6 0x1dc07180b10342 0x8740f481ff0caa 0x151a016c02f002e)) (q (w 0x53c31a40318082 0xb201cc017016a 0x24417440098012 0x2601780170012) (w 0xcb2016c01700be 0xbfc2c883210c96 0x10fc0c1823503f2 0x1b3c36984230f2a)))))))) (q (q (q (q (q (q (q (w 0x3c404b808b0c9a 0x5c00487350886 0x206c017802d0326 0xb40c98009002e) (w 0x994306859e808b 0x1e541bd818303f2 0x14d436786d30846 0x11405480b10c72)) (q (w 0x24326802f01e2 0x1160168097002e 0x108c1bb81030009 0x2c440f86d30fa2) (w 0x22c004864d005e 0x5c0a3802d012e 0x16542c84047808a 0x77c2cf823505fe))) (q (q (w 0x1b4c211837b070e 0x22c004864d0eca 0x8cc0a3802d012e 0x6540b1802f002e) (w 0x1fd2026c047008a 0x130427987e108de 0x2022027c3310206 0x1d7c217821b0c52)) (q (w 0x13c421581a3039e 0x7040ad8017009e 0x68c04987e0809f 0x16d427584cf0662) (w 0x1434f81c1009e 0x5641bb814102b6 0x54096806906f6 0x8cc0ca8047009a)))) (q (q (q (w 0xbc00b8045028e 0x25c0458009004e 0x19140554009805a 0x18e41bd807d065a) (w 0x6c04580970a6a 0x5c05a80b10012 0x10c0468006802b 0xa6c3f38399003e)) (q (w 0x11540d682550e9a 0x118c230844b0cee 0x2ac132822505fe 0x18e406684df087e) (w 0x7e400b80ad0162 0x10c06440078002 0x1d343f382550732 0x9940fc822505fe))) (q (q (w 0x1c8c001401f8002 0x9440680190be2 0xaac004801b002e 0x19dc0d6801e804b) (w 0x33c23184610896 0x7e4112860d09f6 0x1d5c1ff401f84ca 0xb7c0b2820b0406)) (q (w 0x9404686470a42 0x175429884f30a22 0x7e4054801b003e 0xc641bd8007003a) (w 0x9e0048017016a 0x1444012803509ad 0x88c112822709e6 0x19a404a82cb018a))))) (q (q (q (q (w 0x114c202867708be 0x9c196845b08ae 0x2a400d819d04ca 0x5c05a837b000e) (w 0x902012c0010012 0x8a411d803b06c6 0xf3420080df00b2 0x20c10680f3083a)) (q (w 0xc6c0878085010e 0x19dc05380a50642 0x1154202844b0c16 0xc64404845b08ae) (w 0x9e00082ff03f2 0x56c12d81c50091 0x2fc0ac80050b9e 0x3426881b506ee))) (q (q (w 0x173407c80e900b6 0x3f4035819d0562 0x2d400484ed0a12 0xddc002400d802e) (w 0x36c0cd402d82be 0xddc083402f802e 0x173c00c802f01f2 0xb40e781c1038a)) (q (w 0x3f4004819d09a2 0x10c1a6402d802e 0x10741e6822904aa 0xc8418d810b01e6) (w 0x10bc321860308fa 0x34013808d005a 0x142427685c705fe 0x7401285270b82)))) (q (q (q (w 0x240ce837b000e 0x540fc8017016a 0x5c402d40078002 0x1e00b8015000e) (w 0x155400282b10ea1 0xa843d387cd057a 0x1f407881110886 0x7e418c801b0372)) (q (w 0x5c03d800909c2 0xe0748002801b 0x2340b2820b01ae 0x6420284c5006a) (w 0xb7c113845b0e06 0x191c29086e505c6 0x150c0fc819d002e 0x138400e85170a92))) (q (q (w 0x155200ac0010012 0x5c15880190006 0x5412e400389c2 0x13f400680030a42) (w 0x185c32a807b0a8e 0x2d405880a9000e 0x82003c017015a 0x6c2a6807b0032)) (q (w 0x1c00b80b50012 0x25c1be8056801b 0x2b40588032802b 0x1c0068015002e) (w 0x16c080854c801b 0x1f406e85350372 0x6c003800d02e2 0x2b405a80b10012)))))) (q (q (q (q (q (w 0x3c02d4007802e 0xdec0dc85bf06ee 0x1b4c2d780fd0046 0x2b400385450c36) (w 0x6c00b80b1016a 0x3611880078012 0x1a34007c6fd0c35 0x151400680170c7a)) (q (w 0xb9a00ac0090036 0x5c00a8091031e 0x1514006858d000e 0x3a00ac0090036) (w 0x3400a80690da6 0x2400d80170a8a 0xf4400381be801f 0x5c2c6801500d2))) (q (q (w 0x2400d8545001a 0x640a8800e8033 0x2400d8545002a 0x341708204801f) (w 0xe8200ac017025a 0x8d42948019844a 0x108c0ef82ff03f2 0x3c00380d9087e)) (q (w 0xcc401f401d8242 0x204c00e402582be 0x4b4006806106fa 0x7600a8017025e) (w 0x1c0048665002d 0x69c081843c804f 0x22c04887d10846 0x3ac1bb80cb000a)))) (q (q (q (w 0x5400e8021004e 0x5c0068125025a 0x3c00380090036 0xd7433a803c802b) (w 0x11642748395020a 0x7e414c87030182 0x6c2a6820906fe 0x25c04586650a86)) (q (w 0x63c30b82b30a9e 0xac400b80070196 0x76007800909c2 0x9e206867f039d) (w 0x151c17e874d090e 0x2400d819d00fa 0x6ec0e082b30a9e 0xb5a016c007002e))) (q (q (w 0x841ba802d064e 0x47408d8555003a 0x14c00981a7022a 0x199430b818f0252) (w 0x1c00d80170196 0x1fd2009c0090242 0xf5c0cf84a70c06 0x5c08183310116)) (q (w 0xac40038009033a 0x54009401d801e 0x1425386728027 0x67412883730c52) (w 0xb62a6800f0012 0x12012c0250989 0x1554012c02506e6 0x24095852b034e))))) (q (q (q (q (w 0x3c2a681f9002e 0x1bf40a78546805f 0x6c2a782ff0032 0x67c03081210012) (w 0x54009804b0c2e 0x3c0fc8007002e 0x4c030854d005e 0xf641604019802a)) (q (w 0x36403d802b0c32 0x1bf4348812b029e 0x150c004801b0042 0x4c0258617033e) (w 0x4e0038017002a 0x5c00986650031 0x92009c0070012 0xac4016863500c2))) (q (q (w 0xb1429581a70aaa 0x3c2a681f909c2 0x4c0df818f0cca 0x560048017000e) (w 0x18412a8027089d 0xdcc12180cb0442 0x63c0e080150292 0x240ce81bf037a)) (q (w 0x1c00b8013058a 0x56007854d03f2 0x3b435a80030081 0x5c0a7807b0a8e) (w 0x3c00380090036 0x38c065854f0a86 0xe0038017058a 0x6c00b814f0061)))) (q (q (q (w 0x153c00780070012 0x69c2aa82b10196 0x66c0b380030a56 0x4c162800f0dfa) (w 0x242708017000e 0x5a001c0150a9a 0x7240de400f837e 0x1ec1bc814e802b)) (q (w 0xc01080cb002a 0x6c007816f031e 0x240038013058a 0xdec01c4003802e) (w 0x6c2ef816f031e 0x5c00982c50012 0x36a00ac003000e 0x740e485a9034e))) (q (q (w 0xdf401184230a76 0x137c294837b0b3e 0xddc31e800507a2 0x6fc0de816f031e) (w 0x1c00b80130012 0xe00a8003001a 0x6440c6800d0219 0x1c00b80090006)) (q (w 0x5c14781ba800b 0xc0c68111000e 0x422006c0050012 0x3403d86b7027e) (w 0xc0c68005001e 0xe00b8009000e 0xa43a0808b0185 0xad412780610442))))))) (q (q (q (q (q (w 0x181424586430c52 0x7e41bb856b04b6 0x2c2af837d0ace 0x1600180170a7a) (w 0x18f431a807f0c39 0x14f400b837b016a 0xbac0d840078006 0x27c08182c70ade)) (q (w 0x138c003808b0022 0x141ae835f0ae2 0x15ac1be8567098e 0x2d41bd83770ad2) (w 0x5c29e800b0abe 0x2e412740058006 0x115c225860b0cee 0xddc2b5806d065a))) (q (q (w 0x15841bd8569044a 0x141be856703f2 0x5c29e800b0abe 0x1cc14140078006) (w 0xdf401b83770016 0x14f400b800505da 0x40c27140098006 0x1c004856f001b)) (q (w 0xddc2b5837d0ace 0xc29e800b0abe 0x342b54007802e 0x14f4005855f0ade) (w 0xddc004c003002e 0xdf4001853d0ace 0xe8a006c0030a7a 0x1d240f9400f8006)))) (q (q (q (w 0x86414182c902ea 0x3c1bd83770886 0x2c2ae800d02f2 0xc00282ed0a7a) (w 0x794252400d802e 0x19a41db824f0476 0x115c22982810896 0x4f40fc832d0082)) (q (w 0xdf4112856700da 0xdec1bb85690ad6 0x1c17683e50ac6 0x2c2af800d04ca) (w 0x142b080170a7a 0x61e780010006 0xddc004837d0acd 0x6001853d0002))) (q (q (w 0xc29e800b0709 0x123c3b44007802e 0x159c1988733096e 0x14f41bb856b06fa) (w 0x1e00380030ade 0x159c02081e10591 0xddc2b4803706fa 0x14f4005855f06f6)) (q (w 0xc00282ed0ac2 0x1c000808b002e 0x113c201806e8013 0x7c2208725017a) (w 0x23c051825b02be 0x158427184ff098e 0x15a4000855f0526 0xb242b3856b06f6))))) (q (w 0xaac1bb837d03e6 0x1417680370012 0xc29e800b000e 0x2e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h79 h80 h95 h112 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s1872345 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1792,Z3319,(R u1 Z11 1)⟩,⟨Z455,(R u34 Z2128 34),Z3805,Z455⟩,⟨Z963,Z2513,(R (R Z3945 u29 29) u78 78),Z963⟩,⟨(R u82 Z1319 82),Z2859,(R Z4060 u29 29),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z100 1),Z1852,Z3506,(R u1 Z100 1)⟩,⟨Z569,Z2205,Z3840,Z569⟩,⟨Z1023,(R (R Z2620 u55 55) u59 59),Z3991,Z1023⟩,⟨(R u32 Z1411 32),Z2946,Z4095,(R u32 Z1411 32)⟩⟩,⟨⟨(R u1 Z205 1),Z1929,Z3639,(R u1 Z205 1)⟩,⟨(R Z695 u16 16),(R Z2273 u76 76),(R (R Z3895 u72 72) u76 76),(R Z695 u16 16)⟩,⟨(R u82 Z1109 82),Z2693,(R Z4020 u23 23),(R u82 Z1109 82)⟩,⟨Z1500,Z2998,Z4125,Z1500⟩⟩,⟨⟨Z300,(R (R Z2060 u72 72) u103 103),Z3737,Z300⟩,⟨(R u82 Z902 82),Z2337,(R (R Z3922 u23 23) u76 76),(R u82 Z902 82)⟩,⟨Z1212,Z2757,(R Z4040 u27 27),Z1212⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3120 u123 123) u128 128),Z4152,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1798 u103 103),Z3333,(R u65 Z24 65)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u98 Z2154 98),Z3823,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z972 18),Z2539,(R Z3951 u78 78),(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),(R (R Z2883 u55 55) u64 64),(R Z4064 u29 29),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u39 Z1868 39),Z3555,(R u65 Z126 65)⟩,⟨Z618,(R (R Z2222 u111 111) u123 123),Z3860,Z618⟩,⟨Z1057,(R u119 Z2633 119),Z3998,Z1057⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z2960 u123 123) u125 125),Z4100,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1943 98),Z3683,(R u65 Z231 65)⟩,⟨(R u79 Z761 79),(R (R Z2300 u47 47) u61 61),(R (R Z3902 u29 29) u72 72),(R u79 Z761 79)⟩,⟨(R u82 Z1120 82),(R (R Z2721 u55 55) u61 61),(R Z4026 u23 23),(R u82 Z1120 82)⟩,⟨Z1535,Z3015,Z4129,Z1535⟩⟩,⟨⟨(R u79 Z340 79),Z2091,Z3756,(R u79 Z340 79)⟩,⟨(R u82 Z910 82),(R u112 Z2357 112),(R Z3927 u76 76),(R u82 Z910 82)⟩,⟨Z1264,Z2787,(R Z4045 u27 27),Z1264⟩,⟨(R u98 Z1732 98),(R (R Z3199 u61 61) u64 64),Z4156,(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1827 98),Z3388,(R u65 Z28 65)⟩,⟨(R u79 Z550 79),Z2170,Z3829,(R u79 Z550 79)⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2577 82) 98),(R Z3956 u78 78),(R u82 Z998 82)⟩,⟨Z1375,Z2897,Z4084,Z1375⟩⟩,⟨⟨(R u65 Z130 65),(R Z1899 u103 103),Z3615,(R u65 Z130 65)⟩,⟨(R u79 Z658 79),Z2233,Z3868,(R u79 Z658 79)⟩,⟨Z1069,Z2652,Z4007,Z1069⟩,⟨Z1478,Z2966,Z4116,Z1478⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3716,(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2323 u111 111) u125 125),(R Z3908 u72 72),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,(R u119 Z2729 119),(R Z4030 u23 23),Z1167⟩,⟨Z1659,(R (R Z3092 u59 59) u64 64),Z4141,Z1659⟩⟩,⟨⟨(R u1 Z420 1),Z2103,Z3786,(R u1 Z420 1)⟩,⟨Z917,(R u112 Z2369 112),(R Z3934 u76 76),Z917⟩,⟨Z1274,Z2802,(R Z4049 u27 27),Z1274⟩,⟨(R u98 Z1739 98),Z3221,Z4160,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1838 98),Z3488,(R u65 Z32 65)⟩,⟨(R u79 Z556 79),(R (R Z2195 u47 47) u59 59),Z3833,(R u79 Z556 79)⟩,⟨(R u82 Z1009 82),Z2594,(R Z3982 u23 23),(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),Z4091,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 Z1906 34),Z3620,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z664,(R u112 Z2255 112),Z3876,Z664⟩,⟨Z1076,Z2681,Z4014,Z1076⟩,⟨(R (R Z1495 u95 95) u125 125),Z2992,Z4120,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z255,(R u39 Z2017 39),Z3722,Z255⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2328 u111 111) u125 125),(R Z3914 u72 72),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),(R u119 Z2742 119),(R (R Z4034 u27 27) u29 29),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3112,Z4146,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2112,Z3799,(R u65 Z447 65)⟩,⟨Z951,(R u112 (R u80 Z2479 80) 112),(R Z3941 u78 78),Z951⟩,⟨Z1285,(R u127 (R u119 Z2843 119) 127),(R Z4055 u29 29),Z1285⟩,⟨(R u39 Z1763 39),(R (R Z3225 u125 125) u128 128),Z4164,(R u39 Z1763 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1793 u103 103),Z3323,(R u1 Z14 1)⟩,⟨Z460,(R u98 Z2145 98),Z3806,Z460⟩,⟨Z966,Z2525,(R Z3947 u78 78),Z966⟩,⟨(R u82 Z1323 82),Z2871,(R Z4061 u29 29),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z117 65),(R u39 Z1854 39),Z3517,(R u65 Z117 65)⟩,⟨Z574,(R (R Z2217 u111 111) u123 123),Z3841,Z574⟩,⟨(R (R Z1044 u23 23) u29 29),(R u119 Z2626 119),Z3992,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u32 Z1413 32),Z2948,Z4096,(R u32 Z1413 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1932 98),Z3674,(R u1 Z206 1)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2276,(R Z3899 u72 72),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1113 82),Z2694,(R Z4021 u23 23),(R u82 Z1113 82)⟩,⟨(R u32 Z1512 32),Z3003,Z4126,(R u32 Z1512 32)⟩⟩,⟨⟨(R u39 Z304 39),Z2064,Z3738,(R u39 Z304 39)⟩,⟨(R u82 Z906 82),Z2338,(R (R Z3923 u27 27) u76 76),(R u82 Z906 82)⟩,⟨Z1235,Z2763,(R Z4042 u27 27),Z1235⟩,⟨(R u34 Z1714 34),(R (R Z3122 u123 123) u128 128),Z4153,(R u34 Z1714 34)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1799,Z3335,(R u65 Z25 65)⟩,⟨Z512,(R u98 Z2157 98),Z3826,Z512⟩,⟨(R u18 Z974 18),(R u34 (R u18 Z2551 18) 34),(R Z3953 u78 78),(R u18 Z974 18)⟩,⟨(R u82 Z1332 82),(R (R Z2884 u55 55) u64 64),Z4081,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1886,Z3559,(R u65 Z127 65)⟩,⟨Z625,Z2223,Z3861,Z625⟩,⟨Z1058,(R u119 Z2639 119),Z4003,Z1058⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z2961 u123 123) u125 125),Z4101,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1948 98),Z3684,(R u65 Z232 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2302 u47 47) u61 61),(R Z3904 u72 72),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1126,(R (R Z2724 u55 55) u61 61),(R Z4027 u23 23),Z1126⟩,⟨(R (R Z1547 u78 78) u96 96),Z3016,Z4130,(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),Z2093,Z3763,(R u79 Z343 79)⟩,⟨(R u82 Z912 82),(R u112 Z2358 112),(R Z3929 u76 76),(R u82 Z912 82)⟩,⟨Z1265,Z2788,(R Z4046 u27 27),Z1265⟩,⟨(R u98 Z1735 98),(R (R Z3200 u61 61) u64 64),Z4157,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1828 98),Z3399,(R u65 Z29 65)⟩,⟨(R u79 Z551 79),Z2174,Z3830,(R u79 Z551 79)⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2583 82) 98),(R Z3957 u78 78),(R u82 Z1000 82)⟩,⟨Z1381,Z2904,Z4087,Z1381⟩⟩,⟨⟨Z139,(R Z1900 u103 103),Z3616,Z139⟩,⟨(R u79 Z659 79),(R u112 Z2250 112),Z3873,(R u79 Z659 79)⟩,⟨Z1071,Z2654,Z4008,Z1071⟩,⟨Z1479,Z2969,Z4117,Z1479⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3718,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2324 u111 111),(R Z3911 u72 72),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u119 Z1168 119),(R u119 Z2730 119),(R Z4031 u23 23),(R u119 Z1168 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3093 u59 59) u64 64),Z4142,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u1 Z423 1),Z2106,Z3787,(R u1 Z423 1)⟩,⟨(R (R Z938 u23 23) u27 27),(R Z2380 u78 78),(R Z3935 u76 76),(R (R Z938 u23 23) u27 27)⟩,⟨Z1277,(R u127 (R u119 Z2834 119) 127),(R Z4051 u29 29),Z1277⟩,⟨(R u98 Z1742 98),Z3222,Z4161,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1839 98),Z3489,(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z557 79),(R (R Z2196 u47 47) u59 59),Z3835,(R u79 Z557 79)⟩,⟨(R u82 Z1010 82),(R (R Z2615 u55 55) u59 59),(R Z3984 u27 27),(R u82 Z1010 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),Z4092,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u34 Z1910 34),Z3632,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R Z669 u78 78),Z2257,Z3877,(R Z669 u78 78)⟩,⟨(R u18 Z1083 18),Z2682,Z4016,(R u18 Z1083 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2994,Z4121,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z261,(R u39 Z2021 39),Z3724,Z261⟩,⟨(R u82 (R u65 Z864 65) 82),Z2329,(R Z3915 u72 72),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R Z2751 u125 125),(R Z4036 u27 27),Z1182⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3113,Z4147,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2114,Z3800,(R u65 Z449 65)⟩,⟨Z952,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3942 u78 78),Z952⟩,⟨Z1286,(R u127 (R u119 Z2847 119) 127),(R Z4057 u29 29),Z1286⟩,⟨Z1780,(R (R Z3226 u125 125) u128 128),Z4165,Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1794 u103 103),Z3325,(R u1 Z16 1)⟩,⟨Z471,(R u98 Z2148 98),Z3808,Z471⟩,⟨Z967,Z2537,(R Z3948 u78 78),Z967⟩,⟨(R u82 Z1325 82),(R (R Z2880 u55 55) u64 64),(R Z4062 u29 29),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u39 Z1866 39),Z3524,(R u65 Z118 65)⟩,⟨(R Z588 u16 16),(R (R Z2219 u111 111) u123 123),Z3847,(R Z588 u16 16)⟩,⟨Z1051,(R u119 Z2627 119),Z3996,Z1051⟩,⟨Z1424,Z2958,Z4098,Z1424⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1936 98),Z3680,(R u1 Z211 1)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2297 u47 47) u61 61),(R (R Z3900 u23 23) u72 72),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1115 82),Z2696,(R Z4023 u23 23),(R u82 Z1115 82)⟩,⟨(R u32 Z1516 32),Z3004,Z4127,(R u32 Z1516 32)⟩⟩,⟨⟨(R u39 Z307 39),Z2076,Z3739,(R u39 Z307 39)⟩,⟨(R u82 Z907 82),Z2339,(R (R Z3924 u29 29) u76 76),(R u82 Z907 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2781,(R Z4043 u27 27),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3177,Z4154,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 Z1815 34),Z3339,(R u65 Z26 65)⟩,⟨Z516,(R u98 Z2158 98),Z3827,Z516⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2557 18) 34),(R Z3954 u78 78),(R u18 Z985 18)⟩,⟨Z1369,(R u119 Z2888 119),Z4082,Z1369⟩⟩,⟨⟨(R u65 Z128 65),Z1887,Z3613,(R u65 Z128 65)⟩,⟨(R u79 Z656 79),Z2231,Z3863,(R u79 Z656 79)⟩,⟨Z1063,(R Z2644 u123 123),Z4005,Z1063⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2964 u123 123) u125 125),Z4102,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1955,Z3686,(R u65 Z233 65)⟩,⟨Z830,Z2307,(R Z3905 u72 72),Z830⟩,⟨(R u119 Z1162 119),(R (R Z2726 u55 55) u61 61),(R Z4028 u23 23),(R u119 Z1162 119)⟩,⟨(R (R Z1552 u78 78) u96 96),Z3017,Z4131,(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z2096,Z3765,(R (R Z349 u72 72) u103 103)⟩,⟨(R u82 Z914 82),Z2363,(R Z3930 u76 76),(R u82 Z914 82)⟩,⟨Z1268,Z2794,(R Z4047 u27 27),Z1268⟩,⟨(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),Z4158,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1836 98),Z3439,(R u65 Z30 65)⟩,⟨Z554,(R (R Z2191 u47 47) u59 59),Z3831,Z554⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2586 82) 98),(R Z3958 u78 78),(R u82 Z1007 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2911 u128 128),Z4089,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z146,(R Z1901 u103 103),Z3618,Z146⟩,⟨(R u79 Z660 79),Z2252,Z3874,(R u79 Z660 79)⟩,⟨Z1072,Z2673,Z4010,Z1072⟩,⟨Z1490,Z2972,Z4118,Z1490⟩⟩,⟨⟨Z244,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3719,Z244⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2325 u111 111) u125 125),(R Z3912 u72 72),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1171 119),(R u119 Z2738 119),(R Z4032 u23 23),(R u119 Z1171 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3094 u59 59) u64 64),Z4143,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),Z2109,Z3789,(R u65 Z443 65)⟩,⟨Z948,(R u112 (R u80 Z2474 80) 112),(R Z3936 u76 76),Z948⟩,⟨Z1280,(R u127 (R u119 Z2837 119) 127),(R Z4052 u29 29),Z1280⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3223,Z4162,(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1840 98),Z3500,Z88⟩,⟨Z558,Z2198,Z3837,Z558⟩,⟨(R u82 Z1011 82),(R (R Z2616 u55 55) u59 59),(R Z3986 u29 29),(R u82 Z1011 82)⟩,⟨Z1394,(R (R Z2935 u59 59) u61 61),Z4093,Z1394⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u34 Z1916 34),Z3633,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z680,(R u112 Z2261 112),Z3879,Z680⟩,⟨(R u82 Z1103 82),Z2690,(R (R Z4017 u23 23) u27 27),(R u82 Z1103 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2995,Z4122,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u112 Z2051 112),Z3733,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2335,(R (R Z3918 u76 76) u78 78),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1199 32),Z2753,(R Z4037 u27 27),(R u32 Z1199 32)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z3118 u123 123) u128 128),Z4148,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2115,Z3801,(R u65 Z450 65)⟩,⟨Z960,Z2488,(R (R Z3943 u23 23) u78 78),Z960⟩,⟨(R u18 Z1297 18),(R u127 (R u119 Z2850 119) 127),(R Z4058 u29 29),(R u18 Z1297 18)⟩,⟨Z1781,(R (R Z3227 u125 125) u128 128),Z4166,Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1795 u103 103),Z3331,(R (R u1 Z18 1) u2 2)⟩,⟨Z472,(R u98 Z2151 98),Z3809,Z472⟩,⟨Z970,Z2538,(R Z3950 u78 78),Z970⟩,⟨(R u82 Z1328 82),(R (R Z2881 u55 55) u64 64),(R Z4063 u29 29),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u39 Z1867 39),Z3553,(R u65 Z125 65)⟩,⟨(R Z590 u16 16),(R (R Z2221 u111 111) u123 123),Z3858,(R Z590 u16 16)⟩,⟨Z1052,(R u119 Z2632 119),Z3997,Z1052⟩,⟨Z1429,(R (R Z2959 u123 123) u125 125),Z4099,Z1429⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1937 98),Z3682,(R u65 Z225 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2299 u47 47) u61 61),(R (R Z3901 u27 27) u72 72),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1119 82),Z2700,(R Z4024 u23 23),(R u82 Z1119 82)⟩,⟨Z1533,Z3013,Z4128,Z1533⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z2083,Z3741,(R (R Z321 u15 15) u23 23)⟩,⟨(R u82 Z909 82),(R u112 Z2356 112),(R Z3926 u76 76),(R u82 Z909 82)⟩,⟨Z1262,Z2782,(R Z4044 u27 27),Z1262⟩,⟨(R u98 Z1730 98),(R (R Z3198 u61 61) u64 64),Z4155,(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1826 98),Z3341,(R u65 Z27 65)⟩,⟨Z521,(R u98 Z2160 98),Z3828,Z521⟩,⟨(R u18 Z986 18),(R u34 (R u18 Z2561 18) 34),(R Z3955 u78 78),(R u18 Z986 18)⟩,⟨Z1370,(R u119 Z2891 119),Z4083,Z1370⟩⟩,⟨⟨(R u65 Z129 65),Z1898,Z3614,(R u65 Z129 65)⟩,⟨(R u79 Z657 79),Z2232,Z3866,(R u79 Z657 79)⟩,⟨Z1064,Z2647,Z4006,Z1064⟩,⟨(R (R Z1446 u76 76) u96 96),Z2965,Z4114,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3688,(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2309,(R Z3907 u72 72),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1165 119),(R u119 Z2727 119),(R Z4029 u23 23),(R u119 Z1165 119)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3071,Z4132,(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z2102,Z3784,(R Z379 u16 16)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2367 112),(R Z3933 u76 76),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,Z2799,(R Z4048 u27 27),Z1273⟩,⟨(R u98 Z1737 98),Z3220,Z4159,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1837 98),Z3458,(R u65 Z31 65)⟩,⟨(R u79 Z555 79),(R (R Z2193 u47 47) u59 59),Z3832,(R u79 Z555 79)⟩,⟨(R u82 Z1008 82),(R u98 (R u82 Z2587 82) 98),(R Z3981 u23 23),(R u82 Z1008 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2912,Z4090,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z159,(R Z1904 u103 103),Z3619,Z159⟩,⟨Z663,(R u112 Z2254 112),Z3875,Z663⟩,⟨Z1074,Z2678,Z4012,Z1074⟩,⟨(R Z1494 u95 95),Z2991,Z4119,(R Z1494 u95 95)⟩⟩,⟨⟨Z249,Z2011,Z3721,Z249⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2326 u111 111) u125 125),(R Z3913 u72 72),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1174 119),(R u119 Z2739 119),(R Z4033 u23 23),(R u119 Z1174 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3096 u59 59) u64 64),Z4144,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2111,Z3791,(R u65 Z446 65)⟩,⟨Z949,(R u112 (R u80 Z2476 80) 112),(R Z3937 u76 76),Z949⟩,⟨Z1282,(R u127 (R u119 Z2841 119) 127),(R Z4054 u29 29),Z1282⟩,⟨Z1746,(R (R Z3224 u125 125) u128 128),Z4163,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1850,Z3505,(R u1 Z99 1)⟩,⟨(R Z562 u76 76),Z2200,Z3839,(R Z562 u76 76)⟩,⟨Z1021,(R (R Z2619 u55 55) u59 59),Z3990,Z1021⟩,⟨(R u32 Z1406 32),(R (R Z2938 u59 59) u61 61),Z4094,(R u32 Z1406 32)⟩⟩,⟨⟨Z194,(R u34 Z1917 34),Z3637,Z194⟩,⟨(R Z694 u16 16),(R u112 Z2266 112),Z3881,(R Z694 u16 16)⟩,⟨(R u82 Z1107 82),Z2691,(R (R Z4018 u23 23) u29 29),(R u82 Z1107 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2997,Z4123,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u112 Z2054 112),Z3735,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2336,(R Z3921 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1202 32),Z2755,(R Z4039 u27 27),(R u32 Z1202 32)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3119 u123 123) u128 128),Z4150,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2117,Z3803,(R u65 Z452 65)⟩,⟨Z961,Z2499,(R (R Z3944 u27 27) u78 78),Z961⟩,⟨(R u82 Z1316 82),(R u119 (R Z2855 u103 103) 119),(R Z4059 u29 29),(R u82 Z1316 82)⟩,⟨Z1782,Z3317,Z1782,Z1782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
