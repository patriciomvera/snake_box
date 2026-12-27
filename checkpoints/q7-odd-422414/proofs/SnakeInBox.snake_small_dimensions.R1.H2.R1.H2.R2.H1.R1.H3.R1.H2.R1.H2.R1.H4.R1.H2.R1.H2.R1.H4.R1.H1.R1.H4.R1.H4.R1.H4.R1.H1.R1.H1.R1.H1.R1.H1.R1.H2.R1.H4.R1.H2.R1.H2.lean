import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 933978) (lf 90119) (lf 90119)) (lf 1450033) (lf 118761685926038) (lf 3391803)) (node (lf 44533509398543) (lf 101167352135830) (lf 1843297) (lf 3441003)) (node (lf 50029725442059) (lf 1679561) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 8486285992611741450374) (lf 7583965261) (lf 2007261) (lf 11677810734))) (node (node (node (lf 1543626759) (lf 1876082) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 12013707411) (lf 101717107974297) (lf 125359560868002) (lf 3424627)) (node (lf 1286289) (lf 127008023044231) (lf 62129722499121) (lf 13087506460)) (node (lf 15637881001) (lf 132506252353737) (lf 3187075) (lf 136351656640566))) (node (node (lf 900812294115631238) (lf 92487031301390908245950482) (lf 9150562459341049888920) (lf 3424599)) (node (lf 47830433718291) (lf 1548349) (lf 1612345848116068390) (lf 3408255)) (node (lf 1466531) (lf 14564335817) (lf 1666395641519816786) (lf 1335354)) (node (lf 94569476931722) (lf 118211795902611) (lf 3162395) (lf 1597530))) (node (node (lf 95118293082253) (lf 12685090997) (lf 12839352759550854397980) (lf 3490145)) (node (lf 12282159239) (lf 175930450837552) (lf 108807456308923179341512744) (lf 123154966773776)) (node (lf 56628540153895) (lf 7315529805) (lf 66528305946681) (lf 16107044899)) (node (lf 15906349229) (lf 14832836821) (lf 3408175) (lf 16644595832)))) (node (node (node (node (lf 9518817198302440800262) (lf 126458870415456) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7583703087) (lf 53332287348821) (lf 3277117)) (node (lf 10035389090457605734408) (lf 3825655861) (lf 12987084341976450695256) (lf 3178861)) (node (lf 10404368996933625331722) (lf 1876173) (lf 62129722712141) (lf 15369175064)) (node (lf 3825541159) (lf 5436416017) (lf 16443613405) (lf 12214288438))) (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 1080961229026295952) (lf 136904298930391) (lf 3342663)) (node (lf 14161207443) (lf 136901614280857) (lf 893029) (lf 3277173)) (node (lf 1843345) (lf 1035945575395639430) (lf 13577380161132188794928) (lf 10469810204)) (node (lf 32438747504683) (lf 1008921229187940496) (lf 3449251) (lf 737338))) (node (node (lf 5033287691) (lf 1482805) (lf 12765570287955625001034) (lf 3211609)) (node (lf 47832446984211) (lf 33539064504349) (lf 127558852821158) (lf 3539327)) (node (lf 1417379) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 1597603)) (node (lf 4094009387) (lf 1744981) (lf 3178789) (lf 1876035))) (node (node (lf 1140973579) (lf 9002857885867424759956) (lf 15101305037) (lf 3342691)) (node (lf 7896026202252887867526) (lf 680003) (lf 132506789404873) (lf 9664544784)) (node (lf 56628540137479) (lf 14832771277) (lf 13872528070710125068344) (lf 16643981347)) (node (lf 26941189316623) (lf 48934106587207) (lf 3162419) (lf 15369683030)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (lf 3288670225) (lf 53332287348761) (lf 3473729)) (node (lf 3422724115) (lf 66524279136297) (lf 15101305041) (lf 3285391)) (node (lf 1286173) (lf 5839069255) (lf 16175177933) (lf 10201481240)) (node (lf 7046897705) (lf 62128917192781) (lf 25636634718) (lf 12214550582))) (node (node (node (lf 11208351879) (lf 933994) (lf 11208351879) (lf 11208351879)) (lf 63225610018867) (lf 136904298930389) (lf 3457359)) (node (lf 7748434236364146507923) (lf 1116994424494424216) (lf 1941733) (lf 3375481)) (node (lf 15100747921) (lf 7047028807) (lf 132507057660081) (lf 131951865233436)) (node (lf 58827831894059) (lf 63227757764691) (lf 3383707) (lf 15435874362))) (node (node (lf 9597722763) (lf 7852171315) (lf 1810525) (lf 3473755)) (node (lf 100615582834835) (lf 12685058205) (lf 1908841) (lf 10939924496)) (node (lf 1876137) (lf 7181262859) (lf 13724904574675183108148) (lf 1335386)) (node (lf 3288702989) (lf 6241853525) (lf 3309861) (lf 15436636262))) (node (node (lf 9961448974183116652550) (lf 1396146674501828646) (lf 14832738461) (lf 3457383)) (node (lf 48932092846089) (lf 1728707) (lf 136905372803273) (lf 85772107743256)) (node (lf 100617059377319) (lf 5436432455) (lf 136905641107641) (lf 11677491246)) (node (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3408183) (lf 14362230870)))) (node (node (node (node (lf 1335443) (lf 1876074) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 53332287332377) (lf 3178821)) (node (lf 5570224147) (lf 3825541145) (lf 63229100089443) (lf 3506545)) (node (lf 1269903) (lf 6912794631) (lf 1080994217999302828) (lf 95667980976156)) (node (lf 15637749927) (lf 62128917192721) (lf 8657969249) (lf 126456051843126))) (node (node (node (lf 13356032135) (lf 16643981426) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 123709622395033) (lf 3277139)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 57731273252903) (lf 3219847)) (node (lf 417827) (lf 5973286921) (lf 132506990543024) (lf 11678277678)) (node (lf 90068884478223274941366282) (lf 50033618214931) (lf 3522833) (lf 16643981370))) (node (node (lf 11476885643) (lf 7852236853) (lf 51133398294557) (lf 3277149)) (node (lf 118209782161559) (lf 175925887434800) (lf 66527500755017) (lf 9664225296)) (node (lf 1026919682631073954) (lf 5436448843) (lf 1117027413064843444) (lf 15435874339)) (node (lf 12684992683) (lf 14564368595) (lf 3162411) (lf 16107724912))) (node (node (lf 11745239183) (lf 101717107957927) (lf 794719) (lf 3228009)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 127005875364007) (lf 1504253957957533710) (lf 136905573990584) (lf 123156980039726)) (node (lf 96768768688294) (lf 119311441748167) (lf 3522871) (lf 1876058))))) (node (node (node (node (node (lf 155655) (lf 16643981402) (lf 155655) (lf 155655)) (lf 3288719405) (lf 118761685827734) (lf 3473723)) (node (lf 44533509398541) (lf 101167352037526) (lf 53332555800657) (lf 3457387)) (node (lf 50031738724379) (lf 1745097) (lf 1630362445917274154) (lf 10201284632)) (node (lf 8486322021408760414342) (lf 5436448785) (lf 2007229) (lf 131953073193006))) (node (node (node (lf 2617368583) (lf 16643981413) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 123709622509781) (lf 3342661)) (node (lf 14161191059) (lf 136901614297269) (lf 1876069) (lf 3506547)) (node (lf 1843357) (lf 1035945575462789314) (lf 62129454063665) (lf 117658213859356)) (node (lf 15637749897) (lf 123709085524113) (lf 3293443) (lf 548922))) (node (node (lf 1138699) (lf 100617462112403) (lf 9150593986187708924056) (lf 3473751)) (node (lf 30238247673863) (lf 4094124085) (lf 1612345298024710182) (lf 3441023)) (node (lf 1859747) (lf 15638077641) (lf 1666395641519816754) (lf 548899)) (node (lf 95668988559498) (lf 117661972979906) (lf 3375389) (lf 15033172035))) (node (node (lf 774704907479523466) (lf 12416622741) (lf 12839366271999003951132) (lf 3514795)) (node (lf 14429642887) (lf 1597507) (lf 108807751456828358694338600) (lf 9664503824)) (node (lf 30239724199943) (lf 5436448781) (lf 66527500640313) (lf 16107462768)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 3457327) (lf 14362034262)))) (node (node (node (node (lf 1138823) (lf 15033253984) (lf 1138823) (lf 1138823)) (lf 62125695688721) (lf 48934106603545) (lf 3350935)) (node (lf 14026940559) (lf 3825655849) (lf 12987084341976450695248) (lf 3244397)) (node (lf 10537361555) (lf 1876181) (lf 62129722712109) (lf 126454038577176)) (node (lf 7046766631) (lf 7584096337) (lf 16443482301) (lf 12214362166))) (node (node (node (lf 4765048839) (lf 15435972710) (lf 4765048839) (lf 4765048839)) (lf 1080961228892078224) (lf 123709622509721) (lf 3359055)) (node (lf 12013756563) (lf 136901614182553) (lf 958565) (lf 3309941)) (node (lf 10537345169) (lf 1646665) (lf 13577380161131920359472) (lf 15369207836)) (node (lf 58827026571307) (lf 1080978823225868432) (lf 3482023) (lf 15033172026))) (node (node (lf 2885902347) (lf 3825639475) (lf 12765570287955625000986) (lf 3359067)) (node (lf 47832446984199) (lf 4094074909) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 1482915) (lf 6107537483) (lf 2007157) (lf 14362001443)) (node (lf 3020251149) (lf 5973385299) (lf 3195173) (lf 1597541))) (node (node (lf 25839664226311) (lf 1499191) (lf 123709890863261) (lf 3359079)) (node (lf 1253401) (lf 811075) (lf 132506789404841) (lf 131951059927056)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 13872528070709319761976) (lf 16644333688)) (node (lf 1360113478899417126) (lf 48934106587159) (lf 3195187) (lf 126458199326806)))) (node (node (node (node (lf 1204363) (lf 15435874405) (lf 1204363) (lf 1204363)) (lf 7583703081) (lf 48934106505241) (lf 3506497)) (node (lf 5570207763) (lf 66524279136281) (lf 15101272273) (lf 3375473)) (node (lf 10478164998020038606868) (lf 6912811079) (lf 16175177901) (lf 136349643374616)) (node (lf 11879653543) (lf 53331750395921) (lf 8658034801) (lf 123157516910646))) (node (node (node (lf 13355835527) (lf 16643981418) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 123709622493337) (lf 3490127)) (node (lf 10182981059645284720658) (lf 33539064487979) (lf 2007269) (lf 3424633)) (node (lf 123155772539024) (lf 5973352521) (lf 132506789224625) (lf 10469916700)) (node (lf 58827026554891) (lf 63228026200147) (lf 3293449) (lf 868410))) (node (node (lf 10403029131) (lf 4094107701) (lf 53332555817045) (lf 3490139)) (node (lf 12282175639) (lf 12684992669) (lf 66528037642343) (lf 95667175669776)) (node (lf 1482925) (lf 58829979607051) (lf 13724918087123332661300) (lf 15033172003)) (node (lf 7315267629) (lf 7852466261) (lf 3326245) (lf 868419))) (node (node (lf 9731956875) (lf 1396146674501828630) (lf 1008927826794610844) (lf 3506535)) (node (lf 10268893333) (lf 1859779) (lf 136905372803241) (lf 10200834072)) (node (lf 127005338443943) (lf 5436399631) (lf 136904835801273) (lf 13087653934)) (node (lf 97318524510375) (lf 12617996333166656897046) (lf 3424567) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 16107044965) (lf 1597587) (lf 1597587)) (lf 97318524493969) (lf 66526963769417) (lf 3195205)) (node (lf 3422773267) (lf 8120639529) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 1237135) (lf 56630687883271) (lf 1974385) (lf 100066027552796)) (node (lf 12416589993) (lf 132506252353741) (lf 1056881) (lf 12214681654))) (node (node (lf 9740205152083657170950) (lf 63225610002451) (lf 136904298930329) (lf 3293523)) (node (lf 954862087519273109) (lf 1414163272303001626) (lf 56631493189671) (lf 3416479)) (node (lf 811043) (lf 14027399367) (lf 132506722107568) (lf 12214255651)) (node (lf 90068884532266470469812234) (lf 63227757748243) (lf 3277077) (lf 14362001475))) (node (node (lf 13624369291) (lf 12416622771) (lf 51133398229021) (lf 3318163)) (node (lf 12282159251) (lf 1441222253529727024) (lf 66527500754985) (lf 13087408144)) (node (lf 1368103) (lf 6241755211) (lf 2039929) (lf 15436374118)) (node (lf 15906218155) (lf 14832804051) (lf 3244331) (lf 933955))) (node (node (lf 11745222795) (lf 101717107859607) (lf 6376087639) (lf 3309929)) (node (lf 1269787) (lf 1646787) (lf 59930565173291) (lf 10201022488)) (node (lf 127005338427527) (lf 1504253957554880526) (lf 136904768684216) (lf 11677769774)) (node (lf 96768768688270) (lf 119311441649815) (lf 3211577) (lf 15435874394))))) (node (node (node (node (node (lf 548871) (lf 15033213024) (lf 548871) (lf 548871)) (lf 3288719401) (lf 118211594469526) (lf 3506491)) (node (lf 10035389090457605750796) (lf 100617260679318) (lf 70925010313297) (lf 3506539)) (node (lf 50031738707987) (lf 1876169) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 1384489) (lf 6510223433) (lf 1941725) (lf 11677876270))) (node (node (node (lf 4764852231) (lf 16644874360) (lf 4764852231) (lf 4764852231)) (lf 797232803100295312) (lf 136903762043093) (lf 3162439)) (node (lf 10403111059) (lf 136901614297257) (lf 827491) (lf 3178869)) (node (lf 1253521) (lf 963880284776317062) (lf 13577380161132188991568) (lf 10469720092)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 3326211) (lf 1597498))) (node (node (lf 1812062219) (lf 98968060313746) (lf 51133398278219) (lf 3490135)) (node (lf 47830433718279) (lf 4094124077) (lf 128108608413863) (lf 3473791)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 1666395641519685682) (lf 1597475)) (node (lf 1417261) (lf 116562394103954) (lf 3490077) (lf 15033983072))) (node (node (lf 918820095555379338) (lf 16443187381) (lf 15101305045) (lf 3539297)) (node (lf 14429905047) (lf 581699) (lf 108807751488355205353373736) (lf 15369109520)) (node (lf 56628540203047) (lf 7315628109) (lf 13872528070710125199448) (lf 933923)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3506479) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 3288702993) (lf 53332287348809) (lf 3375425)) (node (lf 14027202705) (lf 3825655833) (lf 12987084341976450662480) (lf 3309933)) (node (lf 10537361547) (lf 1026937276964864194) (lf 13429720636300764741676) (lf 10201415704)) (node (lf 3825606697) (lf 6510223377) (lf 134156258083004) (lf 13087719478))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 136903762043081) (lf 3408207)) (node (lf 14161240211) (lf 833265998702641304) (lf 1876195) (lf 3342709)) (node (lf 15100780697) (lf 5436416071) (lf 132507057856721) (lf 126454307012636)) (node (lf 58827831877675) (lf 1728595) (lf 3514795) (lf 827450))) (node (node (lf 5033385995) (lf 4094074931) (lf 12765570287955624935450) (lf 3391835)) (node (lf 10256632912558071889926) (lf 4094009373) (lf 127558852591782) (lf 85771570872336)) (node (lf 1417385) (lf 7181393995) (lf 66528306159701) (lf 14362632278)) (node (lf 7315234859) (lf 6241820755) (lf 3227941) (lf 1876163))) (node (node (lf 1140973575) (lf 31339772796967) (lf 15101304989) (lf 3408231)) (node (lf 48932092846103) (lf 1630403) (lf 136904835915977) (lf 9664610320)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 136905641238745) (lf 100067235512366)) (node (lf 1360113478899417102) (lf 48934106488855) (lf 3326259) (lf 14362165334)))) (node (node (node (node (lf 1335435) (lf 15436914790) (lf 1335435) (lf 1335435)) (lf 7583703057) (lf 66526426882073) (lf 3522881)) (node (lf 1812127763) (lf 3825639449) (lf 123709823844560) (lf 3457393)) (node (lf 10478164998020038606860) (lf 6912925767) (lf 132507057627309) (lf 10469269532)) (node (lf 12416524455) (lf 62128917192777) (lf 8658034785) (lf 12214640694))) (node (node (node (lf 11208417415) (lf 16107061360) (lf 11208417415) (lf 11208417415)) (lf 63225475784723) (lf 136903762026649) (lf 3539279)) (node (lf 99516339658901) (lf 33539064422427) (lf 1892455) (lf 3449251)) (node (lf 319523) (lf 7047094345) (lf 132506990739664) (lf 136349911810076)) (node (lf 58827831861259) (lf 63227623530515) (lf 3326223) (lf 16107044922))) (node (node (lf 10403045515) (lf 3825639445) (lf 53332555817037) (lf 3539291)) (node (lf 14429659287) (lf 103915929829532) (lf 62129454243913) (lf 100065222246416)) (node (lf 1876141) (lf 13624688778) (lf 16712114389) (lf 15033720928)) (node (lf 7315365933) (lf 5973385237) (lf 3162407) (lf 1597546))) (node (node (lf 96216999387275) (lf 1396146674501730326) (lf 6510338139) (lf 3539303)) (node (lf 12416393367) (lf 630851) (lf 8855486620552901755048) (lf 10939990040)) (node (lf 127005875314855) (lf 1504253957957566534) (lf 136905574121688) (lf 117659421818926)) (node (lf 97318524477583) (lf 12617996333166656798742) (lf 3473719) (lf 15033172058)))) (node (node (node (node (lf 873787397950750854) (lf 16108003440) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030849705) (lf 53332287234073) (lf 3227973)) (node (lf 5570256915) (lf 8120639513) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 10335993998) (lf 98531217821732469624815622) (lf 62129722695761) (lf 10469457948)) (node (lf 15637815465) (lf 123709085556881) (lf 1056865) (lf 131953610063926))) (node (node (lf 92918464454791) (lf 63225878437907) (lf 136903761928345) (lf 3359063)) (node (lf 1237015) (lf 1414163272302936090) (lf 1612345848116297798) (lf 3359103)) (node (lf 1368227) (lf 14564270279) (lf 1085497268139327664) (lf 12215148598)) (node (lf 96218878664843) (lf 63228026183699) (lf 3162391) (lf 14362894422))) (node (node (lf 15944059559947) (lf 12685058227) (lf 53332555767837) (lf 3375457)) (node (lf 14429642899) (lf 175930450870328) (lf 66528037642313) (lf 117657408552976)) (node (lf 30239724216359) (lf 7315497035) (lf 66528306077785) (lf 868387)) (node (lf 12685025453) (lf 16443416787) (lf 3309867) (lf 1597554))) (node (node (lf 11745222791) (lf 828762948696850582) (lf 778331) (lf 3342697)) (node (lf 32437539397651) (lf 1679555) (lf 59930564976683) (lf 10201096216)) (node (lf 127005875298439) (lf 1712209) (lf 1121530463204868280) (lf 15369355310)) (node (lf 96768768655502) (lf 118211661586583) (lf 3326265) (lf 868442))))) (node (node (node (node (node (lf 548883) (lf 15369764960) (lf 548883) (lf 548883)) (lf 3288719377) (lf 1777753) (lf 3522875)) (node (lf 10035389090457605750792) (lf 1515577) (lf 106390194929471084095537232) (lf 3539307)) (node (lf 50031738707979) (lf 1745101) (lf 1941613) (lf 10201374744)) (node (lf 3288670247) (lf 7583965257) (lf 1941693) (lf 136351119769646))) (node (node (node (lf 2617434119) (lf 15435907174) (lf 2617434119) (lf 2617434119)) (lf 1080961229026328720) (lf 123709622509769) (lf 3211591)) (node (lf 12013723795) (lf 136901614297241) (lf 860261) (lf 3228021)) (node (lf 1843353) (lf 1035937878814244998) (lf 13577380161132188991536) (lf 123155772080156)) (node (lf 1400875) (lf 132506252353681) (lf 3350935) (lf 14362001466))) (node (node (lf 2885804043) (lf 100067571941522) (lf 51133398278171) (lf 3539287)) (node (lf 47832447000599) (lf 4094124061) (lf 127558852821190) (lf 3506559)) (node (lf 1384611) (lf 15638012041) (lf 13651113095330339110962) (lf 1335363)) (node (lf 3288703019) (lf 117661905731730) (lf 3522845) (lf 827459))) (node (node (lf 1171471) (lf 12685058197) (lf 123709890928797) (lf 3162467)) (node (lf 118209782145159) (lf 614467) (lf 136905372803303) (lf 126453501706256)) (node (lf 56628003266567) (lf 6241755149) (lf 13872528070710125199416) (lf 1335410)) (node (lf 26941189349415) (lf 1761367) (lf 3522863) (lf 14362124374)))) (node (node (node (node (lf 1335431) (lf 15033319520) (lf 1335431) (lf 1335431)) (lf 7583703085) (lf 66526963769431) (lf 3440961)) (node (lf 1204243) (lf 8120639543) (lf 15101305049) (lf 3342701)) (node (lf 85772310036618) (lf 1630279) (lf 13429734148748914294828) (lf 131951596797976)) (node (lf 7046832169) (lf 7583965201) (lf 1056863) (lf 117659958689846))) (node (node (node (lf 10134610055) (lf 16107044970) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 136903762043033) (lf 3440975)) (node (lf 14161436819) (lf 1116994424628740264) (lf 1908965) (lf 3252619)) (node (lf 15100780689) (lf 5973286983) (lf 132507057856689) (lf 10469851164)) (node (lf 32438747488267) (lf 50033618231379) (lf 3547567) (lf 1876026))) (node (node (lf 5033517067) (lf 3557187605) (lf 12765570287405265141786) (lf 3440987)) (node (lf 10256777027746147745798) (lf 11658617006051033448476) (lf 127008761233574) (lf 9663963152)) (node (lf 1482921) (lf 6107521035) (lf 66528306159669) (lf 737315)) (node (lf 4094042157) (lf 7852433491) (lf 3260709) (lf 15435874371))) (node (node (lf 3154255887) (lf 31339772698647) (lf 14832803997) (lf 3424615)) (node (lf 48932092846101) (lf 1663171) (lf 136904835915945) (lf 136349106503696)) (node (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 136905641238713) (lf 11677417518)) (node (lf 1360113478899384334) (lf 47834326425623) (lf 3359031) (lf 131955757547606)))) (node (node (node (node (lf 1597579) (lf 868453) (lf 1597579) (lf 1597579)) (lf 97318524526737) (lf 66526963769429) (lf 3547567)) (node (lf 3422740499) (lf 8120639541) (lf 1859683) (lf 3482023)) (node (lf 8117414155484147122316) (lf 5839052807) (lf 15906480301) (lf 10940022812)) (node (lf 11342766217) (lf 53331750363153) (lf 1056889) (lf 15369420854))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 136904298930377) (lf 3162451)) (node (lf 810733705035423890) (lf 32439015923739) (lf 57731273482279) (lf 3187075)) (node (lf 352291) (lf 7047159881) (lf 132506990739632) (lf 11677319203)) (node (lf 90067113590792198824411146) (lf 63228026216531) (lf 3490065) (lf 933946))) (node (node (lf 11476787339) (lf 7852204085) (lf 53332555816989) (lf 3244381)) (node (lf 100615582834823) (lf 4094107697) (lf 62129454243881) (lf 9664151568)) (node (lf 1876149) (lf 1679437) (lf 16712114357) (lf 1876003)) (node (lf 11879686315) (lf 7852499029) (lf 3211559) (lf 16107044931))) (node (node (lf 9731956871) (lf 1396146124410372118) (lf 6510338135) (lf 3211625)) (node (lf 14564139161) (lf 696387) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 100617059360903) (lf 1504253957957566478) (lf 136905574121656) (lf 11677679662)) (node (lf 96218744414351) (lf 12617996332616565440534) (lf 3506487) (lf 827482)))) (node (node (node (node (lf 2617319431) (lf 933989) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 66526963769369) (lf 3260741)) (node (lf 5570453523) (lf 94300641405253634983526424) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 1286297) (lf 127008023060679) (lf 62129722695729) (lf 10469531676)) (node (lf 12416524425) (lf 132505178579089) (lf 3162371) (lf 12214747190))) (node (node (lf 756688309946753158) (lf 92484965266054652776169490) (lf 8265118743802991411352) (lf 3408215)) (node (lf 30238247673875) (lf 1414162721943142426) (lf 1612345848116297766) (lf 3383707)) (node (lf 1400995) (lf 15638012103) (lf 64329148555347) (lf 475171)) (node (lf 95669055742114) (lf 102157552558725185994768402) (lf 3293463) (lf 737347))) (node (node (lf 42333143965709) (lf 16443154611) (lf 53332555702301) (lf 3440993)) (node (lf 118209782145171) (lf 175930450870320) (lf 66528037642281) (lf 9664413712)) (node (lf 56628003282983) (lf 6241787981) (lf 66528306077753) (lf 1335402)) (node (lf 15906250925) (lf 14295916693) (lf 3359023) (lf 16643981379))) (node (node (lf 783705509597364358) (lf 101167352135846) (lf 778327) (lf 3391851)) (node (lf 50029725442067) (lf 1745091) (lf 1630362445917470794) (lf 13087473688)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 2007277) (lf 126455514972206)) (node (lf 96218677297294) (lf 118761685926086) (lf 3359035) (lf 16107044954))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ee370820b0ef1 0x20f610a82090da5 0x20fe1c5847906e9 0x210617282eb0979) (w 0x210e09a813b097d 0x19aa422c3410619 0x134c408466b8d7e 0x107c38548479012)) (q (w 0x212e35f860c9093 0x20dc406841f0e1d 0x18562d78614909b 0x212641688491011) (w 0x183c427c6b50d65 0x214e170856710a3 0x177a42ac21505c1 0x1ad432f48578d7e))) (q (q (w 0x197e2b4848d0d66 0x1642359c4d30ac9 0x19722d8c5b10d7a 0x1afc35e48598d7e) (w 0x21762c8865d10b7 0x1afc2ff485f891a 0x20a41cc86e68bff 0x19c62d5867090c3)) (q (w 0x216c35848638986 0x177a432c59110b7 0xa1c14045df9096 0x21a60cc84f890cf) (w 0x1af4435c6bf0d25 0x21be2c8852b10db 0x143430e86af0d15 0x198c2db450d85f2)))) (q (q (q (w 0x21c60b281ea8b6f 0x1cc2439c20905c1 0x164243ac7ff08ae 0x16bc36448778d8e) (w 0xb1c39848798b22 0x21f605e828090f7 0x7b243fc3990919 0x158c29548818362)) (q (w 0x1a4c170848d0ac7 0x17a2441c60d0cba 0x51412085c90d6e 0x17a6072811c8483) (w 0x13da442c28f04e1 0x14da262c33f098a 0x100a443c53b06d6 0xc9a444c33b0682))) (q (q (w 0x17fc306488b8676 0x223e2738536911b 0x15ea448c1790991 0x1d3400e4893885e) (w 0x1ec00e48958f7a 0x1db63b6878d0e7a 0x184c44bc6630cc1 0x226e34b86309133)) (q (w 0x18ca44ec43b0af9 0x17962f286338cc6 0x192a2d4c5a90be5 0x192e32e85f38d7e) (w 0x18022d6c5ad0c09 0x16b432946058d76 0x227e2ce87aa8b5b 0x72450c59d0fe9))))) (q (q (q (q (w 0x723a8c7c10ea2 0x723aac7550f8a 0x173a3a0c7a50e82 0x2cc0a285bb0d22) (w 0xbe42d386228167 0x1b0c2c845bb8ba6 0x21e643c85f88d87 0x11a4451c4650619)) (q (w 0x11f423f87e2914b 0x22a62d585e2914f 0x17ba455c61103de 0x22b630685ef8d7e) (w 0x18f2320c6b50c81 0x7231ec6b10d7e 0x1b1239ec78d0e7a 0x178e2c885e30d2e))) (q (q (w 0x16bc2f348af83de 0x22c6320862e8bcf 0x22ce3c7828f0fe5 0x1e8245ac1790509) (w 0x22de3c9878f081e 0x204245cc42f0af1 0x172a45dc793051e 0x17ee0a285fb0d72)) (q (w 0x1d363f4874d02b1 0x174a45ec61905f1 0x188c2d3c1450b4e 0xb7a2e9c2f904aa) (w 0x50414248bf9132 0x1ec08e48c1827a 0xbb417884049187 0x197435f862a918b)))) (q (q (q (w 0x232635d864c918f 0xe6c24a48cb8c7e 0x155427888a5061a 0x1fca466c5790af6) (w 0x144429c48cf8b2e 0x16742cb881091a3 0x2356338864291a7 0x1ad431748d78982)) (q (w 0x236e1db87fa91b3 0x212c35e48dd9056 0x1cb2425c59105be 0x1eda46fc7b1058e) (w 0x133a470c733058e 0x1302471c2ed05e6 0x17ec14f48e589a6 0x1dcc00e45fb9046))) (q (q (w 0x230400e47398e72 0x202a473c8c51183 0x222c29d48e98932 0x23b61e0840091d7) (w 0x13da0c0c13d0301 0x23be29c85370686 0x15da363c6630d8d 0x14ea478c4af0966)) (q (w 0x1a52479c341068a 0x103c3c348f58b56 0x81c17048f78eea 0x81c45582e091f3) (w 0x1ad435048ab8b1e 0x23f623e87f491f7 0x89234ec6bf0d39 0x5943fd46bf8336)))))) (q (q (q (q (q (w 0x1aec2f848ff8f22 0x240e358856a9203 0x241616e888d0575 0x1724483c6b70b3d) (w 0x6cc484c1450012 0x15342b441b38356 0x243620f85689217 0x14e2487c6bb0d3d)) (q (w 0x6c40f849118402 0x1a7c35d866c9227 0x245614788328d3f 0x245e0f685df05bd) (w 0x167e2d0859f0011 0x1c4a2d0c1d70381 0xaf248cc28d051e 0x6c43c3491b911a))) (q (q (w 0x11e447e491d8f72 0x16be2d7860691fb 0x472303c2931219 0xa3c170490d817a) (w 0x2486269856a923f 0x1842315c86b0c55 0xb1c48245ab8b56 0x16ac34a486b8b1e)) (q (w 0x1a5611c886a8b57 0x1522435c28f0fc1 0xf8c2ac49058472 0xb7445682729247) (w 0x249634b8682915b 0x249e0ec81dd03f5 0xaea494c19303f5 0x6c4281492b8472)))) (q (q (q (w 0x19fe35d867e925b 0x1ad4340492f8be2 0x1a862a084ff0d42 0x14d2498c5af0571) (w 0x80429d493389d2 0x18de35b8636926b 0x1baa42ac58f10a9 0x82449bc783040e)) (q (w 0x20f449b493983ca 0x24862c78920926f 0x19ba49dc4d10ae9 0xe420246b58d6a) (w 0x54c115493d806a 0x14e40ce84f6927f 0x109c18649418a6a 0x77416a49438846))) (q (q (w 0x251e21b830c928b 0x2442326c9010c99 0x8b414249018a0e 0x25260a682b09223) (w 0x89e114814d044d 0x15d2114c19b0559 0x13442bd494b8a96 0x13d24a7c287129b)) (q (w 0x25462ba85790342 0x6024a9c9250a05 0x25561428281032a 0x1bd637f86f50039) (w 0x1fe24abc47d0ea1 0x241c30c495988fa 0x200a30cc2f90012 0x51c00e490788fa))))) (q (q (q (q (w 0x256e1d0830c828f 0x1c0a4aec47d0f21 0x16ec0a2495f88fa 0x1f8c08187228b77) (w 0x258e19e832492c3 0x1a6245fc8bf0911 0x6842bc46998cc6 0x90c14049658aea)) (q (w 0x164442d856892cf 0x25a642e848890b7 0x11244b5c8c90d81 0x1934139496d8b22) (w 0x19361db82390896 0xd2e1a5834f0c31 0xd3e1a1833b0999 0xeaa4b7c4290801))) (q (q (w 0xc1c1818495025e 0x141415b854892e3 0x25d6273853a92e7 0xebe1dc83af0c31) (w 0x25de21c84330619 0x8044bcc4d10a75 0x25ee14e82e10ad6 0x256a4a3c431128d)) (q (w 0x1a5c328495b8736 0x141422486838d06 0x6f40ac497d869a 0x25fe0bd8173003a) (w 0x23cc29b85150619 0x24a649481fe9303 0x192e225864b0911 0x194c2a086630d45)))) (q (q (q (w 0x1bdc14e856a9307 0x198634c8660930b 0x9ca34cc38b0915 0x231c1ba487990f2) (w 0x1b142c84987891a 0x18c631886970d8b 0x132234bc38b0a49 0x12324c4c17509d6)) (q (w 0x1b1c322498b870a 0x1b042c846c78b22 0x188e31182f88d83 0x121a4c6c52d0ae9) (w 0x191235ec6bd10b2 0xdf41ba46458cc6 0xafc2d786c890b3 0xc9c1ff42bf8b22))) (q (q (w 0x17e630b85f8931f 0x263c1ff80370801 0x2646152857a931f 0x1c624c9c4290929) (w 0x219435949958246 0xa0401a818090cb 0xc541f8499784fe 0xdb41b584949333)) (q (w 0x26764c684949337 0x1bda436c86d0b21 0x15ac41e829d0262 0x267e34986b10a4e) (w 0xa024d0c4d30979 0x6542bd49a38152 0x13224d2c4ef0992 0x26a627789a782ea))))))) (q (q (q (q (q (q (w 0xc9230ec61d05f1 0x26ae26384c90072 0x21a62638869099d 0x180630086bb0d81) (w 0x139c2ba46bb857a 0x26be214898e935b 0x110a4d8c19909e9 0x110e1ff840501b2)) (q (w 0x1432310c62105f1 0x62c272450d83a6 0x16424d9c4bd0986 0x198c32946bd8d7a) (w 0x180630082ba8ca7 0x122a337c8d90cdd 0x25ac22548d990ba 0xc541ba496b8b22))) (q (q (w 0x26de18a883e936b 0x4724dcc4e70a69 0xe414249bb80fe 0x26fe1878378937b) (w 0x9124e0c28d05c1 0x4f40bf42458282 0x1566259855882ff 0xca2250c1430941)) (q (w 0xbb4191432985da 0xc9617683248647 0x6fa1e2c2f10789 0x4fc0e041bf827e) (w 0xf0e17883c28383 0x60a1e3c2f1078d 0x5041234183827a 0x131625784c4848f)))) (q (q (q (w 0x70a193c2ed064d 0x12c428c41c3827e 0xbbe17783548a33 0x13e21aac4af09e9) (w 0x12bc27b44f5895e 0x13e6259892289ef 0x258a2d0c13f0b41 0x4dc0dc492385da)) (q (w 0x1ace2c986b28373 0x1542270c4a709c1 0xb9418e45518956 0x6ee09b81ba863b) (w 0x1392271c4a709c5 0x12ac2a944e5894e 0x8fe09c823e8aa7 0x143a0b5c13502d5))) (q (q (w 0xba41df450f8952 0x6de09b81b6877f 0x5b20b7c13502dd 0x4ec24e416d826a) (w 0x126e09d849a893b 0x181a24fc13b093d 0x166443f46078b2a 0x222e176888a90ff)) (q (w 0x17ea120c1390481 0x119c4b845fb8ed2 0x25c609f897e92c7 0xd2a0d9c1370365) (w 0x167445f434b85ce 0x25fe23c8986917f 0x192a1d7c2e9075d 0x23c4466464b88ea))))) (q (q (q (q (w 0x23ae17688ea919b 0x22441c5971105 0x169400445a38b46 0x16962e481448013) (w 0x5122e4c5cb0289 0x173c0a245cb8b9a 0x5162e881448b9b 0xbe22e7c61b05f1)) (q (w 0x1b242c842f98c3e 0x171633185c48b23 0x171a2dcc6170b71 0x1adc33345c78c2e) (w 0x185e35b86248ba3 0x17022dec6b70b79 0x1adc2ea45c18d6e 0x176635b85d88bab))) (q (q (w 0x17222f5c6b90bd5 0x1ae42e745c98d72 0x186e35786788b9f 0x172a30fc6af0d4d) (w 0x1abc30e45cb8d5e 0x173634885cc8c3b 0x16ca17cc69105f1 0x196c2df45b38cb6)) (q (w 0x189632d863a8b7f 0x18822d1c65b0b45 0x182c2da46218cb6 0x17b630585ec8b6b) (w 0x222fec60b0bf9 0x4f400e40098c16 0x52e0a5801c827b 0x720a1c1430039)))) (q (q (q (w 0x50400e413f827e 0x5260a4801c8283 0x72305c7470039 0x1d9c00e463b8eb6) (w 0x198e3b1801c8cb7 0x72333c7170039 0x1d7c00e46798ed6 0x76368801c8d23)) (q (w 0x562007c00f02b1 0x640ac4015802a 0x5663a481588033 0x126a24ec2eb0939) (w 0xbac24f449b85d6 0x1276252849c893f 0x127a24dc4a50935 0x12b4250449f894a))) (q (q (w 0x13160cc84c48943 0x182a0a1c2f30285 0x1f340ac460b85c6 0x18ee3e8863a82b3) (w 0x198a32dc7dd0cb5 0x1c8433346638fb2 0x19e63f086788ccf 0x72348c7d50d21)) (q (w 0x11ec326401d8db6 0x1a9e46a84bc8c9b 0x1abe203842b1309 0x18b235bc34d1369) (w 0x11f43bb46b99192 0x1b461a6844e8d93 0x110236dc2c705b9 0xd344b64441824e)))))) (q (q (q (q (q (w 0xdb61b685388e2f 0x20f43a3c29d05c1 0x16ea3a4c6f70252 0x255226cc4d909b6) (w 0x18323adc00d0152 0x165c3c3475f8b62 0x15a431e83f28ec7 0x1d9e458837a8c7b)) (q (w 0x113a3b5c5111281 0x18c41bb47cd9196 0x235635c844e8c63 0x9024aac75f05c1) (w 0x21442b5496d831a 0x14d410084d105c2 0x6b412048518a72 0x640078738930b))) (q (q (w 0xe3c2944739802a 0x26d60728402930f 0x219a4e1c00d021d 0x19fc27f4867845a) (w 0x271e49b884a938b 0x18ba220c3070881 0xde24e4c54111f6 0xdd24e5c06d0632)) (q (w 0x185416e49cd861e 0x18f6063863c939f 0x11244e8c6530ce5 0x274e1a68315097a) (w 0x228a4eac75f05b9 0xffa451c7730efa 0x11161d68445139a 0x18f24ebc0310279)))) (q (q (q (w 0x152c2a0463d8526 0x19ee310867a93b3 0x276e2e4867709c1 0xfc427f89250c85) (w 0xedc1a683150932 0x277e1d5849493bb 0x27524f0c04101f1 0x27963b789e3858e)) (q (w 0x27924cac29d132a 0x49c38c86f7053a 0x1c624f2c7870246 0x1b244f249e393c6) (w 0x279e1d6840093cb 0xa1c3b7896313c5 0xc3421885550af2 0x258e4f287730efa))) (q (q (w 0x26342c682c113a9 0x15542bc828712c6 0x1df41868431092a 0x228e4f288a30ee6) (w 0x16ae17085ab0a55 0x228a4b1c3150979 0x2bc3ad48a38d92 0x20f43a386f68eb7)) (q (w 0xb1c4e34747825a 0x164430a87470e32 0x1dbc1ce839b0f06 0x1e1c4518469092a) (w 0x271e47d864e8e8f 0x10124c1c9830891 0x134429a49d58066 0x27961d683fe93c7))))) (q (q (q (q (w 0x141427f81cd0a1d 0x1ce63be873893d3 0x20fc4f5c0250639 0x1af24f6c38b06ee) (w 0x64427046bd8716 0x126429f885b0aca 0x1a2c4f486c3109e 0xecc2e7861d0cee)) (q (w 0x1b0433f834d0e2e 0x94004862889c3 0xddc4f683bd008a 0xe2c224844d107e) (w 0x27a606a84008c53 0x27b623784710619 0x113a4f7c5a70d1d 0x189c4f549f192e6))) (q (q (w 0x120c2e7837706ea 0x12644f846278836 0xd342418627088a 0x11161f3845308aa) (w 0x121c1c2837f09c1 0x4ac41e8882890f 0x115c20f87190dee 0x2792270c48b091a)) (q (w 0x20fc2248627861e 0x27d60c3814493e7 0x21dc2d8889709c1 0xf12270c7870716) (w 0x27de20183ff0152 0x122c1c681250da5 0x27ee27484c693f3 0x225c20f89f90ded)))) (q (q (q (w 0x1e024fcc78710ee 0x21dc44b89f9090e 0x13843c387710ef6 0x1e04222876e890f) (w 0x18cc32988fb0cfe 0x1dec43b86c30d82 0x101c24387870ee2 0x25ec37b444591ee)) (q (w 0xdf41c686d30256 0x1e1c43b8897091a 0x16443618615109e 0x1e0c24384570e32) (w 0x131a222c44509c2 0x11143c24487863e 0xcfc19d8534888b 0x14e41a1853689c3))) (q (q (w 0xddc4f583748da7 0xfd4010837a91ef 0x95c2a849eb862e 0x100a4fcc5650ad6) (w 0xd6c1ba49fd81b2 0x8400449ff86be 0x28061bc83750092 0x1882501c30f098d)) (q (w 0xe2c42f4a05870a 0x187432b8460940f 0x150404f83be88c3 0xd94286409f8a86) (w 0x143626985250a56 0x13fa32bc30f0805 0x1a2a1adc36506b6 0x169c33e461b8c36)))))))) (q (q (q (q (q (q (q (w 0xb7444c84889413 0x111622287769133 0x282e267833f0991 0x100a4f1c9e30979) (w 0x18341704a0d8642 0x28460558280941f 0x512509c31507e9 0xe6c4514a15841e)) (q (w 0x27da50bc4950742 0x27da50cc3030676 0x279a50dc303063e 0xeb42a24a1d817a) (w 0x18842a78a14943f 0x1374485885b05c2 0x1dec4cf829d09be 0x213c2d887370ee2))) (q (q (w 0x13762c886150d86 0x11143bc84411145 0x1b0c42786ae8883 0x1e1c288853509a2) (w 0x137e22287790926 0xa74357851f05c1 0x10ac37b840709ba 0x164430a86c3109e)) (q (w 0x1d1c22084df0f06 0x11143bc88a306ae 0x1bda220c7870f0a 0x1e1c50b8439132a) (w 0x1d2221cc4450ef2 0x1e0c2c88615024e 0x1e1c22287790872 0x40c3b744398882)))) (q (q (q (w 0xd3443b8653089a 0x1ddc236871908a2 0x1e0422287790872 0x110614382dc8873) (w 0x6e62e585db0371 0x138a222c0e31419 0xe40bf44dd8cf6 0x91226fc4c9098e)) (q (w 0x172e142828304b6 0x100a357c0e102fa 0xb823a3c31f085a 0x19c4df4749850e) (w 0xc324cac11d0806 0x1094186499f89e2 0x13b424349bf885a 0x131c19e89aa890f))) (q (q (w 0x1d2630a8748942b 0x10d621e84350619 0xf861f083691089 0x5fa26ec18f09b9) (w 0x132c01a819504f6 0xa8c2bb48458806 0xf343114a178aae 0x16942ec81b69443)) (q (w 0x1b0c47d85409447 0x289e26884c6944b 0x228a514c9a50e71 0x22515c303060e) (w 0x113c3118045020a 0x28b601283b70622 0x28be16882d30e71 0x28bc2c6855513ed))))) (q (q (q (q (w 0x1c643b78a2d0eea 0x1dec228845308ae 0xc3c3c287370ee2 0xedc1978628945b) (w 0x142451687170d7a 0x20fc29283770a0e 0x139c27787830716 0x10e439b8771096a)) (q (w 0x1a4c2688779069a 0x21dc32986330b62 0x18a63c287770f02 0x27c40da83bd0011) (w 0x115422986230ede 0x141439b87710ef6 0x27c44f2871693e3 0xc5418c83130eea))) (q (q (w 0x1dfc24c84bd061e 0x1ad447d867f0c52 0x21dc36186c10ca6 0x1ddc3c0834d0f0a) (w 0x28a2314c4d10ef2 0xcc426e49e58a26 0xe2c41f85290a4a 0x1dec28389e50f06)) (q (w 0x137625a855b0ee2 0x14d4263837d1399 0x28b40ca84ca939b 0xe2c41f8377061e) (w 0x155c26e89cd0f06 0x114c22a85750af6 0x150c15982dc8997 0x15d42bd854b050e)))) (q (q (q (w 0x1dfc24c85050ede 0x194c47d867f0996 0x1b0430686930c66 0x1e142d888770d86) (w 0x1e041a687730942 0x18a421c87790eee 0x27364e687828997 0xc341ab84dd13e6)) (q (w 0xedc1d987751436 0x1c5c34986330ca6 0x1e143be85b110ee 0x1e041a687730942) (w 0x155426587790eee 0x10e431485750aae 0x150c15b876e89bb 0x113428285750a96))) (q (q (w 0x1b0432988fb0cfe 0x1dfc24c88770d86 0x10e431484cb09ba 0x1ddc3c0834d0f0a) (w 0xc544fb87748997 0xdf424a44dd861e 0x12541ce883c8c53 0x229445186290a56)) (q (w 0x1a4c26587730efa 0x139c27687830b62 0xdd241ec43909a2 0x1c5c22886291406) (w 0x1e1443b8633076e 0x1ddc1a684cb107a 0x228e3b984a10f02 0x229418788591325)))))) (q (q (q (q (q (w 0x228c3ba8a1b108a 0x12843be88770c66 0x1ddc3c0834d0ee6 0x10e4265883d0af6) (w 0x26cc30d850e907b 0xcd41b0851d039a 0xdd425e84ff0a0a 0x1b0431986b50cfe)) (q (w 0x126426e88770d86 0x132c515883d0efe 0x156c3bd8781069a 0x132e3c287770872) (w 0x141c38c8a2f0b19 0x1af4292845108ae 0x16c43c186930716 0x13442b684e709de))) (q (q (w 0x10e426584070eee 0x20fc28b89cc89bb 0x131c4d4830f0e72 0x1df43b989bf142e) (w 0x18cc26e84cb0872 0x2854265451d90ee 0x186e3b984a109ba 0x1e0c35ec37d0a75)) (q (w 0xc3c0c9883f06ea 0x147426384c909be 0x128443b86330c36 0x1e0226ec4dd0ee6) (w 0x1de43bb84dd069a 0x14761db899889bb 0x16c432e84890ef1 0x27c230dc4cb080e)))) (q (q (q (w 0x12641a683190626 0xe1401189f08e73 0x1ce41ba837b0986 0x1e041a684990c36) (w 0x194c35a88fb0cfe 0x21dc36186c10c66 0x1ddc3bc84dd0efe 0x1b1c28e44dd8f0a)) (q (w 0x40422c86188c37 0xc4409187190e73 0xfcc1f8844f0182 0x18cc322865313d6) (w 0x1e041a6871710ee 0xd5c3ba86f7076e 0x13744a384290876 0x1e143bb84cb080e))) (q (q (w 0x1dc43bd877d0ee6 0x137a21cc4390e6e 0x126425e44cb934a 0xc0c2aa895089bb) (w 0x1cde1ee830c8def 0x15042a482510aa5 0x20f62aa830c8ef7 0x20fe2bd82a70995)) (q (w 0x15f2422c0451211 0xc0c239457d8a96 0x83c10985a688e7 0x136c0b084be90b3) (w 0x90612582409147 0x12324ccc6210d55 0x1232330c5250cc2 0xcd425e49b3881e))))) (q (q (q (q (w 0x27961ec83c4939b 0xaae27782ab0af5 0x12342b5852305c1 0x16c444b884f0c1a) (w 0xfca4f5c8770d86 0xedc1f849f1876e 0x112446583f693e7 0x16b62d682bc9407)) (q (w 0x188a514c22d04fd 0x17b6128823f0bda 0x1de2516c5570af1 0x40c32647798b3a) (w 0x166c21c464d818e 0x126435347838f06 0x1dfc3c083150a3a 0x1e1429a84d109ce))) (q (q (w 0x251c21485110eea 0x1a9e3be8773080e 0x14d4518c5890ae9 0x1a9c24a88a509e2) (w 0x1de43bb877d0ee6 0x1a9e3c184390ec6 0x100c12289bd064d 0x26f64c780e50782)) (q (w 0x1dd41db88d50d6d 0x40c09382ad137a 0x1e043b78261069a 0x16345178719119a) (w 0x1e141be852d09e6 0x26b43bf84650742 0x1df43b9895b0aaa 0x1dbe31986848e33)))) (q (q (q (w 0x256c2aa87190ae9 0x124c3b1877d0ee6 0x1de43bb87830d4e 0x139c26344398872) (w 0x1c662d186aa8d4f 0x9123b1c56d0a69 0x1dce13f828301b6 0x13d23bbc38b0a55)) (q (w 0x112a3bcc345033a 0x2a409e477d8206 0x17640dd477f806a 0x24c05945d98b4a) (w 0x74407783d504aa 0x454089844b031a 0x171c2f982dd05be 0xb1c332865d0c2a))) (q (q (w 0xd8c1ea85d28127 0x454089818d03a2 0x3be085873c8167 0x1be20e8c29d0f41) (w 0x1e8445b841f01aa 0xd3422642558902 0xf561c6848a86c7 0x25a2077c10d01dd)) (q (w 0xa7444c45d3883e 0x8142d245f3883e 0x119c18647818406 0xd84287446788d6) (w 0xb0c14a82dc88d7 0x80c10281448f07 0x6400a873c9133 0xa6c2d3473d8f2e))))))) (q (q (q (q (q (q (w 0x1cf6007873c916f 0x7ea46ac21f0751 0x8640fd49bd843e 0x7f42d081fe945f) (w 0x28ce0e081f88b43 0x132251ac21f03f9 0xd342824a3782e6 0xc543b3851c9473)) (q (w 0xedc3e6851c8ecf 0x113c46583f08f9b 0x26664cc89f89197 0x60a39ec7970e79) (w 0x5cc0fc47978332 0x28ee0ee853893f3 0xa3445d842f0e09 0x278e33889e2947b))) (q (q (w 0x28fe34086b5097d 0x1502520c2390a85 0x1dfc201469f8d3e 0x864477477f87fe) (w 0x179c0f64a43829a 0x28fe0ad8a3e948b 0x22b2523c91b05bd 0x22b6163858f051a)) (q (w 0x502524c9e50805 0xcf41934a4b814e 0x29362028401067b 0xa0a527c1c91211) (w 0x4f40ff4a5182f2 0x6640bf4a53827e 0x7aa0bfc4c7099e 0xb1c16f4a558362)))) (q (q (q (w 0x28f651e879294af 0x53c0ca82450501 0x242252cc5cb0302 0x15020b3c16702be) (w 0x8e42a249098932 0x2976487854494b7 0x9c252fc5e703d5 0x8244e04a618472)) (q (w 0x177e2ef81ea9383 0x14d427083450805 0xd1419f840294c7 0x299e03781ee94cb) (w 0x15e44b282610559 0x1004019833c94d3 0xc42e5433d880a 0x101c32b4a6b94b2))) (q (q (w 0xc401984ce94db 0x29c6487854894df 0x29ce07080db1129 0x3a6005801301d1) (w 0x28a253aca730239 0x28a60f582b902b6 0x292a53bc5e70b5e 0x29e6141827f01c2)) (q (w 0x25e253dc4e70991 0x8e4456497986fa 0x29f60ad8910915b 0x150a53fc1e30029) (w 0x13c429a4a818932 0x2a1618a83789507 0x1982543c38f0a55 0x22ba330c5990716))))) (q (q (q (q (w 0xe3c37048af82ca 0x16641c5848c9513 0x1a5e2cc86969517 0x1772498c9310b21) (w 0x196a546c1b70b46 0x2a3e4108015001e 0x54007813f03f1 0x54007813d02b2)) (q (w 0x5400787409523 0x5645484a938f5e 0x7e402a89d69523 0x64549405583f6) (w 0x2a4600c8a9093af 0xc92549c3db0789 0x6540fc4a959416 0xc3c2674a978336))) (q (q (w 0x2a6e2898a429533 0xcf454ec17900fd 0x2a7e18383a8867b 0x2a8639a841f0de1) (w 0x2a8e401841f0e05 0x14ea27bca6509ed 0x115c38e4aa592b6 0x6540c14aa78f56)) (q (w 0x2aa60fd81f900fa 0xdda555c34d06e9 0x1ec00e4aad869a 0xab2557c07d00f2) (w 0x3944734ab192ca 0x38c019811c9567 0x2ad624c879881c7 0xe761ce83a30619)))) (q (q (q (w 0xd6017803503f9 0x15dc2bc83451361 0xce400f803a8747 0x7c2d98144803f) (w 0x7e04280870396 0x70201dc303153d 0x53454b81fd00ae 0x149a19cc19b032a)) (q (w 0x26c610485b389a6 0x2a5e1f888b106e9 0x18c623e834d0c61 0x217a54fc95b0929) (w 0x9842bb4ab786fa 0xc3255cc5570b1a 0x1a7c25e43a5874a 0x27dc00683268d3f))) (q (q (w 0xd1427a4abb878a 0x2afe2b981a1157b 0x1322560c1b10a01 0x17940f744ef89de) (w 0x18f620a863c9587 0x1632562c693150d 0x2552563c9ed05a6 0x1b12564c59d051a)) (q (w 0x280a431c49910c6 0xe43bf4a03876e 0x2b361a184f49597 0x1c12567c13d14f1) (w 0x2042568c40f082a 0x2b4656887130822 0x2b4e3f2841f0e01 0x97c56ac0af0489)))))) (q (q (q (q (q (w 0x2b6618a84c095af 0x2b6e18183070755 0x2b4e5688ad30fe5 0x225256ec25f04fd) (w 0xcfc4c748e791ce 0x10443864adf87fe 0x10444074ae19016 0x15c0fc4ae38e22)) (q (w 0x2b9e193840295cb 0x7f2572cae503f9 0x15ea574c19d0332 0x1e72575c3ff067e) (w 0x1a4c3bb4aed8716 0x128617984a08eef 0x29ca549c0ad1525 0x11ec4f84a7381ca))) (q (q (w 0x2a6e0aa8a9a93e3 0x286235bc47d0d6d 0x11f428e4a198682 0x198623c86608a3b) (w 0x1a6253ac5e914e9 0x164c4d846998b32 0x2bbe2ce82dc9363 0x1bda575c42d15d5)) (q (w 0x3435746f78616 0x186e23e861a8d5f 0xe8a546c1371519 0x55456343a391e2) (w 0x21962c98864958f 0x26024bec47d12f9 0x11f43e6498182aa 0x17ce2ca85f28f9b)))) (q (q (q (w 0x59a465c47b1195 0x129c26c4167826a 0x2a5e23f8a9689b3 0xcf2578c59d12d1) (w 0x11fc4e9433d8062 0x21462cb885093a7 0x25ea545c4791515 0x11ec4f9497b8b2e)) (q (w 0x1a6623c869893e7 0x2702521c1551485 0x11f438b49c18b36 0x1d9e23f87668e2f) (w 0x2772501c47b1405 0x164c28649dd88fe 0x24e08180928a1b 0xde2579c2c71095))) (q (q (w 0x11dc18a838d00de 0x275e3d789d688ef 0x172a4eac02f13a9 0x7542dd4af582ee) (w 0x2be624c84be95ef 0x5aa4e1c00b1385 0xe343664afb8056 0x2b940ed81c095fb)) (q (w 0x36c4b34aff83f2 0x19c0ad81fc92cf 0x2c0e05582449603 0x606122800d0301) (w 0x2c1625784b10a6d 0x2c1e0bc817111dd 0x474140825f1605 0x15602c80549607))))) (q (q (q (q (w 0x2c262648a0b09e9 0x1b7a4b3c9670031 0xf6c4ef4b0b88ae 0x5aa4efc303060e) (w 0x28242714b0d8bae 0x2c3e25084c689c7 0x17a2588c4e70aed 0x294a535c0e514d6)) (q (w 0x9fa529c0db01c2 0x97c1404b139496 0x134c41c4b158aee 0x6433c4b179056) (w 0x2096412800f002a 0x284254aca95099d 0x29cc4624a1181b6 0x1f92462c011112a))) (q (q (w 0x2c6640787f513e2 0x100258dc3151055 0x3641404b1d87ba 0x2c861db8540963f) (w 0x3c00a80190285 0x6409e4b23895a 0x2c9e1c786ec964b 0x9a2304c5cd0c11)) (q (w 0x159a594c3df07ba 0x21643114b2b89a6 0x2c362e48b0c965b 0x274a597c19d1611) (w 0x37c1404b31876e 0x2cd60bc827e9667 0x294259bc3150985 0x5e454a4b3981ca)))) (q (q (q (w 0x2cf62508b3b8d5e 0x1a4259fc23904e5 0x206400c8015001e 0x64007813e8d23) (w 0x2d0e24c8b309683 0x1fea5a2c4e709bd 0xd343fa4b478932 0x2d2e2aa895a9693)) (q (w 0x1d4424c8b311129 0x1f5432d83ff0c76 0xbc417680170036 0x162454f4b318022) (w 0x9c25a6c5750aaa 0x12640b28ac1125e 0xf3c33d492f8472 0xcc40c784e506ba))) (q (q (w 0x130c28285490a86 0x6c449781eb097e 0x249433888a90932 0x9c42f8890f0bea) (w 0x1e6a2f8c1650472 0xea233dc7890362 0x16542e9492f86d2 0x174e47e880f0e22)) (q (w 0x5400c800f0ea9 0x2d462ca885e969f 0x2b2e00580111595 0x2c01881c103f5) (w 0x2aae23e8aaa96a7 0x1e6a368c47d0da1 0x201c5a74aad955a 0x64007863a969f))))))))) (q (q (q (q (q (q (q (q (w 0x2a3a5aac815002a 0x17941bb4a8f8032 0x297c2c845e583da 0x27604e854894bf) (w 0x7bc0f58047149d 0x2d5e10482de949f 0x5125acc23704ed 0x2d6e255818904ae)) (q (w 0x15d252dc3b714b5 0x29fa5aec4b3095e 0x209a53fc05700a2 0xde41bb8315069a) (w 0x166c2cb883696bf 0x2556147895496c3 0x29e25b1c12711f9 0x1e44de4a7995ca))) (q (q (w 0x25260a9894896cb 0x2bba2d6c5ad0899 0xe4457b4b67853a 0x18825b4c52b0a4e) (w 0x1ab25b5c4170836 0x9642a88b6d90b2 0xb742b58567082e 0x2d442848b6a96df)) (q (w 0xe2c36288f50a4a 0x86c3a64525828a 0x106c4c5421b842e 0x7f40198a949317) (w 0x5e45974b6b899e 0xcec4d54b2f9122 0x8c0b74b71898e 0x5b20b7c1eb03da)))) (q (q (q (w 0x15342b24b73804e 0x22da5b4cb69082e 0xb7c43982c50586 0x2ba458448b78412) (w 0xdc54a4ae98992 0x17540b74b75899e 0xf5c3594b778b4a 0x105c2ea896902de)) (q (w 0x164431185a50bce 0xb7c0d888b7058a 0x5be439829b052e 0x134c4d08afb097d) (w 0x133c53783248d67 0x147c28048b79416 0x24942804a6f8566 0x2de61cd853895f7))) (q (q (w 0x15e44a3843706aa 0x10ec2bc4b7b8aee 0x5ce0b984ee96fb 0x1d32277c3a70a71) (w 0x25825bfc21d0432 0x3ec08e4b818246 0x2e1610a8a869707 0x23f43f98ad316a1)) (q (w 0x80416f4b878fca 0x2e2e1c88b2c9713 0x1df23cbc0310f2d 0xf3c2a9477d88ae) (w 0x2e3e2ea85a4971b 0x287a5c8c5130e99 0x13c45524a1f8a96 0x2e5647e85b09727))))) (q (q (q (q (w 0x18542c8812311f9 0x1c0414682dd172f 0x1f925ccc78f023e 0x2e645cdc59d0246) (w 0x8045cb82e09733 0x2e5e380828d1736 0xafc1c6804d06ed 0x7f40fc8067034e)) (q (w 0x29842d2815b0b3e 0x18cc05f80c30422 0x21dc43c8ac90bf2 0x23f43f286dd0b22) (w 0x1f9c3dd81230242 0x2e7611c828d0e96 0x1fc25cfc107057d 0x47c3808b97173a))) (q (q (w 0xb0c1628b9b0f1e 0x18325cbc7a71732 0x16741008a57172a 0x1c8c3d381270fca) (w 0x25844954b95972e 0x2e6630685ff0fe2 0x1c043c7828d05b2 0x2e5c39182c7172a)) (q (w 0x18025cac2010f4e 0x23f43f8823912c2 0x1c8c163878f024e 0xb725cec7a7172e) (w 0x2e74380828d1732 0x2e5c39182c70f1e 0x76416a4b998f4e 0x13cc5bd82611552)))) (q (q (q (w 0x161c2c18537111e 0x16345a585388b07 0x14444a3899c9553 0x1fbc2c18aa90afe) (w 0x165c2cd87e50fe6 0x2e5c3de87e90b3a 0x18022c1cb99172a 0x17fc495499d8472)) (q (w 0x161429a4b4b8c1a 0x11944ad84f116f7 0x1fcc3f78b95914a 0x16742cb859b0fca) (w 0x160c3de87e91732 0x2e4619c8b908b07 0x19945cbc5af1255 0x2cae2c98b2a9733))) (q (q (w 0x26025cec45711b1 0x6c424f4ba187c6 0x8401481f10986 0x1e042e885bd019e) (w 0x9d4530822f046e 0x1392117c16504e2 0x8de25f84c30662 0x127e10381290db9)) (q (w 0xa345d1c1270e01 0xa440ae8270974b 0x2e9e0d887ec8523 0x1fb4498c1b11261) (w 0x167447e87f10472 0x1dd43d3878f0fca 0x41c3f14ba98b06 0x150c5c685489757)))))) (q (q (q (q (q (w 0x1744356849b171b 0xa245d6c5a50b4e 0xf5c2a84baf8516 0x8bc20f860715e2) (w 0x7ac10285a70d5a 0x1ad44428a610566 0x1b0c2f385f9109e 0xb142ce81650b22)) (q (w 0x6bc5cf422f8586 0x153404c83bf0b46 0x1b0448785430a92 0x11ac28146078c4a) (w 0x3ac0268b871382 0xafc04a80cf0b46 0x1a3c303849b0362 0x16942d385bf0ba2))) (q (q (w 0x29841488163028a 0x21e433f86150bf2 0x1fc411c86c10b22 0x1d2c3f387bb045e) (w 0x23f42c187750f1e 0xb0c16287e50b3a 0x22cc3f987a71752 0xf4c1eb864a845f)) (q (w 0x2642a285530fc6 0x6bc15a80210b46 0x169c0f581ef0d5a 0x9dc14582d7028a) (w 0x17e43f8823914c2 0x1b042c8890f0bce 0x1d2c3f387bb02ca 0xb143f2859d11fa)))) (q (q (q (w 0x2eba148c55b0586 0xb1413882d714aa 0x4143f1446b8472 0x6c415f8bab0b46) (w 0x17443568b8d0936 0x5740a285a50b4e 0x179c2fc846b02c6 0x8e43608591121e)) (q (w 0x1f9c3dd82910fe2 0x1f942ce88fd0e96 0x8bc2ad82c3058a 0x1dd43c787a71752) (w 0x3ec486422f8b06 0x6a40f5429180ce 0xb1c091872288d7 0x17fc5d382b88b7f))) (q (q (w 0x1dd424f82d90c1a 0x2e942df878f0472 0x160c3c787a70fe2 0xa943a6422f845e) (w 0x192421045838546 0x14544cf44218b9e 0xe9228ac5390a76 0x181e28a83a5873e)) (q (w 0x902324c1b10571 0x90615e82b90136 0x292a325c4d11121 0x294413f8ae5006a) (w 0x28542bd478f82f2 0x267e55b897a9167 0x18343f9870115a6 0x1f942ce85b10d62))))) (q (q (q (q (w 0x12642a44a4b91fa 0x28ce5728a3294ab 0xa8459e8a9b0e99 0x2ade11783391496) (w 0xb8442f82010d79 0x150c268855f0aba 0x56c3f58499097e 0xa041418a51045a)) (q (w 0x183448786b501a6 0x16c436086c31496 0x167447e87ed0fe2 0x2adc3f9822f0fca) (w 0x115c3f146bd8fde 0xb7430988970916 0xdf45638723058e 0x14dc29c86d30ade))) (q (q (w 0xa8c2c18b7f1722 0x16743d387bd050e 0xb044254613845e 0x2e1e160858c956f) (w 0x25a44258b9f88a2 0x155c2978579080e 0x16741008b7f142e 0x1d325d2c22f0fde)) (q (w 0x285c2bd85771742 0x1b0c35a84bf09a2 0x56c0b887f10932 0x2e943c78a790fd6) (w 0x1fbc35e86130fda 0x167447e822f0f7a 0x2dbc17046138fca 0x1af62ce860d0d62)))) (q (q (q (w 0x220a5b7cad3140d 0x12845844ba18b62 0x2e96117833902f2 0x83c1618b8f0d65) (w 0xb8416e84990426 0x1b0c30686bd0d6a 0x1f9c3f584d30b62 0x1674117826b0e96)) (q (w 0x2e94359c7a70fe6 0x1f9447e82870fda 0x1af63ba86130a36 0x1f9c3dd820f0a49) (w 0xa5c14d84d30e96 0x14963f2859d11fa 0x220c1ca8b690fe1 0x1a4c35885251096))) (q (q (w 0x134c2d8829b052e 0x1f9c3dd87eb0d66 0x1f942ce88fd0e96 0x128459745258fe6) (w 0x8bc28d87bd0f1e 0x184c35e87ed0a4a 0xac2d145258eea 0x147c1a984bf097a)) (q (w 0x8f415985010a0a 0x21640a286ad171a 0xb8416e87830426 0x183433f890f0d6a) (w 0x12642d886c10d86 0x1eec3f587f10fc6 0x156c2ce874b0fce 0x1c0414387ed0f4e))))))) (q (q (q (q (q (q (w 0x8bc2c181c5054e 0x23d4325852a8d67 0x1b7430883990942 0x1674100821b05c2) (w 0x128445b421b845e 0x1acc0bc821b03fa 0x86e11782870546 0x155c1aa83450af1)) (q (w 0xe44510464b942e 0x101c2d3885f12d2 0x150c512857b0466 0x134426a84d7038a) (w 0xe8c25f874d0a96 0x1eec3b9815b02e2 0x8bc28d874b0fce 0x1ad4360890f0fe2))) (q (q (w 0xe8e3d387eb0d86 0x12641d1814f0c95 0x23f411787eb0fe2 0x2dd21d1c51b0fca) (w 0xe8c0bc8a510942 0x184c29287ed0436 0x167447e822f0eea 0x6844d3421b8fca)) (q (w 0x15ac1e985508747 0x27bc28743d38ace 0xb14161829b0a4b 0x16c4306884b05c2) (w 0xf24189861c8aa3 0xe7c186868b097a 0x1b4c36e850f09a2 0x81c10185370a72)))) (q (q (q (w 0x141c1ae85510402 0x1fc424c8ac10a0a 0x1fa43f387bb0a36 0x6c43f987bd0e96) (w 0x1ad4360867f0fd6 0x16743d388fd0d86 0xe540b7439f8fca 0x8240b7c8830722)) (q (w 0x1834358839f0fde 0x1d2c3f387bb0b62 0x167447e822f04d6 0x1fb43d387f30fca) (w 0x15461ae850e873f 0x184e33f8ac10a0a 0xb0c170829b16ed 0x212c30685e7058a))) (q (q (w 0x1d2c3f385b10b22 0x167447e822f04d6 0x1e9c0d887f30fca 0x185422046b3896a) (w 0x2b0401e8687034a 0x141c1a78325092e 0x14dc29d84c9099a 0x292a01ec4eb02ea)) (q (w 0x1acc10386dd024a 0x5ba0d2c39f0fda 0x16742d8860d0d62 0x1fb40d287ef0412) (w 0x1d2c3f387bb0fe6 0x23f4117826b0f4e 0x14920b7c21b0fca 0x14140f5835d02be))))) (q (q (q (q (w 0x1b1433f88a91582 0xb0c3f884990d82 0x1d2c3f3884b058a 0x6963d381b10a36) (w 0x169c1ae868f0a1d 0x19fc1198ac10a0a 0x1fc424c86c11262 0x6c428d874b0fce)) (q (w 0x69410182050f4e 0x126430986c0869f 0xb0c2d3868f0fe2 0x6941028203069e) (w 0x1f9c3f587ed0362 0x146c2ce87a70e96 0x144c01e874c834b 0x804103888f0dba))) (q (q (w 0x139c50b87a71096 0x26aa01ec7ed045e 0x131c3a6851309c2 0x139c50b84a11352) (w 0x1f9447e87bd034a 0x167442541a5845e 0x8242ce8ab6873f 0x125e3568b8c8883)) (q (w 0x1240b385a7047a 0x141444081eb0312 0x19fc48788a905c2 0x16c436086c50c1a) (w 0x1f9c3dd87f10932 0xb1416181b10e96 0x8242ad87eb1096 0x28a2309c7ed0fde)))) (q (q (q (w 0xb7c30688570bfe 0x1fb40d882090b3a 0x1ace11785830f4e 0x101c2c685070cc1) (w 0x1344276857913da 0x26a43a68a170aae 0x1acc16387230942 0x184c3de87e90b06)) (q (w 0x8bc0d287ef0882 0x1e9c47e87e50b3a 0xe7e104839e8883 0x183417082871165) (w 0x13240ad81eb10ae 0x8243f2859d0f7a 0x1dda330c1a50fde 0x1dcc0ad81eb10ae))) (q (q (w 0x13442768ac70ade 0x1f942ce87bd0cc2 0x6943f78209045e 0x16742f1466182a6) (w 0x1a6c3a487728bc7 0x56c26484d10a4e 0x198428385e303d6 0xe7c16387230942)) (q (w 0x6c4309844102a6 0x6943f782090fda 0x8bc3d3821b02de 0x5be3f2859d11fa) (w 0x14120d2c4d310dd 0x86e24c86c10cfe 0xe7e2d3867d046d 0x110612e826104fd)))))) (q (q (q (q (q (w 0x1e9a2f1c29d1745 0x1e40fd46139702 0x1c0234dc1a70cc3 0x2bcc14e8723023e) (w 0x218a359c59705c2 0x7e42cf815b0632 0x6d40d6823d0b4a 0xaec14d8297034e)) (q (w 0x8042df82dd057a 0x1eec36086050d66 0x18162cb874b0fce 0x18343028b3b0fd5) (w 0x165c0b786130b62 0x1fb43d387f10fe6 0x16c2302c22f0942 0x178c17046b38b2e))) (q (q (w 0x183424f859702de 0x1dd43f9816f0d66 0x2e0415e45e38c0a 0x144c29b46058b7e) (w 0x134450b8b7f0e9a 0x5c43f58499097e 0x29ca359c15b02f2 0x8b40ff828500f6)) (q (w 0x184c15e82bb034e 0x8bc3f886b30b7e 0x1fb43d3866b0bfe 0x6c430246bd82de) (w 0x166c3f786bd0eea 0x5bc3d387ed0b62 0x2aba302c5ff0bc6 0x1fbc06d81fb042a)))) (q (q (q (w 0xaf43598281034e 0x18042d786b5045a 0xa1c53c85910d86 0x184c16f82dd0402) (w 0x1e9c0b787bd0b7e 0x181430687ed0fe2 0x1492309c22f0bc6 0x19fc28284ff035a)) (q (w 0x1104359866d069a 0x14d45bf856d0b1a 0xd5c288839b0a72 0xa5414c88cd128e) (w 0x1e9c3a587e7050e 0x8bc09387010fe2 0x1fa43de816f0fde 0x1acc33783768d7b))) (q (q (w 0x76403381f9069a 0x14e4554837d124e 0x1fa415185831722 0x2de2359c22f0f7a) (w 0x1acc46689470a22 0x1fa435e82d90402 0x12643d385bf0f7a 0x1fbc0b78b3d0fd6)) (q (w 0x178c302860d0fda 0x1fbc5ca822f0fe2 0x1ef43f486130b36 0x184e3f185e302de) (w 0x1fbc1a7803d0fd5 0x16fc3f682df0412 0x1e9c309877502de 0xf62f186050c1a))))) (q (q (q (q (w 0x13cc11281530ee5 0x14e429a812902b6 0x251c454839b03d6 0xa1c15e88cd0c06) (w 0x127c5cd82d912c2 0x6c40b787bd0fd2 0x1fbc3f687a70eea 0x23321a7c22f0b36)) (q (w 0x144428989470b06 0x1fbc1a787bd0fd2 0x16fc117816f0b36 0x5bc3d38613007a) (w 0xf62f186050c1a 0x1dca0b7c34d1259 0x229c01e434f82e2 0x127e03781ec807b))) (q (q (w 0xfda2c1c2191069 0x10e22dfc2e505d2 0x19c0ad81e903fa 0x84417041e98402) (w 0xb3a301c28b0bc7 0xedc4b542cf8c12 0x7840ee888e8c0b 0x122420786ee83c3)) (q (w 0x2bf44d943d587aa 0x139c3ce46098e6a 0xd1c02046138f32 0xe341c586ea8d67) (w 0x1c061c686e68d7b 0x1d262d8860d11f1 0x74648c81d10df1 0x212a3a5c38d0dbd)))) (q (q (q (w 0x545a0474d8412 0xaa42bc477582b2 0x64c26f47778aae 0x22ce18a886290df) (w 0x1bb2496c821151d 0x1bc48b496180de 0x115c3044917840e 0xa3c36a43d587aa)) (q (w 0x56c45946098dde 0x269e2cf86889167 0x117622f845d0c45 0xba43df87170fa5) (w 0x1f962ce87e488bf 0x1dca4d4c15b15b1 0x129c2b249b382ea 0xb140a249ef8956))) (q (q (w 0x212c31082970536 0xa0a510c39711f2 0x7bc170815b050e 0x292e273857a9453) (w 0x29ce17982ed098d 0x236446483590899 0x15e2547c4550d82 0x24744194aa98aaa)) (q (w 0x2abe0058326923b 0x255255bc2c70d99 0x1d32597c5970412 0x11dc416474d8b36) (w 0x20e422b860488ef 0x2682302c7f30e6a 0x59456c4b41862a 0x5c00d863a96d3)))))))) (q (q (q (q (q (q (q (w 0x1cf4147882496eb 0x2dfe092893696f3 0x15225c0c1b11471 0x2bca5c8c239076e) (w 0x1efc2dd4b958b3a 0x16ea5cdc7f70e9e 0x2e8e3b0881b0fae 0x2e9608281070b45)) (q (w 0x289e1878a270d2d 0x186254cc15b1531 0x14444dc4ba78762 0x2eae1a9844e9753) (w 0x2be20ebc1d70ee9 0x6c4419477582ca 0x6c44174baf8f72 0x12645604bb18f6a))) (q (q (w 0x5400787509767 0xc544144bb58032 0x2ed63fc8bb4976f 0x28b25dcc41f0f71) (w 0x2c2c57e4bbb8546 0x2ee437d4afd871a 0x122c1c5884c9617 0x1c2a5dcc4810912)) (q (w 0x1bc36f4bbd8822 0x2efc10581ee977f 0x1fca5e0c7ff0dbe 0x266223bc6ef08ee) (w 0xe4526499987ae 0x20d25e1c283080a 0xe343764bc58716 0x172c0be88e6978f)))) (q (q (q (w 0x172c01c8a5882fb 0x53c4d94bc98eb6 0x5640078b249367 0x16c4481400f802a) (w 0x912481c4d3002b 0x2a9c3d44b2584be 0x13e458e8558954f 0x2f2e2a5858c963b)) (q (w 0x1ac41c883951331 0x16c45a8896910ca 0xfec491499989a6 0x21b45434037806e) (w 0x6043b9420b8416 0xf7c07c4181932e 0x1c3c20887ee87bf 0x248e57087ec90db))) (q (q (w 0x2b8637d84110f4d 0x1abc0be80ad1375 0x5f6072840107ce 0x2d6a5e6c06f0ddd) (w 0x5c4624b5b826a 0x11fe23f8a84918b 0x1df2542c59b1709 0xa8c58a447588ea)) (q (w 0x21ce2cd88728efb 0x16ca23cc4791315 0x2c1447745b38b26 0x138e25384e291df) (w 0x288a4c5c3d913bd 0xc0c5c949df826e 0x149625485249447 0x2d7a32fc5950cbd))))) (q (q (q (q (w 0x55428a447b88f6 0x181e0aa86068a2b 0x231200fc137003d 0x165423c48c58036) (w 0xd8e23e836288f3 0x2552511c2fb1445 0x88430349558b2e 0x181e1c683768443)) (q (w 0x1eea58ac38d08fd 0x2d7e17287db13e6 0x27564ea80331491 0x14e25c2c5b30ffd) (w 0x2b545e14b938a26 0x40c3974ad58502 0x18a622886289787 0xfd44f883150ff5))) (q (q (w 0x2f461c7847e979f 0x1fea2dfc5bf0f75 0x2c225e9c72d0206 0x103c3d54bd582f2) (w 0x238c3c747a78f4e 0x664519478f82f2 0xbb417f84428333 0x110e072828085ff)) (q (w 0x238e26b84d50b75 0x1c9a027c04f13bd 0x69c15e4aa19542 0x53c1a74bd783f6) (w 0x279e20389e6869f 0x2e163fd8b851005 0x20325a0c4991681 0x2f6641b87ef081e)))) (q (q (q (w 0x200a5edc7a70f71 0x56c4724bdd88ae 0x29f42614bdf861e 0x100c1d6830f0a92) (w 0xbc417f4a7d8802 0x5c457242ff85f6 0x2f8e1c5847e97c3 0x239a5f2c29d0de9)) (q (w 0x2bc2e548e781b2 0x1e40994be7850a 0x177e2ef82de97d3 0x2bda5f5c8df0e99) (w 0x210c14d82970952 0x21cc4d883911082 0x183434988830d6a 0x8242d886c30e9a))) (q (q (w 0x15344324af789a6 0x2bdc25484171332 0x1ad41ca89b11082 0x16c436181a50d26) (w 0x26c621c84d30412 0x82409088611741 0x26c621c89b117d6 0x101c20784010079)) (q (w 0x1bac49c8a2095ef 0xd7c43a84530242 0x1f5c3b08b5112d2 0x1ffc2d8860d1036) (w 0x47c5ca87309443 0x2884240884d16fe 0x21364d887b50872 0x2bdc4b4810b10e9)))))) (q (q (q (q (q (w 0x17a40698b6e9363 0x2134240807b023a 0x212c0ea85b29443 0xf5c31188590b4e) (w 0x240c432829b052e 0x1a4c26988411086 0x1ac44f786c30d6a 0x2db41e945b38b62)) (q (w 0x23940ad85ca96db 0x122a5b7c6c30d6a 0x49422b88610126 0x1ec4424872d0ff6) (w 0xc3c5b787591026 0x103c01e80e50806 0x12040868a07080e 0xe542d940938026))) (q (q (w 0x16ce5a889690722 0x2f9a049c0931441 0x37c57b840317be 0x239e47386f490c3) (w 0x103c20f803d10c2 0x1b0c35a85b3080e 0x85409586e68b67 0xa1c23a82e10e5a)) (q (w 0x2ccc3fd860d0ca6 0xeb405785b110ee 0x212401e80d915ee 0x18ec3d88a07081e) (w 0x24e04984810b66 0x51c0a580eb0561 0xf9c17f88e7159e 0x1fbc5ec8a1281d7)))) (q (q (q (w 0x4742f48645017a 0x20a4240807b10ee 0x101c4ca8bd88257 0x1af443b8b510c66) (w 0x198c06d811d00f2 0x24c42684810256 0x170c04181148257 0xb1c2d88b95173a)) (q (w 0x17cc38781250dd6 0x1cc43ff8875058e 0x20e07d810d0f6a 0x26c217fc5af17ad) (w 0x20c33180a5015a 0x1362041c0930256 0x2d9c3c18015058a 0x24e2d8860d053a))) (q (q (w 0x2cb2095c1210ddd 0x18041ca83cb0496 0x11d416e8969151e 0x115c5ca8103173a) (w 0x194c2d8860d058e 0x114c471424b90ee 0xe2c34c852b08aa 0x1da442582c50586)) (q (w 0x1a4c32e88230fbe 0x1ee441b882d0b62 0x4aa1e5c0831006 0x92c39a83cb042a) (w 0x208c3ef87691006 0x20e04188370f72 0x112a095c07b0bd1 0x21dc329896913ce))))) (q (q (q (q (w 0x103c30d43cb81ca 0x115c39687230e66 0xc0c1ec8ae68b67 0x4ec2a443d9878a) (w 0x1d44de41398272 0x170e1db8a5480eb 0x1d7c170820111d5 0x27c458d83f48be7)) (q (w 0x1c8e52c80bd0cc7 0x103c43b86450026 0x39452c475f807a 0x1d7e3af80131093) (w 0x1d9418d832d075d 0x20ac4f883f507e6 0xf64526431b93e2 0x230a426c0e507b3))) (q (q (w 0x27bc18d8861817a 0x2d44322884f08aa 0x10c43b86c312d2 0x178a18dc03d081e) (w 0x4ac18d45e38536 0x1dac186431b8ebe 0x1dae10e8be08ebf 0x1524512832d0bd9)) (q (w 0x21dc32283b713e6 0x29322f6c6c311f6 0x238e06f875b8eb6 0x114c22a85ed007a) (w 0x19741358489091a 0x23c3d187ad0b62 0x17b63d887b30932 0x101c5ed80e514f9)))) (q (q (q (w 0x23ec35a84810bda 0x1ecc24c87410d86 0x1bc22f6c7b70f62 0x48409287150126) (w 0x1c8c06d811d00fe 0x122422a845708a6 0x2d7c01e85b10cba 0x332391c8770c8a)) (q (w 0xcb445e85bd12f6 0x3364f889f30052 0x239e5af837d13de 0x1c8e18d87230bd9) (w 0x22f42cf81071755 0x27c44f98029065a 0x20ac46e8827011e 0x2d7c39187590c76))) (q (q (w 0x21dc3298645007a 0x27bc246831b0bda 0x122422a84530d62 0x3aa2f6c5b10cba) (w 0xc6c24085ed11c6 0x100c5e48af68bdb 0x101c207803d01ca 0x186c32d45ed8bda)) (q (w 0x332391c40f0c76 0x23c4f7837d04d6 0x23ae08f8710819b 0x1c8c066873312f6) (w 0x115c22a837d16be 0x1834358864508a6 0x16c443b896910be 0xc6c01e840f0106))))))) (q (q (q (q (q (q (w 0x13dc49a82e0819b 0x2f9c5998171050e 0xdf406f8a4d015e 0x3ac2d8885f0c1a) (w 0x17b406680830902 0xa1c2f945ed8636 0x2bc5f38b33098a 0x17b42038af70806)) (q (w 0x120406680eb01be 0x1632066c0830636 0xc6e122825f04ba 0x1fec29a84d112c5) (w 0x6c424c85010a0e 0x1ff435a867f06fa 0x1fec36186c110be 0x131620788010f52))) (q (q (w 0x12fc1cb862116b5 0x1d426c86df002a 0xec428081a7035a 0xc6c2a485430a0e) (w 0x1d3c3fb87bf045a 0x1b0c47d86b5081e 0x12643d486c10cfe 0x2f45e7431b9002)) (q (w 0x9f21cbc8770c8a 0xc6c1cb85ed9166 0x1ff438182490542 0xdf454d897b176a) (w 0x1834358845106be 0x1fec2d8896910be 0x1d443b5840f1002 0x20c01e84c50872)))) (q (q (q (w 0x8740b881f88637 0x90c15085ec872f 0x1c0c06883970032 0x2a6c4bd81c10ffa) (w 0x217c30686b106fa 0x20043fd87f90b62 0xc6c009803d081e 0x20c01e84c50872)) (q (w 0x238c42445ed819a 0x1c8e06c83d88be7 0x1c8c3818aa3133d 0x20c2d8860d0d62) (w 0x242c04987028e47 0x25a414382a106b6 0x29f412184070502 0x1ff41cb8499176a))) (q (q (w 0x23ec33f8a9b0382 0x1b0c36086b10d6a 0x1fec3a787bf0b62 0x1c8c06f80130f52) (w 0x20c40085ed0be6 0x46c5294093819a 0xa8605789a2819b 0xf21cbc0e50801)) (q (w 0x22522f6c40f109a 0x16cc18d40eb81d6 0x3aa18dc969109a 0x1d4432d863b0c36) (w 0x24c240831b021a 0x239c39940eb8bda 0xf4262845708a6 0xf543a5431b86be))))) (q (q (q (q (w 0x10e454d81c116ca 0x197435886450636 0x21dc4b4885f0c1a 0x293218dc03d0b62) (w 0x42c18d80ad014a 0x23c009808304d6 0x3ac05280ad15ee 0x126451c40938126)) (q (w 0x226c5358476814b 0x3ae04987870d8a 0x1cd4569845715e1 0x1cc09081250bd2) (w 0x19e4401848101d6 0x1b1c4f840738126 0x2f40698ad31072 0x1cc09588c30fe6))) (q (q (w 0x24c40184810cf2 0x81c48e81ec80e7 0xf2c30240eb8f0e 0x48439a84570206) (w 0x179c3dc80eb0dde 0x47403388030b22 0x3ae049807301b6 0x272c1bc832f0695)) (q (w 0x217c31984530c0e 0x208c3b4887711b2 0xe34049882d011e 0x19c07580790dde) (w 0x200c03980db023a 0xeec5d340738126 0xc6e43382ba81d7 0x2c47e8123021d)))) (q (q (q (w 0x8b432443bb801a 0x56c30682850bfe 0x6c42c785df05be 0x1bc45543cb858e) (w 0x229c1dd85e887ab 0x11de23e87fa8777 0x2752262c4d31509 0x11f43ff45b3801a)) (q (w 0x17b623e86de8bbf 0x229c07385b30775 0x134c14e85aa8777 0x229424a45f38b1e) (w 0x45a302c8fd0bff 0xf2c39a40b98172 0x1b5a1e5c7b91066 0x181e16e8855156e))) (q (q (w 0x2422363c03f0691 0xbb41ff4723875a 0x34c15842f185e2 0x4f40a08acf050a) (w 0x181a09ec14b028e 0x29b449041418b1e 0x183433584d30982 0x15d20a3c60f109e)) (q (w 0xcfc24a814b8b02 0x10a420183270676 0x23f40a08147120e 0x56c0918477114e) (w 0xa841428129050e 0x39452683d9015e 0xeec47e88a70bbe 0x12bc25885348283)))))) (q (q (q (q (q (w 0x181e24988fc828f 0x1d7a3b5c47d0f51 0x12543c3c423084e 0x231447e81411326) (w 0x21264ac88a707ce 0x23f4452858514c5 0x23144ac8849109b 0x229c1f3814101ca)) (q (w 0x39424984029093 0x229c42483a1064e 0x5061dd88fd0282 0x212623e838f0dbd) (w 0x2f0244ac5070a52 0x56c36488ab88fa 0x15ac26888910992 0x18343078857109e))) (q (q (w 0x215425081410b1e 0x4a44af829d0bda 0x177c24a84070856 0x229c47e8993120e) (w 0x2bc54e82849167 0xf6c1e285e90026 0x4a424784011526 0x3940a083bb11fa)) (q (w 0x1c921ddc8b3114e 0x144442848b388fa 0x241c4af829d11c7 0x250c20381271326) (w 0x229c1f388c5092a 0x213447e83bb028e 0x229c1f380e5118a 0xeee30383bb028e)))) (q (q (q (w 0x81c1e5829d07a9 0x262c1ee8a2b135a 0x5e40be8013078a 0x48c2c78be702b6) (w 0x4a42f6812712be 0x3940a083bb0802 0x26ca0a0c8a711fa 0xe3c2f9417d8746)) (q (w 0x6c4ab43a3842a 0x18a1ddc011002e 0x16c177405380a6 0x1634493805306de) (w 0x46442485290a0e 0x23d410a81230b1e 0x4a42f688550c22 0x22542c6405391fa))) (q (q (w 0x255c05880bb04ce 0x8b436480531186 0xc840ad82711156 0x21a426483fb07f2) (w 0x17bc42b82150942 0x11dc30888f50c1a 0x152c2b584d11242 0x2154307884f0ad2)) (q (w 0x250c09188e30bbe 0x17b421189590776 0x241c2c784070252 0x10ac0a0895d1232) (w 0x123c47e405391fa 0x18e23e87fc80b7 0x742029c05b00a5 0x16e0a088fd024e))))) (q (q (q (q (w 0x14c4ac83bb0c09 0x13745934053914e 0x134c30685f30cd6 0x13842ef8855042a) (w 0x27dc0318477061e 0x109c18185851436 0x2c62f688fd114e 0x2c205dc47d1001)) (q (w 0x49c4af84950252 0x14c213890700b6 0x245a029c8a711fa 0x261a02dc2c70362) (w 0xcfc0a540b1842a 0x1194452811993ee 0x123c4ac83bb114e 0x2a14374426791fa))) (q (q (w 0x1b54542879c85df 0x99e133805286df 0x229a1e5c4e71429 0x23f402982671326) (w 0x14c24888fc80a7 0x38c1e0895684cf 0x3ec20084031186 0x1dac4568695017a)) (q (w 0x250c4ad814112ba 0xeec4ac80530736 0x1daa1eac8a711fa 0x2ec1ea86c900b6) (w 0x49c459895f1232 0x163c1d385ed0246 0x5044ae805311fa 0x56c530876a80b7)))) (q (q (q (w 0x11dc26885ef0992 0x21541d185ab0c1a 0x163c09485ed042a 0x23f42ef805306fa) (w 0x241c0a0895d0526 0x18c02d84a10176 0x16c093895e80b7 0x26342c6405b91fa)) (q (w 0x256c2aa8a690527 0xe8e47e80530282 0xab41eac4a11349 0x15ec1d5836b1572) (w 0x17b410a85ab09a2 0xa34029837d0252 0xe8c2ef895d12be 0x2d8c2c789590776))) (w 0x99c02d88a70852 0x1fcc14111fa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725388294),(7,1026919682631073959),(10,4722911475605470642232),(12,1026919682631073939),(14,657604719695413264),(15,3033037474736217297269997036726999103628779534),(26,96768768532615),(27,14564253847),(29,123159598211216),(30,1753174),(39,247610677356250354299502420008),(41,1704031),(42,7158129430351393734795),(45,2031711),(49,868447),(57,614087779472378416523691958366),(58,1085463728873414795),(65,614090803521052000414520320094),(73,614087779472288341232139903070),(78,13651108582381641228307),(79,916177787583101432530488442964),(82,13355960682153648021546),(88,1657395039200706577),(89,25942769225122153660684405521167855167062856146970),(92,4462655056206179551408873255616652),(93,933983),(102,873798944769106058),(113,118210855911559),(116,963870386017198219),(117,19109680895795185690677187267669344262),(119,819741454247182390),(140,9187473962986691526857),(149,968374536943911051),(156,203417369329699),(158,9150458859502760444038),(159,873792345753075846),(160,1499231),(161,124804368777350),(162,14905419600110310195234),(163,16175112400),(164,873793445264703622),(165,136904768725208),(172,107214464712872),(179,2089335797133173826439968242941962),(181,10846928735012546469894),(182,10847144907794660253702),(183,13355929156955450859567),(185,1121523315976298665),(190,127008761110697),(191,8523413684433464967302),(192,8486331036855224877224),(193,1035927981128999046),(204,1049435481946030249),(210,38690090848697360352673840),(217,2170465435547780508135207559380998),(219,10994520702001000833034),(220,2150183021712667094620374800023562),(221,10994736881380184383498),(223,11678351531),(224,11544125578),(225,11678343306),(232,136351656902713),(235,1026919682966642856),(240,1121528813870096557),(244,51680335159311),(261,4722875446808451342353),(269,38689869460746878073782314),(272,9187564032778806075537),(275,131953275027600),(276,833265998702715032),(279,14362787926),(283,891425031574052344718489354278),(287,11289668611578937106450),(288,52174511276858908223245567086349860904),(290,12081062034),(291,12215279762),(293,21269940092461194381818278452522139677),(298,9150404798711757217846),(307,1810527),(328,1812127759),(329,75264635367607107359219900),(336,116010826260627),(341,1121523315305160857),(351,4722789853673566847002),(359,247606446115881701997610811420),(375,1657403835293712488),(376,14497276099),(380,14794739153262386675778),(383,130872714015405558066536474),(397,94907429023652301324623898),(398,12027736550504451858438),(401,126458200129735),(402,117661167575174),(403,126457260597382),(404,126458200121478),(412,12416573609),(414,532377692250503800826799186058),(421,247615514018863101733507317766),(423,101167352111273),(426,1080992019110232232),(429,1630361895557636173),(433,1558304301117038618),(438,1085489020191482032),(439,13577884602226021564470),(459,118761685926071),(462,8412728724089973784721),(463,487304290122605574901487157182466651111458),(465,616566985757457366597393121375),(466,8892357580805304238225),(471,2028466291749516060052333485178886),(477,1597535),(479,12470404365078758055954),(481,14363033811),(482,14228807826),(483,14363025554),(485,75264524642109967430238402),(489,931043344366741608341088698420),(490,136904701575337),(492,1035946121862725766),(495,65289853522526062416937096),(496,1026942225639678146),(508,15503786079),(528,2434136767347830231678982132613144),(538,9187505488733100589209),(540,11677712430),(544,103916131229862),(545,118209849516210),(546,127008090284167),(558,123314123386407213708361757),(559,8590688323),(560,247616118703174372530829410332),(563,8412728729037172129949),(565,11142099159290017587238),(569,1008927826257715356),(570,12765583798204147130397),(571,15435874399),(572,193522167455817),(573,12323460919185893883918),(575,1504258906229702670),(579,1121523315976626377),(587,123324084731801904668377138),(589,194620672491619),(590,194621209362531),(591,1360113478899417105),(592,227),(610,1657391190909968401),(613,75264192600716640590938286),(620,2454431560583041301546289728946210),(623,8560329705972183711912),(624,132506990485703),(625,297137347494716228791800496162),(626,13282196226605859799080),(631,1085497267669303441),(634,1117024664621220008),(635,9150634525731381903510),(636,136355885293748),(646,500915750973232424705161973518060919259202),(647,1639371844329504812),(650,75264524556531677361733805),(652,131957301805228),(654,12618090917005437370455),(658,33853944681719847509622818),(680,1639371844329496620),(681,1675405039931916340),(684,136355885252788),(689,911162559004888571988586995760),(702,1121523865061097589),(705,797233352922775664),(712,28992077918),(719,14351864145614343323654),(720,96218408665226),(721,14942159955973048975366),(722,14315123789751604543522),(723,15089887040847405711394),(724,3449143),(725,4722875446807511892016),(726,232760536037143348928926007322),(727,3547451),(728,27717009502),(729,118207567487111),(730,3350799),(731,3514641),(732,3547409),(733,2028448957264014187371642338213922),(734,3186967),(735,1540348726613663766),(736,3186971),(737,111829881547431942942285874),(738,3514653),(739,3547421),(740,14499591230488700059682),(741,100616455241874),(742,14794739135668052885538),(743,14499591248083033849922),(744,3187043),(745,1008889887535808604),(746,3186983),(748,2150183023526277184971203076702218),(751,16107044959),(753,1441222257623244817),(754,28412708573288342992797710),(755,3547439),(756,118209782169742),(757,3219763),(758,9664454672),(760,163354646046384696539016463816118745096239),(764,3547447),(765,614054529363309102598229131288),(766,3350841),(767,8412728726288929980610),(768,4722789854223926706202),(769,1441222253194059793),(772,1116992772810154000),(773,80273610948675),(777,9187527987483609186358),(778,3547457),(779,3187015),(780,2028448957264014187361744988487686),(781,4722884453457749278807),(782,14647165200672710262850),(783,3252597),(784,14942313105852063088706),(785,15052993570294320398402),(786,3318099),(787,118761684885575),(788,123709554401361),(789,3023183),(792,576519582283071502),(793,3514703),(795,3187027),(797,1035908187906162790),(798,316949224343168704206558650393),(800,3449175),(802,3514711),(804,11585037196439035723823),(805,75264487744095128357609640),(806,2332704912893443004169322554957849),(809,3514715),(811,118761685434439),(813,80273610948722),(815,36574286124868479958515768),(816,96768768688273),(817,103371643502713099489304598),(819,702641815480746012),(823,2941263),(824,3481959),(828,1116972981198831736),(829,100059182391339),(831,3416427),(833,2974043),(840,98967590600810),(843,1657386792527921249),(844,193521630584924),(845,96768768483371),(846,3383667),(847,35063091988392191936053318),(848,35063092006408789468790858),(851,1121528813870399686),(855,15503646855),(857,1049431081818857606),(858,3449191),(859,12322906983029065572432),(860,2842959),(861,4722789854223926640666),(862,131951059804241),(863,833263249520951440),(864,27918336094),(865,28186771550),(866,28455207006),(867,4706053881015717925517962442309766),(872,1558304301049856026),(873,132506990485680),(877,1441222253462618141),(890,684627416971264024),(891,1121528264047395029),(896,1035907085978312785),(907,576519582350270546),(908,13761568335255637671942),(913,13651540937845836177511),(923,9039931532844889342146),(924,136128400889713847613745612530154444308486),(926,819754099772031030),(928,80273610948666),(931,1121523315238314134),(932,576512433108410385),(933,79171347497041),(934,62128715694127),(936,80273610948698),(938,1008886590141939808),(941,69521167552047272040751238),(943,614091105752709608941368705218),(945,9187582063123053093072),(947,34760417753075723381850126),(950,6715272446999947296814),(951,2974031),(953,101167352152230),(954,108203104088588605979025455),(955,136903694655641),(956,1117024664621359281),(957,112443752355270242096283730),(958,1121523862846480534),(959,7969961822627082592394),(960,14315123789751940145186),(961,1441222253462593561),(963,5030634338326197174999436398035138),(967,1040432681274704047),(971,1049465169229701263),(979,1008923972396064826),(998,34760417753075723381850138),(1010,123159664664662),(1042,1116991675178483832),(1053,8264925050529462878257),(1054,9187582055974079889602),(1055,75264192600716640590872729),(1056,196819561537603),(1057,196819561537571),(1058,16616688715104353167133541411229655046),(1059,9150621011627119288416),(1061,70375052902448),(1063,3449209),(1064,8892393607397393498168),(1065,4722911482203211235376),(1066,1441214009541328913),(1067,3383599),(1068,15089945614031377539106),(1069,4722911482202540408888),(1070,23690477662),(1071,576514084926324816),(1072,96217603334167),(1073,38689869460746878073749542),(1074,4464634545523806421080),(1075,100615380738099),(1076,74962256293719262832951494),(1077,136352528539703),(1078,8855401009271242760281),(1079,70126220951324129169359015),(1080,11142297321521979711530),(1081,175929444204591),(1082,1080949679992873053),(1083,28723642462),(1084,4722789852024635015190),(1085,1080949679992578107),(1086,101167352135703),(1087,12987016787982040104977),(1088,11142315338119512449038),(1089,124523824041332733221929008),(1090,1396182408629731366),(1091,132506722082992),(1092,118211527385238),(1093,126457864577158),(1094,2629947),(1095,1121528814205984944),(1096,1044962122311065775),(1097,1121523864993988761),(1099,3514721),(1100,14905419600110645796898),(1101,3481935),(1102,9187577554574884929689),(1103,15033442362),(1104,15033442394),(1105,13208413748962376736809),(1106,1026944424931295426),(1107,1753183),(1108,3481903),(1111,38689426680315922522431502),(1112,2810191),(1114,1040432131183337622),(1115,1040455773099180175),(1116,1121530462063755417),(1117,1117015865104793657),(1118,14315123807345938333762),(1119,3579091739248066789424),(1120,7158160941804285935750),(1121,96217603424395),(1123,2892111),(1124,3416411),(1125,27506309415048039130251290),(1126,9187564039927108223160),(1127,136353804197974),(1128,132505111470256),(1129,16644833409),(1130,72846045714490915384860847),(1131,1544791853705510950),(1132,576514084926357584),(1133,1035891143059628115),(1134,126450683011155),(1135,126454307012669),(1136,10469916733),(1138,13208413754460270542886),(1140,1008869545362612320),(1141,10537025560),(1142,972895731307430035),(1143,9150670557827942449320),(1144,16711983288),(1145,132505715417264),(1146,3481969),(1147,827042477460491792596444201032),(1148,1441222253261217809),(1149,3449203),(1150,1835103),(1151,1035927975893524519),(1152,132505110683697),(1153,38690090848697360352739384),(1154,13651108582383788974135),(1158,10335928343),(1159,3416435),(1160,100616455241779),(1161,11142315338119445266446),(1162,136346555850807),(1164,136349642858551),(1165,1445688469694529562),(1166,136351119769643),(1167,1441222257623359536),(1169,1008923974476578905),(1170,3481963),(1171,103915594293390),(1172,96218677321870),(1173,11585073225236054728730),(1174,98967590600818),(1175,1008927826593251472),(1176,38689574254271261716135983),(1177,1085497268072218825),(1179,131953073455153),(1180,131951059410991),(1181,136905573990505),(1182,118211594215559),(1183,1080963428250878096),(1184,74962293209726508034818248),(1185,8412728726839155589314),(1186,103915929870492),(1187,9187505493132019597506),(1188,136351858401432),(1189,136904768684149),(1190,136903694680169),(1191,136903694032953),(1192,75264635363109006095352008),(1193,1914089222441615402),(1194,66526762164272),(1196,1876063),(1197,8892357587952331268290),(1198,12214591542),(1199,10201325592),(1200,79172487995407),(1202,136905573990569),(1203,8412544060559849750675),(1204,576514084926357592),(1205,4722789871818260496410),(1206,2312442300053332916468614301057042),(1207,1121520016703504534),(1208,571997214079711165617330774162),(1209,7505387856700126030729720984199195),(1210,1121528813870252208),(1211,8412728726838417309849),(1212,132502963167313),(1213,113650834045464184061886489),(1214,3948044635120968810538),(1215,4722803380417381089350),(1216,72846340898429289400500397),(1217,287236849347507371761057022026),(1218,18943669405368483423012558906721632274),(1220,1085494518957400233),(1221,1080987619922960528),(1222,9187577559523492823249),(1223,8486475169637500256450),(1224,1121523865061089449),(1225,1121520017039089872),(1226,100953275899619970961358928),(1227,8486331036855090659496),(1228,21270102386405180730532719012604477506),(1229,130307229155533),(1230,38689869402176441069002778),(1232,13208413754460270772294),(1235,13466420430076284846086),(1236,1612380482799722583),(1237,8560329705974331408578),(1238,1121530463808970968),(1239,75264118786712700272050370),(1242,118761685827767),(1243,12322934004627232448586),(1244,1121528814205984976),(1245,6420160574466575908998),(1247,9187505488733838868674),(1248,1441214006856900633),(1249,10470252679),(1250,1878060425422848074),(1251,3039579),(1252,1508769654561849426),(1254,13208332681419164295238),(1255,238052857839672),(1256,2941275),(1257,264950604278852041718247383122),(1259,98967590600762),(1260,1666466560019808338),(1261,2271889873848535090615370251567138),(1262,34760602292582301121052759),(1263,247605539200129040543652315146),(1264,4381495706021261461097490666356870),(1265,128457260727661745998151750),(1266,14564352146),(1268,118761685926041),(1269,38690090848694061817856056),(1270,1026942224498704541),(1271,1693423836756484184),(1272,12618090910408166268950),(1273,12618090910408166268998),(1274,122105197364106410166902818),(1275,118761685942470),(1276,1040428282691272873),(1277,1085494518957547718),(1278,972895730301067417),(1279,1504253958830006342),(1280,8296332500252484392701897606357010),(1281,34760011924705551143452694),(1282,122407429021691294629068866),(1283,576522881220722776),(1284,13318999609771288756258),(1285,127008761258150),(1286,1040450275608019079),(1287,226507985715248),(1288,101167351947411),(1290,8560329705974532849858),(1291,136904768413877),(1292,14430118089),(1293,127008090284233),(1294,118761684885527),(1295,1666466566462398514),(1297,9187564041576979701936),(1298,4722888963654916227154),(1299,111229698818183583327068231),(1300,792372905794208221731897073678),(1302,136903694680245),(1303,1085463729074946190),(1304,1121526614914212056),(1305,96768768704678),(1306,1085463728604979342),(1307,1044962122311000233),(1308,1630361895557619754),(1309,1085497266528559277),(1310,8265118744350733107257),(1311,1634898480936575074),(1312,13651113095330338922551),(1313,9150670557827942441133),(1314,1950085030084952078),(1315,4722636731286102032410),(1316,968389931650171026),(1317,1121528813870317752),(1318,1035946125889290374),(1319,3367548648892260790728930442054176270729756678),(1320,1040432681274695830),(1323,1441222253462552605),(1324,8486326528305781686406),(1325,111829918476942290041921591),(1326,1878064824006098994),(1327,4722789847626051567654),(1328,11437499272096421175334),(1330,128107534688406),(1331,1360113478899384337),(1334,118207567044679),(1335,7342512083313423121744144143638577),(1336,1878064273109434418),(1337,15571148995),(1338,824243403734728790),(1339,1072111691360620170398830813226),(1340,7158165463547868733606),(1341,1121528813870399654),(1343,584376614251204040031361687691),(1344,13651113095330943262770),(1345,1121528814205796553),(1346,202317723664401),(1347,13577380161131920097297),(1348,1008885488952279121),(1349,193521630584920),(1350,163425616307353245215308726278),(1352,8412526042313250930856),(1353,14832787611),(1354,1040455773099180166),(1355,3247018815225808371782),(1356,127008760193063),(1357,1117025214175502509),(1359,72846193360509896266252482),(1360,9150593952648576835612),(1361,1116976276981891161),(1362,72846340947976033335263408),(1363,123155772055610),(1364,136903694917816),(1365,1504261105521393734),(1366,100952020976052764485795854),(1367,126457260597387),(1368,75264635254997872939532440),(1369,968374534997622918),(1370,8486321992267675230262),(1372,1121526065158389941),(1373,8486475169637634564296),(1374,1117024664621359272),(1375,131957033476281),(1376,13355929156955920621615),(1377,1508732266602610702),(1378,15200693639618360639505),(1379,9003074067446503940253),(1380,436900844592824345),(1381,118761685573767),(1382,1117024664621293736),(1383,7158165463545855164550),(1384,1117015863091470423),(1385,1117015867252736089),(1386,8486470648993630552214),(1387,16443400371),(1388,1612345848116207654),(1389,131955691233424),(1390,1103483076057931942),(1391,8597218685024632193218),(1392,963853889651286074),(1393,1008889887065841751),(1394,96768768655499),(1396,74962256293718159898493070),(1397,1121514518809747640),(1398,1080963972637270070),(1399,175928370495544),(1400,53332622934104),(1401,576512433309745181),(1402,824254949143756935),(1403,945838393240854617),(1404,13208386729564038815782),(1405,1914089222441812010),(1406,702640713217318993),(1407,130303940485286),(1408,96768767614991),(1409,1103483076057677966),(1410,16175112368),(1411,614091105974070521880817033383),(1412,9150666051479267508390),(1413,1116976276981882938),(1414,2028374673607142817089751238328326),(1415,15571148998),(1416,1121530463808970936),(1417,58639691477378641496719494),(1418,12322888965331752198158),(1419,1117019159076413545),(1420,12618581870388051640342),(1422,1117027412192166038),(1423,968375087236792473),(1424,13651113095330339184727),(1425,124806650757288),(1426,16443138194),(1427,79172488536145),(1428,7859263338288086687922),(1429,13872496542763753201720),(1431,544997683627483183),(1432,1035946674638094428),(1433,968375087236792467),(1434,1040432681274720431),(1435,1612345298024849446),(1436,1040449723772100783),(1437,1040455773099319471),(1438,127007955804335),(1439,11437499272096421175318),(1440,108203325485551235583762519),(1441,34760565385583354886971479),(1442,75264524642109965081100456),(1443,1035891143395270746),(1444,123152483745867),(1445,11843327642267988451354),(1446,616566986089552809718844162242),(1447,1008905284121591904),(1448,544988887534731344),(1449,792729753228730503),(1450,1035926881885814886),(1451,1441222257086529583),(1452,11437247068317056942099),(1454,16711983320),(1455,1540348726412509251),(1456,16644964481),(1457,1253471),(1458,132502896590993),(1460,13208337187767973240879),(1461,8523413693229155344550),(1462,511805949951477854229682835761996606349346),(1464,8560329705974331482306),(1465,10847144907794660253719),(1466,126456924520550),(1467,411078048925814595148352666896638757109794),(1468,9150404814659709632569),(1469,132506722214096),(1470,1121530462734844057),(1472,13355924648408021164079),(1473,10067492891),(1474,111230326070596805665177648),(1475,134156258082877),(1476,175933739761724),(1477,18777373921608059924081185396179214370),(1478,112443752355270242096021554),(1479,10884029392041627942946),(1480,111829881506892948957519927),(1481,132505111232685),(1482,436900844861259805),(1483,15975398314778928013338),(1484,13023919262985399754778),(1485,27203930336646697224339496),(1486,4722803383716654219293),(1487,134156257042493),(1489,594245071879327059109264850984),(1490,122407096840672632358789126),(1492,1121528813870252237),(1494,503637843795665278203456558679590902759458),(1495,136347495292971),(1496,131948911910955),(1497,109412029912708484048576559),(1498,98967590600794),(1499,1080990361923018823),(1500,871584749912845593437014835292),(1501,136903694672053),(1502,8486186877131357364311),(1503,79170877382671),(1505,702619822093459483),(1506,131949046538321),(1507,79172488405073),(1509,129757137567861),(1510,1116971880478531599),(1511,103371643597290340931526678),(1512,12322934004626560786446),(1513,1035913683047768091),(1514,74962256293718160435437736),(1517,1117015867252219962),(1518,1116958684795871261),(1521,12322934004627232448526),(1522,5608467799828595679289),(1523,116010759012502),(1524,1008902534268649615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe423b8723135d 0x134434e85750a96 0x85442a85ab0c1a 0xa3405d83a30bbe) (w 0x2d8c4af81290bda 0x23f42c7805b0852 0x18c453805306fa 0x5044ae83bb12b2)) (q (w 0x2864453405b84ce 0xc32029c05300b6 0x16c202dc81d0fb2 0x2bfc29c406380a6) (w 0xcc01784028177 0x17a420183270067 0x48436b414181ca 0xda61b4836c84cf))) (q (q (w 0x2c7a1b6c4f31321 0x2d744a843a3854e 0xfe602988d88777 0x200a23bc06f0039) (w 0x2abc201447d8b2e 0x43e0a080e5021e 0xb6a0a0c30108e5 0x14c4b444738412)) (q (w 0x15a60e882e089bb 0x1226029859d0911 0xc722c7c0531095 0x5ec267431d8c2e) (w 0x14c361417b8642 0x16c602989548643 0x177e029885d1771 0x4722f6c05312d5)))) (q (q (q (w 0x14c1f845ef97d2 0x1236029848c87e3 0x11322f9c05310fd 0x14c225444d80a6) (w 0x112602984488897 0xfd2245c0530915 0x14c1fb43f580a6 0xfce02983f287ef)) (q (w 0x220a227c053089d 0x14c1bb460580a6 0xde6029837886ef 0xdea1bac05306e9) (w 0x14c45f437b80a6 0x183e02988788c0f 0x1642308c05310b5 0x14c360459180a6))) (q (q (w 0x1a5602988768cd7 0x260a34ec0530d89 0x14c47b46c180a6 0x18f6029863c8d87) (w 0xafa362c0531401 0x14c4ff42bf80a6 0x1c8e02989948d93 0x217a21cc0530871)) (q (w 0x14c431476b80a6 0x212e0298a249093 0x2bc232fc0530cbd 0x14c564484d80a6) (w 0x216e0298af290ab 0x2ab242ec05310c9 0x14c2f2485f80a6 0x180602986008bcb))))) (q (q (q (q (w 0x2d422d6c0530b59 0x14c498486380a6 0x21de0298b9c90cb 0x297a10dc0530435) (w 0x14c457487980a6 0x7a602981e890ff 0x2e5235dc0530d75 0x14c597488380a6)) (q (w 0x1d36029874c912b 0x2662453c0531339 0x14c48148ab80a6 0x82e029820a915b) (w 0x52457c053179d 0x14c2df401580a6 0x24e02980928b7f 0x198a3a4c0530e91))) (q (q (w 0x14c041466380a6 0x22ce0298a068107 0x69245fc05313d5 0x14c12541a580a6) (w 0x14e02980728497 0xeba039c513111d 0xdec1c1806900da 0x231618a834d0d6e)) (q (w 0x15ec2ab819b1259 0x2a0c27881df0aea 0x236641084371446 0x17fe41087dd0bfd) (w 0x130414681891309 0x19c416c82bb057a 0x191c32186150b5e 0x31c140879e91c7)))) (q (q (q (w 0xee44718663017a 0x97439981031196 0x774496824905a2 0xd342c683150582) (w 0x15b42b982011056 0x20c43db84d109e6 0x14d429c89b91002 0x251c21d85110e22)) (q (w 0x264c3f885ff080e 0x1f7441088d9114a 0xb4449643b9903e 0x25944c68ac70b1a) (w 0xe8423385550fba 0x1f74410895b0862 0x17fe0fd843888cf 0x1fc2465c06700de))) (q (q (w 0x10e456f81f91352 0xb642278207075a 0x18bc30a88c90d6a 0x232c1bb86350c5a) (w 0x1edc496810303b2 0x20041608261069a 0x134429982870b1a 0x15d44b28579131a)) (q (w 0x15544d6882b1062 0x1bb41d0837d114a 0x20844ad8431074e 0xee423387330fba) (w 0x119e32283f48773 0xf2a46bc8d707e1 0x14f21e5c6a705da 0xca436342298452)))))) (q (q (q (q (q (w 0x2d52194c0e501c2 0xc40c146c7862a 0x7e43cb81fa8063 0x1f8c5b487908f2f) (w 0x75427148d98ff6 0x16ca471c52b0a52 0x1074311402f805e 0x99415645b38832)) (q (w 0xd340d885e4855b 0x23de1cd8ba891cf 0x23f61518add0af1 0x23b2481c2431665) (w 0xd9429448ed81be 0xe4432e86930916 0x15e427887368723 0x115424547378af6))) (q (q (w 0x29941aa490786fe 0x242e0cd834e9213 0x28ea48bc18903d5 0x15544d649218a26) (w 0x26e40ef89749263 0x1d6e006875a926b 0x2dda271c19109c5 0x179c5144917922e)) (q (w 0xb0c16d49518c2a 0x6bc2d181450512 0x7b40ae81630352 0x6be30a85e703de) (w 0x15216dc07b145d 0x6c415f40558026 0xe2c24a880e92ab 0x231c1bc495786fa)))) (q (q (q (w 0x122a463c38b091a 0x23242274959871a 0x271c227495d8c5a 0x22c428e495f8a92) (w 0x5e426748b188fe 0x25a61db85ec92c7 0x13fa4b5c3b7089d 0x12644e946838d06)) (q (w 0x26164d3850e9307 0x94418c81671519 0x12c25481cd0136 0x12f442084bf12e6) (w 0x28e427f85410a92 0x19fc48786b5089e 0x1264316862f1192 0x16745a7409b869a))) (q (q (w 0x16742cd880c92e7 0x203c2f88792930f 0x20143e188091016 0x266621c89958b3a) (w 0x55c0a8815512e5 0x267e2ce87c4933b 0x54c49084f90b19 0x165c3dc49a3844a)) (q (w 0x269e2cb8838934b 0x16324d4c59d1011 0x20d24d7c51303b2 0xedc3ff49b18b36) (w 0x16b24d9c59b0fde 0x1ffc39887b5058e 0x40c3da45ad8b36 0x166c2d687ff0e62))))) (q (q (q (q (w 0x26f62ce880a8b5b 0x271e490826112e5 0xa1c44f83391331 0x272e2ce880e9333) (w 0x10de5b08437130d 0x20924eac5971065 0x165c33c48258b2e 0x16e2cd805a93cf)) (q (w 0x40c09185970e69 0x13ac4d1853893d7 0x2f0a4d1cb610a6a 0x166c3da49ff8c92) (w 0x27fe4ff87fc9403 0x1ffa503c59b0e61 0x166c3874a138b36 0x288e2cd87ee9443))) (q (q (w 0x190a512c3b71361 0x277428e850713c6 0x1b82321c499062a 0x1214174861d0712) (w 0xadc1b1844f079a 0x187c4b98249171a 0x10e4345821f0432 0x28e40d681b10a1e)) (q (w 0x194c33f890f1556 0x12f4339866d0c66 0x261c28d88d30ab6 0x12162548499069a) (w 0x167c5d283bd089d 0x6b428786890d1a 0x19fc51c8137036a 0xd34339866d0ca6)))) (q (q (q (w 0xef411e895e8d1b 0x6d40d6898492bf 0xaf45cf8362930b 0x1a142d78653057b) (w 0x257c4c28a390d0e 0xf5c2a049dd869a 0xecc340897d11f6 0x167c4c288bd1472)) (q (w 0x210c4ee8107020a 0xb9418983190d1a 0x261c28d84a9090a 0xf5c350468d8932) (w 0x1a0447d84470ef6 0x1674402444789fe 0x41c0da82bc92fb 0x257e082895e857b))) (q (q (w 0xecc22784470891 0x257c00486ad0c46 0x12f40158313057a 0x194c4208843097e) (w 0x1a0434285af0d6a 0x13cc34684ff0d0e 0x14e429a84d10ada 0x1f944df83570a22)) (q (w 0x261c20384990c86 0x234c2ad899f133a 0x22844e5834d12fa 0xaf644f89a9137a) (w 0x14444df84a11429 0x234c15e84e71372 0xaf64cf899d130e 0x111e037859d0dc1))))))) (q (q (q (q (q (q (w 0x1a1e4de88e71141 0xaf4100837d113e 0x272c45888a08d1b 0x261c469888f1352) (w 0x5bc44f495f86fa 0xd341bb862d0cfe 0x141c4de837d1142 0xe9421287e512be)) (q (w 0x26744cf868d11a6 0x257e15e8987080e 0x25f62c6856d110d 0x6c41bb876f0a09) (w 0x227c4de8499069a 0x272c44789a91142 0x1a344af83a906d6 0xd041be898711a6))) (q (q (w 0x1a9c4d4468d857a 0xedc54b830f062a 0x1f941be84071396 0x22841a688d3084a) (w 0x267415e89bd074a 0x1a9e2508987133e 0x25ca346c68d088e 0x223c0b98ab90432)) (q (w 0x1dbe4c388d309ce 0x86410e8ab912e5 0x257e4c388d30a66 0x56c1bb866f097d) (w 0x249c4c2c1f900ce 0x26140fd4927935e 0x28e451f8ae4930b 0x249c4c281a70382)))) (q (q (q (w 0x26f424c88a1069a 0x25f429b84d10ada 0x12843b789a912be 0x1a9c1d4836b1396) (w 0xf841a0868d0872 0x26744cf82bd06fa 0xdda15ec8d3130e 0x1ad431984bf1602)) (q (w 0x126451c86810d0a 0x1f544a389d487c3 0xd341f0468d857a 0xf840d3898487c3) (w 0x269a1f0c34d0932 0x1f444a346a78772 0x261615e8597105a 0x4400b801b13cd))) (q (q (w 0x81c561837693bb 0x278e2cb86ef179a 0xaf24f3c4e714e5 0x31c3d04a298926) (w 0x2692515c5970e26 0x23242278a2f93d6 0xedc346834d0c7e 0x11f421188cf0d4e)) (q (w 0xaf421883070616 0x7ac480816e9477 0x195432885e7124a 0x26944f581b1089e) (w 0x133c0ad81790872 0x27cc4c28a2b061e 0xedc51d851d13e2 0x11f41a686a70942))))) (q (q (q (q (w 0x10c421988cf0d1a 0x101c18583070846 0x268a219ca29057a 0x28a415e81e50252) (w 0x16341328adc9203 0xb624d1c1790882 0x1e84163892b111a 0x49c0e885970e6a)) (q (w 0x14e410089a50246 0x86441289a31452 0x14d40ce89010872 0x223615e8a290a72) (w 0xc344a183451429 0x14444f5888c9203 0x10cc15e890108d2 0x2694514814713ba))) (q (q (w 0x190c467488d88fa 0x1d7c1808427130a 0x2754250847d111a 0x10cc5148407028e) (w 0x10ce4ee82bd0d4e 0x55c0a881551049 0x20962cb87a08ebf 0x279c3e0864316e9)) (q (w 0x251c34680110f7a 0x10a43538a29080e 0xb62346c2bd0866 0x22363858799051a) (w 0x1904446887d0cc5 0x113c32a864f0c2a 0xd34168825d17a6 0x1fec41387b111ba)))) (q (q (q (w 0x1e6a331c2c116aa 0x56c2d784411256 0x1cbc46b86470206 0x190c1db851d0f66) (w 0x1e4243ec3150582 0xfd414680bd0502 0x19cc30a864505b2 0x1c0c24c84bd0cea)) (q (w 0xb0418a887d0ffa 0x2ed212ec25d05a2 0x198c12e86910c86 0x15b42b9858d1242) (w 0x14d410084d1033a 0xf2c23485110a72 0x51c01e84a10d1a 0x1a9c21984290876))) (q (q (w 0x97651482bd080e 0x16b216cc5971059 0xaf40918a010362 0x2242219c25d069a) (w 0x20a43ce8a510ae6 0x2f406385ad8b36 0x193c32089f10a3a 0x26c425083b70892)) (q (w 0x28842148a23080e 0x97415e8b610876 0x10ce1a684330872 0x281c321c1031401) (w 0x193e12e82bd0246 0x113a331c59b1051 0xfcc31f88c90c9e 0xd344d883b7080e)))))) (q (q (q (q (q (w 0xaf45b084291446 0x19c5c1463f84ba 0x31c2d687670f9a 0x26c4250863f017a) (w 0x28842148a23080e 0x97415e8b610876 0x1ce422745ad869a 0x178409188c9140e)) (q (w 0xd5c2f281ed0712 0x10dc02d81291272 0x97415e8b610862 0x206c3758bb100de) (w 0x4a42cd87610fae 0x10ec51080c1018a 0x16b421c8433069a 0x2d842148a23076e))) (q (q (w 0x280202dc25d057a 0x9742d684390362 0x24e424f86ea8867 0x179c219859b0252) (w 0xedc02d83f30c8e 0x2d842148a23080e 0x16b421c82bd04ba 0x974509825d1362)) (q (w 0x16c2cd882e80b7 0x1abc191405b84ba 0x272212ec33b064a 0xaf61db86b70932) (w 0xedc1ba86b90891 0x49c4c34323862a 0xdd61a6882e864b 0x1e72219ca130b36)))) (q (q (q (w 0x113c0bc8655172e 0x128416383b7099e 0x10de2cd8a011362 0x113c02f805d075d) (w 0x18b42dc88c9010a 0x24dc03783770c6a 0x1d8421984370872 0x284c24a837d1036)) (q (w 0x198c1888317061e 0x281c2cd86eb062a 0x190c4c3805b0246 0x284c4c38123140e) (w 0x261a02ec9870252 0x2aac417405f8252 0x10ce5128a12810b 0x1124080845b0c31))) (q (q (w 0x104c205834b089e 0xfdc1f880c1018a 0x18bc46486410866 0x48c50380850c5a) (w 0x206c3eb876100ba 0x16c24a837d0b36 0xc945108a13130e 0x40c1ba844e80bb)) (q (w 0x281c31688c91402 0x12541be8123010a 0x166c509805b130e 0x1743f78401075a) (w 0x2802060c05b0b36 0x17e414689b1167e 0x21407286350f3a 0x12541be80c1017a))))) (q (q (q (q (w 0x2884509898700b6 0x166c02e87ef064a 0x30418789f68183 0x1743f7805f15b6) (w 0x261c02d84950b36 0xfdc4d989b080bb 0x31c042862f0c82 0x288c50981271442)) (q (w 0x2c3a02fc59b130e 0xc3c18a866309da 0x2d843ce805f0183 0x1f64511805d114a) (w 0x17e2cd8987103a 0x1f6445280c116c1 0x261c02e859b103a 0x3141a540c19446))) (q (q (w 0xfdc2058097018b 0x27cc51085450892 0x26c4153854b1366 0x1d8402d857b0aea) (w 0x229419584511036 0x284c2cd881d0fb2 0x2d84511898700ba 0x102c07f80c4864b)) (q (w 0x27cc191844b07ee 0x114440d87611366 0x20743ec88a50656 0x11b45038a130b36) (w 0x26c4511898700ba 0x13b409386631442 0x23244878641064a 0x304042862d0c5e)))) (q (q (q (w 0x284c4528b6100be 0x261c40e87d900ba 0x260c417405f8b36 0x284c228859b09a2) (w 0x52c33189b100ba 0x2d8451189b11366 0x10e2042c05d00b6 0x226c448837b00de)) (q (w 0x112406386510f3a 0x20bc250834d1406 0x26c44d9808509da 0x288c509845116c2) (w 0x49c51081290dd6 0x20743ec805d114a 0xfa042c9870b36 0xd24266819f005a))) (q (q (w 0xc5433184ed0af6 0xdf40938085061e 0x2d8402d812900be 0x1f644c3805d114a) (w 0x464511859b103a 0x207402e88a508ca 0x2d844c3859b0fb2 0x1624114402d80b6)) (q (w 0x17617887bc807f 0x17e4d68adf0ae9 0x263c273876f0995 0x15fc2c084e1153e) (w 0xffc5ae805f0aaa 0x18a41b1408580b6 0x17dc44d86531556 0x27540e88b3f0bea)))))))) (q (q (q (q (q (q (q (w 0x2144698825134a 0x100418780bd01ca 0xf425083ff13d2 0xeb4016805b00ba) (w 0x28bc46940c1876e 0x2a7c2b7803e81ff 0x16c5ae88cd12b6 0x227c01fc5550aae)) (q (w 0x17c4f4840101ca 0x466016805b05e2 0x16c466803f1561 0xbc42c0805e807f) (w 0x1284042419f80b6 0x1004072805b05e2 0xedc06080ff007a 0x2161d6802d00b6))) (q (q (w 0x269c060c3b91395 0x11fa042c02d010a 0x126446584bd0cde 0x1ff418a8bb503b2) (w 0x163426885330fc6 0x259402f87fb04c6 0xf941be898d0aea 0x2a7c24a85551262)) (q (w 0x52a07fc8cd16ba 0x1b7c07f88a509e2 0xee402d8b5d0252 0xb41d6808508fa) (w 0x21445080850f82 0x3fe2aa8574810b 0x766469805b0295 0x155447383a5088d)))) (q (q (q (w 0x10e42ba889f137a 0x14dc1be820112be 0xb402d81d90a6a 0x22844cf899d11a6) (w 0x8a655d83c283b3 0x1f944ca83c1021d 0xf8435b82d30872 0x9841be853312e6)) (q (w 0x1cdc2c68287138e 0x26c11483070aaa 0x146c02d889f137a 0x156c4cf899d010a) (w 0x13cc27884d11142 0xb40ec84e71352 0x8a2131c8d31396 0xf6c11443238aaa))) (q (q (w 0x76427884e704c6 0x766469802d00b6 0x210422783191749 0x194c35584bd1086) (w 0x1a0434285530d6a 0x272c24c84ff0d42 0x26a41e48249113e 0x13cc273830d12e6)) (q (w 0x267401684d109e2 0xd34469855b133e 0x252c3504263937a 0x272c192c34d0932) (w 0xf0a1a4c8d300b6 0x24c4263830d063e 0x98c25083491352 0x141c2898511137a))))) (q (q (q (q (w 0x214016805b03b2 0x22844cf899d11a6 0x98e2bf89ac83b3 0x131c26f811904b9) (w 0x22844de84a111ce 0x10e4223820106fa 0x15ec0cd89730432 0x223c4d6855709ce)) (q (w 0x76413189b9074a 0x16c4698931133e 0x19b208cc99d005a 0xd7c25e8485138a) (w 0x1f9435b831513a6 0x227c2688adf0136 0x21402d85350a72 0x1264450834d133e))) (q (q (w 0x30408c89a9137a 0x97601688d303b2 0x2b7c04d86b70fc9 0x26a44cf805b09a2) (w 0x88422386868137 0x257c4b985550872 0x14dc55c85750402 0xb402d889f0136)) (q (w 0x9741be899f11a6 0x4644de88a1010a 0xb446981d90182 0x16c4cc857a8137) (w 0x13cc1b688d30ab6 0x46428d805b0136 0x260a04dc02d11a6 0x1b043f2854b1276)))) (q (q (q (w 0x126404d8451033e 0x21402d89bd069a 0x30408c89a91142 0x26e01688d303b2) (w 0x12f418a805f0fc9 0x13442a586810d6a 0x12641a486a109fe 0x26c28389bd069a)) (q (w 0x76406081191352 0x16c469899f1142 0x112202fc085005a 0x2dd41a684990d06) (w 0x229400887d50f82 0x13c4296849508a2 0x1ec204dc5070962 0x194c22780c197a6))) (q (q (w 0xdda08cc123069a 0x113c328889b1196 0x1b9c1be85310182 0x98c0918129092a) (w 0x1a1428181a71462 0x141c1a683250232 0x17c1dc82630136 0x30602d802d010a)) (q (w 0x21404d8a31153d 0x12c43e083b904c6 0x30402f805b005a 0xee4131809b01fe) (w 0x16c016808500be 0x3043ea8b4c8183 0xee4131809b0962 0x16c016808500be)))))) (q (q (q (q (q (w 0x1f0415e87d48137 0x12cc54f87d100ba 0x12541be85750a96 0x17c2c080ff0772) (w 0x16c2ba805b005a 0x26e4259895a8183 0x3044d68a730233 0x17c016805b01fe)) (q (w 0x12643ea40c18136 0x1f4402e83150d3e 0x13442a5856f119a 0x2744227419f89ce) (w 0x40c24c834d097a 0xc543d287d50f82 0x6c3e8805d0cce 0xf920ecc011002e))) (q (q (w 0x2de08780b7078e 0x1adc23f88cb0dbd 0xc5425e86730c66 0x257423d410f8932) (w 0x1fec08188cb069a 0x43c39686e70f62 0x113c06283f6821f 0x18bc20988c90c82)) (q (w 0x232c23f88b10c5a 0x1c343d98103062a 0x1cbc3fe88270dd2 0xf408788170eba) (w 0x26bc05b808f11da 0xf24130803f05aa 0x1634093837d0a66 0x4a44528495153e)))) (q (q (q (w 0x1344091857903b2 0x67c27384f1095e 0x17c1dc809b0182 0xfe02d802d010a) (w 0x233a047c20d0b4d 0xb644fb84d11306 0x124449984e10a6a 0x11442328585114a)) (q (w 0x16c3af89dd010a 0x1a9c01f847d13aa 0x9d204dc05f005a 0x2de41281d11456) (w 0x2dc59e89e30871 0xc5416c84cf02b6 0x12840938129119e 0x2aac18786550bf2))) (q (q (w 0x226c04d849506fa 0x27ac1a6844f0ca2 0x17c02d847d134a 0x2de01f89d5010a) (w 0x39441281d1167d 0xc3c05b8403017a 0x26c24a837d1556 0x195432885f91136)) (q (w 0x1a9c4f5834d089e 0x49c4d289d508fa 0x16c042805f007e 0x29cc4d5402d805a) (w 0x5c00d801c807f 0x16e50e8544803b 0x17e4d689310231 0xfda042c063141d))))) (q (q (q (q (w 0x1b6c393409b876e 0x172a05bc02d0f56 0x23d434e40c181c2 0x21447a8562818b) (w 0x19141fb410f8d3a 0x67e10480848233 0x163a0ecca5d0cd5 0x226c34e4221805a)) (q (w 0x98e4e7859084bb 0x21ca15ec9530d39 0x13ac29d42d98c1a 0x15d4156857a864b) (w 0xd26492869c855b 0xc60fd803103f1 0x59413885f90b21 0xdd601680628697))) (q (q (w 0x229423284e91549 0xf0e0c789da8773 0x214a11bc26d046d 0x14e429a820109a2) (w 0xaf61a682bc84db 0x1e6c1e3c3b70da1 0x103431143e18f22 0x97435b43e58812)) (q (w 0x1834358897a8813 0xe1c1c086228817 0xe1e2cc88c68703 0x104e0ff89290305) (w 0x882219c2150b1d 0x119c34a4437858e 0xfc2225c315088f 0x80404243af875e)))) (q (q (q (w 0xd261a4850488cf 0x23ba23dc28f0f71 0x246a23ec14d0a26 0xafa23fc0b7058e) (w 0x8240f544858472 0xbac27f87d283d7 0x23ec2a1449185ce 0x133652285908997)) (q (w 0x1b2a274c8e91011 0xc5404d45318822 0x316062852a8137 0x20042b1ca810ff9) (w 0x1b9c22586dc8b0b 0x178601686948b5b 0x16122f2c86d1019 0x22ba2a2c545076e))) (q (q (w 0xf741e245858c8a 0x17de4f285790beb 0x2032314c4311551 0xde2317c6bd1512) (w 0xcd4271463f871e 0x191e4f387d88c87 0xf8c479895b087d 0x2c145888a4b12ea)) (q (w 0x104406383f487c7 0x2a440b88a32887f 0x193e207880e82e3 0x2ec232ac4f30a75) (w 0x166c5ab46638412 0x15600b80548ccf 0x1dfa0dec1bd05b5 0x165404942db85e2))))))) (q (q (q (q (q (q (w 0x3fe21880fe8127 0x17a1c8c5990721 0x165c2f1405f93ce 0x51e0a389408b2b) (w 0x2b7a2f1c2f1131d 0x29cc5b8466d85e2 0x6e609b81b88cdf 0x16aa1e1c4a70785)) (q (w 0x164c0d245ab8b36 0x19ce288897c834b 0x22fa075c2e901d5 0x15b419146758b3a) (w 0xca606983288647 0xb7a136c59704d9 0x156c0494597805a 0x1a062c988ac8127))) (q (q (w 0x22ca325c2a30c95 0x37c3ad45998b32 0x92e2ce824a81bf 0x18822cec1030e4d) (w 0x1baa22cc45b08b2 0x20ec533468380de 0x9745e846858dc2 0x1a3610386e08d0f)) (q (w 0x764487854511b9 0x1bec14e87b88a8b 0x28dc0ce89f88d23 0x1a864df89908d3f) (w 0x1e22353c215021d 0xa3c41b447b88f6 0xd2c37c46b98f3a 0x13641e1434b8e16)))) (q (q (q (w 0x1b0618a83f089b3 0x51442c829905c1 0x1b7621086210c46 0xfcc3cc80c70e15) (w 0x251c2bd47378d82 0x1d6e1c587b48e73 0x3e232ac21d0ca9 0x24dc2c74347868e)) (q (w 0x12c0e381b88ebf 0x110a3b3c2bb0572 0xccc0594443850e 0x6a41628a768167) (w 0xedc31e41a98406 0xd0c29983548c7b 0x14664cd85188edf 0x1bfc02e82870c99))) (q (q (w 0x1ddc516878d0f4a 0x564390865b1776 0x4400b801b0f82 0x1936228846d114a) (w 0x984115812f05a9 0x9860ce856f0b1a 0x12bc0ac839d0455 0x28b43148495033a)) (q (w 0x674257864d04c2 0xde20acc4ed09ce 0x10dc3da42618c6a 0x1a7447a852b0e62) (w 0xb5615684d1005a 0x1dbc2b78b391675 0xa1c042464d829a 0xb54326857b0edf))))) (q (q (q (q (w 0xb41138123024e 0xdf4250814d0402 0x16341838559011a 0x7740ef849502a6) (w 0xd0c41e8acc844f 0x20ca16ac155029a 0x1ce21a1c79b123e 0x5540a985590ede)) (q (w 0x89c16a8adb005a 0x1254046858d0402 0x15a2113c1dd03be 0x185409382b10302) (w 0xb40a681530b22 0x137c0728b1c85ab 0xe8407f82d5007e 0x89c54f85330432))) (q (q (w 0x5540a681530402 0x77c24a84a10b1a 0xb442540ff83ba 0x29cc3e88499044f) (w 0x14cc1d542d58faa 0x1f7402e83b705aa 0x3fc17d82fd0f82 0x16342a58495011a)) (q (w 0x1e9207fc1dd03be 0x11b43908201086e 0x11942348155061a 0x2cc20efc4ed01fe) (w 0x4a437342d589a2 0x20a40168201150e 0x2d0c224865111ea 0x229427884d1069a)))) (q (q (q (w 0x3fc22881df05aa 0x1eca17ec3b702aa 0xb44b443a18206 0xbf439783a10757) (w 0xbf607f845108da 0x1b7c01680631589 0x1ffc26882010252 0x114416a88a509e2)) (q (w 0x3fc17e81df02aa 0x113408187b685fb 0x4a459343a18ca2 0xe8444d86b70893) (w 0x200441a8451069a 0x20c407f846d0e66 0x229427882fd1056 0x3fc22881df05aa))) (q (q (w 0x27dc3f842fd82aa 0xbf44fb803c8743 0x77c16a88a5067e 0x3fc232845102aa) (w 0xb56016869c83bf 0x52a17ec02d0109 0x25220a5c0ff03be 0x2b520efc14b024e)) (q (w 0x4a409385690652 0x286c19f85910c2a 0x53410089f71432 0x55417888a503be) (w 0x3fc232814b005a 0xb1c39740ff82a6 0x77e1a683768297 0x11b439587211149)))))) (q (q (q (q (q (w 0x1ebc3d288a485e3 0x113610384368653 0x1c0a234c35705f1 0x2a143764533851a) (w 0x199c35c4569906a 0x20a2326c02d05ba 0x20d43ff882f0b86 0x93c4b646518fde)) (q (w 0xb7416f81cb0122 0x171c30a81150226 0x40c16386ba8123 0x20e418a88488227) (w 0x110c13e87f302b6 0x45606d802d050e 0x72e26e8afd0ed5 0x1692127c29d0de1))) (q (q (w 0xa24145878108d6 0x110e0648b5884fb 0xd661ac836109fd 0xd860c88189097d) (w 0xdae447836b12e9 0x11ae3d984990f61 0x1daa25fcab50f35 0x103c45545c7881e)) (q (w 0x1c860d888708d73 0x1862395c1d104e9 0xecc51c804b0632 0xdec1ac832d077a) (w 0x77c38b849906c6 0x1a74492889b069a 0x2d121acc6950ca6 0x64e53d888f0326)))) (q (q (q (w 0x7f20d1c1a30d65 0xe343b543b3960e 0x207c59087e68c33 0x1ace25584a50fee) (w 0x2bd22a2c5450cd5 0x85421b476f801a 0x1dfe0a7893e8eef 0x43e104810f10c5)) (q (w 0x2c223c0c0d914a1 0x1dba0d0c4c90342 0x40c4b547bd81ae 0x1c4437d87cd869a) (w 0x42c33c47d98e06 0x85437447e3821a 0x3c5918a7a8fcb 0x1fbe21789e88fcf))) (q (q (w 0x1b5a3f9cbbd1011 0x49c09287ab12b2 0x18ae3158a86904b 0x4dc09d8a390eb9) (w 0x212418a803c9077 0x4540578839067a 0x20b433c80db04c6 0x56c0bc817700f6)) (q (w 0xb433081f903f6 0x8043dc82b51066 0x2042057c91d034e 0xa41bc838d024e) (w 0x74414481450b46 0x1e8441187df0ed2 0x9c413b818d012a 0x8040fc88cb02b6))))) (q (q (q (q (w 0x226c2c885f90f42 0x8042c741158d3a 0x1ee415a86ef0d36 0x452330c02d123a) (w 0xb4330858f015e 0x6b448e81b5034e 0x1ee415a82b71066 0x4564b084cc815f)) (q (w 0xad603e807b0cb5 0x1362266c1270e21 0x73c1eb833506fe 0x184400a876b04b2) (w 0x1d9413185d3010a 0xa74240802d0fb6 0x9021ebc711083e 0xe143b5424185ae))) (q (q (w 0x22642d386210b66 0x98c10182050586 0x11543db828d10aa 0x207c3ed876508a6) (w 0x9c226cc02d0f0a 0x20ac2d38165049a 0x80c10289750c46 0x16a41be837f0402)) (q (w 0x98c41c8419083a 0x137419083f910aa 0x207c3ed876507ae 0x1e14146819f106a) (w 0x1c4426c802d0e22 0xb143db44d99002 0x18341c886dd0c23 0x67c3a68063052a)))) (q (q (q (w 0x207c3ed87650412 0x107420c802d0f0a 0x101c1494419883e 0xfe43b5855508a2) (w 0xb045c9837d074a 0xb84577892d0402 0x208414382a3054a 0xb4031860d0fba)) (q (w 0x24b403981808cb7 0x146c1eb88390cb6 0x2b62039c4d90f3e 0xaf43f884e503ce) (w 0x173c28386a10cee 0xe14415853d0ce6 0x26241d2845108a6 0x20c42aa84dd0ed6))) (q (q (w 0xdb42bb84070942 0x208440f87db09e6 0x241c19086b50fba 0x146c0168695112e) (w 0x1e1410282011072 0x115c0b782ce89e7 0x149420384dd1062 0x13cc03982491776)) (q (w 0x249440f87650582 0xf5c41c865b0d3a 0x1a5444b89070a36 0x200426c879f005a) (w 0x1e1410282030402 0x1dac2298a0480e7 0x22642d385b309ba 0x81403982dd052a))))))))) (q (q (q (q (q (q (q (q (w 0x207c3ed87650406 0x225c48380630c1a 0x200438887850d2a 0xe143114073805a) (w 0x16cc26e876b08a6 0xe1634a8897120e 0x1e1410186110b1d 0x1cc17043d7805a)) (q (w 0x18343b285a7052a 0x1f6c40f838500c6 0x1c44400802d07ae 0x81414c808480e7) (w 0x16645718418852b 0x1e1414a8073106a 0x1ce3888481005a 0x3c42d983670111))) (q (q (w 0x1a542db83f90ed6 0x3c42db80868113 0x81c30c87490d2a 0xb43c2806f071a) (w 0x1ce38880730dda 0x4521b3c20705f9 0x1edc0d882410252 0xa542c885af103e)) (q (w 0x20c414683d7005a 0x1c44039880f0f0a 0x90609486ec822b 0x164430a811511f2) (w 0x1cc407802d0f0a 0x1ca08ac12700e7 0x25840ef4073824a 0x200408a880f178e)))) (q (q (q (w 0x1e1434a863300e6 0x2db2039c831005a 0x45640f876505ae 0x2241ebc123101d) (w 0x1bb440f87db164e 0x1d9438882990b4e 0x1bb410a82e1103e 0x1c42044c0630c1a)) (q (w 0xa3c14e879f01ae 0x16940c783d281af 0x98c42781cf0586 0x207c3b283210b62) (w 0x9a21e9c6a5005a 0xa7447544198552 0x13ce50b84d99072 0x2d420c453d8f3e))) (q (q (w 0xa3441c87110aae 0x14bc29e4419851e 0x87410c892d0832 0x193a29ec22d00e6) (w 0x155c41c8565025a 0x2c7c13487f10a96 0x163205ac4d1016a 0x20e42ab84f113da)) (q (w 0x208405a8711053a 0x10643cf82870fba 0x10643cf853d09e6 0x87449688e1010a) (w 0xb0403982010432 0x2d61168321109e 0xa642d3838507ad 0x1f6c3b2811f0e22))))) (q (q (q (q (w 0x1adc3f84299903e 0x15b4191882b0cda 0xa642b3883909ce 0x20c42c6854b1002) (w 0x14e426889ed06fa 0x1f7441085370da6 0xc8442786950c66 0x20c415e88008533)) (q (w 0xb1447082990a0e 0x1aec160824d016a 0x12d424e40b5857e 0x2bfc2808b530306) (w 0x20c403985070a26 0x6660a68198849b 0x1fc205ac02d0169 0x4c458f880f0d72))) (q (q (w 0x20ac41c829d0e22 0x10643cf8b350c96 0xafc042822d050e 0x24b452382c111c2) (w 0x1cc40f87db0456 0xb410080b5106a 0x101c4a688388533 0xe642f986050a56)) (q (w 0x21414386930cba 0x291c47083d7005a 0x80405a883500c6 0x1cc10b86ed005a) (w 0xa3447542178532 0x2384042834f0f3e 0xb410b819b148e 0xa0210bc20100e6)))) (q (q (q (w 0x8541204299854e 0x19ba120c59b010a 0x22d215fc93509ce 0x374391425b84b6) (w 0xad4571810b0fe2 0x120403981fb023e 0x1bdc4fb4323880e 0x2aac361830f096a)) (q (w 0x20e445e8617069a 0x2b8c20f841d0fe2 0x1ccc418811f0e22 0x207c3ed845508ae) (w 0x101c34e889b0902 0xb43b583f907a2 0x22121ebc8010a36 0x41c00444198566))) (q (q (w 0x188c0d380b5020a 0x1ccc19780250646 0x115c0ef8aab0f6e 0x1f6c3b2880108aa) (w 0x1a7444d83d1103e 0x20d401683f90ed6 0x1fc2004c83107ae 0x47c5714105862a)) (q (w 0x130418782db0fe2 0xc8435a848102b6 0x24a16dc407005a 0x100c52882830072) (w 0x2143cf828701b2 0x80420380730b62 0x1c4420787f10012 0x20e4016876b083e)))))) (q (q (q (q (q (w 0x14ac2c1892c8647 0x28b42bd84d1033a 0x214143820100e6 0x101c00482010646) (w 0xb403186930ed6 0x45c0308bc68013 0x54c12280ab0142 0x2b3c02a88c280c3)) (q (w 0x192c121858d0a5e 0x1844968557142e 0x1f74528876f0502 0xad2030c073069e) (w 0x69c29781fb12ce 0x200429382bd106a 0x285c2c684d10a0e 0x1a4c410892d0aae))) (q (q (w 0x1cc418845100c6 0x2b3c0de8834822f 0x47c09080db0112 0x54c3b981770fba) (w 0x18408b808980e6 0xb040048073069e 0x1144042828704a6 0x1edc16288e109ba)) (q (w 0x23aa030c02d0b1e 0x18408bc79f10aa 0x1364016858f11c2 0xb4042858f11c2) (w 0x103c06c87f080c3 0x2424184810ba6 0xd3c044892c8487 0x1cc12188391776)))) (q (q (q (w 0x101c042828704a6 0x1edc16288e100c2 0xb6a044c02d0b1e 0xa042688b250026) (w 0x2eec2bd85790ee6 0x1cc528882b080e 0x174c3de809285b7 0x22452882db1072)) (q (w 0x214143848100e6 0x238400480610906 0x238408b802d0b1e 0x24a030c02d0b1e) (w 0x2263c7828302ee 0x15ac33a83350785 0x12d40bc8be715ee 0x20d208bc76f0126))) (q (q (w 0x19d426882db8a76 0xb0c08b82430ad6 0x1cc3b282dd039e 0x18c3068321109e) (w 0x804004837d005a 0x24a08bc7b700c2 0xa1c3c7808901ae 0x1841008073022e)) (q (w 0x148c08a40899072 0x56c20c824c81af 0x14e429d80bb0332 0xb0c2e880d7106a) (w 0x213c03987b707a6 0x1a7449283210b52 0xa3c16e820106fa 0x224031860d0f3e))))) (q (q (q (q (w 0x20e40308009005a 0x105c12c85ba8113 0x542b381cf0666 0x1834190884f05ba) (w 0x2ec5e240d780c6 0x41208ac37d00e6 0x14440b88bbb137e 0xe2c41a85390a26)) (q (w 0x56c0bc882b0982 0x1cc3ee8821022a 0xdf401683210d6a 0x56c05d41058012) (w 0x69c28183710982 0x141c418882b0062 0x1cc32a853912ea 0x1a7449283210d6a))) (q (q (w 0x414004837d005a 0x2ee0048bc50402 0x2ec268852305b5 0x804004837d0112) (w 0x1e04388400980c2 0x1cc147829d0f3e 0x10a45254061850e 0x203c14380611072)) (q (w 0x1fc401680850012 0x56427a40618402 0x22607f8a1b0a32 0x22604484290ef1) (w 0x203c21485b11071 0x2343bf40bb8012 0x2ec07f8495125a 0x131c3cf831f114a)))) (q (q (q (w 0x69c34f80891122 0x48c3998103042e 0x18425087b71002 0x203c3ee88210402) (w 0x1863f880730012 0x2aac044c89b05a9 0x2aaa082c9570177 0x164c34e889b0892)) (q (w 0x229408284291072 0x2084263830f063e 0x1fc440084a10fba 0x244078831106a) (w 0x45e2148abc822b 0xffc4fb81291315 0x20044188105061e 0x1f7450d88a5106a))) (q (q (w 0x1840cc81171042 0x203c3f8811500e6 0x40c39941058012 0x69c4b880b505a2) (w 0x2d603987dd1042 0x163405a82b503f5 0xffc29680a90bea 0x128426384cf0806)) (q (w 0x1cc3f888010f6e 0x1f7403083b9092a 0x2440781051042 0x2d618780ba8153) (w 0x20c424a837d0152 0x203c03083b91002 0x41441087dd0012 0x250c24988d08153))))))) (q (q (q (q (q (q (w 0x1f7441081050152 0x1843f88009101e 0x203c14684cc80c3 0x31c26640a98012) (w 0x56c2c885f904ea 0xb40308009101e 0xf9c0398b6b0152 0x1e7a082c4a100c2)) (q (w 0x1cc08281159676 0x416250806107ce 0xf9c03980a90229 0x80404284a100c2) (w 0x2382030c02d020a 0xa3413180738246 0x49c004880f0e22 0x216004880f005a))) (q (q (w 0x20ac40086b70741 0x102c38840a980c2 0x1f74410840712ee 0xaea082c009101e) (w 0x238408181130122 0x16442d7881f0f6e 0x2463998085005a 0x2440780730b1d)) (q (w 0x10c437b4073805a 0x1cc10a86ed073a 0x2440787dd1042 0x902039c51b00c2) (w 0x15a40988711053a 0x146c0398839162e 0x2440780630d26 0x26d2039c061005a)))) (q (q (q (w 0x2aac3f8830f1286 0x20d41cd88010d6e 0x20c434a863300e6 0x1e7c01687dd1042) (w 0x20ac004880f010a 0x203a039c37d00c2 0x1c42042c0090482 0x134c14e85690262)) (q (w 0x1844158009101e 0x1adc40041158a36 0x18441584290fe2 0x45e004880f1062) (w 0x15ec452833f0151 0x18a44188117092a 0x21414381151072 0x2440787dd1042))) (q (q (w 0x18cc031869300e6 0x242042c02d0d2a 0x1254400845108da 0x2440781170123) (w 0xb434a863300e6 0xc0428881468153 0x4540828090822b 0x21441a80a91072)) (q (w 0x18c0398009101e 0x203a042c061005a 0x24603980090122 0x2140048449101d) (w 0x2e242b68b86810b 0x251c28885390a6a 0x2440787dd1042 0xb4031860d00e6))))) (q (q (q (q (w 0x2a604288350122 0x1cc41c81150209 0x244030802d00c6 0x2a2030c085106a) (w 0x203c0488061091e 0x3444a440098012 0x18fa030c1c10292 0xed42a440738c56)) (q (w 0x1a2c2cf861d046a 0x21628785250d12 0x940e9818f0a3e 0x7c443c83310092) (w 0x19c42c885e715f2 0xd74335890f0d3a 0x1b2a024c4990692 0x226c55540918252))) (q (q (w 0xe3c434869d061e 0x2f2a054c51b0b26 0x134416f85650582 0x144429c85350402) (w 0x2a404840d192b6 0x185435880d10e1e 0x101c250859100c6 0x10a438984231286)) (q (w 0x1bfc452870d0e06 0x18e01684270e12 0x169c28581ad0a01 0x24944d083130c46) (w 0x1ad412b83610a9a 0xc8400a885d0d3a 0x134c00484990df6 0x1bf4379870f0b26)))) (q (q (q (w 0x250c1ab84070e0e 0x1c2c38687090dfe 0x246214871300c6 0x256c21480630f0d) (w 0x1c2437f84230122 0x24612e8aaa80c7 0x22944fb833f16f5 0x1c240318a9f12b6)) (q (w 0xc0c2f140a98dfe 0x212068c0630152 0x11c2ca84ff039a 0x2494189831908b6) (w 0x1c5c318861511f6 0x1644190869d0122 0x2161a684990692 0xc4c22c86ab0ef5))) (q (q (w 0x24438b808511f6 0x126406883ad0642 0x1bc401687030e1a 0xdf41d386cb0246) (w 0x2a41e48465092a 0x1c1c37e86f30e16 0x21600480630a36 0x3940ad872b0df1)) (q (w 0x17e420184cf017a 0x2442508591061e 0x2a7c498870d005a 0x2143848a1b114a) (w 0xdf438186ff00c6 0x1c2450d88a5092a 0x18e04280630dfe 0x216a042c28705f9)))))) (q (q (q (q (q (w 0x48c36586f1042a 0xb4031870f0252 0x74413140638df6 0x115445e40a9805a) (w 0x82439040d188a6 0x1c0c20a8802820b 0x4561fa83f7076e 0x45e38280c71631)) (q (w 0x10020a3c3ef045d 0x128426f414995ae 0x85e43784c882b3 0x8d616482330575) (w 0x9060da83510a09 0x200a121c02d0895 0x93601688330c62 0xc6430e89cd0121))) (q (q (w 0xd240db8a8d0bb6 0xb419086b5069a 0x6de01684728123 0x1d9a062c02d0189) (w 0x95e0c682390512 0x123212ec02d05c1 0xb42b542b5805a 0xb4601685668593)) (q (w 0x149a16dc02d0a51 0xb424542df805a 0xb7601682dc85c3 0x25fa181c02d0a55) (w 0xb43074319805a 0xc8e0168590863f 0x19aa190c02d0641 0xb438b4333805a)))) (q (q (q (w 0xcfe016861a866b 0x1daa1b0c02d0f05 0xb452b4371805a 0xe860168848873b) (w 0x18021d3c02d07f1 0xb443243b5805a 0xf0e01688768773 0x21e210dc02d0435)) (q (w 0xb422f43c9805a 0xf5e01689ee87a7 0x21fa1fac02d11f1 0xb430143f7805a) (w 0x106601688a687f3 0x52105c02d0415 0xb40414015805a 0x14e01680528107))) (q (q (w 0x241a211c02d0bd9 0xb44714427805a 0x112601689508863 0x12120d7c02d035d) (w 0xb436d444b805a 0xd26016834888b7 0x102215ec02d0579 0xb42234409805a)) (q (w 0x117e01685ac888f 0x1a1a0ecc02d03b1 0xb40e54473805a 0x121601685de8397) (w 0x44a245c02d0ebd 0xb42194113805a 0x98e01682628867 0xd2a246c02d0d4d))))) (q (q (q (q (w 0xb4058434b805a 0x123e01689548163 0xd0a24ec02d0c79 0xb42334343805a) (w 0x1336016882488cf 0x67a14ac02d0529 0xb41ac419f805a 0x43e016810e86b3)) (q (w 0xe1226cc02d0a89 0xb430c4385805a 0x35e01680d689bb 0x171a039c02d00e5) (w 0xb402444df805a 0x12643d87b4805b 0x3e40cb81250081 0x9e405380a1001a))) (q (q (w 0x1ff40d881ea8083 0x312053c7a90ffe 0x22a410481ef06e6 0x10bc0a4419785aa) (w 0xa9c45c83a301b2 0x104050834681b3 0xa9c5dd857b048a 0xda4493858c8083)) (q (w 0xdf41d484d10ade 0x1b4c29b880909d2 0x864289888f0a72 0x2864058b490012) (w 0x202a0a4c8471509 0xcf401e83150742 0xa0c150880902b6 0x1d5406d8a510012)))) (q (q (q (w 0x284213cc07d00f6 0xcf606d811d010a 0x69c143847f0e4d 0x3ec50887ab0216) (w 0xcf4100811d03f6 0x28440641fb81b6 0xa1c37082fd042a 0x9e415282a30032)) (q (w 0x28640381fb00f2 0x9dc0fdc5a90641 0xcf64c583c484f3 0x3a1a3cbdd1021) (w 0x3e1e2830b1652 0x882185c28d04c5 0x43446143738402 0x11fe09380628747))) (q (q (w 0xa1c45d8a3d1495 0x80417f866489e3 0x9d217fc6070912 0x15446180bd03f6) (w 0x13ce0ad82fd0402 0x13ce279846715c9 0x1c6a27ac1d105f9 0x1e241b784370242)) (q (w 0xe2c062436f8256 0xa34031870f0e0a 0xdd417e869306de 0x18e26888c301aa) (w 0x35437d823904f1 0x220c3824279817a 0x1c921b7c6fb0de2 0x112c16381b90176)))))))) (q (q (q (q (q (q (w 0x6e455384cc8373 0x1a4c0248303094e 0x17841ba8221112e 0x494317822b038a) (w 0x6e610081e506de 0xb04203800f0801 0x1d427882210396 0x15410081b9037a)) (q (w 0xe8c23f80fb00b2 0xc3c0ad8279023a 0xa1c14682890516 0x13cc2638a370992) (w 0x9ac123807b0086 0x164031400f8026 0x56c57281ff0402 0x8e427381fb04ee))) (q (q (w 0x1bd437d807b001e 0x2f40bd828d03a2 0x3e07280d501ba 0x13cc3a08239063d) (w 0x37405e817b001e 0xb5424c8afa801f 0xaf45a3850080ab 0x200a031c2d5124a)) (q (w 0x18a03ac7f5081e 0x178a031c1a70a0e 0x218404d407b8452 0x1640df803d0ffa) (w 0x178432281db0382 0x1c341468b3e82f7 0x2f409580d50f36 0xc8c2fc817b07b2)))) (q (q (q (w 0x1ecc005801300b2 0x18c41381c1037e 0x3c3cd406383b6 0x18c25088c30256) (w 0x4ae0ed81bf00b2 0x3a407980f504d1 0x2a5412389711186 0x1284258812b167a)) (q (w 0x4c00587d500c6 0x6fc2bf858700b2 0x179c19140e983b6 0x76c07481c081e7) (w 0x2bfc29784c881d3 0x4ae1478a6081eb 0xc8c40187910bf2 0x1ea20dcc2bd02f7))) (q (q (w 0x6e60dc81bd857a 0x56c07481a70a0e 0x6fc25080f502f2 0x19ba0fdc06303b6) (w 0x139c4ba89ad137e 0x144407a81f303f6 0x5c03184a10962 0x7ce2bf81db037e)) (q (w 0x7ee11c886104ed 0x17e40fd82bd0f21 0x56c0bc81bd0646 0x3a403181a70a0e) (w 0x6f60ed81bf00b2 0x230c1fd80850af1 0x2bfc2678a950402 0x2c03184a1037a))))) (q (q (q (q (w 0x15fc0ed81bf00b2 0x56c0bc81b880b3 0x141c0f9805915d2 0x3a403184a1034e) (w 0x7040ed81bf00ae 0x100c01e405783b6 0x15e02b800880b3 0x18e39783a10e59)) (q (w 0x3a63d983a10f61 0x8cc324825903b1 0x1cd20dcc3230b5e 0xc7a0dec81108ea) (w 0x1e440dfc239051e 0x76e3d480091006 0x101c1f483ff0079 0xeb45cd829b0592))) (q (q (w 0x8b42b185490a9a 0x12643b9827f0492 0x21418787fd0012 0x2be4181832d02b6) (w 0x134c28585091342 0x2f543fd8b850932 0x1ff425082011216 0xb5433888f50ffe)) (q (w 0xc844278333121e 0x7e2042c0091006 0xd413d8ae500c2 0x56c5728b1280c3) (w 0x1e3c3fd84d315f2 0x1f04042803500c2 0xb5433887ff0ffa 0x2f40ed80091006)))) (q (q (q (w 0x126404e8166806b 0x2c2424787fb008a 0x9fc161814f045a 0x12840d48a770ee6) (w 0xccc48787f70f7e 0x8240f680a702b6 0x6c43ff80bd03b6 0x179c3fe80350872)) (q (w 0x2163d480090646 0x2684196854d1735 0x6940af8b2b0a12 0x2e1416282c30932) (w 0xa1c0d081b70ff6 0x29c104815b010a 0x1ff425080350872 0xc8c2f386150ffe))) (q (q (w 0x213c16a867111ea 0x1ea400488030642 0x152448881da806b 0x100c01e83e907da) (w 0x1a044d08407061e 0x12840d087fb0932 0xb5433887ff0ffa 0x244018333121e)) (q (w 0x2be2042c287006a 0x2f543fd809d89a6 0x29843c880a70872 0xa1c042815b032a) (w 0x179c3ff87fd0942 0xb5433883230bf2 0x2163d480091006 0x56c0bc80a70871)))))) (q (q (q (q (w 0x68409587908343 0x1ff40ad809d0ff6 0xc8c2fc85e70ffe 0x2440182d50ce2) (w 0xa0c0bd409d8f52 0x240428035013a 0xc3c02c412b8f52 0x26842a4840707d6)) (q (w 0x16600484990d02 0xb141048845035d 0x153c2478649012a 0x6740cc82d10872) (w 0x2c24264818509a2 0x9c13780590ff6 0x1e440ed82390256 0xd4042809d0506))) (q (q (w 0x16bc338890f109e 0xc8c16a83330642 0x1efc00484a11006 0x1ffc3fe87f70e9e) (w 0xb0c2e440358f52 0x7140d385d70572 0x61c51981f902da 0x8e43fb874f0402)) (q (w 0x12d400483230b5e 0x1663d4843902b6 0x47403c80730dbd 0xc3c05e80fb0522) (w 0x154a039c7ff0872 0xf3c12c80990e32 0x13ec0da85430a92 0xb7c039844b0832)))) (q (q (w 0x133c268819f00b2 0x9cc0ad80270992 0x1d3c3df84a114c2 0xd42ad87ff0ffa) (w 0x23d419185f90472 0x24199890f05aa 0x26438c40598f52 0xb7a039c549171a)) (q (w 0xefa042c2db0c86 0x27635280cb0c6e 0x2e3403983cf0132 0x21427d85430a92) (w 0x10640da81ad04a6 0xb5447a82390896 0x95c333121e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,114),(7,69823804979436288843079735),(10,66527433523256),(12,1026919682631073939),(14,107212048482320),(15,3033037474736217297269997036726999103628779534),(22,156548001685547136136507382776407676731426),(23,14429577351),(24,8486322025807343861928),(25,118761685377159),(26,16644964442),(27,14564253847),(29,123159598211216),(30,1753174),(31,1044962122311319752),(32,75263602088707657959678102),(36,131951865233469),(39,247610677356250354299502420008),(41,9150620989089882620001),(42,517973337956999210),(43,1941675),(44,1080990910202183735),(45,111833608276130740463616023),(46,14497112150),(47,9187564045975429062872),(48,74960558986074156327886999),(49,8486204898674880069660),(57,503637843795645460280724719616457070166022),(58,1117015858930720855),(61,1035946675981156552),(65,9150666050926625734753),(66,61146921975065661993044060364001869858),(68,335),(71,123616354638624696366809105),(72,9774940824157369249809952844001855288899333668874),(73,1035928528602734689),(77,12618090917005437362198),(78,923530473237261847621567397895),(79,916177787583101432530488442964),(80,9187487455640946892896),(82,13355960682153648021546),(83,1360219034901405734),(84,136351656902716),(87,136347495260187),(88,202317723697169),(89,3166841946426044148030950735741819418986127386),(90,109408588357712),(91,1441275036530638904),(92,4462655056206179551408873255616652),(93,58829979648070),(96,100616455209095),(98,62129386946608),(102,873798944769106058),(104,117269494288334069109948482),(107,164713947582160565438961515220624677863458),(108,136903627563161),(111,1035946124077547667),(113,118210855911559),(116,1035891140911906854),(117,2332724718724998253256490438705158),(119,819741454247182390),(121,303),(122,8892398123648451731622),(127,1013428677844017325),(130,91278068827006949986328623),(135,544997683829014575),(137,50031738830877),(138,103372307846721725492936726),(139,846818694612989590738297348151),(140,1932092074401251350),(149,89805166400766752678663880813878958296233605494685719),(156,203417369329699),(158,9150458859502760444038),(159,873792345753075846),(160,123160135016604),(161,124804368777350),(162,14905419600110310195234),(163,963870381386031127),(164,111230326025557511192182801),(165,85769021005883),(172,1044962119358202024),(179,2089335797133173826439968242941962),(181,10846928735012546469894),(182,10847144907794660253702),(183,13355929156955450859567),(184,8412539555311223431340),(185,1121523315976298665),(190,127008761110697),(191,8523413684433464967302),(192,8486331036855224877224),(193,1035927981128999046),(201,75264524664630714949877934),(203,508963937262624806),(204,128104917229737),(207,7583760431),(208,11142914411437013393498),(209,128102769434758),(217,2170465435547780508135207559380998),(219,1441214007192518703),(220,4243233067197262110767),(221,10994736881380184383498),(222,856729468851143229779579912251),(223,544998780790300694),(224,11544125578),(225,11678343306),(229,85771571437656),(232,136351656902713),(235,1026919682966642856),(236,63779392602162),(239,1504261105521393678),(240,1121528813870096557),(244,3288653839),(245,1360149213027319846),(261,62129386676241),(267,8560329705972183736494),(269,517972787932512298),(272,491568),(275,63779392733266),(276,1035946675779821768),(279,14362787926),(282,11585073224685896048666),(283,59822521210098784730594229708680224808),(287,11289668611578937106450),(288,1630361895557357579),(289,56630755123222),(290,12081062034),(293,279804675603064522010156875805),(294,136347495563278),(295,702645112874147868),(298,9150404798711757217846),(299,52174531574135881641439197620817240110),(301,8523229028602338467990),(302,21475295280),(304,237499880882190),(305,491576),(307,10536566800),(310,8892393607397393727544),(318,7870322672225898957079418149060642),(329,75264635367607107359219900),(330,3154452505),(332,1121496924475826326),(336,116010826260627),(341,1121523315305160857),(342,9187523502580377649304),(346,193520556769360),(351,9187564043226314358957),(356,1693419987324829752),(359,247606446115881701997610811420),(360,1693419988130267192),(362,424),(364,226506979082287),(365,1657386792527724592),(366,21475328056),(367,1657386792527921200),(368,193520556802128),(375,1657403835293712488),(376,123709890822172),(380,14794739153262386675778),(382,458800),(383,433321934195562145398305284122),(385,1657386792259289136),(389,4026982425),(396,436897547735875654),(397,94907429023652301324623898),(398,14352026303791855362054),(399,30790016974870),(400,420),(401,432),(402,1085494517749383337),(403,126457260597382),(404,123709890822202),(409,416),(410,58830046847058),(412,12416573609),(414,1080987619788210320),(415,517970588104065111),(417,1441288232415084592),(419,1117015860944019485),(420,58830449360938),(421,69519949927261940864114712),(423,101167352111273),(426,1080992019110232232),(428,2332742054721878788405403396096014),(429,1630361895557636173),(432,175925820301337),(433,1558304301117038618),(435,3758481425),(436,132505983885488),(437,1121528813870227632),(438,1121528812863414441),(440,6510280784),(441,1450044),(442,413),(443,183623811153934),(444,183623811121166),(445,183623408467982),(448,15053052125886106181698),(450,15052993577442152562713),(451,508960090112966670),(456,1855545175393804336),(459,118761685926071),(462,175925820260381),(463,487304290122605574901487157182466651111458),(464,517972787932479526),(465,96217804750987),(466,8892357580805304238225),(467,6510313552),(469,517964540790104090),(471,465522895143708307142464802077541291606022),(473,614091105974070521880817033358),(474,32989308665882),(476,481918149437308975),(477,9187577558973267247304),(479,12470404365078758055954),(481,53332421509149),(482,14228807826),(483,12765664871794137030682),(484,26391433527334),(485,9187564043226314383574),(489,753731),(490,136904701575337),(491,206716307021912),(492,1035946121862725766),(495,65289853522526062416937096),(496,12765966617366948659226),(497,616566985868110797346587410584),(498,123314123386405015691821122),(504,1540279456911474758),(505,1540279456911474710),(506,175925618925585),(507,463901001410535438),(508,175925551767569),(516,481941791085092944),(517,15201202598604197003289),(521,8486322025257252274310),(524,517946946456313882),(528,2434136767347830231678982132613144),(529,50583642456090),(531,193520556793933),(536,500915584819723041118006952914951292125218),(537,7583793169),(538,9187505488733100589209),(539,3959816221),(540,1425454),(543,12618009843414642122777),(544,103916131229862),(545,11437373171306787553299),(546,127008090284167),(547,48384350666774),(548,15975704609030874193934),(549,517946396431958042),(550,32438747373585),(551,1558295504352788506),(556,122407429003680743806222365),(557,175925820325917),(558,123314123386407213708361757),(559,8486466123397393989648),(560,247616118703174372530829410332),(563,1450040),(564,14795212040019890470978),(565,126451555524666),(569,508963388580306958),(571,5387097863744825712655),(572,193522167455817),(573,136351656132665),(574,1117025214175510701),(575,15101255704),(578,1117024659184558172),(579,1121523315976626377),(580,193520556802136),(581,131953073455164),(582,544997683292143633),(583,481917599077490714),(584,24294293571),(587,123324084731801904668377138),(589,194620672491619),(590,36574286205931623916429337),(591,1360113478899417105),(592,227),(607,1035927977571672118),(610,1657391190909968401),(613,1896079222515712050),(620,1035891693687857202),(622,6510280721),(623,66526963753040),(624,132506990485703),(625,297137347494716231541116469282),(626,13282196226605859799080),(628,1035951067315855456),(631,1085497267669303441),(634,136351656902704),(635,9150634525731381903510),(636,136355885293748),(646,500915750973232424705161973518060919259202),(647,1639371844329504812),(650,75264524556531677361733805),(654,12618090917005437370455),(658,33853944681719847509622818),(664,5608458770086332391440),(665,83568923975735),(680,1639371844329496620),(681,1675405039931916340),(684,136355885252788),(689,13651113095330674720818),(702,1121523865061097589),(706,15828342306384915390486),(714,175929980952593),(715,21475328048),(716,7584096344),(718,8264843959346414444571),(719,14351864145614343323654),(720,96218408665226),(721,14942159955973048975366),(722,14315123789751604543522),(723,15089887040847405711394),(724,3449143),(725,508963937866678320),(727,3547451),(728,8120623152),(730,3350799),(731,3514641),(732,3547409),(734,3186967),(735,188030850195478),(736,3186971),(737,111829881547431942942285874),(738,3514653),(740,14499591230488700059682),(741,100616455241874),(742,14794739135668052885538),(746,3186983),(748,2150183023526277184971203076702218),(752,428),(753,1035946675981140168),(754,8855446079355061403737),(755,3547439),(756,118209782169742),(757,3219763),(759,8264929560728911937686),(760,163354646046384696539016463816118745096239),(761,1585329197751664657),(763,136903359135890),(764,3547447),(765,614054529363309102598229131288),(766,3350841),(767,96768432914478),(770,15200662114420499546160),(772,1116992772810154000),(773,80273610948675),(777,9187527987483609186358),(778,3547457),(783,3252597),(784,14942313105852063088706),(785,15052993570294320398402),(786,3318099),(787,118761684885575),(791,131956428898385),(793,3514703),(795,3187027),(797,1035908187906162790),(799,1504264402646474766),(800,3449175),(802,3514711),(803,136904701403248),(804,11585037196439035723823),(805,9187559539074045223080),(806,11807033231835310555183),(808,13651671604913836523570),(809,3514715),(811,118761685434439),(815,4464634536726706651192),(817,131944684052523),(819,175929444237359),(822,1049465171511795922),(823,1044962122311319761),(824,3481959),(826,544997683829080120),(829,100059182391339),(831,3416427),(832,544997684231733304),(833,1080943082922696719),(834,747783489994383623398969696294),(838,1008885487811043375),(840,136349642866745),(843,1657386792527921249),(844,193521630584924),(855,15503646855),(857,24832032869),(858,3449191),(859,12322906983029065572432),(862,131951059804241),(863,833263249520951440),(864,1540287703315832914),(866,1012735900393173226457181380626),(867,8486313016408595423303),(868,183624683593798),(872,1558304301049856026),(873,132506990485680),(890,684627416971264024),(896,1035907085978312785),(912,91277847448039477437923375),(913,12323397936965328486480),(923,103371643899063401802555474),(924,75264192587205291147804856),(926,819754099772031030),(928,80273610948666),(931,1121523315238314134),(933,79171347497041),(934,7583793199),(936,80273610948698),(938,1008886590141939808),(941,131947905556538),(945,9187582063123053093072),(950,6715272446999947296814),(951,100617059221639),(953,101167352152230),(954,108203104088588605979025455),(955,62126366629905),(957,112443752355270242096283730),(958,1121523862846480534),(967,1040432681274704047),(971,8597218666330316988586),(979,1008923972396064826),(998,104576326629737570555617309),(1004,12765831504980080828440),(1009,1116979029653635192),(1010,79172421369905),(1011,75264524642111064458494120),(1015,136903627784345),(1017,8486511163792654278743),(1053,24294154275),(1055,75264192600716640590872729),(1056,196819561537603),(1059,9150621011627119288416),(1062,6510313560),(1064,8892393607397393498168),(1066,53330005327897),(1067,3383599),(1068,15089945614031377539106),(1071,12323244746403310125070),(1073,66526963761232),(1075,100615380738099),(1077,136352528539703),(1080,11142297321521979711530),(1081,175929444204591),(1082,1080949679992873053),(1088,11142315338119512449038),(1089,53330273763357),(1090,1396182408629731366),(1091,132506722082992),(1092,118211527385238),(1093,126457864577158),(1095,1121528814205984944),(1096,1044962122311065775),(1097,1121523864993988761),(1098,66528037232687),(1099,3514721),(1100,14905419600110645796898),(1101,3481935),(1102,9187577554574884929689),(1105,13208413748962376736809),(1106,1026944424931295426),(1108,3481903),(1111,12618608837559453409302),(1114,1040432131183337622),(1115,1040455773099180175),(1117,1117015865104793657),(1118,14315123807345938333762),(1120,7158160941804285935750),(1121,96217603424395),(1122,55497439296893703018447289698463531025),(1124,3416411),(1125,96768431890447),(1126,9187564039927108223160),(1130,72846045714490915384860847),(1132,108207347321653600325419055),(1133,1035891143059628115),(1135,126454307012669),(1138,13208413754460270542886),(1142,972895731307700371),(1144,16711983288),(1146,3481969),(1147,1121528813870391501),(1149,3449203),(1150,1121515066753458342),(1151,1035927975893524519),(1153,968375087236817043),(1154,13651108582383788974135),(1156,8855486620552029077654),(1158,10335928343),(1159,3416435),(1161,11142315338119445266446),(1162,136346555850807),(1163,411078048925822023393198867443441444667426),(1164,136349642858551),(1169,1008923974476578905),(1170,3481963),(1173,11585073225236054728730),(1175,1008927826593251472),(1176,1121528813870317781),(1178,1121528813870252205),(1180,131951059410991),(1182,118211594215559),(1186,103915929870492),(1187,9187505493132019597506),(1191,136903694032953),(1197,8892357587952331268290),(1201,1040455772025577647),(1207,1121520016703504534),(1210,1121528813870252208),(1212,132502963167313),(1216,72846340898429289400500397),(1220,1085494518957400233),(1225,1121520017039089872),(1227,8486331036855090659496),(1238,1121530463808970968),(1243,12322934004627232448586),(1245,6420160574466575908998),(1247,9187505488733838868674),(1248,1441214006856900633),(1249,10470252679),(1259,98967590600762),(1260,1666466560019808338),(1263,247605539200129040543652315146),(1264,4381495706021261461097490666356870),(1266,14564352146),(1267,136905372786883),(1268,118761685926041),(1270,1026942224498704541),(1273,12618090910408166268998),(1274,122105197364106410166902818),(1275,118761685942470),(1277,1085494518957547718),(1278,972895730301067417),(1279,777473496689163775217479573531),(1284,13318999609771288756258),(1285,127008761258150),(1286,1040450275608019079),(1291,136904768413877),(1292,14430118089),(1295,1666466566462398514),(1299,111229698818183583327068231),(1305,96768768704678),(1306,1085463728604979342),(1308,1630361895557619754),(1310,8265118744350733107257),(1312,13651113095330338922551),(1313,9150670557827942441133),(1316,968389931650171026),(1317,1121528813870317752),(1318,1035946125889290374),(1319,3367548648892260790728930442054176270729756678),(1320,1040432681274695830),(1324,8486326528305781686406),(1325,111829918476942290041921591),(1328,11437499272096421175334),(1334,118207567044679),(1335,7342512083313423121744144143638577),(1336,1878064273109434418),(1338,824243403734728790),(1340,7158165463547868733606),(1341,1121528813870399654),(1343,584376614251204040031361687691),(1345,1121528814205796553),(1346,202317723664401),(1348,1008885488952279121),(1349,193521630584920),(1353,14832787611),(1356,127008760193063),(1357,1117025214175502509),(1359,72846193360509896266252482),(1360,9150593952648576835612),(1361,1116976276981891161),(1363,123155772055610),(1365,1504261105521393734),(1369,968374534997622918),(1375,131957033476281),(1376,13355929156955920621615),(1379,9003074067446503940253),(1381,118761685573767),(1384,1117015863091470423),(1385,1117015867252736089),(1392,963853889651286074),(1397,1121514518809747640),(1398,1080963972637270070),(1404,13208386729564038815782),(1407,130303940485286),(1409,1103483076057677966),(1410,16175112368),(1411,614091105974070521880817033383),(1413,1116976276981882938),(1414,2028374673607142817089751238328326),(1416,1121530463808970936),(1418,12322888965331752198158),(1422,1117027412192166038),(1434,1040432681274720431),(1435,1612345298024849446),(1436,1040449723772100783),(1437,1040455773099319471),(1438,127007955804335),(1439,11437499272096421175318),(1440,108203325485551235583762519),(1442,75264524642109965081100456),(1445,11843327642267988451354),(1447,1008905284121591904),(1449,792729753228730503),(1450,1035926881885814886),(1455,1540348726412509251),(1458,132502896590993),(1465,10847144907794660253719),(1468,9150404814659709632569),(1469,132506722214096),(1470,1121530462734844057),(1472,13355924648408021164079),(1477,18777373921608059924081185396179214370),(1478,112443752355270242096021554),(1479,10884029392041627942946),(1480,111829881506892948957519927),(1484,13023919262985399754778),(1489,594245071879327059109264850984),(1490,122407096840672632358789126),(1494,503637843795665278203456558679590902759458),(1495,136347495292971),(1497,109412029912708484048576559),(1498,98967590600794),(1499,1080990361923018823),(1501,136903694672053),(1503,79170877382671),(1510,1116971880478531599),(1513,1035913683047768091),(1514,74962256293718160435437736),(1517,1117015867252219962),(1521,12322934004627232448526),(1522,5608467799828595679289),(1523,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3403983cf0139 0x21427d85430a92 0x23d411c81b5035a 0x254199890f05aa) (w 0x47c39240738256 0x1cc15c8533058e 0x156c3fe874f0f7e 0x1ea419185af0472)) (q (w 0x1ce0048289096a 0x14cc10a81250dbd 0x4845df407380e6 0x16942cf80fd0e4a) (w 0x7a402282df0a16 0x23d43fb874f0f7e 0x824440408585aa 0x123c3248253010a))) (q (q (w 0x6242d785e702c6 0x21619185f904ee 0x7e40d382d70571 0x112a04ec7a90402) (w 0x13ec15c82c70212 0x5b45c680030002 0x169c2e085d50d5a 0x27416f850b0b4a)) (q (w 0x134404284390512 0x9dc0ad81890992 0x128425a805900e6 0x1ffc3fe87f70e9e) (w 0x17e411c80350ab6 0xb5447a83230b5e 0x1ea40048333121e 0xe0ce81988003)))) (q (q (q (w 0xd143ba83550872 0x1ff42bb857909a2 0x152c16a8671006a 0x8e400087fb0ac6) (w 0x243d48333121e 0x12f41f7803c80b3 0x1ce05e84d11212 0xc3c1f784050079)) (q (w 0x18e2042c0bd075a 0xf41df89bf08d2 0x1b7c2f987f4813b 0x31c38181250876) (w 0x21425e84d5013a 0xce40398575080e 0x9cc47f80990872 0xf3c02c828714c2))) (q (q (w 0x12642b185490a96 0x19c448780010ff6 0xb5419985f9112e 0x9ac11c83230bc2) (w 0x1fdc3df87f90012 0x1ea43ff87fd0f82 0x216424b4001806a 0x1c0c02cc25d06c2)) (q (w 0x152c2bb8287054e 0x1ea43fb874f0ac6 0x1ff400484990ab6 0x974537826280e7) (w 0x1882042c2d5124a 0x10a41ab803d0762 0x1174230409d8e72 0x21341b8835f079a))))) (q (q (q (q (w 0x5142d3809d0fea 0x10e41a78bb5038a 0x152c0ad8227014e 0x15ec2bb8773080e) (w 0x1cc1198085050e 0x134426b84d5142e 0x1fdc3a787bf0ff2 0x1e4401a87ff0f82)) (q (w 0x18343fe84990002 0x243c19185e706ea 0x1ce3d480090666 0x2c32042c14f0c95) (w 0xd8412e819f030e 0xa9c5da8703038a 0x2143b98287054a 0x2be425e815b0056))) (q (q (w 0xb54306867100e6 0x2425a83750932 0x1ffc3fe87f70e9e 0x43c880350f52) (w 0x2bfc56387248057 0x67c10082c70872 0x1ea43e082fd04c6 0x1ffc2648a0b0ade)) (q (w 0x5f41518bb5050e 0x1e44250802b0ff6 0x10e2039c0350002 0x6840bc885705b2) (w 0x1e443ff828700e6 0x1ce01587fb0002 0x43c880f30341 0xf204ec02b0ff6)))) (q (q (q (w 0x23f420383fb088e 0xa0c3b9830f017a 0x1fec039809d099e 0xd400087910056) (w 0x19142f040018942 0x133c18789f30057 0x401e84070942 0xc1aa40358012)) (q (w 0x191428e4003868a 0x1ec423585410d46 0x8e425f4073876e 0x1cc3b9822709b2) (w 0x241db854b0aae 0x10ec54584e880e7 0x19141db88970e6e 0x8e432884070bc2))) (q (q (w 0x419088fb097e 0x59a04ec03d0012 0x86c28580a786a6 0x8f41198af91582) (w 0x1e6c3ce87990cf6 0xedc04e8b910a92 0x2d7c16a89250d6a 0x101c00085e10c8a)) (q (w 0xf419088fb0d66 0x1dd43c4409d8012 0x274084c7b30f62 0x53c3b983210d6a) (w 0xd1400183550872 0xd4039857709a2 0x2401e84070002 0x31c07b834a806b)))))) (q (q (q (q (q (w 0x19141f982870472 0x10e420380090bc2 0x142c11e80a680e7 0x2be456085c30436) (w 0x1e6425f867b0372 0x424039879b0f3a 0xb5449286b5076e 0x42f0864516be)) (q (w 0xc8447d86b3080e 0x27621c8009007a 0x19ec56084b90059 0x1e6c39d8799097e) (w 0x2416a892500e6 0xb402a40738872 0x135c06482310366 0x1ec43c485c302ca))) (q (q (w 0x1cc3d9873f0f6a 0x1acc5af8439013a 0x27cc014832111f6 0xedc2f0864507e6) (w 0xf420380090002 0xb619f87b08053 0x145c2748ac70395 0x10d421d843d024a)) (q (w 0x205438587d116aa 0x2e440638a610976 0x23ec2d48571050e 0x19141f989f30642) (w 0x101c00483b70bc2 0x1e62039c339007a 0x1c2a04ec009067e 0x298403984bb0552)))) (q (q (q (w 0xb404e8b91018e 0x27cc2d482870052 0xedc2f0864507e6 0xc8447d84070002) (w 0x972014c009007a 0x168403c86e7042a 0xcfc05e85cb0026 0xb600483b707e6)) (q (w 0x1944016819f0871 0x2f40148285045a 0x191447d861507e6 0x101c2f083210646) (w 0xa1c000803d076e 0x128401a8abf0992 0x48439640298012 0x204c3ac87b10496))) (q (q (w 0xe545c5402d8f9e 0x21541b8836108a6 0xd61918615109a 0x20242f9802d0dcd) (w 0x10a420380011052 0xb601485e1112e 0x1ce1918615016d 0x1e4a04ec517158d)) (q (w 0xce41528439020a 0x162053c80b0f56 0x2d3c32587930472 0xc34039809d014e) (w 0x1d4c40284e90e0a 0x1f1440387ab101a 0x23ec143855b0012 0xc8c2f386150642))))) (q (q (q (q (w 0x1ed45d9882e80b3 0x141c57f8439033e 0x80416084510b1a 0x16417e8263109a) (w 0x2416a8925005a 0x10a4217842d080e 0xa42b88287084a 0x20a401a8798805b)) (q (w 0x1d6440987cf0e16 0x1ed42cc87aa80b3 0x1eac553884c813b 0x1ca438f8034814f) (w 0x21d437887150e36 0x1aa45c6410588ae 0x53e04287728257 0x1b8c36786d90069))) (q (q (w 0x225c2f986d50d96 0x126452040358bc2 0x48401a882f0f3a 0x23ec4268059020a) (w 0x29043c940358642 0xc8447d803509d2 0x29c2f98266806b 0x225c01a87b50f56)) (q (w 0x101c000854b0bc2 0x53c0148429085e 0x130201ac009005a 0x1dd40b2882f032e) (w 0x59e19086b50012 0x1e4a02cc0591011 0x59c0b6c79d0b32 0xc21c810900b2)))) (q (q (q (w 0x1ad401a857709a2 0x10bc20380010642 0xb40a780290852 0x48454440038012) (w 0x202c51e80bb00e6 0x412016c001101a 0xdc442686bd0242 0xa0c04e802d0002)) (q (w 0x133c55f830f006e 0x10bc21480030992 0xe25084070052 0x1b52014c239091d) (w 0x40c1d5402d89ba 0x213422b8790806b 0x2a201bc71b080e 0xdc3c984290856))) (q (q (w 0xde3c4871b058e 0xf8202cc3750cb9 0x178432987890206 0xdc117871b0f22) (w 0x1632039c123006f 0x2a9c1d340a98ec6 0x2bc15c41058f56 0x53e11c81d8815f)) (q (w 0xd141a08b7b0b19 0x13e42898ac705a6 0xbc42c6416782a6 0x65e1dc89fe82f7) (w 0x126419082390995 0x191c3ea87d10f4a 0x2a454f41998a36 0x152c2aa819912b6))))))) (q (q (q (q (q (q (w 0x240aa846d0b1a 0x20220cec2d30a26 0x179c3d5880b0e42 0x10e40ac832306e2) (w 0x26041be82010432 0x9ac203856d0152 0x152c0cc8555029a 0x2a628980090b1a)) (q (w 0x1ec20acca1900f5 0x8e43d987a90812 0x9ac0ac822f09b2 0x8645a2415986fa) (w 0x4220ccc14d111e 0x8bc21c88d914b6 0x23ec03d821909a2 0x2a0c29c85350d6a))) (q (q (w 0x2a40cc81590642 0x16342a585550942 0xb4c289800904d6 0x17c421c407b833a) (w 0x1f2c3ea87d10f4a 0x15e44f68219050e 0x146c2c08a830a72 0x24d41e9855b02aa)) (q (w 0x1ec22885130012 0xc3c4fb822e8343 0x202c40480bb0d6e 0xb541d3889b0fea) (w 0x26b20d2c46f08a2 0x6841be81a50b02 0x68603d819d04d6 0x45a0d2c84d0f89)))) (q (q (q (w 0x8bc190884d0c82 0x101c0d289bf086a 0x1ec22884710342 0x1ee0aa826b033a) (w 0x1634228846d0349 0x54c203816709f2 0x45e03d82d30a26 0x1f5402e83b70669)) (q (w 0x13844fd405d8f82 0x114402e89ec82cf 0x12840b3811702aa 0x27a448c405d8a26) (w 0x2f411c8167863e 0x9b41be80ba833b 0x9ac0ce847b0f66 0x6740df87a8833b))) (q (q (w 0x197a0cec401017a 0x4b41be87ab17b6 0x53c23d86fb04da 0x152c13583b7093a) (w 0xb4c02e858d00f6 0x197a0a7c3e70a26 0xdf409187f5081e 0x152c0a7828f04da)) (q (w 0x144c169805d0b1a 0xffc187819c829f 0x45c135814f045e 0x54c2ac83dd0a96) (w 0xb4c02e858d00f6 0x2f40b3414f8a26 0xedc0ec41678802 0x1ee411c8167045e))))) (q (q (q (q (w 0x15641ee814f1006 0x9ac02e858d0a96 0x1ec169851302a6 0x1c84416405d822e) (w 0x179c1a185b10f72 0x10e410083230c2a 0x9ac02e8a9b08fa 0x163202ec00900f6)) (q (w 0x54c2ac830d06d2 0x1ee28986d302aa 0x116a08bc3df0801 0x68c08b414f8c1a) (w 0x68c07c4117941a 0x111408b83c50146 0x2da07cc0d513d2 0x101c191861506e2))) (q (q (w 0x14e429b837d01f2 0xabc02e851308fa 0x45e0a9814d04d6 0xc8c30a81cb016d) (w 0x38c4f04167880e 0xf6c1e280a31526 0x5040b389e90806 0x2c7408b81dd0b1a)) (q (w 0x144c093812501aa 0x9ac0a982af00ba 0x1e9c05340a3829a 0x214439a40e38f72) (w 0x18541b8837d08b6 0x6f440141178646 0x45c20783eb0283 0x232405b80e3167e)))) (q (q (q (w 0xc8c19986150bf2 0x144c093826b045e 0x28e051800900ba 0x101c1608b990569) (w 0xec1be80f900f6 0x86452185390a6e 0x54c15780090a26 0x10e203dc14d04d6)) (q (w 0x1ee004807b0052 0xdf407c840706e1 0x86452185390a6e 0x5340a982af0a26) (w 0x80453f807e81c7 0xc8c16085e703da 0x38c21c81b10772 0x3ec08e8067005e))) (q (q (w 0x54c09280d500f6 0x21ac2898155029a 0x22ec004847b0472 0x28c48a826b024e) (w 0x1ee10381ec805f 0x3f4392407f8362 0x16940a2859f174a 0x16fc13b81350312)) (q (w 0x114035811d017a 0x1824359807f00ce 0x179c2fc864111f6 0xc8c1908253024a) (w 0x9ac24783b901f6 0xd1c39a40458472 0x14e41be83a709be 0x8bc02284390432)))))) (q (q (q (q (q (w 0x49c45d8915005e 0x71413580a308f6 0xbe004805d0a26 0x116135820109e9) (w 0x9d2035c7d90de1 0x1ac06381151532 0x1904464804508fa 0xc8c19083330bf2)) (q (w 0x24250805d045e 0x1ae135802f03a2 0x1ea417e81e903bd 0xc8c2fc8b3f04ea) (w 0x13d203fc2d51136 0x133c187837903d2 0x28e16a889b02b6 0x41405d84930cad))) (q (q (w 0x2f40518a610f52 0x9ac0e884a100fe 0x14e41be83230bf2 0x174289804508fa) (w 0x116035802f0012 0x40c22d82c71695 0x1ae3fe872f0f66 0x9ac01781d1008a)) (q (w 0x1062017c00900ba 0x1cbc3d98103058e 0x116004805d0ffa 0x2a42c6854b02b1) (w 0x664183839b06d2 0x9ac00484a1005e 0x1c9203fc5130a72 0xae424c82c71472)))) (q (q (q (w 0x112c2d7892517a6 0x69c11c832305aa 0x66402e814d0062 0x9ac00484a1005e) (w 0x1dd2018c513008a 0xa41908bd30d6a 0x14dc26880310872 0x1284017819900ba)) (q (w 0x11413585130012 0x2f4c0b283c88063 0x86421c80290362 0x66402e80310402) (w 0x144c00484a1005e 0x2e32018c04504d6 0x169c354867d046e 0x116144828b0b9a))) (q (q (w 0x155423289470525 0x1fc1e1830d0f56 0x1b4c29c82c106fa 0x23ec022846704c6) (w 0x1ec423583210d6a 0x1c743d6873f0f52 0x156c0cc80310f4a 0x146c00484a1005e)) (q (w 0x144c0e2815504d6 0x8141cf402f80ba 0x1762ce87f48063 0x1fe39a81031005) (w 0x28e1398b7304e1 0x1e4c20381210059 0xfa016c03700e6 0xd201bc305095e))))) (q (q (q (q (w 0x1c1438186fb08ae 0x23ec19040358de2 0x2a61628bac80e7 0x1b8201bc4ad006d) (w 0x9943f340d58a62 0x87410c8a4b135a 0x3e61ea82ac81c7 0x200a07ec28f05b9)) (q (w 0xc3c1c34105878e 0xb04163817a822b 0x45e25884b3060a 0x1b920a6c6c70175) (w 0x54e08b81290866 0x54c40e83731609 0x2c1208bc7af022e 0xc24182853511aa))) (q (q (w 0x54e08b84b1095e 0x14d4582808d0449 0x5540a884b1095e 0x103c33a408d82a6) (w 0x39c3b74153851e 0x22440acc08301cf 0x45c40384af095a 0x1a644034167811a)) (q (w 0x1144046881d022e 0x5320bdc3750cba 0x55c1f380370716 0x45c403815502a2) (w 0x20640468001103a 0x23c40b38b78806f 0xdc3f482dd050e 0x18340bd858d0582)))) (q (q (q (w 0x54425884b306ea 0x108a01bc15502ae 0xd4c2cf8ba5077a 0x57c1a485a5028a) (w 0x11440118b550932 0x56c2c688810992 0xb0416182c50bce 0x6c411083230792)) (q (w 0x206401b84390412 0x12cc25680090002 0x1d5c25884af0946 0x5540ab81510f92) (w 0xde3d7808d103a 0x1782046c19f0f69 0x5043dc41178232 0x50601b830c8233))) (q (q (w 0x256a0a6c0371149 0xdc4a34151806e 0x6601b801882ab 0x10d20abc037137d) (w 0xdc583415f806e 0x5ee01b83a482cf 0x5c20c4c03703ad 0xdc3f34171806e)) (q (w 0x67601b83b28333 0x241201bc03701c5 0x38e03982e905d6 0x1b620d0c1c90bb1) (w 0x38c3d141a38252 0xac1f840e38012 0xdea015c2e905ca 0x3c412e40898112)))))))) (q (q (q (q (q (q (q (w 0x16e430a8215010e 0xb9c172837b0c6a 0x187c2a98546810f 0x1e8c3458361056e) (w 0x124428281cd0a1e 0xbac17387bf089e 0x2417b82e905ea 0x18d430a80870fa6)) (q (w 0x18b4487867f1192 0xc6417382e506f6 0x1bf409086d9071a 0xb942f4811f00ce) (w 0x21e071878b05ce 0x182c49e80391491 0x394086810b0b96 0xc62078c0e30f16))) (q (q (w 0xb94043838d083e 0x1b6408f86fd05ce 0x1eea043c0f10242 0xcca078c0870056) (w 0xa6411681a594e2 0x10443ef86fd01a6 0xba417580f1081e 0x21c3dd80e30f16)) (q (w 0x692043c7c30012 0x3c600482e905d6 0x34c14c81a5845a 0x103c20887df0dfa) (w 0xae071878b0056 0xa1c13182c70f45 0x1eec07281a50502 0x1e2c043871f0056)))) (q (q (q (w 0x222015c7c301c6 0x68a043c2e705ca 0x1dc4015808700de 0x8fc1628262810f) (w 0x157c2eb85eb0b92 0x130c420818b02d6 0x89c19082510d6a 0x1f1c17582e501e2)) (q (w 0xba400380050e86 0x2404381e501c6 0x2512002c7df0f9e 0x110403082b1025a) (w 0x8b42c688b5166a 0x1cc2a085490a96 0x5f40a68bd501ea 0x140bc84a11416))) (q (q (w 0x2417482eb05c6 0x38c3c580870056 0x7f404586d8800b 0xa1c2d58201042a) (w 0x125447e837d0ee6 0x13440a687d70006 0x12844488a0b14f6 0x1e2c0bc802b05c6)) (q (w 0x1e002808701c6 0x15d405e84290b7d 0x21040ad84d1050a 0x8b42a586b50986) (w 0x3c411383210c8a 0xb9400387cf0bc2 0xac00482e905d6 0x16071878b000a))))) (q (q (q (q (w 0xb82003c5890929 0x1dc08e402b86fe 0x824102852480c3 0x4844dd407383a6) (w 0x36c0858013001a 0xdd4306864c80ef 0x22e09881d0810f 0x141c282950b4d)) (q (w 0x203438787611036 0x3c616287b481c7 0x3c407182c30f69 0x4a436b40e38902) (w 0xdec040825c81e3 0xb5444d834d0176 0x1d6207ac3230c2a 0x4ee09a813b166e))) (q (q (w 0xad20a6c7f30fd5 0xcbc05d416b8822 0x346002848301a2 0xb820c5c04904c5) (w 0x3cc44041a38c5e 0x13720d2c82f01e7 0x20ba0d4c80d0bca 0x101c39141af8932)) (q (w 0x203443a81a2836b 0x1640938125023e 0x116c43383b480b3 0x1cc402481a38206) (w 0x116a0dcc3750c1a 0x23c1c241bd851a 0x203442a83f906c2 0x183409081230dd6)))) (q (q (q (w 0x1c3c40d876106ea 0x23e00287ff00b2 0x48409181a90dd5 0x6d41b841a980b2) (w 0x484091862f101a 0x36c2f086330352 0x23e085808f0f3a 0x1ffc04780db0371)) (q (w 0xdd430681bc81b7 0x23c39880590e1e 0x1663da80db0f3a 0x168a047c0050365) (w 0x1428640db800a 0x6ce00284608353 0x18820dac00505f1 0x1445e41b9800a))) (q (q (w 0x6fe0028622837b 0x1b120e2c0050b3d 0x1452741cd800a 0x76e002845c83af) (w 0x92a0eec0051749 0x1421041e9800a 0x7ce00283e483db 0x11620fdc0050701)) (q (w 0x14059421b800a 0x87600283588167 0x35a112c0050709 0x1404840d7800a) (w 0x2465a98a32800b 0x88416e82150c11 0x2392115c3230c2a 0x127a11bc68114da)))))) (q (q (q (q (q (w 0x19c416a423d840e 0xa1c131423f95f2 0x73436481f2848f 0x10c2064c0c907da) (w 0x88434981910586 0x7361ba80c505fa 0x71405f811f0e1d 0x1ed402482c30b4a)) (q (w 0xaea024c7611036 0x11205fc2b90096 0x1264162867111f6 0x88416a832105fa) (w 0x1d8440d882f0b62 0x9460e285a48497 0x3ec2d4890d04ed 0x8e40d3844b0642))) (q (q (w 0x133c0fb815b0e82 0x5fc0a1813f05da 0x4fc176814304d6 0x1e344b181c282ff) (w 0x4fc176814302fe 0x2943ea41438012 0x69c00482d5124a 0x4fc3a881430c76)) (q (w 0x22618a8088827f 0x138a09fc01b027d 0x9745458253066e 0x50e306865d0b2e) (w 0x5fe1b581571359 0x279c1b581571495 0x279c132817e8387 0x96c528417f8386)))) (q (q (q (w 0x88e11183248387 0xc0c16d81d50285 0x9663c7843883ab 0x1eaa12dc61301f1) (w 0x1012079c80b01e6 0x622132c40313ca 0x6260fe81ff0336 0x10e20cdcb650871)) (q (w 0x16643874269843e 0x15ec4498407147a 0xcc2d0426d850e 0x52019c00b1596) (w 0x27d2137c37112f2 0x1ecc22a8a610372 0x205c3ae854f0ffa 0x105c20d83230bf2))) (q (q (w 0x298425b849a84f3 0x76c22a82cf013e 0x169c31281b90cd2 0x16c139427f828a) (w 0xb440c7827f0462 0x1ac440b875d04f2 0x17e4199890f06ea 0x105c20d84070646)) (q (w 0x16e0e7840f0fda 0x1344291853b105d 0x9ce1be820105a2 0xc8c2fc8a610f65) (w 0x61c1bf80d684f3 0xe9c139855d04f2 0x1d741a1826300b6 0x1ac4306826b102e))))) (q (q (q (q (w 0xe8202dc55b06ea 0xd2206bc023004a 0x10e2025c04b009a 0xb1448b404d8432) (w 0x9ce16285968433 0x2f5212bc2d704ad 0xcfc3a5417d82fa 0x9fe2cc882884f3)) (q (w 0x2942075c0eb022d 0xe2c20441178312 0x200c41b882d1066 0x28e5c780a2850b) (w 0x7c60f8866303dd 0x45e0bc81c3022d 0x1812148c29d08b5 0x1eaa149c2150732))) (q (q (w 0xa6e3dc847b0cea 0x50e1c581430605 0xb7a157c6271555 0x177215ac4a70952) (w 0x1a4c0a140db81b6 0xaee1c5810e856f 0x28a0bec17d0871 0xaf616282c30426)) (q (w 0x9ce3068273056d 0xb1c115808b04c5 0x22e091871b0f3a 0x2f9a115c9630871) (w 0x289c36442d187fa 0x12a434b42d386ca 0xaf407e42d9894e 0xb6e0d682b8857b)))) (q (q (q (w 0x966100828704b1 0xb7609a81eb0ec1 0xf620cec19d0871 0xb7e5268053015a) (w 0x14c04980fb0209 0x6e40ed802a820b 0xae16581450b4e 0xa840ad8287046d)) (q (w 0x39c52683d917ce 0x11e420b81a8846f 0xb641c585990d32 0xa3c44a82bc8353) (w 0x1d643cc82390b62 0xdd430688291026 0xd2215ec3210b52 0x2e3415985010aa2))) (q (q (w 0xb142d3868f0d5a 0xb6619088fb0586 0x6b60d681d30a01 0xb640c78187047d) (w 0x63e24c826305fa 0x74e396812d0e15 0x136c02a804f09fd 0x56c0b38af90a0e)) (q (w 0x7943d987ad1466 0x6fa027c1710492 0x1b443cd4055865e 0x6d432c41718f22) (w 0x4c437d423f88c6 0xdc35f41318dae 0xafc1e589751496 0x2d12124c4e70cde))))))) (q (q (q (q (q (q (w 0x88c0cc821f142e 0x87e273893512ea 0x5ec33784251261 0x5ee4f384e7043e) (w 0x22420a0c5550281 0x6243b9421f8942 0x2eec0bc84a1116e 0xa2c109825c8447)) (q (w 0x97615189028427 0x922151c0570a71 0x133a15fc4a102f6 0xa941a742e185a2) (w 0xb8e3368574854b 0x1cf20bdc4a102f5 0xab4154888f0a26 0xb41ea8a4b006e))) (q (q (w 0x6b4022403789ce 0x882156c499031e 0x7561ba869303aa 0x178c1dd83ad13b1) (w 0xab6156824a85cb 0x6fa173c1b10e5d 0x26c3d442e98d92 0x49431742eb8f62)) (q (w 0xbd624283a705e3 0x1dea17bcb0b0139 0xbe62ad82e3075a 0x152c11382af013d) (w 0x6d431b86a905f2 0xd6c172832b037a 0x1d6c34c840707a2 0x1eb43da846b013a)))) (q (q (q (w 0x23ec2f088970c66 0xf9c199867f0642 0xd4406b80ea813f 0x1a6420680c90d92) (w 0x1d6c18a89b717c6 0x1eb43d887b5013a 0x4ec2f088970c66 0x29a064c3210d6a)) (q (w 0x2c2c26e40eb9616 0x231437741bd8dae 0x5de0bb8438855f 0x10e203ec07d0871) (w 0x7f421c41f983f2 0x7fe0ff843883fb 0x10e20bcc1790871 0x7dc21c407980f2))) (q (q (w 0x7d60fa843883ef 0x296217cc1e5107d 0x2a6c21c430383ca 0x59e0b38438860b) (w 0x10e2183cb3d0871 0x2ce421c43099122 0xc6653c8438861b 0x265a048c0910871)) (q (w 0x7945a2432583ca 0xcde19c8438865b 0x10e20c0c1e50301 0x33421c43399186) (w 0xd062f78438819b 0x10e20b9c1730871 0x79406f43458f2e 0xd1e0f2868481bf))))) (q (q (q (q (w 0x64a1a4c1e50915 0x2cec21c419383ca 0xd3e51a84388697 0x85a1a9c4130871) (w 0xbfc21c421783ca 0x3e007843885ff 0x10e2050c0a10871 0x28cc21c43558746)) (q (w 0x1de0f2807686b3 0x10e20c4c1890871 0xcc21c41c38386 0x5660ac84388067) (w 0x10e20f2c21f0871 0x88c21c421f854a 0x8de11b84388447 0x10e2027c04f0871))) (q (q (w 0x39c21c4117822e 0xde01b843881cf 0x4fe0088017027d 0x50627681410af1) (w 0x2c2c152c1250dad 0x1eac1ba86810526 0x11ec3dc87b50f62 0xb04110435f84d6)) (q (w 0xd9608f87348583 0x15ec2bc8a1f0cd9 0x31c09286fa86d3 0x7f436b815b04ea) (w 0x17e417e8201042a 0x32c0eb41fd8646 0x21c413b8443026e 0xace15981d782ca)))) (q (q (q (w 0xfdc43880470341 0x2eb20d0c73f0f62 0x8e416281d70eb2 0x84c0cf82530342) (w 0xdd430682090e9a 0x23ec19185f90bce 0x12942a141a18642 0x25c06d41d78956)) (q (w 0x8409b81c90376 0x29841388275008e 0x860b283f710e2 0x2984161815d1759) (w 0x1ec43ac8239058a 0x8610481b70042 0x7f410a80790dad 0x13442be409785fa))) (q (q (w 0xc3c1d684c103b2 0x9dc05e84030802 0xc8435a83230bf2 0x57611780db885e) (w 0x25c14681270df5 0xa2c15941b7845e 0x88417e887104a6 0x6ee19185f90bce)) (q (w 0x298416281610b4d 0x894146830b06c2 0xc8c2fc83750c1a 0x8e419088fb03ae) (w 0xbdc24682a482c3 0x1d6c3da87b90536 0x85417e41fd8f56 0x28a14dc6e1044b)))))) (q (q (q (q (q (w 0xb141618187026a 0x17e413182fd14c2 0xc8447d81d70646 0x5042bd40a38472) (w 0x8240ea414182be 0x61e39f87b50eb6 0x2a2152c0fb0769 0x67c3a682130512)) (q (w 0xaac15481988153 0x57e4f3815f1496 0x9ac064809f045d 0x27e1af87ab0f66) (w 0x20bc41981a9104d 0xdd4349865d1016 0x6a615e882c8193 0x26410782c304a1))) (q (q (w 0xbf4131813502d2 0xc8c2fc8a61167e 0xc8447d823903ae 0x2661ba860d0426) (w 0x200c0f683130175 0x90404c8561051a 0xdd432e8a8b0716 0x150c2a483cf03ae)) (q (w 0xd6c11c832111f6 0x6a424c83330cfe 0x54c142420f84d6 0x6b45d14153841e) (w 0x92c451854f08f2 0xbd41ad8153106e 0x19fc35a83750cba 0x150c2a483cf0666)))) (q (q (q (w 0x23ec13581a90932 0x2620a9c2390642 0x22ec406820f8482 0x6a424c854902a6) (w 0xc8447d826b0192 0x32611c83330cfe 0x1c340a9c11f0e5d 0x209c3fe816103d2)) (q (w 0x75c405875d105e 0x58619088fb0472 0x2e3420681b90d55 0x2641718289045e) (w 0x1a64120840706b6 0xeb41e7854b1516 0x9ac24c85490a86 0xccc33f83750cba))) (q (q (w 0xc8447d823903ae 0x114c02a41b98ab6 0x1a6442c84270176 0x9cc3fd82890716) (w 0x6e43ac80a304fe 0x8e40eb83750cba 0x5842ad832111f6 0x1d84156882880ab)) (q (w 0x75c199867f0d6a 0x6e619088fb0472 0x152c04c8a3d05c5 0x150c120822f075a) (w 0x1fd427485c30a92 0x5840dc80551012 0x23ec13580c90ab6 0x8e4199867f0642))))) (q (q (q (q (w 0x6bc4144055813e 0x326093870e813f 0x114429082c10b19 0x12c023836306ee) (w 0xf3c1de854b000a 0x194c31985490a86 0x29419088fb0bc2 0x13fc284850b0a0e)) (q (w 0x16199867f069a 0x113c1bb83cd03f5 0x169c025804706c6 0x142c002823113be) (w 0x18cc052834d09fe 0xccc33f85e10ca6 0x11ac3d887ad0e7e 0x1ed410987a90f66))) (q (q (w 0xb8a002c3750c1a 0x4bc3f240478852 0x9ac48a834300d6 0x1aa025c3750c1a) (w 0x10a41b48123050e 0x31c093870c80d7 0x12c035822f0136 0x191413588270ffa)) (q (w 0xc8447d82390bc2 0x2e34147820e8097 0xccc33f85cd0d52 0xdd4306821303ae) (w 0xc8447d84990a92 0x1ae16282c30472 0x31e09b80a50e9d 0x183407e80af0831)))) (q (q (q (w 0x8e419185af06ea 0x6a4063806b015f 0x1ae199867f04d6 0xa1c29984d11139) (w 0x90418a8099097a 0x152c023822f0b86 0x12642a48543075a 0xc8447d86b504d6)) (q (w 0x11e11c83330cfe 0x28c14681270e15 0x14025806b008e 0x5a4024404780aa) (w 0x3f44428241167e 0x27c0d688a3051e 0x20a4417824b0372 0x17e41ba860d008e))) (q (q (w 0x19fc19086b50646 0x1600282390666 0x23c2e6823b0255 0x7c40f581c901ae) (w 0x134c26b86670512 0x1ecc3da808d02ca 0x1eb43d8846b0212 0xdd4306826b0e7e)) (q (w 0x23ec35a83230bce 0x572023c0050642 0x1c340d08165050e 0x9ac41788270042) (w 0x75c2fc83750c1a 0x1402388fb0472 0x156c19185e70642 0x20bc44a89c11066))))))))) (q (q (q (q (q (q (q (q (w 0x8600283750c1a 0x59439082d714c1 0x2024c2390772 0x7ac0a2816303ba) (w 0x124414804b8426 0xee416e82c3058a 0x75c01081b10052 0xdd430680470472)) (q (w 0x23ec19185f90bce 0x7f2002c0050642 0x16c410a86d70252 0x863da826b0f72) (w 0x2743ad8a6d0175 0x1ecc250800f0002 0x752023c7ab000a 0x2743ad81f310b2))) (q (q (w 0xa3437d814106ae 0x8bc04b82870512 0x12d413587ab008e 0x1e943d6873f000a) (w 0x11e010855b0f6a 0x25bc39180ad0679 0x264c1be800f0252 0x128424384290652)) (q (w 0x8400285e10c66 0x1ed402381b7008e 0xb1c1b2402184d6 0x28c14780af1232) (w 0x2d42014047896a 0x2a2c139840704ae 0x156147865d0716 0x1ae38281250dc1)))) (q (q (q (w 0x1a4c41d8a8500aa 0x19fc19185af06ea 0x23ec11c81d70666 0x1344051828d0642) (w 0x1c3c2fb87ee80ab 0x3c136805500b2 0xa3414384a104d6 0x1aa007c4b50146)) (q (w 0xdc202aca851516 0x154406870f05e2 0x15dc2bc84d1080e 0x3c1178a5b0a96) (w 0x1a4c32e826b0002 0xa1c19088fb06ea 0x11c25a80a3051a 0x1b2a007c0050042))) (q (q (w 0x4a4268870f150a 0x296c2a5857716fa 0x3c000847f045e 0x28c143828d008e) (w 0xc8434988fb0042 0x1425a826b06ea 0x8609b82dc801f 0x1eaa02ac4b5030d)) (q (w 0x270437d8055024e 0x183400287b5112a 0xd0a02ac00f06ea 0x22ea035c82f0412) (w 0x82443988950286 0xdd4349860d096a 0xb1419185e70042 0x24e2046c26b010e))))) (q (q (q (q (w 0x1cc441b85b10242 0x9ac04382c7011a 0x1834054882e811b 0x23ec11c81d706ea) (w 0xc8c2f380210642 0xdd4306804a811f 0x8419088fb03ae 0xa40d883230bce)) (q (w 0x8e41dc82c50586 0x8f409086ea8097 0xee4163804b0e62 0x2342ad808f0362) (w 0x8e419185e7096a 0x4bc49c85b0811b 0xb1c0258731106e 0x1834135808700d6))) (q (q (w 0x48c398406b86ea 0x23c1dc804b058e 0x12d4046806b0ab6 0x15411c800f000a) (w 0x13f41bb40058012 0x8f4058806f071e 0x6fc1c983a6801f 0x1c742ca85a703b6)) (q (w 0x49408f82310dae 0x2c2c20b841b110a 0x73c1ac826f02b6 0x98c30685f90402) (w 0xbc1ba83230b62 0x1ee43d6873f000a 0x12e3d5826b08f6 0x4041c4821b06c5)))) (q (q (q (w 0x19c1a887a906ee 0x71402181c10bfe 0x51409386fb0186 0x1b5c10882cf0b4a) (w 0x9d411d82310252 0x73c1ac815b04e2 0x17e431986530402 0xc8c2f085b104c6)) (q (w 0x1eb439f8005005e 0x9ac23d87b90f66 0x103c06740438096 0x8042d2826f0b7a) (w 0x9c05785b1058a 0xc7c19185f9110a 0xd62013c0050472 0x16c4025c15b0402))) (q (q (w 0x1140c74055910a 0x20cc3b4882d0932 0x146c05782c500aa 0x1ad419185f9005e) (w 0x23ec0eb83330cfe 0x1402182390642 0x10e0048043008e 0x112c0ee81210dbd)) (q (w 0x4d40b181e7028a 0xb0c11c8a6103ae 0xc8c2fc836704ce 0x814101832111f6) (w 0xa3c13180430b62 0x1eb4015871c808f 0x254013402b8e7e 0x2cfc01487290e2a)))))) (q (q (q (q (q (w 0x106c01582c70586 0x9bc02d841f082e 0xa3c1318047016e 0xdd430685e1112e) (w 0x80400283230bf2 0x10c2d882050406 0x8f437740278012 0x2ebc19185e70242)) (q (w 0x22014c0270086 0xa439a82c7015e 0x1b7a013c0270f72 0x112c0ee8725025e) (w 0x4d40b181e7028a 0x17e411c8a6103ae 0x2419088fb0646 0x814078845b0586))) (q (q (w 0xd9c131860d0406 0x9c02183750b62 0x48c39a4029851e 0x9c05782c70057) (w 0x9e00480290f72 0x614014c231059d 0x2440ad818304e2 0xbf410081cf06b2)) (q (w 0x1cfc017826b04c6 0xc8c2fc80050f5a 0x1bec14680090087 0x8ba023c111023e) (w 0x275c187817f087e 0x5cc26382010c8a 0x1bec25088550bc2 0x9ac02384e7023e)))) (q (q (q (w 0x143d58027005e 0xcc450484e4808f 0x60c0748af9030a 0x8041ac809102b6) (w 0x98c17e82cd0596 0x1cfc2ad802f0a36 0x1ad43d887b30f5a 0x1401380090642)) (q (w 0x83436b405584d6 0x1bec16681250442 0x11ac02a828d008a 0xc8435a88fb0012) (w 0x9c2ad851b0f62 0x1c7400287ad0e7e 0x155c4d6405b808e 0x29c0b9840713ae))) (q (q (w 0xbc023805b0942 0xa2023c027000a 0xbf413881cf040a 0xa619185f904c6) (w 0x16e0d5820310e1 0xbf401482cb0061 0x146c235804504c6 0x1eb439f855b000a)) (q (w 0xc8447d86b502ca 0x9c19185e700b6 0x24014c7b30f62 0x5040ab83e28063) (w 0x85c28883d5032a 0x139c2648193065a 0x11c018805b8942 0x9c002826b0f4a))))) (q (q (q (q (w 0x11e16d80448063 0xbc530804b05f9 0x12e00283230bf2 0x95c386888302a5) (w 0x75c19185af1016 0xa3419088fb0472 0x126416c804680d7 0x19fc35a83230b5e)) (q (w 0x23ec11c81d70666 0x24aa023c28b0642 0x1c2c08f88df17a6 0x16bc2ad851b008e) (w 0xa3400280270646 0x36c0a340478096 0x1d6437983a104ee 0x1ac02381350272))) (q (q (w 0x8e40258287051a 0x23ec19185f904d6 0x2401380310642 0x29841438b1080d7) (w 0x13240cc815b0aae 0x139c01784a102e6 0xc8c2fc806b0012 0x1ae01380050062)) (q (w 0x112c043c1dd0ff5 0x58c16181e71132 0x98c17e813502ca 0x75c19185f914c2) (w 0x1ac19088fb0472 0xb5c05f408d8062 0x32c22181bb038a 0x1c3413e80db045e)))) (q (q (q (w 0x59402482770eba 0x16bc2fc85e704d6 0x23ec11c81d70646 0x12614682870642) (w 0x22041e48023010d 0xee416282d7028a 0x209c3ac81b1091e 0x234144828b0092)) (q (w 0xc8c2f3823903ae 0x9c018832111f6 0x16a011c00900d6 0x9ac03580230c8e) (w 0x8e01380050a36 0xa601480550085 0x4b411082cd0e39 0x11409886fb041a))) (q (q (w 0x11ac3d88029051a 0x1428d873f0f5a 0x23ec35a80230ab6 0x12c014c0270642) (w 0x1b9c09788de8063 0xc41fa816504c6 0xdd4306802314c2 0xc601483230bf2)) (q (w 0x52a021c4291199 0x95c3868221025a 0x8e40eb83230b5e 0x116146832111f6) (w 0x1d641d083ef04ed 0x11402381350272 0x141358043045e 0x23ec19185f90046))))))) (q (q (q (q (q (q (w 0x8e401882870642 0x1f52021c0270052 0xa40218745008e 0x74c16383b88087) (w 0xa340218049104e 0x9c01482390062 0x3e2014c0090046 0x139c47b815502be)) (q (w 0x9ac01180290c8e 0x9c002802f0a36 0x8e0268514800b 0x1ed436b86910449) (w 0xa6250817c804f 0x38403081211385 0xc60698448805f 0x40c1e180b30911))) (q (q (w 0xb1c441845b08ae 0x18342f088970b8a 0x11639a804386ea 0x208c3b488030fc6) (w 0x3ca023c09300a6 0x1ec37740498d1a 0xb0c10c404b975e 0xc8c3a6819f0bce)) (q (w 0x20340d8804d8412 0x1440287531016 0x156103844880a7 0x13616382e70099) (w 0x16e0bc82e1072d 0x107c36a81250df1 0x1e841ba816d0526 0x452030c0050f3a)))) (q (q (q (w 0x10042028059080e 0x45c5f385cb00ce 0x1ae0ac80e502f2 0x3600681770181) (w 0x1ac250834b0106 0xa1c575406180c2 0x21643bd82fd075a 0x6fc0da83610d52)) (q (w 0xd6c172832b03da 0x1e5439d855b097e 0xf9c3cd802d0f3a 0x1e241ba860d07a2) (w 0xccc33f832111f6 0xcbc18e406b800a 0x77c05d80d1004a 0x18cc03584b50002))) (q (q (w 0x1840b685e1074e 0x14576879b0f2a 0x10243c8402587ce 0x41c038406b8f32) (w 0x77c1f085b5062e 0x40f982150176 0x1ac25a82d303aa 0xe9c34986330ca6)) (q (w 0xf41ba816d0bc2 0x2bb4250879b004a 0x1e2439d87950f3a 0x6030855b000a) (w 0x1294119885905d1 0x76417e80e90656 0xa1c1878327044e 0x15d42bd84030a96))))) (q (q (q (q (w 0x23ec20383d10272 0xc841b883a70c66 0x39452683ad0bc2 0x2b42f480790c5e) (w 0x24245f3815b07b2 0x39c030821f149a 0x1002012c00101ca 0xc3418482e10ae6)) (q (w 0x4072802502f2 0x1dca012c4a100c2 0xa9c06982990082 0x534204870280d7) (w 0xd2c042806b1246 0x101c1c5803d0942 0x19741c5859902d6 0x184012803d06ea))) (q (q (w 0x5e41ec40258002 0x18607380e50b96 0x2f406985e50485 0x20bc1d0815b0b96) (w 0x18401e8829176e 0xc1c000802500b2 0x4012805900c2 0x1e4c11b88088003)) (q (w 0x1e414d4025800a 0x941868117050e 0x28440883210d6a 0x143c980e500c2) (w 0x1c1414e82c8804b 0x211c370812515a2 0x1e4c01488110292 0xdd43588693000a)))) (q (q (q (w 0x44068025007a 0x1c604d87f480d7 0xe840ad85cb017a 0x17843228809062a) (w 0xc1c40580050f26 0x9401e806b0142 0x140008793101a 0x67c4a780c48003)) (q (w 0x43c3d0802d0412 0x143ce800115da 0x7ac15d8bae804b 0xa1c2f3828302b6) (w 0x94072819f0646 0x12d415b406b8002 0x7ac12281c9010a 0xa042f4815b0156))) (q (q (w 0x8414380670506 0x8240cf874d0892 0x41ba83230bce 0x1ac2ad802501ca) (w 0x1ae2248260804b 0x2f6c20882c50bf5 0x43c062819104a6 0xe2c0cf874d0b32)) (q (w 0x824012803d000a 0x17f414f407b8002 0x5ac0ea81f309ae 0xe441c58599018a) (w 0xad40cf874d04a6 0x8410483750d26 0x178419188970bce 0x9401e807b0ab6)))))) (q (q (q (q (q (w 0xd22012c001000a 0x1cc4090811f01c6 0x206c3da87ff0086 0x9600080250ec2) (w 0x67c14e811f0e09 0x1ee3a682c70e4e 0x1dcc0ad8121068d 0x143c9880d010a)) (q (w 0x20c25a80528107 0xb1c393807b1022 0x67c3a685e7050e 0x943d5880d0646) (w 0x1e22000c0090002 0x9600080050116 0xbf422d82150d99 0x48c1438127004e))) (q (q (w 0x293409483d90542 0x9400080e701ca 0x1b5a013c3230c2a 0x14e3dc87b1098a) (w 0x23d42698b4105dd 0xaa03dc2d50ce2 0x1ec3778215086e 0x47c385402b8252)) (q (w 0xbf4110829d11be 0xac41686e7042a 0xb5447a812900a6 0x9e0008027007a) (w 0x322015c0590b95 0x18401e833f082a 0x16441488370ffe 0x9e0008025004e)))) (q (q (q (w 0x14e10a88df0441 0x88410a81290da9 0x1ee091871b058e 0x2041c0050f12) (w 0x162c0f140858252 0x264c00381f700ca 0xcec07f85e90602 0x2f9c05682290aea)) (q (w 0x23b44b789090806 0x4c091825d0032 0x87c214806101ca 0x101c4a782fc800f) (w 0x1b5c19f8215150a 0x1961ba86930f52 0x1b7c36682c70345 0xa1c5818576810f))) (q (q (w 0x2a1417e806709a2 0x1834043821508e6 0x22e03283750d26 0x26c39287770dbd) (w 0x194091808b017a 0x20c0428007007a 0x401385e10c8a 0x4a40298086800f)) (q (w 0x143cc80e50246 0x14e19186150f62 0x73441383110175 0x4a43738215071e) (w 0x1ec42ad8053007a 0x400387fb0eb2 0x48c0c54007804e 0x111c203857b050e))))) (q (q (q (q (w 0x56c268802b017a 0x20bc04f83a1097a 0xb5401e8671176e 0x1e7402c882900c2) (w 0x40028027000e 0xe42e540078012 0x39406f826507b2 0xae34181a4804f)) (q (w 0x12e410540398f6a 0x18fc25c81ee80a7 0x1ec436b8a8500de 0x7bc02988de80b3) (w 0x48c366806f0c7e 0x23d40008059058e 0x22a444d83491272 0xe4003808505aa))) (q (q (w 0x1e00380851272 0x88a012c0250052 0x5e400184a100b6 0x1ec3ce4003800e) (w 0xa600080050f12 0xe01480030049 0x4a43da89390055 0xad4026874c804b)) (q (w 0xa616a88f50412 0xa436b800f0f65 0x1401081290246 0x18cc0008007096a) (w 0xb5445488f50bc2 0x400180250006 0x98c12c82208003 0x79401b4003858e)))) (q (q (q (w 0x1e00084e7000a 0xdb402f85130331 0x139c50b88f702aa 0x1be420f826e801f) (w 0x143c987a103a2 0x15c0ce40218002 0x66c03c82690002 0x49413480210002)) (q (w 0xeb40b840218002 0x954391840101f6 0x194c26f8863007a 0xb542f0838d1136) (w 0x1e4c3d0802d0daa 0x39c16f4025800a 0x1ba41c684de8053 0xabc08c402b9066))) (q (q (w 0x103403a8769105a 0xf4359802b081e 0xb5444d81cb0052 0xc8447d85e10ca6) (w 0x174163831a8053 0xa43d58727016e 0x183401280d3023e 0xa619185af06ea)) (q (w 0x5dc03e81c103fd 0x11c0de400b8016 0x7e428381668057 0xbf40d384ff0402) (w 0x202c14e80a5069a 0x202427487050fea 0xa4005802b1022 0x840128001060a)))))))) (q (q (q (q (q (w 0x1e42010c2d5124a 0x24943cd867b014a 0xa6002879905aa 0x1ecc39782910e19) (w 0x218c14b801e8057 0xd9c2ca823d03de 0x1b5c0378207071a 0x18342f085b70f5a)) (q (w 0x7e19185e706ea 0xde374844d0e5d 0xb1c22d88670571 0xdc0d8823d0d9a) (w 0x16bc2f383750c1a 0x2f3402540398646 0x24c0828832808f 0x17843298027007a))) (q (q (w 0x202a017c029005e 0x1eac3fa84e91702 0x1c02025c2d5124a 0x103c26f804d84f2) (w 0x179c025802f008e 0xa4013803d0646 0x3dc15840218042 0x115c08182fe8053)) (q (w 0x1be438d841f058e 0x1e243c987a10f22 0x494090834f02f2 0xbe000800500f2) (w 0xb4420081c30051 0x133c1a580e5061a 0x940bc84a11312 0x960008021005e)))) (q (q (q (w 0x112448982070dd1 0x17a42e5806702b6 0x217a014c5e701ca 0x48436a806f071a) (w 0xb54021889b0e36 0x1cec3ca87930f22 0xbe01280050f12 0x10a025c12501d5)) (q (w 0x2a8c55086f30e0e 0x10c3784053883e 0xdf420586f30e06 0x494029837107ae) (w 0x12c1ba86b10002 0x11440140578242 0x15c022c8230ed2 0x202a025c1210096))) (q (q (w 0x1fd439381130362 0x94090804b0f56 0xe3420586ca8097 0xf456984df06fa) (w 0x47c0de80470052 0x403b813d021a 0x8401786af004a 0xc8c2f383750096)) (q (w 0x1ee420f801e8043 0x81c1c6806a803f 0x27f4043830f00de 0x103c029803d01a6) (w 0x7c20383750c1a 0x72c00f80450396 0x12c01780250042 0x1b840378048803f))))) (q (q (q (w 0x7e012804b003e 0x53c38d40218252 0x1e2409181d106ea 0x7a012c127000a) (w 0x83402740298246 0x1ec423582fd0402 0x19c400086d70d22 0x14ea017c2d5124a)) (q (w 0xcdc0a881f509ee 0xf045f380ad14ea 0x18452680130542 0x4e00083e701ca) (w 0x1bc43928415067d 0x1834131845b11be 0x1f34381404586ea 0xf4022829d049e))) (w 0xc14005802f0026 0x84093860d0056 0x41ba85e10ca6 0x2e00f80250052)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,240),(1,1040432123196325917),(2,55),(3,136904700747822),(4,114),(5,9150620995134981824558),(6,12282028078),(7,9187564043226247086263),(10,66527433523256),(12,98967590600851),(14,107212048482320),(15,136354475819123),(16,136352462151795),(17,75264524556531677361709102),(18,16644841654),(19,126458267099183),(20,136352462250099),(22,119309226369078),(24,15975704610680141635598),(25,118761685311534),(26,8264843990134350864408),(27,702640713821020207),(28,6752210974992601931823),(29,123159598211216),(30,1753174),(31,1044962122311319752),(32,75263602088707657959678102),(33,3689785713937504026653),(38,69518547808101695264317521),(42,15975704609030806839310),(48,118209782104110),(49,8486204898674880069660),(56,103371422236366404756103190),(57,4021732510230953451554),(59,100615851237423),(63,1116978477548396571),(68,56630687907854),(77,12618090917005437362198),(80,9187487455639067426862),(83,123155772014650),(91,1441275036530638904),(92,4462655056206179551408873255616652),(93,58829979648070),(102,873798943158386734),(106,8264825971336050040848),(108,136903627563161),(119,819741454247182390),(122,481935192605786129),(137,50031738830877),(157,196828017123363),(159,1597611),(162,14905419600110310195234),(166,8486511197880870289497),(168,1085491219483205826),(181,1585320400987488281),(183,13355929156955450859567),(189,136905372786833),(192,8486331036855224827951),(196,833264898251276334),(199,60150000983179944356001973506534735906),(203,94906432494147804185616411),(204,9187564043223227007144),(205,132502560841774),(217,30226576990133590396829724),(225,1040432131384459310),(229,85771571437656),(240,1121528813870096557),(242,127558852468782),(250,97317987409966),(269,14942313110800872046621),(270,284758551601791844287768707086),(271,136901479964718),(272,491568),(277,1040455772025577518),(282,11585073224685896048666),(286,166029410254865),(287,30226687684108831536250908),(289,56630755123222),(291,1515580),(292,9187564043226314358928),(294,136347495563278),(301,616563963000015300279711612982),(302,1121514516997644435),(305,491576),(308,132503030603822),(330,3154452505),(332,1121496924475826326),(336,116010826260627),(337,132505111232683),(338,85216178167858),(351,136905372786902),(362,424),(364,492748808054210104164257477494990757494818),(373,12618608837559386062870),(380,75264192600716640590700591),(385,8486326515111373619247),(387,127007955804206),(390,1040449723772100654),(396,7158165463547868659758),(400,420),(401,432),(402,8486331036855090610223),(410,58830046847058),(412,84672462807086),(415,517970588104065111),(416,8264843991236346036270),(418,8597218666330316947502),(425,8486322022506594091054),(426,86321730248750),(429,1630361895557636173),(432,175925820301337),(438,1121528812863414441),(440,6510280784),(442,413),(462,175925820260381),(467,6510313552),(471,465522895143708307142464802077541291606022),(474,32989308665882),(484,26391433527334),(506,175925618925585),(516,481941791085092944),(539,3959816221),(557,175925820325917),(559,8486466123397393989648),(571,5387097863744825712655),(592,227),(607,1035927977571672118),(620,1035891693687857202),(628,1035951067315855456),(631,1085497267669303441),(706,15828342306384915390486),(727,3547451),(741,100616455241874),(752,428),(755,3547439),(797,1035908187906162790),(802,3514711),(809,3514715),(824,3481959),(829,100059182391339),(840,136349642866745),(855,15503646855),(857,24832032869),(864,1540287703315832914),(872,1558304301049856026),(890,684627416971264024),(913,12323397936965328486480),(931,1121523315238314134),(938,1008886590141939808),(950,6715272446999947296814),(958,1121523862846480534),(1091,132506722082992),(1092,118211527385238),(1093,126457864577158),(1101,3481935),(1111,12618608837559453409302),(1120,7158160941804285935750),(1122,55497439296893703018447289698463531025),(1125,96768431890447),(1126,9187564039927108223160),(1133,1035891143059628115),(1142,972895731307700371),(1149,3449203),(1161,11142315338119445266446),(1170,3481963),(1175,1008927826593251472),(1178,1121528813870252205),(1267,136905372786883),(1308,1630361895557619754),(1317,1121528813870317752),(1318,1035946125889290374),(1338,824243403734728790),(1369,968374534997622918),(1376,13355929156955920621615),(1392,963853889651286074),(1418,12322888965331752198158),(1501,136903694672053),(1513,1035913683047768091),(1522,5608467799828595679289),(1523,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x39418681c30561 0x49c0f2830709d6 0x7c01280010016 0x8741c4821a8017) (w 0x232c0a28833049a 0x69c0e38201031a 0x8d4089843708b6 0x1fc39a860d0b5e)) (q (w 0x20b401483750646 0x200c3b488230f72 0x4e010800b0dde 0x4c09180030e69) (w 0x7c012800b0f72 0x1b5c34883f48007 0x1bc10380308017 0x1b32005c6d70016))) (q (q (w 0x179c11e86df0226 0x6c401b40138646 0x1834014800b0026 0xc01083750646) (w 0x6ca001c01f004a 0x1e6c0d3835b1472 0x3743b68353097e 0x5ac20e803d0e46)) (q (w 0xe9c1e8811f0df2 0x48436a838d06e2 0xb43ca811101de 0x226c00283750cba) (w 0xf2005c2d5124a 0x1b541c6816b0066 0x2c08f86f90242 0x1e4c01683750cba)))) (q (q (q (w 0x1c2a005c007000a 0x221a00fc6cb162a 0x22241d484030ae6 0x29d40fa80231116) (w 0xa841e08be70032 0xd54526825d0216 0x1c1f380e500c2 0x48c005800d043e)) (q (w 0x8609080030002 0x7c208804d02d5 0x284085811d00ce 0x47c09080cd1182) (w 0x197401e800b001a 0x1c16a889b06ea 0x2e01080030246 0x96381809b0e15))) (q (q (w 0x1c2014c5850bc1 0x94014814d0822 0x19140058355017a 0x47c010803d0bc2) (w 0x2e0018123000e 0x14141ae80730441 0x1e6c33d8ac105b2 0x1be414a8361097e)) (q (w 0xb543068925023e 0x1e242ad851b06ea 0x400187950e76 0xbe2010c00b000a) (w 0x1401684e70942 0x8425a825b0002 0x4001800b0a36 0x2e2010c005005a))))) (q (q (q (q (w 0x24d40f0803b125e 0x4743be80510332 0x434273874702ea 0x39455983030b96) (w 0x9603b80010242 0x1bd431d84110485 0xbe06a845e8057 0x1bc1c6816b003d)) (q (w 0xdd432e8121005e 0x7e01e82d51136 0x191400f80711011 0x1dc18185e1017a) (w 0x92200fc025007a 0x9400f81210942 0xc0008123023e 0x1b7a00fc00b0042))) (q (q (w 0x9637380d5067e 0xf4012806f00a9 0x48408f80270646 0x8400f86af01c2) (w 0x1e42005c1230016 0x15ec1a281a70226 0x8841318201050e 0xb438d8007058e)) (q (w 0x10200fc0050f12 0xa0c09281cb080e 0x7c15380d30532 0xce2010c0030016) (w 0x1c9c3aa82c7054a 0x8b401080a10f56 0x3406981270532 0x86001800b003e)))) (q (q (q (w 0x18452680ad0681 0xa8a006c00d01ca 0x72c1be819b04d2 0x401a841102d6) (w 0xf41ba865d0902 0x2c00f8481001a 0x130a012c0210006 0xa1c18c815b09d2)) (q (w 0x88413186710402 0xf4163831505aa 0x343d587271012 0x84001800b003e) (w 0x544011400d804a 0x10a412e88ed0032 0x7c10f800100c2 0x3d200cc0030016))) (q (q (w 0x1ecc19f831501da 0x1ea43d882eb0df6 0x8e2f086450dae 0x116c012c18f0e5d) (w 0xb5449283750c1a 0x136429f86c0805f 0x56c11684070986 0xa1c1418281119a)) (q (w 0x156c28d8315005e 0x19c409d85e10c8a 0x1b44413402f85aa 0xbc3fd8bd311b6) (w 0x7c00081290046 0x194c01e80210016 0xc8447d86b30bc2 0x8600680190006)))))) (q (q (q (q (q (w 0x233413d811b0311 0x2f445784071776 0x7c2f086450042 0xf400180010016) (w 0xc003800d0032 0x1cec0218790800f 0x1e24005871b0f2a 0x4a43c9400d800a)) (q (w 0x88410386d5001a 0x143c4871b058e 0x602006c0070016 0xdb42bc832504be) (w 0x9439640198002 0xdd4306845b0e52 0x18a00fc2d5124a 0xa2010c72d062a))) (q (q (w 0x641418407017a 0x29c57080b6804b 0x146c14382a7003e 0xdd4306855b0002) (w 0xf416a86710276 0x8b40cb83b4805f 0x8405e82c70502 0x101c0ad80a70052)) (q (w 0xc8c2d78019004a 0x2c013803d005e 0x860068003000e 0x2f409480390045) (w 0x84203843b0052 0x1c0068027007a 0x8a012c0030016 0x4a414382a7003e)))) (q (q (q (w 0x146c09d80250032 0x19c4010855b0002 0x34013803d05aa 0x1e001800b000e) (w 0x1c6c16382471495 0x40028789005a 0x3640bd8132801b 0x2c003800d0002)) (q (w 0xafc00040198006 0x7c0078018803f 0x2c003800d0002 0xaa001c0090006) (w 0x2acc01e80bd01a6 0x1e3400880170036 0x1f52003c003000a 0x66c00e838d0176))) (q (q (w 0x1f4418a87c1027e 0x5c00d8ab3007a 0x1e343e280110002 0x1c18180050006) (w 0x1e3400d80110f8a 0x4a003c0050006 0x1f540d8811f024a 0x1344207801517ca)) (q (w 0x279c115803f0fc2 0x1f14559803d000e 0xbec00882f30002 0x1e3400d801705da) (w 0x1e00187a5000a 0xe7419a83d1047d 0x1a403688c5075e 0x2241c183890102))))) (q (q (q (w 0x1f043ea834d0812 0x1d14000819b003a 0x12043d2813f0f96 0x1e34559803d062a) (w 0x226c1ba860d000a 0x1c2f0864505aa 0x1f4400b80110036 0x2f4181400b8006)) (q (w 0x1e34559803d0136 0x6c2f08645000a 0x2c3e880170022 0x2600480030f82) (w 0x141c23b820109dd 0x6c40b789130792 0x179c49287c10faa 0x133c0ad832305aa))) (w 0x1e9400380090456 0xbb400b801b0f1a 0x400182f30022 0xa))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h79 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4130 u109 109) u121 121),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1182,(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨Z363,(R (R Z1390 u95 95) u123 123),Z2435,Z3805⟩,⟨Z627,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨Z966,(R u39 Z2014 39),(R u126 (R u125 Z3209 125) 126),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4148 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,Z2247,Z3639⟩,⟨(R u65 Z440 65),Z1423,(R (R Z2539 u117 117) u121 121),Z3837⟩,⟨(R u80 (R u79 Z805 79) 80),Z1792,Z2875,Z3948⟩,⟨(R u82 Z1011 82),Z2054,Z3318,Z4048⟩⟩,⟨⟨(R Z190 u66 66),Z1259,Z2273,Z3719⟩,⟨Z516,Z1500,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),(R Z3986 u93 93)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2094,Z3441,(R Z4084 u109 109)⟩⟩,⟨⟨Z287,(R u82 Z1325 82),(R Z2354 u62 62),Z3762⟩,⟨(R u79 Z555 79),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2670,Z3909⟩,⟨Z926,(R u34 Z1917 34),Z3087,Z4009⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3538,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4135,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1191 32),Z2224,Z3602⟩,⟨(R Z379 u16 16),(R u32 Z1395 32),(R Z2458 u16 16),Z3810⟩,⟨(R Z640 u15 15),(R u98 Z1740 98),Z2756,Z3933⟩,⟨(R u18 Z972 18),(R u39 Z2018 39),(R u126 Z3220 126),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1233 u96 96),Z2255,Z3651⟩,⟨(R u65 Z447 65),Z1436,(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1798 u103 103),(R Z2883 u55 55),Z3953⟩,⟨Z1025,(R Z2059 u103 103),Z3333,(R (R Z4055 u93 93) u109 109)⟩⟩,⟨⟨(R u1 Z207 1),Z1288,(R Z2297 u61 61),Z3726⟩,⟨Z528,Z1506,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u82 Z902 82),Z1850,(R (R Z2938 u59 59) u61 61),Z3992⟩,⟨(R u18 Z1081 18),Z2117,Z3488,Z4088⟩⟩,⟨⟨(R u39 Z304 39),Z1337,(R u126 Z2369 126),Z3774⟩,⟨Z562,(R u34 (R u1 Z1668 1) 34),Z2679,(R Z3913 u117 117)⟩,⟨Z937,(R u98 Z1942 98),(R Z3094 u59 59),Z4013⟩,⟨Z1135,Z2172,Z3553,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4139,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1199 32),Z2230,Z3617⟩,⟨(R u1 Z414 1),Z1403,(R u80 Z2476 80),Z3823⟩,⟨Z671,(R u39 Z1751 39),(R u126 Z2793 126),(R Z3937 u121 121)⟩,⟨(R u18 Z985 18),Z2025,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4159 u117 117) u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1239,Z2261,Z3684⟩,⟨Z455,(R Z1446 u96 96),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u80 Z821 80),(R u34 Z1802 34),Z2901,Z3957⟩,⟨Z1038,Z2067,Z3341,(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1297 18),Z2329,Z3738⟩,⟨Z541,(R u126 Z1545 126),Z2647,Z3899⟩,⟨(R u82 Z909 82),(R u39 Z1868 39),(R Z2990 u62 62),(R Z3998 u109 109)⟩,⟨(R u18 Z1088 18),(R u34 Z2128 34),Z3495,Z4092⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z1363 u31 31) u59 59),(R u126 Z2375 126),Z3789⟩,⟨Z585,(R u98 (R u65 Z1694 65) 98),Z2690,Z3918⟩,⟨Z948,(R u39 Z1959 39),Z3113,Z4020⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3574,(R Z4121 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2236,Z3632⟩,⟨(R u1 Z421 1),(R u32 Z1411 32),Z2499,Z3831⟩,⟨(R u80 (R u79 Z752 79) 80),(R u39 Z1765 39),(R Z2802 u117 117),Z3943⟩,⟨(R u82 Z1000 82),Z2031,(R u63 Z3272 63),Z4044⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4165 u121 121),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,Z2267,Z3703⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),Z2604,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),(R (R Z2909 u119 119) u128 128),Z3982⟩,⟨Z1046,Z2077,Z3399,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),Z2336,Z3746⟩,⟨Z548,(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2655,Z3904⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),(R Z3015 u121 121),Z4005⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3517,Z4096⟩⟩,⟨⟨(R u79 Z334 79),Z1369,(R u63 (R u39 Z2390 39) 63),Z3795⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),Z2699,Z3923⟩,⟨Z961,(R (R u39 Z1983 39) u55 55),(R (R Z3120 u123 123) u128 128),Z4025⟩,⟨(R (R Z1177 u95 95) u119 119),Z2198,Z3579,(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4131 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1184 32),(R (R Z2221 u111 111) u123 123),Z3594⟩,⟨Z369,(R (R Z1392 u95 95) u123 123),Z2446,Z3806⟩,⟨Z628,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),(R Z3930 u109 109)⟩,⟨Z967,(R u39 Z2015 39),(R u126 (R u125 Z3210 125) 126),Z4030⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4149,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,Z2250,Z3641⟩,⟨(R u65 Z441 65),Z1424,Z2541,Z3840⟩,⟨(R u80 (R u79 Z807 79) 80),(R Z1793 u103 103),Z2878,Z3950⟩,⟨(R u82 Z1012 82),Z2055,Z3325,(R Z4051 u93 93)⟩⟩,⟨⟨Z194,Z1264,Z2275,Z3721⟩,⟨Z520,(R u32 Z1501 32),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z3989⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z2111 u109 109) u121 121),Z3451,Z4085⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1328 82),(R Z2355 u62 62),Z3763⟩,⟨(R u79 Z556 79),Z1659,Z2671,Z3910⟩,⟨Z934,(R u34 Z1918 34),Z3091,Z4010⟩,⟨Z1126,(R u98 Z2157 98),Z3540,(R Z4114 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4136 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,Z2227,Z3613⟩,⟨(R u80 Z388 80),(R u32 Z1399 32),(R Z2459 u16 16),Z3813⟩,⟨(R u79 Z645 79),(R u98 Z1742 98),Z2757,Z3934⟩,⟨(R u18 Z974 18),(R u39 Z2019 39),(R u126 Z3222 126),Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4155 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1234 u96 96),Z2256,Z3680⟩,⟨(R u65 Z449 65),Z1440,(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u80 Z814 80),Z1799,(R Z2884 u55 55),Z3954⟩,⟨Z1027,(R Z2060 u103 103),Z3335,(R Z4056 u93 93)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),(R Z2299 u61 61),Z3733⟩,⟨Z532,(R u32 Z1512 32),(R Z2644 u123 123),Z3895⟩,⟨(R u82 Z903 82),(R u39 Z1854 39),Z2965,Z3995⟩,⟨(R u18 Z1082 18),(R u34 Z2119 34),Z3489,Z4089⟩⟩,⟨⟨Z306,Z1341,Z2370,Z3784⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),Z2680,Z3914⟩,⟨Z938,(R u98 Z1943 98),(R Z3096 u59 59),Z4014⟩,⟨(R (R Z1151 u31 31) u55 55),Z2174,Z3555,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4141,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1200 32),Z2232,Z3618⟩,⟨(R u1 Z415 1),Z1404,(R u80 Z2479 80),Z3826⟩,⟨(R Z694 u16 16),(R u39 Z1752 39),(R u126 Z2794 126),Z3938⟩,⟨(R u82 Z997 82),Z2026,(R u63 Z3269 63),Z4041⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4160 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,Z2262,Z3686⟩,⟨(R Z483 u2 2),Z1452,(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1810 34),Z2904,(R Z3958 u121 121)⟩,⟨Z1039,Z2070,Z3357,(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1299 18),Z2330,Z3739⟩,⟨(R u79 Z544 79),(R u126 Z1546 126),Z2652,Z3900⟩,⟨(R u82 Z910 82),Z1872,(R Z2991 u62 62),Z3999⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),Z3496,(R Z4093 u117 117)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1364 u31 31) u59 59),(R Z2377 u109 109),Z3791⟩,⟨(R u80 Z592 80),(R u98 (R u65 Z1695 65) 98),Z2691,Z3920⟩,⟨Z950,(R u39 Z1965 39),Z3117,Z4021⟩,⟨Z1156,(R Z2193 u59 59),Z3575,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1214,Z2240,Z3633⟩,⟨(R u1 Z423 1),(R u32 Z1412 32),Z2511,Z3832⟩,⟨(R u80 (R u79 Z755 79) 80),Z1766,Z2859,Z3944⟩,⟨(R u82 Z1007 82),Z2051,(R u63 (R u32 Z3273 32) 63),(R Z4045 u117 117)⟩⟩,⟨⟨(R Z165 u2 2),Z1251,Z2268,Z3704⟩,⟨(R Z511 u66 66),(R (R Z1470 u31 31) u61 61),Z2610,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128),Z3983⟩,⟨Z1048,Z2080,Z3417,Z4081⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),Z2338,Z3756⟩,⟨(R u79 Z550 79),(R u32 (R Z1628 u31 31) 32),Z2656,Z3905⟩,⟨Z917,(R u34 Z1910 34),Z3071,Z4006⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3521,(R Z4097 u121 121)⟩⟩,⟨⟨(R u79 Z340 79),Z1375,(R u63 Z2394 63),Z3799⟩,⟨Z618,(R u98 Z1730 98),Z2707,(R Z3924 u93 93)⟩,⟨Z962,(R (R u39 Z1984 39) u55 55),(R (R Z3122 u123 123) u128 128),Z4026⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3582,(R Z4127 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4133,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z1187 32),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨(R Z377 u16 16),(R (R Z1393 u95 95) u123 123),Z2449,Z3808⟩,⟨Z637,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨Z970,(R u39 Z2016 39),(R u126 (R u125 Z3211 125) 126),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4150,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1229 u96 96),Z2252,Z3642⟩,⟨(R u65 Z443 65),Z1429,(R u34 (R u18 Z2551 18) 34),Z3842⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1794 u103 103),(R Z2880 u55 55),(R Z3951 u109 109)⟩,⟨Z1021,Z2056,Z3327,(R Z4052 u93 93)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1286 u93 93) u121 121),Z2281,Z3722⟩,⟨Z521,(R u32 Z1502 32),Z2630,Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3990⟩,⟨Z1076,(R (R Z2115 u109 109) u121 121),Z3456,Z4086⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1329 82),(R u126 Z2367 126),Z3764⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1663 1) 34),Z2673,Z3911⟩,⟨Z935,(R u34 Z1922 34),(R Z3092 u59 59),(R Z4011 u121 121)⟩,⟨Z1129,Z2166,Z3542,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1196 32),Z2228,Z3614⟩,⟨(R u80 Z399 80),(R u32 Z1400 32),(R Z2460 u16 16),Z3816⟩,⟨(R u79 Z646 79),(R u98 (R Z1745 u66 66) 98),(R Z2778 u62 62),(R Z3935 u117 117)⟩,⟨(R u18 Z981 18),(R u39 Z2020 39),(R (R u126 Z3229 126) u128 128),Z4037⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,Z2257,Z3682⟩,⟨(R u65 Z450 65),(R Z1441 u96 96),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R u80 Z816 80),(R u34 Z1800 34),Z2897,Z3955⟩,⟨Z1032,Z2064,Z3337,(R Z4057 u93 93)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),(R Z2300 u61 61),Z3735⟩,⟨(R Z533 u15 15),(R u32 Z1514 32),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R u82 Z906 82),(R u39 Z1866 39),Z2968,Z3996⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3491,Z4090⟩⟩,⟨⟨(R u39 Z307 39),Z1343,(R u126 Z2371 126),Z3786⟩,⟨Z575,(R u98 (R u65 Z1689 65) 98),Z2681,(R Z3915 u121 121)⟩,⟨Z940,(R u98 Z1948 98),Z3111,Z4017⟩,⟨(R (R Z1153 u31 31) u55 55),Z2179,Z3561,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1202 32),Z2233,Z3619⟩,⟨(R u1 Z417 1),(R u32 Z1406 32),(R (R Z2482 u111 111) u128 128),Z3829⟩,⟨(R Z695 u16 16),(R u39 Z1763 39),Z2795,Z3941⟩,⟨(R u82 Z998 82),Z2028,(R u63 Z3270 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4162 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1245,Z2265,Z3688⟩,⟨Z497,Z1455,Z2594,Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨Z1043,Z2074,Z3390,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1302 18),Z2331,Z3741⟩,⟨(R u79 Z545 79),(R (R Z1547 u93 93) u96 96),Z2653,Z3901⟩,⟨(R u82 Z912 82),(R (R (R Z1904 u103 103) u109 109) u117 117),(R u126 Z3003 126),Z4000⟩,⟨(R u18 Z1094 18),(R u34 Z2132 34),Z3498,(R Z4094 u117 117)⟩⟩,⟨⟨Z329,(R (R Z1366 u31 31) u59 59),(R u63 Z2385 63),Z3792⟩,⟨(R u80 Z597 80),(R u34 Z1715 34),Z2696,Z3921⟩,⟨Z952,(R (R u39 Z1979 39) u55 55),(R (R Z3118 u123 123) u128 128),Z4023⟩,⟨Z1161,(R Z2195 u59 59),Z3577,(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4146,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1215,Z2241,Z3635⟩,⟨(R u1 Z424 1),(R u32 Z1413 32),Z2512,Z3833⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1770,Z2871,(R Z3945 u93 93)⟩,⟨(R u82 Z1009 82),Z2052,(R u63 (R u32 Z3274 32) 63),Z4046⟩⟩,⟨⟨Z173,Z1254,Z2269,Z3716⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R Z2911 u128 128),Z3984⟩,⟨Z1052,Z2083,Z3422,Z4082⟩⟩,⟨⟨Z249,(R u82 Z1319 82),Z2342,Z3758⟩,⟨(R u79 Z551 79),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2664,Z3907⟩,⟨Z922,(R u34 Z1911 34),Z3085,(R Z4007 u117 117)⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3524,(R Z4098 u121 121)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1388 u95 95),(R u63 (R u39 Z2396 39) 63),Z3800⟩,⟨Z624,(R u98 Z1731 98),Z2710,Z3926⟩,⟨Z963,Z2011,(R Z3123 u128 128),Z4027⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3587,(R (R Z4128 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4134,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1190 32),Z2223,Z3596⟩,⟨(R Z378 u16 16),Z1394,Z2456,Z3809⟩,⟨Z638,(R u98 Z1739 98),Z2753,Z3932⟩,⟨(R u18 Z971 18),(R u39 Z2017 39),(R u126 (R u125 Z3212 125) 126),Z4032⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4153 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1232 u96 96),Z2254,Z3644⟩,⟨(R u65 Z446 65),Z1430,(R u34 (R u18 Z2557 18) 34),Z3845⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z1795 u103 103),(R Z2881 u55 55),Z3952⟩,⟨Z1023,Z2057,Z3328,(R Z4054 u93 93)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1287 u93 93) u121 121),Z2283,Z3724⟩,⟨Z522,(R u32 Z1503 32),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R Z2937 u61 61),Z3991⟩,⟨(R u18 Z1077 18),(R (R Z2116 u109 109) u121 121),Z3458,Z4087⟩⟩,⟨⟨Z300,(R u82 Z1331 82),Z2368,Z3765⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),Z2678,Z3912⟩,⟨Z936,(R u34 Z1923 34),(R Z3093 u59 59),(R Z4012 u121 121)⟩,⟨Z1130,Z2170,Z3543,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4138 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1197 32),Z2229,Z3616⟩,⟨Z406,(R u32 Z1401 32),(R u80 Z2474 80),Z3817⟩,⟨(R (R Z669 u93 93) u109 109),Z1746,(R Z2779 u62 62),Z3936⟩,⟨(R u18 Z983 18),(R u39 Z2021 39),(R u63 Z3235 63),Z4039⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4158 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,Z2259,Z3683⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u80 Z818 80),(R u34 Z1801 34),Z2898,(R Z3956 u117 117)⟩,⟨Z1037,Z2065,Z3339,(R Z4058 u93 93)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1296 18),(R Z2302 u61 61),Z3737⟩,⟨(R Z534 u15 15),(R Z1525 u62 62),(R (R Z2646 u119 119) u123 123),Z3898⟩,⟨(R u82 Z907 82),(R u39 Z1867 39),Z2969,(R Z3997 u109 109)⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3493,Z4091⟩⟩,⟨⟨(R u39 Z310 39),Z1349,(R u126 Z2374 126),Z3787⟩,⟨Z581,(R u98 (R u65 Z1692 65) 98),Z2682,Z3916⟩,⟨Z941,Z1955,Z3112,(R Z4018 u93 93)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2185,Z3572,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4143 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1211,Z2235,Z3620⟩,⟨(R u1 Z420 1),(R u32 Z1407 32),Z2488,Z3830⟩,⟨Z722,(R u39 Z1764 39),(R u126 Z2799 126),Z3942⟩,⟨(R u82 Z999 82),Z2029,(R u63 (R u32 Z3271 32) 63),Z4043⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,Z2266,Z3697⟩,⟨(R Z506 u66 66),Z1464,Z2598,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),Z3981⟩,⟨Z1044,Z2076,Z3397,(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),Z2333,Z3745⟩,⟨Z546,(R u32 Z1617 32),Z2654,(R Z3902 u93 93)⟩,⟨(R u82 Z914 82),Z1905,(R u126 Z3004 126),Z4002⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3500,Z4095⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1367 u31 31) u59 59),(R u63 Z2388 63),Z3794⟩,⟨(R u80 Z610 80),(R u34 Z1716 34),Z2697,Z3922⟩,⟨Z960,(R (R u39 Z1982 39) u55 55),(R (R Z3119 u123 123) u128 128),(R Z4024 u109 109)⟩,⟨Z1167,(R Z2196 u59 59),Z3578,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4147 u121 121),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,Z2242,Z3637⟩,⟨(R u1 Z426 1),Z1418,Z2513,Z3835⟩,⟨(R u80 (R u79 Z804 79) 80),Z1780,Z2872,Z3947⟩,⟨(R u82 Z1010 82),Z2053,Z3317,(R Z4047 u121 121)⟩⟩,⟨⟨(R Z188 u66 66),Z1256,Z2271,Z3718⟩,⟨Z515,(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2920,(R Z3985 u93 93)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2086,Z3428,(R Z4083 u109 109)⟩⟩,⟨⟨Z262,(R u82 Z1323 82),Z2344,Z3760⟩,⟨Z554,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2665,(R Z3908 u109 109)⟩,⟨Z924,(R u34 Z1916 34),Z3086,(R Z4008 u117 117)⟩,⟨(R u82 Z1115 82),(R u98 Z2152 98),Z3536,Z4099⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z1389 u95 95) u123 123),(R u63 (R u39 Z2399 39) 63),Z3803⟩,⟨Z625,(R u98 Z1732 98),(R (R Z2721 u55 55) u61 61),Z3927⟩,⟨Z964,(R u39 Z2013 39),(R u126 (R u125 Z3208 125) 126),Z4028⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3589,(R Z4129 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
