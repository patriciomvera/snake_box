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
private def s1872408 : Store4 := (node (node (node (node (node (lf 548871) (lf 101717107875993) (lf 1657386792527724592) (lf 16241770610)) (node (lf 1204243) (lf 6107537483) (lf 3326211) (lf 128657491050586)) (node (lf 10403111055) (lf 1540279456911474710) (lf 3359079) (lf 10403111055)) (node (lf 7315234829) (lf 106993846205060452603936802) (lf 12215058456) (lf 7315234829))) (node (node (lf 4764852231) (lf 8389107741) (lf 66528306159669) (lf 16912924796)) (node (lf 47830433718291) (lf 183623811153934) (lf 3178789) (lf 16108003440)) (node (lf 1466531) (lf 66526963769369) (lf 3408241) (lf 1466531)) (node (lf 1450033) (lf 1612345848116297766) (lf 10469531676) (lf 1450033))) (node (node (lf 5033287691) (lf 1859779) (lf 1693419988130136120) (lf 14630469699)) (node (lf 48929945346069) (lf 1008921229187940496) (lf 3522881) (lf 138554572243056)) (node (lf 100617059360903) (lf 1810525) (lf 3424633) (lf 100617059360903)) (node (lf 133602945179827) (lf 108807751488355205353373736) (lf 1491107) (lf 133602945179827))) (node (node (lf 1140973575) (lf 6912794631) (lf 1925307) (lf 16644595832)) (node (lf 102814874558603) (lf 8929188018558074372242) (lf 3539287) (lf 102814874558603)) (node (lf 15637881001) (lf 139103322218701) (lf 12214992912) (lf 15637881001)) (node (lf 16443220149) (lf 1941613) (lf 16241279011) (lf 16443220149)))) (node (node (node (lf 1138823) (lf 833265998702641304) (lf 132506990739632) (lf 1491011)) (node (lf 12013723795) (lf 7181262859) (lf 3547567) (lf 138553095848026)) (node (lf 1843357) (lf 119311441649815) (lf 3506535) (lf 1843357)) (node (lf 15906218155) (lf 8929278099347788546210) (lf 117657945423896) (lf 15906218155))) (node (node (lf 13355835527) (lf 103916399599773) (lf 68727329169461) (lf 14631256154)) (node (lf 12282175639) (lf 6510223437) (lf 3211559) (lf 16913309820)) (node (lf 1482915) (lf 123709622509721) (lf 3506545) (lf 1482915)) (node (lf 97318524526737) (lf 127558852821190) (lf 123155772080156) (lf 97318524526737))) (node (node (lf 10403045515) (lf 1745091) (lf 136905574121688) (lf 827459)) (node (lf 119309428007061) (lf 63227623530515) (lf 3342661) (lf 119309428007061)) (node (lf 8486285992611741450374) (lf 53332555816989) (lf 3375485) (lf 8486285992611741450374)) (node (lf 8929061900174174208146) (lf 136905372803273) (lf 1597603) (lf 8929061900174174208146))) (node (node (lf 9731956871) (lf 1035937878814244998) (lf 1711436585663037532) (lf 14362124374)) (node (lf 14698111115) (lf 7852433429) (lf 3473755) (lf 14698111115)) (node (lf 96218878664843) (lf 1843297) (lf 117657408552976) (lf 96218878664843)) (node (lf 100617327796375) (lf 68727060930637) (lf 1491118) (lf 100617327796375)))) (node (node (node (lf 1204363) (lf 12685107379) (lf 1666395641519816786) (lf 15033876576)) (node (lf 14161436819) (lf 1053954476615417994) (lf 3522833) (lf 131956428636256)) (node (lf 123155772539024) (lf 118211594469526) (lf 3359083) (lf 123155772539024)) (node (lf 97318524510375) (lf 893029) (lf 128653061865496) (lf 97318524510375))) (node (node (lf 13745036271623) (lf 1597507) (lf 139104933028021) (lf 15436562534)) (node (lf 12282159251) (lf 7583965257) (lf 3162419) (lf 136354877866086)) (node (lf 1482925) (lf 8265118743802991411352) (lf 3424627) (lf 1482925)) (node (lf 132503030849681) (lf 1908841) (lf 128653330300956) (lf 132503030849681))) (node (node (lf 13624369291) (lf 1745101) (lf 2072819) (lf 15436636262)) (node (lf 50029725442067) (lf 63228026183699) (lf 3457359) (lf 50029725442067)) (node (lf 7046897705) (lf 51133398229021) (lf 3473789) (lf 7046897705)) (node (lf 7852171285) (lf 9150666052578913616040) (lf 14631067738) (lf 7852171285))) (node (node (lf 783705509597364358) (lf 15638012103) (lf 16980549853) (lf 131955757547606)) (node (lf 10478164998020038606868) (lf 14295916693) (lf 3375457) (lf 10478164998020038606868)) (node (lf 129205167055019) (lf 193520556769360) (lf 128652524994576) (lf 129205167055019)) (node (lf 100617260679318) (lf 132507057873101) (lf 14362722390) (lf 100617260679318)))) (node (node (node (lf 1597587) (lf 12550824091) (lf 16309313715) (lf 15704965226)) (node (lf 46731190542357) (lf 15906480331) (lf 3277083) (lf 15435874405)) (node (lf 417827) (lf 66526963769431) (lf 3539307) (lf 417827)) (node (lf 96768768688294) (lf 1941733) (lf 10940022812) (lf 96768768688294))) (node (node (lf 900812294652502150) (lf 811075) (lf 9298276040562678857908) (lf 16644522104)) (node (lf 14429642887) (lf 7583965201) (lf 3350935) (lf 136355146301546)) (node (lf 1324080283297005574) (lf 1558296054712647706) (lf 3309941) (lf 1324080283297005574)) (node (lf 1466419) (lf 66527500755017) (lf 138548935098396) (lf 1466419))) (node (node (lf 95117487743115) (lf 5839069255) (lf 1990891) (lf 16107724912)) (node (lf 10537361547) (lf 133605092909203) (lf 3408215) (lf 10537361547)) (node (lf 15637749927) (lf 123709890977997) (lf 83572547584016) (lf 15637749927)) (node (lf 16443154611) (lf 1630362445917470762) (lf 15436374118) (lf 16443154611))) (node (node (lf 9731956877) (lf 14027399305) (lf 3195139) (lf 123159932829786)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 3490145) (lf 8117414155484147122316)) (node (lf 8633913990596238000266) (lf 15101272273) (lf 138548129792016) (lf 8633913990596238000266)) (node (lf 8120639513) (lf 132507057627309) (lf 1876142) (lf 8120639513))))) (node (node (node (node (lf 548875) (lf 136901614297257) (lf 1657386792259289136) (lf 16644423800)) (node (lf 5570256915) (lf 7181279307) (lf 3350935) (lf 131956025983066)) (node (lf 10335993998) (lf 1540279456911376406) (lf 3408231) (lf 10335993998)) (node (lf 11879686315) (lf 133606435250403) (lf 12483493912) (lf 11879686315))) (node (node (lf 13355786375) (lf 68723570810909) (lf 68727329415253) (lf 1523779)) (node (lf 47830433718279) (lf 183623811121166) (lf 3195173) (lf 16241279077)) (node (lf 1859747) (lf 123709622509781) (lf 3441009) (lf 1859747)) (node (lf 3288702993) (lf 1612345848116068390) (lf 13087506460) (lf 3288702993))) (node (node (lf 2885902347) (lf 598083) (lf 1693419987324829752) (lf 14631329882)) (node (lf 10330573028832560988180) (lf 1080978823225868432) (lf 3547567) (lf 136355683172466)) (node (lf 127005875364007) (lf 53332555817045) (lf 3449251) (lf 127005875364007)) (node (lf 102816619585683) (lf 136905372803303) (lf 1523747) (lf 102816619585683))) (node (node (lf 1215980696489771014) (lf 127008023060679) (lf 1794235) (lf 16913031292)) (node (lf 12550627475) (lf 8929206032956583854226) (lf 3359067) (lf 12550627475)) (node (lf 1400875) (lf 9298167940976811344028) (lf 12483428368) (lf 1400875)) (node (lf 101717107957927) (lf 68727060930667) (lf 16241680498) (lf 101717107957927)))) (node (node (node (lf 1204359) (lf 1116994424628740248) (lf 132506990543024) (lf 1597622)) (node (lf 14161207443) (lf 120410282221707) (lf 3383707) (lf 15369764960)) (node (lf 1253521) (lf 118761685926086) (lf 3539303) (lf 1253521)) (node (lf 12685025453) (lf 1876069) (lf 119856968712216) (lf 12685025453))) (node (node (lf 11208417415) (lf 1135011022027194524) (lf 112434528969722038816768052) (lf 15033909344)) (node (lf 14429659287) (lf 7583965261) (lf 3326247) (lf 128658296356966)) (node (lf 1417385) (lf 136903762043033) (lf 3539313) (lf 1417385)) (node (lf 132503030849709) (lf 127558852821158) (lf 10469810204) (lf 132503030849709))) (node (node (lf 11476787339) (lf 1679561) (lf 136905574121656) (lf 1876035)) (node (lf 14564139161) (lf 63228026216531) (lf 3359055) (lf 14564139161)) (node (lf 8486322021408760414342) (lf 68725718605909) (lf 3391869) (lf 8486322021408760414342)) (node (lf 1482805) (lf 136905372803241) (lf 14362001443) (lf 1482805))) (node (node (lf 11745239183) (lf 7047094345) (lf 1711436585663037500) (lf 15369683030)) (node (lf 14698373275) (lf 14564368595) (lf 3490139) (lf 14698373275)) (node (lf 129204361732267) (lf 1585320401323098192) (lf 119856431841296) (lf 129204361732267)) (node (lf 101167352135846) (lf 68727060930605) (lf 1523886) (lf 101167352135846)))) (node (node (node (lf 1335435) (lf 12685107355) (lf 1666395641519816754) (lf 1491045)) (node (lf 7748434236364146507923) (lf 1053962173196812426) (lf 3277079) (lf 133055940280416)) (node (lf 1335331) (lf 1777753) (lf 3391851) (lf 1335331)) (node (lf 97318524477583) (lf 958565) (lf 133051108442136) (lf 97318524477583))) (node (node (lf 22541666230281) (lf 581699) (lf 136905641074869) (lf 15704997994)) (node (lf 14429642899) (lf 5436416017) (lf 3195187) (lf 138553901154406)) (node (lf 1876141) (lf 9150593986187708924056) (lf 3473779) (lf 1876141)) (node (lf 1080961229026328720) (lf 66528037642343) (lf 131951865233436) (lf 1080961229026328720))) (node (node (lf 7453250302387237781643) (lf 1876173) (lf 2072811) (lf 15704342595)) (node (lf 50029725442059) (lf 118211795902611) (lf 3490127) (lf 50029725442059)) (node (lf 11879653543) (lf 68725718605853) (lf 3506557) (lf 11879653543)) (node (lf 12416622771) (lf 1925227) (lf 15033720928) (lf 12416622771))) (node (node (lf 1187857) (lf 13490512009) (lf 1139544861982818492) (lf 133055269191766)) (node (lf 10478164998020038606860) (lf 14832836821) (lf 3408225) (lf 10478164998020038606860)) (node (lf 129204361715851) (lf 1585320401323098192) (lf 131951059927056) (lf 129204361715851)) (node (lf 1515577) (lf 132507057873069) (lf 14631157850) (lf 1515577)))) (node (node (node (lf 873787397950750854) (lf 12550758555) (lf 1099011914909499570) (lf 16107618416)) (node (lf 954862087519248530) (lf 15906513101) (lf 3326235) (lf 15436914790)) (node (lf 811043) (lf 53332287348761) (lf 3309933) (lf 811043)) (node (lf 96768768688270) (lf 2007269) (lf 11678220316) (lf 96768768688270))) (node (node (lf 1138699) (lf 1630403) (lf 2039929) (lf 16912957564)) (node (lf 14429905047) (lf 62128917192721) (lf 3408193) (lf 138554169589866)) (node (lf 100617059377319) (lf 1558296054712582170) (lf 3252619) (lf 100617059377319)) (node (lf 1378130076700524562) (lf 66527500754985) (lf 1425443) (lf 1378130076700524562))) (node (node (lf 95118293049483) (lf 6912811079) (lf 1990875) (lf 16241279043)) (node (lf 12550643867) (lf 133605361344659) (lf 3424599) (lf 12550643867)) (node (lf 12416589993) (lf 139103322218715) (lf 9663963152) (lf 12416589993)) (node (lf 12685090997) (lf 1630361895557480490) (lf 15704342563) (lf 12685090997))) (node (node (lf 14026940559) (lf 15638143177) (lf 3227907) (lf 14630559834)) (node (lf 1269911) (lf 16443416725) (lf 3514795) (lf 1269911)) (node (lf 1417261) (lf 123709823844560) (lf 85772107743256) (lf 1417261)) (node (lf 11511308765289616048152) (lf 9298226494919463764140) (lf 15436464230) (lf 11511308765289616048152))))) (node (node (node (node (lf 548883) (lf 136901614297241) (lf 132506789224625) (lf 16912859260)) (node (lf 12013707411) (lf 7181393995) (lf 3449251) (lf 133055537627226)) (node (lf 1286297) (lf 1540278906820018198) (lf 3424615) (lf 1286297)) (node (lf 12684992683) (lf 8634112179769926238370) (lf 10201096216) (lf 12684992683))) (node (node (lf 10134610055) (lf 68723570745373) (lf 68727329415221) (lf 1597626)) (node (lf 1252013892092182534) (lf 183623408467982) (lf 3309861) (lf 16242221170)) (node (lf 10773348927599370633250) (lf 123709622509769) (lf 3457393) (lf 10773348927599370633250)) (node (lf 3288670225) (lf 1612345298024710182) (lf 117658213859356) (lf 3288670225))) (node (node (lf 9597722763) (lf 11953940565911115726914) (lf 136905641238713) (lf 15033172035)) (node (lf 10330573028832560988168) (lf 1728595) (lf 3178821) (lf 138554706460786)) (node (lf 127005338427527) (lf 53332555817037) (lf 3187075) (lf 127005338427527)) (node (lf 133603213631667) (lf 132506789404873) (lf 1523875) (lf 133603213631667))) (node (node (lf 9731956875) (lf 127008023044231) (lf 1135040162709586106) (lf 119861129461846)) (node (lf 14698111123) (lf 1744981) (lf 3391835) (lf 14698111123)) (node (lf 1342096881098178570) (lf 9298167940976811278492) (lf 9664225296) (lf 1342096881098178570)) (node (lf 101717107957911) (lf 68726792478797) (lf 16644333688) (lf 101717107957911)))) (node (node (node (lf 1335431) (lf 1116994424628641944) (lf 132506722107568) (lf 14362787926)) (node (lf 12013756563) (lf 1053962173263995074) (lf 3211535) (lf 126458870415456)) (node (lf 1843353) (lf 118761685926038) (lf 3309929) (lf 1843353)) (node (lf 15906250925) (lf 827491) (lf 123155503644696) (lf 15906250925))) (node (node (lf 13355901063) (lf 499769) (lf 136905641320629) (lf 1523813)) (node (lf 100615582834823) (lf 5436448785) (lf 3162411) (lf 131956831289446)) (node (lf 1482921) (lf 136904298930389) (lf 3359091) (lf 1482921)) (node (lf 97318524493969) (lf 127558852591782) (lf 15369207836) (lf 97318524493969))) (node (node (lf 13624270987) (lf 1745097) (lf 136905573990584) (lf 1876163)) (node (lf 7969822186296669536392) (lf 50033618214931) (lf 3408207) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 51133398294557) (lf 3416479) (lf 3825541159)) (node (lf 7852171315) (lf 8855486620552901755048) (lf 14362632278) (lf 7852171315))) (node (node (lf 11745222795) (lf 14027399367) (lf 1711436585662906428) (lf 126458199326806)) (node (lf 8043618171440365453450) (lf 14832804051) (lf 3539291) (lf 8043618171440365453450)) (node (lf 102815948431499) (lf 193520556802136) (lf 15369109520) (lf 102815948431499)) (node (lf 101167352135830) (lf 110016382146554406048989228) (lf 1425475) (lf 101167352135830)))) (node (node (node (lf 1597579) (lf 102816351084699) (lf 1666395641519685682) (lf 1876150)) (node (lf 15944596496403) (lf 7315496973) (lf 3522841) (lf 136354475212896)) (node (lf 319523) (lf 48934106603545) (lf 3457387) (lf 319523)) (node (lf 96218744414351) (lf 1876195) (lf 136349643374616) (lf 96218744414351))) (node (node (lf 40133852274697) (lf 614467) (lf 9150688575524852891828) (lf 16107651184)) (node (lf 118209782145171) (lf 7584096337) (lf 3277107) (lf 131957099724906)) (node (lf 1026919682631073954) (lf 1794139) (lf 3506547) (lf 1026919682631073954)) (node (lf 1080961229026295952) (lf 62129454243913) (lf 133051376877596) (lf 1080961229026295952))) (node (node (lf 15944059559947) (lf 1026937276964864194) (lf 2072795) (lf 15705071722)) (node (lf 1270030489893355530) (lf 133605361377491) (lf 3539279) (lf 1270030489893355530)) (node (lf 12416524455) (lf 68725987057693) (lf 3539325) (lf 12416524455)) (node (lf 12685058227) (lf 59930565173323) (lf 1876003) (lf 12685058227))) (node (node (lf 10035389090457605750796) (lf 14564335817) (lf 3162371) (lf 136353804124246)) (node (lf 14832345243) (lf 16443449557) (lf 3440993) (lf 14832345243)) (node (lf 129205167022219) (lf 15101305049) (lf 133050571571216) (lf 129205167022219)) (node (lf 3825639449) (lf 139104127639725) (lf 15033811040) (lf 3825639449)))) (node (node (node (lf 1105927) (lf 846779546229620890) (lf 2007157) (lf 16241836146)) (node (lf 954862087519273109) (lf 8707854109071898132620) (lf 3490077) (lf 15704342629)) (node (lf 1368227) (lf 48934106505241) (lf 3285391) (lf 1368227)) (node (lf 96768768655502) (lf 1892455) (lf 12215091228) (lf 96768768655502))) (node (node (lf 1812062219) (lf 1663171) (lf 1693419988130267224) (lf 14362001475)) (node (lf 118209782145159) (lf 132506252353741) (lf 3473729) (lf 133057014022256)) (node (lf 127005338443943) (lf 1558295504352788506) (lf 3375481) (lf 127005338443943)) (node (lf 102816619602099) (lf 66528037642313) (lf 1425571) (lf 102816619602099))) (node (node (lf 1171471) (lf 6912925767) (lf 1990843) (lf 16241942642)) (node (lf 14698127515) (lf 8929206034056162730178) (lf 3473751) (lf 14698127515)) (node (lf 15637815465) (lf 139103322218709) (lf 10939924496) (lf 15637815465)) (node (lf 12416622741) (lf 15772442795) (lf 15704809578) (lf 12416622741))) (node (node (lf 14027202705) (lf 15638012041) (lf 3260675) (lf 15369715802)) (node (lf 1269903) (lf 1761367) (lf 3539297) (lf 1269903)) (node (lf 4094009387) (lf 1859683) (lf 10939990040) (lf 4094009387)) (node (lf 101717107974297) (lf 62129722695761) (lf 15704899690) (lf 101717107974297))))) (node (node (node (node (lf 9518817198302440800262) (lf 136901614280857) (lf 132506990739664) (lf 1523894)) (node (lf 10403111059) (lf 6107521035) (lf 3482023) (lf 136354072559706)) (node (lf 1286289) (lf 119311441748119) (lf 3457383) (lf 1286289)) (node (lf 11611234445) (lf 8929260084949279064226) (lf 13087473688) (lf 11611234445))) (node (node (lf 11208351879) (lf 103916399665309) (lf 68727597867093) (lf 14362820694)) (node (lf 100615582834835) (lf 1712209) (lf 3326245) (lf 16644874360)) (node (lf 1384611) (lf 136904298930391) (lf 3482023) (lf 1384611)) (node (lf 7583703057) (lf 128108608413863) (lf 119857237147676) (lf 7583703057))) (node (node (lf 10403029131) (lf 1646787) (lf 136904835801273) (lf 15033983072)) (node (lf 12416393367) (lf 50033618231379) (lf 3293509) (lf 138555109113976)) (node (lf 127005875298439) (lf 68725987057755) (lf 3219847) (lf 127005875298439)) (node (lf 133602945163411) (lf 136904835915977) (lf 1597475) (lf 133602945163411))) (node (node (lf 96216999387275) (lf 963880284776317062) (lf 2072701) (lf 123159664394326)) (node (lf 12550627467) (lf 7852433491) (lf 3440987) (lf 12550627467)) (node (lf 102816082665643) (lf 9298154428528259072156) (lf 13087408144) (lf 102816082665643)) (node (lf 101717107859607) (lf 68726792478765) (lf 16912769148) (lf 101717107859607)))) (node (node (node (lf 1597575) (lf 1116994424494424216) (lf 1990771) (lf 14631223386)) (node (lf 14161240211) (lf 981896882577490058) (lf 3244303) (lf 128657893703776)) (node (lf 1843345) (lf 118761685827734) (lf 3342697) (lf 1843345)) (node (lf 15906349229) (lf 860261) (lf 126454038577176) (lf 15906349229))) (node (node (lf 13356032135) (lf 175925887434800) (lf 139104933028053) (lf 1876154)) (node (lf 118209782161559) (lf 6510223433) (lf 3309867) (lf 133056342933606)) (node (lf 1876137) (lf 136904298930377) (lf 3391859) (lf 1876137)) (node (lf 132503030849705) (lf 127008761233574) (lf 126454307012636) (lf 132503030849705))) (node (node (lf 11476885643) (lf 1876169) (lf 136904768684216) (lf 15435874371)) (node (lf 1269787) (lf 63227757748243) (lf 3440975) (lf 1269787)) (node (lf 7046766631) (lf 68725718605901) (lf 3441021) (lf 7046766631)) (node (lf 7852204085) (lf 9150634525732254580904) (lf 14630469667) (lf 7852204085))) (node (node (lf 11745222791) (lf 14564270279) (lf 1711436585126035516) (lf 128657222615126)) (node (lf 1286173) (lf 16443416787) (lf 3318163) (lf 1286173)) (node (lf 102816082649227) (lf 193520556802128) (lf 126453501706256) (lf 102816082649227)) (node (lf 101167352037526) (lf 139104396091627) (lf 1597614) (lf 101167352037526)))) (node (node (node (lf 1335443) (lf 12550824107) (lf 1666395090623021106) (lf 15436529766)) (node (lf 29139004497941) (lf 14027432139) (lf 3244315) (lf 138553498501216)) (node (lf 352291) (lf 53332287348809) (lf 3506539) (lf 352291)) (node (lf 792729753094504590) (lf 1908965) (lf 138548666662936) (lf 792729753094504590))) (node (node (lf 900812294115631238) (lf 680003) (lf 9298262528114529304756) (lf 16241868914)) (node (lf 12282159239) (lf 6510223377) (lf 3211577) (lf 133056611369066)) (node (lf 1368103) (lf 1558296054712647754) (lf 3539315) (lf 1368103)) (node (lf 1080961228892078224) (lf 62129454243881) (lf 136349911810076) (lf 1080961228892078224))) (node (node (lf 24740957921293) (lf 1630279) (lf 2072763) (lf 16107044931)) (node (lf 10537361555) (lf 120410953375891) (lf 3359063) (lf 10537361555)) (node (lf 11342766217) (lf 123709890978005) (lf 3383707) (lf 11342766217)) (node (lf 12148170901) (lf 1630362445917470794) (lf 15435874339) (lf 12148170901))) (node (node (lf 10035389090457605750792) (lf 15638077641) (lf 3187075) (lf 138552827412566)) (node (lf 12684861581) (lf 14564368533) (lf 3473761) (lf 12684861581)) (node (lf 8633859947400709554314) (lf 15101305041) (lf 136349106503696) (lf 8633859947400709554314)) (node (lf 3825541145) (lf 139104396091565) (lf 1425509) (lf 3825541145)))) (node (node (node (lf 1543626759) (lf 1548349) (lf 68727597867123) (lf 16644489336)) (node (lf 1237015) (lf 183623811153990) (lf 3522845) (lf 15705350250)) (node (lf 1400995) (lf 66526426882073) (lf 3375473) (lf 1400995)) (node (lf 96218677297294) (lf 1612345848116297798) (lf 12483526684) (lf 96218677297294))) (node (node (lf 2885804043) (lf 1728707) (lf 1693419988130267192) (lf 14362894422)) (node (lf 1253401) (lf 132506252353737) (lf 3506497) (lf 136355548954736)) (node (lf 127005875314855) (lf 990912328639266970) (lf 3408249) (lf 127005875314855)) (node (lf 100617462112403) (lf 66528037642281) (lf 1490979) (lf 100617462112403))) (node (node (lf 1140973579) (lf 5839052807) (lf 1925339) (lf 16643981379)) (node (lf 102814874558611) (lf 8043744303020015894674) (lf 3490135) (lf 102814874558611)) (node (lf 12416524425) (lf 123709890928797) (lf 11678122000) (lf 12416524425)) (node (lf 16443187381) (lf 1062978719843958954) (lf 16107462768) (lf 16443187381))) (node (node (lf 7674638247921714299016) (lf 1663051) (lf 3293443) (lf 126458467762266)) (node (lf 1237135) (lf 1540279456911474758) (lf 3342691) (lf 1237135)) (node (lf 7315234859) (lf 63229100089443) (lf 11678187544) (lf 7315234859)) (node (lf 136901614297269) (lf 1657386792527921232) (lf 16107552880) (lf 136901614297269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7a364c1a70abd 0x1402365c2330472 0x122426046cd8aae 0x13062a185408913) (w 0x1b3e2a085430a45 0x150c27a46d18806 0xdc436ac5410da7 0x10f236cc4410daf)) (q (w 0x121c28346db8766 0xf4236ec3a50a0f 0x155c28f46df82b2 0x1b8e0b8819e8dc3) (w 0x69c15d86d10db5 0xaec1b846d18766 0xd2408285a48dcb 0xc6419086650b12))) (q (q (w 0x12c2373c37106de 0x2ec08144b18a8a 0x10e60ef84388dd3 0xe8c1ff86e10a01) (w 0x9a2280c3e30766 0x50c1d546eb84da 0x152c2a684f28ddb 0x18fc2e6801a8ddf)) (q (w 0x1bce036801a8de3 0x1bd62f4860b0b82 0x179c33186f30c09 0x1bde24585488de7) (w 0x134237cc4fb09f1 0x13ec26944d18a4e 0x1bee2ab84e289a7 0x174400d46fd89e2)))) (q (q (q (w 0x198c00d45d18c86 0x191c00d45e78bce 0x171400d45d38ba6 0x120c26445c58c4a) (w 0x952323c4a7048a 0x136a331c36106ba 0x155c26b46ff8a86 0x182c2e0801a89af)) (q (w 0x1c0637f84ce8b83 0x13c2381c14303e1 0x15342a5470589ae 0xcae195844c8a97) (w 0x49425b85470945 0x19ac2e681348947 0x17362628244896f 0x120e0928483094d))) (q (q (w 0xc32253c0eb0205 0x4840f8466b85ae 0x38c2e84707823a 0x40a384c0eb01ce) (w 0x1c36073870b80da 0x1c3e11d823f0621 0x13c4388c5570995 0x139238ac2a30e27)) (q (w 0x1c5e26c84e58a9a 0x141c26e47198672 0x1c760a183ac8e37 0x19fa38fc143033d) (w 0x1812390c6af0596 0xeba391c59b0442 0x7ea392c23b0482 0x17bc00d41fb8946))))) (q (q (q (q (w 0x1c1c00d44a38b7a 0x1a3a383c70f0b7b 0x75c04d472786fe 0x52608e814883af) (w 0x102c2048277079d 0xe5c1cd844a8e53 0x1cb60e181ec8e57 0x121c292472f814e)) (q (w 0x17c418c8602890f 0x1a5c1a986788a4b 0x155c28845a98b52 0x834096820a8a23) (w 0x8362a185308417 0x1022298c5570a59 0xa6c1fd455787c2 0x4bc0b0840d0812))) (q (q (w 0x14b637b852c825f 0x153a37bc53d0885 0x12162a0846d090a 0x14fa1fdc39907f5) (w 0x151423a45418a96 0x49400384a10e63 0x1cd62a6852e8e67 0x14be297854d0a05)) (q (w 0x1a39bc417074a 0x148223ac47708ea 0x60c0bc44778a96 0x1ce604f81028a43) (w 0xe1e0918395070d 0xdce1b986d50885 0x100a265c6e10995 0x1452370c3b30576)))) (q (q (q (w 0x62c0cd473b8a4e 0x54c0cd4185830a 0x144e2a685128e7b 0xdca2a6c2ef05c1) (w 0x11021b9c2bb0766 0x3942e2473f883a 0x1d0e1f1846e8e83 0x2723a2c4d70a3d)) (q (w 0x1d1e04981dd05ee 0x14123a4c3e30801 0xd6412a45058a86 0xac01783108a87) (w 0x1d3609881b68e97 0x101c205815d079d 0xc8c19282548e9f 0xcbe1978254864b))) (q (q (w 0x10da3a8c12b041d 0x1d4e224844f03be 0x11022a1c3570a85 0x4ac0d94755863e) (w 0x57422741b3836a 0x67c0b481b702b6 0x5cc0cf41b5833a 0x7b40aa81488eaf)) (q (w 0x6a3adc1f10eb3 0x11ba2bec5870afa 0x1312245c48b0a92 0x131612280070e62) (w 0x26404a80350062 0x6a018c0c3018a 0xafc12a4035824e 0x30e0e281f08133)))))) (q (q (q (q (q (w 0x492062c3b10895 0xe541c241278c8e 0xe161378266857f 0xd8e1b1825106c9) (w 0x11321b2c4fb0a51 0x7b22c3c44902c2 0xa1c2624647837e 0x122c27147318502)) (q (w 0xf8c1eb448b866e 0x8c139803889c7 0x1c141b8402382be 0xb1c26240398606) (w 0xcb4197415f859a 0x26615e8098865f 0xcdc28a852709d1 0x149e142851587b6))) (q (q (w 0x1d7622f845905c5 0xecc19086d70885 0x1cf639e819e8daf 0x1d7e19c86fd06d9) (w 0x13ac20884fb0a69 0xd961b284f88ec3 0xa7a27cc2b506dd 0xdb23b1c3710e26)) (q (w 0xffa26dc4db0da6 0x132412246d3856a 0x137e27d84de8993 0xc323b2c2690615) (w 0x15fa3b3c30b005a 0x1d9c3b24769821a 0xbc01681ee8ecb 0x1dae084859a8ecf)))) (q (q (q (w 0xbfa3b6c6fd06dd 0xecc1cf476f84ba 0x1dce0ad81ee8ee3 0x1dd627a86ff0601) (w 0xeaa3bbc08b03d9 0xbc1334779827e 0xeba3bdc3a90756 0x112236fc3a90dbe)) (q (w 0xc9c3b2477d8786 0x5660ac83cc8ecb 0x2bc199477f889e 0x912199c30b0622) (w 0x2fc0524245898e 0x1e0636a843c898f 0xe7c1d2814f0781 0xa84389836e8f07))) (q (q (w 0x1c5638a83708f0b 0x17a2275c4fb09d5 0x1dc42ff47878176 0x3ac2f547718bf6) (w 0x1e2e12e829e8f13 0xe823c6c3c3080d 0x1c4081478f826e 0x1e4e12b82a28f23)) (q (w 0x75a1c3c241070d 0x48c15f41d7810a 0x72609081c8857f 0x10d216fc23f05bd) (w 0xe6c21b44358736 0xe260918388886f 0xb8a133c23b04cd 0x47c0bc42e3847e))))) (q (q (q (q (w 0x5de08f817682f3 0xb72147c23d051d 0x8fc17042dd847e 0x52e08e814a85c3) (w 0x10e2134c23b04d1 0x8f414844398736 0xa3611e828c8523 0xf3211ec23d0525)) (q (w 0xe5c1e84293872e 0xf3e1cb83ce879b 0x14821e8c23f0a99 0x8ec1c24521823e) (w 0x153611f875c870b 0x10aa1e0c38f0781 0x4640dd442b8726 0x45608a81388233))) (q (q (w 0x59209cc39107d9 0x46c1c04165822e 0x6ee03687568237 0x1cc21c0c23b0dd5) (w 0x8dc0af43ed846a 0x6d603681b482bf 0x1a23fc47f000d 0x11e400344818902)) (q (w 0x11ee23d800688f3 0x492003c47d000d 0x1294092447d8942 0x127627d849c824b) (w 0x1252248c4c30921 0x130c24f44958986 0x12862a284ac893f 0x11e2252c5470965)))) (q (q (q (w 0x14ec23d44798a8e 0x1e28e800688f7 0x91223fc4ef08fd 0x12e424d424589de) (w 0x12ae25c84aa8937 0x6a240c4b90901 0x4a400d411d823a 0x48e091801a8253)) (q (w 0x6a089c1130035 0x48400d411f823e 0x12b62ec801a8243 0x6a259c5e30035) (w 0x166400d44b98bbe 0x13be2f2801a8987 0x6a27dc5dd0035 0x3409a401b8aba))) (q (q (w 0x4e0098134801b 0x4d200bc0170269 0x8e408d41358b92 0x90415f411b871a) (w 0xe261ca8388857f 0x44a091c2410245 0x193409a41138b8e 0xe3632884ac826b)) (q (w 0x12e2256c65d0965 0x168c26144b38cb2 0x130e33084ee8973 0x6a277c65509f5) (w 0xc7c3b4401b8ace 0x1476142878a89f7 0x147229dc4e50999 0xf3c2064545854e))))))) (q (q (q (q (q (q (w 0x1d3c1fd818d0256 0x157622e85ea8a8f 0x159e009800d0241 0xee61dc83bb024d) (w 0x1666005808b0eb5 0xcf22d1c7010549 0x6341fd45c78e2e 0x122a2e4c407081a)) (q (w 0x2c409145d986a6 0x22c16f45dd816e 0x100423b846a85bf 0x5c00684a28bbf) (w 0xae420045e38026 0x179600580ec8803 0x11a2326c2650621 0xdfc1f184110a5a))) (q (q (w 0x2cc08f452d883e 0x1bae10684ce8cc3 0x98415147318822 0x14ec19b475780c2) (w 0xa1416585450ebb 0x11a42a585028a8b 0x1da61bf83e30ee2 0x1dc61f182850915)) (q (w 0xe7c19b84eb0a11 0xdfc3c5c28504ba 0x11842f547958bfa 0x14b43ccc5fd0f2f) (w 0x17fc20f87688a5b 0xc2c12b87990bf6 0x17ec29682cb0be2 0x13ec17f452d8bfe)))) (q (q (q (w 0x11a412b854909ae 0x17f41c483e30dbe 0x17bc16585eb08c2 0x1804301841f0bf2) (w 0xc3236fc5ff0aba 0x1e662f887698f0e 0x1804301852d0dbe 0xbb417983410aba)) (q (w 0xd7430283570be6 0x14b62f785f904aa 0xcdc20883d508d1 0x14fc37d85310a96) (w 0x10f21eac41f0a7a 0x17241d883d509f6 0x17ac23085fd06ee 0x17cc1a085f10596))) (q (q (w 0x1804301841f06ae 0x9541ae86050aba 0xdde29685ef0bf2 0xdda1eac4d10549) (w 0x95417682f30ed2 0x8ba1bbc5ef0bf2 0x1b2427dc5550912 0x1814391810f08de)) (q (w 0x11842fe83e303e6 0x18141a085ff0bd6 0x17ac23087948a5b 0xb2c296877d0bf6) (w 0xd7c1ae83410be2 0x157430083570be6 0xddc22483b1089a 0x17e412a82f305f2))))) (q (q (q (q (w 0x132c14f435f8bde 0x43c2af452d87fe 0xf8c142852d0572 0x17fc2f584610bfa) (w 0xc2c12b84490762 0x14b43be87648a5b 0xd7430282ed06be 0xbe41bb83570be6)) (q (w 0x17bc2fc825505e6 0x2dc05884a286bf 0x14b6013811c86ef 0x884242c4850881) (w 0x146a29fc41f06a6 0x137209cc139048a 0xdfc17f83d70e76 0x146e165828504ba))) (q (q (w 0x14fc30284570bd5 0x15fc18f81f90ed6 0x1da63cc86df821a 0xa7a3b5c4570c09) (w 0x95c14283530eba 0x115c18785fd0c0a 0x1e562f5878708c2 0xdec15381090b36)) (q (w 0x1b7c2f88769058a 0x1574300835f0c06 0x17cc23185ea8ed3 0x18123b4c7690f33) (w 0x49a3cdc457083e 0x17ca093c3eb07d2 0x17ac36f879d88c6 0x9543b483230be2)))) (q (q (q (w 0x180430185ef0bf2 0xf8c1ff46df8aba 0x17ec1e1877a8ed3 0x18042f782fd0a8a) (w 0xb1418645458aba 0x15142f887950f0e 0x1814084859b06a6 0x115c16185fd0712)) (q (w 0x15742f5810f08c2 0x17bc2fc8255065a 0x954196837b054e 0x1b7c1af85ef0bf2) (w 0x151612e839e86bf 0xcda1afc35f0f31 0xa418846df8ec2 0x178e2fc85e28ec3))) (q (q (w 0x11a22fcc0ab0619 0x22c171479587c6 0x157a3ccc30f0616 0x1e7e1b782b70216) (w 0xea23d0c3890751 0x2f4326426384c6 0x1936377836c817b 0xec23a47a388da)) (q (w 0x1e5620f87948f4b 0x1e9e1d782710755 0xc3a3bac77506d9 0x11842fe426584ca) (w 0x93413687988f53 0x92c1e285c88f57 0x1eb60e281ea878b 0x7c40f781d30391)))))) (q (q (q (q (q (w 0x1ec605b81470f5f 0x1e4a3d9c3130899 0x1e4e081830f00ba 0x98a3dac3c904a9) (w 0x9bc3bd4263878e 0xbe43a947b78752 0x9341e487528f73 0x17363d285cc8f77)) (q (w 0x1e9612682770ea5 0x128623e84a102c9 0x7c23dec3b10751 0x7fc22647bf8386) (w 0x934128835e8f83 0xdb437e833a86bf 0x1f16165876e8f87 0x1f023e3c2a70815))) (q (q (w 0xd941b747c1885a 0x1da615a87688f93 0xdba217c42f04a9 0x135c17f47cb8576) (w 0x1f3e20f846c8f9b 0x10aa36ac6d506d9 0xeb2215c2450a72 0x2d418645398762)) (q (w 0xa6420347d185b2 0x2a40f645c98b92 0x12d625a81188fa7 0xffe1ff836506e1) (w 0xdc23eac2eb05c5 0x137c29a47818f02 0x1f6620e84148faf 0xaec37283650805)))) (q (q (q (w 0x1f7616583008fb7 0xc123efc2cb05fd 0x113238bc3370e2e 0x1d7428e44318862) (w 0x134c28b47e1850a 0x1f961e183a88fc7 0x10da3f3c45b0ea5 0x78422547e985ea)) (q (w 0x7bc05881c88fd7 0xd543d147ed83d6 0x104c16481188f47 0x13fc258811b0822) (w 0x46e093848308fa 0x46a164c41f0909 0x89411183bf077a 0x1e54234843d0db6))) (q (q (w 0x13c4298841f08da 0x13d426084f30a96 0x88e18d85f08237 0x472112c45d0c01) (w 0x187a045c02b0116 0xa1419d43bd83f2 0x10f615b836e877f 0x185400b80130b81)) (q (w 0x120e1a4875e88d3 0x1ef2234c00d08d1 0x6c40cd44ff86fa 0x1e560d5819a8db7) (w 0x2e43dec0b30b81 0x1f7c16587188fdf 0x674290819e8e33 0x1fc60d8819c8a43))))) (q (q (q (q (w 0xf6a16fc2eb05bd 0x1fd639d87f3850a 0x1d8a37bc4d70ded 0x1bf419b47f7856e) (w 0x168c3e246fd86da 0x171c3e245a384ba 0x38c2e045c78596 0x185423447f981ce)) (q (w 0x18563dc844888d3 0xc3a3dcc52f0821 0x1ca2045c30b0116 0x104a3fdc12b0356) (w 0x1f54187452f8a5e 0x1ffe04481208ffb 0xc34400c26f04d1 0xa4419f48038622))) (q (q (w 0x201e0a181ee900b 0x202608f811d033d 0xc3a405c3b10741 0x140a406c27b04e2) (w 0x203e1d283db0a26 0xc4418680291001 0x202e405844a9023 0x204e0138029075d)) (q (w 0x1bc240ac40b0c69 0x40c40bc0b70162 0x7ac05b87fe9033 0x1504235481b83de) (w 0x15061bf83d888d7 0x15602a80570e65 0x15e068809501e1 0xa8a399c37f0825)))) (q (q (q (w 0xae4201481d84ba 0xffe15a83fe903f 0xd9a410c2b506e1 0xa8207ac37b01ea) (w 0x1db419d4367856a 0x11fc257476d8692 0x34256482382ca 0x662412c6a50026)) (q (w 0x4d4009800d023e 0x209e009800d023a 0x18bc009800d0b89 0x209e09a88269053) (w 0x205229dc53b0541 0x66a40ac2a70572 0x1d7a415c16f00da 0x124296482d8632))) (q (q (w 0x1d7a296c19b0332 0x5c414482f8596 0x209e00b88269063 0xa143a484cb0541) (w 0x13ec3a148338572 0x10fa41ac22106a6 0x6ac296446b88d6 0x50405681f0906f)) (q (w 0xf8c1d9846a815b 0x103414d83fa88d7 0x109c262429b8812 0x10fc141828904b6) (w 0x13041b382a30eae 0x1b4c28f85230e22 0xa2615b83e30766 0xd9e14282b70ed9)))))))) (q (q (q (q (q (q (q (w 0x47a213c21b033d 0x6640ce816900de 0x32c2fc44c58356 0xc4440085f88a47) (w 0x1b5636a84408da7 0x1e1615b82850f09 0x662133c7a704cd 0x1f223d3c15b02aa)) (q (w 0xb2c41648018692 0x20e636e84e8905b 0x18c241dc05d0f09 0x95c12e83b10e3a) (w 0x1c4426082a30886 0xc641b884f109ea 0x18ac2fc82b70c4e 0x434065805d0ac6))) (q (q (w 0x18e40f981030216 0x148241ec5eb040a 0x20f241fc19f02d6 0x21060f881c30122) (w 0x42c008800b0f21 0x154c37c843c8f23 0xd1c2d3484388da 0x210e20f884306aa)) (q (w 0x1aec422c3490f09 0x1af2423c6890b72 0x178435786b70512 0xa26421865b0d46) (w 0x1a1c32dc1a71065 0x211c14486b90d7e 0x15c420f846a8513 0x15d42bb85730ade)))) (q (q (q (w 0x196c348446b8af2 0xa2434b868f0cf2 0x4cc0c787fb08d6 0x65410e821f0456) (w 0x40c082810b00ba 0x115c230846308ba 0x1dba10fc081021a 0x18dc16c86270632)) (q (w 0x13cc26b854b0f9e 0x8841aa836f09e2 0x9743e64289858a 0x1b9c31384f10632) (w 0xb6e16282db05b2 0x18ca1fbc3f70ff5 0x1b341d0837f08a6 0xecc0d384030a3e))) (q (q (w 0xb6c31b83f70c6a 0x18bc15b82890c76 0x167c31586310c72 0x158c41e8105021a) (w 0x18bc00b810300d6 0x78c3c88143043e 0x7f40f98841026e 0x40a10fc201040a)) (q (w 0x1c741c6428980de 0x110c12b825d0762 0x13d438884c10546 0xadc18c837109e2) (w 0x1c1c08686f10ba6 0x1b403584c30036 0x7cc081805d00de 0x110a16dc21f040a))))) (q (q (q (q (w 0xdc427a84c10a72 0x99630182650a4a 0x17c4292825d0e29 0x9942fd830f07ef) (w 0x99602e80270052 0x9a4126846305c5 0x30c1fb86d3061e 0xadc02e81490bf6)) (q (w 0x42c2af810d0bea 0x11ae1aa876a87ef 0xec4230845d0f41 0x1e4c12b85250886) (w 0x13d438884c10546 0xfdc235836f09e2 0x157c2fa82b704ca 0x42c08680cb0b36))) (q (q (w 0x17ac10081f3020a 0x17410286030bde 0x87e08182db043e 0xd2441d84610c31) (w 0x118c30742658c0e 0x42c2ce856104ca 0x87c3038103020a 0x994086861084cb)) (q (w 0x1862063c0c7043e 0x1584067817106ce 0x17a408686110216 0x3ac30780db0b3a) (w 0x183210fc0c70c0e 0x1874017808b105a 0x81c30f845d033e 0x1bc073860b019e)))) (q (q (q (w 0x43430883490196 0x36c2ce87f90bd2 0x31c30380eb0c1e 0x5540cb4207843e) (w 0x115c310426582b6 0x13f4244822f0442 0x186c0d382bb06de 0x81c1328469106e)) (q (w 0x15843088349043e 0x183c2ce810b021a 0x3ac07180db00de 0x17a4303860b0ff2) (w 0x16e2103c0c703e6 0x67a10fc3470692 0xfde10382db8282 0x158c2cf83670c51))) (q (q (w 0x39c07484698c66 0x394234446b819e 0x1c22234c0cf01c6 0x13bc25c85c506ce) (w 0x33c23584690036 0x39c07185d286cf 0x1f2420144698c56 0xecc15d834908d7)) (q (w 0x18c42b1859f0c52 0x35c07286390c6a 0x2004314453981c6 0x36407484030b3e) (w 0x158c2e283b30576 0x14e431c86350c62 0x36c23083668a73 0x50c08684690a72)))))) (q (q (q (q (q (w 0x67c0d081ab0352 0x81406383f70336 0xfde06380fd040e 0x1e7a05ec0bd1021) (w 0x16e619c86fb09e2 0x148c2f882cb0449 0x17ac3c485f3058a 0xd242dc8225818e)) (q (w 0x36c2cd810d0bea 0xfdc3c485eb0be6 0x1c1a1fbc0c7019e 0x23c41480e705b6) (w 0x2a410081fd0a46 0x38c31780168b73 0x16e403787068bdf 0x17bc41480e70152))) (q (q (w 0x20b22dcc1fd0402 0x1a2c33e86a50692 0x30c08686a70b5a 0x178c0548141001a) (w 0x16e425b85bd0b5b 0x20a407380eb01b6 0xfdc09a85e30bde 0x8140fe80c7019e)) (q (w 0xfde10380a90402 0x20a407580db0b59 0x4d42f784b7023e 0x1d7a2d6c04f019e) (w 0x8942fa83490a4a 0x3ac2f980cf021a 0x16b40b380db0b36 0x7f4102820107ee)))) (q (q (q (w 0x672112c0c7040e 0x17ac0a085b980de 0x8042d68183044a 0x31c10381fd040a) (w 0x1cfc20d422587ee 0xafc27a86370982 0xd240a1836d105a 0x434234883f0632)) (q (w 0x189c31c80cf03e6 0x8042d685eb02d6 0x23410381fd040a 0x18a406b859f011e) (w 0x13c11285c501ca 0x7c2072c0c707ee 0x23407285bd832a 0x13c05485eb0b8a))) (q (q (w 0x8941fb80c7040e 0x38c0b384a281cb 0x7f42d6822501ca 0x13c1038201040a) (w 0x22a072c0c707ee 0x47c0f8802f0196 0x1c3c02780e3042a 0xb54076408b8152)) (q (w 0x2b40e481050a46 0x148a056c1fd0016 0x17ac0568707011e 0xfdc02780e50116) (w 0x22e06382070152 0x2b60888327041d 0x2ec0f8814304d1 0xc3404685eb04de))))) (q (q (q (q (w 0x2ec383808f0622 0x20440a18070818f 0x39622880f48197 0x18e40d481ff1051) (w 0x120c088832100fe 0x167c045858306d2 0x1fc072846880ff 0x92c126826d05c6)) (q (w 0x22c187802304d2 0x11c06c8011019e 0x200c16281550092 0x18a405d85eb0286) (w 0x1762011c0c701d2 0x18cc31d82850442 0xa741f0854d08a2 0x11a41bc8375064a))) (q (q (w 0xc4c175848305c6 0x18bc2cf86290046 0x33c3878803058a 0x11c06c80510022) (w 0x50c05d80c701d2 0x67c2f540238bd6 0x31c024804f0046 0x112423887528047)) (q (w 0x9a43d5880d06f6 0x83c08880ad061e 0x14615c86d6808f 0x1ac045862f008d) (w 0x55416b82d305b2 0x1c1c408809103e2 0x8c37480bb00da 0x31e40683ce80ff)))) (q (q (q (w 0x152072c0990819 0x1d403b87570066 0x14ac28f84910e22 0xae40d383b30806) (w 0x18e406380e50c6a 0x1fc0e581ff0222 0x188c040805d0e1e 0x160c2e1862d0c5e)) (q (w 0x167c03585630116 0x64c0aa82d30c62 0x1c1c408809103e2 0x8c37480bb00da) (w 0x1d627d87ce8067 0xeac31d84530711 0x110c22083b1083e 0xae415184cf0982))) (q (q (w 0x18e418986370ac6 0x56c0b080e480ef 0x1c5203fc323041e 0x1dc31a40c7856e) (w 0x31c315832700fe 0xc34188831304ae 0x7c40e981c70122 0x1c3c04581f30286)) (q (w 0x158c31780bb00ba 0x1d7a03bc6e900d6 0x1c1a1849901aa 0x1c44150828707da) (w 0x31c278826104b6 0xf7a03fc2b706e2 0xd1c319863b07ea 0xa3c1d2836f06fe))))))) (q (q (q (q (q (q (w 0x92c28284f1002e 0x9a4267871103fe 0xc3c3c9863904ae 0xadc03f83130642) (w 0x18ac09b8155032a 0x18a41c3863703e2 0xb6404880ef0212 0x18c401982c505ae)) (q (w 0x160c2b180771022 0x188c317862d0b86 0x204035805d0116 0x8c374806d0e0e) (w 0x95c06340238176 0x8e01185ea8067 0x83c0a081d303e1 0x17aa03bc08b0bd6))) (q (q (w 0x3d60ad81550b72 0x17ec2fa80510bfd 0x146301857f0abe 0x8c07a80bb00ed) (w 0x1bc41f882880ef 0x1dc0ff85eb0282 0x8c004800b01ea 0x18443c285608047)) (q (w 0xd242cf40778c32 0xc4c01940f58c56 0x1022019c30d0622 0xa1414f420787de) (w 0x8e0118606844b 0x1bc035806d0035 0x74c0ed821c8037 0x5bc136c2650412)))) (q (q (q (w 0x2e405d80fb0b82 0xb5600d80230116 0xc8e3a5802f0ff9 0x40c075845d033e) (w 0x39c2e0821b064b 0x8c00d82d50206 0x7c410a819e86eb 0x39c1ba87070282)) (q (w 0x8c00d82d50206 0x11c11480168037 0xb4c16c82d703b6 0x50c0ca80cb043a) (w 0x2c0e181f102aa 0x1d1c18640478022 0x15b4023856085ab 0x38c059810300d6))) (q (q (w 0x6e011808b0036 0xb52144c0b90511 0x47c059808b042e 0xdd6011816f0512) (w 0x8221f7c08b0415 0xfbc08883270b0e 0x115c039808b086e 0x196c30d43ef8046)) (q (w 0x1df430c860f0c42 0x1124187880d04d2 0x1cc0458111064e 0x13a21fac1df00ba) (w 0xf5619b825707aa 0x115c1f783f50415 0x118c0b8801b0116 0x6540f880b30046))))) (q (q (q (q (w 0xb4c04880b30206 0xa2408f837505b2 0x1c1a1bac02302de 0x6430583ef8176) (w 0x8c0b7828906ea 0x38c38387f886eb 0xfde0a081f087eb 0xdd6011821b06e9)) (q (w 0x100e37487bd0205 0x183c03b83470c41 0x1cc22b87bf0c22 0x654387811f00ba) (w 0x36c144840301fe 0x5bc00d83750212 0x1de011846302e2 0x9b21bac06f0de9))) (q (q (w 0x9b6073806d0dd2 0x87407d832507e9 0x99410481d303b6 0x8c03b826d06ea) (w 0x1bc16d42658116 0x9b413280bb0e0e 0x996045802300ee 0x22c33e80470c1d)) (q (w 0x1740198610864b 0x2c06587be8067 0x82c193803286eb 0x6c039830d06ea) (w 0x38c081807704da 0x22c13280b30046 0xc4c03f868a8067 0x8ac22480ef0212)))) (q (q (q (w 0xe5c2ea864b0d36 0x11c0a181330716 0x1e9c104820f0f7e 0x87422b81db086e) (w 0xb1404882d305b2 0x17423183250066 0x20407180b30206 0x6c039807704ca)) (q (w 0x95200dc0230116 0x63c14e82d505a6 0x1ec11583630266 0x8f4083810f00f2) (w 0x40c10e826300e2 0x2c00880e30292 0x11841c4846308ae 0x554107870f08ba))) (q (q (w 0xc3c1d384488067 0x11e17182ef05d6 0x11c03280ad0619 0x40c0138149023a) (w 0x118c38782130452 0x11e0aa820f08ba 0x39c03bc3230e0d 0xcc2f18047043a)) (q (w 0x78c0aa80bb0116 0x1174231801b0bd2 0x38c03b40338046 0xcc0ed821d01ce) (w 0x2ec011846308ba 0xce00d85e903c6 0x2ec03280690e0d 0x7c41088022808f)))))) (q (q (q (q (q (w 0x1a600d85e90176 0x204405681610755 0x5841074077861a 0x9a416183ab0efa) (w 0xbac176830f06f6 0xb8c126825105de 0x2f203bc00900ee 0x1dc38380290ffa)) (q (w 0x42423084630712 0x7c40e980c30e1e 0x2ec01987bf008e 0x6c2f480230116) (w 0x1e610c86e880ef 0x2ec0f8802300ee 0x1de019801b0bd2 0xcc0f880790045))) (q (q (w 0x1e600d85e90176 0x39c02280f90221 0xbb418780290e0e 0x11c05d82eb05e2) (w 0x111c107404585c6 0x11841c483ab02c2 0x118c022830d1022 0x74c034807700f2)) (q (w 0xcc06181f10f7e 0x2ec045870f0046 0x1c1a019c01b0bd2 0x7c2022c04b0052) (w 0x39c10a87070e96 0x2ec18880450dd2 0x40c08380ca808b 0x38c0e187bf05aa)))) (q (q (q (w 0x2ec022800b0022 0x1ec1b1829c808b 0x1c411e8107021e 0x83c1318255030e) (w 0x5dc09881330312 0x55422b84610712 0xb4c16c85990206 0x38c0e187bf05ae)) (q (w 0x2ec387800b0022 0x6c2f48033008a 0x7c2022c08b0046 0x1c1c0138069842e) (w 0xcc05d81030096 0x114011801b0bd2 0x6e01180330436 0xc3c175845d05c5))) (q (q (w 0x1d7415240238622 0x11622e861c8067 0x87c2d383550d11 0x15e420f857480e3) (w 0x1e612e803880ef 0x185a03dc4db0fb9 0x974063407f86fe 0x2f6037819e815b)) (q (w 0x672065c0710b51 0xe1a0bbc0250056 0x5620c3c3df08b2 0x566225844d04f6) (w 0x10dc17a824d0efd 0x12c0bc420b82b2 0x55409587a7033a 0x1c0414f421382b6))))) (q (q (q (q (w 0x2641e2421b85fe 0xe7a04cc24d048e 0x2c134421f8f72 0x11f211ec2e30f32) (w 0xb2c38b42638962 0x9b629285f484cb 0xa7631c831f0b05 0xb4e30f831f0b01)) (q (w 0x130a16ac2770799 0x206a16bc57d063e 0xc7c2c642ed823a 0xc6c34a43258632) (w 0x1622192c3250b2a 0x7221b1c6670642 0x9741d143758122 0x93412882c28717))) (q (q (w 0x14721d5c37b0587 0xf161bf82cb0e62 0xc9619283630ce9 0x1bc20ecc1d903d5) (w 0xa2c19f43638e0e 0xc6c2c8428b86b2 0xc6c34943598d1e 0x24438343cd8b26)) (q (w 0xa2418681ed00da 0x662201c0bb0dd2 0x9a4187404b8096 0x12e025819c84d3) (w 0xb2c3ee87d7082d 0x39c0718362888f 0x1cb2234c0bb0dd2 0x20e419e44918162)))) (q (q (q (w 0x195224cc28506fe 0xb2c12e849908c2 0x11740a1865d071a 0xfd408e86f10ff2) (w 0x33c073870901c6 0x12c608183f5826e 0xb7a1c4c2410711 0x2ec40b42df860e)) (q (w 0x136e00b8566860f 0x1eaa27dc16b0f29 0x93c3dd452384ea 0x153637488188a4b) (w 0x10aa2b3c00b0f61 0x45c41143938726 0x56639581588857 0xee2093c391024d))) (q (q (w 0x4d426d438f871e 0x8e23180228773 0x20d226dc4550fcd 0x18bc418456d834e) (w 0x163601287608b0f 0x120a2cac1410f5d 0x17439c44838596 0x16a63e7861e8b33)) (q (w 0x5e22d6c0090bc9 0x6260cc804b0312 0x191a1fdc24b07f5 0xa5c14745d58162) (w 0xa5e14285a2851f 0x200a2ecc3471059 0x6c0f687070122 0xe5c1cc84088bc7))))))))) (q (q (q (q (q (q (q (q (w 0x17be12e86b28bcb 0xf3a325c02503dd 0x50c0ac43cf87f6 0x2c40e381f082b3) (w 0xb141be841a87f7 0x14b6027852c8cb7 0x47a34ac3dd0711 0x2b42bb46978162)) (q (w 0xecc37b8302815b 0xad403c46a784ba 0x1bd62ea80168da7 0x1bde35983b30d8d) (w 0x112a383c41f0f45 0x50408e471d8786 0xd243e1472d9036 0x2c405b88088e63))) (q (q (w 0x1abc1d986c28e73 0x1d1e00b88088e7f 0x40a133c267075d 0xc1c387474b8162) (w 0x19da3a9c00f0de2 0x1aba3aec673083e 0xadc03c476184ba 0x151e153854680f3)) (q (w 0x106a3b5c01b03d9 0xc8436a477d883a 0x12b42ec85e68eff 0x4c00b81228bb3) (w 0xee21cac395001a 0x5c08e4789837a 0x1e4e17784368f23 0x1af23cfc2b90ae9)))) (q (q (q (w 0x12823d0c6c1083e 0x107c30f417d82fa 0x25c02a47ab8c3a 0x15607980f1012a) (w 0x2563a184770e91 0x25e11381bd0439 0x87223bc11b06d9 0xac0f640df81be)) (q (w 0xe22015c1c50f5a 0x9c32547b188c2 0x7140de8436804f 0x3860708096886f) (w 0x70c10e808703d9 0x1e2e165878a8c97 0x7b214dc3cf0535 0x50c0f543cf816a))) (q (q (w 0xdb437787ce8f73 0x112c3f4844e8ddf 0x1ef605d88068f77 0xe560ff82030729) (w 0x1f0e00b800d023d 0x189a3e4c37f0f15 0x18dc3188629052e 0xa1433c42978c66)) (q (w 0xdfc3c586f08f9b 0x12b4185838d0ba2 0x8ec00a80190caa 0x17423c5c00f047e) (w 0x1f5e25c85d30692 0x4c00b800d0719 0x5c412469b8d36 0xbd617a84388fcf))))) (q (q (q (q (w 0x11223fdc0b10e59 0x1aaa400c39b072e 0xa8c150825d050a 0x20ac248872c9013) (w 0x205e03586da901b 0x19c23a8c1310ea1 0x98c08c4819856a 0xe560b5839484c7)) (q (w 0x1f4a411c1730335 0x16f42a647d38116 0x6bc0d584b68a9b 0x155e1d88556896f) (w 0x207a2dec0cf0205 0x1b842b44825834e 0x9f413c840c8dc3 0x3961e480e484f3))) (q (q (w 0x81e0b082070425 0x11b2416c2b50dad 0xfe43da4831868e 0x1ffa1fcc40b081a) (w 0x201c0f5804b02ee 0x6bc10341778286 0x1ed61bf8416840f 0x1de2419c0a70de1)) (q (w 0x76c0f5477982c2 0xec43c741d583aa 0x20d609d87ec8f1f 0x20e611982370609) (w 0x96418b82af0071 0x185c1e1861a8073 0xadc15a8572855f 0xe2e1d8838a862f)))) (q (q (q (w 0x1f2e1aa811b0f95 0xcc217cc2f9086d 0x113422582f304f6 0x20ee1a3807a85e7) (w 0x59c0cdc1a90335 0xef61de85808353 0x67241ec1f70249 0x1f0a0d6c1ad0276)) (q (w 0x1f9a3e1c1350026 0x1f142fd46a58d4a 0x11aa3f3c5f30c02 0xd1c341446b856a) (w 0xd1c2b548418d82 0x4fc3f645798af2 0x210e1e1844e827f 0x211e120823b0751))) (q (q (w 0x1232424c4370899 0x125c06a447988f2 0x20e041848d88f6 0x4c00680170965) (w 0x9741bf8736892f 0x212e0c187c28e6f 0x5c009800d0ba1 0x125e3508496802f)) (q (w 0x18e200bc67d002d 0x7fc218484d8642 0x213642685828863 0x1a12427c31b0b1d) (w 0x1a242e786830236 0x46e32086870b4e 0x19dc33a875d08d9 0x1a0c41d86bc8b4f)))))) (q (q (q (q (q (w 0xbc40145cf8d82 0xcfa188c1ef0622 0xadc2ba464184fe 0x4fe096813e8d13) (w 0x4c09a800d0f21 0x3d607a86288f23 0xc2601683090709 0x1fb2053c0a70c8d)) (q (w 0x19ba1c2c72b0416 0xc6c313435986b2 0x1ec2e846478b06 0x2c404f84ad060e) (w 0x1dae05d876a9077 0x26226dc80109b5 0x543a94099849e 0x11a617e84688ea7))) (q (q (w 0x1e922f2c5e50e51 0x2ec2f14729849e 0x128608b84a08bc7 0x4e208bc11702f9) (w 0x93407241398722 0x5f609983f881cb 0x46a105c72b0415 0x643a9411b8cf6)) (q (w 0x9d613a87288033 0x179a072c24701c9 0x12b425c84c30e0e 0xfe615b82a08723) (w 0x1a5a2e7c5cf0ce1 0xc8c234467b816e 0xc8e05d80fd01d6 0x16362c680290ff9)))) (q (q (q (w 0x1f5c378882f0959 0x39c06783690e12 0x1ca61d987da8d2f 0xdd60f683750621) (w 0x1d4e33c87cd0b45 0x189a3d2c37f088d 0xd4c2cf429d853a 0x97433f47cd8c52)) (q (w 0x20723ebc3030fba 0x20e431e47db8572 0x1acc20f86ae8ffb 0x1b5403b87a106e6) (w 0x1bdc20f873e86e7 0x13d436c84c10886 0x2104372c6e50576 0x18aa1b9c3730af2))) (q (q (w 0x18d431885630e52 0x189c18c862a8def 0x12d2417c6f70e53 0xc7c2c744b5800e) (w 0x1c1c2cd48398cda 0x1c1e30086050bea 0xda14dc29b0bc9 0x1b4234427984f2)) (q (w 0x70c0f7872d0282 0x6405d876b0036 0x924199401985fa 0x7043b5423b8476) (w 0xc8415d87808667 0x18ac2b1841f0766 0xaee31b86310b06 0x19022f2c12d1069))))) (q (q (q (q (w 0xecc1ff4641858a 0x12cc1c684c30ba6 0xc64370866c87ff 0x1e0606385628dc3) (w 0xf3a394c7290c71 0xd5423b48358386 0xffe1f183fe88ef 0x8ea420c1670f85)) (q (w 0x18d211dc247047e 0x8fe31c863b0576 0xf3a123c13b0095 0x19c41142bb838e) (w 0x19ae05a866a9047 0x142428c1f90af9 0x1462bf836903f2 0x14408387230e0d))) (q (q (w 0x55c0a4405186d2 0xda419280508293 0x214e05887be8e0f 0x6dc0f482290439) (w 0x5bc415873d033e 0x40c08880e700da 0xdcc428806d01ce 0x118c3838369064a)) (q (w 0x165c3e7859286e7 0x1cfa2cbc1f9045a 0x1104221875d0fba 0x135c2a584c10b2e) (w 0x13c427984f50236 0x27c08380cb06da 0x46e1b483250206 0x173a27ac0db0d2d)))) (q (q (q (w 0x13d4081811b013e 0x1ac2318369064a 0x1e8208dc70706e6 0xc5c36c80770dca) (w 0x38c0f9810300d6 0xc9408d84910162 0x167a08dc70706d2 0x18dc11f8477020e)) (q (w 0x18d431686230b86 0x46c1b483250c76 0x7143ac80c28237 0x46e22e811a847f) (w 0x18c42c181f91059 0x46c23bc63506e7 0x15fc19080508237 0x1d6a028c11b0032))) (q (q (w 0x14208dc1c3016a 0x1802028c47708ba 0x16ec2f685ff0f96 0x157c2cd86050bee) (w 0x7ba23bc10b020a 0x22c054806d0962 0x179c1ff84ee8b9f 0x1184045872f0b9e)) (q (w 0x173c25943ff86d2 0xffe045872f07fe 0x1a5e248870d0965 0xffe02883ff08ed) (w 0x17e437383650dc1 0x1b24178831708c6 0x33408581050136 0x7b40f781bd0292))))))) (q (q (q (q (q (q (w 0x2a4189808b0e5e 0x173c378409b8bfe 0x26c045872f0032 0x26e02883ff0632) (w 0x26a0a4c0af06c5 0xbc62f5809b88ba 0x20bc29c83130805 0x42c2b181a70da2)) (q (w 0x18d43188637083e 0xd8e1b4808b0c76 0xd961a3864d1061 0xffe0f880910f5d) (w 0x26c028836305e1 0x158c0d386f685e3 0xda431a83638216 0xc5a23bc09b00a2))) (q (q (w 0x18cc09b85010216 0x18d4318845903de 0xc3c12b808b0c76 0xc4c18c8627015e) (w 0x14404d82f108ee 0x70c3ac87be80a3 0xbc61a4807a8137 0x1bc218bc06b0221)) (q (w 0x22c05484910e1a 0x641b48319064a 0x11de22b80508693 0x11dc1b4836306e5) (w 0x158c0d3853886c7 0x1ca404584030216 0xd8c1b48313109a 0x18d21b1c4770bd6)))) (q (q (q (w 0x146028836308ae 0x12e2057c0af1065 0xd8e07380e301b6 0xdce07380e30965) (w 0xc4c18c830d0c4d 0x21c057857c88ef 0x5260a4857c815f 0xd409480bf041d)) (q (w 0xbf411d814905da 0xbb6389881c806b 0x1b0a280c0510c05 0x2a419282f108ba) (w 0x643868675013e 0x14e6280805106d2 0x19d404f83250da5 0xda400c870d020a))) (q (q (w 0x1ac429c85b70d7e 0x1a1a29cc50100a2 0x14e6028853908c6 0xc9402e806b0159) (w 0x2c433a808b0206 0x2b61b480190922 0x14435885390986 0x140602886390a02)) (q (w 0x83a2dbc06d0dd1 0x24c09d81dd0192 0xb6415d87d103e2 0x18e205ac0b5038e) (w 0x130a064c0510a72 0x140402880c901c6 0x106c22882f48193 0x144064863883bb))))) (q (q (q (q (w 0xdb438287e680a3 0x3261b4826d0be2 0x205c107c0a90221 0x1c215dc16f0e1a) (w 0xaec22e80c908ae 0xa143fb407186d2 0x17f42f8855f04ba 0x3261b485fb04da)) (q (w 0x101a136c2fb01f1 0x94c1cb83990582 0x1cf40d58013049e 0x5bc036882b01c2) (w 0x14403881070192 0x5a064c46106d2 0x20ac39e80e10356 0x3242f9816f00da))) (q (q (w 0x9a200bc05100e2 0x1c6171824d05d6 0x16dc05d823f1022 0x5e00b80110dd2) (w 0x1b6a064c1370db9 0x2c404d40e180ce 0xb2c3da42698946 0x9a600b82688577)) (q (w 0x179c25c82210721 0x1ac088808b0922 0xda4065883b0206 0x1dc15b88088583) (w 0x1ac2cb86d50eba 0x40c388854b00ba 0xdb441d84f109e6 0x17bc02e80c680ef)))) (q (q (q (w 0x2c408381030af2 0x1dc1a386770bce 0x115c1a482c1020a 0x9a400c8269002e) (w 0x15aa03bc45d08c2 0x97402e806b018e 0xd2405886650206 0x174433f85f30032)) (q (w 0x150200bc077002e 0x8bc31983e1022e 0xa9c0d18453080e 0x10841d883bb071e) (w 0x110422186e70ac6 0x13c429e81070c76 0xd1c0fc84890e76 0x135c1a180f5068a))) (q (q (w 0x1dd42c184e109ba 0xb2c04f80a90602 0x1b431387290206 0x170c31886370b6e) (w 0xda42f5862d0c46 0x1d8418140778076 0x5c03b41178fba 0x1c4401407780a2)) (q (w 0x17aa134c0bb00e3 0x6bc3e142c1802e 0x7a40cf819d098a 0xb1420e841b0382) (w 0x160c3ba81f90efe 0x2a43138729013e 0xda42db806d0e16 0xd1c3178011002a)))))) (q (q (q (q (q (w 0xb0422882bf0c76 0x116403b801700a2 0x6bc123407780ee 0xb6611686d4848f) (w 0x18ec20f834706ca 0x17414b42f58c6e 0xbee2e280b10206 0xa6612982990e9d)) (q (w 0x1dc313831905f5 0x114c17a42fb802e 0x5c31382fb0632 0x1e0217dc0770bc6) (w 0x40c02e806b04ba 0x171405a86270162 0x1dc16082fb0c62 0x2d401a4301802e))) (q (q (w 0x189c18c8300816b 0x1dc16082fb016a 0x151203bc01706d2 0x4ec0cc40b58762) (w 0x1dc31442c1835e 0x3fc39c4017802e 0x19ac2db803480ef 0xc06231801685f7)) (q (w 0xb6437743438bd6 0x2d431342d9883e 0x6e419f876b0b92 0x14c42088413058a) (w 0x1b6429e82a70d9a 0x4142c181f90882 0xdfc1a083550b3e 0x18ec319841f05b2)))) (q (q (q (w 0x2d622f86310c6e 0x2d216cc0910eed 0x2d602880170602 0xc0418c82fb0c4d) (w 0xd0c1b480b50626 0x115400b40b5802e 0x1c2c14840b5816a 0x9bc13980cc85f7)) (q (w 0x158c04f807884df 0x5c22d80b480f3 0x5c07184a2802f 0x2d62f5801701ce) (w 0x1bc2139c0e7002d 0x33c07185d10bb2 0xc0407180348603 0x9ce00b836904e6))) (q (q (w 0xbd613982f50c51 0xbd418c82690c4d 0x11da134c2730022 0x189c0a480af011e) (w 0x9a417a83190642 0x1d02057c01704e6 0x2bc075814981d2 0xd427a40af802e)) (q (w 0x38c00b836901ce 0xd43784269802e 0xc6400b836901ce 0x3ac00b80e304d2) (w 0x3841b34269802e 0x3b402785eb01c3 0x3b61348051002e 0x5c07680d90b89))))) (q (q (q (q (w 0x120c2cf40ed84d2 0x9ce31386370c52 0x9cc04780871005 0x23c23b80cf01ae) (w 0x9a400b80ed010e 0x2bc22a80af08a6 0x382076c45d015f 0x3862e280d9009e)) (q (w 0x1b6412682510a8d 0x10741cd81f30872 0x21c047841b03da 0x17ac22880e1011a) (w 0x5c02886270632 0x21e07682bf015e 0x91c41b83331051 0x8ec00b8035009e))) (q (q (w 0x2bc05a8369010e 0xf3a01ac0ed00a2 0x23404787d103ba 0x2bc00b8087006a) (w 0x5e0578459057e 0x115c31c40358c06 0x13e03d83470d8e 0x13c361845d0c71)) (q (w 0x19d404f80a9064a 0x130c01a85b70e16 0x13e00b868706d2 0x5c35880ad0c71) (w 0x18e201ac04f006a 0xd601a801708c6 0x6740cf815b1081 0x146005858c809f)))) (q (q (q (w 0x14fa043c4710891 0x69c04a408f83f2 0x2b60d38400812b 0x186a057c2210e85) (w 0x18ba05ac561104a 0x88404a40e188c6 0x3b60c4840a812b 0x13fa0eec1070ac5)) (q (w 0x8941eb876904ae 0x15443888511090e 0x1d0c1f182b50a92 0xa14271423b850a) (w 0x25615c809484d3 0xefc01e80610105 0x1c4437d82a1066e 0xa1415b836f09e2))) (q (q (w 0xc3c16283d4807b 0xc5c0814083861a 0xa1429d833684e7 0xb7e16f81ec85eb) (w 0x57a16dc02505b5 0xa94156805f00c2 0x57e12e82850a3a 0x19ba156c2df0835)) (q (w 0x199216fc2851012 0x142180c67f103a 0x77c1044051804a 0x7fc0ec844c83bf) (w 0xb6c3d8826683b3 0x201c0bb87ed0306 0x70c06f41778286 0x60e0fa883c81bf)))))))) (q (q (q (q (q (q (q (w 0x18da093c2e7024d 0x34c19d42e788c2 0xc5e0368794861b 0x1c52008c0110a59) (w 0x1c343964319856a 0xc8604580a90e5e 0x7b40a081c30239 0x8a406f433383de)) (q (w 0xcee08781b681bf 0xd0e26c84e5066d 0x105c20881cd04c5 0xd1610181ec84c7) (w 0xadc1b7871307f1 0x207438087c48693 0xd960a183ae86ab 0x40a1b4c1450961))) (q (q (w 0xda61b48391884e 0x24e16e809d0125 0xca04ec1410961 0x107c3aa4399850a) (w 0x1474159815e8737 0x5fc0e684a082bf 0xac19181ee8777 0xcf205cc0b901c6)) (q (w 0x115c31343cf8596 0x4c006874687ab 0xcf21fcc4fb001b 0x1742de440185a2) (w 0x822209c5a30b8e 0x28c1f64209821a 0x8f611e82dc884f 0x1dea16ec4570c61)))) (q (q (q (w 0x15bc1e18439908e 0x23604681028883 0x11c631b82650c51 0x1eba23bc2cb0609) (w 0x66a241c00b016e 0xb7c150419b82d6 0x130e0ed87ea85bf 0x77e22481df089d)) (q (w 0x131638e87e91085 0x89e1148227104d 0xaae15882ab0991 0x52e0cf873d0295) (w 0x88411781f700a9 0x1c4c1b542b186a6 0x76c0f6436b8a3a 0x4ec3508789092e))) (q (q (w 0x13d60a0837289c7 0x9741a982cb0731 0x19c402e84630d06 0x118435a80190206) (w 0x16cc27a845d0d7a 0x50c35684e30452 0x1a5a1ccc4570d82 0x5040b3821d03c6)) (q (w 0x65408144e38732 0x1a842718789043a 0x5041b983990276 0x125a271c1ef0733) (w 0x76c0cc87a70316 0x104e142841289eb 0x6f41cc806f009d 0x70c25986a109c6))))) (q (q (q (q (w 0x204c38f44e38e1a 0xe6427181f089f7 0x2dc41584b28733 0x56c271c3990162) (w 0x19c0db4497892e 0x19e0b7804b033e 0x8720dbc0b10731 0x6dc094816f0092)) (q (w 0xe640f28659004a 0x4b4033402583b6 0x12433d819e8093 0x79c32c8497004a) (w 0x40410e40258732 0x79c350804f09ea 0x59c098839903ca 0xdcc10e4025804a))) (q (q (w 0xe6416d819f03d2 0x9432584b300da 0xcea024c39905b6 0x5c34884e30316) (w 0x8440f581430276 0x941cc82db0092 0x5bc33d40498d7e 0x1261cc86590092)) (q (w 0x941cc86590ff5 0x82c0f08158809f 0xe640f4821d08ae 0xdcc22e8049004a) (w 0x5bc036871f0012 0x5bc036819f009e 0xb2c1a14025809e 0xf5c32940498fbe)))) (q (q (q (w 0xa3a027c2350472 0x9ec424404d809a 0x7143dd8293049a 0x6ac1dc4067837a) (w 0x6f416081990203 0xbe41d584368253 0x19c0bb8327089a 0x540de81c50772)) (q (w 0x5bc0f2872b0252 0x1ecc223406783d2 0x118c22b85d1086e 0x12b40f2809f0372) (w 0x70c0908249038a 0x7a4392838d06fe 0x7140e184ad0242 0x11842774121860e))) (q (q (w 0x1a32090c1c30242 0xbe417941678e4e 0x199c223867882ef 0xbac22641b78d26) (w 0x11da105c79305c2 0x2dc090421184ba 0x4a60b781288243 0x92634287330d01)) (q (w 0x9b617c826d086d 0xcc40bb82f701f1 0x2ec114805b0212 0xf2409080e70152) (w 0x7143dd83cb0772 0x3e60de81e50e56 0x118c07f828d00a5 0x5b4230825101ce)))))) (q (q (q (q (q (w 0x1eec1e583b90242 0x7140f281bd0e56 0x17ec3d285f282ef 0x9ee30085f10bfa) (w 0x5412a83310516 0x164088428f8626 0x3e4147832d02ee 0x39c054809f0372)) (q (w 0x4a41e481c30416 0x48423080bb03d2 0x1cac3dd83cb0772 0x7140f281bd098a) (w 0x15fc11185f481f3 0x8a402d826c82ef 0x14c231828c80b7 0x5b4073806500b2))) (q (q (w 0x83a02cc1bd0772 0x94402d805906be 0x118407c844d086e 0x7143dd83cb0772) (w 0x7943958129037a 0x115c09080e703d2 0x1a4c0b381b680b3 0x99c0bb827a80b7)) (q (w 0x2ec004809f0712 0x7140f481210152 0x1b40cf40658372 0x7a403280f982de) (w 0x1d1441240658242 0x19fc2b787dd0253 0xdfc2b841678d5e 0x121c2838825073e)))) (q (q (q (w 0x6de3eb825d09ba 0x1a142ba8129022d 0x92208bc167036e 0x1eea094c4150596) (w 0x14c43ec41b788ae 0x2094189851f089a 0x1abc2b7872102ce 0x115c03341678d5a)) (q (w 0x7a40b7819702ba 0x157a033c121021e 0x14cc2438067104a 0x43c20e812901fe) (w 0x79403281b70762 0x4a60e281b9037a 0x4a42268313022d 0x6f40db83b102ce))) (q (q (w 0x79402c8065021e 0x45e0dc81c5013e 0x16408b80250bfd 0x2094265851c822f) (w 0x1a1435e85750f3e 0x43c0b381170d6e 0x16403281b70762 0x7140de809f03ca)) (q (w 0xe2400482670372 0x7140f481210176 0x17403385f0822f 0xae428f87110542) (w 0x19942b48285104a 0xec408b866f0ce2 0x714032810f036e 0x2ec02c81e5037a))))) (q (q (q (q (w 0xb8a02cc46308c2 0xc9c226406585de 0x1f54032844c80cf 0x45e15c82a280cb) (w 0x70421682ad0f81 0x204c41f412183fe 0x4a60a182670012 0x7ba04ec09d0dc5)) (q (w 0x40a0aec1eb00b2 0x6de0378167816e 0x93c07241e581d6 0x29e0fe80a681cb) (w 0x4208dc00b0235 0x5a418b4011802a 0x26e005809a802b 0x18520fec8470f6d))) (q (q (w 0x4d4006420b9002 0x5e21d8016801b 0x8ea09ac0e30645 0xd34122420f868e) (w 0xb7c180422386a2 0x1a0c3ed867e8477 0xeba124c6650ad6 0x117c026424f8d2a)) (q (w 0x7e431c404d830e 0x1bec19b426d8b06 0x54e0a9877284f7 0xa92147c1f90dad) (w 0x18ea156c7f30fc6 0x40216dc59f0442 0x6e43814101835e 0x103c1be8387082e)))) (q (q (q (w 0xb7e197844e835f 0x1dba13ec27d0199 0x8fa170c8210e0a 0x107438e402b8056) (w 0x9dc2028292847f 0x11143de81288527 0x18c2149c12b0526 0x18cc3148637078a)) (q (w 0x8f43b282e38c4e 0x6cc30382930dda 0xe2422a841d08ae 0x10d4125807d054e) (w 0x4c4228847304a2 0x62c0c6845306f6 0x9dc21782d4847b 0xb0a13bc1330256))) (q (q (w 0xb7a149c37b00fa 0x4c414984350412 0x9dc22881330256 0x634239837b047a) (w 0x148c17141318316 0xa9c20e813304aa 0x4c40d986ed0586 0x11cc22b823d04ee)) (q (w 0x1144229838908aa 0x62c0c6837b00fa 0x1f40d585ea80fb 0x1f622b862508ae) (w 0x4cc12a84570c49 0xf1c03e835d06c2 0x62e1d8878a8263 0x68440f810f0add))))))) (q (q (q (q (q (q (w 0xcdc27484870d5a 0xf241d882850f92 0xd6c098818b0cc6 0x1144099807d0682) (w 0x115c319418d8596 0x115c314418d831a 0x1f41ad818d0367 0x114422b8636831b)) (q (w 0xf520c6c18d0413 0x198c138818d0f32 0xd0409981310316 0x1f41ad845106ba) (w 0x1f603e808708a6 0x18a043c40f0a49 0xa84112802108f2 0x34c06884f10e22))) (q (q (w 0x86142876d06de 0x4c6165845d0ae9 0x1e341d887c90add 0x1f842204133880e) (w 0x15dc09982a704ea 0x1bec1f085490f9e 0xe2416583370916 0xf4c233845d0aea)) (q (w 0x1dc2099c569050a 0x15a409985730262 0x15842b1855f0032 0xe82098c22106a6) (w 0x18c2099c151029a 0x18620a6c63306fe 0x143c1e0407f80fe 0x14fc22b86b282a3)))) (q (q (q (w 0x16bc08680191072 0x1abc24881f30212 0x18c430b85fb08ba 0xbd43e386ac8317) (w 0x1acc0c783530ada 0x64c0ca8457043a 0x80c0ff87bf0d36 0x19b4165818b0d62)) (q (w 0x16bc087856f0032 0x12440f981c30212 0x1174357810300ba 0x17ec07184610d56) (w 0x19fa0c5c6310c2e 0x1c341c6818b08c6 0x1520c5c6310bf6 0xd4c11082b1034a))) (q (q (w 0x15416e86b280ab 0xcf42768489093e 0x1c8435580cf050a 0x30c04e81030cfe) (w 0x740a0806f03ca 0x15bc08485af0316 0x175c3278699021e 0x4342c780190cda)) (q (w 0x7630b86310bf6 0x30e35982210b5d 0x1d320c5c00b0b29 0x117416d412d825a) (w 0x2c405b84b8831b 0x89602e82a283cb 0x2c01680690f5d 0x1a634a824f04ce))))) (q (q (q (q (w 0x14fa11ec84f0d19 0x187c169824f877a 0xec42ce80b50786 0x15fc0478602816b) (w 0x1f3c301408f8b36 0x17fc37d83c30a92 0xa141a98771066e 0x119c2fe859b0e46)) (q (w 0xb41c8856684e3 0x50c1b282670052 0xd4c13d851e84eb 0x18642ce80b5050a) (w 0xb2c1c4827104ea 0x181a05ac2fd081e 0x8fc31a4045808a 0x2bc23681f304da))) (q (q (w 0x14442448549045e 0x167c3e687f30a32 0x1c7c0b1816f0c66 0x12c036818d0342) (w 0xcd405b80a90246 0x50c1c483fb06fa 0x106438140af88ce 0xb9a057c389015e)) (q (w 0x2be02280af0706 0x2bc0c6c55d0c01 0x1f0c0e08702815f 0x1d9c27d802d0ef2) (w 0xd940a182670252 0x1ef2094c6ed072e 0x74c425423f8036 0x1de40ce870303a7)))) (q (q (q (w 0x1d9c27d8029005a 0x1bb41cb823f04ce 0x2bc0c6814306ca 0x8fc13a4029808a) (w 0x264192808e808b 0x7f421c85ff0a4a 0x103c2fe82710ee2 0x166c1a985f10596)) (q (w 0x1184057c4670e46 0x103c02285eb0116 0x1d9c13341fd8052 0x75c1374277875e) (w 0xea405487d3049a 0x118413880af0872 0x17ac2f882cb03fa 0x2be014840f008a))) (q (q (w 0xc4c1938329011d 0xa143c280830bea 0x157c3d4859b06a6 0x51c234805d008e) (w 0x6c05d883503de 0x103c02285eb015e 0x1ec42f540478052 0x23e014840f008e)) (q (w 0x68431c83950331 0x122429e822f0736 0xb2c0d785370a62 0x7cc16d86270b06) (w 0xe240dd85dd0116 0x48a057c467081e 0x2bc37187bf00de 0x8fc0dd881b0bba)))))) (q (q (q (q (w 0x9041c4808f0286 0x11e014840f008e 0xe2430680b50871 0x2640868029081e) (w 0x186c02e87850c22 0xd4c0358561012a 0x17a423086190b3a 0x23e02384670c0e)) (q (w 0xc4c193824f0c3d 0x1844086808f0106 0x17403585610f0a 0xa142ce83530052) (w 0x181c2f484610c32 0x181c2f48369008e 0x1984133408f808e 0xebc0cf802d02de))) (q (q (w 0x187c1de8074805b 0xea418481de80eb 0x83c19386108133 0x2641d382af0616) (w 0x20ac0d0807500ca 0x6c05980ab0b82 0x8841a9839d066a 0x4f40a286190b3a)) (q (w 0xe2404780ff005a 0x182c014840f08c2 0xb602385e90c0e 0x1bec3f285490b51) (w 0x1dc419b82570c36 0xb430682cb0e2e 0xe24142808f013e 0xd4c11084610c32)))) (q (w 0x103c02386070b3a 0xf430c40298052 0x18442b08461068e 0x16fc3048109020e) (w 0xa40778607005b 0x7b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,8412526041763293757582),(8,96768768565387),(9,1026919682631073931),(10,132502896615563),(11,1035928528602734689),(12,118210050842799),(13,1761465),(14,126458937917542),(16,2170458015767001618017828829634576),(17,968382784086392978),(18,1080966727188471920),(19,101167351849095),(20,127004063015003),(21,73450729886136926427529366),(22,6899902025019605868572),(24,3122240455364105195389349438561857214248787978),(25,3394610782213591580686),(26,9150620989089882620001),(28,53332153016342),(30,127005807845467),(34,1089998118584770735),(36,34760011924706101771714630),(37,96768768655499),(38,8707921675161204768911),(39,199027308986435),(40,1089990971020664967),(42,3568505813304937789164920678814227481449603078),(43,85837127803408787347546131),(44,1121499123834839191),(45,40213893525861085607136952157747953686),(50,9187568539678109270162),(51,1121530462735098040),(52,8929264580849372061862),(56,73148498570861897797746822),(59,873798944769106058),(60,56220622177365494608887895),(61,34760196396652087829258262),(62,9335174021313803460781),(63,1053968768856645731),(65,65289927034732198289293326),(67,9298280541962477576307),(69,1515673),(70,98416358219918),(73,329429556983314167756427346892381201023123),(74,4612194984015327109137),(75,6899906541816393212058),(77,8486344547653704138899),(78,8670811988390866763918),(83,100617461899411),(86,202317723697169),(92,7932942225992777425031),(94,96218677297287),(97,1135033560404377661),(98,136905573728361),(99,436897547064320014),(100,1914121657766395974),(101,1135030266030686301),(111,6899906537418346700947),(112,1876187),(114,1121528813467541680),(118,72846414644858892733243558),(122,1008926175781945437),(124,102816082608267),(128,8892357563211104788655),(137,80273610948643),(138,161630893957126),(139,1504264402646474766),(140,168228769128466),(141,8486470650642897944723),(142,873790146729820294),(143,873792345753075846),(144,9187573047676252905653),(145,124804368777350),(146,14905419600110310195234),(147,20771560755870332929125839613823615010),(148,73450766955281952189898927),(150,131953543487632),(151,76171219020309195453202601),(152,5313225302011751407632),(153,1612345298024603689),(154,8929192508411927126171),(156,277331515939597768003812868140),(159,8929264565456276480169),(164,120409006760070),(165,8486322025257252274310),(166,1053968769125081187),(168,15053083657681976754216),(169,100617193595030),(172,75264635363083714307678375),(174,1121499123901980838),(175,6774589757921594606744053917958161),(178,163830185680906),(179,100615649869959),(187,1008923975953350745),(188,1053944578930204810),(190,75264524556531677361733805),(193,14905419602859089215513),(194,103915594293390),(195,1062978720112394410),(196,8744810635517526139046),(197,8929061901823173116039),(198,1425522),(205,1058442131310518414),(212,842269349196734606),(214,824254950418817166),(215,111834013960417611940257874),(217,16980328538),(218,75264487681039784630943883),(219,100617059254407),(221,129204361674891),(228,1089973376486105234),(233,8412548561960789434536),(234,103916131229862),(236,1121515066753458342),(238,12483534864),(242,824244503850336284),(253,297135834677144667480610062360),(259,9335137971074227364009),(260,2072690),(261,9298280542513307295960),(262,3449203),(264,12618090917005437362198),(265,1053944579802652841),(269,3247018815225808371782),(271,35063091988392191936053318),(273,122407429003680743806222365),(274,183628039061574),(275,68915745429563624255717533),(285,100953940049995807582715918),(286,8486511163792654278743),(287,127008022913199),(290,14942313105852063088706),(291,1085468127255666827),(292,827016490278295077665666449422),(305,7504776309786915115847247598993426),(306,34760011924705551143452694),(307,1040455773099180166),(308,13356005721448725102683),(310,136351925338169),(313,8264929560728911937686),(314,8929264587448522301615),(315,8523413693229692280998),(316,8892123369431062618246),(318,70427898891316682393043092),(324,118209245298823),(325,8302021236950171861131),(326,128657491853515),(327,4464621029226963402777),(328,128656552321162),(331,599233709661055685143284088846),(332,74962293182692814099144904),(333,623996742093032377854448730280),(334,1117010367815549017),(341,15053052125886106181698),(342,32342381646398030214414350),(349,111829881547431942942285874),(351,15705358563),(352,1085468127255675049),(356,37783396492987540009615416),(363,74959009283906837427200087),(364,116010826260627),(365,138550948626493),(367,75264192587205291147804856),(368,4169428084752198066258),(374,1589827299149742094),(376,34760196392146838866862102),(381,8633995072432229269654),(387,100615448510550),(390,12765561280205473161227),(392,8486470663287348846742),(396,508960090112966670),(400,873801144329429145),(402,1117015867252736089),(405,1121530462063755417),(407,9187505493132019597506),(409,58639802162356030840946826),(418,1121496924475957398),(420,436899746356011022),(426,34760417753075723381899278),(428,8634085150470546735193),(433,102814740168732),(435,8633778873259755880545),(437,264950301826009187028717723728),(442,599232500181689616621871988886),(443,100616992120970),(448,126457864577158),(450,5111783787408652625982233968566452),(451,16242229475),(452,16242262243),(453,1612416766616199206),(454,1035908187906162790),(455,2454431560583041301546289728946210),(456,842269348727013518),(457,297140974714950986839901093940),(477,35365102064323975211974666),(479,1558304301117038618),(486,8929233021562488823895),(487,12765664862997775466522),(488,1103514963975757970),(502,247615514018863101733507317766),(503,968374534997622918),(506,6899870505321786163334),(507,824256600088952967),(508,596758131740044746872449204366),(509,133602945056915),(511,8929174493463661822102),(512,12765664862996902658067),(513,7969961814929763066010),(521,45338961468627338333454423),(531,16617195862012337758510131421466779666),(533,2435168399753973153798),(536,1139547609419407541),(542,193520556802065),(547,34760233285634986286137366),(565,508963939007823920),(568,599228872333896224760591335446),(570,14351864145614343323654),(573,14647012050793696149510),(574,14315123789751604543522),(575,14942159955973048975366),(576,15089733908562725388294),(577,1089973376687325319),(578,37783396497491139636985912),(579,3481969),(580,3547457),(581,37782916774058281973399612),(582,19948530528354027813552134),(584,102816686727315),(586,3547417),(588,284758551601751306392154980378),(589,3350811),(590,3514653),(591,3547421),(592,3689583026114675408906),(593,95667310641286),(594,3219763),(595,120409073827982),(597,3350823),(598,1089951383434608754),(600,6899870505321450553478),(602,19949194714727321077628934),(603,8892294512816187367510),(608,3449209),(609,136904768463029),(611,1252084810592174086),(612,15052993570294320398402),(616,3481935),(617,3514703),(619,3383639),(621,1121523865262686420),(623,3514711),(626,3416411),(629,3514715),(631,1053922586415644778),(636,193521630584924),(642,3449191),(643,3481959),(649,3416427),(650,32342381650910976496189482),(653,34760602292582301121052759),(654,12322906983029065572432),(656,8633913992245169733770),(659,3948044635120968810538),(663,1616856045618741298),(673,8412728729038447247554),(677,3416445),(678,453139858034552657618440110166),(683,132502963200105),(686,1990830),(691,1089998115900416135),(702,684627416971264024),(707,102266662387880),(716,10334953487),(723,940910601334199779885021052988),(726,981886983818403975),(731,968374536943911051),(732,96768768655495),(734,10067492891),(736,100065357152390),(738,102264380407942),(742,2819502548305685706285523610517510),(744,981864992377716826),(745,1008886590141939808),(746,101167352160403),(750,124806851911818),(751,37783212016548399215509552),(753,1035946124077252742),(754,8929061902373466005673),(755,1134987379708313724),(759,1135033558256771143),(800,990912324880195659),(803,963872585040011353),(813,1099011911687364691),(829,873798944500670602),(836,1089950282312065105),(850,1089970077414260850),(851,36574175471422336863240214),(869,196819561537603),(870,3383655),(871,3088753),(873,4169428084752198066198),(879,35063091961364546388115530),(881,1058448728514674830),(884,118209782169742),(885,3039567),(889,1134987380043858044),(890,8412544060559849750675),(892,3514721),(893,3383643),(894,3579082731499056414794),(895,3449175),(897,1040432131183337622),(900,102814740168794),(901,96217603424395),(902,102816082477195),(903,14430003350),(904,3383631),(907,27808651550416138681237526),(908,34760011924706101771681818),(909,2941271),(911,1040432130981970062),(912,8929260079443331440723),(913,138550143320125),(914,15503745190),(916,1117015867253014617),(918,7158165463547801387146),(920,3579078226249221644314),(922,3416435),(923,34760565381070958495154214),(924,7158160955548516860042),(925,3481963),(926,96218677321870),(929,14020088508102268911676),(932,13577366650333239574576),(933,100615649910926),(936,136351858401432),(937,4543799527835667981839947006664718),(938,13872496542762007986201),(939,1504258905759424519),(943,3579082731499056414746),(945,436897547735875654),(949,14429905074),(952,37783101309053563839332412),(956,1040455771153162409),(958,1094498968359288949),(961,7302553858654636807934968194465862),(962,3948040131521340907534),(963,14429831319),(967,1612416770911297634),(968,1026919682631073959),(971,1925294),(973,842268795951030387),(974,12550783066),(977,4612208489316382900253),(979,101716571013289),(980,12550783082),(981,1117025760709681269),(982,1094477526137757862),(983,8929061901822569136274),(985,136905573728345),(988,1040432681274720431),(990,1040449723772100783),(991,842273746773524627),(994,12618090917005437370455),(998,981886983818158173),(999,14020088512500852293692),(1001,12282380441),(1005,12322934004626560786446),(1007,12618090910408166268998),(1011,103372086837130242600665175),(1015,118209715036298),(1016,1085463728604979342),(1017,1630361895557619754),(1018,1914088672081961002),(1020,102816552280198),(1022,188030850195478),(1023,873796744135131270),(1026,70730278001252019729547402),(1029,108208048433037489554079782),(1030,7158178974896976429231),(1031,32342566145363964701524006),(1032,1035946125889290383),(1034,1062951778452643857),(1035,132502896590993),(1036,1080981564823355473),(1037,873799495061913738),(1038,1504258906229702670),(1039,1657386792259026961),(1041,1058442681200550027),(1042,202317723664401),(1045,102816149790859),(1046,4464621029226963206169),(1058,3948040130967424344078),(1065,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872408,get4 s1872408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1174023c3890089 0x1bc290407588c2 0x1fc42b1408f8246 0xa9415580610c6a) (w 0x123424d825f053e 0x134c27583bf01aa 0x1fcc16382cd0a2e 0x1b438f81630a4e)) (q (w 0x4a41be808f0076 0x18cc023828507f6 0x188c31685c30286 0x4a2047c23f0c4e) (w 0x28c18240998706 0xce4143848d04be 0x14d426f84eb066e 0x177409181af0102))) (q (q (w 0x18dc02285670596 0x206c04585830132 0x188c313808f0376 0x8fc39280750b86) (w 0x1232022c0ef0286 0x1d7c05080a3050e 0x1ee165807b0dfa 0x4242fa81770df9)) (q (w 0x23e14285f10596 0x1742fa83490abd 0x23c3748109020e 0x17f4142855d0c02) (w 0x17ac06d81050f2e 0x5dc03d4045808a 0x117430081090bea 0x15fc2dd85ed01de)))) (q (q (q (w 0x23e2f885eb020a 0x11601e80450051 0x18aa055c1090be9 0x2ac03a80af8212) (w 0xa401e8045068e 0x7c40a981d28053 0x67c0ce803d8e5a 0x1bc0a086250c5e)) (q (w 0x35c06c85c5016e 0x1d2c0b385c4808b 0xbb41b74075808a 0x2bc059c347056e) (w 0x1bc2b185e30c4e 0x18c403a805d00d6 0x1e203ac6070052 0x41438581070c8e))) (q (q (w 0x42431585b70c4e 0x18c4303804500ea 0xd402d40458052 0x6e402c8461064a) (w 0x94c1464035813e 0x67c39e80530f22 0x118410e822901ee 0x1174082870b006a)) (q (w 0x1b40b78109012e 0xd600c80db0012 0x1c5c1a381090ba5 0x13bc12e82cb050a) (w 0x2c405b8307095a 0x37c3c84053813e 0xc941a281ff032a 0x1d4c0e184910f7e))))) (q (q (q (q (w 0x1a3c33386930d16 0x166037805d0ba6 0x159402dc31b00f5 0x2cc2ba85590ab6) (w 0x1e142b44075868e 0x1641a380750cde 0x41c081805d0212 0xcd422e846100a6)) (q (w 0x36c082801901de 0xcd40148045006a 0x114077802c806b 0x16c22e86ae805b) (w 0x163c084868d068e 0x19b432785d7020a 0x1140168019006a 0x1bf2016c02901de))) (q (q (w 0x97c2e640358636 0x2dc132838d04b2 0x1a3400e809f0162 0x15c2368423006a) (w 0x13b437d849f0a92 0x163c245833707ca 0x1c841908353050a 0x30c2d786af0d56)) (q (w 0x193c34c85d70ca2 0xb401483350cda 0x118422e84670032 0xcc2cc8716806b) (w 0x11bc2ab83a2808b 0x152c28281370326 0x133426787bf004a 0x15d415284ad012a)))) (q (q (q (w 0x40c087805d00de 0xe4a029c2210e1a 0xc0c0fc83e5063a 0x1bfc117846f08da) (w 0x133426784890a96 0x8ac0e5815f09aa 0x15d40f4821d030a 0x20ac087819f0342)) (q (w 0x2dc256806d02de 0x1784029809f0162 0x8dc16582c70d46 0xb42338285008a) (w 0x974110835308ba 0x3141d14053806a 0x4dc0f3841d0d72 0x152c0cf846d0f9e))) (q (q (w 0x1364036816f0a0e 0x2dc18284ef09ba 0x16612e809f0162 0x45c237831d0271) (w 0x1254268854b0062 0xc1427084dd09b2 0xc74159835480b7 0x5ec02d80a307da)) (q (w 0x76c049879105ca 0x1efc09d8195043a 0x7cc27780810386 0xccc02e806f0ae2) (w 0x1643868103021e 0xb2c0228281050e 0x194c34e869f0d6e 0x97402986550bb6)))))) (q (q (q (q (q (w 0x117400c802d066a 0x8841a9803508c2 0x6941174053817e 0x4c402b82630266) (w 0x122424f8507041a 0x13b427484e7102e 0x122c012816302fe 0xd4c3b88515066e)) (q (w 0x16e142837f0442 0x1d60cc878f0811 0x7842d381371015 0x8742a581d503b6) (w 0x12dc11781bd0976 0xf5c1f080750342 0x19cc1bf85070e76 0x98440740758032))) (q (q (w 0x11f4250813708ea 0x69406984250332 0x8bc1df846d0342 0x1d425e84e90aa2) (w 0x172c31e86690442 0xd422e867306fe 0xd4c04a8025050a 0x118423380190cde)) (q (w 0x85c33d854c80f3 0x68c117407b82de 0x117403a8079097a 0x1ec1428221006a) (w 0xd4c04a80250c7e 0x118423380190cde 0xf5c1f384a080eb 0xe8428185130fe6)))) (q (q (q (w 0x4dc10e84c30762 0x12dc0ae803b037a 0x124440686750e5a 0x7cc0fc81f503ee) (w 0xd4c04a802500ea 0x16c168828506fe 0x19a42e584610cde 0x1ec22e8673006a)) (q (w 0xc842c480190c7e 0x16e00c863f0ad2 0x1d616582850089 0x15ea03cc5930b22) (w 0x1e0a03cc07906a6 0x1434289850504d2 0xa9412284cd099e 0x104c02e831d063e))) (q (q (w 0xd2c1a7837f0206 0xa1412e82cb008a 0x67c06484dc8103 0x79407f830502de) (w 0xb2c1bf8081013e 0x16c42d585a10b6a 0xb412e807900a6 0x43401a846108ba)) (q (w 0x14c02d85a480a7 0x14e00c802d021e 0x1cc40b88190041 0x19bc333805b00f6) (w 0x169431e85cb0c7e 0x14c06584610032 0x16e19a802d08ce 0x1e8c0e582a90725))))) (q (q (q (q (w 0x1a940108039002e 0xb1c34985e1079a 0xa140228265046e 0xbc2010c2210052) (w 0x8434786b706b2 0x6b4085809f016e 0x1cc03581030352 0x32c230845d0032)) (q (w 0xcd4016846700a6 0x8601a805b04ba 0xc84165805904e5 0x118422e86550d6e) (w 0x119c02980cb006a 0xe602d8335005a 0x1a2419083cd06d5 0x11416586930cba))) (q (q (w 0x8840108039050a 0x119c02980cb08ba 0x16c12e8335005a 0x1d42da4021806a) (w 0x16c12e80210b62 0x119c19a80530196 0xd4230845d005a 0xd8c0f283f68043)) (q (w 0x5041fa403981ce 0x974132405383e2 0x12b4142830700b3 0x14c04f80b709de) (w 0x39c10c803906a6 0x118401a802101c6 0x1832010c02d08ba 0xbc1d2802304ba)))) (q (q (q (w 0x13a42838391026e 0x118430c807f077e 0xd4c01486170c3a 0x38c067802d0b3a) (w 0x117401080fd0ff2 0xc9c3d586de8047 0x18344088083058a 0x184408685810102)) (q (w 0x1740358561108a 0x186403f82850206 0x8c22e861d08c2 0xa430b86090c26) (w 0xb4010859d06a6 0x240b7814a8047 0x1fbc306402f81fe 0xa1422e861d00b2))) (q (q (w 0x27c01784610c32 0x185c2ce83530046 0x8601680290042 0x9b420d841d0909) (w 0x704162829d0c72 0x3402284710242 0x189c123801504ba 0x2a407d80ff00ee)) (q (w 0x181c19a809f0176 0x1192011c6250c5e 0x8bc086826d0242 0x13b41b384890c56) (w 0x441df81a10362 0x54006870b019e 0xcd4004806d048e 0xf4c16d862f0c0e))))))) (q (q (q (q (q (q (w 0xdfc1c783928013 0x74414a818104d6 0xe8c237846d05d2 0x3c4079851d074a) (w 0x127c26885070a92 0xefc27684e90df6 0x178c31385bd04ba 0x18c429081370282)) (q (w 0x461e986230b86 0x18dc23681c70ef9 0x133416282cb0a96 0x189c12e82a50066) (w 0x17403785e30b8a 0x18c401180090022 0xcd43e6859f0c0e 0xb4233802105b6))) (q (q (w 0xa41e982bf050a 0x43c27c862a8013 0x2542a985630df2 0x167c00486350e86) (w 0x8416d83350f9a 0x11fa004c02d08ce 0x1540fa812501a6 0x1d5c11783b707d6)) (q (w 0x69c40f80ad00ae 0x4342b185830572 0x1be427c862b021e 0x122424f8711090e) (w 0x15542a485510aa6 0x46311862d0b86 0xedc26484290249 0x60c1174023876a)))) (q (q (q (w 0x8c412852b0912 0x8e0d3847f0902 0x1d5c01182870619 0x127426984eb00ae) (w 0x31413640238572 0x14a4117881f03e6 0x160c0d38023097e 0x170c087810d0ac6)) (q (w 0xfac1f486230c5a 0x44236841d08de 0xedc0e781fa8047 0x207c05f822f0766) (w 0x170c2b18111034e 0x49c19b402f8c5a 0x11ac13f83b5076e 0x208c0b981a1030e))) (q (q (w 0x18e40ff86f50e5a 0x161c2c181cb051e 0x1ac0cd810b035a 0x122437d8487005e) (w 0xad427e84f109ee 0xfac011862b09f2 0x44237846d07c2 0x170c30380290c62)) (q (w 0x167c312862f0c46 0x119c16d83350f9a 0x840048633005a 0xe9432d86368023) (w 0x135c36687df05fe 0x6fc12e836d09e2 0x178c2e286270c8e 0x161c0b981370282))))) (q (q (q (q (w 0x1fc408581ad0c56 0x1ac087819b102e 0x6c03340238c62 0x19ec0c8803c805f) (w 0x6ac1ef86f502e6 0x1241f8840b04fe 0x1134189832f06f2 0x102a019c4590bca)) (q (w 0x5ac0d583f3009a 0x7fc101858707f2 0xbc313825d0066 0x18dc1c3841f0c72) (w 0x181c014863108b2 0xb43e686250c5e 0x18d40048633066a 0xbe20e80210022))) (q (q (w 0xcac225838b0c4d 0x5c31c40338116 0x7bc09b81410066 0x2a4045841d0c62) (w 0xadc1b784f10d9a 0x158c017862b0222 0x181c014841d0046 0x18cc19a802d0f9a)) (q (w 0x8400886350012 0x8e086829c802f 0x42c315843d0ac5 0x16b41c0402f821a) (w 0x2ec201830f081a 0x189c18983b10036 0x1d54242843f0342 0x181c31c826d045e)))) (q (q (q (w 0x160c23382db0f9a 0xc4404880648067 0xd600d80bb0ed6 0xc741828427066d) (w 0x9743e282cb062a 0x116431b80350c4e 0x170c3038631066a 0x160c02b80330c5a)) (q (w 0x1bec37c84c1005e 0x153c244849f09ae 0x11b42aa85490aa6 0x18cc0088635002e) (w 0x1f342cf80290012 0x119c01082db066a 0x3041824009805a 0x139c24f86ff01e2))) (q (q (w 0xb2c38c833909da 0xb2c18885f08023 0x96c1124017858a 0x33c06883ed0206) (w 0x108c00b8339066e 0x1bec2a5875708da 0xdbc27884f30e22 0x42c2fa855f056e)) (q (w 0x2a40158601021a 0xa42fd85e90116 0x1c8c2dd85f70bd6 0x242cd835308ce) (w 0x17c439b87a88043 0x9c0dc813700e2 0x5c0f681ef0136 0x17ec2f483350206)))))) (q (q (q (q (q (w 0x1ea200bc40f0bd6 0x9741658045050a 0x17ac2fd87870be2 0xa4004859b06a6) (w 0x17c404087a8804f 0x17ec01380170036 0x17b42fb85eb0052 0x63400480210afe)) (q (w 0x240c640178012 0x4612e8010804f 0x442f8801b0171 0x38c07384a3004e) (w 0x842bf8017019e 0x119c2cd872306a6 0x17ac01485fb0bd2 0x14437440118012))) (q (q (w 0x17c405d811b00e2 0x63420785eb0bd2 0x241a380aa802f 0x5c17e808f0022) (w 0x242f5801101b6 0x2f2004c3350052 0x243624011828a 0x18dc23184570d0a)) (q (w 0x82013c45b0043 0xc7c343402988ba 0xc0c18282cb0b16 0xbe0358102805b) (w 0x722019c0090c75 0x103c1c44035881e 0xf620c80208073 0xf42024c1c50041)))) (q (q (q (w 0x103c3d7404d881e 0x156207820a80a3 0xa5a02bc7ad0041 0x103c3f34059881e) (w 0x196207838480b7 0x4fa033c40f06e9 0x103c2f24075881e 0x1e6207813480ef)) (q (w 0x1c203dc40f07fd 0x103c2414071881e 0xae015802080ff 0x11a040c0990041) (w 0x103c0c54047881e 0x23e20782748107 0x82034c40f00d1 0x42c01b402187f6))) (q (q (w 0x21400580cd02ae 0x9f2005c1e30112 0x113c01a800b010a 0x7c2005c2050862) (w 0x188201ac0b1011a 0x4ba01bc60f0012 0x2435d40898256 0x115c2f3408d8d02)) (q (w 0x1702048c7090012 0x118c01b409387de 0x6404ac457006f 0x1c3c385811c812f) (w 0x242f940998512 0x28e231809b8c0a 0xcc31440ab88ae 0x2b601382090067))))) (q (q (q (q (w 0x11540d940af8052 0x2d615a87628167 0x100205cc1cd0969 0x85438f40bd81a2) (w 0x1b8c01c40c18e06 0x4409182668187 0xa14277401182e2 0x33c0718709079e)) (q (w 0x99c2308038818b 0x50c01b403980de 0x23a01bc4570072 0xdc04a81430186) (w 0x1aa201cc4570146 0x38433e800908ae 0x30e12a80a38c5e 0x150a009c0a30025))) (q (q (w 0x28c00640c98146 0x32e0518226801b 0xb7a068c0a30f21 0x28c08040d38146) (w 0x226044829a8147 0x188a06ac4610c45 0xc842c240d78052 0x17b431182310636)) (q (w 0xf6c32940d98c12 0x1cec40b816302e2 0xadc26e86570aca 0x36410d82ff016a) (w 0x188c2f680190c7a 0x8dc11c82350466 0x36608686450c12 0x108425484a50231)))) (q (q (q (w 0x104420b814f022a 0x141c39a83a50d96 0xc7c17f84dd09b2 0x6431e80d90b0a) (w 0x8e4119864f0c46 0x182411b80050002 0x1606b865f0bda 0x17b406b80d5008d)) (q (w 0x1600280d58c12 0xe94365814f0229 0x600082390466 0x53c25583fd02a1) (w 0xa7c1d28001009e 0x14cc26885070e76 0x8d4119821f0822 0x35c12182370472))) (q (q (w 0x105c0a783ba8003 0xe94365804f07b6 0x1364283873b0e6a 0x8e411a823309ba) (w 0x35c11b80030c92 0x14c08140038ca6 0x105c15281b900ba 0x141c284853309a6)) (q (w 0xc4c22483b1073e 0xc3fe82ff013e 0x18f42308001083a 0x8cc06a80190c9e) (w 0x35c11b8239046a 0x188c304843b0bda 0x9431a4001800a 0x114c02340038bfe)))))))) (q (q (q (q (q (q (q (w 0x162f586070412 0x66315810f0ac5 0x1fcc05e817f0855 0x18402f82850a36) (w 0x158c319814d00b2 0x42408784530b3e 0x1cec19a803305fa 0x1f1426c84e509ba)) (q (w 0x3d2012c0010c62 0xdc41b682b703ba 0x135c27880250c56 0x9631883350f8a) (w 0x4dc1d2845f0299 0xadc2b1806b0fe2 0x135c28384f106e2 0x13e2f5863109ba))) (q (q (w 0x1fc401781410291 0x1662f5860700d6 0x37424984c70221 0x17400f8103000e) (w 0x1642b180c700be 0xbfc18182cf013e 0x9742e1862b009e 0xb22027c0010c62)) (q (w 0x52202cc63b05b6 0x18a430381030106 0xaf4069405f8bd6 0xc420381f304da) (w 0xf6c1ec828307c2 0xec409b819f02c6 0x141c39d839f074a 0x1374319814d092a)))) (q (q (q (w 0xc0c01d845f09c2 0x181c02f809f0e72 0x974312862d0b86 0x4242cf85eb0c62) (w 0x4342c1810f0ac6 0xc60008629009e 0x137c152864105fd 0x39428480c909a6)) (q (w 0x189409b8193074a 0xee02e85eb04ba 0x32415e82fb067d 0x7fc05180e501da) (w 0xec0f781f100f6 0x1894303845f029a 0xa6201dc5eb0c62 0x17e148824b057a))) (q (q (w 0x162030c07b067d 0x22202cc34106b6 0x115416c81930ea2 0x181c02f833f00c2) (w 0x17ac037806d0b8a 0x18e4136805908be 0xc407e80ff0076 0x18a40278109021a)) (q (w 0x110c36788248063 0xee31c826d0766 0x122411780b305b5 0x2cc31d404f8a56) (w 0xae40d3804f0e92 0x181c22f86330006 0x10740ac404f8c52 0x4b42ef872d0096))))) (q (q (q (q (w 0x18ec03283e30baa 0x13c0f9822d0166 0xae401d845f0c66 0x43c0868563034e) (w 0x18c431285eb0212 0x9401880030c52 0x2fc088404f8c0e 0x37403180a500e6)) (q (w 0x1c081848f0926 0x27c00f804108f6 0x1b4c05a82cf00ba 0x13c31582e10632) (w 0x9431480310006 0x18c42e1860704ba 0x3a404c40078002 0x6fc0f7809300e2))) (q (q (w 0x1dac00d808300ce 0x962f586070176 0xe92011c0230e51 0x4dc0dc841d0a5e) (w 0x1060f781ed089a 0x18d41bd835702f9 0x134c40e87db054e 0x4dc0c983a50a12)) (q (w 0x17412e86250bd6 0x6840c48814809f 0x1224269822f103a 0x1662f5850b0a12) (w 0x136c02a82511009 0xb6c02c839f0762 0x161c027807b08aa 0x53402081f303fe)))) (q (q (q (w 0x18c412e810908be 0xbc2b1870b0626 0x20c0a4810300ba 0x9431380070046) (w 0x192020c6070bd6 0x3340c9800b04f2 0x814053808503de 0x10431586470fa6)) (q (w 0xbc081870b0b8a 0xc4c2f580830292 0x9431380070046 0x10cc2c3402f8c0e) (w 0x115404380150186 0x147c14588250c6a 0x113436683b1009a 0x4dc0f383a5089e))) (q (q (w 0x189c12e86250bd6 0x2dc05885c501f6 0x10608785630c0e 0x7642c380150369) (w 0x18ac0a6810f0082 0x2a42e2864708be 0x17ac01780b1016e 0x1c01183130c62)) (q (w 0x5630380250c4e 0x3fc2e28169032d 0xbe2f586070162 0x17415d86eb0549) (w 0x1440f880350372 0x181c12e807f005e 0x88c257402f850a 0x33c0218165008a)))))) (q (q (q (q (q (w 0xbc09b8499101e 0x1f42cf8583063a 0x9743168109021a 0xa140bd82cb0626) (w 0x2c0f7402f8002 0x191c3e982050152 0x18cc0a6802f0c56 0xcc218858708a6)) (q (w 0xc4c01180150c52 0x181c0128627000e 0xca003c0ad0c62 0x2e0038027000a) (w 0x1400ac45f0065 0x181c003800b008e 0xf413b40058bd6 0x11c10987b90f7a))) (q (q (w 0x142f586070276 0x1de41ee87a6800f 0x189400381bb1036 0x181c2f580050276) (w 0x80c03b80ac8017 0x8e2f58607000a 0x189c14e86a70005 0x2a405d824704da)) (q (w 0x18940f7881b013e 0x17ac30380050276 0x9e31880258c72 0x66416803b0031) (w 0x18c416580310006 0xa742c181f30c72 0x189c00286070402 0x18e2017c0270036)))) (q (q (q (w 0x47a00cc5830032 0x189416082470b72 0x17ac30380050276 0xc400c80028063) (w 0x56c14e802f0042 0x9c0f982010036 0x4ec00586310046 0x2e2f58607000a)) (q (w 0x1bc02580210b89 0x1409d815b033a 0x45a00cc5eb0c0e 0x6bc12b853309a2) (w 0xec3188267075a 0x1ac00c867b0ac6 0x674025805d00de 0x56c0b0829d0f4e))) (q (q (w 0x189410182010036 0xc2f580050276 0x20400340038c0e 0x181c00287bd00ea) (w 0x8c01240078bd6 0xc003c0070c62 0x81c00a40038016 0xb041238179000e)) (q (w 0x4ac2f586070006 0x160558003800a 0x50c02381bb0021 0xa400180050922) (w 0x118c00140078006 0x1c04b80aa8017 0x118c00b40078006 0x25c0f7802b00f2))))) (q (q (q (q (w 0x1c00182fd0176 0x5622b80028023 0x26a00bc4a70005 0x1fd42f9401988ae) (w 0xb2c321402189ba 0x12427784630e6e 0x194423081370372 0x7bc0f6800f0c7e)) (q (w 0x44003870d0666 0x3e00180050922 0x8e1d2871b0421 0x118c12e837f0c86) (w 0xe3439684ef0052 0x2dc04f8491060e 0xc0028461026e 0x8a012c007001e))) (q (q (w 0x19dc2f786b306fe 0x1ecc01640238012 0xe9428484df0606 0x19fc332837f04ba) (w 0x61400681e10046 0x118c014821d011a 0x940b7806d08ae 0x44003800308c2)) (q (w 0x4ec09b80a9013e 0x3600781e9000a 0x97416584990ca9 0xe3439684610052) (w 0x33c0738709060e 0x12440038137001a 0x3c05b8003000a 0xdfc2238642801b)))) (q (q (q (w 0x118416b865508c6 0x12443ff8307071a 0x3c05480b7013e 0x1c001805702ba) (w 0x3e400681eb0372 0x1e0028003001a 0x38c07380b70121 0x28405c400d8006)) (q (w 0xaec208801f007e 0x83415287f3060a 0x139c268873b0dfe 0xb2c142837f09d2) (w 0x44c2be84ef018a 0xc07180e70e12 0xe42000c00104ba 0x4001814100de))) (q (q (w 0xc003808b08c2 0x1240294001801a 0x6001800d0002 0x3ac00080190005) (w 0x3ac00c40018006 0x1cc4346400d8006 0x19fc2d7801d050a 0x1bc04e80c10d56)) (q (w 0x36c07580cf016e 0x23c1c6400f8006 0x39c003801b0246 0x8f2008c00301c6) (w 0x1bc00780c1003a 0xc0068011016e 0xa400080070116 0x5433b40018006))))))) (q (q (q (q (w 0x3ac00086650012 0x6003801b0006 0x2433b400d836e 0xc231866508ae) (w 0xab2007c0070036 0x118c2e88011850a 0x13bc1c6837f04ba 0x214c0b1800f0006)) (q (w 0x1c00d805d006e 0xc0b8816f001a 0x242e84015815e 0x118c05885e70013) (w 0x4001810308ae 0xc006816f002a 0x6c01c8028802b 0x8200cc003000e))) (q (q (w 0xa400b805b06fe 0x5e2fd800f0006 0x14f43aa879b0051 0x5c04f830309ae) (w 0xc7c00c85fb04ba 0x15fc0b1800f03e6 0x5d42fe80070116 0x4a00bc0150006)) (q (w 0x5c301820303fe 0x54003800302da 0x4c1bb81028027 0x1e72009c0150002) (w 0x58c2fe837f0022 0x54009802900ba 0x46007825d0006 0xa4003801b00d1)))) (q (q (q (w 0x118400840138006 0xc00a80130bf6 0x214c00486f28023 0x2c22b819f00da) (w 0xc0088005001a 0xa9c20582488013 0x134c152823b050a 0x9741bf83a50a12)) (q (w 0x344139818f003a 0x115c0ed80cb011a 0x6540c98463043a 0x12c4230805d00d6) (w 0x22c00d800d0286 0x78c0aa8137001e 0x1c00481e70052 0x25400280010006))) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h79 h80 h95 h96 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1428,(R (R Z2883 u55 55) u64 64),(R Z4031 u23 23)⟩,⟨Z406,(R u39 Z1854 39),Z3327,Z4128⟩,⟨(R u79 Z761 79),(R (R Z2193 u47 47) u59 59),Z3784,(R u79 Z761 79)⟩,⟨(R u18 Z1095 18),Z2511,(R Z3923 u27 27),(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z101 1),(R u32 Z1516 32),Z2969,(R Z4049 u27 27)⟩,⟨Z516,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3488,Z4146⟩,⟨(R u82 (R u65 Z864 65) 82),Z2242,Z3827,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R (R Z2616 u55 55) u59 59),Z3947,Z1182⟩⟩,⟨⟨(R u1 Z207 1),(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),Z4083⟩,⟨Z569,(R Z2059 u103 103),Z3619,Z4164⟩,⟨Z960,Z2329,Z3860,Z960⟩,⟨Z1265,Z2673,(R Z3984 u27 27),Z1265⟩⟩,⟨⟨(R u39 Z307 39),(R u39 Z1765 39),(R u127 (R u125 Z3165 125) 127),Z4100⟩,⟨Z652,Z2114,Z3724,Z652⟩,⟨(R u82 Z1011 82),Z2369,(R Z3901 u27 27),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),Z2753,Z4011,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1441 u96 96),(R (R Z2907 u119 119) u128 128),(R Z4036 u27 27)⟩,⟨(R u65 Z446 65),(R u39 Z1868 39),Z3339,Z4132⟩,⟨(R u80 (R u79 Z807 79) 80),Z2205,Z3791,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1109 82),Z2539,Z3929,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1534,Z2984,(R Z4055 u29 29)⟩,⟨(R u79 Z544 79),(R u39 Z2013 39),Z3500,Z4152⟩,⟨(R u82 Z903 82),Z2256,Z3831,(R u82 Z903 82)⟩,⟨Z1211,(R (R Z2641 u119 119) u123 123),Z3952,Z1211⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1732 98),(R (R Z3118 u123 123) u128 128),Z4087⟩,⟨Z607,Z2074,Z3641,Z607⟩,⟨Z966,Z2333,Z3873,Z966⟩,⟨Z1286,Z2690,Z3992,Z1286⟩⟩,⟨⟨(R u79 Z331 79),(R Z1795 u103 103),(R (R Z3198 u61 61) u64 64),Z4116⟩,⟨(R u79 Z659 79),(R u34 Z2137 34),Z3738,(R u79 Z659 79)⟩,⟨Z1052,Z2435,Z3907,Z1052⟩,⟨Z1381,Z2767,(R (R Z4017 u23 23) u27 27),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u125 Z1480 125),(R (R Z2933 u59 59) u61 61),(R Z4041 u27 27)⟩,⟨(R u65 Z452 65),(R Z1901 u103 103),Z3399,Z4137⟩,⟨(R (R u80 Z829 80) u96 96),(R (R Z2222 u111 111) u123 123),Z3801,(R (R u80 Z829 80) u96 96)⟩,⟨Z1156,(R u34 (R u18 Z2560 18) 34),Z3935,Z1156⟩⟩,⟨⟨Z146,Z1659,Z3004,(R Z4059 u29 29)⟩,⟨(R u79 Z550 79),(R u39 Z2017 39),Z3553,Z4156⟩,⟨(R u82 Z910 82),Z2271,Z3837,(R u82 Z910 82)⟩,⟨Z1218,Z2647,Z3956,Z1218⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),(R u127 (R u125 Z3151 125) 127),Z4092⟩,⟨Z625,Z2083,Z3684,Z625⟩,⟨(R u18 Z985 18),Z2338,Z3877,(R u18 Z985 18)⟩,⟨(R u18 Z1308 18),Z2699,Z3998,(R u18 Z1308 18)⟩⟩,⟨⟨(R Z349 u103 103),(R u98 Z1828 98),(R u125 Z3209 125),Z4120⟩,⟨(R Z694 u16 16),(R u98 Z2152 98),Z3758,(R Z694 u16 16)⟩,⟨Z1064,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3913,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),Z2782,(R Z4023 u23 23),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u125 Z1492 125),(R u125 Z2956 125),(R Z4045 u27 27)⟩,⟨Z472,(R u98 Z1937 98),Z3446,Z4141⟩,⟨(R u18 (R u1 Z838 1) 18),Z2229,Z3809,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),Z3942,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R u1 Z1669 1) 34),Z3017,(R Z4063 u29 29)⟩,⟨(R u79 Z556 79),(R u39 Z2021 39),Z3613,Z4160⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2299 u47 47) u61 61),Z3848,(R (R Z938 u23 23) u27 27)⟩,⟨Z1235,Z2655,Z3960,Z1235⟩⟩,⟨⟨Z276,(R u39 Z1751 39),(R u127 (R u125 Z3161 125) 127),Z4096⟩,⟨(R u79 Z646 79),Z2106,Z3718,(R u79 Z646 79)⟩,⟨(R u82 Z1000 82),Z2357,Z3895,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R (R Z2722 u55 55) u61 61),Z4006,(R u82 Z1323 82)⟩⟩,⟨⟨(R u80 Z381 80),(R u98 Z1838 98),Z3319,Z4124⟩,⟨Z722,(R u98 Z2160 98),Z3762,Z722⟩,⟨Z1074,(R u80 Z2479 80),Z3917,Z1074⟩,⟨(R u32 Z1413 32),Z2795,(R Z4027 u23 23),(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1429,(R (R Z2884 u55 55) u64 64),(R Z4032 u23 23)⟩,⟨(R u1 Z424 1),(R u39 Z1855 39),Z3328,Z4129⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2195 u47 47) u59 59),Z3786,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2525,(R Z3924 u29 29),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1519,Z2971,(R Z4051 u29 29)⟩,⟨Z521,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3489,Z4147⟩,⟨(R u82 (R u65 Z866 65) 82),Z2250,Z3828,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1196 32),(R (R Z2619 u55 55) u59 59),Z3948,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1714 34),(R (R Z3096 u59 59) u64 64),Z4084⟩,⟨(R Z588 u16 16),(R Z2060 u103 103),Z3620,Z4165⟩,⟨Z961,Z2330,Z3861,Z961⟩,⟨Z1273,Z2678,(R Z3985 u29 29),Z1273⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1780,(R u127 (R u125 Z3166 125) 127),Z4102⟩,⟨(R u79 Z656 79),Z2115,Z3733,(R u79 Z656 79)⟩,⟨Z1023,Z2378,(R Z3902 u29 29),Z1023⟩,⟨Z1369,Z2755,Z4012,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1443 u96 96),(R (R Z2909 u119 119) u128 128),(R Z4037 u27 27)⟩,⟨(R u65 Z447 65),Z1887,Z3341,Z4134⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z2217 u111 111) u123 123),Z3792,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1113 82),Z2541,Z3930,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1552 u96 96),Z2989,(R Z4056 u29 29)⟩,⟨(R u79 Z545 79),(R u39 Z2014 39),Z3506,Z4153⟩,⟨(R u82 Z906 82),Z2259,Z3832,(R u82 Z906 82)⟩,⟨Z1212,(R (R Z2642 u119 119) u123 123),Z3953,Z1212⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),Z4088⟩,⟨(R u80 Z610 80),Z2076,Z3680,(R u80 Z610 80)⟩,⟨Z967,Z2335,Z3874,Z967⟩,⟨Z1288,Z2691,Z3995,Z1288⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z1811 34),(R (R Z3199 u61 61) u64 64),Z4117⟩,⟨(R u79 Z660 79),(R u98 Z2145 98),Z3739,(R u79 Z660 79)⟩,⟨Z1053,(R (R Z2456 u47 47) u64 64),Z3908,Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),Z2768,(R (R Z4018 u23 23) u29 29),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u125 Z1483 125),(R (R Z2934 u59 59) u61 61),(R Z4042 u27 27)⟩,⟨Z455,(R Z1904 u103 103),Z3427,Z4138⟩,⟨Z830,Z2223,Z3803,Z830⟩,⟨Z1161,(R u34 (R u18 Z2561 18) 34),Z3937,Z1161⟩⟩,⟨⟨Z158,(R u34 (R u1 Z1663 1) 34),Z3007,(R Z4060 u29 29)⟩,⟨(R u79 Z551 79),(R u39 Z2018 39),Z3555,Z4157⟩,⟨(R u82 Z912 82),Z2275,Z3839,(R u82 Z912 82)⟩,⟨(R Z1232 u96 96),Z2652,Z3957,(R Z1232 u96 96)⟩⟩,⟨⟨Z244,(R u98 Z1740 98),(R u127 (R u125 Z3152 125) 127),Z4093⟩,⟨Z627,Z2094,Z3686,Z627⟩,⟨(R u82 Z997 82),Z2339,Z3878,(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z2700,Z4000,(R u82 Z1316 82)⟩⟩,⟨⟨Z353,(R u98 Z1829 98),(R Z3229 u128 128),Z4121⟩,⟨(R Z695 u16 16),(R u98 Z2154 98),Z3759,(R Z695 u16 16)⟩,⟨Z1065,(R (R Z2461 u16 16) u64 64),Z3914,Z1065⟩,⟨Z1394,Z2783,(R Z4024 u23 23),Z1394⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u125 Z1493 125),(R Z2962 u123 123),(R Z4046 u27 27)⟩,⟨(R Z510 u66 66),(R u98 Z1943 98),Z3449,Z4142⟩,⟨(R u18 (R u1 Z840 1) 18),Z2230,Z3816,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),(R Z3943 u23 23),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R u98 (R u65 Z1689 65) 98),Z3071,(R Z4064 u29 29)⟩,⟨(R u79 Z557 79),Z2031,Z3615,Z4161⟩,⟨Z948,(R (R Z2300 u47 47) u61 61),Z3854,Z948⟩,⟨(R (R Z1256 u27 27) u29 29),Z2656,(R Z3981 u23 23),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨Z281,(R u39 Z1752 39),(R u127 (R u125 Z3162 125) 127),Z4097⟩,⟨(R u79 Z647 79),Z2109,Z3719,(R u79 Z647 79)⟩,⟨(R u82 Z1007 82),Z2358,Z3898,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),(R (R Z2726 u55 55) u61 61),Z4007,(R u82 Z1325 82)⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1839 98),Z3321,Z4125⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2163 98),Z3763,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1076,(R (R Z2482 u111 111) u128 128),Z3918,Z1076⟩,⟨(R Z1418 u27 27),Z2804,(R Z4028 u23 23),(R Z1418 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1430,Z2904,(R Z4033 u23 23)⟩,⟨(R u65 Z440 65),(R u39 Z1866 39),Z3333,Z4130⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z2196 u47 47) u59 59),Z3787,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1107 82),Z2537,Z3926,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1520,Z2972,(R Z4052 u29 29)⟩,⟨(R (R Z533 u15 15) u27 27),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3495,Z4148⟩,⟨(R u18 (R Z900 u2 2) 18),Z2254,Z3829,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1199 32),(R (R Z2620 u55 55) u59 59),Z3950,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R Z1729 u2 2) 34),Z3112,Z4085⟩,⟨(R Z590 u16 16),Z2064,Z3632,Z4166⟩,⟨Z962,Z2331,Z3866,Z962⟩,⟨Z1274,Z2679,(R Z3986 u29 29),Z1274⟩⟩,⟨⟨(R u79 Z328 79),Z1792,(R u125 Z3175 125),Z4114⟩,⟨(R u79 Z657 79),Z2117,Z3735,(R u79 Z657 79)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2379,Z3904,(R (R Z1044 u23 23) u29 29)⟩,⟨Z1370,Z2761,Z4014,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1445 u96 96),(R (R Z2910 u119 119) u128 128),(R Z4039 u27 27)⟩,⟨(R u65 Z449 65),(R Z1899 u103 103),Z3384,Z4135⟩,⟨(R u80 (R u79 Z810 79) 80),(R (R Z2219 u111 111) u123 123),Z3799,(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2551 18) 34),Z3931,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u31 Z1607 31) 32),Z2995,(R Z4057 u29 29)⟩,⟨Z546,(R u39 Z2015 39),Z3517,Z4154⟩,⟨(R u82 Z907 82),Z2261,Z3833,(R u82 Z907 82)⟩,⟨Z1214,(R (R Z2645 u119 119) u123 123),Z3954,Z1214⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),Z4090⟩,⟨Z615,Z2077,Z3682,Z615⟩,⟨(R u18 Z972 18),Z2336,Z3875,(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),Z2696,Z3996,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1826 98),(R (R Z3200 u61 61) u64 64),Z4118⟩,⟨Z669,(R u98 Z2148 98),Z3741,Z669⟩,⟨Z1057,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3911,Z1057⟩,⟨(R (R Z1390 u95 95) u123 123),Z2776,(R Z4020 u23 23),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1490,(R (R Z2935 u59 59) u61 61),(R Z4043 u27 27)⟩,⟨Z460,(R u34 Z1924 34),Z3439,Z4139⟩,⟨(R u18 (R u1 Z833 1) 18),Z2227,Z3806,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,(R u98 (R u82 Z2577 82) 98),Z3938,Z1167⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1666 1) 34),Z3015,(R Z4061 u29 29)⟩,⟨Z554,(R u39 Z2019 39),Z3559,Z4158⟩,⟨(R u82 (R Z916 u66 66) 82),Z2276,Z3840,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1233 u96 96),Z2653,Z3958,(R Z1233 u96 96)⟩⟩,⟨⟨Z249,(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3153 125) 127),Z4094⟩,⟨(R (R Z639 u15 15) u29 29),Z2102,Z3688,(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z998 82),Z2345,Z3879,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2706,Z4002,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1836 98),Z3317,Z4122⟩,⟨(R u80 Z701 80),(R u98 Z2157 98),Z3760,(R u80 Z701 80)⟩,⟨Z1069,(R u80 Z2474 80),Z3915,Z1069⟩,⟨(R u32 Z1406 32),Z2788,(R Z4025 u23 23),(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨Z88,(R Z1494 u95 95),Z2965,(R Z4047 u27 27)⟩,⟨(R Z511 u66 66),Z1955,Z3456,Z4143⟩,⟨(R u82 (R u65 Z859 65) 82),Z2232,Z3823,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2594,(R Z3944 u27 27),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R u65 Z1692 65) 98),(R (R Z3092 u59 59) u64 64),Z4081⟩,⟨Z558,Z2051,Z3617,Z4162⟩,⟨Z950,(R (R Z2302 u47 47) u61 61),Z3858,Z950⟩,⟨Z1262,Z2664,(R Z3982 u23 23),Z1262⟩⟩,⟨⟨Z300,(R u39 Z1763 39),(R u127 (R u125 Z3163 125) 127),Z4098⟩,⟨(R u79 Z648 79),Z2111,Z3721,(R u79 Z648 79)⟩,⟨(R u82 Z1009 82),Z2367,Z3899,(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),(R u125 Z2744 125),Z4008,(R u82 Z1328 82)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1841 98),Z3323,Z4126⟩,⟨(R u80 (R u79 Z752 79) 80),Z2170,Z3764,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u18 Z1081 18),Z2488,Z3921,(R u18 Z1081 18)⟩,⟨Z1423,Z2871,(R Z4029 u23 23),Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1436,(R (R Z2906 u119 119) u128 128),(R (R Z4034 u27 27) u29 29)⟩,⟨(R u65 Z443 65),(R u39 Z1867 39),Z3335,Z4131⟩,⟨(R u80 (R u79 Z805 79) 80),Z2200,Z3789,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1108 82),Z2538,Z3927,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1532,Z2977,(R Z4054 u29 29)⟩,⟨Z541,Z2011,Z3496,Z4150⟩,⟨(R u82 Z901 82),Z2255,Z3830,(R u82 Z901 82)⟩,⟨(R u32 Z1202 32),Z2630,Z3951,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1730 98),Z3117,Z4086⟩,⟨(R u80 Z597 80),Z2065,Z3639,Z4167⟩,⟨Z963,Z2332,Z3868,Z963⟩,⟨Z1277,Z2681,Z3990,Z1277⟩⟩,⟨⟨Z329,(R Z1794 u103 103),Z3177,Z4115⟩,⟨(R u79 Z658 79),(R u34 Z2125 34),Z3737,(R u79 Z658 79)⟩,⟨Z1051,Z2380,Z3905,Z1051⟩,⟨Z1375,Z2762,Z4016,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1446 u96 96),Z2912,(R Z4040 u27 27)⟩,⟨(R u65 Z450 65),(R Z1900 u103 103),Z3385,Z4136⟩,⟨(R u80 (R u79 Z812 79) 80),(R (R Z2221 u111 111) u123 123),Z3800,(R u80 (R u79 Z812 79) 80)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2557 18) 34),Z3934,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3003,(R Z4058 u29 29)⟩,⟨Z548,(R u39 Z2016 39),Z3524,Z4155⟩,⟨(R u82 Z909 82),Z2266,Z3835,(R u82 Z909 82)⟩,⟨Z1215,(R (R Z2646 u119 119) u123 123),Z3955,Z1215⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1737 98),(R (R Z3122 u123 123) u128 128),Z4091⟩,⟨Z618,Z2080,Z3683,Z618⟩,⟨(R u18 Z974 18),Z2337,Z3876,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),Z2697,Z3997,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),Z4119⟩,⟨Z671,(R u98 Z2151 98),Z3756,Z671⟩,⟨Z1063,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3912,Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),Z2781,(R Z4021 u23 23),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u125 Z1491 125),(R (R Z2938 u59 59) u61 61),(R Z4044 u27 27)⟩,⟨Z471,(R u98 Z1932 98),Z3445,Z4140⟩,⟨(R u18 (R u1 Z836 1) 18),Z2228,Z3808,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),(R u98 (R u82 Z2583 82) 98),Z3939,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1668 1) 34),Z3016,(R Z4062 u29 29)⟩,⟨(R u79 Z555 79),(R u39 Z2020 39),Z3582,Z4159⟩,⟨Z917,(R (R Z2297 u47 47) u61 61),Z3841,Z917⟩,⟨(R Z1234 u96 96),Z2654,Z3959,(R Z1234 u96 96)⟩⟩,⟨⟨Z261,Z1746,(R u127 (R u125 Z3154 125) 127),Z4095⟩,⟨(R u79 Z645 79),Z2103,Z3716,(R u79 Z645 79)⟩,⟨(R u82 Z999 82),Z2356,Z3881,(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),(R (R Z2721 u55 55) u61 61),Z4005,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1837 98),Z3318,Z4123⟩,⟨(R u80 Z711 80),(R u98 Z2158 98),Z3761,(R u80 Z711 80)⟩,⟨Z1072,(R u80 Z2476 80),Z3916,Z1072⟩,⟨(R u32 Z1411 32),Z2794,(R Z4026 u23 23),(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1500,Z2966,(R Z4048 u27 27)⟩,⟨Z512,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3458,Z4144⟩,⟨(R u82 (R u65 Z862 65) 82),Z2233,Z3826,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R Z3945 u29 29),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 (R u65 Z1694 65) 98),(R (R Z3093 u59 59) u64 64),Z4082⟩,⟨Z565,Z2054,Z3618,Z4163⟩,⟨Z952,(R Z2324 u111 111),Z3859,Z952⟩,⟨Z1264,Z2665,(R Z3983 u27 27),Z1264⟩⟩,⟨⟨(R u39 Z304 39),(R u39 Z1764 39),(R u127 (R u125 Z3164 125) 127),Z4099⟩,⟨Z650,Z2112,Z3722,Z650⟩,⟨(R u82 Z1010 82),Z2368,(R Z3900 u23 23),(R u82 Z1010 82)⟩,⟨(R u82 Z1329 82),(R Z2749 u119 119),Z4010,(R u82 Z1329 82)⟩⟩,⟨⟨Z402,Z1852,Z3325,Z4127⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2191 u47 47) u59 59),Z3774,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u18 Z1083 18),Z2499,(R Z3922 u23 23),(R u18 Z1083 18)⟩,⟨Z1424,(R (R Z2880 u55 55) u64 64),(R Z4030 u23 23),Z1424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
