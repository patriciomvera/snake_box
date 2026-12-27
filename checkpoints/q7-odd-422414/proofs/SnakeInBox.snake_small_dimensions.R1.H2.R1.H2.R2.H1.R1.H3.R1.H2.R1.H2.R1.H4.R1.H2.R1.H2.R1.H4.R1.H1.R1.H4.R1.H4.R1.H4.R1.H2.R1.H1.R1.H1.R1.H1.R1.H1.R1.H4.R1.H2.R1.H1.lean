import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123154966773776) (lf 90119) (lf 90119)) (lf 12416589993) (lf 6510207053) (lf 9298240007367613317292)) (node (node (lf 3154239499) (lf 16643981347) (lf 3154239499) (lf 3154239499)) (lf 132503030849709) (lf 66526426882133) (lf 13872528070710125199416)) (node (node (lf 963870386017198226) (lf 16913031292) (lf 963870386017198226) (lf 963870386017198226)) (lf 33539064422427) (lf 68725987057749) (lf 3195173)) (node (lf 2214797329) (lf 8486430125394151096454) (lf 57731273482279) (lf 3514795))) (node (node (node (lf 4764852231) (lf 113259898847256) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 63227757764691) (lf 1666395641519816786)) (node (node (lf 82208726765350394861289480) (lf 131953073193006) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 63225878454323) (lf 119311441764505) (lf 14020102025498824769596)) (node (node (lf 7969822190145161576596) (lf 126458199326806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 139103053766813) (lf 3162419)) (node (lf 15100813457) (lf 1663051) (lf 66528037642313) (lf 3457387))) (node (node (node (lf 110511187435657) (lf 13087506460) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 8929206032956583854226) (lf 66528306159701)) (node (node (lf 3422773267) (lf 16241836146) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 9150593986187843240088) (lf 8657969249)) (node (node (lf 102814874558611) (lf 15369764960) (lf 102814874558611) (lf 102814874558611)) (lf 1663171) (lf 778331) (lf 3293509)) (node (lf 1482921) (lf 129206509461643) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 11476885643) (lf 12482723875) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 1761367) (lf 9298262528114529304756)) (node (node (lf 99516339626131) (lf 13826023502) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119897) (lf 120960977617098) (lf 3211535)) (node (node (lf 8117288054694580748428) (lf 16913309820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56630687948871) (lf 106993846205060452603936802) (lf 3408215)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 68726792478765) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 7584096335) (lf 7584161841)) (node (node (lf 5301985295) (lf 12215238702) (lf 5301985295) (lf 5301985295)) (lf 11879702673) (lf 53332287348761) (lf 16712114393)) (node (node (lf 31337759301653) (lf 13825253454) (lf 31337759301653) (lf 31337759301653)) (lf 1414163272302936090) (lf 68725987057693) (lf 3162407)) (node (lf 53328528777241) (lf 5973286983) (lf 15638257891) (lf 3342691))) (node (node (node (lf 10134560903) (lf 10201374744) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 63227757748243) (lf 16443662563)) (node (node (lf 97317584773263) (lf 12483739706) (lf 97317584773263) (lf 97317584773263)) (lf 102816619602099) (lf 136903762043081) (lf 139104597410012)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 11658900734476825231388) (lf 123709890863261) (lf 3309881)) (node (lf 417827) (lf 58829979639883) (lf 136905372803303) (lf 3285391))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 7852433491) (lf 112434676543674628493180980)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 1794139) (lf 3195139)) (node (node (lf 120409073885339) (lf 133055940280416) (lf 120409073885339) (lf 120409073885339)) (lf 1646787) (lf 1843297) (lf 3342663)) (node (lf 1876149) (lf 8634058123378647646346) (lf 130307900334283) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 13825761358) (lf 24740957921293) (lf 24740957921293)) (lf 792729753094504590) (lf 47834326425623) (lf 2039991)) (node (node (lf 954862087250813074) (lf 15033172035) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416639145) (lf 990912328639266970) (lf 3424531)) (node (node (lf 990879889489035404) (lf 136354877866086) (lf 990879889489035404) (lf 990879889489035404)) (lf 98531217785703672605851654) (lf 8929260084949279064226) (lf 3539287)) (node (lf 8486322024707295297670) (lf 5302214727) (lf 110016824881924623227781164) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (lf 32438747504683) (lf 6510190609) (lf 132506990739632)) (node (node (lf 113809185431687) (lf 113261375242286) (lf 113809185431687) (lf 113809185431687)) (lf 16174686381) (lf 53332287332377) (lf 16711884985)) (node (node (lf 101715094462613) (lf 131955220676686) (lf 101715094462613) (lf 101715094462613)) (lf 12550815914) (lf 123709890978005) (lf 3309867)) (node (lf 10805813401) (lf 7047159881) (lf 15504007335) (lf 3457383))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 6862972516324592599178) (lf 120410953392339) (lf 134706483585203)) (node (node (lf 720655664502898824) (lf 14362787926) (lf 720655664502898824) (lf 720655664502898824)) (lf 133603213631667) (lf 123709622493337) (lf 139104597410012)) (node (node (lf 6107144219) (lf 15369715802) (lf 6107144219) (lf 6107144219)) (lf 1507488) (lf 8265136760400524181660) (lf 3473723)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 1062946280693907596) (lf 16443416787) (lf 139104664576181)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (lf 16443187381) (lf 12765570287955625001034) (lf 3326211)) (node (node (lf 981870491076804746) (lf 15705350250) (lf 981870491076804746) (lf 981870491076804746)) (lf 1745097) (lf 123709890961569) (lf 3440975)) (node (lf 56628003266567) (lf 7315497035) (lf 129758144512170) (lf 3187075))) (node (node (node (lf 918820095555379338) (lf 14631067738) (lf 918820095555379338) (lf 918820095555379338)) (lf 96768768655502) (lf 12617996332616565440534) (lf 1892567)) (node (node (lf 1677910023) (lf 15436636262) (lf 1677910023) (lf 1677910023)) (lf 16711622837) (lf 53332555817037) (lf 3490077)) (node (node (lf 1288081172622163990) (lf 136355146301546) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 113812943986823) (lf 893029) (lf 3490139)) (node (lf 7046766631) (lf 12322848423038629232654) (lf 139104127639757) (lf 10939924496)))) (node (node (node (node (lf 1105927) (lf 12215058456) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 7583899665) (lf 1990771)) (node (node (lf 783705509597364358) (lf 11677769774) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030800529) (lf 66526963769369) (lf 70926889361469)) (node (node (lf 119307280490633) (lf 119861129461846) (lf 119307280490633) (lf 119307280490633)) (lf 102816283967642) (lf 139103053766869) (lf 3506479)) (node (lf 15100813469) (lf 15638143177) (lf 66528037642343) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 120410953375891) (lf 133605898215603)) (node (node (lf 792721505079361672) (lf 1876150) (lf 792721505079361672) (lf 792721505079361672)) (lf 8929043885775664726162) (lf 136904298930329) (lf 8658067569)) (node (node (lf 3959644171) (lf 133055537627226) (lf 3959644171) (lf 3959644171)) (lf 614467) (lf 6510338135) (lf 3178821)) (node (lf 1384611) (lf 129207314784459) (lf 9150634525732254580904) (lf 3424627))) (node (node (node (lf 13624254603) (lf 11677319203) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 14564368533) (lf 136905641074869)) (node (node (lf 14161436819) (lf 131953878499386) (lf 14161436819) (lf 14161436819)) (lf 12416639155) (lf 121510733439179) (lf 3514795)) (node (node (lf 121506840682651) (lf 16242221170) (lf 121506840682651) (lf 121506840682651)) (lf 1026937276964864194) (lf 15101264032) (lf 3277139)) (node (lf 96218610196615) (lf 14832738507) (lf 1941613) (lf 3416479))) (node (node (node (lf 1140973579) (lf 15704809578) (lf 1140973579) (lf 1140973579)) (lf 62125695688749) (lf 14430134471) (lf 2039929)) (node (node (lf 10256777027746147745798) (lf 16241942642) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 9150418326558640242840) (lf 51133398294557) (lf 3473695)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 118211393151111) (lf 1941733) (lf 3375457)) (node (lf 11879653543) (lf 113813011087502) (lf 132507057627309) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369109520) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 5302231057) (lf 1974385)) (node (node (lf 5301723147) (lf 16644333688) (lf 5301723147) (lf 5301723147)) (lf 11879702697) (lf 48934106603545) (lf 13872528070710125068344)) (node (node (lf 963870386017198214) (lf 117661569302606) (lf 963870386017198214) (lf 963870386017198214)) (lf 32439015923739) (lf 53332555767837) (lf 3227941)) (node (lf 6509830169) (lf 8486466154191170060422) (lf 1612345848116297798) (lf 3539297))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 63228026200147) (lf 1666395641519816754)) (node (node (lf 88520417992845) (lf 133052584837166) (lf 88520417992845) (lf 88520417992845)) (lf 63225878437907) (lf 123709622509769) (lf 14020102025498287898684)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 139103322218709) (lf 3277107)) (node (lf 1008894837687255184) (lf 50033081294923) (lf 66528037642281) (lf 3539307))) (node (node (node (lf 756688309946753158) (lf 113260167282716) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315365933) (lf 1744981) (lf 66528306159669)) (node (node (lf 5570256915) (lf 16644489336) (lf 5570256915) (lf 5570256915)) (lf 4094107701) (lf 9150562459341049888920) (lf 14167680481138641338464)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 1728707) (lf 6376054863) (lf 3342661)) (node (lf 1876137) (lf 129207314768011) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 48934106587207) (lf 2040051)) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (lf 66524279021593) (lf 990912328639266970) (lf 3244303)) (node (node (lf 990879889489084564) (lf 128658296356966) (lf 990879889489084564) (lf 990879889489084564)) (lf 47834057990151) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 8486322024707362447522) (lf 15906480269) (lf 68727060930637) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 133050571571216) (lf 1597575) (lf 1597575)) (lf 15637749897) (lf 6510206993) (lf 13577380161132188991536)) (node (node (lf 81605370723237347941498886) (lf 102266258800686) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 16174686383) (lf 66526426882121) (lf 16712114361)) (node (node (lf 31337759301641) (lf 15369617486) (lf 31337759301641) (lf 31337759301641)) (lf 1414162721943142426) (lf 68725718556701) (lf 3211559)) (node (lf 53328528777233) (lf 7047028807) (lf 15638257863) (lf 3359079))) (node (node (node (lf 11208302727) (lf 15369175064) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 63228026183699) (lf 16443662547)) (node (node (lf 97316510998665) (lf 1491011) (lf 97316510998665) (lf 97316510998665)) (lf 102816485367955) (lf 119311441666201) (lf 16980541676)) (node (node (lf 1946378259) (lf 138552827412566) (lf 1946378259) (lf 1946378259)) (lf 12416589985) (lf 139103322218653) (lf 3326265)) (node (lf 811043) (lf 50033081278475) (lf 132506789404873) (lf 3375473))) (node (node (node (lf 2885804043) (lf 15369207836) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 7852499029) (lf 112434676557187076642734132)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 51133398278219) (lf 3227907)) (node (node (lf 120409073868947) (lf 136354475212896) (lf 120409073868947) (lf 120409073868947)) (lf 1679555) (lf 6510321753) (lf 3162443)) (node (lf 1026919682631073954) (lf 1679437) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 86321394720907) (lf 14362001443) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688294) (lf 12617996333166656897094) (lf 1990887)) (node (node (lf 954862087519248530) (lf 15033983072) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639129) (lf 120410617757850) (lf 3211543)) (node (node (lf 2214813719) (lf 138553901154406) (lf 2214813719) (lf 2214813719)) (lf 98531217821732469624815622) (lf 8929278099347788546210) (lf 3359067)) (node (lf 1384489) (lf 5302214671) (lf 139104396091627) (lf 3309953)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (lf 25841543503883) (lf 7583932433) (lf 16175169712)) (node (node (lf 113811198713999) (lf 117659421818926) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 66526426865689) (lf 136905641238745)) (node (node (lf 88520954929289) (lf 133054732320846) (lf 88520954929289) (lf 88520954929289)) (lf 12550815898) (lf 123709890977997) (lf 3359023)) (node (lf 123705863938201) (lf 14564270279) (lf 127008828350631) (lf 3178857))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 8633913991695816810658) (lf 118211795902611) (lf 16309313747)) (node (node (lf 792713258540826760) (lf 14631223386) (lf 792713258540826760) (lf 792713258540826760)) (lf 133603213598867) (lf 136903762026649) (lf 1056863)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (lf 1441952) (lf 9298154428528259072156) (lf 3522875)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 132506789159081) (lf 3539313))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 1433647) (lf 14295916693) (lf 134706483601589)) (node (node (lf 14161207443) (lf 15369453626) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 12765570287955625000986) (lf 3350935)) (node (node (lf 1286173) (lf 16107044965) (lf 1286173) (lf 1286173)) (lf 1745101) (lf 15101296856) (lf 3457359)) (node (lf 10846892702916925472774) (lf 761933) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 15033172003) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218677297294) (lf 119311441748167) (lf 1892535)) (node (node (lf 5838675991) (lf 15705071722) (lf 5838675991) (lf 5838675991)) (lf 12416524441) (lf 68725987057755) (lf 3359007)) (node (node (lf 1288081172622163982) (lf 138554169589866) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 118210990497927) (lf 958565) (lf 3539291)) (node (lf 3825606697) (lf 113813078204559) (lf 139104127639725) (lf 95667175669776)))) (node (node (node (node (lf 4764803079) (lf 102264782405656) (lf 4764803079) (lf 4764803079)) (lf 58827831861259) (lf 7584096273) (lf 64329148555347)) (node (node (lf 927820697673220230) (lf 15369355310) (lf 927820697673220230) (lf 927820697673220230)) (lf 16174686353) (lf 66526426767385) (lf 68727329366109)) (node (node (lf 119309428007061) (lf 123159664394326) (lf 119309428007061) (lf 119309428007061)) (lf 33539064504349) (lf 121510733455517) (lf 3522863)) (node (lf 10805780625) (lf 14564270217) (lf 62129454243881) (lf 3359083))) (node (node (node (lf 22541666230281) (lf 95667980976156) (lf 22541666230281) (lf 22541666230281)) (lf 3288703019) (lf 133605361344659) (lf 1099011914909499570)) (node (node (lf 1812127763) (lf 15436529766) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 136903761928345) (lf 8658067553)) (node (node (lf 6107127819) (lf 136354072559706) (lf 6107127819) (lf 6107127819)) (lf 680003) (lf 794719) (lf 3195205)) (node (lf 1417379) (lf 120410282221707) (lf 9150666052578913616040) (lf 3473779))) (node (node (node (lf 10403045515) (lf 11678277678) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 16443482325) (lf 139104664330421)) (node (node (lf 15944596496403) (lf 133053390143546) (lf 15944596496403) (lf 15944596496403)) (lf 12416639143) (lf 121510733439131) (lf 3547567)) (node (node (lf 86322065875085) (lf 16643981413) (lf 86322065875085) (lf 86322065875085)) (lf 1630279) (lf 123709823844512) (lf 3293523)) (node (lf 127005338443943) (lf 15906480331) (lf 68727060930667) (lf 3473789))) (node (node (node (lf 3154255887) (lf 16107044899) (lf 3154255887) (lf 3154255887)) (lf 62125695688721) (lf 972895731106496662) (lf 66528306077785)) (node (node (lf 118207768879251) (lf 16643981379) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 68725718605901) (lf 3490079)) (node (node (lf 2214830105) (lf 136355683172466) (lf 2214830105) (lf 2214830105)) (lf 127007486173319) (lf 2007269) (lf 3408225)) (node (lf 12416524455) (lf 13893189774) (lf 139104127393965) (lf 113259361976336))))) (node (node (node (node (node (lf 1138823) (lf 126453501706256) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 6510207049) (lf 70926084186217)) (node (node (lf 3154239495) (lf 16912449571) (lf 3154239495) (lf 3154239495)) (lf 97318524493969) (lf 53332287348809) (lf 13872496542763149099064)) (node (node (lf 963870385950048390) (lf 119860592590926) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414163272303001642) (lf 68725987057741) (lf 3309861)) (node (lf 6509830161) (lf 1646665) (lf 1612345848116297766) (lf 3162467))) (node (node (node (lf 4765048839) (lf 119856968712216) (lf 4765048839) (lf 4765048839)) (lf 102815948431499) (lf 63228026216531) (lf 1666395641519685682)) (node (node (lf 97316511015053) (lf 136351119769646) (lf 97316511015053) (lf 97316511015053)) (lf 11289668610479358230546) (lf 136904298930391) (lf 14020088509751603462204)) (node (node (lf 7969822190145161576584) (lf 131955757547606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570810909) (lf 123709890928797) (lf 3309875)) (node (lf 319523) (lf 58829174317131) (lf 108807456308923179341512744) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 117658213859356) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 5973385299) (lf 68727329415221)) (node (node (lf 5570453523) (lf 16912924796) (lf 5570453523) (lf 5570453523)) (lf 7852204085) (lf 9150593986187843141784) (lf 3162371)) (node (node (lf 102814874558603) (lf 128657893703776) (lf 102814874558603) (lf 102814874558603)) (lf 1859779) (lf 778327) (lf 3162439)) (node (lf 1482925) (lf 8043708269824413548682) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 13624500363) (lf 1597603) (lf 13624500363) (lf 13624500363)) (lf 97318524477583) (lf 48934106587159) (lf 2040039)) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (lf 1405154423310975000) (lf 120960977617050) (lf 3457297)) (node (node (lf 990879889489084556) (lf 131956831289446) (lf 990879889489084556) (lf 990879889489084556)) (lf 56630687883271) (lf 133606435250403) (lf 3473751)) (node (lf 8486285992611741450374) (lf 1062970472097464460) (lf 68727060930605) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 7583948817) (lf 132507057856689)) (node (node (lf 113809185431691) (lf 11677491246) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 66526426882073) (lf 16712016089)) (node (node (lf 48932092846103) (lf 126457662455886) (lf 48932092846103) (lf 48932092846103)) (lf 102816351084699) (lf 68725718491165) (lf 3309863)) (node (lf 53328528744465) (lf 729161) (lf 15638257831) (lf 3408231))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 102157552558725185994768402) (lf 16443662515)) (node (node (lf 97317584773257) (lf 1597622) (lf 97317584773257) (lf 97317584773257)) (lf 133603213615283) (lf 136903762043033) (lf 16980541660)) (node (node (lf 1946378251) (lf 123159932829786) (lf 1946378251) (lf 1946378251)) (lf 12349472928) (lf 139103053717661) (lf 3359035)) (node (lf 1368227) (lf 58829174300683) (lf 132506789404841) (lf 3441009))) (node (node (node (lf 5033287691) (lf 126454307012636) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 14564368595) (lf 139104933028083)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (lf 16443154611) (lf 51133398278171) (lf 3260675)) (node (node (lf 120409073868939) (lf 138553498501216) (lf 120409073868939) (lf 120409073868939)) (lf 1745091) (lf 6510321697) (lf 3195211)) (node (lf 1368103) (lf 630859) (lf 130307900137643) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 12617996333166656897046) (lf 1990871)) (node (node (lf 1237015) (lf 1876163) (lf 1237015) (lf 1237015)) (lf 16711622839) (lf 1810525) (lf 3424537)) (node (node (lf 1812127759) (lf 131957099724906) (lf 1812127759) (lf 1812127759)) (lf 118211393167559) (lf 827491) (lf 3391835)) (node (lf 3288670247) (lf 5302181903) (lf 132507057873101) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 10939990040) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 7584096329) (lf 16175136944)) (node (node (lf 113811198697611) (lf 119858445107246) (lf 113811198697611) (lf 113811198697611)) (lf 11879653521) (lf 66526963769417) (lf 1121530463204868280)) (node (node (lf 101715094462601) (lf 136353267253326) (lf 101715094462601) (lf 101715094462601)) (lf 12550750362) (lf 139103322218715) (lf 3408175)) (node (lf 10805813393) (lf 15638012103) (lf 1044962122311188646) (lf 3211625))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 133605361361107) (lf 16309313715)) (node (node (lf 792721505079378060) (lf 15033876576) (lf 792721505079378060) (lf 792721505079378060)) (lf 6863008549520194945170) (lf 136904298930377) (lf 25636634718)) (node (node (lf 3959644179) (lf 128657491050586) (lf 3959644179) (lf 3959644179)) (lf 12349472928) (lf 9298167940976408625308) (lf 3309885)) (node (lf 434221) (lf 120410416455883) (lf 9150666052579048063176) (lf 3359091))) (node (node (node (lf 80396297311661228071944203) (lf 136349911810076) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189349415) (lf 14832836821) (lf 139104933028053)) (node (node (lf 12013756563) (lf 126456320278586) (lf 12013756563) (lf 12013756563)) (lf 1098979476296319124) (lf 12765570287955624935450) (lf 3416479)) (node (node (lf 85835946946058649289785356) (lf 16108003440) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1876173) (lf 123709823844512) (lf 3490127)) (node (lf 10847144904496058220550) (lf 893005) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 918828892453707914) (lf 15033720928) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 14564384979) (lf 1761463)) (node (node (lf 5838659603) (lf 16107044931) (lf 5838659603) (lf 5838659603)) (lf 16711622825) (lf 53332555816989) (lf 3408159)) (node (node (lf 1288081172622131214) (lf 133057014022256) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 127007083520135) (lf 1876195) (lf 3244381)) (node (lf 7046832169) (lf 13893189830) (lf 139104396091597) (lf 12214992912)))) (node (node (node (node (lf 1543626759) (lf 10201096216) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 1728595) (lf 64329148424243)) (node (node (lf 927837190347636870) (lf 126455514972206) (lf 927837190347636870) (lf 927837190347636870)) (lf 8855234388183685070992) (lf 123709622509781) (lf 14020102025498824900700)) (node (node (lf 119309428007049) (lf 14362124374) (lf 119309428007049) (lf 119309428007049)) (lf 68723570860085) (lf 139103053766861) (lf 3178801)) (node (lf 123705863905425) (lf 15638012041) (lf 66527500755017) (lf 3391851))) (node (node (node (lf 84122371432583) (lf 12215091228) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 8043744303020015894674) (lf 2007157)) (node (node (lf 3422740499) (lf 15704965226) (lf 3422740499) (lf 3422740499)) (lf 3825639475) (lf 9150593986187843240136) (lf 8658034801)) (node (node (lf 6107389979) (lf 138553095848026) (lf 6107389979) (lf 6107389979)) (lf 811075) (lf 6376087639) (lf 3227973)) (node (lf 1482915) (lf 129207314800843) (lf 1925227) (lf 3277173))) (node (node (node (lf 11476787339) (lf 1490979) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 14832803989) (lf 9298276040563618513076)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 828762948696850582) (lf 121510733373595) (lf 3383707)) (node (node (lf 121506840682637) (lf 16644874360) (lf 121506840682637) (lf 121506840682637)) (lf 47834058006599) (lf 1859683) (lf 3342675)) (node (lf 100617059360903) (lf 13758980237) (lf 62129722712109) (lf 3359103))) (node (node (node (lf 5301739535) (lf 16107462768) (lf 5301739535) (lf 5301739535)) (lf 11216124826914660876304) (lf 1777753) (lf 70926621024345)) (node (node (lf 100615582834823) (lf 16644595832) (lf 100615582834823) (lf 100615582834823)) (lf 33539064487979) (lf 51133398229021) (lf 3522847)) (node (node (lf 2214830097) (lf 138554706460786) (lf 2214830097) (lf 2214830097)) (lf 8486466157489772093634) (lf 1892455) (lf 3440993)) (node (lf 11342766217) (lf 13893157006) (lf 8855504637150434525356) (lf 117657408552976))))) (node (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 5302198289) (lf 7584194665)) (node (node (lf 5301723143) (lf 16912769148) (lf 5301723143) (lf 5301723143)) (lf 132503030849705) (lf 66526963769431) (lf 13872528070709319761976)) (node (node (lf 1253401) (lf 123159127523406) (lf 1253401) (lf 1253401)) (lf 1414163272303001626) (lf 53332555702301) (lf 3326245)) (node (lf 18143888220177) (lf 598087) (lf 1612345298024710182) (lf 3309923))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 50033618214931) (lf 1666395090623021106)) (node (node (lf 97316511015049) (lf 138550143057966) (lf 97316511015049) (lf 97316511015049)) (lf 11289920812058490978322) (lf 123709622509721) (lf 139104664527069)) (node (node (lf 7969822190145161560200) (lf 133055269191766) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570745373) (lf 139103322218701) (lf 3211577)) (node (lf 352291) (lf 58829979623499) (lf 108807751488355205353373736) (lf 3309933))) (node (node (node (lf 900812294652502150) (lf 119857237147676) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 6241820755) (lf 68727597867061)) (node (node (lf 82814444134824463330082835) (lf 12482797626) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852236853) (lf 9150593986187708924056) (lf 3187075)) (node (node (lf 120407060603019) (lf 131956428636256) (lf 120407060603019) (lf 120407060603019)) (lf 11953940565911115726914) (lf 778319) (lf 3211591)) (node (lf 1876141) (lf 8634004080183119200394) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 15944059559947) (lf 13825064995) (lf 15944059559947) (lf 15944059559947)) (lf 96218744414351) (lf 48934106488855) (lf 2040023)) (node (node (lf 954848893111279762) (lf 14631329882) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416639157) (lf 120960977551514) (lf 3490065)) (node (node (lf 990878240020267148) (lf 133056342933606) (lf 990878240020267148) (lf 990878240020267148)) (lf 98530627489893313900199942) (lf 8634112179769926238370) (lf 3490135)) (node (lf 8486322021408760414342) (lf 1695823) (lf 110016382146554406048989228) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 138548129792016) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 7584096333) (lf 16175169768)) (node (node (lf 96216999387271) (lf 13087653934) (lf 96216999387271) (lf 96216999387271)) (lf 11879686289) (lf 66526963769429) (lf 16712016057)) (node (node (lf 84628054252200188107210760) (lf 128656685744206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102816283967642) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 88521223381137) (lf 860233) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 11208351879) (lf 128653061865496) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 102158438020455122562727954) (lf 134706483716275)) (node (node (lf 6493974569610265067656) (lf 13825917006) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 136904298930389) (lf 16980476124)) (node (node (lf 3959660571) (lf 14630559834) (lf 3959660571) (lf 3959660571)) (lf 1507504) (lf 139103053652125) (lf 3391803)) (node (lf 1400995) (lf 58829979607051) (lf 136905372803273) (lf 3457393))) (node (node (node (lf 2885902347) (lf 128653330300956) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 14832804051) (lf 139104664576213)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 12416622741) (lf 51133398212635) (lf 3293443)) (node (node (lf 837755303000948874) (lf 15436914790) (lf 837755303000948874) (lf 837755303000948874)) (lf 1679561) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 56628003282983) (lf 6241755211) (lf 129758144512202) (lf 3539321))) (node (node (node (lf 112710479126669) (lf 14630469667) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 12617996333166656798742) (lf 1990839)) (node (node (lf 1677910035) (lf 15435874371) (lf 1677910035) (lf 1677910035)) (lf 12416622745) (lf 53332555817045) (lf 3375389)) (node (node (lf 10551960966120767406094) (lf 133056611369066) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 127007486189767) (lf 860261) (lf 3440987)) (node (lf 3825541159) (lf 43435743043599) (lf 132507057873069) (lf 85771570872336)))) (node (node (node (node (lf 873787397950750854) (lf 95667712540696) (lf 873787397950750854) (lf 873787397950750854)) (lf 32438747488267) (lf 6510157841) (lf 132506990739632)) (node (node (lf 113811198697607) (lf 123156980039726) (lf 113811198697607) (lf 113811198697607)) (lf 16174686377) (lf 53332287234073) (lf 2072701)) (node (node (lf 101715094446217) (lf 138552290541646) (lf 101715094446217) (lf 101715094446217)) (lf 102816283967642) (lf 123709890977949) (lf 3457327)) (node (lf 123705863938193) (lf 13490512009) (lf 1908841) (lf 3309929))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 120410819158163) (lf 16309182643)) (node (node (lf 792721505079378056) (lf 1491045) (lf 792721505079378056) (lf 792721505079378056)) (lf 8929061901273753084066) (lf 123709622395033) (lf 8658067577)) (node (node (lf 6107127827) (lf 131956025983066) (lf 6107127827) (lf 6107127827)) (lf 581699) (lf 6510338139) (lf 3350935)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 9150666052579048063144) (lf 3391859))) (node (node (node (lf 10403029131) (lf 138548935098396) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 16443449557) (lf 139104933028021)) (node (node (lf 14161240211) (lf 128655343566906) (lf 14161240211) (lf 14161240211)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 16241279077) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1876181) (lf 15101296800) (lf 3162451)) (node (lf 100617059377319) (lf 630797) (lf 129207784521898) (lf 3391869))) (node (node (node (lf 1171471) (lf 15436374118) (lf 1171471) (lf 1171471)) (lf 26941189365777) (lf 14564384967) (lf 1117025763931635894)) (node (node (lf 5838659591) (lf 16107724912) (lf 5838659591) (lf 5838659591)) (lf 16711622809) (lf 68725718605909) (lf 3440927)) (node (node (lf 1288081172219478030) (lf 136355548954736) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 127008023109831) (lf 1908965) (lf 3318163)) (node (lf 7046897705) (lf 113813011087502) (lf 139104396091565) (lf 102264245534736)))) (node (node (node (node (lf 2617368583) (lf 13087473688) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 50033618231379) (lf 63228563054643)) (node (node (lf 1187857) (lf 128654538260526) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 136903762043093) (lf 14020102025498824900668)) (node (node (lf 6789122479188201341064) (lf 15369683030) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064438813) (lf 121510733389981) (lf 3244337)) (node (lf 15100813465) (lf 1044953874296258696) (lf 66527500754985) (lf 3441003))) (node (node (node (lf 92919001391241) (lf 102265050841116) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 8929188018558074372242) (lf 68727597867123)) (node (node (lf 5570224147) (lf 16107618416) (lf 5570224147) (lf 5570224147)) (lf 4094074931) (lf 8265118743802991411352) (lf 8658034785)) (node (node (lf 50031738707987) (lf 15033213024) (lf 50031738707987) (lf 50031738707987)) (lf 1630403) (lf 6376087631) (lf 3260741)) (node (lf 1417385) (lf 120410416439435) (lf 59930564976683) (lf 3309941))) (node (node (node (lf 13624270987) (lf 1491107) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 9003002018649834406036) (lf 9150688575524852891828)) (node (node (lf 117108257235091) (lf 138550948364346) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 120410684874907) (lf 3391755)) (node (node (lf 720662262378037388) (lf 16912449637) (lf 720662262378037388) (lf 720662262378037388)) (lf 56630687899719) (lf 63229100089443) (lf 3359063)) (node (lf 127005338427527) (lf 15906611405) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 43433863553039) (lf 16241680498) (lf 43433863553039) (lf 43433863553039)) (lf 11879702701) (lf 53332287348821) (lf 13872528070710125199448)) (node (node (lf 963853893275631750) (lf 16912449603) (lf 963853893275631750) (lf 963853893275631750)) (lf 33539064487963) (lf 68725718605853) (lf 3178789)) (node (node (lf 6509830173) (lf 138555109113976) (lf 6509830173) (lf 6509830173)) (lf 7896134315035445444742) (lf 57731273482311) (lf 3490145)) (node (lf 15637749927) (lf 113813011087502) (lf 9298226494919463764140) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2606400827b112d 0x160a4c1c4091229 0x16124c2c337067a 0x96a4c3c1a50356) (w 0x1f7c3c5498980f6 0x1bce3ef86f28f17 0x252a4c5c05d07f5 0x20b24c6c9430b32)) (q (w 0x1264418498f8932 0x5c24c8c977128e 0x17404c4993827a 0x265e04983fa932b) (w 0x263e4b4898f1285 0x1f224ccc1290625 0x1f2c3d6499b8f96 0x12ac1ac499d8f92))) (q (q (w 0x1c4e3ef8712933f 0x1f244d0c7cb0ef9 0x26962cc867e9347 0x1ad24d3c6f30ef1) (w 0x1f724d4c6dd0fba 0x1ad43bc87dd8fbe 0x160c3c587c49357 0x1cb24d6c599134a)) (q (w 0x106c40249af8fbe 0x1c124d9c9651363 0xd1c0db87410eee 0x26de36b8790936b) (w 0x1f743e249b98b0e 0x26944ddc6b50fbb 0x26fe1de84e0937b 0x27061a083450b9d)))) (q (q (q (w 0xfd24e1c35b07e9 0x1f7c3d549c586ee 0x272602d83fa938f 0xfea4e5c3bf09ce) (w 0x1b6c37e49cd876e 0x273e04883fc8dfb 0x9ca373c7810dcd 0x106c40649d18456)) (q (w 0x24da4e9c9771296 0xbc1fe49d58836 0x2766094831493af 0x276e49b84f510a1) (w 0x1b644eec7e70d69 0x1ec437c49df8df6 0xd6c1fe49e18e2e 0x5ca4f2c07713c7))) (q (q (w 0x86412d49e7827a 0x6c4159801693d3 0x1c863e8872093d7 0x1adc323831d0d3d) (w 0x11e01580468c8f 0x27b6137805f0ba5 0xad24f7c9e102e5 0x92435542b58592)) (q (w 0x27ce2f5860e93e3 0x173a4fac19f0aad 0xbbc0e549f78bd6 0x27ee25b855893f3) (w 0x1dee3eb87d90ef5 0x27f6472886d002d 0x1d4a3bfc7810efd 0xa5c19a47538f62))))) (q (q (q (q (w 0x1d563c0875493ff 0x1cba3b5c7df0ed5 0x280e37a8a018fb2 0x21c64738871002d) (w 0x5a3b5c76b0fa9 0x5a473c8871202 0x5a43ac87511d6 0x1ad2431c8c910c6)) (q (w 0x149c2ab47e38fc6 0x156425b84b106b2 0x149c2918358940b 0x1abc1268332940f) (w 0x27e617989f89413 0x282e28e83b509cd 0x155a250c4a1133d 0x1b5c38b499f8a2a))) (q (q (w 0x28362a2892a8e2f 0x53a507c5451205 0x283a508c011002a 0x14f44594a0f8a8e) (w 0xd0c2704a139162 0x15ec3544a158682 0x1f2c3b14a178af2 0x11bc50dc6f71433)) (q (w 0x1d7e3ef875e943b 0x5a50fc0cf0209 0x1f9242fc8ad10be 0x1b6c38d4a218f62) (w 0x1d4650c87508e37 0xd62511c27f0665 0x121c4614a258a3a 0x1f5a513c8b51162)))) (q (q (q (w 0x1b6437d4a298fb2 0x22e450288c48db3 0x9fc0e54a2b915a 0x28b64b08887114e) (w 0x229a517ca1d02dd 0x72a516ca2d0506 0xd1a436c91f10da 0x6c41884a318e72)) (q (w 0x15ec3554a33835e 0x28cc4fc8a358af2 0x258444381ca93f3 0xbbc17989f9110f) (w 0x6dc36987069467 0x1c1e1df84e68da7 0x28de19782450621 0x28e618980610621))) (q (q (w 0x28ee44b822910e9 0xcba51ec22b04d5 0x1f643b64a3f8516 0x134c521c7611483) (w 0x291e1bb83fc948b 0x2292524c36d07f9 0x1ae435b89770516 0x229c14589789497)) (q (w 0x293e5038556949b 0x252a528c7530df1 0x252a529c6bb0d6e 0x230a52ac6bd0d82) (w 0x1d9252bc8b50d7e 0xa441994a59936e 0x29762a2889294b7 0xff41fa805f0131)))))) (q (q (q (q (q (w 0x298619f838294bf 0xd62531c545123d 0x155c1fa834107b2 0x299e50e817494cb) (w 0x150448c4a699126 0x15144724a6b8a8a 0x184c124826a94db 0x29c62a2892894df)) (q (w 0x216e42d888f002d 0x21a64708869002d 0x24b2075c2cb01d5 0x5d2539c8490262) (w 0x79253ac25d13c2 0xa0c13841e5835a 0x4bc4264a7783ae 0x1e043f34a7991aa))) (q (q (w 0x5d237dc6fb0fcf 0x1afc4bb4a7b93be 0xc4252aca55128e 0xe6430a4a7d8552) (w 0x1ebe36b87ae94ff 0x2a0644984871149 0x21244a684ff1259 0x2a163ef879a9507)) (q (w 0xdec1fe4a878f8a 0x2a262cb861486f7 0x2a2e19182190611 0x2a360df81c505f1) (w 0x13aa547c32b0c29 0x11ea548c3a1083a 0x1ee2549c35b083a 0x19d445a4a958f96)))) (q (q (q (w 0x1e6a54bc5451236 0x2a6630589c7938e 0x1f7c3da4a9b8b86 0x1f7e2ec86108f6b) (w 0xff254ec2090c29 0x271c2e14a9f86f2 0x2a8620d87fe938f 0xd041fa4aa3926e)) (q (w 0x2a143ea4aa5867e 0xa7c1884aa78b82 0xfd423c84ea9553 0x2a5e29d8a969557) (w 0x2492556c7c50d0d 0x15e42ff4aaf8836 0x2ace01a83fc9563 0x1f1a55ac2c90625))) (q (q (w 0x1f4436247c79452 0x6dc00186ff156f 0x2aee32086829573 0x1f1255ec7d90f6d) (w 0x86412f47b58f6a 0x2b062ec860e957f 0x1e363db87d90f19 0x1ede4b486711251)) (q (w 0x1edc33286671241 0x2b0e2d886148f6f 0x2b163318667124d 0x2b144bd866d1251) (w 0x22c43378926958b 0x19d433688c0958f 0xa565cac71593 0xfea362c6c70d8a))))) (q (q (q (q (w 0x91419746c7877e 0x1e6c2e14acd846a 0xa2c30a479b8dba 0x2b4601b83fc959f) (w 0x8da569c63f0c49 0x1f6438a4ad5848a 0x2b66568827295af 0x2b561398ad504e1)) (q (w 0x2b540d681af04e5 0x78e0d681e295ab 0x229256dc297065d 0xffa56ec8dd0432) (w 0x1b6c3994adf876a 0x1cce31f86a08db7 0x2b860d985750ad1 0x1a724d7c9af0fa9))) (q (q (w 0x18c2eb4ae38a12 0x176434f4ae580c2 0x2ba61de83fe95cf 0x2442555c3bd1555) (w 0x16645564aeb8836 0x2bb62cc8686955b 0x1aa2577c5eb0ba1 0x18f43564af18c7a)) (q (w 0x2bd620d883095e7 0x2bde33486671161 0x1ff2557caaf0ff9 0x198c2b44af98836) (w 0x19cc2b44afb8cca 0x14645124afd8cde 0x13aa57fc4e1144b 0xfd2580c14b0872)))) (q (q (q (w 0x115c32f4b0386da 0x128407d847a960b 0xb343564b07802a 0x2c2e10783109613) (w 0x2bc631085d915e1 0x1e82586c14b09c9 0x7e41374b0f8f62 0x2c4e3ec879c9623)) (q (w 0xcba58ac451087d 0x157c2e34b1785d2 0x1edc2af8ac49633 0x2b162ec86ae8f6f) (w 0x1ee63dc87cb0f3d 0x171a58dc6210b82 0x1b6c18247b98f72 0x2c762d5860e860b))) (q (q (w 0x96c3cecad70f39 0x116c3574ad78b8e 0xd041a184ea963f 0x1d5e3e887569643) (w 0x1f443a54b238e72 0xd1c1d887390e97 0x2c9e31f8916964b 0x13aa594c5150aa5)) (q (w 0x176c3514b2b877a 0x2cbe2268552965b 0xd623c7c7cb0f1d 0x144c2704b318a26) (w 0x2cd622a83589667 0x183c30982050b71 0x12742518358966f 0x2cee25a83589673))))))) (q (q (q (q (q (q (w 0x11ea59ec39306b1 0x2cfe1ec84d91672 0x170a5a0cb390aa5 0x1e8430582590b02) (w 0x1b5436b87ab0e2a 0x1cb439787310dba 0x1acc19185db0612 0x144459846d58432)) (q (w 0x1b7624686828daf 0x9ca396caf10b81 0x2c3c2e2472f845a 0x207c40a80168e63) (w 0x71414e83328f43 0x2adc39c48158382 0xcc239cc3470006 0x6e400b42b5856a))) (q (q (w 0xcc410082f88373 0x130c2ac481f8666 0x1aa255bc34f06a6 0x11342704af188ae) (w 0x2d161cc85589687 0x2d1e449853d1129 0xfd22b3c5750acd 0x14543564b49877a)) (q (w 0x2d3603d87f49697 0xf642724b4f9112 0x3cc0b84b5189d6 0x164c5704b538a8a) (w 0x2d5e3ec86f496ab 0x1a0a5acc1a10aad 0x18fc3eec6b50fba 0x26ae4d5854e96b7)))) (q (q (q (w 0x13445aeca410fc1 0xb8c0874b5f8d6a 0x19c42b4403b8076 0xeac39c410f8cda) (w 0x280c18443a38746 0x15a60978b530757 0x13942708063078d 0xb34318865e96c3)) (q (w 0x17fe1ef85fe96c7 0x17025b2c2970c21 0x16a430a4b678bb6 0x2dae0c8833096d3) (w 0x264c5abcb570ed9 0x1ce25b6c13d09aa 0xd6220fc427083e 0x2cea5b7c4b70962))) (q (q (w 0x4c426a4b3b895e 0x17fa5b9c3a916e3 0x2dd630a860f049a 0x5c25bbc2cd0621) (w 0x5f44084b79825e 0x13cc26a4b7b8fda 0x2c46588827296fb 0x2dfe1fe802f14bd)) (q (w 0x5ca4e4c0631391 0x1d3a37dc6b50df6 0xc1d986d10e6e 0xedc2f885ce9703) (w 0x2e16189888a9707 0x1fca5c3c9df02e1 0x17ac4534b898816 0x2e3603e8a7a9717))))) (q (q (q (q (w 0x1af435b8b8b1141 0x1d8c4d0854e9717 0x11b450d81748ec7 0x2e3e20488a09343) (w 0xd1a50eca1d02e1 0xcd25c8c743080a 0x13b44d54b93852a 0x2e5e0fc81e4972b)) (q (w 0x1f9e35a87e70ecd 0x1ad25ccc9df1325 0x14244d54b9b8fc2 0x1f5c3ec8b9a973b) (w 0x26aa5d0c69d173f 0x1f643f04ba389e6 0x1d0c1a347d78fae 0x2e9e2a98896974b))) (q (q (w 0x1e4635a8a210f21 0x288645085990b06 0x1d9a5d4c19f1409 0x1f5c35147678f02) (w 0x19bc44447d78d6a 0x2eb636d87e89757 0x154a5d7c6b50616 0xc41fa4bb188ae)) (q (w 0xc8c1834bb387f6 0x18541048334976b 0x5e41984bb7852e 0x2eee0cf83309773) (w 0x15625dbc19f176d 0x1f2c3b74bbd833e 0x5e42ab476f8f92 0x2efe23e85528f93)))) (q (q (q (w 0xe0e1fa8bb30705 0x154a5e0c4a50aa5 0x10343f94bc387be 0x2f1e2cc8582978b) (w 0x1df45e4ca1908d9 0x1cf639e83469797 0x174a5e6c98b0ba5 0xc2a5e7c20f0742)) (q (w 0xedc1c14bd1827a 0x2cca5eac35917a7 0x3cc40b4b338772 0x2f6609e84d497af) (w 0x153a3a0c741068d 0x1f9435a4bdb82fe 0x161c0f885a68fcb 0x9143094bdd8b06))) (q (q (w 0x2c8e591834697bf 0x183a5f0c29b0fe5 0x1e043b84be38b2e 0x2f960a684ea8ee3) (w 0x174a5d6cbad0d69 0x26f44504bdf97be 0x2886510889c97cf 0xf125f3cbe71139)) (q (w 0x2fa62e885cf00ca 0x2f325d6cbad060d 0xb7c1984bcd8782 0x1d0c2f1834697d7) (w 0x2fb623e85588e87 0x2d7635a8b5d09a5 0x2fbe2ab84550ab1 0x1a825f8c209065d)))))) (q (q (q (q (q (w 0x16a430749af935e 0x1db409884d297e7 0x1db635a87e10fb2 0x5cc03e81a10fe5) (w 0x2fd603e81728fc3 0xd145704bf78262 0x11e0fe804695c3 0x2d52075c0cb01d5)) (q (w 0x6cc2b341fd867e 0x7860d681e08acf 0x10f20f4c1ad03d1 0x15ec32f443d8686) (w 0x19862bd86608cbf 0xdf22b5c1b30ad5 0xcfc1bf437d867e 0xae60d882b886ff))) (q (q (w 0x8c2220c3430881 0x6bc1194231835e 0x8de0d782368467 0xf1211ac1af0469) (w 0xd0c21f43c58682 0x79e0d681e6887f 0x19721c0c33f0701 0x6c415b465d8af6)) (q (w 0xf261a083c8856f 0xf1a2fec5790bf9 0x15dc2db43c78682 0x16d62bb85b48b6f) (w 0x18022ddc5770b75 0x15dc2dc46018af2 0x2c561a18b148b73 0x2bea582c57b1609)))) (q (q (q (w 0x6cc57e4afb8366 0x2d562bd8b6295fb 0x2692087c1b3021d 0x15bc2d249a58d7a) (w 0x19262b986488b4b 0xeca1b5c33706d5 0xce41d843b38672 0x87e0d3821e8763)) (q (w 0x192a2d3c56f0b4d 0x6a4153464b8ae6 0xa960d482a4854f 0x17a20e9c1a503a5) (w 0x15c42f345e98ae2 0x10be19d842e8bcf 0x872216c33b0859 0x6940ea421d834e))) (q (q (w 0xda619b836883ab 0x15821b3c33706cd 0x6ac2b145618356 0x264e2a089928ac7) (w 0x26b25b1c53716f9 0x6bc56649ad8d7a 0xad60d882b4959b 0xe8a5bec3391701)) (q (w 0xd0459f43a38672 0x2e0629b8ba2967f 0x299220fc33b083d 0x29745344ba3869e) (w 0x2fe60c0899294d3 0xa367c6cf0005 0x1b2400146d18da2 0x1b2e36580028d93))))) (q (q (q (q (w 0x152001c6cd0005 0x1ba406340558dbe 0x1b3637f81b6818f 0x6da36fc701036d) (w 0x1c140db46e98e06 0x1bfe39d8346836f 0x1ad21a3c73f068d 0x1fac36146b58fd2)) (q (w 0x1563ec80548d87 0x31a376c7cb0dd9 0x1ec437240c78f96 0x1bc63c086f08dcb) (w 0x1d12380c7d10f09 0x1f4438447038fa2 0x1c263e9874c8e0b 0x1b7a364c7d30d91))) (q (q (w 0x1f4c37f46df8fa6 0x1b2e3e186ca8dff 0x1cf2374c7c30dd1 0x1ea4001473b8f86) (w 0xd1e3d483468007 0x1b3a39ec7770eb5 0x1ddc3a046cf8eee 0x1cae39b872a8e7f)) (q (w 0x5a368c7370da1 0x6f400b41ad835a 0x6ce0d98016837b 0x5a0d7c1af002d) (w 0x6ec00b41b18362 0x1cde43b80168377 0x5a3a0c87f002d 0x20e400b474590fa)))) (q (q (q (w 0x1d6e44180168e9b 0x5a3bbc879002d 0x240e540178fe2 0x3e00781ca8013) (w 0x72a009c0130395 0xcf42b041cb90ca 0x158e19e85628ac3 0x158a2b0c56d0ac1)) (q (w 0xd142b345638ada 0x15ae2ba856a8acf 0x2bf23c0c34515f5 0x11445aa4785868a) (w 0x43e1a2810e8f53 0x72a0d9c3450365 0x23c439b41cb91da 0x1d0647c87408e6f))) (q (q (w 0x1d323a2c8f70e89 0x23f43ad474d9082 0x1dde47987768eb7 0x2db200bc7f9002d) (w 0x5ec2b447b18a82 0x1f0e35d8b808ad3 0x160a3e5c3551745 0x5b41f847d194b2)) (q (w 0x28643a984d708e2 0x2e6c3f187e51482 0x6fc2dc86148fa7 0x2cdc3eccab1049a) (w 0x1fae0998bb48fd3 0x1fc600780090361 0x155a3fcc5290aad 0x29045cd483989da)))))))) (q (q (q (q (q (q (q (w 0x21961d48b5e9083 0x26d243bc3df0c25 0x167c4da4879871a 0x1cf4392487d8b3a) (w 0x21fe03082348e7b 0x5ca441c0d70625 0x1b645a948f196ae 0x3cc2364a5993ba)) (q (w 0xe0a57ec7e715f7 0x1d441f84b55876a 0x2db62fa8b368ea3 0x4c41f88a5102e5) (w 0x6643f9883b00fa 0xf22528c1790342 0xff41fa8b8180be 0x18541268ab09747))) (q (q (w 0x2c3c3f24bb58c1e 0x2fee44f88a116ce 0x2ff607b80f50da1 0x13fc5b94bff82ea) (w 0x300e0d08bc49803 0x2e363f980f31719 0x301629481970aad 0x216a603c6d10eb9)) (q (w 0x302600780130012 0xccc17982ef0522 0x5ca605c89b0662 0x4c45a94c0d80ee) (w 0x66440b883b181f 0x1f5a608c179033e 0x1f5e44f88a10bb6 0x2f22609c84109a9)))) (q (q (q (w 0xcba5e4c6f7091a 0x14c1d84c1585be 0x306620e84e4982f 0x3cc5a9846d0252) (w 0x306e4ee86d90ece 0x134c26a842b0745 0x1dbc4d24c1d8a7e 0x1dbe212848d09a6)) (q (w 0x224c60fc6751111 0x67c40b81310ede 0x1504453863f1076 0x149427688a117de) (w 0x2eac4518511112a 0x223c44d83590a46 0x1dac269476f913a 0x134c521846c8ed7))) (q (q (w 0x3086212848d01e6 0x2cdc611c5d91741 0x2eac451863f09da 0x226c1ac8523114e) (w 0x1504452876f111e 0x226c1ac8511112a 0x19cc444476f911e 0x1db23b7c76f184b)) (q (w 0x309e449876d884a 0x149441d84ed0cce 0x226c1ac8511112a 0x1dbc5d588a3111e) (w 0x30a43338b469853 0x223c44d83590a22 0xbd4604476f8ede 0x134a5a3c89b05e2))))) (q (q (q (q (w 0x205c0988b5316ae 0x1a82614c179033e 0x1dae19181330ed6 0x17c0028a6107f9) (w 0x18742694c2b8792 0x184a616c6a10fd6 0x18743504c2f8bde 0x30ce3b785529863)) (q (w 0x173a61aca1b02dd 0x11443564c378bb2 0x30ee12486009873 0x2f2261ec5cf0bae) (w 0x205c2128c1101e6 0xbc0d64bc9833e 0x226c5f78358987f 0x6044d04c41911e))) (q (q (w 0x1882621c48d01e6 0x1f437d4c45957a 0x311e03e81748df7 0x11ac2e08b0f0ec9) (w 0x10941d483610abe 0x12745e488928ecb 0x226c1ac8c411866 0x2eac45188a5111e)) (q (w 0x26945438b669883 0x28ba543c63f0abe 0x11ba517c36100fa 0x2ecc42d49e593ca) (w 0x310a26fc4df1392 0x31260cf881700fa 0x18fc625cc2517cd 0x313e0c08b52989b)))) (q (q (q (w 0x4a42ab817914b1 0x12c4449881709ca 0x2254619849d089a 0x223c44d83591882) (w 0x127452e44b18ede 0x226c1ac84b10aa6 0x1daa258c76f111e 0x178c4da476b89fe)) (q (w 0x1094449476f8bca 0x20ec27f8c289883 0x3cc53d4c518332 0x12c42578c3298a7) (w 0x12c6447889b06b2 0x30ce368874906d1 0x30f262ac12909cd 0x4cc6164c57877a))) (q (q (w 0x13fc2694c2d89fe 0x2fdc3f94c598262 0x4a414f831297ef 0x31761758b6a98b7) (w 0x3a262fc2750665 0x31860b481650192 0x173a631c2eb0661 0x8fc2f44c6587b2)) (q (w 0x30222f4c5c70b82 0x13b43574c099136 0x31a63288c0898cf 0x135c02780bb0da1) (w 0x1692635c3a90b8a 0x31b633f85a583ee 0x266c2af861b0fba 0x1e543d285e90fc6)))))) (q (q (q (q (q (w 0x219421186ff0e76 0x17a65cd8b130752 0xea43d2c55f0b81 0x31be2ec85eb113e) (w 0x17ac638c29b0c25 0x1d26368874898e7 0x14b6296852f06b1 0x2f862058be10c25)) (q (w 0x2272578c45515e1 0x31be6378c758ce2 0x17a620284010bd1 0x2f8263bc5db0d39) (w 0x90c2f34c798bd6 0x30722f3c69d0d42 0x4c45c38173003a 0x102c3f9818f1076))) (q (q (w 0x307642c889902f2 0x228263dc671166d 0x126440b8c1d1816 0x1b642048495091e) (w 0x307645289dd0ee2 0x2b0263ccc79114d 0x18fc33f869d0b2e 0x28a43f1899b18f2)) (q (w 0x17840db4ac19736 0x1a7435082c303ee 0x18fc5ad873f0cfe 0x227c43285e90846) (w 0x307420284011582 0x1f8c5cd899b1452 0x229442c888d1132 0xcca2f4c4091142)))) (q (q (q (w 0x6343f98ac18536 0x152c2f44c1d82f2 0x2f8463788a698f3 0x17ac635889e97c3) (w 0x1abc42c888d0bb2 0x11ac1b1835d174a 0x2f84449842508da 0x2e6c3b387711626)) (q (w 0x13b4446889913ba 0x13cc45384ef09e2 0x31e420488a10bd2 0xbcc1778c088bd3) (w 0x31ae1ca860e97c3 0x165c637c29b0c29 0x31f65d588a298f3 0x15942e745e98bd2))) (q (q (w 0x1a1c162864898ff 0x192633688a2858b 0x228a162c2c50cfd 0xfc2640c89d0cd6) (w 0x2e9436883ad0106 0x227c07b84050802 0x216444688990bd6 0x22642028346875b)) (q (w 0x2dac5eb4c83911a 0x1d642178b5b05be 0x1424282883b1906 0x27743aa83ad114e) (w 0x11ac23780bf088e 0xeb61b087e31432 0x18f45ebcbe30cfd 0x2f5a5f1c8a50d52))))) (q (q (q (q (w 0x10bc5f188a70c7e 0xeb41e98c830eb2 0x11ac2378447017e 0xd843f18a191336) (w 0x224c27685e9114a 0x2bcc33f43ad9502 0x13b414d86150b2e 0x2f5e3f1899b0fe6)) (q (w 0x11ac23780bf085d 0x18fc6368b5a9907 0x140437f87951902 0x10042058bd7114e) (w 0x22944468899080a 0x266c1d686031502 0x5e460543ad8fc6 0xf1a5ebcc1d102e))) (q (q (w 0x16943414c0b87b6 0x65419945a58cfe 0x1bfc3ca85a4983b 0x1cec3ba850e98db) (w 0xeb61d68b8e8a1f 0x188c31080c50859 0x17b41dc85ce8e77 0x320614d83348eeb)) (q (w 0x102c3f98c85832a 0x2d6c16f85091076 0x19b445184091142 0x5ca643c3ad114a) (w 0x139c0948bd707d6 0x22742af85c10742 0x17642f5889f0ce2 0x1bf41d684ed17c6)))) (q (q (q (w 0x2c4c3f1899b0d6a 0x225464388a71736 0xeb43248b8f0bd2 0x2f5c4d543ad8a96) (w 0xeb420488a107d7 0x17a62fb86aa875b 0x179e39f87a70bcd 0x2a02324cb230e75)) (q (w 0x31da1d6c3ad183e 0xf0c27347a78c7e 0xb3432f4b8f829a 0x2f8e26e831297af) (w 0x18c635686310625 0x2f6a5e5cbcb0a9d 0x2f6e0a4883b0a12 0x159463f83d917d1))) (q (q (w 0x31fe1cc89f28acb 0x10fa643c1450629 0x2ccc644c4e701ae 0x322e1a985130772) (w 0x155a646c43f09c1 0xe645da4c8f8332 0x11f416f87dc9923 0x311a649c5590662)) (q (w 0x68440b87f301e6 0x224c6498179033e 0x225c45288a30c7e 0x1ad437e88a7075a) (w 0x324e1b0846a988f 0x3132623cbab188d 0x3256453855908fa 0x18fc2a9847d1895))))))) (q (q (q (q (q (q (w 0x205c2468c4c9897 0x32564538c95033e 0x2e3264bc0d91105 0x89c3004b8d8342) (w 0xc5264cc5d70b9e 0x128c2ac4c9b844e 0x1f7e2cb87de993b 0x2ed264fc4a30aa5)) (q (w 0x311a650c34f0b56 0x32744494c47983e 0x145441d88950eda 0x155c2768a070a56) (w 0x225c623889b111e 0x1f823b6c8a3075a 0x139c4ee81290db2 0x225c62386af07b6))) (q (q (w 0x1f863b68179075a 0x2fda64ec5f50d5d 0x1b640cc883b0342 0x12c43f0889513ba) (w 0x1db40bc83ad112e 0x2e9e1d68ba68fc3 0x35c5fbc3c709cd 0x328e5b0843f001a)) (q (w 0x5e41d68b8d112d 0x225c5d384b7102e 0x224c3f0876d075a 0xeb444b87e1193e) (w 0x2fa42d58ae08fc3 0x2dca5c6c5eb13e6 0x20ec27689dd0ee2 0x1f8428a88950a56)))) (q (q (q (w 0x2e9e62383ad112e 0x108c21580f10745 0x4c426984d502e2 0x216444c819d102e) (w 0x1b643b88bc502f2 0x227c5c688a113ba 0xe1441d8895174e 0x281c293852b0a2a)) (q (w 0x223c3b687e109da 0x225c62383e71136 0xeb65d588a3075a 0x2282211cc690d55) (w 0x199444e476d978a 0x147c28d83588fc3 0x175c1ef8c3a8a37 0xbdc1984ba78b9e))) (q (q (w 0x2fa634d85c0978b 0x1cb261dc47309c5 0x1394273841d0742 0x311e2f6860e8e5b) (w 0x31a621480f508e1 0xd6264fc5ed0b9d 0x127c1ac4ca58b5e 0x12cc1ac44a98952)) (q (w 0xbdc19a4ca78976 0x32ae33388929953 0xeb4656c6691111 0x322664484e0875b) (w 0xd841f48be90e75 0x17cc3574be997ba 0x32c632b86ac995f 0xc4418a80d50571))))) (q (q (q (q (w 0x1f8c54a86209967 0x32de32b8c08996b 0x32e61a883530961 0x32aa65dcae10b9d) (w 0x17646334cbd884a 0x19c44494cbf8b82 0x324e2128c929983 0x109457e4cc38fce)) (q (w 0x129425c8893102e 0x33162ec86aa95fb 0x331e1ef83db09c1 0x2ba664c3e90b05) (w 0xe844e14ccb80da 0x30b61918c2c9387 0x315c5d383531911 0x5ae0b584d2999b))) (q (q (w 0xe0a592c0531649 0x26fa667c3f50726 0xed44e24cd1889a 0x33561da8c8899a7) (w 0x1074275812902e5 0xfec1ad807708d6 0x9241184cd787ea 0x22742af858299b3)) (q (w 0x336e1fa89c506b6 0x3376048808d10b5 0x337e518874b0765 0x188431382c10c95) (w 0x338e2f986aa99c3 0x3352672c3bf07e9 0x4b45ff4ce786a6 0xef46664ce982e6)))) (q (q (q (w 0x1746378098999b 0x175c1fd8bb30b5e 0x3032675c88f0706 0x33be18a8ced8252) (w 0x52c27580d90625 0x33ce28d84e699e3 0x11b4235802306d1 0x33de2f886ae99eb)) (q (w 0xf542f34cf986b2 0x262c2eb45e78d3a 0x12f267dc3c11317 0x33f62f58c7f15e2) (w 0xfd2668c45519a1 0xedc64f4cff86de 0x137e06b84de993f 0x34061de89bf09ce))) (q (q (w 0x170a4d1c9a30a9d 0x6dc2ee860b0476 0x1a1c2c2873f03de 0x105420786410c86) (w 0x22644508be70b32 0x1eac2af8859111a 0x1f8c3c789a90f8a 0x340e44e8b9b1626)) (q (w 0x14c2682c6ff0e8d 0x66c1984d0786a2 0x342e2f586aa9a13 0x3422686c2df1a11) (w 0x190c0db823917c2 0x1a1c341873f0b46 0x10543f98d0d1576 0x60c40b841b081e)))))) (q (q (q (q (q (w 0x22844d489ab0f8a 0xfac42c888d1132 0x307c54088a51146 0x160a1f5c897195a) (w 0x6541984be186b6 0x34361768330983f 0x2cd2687c02106d1 0xa3c5194d1187b2)) (q (w 0xfea689c3310666 0x337442d83c18782 0x10ec0a584ea90b7 0x345e1ed860e9a2b) (w 0x34661ac85af1769 0x1b125e9c34f17a5 0x2bc41ac40c18182 0xff2578c5eb18fe))) (q (q (w 0x2e061bb89c51702 0x12f61a783530979 0xfea3ecc3db0fb1 0x345c5da4d1b8132) (w 0x1f663ec8b369a3b 0x184a5b2c5ad16c9 0x26ec3434d1f8bd6 0xfae5d583ea9377)) (q (w 0x1efa690c7230549 0x4f45c24d238e7e 0x10545924b858252 0x2e6c5fd8b130b86) (w 0xeb444688990abe 0x2c9644f88a10bb6 0x28642378d0f14f5 0x1340b94d0f8fc6)))) (q (q (q (w 0x349610d81390b8a 0x28c43818bfd1a1d 0x14042a58415174a 0x165c5da4bfd8a0a) (w 0xd6c1da85831a1f 0x3402693c3fd07f6 0x13cc44a8d2989da 0xeb4448889707d6)) (q (w 0x34ac5928c749a57 0xfac27985050a02 0x31d645388a3112e 0x222c2358bdb1831) (w 0x4692870306d2 0x226420a8bfd1462 0x14042768859111a 0xfac27988950a0a))) (q (q (w 0x1de42ed83ad112e 0x27743b386d91352 0x2c942a58b9b1626 0x31d44498d01113e) (w 0x13b41d688911142 0x13cc44a85050a02 0x229c451889707d6 0x224469483ea8003)) (q (w 0x10c468c4369875a 0x4a427384e5076a 0x10c6693807702e6 0x19fc39d838f1645) (w 0x1e3c21888a50c7e 0x1f8c3e286d9157a 0x157c4d489dd1736 0x226c4478671113a))))) (q (q (q (q (w 0x1404276888d1132 0xfac27988950a0a 0x224c44f88a7112e 0x10c2591c3ad1122) (w 0x1922218c89b111e 0x10c4452863f092a 0x1f8c36c8abd0f1e 0x22742af89dd1736)) (q (w 0x22644498b230ce2 0x141428084ed111a 0x225c1f584f3112a 0x227c45383ad1122) (w 0x19fc1c78c6c8863 0xe3c51846498f8a 0x11a402585830d8a 0x4a45c3817301ee))) (q (q (w 0x1884062841d09ca 0x171c2e0869b0c46 0x2af43c78cd70742 0x1f8c36c87671626) (w 0x22742af89dd1736 0x21644468899184a 0x2254282850109da 0x224444b83eb09e6)) (q (w 0x34ac218889f075a 0x11a64518001114e 0x29ec5c380490181 0x118c23383650c4e) (w 0x1f8c55e878f17ba 0x199444e855f1736 0x1214518873f0f2e 0x118423484871502)))) (q (q (q (w 0x180c695889f0862 0x216444688990002 0x225c1f585050a02 0x65d588a71146) (w 0x222c44482af1709 0x2a7a060c17313ce 0x302218c85b19ba 0x11dc22f40c180ee)) (q (w 0x199c4528be70c7a 0xdb41ac843301c6 0x3041fd83fd076e 0x13b444d888f0862) (w 0x22441f584f51076 0x1fcc4ee86d9075a 0x38e44b88a10836 0x340c67084cb197d))) (q (q (w 0x2c4c44e86970abe 0x1cfc3df8b9b157a 0x223444c88a1082a 0xfac44b84f109de) (w 0x10c4071889e8863 0x319a071c8930002 0x17d463344318bd6 0x30341fd44339746)) (q (w 0x17642e083a1099e 0xd6c2c185970c1e 0x1b64589878f0866 0x157c4ee8b9b0fc6) (w 0x22740718431113e 0x444a88a31982 0x38e1d6889107d6 0x38c1f5854b112d))))))))) (q (q (q (q (q (q (q (q (w 0x3060608cdc81c7 0x1f9c518870319e9 0x223444c88a1082a 0x17ac3574433875a) (w 0x2ec09d86d088d3 0x3041fc83a109ae 0x1fcc011835b174a 0x106c236846b082a)) (q (w 0x277436c87670ee2 0x223444c84311142 0x41d6889110b2 0x225c1f584ef09e2) (w 0x225445180e3084a 0x1d7c57986488183 0x32745d1835b08d6 0x180c276888d1132))) (q (q (w 0x15f42198665114a 0x3041f584f109de 0x38c4518895084a 0xeb444888970002) (w 0x32fc1d786d087f3 0x8c1af80bd174a 0x2af4236846b0c4e 0x27745cd87671626)) (q (w 0x227c1fc889d0abe 0x216444688990182 0xfac27784f10002 0x228c0718425112e) (w 0xfac44b854b112a 0x782071c3690183 0x183c450436983f2 0xd6c2c185970c0e)))) (q (q (q (w 0x33b42e083fd0bb2 0x1f8c36c8b130f1e 0x227c2af89dd1736 0x138427289bf0742) (w 0xeb444883eb09da 0x228c612889d0182 0x2af426f872c87f3 0x227c2af8b9b1626)) (q (w 0xfac27683f901c6 0xeb444880c10002 0x2eac4518c25113a 0x3061a985fc8003) (w 0xed450584df09c1 0xfe61b883fc81c7 0x225c1f5854d0001 0xfae212846c8003))) (q (q (w 0xe841bb8c4109ad 0x11aa218c3fb07fa 0x314c4494433884a 0x133e31f8be68997) (w 0x22946378c4d18f9 0x11f42588b3b0732 0x223c44d8559180a 0x137e0008197114e)) (q (w 0x26822a5c9eb0625 0x29a22a6c0f3084a 0x224c1fa80f306b6 0x223c59d84a5076a) (w 0x2324c47d1136 0x26a4556485b991e 0x2dbc26588169343 0xe4c1fe80771672))))) (q (q (q (q (w 0x216c29484b10ab2 0x226c1d688910002 0x2dbc40b8181111e 0x1fcc447889b0ab2) (w 0x442d852909be 0x134452184708997 0xb4220847a89bf 0x216e1b68a5f000e)) (q (w 0x132e00081990995 0x133a3f3c7e70865 0x12941bb88a5166e 0x226c1d688910002) (w 0x1f9c44944cf88fa 0x1f2c1ef835b099e 0x155c23e8533069e 0x22440008cb90ab2))) (q (q (w 0x132c4538895075a 0x22943388be68fcf 0xfd41ed8c7a9503 0x2ab461184ce955b) (w 0x2ce4452863f1502 0x224400084a50946 0x13fc447889b075a 0x132c41d88a7112a)) (q (w 0x109461444cf88fa 0x133c556c8931503 0x229c44a84ff0002 0x133e3f384cb1076) (w 0x227c3d386671149 0x22845cd8a290b9e 0x20ec453889509fe 0x271430c8ae11786)))) (q (q (q (w 0x154c265853307b2 0x22440008cb9099e 0x186465d4b23875a 0x2c961d68891138a) (w 0x2c9444f879119b5 0x2f0c591860f0b2e 0x154c265853307b2 0xeb44488cb9099e)) (q (w 0x13fc3f38aad0002 0x132c41d8001112a 0x277c67644cf914e 0xfec0bc847309c6) (w 0x144c1da855707ea 0xeb444880011672 0x22923c8c88f1136 0x144c59d87e7992a))) (q (q (w 0x224c447889b0002 0x1922591c4cf0f22 0xed440b83fb00ee 0x22440008b3b0972) (w 0x5e4447889b075a 0x2c9462588a4964b 0x133c0008b230aae 0x2d245da4b23914e)) (q (w 0x2c9625883990726 0x5e425c8649102d 0xfec03b85130aae 0x10fc2714649876a) (w 0x67404c800d1392 0x2ecc1fd86490986 0xd3c28983b50aae 0x32e43c88b23164a)))))) (q (q (q (q (q (w 0x18641d688910002 0x3b453d4649899e 0xff41fa8b3f00ee 0x226c1d6889106da) (w 0x428984b102f2 0x83c67783fa8f23 0x2fec2e1888b0742 0x1f5c2ed855f0646)) (q (w 0x1bf45898ccd113e 0x227457086b51736 0x5e430c84cb1076 0x154c3c888a109da) (w 0x41d688910ab2 0x132e45384cf0c92 0x224c26586650fcd 0x19242a985590f22))) (q (q (w 0x33aa265c001099e 0x199468c8ae1077a 0x1f5e30c889b111e 0x18542eb80a91329) (w 0xfec1b7839515c2 0x18641de8bb307ea 0x1884231867e8fcf 0x1e3c54a899b0b06)) (q (w 0x22742cb855f0fc6 0x1f9c44f8ca116ea 0x224c3eb88a50c7e 0x144c25884cb0f22) (w 0x133c32485590aa6 0xeb444880011972 0x118e63e88a71136 0x3222265c6631145)))) (q (q (q (w 0x133e59d84a50a26 0x192623e8afd0001 0x15323c8ca0719f1 0x205c23e855702f2) (w 0x1dc2518893096e 0x2244000839307fa 0x13b45af47d7875a 0xfd421283a10fae)) (q (w 0x1e4425183931126 0x226c1d688911972 0x228c0008463111e 0x22742af8a208faf) (w 0x22441fe843106b6 0x4c40b98077075a 0x155c0bc81991076 0x118c447889b140e))) (q (q (w 0x1dc435a86fd0002 0x10c632488a513ba 0xd3c324c3931745 0x22443eb889f0862) (w 0x10c64518895075a 0x17d430786930d61 0x12c45038c9c8faf 0x4231888f1136)) (q (w 0xe4c63f8ba28fcf 0x10c43f3888b869e 0x10c623183ad1122 0xe844ee877116e1) (w 0x13b444a836d07ea 0x154c295883b140e 0x2244447889b0862 0x309c2318001075a))))) (q (q (q (q (w 0x20ec45184ed112a 0x421885530a56 0x1922218cbab08c6 0x314a3f3c34f15e2) (w 0x205c59c889302f2 0xe4c1fe807716de 0x155c2a980e30962 0x226c23184310a2a)) (q (w 0x41d68891111e 0x17ac34986aa8003 0x1a4c35643ad93e6 0xa5c6588c088863) (w 0x10c430786150bee 0xd641ef86aa8863 0x226c44783990d26 0x1d9444e446388aa))) (q (q (w 0x17d425488930cca 0x10c4231860f0bb2 0x223c23e83ad113e 0x228435f88a51136) (w 0xeb635d88a70d82 0x2d1c60486570d29 0x183c30a85f7052e 0x1aac1488cb68963)) (q (w 0x2d1c1974a218c26 0x16c451085f70c1a 0xeb42654a218962 0x228435f88a51442) (w 0x224435d88a70d82 0xcc21d6c895112e 0x324c3b486fd1822 0x227423e84a51126)))) (q (q (q (w 0x2d1c2d48bab1146 0x1ae445086b7114a 0x1ae445082910002 0x199c5564afd8002) (w 0x154c0cc84ed1076 0x2eac4518afd0ab2 0x2ab600086b7114a 0x17b44498765113d)) (q (w 0x223c23e8b3b094a 0x229435c88a11136 0x134a57ec5d90d6e 0x2fd437a8a41197a) (w 0x13b441d87f30262 0x154c0bc81990342 0x2ab43098afd0ab2 0x16a444e8bab1146))) (q (q (w 0x229435c88a11122 0x1f82556c0010d6e 0x22945d588a315fa 0x19642994afd8d6e) (w 0x154c34a8bc30332 0x2d1c6048afd0ab2 0x183c30a8291052e 0xeb44488895155a)) (q (w 0x1adc45286b91142 0x281a32cc001114e 0x2ab62ac8557096a 0x1a4c2a885f10d51) (w 0x300c55646939676 0xeb4448889b111e 0x435e88a50cb2 0x157c3e84afd9142))))))) (q (q (q (q (q (q (w 0x227444f83611926 0x183c2cb85a90d26 0x2eac2fa88931146 0x223c23e8b3b094a) (w 0x16bc25846939136 0x2ab43498553140e 0x224444a889b111e 0x6c05044b1875a)) (q (w 0x1d1c369836b00d2 0x1a1437f8ba505c6 0xaec31e84f9080e 0x294460486b109aa) (w 0x15f4520899b0dca 0xea413a82050522 0x2cdc37a86f70df2 0x17d45fa889f0c26))) (q (q (w 0x1f409887910796 0x20ec3f9849d1672 0x6640d08893102e 0x155c0bc8bc9033e) (w 0xe645d58a071146 0x226444d888f0b2e 0x11f44528859111a 0x228c32886ac8037)) (q (w 0x22221b5c5571792 0xdac2a8833105ce 0xa5c59c8c091126 0x183c30a85f50bee) (w 0x229444d888f0036 0xdae32886aa8037 0x184c2d982450845 0x2e2c4f985d3171a)))) (q (q (q (w 0x13545b983a1113e 0x4c45fa86f51482 0x281c293883b0fe6 0x5e40cc81a109da) (w 0x229400d85590aa6 0x225444d888f0962 0x196400083ad1122 0x23c4600401b95fa)) (q (w 0x108e6228760875b 0x183a258c6db0611 0x118c32cc35907be 0x115444d888f0fce) (w 0x229c35f88a50862 0x288436088a10d76 0x1aec45288a1114e 0x6c00086bf0d82))) (q (q (w 0x224c2128c508d0b 0x22945d588a3094a 0x333a349c0010d6e 0x155c1ec83df17e6) (w 0x223c59d84a50d26 0x1adc45288951136 0x6c00086b91142 0x20ea349c685112e)) (q (w 0x1ac665581991502 0x13b435b88a5112a 0x229c34985590aa6 0x132c34288970002) (w 0x445386b7114a 0x1bdc50c8afa8997 0x228c2ab84251822 0x2eac5038893102e))))) (q (q (q (q (w 0x223c25a84a50972 0x1a1444b88951136 0x2ce2349c47d0996 0x228c5e48893193a) (w 0x225444d888f1756 0x1af445085570996 0x225c0008693114a 0x22844458a070d0a)) (q (w 0x223c34988a50d7a 0x225c00d80011136 0x228a349c4cb0d0a 0x1a4c2ac88950d62) (w 0x198c342889709da 0x1a1444b86930aa6 0xdb442d83fc8d63 0x22544518bc91126))) (q (q (w 0x6842a98a070a46 0x132c44d86930ab2 0x22943428897111e 0x11ba372c01b0d62) (w 0x290450c84d51386 0x304407986f50dee 0x1b943368893091a 0x22940cf88170262)) (q (w 0x13b4295883b0d62 0x1a4c2ac88950aa6 0x1a1444b801b0996 0x22846378b888037) (w 0x229421884630d82 0x229c36088a10d7e 0x11345b044638d76 0x132e2fa85eb06b2)))) (q (q (q (w 0x118e44884630001 0x3cc53483610fc1 0x155c3f9817900fa 0x144c5ac8893102e) (w 0x229459d84a50972 0x11f444d888f0d6e 0x684218876c8d0b 0x1a4e06c843e8863)) (q (w 0x229c28a84310aad 0x400d88910d0a 0x1aba218c463112e 0x145444d888f0996) (w 0x224c20e8c488997 0xd3c2518c7f16c2 0x22840d087f30996 0x155c21888a50d7a))) (q (q (w 0x1a144538515111e 0x44488463112e 0x115c5a544318036 0x223c28a80e306b2) (w 0x53c27244639136 0x2b343288b1516ee 0xefc0038c091696 0x297c12682970656)) (q (w 0xe4c53f860f07ea 0x68459c84630732 0x155c68080e30332 0x225c45388a10a2a) (w 0x229435f86b70d7a 0x226c4478431195a 0x229a071c01b0002 0x1aec45288a11442)))))) (q (q (q (q (q (w 0x2292218c6bf0d82 0x445386b7195a 0x10c444b85530a2a 0x6071801b0002) (w 0x134a00dc24d0d55 0x18bc2ea40e38266 0x118e20588ae8863 0x22ba265c41b0fe9)) (q (w 0x103445f45d58812 0x1a1620687f48c5f 0x102c45a46b1915e 0x22fc20488b48dcb) (w 0x1d8620688ae8e8f 0xc62231c4630fe9 0x176c54d476d8456 0x1f8619186a28fa3))) (q (q (w 0x22fa3f3c5d5117d 0x20ee45a88178996 0x216609a81390da1 0x1496294852506b1) (w 0x22e4009800f10bd 0x223629186ae90b7 0xda2447c1490629 0x216a1b4c02f04ca)) (q (w 0x163413548918012 0x225604782709127 0x9ca44bc22b0629 0x22d244ccb1103ce) (w 0x1094522489b8aae 0x1345be489d8866 0x229e01b8272913f 0x2cc20fec61903f9)))) (q (q (q (w 0x35c27048f188aa 0x3cc5334a2189ce 0x29466238b3a948b 0x1392533c1790665) (w 0x1fd2534c455089a 0x1d4464946e58dca 0x290c235475186c2 0xab41884a8189ae)) (q (w 0x17441ed83c49537 0xd442624afb8bae 0x348c16244c18982 0x52431884e4858b) (w 0x22e444844c58a42 0xa5417983348c63 0xbbc147885a9123 0x216e44883310666))) (q (q (w 0x216c57ec1831031 0xbbc1984b2382f2 0x2cc61478332964b 0x22e44488b250012) (w 0x2c8e57e8b2302f2 0x2304159c2b30625 0x2f6409484251152 0x1d9c3b8817708da)) (q (w 0x217c07989dd0db2 0x1dc04680910742 0xe4c35b83fd07ea 0xd6446188b11426) (w 0x22cc4628b3b1672 0x22b428b852b180a 0x156423e8bef1172 0x2c8c45a855709da))))) (q (q (q (q (w 0xf6459e4a1382f2 0x20f259ec3fb07fa 0x284e5098b3f82f6 0x244509885b1031) (w 0x15642ab8bef167a 0x22e459188b502f2 0x30145b7485b915a 0x2c8e0a081629427)) (q (w 0x12245a3caf71185 0x3845914b5f8932 0xe0c33385b881c3 0x5a25b8c58b072a) (w 0x1aba5c2c1650192 0x7fc0f34b89849a 0x244046885e9717 0x2f260ed826a9757))) (q (q (w 0x2f6e18a80d50621 0x18c25f3c685117d 0x5ca5fdc2ef05e6 0xd625fec1310a82) (w 0x197a601ca0b06de 0x184a315c62b08a2 0x7341394c0d8516 0x273e1bc89ce9823)) (q (w 0x1f6260cca2509c9 0x1e343104c239922 0x309616682b88f1b 0x1882613c2810c25) (w 0x170a3dac9a50f6a 0x2c3c305858504aa 0x30a635987af136e 0x1a7a620c0d10361)))) (q (q (q (w 0x10344004c458bc2 0x312e11483149893 0x31360d781ad04e5 0xfec1bb80651131) (w 0x8644a24c5187fa 0x33642e74c6791a2 0x1e742e24c6d8bae 0x31d61de85d68f3b)) (q (w 0x31ee0e881cf1571 0xd9a63ec27b0fed 0x189263fc3371a0a 0x1c6c12c4c95957a) (w 0x32b6148832e9957 0x2af42e38a910c4d 0x106c3a24a919626 0x113c2734cb7802e))) (q (q (w 0x17f25f2cbe5087e 0x113c21f4cb9849a 0x32f61ca83fc9977 0x30e460c4cbf976a) (w 0x146659083510a32 0x1aba60cc7f916dd 0x104c5d24c398bf6 0xe545304cc18da2)) (q (w 0x33662ed869e99af 0x2ae266dc39314c1 0x188a034c06700d2 0xf6c2eb4cdd8abe) (w 0x1ec3fd4ceb8ba2 0x31244834ced8112 0x33e60448a7a99df 0x2142372c6e5115d)))))))) (q (q (q (q (q (q (q (w 0x22ba680c979173a 0x4bc42147478e8e 0x4bc4284d039196 0x14242a74d0591b2) (w 0x34962f785d09a47 0x349e49284091205 0x1c42182c3050d69 0x202a10ec21d0d9e)) (q (w 0x243a04d298512 0x22695c959001e 0x218a696c28304fe 0x218e469800f0012) (w 0x240d781ad04d5 0x30fa0d6c1cb001e 0x30fe137826b00b6 0x30fa431c01310c5))) (q (q (w 0x4c0d64d2f97b6 0x34be6978314835b 0x110626d844f0881 0x34c6355845b0cbd) (w 0x9243094d338d5e 0x109431f876a9a6b 0x268e4d186828ed7 0x89c69bc2d90621)) (q (w 0x8040fd826a9a73 0x17cc6988cae9a77 0x10f6227843c995f 0x92458fcb1f0cbd) (w 0x17dc6134d3193e2 0x34f61648310984f 0x2baa32ecb1f0cb9 0x13d442b4aeb8816)))) (q (q (q (w 0x102449b4b1f89e6 0x12644124d3f920a 0x13d441f4d419276 0x17ac3084d4391a2) (w 0x351e0fd81e69a8b 0x20226a4cb390ab1 0x2d441e34d4b8812 0xbd400443c789d6)) (q (w 0xae41894d4d85e2 0x354620588069a9f 0x20326a7cab51a9d 0x142449e4d538816) (w 0x244a58fcb1f108e 0x18fc4b74b27964e 0x203c31f880a9aab 0x356632686aa9aaf))) (q (q (w 0xfaa6adc361115d 0x157c45d47638ec6 0x357e20d87ec9abb 0x8ac6b0c3df0bf9) (w 0x34f46b1c6ad0d56 0x8ac57d4d6585a2 0x359e69e833095f7 0x251a6b4c22b0bad)) (q (w 0x1ff2624c9071892 0x1fea6b5c9030816 0x31243fdcaeb1a96 0xd3c1a8853295d7) (w 0x2a0e58f8a829893 0xcd26a5cc490aad 0x35843564d6d85ea 0x35be1688d618d56))))) (q (q (q (q (w 0x10f26b2cd650661 0x10f631d866d09b6 0x9c226dc1d91129 0x21e2019c02d0066) (w 0x9040f982c307a6 0x1ae4305869f0d3a 0x1a760bc85588483 0x34ec138805d046d)) (q (w 0x21e610081fb037e 0x156244ac5990c15 0x2f41524d3b8342 0x18c0a74d71857a) (w 0x35d617a832e9ae7 0x13526bbc2870c29 0x31242a94d798752 0x35f60a484e49af7))) (q (q (w 0x170a3c6c78d0b05 0x1afc4bf4d7f8432 0x1f92529ca53129a 0x137a4dcc55f1372) (w 0x4cc60944df884a 0x2374246881a9827 0x206433a88229b03 0x230c24688189b07)) (q (w 0x121c24688269b0b 0x20d4244894a9b0f 0x12644114d899b0e 0xba419a4d8b9236) (w 0x24a26c7c2831b1b 0x240a6c8cd891b16 0xcba6c9c8210912 0x1741354d9584fe)))) (q (q (q (w 0x314604a8c509b2f 0x9c2116c22d13d9 0x2dbc2ac49ed9b2e 0x8140ff82709b2f) (w 0x32fe1a78cbe9b33 0x366e1a783c907f5 0x2e8a6cec2f71775 0xe641a78b750a42)) (q (w 0xe646378d509b3f 0x13b42728a829aa3 0xa5c14886309b43 0x3696097883c9b47) (w 0x369e14782950c61 0x365a6d4c5170aad 0x277c5fe4dab8a52 0x36be04488ae9b5b))) (q (q (w 0x346a6d8c0f31031 0x2043684d1b9766 0x196c1ac4db3974a 0x15ae1a2856a9b6b) (w 0x1e123c0c5750f01 0x15d408747858aea 0x110606b8440821f 0x2fea2ffc5790bfd)) (q (w 0x6445924bfb85d6 0x22460cd88909b6f 0x34426c3cd871b15 0x6445e24d118682) (w 0x2f662a08bd89b17 0x1cca3f8c0130fe1 0x1ae459647338d6e 0xfae29e83ea965b)))))) (q (q (q (q (q (w 0x31625b9c53f16e5 0x151c5fa4c598a82 0x300629f8c0097eb 0x324a4f3c54113cd) (w 0x15146344c938a7e 0x303e0bd8c0e98d3 0x2dc26dcca970001 0x7146574b71867e)) (q (w 0x1f2e1a987ca995f 0x30825b0ca1516c1 0xce466f4c218a7a 0x330e29f8cc299bf) (w 0x2cf2628c00518a1 0x69c10e4b3d88aa 0x300e19f8c02843b 0x359228cc3570a31))) (q (q (w 0x1af44de4d65838a 0x2d6e35b8b5a937b 0x310a5aac34f16a9 0x15c43b74c438a8a) (w 0x2e361a48b8c8edf 0x1532540c53d1501 0x69463d454d8a82 0x21f62b7887c98f7)) (q (w 0x2ffa522c5451489 0x150c5174bff8a8a 0x328e50a8ca2945f 0x2962257c4af099d) (w 0x151c3e944cf8a8a 0x40400381028fa7 0x174403283c48203 0x72c3f841038b9e)))) (q (q (q (w 0x10ce29e8432878b 0x21923d3c6bd0f4d 0xd3c5c647f18a7e 0x227629e889c90cb) (w 0x137a3a8c5430ea1 0x150c3b244df8a7a 0x296612485fc8ecb 0x1b8e36586e30115)) (q (w 0x2e362c8863515c1 0x2f5a6ddca8d065d 0x13741e44bd78c5a 0x234c4314dbd80c6) (w 0x14003814e90c7 0x370627684e49b7f 0x16126e1c599117d 0xef41fd4dc58abe))) (q (q (w 0xdc2c78b8a9b8f 0x3726173832e8b1f 0x372e48b840b101d 0x37363f7840b1085) (w 0x1946e7c249046d 0x27b46e74dd18b9a 0x37240d64dcf84d6 0xba417381ac9ba7)) (q (w 0x375e1a78ab09bab 0x30223a8c3a90ea1 0x1842604c2e905ce 0x25aa6ecc5770af2) (w 0x184a6edc91706c2 0x375c2dc4ddd9b9e 0x377e6cd8a609baf 0x24326f0c06507f5))))) (q (q (q (q (w 0x20326f1c805081a 0x379e48a8de5881a 0x250a6f4c40b1229 0xb926f5c8050836) (w 0x155a36fc6df0e4e 0x16644bf4ded9a22 0x1941184def92d6 0x2aca6f8c5d10b9e)) (q (w 0xc8c3994ab3812e 0x37d6666893a9be7 0x18062e88ceb0c01 0x33ae4b3859912f5) (w 0x3c626c0131899 0x9fc14181cb1a5a 0x3c00987369bef 0x37e6141827f1a5a))) (q (q (w 0x2400780130eb5 0xb9c1768dfb92ba 0x246a6fec20104fe 0x37fe4a4892d07d6) (w 0x3806493863f1255 0xe02701c3a90b8d 0xef45d94e0586a2 0x382623b83f49c0f)) (q (w 0x184a705ca9d05f1 0x2dc41fa4e0d8bee 0x383e2ff861296e3 0x24b2708c3e300e9) (w 0xc42709c94b1842 0x33c18942d785ae 0x385e43f83129c2b 0x26d270cc1c514fa)))) (q (q (q (w 0x79416e4e1b85c6 0x1aba70ec007019e 0xa5c58b4e1f8a2a 0x388e21286209c43) (w 0x17a2712c5b30c29 0xc4232ec5f70cba 0x184c713c2d90492 0x38ae2948b389c53)) (q (w 0x3082716c1a10661 0x38be0988c2189fe 0x2582718c327036d 0x38ce4ae89590c7e) (w 0x1d6c473863f1a55 0x38cc004800f0026 0xb5e16b82689c6b 0x25d4405840d1225))) (q (q (w 0x106620c873e9c6f 0x17426eacdfd1ba9 0x4c0d94dfd8456 0x38e62ba8009001e) (w 0x25d271dc2a90789 0xcba71ec9790c7e 0x154a71fca7d04c2 0x18fc4614e419676)) (q (w 0xcba722c8c11c87 0x392617a8e478506 0x2f6c18a806302a1 0x392e07983ea80c7) (w 0xfd2726cd851161 0xfea667cccf067e 0x16643404e4f84c6 0x394e1158d2e9ca3))))))) (q (q (q (q (q (q (w 0xd141a0834b1931 0x164e2c983f69933 0x1b4256cc09715b1 0x139a72ac12d0256) (w 0xa341374e578292 0x396e154830e9cb3 0x397614782951c75 0x35ba187c141061d)) (q (w 0x12341f54d6f838a 0xb4452c86aa9cbf 0x8242dd82f9069e 0x34cc060865e8b77) (w 0x137403140c19ac2 0x398e1b883f69cc3 0x3996060824d1a65 0x9342e84e67865e))) (q (q (w 0x375c30a4e698c02 0xe842754dd78c26 0x370620e8dc09cd7 0x2e7e35b8b9f0e65) (w 0x1dee2a7877b0e65 0xa5c736c5ad0c29 0x30fe0a58c3e9cdf 0x39c6179819f0669)) (q (w 0x20ac00780130f41 0x1dda3d0c82b0012 0x2544009800f0012 0x4c00481ae8eef) (w 0x3c00488689057 0x217a434c90b0026 0x54008800b0cd2 0x39ce18f8c7a9217)))) (q (q (q (w 0x279c73ac12f108d 0x1e744f44e7782e6 0x36c43db479d8432 0x2c4c36c81750b86) (w 0x2a5c12d87150e32 0x25146a8890e8f6f 0x23342a6881a9aa3 0x86418a88db119e)) (q (w 0x33b46a887b7041e 0x14840ac8d9f0002 0x11541ac83930346 0x329c59d86ad152e) (w 0x198c333866908fa 0x17ac2fa860d0d2a 0x242c35585790bb2 0x28fc33c833102f2))) (q (q (w 0x1ede197829b04ea 0x1edc32b86690c61 0x1ede197829115b6 0x242e2bb85790c1d) (w 0x235446787511199 0x39d23a8c8d711b6 0x17dc3184d51827a 0x1edc17a82ed05e2)) (q (w 0x1ede3db868b0d56 0x367e45482191179 0x20cc35f84991355 0x21d26d8ca971292) (w 0x39d600780130012 0x5a40b1805700e5 0xbc11b826e80af 0x4c441f4e79800a))))) (q (q (q (q (w 0x39f673c81e69cf7 0x39fe40d80f31199 0x3a0640c80f31161 0x3a0e0c081831001) (w 0x278612d89e113cd 0x39d2742c00f002d 0x2439b4e759282 0x1cde4a7800f0026)) (q (w 0x1712695c0131a55 0x2782743c5d90742 0x32ac35a49e180f6 0x3a2635c87e49957) (w 0x3a2e1b0808907e1 0x37fa746cb5718b1 0x27a445e4e8f8ece 0x3a4e2ed8d7e9d23))) (q (q (w 0x211429488e516dd 0xcca472c4a7123e 0x115c2614e958512 0x3a660ec82709d2f) (w 0x4f474dc07b02e5 0x3a7e10c89e09d3b 0x2e92750c5010e7d 0x3a82751c5050a02)) (q (w 0x105475145058a0a 0x96c00f81d49d43 0x1dc6e3401f84b2 0x1b34382801e9d4b) (w 0x1c1620e8620803f 0x1f12753c09106f5 0x2c3c2e1479b8f36 0x3aae1de8a209d53)))) (q (q (q (w 0x1b12756caaf1235 0x17341fd4eaf8272 0x3ace09788449d63 0x3a262ed8ea91d11) (w 0x174a258c4b10d69 0x29aa75ac5ed076e 0x156275bca0f077a 0x16fc26a4a139426)) (q (w 0xa2c19945bf8d46 0x3ae628b8c8e8d47 0x335275dc19f1b2d 0xcc266ac3530a26) (w 0x36444d54ebd8332 0x3b062d586149d7f 0x28fa60ec2891839 0x92c0af4ec38592))) (q (q (w 0x2dce5ab8b729d8b 0xbc5c54ec797ea 0x3b266c887dc9717 0x192a712ce2506b1) (w 0x145453544498892 0x2a5c7644ecb952e 0x3b3632686ac9d93 0x1ab2767c2ef1775)) (q (w 0x351443c4ed185a2 0x1af472848798412 0xef44c58c6c9a8b 0x29fc1ef83589317) (w 0x4d47574e518c26 0x3b4e59d85589d5f 0xc1276ac2f10661 0x144c76943058432)))))) (q (q (q (q (q (w 0x14a47694ed78aae 0x11243134ed38aae 0x289435644498c46 0x21404086ce9db3) (w 0x1b4e32186d29db7 0x10f2728c4551ca1 0x155a06bc63b01ae 0x684556443d8a56)) (q (w 0x7e10c801e9dbb 0x184a76fccd71691 0x17e46524ee1851a 0x21e22fcc6130c2a) (w 0xb443554879850e 0x3b8e2af8626994b 0x3b964f6823704d5 0x19a44584ee783ae))) (q (q (w 0x3bae0548dc69dd3 0xfda776c07b0ff9 0x195c6b04eef8742 0x2e6c58985c69de3) (w 0x21945034ef38abe 0x3bde58285529deb 0x2cec2aa4ef99696 0x3bee0ce85568aab)) (q (w 0x21b277ec06d02d1 0x22c417382e91662 0x18fc42b4eff8662 0x121c6f44f0190a6) (w 0x25fc279893a9bd3 0x3c161148c869e07 0x153a783c41b12f1 0x25c1384de99bd2)))) (q (q (q (w 0x153c20b8ea29e13 0x3c3603d8a7a9e17 0x2032787c09704e5 0x37a66f4854f090e) (w 0x37a46e685091b95 0x373620d88509b97 0x37a645d85a9117d 0x3c46489840b1015)) (q (w 0x25da789c42518b1 0x3c562a7841b090e 0x349278bc6b9128d 0x2240ba4d25844e) (w 0x3c4154f1981e6 0x39545d2482b8396 0x1dc423284d29e37 0x4c00781509e3b))) (q (q (w 0xf5e1eb8b7c9e3f 0x11141e680851b65 0x134c26a8bfd0856 0x26ac520838d0dfa) (w 0x4c427a8b9b0d6a 0x36ce03d880c96fb 0x26ac4ee8f1d170d 0x1d9c266846c9e3b)) (q (w 0x13364ee89ab170e 0xae4006823517b5 0x385e70b83109e43 0x2e92695c9591a55) (w 0x17346054f2399d2 0x38ec70b4c0b80ca 0x203c27987fe9e4b 0x3ca602d81509e4f))))) (q (q (q (q (w 0x3cae4288131126d 0xc62796cb7317f9 0x2e9278fc82b1e3e 0x2ff2797c5070a06) (w 0x4f478e4f318dfa 0x3cd60978b869e67 0x340e67c8d03170d 0x3c7609e84f51e39)) (q (w 0x3cde2b9856f0cfd 0x2ff279cc1370e71 0xf3426a4f3b8db2 0x3cf62788b9b1482) (w 0x21ac48c8b7d1089 0x3cfe49388e3123a 0x3d06002800702a1 0x3a1278fc3c51e3d))) (q (q (w 0xf12742c0090026 0x14d42744f43859a 0xd0c1a683410696 0x3d163e188c48687) (w 0x1aba7a3c13d1151 0x2b744b84f498bfa 0x3e637580f895bb 0xf12375c4051d45)) (q (w 0xa647364ea39c1a 0x3d2e15683128533 0x3d3648785db1221 0x3c00480130e99) (w 0x2400987448e9b 0x23d44da4745801e 0x21924a9c87b12a6 0x13b427449b58ca2)))) (q (q (q (w 0x3d3e210873889d3 0xfaa5e8c21917a1 0x135a0b5c42502d6 0x20aa7a8c13b075e) (w 0xa5c1e24f53848a 0x5ca7aaca350182 0x3d660bf8f57825e 0x201a798cf310ee5)) (q (w 0x3d627adc8d71d3a 0x235c487884f0112 0x2240bf8e769eb3 0x3d764678905108e) (w 0x3d7e0bf81850fdd 0xcca7b0c1c51ac1 0x4bc5454f638336 0x23744bf88551ecb))) (q (q (w 0x3d765fe8f5c9ecf 0x3da636086bb12f1 0x3dae46589e9121d 0x3db646c821912d9) (w 0x3dbe0e081c50539 0x2362640c19b1901 0x4bc5fa4c7d98fa 0x5e40c888491ee3)) (q (w 0x3dd60bf8b789ee7 0x3d7673b8f5d107d 0x37c27bbcda51151 0x5f44244f798af2) (w 0x3ace75988cc9ef7 0x36b27adcf5b1269 0x36b648c87fd00f6 0x5427bec2971a3d)))))))))) (q (q (q (q (q (q (w 0x133251cc3131472 0x1ff2266c48901e6 0xb9c6fd4f7f9e1a 0xccc198828f052a) (w 0x3c00488709f03 0x3c7449948718026 0x204278ec8d5109a 0x68a7c1c18302fe)) (q (w 0x3e16198832f0536 0x38323a2c9550e89 0x20ac1884e0d8522 0x21c649888709f0f) (w 0x24c651a8e3b1f0d 0x25fa742c8031d09 0x21527c4c8370932 0x142448b4f8b8a12))) (q (q (w 0x1ec0ba4f8d9086 0x25e428488509f1f 0x3e2e7c5897e9f23 0x1fb27c7c0f31f1d) (w 0x3e4e0b98b5300f6 0x24e274dce9b0ff9 0x28441a14f9596b6 0xa540ca8d6c8687)) (q (w 0x3e660ca83349f2f 0x215c48b808917f9 0x24ac60788569f37 0x2a0c75f4f9d906e) (w 0x6140c187ec9d7f 0x3e8617489fe9f3f 0x3e8e3a2840910d1 0x10247d2cf4d122d)))) (q (q (q (w 0x2d6c6954fa78c16 0x24a470086a09f53 0x7b40ea4fab9256 0x5cc5ab8d7883ab) (w 0x59422e80e883db 0x28644f24fad82be 0x31b24f2c7e314f6 0x3cc4f24faf877a)) (q (w 0x183c1908ae69f63 0x2b9e33f859710fa 0x3cc0c18cf9122d 0x2e540c18c1a9f67) (w 0x106c7934b958306 0x3ede0ca8ac09f6b 0x2e524eac9d51e4d 0x33e44824b958912))) (q (q (w 0x266c22582c49f73 0x16644de841507a6 0x1972162c9ab0fc6 0x17ac6f8465d838a) (w 0x19cc32e8ae11f77 0xfac50d89929f7b 0x33e446589051226 0x3cc2448183172a)) (q (w 0x60c4f24fbf8cde 0x3efe7df80f30912 0x60c7d987c31f71 0x6c27d9c0f30912) (w 0x27947d94fb99766 0x3cc2448183172a 0xc4c09484ce9f67 0xa72158c1830562))))) (q (q (q (q (w 0xb9c6e483311dd6 0x1e1465785d71056 0x133e51a83bd0cd2 0x11a419881591f09) (w 0xc4c41582e71c32 0x1edc32e8e3b0622 0x6540a84eeb946a 0x8bc1988e1d053a)) (q (w 0xc4418982e71b92 0x19a46578e3b10e2 0x29627e0c673146a 0xc4c3578e3b0bf6) (w 0x26ac09484ed062a 0x3bac2668fc1170e 0x3ecc51a82b1172a 0x41c2a482531f7e))) (q (q (w 0x2e5607984890306 0x139c2758639174d 0xc4c28c86928c73 0x14660a485211afa) (w 0xa5c0d184cd1546 0xac41978331052a 0x2e541748fbf1f66 0x60c083854908c2)) (q (w 0x1a4e0ca8efe8563 0xff2551c32b1d89 0x6545984b95811a 0x131e1a984c69d8b) (w 0x3ea64438fa91bf5 0x138a7b3cf6712e1 0x38044de4fb3828e 0x36447dfc9251242)))) (q (q (q (w 0x2d6c4ba4fc19252 0x10247c64fc392f2 0x14246f74f8d8a9e 0x266c3ee86871e02) (w 0x269442646878fc6 0x8644b94f019e02 0x1a1c7e14fc591be 0x2b9a343c54f1f16)) (q (w 0x1f143ea82e10a02 0x26a43ee89ab07a6 0x36444908fc10c7e 0x21ac47188cd1252) (w 0x19a43398acb1256 0x60c08385490cea 0x25da573c66f0562 0x19a449449839306))) (q (q (w 0x3f1e24c8fc18cea 0x102c7c58ec51019 0x38627e4c9151356 0x3f0c4bb4e198552) (w 0x20246ab89a49f97 0x253a4d9c80d1366 0x37ec71d8e35137a 0x38ea7e6c2a90e8a)) (q (w 0x5241978313052e 0x142448c8cad108a 0x26ac3e182df124a 0x248470087dd137a) (w 0x19cc7e0892b123e 0x19bc15881830cea 0x247e1588fc715ce 0x21b24f0c9e11019)))))) (q (q (w 0x2b9e3db865d0cea 0x170a775ce211dd5 0x157c2768b13158a 0x248c4d58b9b0432) (w 0x24847758fbb119a 0x19cc56587850cba 0x152412986750cde 0x1edc1588183020e)) (q (w 0x3f3e1588fc7123e 0x24a200dc01b1ac1 0x3f4649089251342 0x3f3c15886751a4d) (w 0x1a4f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1139544862251368625),(15,411078879733990672527458590392676415504418),(25,96768768532615),(29,693282995252667918627511648273),(35,109962371203209),(42,126033247002113479417102347),(43,66498447125093785481150608),(49,981896331747737756),(52,16616688715103144019930474951534026758),(96,76473708765688922161709228),(99,127242468005662085500534803),(107,9003105606939358675099),(112,8117409665079062012051),(113,104575551798932480008347677),(117,116560246309013),(124,14462634676551925514246),(128,117659959230615),(129,8707921672962785788108),(135,1859799),(181,7018560508610434882981425517879329),(214,8412526042313250930856),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,14905419600110310195234),(220,873791246241448070),(221,873793445264703622),(222,873797843311214726),(229,107214464712872),(233,1324083581899038726),(234,1324114368828596230),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981128999046),(244,1035927981531652230),(246,264947581558443103175523385358),(254,124807925784691),(270,163425616307353245215308726278),(271,10994736881380184383498),(278,1062978716488294539),(280,837765199746654346),(281,1053944579064430763),(282,1053937981860438154),(283,1053944578930204810),(288,34714767393885933500583382057903757640672481845282),(332,132506654679185),(338,1378133375302656018),(339,1378164161628233746),(344,55313079050753001128321049),(345,133603213394067),(346,837769598262837394),(347,1089973376620331187),(348,1089971177462849682),(354,1427416492866838577283415079489927483971092512),(363,56524108186546687029100686),(386,38689574254271261716135983),(391,842270998262947987),(417,9298167939875755999388),(419,14794739153262386675778),(435,12027664488512367419398),(436,100067437764751),(437,139104530301109),(445,127007485706375),(446,1035945575865450695),(447,963883583378350214),(448,1035941177416278150),(449,8486466158039662133442),(465,2028466290842674116885172300431366),(469,1292566082363932698),(470,2535566148037980298539400262008846),(472,12175256455500821782538),(473,12175328513094859710474),(480,129206508961931),(482,1026919683100868776),(483,8634062630277010899082),(484,1053962173263995018),(491,262466865149147846887761592326),(501,12618090910408166268950),(508,113812943519879),(524,122407908650548009623896081),(527,2028466291749516060052333485178886),(529,1544798451580813394),(534,12470404365078758055954),(535,12470512453668838203410),(536,74055672631994578025996458),(537,12618090910408166268998),(542,139103321718941),(543,1089988771796639890),(544,133055739748507),(548,921139219441970303187357696050),(561,113261912653921),(564,139104396075228),(592,8412692696941886718105),(596,9187505488733838868674),(599,616567287988934789903635005634),(600,4722789854223926640666),(606,1117015867454570701),(608,1117015867454570648),(610,1139544311085883549),(611,9150593986187239162008),(613,100065222729825),(614,38689205319406831834234905),(615,5132048865247106874306229853077672),(621,792729753027223687),(623,34760011924705551143452694),(628,986403780672307293),(642,122408351372412926619615298),(647,2515266406971510306941989988876316),(652,9335142492817742848157),(653,8412710713539151020189),(658,8412728729037172129949),(662,9335079443521531822237),(677,8965991420965225054342),(678,34759975017706602023297038),(682,75264044999739153810210976),(688,194620672491619),(689,194621209395299),(690,601710194387062244390360170690),(691,15705358563),(692,3210003717241516040217),(693,16242262243),(711,128106460790951),(713,8523418192982236782734),(722,7627077366491404415415201427030088),(723,13282196226605859799080),(730,1117024664621465800),(731,1117024664621465768),(732,1117020816129196200),(733,5132063720527541468419681311613080),(735,517286689427102108695301729244003095109658),(746,113261912399969),(755,517250467903347459517702984790224400875586),(756,139104597450925),(764,75264524628591470422917293),(766,1080994218401956012),(767,1135037413930541228),(768,9298240006267967209642),(789,136355885244596),(791,131953609793553),(792,100067639132328),(796,623995230898868868974619549850),(803,14020088512500382261301),(804,8634058130525741744329),(805,13724936103172250435636),(812,72846340947973834312057026),(814,1139547061408899245),(815,1117027414004367540),(816,1135041812513849524),(834,100065222729807),(835,32155846252775201059788153728385475889915987689504),(841,117658281451606),(846,15101263905),(849,16174669984),(856,113261912653937),(858,28992077918),(865,14905550244087023403104),(866,14351864145614343323654),(867,120410415939723),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,1012671526458540489583735668770),(874,20771479611374824904953459660200058906),(875,8412728729038447247554),(876,3514655),(877,3547451),(878,113643749955257344492765209),(879,30225248653401504820248600),(881,1582191371073917348503010435743750),(882,123159128227984),(883,3514641),(884,14647165183078376472610),(885,123315045737123898500702274),(886,3449113),(888,3514653),(889,3383583),(893,4722789864667475034129),(894,3547423),(895,14499591248083033849922),(896,3187043),(897,3187015),(898,1666447868389384290),(899,990912328437547147),(900,3219787),(905,3383599),(907,3481903),(909,3547439),(912,3186995),(917,3350841),(918,7505387898412236316570225952514146),(919,1058442130840731787),(920,1914089222441615402),(921,14020088512500852293692),(923,1035926881885814886),(924,2028448957264014187361744988487686),(925,916177787583101432530488442964),(926,2777395),(927,14942313105852063088706),(928,1089951383434608754),(929,1010196855158188369478356107330),(930,1080962878159519856),(931,131956429406390),(932,12064467880474358923270),(933,3187019),(934,8412526040113757782044),(936,40213893525859272070707472436092682254),(937,3481935),(938,3514703),(939,3187027),(941,1116972981198831736),(943,3383639),(944,113261912399889),(945,21269980649851854681295169527417667606),(946,284758853980834210783664201807),(947,3514711),(949,2596457950851484377201857268244509),(950,1058448728716075162),(951,2535581007851665260734022372622370),(952,3514715),(954,1085496717980950733),(955,1053941280395296874),(957,21270183533375360128731592733323919392),(959,3514721),(960,2040035),(962,1859767),(965,3383655),(966,35063091988392191936053318),(967,3449191),(968,76473229087284363116740802),(973,1697916440328028202),(974,32644945066125572801159182),(976,810742502202212376),(978,13355960682703672369226),(979,114852565094406983399596124),(980,136355885244595),(983,3481969),(984,3394610777814538125334),(986,299616552599090951114170499154),(987,16980582641),(988,1670894292203814954),(993,563003285842886688),(995,3121529),(996,15101296673),(997,1013423729370775712),(1000,316950433158366410535554383914),(1001,38688983926947801589170246),(1003,9335174030110165246157),(1004,623996742093032377857938645192),(1006,4722911482202540408888),(1007,132502963200105),(1008,114852675792881974466011165),(1009,28186771550),(1010,28455207006),(1011,131955221250145),(1012,623996742093032377857938653384),(1013,11585118278274758623261),(1016,4722848418613416312911),(1020,123708816752797),(1021,131955220938849),(1034,1080963428049485968),(1035,131953610326113),(1039,1116992775226917016),(1045,1026919682631098536),(1052,15100805213),(1053,131956429209744),(1056,23287824478),(1068,15089733922307694616582),(1069,113811668475937),(1071,100065357152390),(1073,837768498281513018),(1074,76473487400253688167121097),(1076,927840490828922958),(1078,963869287847886934),(1080,981883686357368922),(1082,1008886590141939808),(1083,132505983885488),(1084,9335137971074227364009),(1086,2454431560583041301546289728946210),(1087,1053937981860438171),(1089,116011027546259),(1091,1135006073687965820),(1093,9335137988668561154249),(1094,139104060448981),(1095,120409073991837),(1096,11342651537),(1097,1049465718582927530),(1098,111225898316026438285582384),(1099,129205167055002),(1100,8486322025257252274310),(1101,120958494179424),(1102,34760011924706101771681818),(1103,262466865186225991416331493382),(1107,896312544523829383),(1138,8302030247994227081244),(1139,1134987379708313724),(1144,68917073748282960992862402),(1157,1974501),(1167,76169078720566700628369433),(1176,9334894775044746346664),(1193,594245071879327059109264850984),(1216,8264925050529462878257),(1217,1117024662808625249),(1218,196819561537603),(1219,196819561537571),(1220,1360113478899417105),(1221,8670987648569691291822),(1222,9150621011627119288416),(1223,9150621011629736509529),(1224,9150666047626010296409),(1225,1288079525166710806),(1226,783720353071489158),(1227,113813010899089),(1228,12550815771),(1229,3449209),(1230,3088753),(1231,139103322202272),(1232,38690090848697360352739384),(1233,2596448045819348736855267885908000),(1234,13872496542763753201752),(1235,2892063),(1236,27717009502),(1237,4722803383716721393696),(1238,36574286196931022469922886),(1239,11622025295916583059516),(1240,1035907086716551265),(1241,62478827583202574600534130421763080208),(1242,626471715477242924436937056437),(1243,3481959),(1244,38689869460746878073749542),(1245,4722911475605470642232),(1246,4464634545523806421080),(1247,1058466873409683663),(1248,15839617219),(1249,13892149319),(1250,127008023109834),(1251,1661887643309064234),(1252,13892804747),(1253,120960977592459),(1254,129206509478030),(1255,118211392708743),(1256,1058448728514674830),(1257,1117024664016781432),(1258,76171182054740908705554522),(1259,113812742398087),(1260,12550750235),(1261,8855419025868775497821),(1262,28723642462),(1263,19261292638),(1264,5030394144708060616257149094674464),(1265,13892698183),(1266,62566633954926678759440406),(1267,1288079525166710798),(1268,11142315338119512449038),(1269,8965991420966902775942),(1270,96768768655499),(1271,1364642366287462414),(1272,139104596893867),(1273,139104396075240),(1274,15101296793),(1275,1139543212648317130),(1276,1139513522478481561),(1277,123708548317337),(1278,963850593868234838),(1279,132503500562592),(1280,3416379),(1281,2580767),(1282,9335079445720152146073),(1283,9335079445721964413122),(1284,139102986281120),(1285,1139531116141191322),(1286,138552827412575),(1287,14362984543),(1288,107214867234971),(1289,68917073626653331433922705),(1290,14765744323),(1291,16980418780),(1292,3449175),(1293,2810143),(1294,28413003779752411122581526),(1295,963870386218524806),(1296,120960977551507),(1297,11745468576),(1298,9335079443522806939842),(1299,1117015867252981849),(1300,3416445),(1301,1013409982455160956),(1302,1135006074023149614),(1303,255042247670909129261018431505),(1304,14315123807345938333762),(1305,842274846687830140),(1306,2072805),(1307,102816686686381),(1308,981887535050621074),(1309,67706745750898610778406958),(1310,1058448728581857446),(1311,16174743727),(1312,3416411),(1313,2842967),(1314,3247018808625516978190),(1315,127008023109774),(1316,118211393167502),(1317,1116990023025008686),(1318,1135004421198839854),(1319,9335079445720555077792),(1320,616566986015765833424005963970),(1321,138555109933185),(1322,136355549806721),(1323,136354475720833),(1324,1080994218401956011),(1325,16174653600),(1326,117659421892654),(1327,932353986194964614),(1328,1035945575462789254),(1329,15369683039),(1330,68917073707743966135894176),(1331,1441825),(1332,120411087610010),(1333,14631485535),(1334,14362894431),(1335,1085464278965002406),(1336,136353804124255),(1337,1008926173768187931),(1338,28411527860064937077555214),(1339,100617059377294),(1340,1035930179346415643),(1341,576512431497592846),(1342,102816619602090),(1343,132505715417264),(1344,27506309415048039130251290),(1345,1135030266030686301),(1346,3383659),(1347,309521584070648513799190675530),(1348,16174678121),(1349,94905289007684416478355482),(1350,1116994424628682904),(1351,132506721919137),(1352,1032508187134746197703323435050),(1353,972895727079022663),(1354,3449203),(1355,1835103),(1356,13392912720395093475376),(1357,133603213615274),(1358,132503567728809),(1359,118211392684167),(1360,981863891188064346),(1361,6826092539524871831700),(1362,1695939),(1363,1715930838837510218),(1364,12550750259),(1365,1058466323385409690),(1366,9335174022963675021472),(1367,1080981567977562198),(1368,1135037413930401964),(1369,113811198763143),(1370,102816753819802),(1371,9150598488137598763160),(1372,2028404384168011861222355525255174),(1373,113643749955256794804297784),(1374,3416435),(1375,11142315338119445266446),(1376,16174547089),(1377,136905372336297),(1378,16980344941),(1379,14362230870),(1380,1761394),(1381,933974),(1382,1053943479552794762),(1383,16175136943),(1384,113810661818503),(1385,13651153631026661179442),(1386,8633913992245169733770),(1387,32342381569822541354450958),(1388,113811198918791),(1389,16174743721),(1390,9150639005139001606187),(1391,986402131606552718),(1392,16242229475),(1393,114852675792886373586575389),(1394,129207784136843),(1395,76473487400225098314350678),(1396,1058466322848465038),(1397,131956429406352),(1398,113643749955255696299327544),(1399,1139543212648317098),(1400,76473450479740094625972418),(1401,16980344949),(1402,1080947479962386449),(1403,2039894),(1404,963849492678582358),(1405,71032730812578761746538634),(1406,100065759469601),(1407,76472970792326687528386754),(1408,986406529451647123),(1409,118211393175753),(1410,1117027414004408500),(1411,68916704763853643288092819),(1412,139102986346675),(1413,12550815787),(1414,990912328639144083),(1415,3481963),(1416,96218677321870),(1417,3416427),(1418,1103514963975757970),(1419,12282364073),(1420,13355960682153647882282),(1421,35063092006408789468790858),(1422,132506990731465),(1423,1135026963334570077),(1424,14698438810),(1425,8117409653533988520083),(1426,12148015257),(1427,9298248997517256466510),(1428,139103322202328),(1429,1058466323049865370),(1430,14020088508102268911676),(1431,123709823819987),(1432,11611144337),(1433,1058469622188753101),(1434,8412710712439907877058),(1435,9150670557827942875336),(1436,8412728726839155589314),(1437,9187505493132019597506),(1438,8412710712440109154446),(1439,100066027380761),(1440,8412728728488423030978),(1441,990912329109119178),(1442,128108205777056),(1443,12214796374),(1444,129207314800838),(1445,139104597319899),(1446,100065222189071),(1447,100067236249615),(1448,120410617782426),(1449,1288077324331466777),(1450,8486488679886425268418),(1451,2842911),(1452,15101296785),(1453,4612231017210527285304),(1454,4722789871818260496410),(1455,100062068416537),(1456,8634067138824709456076),(1457,12765709902292852490266),(1458,132506990731433),(1459,13356005721448725102666),(1460,136905372786864),(1461,12349317273),(1462,76473708761179824573751496),(1463,8412728726838417309849),(1464,128106997825704),(1465,10588913034053053702173),(1466,9298244509318241878237),(1467,134702725243050),(1468,10551960980964577091606),(1469,702645114417455128),(1470,174243681544441050604823563028229368578077),(1471,932353986195153040),(1472,8634116677871190270156),(1473,1139539913509298381),(1474,990879889489027212),(1475,576512431497625622),(1476,139102986313901),(1477,1049465169229701263),(1478,15235178663),(1479,1058466873409495179),(1480,123314123386402266375880770),(1481,101166412464273),(1482,113812742217867),(1483,1035925232752582790),(1484,4722789871266356789270),(1485,27918336094),(1486,38690238350587407785787421),(1487,4612231017210527318076),(1488,4722929496601989464156),(1489,1053962173465329862),(1490,15052993570294320398402),(1491,9298240006267967611082),(1492,1139536065151385753),(1493,932345188222902415),(1494,4722789854223926706202),(1495,4722789853673566847002),(1496,134705275699413),(1497,13893189767),(1498,1135039612953886924),(1499,132506252026009),(1500,1507361),(1501,15101001881),(1502,15101264025),(1503,15101296729),(1504,136904298954967),(1505,130307229155533),(1506,16711418009),(1507,13208413754460270772294),(1508,1040428282691272873),(1509,2596388618048186536256528225402902),(1510,129758144356491),(1511,129758143275051),(1512,11585037213481465954351),(1513,8671005660219421860034),(1514,581901340111435754874072531138),(1515,136355885252787),(1516,1558296054712582203),(1517,12550750355),(1518,7302553858654636807934968194465862),(1519,1085497268340605101),(1520,1612398074985767010),(1521,995415927796752562),(1522,599229175598864247485581377675),(1523,131953610326095),(1524,1247046469598402444111371694857565554346160134192789567782743683227720),(1525,1310777),(1526,15100805209),(1527,15101239456),(1528,15637807273),(1529,136905372827879),(1530,1288072926284955665),(1531,70730278001249820706291850),(1532,10551947470165225160721),(1533,12416549017),(1534,1288079523354746894),(1535,1012721393541574235948188811274),(1536,12765709907790410670109),(1537,626467483757186866425871523994),(1538,123708816728209),(1539,12507189738243388162054),(1540,833266548055834670),(1541,130305953980587),(1542,16175169711),(1543,1288079527045734425),(1544,96218677100583),(1545,38689094629935189449990173),(1546,1441849),(1547,12175256455500821782571),(1548,68917073730254814762475673),(1549,544759810696981091521898217497),(1550,11745337489),(1551,12349317265),(1552,309521584070549423607305682969),(1553,5111781311226121239412234320969931),(1554,1103514961828012178),(1555,139104395583661),(1556,8620303888645783627377463232553007),(1557,579425459663930110101102878920),(1558,63145348290971402350547985950191345693),(1559,132506923172013),(1560,940873120095320660024565923891),(1561,2068998919981883390543564107759622),(1562,12654889790523656290318),(1563,129207784521837),(1564,139102986543277),(1565,66499000730108219589451930),(1566,9298240006267967471818),(1567,66195846802871445708161179),(1568,873796744135131270),(1569,4464503924086947323918),(1570,114852675792886373519163437),(1571,132506923630797),(1572,1135028616763613340),(1573,102816082509963),(1574,4624869764775942602002249773301894),(1575,1288077323928805393),(1576,968387731553378443),(1577,4722789869065521537038),(1578,120960977551387),(1579,76171182131347190535807180),(1580,1558314196654506013),(1581,12549775387),(1582,12282208409),(1583,1310769),(1584,66498742309027761852973196),(1585,12282232985),(1586,1062978719844114637),(1587,8634085135073625366571),(1588,1540294300318351379),(1589,132506990485703),(1590,8670987639222433071242),(1591,16175136913),(1592,16175169681),(1593,139104396075153),(1594,1058470171944542378),(1595,114852675792886373922201692),(1596,16174424169),(1597,2089335797133173826439968242941962),(1598,8855274904080005603375),(1599,247614002861602096447494873094),(1600,132503500431505),(1601,6937420966373282454330931436748870),(1602,132503500464273),(1603,102815746990219),(1604,8929215044004330766538),(1605,8929282601297611768013),(1606,73148129640483477639479442),(1607,15101296797),(1608,9298244509317235048649),(1609,103367400792108542938767439),(1610,1878064824006098994),(1611,14161502355),(1612,1135039063264878779),(1613,129205167038618),(1614,139104395952333),(1615,1085496717980852429),(1616,1135039612953878729),(1617,599233709292125307270466224332),(1618,139104060121269),(1619,9187505488733100589209),(1620,136901010129049),(1621,4722789847626051567654),(1622,16174743725),(1623,1139547061408850093),(1624,139104932823221),(1625,1089973926376145066),(1626,4722888963654916227154),(1627,8855094760100280189025),(1628,1080994218401956017),(1629,1089992620221554834),(1630,128106997817486),(1631,9298244509316563935374),(1632,18777373889417991571628968973523042310),(1633,38689869442725882091987023),(1634,16980541549),(1635,130306826453197),(1636,13208337187768711635019),(1637,53199119357155448965939336),(1638,623994928667413969166757707983),(1639,1035947225669820618),(1640,1058466323519676623),(1641,1040451924875927757),(1642,8929237562002467578061),(1643,1049465171377447046),(1644,114852675792886373922201660),(1645,1035947225669755014),(1646,13651113095330943262770),(1647,262473514573395310948597170186),(1648,921139219441970303187357958226),(1649,139104597401773),(1650,120410416398475),(1651,8929215044004330725581),(1652,8296213658008971232580548394459150),(1653,9150675058121249792105),(1654,113259361722383),(1655,1008919575893254240),(1656,120410080764051),(1657,68916852301775236653883546),(1658,6937391252185562137352696987500616),(1659,139103993299149),(1660,4722789864668481716246),(1661,129207784562827),(1662,76473708761182573084483798),(1663,127007486197961),(1664,5111761478491907765276557250854944),(1665,510087516992149416944947429398),(1666,1080966175620202523),(1667,8265136760399987286172),(1668,12349284497),(1669,139104597450987),(1670,16711606432),(1671,1135039612953657449),(1672,1026942225639629000),(1673,842261101517348988),(1674,1094495119531794579),(1675,132506722083019),(1676,623997044324487280414646960322),(1677,932356185218220170),(1678,1135039612953886923),(1679,139104396075184),(1680,1801471740275482642),(1681,871548477895258300936769241117),(1682,1085496717980688557),(1683,62266431794998465119248409),(1684,1089968428347703312),(1685,1089970077414260850),(1686,1026919682966675591),(1687,873801143859667114),(1688,9335169527057608974507),(1689,1139547061408858292),(1690,132502963724459),(1691,102816753836202),(1692,1058448729185902765),(1693,15101264017),(1694,102816753819818),(1695,1080983771161567322),(1696,9150566928848098377817),(1697,8264979100320718872634),(1698,13872496542763753201720),(1699,1035929631335964806),(1700,8412728725738905682080),(1701,9298172442926029996188),(1702,1121521663957368967),(1703,8929066406522781909138),(1704,119857236893723),(1705,1116971880478941263),(1706,8929278042715825545322),(1707,9298248963432396005392),(1708,139104933011692),(1709,927841585709375559),(1710,1035927977571737699),(1711,684626315781611544),(1712,1139544862251368620),(1713,76473561182699992212930731),(1714,9335133468024087371936),(1715,102816485294240),(1716,1058470170803527855),(1717,963883579619418198),(1718,136901010202784),(1719,1139542662825058485),(1720,1378133375638200343),(1721,914332989407846546),(1722,16711549097),(1723,132506721837225),(1724,104576031423286146071388186),(1725,9298172442927036965020),(1726,990912328639144093),(1727,13355929156955920621615),(1728,9150422813659485626426),(1729,10201251864),(1730,1116992773347287127),(1731,1008923974476701785),(1732,1117015863091470423),(1733,16711393433),(1734,100617126486176),(1735,100617059377312),(1736,1117015867252736089),(1737,7896134288640320413774),(1738,12349464749),(1739,8412728719690920362137),(1740,128104850071694),(1741,8634058125027780444298),(1742,16711950489),(1743,1053944579600277547),(1744,9298167934925336166493),(1745,132503366434993),(1746,100066027593755),(1747,100067639173265),(1748,123709756276893),(1749,68917073748269213271957657),(1750,4422095175458930591173324667355165),(1751,113261911859215),(1752,73148276912643758413807648),(1753,1116971880478531599),(1754,76473598022154291630325941),(1755,12147990681),(1756,15033810990),(1757,1116992774958588056),(1758,1053963822531436699),(1759,102265051635847),(1760,120406858768467),(1761,1080963974248079463),(1762,13208386729564038815782),(1763,129207314800782),(1764,12282405040),(1765,479159448337096241561647962776356321419296),(1766,1080949678985674769),(1767,8744810635517526139046),(1768,130305752514731),(1769,8412539553112133042344),(1770,8412548564159678480504),(1771,623996742093032377854448730280),(1772,16175112368),(1773,9298194954321929101383),(1774,8892384588107202551974),(1775,4746653365566915461945481910894726),(1776,113810930253963),(1777,1035941173657477222),(1778,1116971880479072335),(1779,1117005966950203505),(1780,1121524412534620262),(1781,1035951069262127206),(1782,8412728726838350250144),(1783,9298276032309361516649),(1784,8707921672960638042284),(1785,114852565094406981989916701),(1786,41875712504042078845023637939719962714),(1787,1026919682966675598),(1788,8486529193589360418918),(1789,1116991675178483832),(1790,1062978719843836079),(1791,846824135148410040490903928854),(1792,9298249001915302977622),(1793,13355924648408021327914),(1794,1035945026109628550),(1795,129207314800775),(1796,119311441715402),(1797,74962292980016535538368664),(1798,16980517037),(1799,9298244509317503254700),(1800,1067447680156934282),(1801,5030592244733914468032463946072089),(1802,102816283811987),(1803,1053945129088696492),(1804,1053945129424298158),(1805,164713282643592123120496281013406914592793),(1806,569508035411287266775788642451),(1807,139104060448987),(1808,16174735529),(1809,13651113095330339184727),(1810,72846193301954303540723881),(1811,1067455928440643757),(1812,8892172918375430095021),(1813,68917073748281861346967709),(1814,15101001873),(1815,37783396492986990186438681),(1816,1000293334364073782189368819741),(1817,1135043461781430389),(1818,76171477310752275358351477),(1819,1090003065044598898),(1820,124806650757288),(1821,8412557571359201657000),(1822,9298249016208954138736),(1823,6899911046516270555303),(1824,9187505493132220924098),(1825,1116992771535577203),(1826,1117025760709681269),(1827,12349464745),(1828,16711540905),(1829,12618090910408166268953),(1830,1117010367547113561),(1831,932356185419800747),(1832,8892357585753643434160),(1833,1058452577610760367),(1834,15089733908563463725062),(1835,990912328102273181),(1836,1085463728873414798),(1837,842273747780321434),(1838,8412557571359201697937),(1839,103367622207080622914215958),(1840,8154375214119725007003),(1841,932356187030143111),(1842,76473708765688922161709233),(1843,76473708765688922161742004),(1844,9298240006267967250602),(1845,120410617364555),(1846,132506654736553),(1847,16175128745),(1848,123706870669465),(1849,140212951860164038754699212614269315203082),(1850,1008905284121591904),(1851,86446239585475346231984142),(1852,70729023428980979902242951),(1853,837755298705260571),(1854,4746653355894328173782950527434919),(1855,963872585039691799),(1856,117659959230487),(1857,123154966257689),(1858,810742502202146832),(1859,1630433370859986986),(1860,4612194984015730294826),(1861,100949106390486919286439983),(1862,1292601818639646749),(1863,1062225701984066208323351543830),(1864,91282533276818569756532750),(1865,109412398870107956040917039),(1866,11745362065),(1867,9150688561780017922200),(1868,792729753027199111),(1869,708166385315672578778623901722),(1870,86441664500191848225308689),(1871,32342123247851515010088977),(1872,123315045795672343192510530),(1873,76473450448188506404946088),(1874,129207314800655),(1875,127007485730951),(1876,1914089222441812010),(1877,1058466873409659027),(1878,1080987070233706582),(1879,14351864159359312551942),(1880,1067482318196007054),(1881,963872585308356635),(1882,1085496716705767594),(1883,129206979223647),(1884,15101288605),(1885,1026944423790395545),(1886,15101001885),(1887,343045836467974861321531641225308195766304),(1888,132506654941360),(1889,132503299317935),(1890,11611119761),(1891,264946977058585738679263903761),(1892,614085967227338116651662868536),(1893,139103053725791),(1894,139104933011676),(1895,15100977305),(1896,139102986379445),(1897,9187505493130475733149),(1898,16711590048),(1899,9187505493132153733280),(1900,9335151504965135564994),(1901,14942159963120948363279),(1902,9335174022963675021457),(1903,71032989121046137846489222),(1904,132506990272657),(1905,13651108587333000773682),(1906,8633913992795529773222),(1907,70729023460506727251017897),(1908,16711860310),(1909,626470808782828656825180995736),(1910,963849490866233359),(1911,113812742193227),(1912,9335174029561348661420),(1913,38689869460746878073782314),(1914,42041744306580179925009874519949164738),(1915,9150688575524651630772),(1916,76473708765680674885296308),(1917,123709823328401),(1918,8117346603139205333137),(1919,117658482778198),(1920,7626810005901326202649757012918300),(1921,9298276025712023183453),(1922,102816082534539),(1923,1135039055814991889),(1924,932341891634348167),(1925,555399311443244053174594868276047936487441),(1926,4722789847075288956945),(1927,932341341542989959),(1928,1089984369185931361),(1929,12765709912188457246749),(1930,58491062446367912084334588903823769617),(1931,1080987064529297504),(1932,86441664482188444832104473),(1933,2028448957264014187361745726824454),(1934,38219726904670774854089209648387907616),(1935,68916815340722098231640220),(1936,599233708074473546525510582444),(1937,3189142691956841212730171111923271792595279886),(1938,70730573005027165586423976),(1939,9298140877039728304144),(1940,981870491076804751),(1941,1080983767806246939),(1942,32342160285471891928621070),(1943,123314123386407213708361757),(1944,1562799100624347150),(1945,316941969976585272188394233888),(1946,4722789853672358780950),(1947,1693423836756484184),(1948,16617195854582279560451134473835200518),(1949,1932094270068727822),(1950,4722803383716654194714),(1951,40213568967672790863403695985217888288),(1952,119857237680263),(1953,1103507265045233832),(1954,9297978721614217019424),(1955,102266795941915),(1956,9335133493865228107948),(1957,133603213615258),(1958,8855491110951476633678),(1959,156546505898354161178027518096747805097990),(1960,12765628835850292445195),(1961,1026919682966642856),(1962,626472622208496599064076755116),(1963,10551960980964577091598),(1964,5801348564849305900786211604906031),(1965,5801348568476083305586903398866976),(1966,47524322924691855512473328262301614094),(1967,85771571437601),(1968,1139544862251368629),(1969,11812413585),(1970,11585118287070851620893),(1971,777502516148493539412450148399),(1972,138554572284001),(1973,747786513489713412628992614414),(1974,8855491099955487432747),(1975,1080963428250927248),(1976,10551893426970166534161),(1977,708169408257676631735406125073),(1978,10551974511006724628502),(1979,102266796474395),(1980,8671001163215454716076),(1981,1008892084880678929),(1982,139104396075177),(1983,529881862866438752823887003670),(1984,1116993323640430712),(1985,85772108308513),(1986,1085490667847909528),(1987,8412557569709867106472),(1988,9298275989428407902297),(1989,9298275991627162722397),(1990,58491143491834867644131432116072939552),(1991,86441664482170851639369745),(1992,9298239962829606887517),(1993,708147646965468552576171769882),(1994,599228870083524056006584369208),(1995,136900540342417),(1996,101166882201745),(1997,708177872398634426966338822176),(1998,86447494225315227971321947),(1999,83572548182049),(2000,132503433453728),(2001,8855364995871413698657),(2002,9298240005716868702286),(2003,61149599567608198992587028488545640496),(2004,5111781311526360184714158991409208),(2005,7707939646129764596837884078243900),(2006,54407565547911714012545164),(2007,71032730817082911062605962),(2008,62566633954926678759440409),(2009,8117553796212875042955),(2010,9298140877040802078813),(2011,16174522513),(2012,7637861880305124786314),(2013,76473450479738993033724076),(2014,626472622208528154498507923630),(2015,5111766455643270713876262396035158),(2016,12281905238),(2017,623994928666900496128685047864),(2018,9298212957725321977899),(2019,824212064096141337),(2020,41875712414890142560917035444947583008),(2021,623996742129952822722942402616),(2022,2810231495336859307096779831862657025393279064),(2023,72844532716626470397927449),(2024,5030631862445601658488030388469816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21140e8850318fd 0x181c34985850b06 0x106c2078d7f0ffa 0x157c20a8b130f1e) (w 0x248c5cd87e31356 0x249c4908925119a 0xef479f4fd3923a 0x33ec3fe8c6d0d26)) (q (w 0x19d44928fd30836 0xf9c1298ae10306 0x19bc3398d271f8e 0x3cfa349cfcf0562) (w 0x1ff460f8295099e 0x2494129832f0836 0xb9c174886c9fa7 0x30527e9ccaf1fa6))) (q (q (w 0x3f4c70c8fd11cca 0x94c33986750cd2 0x1a4c3378d271f8e 0x60c158891f1f9e) (w 0x1a4e126829c8563 0x1fea48fc1910659 0x27946814d2793ca 0x3f1e7598e9a9a07)) (q (w 0x233a7aecced1eb9 0x3c2a7e7c83f0262 0x19d46c18d9117fe 0x1de436c81730272) (w 0x61403d89a913ba 0x207440d88370fda 0xac42a488291026 0x3f4601b81e49e17)))) (q (q (q (w 0x2a0c7e3898b1b95 0x27744d587790db2 0x3d7c2a482531352 0x215403d8f569fa7) (w 0x3f1c24388dd101a 0x3f4c4ef8f579ebe 0x3c2c33a878516d6 0x14244084f0b8cd2)) (q (w 0x2ee460f8d911356 0x19d46848549106e 0x3c2e15886691e16 0x201c40485db1129) (w 0x38f466e4fd3901e 0x35527eac97512da 0x18fc66c4d558bb6 0x25944b5896712c6))) (q (q (w 0x1784210887c99b3 0x188c33f82bd07a2 0x2d6c7798d7f196a 0x20d410c855f0c7e) (w 0x20b46c18d911066 0x207440d8837105e 0x2c4c4d487c51026 0xb727ebcb9b157a)) (q (w 0xe745bf812301d6 0x1fa41a883950732 0x5ca075cbb50aee 0x26cc03d841b1a0a) (w 0x2a0c1a18b5501d6 0x340c4d58dcb01da 0x94c7af8fc71eae 0x1b644d487c50ef2))))) (q (q (q (q (w 0xac47eb8b6b13ba 0x19cc33a866f0a92 0x3f5c6848f0b0cd2 0x3c2c33a866f0cd2) (w 0x3ae15885490ce6 0x15241a1c6751d91 0x19bc419863f05be 0xac41758835106e)) (q (w 0x30ba075c0eb05da 0x26243f6439d8522 0x2dfe1978c1f04ea 0xb9c174865d0f41) (w 0x86435a871b16fe 0x206c3378fbd105e 0x3ac3db82b104a6 0x20c460f8d5e96ff))) (q (q (w 0x340e62e82b116fe 0xba43d08ec51abd 0x2dfc4188d0305ce 0x19725bfc2b118ba) (w 0xba43d08c5d8cde 0x15243db8f8505ce 0x340e1588b7f01d6 0xf061de83c118d9)) (q (w 0x161405e82a11ce5 0x8642af8baf0962 0x2b842cc83c1105e 0x2044108673105a) (w 0x1e3c0b980770112 0x27743f188250db2 0x19a441a8b7d170e 0x20a4129866f1066)))) (q (q (q (w 0x4bc7c1881d1026 0x20c440d8b7f1022 0x2432681c2b11a06 0x34243fd4e738812) (w 0x3d5e0cd8efe9e17 0xcc403d819b1019 0x237442a812f02e6 0x2dfc4ee86d90cd2)) (q (w 0x1ce27c2cd0305d6 0x16642258987130a 0x3c744d284150102 0x31b41de89db1cee) (w 0xf4c07b80f519f6 0x121c4d58f3713ca 0x277436c89a90f8a 0x279612987e30f1e))) (q (q (w 0x233a78ecf571f8d 0x27944d58d431316 0x1b647858f1d090e 0x94c570854913ba) (w 0x3ac1298fbd0cea 0x19e468182eb16fe 0x279633786731f0a 0x29e4396c55f0e59)) (q (w 0x3d7478881730252 0x213a6a1cf5919da 0x29e409788530e5a 0x86458c472d8252) (w 0x201c402880b0742 0x3c2e03b807b07f6 0x3c2c73b872d02e5 0x1ec20b8f228e5b)))))) (q (q (q (q (q (w 0x231c41f87f70a06 0x13b46a1872d10c2 0x26ac79b8d0907a6 0x2af433a8f1d090e) (w 0x2e6c3e286d91626 0x19cc4f289a913ba 0xbac5bf80eb1f0a 0xbac5dc866f1a06)) (q (w 0x19a441a40eb9a06 0x3e34680472d8562 0x3c8a463c9a90ef2 0x20324f2c07b0822) (w 0x3f0423f89e51a12 0x26ac4ee838d0db2 0x22044ad8f8b10aa 0xbac5b5866911f6))) (q (q (w 0x343441a472d8e5a 0x2dac42a49e582f2 0x5fc4f282eb0cd2 0x1e82396c2b10e5a) (w 0x83c65682971cb6 0x5cc12d88310252 0x1ad436c871b0836 0x9d43f6807b13ba)) (q (w 0x3ac198832f032a 0x36246c149e58562 0x279440885091356 0xac441b86790a92) (w 0x18fc1a149e58e5a 0x19e42a4866f1066 0x279416f88370e5a 0x3b143d043438562)))) (q (q (q (w 0x1fb419882e705d2 0xd0c0bc81851f06 0x89464343438562 0x27967e98804844b) (w 0x26a43bc8dcb1ad5 0x321e0d785d696ff 0xef45c78a211766 0x26ac2768a83142a)) (q (w 0x30dc5714b8f8a92 0x2114700892b077a 0x2dfc5c784871e7e 0x2dfe33c89a90faa) (w 0x2dfa4f7c9ef04b5 0x19cc3378ae116d6 0x320407586750e5a 0x1d325bfc34305d6))) (q (q (w 0x26ac284874d9096 0x3864443886d090e 0x2dac1298cad16fe 0x1cb4075834305d6) (w 0x106c7c8484b8cea 0x26a43e289ab1366 0x2dfc2438eac96ff 0x34245bfc6790a92)) (q (w 0x19bc1a182eb16d6 0x19cc42586750e5a 0xd0c1758adb1097 0x19d4425889116fe) (w 0xbac3968b6b0cde 0xbac5dc86730686 0x56418a43438686 0xa7434982450d5e))))) (q (q (q (q (w 0x68c197866f1dd6 0xa5c57a472d8662 0x152412987ed0e5a 0x3ac1a1832f0562) (w 0x17ac26e85ce8e5b 0x18470c846902a2 0xc44189882b1c3a 0x212e51a8cad1c76)) (q (w 0x3dbc34986691a65 0x19bc3398ae11096 0x1cb45b5832f04a6 0x1fea57ac0eb0686) (w 0x2e3e2eb8063077a 0x30de20d8bb3002d 0x17341178d1b0ff5 0x19a46998e65171e))) (q (q (w 0xa5c337867315c2 0x1cb45b58af50382 0x3ac1a1832f04a6 0x54426788208e5b) (w 0x19cc4f78e1d0112 0x3864107822f0252 0x1e8433783110626 0xa6c14782951cba)) (q (w 0x5e43968c1f0336 0x94c197833104ea 0xd0c0758a350562 0x19bc7138d32899f) (w 0xbb417487a10e5b 0xd0c26782e705d6 0x212a075c0eb0562 0xcbc339829715c2)))) (q (q (q (w 0x20c424489248563 0xd0e783880e85db 0x133e40884891089 0x36f2410c63f1379) (w 0x93c7084af587b2 0x2e3e4a78df8849f 0x3d4229dc53b1ee9 0x1edc32e4c818a82)) (q (w 0x2d561a58b549a03 0x38521a5c34b17a5 0x150c74540d181a2 0x340e1798bba97a7) (w 0x2252571c6bb15c5 0x35470e48958d7a 0x284e0c78a129a13 0x33ca2a1c5431e31))) (q (q (w 0x71c2fc4cf39642 0x33e62a38cf88bf3 0x1d8a686c5391e29 0x398418a47638a6e) (w 0x1bee2a386fa9a37 0x372a674c54519d1 0x14f40b545398a72 0x14de29b8b7c82d7)) (q (w 0x3a7229ec53f1af1 0xb9c71f453f8a82 0x350e6ec8e5096fb 0x3dca149c2930bf1) (w 0x5fc29b45f9833e 0xc442bc83c48a6f 0x3e1a6b5ca7d0ba2 0xb666ec82d91a72))))))) (q (q (q (q (q (q (w 0x24444868b271349 0x25dc7ea8964964f 0x26ce20d89b29a73 0x10fc227835317ed) (w 0x38f436e4bf7878e 0x35e64188977124a 0x1fba6c1c895126d 0x276c20d87ff09ea)) (q (w 0x92441549db9356 0x372e1e28f869b7b 0x36d63568c9d1b69 0x37226fcc1c9144a) (w 0x9ec4f44e119ede 0x8d270ac923124a 0xa546c64e1d848a 0x389e17383309b1b))) (q (q (w 0x39d271ec5db1289 0x197470c8e3f9c42 0x2042148c329ca3 0x5d4236846f010a) (w 0x19fc07985430b42 0x23a46c48827137a 0x26a43e288731296 0x1f8c50c86b50dfa)) (q (w 0x120424587429b13 0x250c67489bd112a 0x2604424867300f6 0x36240cd81911002) (w 0x26a435a87ab0dfa 0x21cc474817904a6 0x3ac4a5863f127e 0x1084150887c8e87)))) (q (q (q (w 0x32d431185df0bc2 0x2c3c31f855f1afe 0x177e3f18a950fca 0x386430a82971ce9) (w 0x25142ef88d1195a 0xb7c43988e904a6 0x18fc33f85970fba 0x3ac4a689a90f8a)) (q (w 0x87c2c0825e8bbf 0xb946b881b50c46 0xc393870f0e46 0x212409686c90d96) (w 0x3dc07988270322 0x5e453d817301ea 0x1f9438b887311d2 0x1f8c54a86b50dfa))) (q (q (w 0x31bc40045e183ee 0x64442446cb80f6 0x1c3e079812f104e 0x1b2c53d81730bc2) (w 0x19fc2cb85df0b7a 0x1f1431f81790fba 0x253435a86fd1352 0xc9415245df81d6)) (q (w 0x18945cf87230bc3 0x4b4097850d0006 0x2e9407a80f708ca 0x1ec6748a7b02e6) (w 0x66c0c888011092 0x177c6c884810916 0x1ad43f186fd152a 0x1d0c4a386731286))))) (q (q (q (q (w 0x246c4a689490c7e 0x23a44a58873127e 0x20da2efc17901d6 0x355c31f807b18a6) (w 0x20c47c788088d97 0x1d0e03d8c528e4f 0x20b24c0c7ef1022 0x20ca629c8050e86)) (q (w 0x24a2674c80b0e86 0x1d0e40688350e86 0x19fc393859918a5 0x1ad436587c50dfa) (w 0x3efc67487431352 0x36026b8c7430ce6 0x4a4097829f0632 0x96c7c98625041e))) (q (q (w 0x1c5c37e8a9508ca 0x1f9435a87e314f6 0x1fb431f807b04f6 0x204441988371062) (w 0x3c6c74d4d89891a 0x3dfc37e80f10826 0x2494249849b0d6a 0x247447188450ffa)) (q (w 0x35c46c4882310d6 0x3dc53d4d718e86 0x1c8c39280031db6 0xcec0d482bd054a) (w 0x1f8c54a8cb50c46 0x1c4413b821e8e47 0x1b3c3f6825f04ba 0x11bc07b80f302da)))) (q (q (q (w 0xcf42af857f0b02 0x19cc62987230356 0x3e4c095812d025e 0x28643ee867f1302) (w 0x1b2c3e287170dfa 0x26a43f286b50fc6 0x2134610882c843f 0x15fe53c893312d6)) (q (w 0x360210fc21f19d1 0xa7c094812f0626 0x1b6454a86251f26 0x29ec4ee87e308ca) (w 0x12343f6807b0c7e 0x12344088833106e 0x4b455c421f843e 0x1a40508e9b04ee))) (q (q (w 0x3bc08586e70db2 0x277417082e301e2 0x24744358b5b14f6 0x2863fe807b11c6) (w 0x143431285e11f55 0x1d745d28725085a 0x4b40978e550d9e 0x124c24d8e9b17fa)) (q (w 0x3bc36c87d5152a 0x26a43f180a101e2 0x1ff403d8a7b13ba 0x238c7008845124e) (w 0x208c495886b123a 0x6840cf8743043e 0x2860bc85df0332 0x282085c1490625)))))) (q (q (q (q (q (w 0x12343f640a18cde 0x123441b421f901a 0xb9c19582d8885b 0x399a16cc2b105d2) (w 0x4bc4688e511c32 0x209c17581911092 0x5e453d817301e6 0x34ca232c9dd0db2)) (q (w 0x394470c831514b2 0x37fc09488d11416 0x21240798b53025e 0x66c0ca8d91104e) (w 0x22403d89071002 0x277436c876708ca 0x5e407582531236 0x9247aa8b1688cb))) (q (q (w 0x28d418a83131b7a 0x145477c45df9a66 0x3a6a373ce190bc3 0x4a44ee86d91f26) (w 0x5e41298e190bbe 0x284232819f0342 0x39fc78687f68bbf 0x3f1c7c98981025e)) (q (w 0x177c388c9dd0db2 0x11940cc81a1033e 0x24b2232c0a102f2 0x209c0d1854d0a32) (w 0x252448d81791b22 0x5cc10789d88bbf 0x1ecc38d86fd04b6 0x34cc4c685d90c16)))) (q (q (q (w 0xac413a8f6f128e 0x177c1758191065e 0x3ac129880100f6 0x2ba2158c0a102f2) (w 0x241c539846f06b6 0x33e45c3876700ee 0x209c07989dd14f6 0x177e0cd81951b22)) (q (w 0x11940bc86730562 0x5ca158c0eb1236 0x1b640bc8a7b0e1e 0x177c400470f93ba) (w 0xac4468870f00f6 0x11940bc80eb1236 0x96c44a8db28563 0x36f4174832f04ea))) (q (q (w 0x3e4c0948315041e 0x1b6438d87ab0e4e 0x277435a89a918a6 0x17641298e11146a) (w 0x177e1298e111a66 0x17842ef8dad1089 0x94c33982d91c22 0x664050846502f2)) (q (w 0x1c44158819f0342 0xac40cc81a1033e 0x286334866f02f2 0x1aba158c0f316f1) (w 0xb6628a8cd51972 0x8647b6827b100d 0x15645f784c288cb 0x1c466c088cc8bbf))))) (q (q (q (q (w 0x215a391cc2d126d 0x210407147278266 0x21b424687dc8ebb 0x21063d08e351bf6) (w 0x209c0798e8f13b9 0xc3a4c0c91b1b22 0x2d6c6f7430f855e 0x6043a149d99376)) (q (w 0x20da3a1c80d106a 0x20ca505cb5b189e 0x38046ab8a0b189e 0xc3c7d681290fba) (w 0x155c5f7847d0a66 0xb9c16f8ab70ab2 0xc3e4ee86d90662 0x1d0a505cf9d1279))) (q (q (w 0xa741258245061e 0xcc419982e904a6 0xc3e05080eb1302 0x37ec43680f31cbd) (w 0xa3c4388d2b0f42 0xccc3f18a19061e 0x28419882e705d2 0x249c6078852861f)) (q (w 0x6043f74ae99066 0x1ec0be8bfc962f 0x203c49e88571843 0x24e4610885298a7) (w 0x318c1874c219016 0x2fb45ad430f8142 0x2fe60798bf89973 0x203c41b88df127a)))) (q (q (q (w 0x60429f4ce99972 0x208c3fe88cd1232 0x236c5fc89388a7f 0x14fc67488331016) (w 0xb9c420828f0e86 0xcc419982df05d2 0x3ac4c0830f0142 0x2d62187c9dd0db2)) (q (w 0x284198453f89da 0xc3e18782eb1303 0x3ac4a58beb1d91 0x25244a6863f18c6) (w 0x2fe605080eb1296 0x2112674c17b10ad 0x33a45ad848d02f6 0xc540a48d7116f6))) (q (q (w 0xb7c174829d048a 0x28412983310666 0x2142674c743061e 0x12344364d8182f6) (w 0xa3c6c4cfa90f42 0xcc419982df05ce 0x33a47c08dad9b1a 0x10746be4ce98142)) (q (w 0x1ec6b88c430a2e 0x249c419880b0302 0x33a44bd8dad12f6 0x318c5fc830f0142) (w 0x19cc4a14bf98142 0x251c6c8863f137a 0x33a6075894b129a 0x20dc0c086cb0db9)))))))) (q (q (q (q (q (q (q (w 0xb7c65c892b101e 0x1d0c4d487c50662 0x36b4365c0a119d2 0x5ec5bc47438142) (w 0x1b2c3a18f809973 0x36a442946cb8142 0x249c46d80f31972 0x3ac36589491066)) (q (w 0x277436c830f0142 0x144c6cb430f97f2 0x318c18746cb9df6 0x36246fd430f8142) (w 0xa443a1c2df05ce 0x2fe67d083310666 0x2c5e5bd817b162d 0x318c18780a117f1))) (q (q (w 0x24ca187c6690142 0x2dee23783eb06c2 0x2fe64ee86d91ced 0x38a674ca111641) (w 0xc4241cc4251072 0x39942f98dbd1c76 0x7a6b8ca351a66 0x190c38b85a30b32)) (q (w 0x3b243f289bb128a 0x39d46c88239195e 0x24fc4a4894711a2 0x1d3200fc94b10e6) (w 0x1dc441c85570a56 0x21b4431887113ba 0x32bc00d45a39a56 0x148c32f85150b46)))) (q (q (q (w 0x9d46b8801f0aae 0xb7c17482eb0666 0xc3c71380eb1302 0x1d74431401f8142) (w 0x21c43a684251262 0x155c27685150a56 0x296c69580eb1cea 0x3e844368e271f42)) (q (w 0xc3c713801f14b6 0x177a00fc6690142 0x2252050c5590c92 0x2adc050430f8bb6) (w 0x361c4c689ba8143 0x248c246882e8b47 0x7e337801e8c93 0x1d7644a899d1349))) (q (q (w 0x30d241cc2830001 0x7c41c49818262 0x75e0eb8a3c9073 0x20e61748839065d) (w 0x1e9a4cec3fb15d5 0x25244a389450faa 0x274c5bf89a9129a 0x28f614481791506)) (q (w 0x30d62ed863f0eb9 0x25244a389451286 0x1f0c4ea4d71929a 0x9d46b889ab0686) (w 0x28f40c889d31b22 0x3f0a4eac1790512 0xb7c0bc8db113b2 0x1d8a51eca831b22))))) (q (q (q (q (w 0x24a441a893b01e6 0x2a0c51e897b1296 0x1d8e1758d9102f2 0x18fc212855f0f69) (w 0x251c4a28943125a 0x1ed64a6891b1292 0x1ed41a187c31f29 0x25fc3e1893a8f6b)) (q (w 0x1d8c0ca87b51296 0xcbc16f82eb1b22 0x7c6dc817913aa 0x249460d88308ec7) (w 0x26ac3e284ed1366 0x5e46c88d711352 0x2aba3dac28904ea 0x1eac18749d5890e))) (q (q (w 0x25344a389451286 0x1ed45b58b7f1352 0xa2413a876302f2 0x274c00f8db9065e) (w 0x7c6dc832f0512 0x3f0c3e289b28ec7 0x1ed66c882df1352 0x6544d487790d0d)) (q (w 0x364416f81790f6a 0x2d6c4a4468785d6 0xb7c34387b5929a 0x26ca343c2eb1b22) (w 0x26ac3e28f8b032a 0x1a1c4a589771352 0x5e43b182eb1b22 0x8ac6b546878ce6)))) (q (q (q (w 0x13cc4d989368ec7 0x26a44d583430f8a 0x250a1a1cd9102f2 0x25344a489471042) (w 0x2122410cd910686 0x252449688d10ed6 0x2dac5bf894d1236 0x2baa3b5c1791042)) (q (w 0x274c570876b199a 0xcbc13f82890ec6 0x3264697476b95c2 0x33343fd48218456) (w 0x231a1a1cae10686 0xd0c0ca8ebf199a 0xb7c57081790f6a 0x20e43b582eb1b22))) (q (q (w 0xd0e00f8db90d0e 0x37ec7e487c31be9 0x36441a1894b12fe 0x2b843b582e705d6) (w 0x7c6dc883902f2 0xb721a1c6730d0e 0x8a4343c151019e 0x1dae188831304c2)) (q (w 0x11bc2e283ef164d 0x1d7c542899b02de 0x1ecc3d587ad0dfa 0x28bc40747ad912a) (w 0x378c3d685db122e 0x1e6a3d6c0ed1566 0x24844d285db0abe 0x1eb4700892b124e)))))) (q (q (q (q (q (w 0xe0018d208f37 0x11b47ea80790852 0x1bf450c8a9502de 0xe842e387a30f3e) (w 0xaec517891107fe 0x24943a288090abe 0x25944ba887b11ea 0xd400c80ed0f36)) (q (w 0x28bc559890e8f37 0x1e6c491880712c6 0x271c44a479b81da 0x20dc3d6c55f0bb6) (w 0x24823d9c82d1066 0x123449589270f5a 0x123441847ad8f66 0x1e6c07f47b3924a))) (q (q (w 0x98c094814b05ba 0xc44189820f04c2 0x9d417d8fcd0ed6 0x28b41878b8e8f37) (w 0x9d43d6820f14fa 0xcac3cd86490f66 0x1eac0bc801f04fe 0x2764675430f9352)) (q (w 0x1234416479b9376 0x2ba449c47ad9242 0x20da3daca0b0c7e 0x380424688330c7e) (w 0x1e6c3d685990d02 0xcbc16f88079af2 0x20e44d487c5061e 0x67c00081a10332)))) (q (q (q (w 0x2452187c01f0686 0x1bf40b7807d07fa 0x170c07f87a3006a 0x98c16e81290296) (w 0xc445be8313041e 0x36546fd8e3b0ed6 0x3cc2ed895d065e 0xb5a43dc929106a)) (q (w 0x1d0c53d822100ee 0x157c079887b0656 0x25c44b48835101a 0x25ec494897f12ee) (w 0x5e400f8001061e 0x6840cf81991072 0x123461a42d78686 0x237c46d88d911aa))) (q (q (w 0xc3e46b881b119a 0x20dc3a1c12f16a5 0x22544de85db1c02 0x25ac1918cd890f7) (w 0x21ec6aa8972918f 0x3c044638895137a 0x176c216892a90f7 0x21ec32487ad112a)) (q (w 0x20c46828b52885b 0x1b64216887b924a 0x27743d587c50faa 0x201a187c30f1352) (w 0xcbc16f89a90f8a 0x3cd2187c30f04ea 0x2374216c85501e6 0xc3c403c929106a))))) (q (q (q (q (w 0x67c0cc817905ae 0x9fc41042d78686 0x232a187c0010ec6 0x11bc4678361199a) (w 0x26943e2875f07d6 0x235473f848d0c7e 0x233446f88db11b2 0x1d7e57088dd1036)) (q (w 0x10343da8ccd164d 0x27746ab87c50db2 0x1ed657089bd1352 0x24344908ccd0afd) (w 0x259c53c88050df6 0x1c8a2bfcae10f6a 0x28045208a29199a 0x313c51786f51222))) (q (q (w 0x20c4682885101e6 0x25d44bc89251012 0x15fe570857f12ca 0x20444198df3106d) (w 0x21141918faa8e47 0x13b4391848d1256 0x11f44d487d50aa6 0x20d22bfc75f0afe)) (q (w 0x1d7c2bf8929085a 0x7c57082d7061e 0x67c0cc883902f2 0xb5e33983430342) (w 0x3e8a187c2410d01 0xd0e73a87a11f62 0x2de42af8467178d 0x10b624688111066)))) (q (q (q (w 0x15fe41882b110a1 0x37240d682211a6d 0xa2c6ec8e21147e 0x6b416d8a6e8e47) (w 0x388451f8dc90ebf 0x43dac28b1bb2 0x185216bc2d7003e 0x2912402c3f519ae)) (q (w 0x20dc48b8ddb00fa 0x20e6246892b101e 0x2102463c92b106e 0x9fc14182df05ce) (w 0x3d7c7bd88009083 0x26ce00f800091eb 0x7c00088410661 0x7e16b8c6305ae))) (q (q (w 0xcca3cdc79b1f95 0x200fc2d7003e 0x19bc00f42d78d46 0x20b4158884c803f) (w 0x2362416c92111aa 0x21522bfc9250afe 0x24a441a88dd0562 0x21066c088308563)) (q (w 0x271e2c2802518fd 0x1cda4ecc17b1091 0x1d1471a86810b32 0x6540cc8dea9417) (w 0x10662098418945b 0x393c2e94a2f836e 0xc8c0978306947b 0x20cc0bd885294df))))))) (q (q (q (q (q (q (w 0x236c7b2896e94f3 0xa6c6a14aaf90a6 0x2c9e2ac8ae98aae 0x20fc3fb807b17f9) (w 0x19d400f4b7f919e 0x2e3e6c1893a803f 0x212a4d9c6751365 0x3864173846902b2)) (q (w 0x24c471d8e270626 0x388451a8ae10cba 0x24443b289369097 0x379a3b2c92512da) (w 0x1d944ba49318eba 0x28b44b247659262 0x1abc2ec8ab30eca 0x36440d1851902b2))) (q (q (w 0x18f4144827501fe 0x28ea3b2c0cf0036 0x94c3b280fd196e 0x33c53e82290512) (w 0xc4c1958b7d05ba 0xa0c13f8e3b1cca 0x3f600f8a351366 0x14546518cc70d5d)) (q (w 0x3f40cc876b05b2 0x196c16e80cf162a 0x6c71d831316fa 0xcac13f82831cca) (w 0x3f600f89b3146a 0xba46998dbd1a6d 0x28d407e832f1b92 0xa0c0eb40fd803e)))) (q (q (q (w 0x39920ebccaf0ec6 0x19d407e83331c4e 0x7c4d98ae103ae 0x75e6138dd281fb) (w 0x3f216cce210516 0x28d44d982d90cde 0x26346e240fd803e 0x251c4a48943128a)) (q (w 0x9d466288948ec7 0x1dae1418ee68ecb 0x1fb21a1c34310d9 0x106c3fd87fd1f62) (w 0x17762ee8a2e9263 0x26f444a82e30c82 0x251441385a31002 0x252c49f88e910e6))) (q (q (w 0x1ebc49889491286 0x349a516cd910fca 0x24944a3883101e6 0xcbc13a8a2d145f) (w 0x1dac6c883430576 0x3f44d981791b2a 0x28ee144832e945b 0x3cba516c9b3145a)) (q (w 0x7bc17284150e56 0x153c32189850b0a 0x3cdc4d285991342 0x37ec39b8e750abe) (w 0x1d3469587770e8a 0x1e3c4cd89dd0efe 0x2d547a445858fc6 0x276c3fd84ed1837))))) (q (q (q (q (w 0x30d64ee877f0a9e 0x225432081ef0bb9 0x1f943d789bd1342 0x23a449f894b1286) (w 0x1d8c400894710e6 0x9d461a8949128a 0x1e3c2c282bb065e 0x7c6ca876b0fc6)) (q (w 0x39d22c2c0fd1366 0x17764368dfb090e 0x1b42320c48715f1 0x3dc07a8f2f00f2) (w 0x4bc29d8d0d02e6 0x237442a880d090a 0x24a444088fb12b6 0x160a3b1c9d50a77))) (q (q (w 0x26342af8b7908ce 0x25244a189451092 0x1d8c468891b128e 0x41c0cd81910b0a) (w 0x1dfc36c8179145a 0x3f43f1878f13ba 0x269431e801a88cf 0x15fc19787e31336)) (q (w 0x5e40cf8199105a 0x31fa2c2c9dd0db2 0x10342498bc701e2 0x1ff4411855f16f2) (w 0xe342168927108a 0xf542c287110c92 0xcbc13a88950ae2 0x6842bf82b1105a)))) (q (q (q (w 0x7c2338199033e 0x1e3c4ee86d902f2 0x3f43f287af0fc6 0xac44d0882c88cf) (w 0x26844d845718afe 0x254a2c2cd910b46 0x167c55d86430822 0x25d44a388090b3a)) (q (w 0x3b244dd858512ca 0x274c6c887e31336 0xd0c11c8571032a 0x277436c81791b22) (w 0x1e43a483668687 0x2f1c37d80f101de 0x3acc5bc8e770936 0x1ff44118b4b0abe))) (q (q (w 0x10b431e8927108a 0x19244c289870d02 0x20b42b885990e22 0x6640d0857f0562) (w 0xb9c17582e90686 0x266c3c7846705be 0x7c4ee87e30db2 0x29121a1c17901fa)) (q (w 0x28ec0d1436786c2 0x18f43b2442d9366 0x24c44a1894b137a 0x1f943d78d9102f2) (w 0xcbc6c88179145e 0x10b600f842d183e 0x1d146fd89a10e6d 0x10b416f82e705d2)))))) (q (q (q (q (q (w 0x7c1a18caf1b22 0x33ec5108c36885b 0x276c3fd84ed077a 0xcba233cae11356) (w 0x26f42c2c63d0eca 0xbac233894b1286 0xd0c3f287af0322 0x5e4216819b003e)) (q (w 0x5cc75287fa88cf 0x119c4a38d0513b6 0x66c0c889dd0db2 0x3f40bc8343085a) (w 0x1b64320853a88cf 0x330229dc9dd0efe 0x167e00e807901ea 0x1c3c245848116f2))) (q (q (w 0x23a443988491002 0x234448d894b127e 0x277436c81790a76 0x249424389468a77) (w 0x644233853b12ee 0x10b607e842d0336 0x1612233c9811cbd 0xac441689a505be)) (q (w 0x1b644cd87af0ae2 0x5e44ee87e30fca 0x15fa158c19f0332 0x6640bc82b113be) (w 0x10b400f80fd033e 0x2e1c2cf81728563 0x1fb44ee812f0db2 0x20a4409881d1022)))) (q (q (q (w 0x12062458481091a 0x29dc3b28dc910d9 0x5cc34080770c7a 0x1b644cd87af021a) (w 0x27743f187e5170e 0x12042cc88231d66 0x1c440bc88070f5a 0x4343d98976821b)) (q (w 0x6640cf81a10562 0x7c1a18caf085a 0x43633789b301fa 0x1cdc158cbeb1341) (w 0xa0c19a43439bf6 0x363c1a18744885b 0x43471389b31446 0x363c5118e270bba))) (q (q (w 0xac21a1c9b3021a 0x37ec39b834317da 0x389c5118d8f0e8a 0x43633a89b3021a) (w 0x37240d68d1f0ed5 0x26cc1458c271bb2 0x19cc00f80fd021a 0x3f620d89e4803f)) (q (w 0x1802086c41b1fa5 0x377c1fe42b1835e 0xef45d38a208687 0x122e0a38cf28903) (w 0x2f2a29dc207016d 0x13ac273841d09da 0x15fe0c7815e8ae3 0x244a2c2c0950d8d))))) (q (q (q (q (w 0x6ac313459f86c2 0x109477141a98352 0x11bc2cf89668b47 0x2db41ac459f87d6) (w 0x180632e8fba8bbb 0xd3c1aa83db166d 0x48a320cba307ea 0x321a324c393072e)) (q (w 0x2e5c30a46fb942a 0x35468482dd03fe 0xed4271470f819e 0x1d262af8e028e6f) (w 0x2c623b1c4291e9d 0x151449147658742 0x3a4c2ed8a988ed7 0x2b1444a47ad8d66))) (q (q (w 0x1c4c49587ab1d96 0x1ec13d8e150daa 0x1b5609789250ed6 0x6642a98dbf14d1) (w 0x1f642ee85df1d96 0x2c54b8bb307f2 0x1562389ca0f14c6 0x1ece0d08b59167a)) (q (w 0x24ac21ec1990879 0x1b543d6c7ad108a 0x16643d987fd04f6 0x248446689250abe) (w 0x3aec38985451596 0x19a45388a630016 0xf043b58a5d0ce6 0x2a5c3378cd50f0a)))) (q (q (q (w 0x9ec3d643c1941e 0x2a5c49286d50b32 0x372457346d58ed6 0x3acc545892b1c42) (w 0x1e8c36d866f108a 0x19cc490855f0b8e 0x297446682191596 0xe8456b82751d72)) (q (w 0x157c10c86d51766 0x2b2c49088cd0ffa 0x29c454b876b0a8a 0x1dc52e86730cd2) (w 0x3ebc1e08a0f0122 0xf063c28a0f000a 0x77404b8dc715a9 0xf0650780050782))) (q (q (w 0xf04373c6e7152d 0xa92389c6690cde 0x111c062873b0e7a 0x188466e87a7057a) (w 0x1f343dd87db0d02 0x283470085db1852 0x24942af85990e26 0x1acc2a28acb1242)) (q (w 0xbec3348a710992 0x19cc337876b0782 0x19a442540c594ba 0x32b41488e288e27) (w 0x16cc70c80090e7b 0x2ecc38987e91a3a 0xf043348a63018a 0x283c3398b550cde))))))))) (q (q (q (q (q (q (q (q (w 0x1c4e76586ae818b 0x24942af85990fa1 0x28342a28acb1242 0x29c43598a590e26) (w 0x19cc5aa876b0cd2 0x9c413a8f0f041e 0x283c062809703ba 0x1fa46fc80088f47)) (q (w 0x8843d183f9050e 0x77404b8f0f04e2 0x2c3398b55018a 0xf045078a630cd2) (w 0x29ac33a8a0f1c0e 0x15d40e38f78818b 0x31633a80c483bb 0x27f21e0c2070165))) (q (q (w 0x151449045758a8a 0x1eb62a289248f47 0x249c2af8aa70f4d 0x176c3348a710a8a) (w 0xe842768515141a 0x33c06984eb09ca 0x1e8c535866f152e 0x1dac06285750f5a)) (q (w 0x1ff42af86d48f67 0x2d642a28927119a 0x1dac5358a970dce 0x3b2c52e866914e2) (w 0xb745cb832e8dab 0x1a0466e82df053e 0x157c61487cd0f76 0x176c2a289271c02)))) (q (q (q (w 0x1acc52e86d5141a 0x29c42cc876b0cde 0x1eb406287b30cd2 0xb6c6e746d58f46) (w 0x17f46ca827f0dcf 0x296438947b38d5e 0x33540a582af0632 0x1ecc5358a97141e)) (q (w 0x19bc5078cd51d96 0x3142ba8a6b152e 0x1f5418743198daa 0x1e7c542899b0f56) (w 0x1acc5438b670926 0xc3e2af85db0b32 0x1f541ad878b178d 0x288427687a707ea))) (q (q (w 0x3aec41146d58abe 0x380436a83a1061e 0x21ac471891d124e 0x29c418c8a0d0a8a) (w 0x298c536876b0cd2 0x2a5c3378a0f19aa 0x15d43d687a314d6 0x3b2c5104319818a)) (q (w 0x15d418c83bd199a 0x29ac3378ae1018a 0x5345f24319941e 0x144421f46d5801a) (w 0x1c4e54b84eb09ce 0x29ac00683bf1392 0x19d450783190cde 0x16dc021839e8633))))) (q (q (q (q (w 0x2a1c4e189ac8087 0x25644a88e330abe 0x7145828b4a8ed7 0xd4c1ed8c888f17) (w 0x272433787128f3f 0x29ac0628575077e 0x29a4104870e8aeb 0x185453f85dd0b72)) (q (w 0xb641fe8a5f0152 0x154c2ab8b3b19b6 0x298c53680c50a2a 0x29ac18c8a9716aa) (w 0x3adc61145dd8aea 0x298c5368b3b199e 0x1c3e5358a9716aa 0x333c4788eb71921))) (q (q (w 0x298c53685590aae 0x1c4e5358a9716aa 0xd6465f81a10131 0x1c4c38785530a22) (w 0x29ac54b8b5514da 0x2a430a470f94c6 0x371c5a4809919ae 0x15d400680c50e1e)) (q (w 0x29ac18c85dd0e26 0x28fc37386128aeb 0x15d418c87230516 0x335c13186148bbb) (w 0x3adc6e38b490bae 0x3142ba87850bba 0x1382062ca6b0632 0x347218cc3f508e6)))) (q (q (q (w 0x1fa22bac7d90aee 0x3122eecbb50aee 0xe6468e40c58cea 0x1b9e66783bd0aea) (w 0x139a062c0c5141d 0x3121ddc3bb029a 0x2c32062c6730cea 0x151c457470f8872)) (q (w 0x11d45994547818a 0xed459c44759672 0xc6448587138682 0x1dac4ae4723952e) (w 0x1c4c4a7895512c2 0x1dae3388a9708fa 0x1c8c54b8bc10632 0x1c4c18c47238a8e))) (q (q (w 0x151c54b8723142e 0x2d2423989be8633 0x2a5c2a985470632 0x3142a288b08633) (w 0x22ea18cc3190a8b 0x22dc40c8e45061e 0x231446088ab10ba 0xc3e06288bf117a)) (q (w 0x150606285411165 0xc662a2866d0632 0x128c59c833f14c9 0x242c28885130aa2) (w 0x11dc45c8a648e47 0x31454b85510946 0x68451f80988f47 0xefc23d802d0f5b)))))) (q (q (q (q (q (w 0xdb458183fd09b2 0x2a5c2ac82df0632 0xd6419f8b488f67 0x145448587b30bba) (w 0x2a5c18c85110a26 0x2c1c42f47b38cf2 0xb433c80c5061e 0xe8426c83bf08f6)) (q (w 0xd641b683f507fa 0x145462b86710a22 0x22e40878a970a26 0x19c43d187b3154a) (w 0x2a5c18c8511018a 0x23f41ac430f8a8e 0x1e8e25284a312ba 0x2643d68e470085))) (q (q (w 0xb43ad80fb0342 0xff426c83bf08f6 0x25741ac836d07ea 0x15643338671154a) (w 0x1444289830f0f46 0xb7c2a38a970632 0x11dc3b583f481f7 0x1c8c3388ae118ae)) (q (w 0x2a5c2898515094a 0x375a187c3190a8e 0x3143d68a8d0656 0x3aec18c8a970a2a) (w 0x16cc33886670ab2 0xb428a8b491a3a 0xdb426c847b07fa 0xd6458183bf061e)))) (q (q (q (w 0xc6428885131216 0x3162a38aa5152e 0x254450587c70f4d 0x25544b0895912ba) (w 0x1c8e0e481c3038e 0x1dae1418207065d 0xa0c3b58bf1073d 0x15640d080990086)) (q (w 0x14543918359152e 0x144428986b309da 0xff40168319152e 0x10e1fa83bf154a) (w 0x44c0dc85b7073d 0xb4021847b160e 0x13641df83fd08f6 0x14441ac836d07ea))) (q (q (w 0x3ec0878c570e46 0x31435984ed0a2a 0x15643338671154a 0x2a5c289830f0a8e) (w 0x262021c66d0632 0x10c2a240c584c6 0x3ee148882a8087 0x31667d80c50bad)) (q (w 0x43e4e283d91701 0x175a021c0430a81 0x1ac445f411380c6 0x127450b8790861f) (w 0x6ee0dd82b08633 0x6ea158c3130c01 0x92c03a41bb8366 0x346203ac0b1016e))))) (q (q (q (q (w 0x8a444c424b9216 0x15063318cb289b3 0x26a2081c5eb0205 0x1adc4bc45458086) (w 0x1c9c49e45478d7a 0x1adc35c89768b6f 0x10c09e84d28d63 0x209a359c99316ae)) (q (w 0x25e2391cf9f1d06 0xa5c6b647278812 0x1e8e7db87f48ed7 0x3b4a3d6c3df166d) (w 0x65c2ac47b38332 0x1f362a3897e8f8f 0x10b23e8ce3d128d 0x35044d5442d85e6))) (q (q (w 0x9c23ecc043125a 0xd3c68347db851a 0x201e2f58b368fd3 0x244240ec2190615) (w 0x25b2414c9150d7a 0x24da416c9710d7a 0x2452425c93b0d7a 0x37ea435c9070d7e)) (q (w 0x2512439ce750d7e 0x410c8add0d7e 0x2592474c04305f6 0x3792478c9690d7a) (w 0x128c50349218d7a 0x24fe14a8d6c9263 0x3e6a4a7c1311d8d 0x245c42b897316e6)))) (q (q (q (w 0x259e7988c5892a7 0x2dfa358c6b10f99 0x233c46f883f1d1a 0x260662c88428f9b) (w 0x26041d48c59109d 0xeb24c3c04309a2 0xeb6021896d1e56 0x25b615682210789)) (q (w 0xc4a2a5cf050a95 0x7b24b6c31512da 0x1b411a41ed8086 0xa1c74c498d80d6) (w 0x241c35d8916934b 0x243c7a685c29353 0x6bc18849ad922e 0x3c142a589eb0282))) (q (q (w 0x1f463e8894c8a97 0x247a4d8ce2b0ab1 0x8a40d749b385e6 0x3da478b894c9387) (w 0x1f8e02187e293ab 0x276e6b0801b1b75 0x2d7240ac815103d 0xa5c07d49df8086)) (q (w 0x201e51a880681f7 0x268a4f2c5eb1819 0x10c0b849a38086 0x5d6021817482e3) (w 0x153a235c04308d5 0x10c0b9454f8086 0x5be021816e82e7 0x13520bbc04302ed))))))) (q (q (q (q (q (q (w 0x10c26944d58086 0x134602184d089a7 0x11c2237c04308dd 0x10c23644718086) (w 0x135e02184d688db 0x29ea1f8c04307e1 0x10c53a49fd8086 0x26ae02189aa9417)) (q (w 0x2de2506c04316b5 0x10c3ee4a0f8086 0x1ad602186b48fbb 0x2772516c0431735) (w 0x10c3f249dd8086 0x28be0218bae8fcb 0x2e1a51dc0431905 0x10c6164a5d8086))) (q (q (w 0x6021800094c7 0x304a532c04319e9 0x10c0714a6b8086 0x26e602189b881c7) (w 0x26f2536c0431969 0x10c5d049bd8086 0x29d60218e7694e3 0x2eb253dc043173d)) (q (w 0x10c7444a858086 0x16fe02185be950f 0x3bca182c0430609 0x10c6554a8b8086) (w 0x2a660218f32952f 0x12c2553c0431e79 0x10c26644b18086 0xb1602182c4899b)))) (q (q (q (w 0x27ba55dc0431eb5 0x10c07549ef8086 0x1e6e021879a81d7 0x2fe24d0c0431341) (w 0x10c5bd4ac58086 0x2b9e0218cb895af 0xb5a57cc0431a45 0x10c4dd42d78086)) (q (w 0x2c1e0218b9c9377 0x1dea00fc043003d 0x10c2cf477b8086 0x119e02184668b3f) (w 0x2e6250ec0431439 0x10c2b84b338086 0x15c679d89dc8087 0x184c1c183db1855))) (q (q (w 0x2cde5ab84d48707 0x2d6e59d868d1a2d 0x2cda5aec6691181 0x287259bcc0f0742) (w 0x1d9c2374b6d81e6 0xd6c03b8a4496e7 0x29125bcc3f507f6 0x2dee48b8ddb0112)) (q (w 0x2d722f7c5ef17bd 0x17fc30b4b5d8cc6 0x235230bc1bf0402 0x20fa5bfc84d0646) (w 0x233c46588d71e5a 0x96c5858b7e970f 0x1be451487170d4a 0x2c2e4b581750dea))))) (q (q (q (q (w 0x2f4c11e805318f5 0x22dc3528c6904b6 0x1c5c3a988c51156 0x1bdc37c8a291432) (w 0xd840ba8a0b0dea 0x33b458588af1162 0x371c5d980c480a7 0xb342ec8053077a)) (q (w 0x19843078b750576 0x18f42a984ed0a22 0x1edc5ae86190d2a 0x6640bc86650f02) (w 0x419782750342 0x199c1988e81147e 0x217a029c6691b3a 0x1b5c0058011002a))) (q (q (w 0x19a402985af0aa6 0x28543cf8b3a80a7 0x1a3419885510c1e 0x199c5ae861900a6) (w 0x31601781e680a7 0x1564029868f151d 0x14e48580530d22 0x27b4307c09b04e1)) (q (w 0x353451f466183ce 0x79c017826f1a6a 0x1a965618b691bb2 0x34d40d682f1147d) (w 0x376456186a504d6 0xbd417881ac8d4b 0x9ac5c5826e93db 0x241421289809417)))) (q (q (q (w 0x248a481c903122e 0x261c21288451802 0x280c5fe495392a6 0x246442288cd0fd6) (w 0x10943e647eb9256 0x19a445947cd919e 0x264c73d498180a6 0x3164426498782e2)) (q (w 0x11844818ddb06c2 0xe84268484d884a 0x21342a983f509da 0xfac238847d06b6) (w 0x1bd437b8a411432 0x1edc2128665130e 0x5e40cc8b5d00a6 0x21343348e80909b))) (q (q (w 0x3ba40cf84611302 0x254c459484d8cce 0x240e0ba86f51482 0x1bdc50c83eb1165) (w 0x240a4a9c8b102ea 0x254c23e855309da 0xfec2eb8ced115e 0xc54031815100b6)) (q (w 0x6840cc817917b6 0x19a474080530f6e 0x2134333819f16ba 0x1c6436c81749207) (w 0x1ec3ff495384b6 0x154c27684df1303 0xfec1ad83a116b6 0x33b455283fd1216)))))) (q (q (q (q (q (w 0x240c107895300ee 0x6840bc832f04ea 0x2d743348e8100a6 0x22c43c08667033e) (w 0x14e00086670cd2 0x32cc6ec8dbd0c21 0xbd4178832b0d1e 0x1864426866900a6)) (q (w 0xa2c352405396ba 0x221a029c66900a6 0xbd417887450d72 0xbc33281e68c23) (w 0x259a347c26f04d6 0x24dc4288925084a 0xbc465946a58d72 0x1844197484d865e))) (q (q (w 0x240e0e28cb28c23 0x27b24b3c6b9117d 0x18444c3c32f146a 0x1846029884d0442) (w 0x21364268221130d 0x18424c3c07d02e9 0x8ac08946118cc6 0x358432b8f1e9327)) (q (w 0x1e044c988c5146a 0x108420c87be9407 0x1bd455e86270892 0x257c47f812916a6) (w 0xe843dc84488833 0x245c72a83fb0f82 0x2a4437a898716a6 0x239c10782630032)))) (q (q (q (w 0xaac20c8c4b062a 0x22144be8179053e 0x376a20cc2bb11fe 0x18142c1835b07fe) (w 0x1e3c2e385c30742 0x2d4c37a86f71626 0xc44094820f04c6 0x5e42af84190626)) (q (w 0x39a220cc96b12fa 0x24ac20c89730456 0x293442b8837101e 0x94c0d08199110e) (w 0xa0c13f819f1d02 0x195c4158cb28833 0x280c20c8a351696 0x9fc02981990cf2))) (q (q (w 0x1e0430886630506 0x106602989670cca 0x112624884971749 0x1562248c40d12e9) (w 0x59a24bc5571a86 0x4bc0b94605819a 0x1ee607786d08c23 0x1ce23e0c07b12a5)) (q (w 0x962473c4470186 0x3ac46041ef83de 0x45419a42598d82 0x23fe4058d29015e) (w 0x25d2088c111183d 0x247a12cc29b04b2 0x228c12c80af022a 0x20cc035805b11fe))))) (q (q (q (q (w 0xbbc69540af9016 0x34ac1778c1e84b3 0x23fe429806d052a 0xcb412cc2f304b1) (w 0xa4058806d11fe 0x33c0578741005a 0xa6429880b1066 0x1b412c8c1f10a5)) (q (w 0x4440af40af90a6 0x202c0148853015e 0x60c0c2817f1066 0x2e4c695402982f2) (w 0x36dc69540af81ca 0x2bc12c811f007e 0x202c4298ec504b2 0xa40bc818502fe))) (q (q (w 0xa40c188328053 0xfe052815e8053 0x25ec35e801f1181 0x25246028d3b1676) (w 0x2be4ac88f90052 0xa6c05b839b0bbd 0x2cec59c80af12ea 0x252460281791a76)) (q (w 0x2be4ac88f90052 0xfc36c812902ed 0xa5469582cf13ba 0x20cc49380f30666) (w 0x7c54680af00ee 0x2ce457489750d7a 0x5e469d8b3b12f6 0x23e40148949180a)))) (q (q (q (w 0x1bf435a403f92b2 0xcc2088c177015f 0x202a01fc179007e 0x29e4419803f0302) (w 0xb3e2a287d4807f 0x1fe4405817d10a5 0x2dbc12c8179051e 0xa44a488f912b2)) (q (w 0x2ee40bc8333007e 0xa44a481790ab2 0xfe25b8d3a8053 0x12c42ec8bcf14d5) (w 0x4bc19187e11272 0x214c55784ed0dae 0x25645098efb007e 0x155a12cc8db11f2))) (q (q (w 0x46405c47e19b56 0x28ba3fcc06f02c2 0xe4c5a448ff8432 0x257e36084cc923f) (w 0x2eea4c4c27b1311 0x278c23742eb85d6 0x3c3c04a81b093c7 0x29362618bc29407)) (q (w 0x135a53cc42513bd 0x246264a91884a 0x1641274aaf801e 0x251202cc3fb0166) (w 0x25a2574c8011d3e 0x1e964b8897b0f4a 0x8cc11b80951bc1 0x2d6e69e8cb29617)))))))) (q (q (q (q (q (q (w 0x2a425bfc7810ba1 0x18142724b8b8742 0x9cc00046058286 0x10940998a809727) (w 0x2e661ca8ba29503 0x1b525cdc7710a79 0xc22032c23500ca 0x328a11fc243047e)) (q (w 0x149c64e42438a2a 0x108e211846a8dab 0x2d825cec4ed0a79 0x23ca5cfc5f50bd6) (w 0x1e545ee48f39382 0xe943dd86ff136e 0x15bc33e83910672 0x1e342118b1b0c42))) (q (q (w 0x3bd219cc55f06c2 0x19411943918a2a 0x15dc4f9895080cb 0xe9603d81728467) (w 0x233a2b7ce911151 0x160a2bbc8db09be 0x3cc236467d86be 0x1d9c23846ff891a)) (q (w 0xb3e167869e8f1b 0x1e5629581991411 0x3ce23ddcc951459 0x13ec27b84d71902) (w 0x1fc41b1835d1482 0x13de1d487d3145a 0x13ee2b9856d14d9 0x1fc60d381ab0b8d)))) (q (q (q (w 0x1f4c27d833709ed 0x28b458987f1084a 0x66471344f78752 0x5dc1f7847089f7) (w 0xf405b417789ae 0x5e477f43ef811e 0x1cc639887e48fe3 0x1fc43fe81851235)) (q (w 0x5e4472855692a3 0x5e42ac815312a2 0x5f442248e592a2 0x23963f887fd11ca) (w 0x1ff447281811045 0x13cc2a747f18fe2 0x239674c80009047 0x34ba4a8c0dd02c1))) (q (q (w 0xcba58dc22104fe 0x2c3c3f24ba185e2 0x176c35c82ce975b 0x9bc062826a859f) (w 0xbe01781e8818b 0x281a0f4c0d90571 0x2cc25d7cefb007e 0x34c45ad4bbb8336)) (q (w 0x9346ac8b5a9783 0x77c7874bcb848a 0x304724882a979f 0x2f4e1108d61059a) (w 0x1aaa5efc1c51de1 0x3b045034be596ee 0x64e0c987e097db 0x1e7a3f0c65b0d55))))) (q (q (q (q (w 0x21fa2ffcab10bfe 0x329469e8ab50bd6 0x2fc6148861290ff 0x5ca398c3a90e61) (w 0xa2c0004bf9815e 0x308e0cf8e809827 0x22f421283a909ad 0x368a1d4c8b3115e)) (q (w 0x347c5038515136a 0x17ac47986ab0d5e 0x231445f88b90b7a 0x22a40bc8e9e936b) (w 0x222470b87f50662 0xa2c148829b194a 0x22cc30982751b46 0x1abc4468bd70a2a))) (q (q (w 0x22fc35b88c50d56 0x22f452b88c30d7a 0x1fc0c38f2c984f 0x3b3c44487f51032) (w 0x20f46d1828b0536 0x145445984ed087a 0x6844a787f49853 0x20f4614833302f2)) (q (w 0x145445984ed087a 0x29141458b4e929f 0x22c472681790c2a 0x206405083951a76) (w 0x281c1ad839306da 0x22bc5528ba31752 0x295c45c8515129e 0x1adc46285f5117a)))) (q (q (q (w 0x253e46186bd117e 0x385c1d0879d1151 0xa2c1fa8b4f1112 0x2f5c53f839304ea) (w 0x154c552845706b2 0x22f452b88b916b2 0x22fc2fa85f70bb2 0x23144a786ad0d7a)) (q (w 0x27ba614c8c30d6e 0x22a40c38219025e 0x385c3fa881900fe 0xa6c7678b091112) (w 0x20f413a8da30516 0x30ae2fb88bd087a 0xb443188209151d 0x22bc6158333065e))) (q (q (w 0x17dc4a786ad1852 0x1af445f86b7118a 0x253e6138a571186 0x297c5708f410561) (w 0x31ac58e86510563 0x2f5c6398da30516 0x223468f8a070a2a 0x26d447986ab0d5e)) (q (w 0x22e44a785bd0bd6 0x22fc35b88c5087a 0x223652b88c30d7a 0x19024a7c34f1731) (w 0x20f24dac67108ee 0x6840cc87f51ee2 0xf641fa4a8f82f2 0x97c2328c7c963b)))))) (q (q (q (q (w 0x13439c446584ba 0x38c5ec80bf088a 0x5cc00e8771154e 0x4bc52e89dd0db2) (w 0xec239cc9ab071a 0x85455c4b99879a 0x5cc184804b003a 0x28044ee86d914ba)) (q (w 0x12145d24ab9945a 0x2bb445d4bd788fe 0x3d4a576c8c30d7a 0x309e19983310402) (w 0x1652614c7b71189 0xe7a615c66b0ad6 0x27721cfca070aa2 0x30b61b08b7396e6))) (q (q (w 0x28c2538c63f14e1 0x3442208c411082e 0xfec1fe8c358726 0x202474a88a0986f) (w 0x1562626c07d0112 0xfec1fe8557186a 0x1dc4aa8c4d1222 0x14547958b6c986b)) (q (w 0x31364bb86b1091a 0x24dc191851512f1 0x236410787b10ad2 0x313433484191132) (w 0xdc41b6892501e6 0x664428817906de 0x13b41ad819f1062 0x3a043d888d88ad3)))) (q (q (q (w 0x24dc33486670832 0x15a450386d70d62 0x5e44aa88f709da 0xd6220cc3a1033e) (w 0x4a479583b514d2 0x24922b4c95511ee 0xe4c2b48b6d08ee 0xd6c20c855308fa)) (q (w 0x228448883fb07fa 0x2024418807b00fa 0x5e40d08199033e 0x1ac220cc077186a) (w 0x255447b852b1da6 0x12d435845698aae 0x255447b85150dae 0x129449886b08f63))) (q (q (w 0x2912450c95511ee 0x20c442087cb06b6 0x255447b84b91676 0x2cdc1fa47cb88fa) (w 0x281c5d483931062 0x3cac49287cb0d62 0x1ec44508851126e 0x155c2ac856909da)) (w 0x2b4c95511ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,163425616528745694349412614150),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1139544862251368625),(15,16644497536),(20,16241279009),(23,1035927981531652239),(25,96768768532615),(29,693282995252667918627511648273),(31,123708548259985),(33,4442347877523953975019148354519062),(35,109962371203209),(41,136905372737697),(42,126033247002113479417102347),(43,66498447125093785481150608),(44,71636492556932600411832456),(49,981896331747737756),(50,73148646149317538956542123),(52,16616688715103144019930474951534026758),(58,61661120461090940959932552),(80,614088989948012807706387939480),(87,2351232),(96,76473708765688922161709228),(98,8486322025807343861928),(99,127242468005662085500534803),(104,12550594707),(107,9003105606939358675099),(112,8117409665079062012051),(113,12765561280206010277917),(117,100613904670767),(124,14462634676551925514246),(125,1085492866602901675),(126,500937519657846373401418218439640974368816),(128,117659959230615),(129,76473450479738995181469900),(133,120409074057373),(134,500937519657846347408922769385158903341104),(135,8634116679520659103951),(136,70370489188366),(137,8670987648018593169564),(181,856757874586225719177231654945),(183,1288047087359016974),(184,157232310468630),(185,157232310468622),(186,157232310435854),(187,7018560560291902968519433935601686),(201,1026944423119003801),(212,203417369329699),(214,8412526042313250930856),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,14905419600110310195234),(220,873791246241448070),(221,76171182131329593450250374),(222,873797843311214726),(229,107214464712872),(233,1324083581899038726),(234,1324114368828596230),(235,76473450448190155471052968),(238,129207985717422),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981128999046),(244,1089987120515678387),(246,32342160285471891928596494),(247,11142090152090762821673),(254,124807925784691),(270,163425616307353245215308726278),(271,9150269686874108518416),(274,102815948316811),(278,1062978716488294539),(280,837765199746654346),(281,139104396025962),(282,1053937981860438154),(283,1053944578930204810),(287,1414190210337841178),(288,34714767393885933500583382057903757640672481845282),(289,5132048863433349210006662137102540),(293,76171514199766512648683714),(295,130302598029450),(300,517281374827561275734419510301477951127599),(329,9187564032778806075537),(332,132506654679185),(338,1378133375302656018),(339,1378164161628233746),(344,23112760262132899131142545239918718235236606640272),(345,133603213394067),(346,837769598262837394),(347,1089973376620331187),(348,1089971177462849682),(354,174245177351909006016041879820547385737248),(359,563013732679901244),(363,16174546990),(364,1139543212178202799),(373,15100993689),(374,8855401009271242760281),(386,4722848401019082522671),(391,131955221250192),(396,626468692572330522961732239554),(412,175604977469897564060945623318035337723983),(417,579425459663930110096941596806),(419,14794739153262386675778),(421,1058472370632253645),(435,31133086873890274567987214),(436,100067437764751),(437,139104530301109),(445,127007485706375),(446,1035945575865450695),(447,963883583378350214),(448,1035941177416278150),(449,4888640139939716502281388394299568),(456,5132048865549338369752181948137666),(462,16175161517),(463,5132024102819174781977622345949320),(465,2028466290842674116885172300431366),(466,1288055334098911249),(468,856725237389638863760793460762),(469,1292566082363932698),(470,326709956584929202385507594057951587049486),(472,12175256455500821782538),(473,12175328513094859710474),(477,990912328303599755),(480,6826088033725415800972),(482,1026919683100868776),(483,8634062630277010899082),(484,1053962173263995018),(491,262466865149147846887761592326),(501,12618090910408166268950),(503,6494042131851751071879),(504,1504245711217672206),(508,113812943519879),(520,14315123814493300736017),(524,1080987614285004815),(527,2028466291749516060052333485178886),(529,35063091961362347096424518),(534,96218610139289),(535,12470512453668838203410),(536,74055672631994578025996458),(537,12618090910408166268998),(542,16980385949),(543,1089988771796639890),(544,133055739748507),(548,123314123386405014953541657),(561,113261912653921),(562,747788327911460538984306098190),(563,2454456315757160032593616063086606),(564,139104396075228),(565,1540279456911474758),(566,1540279456911474710),(567,1540279456911376406),(568,1540278906820018198),(570,71032804631087402815512770),(576,76171182131347190535807123),(581,8412701696994047139979),(584,1090003058870050833),(587,1085491218274975904),(592,8412692696941886718105),(596,9187505488733838868674),(599,616567287988934789903635005634),(600,576493741612023834),(606,1117015867454570701),(608,1117015867454570648),(610,1139544311085883549),(611,9150593986187239162008),(613,100065222729825),(614,4722803382067117948953),(615,7895909108658951888924),(616,1558296054712647754),(617,1558296054712647706),(618,1558296054712582170),(619,1558295504352788506),(620,69520134529876093897367686),(621,792729753027223687),(623,34760011924705551143452694),(628,986403780672307293),(635,38690238431659348105814095),(637,123707340529821),(642,122408351372412926619615298),(647,2515266406971510306941989988876316),(652,9335142492817742848157),(653,8412710713539151020189),(658,8412728729037172129949),(662,9335079443521531822237),(667,2596433185703174020308357112676381),(668,58491143595836943550005854831098126368),(669,6826088033726422458510),(670,12765628834750780792858),(671,15100682333),(672,1121499123767738538),(673,10551929466763308433433),(674,3383424),(675,138554572284025),(677,8965991420966634496134),(678,34759975017706602023297038),(679,12987084341976316444704),(682,75264044999739153810210976),(688,194620672491619),(689,194621209395299),(690,601710194387062244390360170690),(691,15705358563),(692,72543851144044012234473486),(693,16242262243),(695,91282533294900588231122958),(696,576510782230208526),(698,76171477306278366437531848),(699,4908882922159277873238764220268566),(703,5792971277609987088524),(706,120410416210059),(711,128106460790951),(713,8523418192982236782734),(719,846824135369716858559388114966),(721,111829881547431942942285874),(722,7627077366491404415415201427030088),(723,13282196226605859799080),(730,1117024664621465800),(731,9298140883638609731611),(732,1117020816129196200),(733,5132063720527541468419681311613080),(735,63145347830456800377835441619514777626),(746,113261912399969),(750,76171477306278366437540040),(751,9150598488137263218840),(752,9335169527060629250228),(755,517250467903347459517702984790224400875586),(756,139104597450925),(759,132506923385005),(764,86444136643141245315014673),(766,1080994218401956012),(767,76171255927335082675323052),(768,626472622208528154501192302766),(770,990912325082046604),(775,62266173752288552179286150),(776,1288061931168702478),(779,76171219020335036996460713),(789,136355885244596),(791,131953609793553),(792,100067639132328),(796,623995230898868868974619549850),(800,74962293200719308108980422),(803,14020088512500382261301),(804,7416487435122425118868),(805,13724936103172250435636),(812,72846340947973834312057026),(814,1139547061408899245),(815,1117027414004367540),(816,569514684466392652439331405958),(830,13208337187768711700553),(834,100065222729807),(835,539797474468438135779357843594),(839,9187298300608306823336),(841,8855504605810728960144),(846,15101263905),(849,16174669984),(850,4868318111416816642113933679001614),(856,138555110064257),(857,3394610782212584636438),(858,3539072),(865,14905550244087023403104),(866,14351864145614343323654),(867,120410415939723),(868,14499438098204019736582),(869,68917073739262014017183889),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,1012671526458540489583735668770),(874,139104395993293),(875,8412728729038447247554),(876,3514655),(877,3547451),(878,113643749955257344492765209),(879,30225248653401504820248600),(881,1582191371073917348503010435743750),(882,123159128227984),(883,623996742093014357411377103055),(884,14647165183078376472610),(885,123315045737123898500702274),(886,3449113),(888,3514653),(889,3383583),(893,581900130890490747562029564038),(894,3547423),(895,1540297598853333017),(896,3187043),(897,3187015),(898,1666447868389384290),(899,990912328437547147),(900,3219787),(903,990912328974688403),(904,9150548933144977547322),(905,68917073739274662092333259),(907,3481903),(909,3547439),(912,3186995),(913,123155504037921),(915,1135039055814991951),(917,3350841),(918,76473708517960702664016045),(919,1058442130840731787),(920,4722852930459380867114),(921,14020088512500852293692),(923,8117553796213210980506),(924,21269676413707195406322908919482286109),(925,916177787583101432530488442964),(926,132503702003885),(927,14942313105852063088706),(928,1089951383434608754),(929,10551929455767185498137),(930,1080962878159519856),(931,131956429406390),(932,109412029908202684592807978),(933,3187019),(934,810742502202245148),(936,40213893525859272070707472436092682254),(937,3481935),(938,3514703),(939,3187027),(941,1116972981198831736),(942,36574286196933771584536624),(943,596756014533390891336538120360),(944,113261912399889),(945,19109680895795185690677187267669344262),(946,13356357003319171670058),(947,3514711),(949,136905372278944),(950,1058448728716075162),(951,2535581007851665260734022372622370),(952,3514715),(954,1085496717980950733),(955,1053941280395296874),(957,2596457950851484390713205973286944),(959,3514721),(960,2040035),(962,1859767),(965,76473708765680674818171053),(966,1932092074401251350),(967,3449191),(968,76473229087284363116740802),(970,139103321825437),(973,5111781311528574055189794104475704),(974,32644945066125572801159182),(975,8929291605748087439565),(976,810742502202212376),(977,132503366246416),(978,896343550772709526475916542026),(979,114852565094406983399596124),(980,136355885244595),(982,74962293182703810289180872),(983,3481969),(984,72543851207126848516399216),(985,1121521666641903773),(986,16174735535),(987,16980582641),(988,123615100178949695544049670),(989,576524531696025650),(992,1771099123350495215633),(993,563003285842886688),(995,123709554925713),(996,15101296673),(998,41875103893079294094929030718045937696),(1000,9298240005718076661856),(1001,38688983926947801589170246),(1003,9335174030110165246157),(1004,614085967374912069239392911392),(1005,1085463728604979342),(1006,576527280542253112),(1007,132502963200105),(1008,139104060350645),(1009,3440768),(1010,3473536),(1011,131955221250145),(1012,1008927827197239452),(1013,5111707026661743613421468367716366),(1016,14362001441),(1020,4462667440744359578133654846775441),(1021,131955220938849),(1026,72846267097939447437983878),(1027,9335169526511544615112),(1034,74962256073013189848268944),(1035,131953610326113),(1038,11585037195888675905562),(1039,1116992775226917016),(1040,9298240006265349996719),(1041,106390195055573522862243872),(1044,1117024662808698958),(1045,1026919682631098536),(1046,1117024664687747178),(1052,343042845502130519924565002304192707297305),(1053,131956429209744),(1056,1080949682677350433),(1061,1117024663614005338),(1062,76473745659147929032982703),(1068,15089733922307694616582),(1069,113811668475937),(1071,100065357152390),(1073,837768498281513018),(1074,76473487400253688167121097),(1076,927840490828922958),(1077,1117015866715676750),(1078,963869287847886934),(1080,981883686357368922),(1081,9150593965844059193473),(1082,1008886590141939808),(1083,132505983885488),(1084,9335137971074227364009),(1085,708174245916458613843268861984),(1086,2454431560583041301546289728946210),(1087,76473450263543670596026540),(1089,116011027546259),(1091,1135006073687965820),(1093,9335137988668561154249),(1094,16644489345),(1095,120409073991837),(1096,11342651537),(1097,1049465718582927530),(1098,13577348635934797389872),(1099,129205167055002),(1100,8486322025257252274310),(1101,120958494179424),(1102,34760011924706101771681818),(1103,262466865186225991416331493382),(1104,72543851207125748870553712),(1107,896312544523829383),(1123,5111736737223424314328506623270944),(1138,792726452680319022),(1139,16617236416925606785221221818539524102),(1140,74962034901235487602073643),(1144,1117024664419311718),(1145,15839289450),(1146,123155772473377),(1151,4722848400468722704410),(1153,1089973926376087722),(1157,1974501),(1167,1058466323519627465),(1168,1116971881083052111),(1176,76472970819354333613318338),(1183,136900540366993),(1191,1053970420540760265),(1192,66496823744058005826723980),(1193,1771099123350495215630),(1199,4169401059855831400473),(1203,131953610203261),(1206,8966144543353965183130),(1216,981863889644150799),(1217,1117024662808625249),(1218,196819561537603),(1219,1288072926284922897),(1220,1360149213027319825),(1221,8670987648569691291822),(1222,8633859946850014077069),(1223,9150621011629736509529),(1224,9150666047626010296409),(1225,8670987648018593210524),(1226,783720353071489158),(1227,113813010899089),(1228,12550815771),(1229,3449209),(1230,1080987069428400270),(1231,139103322202272),(1232,4722911480553876947000),(1233,316949224343182217754622492704),(1234,1085463728806281351),(1235,2892063),(1236,1135030265225158734),(1237,576514084792107040),(1238,896344759624742151614636867626),(1239,11622025295916583059516),(1240,68917073748280760425775261),(1241,96768365928601),(1242,74962293200712710972170447),(1243,3481959),(1244,4722884455657577693222),(1245,576527279736946744),(1246,544999334170386520),(1247,1058466873409683663),(1248,15839617219),(1249,7158178969948368552070),(1250,127008023109834),(1251,487301631484064890391735115939970007236679),(1252,13892804747),(1253,120960977592459),(1254,129206509478030),(1255,118211392708743),(1256,1058448728514674830),(1257,1117024664016781432),(1258,138554573062273),(1259,113812742398087),(1260,1008892084880678937),(1261,76473708774696121416466584),(1262,3506304),(1263,576511335945879578),(1264,5030394144708060616257149094674464),(1265,12618505269611430862870),(1266,139104396075183),(1267,1288079525166710798),(1268,11142315338119512449038),(1269,8965991420966902775942),(1270,9187505471139035340972),(1271,1771099123350495248398),(1272,139104596893867),(1273,139104396075240),(1274,15101296793),(1275,1139543212648317130),(1276,1139513522478481561),(1277,123708548317337),(1278,70370891841550),(1279,132503500562592),(1280,3416379),(1281,512565815771121345115649622159),(1282,9335079445720152146073),(1283,9335079445721964413122),(1284,139102986281120),(1285,8597218666330316988586),(1286,563016481593032760),(1287,1288061931168702486),(1288,107214867234971),(1289,8412728714190879137937),(1290,14765744323),(1291,16980418780),(1292,3449175),(1293,2810143),(1294,3247018808625516986390),(1295,963870386218524806),(1296,120960977551507),(1297,11745468576),(1298,9335079443522806939842),(1299,1117015867252981849),(1300,3416445),(1301,1013409982455160956),(1302,3408000),(1303,576493191252230170),(1304,14315123807345938333762),(1305,842274846687830140),(1306,2072805),(1307,102816686686381),(1308,981887535050621074),(1309,846853145309220565352855535686),(1310,8707921662516351344815),(1311,16174743727),(1312,3416411),(1313,2842967),(1314,3247018808625516978190),(1315,127008023109774),(1316,118211393167502),(1317,1116990023025008686),(1318,614089896642359503180113969304),(1319,9335079445720555077792),(1320,616566986015765833424005963970),(1321,138555109933185),(1322,136355549806721),(1323,136354475720833),(1324,1080994218401956011),(1325,16174653600),(1326,70370891874326),(1327,932353986194964614),(1328,1035945575462789254),(1329,7708172398800220013494626989596701),(1330,846849518089030855946956030024),(1331,1441825),(1333,4722780864068108902429),(1334,576524531696156754),(1335,1414199006430904349),(1336,4722929499351238410332),(1337,1008926173768187931),(1338,10552519480646496944142),(1339,100617059377294),(1340,4722884447410435317786),(1341,563016481593065532),(1342,102816619602090),(1343,132505715417264),(1344,284753715345052506867613786141),(1345,1135030266030686301),(1346,576493741612089370),(1347,563012083009732650),(1348,16174678121),(1349,4722884455657577725994),(1350,1116994424628682904),(1351,10552551020144385187899),(1352,12765664862997775466522),(1353,972895727079022663),(1354,3449203),(1355,576487143736950822),(1356,38689205310399632579715104),(1357,133603213615274),(1358,132503567728809),(1359,118211392684167),(1360,981863891188064346),(1361,6826092539524871831700),(1362,1695939),(1363,576514084724908058),(1364,12550750259),(1365,1058466323385409690),(1366,9335174022963675021472),(1367,68915929865478614002499726),(1368,1135037413930401964),(1369,113811198763143),(1370,102816753819802),(1371,9150598488137598763160),(1372,1427393350175690777636576004053539818221813778),(1373,708172432675303137889025908768),(1374,3416435),(1375,11142315338119445266446),(1376,16174547089),(1377,136905372336297),(1378,8043483048051938164750),(1379,14362230870),(1380,1761394),(1381,933974),(1382,1053943479552794762),(1383,16175136943),(1384,113810661818503),(1385,13651153631026661179442),(1386,8633913992245169733770),(1387,846820508149126327687409426454),(1388,113811198918791),(1389,16174743721),(1390,9150639005139001606187),(1391,986402131606552718),(1392,16242229475),(1393,14020088509751603503133),(1394,129207784136843),(1395,1288061930967343126),(1396,4746638487916962420415619037257760),(1397,131956429406352),(1398,113648177664763679797346360),(1399,1139543212648317098),(1400,76473450479740094625972418),(1401,16980344949),(1402,128657693171867),(1403,2039894),(1404,106390195055573522660458525),(1405,71032730812578761746538634),(1406,100065759469601),(1407,76472970792326687528386754),(1408,986406529451647123),(1409,118211393175753),(1410,1117027414004408500),(1411,4722929486155286315037),(1412,139102986346675),(1413,1053956124741828779),(1414,990912328639144083),(1415,3481963),(1416,96218677321870),(1417,3416427),(1418,1103514963975757970),(1419,85772108693537),(1420,13355960682153647882282),(1421,106665178685613),(1422,121509928083654),(1423,1135026963334570077),(1424,14698438810),(1425,8117409653533988520083),(1426,12148015257),(1427,1085491218274844817),(1428,139103322202328),(1429,1058466323049865370),(1430,14020088508102268911676),(1431,123709823819987),(1432,11611144337),(1433,576510784042172438),(1434,8412710712439907877058),(1436,8412728726839155589314),(1437,9187505493132019597506),(1438,8412710712440109154446),(1439,100066027380761),(1440,8412728728488423030978),(1441,990912329109119178),(1442,128108205777056),(1443,12214796374),(1444,129207314800838),(1445,139104597319899),(1446,100065222189071),(1447,100067236249615),(1448,120410617782426),(1449,1288077324331466777),(1450,1035948325181448397),(1451,2842911),(1452,15101296785),(1453,1089973926577488042),(1454,2039922),(1455,100062068416537),(1456,8634067138824709456076),(1457,12765709902292852490266),(1458,132506990731433),(1459,13356005721448725102666),(1460,136905372786864),(1461,12349317273),(1462,3247018808625516986393),(1463,8412728726838417309849),(1464,128106997825704),(1465,576509136654090262),(1466,9298244509318241878237),(1467,134702725243050),(1468,7637861822024833564697),(1469,5111736734802547120809442506178585),(1470,842273747780362407),(1471,136905037275306),(1472,8634116677871190270156),(1473,1139539913509298381),(1474,990879889489027212),(1475,4746623651378161906564458566909966),(1476,139102986313901),(1477,12766061192959392145434),(1478,15235178663),(1479,911198831170274988814479605808),(1480,123314123386402266375880770),(1481,93469629595694),(1482,113812742217867),(1483,1035925232752582790),(1484,1486237360290619402),(1485,15827788350986566361114),(1486,12766142253354638237722),(1487,76473450488742895968469198),(1488,16711590064),(1489,1053962173465329862),(1490,15052993570294320398402),(1491,9298240006267967611082),(1492,1139536065151385753),(1493,932345188222902415),(1494,2973824),(1495,9335079445720152088721),(1496,134705275699413),(1497,13893189767),(1498,1135039612953886924),(1499,132506252026009),(1500,1507361),(1501,11611086993),(1502,15101264025),(1503,15101296729),(1504,626472622208284932630570762413),(1505,130307229155533),(1506,16711418009),(1507,13208413754460270772294),(1508,1040428282691272873),(1509,76473745411448850015985837),(1510,129758144356491),(1511,1040445325121503367),(1512,11585037213481465954351),(1513,5132048865247070021339483695603883),(1514,581901340111435754874072531138),(1515,123314123386405015691821122),(1516,1558296054712582203),(1517,12550750355),(1518,7302553858654636807934968194465862),(1519,1139547611030438069),(1520,1612398074985767010),(1521,995415927796752562),(1522,1139540460647653546),(1523,131953610326095),(1524,1247046469598402444111371694857565554346160134192789567782743683227720),(1525,1310777),(1526,626470506182456906985476997296),(1527,15101239456),(1528,16175169709),(1529,136905372827879),(1530,1288072926284955665),(1531,599233709255209296722970951818),(1532,70370891874318),(1533,12416549017),(1534,1288079523354746894),(1535,1012721393541574235948188811274),(1536,12765709907790410670109),(1537,626467483757186866425871523994),(1538,123708816728209),(1539,12507189738243388162054),(1540,833266548055834670),(1541,130305953980587),(1542,16175169711),(1543,1288079527045734425),(1544,96218677100583),(1545,16174686254),(1546,1441849),(1547,12175256455500821782571),(1548,68917073730254814762475673),(1549,5132043911673376540432648176787628),(1550,11745337489),(1551,12349317265),(1552,86447125308448151752818735),(1553,1013427576117665815),(1554,1103514961828012178),(1555,125356406562976),(1556,136905372385404),(1557,1053969871657287846),(1558,4722830402015615115286),(1559,132506923172013),(1560,940873120095320660024565923891),(1561,2068998919981883390543564107759622),(1563,1026942225639661710),(1564,139102986543277),(1565,66499000730108219589451930),(1566,9298240006267967471818),(1567,66195846802871445708161179),(1568,873796744135131270),(1569,4464503924086947323918),(1570,114852675792886373519163437),(1571,132506923630797),(1572,1135028616763613340),(1573,102816082509963),(1575,1288077323928805393),(1576,968387731553378443),(1577,86447494243329625943932975),(1578,120960977551387),(1579,76171182131347190535807180),(1581,12549775387),(1582,1139547061341315245),(1583,1310769),(1584,66498742309027761852973196),(1586,1062978719844114637),(1587,8634085135073625366571),(1589,132506990485703),(1590,8670987639222433071242),(1591,16175136913),(1592,16175169681),(1593,139104396075153),(1594,1058470171944542378),(1595,114852675792886373922201692),(1596,16174424169),(1597,2089335797133173826439968242941962),(1600,1558304301049856011),(1602,132503500464273),(1604,8929215044004330766538),(1605,8929282601297611768013),(1606,73148129640483477639479442),(1607,15101296797),(1609,103367400792108542938767439),(1611,14161502355),(1613,129205167038618),(1614,139104395952333),(1615,1085496717980852429),(1616,1135039612953878729),(1617,599233709292125307270466224332),(1619,9187505488733100589209),(1620,136901010129049),(1622,16174743725),(1623,1139547061408850093),(1624,139104932823221),(1625,1089973926376145066),(1629,1089992620221554834),(1630,128106997817486),(1631,9298244509316563935374),(1633,38689869442725882091987023),(1634,16980541549),(1636,13208337187768711635019),(1637,53199119357155448965939336),(1639,1035947225669820618),(1640,1058466323519676623),(1641,1040451924875927757),(1643,1049465171377447046),(1645,1035947225669755014),(1647,262473514573395310948597170186),(1648,921139219441970303187357958226),(1649,139104597401773),(1650,120410416398475),(1651,8929215044004330725581),(1652,120409610993820),(1654,113259361722383),(1655,1008919575893254240),(1656,120410080764051),(1657,8412701696994047139994),(1659,139103993299149),(1660,576504186167099414),(1661,129207784562827),(1662,76473708761182573084483798),(1663,127007486197961),(1664,139104463233197),(1665,15100879001),(1668,69520023853914703256576147),(1669,139104597450987),(1671,1135039612953657449),(1672,1026942225639629000),(1673,842261101517348988),(1674,1094495119531794579),(1677,995407130629849244),(1678,1135039612953886923),(1679,139104396075184),(1682,1085496717980688557),(1686,1026919682966675591),(1687,873801143859667114),(1689,1139547061408858292),(1690,132502963724459),(1692,7505115550093248009750285254524978),(1693,15101264017),(1694,102816753819818),(1695,1080983771161567322),(1697,1085489020795371696),(1698,13872496542763753201720),(1699,1035929631335964806),(1700,8412728725738905682080),(1701,9298172442926029996188),(1703,8929066406522781909138),(1704,119857236893723),(1705,1116971880478941263),(1708,139104933011692),(1709,927841585709375559),(1710,1035927977571737699),(1711,684626315781611544),(1712,1139544862251368620),(1713,76473561182699992212930731),(1714,9335133468024087371936),(1715,102816485294240),(1716,1058470170803527855),(1719,1139542662825058485),(1721,914332989407846546),(1722,16711549097),(1723,132506721837225),(1725,9298172442927036965020),(1726,990912328639144093),(1727,13355929156955920621615),(1728,1080949679992348697),(1730,1116992773347287127),(1733,16711393433),(1734,100616656650385),(1736,1117015867252736089),(1737,7896134288640320413774),(1740,128104850071694),(1741,8634058125027780444298),(1742,16711950489),(1743,1053944579600277547),(1744,9298167934925336166493),(1745,132503366434993),(1746,100066027593755),(1747,100067639173265),(1751,113261911859215),(1754,76473450448210498046935221),(1755,12147990681),(1757,1116992774958588056),(1758,1067478468093370536),(1760,120406858768467),(1761,1080963974248079463),(1762,13208386729564038815782),(1763,129207314800782),(1764,12282405040),(1765,1026923531458674856),(1766,1080949678985674769),(1767,8744810635517526139046),(1768,130305752514731),(1770,8412548564159678480504),(1771,623996742093032377854448730280),(1772,16175112368),(1774,8892384588107202551974),(1780,1121524412534620262),(1782,8412728726838350250144),(1784,8707921672960638042284),(1787,1026919682966675598),(1788,9335137989217176010933),(1789,1116991675178483832),(1790,1062978719843836079),(1793,13355924648408021327914),(1794,1035945026109628550),(1795,129207314800775),(1796,119311441715402),(1797,74962292980016535538368664),(1798,16980517037),(1799,9298244509317503254700),(1800,1080964528030990480),(1801,5030592244733914468032463946072089),(1803,1053945129088696492),(1804,1053945129424298158),(1805,164713282643592123120496281013406914592793),(1806,1053939631262097546),(1807,139104060448987),(1808,16174735529),(1809,13651113095330339184727),(1810,72846193301954303540723881),(1811,12282405024),(1812,8892172918375430095021),(1814,15101001873),(1815,37783396492986990186438681),(1816,1000293334364073782189368819741),(1819,1090003065044598898),(1820,124806650757288),(1821,8412557571359201657000),(1823,8892339550461929816160),(1824,9187505493132220924098),(1825,1116992771535577203),(1827,12349464745),(1828,16711540905),(1829,12618090910408166268953),(1830,1117010367547113561),(1833,1058452577610760367),(1835,990912328102273181),(1836,1085463728873414798),(1839,103367622207080622914215958),(1841,932356187030143111),(1842,76473708765688922161709233),(1844,9298240006267967250602),(1845,120410617364555),(1846,132506654736553),(1847,16175128745),(1848,123706870669465),(1849,1035941171577012321),(1850,1008905284121591904),(1852,70729023428980979902242951),(1854,4746653355894328173782950527434919),(1855,963872585039691799),(1856,117659959230487),(1858,810742502202146832),(1859,1630433370859986986),(1865,109412398870107956040917039),(1866,11745362065),(1867,9150688561780017922200),(1868,792729753027199111),(1871,32342123247851515010088977),(1872,123315045795672343192510530),(1873,76473450448188506404946088),(1875,127007485730951),(1876,1914089222441812010),(1877,1058466873409659027),(1879,14351864159359312551942),(1880,1067482318196007054),(1882,1085496716705767594),(1884,15101288605),(1885,1026944423790395545),(1886,15101001885),(1888,132506654941360),(1889,132503299317935),(1890,11611119761),(1894,139104933011676),(1895,15100977305),(1896,139102986379445),(1897,9187505493130475733149),(1898,16711590048),(1899,9187505493132153733280),(1900,9335151504965135564994),(1901,14942159963120948363279),(1902,9335174022963675021457),(1903,71032989121046137846489222),(1904,132506990272657),(1906,8633913992795529773222),(1908,16711860310),(1910,963849490866233359),(1911,113812742193227),(1915,9150688575524651630772),(1917,123709823328401),(1918,8117346603139205333137),(1921,9298276025712023183453),(1924,932341891634348167),(1927,932341341542989959),(1929,12765709912188457246749),(1935,68916815340722098231640220),(1936,599233708074473546525510582444),(1938,70730573005027165586423976),(1939,9298140877039728304144),(1940,981870491076804751),(1941,1080983767806246939),(1952,119857237680263),(1953,1103507265045233832),(1954,9297978721614217019424),(1955,102266795941915),(1956,9335133493865228107948),(1957,133603213615258),(1968,1139544862251368629),(1969,11812413585),(1971,777502516148493539412450148399),(1973,747786513489713412628992614414),(1974,8855491099955487432747),(1975,1080963428250927248),(1979,102266796474395),(1982,139104396075177),(1985,85772108308513),(1988,9298275989428407902297),(1995,136900540342417),(1996,101166882201745),(2000,132503433453728),(2002,9298240005716868702286),(2003,61149599567608198992587028488545640496),(2007,71032730817082911062605962),(2009,8117553796212875042955),(2010,9298140877040802078813),(2011,16174522513),(2012,7637861880305124786314),(2013,76473450479738993033724076),(2014,626472622208528154498507923630),(2016,12281905238),(2018,9298212957725321977899),(2023,981886983817609243),(2024,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145449b8f2b09a9 0x1bd4520855709da 0x3604522817507d2 0x1ac420c85691222) (w 0x1f2e4bb848d01e6 0xccc16882010e89 0x14ac3ca86ad0662 0x281a3cac6b10f96)) (q (w 0x1ac44aa88f713f6 0x1e563ca88310aae 0x1f2e4aa88f71559 0x25d41b0856512c9) (w 0xf7c35283ad148a 0x2cec49b88311082 0x15643d8847d0972 0x21443e589790aae))) (q (q (w 0x15a4488895511ee 0x3b4c3ca84610832 0xeb64aa88f70f2a 0x15962ab88a10ab1) (w 0x251c2b283ad1249 0x159633788be875b 0x1e2c1ed83bd0bf9 0x13842a986af1222)) (q (w 0x1074522851506c2 0x119c621848d126e 0x25d44bb8675124a 0x106442886b1117e) (w 0x3cc33a89248833 0x159441888bf0832 0x6640cf81a11012 0x19cc45f441982f2)))) (q (q (q (w 0xc6220cc41912ca 0x10641d643198946 0x1ea418943ad928e 0x106628a86ad09ca) (w 0x15962708d7309c9 0x10c62f9843119c5 0x1b322b4cf6f065d 0x7a352c325064e)) (q (w 0x35bc060478b8cd2 0x7c35f83ac8f2b 0x15623d4c66912ee 0x155c04987b1986e) (w 0x21065d685c68f97 0x37b2450c4331165 0x2f6441f4911896e 0x24442ac4965908e))) (q (q (w 0x29a67678f1e9223 0xd2c35a871b0ade 0x7c0008b6f094e 0x9621a5c4b90d62) (w 0xa545348fc50cd6 0x83c2e98001051e 0x28a43b3825b1142 0x28b44ee871b0db6)) (q (w 0x445882750d6a 0x1dc1a583f506b6 0x1ac41ef801f07f6 0x11f425384b916de) (w 0xa54147829b0ab2 0x24443658a1316b2 0x96650282750f96 0xc4a1a5c4c50a31))))) (q (q (q (q (w 0x13436244c58c5a 0xdd61ba85948a33 0x3dba365c6b913b9 0xc423e5c3331aca) (w 0x18d42b386ab0b96 0x347a314c66b0c52 0x18d65778fbb048a 0x244635b8b5d12f5)) (q (w 0x10344ba8af10aa5 0x23e44ac8a210772 0x38da502c9130a2a 0x139c03085d30bd6) (w 0x145450287410786 0x25645a047419016 0x124247cc51511f2 0x244c5ac880b0daa))) (q (q (w 0x1d02248c8f90a2a 0x90c2ab80070342 0x1454594844d087e 0xf1a248cb610922) (w 0x1d06006814b192e 0x3ca247cc07b13dd 0x28cc5b5491381aa 0xcc41648c2692b3)) (q (w 0x4841cd8b34940b 0x2241f8439b823e 0x2cd60cd80b894d3 0x23ca59bc2810789) (w 0x33e448348f38bd6 0x26ac6e0846c975b 0x155261ac7e31432 0x15562928c05032e)))) (q (q (q (w 0xf2628a85270791 0x251a61bc5271871 0x1afc07542ed85da 0xb9c73a8dfb1812) (w 0x1afc4d14c0985d2 0x30e607981749347 0x279a626c0af0c21 0x3f469c4c59815e)) (q (w 0x1f943f187af152a 0x24ec56e89e081fb 0x407586bf11ba 0x2344574892c93c3) (w 0x5e413a829b13c2 0x47138dc90f6e 0x23a435f88d095d3 0x1edc4d44c6395ba))) (q (q (w 0x2a94470486b90d6 0x26a62798a9891c3 0x2a960fd8ab51055 0x31a60d082890669) (w 0x2f242ca85cb1855 0x76e5b281db0b5a 0x185226fc35b09bd 0x2acc0de458f8b1e)) (q (w 0x37dc06882730452 0x56468d45ad84e2 0x2ace18883151612 0x2bd435783db14b1) (w 0x37dc166831307f6 0x2c6c1158d6104e2 0xcfc1a083fe9793 0x31f6326801a9857)))))) (q (q (q (q (q (w 0x2044422807b1871 0x1af46fd48458fde 0x389c5988c398e8a 0x31fe52a81a11b1a) (w 0xcc2641c78b0cd2 0x2b744c44c8785d2 0x2e2c5c74c918002 0x33ec2ec8faf18da)) (q (w 0x46488df104f6 0x29043d787171c8e 0x23c462786f50df2 0x19cc3c28fc112f6) (w 0x66442a812f0cde 0x23f45d48835190e 0x6fc35e88dd101a 0x1ac452a82e90386))) (q (q (w 0x2e3e1748e469717 0xe844168f6d1631 0x2c4c28a84e1137e 0x153437a841d1096) (w 0x403d81751886 0x25d40c080f3171e 0x123433988f10cde 0x2ea44188675124a)) (q (w 0x70c3588a5511ee 0x20a45c5880912ee 0x2c66641878b0cd2 0x212c21280f30d65) (w 0x2ea441a84ed0a2a 0x25743588a5511fa 0x1be438b8c909717 0xcbc16d874304d6)))) (q (q (q (w 0x2e2c3578b890492 0x25ec7e088dd195e 0x23f45d48835030e 0x10f435e885512ba) (w 0x2e2e52a86b10cde 0xe4c4258b490f49 0x333c26183eb0742 0x196c2ec855308fa)) (q (w 0x1ac452a86ad0d5e 0x109435947a592f6 0x13b428a884b0d67 0x1bdc5898a190f4a) (w 0x37ec07987430dea 0x2ea441a81871716 0x23f47e0897b10aa 0x1af446e895d101a))) (q (q (w 0x19bc21e86730cea 0x306a3d2ca550d62 0x212c20e8515137e 0x1bdc50c8e5f0dfe) (w 0x24944bb887b01e6 0x295447b8ba91062 0x25c5c9550d62 0x1bd41358b131afe)) (q (w 0x924197887b05b6 0x19d43578b890bb2 0xd6c44e487b91b2 0x14544258ba30266) (w 0x157c43d84ed0a4e 0x12345c58caf105a 0x21445d48831030e 0x23dc404892512ea))))) (q (q (q (q (w 0x1e944aa88d912ee 0x19bc339843d11e2 0x20a452a86b10cea 0x19a458c8c830f16) (w 0x37ec35b88868f4b 0x21ee3088844905b 0x7960f28fd113ad 0x20444128a811065)) (q (w 0x20463f58a451036 0x1fdc3f68d5116d9 0x2046408807b1dda 0x87e03d821f1dd9) (w 0x13544b283231279 0x1bd45008a41060e 0x13b410f889d94ea 0x11f438885531aa2))) (q (q (w 0xcac16e829f1022 0x2fbc0bc819f0332 0x31bc30a83bd17aa 0xd41b885b90aea) (w 0xe841fe835b1216 0x14ca01aca5307f6 0xd4465f8199077a 0x29842ac8553069e)) (q (w 0xff41fd803519b6 0x35ec530403594a6 0x227210fc03119b6 0x1f3446d45339aa2) (w 0xa7c3f585330f9b 0x16e430a832b05ba 0x20460bc84ed1892 0x20dc49e8e4b12f9)))) (q (q (q (w 0x280450c83070d32 0x29d429986f50dee 0x14ce3f587cd1aa2 0xb9c1958c2f0011) (w 0x11f4299829f05ba 0xe8401688110aa6 0x87c1fa864114be 0x1dc0f2890b0002)) (q (w 0x6640cf81a102f2 0x24444be421f94a6 0x5d443d8e7e8a67 0x25cc7e287648d33) (w 0xe5435b83f512d6 0x262c4858b751ece 0x1a6437a8a011626 0x87c37385530dae))) (q (q (w 0x5e40d0819f0332 0x14cc03b890b0002 0x389c416421f94a6 0x155c6a182910dcf) (w 0x79401a821f0ab2 0x1e143c58a5311c2 0x19d433786690ce6 0x1e2a01ac7a50002)) (q (w 0x388401a41e594a6 0x1ec52240358f4a 0x87e40688351252 0x1edc57489e11ce9) (w 0x200435f880c8ecb 0x139409489ef00f6 0x272c0398605162a 0x1d942908ce70d5a))))))) (q (q (q (q (q (q (w 0x3024631832f04ea 0x19d43c28d010c02 0x19bc0008179032a 0x180671087b7003e) (w 0x180452d8c090661 0x389c43946018f6e 0x18163db8fa114b6 0x83c56e878515dd)) (q (w 0x4bc47c47658f6e 0x1edc3378fbc8f9b 0xa6c3e6880c8fd7 0x18140bc832f04ea) (w 0x1d943db801f0d7e 0x435f88dd10aa 0x1edc604801f0c02 0x204671087a48ecb))) (q (q (w 0xa6c439c7cd1001 0x204473a8dc904ea 0x43b288d11092 0x318c30281790c02) (w 0xd43db801f0fd6 0x1e9401a8e0d0f4a 0xe5433985b88c03 0x2d6452f476587fa)) (q (w 0x1d945b883c907e6 0x184c2fb8009001e 0xb9c48587b70c2a 0x222c261476585d2) (w 0x15644cf8bef136a 0x2ea43db87650656 0x222c50344c39216 0x242c2ac899f0aae)))) (q (q (q (w 0x19d474b86ac8ecb 0x2ea450385530f6e 0x2c542b248119216 0xe4c52f86ad000e) (w 0x6842a8888b0946 0x20942468b7890f7 0x248a445c93b1232 0x29d23fec7fd1d3e)) (q (w 0x1dcc269489d8dfa 0x1ff4212889d027a 0x2334388854c91e3 0x1c4600088f11036) (w 0x202c478ce9f12dd 0x17c445871111b6 0x24d202fc00100ee 0x22743ce877317b2))) (q (q (w 0x1b6c40e8aba8f3b 0x4f426a87730dfa 0x23323cec79d1302 0xe843ce8e7f0aee) (w 0xa7c0d8805f07f6 0x17e00080ff05ba 0x17c00680991b35 0x18542ec8b9704ea)) (q (w 0x31ac1b7837106da 0x13b45d1835b072a 0xd3c43d85531652 0x1d940bc81a11022) (w 0x23844858ba90986 0x1edc3f58601087a 0xd63d280350cde 0x3884434866f1a01))))) (q (q (q (q (w 0x1e947b582751b92 0x5e430886f90e2e 0x33b446581991086 0x1fac01a80010342) (w 0x389c434405f8f4a 0x1e9402f8fa114b6 0x1adc48a405f806a 0x19a41b8c01f01ff)) (q (w 0x17e01a805f122e 0x17c483886b01d5 0xd63d28001006a 0x376417382e90ebd) (w 0x1ed401a405f8516 0x29543c540358f4a 0xb722bbc66901d7 0xc445be82630b5a))) (q (q (w 0xcbc1418e3b1bf6 0x1af447e8b1b12ba 0x2c6c6ea801f0f52 0x20a435e895d11fa) (w 0xd43d48669003e 0xba43968c388b5b 0x7c3588c7f1c22 0xabc4708fb88c03)) (q (w 0x178408985cd19f6 0x3994198819915c2 0x19cc197866f1a66 0x31fc70888290c02) (w 0x15dc00f86b10b5a 0x1a1c1894113806a 0x33ec34981f90226 0x39946998ae10bc2)))) (q (q (q (w 0xcc419781990cde 0x31fc70886730c02 0xd400f88290d62 0x44e33485ad0aee) (w 0x56422d84dd0a61 0x327c68585eb0b9e 0xb9c51f8acd08d2 0xc44189882b00c2)) (q (w 0x388451a8ae11c76 0x21ac0f286731a02 0x19a400f8113006a 0x1dc6e38cec855f) (w 0x342410789ef02a2 0xc4413a812900c2 0x4710832f0626 0x15dc4858e3a8aef))) (q (q (w 0x6640d081791c42 0x19cc01a8cad055e 0x17fc1c145ad8226 0x23f41c1c6750b66) (w 0xdc435b86150c26 0xa5c3398669003e 0xe0c30943718226 0xdc448089170c2a)) (q (w 0x19a400f882d052e 0x3c921b8c1130ce6 0x38641b88e21146a 0x44c01a8cad0b5a) (w 0x44a1b8c113147e 0x17ac261405f80be 0x340469988690396 0xb9c15786690226)))))) (q (q (q (q (q (w 0x17e1b8805f05d2 0xb9c416832b1c51 0xdc402f801f05d2 0xd63348113006a) (w 0x181443481cb0ec9 0x3e8452d86e71c4e 0x19a4089801f006a 0x147467340358cde)) (q (w 0x2d842288ca280bf 0x16c46bb4113993a 0xba61438e6c855f 0x17f21b8c5151681) (w 0x2b7a1c1ca591206 0x3b62261c09706f2 0x153a2d6c3510caa 0x15e46de45b1890e))) (q (q (w 0x17fe5ca8a5e8b67 0x1d0a300c41d16c1 0x1aec57c468782f6 0x1cb628e8c9c8dcf) (w 0x16b23a1c6bb1045 0xf7c3cf435786ae 0x9660ce82588b5b 0x2dd22a0c6690a81)) (q (w 0xd3c3d6475f9216 0x185e10486168f17 0x21fa3cec1cb155d 0x199c4da479f838a) (w 0x17fe00285fe8f4b 0x2c1a266c1830999 0x1adc3bd47a98d76 0x119e07984668ef7)))) (q (q (q (w 0x1fe23d6c33b11cd 0xcec3b147b5831e 0x1fe658b88448ec7 0x4323f8c7f10ff9) (w 0x151c3cd410d8d7e 0x1e6e1158bd28a8f 0x9ba07ec6bf01f9 0xd341ab47fd8456)) (q (w 0xd5e35e89a0869b 0x29c21aac3550f15 0x5ec233478b8d6e 0x20460c1895e88cf) (w 0x14da40ec1c51781 0x19e42a345378d7e 0x3f633c80fc8a8f 0x208e17982ef0011))) (q (q (w 0x3a62262c4c50c75 0x18a406b4845812e 0x268a06bc3130d5a 0xc846224869890e) (w 0x148408986ac90d7 0xd84300842290f7 0x233446a855f0a2a 0xf9c46d88d711a2)) (q (w 0x252428a84908847 0x246c19c89428923 0x1aa422185d90aa6 0x44c651841d089a) (w 0x1cb41f3860316c2 0x44e01a801f0ce6 0xce601a83e70921 0xa6c0008c6310e5))))) (q (q (q (q (w 0xb9c6e48a3f04ea 0x21243028e7502f2 0x388419c81130a2a 0x108c1f3887b1a02) (w 0xd400f86730e5a 0x1bf4343882e8227 0x11ac2ac8769033e 0xd845b0841d089a)) (q (w 0x258c42785150486 0x108c08989451246 0xf9c43d872d0ce6 0x2cbc1214113806a) (w 0xf9c396851516c2 0x285450b8371006a 0x38fa121c72d0a2a 0x385c57443398bee))) (q (q (w 0x39d41738b09147e 0x327468081031c42 0xd41f3866f15c2 0x328a211c67303ca) (w 0xce422886510cea 0x1ab42f58b9f0bea 0x1afc01a83e70d5e 0xce60f2801f14aa)) (q (w 0x7c52a86bf0845 0xb640f243398672 0x252c6a9803485b3 0x1ba438f827c8847) (w 0x97c15f831f039e 0x280438b83090616 0x18444f786f50df2 0x65442a812f0112)))) (q (q (q (w 0x1fac4748423013e 0x256c440803511ba 0x5e433989690c06 0x22940f2801f0c0a) (w 0x1fa2211c95d05b2 0x201c2e7815909ba 0xc4c57084690bd6 0x37ec71d866f1c32)) (q (w 0xb642118e2118ba 0x7c0f286730c0a 0x44a211c0eb12ba 0x1aac31e86751b22) (w 0x35fc2fc892d0bb2 0x157c58986d91c06 0x96c4a487150e32 0x1fac63189450cde))) (q (q (w 0x19cc4a1860505f6 0xa6c400807f04ea 0x401a81e51b92 0x108c35f894105b2) (w 0x40a089c0eb003e 0xd5457085cf09ba 0x3864189866f0bd6 0xf9c08988d10552)) (q (w 0x19cc0f28339006a 0x7c35f894105b2 0x38fa089c0eb0846 0x7c35f81e518ba) (w 0x3ae089842301d6 0x224308812f0755 0xa44416411382f2 0x1ac4198833305ce)))))))) (q (q (q (q (q (q (q (w 0x19d441c892a83cb 0x5e40cf81a1106e 0xd41f38e2103ca 0x14444b083591942) (w 0x1ac435b89010a26 0xaa6075801f0a2a 0x19d416cc6b7118d 0x5e40cf81a10673)) (q (w 0x388439e882c86ab 0x7c28a86b11c32 0x44c0f243ab81d6 0x23747108add0646) (w 0xaa44bf88550756 0x1ac428b80350002 0x44e075801f0a2a 0x92413582db147d))) (q (q (w 0x389465086131bae 0x144c28888fd0dae 0x1ac4089828b1bb2 0xaa6075801f0a2a) (w 0x34ec0bc819f0671 0x1b5c6a18ca10ab2 0x376415486b71202 0xd41f381130516)) (q (w 0x3ac00f85150d62 0x5e40cf82d88227 0xa2c6a182d71a76 0x19cc01a83e704a6) (w 0xaa635b89010cea 0x5e40cf81a105b1 0x203c0c38b7a85b3 0x11f46a188370536)))) (q (q (q (w 0x416c855913f6 0x215c49586d70552 0xf9c35b89611202 0x19d43398517006a) (w 0x3ac00f85150d62 0x20340c3821e8553 0x350c41a8a4b0536 0x19d42ac89fb08fa)) (q (w 0x1b5c28b885512fe 0x3f041b0895d11fa 0x1ac433982a912d2 0xd4075801f0a2a) (w 0x37ec1738576843f 0x2374710822b1c76 0x187c2f785d714de 0x11c41f88bdd0742))) (q (q (w 0x28643c787530f2e 0x1bdc37c873f1402 0x5d420184830dea 0x203403e80f3148a) (w 0x5e40cf81a1106a 0x1b5c1b08385043e 0x25fc42a89691f82 0x257447d88fd12b6)) (q (w 0x14cc3398ae10552 0x1ac430181130cde 0x7c01a85150a2e 0x2efc522411381d6) (w 0x25a47e0807d06c2 0x67c41a81a1101a 0x3ac339811302f2 0x3ac0898557006a))))) (q (q (q (q (w 0x3ac0898556843f 0x19cc1aa85568553 0x7c01a83e7043e 0x323210fc11301d6) (w 0x29f43288c0b0cea 0x1ab401a83e70cb6 0x19bc2f042d98d5e 0x87c20c814b05b2)) (q (w 0xeb2089c11301d6 0x1af440442d99242 0xb6401a42db901a 0x68400f83398a92) (w 0x30343f5435581d6 0x90c10f81130bd6 0x19bc075821f06aa 0x119c49541138552))) (q (q (w 0x87e4bf883710ae 0x90e49d86b71279 0xaa627e84f90e7d 0xd5640786b71019) (w 0x1bd42998a411e25 0x21544948bfd0cde 0x90c0cc81790d6e 0xd5403e86750226)) (q (w 0xd407581a1003e 0x87c33785328757 0xd5403e86750756 0x44c01a801f0486) (w 0x3ac0d08199033e 0x3cc339859e843f 0x19bc4938833091a 0x1bdc50c803507ce)))) (q (q (q (w 0x19bc42943ab97fa 0xeac33789388833 0x67c0bc81130832 0xe421d5c0eb0332) (w 0x17ac4e086af0cde 0xd41f382d90466 0x16f407581a10a92 0x19d41d54233843e)) (q (w 0x1d3423387a08723 0x24d21d5c86d10e2 0x1c5c5c3871113d2 0x106600086990df2) (w 0x1d4456b87f11231 0x154c16e847d01da 0x73420c84ed1612 0x1be450c871704ba))) (q (q (w 0x470c86990dee 0xb9c6e48a3f04ea 0x19cc71086750756 0x44c01a83e71a02) (w 0x6840cc819f02f2 0xe4430c821f01d6 0x152435e83ad0466 0x68419c423381d6)) (q (w 0x1e1408142dd81d6 0x87c01a83e70daa 0xaa2173c11301d6 0x7b609881ed080e) (w 0x1b0c0f682e712e1 0x203449d82dd0c06 0x8cc47d895b10aa 0x5e40898549006a)))))) (q (q (q (q (q (w 0x1a5c07581a10332 0x75a0f6c01f043e 0x7c16d828b14ee 0x22403e87f31006) (w 0x68410f81ed00ee 0xb6a0ebc0eb006a 0x474a81d705ae 0x75c01a808900fa)) (q (w 0x75c56041ed803e 0x237435b88de843f 0x16dc35b88548467 0x296a154c2430266) (w 0x3e840f242dd83ae 0x372a0f2c01f03ae 0x29045ce42e7946a 0x317c4f487150aae))) (q (q (w 0x218c7dd81330eee 0x21c471c874d05ce 0x44c07581e51c4e 0xb5c1298fa103da) (w 0x79601a81d705ba 0x9d43d081811d3d 0x3a1416b833305d6 0x79427d8871043e)) (q (w 0x75c7d0811301d6 0x20b400f411385ba 0xb5c1298fbb03db 0x3ac0f284fb1c72) (w 0x87e0eb8fa105ba 0x218c10f81130eed 0x3e8407581e509f6 0x7b2089c2dd03ae)))) (q (q (q (w 0x79427d811305ce 0x75c0758fa105ba 0x215435e88508227 0x79663f82d883af) (w 0x7b646c86bd11b9 0x152408981e5003d 0x7e334803501d6 0xd67c189d9104d)) (q (w 0x5ca075cb090789 0x9ba089c4d316ae 0x66c02241e59cd2 0x288a022c1230242) (w 0x60c3ec41238322 0x88c062421f904a 0x25143e8873085b3 0xb764ea892d120e))) (q (q (w 0x245a175c4f50e71 0x2cda19cc90509e6 0xd842354391850e 0x9ce50182728757) (w 0x13aa1d6c097153d 0x23d2203c4e71976 0x1e4a20cc7231b6e 0x38c2211ca650e06)) (q (w 0xb8470d44518586 0x122a233c4930936 0x147467b4483877e 0x124622a86588917) (w 0x22ea269c01f1161 0x356c45d44f98756 0x225446144fb88d6 0x153a27ec8bf1176))))) (q (q (q (q (w 0x30146a445338dd6 0x167e0948a788aef 0x30822dbc01f1165 0x13543b9828f0dfa) (w 0x178649c88530266 0x202c1d085d311e1 0x9fc451828f0bc2 0x13b412282750052)) (q (w 0x2e2429585151272 0x2302014c24d1ab2 0x7142a045e1803e 0x3564122802911b6) (w 0x1a2c3554029849a 0x290c23845f7849a 0xd6c2db842501c6 0x38e5f388af1746))) (q (q (w 0x1fbc4238e9f109d 0xcc40bc8e8101c6 0x42fb8b7f1b3a 0x7c3db828f04fe) (w 0x14ac276824504ea 0x145412680290a4e 0x240c41f40e39712 0x356412289028b6f)) (q (w 0x1ec08945f7849a 0x440d81870262 0xa3c13f8d9d0fee 0x16dc21285f709da) (w 0x2e24295824d1ab2 0x233a2dbc669048a 0x38c33485b71206 0x9346ac82450052)))) (q (q (q (w 0x199c7748b890a2a 0x19b432f86aa8053 0x2e24291824d038a 0x244c18840e38052) (w 0x296c16d4523862a 0x35447e745b79662 0x22bc5fa87f48bef 0x12c22fcc9dd0db2)) (q (w 0x3d1c45946018432 0x19667a083148c0b 0x109453c8c5b0f75 0x1aa600f883c8d33) (w 0x160a361cc471671 0xd042eb46e9938e 0x309a375c22b068a 0x1c461898315055a))) (q (q (w 0xf361e683d50b81 0x373403dc07b1899 0xf5403d884887ab 0x1ee4ea809f11ea) (w 0x154a1eacd5d1179 0x247c1ac43198632 0x26bc184471f99a2 0x169e3cc85a68e63)) (q (w 0x1db21f8c75507e1 0xfc36b473993d6 0x17ac6328102807f 0x1cf62cb8be08207) (w 0x1d46212813d09ad 0x16e22bac57507f5 0x388c48e4753968a 0x15cc2b6892f12ae))))))) (q (q (q (q (q (q (w 0x24ec72588348ed3 0x1e2a3b9c92912f6 0x3abc5a9477789e6 0x1404a84d88f0b) (w 0x136620e8ad2812b 0x28e2303c6070f15 0x28f411847939106 0xedc2f685ef0c26)) (q (w 0xa2457542319d6a 0x79454d8ae08bdf 0x8ac3fe828b1bee 0x1e6669a8a0a83cb) (w 0x170a2bbc1970aed 0x26aa3ddc1a70356 0x39a441047d99d42 0x83c3e047eb8456))) (q (q (w 0x1fc624386e68fdf 0x2c1a3f9c17d0749 0x3b5461347fd8d6e 0x201e13d87c09007) (w 0x155a405c99914b9 0x67c406c9fb0dae 0x26ac2778b909043 0x350a413c4010892)) (q (w 0x67477d855904b2 0x297405f84d6833b 0x9664ee8771026e 0x2bbc13a820f12a5) (w 0xe845b1482f9a3e 0x20de04b837a9067 0x35a46598ab31ac9 0xff241cc01f0456)))) (q (q (q (w 0x2dda2c7c2710b1e 0x1dc0b948478456 0x240a427c3fb1093 0x5da428c221003e) (w 0x11220bbc42701ea 0x64421644278f72 0xde404b83fe885b 0x28644f14449877a)) (q (w 0x224c30a47b98dee 0x215622b86ac90a7 0x261a42bc60d1415 0x1a9439948638302) (w 0x107427286c509da 0x4a4096812b0042 0xb8c0b881750dfe 0x5ec3ea86fd0ece))) (q (q (w 0x1ad44ee8b73141a 0x22dc459883d0a8a 0x7c23e885d1156 0x21c633585e090db) (w 0xb3a439c32314f5 0x7c40c487b8c7e 0x220e3df8ce090ff 0x2a12445c1311049)) (q (w 0x28c235cc6b90646 0x302278c4ef09e2 0x224e40e82f905d2 0x7c06b82d11c15) (w 0xcbc51a8b1b13da 0x274a44acd2f061a 0x1bdc4cd8a550dba 0x17f41a78a4c8dbb))))) (q (q (q (q (w 0xd6c726846e913b 0x1b7444e86af073e 0x18f469785bb05be 0xb4417c82070c9e) (w 0x22c472988951ac2 0xcbc51a8b1b13da 0x5e40b786f71432 0x3a0403b81290666)) (q (w 0x2954088416f803e 0x1dc199816f0342 0x2c6c4f688950252 0x7c740832f146a) (w 0x20d435e811082df 0x4a444a816f1062 0xcbc51a8b1b13da 0x1dc336801f1d02))) (q (q (w 0x5be00f862e8223 0x76c52283611175 0x27b46c287f502de 0x19b44588819146a) (w 0x7c197833302f2 0x136c7848031115e 0x444189896d13d6 0x34bc114807704ce)) (q (w 0x44600f8a351636 0xc34173865101ad 0x5be51a8aa503f6 0x34bc0b7811104e1) (w 0x22ba088c32f1636 0x4420b7c7f500fa 0xcbc34b8b1b1466 0x76e00f88ac8223)))) (q (q (q (w 0x19446b141118222 0xa0c13f82e71536 0x164a088c1110516 0x1bac115827304ca) (w 0x2e3439741fb95c2 0x8ac188889700b6 0x196428a8aea840f 0x17240fd82070362)) (q (w 0xc445ed86eb1072 0x358444b822b02b2 0xa2408886ab0d5a 0xa2c14182e71aca) (w 0x7ee14585ee8363 0x22c42468be71229 0x20a403e854c840f 0x178452e82db1096))) (q (q (w 0x21fc7408e1f040e 0x4440fd819f113a 0x5e4144801f1162 0x196c423828b1aca) (w 0xb3418981290cae 0x1f614182e70362 0x1f451a8c2b1791 0x6c45bb826304c2)) (q (w 0x1f6145828305ce 0x2fb45a580151471 0x26aa0d8c6ad146a 0x7ee47e88eb0d7e) (w 0x1afc5a98a1b0ee5 0x37e452e8e131b22 0x17844588e811d82 0x6c46c881fb02f2)))))) (q (q (q (q (q (w 0x4a435684ed02b2 0x224c7618ab505a2 0x28cc43f833302f2 0x2d6c11587950d2e) (w 0x1f4197801f109a 0x1f442686770222 0x240a03ec111003e 0x7c088807d0442)) (q (w 0x22fc36088b480fb 0x6c634589f08223 0xcbc0e282491a66 0x7ee00f8903048a) (w 0x81e49b88070ffd 0x27c4122864d1b75 0x1af44614245803e 0x193452e8265917e))) (q (q (w 0x198c4ed42679d02 0xc54094801f04ce 0x207a133c1fb048a 0x7c19883331796) (w 0x1a4c6dd4593838a 0x6fc00f86af1d9a 0x164c0bc82668b77 0x99c68d843084cf)) (q (w 0x164c0d085bb02b2 0x1f412283150622 0x4475d424583f6 0x14ac28a8bdb02a2) (w 0x67c3888a09184e 0x30dc0fd81c5146a 0x1edc5468cac82a3 0x54600f8151048a)))) (q (q (q (w 0x91645a88691185 0x91445a81850fe9 0x93427686ab0c7a 0x2cc450482df05ee) (w 0x54445883310666 0x2d3c0b94245803e 0x1f3c218c6fd04cf 0x22d435f84870d06)) (q (w 0x5e40a8807d1162 0x7c16f82450336 0x13b443488b48b93 0x4a418a82490d5e) (w 0x5e40a888b10b92 0x172600f82df048a 0x22d42d884310f05 0x13b452a83150252))) (q (q (w 0x18f435685e913e2 0x7c0a888b10b92 0x9140cd817900fa 0x7c17b88c305ee) (w 0x93431686aa848b 0x7ec1228a37065e 0x10c64d588b4848b 0x35642768d9114aa)) (q (w 0x32b4147824d0b76 0x54403e801f065e 0x7ec122859302f2 0x71433182f882a3) (w 0x7ec1228151037e 0x44434c4151803e 0x17840d18521040e 0x5e400f800109da))))) (q (q (q (q (w 0xe7c26f820683f7 0x27041d081fb0a2a 0x17843db88b10b9e 0x4740878109da) (w 0x814353863d00fa 0x35d414a820f0406 0x309c0bc815105ce 0x28d4331801f1966)) (q (w 0x3415c41fb8cae 0x32cc0fd8e17046a 0x54403e801f0cae 0x2cf457541fb8cc6) (w 0xa5434a80990aa2 0x309c1178007002a 0xae46ba8201040a 0x198c51a82e71966))) (q (q (w 0x7ec6b0801f00fa 0x217a101c7b702a2 0xfec3f4837d0072 0x1734117830d080e) (w 0x2acc2eb41018202 0x2b433281e30202 0x1a4c0d081950152 0xb24155832f0662)) (q (w 0x1e0433182030382 0x3584355807d003e 0x2a63db815103f6 0x2b622e80c901cd) (w 0x68a073c2f105a9 0x81414a86950aa2 0x39c1738d750402 0xc444018159015a)))) (q (q (q (w 0x28d40fd80a90626 0x12246af40a982a2 0x1f0440040ad85da 0x1fb4408880881cf) (w 0x154a080c2070f82 0x1ab408080e70d12 0x28d46138179041e 0x7c0008cb11966)) (q (w 0x17347408c890f6e 0x1abc03e88b11c2e 0x7c65986ad0caa 0x35d414a82750cc6) (w 0x5440548cb105ce 0x59c72081a281cf 0x32c11a85f100e6 0x30941868015001a))) (q (q (w 0x309c6ba829501ce 0x1abc65882e71966 0x7c33180a90d5a 0x1ce0a8807d146a) (w 0x7c6598b5b0ad1 0x39e00f88148153 0x19fc305863d1989 0x1bdc37c899b0f5e)) (q (w 0x5d42cc86bd04f6 0x230c3fa88bf1176 0x47408d85169e 0x1f445880e702f2) (w 0x1ab2073c01f00e6 0x20bc70b83c90c5a 0xfd433b85ff0c52 0x29141ad8361115e))))))))) (q (q (q (q (q (q (q (q (w 0x36145a788191176 0x39c03981511162 0x3a0403e800102f2 0x1e7c40f4101803e) (w 0x7c07381010662 0x19da073c07300fa 0x207c16882c901ae 0x39c0d081018662)) (q (w 0x402073c073003e 0x254a080c073003e 0x13b421841598112 0x194415680d682cf) (w 0x18b40b386ac83c7 0x4040bc8d910cee 0x7c03980e714aa 0x7ee316867682cf))) (q (q (w 0x5e474081671015 0x1cc0738a550202 0x39c45a4167803e 0x1e7c1734203803e) (w 0xa6c637832f0412 0x9141a581a2848b 0x206426688b302a2 0x39c080816714ae)) (q (w 0x1cc101807d1162 0x3ac70b40e7803e 0x22fc27684691cde 0x1bcc3bc841b0a9e) (w 0x1fd40c68b4f02ea 0x39c0a8807d146a 0x1afc40c88b11b0a 0x406039801f1186)))) (q (q (q (w 0x385c06082cd1ac1 0x2eac3dc817082cf 0xef40218cf10252 0x2044459866b02ce) (w 0x39c40c88b11b0a 0x22fc03988c30d7e 0x5444578101048a 0x20640c1801f00fa)) (q (w 0x1d943e54101803e 0x22b40bc885b103e 0x1fbc054418d803e 0x1fd444488bf04f6) (w 0x19455941a3803e 0xd6c45983f51692 0xb9c5a78a450a9a 0x1f40d187651cde))) (q (q (w 0x22b44588d8502a2 0x63433585e11032 0x22bc08088b501ce 0x22ca0c6c073003e) (w 0x13b428a8ab50b3e 0x6845ac8331103e 0x19ac44685e1031a 0x1cc4588101116a)) (q (w 0x1f2a080c01f01ce 0x636198881f0f3e 0x40600f8e810201 0x19c02a8213036d) (w 0x1d8c15d873f025a 0x39bc2f082e70842 0x66435488bf0cd6 0x102c45a8403081a))))) (q (q (q (q (w 0xd8c376803b07d2 0x310c37a86f706ba 0x5e47408987148a 0x22ac42e80e702a2) (w 0x230c4588d85116e 0x222403f881900e6 0x634080807d003e 0x1cc03e801f0fea)) (q (w 0x22d47c181588077 0x22cc1a585151d02 0x83c35e84ed14f2 0x22fc2f081290d5a) (w 0x78c55a82d11a7a 0xccc40f8ac104ea 0x1cc46188b10662 0x1f400f88890202))) (q (q (w 0x39bc17340558076 0x22fc14d832f0f3e 0x1540d088b50812 0x1f400f81010076) (w 0x2aca01dc0e702a2 0x2f8c29840558b9a 0x1aac3f083d9059a 0x24ea02ac0550d5e)) (q (w 0x11c42128825091a 0x1b640b9406788de 0x39e12e871900e7 0x1562f580550b9d) (w 0x37e41fc8ced01cd 0xa740f0800b1e82 0x7341b481f905ce 0x7c000869712b2)))) (q (q (q (w 0x66c0bc832f04ea 0x1f40a889f90662 0x37e2073c1290076 0x165419f8f4106ea) (w 0x192424880448203 0x165419f8101143e 0x2c241658be50c1a 0x19dc02a8e17061a)) (q (w 0x1edc14b82e703c6 0x1a5c4ac8a35003e 0xcc4073819f065e 0xec03e815113f2) (w 0x26541fd837e80ab 0x59c65985950b9a 0xff457541018cee 0x35820accae50132))) (q (q (w 0x29840ac8e1703f6 0x2baa080c1010cd6 0x3242e6864907fe 0x2b9404c81b917b6) (w 0x4041a4834f0bfa 0x17344ce40c9943e 0x150403089951c3a 0xa741028f6f0192)) (q (w 0x138435386948193 0x387421f8ca70b9a 0x198c2a0834d0b5a 0xa741028f6f146a) (w 0xcbc03e83310336 0x4060a8803b13f2 0x289457f8b150d59 0x28d400f867706ea)))))) (q (q (q (q (q (w 0x13820acc00b000e 0x56406b862b0d4e 0x8147b7830d0b9a 0x2c7a08101053a) (w 0x39c0648005000e 0x2564197819f0336 0xcc402a801f0d2e 0xec03e815113f2)) (q (w 0x18b468d86ac81af 0x35c1888cb30bae 0x3dbc34b8959003e 0x66c197807d00aa) (w 0xec0a889f90662 0x3584316816681af 0x3d0408080d71c2e 0x32400280070016))) (q (q (w 0xcbc34b8959003e 0xcc4073819b033e 0xec03e815113f2 0x18b4612405580aa) (w 0x1fa41ac40c981aa 0x173c4e084dd07b2 0x1aac22d80c91c2e 0x28d400f80550d5e)) (q (w 0xcc40cf869712b2 0xec03e815113f2 0x34cc4f98f6e80ab 0x27e4198819b065e) (w 0x35e01d807d02a2 0x35c2f585cb0151 0x15ac3c08ae10b12 0xcc40cd80550c52)))) (q (q (q (w 0xec03e815113f2 0x2a600f883a80ab 0x1fa408284550089 0x387403280050a62) (w 0xb2c3558d0b0bea 0x3ac0f182cd0556 0xc4c054829701f6 0x67c0cd8055062a)) (q (w 0x25644fc832f0662 0x28d403e81510076 0x1f3201dc697003e 0x1fd445e88a90432) (w 0x319a022c001107a 0x318c3db8f6d0d82 0x7c45e40558002 0x39e333803a81af))) (q (q (w 0x15446886bb1f89 0x15606b821904a6 0x14ac5c3817b107d 0x1fdc03f84ed0a2a) (w 0x149c5b7881b1582 0x1d942ac88cb0aae 0x86446988c903da 0x23244698aad01ae)) (q (w 0xb9a075c0d70432 0x2d6c156820101c6 0xec18883310666 0x38e107801f01d6) (w 0x3ae48086b711f9 0x4060e481c31059 0x20b414b86170669 0x5463588a5b1ace))))) (q (q (q (q (w 0x38c0a886910661 0x245a071c557041e 0x38c2ac40ff81fe 0x7c4b388c481c7) (w 0x7c0718d9e82a3 0x39d435d888681c7 0x296c3db876b1daa 0x34f410082e682b3)) (q (w 0x56452983310666 0x31f4659415994b6 0x275452a8bdf0666 0x7c071805502b2) (w 0x39c52a4055841e 0x39c0a840e393aa 0x63600f826482b3 0x276c18880c90629))) (q (q (w 0x38c0cf81590d62 0x367c02a820f003e 0x67c43f40c9803e 0x7c029888c81c7) (w 0x295c35d8c2882b3 0x7c0ac81a3916a 0x231202ac0550192 0x32600f88b50d76)) (q (w 0x22320acc01f0345 0x6de3db81a3803e 0x368a0dcc57b1e85 0x230a0f0c01f0592) (w 0x14c0f1c8c50d6e 0x78419881f9803e 0x5440acc159036e 0xbc47168f6e83c3)))) (q (q (q (w 0x7ee00f8c7d056e 0x6840eb87cd05b5 0x1f32101c1790332 0x16dc0eb820582fa) (w 0x3540658c391546 0xcc415a82c90402 0x7c0fd81ed0406 0x56413a805504a6)) (q (w 0x199c0c641d783c2 0x7840ac81d70076 0x30940068e1c83af 0x7c00d8bdf1966) (w 0x2f7c15b401b98fa 0x75c52a8c7d0036 0x7840ac8253003e 0xadc40e8f208037))) (q (q (w 0x3a8a0acc2c9003e 0xcbc1648a35153a 0x198c52a41d78036 0x78407382b683c3) (w 0xb2400f81d714aa 0x5620ebc01b065e 0xb2400f82b701ce 0x786331818c82b3)) (q (w 0x18640f08b5d1c15 0xb240eb819f02b2 0x94c00f8333065e 0x7c0f141598036) (w 0x75c029815083af 0x78e1ad8eee83c3 0x6c19981e10191 0x7e4199401b82b2))))))) (q (q (q (q (q (q (w 0x3b546d141598192 0x7c064815903f2 0x7b61fa88ae83c3 0x7ee4b986b712e1) (w 0x6c101c2531c2d 0x155a109c1590522 0x22c2122c7530ebe 0x912126c5e10cda)) (q (w 0x56406481f9052e 0xaa429e424583c2 0x13b436b85250486 0x1c54520855701d6) (w 0x9d40fc807f04b6 0xd54148810100aa 0x8cc0fd81590536 0x91465081e10426))) (q (q (w 0x2c9455b407f8192 0x155c1ac86d7021e 0x328403f80ff17de 0x3ac080882d048a) (w 0xa5c14881f903c2 0x1fe0db80c902b2 0xea07fcd011c2d 0x7c52b410f8cda)) (q (w 0xcbc0cf82f882b3 0x7e600f8333036f 0x1120fdc5151429 0x1fd413d89ef1332) (w 0x154129801f117e 0x39d200dc07f0036 0x22fa022c7450d82 0x15612d87f504f6)))) (q (q (q (w 0xa720f1c1e30b0d 0x6a014c2010052 0x2d3c3fa815302fa 0xcc200dc253003e) (w 0x20f40cc83330052 0x44476e82530036 0x7c45c88ad00fe 0x70c0e38c388037)) (q (w 0x1fc0c640298392 0x6e03f81510036 0x23b41a288030bad 0x2ab403fc01b0682) (w 0xb9c6f8420182a2 0x7240e181c70af2 0x19943318ae10402 0x70e00d825302a2))) (q (q (w 0x242c2ac868d14a1 0x1fe03f801b0386 0x94c570898b0ec1 0x70e00f87f50036) (w 0xa8c06d842b018d 0xc1a063c12f01de 0x22ca06dc31b0542 0x15f463d81c3018e)) (q (w 0x85c10888b71156 0x9ec12e88a9040a 0x7c1298b4f0fea 0x199445d40c78bc2) (w 0x198c2f080db018e 0x1bdc37c8a010e2e 0x22a4308812f0dea 0x54441e8b4f01ce))))) (q (q (q (q (w 0x5e4129801f117e 0x1fc02981990342 0xb24197405390fe 0x31e02981d680ff) (w 0x14c00d8d1f0319 0x16ac63582b08387 0x281c0dc89f310ca 0x27041b585150a56)) (q (w 0x17ac2348d0b0536 0x7240e2805304a6 0x6e606381c30036 0x6e40e1c0530319) (w 0x1af447988f68373 0x3ae2de88fd01d6 0x3eea0ebc6710075 0x6c1298e3905ce))) (q (q (w 0x8041488d1e8403 0x8160dc801b0386 0x814358839d1059 0x14e029801b0372) (w 0x14c0638f7d0385 0x2ea435840538036 0x6c07580530052 0x27ec0ee8a4e8053)) (q (w 0x14c0cf825303ae 0x14a063c01b01d6 0xa45b2882d1d9e 0x6e60148bf1018e) (w 0x40675d81c70201 0x6c07581b90bda 0x31e063802900a6 0x296c0808ecf0401)))) (q (q (q (w 0x67c4fd85b9188e 0x2edc063801b01d6 0x14c6ce80530052 0xa617880448037) (w 0x14e00d87b70191 0x442014c2f50051 0x6c02980c7803e 0x373a00dc01b02b2)) (q (w 0x6c000801f1cfa 0xcc01b847a80a7 0x4145801f03ce 0x43c77b40378036) (w 0xcbc0ac86ad05a2 0x7e443c818c8193 0x56400d8001065e 0x3261978ed10192))) (q (q (w 0x1847a0894f0c1d 0x2ad469e85b9006e 0x82403e86710f26 0xde164801b0002) (w 0xdc6ee858d00a5 0x18543098209035a 0x6640d08dd91a3e 0xcbc00f819f151a)) (q (w 0x6c00083330aa2 0x6340ac80c90a2a 0xdc145818c806f 0x18c201bc01b0002) (w 0x9fc724801f17be 0x6c00080370f6e 0x18c40d8868e80a7 0x7c029832f05e2)))))) (q (q (q (q (q (w 0xdc00d80011c92 0x72c1958aac80a7 0x392417889ed0052 0x6c00080370f6e) (w 0x39243184029946a 0x7c01b801b0002 0x22cc35988a880c3 0x199c458803b1d02)) (q (w 0x178419881791b3a 0x13b400f80370cc6 0x1edc063407d8d5a 0x18432b807d006e) (w 0x371a030c029006e 0x1fec03ecc7504c6 0x1e0400d80010512 0x251c03e8cee818f))) (q (q (w 0x195c5a58781018e 0x6c000832f0512 0x14c01b87b70052 0x10fc2b2407d80c2) (w 0x4c33381990a2a 0xd3403e804505ce 0xa4198866300c2 0x401b87b71c92)) (q (w 0x1c2014ca350036 0x1abc0ae80a307b2 0x9bc128822d0ba6 0x288c13f82230be6) (w 0x6c00080530052 0xa63d28bc28037 0xde55883db07e9 0x542022c2df147d)))) (q (q (q (w 0x7840d140538036 0x2bc00dc0530036 0x272456c875a80a7 0x30c2030c31517b6) (w 0x151454289df0faa 0x2245fc40718036 0x5e4511407d8036 0x28e1468b688113)) (q (w 0x5da057c2891951 0x146c7d940c7826e 0x7c6d740c9877e 0x40633785e081d7) (w 0x1782087c6530bc1 0x18ec2f041118ca2 0x56630c865e82a3 0x15aa0aec9eb0bc1))) (q (q (w 0x18cc2f041778c32 0x68e30c82b8831b 0x1a0a0d8c01b0a9d 0x6c33f41b98036) (w 0x71e00d86808387 0x10fa0e5c4350bc1 0x10ec2f041dd8c32 0x7e631b85e083c3)) (q (w 0x1a7a100c01b0c15 0x6c35042058036 0x84e30c86768423 0x2b8210bc01b13f9) (w 0x186458242238c32 0x8ce00d89aa845b 0x1512121c01b0fa5 0x6c3ee42458036))))) (q (q (q (q (w 0x99600d85a484a3 0x1f8a13dc01b0d69 0x6c516428f8036 0xa7600d89dc8523) (w 0x28ba154c01b0fc9 0x6c52e42ad8036 0xad600d8a628563 0x322215bc6191945)) (q (w 0x34542f042b98c32 0xb5630c8c8a8593 0x12ba16dc01b1985 0x186422042e78c32) (w 0xbe600d8a6a85db 0x178218dc01b1371 0x18646a742b38566 0xcce00d8a6c8657))) (q (q (w 0x34ca19fc6190cb9 0x186406043418c32 0xd1600d8a848183 0xc121a4c01b0b7d) (w 0x3b342f043058036 0xd3600d8a8a8697 0x2a621aac01b152d 0x6c2f3435d8036)) (q (w 0xda600d8cf886c7 0x12c21b5c01b154d 0x6c29c437d8036 0xe7600d84cc86ff) (w 0xb121cfc6191965 0x18642a342c58036 0xf6600d8ac48793 0x34021f4c6390bc1)))) (q (q (q (w 0x186469c44038c32 0x10c600d89ba8857 0x10a21ac01b1665 0x18642d640438036) (w 0x10fe2a585e08877 0x277a220c96d0bc1 0x6c53c445b8036 0x19630c806488e3)) (q (w 0x2d6a246c61917ed 0x186461244af8c32 0x133600d8ab88963 0x13da26fc01b1859) (w 0x6c2b844f78036 0x14c600d88408a4f 0x1e6a175c01b05d5 0x186467345398c32))) (q (q (w 0x151600d85b08a83 0xe0a2a3c01b1869 0x6c5b943838c32 0x153600d89a88a97) (w 0x17a2a7c01b1759 0x13142f0405f8c32 0x159600d886a898b 0x3f22b4c6191205)) (q (w 0x186420340fd8c32 0x15ae00d85f8880f 0x31da2b8c01b11fd 0x6c62c45798036) (w 0x87e00d821e8af7 0x3e9a299c01b0a65 0x3d2c2f045878036 0x163654d85e08b13)))))))) (q (q (q (q (q (q (w 0x1cc22c9c01b0c01 0x18643b445958036 0x169600d88268b3f 0x7a22d6c7390bc1) (w 0x6c3ec41e98c32 0x96600d82588b63 0x21b22dbc61910a1 0x18643ca401b8036)) (q (w 0x59e30c81668b77 0x3bea07fc61901fd 0x1d7445f403f807e 0x17267c4894c8b7f) (w 0xace15989c30629 0x172e27f8b9b0539 0x13fc19183490611 0x7246da41338266))) (q (q (w 0xaa42af8ea88393 0xd26486890f0613 0x37122e9c6731165 0x13b411945e18b32) (w 0x17a677e8bfa8bcf 0xbb623d82ed1591 0x8ca2f5c1890465 0x24c445a85ef82fe)) (q (w 0x22e44618873118a 0x20f423e84ed115a 0x17ac45a45f39152 0x17ae25684a51032) (w 0x20f423e84ed0be6 0x11f427685ea8be7 0x11f42f345eb907a 0x22b445c8931116a)))) (q (q (q (w 0x206468987f48beb 0x17d40bc81890316 0x22e434b8931116a 0x6243d445f9915a) (w 0x22d42a883308bfb 0x70c0fb86df0bfa 0xb7c16183270f8a 0x390c5068a7b048a)) (q (w 0x17ac46185f9118a 0x11f4276885d116e 0x19c445d4551907a 0x211c10788bd0612) (w 0x1abc11685d916ee 0x1cfc22845eb8d5a 0x21ec2d0850d0a16 0x22fa285c1f70af2))) (q (q (w 0x22dc45e850b159e 0x165c46288ab10ba 0x157455486228a17 0x142c1158a3f0fd6) (w 0x1f143ea8a950386 0x2834122828f05be 0x11f42f588c51c86 0x142e4618551107a)) (q (w 0x3144261870f10bd 0x102427a88af1166 0x154441e847d0466 0xd445c88ad0952) (w 0x142c25288b5095a 0x1ea43eb88c48a1b 0x20f423e850d117e 0x22e445684a90aa2))))) (q (q (q (q (w 0x129445a84ad006a 0x11f4119450b8a16 0xddc5d583fc8a1b 0x102420d88af0fea) (w 0x15e65ac87f486ef 0xeec42f4187830e 0x2d3c29388b30e1e 0x1b540b343bb96b2)) (q (w 0xa0b3c791186e 0x1fcc311812d0256 0x70c2cb86c307aa 0x1f1436c8a95117e) (w 0xa7414789bd05c2 0x23147218a0d048a 0xeec3fa801902ce 0x127443f818716b2))) (q (q (w 0x217459c84a70946 0x11f445688b91156 0x42a882fb107a 0x22ec33388c30a16) (w 0x2b043fa40038ce2 0x26f40bc818b117e 0x20f423e8e430ffa 0x17ec70b412b9186)) (q (w 0x2bc42df41678be2 0x7141978e1704ea 0xb342ec82d102ce 0x1ab4357863d045a) (w 0x22b445c812b118a 0xc45a88c308fa 0x142c33386711176 0x17cc0c340038aa2)))) (q (q (q (w 0x129c43f8003107a 0x59e00185f28257 0x83c29842d18aae 0xedc44c88bd07aa) (w 0xff41fd83790742 0x184403b8b4f148e 0x2d641688a8f115e 0xa7436c812b02ce)) (q (w 0x20f445688b91672 0x131a095c0031152 0x21f466442d1869e 0x86c10a86431732) (w 0xf54184873b0b82 0x2a543c7885d1176 0x1d641548b0f051e 0x22dc518874b068e))) (q (q (w 0x19c4170c5bd1156 0x1f9a1dbc38508c2 0xedc45e8af11692 0x22cc45688b90726) (w 0xedc42a8358876f 0x140c35785d905a2 0x231427684f50a0e 0x22e446185fd0466)) (q (w 0xc454847d115a 0x4ac45a8189020e 0x107467043b7907a 0x2714270848b07aa) (w 0x22bc1a383b50f7a 0x22cc45f8409082a 0x13b427a85030f6e 0x17f41198a95118a)))))) (q (q (q (q (w 0x11f445588b7051e 0x20f409588b50312 0xedc25483cb0cf2 0x21ca0c4c8b9115a) (w 0x5fc0d843b78a12 0xddc20a82e08363 0x17c41ed88bd1442 0x1cb445f86af0bb2)) (q (w 0x6c427a85031166 0x1de41db88c502ce 0x12b41e588c3048a 0x22d40c488190942) (w 0x118400188a90256 0x20f423e88ad1172 0x4ae74082b08007 0x7140ac8ca7025e))) (q (q (w 0x1c7c35684571e92 0x180c20488af0a82 0x22cc27688ad1172 0xec454883d09ea) (w 0xa2c42941598006 0x17046cf83d50002 0x22f41d08dd10b8a 0x2d0c15c41678bb2)) (q (w 0xec1548b0f02ce 0x1edc67e86af0006 0x15240018159117e 0x20f427a88b309da) (w 0x22ec74084de82b3 0x20f40bf815882cf 0x20f423e85ee82b3 0x147415c415982b2)))) (q (q (q (w 0x1fd20c4c3530772 0x10340f641b1975e 0x1b5435788bf07b6 0x2dbc5d78a070fea) (w 0xd6c45688b9096e 0x11f414e87670866 0x56445a88b31162 0x1d9c1f58e810006)) (q (w 0x22cc458847d053a 0x12e474041ed8006 0x1454611855685c3 0xc0ac88b503da) (w 0xec57388a886ef 0x2dbc40c829d0db2 0x22b445c86af0876 0x22d40f68515107a))) (w 0x5661bb800302b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,977399328854474867),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,4401669159068066013628762486415382),(15,183),(20,596758736424455115553405264077),(23,1035927981531652239),(25,96768768532615),(26,123155772538913),(27,9298226494918054428844),(29,16980295867),(31,8412728727937257513105),(33,542278793642921171429886263318),(34,16174669881),(35,109962371203209),(41,287),(42,91282754637794183448182798),(43,66498447125093785481150608),(44,71636492556932600411832456),(47,9335038907277064642675),(48,9150517408498885935224),(49,981896331747737756),(50,70730241085226080816947315),(51,846825948315481241548315213846),(52,16616688715103144019930474951534026758),(56,37783175028475312430604314),(57,235847391854606),(58,61661120461090940959932552),(61,76171182081769100989030417),(62,43433863675930),(63,12148170928),(68,11745468449),(74,8486434621845811880075),(80,614088989948012807706387939480),(81,1121528813869981841),(84,16107962512),(86,594278926598772041047759069271),(87,1121492525221355665),(96,76473708756678420748140659),(98,8486322025807343861928),(99,104584702257691367991533587),(100,564566854351322172346376364171),(104,12550594707),(107,1917034),(109,11585073224685896048666),(112,8117409665079062012051),(113,15100813336),(115,16980582587),(117,13824811023),(124,14462634676551925514246),(125,1085492866602901675),(126,41875550224955183330764771581166501936),(127,76473450475213952392740979),(128,1499250),(129,76473450479738995382894798),(133,120409074057373),(134,61149599567608196705159238151102537776),(135,134704470073458),(136,139104664068210),(137,3394610782210772647950),(145,96218878550169),(149,963870386016223258),(153,940939013525403961419945697309),(168,1099002567986659442),(172,1139530014951440499),(174,7158178972145177116786),(179,69521130654043426205130831),(181,856757874586225719177231654945),(183,113261912653839),(184,157232310468630),(185,157232310468622),(186,157232310435854),(187,15705333875),(195,8302025725145092694041),(196,9335110967620351402099),(198,15235440754),(201,1026944423119003801),(206,72846193360502747963793553),(209,819754100241612915),(212,203417369329699),(214,8412526042313250930856),(215,873792345753075846),(216,76472970819339487857025040),(217,124804368777350),(219,74961702670694278170476705),(220,1693419988130136120),(221,76171182131329593450250374),(222,873797843311214726),(225,1693419988130267224),(227,1693419988130267192),(228,9335137989766931824821),(229,120410819158130),(233,1324083581899038726),(234,1324114368828596230),(235,16980435131),(237,195),(238,963886882650996851),(240,120410684416114),(241,108206498447123605403295782),(242,76170997641389552667320462),(243,1035927981128999046),(244,950359589014364275),(247,11142090152090762821673),(252,14161436786),(253,139103322202307),(254,124807925784691),(256,1657386792527921200),(257,1053945129088679983),(258,1711436585663037500),(259,594277110627219172277757411350),(264,1711436585662906428),(265,1117019165787865203),(267,2147663886),(270,163425616307353245215308726278),(271,74961665939320318871699546),(273,15436898419),(274,102815948316811),(278,1117027412326383731),(280,8892389103253648261258),(281,53332488683552),(282,1053937981860438154),(283,1053944578930204810),(287,1414190210337841178),(288,34714767393885933500583382057903757640672481845282),(289,3357699279667998572614),(290,413),(293,76171514199766512648683714),(294,12214747222),(295,130302598029450),(296,66528238829624),(300,50032745381907),(306,931039717331005828323848421448),(307,10552357360961220509722),(313,62569069307998211073687698),(317,432),(327,420),(328,416),(329,9187564032778806075537),(332,132506654679185),(334,428),(338,1378133375302656018),(339,1378164161628233746),(340,424),(342,32438948806682),(343,136905372328105),(344,2147696662),(345,7158178969947227603058),(346,940939013525403965817992208413),(347,579422437386274564424498511987),(348,8117553798412569755763),(354,20605488388512722794080815482061471776),(356,986399381619105906),(359,563013732679901244),(360,1117015867454496920),(362,8670983144970533838963),(363,16174546990),(364,71032878224385271357874344),(365,4243215057748501389391),(366,623994323983093688972834766890),(368,9187491977934889467927),(371,616563056637858651560983674995),(372,132506654728361),(373,247617327665806401165731299357),(374,8154433776309922652310),(380,414381198463688733),(386,481918149437308975),(388,517973337956999210),(391,131955221250192),(396,9335110970919289020610),(397,517972787932479526),(405,6899915549564329934963),(409,63779392733266),(412,9298140911124588765262),(415,1139547061341233267),(416,1139547061005746291),(417,579425459663930110096941596806),(418,32989308665882),(419,14794739153262386675778),(420,70730646877534465519370282),(421,139104932823154),(422,517972787932512298),(426,26391433527334),(427,544997684231733304),(430,3579082731498989117472),(433,63140865388219903370051416335550316610),(435,31133086873890274567987214),(436,43433863675926),(437,53332421484570),(440,76472970819353233967382722),(442,8560329705973458714759),(445,127007485706375),(446,32989308600346),(447,7140032177226189398194071995605024),(448,1035941177416278150),(449,72544293987523164351414387),(456,8892357563211104788655),(461,4624936620792319960538468557439124),(462,53332421566489),(463,842273197957398643),(465,2028466290842674116885172300431366),(466,1288055334098911249),(468,856725237389638863760793460762),(469,12618036865563303231567),(470,118211392954503),(472,12175256455500821782538),(473,12175328513094859710474),(480,6826088033725415800972),(482,1026919683100868776),(483,8634062630277010899082),(484,76171182108771461058199608),(486,199018786078797),(490,1053968768856645731),(491,262466865149147846887761592326),(492,981870484633419790),(500,623994324019964650324212531314),(501,12618090910408166268950),(503,6494042131851751071879),(504,1932087675817869326),(508,113812943519879),(513,139104395567219),(515,8080637785666051260531),(520,14315123814493300736017),(524,123157450194977),(527,2028466291749516060052333485178886),(529,893896075285153764909821575240),(531,16617317561419301641822431885672923142),(533,7505115550093174195750185911320626),(534,96218610114713),(535,12470512453668838203410),(536,66527433523256),(537,12618090910408166268998),(538,50031738748950),(541,1067473522573025395),(542,16980385949),(543,7158178969947428929650),(544,8412557566960416800882),(548,8670956121173276352647),(552,1000293334364073784938147889181),(557,50583642456090),(561,113261912653921),(562,747788327911460538984306098190),(563,2454419176951112886146214660423705),(564,139104396075228),(565,1540279456911474758),(566,1540279456911474710),(567,1540279456911376406),(568,517964540790104090),(570,71032804631087402815512770),(576,76171182131347190535807123),(577,8412701699742826209419),(582,579422134970316159343226077299),(584,72846340947973834647601346),(587,1085491218274975904),(592,8412692696941886718105),(596,9187505488733838868674),(599,842274847359058035),(600,1103481976277581939),(606,1117015867454570701),(608,1117015867454570648),(609,8080642292017880490119),(610,8338874180054748971122),(613,100065222729825),(614,145657469730896578290034604044681839067154),(615,7895909108658951888924),(616,1558296054712647754),(617,1753174),(618,1558296054712582170),(619,1558295504352788506),(620,13651540942794041221170),(621,792729753027223687),(623,463919145969901590),(628,986403780672307293),(632,117269494288334069109948482),(635,4612203991214515216463),(636,103371643899028217363316815),(637,103371644007166285533864018),(638,111230326070596810631381040),(642,122408351372412926619615298),(646,119303521927200),(647,2515266406971510306941989988876316),(652,117570803266390011985125382),(653,8412710713539151020189),(657,981887534513750159),(658,8412728729037172129949),(659,50029926785038),(662,9335079443521531822237),(664,58830449360938),(665,8276094665860160089353458796740640),(667,2454456318477612327340726353674269),(668,626470203840136866009349185651),(669,6826088033726422458510),(670,12765628834750780792858),(671,15100682333),(673,10551929466763308433433),(674,12987052816778924843040),(675,66194370657973198062354454),(677,48384350666774),(678,4612122917624860860448),(679,8265069139324829958166),(682,75264044999728158022541457),(688,194620672491619),(689,194621209395299),(690,14020088509751536082989),(691,15705358563),(692,842273197487636595),(693,927841588460388378),(695,91282533294900588231122958),(696,481917599077490714),(698,623996742093032377856529334414),(699,8412728725738234290321),(700,123709823565840),(701,50031738748942),(703,5792971277609987088524),(706,120410416210059),(707,7464550728467797728579036809797680),(708,102816485163122),(710,102816485294194),(711,8892262988718240293006),(713,481918149437284378),(714,37783211921946417352228890),(719,1666451723256750181),(721,111829881547431942942285874),(722,1010189298781438891347935494169),(723,15053083657681976754216),(726,581890458266250536891381235826),(728,1010196855158147835432710717472),(729,130304208887976),(730,1117024664621465800),(731,102816082665587),(732,1117020816129196200),(733,76473708756678421083684979),(740,9298276029012705771609),(741,4612167953620597448730),(745,15503933530),(746,113261912399969),(750,76171477306278366437540040),(751,9150598488137263218840),(752,108203325485551235583762470),(755,121502545149984),(756,66497746094774139453866129),(762,9335047916126123507744),(763,119859250954267),(766,563003285641076761),(767,113812742455435),(770,119859251167259),(771,4612231017211802493020),(776,1288061931168702478),(792,100067639132328),(794,9335137998015013798062),(800,74962293200719308108980422),(803,14020088512500382261301),(805,13724936103172250435636),(816,569514684466392652439331405958),(830,13208337187768711700553),(834,100065222729807),(835,1288077326143430681),(846,15101263905),(849,16174669984),(850,117270416639030957860732957),(852,1277980),(860,4612194957624229470234),(865,596758131887771846591286796482),(866,14351864145614343323654),(867,120410415939723),(868,14499438098204019736582),(869,28723617905),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,1012671526458540489583735668770),(874,139104395993293),(875,8412728729038447247554),(876,3514655),(877,3547451),(879,30225248653401504820248600),(881,1582191371073917348503010435743750),(882,123159128227984),(883,12987070831177165439005),(884,59485062437019639940397353020015870024),(888,3514653),(893,581900130890490747562029564038),(894,3547423),(895,1540297598853333017),(896,3187043),(897,3187015),(898,1666447868389384290),(899,990912328437547147),(900,3219787),(903,990912328974688403),(905,68917073739274662092333259),(907,3481903),(909,3547439),(911,71032804604064704868483266),(912,3186995),(913,123155504037921),(915,1135039055814991951),(917,3350841),(918,139104395944141),(921,14020088512500852293692),(923,8117553796213210980506),(925,916177787583101432530488442964),(926,1612416773058781282),(927,14942313105852063088706),(928,1053962723153895571),(929,12987070831177367224352),(931,131956429406390),(932,109412029908202684592807978),(933,3187019),(934,810742502202245148),(936,12765664862997775466555),(937,9150634525732052992160),(938,3514703),(939,3187027),(941,1116972981198831736),(943,1135039612953886941),(945,2332724718724998253256490438705158),(947,3514711),(950,1058448728716075162),(951,2535581007851665260734022372622370),(952,3514715),(954,1085496717980950733),(955,4612231017211466883163),(957,309521584070576447957808676896),(959,3514721),(962,7890565463819542844999709120208902),(965,563016481593196636),(966,1932092074401251350),(967,3449191),(972,72846377850447738093035693),(974,8412526041763293757582),(976,810742502202212376),(977,132503366246416),(978,8892384605702140387535),(979,114852565094406983399596124),(980,563003285641101341),(982,2028471242300489109506482273075206),(984,8412728729037641613454),(985,1121521666641903773),(986,544759209075239204665674637457),(987,16980582641),(989,199018853261347),(993,563003285842886688),(995,123709554925713),(996,15101296673),(1000,9298240005718076661856),(1005,1085463728604979342),(1007,132502963200105),(1008,139104060350645),(1011,131955221250145),(1013,9298240006267967332527),(1016,106390084357094681826557981),(1020,86446092011554648097153052),(1026,72846267097939447437983878),(1030,8412728727937257570457),(1035,131953610326113),(1039,1116992775226917016),(1040,1026944424797028505),(1041,1026922431410020487),(1045,1026919682631098536),(1049,12766061198457352970266),(1051,127007485976711),(1053,131956429209744),(1058,932341891634372743),(1060,157239759601690),(1063,1288143306437689370),(1067,72846525437937515333279914),(1068,15089733922307694616582),(1071,100065357152390),(1073,1288072925815160849),(1076,36574286124867380379582496),(1080,1892466),(1082,1008886590141939808),(1083,132505983885488),(1085,4612231017211802509372),(1086,2454431560583041301546289728946210),(1089,1000367381956234640780901908562),(1093,981868283596857368),(1095,120409073991837),(1096,11342651537),(1099,129205167055002),(1100,8486322025257252274310),(1101,120958494179424),(1103,262466865186225991416331493382),(1104,103371201177185291808202822),(1107,896312544523829383),(1136,1597518),(1138,792726452680319022),(1146,123155772473377),(1183,136900540366993),(1192,66496823744058005826723980),(1196,842267698855616636),(1217,1117024662808625249),(1218,196819561537603),(1220,1360149213027319825),(1221,8670987648569691291822),(1222,8633859946850014077069),(1223,9150621011629736509529),(1224,9150666047626010296409),(1225,8670987648018593210524),(1226,783720353071489158),(1227,113813010899089),(1229,3449209),(1231,139103322202272),(1233,36574286124867380446691360),(1234,1085463728806281351),(1235,2892063),(1238,896344759624742151614636867626),(1240,68917073748280760425775261),(1241,96768365928601),(1243,3481959),(1246,544999334170386520),(1247,1058466873409683663),(1249,7158178969948368552070),(1250,127008023109834),(1252,13892804747),(1254,129206509478030),(1255,118211392708743),(1256,1058448728514674830),(1265,12618505269611430862870),(1266,139104396075183),(1267,1288079525166710798),(1268,11142315338119512449038),(1270,9187505471139035340972),(1271,1771099123350495248398),(1274,15101296793),(1275,1139543212648317130),(1279,132503500562592),(1280,3416379),(1282,125356339454112),(1283,9335079445721964413122),(1285,8597218666330316988586),(1286,563016481593032760),(1287,1288061931168702486),(1288,107214867234971),(1289,8412728714190879137937),(1290,14765744323),(1292,3449175),(1293,2810143),(1294,3247018808625516986390),(1296,120960977551507),(1297,11745468576),(1298,9335079443522806939842),(1299,1117015867252981849),(1300,3416445),(1301,1013409982455160956),(1304,14315123807345938333762),(1309,846853145309220565352855535686),(1311,16174743727),(1312,3416411),(1316,118211393167502),(1325,16174653600),(1330,846849518089030855946956030024),(1331,1441825),(1332,1504245711217672239),(1337,1008926173768187931),(1341,563016481593065532),(1343,132505715417264),(1345,1135030266030686301),(1347,563012083009732650),(1348,16174678121),(1351,10552551020144385187899),(1352,12765664862997775466522),(1353,972895727079022663),(1354,3449203),(1358,132503567728809),(1359,118211392684167),(1360,981863891188064346),(1364,12550750259),(1365,1058466323385409690),(1368,1135037413930401964),(1369,9334966834837874622625),(1370,102816753819802),(1374,3416435),(1375,11142315338119445266446),(1376,16174547089),(1377,136905372336297),(1379,14362230870),(1380,1761394),(1381,933974),(1383,16175136943),(1384,113810661818503),(1385,13651153631026661179442),(1386,8633913992245169733770),(1389,16174743721),(1393,14020088509751603503133),(1394,129207784136843),(1397,131956429406352),(1398,113648177664763679797346360),(1400,76473450479740094625972418),(1401,16980344949),(1402,128657693171867),(1403,2039894),(1405,71032730812578761746538634),(1406,100065759469601),(1408,986406529451647123),(1409,118211393175753),(1412,139102986346675),(1413,1053956124741828779),(1414,990912328639144083),(1415,3481963),(1416,96218677321870),(1417,3416427),(1419,85772108693537),(1421,106665178685613),(1422,121509928083654),(1423,1135026963334570077),(1424,14698438810),(1425,8117409653533988520083),(1426,12148015257),(1427,1085491218274844817),(1428,139103322202328),(1429,1058466323049865370),(1430,14020088508102268911676),(1432,11611144337),(1434,792717656788664456),(1436,8412728726839155589314),(1437,9187505493132019597506),(1438,8412710712440109154446),(1439,100066027380761),(1440,8412728728488423030978),(1443,12214796374),(1444,129207314800838),(1446,100065222189071),(1447,100067236249615),(1448,120410617782426),(1449,1288077324331466777),(1450,1035948325181448397),(1452,15101296785),(1454,2039922),(1455,100062068416537),(1456,8634067138824709456076),(1457,12765709902292852490266),(1459,13356005721448725102666),(1461,12349317273),(1463,8412728726838417309849),(1472,8634116677871190270156),(1473,1139539913509298381),(1474,990879889489027212),(1481,93469629595694),(1487,76473450488742895968469198),(1488,16711590064),(1489,1053962173465329862),(1490,15052993570294320398402),(1491,9298240006267967611082),(1492,1139536065151385753),(1493,932345188222902415),(1495,9335079445720152088721),(1496,134705275699413),(1497,13893189767),(1498,1135039612953886924),(1500,1507361),(1501,11611086993),(1502,15101264025),(1505,130307229155533),(1506,16711418009),(1507,13208413754460270772294),(1508,42041703709566067864962077983834947726),(1510,129758144356491),(1511,1040445325121503367),(1512,11585037213481465954351),(1514,581901340111435754874072531138),(1515,123314123386405015691821122),(1516,1558296054712582203),(1517,12550750355),(1523,131953610326095),(1524,1247046469598402444111371694857565554346160134192789567782743683227720),(1525,1310777),(1529,136905372827879),(1533,12416549017),(1535,1012721393541574235948188811274),(1536,12765709907790410670109),(1537,626467483757186866425871523994),(1539,12507189738243388162054),(1541,130305953980587),(1543,1288079527045734425),(1544,96218677100583),(1545,16174686254),(1546,1441849),(1547,12175256455500821782571),(1548,68917073730254814762475673),(1550,11745337489),(1551,12349317265),(1553,1013427576117665815),(1555,125356406562976),(1559,132506923172013),(1561,2068998919981883390543564107759622),(1565,66499000730108219589451930),(1566,9298240006267967471818),(1567,66195846802871445708161179),(1568,873796744135131270),(1573,102816082509963),(1575,1288077323928805393),(1577,86447494243329625943932975),(1578,120960977551387),(1579,76171182131347190535807180),(1584,66498742309027761852973196),(1588,123707407589521),(1591,16175136913),(1592,16175169681),(1593,139104396075153),(1594,1058470171944542378),(1596,16174424169),(1597,2089335797133173826439968242941962),(1600,1558304301049856011),(1602,132503500464273),(1607,15101296797),(1609,103367400792108542938767439),(1613,129205167038618),(1614,139104395952333),(1616,1135039612953878729),(1619,9187505488733100589209),(1620,136901010129049),(1622,16174743725),(1624,139104932823221),(1630,128106997817486),(1631,9298244509316563935374),(1637,53199119357155448965939336),(1639,1035947225669820618),(1641,1040451924875927757),(1643,1049465171377447046),(1645,1035947225669755014),(1647,262473514573395310948597170186),(1650,120410416398475),(1652,120409610993820),(1654,113259361722383),(1656,120410080764051),(1657,8412701696994047139994),(1661,129207784562827),(1663,127007486197961),(1665,15100879001),(1671,1135039612953657449),(1672,1026942225639629000),(1678,1135039612953886923),(1679,139104396075184),(1682,1085496717980688557),(1686,1026919682966675591),(1687,873801143859667114),(1693,15101264017),(1695,1080983771161567322),(1697,1085489020795371696),(1698,13872496542763753201720),(1699,1035929631335964806),(1700,8412728725738905682080),(1701,9298172442926029996188),(1712,1139544862251368620),(1714,9335133468024087371936),(1716,1058470170803527855),(1722,16711549097),(1723,132506721837225),(1726,990912328639144093),(1733,16711393433),(1736,1117015867252736089),(1737,7896134288640320413774),(1740,128104850071694),(1741,8634058125027780444298),(1742,16711950489),(1743,1053944579600277547),(1744,9298167934925336166493),(1745,132503366434993),(1746,100066027593755),(1747,100067639173265),(1751,113261911859215),(1755,12147990681),(1761,1080963974248079463),(1762,13208386729564038815782),(1763,129207314800782),(1768,130305752514731),(1771,623996742093032377854448730280),(1774,8892384588107202551974),(1780,1121524412534620262),(1788,9335137989217176010933),(1790,1062978719843836079),(1794,1035945026109628550),(1795,129207314800775),(1796,119311441715402),(1799,9298244509317503254700),(1806,1053939631262097546),(1810,72846193301954303540723881),(1815,37783396492986990186438681),(1820,124806650757288),(1825,1116992771535577203),(1830,1117010367547113561),(1835,990912328102273181),(1836,1085463728873414798),(1841,932356187030143111),(1845,120410617364555),(1847,16175128745),(1848,123706870669465),(1849,1035941171577012321),(1850,1008905284121591904),(1852,70729023428980979902242951),(1856,117659959230487),(1859,1630433370859986986),(1865,109412398870107956040917039),(1866,11745362065),(1875,127007485730951),(1877,1058466873409659027),(1879,14351864159359312551942),(1880,1067482318196007054),(1884,15101288605),(1885,1026944423790395545),(1886,15101001885),(1889,132503299317935),(1890,11611119761),(1895,15100977305),(1896,139102986379445),(1897,9187505493130475733149),(1898,16711590048),(1899,9187505493132153733280),(1901,14942159963120948363279),(1903,71032989121046137846489222),(1904,132506990272657),(1906,8633913992795529773222),(1921,9298276025712023183453),(1924,932341891634348167),(1927,932341341542989959),(1929,12765709912188457246749),(1935,68916815340722098231640220),(1939,9298140877039728304144),(1952,119857237680263),(1954,9297978721614217019424),(1968,1139544862251368629),(1969,11812413585),(1975,1080963428250927248),(1979,102266796474395),(1995,136900540342417),(1996,101166882201745),(2002,9298240005716868702286),(2010,9298140877040802078813),(2011,16174522513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574537 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107427281290561 0x12e440c818708da 0x22e44568b3b0a26 0xa743b383eb1166) (w 0x20f400188b108fa 0x7b60bf87a8830f 0x11f40c38377916a 0x61e0ac88c5107a)) (q (w 0x231441e847d06ed 0xc0ac818705c2 0x13fc40688b2830f 0xb8645688b90e66) (w 0xb8419283270dbd 0x22dc74080f3033e 0x7dc3ea883d10ba 0x390c12287c50386))) (q (q (w 0x230c50680031162 0x11f40ac88c5030e 0x20f423e81ec86ef 0x20620f6c159118a) (w 0xfac0c388c30036 0x1d9c0f688b506ee 0x11f40ac88c5053a 0xb8200dc0031162)) (q (w 0xf2c39f8451033e 0xe2c210801b16de 0x22d41bb854b08da 0x28340e181f703da) (w 0x1d9c0c388c31c86 0x91414e87c50faa 0xc4588159118a 0x22ac42e88b7107a)))) (q (q (q (w 0xe23e88ad1172 0x11f450682df1d79 0x1cdc457401b8006 0x1fd462788630252) (w 0x11b4459841d0aaa 0xa7436c876707d6 0x22c474085291032 0x129459d84b50972)) (q (w 0x22b445c801b1186 0x231200dc00308fa 0x6e001801b087a 0xfac0acca19051d) (w 0x7b61658312830f 0x5240b180cd01d2 0xc6be844d0006 0x11f440c81830bce))) (q (q (w 0x592066c01b116a 0x12ac28f8cf307ba 0x52445688b90942 0x2c8a170c0cd0006) (w 0x35f422681dd01ba 0x22d423e823309da 0x35f21bbc0030036 0x70c20e860709da)) (q (w 0x2b047218ad3117e 0xec08588c5053e 0x230c1bb81850fea 0x6c45a800308fa) (w 0x2a5412287c5019a 0x25421bbc2e1051e 0x147c67981dd07ba 0x329c25d84b316a2))))) (q (q (q (q (w 0x52406682e106ee 0x33600188ad1172 0x5cc0eec04d1521 0xe1c27886c50276) (w 0x61c07a80f70466 0xb8614e87710db2 0x5ac279803b1189 0x1d9c3b888a105c2)) (q (w 0x217445b88b1053a 0x6c45a847d1156 0x46c60f42e19166 0x46e00184ed02d2) (w 0x70a1bbcb3112b1 0x46c1bb8e430c0e 0x1fd40378ac1117e 0x22d4001847d030a))) (q (q (w 0x2c208dc8c30036 0x2e140b48bab0232 0x106c45787f500de 0x13b464e88bf0812) (w 0x46c3e18233118a 0x128425682450f8a 0x11f445688b905c2 0x22cc00d88b50006)) (q (w 0x1bc6588c608163 0x1ab208cc35305a2 0x5a422c80e905a6 0x7b2074c003170a) (w 0x273c457411b82b6 0x5cc07786c50106 0x46c0b181290562 0x2174070885f0032)))) (q (q (q (w 0x1304074806b1156 0x20640c1827b0dfa 0x386001801b116a 0x70c070838f09e1) (w 0x1f14356863d045a 0x22ac45b88c3048a 0x22d406688b308fa 0x12a2070c4ed0036)) (q (w 0x22e427680e10232 0xe744588003115a 0x22d406688b31032 0x60c23e82330036) (w 0x38600d88b51032 0x1abc65883e318c1 0x3a6254849f0a5e 0x8b416981c500ad))) (q (q (w 0x3a416885f50d5a 0xc45688b901c2 0x20641ce88b10306 0x6c45a80cd1166) (w 0x2c440c81831e8a 0x22d423e80cd1166 0x2f1440c40578036 0x143445a40b18306)) (q (w 0x22d405884ed0036 0xc7436f40b18036 0x29ec0e181f70642 0x217445b8e43141a) (w 0x22c2066c8c308fa 0x14b445984ab02d6 0x206406688c50a42 0x1f143b387710306)))))) (q (q (q (q (q (w 0x2c4122829d0466 0x11f445688b909da 0x22a400d88b50006 0x2bcc12840b180ae) (w 0x33623e833105be 0x3344628beb1419 0x38605888c308fa 0x60c45a852b167d)) (q (w 0x6c445a40e99032 0x22b445c817f02fa 0x22d208dc0e90233 0x20f4295815b830a) (w 0x1b459a416b8236 0xbbc5fd8da70363 0x5ac3fa80410662 0x3a408d883d0a5a))) (q (q (w 0x1060bc88ad1172 0x2fec6d381170361 0x5e419882ef0bd2 0x46441e40e98082) (w 0x60c44d40e981d2 0x1040bc80e91032 0x22d460c855a81d3 0x22e40c081851032)) (q (w 0x1fd40208179115a 0x62c44d411981d2 0x3a43fa8119107a 0x15e2020c1790082) (w 0x22d2074c83d02fa 0x20f4074811982fe 0x46608c883c81d3 0x2e208dc1790ab2)))) (q (q (q (w 0xbbc08e80b99b4e 0x46c5b783e11772 0x5ec0be88190fea 0x22b445c80e90232) (w 0xe6a074c83d02f2 0x369a08cc35308ba 0x2dc074811b9b6e 0x5e4196411d82f2)) (q (w 0x5ee2bf80e882d7 0x33c0bd80a50659 0x5e408f802d10be 0x2c456440a5823a) (w 0x1ac02d810502c2 0x47c01680a5001a 0x4740748179024e 0x3a40728da680d7))) (q (q (w 0x2e2035c06b02d6 0x2fec036817905de 0x2fea035c06b01d2 0x3a40bc832d1d8a) (w 0xcc2052c06b014e 0x29e0358179022a 0x5e4052811b0169 0x2fec1cd40a581d2)) (q (w 0x22e4052806f00da 0x29c0748179115a 0x45c6d3832c814b 0x29e074817901ca) (w 0x1b40558bfb0659 0x1ac05380a502d2 0x226a035c0e902f2 0x1ac3fa8179030a))))) (q (q (q (q (w 0x56c2948eba80db 0x1fd445c88ad00da 0x207a035c0e900d6 0x22e43e48525096a) (w 0x1ac0748179115a 0x60c45a406d8d3a 0x1b6035881900da 0x3932052c06b15f9)) (q (w 0x6043fa8a0d0aee 0x10446288ad1172 0x230c16f806b1032 0x5e4074833105e2) (w 0x126450640a780da 0xbc446180a7116a 0x23140bc833105be 0x1b403588190082))) (q (q (w 0x29605288b48083 0xd5c053c8711175 0x22b445c85771c9a 0x230c16f80a50082) (w 0x22fc0bc833105e2 0x6043fa8a670536 0x3a4036806b1032 0x1ae60e80008083)) (q (w 0x1b6440c80410a86 0x3a0410b406d853a 0xff4055c077014b 0x22c4020806d115e) (w 0x104740843480db 0x177c1c9806c8163 0x284c2bb8ed30f8e 0x1b645688b9032e)))) (q (q (q (w 0x85c3b3807713c5 0x3a0402080b5853a 0x323a05cce4d1162 0x2b22067c1991362) (w 0x33c05c40e58036 0x3a0205cc8ad1172 0x2b2474040e98ce2 0x66400d8558822b)) (q (w 0x2e208dcb5d022f 0x46c45688b90326 0x1b6036816e8173 0x1b208dc1171595) (w 0x64c740406d8172 0x46c230806d02ea 0x14c02088ad1172 0x2e64db82a880db))) (q (q (w 0x46e0df82210189 0x476454857b1165 0x5e43a8185002d 0x5ca08fc48706ad) (w 0x1d5c0418a3b1436 0x2e9451888590da2 0x101420080f501ee 0x22ac42e88b7144e)) (q (w 0x2b2445884c90082 0x111c1d5415b8a92 0x230c513815b0a8a 0x152456488b10082) (w 0x2d7414e877f0ece 0x56e45488711176 0x3a0445c88ad1041 0x56e0ad88b51592))))))) (q (q (q (q (q (q (w 0x22c40ad8361014d 0x288442f40a79592 0xd3c5d988b90906 0x56e1da80030a3e) (w 0x230c7218d0f0385 0x11f445c88ad0952 0x586147899b0d2e 0x367c34d87051af9)) (q (w 0x333c1d0834d0b82 0x13b454a8b1302c2 0xf54119828f0522 0xc23e80411176) (w 0x1c7c45e801b116a 0x5a645c88ad02b6 0x1cfc0b5c79704c9 0x14044cd81c3071e))) (q (q (w 0x390c119828f07a6 0x22dc2be86651186 0x22d423e80411156 0x22fc0b481758036) (w 0x2d4c18082ce82d3 0xe845b385c50c36 0x299442f814309c6 0x1b642ed857d1d4e)) (q (w 0x1c7c45e829d0ece 0x106c3fa82911626 0x140420a8a310e06 0x22c445588b707a6) (w 0x32465388190952 0xd642268d7d1152 0x13b400188ad1172 0x11f400d88b50466)))) (q (q (q (w 0xec2064c3e70082 0xf5418485c10436 0x35f445480c91176 0x13240018359089a) (w 0x22b438f88bd0bb6 0xa4458984ed1172 0x140420a8a310e96 0x11f4020823307a6)) (q (w 0x22dc00d88b507ce 0x305c2e040c99156 0x22f445d83d50612 0x28c445f874b0bb6) (w 0xd441c286650496 0x1a5c45688ab116e 0x1e14518417b917a 0xf542c1835f06ca))) (q (q (w 0x2ed42cb85a91bd2 0x113445f8d7d1152 0x1c7c0bd83590192 0x22ac42e88b7115e) (w 0x1e3c1e984ed0006 0x1b641488b13051e 0x206425488b1053a 0x1a5c45688b9194e)) (q (w 0x1f0c45982330a02 0x10423e801b116a 0x11f40b388b08193 0x22e465384a90cca) (w 0x143a064c0c9115a 0x22ec27c8c930842 0x101433288ab116e 0x22d4001815308fa))))) (q (q (q (q (w 0x12a445883d30036 0x22ca0b3c8b9115a 0x12a4458871f073a 0x22b445c8ca71032) (w 0x28640648167115e 0x6c45a8233051e 0x22d20b3c04108fa 0x12a4458801b073a)) (q (w 0x22b445c8ca71032 0x1084225833282f7 0x1cfc212888282fb 0x59c1ea817d0a1e) (w 0x54c45588b7082a 0x10411983d30006 0x2a5400d88b508fa 0x12a44588679051e))) (q (q (w 0x199406488b9115a 0x6061c7867c82cf 0x5ec1ea817d0a1e 0x22ec0b388bf15e2) (w 0x22c406488c50cca 0x22b445588b70952 0xf4c00181531172 0x22d423e80410466)) (q (w 0x326147878f0036 0x10a443e85650549 0xccc31181c3057a 0x1cfc7218a0d0e4a) (w 0xf540be81810a1e 0x22ac42e88b71176 0x8cc1e9800302a6 0x6c45a847d0082)))) (q (q (q (w 0xa3c54a878f1336 0x22f446182911452 0x21ec16182e482cf 0x1cfc394879704ca) (w 0x28340e1838f03ee 0x22ac45b85011c86 0xf4c00d88b508fa 0x1094532417b9186)) (q (w 0x22bc5c088b102fb 0x23120c0c4c90afa 0x102445f872d02ea 0x5aa0c2c01b116a) (w 0x22ac45b85051c86 0x108c132416b9186 0x6020c5c44b088e 0x62c2878a310e06))) (q (q (w 0x28641e986711162 0x2bc4119828f1336 0x22dc2be847d0d2e 0x22e445680411156) (w 0x6c45a800302a6 0x266c0b541818c06 0x6044628233051e 0x1042be847d0c06)) (q (w 0x606461801b116a 0x19c40bd81070981 0x1f0c459871f117a 0x22bc45c88ad0afa) (w 0x22d423e80410466 0x324147899b0036 0x13040c780cc8317 0x2314001841b0fea)))))) (q (q (q (q (q (w 0x22fc461823309da 0x11f4020801b116a 0x65e064818b0ce2 0x18c42198df91165) (w 0x1fd433882991162 0xe1420b8387067e 0x65c50c88c50302 0x11f414780c90316)) (q (w 0x60600d88b5115a 0x22fc4578af10f49 0x13043fa841b0816 0x22b40668191032a) (w 0x8cc27680031172 0x1f0c46280c91186 0x11f4459801b116a 0x111c19940cd8082))) (q (q (w 0xf540b0850f0896 0x22fc45781810e3e 0x1fd420d840b082e 0x22ac45b80e1032a) (w 0xc0a988b9115a 0xf4c06480cd0992 0x11f400d88b50466 0x32407041618082)) (q (w 0x60438f81668317 0x63c3fa840b115e 0x58445884c10316 0x132400188b9115a) (w 0x32400d88b5019a 0x1abc21d82e08193 0x33606480030a5e 0x18941a282c70c95)))) (q (q (q (w 0x279a09fc2a3027e 0x1efc09f86c50102 0x8c1c3873f1462 0x61c212843309de) (w 0xa3c54a8a190466 0x22ea09fc29d0db2 0x367c1d0834d030a 0x62415c88af117a)) (q (w 0x22a409f88b300be 0x22c425e8679019a 0x22ac42e88b708fa 0xd4c00d88b50082) (w 0x231429788890796 0x382066c0c90006 0x6c1688003031e 0x327445f40e18192))) (q (q (w 0x3843fa841b027f 0xc297801b116a 0x102409f41618192 0xc297801b116a) (w 0x199c0b0413f8192 0x5ea066c8c5019a 0x1cec16881070abe 0x70c1c783470eb2)) (q (w 0xf2c45b88c31336 0x14041478a951156 0x22d43e18e430466 0x12f4230804108fa) (w 0x370a083c01b0192 0x41c45e85610eea 0x1e1c3ac873b0aba 0x70c1c78505068e))))) (q (q (q (q (w 0x22cc280899b152a 0x11843e18233051e 0x11f446184bd1c86 0x22d402088ab116e) (w 0x33406483cb0036 0x3240ad85d4820f 0x10406687c31166 0x56e00d88b508fa)) (q (w 0x15743ba817507a9 0x22d43e188b30192 0x10423e80cd0036 0x22ea0b0c15b117e) (w 0x19e445e817517d2 0xa3c54a878f020e 0x1e5c0b082911626 0x10141a387590a0a))) (q (q (w 0x22240ad8169115e 0x140445b87c31166 0x22d4020847d0466 0x3241e580cd0036) (w 0x17b41f241079156 0x1fd403781070772 0x22fc0b488af0816 0x8cc45984ed02b6)) (q (w 0xc020847d0f86 0x2224064801b116a 0x199c25f40cd819a 0xd4c1a7801b05a2) (w 0x41e00181910192 0x102c45f80a30fe9 0x15a051c8af0812 0x51c42f4057820e)))) (q (q (q (w 0x1ed41f781078286 0x22fc3fa828d031e 0x8cc27684090816 0x21620a3c47d0082) (w 0x11bc0b98ba501ee 0xd6c03b8501082e 0xfd41fd88c50fea 0x22bc1da805f132e)) (q (w 0x22ac42e88b7028e 0x22a406683cb0006 0xd4c1a784bf00ae 0xa3c50c82330192) (w 0x104458829d0db2 0x17e00d88b508fa 0x3d451885191521 0x13bc09e83870046))) (q (q (w 0x22cc45081870af6 0xa4450c8a4100be 0x11f44588233051e 0x104455885d116e) (w 0x3241e5801b116a 0x22f202fc0571152 0x135c4e6861f0a62 0x12c02688af0616)) (q (w 0x2904500813d0106 0x1042bd80770522 0x169420886e282b7 0x3bc0ad86d10d8a) (w 0x15ec21a84ef01e2 0x22ac42e88b70466 0x6c45a847d0082 0x22a406682530192)))))))) (q (q (q (q (q (q (q (w 0x17c256881900ae 0x28e66980a281e3 0x4fc36885331189 0x130c07788af0106) (w 0x41c0b981710032 0x22ac42e88b70252 0x206406680c90006 0x3c4459805f095a)) (q (w 0x6c45a847d0082 0xa7436c82450ef2 0x9b402380b28033 0x1dd41468293046e) (w 0x1fd445f806f011e 0x130c457840b0812 0xd4c1a788ad000a 0xa340f38ddc808f))) (q (q (w 0x265a037c2af0eea 0x22fc20488af076a 0x30ec1fa406f80de 0x1fd420588af076a) (w 0x88c00c804700de 0x3c4459851f0146 0x22d4001805f095a 0x15c06680c90036)) (q (w 0x22bc1da8e088033 0x12f40668003028e 0x22d400c80c905a2 0xfec0b740038036) (w 0x22a42bd807701c2 0x6400188b300ae 0x96436240478082 0x11c3fa83a10822)))) (q (q (q (w 0x56c277801d01c2 0xc459857b086a 0x15c45480190466 0x22ac42e88b708fa) (w 0x32400d88b50082 0xb2c06581a28007 0x22d200cc31302c6 0x364c48340479e8a)) (q (w 0x17e781894a80af 0x70a037c78d0539 0x7c45c40a3871e 0x3262ed83088167) (w 0x33650885171429 0x3860598ebb162d 0x3c645f82551311 0x6b209fc2f313fd))) (q (q (w 0xd62091c0b30246 0x2cc50341478166 0x5860598a2482b7 0x2f520b3c0b31671) (w 0x2cc5b741698166 0x4e059801282eb 0x22007c0b3001d 0x2cc28d40098166)) (q (w 0x60605982e682f7 0x2cf20c2c0b30a59 0x2cc1e241898166 0x63e0598ba88317) (w 0x300a0cbc0b31a59 0x2cc68841ad8166 0x79e0598a128363 0x3c7a0f6c0b31d75))))) (q (q (q (q (w 0x2cc415422d8166 0x9460598cf2846f 0x1c4a12ac0b308e9 0x2cc22042658166) (w 0xa4e05986d684db 0x352207dc0b301f5 0x2cc3ce42998166 0xabe05989ec8547)) (q (w 0x1eca0c9c0b30325 0x2cc61342b98166 0xb0e0598bae857b 0x3892165c0b30a71) (w 0x2cc5e442cf8166 0xb4e059837085a3 0x1242170c0b31045 0x2cc36142e78166))) (q (q (w 0xcfe05984828617 0x1ec21a2c0b30721 0x2cc0ce43478166 0x79605981e4833b) (w 0x3b5a1a7c0b31409 0x2cc38f43578166 0xfe059803e86b3 0x33a08cc0b30231)) (q (w 0x2cc5a040cf8166 0xd7e145858e8167 0x263a1b2c01f1169 0x2a746eb43718ce2) (w 0x30c603842e86ef 0xd8426f806f088a 0x85c1588049010e 0x30e2398cda810f)))) (q (q (q (w 0xa2c2168db70245 0x5ec0a181628247 0x58e08088aa8287 0x22aa1c2c6751155) (w 0xa4c2a943918ce6 0x11ac33d89848727 0xccc14787670f1e 0x238c33488fb053a)) (q (w 0xcdc1c888ef070a 0x58c455833b067a 0x74e0f881d282c7 0x7c62c18a930c4d) (w 0x53e2738a21029d 0x8ca199cb090345 0x6fc16c43378932 0xcee3d6846c85b3))) (q (q (w 0x1f0c1198fb512f1 0x8461940ad815a 0x1bc2428049026e 0x10940c382170562) (w 0xe240e1406f82c6 0x11a219ec59d0b06 0x302c35741038206 0x2be0cd80ae870b)) (q (w 0x152a1c4c01f117d 0x58c367439187da 0xe760b186d08737 0x28c21dbc16317fd) (w 0x58c5d243b982c6 0xf160b186c48777 0x1dba1e5c1630d91 0x58c42c43db82c6)))))) (q (q (q (q (q (w 0x8760b1821c87bb 0x1a21f0c16318f5 0x58c120406982c6 0xf8e0b18eda8483) (w 0xd8a1f2c1631d5d 0x58c29b436382c6 0xb160b182c487d7 0x2f5a1f6c1630999)) (q (w 0x58c20843ef82c6 0xbae0b182ea881b 0x119a208c1630dc5 0x58c299441782c6) (w 0x108e0b185b08843 0x109a214c16309e1 0x58c043442782c6 0x58e00f8da2810f))) (q (q (w 0x1e8a216c01f1845 0x7c547442f803e 0x7ee0fd82d2887b 0xbaa169ce791dc9) (w 0x180c08642eb82fe 0x87e10f892c821b 0x101a220c36f0bfd 0xefc00684611392)) (q (w 0x19d426944478202 0x16c3634447888e 0x1dc046846480b7 0x113622380408897) (w 0x11464fa851303d9 0x161400884410525 0x30e06183f48883 0x30c2ac842d042d)))) (q (q (q (w 0x1b1c03b844d0882 0x30e3838005077e 0x13aa0c6c18d19f5 0xa4c58183bf0186) (w 0x30e1df80110e0e 0x1fd2220c47919c9 0x3c6046844b01e2 0x11061df844109d5)) (q (w 0xa743b38a2708d5 0x1ec454444b9162 0xf7c2258bf30fea 0xd6c1b7833f028e) (w 0x1614000801107ea 0x111c06186c7011a 0x139c227841d0882 0x3c203dc3bf09d6))) (q (q (w 0x1c6c2b78275100a 0x1614000800504f6 0x111c22086c700ee 0x6b403d408d877e) (w 0x139c227808d07ea 0xc5203dc3bf09d6 0x63403d86c700ba 0x3422084eb080e)) (q (w 0x99a02dc05b077e 0xdf202ec29d0db2 0x20f445488c50646 0x1bea03dc0011b3e) (w 0x16c0d9805b1d56 0x2e46e2408d9442 0x17b45e682308173 0xe1c1e987ac8187))))) (q (q (q (q (w 0x6361c8821681e3 0xd543d585810401 0x23c3ed41ad848a 0x8c61e286cc8403) (w 0x99e70383bd0119 0xe8a19fc01f10bd 0x31c121848508fe 0x1b641b082db084a)) (q (w 0x31e14e87710ece 0xa246348d4704e1 0x73418d4243803e 0x3360668b2085b7) (w 0xd5650a852119d1 0xdf61b083f10539 0x3e20c2c1850391 0x7c02040f98796))) (q (q (w 0xa5c4e287528393 0x128c25282e70362 0x23842ac8557092e 0x5fc73a41b187ce) (w 0x1e2a14bcb310e9a 0x3c00b42e78a12 0x2a2421840178012 0x9a613480008723)) (q (w 0x21d1c0930001 0x4a42a3428d851a 0x282c3cc8b0a877f 0x4ec66f43df8c2a) (w 0x13c02885308277 0x7be0f981ee809f 0x21f8cb1b0001 0xba400042218442)))) (q (q (q (w 0x101e205842e85d3 0x22ea217c8970001 0xf4c19d443189be 0x1d9c1c380210092) (w 0x152c15882170466 0x21bc497892d053a 0x219c0784187830e 0x840c682331212)) (q (w 0x11b415882170092 0x152c010c29d0ece 0x241c010846e8093 0x8614e84df0ece) (w 0x86010818d1219 0xe1c0be87030851 0xa7411987670866 0x7c13f82d881e3))) (q (q (w 0x5cc028837c82fb 0x10141d587630106 0x3dc37e8a1907a6 0x137c13d828f0466) (w 0x6366b4800080a3 0xdac548889f02e5 0xb6614e87710db2 0x104219dc4870f85)) (q (w 0x3dc1ce43878836 0x1bc1b583ef01ea 0xa0408d40f181e2 0xc243ef80b88237) (w 0x22ca140c20f039a 0x20f21d5c8bd09ee 0x10a603688b31e26 0x6960d381a504bd))))))) (q (q (q (q (q (q (w 0x15ea0d3c06d1079 0x22a430280f103ba 0x6a414e8771116a 0x167c2128291157a) (w 0x3c64588291157a 0xb1200bc013002d 0xb120d4c4870a9a 0xb1446141dd890e)) (q (w 0x22ba12fc8bb116e 0x151448a42c5814e 0x289c21844338812 0x2452218c4d3115e) (w 0x121c4408969010e 0xe743c440218042 0xbac45944418ac6 0x22dc42e88a9107a))) (q (q (w 0x412223c8b505d7 0x49c090803d01a6 0xa9c1f1872481a7 0x49e58e8ba2820b) (w 0xf8e15f80bd0209 0x99a225c1171079 0x13b4133417b82f6 0x113e67f8392889b)) (q (w 0x25da22bccff0525 0x1082219c5450866 0x100420283bb091e 0x28e051816a88b3) (w 0x1ba21dfc3bf0561 0x13bc30f861d067a 0x12c5ec84d7055a 0x1dc412287c5009a)))) (q (q (q (w 0xcf6147878f053a 0x96437087090765 0x227a045c4110116 0x11c43a880f5079e) (w 0x12541b143b3803a 0x1f5427987c3091e 0x1e40b94363848a 0x7ee39681fa879f)) (q (w 0x2208cc110171 0x1364272427184e2 0x1e2c10284ed05fe 0x1652102c1290c7e) (w 0x1b445a42ff841e 0x1196524814688bb 0x21d6c3ad0001 0x11342a244679dc2))) (q (q (w 0x23e0478000889b 0x1d6a234ccbf0ae9 0x2cac6e381e1012e 0x4a4021446f80b6) (w 0x404162447382e2 0xf8223ac4c9010e 0x14223cc139026a 0xe84534448387de)) (q (w 0x184469d816e8917 0xa7441e86d9091f 0x7c08b801b1152 0x1d0c69f449190e2) (w 0x2be0578818892b 0x15ec03e806b02dd 0x181445788b3088e 0x1fd2035c01f1152))))) (q (q (q (q (w 0x1f9c20585a918de 0x1aa24bc01f115e 0x121c1df449d8922 0x2fec22980d2877f) (w 0x31cc0cd82b716c2 0x23143fa8c9d0806 0x180c0b5840b09da 0x1d1c5138e810a8a)) (q (w 0x12742be867109a6 0x1de420287c50006 0x22bc24888b5048a 0x20f2069c01f1186) (w 0x283c000816f183a 0x1b640698369042e 0x7c45488af053a 0x7c24888b5092e))) (q (q (w 0x2be057800081a7 0x11ca069c0d310e1 0x67c515416b934e 0x1dc445980f10852) (w 0x3c600f84d3053a 0x1d8c0cd80790fe9 0x70c16f838f0242 0x37c22f863d0372)) (q (w 0xdbc0a3846b086e 0xff442f83b506b6 0x22b403b837b07f6 0x7c001885d116e) (w 0x3740a140df80b6 0xdec1fe885f06de 0x64402d801f115a 0x27a40ea8abe81bb)))) (q (q (q (w 0x24c09188168243 0x1c2c06e81210002 0x184409c883d0796 0x13b41e980df02e6) (w 0x289c2268545117a 0x3a40788bbd116a 0x15f407680f701ea 0x1f143bc885d07ce)) (q (w 0x1d9c36c88a9048a 0x134c13d871b053a 0x230c06980030ce2 0x289c05a4093803e) (w 0x24c507883d00da 0x134c14e86d91152 0x199400f80d30ce2 0xefc22e409390e2))) (q (q (w 0xac4302812f107a 0x2d646188a909a6 0xbaa069c4351165 0x5aa06ec01f16d6) (w 0x37e1de844d090e 0x24a050c1990141 0x5a049c01f0082 0xa0c144827f0832)) (q (w 0xcb200bc179066a 0x3c601e8ccb05c2 0x22fc6cf8a871189 0x1aba090c3d5117a) (w 0xe5c1fb41438a42 0x58428e807700ea 0x50c41e814f0c22 0x26242ec83a10fea)))))) (q (q (q (q (q (w 0xf5445f83090b8e 0xa7436c82191176 0xa44589827b0e36 0x7c049812106aa) (w 0x1a1c5a3407580b6 0x53c40c84ed066e 0x1fd40a1819b107a 0x171c4c485d90742)) (q (w 0xf5445a88bf0612 0xa7436c82191176 0xa44589827b0e36 0x16c00f80930242) (w 0x20f203ac0d700ea 0xc2430885d90286 0x86400f88bb1b5e 0x48414e86d900ea))) (q (q (w 0x1d600f809301ae 0xa84194839b0e69 0x8fc0428081017a 0x54c21a8bd10b26) (w 0x22cc302811d0612 0x86445d885d088e 0x7c0e4827b0db6 0x1a5c0e480750126)) (q (w 0x35c049801f0242 0x217c5d58e6280eb 0x16c275825103c2 0x2440788e808243) (w 0x48409481070562 0x1ea048c01f032a 0xe8413a80911b4a 0x176c74985c5035a)))) (q (q (q (w 0x1d45648747118a 0x1fd445d82911626 0x35c10c88bf1312 0x24c13d871b0002) (w 0x2d74461407b803e 0x1a5c078c1dd0123 0x22dc45a88bf00f6 0x7c56484d31176)) (q (w 0x1ee049800100ea 0x14840a18e8709cd 0x7c020807a8287 0x15c41f1859280f7) (w 0x22cc42e811d086a 0x1d406b801f0c0a 0x7c020807b0002 0x2cb420e84e880eb))) (q (q (w 0xc0c18083a10c4e 0x22ec1ea80c916ce 0xedc211407b8252 0x2d7405a8a2702da) (w 0x4e403d8ac909a6 0x217445b836501ae 0x1b6412287d5117e 0x2c4c1478a95053a)) (q (w 0x7c46280930522 0xffc453889880f7 0x83c1d08747029f 0x35c1ea80c916ce) (w 0x7c45f88bb00ea 0x1dc04982911626 0x7cc39582e482a7 0x13f408f86470846))))) (q (q (q (q (w 0x2d4c5ae88c3144e 0x5cc0a98ac909a6 0x35c46285db00f6 0x22fc45b88bb06ca) (w 0x1b6412287d50f56 0x1ee049801f053a 0x20f408fcc1d0995 0x58600f812f02a7)) (q (w 0xe7427683ef0465 0x17641e8804d0d5e 0xe1a0b5c309069a 0x86c1ce83cd0906) (w 0xa4458980f502d6 0xa7436c8173003a 0x109c119416b8562 0x13435780f909da))) (q (q (w 0x171c2ec83d1017a 0x217445b8309055a 0x741488b13003e 0xac414e86d902e6) (w 0xb1c2cd8230835b 0x189c31181f1017e 0xa3c54a878f060e 0x6e6076827b0db6)) (q (w 0xbf41f6859b0821 0x8540dc80bd0542 0x134c0d6820f0436 0x94c1ea800302d6) (w 0x217445b80931176 0x5cc00e8077003e 0x5ae158829d0db2 0x5ac56480f109a5)))) (q (q (q (w 0x35c03d869702c2 0x24c45d807506ca 0x1ee00f88bf116e 0x1d41b2811f088d) (w 0x1d600f807b117e 0xbd417880890f41 0x1d200bc01705ee 0x54c45f40758392)) (q (w 0x97a03dc12f003e 0x22d2044c8bf144e 0x22ba03dc01f00f6 0x1dc45f84091b8e) (w 0x7c14e86d902e6 0x7c45a807b00ea 0xcf420d808a81e3 0x230c035859907ce))) (q (q (w 0x22ec00e84d30cce 0x22cc1b5885d116e 0xa7436c8173116a 0x16f412980930562) (w 0x31c16c406b803e 0x22fc459806b01ea 0x22ec45b885d116a 0xac436c8173003a)) (q (w 0x16f4049801f053a 0x1ae078807b00ea 0x22cc46181a91595 0x7c45d88b7117e) (w 0x1ac5ae80f10126 0x1102035c01f116a 0x262c2ea407b8356 0x9641ce408b8c0a))))))))) (q (q (q (q (q (q (q (q (w 0x110c20a83bb19be 0xdac1d984d308ca 0x2044e6898b1166 0x5cc4578077010a) (w 0x1dc4045807d0562 0x16f4111829d0db2 0x22dc45680930002 0x21600f88bf10ba)) (q (w 0x22e1de81211075 0x22c45782c506d1 0x4a40978605107a 0xef436c884e8117) (w 0x7c05388af053a 0x22d40428ac8814f 0x31e00f807500d6 0x13b4462834b0111))) (q (q (w 0x31c269835d0a9a 0x21404580a71166 0x1d40358001116a 0x22c158801f0126) (w 0x1d400f88b5010a 0x7c020806b0002 0x2d7474080b480d7 0x4bc41e8ac90246)) (q (w 0xa2c1ef4075803e 0x22bc042c093003e 0x1ac00f87f50816 0x1f6c1408e588113) (w 0x307441e861100ee 0x7c45d829d0db2 0x3a02045c28b0126 0xa2c00f8ac91ec6)))) (q (q (q (w 0x22404580750562 0x2d3a03ac0d700d6 0x7c55f8dc518f2 0x109c07c40898002) (w 0x23141b484210906 0x20f43a781430762 0x4e409a860507ba 0x22dc094812f027a)) (q (w 0xf44122877910ba 0x2c4c10c88bb0612 0x22e049801f0522 0x7440458c7100b9) (w 0x17643c7871b0112 0xc24147827b0a62 0x22ec000821907aa 0x103202ec01f0126))) (q (q (w 0xc1416082110a02 0x3dc23c83e5063a 0x15bc10b8abf04ee 0x22ec00087f5169e) (w 0x9143ea885d116e 0xc12044c27b0e36 0x9f40da8321054e 0xe6c0e7871d0e4a)) (q (w 0x3dc2b78abf07ca 0x4e442e88bb02da 0x1c6c56484d3026a 0x2c4c0a188c504f6) (w 0x4bc41e80930522 0x7c30282190252 0x22c5ae80b48117 0x50c4628089013e))))) (q (q (q (q (w 0x2b2426982911626 0x4a40978605107a 0x8640498603003e 0x5ca044c05d0002) (w 0x1b6405e82bf020a 0xa742b885930562 0x217402e80890117 0x7c06b80750002)) (q (w 0x37c237405d80d6 0xfd46e88a0a80eb 0x3212044c6130c2a 0x230c231839105be) (w 0x4a41458aab0cce 0x20f4091881916be 0x22ba04fc01f025e 0x3a040288043077a))) (q (q (w 0x24c45d809f09a6 0x2d7c094885d116e 0x4bc41e81231032 0x10c2021c01f0c0a) (w 0x2d745658e8100ea 0x20f409180431592 0x7c094812f0c0a 0x10e035805d0126)) (q (w 0xe7468f84591189 0x9bc10782ad017a 0x5cc03b801d0106 0x91414e87790db2) (w 0x1652028c85d116e 0x23142768e430646 0x27dc046820f107a 0xef42248c75020e)))) (q (q (q (w 0x1d6333801f1556 0x1d445780510561 0xa2c00f86671186 0x1d62308af680a3) (w 0x312022c0451345 0x20f456d832305fe 0x2d7c40c812317f6 0x23142798e43008a)) (q (w 0x1d446180930516 0x14445989e5003e 0x10c02e817d00d6 0x116049801f0446) (w 0x7c7408bfb147d 0x5f403580450562 0x116021809300ba 0x48c41e87a91189))) (q (q (w 0xa2c68f801f1d02 0xd6c04488ae80a3 0x289c0288a1d09be 0x1145ae8ac91596) (w 0x7c14588bb0086 0x10e035805d0126 0x24c6e38b5d0041 0x8610b807709a6)) (q (w 0x1764011848b0b9d 0x11622c820507ba 0x1d426983b70905 0xda420080451186) (w 0x18144c588af1b5e 0x1de442e88b70272 0x18d446282450faa 0xa743aa86d90446)))))) (q (q (q (q (q (w 0x445d828f152a 0x22cc41983fa808b 0x5cc45780771316 0x1b643b8804500fa) (w 0x88c31a829d118a 0x113404840458002 0x8412282c50ef2 0x4f43028ac909a6)) (q (w 0x24c0358043008a 0x2b22010c05d003e 0x24c0358043008a 0x30ba028c05d003e) (w 0x3743fa8bfb0536 0x1b6474080a7074a 0x84028829d0562 0x1740218001008a))) (q (q (w 0xd940358093003e 0x116a010c01f0082 0x13cc20a83a7083e 0x10e14e877116c6) (w 0xd7a022c12d079d 0x7c454405180ee 0x315a010c02100bb 0xef42e78b291786)) (q (w 0x60412a821280d7 0x7c1de80cd00d6 0x1ae04982230042 0x126c24984130771) (w 0x1b3418f815480eb 0x2bb4171810900d2 0x1fd403c83c500ea 0x206446181a101de)))) (q (q (q (w 0x23140c785590cce 0xecc06d82b509a6 0x1f543b886db003a 0x9ec1ec86ef0f8a) (w 0x181441e8245053a 0x6c45f81171166 0x8445688b710ba 0x7c1f3805d0b7a)) (q (w 0xac2034c06b0126 0x1ac03480758c0a 0x34ec5a74069803e 0x7c00d811707b2) (w 0x7b40558dc680d7 0x24c00f80cd16aa 0x1e601080691592 0x27d46a5811902d1))) (q (q (w 0x1b40cf8bfb031e 0x7c0768e81115a 0x2d4049817d0042 0x7c5648b5d00f2) (w 0x7b4740408980d2 0x24c00f8ac916aa 0xf5a048c021019a 0x2f40ab801d0102)) (q (w 0xc8c2bd82f90de2 0x28ac27686cb0d72 0x21741f3819f13ea 0x7c036883d117e) (w 0x7c4598605022a 0x1a402e85bd0042 0x34c03c80890002 0x1a602e801f00f2))))) (q (q (q (q (w 0x6c08b848f1079 0x1b6402e8021003e 0x2f1a03cc069053a 0x1e3c04188c300f6) (w 0x3d4147857b1b3a 0x134c740836101ee 0x22fc45988af1592 0x7c03c82c51176)) (q (w 0x1a402e85bd0042 0x4bc22540798126 0x1ee010801f0562 0x22bc564847509a5) (w 0x7c03d88bb10ba 0x7c03a407b8126 0x174034807900f6 0x7c04882c480d3))) (q (q (w 0x1e675c802080eb 0x34ec1ca8acf0131 0x99c289829306b2 0x16c7038dc71692) (w 0x22bc029843c8103 0x114400f8e810532 0x88c3ba805d00f6 0x1a406680810126)) (q (w 0x21c56540838042 0x24c43088d51196 0x1a406680810992 0x1ec04180750042) (w 0x334040808300ea 0x15ea03ac0690042 0x22cc00f806b00a2 0x1a402e801f00ea)))) (q (q (q (w 0x28fc00040518042 0x2c40288ac880d7 0x30c0f6805d1166 0x8400f83e711c2) (w 0x1c2028c07500d2 0x20f4462832309fe 0x17408b88b30c0a 0x88c081801f0042)) (q (w 0x1a402880750126 0x10b4593856a80e3 0x181403880691592 0x7c02880750042) (w 0x7c45488b3086a 0x7c02081db00ea 0x1a651182d280a3 0x2d5450781750229))) (q (q (w 0x156400d8ac9107a 0x7c049829d0db2 0x178446140718042 0x2b2456a81cd0cce) (w 0x283c3088e8100ee 0x22ec45e88bf107a 0x1b6402d8071033e 0x24c147878f053a)) (q (w 0x174010801f00a2 0x10f4034407180f2 0x1dc0b782890486 0x1c4457883d0c22) (w 0xa7436c805d00f2 0x8400f80510126 0x145c74a80e080d3 0x1a40bc85570a26))))))) (q (q (q (q (q (q (w 0x4bc04540698042 0x217445e883d0036 0x144010855900ba 0x1fd200dc079003e) (w 0x68445f8d9f1312 0x8413d871b0036 0x1a4000801f00a2 0x1d7a00dc01f0082)) (q (w 0x267c2ab85df0732 0x11440d8855906ae 0x1c6028808480d3 0x17441e8b4f0c21) (w 0x1b6403481a11d72 0x14400d8071053a 0x68458b8021003e 0x11440288eb900d2))) (q (q (w 0x5ca034c0210036 0x1a8c0008ced1eee 0xa7436c801b1582 0x1c603c801f00d2) (w 0x1c4454843d115d 0x7c034829d0db2 0x2b0458b40698042 0x114403c806902f2)) (q (w 0x28200dc0210036 0x8415c8193019e 0x3a02034c0510036 0x4cc515855901ca) (w 0x17445e88b3107a 0xac43b886db0faa 0x14414e827b048a 0x6c2fb8021003e)))) (q (q (q (w 0x74c2c1405d80d2 0xd6c38683d50636 0x3bc1fe839b1592 0xe940228077003a) (w 0x47441e87f51032 0x10b445d885d117a 0xa3c15886d90f1e 0x7c0288093053a)) (q (w 0x840d0819f0bee 0x10400d806900ba 0x7c0364045803e 0x14fc29e405d8042) (w 0x22cc457829d0ee2 0x144010801f117a 0x6c02e85f7008a 0x176022801f061e))) (q (q (w 0x1a602e8b270041 0x49c1a383f3199d 0x1c60d885590aae 0x22a4459816f0af5) (w 0x1c400f806900eb 0x144010801b00ba 0x14600f80410126 0x5e40d0804500e9)) (q (w 0x8400f801b00a2 0x139200dc01f115a 0x18fc1b140218396 0x121c24a8726808b) (w 0x146219833900be 0x189c20e8e6b0a61 0x364202ec28f152a 0xa24000405f86e2))))) (q (q (q (q (w 0x1c6115800080d3 0x203ac0970001 0x764000407983be 0x206129899480f7) (w 0x2041c26b0001 0x94c11a4085850e 0x2261148000810f 0x272045c2830001)) (q (w 0x98c000409184a6 0x25e14280008127 0x204cc2610001 0x2264000409d9622) (w 0x2866258000813f 0x2053c1970001 0x34bc00040b19aca 0x30e57d8000816b))) (q (q (w 0x2062c9d10001 0xcc00040c79cb2 0x3366cc80008067 0x2069cc3f0001) (w 0x3c3c00040db9d86 0x3861298f6e81bb 0x2072c43f0001 0x94c4c640ef84da)) (q (w 0x3e6505800081e3 0x192081c6610001 0xa8c000406584a6 0x41e4c98000820b) (w 0x2084c76d0001 0x37f40004115855e 0xbe129802e822f 0x387208cc2cb0001)))) (q (q (q (w 0x2694000411d84a6 0x4865e78000823f 0x2091c2d10001 0x211400041278986) (w 0x4be1398000825b 0x2099c3450001 0x20dc000413589b6 0x4f62d680008273)) (q (w 0x204ac0950001 0x79400041438fd6 0x556784800082a7 0x3fa0abc5b70001) (w 0x215c00040ff84a6 0x186030800082c3 0x20b4c58f0001 0x46c000416b9386))) (q (q (w 0x5d615980008237 0x20becd770001 0x53c00041818402 0x600b8000829f) (w 0x5e2b9856d0c45 0xef47038ba70119 0xef41ac844e811b 0x92a0c7c67105aa)) (q (w 0x34741fd419396aa 0xfe01f8e80832f 0x241c42187a9122d 0x6b617d801a8353) (w 0xc4406a84dd0665 0x50c2eb801b062a 0x6c600d80710446 0x6d600d8ac90075)))))) (q (q (q (q (q (w 0x4f408483c307d1 0x22c04180d300f6 0x1c41f8858d1c72 0x6c40da801b0286) (w 0x1d40d9407b803e 0xef40a782c9031a 0x40400d8071012a 0x6c1de818d0446)) (q (w 0x2640918aea8203 0x16ec197809300d2 0x358204cc01b0442 0xc445ed81098962) (w 0x26600d80990ad2 0xffc1c184dd0d5d 0xcfc1bc8075024e 0x48e00d80890296))) (q (q (w 0x395a093c07b0131 0x1e2c2e284ed0742 0x157c4b4896b0bb6 0x42c14f842b00ba) (w 0x2a541548b0f0292 0xcfa09ec01b051e 0xd6c1ff8b0100ea 0x157c2988bc70742)) (q (w 0x22410782a9136e 0x176c17341b18036 0x25fa0d8c1b112d6 0x23120dcc9690192) (w 0x6e40d888b10fe2 0x22fc10782450ef2 0x35c1b2813d0d52 0x26b20d8c1c9041e)))) (q (q (q (w 0xaa4587855f0812 0x25da0e7c8bf1ce6 0x73c1b241d18372 0x6c60d8820f01ae) (w 0x74e4a187d10611 0x20c1d182750219 0x20e2f081cd1726 0x18fc571888f0d51)) (q (w 0x184041896b0bb6 0x2aa4215410d8036 0x9143ea87ab021a 0xa3c54a82a9136e) (w 0x223c00d410d8036 0x2ec027821c83ab 0x9a403b8173042e 0x73401282750476))) (q (q (w 0x16642f08bc70b0e 0x1bf412287ab0abe 0x6b415489b704f6 0x260c45f81cf1ce6) (w 0x4340ea86a902fe 0x49c0d880d706ca 0x324462402580f6 0x1ec06b80bb9176)) (q (w 0x6c01286670076 0x60c1800080f7 0x20ea03dc07b0711 0x20f43738489015e) (w 0x1ec10781d5118a 0x1de433388b10076 0x941b28001048a 0x39c00d40258036))))) (q (q (q (q (w 0x2be18a801a80f7 0x6a073c1d31289 0x89c00d410d8556 0x5fe117801a824f) (w 0x6a038c0710035 0x53400d415d82ba 0x52e0a5801a829b 0x6a0a4c1490035)) (q (w 0x51400d4183861a 0x5060a0801a828b 0x6a0d8c3110035 0xc4c00d41cd862e) (w 0x7660d682a483a7 0x6a0edc2210035 0x2ad400d40898112 0x77e164801a83bb))) (q (q (w 0x6a0f2cc9b0035 0x2f6c00d41ed961a 0x286050801a83e3 0x6a0d6c1ad0439) (w 0x2d400d40b18162 0x7ce195801a816b 0x6a061c0c30035 0x35f400d40c5818a)) (q (w 0x346068801a8403 0x6a031c0630035 0x34c00d420599e2 0x396072801a81a7) (w 0x6a077c0ef0035 0x12bc00d4211845a 0x8661cf801a842b 0x6a083c1070035)))) (q (q (q (w 0x45c00d421b885e 0x8763a0801a822f 0x6a08cc1190035 0xe0c00d422187e2) (w 0x8a6387801a844f 0x6a0c6c18d0035 0x131400d422b9a4a 0x8be559801a845b)) (q (w 0x6a118c5230035 0x163400d42358b12 0x25604a801a8477 0x6a0a1c1430035) (w 0x42c00d415382a6 0xee01d801a8217 0x6a0abc1570035 0x18400d40ff81fe))) (q (q (w 0x80e101801a80c3 0x6a0b5c16b0035 0x46c00d40198032 0x5d60ba801a8237) (w 0x6a0ebc1d70035 0x89400d423f9602 0x27604e81048037 0x2f405f83d50c4d)) (q (w 0x2fe01281b4817b 0x8d407780a70259 0x8b2072c14901ca 0x8960b5815d03c2) (w 0x230c46287f11079 0x39456488b10487 0x94122877906ca 0x960128b5d017e)))))))) (q (q (q (q (q (q (w 0x1d1a04bc0970269 0x10240d44025804a 0x960208024817f 0x92072c00106c9) (w 0x2140964025803e 0x1d454f8212825b 0x22c451384fa826b 0x231472186208353)) (q (w 0x304c6eb424b87aa 0x29fc1768ed084a3 0xdcc609806b0066 0x2240a5833f1bf2) (w 0x47a019c0250426 0xcc11b811f9092 0x9ec37e80250236 0x4a4044814b067e))) (q (q (w 0x9ec37e811e8067 0x9408d803304a2 0x4a4044814b067e 0x51a019c1d300e2) (w 0x47e03a83f916aa 0x47c129c1590351 0x10740f081cb067e 0xcc5648089045a)) (q (w 0x5420f0c0710ace 0x47c00481cb021e 0x2e7a087cac9025a 0x8dc04286130d4e) (w 0x25c6eb40858222 0x544042837f051a 0x2b2445881a9083a 0x1d9c12287790292)))) (q (q (q (w 0x52c19f810f053a 0x159c019808903c2 0x22d403880250236 0x11ec1f981688067) (w 0xf1c09982131a86 0x364086820503da 0x224012816b1882 0x21603880330306)) (q (w 0x1c04bc0db0345 0x2160198025010a 0xf1c564841d04a5 0x2140ae80ef025a) (w 0x1c404480330306 0x304c0694033804a 0xcc01280af010b 0x34e0bc82d68067))) (q (q (w 0x86a019c0250066 0x2160128071010a 0xd4c5588c130c25 0x199c08d87b70326) (w 0x3be0128033010a 0x16bc233843b028d 0x1c56186150206 0x28424683c7086e)) (q (w 0x946098b5d0cce 0x40e04280ef0066 0x217c1b082db0301 0x15ac45d88bd115e) (w 0x40c094814d0296 0x945ae86671162 0x39404280ef0066 0x302012c01f0066))))) (q (q (q (q (w 0x2b440aa4033821a 0x86c04c408580ea 0x17c06485c881cb 0xb7c7cc8fb480bf) (w 0x26cc02f83c90466 0x224440740ef83a2 0x8cc3d3841b00be 0x43411b80ef163e)) (q (w 0x9143ea808502d6 0x35c0e880e703b6 0x74c14f842b041e 0x88c0a1828f152a) (w 0x9d403480fc81df 0x7440e9829f01de 0x83c073802501ae 0x203a077c2230286))) (q (q (w 0x3ba07ecf270f4e 0xbcc11b40ef81ca 0x17c4c8410385de 0x74416f83c90206) (w 0x106c07e405f841e 0x17c1978069117e 0x9143ea80d703a2 0x50c10780e703b6)) (q (w 0x176c3bb405f8446 0x3ba07ec93312d6 0x50c0e740ef8392 0x50c07380d70446) (w 0x39410780ef0446 0x20e04180fc81cb 0x6d4072c0e5015d 0x22c042817481df)))) (q (q (q (w 0x3940ed8235046e 0x14412640fd815e 0x3bc122877901ca 0x14602080fd004a) (w 0x2bc107807105b9 0x9407780fd00a2 0x17c038809880a3 0xeb40b5405f804a)) (q (w 0x2b1c243825e81cb 0x15b402140ef9592 0x170c56388b3075e 0x176c56487bb0b8a) (w 0x5cc15880ef003a 0x2c3c13d86fd041e 0x14409480250552 0x230c03880d700be))) (q (q (w 0x2c2021c041117e 0x50c2eb8219045e 0x20c45f405f8446 0x1eac03080d70132) (w 0x17c15489b7048a 0x27202fc0250086 0x1bf411d82211092 0x144094805f04f6)) (q (w 0x10e3f381c90086 0x22ec4598749115d 0x17e57280c280a3 0x20e0f881090361) (w 0x22ca021c0431169 0x22c414e87711522 0x21741c388be8133 0x5cc02680f501ee)))))) (q (q (q (q (w 0x1bf4458809902e2 0x284061404d84f6 0x1ec021409980be 0x53c1d18aa0813b) (w 0x3245b3820f0742 0x24cc49a893d0abe 0x50c1548b0f126e 0x1c841dc40b18446)) (q (w 0x11fc16081d9074e 0x168c5b38621090a 0x22f41ea88c5008e 0x22ec2128137117e) (w 0x199c458859f009a 0xaa458783e70162 0x88c0a1828f152a 0x2d7404e8043004a))) (q (q (w 0x3e941a440258086 0x401287e6813b 0x88c0a140018086 0xd92012cb5d00f6) (w 0x304c30a40018002 0x1852021c5d102c2 0x1c4058cc1301f2 0x88c04c40c38002)) (q (w 0x83c18488ba8133 0x35c30980b50bb2 0x40618c13036a 0x304c1bb806a81df) (w 0x30c07780010236 0x304c08a806a8187 0xff439e819681df 0x46c07780c281eb)))) (q (q (w 0x3d2000c01f0002 0x5b41db40c38abe 0x3de23883ef1902 0x85a07cc4f508e1) (w 0xff423d807701da 0x8a4132829306da 0x84c0008439047e 0x3f609a80af02d6)) (q (w 0x40e28a838509cd 0x41608280a711c9 0x107400081030495 0x1c41e3828f152a) (w 0x28607e80a1015e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126458871169070),(1,14564114547),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,203417369485362),(12,8117387135535851716723),(13,11611119755),(15,183),(16,990912328840200306),(18,1121528264383053870),(20,596758736424455115553405264077),(23,1035927981061693487),(25,626472622134709622219012726899),(26,123155772538913),(27,9298226494918054428844),(29,2072790),(31,68010157991104160961011735),(32,1490977),(33,72846451637448222589665326),(34,2535600816706715727049574304145440),(35,9298167919527810760736),(36,7600495455916540559382),(38,39881261968734419433389884594557550618),(39,58830448975883),(40,896338109720951417928390893610),(41,287),(42,91282754637794183448182798),(43,8265105228602035347534),(44,71636492556932600411832456),(45,14698537099),(46,66194370739048437453832234),(47,8670987648019868114990),(48,1117006518450847790),(49,119860391919772),(50,70730241085224981237751855),(51,846825948315481241548315213846),(52,11879456814),(53,16174743598),(54,15100985501),(55,2332729673507765141262236760932374),(56,15771983918),(57,235847391854606),(58,113809051148334),(60,127004801294382),(61,2072825),(62,43433863675930),(63,12148170928),(64,770194710715220015),(65,76473413581723055791882355),(66,113811265740846),(67,1053936882281431087),(68,11476754478),(69,11879653422),(70,9298240006267967594703),(71,79724190687278),(72,927820147581829167),(73,97318255845422),(74,1035941725963640878),(75,8892150397076274831406),(76,8671005662418377269294),(78,623994323983120703967422169130),(79,8486322022506594091054),(80,5030607100319532320406720831930400),(81,4192877687674215226488315869319515269698920536),(82,963870386016223246),(83,98967925874734),(84,16107962512),(85,963870386017132576),(86,343044507239979076405511127419818387103776),(87,1392794),(88,1085493966248689710),(89,1013430876867494082),(90,106664440447022),(92,517972787999858726),(93,76170812957713906084438058),(94,111834272426507672301527059),(95,623989487246491259822064468000),(96,76473708756678420748140659),(97,7261726632733512483762764874866791),(98,129203757498414),(99,1085460978416599086),(100,4612203994514123972650),(102,128104447197230),(103,123709488119965),(104,1237139),(105,16173613089),(107,1917034),(109,132503299317806),(110,932338592495231022),(111,581898014790249665552722427926),(112,1080963428250681391),(113,15100813336),(114,7933032303482077593646),(115,623994323983120713863026966570),(116,127005808066583),(117,13824811023),(119,136905372303406),(120,8633846428353745231919),(122,886441239347352598115571785826),(123,2121187849671884063057122324511802132181349171503533654039),(124,4243188036150669582362),(125,132503232192683),(127,9335137997462036176943),(128,1058472370967797806),(130,810742500457242670),(131,1058470171877015598),(132,626470204061475276895525421171),(133,14698299549),(134,12148170899),(137,3394610782210772647950),(139,129758144512046),(140,9335133463625369280558),(141,1085493966248714286),(142,1053939631060500527),(143,569518614656060167882076643374),(144,1040445324785672238),(145,344405636910489402480220668778805180915758),(147,15772000427),(149,963870386016223258),(151,62569069307995462026018862),(153,1085466478256726062),(156,127007485648942),(157,2150183033501095941553142800908315),(158,41875712499088505114653697619618783274),(159,132502493855897),(160,10537361555),(161,1135039063265132590),(162,10537361547),(163,116561924391106),(164,14698127515),(165,14698111123),(166,14698111115),(168,1099002567986659442),(169,1135036314149830702),(171,11610775598),(172,343),(173,1139534415615557826),(174,873796743262683250),(176,72846525437937515333238830),(177,16174710961),(179,1013429227600052418),(181,873792345753042990),(183,113261912653839),(185,157232310468622),(186,873782999098736686),(187,15705333875),(189,8670956116774760235165),(190,132506721787950),(191,15771984011),(192,1085458779393286190),(193,12013887643),(194,9335137978771412787357),(195,67707889196797712646012950),(196,995414828553617550),(197,98968060395688),(198,129207784521774),(199,71032915311551844401561715),(206,8892344067256636088465),(209,819754100241612915),(210,166029410197518),(211,15100985372),(214,1697298636805591089158),(215,873792345753075846),(216,1458346),(217,124804368777350),(218,2072690),(219,74961702670694278170476705),(220,623996741686690534649171370026),(221,76171182131329593450250374),(222,873797843311214726),(225,1693419988130267224),(227,1693419988130267192),(228,33),(229,120410819158130),(230,11946770586),(233,1458330),(234,14698234013),(235,2072807),(237,11611234350),(238,12416622746),(239,120410080436338),(241,108206498447123605403295782),(242,15772000410),(243,1013416579323601041),(244,950359589014364275),(246,120960977617043),(247,1360118426701742121),(248,1392787),(249,833265996957630579),(252,14161436786),(253,1139543211977171159),(254,124807925784691),(256,120960977617053),(257,128654807236655),(259,594277110627219172277757411350),(264,981883686357368988),(265,1117019165787865203),(266,101717040775283),(267,2147663886),(268,100067639115891),(269,15771844654),(270,128657558978707),(271,9150593986733437321306),(273,15436898419),(274,4584366846801696243785426157846574),(275,8855504637148823732339),(277,132506923581613),(280,119858177212559),(281,53332488683552),(282,12147966066),(283,98967590625448),(285,12148097138),(288,4237642504136466491770432380115204790121078818),(289,871585959133948236627526213664),(290,413),(293,916151800548456154392152662098),(295,130302598029450),(296,623996742093032377854180261934),(312,96768164479022),(317,432),(327,420),(328,416),(329,1013431426891710658),(331,67706487482978478020763681),(334,428),(340,424),(344,2147696662),(348,136904298741917),(350,12080996512),(353,1139534413803233425),(359,8892285518812213018793),(363,16174546990),(368,101716369547399),(372,132506654679086),(389,72846451646454874437771458),(391,131955221250192),(396,9335110970919289020610),(397,517972787932479526),(409,9335043393282626437235),(411,544988887400054809),(413,4612231007314721300512),(415,9799024774),(416,1139547061005746291),(417,579425459663930110096941596806),(423,12013887648),(427,1121520016971808928),(434,1835104),(435,31133086873890274567987214),(436,43433863675926),(442,8560329705973458714759),(446,463918595677175822),(448,1035941177416278150),(452,1966192),(457,1013430327178756290),(462,1841990940500246534),(466,1288055334098911249),(468,856725237389638863760793460762),(469,70730204047595803461214287),(470,118211392626734),(477,1837523629186318408),(479,8080218893171848118294),(480,6826088033725415800972),(483,8634062630277010899082),(490,1053968768856645731),(493,309519165997517732022256468002),(496,255045873156951779398740230154),(501,299616249814161661051059585053),(508,113812943519879),(513,139104395567219),(515,132501688033359),(523,299611715936415142285970522137),(532,104580385413383375624757335),(533,7505115550093174195750185911320626),(534,123709420740631),(541,1067473522573025395),(550,871580820129416288927610495008),(552,123709756555417),(555,69823768112993932202819778),(562,7933054828629255012494),(564,76171477306278366437564558),(566,1540279456911474710),(568,517964540790104090),(576,76171182131347190535807123),(615,7895909108658951888924),(616,1558296054712647754),(618,1558296054712582170),(637,103371644007166285533864018),(659,50029926785038),(669,6826088033726422458510),(674,12987052816778924843040),(679,8265069139324829958166),(688,194620672491619),(691,15705358563),(693,927841588460388378),(723,15053083657681976754216),(729,130304208887976),(730,1117024664621465800),(732,1117020816129196200),(741,4612167953620597448730),(745,15503933530),(750,76171477306278366437540040),(766,563003285641076761),(792,100067639132328),(800,74962293200719308108980422),(834,100065222729807),(850,117270416639030957860732957),(852,1277980),(873,1012671526458540489583735668770),(874,139104395993293),(876,3514655),(879,30225248653401504820248600),(882,123159128227984),(894,3547423),(895,1540297598853333017),(896,3187043),(907,3481903),(913,123155504037921),(921,14020088512500852293692),(931,131956429406390),(947,3514711),(952,3514715),(957,309521584070576447957808676896),(959,3514721),(965,563016481593196636),(967,3449191),(978,8892384605702140387535),(979,114852565094406983399596124),(980,563003285641101341),(993,563003285842886688),(1008,139104060350645),(1011,131955221250145),(1020,86446092011554648097153052),(1035,131953610326113),(1053,131956429209744),(1060,157239759601690),(1071,100065357152390),(1076,36574286124867380379582496),(1080,1892466),(1083,132505983885488),(1085,4612231017211802509372),(1093,981868283596857368),(1096,11342651537),(1146,123155772473377),(1183,136900540366993),(1220,1360149213027319825),(1229,3449209),(1243,3481959),(1246,544999334170386520),(1247,1058466873409683663),(1254,129206509478030),(1255,118211392708743),(1271,1771099123350495248398),(1274,15101296793),(1292,3449175),(1299,1117015867252981849),(1325,16174653600),(1337,1008926173768187931),(1345,1135030266030686301),(1348,16174678121),(1354,3449203),(1359,118211392684167),(1368,1135037413930401964),(1376,16174547089),(1380,1761394),(1384,113810661818503),(1385,13651153631026661179442),(1394,129207784136843),(1402,128657693171867),(1415,3481963),(1417,3416427),(1419,85772108693537),(1426,12148015257),(1432,11611144337),(1446,100065222189071),(1448,120410617782426),(1449,1288077324331466777),(1450,1035948325181448397),(1452,15101296785),(1454,2039922),(1455,100062068416537),(1457,12765709902292852490266),(1459,13356005721448725102666),(1461,12349317273),(1473,1139539913509298381),(1481,93469629595694),(1488,16711590064),(1489,1053962173465329862),(1496,134705275699413),(1501,11611086993),(1502,15101264025),(1505,130307229155533),(1523,131953610326095),(1533,12416549017),(1536,12765709907790410670109),(1543,1288079527045734425),(1545,16174686254),(1546,1441849),(1551,12349317265),(1566,9298240006267967471818),(1568,873796744135131270),(1577,86447494243329625943932975),(1578,120960977551387),(1591,16175136913),(1616,1135039612953878729),(1620,136901010129049),(1622,16174743725),(1630,128106997817486),(1643,1049465171377447046),(1654,113259361722383),(1663,127007486197961),(1665,15100879001),(1679,139104396075184),(1693,15101264017),(1698,13872496542763753201720),(1699,1035929631335964806),(1722,16711549097),(1733,16711393433),(1736,1117015867252736089),(1741,8634058125027780444298),(1744,9298167934925336166493),(1751,113261911859215),(1771,623996742093032377854448730280),(1794,1035945026109628550),(1795,129207314800775),(1799,9298244509317503254700),(1815,37783396492986990186438681),(1825,1116992771535577203),(1830,1117010367547113561),(1847,16175128745),(1848,123706870669465),(1856,117659959230487),(1880,1067482318196007054),(1895,15100977305),(1898,16711590048),(1903,71032989121046137846489222),(1952,119857237680263),(1968,1139544862251368629),(1995,136900540342417),(1996,101166882201745),(2011,16174522513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574537 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8207ec3f9028d 0x47c11240218a22 0x40405785671592 0x86000802100b6) (w 0x732080c0890449 0x404057410383f2 0x406050821b0ace 0xa7423e876709f5)) (q (w 0xf1c20e85150aa6 0x41611a8104821f 0x446050810103b6 0x11f41878e0f0aa5) (w 0x24c047815909f6 0x76c1e3841d0222 0x86c0808005021e 0x2840108ac91162))) (q (q (w 0x141e381030002 0x284010821b0202 0x1ac104817c800b 0x74c0868119046e) (w 0x11dc2a9402183b6 0x1ae6cd83fd02b6 0x2cc5d1836d02b5 0x84072408f8daa)) (q (w 0xcc0e940218426 0x11ec70282ce8067 0x36462082370266 0x84c0b381d3021a) (w 0x86c0b580330daa 0xce04481db0002 0x74a050c10903a5 0xcc00380a1012e)))) (q (q (q (w 0x860ed821b0042 0x9c2019c5271165 0x24d204bc32f1a8e 0x286499893d0192) (w 0x2a5445884250495 0x1dc29340b3851e 0x33c04586a9012e 0x74c08682370002)) (q (w 0x5ac1c480a10166 0x86c01081db041e 0x3a040334097800a 0x3b3c05340679162) (w 0xff41ad837900ce 0x1d9c04b8075010a 0x19e0008005053a 0x184c66b80291561))) (q (q (w 0x190403a80930c2a 0x1410d806708d2 0xa601081db0002 0x332033c06917cd) (w 0x9440d086150136 0x9c2034c2d71826 0x21630a8dd703fe 0x2240ed8069012d)) (q (w 0x410d80290042 0x25e0ee832e80d3 0x68a04dc0a1126d 0x19c00381d300fe) (w 0x19e10d820f013a 0x21403b80331079 0x19c16b8c130332 0x76c010802900d2))))) (q (q (q (q (w 0x1600080050436 0x2ba010cad101b9 0xa60ba8005800a 0xa40828ac90155) (w 0x8d411b808b1ce2 0x160ed80050002 0x5cc4598131034d 0x22ba014c29d0db2)) (q (w 0x22f441e88c51802 0x2ba019c8b300da 0x10ec1134005800a 0x1c428a86af0246) (w 0x22f405d88be80cf 0x14000806700d3 0x1aa033c071041e 0x84c424808900e2))) (q (q (w 0x1b6400281290002 0x1a2033c067053a 0x19e033820f00e2 0x154c04988770bb9) (w 0x19043d2846906da 0xeb40b5814b011e 0x1c400080670426 0xc5e14067800a)) (q (w 0x1a428a86af044e 0x1dc609808480d7 0x1fe14e86d902e6 0x4035821303f6) (w 0x140ed820f0252 0x14445e408580e2 0x19c1548b0f010a 0x84a028c20f00e2)))) (q (q (q (w 0x154a033c0010632 0x50c0b082130616 0x175c08b84dd00ce 0x6c2033c2230002) (w 0x52c00085150666 0x22fa042c00500a2 0x230c45e88c510f6 0x1ac02581ad047a)) (q (w 0x5cc15880bd003a 0xa7436c81290002 0x144033828f152a 0x1fa00ec005010a) (w 0x19c042801d0236 0x7602880050252 0xa72010c021013d 0x4a4010807700e6))) (q (q (w 0x144025c0050043 0x1440ab808280cf 0x1ae00e80670132 0xa743b880330001) (w 0x1ac00e80670132 0x1dc063816e803b 0xa7436c812902e6 0x140288067003a)) (q (w 0x54a028c1b5003b 0x144094817300ee 0xd0a028c053000a 0x5cc03b806d1e82) (w 0x542029c0950252 0x3f428881cb1762 0x2b245aa816b00ea 0x1440c185670296)))))) (q (q (q (q (q (w 0x19e0008005003a 0x1b640008ac900a5 0x1400e8067053a 0x2b22025c04b00a2) (w 0xac0624053803a 0xfc1584027804e 0x2b24094802b8ad6 0x4002801d0096)) (q (w 0x3a041618032803b 0xa743b8856b0562 0x14400e8053007f 0x400281290096) (w 0x10c01240058392 0x76111800500e2 0x76c03d80ef00d1 0x7600e8005041e))) (q (q (w 0x10e0028b5d015e 0xd5c333819f0255 0x10c0948001000a 0x9605880248097) (w 0x86021801d0041 0x40108667007d 0x7402580250252 0x145ae80050086)) (q (w 0x1610780ae8003 0x600f81c90001 0x2e4a00ec1b912e1 0xa7436c817300ee) (w 0x109427288b28043 0x1e9c56984ed083a 0x230c45f88bd118a 0x91414787d5152a)))) (q (q (q (w 0x22c40eb81d3053e 0x21c403880010ce2 0x74a012c0af0002 0x4737823701b6) (w 0x22d2012c1db004a 0x14243bd40438486 0x231441e8a27116a 0xeac457404b9186)) (q (w 0x4c42e54051918a 0x231445788b3107a 0x16ac1ba4053917a 0x9601280ae80cf) (w 0xd92035c1d70001 0x3b3c095404d809a 0x13fc238404d809a 0x52c1f3804c80e7))) (q (q (w 0x4338813902d6 0x22ca026c0250252 0x30435488c500e6 0x5ac0a58141009a) (w 0x433888b10272 0x1c401281db0252 0x19c40158746809b 0x13409480010057)) (q (w 0x19c40004073804a 0x1d41d488b080eb 0xa743b8807300f7 0x1c40128129009a) (w 0x6042b5404d8392 0x52c0b580790272 0x13401281290002 0x20f407c88b480e7))))) (q (q (q (q (w 0xda03fc8b10ba6 0x304c30a86130b16 0x1c40ed806b0002 0x1e40334037809a) (w 0x40a0818502d6 0x4a401f807e80cf 0x19c4174823700ce 0x1340ed8001006e)) (q (w 0x1cc012807102ee 0x1d402888b0807f 0x1c40398037007e 0xe201bc04d01a6) (w 0x1b64076817300ee 0x21c201cc29d0562 0x63201bc001006e 0xef40a5814d0366))) (q (q (w 0x5140de8218807f 0x7f41ff404d8282 0x7c41188063025e 0xfc02681070362) (w 0xdc01280010242 0x40eb81ba807f 0x136012814d0296 0x9c5c980310071)) (q (w 0x4a4000804d00f2 0x82013c037004a 0x9c02f81290b22 0x40128037007e) (w 0x9e090885e8043 0x40a5814d0056 0xae01b80250252 0x9e0a08145004d)))) (q (q (q (w 0x22cc2ed84ff0f15 0x1aa445f88bd118a 0x4030802700d6 0xac0108037004a) (w 0x94094807a804f 0x9c14e87710056 0xdc05a40218042 0x21c402080211826)) (q (w 0x199400086730002 0x1b4c0e340018002 0x105413c86090776 0x22fc4618443081e) (w 0xdb40d2825b028e 0xb7c1fd83f500ee 0xec14a88b5065e 0x1c5c12287c503d6))) (q (q (w 0xa3c54a80170552 0x2041fd40218002 0x83c0008021004b 0x840d080248043) (w 0xcba010c001000e 0x65414a824f0782 0x1c5c6768054804b 0x24401280278552)) (q (w 0x21c2e685f10042 0x41a085b30492 0x199c0068007041e 0xec1a7829f0346) (w 0x13fc459402183a6 0x74a012c8c30e66 0x205c073402b8346 0xde0ca82bc8063))))))) (q (q (q (q (q (q (w 0xcdc10f881307d5 0x1aa44618a83006a 0x4c44888b5006e 0x74c14f8017024e) (w 0xd3a01bc28f152a 0x74c01b80398342 0x90201fc2230902 0x1664249849b07b6)) (q (w 0x1c042b089bd1a8a 0xc9431181ab0d4a 0x314c46180250c7e 0xd3c0cc80e30d52) (w 0xa7c00b883b0712 0x1f5454a803f03a6 0xa3c36c87ab0f8a 0x4c0f5829d048a))) (q (q (w 0x88c2de81270902 0x157c3d3896a804b 0x1f5409e805d1b42 0x2a54215801d048a) (w 0x57a01fc0d7051e 0x1e9c442404d832a 0xfc04d8a8307d6 0x9143ea80e701ae)) (q (w 0x2a54215801d002e 0x13401c86a9051e 0x74c14f81e90196 0x340438247041e) (w 0xc40db82bc802f 0x47404381bf002e 0x4015800d004a 0x3e6200bc021041e)))) (q (q (q (w 0x3404881950a76 0x49c0098295000e 0x22d200ec20f004e 0xe0423d8d91017e) (w 0x2d4429a845506a2 0xdc01a838903da 0x4c448801d000e 0x3441078027024e)) (q (w 0xaf200ec1d303d2 0x5c013801d0342 0xac000820f0042 0x5e010820f00d2) (w 0x29cc26784891115 0x5e40d081870562 0x3e5c448893f1d02 0x2b445a401d9162))) (q (q (w 0xae47408723040e 0x9645880011b16 0x81c21284ff09a1 0x340c58b8e810ff2) (w 0xe840128c531076 0xac003808107f6 0xa7436c8771003a 0x88c04686671162)) (q (w 0x5c010820f0002 0x122003c127046e 0x3a042a7836900ae 0x5e444886671162) (w 0x1c013893f0342 0x83c0008127046e 0x83c0108069002e 0x9240604007815e))))) (q (q (q (q (w 0x3404340178682 0x100c07d81a31a3e 0x1c00080af03a6 0x761058058801b) (w 0x1f145448c15038d 0x231472188c3048a 0x86003800d02c6 0x35d2012c29f03a5)) (q (w 0x8ac013c63102c6 0x191401286228057 0x2a5445b823907c2 0xe742d34025851e) (w 0x974011838b03ea 0x9a011c31b0172 0x2f40278023004a 0x19e4301821702e6))) (q (q (w 0xa7436c88c510ba 0xa3c54a82a90e2e 0x8e45e83d51176 0x8c03b80c31b5d) (w 0xaa44db802b117a 0x400680211176 0x1e0e480070446 0x38412d89cf01d5)) (q (w 0x83c01d832f04ea 0x179420b86de801b 0x7bc22282410bc6 0x16645698d45137a) (w 0x22dc42e88c31c86 0x20f45af85fc8043 0x6840ca8819116a 0x23140108ed50336)))) (q (q (q (w 0x262419f87f5001a 0x83c0bf829f021a 0xaec05781dd03a6 0x9143ea87c50f56) (w 0xa3c54a82a90e2e 0x400388bb117e 0x80c1668f60801b 0x140344021838a)) (q (w 0x1c000800d0042 0xa6c5a6825a800b 0x2bc0ee820f065e 0x25a006c2a90e2e) (w 0xa6c5d0402384ea 0x14011800c804b 0x16e2002c0070002 0x1dc6378025197a))) (q (q (w 0x1b641d281730fea 0x403e829d115e 0x1e0e080050252 0x31bc7db801d0c25) (w 0x18c40b188af0fea 0x1f41d2817300ee 0x88c11580050252 0x414e86d9000e)) (q (w 0x13b45ac88b4800f 0x30f41d084d516c6 0x1fd404689cd1166 0x5cc03b88c5115e) (w 0x1f436c8771074a 0x140948223053a 0x18a003c001000e 0x3610a85d7183e)))))) (q (q (q (q (q (w 0x2b940a58a9f067d 0x3ac43f08340803b 0x199c00e8465001a 0x88c5c180050076) (w 0xe940b987f500ee 0x1f414e88af0db2 0x1400380010252 0x296c6548dd6800f)) (q (w 0x360cd829b027e 0xccc57a83fb01d5 0x7603b80ff01aa 0x8410c8667002d) (w 0x1bf40b9803b003a 0x14094800104f6 0x95c0f14017800e 0x1e3c45f806916ce))) (q (q (w 0xf541488b13051e 0x231403b88bd1176 0x22bc03b801701ea 0xf5445d807d02e6) (w 0x9ec14786fd0f1e 0x400280070252 0x2ba003c1d7000b 0x70a00bc16501e2)) (q (w 0x2fec198401d83ee 0x19c43a38e81085a 0x149c0d3402183ca 0xda409480208047) (w 0x8600088af00fa 0x90c012cbfb16d5 0x4a445a81e50cca 0x22c414e877f00fa)))) (q (q (q (w 0x22bc1b486711d02 0x19c474084510002 0x9e00088af06d2 0x114015c6651185) (w 0x22d430185bd116e 0x9c4598023118a 0x34ec34240218042 0x22bc00187e7116a)) (q (w 0x32b40324023917e 0x87405781f30ce2 0x9c2038052804f 0x9e457807d0252) (w 0x22d465083930065 0x8c14e8771004e 0x140008daf0042 0xaa010c0070006))) (q (q (w 0x8e14e877f089a 0x11c423f813b09a1 0x1f0c212838d081e 0x22dc01188b309e6) (w 0x22c414e877107ce 0x231400280210ce2 0x230a011c5bd000e 0x199440c841d0dfe)) (q (w 0xef422b89f5137e 0x1d9c01188b50852 0x19c4458829d0ee2 0x1c46280050042) (w 0x13b40c880188047 0xefc2a2814901d2 0x1dfc33288c30086 0x22d433888b1053a))))) (q (q (q (q (w 0x1bc20780f68033 0x22cc02384f3084a 0x21742be88b50032 0x1dc436c83e7116e) (w 0x19c445888bf053a 0x29200cc8bd118a 0x6469d8bbd169a 0x1c00088bf0046)) (q (w 0xc00280210ce2 0x21a400e86de8033 0x142419383251336 0x20f402580f30efa) (w 0x289c0bd80df089a 0x199467f88c31c86 0x231445b885d077a 0x7645a86711162))) (q (q (w 0x74459833b0055 0x19c445888c5116a 0x44c0ce8b4c803b 0x38bc09884251032) (w 0x230c41e88b309da 0x1994036818f0aa6 0x22c44628001003a 0x151200ec0030ce2)) (q (w 0x22c445a8a270146 0x10a2011ce431186 0x8c65085530526 0xa743bc87c50ee2) (w 0x180c00e8665048a 0x8433888b10032 0x15f40038003118a 0x752001c01f000a)))) (q (q (q (w 0x23d2002c10b069e 0xa003c179052e 0x665ae80038392 0x21c200ec0031591) (w 0x381c0dd40218006 0x8e00183bd03be 0xd9a013c0030369 0x22bc40c88bb1c9a)) (q (w 0x7445880191b5e 0xae00f80010042 0x2b2420e86ff1161 0x13b441e88b30402) (w 0x126411987a90f86 0x34ea018c28f1432 0x1dc5a684e50312 0x85c20e81291166))) (q (q (w 0x39342368b53181e 0x20f456488b11d02 0x1b6401888b500da 0x2314147829d1432) (w 0x9c00c88191186 0x7c00180010056 0xe8462a402b8392 0x8cc1be807d09da)) (q (w 0x22d40008daf115e 0x289c45880211176 0xc600c80031592 0xc0a68235001d) (w 0x4941cc85b4801f 0x4017802d041a 0xa5405b801f0056 0x66c01e82e10012)))))))) (q (q (q (q (w 0x3c0dd402d8056 0x8d401688910026 0x3e015800303ca 0x27ba009cbbb0055) (w 0xcb410782751b5e 0xc170802d0476 0x7c015819b0002 0x4a400f801310be)) (q (w 0x64007814d0296 0x66c56080270042 0x2c9400340138056 0x1e015819b1122) (w 0x64013800f0292 0x1a007c0130042 0x3e009800f1f6e 0x375a009c01f0e8d))) (q (q (w 0x4c09f8a5b0536 0xac0cd800f0032 0x12007c021004e 0xc2010c02b0322) (w 0x1447a402d803e 0x3e007802d02f2 0x22445988b250421 0x3edc016c02b0336)) (q (w 0x3e0078013005f 0xac0cd80170001 0x3c00f86e48027 0x5e592802a801f) (w 0x3c02d80270045 0x2cc400b80088047 0x26015819b1122 0x15140a484ed0025)))) (q (q (q (w 0xa743bf88c30486 0x7c00c88b1004e 0x7c45a8023003a 0xac0cd80048027) (w 0x160168013000e 0x6c11a818b03a5 0x6ba003c003028a 0x5740e981b10282)) (q (w 0x224400380090006 0x16054802b000a 0x3463780091dbd 0x2b2443880270056) (w 0x20f2003c003001e 0x9c4628a270f52 0xc564801f16ba 0x1c47a80210007))) (q (q (w 0x7c45a80050042 0xe0018364800f 0xac0c88a5b0049 0x23d400280030013) (w 0x14003802f0012 0xc228802a8007 0xac0f3802c800b 0xa2003c0050006)) (q (w 0x1c0008005169a 0x7c0208003003e 0x2001c00b0003 0x5400040058022) (w 0x28003067e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h15 h27 h31 h40 h55 h59 h61 h79 h94 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3909,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1007 82),(R u40 Z2013 40),Z2805⟩,⟨⟨(R u15 Z314 15),Z4013,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1212,Z2226,(R Z3093 u59 59)⟩,⟨⟨(R Z561 u79 79),Z4102,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1455,Z2341,Z3489⟩,⟨(R u15 Z782 15),Z1795,Z2598,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z2067,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z374,Z4030,Z374,Z374⟩,Z1242,Z2253,(R Z3200 u61 61)⟩,⟨⟨Z614,Z4118,Z614,Z614⟩,Z1509,Z2365,Z3553⟩,⟨(R u96 Z823 96),Z1852,Z2664,Z3806⟩⟩,⟨⟨⟨Z185,Z3948,Z185,Z185⟩,(R u18 Z1087 18),Z2115,Z2968⟩,⟨⟨(R u1 Z423 1),(R Z4047 u27 27),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),Z2272,(R u63 Z3272 63)⟩,⟨⟨Z650,Z4134,Z650,Z650⟩,(R u98 (R u65 Z1692 65) 98),(R u63 (R u15 Z2398 15) 63),Z3639⟩,⟨(R u82 Z907 82),Z1894,(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3985,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2170,Z3016⟩,⟨⟨Z491,Z4080,Z491,Z491⟩,Z1410,(R (R Z2323 u111 111) u125 125),Z3384⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,Z1763,Z2511,Z3718⟩,⟨Z964,(R u98 Z1949 98),Z2762,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R u40 Z2019 40),(R u40 Z2878 40)⟩,⟨⟨(R u15 Z320 15),(R Z4017 u27 27),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u96 Z1216 96),Z2230,(R u123 Z3100 123)⟩,⟨⟨Z568,Z4106,Z568,Z568⟩,(R (R Z1471 u31 31) u61 61),Z2345,Z3498⟩,⟨Z790,(R u34 Z1801 34),(R u123 Z2622 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,Z2080,(R u123 Z2940 123)⟩,⟨⟨Z387,(R Z4034 u27 27),Z387,Z387⟩,Z1262,Z2257,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R Z1526 u32 32),Z2370,Z3586⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2678,Z3823⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z2990⟩,⟨⟨(R u65 Z437 65),Z4052,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2276,Z3319⟩,⟨⟨Z654,Z4138,Z654,Z654⟩,(R u98 Z1730 98),Z2435,Z3651⟩,⟨(R u82 Z914 82),Z1903,Z2732,Z3860⟩⟩,⟨⟨⟨Z261,Z3994,Z261,Z261⟩,(R Z1176 u95 95),Z2185,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R Z509 u66 66),Z4085,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 Z1425 96),(R Z2327 u125 125),Z3405⟩,⟨⟨(R Z723 u94 94),Z4156,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1769,Z2538,Z3724⟩,⟨Z969,(R u40 Z1959 40),Z2779,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3918,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1025,(R u40 Z2026 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z333,Z4022,Z333,Z333⟩,(R u96 Z1223 96),Z2236,(R u123 Z3107 123)⟩,⟨⟨Z594,Z4110,Z594,Z594⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2356,Z3524⟩,⟨(R u96 Z815 96),(R u34 Z1813 34),(R u123 Z2635 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1070,Z2091,Z2948⟩,⟨⟨(R Z401 u104 104),(R Z4039 u27 27),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1274,Z2262,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R u15 Z622 15),Z4126,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2377,Z3594⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,Z2691,Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1126 u94 94),(R u98 Z2151 98),Z2998⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1329 82),(R Z2297 u61 61),Z3327⟩,⟨⟨(R Z666 u79 79),Z4144,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u98 Z1736 98),Z2474,Z3683⟩,⟨Z936,(R u34 Z1911 34),(R (R Z2748 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3998,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R Z2196 u59 59),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u15 Z517 15),Z4092,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u96 Z1433 96),Z2331,Z3456⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4160,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,Z1779,(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R u18 Z974 18),(R Z1984 u55 55),Z2787,Z3899⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3923 u27 27),Z88,Z88⟩,Z1038,(R u40 Z2030 40),Z2912⟩,⟨⟨(R Z347 u79 79),Z4026,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1227,Z2242,Z3193⟩,⟨⟨Z606,Z4114,Z606,Z606⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3542⟩,⟨(R u96 Z819 96),(R u98 Z1839 98),Z2652,Z3800⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,Z1076,Z2103,Z2958⟩,⟨⟨(R Z405 u104 104),(R Z4043 u27 27),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1285,Z2268,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z632 15),Z4130,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2388 63),Z3632⟩,⟨(R u82 Z901 82),Z1886,Z2697,Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3981,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3007⟩,⟨⟨(R u65 Z452 65),Z4061,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u123 Z1371 123),Z2307,Z3337⟩,⟨⟨Z701,Z4148,Z701,Z701⟩,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3703⟩,⟨Z949,(R u98 Z1936 98),Z2753,Z3875⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4008,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1186,(R u123 Z2210 123),Z3071⟩,⟨⟨(R Z536 u27 27),Z4098,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1444,Z2336,Z3464⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,Z1790,(R u98 (R u82 Z2586 82) 98),Z3758⟩,⟨(R u82 Z997 82),(R (R Z2007 u104 104) u119 119),Z2795,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3911,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),(R u40 Z2015 40),Z2859⟩,⟨⟨(R u15 Z315 15),Z4014,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u96 Z1213 96),Z2227,(R Z3094 u59 59)⟩,⟨⟨(R Z563 u79 79),Z4103,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1464,Z2342,Z3491⟩,⟨(R u15 Z784 15),Z1796,(R (R Z2615 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,Z2070,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z381,Z4031,Z381,Z381⟩,Z1254,Z2254,(R Z3201 u61 61)⟩,⟨⟨Z615,Z4119,Z615,Z615⟩,Z1510,Z2367,Z3559⟩,⟨(R Z825 u79 79),Z1854,Z2665,Z3809⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3949,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1094 18),Z2117,Z2969⟩,⟨⟨(R u1 Z424 1),(R Z4048 u27 27),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1299 18),Z2273,(R Z3290 u32 32)⟩,⟨⟨Z651,Z4135,Z651,Z651⟩,(R u98 (R u65 Z1694 65) 98),(R u63 Z2399 63),Z3641⟩,⟨(R u82 Z909 82),Z1898,(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3986,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,Z2172,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z492,Z4081,Z492,Z492⟩,Z1414,(R Z2324 u111 111),Z3385⟩,⟨⟨(R Z720 u94 94),Z4153,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1764,Z2513,Z3719⟩,⟨Z965,(R u98 Z1950 98),Z2767,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1012 82),(R u40 Z2020 40),(R Z2881 u55 55)⟩,⟨⟨Z323,Z4018,Z323,Z323⟩,(R u96 Z1217 96),Z2231,(R u123 Z3101 123)⟩,⟨⟨Z573,Z4107,Z573,Z573⟩,(R (R Z1473 u31 31) u61 61),Z2348,Z3500⟩,⟨Z792,(R u34 Z1802 34),(R u123 Z2628 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,Z2083,(R u123 Z2941 123)⟩,⟨⟨Z391,(R Z4036 u27 27),Z391,Z391⟩,Z1267,Z2258,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z619 15),Z4123,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u96 Z1649 96),Z2371,Z3587⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2679,Z3826⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3954,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),(R u34 Z2134 34),Z2991⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),Z2281,Z3321⟩,⟨⟨Z663,Z4139,Z663,Z663⟩,(R u98 Z1731 98),(R u40 Z2446 40),Z3661⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,Z2733,Z3861⟩⟩,⟨⟨⟨Z275,Z3995,Z275,Z275⟩,(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R Z510 u66 66),Z4086,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u96 Z1426 96),(R (R Z2328 u111 111) u125 125),Z3424⟩,⟨⟨(R u15 Z725 15),Z4157,(R u15 Z725 15),(R u15 Z725 15)⟩,Z1770,Z2539,Z3733⟩,⟨Z970,(R u40 Z1962 40),Z2781,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1026,(R u40 Z2027 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z336,Z4023,Z336,Z336⟩,Z1224,Z2239,Z3111⟩,⟨⟨Z596,Z4111,Z596,Z596⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2357,Z3536⟩,⟨Z816,(R u98 Z1827 98),Z2636,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1071,Z2094,(R u123 Z2952 123)⟩,⟨⟨(R Z402 u104 104),(R Z4040 u27 27),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1280,Z2265,(R u63 Z3235 63)⟩,⟨⟨Z628,Z4127,Z628,Z628⟩,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2380,Z3596⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z2692,Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1129,(R u98 Z2152 98),Z3001⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3328⟩,⟨⟨Z671,Z4145,Z671,Z671⟩,(R u98 Z1739 98),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3684⟩,⟨(R Z938 u27 27),(R u40 (R u34 Z1916 34) 40),(R (R Z2750 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3999,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2198,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u15 Z519 15),Z4094,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u96 Z1437 96),Z2332,Z3460⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4161,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,Z1781,(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨(R u18 Z981 18),Z1997,Z2788,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1043,(R u40 Z2031 40),Z2920⟩,⟨⟨(R Z348 u79 79),Z4027,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u96 Z1228 96),Z2243,Z3194⟩,⟨⟨Z607,Z4115,Z607,Z607⟩,Z1506,Z2362,Z3543⟩,⟨(R u96 Z820 96),(R u98 Z1840 98),Z2654,Z3801⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,(R u18 Z1077 18),Z2109,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z417 1),(R Z4044 u27 27),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2269,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z633 15),Z4131,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u34 (R u1 Z1668 1) 34),(R u63 (R u15 Z2392 15) 63),Z3633⟩,⟨(R u82 Z902 82),Z1887,Z2699,Z3839⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3982,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3010⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,(R u123 Z1376 123),Z2309,Z3339⟩,⟨⟨Z702,Z4149,Z702,Z702⟩,Z1746,(R (R Z2487 u104 104) u128 128),Z3704⟩,⟨Z950,(R u98 Z1937 98),Z2755,Z3877⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4009,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1192,(R Z2218 u111 111),Z3085⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,Z1447,Z2337,Z3465⟩,⟨⟨(R u15 Z778 15),Z4165,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1791,(R u98 (R u82 Z2587 82) 98),Z3759⟩,⟨(R u82 Z998 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2799,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3912,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u40 Z2016 40),Z2870⟩,⟨⟨(R u15 Z317 15),Z4015,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1214,Z2228,(R Z3095 u59 59)⟩,⟨⟨(R Z564 u79 79),Z4104,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1469 u31 31) u61 61),Z2343,Z3495⟩,⟨(R u15 Z786 15),Z1799,(R (R Z2616 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1057,Z2076,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z382,Z4032,Z382,Z382⟩,(R Z1256 u27 27),Z2255,(R Z3202 u61 61)⟩,⟨⟨Z616,Z4120,Z616,Z616⟩,Z1519,Z2368,Z3560⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,Z2670,Z3813⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3950,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u34 Z2119 34),Z2972⟩,⟨⟨(R u1 Z426 1),(R Z4049 u27 27),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1303 18),Z2274,Z3317⟩,⟨⟨Z652,Z4136,Z652,Z652⟩,(R u98 (R u65 Z1695 65) 98),(R u63 (R u15 Z2401 15) 63),Z3642⟩,⟨(R u82 Z910 82),Z1900,(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3992,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1161,Z2174,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z497,Z4082,Z497,Z497⟩,(R (R Z1415 u27 27) u32 32),(R (R Z2325 u111 111) u125 125),Z3395⟩,⟨⟨(R Z721 u94 94),Z4154,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1766,Z2525,Z3721⟩,⟨Z966,(R Z1955 u104 104),Z2768,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R u40 Z2021 40),Z2898⟩,⟨⟨Z330,Z4020,Z330,Z330⟩,Z1218,Z2233,(R u123 Z3105 123)⟩,⟨⟨Z575,Z4108,Z575,Z575⟩,Z1490,Z2349,Z3505⟩,⟨Z795,(R u40 (R u34 Z1810 34) 40),(R u123 Z2629 123),Z3786⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,Z2086,(R u123 Z2942 123)⟩,⟨⟨Z396,(R Z4037 u27 27),Z396,Z396⟩,Z1268,Z2259,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z620 15),Z4124,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2374,Z3589⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,Z2680,Z3828⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3955,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z2992⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1323 82),Z2283,Z3323⟩,⟨⟨Z664,Z4140,Z664,Z664⟩,(R u98 Z1732 98),(R u40 Z2450 40),Z3663⟩,⟨Z917,(R u40 (R u34 Z1906 34) 40),Z2736,Z3862⟩⟩,⟨⟨⟨Z287,Z3996,Z287,Z287⟩,(R Z1178 u119 119),(R Z2193 u59 59),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,(R u96 Z1427 96),Z2329,Z3434⟩,⟨⟨(R u15 Z735 15),Z4158,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1777,(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨(R u18 Z971 18),(R u40 Z1965 40),Z2782,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u40 Z2028 40),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z342,Z4024,Z342,Z342⟩,(R u96 Z1225 96),Z2240,(R Z3123 u128 128)⟩,⟨⟨Z599,Z4112,Z599,Z599⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2358,Z3538⟩,⟨(R u96 Z817 96),(R u98 Z1828 98),(R Z2643 u119 119),Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,Z2096,(R u123 Z2953 123)⟩,⟨⟨(R Z403 u104 104),(R Z4041 u27 27),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1282,Z2266,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z630 15),Z4128,(R u15 Z630 15),(R u15 Z630 15)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2381,Z3603⟩,⟨(R u18 Z894 18),Z1880,Z2694,Z3833⟩⟩,⟨⟨⟨Z218,Z3959,Z218,Z218⟩,Z1130,(R u98 Z2154 98),Z3003⟩,⟨⟨(R u65 Z449 65),Z4059,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1337 u94 94),(R Z2300 u61 61),Z3331⟩,⟨⟨Z692,Z4146,Z692,Z692⟩,(R u98 Z1740 98),(R (R Z2484 u111 111) u128 128),Z3686⟩,⟨(R Z941 u27 27),(R u40 (R u34 Z1917 34) 40),(R Z2751 u125 125),Z3873⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4000,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,(R u123 Z2199 123),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u15 Z525 15),Z4095,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u96 Z1438 96),Z2333,Z3462⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z4162,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,Z1782,(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨(R u18 Z983 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2793,(R Z3901 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3926,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,Z2064,Z2922⟩,⟨⟨(R Z352 u79 79),Z4028,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1231,Z2250,(R Z3198 u61 61)⟩,⟨⟨Z611,Z4116,Z611,Z611⟩,Z1507,Z2363,Z3545⟩,⟨Z821,(R u98 Z1841 98),Z2655,Z3803⟩⟩,⟨⟨⟨Z172,(R Z3944 u27 27),Z172,Z172⟩,(R u18 Z1081 18),Z2112,Z2965⟩,⟨⟨(R u1 Z420 1),(R Z4045 u27 27),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1290 18),Z2270,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z634 15),Z4132,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u34 (R u1 Z1669 1) 34),(R u63 Z2394 63),Z3635⟩,⟨(R u82 Z903 82),Z1892,Z2700,Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3983 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),Z3013⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,(R Z1388 u95 95),Z2311,Z3341⟩,⟨⟨Z712,Z4150,Z712,Z712⟩,Z1751,Z2488,Z3706⟩,⟨Z960,(R u98 Z1938 98),Z2757,Z3880⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4010,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1208 u32 32),Z2223,Z3088⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,Z1452,Z2338,Z3467⟩,⟨⟨(R u15 Z779 15),Z4166,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1793,Z2594,Z3760⟩,⟨(R u82 Z999 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2802,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),(R u40 Z2018 40),(R u40 Z2871 40)⟩,⟨⟨(R u15 Z318 15),Z4016,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1215,Z2229,(R Z3096 u59 59)⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,(R (R Z1470 u31 31) u61 61),Z2344,Z3496⟩,⟨Z788,(R u40 (R u34 Z1800 34) 40),(R (R Z2620 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,Z2077,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z385,Z4033,Z385,Z385⟩,(R Z1259 u27 27),Z2256,Z3220⟩,⟨⟨Z617,Z4121,Z617,Z617⟩,Z1520,Z2369,Z3582⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,Z2673,Z3816⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3951,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),(R u34 Z2122 34),Z2978⟩,⟨⟨Z429,Z4051,Z429,Z429⟩,(R u18 Z1306 18),Z2275,Z3318⟩,⟨⟨Z653,Z4137,Z653,Z653⟩,(R u34 (R Z1729 u2 2) 34),(R u63 (R u15 Z2402 15) 63),Z3644⟩,⟨(R u82 Z912 82),Z1901,(R (R Z2726 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨Z249,Z3993,Z249,Z249⟩,Z1167,Z2179,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z507 u66 66),Z4084,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u96 Z1421 96),(R (R Z2326 u111 111) u125 125),Z3397⟩,⟨⟨(R Z722 u94 94),Z4155,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1768,Z2537,Z3722⟩,⟨Z967,Z1958,Z2776,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3917,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u40 Z2025 40),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,(R u96 Z1222 96),Z2235,(R u123 Z3106 123)⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R (R Z1494 u94 94) u95 95),Z2354,Z3521⟩,⟨Z814,(R u40 (R u34 Z1811 34) 40),Z2630,Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,Z2089,Z2947⟩,⟨⟨Z400,(R Z4038 u27 27),Z400,Z400⟩,Z1273,Z2261,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z621 15),Z4125,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2375,Z3591⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2690,Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3956,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),(R u98 Z2148 98),Z2997⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1328 82),Z2285,Z3325⟩,⟨⟨(R Z665 u79 79),Z4142,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u98 Z1735 98),Z2458,Z3670⟩,⟨Z924,(R u34 Z1910 34),(R (R Z2747 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),(R Z2195 u59 59),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u15 Z513 15),Z4091,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u96 Z1432 96),Z2330,Z3451⟩,⟨⟨(R u15 Z746 15),Z4159,(R u15 Z746 15),(R u15 Z746 15)⟩,Z1778,(R u34 (R u18 Z2557 18) 34),Z3737⟩,⟨(R u18 Z972 18),Z1971,Z2783,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3922,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1037,(R u40 Z2029 40),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z345,Z4025,Z345,Z345⟩,(R u96 Z1226 96),Z2241,Z3177⟩,⟨⟨Z605,Z4113,Z605,Z605⟩,(R (R Z1498 u94 94) u125 125),Z2359,Z3540⟩,⟨Z818,(R u98 Z1829 98),Z2647,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,Z2097,(R u123 Z2954 123)⟩,⟨⟨(R Z404 u104 104),(R Z4042 u27 27),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1283,Z2267,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z631 15),Z4129,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2385 63),Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z2695,Z3835⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3960,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,(R u98 Z2157 98),Z3004⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1369,(R Z2302 u61 61),Z3335⟩,⟨⟨Z695,Z4147,Z695,Z695⟩,(R u98 Z1742 98),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3697⟩,⟨Z948,(R u40 (R u34 Z1918 34) 40),(R (R Z2752 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z300,Z4006,Z300,Z300⟩,Z1185,(R u123 Z2204 123),(R u123 Z3068 123)⟩,⟨⟨(R u15 Z530 15),Z4096,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u96 Z1439 96),Z2335,Z3463⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4163,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1789,(R u98 (R u82 Z2583 82) 98),Z3756⟩,⟨(R u18 Z985 18),(R (R Z2006 u104 104) u111 111),Z2794,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3927,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,Z2065,Z2932⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,Z1235,Z2252,(R Z3199 u61 61)⟩,⟨⟨Z612,Z4117,Z612,Z612⟩,Z1508,Z2364,Z3547⟩,⟨(R u96 Z822 96),(R Z1850 u104 104),Z2656,Z3805⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,(R u18 Z1083 18),Z2114,Z2966⟩,⟨⟨(R u1 Z421 1),(R Z4046 u27 27),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1293 18),Z2271,(R u63 Z3270 63)⟩,⟨⟨Z637,Z4133,Z637,Z637⟩,(R u98 (R u65 Z1689 65) 98),(R u63 Z2396 63),Z3637⟩,⟨(R u82 Z906 82),Z1893,Z2710,Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3984 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),Z2166,Z3015⟩,⟨⟨Z489,Z4064,Z489,Z489⟩,Z1394,Z2320,Z3363⟩,⟨⟨(R Z718 u94 94),Z4151,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1754,Z2499,Z3716⟩,⟨Z962,(R u98 Z1948 98),Z2761,Z3881⟩⟩,⟨⟨⟨Z310,Z4012,Z310,Z310⟩,(R u96 Z1210 96),Z2224,(R Z3092 u59 59)⟩,⟨⟨(R Z560 u79 79),Z4101,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1453,Z2339,Z3488⟩,⟨⟨(R u15 Z781 15),Z4167,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1794,Z2597,Z3762⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z2804,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
