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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9663963152) (lf 90119) (lf 90119)) (lf 3825541159) (lf 6241755211) (lf 139104396091597)) (node (node (lf 5301739535) (lf 1597475) (lf 5301739535) (lf 5301739535)) (lf 96768768688270) (lf 7852466261) (lf 66528305946681)) (node (node (lf 5838659591) (lf 126456320278586) (lf 5838659591) (lf 5838659591)) (lf 1396146674501730326) (lf 121510733439131) (lf 3326245)) (node (node (lf 2214813711) (lf 16241279072) (lf 2214813711) (lf 2214813711)) (lf 11953940565911115726914) (lf 1941733) (lf 3440987))) (node (node (node (lf 4764852231) (lf 133050571571216) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 43435743043599) (lf 16175136944)) (node (node (lf 927837190347636870) (lf 15704809578) (lf 927837190347636870) (lf 927837190347636870)) (lf 16174686383) (lf 48934106488855) (lf 16980549869)) (node (node (lf 84122774184073) (lf 1876163) (lf 84122774184073) (lf 84122774184073)) (lf 12416639129) (lf 68725718605853) (lf 3424565)) (node (node (lf 53328528777233) (lf 131956831289446) (lf 53328528777233) (lf 53328528777233)) (lf 56630151012359) (lf 1044962122311188646) (lf 3457383))) (node (node (node (lf 92919001391241) (lf 15369175064) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 7584096333) (lf 1099011914909499570)) (node (node (lf 3422773267) (lf 11677728814) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 53332287348809) (lf 3260675)) (node (node (lf 50031738724379) (lf 13825253454) (lf 50031738724379) (lf 50031738724379)) (lf 12550824091) (lf 995415378645057692) (lf 3506491)) (node (lf 434221) (lf 860233) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 102158438002440724053245970) (lf 9298262528114529304756)) (node (node (lf 99516339626131) (lf 12214640694) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 136903762026649) (lf 3211543)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980025501) (lf 1859683) (lf 3342667)) (node (lf 56628540203047) (lf 58829979607051) (lf 129207784521898) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 5301723143) (lf 14362001443) (lf 5301723143) (lf 5301723143)) (lf 26941189365777) (lf 14832804051) (lf 13872528070709319761976)) (node (node (lf 100615582834835) (lf 136351925076026) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 990912328639266970) (lf 3244331)) (node (node (lf 1288081172622163990) (lf 15436914790) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 1679561) (lf 57731273482279) (lf 3375457))) (node (node (node (lf 9597689991) (lf 10200834072) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 113813011087502) (lf 64329148555315)) (node (node (lf 3288473609) (lf 16241680498) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 12617996333166656897046) (lf 1056863)) (node (node (lf 6789122479188201341064) (lf 15705071722) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622837) (lf 53332555702301) (lf 3473719)) (node (node (lf 10805813393) (lf 131957099724906) (lf 10805813393) (lf 10805813393)) (lf 118211393167559) (lf 62129454243881) (lf 3211625))) (node (node (node (lf 900812294652502150) (lf 133051108442136) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 6510157841) (lf 66528306159669)) (node (node (lf 12013707411) (lf 128654538260526) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3416479)) (node (node (lf 6107127819) (lf 131955220676686) (lf 6107127819) (lf 6107127819)) (lf 1532077) (lf 794719) (lf 3178821)) (node (lf 1417385) (lf 15638012103) (lf 1925227) (lf 3424627))) (node (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 120410819158163) (lf 2040023)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 11363716797751741530132) (lf 1117012018962530456) (lf 3391773)) (node (node (lf 51129237069845) (lf 15369715802) (lf 51129237069845) (lf 51129237069845)) (lf 1515681) (lf 106994141370980030466244642) (lf 3162451)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 62129722712109) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 117657408552976) (lf 1597579) (lf 1597579)) (lf 15637749927) (lf 13758980237) (lf 62129722695729)) (node (node (lf 113809185431691) (lf 786467) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 16443449557) (lf 1121530463204868280)) (node (node (lf 819738705199775878) (lf 14362001475) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136297) (lf 120410617757850) (lf 3440943)) (node (node (lf 1318945) (lf 16108003440) (lf 1318945) (lf 1318945)) (lf 1876173) (lf 1612345298024710182) (lf 3514795))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 90067113590792198824411146) (lf 113813011087502) (lf 1666395641519816754)) (node (node (lf 792713258540826760) (lf 16912769148) (lf 792713258540826760) (lf 792713258540826760)) (lf 16174686353) (lf 14564384979) (lf 8658067553)) (node (node (lf 7969822190145161576584) (lf 16241942642) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150418326558640242840) (lf 105181121517887267174711324) (lf 3211577)) (node (node (lf 319523) (lf 133057014022256) (lf 319523) (lf 319523)) (lf 118211393151111) (lf 66528037642281) (lf 3391851))) (node (node (node (lf 2885804043) (lf 10940022812) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 63227757764691) (lf 68727597867061)) (node (node (lf 14161240211) (lf 138550143057966) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 53332287234073) (lf 3547567)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (lf 16980074677) (lf 6376054863) (lf 3293509)) (node (lf 1876141) (lf 15638012041) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417102) (lf 133605361344659) (lf 1990839)) (node (node (lf 3691192343) (lf 12482797626) (lf 3691192343) (lf 3691192343)) (lf 1482901) (lf 51133398278219) (lf 3408159)) (node (node (lf 10537361557) (lf 133055537627226) (lf 10537361557) (lf 10537361557)) (lf 614467) (lf 8929278099347788546210) (lf 3408215)) (node (lf 100617059360903) (lf 120410416439435) (lf 68727060930637) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 15369109520) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 1695823) (lf 16175169768)) (node (node (lf 113811198697611) (lf 1876131) (lf 113811198697611) (lf 113811198697611)) (lf 11879702697) (lf 9003002018649834406036) (lf 1711438235534524524)) (node (node (lf 1253401) (lf 786499) (lf 1253401) (lf 1253401)) (lf 11511308765289616048152) (lf 68725987057755) (lf 3178801)) (node (node (lf 2214797329) (lf 16644874360) (lf 2214797329) (lf 2214797329)) (lf 47834058006599) (lf 128108608413863) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 117657945423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 7583948873) (lf 16443662547)) (node (node (lf 1812111379) (lf 13087653934) (lf 1812111379) (lf 1812111379)) (lf 63225878454323) (lf 972895731106496662) (lf 3162371)) (node (node (lf 1946378251) (lf 16913031292) (lf 1946378251) (lf 1946378251)) (lf 172627285393434) (lf 121510733389981) (lf 3359035)) (node (node (lf 1368227) (lf 138554706460786) (lf 1368227) (lf 1368227)) (lf 598087) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 5033517067) (lf 10469531676) (lf 5033517067) (lf 5033517067)) (lf 1417387) (lf 50033618214931) (lf 139104664576181)) (node (node (lf 10182981059645284720658) (lf 113261912113206) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929061901273753084066) (lf 119311441764505) (lf 3244303)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 2072757) (lf 53332555800609) (lf 3342663)) (node (lf 30239724216359) (lf 58829979623499) (lf 129207851638955) (lf 3424633))) (node (node (node (lf 1140973579) (lf 12214255651) (lf 1140973579) (lf 1140973579)) (lf 96218744414351) (lf 5973385299) (lf 1117025763931635894)) (node (node (lf 3691175955) (lf 119859250413626) (lf 3691175955) (lf 3691175955)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3522847)) (node (node (lf 14832345237) (lf 1876064) (lf 14832345237) (lf 14832345237)) (lf 1663171) (lf 893029) (lf 3539287)) (node (lf 8486322021408760414342) (lf 8634004080183119200394) (lf 139104396091627) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 7315497035) (lf 139104396091565)) (node (node (lf 3154239499) (lf 1597603) (lf 3154239499) (lf 3154239499)) (lf 96768768655502) (lf 7852499029) (lf 13872528070710125199448)) (node (node (lf 5838921751) (lf 128655343566906) (lf 5838921751) (lf 5838921751)) (lf 1396146124410372118) (lf 121510733373595) (lf 3211559)) (node (node (lf 2214780943) (lf 16643981408) (lf 2214780943) (lf 2214780943)) (lf 1646787) (lf 2007269) (lf 3490139))) (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 12322848423038629232654) (lf 132506990739632)) (node (node (lf 1187857) (lf 16107044899) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 52232641470535) (lf 16980549853)) (node (node (lf 101715094462601) (lf 15435874371) (lf 101715094462601) (lf 101715094462601)) (lf 16711622839) (lf 68725987057749) (lf 3359031)) (node (node (lf 53328528744465) (lf 133056342933606) (lf 53328528744465) (lf 53328528744465)) (lf 56630687883271) (lf 1908841) (lf 3506535))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 6510190609) (lf 2007157)) (node (node (lf 5570256915) (lf 11677769774) (lf 5570256915) (lf 5570256915)) (lf 63225878437907) (lf 66526963769431) (lf 3293443)) (node (node (lf 3959644179) (lf 15369617486) (lf 3959644179) (lf 3959644179)) (lf 12550758555) (lf 1135028616360984732) (lf 3522875)) (node (lf 10773348927599370633250) (lf 598025) (lf 9150666052579048063176) (lf 3482023))) (node (node (node (lf 11476885643) (lf 10469769244) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 102158438020455122562727954) (lf 9298276040562678857908)) (node (node (lf 99516339658901) (lf 15369420854) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 136903761928345) (lf 3375385)) (node (node (lf 981886983818403978) (lf 138552827412566) (lf 981886983818403978) (lf 981886983818403978)) (lf 16979959965) (lf 63229100089443) (lf 3440975)) (node (lf 56628003266567) (lf 99739700883462732043010058) (lf 1941613) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 7315496973) (lf 9298240007367613317292)) (node (node (lf 5301985295) (lf 14362632278) (lf 5301985295) (lf 5301985295)) (lf 62125695688749) (lf 16443416787) (lf 16712114409)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 31339772813337) (lf 120960977617050) (lf 3309867)) (node (node (lf 1288081172622163982) (lf 15704342629) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 1745097) (lf 1612345848116297798) (lf 3408225))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 113813011087502) (lf 64329148424243)) (node (node (lf 82208726765350394861289480) (lf 16643981347) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879653521) (lf 12617996333166656798742) (lf 25636634718)) (node (node (lf 7969714099905612644488) (lf 16107044931) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416524441) (lf 68725987057693) (lf 3506487)) (node (node (lf 10805780625) (lf 133056611369066) (lf 10805780625) (lf 10805780625)) (lf 127007486189767) (lf 66527500755017) (lf 3309929))) (node (node (node (lf 1138699) (lf 136349643374616) (lf 1138699) (lf 1138699)) (lf 8633913991695749628042) (lf 7584096273) (lf 68727329415253)) (node (node (lf 12013723795) (lf 131953073193006) (lf 12013723795) (lf 12013723795)) (lf 102816619602099) (lf 66526963769429) (lf 3449251)) (node (node (lf 6107389979) (lf 133054732320846) (lf 6107389979) (lf 6107389979)) (lf 1532061) (lf 6376087639) (lf 3195205)) (node (lf 1482921) (lf 13490512009) (lf 59930565173291) (lf 3506547))) (node (node (node (lf 9887797121270329483274) (lf 128653330300956) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349415) (lf 133604958691475) (lf 2039991)) (node (node (lf 1677910035) (lf 133053121708086) (lf 1677910035) (lf 1677910035)) (lf 1482931) (lf 1117012018962432152) (lf 3440925)) (node (node (lf 10478164982626875818004) (lf 126458467762266) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1450145) (lf 133606435250403) (lf 3277139)) (node (lf 100617059377319) (lf 129206509478091) (lf 68726792478797) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 119856431841296) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 15906611405) (lf 7584194609)) (node (node (lf 96216999387271) (lf 1335392) (lf 96216999387271) (lf 96216999387271)) (lf 11216124826914660876304) (lf 16443482325) (lf 2072701)) (node (node (lf 963870386017198226) (lf 14362894422) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524279136281) (lf 1810525) (lf 3457327)) (node (node (lf 2214830105) (lf 16241279077) (lf 2214830105) (lf 2214830105)) (lf 1876181) (lf 15638257891) (lf 3539297))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 6510207053) (lf 1666395641519685682)) (node (node (lf 792721505079378056) (lf 100067235512366) (lf 792721505079378056) (lf 792721505079378056)) (lf 1466419) (lf 14564384967) (lf 8658034801)) (node (node (lf 7969822190145161560200) (lf 16643981379) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 139103053766869) (lf 3277113)) (node (node (lf 352291) (lf 136355548954736) (lf 352291) (lf 352291)) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3457387))) (node (node (node (lf 5033287691) (lf 95667980976156) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 63228026200147) (lf 112434676543674628493180980)) (node (node (lf 14161436819) (lf 102266795671606) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 66526963769369) (lf 3383707)) (node (node (lf 102814874558603) (lf 14362083414) (lf 102814874558603) (lf 102814874558603)) (lf 16980074669) (lf 778327) (lf 3342661)) (node (lf 1876149) (lf 1663051) (lf 1630361895557480490) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899384334) (lf 8929206034056162730178) (lf 1892567)) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (lf 2007221) (lf 51133398278171) (lf 3440927)) (node (node (lf 10537361549) (lf 136354072559706) (lf 10537361549) (lf 10537361549)) (lf 680003) (lf 1876069) (lf 3424599)) (node (lf 127005875364007) (lf 129206509461643) (lf 68727060930605) (lf 3408255)))) (node (node (node (node (lf 2617319431) (lf 126453501706256) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 5302214727) (lf 132506990739632)) (node (node (lf 113811198697607) (lf 15435874339) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 1761367) (lf 1711438235534524508)) (node (node (lf 48932092846103) (lf 1597536) (lf 48932092846103) (lf 48932092846103)) (lf 12416639157) (lf 53332555816989) (lf 3162419)) (node (node (lf 6509830169) (lf 16912449637) (lf 6509830169) (lf 6509830169)) (lf 56630687899719) (lf 15504007367) (lf 3342691))) (node (node (node (lf 84122371432583) (lf 119856968712216) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 7584096335) (lf 16309313747)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 63225475784723) (lf 1777753) (lf 3187075)) (node (node (lf 3959660571) (lf 117661569302606) (lf 3959660571) (lf 3959660571)) (lf 172627285327898) (lf 139103053766813) (lf 3391803)) (node (node (lf 1400995) (lf 138555109113976) (lf 1400995) (lf 1400995)) (lf 5973286983) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 13624254603) (lf 13087506460) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 63227757748243) (lf 134706483601589)) (node (node (lf 10182981059645553156114) (lf 117659958689846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8929043885775664726162) (lf 136903762043081) (lf 3490065)) (node (node (lf 120409073868939) (lf 128657222615126) (lf 120409073868939) (lf 120409073868939)) (lf 1417373) (lf 6510321697) (lf 3162443)) (node (lf 56628003282983) (lf 58829979639883) (lf 129758144512202) (lf 3449251))) (node (node (node (lf 25839664226315) (lf 12215148598) (lf 25839664226315) (lf 25839664226315)) (lf 792729753094504590) (lf 6241820755) (lf 2039929)) (node (node (lf 5838659603) (lf 12483035194) (lf 5838659603) (lf 5838659603)) (lf 30239992635415) (lf 12765570287955624935450) (lf 3178789)) (node (node (lf 14832345229) (lf 15435874400) (lf 14832345229) (lf 14832345229)) (lf 1728707) (lf 958565) (lf 3211609)) (node (lf 8486322024707295297670) (lf 8634058123378647646346) (lf 132507057873101) (lf 3539327))))) (node (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 761933) (lf 132507057627309)) (node (node (lf 5301723147) (lf 13825064995) (lf 5301723147) (lf 5301723147)) (lf 96218677297294) (lf 6241820693) (lf 13872528070710125199416)) (node (node (lf 47832446984199) (lf 131953878499386) (lf 47832446984199) (lf 47832446984199)) (lf 12282290327) (lf 120410684874907) (lf 3309863)) (node (node (lf 1812127759) (lf 16912449632) (lf 1812127759) (lf 1812127759)) (lf 1679555) (lf 1892455) (lf 3244381))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 113813078204559) (lf 1990771)) (node (node (lf 2214731791) (lf 16107462768) (lf 2214731791) (lf 2214731791)) (lf 11879686289) (lf 47834326425623) (lf 16980484317)) (node (node (lf 119307280507017) (lf 15436636262) (lf 119307280507017) (lf 119307280507017)) (lf 101717107875993) (lf 53332555767837) (lf 3408183)) (node (node (lf 88521223381137) (lf 136354877866086) (lf 88521223381137) (lf 88521223381137)) (lf 98530627489893313900199942) (lf 66528037642343) (lf 3539303))) (node (node (node (lf 110512261177481) (lf 128653061865496) (lf 110512261177481) (lf 110512261177481)) (lf 8633913991695816810658) (lf 7583932433) (lf 68727597867123)) (node (node (lf 5570453523) (lf 15369355310) (lf 5570453523) (lf 5570453523)) (lf 92484965266054652776169490) (lf 53332287348761) (lf 3326211)) (node (node (lf 6107127827) (lf 126457662455886) (lf 6107127827) (lf 6107127827)) (lf 102816283967642) (lf 6510338139) (lf 3350935)) (node (lf 1384611) (lf 7047159881) (lf 9150634525732254580904) (lf 3359091))) (node (node (node (lf 13624369291) (lf 10469810204) (lf 13624369291) (lf 13624369291)) (lf 1941677) (lf 120410953392339) (lf 2040051)) (node (node (lf 117108525703317) (lf 126456051843126) (lf 117108525703317) (lf 117108525703317)) (lf 3825639445) (lf 1117012018962530504) (lf 3424537)) (node (node (lf 1286173) (lf 14630518874) (lf 1286173) (lf 1286173)) (lf 1135009372759752860) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 56628540137479) (lf 99740291179273090748661770) (lf 68727060930667) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 13087408144) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 14832738507) (lf 1974385)) (node (node (lf 81605370723237347941498886) (lf 14630469667) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189333009) (lf 14295916693) (lf 136905641238745)) (node (node (lf 100615582834823) (lf 13825065027) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136309) (lf 120960977551514) (lf 3359023)) (node (node (lf 1288081172622131214) (lf 15705350250) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 1876169) (lf 1612345848116297766) (lf 3440993))) (node (node (node (lf 10134610055) (lf 95667712540696) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 13893189774) (lf 63228563054643)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16174686377) (lf 12617996332616565440534) (lf 8658067577)) (node (node (lf 7969822190145161576596) (lf 16107724912) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622825) (lf 68725718556701) (lf 3522871)) (node (node (lf 88521156264080) (lf 136355146301546) (lf 88521156264080) (lf 88521156264080)) (lf 113812943986823) (lf 66527500754985) (lf 3342697))) (node (node (node (lf 2885787659) (lf 138548666662936) (lf 2885787659) (lf 2885787659)) (lf 1417261) (lf 1728595) (lf 68727329415221)) (node (node (lf 14161207443) (lf 133052584837166) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 53332287332377) (lf 3482023)) (node (node (lf 50031738707987) (lf 136353267253326) (lf 50031738707987) (lf 50031738707987)) (lf 2072763) (lf 6376087631) (lf 3227973)) (node (lf 1876137) (lf 15638143177) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 25841409253391) (lf 133605361377491) (lf 1990887)) (node (node (lf 30238247673875) (lf 136351656640566) (lf 30238247673875) (lf 30238247673875)) (lf 12148170901) (lf 1117012018828214424) (lf 3522845)) (node (node (lf 10478164982626875817996) (lf 128657491050586) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12349472928) (lf 8634112179769926238370) (lf 3342675)) (node (lf 96218610196615) (lf 129207314784459) (lf 68726792478765) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 9664462864) (lf 1597587) (lf 1597587)) (lf 11879653513) (lf 15906480269) (lf 13577380161132188991536)) (node (node (lf 113809185431687) (lf 1876003) (lf 113809185431687) (lf 113809185431687)) (lf 11879702701) (lf 14832803989) (lf 68727329366109)) (node (node (lf 963870386017198214) (lf 14630469699) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524279119897) (lf 53332555817045) (lf 3506479)) (node (node (lf 2214830097) (lf 16242221170) (lf 2214830097) (lf 2214830097)) (lf 1026937276964864194) (lf 15638257863) (lf 3162467))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 7583948877) (lf 1666395090623021106)) (node (node (lf 792721505079361672) (lf 102266258800686) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284441139) (lf 14430134471) (lf 8658034785)) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (lf 32439015923739) (lf 121510733455517) (lf 3309881)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (lf 8486466154191170060422) (lf 108807751488355205353373736) (lf 3178861))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 63227623530515) (lf 112434676557187076642734132)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213598867) (lf 103972048106303450790821912) (lf 3244301)) (node (node (lf 120407060603019) (lf 14362124374) (lf 120407060603019) (lf 120407060603019)) (lf 16980074653) (lf 778319) (lf 3162439)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 130307900334283) (lf 3375481))) (node (node (node (lf 918828892453707914) (lf 11677319203) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360112928808026126) (lf 8929188018558074372242) (lf 1892535)) (node (node (lf 30238247673863) (lf 113262180548666) (lf 30238247673863) (lf 30238247673863)) (lf 1499191) (lf 50033349713947) (lf 3473695)) (node (node (lf 10805813397) (lf 138553095848026) (lf 10805813397) (lf 10805813397)) (lf 811075) (lf 827491) (lf 3473751)) (node (lf 127005338427527) (lf 129207314768011) (lf 68726792233005) (lf 3441023)))) (node (node (node (node (lf 1543626759) (lf 128652524994576) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 5302214671) (lf 132506990739632)) (node (node (lf 783705509597364358) (lf 15436374118) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849705) (lf 48934106587207) (lf 1711438235534458972)) (node (node (lf 84628054252200188107210772) (lf 1876035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974297) (lf 68725718605909) (lf 3277107)) (node (node (lf 6509830161) (lf 16913309820) (lf 6509830161) (lf 6509830161)) (lf 56630687948871) (lf 15504007335) (lf 3408231))) (node (node (node (lf 92918464454791) (lf 10201333784) (lf 92918464454791) (lf 92918464454791)) (lf 129205167055019) (lf 6510206993) (lf 16309313715)) (node (node (lf 3422740499) (lf 117659421818926) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 53332287348821) (lf 3195139)) (node (node (lf 6107144219) (lf 119860592590926) (lf 6107144219) (lf 6107144219)) (lf 1414162721943142426) (lf 139103053717661) (lf 3440955)) (node (lf 1466531) (lf 7047028807) (lf 136905372803273) (lf 3375473))) (node (node (node (lf 10403045515) (lf 113260167282716) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 63228026183699) (lf 139104933028053)) (node (node (lf 86321931657363) (lf 119858981978166) (lf 86321931657363) (lf 86321931657363)) (lf 8929061900174174208146) (lf 119311441666201) (lf 3178773)) (node (node (lf 837755303000948874) (lf 131955757547606) (lf 837755303000948874) (lf 837755303000948874)) (lf 2072749) (lf 6510288929) (lf 3195211)) (node (lf 56628540153895) (lf 50033081278475) (lf 129758144512170) (lf 3539321))) (node (node (node (lf 1140973575) (lf 12482723875) (lf 1140973575) (lf 1140973575)) (lf 96768768688294) (lf 7852433491) (lf 66528306077785)) (node (node (lf 47832446984211) (lf 12483076154) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 15704342624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1859779) (lf 1876195) (lf 3359067)) (node (lf 1384489) (lf 1679437) (lf 132507057873069) (lf 83572547584016))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 893005) (lf 8855504637150434525356)) (node (node (lf 3154239495) (lf 13825761358) (lf 3154239495) (lf 3154239495)) (lf 1450033) (lf 14564368595) (lf 13872528070710125068344)) (node (node (lf 84023517546404981246148614) (lf 133053390143546) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 828762948696850582) (lf 120960977617098) (lf 3162411)) (node (node (lf 1288047087359016974) (lf 15435874405) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 1745091) (lf 57731273482311) (lf 3318163))) (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 13893189830) (lf 64329148555347)) (node (node (lf 3288473613) (lf 16241279011) (lf 3288473613) (lf 3288473613)) (lf 16174686381) (lf 12617996333166656897094) (lf 139104597410012)) (node (node (lf 119307280490633) (lf 15704342595) (lf 119307280490633) (lf 119307280490633)) (lf 12416622745) (lf 68725987057741) (lf 3424567)) (node (node (lf 10805813401) (lf 138553901154406) (lf 10805813401) (lf 10805813401)) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3178857))) (node (node (node (lf 900812294115631238) (lf 131951596797976) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 7584096329) (lf 66528306159701)) (node (node (lf 10134659219) (lf 126455514972206) (lf 10134659219) (lf 10134659219)) (lf 92487031301390908245950482) (lf 66526426882121) (lf 3350935)) (node (node (lf 3959644171) (lf 128656685744206) (lf 3959644171) (lf 3959644171)) (lf 1532085) (lf 6510338135) (lf 3547567)) (node (lf 1417379) (lf 14564270279) (lf 9150666052578913616040) (lf 3391859))) (node (node (node (lf 13624500363) (lf 15369207836) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 133605361361107) (lf 2040039)) (node (node (lf 954862087519248530) (lf 128655075131446) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 977398781112287384) (lf 3490073)) (node (node (lf 51129505521691) (lf 14630559834) (lf 51129505521691) (lf 51129505521691)) (lf 1515697) (lf 106994141352965631956762658) (lf 3490127)) (node (lf 88859811084653856798556166) (lf 99740291233316286277107722) (lf 62129722712141) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 113259361976336) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 15906480331) (lf 7584194665)) (node (node (lf 96216999387275) (lf 14631067738) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688745) (lf 14832836821) (lf 136905641107641)) (node (node (lf 118207768879239) (lf 13826023502) (lf 118207768879239) (lf 118207768879239)) (lf 31339772715033) (lf 990912328639266970) (lf 3408175)) (node (node (lf 1288081172219478030) (lf 16107044965) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 1745101) (lf 1612345848116068390) (lf 3490145))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 58827831861259) (lf 13893157006) (lf 1666395641519816786)) (node (node (lf 720655664502898824) (lf 16912449571) (lf 720655664502898824) (lf 720655664502898824)) (lf 132503030800529) (lf 119311441748167) (lf 8658067569)) (node (node (lf 7969822186296669536392) (lf 16241279043) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622809) (lf 68725718491165) (lf 3178809)) (node (node (lf 1335331) (lf 138554169589866) (lf 1335331) (lf 1335331)) (lf 127008023109831) (lf 66528037642313) (lf 3359083))) (node (node (node (lf 1812062219) (lf 10469269532) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 50033618231379) (lf 68727597867093)) (node (node (lf 12013756563) (lf 136351119769646) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 66526963769417) (lf 3514795)) (node (node (lf 102814874558611) (lf 138552290541646) (lf 102814874558611) (lf 102814874558611)) (lf 12550840477) (lf 778331) (lf 3260741)) (node (lf 1482925) (lf 14564270217) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 112710479093899) (lf 133051376877596) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417126) (lf 120410953375891) (lf 1990871)) (node (node (lf 1677910023) (lf 138550679928886) (lf 1677910023) (lf 1677910023)) (lf 1515701) (lf 1794139) (lf 3359007)) (node (node (lf 10478164982626875768844) (lf 131956025983066) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 581699) (lf 8929260084949279064226) (lf 3359063)) (node (lf 127005338443943) (lf 129207314800843) (lf 59930564993069) (lf 3359103)))) (node (node (node (node (lf 873787397950750854) (lf 9664503824) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637815465) (lf 1062970472097464460) (lf 132507057856689)) (node (node (lf 113811198713999) (lf 1335397) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 16443416725) (lf 14020102025498824900700)) (node (node (lf 963870385950048390) (lf 14631329882) (lf 963870385950048390) (lf 963870385950048390)) (lf 11511025036863824265240) (lf 53332555817037) (lf 3522863)) (node (node (lf 6509830173) (lf 16643981413) (lf 6509830173) (lf 6509830173)) (lf 1630279) (lf 15638257831) (lf 3260771))) (node (node (node (lf 13356032135) (lf 113259898847256) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 6510207049) (lf 16443662563)) (node (node (lf 1204243) (lf 11677491246) (lf 1204243) (lf 1204243)) (lf 63225610018867) (lf 14430134423) (lf 8657969249)) (node (node (lf 1946378259) (lf 16912449603) (lf 1946378259) (lf 1946378259)) (lf 172627285393450) (lf 139103053766861) (lf 3326265)) (node (node (lf 811043) (lf 136355683172466) (lf 811043) (lf 811043)) (lf 1646665) (lf 136905372803303) (lf 3244397))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 63228026216531) (lf 139104664576213)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 136903762043093) (lf 3211535)) (node (node (lf 120409073885339) (lf 15369683030) (lf 120409073885339) (lf 120409073885339)) (lf 1482909) (lf 6510321753) (lf 3211591)) (node (lf 1368103) (lf 58829174317131) (lf 130307900137643) (lf 3408249))) (node (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 1744981) (lf 1761463)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 31339772796951) (lf 12765570287955625001034) (lf 3490079)) (node (node (lf 10537312397) (lf 827488) (lf 10537312397) (lf 10537312397)) (lf 1630403) (lf 860261) (lf 3490135)) (node (lf 8486322024707362447522) (lf 8043708269824413548682) (lf 110016824881924623227781164) (lf 3473791)))) (node (node (node (node (lf 2617368583) (lf 131951059927056) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 5302181903) (lf 16175169712)) (node (node (lf 927820697673220230) (lf 15704342563) (lf 927820697673220230) (lf 927820697673220230)) (lf 11879702673) (lf 48934106587159) (lf 139104664527069)) (node (node (lf 84628054252200188107210760) (lf 1597541) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639145) (lf 68725718605901) (lf 3309875)) (node (node (lf 53328528777241) (lf 128658296356966) (lf 53328528777241) (lf 53328528777241)) (lf 47834057990151) (lf 15503777959) (lf 3424615))) (node (node (node (lf 92919001325703) (lf 10201374744) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 7583948817) (lf 133605898215603)) (node (node (lf 5570224147) (lf 119858445107246) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 66526426882133) (lf 3227907)) (node (node (lf 32437539397643) (lf 13825212494) (lf 32437539397643) (lf 32437539397643)) (lf 12550824107) (lf 139103053652125) (lf 3473723)) (node (lf 1859747) (lf 729161) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (lf 1450157) (lf 102157552558725185994768402) (lf 9150688575524852891828)) (node (node (lf 117108257235091) (lf 12214599734) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 136903762043033) (lf 3326229)) (node (node (lf 981870491076804746) (lf 133055269191766) (lf 981870491076804746) (lf 981870491076804746)) (lf 2072733) (lf 106390194929471084095537184) (lf 3244363)) (node (lf 30239724199943) (lf 58829174300683) (lf 129758144315562) (lf 3187075))) (node (node (node (lf 3154255887) (lf 12483584058) (lf 3154255887) (lf 3154255887)) (lf 792729753094504590) (lf 6241853525) (lf 66528306077753)) (node (node (lf 3691175943) (lf 15369453626) (lf 3691175943) (lf 3691175943)) (lf 1396146674501828630) (lf 121510733439179) (lf 3309861)) (node (node (lf 2214813719) (lf 16107044960) (lf 2214813719) (lf 2214813719)) (lf 630857) (lf 1908965) (lf 3391835)) (node (lf 3288670247) (lf 630859) (lf 139104127639757) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f640a82911181 0x260c4dfc43b1299 0xdd42c549c19366 0x6dc2c649c386de) (w 0x1fc13849c58362 0x1bbe3f886ee938f 0x10b24e4c7db0e21 0x16944c149cb80be)) (q (w 0x134c42149cd92f6 0x25fc2698846939f 0x52c0c449d19366 0x275604b842c93a7) (w 0x273e4d289cf12f5 0x1efa4ebc7db0fb1 0x23ea3dfc7d90fb6 0x13741ca49d98296))) (q (q (w 0x276e3ed878c89bb 0x169434149dd8fb2 0x25ac0a5890093bf 0x278e377878893c3) (w 0x279636987ef0d55 0x1fba4f3c0770859 0x1aac3c489e98fe2 0x1ce63f8873893d7)) (q (w 0x27b64d0844b1035 0x70c3a887870dfd 0x1b343d049ef8702 0x1f524f9c59113e3) (w 0x27d635589e993d2 0xfbc28349f793be 0x27ee1cb842693f3 0x109a4fec3af084d)))) (q (q (q (w 0x17421649ff8762 0x280e1f5842c9403 0x10ba37cc6d10df1 0x1e4436d4a05812a) (w 0x281e11e82848db7 0x208a504c1e104dd 0x282e4d989830896 0x28364b7851b10d9)) (q (w 0x1b3c507c7f90d55 0x1f0c37a4a118dee 0xe5c21746f58e26 0x62a50ac0771427) (w 0x153c4b24a178296 0x8ac1384a198a92 0x6f416a80169437 0x1c6e3ef871a943b))) (q (q (w 0x287e1e485990b89 0x1ab4510c6510d31 0x289601580489447 0x632513c6f50315) (w 0x1862514c19b01e2 0x17e42ed4a2b8bf2 0x28be19381d4945b 0x28c63f287e70f15)) (q (w 0x28ce489888b002d 0x1e3a51ac6d30fc5 0x1f0c3b24a378f22 0x28e6156836c8ecb) (w 0x1c9a3b3c7910ecd 0x55400b4a3b8d96 0x1fc43be4a3d82a2 0x28fe36787408efb))))) (q (q (q (q (w 0x1bc439dc7e70e75 0x28fe51f87829483 0x23cc43f8a3d11f1 0x245c44780169487) (w 0x55c0a78153111f 0x1df43f14a439486 0x22c449c8016948b 0x224c48d8016948f)) (q (w 0x23cc43f80169493 0x1fd63fa86aa90ff 0x1432517c32b145d 0x1372525c53707d2) (w 0x1b3438944d989b2 0x58c006816089bb 0x4400a815c82c3 0x226644c801682c7))) (q (q (w 0x29361bc837b0a0d 0x1caa527c7f10e45 0x1bdc1808a518d9e 0x16042c186a694a7) (w 0x295e3ed877294ab 0x296e2558a598de6 0x1f5452ec7f10edd 0x298651d86f294bf)) (q (w 0x294637b8a510605 0x21ee46b887b002d 0x1c4c531c7c30fed 0x299613987138d56) (w 0xe5238bc6d10e2d 0x130c4764a678a6e 0x1f92534c8df11b6 0x1b3c37b4a6b8fce)))) (q (q (q (w 0x1cc43f086fc8d9f 0xa640ea46f78386 0x255c44588bd068e 0x752536c25f11ee) (w 0xe02445c9571116 0x22c40ea4a6f8e92 0x1b1c38048b1933a 0x1cec39246c78386)) (q (w 0x29c63f3877e8e03 0x10ba539ca61030d 0xea42174a75875e 0x1ac4356898294ef) (w 0x1acc35b898294f3 0x237c35a88ec94f7 0x27264e4872694fb 0xbc424a817901cd))) (q (q (w 0x29fe2a988bc82f3 0x10bc21380610139 0x2a0e1bb83b49503 0x22f4542ca5b0319) (w 0x5e60638178950f 0x2a262a9854f12a1 0x163a545c3f10a0d 0x22e400b4a8d8b4a)) (q (w 0x221c00b4a8f90ee 0x15244a94887921e 0x15244bd4a918aa6 0x2a562b1897c9527) (w 0x39a54bc5491302 0x15244bc42ed85da 0x2a6e2a488929533 0x2a76431813d12c9)))))) (q (q (q (q (q (w 0x2a7e4bd86b51349 0x632550c23b0501 0xa0a551c2730dea 0x21a2552c1eb0532) (w 0x1fe2553c9010276 0x28440c647f98f22 0x25fc35a89b29553 0xe4c2724a7b94f6)) (q (w 0x1b343e04aab871a 0x22f426188ce8f83 0x26142908964955b 0x9942ef4aaf90c6) (w 0x1fc43d74ab184b2 0x10ba559c7d50f5f 0x168c31043b38766 0x2ade115833a956b))) (q (q (w 0x1f2255cc62112fd 0x18c439e8abb8fb6 0x2ae255ec2bf0672 0x1a142d18ab9939a) (w 0x18c43e286d30faa 0x25f44bd85630d52 0x2afe4c189850c8a 0x7844bf82a11181)) (q (w 0x1c9434282fd139a 0x1f1c36986c90faa 0x1aa43188abf0f8a 0x19144be897b0ac6) (w 0x25fa560c983130a 0x2b0e2f185e50c36 0x1b243eb8ab90d09 0x86c56186990fca)))) (q (q (q (w 0x1aa41b382ef0662 0x260c4c2864512fa 0x19bc4c083090ce6 0xcc62a989530cee) (w 0x23ec1988349145d 0x224c1848ac1057e 0x19dc46f867312f2 0x154c4a9866f1302)) (q (w 0x173c55986848663 0x260c35485e5139a 0x2ae62f1861a9567 0xe2560c3b1085d) (w 0xdec25c4ac58762 0x112c4094ac786ee 0x109a565c96f1593 0x25aa566c37706f2))) (q (q (w 0x12e2567c8dd03c2 0x14441f4842509b2 0x1f8a568c46f0216 0x29dc1ca47af8f5e) (w 0x1f1c3f3872495a7 0xafc31882fd15ab 0x109c25a851095af 0x1a6c51a87c495b3)) (q (w 0x15241984a358c62 0x2b6e3ea86888663 0x182256ec44b12b9 0x19bc4d14adf8b02) (w 0x19b44af4ae18ce6 0x10ba570cae112b2 0x29ac3eb4035806a 0x9d44e482fc95c7))))) (q (q (q (q (w 0x27264e4827495cb 0x2b9615f822b15c9 0x1e8431a84a30b21 0x1ca436486cd0f8e) (w 0x91a251c2fd0e4a 0x1ca61a286cd84b2 0xcc619886691521 0x2b9e1a2805f0d99)) (q (w 0x1bec574c7df0d71 0x8b4575c1c30006 0x168c3424aed844a 0x1b4c15687d5043e) (w 0x9d4559870d12fe 0xd1c0ea81fd15da 0x64014802f0692 0x17450c81591492))) (q (q (w 0x19a44c1864515ce 0xadc47d855312a6 0x26042b18ae50582 0x25dc4498979130a) (w 0x1dc19886a91232 0xacc0da82690b0a 0x1c3632386868663 0x25f2198c5490661)) (q (w 0xcc61988ae58a92 0x2a42577c4d30d0d 0xcc61988af18cde 0x158c33484a312a5) (w 0x128e4be8585157e 0xa1c2518af11301 0x1c9c365871104e6 0x152403b833105fa)))) (q (q (q (w 0x128e3f1869a8663 0x3c418087230da6 0x2b44285883d0a26 0x191448d86a902b2) (w 0x19bc4c086691306 0x1c8e2378555127e 0x23ea393c7e70f8d 0x264524872315ae)) (q (w 0x1554322893f0136 0x261446089831302 0x19a43378a970a92 0xcc45488a191532) (w 0x18c456a82fe8663 0x182430f897e8e47 0x88413b82591566 0xacc15f88fb068a))) (q (q (w 0x20f41f480f10e46 0x2a642c28ad10a22 0x260c322897d1236 0x11bc4c089850cd2) (w 0x24fc04c809b1492 0x2a5c2a488c10aaa 0x7845488a190cde 0x2af447d47238662)) (q (w 0x1c8c09a8ab382b2 0x24fc04d80991492 0x260c4c085550c8a 0x2a5c2a489851182) (w 0x2a4450c86690cde 0x2a4a198c33103c2 0xcc61988a910ce6 0x2a42391c22b04e9))))))) (q (q (q (q (q (q (w 0xcc42a488df0cee 0x2af62f186188663 0x2afe3188ad50605 0x65438a86cf030d) (w 0x254576881504ea 0x55c00b88630032 0xb0417b88fb02b2 0x24644488077057e)) (q (w 0x24fc449891b12ee 0x61e02e81350aaa 0x1b24576870f04e9 0x2afc3e380f901fe) (w 0x224403b81870c62 0x29220c3c9771232 0x61a559c1351566 0x2acc04d88c103c2))) (q (q (w 0x155449f856300ba 0x168c5618698830f 0x1e74139858d050e 0x1b4c36487e30e1e) (w 0x1e7635487c50f8e 0xacc15f8ae711f5 0x23040f0879d0c62 0x25f42b1889300ee)) (q (w 0x26c04c8a488f3b 0x24fc0c38ad10f3a 0xc4c41e8a190aaa 0x26043228311061a) (w 0x19bc46f898312f6 0x2a4433b86690ce6 0x246c4bc898512fa 0xf3c02341878662)))) (q (q (q (w 0x269433989608663 0x199c33489588f3b 0x16fc310479d8f3a 0x1994334895e9127) (w 0x26dc33789609567 0x19c44af4abf9566 0x19bc4754ac391b6 0x61a561cac30cee)) (q (w 0x1ae400141878a92 0xfc421646b98d76 0xc4c15f8abe8d77 0x188256ac3010606) (w 0xdc2174ad78542 0xcdc380830295e3 0x95c1244af3857e 0x2bd63f3870e84af))) (q (q (w 0x95e14282570505 0x95c0dc81bb0509 0x7de0dc81f684af 0x2bde0e481cb06c9) (w 0x2be6484822b119d 0x88434d87af0ba5 0x28d23d7c6a9068a 0x144c1e987af0566)) (q (w 0x1ebe354850b0a22 0x24fa51ac4b5085d 0x56c52485551582 0x260c32287af02b2) (w 0x28d433789810cd2 0xce23d7c555127e 0x260447d82bf026a 0x2bee33b88df0cde))))) (q (q (q (q (w 0x1aa428585130d35 0x2bfe1f4843095fb 0x1f8c39e8afb15f9 0x1f143e486d30d96) (w 0x1ebc47d82bf0c62 0x19142aa893f146a 0x25f446f89831302 0x19a433b8187130a)) (q (w 0x2a4c3378a971432 0x61e2a48a910ce6 0x9d2365c2bf0679 0x1b443a146d383c2) (w 0x1d0e3f686cb0da3 0x2bba3d7c6450d35 0x7842c847c58626 0x6fc2be856e8f93))) (q (q (w 0x1ce639c87e28fdb 0x1782577c52b0d2d 0x1a6257dc06300ca 0xfbc2184afd8bc6) (w 0x260c32289809603 0x1a5a581c6690cde 0x56428988fb0e86 0xec425a8a490a0e)) (q (w 0x261458181350d52 0x2bec4c0867711be 0x176c2f185e10442 0x28642aa893f07de) (w 0x152448d866f0fda 0x109c0c38a910ce6 0x61c2aa893f07de 0x2b62354ca190a92)))) (q (q (q (w 0x155449f474387de 0x2864354874315b3 0x61e5488549030e 0x2b6a354c44b1291) (w 0x17e42ee4adb8b4a 0x2b662a48ad8960b 0x1a9a583ca1907de 0x1c0417e4b098c86)) (q (w 0x2c2e2fc86a68e03 0x260a586c5491079 0x236a587c8df0cd6 0x2042588c66b0cd2) (w 0x152446f4add95ba 0x2c5615f86349627 0x15ba58bc44b1021 0x15ba58cc6670cca))) (q (q (w 0x15ba58dc6710cea 0x299a58ec1bf06fa 0x2c7e2838a678a66 0x2c860ac846f0a21) (w 0x17fc28385330729 0x176c1bb84b50752 0x19cc3378b1d0862 0x61c5488a9915b2)) (q (w 0x2b62591ca19160e 0x27fe5838a9113fe 0x109a592c5491491 0x14cc593c3950752) (w 0x2c9400a846f0a0e 0x176c02f85ff13fe 0x19cc3378b1d0bc2 0x2c8c5488a9915b2)))))) (q (q (q (q (q (w 0x27fe0c38b071432 0x142a583c34d030d 0xbfa58ec53b147a 0x29ce18980f114e6) (w 0x5426c810b0971 0xafc09d8a729647 0x260447d88630326 0x2ca62a488df1306)) (q (w 0x10945838b23161a 0x19dc56c8a9907d2 0x2c7403b866f0cd2 0x2c9400a8a9108de) (w 0x10960c38a191536 0x141c2998537164d 0x2c9400a846f084a 0x2a6450c8a91030e))) (q (q (w 0xbac16d442595b2 0x140c29d8b290e52 0x2a6c50c89ff030e 0x2a4433786690cee) (w 0x23ec15f8a728a07 0x152446f89831302 0x29cc0cc881494e7 0x142c09a8b070a92)) (q (w 0xfa426c8b0d0a06 0x2a6450c84b1084e 0x1dc33786690cee 0x2a441d8800b000e) (w 0x2b64212809b012a 0x1b4c57a87c68963 0x230415f822b0c6a 0x25f446f898111f6)))) (q (q (q (w 0x2bb2281ca970a92 0xbf414680f9061a 0x1c9436982730606 0x18d43e386c90e1e) (w 0xd4c0ea428d83c2 0x29ce57681fd06a2 0x2c1e31785e31611 0x1b243d887c70b9e)) (q (w 0x140453986d30e1e 0xacc15b82c115ce 0x26044608815051a 0x25dc4be88df1306) (w 0x61c2a488911232 0x19a454d8a991432 0x140c04a8019152e 0xec425884b9089a))) (q (q (w 0x2b64212809b005a 0x19bc3398a9300ee 0xa364ff8a910cee 0x2b9c212c35105b5) (w 0x184288844d0a06 0xa34006805d0132 0x28644ff818700ee 0x19bc33b8ad91536)) (q (w 0xa3654886731526 0xfc428284250e51 0x19dc25a846f0862 0x14cc56944258cde) (w 0x144428584b186f2 0x152446045039496 0x5645608b248d93 0x2b6414684250a06))))) (q (q (q (q (w 0x2a4450c8a991536 0x142a281c18713fe 0x2c9429986d382b2 0xfa41d483b1072a) (w 0x2a440c3842d085e 0xa3456c8a991432 0x56c1f885108e1f 0x27fc0c384250a06)) (q (w 0x2b6454d8a191522 0x299c5454425851a 0xfc421884b50752 0xea453345038022) (w 0x1ca6218850706ee 0xa3439483e90961 0x28640c38a911532 0x1f0c3d944b195b2))) (q (q (w 0x1f0e2e9873f0f67 0x260447d822b0d96 0x12c428581350a92 0x28640c3872907a6) (w 0x2a4c54b8ad91532 0x2c4c146866f0ce6 0x27fc5728a910cee 0xa3451a84250d92)) (q (w 0x1a9a212ca9115b2 0x97c14044b185e6 0x82c14046cb84b2 0x95c12481f90f8f) (w 0x1b2c217870f0762 0x140c33986771536 0xa342128a3506f2 0x2a4450c8a9915b2)))) (q (q (q (w 0x1ca2212c18713fe 0xa342128431096a 0x2a4450c8a9915b2 0xafc19c4187830e) (w 0x10963f387b0851b 0x140e29984670a0d 0x1904299c2eb05ad 0xeac217470f8ce2)) (q (w 0x27fe14d82828e53 0xcda50cc5630ba5 0x2bd43d84a358da2 0x29ce22589b08f63) (w 0x1442545c2870c41 0x1da2548c37906f6 0x2a4e3a487698fbe 0x1d243adc7df0eb5))) (q (q (w 0x253a54bc38107c6 0xfbc2884a998c8a 0xf2c1e4821e9537 0x2b662f2869c95a7) (w 0x1e7a236c46d0a21 0x85c2e2479f8fb6 0xe52572c6190c3e 0x1a1a573c491079e)) (q (w 0x173257ac6450992 0x1ecc2e84b07960e 0x20d441580169613 0x2c36143836c9057) (w 0x1d22589c2ef06d9 0x2ba61c0800315d2 0x2c7615a82bd15d5 0x2c9635182f30cc5)))))))) (q (q (q (q (q (q (q (w 0xd120e2c1c5002d 0x97c1b642d385a6 0x2ca624886a6964f 0x22f2595c4870a0d) (w 0x22fa596c8bb0aa2 0xed2597c8bd0a96 0x15f42b64ad395a6 0x73402283948adb)) (q (w 0x2cc61f78426808b 0x22cc599c07f100d 0x2cde4f1855e966b 0x10342854b398312) (w 0x3cc0c4440d8a22 0x1f9c3784b3b8aa6 0x1aac4f48686967b 0x157a59fc64513d3))) (q (q (w 0x29c43f94b4193d6 0x2d1635584f71687 0x2d1e2a286b10a32 0x15be33786730add) (w 0x2d261ea83dd15d1 0x2cec5a5ca410675 0x1941fc4b4d8276 0x6325a7c50b0a0e)) (q (w 0x18225a8c2ff14c2 0x17641a246098826 0x2d4e156861a8bb3 0x18825aac5e50b99) (w 0x2cf43bf4b578b6e 0x11642278ae8967b 0xf6c09e84fa96b3 0x2d7609d818896b7)))) (q (q (q (w 0x2cec07984c514b5 0x1ff40ca882696bf 0x2d8e15b89ee96c3 0xa125b2c51909f5) (w 0xbc54047c78f8e 0x1945004a81885e 0x1b143a287609403 0x176a5b3c00307ca)) (q (w 0xfa42164b698bfe 0x2db6508818896d7 0x23425b7ca6105fd 0x1acc35688cb0bf2) (w 0x1dcc4ed855e96e3 0x10ae03b842a93b7 0x2dce2548a590319 0x6225bac43b1195))) (q (q (w 0x2dde0818a5b94b6 0x2de63a984370701 0x2d025bdc2ab06d9 0x65c4294b7d8a26) (w 0x1aac3fc877696ff 0x274a5c0c4ab0ff3 0x1fcc3554b839422 0x2e1e2958b40970b)) (q (w 0x23445c4c35510a5 0x2e125c5c5190a36 0x2e3634b87e50fce 0x1fca5c7c5191681) (w 0xe025c8c7e50fce 0x2dfc2af4b938ea6 0x2e025cac5130a6a 0x298c3d04b818206))))) (q (q (q (q (w 0x232c2d2858b0d56 0x19bc1da84268f43 0x1e443bb4a639172 0x1aac5c8869c972f) (w 0x19c45c088b29723 0x22f41ce854d155a 0x2e6e1ce8b809733 0xcf45cec6d10ff5)) (q (w 0x28bc1b64b9f8d56 0x19945cc88c0945f 0x22fc53188bb0cde 0x278c0c44a63918e) (w 0x22cc5568103172a 0x19bc45e86710cca 0x214c46086c9032e 0x14442838135147a))) (q (q (w 0x1b2645c887714c6 0x1884099821503a9 0x168c41681910bfa 0x1f142af88cb0612) (w 0x1e2c4ef86870d06 0x1a5c3f287e70fae 0x178c46288770a32 0x125c248865b0c86)) (q (w 0x231c460865711a2 0x199446786711166 0x125e3378b2f117e 0x125c3ebcaad1181) (w 0x2d9224bc6650cde 0x1fcc3f3877f0296 0x22e450e88b50d56 0x28f65cd88ba8fcb)))) (q (q (q (w 0xf4c46387e507e6 0x19bc45e86711166 0x20140d5836c8fcb 0x1a2422582870612) (w 0x298e3de87d50c2a 0xfcc5cac43b1175 0x16944f28a629733 0x1f9446885f91196)) (q (w 0x19bc46385e309d6 0x298e4608665119e 0x19bc59787e5117d 0x23042ea84970c82) (w 0x14f45bf8b408fcb 0x32424c8b7f8a26 0x2e6445c8877002e 0x23442fc88cb0c82))) (q (q (w 0x22fc4608a630fca 0x125c320866f165e 0x1cb23f2c6c90baa 0xbfc3fd872d8e8e) (w 0x3dc1898a638d56 0x19bc3eb87e49733 0x1f5c5c047e58cca 0x22ec1ce8b2d117a)) (q (w 0x22cc45e87e507de 0x1b24338866f0cca 0xc421346c9918e 0x2ab45c047e5885a) (w 0x231c45e839d1737 0xfbc45d8b2d1182 0x22cc24984970a0e 0x125e332866f0ce2)))))) (q (q (q (q (q (w 0x22cc46387e51479 0x19945978aad0ce2 0x2304364866f117a 0x10bc1cb8b80947b) (w 0x22cc2258805012a 0x2e2c3874ba19196 0xc241b6470f90ee 0x1e443f5869c9747)) (q (w 0x86c1b6478f8f1e 0x6443f5c2ad0c42 0xb3c0ea878f0abe 0x2ab459788c510ee) (w 0x2344299866f0cca 0x1c3c5d085f90bfa 0x28f42ea83f70c82 0x22e443b88c1155a))) (q (q (w 0x1c002838f0bc6 0x125c33288bd0ce2 0x19bc59788bf0d92 0x23440c38b90892f) (w 0x178c28385030a26 0x2e6c4594503892e 0x2cb41ce88c1117a 0x125c28183ef1176)) (q (w 0x19c43378665117a 0xc0a24bc66d118e 0x199446745038e5a 0xed224bc49716e2) (w 0x23021dac4270fca 0x19bc1da88bb0876 0xe542fd88cb081e 0x19b446288b9092e)))) (q (q (q (w 0x1fc43f1869c892f 0x22ec1ce84a70ede 0x22ec35b8ba08a67 0x17562a288cb0876) (w 0x1d22364c1030311 0x15a41c087950fbe 0x277c2c584390c9e 0x1fc43c887d50f46)) (q (w 0x1694253876f0eee 0x1e1c3e84439873a 0xb9c1c086530ea2 0x111c34186890882) (w 0x1c3e2d286b70faa 0x10e23a4c5a50b15 0xac45174439886a 0x6740cd8805105a))) (q (q (w 0x1dbe46288770322 0x1dde3c68a570951 0x10e23a6c74d0701 0x234445d8b2d0fae) (w 0x22dc20785ff076a 0x172445c88c310ea 0x233c5b888bd118e 0x175400b44399196)) (q (w 0x21dc12e85e107e6 0x279438745d59172 0x22ec2ea860b0d26 0x230c45b8aad0876) (w 0x232c5b888bd118a 0x2cbc46088c7119e 0x11dc2358467117e 0x22e44628439072a))))) (q (q (q (q (w 0x125c31d844d0c4a 0x199433786710cda 0x13dc1e983b48873 0x11ae3b987db0f02) (w 0x11ac2eac1030951 0x146445e88b31172 0x178c55685190a66 0x233c5b888bd118e)) (q (w 0x119c45f8b2f1182 0x17e42fd88d1072a 0x19c433786650872 0x231424b844d0cda) (w 0x52c19e44399172 0x22e41f583b488d7 0x13ea24bc8cb172a 0x1d441c045338296))) (q (q (w 0x1d462a786aa8e1f 0x1aaa3b9c1970abd 0x80c2da47818fee 0x2b92101c58b0b22) (w 0x22d23d1c8c50872 0x1f5e0a5813d1712 0x20123fbca930701 0x28f60ce8a2f8562)) (q (w 0x1e0a549c5a30c31 0x56c28847838f22 0x2cbe5ce86aa965b 0x232a5b8c10305fd) (w 0x1e844634b8993ee 0x2e265c488c68f43 0x2d625cdcae51195 0xf4c5a38b650292)))) (q (q (q (w 0x1f9c3bf8441076a 0x1aac1cd83a30fe6 0x21d445b88cb0f42 0x22f446388b91186) (w 0x176c03383f68eff 0x1fa434d47a18bba 0x2cbc19c47f38a32 0x22ec1f783b4973b)) (q (w 0x2e9635a88c09743 0x7525d3c1031165 0xdb415282ab05d6 0x20143ea86890612) (w 0x1fbc0c8819d0fe2 0x231443b8751171e 0x23445bf86a68ea3 0x231c46585a50ea2))) (q (q (w 0x17c41c04751974a 0x2d0c27c47538ea6 0x65c59c47ef8d56 0x14f43eb851310a6) (w 0x15843bf88d10d4e 0x22cc08187510c82 0x2ab44658b950ce2 0x22f433288cf1182)) (q (w 0x186a29ec4390cde 0x2b9429e47518b46 0x14f63328439118a 0x230445c8b751741) (w 0x2b9429e88bf0cde 0x14f63328439118a 0xe544608ae5092d 0x10e445c88c50a7a))))))) (q (q (q (q (q (q (w 0x234224bc6650cde 0xe5445f86570fe6 0x10ec45d83eb07de 0x23144ef87d90fb6) (w 0x2ab45cd86431172 0x125c31b85db1182 0x233c4638439118a 0x125e3378a7f0cca)) (q (w 0x233c24b86b31735 0x125e21c88c50cca 0x186229ec7390d35 0x19b424b46378b6e) (w 0x195e040818a892f 0x1fb239cc33b1169 0x83c512477f86fa 0xbb606482ec8faf))) (q (q (w 0xb722b6c1bf0ad9 0x6e40fd42dd837a 0x197e2c1865e83f7 0x15c2330c5830cc1) (w 0x6f416d4571837e 0x90e0dd824285b7 0x922122c1bb0489 0x6ec12342498376)) (q (w 0xfde1bc83f6848f 0x11d2239c37b08e5 0x6e40fc447586f6 0x1f662bf8a1e83f3) (w 0xb5a16cc1bd05b1 0x160c33142d7837a 0x92e0dd824a8cc7 0x181a1fdc37907f5)))) (q (q (q (w 0xde41fc46078b02 0x170e2bf85c287f3 0x182a2e3c57f0b8d 0x15fc2e2460b8b02) (w 0x1fb62c18ae68b8b 0x2c6a3f8c1bf1631 0x124c59247f3837e 0x15be0df856e90ef)) (q (w 0x16ca4efc6b313bd 0x15ec32945b38aee 0xf9e1b883e68ca7 0xf8a1f2c37107c9) (w 0x6cc11943e386e2 0x16d62bb85b48467 0xb2232ac57b0ca9 0x6d416342c9836a))) (q (q (w 0xb160da82c4858f 0x118a2fbc5790bed 0xdcc22f446386e6 0x11861b9846088bf) (w 0x7a2118c1b30461 0x6c40f341e98362 0xe9e1b783a683cf 0x159a1d2c36f0749)) (q (w 0x6dc2b24567836e 0x15a60db85688acb 0x1f1250fc5491451 0x153c4e947c58d6a) (w 0x28962a28b6493a7 0x2d9a514c37715a5 0x6cc5764ad386e2 0x2b465488ad095cf))))) (q (q (q (q (w 0x2e3a576c3711691 0x15245af4b198a8a 0x2c961b98b589637 0x2a1a366c1bb0d99) (w 0x1b0c0014a7f94fe 0x1b1636280028d87 0xa35ec6bd0005 0x1b0400146bf8d7e)) (q (w 0x1b0637d81c28007 0x70a37dc6fd0385 0x1c8417441c38dfe 0x1bf63a5838085d3) (w 0x1aaa1c0c74f0701 0x1f9c37446ab8ff6 0x1b963ed86e48dd3 0x1b9a174c7db05d1))) (q (q (w 0x1d1c37646e78f22 0x1bfe3ef87948ddb 0x1c1a390c7df0ea9 0x1f843ae47078fbe) (w 0x1af63f086bc8e8f 0x1bf237dc7e10df5 0x1f4c35f46fd8fc2 0x1d2e3e9874c8d7f)) (q (w 0xa3a6c7bb0f2d 0x1eec1c040038f76 0x1b0e3c386c28703 0x1b7a387c7870e1d) (w 0x1d1439b46df8e8a 0x1b163a286c48e6f 0x5a0dcc1b9002d 0x6bc00b41bf837e)))) (q (q (q (w 0x6ee0dd8016835f 0x5a0dec1bd002d 0x225c00b41c7838e 0x1d3e44e80168e8b) (w 0x5a3aac8a9002d 0x214400b475d914a 0x1e4645680168f0f 0x5a3cac8a1002d)) (q (w 0x240ea40179006 0x3e00781d48013 0x752009c01303a9 0xdd42b341d59106) (w 0x15961ba85648acf 0x159a2b4c3750ad1 0x15d42b245678aea 0x15a62ba85688acb))) (q (q (w 0x15b23cbc9211131 0x15f42b847bb86fa 0x1f4e10887d88ae3 0x1fca3ecc37d0fe1) (w 0x160c43b47db86fa 0x15be1be856e8fbf 0x6ba0dfc37d037d 0x247c3a241af9102)) (q (w 0x75649081d48e8b 0x1d523a7c9250e9d 0x24b43ae47559262 0x1e1e42d87868ebb) (w 0x1e523c8c9350f21 0x203400b47959252 0x1b262a986c8802f 0x2c623f0c1931699)))))) (q (q (q (q (q (w 0x66c58d47e78d62 0x1fce2a98b808fe3 0x13f425681850845 0x1e045388a570eca) (w 0x18823fdcb850fea 0x2b7c13181c90b8a 0x6f2428cae51007 0x2e1242dc00f0012)) (q (w 0xf6c5a2487794e2 0x16ac2d689ee9103 0x225e36683449107 0x128a44cc00d01a2) (w 0x1b0c38f44a393ca 0x1a1c52f84a8913b 0x22961f483b49143 0xfea454c13d0d91))) (q (q (w 0x22b6217842700c2 0x1864310826315bd 0x2d543d98780923f 0x181a498c8c91196) (w 0x3ec3624a5f84ca 0x2c660c68a878202 0x91a58dc3d30859 0x1b143b64b4380be)) (q (w 0x4c0048a8e9693 0x1dc0c54b4d801e 0x2d7e2f28b9096b3 0x142a5b2c05907c5) (w 0x2dfe09a8b67889a 0x2e5c0798b3b0952 0x1a5a5c0ca0f0d9e 0x291427c4b8f8bc6)))) (q (q (q (w 0x228607b88a0972b 0x2314194832d1699 0x2e861438ba29737 0x2e560a08b950d35) (w 0x176a5d2c5fd0c3d 0x9743054ba98bc6 0x2eb62ed85e11757 0x6e25d7c0f70951)) (q (w 0xc4c4504bb1805e 0x2ece321862e9143 0x1324079819916e5 0x2ed650a84aa96e7) (w 0xec459810d0255 0x55445a8a8f057e 0x1f94547410d82ae 0x2a3a095c5051402))) (q (q (w 0x2e52282cb23021e 0x17c44f74b238a42 0x1d641d345f18be6 0x297c3534b958d8a) (w 0x2ede09a850c94bf 0x2eb232ec65d0d4d 0x4d43644bad87de 0x2eee2fe861a9773)) (q (w 0x2ef609e852109f1 0x2efe35382f30cbd 0x174c2e682510bed 0x2d364628b4c9783) (w 0x1fca5e1c7f708c1 0x22cc46388bd073a 0x2334338866d0cde 0xd7c4294bc59176))))) (q (q (q (q (w 0x23045e4c51b178f 0x129c20d84f69797 0x1fd45c28a5714e2 0x2f3e0448ae8979b) (w 0x1a0c5e8c2090b65 0x158c31389e917a7 0x1edc5e087f513ae 0x114c37e874b0f52)) (q (w 0x2e1421283db1102 0x28f651e861e97ab 0x158c2e64bd78bf2 0x178c2fc88c907b6) (w 0x2f6e158861e97b3 0x20144648bdd8bf2 0x10dc219843d17aa 0x232c46888b71186))) (q (q (w 0x2f145e588cf0876 0x234445f88bb1182 0x10f4517861e978b 0xdb41958b4c945f) (w 0x2f645174bcb86b2 0x19cc463843b1196 0x22fc45d8b85084a 0x19bc5564bd9955a)) (q (w 0x2f144688bd9119a 0x1b1c3dc4bc59182 0x2ca62478b288f73 0x2efa5ecc673118d) (w 0x10cc5ea4bdf9652 0x179434b4bd5886e 0x2f8e2fc8a2e97c3 0x2f8c5f2c7af11a1)))) (q (q (q (w 0x233c5c28a6b1196 0x158c5e04be79192 0x2e142128673118e 0x2fa63398ae49783) (w 0x2e1453587af1781 0x1d2c3db88cf07b6 0x133c2658be70866 0x10ec45b88c3155a)) (q (w 0x2f8c4684bc1919e 0x2af62d18abc97c7 0x19145f3c6830d2e 0x29ac3fa89d717c6) (w 0x1ebc5ea4be3970a 0x29ac5e08be31192 0x233c45b88c3170a 0x2f1a5e0c43b1196))) (q (q (w 0x15943184bd5833e 0x2fae1c58bbe97c7 0x146427784191789 0x1dac2304bc19782) (w 0x10cc27d8381028a 0xf6c4408b8514e2 0x2d325e2c8b71186 0x11825f6c32b064e)) (q (w 0x2d1c5128bef8186 0x1e642b4858b0836 0x10cc1c0870f0ed6 0x29c453586970cfa) (w 0x230c3fa8b850f3e 0x17e446885e3116e 0x2f144648673118e 0x2f1626784c30996))))))))) (q (q (q (q (q (q (q (q (w 0x28ba5f8c3c90c31 0x2f045568b75178a 0x2fbc27b4bc5919e 0xac43104bef944a) (w 0x162c5fac5a317e7 0x1e645f785690836 0xe0438788050ed6 0x1a5c3278433087a)) (q (w 0x2e143cf8a7114d6 0x234446383b70fea 0x17242fc86730872 0x126c46688b71186) (w 0x6042114bef8bc6 0x1a0c33988c70b0e 0x10dc2198bc308fa 0x1d9c27d85cd0186))) (q (q (w 0x2d044eb8a71084a 0x22043fa8b85141e 0x178c5f788c907b6 0x161e24d88b71186) (w 0x201430f82a90edd 0x232c2c38b41087a 0x233c5e08bc50876 0x13ec02784228b0f)) (q (w 0x16440118aed0d72 0x29bc3cc85690956 0x29c43b384330e1e 0x2e145078a570f3e) (w 0x2f3422784590fea 0x19b44638023873a 0x230c2e48439076e 0x2f044668875116e)))) (q (q (q (w 0x10e65e28587117a 0xe7c255801d0845 0x10dc2198b251787 0x1d9c27d85d100aa) (w 0x283c52b8a71084a 0x23241ed87f5170a 0x21d446185e30872 0x2f142c388bd179a)) (q (w 0x8c2b588c68873 0x125c1c483b70f42 0x22dc46188b90b92 0x2334277841910ea) (w 0x159a011cbcd089a 0x15421185d3073a 0x1e645e186b9009e 0x10dc219870f14de))) (q (q (w 0x29c4212876709f6 0x1fd45c28a0f14ae 0x10e401188c907b6 0x22f45e68459089e) (w 0x21d445b88c30b0e 0x155c011cbc51782 0x1a2417386528873 0x1e8633788cc8b0f)) (q (w 0x161c3414bc59782 0x231c33688cc8b0f 0x1ce25e0cbc1179b 0x10dc59280511716) (w 0x13c42798bc30846 0x1b4452b8767094e 0xe7435587f5141e 0x230c5e288bd1782))))) (q (q (q (q (w 0x10e4011851710ea 0xf7c04284228047 0x10dc2198b930d8a 0x230c2fc88c90202) (w 0xe0221cc875116e 0x1ce645b88c3086e 0x118c5c5c6450d31 0x234429387390ed6)) (q (w 0x2e1453585e30872 0x2fc23d8a0f0ece 0x1fd452b84a70956 0x2a4c3414bc1873a) (w 0x233c35386431527 0x23443228a92978b 0x1ce43b58463178a 0x11ec05f8bc1080a))) (q (q (w 0x295c4eb84a70956 0x8c467839d0fea 0x1ce655688bd0a26 0x16ec549c3591699) (w 0x180c40282b10c42 0x2fc2314bc1918e 0x2cfa5f7c4a70956 0x1ea45e6864517a6)) (q (w 0x2f0446885230dfa 0x230c21b8433087a 0x183455688cf116e 0x1ce63fa89d70e72) (w 0x68440282b11795 0x2f065ea882d0322 0x2fba39cc739145d 0xedc1c04a2f8fee)))) (q (q (q (w 0x2fbc226876b092e 0x233445b88c3094e 0x1a0c5e886869797 0xbde17b82c497a3) (w 0x2f425e9c3571699 0x2d325fbc6fd0f52 0xd741b683590556 0x6845fdc80517f3)) (q (w 0x1e142984bfd8322 0x1ce45ba45318e96 0x18bc062845e8e73 0xfb42ed47858c62) (w 0xd5c0074bff8bf6 0x300e158836c9803 0x10f44028c058352 0x2cfc184852b10a6))) (q (q (w 0x19bc466843b1196 0x62a603c739119e 0x14c409a8bc1083a 0x191c1e983d70a1a) (w 0x231c2b1862f0b9a 0x11941ca83b70ce6 0x18044648b4f089a 0x2f142f185f90c06)) (q (w 0x22dc46188c51172 0x1ce428988cf0832 0x275c55d86ab0df2 0x23445c284250fea) (w 0x2dd401188bf180e 0x2f4a323c7390f42 0x69c1b682ad054e 0x155c32347398612)))))) (q (q (q (q (q (w 0x2f14301876e8c8f 0x275c53587af11a2 0x233c3fa8b851682 0x2f4e323843b1196) (w 0x14ec429835d1781 0x29ac3d788d1180f 0x233c5e98b851682 0x10ec4658023117e)) (q (w 0x30265e68bd38c8e 0xe74251864f145d 0x233c45b88c31812 0x295c5e988bd0046) (w 0x191c21984370fea 0x2f1e5fe8bc6945f 0x190c23e84390d4d 0x2fc5e3830913d2))) (q (q (w 0x2f341ce84a70956 0x1d9c3fa8a571682 0x10ec46588d1141e 0x2d0451788d1180e) (w 0x22f421d88cb17a6 0x191c01188bf119e 0x128c32287a08873 0x2f143008b4e8947)) (q (w 0x5c40864a2f9172 0x18d41e988530a1a 0x11bc2e68bc109b2 0x178c3018601089a) (w 0x231445c8bc5145e 0x23245ea882d0322 0x2f5c4648563180e 0x275c55d8673118e)))) (q (q (q (w 0x1e845c284250fea 0x10f440284a311a2 0x106421d88cb1682 0x22fc21c8647119e) (w 0x28c42af410d8046 0x1fdc3c241718d36 0x2e1453587ae8873 0x2ab432384a28f43)) (q (w 0x90a251c8cf021a 0x142c1a1864784b2 0x2fc428284b8945f 0x231445c8a2f14ce) (w 0x119427f8bbe8a0b 0x17741f683f50a0a 0x17e4339877f0bb6 0xf5c2f785cc8a0b))) (q (q (w 0x10cc1c043d78d82 0x22dc46187850ed6 0xf5e1eb8a6e945f 0x2a3c160804b0d71) (w 0x3a4085810f14c6 0x2efa5e2c875116e 0x17341a285e30a02 0x22d402583df0d9a)) (q (w 0xacc16082bf0d72 0x12e422684650c6a 0xe840ee83d7178a 0x19242c5858d072e) (w 0x22cc517867d0d02 0x19cc46385630cee 0x2e143cf8abb084a 0x233428288c90fea))))) (q (q (q (q (w 0x12ec43a88b71186 0x2ab426584c3099e 0x233c08684d3105a 0x128c4688023117e) (w 0x8e0868aad0cde 0x2dd2086c64517c1 0xfd428640238046 0x1ddc2af43d782b6)) (q (w 0x214c295877287bf 0x21457444a382ae 0x1b3617582da8a03 0xf345154773868a) (w 0x43c0858a8e8eef 0x14340688474945f 0x8e01188c096eb 0x2bb25e2c6711165))) (q (q (w 0xe742534bc78202 0x2f4e340869a979b 0x11d444cc0d31131 0x4c40bc813297ab) (w 0x2ae62d18ab882f3 0x2f5e285844d0c65 0x2f8653589d717cd 0x14325f3c601177d)) (q (w 0x340688bfd87f2 0x39a603cb4f08ea 0x31e0988133018e 0x302629c85350729) (w 0x176c2f084131755 0x5e619781789757 0x1422605c6950b99 0xf4c58344af895e)))) (q (q (q (w 0x2c1e285850d089a 0x1862606c32f1059 0x3ec2564c0f8bf6 0x17ec2ed4c1188b6) (w 0x30562de83949827 0x114421b84330a01 0x2f0c60884a70846 0x135c1ca4501873a)) (q (w 0x199c01144d789b6 0x138c270839489b7 0x305e197836c9787 0x108c25e8085179d) (w 0x10dc1ce8c110a02 0x157455445018866 0xe7428084ab083a 0x19a445988bd0206))) (q (q (w 0x21d445b88c30cd6 0x1fd452b88cd0046 0x136c46387810eca 0x140609d833a89b7) (w 0x141a26dc4db1181 0x302c3c2455d96ea 0x2dd6101839d0836 0x8c25b4c3ed16d1)) (q (w 0x18ba383c6c10e0e 0x18825e7c7f51576 0x18642fe8b4d0426 0x30462d1858e9817) (w 0x176a60cc2f30cc1 0xd8c5a64c1b8efe 0x115c5e64c1d86c2 0x6223fcc7f9179b))))))) (q (q (q (q (q (q (w 0x106c2c54c1f81e2 0x8c33284da8837 0x136e1e989fa8047 0x308622b8b47094e) (w 0x2eb45d5838f0ab9 0x12a40bf84f89847 0x2d02612cb970f06 0x137c4168c278336)) (q (w 0x3082615c4bb1853 0x2a5a610ca0f172e 0x308445d405980b2 0x2a5e45e84bb0046) (w 0x138c27088a50729 0x22e45a0819b105a 0x12ec01188bb118a 0x109c1e383b49843))) (q (q (w 0x30be24389f8985b 0x19a454b8c21117d 0x233446088d10cce 0x12ec61488c0952f) (w 0x283c6128b409843 0x22f4614c457184b 0x12ec46688c11842 0x30c61f489fc9843)) (q (w 0xe54619c3e90ab9 0x138627184e114ce 0x138441684bb184d 0x22e461088bf1856) (w 0x230401188bb118a 0xdfc1d344e1952e 0x2ec3628ad30eb2 0x13dc27c802500ae)))) (q (q (q (w 0x62a1bfc4a9094e 0x129c2268511026a 0x109c216839700ee 0x2a5e12e824289c7) (w 0x308604a8091151d 0x309e537875b07c9 0x18bc31a82e30ca9 0x30ae1f884268cab)) (q (w 0x30ca5d7c4c5175d 0x19741ca4c33871e 0x1314606465d94ce 0x11046134c0d9682) (w 0x2c6261ac4f900ae 0x63261bc18b0272 0xfbc6114c39893e 0x12f461a84f69847))) (q (q (w 0x2e146148a710982 0x8c45b88c31196 0x2fcc04e4c3588ae 0x10b43f285bd00be) (w 0x22ec45c83b50bc2 0x85c5a64c3b8046 0x96412183470c32 0x1a742f185dd0c3e)) (q (w 0x2d6609a8b58987b 0x13dc3be87e31879 0x22ec61d83d307e6 0x115c46287d90046) (w 0x19a445e85c9186a 0x2d3261dc8d10cce 0xfcc12c824306a2 0x28ac2ed85dd0b7e))))) (q (q (q (q (w 0x22ec61a8c3b0bf2 0x22f446287d90046 0x12b261ac5c90cd2 0x29bc35c83a3020a) (w 0x13dc16083d907c2 0x29c426084bd0c6a 0x2e146148a571576 0x30d446485630fea)) (q (w 0x21d445b88c308ae 0x19ac4598667118e 0x1a42082c669117a 0x150c1a78c0b0cc2) (w 0x157412186a5175a 0xe241c583c900be 0x22e41da8427085a 0xfbc2f085db04ba))) (q (q (w 0x302e604850c8cc3 0x199c01186611175 0x22fc46287d90cd2 0x230446684e1020a) (w 0x30e45d986908cc3 0x2aec52b84e3181a 0x1dc35586f90fea 0x2ece01188bb085a)) (q (w 0x6440cd81791059 0xf241e5855d1766 0x22e41da84270716 0x22f446680231176) (w 0x12743e7865482f3 0x183c25e858b0702 0x8540634bb38abe 0xd7c1ac835d169a)))) (q (q (q (w 0x66c4168c17065e 0xe2c1db8bb30322 0x23442f185e70cba 0xf4c1f489310b9a) (w 0x230c46288b902f2 0x19ec01188bb116e 0x2aec3cf8563117a 0x1e245c284250fea)) (q (w 0x233446488c713ca 0x2e6c34841799196 0x188448f869f04c6 0xe2c2de8bf10aba) (w 0x22e41da84270712 0x193415b86308bcf 0x17ac38781c31737 0x7741cd847711a2))) (q (q (w 0x16342c583950cba 0x94430c85a30b7a 0xfa42e685d30bc6 0x22e40bc85e707a6) (w 0x21d445b88c3118a 0x158c45e80231176 0x10943fa8abb0f3e 0x233446488c7170a)) (q (w 0x214c0d0880482f3 0x22fc33081788bcf 0x19ac33488b3020a 0x233446084e10cce) (w 0x129c01283a6820b 0x115c1bf41798952 0x1e2c5f0878c86ff 0x19764e585e089c3)))))) (q (q (q (q (q (w 0x2ca4272466187e6 0x306a4e5c5f90eee 0x30ba5d9c3d30b0a 0xeac213448f891e) (w 0x2fc61f58c1297c3 0x1f941218b21151d 0x176c2f0825d0cc2 0x3440954c0d87de)) (q (w 0xfbc4fc850d0257 0x27764ee855e9827 0x2fea60dc6fd0ead 0x2344344844b0612) (w 0x2d0432287d50322 0x232c2d28b8913ca 0xd745494bfb918e 0x2fa41c585409527))) (q (q (w 0x20b42fc8b0b0e72 0x190c322831311a2 0x233c46286830d12 0x13822a0c6771166) (w 0x168c51588d10c8a 0x233c3c689d70a82 0x1ce45f985e689c3 0x275c2a086870b46)) (q (w 0x2344322869b0fd2 0x66c41687eb1526 0x3034270855f0322 0x15bc5f888cf1182) (w 0x2e3c46844e1918a 0x19cc2708bfa8a83 0x23044668105119e 0x2fe2270c0231176)))) (q (q (q (w 0xcac54945e78356 0x234422588050bce 0x20b44f287e30f5e 0x234239cc8cb09a6) (w 0x2e3e4678b0b8f42 0x2d121d4c3a917d1 0x28bc1d484b9089a 0x176c45f83d307e6)) (q (w 0x12ec5c785f90a0a 0x138439c84d3105a 0x23044668105119e 0x8c45d88c50ade) (w 0x1fac5498be48753 0x19cc5fd8b410322 0x163225cc9e50fc6 0x2d8a270c5ad03ba))) (q (q (w 0x1a5c31885ed0bd6 0xd3445a45058c8a 0x14144688631057e 0x133c265879f09c2) (w 0x1f8c3fa8abb0972 0x19cc463856313ca 0x22dc43a86771166 0xffc2e645059186)) (q (w 0x1d5c37e86fb0bde 0x162c2c68027074a 0x138428286490cfa 0x109425c84cf0996) (w 0x158c3fa8b850f3e 0x22cc46383a91192 0x230c24d86770ce6 0x23040118875116e))))) (q (q (q (q (w 0xea64668105119e 0x65c288815110a5 0x30841cb84a7089a 0x112c2168427100a) (w 0x2d045cb88bf07de 0x8c45d8a0f1852 0x141631582fe8973 0x232a2d6c1030319)) (q (w 0x2ab445e88cd0972 0x12e646081050752 0x168c51585410c31 0x15063ea87e30d06) (w 0x22fc1f78ab10edd 0x27942a045ef9176 0xdfc5d984f68a83 0x1df452e85c908ae))) (q (q (w 0xfbc2f784e286ff 0x1be452e837f117e 0x21d445b87930f12 0xdfe2fc88cd1176) (w 0x97c60e8bc110a5 0x157c515861f042e 0x191446885f906fe 0x233c01184b90a82)) (q (w 0xea455688bd119a 0x179a1bfc8c1020a 0x2fb42f344b98612 0x16c432481c3049a) (w 0x1c3434486870e1e 0x111c46888050972 0x434416844b0882 0x2d043ea87e30336)))) (q (q (q (w 0x22dc46188cb13ca 0x2332086c8c910ea 0x1fac54945419616 0x27ac2af85e78322) (w 0x23341bf810d0a82 0x4141d48aad119e 0x164c51541059182 0xdfe1cb858a821b)) (q (w 0x10ba1d4c2870c29 0x28540c6454180ee 0x841d345938956 0x109c1cb8bca8bdf) (w 0x283c3278b970882 0x22fc1f788cb1712 0x1a5e31280231176 0x1442386c3f30859))) (q (q (w 0x186239cc47102b2 0x16f448f47eb881e 0x30435c4853872a 0x1ddc59483949457) (w 0xe3c27247778bf2 0x40c4e94a2f8712 0x200e20788029563 0x247a585c2eb05ad)) (q (w 0x200c57247eb8fd6 0x2d4a594c3b51007 0xb4c4594b458b76 0x63450b8103116a) (w 0x2e3e16a834496c7 0x1a225d9c5f90c3d 0x1ef43ea86151742 0xea25d0c5e513ca)))))))) (q (q (q (q (q (q (q (w 0xc24188836d0be2 0x1ef43ea83b70d12 0x279422784970ca2 0x1a5c612844d1712) (w 0x2d040c88ba11192 0x22dc46188cb0b4a 0xea646388b310ea 0x2ca4332866d0f45)) (q (w 0x8c45d88c51172 0x2ab446788d10752 0x19b433788bd0cca 0xbc409944978ce2) (w 0xc24189882d06d6 0xf341e88b4d0d12 0x186415682a70b46 0x175c5b146978c3e))) (q (q (w 0x22ec1f788bf00ee 0x289409a86970046 0x109c1e983ef117e 0x22ec24b88b3085e) (w 0x233c46883a90046 0x1be4338866d117a 0x275c3c4877d0f26 0x19bc556855f0f1a)) (q (w 0x1a5e46081050cca 0x1a5c1cb81030955 0x22cc2af878914ba 0x19bc45e8665155a) (w 0x1a5e46081050ce2 0x1a5c51e85fd0edd 0x2ab446788d10752 0x19b433788bd0cca)))) (q (q (q (w 0x1a5e46081050ce2 0x28f434486171745 0x2d044f281910faa 0xe2434b891f0b46) (w 0x19c446883a9092e 0x19bc55688bd0cda 0x41433288cf1182 0xc4c25c882c8753)) (q (w 0x27d434444979166 0x112c40284970973 0x16943378aad0ce2 0x233c33688c71196) (w 0x2ab45a044978cca 0x125c2f386650cde 0x41646081050752 0x1621d4c70f0fa1))) (q (q (w 0x24c421285cf088e 0x22dc4618563170a 0x232446585e50046 0x12ac2f78aa880b3) (w 0x62a24bc7f514ae 0x8bc0a385d100a6 0x1c8454384968bcf 0x155c2238b9314de)) (q (w 0x247a24bc5270a46 0xfa42c585ef8b46 0x1a5e217842d072e 0x29fc03b8b6b123d) (w 0x29742c9476f8936 0x164e3ee87d50df2 0x1a0c2d183bd0edd 0x22dc461859317ee))))) (q (q (q (q (w 0x164e30680231176 0x22fc3b7c5131825 0x22ec46081050a32 0x1645ec477d8046) (w 0x146429385230efa 0x234446688c1020a 0x129c2518b668f1b 0x179c39083a7116a)) (q (w 0x111c24b8a6f0002 0x144c43a88b71186 0x146445f85270a46 0x179401188c1020a) (w 0x2e5c36789e50f12 0x155c5c28425141e 0x22f460988c900b2 0x8c45d88cb0f1a))) (q (q (w 0x22fc29385230a26 0x233446081050a32 0x1dbc082400191a2 0x214a02cc0231176) (w 0x143428583e908ca 0x1a5c03b818b026a 0x1e141e087f6892f 0x125c46786450d06)) (q (w 0x1f5436787270f3e 0x27945078b850fea 0x22e433988c70ac6 0x144c45b88c3118a) (w 0x146445f85270a46 0x232446888c1020a 0x128e01188bb117a 0x125e46288b9092d)))) (q (q (q (w 0x233c32284cf0871 0x1b3c393879f092e 0x158c5078b850fea 0x22f42518673118e) (w 0x148c28988b71186 0x41428c88bf0a4e 0x234401188bb1182 0x2e9c2c944399192)) (q (w 0x199c46786450cea 0x22fc29385230b0a 0x10e446081050a32 0x233400088d10efa) (w 0x1ae41e08a6e892f 0x40425280510b16 0x142c09a8b6d0316 0x18c431780c5089a))) (q (q (w 0xf4c2e985cd0d2a 0x1094393879f09c6 0x2e143fa86cf172e 0x125c4638563141e) (w 0x144c43a88b71186 0x146445f85270a46 0x8c45d88c1020a 0x23443be84391192)) (q (w 0x28aa24bc8cd0002 0x18d45548b6d009e 0x80c24e84a10746 0x2e143fa87270f3e) (w 0x1eac33388c70ac6 0x2ab42608a6f0e1e 0x10e424d84970986 0x4306877d1192)))))) (q (q (q (q (q (w 0x148c43a88b71186 0x233446081050a4e 0x10e6337800191a2 0x2f1224bc3d30fc9) (w 0x2f12251c4a90206 0x113428581350d92 0x283c3678b970946 0x22fc0008439117a)) (q (w 0x144c46088d10a32 0x4144608557020a 0x10e65cb87ca8003 0x22fc4608bc90209) (w 0xe3c5f344a38002 0x164e02c84a289c7 0x179e4598a110d91 0x4d433988bd0cea))) (q (q (w 0x414289844d0a16 0x2e5c2ea46978946 0x22f433a88b3141e 0x2ab234bc6970ce6) (w 0x230433986970cce 0x183c30c88ca8d2f 0x178c1cb858b0b46 0x1e7c5ac85cd085e)) (q (w 0x2e143fa86cf084a 0xf4c4648563141e 0x144c283850b13f2 0x128c01188bb020a) (w 0x1dbe4668697118e 0x1094393812b160d 0x164c4648563170a 0x408285130ede)))) (q (q (q (w 0x231c01188bb0946 0x19bc2c9c8cd0d2e 0x292c09585068edf 0xd04585477d87d2) (w 0x1e362858641019e 0x1dc50786cf0b59 0xfc454783ad085e 0x11c409583950a1a)) (q (w 0x19c4459878d08ce 0x22ec3be88c51172 0x15b408285130046 0x42c980591172) (w 0x1a5c251876f117a 0x142c09a85e68003 0x41428986710c72 0x4251876f117a))) (q (q (w 0xeb421740018b26 0x4142ad80008047 0x115c25440019182 0x41622b84a680b3) (w 0x4ae2c58abd0b99 0xcea251c9e515b5 0x3a45544593947e 0x1a5e2df8a928bcf)) (q (w 0x1a5c31082ad1525 0x1adc46586b5119e 0x2d4234bc6b111a2 0x1b4419d476f81e2) (w 0x1e3639683008efb 0x1a9a000c6970001 0x1a3630086190d1a 0x1882000c0011181))))) (q (q (q (q (w 0x1e3c2af4697854e 0x14ac0d081708f1f 0x1e8e10b85c682e3 0x1f76328864f0be1) (w 0x13e23fbc4411725 0x10f446c48058282 0x21d62258806905b 0x237a45ac43b11b1)) (q (w 0x10ec46f48b9887a 0x20b440348bb91d2 0x22fe11e8344905b 0xa022b5c56b0bc1) (w 0x22d447448c38442 0x16bc2d885f0918b 0x21d643a88e88b63 0x51c36248c791be))) (q (q (w 0x52436148c98286 0xbac1a248cb828a 0x4c007887a919f 0xf4c21548d191c6) (w 0x27d6150827c9263 0x9f2468c00911a1 0x24c14145978b2e 0x28ae14b828093f3)) (q (w 0xa1251ec0990861 0x2b4a51fc7c703f2 0xdc1424a7f80a6 0x14340688506950f) (w 0x2a160798a8481a3 0x19e245cc8b9100d 0xfda2b6c56d0c82 0xfde2f085dd081e)))) (q (q (q (w 0x13a6274838b09d5 0x23421d4c3a90b0d 0xcac1b644eb91c6 0x23b2547c2ab11a3) (w 0x134c2628a939622 0x2af604b8282955b 0x2b6e1ad835709d5 0x7e22cfc59f03f1)) (q (w 0x275c4ef4b0b8422 0x254048887a9653 0x2d8e0f7827c96b3 0x2d9e1a4834709d5) (w 0x13aa5b5c6b11681 0x62a5c4c3270656 0xe525d0c13d0a9e 0x292e5258ba78756))) (q (q (w 0xa125e0c2a10c3d 0xec45024bc583ae 0x2f26533850a940b 0x6f25e5c2970c3d) (w 0x17b434c4bd98196 0x2f9e21f881497cb 0x2b5a5f4c23b0ee5 0x6e41424bed8b6e)) (q (w 0x19c51f4bf18376 0x2fde217842d075e 0x2fe647d822b12f9 0x176a380c7010671) (w 0x164254bc5e1152e 0xfbc2f04bfb872e 0x78c0ed8aea981b 0x307614888089827))))))) (q (q (q (q (q (q (w 0x306e1b78c1b0749 0x9ba610c7270c65 0xafc17e4c258e2e 0xdd42ba8aea9853) (w 0x1afc36a806a985f 0x1a8e3518c1880d7 0x143236ac2650c15 0x306659684750912)) (q (w 0x1a6261ac5130a19 0x122423a4ae395c6 0x30ee0f0897a9873 0x30f648f83c9085d) (w 0x2e4a61fc2b5066d 0x2a0a222c6c5088a 0x179434c4c418792 0xb7617582dc9887))) (q (q (w 0x18c2622c3c71505 0x103c2f04c478ac6 0x1fc4074c498bba 0x2f9c49f4c4b8116) (w 0x1c4e3898274989b 0x2992627c08b1551 0x30ec46f4a6583c2 0x22e645c88d89877)) (q (w 0x31464da8b8710d9 0x2362629c43b12a5 0x10ec4d048bb9176 0x23d409d885c98ab) (w 0x241409d886c98af 0x316e295855e98b3 0x24ea2fec5fd0bb9 0x177262ec95d0876)))) (q (q (q (w 0x1aaa36acc490daa 0x1b0c3854a35946a 0xa7c41042318462 0x3c004875498bf) (w 0xa540044c61932a 0x2443f4c638532 0x23a2632c8ff001e 0x6e413e4c678c3e)) (q (w 0x75400780090376 0x9f402e8bb098d3 0x4c6324bb18502 0x31a60098c6898cb) (w 0x187a571cae30d09 0x19145914c6b84ba 0x27743434b2388ae 0x84c106827c93bb))) (q (q (w 0x31be13286a698db 0x1aa25e5c6031795 0x146c43946a9887a 0x112c47d4c718a32) (w 0x25ba639c9051012 0x209a63ac93d0876 0x20ea63bc87109a6 0x215a63cc97309a6)) (q (w 0x186a63dc8fb0a36 0x1e6c2b34c7d8bf2 0x320621d881e98ff 0x320e288840d07f1) (w 0x25d2642c44b1351 0x31c663888610a56 0x252a643c43d1279 0x19144104c899532))))) (q (q (q (q (w 0x19144b84c8b904a 0x323e16d8344991b 0x162648c39d11b1 0x158c47249db93b6) (w 0xf741ea8b249927 0x325602080b287ab 0xa5414c83470025 0xfde11e83f6992f)) (q (w 0x15b264cc23d0bc1 0x2f9c4bf4c9b8cda 0x10f44084be7927e 0x10fc49f4c9d9276) (w 0x1aa4640880e993f 0x31a2640cbe7101f 0x32861a4834718da 0xdb2557cc71155d))) (q (q (w 0x7b44fc4ca3865a 0x7b4049827a93f3 0x10945aa4ca58536 0xb40198282994f) (w 0x32ae35786989953 0x32b61fa81550a19 0x31b4141805f0491 0x32be109820d0392)) (q (w 0xbda658c5a50c29 0x188217bc2e1017a 0xf6c27d4cb3853a 0x32de0ab850a996b) (w 0x228265cc22b0b9d 0x1c6c36048a18992 0x261435a89ba9977 0x27cc3c04a7994f2)))) (q (q (q (w 0x19dc41c49f38ac6 0x99430f4cbd905e 0x130c264883c997f 0x212c26289829983) (w 0x134c41c4cc39982 0xc7c1b64cc592a6 0x2582664c299198f 0x24ea665ccc3198a)) (q (w 0x2112666c837098a 0x2602667c97d098a 0x9f2668c849098a 0x2645fb4cd380be) (w 0xfc087813097ef 0x334e669828299ab 0x85e10b82110505 0x10b261ec3891879))) (q (q (w 0x307a1fdc38907f6 0x321440e4c1f8326 0x144c2858aae99af 0xab415384ea99b3) (w 0x337602d807499b7 0x13aa66fc13b10a9 0x2362670c2a50556 0x20c3624ce38116)) (q (w 0xdf42b84ce59726 0x1f662be87d88ae3 0x15ba3edc57d0fb5 0x124c351456f8afa) (w 0x18262c086088927 0x2a3a351c3211711 0xdc2cf4b898356 0x33066608cc48b3f)))))) (q (q (q (q (w 0x216a299c54f0a65 0x1ab43d7485b8026 0x33163578ad88f5f 0x1622eac5530ba9) (w 0x8dc51540598a96 0x2d6e2a68b5a9457 0x195a5dec54f1779 0x153c50b46578aaa)) (q (w 0x2f362a68bcc942f 0x16b2673c1870001 0x6dc61745ad8aa6 0x2d3e5268b4e985f) (w 0x1fe2613c371184d 0x6cc11847f98a9a 0x292e1bb8a4a8463 0x2cfa4fbc6b313ed))) (q (q (w 0xe244524b3f8d5a 0x2dce2a98b72914b 0x16c22f8c5790be1 0x1ac40b845b18aee) (w 0x1f762bc87dc82e3 0x220a609c1b11825 0x154c54248838aee 0x2c662a98b18950b)) (q (w 0x1fea603ca4d180d 0x1c08a47fb8aaa 0x75442d41138226 0x216e2a38bae822b) (w 0x2fa2082c54b0209 0x15344404baf801a 0x1afc36c808c9103 0x26140cb887297d3)))) (q (q (q (w 0x319647f8c6499d3 0x142a675c2a30c41 0x16944744ced8a26 0x33c62b1858c99df) (w 0x2c2a679c3ef0859 0x157a2ccc0370b32 0x31a267ac52b146e 0x10f44124cf786b2)) (q (w 0x10f442e4cf9929e 0x9741244cfb8ffe 0x33fe2eb806719fb 0x33f613e8cd319f9) (w 0x163a680c38915bd 0x75c1414d03873a 0x1e6c2b44d0580ee 0xc7c18d8b4c9a0f))) (w 0x15fc2c0861a9a13 0x253c1ce89a69a17 0x1a1b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,113812943519879),(26,113809588076679),(34,7822338328240803946633),(44,12618090910408166268950),(53,1541626551262151097847801211600902),(99,534854176828936409132123234440),(104,120960977551507),(130,12618090910408166268998),(134,1139543212648358115),(137,117659959230615),(138,1026919683100868776),(149,896376796195283413657660768326),(176,119859250954395),(177,107214867234971),(184,37783211944483109132804113),(188,6937391252185562137352696987500616),(195,95),(215,80273610948643),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(225,14905419600110310195234),(226,873791246241448070),(227,873793445264703622),(234,107214464712872),(243,10847144907794660253702),(244,10847144912192706764806),(251,1035927981531660455),(252,1035927981128999046),(253,1035927981531652230),(257,7302553858654636807934968194465862),(267,128104850071694),(280,163425616307353245215308726278),(281,10994736881380184383498),(289,837765199746654346),(290,1053944579064430763),(291,1053937981860438154),(292,1053944578930204810),(293,1053944579064422538),(299,8633913992245169733770),(326,1414193508872806426),(354,11289668611578937106450),(355,11289920813158069854226),(356,11289920815357093109778),(361,1094477526070542490),(363,837769598330101906),(364,1089973376620331187),(365,1089971177462849682),(366,133053390676114),(372,15532680958410100195348),(374,116560246309013),(379,1378133375638200343),(408,977373487780929670),(447,1612398074985767010),(448,14794739153262386675778),(466,12027664488512367419398),(467,12027736546106405347334),(468,4192714342501109059612010883309064809450373186),(473,127007485706375),(474,8486466158039662133442),(490,2028466291749516073564784185065478),(491,1058466873409495179),(495,2596388618048186536256528225402902),(497,12175256455500821782538),(498,12175328513094859710474),(499,12175328519691929477130),(507,71032730812578761746538634),(508,1053955576194228362),(509,8634058125027780444298),(518,120410617782426),(525,13208337187768711635019),(530,3416427),(533,113813011087375),(540,3039575),(546,18777373889417991571628968973523042310),(559,12470404365078758055954),(560,12470512451469814947858),(561,12470512453668838203410),(565,1414180314733232170),(566,1094495120404332698),(569,1089990970954121427),(570,1089988771796639890),(583,1058466323519676623),(585,16443654365),(587,13892640843),(593,38690090848697360352739384),(599,66499000730108219589451930),(600,139104060407989),(604,4722911475605470642232),(619,9187505488733838868674),(620,8412692696941886718105),(621,13892149319),(622,3481903),(624,13208413748962376736809),(625,9335169527061703000269),(628,136354006220952),(629,819754099772031030),(640,172627285327901),(641,1950088878576943126),(642,93696068076206599713513494),(664,2515266406971510306941989988876316),(665,1558296054712582203),(670,1418704259755442268),(672,13893156879),(686,8929215044004330766538),(690,194620672491619),(691,194621209362531),(692,194621209395299),(693,1094503917571096746),(694,5030641767175432444328564204421298),(695,1859799),(696,16242262243),(707,7627107077052457967525339046019156),(713,190769227186202),(715,1049465718582927530),(716,128106460790951),(719,109413622153383),(726,1288077325875019790),(728,2535600816102142132265419658395682),(729,13282160193960348811304),(730,13282196226605859799080),(737,1117024664621465800),(738,1117020816129196200),(739,1117024664621220008),(746,1540279456911474743),(748,8670992143371883397274),(755,680113918785617934),(759,1135039612953657449),(760,2535581007851665260734022372622370),(763,13429788193594314162220),(766,1085496717980573866),(771,1080994218401956012),(772,1135037413930541228),(773,1135039063399170220),(795,136905372827879),(803,102266259726474),(809,13724936101522781667380),(810,921139219441970303187357958226),(811,1288072926284955665),(814,1058470171139195019),(815,1117027414004367540),(816,129207784562827),(817,1135043461982617780),(838,9335174030110165246157),(843,16175136941),(849,101716369547318),(852,131955220553745),(853,28992077918),(860,14351864145614343323654),(861,120410415939723),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,1288077325875019802),(869,11745468558),(870,133053122240658),(871,3514655),(872,3547451),(873,990912328639144083),(874,1135039063265132714),(877,3514641),(879,3350805),(882,3449113),(883,3514649),(884,3416349),(886,3547421),(887,3383583),(890,2482463),(891,11548112178695171801122),(892,3547423),(893,14499591230488700059682),(894,14499591248083033849922),(895,3187043),(896,2176968032516785356826),(899,2028384577127457100133599765872650),(902,129206508961931),(903,14942313105852063088706),(905,4722789847075960176654),(907,3547439),(909,3186995),(912,3187015),(913,11142315338119445266446),(915,3416435),(916,127007486189710),(918,3547447),(923,3350841),(924,1094495119531794579),(925,3416379),(929,1058466323385409690),(930,80273610948709),(931,3219787),(932,13208413754460270772294),(933,14647165200672710262850),(934,3285347),(935,1035908187906162790),(936,132506990280809),(937,1010196855158188369478356107330),(938,1089951383434608754),(941,3187019),(942,1080944184179867760),(946,3481935),(947,3514703),(948,3187027),(951,28411823044005510519136270),(953,8929066404872709161106),(955,76473450479740094625972418),(958,238048227180570),(959,16242229475),(960,28455207006),(961,3514715),(962,916177787583101432530488442964),(963,702641815480746012),(966,1950089428668301334),(967,316950432973853928304224698400),(968,1116972981198831736),(970,1053922586415644778),(971,125903880405126),(974,8053899350),(975,3449191),(976,4722929499351238295644),(977,1117024664621220017),(983,1711436585998639196),(984,2973999),(985,3481963),(988,13466573562360965169186),(989,15705358563),(991,3088753),(992,3481969),(993,1418692713071067178),(994,13872496542762679066649),(995,96218677321870),(996,13208332681418425950255),(1001,136355079839911),(1003,109962371203209),(1004,2040035),(1005,1859767),(1006,2535600817311215543840439949131810),(1007,16645005533),(1008,391845605993062425),(1010,13893189767),(1011,563003285842886688),(1013,1135039612953886923),(1014,1103501219409182857),(1015,4722789871818260496410),(1016,436896997308579865),(1017,576509136654090295),(1018,28186771550),(1019,123314603015266128867426370),(1020,38689869442725882091987023),(1021,38688983926947801589170246),(1025,623996742093032377857938645192),(1026,104575551798932480008347677),(1031,131955220938849),(1045,684627416971264024),(1046,927841588460920886),(1064,623996742093032377857938653384),(1065,623997044324487280414646960322),(1069,12618009843415447429145),(1082,1080963975791517750),(1083,23287824478),(1085,819735405792378934),(1087,837749804301860922),(1088,4722848418613416312911),(1089,2454431560583041301546289728946210),(1091,927821796849270862),(1093,963869287847886934),(1095,981864992377716826),(1097,136905372336297),(1099,8633918497494601515146),(1100,1053958323832209555),(1102,11326598117525976858630),(1104,316949224343168704206558650393),(1106,8486488679886425268418),(1108,10551947485560401297437),(1110,1053962173465329862),(1112,1135006073687965820),(1114,927841586380546102),(1116,113261912653878),(1117,131955221250102),(1119,1058448728716075162),(1121,96768768458795),(1122,1080977172481187894),(1123,131953610326070),(1124,15089733922307694616582),(1125,14942272563556993163270),(1127,102816485294234),(1128,96768365953177),(1167,1135039612953886924),(1176,113812741644303),(1246,783705507583754289),(1247,1117005965339533409),(1248,136355549659256),(1249,196819561537603),(1250,196819561537571),(1251,1360113478899417105),(1252,1400645325454360590),(1253,9335169526511544508630),(1254,1117019159009239136),(1255,1117019161626460249),(1256,1117024659184681049),(1257,1288079525166710806),(1258,113813010899089),(1259,3449209),(1260,102261024579611),(1261,21269980649851854681295169527417667606),(1262,2596448045819348736855267885908000),(1263,13872496542763753201752),(1264,1035947773545725979),(1265,2892063),(1266,27717009502),(1267,13893189647),(1268,4722911482202540408888),(1269,23690477662),(1270,1080990364070625377),(1271,2028448957264014187371642338213922),(1272,3481959),(1273,38689869460746878073749542),(1274,132502896591014),(1275,4464634545523806421080),(1276,792729753027223687),(1277,13893189703),(1278,127008023109834),(1279,788222854663643278),(1280,13892804747),(1281,129206509478030),(1282,118211392708743),(1283,1058448728514674830),(1284,11142297321521979711530),(1285,136355549151352),(1286,8855419025868775497821),(1287,28723642462),(1288,19261292638),(1289,13892698183),(1290,13892116495),(1291,1288079525166710798),(1292,13355960682153647882282),(1293,11142315338119512449038),(1294,8965991420966902775942),(1295,1288082823433101326),(1296,14020102025499160444981),(1297,1711436585998581813),(1298,12765709902292852490266),(1299,1364642366287462414),(1300,569517102945257209550647640198),(1301,1085496714558021774),(1302,1139543212648317130),(1303,136354006221005),(1304,3121505),(1305,963850593868234838),(1306,576512433309761578),(1307,3514721),(1308,132503500562592),(1309,3449143),(1310,932356186829086859),(1311,8486322025257252274310),(1312,2580767),(1313,707150362641645626),(1314,3121499),(1315,1134987379708313724),(1316,80273610948704),(1317,626467483757186866425871523994),(1318,14765744323),(1319,3383607),(1320,1292563332980850710),(1321,1292563883072208918),(1322,16980418780),(1323,3449175),(1324,2810143),(1325,28413003779752411122581526),(1326,3383639),(1327,9335151511563212128460),(1328,2547999),(1329,4722789852024635015190),(1330,38689426680315922522431502),(1331,9335079443522806939842),(1332,1117010367546597430),(1333,3416445),(1334,963867632808181806),(1335,14315123807345938333762),(1336,3416411),(1337,1090003058870198289),(1338,127008023109774),(1339,118211393167502),(1340,16913465473),(1341,16644964481),(1342,136351656714294),(1343,262466865186225991416331493382),(1344,932353986195153040),(1345,1035945575462789254),(1346,3247018808625516978190),(1347,896312544523829383),(1348,14631485535),(1349,16175136817),(1350,13208413754460270542886),(1351,92919471218833),(1352,14698438810),(1353,100063611895862),(1354,1053905541636317280),(1355,8670987639222433071242),(1356,9298086821201158496334),(1357,1058466323049865370),(1358,119857237196827),(1359,136354877939814),(1360,842269899086741643),(1361,28411527860064937077555214),(1362,100617059377294),(1363,1035930179346415643),(1364,576512431497592846),(1365,136354811551958),(1366,819708464468508697),(1367,138553096110173),(1368,10551947485560669921312),(1369,16711041110),(1370,16174678121),(1371,1414189110826229786),(1372,132502963200105),(1373,3449203),(1374,932341891634348177),(1375,8053997654),(1376,118211392684167),(1377,7651115062),(1378,64987400504012844940984455),(1379,118761685803158),(1380,981863891188064346),(1381,1080983767000817754),(1382,1695939),(1383,8486484158686758821927),(1384,564566854535789587791952896143),(1385,262466865186225991416331452422),(1386,93694924125857056217571350),(1387,16175136943),(1388,14020102025498623565916),(1389,100066833702966),(1390,1080981567977562198),(1391,1135037413930401964),(1392,7651246166),(1393,38690238458685894813351992),(1394,9150670557827942875336),(1395,2170465435547780508135207559380998),(1396,2028448957264014187361744988487686),(1397,2028404384168011861222355525255174),(1398,2028466290842674116885172300431366),(1399,114852675792886373586575389),(1400,113810661818503),(1401,4243016879570600378390),(1402,930969599781064652067789275161),(1403,138550948733084),(1404,9150422825756194070571),(1405,129207784136843),(1406,1711498159119638644),(1407,986402131606552718),(1408,1058466322848465038),(1409,118205889552480),(1410,1139543212648317098),(1411,7505387898412236316570225952514146),(1412,1914089222441615402),(1413,1049465169229701254),(1414,12349341745),(1415,8053850166),(1416,16710811702),(1417,12148146336),(1418,13651108582383788974135),(1419,963849492678582358),(1420,1012721393541574235948188811274),(1421,13892698187),(1422,16616688732438838669006218255830958086),(1423,76472970792326687528386754),(1424,986406529451647123),(1425,2596457950851484377201857268244509),(1426,2028466291749516060052333485178886),(1427,12349448352),(1428,15532703509397612847192),(1429,990912329109119178),(1430,986403780672577675),(1431,21140340830),(1432,129207314800838),(1433,819734300642893839),(1434,819750799357165583),(1435,86745150360733360006561824),(1436,316941969976585270535435534358),(1437,1288077324331466777),(1438,2842911),(1439,4612231017210527285304),(1440,4722803383716721393696),(1441,1053937981860438159),(1442,132506990731433),(1443,563003285842837578),(1444,12507189738243388162054),(1445,157783878352922),(1446,810743601982406702),(1447,8634067138824709456076),(1448,28411823044005510519111694),(1449,132506990739625),(1450,13356005721448725102666),(1451,136905372786864),(1452,7637771781922016583734),(1453,12765628834750780792861),(1454,10551960980964577091606),(1455,4722929494952654913628),(1456,702645114417455128),(1457,1040428282691272873),(1458,12175256455500821782571),(1459,102816552386614),(1460,1139539913509396685),(1461,4612122919274464084000),(1462,576512431497625622),(1463,1292563883072307222),(1464,1396163716999209010),(1465,4464503924086947323918),(1466,1247046469598402444111371694857565554346160134192789567782743683227720),(1467,28413003779752412666134554),(1468,123314123386402266375880770),(1469,101166412464273),(1470,8154037394664548139040),(1471,120960976576539),(1472,544759810696981091521898217497),(1473,4722789871266356789270),(1474,27918336094),(1475,38690238350587407785787421),(1476,11342651537),(1477,14020102025499160502380),(1478,4722929496601989464156),(1479,1094477525197996179),(1480,576529479028686940),(1481,15052993570294320398402),(1482,2068998919981883390543564107759622),(1483,3514711),(1484,38690090763120168722120729),(1485,13651153627726985224245),(1486,576512433309761562),(1487,4722789853673566847002),(1488,1288079523354746894),(1489,11812470841),(1490,132506923172013),(1491,69823878752919380542677186),(1492,129207784521837),(1493,9298240006267967611082),(1494,76171182131347190535807180),(1495,8929066404873044705419),(1496,7158129430352400441490),(1497,139104396075184),(1498,103370794952484059514847247),(1499,120960977551387),(1500,1288114711418036256),(1501,1085496718383251629),(1502,1558314196654506013),(1503,9335169527061367455956),(1504,16175169711),(1505,9187505488733100589209),(1506,96218677100583),(1507,16617195862012337906097615701350211602),(1508,76472970792326687394119834),(1509,139104395583661),(1510,103367400792108542938767439),(1511,4722888963654916227154),(1512,7627077366491404415415201427030088),(1513,114852675792889121291837497),(1514,73148646126798443791212718),(1515,111833755868118619438080050),(1516,873796744135131270),(1517,16175169681),(1518,139104396075153),(1519,9335169527061367455961),(1520,127007486197961),(1521,111838699131638170830815282),(1522,14020102025498824892461),(1523,131955220938848),(1524,1582191371073917348503010435743750),(1525,9335169527061367455945),(1526,136905372786863),(1527,6937420966373282454330931436748870),(1528,7158124910807975280774),(1529,16175136913),(1530,16174424169),(1531,7933032296885276205190),(1532,1053944573828915243),(1533,1612398074918617126),(1534,70730278001249820706291850),(1535,1085496717980950733),(1536,1026915284316037259),(1537,132503500488849),(1538,132503500464273),(1539,599233709292125307270466224332),(1540,8412710713539151020189),(1541,68916852301775236653883546),(1542,1058470171944542378),(1543,132506923630797),(1544,1612416766616059942),(1545,2089335797133173826439968242941962),(1546,75264524651118265860980930),(1547,136901010129049),(1548,599229175598864247485581377675),(1549,247614002861602096447494873094),(1550,6862837375892594237487),(1551,10551960978765352484889),(1552,1878064824006098994),(1553,623994928667413969166757707983),(1554,1950085030084952102),(1555,262473514573395310948597170186),(1556,11437499272096421175334),(1557,120410416398475),(1558,8486479672687170502850),(1559,29922832695026112912244742),(1560,1040451924875927757),(1561,8929215044004330725581),(1562,120410080493661),(1563,8296213658008971232580548394459150),(1564,1089992620221554834),(1565,1035927976296177703),(1566,9298244509316563935374),(1567,1414162722278776874),(1568,1049465171377447046),(1569,14020102025498824941675),(1570,1035947225669755014),(1571,13651113095330943262770),(1572,129207784546474),(1573,113259361722383),(1574,113259362263136),(1575,4722789864668481716246),(1576,5111761478491907765276557250854944),(1577,117655328178255),(1578,1080990361252012111),(1579,927843788289327131),(1580,1080966175620202523),(1581,871548477895258300936769241117),(1582,1080981572138311766),(1583,1089968428347703312),(1584,8929034874177625145458),(1585,1026919682966675591),(1586,837768498281513018),(1587,1062949579429642294),(1588,8412526042313250930856),(1589,132502963724459),(1590,101716571013289),(1591,139104597278893),(1592,1135026963334570077),(1593,131953878761530),(1594,1080983771161567322),(1595,9150287705671201398812),(1596,9150566928848098377817),(1597,837755298839748666),(1598,1139543212648366256),(1599,224308023312483),(1600,16107815056),(1601,8634062630277010899082),(1602,1080992560543703057),(1603,981897974974726161),(1604,9298248997517256466510),(1605,9298248963432396005392),(1606,8929205985121787617370),(1607,73146911988722732079726738),(1608,7600878270131204579382),(1609,8486321992267675230262),(1610,6494015110253986848910),(1611,1026923531257372819),(1612,1058470170803527855),(1613,5030641769895663112414069523923122),(1614,963883579619418198),(1615,113257281749009),(1616,8412557572458511982762),(1617,136901010202784),(1618,788223404620783751),(1619,15385147569556775780426),(1620,96768768532615),(1621,1711436585663078508),(1622,1058466873409249419),(1623,1053944579802652841),(1624,111225898316026438285582384),(1625,132506721837225),(1626,104576031423286146071388186),(1627,990912328639144093),(1628,13355929156955920621615),(1629,11326751249810657181730),(1630,83568655515672),(1631,16174678189),(1632,117657945710681),(1633,136349643120727),(1634,1711436585461702748),(1635,100617126486176),(1636,100617059377312),(1637,136353804386393),(1638,7896134288640320413774),(1639,1053925882802675799),(1640,1089954680358510679),(1641,96768768655499),(1642,65289927187896921448718471),(1643,1080992563093913697),(1644,1135022565288525917),(1645,1085467577835462710),(1646,918845935957803149),(1647,819740898048262171),(1648,819754100107386934),(1649,927841582420713487),(1650,16617053857906804222925970537476907014),(1651,1425454),(1652,138548935098401),(1653,132506721837201),(1654,120410617364573),(1655,8855256877040266960950),(1656,13208386729564038815782),(1657,129207314800782),(1658,1062191243945206863271234371613),(1659,9335079418780842295464),(1660,1135020365459718241),(1661,927827294809759772),(1662,8744810635517526139046),(1663,130305752514731),(1664,1135037413930377388),(1665,13208337187767973437478),(1666,96768767614991),(1667,224308023345251),(1668,833266548055834670),(1669,16175112368),(1670,9298194954321929101383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7267eccfd0c3d 0x1c01683070ce2 0x340668085c485bb 0x343e3c58a6b1989) (w 0x10b21fdc3fb1505 0x10fc4114d1180ce 0x345621e894c9a27 0x345e4d385a51375)) (q (w 0x10ba0b8c64502e1 0x19c1214d19812e 0x2c9268dc5dd0bb6 0x31243054d1d8736) (w 0x16944db4d1f8bba 0x4c5f84d219346 0x754631800f1a47 0x1d3a692c2950532))) (q (q (w 0xa54631800f0026 0x4c3c84d278532 0x2664694c009001e 0x259402c89529a57) (w 0x19144b14d2d9302 0xf6c2e94d2f92be 0x34ce1f787e49a63 0x187a69ac4b3084d)) (q (w 0xf440244d378c06 0x34e6401850c8093 0x2c269dc41500e9 0xd1c6344d3d812e) (w 0x175c2134d3f8692 0x18ba514ca290c3e 0x19144ce4d4188ae 0x31824cec999132a)))) (q (q (q (w 0x4c3c88a470c8a 0x26764ce8009001e 0x6fa6a1c23d0bb9 0x15f4004800f0026) (w 0x26d432289b09a8b 0x21c429089729a8f 0x352e32288ec9a93 0x30b66168377084d)) (q (w 0x1b126a6c5a50d09 0x1b126a7c139026e 0xfd45964d5181de 0x354e1518280965b) (w 0x18ca1d6c3ad0851 0x7c414244398872 0x347c13185dc8c67 0x187c680862084c7))) (q (q (w 0x33b62268cec9a03 0x1e826aac05f1a21 0xab431047a18d5a 0x157c51887ae9aaf) (w 0x3566156861e9463 0x18826adc7e315f9 0x357e1568d5d8b76 0x2ec26b0c29916c5)) (q (w 0xddc1da4d6382b2 0x35826b2c3ef1662 0x131c3414d67847a 0x35a635685f10b62) (w 0x35126b5c2bf05fd 0x108a6b6c2ef18da 0x20aa6b7ca0f0ece 0x24420800f0026))))) (q (q (q (q (w 0x243ca482b9082 0x35c64c68013001e 0x35ce00980090375 0x4c0078009110d) (w 0x7b413e4d759286 0x78446c4d77855a 0x4ec4304d79928a 0x35f60c58a171af7)) (q (w 0x164418184a50c69 0x1cf44f88a3b1576 0x8ac0f083370e7e 0x35c42b189f5169a) (w 0x6e40dd874f160a 0x319415f81d51a8a 0x6e61ac834d06ba 0x12962bf85810c31))) (q (q (w 0x1cf61ae83590012 0x31840dc84a5001d 0x19a444586670cca 0xd741ac866b09d6) (w 0x129400941b98e7a 0x6e61ac835d0372 0x6e439ec2ad1125 0x27d62b1896a8373)) (q (w 0x31a25a6c14b1af5 0x88413e4d7b9a16 0x3c441c4d7f83ae 0x8ac4734d818206) (w 0x134c5a04d8391a6 0x61c4c088490d6a 0x292428d888e9b0b 0x3c00980090f0e)))) (q (q (q (w 0x4c0048a489b0f 0x67c3fe4d89801e 0x9241404d8b8342 0x215a6c6c005005e) (w 0x3cc47b4d8f827a 0x3cc46d4d919062 0x210a6c0cd81105e 0x20526c9c1e101e2)) (q (w 0x5a6cac1990336 0x25e46c44d97801e 0x4c004874e9b13 0x31826ccc989001e) (w 0x30943554c618026 0x23dc08188d2984b 0x2ba26cdc66f0ce2 0x1abc3c04d9d880a))) (q (q (w 0x368608183009b3f 0x9ba6d1c13b183d 0xaf41814da58442 0x182a6d4c0bb1b4f) (w 0xb9c0e14415882a 0x24fa6d5c57b0402 0x2e5c6964dad8116 0x239c0f0899e9b5f)) (q (w 0x32e26d8c2731436 0x164c27d4db38bca 0x36d60f682828b27 0x24ea6dbc07f0315) (w 0x148c3874db987de 0x96e12d82489b77 0x2e4a6dec5271105 0x17826dfc5270a46)))))) (q (q (q (q (q (w 0x149c6dd4dc187ea 0x370e3cc85669b77 0x36e26e2c4471b7d 0xc343634db98876) (w 0x19fc34c4dc78622 0x1dc679467f8c2a 0x372e226862e9b93 0x1b4a629cc531275)) (q (w 0x2541d94dcd88e2 0x2c6e03b8b1a9b9f 0x173a550c08f1541 0x69c42f4dd18f66) (w 0x37561f780d09ba7 0xd2c662852b10bd 0x376656e89529baf 0x10b26edc1470d71))) (q (q (w 0x4ec42f45d78bae 0x17946e88d9e9bbb 0x1df63be86aa9b3f 0x377e14e82971115) (w 0xfbc4a8814b1449 0xf245984de187a6 0xbc58586209bc7 0x2e726f2c27d0502)) (q (w 0x2a264a88a890296 0x2b726f3c35b1115 0x230a56ec2a1053e 0x230e0c5833b00ee) (w 0xd6c6f4c32b1115 0x37ae0d3835706da 0x287a6f6c0770505 0x20e46c08ad51a0a)))) (q (q (q (w 0x230c09d885f1bd6 0x1b4439686f915ba 0x2b564a988db0d56 0x189456a86ad157d) (w 0x284459788c295ab 0x2b5656a88f69187 0x2b5256ec1d704f9 0x1ac44a94ad5830e)) (q (w 0xa6414a888a9bdf 0x254a6f8cdeb06ae 0x37626f9c8110896 0x9ea6fac2a1053e) (w 0x287c181807703ae 0x37c411088391b02 0x1cb4368885f066e 0x2e74355813b0df2))) (q (q (w 0xafc0c389530d62 0x23dc6fa88db12be 0x379e1ab8de69beb 0x20e256acad51be9) (w 0x65c0cd885f1be2 0xcec520818e9beb 0x2b546fa89529bef 0x37e6290895095ab)) (q (w 0x18826fdc43d1275 0x3fc35c45b98b72 0x37fe1e886209bfb 0x2562700c6a50c3d) (w 0xac1984e038cda 0xbbc178812d0252 0x38160c388c28663 0x2c2a461c13b1185))))) (q (q (q (q (w 0x332c4f44e07805e 0x1c9c09a8bd69c13 0x2f5e5448b85173a 0x3822705c0770501) (w 0xafc5ce4e09830e 0xa641ac888a9c1b 0x2b544b18e0f852a 0x86c63e8cae9c23)) (q (w 0x2b541af89629c27 0x230e46188f69c2b 0x4ec4a986b51c09 0x217c4b089531bea) (w 0x381647b8e111c2a 0x230a708c6b31a99 0x25744a986b7030e 0x38144a98df50372))) (q (q (w 0x2b544b1835f10be 0x230e56a89631c1e 0x222a56ac73b0519 0x197454b4df586ba) (w 0xef42da465d87de 0x2e722dac58d0b22 0x1aac39682bd1b52 0x1e642b484e09b53)) (q (w 0x381635c86c30d82 0x383e2f685671971 0x70c2b2864d0c61 0x2ec36286c30f36) (w 0x30a46b581df03b2 0xc445754e15857e 0x7641298aea9c2f 0x9c413a869d03be)))) (q (q (q (w 0x10b428680770a26 0x4d40a5814712a2 0xcdc61f833b057a 0x386644489551222) (w 0x288c2c6864f1b79 0x15840f086990d3a 0x177c2f089590bc6 0x386411082230ad6)) (q (w 0x1ac444489111bc2 0x9d40f08ae08ad7 0x3fc7024dbd8c4a 0x381615a8335031e) (w 0xbf407f830d1c2d 0x7846d48e050606 0x1aac3968a0f0d9e 0x88c11487f50f3e))) (q (q (w 0x24ec0458dbd15c2 0x22244aa89110ad6 0x1e0c4b088bd11b6 0x1aac3688717141e) (w 0x1fd43cf89e50fc6 0x258c4a986b1030e 0x37aa2b5c5c90c4a 0x76417e4dbd850e)) (q (w 0x230c2b54deb8622 0x6a45d1456b91ee 0x1fc0c288110602 0x7841378275050e) (w 0x4ec42f866d12b2 0x15ac4ad822b0676 0x1c5c46188bd11b6 0x1ac435586d10e5a))))))) (q (q (q (q (q (q (w 0x23dc0c3896312a6 0x9d40c283028ad7 0x1e842898bd69c0b 0x15ac4af8d2f057e) (w 0x61c47b88db12c2 0x15ae4b189530d62 0x22c49d8de10859 0x50c6ed4bd780ee)) (q (w 0x1c5c6de82729bb7 0x1b44146813b10be 0x36ac5f14dbd8d56 0x385446486c30f36) (w 0x20e46de81e103be 0xa340a18bd7143e 0x1cb450787830d9e 0x1fd455d86ab0da2))) (q (q (w 0x8ac4ad82230452 0x222435882bf146a 0x19944af891112aa 0x236c0c389530ad6) (w 0x23dc4b188c3117a 0x2f5e07c8dfc8ad7 0x2c725f1c26d0605 0x88c11481df03b2)) (q (w 0x378628c869a9b7b 0x383a6fec22b1469 0x341c2704e0f8f36 0x385615e8b1d0d8a) (w 0x377270bcc7d12b9 0x386e19d8e1986be 0xa1c2d185a51c2d 0x7401282730b1e)))) (q (q (q (w 0x9cc1438c7c9c2f 0x168c2d2802112ba 0x1e6c2b4858d0b22 0x385470b83011b8e) (w 0x256c70d82290446 0x78444489551222 0x38561158e1a98fb 0x88c1868e1715d5)) (q (w 0x37ac17e83030452 0x22244aa8911066e 0xafc63e4deb83c2 0x1e7c70a895b1bd6) (w 0x36a439d87170e5a 0x7845c286ab0fea 0x36a61ac8df498fb 0x31f635a8c7d1c05))) (q (q (w 0x70c2b286490c61 0x38641464deb8f32 0x2e1439d8c7d12be 0x230c45e88db11ee) (w 0x258435a81870ad6 0x36e42f04c7d92a6 0xcdc4ad82211512 0x257c3bf82bf1bfa)) (q (w 0x16145c2873b0cca 0x6e44ae86b711b6 0x19ec0c388f70f3a 0x15ac63e88c3117a) (w 0x20c361456b92a6 0x310459848c3810e 0x31f6151861e9513 0x135637e877b09a9))))) (q (q (q (q (w 0x187c31086051829 0x1bf611583368c0b 0x384a3bdc5631b3d 0x158c31a4c15853a) (w 0x334c124827c9b73 0x15aa701c1eb1beb 0x1fc4084e138cd6 0x1ee63dc85f69c2b)) (q (w 0x174a70bc3d30851 0x38662b18b85084a 0x285a70dc7ad0b69 0x2c6c2e84e1d8116) (w 0x72c19883069637 0x9540354e1f85d6 0x3ac077840b009a 0x2d740b6833b0d3a))) (q (q (w 0x1be437686d114d6 0x13609d87930f16 0x1ae2b5831f1bcd 0x1ac1b682ab1bcd) (w 0x15ac18f8da880d7 0xdb41558da882db 0x1914439416d82da 0x130c68a425590de)) (q (w 0x1bb644e82c88817 0x1e2e4dd851912e5 0x157a44ec44b1369 0x1bd413a440b8816) (w 0x11342ea46f5831a 0x36a604d82829a2b 0x388627585bf11d1 0x388e1b783730959)))) (q (q (q (w 0x1bb60da80c10dd9 0x38962af84491b7d 0x2dbe0818b6f0d91 0x4ba713c0990f8d) (w 0xabc4494e298976 0x38b603f8aa89c57 0x16b2717c09b0509 0x130c4114e3180ee)) (q (w 0x33e2205c40b0abe 0x102c719ccfb0a56 0x38d6225886c8817 0x38de47285b711d1) (w 0x208271cc3d1008d 0x2ce271dc94b087a 0x130c4d94b39827a 0x25fa71ec55f0896))) (q (q (w 0x14646434e3f8d5e 0x14644ed4c878abe 0x390621d894e93b7 0x8e42fe4e43936a) (w 0x3916045818c8bfb 0x3c6b94e4781e6 0x146c59b4d7383aa 0x127c27c4b379152)) (q (w 0x3c0af4e498f06 0x39c0974e4b8026 0xffc0438ce49c9b 0x13ec5d0845d08f2) (w 0x29c41df86f909f2 0x146c5c286ab1682 0x21c44db8ce5827a 0x393e49989971156)))))) (q (q (q (q (q (w 0x2d045078e4916d9 0x2ce628d8b389c93 0x2db45cb84f30951 0x3182279ca0f1682) (w 0x30dc5c94c61932a 0x209428c88129ca3 0x35cc72583449ca7 0x14a42928b929cab)) (q (w 0x39660a58e489caf 0x396e6278c5716d9 0x39260a5851b1c91 0x1df272ec22b0ef9) (w 0x15dc3414e5f98ae 0x40c46e4e618af6 0x5145744e6392a2 0x399e3678ba09ccb))) (q (q (w 0x2e1453883ff09f5 0x339442f4e698a2e 0x24444aa888912a2 0x45472a4e6b92be) (w 0x240098d969cab 0x39b6295886e9b2f 0xde41c285430a1d 0x23ba1c3c37b070e)) (q (w 0x52c46945438fce 0x14d4072817c9cdf 0x241450d89a881cb 0x2be657c89ac8a6b) (w 0x36fa083c6e1020d 0xabc6ae46e1886e 0x27264e483029ce3 0x2412739c0410251)))) (q (q (q (w 0x7846814e758876 0x2d1e22b8b469a07 0x252273bc39d0b21 0x1e1a73cc9470bca) (w 0x39ee00780090026 0x1d7273ace7511e9 0x39f600780090026 0x228c4c7892b13dd)) (q (w 0x26bc28c896c93df 0x221e21d88869cff 0x143a37bc6f70631 0x3a0e1e98e818a26) (w 0x12aa742c45115d1 0x11aa68ec4a91a3a 0xf8427e446b8456 0x65c42b4e878292))) (q (q (w 0x3a2e0f08cf09d13 0x65c746c13b0315 0x26a40dc89ac9d1f 0x22c7474e91935e) (w 0x3a3e481894710d6 0x218404581971af9 0x2422749c8f9127a 0x353648089051a9a)) (q (w 0x3a561ae83591a89 0x3a5e0cb819d0ffd 0x3a661ae83591a55 0x21c474dc13b156d) (w 0x2e1c67d4e9d9212 0x2e847494cfb99f2 0x3a7e0ce88089d27 0x3a8635b86b11369))))) (q (q (q (q (w 0x3a8e482822b1351 0x23d2601c1ab1805 0x30744824ea58116 0x2b5656a86f0983b) (w 0x3a9e68f85811ae5 0x215a754c19716b9 0x346a749cd7d1d26 0x27946ad4eab8b02)) (q (w 0x314e629895c9ab7 0x23da756c19510c5 0xfd40e24ddd9bba 0x4ec3be4eaf86f2) (w 0x2cde0cb8b369d63 0x13ca759c2ad1765 0x2042279c4c501e6 0x244474e2d9c5a))) (q (q (w 0x25aa75ac013001e 0x392648088691c92 0x3ade0cd8197104d 0x34da73ec9911cf9) (w 0xe744d04d37854e 0x20dc269894c9d73 0x27464e8843b1d77 0x3af64b9814b1211)) (q (w 0x1ff275ac9691d69 0x3aec21e882309a6 0x20646cb4ebb8abe 0x209c0d187fe9d7f) (w 0x134c4dd4d8b9b16 0x315c59d4ec1909a 0x14ac4384ec3906e 0x2174295894e9d8b)))) (q (q (q (w 0x157c28c8cf89d8f 0x26d4295886c99f3 0x3b2e763843b1d93 0x3b3675d85191d81) (w 0x3b3e15282b11cf9 0x33e2762cec51375 0x36dc4084cf99d9a 0xe1e0b183869b6f)) (q (w 0x3b3615581a91945 0x157a768c1a906d9 0x1ff24e8c9eb13a2 0x28e2769c19d0336) (w 0x10ec6ba4ed5863e 0x39e44a74ed79cfa 0x3b6e30a843b1db3 0x1a6a76ecb3f18c1))) (q (q (w 0x3b7e4b189611a5e 0x31820f4c1ff03d1 0x295c5da4ee186ae 0x2a5a5dac7f51552) (w 0x3cc5da4ee387de 0x168c57e86189dcb 0x6a45934afd8d06 0x2e3430786829dcf)) (q (w 0x253a774c7f513ae 0x3bae079819b189e 0x66c5be819b1701 0xd6c1ab8eb496fb) (w 0x315662a89449703 0x24f25bec4c516f9 0x120c1d44eed989e 0x27dc223840513ae)))))))) (q (q (q (q (q (q (q (w 0xea65a087f50b4a 0x1dfc777c5f91a35 0x274a778c67506ba 0x24f44a5805914b2) (w 0x66c5be8c4f11ea 0x3bce33880f3098a 0x3cc262819b1769 0x1f9c7764ef39de6)) (q (w 0x3cc262819b1dd6 0x25bc4ed89b09dd7 0x2ed477549db936a 0x3cc262819b16fa) (w 0x2eaa5becef3069a 0x18fe28685110c7e 0x6340c4808b18ad 0x1ae0d4806a9dd7))) (q (q (w 0x394c4ba8c79190d 0x2bda63ccebb19f2 0x25d2643c2ab1da2 0x202267cc90b0296) (w 0x62403f88130296 0xe3c2764eed831a 0x22c476e8d2a89db 0x30061ad8c009dbb)) (q (w 0x142274ece9d1359 0xfc44fe4ef382aa 0x241450b896e9deb 0x157c729844b00fe) (w 0x27da4f5ca1113d6 0x332c4ae89591a5e 0x2cfc4d84e5392c2 0x277c4344ef7936a)))) (q (q (q (w 0x8ac4d74ef984aa 0x1f8c57e4efb9216 0x394c32289e50faa 0x2b0c4b189611996) (w 0xbd433b866b0cea 0x2bf63388b7d0232 0x26b457c877b1365 0x1dee4dd89b7134a)) (q (w 0x25824dfc9bf1365 0x134c77ec6770cd6 0x3bde77b89b29dff 0x27b440f8c8b13bd) (w 0x343c2af4f019046 0x26e44d5886f0a56 0x3c0e12085e09a1f 0x242457c850110e1))) (q (q (w 0x178c5f58ae48a03 0x158c28984250b9e 0x256c5a08b850456 0x25641a68eef11ee) (w 0x2b0c3ed835d12ae 0xbd433b86710cea 0x6e45be819b04d2 0x255e5be8eff15fa)) (q (w 0x22c752814b1279 0x3172572c18d0312 0x2fae4ab8b7d0cee 0x217c0f185251835) (w 0x183c035858d0b16 0x112c2208cb91022 0x158c22384250f3e 0x256c5c287f51682))))) (q (q (q (q (w 0x257c4ac895d11ee 0x31ec47c4c5d92aa 0x1ac1f78e6a9e0b 0x112c3308811152e) (w 0x66c33b895d18ba 0x3bfc20c82690efe 0x2df4338867517d6 0x255e57e834d12ae)) (q (w 0x39f257eccf50e81 0x2ada5bec35706b6 0x2df462c886d15fa 0x2ade4da89051352) (w 0xd5c57ec35b1ae1 0x20ac1ab8eb697d7 0xdb412f87fd190e 0xd5c6cb4c5d8322))) (q (q (w 0x67474b88199032 0x365e601881c99eb 0x36da72dcbb51cb5 0x312c7494db79bba) (w 0x3a4e09e88f89bbb 0xd5c4154eff90ae 0x35147538d1a9e0f 0x3a72753c35706b6)) (q (w 0x2c647124b2f965e 0x51c33b8cbd1996 0x283c3c486cf0316 0x1ff40ce807f13ca) (w 0x20a44198831109a 0x1ff64ab82f5107e 0x22c44ce8d5b1a35 0xd5c1b6835b055a)))) (q (q (q (w 0x102a6adc269034e 0x1b3c5578db70cba 0x27945078b410f12 0x3a32712ce9704d2) (w 0x2424411887100fe 0x3a3674b8db70986 0x28466ad8e251422 0x17c138870d1895)) (q (w 0xa1c13182210486 0x9a40d3836d06b6 0x27ac611840a9ab7 0x356c74b8db71d1a) (w 0x1aac3c486cf0e2e 0x1f6c50889e5141e 0x19ac3fe86770ce2 0x3b9c6438f068ffb))) (q (q (w 0x2d04295882693d7 0x213462e89eb1996 0x397c75249eb8146 0x1c5c138870d0116) (w 0x1aac110824300be 0x3a9c14382a504c6 0x6ac5c48c0306da 0x1ff433b87db13d6)) (q (w 0x90e4ab82690cd6 0x207440f85e51961 0x351c62347fd904a 0x310a4f5c9b11352) (w 0x269c4d1899f0c8a 0x11444414a119342 0x1a0c17084030bda 0x386465c8bcf0c62)))))) (q (q (q (q (q (w 0x8ac2b18645167e 0x32f466588491096 0x20c442688451086 0x27943ea88291066) (w 0x310e5c28727084a 0x1df462581851769 0x33d4261822b1436 0x34ac6f38beb18ca)) (q (w 0x31761ad86ab0e2e 0x1ff403f844b0a69 0x3174156877b13da 0x1c5c4f287bd04d2) (w 0x284229ac2870d56 0x31944588db30ac6 0x3b3c3bd8c6117d6 0xd6c29a8c051712))) (q (q (w 0x9a40d3835706da 0x2e1421289e50fc6 0x4bc17683068a6b 0xf241e683d11502) (w 0x247c2bf88510716 0x112c62c818a85db 0x22941768f0100fe 0x102c0748aaf070e)) (q (w 0x36dc7468e5b1682 0x1f543c482691d2e 0x14d450786cf13ca 0x19c417a89571886) (w 0x90c33586750cee 0x242c77d8eb085db 0x2d0455b8ef90a56 0x21b21c3c9e50faa)))) (q (q (q (w 0x1f541c381971df2 0x14ac4b1438793ca 0xf46261885f1dbe 0xbb46018b89070e) (w 0x1f8c6218535165e 0x19dc338866b13ca 0x255c17a86750486 0xc2433b8e088487)) (q (w 0x213433888490c8a 0xc8c4ab83211096 0xa9c5d242438486 0xc8e1af824285db) (w 0x2a5a1c3ce5d1089 0xe1c29ac3ef0e1a 0x22c41b86750efe 0x20ec367818b00ee))) (q (q (w 0x19c44248ce5141e 0x20cc414883f04d2 0xc8c413813b1d6e 0x25121c3c9571062) (w 0xaac6ba470d8876 0x6ac1b68b2706b2 0x10ec767477b901e 0x6ac1b683590556)) (q (w 0x39ea3bdc77b101e 0x219c1ac883f8556 0x65c74b836d164e 0x6ac0b648518322) (w 0x2d744e988609503 0x22c29a894c90c3 0x283c367818b00ee 0x21c4727813b12e6))))) (q (q (q (q (w 0x1dfc191866b1212 0x14d613486710cea 0x2ade03f81ab1045 0x1aac368866b0a01) (w 0x140619182690a6a 0x120c4e289c315d1 0x277c22380830b4a 0xfbc5068d7d1c92)) (q (w 0x40407d8661152e 0x2d047308bb5080a 0x1b3c4f287d50986 0x9a43fa879f141e) (w 0x2a065408db68a6b 0x2d0463d865d11f1 0x1dec54084c30a6a 0x9a43bf8a0f0d9e))) (q (q (w 0x90c1348ef10cee 0x14041c383210646 0x2c1a29ac6710cea 0x4d4553877b8ac6) (w 0x312c6ee8e3b0316 0x1dec4354b079d1e 0x4d4553813b10de 0xf4c1158a188ef7)) (q (w 0x10b440e881b1042 0x62a50cc07700fe 0x286650c8d7d0ef6 0x149403f84491ca1) (w 0x21f447888571012 0x10142898b071432 0x31943bd8e5c9433 0xd741ac8d871ae2)))) (q (q (q (w 0x144c52a8a191712 0x2a042618b411cc2 0x1b3c21287270cee 0x27945078b850faa) (w 0x90c28086750a6a 0x214433883870646 0xe1c19083230486 0x255c335884a8487)) (q (w 0xe1e2f28b8c8647 0x140603f84431ca1 0x2e241a383491a51 0x3bf425e85011046) (w 0x2d0450783bf0d9e 0x265c4cc8ec510e2 0xd2c33589331156 0x21c2191c3230486))) (q (q (w 0x65c33585018696 0x90a191c2430646 0x330c65e45358696 0x14d4413852b1682) (w 0x255c426867b05ea 0x14d475b477b8646 0x1ff440d45358ef6 0x21460d58b7a8ef7)) (q (w 0x38b462584c31769 0x102c64e49579552 0x178250cc9e50f12 0x3443f28a818376) (w 0x2abc52683ef07ae 0x2bba1ebcb410a26 0x34bc4b183ef1752 0xf5c2618e6b10be))))))) (q (q (q (q (q (q (w 0x19ec4f287e31432 0x2866513827087af 0x14ac513c8671cf5 0x22c444584c31682) (w 0x90c1a58349068e 0x3b22583c6770646 0x1f545a08f010896 0x130c6ec4b2f93ca)) (q (w 0x2cbe33d8b2f16f7 0x2d042898d39155d 0x1704183834107a2 0x1f8c07486210422) (w 0xd2c4f2895707ae 0x19d4338877f0486 0x73433b83230cf6 0xc8458382ad1712))) (q (q (w 0x2c1c5c48b2f0a6a 0x90c1a586710cee 0xc8e33a85350646 0x90c191834b1d2d) (w 0xd1c1a4883e87a3 0x65c1a5886706da 0xc84191819107a2 0x5a191c2430a6a)) (q (w 0xc8a1e8c44b0fca 0x31da121c243069a 0x2572191cec10a56 0x25ba1ebc847098a) (w 0x22744124535998a 0x2276667895a907f 0x255e41884c511ed 0x2c1e41384c510bd)))) (q (q (q (w 0x1225d2c64513ed 0x99c69d4049843a 0x99e13384149753 0x3b3a20ac1b11b55) (w 0x26246934bb58556 0x15262a48ea89313 0x22922a7c54f1d0d 0xbc16e4385870a)) (q (w 0x22963588aee85bb 0xcc2577c6b31961 0x6cc38343318396 0x310e1778e1e8e0f) (w 0x391a62ec1b51b79 0x154c5bb45518aa2 0x2cde2a28b3696ef 0x302a3dcc5790f71))) (q (q (w 0x1ab45714c0b9522 0x2c760da8b1c95c7 0x2ce2302c1d10c09 0x155462745458a8a) (w 0x2ce62a38e3c8aab 0x30da627c54d1add 0x151c20545538aa6 0x151e2a58d1c8817)) (q (w 0x32d22a5c6b11bc1 0xaa4302454d8a9a 0x15160cb85448553 0x5c3c88171148d) (w 0x22920b8c7550f0e 0x22c44ce8a270bca 0x2682302cd711cfa 0x3c024f5c9b313d6))))) (q (q (q (q (w 0xe3c5fe4c378896 0x11d664184750912 0x112c409851b0ffd 0x35ca506cb41141a) (w 0x158c3a74bfd84ba 0x31ee1558cc698ef 0x1a62643c5e512f9 0x29ac29686830b62)) (q (w 0x2e143d0831513ae 0xc563228b3f0fea 0x2e5264ec5e90385 0x12ac043808308b6) (w 0x15442d7818d0952 0x20f44fb868301e6 0x22444c189191986 0x1aac37c89e50faa))) (q (q (w 0x1d4a2a8c7f514ae 0x27dc57784bf098e 0x19d403f897b0aa6 0x69c40a89bd10c6) (w 0x1ef437c85510356 0x64413489e50d56 0x19144bb88911232 0x220a2a8c2431306)) (q (w 0x17ac2f684510572 0x158c65c8bcf0c62 0x2aec3c087b30c8a 0xab46c447538fea) (w 0x23ec1a483470c42 0x224448c897d0ea6 0x1f5432286830b46 0x1d4e121898513ca)))) (q (q (q (w 0x18c4119858904e9 0x1c7418b82f70382 0x1afc00187310e12 0x69c43181390d7a) (w 0x3ec08080f3107a 0x24640c88aa90316 0x1be43c084dd1122 0x8243fa8abb0d56)) (q (w 0x1fc5f9881485ef 0x20f40d388628e13 0xbdc398c0f30276 0x17243848aa90316) (w 0x27a434185a30ea6 0x1f54322819105ea 0x261435586f913ca 0x14bc3d042f78486))) (q (q (w 0x218c03f85531726 0x131c0d581a7102a 0x1be417b8ccb097e 0x25fc33a897b0d56) (w 0x254c4c289810aa2 0x24644c1889112ee 0x2aa17bc1910486 0x2cc468640ab9516)) (q (w 0x19c417b452f872e 0x4ec1a688fa85ef 0x20f40d388630aa3 0x644554818b01e6) (w 0x2cea2a9ca0f0d9e 0x6a441e88630aa2 0x154c03f88150356 0x90c4a98a0f0d9e)))))) (q (q (q (q (q (w 0x24fa17bc2f70322 0x1cc40c5455199e6 0x283c36781911552 0xbde33582f68aa7) (w 0x2072384c0f316b9 0x1cc61158ea30522 0x3b541a483471b11 0x115c43b88048ea7)) (q (w 0x21de4b98d491212 0x34ac44584c913d1 0x26ea4dec82b133a 0x283a43bc87110ee) (w 0x332c41e80f31b5e 0x2cfc68b4a8b92a6 0x6643ff4cb18972 0x261455787a08fff))) (q (q (w 0x2e8265ac9831302 0x21cc03f8cb9832a 0x32d265ec82512ea 0x26f2663c2430696) (w 0x34aa4dec309063e 0x2a2a667c35706b6 0x7f46b44a8b8486 0x14745ce8d890572)) (q (w 0x1e840a583570d32 0x259465a88fb0c8a 0x254c4c0898512fe 0x1f5448c89831122) (w 0xdb412f89e50fc6 0xc8466382f70486 0x308c64f4a8b9516 0x25f440a86750efe)))) (q (q (q (w 0x1a646c485e518f6 0x27943f18349068e 0x26044c2897f0c8a 0x2a2c17b82431306) (w 0xd241a38d2a993f 0xd241a38c60998f 0x34761ab8d8899cb 0x19144fb867512f5)) (q (w 0x260c4c2897f1996 0x64c5ae4d278486 0x90c69389809a53 0x1dfc6118be69a4f) (w 0x36b41394be78cea 0x1a142ef820107de 0x1df46b485b10442 0xd5c431813b0a5a))) (q (q (w 0x2f9c63d8d8905be 0x1a642f185e512fa 0x25fc47d86450f5e 0x24644488953130a) (w 0x27943f187d50486 0x97c143878109ba 0xc8464f8a8b06da 0x90c4c182f71a4e)) (q (w 0x346a296c2431302 0x218a545c1c90fb6 0xdb4694825f1a3a 0x3cc50783090d9e) (w 0x332c41e88fb167e 0x254c4c089850ea6 0x1ffa5f3ced51306 0x2f9a3ffcb610326))))) (q (q (q (q (w 0x2d8629682f70486 0x3a4367819516b9 0xd5c6218a0f10c6 0x1d4c40a8d8911f6) (w 0xdb412f8c031daa 0x14b45b082430642 0x304a296c66b05ee 0x309416182b900f6)) (q (w 0x8ac6fe8a1b0bd2 0x2bbc2f18a8b12fa 0x20544bd87bd09ba 0x31ec33a89e50f02) (w 0x26044bf88fb1b12 0x9a448c898312ee 0x1ee1b682870486 0x12ac02c839d12d5))) (q (q (w 0x58e0b18a908ea7 0xd641a6835d00f5 0x362203dc2f70a5a 0x90c03d831f06ba) (w 0x362203dc52d06b2 0x90c03d835d1daa 0x19ac17b852d06b2 0xbde711891080f7)) (q (w 0x1ea296cd131365 0x1efc4ef407b8ce2 0xa6400047bf95de 0xcfc2f383069517) (w 0x9f403b82490bcf 0x339c0f58aa519a6 0x1ec54581c90322 0x1dc2f34b61863e)))) (q (q (q (w 0x179e0f58aa504fa 0x276a545c07b1515 0x275c52b8d2d186e 0x28d24edc18d0de6) (w 0x3a46c883070566 0x308c6658e5313b6 0xb740d381a9013e 0x1dc110823d06ca)) (q (w 0x7ac141827d19a6 0x7240e5819119ce 0x2d8403d877f063e 0x1efa4edc6751516) (w 0x25f44bd85e50c8a 0x1efe4c2898112fe 0x1f5428c8c3712dd 0x6444f28b41107e))) (q (q (w 0x2e944bd483f9996 0x2a2e4c2898112fe 0x2d8647b84c311f5 0x259447d8b2310c5) (w 0x2cbc4c289531302 0x2e966118c809647 0x1dfc41f8c23101d 0x12e46588d20907f)) (q (w 0x30de09d8b3a97cf 0x23e41ce8c2311e9 0x1f5452e80590956 0x3644264864513be) (w 0x242c48389051202 0x1dfc484883111ee 0x20f418a886291ef 0x22444c2898112fe))))))))) (q (q (q (q (q (q (q (q (w 0x332c5978c7b9232 0x14ac2618ee8993f 0x222c4ce88b11cfa 0xd1c1a48d89144e) (w 0x343c4c04cb18696 0x213461b890a9a1f 0x3be44fb8d0f0c8a 0x343c628897e9a1f)) (q (w 0x1b3c3ea8ccb1ca6 0x27943f18a11141e 0x19142f28caa9423 0x26144c0897f12fa) (w 0x1f8c50881ab165e 0x3b5a508c19113ca 0x31466c4882b1dca 0x379c1ab835b1996))) (q (q (w 0x6446588a11034e 0x260c7628b909423 0x26b42f28ccf1376 0x284650889bb1366) (w 0x2e461a4823d1a3d 0x31ee665883f18f5 0x22444c083151079 0x213218acb871232)) (q (w 0x1b3c77c83150e12 0xc564f28a0f0faa 0x21b4295804d0abd 0x228c49589b5108e) (w 0x28c47b831512fe 0x6446658e5318f6 0x6ac5d28b22809b 0x1363bf8191009a)))) (q (q (q (w 0xd5c1ad883f1b11 0x13602681a70352 0x21dc21d8c231299 0xc564d98961136e) (w 0x2e440268983199e 0x339c33a877f1422 0x3662026c9db00f6 0x1a643f489d713be)) (q (w 0x39f441585e50992 0x35c4445899d1162 0x21b241fc3470692 0x34fa43bc8470e12) (w 0x1ec0008d0b0bce 0xdac1b4804d0322 0x26145c589808bcf 0x23de4f28cfb0fc6))) (q (q (w 0x260c4dd8ec50f1d 0x1f8c12a86988f1f 0x23ea4edc9e5170e 0x254c41e88630fc2) (w 0x178c140822113b6 0x254c2a988fa9423 0x644508807713b6 0x14bc4ba49db8bc6)) (q (w 0x3cc09d85450fe2 0x258c439884d1216 0x34043c789db130a 0x64430f85e304ca) (w 0x332c03d800106d6 0x14be02685e715ee 0xb7404f8a290491 0x7ac552827d19a6))))) (q (q (q (q (w 0x6a41ab835b18d2 0x19d41b58d0b0a5e 0xda403d85e70002 0x5c4524452f809a) (w 0xc1c16e810902e3 0xa023f8c28319a6 0xe2c23945d78bae 0x58431080d50b8a)) (q (w 0x1dfc08485e107de 0x175c13c809902e2 0x1e3c3f881f111ee 0xd941788d010bc6) (w 0x58633a861f04ca 0x21fc3c3813b1bed 0x1dc16e80e90212 0xa0c66983070442))) (q (q (w 0x37fc023410984fa 0x5c4182812e82e3 0x58425d810903e2 0x9941b282eb05e2) (w 0x6ac0d38af70c3e 0xdac2f380010a5e 0x1340c8807b06d2 0x109c6208620809b)) (q (w 0x1a6429082548213 0x58634c8c8d0d3a 0xa645c8883f198d 0xc7c76e42558efe) (w 0x2c4c1b683490612 0x2ca212acccb04aa 0x26744c487e90986 0x39f46c486051a56)))) (q (q (q (w 0xa641a38b9114da 0x954190836d0692 0xd2c1998ce70efe 0x95603d804d0cea) (w 0x332c64f8d8b0f7d 0x362c59742dd9416 0xc544c143059516 0xa1c3bf82dd060a)) (q (w 0x2d7216ecccb053e 0x283c43188fb0d9e 0x3ab440a4305965e 0xc1450543159d2e) (w 0xd9462180e9062a 0xa7c14a867505ba 0x26b47628ad885bb 0x1f8c5f389831376))) (q (q (w 0x1dfc2ee89e51dee 0xc16665825904ca 0x96418281f304f9 0xdb41b283090642) (w 0x26220f9c2dd1626 0x39f4695899d13ee 0xa640f98ccb06ae 0x27da16ec675052a)) (q (w 0x34ac4ce89890986 0x37c41ab8b7d1b12 0xa6414a867505ba 0xc844de42dd83e6) (w 0xb74589836d06b6 0x1ec673825503e6 0x1ec00041f3809a 0xa845898d7a84ab)))))) (q (q (q (q (q (w 0x32fa16eced50002 0x7cc16e8305854e 0x136338807b009a 0x2404421870910d1) (w 0x21dc482407b92b2 0x130c4b141f392ba 0x8446fa42dd930a 0x16340138c1a88e7)) (q (w 0x175e0c988628a5f 0xce22f3c5f11955 0x64c43746058276 0x3a6c4d547099092) (w 0x1323c7c86f120e 0x19dc12a404d8cee 0x1d744438a4884ab 0x1fa61a6804c8f7f))) (q (q (w 0x380a3f8c221066d 0x3144445483f8532 0x644665835910ef 0x954026835d107e) (w 0x1cdc72b48878fd2 0x16341008317088e 0x128c2af86491386 0x158c73089df0b4a)) (q (w 0x39f46958d991b12 0x28dc5138c611ae2 0x1fd43cf89d7141e 0x20fc17a835911ef) (w 0x1fa412a804d06ba 0x34ac2618d889313 0x130c58b49bd9116 0x395c03c86c493b7)))) (q (q (q (w 0x2ce40c5810101f6 0x208c260813b0a92 0x24cc4cb890910e2 0x2dec4efc9611156) (w 0x2d74250858a9417 0x25f443189cd0ac6 0x254c4bf898112f6 0x69c4c48a0b11f6)) (q (w 0x64444381190356 0x1e7c5078a370d9e 0x2a12443c7e90fea 0x26260c88ec3073a) (w 0x3b0c4c4843b1079 0x2af403b807b18a6 0x283c0f58aa50d9e 0xa7c665819110ee))) (q (q (w 0x1b3c0f9407b835a 0x6441ac8a0f00f6 0x1343f4825506ba 0xf4203dc04d06be) (w 0x144c1f7866101a2 0x1dfc5a08a0d101e 0xd645528c6883e7 0xdac4a9855300ee)) (q (w 0x69c12a81f312f2 0x134443835d18e6 0x1fa40c8807b0356 0x62c6e4880e87a3) (w 0xf444bf8c59141a 0x6ac0d38a0f0d9e 0x1fa40c8888700f6 0x1b3c4ed89de87a3))))) (q (q (q (q (w 0x1112407ca0f146e 0x2d7400e807901f6 0x20542a984c7097e 0x25dc48c889110c6) (w 0x203c47d89531306 0x111650786cf0322 0x26cc4ae84c312fd 0x69c1e884450aa7)) (q (w 0x1ee3f4807b0356 0x1ea1e8cb611211 0x66c43b407b8ce2 0x23da222cd891056) (w 0xdb41af829f1d2e 0x128c22283090232 0x20fc6c48d2b1b32 0xd741ac87e905ea))) (q (q (w 0x1116026825500f6 0x7ca407c29906d9 0xdb41af829f1d2e 0x34ac22284a30612) (w 0x33246c48e7d1b32 0x1ec1ac825506ba 0xd644de8671009a 0x1ec664804d06ba)) (q (w 0x75c678407b84aa 0x11160eb825683e7 0x20fa03dc67700f5 0x342c1ac8c691766) (w 0x1ec12a82a11796 0x1ee33a804d0fd2 0x1ff212ac44b0ef5 0x6ec68f477b8896)))) (q (q (q (w 0x1ff603880b48fd3 0x3421fdc3fb085d 0x302a43bc3ef1756 0x864059488782aa) (w 0x113428983de91ef 0x37021efc5110a1a 0x14ec285423f847e 0x276e04c86ba9313)) (q (w 0x277e0da81b70c69 0x2c12505c4571b71 0x9f2506ceef04b2 0x2a02508c29d03d6) (w 0x158c6984a29949a 0x2a1622d8e849503 0x3aaa545c2b91825 0x3062552c57d03a2))) (q (q (w 0x334a55ec00d02b6 0x103c2ae4ad983ae 0x20fc6344b17871e 0x200c2bf87ea907f) (w 0x2c8e23786d29007 0x1fa2594c4c9106d 0x1d20e3c1bf038e 0x1d605780b304c2)) (q (w 0x28fa057c4a510a5 0x61c4f242618476 0x14d629a896c8fd3 0x2cf40c3814b09f1) (w 0x365441e485393a6 0x33d46c449e59da6 0x2ce621d89b4965f 0x164e0c381410b25))))))) (q (q (q (q (q (q (w 0x2d7e0c386af16bd 0x328a5b0c43b11f5 0x29ac5e94b7b855a 0x61c0f0871296fb) (w 0x2dec1ad8d1c8e27 0x2e960f28a8c9717 0x2f2e18881dd0601 0x203a5e9cc8712fd)) (q (w 0xf6c5aa480f8656 0x3066151828297cf 0x294e0c38a530311 0x306e49f86b51299) (w 0x310e6c486b51a55 0x8ac57c86b512f9 0x60c383330002 0x307a628c2ab1945))) (q (q (w 0x212c43888ed027a 0x2ef442e4c53830e 0x31ce0458712977b 0x31ee40d81e1100d) (w 0x253a643ca1d112d 0x171a646c93f0d62 0x2d844824c9f842e 0x39e42e74b6191ea)) (q (w 0x2612655c94f128e 0x3c47224bd397a6 0x32c60c388e9108e 0x3692664c23b0375) (w 0x7844744ccf850e 0x31cc4744cfb9342 0x38fc4c24c739342 0x61c3fa4d0f9d42)))) (q (q (q (w 0x348626589ee8feb 0x1fba4e8c18713a1 0x17e45e047ef830e 0x3226644894c9783) (w 0x6224eec18713b9 0x61c0c64189830e 0x129e0c384a6831b 0x62a2afc1870abd)) (q (w 0x61c0c7418b830e 0x13ee0c384fa831f 0x13da27cc18709f1 0x61c25544f7830e) (w 0x12b60c384ac8957 0x13f2254c1870951 0x61c21144fd830e 0x2aa60c38aa88847))) (q (q (w 0x2d42551c1871545 0x61c5a04b51830e 0x2cfe0c38b3e9683 0x298a5aec18716b9) (w 0x61c5cc4a63830e 0x27a60c389e89733 0x2e12355c1870d55 0x61c5074b85830e)) (q (w 0x1e060c38780941f 0x2e7a450c1871141 0x61c5f74b9f830e 0x2db60c38b6c97df) (w 0x20120bcc18702f1 0x61c4f94805830e 0x2f3e0c38bce93e7 0x307a4fbc18713ed))))) (q (q (q (q (w 0x61c5c64c1f830e 0x349e0c38d7c971b 0x2e723d0c1870f41 0x61c6d14b9d830e) (w 0x34b60c38d9e9a53 0x28d269cc1871bf9 0x61c6fb4a35830e 0x35260c38e189a77)) (q (w 0x30925b5c18716d5 0x61c72c4c25830e 0x29960c38a649ab7 0x1df26b7c1871cd1) (w 0x61c711477d830e 0x35f60c38eba9af7 0x1dba279c18709e5 0x61c706476f830e))) (q (q (w 0xea60c383a89b0f 0x90a50cc1871431 0x61c2514243830e 0xe1e0c383868947) (w 0x1bd265ac1871969 0x61c3a946f5830e 0x21860c388608ea7 0x316a6c5c1871dd9)) (q (w 0x61c63c4c5b830e 0x12e60c384b898f3 0x2b926c8c1871dd5 0x61c5c34ae5830e) (w 0xbde0c382f6970f 0x13203dc18700f5 0x61c518404d830e 0x296e0c38a5a9463)))) (q (q (q (w 0x39125c1c1871705 0x61c1ef4d9f830e 0xf7e7338a0e830f 0x1ac44d881b91371) (w 0x199c4d14da38d6e 0x36ae5cb84aa9b4b 0x12b22c9c5210b25 0xe742564daf94b2)) (q (w 0x36e601781f89b6f 0x7e4669809f0505 0x1bc453884f89b7b 0xcb41948c689b83) (w 0x9f470382809b93 0x24f422b8bbc9bb3 0x363a49dc93b129e 0x384a5dec18913a6))) (q (q (w 0x1b3c0c64d8f8cd2 0x26e26eec2710e2a 0x258a6f0c6af069a 0x2040c64de7869a) (w 0x37de03f818c9be3 0x134626684d11725 0x1b126fec13b0315 0x1fc6ee4dff81d6)) (q (w 0x11ec0618ae89bbb 0x9be100826e9c07 0x2e624280b915d1 0x3182242c21b18c1) (w 0xaac7704e078556 0xcac1938c609c13 0x3824709c36d1c1b 0x2124410886f06b6)))))) (q (q (q (q (q (w 0x6440cd819d032e 0x38667398c609c13 0x1aaa703ce0706d9 0x388e0c78e1f8df2) (w 0x1f8a704ce091301 0x49c05a4e258fd2 0x1df2093c07302fa 0x8ac5cf4e2d8442)) (q (w 0x38fe15580b09c7b 0x2cc2026c66b0099 0x1adc2794e45878e 0x271e14889c69c8f) (w 0x368e35a8da3136d 0x1fba724ca130955 0x115c27e4e4f88ae 0x394e2b189ac9ca3))) (q (q (w 0x348a59ecb3d09f9 0x28ac691c00f0012 0x2c402d8ba89457 0x40c551405b885a) (w 0x92404c8d109753 0x2d0c6884245848a 0x1f642ee4b43848e 0x4f459e88a89a23)) (q (w 0x39661428ce6967b 0x326a456c3c91159 0x2d3a64dc6410fb6 0x323a2fcc6010bf2) (w 0x2a2a033c00d00ce 0x5a545c0c100ae 0x62a647c011002a 0x29944694e5b80fe)))) (q (q (q (w 0x13e26d8cdb11202 0x115c25644f988ae 0x397e09a8b6c9cbb 0x21864308bbd11f1) (w 0x27a5dec0df0265 0xe6c2c54e67805e 0x132407984a89cd3 0x39ae0818b6c8993)) (q (w 0x1aaa73ccb970959 0x389434c4e7b8e5a 0x30866108b849d0b 0x147427e854f1cc9) (w 0xe7c1cc8a710a3e 0xf6c3fd8b851102 0x15ec2ba8bce8a9f 0x6cc0db85d29ccb))) (q (q (w 0x39941b7854e9d0f 0x109474384570ff6 0x63a2a7c3db170a 0x10842564e658116) (w 0x307a210c4fd031e 0x291427d4c1f827a 0xa84650836c948b 0x38540c54ca1847a)) (q (w 0x24c01d80b29d1b 0x23464688d3e9d1f 0xc8474dc1931071 0x1ac158885f06da) (w 0x3a6a035c1910ad6 0x222c190c85f0656 0xd24589836d0696 0x1ae03581910562))))) (q (q (q (q (w 0x258c357804d0ad5 0x1ac0c8816d12ba 0xc82035c347009b 0x222c155836d0696) (w 0x644026834900d6 0x1ae5848780809b 0x134408819d12a5 0x5b628c855e809b)) (q (w 0x222a190cdb519cd 0x1e02584c3470692 0x1abc7424e9b8f66 0x36e413e4e9d8bca) (w 0x27c43c04db98502 0x7ea753c58d1d43 0xaac584402f805e 0x353c3fb41fb86da))) (q (q (w 0x2db41df84cd010e 0xd344b18b871552 0x20e46c086b710be 0x7ec0d589530352) (w 0x22244aa856b1be6 0x7ee45e804d1222 0x10b421783e9174d 0x1fde1d58b30899b)) (q (w 0x15aa5d3c0d305b5 0x39ec17e4df3869a 0xc9c6f44ea983c2 0x360473d83009bd3) (w 0x258c357830911b6 0x15ac1a48de91be6 0x330459f4e7b83f6 0x7844ac866d12be)))) (q (q (q (w 0x328c6f489611cf6 0xd9c1b483491612 0xc2445e88db0ad6 0x7ee6f9896303f6) (w 0x38ba1b4c51b09f5 0x38946eb4cc183ea 0x15ac35b834d12c6 0x25426f4c95312b6)) (q (w 0x217c37c80771742 0xd2c3d282811ac6 0x169445f858d14da 0x347c55f863d0ac2) (w 0x1894336834d12b2 0x9a43068333009a 0x7ec6f48349047a 0x1dfa31ec56b1226))) (q (q (w 0xd345848d1f1ace 0x37a431e8349047a 0x18f62b581fb0c1a 0xccc11e8a6d04f9) (w 0x75c2b581fb04d2 0x375c4a941fb8c7a 0x258c35787e90fc6 0x15ac0fd895b069a)) (q (w 0x18f609a818a83f7 0x254c3d2c52b0f41 0x258c2b5834b10be 0x2c226ebcdf312be) (w 0x375c4b082a11126 0x375e0fd895d0ad6 0x7ec4ae810d0ae1 0xc4c4f4410d8efe)))))))) (q (q (q (q (q (q (q (w 0x34bc3568e849bd3 0x2d1433385e312c2 0x7ec4ae856b1612 0x43608689630efe) (w 0x16fc4b08d2f0d31 0x2d162f189631612 0x15ac697c2ad1611 0x38960fd895d0c42)) (q (w 0x389473dc5bb1611 0x3a162b581fb12ba 0x6345d08dd31b01 0x3a847454ba1809a) (w 0x2c126e9c95f12b6 0x1772750cbb3199e 0x3a845a2861f199e 0x1fa435587e30e2e))) (q (q (w 0x3a144ac81e11ba6 0x236c2b58e250b46 0x375c45e81fb12ba 0x37bc6f3410d821a) (w 0x1aa086c56b021a 0x3fc6a7406b87b6 0x1c7245ec18b031a 0x2f416485690e9a)) (q (w 0x78417e83010b1a 0x254c6b28dfa8e3b 0x387c5d0474d9022 0x2d166f989631bde) (w 0x38545a2874d12a1 0x170418988391806 0x86c1b685bf12c2 0x7ec4ae85bb055a)))) (q (q (q (w 0x1c723a6c95b11b6 0x28ec3cf86850ca2 0x332c62d471d93ae 0x20e602681ab12a6) (w 0x236c3a6871d0fe9 0x37bc08686250666 0x25842d18df312c6 0x16ec4ac856b0b7e)) (q (w 0x1b0238ec1fb12ba 0x2f5c14485cb1442 0x4e41398275031a 0x163474688111c2a) (w 0x1c5c37c89f11072 0x1aac3c087890fc6 0xdb40f0871d0fd2 0x86c42f896112b2))) (q (q (w 0x7f415685bf0b76 0x22244aa8b090696 0x37bc46d804d1222 0x7ec4ae8df312c6) (w 0x39322e5c5a30ad6 0x3604238846709ca 0x2d14554895101d2 0x1dc11e833f0ada)) (q (w 0x170410b8dd906da 0x16fc2dd821b043a 0x29b458483470696 0x434199804d1226) (w 0x25746f989631bde 0x15ac2e58ce703f6 0x15ac73d8958821b 0x1a6a272c1fb12ba))))) (q (q (q (q (w 0x217c3f1850b1bf2 0x1f7c1a587e90916 0xd0c44585bf0cc6 0x339c6ef8dd9046a) (w 0x37cc4b18def0b96 0x190c2b581fb12ba 0x13942c2810d05e6 0x122e70f818a821b)) (q (w 0x2572272c2a119cd 0x15ae2b581fb1a5e 0x4340fd862112b9 0xf6c27e410d8ad6) (w 0x237446c88e708ae 0x15ae1c488ac83f7 0x9cc13a87311839 0x11e40298ae88adb))) (q (q (w 0x35bc4028533017e 0x1b3c0c5801d0f06 0xefc09d8b6d141e 0xffc1f145cb9682) (w 0x741138aea8cc7 0x2db40c5833b00a2 0x2e1439d8a0f0d9e 0x12f42608b928e3b)) (q (w 0x6445a5818a8e63 0x5041b4474d86da 0xda66d58a0e8283 0x19145c64805873a) (w 0x110c2248a6e9023 0x217e2b189a09073 0x1ea444c3471cf9 0x1ad44bf48ad8cd6)))) (q (q (q (w 0x236e33589b300f6 0x25464d7852110d5 0x12aa4acce9b0ba5 0x16b24b1c1051cc6) (w 0x2412510c8eb1c12 0x142a536c96f0296 0x18e633286390fbe 0x182613286a50c11)) (q (w 0x29ea3efc5030d55 0x1994575ca791a6e 0xa3c0278b1c9613 0x2a34612877d0746) (w 0x8ac0f087131a72 0x36e430f88c112fe 0x1fd43cf825f04ca 0x9340e488fb04b2))) (q (q (w 0x19944c189771232 0x19bc4a9867111be 0x2c244be866d12f6 0x1f0c37e4b458692) (w 0x36e415f88c10456 0x158c33d866b161e 0x2b7467347c392f6 0x25643cf822b0b1a)) (q (w 0x25fc53d89cd0fea 0x25ec2b187c30c3e 0x2b7608183028f87 0x1cb4673827d03ae) (w 0x2e3615f86ab1a72 0x19d44a988df15d6 0x23ec3e186670ce6 0x97c13282590692)))))) (q (q (q (q (q (w 0x26041e9897d0392 0x2e3446f4b45968a 0x25f4339867512a6 0x34e4545833a971b) (w 0x75c13e88c10456 0x273439d89f10b1a 0x158c4bf8b850f02 0x2e344bd861f0f86)) (q (w 0x246412681c915d6 0x99412f897d12ee 0x1d44745424d84b2 0x1cfc1ae89f11a1e) (w 0xafc4608d390dfa 0x199c5878db912f6 0x964126867b0cd6 0x97c4be81c904ca))) (q (q (w 0x1d464fd893e849b 0x936126834911f5 0x2a32250c4a11519 0x1e044f88d030ea2) (w 0x9646dc88c103c2 0x2c2412f8b450392 0x254c33888df1306 0x19944e6897b0cde)) (q (w 0x93612689810cda 0x25fa3a8c0530d71 0x93612f824d197e 0x18123e1c2bf173d) (w 0xafc69486059482 0x27ee14e8b629183 0x11c431c88bf1935 0x118a520c01502b2)))) (q (q (q (w 0x2a2e25584ad08f2 0x257a575c0450161 0x320a584c10314ea 0x2c3e00681591132) (w 0x2d1615382ad18c1 0x28625c6c0f11705 0x82c5034a1980fe 0x268a5d0c23d0502)) (q (w 0x1dfc1fb4c1d9612 0xa6c04b808f16c6 0x108a64dcba1047a 0x1fc5514cbf8116) (w 0x333e0d580b49547 0x34be0818daf0b59 0x9f46d5c2970229 0x12a2165c2cb1422))) (q (q (w 0x66c42144398872 0x2a544bd4a1192f6 0x36be2aa893e952b 0x295c5a08ced0951) (w 0x11042a34ced8fea 0x374e1ce8e5c8a8f 0x25fa208c41119b9 0x1d4c49e43d787ae)) (q (w 0x90e35a82428ea7 0x342266ec2a11a15 0xc6c6c48d2b0486 0x1ad44ee4243863e) (w 0xc7e70f8dfc8637 0x387c50b49dd80ee 0x2aec12a89ea9a13 0x9563c087f50f82))))) (q (q (q (q (w 0x2be400086b511f5 0x306c0dc8c8c8003 0x3236566890e9837 0xdb26adc5191ab5) (w 0x16643104dd7853e 0x18163028b5c9bbf 0x29ea6f3caaf1989 0x22b26f7c8ad0cd6)) (q (w 0x37ce33588ad94f2 0x37e640a86b51045 0xd746fdc3591885 0x38960dc8ed51c2b) (w 0x88457c87db1609 0x4ec50c47db8372 0x2be63388ef09433 0x6e403d86b51d31))) (q (q (w 0x1d3455b884a960b 0xab477e813b0fc2 0x242443887db160a 0x38941af8ce70d6a) (w 0x1f6e0dc824300f6 0x20f403f81ab1029 0x254c09d87e10e9a 0x1ec71282ad0cee)) (q (w 0x1d366f788fb0372 0x1d344a9c3591b11 0x339c12187db10c6 0x1ec57c800106be) (w 0x34dc6f78df30372 0x33da121cdef1be6 0xa846858df306ba 0x1ec5d98a788e9b)))) (q (q (q (w 0x72c0e4883f0cd6 0x90c1508d0b0e9a 0xd34456407b9bde 0x30ca03dc66b00f6) (w 0x16fc65942438a6e 0x1f6e1a18d628e9b 0x2bfa41fc29d1ab9 0x157a456c09b0762)) (q (w 0x11945e44ab78986 0x130c4d64af98716 0x2c162c08bfc95ff 0x316a5fec193186d) (w 0x14dc2714c378d62 0x5b6358816c98b7 0x2bd258bc413162d 0xe4c57c4af58d5a))) (q (q (w 0xed656683b495f3 0x19a0eac1d51a45 0x19bc520406580ca 0x13ce0cd84f280cf) (w 0x2e1a1c3c6af070d 0x1ab451846af8d62 0x29061b98e029463 0x258a093c1a5024d)) (q (w 0xdcc54249638936 0x5863568160950b 0x9523bdc6b50ef5 0x8f414042558d6a) (w 0x128e35984a2970f 0x19a408c6ad1021 0x66c723406785aa 0x95633d825499ef))))))) (q (q (q (q (q (q (w 0x348e19583270011 0x34de21d844b0119 0x19026f7c26515bd 0x26c6da46398c72) (w 0xc6e261831a9be7 0x9d26dbc1031b6d 0x187a701c5d10f62 0x2d347494e258c12)) (q (w 0x241435989089c8f 0x260454a8ea69c9b 0x38cc5a04a9592f6 0x3adc2eb883c9c67) (w 0x6444078a108baf 0x20ec07888dc9cbb 0xc4c0788a629cf7 0x3a1646f883d1306))) (q (q (w 0x23d2746c43d0525 0x36e2749c93d0296 0x3bfc0c54237846e 0x3404f4d279a4e) (w 0x3c45b64e99800e 0x3a8646f883d1d37 0x24fc4be8bd300d5 0x2aa2753cd0f12ca)) (q (w 0x3ab60cd8eab81e2 0x172a758c2e10dd9 0x14644a745cb8a36 0x3b0e04589489d77) (w 0x3b166ca8df11029 0x24f2764c10b01a9 0xa746d5493d9d76 0x3aee1ce84a69b57)))) (q (q (q (w 0x1442767c09b1581 0xc5261cc50d1872 0x2c142f04ed386ae 0xfc44434ed58bb6) (w 0x3ae675c8948910f 0x135a76bc10311c9 0x18c2ae85df0bfe 0xfd4283850d090e)) (q (w 0x17fc32385de80c7 0x18e29b806307da 0x210a323c07b0219 0x3aec25488e501ee) (w 0x3b7e0c8880e9dbb 0x129c2ea8c911dad 0x2bbc4764c918952 0x157a770c8e911ca))) (q (q (w 0x3b7c4f246e18dc2 0xcfc63681289dbf 0x432772c0cb0192 0x2d3477f4ee98ce6) (w 0x37066e08188969b 0x1b3c46c8657100d 0x3bae5b68a0f0206 0x2372776c22b0ef9)) (q (w 0x14bc2c54e6f9cde 0xc4c03d88548a5f 0xde42f04827904e 0x369a777c23d06fa) (w 0x141425440fd81fa 0x1732282ca5d149e 0x16326d3c3ff080e 0xc7a778c2090402))))) (q (q (q (q (w 0x38d671a831f80fe 0xc5471a831f10c5 0x362218fcd0f0146 0x2402177c2ef04ca) (w 0x239a71ac9030ac6 0x8ac5044c939926 0x123c72283949def 0x3be603b876e9c8b)) (q (w 0xcea05cc3c30171 0x1d9c21143c38a7a 0x8ce38582328a7b 0x2ba2385ca1d117d) (w 0x114c69880550742 0x108c6d383b908ba 0xf6c44085630a9a 0x1e0c3c087b30eca))) (q (q (w 0x87471c43a1941e 0xfce1f98a3c88a7 0x33b2095c7b30255 0x168c1bf4a3d826a) (w 0x2ba60a584fc86ff 0x200c2164d3188ae 0x264c6a089549b4f 0x25562bd857512ce)) (q (w 0x207a01ac02d0069 0x14644084d4180fe 0x3bf66ed8b3a9c73 0x13f427d847b08c1) (w 0x35bc5078ad30f06 0x1ac474844618d6e 0x2641304e918d6a 0x2c2c6694261800a)))) (q (q (q (w 0x9641248621000a 0x334e15088931b72 0x3bfe1cb80771a5d 0x1a626f5c70f1bd5) (w 0x1f5432286830c1e 0x155c35987e90fc6 0x21c2780c86310e2 0x12e2780cf010f42)) (q (w 0xc445e581dd0942 0x1acc355872d0b4a 0x28244618dc28943 0x159a359c22b1436) (w 0x70c37f88c30e26 0x1acc145828f0d82 0x1b02359c22b1b66 0x63c6ed88c91c1e))) (q (q (w 0x1be451a8c3f05f6 0x7643c087b30da2 0x1aac38b827503be 0x370e07889d28dff) (w 0x4a707c29f1901 0x34fa783c35706b6 0x114c3484f0986d6 0x2e1c1a38d2488a7)) (q (w 0x3c2e334810c970f 0x31a2669c5b719a5 0xdb458983490436 0x31ac6ec4f0d9a16) (w 0x3c3e21e898298d7 0x6340c4807d1bb5 0x37166e28b409e23 0x2d046c28cd1157d)))))) (q (q (q (q (w 0x3072668c9811b46 0x23ac6f08aa914ca 0x3076148807f00f6 0x6b2789ce3b1301) (w 0x2aa278ac1190696 0x1ec4758ab30206 0x2e145be86ae9567 0x26e466c8ab3136e)) (q (w 0x368c06780d3069a 0x268a559c86f1302 0x2acc5a88b091d52 0x368c78a8849034e) (w 0x23ac0c88f131302 0x3404e82b300f6 0x2334410807f000e 0x38343b788489567))) (q (q (w 0x2d141a4836d0612 0x1ec4758c1d1362 0x21ba5a8ce0900fe 0x30760ca8b7d8696) (w 0x28ec18181e11b49 0xc4c6cf89b70de6 0x1ec47580f10ede 0x369610a836c8edf)) (q (w 0x4a409683cf008e 0xf3e1a48e0c808f 0x30743b78849008e 0x1fc5598b511296) (w 0xacc4668821013a 0xb34065800d000e 0xd2470c40478192 0x381a04ec1ab079e)))) (q (q (q (w 0x3be405943cf8692 0x8641a588490e12 0x23ac1848c610556 0x8661e7834900f6) (w 0x25c4285851319a1 0x1ec4758849183e 0x21bc4c08da31c3e 0x27410c81910352)) (q (w 0xb3406980c9008e 0x11e15980cf0196 0x1b3204ec4c3186d 0x1aaa023c07b008e) (w 0x26dc1a689b90d5a 0x214467240cf8df2 0x396a10cc3491c1a 0x86441043cf832a))) (q (w 0x2df406788cd079e 0x28843898ae0879f 0x26dc356807b11d6 0xd14110882100fe) (w 0x26e44668219019e 0x11c1e78135069a 0x19f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150639005139001679915),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,113812943519879),(23,1035927981531652239),(26,13892771975),(34,7822338328240803946633),(35,1089973926174769266),(36,128103306305670),(38,14362001441),(44,12618090910408166268950),(45,71636492556932600411832456),(49,344407132454283555350499974372117899067566),(50,8929138465216331677835),(51,9150679555678462664851),(53,4722852930459380867114),(58,61661120461090940959932552),(61,183),(78,106390084357094681826557981),(85,673512227711312025688995889160),(87,76171514199766512648683714),(92,16617236399591422518548664261655207942),(99,534854176828936409132123234440),(103,9150675034485776654450),(104,120960977551507),(114,66196547657538609962229900),(126,11437373171306787553299),(130,12618090910408166268998),(131,118477903405421912725274630),(132,72846267097939447437983878),(134,14362787926),(137,117659959230615),(138,1026919683100868776),(147,544759209075239204665674637457),(149,1052357241145241328294950420550),(160,12765583798203610259485),(176,940910601112730732725827215468),(177,120409610993820),(182,12987070831177367224352),(184,8892123369431062618246),(188,846849518089030855946956030024),(195,4442347877523953975019148354519062),(196,157232310468630),(197,157232310468622),(198,157232310435854),(199,157231907782670),(215,80273610948643),(220,16980582641),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(225,14905419600110310195234),(226,873791246241448070),(227,76171182131329593450250374),(234,8412526041763293757582),(243,10847144907794660253702),(244,10847144912193310744582),(249,13208620921142909927527),(251,1035927981531660455),(252,1035927981128999046),(253,7018293144695921571928420030791706),(257,7302553858654636807934968194465862),(267,128104850071694),(268,1089973924429701234),(280,163425616307353245215308726278),(281,14905446625006609326090),(283,71032878224385271357874344),(287,1058470171944280203),(289,9335142492817743012045),(290,1053956124741828779),(291,1053937981860438154),(292,1053944578930204810),(293,1053944579064422538),(294,15704891488),(298,41875590804630883204293364171640553520),(299,8633913992245169733770),(301,1053944578862850186),(304,8486434621845811880075),(305,9298240006267967250602),(307,138554573168781),(311,11142090152090762821673),(326,1414193508872806426),(340,9187564032778806075537),(354,11289668611578937106450),(355,11289920813158069854226),(356,11289920815357093109778),(357,596756014607177867081553363110),(361,1094477526070542490),(363,837769598330101906),(364,1089973376620331187),(365,1089971177462849682),(366,1135024762164027481),(372,15532680958410100195348),(374,16175161517),(375,130304544407648),(379,188030850195478),(386,1974445),(394,10470162465),(397,36574286124867380379582496),(399,9298239962826049708049),(400,792726452680319022),(401,76171476923427309207920729),(408,6678473543791827665040),(436,576509136654090262),(447,1612416773058781282),(448,14794739153262386675778),(450,1035948325181448397),(451,563013732679901276),(464,174243681686432774924282416076835116040206),(466,12027664488512367419398),(467,12027736546106405347334),(468,174245177351909006016041879820547385737248),(470,932356187030143111),(473,127007485706375),(474,1035945575932575944),(481,38690238436154699248123930),(488,1117010367815032890),(490,2028466291749516073564784185065478),(491,1080981568514555993),(495,576510782230208526),(497,12175256455500821782538),(498,12175328513094859710474),(499,12175328519691929477130),(505,1058459725174530187),(507,71032730812578761746538634),(508,1053955576194228362),(509,579425459663930110096941596806),(517,58491143595836943550005854831098126368),(518,120410617782426),(520,111611974221965),(522,1819518574713471015),(525,13208337187768711635019),(528,7018560560291902968519433935601686),(529,1504245711217672206),(530,3416427),(533,113813011087375),(540,35063091916325800731099158),(546,8633913992243559088167),(553,75264635254997320633229446),(559,12470404365078758055954),(560,30875493384916884479399307883979255009168513384454),(561,12470512453668838203410),(565,11585037213481465954351),(566,1094495120404332698),(569,70730757467960454830981289),(570,599233709255209296722970951818),(578,8929273572105506881650),(581,70370891874318),(583,1058466323519676623),(585,16443654365),(587,13892640843),(592,108203325476538537428312105),(593,544997684231733304),(594,1974501),(595,1540279456911474758),(596,1540279456911474710),(597,1540279456911376406),(598,1540278906820018198),(599,66499000730108219589451930),(600,139104060407989),(604,576527279736946744),(612,1540297598853333017),(614,69823878784447326914625678),(616,123314123386405014953541657),(618,2434136767347830231678982132613144),(619,9187505488733838868674),(620,8412692696941886718105),(621,13892149319),(622,3481903),(624,13208413748962376736809),(625,9335169527061703000269),(626,16174686254),(628,136354006220952),(629,819754099772031030),(630,1117012018358452376),(633,576514084724989977),(635,1558296054712647754),(636,12765664863547799822362),(637,1558296054712582170),(638,1558295504352788506),(640,136351992184860),(641,1950088878576943126),(642,1022573837773095336522956595222),(662,1117024658647875663),(663,59485062437019639940397353020015870024),(664,2515266406971510306941989988876316),(665,1558296054712582203),(666,114856808354507320143347802),(670,1932087675817869326),(672,13893156879),(673,76169041687463665823301664),(674,4722803382067185033238),(675,3813581253694423748267124231403134580783398918),(676,1288082823701569558),(677,1711436585662947419),(678,12765628834750780792858),(679,38690238431659348105814095),(680,1058466318485553230),(681,1117024663345430617),(682,576504186167099414),(686,8929215044004330766538),(687,12987084341976316444704),(690,194620672491619),(691,194621209362531),(692,194621209395299),(693,1053970420540760265),(694,747788327911460538984306098190),(695,1859799),(696,16242262243),(707,7627107077052457967525339046019156),(713,4612095886679368613917),(715,1049465718582927530),(716,128106460790951),(719,109413622153383),(726,1288077325875019790),(728,2535600816102142132265419658395682),(729,13282160193960348811304),(730,891425031574052344718489354278),(732,132506654941360),(737,1117024664621465800),(738,1117020816129196200),(739,1117024664621220008),(741,2596396046595079620666413895909405),(746,1540279456911474743),(747,10470228001),(748,8670992143371883397274),(755,63140865388220204789723465664258441250),(759,1135039612953657449),(760,2535581007851665260734022372622370),(763,13429788193594314162220),(764,76473450488742895968469198),(766,1085496717980688557),(770,265739867953274902),(771,1080994218401956012),(772,15906717917),(773,1135039063399170220),(793,824254950485901447),(795,136905372827879),(796,8966135553749245378714),(798,157240564908046),(799,623995230898868868974619549850),(803,1753174),(809,13724936101522781667380),(810,921139219441970303187357958226),(811,1288072926284955665),(814,8670987648569691291822),(815,1117027414004367540),(816,129207784562827),(817,1486237360290619402),(831,7708226811946787259666526789640240),(838,9335174030110165246157),(843,16175136941),(849,101716369547318),(852,131955220553745),(853,3539072),(855,563003285641101341),(857,2219279538096384770845379163306883088590256057274513768466),(860,14351864145614343323654),(861,120410415939723),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,1288077325875019802),(869,11745468558),(870,133053122240658),(871,3514655),(872,3547451),(873,990912328639144083),(874,1135039063265132714),(877,3514641),(879,3350805),(880,67797767510161627584789409332214644768),(882,3449113),(883,3514649),(884,3416349),(886,282270278373146871828672757766),(887,3383583),(890,1734183115005916004366),(891,297135834677144667480610062360),(892,3547423),(893,14499591230488700059682),(894,1414189110826254383),(895,11693407050408671319020774763001660551658551394318),(896,2176968032516785356826),(899,247605539200129040543652315146),(901,601709890642776143012215996550),(902,1035941171577012321),(903,14942313105852063088706),(905,4722830383870988599310),(907,3547439),(909,3186995),(910,174242352316368502826975080877633447346194),(912,3187015),(913,11142315338119445266446),(915,3416435),(916,127007486189710),(918,3547447),(920,123314123386405015691821122),(923,3350841),(924,1094495119531794579),(925,3416379),(926,16712081577),(929,1058466323385409690),(930,80273610948709),(931,3219787),(932,13208413754460270772294),(933,14647165200672710262850),(934,136905372328105),(935,1035908187906162790),(936,117570803266390011985125382),(937,6937153602761000305435512970862614),(938,1089951383434608754),(941,3187019),(942,1080944184179867760),(946,3481935),(947,3514703),(948,3187027),(953,8929066404872709161106),(955,76473450479740094625972418),(957,61149599567608196705159238151102537776),(958,70372703944730),(959,16242229475),(960,3473536),(961,3514715),(962,916177787583101432530488442964),(963,702641815480746012),(965,9298276025712023183453),(966,1950089428668301334),(967,94909606117824643493412911),(968,1116972981198831736),(970,1053922586415644778),(971,125903880405126),(974,8053899350),(975,3449191),(976,68727597850716),(977,1117024664621220017),(978,563016481593106461),(983,1711436585998639196),(984,2973999),(985,3481963),(988,307042983687456028022492430370),(989,15705358563),(991,1080977170065604742),(992,3481969),(993,4722884429266077171738),(994,13872496542762679066649),(995,96218677321870),(996,13208332681418425950255),(1001,136355079839911),(1003,109962371203209),(1004,2040035),(1005,8080547705428643274907),(1006,2535600817311215543840439949131810),(1007,576490992228941846),(1008,391845605993062425),(1010,13893189767),(1011,563003285842886688),(1012,3383424),(1013,1135039612953886923),(1014,1103501219409182857),(1015,576511335945879578),(1016,172634801659954),(1017,576509136654090295),(1018,3440768),(1019,1058472920723611849),(1020,38689869442725882091987023),(1021,38688983926947801589170246),(1022,6494033124652764766344),(1023,85772108693537),(1025,76171477306278366437531848),(1026,4722830402015615115286),(1031,96218610139289),(1032,563016481593196636),(1036,774711505421729808),(1043,702645112874147868),(1045,810742502202212376),(1046,927841588460920886),(1052,14315123814493300736017),(1055,132506654728361),(1064,101166412406929),(1065,3394610782212584636438),(1069,12618009843415447429145),(1071,8855473046524315656291),(1072,10552519497145680920598),(1082,1080963975791517750),(1083,76171182131347190535807123),(1085,819735405792378934),(1087,837749804301860922),(1088,4722848418613416312911),(1089,2454431560583041301546289728946210),(1091,8412701699742826209419),(1092,1080966726450217072),(1093,963869287847886934),(1095,981864992377716826),(1097,136905372336297),(1099,8633918497494601515146),(1100,1053958323832209555),(1102,1053959970750283865),(1104,38690090862199362336251929),(1106,14020088509751603503133),(1108,10551947485560401297437),(1110,8080642292017880490119),(1112,1135006073687965820),(1114,927841586380546102),(1116,113261912653878),(1117,131955221250102),(1118,1012721392766761445256486690830),(1119,1058448728716075162),(1120,517946396431851545),(1121,14942159963120948363279),(1122,1080977172481187894),(1123,131953610326070),(1124,15089733922307694616582),(1125,14942272563556993163270),(1127,102816485294234),(1128,8412557567510642426009),(1133,16107626608),(1147,6826088033726422458510),(1167,1135039612953886924),(1176,113812741644303),(1181,856730677555863171585989828686),(1182,9298140911124588765262),(1192,9298212941231439978587),(1193,139099765014624),(1194,1666464917665529957),(1195,7896044216647773003834),(1196,576519582752784426),(1201,103371201177185291808202822),(1220,1139531116342124698),(1230,76171477310752275358351477),(1246,9150548929847785488473),(1247,1117024662808625249),(1248,136355549659256),(1249,196819561537603),(1250,196819561537571),(1251,1360149213027319825),(1252,16624574905800796888285198),(1253,9335169526511544508630),(1254,1117019159009239136),(1255,1117019161626460249),(1256,614090802635468669987398058016),(1257,1288079525166710806),(1258,113813010899089),(1259,3449209),(1260,102261024579611),(1261,120410416210059),(1262,644085119417843741),(1263,203417369329699),(1264,1035947773545725979),(1265,2892063),(1266,10201727009),(1267,13893189647),(1268,576527280542253112),(1269,7505115550093248009750285254524978),(1270,1080990364070625377),(1271,594245071879327059109264850984),(1272,3481959),(1273,4722884455657577693222),(1274,8486484121854260568154),(1275,544999334170386520),(1276,792729753027223687),(1277,1085494515534741673),(1278,127008023109834),(1279,788222854663643278),(1280,13892804747),(1281,129206509478030),(1282,118211392708743),(1283,1058448728514674830),(1284,11142297321521979711530),(1285,111829881547431942942285874),(1286,9335137998015013798062),(1287,3506304),(1288,126454038577185),(1289,13892698183),(1290,13892116495),(1291,1288079525166710798),(1292,17833426938439130822189073),(1293,11142315338119512449038),(1294,8965991420966902775942),(1295,1288082823433101326),(1296,10552627581334896435214),(1297,1711436585998581813),(1298,12765709902292852490266),(1299,810742502202245148),(1300,581900130890490747562029564038),(1301,596758131740044746872449204366),(1302,1139543212648317130),(1303,136354006221005),(1304,37783396492990289057349664),(1305,963850593868234838),(1306,70372704010282),(1307,3514721),(1308,132503500562592),(1309,3449143),(1310,542256426412288943437172138006),(1311,8486322025257252274310),(1312,2028471242300489109506482273075206),(1313,707150362641645626),(1314,1715922041670549530),(1315,1134987379708313724),(1316,80273610948704),(1317,626467483757186866425871523994),(1318,14765744323),(1319,3383607),(1320,1292563332980850710),(1321,2066283055127843782678),(1322,16980418780),(1323,3449175),(1324,2810143),(1325,3247018808625516986390),(1326,3383639),(1327,9335151511563212128460),(1328,2547999),(1329,576491542320398358),(1330,4722830383871055749134),(1331,9335079443522806939842),(1332,1117010367546597430),(1333,3416445),(1334,1080983769819512859),(1335,14315123807345938333762),(1336,3416411),(1337,1090003058870198289),(1338,127008023109774),(1339,118211393167502),(1340,16913465473),(1341,16644964481),(1342,136351656714294),(1343,262466865186225991416331493382),(1344,109412029908202684592807978),(1345,1035945575462789254),(1346,2332724718724998253256490438705158),(1347,896312544523829383),(1348,71032989121046137846489222),(1349,846853145309220564801958363154),(1350,13208413754460270542886),(1351,92919471218833),(1352,14698438810),(1353,100063611895862),(1354,73148646198809851159380006),(1355,8670987639222433071242),(1356,9298086821201158496334),(1357,1058466323049865370),(1358,119857237196827),(1359,136354877939814),(1360,842269899086766219),(1361,1771099121151471960081),(1362,129207985717422),(1363,1035930179346415643),(1364,70370891841550),(1365,136354811551958),(1366,819708464468508697),(1367,138553096110173),(1368,10551947485560669921312),(1370,16174678121),(1371,106390195037559124419862560),(1372,132502963200105),(1373,3449203),(1374,8929210537655118815371),(1375,8053997654),(1376,118211392684167),(1377,7651115062),(1378,64987400504012844940984455),(1379,118761685803158),(1380,981863891188064346),(1381,1080983767000817754),(1382,1695939),(1383,8486484158686758821927),(1384,564566854535789587791952896143),(1385,262466865186225991416331452422),(1386,1292596318933803034),(1387,16175136943),(1388,96768768434215),(1389,100066833702966),(1390,1396163716932059174),(1391,1135037413930401964),(1392,7651246166),(1393,4612231017761222754360),(1394,86446239810705904330080278),(1395,2170465435547780508135207559380998),(1396,1558295504352788539),(1397,524948239031931009697326416012),(1398,2028466290842674116885172300431366),(1399,13577348635934797389872),(1400,113810661818503),(1401,4243016879570600378390),(1402,113643639274792352479641625),(1403,138550948733084),(1404,9335038907827223019674),(1405,129207784136843),(1406,1053941280126771306),(1407,9150638961153368858711),(1408,1058466322848465038),(1409,118205889552480),(1410,130304208887976),(1411,7895909108658951888924),(1412,73148535414770314724696087),(1413,1049465169229701254),(1414,12349341745),(1415,8634062628076712738963),(1416,16710811702),(1417,12148146336),(1418,13651108582383788974135),(1419,1090001416650145997),(1420,1012721393541574235948188811274),(1421,13356375013869389955087),(1422,2028404386284037923462673126735878),(1423,76472970792326687528386754),(1424,986406529451647123),(1425,990912328974688403),(1426,2028466291749516060052333485178886),(1427,12349448352),(1428,7600743172038122463310),(1429,990912329109119178),(1430,1058466323049701515),(1431,810742502202146849),(1432,129207314800838),(1433,819734300642893839),(1434,819750799357165583),(1435,38689205305894383684870173),(1436,1135039055814991951),(1437,1288077324331466777),(1438,27506272499037494252404765),(1439,563016481593032760),(1440,576514084792107040),(1441,1053956123936522411),(1442,1090003613055852658),(1443,4612203985716957077578),(1444,12507189738243388162054),(1445,157783878352922),(1446,119859250954267),(1447,8634067138824709456076),(1449,132506990739625),(1450,13356005721448725102666),(1451,136905372786864),(1452,7637771781922016583734),(1453,12765628834750780792861),(1454,1288061931168702486),(1455,68727060914268),(1456,131955221282874),(1457,1040428282691272873),(1458,12175256455500821782571),(1459,102816552386614),(1460,1139539913509396685),(1461,563003285909995552),(1462,70370891874326),(1463,3209985700644520198170),(1464,1396163716999209010),(1465,4464503924086947323918),(1466,1247046469598402444111371694857565554346160134192789567782743683227720),(1467,3247018808627060539418),(1468,123314123386402266375880770),(1469,136905372278944),(1470,133053457252380),(1471,120960976576539),(1472,119858043002970),(1473,576510784042172438),(1474,3408000),(1475,1058471269308424334),(1476,11342651537),(1477,1121528809105104992),(1478,4722776342875020197913),(1479,1094477525197996179),(1480,9298240006267967332527),(1481,15052993570294320398402),(1482,2068998919981883390543564107759622),(1483,3514711),(1484,4722911466257004249113),(1485,13651153627726985224245),(1486,70372704010266),(1487,576493191252230170),(1488,1058448728514699406),(1489,11812470841),(1490,108203325476538536287461383),(1491,1089987120515678387),(1492,26296165934664915787972622),(1493,9298240006267967611082),(1494,76171182131347190535807180),(1495,8929066404873044705419),(1496,7158129430352400441490),(1497,139104396075184),(1498,98967925956720),(1499,120960977551387),(1500,1288114711418036256),(1501,1085496718383251629),(1502,65289853400915678338375816),(1503,9335169527061367455956),(1504,139104396075183),(1505,9187505488733100589209),(1506,96218677100583),(1507,16617195862012337906097615701350211602),(1508,76472970792326687394119834),(1509,11437526317883373985814),(1510,103367400792108542938767439),(1511,576524531696156754),(1512,7627077366491404415415201427030088),(1513,1135039063197065312),(1514,73148646126798443791212718),(1515,14351864157160289263626),(1516,873796744135131270),(1517,16175169681),(1518,139104396075153),(1519,9335169527061367455961),(1520,127007486197961),(1521,93693780387187691868045327),(1522,14020102025498824892461),(1523,109412398870107956041179215),(1524,1582191371073917348503010435743750),(1525,128654136025194),(1526,136905372786863),(1527,846853145309220565352855535686),(1528,7158124910807975280774),(1529,16175136913),(1530,16174424169),(1531,7933032296885276205190),(1532,1053944573828915243),(1533,1612398074918617126),(1534,1288077326143430681),(1535,1085496717980950733),(1536,125355601141899),(1537,132503500431505),(1538,132503500464273),(1539,599233709292125307270466224332),(1540,8412710713539151020189),(1541,8412701696994047139994),(1542,1058470171944542378),(1543,132506923630797),(1544,1612416766616059942),(1545,2089335797133173826439968242941962),(1546,9335137971074227364009),(1547,136901010129049),(1548,1085463728604979342),(1549,132504976629838),(1551,1288079524898250777),(1552,576524531696025650),(1553,623994928667413969166757707983),(1554,576487143736950822),(1555,262473514573395310948597170186),(1556,11437499272096421175334),(1557,120410416398475),(1558,1035947225669820618),(1559,29922832695026112912244742),(1560,1040451924875927757),(1561,8929215044004330725581),(1562,120410080493661),(1563,12987070831177165439005),(1564,8929210537655118545042),(1565,1035927976296177703),(1566,9298244509316563935374),(1567,1414162722278776874),(1568,1049465171377447046),(1569,1116991675178483841),(1570,1035947225669755014),(1571,13651113095330943262770),(1572,129207784546474),(1573,113259361722383),(1574,113259362263136),(1575,4722776353871411855374),(1576,136900540366993),(1577,86447346507247450219020379),(1578,1080990368231374945),(1579,927843788289327131),(1580,1080966175620202523),(1581,9335169527061702992077),(1582,247607957310063223079140941863),(1583,1089968428347703312),(1584,1089970077414260850),(1585,1026919682966675591),(1586,837768498281513018),(1587,1062949579429642294),(1588,8412526042313250930856),(1589,72846377850447738093035693),(1590,101716571013289),(1591,139104597278893),(1592,1135026963334570077),(1593,594280738806801738289658585130),(1594,1080983771161567322),(1595,69518621698681124309262435),(1596,58491143595840572172175143684769849376),(1597,8486322008206566809616),(1598,132506990272657),(1599,224308023312483),(1600,16107815056),(1601,8634062630277010899082),(1602,1080992560543703057),(1603,601709588411321238805166506118),(1604,9298276038911934242894),(1605,9298248963432396005392),(1606,1597518),(1607,107212048482320),(1608,103371644007166285533864018),(1609,8634112154473641828406),(1610,6494015110253986848910),(1611,1026923531257372819),(1612,1058470170803527855),(1613,73148683038287243408384145),(1614,1000289707918863523600560095266),(1615,9150666052577034363022),(1616,8892389114797312303264),(1617,136901010202784),(1618,788223404620783751),(1619,15385147569556775780426),(1620,96768768532615),(1621,896344759624742151614636867626),(1622,1058466873409249419),(1623,1053944579802652841),(1624,708174244735713846544371671072),(1625,132506721837225),(1626,9298276038912739868768),(1627,990912328639144093),(1628,1288079523153321998),(1629,11326751249810657181730),(1630,86447494243329625943932975),(1631,1504245711217672239),(1632,1040445325121503367),(1633,136349643120727),(1634,1711436585461702748),(1635,136351992578168),(1636,7158178969948368552070),(1637,136353804386393),(1638,7896134288640320413774),(1639,792717656788664456),(1641,75264524655624612522410159),(1642,65289927187896921448718471),(1643,1080992563093913697),(1644,1135022565288525917),(1645,1085467577835462710),(1646,16175112367),(1647,819740898048262171),(1648,819754100107386934),(1649,927841582420713487),(1650,133053457694834),(1651,1425454),(1652,138548935098401),(1653,132506721837201),(1654,542264285573855104046893105174),(1655,8855256877040266960950),(1656,13208386729564038815782),(1657,129207314800782),(1658,774711504548929569),(1659,508960090314432537),(1660,1135026965348057115),(1661,8855473083357954695207),(1662,8892384588107202551974),(1663,130305752514731),(1664,623996742093032377854448730280),(1665,108202698242195238399959087),(1666,96768767614991),(1667,224308023345251),(1668,576510784042172430),(1669,16175112368),(1670,9298194954321929101383),(1671,16913399937),(1672,136905037275306),(1673,1116971880479072335),(1674,1540347076943732791),(1675,9298276032309361516649),(1676,113812742463633),(1677,8707921672960638042284),(1678,94569275564128),(1679,9298240006267967209642),(1680,39879294322437406574149104038595362856),(1681,1026922431410020487),(1682,1026919682966675598),(1683,10552519497145680920590),(1684,1288061932712206361),(1685,1116991675178483832),(1686,563012083009732650),(1687,3210102802481504583694),(1688,12765664862997775466555),(1689,129207314800775),(1690,119311441715402),(1691,81606662225022581280423942),(1692,576519580135342127),(1693,265735469504053262),(1694,7637744776267170939016),(1695,1026923531190263976),(1696,1080943082922696719),(1697,1062978719843836079),(1698,124806650757288),(1699,9298249016208954138736),(1700,4722884455657577725994),(1701,9150404784419448447030),(1702,7626800101776549144912080545464376),(1703,15089733908563463725062),(1704,123615100178949695544115210),(1705,1085463728873414798),(1706,13892935819),(1707,16175136937),(1708,16175169705),(1709,38690238350585758451458080),(1710,132506654736553),(1711,16175128745),(1712,127005338452137),(1713,66195846802871445708161179),(1714,8671005662968670707912),(1715,1058472918575866025),(1716,4192710258614144095408718211193115768867061794),(1717,11437499272096421175318),(1718,1022418831984132266),(1719,576514084724908058),(1720,1053941280395296874),(1721,1026919682631098536),(1722,927840490828922958),(1723,1085463728873611399),(1724,8486430115490425069607),(1725,188022327369750),(1726,7140022261010161706786314215194656),(1727,96768767647783),(1728,117659959230487),(1729,8633913996085943459883),(1730,8928908745346887942176),(1731,576523978181894170),(1732,98967590600800),(1733,86446239720610822038487062),(1734,70729023428980979902242951),(1735,16711630934),(1736,86445796998759650079014934),(1737,8486186851289478258711),(1738,9663946777),(1739,8892384587006146854928),(1740,1035926881885814886),(1741,133603145498647),(1742,2028471242602572963435951522136070),(1743,1288072927291637782),(1744,1396163716999208998),(1745,133049564938337),(1746,101166412464265),(1747,623996742093032377856529334414),(1748,932341891634348167),(1749,8892357563211104788655),(1750,113256140496911),(1751,7600635071900351201302),(1752,6125867125761287662362824324538382),(1753,109412398870107956040917039),(1754,792729753027199111),(1755,12618036865013211848759),(1756,8486322025807343861928),(1757,122408351372412926619615298),(1758,569514684466392652439331405958),(1759,123315045737123898500644930),(1760,3394610782210772647958),(1761,10551947470167238508569),(1762,8275540068723039867851967725846560),(1763,123617129618052973334986786),(1764,9187505471139035340972),(1765,1666447868389384290),(1766,1094495670428459155),(1767,127007485730951),(1768,1914089222441812010),(1769,103367400792108542871592982),(1770,1058466873409659027),(1771,101166815117457),(1772,8597218666330316988586),(1773,14351864159359312551942),(1774,1771099123350495215633),(1775,1085476923818508455),(1776,1089973922818834545),(1777,1058474020235239625),(1778,8892366571509669814442),(1779,114857251004273410274369643),(1780,4722911482202137485337),(1781,276877924064535709366595673838073737355698426647740450),(1782,96768768655375),(1783,138554371817676),(1784,1288072926284922897),(1785,932341891634372743),(1786,8633913992795529773222),(1787,1288055334098878481),(1788,136349106577424),(1789,1139547056710680705),(1790,1288061931168702478),(1791,123615100178949695544049670),(1792,139104395960496),(1793,32644945066118975328665614),(1794,767614100285683728870908674075),(1796,16241279009),(1797,96768768688143),(1798,1089972826193207410),(1799,131955221209263),(1800,13872496542763753201720),(1801,8929016859778578849906),(1802,139104865288321),(1803,113812742193227),(1805,1010267275345448851108805279782),(1806,10551947481162623344672),(1807,2351232),(1808,75264229273503114548084790),(1809,70370489188366),(1810,132506856431792),(1811,932341341543014539),(1812,6789090952341407989849),(1813,136905372278929),(1814,94016834592794),(1815,932341341542989959),(1816,1288108114348269600),(1817,623984045235574551670631890976),(1818,8634112156672665083962),(1819,9187527987483609186358),(1820,4612231017211466883163),(1821,1089984369185931361),(1822,4722848400468722704410),(1823,761188061149233288),(1824,1135020364117450849),(1825,1135039061318140001),(1826,71032804604064704868483266),(1827,981886983817371675),(1828,12618505269611430862870),(1829,68916815309192502525001883),(1830,1117024661466521658),(1831,4722884447410435317786),(1832,12765664862997775466522),(1833,9150638968851158327395),(1834,68916815340722098231640220),(1835,123314123386407213708361757),(1836,93469629595694),(1837,1288055334098911249),(1838,1035924132904878113),(1839,85220741349398),(1840,1693423836756484184),(1841,981902378725490711),(1842,1288072927291588630),(1843,927833342124089482),(1844,13208337187768711700553),(1845,576508584750481434),(1846,8928926761944420720733),(1847,981886985562406939),(1848,132506654679185),(1849,55616823422429918951276689),(1850,1080977172749623354),(1851,13208332681419566997542),(1852,1932092074401251350),(1853,981884784526180375),(1854,1080962878159519856),(1855,9298212975316300472413),(1856,986403780672307293),(1857,986403777450582091),(1858,9150404799263593463858),(1859,199018785882147),(1860,837755299107913761),(1861,108203104088588605979025455),(1862,91882494798276926070161448),(1863,6494042131851751071879),(1864,1053913238821748833),(1865,981897980947316763),(1866,16980402344),(1867,85771571437601),(1868,113259563843727),(1869,576490991020883993),(1870,68727262290027),(1871,837748702038147105),(1872,6715299460348823994394),(1873,8855491099955487432747),(1874,927843781712404495),(1875,76171182126839191988600874),(1877,576490991020875790),(1878,576514082308562958),(1879,8670956114573656211590),(1880,282270278373169389826809610246),(1881,139104396075177),(1882,981883686357368922),(1883,85772108308513),(1884,8855473096552094556231),(1885,12618036865563303231567),(1886,1117012566838542363),(1887,810742502202146832),(1888,9298275989428407902297),(1889,1080977167783157775),(1890,10552186181290064814102),(1891,9298086840441269624910),(1892,64987511238522682488291475),(1893,9298239990320350371933),(1894,136900540342417),(1895,118211392954503),(1896,101166882201745),(1897,12147884065),(1898,1058470170803470504),(1899,1035927976699158551),(1900,9298240005716868702286),(1901,61149599567608198992587028488545640496),(1902,846820506821127387566534443087),(1903,96218610008097),(1904,911198831170329072692273528880),(1905,71032730817082911062605962),(1906,463043680580281599574408323208),(1907,101166680875153),(1908,15503638614),(1909,62266394973584953698418714),(1910,576519580135317530),(1911,129205704024239),(1912,1612345298024603689),(1913,8117553796212875042955),(1914,1040451924875927691),(1915,91277847448039477437923375),(1917,9298212957725321977899),(1918,7890565463819542844999709120208902),(1919,7342448203917374709792),(1920,9150287690829002579996),(1921,1058470170803527819),(1922,981886983817895994),(1923,125355601141907),(1924,1026923531123097761),(1925,16711598166),(1926,8892380085057330995360),(1927,136347495555089),(1928,963203791195364248659031146513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a40f08ba912bd 0x305c14386671346 0x21bc0ca807b11d6 0x864410807f0696) (w 0x26c21e7c8cd019e 0x33941b5844b1126 0x86441083cf1302 0x3aac47540cf819e)) (q (w 0x866067884900f6 0x8621e7c2911bb9 0x86670489b11bc2 0x1aac37c8c1f16f9) (w 0x33c424807b11d6 0x368c4c046ad92e2 0x29ac61a869c8e13 0x225c5c285e500ca))) (q (q (w 0x397c67983471356 0x1c24356834d1372 0x3c403b89b1008e 0x38244a5807b11d6) (w 0x212446682190116 0x3c42aa4065819e 0x3824424807b11d6 0x866466894b019e)) (q (w 0x1d0c2dd85c11ac9 0x8646aa8621112e 0x11c1a28ce5055a 0x23aa023c6ad00ca) (w 0x21240c9807b1d36 0x4d41a5886f019e 0x3872023c709008e 0x50443740659c12)))) (q (q (q (w 0x3834776835b15a6 0x283c3c188a706da 0x3bdc23089b0819f 0x1ec47582870562) (w 0x24bc45380030ed6 0x2c240d589a3019e 0x20c08180f91092 0x35bc38b8077003a)) (q (w 0x1aac6848b6d171a 0x252c03d88eb1c12 0x260438488cd0296 0x33e4b88047120e) (w 0x20840ce807f1a11 0x11c48388cd019e 0x33e4c0870912e2 0x241a0a0cb4506d9))) (q (q (w 0x1b3c4b8804700ca 0x1c2446680cf141e 0x1ec75688ea80cb 0x502067c08b1b46) (w 0x26c41ad83571c1a 0x37f443781a70876 0x21247048a0f0d9e 0x241c6d1808b019e)) (q (w 0x33e4c088cd008e 0xd740a0c35918c1 0x118638486aa8433 0x1dfc2ddc59b1661) (w 0x1be423046ad8cba 0x2334078807f031a 0x1186704807b11d6 0x1aca3b7c47d08c5))))) (q (q (q (q (w 0x21bc1af89b9187e 0x1ecc39d813b0286 0x1e045c28b6d09ba 0x229c4d880f10e12) (w 0x1ec4758993125e 0x2ace4d5822b1c12 0x1e0455487b31635 0x30141ab84849613)) (q (w 0x33cc1ad8ab317e6 0x634694807710de 0x387c704807b11d6 0x1184410870901e2) (w 0x241c03d88eb119a 0x33c4a58065008e 0x40c51e8b6c88c3 0x2b844db89810986))) (q (q (w 0x1c242c28e090cce 0x1216032807b11d6 0xdb4706835b0f1d 0x12144d18a09050e) (w 0x1aac11587170da2 0x6ac38486ad1356 0x241c03d88eb119a 0x194067894b008e)) (q (w 0x1c4a230c4611092 0x19744d5822b00fe 0x23ac46689a30efe 0x252c023890700f6) (w 0x11844108065019e 0x229c11586fe890b 0x1972356c993125e 0x1fc35689ab0b76)))) (q (q (q (w 0x241c03d88eb119a 0x11844108065008e 0x33c4a584850b0a 0x26c46af8218808f) (w 0x11c4dc89810896 0x1c242308821090a 0x2d0428a8b78808f 0x13f2032c43309a2)) (q (w 0x1e0c0a28b6d017e 0x130c25540cf941e 0xf4c5124219873a 0x3403d877288c3) (w 0x38b414044858476 0x1c24437813b008e 0x6444ee836b120e 0x16ee483886f0e12))) (q (q (w 0x1ab61418ddf085d 0x317a37fc0770315 0x1c2602382a114e6 0x11ca3c7c6ff0859) (w 0x2d2c69444738392 0x116407d8420914f 0x13466ff84d08843 0x2082466c1a7101d)) (q (w 0x10ec225894b1a32 0x3c242dd4907808e 0x2c146e48b13180a 0x2d5c30f8dd904ba) (w 0x11c4ca86210e9a 0x104469e492f80f6 0x167c0e4820f1d9a 0x252c04b842d0506)))))) (q (q (q (q (q (w 0x24bc4d8843b120e 0x1ec38480471042 0x3c241ab85ba8b3f 0x187c6ec8b051626) (w 0x26c4310874d16ae 0x11c4ca859f0896 0x5022cfc07b0e12 0x506384861f0c06)) (q (w 0x6ac0d48e6d1b09 0x16ee2cf89b71c12 0x16ec589826518c1 0x187c71d81411372) (w 0x1c244a5843b1362 0x16ee50f88488283 0x85c10d80771806 0x10ec4d886210282))) (q (q (w 0x1b3c023894b1c76 0x23ac3848da3141e 0x130c3f9414180f6 0x2a344d183af12be) (w 0xe5c3e986211362 0x25c141842f03ae 0x368c3fa879f008e 0x26dc03d88eb0e12)) (q (w 0x10ba2cfc1410b3e 0x2c2a3e9c2830b32 0x2b444b848498ce6 0x384c0d3886f027a) (w 0x2654424827d04ba 0x382437f81350c3e 0x1f4c04d80990eaa 0x16ec023807b0c42)))) (q (q (q (w 0x1f4c03b8a2112be 0x208422589b10c42 0x1ec47581410b3e 0x11c50786cf0e12) (w 0x26c21840479b46 0x18820a0c3ef0762 0x11c4c0425d8b2e 0xec63b68a8a808f)) (q (w 0x37c22cfc6171bb1 0x115431a45bb8332 0x1edc35c874b0576 0x18442fb87b90f6a) (w 0x14c0108253040e 0x33c413a8c25077a 0x1e044f886ab0e2e 0x25642018b850e4e))) (q (q (w 0x59c3d742bb8ac6 0x1156336804682cf 0x173a2fbc6451d39 0x220a308c5e9044e) (w 0x11cc310466d861a 0x1c26337804688e7 0x2f9a3a5c7d10ca9 0x4f441d47558ac6)) (q (w 0x1ede6bf83368f6b 0xafc39686d11852 0x145428b8a6e8f73 0x1f4e33280468a2f) (w 0xafc15a82bd0d65 0x1e0469c87170f66 0x6e442346b38d56 0x1ad635a86b71096))))) (q (q (q (q (w 0xafc3e18b7f1841 0x361c0bf8a629043 0xc243848849857e 0x1ec417834b1062) (w 0xd5c41582ab06da 0xd7c42686b106b6 0x3adc4f2883d0322 0x1ad4426486f907a)) (q (w 0x20446c46b58d62 0x2044a6484d900e 0x1adc46f48eb9046 0x1ad441e490791d2) (w 0x25bc1e788128d6b 0x208c0ce8982879f 0x25bc35b8964925f 0x157c34489829297))) (q (q (w 0x16844eb87890b46 0xe5c37986ef03ae 0x175c5bb86c914a6 0x3a8c35b8bf892bf) (w 0x667380010372 0x25c64be86b71d21 0x447d86b11df5 0x64b8822b04d2)) (q (w 0x26066c486b11161 0x6e45bd8993868e 0xd3468749958692 0x158c2da49a38002) (w 0x25ec35889a69357 0x26de35888149363 0xd241a3873d1301 0x268c000834d14f2)))) (q (q (q (w 0x268e4db88248003 0x264a4dbc66914f1 0x1ac447749938692 0x40c4dcc07b11be) (w 0x28660ca8a1893bb 0x163a510c3971c2d 0x260251ec5a31426 0xac4715861f04ca)) (q (w 0x29ce53c807f1346 0x2ace47d86b11215 0x26de2d689b70219 0x2b8643986b110c5) (w 0x6442eb819b1715 0x26c40f08a730dea 0x3c40008a790cce 0x229a582c9b90d6a))) (q (q (w 0xd5c5598ae10276 0x1ad458289b9068e 0x286457048a78002 0x26044d18ab306ae) (w 0x97c15682b1132a 0x286653c828706d6 0x34ec03f8c031345 0x2b84086813b0206)) (q (w 0xd1c1ab8ab30cd2 0x26e4453832f00f6 0x26da582c00114f2 0x1c54367836d0322) (w 0x28645828a7304ea 0x26c40f088a7065e 0x1ec53c89b90cce 0x19bc08647158002))))))) (q (q (q (q (q (q (w 0x180c6fd48a7808e 0x97c62149b78372 0x26dc0dc861f0962 0xa9c6fd49b79abe) (w 0x380a50cc1b9055a 0x168c2f1858f09b6 0x1e7c50c86210c3e 0x2a7c0f082750e22)) (q (w 0x29f44b88001136e 0x306c03d87150372 0x1c540dc8df900fe 0x163e1ac871489b7) (w 0x3c437a807700b5 0xdb41af86b50322 0x87454f81e110a2 0x163c6218e710436))) (q (q (w 0xac45f9861f0c06 0x6e453e800109b6 0x86e60d807b0e2a 0x136e38a81b91c29) (w 0x86c26d82ad1c49 0x43455a8d028437 0x9d4388879f0cde 0xab410d80010116)) (q (w 0x1c540dc8a7d03c2 0x357c54f44db80f6 0x136e38a81b909b6 0x173a2c7cd5d153d) (w 0x7842b182750f62 0x136c023808b0b1e 0x41568d590bc6 0x6e453e89710436)))) (q (q (q (w 0x6e470a807b0e2a 0x1adc47d421b8e2a 0x1adc43144db920a 0x2c7419b458f90da) (w 0x1c4631687d28deb 0x1c5673e86b71b11 0x9c463d829119f5 0x403d87b184ea)) (q (w 0x1adc6a049718436 0x1c524dbc07f102a 0x1c5250cc2a50556 0x29ce6878ca306ba) (w 0x2682510ca210b21 0x370a35bc97b0d6e 0x241a54fc14b15aa 0x25c2582c21b00f6))) (q (q (w 0x1374333821b136e 0x136c15f83370e7e 0x86c0008665008e 0x1ad239fcb05069a) (w 0x1d043678d291712 0x199402382bf066e 0x426d87150b1e 0xd341ac835d0436)) (q (w 0x29ec39f8b0506be 0x610d8d0f0436 0x86e07881991545 0x259239fc3290e29) (w 0x24e24b8c9750d62 0x2eea358c91b0d62 0xca44c049b7854e 0x355c4c04aa3865a))))) (q (q (q (q (w 0x434589b705e6 0x86c4d142f38372 0x1ad43108bf3050e 0x303c30c85811786) (w 0x78435880010d22 0xbcc55186671362 0x346a10dc1b91372 0x9a44ca8c170c2e)) (q (w 0xbce3ec821b0002 0xd1c559813b15a9 0xbcc0c8807f031a 0x300c1ab89a315c2) (w 0x277433280471372 0x260403d8669021a 0x6e4551821b0b7e 0x1b3c6b28d9085e7))) (q (q (w 0x2a7c395835712e2 0x455982bf0606 0x264c4dc89b103c2 0xd5c2eb46199302) (w 0xbcc35a89810c32 0x19a4023810d13ba 0x86c2de85bf0cca 0xbb40dc807b0cce)) (q (w 0xcb439f421b8002 0x86c1ae8d0e85db 0x2d741af858e85e7 0x40c687834d09b6) (w 0x19a4086821b120e 0x286418a461980f6 0x6441b6835f06b2 0xc0c39586cf0c32)))) (q (q (q (w 0xbcc176810d0206 0x136c3328047057e 0x241c6878669069a 0x1adc0f0807b0436) (w 0x199c10d807b120e 0x9a41a68a0c8437 0x86c53c8a7b0002 0x29e47598e9485e7)) (q (w 0xbcc10d8a7b0002 0x1f6430f8a7a8003 0x29ea10dc6a50bb6 0xfbc64042f39c02) (w 0x115c59e46198372 0x1ec483894b0b1e 0x11c30c8669021a 0xf4c17981b90cca))) (q (q (w 0x6441af807b0436 0x84430d8a7a8437 0x9f42ee8d450fb2 0x339c352835906ba) (w 0x1f8478546198002 0xbcc0dc84db0b1e 0x88410d81ab0d6a 0xd341af807b0c32)) (q (w 0xd740dc82ec8437 0x29ea176c21b06da 0xdb41768c43182a 0xd740008ce70436) (w 0x29ea10dc34d06b2 0x1b3c2d642ed9766 0x9f411083370e82 0x29546348ca30322)))))) (q (q (q (q (q (w 0x4673835d0436 0x1ec334810d06b2 0x199402382bf00ee 0x2f0c0d642f385da) (w 0x178435083790d22 0x9e41088d111892 0x31a4651835f05e6 0x86c52a8dc906b2)) (q (w 0x1f640008ce706ba 0x6e41a684db05da 0x6e403d890705da 0x230435a421185da) (w 0x6ac48384db0b1e 0xbce1a6835f00f6 0x186633481030219 0x2bcc26d468b80f6))) (q (q (w 0xa0c0eb834d0d16 0xbcc10882810442 0x31a46518665008e 0xd641ae821b14aa) (w 0x467382ed0372 0xbb40dc807b120e 0xa8414c87148423 0x467382110437)) (q (w 0x339a108c35906ba 0xd641ae80010436 0x29ec2398e148437 0x8440008ce70436) (w 0x1b2478542ed869a 0xa343a086cf00f6 0x11c10d8a730322 0xd6417681b90cca)))) (q (q (q (w 0xbb40dc858f0276 0x6e4483421b86be 0x86e10d807b14fa 0xd3410d81b909b5) (w 0xbb42398e4c85db 0x84410d8c650532 0x339c1ae8359069a 0x3c3431042118002)) (q (w 0xbb61088a788437 0x3792179c40f084d 0x467382a100f6 0x339c15082ed16ae) (w 0x199417644738002 0x8442398d0e89b7 0x163e1088d0e88e7 0xbb41b682591b91))) (q (q (w 0x339c1508d0b08e6 0x341457946658002 0xcdc3a086cf0b5a 0xa842398221057e) (w 0x40c0c8800119ce 0x11ce10886651372 0x11cc55988931325 0x136c0238669021a)) (q (w 0x339c150821100f6 0x6176858f0002 0x1dc51f42119c3e 0x1b3c0c5807b05db) (w 0x42c28007141e 0x65c4c14473826a 0x11cc2c7c87109b7 0x39ac4764473829e))))) (q (q (q (q (w 0x2694339867512c2 0x4d40a7858f08e6 0x1dc0c644738002 0x266464b827c8ccb) (w 0x1f1c713809b0f22 0x1e2c1aa88708d17 0x260c4b98b4107be 0x64425d84d9081a)) (q (w 0x25844258ee5025e 0x24d44cc810301e2 0x1a8600080c901a6 0x6440cc81291095) (w 0xc0c39586cf0cca 0xacc5ec80c90d42 0x1dc6368935068a 0x83c0eb80971046))) (q (q (w 0x1f1c04d879108e6 0x1a2c0f588ed1c4e 0xa7c4114199998e 0x27ec14d852c83d7) (w 0x36ac296420f96c6 0x2534142827d011e 0x266446783450332 0x14b65288df088e7)) (q (w 0x6542968103157d 0x2a84411834b10e2 0x11cc0eb81f90416 0x23b43128199129a) (w 0x141a282b305a6 0x35dc6528c808417 0x82c50e8199198e 0x344a105c935068a)))) (q (q (q (w 0xb2c4d986330126 0x25344cc86cd03e2 0x7c6003820b0332 0x26cc1d08dab1c15) (w 0x265c49987550d2a 0x2aec31889991156 0xf6c2e682b30fea 0x43c087b30ac6)) (q (w 0x21c42898b5a8597 0xb2c4dd83550d4e 0x25341ed85cd0bc6 0x1e0c0f88791059a) (w 0x190c3c087b3141e 0x11c4d285630c62 0x6643fa8abb0416 0x25ca165c0010566))) (q (q (w 0x34c4d682cb1906 0xb2e0cc81f10f22 0x144c352869d1375 0x108c1ce89611646) (w 0x9946958ba100ee 0xfdc6a183d30bc6 0x1d9c3f182cb1932 0x26944a68a0f0fd2)) (q (w 0xb34105877f0332 0x7c600081f10f22 0xb2e6628e8316a9 0xd14105848503e1) (w 0x19bc66587e683e3 0x21444dd89830322 0x331c1a6836d1936 0xd246b18d6d12e6)))))))) (q (q (q (q (q (q (q (w 0x82e11e8935053e 0x2534663820f03e1 0x318a107c23d0332 0x27c74c8bb1068e) (w 0x1740cc89351332 0xfda169c23d041e 0x24c3c881590416 0x8f40cc805d05a6)) (q (w 0x136c554420b841e 0x25841a5810310e2 0x403d88ed08de 0x1dc0ac800d1906) (w 0x23c3c8420f8416 0x3c3c4a6408f8126 0x83c047882305a7 0xe865c78046841f))) (q (q (w 0x1ec468834b18a5 0x283c36781911332 0x208c14f820f12e6 0x2d02239c00105a6) (w 0x145c537888108f2 0x62c01281490d72 0x10cc3b286cf0846 0x1e045078aa9086e)) (q (w 0x22ac4cb893300ee 0x26b4107897307b6 0x23c05b894d0416 0x423982d31046) (w 0xd2c2c7408f9306 0x23b408180011552 0x1dc33789610ce2 0xc9418e8d72816f)))) (q (q (q (w 0x23b442582d1060e 0x3a44cc810301e6 0x21c42c788bc841f 0x3542d380dd1726) (w 0x188c226847d1366 0xbec2d186350c62 0x1dc1cb85910b16 0x1e4445589971266)) (q (w 0x212c07480990136 0xd0c13b842701e2 0x2aec3cf867711da 0xf4c50786cf0fea) (w 0x1ecc2e784030bc6 0x11c2b189590f02 0x83c4b08673134a 0x8d404c809b0f22))) (q (q (w 0x82c4d680b704f2 0x404781990442 0x25cc65c850085a7 0xf4c16980d30a22) (w 0x158c50789590d9e 0x25841a18673134a 0x8844d68077041e 0x208c0cc8279046a)) (q (w 0x26404d8791012e 0x82c05b8047011e 0x24bc55440b78002 0x23c04b80b70002) (w 0x107427d408f80ee 0x4045848a816f 0x83e1ad85d68417 0x305a169c2a316ad))))) (q (q (q (q (w 0xa8410d4307853e 0x6d40d889c88437 0x19c4086431d8366 0x10860a28420864b) (w 0x11ce1f88c091de5 0x1f0c15f826d0fbd 0x22c48744858002 0x136e33880468917)) (q (w 0x11a167c2cf008d 0x196402345018cb6 0x163e32080468a5b 0x11a2d3c6250cbd) (w 0x18942b84623943a 0x18ce31d80468ae3 0x157a16dc62505b5 0x4343455f8002))) (q (q (w 0x190600086888c77 0x1a1232cc0010d05 0x119c023465b8002 0x11c6238804688cf) (w 0x185232fc0010d39 0x434c46158002 0x19be000869a8ccb 0xb62338c6250cf1)) (q (w 0xb5402342d98c4a 0x19e60008aa885ab 0x1dfa236c46d008d 0x45a046838c4a) (w 0x1a1e0008a628d0b 0x1fca344c0011731 0x18945df468b8002 0x1a6e00087fa8d33)))) (q (q (q (w 0x27a234ec0010fd1 0x45e846a18002 0x1a9e00086aa8d4b 0x2e12355c0010fe9) (w 0x450746b18002 0x1ade00087808d6b 0x22822c3c0010b0d 0x45cf46cd8002)) (q (w 0x1cfe0008b6c8e2b 0x15723aac625180d 0x1ce4023455d8c4a 0x1dfe00087f88e73) (w 0x138a3c0c62517bd 0x189461144e38c4a 0x1dce31287728fb3 0x124a3efc625175d))) (q (q (w 0x44f944938c4a 0x1fa60008bce8fc3 0x351a3f9c6251915 0x18944ce47f58c4a) (w 0x1fee6cd80468ff3 0x313a440c0011739 0x469c48a18002 0x23460008a349183)) (q (w 0x3522483cdcd008d 0x4612494b8002 0x25c60008b3692c3 0x15124c0c0011cc1) (w 0x453245458002 0x155600085549327 0x1df24cac0011add 0x4205477d8002)))))) (q (q (q (q (q (w 0x265e0008d7c8817 0x3532279c00109e5 0x46c3499d8002 0xea600083a89347) (w 0x5824d8c6251969 0x18fc02341618c4a 0x26de0008c788c7f 0x12e24dcc62513d5)) (q (w 0x45c144b98002 0x61e00081869393 0x316a4eec625162d 0x189455e49e98c4a) (w 0x1c4e000871293d7 0x31ca3f7c0010fdd 0x321c02349f38002 0x28663128c88941f))) (q (q (w 0x393a50ec62517a9 0x189423a4a358002 0x29460008db088eb 0x1c723e1c0010f85) (w 0x4402471d8002 0x153e000854e900b 0x25621efc00107bd 0x19c02349598002)) (q (w 0x1ae000806a80cf 0x30ca2e5c0010b95 0x455b4a638c4a 0x29ce0008cec94cb) (w 0xda253cc0011c45 0x46ad43698002 0x29f60008dae94f7 0x2a52121c6250485)))) (q (q (q (w 0x38ca54ac0010c4a 0x46104a9f8002 0x18e631c80469543 0x952551c00117c9) (w 0x189461c42558c4a 0x2ace0008eea9553 0x38f24e8c00113a1 0x46f44ab78002)) (q (w 0x2afe0008e84957b 0x1b8256ac0011a11 0x475046e18002 0x18e312806295c3) (w 0x3bb2579c0011db5 0x41e14b058002 0x255631289548787 0x11a032c00100c9))) (q (q (w 0x18945d3470b8e16 0x2c2e0008dc48c4b 0x33a584c0011611 0x415d40cf8002) (w 0x19fe000867e8577 0x2082359c0010d65 0x442448218002 0x6000895e9093)) (q (w 0x1aaa023c325008d 0x3b044c243259476 0x1c2463b895892bf 0xafc3434b178ce6) (w 0x1adc2b18dd09637 0x2cde4a289471647 0x1ecc03589f50b9d 0x130c4b949f58d6e))))) (q (q (q (q (w 0x18a43324b3d92ca 0x2d0638b86a68c53 0x2d1648187e11201 0x234a5a8c5a519e1) (w 0x2d6e48189011d16 0x2ada5b6c19710d5 0x2240c74ab7857e 0x2de60cb868496ef)) (q (w 0x215425d851311be 0x2dfe0cf86ae96fb 0x186c5c1c5e30cc9 0x12ec342461b8542) (w 0xebc5ac842e970b 0x10ec22588d9100e 0x23b43d28854971b 0x2e3c1a688ee971f))) (q (q (w 0x13b25c7c66911be 0x220c20d44ed8712 0x8bc11386490cc6 0x324c59187850b9a) (w 0x2aec3cf887911ca 0x1dac35b87b30d56 0x2384537875b0702 0x19cc20dc5c911aa)) (q (w 0x2312324c3b70936 0x192447387771662 0x237446b88e3078e 0x123c3bb88c4878f) (w 0x324a247c8d711c6 0x239c52f85cd1abe 0xd641e984eb091e 0x12442328c6f163e)))) (q (q (q (w 0x178c27683c7072a 0x14a429288dd0f02 0x1ecc47785130a36 0x23b435b8b7f0d0a) (w 0x234c25d88d711c6 0x237c0cf8119171e 0x113432a43c790aa 0x27f428380631926)) (q (w 0xe041f489d50f9e 0x112c22388d9100e 0x6e446e88e90876 0x23bc289851b0a4a) (w 0x1aac5bf86851576 0x2e3c25d88d511c2 0x19ec42a88df033e 0x235c1e384d707fa))) (q (q (w 0x65c2af406391c6 0x2e34223841a833f 0x17fc20788e701a2 0x27a447487810bc6) (w 0x67c28d852511ba 0x1e243d288ef16fa 0x137c1fe88ed0d3a 0x237c031882f09b2)) (q (w 0x238c24d8b8f11a6 0x18e42a84bb11ae 0x87c69e802f15d5 0x199c34784eb19c2) (w 0x181c20886990962 0x12441ca83cd0fda 0x67e46b88e314be 0x2f0c09d8d810e7d))))))) (q (q (q (q (q (q (w 0x15740cf81cf0b4e 0x298c7228a5f0922 0x10ec22588d9100e 0x144c46b88e30c1a) (w 0x234c42a851b11ba 0x9720cfc063069a 0x360c6498ce70542 0xf4c67f85d10b9a)) (q (w 0x157212ec5e311ce 0x1adc3d9825d1656 0x6e43c08063069a 0x67c47481b91396) (w 0x146c46e851300c6 0x3604402406390aa 0x65c031419f91ca 0x12ec5bc406390aa))) (q (q (w 0x1572031c06310aa 0x9761c783ed0a6e 0x1aba031c06311bd 0x215425d88df032e) (w 0x1aaa031c06311de 0x106e02c83c794ae 0x3942247c34b00c5 0xd54031449180a6)) (q (w 0x144c5c288de8963 0x33840208cce8a0f 0x201c0bd835715b6 0x141c0cd819d105e) (w 0x23ba0bdc8df00c6 0x23b4031835f0f5e 0xdb2283c69d0fc6 0xae46f545a799b6)))) (q (q (q (w 0x27dc2fb85af0be6 0x19942d388e90b62 0x235443c88e106ae 0x148c32c83090412) (w 0x23bc6a58b3f0a4e 0x18c25d850706be 0x1f8c3ea88ed11be 0x8263558abb0d3a)) (q (w 0x234a283c6730c8d 0x319a104c48f0412 0x237a2d3c8df0876 0xd7c42a45f3833a) (w 0x21540cb88de8bff 0x192667080b48c0f 0x2cc303835719c1 0x5dc30346558322))) (q (q (w 0x21ec5c48f068cc7 0x4a4016860711c6 0x1c22347c6550322 0x17408b817d02f6) (w 0xb4347800d00da 0x181c0c881330252 0x198c05a406d8caa 0x33820bdc06d0322)) (q (w 0x1b40bd860701c6 0x644193864880db 0x1b430386a300e2 0x10456d860680db) (w 0x17cc403406d80da 0x66c46f406d80da 0x2392036c06d105e 0x1dc72440e388aa))))) (q (q (q (q (w 0x5ee35a8679172e 0x36020bec6731b01 0x103c21445f38e12 0x188430f859915be) (w 0x1ada207c0970506 0x4ec4d1459993e2 0x192603f89928c0f 0x1cfa32ac5990b19)) (q (w 0x8d46dc46638206 0x17d432f468f8392 0x234c56a88dc8beb 0x25e40cb88668d33) (w 0x348c01d81328f03 0xc9c195800e8f9f 0x29240ce80168fdb 0x272e1af8780802f))) (q (q (w 0x29e252fc4c30945 0x6845134485890a 0x181c47d41a19d7e 0x159420a863094c7) (w 0xcdc460822315d7 0x7840ef86c30f32 0x1a1c18181470286 0x1b4439682bf090a)) (q (w 0x2c7e3558abb0d4e 0x2c7e58f817f1345 0x2145f78a590315 0x29bc46486c50ed2) (w 0x10cc07d81011726 0x21e44708a69086e 0x434277806d11aa 0x11ec75d4b2b8e12)))) (q (q (q (w 0x23b45348b2b14ca 0x2e5c384810d00da 0x23943e986b5146e 0x2cae46f88d308aa) (w 0x434595839d01c5 0x34443d40e38e12 0xe243f288e3110e 0x2cae1f480630a72)) (q (w 0x23b46a585ef0cb1 0x12ec47188d709ae 0x17be35589d70d26 0x360c34a8dcb196d) (w 0x30b41e9894b0b9a 0x144c55d84250bde 0x324c34286ab0d62 0x18c25d806d11ca))) (q (q (w 0x2cac72288e711be 0x1a9234ac8e311ae 0xf043878b798f56 0x101429189d70cb2) (w 0x23b46a586850d56 0x235447085850cce 0x2df646f84bb00da 0x3a7234ac8e90d2a)) (q (w 0x14241e98b550c4e 0x373c0bc887b02a2 0x239c35a8b970b0a 0x201c35884251c8a) (w 0x111c53787210896 0x235447084050a46 0x121c23984d7021a 0x18c46b88e3072a)))))) (q (q (q (q (q (w 0x12ec46f86850a26 0xf8a239c41900da 0x324c59185cd045e 0x32dc469847311ca) (w 0x13bc0318395090e 0x235c72288e70bca 0x1ac4212851311c6 0x148c2238a6f0eb6)) (q (w 0x12ec0368685080a 0x235447088df0832 0x2c8c5b285cc845f 0x179447388e51926) (w 0x2bc53788e90eb6 0x23841c583b70cce 0x239c34988d711aa 0xe8c77e8a6e8717))) (q (q (w 0x38dc649858b0736 0x234c48f85a30b6e 0x8bc24388e9196e 0x2364722838b072a) (w 0x18c46a887911c2 0x1aac3cf84050a26 0x1ad436786b1084a 0x2f0c41784d7021a)) (q (w 0x148c34988d711c6 0x237c3f388dd0d0a 0x432117c06d0976 0x135c33384bb033e) (w 0x8bc46b88e31786 0x2f342288530833f 0x235447088e51dba 0x59425d84370cce)))) (q (q (q (w 0x2f0c20288df00c6 0x238c46b84d7021a 0x391427988dc845f 0x2f0c41784d7021a) (w 0x8bc46c88d711c6 0x1a143558a57033e 0x8be03684bb11be 0x135c08684f311bd)) (q (w 0x235c4718bc3105e 0x114424187e88717 0x1c3c22b874a8737 0x8bc649839b0a62) (w 0x59446a88e1088e 0x1b4342840500c6 0x1aac55d88df0976 0x235c26b810d0cf6))) (q (q (w 0x8be333819f11c6 0x14c4239c3c11cd1 0x1ddc1c58c930736 0x199c472822f11d2) (w 0x135c086819f11de 0x238c46b88d511c2 0x1a14202806302ca 0x1e7c46f84bb00da)) (q (w 0x2a8c441419f8d56 0x2cfc318865905c2 0xe6c23985311a96 0x21e447088e51926) (w 0x1014031816511aa 0x237c25d806d0d0a 0x1aac55d879f13ae 0x239c47686b114d6))))) (q (q (q (q (w 0x1eac2fb86a4845f 0x352c32c83c10e1e 0x12ec46a88e10a46 0xe2e476840511be) (w 0x27a20bcc45702f1 0x2df4477439b8d1a 0x23a434285130736 0x12ec46f806d0876)) (q (w 0x36ec6a58b788737 0x135e47688d511c2 0x2374722838b11cd 0x238c46b85850fce) (w 0x12ec036868511b2 0x67c35589d711be 0x23bc1af80628c4f 0x1a32313c6270d1b))) (q (q (w 0x12ec46e88df0fce 0x11ec3f4468d80da 0x324c2f785310906 0x23a446c86271c8a) (w 0x201c225843d0892 0x235447082090352 0x18c0b288e311ae 0x10140cf868d09de)) (q (w 0x1b425d88df0d0a 0x14c60cf82088907 0x23643138e45045d 0x14c40d28807087a) (w 0x235c241810d09d2 0x1a34277806311c6 0x22020cfc19f11be 0x285a0a6c2c3029a)))) (q (q (q (w 0x29bc0a686b90106 0x41428a80250772 0x1aac52b86850836 0x23920a6c6b50d9e) (w 0x360c1e9894b0736 0x9742ae88d911ce 0x234c0a688dd0486 0x238425d810d0962)) (q (w 0x237c03688d510f2 0x14fc45983fd071e 0x5360cf806311de 0x13b403181a50411) (w 0x138c4744209833e 0x237c10488070896 0x8be0cf80630a7e 0xd8427582af0b4d))) (q (q (w 0x10ec47483630c02 0x9760cf806311be 0x23bc0a68669045d 0x1e142b1838a829b) (w 0x19641e083810ed6 0xff447088ed13ae 0x148c3558abb11aa 0x237c3f38d4b0d0a)) (q (w 0x28bc24d806d0976 0x2ffc677422f833e 0x158411788e70aca 0xe043cc876b0f0a) (w 0x2aec32c83c11b76 0x1aac46e852313ae 0x352c24d87e70d0a 0x238425d88ed145e))))))))) (q (q (q (q (q (q (q (q (w 0xff446f806d11aa 0x22d2117c14d033e 0x1f9c46e819f1656 0x237c25d806d029a) (w 0x2ffc5be8c92855f 0x1f9c46e819f0ac2 0x1b425d814d11be 0x2392161c2af11d2)) (q (w 0x19ec4738b7d16ea 0x1aac55d879f045e 0x1eac16186b1084a 0x10dc1c0876b1b76) (w 0x22cc157869511b2 0x148c47087e711ba 0x237c03684bb0d0a 0x23540cf83fd029a))) (q (q (w 0xfb42fd8416845f 0x10f44038073045e 0xabc474869511b2 0x1f9c34288dd0a26) (w 0x237c031806d0976 0x5360a688b3033e 0x10f447482d3100d 0x21ea117c8d90876)) (q (w 0x3a3c157c15102aa 0x201c15181a5024e 0x144c21d843d11d2 0x49e25d806d0d0a) (w 0x62c5c981011191 0x1dc29184490956 0x10b44778807072e 0xfa412189d5084e)))) (q (q (q (w 0x21e4470812711b2 0x5341fe806311aa 0xe24273848f11a6 0x295c342819f071e) (w 0x43435a86cf0d56 0x69646f84bb00da 0x3ec53787511ca1 0x14540a583b9004a)) (q (w 0x23744b1841b15aa 0x1ac452b8a71034a 0x12ec08686850d56 0x1b446a887911c2) (w 0x234c0cf83fd11be 0x256447341a5891e 0xcf427e8a030c5a 0x214028805311b2))) (q (q (w 0x1ac4538873b0296 0x90e0368ad500ee 0x1ae4032883917d1 0x3bc07582430d8a) (w 0x1a1456a89c90a2a 0x1b446a887911c2 0x9a40cf88df0976 0x20bc24788d3029a)) (q (w 0x8ba032c1a509be 0x1b8447740ef9862 0x2134042825d0d8a 0x6445680eb11b2) (w 0x4d4157818b0312 0x18c46a887911c2 0x137c417814d033e 0x1b403288dd034a))))) (q (q (q (q (w 0x1a743c488df0976 0x2c2117c6b50d9e 0xaa4124827f0fae 0x1cc0498bff0546) (w 0x10f421d880711d2 0x235c00288ad11b2 0x33f2039c38f0712 0x1d345ff82a303f2)) (q (w 0x23641f489d48163 0x2c605888e90876 0x23641f484af084d 0x1cc0588807087a) (w 0x14e40778683045e 0x69426f806511ba 0x5340cf88df00c6 0xfa469a4065891e))) (q (q (w 0x534031812711b2 0x1940cf84ed145e 0x10b4426406391be 0x234c56a80770412) (w 0x19403188dd091e 0x33c35c407380da 0x1cc40383d31072 0x90c28a801d0412)) (q (w 0x18c46e8ad51392 0x123c46980650d0a 0x235443c88e10976 0x18e0cf88df00da) (w 0x1b32032c2eb05b1 0x150c46f40738c8a 0x3be55d86aa8163 0x24fa01fc03f0251)))) (q (q (q (w 0x1e2c4c14127999a 0x67e73c86b4829b 0x1ac20d2c3c10cb1 0x20146cc420994d6) (w 0x74c4bc8667098a 0x8be42081d1039a 0x26345af8cdd1321 0xc040f08ce71a86)) (q (w 0x2c6c47f86a70e5a 0x22c46cc85810afa 0x144c0e881cd03a6 0x3dc3e983090cce) (w 0x15fc348832f1082 0x158c65342438b06 0xfbc4c8898d0d62 0x36641178943094a))) (q (q (w 0x74c3e988b10cce 0x15741e981d1039a 0xcbc42080f70486 0x15fc348849b0726) (w 0x25a2117c7d30b06 0x17dc4c642438836 0x1834458857d0fb2 0x9760e881cd03a6)) (q (w 0x2a94410822b1319 0x179a13fcce711fe 0x384425f84c7061a 0x275c48e889513ee) (w 0x1e7c25086b114d6 0x26f434242a98d56 0x7340e987d30e12 0x219a161c97903a2)))))) (q (q (q (q (q (w 0x1ec471835f0c0e 0x295428989cb0586 0x2c8a161c34d11fe 0x2d1c4b442d38bca) (w 0xf4c21d8943175a 0x25e41c8857d1daa 0x7340e982c31162 0x250a16cc99103a2)) (q (w 0x2d541e9843b076a 0x264416c898d0ac6 0x36644588979071a 0xb0c35884251116) (w 0xb660e881cd03a6 0x1f4c3338669094a 0x29ac2ab87ae85d7 0x22c43fc86b113ee))) (q (q (w 0x74c0e881cd0586 0x25e425289911332 0x1744127867e867b 0x109453587c11b8e) (w 0x1ac435b8a5f1616 0x25a46b2898d0bca 0x26f41da87e707a6 0x366419e87091116)) (q (w 0x247444a8573071a 0x7440e682c31162 0x250c175899903a6 0x25e425289910876) (w 0x1f9c12e8968867b 0xcf422a8673137a 0x12944c8843b1286 0x73416188b112f2)))) (q (q (q (w 0xbac4cc81d303a2 0x9fa12ec07b11c6 0x16c41a589910c36 0x14ac291896910ce) (w 0x1ebc2a586650a26 0x275c535830d0cb2 0x26f435586b10d42 0x19d433987f911c6)) (q (w 0x247444a857f08aa 0x73416188b112f2 0x9fe4cc81d303a2 0x2f6409683090971) (w 0x1e5c23880dd0b1e 0x64449085830afa 0x295c68a42eb84ba 0x74c16b86ab0b1e))) (q (q (w 0xd2c47185830afa 0xcf603d800d05af 0xcf4175800705ad 0x17c432f42d780f6) (w 0x29ac328864f0622 0x1ac415484b9088e 0x25e448e88950a32 0x238c4de82c31162)) (q (w 0x12944c885a500f6 0x74413f8d991116 0xaa64cc81d3039a 0xb5c420831314bd) (w 0x238c4de8aab12f2 0x26442d2807b0ce2 0x9fc6cc888b094a 0x26640e981cd03a2))))) (q (q (q (q (w 0x9743c082a912d2 0x1964128866c8553 0x15644b488211092 0x23fc28985230a4e) (w 0xd2c3d7854b0cca 0x3664458891d112a 0x275c3588a6b04fe 0x266433b88e30d56)) (q (w 0xb0c38487f912f2 0xaa40e681d103a6 0x9fe12e878104ba 0x25e40d08c0305b1) (w 0x1f4c334866704ba 0xcbc0e881cd03a6 0xb2c4c841a184fe 0x339c4b4844d0542))) (q (q (w 0x158c77b8a0b0c6a 0x4d411085dd131a 0x23fc15f89a3066e 0x305c14381a10696) (w 0x64445885810afa 0x222c3338d9904ba 0x1c5c33588e30cd2 0x1aac55d86a70da2)) (q (w 0x1f4c3588a6b084a 0x7340e982c304fe 0x8bc12141a183a2 0x210427380f7098a) (w 0x19ac44588e30342 0xb0c13f87d30cd2 0x7440e6838d03a6 0x19220d0c9790726)))) (q (q (q (w 0x284c25641cd8522 0x19e20e8c6ab14ae 0x150433c41d380fe 0x33401a8116845f) (w 0x37dc40e403580f6 0x97616e89ba8487 0xd213fc19d1025 0x66c4184035896e)) (q (w 0xaa60cd883a8523 0x206c4bd819d03a5 0x2074359882483a7 0x202440588171002) (w 0xb2e0d08c008587 0xb5e002807b17ed 0x5561f881550a21 0xc0c15f8e9f11f5))) (q (q (w 0x74c6c5806d03c2 0x1aac51d86b50d9e 0x74c5c482ca83a7 0x554074834b0e12) (w 0x19cc08882d719ce 0x1ec0028117006a 0x5561558cce806b 0xd5c1ad800f1902)) (q (w 0x4409284d900de 0x1ec0028111022e 0x3692037c1a1006a 0x140888123034e) (w 0x1fb2091c2cb00f6 0x69c091813306b6 0x1bc03d80050222 0x69c593406f8342))))))) (q (q (q (q (q (q (w 0x33ec13589c68247 0x55401a8c80824b 0x1bc09082cb02ee 0xd603d80050222) (w 0x69c037c32b1471 0x1408880350596 0xd6c634403580f6 0xfb42ae41118342)) (q (w 0x6841ca4121871e 0x5de0d084d882ab 0x2b4216bc1a114cd 0x68400942d98342) (w 0x3e0d0800e8027 0x3022004c1a10011 0x6845e142dd8342 0x4560d0811485d7))) (q (q (w 0x318a19ec1a11791 0x68452543618342 0xe260d08c6886c7 0x34fa1c5c1a11a49) (w 0x68472a438d8342 0xe4e0d08e4a8723 0x302a1cac1a11ae5 0x684515439b8342)) (q (w 0x7560d081d487fb 0x328220bc1a11b91 0x68469144498342 0x123e0d088868907) (w 0x1332250c1a11b55 0x68478444a58342 0x12c60d08f06895f 0x1f3a25bc1a1170d)))) (q (q (q (w 0x6843f644cd8342 0xbbe177861e8343 0x1ec4498b5703f1 0x137e15086ac89b3) (w 0xd741b6829912a5 0xdb414c8d1c89cf 0x4ec57044e986b6 0x83c431834911f6)) (q (w 0xcbc1968d8906b6 0x1f4a276c07b0652 0x218c6c4834714c6 0xdb42748299052a) (w 0x13a603d88df09da 0x3844276c673139d 0x2bd43228b3f021a 0x2bbc22a897a8a63))) (q (q (w 0x2c4c4c1897f050e 0xd644c28bd30a62 0x1aac34e89d70f7a 0x1ec4bf8327107a) (w 0x14c618484e91306 0x14c6298824d1b11 0x37b433c834b0bad 0x1ec46f883d01e2)) (q (w 0x14c4106832b0426 0x2bba106c531195e 0xdb44bd8213850e 0x1ef45e9898308aa) (w 0x13a410684e70d3a 0x139c4c285f712fe 0x25fc2748983041a 0x32bc177420d92fa))))) (q (q (q (q (w 0x834150836d0436 0x18842578cd2841b 0xa84106807b1126 0x2a5417c865a85df) (w 0x63408687090c8a 0x1b3c4eb80770b5a 0x1ad435585a3042e 0x237c4c286211a02)) (q (w 0x1ec150820d0322 0x229a177c2ef1306 0x4ec36786c91346 0xd7c47d88630d6a) (w 0x13a603d88df069a 0x188417782591bb1 0xa84106819109d2 0x8843be42ef80f6))) (q (q (w 0x218c09d859709d3 0x12bc6c488fb06ae 0xa8410686211abe 0x432126c24d05de) (w 0xbbe46f85ad1606 0x332416984710b1d 0xa046da8221067e 0x2abc36782ef00ee)) (q (w 0x3a745af86b50c86 0xd34257834b130a 0x25fc10681911236 0x25ec3dd897d049a) (w 0xbbe106836b00f6 0x25f42fb86671305 0x9344c282ef12fe 0xbbe1a682ef08aa)))) (q (q (q (w 0x75c1ad82450509 0x1aac51d82bf0606 0x20f4762893f00ee 0x6a435a86cf034e) (w 0x1cfc33c813b10c6 0x8340c8810d0206 0xbbc47d807b11be 0xdac5098a8a86d7)) (q (w 0x1f449f88c90eda 0x6a441e88151d8a 0x50c03b8863034e 0x19e43678b970276) (w 0x40c35a873f1392 0x237c48c8891021a 0xbbc47d819100f6 0x158c308436b841a))) (q (q (w 0xc3c18581e70d82 0x1c2415f8d6b0606 0x3c4403e86bd0e06 0x69c0d4883d102a) (w 0x2d740a3814310c6 0x2464448873f0cf2 0x64403d88df12ee 0x28ec35a86cf11f6)) (q (w 0x25fc35884250d56 0x268c47d430b92fa 0x69c431813b0e12 0x237c18580f1107a) (w 0xbbc13488fb00f6 0x8361b5820d049a 0x11e40618b4908c5 0x2241ce8805033e)))))) (q (q (q (q (q (w 0x30e33c873f009e 0x101408e80b9023d 0x93603b86ac8173 0x1f2c5cb81031af5) (w 0xdcc1ba82bf0c6a 0xc2e081819e85df 0xd5c088436b9222 0x2c52088c2a1119a)) (q (w 0x2ba2231c37306ea 0xc2a298c37306e2 0x244229fc37306de 0x118a29fc53f0ce6) (w 0x2ac448a446381de 0x1dc5038cf311e2 0x150e1b9836f1a5e 0x23c42988cf31229))) (q (q (w 0x67448c4531940e 0x150c29880971016 0x1cb45388da103ae 0xbdc3bc87710df2) (w 0x202a298c9110206 0x162c04085a319d6 0x1dd43b289f10846 0xdc41b7810305ee)) (q (w 0x14fc491891106ea 0x14c63848531121a 0x167c56b446388c6 0x118c478823d1a86) (w 0x14fc298868305ea 0x7842cc859088c7 0xdbc2318531916e 0x118e29f892306ea)))) (q (q (q (w 0x14fc17a82a11bb1 0xdbc2988ad7047a 0x150e29f892306ea 0x19a43e982ef1221) (w 0xed2177c54311e2 0x36e467f85bd0cd2 0x1d34150861f0c42 0x17146f18914876b)) (q (w 0x88442c8af70b26 0xdb46ec8937034e 0xbbc1508bb30c42 0xc2429f82f506e2) (w 0x24342a188f108c6 0xc4c1da893285df 0x14fc17a82ef1066 0xbbe486854308c6))) (q (q (w 0x108a17bc66905ed 0x1e7c3b285911a0a 0xdc41b786ab0d6e 0x248c17782a106ea) (w 0xdd41b785310a7e 0x4aa177c53f1246 0xdbc35586b70f3e 0x14fc491837506e2)) (q (w 0xdaa095c2ef124e 0xbbe1b9836f0e12 0x18d449982fb05ed 0x1e7c55d87490b22) (w 0xdd41b786ab14ae 0xbbc095892b06e6 0x3bc31a412b9246 0x4ae29f812a81df))))) (q (q (q (q (w 0xbbe09584db11a9 0xbde095867711a9 0xdae095867511a9 0x1e7c253867d1385) (w 0x1ad43f486ab172e 0xbdc488866b1266 0xdd41b7836b1246 0xbbc09588d506e6)) (q (w 0xbbe0d58c168257 0xbde04281490315 0x3ae09580eb1aa1 0x57628680d102b9) (w 0xdae5038ba103f1 0x2e8436588cf03a9 0xfbc236436f847a 0xdce269868486e3))) (q (q (w 0x62211bc1c9046d 0x290425443759696 0x36840278eb0876b 0x1cb436485ad0606) (w 0x432231c12b0df2 0x14c61cb83af0d16 0x4ac105805517ad 0x150e53a810c8a7f)) (q (w 0x2e522abce1709f5 0x130402781450042 0x106c33c873f033e 0xbfa2aec12b08ae) (w 0x8c438380ff1de2 0x13d44ac85cd04a2 0x1ac421285630c56 0x524355879f1476)))) (q (q (q (w 0x1962128c12b028a 0x15ce2d5858b0776 0x36722bec5a50c81 0x228427b84fd009e) (w 0x115c26384bf15da 0x39dc44d457f8256 0xc1a2c0c1b1036e 0x2f5c28b43078356)) (q (w 0x1a14367843705ee 0x1c522c1c12b0d6a 0x29840c4458b8442 0x67440f42ff85fe) (w 0x165e33489b28b27 0x56448281351345 0x25722d3c07b11d2 0x23a409a87090cc6))) (q (q (w 0x25fa2d3c5a700f6 0x169c2d5c86d032e 0x66c4bf45a782a2 0x2ed43fe8e7c8b63) (w 0x17160d483270656 0x17141ab8bb506d9 0x29ca021c1a90086 0x29ca2d8c1030b62)) (q (w 0x211c021881f033a 0x142c00a82dd0b62 0x257408184710b4e 0x10e384855312fe) (w 0x16ac5ae89e314c9 0x144c4bf804310da 0x241423885a70a16 0x1c244ae81031366)))))))) (q (q (q (q (q (q (w 0x10e26d88e90fa6 0x1c31185d90c71 0x11c42888043002a 0x1eea2d8c00d0b4e) (w 0x188c2d8863908aa 0x11c40218015000e 0xda2021c00d0b4e 0x194021441f883e)) (q (w 0x794361406580f6 0x40c5b88303082a 0x1ea44d545b18256 0x199c37d89a119f6) (w 0x19bc4d985ed0c9a 0x39f40fe87a10cbe 0x1a743f1898f1146 0x27c44d489b519ce))) (q (q (w 0x2a6c02183490d6e 0x22f43d645c58b4e 0x1e8436789f10b6a 0x26842b186b50d6e) (w 0x21b42d5807703ae 0xd2c140827d16c6 0x39f40fe8299067e 0xd344da85c50692)) (q (w 0x23a436985131146 0x26a403282cd05a2 0x10c06985a71536 0x3b0c38945c58256) (w 0x2e4468f8ce70442 0x26843418349069a 0xb4447480430ce6 0x34c00685c51906)))) (q (q (q (w 0x19e22ecc0650b4e 0x3b0c2d585e78206 0x359c34145ef99ce 0xcfc1a585ef0bba) (w 0x10c1a48e7d0c16 0xb44474840d059a 0x169c069800d1906 0xb4676185e6859b)) (q (w 0x257403285c50599 0xb36032834d0bb2 0x3b0a2e2c34b0b55 0x23a4389807719e6) (w 0x199c67389a10cd6 0xb341a28221117e 0xbec25645d98b4e 0x109c75c45ef8fc2))) (q (q (w 0x113431a85ef072e 0xf4c590851112ba 0x1ac44ac8b970e4e 0x199c4d085630d6a) (w 0x17644d488db11d2 0xb341a282210086 0x199c2a945d98b4e 0x177c36887f08bdf)) (q (w 0x55431a89dd0f9a 0x3477187f70ac2 0x11a42268043120a 0x26a227fc01509fe) (w 0x10c48282bf1182 0x27f427f45df99ce 0x177c6ea83ef1536 0x10c48282bf0b4e))))) (q (q (q (q (w 0x177e0ce897e89ff 0x2574226810303a1 0x158c07741d188de 0x74447486751342) (w 0x10c67989a9089a 0x252c39489a081df 0xafc48283450442 0x554077807b11d2)) (q (w 0x34c23483d307d2 0x5403b8cf31352 0x1dc21680430b4e 0x3be46d88e881a7) (w 0x177c33c41d183a2 0x74404b881f01a6 0x257403d88e90206 0x3bfc59840d388de))) (q (q (w 0x23a450e85ab19e6 0x2574226807b0696 0x34c23784690086 0x177e5a08a1a83a3) (w 0x3477184ff0d05 0x17c60e880d30086 0xafc27f885f0c69 0x1ac4393807b11d2)) (q (w 0x2414069844d1352 0x3ba069c04303a2 0x2412069c0d30be2 0x1ec47482bf1182) (w 0x2a6c4d4804319ce 0x74648285a701a6 0x3c44828b1b0085 0x19406a80dd108e)))) (q (q (q (w 0x328a27fc5a701a6 0xd6c73e829902ea 0x211c27f83131366 0x169c06a80e101ba) (w 0x1960e8806501a6 0x211c08983130b2d 0x12c2070c06505ea 0x384089c1a7101e)) (q (w 0x1940748b1b03a2 0x37f2032c9050086 0x1c54367822105da 0x40c30240e18d6a) (w 0xbd4070867312ba 0x31644368905057e 0x10c00380650b56 0x26ca032c0ef03a2))) (q (q (w 0x1b4c28985d90f42 0xd344da804301a6 0x8844f9406580ca 0x169c3398677068a) (w 0x3ba069c0651292 0x1554069895d0206 0x34e2e280651292 0x34c67388bf1905)) (q (w 0x34e2d38065001a 0x27fa070c3491111 0x339c03b881f03de 0x252416886791be2) (w 0x171408186b50d9e 0x40c2568eb901c2 0x257422688db11d2 0x1ad45cb80d308de)))))) (q (q (w 0x26a2069c2cd00ca 0x107c50f40e18ac6 0x3cc03d88e90422 0x25744a4884707ae) (w 0x44c673417592fe 0x10cc54241d19d86 0x228c1b484a90732 0x17bc35a8b97131e)) (q (w 0x44c67381df19f6 0x21b40e88a79028e 0x1b3c51d85490606 0x25fc4a486b50d56) (w 0xafc17a806502ea 0x40c02180d3120a 0x11392ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2765606863078687529874292777689889975520411670),(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413281),(17,113812943519879),(23,1035927981531652239),(26,86321797415051),(31,55616823422429918951276679),(33,1080984316958097520),(34,7822338328240803946633),(35,14362230870),(36,128103306305670),(38,14362001441),(44,12618090910408166268950),(45,71636492556932600411832456),(49,119309226369078),(50,1080984320984899696),(51,9150571451694414192754),(53,486447589735653418),(54,12214255649),(55,132502493855897),(57,37783396492984790827851801),(58,61661120461090940959932552),(61,183),(71,1116995523670302840),(78,106390084357094681826557981),(85,673512227711312025688995889160),(87,76171514199766512648683714),(88,9297978718315480530976),(91,12765561280205808680975),(92,25577393817150390941041997243886271631642970898438),(97,2312449737668424247285254487015446),(99,534854176828936409132123234440),(103,50032745381907),(104,120960977551507),(105,1080984319642722416),(112,8855491060922825105507),(113,66195551632414176914620439),(114,66196547657538609962229900),(117,1841990940970115082),(119,16107044918),(126,11437373171306787553299),(130,12618090910408166268998),(131,118477903405421912725274630),(132,72846267097939447437983878),(134,14362787926),(136,132502896484505),(137,8855423561356589006903),(138,98968060395688),(144,8670960626972396986483),(145,101166680875161),(146,747788327763868519769317892113),(147,963883580156223566),(149,67),(160,8670956121173276352647),(166,1135043460169924701),(170,116561924391106),(174,8117553791813754781834),(176,940910600227007776968173052012),(177,120409610993820),(179,114852565094406978030247963),(182,12987070831177367224352),(184,8892123369431062618246),(187,977399330331181209),(188,6937391256114866212516770131591240),(189,932293507216048150),(190,127005808066583),(195,542278793642921171429886263318),(196,157232310468630),(197,157232310468622),(198,157232310435854),(199,157231907782670),(204,9150517408498885935224),(207,47834259308566),(208,101716369547403),(210,1693419988130136137),(215,80273610948643),(220,16980582641),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(225,14905419600110310195234),(226,873791246241448070),(227,76171182131329593450250374),(230,508963386433069073),(233,569518311391452453468308365334),(234,810744151738220686),(243,10847144907794660253702),(244,10847144912193310744582),(245,1116990026111975440),(248,74961887160650264221007992),(249,13208620921142909927527),(251,1035927981531660455),(252,1035927981128999046),(253,7018293144695921571928420030791706),(257,7302553858654636807934968194465862),(260,381),(261,43433863675930),(262,15704907872),(263,11611078689),(264,287),(265,13577600841912312234087),(267,128104850071694),(268,103367622153040725921095702),(269,132503701938336),(279,113812741292054),(280,163425616307353245215308726278),(281,14905446625006609326090),(283,8671005642625155195053),(287,1058470171944280203),(289,86446829827249105673650198),(290,1053956124741828779),(291,1053937981860438154),(292,1053944578930204810),(293,1053944579064422538),(294,8892262988718240292879),(296,1304750141783338864900972575304476807391461403),(298,41875550224955183330764771581166501936),(299,8633913992245169733770),(301,1053944578862850186),(302,1135043459901522009),(304,8486434621845811880075),(305,9298240006267967250602),(307,138554573168781),(311,11142090152090762821673),(319,981863890114265121),(326,1414193508872806426),(328,837753100084658209),(340,981868288160776225),(343,8080493645739030790198),(349,1382802750310584181911351040286974821047517218),(353,623992508823116490248271814672),(354,11289668611578937106450),(355,11289920813158069854226),(356,11289920815357093109778),(357,11275575435),(358,1080984319105851504),(359,102816485367922),(361,4612203994514123972650),(362,102816350888050),(363,1139532216458084546),(364,66196621656182437952249999),(365,819754100241612915),(366,995415927595483293),(372,15532680958410100195348),(373,1121515617918664857),(375,136901010071697),(377,130306021105862),(379,1288079526508888075),(383,2066283061724913549334),(386,1974445),(387,136900942962833),(389,47834259308599),(394,10470162465),(397,36574286124867380379582496),(398,247723820377620494),(399,9298239962826049708049),(400,792726452680319022),(401,76171476923427309207920729),(402,311),(408,6678473543791827665040),(414,9335038905077571535002),(432,98967926202503),(433,76473081472792229632860314),(436,48384350666774),(437,71032878246906568029356166),(439,1058448728514576526),(440,8670956121173276180594),(441,544988887400054809),(442,265735469906739222),(447,1612416773058781282),(448,14794739153262386675778),(450,1035948325181448397),(451,563013732679901276),(452,810744701695393960),(453,98967926202510),(454,102816149790888),(456,8043622688235273388188),(457,8043591158639566749851),(458,98967590625448),(461,986399382491603098),(464,842266599142613106),(466,12027664488512367419398),(467,12027736546106405347334),(468,20605488388512722794080815482061471776),(470,932356187030143111),(472,1010262439420710375717817466898),(473,127007485706375),(474,3813563557349565451057300626683036591835922438),(481,4612208486565657526298),(483,343),(487,594277110627219172277757411350),(488,1117010367815032890),(490,2028466291749516073564784185065478),(495,50029926785038),(497,12175256455500821782538),(498,12175328513094859710474),(499,12175328519691929477130),(505,1058459725174530187),(507,71032730812578761746538634),(508,1053955576194228362),(509,579425459663930110096941596806),(510,72846451475293346767110286),(517,7140032177226189398194071995605024),(518,120410617782426),(519,5111763977948954719381432126767249),(520,111611974221965),(522,1819518574713471015),(523,1121498023853416620),(525,517963990832963606),(527,396364601266192399),(528,104584702257691367991533587),(529,1504245711217672206),(530,3416427),(533,113813011087375),(540,35063091916325800731099158),(546,8633913992243559088167),(548,1085496715363344544),(553,75264635254997320633229446),(554,1892466),(559,12470404365078758055954),(560,12766061198457352970266),(561,8782565635006407006921444038983686),(563,120410819158130),(565,11585037213481465954351),(566,986406529451376754),(568,120410684416114),(569,1612345298024849481),(570,579422134970316159343226077299),(577,101716369547399),(578,4243016879570935824406),(581,113262784274447),(583,986402131270672523),(584,104576326557677773400432651),(585,16443482227),(587,13892640843),(592,1085466478256726191),(593,544997684231733304),(594,8523382166934332653710),(595,1540279456911474758),(596,1540279456911474710),(597,1540279456911376406),(598,1540278906820018198),(599,102816082624673),(600,11275575443),(603,129205167054990),(604,66527433523256),(612,1540297598853333017),(614,65288340659811394471993479),(616,16617317561419301641822431885672923142),(618,2434136767347830231678982132613144),(619,4192877687674215211631825992392432482469347382),(620,1121528810178928774),(621,1499250),(622,3481903),(623,1085481321865011342),(624,13208413748962376736809),(625,9335169526510537777267),(626,16174686254),(627,1139511872539852896),(628,11476099098),(629,819754099772031030),(630,1117010915289251929),(633,53332421566489),(635,1558296054712647754),(636,12765664863547799822362),(637,1558296054712582170),(638,1558295504352788506),(640,134704470073458),(641,1950088878576943126),(642,1022573837773095336522956595222),(643,1892438),(651,117269494288334069109948482),(662,139104664068210),(663,59485062437019639940397353020015870024),(664,8523328116590300037175),(665,1558296054712582203),(666,114856808354507320143347802),(670,1932087675817869326),(671,963141228878316783730038145047),(672,13893156879),(673,1040445325591035990),(674,436899197539819542),(675,3813581253694423748267124231403134580783398918),(677,1711436585662947419),(678,12765628834750780792858),(679,4612203991214515216463),(680,1058466318485553230),(681,1117024663345430617),(682,43433863675926),(683,104579721240502737086144538),(686,2332729673507765141262236760932374),(687,1585320401323098144),(690,194620672491619),(691,194621209362531),(692,194621209395299),(693,1053970420540760265),(694,747788327911460538984306098190),(695,1859799),(696,15705333875),(697,113652235457531251960594505),(702,13872496541113814548536),(703,3858193635121068443402515334027711944998404102),(704,1612415116274950179),(705,2028481148239097785172451578347543),(707,931043344219167655751412547668),(709,94012204007450),(711,1099002567986659442),(713,1080943082923106337),(716,359),(719,72846525437937515333279914),(723,1080984317495238768),(725,131951865233441),(726,1288077325875019790),(728,51509958133631061579194132508990128138),(729,13282160193960348811304),(730,891425031574052344718489354278),(732,132506654941360),(733,1288072925815160849),(737,1117024664621465800),(739,1117024664621220008),(741,247617327665806401165731299357),(746,1540279456911474743),(747,10470228001),(751,481917598943272974),(755,47832447057934),(761,100065759608855),(762,1711436584052170797),(763,563016481593237611),(764,76473450488742895968469198),(766,1085496717980688557),(767,139100435169308),(771,63225878470685),(772,15906717917),(778,1657386792527921200),(780,136901411921943),(785,7158178972145177116786),(786,950359589014364275),(788,14020088509201847705651),(793,15235440754),(795,136905372827879),(796,8338914725095779025010),(797,1693419988130136120),(798,157240564908046),(799,623994324019964650324212531314),(803,1753174),(809,13724936101522781667380),(810,57181517660198),(811,1288072926284955665),(812,1693419988130267224),(813,1693419988130267192),(814,8670987648569691291822),(815,208915598770268),(816,129207784562827),(817,47832447057946),(818,208915598835820),(823,208915598835804),(824,1117019165787865203),(828,2147663886),(833,15436898419),(834,53332488683552),(835,30790016974870),(836,544983387359035417),(837,48384350666807),(839,8486344547104082747565),(843,16175136941),(844,8043618185727237685262),(845,3357699279667998572614),(846,413),(849,101716369547318),(850,931039717331005828323848421448),(851,432),(852,131955220553745),(853,420),(854,8892262988718240293006),(855,563003285641101341),(856,416),(857,2535581007247792619711620637384738),(858,428),(859,424),(860,14351864145614343323654),(861,120410415939723),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,1288077325875019802),(869,11745468558),(871,3514655),(872,3547451),(873,990912328639144083),(874,1135039063265132714),(877,3514641),(879,3350805),(880,8276094665860160089353458796740640),(882,3449113),(883,3514649),(884,3416349),(886,282270278373146871828672757766),(887,3383583),(890,52174227238944232049366363492227039238),(891,297135834677144667480610062360),(892,3547423),(894,1414189110826254383),(895,157239759601690),(896,2176968032516785356826),(900,1761394),(901,581890458266250536891381235826),(902,1035941171577012321),(903,14942313105852063088706),(904,136895842115635),(905,463901001343385614),(906,32438948806682),(907,3547439),(909,3186995),(910,17780452848009533727281872568123080722),(912,3187015),(913,11142315338119445266446),(915,3416435),(918,3547447),(920,123314123386405015691821122),(923,3350841),(924,986399381619105906),(925,3416379),(926,16712081577),(927,2147696662),(929,1058466323385409690),(930,80273610948709),(931,3219787),(932,13208413754460270772294),(935,1035908187906162790),(937,6937153602761000305435512970862614),(938,579422437386274564424498511987),(942,1080944184179867760),(947,3514703),(948,3187027),(951,12470525977662262501394),(953,6899902032168378056819),(957,61149599567608196705159238151102537776),(958,3959767066),(959,4243215057748501389391),(961,3514715),(963,702641815480746012),(966,1950089428668301334),(967,1288143306437689370),(968,1116972981198831736),(970,1053922586415644778),(974,8053899350),(975,3449191),(976,68727597850716),(977,1117024664621220017),(978,563016481593106461),(983,1711436585998639196),(984,747788327763868571996120236046),(985,3481963),(986,981868283596857368),(987,11585348008035242885159),(988,130872714015390714592428087),(989,15705358563),(991,1080977170065604742),(993,517946396431958042),(994,13872496542762679066649),(995,96218677321870),(996,13208332681418425950255),(1001,2039922),(1004,623994324019996184869802205299),(1005,8080547705428643274907),(1006,2535600817311215543840439949131810),(1007,6899902034917157068915),(1008,517972787932479526),(1010,13893189767),(1011,563003285842886688),(1013,1135039612953886923),(1015,50583642456090),(1016,172634801659954),(1017,9297807598024261525520),(1018,9298239943588489093232),(1020,76171477031524700146016371),(1021,102262232268823),(1023,85772108693537),(1025,76171477306278366437531848),(1026,463919145969901590),(1031,96218610139289),(1032,563016481593196636),(1036,774711505421729808),(1043,702645112874147868),(1045,810742502202212376),(1046,927841588460920886),(1052,14315123814493300736017),(1055,132506654728361),(1062,927841588460568591),(1064,101166412406929),(1065,3394610782212584636438),(1069,12618009843415447429145),(1072,10552519497145680920598),(1079,118207700803608),(1082,1080963975791517750),(1083,76171182131347190535807123),(1085,819735405792378934),(1087,837749804301860922),(1088,3959832602),(1095,981864992377716826),(1097,136905372336297),(1099,8633918497494601515146),(1100,1053958323832209555),(1102,1053959970750283865),(1106,14020088509751603503133),(1107,12214747222),(1108,10551947485560401297437),(1112,1135006073687965820),(1114,927841586380546102),(1116,113261912653878),(1117,131955221250102),(1118,1012721392766761445256486690830),(1119,1058448728716075162),(1120,58827831918639),(1121,14942159963120948363279),(1122,1080977172481187894),(1123,131953610326070),(1124,15089733922307694616582),(1125,14942272563556993163270),(1127,102816485294234),(1128,3959832618),(1141,1117005966950203407),(1147,6826088033726422458510),(1155,990912327095312498),(1175,136349106503713),(1176,113812741644303),(1181,856730677555863171585989828686),(1182,9298140911124588765262),(1189,517972787932512298),(1192,9298212941231439978587),(1194,1666451723256750181),(1195,7896044216647773003834),(1196,58830449360938),(1199,1135043455740772441),(1200,26391433527334),(1201,103371201177185291808202822),(1208,3579078226250094272541),(1216,206716307021912),(1220,1139531116342124698),(1225,463901001410535438),(1226,53332421484570),(1227,871584748658467005220858331168),(1230,931005871798895159290219675704),(1233,63225878470682),(1240,9298276025714439250016),(1243,7140032177226632345236223594078240),(1244,7505115550093174195750185911320626),(1247,1117024662808625249),(1248,136355549659256),(1250,196819561537571),(1251,1360149213027319825),(1252,50031738748950),(1254,1117019159009239136),(1256,74962256181087482048905248),(1257,1288079525166710806),(1260,102261024579611),(1261,120410416210059),(1262,1067473522573025395),(1263,203417369329699),(1264,1035947773545725979),(1265,2892063),(1266,10201727009),(1267,13893189647),(1268,9335169526510470668403),(1269,8080637785668265795699),(1270,1080990364070625377),(1271,594245071879327059109264850984),(1272,3481959),(1273,72544035498868367010684970),(1274,69521277926230652866912298),(1276,792729753027223687),(1277,1085494515534741673),(1280,13892804747),(1281,129206509478030),(1282,118211392708743),(1283,1058448728514674830),(1284,11142297321521979711530),(1285,111829881547431942942285874),(1286,9335137998015013798062),(1287,579414578187675272741955616882),(1288,126454038577185),(1290,13892116495),(1292,9298276019114752237646),(1293,11142315338119512449038),(1295,1288082823433101326),(1296,108206498447123605403295782),(1297,1711436585998581813),(1298,12765709902292852490266),(1299,810742502202245148),(1300,581900130890490747562029564038),(1302,1139543212648317130),(1304,37783396492990289057349664),(1305,963850593868234838),(1306,517964540790104090),(1307,3514721),(1309,3449143),(1310,13208918209298200059942),(1311,8486322025257252274310),(1312,2028471242300489109506482273075206),(1313,707150362641645626),(1314,1715922041670549530),(1315,1134987379708313724),(1316,80273610948704),(1318,14765744323),(1319,3383607),(1320,747786514375157185341655736334),(1321,2066283055127843782678),(1323,3449175),(1324,2810143),(1325,3247018808625516986390),(1326,3383639),(1327,4464621029226963460152),(1329,837732759052410909),(1330,12987052816778924843040),(1332,1117010367546597430),(1333,3416445),(1334,1080983769819512859),(1335,14315123807345938333762),(1337,66194370657973198062354454),(1338,127008023109774),(1339,118211393167502),(1340,1745010702),(1341,4612122917624860860448),(1342,927794302950834198),(1343,262466865186225991416331493382),(1344,109412029908202684592807978),(1345,1035945575462789254),(1346,2332724718724998253256490438705158),(1347,896312544523829383),(1348,71032989121046137846489222),(1349,846853145309220564801958363154),(1350,13208413754460270542886),(1351,92919471218833),(1352,14698438810),(1353,100063611895862),(1355,8670987639222433071242),(1356,9298086821201158496334),(1357,1058466323049865370),(1358,119857237196827),(1359,76169927396920719559032864),(1360,63779392602162),(1363,1035930179346415643),(1364,8080637785666051260531),(1366,819708464468508697),(1367,138553096110173),(1369,7600878292671192629274),(1370,16174678121),(1371,4243233054552609906714),(1372,132502963200105),(1373,3449203),(1374,544999332492271641),(1375,1116992773347344434),(1376,118211392684167),(1377,7651115062),(1378,64987400504012844940984455),(1379,118761685803158),(1380,981863891188064346),(1381,1080983767000817754),(1382,1695939),(1383,8486484158686758821927),(1385,262466865186225991416331452422),(1386,50031738748942),(1387,16175136943),(1388,96768768434215),(1389,100066833702966),(1390,1396163716932059174),(1391,1135037413930401964),(1393,4612231017761222754360),(1394,86446239810705904330080278),(1395,2170465435547780508135207559380998),(1397,67133519155187911042231414372339908647),(1398,2028466290842674116885172300431366),(1400,113810661818503),(1401,7464550728467797728579036809797680),(1402,113643639274792352479641625),(1403,138550948733084),(1404,9335038907827223019674),(1405,129207784136843),(1406,1053941280126771306),(1407,9150638961153368858711),(1408,1058466322848465038),(1410,58827831894042),(1411,7895909108658951888924),(1412,7637438494102201303062),(1413,1010196855158147835432710717472),(1414,12349341745),(1415,8634062628076712738963),(1416,16710811702),(1417,12148146336),(1419,64985149875126264366972970),(1420,1012721393541574235948188811274),(1421,517946396499173398),(1422,2028404386284037923462673126735878),(1423,34759052549880936172634145),(1424,986406529451647123),(1425,517973337956999210),(1426,2028466291749516060052333485178886),(1428,7600743172038122463310),(1430,1058466323049701515),(1431,810742502202146849),(1432,129207314800838),(1433,819734300642893839),(1434,819750799357165583),(1435,70730646877534465519370282),(1436,1135039055814991951),(1437,1288077324331466777),(1438,1117012560395837527),(1439,563016481593032760),(1441,1053956123936522411),(1442,70730646787462470421659686),(1446,119859250954267),(1447,8634067138824709456076),(1448,108203325485551235583762470),(1449,132506990739625),(1450,13356005721448725102666),(1452,7637771781922016583734),(1453,7261682063565781206096727329161263),(1454,1288061931168702486),(1455,68727060914268),(1456,131955221282874),(1459,102816552386614),(1460,1139539913509396685),(1461,563003285909995552),(1462,1053928081825996833),(1463,3209985700644520198170),(1464,1396163716999209010),(1465,4464503924086947323918),(1467,1288072925882269703),(1469,136905372278944),(1472,119858043002970),(1473,208923115102324),(1476,11342651537),(1477,1121528809105104992),(1480,9298240006267967332527),(1481,15052993570294320398402),(1483,3514711),(1485,13651153627726985224245),(1489,11812470841),(1490,108203325476538536287461383),(1493,9298240006267967611082),(1496,7158129430352400441490),(1497,139104396075184),(1498,98967925956720),(1499,120960977551387),(1500,1288114711418036256),(1502,65289853400915678338375816),(1504,139104396075183),(1506,96218677100583),(1507,16617195862012337906097615701350211602),(1509,11437526317883373985814),(1513,1135039063197065312),(1515,14351864157160289263626),(1517,16175169681),(1518,139104396075153),(1520,127007486197961),(1521,93693780387187691868045327),(1524,1582191371073917348503010435743750),(1525,128654136025194),(1526,136905372786863),(1528,7158124910807975280774),(1529,16175136913),(1530,16174424169),(1533,1612398074918617126),(1534,1288077326143430681),(1537,132503500431505),(1538,132503500464273),(1542,1058470171944542378),(1544,1612416766616059942),(1545,2089335797133173826439968242941962),(1547,136901010129049),(1548,1085463728604979342),(1555,262473514573395310948597170186),(1556,11437499272096421175334),(1557,120410416398475),(1559,29922832695026112912244742),(1563,12987070831177165439005),(1565,1035927976296177703),(1566,9298244509316563935374),(1567,1414162722278776874),(1568,1049465171377447046),(1570,1035947225669755014),(1571,13651113095330943262770),(1573,113259361722383),(1574,113259362263136),(1576,136900540366993),(1577,86447346507247450219020379),(1578,1080990368231374945),(1579,927843788289327131),(1580,1080966175620202523),(1582,247607957310063223079140941863),(1586,837768498281513018),(1589,72846377850447738093035693),(1592,1135026963334570077),(1594,1080983771161567322),(1597,8486322008206566809616),(1598,132506990272657),(1599,224308023312483),(1600,16107815056),(1601,8634062630277010899082),(1602,1080992560543703057),(1606,1597518),(1607,107212048482320),(1608,103371644007166285533864018),(1609,8634112154473641828406),(1610,6494015110253986848910),(1612,1058470170803527855),(1614,1000289707918863523600560095266),(1615,9150666052577034363022),(1620,96768768532615),(1621,896344759624742151614636867626),(1622,1058466873409249419),(1623,1053944579802652841),(1624,708174244735713846544371671072),(1625,132506721837225),(1627,990912328639144093),(1629,11326751249810657181730),(1630,86447494243329625943932975),(1631,1504245711217672239),(1632,1040445325121503367),(1633,136349643120727),(1634,1711436585461702748),(1635,136351992578168),(1636,7158178969948368552070),(1637,136353804386393),(1639,792717656788664456),(1642,65289927187896921448718471),(1643,1080992563093913697),(1644,1135022565288525917),(1645,1085467577835462710),(1647,819740898048262171),(1649,927841582420713487),(1651,1425454),(1652,138548935098401),(1656,13208386729564038815782),(1657,129207314800782),(1658,774711504548929569),(1659,508960090314432537),(1660,1135026965348057115),(1661,8855473083357954695207),(1662,8892384588107202551974),(1663,130305752514731),(1664,623996742093032377854448730280),(1666,96768767614991),(1667,224308023345251),(1670,9298194954321929101383),(1672,136905037275306),(1675,9298276032309361516649),(1678,94569275564128),(1679,9298240006267967209642),(1680,39879294322437406574149104038595362856),(1683,10552519497145680920590),(1684,1288061932712206361),(1686,563012083009732650),(1687,3210102802481504583694),(1688,12765664862997775466555),(1689,129207314800775),(1691,81606662225022581280423942),(1696,1080943082922696719),(1697,1062978719843836079),(1698,124806650757288),(1701,9150404784419448447030),(1703,15089733908563463725062),(1705,1085463728873414798),(1711,16175128745),(1712,127005338452137),(1713,66195846802871445708161179),(1716,4192710258614144095408718211193115768867061794),(1717,11437499272096421175318),(1720,1053941280395296874),(1722,927840490828922958),(1724,8486430115490425069607),(1728,117659959230487),(1729,8633913996085943459883),(1732,98967590600800),(1733,86446239720610822038487062),(1734,70729023428980979902242951),(1735,16711630934),(1737,8486186851289478258711),(1738,9663946777),(1739,8892384587006146854928),(1740,1035926881885814886),(1743,1288072927291637782),(1744,1396163716999208998),(1746,101166412464265),(1747,623996742093032377856529334414),(1748,932341891634348167),(1750,113256140496911),(1753,109412398870107956040917039),(1755,12618036865013211848759),(1756,8486322025807343861928),(1758,569514684466392652439331405958),(1759,123315045737123898500644930),(1760,3394610782210772647958),(1767,127007485730951),(1769,103367400792108542871592982),(1770,1058466873409659027),(1771,101166815117457),(1772,8597218666330316988586),(1773,14351864159359312551942),(1779,114857251004273410274369643),(1783,138554371817676),(1784,1288072926284922897),(1785,932341891634372743),(1786,8633913992795529773222),(1790,1288061931168702478),(1792,139104395960496),(1794,767614100285683728870908674075),(1799,131955221209263),(1800,13872496542763753201720),(1803,113812742193227),(1805,1010267275345448851108805279782),(1808,75264229273503114548084790),(1812,6789090952341407989849),(1813,136905372278929),(1815,932341341542989959),(1816,1288108114348269600),(1818,8634112156672665083962),(1820,4612231017211466883163),(1823,761188061149233288),(1824,1135020364117450849),(1825,1135039061318140001),(1827,981886983817371675),(1832,12765664862997775466522),(1833,9150638968851158327395),(1835,123314123386407213708361757),(1836,93469629595694),(1837,1288055334098911249),(1838,1035924132904878113),(1841,981902378725490711),(1842,1288072927291588630),(1843,927833342124089482),(1847,981886985562406939),(1848,132506654679185),(1849,55616823422429918951276689),(1850,1080977172749623354),(1853,981884784526180375),(1854,1080962878159519856),(1855,9298212975316300472413),(1856,986403780672307293),(1859,199018785882147),(1860,837755299107913761),(1861,108203104088588605979025455),(1862,91882494798276926070161448),(1865,981897980947316763),(1867,85771571437601),(1868,113259563843727),(1870,68727262290027),(1874,927843781712404495),(1875,76171182126839191988600874),(1879,8670956114573656211590),(1882,981883686357368922),(1885,12618036865563303231567),(1886,1117012566838542363),(1887,810742502202146832),(1888,9298275989428407902297),(1889,1080977167783157775),(1891,9298086840441269624910),(1892,64987511238522682488291475),(1893,9298239990320350371933),(1894,136900540342417),(1895,118211392954503),(1896,101166882201745),(1897,12147884065),(1899,1035927976699158551),(1900,9298240005716868702286),(1903,96218610008097),(1904,911198831170329072692273528880),(1907,101166680875153),(1908,15503638614),(1911,129205704024239),(1912,1612345298024603689),(1914,1040451924875927691),(1915,91277847448039477437923375),(1920,9150287690829002579996),(1921,1058470170803527819),(1922,981886983817895994),(1925,16711598166),(1928,963203791195364248659031146513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c090846902a9 0x39f20bac01505ba 0x3ba0e8c32b064e 0x44e33b80ef8226) (w 0x66c6588dd719cd 0x207c18481a912fe 0x34a42dd868710da 0x1ad4367884701e2)) (q (w 0x2202168c8e9057e 0xb4476480dd18b2 0x169c08988e9057e 0x34c48280651292) (w 0x3bc23782cd0086 0x1967618a788087 0x1afa077c12b15cd 0x4ac00141138256))) (q (q (w 0xb3609586c28007 0x2c62168c12b0d89 0x4ac1c042ed8256 0xf5e095870e8703) (w 0x2e4a27fc12b14dd 0x4ac35c45498256 0x169e09586bc8b2f 0x1f722ddc12b1195)) (q (w 0x4ac46445c58256 0x8c609582308bb3 0x353a2f7c12b1825 0x4ac6b445f18256) (w 0x18060958dbe8bf7 0x2f5a302c12b1185 0x4ac58e460b8256 0x186e0958dda8c23)))) (q (q (q (w 0x395a313c12b18b9 0x4ac37646418256 0xea609583a88c93 0x22f2326c12b0e39) (w 0x4ac26a466b8256 0x19b6095873089ab 0x172a33ec12b1071 0x4ac5f445cb8256)) (q (w 0x1a3609586e08cff 0x3c4234ac12b1615 0x4ac35946a18256 0xaee09582ba8d67) (w 0x145a35cc12b0de9 0x4ac26845178256 0x1af60958b1e89a3 0x2e2061c12b0185))) (q (q (w 0x1e3435340b98256 0x4ae4748ce719f6 0x2b6a04cc0990eb9 0x1ec5b346bf80f6) (w 0x1b1603d8cda8d87 0xd20b2c1651c8d 0x1f4c0334035801a 0x1b3603d877280cf)) (q (w 0x582370cd8d1be9 0x65c2e541618d26 0x1bb6306877a8b97 0x3424d8a011551) (w 0x191a37ac4db07e2 0x1aea37ac6f50cee 0x2442b6405d80ba 0x7240fc456d80ee))))) (q (q (q (q (w 0xb0e161881e8393 0x129a37dc1cd12f5 0x2052383c4c3078e 0x1c1c37dc97f0df6) (w 0x68434b892f19ce 0x276c4f28131065e 0x45c086806d0322 0x311462083970dea)) (q (w 0x2a0c006844d0796 0x144435d8091000a 0x123a34bcc2b07e2 0xfc434b831517c2) (w 0x68234bc6bb0122 0x2944143836d06b6 0x1a0c32e86a70e2e 0x279418a86cd1dea))) (q (q (w 0x1dc4ed8ce7001a 0x64435d805f0122 0x1bd41f8869708da 0x11b6319866080bf) (w 0x31ea25ac4b51855 0x496048856d024a 0x12d61f884b50a21 0x29a22b6c44d1a5d)) (q (w 0x67c5cb84a70206 0x234a330c10d0d6a 0x18dc6978807063e 0x123c0aa84130cc2) (w 0x4421383970756 0x24403b89db19ce 0x1bd4086805f0d76 0x1434244844d096a)))) (q (q (q (w 0x49218fc3f10a22 0x1c5c52882870212 0x276c67380050d4e 0x1bd425a86bb00ee) (w 0xd8c18f400587e2 0x14342448005084e 0x161a683f10a22 0x23bc4748b5f11cd)) (q (w 0x42603b86790206 0x2bc6978a690d09 0x4242138385072e 0x17c35d80770022) (w 0x144c22684b5021a 0x1444002850d0912 0x237a084c6f507e2 0x1aec03b81090bce))) (q (q (w 0x1bd425a810d00be 0x29a431b88c68213 0x23bc20988df16d6 0xe5c1d58d2f02aa) (w 0x1dc0088109084e 0x43402f86bb0122 0x144c22684b50dea 0xfc4288850d0912)) (q (w 0x1444554846d000a 0x1741f8800d096a 0x207455b8808800b 0x1b3c0c58e5b166a) (w 0x234a02ecce70d6a 0x17e6738d830efa 0x6fc0028dd51451 0x7ca048c0d1000a)))))) (q (q (q (q (q (w 0x166467840d18b46 0xee42028a408213 0x1a140278021024b 0x1b3c0cd8a1f0d92) (w 0x1ad45cb80f70952 0xc7e20f867883e7 0x25843de85890c29 0x24c60c43638d3a)) (q (w 0xcdc02a83388127 0x2534189883687e3 0x107e2cb86c08827 0x11b669983ef0121) (w 0x6441ad806f19e9 0xd6c40c448993ca 0x16843338c9e891f 0x162609a87c2896b))) (q (q (w 0xafc0eb832515b9 0xa0c30b85da8b33 0xe0c25a85a104ae 0x6fc2cc837906ee) (w 0x21fc43d84550376 0x20d4601809e896b 0x2b8c49a83090626 0x28b45238acd0c8a)) (q (w 0x176c2f189350b46 0x27a2ccc1bf06f2 0xafc34488351712 0x171c2138667126a) (w 0x21fc1bc83770706 0x166467e43838cce 0x9dc2d086670706 0xddc0df84b504f2)))) (q (q (q (w 0x92a13bc2f50376 0x9dc283424b952e 0x6ec1bc81bf0496 0x92c33a88d68497) (w 0x2a42125c4550376 0x6ec12582778686 0x15141a5878684f3 0x28cc49a81030986)) (q (w 0x6ec52486730cce 0x223c33a887b0496 0xaec591424b84f2 0x1c4c2458ce684f3) (w 0x10ac38942bb99ce 0xddc110887b0576 0xde4673824b0e9e 0x6ea15dc07b0376))) (q (q (w 0x156451a42f5991a 0xe0e0c1818100b2 0x1a6c26084bd15d9 0xe743bf84570842) (w 0x1ad43c18b970d9e 0x12d603d88d68857 0x8f443f814b0f86 0x1adc3d98a811252)) (q (w 0xbd415d81bb0442 0x1566447824b0e9e 0x166608187091465 0x101c1df8b25033d) (w 0x28cc035839d100a 0x23cc77787090f2a 0x6bc11081850296 0x1d3c15d81bb0e8a))))) (q (q (q (q (w 0xbd404280890496 0x166426d88d680d7 0x223c0dd806b0e7e 0x12ec563406b8ab2) (w 0x9240e48256835f 0xa0c64a81f88393 0x66c03d829f106a 0x92c0fcc1911492)) (q (w 0x20440681bb0576 0x1dc17a81bb00d6 0x7e603b81f880d7 0x2a4409a86c90969) (w 0x1ac040880d03f2 0x1ad436781bb0576 0x1f822acc24b05ea 0x3a40d745c783ae))) (q (q (w 0x4d4289873f0d0a 0x15645198a91149a 0x1ac040880d03f2 0x6ec12582bb05ea) (w 0x58a035c1bb1236 0x9220b1ca4d0a76 0x28b4151861f0c06 0x10ec21e892d101a)) (q (w 0xbd415d8379037e 0x197a0d7c1bb1492 0x143a0fcc69d0fc6 0x7e4289855b0c7a) (w 0x2034151861f0bc6 0xdec21d843d125a 0x291c35a86cf06f2 0xaec03582f5035e)))) (q (q (q (w 0x6ec13b81bb1492 0xe7429e86b4835f 0x28cc1108b1683f3 0x92c3a783db03f2) (w 0x3bbc3ca806b05ea 0x6bc44782bb0376 0x63c3e185988377 0x21fc03d887b0296)) (q (w 0x223c35a86cf0376 0x1ae110806b035e 0xafc18980f105fd 0x10dc30585168377) (w 0x22bc4cd86cf05ee 0x1d0414642498a32 0x15241f082d08497 0x265427d801d08ba))) (q (q (w 0x4f41ef873f0fde 0x41a13bc6b50f06 0x132c34241078b4e 0x132c27f42bb89fe) (w 0x1b3c17b860b0b06 0x66c42542f58d6a 0x11762698abc87c3 0x54623781511535)) (q (w 0x143e03d86bd00d9 0x1b0229ec19b10dd 0x8a431885970af6 0x15660d982bf0446) (w 0x1df411182290c21 0xce635386d10672 0x19ec3d085211e01 0x23ec58d87088b07))))))) (q (q (q (q (q (q (w 0x20f407883090696 0x1ec036819106da 0x18140e145998a7a 0x180e32186648bcf) (w 0x30ec281c5030d4d 0xaac1528d1c8c2b 0x14f62eb853d0b32 0x27922ccc5a70ead)) (q (w 0x3c04436453d8a7a 0x3a9453c461790e6 0x182c53c4485890a 0xd5c1ad88b08c6f) (w 0x98c74e8d708cc3 0x98e1ca82b1176a 0x784380817f1635 0xdb41c4830919ce))) (q (q (w 0x31943fc82bf04c6 0x6441a5835f0cc2 0x36641ad807b00da 0xd5c2b7835b1712) (w 0x14f433987090cd2 0x289c0cb8d8884c7 0x15bc5c4853c8adf 0x2db44be466184c6)) (q (w 0x1a5e53188628d13 0x99613282a50c3d 0xbbc30b469b8cc2 0xa94131853d032e) (w 0x1a5c34d866106ba 0x1ec03686610692 0x15ba152c70904c6 0x14ac40842ef9712)))) (q (q (q (w 0xa941938c028cc3 0x3c0438446978a7a 0xa941ac8ce90cd2 0x98c0cb86970b56) (w 0x1a6e4d187088d2f 0x1a5c43188fb0276 0xd1c131807b00da 0x186c31b4263854a)) (q (w 0x88c0ec81df0d82 0x1c5c13882730452 0x98c76942a58d4e 0x4400a80168c6f) (w 0xfc00446978016 0x5a01fc10f0906 0xc5429e810b006a 0xcac597403584c6))) (q (q (w 0x3692085c31506b6 0x98c18a84b10656 0x369235dc1910a7a 0x1aec00b82cb0342) (w 0x98c18a835b007e 0x6860c8853d0c6e 0xd40d0810b0251 0x14f40c8835b007e)) (q (w 0xfe31b8263062a 0xc5415384891b11 0x644085836c8253 0x68631b82630a7a) (w 0x5a094c2ad0251 0x682153c009001e 0x4a613186370252 0x6864c2819d1049))))) (q (q (q (q (w 0xd629e810f0069 0x5c1b682150595 0x98c18a803f01ba 0x14f40c880350262) (w 0x43e09182a6806b 0x18dc0c8803519aa 0xc5429e803f01ba 0x1944174403584c6)) (q (w 0x1aac18682b50247 0x22444bb88fb054a 0xfc06e810e842b 0x14f413183150c6e) (w 0x85603f8214821f 0x2052153c19d0585 0x12cc2184215842a 0xb0e03b8c4b07d6))) (q (q (w 0xa94313830d0245 0x6cc13986ab1012 0x112c353871704e2 0x8542c982a70586) (w 0xa1c34e87d51302 0xdb434984bb125e 0x1ec036869702ee 0xfc06b8669006a)) (q (w 0x339c13183150696 0x64429e810f101e 0x18dc08540358252 0xd629e803504c6) (w 0xfe4be85df11f5 0xd40d0835f0629 0x2ad425c403584c6 0x42e13d8ce681af)))) (q (q (q (w 0x339a087c09719cd 0x156c32f41238546 0xc4432c84470b8a 0x1a7425c8a6b0faa) (w 0x35c2094c4c30d62 0x6441ab835b151e 0x5dc0cd884482ef 0x35c40378c8482ef)) (q (w 0x68c422835706b6 0x2db40bb881d0322 0x199c57f895a82ef 0xcac57e41a38ce6) (w 0x2e240378254842b 0x8541b6828717d6 0x1e9443581a706ae 0x240a10ac9ad135e))) (q (q (w 0x21ac3038255869a 0x98e03d88e706be 0x21ac13dc34b1205 0x26bc10a87a5057e) (w 0x1ec473867304c6 0xf9a10ac669135a 0x264a131c1130ebe 0x85438442a3961a)) (q (w 0xa961a5886a842b 0x256c081896d0a8a 0xa9e03d88e7042a 0x26b2161c9c91205) (w 0x256c15384c30fa6 0x40c0bb82c3042a 0x1ec473821512b6 0x4f415242a792da)))))) (q (q (q (q (q (w 0x5dc1a68e7f1b82 0x115c03d88e70206 0x8544ad896d054e 0xb2e1af886a8587) (w 0x214c73f82e98a36 0xa9c22b82c31206 0x256c081817712da 0xa9e03d88e7042a)) (q (w 0x256c08181770e7d 0xb0e03d88e7042a 0x240c161813b0595 0x1ccc2fa83808597) (w 0x19ba1c0c3190dee 0xe061c083e785ce 0x114432584bd0871 0x5dc260868487d7))) (q (q (w 0x140a21cc21512b6 0x82421c83810402 0xb2c4d783eb0232 0x256c0818903057e) (w 0x262c03d88e7042a 0x26bc10487af113e 0x240c15f86870596 0x256c03d88e70206)) (q (w 0xc1c6734209842a 0x21c21cc81d0703 0x19b427f85d90d42 0x5dc4c5889f0982) (w 0x239c10a895b0206 0x84520445180f6 0x114436444898772 0x26b403d88e702ee)))) (q (q (q (w 0x84410a895b0986 0x40c48182bf07d6 0x8544ad807b11ce 0xb2c4d782090a4e) (w 0x175424484aa87d7 0x1b240a386b5172e 0x40c0bb83eb0422 0x262c44f821512b6)) (q (w 0x149c03d88e71206 0x84616589af0412 0x180433683b90955 0x68c4cf43eb8a4e) (w 0x40c01381e50956 0x1ec473821512b6 0x68c2ec828c8347 0x28ec52b830307d6))) (q (q (w 0x16b437886f30e76 0xb2c4d782090422 0x262c44f8903057e 0x8544ad810302ee) (w 0xd2c0d1c07b11ce 0xc64172816a8413 0x40c5b783030402 0x1bcc51d86f10dd2)) (q (w 0x3640b542118d92 0x1cdc10882c1056e 0x1bc437481190dbe 0x5ae03d88e70d92) (w 0x11042218d971351 0x8440b5866c8423 0x14ac4d684bd065e 0x8244358c37013a))))) (q (q (q (q (w 0x262c36486ef0f12 0x1ec473895b02ee 0x8540d1834d135e 0x368451d86ea82d7) (w 0x207403481e502de 0x214418c86c7133e 0xd1c6b881fd0cce 0x227c15b834901b2)) (q (w 0x46403d88e71316 0xd2c43587370dbe 0x7c1814069935a 0x40c3778a4f0b5a) (w 0x8041f3831881b3 0x5be0818b710606 0x7f6043807d0871 0x16b43798a3b02dd))) (q (q (w 0x1a406c87e303fa 0xd2c43581370be2 0x227c25e84c3135a 0x46403d88e702ee) (w 0x68c1a689af12b6 0x1a639b816b042a 0x13c22d802105a1 0x29742d685d50956)) (q (w 0x157c3c987890df2 0xcbc4d640d98206 0x227c06c84c300d2 0x256c03d88e702ee) (w 0xc6a034c16b042a 0xc2419789ad0c8a 0xd344d7895b02ee 0x1a1206cc2150346)))) (q (q (q (w 0x844336413782ee 0x262c03480d9026e 0xa92034c21512b6 0xd344d780690a56) (w 0x4d453940698346 0x40c0bb82c301b3 0x4de153807b11ce 0x130c4d680690fa5)) (q (w 0x256a034c21512b6 0x1a60348215026e 0x134c4d686691139 0x176209bc069108a) (w 0x1114181416b8112 0x1a9c33c872d00ee 0x26a45f6899e82df 0x251c09b843b100a))) (q (q (w 0x211447380f112b6 0x14334807b00d2 0x26a42d18ad68347 0x26b4189843b0972) (w 0x211403d88e70346 0x144a3813700d2 0xa8414f8cd68347 0x227c0f9836883fb)) (q (w 0x211407b81371316 0x256c03d88e700d2 0x35c4d441f38cd2 0xc4c4cf81fd0946) (w 0x239c0348845135a 0x19cc09b81f300f6 0x4d40dd89028413 0x1cb46b589028377)))))))) (q (q (q (q (q (q (q (w 0x1cc3bc89af069a 0x211407b831310b6 0x1ce03d88e700d2 0x26bc000852b10d5) (w 0x4d40dd834d02ae 0x5dc039844d0a16 0x8244ad80f70626 0x7cc4d684550ae2)) (q (w 0x239c0348845026e 0x14143c4400180f6 0x4289855f0636 0xc4c09b817708aa) (w 0x256c07b81f3135a 0x239c03488450412 0x31ac122400180f6 0x3402039c6211bb2))) (q (q (w 0x19c1a487951be6 0x251c3388073069a 0x7f452f88051352 0x256c07b8001133e) (w 0xc4c0d181370412 0x1a442281f3135a 0x26ba000c07b11ce 0x5dc3f3868505d2)) (q (w 0x609b800112da 0xdd2033c149184d 0xc4c17f8a530c4e 0x11744d640f781e2) (w 0x211403d88e703e6 0x1a74371413780d2 0x186c36e80db023a 0x339c0bb889f010e)))) (q (q (q (w 0x26b426983130002 0x1ec47380f103e6 0x36e0a18069108a 0xc042af801b0171) (w 0x1b9451d8789023e 0x134c18986f30dde 0x194432780da8037 0x6c0c689af026e)) (q (w 0x467380f7028e 0x227c4c581f3135a 0x211403d88e701e2 0x21ac1af817700d2) (w 0x1a1200dc86b04f6 0x8a419d40b98a36 0xb441a68903027e 0xf0432089af0e76))) (q (q (w 0x12e434286af0d62 0x339c0bb898b113e 0x26b426983130002 0x3b407a801b03e6) (w 0x1a4422807b11ce 0x194c17186868003 0x12e41e083d70fa2 0x26b400084d30626)) (q (w 0x239c034884503e6 0x14a4292898b00f6 0x134c55e801b0a56 0x1a442281f3135a) (w 0x134c342807b11ce 0x1a442281f3135a 0xdcc4d640db82ee 0x5dc034884503e6))))) (q (q (q (q (w 0x4740b4828c81db 0x1cac39286e70e76 0x14ac4d782551ad6 0x6c00080db01da) (w 0x7cc4d6831309a6 0x1ec4738069108a 0x51439f400182ee 0x7c01087e08037)) (q (w 0x15402b895880d3 0x3b615f830281b7 0x339a07ac20504dd 0x20fc67340f7846a) (w 0x47e1f08982823b 0x239209bc36f19cd 0x341c239413f900a 0xed20b4c3d505a2))) (q (q (w 0xee4010804f080a 0x1cfc33c8685172e 0x259c4b286b506d2 0x4920d1c41b111a) (w 0xc7c3428941110a 0x1cfc33c804f0042 0x49635a8b970952 0x49425541bb86d2)) (q (w 0x1ad44028b97127e 0x49418f8944824b 0x7f6010867e824b 0xee40bc87210a2d) (w 0x1ad43428b97020a 0x5e6402893e820b 0x25f2104c41b0ea5 0xa5411b41f383e6)))) (q (q (q (w 0x15c0fc421180f6 0x3aec54280850316 0x1be452b8405086e 0x1a9c35586850202) (w 0x32646734215900a 0x79c1668704846b 0x9564ec8964846f 0x26547288a7f0315)) (q (w 0x9be35a87830d9e 0x169c042814714f1 0xc0c18881e70e06 0x1a9c39682bf1ad6) (w 0x3b608180ec84f7 0x541bc806b0bc1 0xa96225867e851b 0x19b407d810105a1))) (q (q (w 0x416082855d132a 0x1a3a068c0d10c41 0x3b5c2ae4297852e 0x2a12153c89b12d6) (w 0x2ae408442c38882 0xb2e11081d71646 0xb96473854f11b9 0xba60d981b104e9)) (q (w 0x39bc082849115a9 0x1ad43c188df11a6 0x115c358872713be 0x1b242ae8254820b) (w 0x25544ef81050206 0x1ad435886cf0e4e 0x7ea082c10d08ae 0x9641c441fb8d92)))))) (q (q (q (q (q (w 0x234c2e5885485ff 0x398c470887911be 0x2d34323873f0206 0x130c53d83a88637) (w 0xcee26183a8863f 0x239447083a911d9 0xdbe2d2812886d3 0xdd633c84c311d5)) (q (w 0xea608180e311b1 0xed621d8a651299 0x191c46c8a69027d 0xdd61ba8124827f) (w 0xee64d280c31299 0xf5609284c31156 0x1e6a1ebc2e70cc9 0xf9e2b483e185a2))) (q (q (w 0x25b21f5c28119cd 0x172c46e44398d66 0x238443c88d310aa 0xbd2222c8df0887) (w 0x23f448488d3086e 0x92447742f58866 0x62c39f80b70a32 0x191a05bc6b50d9e)) (q (w 0xbd447d42498e12 0x1146081824885eb 0x4b401d80cd022d 0x130c4b840cd8266) (w 0x14c42a08a78822f 0x117633983d08267 0x262239c1030a0d 0x144c23640998136)))) (q (q (q (w 0x29941da89b28913 0x113426185d4876b 0x27a43398b4f0c8e 0x1524265868c8923) (w 0x135a255c433086e 0x7d412b41a5834a 0x1dc2b644b38136 0x109c2168509072e)) (q (w 0x63225cc3e90a72 0x36439f450381fe 0x19e40b5873e81b3 0x3fc07c82d082d7) (w 0xcd4181450582d6 0x142608180d88a0f 0x4ca28dc6470986 0x25c2524133826a))) (q (q (w 0x24142fb890a894b 0x2cda292c9091206 0x3c1427d452793ea 0x14ba294c8f9169a) (w 0x1454316862b0ae6 0x14429984fd0e2a 0x1e0c34e87d500a6 0x1456355879f0d6a)) (q (w 0x33c36b874707c9 0x29fa046c67f011a 0x28d469880fb0802 0x2140c543e5803a) (w 0x1e0c0a580b68803 0x1f8c2a540b78d6a 0x50443f452b8d3a 0x173a0a8c00502a2))))) (q (q (q (q (w 0x422299c2270bda 0xa0c6734539978a 0x150632286648a7b 0x5522a2c2210785) (w 0x1b2445d455b94ee 0x17167678ce68adb 0x29922e7cc7d19cd 0x30f46d344898912)) (q (w 0xffc02b82628bbf 0x15e433240578846 0x26c3c842638af6 0x1454d8cf308e2) (w 0x62409a818687ff 0x374c080857e8847 0x1b3c3bf839d0842 0x15e635a8783172e))) (q (q (w 0x21440284c71649 0x13f40fc81830112 0x2f1a0c1c035009a 0x13c475d819f098e) (w 0x108428f851d0306 0x1ad43c186cf172e 0x108601a804d073a 0x15341ed84050305)) (q (w 0x2c9400f8a8c8307 0x127c263849d031e 0xf740808168893f 0x1e0c2c08183100a) (w 0x1164355879f0d6a 0xf7424f8035009a 0x1b3c01a804d086a 0x1aac3cf85a5138a)))) (q (q (q (w 0x1ad43c184fb0fde 0x31416883b082d3 0x63c5bb84ad010a 0x2a2a062cb970d9e) (w 0x15c3b6876314ae 0x5fc0c081430bb2 0x15e01a804d073a 0x17ba0bfc0890a05)) (q (w 0x14320c1c1470286 0x19b410a418f9756 0xf761e98cbe8763 0x6dc44f8d2d115d) (w 0x50c15244358366 0x6c411b449f809e 0x5b463a42378402 0x204c7668b8082db))) (q (q (w 0x339a263c9d310c2 0x176420044f1841a 0x259c4ba84ab0a0a 0x1e2405b8973111a) (w 0x100635a86cf0d3a 0x9ea27dc307105d 0x3a4c0a1888d003e 0x272457283031d7a)) (q (w 0x1ad436786790e7e 0x140e15f86ab1476 0xd7414f83590711 0x140a282c1ab101e) (w 0x199c22a858508e6 0x165c28b82ba8a07 0x5fc17b82f50036 0x23e447a84370866))))))) (q (q (q (q (q (q (w 0x23f443e890911f6 0x1ad436786670a06 0xd7c05b42bb80f6 0x236446e88df088a) (w 0x201a05bc07b11a6 0x231421e85b717e6 0x2da17ac07b11b2 0x50c13d42bb8576)) (q (w 0x5fc239873f1b3e 0x23ec44886b50d9e 0x20a217bc5851306 0x140e451884f0222) (w 0x6c4141827b03d5 0x50c673830303ae 0x28ec03b80810112 0x1aac33c873f0aaa))) (q (q (w 0x242a0f5c585057e 0xb4441884ab0a0a 0xc0c18082c10626 0x202414f828303ae) (w 0x214040808919ce 0x15543c48a3b00ee 0x23f434e86ab0cf2 0x11cc0f5890910fa)) (q (w 0x8a41f0408985ee 0x230446886310aca 0x2aec15f88851432 0x1c0c0f3835f0d56) (w 0x315c188801f0b4e 0x1a1c181804f0286 0x28ec23986790e7e 0x23d444282bf0d56)))) (q (q (q (w 0x11542c28089129a 0x79e26180d88113 0x35ac0a182370605 0x199c04441eb857e) (w 0x1a8c24680cc8113 0x2f740d58755169e 0x23bc40384e306ba 0x183426b843d0a26)) (q (w 0x22ec5348d8114ca 0xaec2c286730c8e 0x1e2421b87d500c6 0x23b446c88df0d3a) (w 0x23ba066c08900f6 0x12ac42a822986be 0x1b3c066816b16ba 0x23b434e86b50f12))) (q (q (w 0x234c47088d911be 0xbd403d808910f2 0x226044807b11be 0x1152066c4fb19cd) (w 0x130c0d140898112 0x29d4323873f04aa 0x19e439f80771d7a 0x8ba0b5c4730112)) (q (w 0x8ba11bc089075e 0xafc22e822f8a62 0x19e403b8cf302de 0x278c211427b800a) (w 0x22403d827a8577 0x230213dc47302d6 0x23ec4be82f5857e 0x22433c807719e6))))) (q (q (q (q (w 0x9ec673847302d6 0x8bc17a83d085ef 0x19e403b8cf30002 0x5ac11b808900f6) (w 0xbdc13d8ce708e6 0x41446e416b8cce 0x1e4403410580f6 0xf040968a850356)) (q (w 0x190c31d86590612 0x129c23480df0932 0xfa41cb83ab02aa 0xecc216842f10f6) (w 0x21e447088d700ee 0x37e002807b00c6 0x374096832b0d7d 0x1403d83b310f6))) (q (q (w 0x7a439140dd834e 0x44443a412d9436 0x3740968ce7012e 0x51c42a85a70e06) (w 0x101406f818b1bfa 0x122453288e70a26 0x5f408288df14d2 0x1614074810101f6)) (q (w 0x1f543c488790832 0x2e5c36788d30d3a 0x191c35387170d6a 0x23b404480630ce6) (w 0x5ea06ec16b00f6 0x19cc32380dd14d2 0x199c03d816b0112 0x79c46f408988aa)))) (q (q (q (w 0x23b4323873f1cde 0x37e53d822881bb 0x1ec46e88d30886 0x4b60f38908820b) (w 0x3a1c4ac82d118fd 0x5ae35884250456 0xfbc24484c30575 0x330c088886282f7)) (q (w 0x7a6594894c82fb 0xfa114c1111699 0xa1c0c08a1b02ee 0x35ac184836d1346) (w 0x1aac51d81030322 0xd402686a70e2e 0x149403d808900da 0xd7c37e8688807f))) (q (q (w 0x1b435386d1057e 0x4cc4c4423780f6 0x23ec2ea8e89089a 0x40c01f823708ba) (w 0xd402686b5172e 0xfe03d808900da 0x14c40cf84571679 0x1e8a099c103072e)) (q (w 0xc242d0836d0ad6 0x40c0768d6b03ae 0x117420d42378ae2 0x4cc11b827b91f2) (w 0x1aac51d81030322 0x2240368035009a 0xfe673803f00f6 0xb9c54d85590b11)))))) (q (q (q (q (q (w 0x77c0ec844d08b6 0x2aec07686350c62 0xafc35586871476 0x14c459841338206) (w 0x4cc11bc06d08ba 0x15840368035009a 0x339c044807b0cba 0x6c4287403f807e)) (q (w 0x1aac51d813381da 0x2240368035009a 0x1b4081827b00f6 0x22401a804d00f6) (w 0xfe3338ce7007e 0xa7c14a8ed3165d 0xa560c8836d0532 0xafc34382bb8612))) (q (q (w 0x13403d806d0206 0xfc04482f7806a 0x39412d828086bb 0x290c252829f012e) (w 0x3a240ce84b31012 0x23cc47d82370522 0x2240c8807b06ba 0x199c00284ef007e)) (q (w 0x9ec15d8d6a846f 0x1b408186ab1476 0x22401a804d00f6 0x2cbc14f838884b7) (w 0x6441ad8357101e 0x8dc12d803e84f7 0x83c1b38388846f 0xa54197832d0652)))) (q (q (q (w 0xfe01f8089046e 0x9c450d85650ab1 0x1a9c38b86ab1576 0x96e1358336846f) (w 0x8dc2b282e70c61 0x17643cd825b1436 0xc7407681df03b2 0x28ec55d87170da2)) (q (w 0x1a9c34381810286 0x161415f84850d56 0x13403d806d0206 0x2d8401f8089006a) (w 0xbdc5b04237807e 0x20da01fc03f0112 0x339a12dc85d04f6 0x2baa01fc237007e))) (q (q (w 0x176411182cd0f36 0x1bf41f883370286 0x1aac55d82bf1346 0x77c0d886a70da2) (w 0xc24076829519ce 0x40c35586871476 0x1b415f8035009a 0x8de2c2808900f6)) (q (w 0x39c46e784b110fd 0x2e8c59f426b800a 0x24241e884911216 0x16e416e8b970cce) (w 0x202413588f30562 0xd435a8191033a 0x23ec744807b00da 0xaee044803f046e))))) (q (q (q (q (w 0x123407280710999 0x142c0aa887f090e 0xaec656812102ea 0x9ac47a8e65026a) (w 0x23cc081819105ba 0x16e4148827b19ce 0xfc0ce88090562 0x23ec74486b50d9e)) (q (w 0x1b401a804d046e 0xf4201fc07b0112 0x106c47c40718cce 0x1ec0368103007e) (w 0xd411b8071009a 0x5cc056403f8112 0x5dc4be40718076 0xa2c0ef86b88113))) (q (q (w 0x9c4391886503fe 0x1c5c0c0813b028e 0x2b611586a70da2 0x33e418e89670871) (w 0x40c0c0814b14da 0x1b41af8035009a 0x9fc12a40e580f6 0xfc22a41218296)) (q (w 0x14ec05685aa807f 0x77c0b583d30a1a 0x6040a381430e46 0x2b63538717026a) (w 0xc0a072c0e51699 0x1b443558a3b0f6e 0x2e24632416b8d4e 0x5d61ad817386ae)))) (q (q (q (w 0x3a24148819d1012 0x360c69688ee82ef 0x7fe64988e711d2 0x7fa000c00112f9) (w 0xf2c21441ff85ea 0xb5c29b807700ea 0xd7c42a815d1bfa 0x174c4e383d3100e)) (q (w 0x1b3c1158c9311d2 0x109435387170d6a 0xfc0ff81630d62 0x21a203ac00500f6) (w 0x381409d81e106be 0x8ac03a82bf156e 0x1a9c38b86ab1476 0x1d603d803f03fe))) (q (q (w 0x144c1b98bfd1525 0x6ac42a815d105e 0x271c1e9880706be 0x324c46f88e90ba6) (w 0x1c5c35a86cf0456 0x7fc35884250d4e 0x1d4002807b007e 0x6a440d415d8002)) (q (w 0x33ec0f08869138e 0xafc55b8e050276 0x4115807502ba 0x1a9c38b86ab1476) (w 0x17fa03ac03f00f6 0x57603d8ce31bfa 0x381461d81e118a9 0x1d40ae82bf156e))))))))) (q (q (q (q (q (q (q (q (w 0x28ec35a86cf0456 0x7fc35387170d56 0x1d603d803f0002 0xd4026813300d9) (w 0x39bc582413380f6 0x2b3c702415d80f6 0x57415f8ab708d6 0x1c5c368813300ea)) (q (w 0x1ec35586a71476 0x1d6000822b007e 0x11c443d8b590759 0x7fe00285110736) (w 0x1cfc04a80711b01 0x6a40ff8135055e 0x337c02f407180f6 0xd8c1e9828700e2))) (q (q (w 0x23bc2f28db30ba2 0x109403a87091176 0x271c40388e50d62 0x339c000822b11d2) (w 0x1ec01f86a70e2e 0x1c63e988ec80bf 0x17c34982378676 0x239447088df11d2)) (q (w 0x1d403d87090c8e 0x269a02fc03f19ce 0x266a135c9870d66 0xa2c181861104c6) (w 0x9ac77b81e1051e 0xc6213fc147086a 0x30fc39a82af898a 0x181453981e701ea)))) (q (q (q (w 0x9fc451897f0256 0x1f8c000822b00f6 0x1c5c3558a3b0d3a 0x4d408186a70da2) (w 0x16b404386c90286 0x4ae67386b50d9e 0x9fe147828b0c21 0x3bdc0f0830318b2)) (q (w 0x4ac1af886910ca 0x16b45ae8147010e 0x402f81030d92 0x339c03a87090c8e) (w 0x1aac51d86b50d9e 0x17e01f86a70e2e 0x1c4c18e826b1341 0x604582412b8456))) (q (q (w 0x4ae03d806d0256 0x8ac0c087130159 0x1b4081812b160a 0x1ec384864700be) (w 0x339c03a8001007e 0x339c0ae800080bf 0x1b2412440ad80be 0x3814043827e8257)) (q (w 0x3bdc0f0871312ce 0x27840a5814714da 0x1c5c3558a3b0456 0x1ad4367812b0d4e) (w 0x1d4000803f015a 0x2c1203ac05f19ce 0x339c02f807501ca 0x1134740405f8002))))) (q (q (q (q (w 0xcd41e98635198a 0x239464982d316aa 0xbb434a4075826a 0x1f4c06e8a69030a) (w 0x51c03a87090c8e 0x238402f820d0002 0x1a743f188e910f2 0x1aac55d86b50d9e)) (q (w 0x23bc01f86b1084a 0x2a1c51f407580f6 0xf4c45d80ad8862 0x324c1698b550442) (w 0x23a4472805f0002 0xfc358842500f6 0x1cdc18b40e580ee 0x297c5118695040a))) (q (q (w 0x1f4c4768a691dc2 0x39438486471676 0x23bc2f280750316 0x239402f820d0002) (w 0x1f8c3de88e911c2 0x1ec35a86cf0d3a 0x4ec2ff4075807e 0x16a429c415d80f6)) (q (w 0x220405e82b90c9a 0xfc472877d0442 0x1dc03d887911c2 0x1cfc35a86cf0316) (w 0x1c2411b86468493 0x1d4349815d0492 0x239402f820d0002 0x1ec47488e1007e)))) (q (q (q (w 0x29ec0728ac280eb 0x1a6402f820d11de 0xd7c03d807511ba 0x1d603d8075088a) (w 0x269c2f285410f39 0x39634e87e3007e 0x18d4318847d08bd 0x1db4072856302bb)) (q (w 0x2aec08180ff0bb2 0xafc0a1814b0d56 0x89c59140e5886a 0x158c31884150bd2) (w 0xc0c00f82cd03d6 0x10d407286791ad6 0x1aac55d8a3b04d2 0x39615f8143028e))) (q (q (w 0x14cc31885b11b1d 0x228c4da89b90ac6 0x28ec15f80e51342 0x1ac421286ab1576) (w 0x3960a18147007e 0x7ae01f87d31349 0xf4c28685130cbd 0x109434e87e30ba2)) (q (w 0x3a7211bc5e50d62 0x8dc19a82270b62 0x50c0a386ab1476 0x1f4c12e4237826a) (w 0x29cc0008435046e 0x8de09a820d0206 0x7ac11b87d30aa5 0x191c08181e714e6)))))) (q (q (q (q (q (w 0x83400080e50e12 0x39609a807500be 0x1a743f186010a69 0x2a3475e41eb92ce) (w 0x19e403e8021098e 0x7ac2ec80ff03ca 0x29b467c888d088e 0x8340a580e513c2)) (q (w 0x1e7c35a86cf00be 0x39601f80750d56 0x1e720f5c69b0c8d 0x14641c387090c8a) (w 0x8de4b589a71342 0x44e08986d91a6d 0x394124c6c903d5 0x39603a86b50d9e))) (q (q (w 0x9ae01f835f154d 0x101c30785b10a5d 0x174c2e6843b044e 0x144442783b707a6) (w 0x15ec23e8989067a 0x158c31a8631089a 0x2aec3cf8a3b057e 0x89e35884250d56)) (q (w 0xa2e0a580c3093d 0x1c4415cc35f10e1 0xe8c1818591033e 0x1aac3cf8a3b03ca) (w 0xb5e1af884e8577 0x16b40f382bb0515 0x89c38486470206 0x50c0a386b50d9e)))) (q (q (q (w 0x4d409d82d702c6 0x89e1af8c5882c7 0x58e134826b02c6 0x58c135c35f1699) (w 0x69c4078d9882c7 0xa2e434835706b6 0x226c4b588430b96 0x58c12442bb930e)) (q (w 0x1d435a86cf01ca 0x1d602f820d0002 0x2842072c40307c5 0x83c41541638516) (w 0xa54197832d0652 0x47c13d8870841f 0xa541848a5f041e 0x66c0cb8035009a))) (q (q (w 0x211c1ad81d0823f 0x66c08f82950b56 0x1d4106819702c6 0x1c3202fc03f00be) (w 0x4d4341818f07de 0xdc438640759342 0x23943e989a50a36 0x1d208fc03f00f6)) (q (w 0x268409a811f06be 0x25ec01f89e1154e 0x1fc203ac05f007e 0x347c35386d1057e) (w 0x17c01f86830422 0x58e3f88d1e823f 0x39bc0c783ef1175 0xfc03d8683023e))))) (q (q (q (q (w 0xf5208fc13500be 0x191c08181e707fe 0x74601f87d30e12 0x15a426784cb0a5d) (w 0x10042ec879b0d2a 0x259c44686ab0f3e 0x9262d284410296 0x79433c80211519)) (q (w 0x86355879f01fe 0x1764124866d0d29 0x259c75e84410042 0x7445368cf9111a) (w 0x1d40a581350b92 0x1ec02f811f0fa6 0x191c24488ba8493 0x92473788ed0e12))) (q (q (w 0x47c3e9869d0f12 0x13fa08fc05f00f6 0x384425184810882 0x574546857505f2) (w 0x17643ac876d074a 0x169421d89c50c16 0x52c09d80ff0572 0x1a743ea8143028e)) (q (w 0xafc3558abb0f3e 0x33cc70782828493 0x19e4181807703ae 0xafc3558a3b0492) (w 0x2be40aa83b7044e 0x2a4403a86470cd2 0x1a0c08f8b69026a 0xc62113c05f007e)))) (q (q (q (w 0x186c1c5872f05be 0x7c10084c50506 0x36403b81d70362 0x16b40768b7103ce) (w 0x1b3c15f82270206 0x17fc3558a3b0d6a 0x9ac08f813b00f6 0x29a41b4401f823e)) (q (w 0xcec75e40ed91d2 0x3b40e88a6d12ce 0x7c38487d30c8e 0xfc03d811f0d26) (w 0x1d40a5813500be 0x237c15f8162803f 0x844341835f00f6 0x1a9c368813b10c6))) (q (q (w 0x47e03b855081db 0x191c08185ad0186 0x1ad436780ed0e12 0x7c46f889104aa) (w 0x52c02f803f00f6 0x33cc46c401f80ea 0x1dc4d188e90876 0x1ec35a86cf0316)) (q (w 0x23b203ac01f00be 0x191c08183a90912 0x1a7439f87890e12 0x7c03d80750fa6) (w 0x40c0f5407580be 0x1ec03a88df0e7e 0x112c0464075803e 0x2dc2d284190a2a))))))) (q (q (q (q (q (q (w 0x74323866911da 0x265443c88e111ca 0x62c4d188df11ba 0xfc39f86b50d9e) (w 0x23603d85c904d2 0x23407d842b04dd 0x21e446f88e911ba 0x744d188e511c2)) (q (w 0x1ad439f86cf0316 0x17c2e4803f00f6 0x1cfa046c075003e 0x7c04680b788a2) (w 0x23b418f8ac28187 0x239447088e911ba 0x1d401f807b0186 0x237a03ac08d0fa6))) (q (q (w 0x23439f807508a2 0xc0a00fc01f00f6 0x270203ac5551af2 0x88c1028c2f061a) (w 0x78438989931852 0x1e6c3b6815d0aca 0x61417485d90cd2 0x2aec2e481470286)) (q (w 0x3fc27786a70e2e 0x197403a81030c8e 0x28ec15f805f0d06 0xfc00f8ce70d56) (w 0xa8a046c9a300f6 0x61473d83090356 0x7341818c291026 0x52c4f08a6d159e)))) (q (q (q (w 0x1aac51d8ce700f6 0x2344d182bf007e 0x9fc504408d803e 0x25044a480c3866a) (w 0x21c6798075128a 0x114433c855500ee 0x1c5c3558a3b028e 0x1ad4367812b0d4e)) (q (w 0x1ec3848e6281db 0x21c06141638296 0x259c0b186790606 0x51c4f08a6d159e) (w 0x1aac51d807b0296 0x30e01f86a70e2e 0x4aa0b1c1b707cd 0x1ec04680ed0186))) (q (q (w 0x1ad43678ce700be 0x22d2046c03f003e 0xb42061ce6f0cba 0x111c2a48c27019e) (w 0xf94323855b08ee 0x280c32e88dd132a 0x236403b80870106 0x30c105873f0316)) (q (w 0x1a0c35a86cf0f06 0x235c01f8ce70b92 0x1ec474887911c2 0xfbc0ff88c68187) (w 0x23641d48554819f 0x21543848647019e 0x33e09a813b1cde 0x1ad41f786cf0f1d))))) (q (q (q (q (w 0x38e03d80e311b2 0x7c46f80c30e11 0x3b603d808d00be 0x3b432380df0635) (w 0x30c06780e311ba 0x7c673808d11be 0x33c39f807b00be 0x1ec04688df0186)) (q (w 0x7e00f8ce700be 0xa6414f848f0629 0x40c03d806d02d6 0xafc0ce8035009a) (w 0x4ca046c07b00da 0x234061cce7064a 0x33e21d825a811b 0x33c2a988051291))) (q (q (w 0x1b4026810318aa 0x1ec01a819b032e 0x25c2388016819f 0x146798a9b0136) (w 0x1f4c09a80cf002f 0xe74062816a819f 0x22ac497894d053e 0x1b401a804d0206)) (q (w 0x343206fc6b500f6 0x1342d2812906be 0x252403d803500da 0x864345888510ba) (w 0x65c62a80df0986 0x13408186b5172e 0x33cc03d806d006a 0x40c0678a7900ee)))) (q (q (q (w 0x1ec0368035009a 0x7c04687d309de 0x3152067c05f007e 0x141c38940df807e) (w 0x11c40df40ed83c2 0x146798a9b012a 0x3b440d80df0cba 0x13408181350302)) (q (w 0x17c046819d00da 0x33c3558a3b19ce 0xfc03d801f006a 0x3bc42d2831881bf) (w 0x18140b187350b1a 0xc0c18080fd056a 0x1944a288851af2 0x1aac3cf8a3b00f6))) (q (q (w 0x21c35a86cf1cca 0x1960818a790106 0x37c53c807719e6 0x66c04680cf19ce) (w 0x40c01f805f0b92 0x7c0368035009a 0x1f64626408d80f6 0xc240b584e7053e)) (q (w 0xafc0998d6b19ce 0x13408181910d06 0x1aac51d897f00da 0x2e92067c07b006a) (w 0xd40268057073a 0x15c00b893e80af 0x224427785c9026a 0x205414f816a802f)))))) (q (q (q (q (q (w 0x40c1ce843f018a 0x1dc2a886b51122 0x1f4c4c1801714f2 0x13bc036804d0206) (w 0xd4355879f12f6 0x604076401780f6 0x15e01a804d0206 0x36b40b18bfb1601)) (q (w 0x29e403b80870106 0x185461d82bd00ae 0x1e7c067801719ce 0x25ec4bf86ab1476) (w 0xfc02f85c9011a 0x1b401a804d0206 0x48200bc07b003e 0x339c4d1816b053e))) (q (q (w 0x13408182bf0266 0x1aac51d801700da 0x23603d801f006a 0x3b4154827b19cd) (w 0x6040a58b4d13c2 0x5c036804d0206 0x7c01a86ab1476 0xaea062c03f00f6)) (q (w 0x13a414040cf8336 0xd41b7804c81bf 0xd64412859301db 0xa7c1c58801125e) (w 0x6743e980cf01be 0x1340818a7900ee 0x33e03d806d006a 0x1f4428b85af0b0d)))) (q (q (q (w 0x155c30285970a32 0x12a41cb8459089e 0x1f4c4d284c30d16 0x261c44d89a112d6) (w 0x1e0c5cb869d0faa 0x20c04380770d6a 0xd4026810314f2 0xce2090c07b00da)) (q (w 0x58c32a8ef10aee 0x4a60f0830101fa 0x19404380830242 0x31453c80cf19ce) (w 0x1aac51d879f011a 0x40c01f805f0b92 0x1ec0368035009a 0x19600f819b002e))) (q (q (w 0x37c14f80a51029 0x3bc430840a580ee 0xc044b081630446 0x21c041827f057a) (w 0x29467386151876 0x23453c8a3b0f3e 0x25ec4bf82550d56 0x172400b806512ee)) (q (w 0x134081803f00be 0x1ec00f806d006a 0xe2419585d6802f 0x64414a8b1306be) (w 0x444421401f853e 0x1db40ae8563154e 0x3fc07885030bb2 0xafc01f860d0206))))) (q (q (q (q (w 0x17e0a1814b0276 0x17c0b78ad90605 0xa843558a3b1576 0x5c000805f857e) (w 0x1dc2c5828080cb 0x19412586cf0316 0x19600b82a1057e 0xcd459180e512b1)) (q (w 0x3ac3b0876d02ba 0x52c3558abb01e6 0x2562046c143028e 0x72411080371c2e) (w 0x19e403b82810506 0x20b420c8005011a 0x39bc42a8111105e 0x21e447282a10276))) (q (q (w 0xde01f807b1926 0x62c03b86ad1099 0x19435a86cf006e 0x5c150800100f6) (w 0x191c3e98374806f 0xfc01b84510e12 0x2361148e7a80cb 0x1dc14086cb0489)) (q (w 0x114415080650cf2 0x37201bc017006e 0x1c2408887d31b02 0x19603d813b10aa) (w 0xfc03d82a100e5 0xdc403843d11b2 0x354a01bc01700f6 0x1b3c0c580770b16)))) (q (q (q (w 0x17e15f805f0496 0x1ce6028caf0d7d 0x354a052cab91645 0x37f403b8c190596) (w 0x1ad4367807310aa 0xfc03d805f11ca 0x1364438405f8542 0x300c36588270dc2)) (q (w 0x75c1808309180a 0x19e451d80771832 0x1ab2039c2a10d56 0x11440394097812e) (w 0x13aa062c0b70276 0x6ac5c48b130d96 0x1c240c58d8100ee 0xa8403d86b50d9e))) (q (q (w 0x17c06280650e7e 0xde0008017006e 0x191c0f387d31045 0x19e46c5807f0e12) (w 0xbd435a86cf08a2 0x1cbc157405f99ce 0x81432380d903ce 0x1c2415a83010c36)) (q (w 0x1d46bc88851dee 0x28ec03d89451d26 0x367c35387170d56 0x19e404386b50d9e) (w 0x19601f82f508a2 0x19430f85e31611 0xac417a822b08a2 0x1b3c17a805f0256)))))))) (q (q (q (q (q (w 0x2cd202fcce70d6a 0x1ec3918cf117ea 0x1344083406599ce 0x23bc2aa868d0762) (w 0x21543b0835f07c6 0x52c0a381430bb2 0x1e2443c88e10276 0x239459184030d3a)) (q (w 0x31601f807b0456 0x78c0628bdb00b9 0x178c3cf871700ca 0x2c8c35586a712b2) (w 0x2394673822b1926 0x19603d803f00be 0xb8c33785230cf9 0x4040c1861b1182))) (q (q (w 0x294433c87230512 0x23946738807166a 0x1a743f1887911c2 0x2302062c6a70e2e) (w 0x1c7c14981c1058e 0x186c16681db0e32 0x6140808a510e46 0x50c0a3887911ca)) (q (w 0x1a9c38b87090c8e 0x372067c07b007e 0x31405180cf0fa6 0x1c24323835f11de) (w 0x183403d813b10aa 0x19402f8ce7007e 0x401b8ce7160a 0x399c13e4037802e)))) (q (q (q (w 0x1d0c19b82210502 0x23415f82a1047e 0x5c03d81030c8e 0x1b440a58135006e) (w 0x17e01f86830d4e 0x28ec33c8d050605 0x301457b40658d56 0x1ee411083091b72)) (q (w 0xa8401f807b066e 0x17c5d982bf0da2 0xa8401b82bf00ca 0xf5202fc6a7002e) (w 0x19e432380770d5a 0x17c22887d30e12 0xfc00b82a100f6 0x5ec1ff405f8296))) (q (q (w 0x28e02f89a2811b 0x18842138cff1bb1 0x28c05b40c58c3e 0xc24602405f80be) (w 0x23b441680d70147 0x4d415087430cd2 0x2154088882f155a 0x2362067c07b0276)) (q (w 0x360410a818707de 0xfc47280cf0c8e 0x2ab409a887911c2 0x4ec42a8111105e) (w 0x4fa067c07b1cde 0x1f4c5618d81011a 0x215408880cf0e12 0x1ec09a813b1cde))))) (q (q (q (w 0x17c00b8037007e 0x2ecc25588ee811b 0x88438a80bd05a2 0x1dc00e80850502) (w 0x1ad43c486cf0316 0x21643c88e10d3a 0x23bc2898d4b0785 0x303451680910442)) (q (w 0x19a403d83ef0282 0x2364042873e819f 0x1ec33488ed019e 0x126c58840858542) (w 0x2bdc2a28db8819f 0x28c4556882f0222 0xa8447785191a96 0x1ec06788ed007e))) (q (q (w 0x5c04288dd1782 0x1a0c046805f006e 0x36a2042c03f00f6 0x4bc46c81710056) (w 0x2bdc1b282f1087a 0x300c40381110542 0x19c206bc07b0d46 0x360206ec07b0372)) (w 0x1cfc03d80e901ae 0x5c031808501ba 0xfc02f80370422 0x42c08d00f6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917034),(1,1805962143481282566),(2,14698537099),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,16107651131),(13,50029926727699),(15,1139506924536078369),(16,4464621029224144437255),(17,113812943519879),(23,1035927981531652239),(26,1761313),(27,1053944573896122400),(31,1892538),(33,131956093378672),(34,7822338328240803946633),(35,14362230870),(36,128103306305670),(38,14362001441),(43,93695551315155562946371611),(44,12618090910408166268950),(45,71636492556932600411832456),(46,579412160151568597247408209946),(47,6862976978685016858656),(49,119309226369078),(50,6494042074120477474838),(51,2150183033501095941553142800908315),(52,517972787932028935),(53,94018043199622),(54,12214255649),(55,132502493855897),(56,100063612125238),(57,4888640126639945755698180003168278),(58,6288116491816483679071804720414742),(61,183),(66,6862976988583171678240),(68,15704342561),(70,6862976978685016670235),(71,1116995523670302840),(72,8670960626971927199878),(73,1085463728604979335),(75,8892262988718240293009),(76,8855369496720516964464),(78,106390084357094681826557981),(81,132501688426553),(82,72844274403668141605183530),(85,673512227711312025688995889160),(86,69520872489714885332385934),(87,76171514199766512648683714),(88,9297978718315480530976),(91,62675854032922),(92,436899197539844125),(97,95665229619233),(98,596756619808024995187693846703),(99,534854176828936409132123234440),(102,9187298283557755404312),(103,16711868470),(104,108207752978878190496604263),(105,1080984319642722416),(108,8080110801832988901398),(109,58830448975883),(112,8855491060922825105507),(113,581898014015454865616338632727),(118,309521583996816496007298957345),(119,264949393471234821048244518918),(122,1360118426701742121),(123,102815948431406),(126,11437373171306787553299),(130,8043618139000208277536),(131,212942008510136900825406062598),(132,517972787999858726),(133,792727004046802990),(134,14362787926),(135,113809185431598),(136,132502896484505),(137,279803767026875183949909409798),(138,98968060395688),(139,4464548965035184414749),(142,132506654679086),(143,1058466315398397967),(145,132503030603822),(146,8486430063813982421014),(147,963883580156223566),(148,32704555905971098717590084219616792175035258322950),(150,614084455036798209713737302038),(155,1058448727105191982),(166,1135043460169924701),(168,581898015085784929234203156538),(170,116561924391106),(174,916177787546131378791088799762),(176,114855996346436178429239404),(177,4206335084793312657414),(178,119859249913883),(179,114852565094406978030247963),(180,313079884453174133637580851463769301458970),(181,6494042076319836422166),(182,871582331249792817666055667744),(183,579412159893152001696259637270),(185,6862963500877792550970),(186,837755852622536762),(187,102261091418145),(188,7600522481912418852886),(190,74962292934933254157033500),(191,1288072927828508679),(196,157232310468630),(197,157232310468622),(198,157232310435854),(199,76171182131347190535766170),(204,9150517408498885935224),(207,47834259308566),(208,138548129792033),(209,8043298378478862467094),(210,34348054017427171135392283601465469089373557030966),(215,986382336437338246),(220,16980582641),(221,7600495455916540559382),(222,873796743799586950),(223,124804368777350),(225,14905419600110310195234),(226,873791246241448070),(227,76171182131329593450250374),(230,508963386433069073),(233,569518311391452453468308365334),(234,810744151738220686),(243,8080218893171848118294),(244,9150512885652033036366),(248,74961887160650264221007992),(249,16712024170),(251,1035927981531660455),(252,463918595677175822),(253,57494912166266088324436146942078353434),(254,193140106259071069617402273802),(257,7302553858654636807934968194465862),(260,846820508149536170096974290966),(261,43433863675930),(262,15704907872),(263,136900941979672),(264,129208052736173),(265,13577600841912312234087),(267,128104850071694),(268,103367622153040725921095702),(269,132503701938336),(279,69823103854494864977952790),(280,17531121683048928624328710),(281,14905446625006609326090),(282,1058470170803527726),(283,5111761500860356305956724416454742),(289,86446829827249105673650198),(291,1053937981860438154),(294,8892262988718240292879),(296,1304750141783338864900972575304476807391461403),(298,119859250462747),(299,8633913992245169733770),(302,1135043459901522009),(304,8486434621845811880075),(305,25502392421),(306,16174653585),(307,138554573168781),(315,156547669236556464984392350905939741900829),(316,20605366676720917908702815054700265506),(317,96217804775457),(326,1058470170333364358),(328,837753100084658209),(330,12349464609),(331,8892366574258851537069),(337,6789122451694034477070),(338,2292152469156010857751703952900102),(339,4665494005707380626330798604795936),(353,19109944599310705830059149447470858246),(354,11289668611578937106450),(356,11289920815357093109778),(358,1823976541990764550),(359,102816485367922),(360,1841990940500246534),(361,4612203994514123972650),(362,102816350888050),(364,66196621656182437952249999),(365,819754100241612915),(370,579421831557904821954267439158),(372,166029410197518),(373,1121515617918664857),(374,123623216985037856403734538),(375,6641602571443522117665),(377,130306021105862),(378,517972784979566639),(383,810744701695385768),(386,1974445),(387,136900942962833),(389,47834259308599),(394,10470162465),(398,247723820377620494),(400,792726452680319022),(401,76171476923427309207920729),(402,311),(408,6678473543791827665040),(412,30225322453890247807942662),(413,2515318406800869481699318296141856),(432,98967926202503),(437,71032878246906568029356166),(447,1612416773058781282),(448,136899466502190),(449,103367400765086945106993167),(450,1035948325181448397),(452,810744701695393960),(453,98967926202510),(454,102816149790888),(456,8043622688235273388188),(457,8043591158639566749851),(458,98967590625448),(461,986399382491603098),(464,842266599142613106),(466,12027664488512367419398),(467,12027736546106405347334),(468,66196289520228909550592023),(472,67792960517181004277531823269826805792),(474,871584749913088770774127009824),(476,41210733333608800110643659473445715990),(483,343),(487,594277110627219172277757411350),(488,1117010367815032890),(490,5030607096387571544766227908132886),(491,1711436585125748789),(494,1504313881274138671),(495,50029926785038),(501,96768432914478),(505,1058459725174530187),(507,71032730812578761746538634),(508,1053955576194228362),(509,579425459663930110096941596806),(510,72846451475293346767110286),(517,7140032177226189398194071995605024),(518,120410617782426),(519,5111763977948954719381432126767249),(520,111611974221965),(521,9150512885651294593079),(523,1121498023853416620),(525,517963990832963606),(527,247603725516224686323537100806),(528,20771641860747227036026254001931821082),(530,3416427),(548,1085496715363344544),(552,7650861079),(553,75264635254997320633229446),(554,1892466),(559,12470404365078758055954),(560,12766061198457352970266),(561,8782565635006407006921444038983686),(563,120410819158130),(566,129207382008015),(568,120410684416114),(570,579422134970316159343226077299),(577,101716369547399),(580,871580820129416288927610495008),(581,113262784274447),(585,16443482227),(587,13892640843),(592,1085466478256726191),(593,544997684231733304),(596,1540279456911474710),(597,1010265462141227400649450840096),(598,1540278906820018198),(599,102816082624673),(602,1597494),(603,129205167054990),(604,542280306682033837496255045664),(612,1540297598853333017),(618,297135835857889432578000748568),(621,1499250),(622,3481903),(623,1085481321865011342),(624,13208413748962376736809),(626,16174686254),(629,819754099772031030),(630,1117010915289251929),(632,15704260654),(633,53332421566489),(635,1558296054712647754),(636,12765664863547799822362),(638,1558295504352788506),(639,1747451636638908488),(640,134704470073458),(644,8080110801832989089824),(659,579425459663894030720105799722),(660,12766128785990827458618),(661,68727262158939),(662,139104664068210),(665,13356005718149585920045),(666,114856808354507320143347802),(670,96768164479022),(671,963141228878316783730038145047),(672,1711436585998639212),(673,1040445325591035990),(675,3813581253694423748267124231403134580783398918),(676,1837523629186318408),(677,1711436585662947419),(679,4612203991214515216463),(681,1117024663345430617),(682,43433863675926),(685,7933054828629255012494),(686,2332729673507765141262236760932374),(687,1585320401323098144),(690,194620672491619),(691,194621209362531),(694,86447051467442951211450394),(695,810742502202245153),(697,113652235457531251960594505),(700,299616249924855636294883729442),(702,13872496541113814548536),(705,5755947167478973341787),(711,1099002567986659442),(713,1080943082923106337),(716,1472695771055865862),(719,72846525437937515333279914),(723,1769933346462318598),(725,131951865233441),(726,1288077325875019790),(729,13282160193960348811304),(730,891425031574052344718489354278),(733,1824007879146037254),(737,1117024664621465800),(738,118211392626734),(739,752164366870962246),(743,132506990026798),(746,1540279456911474743),(747,10470228001),(748,1842004685469474822),(751,76171477306278366437564558),(755,247603725626923168463912583183),(760,1841990941238583302),(761,100065759608855),(763,563016481593237611),(764,76473450488742895968469198),(765,511805451490984386646572047264783700131874),(766,1085496717980688557),(769,208923651973228),(770,1823983689890152463),(772,15906717917),(773,1751930493898776586),(778,69519949675059811975553046),(779,9298276037809067155484),(780,136901411921943),(781,1751932692922064902),(785,7158178972145177116786),(786,950359589014364275),(788,14020088509201847705651),(793,15235440754),(796,8338914725095779025010),(798,157240564908046),(799,623994324019964650324212531314),(803,1753174),(804,34456525915544701768908806),(811,1288072926284955665),(812,1693419988130267224),(813,1693419988130267192),(814,8670987648569691291822),(815,208915598770268),(816,4612231017211466883101),(817,47832447057946),(818,208915598835820),(821,123623216840922668328001550),(824,1117019165787865203),(828,2147663886),(831,193132550029904561722414415878),(833,15436898419),(834,53332488683552),(837,48384350666807),(846,413),(849,101716369547318),(850,931039717331005828323848421448),(851,432),(852,131955220553745),(853,420),(855,563003285641101341),(856,416),(858,428),(859,424),(864,14315123789751604543522),(865,12550733878),(866,132503232192566),(868,1288077325875019802),(871,3514655),(873,990912328639144083),(874,1135039063265132714),(877,3514641),(886,7464550726651088202417856934846512),(892,3547423),(893,8855473062466160091183),(895,157239759601690),(900,1761394),(901,581890458266250536891381235826),(902,1035941171577012321),(904,136895842115635),(905,463901001343385614),(907,3547439),(909,3186995),(913,11142315338119445266446),(918,3547447),(924,986399381619105906),(926,16712081577),(927,2147696662),(929,1058466323385409690),(932,13208413754460270772294),(935,1035908187906162790),(942,1080944184179867760),(947,3514703),(948,3187027),(951,12470525977662262501394),(953,6899902032168378056819),(958,3959767066),(961,3514715),(974,8053899350),(975,3449191),(976,68727597850716),(983,1711436585998639196),(984,747788327763868571996120236046),(985,3481963),(986,981868283596857368),(989,15705358563),(991,1080977170065604742),(994,13872496542762679066649),(995,96218677321870),(996,13208332681418425950255),(1001,2039922),(1005,8080547705428643274907),(1007,6899902034917157068915),(1008,517972787932479526),(1010,13893189767),(1011,563003285842886688),(1013,1135039612953886923),(1017,9297807598024261525520),(1018,9298239943588489093232),(1021,102262232268823),(1023,85772108693537),(1025,76171477306278366437531848),(1026,463919145969901590),(1031,96218610139289),(1032,563016481593196636),(1072,10552519497145680920598),(1083,76171182131347190535807123),(1085,819735405792378934),(1097,136905372336297),(1099,8633918497494601515146),(1100,1053958323832209555),(1106,14020088509751603503133),(1107,12214747222),(1108,10551947485560401297437),(1112,1135006073687965820),(1116,113261912653878),(1117,131955221250102),(1119,1058448728716075162),(1122,1080977172481187894),(1123,131953610326070),(1127,102816485294234),(1128,3959832618),(1147,6826088033726422458510),(1155,990912327095312498),(1175,136349106503713),(1176,113812741644303),(1181,856730677555863171585989828686),(1182,9298140911124588765262),(1189,517972787932512298),(1192,9298212941231439978587),(1194,1666451723256750181),(1195,7896044216647773003834),(1196,58830449360938),(1199,1135043455740772441),(1200,26391433527334),(1201,103371201177185291808202822),(1225,463901001410535438),(1226,53332421484570),(1227,871584748658467005220858331168),(1230,931005871798895159290219675704),(1233,63225878470682),(1240,9298276025714439250016),(1243,7140032177226632345236223594078240),(1244,7505115550093174195750185911320626),(1247,1117024662808625249),(1254,1117019159009239136),(1256,74962256181087482048905248),(1262,1067473522573025395),(1263,203417369329699),(1264,1035947773545725979),(1267,13893189647),(1268,9335169526510470668403),(1269,8080637785668265795699),(1270,1080990364070625377),(1271,594245071879327059109264850984),(1272,3481959),(1273,72544035498868367010684970),(1276,792729753027223687),(1277,1085494515534741673),(1281,129206509478030),(1282,118211392708743),(1283,1058448728514674830),(1284,11142297321521979711530),(1285,111829881547431942942285874),(1286,9335137998015013798062),(1287,579414578187675272741955616882),(1288,126454038577185),(1290,13892116495),(1295,1288082823433101326),(1296,108206498447123605403295782),(1298,12765709902292852490266),(1306,517964540790104090),(1307,3514721),(1309,3449143),(1310,13208918209298200059942),(1312,2028471242300489109506482273075206),(1314,1715922041670549530),(1323,3449175),(1324,2810143),(1325,3247018808625516986390),(1330,12987052816778924843040),(1332,1117010367546597430),(1340,1745010702),(1342,927794302950834198),(1344,109412029908202684592807978),(1345,1035945575462789254),(1348,71032989121046137846489222),(1350,13208413754460270542886),(1356,9298086821201158496334),(1357,1058466323049865370),(1358,119857237196827),(1359,76169927396920719559032864),(1360,63779392602162),(1363,1035930179346415643),(1367,138553096110173),(1369,7600878292671192629274),(1370,16174678121),(1373,3449203),(1375,1116992773347344434),(1376,118211392684167),(1377,7651115062),(1378,64987400504012844940984455),(1380,981863891188064346),(1381,1080983767000817754),(1383,8486484158686758821927),(1385,262466865186225991416331452422),(1391,1135037413930401964),(1400,113810661818503),(1401,7464550728467797728579036809797680),(1402,113643639274792352479641625),(1405,129207784136843),(1408,1058466322848465038),(1410,58827831894042),(1411,7895909108658951888924),(1412,7637438494102201303062),(1415,8634062628076712738963),(1417,12148146336),(1424,986406529451647123),(1425,517973337956999210),(1430,1058466323049701515),(1433,819734300642893839),(1435,70730646877534465519370282),(1436,1135039055814991951),(1438,1117012560395837527),(1439,563016481593032760),(1441,1053956123936522411),(1442,70730646787462470421659686),(1448,108203325485551235583762470),(1449,132506990739625),(1450,13356005721448725102666),(1453,7261682063565781206096727329161263),(1456,131955221282874),(1464,1396163716999209010),(1465,4464503924086947323918),(1469,136905372278944),(1473,208923115102324),(1476,11342651537),(1477,1121528809105104992),(1480,9298240006267967332527),(1483,3514711),(1485,13651153627726985224245),(1489,11812470841),(1493,9298240006267967611082),(1496,7158129430352400441490),(1497,139104396075184),(1499,120960977551387),(1500,1288114711418036256),(1502,65289853400915678338375816),(1509,11437526317883373985814),(1513,1135039063197065312),(1521,93693780387187691868045327),(1528,7158124910807975280774),(1529,16175136913),(1530,16174424169),(1537,132503500431505),(1542,1058470171944542378),(1544,1612416766616059942),(1547,136901010129049),(1555,262473514573395310948597170186),(1556,11437499272096421175334),(1563,12987070831177165439005),(1565,1035927976296177703),(1571,13651113095330943262770),(1573,113259361722383),(1576,136900540366993),(1577,86447346507247450219020379),(1592,1135026963334570077),(1594,1080983771161567322),(1600,16107815056),(1601,8634062630277010899082),(1607,107212048482320),(1608,103371644007166285533864018),(1609,8634112154473641828406),(1614,1000289707918863523600560095266),(1620,96768768532615),(1621,896344759624742151614636867626),(1623,1053944579802652841),(1625,132506721837225),(1627,990912328639144093),(1629,11326751249810657181730),(1630,86447494243329625943932975),(1632,1040445325121503367),(1634,1711436585461702748),(1635,136351992578168),(1636,7158178969948368552070),(1637,136353804386393),(1639,792717656788664456),(1644,1135022565288525917),(1649,927841582420713487),(1651,1425454),(1652,138548935098401),(1656,13208386729564038815782),(1657,129207314800782),(1659,508960090314432537),(1662,8892384588107202551974),(1664,623996742093032377854448730280),(1672,136905037275306),(1675,9298276032309361516649),(1680,39879294322437406574149104038595362856),(1683,10552519497145680920590),(1689,129207314800775),(1696,1080943082922696719),(1697,1062978719843836079),(1698,124806650757288),(1701,9150404784419448447030),(1705,1085463728873414798),(1711,16175128745),(1712,127005338452137),(1713,66195846802871445708161179),(1722,927840490828922958),(1724,8486430115490425069607),(1728,117659959230487),(1732,98967590600800),(1735,16711630934),(1737,8486186851289478258711),(1738,9663946777),(1740,1035926881885814886),(1743,1288072927291637782),(1744,1396163716999208998),(1748,932341891634348167),(1750,113256140496911),(1755,12618036865013211848759),(1756,8486322025807343861928),(1758,569514684466392652439331405958),(1772,8597218666330316988586),(1779,114857251004273410274369643),(1783,138554371817676),(1784,1288072926284922897),(1785,932341891634372743),(1792,139104395960496),(1805,1010267275345448851108805279782),(1808,75264229273503114548084790),(1812,6789090952341407989849),(1813,136905372278929),(1815,932341341542989959),(1816,1288108114348269600),(1818,8634112156672665083962),(1820,4612231017211466883163),(1823,761188061149233288),(1824,1135020364117450849),(1825,1135039061318140001),(1832,12765664862997775466522),(1833,9150638968851158327395),(1836,93469629595694),(1837,1288055334098911249),(1838,1035924132904878113),(1841,981902378725490711),(1842,1288072927291588630),(1847,981886985562406939),(1849,55616823422429918951276689),(1850,1080977172749623354),(1853,981884784526180375),(1860,837755299107913761),(1861,108203104088588605979025455),(1862,91882494798276926070161448),(1867,85771571437601),(1868,113259563843727),(1874,927843781712404495),(1875,76171182126839191988600874),(1879,8670956114573656211590),(1882,981883686357368922),(1887,810742502202146832),(1888,9298275989428407902297),(1891,9298086840441269624910),(1893,9298239990320350371933),(1894,136900540342417),(1896,101166882201745),(1899,1035927976699158551),(1900,9298240005716868702286),(1903,96218610008097),(1907,101166680875153),(1908,15503638614),(1912,1612345298024603689),(1915,91277847448039477437923375),(1921,1058470170803527819),(1925,16711598166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44442a86af11dd 0xa845d9807b1b02 0xe5c06288d881af 0x29a406b8a5b100a) (w 0x2143e987091586 0xa8402f88e5011a 0x5c01b803f00f6 0x11e423d868480bf)) (q (w 0x70c1738aa108be 0x264c6148223040a 0x15d42b281e10e26 0xb343cd876d02ba) (w 0x3fc0c282e90bb2 0x50c0a3814b057e 0x1c5c3558abb1476 0x197456740858d4e))) (q (q (w 0x1d667380750606 0x28ec03a81030109 0x339c2e4814b0d56 0x17c4d182bf0d06) (w 0x1d603d803f006e 0x2b3c4098bf50b19 0x1f4c1ea408593c2 0x1dc323803f19e6)) (q (w 0x58c042808d8cf2 0x19e43cf808700fe 0x172401f807b0d56 0x52c0a381430e12) (w 0x17c03a845119ce 0x114439f8017006e 0xf742ed407580ea 0x15042ec85e3004a)))) (q (q (q (w 0xbb41d840858956 0x21447680cf0c8e 0x236467185550866 0x23840a38e6f0cba) (w 0x1a743f1878910f2 0x1b3c3418a0d11de 0x339c47286b50ece 0x2374230842c810b)) (q (w 0x62c46c80770cba 0x1b3c3c180850416 0x1a0c50686b511de 0x1224038408599ce) (w 0x23434e83a90f12 0x52c73787090c8e 0x5c02f8075010a 0x1c601b807b007e))) (q (q (w 0x17c03a80850e11 0xdc03d803f002e 0x1cfc0718104811b 0x214038808d0c8e) (w 0x1ec01b805f00ea 0x339a01bc017007e 0x237c000820d05ea 0x3c4032405f80f6)) (q (w 0x237c1508111107a 0x178c1eb407180f6 0x30a410285dd0d82 0x28ec4c982210446) (w 0x36b430588d10fc6 0x30ec4c2869d0d56 0x339c506865d0c2a 0x51c12a886300e2))))) (q (q (q (q (w 0x25ec44889770276 0x237c15f803f0d06 0x5c01b805f00f6 0x1ec4d188de80bf) (w 0x2b7a02fc05f006e 0xa1c25c861f1dce 0x3bdc1af88150612 0x36b403f8c3b1b42)) (q (w 0x339c3238a3b0e2e 0x1c2435586a70cf2 0x25ec00b8001041a 0x114409d8863007e) (w 0x237c09a805f04aa 0x2dca038c07b006e 0x2a6c40a8077089a 0x201449f809719e6))) (q (q (w 0x20f44c18ccb0c8e 0xa8408887d30e12 0x237c228803f12f6 0x47c33c407580f6) (w 0x1c403a8ce70aaa 0x4ec12a886308a2 0x1ec46f8017026a 0x237a038c05f006e)) (q (w 0x1c401b807b016e 0xa840b5403780be 0x1b401a804d0206 0x1b415f80c300f6) (w 0x17e00b803700f6 0x2c4c65782ff1b71 0xfc03d82a1052a 0x159c29940718322)))) (q (q (q (w 0x269c38c879b0526 0x77c1af861b0bb2 0x9c43918aa703b2 0x40c0c08057063a) (w 0x28ec115806d009a 0x109435387170d56 0xfc03d80350d62 0x40388ce7160a)) (q (w 0xdc0ce80170c1a 0x201441b408580be 0x3b7c19580971996 0x84458983891cba) (w 0x6441508295041e 0x1b401a804d0206 0x1dbc352408d80f6 0x186c2ec87a70eda))) (q (q (w 0x50c0a5839f0732 0x2dc54d8944816f 0x130c34584a9089a 0x15c4f087d3134a) (w 0xc743ea8b971476 0x183434e86b50d56 0x1b401a804d0206 0x66c0468ce700f6)) (q (w 0x5c02f8085007e 0x2de01b8181026a 0xc040b18ef10671 0x25144a08d7901fa) (w 0x1aac3cf8a3b00f6 0xf2401d8a828187 0xac45f9842f0166 0xd40c88a111036)))))) (q (q (q (q (q (w 0x21c04180c30252 0x28ec3cf80770116 0x13408186ab14f2 0x30e03d806d006a) (w 0x17240468ce7016e 0x6740cd805f010a 0x17e01b8017007e 0x28ec11580570ef9)) (q (w 0x410686ab19ce 0x2164bd807b00da 0x1ec03a8b8b0ce1 0xc9402b4075807e) (w 0x954431807519ce 0x64400b81350276 0x25ec03d803500da 0xfc01b805f010a))) (q (q (w 0x5f404b817880af 0x84420b8d950326 0x40c1508295011a 0x1ec0368035009a) (w 0x1fc061407592f6 0x339c30a8a79057e 0x2142e4805700ea 0x134036810300be)) (q (w 0xfc03d8037006a 0xef41d24017802e 0x240c4808b4519e2 0x7041188958806f) (w 0x18d40ae825109ea 0x106401b82fb0c62 0x169c3b5875716c2 0x40c07f80f90006)))) (q (q (q (w 0x234c480887d11fa 0x36c3558abb0f3e 0x2d82001c9031c6a 0xb041524037802e) (w 0x9a443e800502de 0x19e40348e3501b6 0x15e20c89011206 0x15c47c801b0549)) (q (w 0x19e403480370832 0x21f471a80db0006 0x240c47d88d31202 0x5c482803f00f6) (w 0x5c3fd400384d2 0x4b202bc003006f 0x23ec38486470fa6 0x146432f405f802e))) (q (q (w 0x1d634e87e30bca 0x1f4c323833b1211 0x17c47c80750e12 0x240447e800300ae) (w 0x2414481803f11f6 0x19a44844003802e 0x240c4808b5100af 0x2c8c1668c9c80eb)) (q (w 0xe2c110804b05be 0x774141828504ae 0x21f447e807503ae 0x1aac3cf89031202) (w 0x1cfc07c80ff120a 0x1dc46986c90c8e 0x1ad436780030316 0x1c2401f807b002e))))) (q (q (q (q (w 0x234c00186c90c8e 0x5c03d86b50d9e 0x3e42cc83a48007 0x9e2025c10301fe) (w 0xadc077407585a6 0x19e418180870582 0x363a042c6ab1476 0x242403a80850206)) (q (w 0x2d6c5a28b510b52 0x1e7c481887d11fa 0x1ec46981e10d56 0x1fec03ac03f1202) (w 0x5c482800319ce 0x25e1708648810b 0xc0c18080870106 0x21405bc73f0cf2))) (q (q (w 0xc67381e100ea 0x1aac51d88d31202 0x5c482803f00f6 0xe00b88fb02ee) (w 0x24040f08037016d 0x5c3558a3b11a6 0xc0203ac03f00f6 0x75c03e8085812e)) (q (w 0x13c03982831012 0x17c032816500ee 0xa8401b873f0cf2 0x28ec469807519ce) (w 0xc03d80170d56 0x12c06d805c80bf 0x240c43e841917e6 0xef42d182691c6a)))) (q (q (q (w 0x240446981e1168a 0x1ec355879f16b6 0x1c64746405d807e 0x264c112853f040e) (w 0x17447a8ea50e26 0x23ec480887d16b6 0x1834355879f1206 0x234c01f805f0006)) (q (w 0x33f202ec07b002e 0x17467382a101a2 0x1aac3cf89031202 0x5c01f805f0006) (w 0x168c5f9880880bb 0xfc03d8b5b00fe 0x8840528cf080e7 0xa84141828103ae))) (q (q (w 0x19e403b807319ce 0x240c480805f00ba 0xfc00b86ab0f3e 0x2e8c180405d8006) (w 0x339c15881e100bf 0x67403881031012 0x1740c88035009a 0x24043558a3b0006)) (q (w 0x23ec03d88d3007e 0x2141814003802e 0x17602781e1010e 0x1f4c48480210549) (w 0x33cc47c801b00ba 0x39d403b804f0832 0x28ec01b873f0cf2 0x240443e89050d56))))))) (q (q (q (q (q (q (w 0x23ec03d88d3007e 0x1a2a038c003002e 0x191c1e884630746 0x1f4c141870903ae) (w 0x1dc02e8ce70542 0x1a9c39f86791476 0x234c01f89010d56 0xdc038807b002e)) (q (w 0x93c1478cba806f 0x30438989930592 0x151c47c40718302 0x3a943e98cf307a2) (w 0x29e403b8083010e 0xc0c18082e100e2 0x240443e88fd03c2 0xd402681030006))) (q (q (w 0x241447d803711a6 0x1aac51d86b5172e 0x1c601f807b002e 0x242400f80ed1215) (w 0x1c467383070422 0xfc480887d120a 0xa44001807b11a6 0x23ec01b819d1012)) (q (w 0x28c180401f802e 0x339c0f086ab1476 0x40c404801f011a 0x1340ce819b1d12) (w 0xfc4808037006a 0x5c47d807b11a6 0xb34119401f8006 0x1c4c4c98055049e)))) (q (q (q (w 0xde07c80ff030a 0x11dc4ca844709fd 0x182c32e855b11f2 0x1dc0418ea51406) (w 0x23cc13480370316 0x23ec480887d11fa 0x7c34180030b92 0xfc35a86cf120a)) (q (w 0x1ec46981030c8e 0x12c5464055802e 0x1c6355879f088e 0x1ce47c815110ad) (w 0x242403881490272 0x240443e84190cd2 0x191c482803f11f6 0x5c03d88d30206))) (q (q (w 0x2d84001805519ce 0x5cc2944075802e 0x1e40298b011012 0x24245468071072e) (w 0x240443e84190cd2 0x1e7c3c1890511f6 0x20c408186470d56 0x339c10888d301e2)) (q (w 0x62c03b800300aa 0x5c35a86cf00ea 0x23ec73a803f00f6 0x5240394071802e) (w 0x2022039c87d0be2 0x1dc03c8283053e 0x152430580730316 0x128c240844109fe))))) (q (q (q (q (w 0x19a4484899d088e 0x23ec480887d11fa 0x1b3c34e87d5120a 0x191c07f803f0d6a) (w 0xc02a8ce70206 0x234c03882f903ae 0x5c5b0807b002e 0x21f40f282a480ab)) (q (w 0x1ec469803f1202 0x1c6134801711f6 0x19fc18380211211 0x240443e844b1012) (w 0x23e400d826911f6 0x1064001807719e6 0x241433c873f009e 0x1ec00b88d3007e))) (q (q (w 0x15c323402180aa 0x20c427980578626 0x234c03883010042 0x1aac51d890511f6) (w 0x23e400d8419009e 0x1dc39f800319e6 0x15403d80170cf2 0x20c467b80568043)) (q (w 0x7840e9830102ea 0x23e4430802119ce 0x23ec469890119e6 0x1b3c482801f0006) (w 0x1dc3558a3b0d6a 0x1ec00b80550cf2 0x5dc00b8b61007e 0x1d0a010c01711f6)))) (q (q (q (w 0x9340c58d27026a 0xc01082a10222 0x40c32386b50d9e 0x1ec46980f11062) (w 0x20c5694055802e 0x242c0c58995144a 0x1974506803711f2 0x21f420c805519ce)) (q (w 0xc2e488fb1202 0x1b3c010801f0d06 0x3fc01f86b50f06 0x1ec00b88d301f2) (w 0x2424255890a80ab 0x23f433586691766 0xff202bc85710fa 0x20240d58b891626))) (q (q (w 0x44402b80770102 0xc47d88f30542 0x1b3c34e87890042 0x20c408186470d6a) (w 0x23d403d88d301e2 0x82a02bc01700aa 0x23d402b8ce7006e 0xfc480887d00aa)) (q (w 0x172403d801711a6 0x1dc26f40038006 0x84001807b0cf2 0x191c4ab85d480ab) (w 0x24242da86690e22 0x1eac4188313061e 0x5fc40482cd0356 0xdb402a88f51be2)))))) (q (q (q (q (q (w 0xb040eb83010612 0x21f415080650506 0x7c47d88d31202 0x2e5c36780210c1a) (w 0x1aac3cf8a3b0d6a 0x1cfc33c804f00ee 0xfc03d80170006 0x202451e8bf2803f)) (q (w 0x339c0f08ea500fe 0xc33c8077003e 0xfc48086ab0f3e 0x8403d801711a6) (w 0x1aac51d805e8007 0x202467382b103c2 0x3a24148827b0206 0x64401a804d033a))) (q (q (w 0xfc48080210006 0x5c47d807b11a6 0x62402e818c8007 0x15f200bc6f90e5a) (w 0x25144a6841303d2 0x44146401f9292 0x2ce2010c37d0016 0x24f40a684c302da)) (q (w 0x2a64623403f876a 0x2aba02ac945129a 0x28dc2af851308da 0xc8c4cb40578d6a) (w 0x13b4665405d953e 0x19614f8ce680bf 0x339a038c26903ed 0x26c6734073847a)))) (q (q (q (w 0x1e60fa8ce680eb 0x339a03ec1ed19cd 0xa74673408584fa 0x25e1348246811b) (w 0x339a04dc23b19cd 0x9a405040a38532 0x2960f78ce68143 0x339a05bc29b19cd)) (q (w 0x9a444c40c38f8e 0x33e5f88ce6818b 0x339a068c7df19cd 0x2ec467340d786c2) (w 0x37e1fb8ce681bb 0x339a071ca0719cd 0xe2c67340e58712 0x3ce6a98ce681d7))) (q (q (w 0x339a07ecca919cd 0xe346734105842e 0x47e6b18ce68223 0x225a090ce2f19cd) (w 0x9a4507412984d2 0x4b66ec8ce68257 0x339a099c2691685 0x754673413b9b7a)) (q (w 0x50645f8ce6827f 0x339a0a1c80f19cd 0x350c67341478892 0xbe134802e8297) (w 0x339a0a6c269161d 0x3304673415193f6 0x58e3ed8ce682bb 0x339a0b2cdf319cd))))) (q (q (q (q (w 0x27e4673416b8942 0x5be2578ce682db 0x339a0b8c70b19cd 0x2e44673417384c2) (w 0x5de25b8ce682eb 0x339a0bccda919cd 0x7c4673417b8b3e 0x23e0478ce682fb)) (q (w 0x339a0bfc19919cd 0xa5c67341819992 0x61e2078ce68307 0x339a0c6c3f319cd) (w 0xdac67341998436 0x7066598ce6836f 0x339a0e4cd6119cd 0x26467340938126))) (q (q (w 0x2b60568ce68133 0x1320e8c20f19cd 0x2004076404d806a 0x756153897a83a7) (w 0xfbc6998bab0121 0x76e08188a68123 0x26820eec1e10605 0x30443f540e181c2)) (q (w 0x77e217842d072e 0x10b2057c385015d 0x17b44f741e58fd6 0x1ad45cb820883d3) (w 0x7b6199800283d7 0x7be001863d0ee5 0x5d40f8c34d0005 0x18fa0fac0030d06)))) (q (q (q (w 0x1f40b8814107ea 0x35140518085023e 0x5d40398349068e 0x7de0fa81f10006) (w 0x1ce411a8075037d 0x1cc0b983ef015a 0x8d434184db0006 0xa0ffc00307de)) (q (w 0x1d40d742018696 0xf4c1cb84311642 0x27c42b189590e92 0xc04d82210d6e) (w 0x269c2f28660840b 0xb4c4dd4205840a 0x14244774209934a 0x814086809d0986))) (q (q (w 0x88434e87890412 0x17b42b98d20840b 0x30dc27082b70bd6 0x3844dc8b230fea) (w 0x23a44d089b3136a 0x13c41008617040a 0x1a743ea87890002 0x1aac55d86b713e2)) (q (w 0xd433842058442 0x10ec6554205840a 0x1c3435b87b30ac6 0x256420e866a841b) (w 0x25244da80e10956 0x83447488a3131e 0x1a9c37c869d0f12 0x83e10489b2841b)))))))) (q (q (q (q (q (q (q (w 0x185c10781970419 0x88400084f10402 0x2f4c5914205840a 0xa1c376421192f6) (w 0x75c72c8085021e 0x17dc4d3421596a2 0xc0bf8215042f 0x35c0b783308437)) (q (w 0x30c019884700ca 0x26409087c5023e 0x34c3ae87f50ee6 0x140bf821b11d2) (w 0x27c434e87d50f7a 0x8c2019c0030d6e 0x62c33c80bb01b6 0xa1c127810b00ee))) (q (q (w 0x1d2457981d7004e 0x1ef42b185a516a2 0x27c435386f90d3a 0x83438681ed0d6e) (w 0x229426581e8804f 0x10dc61b84e1056e 0x3844dc87f50866 0x23a44a489a1136a)) (q (w 0x1a743f18789004e 0x1aac55d86b713e2 0x185c0cb89bf004f 0x427880330402) (w 0xce0fb81f1040a 0xf4c47789e70b59 0x266086894b05a6 0x269c76b85e51611)))) (q (q (q (w 0x435386f90132 0x19a41a6810d03ee 0x74204cc0030066 0x125c4a5410b8336) (w 0x26406989a10eba 0x7dc278810b0002 0x2660018033000a 0x233c069c0eb07d5)) (q (w 0x1b242d6813500ee 0x33446340eb8006 0x23bc42a8c37098a 0x264110820101d6) (w 0x1e24334810d069a 0x42c35386f90d3a 0xc01981f709e2 0x3904169870c8133))) (q (q (w 0x211a090c221019b 0x320420e8381143e 0x23a44a480e112b2 0x1be411081f10242) (w 0x7dc27880010d4e 0x320a090c0990066 0x233c1a280d10c4a 0x3e4089419b8006)) (q (w 0x14400e843b11b2 0x207a028c0cd0366 0x3c432b88470702 0x1cfc02888e91292) (w 0x7c40cd81350316 0x13c408580990242 0x7dc35386f90002 0x8444be40338066))))) (q (q (q (q (w 0x266167800280a3 0xa066c3470005 0xd3c001411386a2 0x66e11c80028243) (w 0xa0e8c2410005 0x188c001407380e6 0x56e0ad800283d3 0xa0acc1590005)) (q (w 0xd04001415782ae 0x54e0a98002840b 0xa0a7c14f0005 0xd14001420d86aa) (w 0x86e0f682c48423 0xa07bc0f70005 0xd24001409b8136 0x89e16a80028447))) (q (q (w 0xa114c33f0005 0xd0c001422b86a6 0x31606280028463 0xa119c7390005) (w 0xe8400142398da6 0x8f636180028477 0xa068c0d10005 0x38c00140df81be)) (q (w 0x8fe65b800281c7 0xa120cb2d0005 0x47c00141118222 0x9164838002823f) (w 0xa123ccc70005 0x4a4001424993d6 0x4ae09580028253 0xa125cf030005)))) (q (q (q (w 0x504001424d8722 0x51e0a380028283 0xa0a5c14b0005 0x58c001414d829a) (w 0x93e3b9800282c7 0xa11ac2350005 0x5bc00142518bfa 0x5c60b8800282df)) (q (w 0xa0b9c1730005 0x5dc001417582ea 0x5f60be800282ef 0xa12ac8cf0005) (w 0x5fc001408f811e 0x6060c0800282ff 0xa0c1c1830005 0x6dc00141998332))) (q (q (w 0xe09b8002836f 0xda09bc1ed08c5 0x7b400b403783da 0x30e061813e802f) (w 0x2f405f8c930c69 0x95406940bd81f2 0x7a42388638817f 0xe5405181650302)) (q (w 0x3e604d80f7019a 0x23b4477809d10a9 0x1c2408686c9013b 0x13c410080f9026a) (w 0x1a7435387890df2 0x7c401981f70f76 0x5b207cc0330fa6 0x6c41dc40b7816e)))))) (q (q (q (q (q (w 0x13bc081813703ce 0x9140d780190d4e 0x1a743c483b50a26 0x1c2408688bb09e2) (w 0x7dc01980f90136 0x2fa07cc0330fa6 0x27443d815700ea 0x144c12280eb000a)) (q (w 0x237a05fc17f14ca 0x1c2408680bf01d6 0x1a7435387890df2 0x1f4c0f880f90066) (w 0xcc38440bf8066 0x130c081812481d7 0x1be45dc817d09e2 0x1f4c08686a71176))) (q (q (w 0x7dc07c80bf01d6 0x43c74b40bf8066 0x21a442780ec81d7 0x65c2d58ce910e2) (w 0x1b427881f10402 0x13c205fc0bf03ee 0x1f4c05f40f98216 0x412019c07b0066)) (q (w 0x188433881ad05b2 0x7c41008111030e 0x6040c184e50332 0x59205fc0730066) (w 0x2b043384125811a 0x253205fc0bf00ea 0x29a426189a51b6e 0x143209bc10d1922)))) (q (q (q (w 0xe541fc808d1c02 0x26c039811313d2 0x1704401839a827f 0x4841ca808d0c42) (w 0x4860c1813f00e6 0x324c4778d4b0c5d 0x5b6066800882cb 0x17424180291c51)) (q (w 0x39c19080fd153e 0x5b40e5808d016e 0x11940d7813f0242 0x1e245cb813708de) (w 0x320c226869d0d6a 0xcc0c184f1017e 0x340202ec0730136 0x8c402e40bf89ca))) (q (q (w 0x8c1c2815480bb 0xf1c09b402380ea 0x119c27881af0046 0x26c31c844d08e2) (w 0x1cc3dd805d0e12 0x119c280858e81cf 0x1c2409280230012 0x187c34f85f88047)) (q (w 0x2362968395011a 0x102c09180b71a01 0x4dc226858f011a 0x1e240ab8709021a) (w 0x8c35a8b970d3a 0x26c0738159035e 0xcc0c187bb00ba 0x1b2446f402380e6))))) (q (q (q (q (w 0x4d435386f90046 0x174384810d01ce 0x17672989a48047 0x58a011c2290045) (w 0x3a62046c21109ca 0x814001824f17e6 0x52c04dc17b011a 0x7fc01180330d06)) (q (w 0x904319824a816f 0x37403e81711d5e 0x89c0b58115010a 0x60c05b808d0132) (w 0x70205bc0230066 0x8440b58013025a 0x39e0c1824f04aa 0x39c07ec4e5023d))) (q (q (w 0x1872073c0230066 0x714030850d0c12 0x3741f5812d00fa 0x89c0b58115010a) (w 0x2dc073808d0132 0x8e01981830046 0x8c030c1910331 0x26c68840238066)) (q (w 0xcc3e9807303fe 0x139430f407d8046 0x6e4057838f15be 0x8c03e86690306) (w 0x27740aa408d8066 0x188409d85bd0b9e 0x320c23480071126 0x1f4c33480d108ea)))) (q (q (q (w 0x234011803309ca 0x171c049409980fa 0x239c46c887b073a 0x2acc39f86c91dae) (w 0x56c0ac86a70df2 0x19a40868099026a 0x23401180330fa6 0x8c03e80f900fa)) (q (w 0x2bc40bc402380f6 0x132c13b403380ea 0x22bc4ba899b099e 0x31c430b87af0d0a) (w 0x83c34e87e30402 0x88402880230002 0x1f60f8868302ea 0x236193832b0729))) (q (q (w 0x25ac4d385e51c71 0x239416988ee8127 0x26e10086168133 0x14403e80af832e) (w 0x1a0c0f881750442 0x69c0d489b680a3 0x115c73181ea80fb 0xd402681370986)) (q (w 0x24e10a8092816f 0x25bc3fa854b1369 0x5d400084f10126 0x1f8c3de817d0d06) (w 0x24e35b89f10d3a 0x1a0c0ba80270135 0x427880b702fa 0x1a0c0ba86b5172e))))))) (q (q (q (q (q (q (w 0x7c4028809302fa 0x38c404e40278046 0x804384804707f6 0x3341ca80a30066) (w 0x1cc07b81730046 0x1a9c37c8027008f 0x1460f8869d0f12 0xcc1fd820101d5)) (q (w 0x1cc06683950146 0x8c028803501ee 0x1d4069405182e6 0x8ec12a8211037a) (w 0x1cc02884f080eb 0x146013817300ea 0x1e24013803f114d 0x14401181f10d3a))) (q (q (w 0x360410c801e804f 0x1b402680351422 0x3340a18394803f 0x6444df801f01ee) (w 0x1ad43ea8b97004e 0x175a00fc0510d3a 0x8041118e9705de 0x7c0138255007f)) (q (w 0x8840398ea6803f 0x80454e818a804f 0xe278800300ee 0x1a0425f85fb0cc9) (w 0x2dc45e58805061a 0xacc001804d0206 0x1f543f180270422 0x1a9c34e86f90e5a)))) (q (q (q (w 0x25ec448893f130a 0x7c46f897f1306 0xe01181f100a2 0x1bfc061401f8462) (w 0x1a9c37c80cd0446 0x7e00f8003026a 0x7e00f80cd007d 0x26844b78a811291)) (q (w 0xfe57d80de804f 0x1dc27885c5036d 0x1be4081818b021a 0x237c09a86a70e7e) (w 0xca028c01f0006 0x5dc5e983fb0426 0x1a7453c87bd00ee 0xd4026810303e2))) (q (q (w 0xc09a817300a2 0x25ec4c1897f11be 0x38a019c023003e 0x62c2c6807703ae) (w 0x1a9c35b86f913e2 0x4d4278803f0ac2 0x1464bf89cd12f6 0x2614210857902d1)) (q (w 0x24fc028804d03e2 0x25dc44889650066 0x7c4bf898312f6 0xe0118003026a) (w 0x1cfc3c18e511cc5 0x25ba00fc10d0d6a 0x67c22b888d0586 0xfec2178019072e))))) (q (q (q (q (w 0x68c03b804f0982 0x1a9c37c81030b5a 0x663558abb12aa 0x40443c82a511d1) (w 0x1b240c5805301f6 0x1be4086801f0312 0x43c564401f8d4e 0x2d5411083d3015a)) (q (w 0x25b44ba856305a6 0x1adc3d9896f12d6 0x80a019c68302ea 0x13e305804b0f4e) (w 0x86c1ec871b09fd 0x18bc26084bd05c6 0x23bc0588a0b16aa 0x51447488e71926))) (q (q (w 0x7c15384570032 0xcc334810d12aa 0x1adc3d981730832 0x1a0c0ba86ab1576) (w 0x1f4c0f880030046 0x3b6459b40198006 0x10ec01389a8803f 0x10740fe4027803e)) (q (w 0x5140a484f7095a 0x7ec22b81030b5a 0x9c0d98669021a 0x390c63a85190d52) (w 0x1be45cb87830f66 0x1a9c35a86b7118a 0x643e9868302ea 0x42c001802303e2)))) (q (q (q (w 0x7d43e940198006 0xe00c84f10006 0x139400cc12d0c41 0x2e2013c00300e6) (w 0xce42a88dd14d2 0x25d44cd827710e5 0x1ebc26784cb115e 0x8040478c710d0a)) (q (w 0x2fc0008621020a 0x60c34e87e309ca 0x8c01381f10006 0x1394023801880a3) (w 0x1a9c37c80510006 0x660f8869d0f12 0x11e27288930221 0x1ce217837f03c9))) (q (q (w 0x6203ac5ad1e15 0x9c2788003008e 0xca00cc00300c2 0x1c24082810d1c62) (w 0x66405f807d0c42 0x1a9c37c818309ca 0x7c4028869d0f12 0x9c00c80030046)) (q (w 0xc023802709e2 0xe03d800300c2 0x35a00cc453025d 0x2644744023819a) (w 0x17dc474402791ce 0xce47688e711de 0x38a023c6630219 0xfaa014c0290056)))))) (q (q (q (q (q (w 0xf6c4a8402b80ca 0x14f2028ca351ca2 0x7439f407d80ee 0x7635a86cf0316) (w 0x3962047c2091359 0x1ad4367818b00ee 0x5640ad874e8127 0x294051807c8133)) (q (w 0x33401983950b5a 0x1ad436780f703e2 0x5040018673021a 0x29a422b830a80fb) (w 0x2e5c0868963167a 0x2bc27840a38d6a 0x1f40a081f1014b 0x8a4108800308aa))) (q (q (w 0x93c111801280fb 0x1f400181c904aa 0x8ac12a811480fb 0xc03e8454815b) (w 0x357c0b7819880fb 0x10ba03ec07d0006 0xbcc6f740af8b2a 0x2c6310861f0b2a)) (q (w 0x2de47782e511b1 0x15b2056c0ad0421 0x19cc08686b50d9e 0x2fe33980028173) (w 0x30e05f81fb0219 0x432068c23100f9 0x198c05b40d39566 0xe205bc0bf021a)))) (q (q (q (w 0x1b3c074818b00ee 0x8d201cc6b50e7e 0xfbc0ac815b037e 0x54c10681c6817f) (w 0x33400940d7829e 0x63412f815f0392 0x2fc2ce859b010a 0x35c0f886d502ba)) (q (w 0x1f4042c00302ba 0x7c40e340bf81a2 0x35e03e815b02b2 0xa472c80310071) (w 0x4d400180d700f2 0x3512014c0d100fa 0x24a018c223019a 0xa401f81350b3a))) (q (q (w 0xc03e80d1017e 0x19cc023887a8053 0x56c05c803982ba 0x1f409a800302b2) (w 0x54c01c403f81a2 0x204201cc135029e 0x23bc46e85e50a42 0x185c33188e911ce)) (q (w 0x19cc086803903e2 0x1f409a800302fe 0xe601f802901a2 0xfc03e81350185) (w 0xe435a87830d9e 0x5bc0a340298052 0xc068802902a2 0xfe04f80ce8073))))) (q (q (q (q (w 0x34401480fd00f9 0x1e608980e4808f 0xc0a8822b09ca 0x24c01c80b08127) (w 0x139400180d10052 0x19cc06940938052 0x4d411580790246 0x344014815100fa)) (q (w 0x2da014c0930006 0x24c01c807d026a 0x292014c029008e 0xa406881f1010a) (w 0xc40ba403980fa 0x34400181f10392 0x47c032803e8063 0xaa01fc15902b6))) (q (q (w 0x14453c881300ee 0x4d449d8103032a 0x1e0c036804d006a 0x8c01f402b8d6a) (w 0x80430b802b023e 0xa401c81f101a2 0x6440cc807d0062 0x19d400184550052)) (q (w 0xe00186670006 0x1adc26e8c4b0f61 0xf404a8e3e8047 0x2b2c09e8a248053) (w 0xf4c2088029197a 0x1b3c30b89b10fca 0x25ca014c6b50f06 0x39ec1e7402b98a6)))) (q (q (q (w 0xc601587af0a42 0x8040e380290729 0x1a0c0e8819b0122 0x4ca014c1f10006) (w 0xc01480398446 0xac3d7895e8053 0x2ef4063402b955e 0xac04680410356)) (q (w 0x26c40cb80570976 0x1ad4367819b0026 0x185c100869d0fc6 0xae34188770402) (w 0x22a4325840709a9 0x197c3d783bf0232 0xc4565854b118e 0xc544d88aaf00ae))) (q (q (w 0x80465e82630c2e 0x1a743f186b50d9e 0x88434188770056 0xac12c80968057) (w 0x7c40018029001a 0xae20880b48053 0x1c4a018cecb13a1 0x25ec46f803f9b5a)) (q (w 0xae01581ab0062 0x1b40cb803f12f5 0x26c466789d0807f 0x176c0c78267155e) (w 0x185c341803f0056 0xc155803d0057 0xe5401481f10442 0x7440e382010336))))))))) (q (q (q (q (q (q (q (q (w 0x8840f880290046 0x85c4cf403d8006 0x27cc045808f0e26 0xc01e8027003e) (w 0xf601481f10442 0x2840d488f71da1 0x4c1558007001a 0x3611080230336)) (q (w 0x3a433c80311b59 0x11a411c849501aa 0x1a0c0c783ed008a 0x26c2022c0410006) (w 0xfc02080450062 0xc01182ab0056 0x66c00982290c2e 0xa401e800d0442))) (q (q (w 0x149a006c00303e2 0x1c4c4cf89a70bca 0x53400f89f30116 0xa401e800d004e) (w 0x360f882210006 0x2a7458384c50f69 0x36040c881a30e7e 0x4347668b8918a2)) (q (w 0x28243098d408053 0x754463865f0e26 0x1a743f18315155e 0x1b3c65e86b709ba) (w 0x106411082010d6a 0x2443348029021a 0x66c1ca868303e2 0x6ea015c003001a)))) (q (q (q (w 0x360453e8555024e 0x6445c48669021a 0xe54015802318a2 0x3411080030336) (w 0xae00180390047 0x19a40a6824908e9 0x17942e8852707a6 0x22c389899f134e)) (q (w 0x1ecc015801f13e6 0x3401180270d6e 0x36001822103e2 0x7e0f886830da9) (w 0x3b043424023801a 0x1f8c0008abf198a 0xd45c4802b8d3a 0x31411c86710a26))) (q (q (w 0xc3558abb1372 0xcac0d58e728063 0x175c557802a8073 0xacc4dc82010062) (w 0x8c3558abb03e2 0x93c06480cb0072 0x341088223022a 0xc66f380008057)) (q (w 0xf62fb858312d9 0xfe4d281cd1045 0x269c4d78d171d15 0x1e8428982388083) (w 0xac01f8041007a 0x31415980331372 0x7c4100824f0422 0x2aec35b89f1001a))))) (q (q (q (q (w 0x8e00180230d56 0x772015c04111dd 0x19a447789a71b02 0xa201ec043198a) (w 0x7cc66c803d0cd2 0x28ec34e87e30072 0x62014c0c50d56 0x3604121401985d6)) (q (w 0x19a400c87ff007a 0x8e420685130926 0x1a743f186b50d9e 0x1c00186ab1476) (w 0x35041ef886c800f 0xc5466c80310a6a 0xcb40148007197a 0x31415980c90196))) (q (q (w 0x88c1278211022a 0x1ad436781f10402 0x8c00f869d0fc6 0x62a003c003001a) (w 0x206a006c679006e 0x12402d40199c56 0x187c5f98a050402 0x22c44a788251712)) (q (w 0x8e10e805a803f 0x804310861f049a 0x204c29588148053 0xc02018ccf30052) (w 0x2e2441b841301e2 0xde0458c4b1aea 0xa441187f30061 0xa1c00f803719e6)))) (q (q (q (w 0x282403b808b00fe 0x28ec35b84dd0e26 0xc600181e10d56 0x7c01481611045) (w 0x178c126801f855a 0x22c03f803707de 0x17842ee820100ee 0xc40d98221001a)) (q (w 0x9442e4800303c2 0x1a743f186b50d9e 0x2aa018c6ab1476 0x206c2d180a70152) (w 0x364c17c8b890cb6 0x1b6c33c827104ea 0x137434e87d50d6a 0x33cc01440398d6e))) (q (q (w 0x1fc4a2881b0053 0xab400180770116 0x2e0c2ee403d9b32 0xf401c8221007f) (w 0x26944d38d990c8a 0xc34e87e30062 0x2152018c68304a2 0x46c08382010272)) (q (w 0x2ec43c865b0cb2 0x1a743ea81e3156a 0x126c33c818b04ea 0x1b3c4778d4b11da) (w 0xe635b84dd0d6a 0x1dc67180291665 0x1f8c01f82210072 0x1b144778d4b0d3a)))))) (q (q (q (q (q (w 0x7c4001803111ca 0x1c338868304a2 0x1b3c174800c8053 0x3635b84dd0d6a) (w 0xc615b830d05f9 0xb3427085770385 0x8b411285631d16 0x1c4c00680bd01fe)) (q (w 0x27c426e867905d2 0x7840188abb0d6e 0x77a01cc6ab1476 0x179a01ec6b713e2) (w 0x2c8c4b08253110a 0x158c16084e101de 0xf44a380551282 0xe403b80870116))) (q (q (w 0x28ec35b89f10062 0xc0f086ab1576 0x8b41688e1a8073 0x1c4c05e80ff040e) (w 0x1aac55d86791326 0x1adc4f881e10b1a 0x1fc5f98822807f 0x26b42c685a3007e)) (q (w 0x78401c88ab00ba 0xc35b89f10c1a 0x1da42dd845e8073 0xf142d987a70f56) (w 0x2cfc32d8aa108f2 0x1f540ec82f905f6 0x10607f86450d3a 0x3bc18882070cb5)))) (q (q (q (w 0x104018827304ea 0x16b40c580bd01fe 0x1f5435a86cf0cf2 0x28ec35b84dd0d3a) (w 0x261c44d86ab1576 0x2512018c645133e 0xc403b808b0bbe 0xc01c89a5134e)) (q (w 0x14c20f40318c1a 0x2c8c4ac80690bda 0x102452040398e26 0x1f82020c7a10cca) (w 0x36c02081e3004a 0x1ad436786790316 0x1adc4f885730fc6 0x338a012c69d0faa))) (q (q (w 0x239c01280770bbe 0x23bc64988ed1a96 0x21e447088e502ca 0xa43558abb0062) (w 0x960f880070006 0xa64588e2b1049 0x2d4c2da85e30c51 0x8841ca80f50b7e)) (q (w 0xacc30282110f56 0x1b246d083030182 0x1834334810d0206 0x1ad436781e10cf6) (w 0x27c426e869d0fc6 0xc63558a3b0d6e 0x28ec0f086190605 0xa2020c0030d56))))) (q (q (q (q (w 0x1724006807f0062 0xa602081b50006 0xc635a86cf00e9 0xc400cc07f0031) (w 0x7c400180291b32 0x1a0c003802504a2 0x342b1803e8053 0x3635b84dd05d2)) (q (w 0x1dc018c1e10079 0x3bc01c403d8006 0xc0c06082e11de2 0xef4027873f0602) (w 0x22142b18e8b0fc2 0xf44a3894f1282 0x34043808b0106 0x27c433d860d03c2))) (q (q (w 0xc3558a3b0d6e 0x19ec2d6879c801b 0xe600686b50d9e 0x6440d82651b31) (w 0xc006803900fe 0x1c01281f10052 0x1a442f18602801b 0x13ac710832d16a6)) (q (w 0x18c11188ef0c1a 0x94006869d0fc6 0xa8a006c00703e2 0x3afa00cc3090322) (w 0x88c1b682b1055a 0xc04184801900fe 0x1b4081819103c2 0xc3558a3b009a)))) (q (q (q (w 0x26941848af48033 0x1bc5bd836d1086 0xc144d38d99055a 0x1a743ea801903e2) (w 0x340268191000e 0xef40254007819a 0x5842908a44801b 0x21a42f183d312d6)) (q (w 0x8042ee85e1181a 0x251439e89a50462 0xc6cc89a70416 0x3341288007026a) (w 0x7c1c940198d06 0x8042ee8c0d0bc6 0x186408680370462 0x33412881e10d92))) (q (q (w 0x28ec34e87e30d06 0x396c39f820b0d56 0x1ad4367818b00ee 0x1c09a80030032) (w 0x804011861e8033 0x1b1446c880717e6 0x62c03b801909d6 0x1c09a820b1cb6)) (q (w 0x1b3c066868304a2 0x1b5200cc0030d6a 0x35d200fc6830462 0x7a011cc510446) (w 0x660f880070032 0x1bc1828c171a01 0x2b1200fc1ab0562 0x9601d8b8900e2))))))) (q (q (q (q (q (q (w 0x9404c823712f5 0x251440d8843003e 0x3a472d820b133e 0x62c03b873f01e2) (w 0x1ad436786c9021a 0xa012c1350006 0x342c640298062 0x27c445180e10f92)) (q (w 0x3ba018c1e10d6e 0x83c5cd85770b52 0x42b18e8b16a2 0xa401886690056) (w 0x7410586b713e2 0x1cfc3558abb017a 0x4340c5808300ee 0x4d435a86cf0d92))) (q (q (w 0x1c00c802503c2 0x343f0401d8006 0x744a388851d16 0x1adc4f8802503c2) (w 0x62c041873f0416 0x4d400c86b50d9e 0x360f88003000e 0x9c5aa826d1441)) (q (w 0x1094355879f11d2 0x239c4728c930d62 0x7c403988ef00ee 0x82c0c588d900ee) (w 0x1e7c0068c9311ca 0x4d435386ab0df2 0x3600180070032 0x1a9c37c86c90a85)))) (q (q (q (w 0x19e40818ee88033 0x32012c00d003b 0x3b1c3d740278cce 0x1a743f1894f0402) (w 0x9c4a681f1127e 0x9601280030116 0x2612011c0cd0045 0x15744c2402783ce)) (q (w 0x199c4dd802712ea 0x22bc339810d0206 0x1662013c4190b0a 0x127400d83a713be) (w 0x68c0518b3d0776 0x6e08686ab1576 0x640c28cf30ce6 0x20c03b84190b0a))) (q (q (w 0xc012801d010e 0x1742014c00d0cce 0x4a41e982b317c6 0x1dc0018005085a) (w 0x1ac421286a70e5a 0x10642c285e50036 0x199c09a80870106 0x1dc00c81850002)) (q (w 0x9c00e80290ce6 0xc00681f1004a 0x42a9822e8003 0x19cc00c81850cce) (w 0x34012801d00ee 0x25d412e80588003 0x6e0578bf28033 0x6c41181e71029))))) (q (q (q (q (w 0x199c33c807700fe 0x94339810d0206 0x60008003001a 0x199c33c8a150145) (w 0x4339810d0206 0x272000c00d004a 0x199c476401b8402 0x22ec6af823c803b)) (q (w 0x72012c001001a 0x7635a8a370912 0x28d425e806709ed 0x1f9c22b83bf0882) (w 0x238400e88dd0a32 0x43435a87830832 0x23bc00680250ce6 0x237c2e481f10002))) (q (q (w 0x199c019401d8002 0x340f888e9003a 0x694532401d8002 0x23b408688df14d2) (w 0x1a743c487d51a96 0x19cc00e860d0cce 0x16140f8800111de 0x862000c07b001a)) (q (w 0x3992006cd9f14b2 0x65c4c1893f02ce 0x80400ecce90c2e 0x199c036810303e2) (w 0x1a743f186b50d9e 0x960018001009a 0x804013c2230add 0x2c4c0134029819a)))) (q (q (q (w 0xc542eb82b11712 0x4015c2010322 0x8c00e4025804a 0x29e436787e30116) (w 0x64418a86b50d3a 0x55c0f8804d0206 0x1c09a800300da 0x24ea00ec001004a)) (q (w 0x29e43c1808b0402 0xd40f8801d0d6a 0x4026806d0206 0x9400381350006) (w 0x7603d80010056 0x1dc67985f70111 0x260c3f1816714f2 0x185c67481970d3a))) (q (q (w 0x1b408181f10b56 0x199c000804d00f6 0xa2011c201003a 0x25ea012c19118a2) (w 0x65c61d898316a2 0x22418a80250c2e 0x1aac3cf81f100f6 0x1c04881570b56)) (q (w 0x1ec0f880230d06 0x8e00e80010006 0x1e0c53c893109f9 0x88c75a40298d6a) (w 0x20ec40980cd1712 0x67c1cb80288063 0x6540188457027a 0x1ec03681030326)))))) (q (q (q (q (q (w 0x8c333809b009a 0xa6000801d03e2 0x94018c2010629 0x25940768972804b) (w 0xce446896b12de 0x25ec4e68c3b0211 0xeec23f851f184e 0x13e472883830aa6)) (q (w 0x28c00c80330836 0x1ad43c18b97004a 0x7c43558abb12aa 0x40c53c8083006a) (w 0x4d4026807b00da 0x8c014807b000e 0x7420c80010006 0x25a000c0010056))) (q (q (w 0x4a412782db039e 0x6600087d2800f 0x115200ec0010e11 0x5c35340238002) (w 0x8cc69981c68053 0x25aa015c00107de 0x269c02f897b0fce 0x5c06c897a8067)) (q (w 0x1c240868d811996 0x6400186a70002 0x5a01ac07b0046 0x1a9c01a80330be6) (w 0x640f880010006 0xa00bc07b0046 0x432014c0010052 0x8fc384844d0992)))) (q (q (q (w 0x1f9c289885511ba 0x295c26986850d5e 0x23b447788df0d56 0x7c400c8017105e) (w 0x175a00bc07b0002 0xa200bc0170402 0xce46f897b0206 0x40c0f380291349)) (q (w 0xd4014897a806b 0x8c00e810d0206 0xf4c5db40378032 0x1a140fc820b0a26) (w 0x237c0018ce311b2 0x29a4086802311ca 0x6401b80010e12 0xe60ed8028806f))) (q (q (w 0x170a007c0cd001d 0xb410f8131079a 0x1ec00b8003005e 0x120c00482ab0166) (w 0x2600b81ab0076 0x2e24009800f038d 0x5c11180cd0012 0x36081800c8027)) (q (w 0x7c401180190025 0x36640068d888027 0xc9c35182471aea 0x4c601806f060a) (w 0x5c0d580230006 0x1ec00e810d0032 0x2e240668026801b 0x9e0ab8013802e))))) (q (q (q (q (w 0x34009c2010025 0x4ac5c4800e801b 0x2606682230012 0x22ec36786c9026a) (w 0x1c2408680030d6a 0x401180170032 0xa007c07b001a 0x8c00b80190012)) (q (w 0x3c013800d0002 0xc141588d008013 0x3400c800900de 0x8c0f880170356) (w 0x362d688b88013 0x24018807b006d 0x334111824c8013 0x804007c0171712))) (q (q (w 0x432004c009004f 0x1ad4367801d001a 0xc0048c4b00f6 0xaa004c0090062) (w 0x36004800503e2 0x40018bb90255 0x2e24111816c8057 0x14015802d802e)) (q (w 0x1b3c006810d0012 0x1600e807b0d6a 0x7c435a8a370036 0x7403d8019021a) (w 0x3400288de801b 0x16007801300f6 0x12006c07b0065 0xe44f640058402)))) (q (q (q (w 0x8c03d8001118e 0x1bec46f400f800a 0x1ec0018023001e 0x74c4f6400f800a) (w 0x8c37d8593033a 0x1b401281a1125e 0x1ec0018005001e 0xb4544400383e2)) (q (w 0x7c400b801f17e6 0x4004870908aa 0x29a43578854800b 0x1ec3e981f111de) (w 0xd2004c0010e12 0x1c2408687d308aa 0x804004807b0002 0xc1008005062a))) (q (q (w 0x80400283150066 0xc384810d08aa 0x21a2001c07b0002 0xa44d2896b022e) (w 0x43400680090206 0x115403d87d30e12 0xc5410080030002 0x600180270402)) (q (w 0xdec00040038016 0x261bb8000800b 0x2005c0110001 0xde4000400d802a) (w 0xc006806a801f 0x13410540118016 0x3c0028511026a 0x4c0818a788027)))))))) (q (q (q (w 0x3c0028511026a 0x2c00687be8027 0x8400040158006 0x660798c8e802f) (w 0x5c3848677000d 0x134489820b026a 0x4006800b121e 0x19dc0f78708800f)) (q (w 0x244c02686b50d9e 0x2e0008011001a 0x243c03b80810031 0x440018001002a) (w 0x243c00984b48007 0x93a009c0010916 0x40c22a8e65026a 0x7e4492867511ae))) (q (q (w 0x1b3c009891707b6 0x24a424580070d6a 0x44006890f002e 0xc00540078002) (w 0x1840c5400b800e 0x3c0028511026a 0x24e409a80ac800b 0x47422a854f1ca2)) (q (w 0x245c1ed81f9124a 0x1ad43678783000a 0x24a400380030016 0x444878015002e) (w 0x2400784270002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h94 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3898,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z972 18),(R u34 Z1910 34),Z2793⟩,⟨⟨(R u15 Z309 15),Z3990,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3087⟩,⟨⟨(R u15 Z530 15),Z4059,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1366 u31 31) u59 59),Z2309,Z3496⟩,⟨⟨(R u15 Z726 15),(R Z4138 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3915,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z1971,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z352 u79 79),Z4008,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u96 Z1217 96),Z2179,(R u94 Z3221 94)⟩,⟨⟨Z593,Z4090,Z593,Z593⟩,(R u96 Z1426 96),Z2339,Z3566⟩,⟨⟨Z792,Z4154,Z792,Z792⟩,Z1765,(R Z2643 u119 119),Z3789⟩⟩,⟨⟨⟨Z184,Z3933,Z184,Z184⟩,Z1069,(R u40 Z2025 40),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z423 1),(R Z4025 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,Z2228,Z3323⟩,⟨⟨Z628,Z4106,Z628,Z628⟩,(R u94 Z1479 94),(R Z2377 u112 112),Z3595⟩,⟨(R u18 Z894 18),(R u40 (R u34 Z1811 34) 40),Z2692,Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),Z2088,Z3016⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,(R u18 Z1290 18),Z2265,Z3424⟩,⟨⟨(R Z667 u79 79),Z4122,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u94 Z1545 94),Z2488,Z3670⟩,⟨Z935,Z1872,(R (R Z2752 u119 119) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),Z2804⟩,⟨⟨(R u15 Z318 15),Z3995,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1185,(R u98 Z2148 98),(R Z3096 u59 59)⟩,⟨⟨Z541,Z4063,Z541,Z541⟩,Z1394,(R Z2324 u111 111),Z3521⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4142,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,(R u98 Z1735 98),Z2598,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3920,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R (R Z2006 u104 104) u111 111),Z2921⟩,⟨⟨(R u40 Z372 40),Z4012,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1224,(R Z2193 u59 59),(R u63 Z3235 63)⟩,⟨⟨Z612,Z4094,Z612,Z612⟩,(R u96 Z1433 96),Z2344,Z3577⟩,⟨⟨(R u96 Z817 96),Z4158,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1777,Z2654,Z3794⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3937,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,(R u40 Z2029 40),Z2969⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,Z2233,Z3331⟩,⟨⟨(R u15 Z633 15),Z4110,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u96 (R u94 Z1528 94) 96),(R u63 (R u15 Z2392 15) 63),Z3632⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2700,Z3837⟩⟩,⟨⟨⟨Z261,Z3955,Z261,Z261⟩,Z1129,Z2097,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,(R Z1311 u30 30),(R Z2272 u112 112),Z3452⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,(R u96 (R u94 Z1644 94) 96),Z2513,Z3697⟩,⟨Z941,Z1880,Z2757,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3907,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1000 82),(R u98 Z1938 98),Z2872⟩,⟨⟨Z330,(R Z3999 u112 112),Z330,Z330⟩,Z1192,(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨⟨(R Z559 u79 79),Z4081,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1403,(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1044,(R (R Z2010 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z402 u104 104),Z4016,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u96 Z1228 96),(R u123 Z2199 123),(R u63 Z3267 63)⟩,⟨⟨Z616,Z4098,Z616,Z616⟩,Z1444,Z2354,Z3582⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4162,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1790,Z2665,Z3803⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3942,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z2067,Z2978⟩,⟨⟨(R u65 Z450 65),Z4033,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2241,Z3339⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R u94 Z1533 94),(R u63 Z2399 63),Z3639⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨Z287,Z3959,Z287,Z287⟩,(R (R Z1153 u31 31) u55 55),Z2109,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u15 Z518 15),Z4051,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u94 (R u82 Z1331 82) 94),Z2281,Z3462⟩,⟨⟨(R u94 Z703 94),Z4130,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u34 (R u1 Z1666 1) 34),Z2539,Z3718⟩,⟨Z960,Z1893,Z2767,Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u82 Z1010 82),Z1958,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z342,Z4004,Z342,Z342⟩,(R u96 Z1213 96),Z2166,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z565,(R Z4085 u112 112),Z565,Z565⟩,(R Z1420 u32 32),Z2332,Z3545⟩,⟨⟨(R u15 Z782 15),Z4150,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1751,Z2630,Z3773⟩⟩,⟨⟨⟨Z139,Z3929,Z139,Z139⟩,Z1058,(R u40 Z2017 40),(R u123 Z2941 123)⟩,⟨⟨(R u1 Z411 1),Z4021,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1242,(R Z2218 u111 111),Z3317⟩,⟨⟨(R u15 Z620 15),Z4102,(R u15 Z620 15),(R u15 Z620 15)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2364,Z3589⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4166,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u40 (R u34 Z1800 34) 40),Z2679,Z3817⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3947,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u94 (R u82 Z1107 82) 94),Z2077,Z2998⟩,⟨⟨(R Z483 u2 2),Z4038,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1283,Z2253,Z3385⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,(R u96 (R u94 Z1539 94) 96),Z2448,Z3651⟩,⟨Z922,Z1860,Z2745,Z3860⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3983,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1167,(R u34 Z2119 34),(R u123 Z3068 123)⟩,⟨⟨(R u15 Z524 15),Z4055,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1349,(R Z2299 u61 61),Z3467⟩,⟨⟨(R u94 Z716 94),(R Z4134 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨Z967,Z1901,Z2781,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R u34 Z1911 34),Z2794⟩,⟨⟨(R u15 Z314 15),Z3992,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),(R Z3092 u59 59)⟩,⟨⟨(R u15 Z531 15),Z4060,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1367 u31 31) u59 59),Z2311,Z3500⟩,⟨⟨(R u15 Z729 15),(R Z4139 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,(R u98 Z1730 98),(R u98 (R u82 Z2587 82) 98),Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R Z1984 u55 55),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,Z1218,Z2181,(R u94 Z3222 94)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,(R u96 Z1427 96),Z2341,Z3572⟩,⟨⟨Z795,Z4155,Z795,Z795⟩,Z1766,Z2647,Z3791⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,Z1070,(R u40 Z2026 40),Z2965⟩,⟨⟨(R u1 Z424 1),Z4026,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1254,Z2229,Z3325⟩,⟨⟨(R u15 Z630 15),Z4107,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u94 Z1481 94),(R Z2381 u112 112),Z3596⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1812 34) 40),Z2694,Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3952 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),Z2089,Z3017⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,(R u18 Z1297 18),Z2269,Z3432⟩,⟨⟨(R Z668 u79 79),Z4123,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u94 Z1546 94),Z2499,Z3683⟩,⟨Z936,Z1874,Z2753,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z997 82),(R u34 Z1924 34),Z2805⟩,⟨⟨(R u15 Z320 15),Z3996,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1186,(R u98 Z2151 98),(R u123 Z3099 123)⟩,⟨⟨Z542,Z4064,Z542,Z542⟩,Z1397,(R (R Z2325 u111 111) u125 125),Z3524⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4143,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R (R Z2007 u104 104) u119 119),Z2922⟩,⟨⟨Z374,Z4013,Z374,Z374⟩,(R u96 Z1225 96),(R Z2195 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z613,Z4095,Z613,Z613⟩,(R u96 Z1437 96),Z2345,Z3578⟩,⟨⟨(R u96 Z820 96),Z4159,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1778,Z2655,Z3799⟩⟩,⟨⟨⟨Z194,Z3938,Z194,Z194⟩,Z1075,(R u40 Z2031 40),Z2971⟩,⟨⟨(R u65 Z446 65),Z4030,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1262,Z2235,Z3333⟩,⟨⟨(R u15 Z634 15),Z4111,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u96 (R u94 Z1529 94) 96),(R u63 Z2394 63),Z3633⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2707,Z3840⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3956,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1130,Z2100,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u15 Z513 15),Z4047,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u94 (R u82 Z1319 82) 94),(R Z2274 u112 112),Z3454⟩,⟨⟨(R Z694 u30 30),Z4127,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u96 (R u94 Z1646 94) 96),Z2525,Z3703⟩,⟨Z948,Z1881,Z2761,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R u98 Z1948 98),(R u40 Z2875 40)⟩,⟨⟨Z332,(R Z4000 u112 112),Z332,Z332⟩,(R Z1208 u32 32),(R u98 Z2160 98),Z3177⟩,⟨⟨(R Z561 u79 79),Z4082,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1404,Z2329,Z3540⟩,⟨⟨(R u15 Z778 15),Z4147,(R u15 Z778 15),(R u15 Z778 15)⟩,(R u98 Z1742 98),(R u123 Z2622 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,(R u40 Z2013 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z404 u104 104),Z4017,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1235,(R u123 Z2204 123),(R u63 Z3269 63)⟩,⟨⟨Z617,Z4099,Z617,Z617⟩,Z1447,Z2361,Z3585⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4163,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1791,Z2670,Z3806⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3943,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),Z2070,Z2990⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,Z2242,Z3341⟩,⟨⟨Z652,(R Z4115 u112 112),Z652,Z652⟩,(R u94 Z1535 94),(R u63 (R u15 Z2401 15) 63),Z3641⟩,⟨(R u82 Z914 82),Z1852,(R (R Z2726 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨Z288,Z3960,Z288,Z288⟩,(R (R Z1154 u31 31) u55 55),Z2111,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u15 Z519 15),Z4052,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u94 (R u82 Z1332 82) 94),Z2283,Z3463⟩,⟨⟨(R u94 Z705 94),Z4131,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u34 (R u1 Z1668 1) 34),Z2541,Z3719⟩,⟨Z961,Z1894,Z2768,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3912,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u40 Z1959 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z345,Z4005,Z345,Z345⟩,Z1214,Z2170,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z575,(R Z4086 u112 112),Z575,Z575⟩,(R u96 Z1421 96),Z2333,Z3553⟩,⟨⟨(R u15 Z784 15),Z4151,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1754,(R u123 Z2634 123),Z3774⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,Z1063,(R u40 Z2019 40),(R u123 Z2952 123)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1245,Z2223,Z3318⟩,⟨⟨(R u15 Z621 15),Z4103,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2365,Z3591⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4167,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u34 Z1801 34),Z2680,Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3948,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),Z2080,Z3001⟩,⟨⟨(R Z484 u2 2),Z4039,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1285,Z2257,Z3397⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,(R u96 (R u94 Z1540 94) 96),(R u40 Z2450 40),Z3661⟩,⟨Z924,Z1866,(R (R Z2747 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z303,Z3984,Z303,Z303⟩,(R Z1176 u95 95),(R u34 Z2122 34),Z3071⟩,⟨⟨(R u15 Z525 15),(R Z4056 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1355,(R Z2300 u61 61),Z3488⟩,⟨⟨(R u94 Z717 94),(R Z4135 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3726⟩,⟨Z969,Z1903,Z2782,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3900,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R u40 (R u34 Z1916 34) 40),Z2795⟩,⟨⟨(R u15 Z315 15),Z3993,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2135 34),(R Z3093 u59 59)⟩,⟨⟨Z532,Z4061,Z532,Z532⟩,(R u123 Z1387 123),Z2320,Z3505⟩,⟨⟨(R u15 Z735 15),(R Z4140 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u98 Z1731 98),Z2594,Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3917,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1997,Z2912⟩,⟨⟨(R u40 Z362 40),Z4010,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u96 Z1222 96),Z2185,(R u94 Z3223 94)⟩,⟨⟨Z600,Z4092,Z600,Z600⟩,Z1428,Z2342,Z3574⟩,⟨⟨Z814,Z4156,Z814,Z814⟩,Z1768,Z2652,Z3792⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,Z1071,(R u40 Z2027 40),Z2966⟩,⟨⟨(R u1 Z426 1),Z4027,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1256,Z2230,Z3327⟩,⟨⟨(R u15 Z631 15),Z4108,(R u15 Z631 15),(R u15 Z631 15)⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3613⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),Z2697,Z3833⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3953,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2091,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z498,Z4044,Z498,Z498⟩,(R u18 Z1302 18),(R Z2270 u112 112),Z3434⟩,⟨⟨Z671,(R Z4124 u112 112),Z671,Z671⟩,(R u94 Z1551 94),Z2511,Z3684⟩,⟨Z937,Z1875,Z2755,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3905,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),Z2859⟩,⟨⟨Z323,Z3997,Z323,Z323⟩,Z1188,(R u98 Z2152 98),Z3111⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,Z1398,(R (R Z2326 u111 111) u125 125),Z3536⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z4144,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3922,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2932⟩,⟨⟨Z400,Z4014,Z400,Z400⟩,(R u96 Z1226 96),(R Z2196 u59 59),(R u63 Z3265 63)⟩,⟨⟨Z614,Z4096,Z614,Z614⟩,(R u96 Z1438 96),Z2348,Z3579⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z4160,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1779,Z2656,Z3800⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3939,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1076,Z2064,Z2972⟩,⟨⟨(R u65 Z447 65),Z4031,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2236,Z3335⟩,⟨⟨Z637,Z4112,Z637,Z637⟩,(R u96 (R u94 Z1530 94) 96),(R u63 Z2396 63),Z3635⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,Z1141,Z2102,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z515,Z4048,Z515,Z515⟩,(R u82 Z1322 82),(R Z2275 u112 112),Z3458⟩,⟨⟨(R Z695 u30 30),Z4128,(R Z695 u30 30),(R Z695 u30 30)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2537,Z3706⟩,⟨Z949,Z1886,Z2762,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3909 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1008 82),(R u98 Z1950 98),(R Z2881 u55 55)⟩,⟨⟨Z333,Z4002,Z333,Z333⟩,(R u96 Z1210 96),(R u98 Z2161 98),Z3194⟩,⟨⟨(R Z563 u79 79),Z4083,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1410,Z2330,Z3542⟩,⟨⟨(R u15 Z779 15),Z4148,(R u15 Z779 15),(R u15 Z779 15)⟩,(R u98 (R Z1745 u66 66) 98),(R u123 Z2628 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,(R u40 Z2014 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z405 u104 104),Z4018,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1236,(R u123 Z2210 123),(R u63 Z3270 63)⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,Z1464,Z2362,Z3586⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4164,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1796,Z2673,Z3810⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),Z2074,Z2991⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1280,Z2247,Z3375⟩,⟨⟨Z653,Z4116,Z653,Z653⟩,(R u94 Z1536 94),(R u63 (R u15 Z2402 15) 63),Z3642⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,Z2732,Z3858⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3981,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2114,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z520,Z4053,Z520,Z520⟩,Z1341,Z2294,Z3464⟩,⟨⟨(R u94 Z709 94),Z4132,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨Z962,Z1898,Z2773,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3913,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u40 Z1962 40),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R Z347 u79 79),Z4006,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1215,Z2172,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z588,Z4088,Z588,Z588⟩,Z1423,Z2335,Z3559⟩,⟨⟨(R u15 Z786 15),Z4152,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1763,(R u123 Z2635 123),Z3786⟩⟩,⟨⟨⟨Z173,(R Z3931 u112 112),Z173,Z173⟩,Z1064,(R u40 Z2020 40),(R u123 Z2953 123)⟩,⟨⟨(R u1 Z420 1),Z4023,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,Z2224,Z3319⟩,⟨⟨(R u15 Z622 15),Z4104,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1473 u31 31) u61 61),Z2374,Z3593⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2690,Z3826⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3949,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z2083,Z3003⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,Z1286,Z2258,Z3412⟩,⟨⟨(R Z665 u79 79),Z4120,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u96 (R u94 Z1541 94) 96),(R u40 Z2453 40),Z3663⟩,⟨Z926,Z1867,(R (R Z2748 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3985,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3085⟩,⟨⟨Z528,Z4057,Z528,Z528⟩,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3489⟩,⟨⟨Z719,(R Z4136 u112 112),Z719,Z719⟩,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98),Z3733⟩,⟨Z970,Z1905,Z2783,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R u40 (R u34 Z1917 34) 40),Z2802⟩,⟨⟨(R u15 Z317 15),Z3994,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1182,(R u98 Z2145 98),(R Z3094 u59 59)⟩,⟨⟨Z536,Z4062,Z536,Z536⟩,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨⟨(R (R u15 Z745 15) u31 31),Z4141,(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,(R u98 Z1732 98),Z2597,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2920⟩,⟨⟨(R u40 Z369 40),Z4011,(R u40 Z369 40),(R u40 Z369 40)⟩,(R u96 Z1223 96),(R Z2191 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z606,Z4093,Z606,Z606⟩,(R u96 Z1432 96),Z2343,Z3575⟩,⟨⟨(R u96 Z815 96),Z4157,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1769,Z2653,Z3793⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3936,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,(R u40 Z2028 40),Z2968⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1259,Z2231,Z3328⟩,⟨⟨(R u15 Z632 15),Z4109,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u96 (R u94 Z1527 94) 96),(R u63 Z2388 63),Z3620⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2699,Z3835⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3954,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2096,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z510 u66 66),Z4045,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),(R Z2271 u112 112),Z3437⟩,⟨⟨Z675,Z4125,Z675,Z675⟩,(R u96 (R u94 Z1643 94) 96),Z2512,Z3686⟩,⟨Z940,Z1877,Z2756,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3906,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),(R u40 Z2871 40)⟩,⟨⟨Z329,Z3998,Z329,Z329⟩,Z1189,(R u98 Z2154 98),Z3113⟩,⟨⟨Z547,Z4080,Z547,Z547⟩,Z1402,(R Z2327 u125 125),Z3538⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4145,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1043,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z401 u104 104),Z4015,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1227,Z2198,(R u63 Z3266 63)⟩,⟨⟨Z615,Z4097,Z615,Z615⟩,(R u96 Z1439 96),Z2349,Z3581⟩,⟨⟨Z830,Z4161,Z830,Z830⟩,Z1789,Z2664,Z3801⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3941,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),Z2065,Z2977⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,Z2240,Z3337⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,(R u94 Z1532 94),(R u63 (R u15 Z2398 15) 63),Z3637⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z282,Z3958,Z282,Z282⟩,(R (R Z1151 u31 31) u55 55),Z2103,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u15 Z517 15),Z4049,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u94 (R u82 Z1325 82) 94),Z2276,Z3460⟩,⟨⟨(R Z697 u30 30),Z4129,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u34 (R u1 Z1663 1) 34),Z2538,Z3716⟩,⟨Z950,Z1892,Z2763,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3910,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1009 82),(R Z1955 u104 104),Z2898⟩,⟨⟨Z336,Z4003,Z336,Z336⟩,Z1212,(R u98 Z2163 98),(R Z3198 u61 61)⟩,⟨⟨(R Z564 u79 79),Z4084,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1415 u32 32),Z2331,Z3543⟩,⟨⟨(R u15 Z781 15),Z4149,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1746,(R u123 Z2629 123),Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u40 Z2016 40),(R u123 Z2940 123)⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1239,(R u123 Z2212 123),(R u63 Z3272 63)⟩,⟨⟨(R u15 Z619 15),Z4101,(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2363,Z3587⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4165,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1799,Z2678,Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z2076,Z2997⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1282,Z2252,Z3384⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,(R u96 (R u94 Z1538 94) 96),(R u40 Z2446 40),Z3644⟩,⟨Z917,Z1855,Z2736,Z3859⟩⟩,⟨⟨⟨Z300,Z3982,Z300,Z300⟩,Z1158,Z2117,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,Z1344,(R Z2297 u61 61),Z3465⟩,⟨⟨(R u94 Z714 94),(R Z4133 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨Z965,Z1900,Z2779,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3914,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u40 Z1965 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),Z4007,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u96 Z1216 96),Z2174,Z3220⟩,⟨⟨Z590,Z4089,Z590,Z590⟩,(R u96 Z1425 96),Z2337,Z3560⟩,⟨⟨Z790,Z4153,Z790,Z790⟩,Z1764,(R u123 Z2640 123),Z3787⟩⟩,⟨⟨⟨Z175,Z3932,Z175,Z175⟩,Z1065,(R u40 Z2021 40),Z2958⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,Z2226,Z3321⟩,⟨⟨Z626,(R Z4105 u112 112),Z626,Z626⟩,(R u94 Z1478 94),Z2375,Z3594⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1810 34) 40),Z2691,Z3828⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2086,Z3015⟩,⟨⟨Z489,(R Z4041 u112 112),Z489,Z489⟩,Z1288,Z2259,Z3420⟩,⟨⟨(R Z666 u79 79),Z4121,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u96 (R u94 Z1542 94) 96),Z2458,Z3665⟩,⟨Z934,Z1868,(R (R Z2750 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3986,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1178 u119 119),(R u34 Z2128 34),Z3086⟩,⟨⟨(R u15 Z529 15),Z4058,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1364 u31 31) u59 59),Z2307,Z3495⟩,⟨⟨(R u15 Z725 15),(R Z4137 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3735⟩,⟨(R u18 Z971 18),(R u40 (R u34 Z1906 34) 40),Z2787,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
