import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 35737416572945) (lf 66526963769429) (lf 3252619)) (node (lf 1187857) (lf 66524279136281) (lf 127558852821190) (lf 704547)) (node (lf 10404224881745549475850) (lf 106115490054320) (lf 63779392733266) (lf 136352327729216)) (node (lf 56628540137479) (lf 5302214727) (lf 3260675) (lf 131956831289446))) (node (node (lf 2582715319200744800263) (lf 32439284441139) (lf 50033349713947) (lf 128652524994576)) (node (lf 12013707411) (lf 1531963) (lf 136904835915977) (lf 11677728814)) (node (lf 6936696433977169445004) (lf 1646787) (lf 68727329415221) (lf 16107724912)) (node (lf 1400875) (lf 7584096273) (lf 3309861) (lf 1400875))) (node (node (lf 1812062219) (lf 133053122240658) (lf 53332555702301) (lf 10201333784)) (node (lf 47832447000599) (lf 1548349) (lf 129207784521898) (lf 12214640694)) (node (lf 53328528777241) (lf 109964519030918) (lf 66528306077785) (lf 16912449614)) (node (lf 129205167022219) (lf 6241853525) (lf 3195205) (lf 129205167022219))) (node (node (lf 10537279629) (lf 30790016876566) (lf 106994141370980030466244642) (lf 10469687324)) (node (lf 48932092846103) (lf 139100906021021) (lf 16175177933) (lf 128655343566906)) (node (lf 106113677893785) (lf 50033081278475) (lf 68727329235005) (lf 16643981402)) (node (lf 26391433527334) (lf 48934106587159) (lf 3228003) (lf 26391433527334)))) (node (node (node (lf 1204359) (lf 12953460911) (lf 66526963769369) (lf 85771570872336)) (node (lf 720655664502898824) (lf 66524816023593) (lf 1908841) (lf 15704342563)) (node (lf 102814874558603) (lf 1597507) (lf 134706483716275) (lf 704579)) (node (lf 127005875364007) (lf 43435675926542) (lf 3326223) (lf 131957099724906))) (node (node (lf 10134610055) (lf 63225878470707) (lf 50583642390554) (lf 138548129792016)) (node (lf 12013756563) (lf 32439015923739) (lf 136355549880520) (lf 131953073193006)) (node (lf 8117414155484147122316) (lf 1745097) (lf 112434528969722038816768052) (lf 16644595832)) (node (lf 58827831861259) (lf 63227757764691) (lf 3162411) (lf 58827831861259))) (node (node (lf 5033385995) (lf 7852171315) (lf 139103053652125) (lf 131951596797976)) (node (lf 10256777027746147745798) (lf 68723570860085) (lf 68727060930637) (lf 133053121708086)) (node (lf 35736342700049) (lf 729161) (lf 66528238960696) (lf 15435874390)) (node (lf 1941675) (lf 7852433429) (lf 3342661) (lf 1941675))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 133056612294850) (lf 126454307012636)) (node (lf 6789122479188201341064) (lf 16980091037) (lf 7584194609) (lf 138550948364346)) (node (lf 319523) (lf 112163810721930) (lf 68726725247036) (lf 15704342624)) (node (lf 97318524477583) (lf 48384350666774) (lf 3211625) (lf 97318524477583)))) (node (node (node (lf 1597587) (lf 132504104607919) (lf 136903761928345) (lf 105562780467216)) (node (lf 792721505079361672) (lf 106115288719513) (lf 66527500754985) (lf 16912449571)) (node (lf 1286173) (lf 811075) (lf 134156727763122) (lf 786499)) (node (lf 126455515504774) (lf 7583948873) (lf 3293463) (lf 133057014022256))) (node (node (lf 13355901063) (lf 92487031301390908245950482) (lf 53332555817037) (lf 100065759117336)) (node (lf 86321931657363) (lf 32438948806682) (lf 59380809351242) (lf 102266795671606)) (node (lf 1319055) (lf 47834058006599) (lf 136905641320661) (lf 737358)) (node (lf 11745452171) (lf 63228026183699) (lf 3277107) (lf 11745452171))) (node (node (lf 13624270987) (lf 7852236853) (lf 53332555800609) (lf 10469269532)) (node (lf 12282175639) (lf 68723839311901) (lf 139104396091627) (lf 12482797626)) (node (lf 10625756950164750401552) (lf 15638012103) (lf 136905641238713) (lf 16643981398)) (node (lf 1548429) (lf 14295916693) (lf 3244369) (lf 1548429))) (node (node (lf 9731956875) (lf 100617260679318) (lf 958565) (lf 136349911810076)) (node (lf 7969822190145161576584) (lf 35738222010401) (lf 132506990739632) (lf 12885606464)) (node (lf 1315106070263562274) (lf 761933) (lf 139104597410012) (lf 16912449632)) (node (lf 96768768655502) (lf 66526426882133) (lf 3244397) (lf 96768768655502)))) (node (node (node (lf 2617368583) (lf 16174686353) (lf 136354006106264) (lf 9664380944)) (node (lf 5570224147) (lf 105565532897432) (lf 108807751456828358694338600) (lf 13087653934)) (node (lf 3394471143134332141580) (lf 1859779) (lf 68727597867123) (lf 15436636262)) (node (lf 7046766631) (lf 7584096333) (lf 3178789) (lf 138554706460786))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 68725718605853) (lf 13087473688)) (node (lf 1237015) (lf 103366643826842) (lf 130307900334251) (lf 12214452278)) (node (lf 87971266216078) (lf 56630151012359) (lf 136355885498580) (lf 15704342606)) (node (lf 15771984011) (lf 116562394103954) (lf 3277117) (lf 15771984011))) (node (node (lf 7453250302387237781643) (lf 31339772698647) (lf 1859683) (lf 105563585773596)) (node (lf 819738705199775878) (lf 106115557187741) (lf 16980484331) (lf 12482986042)) (node (lf 10805780625) (lf 1663051) (lf 136904768684216) (lf 15435874394)) (node (lf 1433647) (lf 16443482325) (lf 3293529) (lf 1433647))) (node (node (lf 11745239183) (lf 35737953558569) (lf 57181517660198) (lf 12482723875)) (node (lf 50029725442059) (lf 35738154893344) (lf 1990771) (lf 126456722931776)) (node (lf 56628540153895) (lf 15906480331) (lf 3162371) (lf 16241279077)) (node (lf 62125695688745) (lf 53332287348761) (lf 3285391) (lf 62125695688745))))) (node (node (node (node (lf 548875) (lf 62126769446953) (lf 53332287332377) (lf 3187075)) (node (lf 2214731791) (lf 35737953542169) (lf 127558852821158) (lf 737315)) (node (lf 10537361555) (lf 106115490054304) (lf 63779392733234) (lf 138551351017536)) (node (lf 88858040197222780681601030) (lf 5302214671) (lf 3293443) (lf 133056342933606))) (node (node (lf 9597689991) (lf 63225610018867) (lf 50583642456138) (lf 131951059927056)) (node (lf 10403111059) (lf 33539064487979) (lf 136905372803273) (lf 11677769774)) (node (lf 8117288054694580748428) (lf 1679555) (lf 68727597867093) (lf 16241279043)) (node (lf 32438747488267) (lf 12396716473472743178256) (lf 3326245) (lf 32438747488267))) (node (node (lf 2885804043) (lf 133053390676114) (lf 68725987057693) (lf 10201374744)) (node (lf 47832446984211) (lf 35738222026805) (lf 1941613) (lf 126456051843126)) (node (lf 35736342732817) (lf 1646665) (lf 66528306077753) (lf 737366)) (node (lf 1450155) (lf 7852466261) (lf 3227973) (lf 1450155))) (node (node (lf 112710479126669) (lf 30239925518358) (lf 133606435250403) (lf 10469720092)) (node (lf 48932092911641) (lf 12953559197) (lf 16980484301) (lf 131953878499386)) (node (lf 106113677893777) (lf 58829174300683) (lf 68727262249052) (lf 16912449626)) (node (lf 26391433527310) (lf 48934106488855) (lf 3260771) (lf 26391433527310)))) (node (node (node (lf 1597575) (lf 11879702673) (lf 103972048106303450790821912) (lf 95667175669776)) (node (lf 792713258540826760) (lf 66524816023577) (lf 66528037642343) (lf 16107044899)) (node (lf 12550627475) (lf 581699) (lf 134706483585203) (lf 1597526)) (node (lf 127005338427527) (lf 6510207053) (lf 3162391) (lf 133056611369066))) (node (node (lf 11208351879) (lf 63225610002451) (lf 50033282596890) (lf 85772107743256)) (node (lf 14161240211) (lf 32989308665898) (lf 1925227) (lf 133052584837166)) (node (lf 8117414157133615890572) (lf 1745101) (lf 112434676543674628493180980) (lf 16912449603)) (node (lf 10994520702000933650442) (lf 63228026200147) (lf 3309867) (lf 10994520702000933650442))) (node (node (lf 11476770955) (lf 4094107701) (lf 138553297895628) (lf 133051108442136)) (node (lf 10268893331) (lf 68723570860061) (lf 13429734148749317144652) (lf 136351656640566)) (node (lf 53328528744465) (lf 860233) (lf 66528238829624) (lf 15704342614)) (node (lf 1548465) (lf 14564368595) (lf 3162439) (lf 1548465))) (node (node (lf 43433863536651) (lf 101167352135846) (lf 827491) (lf 128653330300956)) (node (lf 7969714099905612644488) (lf 1135012671898730652) (lf 7584161841) (lf 12885450816)) (node (lf 352291) (lf 1679437) (lf 139104664527069) (lf 16107044960)) (node (lf 96218744414351) (lf 47834259308566) (lf 3309929) (lf 96218744414351)))) (node (node (node (lf 106662426919046) (lf 132503030849681) (lf 136354006204616) (lf 9664225296)) (node (lf 1204243) (lf 136902151184567) (lf 66528037642313) (lf 102266258800686)) (node (lf 33537319477275) (lf 1630403) (lf 1099011914909499570) (lf 1597536)) (node (lf 126456052375686) (lf 7584096335) (lf 3244315) (lf 136355548954736))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 68725987057755) (lf 102264782405656)) (node (lf 117108525703317) (lf 103916399648923) (lf 59380809351210) (lf 105565330604086)) (node (lf 1269911) (lf 56630687899719) (lf 139104664576213) (lf 786510)) (node (lf 15772016811) (lf 102157552558725185994768402) (lf 3309875) (lf 15772016811))) (node (node (lf 11476885643) (lf 1499191) (lf 6510321697) (lf 95667980976156)) (node (lf 100615582834823) (lf 11658900734477227950108) (lf 132507057873101) (lf 13087752250)) (node (lf 10805813401) (lf 15638143177) (lf 136905574121688) (lf 16912449622)) (node (lf 1941693) (lf 14832836821) (lf 3162451) (lf 1941693))) (node (node (lf 96216999387275) (lf 1515577) (lf 1892455) (lf 138548935098396)) (node (lf 1269787) (lf 35738221944865) (lf 16175169712) (lf 12885639232)) (node (lf 1368103) (lf 893005) (lf 139104597409980) (lf 15435874405)) (node (lf 96218677297294) (lf 48934106603545) (lf 3260781) (lf 96218677297294)))) (node (node (node (lf 4764852231) (lf 132504104607889) (lf 51133398278219) (lf 9664413712)) (node (lf 3422773267) (lf 136352328261814) (lf 108807751488355205353373736) (lf 11677581358)) (node (lf 121506840682651) (lf 598083) (lf 66528306159701) (lf 15704342595)) (node (lf 3825606697) (lf 6510190609) (lf 3195173) (lf 138555109113976))) (node (node (lf 109960827576454) (lf 133603213598867) (lf 68725987057749) (lf 10201186328)) (node (lf 30238247673875) (lf 103366643761306) (lf 129758144512202) (lf 12214517814)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 138554908754132) (lf 16107044942)) (node (lf 102816082649227) (lf 1744981) (lf 3326269) (lf 102816082649227))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 63229100089443) (lf 10469531676)) (node (lf 1253401) (lf 139101174472891) (lf 15906726093) (lf 12483035194)) (node (lf 12953329817) (lf 50033081294923) (lf 2072701) (lf 15704342618)) (node (lf 26941189349415) (lf 14832803989) (lf 3244381) (lf 26941189349415))) (node (node (lf 11745222795) (lf 35737953558553) (lf 57181517430822) (lf 12885426211)) (node (lf 50031738724379) (lf 35738154827808) (lf 64329148555347) (lf 128655746220096)) (node (lf 30239724199943) (lf 13758980237) (lf 3187075) (lf 16643981413)) (node (lf 35737416622097) (lf 66526426882121) (lf 3277173) (lf 35737416622097))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 66526963769417) (lf 3219847)) (node (lf 3288473615) (lf 66524816023605) (lf 127558852591782) (lf 786467)) (node (lf 10537361547) (lf 106115489988768) (lf 63779392602162) (lf 639043)) (node (lf 88859811120682653817520134) (lf 5302181903) (lf 3326211) (lf 136354877866086))) (node (node (lf 11208302727) (lf 63225878454323) (lf 414381199000682522) (lf 133050571571216)) (node (lf 12013723795) (lf 33539064487963) (lf 131957033582792) (lf 126455514972206)) (node (lf 8117414157133615939732) (lf 1745091) (lf 68727597867061) (lf 16241942642)) (node (lf 58827831894059) (lf 1728595) (lf 3162407) (lf 58827831894059))) (node (node (lf 5033287691) (lf 3825639475) (lf 105181121517887267174711324) (lf 126454038577176)) (node (lf 47832446984199) (lf 35738222026781) (lf 68727060930667) (lf 128655075131446)) (node (lf 53328528777233) (lf 598087) (lf 66528305946681) (lf 786518)) (node (lf 1548459) (lf 5973385237) (lf 3260741) (lf 1548459))) (node (node (lf 1171471) (lf 101717107957927) (lf 128658297348290) (lf 10469769244)) (node (lf 84122774184073) (lf 16980123837) (lf 1974385) (lf 133053390143546)) (node (lf 106113677861009) (lf 99740291179273090748661770) (lf 68727262249020) (lf 827488)) (node (lf 26391433494542) (lf 48384350765126) (lf 3309923) (lf 26391433494542)))) (node (node (node (lf 1204363) (lf 16174686383) (lf 103972048137830297449857048) (lf 100065222246416)) (node (lf 792721505079378060) (lf 94300641405253634983526424) (lf 62129454243881) (lf 16241279011)) (node (lf 12550627467) (lf 614467) (lf 134156727894226) (lf 737347)) (node (lf 127005875298439) (lf 7583948877) (lf 3211543) (lf 136355146301546))) (node (node (lf 13355835527) (lf 63225878437907) (lf 1810525) (lf 10200834072)) (node (lf 14161436819) (lf 32989308665882) (lf 59930565173291) (lf 136351119769646)) (node (lf 1319067) (lf 116561924391106) (lf 112434676557187076642734132) (lf 16913031292)) (node (lf 10994736874783047434250) (lf 63228026216531) (lf 3244337) (lf 10994736874783047434250))) (node (node (lf 10403045515) (lf 3825639445) (lf 121510263619740) (lf 136349643374616)) (node (lf 100615582834835) (lf 35738221977629) (lf 13429788191944845590604) (lf 138550679928886)) (node (lf 53330676293657) (lf 7047159881) (lf 66527433523256) (lf 16107044950)) (node (lf 1450125) (lf 14832804051) (lf 3211591) (lf 1450125))) (node (node (lf 43433863536647) (lf 101167352135830) (lf 860261) (lf 131951865233436)) (node (lf 7969822190145161576596) (lf 1581121) (lf 62129655578672) (lf 13087801408)) (node (lf 417827) (lf 630859) (lf 139104664527037) (lf 16241279072)) (node (lf 96768768688294) (lf 1777753) (lf 3342697) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 12953460881) (lf 119311240331416) (lf 13087408144)) (node (lf 1812127763) (lf 136901614297241) (lf 66528037642281) (lf 105564793733166)) (node (lf 51129505521691) (lf 1663171) (lf 133605831098546) (lf 827459)) (node (lf 3288670247) (lf 6510206993) (lf 3326235) (lf 138554572243056))) (node (node (lf 1122313) (lf 102816619585683) (lf 53332555816989) (lf 105563317338136)) (node (lf 116558434312338) (lf 102816351084699) (lf 59380809154602) (lf 12214362166)) (node (lf 1269903) (lf 56630687948871) (lf 139104933028053) (lf 827470)) (node (lf 12550758539) (lf 102158438002440724053245970) (lf 3277113) (lf 12550758539))) (node (node (lf 13624369291) (lf 31339772796967) (lf 6510288929) (lf 100066027552796)) (node (lf 12282159251) (lf 11658900736126696718364) (lf 16175177963) (lf 12482887738)) (node (lf 10805813393) (lf 14564270217) (lf 136905574121656) (lf 786522)) (node (lf 1941645) (lf 16443449557) (lf 3293523) (lf 1941645))) (node (node (lf 9731956871) (lf 35737953558581) (lf 57731273482279) (lf 11677319203)) (node (lf 32437539397651) (lf 35737953509409) (lf 16175136944) (lf 12885688384)) (node (lf 30239724216359) (lf 630797) (lf 139104597278908) (lf 15704342629)) (node (lf 1450033) (lf 53332287348809) (lf 3309933) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 1080969475564880016) (lf 51133398278171) (lf 9664462864)) (node (lf 5570256915) (lf 136351858475160) (lf 136905372803303) (lf 11677646894)) (node (lf 121506572230805) (lf 630851) (lf 66528306159669) (lf 15705071722)) (node (lf 7046832169) (lf 7584096329) (lf 3227941) (lf 7046832169))) (node (node (lf 109961364447366) (lf 102266796662930) (lf 53332555767837) (lf 10201251864)) (node (lf 47830433718291) (lf 846779546229620890) (lf 129758144512170) (lf 12214550582)) (node (lf 18143888220177) (lf 98531217785703672605851654) (lf 138555110105300) (lf 16241279054)) (node (lf 129205167055019) (lf 5973385299) (lf 3350935) (lf 129205167055019))) (node (node (lf 9731940491) (lf 30790016974886) (lf 106993846205060452603936802) (lf 13087506460)) (node (lf 31338296188951) (lf 12685107357) (lf 139104396091597) (lf 12483076154)) (node (lf 12953329809) (lf 58829979623499) (lf 68727329366109) (lf 16107044954)) (node (lf 26941189349391) (lf 16443416725) (lf 3318163) (lf 26941189349391))) (node (node (lf 11745222791) (lf 66524816023607) (lf 56631426072614) (lf 548899)) (node (lf 50031738707987) (lf 35737886392352) (lf 64329148424243) (lf 131954281152576)) (node (lf 56628540203047) (lf 15906611405) (lf 3195139) (lf 16912449637)) (node (lf 62126769446959) (lf 48934106505241) (lf 3309941) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 11216124835161333628944) (lf 53332287234073) (lf 83572547584016)) (node (lf 6493974569610265067656) (lf 35737953443865) (lf 127008761233574) (lf 15435874339)) (node (lf 12550643867) (lf 106115221553312) (lf 63228495937586) (lf 1597518)) (node (lf 100617059360903) (lf 43435743043599) (lf 3350935) (lf 138553901154406))) (node (node (lf 13355786375) (lf 32439284424723) (lf 50583642456090) (lf 136349106503696)) (node (lf 14161207443) (lf 33539064422427) (lf 136355080093896) (lf 128654538260526)) (node (lf 8117414157133615939724) (lf 1679561) (lf 112434676557187077582389332) (lf 16643981379)) (node (lf 58827026554891) (lf 50033618231379) (lf 3326247) (lf 58827026554891))) (node (node (lf 2885902347) (lf 4094074931) (lf 139103053717661) (lf 128653061865496)) (node (lf 10256632912558071889926) (lf 68723839311931) (lf 68726792478797) (lf 131953610063926)) (node (lf 53330676293661) (lf 7047028807) (lf 66528238960728) (lf 827478)) (node (lf 1400973) (lf 7852499029) (lf 3293509) (lf 1400973))) (node (node (lf 25839664226315) (lf 101717107957911) (lf 133056343859394) (lf 10469810204)) (node (lf 119307280490633) (lf 139101174472861) (lf 62129722695729) (lf 136351925076026)) (node (lf 864779649611399312) (lf 128656552321218) (lf 68727262117948) (lf 15435874400)) (node (lf 25841342136334) (lf 48384350765078) (lf 3342691) (lf 25841342136334)))) (node (node (node (lf 1597579) (lf 106114751783057) (lf 136903762026649) (lf 102264245534736)) (node (lf 792721505079378056) (lf 94300641436780481642561560) (lf 66527500755017) (lf 16643981347)) (node (lf 837755303000948874) (lf 680003) (lf 134156727894194) (lf 1597530)) (node (lf 100067236438150) (lf 6510207049) (lf 3277079) (lf 138554169589866))) (node (node (lf 11208417415) (lf 92484965266054652776169490) (lf 53332555817045) (lf 95667712540696)) (node (lf 7748434236364146507923) (lf 32989308600346) (lf 59930564976683) (lf 138550143057966)) (node (lf 1319063) (lf 1630279) (lf 139104933028083) (lf 704590)) (node (lf 12550791339) (lf 50033618214931) (lf 3162419) (lf 12550791339))) (node (node (lf 11476787339) (lf 7852204085) (lf 6510321753) (lf 138548666662936)) (node (lf 10268893319) (lf 68723839311925) (lf 13429788193594314358860) (lf 105565599039546)) (node (lf 53330676293649) (lf 14564270279) (lf 136905641238745) (lf 16241279062)) (node (lf 1941681) (lf 16443416787) (lf 3162443) (lf 1941681))) (node (node (lf 9961593089371192508422) (lf 101167352037526) (lf 893029) (lf 133051376877596)) (node (lf 7969822186296669536392) (lf 35738222010417) (lf 16175169768) (lf 12885540928)) (node (lf 811043) (lf 7315497035) (lf 139104664395965) (lf 16643981408)) (node (lf 96768768688270) (lf 53332287348821) (lf 3178861) (lf 96768768688270)))) (node (node (node (lf 1543626759) (lf 16174817457) (lf 136354006204568) (lf 9664315408)) (node (lf 3422740499) (lf 136902151184537) (lf 108807456308923179341512744) (lf 11677491246)) (node (lf 3394471143134332141588) (lf 1728707) (lf 2007157) (lf 15435874371)) (node (lf 3825541159) (lf 7583948817) (lf 3293473) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 68725718605901) (lf 10201096216)) (node (lf 116558702747794) (lf 103366643826858) (lf 58830449360938) (lf 13087719478)) (node (lf 1237135) (lf 47834057990151) (lf 138555110105330) (lf 15435874382)) (node (lf 15772115115) (lf 102158438020455122562727954) (lf 3309881) (lf 15772115115))) (node (node (lf 13624500363) (lf 31339772796951) (lf 53332488683552) (lf 102265050841116)) (node (lf 12282159239) (lf 12953559227) (lf 139104127639757) (lf 12482953274)) (node (lf 12953329821) (lf 15638012041) (lf 136905573990584) (lf 827482)) (node (lf 1062952877965000844) (lf 14564368533) (lf 3178841) (lf 1062952877965000844))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 57181517660230) (lf 12214255651)) (node (lf 32437539397643) (lf 35738154893360) (lf 132506990739632) (lf 12885729344)) (node (lf 56628003282983) (lf 14832738507) (lf 139104060407996) (lf 16107044965)) (node (lf 35737416622121) (lf 66526963769431) (lf 3342701) (lf 35737416622121)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 51133398212635) (lf 126453501706256)) (node (lf 10403094675) (lf 136352328261784) (lf 132506789404873) (lf 11677679662)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 68727329415253) (lf 16107044931)) (node (lf 7046897705) (lf 6510157841) (lf 3260709) (lf 7046897705))) (node (node (lf 1138699) (lf 133053390700723) (lf 68725987057741) (lf 10201284632)) (node (lf 47830433718279) (lf 102816283967642) (lf 129758144315562) (lf 12214599734)) (node (lf 35736342732825) (lf 126457260597442) (lf 2039929) (lf 16643981390)) (node (lf 129204361715851) (lf 7852433491) (lf 3178821) (lf 129204361715851))) (node (node (lf 10537246859) (lf 30790016974870) (lf 106994141352965631956762658) (lf 10469621788)) (node (lf 48930482233367) (lf 16980091067) (lf 16980517101) (lf 126456320278586)) (node (lf 88521223381137) (lf 58829979639883) (lf 68727329366077) (lf 16241279066)) (node (lf 25841409253391) (lf 48934106587207) (lf 3162467) (lf 25841409253391))) (node (node (lf 783705509597364358) (lf 66524279136297) (lf 128108608643239) (lf 639011)) (node (lf 50031738707979) (lf 106115557171377) (lf 63228563054643) (lf 133053792796736)) (node (lf 56628003266567) (lf 15906480269) (lf 3227907) (lf 128658296356966)) (node (lf 62125695688721) (lf 66526426882073) (lf 3342709) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a52266c46f0999 0x18423cec1ff040a 0x1e763ce860b03fa 0x1dbc3cfc3930e7d) (w 0x122c3b747a18f26 0x118c24047a38ece 0x1e9e24585468f4b 0x1ea63c083a10c3d)) (q (w 0x5c42e385dd0b41 0x12ea3d6c31f0f57 0x7ca3d7c3150632 0x5f40f047b1837a) (w 0x34c0c3826e8f67 0x1ede0fe82fc8f6b 0x1ee63ae84350cd9 0x9c23ddc2c50cd9))) (q (q (w 0x78a3dec47d02e6 0x8ec00947bf834a 0x166430185ae8f83 0x972118c1710462) (w 0xb1c17b45af84fa 0x7e424a84ec8f87 0x1f16012803c83f3 0x13143ae820d09e1)) (q (w 0x14425f47c78986 0x7242b947c983de 0x134427747cb838a 0x1f3e29785108f9b) (w 0x4a3e8c70b0025 0x1cb400947d38e1e 0x1f5e37680128fab 0x4a3ecc7130025)))) (q (q (q (w 0x72c18347db8da6 0x73c18247dd8606 0x1f8617285770fbf 0x4a3f1c18903d9) (w 0x82418247e58d6e 0x1d423f4c2e50fcf 0x1fae37886bb04fa 0x1b2a3f6c18904e1)) (q (w 0x1fbe35f86bb07ee 0x1afc37a827d0edd 0x1fce16b86b08fe3 0x168a3fac5bf063d) (w 0x1eaa2c3c1710b0e 0x155a126c31f049a 0x70c15b45a38a5e 0xada3d5c2d70602))) (q (q (w 0x1dea3fbc2b900a6 0x1f4a3fcc46d0a92 0x143a3fdc10d0216 0x118c25e47fd8a5e) (w 0x1e1c24e87948fff 0x200e1d684269003 0x1d22402c52f0aa5 0x13ca403c74d093a)) (q (w 0x85c182480989ba 0x624242480b85ca 0x203e0c481f2901b 0x1e0c408c3ad0eb1) (w 0xb1c16286729027 0x205e16882fa902b 0x206633782c50dc9 0x206e1898319090d))))) (q (q (q (q (w 0x2da40ec48b08f5 0x47604f83db023a 0x1da240fc7070025 0x8d4136482188b6) (w 0x13d2412c0cd1047 0xfdc356482786a6 0x10e43aa48298d3a 0x12fa415c6650ee2)) (q (w 0x13d2416c1c503a6 0x20c62a6882f8912 0x20ce16581a5055d 0x21a41ac1fb05f9) (w 0x13ca025c04b009e 0x130c27848378986 0x68410f82b69073 0x20f61d0874c9077))) (q (q (w 0x166441fc6030af1 0x69c420c171000a 0x211624485489087 0x152a423c51b0a95) (w 0x7d427948498812 0x213626184ee9097 0xea427c3d7016d 0xd5607480ed06aa)) (q (w 0x15e62bd85790009 0x19322bdc5170ac9 0xc0a428c27b04fa 0x14642b3485382ae) (w 0x2126140884890ab 0x1b6a42bc17d08f9 0x216610f8229057e 0x1fc4140815b0c81)))) (q (q (q (w 0x1daa42dc76f04a6 0x144260485d872e 0xe8439d485f809e 0x218e245854c90c3) (w 0x15d2432c4d10979 0x15c2433c5170582 0x1940f1486989a2 0x20f641e861890d7)) (q (w 0x10b4436c5170ae9 0x7140e581ee90df 0x21ce11482ac90e3 0x18f243ac1a50969) (w 0x94c3f5828102b6 0x21e6261857690ef 0x127c277487b8582 0x21fe0fa84f490fb))) (q (q (w 0x174a440c3d90aed 0x220e2df85d38c06 0x11da442c5170a95 0x180c2e748878912) (w 0x2226244854c8b9f 0x188a445c4f50df9 0x1e763ce86a903f6 0x15a2446c17304c1)) (q (w 0xa04380488f898a 0x224e16586589123 0x13ba44ac3d30659 0x87c13844a7894e) (w 0x226629d8552912f 0x146444dc3ff0a95 0x227e10f82be913b 0x7ca450c4a50aa5)))))) (q (q (q (q (q (w 0x64413848a3837e 0x229e31c8012914b 0x16fa454c1f5060d 0x16fe18f8005107e) (w 0x20fe11082271081 0xc0a2b7c56f0a79 0x116428748ab853a 0x22be11b8270915b)) (q (w 0xafa458c4890aa9 0xb5c15d48b3846e 0x22de1ea8570916b 0x22e63a180fb0cc1) (w 0x143245dc34f0681 0x15d435748bd87b2 0x230611b8514917f 0x108a461c5190a95))) (q (q (w 0xd842df48c58866 0xb4417c48c786b6 0x232e15485069193 0x233624485170a8d) (w 0x233e35e83ad0d75 0x13d2468c4c50961 0x58418148d3893a 0xebc1d385be91ab)) (q (w 0x15340fa882e91af 0x236e14582fd11b3 0x23760c581b10025 0x24404680230079) (w 0x2386219842891bf 0x4e2471c3930d41 0x239e03888e582b2 0x1a52474c3950c15)))) (q (q (q (w 0xe4c35448eb8436 0x17241c7831e91db 0x23c619a83e891df 0x194a479c44308ad) (w 0x10cc21a86af05c2 0x22fe21988bf11eb 0x23de31780b901d9 0x22fa47cc43308ad)) (q (w 0xb6446a48bf885a 0x17262e4831e91f7 0x135435448fd8716 0x2406229842891ff) (w 0x1a8434d839311fd 0x240e019848291ff 0x1f02482c14d05f1 0xe4c34d49078382))) (q (q (w 0x304140825e9213 0x24360a684569217 0xab2487c2950aad 0x242435449118596) (w 0x9b401781909213 0x122c23b491384d6 0x245e48486a0922b 0xc7a2e1c5c3063d)) (q (w 0x17ec2fc85c50732 0x120c01983408b8b 0x246e24489198902 0x15c248ec49d0aa5) (w 0x145c2b3491f8a5e 0x248e22c84769243 0x14322e3c5c7063d 0x14f4286492588b2))))) (q (q (q (q (w 0x11f40cc849a924f 0x864305419988ee 0x1a84494c4f3072a 0x24ae48b869b11fe) (w 0xda2441c883063d 0x24b625e84bb00ae 0x10cc497c5710d5d 0xd6425d4931885a)) (q (w 0xb6415c493388b2 0x12242784935820e 0x20a42448546926f 0x24e635686991232) (w 0xbf249dc49d09dd 0xbc135493d84f6 0xabc349493f84da 0x119e18c84669283))) (q (q (w 0xee205bc0a1016d 0xc4c19f43b9862e 0xd061898340867f 0xd9a1b4c31506d1) (w 0xbb43ce4367862a 0x22ee18988ba8f3b 0x6b22b7c3d90add 0x11b424b41ad82d6)) (q (w 0x14ae238852a892f 0x12621b2c30d06c9 0x11b424d449988da 0x14b6238852c8937) (w 0x149a294c4710a51 0x5b4119452788e2 0x8be0b6822e8467 0x133a0c1c1690305)))) (q (q (q (w 0x11bc26544cf88de 0xede18783b68997 0xed21d9c30f0765 0x5ac0d543b5861e) (w 0x6160b481848357 0xcea19ec30b0679 0x5bc22f433b8616 0x11760b7845c88bf)) (q (w 0x1fca230c16f08c1 0x1ec45147f38522 0x21de43b87509147 0x210a118c16d0461) (w 0xc34463484382d6 0x235e18788d6918f 0x122c1c5830009 0x15f400245858b0a))) (q (q (w 0x15fe2bf80048afb 0x5c2002c5810009 0x166c0b845818b32 0x166e2ce81708b33) (w 0x5c22cec59f02e1 0x170418f41718b42 0x167e30185de863f 0x162a2d0c6030b95)) (q (w 0x180c2d2458b8c06 0x16a630185a88b4b 0x16622bec6050af9 0x181418f45998c0a) (w 0x170630085e0863f 0x166a2bfc6010afd 0x18042e1459b8c02 0x172e2fc85e28b87))))))) (q (q (q (q (q (q (w 0x122efc5f90be5 0x17e42ce40058bf2 0x16462ee85908b3b 0x17522cbc5dd0b2d) (w 0x17742ec45d58bba 0x160e2ee85828bb3 0x16222e3c5dd0b8d 0x16f42ca45898b7a)) (q (w 0x169e2de85a68b2b 0x16122ddc5bd0b75 0xc4422f45858b7a 0x1176188845c88bf) (w 0x117a230c31108c1 0x11ac22e445f88d6 0x1186235846088bb 0x4a2dec31908c9))) (q (q (w 0x1c6400945dd8632 0x178e39280128bc3 0x4a2f9c7210025 0x1ca400945f98cba) (w 0x180e38e80128c03 0x171a302c6150025 0xee230ac3fb07e2 0x3ec488465d815a)) (q (w 0x244601281908e4b 0x108a4a1c2c505f1 0xdf4279494586be 0x25261a487ac928f) (w 0x123e24784910f59 0x229600480a71149 0x252e15f81c50571 0x22f22d9c5830b65)))) (q (q (q (w 0xf3c28a48bd879a 0x74c2ba43cf8a1e 0x253e08382b8929b 0x16fa4a8c5311239) (w 0xc124a9c3370662 0x124c3d6495585c6 0x255e1d289248927 0x246a4acc4590961)) (q (w 0x6742c3491b88b2 0x25761d2851092b7 0x10aa4afc009021d 0x2334277496181e6) (w 0x8e406a826c919b 0x25960fa82fa92c7 0x14324b3c49d09ea 0xec446349698a2e))) (q (q (w 0x25ae26185628763 0x15a24b6c2730605 0x13f4213496f906e 0x14124b8c5670e4a) (w 0x2cc0924973843e 0x25de139830092eb 0x4a4bcc0c107cd 0xcc4463497b8056)) (q (w 0x132c2e385f492fb 0x25fe2f484968beb 0x146435749818b32 0x261626487ac9307) (w 0x85c4c3c2d70609 0x262e4a685709313 0x155a4c6c4d509e1 0x2646139898f8a2e))))) (q (q (q (q (w 0x25c621c80fb12e1 0x24be28b8519125d 0xae2452c0ad1149 0x14e42b84993843e) (w 0x265e1bb84ba932b 0xf924ccc4dd09dd 0xe942e3845f0666 0x160428681710b3e)) (q (w 0x12c434a8459050a 0x15d432984c305ce 0x10b421884351262 0x1aac33a86970d46) (w 0x119423984969337 0xe9418f850d0bd2 0x266c211834b0716 0x266419683bb0a66))) (q (q (w 0x152c2a38489033e 0x1a8c34c86a706be 0x1aac34f869b0d2e 0x118c253499989ca) (w 0x24ac4cc499b91fe 0x254a4ccc69d0d5a 0xe9415683e501fa 0x11641e7850d043e)) (q (w 0x12d4258832d0352 0x130c26e86930582 0xf1c49888bf0aea 0x1a8c34c842d0862) (w 0xd7c28b86750d2e 0x22fe26784b08d27 0x14342e184590be2 0xe941d3838f0716)))) (q (q (q (w 0x1a8c1af86930846 0x145c27286af0d2e 0x21a44cb892c8d27 0x1a4c35388ff1336) (w 0x1a6434e89990a2e 0x1aac357869f0d36 0x2566261895892a7 0x115a4cbc2e90aed)) (q (w 0x220c1da4999828e 0x266e4a989089107 0x23d621688f50aed 0x10ac02380950b09) (w 0x17244cec35f096a 0x108c19883370862 0xeec1af83e507ce 0x1374268832d0d4e))) (q (q (w 0x1a5c35186990986 0x23dc1f343bb8cea 0x1a542a582730516 0x15dc32983dd05ce) (w 0x10d44988995125e 0xeb41dd84f9085a 0x23de350869b0d5a 0xf94497c3810845)) (q (w 0xeb448488f71263 0x23de34d86a10d3a 0x152c2a3819f092d 0x17c445f845b09f6) (w 0xeac18f85c30bd2 0x1aba27dc35f128a 0xeb449848f791ee 0x1a8447b899a9213)))))) (q (q (q (q (q (w 0x112419648f78d3e 0x267e2bb899b888e 0x15da4d0c4590a0d 0x23da4d1c4f30396) (w 0x17da47bc6a11052 0xeb434e49a58b0e 0x134435389a7928a 0xf4c45b49a98d5e)) (q (w 0x1a844d48928916f 0xd7c49284b09353 0xcb429983cb124b 0x130c47f84dd0d4e) (w 0x22dc20948ff8d32 0x26a435588ff1357 0x23dc48b86af0d36 0xeb41dd48ff8d3e))) (q (q (w 0x22dc4ca43bb8d3a 0xeee1f684f90776 0x10b41dd83ed12a5 0x1a8447b891711fe) (w 0xeee357869f0d36 0x13ee1c7838b09f5 0x132a0cac19502e1 0x134449444cb8be2)) (q (w 0x213247fc6af11ef 0x151c2b189178912 0x5c247fc8ff0a32 0x151c2b3824b033e) (w 0xeac28c88c30b8e 0x23fc353894509f6 0x1a8c414838f0716 0x1aa435686750d2e)))) (q (q (q (w 0x86c18244fb8726 0x24a622784fa91ff 0x23ae27988db11d5 0x130c268899d0d4d) (w 0x26524a9c6750d2e 0x23ac31749958652 0x4ec1ca860b02be 0x17244a989950776)) (q (w 0xf9c1f283370662 0x1a5c351869d075a 0x10c421686ad09f2 0x1abc21a8653085e) (w 0xe4c35484fb0866 0x2741da43bb9252 0x13d227dc8c511c2 0x5c1c4460b8436))) (q (q (w 0x117a475c33707d2 0x24a61c484b7066a 0x23ac2bc8041008e 0xe2c2e387f50bca) (w 0x1a9c1af8429071e 0x24c41d783a71256 0x19d434b86a30d3a 0x12ea414c8290776)) (q (w 0x113c414495388c6 0x1534127852a932b 0x1a4c49c499d8a8e 0x117c2f285c70686) (w 0x1a9c1af84b108b2 0x1a5c35184c309a2 0x10cc357842f0862 0xe4c35486a50d56))))) (q (q (q (q (w 0xeec41489950d3a 0x10d4329842d132e 0xeee41484330d5e 0x130c26884b50d4d) (w 0x23d416089408d27 0x235c02186930aee 0x10744758389071e 0xeec19a83e50836)) (q (w 0x1a8c34e83930d52 0x1abc218842d0cea 0xeee4ca88290866 0xf941f48099076d) (w 0x106e1c785c6876f 0xc1220ec1cb09e1 0x176c222469382c6 0xe9428644458b86))) (q (q (w 0x20a617388528bb7 0x25a2429c5870bd9 0xeec34f48f5874a 0x24e610f825e8777) (w 0x120a4a0c5170a1d 0xfa21a8c48706a2 0xddc4964969870a 0xafa4cac46312a6)) (q (w 0xd4c3e649a98482 0x26be08482ba935b 0x2a413649b18382 0x26d627385489367) (w 0xf924dbc2c705f5 0xe941f249b9866a 0x15162a285669377 0x13024b5c96b09dd)))) (q (q (q (w 0x6dc15d49bd836e 0x1a824e0c2d7137f 0xcdc46343bb8776 0x24b424f84669387) (w 0x9aa496c4d10f9a 0x11644a049c5846e 0x152c43382f89283 0x23b4268893a938f)) (q (w 0xa4c18049c98776 0x1204019818e9397 0x90c13840338906 0x273e06b818d139b) (w 0x9cc4e8c3ed0aad 0xcb24e9c2f908ae 0xd3c48c49d58946 0x103c19649d78902))) (q (q (w 0xa5c18349d98822 0xca4251889893b7 0x277614b83029133 0xbe24efc2970ab1) (w 0xb7c2bb49e1858e 0x2a412049e389b2 0x279e15b89e58576 0x23b24f4c23504e1)) (q (w 0x11742808517123a 0x171c2f283ad08e6 0x27ae34b86a306b6 0x742a9848908f5) (w 0x2542b188c70a2e 0xcd425d83eb0986 0x109c4f586a508ce 0xfd41f788c506b2)))))))) (q (q (q (q (q (q (q (w 0x19d435183ad1212 0x10cc25586ab0776 0x1a74350869f0d5e 0x265e26c899693d7) (w 0x27b64f589c90d41 0xeb419a844f07c9 0x1aac34f86a10d3a 0x1f324f7c9ed0d4a)) (q (w 0xe4c23d86a90912 0xfbc04a88c7003a 0x109c21183eb07ea 0x1a8c1d683351212) (w 0x1a74355869f0cea 0x27ac4f686a513de 0x116425e47cd8d42 0x27b624e88ec93d7))) (q (q (w 0x10cc35389a70d55 0x1f3435086af0d3e 0x27be27788ec934f 0x1a844f6c9ed0775) (w 0x11dc19a869c93e3 0x1aac4f886a508b6 0x1f3624487cd0d4e 0x1a844f784df11d9)) (q (w 0xec23e6c7cd134e 0x242434e43ab8756 0x10cc3e683ed0d56 0x272435743b18d3e) (w 0x275c3e643b18762 0xec434c846913da 0x23b607981388763 0x30c46349098172)))) (q (q (q (w 0xec61d886a0934f 0x1a744e4c3ad1371 0x1a7c1f683b10d4a 0x13da1d8c7cd0d56) (w 0x27b627087cd8432 0x194a4f7c2c712cd 0x10b421a857505d2 0x27ce11b82b88ca7)) (q (w 0x11c02085e51251 0xe3c1c588d70b8e 0x1a9c1af88eb11c2 0x1a7449883a71256) (w 0x19d434b86a30866 0xfb435083b109f2 0xcd44dd850c9253 0x1a7a498c6a508ca))) (q (q (w 0x2492494c6af1252 0xe4c1d286a9109a 0xeec29786a1128a 0x24ac35383b11252) (w 0x14bc350865313e2 0x24c41d889290776 0x14bc1f686990d3a 0x24ac1d889290776)) (q (w 0x10cc4b546538d3e 0x24961c08476909b 0xe2c02080190b7d 0xe241d383af071e) (w 0x10cc1af894511c2 0x24ac3534929866a 0x1a9419a847b1252 0x1a5c351848913e2))))) (q (q (q (q (w 0xeea33ac6a10cea 0x972351c6530aa6 0x213435446a5843e 0x158c49586a7098a) (w 0x1a8421986a30a2e 0x1a7c357869d0cea 0x1a8e03080868ceb 0x247c2b982e10899)) (q (w 0x137c2b946af8a5e 0x11942ed8944909b 0x1aa424e86990d4e 0x194c297855311c6) (w 0x1a7c1dd86750762 0x1a8447186a911ee 0x253448f44658cea 0x19d42978465085a))) (q (q (w 0x143a1d8c3bb0762 0x11641ddc50d0cba 0x176e04a858288cb 0x97a329c2d70601) (w 0xb2c4b8465d8186 0xca429a88a08ceb 0x1a7e24e81908d33 0x140428382490a59)) (q (w 0x1aa626c85728d4f 0x1354471c21909e5 0x24a61fc897891ef 0x24ae2ac82950065) (w 0xf9c1f2801f0679 0x13444d689aa867b 0xc7e18f85cc9263 0x11e2101c2030b0d)))) (q (q (q (w 0x8c22e6c49102f2 0xa4c1814231848a 0x171c2fe8528929b 0x22561bb889492d7) (w 0x25aa4b8c27304b9 0x14324bcc2510786 0x25e42b149ab8a62 0x22dc19649798ad2)) (q (w 0x104a45bc4d1135a 0xc124d6c3270656 0x26ee10b84f303a6 0xafa4f8c1570609) (w 0x16c411749f58476 0x16c624e892a845f 0x2212495c5c70bf9 0xec434d488584e6))) (q (q (w 0x6a60d484b68763 0x161a4fbc45f096d 0x13ac17e49f9850a 0xeb41f344eb8a9a) (w 0x27f61d683e493f7 0x245e23b89170961 0x27fe26f821709e5 0x13742b8854f09dd)) (q (w 0x28060e785728a9f 0x14ea501c1f50601 0x281e2aa8a0587aa 0x9ac13780d50485) (w 0x282e22185669413 0x109a506c45908f1 0x29c0094a0f81f6 0xe5435c40a7805e)))))) (q (q (q (q (q (w 0x284e0dd82ba9423 0x93250ac3930d71 0x45c0cd8375078a 0x40c3f24a178232) (w 0x286e0d081e29433 0x1afa50ec3a10d8d 0x28863638a1f8726 0x1b2a511c3930d8d)) (q (w 0x28443064a258516 0x289e0de82be9423 0x7ba514c4630981 0x28543634a2b8342) (w 0x28660828a18945b 0xbe2517c1c1057d 0xb3c17c4a318516 0x93c2b34a33850a))) (q (q (w 0x160251ac2cf05f2 0xdcc2674a3783ee 0x28ee21a89989473 0x28f6161828305f1) (w 0x161a51fc1f702e1 0xee42884a418512 0xf541e5850c9487 0x291e03b81f0948b)) (q (w 0x7ba524c5190a8d 0xf2c1dc4a4b841a 0x7c40e181f2949b 0x12f41bc8368949f) (w 0xca420c4a518982 0x24ac4ce4417882e 0x24ae10a89548833 0x4aa529c23b0571)))) (q (q (q (w 0x237a52ac127013e 0xc1a46fc09106ae 0x2a415b4a5782ba 0x72c2794a598576) (w 0x48c0e8812494b7 0x20ce07d883294bb 0x7ca52fc09b1085 0x8a42814a6182e6)) (q (w 0x299610684f294c7 0x299e30e83970e65 0x2940094a6980f2 0x29b611e851494d7) (w 0x26a2537c3970c39 0x6241374a718376 0x29d60c7848694e7 0x78253bc14d0c7d))) (q (q (w 0x50c17d4a79834a 0xf440764a7b858a 0x29fe22c84b694fb 0x2a0626081c90975) (w 0x1782541c3530909 0xdf42264a8582fa 0x2a261148504950f 0x154a44fc1a1113d)) (q (w 0x972545c51707da 0x7f449e4a8d8452 0xc442358840951f 0x2a4e10b86529523) (w 0x97454ac1db0555 0x26464c88566952f 0x2a66015802d090d 0x1f4254dc48909d9))))) (q (q (q (q (w 0x36254ec0d701aa 0x12d254fc007001a 0x6844354aa190f2 0x9ac06b8a6a9547) (w 0x14443b64aa584de 0x88416482aa954f 0x32c06787d29553 0x2ab627185769557)) (q (w 0x154a557c173112d 0x116c3ad4887910e 0x2ace22d85029563 0xeea55ac4a309dd) (w 0xb7c2b94ab78a5e 0x1434056823d09b2 0x130255cc52f0a1e 0x1bba1bcc4bd06f2))) (q (q (w 0x2af637a8abb8726 0x1cc255fc3930de9 0x5f40f24ac191f2 0x2b161c986fc9587) (w 0xcb2563c8f90de5 0xb443324ac986f2 0x2af655e86fc9597 0x1ae2566c3930e89)) (q (w 0x135425e4a219442 0xaec02a8368959f 0xde425e81d30982 0x2b411e8055836e) (w 0x29d2568c50d0a1e 0x2b4e1b480070682 0x1e0456ac3350711 0xe4c3974ad78e76)))) (q (q (q (w 0x2b6e16382aa95b3 0x6ae0d585830b55 0x7ba2d5c4f30d8d 0x25ea56ec1bb00f6) (w 0x1360f781ed009a 0x1b544bdc3950c1d 0x2b8608682ba95bf 0x13615d8a590099)) (q (w 0xf6429c4a59835e 0xe5c3774ae38ae6 0x34c1384ae58c22 0xf3c29e4ae7830e) (w 0x1f43eb4ae98a1e 0x1bd41ca86ee95d7 0x2bbe0e484f295db 0x4a575c07b15d5))) (q (q (w 0x7b40f881b100fa 0x2bb43084af1841a 0x1bd2579c15915db 0x1f5a57ac6f107ee) (w 0x184257bc10b021a 0xd441a04af9872a 0x2bf6243802d15f7 0xada57fc1c303e1)) (q (w 0x121a580c4bd03a6 0xcd43784b0388c6 0x2be43774b058df2 0x1bc419a86ee960f) (w 0x136457189e29613 0xcbc2434ae385be 0x2c3616f89e69617 0x1b52440c8810a71))))))) (q (q (q (q (q (q (w 0x2c3e30786db072a 0x2992588c3950e79 0x136425e4b1389be 0x25ec36d4b158366) (w 0x21c415d497b82b2 0x23a434d4b17835e 0x14de44085368d37 0x19ca430c39510c1)) (q (w 0x207a440c433086a 0x1f62474c605072a 0x2c6636d810d0216 0x19b458dc3930cbd) (w 0x2c7e1c9875c963b 0x102431f4b218e62 0x10d432b4b238ec2 0x10d432a4b258db6))) (q (q (w 0x2ca626884f0964f 0x7bc0f6807d0325 0x2cb62f3845e9657 0x1ec3024b2f8b0e) (w 0x1bf2598c07d00f2 0xe4c3114b339576 0x13de2a884f6966b 0x188259bc2410571)) (q (w 0xe5430d4b39872a 0x1b1a59ec7311677 0xe4c31d4b3f89ea 0x1cfc1ca86269683) (w 0x198c22187629687 0xe543984b459102 0x2d262978572968f 0x213e078884f01d1)))) (q (q (q (w 0x2d2e1b0835b11ad 0x2d3608580cb0271 0x25725a7c1bd14a1 0x29bc3b5495d8a2e) (w 0x18625a9c73316a3 0x2d5e3978b55872a 0x2cd64308b350c2d 0x2d6e1078b5996a6)) (q (w 0x7c2415cb451055 0x2d765358029005e 0x12925afc1b3159d 0x2d862aa855706a6) (w 0x2d8e0e481cf03d9 0x7f45b2c48b09d9 0x2da6284846696cf 0x13c25b5c03901d5))) (q (q (w 0xd7c2144b6d893a 0x2dc60d284b296df 0x296a5b9c42d0aed 0x53449e4b7583a6) (w 0x2dde22d847c927b 0x13ca5bcc0fb0851 0xffc3204b7b83a6 0xfe43b74b7d87ee)) (q (w 0x18f25bfcb7d0c9a 0x1d445c0c7450812 0x2b41214b8396fe 0xd7c3c7450b8a16) (w 0x18ec1fc872e970b 0x1da41fc8646970f 0x192c1fc876c9713 0x2e361c986489717))))) (q (q (q (q (w 0x2e3e5a983f9170e 0x8245c8c2e50601 0x2e5602781ec9727 0x7c23e4c1bf0f91) (w 0x3544114b95972a 0x2e5e0868a129047 0xc0a5ccc44f0845 0x159a5cdc29705b2)) (q (w 0x10cc47c854b05e2 0x2e7e26b8576973b 0x1f925d0c4350851 0x11a25d1c0cb019e) (w 0xc5c05344698632 0x2df65be8b80814f 0x2e6a44ac3151129 0x3445d14b8182c2))) (q (q (w 0x2e8e0d98a4a9737 0x220a548c16f1521 0x244e74883861e 0x25ae238896a939f) (w 0x23ca0d5c16b0355 0x11bc4c24ba5828e 0x24b6190892c930b 0xda2247c46d091d)) (q (w 0x15e25d84bd00ae 0x24b2538c00d14e1 0x534518492d864e 0x2e9e16282fa9463) (w 0x1b1a5d4c1871399 0x240c1a04bab89a2 0x11e23d2c7a508c6 0x1c4af490388b6)))) (q (q (q (w 0x2eb614e830092bf 0x2ebe3a083950c51 0x18245d8c3950cbd 0x2ed60e481ec9767) (w 0x11825dbc33508f5 0x12244c64bb98bce 0x2ef657781ee9777 0x6425dfc3ad0e5d)) (q (w 0x1e1a5e0c2430012 0x2d825e1c741066a 0x8e41384bc58312 0x2f265758bc781aa) (w 0x19625e2cbc504dd 0x2afc37e4bcb8282 0x120c1a884a8957f 0x2f3e06a8012979b))) (q (q (w 0x1cfa5e8c07916b1 0x71c0464bd3872a 0x14c09c4bd583de 0xeea5ebc07b03de) (w 0x70c3ff4bd9917a 0x1266429849897b7 0x2a94429c1870025 0x1e0c245879697bb)) (q (w 0x2bee57d848697bf 0x1d124d9c0d51365 0x1db45f0c75513f6 0x1d3c28c875297c7) (w 0x2f9e1af84b697cb 0x7b25f4c4df09e5 0xd5c01e4beb8366 0x2fb60e48a64807b)))))) (q (q (q (q (q (w 0x15da051c0a30571 0xeb42804bef89be 0x137c29b884c97e3 0x2fd60e482b697e7) (w 0x16e25fbc2090ca5 0x116c48a4bf98b3a 0x2ff6245854897f7 0x26f618c83151379)) (q (w 0xaea5ffc21303dd 0x8dc15b4c0185ba 0x2714017826c9807 0x80c2e449c5846e) (w 0x14de29b85728407 0x155a602c38d0b91 0x9ba603c53507a6 0x14ea604c02b0052))) (q (q (w 0x73c29b453b846e 0x30360e784bc9817 0x109c4aec95d0acd 0x30465028558981f) (w 0x8a412f4c138aaa 0x35406b88a6982b 0x306624e8032982f 0x306e17282170601)) (q (w 0x1b5a60ec52f0aa9 0x307e36f86d91392 0x3086399835f0ea9 0x2e52611c17d1519) (w 0x7b2612c0130326 0x15ca613c1730342 0xb9410b8c1b09ee 0x5f423d44f789be)))) (q (q (q (w 0x30ae20484569853 0x1f4a616c76d0c96 0x30be2fc87d9086a 0x30c60a281410c0d) (w 0x30ce365817d0f09 0x21022dfc3710b7d 0x30d60f281e10086 0x7ca61bc15d0609)) (q (w 0x6dc6014c3980fa 0x30f60fe82fa9877 0x25461fc22704c5 0x65c12781709883) (w 0x18c2254c4388e2 0x2762622c1250242 0x311e2ac893b09a6 0x1bd4624ca7b0cc9))) (q (q (w 0x2a22625c15b02a6 0x11d45464a89875a 0x145c4e844758a92 0x3136006823c93a3) (w 0xc12627c27d05f9 0x9940f64c51841e 0xc944934c53856e 0x2f72192c319062e)) (q (w 0x2ffa493cadd1046 0x8541824add80f2 0x31560c48b6297ff 0x315e0ea81cf0119) (w 0x4e262cc42d024d 0x10ec2e34c5b819e 0x317e167858698bb 0x223a630c1050fa1))))) (q (q (q (q (w 0x318e16389b708a6 0x319621f843b0b91 0x158a62ec43f18b9 0x34c1374c6786e6) (w 0x13e45044c69831a 0x14642928b2e98d7 0x31b61a58546965f 0x7840f180190309)) (q (w 0x13b41cc84cc8033 0x1edc1618a40830b 0x161a266c1fd05f6 0x220a520c27f04ee) (w 0x5f423c4883813a 0x641e387a698df 0x160420085a508ae 0xa140d284cd0b92))) (q (q (w 0x298a00cc7b70512 0x1cba266c74f17ca 0x6fc0f745a5959a 0x15162a28456959b) (w 0xbe41c7858718ca 0x151417c4a339466 0x31c60c387d08a8b 0x13ca639c49d0aa9)) (q (w 0x166c26544d389a6 0x20e624488388997 0x24ea63ac4d514c9 0xe4c3a64c778986) (w 0x259e4b3874c98f3 0x7c409c87c9014d 0x143c28880790b7a 0x3cc28b84c30c32)))) (q (q (q (w 0x159c2b4813b029e 0x7d421982f9181e 0xb1c3e187430e8a 0x2312053c6d70de2) (w 0x11641d28489124a 0x145c28785110aaa 0x1cbc3a284330ace 0x29c13987eb0e86)) (q (w 0x1b5c37882c70e92 0x24961c98966814f 0x259e06581030271 0x31ee28a83cf0771) (w 0x2576219895d1189 0x31ec231874b06be 0x1864330807912ce 0x53c0a3863d18fb))) (q (q (w 0xb1c17c813b029a 0x31fe3a187450e5e 0x31f2492c2c71249 0x249409d814f028e) (w 0x31fc3f5827b0c7a 0x29c3a1872f0e8a 0x1b5c37882c70d76 0x31f61ca8744814f)) (q (w 0x26dc0d081f503dd 0x1e45aa4c7f95b6 0x31fc5aac72f0e8a 0x1aec3a782290de2) (w 0x33c0c94c7f8dae 0x186403c813903e6 0x6840a6814f0c7a 0xab456d874501e6))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c35d8229058e 0x1d3c3788c7f0276 0x32060b9826298ff 0x320e09c81f30172) (w 0x4ec0a7861900f2 0x10cc42a8751124a 0x1d0c3a280f30342 0x31fc1568adb0e5e)) (q (w 0x1aec053874f0452 0x29e36b86f1058e 0x12be2b484af0851 0x20f6108820f1079) (w 0x25aa492c16112a9 0x159c1b983490792 0x110c22b8569022e 0x20f641e87448793))) (q (q (w 0xe843a2496b924a 0x29a642c61918ff 0x2d5c3a24c87907a 0x115a644c15d16af) (w 0x2d544384c8b9706 0x29c6438c89060a 0x321e24f84f4814f 0x102a646ca350791)) (q (w 0x23e42b383490786 0x5c42ec87430866 0xbe413e827904ea 0x36c16386810e8e) (w 0x2412205c6f10d76 0x1aec205863d04f6 0x1b5c3a286f1058e 0x3cc0d08c828817)))) (q (q (q (w 0x176616382ad15b6 0x1762641c393100d 0x1b5c0a7861900f2 0x1bc4053821f0d76) (w 0x29e3a2840b0276 0xc12205c20f0d25 0x31f430c45d9907a 0x31f664480a68d27)) (q (w 0x8240e28b5503dd 0x29e0538c7d0bb2 0x13d22ecc5171089 0xa9412f4b5586ae) (w 0x32260ce854898fb 0x14b2647c435141d 0x1940f743bf877e 0x324e26f8c789923))) (q (q (w 0x2a405081d50251 0x15dc284850b14da 0x13d2094c23f0aea 0xba42ba423f8946) (w 0xbe43f5850b8a5e 0x1d3c37880a70ea6 0x325636b86bb0452 0xd7c131801f0711)) (q (w 0x7b4397806502e6 0x16a42bc81ad03de 0x9e413a81a10b02 0x3fc07e82f90556) (w 0x1c243a18965055a 0x1aec36b86810e8e 0x6b664a86f103b2 0xab22d4c14f0e89))))) (q (q (q (q (w 0x82c30c4c9581e6 0x2e409c4c978b52 0xabc48482609933 0x7bc0d0850b0fd6) (w 0x1e409d81f102e6 0x6b464b85a90c32 0x1aec05387530de2 0x684155450b8dae)) (q (w 0x142c3a7822903de 0x16a430c8079192e 0x1bc435d86d7035a 0x15dc6498744835b) (w 0xb0405387530e5e 0x7d417e41ad835a 0x324e07f82b08a17 0x1d3a64bc3d70255))) (q (q (w 0x51c3a24c9b951a 0x2a3461382aa993b 0x327e2978574984f 0x51c16287eb05f1) (w 0x74c48f4ca18de2 0x3296439874e9947 0x1d4c35d8ca11946 0x22e433082c5014e)) (q (w 0x1bc43a286d7035a 0x329c64f8ca4994f 0xb1445c87451942 0x1aec36b81ad0cc2) (w 0x6b637880a70ea6 0xe5430c821318f1 0x12d2652c7451943 0xd7c2d784290552)))) (q (q (q (w 0x13445da874b02e6 0x31e436b84f30986 0x1d443a2842d194a 0x1bc405387530d76) (w 0x32963a1872f035a 0x209c279856b0aa5 0x266c63c856b8946 0xdd44a44ca78e16)) (q (w 0x115c13c8275078a 0x51c17c81170232 0x329c33088b9058a 0x1cbc3a28ca51942) (w 0x1c2437881ad085a 0x1aec36b86810e8e 0x1a4a08cc0a70ea6 0x1cbc17281ad986e))) (q (q (w 0x29c3a98119107a 0x1d3440384f4814f 0xdd60fe89b68233 0x1ffc56884c30af5) (w 0x15ee0818c60878b 0x1182349c43312dd 0x7c0f3847d034a 0x167c2c580c9002e)) (q (w 0x2a341108227146e 0x20f60be825d04c2 0x1d1416386930e85 0x1d343a987c303ea) (w 0x1fac3a987c303fa 0x1b5c053869d0de2 0x23e41a6849a9293 0x13e4230874308f2)))))) (q (q (q (q (q (w 0xe3c24d4c618a7e 0x3104064801f08f6 0x1d3c114887304c6 0x167c2c585ed18c2) (w 0x9d413d8a370b0e 0x1d1c4db82f903ee 0x5f429f82c70d02 0x89c07e82ac98c3)) (q (w 0x1b42c085790e86 0x79413c82750346 0x1d1c38487c303c2 0x32860be82c70d02) (w 0x53465082f51079 0x3182650c6810e8e 0x1cbc65089b703fa 0x1cba630c7490956))) (q (q (w 0x28dc020857900da 0x2aa415781e7044e 0x1d2c0d281e115b6 0x1a043a3870918c2) (w 0x31863a4817d058e 0x11e423e83470935 0x89c62082ac9943 0x7d40fe81189883)) (q (w 0x32963a989b70233 0x1c2c3a68807188d 0x9cc1c98c4788e6 0x18f439781190f86) (w 0x31842398ca5029a 0x9540f041198ea6 0x2dc2652cadb0f86 0x167c5b6845f0986)))) (q (q (q (w 0x7d40fe8a370e9a 0x2b6c5548229194a 0x1d1c08c874b034a 0x1d4c63084730d02) (w 0x1aec36b87451292 0x46637880a70d3a 0x9721e2c4630789 0x16044a4c27f02ea)) (q (w 0x329e41b874c98c3 0x25065b889410ac9 0x20fa654c46108f1 0x32ae0d1817b02ea) (w 0xb40ab80310271 0xd4424388b90682 0x2102016c0f308c6 0x1c243a180ff01fa))) (q (q (w 0x1982656c6810e8e 0xb04165830502ae 0x5ec0ba8cad055e 0x2aa40f181e703ea) (w 0x19845c188f2995b 0x1d1409d815702b6 0x87c1c1895c995f 0xa946304cb18556)) (q (w 0x1b407e85791962 0x1c24020872f0e86 0x1d1455486810e8e 0x2384022883e98c3) (w 0x7843a1817b02ea 0xabc160830503ea 0x1c246568c610562 0x31863a286810e8e))))) (q (q (q (q (w 0xd642e983b50845 0x148c29284bf0b02 0x3f42b485670986 0xa9c4a487430866) (w 0x13e434087470552 0x6943a581a10e8a 0x32b62198c0e876b 0x1d14156821f0e86)) (q (w 0x1d242318c0c9963 0xc140fa81e502fa 0x46435d8cb10582 0x6943a581a10ea6) (w 0x32c6053869d0dae 0x32b6156821f1959 0xb0415189710605 0x32c40ef8743195a))) (q (q (w 0x32bc63083b51963 0x1b5c053869d0d76 0x1d443a987450232 0x19841658a0a876b) (w 0x322505c74502ae 0x162c0f0825f02f6 0xc0c2c081f504e6 0x2aa415582c1060a)) (q (w 0x32ce219874298c3 0x31841538cb590aa 0x25243408747013a 0x1172630c2290e8a) (w 0x1604139859f08ea 0x69416082c90606 0x212463082b110e6 0x282c26685051292)))) (q (q (q (w 0xed43a78be50452 0x1aec34087470ea2 0x46436b80a70d3a 0x22e2164c7530e8a) (w 0x6c41f43b582ae 0x11f40f381e1033a 0x1d2422c817d08f2 0x145c261895315a2)) (q (w 0x25742b3856906b2 0x1d1c384843301fe 0xaac10f86bb0d02 0x85c4aa44758e86) (w 0x10cc447874d099b 0x11d43a587431172 0x10404a884088eb 0x78c12f817b02ea))) (q (q (w 0xc0c0fa827303c2 0x11d416082a5060a 0x1a043a387091552 0x19409c44758d76) (w 0x2e4630c1e51417 0x5f44aa826303ea 0x1d2c1e287491172 0x6840d282a70552)) (q (w 0x1aec07983b508ea 0x19c30c44758e8a 0x5ec0ba8215107e 0x25540fa81e103c6) (w 0xabc165866102ae 0x1a043a387090562 0xab41248566996f 0x198416584430792))))))) (q (q (q (q (q (q (w 0x32c4384813b02ae 0x1b5c35d8475196e 0xb2429f87530e8a 0x29c34e811909f2) (w 0xe6c2fa85688593 0x31fc22b84070806 0x110c3a387090956 0x69415543c98e8a)) (q (w 0x19841e4863c88eb 0x5740ab815b0c32 0xf2623a874b0276 0x79413180651931) (w 0x5ec0ba88408beb 0x7d42b385210bea 0x10cc07f80fd12aa 0x1d1c38487431172))) (q (q (w 0xf2407982290d02 0xf263a2874f0452 0xab263fc4c316d9 0xf263a782290792) (w 0xc143a682151909 0xb2c3308157099a 0x1b5c16483c90582 0x1d4c053869d0d76)) (q (w 0x2ee42e641198232 0xb26113883f0b0a 0xf26518883d05ed 0x1d345dcc4d109e5) (w 0x321617b81f503fa 0x1d1c3a887eb0791 0x1aec37887450d02 0xbdc482883c8793)))) (q (q (q (w 0x1d2c10f84749933 0x32de55c87fd1963 0x1554244847908b2 0x32e635d817d0a5e) (w 0x122465dcb290e99 0x79423d81f503fa 0x5c42c18017003e 0xaac131874b0346)) (q (w 0x32e43a7822908ea 0x3264139827904ea 0x1a043a387091882 0xf2435d817d0e8a) (w 0x464053869d0dae 0x13443ff43c98de2 0x79c0d081a50e96 0x5c42c880c9002e))) (q (q (w 0x7f40fb82210e9a 0x28c417b85af04c2 0x1b5c34087471882 0x464053869d0d76) (w 0x1aec36b8c9b0e8a 0x321425b874a9933 0x28dc024859f08be 0xaac1578221107e)) (q (w 0x1c2427c82f703b6 0x46436b86810e8e 0x1a7435d817502f6 0x76c17b4c85814e) (w 0x1d3c11482ab1937 0x1aec36b8c99190a 0x1fac3a480a70d3a 0x32661e486f10ea2))))) (q (q (q (q (w 0x7d40fe8b6d0e99 0x69425981e10986 0x32dc22c84630e96 0x32f626e832c996f) (w 0x1ffa65bccb70e91 0x6844ec874b09ae 0xaac2d1863d08ea 0x3214139827b04aa)) (q (w 0x1d2465b86bb0e16 0x1b5c053869d0232 0x140c1df8506990b 0x32de2ff845d077f) (w 0x32fe2c085870b3e 0x972660c27904ea 0x11d41558cc11936 0x1d1c642874f0452))) (q (q (w 0x1a7435d86d70d02 0x14fc08c855b014e 0x326e2318ab8990b 0x1bc41e48c851931) (w 0x24341e3852a8793 0x17fc41e84091092 0xa8c0f081f70b0e 0xb0c0be85af151a)) (q (w 0x32420488da907b 0x28dc179874d0b16 0x79c0f0801703fa 0x16bc13082270546) (w 0x321616186810e8e 0x118c28785d90905 0x133c0fe87be8bb3 0x12dc259836f008a)))) (q (q (q (w 0xa8c41f85d90e96 0x161c2fb8709043e 0x326616186810e8e 0x17641a8899b0251) (w 0x1984160870b08c6 0x1bc436b83c9058a 0x4a608c87eb0ea2 0x12dc15880490bb5)) (q (w 0x97c094874b034a 0x16042cf845f1932 0x5cc0bd817502e2 0x1d2416184f9190a) (w 0xf243a887eb107a 0x4642ad87450de2 0x1b5c35d80a70d3a 0x4a638487470d02))) (q (q (w 0xecc2c181a31925 0x140c283851b0132 0x28e425a43b38baa 0x160c0a68049151e) (w 0x69415880950192 0x167c2fb83b308ba 0x5c42c085870b22 0x97c546894902f6)) (q (w 0x20f4094874f0452 0x1aec34087470e12 0x4642ad80a70d3a 0x1b5c1e482c30e8a) (w 0x4a63f587510de2 0x7f44ec893d0c79 0x1344244874d0aa6 0xeec22c85bd08f2)))))) (q (q (q (q (q (w 0x2d2464f84470892 0x11cc3a2870b0a5e 0xf1c21345db82fa 0x264282852d0e86) (w 0x68c15380170b06 0x161c0f081e50bfe 0x98c13c82ef02e2 0x176c3a78229151a)) (q (w 0x1a043a3870902fa 0x198416182c10ab6 0x1d2a2edc53f058a 0xeec22c846316e2) (w 0x2d2464f84c3088e 0x330241ec7490a5e 0x8a412e82ef14f2 0x29e607f87429473))) (q (q (w 0x29e42c180fd0e85 0xefc22e81a50562 0x16042c3859f0bfe 0x28e40bd817502e2) (w 0x176c41e874f0452 0x156c34087470e12 0xb1433082c30582 0x1bc41e481290a7e)) (q (w 0x29c34e86bb0dae 0x5c16441298232 0x10434087470e12 0x9841398b908793) (w 0x79c0fa83c90bb7 0xf260be82af03c2 0x7d4244848b1975 0x5c00f81e508f6)))) (q (q (q (w 0x7940fa8b28907b 0x1224245801b0e9a 0x179c230847908fa 0xb2441e82611482) (w 0x1c243a583c90346 0xb260be86810e8e 0x3cc05c83b50271 0x7d42ed83b580ca)) (q (w 0xf2615781e103ce 0x20f442045db834a 0x97413181a304ee 0x1d1c38482ab1292) (w 0xb2241ec17d0d02 0x176c3a5883d0452 0x1d0a164c17d1882 0xaa451483590856))) (q (q (w 0x14541d283c90342 0x176c3a58463043e 0x2e421e4c2c90e92 0x9cc1da81e503ea) (w 0xab412e85db84c6 0x29e441f43c98792 0x1d1c3848cab055e 0x20f60ba817b0d02)) (q (w 0x130c24484ed0e99 0x118c3ff848310ca 0x1d2c0d081db1473 0x5cc41e84750556) (w 0xf2616487490792 0x176e11485db1519 0x5c422e851d0a05 0x9cc414483d8bca))))) (q (q (q (q (w 0x254330825f1723 0x5ec41e858301ea 0xaac4a481a30bb6 0x1d3c114887308ea) (w 0x1d1c38482c90792 0x1a7435d86d70d02 0x1d440948119014e 0x172c2fd852a8593)) (q (w 0x15242a684610802 0x85c59443c988f2 0x176e244848b0e9a 0x16f2620cc370c31) (w 0x87c5a487fd09b2 0x32e4139825d05ca 0x321635d817d08e6 0x186445c82e7186d))) (q (q (w 0xed40f281f503fe 0x22e6114887304c6 0x1aec0be8c850e9e 0x2d22642c4f70e9a) (w 0x11641728b710986 0x46464d8cb09927 0x3266053869d0dae 0x1d2c64c8c930ff9)) (q (w 0x4a464287491936 0x1b5c053869d0232 0xb943544c998592 0x116428185171963) (w 0x130c54d4cb98e96 0x76c65c84bd0906 0xaac0d088b902e6 0x1d3c11484750e96)))) (q (q (q (w 0x1b5c64287491932 0x1d34053869d0d76 0x4a408c82c909ee 0x88452083c88593) (w 0x5f423c84610bce 0x1a043a384ab0bb6 0x11321e4c4f90ab6 0x144c1be83cd124a)) (q (w 0x145c5c185750ae6 0x144e3a885490a9a 0x20fc2d68067040d 0x144c24584910b36) (w 0x1d1c3848261002e 0x1d440be82ed0d02 0x25dc0fa8221043e 0x7840fa83c90b7a))) (q (q (w 0x11cc16082a303ce 0x19e0be87450ea2 0x13e425585db1951 0xac41da81e6840f) (w 0x81c3a581a50793 0x9741318a410bce 0x1a043a3875100ce 0x2b411e406782fa)) (q (w 0x81e3fe850d015b 0x14bc5a484d90b7a 0x4a408c86d700ce 0x1aec23982c90582) (w 0xc0a033c0a70d3a 0x2a34248c27310ee 0x168419d45138582 0x6141c9839d0bde)))))))) (q (q (q (q (q (q (q (w 0x2ec147418588f6 0x12342ce8c350b6a 0x5f40f28017030a 0xf240d28a030496) (w 0x1d34546826304e6 0x8a4289853f09ee 0x1c240be80670e9e 0x1aec36b86810e8e)) (q (w 0x4642ad80a70d3a 0xb0409482ed0e8a 0x11421540678592 0x15240ce883f0e86) (w 0x143c28a8517074a 0x1a043a3870908c6 0x98400b81e1043e 0x29c34e81e70d76))) (q (q (w 0x145c64440bb8dae 0x130c0228573107e 0x3220c2cb71096e 0x145c2c880c99092) (w 0x116422f850f0bca 0x5c05d874b030a 0x7840fa897704c2 0x89c15282a303ce)) (q (w 0x1a043a38709043e 0x144c3a787510582 0x4a416480670e92 0x1aec053869d0e8a) (w 0x97205dc1190dae 0x4a435d80bb0922 0x26d205dc2c90582 0x15cc26787bf0a2e)))) (q (q (q (w 0x12dc261836f008a 0x167c2fb845f16e2 0x1d2c41f85810b0e 0x88415182550bb2) (w 0x1a043a38709043e 0x5cc3a482c10ab6 0x11627c817502f6 0x133a0c2c5330ae9)) (q (w 0x145c2fb854909ce 0xdbc02485730b0a 0x156c5b884b70986 0x2543df8585165a) (w 0x1a04384825f076a 0xb52113c2c114f2 0x15e4147c5b901ea 0xcee13b85810b3a))) (q (q (w 0xb43a58a79044e 0x1a043a387090562 0x13e43a482ed0ab6 0x76c51c874a805b) (w 0x11401681a1034a 0x5d40bd81730e92 0x160412880c8805b 0x25400285790b1e)) (q (w 0x1a043a38709182a 0x1c241588a790676 0xbb42ad86810e8e 0x161a022c74f0452) (w 0x117428285e70a3a 0x32641e83b30132 0x160c064849104bd 0x1140d281a3107a))))) (q (q (q (q (w 0x5d4016874f0452 0x1c243a880bb02f6 0x1aec36b86810e8e 0x1d1408c80a70d3a) (w 0x19c16482c10252 0x1ff4649874a805b 0x87c114874f1936 0x324c10340458d76)) (q (w 0x1b5c64d852f0e96 0x4a408c80a70d3a 0x2ee0338749005a 0x1ba064c5e7196d) (w 0x7941c983a1002e 0x3242c485870336 0x92c1e481a50346 0x1a043a3825d04c6))) (q (q (w 0x7d40ff8c40802f 0x161a037c3b503c6 0x2a42064c6810e8e 0xefc53c859d051e) (w 0x31f412580c90bfe 0x1a043a382b100de 0xb04176855b0d76 0x11427b874d0a7e)) (q (w 0x26460a406f8e92 0x11742f385850496 0x32fc12885030a0a 0x5d403781a50346) (w 0x2ec3a7801702f6 0x1a043a38709008a 0xb242ad86bb0dae 0x1a74033853f0e92)))) (q (q (q (w 0xb427b874d014e 0x5e3a281290232 0xb5407b80f50b05 0xb60b8859d0b72) (w 0x7c2022c4750e95 0x1e44b387c918e2 0x15a430c86610986 0x7d409d85a9028e)) (q (w 0x28c431e87c30a8a 0x5c3a286d7058e 0x2b6c5988a2a80cf 0x7d42d4821f0472) (w 0xd7c3e1854512ba 0x1b5c16380670e96 0x1d14219872f002e 0x15a2033c7510e86))) (q (q (w 0x1f0c0fa81fd194e 0x1d43e8406f858e 0x1ba04cc13911ce 0x19c34e87430866) (w 0x19e36b87530e8a 0x19c037ccb50e9d 0x1b5c3a982c70e8a 0x118c57d40678ea2)) (q (w 0x186464a8098814f 0x10cc2a2813b029e 0x344136821f0e86 0xb1c3a2801712c6) (w 0x18f413986d70ea6 0x1bc3a880670516 0x1d4c16387450ea2 0x73c25f40678dae)))))) (q (q (q (q (q (w 0x13844ea406f8386 0x7ba05dc4f309ea 0x32603d820d0362 0x10cc4db81f512dd) (w 0x1d4c16387450e86 0x26c11840f58dae 0x2ea07bc2af0556 0x3c4074821907ae)) (q (w 0x26408287d1006e 0x186414a80d112c6 0x5340a786610c7a 0x1c2c07a813b028e) (w 0x3d600b80670e8a 0x3d4094c5a50e99 0x7fe0828bdc81eb 0x232103c92113a5))) (q (q (w 0x2d72113c20b00c2 0x624539826b172a 0x10cc16382068463 0x19c3a987450e86) (w 0x4e2125c6f10dae 0x34403c896703fe 0x15a426184bc83ff 0x311c2338adb0342)) (q (w 0x1d1465986d7058e 0xa54068826d043e 0x1b5c1638045002e 0xa54068826d043e) (w 0x1944764045802e 0x1a741c98044851f 0x186414a872f03fe 0x5340a786610c7a)))) (q (q (q (w 0x3d4125813b028e 0x5c385875300ce 0x141a022c7450de2 0x2c4c022406788b6) (w 0x8e41dc40f58e9a 0x143c2d1850d148a 0x169407a41ff8a5e 0xd4c4cd40f58d3a)) (q (w 0x92e2d18c1d193e 0x134427982730a15 0xcee0e58bf28593 0x1d321d9c42d10d1) (w 0xb2613982c90f6e 0x219442685091225 0x1140ec81c30396 0xb245dc801701ea))) (q (q (w 0xb2607a80450de2 0x119c43281c517e5 0x2ee2164c0450592 0x2ee419d84d117b6) (w 0x1d32164c0450592 0xb263a282c915b2 0x1efc30c80690e5d 0x137c27981f50432)) (q (w 0x2694267433b8dae 0xe641ce8018876b 0x1c2419d874d03fa 0x5c12986810e8e) (w 0x1d2c36b87510e8a 0x12dc1b784ce8033 0xb2400c433b96e2 0x6607a80450de2))))) (q (q (q (q (w 0x13445a481cb1771 0x21940e18be88593 0xb2616484670793 0x2132248c1f51771) (w 0x5dc1da44e78a5e 0x2dc425b81e106de 0xb0c273874f08b6 0x1a043a382fb0582)) (q (w 0x1b5c0d284e50ab6 0xed613982f882ef 0x133a0ffc01703fe 0x12dc2c3836f0bee) (w 0x116c23a822516e2 0x1a043a381ff0e9e 0x1b5c0d284e50ab6 0xcea0ffc17703ee))) (q (q (w 0x139c2fb874f08b6 0x7fc16082c30b0e 0x16f40d2817703ee 0x1d1c3a482c90e96) (w 0x13942ad86d70d02 0x7fe26f893a82ef 0x11400c812902ee 0x7c200cc0f50de2)) (q (w 0x1f440c380f58416 0x1e44b38139020a 0x1344471412981a2 0xb263978c7902ef) (w 0x4e407988970561 0x1efc0f0806502e6 0x2294057433b834a 0x87c07980990162)))) (q (q (q (w 0xcec1798475055e 0x18640a386610276 0x53431e80d1029e 0x1b5c0d28745002e) (w 0x21f44cf40af8d3a 0x266c4ba832c86df 0xdbc64380f309ba 0x7f4179874d055e)) (q (w 0x694057833b03ea 0x1b5c38582c90e96 0x4a434e82e901a2 0x53431e814f0c32) (w 0x5c09d81470cc2 0x10442ac40af8e8a 0x12da094c2950942 0x2bc00c42c988b6))) (q (q (w 0x328200cc0450de2 0x21d2057c5870bda 0x24ac00c44e786be 0x16261728bfe8a27) (w 0x164633785190ce5 0x166e38185af0d99 0x19522d4cac70e05 0x131c46b45ad84fa)) (q (w 0x115c1fb8bd28b6b 0x176e09d882b0bb3 0x8ca2f7c8f90d79 0x10cc3b042338b66) (w 0x9e40b845b38f36 0x26ba2fbc2f904ea 0xcbc24247c98376 0x176e0a985da907b))))))) (q (q (q (q (q (q (w 0x54c41fc82b08ad 0x31ea424c3f70276 0x2124313487588c6 0xfdc47c45db8bb6) (w 0x21de41b87929093 0xaea44bc583147d 0x22e60e988a58392 0x238e19a8b770f19)) (q (w 0x23222edc1590bb5 0x1db2476c6f50fe2 0x23b44a5823710aa 0x1994168812d1056) (w 0x1dbc37a813b02a6 0x8ca2edc5db0ee2 0x1722119c16d0136 0xfd41f78c6518ce))) (q (q (w 0x9e410082fc91db 0x171c62f85f68403 0xfbc1cd82010b92 0xb4a2fbc8f907ea) (w 0xb7415c492197f2 0x136e26d84be924b 0x197a4bac3930f21 0xb44103497785a2)) (q (w 0x26be1c98788934b 0x15624dac33510ad 0x115c1c983ed1002 0x280e1c9880093ab) (w 0x155a518c2d11919 0x110c3314a3993b2 0x72c5b64a419102 0x5645d74a7983a6)))) (q (q (q (w 0x2b1e22182069537 0x2b6616881591765 0x2b6409d8a41040d 0x2b6602381e69483) (w 0x176c0a98a411535 0x176c0ac8b068bb7 0x27464e885048bb7 0x290612f827307ce)) (q (w 0xec254dc1fb05f5 0x19941688a9b162e 0x4ec0988153025a 0x176c30e87710dea) (w 0x142424145db82b2 0xfdc3134b2d98e6 0x2eba2ecc5d908ae 0x2d762ec8bb30886))) (q (q (w 0x2f4e361849d0d8d 0x22d25edc3570075 0x1892329c6530386 0x2cb25eec73d072a) (w 0x56c2ed4b2d893a 0x2fe61fc86348bb7 0x2d1e22b8433168d 0x30d622b8395170d)) (q (w 0x15541e983530829 0x10cc2b34c418aae 0x319e10581ee988f 0xe4c3a04c71835e) (w 0x18c2642c79518fb 0x18d2512c851144a 0x18d2428c8511122 0xfe4315864f134a))))) (q (q (q (q (w 0x269647c863e9123 0x30d2644c3f911f1 0x55431f86070866 0x176c09d83f90c9e) (w 0x15641ea853a986b 0x2cea1eac49d18e6 0x554560cac111f2 0x2eba61acc350276)) (q (w 0x115a61acc3502aa 0x4ec61a882b1122 0x2b045d748918bb6 0x20fc09d8b8302aa) (w 0x176c4488b830276 0x327c5438b489123 0x2b0610c8be8950f 0x266c19684dd0aed))) (q (q (w 0x156429a84a309bb 0x286c15d4c358aae 0x2dce2688b729437 0x32363c984d10f19) (w 0x27925fac2df17e9 0xcd45bb49e58392 0x26fa64ac17d1927 0xb7c4524c9985be)) (q (w 0x70c2798b34914b 0x186a653c2df0576 0x22946534ca99536 0x7ec03481e2994f) (w 0x32de1d68944996b 0x18243128621086a 0x2ee43ce4cb99536 0x176a65dc2fb03ea)))) (q (q (q (w 0x329e0ac812d194e 0x1da42168cb70ed9 0x326445285771692 0x1d543998cbf85be) (w 0x329e2ed812d194e 0x70c660c5350175 0x330e16f82bb109a 0x2eca662c2df17dd)) (q (w 0x313a2ecc5d9086a 0x1cfc30b8cc783f6 0x176459d4cc98d72 0x33261d885d99992) (w 0x332e313827d0c19 0x333617d82f903f6 0x1872583ccc9160d 0x1bd43b786bf198e))) (q (q (w 0x4ec0a98159160e 0x1e4a583cca70762 0x21bc22b4ca78726 0x330c59a4cc98a96) (w 0x15dc29a844d0646 0xb7c15d88a50f96 0x7ec03481e49987 0x1bd4399861d199f)) (q (w 0x9bc0b983b11986 0x54c096812f02b2 0x330e58385db052a 0x14da654ccb91951) (w 0xb7c15c8237114a 0x2c1c2ed812d114b 0x324c30145db9986 0x1e12583c5e30bc2)))))) (q (q (q (q (q (w 0x2b12471c79711c6 0x10cc30d4c9389a2 0x176c5ab4cb98c52 0xe0c47045db82b2) (w 0x19b416887949987 0x334e2e38a3e99a3 0x10f6220843d0b91 0xc3c38689450e35)) (q (w 0xb3616685868883 0x28fa66ac38b0b8d 0x118c5744cd78836 0x2742bc4cd9846e) (w 0x1ac1c184290846 0x17dc36c4cdb80da 0x1b4436e860f0dd2 0x17de35886db0cf2))) (q (q (w 0x20ac40a8207175d 0x2a6a66ec13b02a6 0x33743b8861d058e 0x17de00c813b0bee) (w 0x7ec17d82c51761 0x32ec2978ca89763 0x185c162843513a6 0xec45d886090c36)) (q (w 0x17dc587813b02a6 0x17de2ed83b10032 0x17dc30e81fb1895 0x17de2ed83b1161e) (w 0x20543a08ac70cbd 0x23f61f788fc958f 0x17da5d8c4591369 0x331c3b745f782b2)))) (q (q (q (w 0x4ec0a985d90c3a 0x195451d86bc8bb3 0x176435f87ef02a6 0x17dc2ed80190762) (w 0x17660ac8aed02b2 0x2eda2fbc5db15bd 0x127450486df02e6 0xa542ac85a30912)) (q (w 0x17de0ac85f695db 0x92c20783190775 0xab2625c5a30a5e 0x6941584ca9843e) (w 0x337634f8b289977 0x20645a484d10cd5 0x2fba40cc2c1058a 0xb145d94cdf85d2))) (q (q (w 0x1cc407d865e99c3 0x338667082fa99c7 0x186c16280fb0559 0x87c67081fb0c12) (w 0x4ec0a9812f04da 0xec42ec85f7052a 0x5cc66745f782b2 0x564399826f0c3a)) (q (w 0xec414a85f7025e 0xfdc51d45d98bb2 0x333e1778cc88bef 0x3386238846d0a8d) (w 0x54c32f8a3b0e61 0x186a672c73f07ee 0xe5431386090bee 0x642ec8ce502a6))))) (q (q (q (q (w 0xbe22ecc1590bb6 0x115c1c7843d13f2 0x18741628a9a887b 0x1b6c0a981590cca) (w 0x176c1d8813b0bb2 0x9cc13745d995e6 0x176e0f282fd02e6 0x17de218842f0b8d)) (q (w 0x17724fcc49d0ab1 0x8dc4e28c7b0fee 0x1dfc4d885e095e7 0x339e0d081e699cb) (w 0x1b1c3628b7308ad 0x9cc6644b738fde 0x33ae4f28bf499d3 0x33b618c83130901))) (q (q (w 0x326c677c1b713cd 0x4c01b808699e3 0xaec52981b50386 0x2a1a043c2dd00c2) (w 0x10a2543c5a3081e 0x2812679c43106da 0x31cc2ac84110f4a 0x10d43374cf5893a)) (q (w 0x33e60da82ba99ef 0x334267dc061024d 0x12f2668c2f90f6e 0x2da67ec8b9036e) (w 0x2de07880e907ae 0x230a67cc2dd19f1 0x317c6324cff87ee 0x9bc01280b698cb)))) (q (w 0x1b3205bc0d3127e 0x130438e493f91f2 0x2632680c319062a 0x27645b5498d8432) (w 0x2c452a84491336 0x52ac06105d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(11,12483739734),(12,12886425686),(22,168796670681530297930579578663081989070854),(25,1044962122311057582),(30,128103306305670),(34,138551351525462),(37,6494024117452704669832),(38,7158183480145401471146),(42,15772434619),(43,129758144512204),(51,517972787932577842),(55,15772238001),(67,4929105910945784372803158058082446),(76,48362715070893085688995926),(81,846779546229465235),(83,1094503917570801798),(86,116010960470195),(87,2434166482140530021328044186452002),(91,6789226065828324253831),(93,1121528812595069104),(100,16174669963),(122,96218408689806),(123,282280554316432100969234645032),(140,138550948839510),(142,14832328853),(148,1121523314298642585),(184,1819509228529057826),(187,139104396075153),(193,10846928735012546469894),(194,1139544311153205436),(202,14905419600110645731362),(204,891353100192596835057327996998),(212,481939041164943371),(213,19949416053143155257720838),(214,869298093987381327),(252,544997684566941737),(255,139104932995303),(256,292764215100571665),(257,18777373889419200718953653516160606242),(259,75260244393928839265746976),(275,788217906257338510),(279,14757656497436332810258),(280,8523269561548874842287),(281,282270278373146871828672757766),(287,136905372541104),(293,76473745663655377353769117),(294,2028448957264014187374390848798741),(327,87970996772879),(356,517972787932512298),(358,123616354697178088592392221),(399,12064621030353373036610),(402,138555110088899),(413,55314259881071643736801327),(414,98531217830747915955060808),(415,15436677319),(416,13423403142),(424,127008761258150),(426,55616491349509745386061958),(434,12175328513094859710474),(435,15705145547),(436,13691871370),(439,76473450484245341977149597),(442,4612194960923368480800),(444,129207784546474),(469,2332724719933924086383570313297926),(472,1425454),(473,1139544862318485597),(474,101709188136992),(475,102158438020457321854566470),(476,14228807826),(477,134156727894228),(479,112434676557185976996626482),(482,73450914551734946742902844),(484,139104396075234),(487,133605831123122),(490,623997044324473747073897259187),(517,869298093920854161),(523,16644776088),(524,20605488388510002600252167781001789506),(525,122407429021691294494851138),(526,132506990739645),(542,1349331213576545571999998492754858910251483165),(544,128649035112515),(546,2515266406971510306941989988876316),(558,194620672491619),(559,194621209362531),(560,194621209395299),(562,134156727779427),(563,16242229475),(564,16242262243),(570,481918149437308975),(583,299613227610234533880162320418),(584,139104396075057),(585,20106865608529699711243525526577807394),(587,13282160193960348811304),(588,297137347494842340577020018722),(589,13282196226605859799080),(595,1117025214578606280),(599,37782879880570133077647386),(613,277331515939669825596508405794),(614,132504104468637),(615,1639378441600868428),(617,132506923409584),(621,129206375235754),(622,76473450376141908490027165),(627,3984978655114472939567),(629,4464621020978478514208),(635,139104932995265),(637,836885249695074570996701364298),(645,97311141593120),(649,837757502158413910),(659,13724936103172250681428),(660,13724918087124272185396),(661,13724936101522781667380),(662,13724936103172250435636),(667,1139547061408858300),(669,9298262511619103187123),(674,37783396411922745173442592),(679,9335174030110165246157),(693,9335174030110232223920),(695,136355885326525),(700,14351864145614343323654),(701,86322065752150),(702,14499438098204019736582),(703,14647012050793696149510),(704,1747451634491129890),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665910306),(708,139101174235281),(709,3186967),(712,9298248970029465772060),(714,3350811),(715,3318049),(716,1769969632627982370),(717,76169411005169252497244198),(718,1805998429646946338),(719,3187043),(720,3187015),(721,1139547611231617208),(722,925782),(723,3350823),(724,9298023757610289201184),(725,1062949579429642294),(726,6715317470896962609180),(727,544971292731129894),(728,75264524642109967362801817),(729,1135043453593067613),(730,170159296362377244315313933044409096552454),(733,3350845),(734,15705358563),(735,2028471242602572963435951522136070),(736,3252579),(737,14647165200672710262850),(738,112736502093638123588747330),(739,14942313105852063088706),(740,15052993570294320398402),(741,3285347),(742,544992186337779753),(743,3187019),(745,3187027),(746,3318099),(748,105564794527897),(749,55313890563351764820819982),(750,124804368777350),(751,3285357),(752,1035908187906162790),(753,1089951383434608754),(759,6715177846115918069792),(761,1080944184179867760),(762,48362714629485340047826982),(763,122407429021696243102449730),(764,702641815480746012),(768,1116972981198831736),(769,1053922586415644778),(770,657604719695413264),(773,132506721984657),(778,122408203798455938494070850),(809,106115422945434),(814,391843957598208019),(826,563013181447299101),(841,8892123345788408127548),(844,9335174029561080512725),(845,95667176087598),(847,9187564044322335940742),(849,6493974576207536177288),(850,98410049232934),(851,112434676557185976996888658),(852,139104597401788),(855,76473745663678468708729019),(914,562999985160208413),(974,1080959577744744497),(975,136347495833697),(976,16644964472),(977,1117019159009239136),(978,1094503917638443208),(979,544999334170386520),(980,1080990364070625377),(981,106115422945458),(982,247613398103517356856889901090),(983,15839617219),(984,1058448728514674830),(985,463901001410535466),(986,828762948495417479),(987,508942495779250208),(988,1080949679992873053),(989,8855139778499468304443),(990,6752310054181652938822),(991,481917598943272974),(992,8965991420966902775942),(993,562985691509096496),(994,109962371203209),(995,8560077448862814265434),(996,846779546028187787),(997,16980541611),(998,132506990739601),(999,1139547611231568050),(1000,80273610948694),(1001,80273610948698),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,837749804301860922),(1006,12953518240),(1007,130305081442464),(1008,139102986444960),(1009,1040432131049119914),(1010,819735405792378934),(1011,106115489980576),(1012,139101174358176),(1013,1116998272918667321),(1014,1040432131183337622),(1015,136351656386614),(1016,1116998272918749241),(1017,7121294494496553648182),(1018,14315123807345938333762),(1019,103366643826827),(1020,136347227299896),(1021,102814740168794),(1022,1139547611231699122),(1023,1094504467595583658),(1024,9298280537558256320614),(1025,517964540790104090),(1026,1139547611231748312),(1027,1121524407836917846),(1028,139104395829424),(1029,139104395731104),(1030,1044962120432017583),(1031,1040432130981970062),(1032,1035891143059628115),(1033,1089997560506671187),(1034,1134992872366907451),(1035,562985690770702365),(1036,42041886283432593488581453538317017147),(1037,15503745190),(1038,544997684231585830),(1039,80273610948686),(1040,1053905541636317280),(1041,102816686727315),(1042,842274297670213779),(1043,132505715417264),(1044,139101174431901),(1045,16912711773),(1046,15772238013),(1047,16174678121),(1048,1085464275340427320),(1049,4612167953619255418909),(1050,292764765259038737),(1051,16174678125),(1052,132502963200105),(1053,103366642786347),(1054,127558852329543),(1055,1134992874514612256),(1056,247607957051741242705001398278),(1057,2170465435547780508135207559380998),(1058,128101225758776),(1059,544998782736703544),(1060,4612231007314721300512),(1061,16175169585),(1062,139104597450940),(1063,55616491363022193669849224),(1064,1116998270905163831),(1065,7158160955549590634634),(1066,563016481593065532),(1067,463924642386993199),(1068,6272586602632224104499),(1069,1116981224716836919),(1070,131947838431249),(1071,129207784038539),(1072,16106922001),(1073,544997684231733304),(1074,1139543212648317098),(1075,139102985822269),(1076,1139544862318485724),(1077,78618302996522),(1078,139102986403957),(1079,139100838338653),(1080,12685009038),(1081,517946946456313882),(1082,1094503917570900114),(1083,1116989472665108589),(1084,139102986403949),(1085,139102985756733),(1086,132506990731465),(1087,16175136817),(1088,1134992874514653275),(1089,282280555275775397087943393307),(1090,134702590533720),(1091,9187577545770603921478),(1092,128101225529400),(1093,1044940678478299200),(1094,91812979466262),(1095,563012083009683516),(1096,9298023807093211668567),(1097,7084252354570109820987),(1098,121510599155912),(1099,16616688747293212372292601787174699014),(1100,9298280542513911234761),(1101,544999332425170969),(1102,4612231017210057261081),(1103,102814672379947),(1104,9187577558973267247304),(1105,129204361674891),(1106,1139547057717436570),(1107,684627416971264024),(1108,106115221422129),(1109,9150454358654328242328),(1110,134156727500899),(1111,1094477526070509718),(1112,136905573728361),(1113,1094477526070542490),(1114,106115422830746),(1115,9335137998014409965762),(1116,15906332826),(1117,14564253830),(1118,133605831188693),(1119,110016824881923523581935690),(1120,1094498968359362743),(1121,563016481593032760),(1122,563003285842837578),(1123,2028466290842674116885172300431366),(1124,562985691307573277),(1125,4243192534800615694363),(1126,1103514415695601752),(1127,100063276326966),(1128,563012083009732682),(1129,136905372786864),(1130,869298094524833945),(1131,2028466291749516060052333485178886),(1132,1085434036555808817),(1133,8891875627465789669401),(1134,8523269556600267137170),(1135,8596975459854200217740),(1136,563003285842771994),(1137,614091408131747421801937494054),(1138,693638465322098830),(1139,693638465322098827),(1140,657604719695413345),(1141,396364601266618375),(1142,1010196855268828299875035308098),(1143,123314123386402266375880770),(1144,463919145969901590),(1145,563003285641101341),(1146,133605830336595),(1147,16175161489),(1148,563003285842886688),(1149,869297544769020057),(1150,1010189298781429888547600007234),(1151,1085473625686147217),(1152,436899196600328218),(1153,517972787999858726),(1154,436884902009831449),(1155,73450914385104509913620614),(1156,87970459901975),(1157,544983387359035417),(1158,436899747295928345),(1159,1121530462130856089),(1160,126455515504777),(1161,1035929081647349934),(1162,544997684231815238),(1163,8891812585319558627398),(1164,1044962122311205058),(1165,1040441478105342051),(1166,1121530463808970968),(1167,1139547611231781084),(1168,307039355139028688265290203164),(1169,124801549918278),(1170,102816283861146),(1171,7158178974896976429231),(1172,436896998114123801),(1173,106113610784913),(1174,1139543762806857929),(1175,414381199000723527),(1176,1139547061341741273),(1177,129758143471691),(1178,106115422896285),(1179,132506990280809),(1180,98410049232918),(1181,136905372827879),(1182,436884901674221593),(1183,76169041687463665823301664),(1184,601692660903840130614291816495),(1185,292766415130460189),(1186,481935743771099215),(1187,132505983885488),(1188,544965794837422121),(1189,12550815898),(1190,1121502422705299616),(1191,103366643826845),(1192,9187573055923462799573),(1193,1094504467595583690),(1194,106114684551325),(1195,134156726853715),(1196,130307362480202),(1197,15089909585234358575138),(1198,73448811145482248806547516),(1199,102265051635847),(1200,85218258731082),(1201,133603012305043),(1202,97311141625888),(1203,720662262310920334),(1204,396364601266192399),(1205,869290945887281238),(1206,106115489857593),(1207,1085464275608895548),(1208,101708516966438),(1209,98414076256338),(1210,1090003058870198351),(1211,702630266581557309),(1212,20771621605574722358532351492748804162),(1213,837758051645251642),(1214,16617195862012337906097615151594356742),(1215,14462751814677760114728),(1216,277330306866276256178634031138),(1217,9297942706013082640430),(1218,2535581007851665260734022372622370),(1219,106115422879904),(1220,132504104689824),(1221,16980541660),(1222,132506923630737),(1223,136903694680181),(1224,9187451394952519974969),(1225,103366643630131),(1226,8966180598543021744322),(1227,139103993299101),(1228,436899747295928349),(1229,1139532215182966941),(1230,112434676561689027271131220),(1231,9335115460773275992221),(1232,124802287943730),(1233,139104396083420),(1234,5608373201693344792600),(1235,136128068501605072126751667837006543773702),(1236,8929066404872709161106),(1237,1121529913046376658),(1238,16644776141),(1239,1080992560543703119),(1240,1058449279075721355),(1241,101167351947411),(1242,3800470679781707800623),(1243,562985691509030944),(1244,463919145969926223),(1245,16174817440),(1246,15772180667),(1247,129205234262170),(1248,129205569806490),(1249,16617195862012337906097615703833329682),(1250,1094477526137757831),(1251,76472675203001665288863776),(1252,4243215057748501389391),(1253,1121502422705299632),(1254,8929061901822569136274),(1255,1089998115900416135),(1256,9187307274266684833842),(1257,75264634719018382139031584),(1258,5111783769874948020435323573624864),(1259,1044962122311344322),(1260,1121515617918664857),(1261,1121502421899804825),(1262,1121502422705111193),(1263,1121523865061171353),(1264,562985691509096480),(1265,139103993299131),(1266,8929291588153753649331),(1267,1089974476467519658),(1268,842273746773524627),(1269,129758144053347),(1270,132506722082961),(1271,75264524642054431891218464),(1272,106115489988765),(1273,1094478076094898330),(1274,1094477525197996179),(1275,13060808273374600577066),(1276,1121528813870317752),(1277,517963990832963606),(1278,517963990832963654),(1279,16980517057),(1280,139104597016753),(1281,76171514163677235107340367),(1282,138554908754137),(1283,9298280542513307263160),(1284,1089973376754573478),(1285,87971266215951),(1286,124801549918246),(1287,414381199000559645),(1288,100065222598710),(1289,846779546028163211),(1290,100063142223926),(1291,1115162498626680012456213617927265916492685338),(1292,819741454247182390),(1293,6936818029510726639630),(1294,1080963972637048849),(1295,100063142076470),(1296,16107618358),(1297,1080963972637253686),(1298,1116992773347090489),(1299,1058448728716075162),(1300,1094503917571096746),(1301,96768768458795),(1302,131953609941046),(1303,1058448728715903115),(1304,20771621605571397517263399295761227802),(1305,170161290062386623195773580339346078449696),(1306,563000535318700064),(1307,117269494144196338226946082),(1308,9187577539179641766041),(1309,436899197540114461),(1310,292766414929133593),(1311,122105197422654854925770786),(1312,75259875414005870571700246),(1313,1099011913969713298),(1314,133605831155925),(1315,792729752825897095),(1316,563016481593163864),(1317,132502896590990),(1318,14564352146),(1319,11745411214),(1320,129207784259722),(1321,1094478076094660755),(1322,5132066182502242653197920573218961),(1323,106115221553297),(1324,873801694353686703),(1325,16175169725),(1326,990879889489084564),(1327,17780452848007418070235588965379039238),(1328,96218677100583),(1329,522480785270726711),(1330,16175169711),(1331,9664602208),(1332,96216864923744),(1333,873796744135131270),(1334,8966135548799832473746),(1335,79172421288015),(1336,8929066404873044705419),(1337,1040432681274695830),(1338,8523413684433464967302),(1339,684600475714592801),(1340,136905372786877),(1341,292766414593564689),(1342,65289853522526062886723734),(1343,124801751007274),(1344,15772434634),(1345,1040450824424702118),(1346,69518621698681120282239015),(1347,76473745663652078550220953),(1348,4280162589091381600311),(1349,136904767873113),(1350,517946396499173414),(1351,4169256924873861890073),(1352,3652689535766555082758),(1353,132504104689848),(1354,2213875028714240466983),(1355,18136064262251954406039599),(1356,127008760782983),(1357,292766964282294289),(1358,100615448510550),(1359,100065759912075),(1360,9335043396576328892458),(1361,94017841135663),(1362,873799495061913738),(1363,1098993769745629280),(1364,562982392705753130),(1365,84122774093914),(1366,139102986543292),(1367,100615380688935),(1368,1053905541636317274),(1369,522480785875066930),(1370,136905372827849),(1371,1139547611231699156),(1372,9335174031210683580598),(1373,105560700362816),(1374,16107700288),(1375,131954280882240),(1376,16980517009),(1377,463901001410535438),(1378,1080969470195392576),(1379,623997041187923712261835153440),(1380,8670987644720930898090),(1381,702630267789516861),(1382,1058442681200525451),(1383,132506923581610),(1384,1099011915513610422),(1385,69823804929912089393676462),(1386,463918595677175822),(1387,8855473044873370222606),(1388,211690075019395083),(1389,562985691509047338),(1390,132502896590993),(1391,102264245854266),(1392,103366643761291),(1393,1139547061408850107),(1394,105562780868672),(1395,824256600088977543),(1396,1135043461848514738),(1397,864787345521631296),(1398,42041886283441661539343981893988769850),(1399,16174678187),(1400,1085474174569595026),(1401,8965964399369474465938),(1402,105561237168192),(1403,864793943195304000),(1404,864770299802542144),(1405,127008760971398),(1406,127008760971407),(1407,96218744406158),(1408,1058470169796821162),(1409,1094503917571063974),(1410,1035933472713662528),(1411,4908922549540711499245010031337510),(1412,105560029061184),(1413,127008760971335),(1414,1139543759182545066),(1415,12483428410),(1416,133048558166033),(1417,16980517039),(1418,139103993348271),(1419,102816082509966),(1420,85221144526906),(1421,85769491062812),(1422,131951865110556),(1423,131947905630287),(1424,16106922074),(1425,1116976276981891161),(1426,837755298839748666),(1427,6715317457704702402614),(1428,1139543212648366256),(1429,1035927981665935530),(1430,75264598474125005106340006),(1431,309521584144385946649568280610),(1432,96217066496016),(1433,131954281029696),(1434,16107307105),(1435,8929070911221920907410),(1436,1053921484756230223),(1437,79171347497039),(1438,9664471130),(1439,1044935180920160310),(1440,83570467807256),(1441,136349106503777),(1442,138548934877277),(1443,563003285641101329),(1444,1139547611231781052),(1445,2028466291749516073564784185065478),(1446,842261101517365390),(1447,1058470169796796554),(1448,131951059796047),(1449,16107307104),(1450,132504641470601),(1451,1179734),(1452,1966224),(1453,131954348794031),(1454,76171476923422911161360416),(1455,132506923581615),(1456,1121530463741853880),(1457,15906234534),(1458,544997684567400496),(1459,4464621031976145002543),(1460,134705611301043),(1462,1121528814205984944),(1463,481935743771074586),(1464,486447590205251631),(1465,5132063704809586807066844920725536),(1466,1974461),(1467,517972787932479526),(1468,414381198463688733),(1469,16174784688),(1470,10201538649),(1471,136349643120727),(1472,1121502422637977753),(1473,16644243545),(1474,9298212923638247186507),(1475,83569393999950),(1476,1053925882802675799),(1477,1089954680358510679),(1478,1080947479962837016),(1479,1080947483117035607),(1480,139101174210617),(1481,139101174431919),(1482,96768768655499),(1483,103366643802251),(1484,436899197607362634),(1485,84122774093878),(1486,37783396497493888617611329),(1487,1139539913106628796),(1488,436899196600295450),(1489,132506923163790),(1490,563003285641371677),(1491,292766414593589277),(1492,73146875099735434166681735),(1493,9335119983613550919734),(1494,9150454358654328373400),(1495,138548129792097),(1496,8375285728059813453871),(1497,85771571437596),(1498,130303940485286),(1499,468430991934480422),(1500,139104396075184),(1501,132506923171945),(1502,132502963740814),(1503,63228026183758),(1504,8929260061856313491623),(1505,1135033558256771143),(1506,75264635363083714307678358),(1507,133602945056915),(1508,73449327915567977048694848),(1509,7084252339176946802713),(1510,1117024664487215270),(1511,873798943158386822),(1512,16107561103),(1513,9187527987483609186358),(1514,792729752423243918),(1515,792729752423284875),(1516,134156727894237),(1517,128102769434758),(1518,133050571571297),(1519,9150675058121249792105),(1520,63228361768982),(1521,133047350132758),(1522,1135040155125456982),(1523,481939042305957930),(1524,16980517040),(1525,129204428857510),(1526,16174669995),(1527,139104395952316),(1528,522480785270988887),(1529,1139547061408899260),(1530,139104127246514),(1531,106115422945455),(1532,7084234324780115484736),(1533,4464630041924447559750),(1534,544999334170386488),(1535,106115489857681),(1536,102815746990234),(1537,1094478076094898346),(1538,123314603015258981706301506),(1539,1139547609755197624),(1540,101167351849095),(1541,1139547061408465073),(1542,129207784317098),(1543,73448811145479500027363354),(1544,9298280544163245916344),(1545,1135044011537268920),(1546,517946396499173398),(1547,824242304827080728),(1548,9187564043226314096814),(1549,139104395731128),(1550,1139547611231748280),(1551,8486340006664909479994),(1552,7181434955),(1553,4243215040154167599151),(1554,69520392784293677801554054),(1555,435807788576083382161075789874),(1556,468430990793433135),(1557,544988887400054809),(1558,8928908745346887942176),(1559,702641815480746077),(1560,684626314707345437),(1561,9150620988537844391975),(1562,626472924402976957477844091037),(1563,106115489988753),(1564,96218677297287),(1565,1094503914685292727),(1566,508942496047685664),(1567,265742617134940179),(1568,1121530462466408600),(1569,1819518574713430050),(1570,623985859804967667872587481233),(1571,563013731606028348),(1572,5755816532299695390737),(1573,76473745663652078550229145),(1574,102266796662923),(1575,544971292731113504),(1576,869298093920878737),(1577,56826413437437686773571754),(1578,130307631538351),(1579,130302866497678),(1580,6936696433977169379421),(1581,720660613043437703),(1582,122408351372412926619615298),(1583,123617277192009961460531234),(1584,5903651740396265267238),(1585,37783101309056310873382960),(1586,20771215915288153484462613428554760226),(1587,96218677125262),(1588,1040432681274515591),(1589,837770698042949747),(1590,66528238829641),(1591,468430992672481327),(1592,102816082436238),(1593,1121530463808970936),(1594,16175161519),(1595,136905372786797),(1596,131947905597519),(1597,133605830836370),(1598,138546787524705),(1599,1121528813869989997),(1600,91812912316438),(1601,9187527943502137311311),(1602,138554572243041),(1603,132506654941360),(1604,4612122917624860639257),(1605,1116976276981907488),(1606,9335169524304802873450),(1607,436899197137412125),(1608,96768768688143),(1609,76473302905767705686171712),(1610,34760565381070958293868591),(1611,66498926925102680015872140),(1612,139103993028762),(1613,9335174031210683621558),(1614,47283362340893),(1615,1139547611231649980),(1616,108807751488354105707266086),(1617,1139547611231649981),(1618,37781330205429361757511722),(1619,1117024657037074511),(1620,98410317701146),(1621,2028404386284037923464322595741730),(1622,73446855664506345412321306),(1623,1116998821265514582),(1624,139104597401793),(1625,68725987057750),(1626,355820107844632593),(1627,4243233072696968011855),(1628,1134986277444886544),(1629,481917599077490714),(1630,9335137999113586016450),(1631,626472922410449320457735430223),(1632,9335174032310597599408),(1633,4612122917624323719183),(1634,139104395952315),(1635,4464404830053214715921),(1636,76471494611385897223389216),(1637,9150404794861318774800),(1638,74960116079503923604742176),(1639,5131915131752229028287354264494112),(1640,76171181775474298347446304),(1641,16617053857906804223007045228454862882),(1642,122407429021691294494818370),(1643,136129065361742301695282042986566703767586),(1644,76171477315286115515064503),(1645,963145159215540232415275663375),(1646,626472924403062515974219817094),(1647,139104395952285),(1648,8121000024),(1649,85767141941275),(1650,569509244484586243007020089446),(1651,94011398602766),(1652,76471494899629468118876192),(1653,9335142502711602667702),(1654,15571148995),(1655,1090000315057922230),(1656,76473745627646921299943606),(1657,53332421484570),(1658,76171514199767063679402137),(1659,8928926755895965884507),(1660,102814874550411),(1661,8117414157133615939729),(1662,129207784399002),(1663,4612231017210728603704),(1664,13087621226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15625b5c2e919f5 0x128e4ec832d0946 0x29d43f28a85160d 0x4418a8a8114da) (w 0x2c18b8313001e 0xcb218ac3b10632 0x9a407847e58166 0xcb409483571226)) (q (w 0x27642ac85570a6a 0x11245564129852a 0x92c5044a8585d2 0xa541748a850252) (w 0x1b6442486e6955b 0xa240b84d038dd2 0x1c7c44b4d05850a 0x1aba44bc1fd0eee))) (q (q (w 0x228434c832709b2 0x1e443c4852f1936 0xb7c61d46998f2a 0x321c65e836e8d5f) (w 0x151621985449143 0x1e0265ec8d30f0d 0xba45a44d079936 0x20dc2584d0989b2)) (q (w 0xb041798a1a9a17 0x7f4469876a9a1b 0x33463d4d0f83ea 0x21bc21340cd84da) (w 0x75a437c3ad0a0a 0x14ec2ab4d1189aa 0x344e3f887c28a77 0x210a68ac9950aed)))) (q (q (q (w 0x345e13c82750186 0x78410f825d04c6 0x1d642de817d18f6 0x1d6c38687570e86) (w 0x198c0a38a309a33 0x1c340798107168a 0x2cb43ae4a318ec6 0x9cc0b98d190726)) (q (w 0x87c12f8263120e 0xae415d80b9019e 0x14fc0368a310272 0x13e40328b4d0e1e) (w 0x26c45558138965b 0x275c2d84d19820e 0x32543ac85b1893a 0x1d6c23483930eba))) (q (q (w 0x346e3af870f0e86 0x198c68ec147102d 0x2cb468d8d191a3f 0x19436c86bd0ec6) (w 0x2e449c4b2d8e62 0x24e608381390572 0xfdc5d28d198cc6 0x1af43b1876104fa)) (q (w 0x21025d2c7430db2 0x152c12f85250186 0x2cb45d24d1b84fa 0x41c68f4b2d80ca) (w 0x1d8c0f181a10576 0x17641d88b2d0db2 0x9740628d16965b 0x68415b821f04c6))))) (q (q (q (q (w 0xb3c24c4ba583c2 0x1314447839d09da 0x4e4067881e8933 0x345e5a681071362) (w 0x120c22c8c770965 0x1cdc24c873b093a 0x5cc0ef817d02ea 0x19fc382853f174a)) (q (w 0x345c39c44998e6a 0x347403284990cbe 0x2e94083866a8933 0x11f40d0846b0576) (w 0x31de0be833503c2 0x15fe2bf85930201 0x41c15c80870481 0x2d34310871d0cd6))) (q (q (w 0x6842e089f6810f 0x3cc08082bb0b26 0x251447083ad075e 0x110463b808706be) (w 0xda2043cd1d0866 0x13041bc8593821a 0x68422c82bb0983 0x5f419a81e108fa)) (q (w 0x41c62d8ce48b83 0x2bea4fbcb4d0cd2 0x33c2fa85dd02e6 0x26c415c8139043e) (w 0x17e262dcb4d020e 0xaec09c81c1019e 0x27dc62d8cc301e6 0x1a404384ab0b82)))) (q (q (q (w 0x2d3468e849900d6 0x15fa043c43300ca 0x34744a288e1013a 0x1d2c04ec35f0866) (w 0x126639786810e12 0x26463bc0cf0fa1 0x198204cc1071362 0x186424c80991a3a)) (q (w 0x1cbc035806d00d2 0x21e0328b4d010e 0x1e1c22c8a030905 0x5cc0ef817d096e) (w 0x1cac3be835f174a 0xbf413989d483bf 0x316c5a28673028e 0x77c3c785c10f0e))) (q (q (w 0x19404387530e82 0x1ad433b809c810f 0x4e20efc6cd0d72 0x126608389b11736) (w 0x1b1424c8d1d0ca9 0x1b34035806d03be 0x21e03280870d72 0x16c09080e50111)) (q (w 0x3cc09c80cf0fb6 0x183c32b8cc312ce 0x1b5437480691a3a 0x2cb42ec83b1010e) (w 0x9f449c408780ca 0x1e32072c73f0cbe 0x97c0b4827d013a 0x4e410f80b90bea)))))) (q (q (q (q (q (w 0x39421984410572 0xd7c33541df9a3a 0x3cc08388e113ab 0x77e68e80e503be) (w 0x16440678325120d 0x2e7415c82bb0272 0x19c466183f701e6 0x12ac2e089f718b6)) (q (w 0x394035806d03be 0x1b122c8c0651a3a 0x1ac0368499013a 0x19dc35a86b90caa) (w 0x1862483cd1d00ca 0x1a433081df0132 0x3942c8806b00da 0x1945a68d1d120e))) (q (q (w 0x51c49c86728133 0x1e6c366827d189e 0x346a04cc0650132 0x149466182331292) (w 0xfdc13e8b9d1186 0x1ba4373806b00da 0x1b4436e86d50d62 0x21c04c80190cf2)) (q (w 0x21e59685d90762 0x4e404cc0cf0fa9 0x3965a681071362 0xe2c1c188d70849) (w 0x1a620efc45707ea 0x115c1c983ed11ee 0x4e40e080988467 0x197a04ccb4d0576)))) (q (q (q (w 0x3cc08388e113aa 0x34740f181a10576 0xd64514866e884b 0x3cc21388e1075a) (w 0x316c0d086610576 0x10cc68e89f703c6 0x164621284ab1586 0x164434cc1351435)) (q (w 0x126624c86548b23 0x164434c8d1d084a 0x21c59685d90762 0xe24400883c8b23) (w 0x2b0c0b987870726 0x1cac3be835f174a 0x109c1d582329003 0x115c1fa8baf0852))) (q (q (w 0x1e3c3a0877d0d22 0x4340a387d5002a 0x2645a2867301e6 0x20043c78b4d01ca) (w 0x1a643a986cd0e82 0x19cc0838d0c8133 0x9f4627814705ee 0x164436680990f36)) (q (w 0x21c59685d90762 0x3960d3809c8133 0xd641d68a290dc9 0x8ce21988e1084e) (w 0x28a43738a410dc9 0x23141f3835907ee 0x15fc1d780c30136 0x3943708233008e))))) (q (q (q (q (w 0x78c0f281a102f6 0x1b5456186df1a3a 0x19e436886b10dd2 0x2cb404380990032) (w 0x137c58f40878762 0x2c7a119cb490133 0x8cc2348483093a 0x2e940b9817d0eb2)) (q (w 0x1d6c38687570e86 0x164662b8b488467 0x8cc2e08cf10eb1 0x51c68c46998e86) (w 0x1a643b0827d05fa 0x19439885d90762 0x200626c8b488d33 0x2d3412081b7056d))) (q (q (w 0x20f409a8c98907b 0x286a119c2331002 0xbf40a38663020e 0x1a64119876104fa) (w 0x17641d887310d7a 0x51c0a786088467 0x21342c88b348d33 0x22e22c8c52f0bb2)) (q (w 0x16465a48591026a 0x4e412d80f310dd 0x2bec197803107d6 0x5cc0be8737090e) (w 0x1ce439e8ba5075a 0x20f623487050e6a 0x3cc2bb89e50571 0xd7c4a2842b085a)))) (q (q (q (w 0x77a483c77f1026 0x1a243358147086a 0xeb467b41df8eea 0x77c1af842b0852) (w 0x77e59b80f3020e 0x2d3441e806b00da 0x320c241483d80ca 0x78c41e872f0e92)) (q (w 0x11a40f0817302fa 0x27644cd8b9e907b 0x6dc41e49398822 0x8cc2c889e70342) (w 0x313a41ec5d90762 0x1cfc32f89b1828e 0x1e344d8866a93ab 0x10d462786709363))) (q (q (w 0x27541af842908a6 0x26c607981071362 0x1e141af8a7f15f5 0x5f413e873f0f1a) (w 0x33c0f0825f02e6 0x68403281390172 0xaec10f81a103c6 0x1aa24d8c9b10572)) (q (w 0x4344eaca510a12 0x27960db82b70576 0xec4119883d1362 0xfdc3a449b18bb2) (w 0x1e5c21a880293ef 0x27ea501c7510ce2 0x19bc1fb886f04b6 0x78462781470cc2))))))) (q (q (q (q (q (q (w 0x2cdc07981071406 0x21ac4f381a1169a 0x20f44d889e70342 0x96e11985d90762) (w 0x2d340db81df0d71 0x78c032806b00da 0x8cc2c889e70342 0xec412d86b90d76)) (q (w 0x2c9c21441df8bb2 0x25a241ec0f3020e 0x78c03281390172 0xd7c41e82bb0342) (w 0x19424c486b8d72 0xe4c5b981e3028e 0x1b144f289e70342 0x1ae40ef87ef10d6))) (q (q (w 0xec4119825b0d76 0x255c4a241df8bb2 0x327c261842d0962 0x8ce1af852f1692) (w 0x3cc2bb81d5024d 0x2514215842d164a 0xd7c11986e5075a 0x1b8a12dc6d90dc2)) (q (w 0x21ae26884998726 0x10b428089330845 0x21ac2b985770a2e 0x96c40086e5075a) (w 0x69c2bf49338db2 0x251421484b5075e 0x15d42b9842d0986 0x152c1af851711d6)))) (q (q (q (w 0x1b6436886790dc2 0x21ac2b949578daa 0x11f24b4c54b0a2e 0x25a44ab49b188b2) (w 0x9f41fb82fd028e 0x1ac436a89330dce 0xec404381df0032 0x200c3e840878bb2)) (q (w 0x2d1405b87fb0bc6 0xaec0798107021a 0x9bc0b981e10342 0xa5441280d115e6) (w 0x2dc2ee8a5083bf 0x197c66184249267 0xbf40a386630ce6 0x41c07980b704e6))) (q (q (w 0x1f5468e85f8884b 0x41c085810d084a 0xaec5518138884b 0x198468e875292af) (w 0x344212895693cb 0x198c401866e884b 0x115c1fb879a9407 0x2d1450181471a3a)) (q (w 0x255a501c0f3020e 0x280c4f24a1b81a2 0x109461d8a1b020e 0x2fd42bb41df83be) (w 0x21bc213821f085a 0x178c3e88425875a 0x41c08680b70ff6 0x1644412895701e6))))) (q (q (q (q (w 0xec406881df052a 0x6342ee47d18bb2 0x42c63d89e58b7a 0x8dc45782b90fee) (w 0x51c67480b68fef 0x1d8433187d307ee 0x286e1af8ba09407 0x109439e878b0cde)) (q (w 0x286c3304a039406 0x280c3a1872f0e96 0x3cc083810b021a 0x1f4406887f712ae) (w 0x255e2ec83b103be 0x41c08682b51265 0x24ce068826d104a 0x255c3e88c3b15c5))) (q (q (w 0x77e2ec83b103be 0x784072806d03c9 0xa5413781730fa3 0x34436886790762) (w 0x1ba437086d90daa 0x78a4abc08703be 0x39404e8a038082 0x1b9c1fb88eb0852)) (q (w 0x64374843312ae 0xd7c1d886d10cf2 0x77c36a86d90dc2 0x10b45f74957810e) (w 0x1b841af80f30852 0x251250dc6d50db2 0xe2c22981a711ae 0x176c1c481e30662)))) (q (q (q (w 0x1b8c50d813900ca 0x1b9c1fb839311d6 0x1b841af895704b6 0x34436e86790032) (w 0x21c0ef86d50db2 0x330a4abc5d90762 0x794032813901e6 0xa5413781731437)) (q (w 0x1b6437486d501a2 0x183c47b86e294ff 0x29fc681814f0726 0x104444a4a7f8daa) (w 0x21ac5768577097e 0xe4c0f086e30342 0x104614a826f02e6 0x3b40f2811d1415))) (q (q (w 0x21ac49881730aee 0xe4c13986e304de 0x1b9c36a80d112d2 0x34420886e707ee) (w 0x644ab8a7f0daa 0x17641d8808703be 0x27450188e0810f 0xd7c3e8817b01ca)) (q (w 0x11e40d089ea813b 0x782072c17d03c2 0x109a08ec5af1076 0x11ea0efc4290756) (w 0x5f41d5c335105e 0x1f461fb88308823 0x23b422b483b84fa 0x145c62382f318be)))))) (q (q (q (q (q (w 0x68425b84590a1a 0x1e4447080f30576 0xd7c4a283a5075a 0x1a2c3bb871f0866) (w 0x1e243a6873b0eba 0x21ae0fb81fd0f2a 0xf3c2ab821f12e1 0x5f405d840f0a62)) (q (w 0x1c1c46985bd0e6e 0x3cc4c98506879f 0xeb439b842708b6 0xf3c234873d1832) (w 0x1ae43a087390866 0x24dc23d43cf8e62 0xaec0be83350392 0x2eda476ca310eb2))) (q (q (w 0x2c2f0493182fa 0x294c29881b50176 0xe94079850d0576 0x1dfc1af894511c2) (w 0x10cc43f84891262 0x13e429f85bd11da 0x7d41e788d303ea 0x23b42088cbc91db)) (q (w 0x1e1a476c1f5079e 0x1d6440989450866 0x13d424489310efe 0xf3c47684691832) (w 0x2bbc15d48ed83ea 0x1af4362835f107a 0xf3e0fa83cf11da 0x11ec0d0838503cd)))) (q (q (q (w 0x201c079817d0576 0xd7c43f84290912 0x1aec3a587530866 0x7f41e787430e5e) (w 0x10b455043cf90d6 0xd7c1d6883d928a 0x1d3439d875d0f22 0x2b0430b48ed8f12)) (q (w 0x325460c875892af 0x25a6234875b0ebe 0x241a4b8cac10c41 0xd7c20884b518fe) (w 0xb243a4490792d2 0x1d0c3a7835f1832 0xd7c467883c8593 0xb2448386bd0d92))) (q (q (w 0x684476895712e2 0xf3c2c889e708d2 0xec40fd81fd03ea 0xf3e24e86de8593) (w 0x1b8c36a887f0822 0x7d416480190d62 0xb261d8808703fa 0x164613e83f711b1)) (q (w 0x20f639786b90e7e 0x1d8246cc5910f19 0x317c62348ed8b22 0x1434483c5e70a2e) (w 0x11640b7846b08be 0x3cc15d81a1096e 0x13e446288e1074a 0x13c44ac891892af))))) (q (q (q (q (w 0x321c2a689598912 0x1e6c3c3827d07ee 0x23b41af841112ae 0x25a60fb81f5064a) (w 0x25c613e83f70a99 0x1e5c1af83ad1189 0x12244b887610f36 0x7d446c896909ea)) (q (w 0x222246cc86b107a 0x23e44b4c87f05ea 0x1af436687ef0d96 0x16bc0be89569327) (w 0xae42a4821f17ca 0x238443f80f30912 0x1d4c3a887eb06be 0x264c46c87430e96))) (q (q (w 0x21ae43581f7107a 0x19b42b981071171 0x33242a581470a2e 0x1e4c3a6827d07ee) (w 0x2b0431348d98d8e 0x17dc51f49579076 0xbd41428457071e 0x1fbc36585f79062)) (q (w 0x19dc35a86bd0d72 0x18624f5c1f50d82 0x27ac4ab8a039582 0x7ec0fe81f511b2) (w 0x1b9a435c3b110d6 0x6435886e30b22 0x21c0fe82c910d6 0xdac26542c98762)))) (q (q (q (w 0x311c2b1832d059e 0x128456885170a62 0x1224498878108c6 0x1ddc34584ab03ee) (w 0x21ae0fe86c70866 0x1164230890715a1 0x11f246cc4f90956 0x118c0194907866a)) (q (w 0x21ac46c89b50f02 0x1ddc345873b03ee 0x21ae0fe874d0d8e 0x148406280c3112d) (w 0xae410f85051482 0x2314213836101e6 0x10cc4358791075a 0x1d3439d875d0d16))) (q (q (w 0x7f436389bd0f2a 0x225e49887588a43 0x116446cc4d500ad 0x127439b817d08f2) (w 0x7d4269887f0912 0x282e0fa841092af 0x135415d8593097d 0x14840fa84d3036e)) (q (w 0xe3c66a8a3e8a43 0xfdc2a585250a46 0x1a2c3bb871f04fa 0x1e543c9874d0e76) (w 0x1d0a2c9c1fd0d8e 0x2362476c6bd11da 0x25c43c248d988c6 0x7d44178a319262)))))))) (q (q (q (q (q (q (q (w 0x29fe26988d894a7 0x167c51b4aa183ea 0x109c07989be9547 0x1e6c3cb8433075a) (w 0x2a8427a848912e2 0x13ea4dfc1f514a6 0x28fc2ea85c706b6 0x152429285190a46)) (q (w 0x1fac43f838f0912 0x1d1c34087530ea2 0x20f44c989bf0e12 0x21c290859311da) (w 0x33ba27dc2c90762 0x120c3c045219002 0x12e42d7817302fa 0x41c15c82bb043e))) (q (q (w 0x25c42b9866d0912 0x152c6648517028e 0x4e22d7c3f704fa 0x1d322eac0cf00ea) (w 0x148436387930b5e 0xec427d8bb903fa 0xb26164808703ea 0x25c449883cf0dcd)) (q (w 0x7f4371887f0912 0x6435886d5079f 0xb261d880870592 0x13ee17a82ef1465) (w 0x1e243fb8cb70f21 0x14863ae873b0e9a 0x4e411a80750025 0x109c07982b911ce)))) (q (q (q (w 0x26f43c885af875a 0x1d7421985211876 0x1b8c3ce87950e9a 0x4e24dfc0d103fa) (w 0x64405b8c09020e 0xa54136826f07aa 0x13ec46143d581a2 0x1c343af876107ee)) (q (w 0x1cc43b187570d06 0x1cfc1fb8a489467 0x13ec2a64a498e7a 0x1de43cb8a5387ee) (w 0x294c3c64aa18d1a 0xeb44a287750d12 0x122452484411542 0x33ea220c87f0866))) (q (q (w 0x10ac216882b01e6 0x1e641af83ad128a 0x110431487410f1e 0x131c2e444419466) (w 0x158c62f84050802 0x2f946598855173a 0x1d2c3a987510e9e 0x1c243a386810e86)) (q (w 0x3443fb83d50882 0x302401286a28803 0x234c1378191016e 0x13ec44440b7852a) (w 0x1b9c202c87f07ee 0x1b5437480b70883 0x19e436886dd0c1e 0x7ec0fa84010032))))) (q (q (q (q (w 0xb244df80d103ee 0x2de2ec83b1010e 0x684200c06503cd 0x9bc15d813902e6) (w 0x292606882951266 0x1ca431385af0f2d 0xbd447c45af81a2 0x12242d783f70a9a)) (q (w 0xaea2d7c43310fe 0x153413981b71266 0x1e6c1fb898d0912 0x30ec51985af0c52) (w 0x13ec422887e8b5f 0x1cbc3a9875117ca 0x16bc38487470d02 0x292461d81f703f6))) (q (q (w 0x155c1ee80ec89f7 0x16be14a89d90946 0x1b5437484d30882 0x19e436886dd0da6) (w 0x26fc05b84fb0032 0x21c0fb81f501a2 0x2de16485d90762 0x15dc28b897317e9)) (q (w 0x1e4421683ad0aea 0x1d3406887f70a42 0x1d42f944418eba 0xae409c88e7046a) (w 0x30ec3c8842501e6 0x1e743a6875d0882 0x110606881fd0dc6 0x1c1c34f8481160d)))) (q (q (q (w 0x16bc0058313001e 0x209413781731012 0x17da27dc469052a 0x13ec5f9452187ee) (w 0x1fdc50180d103ea 0x1b9a27dc0d103f6 0x1b5436c825b0a42 0x6433c86d10dba)) (q (w 0x2dc22081f509f6 0x17641d880870592 0xb2405b84411772 0x21c0fa85d90762) (w 0x2de13e82f6810f 0x96e39c84c50e75 0x19b2164c2dd0cbd 0xb241c9844185ba))) (q (q (w 0xb2616082fb028e 0x13ee0f0889f0be9 0x10cc10381470881 0xb240fe87950eba) (w 0x198a164c2c10762 0x24c4334444185ba 0x15a42618a5a8a43 0x347422084330beb)) (q (w 0xb7433944418582 0xb0422082fb028e 0x11040fa8b7a8883 0x16b433842c98592) (w 0x1af413e87608883 0x1ae413e873e8b5b 0x288c13e8ca68bef 0x164c16082f70bee)))))) (q (q (q (q (q (w 0x347422082f6908b 0x26fe16082dd12e7 0x2de36680b70f35 0x23b24dfc2c1137e) (w 0x280e0fa82c10d26 0x1e6c36685910ea5 0xb2442289bf1406 0x1b7a164c0870762)) (q (w 0xe4c07286e318e6 0x130c37385550912 0xbdc2b4827304fa 0x10cc04e85170dc2) (w 0x1b6437483cf188e 0x19e436886b10daa 0xb041d882c90032 0x51c58e409d810e))) (q (q (w 0x26d43c040e585f6 0xf3e24c86d48593 0x27404382df16ea 0x1e7447385f2813b) (w 0x7940fe83d50b23 0x5cc09c80651812 0x344136826f0566 0x17641d88295104a)) (q (w 0x31821eac09d010e 0x9b413782b302e6 0xacc13982f68567 0x23ca422c0d10582) (w 0x1d343c9814707ee 0x2dec0fe866d0f2a 0x29424dfc1f505ba 0x26fc4224a0390be)))) (q (q (q (w 0x21c2ec83b107aa 0xf5604382df013a 0x286c37181f50175 0x9bc20781730726) (w 0x34436982950aae 0xb0436c8c470a2e 0x310c17b48458daa 0x13cc2e381f51436)) (q (w 0xe3c1c986e30716 0x130c42286e70a46 0xb042198c470ad2 0x34436e86d10cf2) (w 0x30f2422c6d50db2 0x2dd432b86e3028e 0x1ba436982c1155a 0xf542ec83b1108a))) (q (q (w 0x16ba4dfc087013a 0x2c944cc4a1b9012 0xfdc36c82e90cae 0x211437489bf0dce) (w 0x17641d883d50032 0x239a043c09d010e 0x2cc076409d820a 0x2cc09543d5881e)) (q (w 0x315c01c899e908b 0x2e9a4ccc0610112 0xe9c19e499f828e 0x16042c385a10b92) (w 0xb0c24ac48b092a 0xbdc4b8839d0732 0x26fe13e83f70e62 0x14a2519c37518f9))))) (q (q (q (q (w 0x14a646283ad074e 0x17ec0d184c906ca 0x329462385690b9e 0x10cc2c0859d18c6) (w 0x1cc433f87350e82 0x13260d28be686cb 0xd922e7c7c318f9 0xbc413c82750726)) (q (w 0x28cc29f82a10032 0x28541d880870b9e 0x86420780ba8b9f 0x53c28b86170aae) (w 0x1cec16389b7188e 0x285639887070e82 0x155c265836b13b1 0x292628b85691467))) (q (q (w 0x1ddc3ae8c470866 0x18410c8d1094a7 0x2a8630d875b14b7 0x311c21984711491) (w 0x6840d28a531542 0x26dc652814f02d6 0x9cc13a8279058e 0xf5409981209493)) (q (w 0x18410c80bb0166 0x29243ca8baf1543 0x9cc1508a15062a 0x69428b8a32942b) (w 0x32942b385691467 0x1c1c3a08433058e 0x9e4398867f0e6a 0x62524c27304ea)))) (q (q (q (w 0xec404382a1142a 0x2a8250ac5cf0bb2 0xdc0094aed8e5a 0x4cc082810301d6) (w 0x2ec20780b30242 0x2c1e030821915e7 0x1f0c3968795175e 0x173c2ec8087142a)) (q (w 0x9cc550860c942b 0x1b1c18a87c3072a 0x173c50a86b90d9a 0x21c2ec82a10032) (w 0x1d0421982068b9f 0x1c346694a158e62 0x10ec21f87570d06 0x2eba593c2070866))) (q (q (w 0xe3c593879515da 0xbbc13a82f5142a 0x1cf2593c1fd04e6 0x11d4611821f0a1e) (w 0x1ce42de85170e6e 0xb1c4ab8567093a 0x1d0439d843310fe 0x31124abc1fd0e62)) (q (w 0x24404680e7026a 0x155c20789d900c6 0x188c3ae8c470a2e 0x1274498861e81cf) (w 0x2cb60fd887f0912 0x1e4405980b11485 0x3cc10f82290242 0x75c0d082af15b6))))))) (q (q (q (q (q (q (w 0x145c26182c700c2 0x1d742198c470ad2 0x2bca521c2c70c46 0x290c5968af380c2) (w 0xc540fd81fd03ea 0x642e78b2712ae 0x17641d880870542 0x1e545798bae9487)) (q (w 0x2c9c4ab83151486 0x7d404382a10032 0x17641d885cf03fa 0x10cc163896e9487) (w 0x1af436686c712df 0x173c0fa81fd1486 0x197a2e7c0870762 0xe4c5194a43828e))) (q (q (w 0x15a413c8275062a 0x194432f8ca50ace 0x9cc33986550cce 0xa8417d82f7028e) (w 0x51c5634a33902a 0x12242904ac78cbe 0x1954336887f16da 0x15a410384c3028e)) (q (w 0x932290c1fd03ea 0x45c1d382f9071e 0x3ec507814719e6 0x1df439587630ce6) (w 0x7dc56385210d22 0x173c40a8b451466 0x21c15080190762 0x1f0c41e8592822f)))) (q (q (q (w 0x14a2126c7410bee 0x1e342fd84bf06b2 0x5ac0d081a50b3a 0x11c413c8ca504fa) (w 0x14861638c47049e 0xa24291838b0f59 0x19dc35a86cb071e 0x11c412784c30a42)) (q (w 0x16b42198c470ad2 0x25fa127c2c70f86 0x25242cd859902fa 0x14863be86910d9a) (w 0xa8c214838303c5 0xe4c1c78521054a 0x4ac64387e48707 0x1486030821913da))) (q (q (w 0x14a611483ad0a0d 0x10bc24785210f0d 0x1e541c1842d0862 0xbdc24482c30726) (w 0x2ebc3cd827d12e2 0x1b34348872b0ec6 0x45c1268315049e 0xec404382a10032)) (q (w 0x7d44b743838bb2 0x148441d879a8a43 0x7d42c9899311da 0x6408b83830a43) (w 0xe0e1d880870542 0x25cc17d81470ce5 0x45c1c188150a42 0x21c15080190762))))) (q (q (q (q (w 0xfbc2968a88822f 0x167422b873d0bf6 0x9cc13c82f10496 0x1cd433f853f0ab6) (w 0x1cf21c1c2c30e0e 0x2102296c5171512 0x5ec0ba81a30126 0x1d40f281e3103e)) (q (w 0x19fc382806500e2 0x53c30b89990e6a 0x1c1c39883830f6e 0x2a222c9c73b0586) (w 0x14b42ba459b8a2e 0x86430b45cf993e 0x164c17e856b029e 0x173c4cd842d0706))) (q (q (w 0x155a1c1c7070e62 0xbdc139824b0a5a 0x1c1c22489d90706 0x1ae432f87310b9e) (w 0xe3c47e4383933e 0x9e4178858708ae 0x53c583861a8a5b 0xe4c3ae852d05fa)) (q (w 0x1d5c16182a1062a 0x15da2c9c70d0d06 0x2662c9842d0132 0x1a2c3bb871f0a59) (w 0xa8c12e45938726 0xa9c21347e583c2 0x336c2e481e3074e 0x161c1c5838f107b)))) (q (q (q (w 0xe4c3bb871f0b02 0x164c3f2816902ea 0x2a1425145938586 0x115c1f685570a6a) (w 0xf92420c27305e2 0x20f4476c30b061e 0x161c22a838b071e 0x13643ba483d8b02)) (q (w 0x11bc3b98b7106de 0x5f40ba883d08d6 0x210417e87e502d2 0xb0c15083150b26) (w 0x13443c545938132 0x139c1c9879111fb 0x15dc28b84c31512 0x164c2168c9f0aea))) (q (q (w 0x2a843ae40998132 0x31454845938c36 0x290428380ff01fa 0x25be11483ad10de) (w 0x25bc3c88aa10c49 0xa8418a824b0b26 0x9cc13c82750726 0x26417d82f7029e)) (q (w 0x1f940ba883c8133 0x92e161852d05fa 0x327c2ba859b0cdd 0x2a1c4b7866e8b27) (w 0xbdc139827904ea 0x196c2c9842d0496 0x26433186670ca2 0x21045114099933e)))))) (q (q (q (q (q (w 0xe4c58386c68497 0x92c17e814f0c1a 0xe4c5d586c48497 0x128a2c9c4c309ce) (w 0x92c36382f704e6 0x14d421684490726 0x19542c985730aee 0xe0c18a80990d7a)) (q (w 0xec404382a1133e 0xb144e940998bb2 0x113432f8535028e 0x15ac404842d1336) (w 0x1c1c35c873b0b9e 0x1c343d6424b8e62 0x1eb21c1c7570d06 0x15ae34587770e3e))) (q (q (w 0xe3c1f7838b17d2 0x7d416182f308ae 0x21322e7c1f703fa 0x1e2232dc75d1982) (w 0x2a32420c8010466 0x25bc15581db04ea 0x1e424b7c1f70452 0x196c5f488419082)) (q (w 0x173c4b782a1062a 0x92c15083150cb6 0x21022e7c1f503fa 0x130c54484e711fa) (w 0x327c2ba85770a2e 0xc5432d85cf085a 0x7d40fe824b0542 0x173c2c985aa8b9f)))) (q (q (q (w 0x7f412583150cb6 0xa841d8809903ea 0x21c1508019010e 0x5d44c04099822e) (w 0x1f944df82c302fa 0x92e4b8834b05ee 0x7d40fe883b0e75 0x1ae439f85f70496)) (q (w 0x92e382867f0e6a 0x5f40ba838f1301 0x25c417b87e50586 0x1d5c34187610b5a) (w 0x1dec347852c8b57 0x1fe2296c27d0e4e 0x5a40ba883d08e2 0xb0c29682fd0fca))) (q (q (w 0x16b61fb854a8a5b 0x130c2738c8d04fa 0x173e2ba85770a2e 0x336c1b787bf1919) (w 0x16642f4849b1462 0x1c9c13a82790b02 0xd0c3c9868f0ef6 0x14b417b827d1336)) (q (w 0xbdc22085cf085a 0x16ac2e7842d0a5a 0xdbe4cf824b0726 0xe4c2b988cd0d8d) (w 0x1af43f786cb0b26 0x1d721b7c24b06de 0x334a296c7611076 0xe2c393877b0d1e))))) (q (q (q (q (w 0xe3c1fb85ab87de 0x196e16182f308ae 0x9d422b838f0b55 0x28c22d5c2f504fa) (w 0x17a445083430936 0x19c42cc84471336 0x126e3bd868f0f26 0x171c24b83a71371)) (q (w 0x28fc2cc838b0bd2 0xe3c670868b0e3e 0x126c1fb89711076 0x125e0fb81fd03ea) (w 0x51c24b8221152d 0x10b432d85ab05f2 0x7f40fa852d0b9e 0x125c4f586c6892f))) (q (q (w 0x92c18a836f03fa 0xec408b80990542 0x26604382a10032 0x2d8208bc0650119) (w 0x18a46348aed16d2 0x4140348a510026 0x20543a0872d0f1e 0x3cc4d982ad058e)) (q (w 0x7940d080650272 0x9bc0b9833b03c2 0xa54068826d043e 0x1e5457686288497) (w 0x19b21b7c2c7102a 0x1e543ae872501ce 0x39c34f84f481cf 0xab407981390056)))) (q (q (q (w 0x344137826d043e 0xaac0d08d01052a 0x7f40fd836f08ea 0x9b410f824b03ea) (w 0x17641d8829501a2 0x132a073c099010e 0x18a2125c5690716 0x7940d0806914b6)) (q (w 0x344137817303c2 0x2634314436f8e82 0xbf42a6814f0912 0xe4c3ca836f04e6) (w 0x1d043c7879b07ee 0x34419d82c7102a 0x79414782ac86df 0x9bc1368173043e))) (q (q (w 0xdbc24bc2f704e6 0x10bc2e4436f81a2 0x161c32d838f0862 0x1df439587630e82) (w 0x7dc16182c70d22 0x15141fb89688937 0x1cc439f87410e76 0x1d84202875c8a5b)) (q (w 0x10163ab86830e1a 0x148c1c584f30ad5 0x130c43b838f0a4a 0x10142198c470ad2) (w 0xbd4418452383ea 0x34122a2c1f508ae 0x10bc41885998836 0x16ae1fb85450862))))))))) (q (q (q (q (q (q (q (q (w 0x1cac3b1879b0f2a 0x14b429186910efa 0x7d40fe81f70936 0x17641d880e706de) (w 0x26404382a10032 0xe6424a854c81cf 0xfdc22b82f1073a 0x151c0fc849286df)) (q (w 0x15d42bb85170986 0xdbc2168431085e 0x2ab432f436f87ee 0x124e38382a1133e) (w 0x7d40fe8a1b0e75 0x124e06887070926 0x19b44378c4b0f21 0x24e461a44958eba))) (q (q (w 0xa5438786630eb6 0x206462582428937 0xab424a849b10de 0x19409c80f30152) (w 0x267c19d81e50726 0x87c13781730542 0x126e068829504da 0x3cc15384010271)) (q (w 0x295224ac2c5092a 0xac52885f30632 0x68409c88e70cda 0xaac3c480f301f6) (w 0x1e7424a8475055a 0x87c13781730eba 0x7f4068829504da 0x148e3878a1a892b)))) (q (q (q (w 0x2a422e7c71d1435 0x12dc07f80fd00da 0x6941af82b103ce 0x5cc1618bb90b9e) (w 0xa54136821f04de 0x1a7a2f4c1f703ea 0x3cc59481390056 0x17a423a82ad0b9e)) (q (w 0x126c0fa84950a46 0x9b410f826f0926 0xdba249c0d1052a 0xbc422b436f8586) (w 0x145c21684958a96 0x13442b9849b8aee 0x1ce41fb836f0e76 0x1c1433f87350e7e))) (q (q (w 0x27543c8436f8e62 0xa9c09c886f020a 0x7940f080650342 0x9bc1368173043e) (w 0x148e068833b0f12 0x9cc2a585170d51 0x19b43c483f70a46 0x34419d8b1f0f26)) (q (w 0x213426f849a8a47 0x1e5a24dc78d07ee 0x145c10f85090a06 0x86431345e988b2) (w 0x9b413982fd029e 0x112402b84f30bd2 0x17a626880d10ce2 0x10b42f483f70929))))) (q (q (q (q (w 0x13442b985770a2e 0xdbc1c985230936 0x3444cf833b092e 0x171c28b8c6c86df) (w 0x10c42178d050aea 0xfdc2a28831085a 0x19fc39a873f0e76 0x7f40fa87310e0a)) (q (w 0x126e1798cce892b 0x87c2b9888504d9 0x148e27384750986 0x10b42a582f508ad) (w 0x13642b985770a2e 0xfdc24d85230f12 0x7f406887930eba 0x1d84273878c8937))) (q (q (w 0x10b42bb84c30fa2 0x7d4177865b1772 0x1dd434485aa85df 0x7d43c6875b0e36) (w 0x4e40b984008a47 0xabc10f80f304e2 0x148a200c1a508ea 0x126c17784011772)) (q (w 0x3441b781f5092a 0xec404c80e70926 0x21c15080190bb2 0x9e413a83648133) (w 0x39e17b873b0d72 0xbbe3c784330eb5 0x1e543c481a51949 0x294a1b2c3930d8e)))) (q (q (q (w 0x1e54345827904ea 0xd9425583930d8e 0x14fc15080e7062a 0x39e16082f704e6) (w 0x92a1b2ca490d71 0x1a24177827904ea 0xbdc362878f0eea 0x1ad42c185b686df)) (q (w 0x26c12a8197051a 0x1ac036816d048a 0x1efc23a82af03c2 0x122444b4197834a) (w 0x134a146c4ef1276 0xb04272836f0396 0x4cc0e8812286df 0x155c1ea83dd07b2))) (q (q (w 0x65c1b789d90946 0x39c2728365062a 0xb0406d82f704e6 0x39e29f82a105d6) (w 0x87c114895d0f21 0x2b6a1b2c47506be 0x1e441148a8d03b6 0xbd41b2878910d6)) (q (w 0x1cec2198315040e 0xa8436387950eba 0xbd44ab420783fa 0x1dfa17aca150d72) (w 0x122424e83659262 0xa321b7c6c510fe 0x1d8c3af89410986 0x11bc551845e851b)))))) (q (q (q (q (q (w 0xd7c2738411096e 0x7d41148221051a 0x88610f816d034a 0x23144ae88cf0d91) (w 0x88435e86cd06be 0xbd41b78475043e 0x15c5d887588443 0xa3626981d314f2)) (q (w 0xdbe0fa82c10d25 0x29e402b8bb10f0d 0xa341b784d303a6 0x248c02b428d83ea) (w 0x12245e984c3066a 0x10cc43f84d30ad2 0x88414686bd0d9a 0x7d40fe820705ea))) (q (q (w 0xa8400c82c101ce 0xddc09140e78762 0x239c41680b106d2 0x2db43ce87890b22) (w 0x74409c802b0322 0x87c15680f303a6 0x9bc13681f503fa 0x34414a84970802)) (q (w 0xa8417582c101ce 0x93c05b40e78762 0x2de160824d0a42 0x2e7421985250495) (w 0x1d74345877707ee 0x1512103c7930f2a 0x8863c682ef07ee 0x2632125c4050ec5)))) (q (q (q (w 0x10c42cc854d0912 0x18a41fb8545085e 0x1a443be872b0f36 0x81c110824b0d26) (w 0x7f40fd81f70a5a 0x34424b840103ea 0x17641d880e7016e 0xb0404382a10032)) (q (w 0x51c21e40b78132 0x81e0e58be881cf 0x8862b684d71471 0x19aa125c2e90cbd) (w 0x301c48f424d85d2 0x29e405d8acf08ce 0xba407281cb038a 0xc540cb824d0442))) (q (q (w 0x267c17b82730496 0xb0415083b101b6 0x34424b40e58a7e 0xb041d880e5032f) (w 0xabc1748ce281cb 0x92e1608739034a 0x12dc3c884590ff9 0x11d41af821f0452)) (q (w 0x1e243ae86c7034a 0xa361b286c4849f 0x92c0e984f3049d 0x2de2125c1f50582) (w 0x20b4216866906b2 0x15c233891f05d2 0x13440fa8b6d09a6 0x26d46838790849f))))) (q (q (q (q (w 0x12f2175c6c70a52 0x76c54642f5838a 0x8a411082ab04e6 0x116455c879105ea) (w 0x12443ae86c705d6 0x7f416082a1062a 0x15c2448a0c8443 0x134c2688b2902fa)) (q (w 0x1cc435c873b049e 0x7f40fa824b0442 0x92e2e787888443 0x3ec0088aad0cd9) (w 0x92c66e875d0b22 0xab407981390056 0x7f40fa82a10802 0x344136821f04de))) (q (q (w 0x640728221052a 0x3961d882c10542 0x8860b980b904c1 0x92e1148a951519) (w 0x2b628680ad0a1d 0x164c273883b0f19 0x93e0fa884b0986 0x7d435e883b0ec1)) (q (w 0x1ae441d873e85d7 0x93e0fa82eb049e 0x12dc28b88ad0f21 0xd7c2a5824b043e) (w 0xfdc13e81a508ea 0x1cec3c4875d0d8e 0x7f4160824f0f26 0x116423182c8849f)))) (q (q (q (w 0x92c28b8791015a 0x1b1c1fb827d0a96 0x93c24887930e76 0x93e0fe82c10542) (w 0x1a241fb80e70499 0x1e3439c871b0eea 0x9360fa8bb90582 0xfdc07382e90cd9)) (q (w 0x1cec34587770e3e 0x344200824d0f26 0x7dc0fe82c1049e 0x3941d882a10032) (w 0x17640438099016e 0x65c174844081cf 0x39c160899f05ee 0xec404c80b701ca))) (q (q (w 0x1cf2043c0870bb2 0x11fc1dd40998726 0x2de2ab8555081e 0x1daa072c0b10241) (w 0x7ec30e81fd1582 0x160a126c6a101cf 0x22f42b8424f81fe 0x139c25b84c308b2)) (q (w 0x1d543998c21034a 0x21c12642c98a66 0x13442738768849b 0x11d43b442eb8986) (w 0x1a842b982c105ea 0x12244ec8552862b 0x1dac3b484ed09ae 0xc5426182eb09ce))))))) (q (q (q (q (q (q (w 0x14a4114851708b2 0xc5635087131512 0x14bc4da84590159 0xb2423284b686cb) (w 0x326c3b48c21034a 0x1db429783650ece 0x1a843998745062a 0xb2635f87550542)) (q (w 0x15c25d83770aed 0x19742c142f585ea 0x1a40f181a30546 0x5d40b8859702a2) (w 0xb1416187e502f6 0x1dbc3f88c4f05ee 0x1d9406d86bf0592 0x1ccc3a287110d0a))) (q (q (w 0xb2612680870d42 0x140218ac7131559 0x167c2e3845d0a36 0x5c42c08391071a) (w 0xbac3b581f916ce 0x1db41d685370986 0x1a8438886850eca 0x2da43de41f98ede)) (q (w 0x1d9c02b833508b2 0x15cc2bb89950892 0x7e426c87330e26 0xb0c3b48665062a) (w 0x125c19d82c1058a 0xa8435087330e8a 0x1d9a0fcc0d10eaa 0x7e416442eb8b62)))) (q (q (q (w 0x7e604385d9049a 0x6843b48a030271 0x11d422c80f30172 0x14a44398a4115b6) (w 0xb1c3a283ad0452 0x10443b3424d8eaa 0x7d40fe8d0f0ed6 0x26d2164c6bf0d42)) (q (w 0xf142cf876708c2 0x9d413c87690b02 0x32943e181a1034a 0x1d94126876d0592) (w 0x1ccc16387450d0a 0x28fa126c6bf0d42 0x20cc55481510b2e 0x2a0218ac1fb034a))) (q (q (w 0x1da423184d315a6 0x282c3b38c87062a 0x7f4125876b0eda 0x1fc468982f903ea) (w 0x176406d86bf049a 0xb1c3a286850eca 0x1ccc0fc87550ee2 0x132a125c0870d42)) (q (w 0x159421b8505044a 0x93628c8855075a 0x15a40ee841f0711 0x87c2618adb055a) (w 0xc561638ae900ae 0xc5422c882f08ed 0x1d9a18ac1f5066a 0x9343b6831511b2))))) (q (q (q (q (w 0x1dac26985af0ede 0x7d40fe81f70ed2 0x92c06881970802 0x1c4c34287650bb2) (w 0x1d5435087330e8a 0x21c0fc8771058e 0x7e60d084c0832f 0x32540f084fb0ed2)) (q (w 0x1ccc3b3846702fa 0x32fa125c76d0e8a 0x1da4610842b01e6 0x1ccc3aa876d075a) (w 0x7e427d424d8e8a 0x96452041f983c2 0xb7c678425984aa 0x93635f824b049a))) (q (q (w 0x2002119c2df0465 0x934119876905be 0x39e399875501ce 0x1da42348c9505d5) (w 0x1ccc3a286a10e26 0xb2439942338eda 0x1224019424d8e8a 0xb263b584c509da)) (q (w 0x1afc3b484690466 0xb4462d86648467 0x96457e82f70582 0x1d541d681f902e6) (w 0x138449d42598e8a 0xbae389891d13b2 0xe4417b82791309 0x33ba18ac4ed0abe)))) (q (q (q (w 0x155413982f70582 0xbac3b583150912 0x140411185170a3e 0x8cc12c84590a0e) (w 0x1a143b6824b075a 0x39c3b8824d0e22 0x1afc35087330eaa 0x20ac2b442338e8a)) (q (w 0x13ec16084ad020e 0x5f44da8ba503c2 0x1c4c2d882c88497 0x235c4b084fa84b3) (w 0x130c49d876a8593 0x96422c84b111a2 0x1d94610824b0ece 0x39c3b8824d0e22))) (q (q (w 0x1d1435f86a10e66 0x26d422c81f881cf 0x6dc564424b82fa 0x7e4298817306a2) (w 0x92c3b3846315a2 0x93411980e70ed2 0x1afc35087330e26 0x65c36d85d90e8a)) (q (w 0xb7c43640e7810e 0x2514244842d0a92 0x1db423483ad1232 0x1da439987450e26) (w 0x8ce45e8cc483f3 0x7e411984591a15 0x1da43898809065a 0x171a126c1f5190e)))))) (q (q (q (q (q (w 0x2cbc51f84b1098e 0x15241f883fb0a4a 0x1dc44ac81f70a9a 0x10443b38c87049a) (w 0x1a143b287691842 0x1ccc3aa87130e22 0x7f43b581f50e8a 0x152448d8500849b)) (q (w 0x29fc3b68519075a 0x1dc42088767190e 0x7f43b5824d1772 0x1ccc3aa871303ea) (w 0x3c2126c76f0e8a 0x33c01384130536 0x2bec24381f90466 0x1fc43b7875506a2))) (q (q (w 0xadc2848572804f 0x12dc25881a10986 0x12a20fcc45908d2 0x7e41a88483004e) (w 0x542013c7691842 0x41c2cb8d0d00d2 0xb44167866502e2 0x5d43b380270ee2)) (q (w 0xb0408e817302fa 0x1d9406d8c4f05ee 0x9343b787330d0a 0x1d9a013c6bf0fe2) (w 0x9343a287330496 0x1c4c68a853682a3 0x118c25c89e68467 0x1dac27684890906)))) (q (q (q (w 0x5cc11984c309a2 0x1dbc17b82c1023a 0x1a8435f8151049a 0x194686411d8db6) (w 0xb44332810718b6 0x1dc462782f70582 0x9340138151023a 0x1afc073876f0fe2)) (q (w 0x65c36d86a10bb2 0xacc15d4027810e 0x2c6400981fd036a 0x1d9c2d88c690ed6) (w 0x1c4c3b4846900ce 0xeb410f88250d42 0xa5413682370eda 0x1d143aa86db01a2))) (q (q (w 0x14445c84be81cf 0x4e460480130382 0xa5441280e71266 0x39e06886db0e26) (w 0xe941d688c10ed9 0x19409c80f30856 0x1d9c2de83350712 0x3cc212876c823b)) (q (w 0x1d1416f88a50fee 0x24920a8c75501a2 0x141441580f3043e 0xeb428c89450856) (w 0x63458c894a8467 0x8cc3b68237115e 0x308408e81510ee2 0x1ccc3aa87450ed2))))) (q (q (q (q (w 0x39c3b780d10db6 0x21c2ec8197004e 0x5463578ae2823b 0x26c202ac46700a9) (w 0x8dc4578ae902e6 0x1d9c19a80d100aa 0x1560a887330e8a 0x140410f84591601)) (q (w 0x1db41d685190a0a 0x6dc0a8877119b2 0x39c3b7811d00aa 0x1d540cb86db004e) (w 0x9e2ec80870e8a 0x7d41c984110df9 0x69402ac17d03c2 0x21e35986f50d9e))) (q (q (w 0xe3c03681dd0591 0x1540d383890716 0xd7c378867b0dee 0x21c0be86ef0de6) (w 0x1acc37a86f9160a 0x15637d86ef0de2 0x11d44a4851d0059 0x8a454488c50856)) (q (w 0xcbc53a402d875a 0x21e05c80cf07d2 0xb52073c0fd049d 0xac4123843511c2) (w 0x16ec07382af0852 0xb422f85e50bce 0x16c43808af511d6 0x12dc22c83930dfa)))) (q (q (q (w 0x1bb4375867b0dee 0x1bcc1af86f10d66 0x1a540d284730dde 0x5462d88ac4823b) (w 0x7e20cbc6ef0dda 0x29e415d423385be 0x238426280f30dfa 0x12c40d082330e06)) (q (w 0xd7c0cb8459096e 0x65e37786f30df6 0x3cc53a8a990271 0xeb44fe842b065e) (w 0x14345228a7c8467 0x151c13985170776 0x1bfc01984890a9a 0xd7c37880870466))) (q (q (w 0x21e57a86f30dde 0x2514119c38b11ad 0xb840fc424b871e 0x10cc21a87030cb2) (w 0x116425b81a70496 0x1c0457a88eb010e 0x15408e86cf032e 0x1bdc2ec86fb06be)) (q (w 0x1bc434a86f50cf6 0x15601386f30dde 0x21e4e48a8b1511 0x1b41c5838f11ad) (w 0x4761c4842300d6 0x31406188c71731 0x27241f583f507de 0x324c17a4197875a)))))))) (q (q (q (q (w 0x23dc30841f98dde 0x9361c986fd072a 0x24ec562424f8dde 0x1bd4127805484b3) (w 0x8643084055804e 0x93e26f839509e6 0x19a159c1731615 0x1bcc13683ad043e)) (q (w 0x15414a80d10de2 0x32ec36742c9804e 0x4e410f823701e6 0x1a5403280d1019a) (w 0x1bcc1af8388819b 0x1bfc06682cf9612 0x1542ec82950592 0x1bbc2de86fb0df2))) (q (q (w 0x272437942c9804e 0xbae3778af50de2 0x3cc2a588f50855 0x9cc379813906be) (w 0x19406680d115ea 0xbac37f82cf0dde 0x1c042ec80550b7a 0x1be437d86ef0592)) (q (w 0x93437a40cd804e 0x33601380cd0dde 0x1bb406685b11579 0x542126c469004e) (w 0x9b413780b70a12 0x1bbc14a86ed01a2 0x33402a824d0dea 0x10d432c40b7804e)))) (q (q (w 0x4a426b825882a3 0x34413786ef0dda 0xa5467a4129852a 0x1bd42ec81291666) (w 0x9c05b8055019a 0x31c2c587f4816f 0x10ac4758331012a 0x10bc21889fb13fa)) (q (w 0x4a61d6835f128a 0x1bac37b80db0de6 0xfdc377805504a6 0x1bd405b87010de2) (w 0x9c37d86ff004e 0x49b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(11,12483739734),(12,12886425686),(19,105564794462273),(22,741813904770403619964283689276966919310106466835973292038),(25,1044962122311057582),(30,128103306305670),(34,138551351525462),(37,6494024117452704669832),(38,7158183480145401471146),(42,105565331505305),(43,129758144512204),(51,517972787932577842),(55,15772238001),(67,5050894430247912105085591852900407),(76,133048558297185),(78,707149264204210315),(81,846779546229465235),(83,1094503917570801798),(86,1099011914909302966),(87,2434166482140530021328044186452002),(91,136902083985561),(93,1121528812595069104),(100,16174669963),(102,126456723521689),(114,56825417187140972429074572),(115,122407096840672632358789126),(122,96218408689806),(123,282280554316432100969234645032),(139,792721505079361551),(140,138550948839510),(142,16617317568851476124324208414694957090),(148,156547669236556464682050229052489511387160),(168,7084252339178893434944),(184,1819509228529057826),(187,139104396075153),(193,10846928735012546469894),(194,1139544311153205436),(202,14905419600110645731362),(203,19109741775214669460946880813850877986),(204,891353100192596835057327996998),(212,481939041164943371),(213,19949416053143155257720838),(214,869298093987381327),(239,2332724720236450689190755142156294),(252,9335110971467164819520),(255,139104932995303),(256,292764215100571665),(257,18777373889419200718953653516160606242),(259,16980517053),(272,91819354816567),(275,788217906257338510),(279,14757656497436332810258),(280,8523269561548874842287),(281,16617317566374386972359879544117739526),(287,136905372541104),(293,17780452924771791240045001973537259526),(294,1089999765570437273),(295,9335137974366855880768),(301,1080992561818869838),(326,579425458335278091401557565487),(327,87970996772879),(345,127008760193063),(358,123616354697178088592392221),(375,1135035756072149085),(399,12064621030353373036610),(402,138555110088899),(414,98531217830747915955060808),(415,15436677319),(416,13423403142),(424,127008761258150),(426,55616491349509745386061958),(435,15705145547),(436,13691871370),(442,4612194960923368480800),(444,129207784546474),(449,3320792277422692532264),(469,8892123333693109035046),(472,1425454),(473,1139544862318485597),(474,101709188136992),(475,102158438020457321854566470),(476,14228807826),(477,134156727894228),(479,112434676557185976996626482),(484,139104396075234),(487,131953878376506),(490,75263491412736369298186390),(517,869298093920854161),(523,16644776088),(524,20605488388510002600252167781001789506),(525,122407429021691294494851138),(526,132506990739645),(544,9150404801458388541468),(546,2515266406971510306941989988876316),(558,194620672491619),(559,194621209362531),(560,194621209395299),(563,16242229475),(564,16242262243),(570,481918149437308975),(583,299613227610234533880162320418),(588,1080966171660509242),(595,1117025214578606280),(599,37782879880570133077647386),(612,3948044634570407501871),(614,132504104468637),(615,1639378441600868428),(621,129206375235754),(622,76473450376141908490027165),(627,3984978655114472939567),(629,4464621020978478514208),(635,139104932995265),(637,56523185718672083380461606),(645,97311141593120),(649,837757502158413910),(659,13724936103172250681428),(660,4243192539750297198647),(661,13724936101522781667380),(667,1139547061408858300),(669,623997043402050974995499638963),(679,9335174030110165246157),(693,72539681625894416395173928),(695,136355885326525),(700,14351864145614343323654),(701,86322065752150),(702,14499438098204019736582),(703,163425615864559321056148537350),(704,1747451634491129890),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665910306),(708,139101174235281),(714,3350811),(717,9039422560108445917239),(718,1805998429646946338),(719,3187043),(720,3187015),(721,1139547611231617208),(722,925782),(723,3350823),(724,9298023757610289201184),(726,544999333096513592),(729,1135043453593067613),(730,170159296362377244315313933044409096552454),(733,3350845),(734,15705358563),(735,2028471242602572963435951522136070),(736,4766831778833996340730666189979695),(737,14647165200672710262850),(738,112736502093638123588747330),(739,14942313105852063088706),(740,15052993570294320398402),(741,3285347),(742,544992186337779753),(745,3187027),(746,720660613043462279),(748,105564794527897),(749,55313890563351764820819982),(750,124804368777350),(751,3285357),(752,1035908187906162790),(753,1089951383434608754),(759,6715177846115918069792),(761,1080944184179867760),(762,1085471422434476092),(763,1116992768381034553),(764,702641815480746012),(768,1116972981198831736),(769,1053922586415644778),(770,657604719695413264),(773,132506721984657),(778,122408203798455938494070850),(809,106115422945434),(826,563013181447299101),(844,702640713217089569),(845,95667176087598),(849,6493974576207536177288),(850,98410049232934),(851,112434676557185976996888658),(914,562999985160208413),(975,136347495833697),(976,16644964472),(977,1117019159009239136),(978,1094503917638443208),(979,544999334170386520),(980,1080990364070625377),(981,106115422945458),(982,247613398103517356856889901090),(983,15839617219),(984,1058448728514674830),(985,463901001410535466),(986,828762948495417479),(987,508942495779250208),(988,1080949679992873053),(989,8855139778499468304443),(992,8965991420966902775942),(993,562985691509096496),(994,109962371203209),(995,8560077448862814265434),(996,846779546028187787),(997,16980541611),(998,132506990739601),(999,1139547611231568050),(1001,80273610948698),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,837749804301860922),(1006,12953518240),(1007,130305081442464),(1008,139102986444960),(1009,1040432131049119914),(1011,106115489980576),(1012,139101174358176),(1013,1116998272918667321),(1014,1040432131183337622),(1015,136351656386614),(1016,1116998272918749241),(1017,7121294494496553648182),(1018,14315123807345938333762),(1021,102814740168794),(1022,1139547611231699122),(1023,1094504467595583658),(1025,517964540790104090),(1026,1139547611231748312),(1027,1121524407836917846),(1028,139104395829424),(1029,139104395731104),(1030,1044962120432017583),(1031,1040432130981970062),(1032,1035891143059628115),(1033,1089997560506671187),(1034,1134992872366907451),(1035,562985690770702365),(1037,15503745190),(1038,544997684231585830),(1039,80273610948686),(1040,1053905541636317280),(1041,102816686727315),(1043,132505715417264),(1044,139101174431901),(1045,16912711773),(1046,15772238013),(1048,1085464275340427320),(1049,4612167953619255418909),(1050,292764765259038737),(1051,16174678125),(1052,132502963200105),(1055,1134992874514612256),(1057,2170465435547780508135207559380998),(1058,66498779238544706291048588),(1059,544998782736703544),(1060,4612231007314721300512),(1062,139104597450940),(1063,55616491363022193669849224),(1064,1116998270905163831),(1065,7158160955549590634634),(1066,563016481593065532),(1067,463924642386993199),(1068,6272586602632224104499),(1069,1116981224716836919),(1070,131947838431249),(1071,129207784038539),(1072,16106922001),(1073,544997684231733304),(1074,1139543212648317098),(1075,139102985822269),(1076,1139544862318485724),(1078,139102986403957),(1080,12685009038),(1081,517946946456313882),(1082,1094503917570900114),(1084,139102986403949),(1085,139102985756733),(1086,132506990731465),(1087,16175136817),(1088,1134992874514653275),(1089,282280555275775397087943393307),(1090,134702590533720),(1091,9187577545770603921478),(1092,128101225529400),(1093,1044940678478299200),(1094,91812979466262),(1095,563012083009683516),(1096,9298023807093211668567),(1097,7084252354570109820987),(1098,121510599155912),(1100,9298280542513911234761),(1101,544999332425170969),(1102,4612231017210057261081),(1103,102814672379947),(1105,129204361674891),(1106,1139547057717436570),(1107,684627416971264024),(1108,106115221422129),(1109,9150454358654328242328),(1111,1094477526070509718),(1112,136905573728361),(1113,1094477526070542490),(1114,106115422830746),(1115,9335137998014409965762),(1116,15906332826),(1117,14564253830),(1118,133605831188693),(1119,110016824881923523581935690),(1120,1094498968359362743),(1121,563016481593032760),(1122,563003285842837578),(1123,2028466290842674116885172300431366),(1124,562985691307573277),(1125,4243192534800615694363),(1127,100063276326966),(1128,563012083009732682),(1129,136905372786864),(1130,869298094524833945),(1131,2028466291749516060052333485178886),(1133,8891875627465789669401),(1134,8523269556600267137170),(1135,8596975459854200217740),(1136,563003285842771994),(1137,614091408131747421801937494054),(1138,693638465322098830),(1140,657604719695413345),(1141,396364601266618375),(1142,5906292803),(1143,123314123386402266375880770),(1144,463919145969901590),(1145,563003285641101341),(1147,16175161489),(1148,563003285842886688),(1149,869297544769020057),(1151,1085473625686147217),(1152,436899196600328218),(1153,517972787999858726),(1154,436884902009831449),(1155,463924643528040486),(1156,87970459901975),(1157,544983387359035417),(1158,436899747295928345),(1159,1121530462130856089),(1160,126455515504777),(1161,1035929081647349934),(1162,544997684231815238),(1163,8891812585319558627398),(1164,1044962122311205058),(1166,1121530463808970968),(1168,307039355139028688265290203164),(1171,7158178974896976429231),(1172,436896998114123801),(1173,106113610784913),(1174,1139543762806857929),(1175,414381199000723527),(1176,3837386685927263756335),(1178,106115422896285),(1179,132506990280809),(1181,136905372827879),(1182,436884901674221593),(1183,76169041687463665823301664),(1185,292766415130460189),(1186,481935743771099215),(1187,132505983885488),(1189,12550815898),(1190,1121502422705299616),(1191,103366643826845),(1192,9187573055923462799573),(1193,1094504467595583690),(1194,106114684551325),(1197,15089909585234358575138),(1199,102265051635847),(1201,133603012305043),(1202,97311141625888),(1203,720662262310920334),(1205,869290945887281238),(1206,106115489857593),(1208,4464580493531110973495),(1210,1090003058870198351),(1211,702630266581557309),(1212,20771621605574722358532351492748804162),(1213,837758051645251642),(1214,16617195862012337906097615151594356742),(1216,277330306866276256178634031138),(1217,9297942706013082640430),(1219,106115422879904),(1220,132504104689824),(1221,16980541660),(1223,136903694680181),(1224,9187451394952519974969),(1227,139103993299101),(1229,1139532215182966941),(1230,112434676561689027271131220),(1231,436884901942657053),(1232,124802287943730),(1233,139104396083420),(1234,5608373201693344792600),(1235,136128068501605072126751667837006543773702),(1236,8929066404872709161106),(1237,1121529913046376658),(1238,16644776141),(1239,1080992560543703119),(1242,3800470679781707800623),(1243,562985691509030944),(1244,463919145969926223),(1245,16174817440),(1246,15772180667),(1248,129205569806490),(1249,16617195862012337906097615703833329682),(1250,1094477526137757831),(1251,76472675203001665288863776),(1252,4243215057748501389391),(1253,1121502422705299632),(1254,8929061901822569136274),(1255,1089998115900416135),(1256,9187307274266684833842),(1259,1044962122311344322),(1260,1121515617918664857),(1261,1121502421899804825),(1262,1121502422705111193),(1263,1121523865061171353),(1264,562985691509096480),(1265,139103993299131),(1266,8634098644228005576842),(1267,1089974476467519658),(1268,842273746773524627),(1271,75264524642054431891218464),(1272,106115489988765),(1273,1094478076094898330),(1274,1094477525197996179),(1275,1035894441594593369),(1276,1121528813870317752),(1277,517963990832963606),(1278,517963990832963654),(1279,16980517057),(1280,139104597016753),(1282,138554908754137),(1283,9298280542513307263160),(1284,1089973376754573478),(1285,72841581052917193925599279),(1286,124801549918246),(1287,414381199000559645),(1288,100065222598710),(1289,846779546028163211),(1291,1115162498626680012456213617927265916492685338),(1292,819741454247182390),(1294,1080963972637048849),(1295,100063142076470),(1296,16107618358),(1298,1116992773347090489),(1299,1058448728716075162),(1300,1094503917571096746),(1301,96768768458795),(1302,131953609941046),(1303,1058448728715903115),(1306,563000535318700064),(1307,117269494144196338226946082),(1309,436899197540114461),(1310,292766414929133593),(1311,122105197422654854925770786),(1312,75259875414005870571700246),(1313,702614873418768417),(1315,792729752825897095),(1317,132502896590990),(1318,14564352146),(1319,11745411214),(1320,129207784259722),(1323,106115221553297),(1324,873801694353686703),(1326,990879889489084564),(1327,17780452848007418070235588965379039238),(1328,96218677100583),(1329,522480785270726711),(1330,16175169711),(1331,9664602208),(1332,96216864923744),(1333,873796744135131270),(1334,8966135548799832473746),(1335,79172421288015),(1336,8929066404873044705419),(1337,1040432681274695830),(1338,8523413684433464967302),(1339,684600475714592801),(1340,136905372786877),(1341,292766414593564689),(1344,15772434634),(1345,1040450824424702118),(1346,16980222109),(1348,4280162589091381600311),(1350,517946396499173414),(1351,4169256924873861890073),(1353,132504104689848),(1356,127008760782983),(1357,292766964282294289),(1358,100615448510550),(1359,100065759912075),(1362,873799495061913738),(1363,1098993769745629280),(1364,562982392705753130),(1365,84122774093914),(1367,100615380688935),(1368,1053905541636317274),(1369,522480785875066930),(1370,136905372827849),(1371,1139547611231699156),(1373,105560700362816),(1374,16107700288),(1375,131954280882240),(1376,16980517009),(1377,463901001410535438),(1378,1080969470195392576),(1381,702630267789516861),(1382,1058442681200525451),(1383,132506923581610),(1384,1099011915513610422),(1386,463918595677175822),(1387,8855473044873370222606),(1388,211690075019395083),(1390,132502896590993),(1391,102264245854266),(1392,103366643761291),(1394,105562780868672),(1395,824256600088977543),(1396,1135043461848514738),(1397,864787345521631296),(1399,16174678187),(1400,1085474174569595026),(1403,864793943195304000),(1404,864770299802542144),(1405,127008760971398),(1406,127008760971407),(1407,96218744406158),(1409,1094503917571063974),(1410,1035933472713662528),(1412,105560029061184),(1414,1139543759182545066),(1415,12483428410),(1416,133048558166033),(1417,16980517039),(1418,139103993348271),(1419,102816082509966),(1420,85221144526906),(1421,85769491062812),(1422,131951865110556),(1424,16106922074),(1425,1116976276981891161),(1426,837755298839748666),(1429,1035927981665935530),(1432,96217066496016),(1434,16107307105),(1436,1053921484756230223),(1437,79171347497039),(1438,9664471130),(1439,1044935180920160310),(1440,83570467807256),(1441,136349106503777),(1443,563003285641101329),(1444,1139547611231781052),(1445,2028466291749516073564784185065478),(1446,842261101517365390),(1447,1058470169796796554),(1448,131951059796047),(1449,16107307104),(1450,132504641470601),(1451,1179734),(1452,1966224),(1453,131954348794031),(1454,76171476923422911161360416),(1455,132506923581615),(1457,15906234534),(1458,544997684567400496),(1461,9335043381186522202257),(1462,1121528814205984944),(1463,481935743771074586),(1464,486447590205251631),(1466,1974461),(1467,517972787932479526),(1468,414381198463688733),(1469,16174784688),(1470,10201538649),(1471,136349643120727),(1472,1121502422637977753),(1473,16644243545),(1474,9298212923638247186507),(1475,83569393999950),(1476,1053925882802675799),(1477,1089954680358510679),(1478,1080947479962837016),(1479,1080947483117035607),(1480,139101174210617),(1481,139101174431919),(1482,96768768655499),(1483,103366643802251),(1484,436899197607362634),(1485,84122774093878),(1489,132506923163790),(1492,73146875099735434166681735),(1494,9150454358654328373400),(1495,138548129792097),(1497,85771571437596),(1498,130303940485286),(1499,468430991934480422),(1500,139104396075184),(1501,132506923171945),(1502,132502963740814),(1503,63228026183758),(1504,8929260061856313491623),(1505,1135033558256771143),(1506,75264635363083714307678358),(1507,133602945056915),(1508,73449327915567977048694848),(1509,7084252339176946802713),(1510,1117024664487215270),(1511,873798943158386822),(1512,16107561103),(1514,792729752423243918),(1515,792729752423284875),(1516,134156727894237),(1517,128102769434758),(1518,133050571571297),(1519,9150675058121249792105),(1520,63228361768982),(1521,133047350132758),(1522,1135040155125456982),(1523,481939042305957930),(1524,16980517040),(1525,129204428857510),(1526,16174669995),(1528,522480785270988887),(1529,1139547061408899260),(1530,139104127246514),(1531,106115422945455),(1532,7084234324780115484736),(1533,4464630041924447559750),(1534,544999334170386488),(1535,106115489857681),(1536,102815746990234),(1537,1094478076094898346),(1538,123314603015258981706301506),(1541,1139547061408465073),(1542,129207784317098),(1543,73448811145479500027363354),(1544,9298280544163245916344),(1545,1135044011537268920),(1546,517946396499173398),(1547,824242304827080728),(1548,9187564043226314096814),(1549,139104395731128),(1550,1139547611231748280),(1551,8486340006664909479994),(1552,7181434955),(1553,4243215040154167599151),(1554,69520392784293677801554054),(1555,435807788576083382161075789874),(1556,468430990793433135),(1557,544988887400054809),(1558,8928908745346887942176),(1559,702641815480746077),(1560,684626314707345437),(1561,9150620988537844391975),(1563,106115489988753),(1564,96218677297287),(1565,1094503914685292727),(1566,508942496047685664),(1567,265742617134940179),(1568,1121530462466408600),(1571,563013731606028348),(1572,5755816532299695390737),(1574,102266796662923),(1575,544971292731113504),(1576,869298093920878737),(1577,56826413437437686773571754),(1578,130307631538351),(1579,130302866497678),(1580,6936696433977169379421),(1582,122408351372412926619615298),(1583,123617277192009961460531234),(1586,20771215915288153484462613428554760226),(1587,96218677125262),(1588,1040432681274515591),(1589,837770698042949747),(1591,468430992672481327),(1592,102816082436238),(1593,1121530463808970936),(1594,16175161519),(1595,689133765914607702),(1596,131947905597519),(1597,133605830836370),(1600,91812912316438),(1602,138554572243041),(1603,132506654941360),(1604,4612122917624860639257),(1605,1116976276981907488),(1607,436899197137412125),(1608,96768768688143),(1610,34760565381070958293868591),(1611,66498926925102680015872140),(1613,9335174031210683621558),(1614,47283362340893),(1615,1139547611231649980),(1616,108807751488354105707266086),(1617,1139547611231649981),(1620,98410317701146),(1621,2028404386284037923464322595741730),(1622,73446855664506345412321306),(1623,1116998821265514582),(1624,139104597401793),(1625,68725987057750),(1626,355820107844632593),(1628,1134986277444886544),(1629,481917599077490714),(1634,139104395952315),(1635,4464404830053214715921),(1637,9150404794861318774800),(1638,74960116079503923604742176),(1640,76171181775474298347446304),(1643,136129065361742301695282042986566703767586),(1645,963145159215540232415275663375),(1647,139104395952285),(1648,8121000024),(1649,85767141941275),(1651,94011398602766),(1653,9335142502711602667702),(1654,15571148995),(1655,1090000315057922230),(1657,53332421484570),(1660,102814874550411),(1662,129207784399002),(1663,4612231017210728603704),(1668,1139547611231772829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x694158828f03cd 0x87c11b81730d9e 0x1764068826d04de 0x934013869500aa) (w 0x1bca126c0270df6 0x1224240832f13fa 0x96637f84690a9a 0x143c24482650905)) (q (w 0x9cc2a585170a9a 0x137c20e884c851f 0x145c2a68489158a 0x93413982c98a96) (w 0x1c0437a86f107ee 0xb3e01386ef016e 0x93e1c9824f0df9 0x23ac25b81a70495))) (q (q (w 0x1bcc1fb835f0866 0x9cc12c828f08b2 0x1bdc37883f7049a 0x33402a86f50cf6) (w 0x1bbc34a80b70e02 0x9c37d82cf0e06 0x92e0e984f0834f 0x116428c81f90e05)) (q (w 0x9b410f85070a0a 0x230c164870283f3 0xeb406881f904e6 0x1bbc0d380550de6) (w 0x1c0437883f70dfe 0x7e601386f5016e 0x1f5c37e81b9159d 0x1bbc37a89630726)))) (q (q (q (w 0x118c02a8c69004e 0xa3c06681a703f2 0x15437a86f107ee 0x118c01380b70e02) (w 0x9e0d380cd03f2 0x1d1202ac1651669 0x1afc3b68767192a 0x1cfa05bc7330ed2)) (q (w 0xc0a066cc3311c6 0x9c0ad816585ca 0xb041148474834f 0xc0c36c875f0eb6) (w 0x240a0dcc15b0d7a 0x27243bf41f982fa 0x1a1c016424d8e72 0x2724094835f0dbe))) (q (q (w 0x27ec00f830b19c2 0x1cda016c3f713fa 0xb436a86b91846 0x782016c3f7049a) (w 0x6940be87911416 0x1e0c39e878b17be 0x153401686e50d92 0xb600b80cd07ee)) (q (w 0x1d7c3ad8c950eb1 0xb439886bd002e 0xb6c6758536805b 0x1d9c61186da819b) (w 0xb601686bf0eda 0xb2094c2e517e5 0x69c1398297019a 0xec401382ed01b6))))) (q (q (q (q (w 0xa342448086819b 0x1b52043c6e10e72 0x7840438c95034a 0x56c08c830703ea) (w 0x1af2043c1b902fa 0x69422d84b706be 0x69e35886b90d8a 0x22a40f04087810e)) (q (w 0x1e2c0d2817d02b6 0x21c126c6e50d92 0xb2c46a8668810f 0x1e1c11484750582) (w 0x1b7c361877f0f06 0x19ac16088d484b3 0x14640dc8675188e 0xa36370878d0f1e))) (q (q (w 0xac425b84210a0d 0x140a147c1a50452 0x10cc0ef84b714be 0xce41af82770a86) (w 0x1b5433c86e70dd2 0x2ddc1a3830b051e 0x116c23c819f08da 0x69c14681b902fa)) (q (w 0x964043802d049a 0x65a043c2ed01b6 0x1a243ba874b066a 0x277a0cbc7390eb6) (w 0x240c0cb419f940e 0xcd435d41a782fa 0x1ae4362845b08ee 0xeb43a441a7834e)))) (q (q (q (w 0x19a42218759128a 0x1cdc3bf824d8f0e 0x24c43a741a7834e 0x69c36487830e7a) (w 0xec45c0819f0912 0x1b140cb877e833f 0x109c0ef8bbe832f 0x13ec00d816b01e6)) (q (w 0xc1c0fa8ac303c2 0x23ec440817d02b6 0x1d0a00dc17d16ee 0x6c0efc731192a) (w 0x11b40be8b77068e 0x140c10f87aa8037 0x6c36586cd0a32 0x65c0d3819f08b6))) (q (q (w 0x9c066808711f6 0x93439b401b8762 0x21c47d81970036 0x6e01383b1019a) (w 0x3cc0ad88a909f5 0x110c3af835f0852 0x1e2c3cc866f02fa 0x6c36487830e7a)) (q (w 0xec4013808711f6 0x70c4f3401b819a 0xb640b08087860a 0x12dc2e68842833f) (w 0x116c64a835f0ea2 0x69e0be8b770616 0x1cbc39f8cff0e81 0x9845bb801f034e)))))) (q (q (q (q (q (w 0x11b412e82230456 0x77c22d817d08f2 0x6c1398297032e 0x7e01383b1019a) (w 0x70c244848b167d 0x1fcc28c89e70a92 0x33400f86cb0d9a 0x9cc14b802d0542)) (q (w 0x36c01382ed0036 0x27dc461401f8762 0x33400f87850f0e 0x9c00d8273052e) (w 0x65e16b82b8803f 0x65c0798b6f0ebd 0x87c0cf866f0886 0x1e2c3cc817d04ba))) (q (q (w 0x7c36487830e7a 0x6c1398297005a 0xec401382ed01b6 0x6e1d880b7019a) (w 0x19ac17387df0ae5 0xeb45448c8f0a2e 0x1b14370815b002e 0x2cc29c401f8eb6)) (q (w 0xb9c14b8575024a 0xaaa016c15b1052 0x69411484e710f6 0x10d4079802d0cae) (w 0xeb44a2842b085a 0xd7c1d88027002e 0x2de0b98a8c8167 0x20a44cd827306a2)))) (q (q (q (w 0xac40798ce3005a 0x1b5438381a50452 0x7c00d84690166 0x1952059c3b1004e) (w 0x323c21680f3005a 0xd7c46789450856 0x7c05986b10d72 0x2bf409c402d804e)) (q (w 0xac40b980b901e6 0x6941148a8d182a 0x56c0dc86d904e6 0x7c00d80b388d2) (w 0x1af41d8802d004e 0x3142c1401f805a 0x3f43c685e51482 0x109c28c845d06c2))) (q (q (w 0xeb45448529118a 0x46411486890e36 0x1b1439c878f05de 0x177c2dc402d8dc2) (w 0xaac12882d5099e 0x69411484e71512 0x10d421886e90726 0xec41af8945118a)) (q (w 0x277439f40cd875a 0x2a2415585190582 0x1b543a081a50452 0xbb40ad8119019a) (w 0x2312066c3b1004e 0x1ae4366835f119e 0x6c239802d019a 0x2cc013401f803e))))) (q (q (q (q (w 0xec400d801f0eb6 0x302a00fc01f0d7a 0xb6c1828303052e 0x33659c8738805b) (w 0x7c0ad82d7010d 0xe9c215401f804e 0x1224475899d01ce 0x13dc3cb803307ee)) (q (w 0x9c00b83930f22 0xd7c372868d0e46 0x17ec2f284690ab6 0xd7c25b845f0b96) (w 0x1e2c1d886e5034a 0x1b40f3411988e6 0x23842c380e702ea 0x179c08c87991552))) (q (q (w 0xd7c25b845f0bca 0x1c8c3bc86c908e6 0x1e2c37281a50d1a 0x1cf400d875f0762) (w 0x16d42b44119803e 0x1e641608331066e 0x1d3c0168087023a 0x251421480f902b6)) (q (w 0x1de41d8835f086a 0x67c337878b0d1a 0x7c39e81190ebe 0x157c3b8401f804e) (w 0x1d1414b8a890a6e 0x3ec261866511aa 0x2cc160876d09ce 0x69411484750562)))) (q (q (q (w 0x1ccc00d80270db6 0x1db435f83b10ed2 0x20ac4a2401b803e 0x56c3a2802d075a) (w 0x67c3aa876d0ed2 0x9c00f87330036 0x9c0ad880a8037 0xb610a8b34803f)) (q (w 0x56c00f82e5060a 0x27fc59a401f804e 0x19c44198760810f 0x2ce373878d0f36) (w 0x9c0ad89bb004d 0x3403f896681f3 0x72c4ed41198012 0x9c08ec2970606))) (q (q (w 0xee41e68844833f 0x4aa0d3c23d0a22 0x69c29e83dd07b2 0xb8c10a81cd0232) (w 0x12142de411992aa 0xe4056818f0682 0x24428b848900ea 0x7442d6854d011a)) (q (w 0xfdc182830704e6 0x4640598b35042a 0x5c00d83b1004e 0x15400f80f9033e) (w 0x9a00dc02701f2 0x6c013815b1312 0x7c0168986803f 0x7c02a80270036))))))) (q (q (q (q (q (q (w 0x3ec3aa401b804e 0x25541608665055e 0x85c00fc6db060a 0x299a02ac6db034a) (w 0x1543b5801f042a 0x9c36d81a502b6 0x7e00d87690762 0xb5c182821514dd)) (q (w 0x1ccc01389890ed6 0x9c0ad801f0036 0xa440ad83068037 0xa440ad87dc803f) (w 0x6e00d802700ab 0x9c0ad87dd004d 0x1d046718cac8123 0x2ce1c986d50e62))) (q (q (w 0x1d9c39989b50d7d 0x12142338ad70166 0xda419384a90682 0x19403a8071031e) (w 0x7441608017011a 0x1164416835905c6 0xb940e981c5097a 0xec40ad83050036)) (q (w 0x9c048829701f2 0x1d545bc86648123 0xd640488b350db6 0xb8c41682e51056) (w 0x3e400d815b060a 0x9c0168091804e 0x3e410a8b5301f2 0x1d9a016c0270122)))) (q (q (q (w 0x1ccc35f87450b82 0x73c10a87ff166a 0x6dc18289e703ea 0x2d62048c15b05ae) (w 0x24400d40b3842a 0x3e401680270762 0xb603486188037 0x6e01380550035)) (q (w 0x15d2013c2d717fd 0x53437e40559882 0x102439f40918c92 0x58c5ff40f98c76) (w 0x189c20486068233 0x4ae22b80f9072a 0x30da0cfc3931115 0xb9404381a7842a))) (q (q (w 0x18f40a58618810f 0x18ac0a586088373 0xb940d341df9862 0x21c12786ee849b) (w 0x28a40e48952810f 0xe5408c8cb8849f 0x10243cd425988ae 0x46430d42778c9e)) (q (w 0x115c2198bae8233 0x4ac2198276851b 0x193c1fc875284ef 0x9de13b828c851f) (w 0xa365c683f918f1 0x55c14982e30605 0xb8c1ca81188593 0x962167c7310233))))) (q (q (q (q (w 0x6c5c1874105c6 0x2e0c16788f903b2 0x96616481d90036 0x20fa164c2c10be9) (w 0xfe432242cf84b2 0x85c16489ca85ab 0x76400d82cf051e 0x6c64582591056)) (q (w 0x96612c882b03b2 0xb3c146c28d170d 0x96612c81d90036 0x197a164c12d0ca5) (w 0x1f72167c63b0282 0x2cd216cc2590276 0x4ec1828217034e 0x19b217acb7b05d7))) (q (q (w 0xe4c18ac6490282 0xb8c19dc2cf0673 0xb6417582ff05ea 0x96612c81d90036) (w 0x77c16cc1070575 0x4ec18281a70386 0x96c2b442eb85ae 0x67a17ac74104b7)) (q (w 0xe4c37e821911be 0x52c32c861100c2 0xfe447c813b0282 0x1c0c37980450dde) (w 0x6c04382590c6a 0xf6c05a404583b2 0x2244090c121024e 0xaec15c81c7046a)))) (q (q (q (w 0x16a20cfc10705ba 0x6c378863507f2 0x504043825903b2 0x114378819f0cb2) (w 0x6c04382590c6a 0x85c59a404583b2 0xa44574087842a 0x9660b18512833f)) (q (w 0x32e43b18b23168d 0x24aa095c12b04ee 0x1e7c3c942ff82c6 0xd1e59286d88683) (w 0xd464898bc11411 0x158a1b2c3930e6d 0xfe43a6436f898a 0x2e243a5438d8c92))) (q (q (w 0x18cc1fc86d6878b 0x18ac1fc8660879b 0x4c0c68aa487b7 0xcee19d845687bb) (w 0x92e10b824b0609 0x305a200c2ed0089 0x42467c440581a2 0x96612c80188213)) (q (w 0x4a2207c15312cd 0x294051412989ee 0x10460b68caa8147 0x2ea20ccce10831) (w 0x35c5e7441d8432 0x1c8c4fe8708883f 0xb5c0d344258616 0x11962628768887b)))))) (q (q (q (q (q (w 0x1432237c49d10fd 0x3ec3394475862e 0x1dc441588548923 0x1d62249c76f0eda) (w 0x12561f489fb066a 0x300c24bc1c30609 0x3ec3ac449b85b6 0x8d400944a38cd2)) (q (w 0x132e0c48bcc8983 0x133e36b83f70db5 0x134e0de89bd0099 0xea002c005045d) (w 0xfdc3a9422f96aa 0xb8c3f344d78ee2 0x139e148830689c3 0x1daa27dc3930c81))) (q (q (w 0x144e3c9874d07ee 0x1d82267c4cf0dcd 0x5cc481451f886a 0xc1424d8c0a8a43) (w 0x6bc0f6449b85b6 0x1cc566452384ca 0x14960a5861080e7 0x2cc2296c0791669)) (q (w 0x18ca29ccaeb029e 0x17222a2c6cf029a 0xb7c15d454798be 0x130415c4555836a) (w 0x42c08385f88abf 0x43408585f28adb 0x149629286348ae3 0x157a0a8c1510de5)))) (q (q (q (w 0x914101458b85c2 0x33cc156839d077a 0x3ec64782f908ae 0x80e1628435133e) (w 0x141a122c3350e79 0x19a1cec16d02de 0x9143c14067875a 0x226a122c9fb07d2)) (q (w 0x284c2af43bd8516 0x164658286ee8abf 0x164e0a7814d0c0d 0x2bdc08681470ad9) (w 0x165e22d8be68adb 0x1a6432c81450c21 0x16ae0d781f28b33 0x13b22d7c1bb057d))) (q (q (w 0x260c35545b183fa 0x16de24e89d68b6b 0xc6418b801114d9 0x170626880568b73) (w 0x1d8a2e7c8510d65 0x17663c7874116de 0xd9a248c4910ec5 0x2cec3aa436786ee)) (q (w 0x1bbc0a786168bbf 0x53c37945e78e66 0x53c31045e98c36 0x18261c987948beb) (w 0x223a32dcc850ee1 0x131425a8b6f054e 0x29dc37942a786be 0x1bec0a686468cbb))))) (q (q (q (q (w 0x1a4e1c986da8d13 0x112a34ccca9181d 0x32d2225c3270652 0x1da234fc61b034a) (w 0x52430e45f58bea 0x79a0a4c5930c82 0x2dbc3b441e782fa 0x1bc4a345938e66)) (q (w 0x2c843aa46a986ee 0xb2c07d86988d5f 0x9fc0bc82608d33 0x1cb657286fc8daf) (w 0x1332232c4650ed5 0xd7c468477582ae 0x1a2634487688f13 0x1da43328c2116f1))) (q (q (w 0x1e4e10981f08f1f 0xbda3cec213190d 0x149437a47ab83fa 0x2ed427845258292) (w 0x1efe52186ee8f7b 0xe4c37e81470cd9 0x1bf23e8c4570f7e 0x25dc3a047bb8f76)) (q (w 0x1f960d782ba8fbf 0x252a3f3c18b148d 0x68415e47f38f82 0x1b5434986e2857b) (w 0xe241af89ae8d27 0x119623287708fef 0x1323fcc1610539 0x200617c81f50582)))) (q (q (q (w 0xbf240cc1a117cd 0x1efc39948019002 0x19b40a3876a8f7f 0x27cc0298c02904b) (w 0x127426f8c10905b 0x7ca417cb6d18e6 0x8d413480130052 0x249c29182be8053)) (q (w 0x11d2291c1ef026a 0x124437444758632 0x72427848338bb2 0x6bc16d89e689e3) (w 0x20f60d781d69077 0x210620184070b91 0x9cc0fa82310761 0x8c617d8c3d05f2))) (q (q (w 0x7b457d81b308d1 0x1db2421c20b0fce 0x73c46940998132 0x13545b648459276) (w 0x214608f80889097 0x21ae06780cb0bc5 0x48a437c10d145d 0x1bd243bc05b020a)) (q (w 0x27ec3794045808a 0x9b40c384c090f7 0x84c37e487f84de 0x29342ab48818c22) (w 0x98c15983ea9117 0xe941d68aa68567 0x225e1d6842a9123 0x226e03182130119)))))))) (q (q (q (q (q (q (q (w 0x33b2450c37706d1 0x30435948a9893a 0x28942e748ad8c6a 0x233611482b08b9f) (w 0x1c72468c0410af1 0x33b448c47af8f5e 0x181246cc49d11ab 0x1552302c00f0022)) (q (w 0xeb41f54555821a 0x1b6c4a1866491bf 0x2132471c6f511c3 0x2e1c486484d840e) (w 0x15dc00d842d0c76 0x13cc3998207041a 0x23d61068a5891cf 0x239e37784df11cd))) (q (q (w 0x1bba47dcab50659 0x10e434c45f78bee 0x23f610481f08d33 0x23a489c3ad0a09) (w 0x5a48cc077006e 0x1bc2273c01909ce 0x6c31e491b993a 0x18f410784e6923f)) (q (w 0x5c20081410762 0x1d1409d82590cc2 0x246c013c13b004e 0x41c03c8b1684b3) (w 0x53431e801b09cf 0x1bc412c86610e8a 0x6a013c0270032 0x6e4378866112d6)))) (q (q (q (w 0x18643a2814f028a 0x31dc09c4027804e 0x6c03c87c9081e 0x5c16e815f020e) (w 0x234a0dcc63d02bf 0x8240264259841a 0xc0a3e4c1af05ae 0xa642ac491b825a)) (q (w 0x249653c88f49247 0x249e2d189d91881 0x134a47ec13111f9 0x6e2269c1d3039e) (w 0x205c17e866104f6 0x279a0dcc6bb004e 0x205e0e181cf1692 0x2002495cb7d10c5))) (q (q (w 0x1e409c4933837a 0xb6c0d6872e9273 0x5c2d2874d0422 0x25060ce8980835b) (w 0x1c2c400c1af1001 0x1fac3788017004e 0x2caa0d6c53f035a 0x83400b8949835e)) (q (w 0x24944a9c5a50e9a 0x5c38581ad0ea2 0x1d420d6c5a50e9a 0x25562d2874d04b2) (w 0x7d41088c4f0de1 0x16943a686bb004e 0x25663f5854892af 0x13427a82d70912))))) (q (q (q (q (w 0x1d3400b870b12ae 0x2322026c53f0b4a 0x14fc01386f10fd6 0x256629f895892af) (w 0x25545f281af0099 0x3282026c1ad002e 0x1344a941ad84aa 0x254e5868016809b)) (q (w 0x254a4aac50b09e5 0x254e2348017036e 0x11a24aec2810a95 0x5c16b801719de) (w 0x15a4659874492c3 0x259e16087530986 0x25a66398a0513f1 0x25524b5ca790ea1))) (q (q (w 0x9c4b3896b04fa 0x5a4b3c6f108ce 0x259c23481b713ce 0x254c00b86bb12c2) (w 0x234a4a9c5a50e9a 0xb40f149618432 0x25665f28958805b 0x5a016c1b90059)) (q (w 0xb434e4967836e 0x2b3c3a6402d809a 0x259e4a989670b4a 0x25ae2d282170e99) (w 0x13cc0e981c913cd 0x5c2d2874d12d6 0x1d24403848292d7 0x1a40f28ac302e6)))) (q (q (q (w 0x313c3a882190c32 0x2fa43a6802703ea 0x254c2d2874d0d76 0x1bc4026869d0e5e) (w 0x201c3a8495392d6 0x1aec244895903f2 0x13434e874f0b4a 0xb040d089e6809b)) (q (w 0x13d40fa82fb005a 0x1bc44a98753009a 0x1cbc4b3874b12d6 0x16943a68027002e) (w 0x16944ff874c805b 0x7e61af84b4809b 0x2d243f5802712a9 0x16943a682df09be))) (q (q (w 0x1343788017005a 0x12d610c84f4809b 0x1a763a980271191 0x254e16e86610de2) (w 0x254c48fc27b123d 0x5c02686bb0de2 0x254e00b82d703b2 0xb5c16e89570cc1)) (q (w 0x169400b88070ea2 0x25224abc04d0ea6 0x254c1d88959841a 0x11cc00b85a50e9a) (w 0x32bc182495392ae 0x255e4a9804d0ea6 0x1a76378804d0d39 0x19840af8cc70c31)))))) (q (q (q (q (q (w 0x1bc435d80270d3a 0x1a765c1854c82bf 0x57c3f587510912 0xec20afc7eb0ea2) (w 0x255c0af87eb91ea 0x5c2d2874d0e16 0x14c405d415f92a6 0x283456849578e16)) (q (w 0x1d34244802d12ae 0x57c40386bb02fa 0x9cc44549578b4a 0x143410f823b04ba) (w 0xb400b86bb0a1e 0x1aec0ec891e805b 0x87c4a786609117 0x1bc4445825d1192))) (q (q (w 0x16f401685511526 0x1aec013817d12ae 0x254c00b804d0ea6 0x57c403874d093a) (w 0x1d3438587eb0b4a 0xb64a980170b4a 0xbec16882d90cc1 0x9c0e182170de2)) (q (w 0x254c00b804d0ea6 0x16943a6802d03ea 0x115c1cf8c5c802f 0x15643a2817107da) (w 0x1d44139827904ea 0x6e462782fd0c32 0x9c38486810e8e 0x1d4c0fa80170d76)))) (q (q (q (w 0x85c378402d809a 0xb62d2874d005a 0x5c2d284f50e99 0xfd42e44017805a) (w 0xe44602402d87de 0x3ec16282ae809b 0x6e60c981f282bf 0xf921c8c2c70ad1)) (q (w 0x5fc23e456991ae 0x118c528417f88c2 0x72c0e285228c33 0x61c2af46618e42) (w 0x61c2b886610e42 0x157c0e581ec8abf 0x16aa330cb970376 0x157c4f485f300fa))) (q (q (w 0x15c42d7455f8cc2 0x157c06a80d70be6 0x7cc03d80288ae3 0x157c390857104d2) (w 0xa40dd841e8053 0x1b3a014c55f0e42 0x253a0ddc6e704fa 0xf8c40e441f843e)) (q (w 0x15c60fe81e08abf 0x8240d782d718a5 0x12c438d45ab97ee 0x125a2d7c30d0622) (w 0x41c17082bb02ae 0xb6617082d88cc3 0x253a35dc65d0ea9 0x70457047eb85c2))))) (q (q (q (q (w 0x46e08d88508383 0x129419483530a75 0xf9a29dc2371826 0x1f4c3ec83ad07f2) (w 0x8d411b80b90bc6 0x1cba202ca9d080a 0x1cf439c873700ce 0x20843b345e38e62)) (q (w 0x20861fc8606903b 0x237a2c2c5850059 0x21ec3784851866a 0x1012445c6ff10f7) (w 0x2acc3ad440581ae 0x2acc33548c98ebe 0x6d45ba8ae091bf 0x11942d8491f880a))) (q (q (w 0x1daa2d8c6f50ed6 0x2bec29d494f871a 0x1c13482670aaa 0x8dc2348405123e) (w 0x253c1c985b08a77 0x14141d688c88b63 0x254e24a87309193 0x2f8a4abc14d1681)) (q (w 0xbdc4ab864101c6 0xb041d881fd187a 0x274444549678382 0x1bfc37886f3075a) (w 0x253c4fd488b92ce 0x222c3c8875d0e9a 0x87c29d88a31382 0x9a413380b9046e)))) (q (q (q (w 0x101408680d1123e 0x101656586f484cf 0x64613789690321 0x29e409c813b19a1) (w 0x33f425f846700a2 0x6d415d88b90212 0x115c3b5453b821a 0x64424482f50b62)) (q (w 0x30f417c82731826 0x1c404641918582 0x304a17ac13b0292 0x119c139826f08fe) (w 0xbd40c88cfd0a76 0x148c00d83b1008a 0xaec41581d10396 0x1c13381b50212))) (q (q (w 0x22d411b810d001e 0x1d12084c10d036a 0x1db40c8c7551006 0xb5c48d8652836b) (w 0x190444e87448a47 0x14ee3b7876d0ee2 0x100435685b50a95 0x9cc1498b830a76)) (q (w 0x16ac00d82370a46 0x2294096849a8a77 0xa4c164894c8937 0xb2616b853b0936) (w 0x125a24dc1bd0979 0x65c16b82b7025a 0x2e4a164c2c9032f 0x2e4c1488b83110a))))))) (q (q (q (q (q (q (w 0x7ba29dc2e50ae6 0x1fa410481c90262 0x137c1a0453b8a76 0x14ec1a045ab8a76) (w 0x14ee10485ab09e6 0x58e27081631685 0x14ec3b0815b04ed 0x1f722d5c15d0276)) (q (w 0x23cc5c185b18522 0x295a2dac6710f36 0x19343138291041e 0x16ac2da8141028a) (w 0x58e29d81630ce2 0x31422d5c13b0b61 0x77c2d8c07910e2 0x4ec270813b0b56))) (q (q (w 0x4c443845ab8762 0x16d610483070602 0x74c43884f30a59 0x20fa296c209060a) (w 0x7c5be852d02ae 0x16ac104853b02c6 0xa4c2da41638762 0xa4c0ec81628527)) (q (w 0x1e8c5be854c82c7 0x8240e281ed0312 0x58c3b582930ede 0x14b62da829104e6) (w 0x14ee3b7892b0ecd 0xc1429d818911f9 0x16d413982910a5a 0xa4c0b182090ed6)))) (q (q (q (w 0x14b61048bbc8523 0x2df413988890495 0x1dbc00f85b50262 0x58c14982910a5a) (w 0x1a640da401f8412 0x1dc43aa866501f6 0xec441584010db6 0x2fa40b1c2c9003e)) (q (w 0x58a0dac21713e2 0x6d60da82e505c6 0x299c17f824d02c5 0xec40da84010ed6) (w 0xbfc533401f803e 0x2bec54c8a4e82c7 0x1c82148c189036b 0x3041f442939152))) (q (q (w 0x14bc50042c987f2 0x99e133826e8803 0x22ca015c02b033d 0xc5c460419f838a) (w 0x28e05180130bba 0x1bfa0cfc19f13e5 0x14b637d86f91566 0x9aa29dc3f708ad)) (q (w 0x14bc286426784ce 0x16ae27b88e684d7 0x21da2dac1b7159d 0x20b4051465382aa) (w 0x126e269849a8147 0x2502269c8a91249 0x72c40b46ad88da 0x205e0868b168fbb))))) (q (q (q (q (w 0x1aea416c78f0ea9 0x51c101487781b6 0x6f60de81ee8407 0x205a2dbc8a90b6d) (w 0x82c5ea481780f6 0x22264228794910b 0x11e22bac2df0ae9 0x3ec332488b88da)) (q (w 0x22a610f8c7a9147 0x239e10488710609 0x10ac21180f318b1 0x1b8434c866a91fb) (w 0x6dc528491b8eb6 0x1d5434c8664923f 0x204a492c7710db6 0x1bca409c5051192))) (q (q (w 0x1a7e3ad87310d3e 0x1992464c5450db5 0x2ba2495c66d1636 0x126c58a8619189a) (w 0x118c5af84cb0366 0x217c60681ee8997 0x5860b084e090bf 0x1fb4136801b053d)) (q (w 0x6cc5954941803e 0xdfc1bd84ba929b 0xdfe42f8a5086f7 0x1d8a42fc20d0175) (w 0x11940fc4967970a 0x25a63aa87330ed2 0x1ac24b5cca3193d 0x82c5ac41bb8376)))) (q (q (q (w 0xb5c24b82b692df 0x25ce106896e856f 0x1cc43a080f911f1 0x25de219874081f3) (w 0x8e012802303e1 0x1ba24bfc22f16b1 0x205640a865705a2 0x260632788db0f29)) (q (w 0x1ab24bbc9770e61 0x7c00b448f891e 0x30432240198032 0x260e4dc83e70d86) (w 0x199437a81430c39 0xd5c07741438b32 0x1be447886ee86af 0x26161a48a168b33))) (q (q (w 0x1de03b80370d45 0xeb44fe80e107d5 0x263619a8bfa81c3 0x12fa028c0511141) (w 0xcd448a49939142 0x26660fd8a7a932b 0x22aa4cec3ff11b5 0x1bca4cfc01f05ce)) (q (w 0x48a4d8c63f04f6 0x48e12180a90142 0x18fc32589c90c89 0x1cc4489873c9367) (w 0xef431f49bd8e5e 0xef63a186f30ec2 0x19b433887a70cd1 0x195400f8658937f)))))) (q (q (q (q (q (w 0x300a4e5c2810516 0x189a0e3c1d1038e 0x1e40e8c76f029e 0x2cf24e8c13b0272) (w 0x274e22b8bb3086a 0x27560ab815d1765 0x16f244cc4f91131 0x275e286820d16da)) (q (w 0x160613a82790b01 0x79e0d1806b03cd 0x12c24eec0c3187d 0x6121b6c36d06e6) (w 0x1f0c4644185888e 0x24345e549df85fa 0x19040a3863493d7 0x5340a849ed8c56))) (q (q (w 0x4fc33249eb93d6 0x27b44f586f513e7 0x1b8422d86de93d7 0x280e595801a93ef) (w 0x26e23d9c1a50f65 0x10441574a0588aa 0x14bc4934a07855a 0x282628c8a88924f)) (q (w 0x3aa05ac00d0169 0x2fc43a343cb8796 0x11c423587570ef2 0x28361fb83e49417) (w 0x1b6c3b583750ee1 0x284e0048ba886eb 0x67a1e5c3d10795 0x8dc4608c7b0156)))) (q (q (q (w 0x6bc10681ec87a3 0xaec40a48c1830e 0x62c5e64a158582 0x34e0698a12942f) (w 0x1b5c0bc855f0a99 0x1e3213fc48b04fe 0xb8c4f8455f96de 0xb5616a87668daf)) (q (w 0x293a509c4690521 0x11ea50dc5dd00fa 0x257c09c48b19162 0x261a4afc07d019e) (w 0x156c13b4a2382b6 0x216c34e42778276 0x7c13b86bf0ede 0x9de51184f50912))) (q (q (w 0x7c13b849d1291 0x9de4c4815d09ea 0x274234ecaef1655 0x30e242dc0b901e6) (w 0x2643c849d18316 0x86c16b8c369447 0x288e511876d17ba 0x281c12f82c112d9)) (q (w 0x78e0f181e50822 0xb041398a0704c1 0x78c0fa8305060e 0x56c08e879683c7) (w 0x1db447c8b8b07ee 0x78c07f8232823b 0xcc419b838503c7 0x192c06082c91252))))) (q (q (q (q (w 0x1c8c346813b0036 0x1d3c00f86c90ef2 0x1b943af876d0e7a 0x78a0f2c6ab1446) (w 0xcdc21a838513aa 0xb244948457071e 0x1a343258b8b0182 0x7c36487790e46)) (q (w 0x2f720f1c76d0e9e 0x1e640f1815b0b12 0x1cf43a781e5023a 0x1b94355875f0eda) (w 0xe2c247411d9446 0x153412883c70696 0xbe461682fd0a96 0xa2c0a687230d1a))) (q (q (w 0x78e32584090dfe 0x97439e81db03f1 0xbe40fb8921048e 0x130c268878b127a) (w 0x1a3415082e10aee 0x10d4337842d0ef2 0x1edc3c884330f32 0x1bfc0a686ab04f6)) (q (w 0xb0c66b41db823a 0x9ec0a6893d05f2 0x10c40ed86e50e7a 0x1de4391868d085e) (w 0x76e08e86ff0d56 0x161c0be824704b9 0x7dc46985c90f06 0x100c203838b03ea)))) (q (q (q (w 0x115c49e82f90f2e 0x1de4391868d03c6 0x1aac13d87b70f22 0x47437f864b029a) (w 0x192c3af81db0e7a 0x23e462f884083b7 0x2fa43cc41e5829a 0x24140fa81f703ca)) (q (w 0x1c8c346827305fa 0x1bfc0a686ab0ef2 0x101c44141e5823a 0x25145b784031716) (w 0x16d4216878b08ae 0x137c23383510aee 0x1e5c0f28779105e 0x5341c584e503c6))) (q (q (w 0x1b2439e811d0dfe 0xb04325875f03b6 0x106a0edc1f50f32 0x161c4208457085e) (w 0x76c17c8283147e 0x1de4391868d03ee 0x192c0a686ab0716 0x47439e875f0dfe)) (q (w 0x115c21788ee83b7 0x76a0f1c38b1082 0xa0c17e890518be 0x1de40f1868d0b0e) (w 0x53439e875f0e46 0x76e08e86ff0c96 0x7960fb828705f9 0x1cf40f281db12e9))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc325814d0d56 0xbe208ec76d023a 0x76e22188f3130a 0x9da08ec01b0239) (w 0xb1c15742778422 0x19bc2058bdc8587 0x1bfc15782c10596 0xb0e3b6811d0586)) (q (w 0x1d7a1a8c20d0239 0x13443c5873d03f2 0x1e641a884f30986 0xa5413642c38586) (w 0x102621689c686a3 0x29ca205cb110ed9 0x574473441181a2 0x474205862500f2))) (q (q (w 0x130c0fc878a8837 0x23e43cc84f31772 0x1d3c5c5875f0e7a 0x47456e81a10426) (w 0x1bfc0a6840b0c4a 0x1db404c87910836 0x3cc16140998c96 0x6f443586e50272)) (q (w 0x2640ac807900e6 0x47456e81a10426 0x7e204cc40b0c4a 0x1cf404c878b106e) (w 0x2b740d082130ebe 0x25d42058625023a 0x271a04cc73d0eda 0x1cb208ec28b07fe)))) (q (q (q (w 0x7c34a820d0416 0x7c34a818917d6 0x1a540c48afa8587 0xb0c2348a99003e) (w 0x7c34a8189149e 0xb0c00f8bc88587 0xb0e00f86950312 0x6241618aff101d)) (q (w 0x112161c01f0d2a 0x3ec32c43ff803e 0x45408988548817 0xb1c4c889e08227) (w 0x106e1708878822b 0x23a247c18904cd 0x162610987930f8a 0x13d404780250079))) (q (q (w 0x1e409d82130f26 0x248c5bf403d8292 0x2c0c04c408f87da 0x18964ab86488b6b) (w 0x23c201ec641007a 0x1274312464b88aa 0x121424489710c9a 0x18c432586450c4b)) (q (w 0x2e406b802f0062 0xbe320863b0c7a 0x23c12e88a91365 0x15e422c84890b02) (w 0x79c4da847b13ba 0x1894322833502fa 0x190c31b862d04a6 0xf4317863b0c7a))))) (q (q (q (q (w 0x41c46480150012 0xbb44f6813b0272 0x524017864100ea 0xb1c684864e8063) (w 0xa7c65d82ad0c8e 0x9bc13889cd043e 0xf431780310c62 0x41c46480f30012)) (q (w 0x1d409d802f0272 0xc617689ed0292 0xac432381a10c31 0x132432341e79976) (w 0x31ec22c84630563 0x79e31d81e7043e 0x27f4337c4511005 0x197432281e70132))) (q (q (w 0x4e4079863d05da 0x19bc4d9468d8276 0xf84213466f8132 0x2d2c480469588a2) (w 0xcfc1a186951372 0xcbc34684730c96 0x1974321862d0062 0xf4317863b0c7a)) (q (w 0x3cc00a8009000e 0xbc09c81071192 0x27b40a480750276 0x1182018c64105da) (w 0x31c65d858f0b96 0x29b463d8253043e 0x26e422c83a5075e 0x19bc27c869508fa)))) (q (q (q (w 0x18f423983350c96 0x2a341788872867f 0x63431881e70132 0xc40b9833f0c8a) (w 0x4e407981071192 0x2400a8075005e 0x4ec0a489ed000e 0x18bc320863b0cba)) (q (w 0x26200ac2ed007a 0x191c1ac889710ea 0x7840d081a500b2 0x364134808d03ea) (w 0x414038805b0272 0xbe0b9863d114e 0x6840d286190c8d 0xabc17981e08063))) (q (q (w 0x14a406389fa81b3 0x1634401845908a2 0x191c2be809914a2 0x6840d281a30062) (w 0xbc006809301b2 0x197409d86370c5a 0xbe0b9863d05da 0x193c1c38ce705b1)) (q (w 0x200c228843313fa 0x1c409c4031912e 0xafc45987c1153e 0x1f1402587f281b3) (w 0x78432481f5190e 0x26406c81a10ae2 0xbc2a281070062 0x197409d863902e6)))))) (q (q (q (q (q (w 0xbb4317863b0c7a 0x36440c8646805f 0xc631d8639014e 0x10cc10f87eb0c9d) (w 0x2641d688030a0e 0x12e31e81070062 0x10bc116897d13f9 0x225c401850708a2)) (q (w 0x29c15840d9875a 0x12c46480d90132 0x18b40178afb08b2 0x18ec31e865d0c86) (w 0x27b401e80150c5e 0x190409d814905da 0x746738a28805f 0x191c40183e90132))) (q (q (w 0xd641af845308aa 0xbc03683370712 0x190431d863d0cba 0xbe176803d0c5e) (w 0x63c57d84590061 0x2b62018c0f3033e 0x25409c857f00ca 0x27f44fd83370172)) (q (w 0x26c283404b81e6 0x16542cf810108ba 0xd6c1b0802d0fea 0xfbc22889450846) (w 0x3661d6814707ea 0x1c431889e9114d 0x2e40b981390c4a 0x27f44fd804b065e)))) (q (q (q (w 0xa84018809901b2 0x51c32186370c5a 0x18f432e813b0292 0x5401e862f0c76) (w 0xbc07982ed0c82 0x11544fd40318c8a 0x87c31882710172 0x2bec22c85070a52)) (q (w 0x18f404c83ad02e6 0x31c2c08a8c8097 0xcdc2bc857d0b1a 0x12c22a89fd13f6) (w 0x190c31b862d0132 0x3fc07e863b0c7a 0x10bc21887f48097 0x8cc497863a818f))) (q (q (w 0xcc419b8579018e 0x18f432186370c5a 0x36607f80fd0c76 0xe2c46b806d0711) (w 0x190c3168421071e 0x18ec31e82ed0cba 0xd7c12786468203 0x108a0c7c63b06b2)) (q (w 0x3fc06c810108a6 0x1914317804b031e 0xc446482ed0cba 0x5401e8645005e) (w 0x2d2a00ac2ed0c82 0x336c1c4835f02fe 0xe2c22987f50b3e 0x28141d683a7071e))))) (q (q (q (q (w 0xf43178015066a 0x18b432e863d0c76 0x190417686430c6e 0xbe05a8652802b) (w 0xc632983d70169 0x9ac00f815b0539 0xc143e48319062e 0x20ec10482db0602)) (q (w 0x10f45ac403d803e 0x14bc5d6404b8252 0xb6c00f87cb0386 0xc143ee88aa816b) (w 0x6a06cc2db003e 0x4b445a4101807a 0x12c08080b501b2 0x192406086c68097))) (q (q (w 0x19040608be2816b 0x31cc284846881b3 0x85c27a41019832 0x5fe0038a748253) (w 0x202a0c7c5150131 0x13dc00f8c1b0ff2 0x79e498801683c3 0x63a116c4010131)) (q (w 0x63e1d2845909fe 0xf9a119cced0e31 0x1f3c04c426b874a 0x25142ae85008563) (w 0x26215fc35f0962 0x6cc1bf42d993ea 0x14bc5ec896a85b7 0x249c00d829885e7)))) (q (q (q (w 0x15cc0e784e314b2 0x12c18c82df0aea 0xc5e10489868603 0xbaa19fc43d03bd) (w 0x5445642eb8036 0x5431a43438182 0x244139810086c3 0x23c41c9825f0df2)) (q (w 0xfe437786b3115a 0x6c1758361029a 0x40611b821f004e 0x5340a58c710c21) (w 0x229a175c3610a72 0x205c598807d0296 0xbae09d82eb11ce 0x41c0f7820b0285))) (q (q (w 0x4ec0678139056a 0xe1c2b68b16870f 0x8ec17583170a72 0x252a080c13b0202) (w 0x62c527423b8216 0x31ec29c85bd0bba 0xadc08088170476 0x252a11dc1010276)) (q (w 0x50432c82eb820e 0xe1e00d8361029a 0xe1c00d8935067d 0x2d62080c1010476) (w 0x8ee09d82ff099a 0xc540568a790b79 0x246c2b3888f0a2e 0x20ac08088330582))))))) (q (q (q (q (q (q (w 0x8ec0ef801f034e 0x306219fc01b0477 0x12dc048859908b2 0x10cc1af82a7115a) (w 0x1bbc3798703008a 0x23240a683f9034a 0x6c19f868906c2 0xcfe08080270762)) (q (w 0x2dbc1c780ff11ad 0x25141af838b11d6 0x19ec37b87030866 0x5341fc86ef0de6) (w 0x9c34483611192 0x100609d84e0870f 0x8ee080823b070d 0x275a1c3c21311a5))) (q (q (w 0xe9431185170986 0xa9c1638c470722 0x183c3148cb9128a 0x53c2fa85e70bd2) (w 0x406080833f05da 0x2d62153caf90bcd 0x40415389db0422 0x40611d833f0276)) (q (w 0x1e45ea833f0416 0x40609d833f0202 0x23645b684d508d1 0xa9e0e284968477) (w 0xbb600c83d1002d 0x26219fc20d17d5 0x30431d44518ffe 0x90a22ac01b0e5e)))) (q (q (q (w 0x143c04c424389f2 0x125e286809888bb 0x26226ac5110131 0x13e4234446388c6) (w 0x1386284809888d3 0x262120c4f90481 0x14cc04c44e38a5e 0x8de11b809889ff)) (q (w 0x262284c5310131 0x13e423342398472 0x1436457809888cf 0x262287c9510131) (w 0x22f404c451192c6 0x14be27c89ce8a2b 0x24b21ddc3bb0131 0x13e4538453189f2))) (q (q (w 0x15163fe80988a67 0x2622aecae90131 0x13e45f9456d8f4a 0x15f64e280988aeb) (w 0x2622bfcc030131 0xc9404c45819692 0x14de27c8536864b 0x2622c6cc1d0131)) (q (w 0x303c04c458f94da 0x167e61d80988b2b 0x2622e5cc9f0131 0x31ec04c45a38b46) (w 0x189664d80988c1f 0x262317c4f913cd 0x93c04c40ad815a 0x124e27c8492849f))))) (q (q (q (q (w 0x912212c4f90849 0x342404c424589f2 0x16e62dc80988c97 0x262329c6990131) (w 0x2adc04c466f9166 0x11d623a80988cf7 0x210a346c8050131 0x186404c469589f2)) (q (w 0x1a665ec80988c33 0x14b22f1c4f90bc5 0x67c04c452d89f2 0x28e0518098833f) (w 0x262355c4f91351 0xac04c46c9924a 0x1b964d580988057 0x26237bc96b0131))) (q (q (w 0x13e44de44cb8996 0x48e27c81228dff 0x2620e3c1c70131 0x249c04c4185830a) (w 0x1cb627c8a128e47 0x282a39ec4f91025 0x13e4069474f89f2 0xf461e8809881a7)) (q (w 0x2623afcbc70131 0x13e406c40a7814e 0xbce179809881b3 0x262180c3010131) (w 0x13e411d41018202 0x26617680988477 0x7b2176cccb0c21 0x62419f81b312de)))) (q (q (q (w 0x18463dd86e289f3 0x3b407781590075 0x99405280a10012 0x9961ba86f481df) (w 0x90c07780a106ad 0x1da2077c2950ab2 0x1dac5bb847b1776 0x7a400c8397066a)) (q (w 0x1444137876702e6 0x1ccc30e8a731046 0x1f403d87d901aa 0x1ccc5db874481ab) (w 0x5cc0c487670487 0x81417e4357949e 0xbf409d888486eb 0x1db600f86f514ce))) (q (q (w 0x31c409d815511c1 0x1db4102861d110a 0x13c23b6c01f0dea 0x1db43b58a4b041a) (w 0x13c61ab848904e6 0x15643aa83ed1391 0x13c428887330e8a 0x6243b383570912)) (q (w 0x8d44a54357949e 0x13c600486db1632 0xb1c3b58be90ee1 0xbf417c81f5040a) (w 0x13c4139861d0dea 0x1e406a82950292 0x35600f86f506ae 0x1b6c08886750d91)))))) (q (q (q (q (q (w 0x1dba1abc7710eaa 0x9ec12f44f18a3e 0x19d644684868a3f 0xafa3b6c27b05f1) (w 0xafe2558755103a 0xaba3bcc8f90c9d 0x3ec21c82cb095e 0x1ec0df81b88597)) (q (w 0x13ec3244007800e 0x12be46e81ee8873 0x6fe0df846915f5 0x1d82259c45b0965) (w 0x2f8227dc75507ee 0x19c23c1cb830256 0x115a3c5c76f191e 0x27ac4714791885a))) (q (q (w 0x1e660a680148f2f 0x14b635982290a59 0x1e9636d834708ad 0x23ca3ddc0fb1005) (w 0x10d435e47c18282 0x12c35947c58caa 0x1eec22b86b1028e 0x19541f687c50d7a)) (q (w 0x276a3e2c6bf002e 0x514359860d042a 0x23cc318813b028e 0x19541f686bf0f82) (w 0x1af23e0c7c50d9a 0x23cc22181131006 0x1f14366865507da 0x1afc3e086cb002e)))) (q (q (q (w 0x9cc436854a8227 0xc0e1f682e70606 0x150c2e4895b05f9 0x30da221c51b0a3a) (w 0x150e0a686b305c6 0x195417388ff1459 0x52c0a086b30c1a 0x18c435f813b029a)) (q (w 0x18340a286be8f83 0x51c35f47c5849a 0x1f3c3e286b28f9f 0x1acc4058a1c8f8b) (w 0x1f7635f813b029e 0x22409c805b1735 0xe400d80790236 0x1f7430686b71336))) (q (q (w 0x4ec3e087c50caa 0xdc50c8b6a8073 0x1e410586a28237 0xe409d811b0036) (w 0x1f3c12686b28073 0xe601c811b8caa 0x1afa351c2e7034d 0x18c435186b3029a)) (q (w 0x183201cc11b0072 0x6a01cc0390fba 0x514306811b8b62 0x195435f81410c62) (w 0x1f3c35941458276 0x10040a2c655028a 0x7bc46e8c248803 0x82c03b81f10b63))))) (q (q (q (q (w 0x1e4207813b0d6e 0x1acc35f814f0c1a 0x10060a2801b0802 0x150a351c21f09a9) (w 0x5140a5860d042a 0x18c435f814d0d66 0x84c11f41458802 0x5144f086cc842b)) (q (w 0xbf437a423f8d62 0x127c4cd81430fe2 0x86410b820d0066 0x1c4c27184f303ea) (w 0xbec10082cc8803 0x19c43808627005a 0xfdc393877b0d1e 0xdac016c14308ae))) (q (q (w 0x1f92166c32d1336 0x1134106883d023e 0xc4c19185b914ea 0x127c166411f8016) (w 0x86410b820d0066 0x47c279801703ea 0x15bc21684ff0802 0xbb2019c4e31346)) (q (w 0x47e2d685f7072a 0x47c37a87f112a9 0xb3626f8ab4823f 0x8341d880691585) (w 0xb7c29b431383ea 0x127e10385748803 0x2e0c0a4895d0e01 0x13cc106801b06c2)))) (q (q (q (w 0x81c2b985171582 0x13fe09d84df1016 0x1b6a0e8c1d10e01 0x150e3678657028e) (w 0x184383881903ad 0x53c22d86050432 0x1ebc38986ed0e32 0x1394005870f0526)) (q (w 0x23ec26f858109ee 0x137c2b98535150a 0x113410c88088adf 0x15cc29a856f0286) (w 0x13fc27b84df0aee 0x116c53144ff840e 0xa4c3d787190da6 0x12da2b7c4df09ca))) (q (q (w 0x2dbc22d80f3057a 0x1c642b7824106be 0x266c008870f0f5e 0x21142b98517059a) (w 0xba426f858104a6 0xaf62d58cdf085a 0xb3615e82e90ae9 0x10b437a853b002d)) (q (w 0x13fc17484df0aee 0x142c49b456f84a6 0x15bc13e85490b5b 0xba42b9851709fe) (w 0x12240f3456f89be 0x79e12987cd0e7e 0x80413a87b31241 0x3334313883503f6)))))))) (q (q (q (q (q (q (q (w 0x1c043c6878503ce 0xec42b7877b0d1e 0x13fc129855b1626 0x79e26f82bd0222) (w 0xca0fdc87d09b9 0xb342b982530632 0x79c0fd84df05d2 0x137c17482cd030a)) (q (w 0x313c63786f88067 0x116422884ef0912 0x13bc244847883cf 0x11640f387851866) (w 0x70c1d8886508a2 0xcc5dc81f5041a 0xb3415e84ff04a6 0x1bd2019c1e109be))) (q (q (w 0x1b520f0c2fd005a 0x79e377865f1286 0xefa0fdc2c510e5 0x161c2fd85ed035a) (w 0x6b613a82790b3a 0x139436e867912aa 0x80627f84df0ab6 0x222c0be81f7015d)) (q (w 0x142c4a483b102fa 0x2be12984e505fa 0x2bc0d682551115 0x145c281816d0446) (w 0x139410082df0ae6 0x2be27f84df0ab6 0x13cc20e83130c41 0x14d439c871d09be)))) (q (q (q (w 0x116c4fb82df0ae6 0xf2429f84df015e 0x68431740af88ce 0x116c37786fb17ce) (w 0x1bcc36786fb05be 0x119c12983c9015e 0xbe436740af93fe 0x15d420081bb0582)) (q (w 0x204400b417d89be 0x10b439b8759128a 0x1b7c3bf82df0aee 0x94c0be83c9015e) (w 0x119c4ff84ff09be 0x19a40fd86f8815f 0x2ac40d6417d8946 0x5ac0d0875710ca))) (q (q (w 0x21cc155827d01f6 0x156c27282c51286 0x5f4114846709fe 0x5ae01989ff015e) (w 0x21942b985170a59 0x233443981a10582 0x94c0b586f301f6 0x2bc23389ff09be)) (q (w 0x7de22d866a82d7 0x15cc28b83c911bd 0x7dc0d6420189be 0x71417c886504fa) (w 0x196433382010582 0x8a40be816b0ca2 0x156c2728467015e 0x2be4ff803309fe))))) (q (q (q (q (w 0x1bca0b5c7f111c5 0x228c3aa417d8816 0x71607d8760835b 0x7de2fb85490e7d) (w 0x2be05781ff093d 0x19c20ffc27d0a91 0x16020e2c1ff038a 0x47c2af4201840e)) (q (w 0x12241d881f70d3e 0x83410c84ff09de 0x5c354842d13fe 0xf6422680af0b02) (w 0x2fa40e585770ae6 0x47e129803309be 0x122408f81c502f9 0x2bc2c089ff09de))) (q (q (w 0x137c5f481cb0066 0x72c49b81fe823f 0x137c66285770dce 0x6ec2d681fe82fb) (w 0x251a0ddc2530dce 0x15cc1ec844d12ca 0x13fc26f81bb05be 0x47c0be89ff0066)) (q (w 0xdac016801682fb 0xf640fa8219089a 0xb7c2bb857309e6 0x5f436786f502a2) (w 0x27fc01984df04a6 0x2bc26f8201023e 0xb428b884c805b 0x1fc41ca85f6805b)))) (q (q (q (w 0x27fc10c825305da 0xb4160858109e6 0x5a08fc0af09be 0x7d410c811f03c2) (w 0xf64226836b09e6 0x15dc2b98581085a 0x27fc057802d0582 0x94c26f84ff0066)) (q (w 0xce250868c805b 0x2a0a08fc3f710c5 0x145c500417d869e 0xc1431f83ad0a0a) (w 0xb9c01c86330452 0x4ec1b08661003e 0x27ec11486d88377 0xfe436d41c584be))) (q (q (w 0x3045c881c5182a 0x6ec00f804b0072 0x38c4fd41e1804e 0x2f820fbcc151362) (w 0x7da0ffc87b029a 0x7de01382530686 0x108c07e89c30e65 0x1d9434283eb084e)) (q (w 0xff41f98755075a 0x10b401381bb07f2 0x78401381bb03fe 0x24429886fa8403) (w 0x19743778393128a 0x1bb41d68207865a 0xbda111c14d0cba 0x141c11282a5147e)))))) (q (q (q (q (q (w 0x2a040c8845901ce 0x40c09c80790762 0x1a1421687d91142 0x89638887650eaa) (w 0x1c412ac1050271 0x1d9c344852f044a 0x52439989c9128a 0x88c3aa86f5075a)) (q (w 0x2e406e80bf01be 0x23240fb81450402 0x112401381bb0276 0x7de0f0842d088e) (w 0x162c01c83430a3d 0x87c083807500e2 0x1da201cc1490fd6 0x1c4c53581c1128a))) (q (q (w 0x1c406b824080e3 0x1ccc01c8139014a 0x1fac09d87990e26 0x21dc1d682e1020e) (w 0x10b40dd81f703c2 0x81c37a4039804e 0x21dc1d680390dda 0x10b401381bb03c2)) (q (w 0x27ca01cc449088e 0x2f2c37a4071829a 0xe4038c36100e2 0x52606081c4814b) (w 0x1992052c24d0149 0x77c30e8641027a 0xe601c80a5027b 0x1d9c37c81470cd1)))) (q (q (q (w 0x6ee28b86a2814b 0x1b942848459110d 0xfb40a285ee8383 0xea422241e18d7e) (w 0x1b0436189831392 0x22dc23485b70d6a 0xfb41c9838f0d8e 0xdc435f81130222)) (q (w 0x1b3435b801713b2 0x51422b81e10d72 0xcf2088c6bf07da 0xd143d641e1875a) (w 0xa24142801713fa 0x10bc35a86770d82 0x115c08886cb0862 0x1af40a283ed0d7e))) (q (q (w 0xd2c22141f78d66 0x1acc0fb854d0a96 0x10c435a86770d82 0x1afc22b81110d96) (w 0x7de35e814507da 0x44c0fb81570605 0x4443658457085a 0x1af435f88f90d9a)) (q (w 0x1b32088c14507da 0x23e4363842d0a9e 0x1af435c839308ae 0x51435f8111135a) (w 0x1e444d411187da 0x44e216854f1972 0x103c01b809d0025 0x1e403180890172))))) (q (q (q (q (w 0x44c3ae862313f6 0xcac191841502a6 0x2d2031c3ed064e 0x1d7439089fb13b2) (w 0xe1c303408987da 0x1622089c9291306 0x186c03c821502aa 0x1782089c113075a)) (q (w 0x4438782931392 0x44c4ec800b001e 0x5c1f680630112 0x2c452e400f8222) (w 0x225c07981391662 0x27ec4fe80b90702 0x16c009401182a6 0x2c841098919011a))) (q (q (w 0x1c3c30d8079081e 0x3c20b81530022 0x10b400b8393072a 0x1b52007c3ed08ae) (w 0x4610f82290fd6 0x1a4c0d080ff1199 0x145c5a78a5110d2 0x119c00885050bc6)) (q (w 0x15e419e803f08e6 0x3141a280c70b42 0xeb44fd89fd0186 0x1cc433f870512ee) (w 0x115c216874f001e 0x3e00b811107da 0xbc40d08a6104b9 0xfe1148873119a)))) (q (q (q (w 0xae409280a10481 0x1f429c87d880b7 0x1e4442406380f6 0x1992044c1590036) (w 0x31044c5411386ae 0x36606c86be824b 0x19520fbc01713a6 0x1af446786bf191e)) (q (w 0x226410b823a8403 0x5744228b58840f 0x8545c181f6842b 0x4ec0ab815d02b6) (w 0xe543034157803e 0x7dc1fc8b87042b 0x26841594223802e 0xeb406080f310b2))) (q (q (w 0x1d5435f86410322 0x7c00b82a70446 0x4f609e882b02ae 0x19943dd843d0db5) (w 0x20ac00b81918eaa 0x295a111c01f027a 0xe4c18a821b053a 0xce2112c2cf003e)) (q (w 0xb3c11281a714f2 0x115a0d3c13d0446 0x234c6454223851a 0x4f441582230436) (w 0x5c09e8191034e 0x1b5209ec82b003e 0xeb44a2865f141e 0x69e2ef87308323))))))) (q (q (q (w 0x6443358a0f0dc1 0xc5c08d81a7075a 0x55c415813d0036 0x6a0c8c01f002e) (w 0x1eec58e41a798ea 0x69c08983cf1642 0x4f400d83170322 0x7c0ab80171056)) (q (w 0x6460b0801a827b 0x1d8c3b082811185 0x1412112c0c113f6 0x27ec28c88c304ae) (w 0x193c3268241875a 0x1afa142c6310c7e 0x8940a286bd127e 0xa1600b8b83050a))) (q (q (w 0x1af435f8c890d99 0x4643aa4289828a 0x7c00b89fb0e62 0x81c0b1876a8233) (w 0x30408c83ed07f2 0x4f40c882850512 0x191a08cc01f002e 0x25141ac89f100de)) (w 0xeb421988c505c6 0x190431d863f0c9e 0x5c09e81910232 0x119803e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(3,1058472368484507787),(7,65590941117152717175529504),(8,9334759629665683824691),(10,83567246057496),(11,1491030),(12,1523798),(13,1425561),(15,1581239),(17,96768768417927),(19,704545),(20,1080966727188471920),(21,842273745229897842),(22,16980516919),(23,8117522241875069771915),(24,8117544759873206624395),(25,9335174024612338540658),(28,1139532211961094177),(30,139101174456495),(31,433321934859523318918655778842),(34,105565397712943),(37,16980123835),(38,15053052125886106165314),(40,14832722063),(42,9335174031757284933784),(43,129758144512204),(45,544750443698991235197847158899),(49,864787345521631265),(51,4243233078744281964594),(55,15772238001),(56,105563586494497),(57,1058442681200550027),(59,53199193144131744341041287),(67,12953460833),(68,1253521),(71,8560154041395446489175),(72,8855301930079440609313),(76,15167537238),(78,707149264204210315),(81,6936818045460558168178),(82,1035933477881298977),(83,1058472917166243954),(86,1099002566376079474),(87,139104395092023),(89,16107708593),(90,8855256894083166822423),(91,752164363649351735),(93,1121528812595069104),(99,117269494288334069109948482),(100,16174669963),(102,128652524994657),(105,6863013050369298194547),(106,1121496924274450528),(108,6715299453201998872663),(112,4243161012352741482521),(114,56825417187140972429074572),(115,122407096840672632358789126),(119,5050854837628040146489009100734579),(122,96218408689806),(123,282280554316432100969234645032),(124,9298275989426595807264),(128,9298280538107340922913),(132,9298280512273448853643),(136,119309226369078),(137,138550948626528),(138,75263601827451043970506784),(139,792721505079361551),(140,138553968828531),(141,106113610752145),(142,76472675203001115532853273),(143,4464621029226963460152),(144,56825417187140972361957516),(145,66497783073832329328820339),(146,1139547611298463896),(148,16175136961),(149,9298275989429750079520),(161,105563586428961),(162,12214255649),(164,56219293759581809543667737),(168,864776896872423488),(171,127006546337907),(175,409863304178384925),(176,106114617417881),(178,139101174431904),(181,74960485203600910018412576),(184,1819509228529057826),(187,139104396075153),(190,127008157278374),(191,8523413684433464967307),(193,10846928735012546469894),(194,1139527816330846322),(199,97863179329587),(200,12953297049),(202,14905419600110645731362),(203,12953542834),(204,891353100192596835057327996998),(207,102816619380850),(211,16175161497),(212,481939041164943371),(213,19949416053143155257720838),(214,85768349900827),(218,127008761045158),(220,8486322025257252274310),(221,115456573587507),(222,1058448728581857422),(223,69821923213377438257037427),(224,75263602223832685653844038),(226,56219293759581809543667734),(227,102816619274354),(232,1116998270368808993),(237,170157800777973702466754701344952490893338),(239,702645114417979425),(240,807171665994927526810191773768),(241,1010189298781438891347935494169),(242,292759817054060569),(243,7084387479602300649504),(251,55011880861242940744990752),(252,486447589735653418),(253,4243043903368260198426),(255,7084067686642341847062),(256,819740901806399542),(257,2292159902540304564310505339240477),(266,684626314707722264),(272,91819354816567),(273,1080947479962943520),(274,76171476738744539442241561),(275,788217906257338510),(278,1139547607540310130),(279,1085464276884332678),(280,69822624243666292723646496),(281,15570853990),(283,102816619585650),(284,100617327632498),(285,9187564043224569217139),(287,9297996782740225589302),(288,37783396492986990254022711),(289,57181517643814),(290,8486020237897226706966),(293,132506721984672),(294,16980123793),(295,129208120066162),(298,720662262109552779),(300,136905372786863),(301,8855491066419040862268),(306,76171181937670408070619168),(307,1121499123901980838),(309,116004383023126),(315,8892199941072168656987),(319,4464621029226292109353),(322,1135043457754267763),(326,131951596675161),(327,1134990677303369817),(328,127008761110703),(329,136904701403248),(339,12953411744),(344,1139547609016713330),(345,69823804402924402805981206),(347,106115422896288),(351,69517846831832392396324943),(353,127005874454574),(356,436896997308817433),(357,563008783400787997),(362,1035911484024758359),(364,842266599142613106),(365,15772434607),(373,12550815901),(375,1135035756072149085),(377,139104932872306),(378,6493938538064265093153),(383,12953297041),(384,76473745668177118855872626),(399,12064621030353373036610),(402,138555109695602),(413,8855139800491848597592),(414,98531217830747915955060808),(415,132506923163814),(416,136355548954721),(417,58035154640940006470066199),(419,102265051127866),(424,1121496924475826326),(426,55616491349509745386061958),(432,105563317084184),(434,126451421331553),(435,15705284811),(436,13691871370),(438,7181451341),(439,563013732679901276),(442,508942495779127313),(444,129207784546474),(445,129207784546445),(447,129207784300714),(449,3320792277422692532264),(454,1080947480969617497),(456,563009333223759931),(462,7718191139),(469,8892123333693109035046),(472,1425454),(473,1139544862318485597),(474,101709188136992),(475,102158438020457321854566470),(476,14228807826),(477,134155586928754),(478,1116998270905647194),(482,128653061865561),(484,139104396075234),(485,7859263322892843270280),(486,837753100084912186),(488,124257364795506),(490,75263491412736369298186390),(493,702645111263797276),(494,8523269561548874596490),(511,12281446447),(514,864776898751496253),(516,76469022621574281231269920),(519,86321931640974),(520,1040432681274695833),(524,2515318406800537372743199611224130),(525,1139531664554434669),(526,1121528812595069073),(527,103366643654707),(530,63228026224707),(540,131951596527640),(542,12953542801),(544,9150404801458388541468),(546,2515266406971510306941989988876316),(549,16913244361),(552,1062978720179241074),(554,95662746558487),(558,134155586650226),(559,194621209362531),(560,194621209395299),(561,129208120270962),(562,1135039063197065312),(563,15436898419),(564,15705333875),(567,136905372786737),(570,16376160370),(583,9187518983037966016687),(584,1134992876326314011),(585,9298275991626827169852),(586,8486020236247892090902),(587,134155586912370),(588,1080966171660509242),(589,129207784399023),(593,1035913683047768091),(595,1117025214578606280),(599,69822624212175187038322830),(601,517973337956999210),(602,16175136913),(608,7158178974346951868550),(612,3948044634570407501871),(613,1117021915707727986),(614,132504104468637),(615,136351924822074),(617,1121528813870080175),(618,134154512908402),(619,138546787590233),(621,129206375235754),(624,134705409581170),(625,139104933027954),(627,102816082534545),(629,4464621020978478514208),(632,136347495669789),(635,139104932995265),(636,129208119910575),(637,136345482371159),(644,136905641074802),(646,842273746773524594),(647,9187564043225643262066),(648,101167351881842),(649,136355548889177),(650,124259646742642),(656,752164366870970471),(657,12953542840),(658,105563317993505),(659,13724936103172250681428),(660,4243192539750297198647),(661,13724936101522781667380),(663,1040433780785995891),(665,6899902034917157068915),(667,1139547061005811827),(669,544988887400505376),(673,864793393505976353),(674,1139547610090455154),(675,20771215883096574528309364107185029154),(682,16980074635),(686,1135043460707270770),(692,16617195864489124568339110882378334214),(693,72539681625894416395173928),(694,1058473471284674674),(696,508942495175229478),(698,1139547061341356147),(700,14351864145614343323654),(701,86322065752150),(702,842274297670066290),(703,846779546565165170),(704,1139547610761625714),(705,14942159955973048975366),(706,16617317561422626556905373725637033990),(707,1842027226665910306),(710,1139547610493157490),(711,8338874179505261527154),(712,126456722677824),(713,1053895095537590298),(714,53801811172330366824841242),(715,4243233078744281899050),(716,8486367013419199496214),(717,9039422560108445917239),(719,1058449279075934322),(720,3187015),(721,1139547609419415666),(722,925782),(723,3350823),(724,9298023757610289201184),(725,139104932995150),(727,15704358979),(728,480375747861562147987881312390),(729,1135043453593067613),(730,1058472919313989746),(732,107214867447922),(733,3350845),(734,15705358563),(735,2028471242602572963435951522136070),(736,1139543212648317132),(737,14647165200672710262850),(738,112736502093638123588747330),(739,14942313105852063088706),(740,15052993570294320398402),(741,1139547609687883890),(742,544992186337779753),(743,1116998272919207993),(745,3187027),(746,720660613043462279),(748,1135035757280067610),(749,55313890563351764820819982),(750,124804368777350),(752,1035908187906162790),(753,1053968764360048690),(755,105562780581921),(756,864770299802632225),(761,1080944184179867760),(762,1053921484755968033),(764,702641815480746012),(768,1116972981198831736),(769,1053922586415644778),(772,1135039055814991951),(773,132506721984657),(775,124256760512626),(776,8855301948774091194429),(778,122408203798455938494070850),(780,1058472917434712178),(786,9335174026812368273522),(791,846779546498056307),(805,1139547610694262898),(809,563012631691485213),(813,16913399932),(814,864774697849143329),(823,842273747041992818),(826,8523413684425008275478),(829,1139547610090733682),(836,1053947876122378273),(838,1139547610493419634),(841,16107651130),(842,1040427732331274355),(844,134155587002482),(845,95667176087598),(846,1085493966248738991),(850,98410049232934),(851,112434676557185976996888658),(853,6899902032168378056819),(854,33853797224871843798065186),(855,1966170),(861,105563317551137),(868,1135009371148664928),(875,12953452701),(882,1121520566325100658),(891,139104932823154),(895,63779392569394),(913,76473745564581683512410226),(914,562999985160208413),(918,1053969318680060019),(926,8634112118189758013490),(935,942181),(943,100616455217266),(950,292766964819165209),(954,16174817437),(956,76167934882819243250024472),(961,76171476905408513859387414),(964,4612194984015730270287),(965,9150287688078612643899),(967,8633778840820672847931),(968,121502545149984),(969,1085463728604979342),(971,58035302232942731535777848),(972,83569393803297),(974,1085494517279613073),(975,136347495833697),(976,16644964472),(977,1117019159009239136),(978,837755298503933984),(979,544999334170386520),(980,1080990364070625377),(981,508942496047759407),(984,1058448728514674830),(986,828762948495417479),(987,508942495779250208),(988,1080949679992873053),(989,4243165518152532975645),(990,1085495065357705382),(991,105563585888289),(993,562985691509096496),(995,8560077448862814265434),(996,106665581437103),(997,16980541611),(1000,8855301932277457191000),(1001,80273610948698),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,837749804301860922),(1007,1134992873239355453),(1008,139102986444960),(1009,1040432131049119914),(1010,103366643802266),(1011,1040428282691068039),(1012,139101174358176),(1014,1040432131183337622),(1015,136351656386614),(1016,1116998272918749241),(1018,14315123807345938333762),(1019,72544182690003443488702478),(1021,102814740168794),(1024,7158178969941254275104),(1025,517964540790104090),(1027,1121524407836917846),(1030,1044962120432017583),(1031,1040432130981970062),(1034,1135009371148263485),(1035,12550791307),(1036,770174366729855055),(1037,15503745190),(1038,1053968764360220768),(1039,80273610948686),(1040,5608458770086332391440),(1042,1080949679992610849),(1043,132505715417264),(1044,139101174431901),(1045,16912711773),(1046,1053928081154867259),(1048,1085464275340427320),(1050,292764765259038737),(1051,16174678125),(1052,132502963200105),(1055,1134992874514612256),(1058,16712081639),(1059,544998782736703544),(1060,4612231007314721300512),(1061,1121528814138876080),(1063,55616491363022193669849224),(1064,4243215057748434214934),(1065,7158160955549590634634),(1066,563016481593065532),(1067,463924642386993199),(1069,74959857717000498802024471),(1070,131947838431249),(1071,1121528812595069103),(1072,16106922001),(1075,139102985822269),(1076,1139544862318485724),(1079,129205167079563),(1080,12685009038),(1087,58639802162356030840946826),(1088,7084346957653296545808),(1090,96218006036622),(1092,1135044010798186608),(1095,563012083009683516),(1096,9002812801486598889555),(1097,7084252354570109820987),(1098,121510599155912),(1099,517963990765748250),(1102,4612231017210057261081),(1103,102814672379947),(1104,14832722058),(1106,1139547057717436570),(1110,7084369463005371957271),(1112,9187577528178417647654),(1114,106115422830746),(1116,15906332826),(1117,14564253830),(1119,110016824881923523581935690),(1120,1085470326815842439),(1121,563016481593032760),(1122,563003285842837578),(1123,2028466290842674116885172300431366),(1124,864793393237540897),(1125,4243192534800615694363),(1126,517946396431958042),(1127,100063276326966),(1128,117570471080877648846643206),(1129,136905372786864),(1130,127558852821192),(1131,2028466291749516060052333485178886),(1133,8891875627465789669401),(1134,8523269556600267137170),(1137,7084387479603508609056),(1138,693638465322098830),(1139,106114617442446),(1140,657604719695413345),(1141,396364601266618375),(1142,5906292803),(1144,463919145969901590),(1146,1085474175442182319),(1147,16175161489),(1148,563003285842886688),(1150,56825417187133271686398026),(1153,517972787999858726),(1154,436884902009831449),(1155,463924643528040486),(1156,87970459901975),(1157,544983387359035417),(1158,436899747295928345),(1159,1121530462130856089),(1160,126455515504777),(1161,522480784801194034),(1162,544997684231815238),(1163,8891812585319558627398),(1166,1121530463808970968),(1167,129207784398986),(1169,9187523502581048852632),(1172,436896998114123801),(1173,16107405340),(1176,3837386685927263756335),(1177,71031550081329405268262944),(1180,788217906056052881),(1181,136905372827879),(1182,436884901674221593),(1184,1117019713463271574),(1185,292766415130460189),(1186,481935743771099215),(1189,12550815898),(1190,1058472368484516015),(1191,131951596798041),(1193,8486020237347470893078),(1196,1085493966584332463),(1198,544999332492271641),(1199,6862977013326143496327),(1200,136905372786833),(1203,1135035757279961163),(1204,1135039063196958762),(1207,16107577519),(1209,1450159),(1211,138544975421518),(1212,20771621605574722358532351492748804162),(1213,837758051645251642),(1214,16617195862012337906097615151594356742),(1215,96766688043142),(1216,623967723556314541871235342368),(1217,69519949927279535533473871),(1220,132504104689824),(1221,16980541660),(1222,36574249303445074409611343),(1223,136903694680181),(1225,1062978719508152458),(1226,4464621029227030569039),(1227,139103993299101),(1228,292766414526455825),(1229,1139532215182966941),(1230,8891875626916033855513),(1231,9335169500118231785624),(1234,5608373201693344792600),(1235,136128068501605072126751667837006543773702),(1239,1080992560543703119),(1240,864774697379110967),(1243,562985691509030944),(1244,463919145969926223),(1245,16174817440),(1247,74962256289176073404088348),(1248,129205569806490),(1251,76472675203001665288863776),(1252,4243215057748501389391),(1253,702628066148712473),(1256,127005338452103),(1257,702640713217277984),(1258,106113677402140),(1260,1121515617918664857),(1261,1121502421899804825),(1263,58035302214913487538683952),(1264,562985691509096480),(1265,139103993299131),(1266,8634098644228005576842),(1271,75264524642054431891218464),(1276,1121528813870317752),(1277,517963990832963606),(1278,517963990832963654),(1279,16980517057),(1280,139104597016753),(1281,1035927981665894553),(1284,37783396492986990186684471),(1286,544988887064920134),(1287,414381199000559645),(1288,100065222598710),(1290,9297924710858509262909),(1291,9150666051479267565703),(1292,819741454247182390),(1293,1022413333821800586),(1295,100063142076470),(1296,16107618358),(1298,1116992773347090489),(1299,1058448728716075162),(1301,96768768458795),(1306,563000535318700064),(1307,117269494144196338226946082),(1309,436899197540114461),(1310,292766414929133593),(1311,122105197422654854925770786),(1317,132502896590990),(1319,11745411214),(1320,129207784259722),(1324,873801694353686703),(1326,990879889489084564),(1330,16175169711),(1331,9664602208),(1332,96216864923744),(1335,79172421288015),(1340,136905372786877),(1344,15772434634),(1346,16980222109),(1348,4280162589091381600311),(1350,517946396499173414),(1351,4169256924873861890073),(1353,132504104689848),(1357,292766964282294289),(1362,873799495061913738),(1365,84122774093914),(1367,100615380688935),(1373,105560700362816),(1374,16107700288),(1375,131954280882240),(1386,463918595677175822),(1390,132502896590993),(1391,102264245854266),(1395,824256600088977543),(1399,16174678187),(1400,1085474174569595026),(1405,127008760971398),(1406,127008760971407),(1412,105560029061184),(1415,12483428410),(1417,16980517039),(1420,85221144526906),(1424,16106922074),(1429,1035927981665935530),(1432,96217066496016),(1437,79171347497039),(1438,9664471130),(1441,136349106503777),(1445,2028466291749516073564784185065478),(1446,842261101517365390),(1447,1058470169796796554),(1448,131951059796047),(1449,16107307104),(1451,1179734),(1452,1966224),(1453,131954348794031),(1454,76171476923422911161360416),(1457,15906234534),(1458,544997684567400496),(1462,1121528814205984944),(1464,486447590205251631),(1467,517972787932479526),(1470,10201538649),(1473,16644243545),(1475,83569393999950),(1476,1053925882802675799),(1478,1080947479962837016),(1479,1080947483117035607),(1481,139101174431919),(1482,96768768655499),(1484,436899197607362634),(1485,84122774093878),(1489,132506923163790),(1495,138548129792097),(1497,85771571437596),(1502,132502963740814),(1505,1135033558256771143),(1506,75264635363083714307678358),(1510,1117024664487215270),(1512,16107561103),(1515,792729752423284875),(1517,128102769434758),(1523,481939042305957930),(1526,16174669995),(1530,139104127246514),(1531,106115422945455),(1532,7084234324780115484736),(1534,544999334170386488),(1536,102815746990234),(1546,517946396499173398),(1551,8486340006664909479994),(1552,7181434955),(1554,69520392784293677801554054),(1555,435807788576083382161075789874),(1556,468430990793433135),(1557,544988887400054809),(1559,702641815480746077),(1566,508942496047685664),(1568,1121530462466408600),(1571,563013731606028348),(1572,5755816532299695390737),(1575,544971292731113504),(1578,130307631538351),(1579,130302866497678),(1583,123617277192009961460531234),(1586,20771215915288153484462613428554760226),(1587,96218677125262),(1589,837770698042949747),(1592,102816082436238),(1593,1121530463808970936),(1594,16175161519),(1600,91812912316438),(1602,138554572243041),(1603,132506654941360),(1605,1116976276981907488),(1607,436899197137412125),(1608,96768768688143),(1611,66498926925102680015872140),(1624,139104597401793),(1628,1134986277444886544),(1634,139104395952315),(1647,139104395952285),(1648,8121000024),(1663,4612231017210728603704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b401c82230c81 0x13dc3f487e10036 0x1eea09ec11902ae 0x18fc3198163886a) (w 0x6a103c62b0c82 0x267a111c2070fd2 0x5c09e82230322 0x4640258157003e)) (q (w 0x5260a48a20827b 0x1afc36d80c11829 0x52427b829c8323 0x594139819107f2) (w 0x36c08c804b02ae 0x46600f8017027a 0x1b6c36a80af0931 0xcfc24c413d8d62))) (q (q (w 0x4f40c4829108d2 0x4f600d86db0daa 0x1b841c98c750dc5 0x4f43748433128a) (w 0x1b6c31983ad0036 0x4f600c86d90daa 0x115c40188c310b5 0x103c009414993f6)) (q (w 0x1e43f3807302af 0x27843e181d103ea 0x31446340738e52 0x1cc3c641658186) (w 0x1fbc11487250ce2 0x6c08c814907ee 0x1c02039c3ad128a 0x1ce08c807319fe)))) (q (q (q (w 0x1bd43b782c710a9 0x2bec27c84688293 0x64600d852f0312 0x1ce08c80730291) (w 0x2d8c25f83591189 0x1aca0a4c1b3075a 0x5240b98a8d047e 0x26ba0a4c0190232)) (q (w 0xeb44a28149108a 0x116429441498032 0x1da435f81b306fe 0x9cc0c880730292) (w 0x641d689450036 0x27f44be842280e7 0x141407e80c50a36 0x8a41d6880304be))) (q (q (w 0x1b3421980728293 0x6d2039c1910d7e 0x974294817308b2 0x6413980730452) (w 0x24e42f440738036 0xbe405c80f30276 0xb1c379825f055a 0x1d5437987630452)) (q (w 0x9cc08c80730d7a 0x12ba039c1910036 0x1e420786950416 0x27bc43041b58036) (w 0x1cfc0da85e70c2e 0x8a4392865f1412 0x1ccc37786b90e82 0x64403987310e0e))))) (q (q (q (q (w 0x193a039c0190232 0x1cc1b0863513c2 0x1ce09e82730232 0xbf40fa88d31719) (w 0x9cc1b086350c82 0x6d40a786228323 0x1dac37e861105fa 0x2d620e8c1190526)) (q (w 0x2dc40d4223836a 0x6cc23440b78d6e 0x8fe0f881ed15fa 0x8fc0b98a8d0401) (w 0x2de00d80b70446 0x7460e88a8d143d 0x120c028806f08d1 0x15440e8817303e6))) (q (q (w 0x6c0e785730aee 0xa5405b81c303ea 0x2afa05bc2c104e6 0x74608c81f505ee) (w 0xbe2111c229184d 0x74411186b3028a 0x6c1398119016e 0x64400d8259052a)) (q (w 0x2de039813d0232 0xa6c62a81cb0a6d 0x8fa09ec01b0232 0x46414d81918312) (w 0x12a411941d18036 0x4f40e842238642 0x8fe3c889c6827b 0x18d43208b830c9a)))) (q (q (q (w 0x46405b813d06c2 0x1efa05bc07304e6 0x10b429d85e7036a 0x4f608c87330e0e) (w 0x3443f681530245 0x28ec14d865f039a 0x1cfc1fb813d03a2 0x1bbc39987310032)) (q (w 0x185a091c01b0232 0x1c1c0da85e706ea 0x2bc39d81190dde 0x4f43df81e6827b) (w 0x18ec09182950d72 0x9cc08c8073016e 0x1efc383880080e7 0x203a05bc6ef05ba))) (q (q (w 0x2dc31782bb026a 0x18ec00d8119035e 0x203a05bc07304e6 0x18ba091c7ed056a) (w 0x4f60d781ef0396 0x6c09981350246 0x1e42698b588247 0x6c08c829b027a)) (q (w 0x6d60e587e2827b 0x48c00d82bb027a 0x2e32091c01b035e 0x48c320829f108a) (w 0x1ce08c8073016e 0x2de16f82dd107d 0x2e0c05b85750ef1 0x4641b08439108a)))))) (q (q (q (q (q (w 0x2de31f863b0c82 0x48e422808916b1 0x18043ec88490fa9 0x434299413d8fa6) (w 0x2c0c58af083a3 0x284074400b8012 0x4c409b894b0d56 0x2b74525822f026a)) (q (w 0x104400581af041a 0x1ec423441e78036 0x96603e8a170316 0x2d62144cbd10035) (w 0x42c065828911ca 0x79c12c82230026 0x10440e884730246 0x48e03980b70036))) (q (q (w 0x68413189091199 0x8a43c98add02e6 0x56459081e780f2 0x1af409186d90eaa) (w 0x36c039801b0822 0x96639887551676 0x1bbc36a815f0cbd 0x1cc4fc8b588513)) (q (w 0x1e2c267429381b6 0x274c1f683f70526 0x48c00c8259075a 0xa4e0a9813b01b6) (w 0x1bd436d815f0cc9 0xaae647897a854b 0x1954338898f1511 0xfb41fb82ab0cae)))) (q (q (q (w 0x68415289d30512 0x464039801b0822 0x48c00c8259075a 0xa260a9813b01b6) (w 0x1bd436d8c490c39 0xa240f781f50526 0x48c08c813102a6 0x2172144c0db0036)) (q (w 0x6c30e8733041a 0x4e405c82628527 0x7a42ee8afa84c7 0x2eca155c07d00f6) (w 0x48c00c816382c6 0xad6149825901b6 0x3b4074817d0075 0x4dc0f482ab0162))) (q (q (w 0x23a20bec01b00fa 0x5cc0c58263020a 0xad40be81f3081e 0x36c039801b0452) (w 0x104450882930512 0xa4c06d80730036 0x36c091829315be 0x206c0df801282fb)) (q (w 0x5f60e1817c837f 0x2e6c2ee82290565 0x6412c83ad0362 0x32c05c80db0246) (w 0x23720f4c01b019e 0x33c0df81e90da6 0x36c091801b0196 0x3c40118bda837f))))) (q (q (q (q (w 0x2242ac828902fa 0x8e06d80730036 0x2c415283f71685 0x2f6c1198bd70026) (w 0xa240be80ed01e2 0x1cc00d811908e6 0x36c091801904b2 0x8e0df80230342)) (q (w 0x5f40ac803701e1 0x6c03e818b03e2 0x1f6a0f4c0db00e6 0xa4e50c8263919a) (w 0x3cc029809f021e 0x56403c88e501da 0xa92087c1a10036 0x2c4152c14313a6))) (q (q (w 0x2f5c5ed82330026 0x5f401180ed01e2 0x1cc00d84730512 0x96406d81230232) (w 0x43c0df81e90342 0x6c208812303d2 0x8e0df80db00e6 0x40c4668347084d)) (q (w 0xeb4079805304c6 0x2f6c24240538342 0x2c403c81eb01d2 0x43e00d8153081e) (w 0x23920f4c5430f49 0x684152423380f2 0xfb408880530466 0x104400c82590046)))) (q (q (q (w 0x46406d812300e6 0x1772131c01b037e 0x2bf41318bd7021e 0xa240be813903d6) (w 0x6445d80530466 0x4440df82590246 0x1cc00d84110046 0x82c0be402381b6)) (q (w 0x1f40c581f100a7 0x1992011c01b0046 0x1bd436d86bf03f6 0x7ba0dfc1ad021f) (w 0x14e00d802300a6 0xc8401d800f01e1 0x2c400980630fb2 0x4c409b835500f6))) (q (q (w 0x43a007c01b00f2 0xee49580fb191e 0x209c031c8d30825 0xfb41eb81e90076) (w 0x3c207dc019075a 0xd5400780fb12fe 0x1e4098813702fa 0x96401189d100a6)) (q (w 0x6c03981230822 0xea007c11901b6 0x712011c017075a 0x18fc4d880c107f2) (w 0x1a4c0df80230d7a 0xb144824023802e 0x1bcc31f89b10cc6 0x5c06c81630d7a))))))) (q (q (q (q (q (q (w 0x14e4698b828077 0x8c029803b161d 0x36629281f68077 0x1afc30e827b06e9) (w 0x14c1fc894f0dea 0x5c01d80b701b2 0xee00781190a4a 0xb0a06ccb870e65)) (q (w 0x208430e40fb808a 0x2e0c4698b8e821f 0x155405c878282c7 0x149440d8aa504de) (w 0x252a0bec119001e 0x200a0dfc9410266 0x3cc08687fb185e 0x274c50a8492838b))) (q (q (w 0x229409c807f009e 0x6fc11a8269038a 0x59c292817d031a 0x64408c80fb001e) (w 0x13e08c800f053e 0x187433289990db5 0x6441d8804f13a6 0xec0b180fb0a4a)) (q (w 0x2d6201dc119001e 0xee5ab803b11a6 0x18743b7828b1069 0x10b466f812a809f) (w 0x1fe292845716b2 0x149403f804f0c81 0x58c5ac88d301f6 0x1fe0c8869a809f)))) (q (q (q (w 0x13c03f81910d41 0xec08c800f16ae 0x43c1cb838c8077 0x13e00b805301b2) (w 0x183403fc0c113f5 0x5c10a83950c36 0x18ec03f86b882c7 0x3c02781630e62)) (q (w 0x1d52027c03b002e 0x5c35f80c113f6 0xe5c4a7407f8c82 0x1ccc30e807f00a6) (w 0xee01d800f009e 0x1a44fd80b90bb5 0x1bd4399861d00fe 0x782027c5250eaa))) (q (q (w 0x10bc212874f063e 0x115c1ca839f0736 0x27f41c285da80a7 0x27ec02980b90c2e) (w 0x149459e80fb08e6 0x24f431f4069809e 0x183203fc6bd0de6 0xeb402986071252)) (q (w 0x11cc027806900fe 0x114491404f8a4a 0x27e424e8273106a 0x13c1f68b83021e) (w 0x14940ec821d16ae 0xec0fa8119001e 0xec41068b58808b 0x1cb201dc03b008a))))) (q (q (q (q (w 0x82c01d404589f2 0x1e46388022809f 0x41c08182928047 0x55409c8bd701e6) (w 0x14e03c81ef0342 0x2e0c2e78a8d03d1 0x1a410081e880d3 0x1e40f881731706)) (q (w 0xec02787e700a6 0x234c6388119001e 0x13c3f380530046 0xec03c800f0232) (w 0x8c09788848047 0x992011c03b00f2 0xd0c22a80b50726 0x116428b82b300aa))) (q (q (w 0x26c41d685291512 0x288411483b104e6 0x3c0118693002e 0x1edc05a404f8232) (w 0x14e12f8343115a 0xd0c4568c3d0169 0x14a416084590566 0x14c4d8804f075a)) (q (w 0x28841d886930452 0x3c00b81190046 0xeb449486f4809f 0x1a64d8827b00a7) (w 0x16a029c0530de5 0x1c416080f3085a 0x1eac44b84230276 0xfcc4a788c7151e)))) (q (q (q (w 0xeb44fd80d907fa 0x5ec12f822b02da 0x5c51080c104c2 0x2dc03480530d5e) (w 0x3c3a78a21009e 0x46401183b1002e 0x1d54237807e8047 0x5c04789fa809f)) (q (w 0x127400b80c1009e 0x18cc2cd8c72809f 0x13c03981230c7e 0x8c08c8017001e) (w 0x13c0888922809f 0x4640078023093a 0x13e3c8811c8047 0x1acc0a286bf0d96))) (q (q (w 0xef427e892880a7 0x2e0c4fd825f0eaa 0x522029c0530182 0x18c4319864d0812) (w 0x18ec31f862d0c86 0x5c09183610c6a 0x8c14285cf1706 0xa14029800f0232)) (q (w 0x5c0118b830b9e 0x13a011c00f0232 0x13e399873f029a 0x14e17c82c10ae9) (w 0x122443484690901 0x1dbc2a5854d0a2e 0x25f202dc053029a 0x108c342876f108e)))))) (q (q (q (q (q (w 0x16c216803908ae 0x27f405f80bd065e 0x14a02dc3ad13f6 0x14e02d87550cba) (w 0x152a02dc11d0f41 0x1dac3b787ab10ce 0x1daa02dc05b029a 0x10b401c84570f6e)) (q (w 0x14e027805300b6 0xe142e38a3f0bb5 0xe2c21780b90662 0x27ec4fe814d121a) (w 0x1d843b7868f0e4e 0x13c029828b0506 0x1dba029cb830e9e 0x1edc4c0405b8b66))) (q (q (w 0xa2c44e8771029a 0x1dbc02d890c80d3 0x14e5c1805300d2 0x1d441c988db0e99) (w 0x14c3a280270e5e 0x201c25a40539706 0xa3202dc3930e9a 0x11cc02d4069908a)) (q (w 0x278a02dc72f0e8a 0x15540db84d91326 0x16c02940738032 0x3c01d802301f6) (w 0x4943ca405b8232 0xcf428283930a2e 0x1fd413685a1043e 0x10c421783450172)))) (q (q (q (w 0x23e44fe89fb084a 0x11cc1fc814d08ae 0xb7c084407f875a 0x68411a82bb0fb2) (w 0x1dac58c85711296 0x1fc590408f8542 0x5cc0c6874f011e 0x3ec029884504ce)) (q (w 0x16c08c800f0046 0x1d544228b20811f 0x225c22c88ca816b 0x1bc0e78359097a) (w 0xbd2037c1a1075a 0x2944089826500be 0x145c22c8c411316 0x7fa088c5050a0e))) (q (q (w 0x8c43d580b901c6 0x44410f82a304da 0x6840d2876900de 0x1c4c3b586db0ae2) (w 0x5cc4b0874f00fe 0x2d41d6808f18d6 0x3ec007803b00a6 0x1be02d81190046)) (q (w 0x1dc426c80390aed 0x1edc3d589df0582 0x1fe425876b03fa 0x6943b581730ae1) (w 0x11a43b4884515f6 0x3c29786db00fe 0x1fe08c802301f6 0x1844a582350241))))) (q (q (q (q (w 0x4ec03882c1020e 0x21143b587b70f56 0x3ec01d800f00fe 0x23f203fc1190046) (w 0xb040aa8061118e 0x1ee41c780bf017a 0x115c4fd82f9085e 0xeb439d868b0eee)) (q (w 0x23e0a687b707f2 0x1fc0478c870475 0xec029805b016a 0x46401180fb001e) (w 0x1da203fc06f04e6 0x23f41ac8c21097e 0x23c17e813b00e2 0x72c0e181cf039a))) (q (q (w 0x9cc03f81f50432 0x14c05a83ad00de 0x3c01d802301f6 0x8a01dc05b0232) (w 0x337c3244023808a 0x23e41c9842d0c9e 0x1a45c1404588ae 0x18fc31e8207008a)) (q (w 0x48c1b086410c76 0x3c08c83b10076 0xd7c40f400f8046 0x42c3fd88970c06) (w 0x224c381402381e6 0xfdc275403b902a 0x135c3cd404584fa 0xec40a86ce80a7)))) (q (q (q (w 0x1dc416587548077 0x1dd4332876913fe 0x88409c405b8db6 0x1be35f8a6903e2) (w 0x41c3aa882b0b25 0x1daa03fc0f3007a 0x16c473808f94d2 0x16c047407f80fe)) (q (w 0x23c4c48b50811f 0x25a2047c73300f2 0xf44c4825f113e 0x29ba01ec01f0d7e) (w 0x16c3b5806f041e 0x23c09c80b9007a 0xf600f807f0e66 0x2d6402d82770ea9))) (q (q (w 0xf4037c15d0ee2 0x12c02d8b5880ff 0xf601e815d00fe 0x1bc01e82731725) (w 0x1bc4c4805a80df 0x16c5ad830680b7 0xf601e827300de 0x87c1f383a50561)) (q (w 0xec202dc0c104be 0x16c35f880d16e2 0xcb43208459069e 0xf4c4ec87450cf6) (w 0x16342a9827307da 0x130c3b484e30e26 0x16e2e5858106fa 0x16c250899b0f1d)))))))) (q (q (q (q (q (q (q (w 0x10b436d87550e26 0x10b4416405b8b96 0xa8402d86f705d2 0x1fe2de80ac80df) (w 0x1be27182a100de 0x2d2c1c080c507d1 0x114c1c784270852 0x2d610b8b6c811f)) (q (w 0x1b4400d829d1525 0xc4418684b7034a 0x4460ec853f04a6 0xc2408887c90d2d) (w 0x22d409689888223 0x44439380b50392 0xec40d284b6816b 0x4463688311061a))) (q (q (w 0x84425588370b5d 0xe2205ac0b50222 0xc2c25b81a11922 0x1c9a088c311061a) (w 0x20c2618c4f1276 0xc3418583890b5e 0x184c05a86eb0956 0x44608881f50426)) (q (w 0x6c388893d0c6d 0xc2c25b838903ba 0xec43758311061a 0x2d638280b50222) (w 0x1c341e488c50e55 0xc3c18684630e22 0x2d600780b50e36 0xc345d180650711)))) (q (q (q (w 0x1a5a088c7050616 0xc44185811110ae 0x245a088c0b50e2e 0x1c5c188830d0616) (w 0x2d6088871b016a 0x1c42088c3930e21 0x466187830d118a 0x486187830b1419)) (q (w 0x2d438f81110e09 0xfe44878636816b 0x138c05a86b507da 0x1c442b481210e4e) (w 0xc2c38481190e56 0x433e8715063a 0x6386831b0006 0x418783110a0d))) (q (q (w 0x18dc0688351043e 0x23b41fb83f90e4e 0x1c4438480b50d6a 0x25dc21986088003) (w 0xe4b484571642 0x15342a5851d0d59 0x4465c1890c816b 0x46621687991915)) (q (w 0x322c5c18225004d 0x464380801f0d96 0x193a08cc42d0c9a 0x486112863f0482) (w 0x44406e88c30e05 0x51400f836103fe 0xe401381190242 0xe62168b8308ae))))) (q (q (q (q (w 0x2c82088c13f1285 0x26fc08cc457086a 0x1b403585788243 0x27243c0406b8002) (w 0x1b639d875d001e 0x40f181e50b0d 0x91c12889128247 0xd4c44a84da825f)) (q (w 0x168c3e587230b7a 0x138c37b86990b1a 0x3be077826e827f 0xeb40a4c44f1289) (w 0x1c0d98a5082bb 0x3c233877f02c7 0x2e641ce88c682cf 0xfac06180c50e9e))) (q (q (w 0xfbc1fa8167066a 0x59e00b815d075a 0x5740b381630d89 0x59e00b800f08ce) (w 0x5a400e89a70305 0x11dc23e8199091a 0x169c2f285eb08c2 0xd7c19a85c90b8e)) (q (w 0x11da0b6c00106b6 0x2e640b6846d08d6 0xfbc1fa83f707d6 0x59c00b81d9066a) (w 0x11cc4b9894c82db 0x19405d87f682f7 0x163c0048193149e 0xcd40d781c30b72)))) (q (q (q (w 0x5f623985bd0dca 0x5f40c1c9731655 0x5ee00b847302f6 0x11cc3d0820d0d39) (w 0xfdc0b683a502f6 0x20620b6c167002e 0x189c2f28add08be 0x1e841c583950b8e)) (q (w 0x1e143bd84cb0f1a 0x5c1f783f507ee 0x5ee000816d02ce 0x21145ac80890719) (w 0x1e02044c17b0726 0xe94372839310be 0x1c643bf85bd0292 0x59c0bd816d0112))) (q (q (w 0x52623182da8113 0x253463a820b0f51 0x59c0b680890292 0x25341058a668113) (w 0x31d43b541678292 0x8345de416d82ce 0x684271896882f7 0x82c6388b2b015a)) (q (w 0x1942de817b16b2 0xd7c3b383350712 0x18720bec0170ed2 0x1dac1cb81f300f2) (w 0x6362a9891d08fe 0x138c232820d16d9 0x2f9c26181a1031a 0x1da41af84590962)))))) (q (q (q (q (q (w 0x187403c8c66831b 0x25a43b581a1072e 0x5f40c682f3108a 0x3cc119416d82da) (w 0xf84215817d96b2 0x2f340b982610172 0x11720c6c35f1706 0x9742a4821f0a2e)) (q (w 0x1e4c46a81730912 0xbf20c8c0790f3a 0xd7c1c48083010a 0xcbc1f186748107) (w 0x6340c8861d0106 0x6aa0c6c7690ede 0x10ac04d80470552 0xcdc1f183df04be))) (q (q (w 0x319c30e409b8002 0x26c1c4808300ca 0xd7c0ec8be70342 0x2d94289409b8ed2) (w 0x6460f78add03ea 0xbda0c9c1a1095a 0x13a45fe858704a2 0x170c2e883a304fe)) (q (w 0x64c0fc83730b92 0xe2404180650c3a 0x11640c68767066a 0x1a143b4835f0136) (w 0x1dbc1f883fb0eca 0xdac30a40838002 0x116423080570bca 0x23204dc0010956)))) (q (q (q (w 0x56402b837b0416 0x24543b7405780f2 0x1e4c289408d8ece 0xcd423e891502e6) (w 0x26c02b84630ece 0x2e0c3b780170eca 0x6443b3405780f2 0x1e43b784630972)) (q (w 0x8f4307409b8986 0x2e0c0af8665081e 0x1a94307418d899e 0x29440f9800d02e6) (w 0x26c24d818d0342 0x1afc041807900ae 0x1f0c26b400d802e 0x7bc28981f50b82))) (q (q (w 0x6340d0839706f2 0x133c006861d0ede 0x5c35f80830936 0x31401a802080af) (w 0x2c446380eb0302 0x57c19a86650712 0x7ac04980a70ece 0x4c452887d90342)) (q (w 0x19403e807b026e 0x133c02b87650d0a 0xfec5c183ed0936 0x1afc041876f07e2) (w 0x129c2894021802e 0xd61b48327011a 0xcd401a81b3097d 0xdc42a340358ece))))) (q (q (q (q (w 0x17342a085630aca 0x2d9202bc00108ee 0x14c2688513040a 0xcd401a84c300ae) (w 0x116423180070ece 0x20c006861d0042 0x1dbc3f883fb07e2 0x1a1437a83ed02da)) (q (w 0x5c04486bf0eca 0x10ac02085be801b 0xfc446383890846 0x8600083ad07f6) (w 0xe2421588d10bad 0xd600088c7081a 0x1da410f8a270db5 0x25144898a8901e6))) (q (q (w 0xd41e083c31006 0x30c06280210692 0x1d9c19a83eb0182 0x1d9400683ad001e) (w 0x5c04486bf0d0a 0x30a42448922801b 0x5c35f8767066a 0x317c2c087708043)) (q (w 0x13426182f70582 0x7f413084ed02ea 0x248c244849d0ed6 0x3041f98021001e) (w 0x1a143b2864104f6 0xec41f686bf0dea 0x3400d8b83002e 0x24c416a40218002)))) (q (q (q (w 0x12241c9838d093a 0x5c1fc86311706 0x6c5c180211246 0x361f6800d0762) (w 0x1ce4010c1d1169d 0x1404114845b0daa 0x3c23387370dfe 0x10600b86b9075a)) (q (w 0x1b54026c1070fc9 0x1d0416087df058e 0x1d044bb856700a7 0x154c28b80410d1a) (w 0x15e00d87330dde 0x1f63a08053188d 0x16f2041c7330dde 0x197c325899b0942))) (q (q (w 0x1cec18086d50406 0x20c37b802d0d32 0x19fc39a87070aa2 0x435c87330dde) (w 0x20c2d1807c8107 0x15c00d87330dde 0x25340fa82f680fb 0x20c08082f88107)) (q (w 0x52424e825a8107 0x1d044bb80530106 0x171439d40538e66 0x14c2ad802d0a4e) (w 0x1f428b855704e6 0x1ae439986ef0e6a 0x439f80570036 0x2cac0e58a0080a7))))))) (q (q (q (q (q (q (w 0x161203ec00f0f96 0x240c1ae822b0302 0x12454087390bc6 0x25dc462880306b2) (w 0x1cd42a8807d0e82 0x36400d86b90cfe 0x122439983f70e7e 0x1cdc2338017075a)) (q (w 0x102024c001001e 0x14c02485570a2e 0xfd41f7873f00ae 0x364399801b07ee) (w 0x3600b83ed001a 0x1592020c0af1641 0x1f1c28b856318ca 0x11dc0bc84890aa6))) (q (q (w 0x1d5c341845b16ee 0x58c3ad40498002 0xcd402087630092 0x5c00784670eb2) (w 0x1d5437986bd0e62 0x31d459040418036 0xb0452c40498eaa 0x278417c81f50db2)) (q (w 0x158a029c70f05fa 0xe0c28b84c7087e 0x9cc13c82750aae 0x1d6c3b1810100a6) (w 0x14c0168b2080a7 0x1d5437986bd0092 0x1d8431f801b0082 0xfdc1fa83f907de)))) (q (q (q (w 0xfb400b800d0eaa 0x5bc4838686801b 0xd9c093402d82d2 0x54c082887100b2) (w 0x6c0d8805f00f6 0xdbc23889788083 0x21144a784c50732 0xf145be8b830692)) (q (w 0x7c07d879908ae 0x18d2024c0010866 0x2641e683f9022a 0xfb400f85bd07a2) (w 0x3cc2ca40539706 0x8dc2cf894b0582 0x10cc08a83cd00af 0x1d2202ccb8307da))) (q (q (w 0x2fe4378405f85aa 0x10cc00f805300b2 0x1f61ca810e80a7 0x95c17b81f51405) (w 0x20e15782ad0342 0x11c60f841b03f1 0x1e1c334857901fe 0x1a1c4628435018e)) (q (w 0xeb44a2842d0ee6 0xcc41af88eb112e 0x1d243bf875913fa 0xeb404a8b990002) (w 0x1d243b3835f112e 0x1252023c77f0eb2 0x1d243b3804702ba 0x11e3bf87370eb2))))) (q (q (q (q (w 0xe4425181610df1 0x12ec01084c30dbe 0x231432283590036 0x1d241d688031252) (w 0xf243c387590866 0x2263b386c308ce 0x3da046c1090981 0x24e17d82f90336)) (q (w 0xfb4289829701d9 0x2540478118812b 0x3cc3ae87770d16 0x23e39d876b0cda) (w 0x23c04ac00d0fa1 0x1ee4096874d04a6 0x2094090408f8ed6 0xd443f686fd0a26))) (q (q (w 0x145c04786c7003e 0x200c3b5801b09aa 0x27c05581030f72 0x32c3ae80f30152) (w 0x1d7a047c76b0e9a 0x8cc5ac409b8312 0x23e065801b011e 0x1b204fca3d0245)) (q (w 0x22fa053c74d129e 0x42c140ab86be 0x30e0008444815f 0x171a062c0010b85) (w 0x43fa40c78002 0x3ae00085c881b3 0x1062076c0010af1 0x407340f78002)))) (q (q (q (w 0x426000820281cf 0x12087c00103c5 0x40ed40058002 0x152c0dd825e8003) (w 0x3ee00f80fa824f 0x14820a4c00f0291 0x74c47a415d8912 0x3b406c416394ca)) (q (w 0x22c54d862881db 0x6f428683b11222 0x42c3ea802b01ae 0x7c381823710de) (w 0x74c0e584510cde 0x71c0db859f0582 0x15f4051826c8057 0x2794286408b846e))) (q (q (w 0xac086810b0266 0xae11b83d11296 0x41c33981470ee1 0x7c381802b033e) (w 0x97c27e83e68057 0x28e14080c112ba 0x82c02e8c5703ad 0x61c527405d8362)) (q (w 0x5a61b181a881af 0x181c10d829d060d 0x4ec1c98649072a 0x1e430b416d86c2) (w 0xb4400082fa82df 0x70c0e582ba8003 0x1f2c0da857282eb 0x30a0bcc18916c6)))))) (q (q (q (q (q (w 0xe3c46188470716 0x1d845c1828b1856 0x2c82061c75701b6 0x145c62341818fee) (w 0x63640b801a830f 0x180c5a680790035 0x63608385d5031a 0x180a0c8c2330035)) (q (w 0x64e0c880cb0082 0x64c08281030c05 0x163c1e583b88327 0x62c2de877f1392) (w 0x35c0068a4f0eb6 0x1d401b87390036 0x6340c98009019e 0x1a242fa81470cd6))) (q (q (w 0x26013813b0df6 0xde066815b0235 0x190203ac0c70329 0x1f2066c4e5051a) (w 0x18f431c8535083a 0x253c3208b830b56 0x336320828f019a 0xcd423d801d10a1)) (q (w 0x3c31d805f118e 0xfbc316864301fa 0x18f4401864107ea 0xb7c45c8572819f) (w 0x3cc21180cf079a 0x1224320828f1006 0xfb45c180cd0aa6 0x10b431e863f075a)))) (q (q (q (w 0x190414780cd1316 0x2e0c0348640819f 0x17c19a847680d3 0x122431e863b00d2) (w 0x33c34c84590aa6 0x190414780cd1316 0x15fa034cb8307da 0xb7c2b983010392)) (q (w 0x2a041e240cd8d32 0x2dc31d8467128a 0xd8431a8115079a 0xd645c183ed003e) (w 0x190421983ad118a 0x2de31e80690c7e 0x18ec02f816510a1 0xfbc3168643001e))) (q (q (w 0x18c431e864107ea 0x1a432088c5016e 0x2de31f863d075a 0x18d402c804900a5) (w 0x1a4320863f003e 0x21c36b4053816e 0x14c00686530c56 0x2dc31f80690c82)) (q (w 0xe5421e860680b3 0x1641e68053001a 0x1f2029c6410c76 0xd8431d863d05fe) (w 0xf3202cc0530c82 0xf6c0ef8653087a 0x1904034863f00b2 0x14e0298361016e))))) (q (q (q (q (w 0x2aa000c00107b5 0x31422d85f10b4a 0x1cc1c5805f078a 0x101c147872f001e) (w 0xfe43a187470806 0x15ec000405980a6 0x64046894b01e6 0x1bc43a386810e16)) (q (w 0x62ad8017003e 0xa3409188c10761 0x10cc51a80010e5e 0x1d1c340801900b2) (w 0x2e0c00b801f0de2 0x602983f90e86 0x108c07f837101d9 0x2f405f88c7112e))) (q (q (w 0x1ccc007805f10a2 0xfcc1fe87650d0a 0x1d143aa83ad00a6 0x91c00240598002) (w 0x19c17c8ad50086 0x2f405f835f0b2e 0xcd44288b8901c2 0x155402f8467123e)) (q (w 0x1a140298733001e 0x1d5400f86f504a6 0x402c86db0e8a 0x2b540358a36800b) (w 0xbe446383b1025e 0x2f405f893305fa 0xcd442883c501c2 0x1ccc007805f057e)))) (q (q (q (w 0xff438987650d0a 0x1d541d6805307e6 0x402c86db0e8a 0x7c37a80050ee2) (w 0x3c02f40058002 0xfac3a28733066a 0x304021c755075a 0x1d1402980050d7e)) (q (w 0x37c02140018002 0x4013805307f2 0x1bdc27180cc8003 0x2792021c019000b) (w 0x4cc086850d00ae 0x1d0c1e884330216 0x6400b82371296 0x14c1fc8043051e))) (q (q (w 0x16f2021c0011706 0x238c325805980b6 0x9cc34c82f90582 0xfb437b85a309c6) (w 0x2e0c000801f0dea 0x10dc07540698086 0xa1c14181150b0e 0x1a43b882c705f2)) (q (w 0x1a141f6801f0dea 0x1d141f983fd0eca 0x1b6c5c1875500a6 0x32c403740698086) (w 0xbfc5ac406b89c6 0x194c332806f8eea 0x1a4006806b0ee2 0x402187550db6))))))))) (q (q (q (q (q (q (q (q (w 0x2fd42c040699706 0x10141da407385be 0x1dc458c81070afa 0x8dc37a894b00e6) (w 0x2e0c0008043003e 0x65a039c0690542 0x148c139825f043e 0x1cc35f80c1001a)) (q (w 0x10c3a2805300d2 0xa4402e8a1a80d3 0x354598818910e2 0x143c20e405d8102) (w 0x16434c4073929e 0x1bdc271864b05d2 0xec43d5807280b3 0x45c183ed00ba))) (q (q (w 0x14c071813b0e26 0x1dc416380690a4a 0x10c00f86f50db6 0x354598888480e7) (w 0x70420e407d8102 0x1f41d887ab129e 0x17c19a83eb074a 0x1643b882c700e6)) (q (w 0x149403886f50e66 0x1d1438983ed003e 0x1a407180df0276 0x1b6c5c1800100a6) (w 0x13345a940598086 0x1dc4329866505fe 0x1b6c02c800d00d6 0x10c3aa80690276)))) (q (q (q (w 0x1c2021cb830002 0x16600f823705d6 0x3412f821f056d 0x40218059028a) (w 0x1a407180df0276 0xb1c3b6400180a6 0x14e10f818e8087 0xa2c27580b505f9)) (q (w 0x272419885910f0a 0x444061405993fa 0x1d8436c86f30516 0x3c01680590eaa) (w 0x233c4c1405f8032 0x1254060805f003e 0x17e00c8001001e 0x1bbc027c04f01f1))) (q (q (w 0x64000801f0e66 0x28c35c406980be 0x402f80690e7e 0x27243b3405f8032) (w 0x27f42c8814d0e66 0x1a600086bb001e 0x30405189fb0ec1 0x17c034801f028a)) (q (w 0x1d4a02fc0010032 0x23e422b828b0812 0x1d443a287430de2 0x1ce4fd895280d7) (w 0xb402c40818002 0xb40278732805b 0x1ac00789fd0b22 0x1d8a016c001003e))))) (q (q (q (q (w 0x1bcc28c8039023a 0xb41de87550ec2 0xb6000801f00d6 0x1ae435e89c90d85) (w 0xe406080808073 0x40168017001e 0x12c1128144805b 0xb40138069003e)) (q (w 0x19c2016c00100be 0x1e6c216843519be 0x1d843d088f908ae 0xe4c58986fc809f) (w 0xa2c1ff86ef0762 0x20c202cc04f003e 0x2af41c983951102 0x8fc1ff86ef0762))) (q (q (w 0x4027801f00b2 0x674418856a80b3 0x9441b883c7071e 0x115c2a6854b03ea) (w 0xa2c17e82f909d6 0x13c02c85a901f2 0xbe2027c01f0002 0xa2c22b854b0ac2)) (q (w 0x109c05f80e680b3 0x14ac1d383c707ce 0x22a02fc251058e 0x17fc02f86db053e) (w 0xb04128858702e2 0x152c17e82f9033a 0xb400087550a9a 0xa2c3a287650d0a)))) (q (q (q (w 0x7c02786f50ede 0x40c0828012809f 0x23c405c813901ae 0x1c4013813b0002) (w 0x3ec37c86ef0dda 0x14941ff83b100f2 0xca41dd405f803e 0x1daa035c4630ada)) (q (w 0x20624487a3096a 0x12041d884590991 0xdb446b4087901a 0xd2c24b845902d2) (w 0x21c19783e5074a 0x1ac3b48c2111d6 0x152c24485170102 0x1dbc3b286850a9a))) (q (q (w 0x9c00086db0e66 0x1dbc14586bb0a4a 0x13c00f805f029a 0x41c0cf406b805a) (w 0x13c038806b0103 0x1e52027c02d003e 0x16411f899d09d6 0x19c44ea899e80b3)) (q (w 0x23e422b879b09e2 0x1ae00087610e02 0x10d436688291395 0xa042e786bd11f2) (w 0x4a4510408784e6 0x22e124890b0d66 0x16a4095860b1641 0x22c295855b11f2)))))) (q (q (q (q (q (w 0xd2c1e380c70bfa 0x21c2a6854b0912 0x422b837119c2 0x1ac0278017005a) (w 0x28f41a2807480d7 0x10bc06082c904c2 0x1dec34786cb0dce 0x289417e80590ec2)) (q (w 0x422b806b06e2 0xb4a03ac04f002e 0x43c12384f10b76 0x3043b6825f08ae) (w 0x1dec365873f11f2 0x5c00080590ec2 0x13c51280750542 0x9ac093405980d6))) (q (q (w 0x1afc14080c100d7 0xb400080590ede 0x1aa02cc04f002e 0xa0403540758002) (w 0x19c417f870080d7 0x5340a0814b0c4e 0xb4000806b00b2 0x13c00b81450182)) (q (w 0xb403a406b80b2 0x1dbc14080170182 0x13c02c814500d6 0x27240078644805b) (w 0x18fc31d863d0002 0x10d44cf862a809f 0x1ae016804e80b3 0x181c07b84890969)))) (q (q (q (w 0xe2c1ca838f085e 0x18fc1c984570c92 0x156c035864d0002 0xb431a80150c82) (w 0x269200ac02d0c76 0xb400a864f0002 0xb41b0802d0c82 0x10d44ea8058802b)) (q (w 0x18fc47c84570c9e 0xb400a80010c82 0x19040b6863a80b3 0xb400a801f00b2) (w 0x29a016c845002b 0xe4c3a9842d198a 0x1d0c3a288f908ae 0x16600080190e5e))) (q (q (w 0x187c03681771785 0x11c1ca839311f2 0x1ae4fe89c90ece 0x23dc0cc845b05dd) (w 0x31c27985eb09be 0x2c841c783a90432 0xcd44dc861b06e2 0x1d641ca84570726)) (q (w 0x14fc000806b0eaa 0x1ae02c874f002a 0x1a9c22d89970e71 0x10d4063865f0bfa) (w 0x10b44bb842f0862 0x27f422b88f90666 0x1cc43998737075a 0x43a7805900d6))))) (q (q (q (q (w 0x16600780150a7e 0x118c02480050ea5 0x643a180990e8a 0x1bda024c015002e) (w 0x1ae00a80010f22 0x1b6c02d82e91059 0xbcc21680cd08c6 0x1d600a84e30dee)) (q (w 0x1dac043c2c70461 0x118c1e888450db6 0x1b6a045c7710e26 0x1cca043c713010e) (w 0x138c092408d80d6 0xe4c44440a3802a 0x447c801500d6 0x29c0468740814f))) (q (q (w 0xf42046c00111f2 0x1dac043878908b2 0x1dc40458769005a 0x3ec046873300ea) (w 0x23e46424087802a 0xb0420f84048117 0x10c17c825f0db6 0x1afc3b880c104f6)) (q (w 0xb4051808b0dea 0x12400080870532 0xb4590404380b2 0x1ba2021c0430eaa) (w 0xac348877d013e 0x31d41d888f90e82 0x86408b402b8002 0x2ebc56a806102aa)))) (q (q (q (w 0x1e1c3a089671056 0x16f404c88f908ae 0x404580010056 0xedc2e980d88057) (w 0x115c1b8843b071e 0x1d643b18049866a 0xac3a187310eae 0x403585a90002)) (q (w 0x1e5a015c0590086 0x33413985bd0c96 0x138c37b813f0d32 0x21e38980150002) (w 0x24c51f81a3015d 0x22e16389b7147a 0x15c2cf82dd1055 0xec404586db00af))) (q (q (w 0x1d94342825318ea 0x1872045c7550ee2 0x107456a89b7010a 0xf443728c210db6) (w 0x1c4c04585bd0ed2 0x1d143b387710e66 0x55403e83b0810b 0x21c3648b5904ca)) (q (w 0x15c2de408b802a 0xe94042808b07a2 0x23c405e80bf1372 0x1ccc3b380870ee2) (w 0xac3a287550dea 0x10c02c80150002 0x21606088f08057 0x5c3c386cd0e82))))))) (q (q (q (q (q (q (w 0x1d5c02487588117 0x1ac04588f90e62 0x10c01580170002 0x21435f404980b2) (w 0x12402cc7330ece 0xac00b80430002 0x143c1e98c968057 0x10e030841d14f2)) (q (w 0x112c28a83770659 0xf74284802e8093 0xbe00a85110aae 0x1444017803107b9) (w 0xbc13987aa805f 0xec41638049005f 0x93c1e882911192 0x1d43b880fb08c6))) (q (q (w 0x1c438980430ed6 0xc600a813b0a4a 0x3ec46482c7111d 0x10b401740498ee2) (w 0x17402482c70762 0xc43b480811192 0x1d43b880430ed6 0x4ec07d814d0e26)) (q (w 0xac0388525002a 0x138c1748054805f 0x2aec0484031802a 0x1e243444043829a) (w 0x5cc19780530b6a 0x97c13083e907ce 0x1bd4399876b04f6 0xb401880430ee2)))) (q (q (q (w 0xbc0a283430532 0x435d800f00e2 0x9a016c02b004e 0x1daa017c02b00d2) (w 0x1f41d881fd11ee 0x1dc400a805713be 0xb1c23285648063 0x1b944648517083a)) (q (w 0xc42de83d1092e 0x23c406e89b9074a 0x1d9c38987330ee2 0x402f814d010e) (w 0xb435d80270276 0x54015802f0a4a 0x1d9c4788732805f 0xd0c2cc814d0063))) (q (q (w 0x9c000802f028a 0x2d62015c02d0056 0xb600a84f7049a 0x25dc1ca82ff1971) (w 0xb400084571056 0xb9402d402d8056 0xbe00f804b0c4a 0x27040d088d30005)) (q (w 0x1b6c07988b502ea 0x199441586530852 0x25f4017877100de 0xf9c19b83a7075e) (w 0x1d9439980c107d2 0xb43aa86bf0d0a 0x5c00a8001001e 0x1ca001c02b003e))))) (q (q (q (q (w 0x162017c0390182 0x7c00b8001005a 0x121a001c0030056 0xb622c80531902) (w 0x5c000800f005d 0x92a017c02b003e 0x5fc30c4043893a 0xc12024c4630292)) (q (w 0x1da2029c2e5045a 0x1ccc3b8876b0f12 0x12402981010eaa 0xf9c197802d054e) (w 0x514060800107d2 0xbc021801f002e 0x5401580030276 0xc09d89ba805b))) (q (q (w 0x138c65840438056 0x20ac19d81128093 0x2cc18282e305ae 0xc09d80010092) (w 0x10c01780150056 0x14c08080308087 0x30409d80010086 0x7c00b8003028a)) (q (w 0xbc00a802d0056 0x193a00ac04f0007 0x18fc015c8f900d6 0xc1b086410002) (w 0x4015402d802a 0xc31f80150c82 0xe4c4dd86488003 0x1904000813b0c76)))) (q (q (q (w 0x123a000c003005a 0x119c16d4003852a 0x56000801b001e 0x4c409a80e516b9) (w 0x74c09e8a4b15ba 0x2c4c53281c903aa 0xae000801b0192 0x1cf419a85171161)) (q (w 0x31ac10f81730bc6 0x344015829506a2 0x6c0698019008e 0xae00780150002) (w 0x1ef2016c20d0755 0x2ddc2448173041a 0x1d9c40e833508ee 0x3c01587330ed2))) (q (q (w 0x400d8019002a 0x7b40ae84f48057 0x1d243a5820d035e 0x1c62017c0010036) (w 0x5cc0b18707005a 0xbc10681af03da 0x3c01580010036 0x444bb402b802a)) (q (w 0x2fb450140118bc6 0x3c000801b041a 0x27243aa402b8056 0x1e7c289402d801a) (w 0x3bc1a8402f87ee 0x41f6802f052a 0x56411340318032 0xe845ac865f02de)))))) (q (q (q (q (q (w 0xc403681190726 0x4068801b0032 0x21fc19084a48063 0xfb401782950ab2) (w 0x31c2021c0010036 0xe4c1d08b5902de 0x400d80310052 0xa5463540298056)) (q (w 0x26345bb876f02e6 0x1ccc3a28001066a 0x5cc14a82668063 0xcd44c68b770ede) (w 0x1d9c3b580310e66 0x401487450ed2 0xa600a800f0056 0x115c1c980110cbd))) (q (q (w 0x3401c806d0232 0x5c00a800f0056 0xb400b40118052 0xa4008800f0ece) (w 0x1ef2008c0110e66 0x19c2f440178426 0x12241388017043e 0x6c5bb847702e6)) (q (w 0x116c00080d1004e 0x44004800f008e 0x5bc04e8156802f 0x53c3df87070bce) (w 0x9c00b8b09066a 0x3c02380d10022 0x5e000801b01a6 0x2ddc0328173149d)))) (q (q (q (w 0x207a014c3350302 0x179c04e8079081e 0x34c00b80290f7e 0x4400480270036) (w 0x3c023800101a2 0x30040a14017802a 0x6bc4608add0046 0x19463885e88047)) (q (w 0xa619a81811392 0xa43df84e70bcd 0x5c40b80230086 0x400d80d1008e) (w 0x540088027001e 0x15041a68034802f 0x140400e80970782 0x25140338b7708ee))) (q (q (w 0xcd41d688511392 0x406d87330eaa 0x1d943428011004e 0x5440e87690ece) (w 0x5e00b800f002b 0x762f389c90bd1 0x79c36a89c90db1 0x9c09d8089003a)) (q (w 0x840068011028a 0x400d800f08ce 0x3cc0c84023802e 0x1b5405c8029807e) (w 0x9c4e482450dde 0x340078011028a 0x400d8079002e 0x2aac01486d88057))))) (q (q (q (q (w 0x7403c802b0de6 0x84011806d06ca 0x400d800d000e 0x514013800f08ce) (w 0x240a003c011002e 0x6840b984b31072 0x1e456e82130f26 0x41c05c82328043)) (q (w 0x1efc398802b13f6 0x74010806d0726 0x400d800d008e 0x2400b8027001e) (w 0x3c00a8011000e 0x7c5778a02800f 0x26000801b0422 0x2d62007c00f000e))) (q (q (w 0x1c000815b0236 0x27640194007801e 0x437b8a851336 0x192c03f400f800e) (w 0x2008c00709c6 0x206c578401582c2 0x5e00381890136 0x274c00ec07902f5)) (q (w 0x5c00680010036 0x5c0b580010036 0x50a010c0010036 0x400d8021003a) (w 0x2c403c8354803b 0x32400980cb081e 0x740a9829b0016 0x6c00380170b72)))) (q (q (q (w 0x114336401d8002 0x288408c87a10cb2 0x2e541558a4e8043 0x62404d8bcd1436) (w 0x1c2654023800e 0x1f442298020804f 0x6c00e8023001a 0x28aa014c0190002)) (q (w 0x50c0af8a690416 0x1d5436d86650ed6 0x8c01486f502d6 0xa6000801b003a) (w 0x103c3f380410025 0x400d80790416 0xa4016cb590057 0x6c01185b9004e))) (q (q (w 0x7600e80070002 0x214a011c1a70001 0xc942ae8b630472 0x1c0648b1314ca) (w 0x4589801a8053 0x150c24885d88063 0x20ac01d84570ace 0x3405685170062)) (q (w 0x1c01185bd0052 0x8e00e80010036 0x19943298b130ee1 0x1c01187550db6) (w 0x2972011c0010036 0x8f405480a107b2 0xa4056855d0a7a 0x54c0188c750b7a)))))))) (q (q (q (q (w 0x400d80070046 0x47c3384023803a 0x1ee405281470882 0x863e8802102a2) (w 0x1d9c3b789950ed5 0x19c2010c0210e66 0x1c043bd868f0212 0x133c27d83f70a26)) (q (w 0x51c09040298032 0x5444c58517137e 0x8c01487d1085a 0x2abc1214031803a) (w 0x6b424582c5055a 0x1b6c3b7876b0cca 0x34401886f50ece 0xce00e80230002))) (q (q (w 0x1d9c3b787a70ed5 0x116405685170062 0x1c019800d0042 0x86011801d0032) (w 0x20ac08980290fa1 0x62010c0230042 0x2282014c023005e 0x265c25f805104aa)) (q (w 0x40a981b309b2 0x17843d385f2805f 0x152c13987b50a22 0x1041dd85170682) (w 0x614014802f0b7a 0x6c00380d105d2 0x7401180210002 0x103c03b8c248053)))) (q (q (q (w 0xbe5ac80790416 0x6c00380290b72 0x840a98023003a 0x1dc0ab40298002) (w 0x2d6403c820b013a 0x54c011801b01a2 0x1c19280010042 0xa4192802f0052)) (q (w 0x8c00e801b000e 0x86000802102a6 0xe5c30e807901e9 0x1dac245824302e6) (w 0x8439987670ede 0x400d801d0046 0x196c447808e803b 0x1ec16080131376))) (q (q (w 0xf401b882b060a 0x9c3f4820911ce 0x257c00f80070b72 0x740ad801b002a) (w 0x245ac40158002 0x740ad811b002a 0x5642280098002 0x10b400781790129)) (w 0x6c27186f708ea 0x5400380090002 0x3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,9187518983037898842265),(2,139104932552818),(3,115),(4,2031802),(5,132506654728327),(6,12886392921),(7,1139547610426130589),(8,9335174024060569305245),(10,16175128762),(11,132506654793903),(12,1523798),(13,1425561),(14,1139537712204169313),(21,1053969319418110097),(22,1080992568933105821),(32,128653397794955),(37,16980123835),(38,103366643802269),(49,8892371094353166794928),(59,53199193144131744341041287),(65,4665404865257995023165496177672215),(74,8855301946575067816028),(86,1099002566376079474),(93,1121528812595069104),(100,16174669963),(106,1121496924274450528),(128,9298280538107340922913),(137,138550948626528),(159,9335174024061106192498),(164,15772475567),(179,8670789465990589456480),(186,12550807706),(190,1080960128105234459),(193,126456052441258),(195,1103450634692812860),(214,85768349900827),(220,8486322025257252274310),(273,136355549569126),(279,1085464276884332678),(283,102816619585650),(364,842266599142613106),(365,15772434607),(402,138555109695602),(424,1121496924475826326),(473,1139544862318485597),(477,134155586928754),(488,124257364795506),(490,75263491412736369298186390),(514,864776898751496253),(519,86321931640974),(520,1040432681274695833),(570,16376160370),(617,1121528813870080175),(624,134705409581170),(625,139104933027954),(644,136905641074802),(648,101167351881842),(674,1139547610090455154),(713,1053895095537590298),(728,480375747861562147987881312390),(732,107214867447922),(734,15705358563),(750,124804368777350),(764,702641815480746012),(809,563012631691485213),(823,842273747041992818),(891,139104932823154),(967,8633778840820672847931),(986,828762948495417479),(996,106665581437103),(997,16980541611),(1000,8855301932277457191000),(1001,80273610948698),(1002,1134987379708313724),(1003,864771402066083904),(1004,80273610948704),(1005,837749804301860922),(1035,12550791307),(1043,132505715417264),(1045,16912711773),(1063,55616491363022193669849224),(1095,563012083009683516),(1096,9002812801486598889555),(1144,463919145969901590),(1196,1085493966584332463),(1207,16107577519),(1244,463919145969926223),(1256,127005338452103),(1261,1121502421899804825),(1287,414381199000559645),(1317,132502896590990),(1335,79172421288015),(1386,463918595677175822),(1390,132502896590993),(1395,824256600088977543),(1429,1035927981665935530),(1452,1966224),(1506,75264635363083714307678358),(1531,106115422945455),(1594,16175161519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1f4200fc2950821 0x8e00680219056 0x24000801b003e 0x16e4016801d002a) (w 0x6c00f8149000e 0x7600a80090002 0x1bdc007842d0f1d 0x1d540a480070b72)) (q (w 0x6c004801f0db6 0xac537400f8002 0x1ccc3b5800f0226 0x7c2dc8149003a) (w 0x24000801b002a 0xa540c1400f800e 0x138c23a87cb027e 0x1c00480010036))) (q (q (w 0x194c3ea4015801e 0x14442fc87db0fa6 0x1c00082950f6a 0x740068456803b) (w 0x31d408080c91056 0x5400380010036 0xb1c0c3401f8012 0x1f6c3e987d50776)) (q (w 0x1ed428883d50fae 0x54c003829501a2 0x142405d40278002 0x7c01385b9015a) (w 0x32463a820d0b7a 0x5400780010036 0x7ba00fc0070012 0x7403d81b112de)))) (q (q (q (w 0x7c00480010036 0x544158095002a 0x104013401d803e 0xd445e284e105b6) (w 0x400d829501a2 0x7c0038009002a 0x103c2d84015803a 0x1e4105807703e2)) (q (w 0x54c00a85b916b2 0x400d801f003a 0xecc5074015800e 0x138c2a288910b7a) (w 0x194c1568771043e 0x1c33281ad058a 0x6436d87550dea 0x76004800f002a))) (q (q (w 0x1c0008295027d 0x1f62013c011003f 0xa5406a87b50192 0xa600480010036) (w 0x108409c806515a9 0x26e405c808301e6 0xa400686bf11e2 0x54c0138771058e)) (q (w 0x1c4c37a8001003a 0x1d9c36d87550e66 0x2400780150032 0x138416d8040803b) (w 0xd445e287d90226 0x34406a801f0f6a 0x24000801b052a 0x3c00a8713000e))))) (q (q (q (q (w 0xb14041401f803a 0x1bd40008665035a 0x3447886bf0db6 0x543b38733003e) (w 0x20a013c019001e 0x443b882c702fa 0x1afc47880b9004e 0x1b6c00e801f001a)) (q (w 0x5437a87330ece 0x64000801b001e 0x8244ed400f8012 0x6c004800f02b6) (w 0xf5c03140098002 0x4dc07880e9104e 0x2b74525822f0262 0xa6c00581af041a))) (q (q (w 0x400d80170012 0x4c08582d88017 0x1c11181af13a2 0x6c005881708e6) (w 0x12005c0090002 0x134c0104005800e 0x2c001800d000a 0xe00080090036)) (q (w 0xc006c2dd0099 0xe00480010036 0x2b9c337810b0bb9 0x1c00083d1046e) (w 0x7cc012884e801f 0x4d4099812d0372 0xa6c59581750216 0x205c00081af001e)))) (q (q (q (w 0x6c00480030023 0x256401140138002 0x6bc40b800f000a 0x24000801b0026) (w 0x400d800d0006 0x101444740038012 0x134c41587710ed6 0x2c0a48769000a)) (q (w 0xc00480010036 0x24000801b001a 0x3cc0b385928017 0x25640ba882b0ed6) (w 0x6bc0078b2b000a 0xc3aa80070022 0x6c004800b102e 0x400d800d0002))) (w 0xa5c19240038012 0x1c0008bf70f92 0x6c00480030096 0x2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h40 h55 h59 h61 h64 h79 h84 h86 h90 h95 h111 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3343 u209 209)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1199,Z2235,Z3854⟩,⟨Z353,Z1404,(R (R Z2641 u119 119) u123 123),(R Z3995 u107 107)⟩,⟨(R Z639 u15 15),(R (R Z1654 u95 95) u128 128),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4077⟩,⟨Z937,(R u40 Z1959 40),Z3323,Z4154⟩⟩,⟨⟨(R Z113 u131 131),Z1236,Z2294,Z3913⟩,⟨(R u65 Z440 65),Z1447,Z2681,(R Z4025 u112 112)⟩,⟨Z718,(R u98 Z1730 98),Z2972,Z4096⟩,⟨Z1023,(R u40 Z2031 40),Z3495,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1285 u81 81) u90 90),Z2344,(R Z3931 u112 112)⟩,⟨Z522,Z1500,(R (R Z2752 u119 119) u125 125),Z4042⟩,⟨Z790,(R (R Z1794 u103 103) u107 107),Z3085,(R Z4113 u103 103)⟩,⟨Z1069,(R u34 Z2128 34),Z3633,Z1069⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2513,(R Z3950 u107 107)⟩,⟨Z575,Z1536,(R u86 Z2795 86),Z4060⟩,⟨Z815,Z1867,Z3196,(R Z4131 u109 109)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2174,Z3769,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u86 Z1210 86),Z2242,Z3896⟩,⟨(R Z401 u104 104),Z1412,Z2647,Z4007⟩,⟨Z652,Z1659,Z2947,(R Z4081 u107 107)⟩,⟨Z961,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3390,Z4158⟩⟩,⟨⟨(R u65 Z125 65),Z1248,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3917⟩,⟨(R u65 Z449 65),Z1464,(R (R Z2699 u84 84) u114 114),Z4030⟩,⟨Z722,(R u98 Z1736 98),Z2989,Z4100⟩,⟨Z1043,Z2067,Z3517,Z1043⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),Z2375,Z3936⟩,⟨(R Z534 u15 15),Z1507,Z2767,Z4047⟩,⟨Z794,(R u40 (R u34 Z1810 34) 40),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4118 u107 107)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2137 34),Z3641,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z310,Z1381,(R (R Z2539 u81 81) u114 114),Z3955⟩,⟨Z612,(R u86 Z1546 86),(R u40 Z2875 40),Z4064⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u103 103) u109 109),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z4136 u112 112)⟩,⟨Z1161,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3794,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1217,Z2269,Z3903⟩,⟨(R Z405 u104 104),Z1426,Z2656,Z4015⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4085 u112 112)⟩,⟨(R (R Z966 u81 81) u84 84),(R u40 Z2017 40),Z3428,Z4162⟩⟩,⟨⟨(R u65 Z129 65),Z1259,Z2331,Z3923⟩,⟨Z486,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4034⟩,⟨(R u111 (R u79 Z759 79) 111),Z1751,Z2994,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u86 Z1052 86),Z2083,Z3559,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),Z2448,Z3941⟩,⟨(R u79 Z544 79),Z1516,Z2781,Z4051⟩,⟨(R Z799 u15 15),(R u98 Z1828 98),Z3112,(R Z4122 u107 107)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2152 98),Z3691,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3959⟩,⟨Z616,Z1618,(R (R Z2907 u119 119) u128 128),(R Z4068 u107 107)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u40 (R u34 Z1916 34) 40),(R (R Z3224 u125 125) u128 128),(R Z4140 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2226,Z3813,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u86 Z1224 86),(R (R Z2274 u107 107) u112 112),(R Z3907 u107 107)⟩,⟨(R u1 Z421 1),(R (R Z1441 u84 84) u90 90),Z2671,Z4021⟩,⟨(R Z695 u142 142),(R u98 (R u65 Z1695 65) 98),Z2966,Z4092⟩,⟨(R u18 Z974 18),(R u40 Z2025 40),Z3488,Z4166⟩⟩,⟨⟨Z185,Z1277,Z2339,Z3927⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),Z2733,(R Z4038 u103 103)⟩,⟨(R (R u79 Z771 79) u95 95),Z1765,(R (R Z3015 u90 90) u114 114),(R Z4109 u103 103)⟩,⟨(R u86 Z1059 86),(R (R Z2112 u107 107) u109 109),Z3602,(R u86 Z1059 86)⟩⟩,⟨⟨Z244,Z1349,Z2488,Z3946⟩,⟨(R Z562 u107 107),Z1529,(R u86 Z2788 86),(R Z4055 u109 109)⟩,⟨(R u79 Z808 79),Z1852,(R (R Z3122 u123 123) u128 128),(R Z4127 u109 109)⟩,⟨Z1129,(R u98 Z2160 98),Z3730,Z1129⟩⟩,⟨⟨(R u79 Z334 79),Z1399,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3985⟩,⟨Z627,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2912,Z4073⟩,⟨Z926,(R u98 Z1937 98),Z3317,Z4147⟩,⟨Z1189,Z2230,Z3823,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1200,Z2236,Z3866⟩,⟨(R u40 Z362 40),Z1406,(R (R Z2642 u119 119) u123 123),(R Z3997 u109 109)⟩,⟨(R u79 Z645 79),(R (R Z1655 u95 95) u128 128),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4078⟩,⟨Z938,(R u40 Z1962 40),Z3325,Z4155⟩⟩,⟨⟨(R u65 Z115 65),Z1239,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3914⟩,⟨(R u65 Z443 65),Z1452,Z2690,Z4026⟩,⟨Z719,(R u98 Z1731 98),Z2977,Z4097⟩,⟨Z1037,(R u40 Z2037 40),Z3496,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1286 u81 81) u90 90),Z2345,Z3932⟩,⟨Z528,Z1501,Z2753,Z4044⟩,⟨Z791,Z1799,Z3086,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u34 Z2131 34),Z3635,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z288,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2525,(R Z3951 u109 109)⟩,⟨Z584,(R u86 Z1540 86),(R u86 Z2799 86),Z4061⟩,⟨Z817,Z1868,(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4132 u109 109)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2179,Z3771,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u86 Z1211 86),Z2247,Z3900⟩,⟨(R Z402 u104 104),Z1413,Z2652,Z4009⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1663 1) 34),Z2948,(R Z4082 u107 107)⟩,⟨Z962,(R u40 Z2013 40),Z3422,Z4159⟩⟩,⟨⟨(R u65 Z126 65),Z1251,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3918⟩,⟨(R u65 Z450 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2700,Z4031⟩,⟨Z723,(R u98 Z1739 98),Z2990,Z4101⟩,⟨(R Z1044 u22 22),Z2070,Z3524,(R Z1044 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R (R Z2376 u109 109) u112 112),Z3937⟩,⟨(R u79 Z539 79),Z1510,(R Z2776 u22 22),Z4048⟩,⟨Z795,(R u40 (R u34 Z1811 34) 40),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4119 u107 107)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2145 98),Z3642,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z316,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3956⟩,⟨Z613,(R Z1549 u90 90),(R u40 Z2878 40),Z4065⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3220,(R Z4137 u112 112)⟩,⟨Z1167,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3799,Z1167⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1218,(R (R Z2270 u107 107) u112 112),Z3904⟩,⟨Z406,Z1427,Z2664,Z4018⟩,⟨Z674,(R u98 (R u65 Z1689 65) 98),(R Z2963 u125 125),(R Z4086 u112 112)⟩,⟨(R (R Z967 u81 81) u84 84),(R u40 Z2019 40),Z3445,Z4163⟩⟩,⟨⟨(R u65 Z130 65),Z1260,Z2332,Z3924⟩,⟨Z498,Z1479,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4035⟩,⟨(R u111 (R u79 Z763 79) 111),Z1754,Z2997,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u86 Z1053 86),Z2086,Z3560,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R u40 Z2450 40),Z3943⟩,⟨Z546,(R Z1525 u22 22),Z2782,Z4052⟩,⟨(R u79 Z804 79),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R Z4123 u107 107)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2154 98),Z3697,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z329,Z1394,Z2594,Z3960⟩,⟨Z618,Z1620,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4069 u109 109)⟩,⟨Z917,(R u40 (R u34 Z1917 34) 40),(R (R Z3225 u125 125) u128 128),Z4141⟩,⟨(R (R Z1181 u95 95) u119 119),Z2227,Z3814,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1228,Z2281,(R Z3908 u109 109)⟩,⟨(R u1 Z423 1),(R (R Z1442 u84 84) u90 90),Z2673,(R Z4022 u103 103)⟩,⟨Z701,(R u34 Z1714 34),Z2968,Z4093⟩,⟨(R u18 Z981 18),(R u40 Z2026 40),Z3489,Z4167⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1280,Z2341,(R Z3928 u103 103)⟩,⟨Z515,(R (R Z1497 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z4039 u107 107)⟩,⟨Z777,Z1768,(R (R Z3016 u90 90) u114 114),(R Z4110 u103 103)⟩,⟨Z1063,Z2117,Z3604,Z1063⟩⟩,⟨⟨Z275,Z1355,Z2499,Z3947⟩,⟨Z565,Z1530,(R u86 Z2789 86),(R Z4056 u112 112)⟩,⟨(R u79 Z809 79),Z1854,Z3177,(R Z4128 u109 109)⟩,⟨Z1130,(R u98 Z2161 98),Z3745,Z1130⟩⟩,⟨⟨(R u79 Z340 79),Z1400,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3987⟩,⟨Z628,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2920,Z4074⟩,⟨Z934,(R u98 Z1938 98),Z3318,Z4149⟩,⟨Z1190,Z2231,Z3847,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,Z2240,Z3868⟩,⟨(R u40 Z363 40),Z1407,(R (R Z2645 u119 119) u123 123),(R Z3999 u112 112)⟩,⟨(R u79 Z646 79),(R (R Z1656 u95 95) u128 128),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4079 u103 103)⟩,⟨Z941,(R u40 Z1965 40),Z3327,Z4156⟩⟩,⟨⟨(R u65 Z117 65),Z1242,(R (R Z2298 u47 47) u173 173),Z3915⟩,⟨(R u65 Z446 65),Z1453,(R (R Z2696 u84 84) u114 114),Z4028⟩,⟨Z720,(R u98 Z1732 98),Z2978,Z4098⟩,⟨Z1038,Z2064,Z3498,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),Z2354,Z3934⟩,⟨Z532,Z1503,Z2755,Z4045⟩,⟨Z792,(R u40 (R u34 Z1800 34) 40),Z3087,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u34 Z2132 34),Z3637,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z300,Z1369,(R (R Z2537 u81 81) u114 114),(R Z3952 u112 112)⟩,⟨Z593,(R u86 Z1541 86),Z2859,Z4062⟩,⟨Z820,Z1875,(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z4133 u112 112)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3773,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u86 Z1212 86),Z2249,Z3901⟩,⟨(R Z403 u104 104),Z1418,Z2654,Z4011⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4083 u109 109)⟩,⟨Z963,(R u40 Z2014 40),Z3424,Z4160⟩⟩,⟨⟨(R u65 Z127 65),Z1254,Z2329,Z3920⟩,⟨(R u65 Z452 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2707,Z4032⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2991,Z4102⟩,⟨(R Z1046 u22 22),Z2076,Z3547,(R Z1046 u22 22)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1302 18),(R (R Z2377 u109 109) u112 112),Z3938⟩,⟨Z541,Z1512,(R Z2778 u22 22),Z4049⟩,⟨Z796,(R u34 Z1813 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4120 u107 107)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2148 98),Z3644,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z319,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3957⟩,⟨Z614,Z1606,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4066⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1906 34) 40),Z3221,(R Z4138 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3800,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1222 86),(R (R Z2271 u107 107) u112 112),Z3905⟩,⟨(R u1 Z417 1),Z1430,Z2665,Z4019⟩,⟨Z675,(R u98 (R u65 Z1692 65) 98),(R (R Z2964 u123 123) u125 125),Z4087⟩,⟨(R u18 Z971 18),(R u40 Z2020 40),Z3449,Z4164⟩⟩,⟨⟨Z141,Z1273,Z2333,Z3925⟩,⟨(R (R Z509 u66 66) u90 90),Z1490,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4036⟩,⟨(R u111 (R u79 Z765 79) 111),Z1763,Z3003,(R Z4106 u103 103)⟩,⟨(R u86 Z1057 86),Z2088,Z3585,(R u86 Z1057 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1343,(R u40 Z2453 40),Z3944⟩,⟨(R u79 Z550 79),(R Z1526 u22 22),(R u86 Z2783 86),(R Z4053 u103 103)⟩,⟨(R u79 Z805 79),(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2157 98),Z3704,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u79 Z331 79),Z1395,Z2598,Z3981⟩,⟨Z624,Z1623,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4070 u112 112)⟩,⟨Z922,(R u40 (R u34 Z1918 34) 40),(R (R Z3226 u125 125) u128 128),Z4143⟩,⟨Z1182,Z2228,Z3816,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1233 u84 84),Z2283,(R Z3909 u112 112)⟩,⟨(R u1 Z424 1),(R (R Z1444 u84 84) u90 90),Z2678,(R Z4023 u107 107)⟩,⟨Z704,(R u34 Z1715 34),Z2969,Z4094⟩,⟨(R u18 Z983 18),(R u40 Z2028 40),Z3491,(R u18 Z983 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1282 u81 81) u90 90),Z2342,(R Z3929 u107 107)⟩,⟨Z516,(R Z1498 u125 125),(R (R Z2748 u119 119) u125 125),(R Z4040 u109 109)⟩,⟨Z788,Z1769,(R (R Z3017 u90 90) u114 114),(R Z4111 u103 103)⟩,⟨Z1064,(R u34 Z2119 34),Z3613,Z1064⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2511,Z3948⟩,⟨Z571,(R u86 Z1534 86),Z2793,Z4057⟩,⟨(R u79 Z811 79),Z1860,Z3194,(R Z4129 u109 109)⟩,⟨Z1132,(R u98 Z2163 98),Z3756,Z1132⟩⟩,⟨⟨(R u79 Z343 79),Z1401,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3989⟩,⟨Z637,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2922,Z4075⟩,⟨Z935,(R u98 Z1948 98),Z3319,Z4151⟩,⟨Z1191,Z2232,Z3848,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1208 u22 22),Z2241,Z3895⟩,⟨Z400,Z1411,(R (R Z2646 u119 119) u123 123),Z4005⟩,⟨(R u79 Z647 79),(R (R Z1657 u95 95) u128 128),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4080 u103 103)⟩,⟨Z960,Z1971,Z3328,Z4157⟩⟩,⟨⟨(R u65 Z118 65),Z1247,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3916⟩,⟨(R u65 Z447 65),Z1455,(R (R Z2697 u84 84) u114 114),Z4029⟩,⟨Z721,(R u98 Z1735 98),Z2986,Z4099⟩,⟨Z1039,Z2065,Z3506,Z1039⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1293 18),Z2374,Z3935⟩,⟨(R Z533 u15 15),Z1504,Z2761,Z4046⟩,⟨Z793,(R u34 Z1802 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4116 u107 107)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2134 34),Z3639,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z303,Z1370,(R (R Z2538 u81 81) u114 114),Z3953⟩,⟨Z606,Z1542,Z2872,Z4063⟩,⟨(R Z829 u112 112),(R (R Z1899 u103 103) u109 109),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z4135 u112 112)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3774,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1216,Z2265,Z3902⟩,⟨(R Z404 u104 104),Z1420,Z2655,Z4013⟩,⟨(R Z669 u109 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4084 u109 109)⟩,⟨(R (R Z964 u81 81) u84 84),(R u40 Z2016 40),Z3427,Z4161⟩⟩,⟨⟨(R u65 Z128 65),Z1256,Z2330,Z3922⟩,⟨Z455,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2710,Z4033⟩,⟨(R u111 (R u79 Z757 79) 111),Z1746,Z2992,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u86 Z1051 86),Z2077,Z3553,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R u40 Z2446 40),Z3939⟩,⟨(R u79 Z543 79),Z1513,(R Z2779 u22 22),Z4050⟩,⟨Z797,(R u98 Z1827 98),Z3111,(R Z4121 u107 107)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2151 98),Z3661,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3958⟩,⟨Z615,Z1617,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4067 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z3222,(R Z4139 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2224,Z3810,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u86 Z1223 86),(R (R Z2272 u107 107) u112 112),(R Z3906 u103 103)⟩,⟨(R u1 Z420 1),Z1439,Z2670,Z4020⟩,⟨(R Z694 u142 142),(R u98 (R u65 Z1694 65) 98),Z2965,Z4091⟩,⟨(R u18 Z972 18),(R u40 Z2021 40),Z3473,Z4165⟩⟩,⟨⟨Z172,Z1274,Z2337,Z3926⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1495 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4037⟩,⟨(R u111 (R u79 Z768 79) 111),Z1764,(R (R Z3013 u90 90) u114 114),(R Z4108 u103 103)⟩,⟨(R u86 Z1058 86),Z2089,Z3586,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1344,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3945⟩,⟨(R u79 Z555 79),(R u86 Z1528 86),Z2787,(R Z4054 u107 107)⟩,⟨(R u79 Z806 79),(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),(R Z4125 u109 109)⟩,⟨(R u86 Z1126 86),(R u98 Z2158 98),Z3725,(R u86 Z1126 86)⟩⟩,⟨⟨Z332,Z1398,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3983⟩,⟨Z626,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2911 u104 104) u128 128),Z4071⟩,⟨Z924,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),Z4145⟩,⟨Z1187,Z2229,Z3817,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2285,Z3912⟩,⟨(R u65 Z437 65),(R (R Z1446 u84 84) u90 90),Z2679,(R Z4024 u109 109)⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),Z2971,Z4095⟩,⟨(R u18 Z985 18),(R u40 Z2029 40),Z3493,(R u18 Z985 18)⟩⟩,⟨⟨Z194,(R (R Z1283 u81 81) u90 90),Z2343,(R Z3930 u109 109)⟩,⟨Z521,(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z4041 u112 112)⟩,⟨Z789,(R (R Z1793 u103 103) u107 107),Z3071,(R Z4112 u103 103)⟩,⟨Z1065,(R u34 Z2125 34),Z3632,Z1065⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2512,(R Z3949 u103 103)⟩,⟨Z572,(R u86 Z1535 86),(R u86 Z2794 86),Z4059⟩,⟨Z814,Z1866,Z3195,(R Z4130 u109 109)⟩,⟨Z1141,Z2172,Z3765,Z1141⟩⟩,⟨⟨(R Z349 u103 103),Z1403,Z2624,(R Z3993 u103 103)⟩,⟨Z638,Z1643,Z2932,Z4076⟩,⟨Z936,(R u98 Z1950 98),Z3321,Z4153⟩,⟨Z1192,Z2233,Z3849,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
