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
private def s1640159 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3547567) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1360113478899417126) (lf 12482887738) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 1663171) (lf 1908841)) (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 136352327729216) (lf 16174686353) (lf 16174686353)) (lf 7315497035) (lf 16980484331)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 827488) (lf 100617327796375) (lf 100617327796375)) (lf 16443416725) (lf 133605831098546)) (node (node (lf 100067236438150) (lf 138548666662936) (lf 100067236438150) (lf 100067236438150)) (node (lf 102816351084699) (lf 138554706460786) (lf 102816351084699) (lf 102816351084699)) (lf 1859683) (lf 139104597278908))) (node (node (node (lf 10134610055) (lf 3440943) (lf 10134610055) (lf 10134610055)) (node (lf 96768768688294) (lf 138550948364346) (lf 96768768688294) (lf 96768768688294)) (lf 1679561) (lf 136905372803273)) (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (node (lf 32439284424723) (lf 16912449603) (lf 32439284424723) (lf 32439284424723)) (lf 7584096335) (lf 16175169768)) (node (node (lf 1319063) (lf 3449251) (lf 1319063) (lf 1319063)) (node (lf 1515577) (lf 16241279072) (lf 1515577) (lf 1515577)) (lf 53332287348761) (lf 138555110105330)) (node (node (lf 1400875) (lf 12885426211) (lf 1400875) (lf 1400875)) (lf 102816283967642) (lf 133056343859394) (lf 1024097))) (node (node (node (lf 10403045515) (lf 3424567) (lf 10403045515) (lf 10403045515)) (node (lf 35737416622097) (lf 12885606464) (lf 35737416622097) (lf 35737416622097)) (lf 109964519030918) (lf 129758144512170)) (node (node (lf 100615582834823) (lf 3506535) (lf 100615582834823) (lf 100615582834823)) (node (lf 102266796662930) (lf 16643981390) (lf 102266796662930) (lf 102266796662930)) (lf 1728595) (lf 132506990739632)) (node (node (lf 12953329821) (lf 9664315408) (lf 12953329821) (lf 12953329821)) (node (lf 136901614297241) (lf 138553901154406) (lf 136901614297241) (lf 136901614297241)) (lf 1558296054712647706) (lf 136905641238713)) (node (node (lf 129205167022219) (lf 136351119769646) (lf 129205167022219) (lf 129205167022219)) (lf 139101174472891) (lf 1892455) (lf 991297))) (node (node (node (lf 25839664226311) (lf 3440955) (lf 25839664226311) (lf 25839664226311)) (node (lf 16174686383) (lf 126456722931776) (lf 16174686383) (lf 16174686383)) (lf 1663051) (lf 13429788193594314358860)) (node (node (lf 7969822190145161576596) (lf 3441003) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396146674501828646) (lf 16643981398) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 14832804051) (lf 134706483716275)) (node (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 1414163272303001642) (lf 133057014022256) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 139103053717661) (lf 136904768684216)) (node (node (lf 1548465) (lf 12214599734) (lf 1548465) (lf 1548465)) (lf 106115490054304) (lf 1612345298024710182) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 1360113478899417102) (lf 12483035194) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 1728707) (lf 108807751488355205353373736)) (node (node (lf 12013756563) (lf 3490135) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 138551351017536) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 139104396091597)) (node (node (lf 12550643867) (lf 3391859) (lf 12550643867) (lf 12550643867)) (node (lf 101167352135846) (lf 15435874400) (lf 101167352135846) (lf 101167352135846)) (lf 1540279456911474758) (lf 2007157)) (node (node (lf 126455515504774) (lf 10469621788) (lf 126455515504774) (lf 126455515504774)) (node (lf 103366643826858) (lf 138555109113976) (lf 103366643826858) (lf 103366643826858)) (lf 63229100089443) (lf 139104060407996))) (node (node (node (lf 11208351879) (lf 3457327) (lf 11208351879) (lf 11208351879)) (node (lf 96768768688270) (lf 12885450816) (lf 96768768688270) (lf 96768768688270)) (lf 116561924391106) (lf 1630362445917470762)) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (node (lf 63225878470707) (lf 737358) (lf 63225878470707) (lf 63225878470707)) (lf 6510206993) (lf 132506990739632)) (node (node (lf 1319055) (lf 3187075) (lf 1319055) (lf 1319055)) (node (lf 31339772813337) (lf 16643981408) (lf 31339772813337) (lf 31339772813337)) (lf 136903762026649) (lf 136355885498580)) (node (node (lf 58827831894059) (lf 105564793733166) (lf 58827831894059) (lf 58827831894059)) (lf 1548349) (lf 133056612294850) (lf 1024065))) (node (node (node (lf 13624270987) (lf 3473719) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 12885639232) (lf 62126769446959) (lf 62126769446959)) (lf 7047028807) (lf 129758144315562)) (node (node (lf 12282159251) (lf 3539303) (lf 12282159251) (lf 12282159251)) (node (lf 133053390700723) (lf 16912449614) (lf 133053390700723) (lf 133053390700723)) (lf 63228026216531) (lf 1666395641519816754)) (node (node (lf 10805780625) (lf 9664462864) (lf 10805780625) (lf 10805780625)) (node (lf 136902151184537) (lf 131957099724906) (lf 136902151184537) (lf 136902151184537)) (lf 1558296054712582170) (lf 136905574121688)) (node (node (lf 1450155) (lf 138550143057966) (lf 1450155) (lf 1450155)) (lf 16980091067) (lf 1612345848116297798) (lf 925793))) (node (node (node (lf 43433863553039) (lf 3473723) (lf 43433863553039) (lf 43433863553039)) (node (lf 132504104607919) (lf 128655746220096) (lf 132504104607919) (lf 132504104607919)) (lf 58829979639883) (lf 139104396091627)) (node (node (lf 7969822190145161576584) (lf 3457387) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396146674501828630) (lf 16912449622) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 16443449557) (lf 134156727894226)) (node (node (lf 1315106070263562274) (lf 10201333784) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 1414163272303001626) (lf 136355548954736) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 139103053652125) (lf 2072701)) (node (node (lf 1941681) (lf 131953610063926) (lf 1941681) (lf 1941681)) (lf 106115489988768) (lf 128108608643239) (lf 3350935)))) (node (node (node (node (lf 106662426919046) (lf 3326245) (lf 106662426919046) (lf 106662426919046)) (node (lf 1360113478899384334) (lf 131953878499386) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 1859779) (lf 136905372803303)) (node (node (lf 14161436819) (lf 3490139) (lf 14161436819) (lf 14161436819)) (node (lf 32439284441139) (lf 786499) (lf 32439284441139) (lf 32439284441139)) (lf 15906480331) (lf 16980517101)) (node (node (lf 12550627467) (lf 3424627) (lf 12550627467) (lf 12550627467)) (node (lf 101167352135830) (lf 15704342624) (lf 101167352135830) (lf 101167352135830)) (lf 1540279456911474710) (lf 139104933028083)) (node (node (lf 126456052375686) (lf 10469769244) (lf 126456052375686) (lf 126456052375686)) (lf 103366643826842) (lf 133606435250403) (lf 1024121))) (node (node (node (lf 11208417415) (lf 3522863) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 13087801408) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 1630361895557480490)) (node (node (lf 100615582834835) (lf 3424615) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816619585683) (lf 786510) (lf 102816619585683) (lf 102816619585683)) (lf 7583948817) (lf 16175169712)) (node (node (lf 87971266216078) (lf 3416479) (lf 87971266216078) (lf 87971266216078)) (node (lf 31339772715033) (lf 16912449632) (lf 31339772715033) (lf 31339772715033)) (lf 136903761928345) (lf 138554908754132)) (node (node (lf 12550791339) (lf 11677728814) (lf 12550791339) (lf 12550791339)) (lf 35738222026781) (lf 860261) (lf 991345))) (node (node (node (lf 1171471) (lf 3522871) (lf 1171471) (lf 1171471)) (node (lf 62125695688721) (lf 12885688384) (lf 62125695688721) (lf 62125695688721)) (lf 14564270279) (lf 129207784521898)) (node (node (lf 119307817394327) (lf 3309929) (lf 119307817394327) (lf 119307817394327)) (node (lf 133053122240658) (lf 786518) (lf 133053122240658) (lf 133053122240658)) (lf 116562394103954) (lf 1666395641519685682)) (node (node (lf 12953329817) (lf 131951059927056) (lf 12953329817) (lf 12953329817)) (node (lf 136351858475160) (lf 136355146301546) (lf 136351858475160) (lf 136351858475160)) (lf 1558295504352788506) (lf 136905574121656)) (node (node (lf 1548459) (lf 105565330604086) (lf 1548459) (lf 1548459)) (lf 16980123837) (lf 1612345848116297766) (lf 925761))) (node (node (node (lf 11745222791) (lf 3547567) (lf 11745222791) (lf 11745222791)) (node (lf 12953460881) (lf 131954281152576) (lf 12953460881) (lf 12953460881)) (lf 112163810721930) (lf 16175177963)) (node (node (lf 1269787) (lf 3539307) (lf 1269787) (lf 1269787)) (node (lf 1396146674501730326) (lf 786522) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14564368533) (lf 134156727894194)) (node (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (node (lf 1414163272302936090) (lf 138554572243056) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 121510263619740) (lf 139104597410012)) (node (node (lf 1941693) (lf 138550679928886) (lf 1941693) (lf 1941693)) (lf 106115221553312) (lf 127558852821190) (lf 3449251)))) (node (node (node (node (lf 11208302727) (lf 3408175) (lf 11208302727) (lf 11208302727)) (node (lf 1360112928808026126) (lf 136351925076026) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 11953940565911115726914) (lf 136904835915977)) (node (node (lf 116558702747794) (lf 3318163) (lf 116558702747794) (lf 116558702747794)) (node (lf 63225610018867) (lf 1597536) (lf 63225610018867) (lf 63225610018867)) (lf 15906611405) (lf 16175177933)) (node (node (lf 1319067) (lf 3506547) (lf 1319067) (lf 1319067)) (node (lf 101167352037526) (lf 16107044960) (lf 101167352037526) (lf 101167352037526)) (lf 1540278906820018198) (lf 139104933028053)) (node (node (lf 7046832169) (lf 131951865233436) (lf 7046832169) (lf 7046832169)) (lf 103366643761306) (lf 128658297348290) (lf 1024113))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 26941189333009) (lf 12885540928) (lf 26941189333009) (lf 26941189333009)) (lf 56630687883271) (lf 129758144512202)) (node (node (lf 12282175639) (lf 3457383) (lf 12282175639) (lf 12282175639)) (node (lf 133603213631667) (lf 16107044942) (lf 133603213631667) (lf 133603213631667)) (lf 7584096273) (lf 16175136944)) (node (node (lf 10805813401) (lf 105562780467216) (lf 10805813401) (lf 10805813401)) (node (lf 136902151184567) (lf 16912449637) (lf 136902151184567) (lf 136902151184567)) (lf 1558296054712647754) (lf 2039929)) (node (node (lf 15772115115) (lf 131953073193006) (lf 15772115115) (lf 15772115115)) (lf 12953559227) (lf 893029) (lf 991329))) (node (node (node (lf 25839664226315) (lf 3391803) (lf 25839664226315) (lf 25839664226315)) (node (lf 12953460911) (lf 12885729344) (lf 12953460911) (lf 12953460911)) (lf 15638012041) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 3391851) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 133053390676114) (lf 16107044950) (lf 133053390676114) (lf 133053390676114)) (lf 7852433491) (lf 1666395090623021106)) (node (node (lf 12953329809) (lf 138548129792016) (lf 12953329809) (lf 12953329809)) (node (lf 1531963) (lf 138554169589866) (lf 1531963) (lf 1531963)) (lf 1810525) (lf 136905573990584)) (node (node (lf 1941675) (lf 12214452278) (lf 1941675) (lf 1941675)) (lf 106115490054320) (lf 1612345848116068390) (lf 794689))) (node (node (node (lf 12013707411) (lf 3293509) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 133053792796736) (lf 16174817457) (lf 16174817457)) (lf 1679437) (lf 139104127639757)) (node (node (lf 32437539397643) (lf 3342701) (lf 32437539397643) (lf 32437539397643)) (node (lf 1396146124410372118) (lf 16107044954) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 16443482325) (lf 134156727763122)) (node (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 1414162721943142426) (lf 136355683172466) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 794713) (lf 139104597409980)) (node (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (lf 1630403) (lf 127558852821158) (lf 3482023)))))
set_option maxRecDepth 65536 in
private def p1640159 : Prog := (q (q (q (q (q (q (q (q (w 0x256129809504d9 0xac616581290561 0x8b4172c2490411 0xb9e0b2817c845b) (w 0x202117c1ff045d 0x1ac04142e980be 0x1d403b81de8107 0xbb60cd81a885d7)) (q (w 0x8420dfc1c5037d 0x93410b41fd83fa 0x9fc0fb828285df 0x7ae0f582cc85e3) (w 0xbce15e81f70525 0xbd607c807901f9 0x8820ffc1ff0415 0x804106420b8492))) (q (q (w 0x16c0fd82048403 0x8160e281d683f7 0xb2a106c2ef041d 0xac20f2c1e903ca) (w 0x7bc15041ed83da 0x7c41654221852a 0x8420f8c22103ee 0x27c07d421185ca)) (q (w 0x7bc16d422181ea 0x3120f6c1ed058e 0x2e2016c02d015a 0x7e2056c0870422) (w 0x16c00082030496 0x16e12682428003 0x5e4121824d0455 0x93410341f9836e)))) (q (q (q (w 0x1ac1384203842e 0x17c0bc4211850e 0x2ac0748282842f 0x4bc15740e98146) (w 0x90e0cd8190825f 0x22a11dc2410475 0x8da120c07500f2 0x92e1078237849a)) (q (w 0x8e612282490471 0x209fc13f03c5 0x3e2052c0a50152 0x3bc07340a981aa) (w 0x7a40fb82a2848b 0x9360c281ae8493 0x88a138c00f02fd 0x87410a42238452))) (q (q (w 0x87606480fc842b 0x30c062800d00c5 0x5fc0078110850f 0x6140e942a182fa) (w 0x7760e281dc83a7 0x892083c21f020d 0x6140d4421f8452 0x31400680c2844b)) (q (w 0x5a60828168801b 0x4d200fc01f004d 0x3fc08840278206 0x406080811c81ff) (w 0x662088c16d0305 0x89c083411d82de 0x4d60828166820f 0x9a0b3c1050009))))) (q (q (q (q (w 0x49c0d64027804a 0x53c10f823082db 0x5ce08d810d02e6 0x6b2046c08d0439) (w 0xac0a24183833a 0x6660058004828b 0x3ea083c1070469 0x42a10ec09f01de)) (q (w 0x8fa0acc15902b6 0x4340a1415b83f6 0x7ee06780f68287 0x5fc0be800f00c1) (w 0x1860c4810a801f 0x4560be81150541 0x5f60a6814b0215 0x2d20bfc0d301f9))) (q (q (w 0x2d607180e70046 0x77a0a1c1330285 0x9c0de4227834a 0x3bc07b40278376) (w 0x8d60c280628453 0x6b211fc1a103bd 0x5120cec19d0142 0x34400741458292)) (q (w 0x33c07c400f83b2 0xa8609c81dc8293 0x27c0d6807d01f5 0xabe02880fa8547) (w 0x6b2007c185001d 0x9ac158c1a5013e 0x9cc0f9826f03ee 0x77a137c26d03d2)))) (q (q (q (w 0x4ec0e6427380f6 0x31c01980b68277 0x1040a840338186 0x9ec094827882a3) (w 0x6440928100839b 0x15c07e4101832a 0x39c01180e284f7 0xb6e04d81ac8597)) (q (w 0xb96129812d0559 0x372096c12d04a5 0x1ac16242f78406 0x80c06c42f98506) (w 0x77c093815c85f7 0x2ac0da412783c2 0x6d605580b882bb 0x6a217dc2fb010d))) (q (q (w 0x3cc0ef42fd8312 0x644092819485ff 0x656094828e824b 0x4a414e4301852a) (w 0xc06180829c8607 0x6620e6c1cd04ed 0xb2c04580890022 0x4ac147401181ce)) (q (w 0x1dc0d64199852a 0x6660cc824e84ef 0x4ac12742cb80a6 0x4fc0e54305851e) (w 0x72e0d08190827f 0x4ba09fc13f0391 0x4a4131412f8256 0xaac09482be8393)))))) (q (q (q (q (q (w 0x22400e806484c7 0x65414e401d8116 0x226094825480cb 0x77a045c1d10361) (w 0x4b41634195838a 0x224128412d855a 0x4b60968089825e 0x54a097c1850355)) (q (w 0x1ac0c541538236 0xb340f782e28357 0x7ac14a41b183ca 0x1f40d641e58492) (w 0x5ae082816a83d7 0xb9c0b2827101fd 0x5960b1817481ff 0x95a124c0d501ed))) (q (q (w 0x18a128c2b30256 0x6b2001c0b70006 0x4fc1134063834a 0x2bc07140b7834a) (w 0x4fe09f81de84ab 0x260058009018d 0x2ea005c07b027d 0x8b404242718156)) (q (w 0x6ac11c81b28557 0x3da11cc0ab02c6 0x75215fc0f5013e 0x46c15e42e3838a) (w 0x92c05c411b855a 0x2ac0b1805f0356 0x48409b81068357 0x6cc08980670222)))) (q (q (q (w 0x5d40bc818d036e 0x58c03581ab0102 0x84c11d822f03fe 0x2ac05c820f00b6) (w 0x22c0ef406780be 0x69407a809f057e 0x41e02b80fa8117 0x572088c06f0395)) (q (w 0x6140ea41138266 0xa440fb82b48243 0x5760e281e0826f 0x5d615d81e90569) (w 0xae20bcc19b0359 0x8fa0d5c2b503de 0x7cc15b41cb81ea 0x4dc0ba81ab0116))) (q (q (w 0x940584137856a 0x1cc03d819282eb 0x6bc0d380608357 0x56c08e4061835a) (w 0x90c0398062823b 0x61c0a681d882b7 0x8dc0c6418781a2 0x1ac17b8082831b)) (q (w 0x1de03b80e68107 0x43410b41a780fa 0x1f403c812e83c3 0x8a4039824480fb) (w 0x84e02a81e4825f 0x18a0f3c1e7058d 0x3cc03b40a18142 0x1cc0e3806080ef))))) (q (q (q (q (w 0x18607980e7044e 0x182073c1f70609 0xa540fa82c7054e 0x84c023805301ce) (w 0x1dc09f40e783e2 0x1de07980e5015e 0x43402f82ab02ed 0xbb411281810586)) (q (w 0x10404182c50336 0x6c04880ed057a 0x9e412982c704ca 0x7dc0fa804f055a) (w 0x4dc13781e505e2 0x6640f8805301ce 0x80c06d408380a6 0x24400d80db810a))) (q (q (w 0xd411a81d881cb 0x34406280c3001a 0x10402e80e4806b 0xab417980c704a6) (w 0x994024805301da 0xb1c01a80a3009e 0xbc40fb81f501a2 0x20c073826f03e2)) (q (w 0x3fc09d40358596 0x61409081d9029a 0xdc09e801e809f 0x3406380070076) (w 0x7a413e40078062 0x42c0c481d8801b 0x30401d401f82fa 0x42c0c38117050e)))) (q (q (q (w 0x5f40ec81d7038e 0x7a4144403181a2 0xee10882d4806f 0x3e0c28115001d) (w 0x402029c1a10329 0x114070800702ce 0xbc062802d0086 0x1160c682068087)) (q (w 0x7c0eb81410071 0x18a00fc0d102fa 0x1d40c8403980f2 0x6ec0ba81bc80eb) (w 0x52c0bd80268107 0xb1a060c1d703aa 0x24412980930142 0x24e0fb826d0123))) (q (q (w 0x7140f081610105 0x58c02280808143 0x78a022c11b00d6 0xb12061c18f0246) (w 0x5a402f804502b6 0x386164826d0586 0x61400782ed02d5 0x94a070c2a701c2)) (q (w 0x1ac00d82c5033a 0x8cc1008081010a 0x35c156805f0142 0x68c112408584f2) (w 0x21416181d302fa 0x7d416380e1038a 0x9e415a826d054e 0x21604981f703e2))))))) (q (q (q (q (q (q (w 0x5ac022800f0585 0xb2413682a7058a 0x1d603a80c2808b 0x1160d1804502d2) (w 0x77411a8159000d 0x894022800785c6 0x7c02e81090346 0x7d406882c7018e)) (q (w 0x24c042802f03e2 0x7940fb82a7006a 0x14e0798052808b 0x6dc034803d01d1) (w 0x87c02d808102aa 0x8cc118822b0402 0x17c099816303c2 0x9c0d282a080b7))) (q (q (w 0x16c16481c50376 0xaf415a82c3026a 0x69417f405b858a 0x3c0b58081838a) (w 0xa9c162811b00b6 0x90a02dc2ad04da 0x8940b4406f80de 0x16c0cd806f00a6)) (q (w 0x7940fa8091058e 0x9e4022828304da 0x7e2029c1f103ee 0xb1a02dc10d02c6) (w 0x16c161800f03ea 0xab415382c502d6 0x4cc063805d0146 0x34406280af0592)))) (q (q (q (w 0xad415e8283005e 0x4c0d3819280df 0x134004800500e2 0x344016806f0086) (w 0x7c40178283054e 0xd40fb804500a6 0x4cc055805a800b 0x7c40e280828013)) (q (w 0x9fc0f28009053e 0x50a004c27500be 0x784118822302be 0x20414f401382c6) (w 0x7c40f9829d0026 0xa6409a800903ca 0xa3c1488275052a 0x89a004c29b0526))) (q (q (w 0x3c0b581c500fa 0x7940f881f3053a 0xc0a009c28d052a 0x4c004402d801e) (w 0x93a004c00504d6 0x4a414e812b033a 0x8941814013851e 0xa5400980088087)) (q (w 0x17402d4009800a 0x31406381330146 0xa7c01782910526 0x240f880d10532) (w 0x9a009c005051e 0x4c10281c50296 0x240f880d103ca 0x4e09a80050536))))) (q (q (q (q (w 0x5a2013c19b00e9 0x7c0848027000e 0x66c068802f018e 0xa740f2828d0026) (w 0x7c4002829503e6 0xc02003c0350012 0x141468007001e 0x6e4016400f82d6)) (q (w 0xbc06280c70182 0xa5414780d1051a 0x140038009001e 0xc40cf8042801f) (w 0xbc063828f051a 0x344027401381a2 0xa5401a801300ca 0x140078009000e))) (q (q (w 0x17c0b2400583e2 0x2607a80b6800f 0xb52007c0730169 0x4e16b82d30116) (w 0x7e00280550441 0x3d407d809d0111 0x7e0028055003e 0x3da013c2a30009)) (q (w 0x9a016c09f03d6 0xb72013c00500aa 0x9c017c1f303d2 0x1ac169401f803e) (w 0x3d407d4027850a 0xd60bf81b08063 0xb92021c221013e 0x1540188045813a)))) (q (q (q (w 0x11401a4031858e 0x15402182c70062 0xbea002c01f000a 0x27c0c1401f80d6) (w 0xd604e81068063 0x11c097404381ea 0x27404f8088809f 0xa2403582d680a7)) (q (w 0xa1c001803280b7 0x2604580088007 0x292019c16f0239 0x3bc01a406580b2) (w 0x95403980fa80df 0x3c407d800b01e2 0x605380008017 0x5b2038c1290505))) (q (q (w 0xaf203ac1230356 0x7dc14e408184c6 0x7bc162408583e6 0x35c137806b0076) (w 0xab40f482b28113 0xa0403882848123 0xbc0f382cc80e3 0xb6404582e0805f)) (q (w 0x2d2049c1f303d2 0x932050c06d01e2 0xb7a052c22500f6 0xa049c1ef0126) (w 0x8940d481d10132 0x3340194003835a 0x212019c2590196 0x77c0ca82950006)))))) (q (q (q (q (q (w 0x442001c1f103ca 0x29e0ca822502d2 0x91c10f8153051d 0x38c01e80a30366) (w 0x58c149807300c2 0xa340d682250532 0x77c0e18195053e 0x29c14d81e302ae)) (q (w 0x79414a80850006 0xcc11c400383e2 0x1414d827f00ce 0x26403a80b504de) (w 0xa64085811f00e6 0x9d40d6822505fa 0xa7c0e181c70006 0x73c0ca81df03c6))) (q (q (w 0xa340f281db03e2 0x7cc1458269052e 0x21401c8295010a 0x77a001c1e5052a) (w 0x7d416381e50072 0xab2019c00303ee 0xaf415a813302e6 0x78c162815702c6)) (q (w 0xb240398079024a 0x71c0e2810b02d2 0xbf416181810066 0x7c40d682250352) (w 0x7d416382a703ca 0xb1a001c00303ee 0xc14a81f5034a 0x694042403383ca)))) (q (q (q (w 0xe0f280030066 0x1b407780970021 0xce02380f88023 0xe603d81950169) (w 0x914001403d80e6 0x3bc019812e80c3 0xcc06781b08067 0x1dc023800a8067)) (q (w 0x33c02781488017 0x2e07780330016 0x3f407b804b0481 0x7b4019c0cf012e) (w 0x13e03181b08097 0xce04b80330096 0x36a025c09d04f5 0x994063804100ba))) (q (q (w 0x25402880490036 0xab402582f504a6 0xb1c14180cf057a 0x2e005803304de) (w 0x3ac0fd8045058d 0x31402482f48067 0x33c019800b0146 0x7ea005c0cf005a)) (q (w 0xb601780f500a6 0xb415f804b04a1 0x2e067800b03d2 0x7b4005809f009d) (w 0x7bc141400b8016 0x9ca016c03b0112 0x24c0014033838a 0x1160e281ba8077))))) (q (q (q (q (w 0x99201ec0790079 0x4a024c2670392 0x4e00181ef03d2 0xb22025c02b026d) (w 0x22c12e403b8076 0x9840f781f304be 0x15406a404f83d2 0x41408180450016)) (q (w 0x3c407b80fb0022 0x4600580a1012e 0x4b2027c04f04b5 0x26004805380de) (w 0xbac03981c50491 0x2a202ec0f10016 0x3c400580fb007a 0x460088004807b))) (q (q (w 0x17401e80470489 0xbe2004c0090022 0xb4045802703e6 0x7cc009401184de) (w 0x7a402d4013858a 0x1fc00180110506 0xa008c01300d6 0xe407d4027843a)) (q (w 0x9c01781ed01e2 0x1a4001800b0022 0xb60298002804f 0xe616181e905a1) (w 0x22c15481e90549 0x7a4160403d8006 0x7a41294053859e 0x11c030405b84ae)))) (q (q (q (w 0x46013801100d2 0xa013c0ef0005 0x8b40034047809e 0x3413c404f85d2) (w 0xa006c0030016 0x186017805d813e 0xcc001800b001d 0x2c0f680330166)) (q (w 0x3e030805d0006 0x12c05d403380c6 0x5840c5823d042a 0xb40588025008a) (w 0x3240518195032e 0x11c00581cd0026 0x9600181ed01a6 0xcc01280090165))) (q (q (w 0xc07b80110016 0x6c0484025801e 0x3ec02b805b0037 0xb60128003001e) (w 0x2b402f80a50071 0xbc0d8800d005a 0x4400180f70192 0x3e012800f0146)) (q (w 0xba012c0370505 0xa016c00301ea 0x154023403381ea 0x2fc00a804d0096) (w 0x6c200ac003003e 0x83400a403780fa 0x94010802301b2 0x28c001800b0162)))))))) (q (q (q (q (q (w 0x17c013800d01d6 0xcc00680370072 0x440078013005a 0x99401f8064801f) (w 0x51c0a280cd021e 0x7f410580dd017a 0x21c103820905de 0x6c015805f003e)) (q (w 0x440e08131026e 0x340298013001e 0xf40128171026a 0xc02b805b00a2) (w 0x11c01380eb0362 0x2ac00d801e802b 0x15c02d80150076 0x17c07580130006))) (q (q (w 0x560138025001a 0x7f4174808d0369 0x36410d821903fe 0x6e02f80030156) (w 0x2c04181d1035d 0x4d40d880fd0006 0x5400d803b02e2 0xc0758027004a)) (q (w 0x1403c8011001a 0xdc01c400580fe 0x3c0de4005800a 0xa402c8000802b) (w 0x2f405c8019002e 0x8cc1008215010e 0xec0278007011e 0x3240e88047002a)))) (q (q (q (w 0x3dc02d803d00aa 0x17c04f803501f6 0x6040c281350072 0x14c0d880130022) (w 0x60028003001a 0x4001809f035d 0xa000c0030562 0x1040404005813a)) (q (w 0x4002812c800f 0x360048002800b 0x83c177800701bd 0x1e01580ab04e2) (w 0x6fc0ae8139024d 0x124003803b038a 0x1c409b800300a2 0x3240698047001a))) (q (q (w 0xc00280fb01ee 0x734000800f0022 0x3d400080030016 0xbc00081ed0006) (w 0xc400140018002 0x1cc0c940058002 0x53c0248119055e 0x44c123821f02a2)) (q (w 0xec0ab80810266 0x6840e181c503c6 0x40e680f50396 0x24038800b026e) (w 0x160028003005e 0x7b40d8809f02f1 0x60018001000a 0x413782db03d9))))) (q (q (w 0x160f681a50006 0x10c002808b0259 0x1e0d880058006 0xba004c00500c1) (w 0x9340034005800a 0x2c0048005003a 0x1e001800104de 0xc002809b04ed)) (w 0x3800104de 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640159 : (runProg 5 (evenMask 217) (s1640159,get4 s1640159 0) p1640159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1640159 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3339,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z4053 u103 103),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,(R u98 (R u65 Z1692 65) 98),Z2647⟩,⟨⟨(R u65 Z446 65),Z3719,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1224 86),Z4077,(R u86 Z1224 86),(R u86 Z1224 86)⟩,(R u34 Z1911 34),(R u86 Z2788 86)⟩,⟨⟨Z628,Z3830,Z628,Z628⟩,⟨Z1381,(R Z4133 u112 112),Z1381,Z1381⟩,(R u98 Z2163 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z3939,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,Z2488,(R (R Z3226 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1177 u95 95) u119 119),Z4064,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 Z1735 98),Z2690⟩,⟨⟨Z515,Z3763,Z515,Z515⟩,⟨Z1247,Z4101,Z1247,Z1247⟩,(R u40 Z2019 40),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u111 (R u79 Z757 79) 111),Z3861,(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1394,(R Z4138 u112 112),Z1394,Z1394⟩,Z2230,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z1023,Z3987,Z1023,Z1023⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u114 114),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3575,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,(R Z4068 u107 107),Z1190,Z1190⟩,(R (R Z1794 u103 103) u107 107),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z546,Z3791,Z546,Z546⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4112 u103 103),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2064,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u79 Z806 79),(R Z3906 u103 103),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1430,Z4157,Z1430,Z1430⟩,(R (R Z2299 u47 47) u61 61),Z3112⟩,⟨⟨Z1069,Z4032,Z1069,Z1069⟩,Z1530,Z2594,(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨Z306,Z3593,Z306,Z306⟩,⟨(R u86 Z1212 86),Z4073,(R u86 Z1212 86),(R u86 Z1212 86)⟩,Z1852,(R Z2779 u22 22)⟩,⟨⟨Z614,Z3805,Z614,Z614⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z4122 u107 107),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,(R u98 Z2148 98),Z2947⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3925,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z4162,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2374,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u86 (R u82 Z1113 82) 86),(R Z4041 u112 112),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,(R (R Z1655 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z4056 u112 112),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,(R u98 (R u65 Z1694 65) 98),Z2673⟩,⟨⟨(R u65 Z449 65),Z3722,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1235,Z4078,Z1235,Z1235⟩,(R u98 Z1936 98),Z2793⟩,⟨⟨(R u79 Z647 79),Z3835,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4135 u112 112),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R Z2191 u47 47) u59 59),Z2965⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z3949 u103 103),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4167,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2499,(R (R Z3227 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1179 u95 95) u119 119),Z4065,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z522,Z3786,Z522,Z522⟩,⟨Z1248,(R (R Z4104 u103 103) u109 109),Z1248,Z1248⟩,(R u40 Z2020 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u111 (R u79 Z759 79) 111),Z3866,(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1397,(R Z4139 u112 112),Z1397,Z1397⟩,Z2265,(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z1038,Z4019,Z1038,Z1038⟩,Z1500,(R (R Z2539 u81 81) u114 114),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3577,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R Z4069 u109 109),Z1191,Z1191⟩,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u79 Z550 79),Z3792,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4113 u103 103),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2076,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u79 Z808 79),(R Z3909 u112 112),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1439,Z4158,Z1439,Z1439⟩,(R (R Z2300 u47 47) u61 61),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u86 (R u82 Z1103 82) 86),Z4033,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,(R u86 Z1535 86),(R (R Z2615 u55 55) u59 59),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨Z310,Z3594,Z310,Z310⟩,⟨Z1217,Z4074,Z1217,Z1217⟩,Z1866,Z2781⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z4123 u107 107),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u98 Z2157 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z3931 u112 112),(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1470 u31 31) u61 61),Z4163,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2375,Z3177⟩,⟨⟨(R u86 (R u82 Z1115 82) 86),Z4046,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,(R (R Z1656 u95 95) u128 128),Z2624,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3496,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1154 u31 31) u55 55),Z4061,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R u98 (R u65 Z1695 65) 98),Z2678⟩,⟨⟨(R u65 Z452 65),Z3739,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1236,(R Z4085 u112 112),Z1236,Z1236⟩,(R u98 Z1937 98),(R u86 Z2794 86)⟩,⟨⟨(R u79 Z658 79),Z3837,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z4136 u112 112),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R (R Z2193 u47 47) u59 59),Z2992⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z3952 u112 112),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R (R Z1496 u95 95) u125 125),Z2525,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1182,Z4066,Z1182,Z1182⟩,Z1763,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z541,Z3787,Z541,Z541⟩,⟨Z1273,(R (R Z4105 u103 103) u112 112),Z1273,Z1273⟩,(R u40 Z2021 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R (R u79 Z771 79) u95 95),Z3875,(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨Z1402,(R Z4140 u112 112),Z1402,Z1402⟩,Z2269,(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R u86 Z1051 86),(R Z4025 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z1503,(R u34 (R u18 Z2557 18) 34),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨Z300,Z3579,Z300,Z300⟩,⟨Z1192,(R Z4070 u112 112),Z1192,Z1192⟩,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z598,Z3799,Z598,Z598⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z4115 u107 107) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R (R Z2112 u107 107) u109 109),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z809 79),Z3914,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R (R Z1444 u84 84) u90 90),Z4160,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R (R Z2302 u47 47) u61 61),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z4035,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,(R u86 Z1541 86),(R (R Z2616 u55 55) u59 59),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z3620,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u86 Z1222 86),Z4075,(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R (R Z1900 u103 103) u109 109),(R u86 Z2783 86)⟩,⟨⟨Z618,Z3809,Z618,Z618⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z4124 u109 109) u112 112),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R u98 Z2158 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z917,Z3936,Z917,Z917⟩,⟨(R (R Z1471 u31 31) u61 61),Z4164,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R (R Z2377 u109 109) u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u86 (R u82 Z1120 82) 86),Z4049,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,(R (R Z1657 u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3538,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1155 u31 31) u55 55),Z4063,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,(R u34 (R Z1729 u2 2) 34),Z2681⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z3756,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1239,(R Z4086 u112 112),Z1239,Z1239⟩,(R u98 Z1948 98),(R u86 Z2795 86)⟩,⟨⟨(R u111 (R u79 Z754 79) 111),Z3840,(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4137 u112 112),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R (R Z2196 u47 47) u59 59),Z3003⟩,⟨⟨(R u18 Z983 18),Z3957,(R u18 Z983 18),(R u18 Z983 18)⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u114 114),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,(R Z4067 u103 103),Z1188,Z1188⟩,Z1766,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u79 Z544 79),Z3789,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1274,(R Z4110 u103 103),Z1274,Z1274⟩,(R u40 Z2031 40),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u79 Z804 79),Z3903,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1427,Z4151,Z1427,Z1427⟩,(R (R Z2297 u47 47) u61 61),Z3071⟩,⟨⟨(R u86 Z1058 86),Z4030,(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u86 Z1528 86),(R u34 (R u18 Z2560 18) 34),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨Z303,Z3591,Z303,Z303⟩,⟨(R u86 Z1210 86),Z4071,(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R u98 Z1841 98),Z2753⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4120 u107 107),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u34 Z2125 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z811 79),Z3917,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1447,Z4161,Z1447,Z1447⟩,Z2329,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R Z4038 u103 103),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,(R (R Z1654 u95 95) u128 128),(R (R Z2619 u55 55) u59 59),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z3639,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u86 Z1223 86),Z4076,(R u86 Z1223 86),(R u86 Z1223 86)⟩,Z1905,Z2787⟩,⟨⟨Z626,Z3817,Z626,Z626⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z4129 u109 109),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R u98 Z2160 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z935,Z3938,Z935,Z935⟩,⟨(R (R Z1473 u31 31) u61 61),Z4165,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u64 (R u40 Z2452 40) 64),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z1129,Z4050,Z1129,Z1129⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2642 u119 119) u123 123),Z3335⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640159 ok1640159)
