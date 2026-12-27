import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1441187618913386528) (lf 131953073193006) (lf 141838208024582)) (node (lf 86321931657363) (lf 139103053652125) (lf 86321931657363) (lf 86321931657363)) (node (lf 1368103) (lf 2039929) (lf 1368103) (lf 1368103)) (node (lf 133603213598867) (lf 3293509) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 40133852274697) (lf 598025) (lf 136352327729216) (lf 40133852274697)) (node (lf 119307280507029) (lf 1908841) (lf 119307280507029) (lf 119307280507029)) (node (lf 1908913) (lf 3162371) (lf 1908913) (lf 1908913)) (node (lf 1515577) (lf 3490145) (lf 1515577) (lf 1515577))) (node (node (lf 112160656171146) (lf 1522279351851835410) (lf 112160656171146) (lf 112160656171146)) (node (lf 102264984453258) (lf 925799) (lf 102264984453258) (lf 102264984453258)) (node (lf 3288719399) (lf 3359007) (lf 3288719399) (lf 3288719399)) (node (lf 16711622809) (lf 3219847) (lf 16711622809) (lf 16711622809))) (node (node (lf 3288473615) (lf 729173) (lf 3288473615) (lf 3288473615)) (node (lf 4362346521) (lf 1666395090623021106) (lf 4362346521) (lf 4362346521)) (node (lf 62126769446929) (lf 3506487) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723839311925) (lf 100065759117336) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1006706695) (lf 106115490054304) (lf 126456051843126) (lf 1006706695)) (node (lf 1677910035) (lf 23757373539) (lf 1677910035) (lf 1677910035)) (node (lf 15503581351) (lf 136905574121656) (lf 15503581351) (lf 15503581351)) (node (lf 3557187605) (lf 3277139) (lf 3557187605) (lf 3557187605))) (node (node (lf 1812062219) (lf 761933) (lf 1982578) (lf 1812062219)) (node (lf 7969822186296669536392) (lf 16712081641) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1342097980676988938) (lf 3326211) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 66524279136281) (lf 3309933) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 3154255887) (lf 7852499029) (lf 3154255887) (lf 3154255887)) (node (lf 121506840682651) (lf 7584194609) (lf 121506840682651) (lf 121506840682651)) (node (lf 11142049619144025096206) (lf 3522847) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1414163272302936090) (lf 3539325) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 5570224147) (lf 8120901657) (lf 5570224147) (lf 5570224147)) (node (lf 532513) (lf 133605831098546) (lf 532513) (lf 532513)) (node (lf 132504104607919) (lf 3506491) (lf 132504104607919) (lf 132504104607919)) (node (lf 68723570810909) (lf 136349643374616) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 4764852231) (lf 1679561) (lf 1523770) (lf 4764852231)) (node (lf 188435) (lf 7047274595) (lf 188435) (lf 188435)) (node (lf 127005875364007) (lf 68727329235005) (lf 127005875364007) (lf 127005875364007)) (node (lf 1396146674501730326) (lf 3490135) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10403045515) (lf 1663119) (lf 136354877866086) (lf 10403045515)) (node (lf 1946378251) (lf 15839543466) (lf 1946378251) (lf 1946378251)) (node (lf 12550758539) (lf 3547567) (lf 12550758539) (lf 12550758539)) (node (lf 106115288719513) (lf 3309941) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 96216999387275) (lf 14564368533) (lf 96216999387275) (lf 96216999387275)) (node (lf 8117414155484147122316) (lf 16175169768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96768768688270) (lf 3309861) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643826858) (lf 100065222246416) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10403094675) (lf 119311240331416) (lf 10403094675) (lf 10403094675)) (node (lf 4362346521) (lf 68727597867061) (lf 4362346521) (lf 4362346521)) (node (lf 16174686353) (lf 3440961) (lf 16174686353) (lf 16174686353)) (node (lf 139100906021021) (lf 1277980) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 11208351879) (lf 1468229558448218118) (lf 1572928) (lf 11208351879)) (node (lf 100615582834823) (lf 127558852821158) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515687) (lf 1711436585126035516) (lf 1515687) (lf 1515687)) (node (lf 101167352135846) (lf 3318163) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7453250302387237781643) (lf 925713) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10404224881745549475850) (lf 1639371844329504812) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 7315267629) (lf 3490073) (lf 7315267629) (lf 7315267629)) (node (lf 136901614297241) (lf 3424633) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11745239183) (lf 188022394601494) (lf 11745239183) (lf 11745239183)) (node (lf 1318945) (lf 1990771) (lf 1318945) (lf 1318945)) (node (lf 35737416622125) (lf 3162419) (lf 35737416622125) (lf 35737416622125)) (node (lf 1548349) (lf 131951059927056) (lf 1548349) (lf 1548349))) (node (node (lf 12013756563) (lf 8389369933) (lf 12013756563) (lf 12013756563)) (node (lf 106113677861009) (lf 139104933028053) (lf 106113677861009) (lf 106113677861009)) (node (lf 11289920813158069854226) (lf 3178821) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138551351550108) (lf 100067235512366) (lf 138551351550108) (lf 138551351550108))))) (node (node (node (node (lf 1138823) (lf 1441187618644951072) (lf 138550143057966) (lf 1138823)) (node (lf 117108525703317) (lf 138553297895580) (lf 117108525703317) (lf 117108525703317)) (node (lf 56628540203047) (lf 1693419988130267224) (lf 56628540203047) (lf 56628540203047)) (node (lf 133053122240658) (lf 3342661) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 84122371432583) (lf 14564270279) (lf 138551351017536) (lf 84122371432583)) (node (lf 119307817394327) (lf 136905372803303) (lf 119307817394327) (lf 119307817394327)) (node (lf 1908921) (lf 3227907) (lf 1908921) (lf 1908921)) (node (lf 35737953558581) (lf 3514795) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1171471) (lf 6241820755) (lf 1171471) (lf 1171471)) (node (lf 1286173) (lf 925743) (lf 1286173) (lf 1286173)) (node (lf 3288719375) (lf 3408159) (lf 3288719375) (lf 3288719375)) (node (lf 1531963) (lf 3391869) (lf 1531963) (lf 1531963))) (node (node (lf 720655664502898824) (lf 729161) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 270361) (lf 134706483716275) (lf 270361) (lf 270361)) (node (lf 12953460911) (lf 3522871) (lf 12953460911) (lf 12953460911)) (node (lf 35738221912093) (lf 105563317338136) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 2617319431) (lf 106115489988768) (lf 131953610063926) (lf 2617319431)) (node (lf 3691192343) (lf 16309346531) (lf 3691192343) (lf 3691192343)) (node (lf 12282290311) (lf 136905573990584) (lf 12282290311) (lf 12282290311)) (node (lf 4094074901) (lf 3342675) (lf 4094074901) (lf 4094074901))) (node (node (lf 2885902347) (lf 893005) (lf 2031736) (lf 2885902347)) (node (lf 7969822190145161576584) (lf 16712016073) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816082649227) (lf 3350935) (lf 102816082649227) (lf 102816082649227)) (node (lf 66524816023605) (lf 3285391) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 3154239499) (lf 6241820693) (lf 3154239499) (lf 3154239499)) (node (lf 121508719763613) (lf 925801) (lf 121508719763613) (lf 121508719763613)) (node (lf 97318524510351) (lf 3178789) (lf 97318524510351) (lf 97318524510351)) (node (lf 103916399648939) (lf 3383707) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3422773267) (lf 8120901657) (lf 3422773267) (lf 3422773267)) (node (lf 2214830097) (lf 2007157) (lf 2214830097) (lf 2214830097)) (node (lf 132503030849681) (lf 3350935) (lf 132503030849681) (lf 132503030849681)) (node (lf 68723570745373) (lf 95667980976156) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 4764917767) (lf 1745101) (lf 126456320278586) (lf 4764917767)) (node (lf 188423) (lf 7047274567) (lf 188423) (lf 188423)) (node (lf 127005338427527) (lf 1711436585663037532) (lf 127005338427527) (lf 127005338427527)) (node (lf 1396146124410372118) (lf 3539287) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 11476787339) (lf 1630351) (lf 138553901154406) (lf 11476787339)) (node (lf 3959660571) (lf 15839346858) (lf 3959660571) (lf 3959660571)) (node (lf 102266259726474) (lf 3244303) (lf 102266259726474) (lf 102266259726474)) (node (lf 136902151184567) (lf 3342709) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 9731956875) (lf 16443482325) (lf 9731956875) (lf 9731956875)) (node (lf 157232310468630) (lf 132506990739632) (lf 157232310468630) (lf 157232310468630)) (node (lf 96768768655502) (lf 3326245) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643826842) (lf 105562780467216) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12013707411) (lf 1810525) (lf 12013707411) (lf 12013707411)) (node (lf 88521223381137) (lf 13724918087124272185396) (lf 88521223381137) (lf 88521223381137)) (node (lf 132504104607889) (lf 3506497) (lf 132504104607889) (lf 132504104607889)) (node (lf 139101174472861) (lf 131951865233436) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 11208417415) (lf 15503777927) (lf 126456722931776) (lf 11208417415)) (node (lf 83573018345606) (lf 1044962122311188646) (lf 83573018345606) (lf 83573018345606)) (node (lf 1368201) (lf 139104664527037) (lf 1368201) (lf 1368201)) (node (lf 101167352135830) (lf 3375457) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 86321394720907) (lf 1728595) (lf 86321394720907) (lf 86321394720907)) (node (lf 102814874558611) (lf 16980517101) (lf 102814874558611) (lf 102814874558611)) (node (lf 1433647) (lf 3522841) (lf 1433647) (lf 1433647)) (node (lf 12953526425) (lf 3449251) (lf 12953526425) (lf 12953526425))) (node (node (lf 11745222795) (lf 188022394503190) (lf 11745222795) (lf 11745222795)) (node (lf 4362346525) (lf 64329148424243) (lf 4362346525) (lf 4362346525)) (node (lf 35737416622097) (lf 3277107) (lf 35737416622097) (lf 35737416622097)) (node (lf 35738222026797) (lf 136349106503696) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 14161240211) (lf 6241755165) (lf 14161240211) (lf 14161240211)) (node (lf 88521156264080) (lf 136355885498580) (lf 88521156264080) (lf 88521156264080)) (node (lf 11289920815357093109778) (lf 3195205) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1581121) (lf 105564793733166) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1204359) (lf 106115557105825) (lf 105565330604086) (lf 1204359)) (node (lf 116558702747794) (lf 138553297830044) (lf 116558702747794) (lf 116558702747794)) (node (lf 12282355879) (lf 1693419988130136120) (lf 12282355879) (lf 12282355879)) (node (lf 133053390676114) (lf 3162439) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 10268844169) (lf 1679563) (lf 1884262) (lf 10268844169)) (node (lf 119307817394325) (lf 16175145191) (lf 119307817394325) (lf 119307817394325)) (node (lf 1908873) (lf 3260675) (lf 1908873) (lf 1908873)) (node (lf 35737953558553) (lf 3539297) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1140973579) (lf 7852433491) (lf 1140973579) (lf 1140973579)) (node (lf 51131384569883) (lf 843823) (lf 51131384569883) (lf 51131384569883)) (node (lf 3154468879) (lf 3440927) (lf 3154468879) (lf 3154468879)) (node (lf 1414163272303001642) (lf 3416479) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 792713258540826760) (lf 991321) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362346513) (lf 134156727894194) (lf 4362346513) (lf 4362346513)) (node (lf 11879702673) (lf 3359035) (lf 11879702673) (lf 11879702673)) (node (lf 68723839311917) (lf 1245208) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 4764803079) (lf 106115221553312) (lf 136351656640566) (lf 4764803079)) (node (lf 204823) (lf 16242229475) (lf 204823) (lf 204823)) (node (lf 15503646887) (lf 136904768684216) (lf 15503646887) (lf 15503646887)) (node (lf 1499191) (lf 3359063) (lf 1499191) (lf 1499191))) (node (node (lf 10403029131) (lf 15906611405) (lf 2064508) (lf 10403029131)) (node (lf 1269787) (lf 15906660523) (lf 1269787) (lf 1269787)) (node (lf 12550791339) (lf 3449251) (lf 12550791339) (lf 12550791339)) (node (lf 66524816023577) (lf 3359091) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 3154239495) (lf 16443416787) (lf 3154239495) (lf 3154239495)) (node (lf 8117288054694580748428) (lf 925745) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 792729753094504590) (lf 3195173) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103916399648923) (lf 83572547584016) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 5570256915) (lf 136903762026649) (lf 5570256915) (lf 5570256915)) (node (lf 4362346525) (lf 68727597867123) (lf 4362346525) (lf 4362346525)) (node (lf 12953460881) (lf 3375425) (lf 12953460881) (lf 12953460881)) (node (lf 106115557187741) (lf 100066027552796) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 4765048839) (lf 14228750536) (lf 131953878499386) (lf 4765048839)) (node (lf 450583) (lf 6912794663) (lf 450583) (lf 450583)) (node (lf 127005875298439) (lf 1711436585663037500) (lf 127005875298439) (lf 127005875298439)) (node (lf 101717107957911) (lf 3244381) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 11476885643) (lf 13557612686) (lf 138554572243056) (lf 11476885643)) (node (lf 3959644179) (lf 15168258218) (lf 3959644179) (lf 3959644179)) (node (lf 3288703019) (lf 3178773) (lf 3288703019) (lf 3288703019)) (node (lf 12416639129) (lf 3252619) (lf 12416639129) (lf 12416639129))) (node (node (lf 96216999387271) (lf 16443416725) (lf 96216999387271) (lf 96216999387271)) (node (lf 157232310468622) (lf 16175169712) (lf 157232310468622) (lf 157232310468622)) (node (lf 96218677297294) (lf 3244331) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643761306) (lf 1179664) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 10403111059) (lf 8389369941) (lf 10403111059) (lf 10403111059)) (node (lf 106113677893785) (lf 13724936103172250435636) (lf 106113677893785) (lf 106113677893785)) (node (lf 1466419) (lf 3522881) (lf 1466419) (lf 1466419)) (node (lf 138551351550138) (lf 136349911810076) (lf 138551351550138) (lf 138551351550138)))) (node (node (node (lf 13355901063) (lf 126457260597382) (lf 131954281152576) (lf 13355901063)) (node (lf 84628054252200188107210772) (lf 127558852591782) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1908903) (lf 139104597409980) (lf 1908903) (lf 1908903)) (node (lf 101167352037526) (lf 3408225) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 112710479093899) (lf 7718215763) (lf 112710479093899) (lf 112710479093899)) (node (lf 102814874558603) (lf 16175177933) (lf 102814874558603) (lf 102814874558603)) (node (lf 3288719403) (lf 3244315) (lf 3288719403) (lf 3288719403)) (node (lf 16711688377) (lf 3539321) (lf 16711688377) (lf 16711688377))) (node (node (lf 11745222791) (lf 188021991850006) (lf 11745222791) (lf 11745222791)) (node (lf 270365) (lf 1666395641519816754) (lf 270365) (lf 270365)) (node (lf 62126769446959) (lf 3359031) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738222026781) (lf 138548129792016) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7748434236364146507923) (lf 8389369885) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105563922071696) (lf 138554908754132) (lf 105563922071696) (lf 105563922071696)) (node (lf 102816619585683) (lf 3227973) (lf 102816619585683) (lf 102816619585683)) (node (lf 35738222010417) (lf 1425454) (lf 35738222010417) (lf 35738222010417))))) (node (node (node (node (lf 9799024774) (lf 106115490054320) (lf 1490998) (lf 9799024774)) (node (lf 1237015) (lf 193520221224992) (lf 1237015) (lf 1237015)) (node (lf 11745419399) (lf 1693419987324829752) (lf 11745419399) (lf 11745419399)) (node (lf 3825639475) (lf 3211591) (lf 3825639475) (lf 3825639475))) (node (node (lf 1138699) (lf 1663115) (lf 1966192) (lf 1138699)) (node (lf 6789122479188201341064) (lf 16712016103) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1400875) (lf 3293443) (lf 1400875) (lf 1400875)) (node (lf 66524816023607) (lf 3162467) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1140973575) (lf 5704933397) (lf 1140973575) (lf 1140973575)) (node (lf 103914654638235) (lf 1974385) (lf 103914654638235) (lf 103914654638235)) (node (lf 3154436111) (lf 3490079) (lf 3154436111) (lf 3154436111)) (node (lf 1414163272303001626) (lf 3506557) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1812111379) (lf 729113) (lf 1812111379) (lf 1812111379)) (node (lf 270353) (lf 134156727763122) (lf 270353) (lf 270353)) (node (lf 16174686383) (lf 3391803) (lf 16174686383) (lf 16174686383)) (node (lf 68723839311901) (lf 126454038577176) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 2617368583) (lf 178126521466952) (lf 138550679928886) (lf 2617368583)) (node (lf 3691192343) (lf 1892455) (lf 3691192343) (lf 3691192343)) (node (lf 100617059360903) (lf 2072701) (lf 100617059360903) (lf 100617059360903)) (node (lf 1396146674501828630) (lf 3424599) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 11476770955) (lf 15906480269) (lf 131956831289446) (lf 11476770955)) (node (lf 1946378259) (lf 15839543498) (lf 1946378259) (lf 1946378259)) (node (lf 11745452171) (lf 3514795) (lf 11745452171) (lf 11745452171)) (node (lf 12953526455) (lf 3506547) (lf 12953526455) (lf 12953526455))) (node (node (lf 9961448974183116652550) (lf 16443449557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8117414157133615939724) (lf 7584161841) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96768768688294) (lf 3227941) (lf 96768768688294) (lf 96768768688294)) (node (lf 102816351084699) (lf 95667175669776) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 5570453523) (lf 136903761928345) (lf 5570453523) (lf 5570453523)) (node (lf 2214797329) (lf 68727597867093) (lf 2214797329) (lf 2214797329)) (node (lf 16174817457) (lf 3408193) (lf 16174817457) (lf 16174817457)) (node (lf 139101174472891) (lf 105563585773596) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 136351925076026) (lf 10134610055)) (node (lf 100615582834835) (lf 127558852821190) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450151) (lf 1711436585662906428) (lf 1450151) (lf 1450151)) (node (lf 100617327796375) (lf 3277149) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13624369291) (lf 598033) (lf 138555109113976) (lf 13624369291)) (node (lf 3959644171) (lf 1941613) (lf 3959644171) (lf 3959644171)) (node (lf 4094042157) (lf 3424537) (lf 4094042157) (lf 4094042157)) (node (lf 16711622839) (lf 3375481) (lf 16711622839) (lf 16711622839))) (node (node (lf 9731956871) (lf 188022394601542) (lf 9731956871) (lf 9731956871)) (node (lf 157232310435854) (lf 16175136944) (lf 157232310435854) (lf 157232310435854)) (node (lf 1450033) (lf 3522863) (lf 1450033) (lf 1450033)) (node (lf 102816283967642) (lf 126453501706256) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013723795) (lf 6241820701) (lf 12013723795) (lf 12013723795)) (node (lf 106113677893777) (lf 139104933028083) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225878470707) (lf 3547567) (lf 63225878470707) (lf 63225878470707)) (node (lf 138551150198940) (lf 138548935098396) (lf 138551150198940) (lf 138551150198940)))) (node (node (node (lf 7305658333200028598407) (lf 598087) (lf 133053792796736) (lf 7305658333200028598407)) (node (lf 84628054252200188107210760) (lf 127008761233574) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 139104060407996) (lf 1515697) (lf 1515697)) (node (lf 100617260679318) (lf 3440993) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 112159850864778) (lf 7718199315) (lf 112159850864778) (lf 112159850864778)) (node (lf 85772310036618) (lf 16980484301) (lf 85772310036618) (lf 85772310036618)) (node (lf 26941189316623) (lf 3326235) (lf 26941189316623) (lf 26941189316623)) (node (lf 136902151184537) (lf 3187075) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 1187857) (lf 1777753) (lf 1187857) (lf 1187857)) (node (lf 2214797329) (lf 1666395641519685682) (lf 2214797329) (lf 2214797329)) (node (lf 62125695688721) (lf 3424567) (lf 62125695688721) (lf 62125695688721)) (node (lf 68723839311931) (lf 85772107743256) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10182981059645553156114) (lf 12839492372788570325020) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 19596214316) (lf 138555110105300) (lf 19596214316) (lf 19596214316)) (node (lf 133603213631667) (lf 3260741) (lf 133603213631667) (lf 133603213631667)) (node (lf 1441187618913452064) (lf 126455514972206) (lf 1441187618913452064) (lf 1441187618913452064))))))
set_option maxRecDepth 65536 in
private def p2076580 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57e0af816107f5 0x57c1e7815d07a5 0x10bc16183fe82bf 0xb041628400879f) (w 0xf2c1a043cf879e 0x34c1fdc36d0683 0xdd6198837487ff 0xd1c101832f06e5)) (q (w 0x10e605681d2885f 0xdc421dc3bb0771 0x10fe1458296887b 0xee61dc83bb073d) (w 0xeda220c3410735 0xf2c1b244438796 0xe041cc835086cb 0xd72222c20f01fe))) (q (q (w 0xcc41a444438886 0x111e09681548693 0x112604c810f0339 0x66a225c239084d) (w 0x604003444d812e 0xd2c1df83588303 0x10e20bcc0ff02f2 0xd941b6435983b2)) (q (w 0x113e1a280d68873 0x35a228c2bb05a1 0xe72229c20107f6 0xe8222ac3c3078a) (w 0x115e1b983a18746 0xd7a22cc16f0419 0xf141b7432d865a 0xf141b3436f8786)))) (q (q (q (w 0x2ec05e800686cf 0xd7222ec41108b7 0x10f4182435d8796 0x1186197836088bf) (w 0xd141c7c3bb071d 0xe32232c25b08c7 0xcb41a2438d8796 0xcc6198835688cf)) (q (w 0xf0a1abc2650819 0xcbc1a343c3878a 0xd1e0b18402865f 0xd4a1e2c379041d) (w 0x552195c0ff0656 0x5521a9c12b00b6 0xbdc18544038062 0x11ae22b820088d3))) (q (q (w 0xaca236c12d029d 0x5a4103446f825a 0x11ce14582b088e3 0xd7e1af83bb089d) (w 0x552227c46501ad 0x7741fb44758222 0x10bc06b447783be 0x4ac20181d488f3)) (q (w 0x16c09581508807 0x11f608e82d688f7 0x11fe082816302a5 0x120604b817d0335) (w 0x80a241c2a105ad 0xf2c1d6448582b6 0xf2e15b82d4875b 0x121e213823907a9))))) (q (q (q (q (w 0x12260ff8439038d 0xd2c190c3bf0641 0xc12245c0ff0002 0xaa416b448d84d6) (w 0x6442218306891f 0xdb40ec81fe8887 0x69c1f4449183a6 0x10e40e44493834a)) (q (w 0x125615b83188873 0x123224bc2ed062d 0x69c10144998352 0x127609681508937) (w 0x71a24fc11702a1 0x56c1ec44a182ee 0x6420afc15f0802 0xbb424644018202))) (q (q (w 0x419083788947 0x47c1044321841e 0x11ac143420b8416 0xa0c109828486f3) (w 0xfe402483d08427 0xa1622082868507 0x63a220c08d01a5 0x79c0ff435f86be)) (q (w 0x117e22f81fe88d7 0xb5a169c16f05a5 0x3d410444a58546 0xc1c0ab8482894f) (w 0x34a241c1ad0406 0x127c0aa44a98166 0x12ae11382b4893f 0x63c230c4610721)))) (q (q (q (w 0x12be0ec81d4895b 0x119e0698467031d 0x35a258c2950325 0x8d2231c25908c6) (w 0x1194069421d843a 0x6d40ce4465812a 0x7b4253410b8216 0xe0e1c1820e894f)) (q (w 0xe421b7c36f0631 0xdd423543918746 0xddc1b1446b874a 0x12ce04a80d286c7) (w 0x12d6153810d0531 0x83a1bec37d041d 0x2540c743818702 0x11ae2358286896f))) (q (q (w 0xb4225cc1d9040d 0x2b40eb44bb8546 0x66c00d8198897b 0x1ce0398084897f) (w 0x42a042c1fb02bd 0xc9c000410b8132 0x7ee194800082bf 0x2191c3230001)) (q (w 0xd2c07f4001864a 0xc9e1a680fe864b 0x3fa194c34f01fd 0xdec10740ff86a2) (w 0x83e1bf820e8697 0xce219bc3bb066d 0xddc19d43398746 0xd361df83a68677)))))) (q (q (q (q (q (w 0xc9a1a7c3bf0709 0xf041a543278782 0xc8e1da83228697 0xdf2194c3b50651) (w 0xeac0004351876a 0x83e1d5820e8003 0xe020afc39902bd 0xdac19f43778732)) (q (w 0x7ee1b581fa867f 0x936172824d05d1 0x35c049809103f5 0xdae1b7820085d3) (w 0xdbe101843d060d 0xb5416881570542 0xadc0ab836a86f7 0xade15182d105ae))) (q (q (w 0x12e21b5c1ef063d 0xf2c18c437d8342 0xdfe1fd81fe8633 0x1a1c0c08f04b1) (w 0x37c23143858032 0x96206fc269011a 0xddc1d44399811a 0xb6c18242b98572)) (q (w 0xdb424143a3831e 0xe9e1a283410876 0xb421d4c0ad01a5 0x79407f43ab854a) (w 0xeee0b982d6876b 0x9021dfc28b055d 0x1a612b825b00d2 0x95e1a8839504fd)))) (q (q (q (w 0xe5618b8455050d 0xf060ff8457050d 0x4a21e5c2bb06f5 0x81a094c32906aa) (w 0x6140cf43298366 0xfee12f830a86ab 0x85221ec2bd055d 0xc32136c26f04da)) (q (w 0x77c0ff426f837e 0x115e0ef820088ab 0x7440ea80790305 0xade0ef82b688c7) (w 0x120e02b8053000d 0xe0210ac2f90429 0x2c417442f984ce 0x89421e438181aa))) (q (q (w 0xee61dc8286887b 0x5e225cc09501ad 0xec41794179830e 0xa8414e418786ee) (w 0x130615d82d48763 0xa72261c21704b5 0x89c09944c5822e 0xabe15782b10267)) (q (w 0xac615381c10619 0x35a263c2ed08bd 0x22c1af44c9811a 0x133612782fc8997) (w 0x3ae13e80eb0729 0x11aa1cac13103a9 0x9f41bc446b84fa 0x6b420644cf83ce))))) (q (q (q (q (w 0x134e09681d689a3 0xf0226ac1610815 0x7ea135c26b035a 0x7fa26bc0b5016e) (w 0x115a26cc1ab03c2 0x3fa21cc1df0872 0xb0c1fc44db82b2 0x113e046844e87f3)) (q (w 0x53a26ec1090531 0x1e40e844df8212 0xe6c14344e183aa 0xa84080844289c7) (w 0x1a14bc297053e 0x4440ce44e580ee 0x13a609683ce89cf 0xf4a275c09504b1))) (q (q (w 0x2541af44ed81ce 0x53c018838486bf 0xe160ea84e102a2 0xc7c18e825305f5) (w 0xb9412682fe85f7 0xb961dc8304849b 0xa6200fc21b003d 0x4640a7421b8516)) (q (w 0x9f4216431d823e 0x52c0ea43b987e2 0x13be09682b48297 0x532278c1bd0419) (w 0x1560b2810700aa 0x139400b801b02a5 0x5360ce81990037 0xc32279c11d0611)))) (q (q (q (w 0xbf412784f5823a 0x7bc10344f389e6 0x59c16b44f7837a 0x13ee153829889f3) (w 0x30218fc273063d 0x9a41f04037806e 0x6cc186440d881a 0x99413383e88367)) (q (w 0xce019814e87d3 0x6740cc80770309 0xce019815289fb 0x13fe090811d02a5) (w 0x133a276c0e909d9 0x3c413544cf81da 0xc8c199804e81e3 0x9ae0878354809f))) (q (q (w 0xcce021810102a5 0x4ce2398133077d 0x1021aac075017d 0x8ec03e4041845e) (w 0xefe15d836a80fb 0xe12239c01d0135 0x2bc0fd4501825a 0x26405440b18162)) (q (w 0x6400b819c83f7 0xbf60bf82fc8033 0x13fa087c10f02a9 0x4440cc45038032) (w 0x141e086819c8a0b 0x6cc0ce80a30135 0xca41048121022e 0x82615282d68367))))))) (q (q (q (q (q (q (w 0xc32194c16309bd 0xa9c26fc309099a 0x4b41944509837a 0x9a404784428653) (w 0x5dc0c744438352 0x6d4082819c8a17 0x2ce05983f08a1b 0x5bc247450f81aa)) (q (w 0xbde17b83088a23 0x144e04a808d07c1 0x9b228ac0950321 0xaf618684bb057a) (w 0x145e0ad804908f1 0xc5c14382eb07f5 0x14660bf82e687f7 0xdda083c10702a5))) (q (q (w 0x9d41c1437784ea 0x9e41bb451b84f2 0x8ae115831286ef 0xc4e08a80990339) (w 0xc2228ec2d909f9 0x42427d451f8546 0x89415944fb8516 0xae616482b8844b)) (q (w 0xad2164c1010325 0x10c0a942b5825e 0x54c119829e8a43 0x91612282f4853f) (w 0xbd6192834d0511 0xb82099c2bb0265 0xecc14482dd048a 0x916192832b069a)))) (q (q (q (w 0x5e2144c3c30631 0x5e60e481c500d6 0x139c0cc80330035 0xcc0a6401b8222) (w 0xbda0a6c1050067 0x55c26042e18242 0xc9608284fc8633 0xedc0ff83110609)) (q (w 0xd040ba8490869b 0x101c0d384b906be 0x1a248c0430832 0x124405e80bb00ba) (w 0x99421544918856 0x364248849c8a47 0x824204449181fa 0x149616182c50816))) (q (q (w 0x149e1b683410971 0x149c20c815b0935 0x126e21580490a4a 0x124606c849107fa) (w 0x13ac19f806d0171 0x8dc1c180450966 0xc14143824904f2 0xd041c6843b0742)) (q (w 0xdb41b883730a4e 0x101c20c81a70406 0x10b40ab80c30386 0x149629182498856) (w 0x124607e80d90922 0x109c003850305ad 0x11ee240847b0472 0x67409381010291))))) (q (q (q (q (w 0x764056808703aa 0xd2410080d501ae 0x862093c3750662 0x1a42298013058a) (w 0xe1c18182ed0622 0x83c1a582a10712 0x9d4213823705ae 0xef4143823904f2)) (q (w 0x56c0938393074a 0xff2009c47b07fa 0x4c0218049093a 0x4e216842b0832) (w 0x1a611c8167084d 0xdb410084d90769 0x1c01382e90682 0x10ac28d83770216))) (q (q (w 0xa1c11b81570902 0x55c0248127074a 0x10b4009806907fa 0x124429180138832) (w 0xc44143402781b2 0xe6c034c30503fe 0xd141a0843b06da 0xdb41db80688293)) (q (w 0x1a61b0835d0742 0xba625c83330a29 0x131c22f82f102f5 0x74c00081d906b6) (w 0xa4007817500d6 0x12cc28a818f015a 0x52403480950972 0x3640e183d1034e)))) (q (q (q (w 0x613283d307ba 0xf6a013c02707a9 0x5ee24880018002 0x5ea178c05d02a9) (w 0x1a013c027036a 0x544270805500a2 0x7fa02ac165025a 0xdb42598287018a)) (q (w 0xd841ae832f0742 0x1560fc8054818b 0x10d20bdc1f903a5 0xa84167815705ae) (w 0x10ec1b683070406 0xb3e06983450682 0x15601380f300a9 0x15c16a804100c9))) (q (q (w 0xe74144840a8083 0x133c143815702ba 0x9941f6827d03ce 0xc8c19e80b880cb) (w 0x14540a380d682bb 0x69c04a814900d2 0x10b4032c26500ca 0x106402a83fd0856)) (q (w 0x15601380f301b2 0x4ac028810502a9 0xa262248481000e 0x1a182c0870751) (w 0x120408581f9072a 0x2440af84da8623 0x354069804b009a 0xe941a48311015a)))))) (q (q (q (q (q (w 0x133c23582870356 0xa241fe83f104fa 0x8ec28c404b84ca 0x4c40fc81d4809b) (w 0x10ac025842c8123 0xbd2025c0f301b2 0xc0c0f581e90522 0x107c176849705ba)) (q (w 0xe6c1d6817502fe 0xe7c21d839d0786 0x5ea0afc27d050e 0xd240af819b060a) (w 0x9f41328287074a 0x12c210842307de 0x3cc025c0d900aa 0x47c1744055804e))) (q (q (w 0x1a403283ed07d6 0x684132846b0292 0x5ea032c419036a 0xb3c0c780ad02ea) (w 0x9940d08095018a 0x103a0a4c3f70846 0x10ac0328149036a 0x36401380f300aa)) (q (w 0x10c27f83fc804f 0xde402ac4b90286 0xc2c184825f080e 0x526154840a80cb) (w 0x97c166830d00aa 0xdd41d08201050e 0xbac18b83c9078e 0xcfc1c5406580ca)))) (q (q (q (w 0x57e03682410172 0x2e410c806b0961 0xe0c1e2833f069e 0x13ac12e82630022) (w 0x12e4259802902be 0x9e413a8407012a 0x57e1ae838d00ca 0x101c25c806107a9)) (q (w 0xf440b0814880c3 0x184100405580aa 0x5260af806186da 0xe6c1a183c307f5) (w 0xddc07f415f8682 0x61c07fc3150272 0x9d413c825b043e 0x4e415c4161812a))) (q (q (w 0x98c18582eb062a 0x68c0b0813984be 0x57c13c8275080e 0xf0c1c7836d0402) (w 0x5241a183450682 0x8fc0ae41498602 0x13ac12d80290022 0x101c04a84b90966)) (q (w 0xb7a030c061071a 0xcf405c823f00d6 0x12e4259802906a2 0x80205cc3ad080e) (w 0xbac05c836d00aa 0x97c131830b061a 0x19413c827500c2 0xa5410c40558292))))) (q (q (q (q (w 0xf140c9834f002a 0x96c10f80ff05b6 0x25413a827909d6 0x80420381a30272) (w 0xe3c1b6827904ea 0xd040af83c3065a 0x52402a8343068a 0x3c035815c80ab)) (q (w 0x12cc28a818f0052 0xd7420380950972 0x1540ff836d0682 0x4fc0a983fc801f) (w 0x1560ab80430202 0x3a030c04907a9 0x30c0e181d303b2 0x2e609683fc80d7))) (q (q (w 0x30c007c1c3001d 0x8d207fc0d901e6 0xdb4021838d0986 0x9a09cc20108a6) (w 0xaa427440ff81fe 0xe1a09fc30d0562 0x5414a8219064e 0x4fc12f825b043e)) (q (w 0xd14196838f0326 0x2540ea80d90972 0xf54168844a8293 0x294068803f045e) (w 0xff409584ff061a 0x3cc0a4804300c2 0x138a01fc1d502ea 0x12e409f834104be)))) (q (q (q (w 0x79401f8026814b 0x3cc03581d903c2 0x101c07f80d9004e 0xa1c11b851a807f) (w 0x4fc195825f00d7 0x3c0f281e107aa 0xd041cd80c303a2 0xff2007c0ad0966)) (q (w 0x4040ab8141029e 0x146c115838281ff 0xbcc0a4c26304c2 0xcac1d9806b04c2) (w 0x3fc10081e507aa 0x64c0c782d90346 0x3c0ba81cf0306 0xd0c1e180bb0602))) (q (q (w 0xd041cd836d065a 0x25405684b3068a 0xcac0a4806a801f 0x36400740bb87aa) (w 0xff2007c0c701e6 0x3fe20480c7858a 0x9c01f800f080d 0xfe04a8466801f)) (q (w 0x10b401381c1001d 0x4541628424801f 0x264224819d07fa 0x6e40a4c481000e) (w 0x16c24f40bd817a 0x28c08e819c82c3 0x60e0dc830b0612 0xbe0ea802f01a1)))))))) (q (q (q (q (q (q (q (w 0xff4042806108a5 0xaa40ce8087029e 0x7640e5811d0242 0xc340858007005e) (w 0x60c17e84cd0106 0x120407980d902fe 0x28c27a402f8372 0x2f4017819b0332)) (q (w 0x3e00780270372 0x192017c04908a5 0x5c4247406582be 0xfc40f380648107) (w 0x9c00780d90772 0x3aa032c0270382 0xc2418682eb04be 0x2f614284b8810b))) (q (q (w 0xfc2032c0650859 0x5fc27940d183ce 0x34c043819b033a 0x2b41dc80d102be) (w 0x4fa068c0d90372 0x120c286849f0146 0x3ae0dc848107fa 0x954003802303f5)) (q (w 0x6e4240830b05fa 0x1c08a8424827f 0x120409f80a3033a 0x3ac04882c50372) (w 0x10b4068817b01fa 0x1064013800f00ca 0x9e19682c8801f 0x9ba017c15b005d)))) (q (q (q (w 0xe6c143825f0242 0x102a032c0d30682 0x81c032809502de 0xb0c0df80ad039a) (w 0x18425c406587fa 0x7540ec815f080e 0x12405240d1837e 0x81c0b7840707b2)) (q (w 0x3ae16181bf0396 0x34209fc095080d 0x10b41fe806501d6 0x9c1a240658772) (w 0x73405f80d30806 0x9e0ba80ad00f2 0x4b40ea820502a1 0x7640a5820681a3))) (q (q (w 0x34402184b902be 0x101c06c8095004e 0x10d2075c1bf01ea 0xf7411c8347091e) (w 0x4ec1dc80eb0297 0x36407a80f900ca 0x3ae0e5814e80cb 0x10ac03082650179)) (q (w 0x2f61dc83fd080e 0x64c103810101d5 0x5d41a2832d02c6 0x10c06840eb812a) (w 0xa1a068c0d90972 0x3ac068417b84ca 0x6ec06c8095004e 0x36405e840701ea))))) (q (q (q (q (w 0x9e03280f901ea 0x9ba032c26507b5 0x109c14382a304be 0xb14161839b084a) (w 0xff403084b90682 0x112a05ec3b9080e 0x3460af81d908e2 0x74c0ec84ff0109)) (q (w 0x12e42598043015a 0x3641f883d501a2 0x52c0df80f901ea 0xee4203813b01f2) (w 0x3d407c8027017a 0xbbc120408581b2 0xe2c0ec8497062e 0x2b405780b103a6))) (q (q (w 0x12e42598259008e 0xe741a4838d0786 0x99414383a50736 0x25421583f107aa) (w 0x10b41dc840701b2 0x3e407a8027010a 0xa340e584aa804f 0x42c28481b3000e)) (q (w 0x2160bf81b10902 0x664051811d04dd 0x9c04281b10336 0x148c1434085801e) (w 0x12423f83fc815f 0x125416940b18086 0x41410383cf03b2 0x6742838117023a)))) (q (q (q (w 0xf0c05880d7010e 0x2bc1d2839d0692 0x21421683b907aa 0x6c407c80f501b2) (w 0x101a007c00f004e 0x2160248027814a 0x12cc275806d02b9 0xe341d28349080e)) (q (w 0xc3412f82870736 0x10c023804509fe 0x11e153829c808b 0x2141fe8045004d) (w 0xf5406182730386 0x32c06481d501b2 0x12e2013c00f01fa 0x149424e404580aa))) (q (q (w 0x15606c80fd0086 0xd7c042c1a70855 0x15606c8055014b 0x1541fe80490149) (w 0x2e202ac0d90832 0x1541ab82490936 0x3240ea817501b2 0x9c00780fd0196)) (q (w 0x84a000c0270002 0x6007800101e6 0x84c06580c903a5 0x60078001004f) (w 0x12403240558382 0x54c1d083fd050e 0xd7c0c7804306c2 0x13541014065812a)))))) (q (q (q (q (q (w 0xa1c1d2837505ae 0x19420283d106ae 0x3c13980d901e6 0x47c08c81750342) (w 0x84c00080550246 0x60078027001e 0x40c1825305f9 0x4c1ea4055801e)) (q (w 0x148c079800101b2 0x1960008055036a 0x154032804b01f9 0x3c0138001036a) (w 0x407a82128003 0xa9c1e74001801e 0xb5c1e7400f8552 0x12e1618426804f))) (q (q (w 0x15624984d107c1 0x19613682bf0449 0x2960dc800f0619 0x141c08e8117004d) (w 0x6e405280a3033a 0x28e15d804a804f 0xdd409381a10909 0xeac21240a582b6)) (q (w 0xff4162804b0146 0x2e611382b28163 0xdea058c0b10001 0x28c2138265034e) (w 0xb0c21584070832 0xd240228202817b 0x85c1d8404586ea 0xe4c1de825b060e)))) (q (q (q (w 0x4040818425008a 0x9940d380c50a2a 0x101c20c83f1012a 0x4c405c40458856) (w 0x31601880be8173 0x32613d82770705 0x6d40b8847d0339 0x77c04a802e8197)) (q (w 0x104420383d5085a 0x2c406c80d187fa 0x12c25d842481d7 0xff407cc2c50146) (w 0x1092075c0eb01fb 0x1044216804b056e 0x802080c3fd058a 0xd9c1b681c9027a))) (q (q (w 0x402081c3430682 0x3cc080c0fd0772 0x3ae05880d901d6 0x10ac1ea81a70a2d) (w 0x364093c407012a 0xff20a5c0eb07fa 0x69c1e04045808a 0x3cc022415f84ca)) (q (w 0x106406c80eb0296 0x12c1518424808b 0x9c02240eb858a 0x4340da84fc804f) (w 0x2c420841338266 0x60e0ef842c8297 0x1aa0c3c15b07a9 0xf5421684d704ca))))) (q (q (q (q (w 0xd041d080d50856 0x804049836d06e6 0x1840c3818308a6 0xee4291837880d7) (w 0x2cc081409388ee 0x11dc04981430a1e 0x3ce06c806b01e6 0x1092081c10d09f9)) (q (w 0x4ce162804b0266 0x9c0a580f3008a 0xc32013c0b107fa 0x9c20c40458552) (w 0x147c17580ba804f 0x7840d083c30736 0x11e41a1834103ca 0x25425c842d005e))) (q (q (w 0x184074840701f2 0x56c16284250096 0xaf2017c3fd07aa 0x3ac212802f0372) (w 0xbe1fe82c50096 0x4a058c0e9024d 0x3a42158265036a 0x2bc051831e8027)) (q (w 0xe9400981f10177 0x3a41fe8049014a 0xf541fe802f0162 0xff401780b08027) (w 0x8040ec80ba8163 0x3241c0834106da 0xfc405783b9046e 0xff4024815b01d2)))) (q (q (q (w 0xff402480a5074a 0x2c41ea802f01d2 0x20c02540138026 0x5041968514805f) (w 0x25425c8479068a 0xbc1fe408381d2 0x1452052c013005f 0x9940d3842d00d2)) (q (w 0x3a41fe842b017a 0x2be1fe814700d3 0xff405780850105 0xe2042c0a5080e) (w 0x109201cc131044e 0x7a052c45d0626 0x8c04c8057022a 0x70c0da80a4803f))) (q (q (w 0x14c01c4057858a 0x109418980070076 0xb1402b81b50902 0x94031403987fa) (w 0x120405f8053005a 0x21401c8027036a 0x120400340258026 0x2440a48084805b)) (q (w 0x9400980850072 0x1ca012c085036a 0x12fc05580a704a2 0x2e2011c0230132) (w 0xff4011802d0146 0x9c01281b50072 0x342009c0850026 0x14060402381d2))))))) (q (q (q (q (q (q (w 0xbc01140258006 0x33a011c0fd0026 0x12c1fe402d83ea 0x6e41368044805f) (w 0x66417184fc8073 0x147c2528117096a 0x14e03c844c8077 0xe4108803b0439)) (q (w 0xc401b8025005e 0x4c0dc80530182 0x48416840258046 0x8bc016403785aa) (w 0xbc01c8037045a 0x8c0098027004a 0xc2c1558214804b 0xb60dc826d061a))) (q (q (w 0xc34234811d09f9 0x30401a8065005f 0xbda01ac1b900a6 0x66c0ce8185023a) (w 0x1c01e80cd0142 0xa040dc802f0216 0x67408d80a6805f 0xd40178081012e)) (q (w 0x9c01281b9005a 0x402011c0230026 0x8e009802301d2 0xff40a38069080d) (w 0x69c0ef8436804b 0x3a404a808308a6 0x961fe8407004a 0x101c012814100d1)))) (q (q (q (w 0xff405e83fd0822 0x25c03e402581d2 0x96405681750102 0xe3421c81c5000e) (w 0xdb40a2822706ca 0x115c00f84530272 0x3a4216842503be 0x32a00fc265058a)) (q (w 0x24c00f8027810e 0x71200fc42b01d2 0x9640fe817905b6 0x10ec1c783070606) (w 0x35c1a1834506ce 0xa84013826501d2 0x5640a1813d05ae 0x1ac215801f02ae))) (q (q (w 0x3a41fe804b0822 0x4cc1fe401f831a 0x4c0118025003e 0x7e0b882088027) (w 0x1062011c1c10089 0x5bc26040138026 0x9600983fd0096 0x81c07a800103ed)) (q (w 0x12c0dd816f041a 0x6012801307fa 0x4e07480e307c5 0x43415382f709f9) (w 0x38c06e83de804b 0xa7403b8472804f 0x4841e7819d0332 0x6bc103816f022e))))) (q (q (q (q (w 0x13c2016c13b0002 0x832017c16d01ee 0x121a01ac16d01ee 0x10fc27e40378a22) (w 0x12c212810d054a 0xf942278217058a 0x4ec00083e900c2 0xb40f68035006e)) (q (w 0xc020402d835e 0x6740cc80770136 0x3ec1dd811d024a 0x12c0d7816f041a) (w 0xb609d8001005a 0xde07380e30799 0x6bc0168027006a 0xaba016c13b0002))) (q (q (w 0x40c14640358576 0xee16283e68073 0x11aa012c1b70049 0xb04213403d81da) (w 0x5f40034041884a 0x104c1608414808b 0x15e132841680a7 0xdba030c1630419)) (q (w 0x684031c2cd0596 0x1a6074841a80cb 0x53a035c0c70849 0x127a039c167020a) (w 0x3a420c40778256 0x1860dd806080fb 0x5ac0a9408181ea 0x7741bf84a88107)))) (q (q (q (w 0x2460848046810b 0x7fc0ab81d90709 0x47c17040938406 0x6840ba84888143) (w 0x28e08884e7033e 0x65c003801702a9 0x5c08740a582fa 0x90c0368320802f)) (q (w 0x92c033832080db 0x27403380d2814f 0x16c00340678112 0x1d40eb408985e2) (w 0xbac026407582fa 0x8e1368022809b 0x24a055c2a908a1 0x9a41cc4093825a))) (q (q (w 0xd640708440815f 0x3841ba834903fe 0x5a418e820c8163 0x6ec25340b9825a) (w 0x2f621780d48177 0x41a05fc11305e1 0x62c24540c180ba 0x19c04e8009026e)) (q (w 0x32606b809f0406 0x111a065c10506a5 0x5f4003810500ba 0x32e082819f0196) (w 0x7fa064c0c903fd 0xc400340cd87fe 0x4140658155002e 0x5e065807503ae)))))) (q (q (q (q (q (w 0xf6420e80e508a5 0x10c028815702c6 0x65c0aa814f014a 0x32c04381d9002e) (w 0x55401880a4802f 0x7440ea8031832e 0x5e09680cb002e 0x142a028c13f04b5)) (q (w 0xad203ac25b08c2 0x45c2234087844e 0x312052c12d02a2 0x14441e7407980f2) (w 0x640cb8446818b 0x10ca00cc195008a 0x641e782c50156 0xc3c00784de8157))) (q (q (w 0x5fc0ca80190156 0x65c023801907fa 0x26a00cc045003a 0xc201801d8002) (w 0x11e0be81970032 0x11c0e581610039 0xe0be80190006 0xca00cc02d07f9)) (q (w 0x760b18105035e 0x62016c4c907c9 0x23c12d4019803a 0xc0ce401d84ce) (w 0xce15484f88007 0x662023c1670411 0x73c01840038006 0x57401484b88063)))) (q (q (q (w 0x2ae0ab85208137 0xbfa065c1170411 0x69c22a40cf849e 0x226044815481a3) (w 0x44404b84e5025e 0x4a206ec4e70a0a 0x71c0e2802b026a 0x3860b3814c8057)) (q (w 0x1e60ea807903a1 0x1282072c0b30821 0xd0c1b3850b06fa 0x1062075c345065a) (w 0xa076c3e5034a 0xd3c19a40f3821a 0x624010807f0432 0xcdc04e809f048e))) (q (q (w 0x35c06f834500de 0xcdc04f402184d2 0x35c0108345001a 0x6a4134808b0996) (w 0x1be0dc83128043 0x134a03fc221014d 0x28427b40a78302 0x37e00c80128143)) (q (w 0x1da002c00504d5 0x4b405f407780b6 0xe341ba834c817f 0x26400240f58726) (w 0x3de0b1849c800b 0x131207cc1ef0a01 0x6420c40fd8242 0x6e0b3801a8203))))) (q (q (q (q (w 0x3e204dc09b01a5 0x3f41e740f982c6 0x144418682710446 0x48408f825301f2) (w 0x48418440fd89ee 0x3f607e84f7023e 0x3e415682990189 0x28400c846306d6)) (q (w 0x13dc08b812103de 0x3e41e740a181fa 0x6407c80fe818b 0x3fe0f7820a81fb) (w 0x81a063c0f9018d 0x7bc0b983bb0246 0x40c06383d68207 0x8422740c5818a))) (q (q (w 0xb1421880218092 0x31402f80fb0186 0xfa407f83fd01b2 0xff401d80f90142) (w 0xefa01dc0fd01f2 0x8e4143840b04e6 0xa0c06b83410736 0x103407c83d101de)) (q (w 0x126050801907c2 0x12408183f90815 0x64289801901f2 0x74c05684b28093) (w 0xd241b1818f02ea 0xa6c10b825b0726 0x86c23182fb055a 0x81c0d081190246)))) (q (q (q (w 0x144c00c81ef02da 0xec00c80a107d2 0xf5202fc0d90092 0xa3c1f2842b0042) (w 0x2841f480d90076 0x30c07c804907fa 0x7bc105805f01f6 0x34a010c0f90002)) (q (w 0xbc01b403b81d6 0x1640004027804e 0x2bc026848c805f 0x5fc0588393077a) (w 0x68c01540498852 0x6d4070402b82ee 0x17e1738428809b 0x10a2050c28b0851))) (q (q (w 0xb6414640ad8302 0x3161268428815f 0x10a2063c2d90a11 0xb6401c40e189f6) (w 0x3ae16c83248073 0x137a077c21b0851 0xb6400240f985b2 0x29e0538428800b)) (q (w 0x20e000802f0105 0xa1a07ec1db0489 0x99403140ff8742 0x3a420e4103834e) (w 0x1064076851681d3 0x1162076c40707aa 0xbac02f41078376 0x36c04a8084821b))))))))) (q (q (q (q (q (q (w 0x27403f809e810b 0xc64101407f8452 0x32c077409d834e 0x80c05580d68197) (w 0x3e2055c3750692 0x105206bc2a7036e 0xc42574017802e 0xdb40cc819d0402)) (q (w 0x35405e83410342 0x111c0a7804302ae 0xc60888101025a 0x6f410381f3018d) (w 0x109c05982c1084a 0x3841fe40b38076 0x109c160804b084a 0xaa406540bd858e))) (q (q (w 0xcc05e842700d6 0x292019c0bd084e 0x29205ec4ef0462 0x1fa021c4b90086) (w 0x11d405740cb8352 0x16e097808700b6 0x1292043c1a70745 0x3404d40d582ce)) (q (w 0xe4404f806704b6 0x12dc1b08339065e 0x240ae400d8116 0x26014809f00ce) (w 0x19e01b80d9020d 0x182045c0e707b1 0xff401b806181b2 0x13b4033808b0586)))) (q (q (q (w 0x940db80f2806f 0x7b4280402581ae 0x87c008806c80cf 0xa404a807509d6) (w 0xd841c8803f06be 0xf92014c177096e 0x8a412b403f84ce 0x18c1e5842680eb)) (q (w 0x26e08081ad0117 0x104421681df098d 0x106406bc03f035a 0x10ac00c803f0136) (w 0x109c01f83ca8137 0x36601f81ad00c6 0x110206dc42b0202 0xd2419d802d0012))) (q (q (w 0x10b4251803d077a 0x1064070c03f035a 0x70c215801901b6 0x38204dc08d0136) (w 0x15404580d70386 0x101a045c513007e 0x8a401440d78352 0x1044285836101fe)) (q (w 0x2425c4029880e 0xd2419d827d0966 0x128c17683bd05ca 0x10640108407085a) (w 0x22c06b80290386 0x10ac04d803f0a26 0x6b41e5400981c6 0x96c008807e8053))))) (q (q (q (q (w 0xe3419b80b7005a 0xdc407880cd074e 0x109c22a81df06da 0x3640468411085a) (w 0x10ac08081ad00c6 0x6b4024402d807e 0x10ac00c802d0832 0xa5a016c0df0012)) (q (w 0xa5422140498142 0x2c065407f8526 0xe6c04f8191050e 0xe3405b833b06c6) (w 0x2e00e84650726 0x85c024807f0849 0x35c20384110016 0x24215803f0a26))) (q (q (w 0x8ec086400b805a 0xe4c1de82f90932 0xf400681750162 0x101c2138029085a) (w 0x2401f842b00c6 0xb402a800b0386 0x5d4256801c801b 0x28402480c5042e)) (q (w 0x3ea00ec1a9011e 0x2e40b4805900ce 0xb041fe842701ee 0xfc00e8425058a) (w 0xb4203842b0012 0x2c00684190042 0x962004c3e501c6 0x10ec196838f010e)))) (q (q (q (w 0x3e2006c3450017 0x941e7800f006a 0x240db803901d6 0x760198008801f) (w 0xdb4064400f801e 0xd7405b8339065e 0x5dc285846706c2 0x10642038411034a)) (q (w 0x10040554029811a 0x3c0148032805b 0x22007c009007e 0x4140014025804a) (w 0x940358009036e 0x8cc24f4003801e 0x3c004812d0122 0x12c00f80ec804b))) (q (q (w 0xc289802507fa 0x2bc05e800e8007 0xcc001806b0006 0x4402740038012) (w 0xe0098002801f 0x10441fe81630165 0x144401084070096 0x31c00c85130012)) (q (w 0x2401980030012 0x4e28880088023 0x14c0b180b3080d 0x144c0578009017a) (w 0xc00983cf0032 0x22008c01d0022 0xf940088003004e 0x2600680428007)))))) (q (q (q (q (q (w 0x3628581fd0055 0x4600181b50a39 0x46008812d00e5 0x15c20b80650a39) (w 0xc402284bc8027 0x5c00980bf025a 0x444080805b0022 0x22008c0030002)) (q (w 0x9942038419012a 0xc00084110856 0x2c21540098022 0x6d406e400b8832) (w 0xc0e180050006 0x10b2002c0030002 0x10641b880d1013a 0x2e04a800b0856))) (q (q (w 0x4600180470001 0x10ac20c8103084d 0x440048005080e 0x6e403780dc800b) (w 0x97c15840098006 0x79413f40118006 0x1114100839703c6 0x68c11482cd041e)) (q (w 0xa1c11e821f084e 0x13ac02884190126 0xd041c7836d0736 0x10442038043068a) (w 0x1406a80090022 0x101a009c0030002 0x2dc00740178012 0x12e40288239016a)))) (q (q (q (w 0x254197839101a6 0x115c07e8200801f 0xebc285800d0346 0x3c1b9836106d2) (w 0x2540bb8419084e 0xa3c09d8011002e 0x4c06a80090602 0x1f40018001000a)) (q (w 0x5ac23e8082800b 0xa004c0030002 0x8c001400d809a 0xc0068000801f) (w 0x148c00584068023 0x10f400780110822 0x405e8005015e 0x10400280af0006))) (q (q (w 0x24074400b800a 0xdc004c0690582 0xca4002c00b000a 0x3940b1803a8017) (w 0x642038411027e 0x2c007c081000a 0xa005c0050006 0x14005801180c2)) (q (w 0x11c2005c0030002 0x20426081f70376 0x3c002401382d2 0x2007c0030002) (w 0x2f2008c0030022 0x3c0018001015e 0x16002800b0022 0xfc421581a70109))))) (q (q (q (q (w 0x6d400d400b880e 0xc4c06e400f8006 0xfd413280630342 0xc000841907e6) (w 0x2640d080dc8023 0x10ac29180a300c6 0x3c00881dd084e 0x420c80e50822)) (q (w 0x3e00280330006 0x1064005c00b0821 0x3e0028033001e 0xc000800d0081) (w 0xcc20c800f0016 0x4bc003400b800a 0x42c08280970112 0xc00080030a1a))) (q (q (w 0x3e1b1802c801b 0x42426e8121053d 0xc00080050142 0x87c00a806c8023) (w 0xd7412d84eb0322 0xdb407a8279016e 0x77c068815f019a 0x90c03a4015834e)) (q (w 0x96c275817b043e 0x540078393074a 0x10442158523034e 0x420c8407027e) (w 0x3400580c30006 0x2c00280328017 0x59408481528017 0xc276802f0002)))) (q (q (q (w 0x2c27680090016 0xc00980008013 0x4402040098012 0xc6c02f40098012) (w 0x2b423781f900f6 0x8c403c8007014e 0x1409680a500ba 0x24001800100ee)) (q (w 0x17422d80a68017 0x240058077014a 0x2e0018001000a 0x2a2006c0bb0005) (w 0x1c408d805f019e 0x134c236835500f6 0x58c0608007015a 0x1403b80330376))) (w 0x24005800d0042 0x30002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076580 : (runProg 5 (evenMask 217) (s2076580,get4 s2076580 0) p2076580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h45 h55 h59 h61 h86 h90 h95 h103 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u43 := (R (R (R Z4114 u45 45) u107 107) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u84 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1630 u31 31) u64 64),Z4030,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z486,Z2375,Z486,Z486⟩,⟨Z917,Z3071,Z917,Z917⟩,⟨Z1280,Z3639,Z1280,Z1280⟩⟩,⟨⟨Z159,(R u40 (R u34 Z1812 34) 40),Z4077,Z159⟩,⟨Z595,Z2647,Z595,Z595⟩,⟨(R u84 (R u82 Z1009 82) 84),Z3317,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1394,Z3762,Z1394,Z1394⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z2089 u33 33) u45 45),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R (R Z670 u79 79) u109 109),(R u63 (R u55 Z2811 55) 63),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨(R u55 Z1136 55),Z3460,(R u55 Z1136 55),(R u55 Z1136 55)⟩,⟨(R u84 Z1440 84),Z3868,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨(R u40 Z363 40),(R u48 (R u43 Z2224 43) 48),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u15 Z783 15),(R (R Z2938 u59 59) u61 61),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1202,Z3578,Z1202,Z1202⟩,⟨Z1513,Z3923,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1655 u95 95) u128 128),Z4044,(R u1 Z89 1)⟩,⟨(R u15 Z513 15),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u84 Z950 84),(R (R Z3119 u123 123) u128 128),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u18 Z1296 18),Z3703,(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u40 (R u34 Z1916 34) 40),(R (R Z4130 u45 45) u109 109),(R u1 Z205 1)⟩,⟨Z615,(R u84 Z2691 84),Z615,Z615⟩,⟨(R (R Z1046 u17 17) u53 53),Z3327,(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩,⟨Z1404,Z3816,Z1404,Z1404⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z2134 34),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z701,(R u55 Z2863 55),Z701,Z701⟩,⟨(R Z1150 u31 31),Z3467,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3879,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z421 1),(R u43 Z2233 43),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z2964 u123 123) u125 125),(R u48 (R u15 Z787 15) 48),(R u48 (R u15 Z787 15) 48)⟩,⟨Z1217,Z3595,Z1217,Z1217⟩,⟨Z1519,Z3938,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1735 98),(R (R Z4055 u45 45) u109 109),(R u1 Z101 1)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u55 Z2595 55),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z961,Z3196,Z961,Z961⟩,⟨(R (R Z1366 u31 31) u59 59),Z3722,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),(R u111 (R u103 Z1999 103) 111),Z4156,(R u65 Z231 65)⟩,⟨(R u15 Z620 15),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u117 Z1069 117),Z3339,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1426,Z3848,Z1426,Z1426⟩⟩,⟨⟨Z329,(R u98 Z2158 98),Z329,Z329⟩,⟨Z722,(R (R (R Z2906 u104 104) u119 119) u128 128),Z722,Z722⟩,⟨(R (R Z1179 u95 95) u119 119),Z3495,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3901,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2271 u107 107) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u48 Z796 48),Z2978,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R u84 Z1227 84),Z3616,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1536,(R (R Z3951 u45 45) u109 109),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1769 u33 33) u39 39),(R (R Z4069 u45 45) u109 109),(R u65 Z126 65)⟩,⟨Z546,(R (R Z2642 u119 119) u123 123),Z546,Z546⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z3201 u61 61) u64 64),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3756,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z244,(R u48 (R u40 Z2031 40) 48),Z244,Z244⟩,⟨(R Z643 u45 45),(R (R Z2776 u50 50) u53 53),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u18 Z1089 18),Z3437,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1430,Z3860,Z1430,Z1430⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R u43 Z2193 43) u47 47) u59 59),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z777,Z2912,Z777,Z777⟩,⟨Z1184,Z3553,Z1184,Z1184⟩,⟨Z1500,Z3914,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z449 65),(R u48 Z2343 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z820,Z3003,Z820,Z820⟩,⟨(R Z1259 u17 17),Z3632,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z1552 u86 86) u90 90),Z4017,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1631 u31 31) u64 64),Z4033,(R u65 Z24 65)⟩,⟨Z498,(R (R Z2378 u109 109) u112 112),Z498,Z498⟩,⟨Z935,(R (R Z3092 u59 59) u64 64),Z935,Z935⟩,⟨(R (R Z1285 u81 81) u90 90),Z3641,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z172,(R u98 Z1827 98),Z4078,Z172⟩,⟨Z598,Z2678,Z598,Z598⟩,⟨(R u84 (R u82 Z1011 82) 84),Z3321,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1395,Z3763,Z1395,Z1395⟩⟩,⟨⟨Z300,(R u34 Z2122 34),Z300,Z300⟩,⟨Z671,(R u63 (R u55 Z2815 55) 63),Z671,Z671⟩,⟨(R u55 Z1139 55),Z3462,(R u55 Z1139 55),(R u55 Z1139 55)⟩,⟨Z1447,Z3874,Z1447,Z1447⟩⟩,⟨⟨(R Z401 u104 104),(R u48 (R u43 Z2228 43) 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u48 (R u15 Z784 15) 48),Z2947,(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u84 Z1213 84),Z3579,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1514,Z3925,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1656 u95 95) u128 128),Z4046,(R u1 Z91 1)⟩,⟨(R u15 Z518 15),(R u117 Z2525 117),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z951 84),(R (R Z3120 u123 123) u128 128),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u18 Z1305 18),Z3706,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u40 (R u34 Z1917 34) 40),(R (R Z4131 u45 45) u109 109),(R u1 Z211 1)⟩,⟨Z616,(R u84 Z2693 84),Z616,Z616⟩,⟨Z1063,Z3328,Z1063,Z1063⟩,⟨Z1407,Z3823,Z1407,Z1407⟩⟩,⟨⟨(R u15 Z314 15),(R u34 Z2135 34),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z713,(R u55 (R u40 Z2865 40) 55),Z713,Z713⟩,⟨Z1158,Z3488,Z1158,Z1158⟩,⟨Z1478,Z3881,Z1478,Z1478⟩⟩,⟨⟨(R u1 Z423 1),(R u48 Z2242 48),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u48 Z792 48),Z2965,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1218,Z3613,Z1218,Z1218⟩,⟨Z1520,Z3943,Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1739 98),Z4059,(R u1 Z103 1)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u55 Z2600 55),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z962,(R (R Z3198 u61 61) u64 64),Z962,Z962⟩,⟨(R (R Z1367 u31 31) u59 59),Z3724,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R u111 (R u103 Z2002 103) 111),Z4157,(R u65 Z232 65)⟩,⟨(R u15 Z621 15),(R (R (R u117 Z2750 117) u119 119) u125 125),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1070 u81 81) u86 86),Z3385,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1427,Z3849,Z1427,Z1427⟩⟩,⟨⟨(R u103 Z330 103),(R u98 Z2160 98),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z2907 u119 119) u128 128),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3496,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3903,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z440 65),Z2329,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z814,(R Z2989 u50 50),Z814,Z814⟩,⟨Z1228,Z3618,Z1228,Z1228⟩,⟨Z1542,Z3957,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u103 Z1791 103),Z4073,(R u65 Z128 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z2643 u119 119),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z999 82) 84),Z3221,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3758,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z275,Z2064,Z275,Z275⟩,⟨Z650,(R u117 Z2781 117),Z650,Z650⟩,⟨Z1129,Z3439,Z1129,Z1129⟩,⟨(R u84 Z1437 84),Z3861,(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R u43 Z2195 43) u47 47) u59 59),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u15 Z780 15),Z2922,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1190,Z3559,Z1190,Z1190⟩,⟨Z1502,Z3916,Z1502,Z1502⟩⟩,⟨⟨(R u65 Z450 65),(R u48 Z2344 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z3015 u90 90) u114 114),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1260 u17 17),Z3633,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1606,Z4019,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1646,Z4035,(R u65 Z25 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z2379 u109 109) u112 112),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z948 84),(R (R Z3094 u59 59) u64 64),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3642,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u84 Z184 84),(R u117 (R u103 Z1881 103) 117),(R (R Z4127 u45 45) u109 109),(R u84 Z184 84)⟩,⟨Z604,(R u84 Z2680 84),Z604,Z604⟩,⟨(R u84 (R u82 Z1012 82) 84),Z3323,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1400,Z3764,Z1400,Z1400⟩⟩,⟨⟨(R u15 Z302 15),(R u34 Z2125 34),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z681,(R u63 (R u55 Z2824 55) 63),Z681,Z681⟩,⟨(R u55 Z1145 55),Z3463,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3875,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R Z402 u104 104),(R u48 (R u43 Z2229 43) 48),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u15 Z785 15),(R (R Z2960 u123 123) u125 125),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u84 Z1214 84),Z3589,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1515,(R (R Z3930 u45 45) u109 109),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1657 u95 95) u128 128),Z4048,(R u1 Z92 1)⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u84 Z952 84),(R (R Z3122 u123 123) u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1341,Z3716,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1948 98),(R (R Z4132 u45 45) u109 109),(R u65 Z225 65)⟩,⟨Z618,(R u117 Z2733 117),Z618,Z618⟩,⟨(R u117 Z1064 117),Z3333,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1413,Z3833,Z1413,Z1413⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z2151 98),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z719,(R u55 (R u40 Z2869 40) 55),Z719,Z719⟩,⟨(R Z1176 u95 95),Z3489,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1479,Z3895,Z1479,Z1479⟩⟩,⟨⟨(R u1 Z424 1),Z2265,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u48 Z793 48),Z2966,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u84 Z1225 84),Z3614,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1529,Z3944,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4061,(R u1 Z104 1)⟩,⟨(R u43 (R u15 Z531 15) 43),(R u55 Z2613 55),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z963,(R (R Z3199 u61 61) u64 64),Z963,Z963⟩,⟨Z1370,Z3745,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u103 Z2007 103) u104 104) u119 119),Z4164,(R u65 Z237 65)⟩,⟨(R u15 Z630 15),(R (R (R u117 Z2752 117) u119 119) u125 125),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u18 Z1077 18),Z3412,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u84 Z1428 84),Z3854,(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z332,(R u98 Z2163 98),Z332,Z332⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3521,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3908 u45 45) u109 109),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u48 Z2341 48),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z815,(R Z2991 u50 50),Z815,Z815⟩,⟨Z1235,Z3619,Z1235,Z1235⟩,⟨(R (R Z1548 u86 86) u90 90),Z3959,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1796 u97 97) u107 107),Z4075,(R u65 Z129 65)⟩,⟨Z588,(R (R Z2645 u119 119) u123 123),Z588,Z588⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z3225 u125 125) u128 128),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3759,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z282,(R u43 Z2067 43),Z282,Z282⟩,⟨Z652,(R u117 Z2782 117),Z652,Z652⟩,⟨(R u55 Z1133 55),Z3445,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨(R u84 Z1438 84),Z3864,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R u43 Z2196 43) u47 47) u59 59),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R Z2934 u59 59) u61 61),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1191,Z3572,Z1191,Z1191⟩,⟨Z1503,Z3917,Z1503,Z1503⟩⟩,⟨⟨Z455,(R u48 Z2345 48),Z455,Z455⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z3016 u90 90) u114 114),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1273,Z3635,Z1273,Z1273⟩,⟨Z1617,(R (R Z4024 u45 45) u109 109),Z1617,Z1617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1654 u95 95) u128 128),(R (R Z4040 u45 45) u109 109),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z512,Z512⟩,⟨(R u84 Z949 84),(R (R Z3096 u59 59) u64 64),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u18 Z1290 18),Z3644,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z194,(R u117 (R u103 Z1894 103) 117),(R (R Z4129 u45 45) u109 109),Z194⟩,⟨Z612,(R u84 Z2682 84),Z612,Z612⟩,⟨Z1023,Z3325,Z1023,Z1023⟩,⟨Z1401,Z3765,Z1401,Z1401⟩⟩,⟨⟨(R u15 Z305 15),(R u34 Z2126 34),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z700,Z2859,Z700,Z700⟩,⟨(R u55 Z1148 55),Z3465,(R u55 Z1148 55),(R u55 Z1148 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3878,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z411 1),(R u48 (R u43 Z2230 43) 48),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R Z2961 u123 123) u125 125),(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u84 Z1215 84),Z3591,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1516,Z3934,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4049,(R u1 Z100 1)⟩,⟨(R u43 Z522 43),Z2594,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z960,Z3177,Z960,Z960⟩,⟨(R (R Z1364 u31 31) u59 59),Z3719,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1950 98),Z4154,(R u65 Z226 65)⟩,⟨(R u15 Z619 15),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u117 Z1065 117),Z3337,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u84 Z1425 84),Z3840,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R Z323 u39 39),(R u98 Z2157 98),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z721,(R u40 Z2878 40),Z721,Z721⟩,⟨(R (R Z1177 u95 95) u119 119),Z3491,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1490,Z3900,Z1490,Z1490⟩⟩,⟨⟨(R u1 Z426 1),Z2269,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u48 Z795 48),Z2977,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u84 Z1226 84),Z3615,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1530,Z3946,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,Z4063,(R u65 Z125 65)⟩,⟨Z541,(R (R Z2641 u119 119) u123 123),Z541,Z541⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z3200 u61 61) u64 64),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1381,Z3746,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z238 65),(R u48 (R u40 Z2029 40) 48),Z4167,(R u65 Z238 65)⟩,⟨(R u15 Z632 15),Z2753,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u18 Z1087 18),Z3434,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u84 Z1429 84),Z3858,(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R u43 Z2191 43) u47 47) u59 59),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1182,Z3543,Z1182,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z3912,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u48 Z2342 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z817,Z2992,Z817,Z817⟩,⟨Z1248,Z3620,Z1248,Z1248⟩,⟨(R (R Z1551 u86 86) u90 90),Z3960,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨Z139,(R u40 (R u34 Z1800 34) 40),Z4076,Z139⟩,⟨Z590,(R (R Z2646 u119 119) u123 123),Z590,Z590⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z3227 u125 125) u128 128),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3760,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u43 Z2080 43),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z666 u79 79) u109 109),(R u117 Z2787 117),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1135,Z3449,Z1135,Z1135⟩,⟨Z1439,Z3866,Z1439,Z1439⟩⟩,⟨⟨Z353,Z2223,Z353,Z353⟩,⟨(R u15 Z782 15),(R (R Z2935 u59 59) u61 61),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1192,Z3575,Z1192,Z1192⟩,⟨Z1504,Z3918,Z1504,Z1504⟩⟩,⟨⟨(R Z484 u2 2),(R Z2354 u45 45),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z3017 u90 90) u114 114),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1274,Z3637,Z1274,Z1274⟩,⟨(R (R Z1629 u31 31) u64 64),Z4028,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076580 ok2076580)
