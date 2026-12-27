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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13087653934) (lf 548871) (lf 548871)) (lf 8486322021408760414342) (lf 5167996941) (lf 3482023)) (node (node (lf 112710479126669) (lf 827478) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 53332287348761) (lf 3547567)) (node (lf 47832446984211) (lf 66524279136297) (lf 127008828350631) (lf 3506547)) (node (lf 1288047087694594070) (lf 35737953509409) (lf 134706483716307) (lf 95667980976156))) (node (node (node (lf 2617319431) (lf 12214640694) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 7584096333) (lf 3490073)) (node (node (lf 11745222791) (lf 16107044965) (lf 11745222791) (lf 11745222791)) (lf 1466419) (lf 190221686292554) (lf 3211601)) (node (lf 88520954929289) (lf 136902151184553) (lf 136905372803273) (lf 3391869)) (node (lf 53328528777241) (lf 811075) (lf 139104933028083) (lf 1335326))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 1744981) (lf 3162407)) (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 139103053717661) (lf 3539291)) (node (lf 1946378251) (lf 103916399583387) (lf 1941613) (lf 13087408144)) (node (lf 352291) (lf 1745101) (lf 13872496542763149099064) (lf 11677319203))) (node (node (node (lf 2885804043) (lf 786499) (lf 2885804043) (lf 2885804043)) (lf 97318524477583) (lf 16443449557) (lf 3522871)) (node (lf 10182981059645284720658) (lf 1396146674501730326) (lf 958565) (lf 3178857)) (node (lf 85837127663781805736230924) (lf 68723839311917) (lf 925801) (lf 102264782405656)) (node (lf 56628540203047) (lf 598025) (lf 139104127525053) (lf 1335397)))) (node (node (node (node (lf 1138823) (lf 15369355310) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 7315628109) (lf 3178761)) (node (node (lf 17043571204107) (lf 16241279062) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849705) (lf 66526963769429) (lf 3260741)) (node (lf 47832446984199) (lf 35737953443865) (lf 127558852591782) (lf 3309941)) (node (lf 1318945) (lf 1441187618644951072) (lf 134156727763122) (lf 10469531676))) (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 7584096273) (lf 3359007)) (node (node (lf 82208726765350394861289480) (lf 16643981413) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 63225610002451) (lf 190221015138330) (lf 3342675)) (node (lf 119307817394325) (lf 1116998273120780440) (lf 9150666052579048063144) (lf 3539325)) (node (lf 53328528744465) (lf 1859779) (lf 9298276040563618513108) (lf 12885426206))) (node (node (node (lf 9740205152083120300038) (lf 13087801408) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315365933) (lf 5704933397) (lf 3326251)) (node (lf 5570453523) (lf 3825639445) (lf 138553297895580) (lf 3375457)) (node (lf 32437673615371) (lf 103366643761306) (lf 16980517101) (lf 15369109520)) (node (lf 1400995) (lf 1630279) (lf 136905574121688) (lf 12482723875))) (node (node (node (lf 9597722763) (lf 1876163) (lf 9597722763) (lf 9597722763)) (lf 96768768688270) (lf 16443416725) (lf 3440955)) (node (lf 116558434312338) (lf 100617327796375) (lf 2007269) (lf 3244397)) (node (lf 103914386186381) (lf 95509714816837451367415836) (lf 7584161841) (lf 10201251864)) (node (lf 100617059377319) (lf 15638012103) (lf 139104060407996) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 15906611405) (lf 3244303)) (node (node (lf 25840603750407) (lf 1876064) (lf 25840603750407) (lf 25840603750407)) (lf 106114751733905) (lf 66526963769369) (lf 3211591)) (node (lf 100065759912082) (lf 94300641405253634983526424) (lf 66528037642313) (lf 3408249)) (node (lf 53328528793629) (lf 106115490054320) (lf 66528306159701) (lf 10469810204))) (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 10994466657705893576714) (lf 7718215763) (lf 3490079)) (node (node (lf 792721505079378060) (lf 131956831289446) (lf 792721505079378060) (lf 792721505079378060)) (lf 102816619585683) (lf 8389402717) (lf 3473751)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 15906660555) (lf 9663922192)) (node (lf 106113677893785) (lf 630857) (lf 1135043461982748884) (lf 786462))) (node (node (node (lf 92919001391241) (lf 15369502784) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 7852499029) (lf 3162419)) (node (lf 14161191059) (lf 7852171285) (lf 1585320401323098144) (lf 3514795)) (node (lf 102814874558611) (lf 35738222026797) (lf 1135039063399366860) (lf 136349106503696)) (node (lf 434221) (lf 15503794375) (lf 2072701) (lf 548899))) (node (node (node (lf 10403045515) (lf 16107724912) (lf 10403045515) (lf 10403045515)) (lf 35737416622125) (lf 1540279456911376406) (lf 3277117)) (node (lf 47830433718291) (lf 100617260679318) (lf 7047274535) (lf 3211631)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 16175169712) (lf 126454038577176)) (node (lf 127005875314855) (lf 1663051) (lf 3195139) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 13624729743) (lf 3277077)) (node (node (lf 96216999387271) (lf 16643981408) (lf 96216999387271) (lf 96216999387271)) (lf 864788446912512144) (lf 136354006204616) (lf 3195211)) (node (lf 84628054252200188107210772) (lf 101717107875993) (lf 132506789404873) (lf 3539321)) (node (lf 35736342749201) (lf 1597507) (lf 68727597867061) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 12550758539) (lf 133604958691475) (lf 3227941)) (node (node (lf 1543675923) (lf 133057014022256) (lf 1543675923) (lf 1543675923)) (lf 837769598262853778) (lf 68725987057741) (lf 3359067)) (node (lf 1269787) (lf 1414163272302936090) (lf 15839543498) (lf 100065222246416)) (node (lf 105563922071696) (lf 1745091) (lf 1693419988130267192) (lf 16107044894))) (node (node (node (lf 1138699) (lf 136352327729216) (lf 1138699) (lf 1138699)) (lf 3154436111) (lf 14832804051) (lf 3359031)) (node (lf 12013756563) (lf 31339772698647) (lf 8929260084949279064226) (lf 3228003)) (node (lf 1286173) (lf 68723570860077) (lf 201218144911406) (lf 10200834072)) (node (lf 15302197410) (lf 1646665) (lf 1711436585662906428) (lf 704547))) (node (node (node (lf 13624500363) (lf 16644595832) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 66526426882133) (lf 3408193)) (node (lf 47830433718279) (lf 35737953558569) (lf 13208337187768711561254) (lf 3482023)) (node (lf 8117414155484147122316) (lf 138551351550108) (lf 1666395641519816786) (lf 138548666662936)) (node (lf 127005338427527) (lf 1679437) (lf 3293443) (lf 100067235512366))))) (node (node (node (node (node (lf 155659) (lf 11677646894) (lf 155659) (lf 155659)) (lf 1384489) (lf 761933) (lf 3514795)) (node (node (lf 112159850864778) (lf 1876054) (lf 112159850864778) (lf 112159850864778)) (lf 62126769446929) (lf 66526426882121) (lf 3178821)) (node (lf 30238650327047) (lf 66524279136281) (lf 127558852821190) (lf 3539315)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 134706483716275) (lf 100066027552796))) (node (node (node (lf 4764803079) (lf 15369420854) (lf 4764803079) (lf 4764803079)) (lf 12416524425) (lf 6510190609) (lf 3522841)) (node (node (lf 783705509597364358) (lf 16108003440) (lf 783705509597364358) (lf 783705509597364358)) (lf 32439284441139) (lf 1558296054108602394) (lf 3244369)) (node (lf 101715631349911) (lf 136902151184537) (lf 136905372803241) (lf 3416479)) (node (lf 35736342732817) (lf 1630403) (lf 136905641320661) (lf 11677319198))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702989) (lf 5973385299) (lf 3309863)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 3557187605) (lf 139103053652125) (lf 3244381)) (node (lf 3959660571) (lf 102816351084699) (lf 68727060930637) (lf 9664380944)) (node (lf 417827) (lf 1876173) (lf 136905641238745) (lf 11678277678))) (node (node (node (lf 5033287691) (lf 1597536) (lf 5033287691) (lf 5033287691)) (lf 96218744414351) (lf 14564368533) (lf 3211577)) (node (lf 10182981059645553156114) (lf 1396146124410372118) (lf 1876195) (lf 3211625)) (node (lf 88521223397525) (lf 68723839311901) (lf 7584161841) (lf 105563317338136)) (node (lf 88858040197222780681601030) (lf 7047159881) (lf 139104597410012) (lf 1876131)))) (node (node (node (node (lf 1204359) (lf 126455514972206) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 14832738507) (lf 3260681)) (node (node (lf 17043571204103) (lf 16643981398) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783057) (lf 53332287332377) (lf 3293509)) (node (lf 100615582834835) (lf 66524816023593) (lf 127008761233574) (lf 3342709)) (node (lf 18144022470681) (lf 106115557171377) (lf 133605831098546) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 1513271052548505616) (lf 3408159)) (node (node (lf 6493974569610265067656) (lf 16644874360) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 1810525) (lf 3359063)) (node (lf 119309428072601) (lf 1116994424628641944) (lf 8855486620552901755048) (lf 3383707)) (node (lf 53330676293657) (lf 598083) (lf 1135043461982863588) (lf 548894))) (node (node (node (lf 9740205152083657170950) (lf 12885606464) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1433647) (lf 6241853525) (lf 3440943)) (node (lf 10134659219) (lf 7852204085) (lf 138553297830044) (lf 3408225)) (node (lf 2080595979) (lf 102816283967642) (lf 16175177933) (lf 126453501706256)) (node (lf 1466531) (lf 56630687899719) (lf 136905574121656) (lf 12483584058))) (node (node (node (lf 10403029131) (lf 15435874371) (lf 10403029131) (lf 10403029131)) (lf 96768768655502) (lf 48934106587159) (lf 3473723)) (node (lf 116558702747794) (lf 101167352135846) (lf 1892455) (lf 3309933)) (node (lf 121506840682645) (lf 106115557187741) (lf 132507057856689) (lf 10201333784)) (node (lf 96218610196615) (lf 15638143177) (lf 1139544861982818492) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 138550143057966) (lf 1335435) (lf 1335435)) (lf 7046766601) (lf 14832738445) (lf 3375377)) (node (node (lf 9961448974183116652550) (lf 15435874400) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132504104607913) (lf 103972048106303450790821912) (lf 3293511)) (node (lf 100065759912070) (lf 106115288719529) (lf 66528037642281) (lf 3424633)) (node (lf 18144022437905) (lf 106115490054304) (lf 68727329415253) (lf 15369207836))) (node (node (node (lf 10134560903) (lf 13087752250) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 7718232147) (lf 3522847)) (node (node (lf 792721505079378056) (lf 133056342933606) (lf 792721505079378056) (lf 792721505079378056)) (lf 133603213631667) (lf 6510321693) (lf 3490135)) (node (lf 7969822186296669536392) (lf 33539064422427) (lf 15906660523) (lf 9663963152)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 2039929) (lf 827422))) (node (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 3288719375) (lf 6241820693) (lf 3277107)) (node (lf 10403111059) (lf 1499191) (lf 1859683) (lf 3539297)) (node (lf 102814874558603) (lf 35738222026781) (lf 925799) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 13490512007) (lf 68727329235005) (lf 1597475))) (node (node (node (lf 11476787339) (lf 16241279043) (lf 11476787339) (lf 11476787339)) (lf 35737416622121) (lf 1540278906820018198) (lf 3309885)) (node (lf 17044108140551) (lf 1515577) (lf 57731273252903) (lf 3244399)) (node (lf 8117288054694580748428) (lf 105565801365660) (lf 16175136944) (lf 131951596797976)) (node (lf 127004935774343) (lf 1486229663507824650) (lf 3227907) (lf 16644333688)))) (node (node (node (node (lf 873787397950750854) (lf 13087719478) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 1663119) (lf 3326229)) (node (node (lf 9731956871) (lf 16912449632) (lf 9731956871) (lf 9731956871)) (lf 1080969475564880040) (lf 119311240331416) (lf 3244363)) (node (lf 84628054252200188107210760) (lf 136901614297257) (lf 132506789404841) (lf 3187075)) (node (lf 53328528793617) (lf 581699) (lf 112434528969722038816768052) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 837765199679471754) (lf 133055135768770) (lf 3260709)) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 1089971177395601554) (lf 68725987057693) (lf 3391835)) (node (lf 17044376608787) (lf 1414162721943142426) (lf 15839543466) (lf 102264245534736)) (node (lf 105563922038928) (lf 1679561) (lf 1693419988130136120) (lf 16241279006))) (node (node (node (lf 1006739467) (lf 138551351017536) (lf 1006739467) (lf 1006739467)) (lf 11142049619144025096206) (lf 16443416787) (lf 3408183)) (node (lf 14161240211) (lf 11437233557518980268054) (lf 827491) (lf 3309923)) (node (lf 51131384569883) (lf 68723570860061) (lf 1974385) (lf 10939990040)) (node (lf 1368103) (lf 598087) (lf 1711436585126035516) (lf 1335382))) (node (node (node (lf 7453250302387237781643) (lf 16912449603) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416605713) (lf 48934106603545) (lf 3440961)) (node (lf 47832447000599) (lf 35737953558553) (lf 128108608643271) (lf 3359091)) (node (lf 8117414157133615890572) (lf 1581121) (lf 1666395641519816754) (lf 10469228572)) (node (lf 127005875298439) (lf 630859) (lf 3326211) (lf 102266258800686))))) (node (node (node (node (node (lf 548875) (lf 11677728814) (lf 548875) (lf 548875)) (lf 3288670247) (lf 893005) (lf 3547567)) (node (node (lf 112160656171146) (lf 15435874390) (lf 112160656171146) (lf 112160656171146)) (lf 106114751783081) (lf 48934106505241) (lf 3195205)) (node (lf 47830836371463) (lf 35737953542169) (lf 127558852821158) (lf 3178869)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 134156727894226) (lf 102265050841116))) (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 7584096329) (lf 3391773)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 190221686292506) (lf 3293521)) (node (lf 119307817394327) (lf 136901614182553) (lf 132506789159081) (lf 3441021)) (node (lf 53328528777233) (lf 1663171) (lf 139104664576213) (lf 12214255646))) (node (node (node (lf 22541666230281) (lf 138550948364346) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 6241820755) (lf 3244331)) (node (lf 3422773267) (lf 7852171315) (lf 138553297895628) (lf 3277149)) (node (lf 32437673615379) (lf 103366643826858) (lf 68727060930605) (lf 9664462864)) (node (lf 811043) (lf 1876181) (lf 136905641107641) (lf 12214255651))) (node (node (node (lf 5033385995) (lf 827459) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 16443482325) (lf 3359035)) (node (lf 86321931657363) (lf 101717107957927) (lf 1908965) (lf 3309929)) (node (lf 103914654638235) (lf 68723570810909) (lf 925745) (lf 10201096216)) (node (lf 88859811084653856798556166) (lf 7047028745) (lf 139104597409980) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 15906480331) (lf 3293449)) (node (node (lf 25840603766799) (lf 16912449622) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607919) (lf 66526963769417) (lf 3342661)) (node (lf 100615582834823) (lf 66524816023577) (lf 1908841) (lf 3252619)) (node (lf 18144022470673) (lf 106115557105825) (lf 2007157) (lf 10469687324))) (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 1728595) (lf 3440927)) (node (node (lf 720655664502898824) (lf 16912449637) (lf 720655664502898824) (lf 720655664502898824)) (lf 92487031301390908245950482) (lf 6510321749) (lf 3408215)) (node (lf 119309428007049) (lf 1116998273120665752) (lf 9150634525732254580904) (lf 83572547584016)) (node (lf 53330676293649) (lf 630851) (lf 1117027414004498644) (lf 1597470))) (node (node (node (lf 84122371432583) (lf 12885688384) (lf 84122371432583) (lf 84122371432583)) (lf 3288719403) (lf 7852466261) (lf 3457327)) (node (lf 10403094675) (lf 4094074901) (lf 6510321753) (lf 3440993)) (node (lf 3959676955) (lf 1548349) (lf 16980484301) (lf 131951059927056)) (node (lf 1859747) (lf 56630687883271) (lf 136905573990584) (lf 12885426211))) (node (node (node (lf 11476770955) (lf 15436636262) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 1540279456911474758) (lf 3506491)) (node (lf 1237015) (lf 101167352135830) (lf 7047274595) (lf 3342701)) (node (lf 121508719763613) (lf 139101174472891) (lf 16175169768) (lf 10201374744)) (node (lf 127005338443943) (lf 14564270217) (lf 3162371) (lf 16241279011)))) (node (node (node (node (lf 1597579) (lf 102266795671606) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 15906480269) (lf 3457297)) (node (node (lf 96216999387275) (lf 16107044960) (lf 96216999387275) (lf 96216999387275)) (lf 132503030800529) (lf 136903762026649) (lf 3342663)) (node (lf 100065692762246) (lf 106115288719513) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 35736342749209) (lf 106115489988768) (lf 68727329415221) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 12482953274) (lf 11208302727) (lf 11208302727)) (lf 12550791339) (lf 5839151123) (lf 3178789)) (node (node (lf 792721505079361672) (lf 136354877866086) (lf 792721505079361672) (lf 792721505079361672)) (lf 133602945163411) (lf 8389369885) (lf 3539287)) (node (lf 7969822190145161576584) (lf 1414163272303001642) (lf 15906463915) (lf 10939924496)) (node (lf 106113677861009) (lf 1646787) (lf 66528305946681) (lf 1875998))) (node (node (node (lf 900812294115631238) (lf 131954281152576) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154468903) (lf 7852433429) (lf 3309875)) (node (lf 12013723795) (lf 31339772796967) (lf 13060754226330580041762) (lf 3162467)) (node (lf 85772310036618) (lf 68723839311931) (lf 925743) (lf 85772107743256)) (node (lf 1384611) (lf 15503777927) (lf 1711436585663037532) (lf 1335363))) (node (node (node (lf 11476885643) (lf 16241942642) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 1777753) (lf 3350935)) (node (lf 30238650343447) (lf 35737953558581) (lf 6913024071) (lf 3285391)) (node (lf 8117414157133615939732) (lf 138551351550138) (lf 1990771) (lf 133051108442136)) (node (lf 100617059360903) (lf 1679563) (lf 3260675) (lf 16912449571)))) (node (node (node (node (lf 1105927) (lf 12214517814) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 1630351) (lf 3375385)) (node (node (lf 11745239183) (lf 15435874405) (lf 11745239183) (lf 11745239183)) (lf 1080961229026295952) (lf 6241804315) (lf 3260747)) (node (lf 84628054252200188107194376) (lf 136901614297241) (lf 136904835915977) (lf 3219847)) (node (lf 53330676293663) (lf 614467) (lf 112434676543674628493180980) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 116562394103954) (lf 3309861)) (node (node (lf 3422724115) (lf 138554572243056) (lf 3422724115) (lf 3422724115)) (lf 1089973376418857106) (lf 68725718556701) (lf 3440987)) (node (lf 32437673631771) (lf 103916399648939) (lf 15839346858) (lf 105562780467216)) (node (lf 1335331) (lf 1745097) (lf 13872496542763149099064) (lf 16643981342))) (node (node (node (lf 1812045835) (lf 704579) (lf 1812045835) (lf 1812045835)) (lf 97318524510375) (lf 14295916693) (lf 3424567)) (node (lf 14161436819) (lf 1396146674501828646) (lf 860261) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 68723839311925) (lf 925805) (lf 95667712540696)) (node (lf 30239724216359) (lf 729161) (lf 14020088509751603462204) (lf 786467))) (node (node (node (lf 86321394720907) (lf 16913031292) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446957) (lf 53332287348809) (lf 3506497)) (node (lf 30238650327059) (lf 66524816023607) (lf 128108608643239) (lf 3391859)) (node (lf 17044242358287) (lf 35738222010417) (lf 1666395641519685682) (lf 10469269532)) (node (lf 6715398561535624495238) (lf 6241755211) (lf 3350935) (lf 105564793733166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677769774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 630797) (lf 3383707)) (node (node (lf 1171471) (lf 16107044950) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 66526426882073) (lf 3227973)) (node (lf 47832447049751) (lf 66524816023605) (lf 1044962122311188646) (lf 3277173)) (node (lf 1288046537603203086) (lf 1441187618913386528) (lf 134156727894194) (lf 105563585773596))) (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 6510157841) (lf 3490077)) (node (node (lf 3288473615) (lf 16242221170) (lf 3288473615) (lf 3288473615)) (lf 63225878470707) (lf 190221686226970) (lf 3162451)) (node (lf 101715631349909) (lf 1116998273120780456) (lf 136904835670185) (lf 3506557)) (node (lf 53330676293661) (lf 1728707) (lf 139104933028053) (lf 12482723870))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 4094009357) (lf 7852433491) (lf 3309867)) (node (lf 5570256915) (lf 4094107701) (lf 121510263619740) (lf 3318163)) (node (lf 2080595987) (lf 103366643826842) (lf 13429734148748914294828) (lf 9664503824)) (node (lf 1368227) (lf 1026937276964864194) (lf 136904835801273) (lf 12215148598))) (node (node (node (lf 5033517067) (lf 1597541) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 14832803989) (lf 3391803)) (node (lf 117108525703317) (lf 101717107957911) (lf 1941733) (lf 3342697)) (node (lf 121506840682651) (lf 68723570745373) (lf 62129722695729) (lf 13087473688)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 139104597278908) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 133052584837166) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 13758980237) (lf 3211535)) (node (node (lf 25840603750411) (lf 827488) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849681) (lf 53332287234073) (lf 3162439)) (node (lf 83573018345606) (lf 66524279021593) (lf 66528037642343) (lf 3375481)) (node (lf 35736342749213) (lf 869298094524989600) (lf 68727597867123) (lf 10469769244))) (node (node (node (lf 4765048839) (lf 105565599039546) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 5839167571) (lf 3473695)) (node (node (lf 792713258540826760) (lf 16913309820) (lf 792713258540826760) (lf 792713258540826760)) (lf 92487031319405306755432466) (lf 6510321741) (lf 3424599)) (node (lf 6789122479188201341064) (lf 1531963) (lf 9150666052578913616040) (lf 85771570872336)) (node (lf 88521223381137) (lf 696387) (lf 1135041812513980628) (lf 704542))) (node (node (node (lf 92919001325703) (lf 12885729344) (lf 92919001325703) (lf 92919001325703)) (lf 26941189316623) (lf 5973385237) (lf 3522863)) (node (lf 12013707411) (lf 7852236853) (lf 6510321697) (lf 3490145)) (node (lf 3959644171) (lf 35738222026805) (lf 139104396091597) (lf 133050571571216)) (node (lf 434217) (lf 12027736542807803314182) (lf 136904768684216) (lf 12886237248))) (node (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 1540279456911474710) (lf 3522875)) (node (lf 17044108140563) (lf 101167352037526) (lf 7047274567) (lf 3162479)) (node (lf 121508719730829) (lf 139100906021021) (lf 132506990739632) (lf 15369175064)) (node (lf 100616656707719) (lf 15638012041) (lf 3187075) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 1663175) (lf 3178773)) (node (node (lf 9731956875) (lf 16241279072) (lf 9731956875) (lf 9731956875)) (lf 132504104607889) (lf 136903761928345) (lf 3162443)) (node (lf 1253401) (lf 136902151184567) (lf 136905372803303) (lf 3506553)) (node (lf 53328528793625) (lf 106115221553312) (lf 68727597867093) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 12483035194) (lf 10134610055) (lf 10134610055)) (lf 11745452171) (lf 102158438002440724053245970) (lf 3195173)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 133603213598867) (lf 68725987057749) (lf 3293529)) (node (lf 7969822190145161560200) (lf 1414163272303001626) (lf 15235375275) (lf 95667175669776)) (node (lf 88521156264080) (lf 1679555) (lf 1693419988130267224) (lf 15435874334))) (node (node (node (lf 900812294652502150) (lf 133053792796736) (lf 900812294652502150) (lf 900812294652502150)) (lf 3154468879) (lf 14564368595) (lf 3326259)) (node (lf 14161207443) (lf 31339772796951) (lf 16309346531) (lf 3195235)) (node (lf 102264984453258) (lf 68723570860085) (lf 843823) (lf 10200793112)) (node (lf 1876137) (lf 1035937878814244998) (lf 1711436585663037500) (lf 1597603))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 53332287348821) (lf 3375425)) (node (lf 47830836387863) (lf 66524279136309) (lf 6912794663) (lf 3309935)) (node (lf 8117414157133615939724) (lf 138551150198940) (lf 64329148424243) (lf 136349643374616)) (node (lf 127005875364007) (lf 1663115) (lf 3285391) (lf 16912769148)))) (node (node (node (node (lf 1006706695) (lf 12214599734) (lf 1006706695) (lf 1006706695)) (lf 11879653513) (lf 13557612686) (lf 3424537)) (node (node (lf 11745222795) (lf 15436914790) (lf 11745222795) (lf 11745222795)) (lf 1080969475564830864) (lf 6241738779) (lf 3342667)) (node (lf 119307280507029) (lf 106115288604825) (lf 136904835915945) (lf 3375485)) (node (lf 35736342732825) (lf 680003) (lf 112434676557187076642734132) (lf 286750))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 133055068520594) (lf 3326245)) (node (node (lf 5570207763) (lf 136355683172466) (lf 5570207763) (lf 5570207763)) (lf 3825639475) (lf 105181121531399715324264476) (lf 3490139)) (node (lf 2080612379) (lf 103916399648923) (lf 15168258218) (lf 9664225296)) (node (lf 319523) (lf 1876169) (lf 1693419987324829752) (lf 16912449566))) (node (node (node (lf 1812062219) (lf 1597526) (lf 1812062219) (lf 1812062219)) (lf 97318524510351) (lf 14832836821) (lf 3506487)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 893029) (lf 3457383)) (node (lf 85837127663781805736280076) (lf 35738221912093) (lf 7584194609) (lf 100065759117336)) (node (lf 30239724199943) (lf 860233) (lf 139104664527037) (lf 1335392))) (node (node (node (lf 112710479093899) (lf 786518) (lf 112710479093899) (lf 112710479093899)) (lf 35737416572945) (lf 66526963769431) (lf 3522881)) (node (lf 47830836371475) (lf 31339772715033) (lf 128108608413863) (lf 3424627)) (node (lf 10551681742394114621454) (lf 35738221944865) (lf 1666395090623021106) (lf 10940022812)) (node (lf 8486285992611741450374) (lf 7315497035) (lf 3449251) (lf 11677491246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e613c82830ff9 0x9e439b82770e79 0x22c42aa880a84f3 0x154c2ab880c918b) (w 0x1cac31448c5918a 0x604464c677118f 0x192e38a864a9197 0x22ec44a84910ee5)) (q (w 0x233e0a68180919b 0x23463de8843033a 0x19fa469c0730145 0x180c33e467f8c0a) (w 0xd1a46ac6310712 0x1c5438948d78272 0x16e446dc67b11b3 0x53441b48dd8712))) (q (q (w 0x16ec302871891bf 0x135c28148e18c66 0x239638a86cc91c7 0x143c2db48e78e26) (w 0x23ae46386c891d3 0x1b22476c72b0e1d 0x1cac33248ef8e56 0x1ee421487308ccb)) (q (w 0x1a2c363863c91e3 0x1b7a479c3b303a6 0x85c17646df8c02 0x2343a548f585e2) (w 0x23b6476865891ef 0x23e61d283a90a71 0x14ba47dc2f305d9 0x239c2dd48fd8436)))) (q (q (q (w 0x2406301871691ff 0x9b2319c6050c65 0xacc1764903846a 0x4340fa82ee920b) (w 0x242613b8388920f 0x18ba485c4b30f2d 0x233a486c64d0df2 0x24460ce890f820e)) (q (w 0x244e3d182350f4d 0xbb248ac10b05d9 0x5340c1491781da 0x209a48dc19d1233) (w 0x1d12458c8b103e2 0x6a48ec19d0332 0x194248fc1cb056e 0xab431a86518e36))) (q (q (w 0xbf416e492183a6 0xfa427f852c9247 0x24961aa838289ff 0x249e2cc83570bad) (w 0x61246bc34d11ad 0x19da494c19701ea 0x24b619a892b8cca 0x24be0ce8355070a)) (q (w 0x15b2498c62d0309 0x7dc28249338a92 0x24de2d08588926b 0x61249cc5490a71) (w 0x1b2a49dc3871192 0xd1a49ec7210e46 0x1f6c00d493f86de 0x181c38f494190be))))) (q (q (q (q (w 0x251636886ce9287 0xa4c1cb49478cfa 0x252e2ff865c9293 0x253639087230cf1) (w 0x253e0a881530035 0x1b2435cc72b0d71 0x254e301866c92a3 0x18ac333c7230ccd)) (q (w 0x254e4a986be92ab 0x255e41b836f1135 0x6a4acc6b90e3d 0x6a4adc7f710fa) (w 0x6a3e7c8490f9e 0x6a3efc7df10c6 0xe4a3e5c8330f96 0xc7c0ec495d86ee))) (q (q (w 0x1806300864c92bf 0x1962326c7e30035 0x24042dd47e38e56 0x258646d85ba9203) (w 0xb844b1c7e30ced 0x259e150833692cb 0xb844b4c6030cbd 0x13a42f1496b8c62)) (q (w 0x1c54357496d89ce 0x11c44b8c62d12df 0x25d639586aa92e7 0x252c31649778e1e) (w 0x25ee069811492f3 0x1f1e40d87c70035 0x1aca327c6050c9d 0xbf444549019202)))) (q (q (q (w 0xbc24bec84b103a 0x11fc415497f83ee 0x1b224c0c81f103a 0x1c8c390498392ea) (w 0x180e3018630930b 0x22624c3c21b03b1 0x262640f884d05fa 0x1f6c401828503b1)) (q (w 0x1fdc4af498b9106 0x7624c6c36d115e 0x194a3fbc8af0fee 0x17de31d82af0bee) (w 0x263e3fb82851025 0x1f6e44187db03b1 0xd124c8c6830765 0x17924c9c1c90396))) (q (q (w 0x257c4cac4e709d2 0xc7c3fb89939326 0x15542ab8514932f 0x74c2fe863e9333) (w 0x8cc04f826c8bfb 0x266e038826c8c7f 0x17324cec6ab08e1 0x13a44c3499f8b42)) (q (w 0x261e0e385cd0b9e 0x138c4d0c4e90b0d 0x26961b683469347 0x269e1a380750689) (w 0x1f7a4d4c947070d 0x99a4d5c8050466 0x8d429e49ad846a 0x26c61468390935f)))))) (q (q (q (q (q (w 0x161a4d9c6670cb5 0x135c29d49b58b42 0x26e639186ba936f 0x26f625289bb8d5a) (w 0x22f24dfc4d70b15 0x12924e0c8b70a2e 0xa3445e49c38866 0x145c44249c59026)) (q (w 0x1c5449849c7910e 0x192c32e49318cba 0x19761d183d68c97 0x200c4e4c9730309) (w 0x154c43849cb8f46 0x7dc13649cd90da 0xd541a9879c939f 0x20f41a9879493a3))) (q (q (w 0x1e641a9884093a7 0xe8c1d4850a93ab 0x276646a818493af 0x266e119899b0691) (w 0x276e3e188010035 0x16124eec13f0f1d 0x9a24efc4e309d2 0x7fa4f0c09f0466)) (q (w 0x86c2b941ff838e 0x7a4142826a93c7 0x139427485ca93cb 0x42c15882ec93cf) (w 0x27ae1f5857293d3 0x27b6401847f1021 0x27be3c784b51135 0xe224f8c50d0ae5)))) (q (q (q (w 0x1c5437f49f384ea 0x1bea4fac6690dff 0x15042b849f78e56 0x27ee112857293f3) (w 0xe124fec21d0531 0x28062ec89ff929a 0x1bf4501c7230cb5 0x281e1508344940b)) (q (w 0x221a4a1c9430df5 0x17fc3924a098852 0x1c422ffc7130bb2 0x24ac19b4713930a) (w 0x192e32582dc8e4b 0x18d4505c71b0bd9 0x16e2506c1d3000e 0x16442dd4a0f8a1a))) (q (q (w 0x284624885ba8b23 0xd1a509c58f0f79 0x1c8c37e4a15869a 0x285e13785708dfb) (w 0x1bee30386fb0af5 0x1efa50cc5410ad9 0x148c2b94a139426 0x17bc2f680069437)) (q (w 0x181c32c82de8bdb 0xb8447685be8bdf 0x19dc1a683848c0f 0xbf43bb4a1d868e) (w 0x24ac19c4a1f85f6 0xa4c1bb83909257 0x288e17d88149443 0x289644a89b11009))))) (q (q (q (q (w 0x19ba513c2a70675 0x15042ed46058c0a 0x28a62c785d88cdf 0x1362508c3031421) (w 0x1c7a26cc1cd09c6 0x1dc29f4a2b8cca 0xbf41c44a2d80ea 0x28c62a4853a945f)) (q (w 0x179a519c23504d1 0x178a51ac58d069a 0x10a43dc4a378a92 0x28ee17e87a89473) (w 0x21e251eca090e85 0x1d0a51fc84905fa 0x16342f34a418852 0x26cc19a4a438956))) (q (q (w 0x291610a82689367 0xe42523c2a7066d 0x14642b64a498626 0x293621488b89497) (w 0x1a9a527c4650bd1 0x294634186a78e36 0x179a529c50d0b7d 0x15cc3dc4a5586da)) (q (w 0x203413a874c94af 0x296e125827714b3 0xb8252cc27914b1 0xc0c42c4a5d83b6) (w 0x29861e8850294bf 0x15b42b882210a59 0x29961f383c694c7 0x285a501ca030d75)))) (q (q (q (w 0x16bc2e44a178a82 0x29a624385ba94cf 0x9b2535c2210b9d 0x1d6c00d4a6d846e) (w 0x282c341475b8ece 0x6a505c3b3000e 0x87419541d583aa 0xd2a537c3950726)) (q (w 0x11842f14a718566 0x29d6302833694e7 0x132a4d4c9a909a1 0xbc2264c4c90782) (w 0x85c0ec44cb8566 0x29de15982ed05e2 0x173253cc4650b09 0x1ce253dc5c9044a))) (q (q (w 0x204a53ec7f9011a 0x17dc0e94a7f8bce 0x2a064b8846e8bef 0x604541c8eb09a1) (w 0x2a1e07b8180950b 0x162a544c35b0671 0x140426c4a8b8566 0x2a3e391862a951b)) (q (w 0x66419b89550305 0xc3c08d4a9186aa 0x135c2c24a93808a 0x2a5e4aa8338952b) (w 0x762498c93105bd 0xd8c1c24a9994f6 0x25864b083849537 0x15ca54ec2930add))))))) (q (q (q (q (q (q (w 0x6c41c94a9f8a2e 0x1aee54786ba9543 0x2a3e0a684a7119e 0x1a0c38d869707e5) (w 0xfec03186838766 0x10d42178a0a8d2f 0x16fc13789f09547 0x602552c30d0712)) (q (w 0x12044b94aa7827a 0x129a554ca8701ee 0x29141364aab8962 0x12944a884d0948b) (w 0x17ec33a869e955b 0x161a557c00707e6 0xfdc29f4ab18566 0xae255ac4d71567))) (q (q (w 0x135c55a858b0472 0x1aca55ac0110f86 0xd341a4496992d2 0x25e64bc82de956f) (w 0x15244094ab98302 0x134255ec80d1577 0x107a357c6af11ca 0x272e4e588e5810e)) (q (w 0xb8a55fc097083d 0x2b06368865f09ee 0x2af2561c1070d9e 0x2b0c26884290962) (w 0x65c4e58abf0e6e 0x2a6423a84950eba 0x1f0c2d185890542 0x41c402880b1012)))) (q (q (q (w 0x61255ec8030f46 0x2b1e2378ac592e2 0x108c20f8aa3010e 0xf3455f87371593) (w 0x1f043ff89cb0796 0x20144058059100e 0x2b2e40187a3020e 0x2b2c0cd8abf0e6d)) (q (w 0x20143d18abd13da 0x2ad43fc880107ae 0x2af61eb841e956b 0x41c4b9c9730301) (w 0x2b3611c8a709597 0x7c4567c51b0a09 0x16940ec855115a3 0x20243e184d70b0a))) (q (q (w 0xf345644ad38782 0x2aa439b83cb8796 0x1d7407b8abf032e 0x168c54c8475092a) (w 0x201c3e187c10ffe 0x1e8c40580591012 0x8c419d43cd900a 0x249c2ed82ad06b2)) (q (w 0x1b3c368866d0e4e 0x152440984b109a2 0x1b1c3238655118a 0x41407f80070bf2) (w 0x5342a087c10ffe 0x191c1e589ca8c8f 0x1f043ff8abf0e6e 0x20144058059100e))))) (q (q (q (q (w 0xa441cb43cb8f46 0x1ff418a864783b2 0x66c0ce875d0e6e 0x27b41e58189032e) (w 0x20140a683cd1022 0x15d440487c30f46 0x2b343fd880305a6 0xf3610a81fe8797)) (q (w 0x2b4c40083d70795 0x1c420f43cb956a 0x2b4c40083d70796 0x5e43c043cb956a) (w 0x17542eb84b5069a 0xf2e1fb83ca87af 0x2a1c5548ac10c61 0xa843d1814d032e))) (q (q (w 0x1d7407d88051016 0x135c2c48a99092a 0x202440185a30b0a 0x162448f87fb0f86) (w 0x18c640083cb0b46 0x247c2c585330695 0x12c455d88c48d9f 0x18a439586c909a2)) (q (w 0x257c3234629919e 0x6743ae87370ffa 0x18a40c481970336 0x1e8c402810713da) (w 0x191e40188090f86 0x1b3e40086cf0ff6 0x64439186cb09a1 0x253c2ea87810e42)))) (q (q (q (w 0x20143fd89ed0962 0x20043e186470f46 0x16342d288130a82 0x6c36780d90b12) (w 0x18c43e188010796 0x1b3e48f823a8c63 0x15ca493c58b0a7e 0x203428682eb079a)) (q (w 0x16ec47485b705e6 0x175439087230e22 0x20444f6880b0962 0x168c2d28813100a) (w 0x1fe415a85890b1a 0x150449384d70c62 0x1f0c40083cb0036 0x17544ac8aaa879b))) (q (q (w 0x1e8c40284b1029a 0x169448f88130ff6 0x14c42c2858b0b1a 0x20041e583cd07e2) (w 0x18a43fd43cb8a82 0xdbc3c043cd8f46 0x12c425988130c53 0x2b0c395899c8c63)) (q (w 0x18c453f48e98d92 0x23a426889278962 0x65c1e682b30ff2 0x202c15087a301ee) (w 0x125422f88050eba 0x16244018a9908ea 0x253e40487c30b46 0x6744cec2f312c1)))))) (q (q (q (q (q (w 0xdac0f787fd05d6 0x16341a6815503b2 0x14cc2c483450696 0x20243e18a8b0566) (w 0x272e3d1800b0012 0x11c43ae80ed0261 0xbcc2778189032e 0x1ab42db85bb09a2)) (q (w 0x1c8439187110d96 0x11a440984b10baa 0x29fe2c684610b4a 0x2ad60f7831905dd) (w 0x3dc3ae8abb83b2 0x20243e183cd01da 0x43455d43cd8f46 0x272c1e681970eba))) (q (q (w 0xf363d188090f86 0x1342493c4ab124d 0x2a82474c10711d2 0x1e044af89cb86d6) (w 0x6740c8875d0ffa 0xa8449388e9032e 0x191c3fd8a7f0b12 0x20144f683cd0ff2)) (q (w 0x20243e188030f46 0xf36408880b0a82 0x2a82323c68d0765 0x253c1e6468d86e2) (w 0x7cc56743cd8796 0x16142d281d90aa2 0xf2c1e683c109ae 0x19621e5c8090f86)))) (q (q (q (w 0xf3616f84d111de 0x61232cc94d0bb5 0x24f42ea48ef810e 0x253e36886b2924f) (w 0x8ea53fc239123d 0xe5a55dc2b90022 0x19fc54d495f92be 0x1a043304abf8da6)) (q (w 0x2b0618e85cc8cc3 0xcda561c14d14e9 0x8941cb4ac986b6 0x176a569c2930ae6) (w 0xb8a56ac7230e42 0x11d42684ad78cc2 0xbb401e81fe95b3 0x152c4624adb85d6))) (q (q (w 0x202440083cb078e 0x7c453f8aba95bb 0x147c28185050082 0x162c29f81d90b62) (w 0x153456e84d70b0a 0x1f0c1e583c7081a 0x6021e5c8011012 0x29dc3fc4abb820e)) (q (w 0x6741ca87fc94ef 0x1b1c3844add8312 0x2b7e1d9859d0d16 0x257a570c21d05dd) (w 0x1ff439b875d052e 0x6240ce819b032e 0x11ba4afc8090f86 0x1f0c54c4ae392de))))) (q (q (q (q (w 0x152c1e3845b08ae 0xf2c4048801118a 0x3b40838a7695cb 0x1fec39586ab08de) (w 0x2ab4268814d0d92 0x257c2588ae513da 0x10b43e187a3100a 0x231440185491026)) (q (w 0x173a53bc3cb1012 0x2b9628f8505042e 0x1412573c4d703b2 0x2bae28f8ae983e2) (w 0x16841e384571531 0x2d439b4a998a9a 0x1b2c26884290312 0x12c42ea87210e46))) (q (q (w 0x1a1e34383b28e43 0x141410c82150e41 0x7641e3851f082a 0x135c2a0858d08b6) (w 0xf2c54c881314ee 0x1c863e188091002 0x37421e83c10aa1 0x29dc26b87210b0e)) (q (w 0x20041e58a99101a 0x2b9a390c7c31012 0x202453b872108ea 0x142a390c8050f86) (w 0x23f42854a9987aa 0x16341eb48fd8a06 0x37406888130b0e 0x1534208841501b6)))) (q (q (q (w 0x200440483c7087a 0x29dc26b83cb0a82 0x1fec0a6833881a3 0x1e8c29f8a7f0456) (w 0x135c400841707aa 0x161c2a885e7069a 0x3441e0845b08b2 0x1cac368871f0cda)) (q (w 0x27b423686ab0d66 0xf241e5842d1006 0x29dc26b872111fa 0x1722068c8051012) (w 0xb400343d78a2e 0x1aac2f9846d08de 0x51c379872b0e1a 0x2ab42ac86c90296))) (q (q (w 0x12c44f6895f09a2 0x200c1eb87a3100a 0x204c1e3845708b6 0x3442ad85490a96) (w 0x200440487c10ffe 0x29dc27583cb085a 0xf2e2d085e281a3 0x1762355c21b0a55)) (q (w 0x53425346b38b1a 0x1a2e34583b28de7 0x762390c5b10b09 0x344462856d0a46) (w 0x2412395c7c31012 0x18a43fd4a77863a 0x298a314c14d027e 0x231440480d10e56)))))))) (q (q (q (q (q (q (q (w 0x294652883b28e57 0x1afa573c3870ff9 0x41c16f46bf8da2 0x2afe55f84d095db) (w 0x15ba577c36b068d 0xf543674af18a1a 0x2bce19e823a8d9f 0x16da57ac3f5078d)) (q (w 0x1b3c47e4af78a1a 0x1e440088090f86 0x140c28d81d880f3 0x1f0c2d18079082e) (w 0x16142c589b71012 0x1cac06884d70a72 0x14e4404880115ea 0x1e639580d109ae))) (q (q (w 0xd2a367c5170ad9 0xf4175472b8272 0xea426c47c385da 0x2be606780ea89b3) (w 0xaf2546c3a31519 0x71c0fe42bd8396 0x16a627485a883fb 0x16b221ec3a70879)) (q (w 0x13a42d745ad89d2 0xaee0e582ba8b5f 0x10ea11dc1c90475 0xe9c21f443b874e) (w 0x8060e38200887f 0x16aa27fc4e509fd 0x72c15c45ab89d2 0x16c627485b08573)))) (q (q (q (w 0x14aa294c4e50a51 0x1394297452b89ca 0x154627385508a5f 0x2962296c4e50a59) (w 0x72c5794a5986f6 0x8c60e0823095e7 0x167228ac4dd0a29 0xe741f9459d89c2)) (q (w 0x167e270859e87e7 0xaba2cdc4e10b35 0x70c15642af8386 0xaae0e182aa855b) (w 0x151a0f1c1bf03c5 0xe7c21b454789be 0x79e0df81e6886f 0xf3a0f2c1bf03c9))) (q (q (w 0x71426a43cf8736 0x135626e8998838b 0x265a4ccc10d1569 0x70c490498d931a) (w 0x265e1ce8aae9243 0x233a551c39f1545 0x17e40034aaf8326 0x17ee2fd80068bf3)) (q (w 0x1a2f8c5f1000d 0x17d400345f38be6 0x17d631a81d2800f 0x74a31ac63703a5) (w 0x18ec0e946378c72 0x74e31e81d28c73 0xeca31dc6850765 0x1bc42ac43b38d12))))) (q (q (q (q (w 0x1a1637b85588c7b 0x18922acc6ef0ab1 0x1c5430f46258e46 0x185637c86148c3f) (w 0x189a310c6d10c41 0x1a0431146278da2 0x1a0638d86d48c47 0x1902344c71b0d1d)) (q (w 0x1c6c2ac46418e36 0x1a3e38e86d68ab3 0x17c234cc71d0d31 0x1c7431a45f18e3a) (w 0x18ee38e863a8c6b 0x17ca368c70d0db1 0x1c3431b45f38e1a 0x1a1e38686868c6f))) (q (q (w 0x1a72305c6f50c15 0x1bd4003469d8dea 0x18e637a8638800f 0x18321d9c6f50765) (w 0x1b1c349460d8d8e 0x1a9636386a48d27 0x17e235bc6c70d6d 0x1b1c34545f98d8e)) (q (w 0x186e33a861a8d17 0x195a324c6750c91 0x19d42fd46578cea 0x71e0e3801a8bf7) (w 0x6a0e6c1cd0035 0x72400d41bd837a 0x72e0e5801a8393 0x6a33ac7d50035)))) (q (q (q (w 0x1e8400d46c78fc2 0x1b5e3f3801a8dab 0x6a36cc7ef0035 0x1dfc00d46ef8fd6) (w 0x1bd63f9801a8de3 0x76200dc7350035 0x4c0ec400d801a 0x5e00b81d88027)) (q (w 0x7120ecc7d703b1 0x19320e2c4db0742 0x86c27f44db90d2 0x7361d481cc89ff) (w 0x19d20dec7d30379 0x219c363464d8732 0x76643481d88ceb 0x1b5a363c7ad0da9))) (q (q (w 0x21d436c46d590da 0x1b6643886ee8daf 0x1bd2377c78b0de1 0x1d0400d46f190f2) (w 0x1bd61b689928037 0x1a2a37bc1971551 0xcda23cc48308f2 0x50c56446f98cce)) (q (w 0x4c00681ca8e1b 0x1c6e0a68a868e2b 0x60a38ec3530709 0x17e432a47238d76) (w 0x16ec4bb846e8e6b 0x1dfe23c81d28e83 0x16fa37cc6f90c55 0x4fc55d478b91b2)))))) (q (q (q (q (q (w 0x1f4e22c8a788f43 0x1f562c3845b0b15 0x4143ebc0ff0bf5 0xd842fe47e1830a) (w 0x1fae32c83868fcf 0x1b723f7c0dd0879 0x236c2df47f38bf6 0x9bc28688678712)) (q (w 0x276a43ac5710ada 0x264e0098017001a 0x283253cc42d0b11 0x4fc5434aa98616) (w 0x23ee15088fa956b 0x15cc2a0826f0fd5 0x2b8a3f5c5170ada 0x17a2564c62d090e))) (q (q (w 0x41c4ec4ae386da 0x15e44a185d495f7 0x2bfe2a085d495fb 0x11ba580c9590949) (w 0x121c07b84a51376 0x3ec3a04b038866 0x2c1617983928e83 0x176a583c6bb0949)) (q (w 0x2c042ec49f993f2 0x2c262bb84a49603 0x2ae2585c5d90e1a 0xdbc2f34b0d854e) (w 0x2b2607b8ac8961f 0x71a588c0fb08dd 0xa8448b4b138072 0x1d061818740962b)))) (q (q (q (w 0x15e22ffc5ff0b75 0x1a2c3724b178b1a 0x3dc0c98ac69633 0x3dc2374b1b890e) (w 0xe1451a85ba963b 0x1ad44ba867f0e1e 0x151c34586ea963f 0x18d437185149643)) (q (w 0x1fce3f981c48c6b 0x2c8e23684f50af1 0x2c9616f85770b75 0x231c46c86771549) (w 0x150c4794b278c5a 0x4e40c045438a8a 0x2ca609c8aba8a8b 0xbcc595c58d0b99))) (q (q (w 0x12d40a18b0a965b 0x4fc25a84a49617 0x4e41508346965f 0x2cce2d685e29663) (w 0x298a205c40b0a71 0x20244c94b3589ae 0x2cde28d856c9327 0x10da59cc1a71351)) (q (w 0x18c42f44a5194a2 0x76c28246318956 0x2cf610885149677 0x2cfe26084c3078d) (w 0x13ec2b64b418bd2 0x12841f885391687 0x18a45a08780968b 0x2d1e4048801027e))))) (q (q (q (q (w 0x12825a4c42d0941 0x135c216853907e2 0x117c5394b4b80f2 0x141410a857294e7) (w 0x6ac1c24b4d8a36 0x17641248546969f 0x1ba42a34b518baa 0x28662868a188dd3)) (q (w 0xe525a9c5b70baa 0x7142bd4b55852e 0x2d661b887fc96af 0x1ff25adc36103a5) (w 0xa5c2b94b5d8712 0x2d8626b872096bf 0x16725b1c4d70a71 0x2d962db85bf0596))) (q (q (w 0x1e8a5b3c1f105dd 0x2da6550875d01ee 0x16ea5b5c30b03a5 0xaaa59ec5b7167a) (w 0x6cc1ca42d785ae 0x2dbe148899296db 0xd842eb8245070d 0x2dce14b839696e3)) (q (w 0x2dd62ec893d09a1 0xe145bbc94709a1 0x2d841de807896f3 0x1bac5a84b619012) (w 0x190c0f24b518d16 0x3441dd855096f7 0xfa42824b7d96c6 0xdb41a44b7f8a16)))) (q (q (q (w 0x2dee2fc8b7a9703 0x78a59cc3531671 0xfac49941e38c82 0x2e160a983489707) (w 0xfc45a44b878472 0x15b25a4cb7d16c2 0x23645a94aff95fe 0x7142bc4b53930a)) (q (w 0x2e2e15982ea9713 0x3aa482c2f31209 0x32e09a81370196 0x8c25c6c54910e9) (w 0x152436746458c8a 0x2e4618b8390971f 0x1414281804103f9 0x2e5615e82f09727))) (q (q (w 0x14e25cbc4750b99 0x14841e34b998a96 0x2e7628e85029737 0x2e7e24b8495078d) (w 0x2e861918b6f072d 0x299a5d1c323072d 0x299e28b83d708ca 0x2e962f4854d078d)) (q (w 0xe125d3c3230b9d 0xd541c34ba986aa 0xd2406c82ba9757 0x8742b94bad868a) (w 0xbc25d8c993175f 0x71458b4bb38562 0x2ed618d85ce962f 0xd544d44bb78a3e))))))) (q (q (q (q (q (q (w 0xfc435c84a09773 0x2ef65728b929777 0x6025dfc3550fd5 0xacc1a34bc181ea) (w 0x12c438f8afe9787 0x2f165d885ce95ff 0x1fbe2c287ef0b0d 0x14aa585c35b1615)) (q (w 0xec41e7452b8442 0x3042fd89970d2a 0x129401680650763 0x2f1e237846d0942) (w 0x276a5e4c20511e5 0x14e24edc09b012e 0x145c0ff4bcb89b2 0xb142cf41ff8a46))) (q (q (w 0xf1a5e6c5790afe 0x164c57e4bcf8b4e 0x7142ae84250d0e 0x1a6c34c86d10c7a) (w 0x12941fd806507e6 0x164e3ff88070942 0x1a66179832316b9 0x15942ea858d0b9a)) (q (w 0x1a3c58b469b8aba 0x13ac406863d07ae 0x2bf60e28bcc8da3 0xecc34587070db6) (w 0x11bc01683b0962f 0x17f21d8c06508da 0xe141c4836104fe 0x10ac17983230ffa)))) (q (q (q (w 0x16342ca86a10b9a 0x201c5a886470c76 0x264a5aec7c10ffe 0x17542c68bcd94f6) (w 0x2c425aecb5d080a 0xc745de4b118902 0xb41e74bd18b9e 0x2f1a5e9c46f08da)) (q (w 0x2bdc57f4bc78866 0x1b2c5a986cc95ef 0x17542028b5095ff 0x2e0c539849896a3) (w 0x1c3c57b4b538a92 0x25d44fb8b2295ef 0x2f56219858f15ee 0x18f44fb868f1711))) (q (q (w 0x156c2c78bd515ee 0x13ac5e5463d8866 0xfd45cc468f87e2 0x2e260db839695ef) (w 0x1a42473c8e709a1 0xa042fe46918c76 0x1c4c2db427d84fa 0x163c2ae85610baa)) (q (w 0x2e662bb82de8503 0x2f2a5eac1070309 0x1a3c2504bcb87e2 0x1ae44ba8433178e) (w 0x2d665ac87808d1f 0xe4a5a5c0d11695 0x1c242cd4bd78366 0xc8c5504bd98d16))))) (q (q (q (q (w 0x238c1e88b4a97b7 0x14342844bdd8a1a 0x10b428e807897bf 0x2f625f0c4a111c6) (w 0x176c2ea82cf089a 0x2f8e5418918859f 0x15245c18a73078d 0xeec1e0849897cb)) (q (w 0x2f9e28d8a9c8933 0x298626b851914c1 0x11c25f4c5490ae1 0x1ae45e34beb8792) (w 0x2f1e26886c912ea 0x1ae433f871f0d35 0x12925f6c4a10d82 0x2edc4c947238e46))) (q (q (w 0x13ac5e3847513da 0x2fbe40187ff0f82 0x1ab433f89850d35 0x26e42c9469b8d6a) (w 0x107c04381850c56 0x41c34d84730792 0x2fb41f88bef0ff2 0x11d44f684810eba)) (q (w 0x1f043ff84eb178e 0x164e40184330f46 0x231234dc14b0d05 0x203c40988050b26) (w 0x27b41404593901a 0x2e843fe4bef9022 0x66c0ce875d0e6e 0x2fbc2c98189032e)))) (q (q (q (w 0x204c3d18805101a 0x194c1554593901e 0x41c2ca80070afe 0x15042ea802d09ea) (w 0x1a3c4c2846d08de 0x1b24365897513ee 0x2f1c0a3814b029a 0xaae2198aad09a2)) (q (w 0x52c2cac3fb132d 0x60c250810501fe 0x2fbe46386b9030a 0x156c33b871f16b9) (w 0x2fbc34b84a096bb 0x201c5ae86978d72 0x11f423b84810eba 0x1ffc3e082ab08ea))) (q (q (w 0x204c40788030866 0x2d762c988050f46 0x18f25f7c51717a1 0x20145ae881113da) (w 0x164c401880f1026 0x1e8c402859312be 0xfc420b8be08b27 0x1b2435c88c516fa)) (q (w 0x10b403c463d89a2 0x2f441f8851d17da 0x203440984d716fa 0x11d4240875d118a) (w 0x2d2231ec8030c7a 0x1b245aec8c50d72 0x18f631e89ed09a2 0x172a530ca611695)))))) (q (q (q (q (q (w 0x15042ea858d1762 0x261403c85210ada 0x29dc3ae4b4b8d96 0x41c07b87fb0ff2) (w 0x2ab4237814d01da 0x1b244ba8b4b085a 0x2fba53bc81309a2 0xfec34d4b4b89ae)) (q (w 0xf1a34dc4a1094a 0x168c2c08b7d95ee 0x1a5c33b86990b9a 0x344216857104de) (w 0x1d745e2852100f2 0x11d423e84770902 0x201c404880114ee 0x1e8c40187c10ffe))) (q (q (w 0x1a5e40285930c7a 0x18c11f85f30c89 0x129c19d8337020a 0x1fec48c814d119e) (w 0xa8447487f90566 0x10d457f858d0b12 0x18cc3e087ff085a 0x298440586d30c0a)) (q (w 0x191626886c90d72 0x1fec3fc89050b7d 0x534076810709de 0x1914556846f08da) (w 0x1ae44ba8a611016 0x134436688d90d92 0x18f434b881113da 0x204c3d18803100a)))) (q (q (q (w 0x2d24462463d8b26 0x10b45b088c48c8b 0x1ab44dc86448d2f 0x1fee2ae85da8c8b) (w 0x1fe418a8b69069a 0x1a5c322846f020e 0x1d744098b5d0e3e 0x1e040ce87fd032e)) (q (w 0x2b72322c80d0322 0x1ff40cd873716de 0x257c3224697833a 0x1cdc3fe8ba113da) (w 0x65c0cd819d0eba 0x20142c9863d0312 0x2f1a2c9c7a31006 0x154c58b463d8aa6))) (q (q (w 0x108434d86bd0dfe 0x201c31e847d08ee 0x10cc2e887c10ffe 0x18f2322c5b3101a) (w 0x1ffc406864513da 0x1b22322c8030f82 0x2f2a347c4d10d1e 0x1ae44fb84a10da2)) (q (w 0x2f3c2e6469b901e 0x9bc26c869915ee 0x24cc2b885170a42 0x2024400869b0cee) (w 0x1d744f685490ab6 0x152434784750902 0x203c21987c10ffe 0x1a2c384469b9006))))) (q (q (q (q (w 0x203c34d86448da3 0xec425046458f46 0x135c2c2842d155a 0x1ae44ba88c50aa6) (w 0x16841d8c4d10d92 0x1a6e40687c10ffe 0x23142c68bdd0b6d 0x20343e087ff0762)) (q (w 0x1b3446c86c90d72 0x200c34d881109a2 0x16845e643b18c8a 0x19141d8847513da) (w 0x1e21d8c8050b26 0x2e0c53982b5087a 0x3b418e85cd05da 0x2a1c0c087f90eba))) (q (q (w 0x16842f286291576 0x264a314c5491006 0x14e234dc9330a4a 0x10b425183f1166a) (w 0x18a434d8079168e 0x1b4c36486330d72 0x15243d1880909a2 0x164c40286450762)) (q (w 0x9bc33b86988947 0x1d742b885cd118e 0x27b424085a10c52 0x200c2a484a308ea) (w 0x20142c986450f46 0x2d6434b43b18762 0x164c1d8819d0322 0x12c41d8c8050f46)))) (q (q (q (w 0x2a62251c813100a 0xf54284459383f6 0x854284462983f6 0x1a5e1fb823a8c8b) (w 0x18c434cc5390a76 0x136446286318a92 0xec426688048d37 0x26443448bd28f83)) (q (w 0xd341b88ae69017 0x257e2c685e711d3 0x202c530c94f0e01 0x16342be4a77962e) (w 0x15e42b2895e9533 0x1ab40e2867f0dfa 0x264440586810d6a 0x1ffc403880d084a))) (q (q (w 0x1e0425684af0956 0x10cc40283b10966 0x13ac251880f1006 0x19fc13788e892bf) (w 0x15e428d87030ade 0x134c2f4858d1326 0x257c3188549146e 0xec425987810956)) (q (w 0x203c4018433100a 0xec4251869b0946 0x153c599469b900a 0xc942e748e98782) (w 0x133434d495f8a3e 0x2e7234dc3b1100a 0x8540fe4add87a2 0x140c10d899295cf))))))))) (q (q (q (q (q (q (q (q (w 0x135c03c83d116fe 0xf2c56e80d095ff 0x15845b240d189ae 0x1a2c4ba87090e1e) (w 0x1494499480b9016 0x28dc2c0899300f2 0x202a03cc4ab0c62 0x3442168811084a)) (q (w 0x1ffc40384eb15fe 0x12bc2ba85d10956 0x1a6c03c880d095a 0x231440283b10946) (w 0x128c34d80791006 0x298a03cc8050762 0x3461e3854f0796 0xec426787c100f1))) (q (q (w 0x10cc2374079900a 0x128e219846c8763 0x2b1a267c58f12c1 0x11ca292c0f70866) (w 0xce22a7c4a11376 0x3d4498458192a6 0x1a6e28b85028c63 0x2aea3e0c3210b9d)) (q (w 0x11842d74807960e 0x2dd2406c5cb1017 0x161a408c4bb034a 0x103c0414a6389ae) (w 0x23f626b88fc881f 0x2bfe01e80d7038d 0x2c5e39c8429103d 0x1e0a59ac2390691)))) (q (q (q (w 0x12c4259882d06de 0x2d262148738968f 0x26a25acc4b11771 0x12ec55f4b5d84de) (w 0x2d862c48828957f 0x2da61b184bb1351 0xd2a5b7c30d1055 0xa0c4134b9d846a)) (q (w 0x2ec626b853e9743 0x9a25dcc35b0bb5 0x185c0704bc58456 0x144c2a14bcb8bda) (w 0x163c5b045138a22 0x2d244134b618b1a 0x8e41a54bcd903e 0x12441868b7897a3))) (q (q (w 0x5140a485fa97bb 0xc1c1ae8384828b 0xe1416585d88293 0x9cc2fa42cb86ba) (w 0x24ac5d54be184e2 0x52c2fc492b86aa 0x12cc59c4bed828e 0xd3c18283849673)) (q (w 0x9c413981d2860b 0x5c00987c697e3 0x2745a44bf39046 0x29da5a4c5550ff2) (w 0x10cc25684af0b66 0x107c298881d1666 0x12ac41088191692 0x140c414882d0aa6))))) (q (q (q (q (w 0x209c2a9882511c6 0x11d4258882d1706 0xf9c1f583d9077a 0xe41308ae694ef) (w 0x15cc5a4882695cf 0x2b9e412850915ce 0x205c3fc828b0165 0x66c0ce85550e72)) (q (w 0x15b434788270312 0x107c29887a5103a 0x2064471882915ce 0x29dc1f684750f8a) (w 0x20941f383eb0a06 0x60c1f888e48d1f 0x8d41a481391556 0x1b2440a86330d72))) (q (q (w 0x13441a683550da6 0xa3440b819d1352 0x20b42b987a504de 0x155c41387f91266) (w 0x11d453b868f0aa6 0x1a3e40f83e707d6 0x2fca472c4b31559 0xe5c18f8a77801a)) (q (w 0x1d7c39c8817052e 0x208c0cb819b033a 0x20741558ae78312 0x206440f84b10f4a) (w 0x2cce41484750f8a 0x170c26c840b146d 0x2f945a9840b8a2e 0x2ccc41689330a92)))) (q (q (q (w 0x2f92599c8231036 0x102e49985490816 0x2d4e23084570b09 0x8025c1c21b04cd) (w 0x14dc522826d001a 0xf1c23084570b0a 0x208c40d841b07ea 0x20942ab87f90d1e)) (q (w 0x12c45f1881497e7 0x2f942c4882d123e 0x206c1e0846108ae 0x14f25f1c4751046) (w 0xf1c2a5857104be 0x21c04f80a117c6 0x207c5738bf3083e 0x20942ab87f90f4a))) (q (q (w 0x2ccc34788231036 0x135c5a98b7c97c7 0x206c5998be316fb 0x1fba599c68f1046) (w 0x135c47e8b530b86 0x27458b48fd91c6 0x15543fc83f5083e 0x2d265a4881e962f)) (q (w 0x29cc29a8a4514ed 0x2f8e41184b1105a 0xa2c059812d072d 0x65c40b87390ebe) (w 0x18f40c4819d0336 0x20745a4841f17c6 0x1f1440c87a5103e 0x2c5c1e385550ff2)))))) (q (q (q (q (q (w 0x154c41288fd1052 0x206c411868f08ea 0xd22096cb33104e 0x136429f463d846a) (w 0x2c5e26b8b5291fb 0x10f2599c5550ff1 0x8041364b4988ae 0x140429f4be3948a)) (q (w 0x2af411b812d04da 0x27c40d80090d1e 0x102c4744bf387ee 0x12ac258882d17ca) (w 0x208c40d8829178e 0x2df423a87c51032 0x206c3d2881f15ce 0x1554413868f1046))) (q (q (w 0x1fe42ab8825103a 0x130c068440b97e6 0x2ce44958783105a 0x205c40f891d029a) (w 0x8ac137828d051e 0x14f42b887a5102a 0x2bdc2a584d9135e 0x154c2ab88270ff2)) (q (w 0xf04411881b104a 0x152c5a140d187ea 0x17ac41648e995ee 0xd3425584b10b1a) (w 0x1bf419c84a50af2 0x1ad435686051372 0x207c0a684a30866 0x134c414822b102a)))) (q (q (q (w 0x14e45b1853d135e 0x17ae3d2881d0792 0x14cc280841d04d9 0x128c21989bc8a03) (w 0x14140f68016937b 0x26f441487ef0b86 0x207c24c814d0962 0xf041e484751046)) (q (w 0x4b41ea87c7103a 0x14fc11a88150816 0x17ac2a6882d0a02 0x15543fc83f50f4a) (w 0x1a3c06888e9104e 0x17aa068c12d08ea 0x207c25884a107e2 0x128c35689b90866))) (q (q (w 0x20b409683c908ea 0x1a3c06883c714e6 0x2d1224cc81b1046 0x1554413881f0962) (w 0x26e421984990ff2 0xf2423a84a30d5a 0xf1c539882d025a 0x206c411868f01a2)) (q (w 0x136420b85388933 0x126609688290932 0x207c57384b10555 0x20a423a87c51032) (w 0x3442e88551103a 0x12fa155c81d0932 0x41436288cf033a 0x19c1f989970d3a))))) (q (q (q (q (w 0x26f4254833907fa 0xdc440a8817029a 0x10cc3e2815906de 0x26e435a86050c66) (w 0xd3441684a30d5a 0x26f4259881e8933 0x2dc24c8783027e 0x154c41283d50f8e)) (q (w 0x20b45f285e7104e 0xf2423a881d0556 0x117c220840b025a 0x1a3c06883c708c2) (w 0x1e94414881b1046 0x12c457384d08557 0x91406489208883 0x2ab42ed83850416))) (q (q (w 0x5341aa8bab066e 0xe1a24cc4b10596 0x20aa280c5db142e 0xe4417985c70b7e) (w 0x14342a085db069a 0x11d414685730ae2 0xec020826c8b8f 0xd3411a8345123e)) (q (w 0x205c24c8501102a 0x208440d8ae70b8e 0x19fc2588575025a 0x1b2c4c286d30c0a) (w 0x11d422086cd11b2 0x209c5f2882d0816 0x20942ab87f90aa6 0x1a3c1e382ab162e)))) (q (q (q (w 0x1e94068881b1046 0x3dc4e4403b903e 0x4b625885d481a3 0x15c2155c1ed0a09) (w 0x12ac268440b8a96 0x13444a884a08883 0x12a44dd846c8933 0x171e3688b648a03)) (q (w 0xe5a2f5c82314ed 0x1a76148868f863e 0x9aa362c2b7068d 0x3340bd46d1813a) (w 0x86c10048e982ee 0x25462a88b629243 0xd124e4c1ed04cd 0x134250bc34901b2))) (q (q (w 0x20c0b94a778d92 0x2d0e28b850895cf 0xe1a5a2c13f0305 0x6943bd4b7d869a) (w 0x2eae153857a834b 0x2fce3988a390f61 0xbcc2bc8a0505c1 0x2fd62e485cf0b1a)) (q (w 0x142c28681db0c0d 0x3540e54bf78a06 0x2fee15c858a97f3 0x9b25fec1f705dd) (w 0x7f25ffc1c9038e 0x3006281850b0436 0x131a601c23b0a7d 0x179c2f28c058822))))))) (q (q (q (q (q (q (w 0x15f2603c587067e 0x150429e4c09854e 0x30364f388aa9817 0x228a607c2a705b9) (w 0x1f8c16e4c118ada 0x2cb42ec4c138cee 0x30561158c0a965b 0x1412389c7130bad)) (q (w 0x12442ff4c178a2e 0x11842e545ff8b1e 0x2e4c5de82171833 0xd844794c1b8a0a) (w 0x307e290856c983b 0x2d4c610c5a10fdd 0x172427287149847 0xe9c06e8c2314f6))) (q (q (w 0x308e2d085870b0a 0x309629d840d0a7d 0x11ba613c2351189 0x66c39e4c29820e) (w 0x1fba615c84d0f52 0x12ec2684c2d96a6 0x30c62aa8854985f 0x161c06e8a7b0e29)) (q (w 0x30b42e484e5074e 0x41c4984c338b0a 0x30942a8853a986b 0x1d3c1458856986f) (w 0x4c00686d69873 0xa140064c3b914e 0x30fe1428714987b 0x20ec009800d0f95)))) (q (q (q (w 0x7240e382669883 0x310e0ec8013001a 0x9a413380711625 0x31162198aac9627) (w 0x722620c0171881 0x285c5894c4783b2 0x310e00b8c429893 0x310a624cc490691)) (q (w 0x4c3634c4b8f6a 0x1ed400b87b5001a 0x179423285ac989b 0x1c4c2dc4c4f8bd2) (w 0x314600b87ce8e27 0x3142629c4291099 0x3146428800d0026 0x31562c387d50b61))) (q (q (w 0xc9a62bc8e70b75 0x10a62cc21705ca 0x314c39e4c5b87aa 0x317626b850a98a7) (w 0x215262fc4d70a09 0x85c1334c618852 0xf242854c63843a 0x319e22c843c98cb)) (q (w 0x16ae2d58a4f0b59 0x293e25884b30f39 0x31a641b84b30f09 0x20b2635c5490add) (w 0x10a43a74c6d8962 0x1d3a638c8b918df 0x1792639c7530b1e 0x1abc1d84c758b42))))) (q (q (q (q (w 0x31de4c2866e8d5f 0x31e604e80510165 0x20a63dc285002d 0x104e0b881750826) (w 0xd22630cc610e79 0x8d429f425f84be 0x29e62c68a7898fb 0x27ba63fcc631885)) (q (w 0x8d463149ef949e 0x320e19083969903 0x64005891f18a9 0x2641324c858022) (w 0xe0a643c28703d6 0xf41354c139826 0x322e5fc8c89806e 0x3132646c2ef05d6))) (q (q (w 0x155c3d14c8f8512 0x32460fd81f50f6e 0x172c2e683eb0d55 0xef435585ce9927) (w 0x325664985af08c2 0x325e04b809b0d8d 0xb5a64cc2951899 0xe4216bc2bf0186)) (q (w 0x145c2b74c9b86da 0x327e2918bae993b 0x326a650c5231265 0x2ebc2e54ca38642) (w 0xa242b94ca58a46 0x32a61498c9a994f 0x31325d7cbaf0b9d 0x15242f24ca19942)))) (q (q (q (w 0x32b628b87b69957 0x238a657c4b109a1 0x3132658c3eb07ce 0x1ee42aa87a303da) (w 0x32d60088c029967 0x32de0f881ed0572 0x30b42e18cb30a09 0x1eb458b83c715ee)) (q (w 0x170e1e884d70f6a 0x170c26b8ae51899 0x30b628f85048b87 0x2d8c2a685b10fdd) (w 0x32ce26b83c107ea 0x13443bd818902e5 0x25d430286c90e1a 0x12c423f846d0d6a))) (q (q (w 0x1ee265cc7bf0f62 0x32f62a48cbb8aaa 0x1b43d387a31972 0x14fc53f823700ea) (w 0x10e436383f716c6 0x1ebc3d6842d08ba 0x135c3ea82a10fa6 0x146c65b85048873)) (q (w 0x14fc4a88a7f189a 0x31324a8c4d70f5a 0x8841354b4d969a 0x313411d81ed0a0a) (w 0x247c5a68551136e 0x16944a8841907ee 0xf1c3ea84390b0a 0xf442e187bd1966)))))) (q (q (q (q (q (w 0x135c3da87ad07aa 0x121c3a044198792 0x142c10d8c4c8873 0x106620c88e309ae) (w 0x55a2d2c4ab0bd1 0x173c3de45c380ee 0x153a3a0c47508fe 0x27b440249518866)) (q (w 0x20ac243875e93db 0x1d6c24386f0969b 0x32de18b85ce9967 0x32e6448847f1819) (w 0x32fe23f84870ed5 0x32fc3bb84811131 0x21fc24887689983 0xa1418983969987))) (q (q (w 0x3304661888a998b 0x250e4a185d69983 0x331e3ba8481112d 0xaf2664c07304cd) (w 0x332e17782eb01aa 0x20a664ccc904d5 0xa4c6264ccd882a 0x334620c87ba999f)) (q (w 0x29842bf4cd38f6e 0x9aa530c4330762 0x2f0266ac2210436 0x173c6604bc18316) (w 0x26042684cd788ea 0x139424d85c899b3 0x336e1df84e9078a 0xe4a324c6490d3d)))) (q (q (q (w 0x1ec234fc32306d6 0x6b648e8731035a 0x17aa48ec3010b7d 0xf0424d4cdd8526) (w 0xe9c57f4cdf8776 0x1be037840e95ff 0x276a207c4e50d55 0x6b461546ab813a)) (q (w 0x30ae0da869c93b7 0x1a7a65fccbf1985 0x5c38a469f8362 0x2ad60c58ab48e2b) (w 0x2942390c9df0e41 0x13845ec4a51873e 0x1a0e1ce868297b3 0x2da2649c9e71925))) (q (q (w 0x137c2a14b69834e 0x144e26e85128a87 0x446088800b0225 0x2f72089c1d90e29) (w 0x184404947158356 0x20ec6204bdd8be6 0x330e0fa8b949883 0x2402670c3631401)) (q (w 0x310a480c4a30b1e 0x310c4c94ce399aa 0x1342672c57309ca 0x643e74ce7928a) (w 0x76c1354ce9802a 0xc4c4c94ceb810e 0x1394273856e99db 0x2c4e03a8b1299df))))) (q (q (q (q (w 0x14be2828b7f0a5d 0x2d8a3e9c7d30fdd 0x1b1a34bc9b70d2e 0x2ffa4dbc0a1013e) (w 0x30f40098cf1802e 0x1bc261ec28503b2 0x33ce0068013002e 0xec443f4cf59156)) (q (w 0x223267cc89719ef 0x33f64448cfb8b1e 0x9a4038800f0d8d 0x8d41a48c49142e) (w 0x239e47385be99ff 0x552195c9fb0655 0x25642ec49fb81a6 0x10540424959965e))) (q (q (w 0x33961258ce4810b 0x2b8a680c0d3068d 0xa4c5244d038a92 0x34161598c549493) (w 0x22ba683c03f021d 0x342645588a70b1e 0x1bc44ad858f1875 0x34240068013002e)) (q (w 0x4c00b81cc9a17 0x14ba686c4e3001a 0x5c0e34d0f83ee 0x19c631c86709a23) (w 0xc84689c2850721 0xd2403b81549a2b 0x3dc1d84d17942e 0x346e11a8c489a33)))) (q (q (q (w 0x34764f489070d8d 0x261468fc6b30b99 0x348e14782689a43 0x9b2692c1130695) (w 0xa440894d278132 0x34ae15983449a53 0xbb2696c03f05dd 0x34be1598b8b007a)) (q (w 0xf40f7811305d9 0x34ce13e86469a63 0xec269ac34d0689 0x4340994d37890e) (w 0xe401b82ee9a73 0xf4e1e9841e9a77 0x9b269ec2b30b5d 0x323c1334d3f83ea))) (q (q (w 0x350e0fb82ea9a83 0xbb417781f10225 0x351e19e83909a8b 0x17626a4c4bb0f61) (w 0x28a253cc4a514f2 0x32da6a5c4d1127a 0x15ca6a6c523101a 0x35461498d4f8a36)) (q (w 0x1e8c6a9c2851391 0x35563dc85551226 0x35546abc5530f6d 0x8d46a04d558f72) (w 0x146c3db85570f46 0x355414985730436 0x173a3d1cc4d065e 0x35562e58d419016)))))))) (q (q (q (q (q (q (q (w 0x354a6acc3210a3e 0x120c2db4d53846a 0x181a241c5430a26 0x144e181848701f6) (w 0x15ea303c2a705bd 0x318c68649439286 0x357618d8d0c9ab7 0x145c5de8c1b14c9)) (q (w 0xe1c4a68a2894cb 0x4c00b875a929b 0x2ef63b7800d0ede 0x306e18c81e905dd) (w 0x357e00b800d0391 0xbc4176821703b2 0x358e6868c549ac3 0x28c26b2c5171725))) (q (q (w 0x4c0068d678392 0x35a668681d9002e 0x359a6b5ccab09d2 0x15b26b3c1d91a1a) (w 0x346b6c4e509ce 0x359c6b680129adf 0x35b400b4d679ade 0xa4c50d4d679ace)) (q (w 0x172a6b9cd671ae3 0x155c36a4d758b42 0x35e61b685e49aef 0x35ee4c9828d19c9) (w 0x35f63b486311039 0x35fe08380f50ed1 0x1f7a6c0c5571169 0x1f7a6c1c6ef0966)))) (q (q (q (w 0x36160098017001a 0x5ec0ba806b0105 0x50c0a6877a9b0f 0x362e09f87849b13) (w 0x1d843d380f71069 0x1d7c07b881c9b1b 0x65c3a24d7f9afe 0x4c00d4d8f8326)) (q (w 0x36164488d849b23 0x4c00b800d0da9 0x5c61d4d93913e 0x23864708bc09b2b) (w 0x365e00a801902ad 0x1d144ed8275070d 0x41c1704d99909a 0x367609e8bc09b37))) (q (q (w 0x225433b8277070d 0x6541c24d9f918e 0x34c41774da185f6 0x369628f87c09b47) (w 0x2cba6d3ca4b167d 0x1e3c4ee81810d76 0x36a61c98aa10312 0x252c19c825505c1)) (q (w 0x36ae315862d0cce 0x2e7a6d6c5571125 0x145c2e786cf0a96 0x9d404689d89b5f) (w 0x30262198c089b63 0x28962a985571449 0xf1a2d4c9330b51 0x12742ec4db395ba))))) (q (q (q (q (w 0x1bf44c283370afa 0x195c3854db58cce 0x195e16282ad0b36 0x1764268858d172d) (w 0x13a427285c8972f 0x296c13c88549b6f 0x196632c892484f3 0xae252dc21d0535)) (q (w 0xa6a579caf30022 0xa6e05880ad043e 0x1c826dcc28b0729 0x1c861d483a70772) (w 0x25661b184b512b1 0x129a6ddc2b30b11 0x259c17845818b02 0x231c332818101da))) (q (q (w 0xc141968677042e 0x45c1948195069e 0x38c08e432986f6 0x17b4323861707c2) (w 0x60c19c80610bf6 0x12b446386650c3e 0x19dc33d84b3095e 0x3bc0ca83850e2a)) (q (w 0x80c4794dbd81e6 0x16342e0832d07be 0x12ac25784ad0bce 0x19f446c894509a2) (w 0xdec2d982f30cf6 0x15cc28888869b7f 0x143410781d30d16 0x12b42f3858d0b82)))) (q (q (q (w 0x217417984ab095e 0x170613787d91102 0x2f84307827f0125 0x18c2f685f10bea) (w 0x60c37980ef01e6 0x1b2431986b90302 0x17c60ca84d10da6 0x9ac2f6808f1005)) (q (w 0x3bc07980870bea 0x6040c18203042e 0x170438c8633065a 0x36fc1c4826f0be2) (w 0xd341aa8351111a 0x45c1bd85b305e6 0x1f64440885d032a 0xe146de88ca81e7))) (q (q (w 0x22043ec887f01e6 0x45c65f819510ba 0x16cc179814d0652 0x12421187dc81e7) (w 0x186430586390766 0xe7c1a9835101c6 0x11541f28023017e 0xe141c484dd041e)) (q (w 0x46c08c846f08e2 0x25bc33b85bf0b76 0x18b446388d90c3e 0xca407980f7150e) (w 0x16cc1798cbf029a 0x2c32024c195022e 0x9aa05fc81d1afe 0x2340c140f383d6)))))) (q (q (q (q (q (w 0x2343d74329829a 0x17c6211868a8b83 0xe0a305c35d0fcd 0x191a307c5bf11b6) (w 0x2fe225bc4b9096e 0x10142ea47e7846e 0x2c3608682ee91b7 0x15d46654dbd83f6)) (q (w 0x141466a852e9b7f 0xc0417b85fc9b83 0x37160a889409b87 0x2eae4448cfd1755) (w 0x4c26e3c11305d5 0x19040f24dc9821a 0x372e01585f50c83 0xdfe1bf83810e25))) (q (q (w 0x25021c0c2151725 0x27d419a4713813e 0x9fc21549f58af6 0x221426b8ace9b9b) (w 0x2802567c1db03c2 0x9145904dcf8962 0x176c22183fb07ba 0x251438f84a509a2)) (q (w 0x160433686650d7e 0x12c40a6892b0672 0x10da6e8c19d06aa 0x1aa425284d10886) (w 0x12c46e8892b04fa 0x19b44a286bf033a 0x1aa61aa814d0672 0x135c6e9c5531109)))) (q (q (q (w 0x375e28b85ca9bab 0x2e7c2b2840b110d 0xe1c4be826f0b9a 0x217c441819d125e) (w 0x199433b8da10ed2 0x20744258355066a 0xa9615286a88817 0x1f64440885d125e)) (q (w 0x8ac49782a30456 0xbd4152840a8547 0x220442e82a305e6 0x212c115881d0fb2) (w 0x9c0c242a38aea 0xce40a2810305c2 0x12dc46387e30cca 0xe14500848d0cee))) (q (q (w 0x2174445897d12c2 0xd5440e87d91102 0x30b2152c84b033a 0x30b626b86a983da) (w 0x220442e85531ba1 0x1f6c61688850456 0x212c151858d054a 0x18dc37442a38456)) (q (w 0x9142af84b9054b 0xe1c2c685d70bb2 0xbd433b871f0816 0x24bc33282f305f2) (w 0xa8c44482a7066a 0x20743ec8881033a 0x21fc115884b06aa 0x271c2b942a38f5e))))) (q (q (q (q (w 0xa243ed440b910e 0xa8e15188348dd3 0x24be1f8814d1555 0x15046ecc4b10bb5) (w 0x1ae44c2892f0a7a 0x6741c286770cf2 0x1ebc6edc87f06aa 0x14f26eec84b12fa)) (q (w 0x37862a58ddf87ea 0x17342e785a31735 0xbec3b48de1173e 0x154c4438ddb05e6) (w 0x1ebc442885f1106 0x30943ea8db29737 0x220c6ee8b9b09ae 0x2e6e425881d10be))) (q (q (w 0x9a401c89210ae5 0x24bc43f4c2584ce 0x53419b866d0d7e 0xa9c1aa84d90a7e) (w 0x51436e4db39112 0xcdc5d5802b038a 0x19944fb89230c0e 0x17443ec885d0fc6)) (q (w 0xae44482a706aa 0xf8c204855f1641 0x28a42eb82450896 0x1c7c49285bb0b72) (w 0x33f401586770e1e 0x220442e888b12fa 0x222442583550ba2 0x12c43f5402b903a)))) (q (q (q (w 0xf8e0a68336828b 0x15941c3444b8cca 0x514443844b0cee 0xac43f8355033a) (w 0xa9c4258db309d6 0x2e6c3d7881d1112 0x24962a086ce8897 0xa8e41a82a30895)) (q (w 0x112e2c587d50879 0x18aa5cdc1db05c5 0x21c48c857118ee 0x40c031859498ef) (w 0x233c48c8db381fa 0xce42c0866d0c06 0x12c463b82690456 0x154c443887f051a))) (q (q (w 0x31de0a687d9110a 0x2c02528c3dd14a1 0x162c2c3842d0b1a 0x13f627e85729603) (w 0x53425884d71601 0x31de3d78c7710fe 0x20d26edc2370a7d 0x31de151881d18ee)) (q (w 0x37762588a83155d 0x108c4c28b21059d 0x18ac65f848f0916 0x1da46bf8aaf1bba) (w 0xe540d981b10e86 0x221c43f828d0962 0x220442e88850aa6 0xfec2218a50891f))))))) (q (q (q (q (q (q (w 0x1b2455584a509a2 0x18ac46380b71372 0x27c05089191282 0x12c40a68881010e) (w 0x2a841918c5494a3 0x1b0431988cf1afe 0x17442c5842d094a 0x21fc25884d7029a)) (q (w 0x1e343d78575091e 0x31dc1a6835b06b2 0xe52557c2a3106a 0x24640d88087187a) (w 0x26e453c4c779afe 0x31dc4674a79930a 0xa2c51e4c779106 0x2f126f1c28d197f))) (q (q (w 0x2f160c18339010e 0xe5c6f2c31f0fb5 0x21c1354de78362 0x18cc3028bc49bd3) (w 0x24646d98aaa9bd7 0x19b430186bf119e 0x1a0a6d9c14d066e 0x19c1fd843107ba)) (q (w 0xcec55584a509a2 0x231c33389b90d92 0xd6c3c68c770c56 0x22042588db3069a) (w 0x53440e82a70fb2 0xe546f3837698ef 0x20d463b887e9bdb 0x378e6f1887e98ef)))) (q (q (q (w 0x379a63bcc771111 0x10a443f4de79bc6 0x31de63b87ae9bdf 0x21fa557c2a3155e) (w 0x37c614587430336 0x65c3c68de70ed1 0x6246f64df38322 0xce44aa81869bdb)) (q (w 0x1f6c10b86d09beb 0x37b43b481930e86 0x17440c48df1072e 0xa8e1518aaf0f5e) (w 0x21fa557cdef110d 0x1f646d94ded833a 0xa8c150881d1bdf 0x21fc41a884b06aa))) (q (q (w 0x37c46f6884a9be3 0x40c2f64df18f5e 0x941ee8a0a9bef 0x101c02d84550172) (w 0x60c0c084d10bb2 0x251438f815f02ba 0x19b433286270c06 0xd6c09e84bb066e)) (q (w 0x37cc6d9881c9bf3 0x1a2c3424db38fb2 0xf7424584eb0852 0x2a3c6ee848f07f6) (w 0x92c440885d0962 0x379c6bf87691be6 0xa2c5b6448b8f5e 0xd642458743091f))))) (q (q (q (q (w 0x37e43c68db3069a 0x217444087d91be6 0xa8c15085750f5e 0x37cc63b8df1106a) (w 0xa8e43f87af1be2 0x221c2a98c5f1109 0x1f6c1448221042a 0x231c3328bc48917)) (q (w 0x2db628d8c6a8d0b 0x142a342c14d0d09 0x135c5e2c26b083a 0x221c2a9888503da) (w 0x122c63bc7db17d2 0x2212245c2a3111a 0xe44904db394c6 0x19dc46388ce9243))) (q (q (w 0x9bc17d83891bcf 0x22326f8c7af103a 0x31ac4434c7798ee 0x7b410d88850aa6) (w 0x6bc02980b29bf7 0x83c2dc40538e86 0x111c2cf4dfd8e1e 0x13c41048dca8b3f)) (q (w 0x25f42dc89230c0e 0xa9c3ec88811116 0xd3c1a8881d1112 0xa1c51e42099096) (w 0x372e3ed887f0512 0x221a6ffc95f0fb5 0x19dc1c3856517d2 0xa8c44688350d0a)))) (q (q (q (w 0x2b745d246859096 0x169c4438553110a 0x15ec10484d317d2 0x27dc46c85e70b1a) (w 0x220c33b867b0fc6 0xa8c446824b10be 0x20d440e8889054e 0x71437d4209869a)) (q (w 0x9f42dc86dd0e1e 0x222c4be83890ac6 0x154c42587d91102 0x158c5cf8dfe8ac7) (w 0x221c2a988850a9a 0x223442f88830a92 0x207444482a70546 0x179c2f4858d106a))) (q (q (w 0xd34151888d0412 0x20d44258685069e 0x82624587af1b96 0x20d4153848b1111) (w 0x35fc6f8448b903a 0x31dc42587690f5e 0x158e41a82a30412 0x181c32f8603119d)) (q (w 0x222441a881d1afe 0x8243b482fb0ac6 0x8263d7884b103a 0x158e22183fb1415) (w 0x134407e810300c6 0x233c48c86f3094a 0x19b430186bf128a 0xf6443f814d066e)))))) (q (q (q (q (q (w 0x220c440885d167e 0x12ac3d7885f0fb2 0x1bee09e87248d0b 0x3f4081805b0bd9) (w 0x1c9609e8aa70306 0x180c0af82430bea 0xbd419b866d0c4e 0x21741c3838505f2)) (q (w 0x212c40e87d91102 0x1e3437d813d0956 0x1a163d7881d0d0a 0x3f408180610ac5) (w 0xcec37984a509a2 0x1ae44a281810306 0x19dc33e88c70cca 0x254c3794563829a))) (q (q (w 0x17b403080630676 0x6040c180fd0206 0x10c42494061829a 0x26e436484a509a2) (w 0x2224030862b118e 0x17d40e986b7133e 0x25f417e82f9092e 0x1f64440885d05e6)) (q (w 0x5341ec8117103a 0x9fc02944319096 0x60c03080870bea 0x5343ec888110ba) (w 0x1a846e6405384de 0x191c31d81d304fa 0x134422183fb0d16 0x26e436486f3094a)))) (q (q (q (w 0xe24029862b118e 0x21fc0a685630862 0xd3c3c68b3f07b2 0x2174342835106a6) (w 0x217c3ec88831102 0x12ac3d7884b103a 0xd442218bc880a7 0xfec25282db09a2)) (q (w 0x1b246d083050712 0x231c2b189b91296 0x233c547862b0c5a 0x2cfc1ec887f029a) (w 0x1f64441888110ba 0x18617d84ab10be 0xd4c09e86f91b39 0x1da46bf80610f1a))) (q (q (w 0x20d4245820900a6 0x212c151888d103a 0x212c3d78ded0f5e 0x1862d085e680a7) (w 0x31aa104c3250fb5 0x1d0c3ed8aaf044a 0xdc41ca83910366 0x9f602982a3111a)) (q (w 0x223216dc1b51481 0x233a1ecc2a3146e 0x330426886d30c66 0x10c643f84ab1afe) (w 0x1d0c245cbe91411 0x1f6c18f8397036a 0xa846d94493911a 0x16fc16f88870a1e))))) (q (q (q (q (w 0x163446c894b07b2 0x2fc470862d1112 0x33046bf83031b3a 0x1e3409e84930ed2) (w 0x378c40e8df304fa 0x21fc41a82a300a6 0xe5a05fc7af1116 0x15c418f888705b6)) (q (w 0xe4213ec5e10fb6 0x37cc218827d1bca 0x223402980bf1bc6 0x1ebc43f88350546) (w 0x9f6245887e817f 0x9f43a18dfb0da1 0x21fc6b98cbe84fb 0x101c1ee899085b7))) (q (q (w 0x57c268844f0e4a 0x189c301894502ba 0x9f43ed43d9827a 0x223402980bf05b6) (w 0x8ac6e840538546 0xac49784d70a7e 0x15542ab86b9110a 0x21744be83850cee)) (q (w 0x212c0ce83551102 0x2fe26b8d648057 0x221c44284b1177d 0x175a13ec5550aae) (w 0x221c6eb858d124a 0x11d41eb42a3910a 0x9f401542db8b1a 0x212c401887f033a)))) (q (q (q (w 0x14c41a87af111a 0x238c57b8a648057 0xf64336427d89ae 0xf6609e84bb0672) (w 0x3152218c9b305b9 0xa9c444844f89ae 0x221440e84310542 0x37743a1448b8aae)) (q (w 0x6cc3b48cc11afe 0x12dc2ed44938362 0x3f42a080590bf6 0xb7c5b18c03091a) (w 0x252c38f892f0b7e 0x19a433286bf11b2 0xa8428683350cda 0x217426b844f0a0a))) (w 0x20d440e87d91102 0x200c2ab8885111a 0x287c88b00a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(21,1135012671697371222),(29,14564114486),(36,6825840278565533507609),(41,102266796630102),(48,1139547611231649980),(55,13624279181),(60,1425454),(66,130302598029450),(95,75264598474125004972081320),(101,65289816507427531120648328),(104,26599578080260235488075790),(121,792729753027199111),(136,12215058583),(137,15302287528),(150,1711436585663037537),(162,616566985867709923645450584096),(164,11806479223652350337056),(210,702614870398582801),(214,9664208929),(222,80273610948643),(226,23757373539),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(236,1597608),(241,14351810109017361276934),(242,10847144907794660253702),(243,10847144912192706764806),(254,819750800968704134),(255,9187564044322335940742),(256,1035927981128999046),(260,136901614051414),(280,1342097980676988938),(285,102266259726474),(303,6936818042163634061455),(316,8855301942176215605295),(318,5050921703014699591864946821349550),(320,4612231017211802386520),(333,72542633510316360774828172),(337,940909692278124850247493140540),(338,277331515718200797126260490274),(341,1044962122311000233),(342,11289920813158069854226),(343,11289920815357093109778),(348,102266796662930),(349,133053122240658),(350,133053390676114),(357,114859759342597481028821024),(359,517249969341432039186687935647780430217282),(363,1378133375638200343),(365,1121528813869506649),(386,11806208973589042167833),(404,10551803348380549373969),(405,9150670529787174715544),(447,309521584107519482296655028257),(448,70126220951324129169359015),(472,1540294300385599510),(473,14794739153262386675778),(485,1139547611231781084),(486,240188176162094098593387642902),(487,1468229558448218118),(489,111064164450439),(491,1121530463808970968),(492,1393932703973160558227952110506103180359884829),(497,1414163272303001631),(505,181424519471114),(517,1121493071755526230),(519,1080992019110232231),(521,56825417187140972093505674),(524,16309346334),(536,18136064262251954405982246),(539,12470512451469814947858),(540,4464634531228745654297),(541,16242082003),(542,14228807826),(543,16242073746),(544,1585388571379564576),(549,133605830836370),(551,1135043461848555698),(572,122408203798455938494070850),(577,4192710258614144095408718211193115768867061794),(581,41875712355442724029610227920328278054),(583,869298093920854161),(585,337592179302766478863305867313629890871327),(588,3579082729849386254368),(593,1540294300385599558),(603,123315045737123898500644930),(612,16913244316),(613,1094477526070509718),(615,309521584070535900715876286496),(618,1621353595046060072),(620,16242229475),(621,125903880405126),(638,1085494519024451751),(639,136355079839911),(640,3247018815225405685786),(647,23021416411151707648841345602063397186106458103814),(649,4464580488031405129753),(650,13282160193960348811304),(658,34759864332708323501744142),(660,1117024664621465768),(661,1080992019110232241),(662,1117020816129196200),(663,9150666051479267508390),(673,2535581007851665260734022372622370),(674,1288114707726852118),(675,1639371844329504812),(679,3394592767815082098710),(680,138554573168844),(684,213862528630830),(704,3394534208924291514394),(712,13872496542212319518776),(713,127008761110663),(714,337788664958500870),(717,13724918087124272185396),(718,13724936101522781667380),(719,13724936103172250427444),(722,139104060145757),(724,9150688575525725470932),(725,1117027414004564156),(726,136355885498580),(727,138554908754132),(728,138555110105300),(736,47282154250255),(737,111612913737874),(739,511805285337479959051515661745160391819330),(757,12215189558),(758,14351864145614343323654),(759,1860017436120989718),(760,122407429021691294025007121),(761,14647012050793696149510),(762,14315123789751604543522),(763,2312442300355490579888528234397714),(764,14942159955973048975366),(765,15089733908562725388294),(766,15089887040847405711394),(767,309521584070576447955929595929),(768,3481903),(769,3514655),(770,3547451),(771,11437499272096421175318),(773,123617277192009961460531234),(774,3318025),(775,36573843362462369485094960),(778,3481873),(781,3350805),(783,3449113),(784,3514649),(785,3547417),(786,3416349),(788,127558852468871),(792,16926990841650492131713038),(793,3547423),(794,2271889873848535090615370251567138),(795,14647165183078376472610),(796,14794739135668052885538),(797,14499591248083033849922),(798,103366643802266),(799,102816082608267),(800,14352026281799475060742),(802,1044962120431968425),(803,15052993570294320398402),(804,2711851),(805,1364621477110235174),(806,80273610948675),(807,3547439),(808,3186995),(811,36272091640008663909163026),(812,309517654212968340240143417392),(814,126457260597382),(816,3547447),(818,3383611),(819,3416379),(823,1711498158918041660),(824,11695686131284848214050),(826,80273610948709),(831,3547457),(832,3187043),(833,3689727158897085054986),(835,14647165200672710262850),(836,3187015),(837,14942313105852063088706),(838,1139516820946133145),(839,869291496448458905),(840,12064621030353373036610),(841,3318087),(843,1094504467326779566),(844,129757540204718),(845,1121528813870399686),(846,869287647553724561),(847,1121502422637977753),(850,3318097),(851,3187027),(852,1121523315976298665),(853,80274080784430),(855,34760196396650438494257174),(857,1711502556964552764),(860,3383643),(861,2842911),(863,3514715),(866,1094478076094660755),(867,80273610948638),(871,136905372827879),(872,96768768655505),(874,1035908187906162790),(875,1089951383434608754),(876,1080944184179867760),(879,3481959),(884,132503030849622),(887,702641815480746012),(888,1116972981198831736),(889,1558296053571608607),(890,1139516821147689113),(891,3579060201952221806617),(892,1292566082363998234),(894,3416435),(895,3449203),(902,1414199006430904349),(905,788210208736329814),(906,4464548965583463874585),(909,10551929455767185514521),(910,11806208973589243494429),(912,138555110088899),(913,3394570222326268510222),(917,102816283967515),(922,11326598117525976858630),(928,8560117965864955469854),(941,684627416971264024),(959,20106601897586841678289148997976522786),(965,1896081970556502072),(976,10551929453568162258973),(977,12953542686),(992,1121523865061171369),(993,101167352135815),(995,819735405792378934),(997,837749804301860922),(999,864771402066083904),(1001,134156727894237),(1002,133605831123122),(1003,1012661248707141040212998701062),(1005,1376342),(1007,80273610948704),(1008,8296213655892576140887563882840074),(1009,3383607),(1011,7158142941151349629062),(1013,616566985867709920896671514656),(1015,134156727894228),(1017,30831261152755906758393862),(1019,16912810108),(1021,1711436585461579836),(1027,27808503953930704642105370),(1029,138554908754137),(1030,9298280542513307263160),(1032,37783211944479808718872593),(1075,36573843362462369216593952),(1082,72846488039968136470396960),(1112,8855198355534348337206),(1122,16108011694),(1123,3383583),(1124,2629919),(1125,1445673074652561430),(1126,1117024659184681049),(1127,1288061931168718870),(1128,86447346525242053827764246),(1129,783720353071489158),(1130,1292568830941724704),(1131,102816283074587),(1132,3449209),(1133,1711436585662906445),(1134,36574286156377732283760672),(1135,102261024088091),(1137,133606233923782),(1138,3579064712148986077210),(1139,36573843403009611417452576),(1140,8117414157133615882380),(1141,2892063),(1142,3088695),(1143,1288108110657085462),(1144,131951059804190),(1145,2028448957264014187371642338213922),(1146,100617260703894),(1147,8486150848330982481935),(1148,1933507),(1149,100615380738099),(1150,133056343654570),(1151,1589837196700614712),(1152,37783396492985340919332920),(1153,102816082608270),(1154,1094477526070378553),(1155,828762948495417479),(1156,11806425149669892284448),(1157,1080949679992873053),(1158,2482463),(1159,10551929455768729026591),(1160,86441775162645191313514527),(1161,94012136865822),(1162,828762948696744083),(1163,101167352135703),(1164,1288061931168718862),(1165,10551974495063806042126),(1166,13872496536165005320233),(1167,8965991420966902775942),(1168,1049465169229701263),(1169,11437526296992653131814),(1171,1589839395724034140),(1172,10551974489564368805902),(1173,37781330205425513064038426),(1174,1445688469694595114),(1175,12766061198457352708127),(1176,16926990841650492131688462),(1177,16980517096),(1178,1044962122311065775),(1179,1139547611231568050),(1180,139104396001482),(1181,19647258394216945615552526),(1182,3121505),(1183,1139513522008596634),(1184,80273610948694),(1185,37783212025555599678210098),(1186,3514721),(1187,2892097),(1188,1085473625417785504),(1189,3449143),(1190,309521584070553915114385702944),(1191,3514711),(1192,4243165515952637394966),(1194,2580767),(1195,851266649558089786),(1196,4612208481068501950493),(1197,1134987379708313724),(1198,9298028310144627245212),(1199,1121523315305160857),(1200,36574286084320138514333728),(1201,2629943),(1202,1445686270402805782),(1203,1414228693312036890),(1204,2810167),(1205,1292563883072208918),(1206,16980418780),(1207,3449175),(1208,2810143),(1209,26599578080260235488083990),(1210,3383639),(1211,3088727),(1212,1292563883072307222),(1213,100065961238662),(1214,1116998272918667321),(1215,1040432131183337622),(1216,136351656386614),(1217,2892119),(1218,3416445),(1219,136903694680231),(1220,1116998272918749241),(1221,106114751053870),(1222,869297544836096124),(1223,1135013220848730158),(1224,14315123807345938333762),(1225,11678318638),(1226,16980418748),(1227,2804242887868810346502),(1228,100616656593031),(1229,846779546028261515),(1230,55917283791708376690819104),(1231,1139547611231617208),(1232,133606032556210),(1233,16309330098),(1234,1139516821147631770),(1235,103366643826827),(1236,29319845722916825407553568),(1237,6899852479376994861102),(1238,102816149790886),(1239,129755929600175),(1240,1085473625686343855),(1242,1139547611231699122),(1243,96217066496030),(1244,3416411),(1245,2842967),(1246,4243165516503265624090),(1247,133606166642866),(1248,9298280537558256320614),(1249,1558308699163516954),(1250,9298028305192797995054),(1251,1121524407836917846),(1252,1040428282691272873),(1253,869297544769020057),(1254,16108011715),(1255,1040432130981970062),(1256,1134992872366907451),(1257,8486340029205837258813),(1258,8929061886975671803965),(1259,15503745190),(1260,19647110820264355939139598),(1261,12886081569),(1262,85768349671451),(1263,16309330130),(1264,102816149790859),(1265,132502963691687),(1266,869295345141883022),(1267,16711983288),(1268,842274297670213779),(1269,132505715417264),(1270,136351119515694),(1271,16912711773),(1272,16174678121),(1273,11806208971939372072977),(1274,35063091961346952054325290),(1275,3383667),(1276,14020610960294868123708),(1277,85772310077578),(1278,864792845160398992),(1279,1715907196183052320),(1280,37783211921949166198521888),(1281,2842935),(1282,3039543),(1283,103366643761203),(1285,2028448957264014187361744988487686),(1286,2028404384168011861222355525255174),(1287,1693481561117065272),(1288,13872496542762679066649),(1289,1135043453391888414),(1290,102816283836477),(1291,103366643761299),(1292,16174129257),(1293,136905372336297),(1294,124526259304315772796862496),(1295,1116976274834137143),(1296,76171218835662161023672476),(1297,6863008486290155315225),(1298,869298094524391520),(1299,11585073224686030372890),(1300,14020088512500852293692),(1301,3121467),(1302,15167873163),(1303,11806461178466844147744),(1304,139104396001450),(1305,102816149790862),(1306,139102985822269),(1307,139104597450972),(1308,131947905138705),(1309,864757652734271518),(1310,131951059804246),(1311,1116999922856960055),(1313,139100838338653),(1314,96218677321870),(1315,11585073225236054728730),(1316,1085473625686335657),(1317,132506990731465),(1318,1090003058870198289),(1319,138548934877277),(1320,3549775769273416100451804426534943),(1321,1693481561116835896),(1322,1139544860908855483),(1323,127555160899614),(1324,1080959577744744497),(1325,1080969476101775534),(1326,1396207697464320022),(1327,9150449786876590481433),(1328,4243192538101029683222),(1329,134156727935154),(1331,623997044361412295409798979800),(1332,13872496542762007986201),(1333,1121515066820534441),(1334,96218408665227),(1335,9150454358654328242328),(1336,1094477526070542490),(1337,139104060383445),(1338,1950091627960090650),(1339,1855536378965327904),(1340,126039482614154373628395546),(1341,136905573990569),(1342,6715398548333900587023),(1343,8965991420966903046278),(1344,1292581477406097430),(1345,1292586425544015904),(1346,29319845722898681519357974),(1347,10551929440923711389721),(1348,11585118260681431556122),(1349,1094498968359362743),(1350,133056142303399),(1351,3394534208372723671062),(1352,309504657042854804172140847118),(1353,693282995252667918627511648273),(1354,134156727935186),(1355,1292566082363932698),(1356,1666466560019677234),(1357,11806479192865420607517),(1358,1085497268139204777),(1359,136905372786864),(1360,869298094524833945),(1361,247614305056154502556540813318),(1362,931027632500050764523907579929),(1363,10551803340134145040406),(1364,164713282278481511039913544070692832624646),(1365,1558314197057093658),(1366,3579082729849385910298),(1368,1099011914909311159),(1369,15167996043),(1370,1288077324264382489),(1371,102815746965565),(1372,16926990841650492131721238),(1373,10551929453568162258970),(1374,8486412110995305644166),(1375,37782510927659966457446429),(1376,1121530462130856089),(1377,1950091627960090655),(1378,1544752266454679566),(1379,26599578134303431016497166),(1380,10588976081698453446681),(1381,26599578080272879938953242),(1382,1094477526070411403),(1383,73451135633387870084259879),(1384,1085494518957400233),(1385,132504104542368),(1386,1878069771338743868),(1387,1950088878576943126),(1388,1585386372356341792),(1389,8486331036855090659496),(1390,136904701657289),(1391,2515308503280075497729613917339700),(1392,824256049930616982),(1393,1139540462862344379),(1394,1121523315976634537),(1395,544755278406032920444406988938),(1396,1044962122311065769),(1397,1121523315976364201),(1398,11437373169657520209951),(1399,869297544366366874),(1400,132506990280809),(1401,6973707029460473462955),(1402,1026937276897755330),(1403,16175087821),(1404,116560246309013),(1405,215421213946507966181938552846),(1406,7545972555182002948031948809470034),(1407,116009685147786),(1408,73450582271619498403921946),(1409,36574249208858482286215193),(1410,106115489857593),(1411,157786093273114),(1412,12765673883391505096730),(1413,114860719424487788795879453),(1414,828762947891437703),(1415,1139544860908806301),(1416,12618009843415447429145),(1417,7158129430351393734795),(1418,101167351095319),(1419,133606166700245),(1420,13318999627365622546498),(1421,36573216146123571549315086),(1422,12617969311018800898073),(1423,849303339624973870246088081440),(1424,277331515718236839119298248748),(1425,916178996508921049908308009042),(1426,7626953570371634206016490371997718),(1427,86749319432977109074837529),(1428,10552235715936553009183),(1429,136903694680181),(1430,114857140314784724117061689),(1431,1558314196050108445),(1432,103366642786331),(1433,100067235995702),(1434,103366643630219),(1435,132506990731433),(1436,3579064702804949336093),(1437,127558852821031),(1438,931039717331005828323848421448),(1439,9335079443521531822237),(1440,76473265980758765432438941),(1441,1121528813870170278),(1442,1288047087694618638),(1443,6973711533054597242934),(1444,14564352146),(1445,75264598474125007253782681),(1446,9150404799260976144438),(1447,11806353092076122865689),(1448,7707625169460437396075983185444930),(1449,133605831155925),(1450,1085473625686147217),(1451,13652184952592550117426),(1452,37782510927659966658904096),(1453,1000293334364091801536485982242),(1454,53498546600677189226037280),(1455,132506721984657),(1456,63475320946320323218677814),(1457,133606502359242),(1458,931043344219167655751412547668),(1459,1040432681274646678),(1460,4612122915974116933661),(1461,1000292125438272184708288053282),(1462,1139543212379472041),(1463,9150404751430072582169),(1464,114859759342610675168288800),(1465,1085473625417711761),(1466,37783211944482009621430304),(1467,1445708812874612768),(1468,29319845722916825407619104),(1469,2068969201561778894192116961984518),(1470,1441255788969852960),(1471,127008761258150),(1472,1139516821147566234),(1473,1049435481946013865),(1474,846779545692643467),(1475,103366643654795),(1476,7121271971550816567440),(1477,1094477526137757862),(1478,76473449966252761090031648),(1479,139104932995303),(1480,1121502422705299632),(1481,8560329705972183711912),(1482,8929061901822569136274),(1483,7708187234437712904646561622360096),(1484,93696068076206599713513494),(1485,1396207697397170198),(1486,102816284008602),(1487,9187505488733100589209),(1488,8855256846250518388753),(1489,1121502421899804825),(1491,1121523865061171353),(1492,11806479192865622130720),(1493,916151800326586246175534833719),(1494,1089974476467519658),(1495,1121528813937426601),(1496,133606166577322),(1497,842273746773524627),(1498,1121523865061089449),(1499,1121523315305275561),(1500,14020088505352482938909),(1501,227062774988882),(1502,11275534360),(1504,10551785325185745502233),(1505,1094478076094898330),(1506,1040455770549117094),(1507,2332729673507802039258933757231136),(1509,1703885830509216127492984450138118),(1510,131953610326070),(1511,76473745672681269380055234),(1512,102816283836555),(1513,103375185313602399407587400),(1514,10551929453568162258958),(1515,869298094524833937),(1516,297140974714950986839901093940),(1517,1121502422705086617),(1518,163421989087055435124835434502),(1519,127006881923177),(1520,117269494144196338226946082),(1521,8486322025257252274310),(1522,9335137994166119268546),(1523,1085497268072095913),(1524,16980517040),(1525,1540340479873966102),(1526,14942159955973921529862),(1527,75264524642109967362801817),(1528,122105197422654854925770786),(1529,16107307038),(1530,5050894460773731803735194545209366),(1531,571996609764109550677930729494),(1532,873796744135131270),(1533,8966135548799832473746),(1534,1040432681274695830),(1535,7158124910807975280774),(1536,8523413684433464967302),(1537,1017924578943811722),(1538,130306960687260),(1539,626471413319534461378024931483),(1540,13651113095329600725047),(1541,13557383277),(1542,15369437304),(1543,11437499272096421175334),(1544,129757943210096),(1545,19647258430258388293517350),(1546,13556883499),(1547,1121528813870399654),(1548,1121523865128444088),(1549,824254950418882710),(1550,170157800514327138535910310766060564185122),(1551,136905372827849),(1552,1139547611231699156),(1553,139104933011682),(1554,8892366571509669814442),(1555,131956831903915),(1556,12617969311018801094687),(1557,106114214731921),(1558,1121529913381609641),(1559,12987070831177165439005),(1560,131954280759343),(1561,136905574211810),(1562,26296202859679909463449614),(1563,138554573078698),(1564,8929021365024385925136),(1565,133052182446194),(1566,1026926829792256142),(1567,68915929924027608517173394),(1568,12483625018),(1569,125356138160296),(1570,34760196396650438494257178),(1571,770207905056112774),(1572,7158183480145401471146),(1573,96768768671774),(1574,1376286),(1575,1139547061408858300),(1576,12886278208),(1577,105562780868672),(1578,1135043461848514738),(1579,36574286124867380446691360),(1580,1116998273120755879),(1581,8523143442064859005063),(1582,133606166544550),(1583,133606233923750),(1584,1080969473349656640),(1585,101716571013289),(1586,127008760971335),(1587,14832787602),(1588,102265051127866),(1589,139104396050608),(1590,1135007168165814326),(1591,1089950282312196193),(1592,1090003060883603553),(1593,9298248963432396005392),(1594,1139547611231781052),(1596,6494042136800023224465),(1597,1026926829792256147),(1598,124258371461295),(1599,1026922431678636202),(1600,102816753770665),(1601,1121502421899878560),(1602,9298276039463032807571),(1603,788223404620783751),(1604,96768768532615),(1605,7158142941701373878410),(1606,58639691477384140665700490),(1607,132503030849566),(1608,100616522227742),(1609,9187577558973266985127),(1610,623997044361407791260415492263),(1611,80274080784414),(1612,132503030603806),(1613,1139516821147680944),(1614,1121528814205984944),(1615,136905372410025),(1616,139104932995102),(1617,9335174003719671251113),(1618,136905574195369),(1619,132506721837225),(1620,9335137974922652352681),(1621,139104597450940),(1622,1121528814003601438),(1623,1585335794821431328),(1624,133606166700233),(1625,74959009283906837427200087),(1626,1017924578943811731),(1627,1121523865061171383),(1628,125906430140503),(1629,16106512414),(1630,139104126099486),(1632,16644243545),(1633,73146875099735434166681735),(1634,869295345141883040),(1635,1089954680358510679),(1636,96768768655499),(1637,1089973376754573478),(1638,130301792723082),(1639,132504104607774),(1640,15503081502),(1641,7651246110),(1642,128104850071694),(1643,127555698098265),(1644,106394622530856391981580320),(1645,16711983256),(1646,1085473625283633206),(1647,14564303000),(1648,37783211921949165929889821),(1649,1049464069315485838),(1650,132502963740840),(1651,1932097572630626336),(1652,107215269707840),(1653,96768767614991),(1654,869296445190422574),(1655,16175112368),(1656,68915929842956765561438342),(1657,136354744041592),(1658,16644374648),(1659,1540294300922478614),(1660,1540364119910842390),(1661,1134973634403524694),(1662,1135040155125456982),(1663,846779546095443998),(1664,846779546229465235),(1665,1139543211641413819),(1666,9298276039463032807607),(1667,109411608748178),(1668,1135043461781430389),(1669,1135043461780930677),(1670,1859752),(1671,74962256293718160435437736),(1672,8412589088309450457222),(1673,869298094524981417),(1674,1121502422705234089),(1675,914334090999971996),(1676,12618090908758831259673),(1677,873801694353686703),(1678,56524071293057988377526302),(1679,114857140314817161924935740),(1680,126039704146252481790967868),(1681,1085463728873414798),(1682,1026923530787553434),(1683,788223404419457159),(1684,1026926829926490257),(1685,1094478076094898346),(1686,896317493198766215),(1687,1094477526137757831),(1688,1026921882392518791),(1689,18777373889419200718953653516160606242),(1690,102816283967549),(1691,12618117945200002408470),(1692,65288783485251954930679943),(1693,101167351849095),(1694,9298262511619103187123),(1695,824254950485901447),(1696,9298280544163245916344),(1697,1040432681274720431),(1698,1040456870597681302),(1699,7121285486749288890539),(1700,68725718106141),(1701,309521584070576447957808676896),(1702,623997044361412274516124950697),(1703,132506654736553),(1704,132506654875817),(1705,1040437629345456297),(1706,1135044011537268920),(1707,15435964446),(1708,9298280542513239957673),(1709,124806986326186),(1710,136904432885943),(1711,1026927379145359498),(1712,8412539554211376054410),(1713,1135043461848121512),(1714,75264524642109965081100456),(1715,16980517032),(1716,139104396017832),(1717,139104395690152),(1718,1974501),(1719,16174612615),(1720,136905372475561),(1721,139104932995265),(1722,1139547611231748280),(1723,1035908187906162735),(1724,1139544861982597307),(1725,132504104534062),(1726,450656116654115985719034109966),(1727,100065758928919),(1728,136354877866031),(1729,702641815480746077),(1730,1376352),(1731,66498447197151379519078544),(1732,10469466139),(1733,837755296490446875),(1734,102264782405655),(1735,79167052046361),(1736,8412471982622967382032),(1737,15436415078),(1738,133056209158258),(1739,13087752347),(1740,11806780977473848311855),(1741,11437373169657520111647),(1743,86749282426886326252331040),(1745,1026921882392379527),(1746,1121523315305357481),(1747,626470506366937860170722066589),(1748,3914970574575776663767414210813974),(1749,710595718614070529746301829142),(1750,15435825199),(1751,75264524642111065398116505),(1752,19647110815760756311769105),(1754,126035128903324301571612722),(1755,16711983320),(1756,869298093920878737),(1757,1099011913835569335),(1758,1040432681274515591),(1759,837770698042949747),(1760,74962256293718159898493070),(1761,123617129618052973334986786),(1762,6899789433930282745942),(1763,1026921882392527014),(1764,65288783485255803557019783),(1767,37783211944467164335374368),(1768,2535578529251983184164326329368607),(1769,15435964502),(1770,133605897412694),(1771,1121530463808970936),(1772,1711436585126076476),(1773,124258371362955),(1775,15839371434),(1776,16174915754),(1779,1445687918126686230),(1780,96768768655375),(1781,1072109273213833035960054702106),(1783,2535541386818199163512727183556639),(1786,18136064199188363872485390),(1787,963137299869344482792256454666),(1788,20771215915279992755492794126762762269),(1790,15200662116067015270441),(1791,1121523315305029718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a428288d9141d 0xa9c4fa833509a6 0x2074287888919fa 0x155c442887f106a) (w 0x143e44580531006 0x143a2b1c48d09a9 0x207424581db03be 0x122e0298803106a)) (q (w 0x24bc36086331231 0x24bc50182dc8a1f 0x22342278bb10542 0x303c6da865a8bc3) (w 0x17844448cfd054e 0x8ac12a888b111a 0x21fc41a881d0916 0x14c4018557110a))) (q (q (w 0x6c41ec878c8917 0x1f64440885d0312 0xa5c05843d990fe 0x2ec4601874300da) (w 0x96c4978087011a 0x19ac33686010d7e 0x135c22782a1066a 0x15544438835111a)) (q (w 0x189e4018557110a 0x23c04880fd0bf1 0x18044a5825b05c6 0x71433586690db6) (w 0x33f415389f5066a 0x1f6442e86271112 0x155c0158835103a 0x189e44580531006)))) (q (q (q (w 0x96416c814d1be9 0x20d444683d90c4e 0x14c401887f0056 0x1ebc24583030ed2) (w 0x1b0216cc81d1116 0x2ec4150892f1586 0x1762313c88d089e 0x27dc2a3871f0972)) (q (w 0x33f45d582a71286 0x1bb40e286271112 0x8ac1168dc30dba 0x1f64440848b05b2) (w 0x21fc3d78835103a 0x155c4428555111a 0x8b644580531006 0x21fc44681890925))) (q (q (w 0x122e325825a85b3 0x20742458acf0fb5 0x124e1508555110e 0xa5c058806d0475) (w 0x23412c87430bc2 0x20742278493010e 0x22142aa888710fe 0xd6c3c682d90aae)) (q (w 0xac3d7888d045a 0x8ee41a80531006 0x1c3c2dd85630b71 0x1b9c0e28bab13ee) (w 0x1f6444085fd0dba 0x22341ab83590aae 0xa5c4f844b999fa 0x23438787430b72))))) (q (q (q (q (w 0x77416e848b0fc6 0x222467e82a70972 0xac40e88350476 0x1554443887f0f5e) (w 0x8b444580531006 0x1e3416c834d160a 0x1ebc446822d06b6 0x1d0a0eec8350056)) (q (w 0xbcc0cd838f052e 0x22345d885e10a1e 0x3f408187f28477 0x180c37e81871756) (w 0x1f6442e865f0cb6 0x40c1808a0c8917 0x122c1718c0f01fa 0xccc198823b1112))) (q (q (w 0x8ac12b8255045e 0xd5c3c682d903ba 0x8b41a6835b06b2 0x20d43ec888110ba) (w 0x1ebc015888d103a 0x22142aa888710fe 0x222c02988030aae 0x8b61ad878c83bb)) (q (w 0x1afc15c892f1969 0x113c15082dd0cbe 0x21fc41a888d103a 0x200c2ab888509ae) (w 0x8b41ec423b80a6 0x8b6446881d05b2 0xe3c1a68af30c4d 0xc0c3b4822d089e)))) (q (q (q (w 0x207441a823b05e6 0x155c442887f0056 0x8ee44580531006 0x10c43f18dfd0971) (w 0x33f4128824d181e 0xe5a16cc889054e 0xbcc1818769045a 0x934128823b05b2)) (q (w 0x207444581dd04de 0x21fc3d7802b106a 0x22320eec0531006 0x9f444482a71bde) (w 0x2074441885f110a 0x271c5af87430336 0x200c2aa88870aae 0x1b742c68b56845b))) (q (q (w 0x18ac2fe8dd70dfa 0x35f449482ff05e6 0xd641ab8bdb0ed2 0x1e34401808d069a) (w 0x2d7c3a1819b1bf2 0x9f444482a710fe 0x2074441885f110a 0x217444087d9111a)) (q (w 0x221c0ee89c7045a 0x200c41a85550aae 0x21fc3d7802b00a6 0x77607e8df68057) (w 0x2212116c4b10bb1 0x1554443423b8aae 0x17d434081c485b3 0x14c2ab880285ff)))))) (q (q (q (q (q (w 0xcce2a486968603 0x14c4018555110e 0x93421843578056 0x222415383599826) (w 0x200c40e883506ae 0xd5c442438f80a6 0x954496838286af 0x222415383d984a2)) (q (w 0x207441a838f06ae 0x25f444280531006 0x221a1c7c3011096 0x10c64428555171e) (w 0x7142bd859f0afd 0x17d42fe86810e16 0x200a245c2f905ea 0x12e601580530862))) (q (q (w 0xe3a2b1c4d71845 0xd5a180c3010972 0xd5e02988030aae 0x130459f85190b51) (w 0x221c2a485e90bca 0xe3e42f88830aaa 0x200c2ab888506ae 0x1e341a6802b00a6)) (q (w 0x212c41a830106a6 0xd5e2ab84308603 0xac02988030602 0x10c65f387da8603) (w 0x200c2aa88870a92 0x2214180802b00a6 0xae02988030aae 0x17e2029c5551005)))) (q (q (q (w 0xae2180c091011e 0x152462740dd81ba 0x12e66bf87ae8573 0x1466258814d14f1) (w 0xa841f1459f906a 0x19dc33286790b3e 0x21fc1aa819d070a 0x167e44687af106a)) (q (w 0x33f43d7819d1b9d 0x22341aa887f0b3e 0x1f6a2cfc88b106a 0x21746e8822b148a) (w 0x16a643f88351102 0x2ff44e7810d0fcd 0x37542a98b01110a 0xac1aa885f0b52))) (q (q (w 0x15d4528814d0962 0x1ebc41a887f033a 0x222c186876905e6 0x95c2878bb08b53) (w 0x37442ab88850456 0x20d4440885d0aaa 0x1ebc2d48803033a 0x143e2cf888d10fe)) (q (w 0x2534394826f1bd5 0xd54258814d1452 0x15044a1459f833a 0x20d42cf887e8b53) (w 0x25322cfc88b1112 0xd542588dd1049a 0x4ca2dcc555033a 0x16e440140318062))))) (q (q (q (q (w 0x21fc440885d0b3e 0x1ebc444888b106a 0x1462287c88d0a1e 0x1f6a2cfc14d12ce) (w 0x74459045b98636 0x1764202844d17b2 0x19e41ee89850bb6 0x12c41aa838716b2)) (q (w 0x11364c289f883a3 0xa543ed45e18cf2 0x22c06189968c4f 0x176c19b840500ce) (w 0x374448c88cf0de6 0x1ae44c284b1029a 0x19dc33c88c70cca 0x9bc14783870e86))) (q (q (w 0x21fc3ec888110ba 0x156c41a888d06aa 0x24bc60585da8187 0x37ac11586c10e52) (w 0x2174258814d1ba2 0x30c1aa887f1102 0x156c4018835111a 0x16e428740c38f5e)) (q (w 0x3b4467464b8056 0x20d42a9888517fa 0x19ae463865b8056 0x22341aa83870cee) (w 0x157c6ec4685906a 0x192c342866b0e3e 0x20d4446835510fe 0x1ebc06188871006)))) (q (q (q (w 0xbac6648c8a8187 0xaa335c1f717fa 0x192c42546858b72 0x192c2ab82a28c97) (w 0x9bc1c38679130a 0x143c41a888d06aa 0x102a151c84b0186 0x30c28782a30aae)) (q (w 0x212c06185551096 0xa8e0ce87ae8187 0x30e43f884b0186 0x19944678b15066d) (w 0x5341c38677118e 0x152437485708a1f 0x1ade5b583888c97 0x7a436eccc91919))) (q (q (w 0x30c32588868dcf 0x1da418c87da8c97 0x222c01588350092 0x42c4a040498f5e) (w 0x126024884a8ddb 0x8ac4e78d3b0e25 0x53431586670676 0x1ebc15080d50cb6)) (q (w 0x154c4428bfd1a86 0x200c32dc02b106a 0x126401864b0092 0x267c6ba83eb0a55) (w 0x1841f58b3e8a57 0x196a379c99f1aea 0x200c32580490d0a 0x192e1128ae88093))))))) (q (q (q (q (q (q (w 0x1f6c32dc2211265 0x30e0618be90186 0x1a163ed851b1265 0x12602480c305b1) (w 0x2fa2061c4410bd1 0x292c5a042d984de 0xa8e151887e8df7 0xc7428e84970b9d)) (q (w 0x212c15180488a3b 0x9bc13b840a8093 0x1c961ab88028e27 0xca23f3c1e91995) (w 0x1f6a3f9c4b11506 0x238601580490626 0x23841cb82910fb5 0x248c41448e18092))) (q (q (w 0xbf4413492590ae 0x19fc4d483850506 0x26a2496c4d10da6 0x1cd4157492f84ea) (w 0x17c0a3808b0e6b 0x2f5417b82e30762 0x205c6cd81071576 0x18cc3e688470f52)) (q (w 0x1b244ba86d30cc2 0x250e25888c285ef 0x24b24a6c0350265 0x1344365898513f2) (w 0x74c10185ea925b 0x4142fc892d06c2 0x60c0c280b70296 0x1f1440c87a50f8e)))) (q (q (q (w 0x19fc0a486331042 0x33fa496c4d10da6 0xbf45ea8385069a 0x2844f08087125a) (w 0x134436986330cfe 0x1ea45ea8816925b 0x13443698633125a 0xa8450e492d810e)) (q (w 0xbf45ea8c35118e 0x24b6258892c92a7 0xa0c4b3c50d14ad 0x26ce17e83890b7e) (w 0x216c41689530f7d 0x32ba496c087125a 0x2f544a9c8c70d92 0x230c41587bd13e3))) (q (q (w 0x256c4f887c693eb 0x54c0a880a1136e 0x24b604389f5125a 0x176c1a68ccd02f1) (w 0x22ec07285710a82 0x28425884290de2 0x9ec0e949f993c2 0xe141c382f505f2)) (q (w 0x27e40a886f09407 0x18ac4c289e10142 0x260446187bd17aa 0x28cc043892d08fe) (w 0x17aa496c1b90312 0x20942b989f98a36 0x28262aa8557104e 0x283e33e8945195d))))) (q (q (q (q (w 0x1ea250ec275145d 0x27c65078a1d13e2 0x28263d2808d1412 0x1ea42588b771439) (w 0x28244f8c9f1011a 0xbf40468afa9413 0x20b43df8a2f84ea 0x27d2504ca0910b6)) (q (w 0x282650487bd011a 0x108c17a82f91839 0x290608389d91276 0x230c3de8275011a) (w 0x21dc45487f110b2 0x11fc23e84771302 0x62449680791412 0x292e219857c925b))) (q (q (w 0x26a4528c34d0c79 0x283252bc26f0962 0xe240c1830b0112 0xd7421a867f0c66) (w 0x26a455686d306c2 0x1f1c00e84b109a2 0x295c09c815302a2 0x1f1440c88170f4a)) (q (w 0xe2252bc26f1042 0x299617e8a0f941e 0x14240f2850d1239 0x13dc2fc88530c86) (w 0x22404581470792 0x76c5ea8abb08e2 0xbdc319897511b2 0x134436986c90d9a)))) (q (q (q (w 0x211c3d481070962 0x295c0f2ca650f9a 0x2476125826f065e 0x30a452bc49d09a1) (w 0x25d44a28abb14cb 0xe2433b867d118e 0x216c41687bf05fa 0x51c0828a0c955f)) (q (w 0x60c0c2830b0296 0xd7433f86330712 0x134449786d306c2 0x1e94497c08d0962) (w 0x20843e28819102e 0x2abc48e807913e2 0x2fb40e9491d84de 0x2b3e55d82f91587))) (q (q (w 0xd7433f86330712 0x13444d486d306c2 0x1ef44fa808b0962 0x1fc442c88c31056) (w 0x9bc48e88771152 0xbe41b08ac2923b 0xe241c38abb0596 0x1b2c33f8633130a)) (q (w 0x51c4034ae98da6 0x108c3238aa30bf6 0x2904044808b0962 0x1fc442c88c30f7a) (w 0x11dc4c088771152 0x9bc48e847f08fa 0x201e0dc8189125a 0x306c0fa84db0225)))))) (q (q (q (q (q (w 0x61407682ed05de 0x136e4f0895313d2 0x8ac496c1db04b5 0x4e4076834905de) (w 0xe1c0c18185069a 0x254e33f864f0c66 0x2bce4a986d3195d 0x2bee26d807904ea)) (q (w 0x334a580c9e11a39 0x1e4582c557178e 0x1e7c3d584b11602 0x2345198078962b) (w 0x2bee58a8afb010e 0xbb45e382b310ad 0x61403c80ed0aae 0x18cc42387cd09b6))) (q (q (w 0x136e25884d10da6 0x278413581f50f9d 0x136c043808d0ffa 0x136e57d87a913d2) (w 0x2bee00781f50db9 0x54c66481e91a49 0x2bec4ad8b158466 0x13d42bf4b41915e)) (q (w 0xec425182d717a6 0x171c34486510866 0x14342df84ad1322 0x22f421384030ae6) (w 0x1c0c38c84d10852 0x9d44a986b50da6 0x1efc5a08079011a 0x21ec456885b1186)))) (q (q (q (w 0xb5e4f4832f09b6 0x1b5a26dc2331709 0xbbc076810d0762 0xd1c1a482b304ba) (w 0x7d436b4b4193d2 0x10cc17682ef0566 0x4e40c084a501da 0x34744f484b11682)) (q (w 0x23bc1364b4189b6 0x85460d823301da 0xe1c62887a90f9e 0x25d435c8b41069a) (w 0x1b4c364867f0c66 0x241c13789e9195e 0x3b4043893a91df 0xd3410a8c1b04da))) (q (q (w 0x8cc0a984db1a4a 0x216c45787bf1683 0x27a448388ef12b6 0x266414c48ef84de) (w 0x2d6e1858b5a96af 0x1e4137808d15e5 0x2dae5e38cd095e7 0x1eac3cf84b11609)) (q (w 0x23bc03c8af3160b 0x3b41d84af385ae 0x8545c582ef1182 0x2344a986b50532) (w 0x1e41378af30f7e 0x245a579c2d711de 0x18cc42b81850566 0x13442ab86d3178e))))) (q (q (q (q (w 0x1ea442387cd0962 0x2bcc3d4885b011a 0xb5e16b88ef00f2 0x7a411981531a49) (w 0x21e457d86dd0de2 0x1294032868291df 0x150416784330942 0x10a445d84230ae2)) (q (w 0x21dc23b847d0962 0x1ca4360847f1152 0x9d4046895315e7 0x1ef465c88ef00f2) (w 0x2d0437848ef88fe 0x2dde13789e9120e 0x19dc1c482cb0621 0x1f8414c88c70406))) (q (q (w 0x198c5ab86f100b2 0x12c4211863b0c8e 0x21dc4f482d3022e 0x254c39487f11152) (w 0x2ddc03c808d04de 0x198e477831190b2 0x32e442c88c30f7a 0xb5c23f847d08ee)) (q (w 0x6240dc880713d2 0x174e2e984d08fc3 0x1b24477c5bb070a 0x18b446388d90cee) (w 0x19dc38788ee96af 0x23be32f87e3128a 0x2dde5ea8ceb1b35 0x133c4b08599055d)))) (q (q (q (w 0xd1c003834d0ca6 0x17c01382a1018a 0x2aec6cd82df0272 0x23bc398810717aa) (w 0xcbc39c82fd16ae 0x1d4c399873f0312 0x6a003c47f0e7a 0x194e3a48afb162a)) (q (w 0x1d3c15984d70895 0x12c42ab874b178e 0x1cdc58ac7330e7e 0x6a329c6530e6f) (w 0x27a43a489071682 0x6e4329873704de 0x27a439e81890e62 0x1d4423f80070ca7))) (q (q (w 0x74a39bc7e10ea6 0x261433b868b0596 0x231c211827b04fe 0x12c45ea8a410c56) (w 0x1fc43f0c8a910ee 0x2d0610e83269483 0x201c003c0070ea1 0x9ac0508c46900f)) (q (w 0x2e164f08bb304ce 0x34345ff8c85114d 0x98c6b084cf03b2 0x7d41a3834b069a) (w 0xbcc4f08b8505ca 0x7d40ec8bfe85cb 0x5440c18087170a 0x2d5c172813902a6)))))))) (q (q (q (q (q (q (q (w 0x9bc50742e585e6 0xb946254b8585e6 0x283a172c189170a 0x624172807904ea) (w 0xbc2172c1b905e6 0x5c0068013038e 0x22f2507c11303b2 0x22bc5074b858852)) (q (w 0x9b2172c47f05ca 0xb9467a4ba58142 0x201c18c812318a2 0x1d245074bab8e6e) (w 0x48c40383191756 0x2543e347378e6e 0x8d41348a17190e 0x2afc3bd4807850e))) (q (q (w 0x201c17e8b571576 0x201e23f863d0272 0x2aec268815b0709 0x1f8c30189450cee) (w 0x294c114415b8cbe 0x366c31681db11b2 0x1efc17e815b16ee 0xde4403882d0f3a)) (q (w 0x201e23f828700a2 0x23bc55d8b3105bd 0x17ac08382fd16ae 0x2cc623f8379189a) (w 0x22f25d5c379068d 0x14342b4826f0ae6 0x236433b85bf0712 0x15a60c0862d118e)))) (q (q (q (w 0x1efc17e8107027e 0x2cc45d9c82d0f3a 0x1e82403c47f100e 0x2cc626886d30c66) (w 0x2efe46184bb1056 0x2b525e4c09d1465 0xe1c45d86790a86 0x1fc443b826f051e)) (q (w 0x150c5e487368a87 0x12ec41582f905ea 0x11dc23e88c306c6 0x201c3cd87bd177e) (w 0x150e0c48737035e 0x2a6c33b88c70f41 0x1e6c41587bd0a86 0x6bc0c488071186))) (q (q (w 0x12ec59845438e6e 0x21643c3881708fe 0x2ba403c7a910b6 0x2b5604d8571010a) (w 0x9dc365844d104d 0xd8c5b484d104de 0x113623f87830976 0x23bc6cd82590309)) (q (w 0x113417e810716ae 0xbf455f444d88fe 0x11fc22687a50ef6 0x2ece23f8bb3089b) (w 0x2f5455d813b0601 0xbd43698bf10c66 0x12ec5b48abf09a2 0x1a2c20285da8277))))) (q (q (q (q (w 0x2a6c5dfc2f517e2 0x231c4c28677070e 0x11f423b87a10c56 0x1ef425d83630276) (w 0x1fc4461879b1056 0x1e45d988771152 0x6bc0c488070a86 0x154c3cb413b8e6e)) (q (w 0x273c69185438f2a 0x2f263778233012a 0x2f6e5c58cc90dad 0x302e5d582b31875) (w 0x21c176834304d1 0x4e40c0818301da 0x2f6c0f48c0b1602 0x1b2c31989851452))) (q (q (w 0x2da4268826f0da6 0x27a45e484bb06c6 0x27bc4d44b01920e 0x9bc0898345069a) (w 0x254136826903d2 0x2c04457895b0466 0x2c0648389e908fe 0x231c2a2c0ed0a89)) (q (w 0x44c33b82ed0696 0x9a40f4826f070e 0xd8c119809504da 0x230c3cd87bd0de2) (w 0x27a44838b011156 0x1b403980ae9603 0x26641bc86ef0692 0xacc5d5407380a2)))) (q (q (q (w 0x2f265148799015f 0xd345edc113068d 0x134436589851792 0x27a403989ef0f26) (w 0xacc622879880e7 0x18cc0c080ed05da 0x27bc5e4c4d10da6 0x2832605c47f0272)) (q (w 0x5f4237830b018e 0x25d41c4808f0122 0xd841ae867f12a6 0x2f244d486d30d92) (w 0x1e443c4847f09a2 0x1cc13789ef0efa 0x2c0403c877b1816 0x2cd436b407388fe))) (q (q (w 0x229c089899906f2 0x2cd65d589e90566 0x229443985f917e1 0x3fc17682b30fda) (w 0x604047809101da 0x2cd409c8b050306 0x1b2c31989851452 0x2afc26883070da6)) (q (w 0x1cc25d836316d2 0x1ce23f8b0100f2 0xd2259ac42d1b75 0x302e11c8bc986f2) (w 0x302c4ad89990225 0x1cc45789e91756 0xacc62288c09827 0x18cc0c080ed05da)))))) (q (q (q (q (q (w 0x27bc60ec4d10da6 0x1cc3df8c130272 0x2b340e3407388fe 0xbbc0fd8d809827) (w 0x302c3784c23821a 0x2c0403c89e91846 0x308e0c481af00e6 0x3b40c08a790c55)) (q (w 0x312e09c82b305da 0xe1c63bc2530305 0x2cbc360867f0c66 0x4e462588bf0866) (w 0x1ef425d83631846 0x1e403988c30f36 0x2c060d781891602 0x84417fc4ed05fd))) (q (q (w 0x15ec2db836706ca 0x215c2c78a290b76 0x1f3442782a10566 0x1b2c4c286c913ee) (w 0x12ec26886cd11b2 0xbb42a28baa89db 0x1344369863309da 0x216c3c384bb08fe)) (q (w 0x2c043d484ed90b2 0x1cdc0d781890276 0x1e045a08b768277 0x2d5c477844d0f06) (w 0xbcc23f8abf0ef6 0x151618c8a0e889b 0xbcc55f8793089a 0x10b4597444d88fe)))) (q (q (q (w 0x16342c788571b76 0x1b3435c88d90b76 0x201c25d84d10d92 0xbcc22687a90f0e) (w 0xa845d5444d88fe 0x201e16f81390f03 0xbcc083815b0ad2 0x56e3ce885b08fe)) (q (w 0x1efc0ad85451059 0x20aa0adc44d115e 0xc6467a444d8f42 0x2a6c33b88c7089a) (w 0x2164461879b0f7a 0x4ec179812302b6 0x4ee0c48737035e 0x25d42c4842d1851))) (q (q (w 0x258444b86770b1a 0xd1c1a684cf070a 0x9fc506444d8f62 0xe240a480c706c2) (w 0x19dc55d8c29070a 0x2240458603129e 0xb7c61a865f0fc6 0x1f74447844d0542)) (q (w 0x11363d8810710c2 0x2340ed890313d9 0x1f8c5ea8d9b010e 0xd341c28677118e) (w 0x9fc5614737868e 0xe141c4814906c2 0x22c30186771576 0xb7c61a865f0fc6))))) (q (q (q (q (w 0x41c43087dd111e 0x1cdc22648ef8f62 0x226c47782a10f62 0x284135444d9132) (w 0xe240ed807904de 0x252c33b8d9b143a 0x2aec3ef862d118e 0x113409c815302a2)) (q (w 0x1ec444c881f1312 0x8e43ef444d909a 0x361418c899913d2 0x27dc52547378696) (w 0x2a41f0804a91df 0x41407f85f900ba 0x1763068183030a 0x1e4306c9071355))) (q (q (w 0xd240e9805d011a 0x1761a6836106fa 0x23bc309871f1452 0x21843ee888f022e) (w 0x225c2c782b10542 0xc2c18387370566 0x2b0e477870e93db 0x159c13785711129)) (q (w 0x21342eb83870a82 0x1742b3c71f0cee 0x223c08b88ef0c26 0xac415088610fba) (w 0x1cdc15988970b1e 0xc2c18387450f62 0xbfa02ec899109a 0x1bf42b3857b06c2)))) (q (q (q (w 0xc2c02e862b118e 0x2b0c2dd85b7060e 0x163c15087dd111e 0x213439b82b3112e) (w 0xc646c2405d9132 0x1024122877e85ff 0x52438f85d7070e 0x100c23c44098cee)) (q (w 0x27b4204836103a6 0x21843ee888f0616 0x163c47786770292 0x1cdc15082b3112e) (w 0x1e4306834888f3 0x11e41c289f3069a 0xac415088ef0cee 0x1cdc15988970b1e))) (q (q (w 0x18ac37e8a4a88f3 0xbfc02e84790acf 0xa8415988970b1e 0x1d1444c81890e6e) (w 0x361202ec84d0f62 0x54c0a887df1332 0x226c0c4844d00ba 0x1760dc813b0e8a)) (q (w 0x231c3f188071575 0x26240838a9b0cee 0x21343c787b1103e 0x2bc42db44799136) (w 0x15042418409112a 0x175c185826f097a 0x2a6c0a483870bb2 0x23bc33b870f0e3e))))))) (q (q (q (q (q (q (w 0xa8415988970b1e 0x1f744478bab0813 0x21343c7836310c2 0x29e444b44bd9136) (w 0x26144f78a290c1b 0xbb407681810c56 0x1024309c1391136 0xd8c43087dd111e)) (q (w 0x2f2a204c89b0f1e 0x5742cc859700b6 0x18941b18a0102be 0x45c4f78a9b0cf2) (w 0x226c09c88610fba 0x60c08280ff0f1e 0x2a6c33b88c70302 0x12f409c840905e6))) (q (q (w 0x6bc3c787b108f2 0x213444c889b00ba 0x1e202dc1890276 0x176129808719c6) (w 0x26a45ea813b84de 0x17342e584750076 0x148c413440993ce 0x1745ea44bd8bd6)) (q (w 0x11d42b285cf097a 0x25141c384d104de 0x176439487270cfe 0x1764f384090b1a) (w 0x26145cb44098962 0x12f646386c90c56 0x16661cd839f08e5 0x10243bfc4b10979)))) (q (q (q (w 0x93c13580788813 0x93e137808703b6 0x1cd60e180c50e69 0x201e1a3834d0811) (w 0x1022477c23500f1 0x2fac20f44098312 0x102402d49ed92ea 0x11d452b846e8813)) (q (w 0x253c4a285cf1576 0x30d432f813b0c06 0x41c4f3837d05be 0x257c2918c268277) (w 0x11d453b4a578b9e 0x29de5ea8a57118e 0x5e4364806f13d9 0x295c23a812909a2))) (q (q (w 0x44c2588a77010e 0x16c4f381af0312 0x201c1a681070692 0x27b6204818900b6) (w 0x44c561c03b14ad 0x10241a6834913da 0x16c4f38189100e 0x11dc21186468813)) (q (w 0x109c25b480788fa 0x343422549ed89a2 0x11d42198a571876 0x4e425884d1094a) (w 0x18ac4dc834502a2 0x4e455d88c70d92 0x944133807895e3 0x30da5a0c1db04de))))) (q (q (q (q (w 0x17342e785830a46 0x12dc46d864696af 0x23ca25bc47d08ee 0x11dc5ec85d509be) (w 0x2aac26883fb08fa 0x2d041c383610962 0x15d40df820705ea 0xd0c15d82e305be)) (q (w 0x5442d98af10542 0x252c31589851372 0x166446386c90cee 0x4e455d862d12de) (w 0x9fc1c448db820e 0x1574590427f85f2 0x11f423b84df0abb 0x2aac26885d507f6))) (q (q (w 0x1634578cb710962 0x5940c488da96e3 0x17542178b2091b7 0x10a44dc8985094a) (w 0x6043158423084e 0x155c03c4b778962 0x12f25e5c825172f 0x12c40c08b7706c2)) (q (w 0x4cc02785ea96ef 0x17342c68b7701da 0x206439c87c70076 0x5440b188db1042) (w 0x624204813902a6 0x3132027c05b035e 0x10646ab44098a46 0x323c2b948db8f72)))) (q (q (q (w 0x10243a08b0500f2 0x2c144894beb91b6 0x3134611ca5708ea 0xaea625c32f184f) (w 0x594625834517d6 0xd225f5c18902a2 0x2d742b94c4b9896 0xd3462685230e82)) (q (w 0x12c415d88db1896 0x1d04113813296bb 0x278c3dc4c8588ea 0x1e4137828304ce) (w 0x31346428b051352 0x354625834d067a 0x1cc42588b5d01ca 0xa0c613834a8507))) (q (q (w 0x16c0c48beb065e 0x2aea027c04f035e 0x2bc2141c10712f2 0x1664165843317b2) (w 0x25bc33b86c9094a 0x231c21189b9130a 0x41c55d862b0c5a 0x2d76258847708fa)) (q (w 0x16342e484e51885 0x9bc1288af100f2 0x1b246cd85990712 0x26144a5896f0cee) (w 0x18ac31688c71372 0x17262f581071576 0x17ba578c1890272 0xe142f58677020e)))))) (q (q (q (q (q (w 0xf0c04145ef869a 0xd240bc806d0226 0x191a5f5c2a10bde 0x11f423b842309c2) (w 0x12c404984d11402 0x9642fd85f30c22 0x70c2e480c500be 0x9c1c2867d128a)) (q (w 0x25d45ea8d9b0b32 0x19dc08388c70fc6 0xd342f783850bd6 0x6245788beb068e) (w 0xc940958127189a 0x6bc02d804f05e6 0x24e3388368809f 0x13dc062c691079d))) (q (q (w 0x11c41fc8427095a 0x49e23a8b9f09a2 0x49c15d8b570225 0xd0c171801d001e) (w 0x22bc456887b0542 0x18b44b7894b020e 0x4e455d88c70d92 0x195415745c9905a)) (q (w 0x12b421a82f50d16 0xfe46cd82e3084e 0x49c1d884d11852 0x3452b8475173e) (w 0x22bc456887b065e 0x252c00e800f020e 0x231c364862d12de 0x4e42e483451576)))) (q (q (q (w 0xb0404945c9905a 0xa0c1c4838504f6 0x19dc13f85c905e6 0x59455d895b118e) (w 0xcbc09c815302a2 0x1fd445681590312 0x20b43df81af0ea6 0xb8c5a0838684f7)) (q (w 0x18b4463894b0cee 0x23452288128b93 0x17245ea45ef810e 0xd241a681130bde) (w 0x17be1508107115e 0xb8c238802f024d 0x231c4a5896f0d92 0xbe23a81070c5a))) (q (q (w 0x2f5404682351025 0x1b404183b7005e 0x44c52b812902f2 0x22bc456887b0312) (w 0xa843df81af0ea6 0x1d4c0c485ef067a 0x17c2017c7bf035e 0x11c4501842f07b6)) (q (w 0x231c4b786771852 0x2992093c1070c5a 0x19dc33e8975128a 0x2aec0458bed1406) (w 0x2e12093c12717aa 0x49c23a85cf0a46 0xbc1a3834d0fee 0x1fd4456887b0312))))) (q (q (q (q (w 0x20b43df81af0ea6 0xbe02d804f04f6 0x13c01783250fed 0x2f645bb402f80b6) (w 0x11ac23e8423114a 0x13441ce842f0866 0x1b241ae8aab094a 0x18ac46384bd1372)) (q (w 0x44a027c4b10b66 0x3b403c82ef03d2 0x279c0c18181011a 0xc7402741278272) (w 0xc7409382b30272 0x11d44a682ee8253 0x4a400d8653021a 0x4a618e89e90312))) (q (q (w 0x193433a858d16ed 0x49408685cd0036 0x58c09482ed01da 0x6bc0c4813902a6) (w 0x32094c31d13d2 0x278403c427b9332 0x29121dbc26f04ea 0x86c08945ef813e)) (q (w 0x172c09282ef0be3 0x17ce18e89e70b9a 0x1b61a4806d02f1 0xe1c33c89850459) (w 0x148c1338a59045b 0xcf4089821b0442 0x9ec0e5806d069a 0x202c1dc80e70b9e)))) (q (q (q (w 0xacc2f9858d1a7a 0x27a44f381af0312 0x4c6234611863a 0x49408685cf0436) (w 0x18441a582ed05d6 0xc744f489e70252 0xbba094c02f00b6 0x54c363810d1922)) (q (w 0x99c462461193d2 0x86c28f82210a46 0x1b1c036833d189a 0x202c07385cf04f6) (w 0x279c15985f31a7a 0x173a32ac31d13d2 0x49462686718436 0x184432a82ed05d6))) (q (q (w 0x16c017831d0252 0x18462ab88b68253 0x241c177807903f6 0x27a40a9895b021a) (w 0x23449d4655863a 0x296407680790ceb 0x88429182ef04ce 0xd3419e81130436)) (q (w 0x173c13d895b00da 0x17cc69e880b01ce 0x27a44f381890566 0x1efc0d78753063a) (w 0x49433887f68d23 0x195434882ed05d6 0x16c017831d0252 0x4cc2d18af8805f))))))))) (q (q (q (q (q (q (q (q (w 0xd8c25e41298b9a 0x1a4606c81548ce3 0x25362e685830a7d 0x1b4c01d86331575) (w 0x2534501c47509a2 0x1dc4f782bb0312 0x4e41a180d90d22 0xd12348c05b005e)) (q (w 0x280c099494d86f2 0x3344f3801700a2 0x4e44f7815501a6 0x12f402e4a0380ea) (w 0x299614a8a1a80bb 0x6243488a031299 0x1a4601781b900b6 0x204c45b82351761))) (q (q (w 0x1a8421585550aa6 0x129c1f883fb0c76 0x173a350c8ad10f6 0x11ac59748139382) (w 0x19dc46386b90302 0x280e3c18abf1536 0xb3c10285650549 0xfec6cd85990efa)) (q (w 0xd841ae847d1556 0xe241c284d10f22 0x25bc33b86c91536 0x231c4dc89851296) (w 0x41c55d862b0c5a 0x270a578c9ef1406 0x2bc455d862b1372 0x16cc4e1c9ef1406)))) (q (q (q (w 0xbcc19287f70272 0xbc02d81890d22 0x2744898d228d23 0x1fac3db855700f2) (w 0x347a578c36311b6 0x2ab435c84750e3e 0x2bc43dd8433094a 0x4e419783631a92)) (q (w 0x2d063df8af18ef6 0x2d045bbc3251899 0x16c0c481b90d22 0x17f425b4691805e) (w 0x12f42ea836109be 0x17342c6862b130a 0x231c36484d108ea 0xa8417181bf1683))) (q (q (w 0x252c4b785991756 0x270c31682f905ea 0x27bc08385b31576 0x2e1611986ee9387) (w 0x17b4180801d00f2 0x1e443c485f503a6 0x29dc1b0835d0efa 0x279c089805d0406)) (q (w 0x52c0a382b71792 0xd8c02e4bd99756 0x270c4f78bd917d7 0x1e543f587969387) (w 0x182a5ecc5570aaa 0xb7c2ec84b705f2 0x1c0c4fb86610e3e 0x16343c084b78afa))))) (q (q (q (q (w 0x10cc35784750b9a 0x1e243c8877d0f32 0x27bc4e1810717d6 0x270e11a8d268f03) (w 0xbc34881890f01 0x11ac6734beb80b6 0x16342ec89590e4e 0x4fc0c0803b0b9a)) (q (w 0x1e0c25d8363097a 0x16c0c48beb08d7 0x1e4c0894727805e 0xb7c3f186771536) (w 0x2eac2f582a1020e 0x62439382f3064a 0x1c9e348802f00b6 0x173c2c684751021))) (q (q (w 0x1fac3dc48118b96 0x25662ab85550f6e 0x29125f5c47514ad 0xcbc04e8c4d1846) (w 0xd8c0dc895900f2 0x16c611c1890ef6 0x16c5bb8727005e 0x12ec3bd4b778e4e)) (q (w 0x1c9e017872716ee 0x1b243fb8beb09a1 0xd341a487a1118e 0x11f435088c096ef) (w 0x129426884490866 0x18944dc86c902ba 0x4fc3d0862b118e 0x6240dc80a516ee)))) (q (q (q (w 0x1a864f787bf0f3a 0xa843df813f0505 0x62435082f31756 0x2a0c5ea46a18f3a) (w 0x1c9c350882c96ef 0x1a4602d802f0d22 0x1af42e686ff1531 0x10cc55684a508ea)) (q (w 0x34ac15087990d43 0x1c9e1a68363068a 0x1e243be8bd917b9 0x7dc6918c949533) (w 0x348433c4c2793ce 0x94c5b4838708ea 0x309c03c8a999532 0x3fc17682ef0566))) (q (q (w 0x6040c180ed020a 0x1c403a8727097a 0x4e44f7815500b2 0x1c9e18e89e9014a) (w 0xc740c481b915e2 0x27a44838b8495e3 0x44c5f58bc6970b 0x1df43c489e70aae)) (q (w 0x2e1403c82b30f32 0xd8c1a48347063a 0x2e145e44beb869a 0x2fac18e8bd900f2) (w 0x29140928a56970b 0x1e435581131836 0x1aae18e89e913ce 0x11a40e5804d1a71)))))) (q (q (q (q (q (w 0x27a42e68d3d0772 0x94c5a24bc9863a 0x2f2423a89a9188f 0x6e43558c0b0312) (w 0x62418e89ef097a 0x2eac0c486ab12b2 0x2fac5c281b913de 0x1aae578818913de)) (q (w 0x2541198c2704d9 0x155c2aa89c095e3 0x2ab403c84750b9e 0x4e40aa843315e2) (w 0xc744f482b31182 0x43403a895a970b 0x2f264f482ed068a 0x25325c2c9ef1709))) (q (q (w 0x1aac18e8bc90682 0x1aac0c481b9170a 0x1a8609f86a08683 0x27bc4a6c2a10f3a) (w 0x2eac18e81890f7e 0x1aac1a080af1182 0xbe02d802f0d22 0x8844d785571325)) (q (w 0x1b3c2b8856d10a6 0x10cc42a82cf0a82 0x10a41f883fb084e 0x1b2425384a509a2) (w 0x231c25889b9130a 0x16cc09c81810c56 0x321a0c847109e 0x8d403c808d14ee)))) (q (q (q (w 0x1a4640b873d10a2 0xd243488ce914fd 0x205c083873d0682 0x23452287fc8d23) (w 0x12f46288bd5010e 0x1cf4348834d067a 0x89c02a4691902e 0x39c00580d50266)) (q (w 0x173c2d782bb077a 0x215c35784750b9a 0x1ea4083885b0d22 0xc946284691902e) (w 0x1a4642d84b10d22 0x11d42ec893d13d9 0x172c2e785fb0b1a 0x22c3fe8cd5028e))) (q (q (w 0x2aec043808d0112 0x1f3442784bd14ee 0x12c41928817108e 0xd2c1a3834d18a2) (w 0x205c08383410d22 0x6bc42d87a90e7a 0x1a460dc83418312 0xfec103847d11e5)) (q (w 0x13441b38365085e 0x12f459784a705c6 0xbcc4dc894b0d92 0xa0c315862d118e) (w 0x41c25d813f0f42 0x1f3442781890542 0x81e42d8787108e 0xb3c53c82490ab9))))) (q (q (q (q (w 0x10cc1fd847d10ae 0x2cbc25384d1085e 0x231c4dc89850d92 0x213c09f87a10c56) (w 0x62410384bb108e 0x1ea442d87870b66 0xbc02d88170682 0x4e45838126840f)) (q (w 0x17641a6806c824f 0x27dc13d871f0f9e 0x163469e857d01ce 0x215c21981270be6) (w 0x21440c482a10566 0x1b618e89e910b6 0x4942e7821b18a1 0x49e18e82ed05d6))) (q (q (w 0x49c42d84b100d9 0x81c02d81b90f52 0x215a036c02f0e7a 0x62415082b30d42) (w 0x1e1c25d87a9063a 0x12f2093c85b035e 0x1f3c0c080751a6a 0x2eac076810d0272)) (q (w 0x27a40c4812705da 0x1e1c25d87a9063a 0x1b4093c85b035e 0xbe02d802f040e) (w 0x155c44983d518b9 0x252c5cd406d900a 0x2f54316806d040f 0x1b60838805011a)))) (q (q (q (w 0x23449d834d170d 0x29146c24341900a 0xedc1a08233013e 0x36140f589028683) (w 0xd043ef806d0142 0xa840838189056e 0x15f42c68dd68683 0x155437e8893112a)) (q (w 0x24c431582f30aae 0xd96083808d17aa 0x36145ea80871489 0x41c50b834d0b92) (w 0x2254367889286cf 0xaec11a8366876f 0xd9403c82a1103e 0x6241a088970866))) (q (q (w 0xa8440f87b10e8a 0x76c1ea8b428683 0x155412d8893112a 0x23bc13a808d0aae) (w 0xd14317822b0c02 0x5440b281810fbe 0xd9e0c4813902a6 0x23bc2aec2750ce9)) (q (w 0xd9c1a58347069a 0x41c1a087b10312 0x213402d87b10372 0xd060178745103e) (w 0x375a1b3c2a11735 0x261444988950d66 0x18ac2ab855505e6 0x27bc4ee87a10506))))))) (q (q (q (q (q (q (w 0x225a33ac78f1136 0x26e453c8b2f0866 0x1e8415089318c56 0x226c4f789dd0cea) (w 0x8d42e446758f1e 0x226c3c783630f42 0xd8c33a8079020e 0x17260c4889b0f1e)) (q (w 0x27bc4ee89310f41 0xa84498c78f1136 0x1e3c1b181890b92 0x6bc3d885c99136) (w 0x213402d881f0682 0x375c44a4341805e 0x155c2aa858d1126 0xacc44b84330afa))) (q (q (w 0x1f7a2bec7030542 0xbb40a9893d821a 0x15f24f6c9e90e6e 0x29fe13a808d12a6) (w 0x7a44058a6b0db9 0x26ac0a98d250be6 0x29fc03c89070fbe 0x6243d889ed0566)) (q (w 0xbc4318891109a 0xd0402d831d13d2 0x2d0e01787450372 0x19fc3198c47070d) (w 0x2e6e1b1857d170b 0x1e44838af10fbd 0x27a444d82b31736 0x27bc2ec4907863a)))) (q (q (q (w 0x1734315858d130a 0x3b409281390302 0x62448382ed1756 0x1e3c1b187b1063a) (w 0x241e44d884d035e 0xd0402d802f1686 0x8841f48054805f 0x134423a8ba70252)) (q (w 0x60446386c9083e 0x3374413405b8646 0x45415d805b020e 0xe4468b800900e2) (w 0xd0c06c833f02aa 0x1e42aa83230272 0x23409f872e80b7 0x12f401d8bd50302))) (q (q (w 0xd24089834d16ae 0x29da094c32313ce 0xa4c561874d011a 0x279c19e83910226) (w 0x2d5a1a0c5550646 0x4a408981070076 0x4a619189e70682 0x44c0c28d5911ed)) (q (w 0x279c1a4834d097a 0x1e42ab83230682 0x1e0c35088288683 0x16c0948341020e) (w 0x16e03c83230542 0x2a7c26b82931ac9 0x155c2aa88b7117a 0x16c3ce86a11182))))) (q (q (q (q (w 0x1e419182a113de 0x266c103862c80b7 0x36419f81550302 0x9a2094c2a10272) (w 0x81e11a8349071a 0x12f41a6825f0721 0x4a4103808717aa 0x2d5a12fc189020e)) (q (w 0x1a8441481131586 0x62412f87830076 0xc8c4f382a10362 0x44c50d88bc84bf) (w 0x279c3a98429131e 0x16c12589ef04be 0xc8c0c481b1036a 0x375c2c1850480b7))) (q (q (w 0xd0619e826684bf 0x2cc202dc05b0f45 0x22ec3cb83e988fe 0x11fc65c8cf291ef) (w 0x263e46386c909a2 0x1e845ea808d0e5d 0x2bcc149898e95e3 0x231c36484d10c66)) (q (w 0x11fc47b87511186 0x231c36484d10aaa 0x2d12598c9ef15e2 0x1e0c53e84d111d6) (w 0xbcc4bc4b439302 0x2d0c0838b3115e2 0x25e64f782a100f2 0xb8c1c881db0681)))) (q (q (q (w 0x18b44c7894b050a 0x81a4c7c1070542 0x81e0c48bd5010e 0x81a598c47f09a1) (w 0x41c09489ef131e 0x2cc467a41298312 0xc7c16f865f128a 0x624083812905e6)) (q (w 0x4a60d889ef0542 0x9ac3e381eb0bd5 0x21c15b8c3d13c2 0x18cc2198b451052) (w 0x134409f86d3155a 0x4a441189810f06 0x6c40c489ef12f2 0x1d4202dc05b036a))) (q (q (w 0xa043dd412988fe 0x1e8a103c7b911b6 0x28c55e405b80b6 0x14841f8800b0032) (w 0xa7455581550a2e 0xe4409c807514ae 0x12f41a68347068a 0x2e9c31589b90646)) (q (w 0x231c36484d108ea 0x11d45d389c10147 0x1b2426885570aaa 0xa0603c8af1118e) (w 0x20b453e80a31689 0x28e4f782810f06 0x12f41a682350689 0x10a43cb42818646)))))) (q (q (q (q (q (w 0xd1c1c68c431436 0x2aec3d081390e5e 0x6d40d881890502 0xe3619185b3181a) (w 0x27142b985231885 0xe343a98429117a 0xc8c2d98c0d036a 0x33542f5438d8496)) (q (w 0xa045d38b45010e 0xe343c1882d0076 0x28c4f781b10312 0x6240d881b500b6) (w 0x209428b88268147 0x28e05187a28503 0x10b421989bf117d 0x22d4461879b165e))) (q (q (w 0x1b24268855708fe 0x2bc431588c71372 0xe3603c89ef1686 0xb3c53c82491641) (w 0x10a42118433117e 0x1e6c3a8813f165e 0x11fc23e84771152 0x25bc364859909a2)) (q (w 0x18b446389b9130a 0x4e45ce42cf8c56 0x62408382cf1576 0x9241ff82a4931f) (w 0x176416382110906 0x2d842dd85b70baa 0x2364216842f1556 0x1b3455686b9130a)))) (q (q (q (w 0x134409f86c90d96 0x20644c087831056 0x6244c788210f8a 0xfa4416421193de) (w 0x27bc10888c30f3a 0x1e8c0c4838d0312 0x6d40d8805b0146 0x28e291811280b7)) (q (w 0x84626c833d1565 0xfa63cb86a11171 0xffe39786a10e9d 0x2e9c051842907d1) (w 0xacc150831513ce 0xbbc2f885ca8147 0xffc05181251016 0x6c40c482a10566))) (q (q (w 0x28e18a89e7036a 0x86c00981d9038d 0x4940868ba707ff 0x279c4f482ed05d6) (w 0x6c44f780a3062a 0x1f5a051c02f00b6 0x60c0c080250112 0x10cc59786c10c66)) (q (w 0x1e6c45f8647027e 0x11dc43b88a90fe2 0x1344211842708fe 0x279461e8c42804b) (w 0x120e043808d00f2 0x23141a6866f1539 0x85410d81e90722 0x3b417781131a8a))))) (q (q (q (q (w 0x18cc4c28483030a 0xacc01286d30d96 0x19be09f8c448be3 0x1d44397874f08fe) (w 0x1ae42198b2e8d43 0x17c43648793114e 0xacc4f786a1004a 0x1e744f7866e804b)) (q (w 0x230c23f85f19182 0x602012c2b3004a 0x11fc3cd813f059e 0xbac3908c12859f) (w 0x342424186a08cdf 0xd1c1a685d90cde 0x26140c281810272 0x134436986cb0c66))) (q (q (w 0xb3e17680ed059e 0x2a123ebc02513de 0x230c23f898f827e 0x4344f787d70f3a) (w 0x28c01282ed01da 0x27a40da81b10312 0x1e8c017805b062a 0xa141a0405b805e)) (q (w 0x279c08981e91a2a 0x10a423f88ba8147 0x351c133434189a2 0x2ec444947d7850a) (w 0x1b40f087df0472 0x145c12f406d900a 0x36143eb806c84bf 0xfc40ed8897056e)))) (q (q (q (w 0x2cbc25382e30866 0x18ac31689b91296 0x226c4f789dd0f42 0x1ec440f81070f1e) (w 0x3612036c7450542 0x1b603687d7863e 0x14144e2c51f1b09 0x26fc44949e189ae)) (q (w 0xd346d48a25085a 0x2796083889b1262 0x24c4219834d1b51 0x279444b889b020e) (w 0x16c03687b1103e 0x62401781b1036a 0x1b6017805b0fae 0x120c5a286330af9))) (q (q (w 0x28e05188051122 0x22642c785671689 0xc5444884830146 0xacc44b889b0542) (w 0x86c00940a38f62 0x184c5e84483974e 0x4343ef89a7069a 0x226418a89e905da)) (q (w 0x49408687df0906 0x27a405182ed05d6 0x1d143d8806d062a 0x6d402d88910f1e) (w 0xbe0c4802f0362 0x23402dca771585 0x16640df8ae880db 0xec083813b05c6)))))))) (q (q (q (q (w 0x1b244ba86d30cc2 0x137c051c47509a2 0x1b2c4c285d90baa 0x172c23a858d09a2) (w 0x21c0458cd50b9e 0x120e28f85088277 0x1b403c813b00b5 0x16e4f382a10226)) (q (w 0x4ee23a8b770075 0x31c0df84f716f5 0x1664238808b0112 0x2f5455d82e31852) (w 0x18cc330897504fe 0x41c36986c90cfe 0x31e23a803b09a2 0x28a02dc4ab00b5))) (q (q (w 0x335400d85cf003a 0x28e02e87470466 0x28c03c809117d9 0x74c5a080871576) (w 0x80c53b836106ba 0xa8415b811300ba 0x1d1c399873f13ce 0x2cac25b405d8e72)) (q (w 0x1d3c357843308ea 0x1ccc39f82a100ba 0x12ac39c81070e8e 0x1b4477405b80b6) (w 0x16c3a989e70226 0xd2425581890d22 0xbc0dc816d02ce 0xa24574834080b7)))) (w 0x21dc45487f119e6 0x9bc48e847f1972 0xbb 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,41875712380232054693728072333961912336),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(18,23021416343095400458760059978073857048005549752351),(21,12483739734),(23,9298149907882778501207),(24,65288783350142316842180743),(29,14564114486),(36,12886425686),(39,3200495897439476820895091638429155662739226641),(41,11677868118),(45,23021427492106870256385401012185432180882368290847),(46,6957796154905180391234819900184792873707391211815073101358348459309146118),(48,1139547611231649980),(55,13624279181),(57,188591442671487147958897042823464713310313705302925344),(60,1425454),(66,130302598029450),(73,2515266397298923014271456770277404),(87,76171292618135405923106970),(95,75264598474125004972081320),(97,106394807241541537069989920),(98,252569994259103259350857695238),(99,295395336391900231940293140507900074254353),(101,65289816507427531120648328),(104,26599578080260235488075790),(110,116010960470195),(121,792729753027199111),(136,12215058583),(137,15302287528),(147,343046001972360465467735976998141411647552),(148,9150233632238566301712),(150,1711436585663037537),(157,537320986753730234229943689230),(162,616566985867709923645450584096),(164,11806479223652350337056),(173,2810231487028109254308088269959878723219677216),(210,702614870398582801),(214,9664208929),(222,80273610948643),(226,23757373539),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(232,170161124192878029081595670322694876168224),(233,14905419600110310195234),(234,873791246241448070),(236,1597608),(238,117570471175457090184601610),(241,14351810109017361276934),(242,17540049185945191306667211624626085740810430840849),(243,10847144912192706764806),(254,819750800968704134),(255,9187564044322335940742),(256,1035927981128999046),(259,8855000171860634304542),(260,136901614051414),(264,8929260063506117845131),(278,37783211944467164335308832),(280,1342097980676988938),(285,15435743279),(295,3288653839),(303,75264598474125005106340006),(316,8855301942176215605295),(317,125356607742087),(318,5050921703014699591864946821349550),(319,11806208971389213605905),(320,9187527987483609186358),(321,26296202859679909463449626),(333,72542633510316360774828172),(337,5771894817),(338,277331515718200797126260490274),(341,1044962122311000233),(342,11289920813158069854226),(343,11289920815357093109778),(348,1139547061408899260),(349,133053122240658),(350,133053390676114),(357,114859759342597481028821024),(359,103679242064305492200938907126990390958931492151916091903630901279),(363,188591442671487147958897045299344754879494768822583313),(364,16980516913),(365,1121528813869506649),(370,1544941098364822717440414285902300581746132312901238136849),(379,480510607255962104344923769500960609796113),(383,101717107744864),(384,122406174417886809864421391),(386,11806208973589042167833),(392,6847300813489863494037125427488244191538447785530147194739164869522874385),(404,10551803348380549373969),(405,9150670529787174715544),(409,9335147008513138966702),(416,871584749912597875665628561425),(427,139104931725359),(428,160950341171361687691292172326),(434,338940347053020866077598787249129411305489),(435,1396214301983170582),(447,309521584107519482296655028257),(448,70126220951324129169359015),(454,343045835616014610675760420805399843962911),(455,626472622208483092661764014127),(472,1540294300385599510),(473,14794739153262386675778),(475,1121526057104359520),(485,1139547611231781084),(486,240188176162094098593387642902),(487,1468229558448218118),(489,111064164450439),(491,1121530463808970968),(492,19647258443769736931434535),(497,1414163272303001631),(500,2776772210428814272739523325107517744671359007),(505,181424519471114),(511,1049464068711268486),(516,136905372803102),(517,1121493071755526230),(519,1080992019110232231),(521,56825417187140972093505674),(524,16309346334),(536,1085497268072095830),(539,12470512451469814947858),(540,4464634531228745654297),(541,16242082003),(542,14228807826),(543,16242073746),(544,1585388571379564576),(549,133605830836370),(550,41875712380232054693710031546501824529),(551,1135043461848555698),(565,338951813388942585613969875524962543206431),(572,5111781296415045738977725579452448),(577,1121523314097201318),(581,4125806661722910733110137307942499683458711586),(583,869298093920854161),(585,4929076197964259311402549520973838),(588,3579082729849386254368),(593,1540294300385599558),(604,100065759379479),(606,710652844971044110869247524896),(612,16913244316),(613,1094477526070509718),(615,309521584070535900715876286496),(618,1621353595046060072),(620,16242229475),(621,846779546028187787),(630,2810231487028109251840368551113271888444653599),(638,1085494519024451751),(639,136355079839911),(640,3247018815225405685786),(647,455617245211614288446318968863),(649,4464580488031405129753),(650,13282160193960348811304),(652,1032515441575152631512595652639),(654,1121523314298642585),(658,34759864332708323501744142),(660,1117024664621465768),(661,76473745663680668939780273),(662,1117020816129196200),(663,9150666051479267508390),(673,131956831649820),(674,1026922432148218006),(675,1639371844329504812),(679,3394592767815082098710),(680,138554573168844),(684,213862528630830),(686,19647258389713345988182033),(689,139104933011687),(692,41873197185623791077024988981063008278),(704,3394534208924291514394),(712,13872496542212319518776),(713,127008761110663),(714,337788664958500870),(716,188022327369750),(717,13724918087124272185396),(718,13724936101522781667380),(719,1032536902406527520762688397343),(722,139104060145757),(724,71633467020665991259979826),(725,1117027414004564156),(726,136355885498580),(727,138554908754132),(728,138555110105300),(732,136901614297174),(736,47282154250255),(737,111612913737874),(739,511805285337479959051515661745160391819330),(740,41875732650254398975193741295681462303),(745,106390084339080283384422432),(752,11843895159597141033020),(757,12215189558),(758,14351864145614343323654),(759,96218677321867),(760,5111766430251917265286124487835679),(761,9187577527633762853017),(762,14315123789751604543522),(763,2312442300355490579888528234397714),(764,14942159955973048975366),(765,15089733908562725388294),(766,15089887040847405711394),(767,309521584070576447955929595929),(768,3481903),(769,3514655),(770,3547451),(771,11437499272096421175318),(773,123617277192009961460531234),(774,1032495794575179481831784808474),(775,36573843362462369485094960),(776,138553901154351),(778,3481873),(781,3350805),(783,3449113),(784,3514649),(785,3547417),(786,3416349),(787,132503030603862),(788,127558852468871),(792,16926990841650492131713038),(793,3547423),(794,2271889873848535090615370251567138),(795,14647165183078376472610),(796,14794739135668052885538),(797,14499591248083033849922),(798,103366643802266),(799,102816082608267),(800,14352026281799475060742),(802,1044962120431968425),(803,15052993570294320398402),(804,2711851),(805,1040455771153162409),(806,80273610948675),(807,3547439),(808,3186995),(809,2141126100845352666231572266573750998072483856),(810,623997042332009197836531081340),(811,36272091640008663909163026),(812,309517654212968340240143417392),(813,139104395600041),(814,126457260597382),(816,3547447),(817,459514579059580614599902138661613377017414953095973788270147474613434616291516433),(818,3383611),(819,3416379),(821,8523269561548874842287),(823,41875712506501938774722934555836301446),(824,5821668106002793356240876059492381),(826,41875732573482468949118597175949131807),(831,3547457),(832,3187043),(833,3689727158897085054986),(834,139104396042326),(835,14647165200672710262850),(836,3187015),(837,14942313105852063088706),(838,1139516820946133145),(839,869291496448458905),(840,343046001972360465165504522093934362157120),(841,3318087),(843,1094504467326779566),(844,129757540204718),(845,1121528813870399686),(846,869287647553724561),(847,1121502422637977753),(848,41210976598737292929888115818592722960),(850,3318097),(851,3187027),(852,1121523315976298665),(853,2810232848157576933111693234285283077327085633),(855,34760196396650438494257174),(857,1711502556964552764),(859,67132504457823135167041255073621753888),(860,3383643),(861,2842911),(863,3514715),(866,1094478076094660755),(867,80273610948638),(871,136905372827879),(872,96768768655505),(874,1035908187906162790),(875,1089951383434608754),(876,1080944184179867760),(878,7158165463547868733606),(879,3481959),(883,7158165463547868733609),(884,132503030849622),(886,6752197464743073595478),(887,702641815480746012),(888,1116972981198831736),(889,626472924476817976968210743453),(890,1139516821147689113),(891,3579060201952221806617),(892,1292566082363998234),(893,626470506366937860168910078109),(894,3416435),(895,3449203),(902,1414199006430904349),(905,9186937963152710967343),(906,4464548965583463874585),(909,10551929455767185514521),(910,11806208973589243494429),(912,138555110088899),(913,3394570222326268510222),(914,139104932446294),(915,188591533959582168973266237538345421138101641507242015),(917,102816283967515),(922,282270278373146871828672757766),(923,6899906540166051995744),(928,8560117965864955469854),(941,684627416971264024),(959,86749614864629408064831520),(960,12656163607786791153675571540782796519576919279159833729957919),(965,1896081970556502072),(976,10551929453568162258973),(977,12953542686),(992,1121523865061171369),(993,101167352135815),(995,819735405792378934),(997,837749804301860922),(999,864771402066083904),(1001,134156727894237),(1002,133605831123122),(1003,106115288473696),(1005,1376342),(1007,80273610948704),(1008,185587051221447132548140619073384823474506717842251790),(1009,3383607),(1011,8929061902373466005673),(1013,616566985867709920896671514656),(1015,134156727894228),(1017,309514329519363418673834614801),(1019,16912810108),(1021,1711436585461579836),(1027,123314123386405015691739153),(1029,138554908754137),(1030,9298280542513307263160),(1032,616564264050621847800773845009),(1033,76171514087149028267393126),(1075,36573843362462369216593952),(1082,72846488039968136470396960),(1112,8855198355534348337206),(1122,16108011694),(1123,3383583),(1124,2629919),(1125,1445673074652561430),(1126,1117024659184681049),(1127,1288061931168718870),(1128,86447346525242053827764246),(1129,783720353071489158),(1130,1292568830941724704),(1131,102816283074587),(1132,3449209),(1133,16309420062),(1134,36574286156377732283760672),(1135,102261024088091),(1136,102265319989334),(1137,133606233923782),(1138,3579064712148986077210),(1139,36573843403009611417452576),(1140,8117414157133615882380),(1141,2892063),(1142,3088695),(1143,12550758446),(1144,131951059804190),(1145,2028448957264014187371642338213922),(1146,100617260703894),(1147,41210936033908414219990350892236013599),(1148,1933507),(1149,100615380738099),(1150,133056343654570),(1151,1589837196700614712),(1152,37783396492985340919332920),(1153,102816082608270),(1154,1094477526070378553),(1155,41875732662641658382291989379655925847),(1156,11806425149669892284448),(1157,1080949679992873053),(1158,2482463),(1159,10551929455768729026591),(1160,86441775162645191313514527),(1161,94012136865822),(1162,828762948696744083),(1163,101167352135703),(1164,1288061931168718862),(1165,10551974495063806042126),(1166,2810231487028109246886795042135817543804518417),(1167,8965991420966902775942),(1168,1049465169229701263),(1169,11437526296992653131814),(1170,767595971453391901467280293926),(1171,1589839395724034140),(1172,10551974489564368805902),(1173,37781330205425513064038426),(1174,11142585548049773576206),(1175,93547158510479405826523912558323531735231469273210897),(1177,16980517096),(1178,1044962122311065775),(1179,1139547611231568050),(1180,139104396001482),(1181,19647258394216945615552526),(1182,6752197464743610499168),(1183,1139513522008596634),(1184,80273610948694),(1185,1135043453593067613),(1186,3514721),(1187,2892097),(1188,1085473625417785504),(1189,3449143),(1190,2810232846828186611190001949890880508688334879),(1191,3514711),(1192,4243165515952637394966),(1193,71948258538071699694848073926311141390),(1194,2580767),(1195,851266649558089786),(1196,616531921890476010588313223198),(1197,1134987379708313724),(1198,9298028310144627245212),(1199,1121523315305160857),(1200,36574286084320138514333728),(1201,2629943),(1202,1445686270402805782),(1203,96764540297246),(1204,2810167),(1205,1292563883072208918),(1206,16980418780),(1207,3449175),(1208,2810143),(1209,26599578080260235488083990),(1210,3383639),(1211,3088727),(1212,2810231487194161326883344301137867051676991519),(1213,100065961238662),(1214,1116998272918667321),(1215,1040432131183337622),(1216,136351656386614),(1217,2892119),(1218,3416445),(1219,136903694680231),(1220,1116998272918749241),(1221,106114751053870),(1222,869297544836096124),(1223,29319845722898681519382550),(1224,14315123807345938333762),(1225,11678318638),(1226,16980418748),(1227,2804242887868810346502),(1228,100616656593031),(1229,846779546028261515),(1230,55917283791708376690819104),(1231,1139547611231617208),(1232,133606032556210),(1233,16309330098),(1234,1139516821147631770),(1235,103366643826827),(1236,29319845722916825407553568),(1237,6899852479376994861102),(1238,102816149790886),(1239,129755929600175),(1240,1085473625686343855),(1241,62480206608755681642431515437991968785),(1242,1139547611231699122),(1243,96217066496030),(1244,3416411),(1245,2842967),(1246,4243165516503265624090),(1247,133606166642866),(1248,9298280537558256320614),(1249,842269348726972551),(1250,136904835915872),(1251,1121524407836917846),(1252,1040428282691272873),(1253,869297544769020057),(1254,16108011715),(1255,1040432130981970062),(1256,1134992872366907451),(1257,8486340029205837258813),(1258,8929061886975671803965),(1259,15503745190),(1260,19647110820264355939139598),(1261,12886081569),(1262,85768349671451),(1263,16309330130),(1264,1121529913381535840),(1265,132502963691687),(1267,16711983288),(1268,842274297670213779),(1269,132505715417264),(1270,56524071293059637913526368),(1271,16912711773),(1272,31904007499649246613700844516400168977),(1273,11806208971939372072977),(1274,5111781293390258943391923236503566),(1275,3383667),(1276,1085495618804564022),(1277,85772310077578),(1278,864792845160398992),(1279,1715907196183052320),(1280,37783211921949166198521888),(1281,247751485599902394381473410793774451515418),(1282,3039543),(1283,103366643761203),(1284,343045835818848610834877349886609034838033),(1285,2028448957264014187361744988487686),(1286,2028404384168011861222355525255174),(1287,125356607864982),(1288,13872496542762679066649),(1289,1135043453391888414),(1290,102816283836477),(1291,103366643761299),(1292,16174129257),(1293,136905372336297),(1294,96718529974000387191210001),(1295,1116976274834137143),(1296,76171218835662161023672476),(1297,6863008486290155315225),(1299,11585073224686030372890),(1300,14020088512500852293692),(1301,3121467),(1302,15167873163),(1303,299607786041963098112555999249),(1304,139104396001450),(1305,102816149790862),(1306,139102985822269),(1307,139104597450972),(1308,131947905138705),(1309,864757652734271518),(1310,131951059804246),(1311,1116999922856960055),(1312,22654669338555558172380446664231545833190791979022),(1313,139100838338653),(1314,96218677321870),(1315,11585073225236054728730),(1316,1085473625686335657),(1317,1666395641519726642),(1318,1090003058870198289),(1319,138548934877277),(1320,102816082509885),(1321,1693481561116835896),(1322,1139544860908855483),(1323,75263602106724805516796057),(1324,1080959577744744497),(1325,1080969476101775534),(1326,1396207697464320022),(1327,9150449786876590481433),(1328,4243192538101029683222),(1329,134156727935154),(1330,136905372278929),(1331,623997044361412295409798979800),(1332,13872496542762007986201),(1333,1121515066820534441),(1334,96218408665227),(1335,9150454358654328242328),(1336,1094477526070542490),(1337,139104060383445),(1338,1950091627960090650),(1340,126039482614154373628395546),(1341,136905573990569),(1342,6715398548333900587023),(1343,2776697339003475470313952355489342859541471249),(1344,1292581477406097430),(1345,1292586425544015904),(1347,10551929440923711389721),(1348,11585118260681431556122),(1349,1094498968359362743),(1350,133056142303399),(1351,3394534208372723671062),(1352,309504657042854804172140847118),(1353,693282995252667918627511648273),(1354,134156727935186),(1355,1292566082363932698),(1356,1526503258099709865223089193995543188310397696506467532806),(1357,11806479192865420607517),(1359,136905372786864),(1360,869298094524833945),(1361,247614305056154502556540813318),(1362,931027632500050764523907579929),(1363,10551803340134145040406),(1364,164713282278481511039913544070692832624646),(1365,1558314197057093658),(1366,3579082729849385910298),(1367,41874576540516406582026757224691793952),(1368,1099011914909311159),(1370,1288077324264382489),(1371,102815746965565),(1372,16926990841650492131721238),(1373,10551929453568162258970),(1374,8486412110995305644166),(1375,37782510927659966457446429),(1376,1121530462130856089),(1378,1544752266454679566),(1379,26599578134303431016497166),(1380,10588976081698453446681),(1381,26599578080272879938953242),(1382,1094477526070411403),(1383,26125456922979047331997520038408801358731972698118),(1384,1085494518957400233),(1385,132504104542368),(1386,72844274588336619263164551),(1387,1950088878576943126),(1388,1585386372356341792),(1389,8486331036855090659496),(1390,136904701657289),(1391,2515308503280075497729613917339700),(1392,824256049930616982),(1393,1139540462862344379),(1394,1121523315976634537),(1395,544755278406032920444406988938),(1397,1121523315976364201),(1398,11437373169657520209951),(1399,869297544366366874),(1400,708148855891256624415768838175),(1401,1069655153837201581753145942033),(1402,1026937276897755330),(1403,16175087821),(1404,116560246309013),(1405,828762948562706567),(1406,7545972555182002948031948809470034),(1407,116009685147786),(1408,2810231487028109251840368735832946092725166145),(1409,36574249208858482286215193),(1410,37782510927672060481372190),(1411,157786093273114),(1412,12765673883391505096730),(1413,114860719424487788795879453),(1414,828762947891437703),(1415,1139544860908806301),(1416,12618009843415447429145),(1417,7158129430351393734795),(1418,254561619508853917268165880032996651958288),(1419,133606166700245),(1420,13318999627365622546498),(1421,36573216146123571549315086),(1422,12617969311018800898073),(1423,849303339624973870246088081440),(1424,277331515718236839119298248748),(1425,916178996508921049908308009042),(1426,7626953570371634206016490371997718),(1427,86749319432977109074837529),(1428,10552235715936553009183),(1429,136903694680181),(1430,114857140314784724117061689),(1431,1558314196050108445),(1432,12987052816778924843040),(1433,100067235995702),(1434,1099011912292032595),(1435,132506990731433),(1436,3579064702804949336093),(1437,127558852821031),(1438,931039717331005828323848421448),(1439,9335079443521531822237),(1440,26218462312868881366726105121343485133128858877984),(1441,41209759698730543755411676444498329631),(1442,1288047087694618638),(1443,6973711533054597242934),(1444,14564352146),(1445,75264598474125007253782681),(1446,9150404799260976144438),(1447,11806353092076122865689),(1448,7707625169460437396075983185444930),(1449,133605831155925),(1450,1085473625686147217),(1452,37782510927659966658904096),(1453,8194403001458791881268203455152162),(1454,170161123848020116647520590696944293330961),(1455,132506721984657),(1457,133606502359242),(1458,931043344219167655751412547668),(1459,1040432681274646678),(1460,4612122915974116933661),(1461,38383527424257194462714387713302462494),(1462,1139543212379472041),(1463,9150404751430072582169),(1464,4237620762789044873647524701635262711075176474),(1465,1085473625417711761),(1466,37783211944482009621430304),(1468,29319845722916825407619104),(1470,1441255788969852960),(1471,127008761258150),(1472,1139516821147566234),(1473,1049435481946013865),(1474,130868618320255008716873757),(1475,103366643654795),(1476,7121271971550816567440),(1477,1094477526137757862),(1478,76473449966252761090031648),(1479,139104932995303),(1480,1121502422705299632),(1481,8560329705972183711912),(1482,8929061901822569136274),(1483,1425511),(1484,93696068076206599713513494),(1486,102816284008602),(1487,9187505488733100589209),(1488,8855256846250518388753),(1489,1121502421899804825),(1490,96218677297287),(1491,1121523865061171353),(1492,11806479192865622130720),(1493,9298023807094353002650),(1494,1089974476467519658),(1495,1121528813937426601),(1496,133606166577322),(1497,5111617877447092339188143103533088),(1498,1121523865061089449),(1499,1121523315305275561),(1500,14020088505352482938909),(1501,227062774988882),(1502,11275534360),(1503,284361177655804617240669902433188085618758873109618722),(1504,10551785325185745502233),(1505,1094478076094898330),(1506,1040455770549117094),(1507,2332729673507802039258933757231136),(1509,126456052432950),(1510,131953610326070),(1511,76473745672681269380055234),(1513,103375185313602399407587400),(1514,10551929453568162258958),(1515,869298094524833937),(1516,5050706266383849330842322646335516),(1517,1026924081684218010),(1518,163421989087055435124835434502),(1519,127006881923177),(1520,117269494144196338226946082),(1521,8486322025257252274310),(1522,9335137994166119268546),(1523,1085497268072095913),(1524,16980517040),(1526,14942159955973921529862),(1527,75264524642109967362801817),(1528,122105197422654854925770786),(1529,16107307038),(1530,5050894460773731803735194545209366),(1531,571996609764109550677930729494),(1532,873796744135131270),(1533,8966135548799832473746),(1534,1040432681274695830),(1535,7158124910807975280774),(1536,8523413684433464967302),(1537,1017924578943811722),(1538,130306960687260),(1539,626471413319534461378024931483),(1540,13651113095329600725047),(1541,9298023807092876591243),(1542,15369437304),(1543,11437499272096421175334),(1544,129757943210096),(1546,13556883499),(1547,1121528813870399654),(1548,1121523865128444088),(1549,824254950418882710),(1550,2810148456801271268853154027532434338948046874),(1551,136905372827849),(1552,1139547611231699156),(1553,22746760357063021570985686099983022736465627455518),(1554,8892366571509669814442),(1556,12617969311018801094687),(1557,106114214731921),(1558,1121529913381609641),(1559,12987070831177165439005),(1560,131954280759343),(1561,136905574211810),(1562,26296202859679909463449614),(1563,138554573078698),(1564,8929021365024385925136),(1565,133052182446194),(1566,1026926829792256142),(1567,68915929924027608517173394),(1568,12483625018),(1569,125356138160296),(1572,7158183480145401471146),(1574,1376286),(1575,1139547061408858300),(1576,12886278208),(1577,105562780868672),(1578,1135043461848514738),(1579,36574286124867380446691360),(1580,1116998273120755879),(1581,8523143442064859005063),(1582,133606166544550),(1583,133606233923750),(1584,1080969473349656640),(1585,101716571013289),(1586,127008760971335),(1587,14832787602),(1588,102265051127866),(1589,139104396050608),(1590,1135007168165814326),(1591,1089950282312196193),(1592,1090003060883603553),(1593,9298248963432396005392),(1594,1139547611231781052),(1595,10551758312384275669018),(1596,6494042136800023224465),(1597,1026926829792256147),(1598,124258371461295),(1599,1026922431678636202),(1600,102816753770665),(1601,1121502421899878560),(1604,96768768532615),(1609,9187577558973266985127),(1610,623997044361407791260415492263),(1611,80274080784414),(1612,132503030603806),(1613,1139516821147680944),(1614,1121528814205984944),(1615,136905372410025),(1616,139104932995102),(1617,9335174003719671251113),(1618,136905574195369),(1619,132506721837225),(1620,9335137974922652352681),(1621,139104597450940),(1622,1121528814003601438),(1623,1585335794821431328),(1624,133606166700233),(1625,74959009283906837427200087),(1627,1121523865061171383),(1628,125906430140503),(1629,16106512414),(1630,139104126099486),(1632,16644243545),(1633,73146875099735434166681735),(1634,869295345141883040),(1635,1089954680358510679),(1636,96768768655499),(1637,1089973376754573478),(1639,132504104607774),(1640,15503081502),(1642,128104850071694),(1643,127555698098265),(1644,106394622530856391981580320),(1645,16711983256),(1646,1085473625283633206),(1647,14564303000),(1648,37783211921949165929889821),(1650,132502963740840),(1654,869296445190422574),(1655,16175112368),(1656,68915929842956765561438342),(1657,136354744041592),(1658,16644374648),(1659,1540294300922478614),(1660,1540364119910842390),(1661,1134973634403524694),(1662,1135040155125456982),(1664,846779546229465235),(1665,1139543211641413819),(1666,9298276039463032807607),(1667,109411608748178),(1668,1135043461781430389),(1669,1135043461780930677),(1670,1859752),(1671,74962256293718160435437736),(1672,8412589088309450457222),(1673,869298094524981417),(1674,1121502422705234089),(1675,914334090999971996),(1676,12618090908758831259673),(1677,873801694353686703),(1681,1085463728873414798),(1682,1026923530787553434),(1684,1026926829926490257),(1685,1094478076094898346),(1686,896317493198766215),(1687,1094477526137757831),(1688,1026921882392518791),(1689,18777373889419200718953653516160606242),(1691,12618117945200002408470),(1693,101167351849095),(1694,9298262511619103187123),(1695,824254950485901447),(1696,9298280544163245916344),(1697,1040432681274720431),(1698,1040456870597681302),(1699,7121285486749288890539),(1701,309521584070576447957808676896),(1702,623997044361412274516124950697),(1703,132506654736553),(1704,132506654875817),(1705,1040437629345456297),(1706,1135044011537268920),(1707,15435964446),(1708,9298280542513239957673),(1709,124806986326186),(1710,136904432885943),(1711,1026927379145359498),(1712,8412539554211376054410),(1713,1135043461848121512),(1714,75264524642109965081100456),(1715,16980517032),(1716,139104396017832),(1717,139104395690152),(1718,1974501),(1719,16174612615),(1720,136905372475561),(1721,139104932995265),(1722,1139547611231748280),(1723,1035908187906162735),(1724,1139544861982597307),(1725,132504104534062),(1727,100065758928919),(1728,136354877866031),(1729,702641815480746077),(1730,1376352),(1731,66498447197151379519078544),(1732,10469466139),(1733,837755296490446875),(1734,102264782405655),(1735,79167052046361),(1736,8412471982622967382032),(1737,15436415078),(1738,133056209158258),(1739,13087752347),(1740,11806780977473848311855),(1741,11437373169657520111647),(1743,86749282426886326252331040),(1745,1026921882392379527),(1746,1121523315305357481),(1747,626470506366937860170722066589),(1749,710595718614070529746301829142),(1750,15435825199),(1751,75264524642111065398116505),(1752,19647110815760756311769105),(1755,16711983320),(1756,869298093920878737),(1757,1099011913835569335),(1758,1040432681274515591),(1759,837770698042949747),(1760,74962256293718159898493070),(1762,6899789433930282745942),(1763,1026921882392527014),(1764,65288783485255803557019783),(1768,2535578529251983184164326329368607),(1769,15435964502),(1770,133605897412694),(1771,1121530463808970936),(1773,124258371362955),(1775,15839371434),(1776,16174915754),(1779,1445687918126686230),(1780,96768768655375),(1788,20771215915279992755492794126762762269),(1791,1121523315305029718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1745198c890061 0x31c119891f003a 0x5ac15084ab00f2 0xbc0b681670692) (w 0x16c39081890372 0x135c28d8b3a803b 0x33cc45a88bb05c6 0x155c2aa894b1156)) (q (w 0x2f5461a862d05fa 0x16c150801d011a 0x2f5200ec1070312 0x1b4c17b8633049e) (w 0x11fc26889f103ca 0x624197801d10b2 0x7602d802f0956 0x8cc51980a1123d))) (q (q (w 0x260448e8a0900f2 0xd240c48721003a 0xbc0dc816d02ce 0x108c505401d80b6) (w 0x1fc45ae81470063 0x11f423b88771152 0x224519891d08fe 0x6240dc80870116)) (q (w 0x11f423b8a4080bb 0x17461a82fd13ea 0x11fc357405d8312 0x201a036c85910ae) (w 0x22a43f889f50c16 0x30d417e82f910ee 0x17403c808d0aba 0x12ac0c4810700da)))) (q (q (q (w 0x2824477405d805e 0x7402e8981123a 0x59c1a482a10312 0x16c01781b902da) (w 0x11fc17e83cc803b 0x216c41688c3020e 0x12ac150805b003a 0x16c0038189005e)) (q (w 0x760d784c8800f 0x2c12003c02f000e 0x1edc3dc85170e82 0xcbc48985570aaa) (w 0x5b40b383490f7e 0x1760c481b900b7 0x12ac02e81af1845 0x1c3d487bf005e))) (q (q (w 0x1cc413789b280bb 0x19fc46c81af0712 0x2afc36986cd0ef6 0x1ef423f82fd09a2) (w 0x1efc3d487a500ba 0xbc2558189000e 0x5b40b38346800f 0x1c044c4c900bb)) (q (w 0x1d240894007805e 0x1f8c33b8389014e 0xa840838c3505be 0xbcc0c486910bd6) (w 0xbc00e8007064a 0x4a200ec02f0112 0x251403c84d1011a 0xb7c043865f04d6))))) (q (q (q (q (w 0xe22045c107186a 0x1b4c33f85731742 0x205c39c898109a2 0x12ac0c481af0116) (w 0x316415082f3005e 0x741938225043a 0x7601784c9000e 0x1b3433f88d91365)) (q (w 0x1ef423f84d10da6 0x1cc46268325043a 0x1ea42558189035e 0x22400e87a50992) (w 0x34f2003c02f000e 0x1c2f9801d88ca 0x11fc16b408b805e 0x32e433187508147))) (q (q (w 0x29e23f847d08ee 0x1c0c482d70ca5 0x29c42c40c7835e 0x1c0d780c708fe) (w 0x28c46140a78312 0x62405380a38ea6 0x23fa053c1af000e 0x11fc17284d118e6)) (q (w 0x6bc255818919ea 0xc6409182f3005e 0xac404582b3014e 0x29c18c8c51000e) (w 0x22e00382b10116 0x6e400386ab024d 0x29c4a688c0814f 0xc7415984ab0312)))) (q (q (q (w 0x29e017808b000e 0x1c0c48b0109d9 0x49e053808b0372 0xc64094c15b19e9) (w 0x1c0c481270246 0xbc04480a70116 0xc7402d86aa8117 0x1c3d487bf0312)) (q (w 0x1dea02dc08b005e 0x16ec1b182f3018e 0x1b344c288d91452 0x284c23f84d10d96) (w 0xacc3dd805b0f7a 0x1efc00384ab0312 0x224017808b0f52 0x6c42644007805e))) (q (q (w 0x1e017800700b7 0x299c6eb845f0b5d 0x1554449889513c2 0x252c17181db03c2) (w 0x20140468bd50c5a 0x8d408382a11122 0x6bc0b383490e8a 0x1c3d8818902da)) (q (w 0x1724426408b805e 0x3612053c0070f62 0x1c053808b064a 0x1e40fa89aa8117) (w 0x59c53f82ef0692 0x6e43a2812502da 0x7418e89070b9a 0x624045881f0562)))))) (q (q (q (q (q (w 0xbc003884d0f62 0x11340d78744803b 0x22e003818908f2 0x224413d8b870fbd) (w 0x22c15884c902da 0x2240178007003a 0x1e017805b005e 0x172c22f83eb0935)) (q (w 0x147c462401d8b9a 0x12c4357402f8a46 0x3c0fe89d680b7 0x22e2b988c48113) (w 0x29e50f8b6f0ebd 0x31e50f8a5f0ec5 0x1d5a091c4b111cd 0x612093cd7f01f6))) (q (q (w 0x19fc319838904a6 0x34f20adc4d10da6 0x145c6eb85cf08c2 0x796129838882d7) (w 0x93e14381e904d5 0x215a13ec51704f9 0x4c6af42b780b6 0x18415d42d783b2)) (q (w 0xb961b7815102ce 0xbde089832514ad 0xaec2d08a7b0225 0x1c19f80d9132a) (w 0x5e42a68082864f 0x17a415d801101ca 0xbdc1a4417980c2 0x11d417bc36f132a)))) (q (q (q (w 0x2be406a8132879b 0x29ec4cf85a70576 0xf32226c051064a 0x113408943cd85ca) (w 0x1c1e681b9089b 0x301a1e6c4751b6e 0x1eec2d08d7509f6 0x2b2c3bd84b3137a)) (q (w 0x2af420f83c90076 0x4ac0048015012e 0x6e468b8497092a 0x364172832702aa) (w 0x62409c8343067e 0x308415d42e5800e 0x5e459f83a90032 0xbdc193c497092a))) (q (q (w 0xbde1b781af132a 0x117e0308c0518e9 0xfa223cc9950899 0x17a425583e98aaa) (w 0x299400c8b9f0a9a 0xa8403c81130576 0x11e424a812b08be 0x12de0038189132a)) (q (w 0x377a226cdb70899 0xea45cf84c98a9a 0x279c24a85a10fde 0x13ee13b88b889db) (w 0x12cc2b3c5550f2d 0x44c53284ed07d2 0xcf4226812b13ce 0x62417b81b9096e))))) (q (q (q (q (w 0xf3417282a1000e 0x149c08942f780f2 0x19fc4f982f30b9e 0x12ac59f84d10da6) (w 0xc9c1b7807902f2 0x6241b781af0e62 0x265a0bcc7ad0f6a 0x128408081090282)) (q (w 0x1eec21986af155a 0x12545cf845f07f2 0x1ed43cf87a508f2 0x134436486b90f5a) (w 0x1ee2080c77b0966 0x26a4084cca104ee 0x1dec2598101069a 0xb9417b81790372))) (q (q (w 0xf3400380790312 0x215c25580608203 0x25bc36483b109a2 0x2345ea862d118e) (w 0x6241b781af0e7a 0x12cc5414061820e 0x1843c381418f42 0x1860c487a9102e)) (q (w 0x1c03c83cd0202 0x225c21983648203 0x23461a82f30de6 0x6241b781af0e8a) (w 0x218c44882a1000e 0x27146ba4179903e 0x224c226847519f2 0x252c4b782e303c2)))) (q (q (q (w 0x1e84141862d05e6 0x5e40dc878f13ba 0x4043d8881f020e 0x1c03c81890542) (w 0x4cc007897a8203 0x173c2938227078e 0x234c20f4179864a 0x5e45cf800f0746)) (q (w 0x169c16b854d0a6a 0x26542f485e702c6 0x6bc02e8347068a 0xc94099416386de) (w 0x34c06682d700a2 0xd1c1a289a702aa 0xb9623a81799b6e 0x16844da8a7b1a19))) (q (q (w 0x5c009815485ef 0x29944af88c4864f 0x2bd21b2cdb7064e 0x149c1e6c539074a) (w 0x173c2d385df09b2 0xb5c1928a7b12be 0xbdc1b2c3650696 0xb9623a8db705ca)) (q (w 0x20a21f4cca11975 0x2aec3e28819178e 0x134427586d30c66 0x17a41e684ab09b2) (w 0xec21fcc9950a9a 0x41c55d847992e2 0x117c1fc881f112e 0x5e424b8495173e))))))) (q (q (q (q (q (q (w 0x55400c8139132a 0x1e41f48347134e 0xbdc6db836482f3 0xd9613b89a885ef) (w 0x1dec65084b30f72 0xb9417b817887f3 0x62408081630372 0x13ec1c342f7800e)) (q (w 0x231c4b786770762 0x117e0838abb0c5a 0x117c4138b4706c9 0x4e41938a6509da) (w 0xd964f3834d0696 0x9dc3198bd5104d 0x21c26889a90da6 0xfd41e58abd0956))) (q (q (w 0x2d245cf800b0a9a 0x35d42c483a90a3e 0x279c24b85a1136a 0x9dc41343cb94ca) (w 0x12cc09f89a908be 0xb5c53283cb0ace 0x279c1a6807906ca 0x1e40c4806107f2)) (q (w 0x367a030c12b069a 0x1e3c6c287a114ca 0x1843d8884d103e 0x1e40bc834d05ee) (w 0x4040b181b905ca 0x44a030c189000e 0xc742e789e7005e 0x155c65687b88203)))) (q (q (q (w 0x11d408041638aaa 0x213453f874482f3 0x86c10a808a85ef 0x49417781131a8a) (w 0x18418e89e70202 0x58e0b185ce8203 0x1f0c09283ff0b9d 0x27a408082ed05d6)) (q (w 0x186030831d13ce 0x202c2c1838104bd 0x102c4e38dd70b9e 0x2222080c887110a) (w 0x160c2c689f70af6 0x2fbc1eb867709a6 0x404179812b13e6 0x10a44438557110a))) (q (q (w 0x4ae03c82a10312 0x10a4443816b0475 0xd5c03c812b063a 0x4ae03c81af0e86) (w 0x24404780fd1531 0x12cc25e8b450302 0x1e341b1813f10fe 0x3f4203899684bf)) (q (w 0x2aac0af8091011e 0x1ae43128b450302 0xe1433b8679118e 0x12cc3ec825f05e6) (w 0x1e341b1813f10fe 0x221c0a2888484bf 0xd8c43f85550aae 0x624425888d0f1a))))) (q (q (q (q (w 0x212c03c812b06ae 0x24b2095c06110fe 0xf5431785090c02 0x54411581c90306) (w 0xd1c1a289a70272 0x271c44287eb069a 0x2342148557110e 0x6240d7874304ea)) (q (w 0xd9625887af10be 0xd940dc80a504bd 0x1ebc425887f0312 0x173c10d87da84bf) (w 0xc7417682eb024a 0x1e4446825f103a 0x184392812b00c2 0xbf40468c3480c3))) (q (q (w 0x2e32095c8b50e96 0x1d443a6847f05fa 0x22ec2a486fa84bf 0x2344ec82fd147e) (w 0x155c095825f04ea 0x1692095c1070aaa 0x2654095425f8a92 0x7cc5bf436586de)) (q (w 0x135c2f587c7079a 0x59c2608c4f0d8a 0x20942a48b870bd2 0x26542aa8557104e) (w 0x1e40c4836506de 0x109c06241f38542 0x77c0f0842f0846 0x25bc171846f08e2)))) (q (q (q (w 0x41c5ea862d1296 0x1cf440b847f011a 0x7cc427884710b2 0x31615080790312) (w 0x7862dd8a4309a1 0x19ec33e88d9128a 0x11fc17e8a1d03e7 0x1ea43d287bd0e62)) (q (w 0x6240d7836f018a 0x31603c8061000e 0x1e841c482fd0f35 0x197c3f186030cee) (w 0x41c129825905c6 0xfc45b188be8703 0xf2e25284a70866 0x26e42a484b3027e))) (q (q (w 0x18ac3cd88bb116a 0xe0461a8bd505fa 0xa841e6c5550aae 0x24942a48b6287af) (w 0x10cc1f88827104a 0x129c2aa855704b2 0x1ae43698661094a 0x74a1fcc4d10d92)) (q (w 0xe1c185830706be 0x18cc1fc8b4487ff 0x12cc09f84d10da6 0xf5c4c0882b0f06) (w 0x11fc0a043d78542 0x21643c3881707f3 0x9bc4b343d787ae 0x23641c489090b7e)))))) (q (q (q (q (q (w 0x134436986cd0cfe 0x1dec23f82fd0966 0xf5c3d487a50f7a 0x18403c8189018a) (w 0xbcc4f940c5800e 0x101e13a867f12a6 0x155422fc5491175 0x13062a4874c896f)) (q (w 0x1a2431d839f17a5 0x2cf426e86e10dc6 0x109c2f3858d0b6e 0x134425584af095a) (w 0x101c35a86d30e32 0x15542ab84c1011a 0x1e425b84fb88fe 0x21522b3c36f189e))) (q (q (w 0x32f22bec5550a92 0xdbc627857d0ace 0x159e03c8189035e 0x2f1a2d2c3f70a79) (w 0x1fa443785c98966 0x11fc2a487971172 0x2cdc67945f388be 0x184e45588bb116a)) (q (w 0x34341fb89990395 0xcf429d853d0752 0x15542ab85f3189e 0x1e40c482b10566) (w 0x3141598567000e 0x2fda062c061000e 0x41c23f82fd07aa 0x231441388bb0db2)))) (q (q (q (w 0x159e2aa857d197a 0x159a329c42908bd 0x269c0a885490a66 0xdbc2f48347068a) (w 0x21d22b3c07900ba 0x26e41e5466385fa 0x1e84259813f0c56 0x1ef43cd845f116a)) (q (w 0x12cc47b43cb9056 0x1524348c797104e 0x2312355c555197a 0x3002331c8250cc6) (w 0x2d8c22584170016 0x17243c146c589ae 0x17263e288191052 0x1722348c6910f71))) (q (q (w 0x21d433182fd0d8a 0x155c1e5847f0d56 0x172603c85550d22 0x41c25986c500d9) (w 0x1e1c40b857d10a6 0x1e42ab85c90f52 0x198e1e48bde80db 0xbd4323835f0bf9)) (q (w 0x2424210838705f2 0x159c036442184ee 0x31400380610312 0x169611c85a48acf) (w 0x12dc27dc4fb1979 0xdbc2f4854918c2 0x1e40c481af00ba 0x36c299858a8d57))))) (q (q (q (q (w 0xd1c1a289a702aa 0x1d0625b80788dc3 0x1d042aa85570c25 0x177c531461380f2) (w 0x17cc2a486e1118a 0x1b8603c85550aae 0x263a2a2c54505d9 0x42c37747418966)) (q (w 0x1bbe3c98545021a 0x15143e3c9df114d 0x2ab4076842d0866 0x1bbc259813f0e82) (w 0x12ac62b46ef8b4a 0x234e2f285e90b1a 0x2fa2377c47f0ddd 0x239e2aa87b91932))) (q (q (w 0x62430986e10dde 0x159c35581b900f2 0x3160038061018a 0x159e6cd82510711) (w 0x18b4463894b0cee 0x1d140d7878f0f42 0x207c4c481071b62 0x2252355c84d0312)) (q (w 0x313c370c5550a92 0x27b2377c0790566 0xcbc4ab86ef05fe 0xa545f442ff8ba2) (w 0x6e42aa88951b0a 0x3143d886ab05fe 0x3160308079000e 0x52c244848d0061)))) (q (q (q (w 0x231c4a2818309a2 0x19dc33e810301fa 0xc60468a1d1b62 0x221c17fc6270bc1) (w 0x1e341b18a9b0aaa 0x25f40188743035e 0x220442e8189103a 0x12c4445884b0fb2)) (q (w 0x135c55845e1911a 0x2c82477c58d19fa 0x23bc2ec85d506c2 0x220442e8557110a) (w 0x12242468423111a 0x1b4c394842909a2 0x2234258808d080e 0x17645c2872891ef))) (q (q (w 0x155c44288ef91de 0x1d0c0d7878d06c6 0x223425885e111ee 0x1786445884b0312) (w 0x16ec0a5848d1415 0x231c46c858d0306 0x12b408180fd0bce 0x19dc33d84ab095e)) (q (w 0x28740188db106de 0x6243a181b9011a 0x21fc3ec888110ba 0x2fa207ec7af1096) (w 0x40e2aa88870c4e 0x222c40e897d01fa 0x31443f87af0bc2 0x17207ec07900c2)))))))) (q (q (q (q (q (q (q (w 0x15241c785e90566 0x15542ab8887110a 0x1ebc2f081b906de 0x1e403080c510fe) (w 0x1ebc2f0810301fa 0x1e403080c510fe 0x1864538d9480bb 0x31668682d70a75)) (q (w 0x21d207ec5230ad9 0x11d42e745e188fe 0xcfc3e186d891ff 0x241e0e382ea867f) (w 0x368a484c00d0026 0x247618e89e7021a 0x25b2492c99517b5 0xf0e1e183c5098e))) (q (q (w 0x1d4a263c4b11179 0x19c445e492d8962 0x12c43df4931968a 0x1e5c1b188bc929b) (w 0x255e038815492a7 0xc24b3c13f0f2d 0x25ee258803185fa 0x263e16b83270695)) (q (w 0xbba227c2b3089d 0x26ae18c829513c6 0x1d4a4d9c1130a89 0x1d1c39d89b59ba2) (w 0x155404682570e7e 0xd54083855c937b 0x228443781d0938b 0x277e41f8279117a)))) (q (q (q (w 0x162a05fc0bf1079 0x26e4252842d1a1a 0x44c0a689190c56 0x2fe03c8557017e) (w 0x2786192802f0b9d 0x4ec4f08db7017d 0x9f41d188e2817f 0x12c445789c1116e)) (q (w 0x16cc2ba89df017e 0x1e44de85570aaa 0x5345ae87f293c7 0x1d3c41488c113cb) (w 0x279445e49ed9082 0x155441f874d104e 0x36c417985ce93cb 0x20f439d81070a2e))) (q (q (w 0x2c1c48c49f5902a 0x155c09d89f5029a 0x122e1a8848a9413 0x36c42ae8a1f8dfa) (w 0x246408382a70c56 0x22b442287f5105a 0x2794504892d0962 0x26f44f189ed0866)) (q (w 0x278e03c85570b66 0x207c3a289c5106d 0x6244f189c59136 0x289a4f2c05d00f2) (w 0x158c315874f0cce 0x1cec3a588cf029a 0x29f40468257020e 0x25bc1d849ed8aae))))) (q (q (q (q (w 0x158c31684751082 0x20f40838bd513ea 0x23124fac815107e 0x27b405f4a098ac6) (w 0x28da05fca0900f2 0x168450480bf0956 0xe24153848a817f 0x209c3f488a1070e)) (q (w 0x22ca13cc2791172 0x95419d448b971e 0x95608382a705c6 0x289601d89e10bd5) (w 0x2fc13c848b04aa 0x199c37e894b0cee 0x2464315862d118e 0x155c4f689f5029a))) (q (q (w 0x17442d980790aaa 0x1b841db40bf8092 0x2fc13cc5570aaa 0x1244f280790312) (w 0xd544ac43b780ba 0x27961f487bf129a 0x6241db87b10f4e 0x1faa1dbc05d00f2)) (q (w 0x1e1441f883d06c6 0x9341c349ed908a 0x231c33386770672 0x95c6e849f58c56) (w 0x60c4108819105a 0x27440a689f51576 0x1e42aa855713da 0x1e3c1b18674944f)))) (q (q (q (w 0x27bc513889b103e 0x20f233ac04900f2 0x2752513c83f171e 0x252c4e982550ac6) (w 0x18ac31689f50cce 0x29060a68557121e 0x290e4128b8f104d 0x15542ab8a271482)) (q (w 0x19d6024867500f2 0x12cc4ac83e90f7d 0x1ec43bd87a706a6 0x6241db81af0cea) (w 0x15721dbc05d00f2 0x2a6a33ac107069a 0x11fc4f849599192 0x2054421873b108a))) (q (q (w 0x1d4c50e88c29483 0x231c33b89f506aa 0x295e08388cf029a 0x1ef43df847f1609) (w 0x20b44c087f294bf 0x290452f8a570e72 0x27143d84a418092 0x1cea4e2c0491482)) (q (w 0x20543d38843145e 0x1b14150812a945f 0x22ac25b88b5117e 0xbf42b3412b8aae) (w 0x27d41a682550256 0x252c3158667029a 0x243c46386770c5a 0x32f443a87b88257)))))) (q (q (q (q (q (w 0x1ef423f82fd0aaa 0x109c479412b8256 0xd4418584af095a 0xe1c4f984d1069e) (w 0xca446386770d92 0x1ce4415898104ea 0x20843e288190f4a 0x1aac3d8412b8256)) (q (w 0x6e44e28a2f0256 0x1241db80790312 0xfe43c2412b80ba 0xa8403641b99086) (w 0x243c4fa89d1079a 0x1b603c81b9029a 0x277448783531b55 0x1b44c488370f1e))) (q (q (w 0x31da036c079020e 0x2ce41a981b993ea 0x20544c08783029a 0x12403c806d103e) (w 0x11fc17e8b7880db 0x1e943d383530966 0x1b43bd87bd0f62 0x4ac0d7806d8092)) (q (w 0x4ae02e8189076e 0x2154429827d10ad 0x252c2aa855704aa 0x243c315862d0cce) (w 0x212442887a9029a 0x215a1dbc189102e 0x15f412a88530d2e 0x18b4333894b0aae)))) (q (q (q (w 0x534487885b0c56 0x20bc03c89f10f52 0x6241db885908fe 0x1cf4417881700f2) (w 0x174095884d0092 0x214c5a58856876f 0x155c12a847510aa 0x18ac33381410aaa)) (q (w 0x4f455d862d1296 0x216209ec7a9102e 0x205c3c3813d07f2 0x20bc1db81af0f52) (w 0x1e40c4812b109a 0x3102095c05d0092 0x173c09282ef03e2 0x155c41f883d0a2e))) (q (q (w 0x289a09ec31d0aaa 0x1e21dbc5550aae 0x4f602e812b027a 0xf362aa855713d9) (w 0x5342b3c9f51231 0x155c2aa89c106aa 0x2bdc1d18b9e8d2f 0x24b2355c8b711c6)) (q (w 0x1b2426886ab1522 0x53448c89df118e 0x16bc15085750b06 0x11d4092849505da) (w 0x26f434b85cf0b96 0xc744f385b30312 0x1a5e03c85570aaa 0x1d343a584c10d9d))))) (q (q (q (q (w 0x22e428b88b28d57 0x180412d83311496 0x76c315862f0dfa 0x163466589190a1e) (w 0xc742e785cd133e 0x44a198c5570aaa 0x15544f382d31162 0x15242f446c58aae)) (q (w 0x22c612f84d090eb 0x143c463834d0d92 0xbbc17686c51232 0x2341988475024a) (w 0x155c34b86ab04ea 0xc7403c81890aaa 0x12541d487ee8663 0x279c4cf85a10de6))) (q (q (w 0x17419880488d2f 0x6e2198c13d0256 0x274428786c5829a 0x2e3c3cb47ef80f2) (w 0x143a4e2c35313a6 0x1fbc0a689c50372 0x6e603c85550aae 0x12f41508917154d)) (q (w 0xcc40d781b8938b 0x4ac18e805d0312 0x6244f24331827a 0x4f603c813d0662) (w 0x9dc44a8a9f1b59 0x226c1aa850f04de 0x1e413c831d0312 0x17409e88370256)))) (q (q (q (w 0x24ba09ec13d0f62 0x2da2198c47f04ea 0x6bc3c28b4504a6 0x1b4c31983310e76) (w 0x1f240c484b109a2 0x24be23f88391062 0x31040f883191995 0x24bc42289df8666)) (q (w 0x15542ab883f107a 0x88414c492f80f2 0x124497884293db 0x24be09e812b00ba) (w 0x134418584ad11e5 0x1b24213842313e6 0x27c648c88c70cee 0x1fd4461875308fe))) (q (q (w 0xd3c1a8887b115a 0x1d1c4da4a2f86aa 0x155413a824d0e7e 0x19dc463891a849b) (w 0x26f41268a2f070e 0x1ae44c28b0a849b 0x230c0e8879b0cca 0x19dc33c88771152)) (q (w 0x293c4d4838708fe 0x6bc4e886c513a2 0x7460c48555049a 0x314362c1f11995) (w 0x11fc04689f0936b 0x1d343f488a110de 0x26f61a8834f1176 0x1d2c4f8c3331369))))))) (q (q (q (q (q (q (w 0x22d2517c7490982 0x155c45584b713e2 0x27c423f88b093e3 0x28bc19488c70d92) (w 0x1554287834d137a 0x1d324dec0790aae 0xca43a884c10bc2 0xbcc1c48677118e)) (q (w 0x178603c8555137a 0x9d452c84c10ae1 0x4ac0c485e104de 0x12409e892f03a2) (w 0x26f602e80790aaa 0x22ec3cb847f1671 0x17a42558bc693e3 0xccc23f854913aa))) (q (q (w 0x274c3c4877d0f36 0xce24e9c34d06a6 0x19dc48d866504ae 0x274c4eac38713ea) (w 0x155c2aa814d13e2 0x274c3cb49f180f2 0x24640a689f506a6 0x26f40d789f104a6)) (q (w 0x7440c485550aae 0x1e4024813d125e 0x95c49541d180ba 0x5344fa891904a6) (w 0x8846c2492f86aa 0x225437085711266 0x24bc44d80790aaa 0x1e40c481d1106e)))) (q (q (q (w 0x2fa43cb41d180ba 0x138426e85b6937b 0xd344ce89b489c3 0x12ac51b85e90b1a) (w 0x1edc20c87bb178e 0x15542ab8cbd0f72 0x11fc3da87ab0f3e 0x62452f85b78f7a)) (q (w 0x4ac02e804900f2 0x7443d881d1027a 0x4940ff85ce827b 0xc7417682eb0f86) (w 0x2e7c1158de083a3 0x145c15085cf0676 0x155c42a885303a2 0xc7442488510aaa))) (q (q (w 0x274e20b850a933b 0x18ac333814d1339 0x267639e81890652 0xa844998df910b5) (w 0x215442981d10a2e 0x6bc3c385550aae 0x1f344278189133a 0x21340958079108e)) (q (w 0x4ae02e813d105e 0x214c499851b0189 0x15f4214855710aa 0x62439e87f310b6) (w 0x216a0e8c84d10a2 0x246419982571512 0x214c319860510ae 0x155c369843310aa))))) (q (q (q (q (w 0x12cc2688aad0aaa 0x5340e881af0f0e 0x11fc41780790312 0x174024812b10b2) (w 0x4f43d4813d109a 0x375c5b8875280bb 0x1b246cd82f30d56 0x26e44c2894b0cee)) (q (w 0x2aec315862d118e 0x1d2c3a6873f033a 0xe1c1508a148257 0x231c4a5867705c6) (w 0x3c13e413d8c5a 0x104c07282bb0036 0x6be3a48b87068e 0xdbc3a9892d0fd5))) (q (q (w 0x4e40e8c1af069a 0x1d0c3a6874b0256 0x67453e808d04b2 0x4ae03c85570aaa) (w 0x1292209c4b11681 0x22e421983b1099a 0x41c20988bd0ac6 0x221c46287e910de)) (q (w 0x25bc31589b90aaa 0x1e44f982f30c5a 0x60c463867704fe 0x2d7440947eb833a) (w 0x1b242d984d10276 0x204e0ce8183118e 0xec41e488e31181 0x27042e784751596)))) (q (q (q (w 0x41c40984b1116e 0x6740c1862d12de 0x173c2588ad8933b 0x1b244ce89c7111a) (w 0x26760ce8183118e 0x122c219825f0949 0x26741ab86970917 0x26e42ab85550fd6)) (q (w 0x19dc4f982f30c56 0x67403c8183118e 0x1fae28b85ce8d2f 0x1a5c412803b104e) (w 0x15544f982f3058e 0x231c33b80790aae 0x1a5e1a6819d0306 0x10cc1d8847517e9))) (q (q (w 0x14243a784d303b6 0x3c1ea827d0a06 0x2e1c0d781510036 0x1d2c39c81070a2e) (w 0x1a5c3a187490e9a 0x1e42ab8555069a 0x4ac0c1862d12de 0x104c3a941af833a)) (q (w 0x1ccc39c86ab05ea 0x9cc17987430e7e 0x6bc1c3838504ea 0x6740c188c70cee) (w 0x4ac03c85570aaa 0x2a4213804a835f 0x19cc3048369048e 0x16645f685ed0826)))))) (q (q (q (q (q (w 0x25bc30a81bf03be 0x2f54316862f027a 0x52c09c832f020e 0xbcc13f8275028e) (w 0x12e0ce89f3058e 0xbcc02583570201 0x155c2aa819d13e6 0x4e41a6834700f2)) (q (w 0xd5c10481008097 0x12c33b88c717aa 0x67408b834d068e 0x4e403c85570aaa) (w 0x22140a2888c8097 0x24ec0838357110e 0x155c2aa819d0096 0x1d2a025c07904ea))) (q (q (w 0x2894025874d03a2 0x67409581af0272 0x1e42ab855502b2 0x173c23a8b148097) (w 0x1d2c35585170ea6 0x1b62054c7430e9a 0x22f45c3804f1a5e 0x19dc1c3834d0aaa)) (q (w 0x6740468183118e 0x732080c07904ea 0xacc697844b134e 0x22dc0b583468257) (w 0x27a42ab81010caa 0x19dc1c3834d063a 0x6740468183118e 0x1b62080c07904ea)))) (q (q (q (w 0x27a44628b871b7a 0x13c2458100828b 0x51420386c10aae 0x231c33b8387069a) (w 0x9d40ce808d0306 0x13e03c8555063a 0x13c1ab89c71aa9 0x19dc1c3834d0256)) (q (w 0x15540ce8183118e 0x9d418e89e90aae 0x1b52027c079011a 0x5ac13d8101970e) (w 0x155c2aa8145068e 0xc744f389e900f2 0x1b54159821082d7 0x9ec0768d4505da))) (q (q (w 0x27a40ce834d1276 0x7465c386d6835f 0x16340e88a4b06ad 0xa8413d81011bae) (w 0x4ac0a2834702d6 0x1c0c0278139035e 0x2a413a808d080e 0x12c18e89e913ce)) (q (w 0x1e402e85550aae 0x2d744c0404b833a 0x67425884d108fe 0x230c23f8aae809f) (w 0x60c475804e8203 0x11dc3f0404f833a 0x6fc23f898108fa 0x1804364825b09a2))))) (q (q (q (q (w 0x9d40ce862f118e 0x20aa0b5c4b1011a 0x20843e288190662 0xd24115816b17aa) (w 0x2340ce804f0272 0x26044588826809f 0xb5411f825a82d7 0xd9445487f10126)) (q (w 0xb1c0b58a1d04fe 0x19dc36489f3070e 0xcbc31788c70c02 0x404046855502b2) (w 0x6be0ce8275009e 0x190c18581e704b5 0x2fb4469864f0456 0x4142a486d30692))) (q (q (w 0x20ac413816b0272 0x6143e288191302 0x4040d78bd50306 0x155c2aa819d009e) (w 0x2232027c08d04ea 0xc425584b110ea 0x1f6440e888b110e 0x674027885d1102)) (q (w 0x12c466c404f8aaa 0x2232080c101020e 0x1f6440e888b12f6 0x2514080885d1102) (w 0xdbc2ae83870cfa 0x67413a804f069a 0xdbc26085e8809f 0xbf40ad84ab125a)))) (q (q (q (w 0x1ce43a8810708fe 0x15540ce804f0e86 0x22ac4fe8310809f 0x11fc23e847715e6) (w 0x101c36984b109a2 0x4060ce8079011a 0x40405183190fed 0x1bec45a40a3833a)) (q (w 0x265443c88bb08be 0x13ec061410186de 0x28c1b7810108fe 0x101c36985570aaa) (w 0x28e0ce8079011a 0x135c2258ad1002d 0x23dc1b7838f0566 0x220c442888b110e))) (q (q (w 0x155c2aa819d0146 0x28e03c804b009e 0x24b45e3844f0e9d 0x11fc3a587330e7e) (w 0x4ac3a740c38ea2 0x12ac1798bc713d2 0xdbc26085e911a6 0x1ccc3a8847f0186)) (q (w 0x13c05187430e7e 0x67403c85550aae 0x4e43c0404b8096 0x173c4e0846b1026) (w 0x13e0ce8a4f0276 0x1e0c416813f1405 0x13c1798db1020e 0x155c2aa808d033a))))))))) (q (q (q (q (q (q (q (q (w 0xcc0758130809f 0x32c1f780550016 0x27842e785cd0b4e 0x12ac43a87968147) (w 0x11d401d813b0282 0x1e0c4638b448187 0x36c44f981070cee 0x30a065c08d033a)) (q (w 0xbcc051803b0cea 0x1742aa804f0196 0x12c03c808d033a 0x10cc5a5874e809f) (w 0x1d342ab84a50e96 0x11dc4dc86770842 0x18ac463847508fa 0x2bc409f84b30282))) (q (q (w 0x1ccc3a387390e5e 0x67403c804f0e7e 0x1c94446404f8096 0x231c33b838706c6) (w 0x1e3413a808d168a 0x67403c804f0e86 0x12cc5a1404f8096 0x17f440340c38f06)) (q (w 0x1fc43cd835f0282 0xbd42ae88771152 0x32c08382fd05f2 0x12cc01840cb833a) (w 0x22043ec888b0f1a 0xc60ce80cb10ba 0x1d0c3a883f90e5d 0x1e402780c30062)))) (q (q (q (w 0x2c82018c04b033a 0x137c12483630f12 0x27042c685d50bb2 0x11dc21185cf0b9a) (w 0x293c268847508fa 0x1e5c5c78794809f 0x11d426884b30187 0x15542ab804f0146)) (q (w 0x1b4c18e819d00f2 0x1e404684070e52 0x28c446404f833a 0x2d14268867108ea) (w 0xc74027878d0966 0x1e404684070da6 0x884062404f833a 0x1e742a489bd1266))) (q (q (w 0x1e4c3cd87970662 0x6743c487910efa 0x135c54540a38aaa 0x10cc23f88bf116a) (w 0x12cc25284d1085a 0x1b042ab80a3027e 0x67404684070da6 0xffc4f940a380f2)) (q (w 0x122421186770d16 0x2d1426888c7091a 0x1f64445878d0966 0x13c051885d1102) (w 0x9d404684070da6 0x2a2027c19d00f2 0xc744f485550aae 0x1a8448283888147))))) (q (q (q (q (w 0x1cbc259819d04a6 0x3b433f8633168a 0x11fc26887410da6 0x1cbc25980a30ea2) (w 0x67403c804f0e86 0xc602e804b0062 0x151c21586a50dd5 0x26141b085d5080a)) (q (w 0x1cd2025c62b097a 0xe1c171895106ba 0x19fc33083cf07f6 0x17ec39486950c8e) (w 0xe7c2a7404f96a2 0x2b5a051c39b073a 0x2d4402787290386 0x145c450404f8146))) (q (q (w 0x2aec0a3804f113a 0x16340258281020e 0x11d42e785cd1382 0x674268847708fa) (w 0x1f8c6cd85ea8153 0x2a417983890cee 0x674268847513c2 0x2442ab8555014a)) (q (w 0x1e412c8253011e 0x70c26f8ace8153 0x41c17185d50146 0x2704140858d06c2) (w 0xbcc0ce85cf0b9a 0x10cc39a40cb858e 0x41c55d82e3073e 0x3ae23a803b1852)))) (q (q (q (w 0xe1c1c482c70196 0x18cc3308975130a 0x1b4c36486cb0cfe 0x155c2aa819d0152) (w 0x964129808f0122 0xfec55140a980f2 0xb8c25284a70386 0x4f44dc894b0272)) (q (w 0xd12065c62b0c5a 0x54415d810185ae 0xdbc4ca899f17b6 0x1f8c6cd8a428263) (w 0x4c417983890cee 0x674268847513c2 0x96412985570aaa 0x2ca4140413180f2))) (q (q (w 0x15544f085cf17b6 0xb1c07589950aae 0x25d41c3838905e6 0x1b2433f86330cc2) (w 0x2a41b781310da6 0x23c048832f033a 0x3ae03c825904a6 0x4c645e8a650fed)) (q (w 0x2654080c1130201 0x5ae1d18502827b 0x15341e381af8752 0xbc4f088c5092e) (w 0x179c2d3813d14ca 0x4c41b789950bd2 0x2f520dfc4ab0962 0x1734140858d0096)))))) (q (q (q (q (q (w 0x366a025c19d0b9e 0x276431682511296 0x67408381d197aa 0x79e17985eb03bf) (w 0x54425284331875 0xdbc4cf8bdb0272 0x134423e804b0262 0x18ac46386c91372)) (q (w 0x79c2e7828117aa 0x3ac09d8db713c2 0x1e42aa8557037e 0x366a075c0a5033a) (w 0x189c20541bf92c6 0x8262aa8557110e 0x32a075c07901d6 0x12cc3d0814108fa))) (q (q (w 0x6743ca889d0423 0x22841084247820e 0x846083819d0f2e 0x145c4998a4f0151) (w 0x94c12c82470422 0x24419785550aae 0xb92108c079011e 0x2a2123c475089a)) (q (w 0x1e42aa85571486 0xcbc10887830966 0x134423e804a8153 0x67452781310276) (w 0x1e42ab8555014a 0x30c12381408097 0x155c0ef82f30096 0x231c36480790aaa)))) (q (q (q (w 0x3ac054819d17aa 0x79c2e7404b8062 0x15542ab89e10502 0x1b24268847500f2) (w 0x1e0c2598b45118e 0x3ac0ce80a90096 0xc403c82090062 0x10b454a88be8097)) (q (w 0xfec1e7854f12a2 0x17ec2c689910d2a 0x2aec0a3804f0bda 0x22a43f888b50196) (w 0x67423f847d08ee 0x41c25880a3065e 0x1fc43198ace809f 0xbd436983611152))) (q (q (w 0x56c26889a905fa 0x67425880a3009e 0x13e0478091020e 0x28e0ce81bf0711) (w 0x230c2a4836f0df5 0x28fc60688bb116a 0x13c05182f305fa 0x15542ab825304b2)) (q (w 0x2efc49d40a980f2 0x10cc25040cb833a 0x1c2c323859b07f6 0x12c45a880cb0c16) (w 0x18ac4c289b9020e 0xbd417e819d17aa 0x32e23b847d05f2 0x22ec1b784b70df5))))) (q (q (q (q (w 0x3ae2ab88b50aaa 0x230c25880cb09a1 0x303445487f101d6 0x77c17982fd147e) (w 0x2f5446386c90aaa 0x18b44b78599033a 0x1e408380a917aa 0x2fb40c040a9833a)) (q (w 0x1b4c1b0863303a6 0x13444d4830b060e 0x3ae0ce84b102b6 0x2fa437d82950111) (w 0x1ada044c36f0a92 0xd741b083010cfe 0x13444d480ff0da6 0x22441684b101d6))) (q (q (w 0x155c1298827104a 0x2084411819d0aaa 0x1e404888190f8a 0x26a45ad83888263) (w 0x4142f685f917c2 0x60c0c2814b028e 0x1b4c33f86330292 0x6fe0ce84b109a2)) (q (w 0x155c41380891049 0x6fc41688230aaa 0x20644c0882b0262 0x1e405488210f8a) (w 0x2642044c04b0062 0x7742448aab07f6 0xb8426883dd02fa 0x12c43f186b9128a)))) (q (q (q (w 0xe2444686770cfa 0x67412982590206 0x23c3ec888110ba 0x33f411584928153) (w 0x4e45a88349068e 0x19e446389850306 0x21740ce83890cee 0x123444685551102)) (q (w 0x146c3ed41318912 0x9bc0eec57302fb 0x15544438557110a 0x4c41a682fe83cf) (w 0x1554443819d0712 0x223425881e7111a 0x19fc0f383888263 0x12c409884d10da6))) (q (q (w 0x2a40ce8103111a 0x224445897d103a 0x226025803100f2 0xa8417e85c91185) (w 0x9641c080a3009e 0x1e42aa855704a6 0x32c461404f833a 0x1fc43cd83cb0282)) (q (w 0x77c17e88771152 0x1e42aa8557009e 0xf5c2e4404f833a 0x1e4027882b1766) (w 0x2564446404f833a 0x6740548103168a 0x2074445897d0f1a 0x1e40258089009e))))))) (q (q (q (q (q (q (w 0xcfc0a2404b8062 0x5aa027c15313d2 0x2b6c0e681c703fe 0x2994089891d05d6) (w 0x279c4f48153009e 0xfdc03d4089863a 0x1ee36c807d0472 0x1ec53282d71a49)) (q (w 0x279c4f4808904f6 0x1ee03c8555063a 0x1b5436c81cd0d35 0x22604b8d3b083a) (w 0x1e42aa855700f6 0x112a03dc31d13d2 0x2a61598d2f039a 0x1c9c4e088ff1839))) (q (q (w 0x32e18e819d0272 0x12f454c80ff0301 0x6744b38953117a 0x23c0488a4f0aaa) (w 0x5ae4f38bda8263 0x173c2e686b31381 0x26a433c8475130a 0x29940b5834d070e)) (q (w 0x2940ce82530262 0x4c652785570aaa 0x79e0ce89310f2d 0x6745ec84bd1689) (w 0x270447f85f083ff 0x29940b5834d03fe 0x32c057813103ce 0x155418e819d149e)))) (q (q (q (w 0x299419340af8aae 0x1740aa806b0536 0x15542ab808913ce 0x22618e89e900f2) (w 0x8e43a081790695 0x24746a286d901da 0xc744f389e9118a 0x1e42ab85550186)) (q (w 0x32e089898e8187 0x2bc04480c314ca 0x279c0ce80790412 0xc4025807b063a) (w 0x73418c800c80f7 0x54422580a909c6 0x19ba044c2b302a6 0x343418c899913d2))) (q (q (w 0x2be159808918aa 0x21ac061c47f178d 0x4c645a88b30fca 0x1b5c32681bd0185) (w 0x4c46de80c38de2 0x22dc6de895a82d7 0x316a0bcc16b0962 0x134086809b03f6)) (q (w 0x30e09880c3037b 0x12c445b81bd12b5 0x54c0a880c38186 0x44c56d41318aae) (w 0x16920ffc89f03cf 0x144104c01309ce 0x5e403e8097015a 0x824061417993d2))))) (q (q (q (q (w 0x3582061c1790632 0x37c1a5843b078a 0x4415880e50216 0x2bc2ab81310186) (w 0x37e0a98dc48187 0x2214098c62703b9 0x15542ab80c3110e 0x13c12f816a8187)) (q (w 0x13e0a8815306de 0x22402783190201 0xdbc4ca85570aaa 0x313c2a48144809f) (w 0xd1c49282b30632 0x30c1b78103009e 0x13e0ce80790aaa 0x2b454680511b8d))) (q (q (w 0x1dc5d8853f083e 0x22d404b807500d6 0x27a403981551156 0x1dc686853e8187) (w 0x155c061831900ea 0x1de02e819d00f2 0x1dc0aa810b0251 0x67402e80c30632)) (q (w 0x23ba03bc0790aae 0x1e34446888506c6 0x67452780771116 0xc4025807b009e) (w 0x1de03c855700ba 0x25c19380510159 0x151204bc15500d6 0xf0c04b82b10216)))) (q (q (q (w 0x12c03d804f00ee 0x250203bc05d0062 0x1ce4f486f100e6 0x1cc4cc81bd03fd) (w 0xc403d804f033a 0x12c03c855700ba 0x12c03d804f1816 0x1ce03b805d0062)) (q (w 0x2eac17381290fb5 0x13c0ce80730632 0x174018804b00f6 0x118c57c407380ee) (w 0x1f0c04bc135025e 0x5aa061c04d021a 0x2a64f480a91b06 0x2a456685f30b49))) (q (q (w 0x30c2aa85570206 0x2a6027819d00f2 0xf0c05483190195 0x1ec027807700e6) (w 0xc6025803100ba 0x12e00680171b21 0x1f0c1778035012d 0x6744f14035821a)) (q (w 0x240058156809f 0x1de26b88c480e7 0x22f203dc01302ad 0x1ea04bc83f125e) (w 0x67404b407b802e 0x24bc45740978aaa 0x1b52054c19d1076 0x5c68680131aca)))))) (q (q (q (q (q (w 0xe9429f40c3801a 0x299406141018752 0x1e404b85570152 0x13e0188049009e) (w 0x2a63e5892f12b5 0x2a2081c14d1029 0x287c14140a9833a 0x243c153862b13ea)) (q (w 0x209c45087e91172 0x17442d9819d1412 0x4a60a685570aaa 0x4d62718d65113d) (w 0x289c0948a650186 0x1554024819d017e 0x13c01880790aae 0xf1c29085ce809f))) (q (q (w 0x148c2e740bf973e 0x5161ba81768253 0x4da0b5c09700f1 0x2fc1de80e700aa) (w 0x2af202ac9e7173e 0x4a402a413780e2 0x5e618e89e7173e 0x2bac17585831995)) (q (w 0x375c54f8299042a 0x55c2e1813683ff 0x245209bc0731b2e 0x7fc55e420981b2) (w 0x365c0b581790776 0x55c03885c300e6 0x1ea0ffc31d0412 0x1c40ff829b14ca)))) (q (q (q (w 0x174104815700d6 0x13c18e89e70062 0x1540738dc880d7 0xc744f38b9f017e) (w 0x5400c80a880ab 0x266402a40a9801e 0x27b42b6405582f2 0x10540a240bf8ae2)) (q (w 0x5ac02a80bf0822 0x79a02ac0790152 0xc744f3851d0a4e 0x39c2328174817f) (w 0x173c2e680bf078e 0xc744f38b9f06ea 0x299436781e681cf 0x2040a2841102d6))) (q (q (w 0x1ac054805501ce 0x279c018807900ba 0x300a02ac04f063a 0x1ae1d48015074a) (w 0x173c2e680bf179d 0x2a618e89e7173e 0x173c4cf821b1995 0x332c0f88abc817f)) (q (w 0x279c03d80bf09da 0x1c403a85c300e6 0x1ee18e820902ae 0x332c009800d038d) (w 0x39e4f3899f017e 0x35d20a2c1131211 0xbb417782bd0436 0x75403f8173023e))))) (q (q (q (q (w 0x279c07381451332 0x4ba03fc4c3063a 0x42c00b82ef0432 0x1ec03fc07f01ca) (w 0x279c03580a90776 0xc402e8055063a 0x72c4834055809e 0xc744f3807e80f7)) (q (w 0x293c0ce83cc80ff 0xc740ce80790fde 0x1e40dc83b681cb 0x13c072831d033a) (w 0x56a027c03100aa 0x41c258847f05fa 0x67440a88451086 0x39649788c280ab))) (q (q (w 0x1e405180e785fa 0x374441640a3833a 0x95c05188211032 0x28e03c855504b2) (w 0x24ec17e83551185 0x47e0ce810703be 0x55e0ce892f1059 0x1e40ab80a3023d)) (q (w 0x94c07381de8147 0x1e402a81570146 0x20fa02ac049033a 0x11fc17e8555171a) (w 0x28e0ce88151086 0x12dc45a86fb1175 0xbcc17e8a3f181a 0x77a073c5570aaa)))) (q (q (q (w 0x19dc1a680e703ca 0x67448788c713ea 0x27e449940e7829a 0x155c0738827104a) (w 0x15402480a30aaa 0x674036405580f2 0xd84554405580aa 0x26a40a4838901fe)) (q (w 0x23c129867f01d6 0x13440df86d30122 0x211442184b108fe 0x6743e488311072) (w 0x23e0ce80e480db 0x1a8c1ed84af0855 0xd4431b847109a2 0xc1c185896f0d92))) (q (q (w 0x15a431688c713ea 0x24bc46787f5115a 0x2942aa819d029a 0x24bc3fb409188fe) (w 0x67404880ed1356 0x6742b3408f811e 0x1b4047824c8123 0x1b60ce8079012e)) (q (w 0x23e41f89df1079 0x35a204bc19d0bc1 0x23ca051cbe9052a 0x11141ed830b095e) (w 0x11bc238838909a2 0x19dc3648351069e 0x18b446389f512de 0x53423f819d119e)))))))) (q (q (q (q (w 0x155443787e91142 0x39e0f9838881cb 0x8bc48d890d04b5 0x74c0ed85ed0602) (w 0xbcc18582ef0bea 0xd341a8834f01ce 0x6744ea40eb833a 0x41407f80ea823f)) (q (w 0x1fa443780e501da 0x47c23f85551142 0x1a8c21540e5829a 0x11141ed84af0d0e) (w 0x1664237847109a2 0x23644b786c909c2 0x11fc467862d118e 0x56e4b6811282af))) (q (q (w 0x19b44a284d10956 0x5ae15082570676 0x12a4270839f01d5 0x70411784af132e) (w 0x2364364833b09a2 0x18b446386671372 0xa840b5891b0c56 0x41407f82ed1356)) (q (w 0xbcc072815701da 0x53408f834d01ce 0x15540ce8097014a 0x23c309847f00f2) (w 0x1e42aa855700da 0xc4024804f00aa 0x22d437d879a812f 0x22ac43c84b71176)))) (q (w 0x782072c5570aaa 0x236436480e508fe 0x231c1a6835306fa 0x53448d80910c5a) (w 0x1b4047809704a6 0x67403c85550aae 0xc402780550092 0x63)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1135009921240342615),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(14,1121530462466408600),(18,23021416343095400458760059978073857048005549752351),(21,12483739734),(23,136904835449001),(24,7084333434758779904031),(26,6789226065828324253831),(29,14564114486),(36,12886425686),(37,125355601035280),(41,11677868118),(45,37783175050991663111733270),(46,105564794527897),(48,16241721458),(53,13087752366),(55,13624279181),(57,12483518599),(59,133606770761902),(60,1425454),(61,7158165463545855164550),(63,42041886194303329618788725493779873945),(66,130302598029450),(68,8965959893569011671193),(69,127558785302702),(73,2515266397298923014271456770277404),(81,139104396017809),(83,1116992773347090489),(84,76473745488014991550693529),(87,76171477315259724014526617),(95,76473745542053789099810985),(97,75264524628574976406257766),(98,15839559848),(99,1116998270905163831),(101,125356876300444),(104,26599578080260235488075790),(110,116010960470195),(111,842259452384034902),(115,5131915131752229028287353928941600),(121,792729753027199111),(126,136905372827817),(128,1597610),(129,837769589873172507),(132,9335173933341664993310),(136,12215058583),(137,15302287528),(145,37783396443450692887576608),(147,819738700904062999),(148,1121528812863422633),(149,8965964399369474465938),(150,1711436585663037537),(152,132506654482518),(154,75264524633078576033628262),(155,1035937877941510290),(157,537320986753730234229943689230),(158,139100838912168),(160,29319698144455136666443805),(162,8412589097106617467026),(164,11806479223652350337056),(173,139102986330280),(177,1121515066819469342),(190,132506789404758),(210,702614870398582801),(214,9664208929),(215,15571148995),(222,1040432129505370247),(226,23757373539),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(232,1764730584649793254458840997609486),(234,873791246241448070),(236,1597608),(238,132506654736470),(241,14351810109017361276934),(242,11806208971939372072975),(254,819750800968704134),(256,1035927981128999046),(259,8855000171860634304542),(278,37783211944467164335308832),(280,1342097980676988938),(285,15435743279),(295,824254950418817166),(298,6369444173130808762021906334605338),(316,139104931807279),(318,616567590700032066021399904430),(321,26296202859679909463449626),(337,5771894817),(338,277331515718200797126260490274),(341,1044962122311000233),(342,11289920813158069854226),(343,11289920815357093109778),(347,4908818530841300756292857697140758),(348,1139547061408899260),(349,133053122240658),(350,133053390676114),(357,114859759342597481028821024),(359,103679242064305492200938907126990390958931492151916091903630901279),(363,15302221992),(364,16980516913),(365,1121528813869506649),(379,2776704145149294679840776355099346826906828831),(386,11806208973589042167833),(404,10551803348380549373969),(405,9150670529787174715544),(409,9335147008513138966702),(416,871584749912597875665628561425),(427,139104931725359),(428,160950341171361687691292172326),(435,1396214301983170582),(447,309521584107519482296655028257),(454,343045835616014610675760420805399843962911),(472,1540294300385599510),(473,14794739153262386675778),(481,16980418716),(487,1468229558448218118),(489,111064164450439),(492,19647258443769736931434535),(497,1414163272303001631),(500,139104931405854),(505,181424519471114),(515,8782746403266620561577615816794126),(516,136905372803102),(519,1080992019110232231),(524,16309346334),(536,1085497268072095830),(539,12470512451469814947858),(540,4464634531228745654297),(542,14228807826),(543,16242073746),(544,1585388571379564576),(549,133605830836370),(572,1292596320880222230),(577,1121523314097201318),(583,869298093920854161),(588,3579082729849386254368),(593,1540294300385599558),(604,100065759379479),(606,710652844971044110869247524896),(608,1139541007517220880),(611,1135039055009685597),(612,16980222122),(613,1094477526070509718),(615,309521584070535900715876286496),(618,1621353595046060072),(620,16242229475),(621,846779546028187787),(624,206716307021912),(638,1085494519024451751),(639,136355079839911),(640,3247018815225405685786),(647,455617245211614288446318968863),(649,4464580488031405129753),(650,13282160193960348811304),(652,1032515441575152631512595652639),(658,34759864332708323501744142),(660,1117024664621465768),(661,76473745663680668939780273),(662,1117020816129196200),(663,9150666051479267508390),(673,131956831649820),(674,1026921332301045910),(679,3394592767815082098710),(680,138554573168844),(684,213862528630830),(686,19647258389713345988182033),(689,139104933011687),(702,1139541010738053167),(704,3394534208924291514394),(712,13872496542212319518776),(713,127008761110663),(714,337788664958500870),(716,188022327369750),(718,13724936101522781667380),(719,1032536902406527520762688397343),(722,15839223947),(724,71633467020665991259979826),(725,1117027414004564156),(726,136355885498580),(727,138554908754132),(728,138555110105300),(731,42041865864848676644317067951418376222),(732,136901614297174),(736,47282154250255),(739,511805285337479959051515661745160391819330),(745,106390084339080283384422432),(757,12215189558),(758,14351864145614343323654),(759,96218677321867),(762,14315123789751604543522),(763,2312442300355490579888528234397714),(766,15089887040847405711394),(767,309521584070576447955929595929),(769,3514655),(770,3547451),(771,11437499272096421175318),(774,1032495794575179481831784808474),(775,36573843362462369485094960),(776,138553901154351),(781,3350805),(783,3449113),(784,3514649),(785,3547417),(786,3416349),(787,132503030603862),(788,127558852468871),(792,16926990841650492131713038),(793,3547423),(794,2271889873848535090615370251567138),(796,14794739135668052885538),(797,14499591248083033849922),(798,103366643802266),(799,102816082608267),(800,14352026281799475060742),(802,1044962120431968425),(803,15052993570294320398402),(804,2711851),(805,1040455771153162409),(808,3186995),(809,9335169524304802750481),(811,36272091640008663909163026),(812,309517654212968340240143417392),(813,139104395600041),(814,126457260597382),(816,3547447),(817,127004733939783),(818,3383611),(819,3416379),(821,8523269561548874842287),(831,3547457),(832,3187043),(833,3689727158897085054986),(834,139104396042326),(835,14647165200672710262850),(836,3187015),(837,14942313105852063088706),(838,1139516820946133145),(839,869291496448458905),(840,614090801750042960051755999264),(841,3318087),(844,129757540204718),(846,869287647553724561),(847,1121502422637977753),(848,41210976598737292929888115818592722960),(851,3187027),(852,1121523315976298665),(853,9335173976776602599440),(855,34760196396650438494257174),(860,3383643),(861,2842911),(863,3514715),(866,8929264565456276480169),(867,80273610948638),(871,136905372827879),(872,96768768655505),(874,1035908187906162790),(876,1080944184179867760),(878,7158165463547868733606),(879,3481959),(880,139104126500911),(883,7158165463547868733609),(884,132503030849622),(886,6752197464743073595478),(887,626472620216036571570226184288),(888,1116972981198831736),(889,626472924476817976968210743453),(890,1139516821147689113),(891,3579060201952221806617),(892,1292566082363998234),(893,626470506366937860168910078109),(894,3416435),(895,3449203),(902,1414199006430904349),(905,9186937963152710967343),(906,4464548965583463874585),(909,10551929455767185514521),(910,11806208973589243494429),(912,138555110088899),(913,3394570222326268510222),(917,102816283967515),(922,282270278373146871828672757766),(923,6899906540166051995744),(928,3579064684661128273942),(941,684627416971264024),(959,86749614864629408064831520),(965,1896081970556502072),(977,12953542686),(992,1121523865061171369),(993,101167352135815),(995,15369650290),(997,837749804301860922),(999,864771402066083904),(1001,134156727894237),(1002,133605831123122),(1003,106115288473696),(1005,1376342),(1007,80273610948704),(1009,3383607),(1011,8929061902373466005673),(1013,1121528813870317752),(1017,309514329519363418673834614801),(1019,16912810108),(1021,1711436585461579836),(1029,138554908754137),(1030,9298280542513307263160),(1032,616564264050621847800773845009),(1075,36573843362462369216593952),(1122,16108011694),(1123,3383583),(1124,2629919),(1125,1445673074652561430),(1126,1117024659184681049),(1127,1288061931168718870),(1128,86447346525242053827764246),(1129,626468993438280442822187745312),(1130,1292568830941724704),(1131,102816283074587),(1132,3449209),(1133,16309420062),(1134,36574286156377732283760672),(1135,102261024088091),(1136,102265319989334),(1137,133606233923782),(1138,3579064712148986077210),(1139,139097952083998),(1140,8117414157133615882380),(1141,2892063),(1142,3088695),(1144,131951059804190),(1145,2028448957264014187371642338213922),(1146,100617260703894),(1148,1933507),(1149,100615380738099),(1150,133056343654570),(1152,37783396492985340919332920),(1153,102816082608270),(1157,1080949679992873053),(1159,10551929455768729026591),(1160,86441775162645191313514527),(1161,94012136865822),(1163,101167352135703),(1164,1288061931168718862),(1165,10551974495063806042126),(1166,136901479833735),(1167,8965991420966902775942),(1168,1049465169229701263),(1169,11437526296992653131814),(1171,1589839395724034140),(1172,10551974489564368805902),(1173,37781330205425513064038426),(1174,1134986277444886544),(1175,4611978784841914384415),(1177,16980517096),(1178,1044962122311065775),(1179,1139547611231568050),(1180,139104396001482),(1181,19647258394216945615552526),(1182,6752197464743610499168),(1183,1139513522008596634),(1184,80273610948694),(1185,1135043453593067613),(1186,3514721),(1187,2892097),(1188,1085473625417785504),(1189,3449143),(1190,138544975421470),(1191,3514711),(1192,4243165515952637394966),(1194,2580767),(1195,85772310036623),(1197,1134987379708313724),(1198,9298028310144627245212),(1199,1121523315305160857),(1200,36574286084320138514333728),(1202,1445686270402805782),(1204,2810167),(1205,1292563883072208918),(1207,3449175),(1208,2810143),(1209,26599578080260235488083990),(1210,3383639),(1211,3088727),(1212,2810231487194161326883344301137867051676991519),(1214,1116998272918667321),(1215,1040432131183337622),(1216,136351656386614),(1217,2892119),(1218,3416445),(1219,136903694680231),(1220,1116998272918749241),(1221,106114751053870),(1222,869297544836096124),(1224,14315123807345938333762),(1225,11678318638),(1226,16980418748),(1228,100616656593031),(1229,846779546028261515),(1231,1139547611231617208),(1232,133606032556210),(1233,16309330098),(1234,1139516821147631770),(1235,103366643826827),(1236,29319845722916825407553568),(1238,102816149790886),(1239,129755929600175),(1240,1085473625686343855),(1241,1026921331629957270),(1242,73148719990344726709993655),(1243,96217066496030),(1244,3416411),(1245,2842967),(1247,133606166642866),(1248,9298280537558256320614),(1249,842269348726972551),(1250,2776693255447742336798888149223309763525468189),(1252,1040428282691272873),(1253,869297544769020057),(1254,16108011715),(1255,1040432130981970062),(1256,1134992872366907451),(1257,127008761274534),(1259,15503745190),(1261,12886081569),(1262,85768349671451),(1264,1121515066149380249),(1266,75259211232127380304953374),(1267,16711983288),(1268,842274297670213779),(1269,132505715417264),(1271,16912711773),(1273,11806208971939372072977),(1275,3383667),(1277,85772310077578),(1278,864792845160398992),(1279,1715907196183052320),(1280,37783211921949166198521888),(1282,3039543),(1283,103366643761203),(1285,2028448957264014187361744988487686),(1286,2028404384168011861222355525255174),(1287,125356607864982),(1288,13872496542762679066649),(1289,1135043453391888414),(1291,103366643761299),(1292,16174129257),(1293,136905372336297),(1296,76171218835662161023672476),(1297,6863008486290155315225),(1300,14020088512500852293692),(1301,3121467),(1302,15167873163),(1304,139104396001450),(1305,102816149790862),(1306,139102985822269),(1307,139104597450972),(1308,131947905138705),(1309,864757652734271518),(1310,131951059804246),(1314,96218677321870),(1315,11585073225236054728730),(1316,1085473625686335657),(1317,1666395641519726642),(1318,1090003058870198289),(1319,138548934877277),(1320,102816082509885),(1321,1693481561116835896),(1322,1139544860908855483),(1325,1080969476101775534),(1326,1396207697464320022),(1327,76171476657679193709215774),(1328,4243192538101029683222),(1330,136905372278929),(1332,13872496542762007986201),(1333,1121515066820534441),(1334,96218408665227),(1335,9150454358654328242328),(1336,1094477526070542490),(1337,139104060383445),(1338,1950091627960090650),(1340,126039482614154373628395546),(1341,136905573990569),(1342,6715398548333900587023),(1344,1292581477406097430),(1347,10551929440923711389721),(1349,1094498968359362743),(1351,3394534208372723671062),(1353,693282995252667918627511648273),(1355,1292566082363932698),(1357,11806479192865420607517),(1359,136905372786864),(1360,869298094524833945),(1361,247614305056154502556540813318),(1362,931027632500050764523907579929),(1363,10551803340134145040406),(1365,1558314197057093658),(1366,3579082729849385910298),(1368,1099011914909311159),(1370,1288077324264382489),(1371,102815746965565),(1372,16926990841650492131721238),(1373,10551929453568162258970),(1374,8486412110995305644166),(1375,37782510927659966457446429),(1376,1121530462130856089),(1378,1544752266454679566),(1379,26599578134303431016497166),(1380,10588976081698453446681),(1381,26599578080272879938953242),(1384,1085494518957400233),(1385,132504104542368),(1386,72844274588336619263164551),(1390,136904701657289),(1391,2515308503280075497729613917339700),(1392,824256049930616982),(1393,1139540462862344379),(1394,1121523315976634537),(1395,544755278406032920444406988938),(1397,1121523315976364201),(1398,11437373169657520209951),(1399,869297544366366874),(1403,16175087821),(1405,828762948562706567),(1406,7545972555182002948031948809470034),(1407,116009685147786),(1409,36574249208858482286215193),(1410,37782510927672060481372190),(1411,157786093273114),(1412,12765673883391505096730),(1413,114860719424487788795879453),(1414,828762947891437703),(1415,1139544860908806301),(1416,12618009843415447429145),(1417,7158129430351393734795),(1419,133606166700245),(1420,13318999627365622546498),(1421,36573216146123571549315086),(1422,12617969311018800898073),(1423,849303339624973870246088081440),(1425,916178996508921049908308009042),(1426,7626953570371634206016490371997718),(1427,86749319432977109074837529),(1429,136903694680181),(1430,114857140314784724117061689),(1431,1558314196050108445),(1432,12987052816778924843040),(1433,100067235995702),(1434,1099011912292032595),(1442,1288047087694618638),(1443,6973711533054597242934),(1444,14564352146),(1446,9150404799260976144438),(1447,11806353092076122865689),(1448,7707625169460437396075983185444930),(1449,133605831155925),(1450,1085473625686147217),(1452,37782510927659966658904096),(1455,132506721984657),(1458,931043344219167655751412547668),(1459,1040432681274646678),(1460,4612122915974116933661),(1461,38383527424257194462714387713302462494),(1462,1139543212379472041),(1465,1085473625417711761),(1466,37783211944482009621430304),(1468,29319845722916825407619104),(1470,1441255788969852960),(1472,1139516821147566234),(1473,1049435481946013865),(1475,103366643654795),(1476,7121271971550816567440),(1477,1094477526137757862),(1478,76473449966252761090031648),(1479,139104932995303),(1480,1121502422705299632),(1481,8560329705972183711912),(1482,8929061901822569136274),(1483,1425511),(1484,93696068076206599713513494),(1486,102816284008602),(1487,9187505488733100589209),(1489,1121502421899804825),(1490,96218677297287),(1491,1121523865061171353),(1492,11806479192865622130720),(1494,1089974476467519658),(1495,1121528813937426601),(1498,1121523865061089449),(1499,1121523315305275561),(1500,14020088505352482938909),(1501,227062774988882),(1502,11275534360),(1504,10551785325185745502233),(1505,1094478076094898330),(1506,1040455770549117094),(1507,2332729673507802039258933757231136),(1509,126456052432950),(1510,131953610326070),(1513,103375185313602399407587400),(1514,10551929453568162258958),(1515,869298094524833937),(1518,163421989087055435124835434502),(1520,117269494144196338226946082),(1521,8486322025257252274310),(1522,9335137994166119268546),(1523,1085497268072095913),(1524,16980517040),(1526,14942159955973921529862),(1527,75264524642109967362801817),(1528,122105197422654854925770786),(1529,16107307038),(1531,571996609764109550677930729494),(1532,873796744135131270),(1533,8966135548799832473746),(1534,1040432681274695830),(1535,7158124910807975280774),(1536,8523413684433464967302),(1540,13651113095329600725047),(1542,15369437304),(1543,11437499272096421175334),(1544,129757943210096),(1546,13556883499),(1547,1121528813870399654),(1548,1121523865128444088),(1549,824254950418882710),(1551,136905372827849),(1552,1139547611231699156),(1554,8892366571509669814442),(1556,12617969311018801094687),(1557,106114214731921),(1558,1121529913381609641),(1559,12987070831177165439005),(1560,131954280759343),(1561,136905574211810),(1562,26296202859679909463449614),(1563,138554573078698),(1564,8929021365024385925136),(1566,1026926829792256142),(1567,68915929924027608517173394),(1568,12483625018),(1569,125356138160296),(1572,7158183480145401471146),(1574,1376286),(1575,1139547061408858300),(1576,12886278208),(1577,105562780868672),(1578,1135043461848514738),(1579,36574286124867380446691360),(1582,133606166544550),(1583,133606233923750),(1585,101716571013289),(1586,127008760971335),(1587,14832787602),(1588,102265051127866),(1589,139104396050608),(1590,1135007168165814326),(1591,1089950282312196193),(1592,1090003060883603553),(1596,6494042136800023224465),(1597,1026926829792256147),(1598,124258371461295),(1599,1026922431678636202),(1600,102816753770665),(1601,1121502421899878560),(1609,9187577558973266985127),(1610,623997044361407791260415492263),(1611,80274080784414),(1612,132503030603806),(1613,1139516821147680944),(1614,1121528814205984944),(1615,136905372410025),(1616,139104932995102),(1617,9335174003719671251113),(1618,136905574195369),(1619,132506721837225),(1620,9335137974922652352681),(1621,139104597450940),(1623,1585335794821431328),(1624,133606166700233),(1625,74959009283906837427200087),(1627,1121523865061171383),(1629,16106512414),(1630,139104126099486),(1632,16644243545),(1633,73146875099735434166681735),(1634,869295345141883040),(1635,1089954680358510679),(1636,96768768655499),(1637,1089973376754573478),(1639,132504104607774),(1640,15503081502),(1642,128104850071694),(1643,127555698098265),(1645,16711983256),(1646,1085473625283633206),(1647,14564303000),(1648,37783211921949165929889821),(1650,132502963740840),(1654,869296445190422574),(1655,16175112368),(1656,68915929842956765561438342),(1658,16644374648),(1659,1540294300922478614),(1660,1540364119910842390),(1661,1134973634403524694),(1662,1135040155125456982),(1664,846779546229465235),(1665,1139543211641413819),(1666,9298276039463032807607),(1667,109411608748178),(1668,1135043461781430389),(1669,1135043461780930677),(1670,1859752),(1671,74962256293718160435437736),(1672,8412589088309450457222),(1673,869298094524981417),(1674,1121502422705234089),(1676,12618090908758831259673),(1677,873801694353686703),(1681,1085463728873414798),(1684,1026926829926490257),(1685,1094478076094898346),(1686,896317493198766215),(1687,1094477526137757831),(1688,1026921882392518791),(1689,18777373889419200718953653516160606242),(1691,12618117945200002408470),(1693,101167351849095),(1694,9298262511619103187123),(1695,824254950485901447),(1696,9298280544163245916344),(1697,1040432681274720431),(1698,1040456870597681302),(1699,7121285486749288890539),(1701,309521584070576447957808676896),(1702,623997044361412274516124950697),(1703,132506654736553),(1704,132506654875817),(1705,1040437629345456297),(1706,1135044011537268920),(1707,15435964446),(1708,9298280542513239957673),(1709,124806986326186),(1710,136904432885943),(1713,1135043461848121512),(1714,75264524642109965081100456),(1715,16980517032),(1717,139104395690152),(1718,1974501),(1719,16174612615),(1720,136905372475561),(1721,139104932995265),(1722,1139547611231748280),(1723,1035908187906162735),(1724,1139544861982597307),(1725,132504104534062),(1727,100065758928919),(1728,136354877866031),(1730,1376352),(1731,66498447197151379519078544),(1732,10469466139),(1733,837755296490446875),(1734,102264782405655),(1735,79167052046361),(1737,15436415078),(1740,11806780977473848311855),(1741,11437373169657520111647),(1746,1121523315305357481),(1747,626470506366937860170722066589),(1749,710595718614070529746301829142),(1750,15435825199),(1751,75264524642111065398116505),(1752,19647110815760756311769105),(1756,869298093920878737),(1757,1099011913835569335),(1758,1040432681274515591),(1759,837770698042949747),(1760,74962256293718159898493070),(1769,15435964502),(1770,133605897412694),(1771,1121530463808970936),(1773,124258371362955),(1776,16174915754),(1779,1445687918126686230),(1780,96768768655375),(1788,20771215915279992755492794126762762269),(1791,1121523315305029718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x375a027ca651b09 0x36c417980559a82 0x145c03c804f0e8a 0x2254449827d04f2) (w 0x224403c85550aae 0x207c083889910c6 0x152036c03110fe 0x225444980558a2e)) (q (w 0x23e2aa855704f2 0x23a048c08d080d 0x4ac03c8031063a 0xd34036831d13d2) (w 0x2252036c0311132 0x6b4027c555009e 0xc444c807900da 0x1574027874480db))) (q (q (w 0x1b444c810700f2 0x23e018887f103e 0x1d1417b89170ab9 0x3960278078812f) (w 0x1b443f8079012e 0x23c0188899063a 0x6b4072889880db 0x353a036c03100da)) (q (w 0x224c6c2808f852a 0x25e2aa88950aae 0x26240838db10e8a 0x16cc0188079103e) (w 0x134c5688d8481cb 0x225c219858f0af2 0x1c0c2d9889b015e 0x224c2aa88950122)))) (q (q (q (w 0x313a048c87f0aae 0x1b8437787370112 0x22603c85b30122 0x3b4048c31916cd) (w 0x2241a6855d1b0a 0x22603c85571126 0xd437085a50fbd 0xd8c179889b13d2)) (q (w 0x231c33b8d9913e6 0x234044878f168a 0x39403c805d0e8a 0x1b6018887f00da) (w 0x1b4044c09700f1 0x2240d6406d8062 0x1b6018806d0113 0x9bc13b8be91129))) (q (q (w 0x224c1998896815f 0x15542ab8255112a 0x24bc44d8837029a 0x18ac31686671296) (w 0x20dc0a680791576 0xc443f881f00da 0x9644b2838281cb 0x26246d5818704a6)) (q (w 0x53403c8355009e 0x224a027c031103e 0x155c37088950df6 0x226c43188910aaa) (w 0x41c07281ad009e 0x20dc43f8079103e 0x4da027c03100da 0x361403f88e903e2))))) (q (q (q (q (w 0x130c2f484151996 0xc7437980a90776 0x16aa03fc8631122 0x225444985e50666) (w 0x2a62aa85570dc2 0x174497889b00fe 0xc4036883700f2 0x42c225404f809e)) (q (w 0x224027407f85da 0x9e403c404f8062 0x63c497889b0152 0x20dc03c804f0f1e) (w 0x6b2027c03100da 0xc403c80e5012e 0xc64057850e812f 0x1e4497889b1b0a))) (q (q (w 0xd34018806d106e 0xc40448097009e 0x89410b85048063 0x1b6028812e809f) (w 0x2c1423a89e10185 0x1ee43df87b513b6 0xc403c85570aaa 0x25e64c85728113)) (q (w 0x1ee43db85170112 0xc403c85550aae 0x1c3c5dd841e8113 0x163c48085bb0792) (w 0x1edc20c87bb0866 0x325a054c47f0aae 0x81c054808f002e 0x297c23f82fd035a)))) (q (q (q (w 0x155c3db80890f7a 0x1e43d787b50f4a 0xc43df84b10062 0x2be2ab87b68153) (w 0x1bec3db40c38832 0x15542ab8cbd0f72 0x69c3bd80e58f5a 0x11fc17e80e701d7)) (q (w 0x26543d783e90f7a 0x179c29987d281cf 0x39c03c411f8bca 0x2a401887a50062) (w 0x24745c386c681cf 0x58c23a8b690ef6 0x4de3df831d13d2 0x6f4363810b1365))) (q (q (w 0x155c10387b7011e 0x1ed44a68b05035a 0x1ebc3de847f0f7e 0x11fc5b4877b170e) (w 0x4dc3d787bf0f7a 0x43408586c6826f 0xacc11c854502af 0x32f462741639a56)) (q (w 0x4dc4ca83e902c6 0x39c3d3803100f2 0x299462640e78062 0x4a61928128826f) (w 0x22601880890f5d 0x1eec2a08a1306fd 0x15cc20c85710a1a 0x9bc2ab87b714be)))))) (q (q (q (q (q (w 0x1ef43df82770f72 0x1e43d7808902d7 0x9bc3dc8be90062 0xc403c80e704ee) (w 0x5d625888b68113 0x5e617e847f0b7d 0x6e600a80190da9 0x1ee43d7813702d5)) (q (w 0x39c13a873104ee 0xae209bc03100f2 0x1ed43dc810902c6 0x22409b82770f4e) (w 0x226018807901ce 0x26a2061c0c30f75 0x69c25987bd08fe 0x32ec3d7877b1942))) (q (q (w 0xdbc1a6803100f2 0x42623f8b7881cf 0x21209bc8e70e61 0x15c405a80b300d2) (w 0x9d409b405180a2 0x1e9c018807901ce 0x1a605480890062 0xbaa042c51f0b95)) (q (w 0x172c24a82151a7a 0xc7429181290ae6 0x1a403c8c4d1976 0x23c3db40698062) (w 0x1efc5828557035a 0x32ec3d787bd08fe 0xc403c8069189a 0x69c25989a880d3)))) (q (q (q (w 0x14439840a98ef6 0x9bc13b82750f72 0xfa43de847f0152 0xdbc1a687af189a) (w 0x174018807900d2 0x14601887a70112 0x279428b80970359 0x15542ab87b90f6e)) (q (w 0x183c50c865880bb 0x15543dc84b102d6 0x1ef423f87bf06aa 0x12402e87bd05fa) (w 0x392034c7a5065e 0x11042f340898f6a 0x258433e858d128a 0x1dec0d38353070a))) (q (q (w 0x1ef417e847f0112 0x1e43d2806907d2 0x14419780490062 0x3400b86d880d3) (w 0x10cc2bf40898026 0x21bc4794097854e 0x1e2054c7e91142 0x176028803100ba)) (q (w 0xb4060814f0b29 0x128c1d884a50942 0x10cc38f89750d72 0x12c420c87bb1452) (w 0x11fc3cf85570f6e 0x1743df87bd06aa 0xcbc024803100f2 0x3ac2db402d80a2))))) (q (q (q (q (w 0xc403c87b507d2 0x1a4028832f0092 0xf641ac405d805a 0x6b2034c2fd054e) (w 0x1a43d285b711ce 0x1edc3de84190f76 0xd34197855707d2 0xcbc024803100f2)) (q (w 0xb6016805d00a2 0x1462c280dd0b0d 0xb6018802d0f61 0xc642985570ff9) (w 0xc202ec527078d 0xd9c2c54031805a 0x76c63240698a16 0x215c13e8c308183))) (q (q (w 0x39e0478c5081cb 0x4de2aa80eb90aa 0x1ff43d4808d0e7a 0x2fbc57b8b9e829f) (w 0x1ff4428855510aa 0x18cc0c341639092 0x276c5328c5082d7 0x6fe3d4884b17aa)) (q (w 0x25bc2bc82db08dd 0x6fc315862d0dfa 0x58c269855510aa 0x212c08387fd0866) (w 0xc43d4814f102e 0x1ff442880e5005a 0x39601680311092 0x2f542aa80eb13b5)))) (q (q (q (w 0x1ff41d886b50c66 0x1ea40a78817020e 0x39442c847f0062 0x3ae016884d1096) (w 0x212c5ea80e713b5 0x1a2073c8170f52 0x11bc238842d0792 0x39c316894b12de)) (q (w 0x215c26b855510aa 0x39442c847f01d6 0x21344258107029e 0xb43d488170ffa) (w 0x6443c340698062 0x39e259878681cb 0x30c4075c31d1b5d 0xb442487fd10a2))) (q (q (w 0x26d20a7c03100d2 0x16943e7416390a2 0x36f42be816313d2 0xc6462841638ffa) (w 0x4dc3fe416382c6 0x216c2588bc713b6 0x211c3e6885702c6 0xc4425847f09d6)) (q (w 0x21340a7885900d2 0x2b4442a4137805a 0x4dc26b8c510aaa 0xb43fe80690062) (w 0xc61b6813c805b 0xb5a034c2d70695 0xc7c5c98bad09ca 0x4de1b581b10726))))))) (q (q (q (q (q (q (w 0x4f6297800d03f9 0x8840a7c2150a09 0x1cba0b1c31f072e 0x112a0dfc1910336) (w 0x44c6b141c18226 0x77e3eb839683a7 0x77e0ef82931b09 0x5160ec80170289)) (q (w 0x24428d81210451 0x6d45b9412183e2 0x6fc0d2873083c3 0x6fe27382d6834b) (w 0xe54677836b0195 0x79e0da82970d3a 0x7ce1b581b10729 0xc2c786a7086d))) (q (q (w 0x110c3418b511322 0x42c0e3400389a2 0x7fe17682eb0f86 0x14fc0fe89d30da9) (w 0xb5c009800d002e 0x155c686869909ce 0x6440a041fd80f2 0x4f6686813c8283)) (q (w 0xe4c1c881b50539 0x8260c88690840f 0x7f4016836d1ad5 0xdb437a82068423) (w 0x81e0fe802d0422 0x8460da80071479 0x1e452f89790719 0x8be0d28207005a)))) (q (q (q (w 0x1d243a581d3026d 0xb5a09bcd0d0d3e 0xd1462a85bb1a12 0x30d431982a10e32) (w 0x4dc0cd808d17aa 0x34343ed8cf508fe 0x7cc66e8ccf05e6 0x1e41b5869f1396)) (q (w 0x4dc09a80ca826f 0x79c10380790aae 0x129a09ac02d03fa 0x26143648b2f0006) (w 0x109c31588c71372 0x4fc0468b450846 0x2174440888b0e86 0x8bc3c687af111a))) (q (q (w 0x4dc4f781a5026a 0x1e42ad81e70aae 0xe10381fd005a 0x4d619189e70195) (w 0x82209bc69f0279 0x221c09b8797026a 0x155446288a30f72 0x7f401680790006)) (q (w 0x4d62aa88948007 0x1dea001c0031b09 0x23409d41378966 0xd5c4f086ab1216) (w 0x1a340d28d7307d2 0x155c2aa8c2b063e 0xa4c5f4413d80f2 0x1a340d2869103a7))))) (q (q (q (q (w 0x1e42aa8c2b063e 0x4f60168003027a 0x4f40158ca9110d 0xc18f80790aaa) (w 0x74c09a413d805a 0xb40018079027a 0x1c6a78884827b 0xe5c1c881b106ee)) (q (w 0xd020f3c31f0526 0x4ec46389e10d92 0x12c40cd808d17aa 0x209c3dc88870e9a) (w 0x15542ab81e7117a 0xb40018c2b00f2 0x1c1bb413b827a 0x79e1cb83910362))) (q (q (w 0x7ce0f382930269 0xc7c09e813b10fe 0xe01680790006 0xc5434683c30289) (w 0x74c09dc02d0006 0x278445d413d805a 0x3b43a0847508fe 0x23143dc87970122)) (q (w 0x4ec61581a50aaa 0xb400183150d1a 0x4f451e8079027a 0x246016813b1856) (w 0xa4c0ef81211b59 0xc09d8135062a 0x2460488805005a 0x1a62090ca5f0f5d)))) (q (q (q (w 0x272c0a28d0d09ce 0xd6c25e413b862a 0x22343a188350652 0x1ac075413d8f1a) (w 0x1e52075c74b00d7 0x22745a8406b80d6 0x173428b89c10b1a 0xe742178475174e)) (q (w 0x1b2425384a509a2 0x18ac46389b9130a 0x1ac09f8b45084e 0x4f42ab80eb011a) (w 0x279c0f081a50ab6 0xc544f380cb062a 0xa8403f406b8276 0x1cec3a58df909ae))) (q (q (w 0x1cfc3a387330d42 0x1fca03fc72f0ea6 0x1e743c2879b08fe 0x210c1ad859e81d7) (w 0x10cc23f88bf1186 0x26e436484a509a2 0x2d1431588c70cce 0x1fc04680eb027e)) (q (w 0x33f45a8407f8aae 0x123428c898501d7 0x1fcc150862b0912 0x222c6fc835b0652) (w 0x21744408743106a 0x1fc3c6888d0fb2 0xd4167407f834a 0x32c0038025115e)))))) (q (q (q (q (q (w 0x27a40f081a513de 0xd3453c4007862a 0x110c07582b30256 0x261436484a509a2) (w 0x18ac46384271372 0x22343c6813f0306 0x234445888110ba 0x27a40038743006b)) (q (w 0x7840d2806b00fe 0x27bc62683150ab6 0x24401680030276 0x37e41ad89c4800f) (w 0x22844378797107e 0x512035c8bd0fd2 0xc18a85551146 0x228a003c007005a))) (q (q (w 0x66c3f940eb8aaa 0x160c57588c48257 0x15543a6413b8b96 0x12c41f18844827b) (w 0x231c33386c90682 0x66c04681850c56 0x4ec4788a3d027a 0xbac66580ed0542)) (q (w 0xa4c110821505de 0x272c5508397069a 0x4ee61583150362 0xbbc1a681250725) (w 0x88410a8811196e 0x1cc4090877b03ce 0x69418a87af0f7e 0x2e2c4ae413d9856)))) (q (q (q (w 0x172c177880b024a 0xc541108215196e 0xddc6b8821083a7 0xc540e98b91072e) (w 0x942aa807e83a7 0xc540f3821505d6 0x4f461581a513de 0x27a401a402583a6)) (q (w 0x943a1842900fe 0x27bc0d2813d03a6 0xc540038c2b0276 0x1e048802d0006) (w 0x3b415086f9030d 0x1d1417782eb011a 0x5346c28c2b042a 0x2a841cb8837069a))) (q (q (w 0x9618a81b11396 0x1c3458582a10c19 0xd6c33389b9130a 0x1d140c68328806b) (w 0x18ac2aa889503c2 0x32c41b4035806a 0x27bc4488315006a 0x226c012878f13ba)) (q (w 0x1e400380030f62 0xc540f9802d0122 0x1e4003800310fe 0x1d8a001c02d0122) (w 0x1d5a003c19d032e 0x1dc2012c19d0356 0x33045b5402d971e 0x4dc1f487b70f5e))))) (q (q (q (q (w 0xd62ab879f0f56 0x212016c02d0ee5 0x874665407f8636 0x314419981f116da) (w 0x21546d385e906de 0x155c2aa857d10a6 0x3dc24087410f0e 0x212c4288849000e)) (q (w 0x92c00187a90ec6 0x5c68681c0810b 0x4de0cb8bbc8123 0x7c428f8d751995) (w 0x269c4fd82ec8277 0xe4c0db8d29068e 0x6443aa413d8722 0x6843bd4187832e))) (q (q (w 0x2f9a0c3c1870eae 0x6363ca87970a92 0x35143b880f71109 0x5140c6874101da) (w 0x15542ab824b0006 0x28c436c418d8786 0xb5c00b8013001a 0x15540c683131a1a)) (q (w 0x3dc3a0418d8786 0xc3b988870f2e 0x6da0e0c5550496 0x74e1c98391052e) (w 0xc01a8cc10319 0x12040e0418d8496 0x6346b98357005a 0x155c1258003006a)))) (q (q (q (w 0x92c00181870aaa 0x142406a8d06805b 0x88446282ef05d6 0x51201ac293042a) (w 0xe440c6c035132a 0x77e125800306e2 0x1554044c8a30111 0x33d42a488d283c3)) (q (w 0x7840018cc106e2 0x92c0ef82f30626 0x6345c841df805a 0x77c1b8824b062e) (w 0x636016824b0006 0xc4c09b8ccf0f71 0x6340c48393072a 0x2142aa802d06e2))) (q (q (w 0x12a016c24b0006 0x1634525404b8e92 0x6361948742810b 0x12c444641df8242) (w 0x77c46386c909a2 0x2a1c5de41df906a 0x12c43fb41e1829a 0x231c36481e789a2)) (q (w 0x614046873a83e7 0x7cc0f08c4083fb 0x92c00187db0242 0x1de424888c283c3) (w 0x78666081e083e7 0xc5c103c24b0006 0x84609b8c4c8413 0x82612580030412)))))))) (q (q (q (q (q (q (q (w 0x5341948a870e59 0x91e0468184845f 0x7f61178d8d03f9 0x171c54986e309a9) (w 0x109c07b863b1a6e 0x1de443d88ad1186 0x100c25684b1125a 0x187c4b786c909a2)) (q (w 0x7f431688c711b2 0x92c00181df0242 0x48612580031982 0x63641a818d0f5d) (w 0x4840efc9e70289 0x8241c981890366 0x70403588cc845f 0x293c12580030aaa))) (q (q (w 0x62411781d3189a 0x92c00182090726 0x24b421484c680d7 0xd41c841d389a2) (w 0xc03580358626 0x77c660406b8496 0x8263fb84b109a2 0x8be3bc84811119)) (q (w 0x82612580030411 0x79a126c2970111 0xc10483171982 0x3dc12341e78496) (w 0x5146678bbd0e92 0x92c001829d0fb6 0x1e4c55a88828413 0x6cc09e87b50ede)))) (q (q (q (w 0xc1c983910412 0x29a209ec6330496 0x33d43ed8d051a16 0xc5c1798bbd1a1a) (w 0x1b4c36688d9027a 0x1ac125800303ce 0xd61258003006a 0x6241c983130421)) (q (w 0xd61258003006a 0x92c00181df03c1 0x12446a588a680d7 0x1e4c6068ab10976) (w 0x1fdc5de8d0d09d2 0xc035836b028a 0x1ae01a834d0496 0x341403089ef0bfd))) (q (q (w 0x1fdc5de8d0d19ea 0xbcc18b820706d6 0xd34125800300d6 0x92c0018211006a) (w 0xa440d98c8280d7 0x74e6b881d2827b 0x78614881b3072d 0x8ba0c6c1fd0319)) (q (w 0x231c36481d30efe 0x1cc46b88a3883a7 0x92c00181d3031a 0xd341b581e10242) (w 0x4860358313006a 0x704189802f19ad 0x1e8c12580031ae2 0xd4035812106ee))))) (q (q (q (q (w 0x43c0048ad4831b 0x89c17782eb01aa 0xe5c0db8b5f0436 0x33040e083130526) (w 0x4841bb87a3031a 0x1ac01a824b0006 0x66c0d48756806b 0x1cc40cb872c8243)) (q (w 0x61c0f081218242 0xc0358313006a 0xc4c4a440358496 0xb401a8c5080d7) (w 0x5dc23380e8831b 0x135c568417182e2 0x1554429885502ef 0x120407b82b70aae))) (q (q (w 0x1c0c6876310b6 0xc01680350f52 0xb401a884b0496 0xd60d98b54805b) (w 0x126a0c6c37117ad 0x35d44cf8b530a4e 0x74e1bd802c8383 0x1a620f3c08d0a49)) (q (w 0x25c446741fd8a92 0xdc26542078762 0x84636284d88413 0x2112113c1b311c1) (w 0x37e43cd4247829a 0x21dc3f888a91186 0x92c46242559086 0x96e1898d4c84af)))) (q (q (q (w 0x344212fc2390a7d 0x9d600981d9001a 0x44a13bc5a11925 0x326c17682ef042a) (w 0x12a13cc36d132a 0x10a43a4427b8336 0x9fe2ab877084fb 0xa063cd819104a9)) (q (w 0x7c414ac2210a09 0x32dc09282788537 0x49618a836d0726 0x1ee1d283f700f5) (w 0xa763b98481110d 0xade3b084811069 0xae63aa84810f19 0x932093c2d3024d))) (q (q (w 0x89c024424d8522 0xb1e06a8d00844f 0xa9212dcd7304b5 0xc6c05f42a589be) (w 0xb3e0cc855c817f 0x325209dc31b0275 0x13842e342d593ce 0xb960c8874085b7)) (q (w 0x22217ac1a7157d 0x128c42e42f784fa 0x239217cc39b10e6 0x154c44942ff8286) (w 0xc4607b8aa68603 0x2252191c3a70b09 0x74c09a43278aa6 0xcc62aa88b88653)))))) (q (q (q (q (q (w 0x22d2199c59910b9 0xd0645d833f8aa6 0x72a1a7c1e91359 0xc0444a43538562) (w 0x20d423f88368603 0x7dc4eb866a86af 0xd7e04e81b686b3 0x35ea1b0c4ff0ae5)) (q (w 0x11fc446406b80d6 0x62c3c743659136 0x9a4115833886cf 0x95612a889886d3) (w 0xdf641e8553107d 0xdfe45e8553116d 0x1e21c0c5531b25 0xc4c36243838aaa))) (q (q (w 0x1dd40c58798871b 0xede2ab8d92871f 0x36121ddc285069d 0xe04044427d84fa) (w 0x221c23f88948797 0xd5c42143cd9176 0xf66142839687af 0x44c175825d0689)) (q (w 0xf8e0f48cc884bb 0x18b41f4c4ef0f15 0x1c01287a887df 0x214c2a9885487f3) (w 0x1b642a986d487ff 0x101e2588714880b 0x1aba205c4b116e9 0xac40e444118966)))) (q (q (q (w 0x1ea2209c349068e 0xac41a540e581ca 0x15844334415846a 0x108617984198aca) (w 0x3940d3819d0ef5 0x214c0ce87b681cb 0x1f3c0ce86c6834f 0xda630283688857)) (q (w 0xf8a21bcb27119d 0xd5420543e38512 0x11060f482668877 0x155c45944438512) (w 0x11360dd8d86888b 0xcda227cd7700f1 0x19f4336838511f6 0x118e4ff85d688bf))) (q (q (w 0x2f8a093c1270971 0x21c41e344678466 0x645fd446b9146 0x205a244c3a9074e) (w 0x53425240c7818e 0x123646786bb0917 0x1ec2249c3550e29 0x486090876b1b1e)) (q (w 0x1e1c3b1818b0f51 0x12960ca87548317 0x12de0a1835b0b01 0x2ed2204c4090ae5) (w 0x314c42a44b98a46 0x12f6333859e8977 0x29ac64144c38c56 0x63c25244c78642))))) (q (q (q (q (w 0x13b61428c82894b 0x34341ecc31f07b1 0x63c3d844fb8362 0x396072884d0f1e) (w 0x60227fc28f04d5 0x29d4369451992d6 0x6246dc81208a3b 0x15166c483368a4f)) (q (w 0x320a2a3c0a70711 0x67c3bd455d8522 0x62e0c584a50eae 0x722252c13f1781) (w 0x34ac5e1807502a2 0x15a60a881cc8acf 0x15a2241c1ed0905 0x884133415382a6))) (q (q (w 0x9bc1a68c488ad3 0x1ef22bec389070a 0x1e922c0c899033a 0x14aa2c3c81f033a) (w 0x1d46954595843a 0x28ac51440759786 0x9543de459b866e 0x7a463182ee84ab)) (q (w 0xdc136459f941e 0x16ae15882e90396 0x23022dbc0371a7d 0x148c3e045c39ae6) (w 0x35cc2918321101a 0xc8e1d483228b8f 0x49e6bf81270f49 0x34b225bc4b5096d)))) (q (q (q (w 0x25c423945c98082 0x178601c82008bb3 0x9a22f3c3211885 0x362a2f8c2671242) (w 0x1d0a2f9c181119e 0xc242fe45c18b82 0x17ee04e8c6e8bf3 0x43a2ffc21d0fcd)) (q (w 0x282a300c0090022 0x602304c4530176 0x2ee07781190176 0x182077c29100c1) (w 0x18361cb860b863e 0xe5a036c06d00c1 0x155440740ef81de 0x2c4a309c8b90c1f))) (q (q (w 0x30641e340118022 0x147c2828add042e 0x170e2e188be8c2b 0x240a250c4b10941) (w 0x27c0e5462f83ea 0x34c1a54637974a 0xac4176863b8562 0x163c4bb8a688c87)) (q (w 0x163459a464d9a6e 0x195618d82ec8c9f 0x11ca016c02d1099 0x252c4b782e30182) (w 0x19665cf81288183 0x15c2335c4330951 0x12a2337c56d0442 0x3467846718d76))))))) (q (q (q (q (q (q (w 0x79c3b546738026 0x31e05380c68ceb 0x359a346c2a705c5 0x23e2348c9330a46) (w 0xc6c37346958a92 0x15f611a857c8d2f 0x8c234cc4871639 0x19c1fe83f30c92)) (q (w 0xcdc24584a9047e 0x1c0430286bf0676 0x19e0a6857f0e06 0x235c118c195150d) (w 0x65433f8633070a 0xfce1898d12847f 0x9761f9825d0721 0x217c10a82610ce5))) (q (q (w 0x63c3d746499106 0x231c5a287ae831f 0x21c0c783870cee 0x8d41a6864904da) (w 0x92c4c5884b04de 0xa3463f8396831f 0x17045a24649846a 0x1f6a2e0c1310f5e)) (q (w 0x1a6e11a86e91392 0x68c4258ad31a19 0x17040c481310e86 0x2ca098c69b1006) (w 0x310a04cc099009a 0x68443f41a38d1e 0x6863c6831f0ed2 0x21fa151c2a31095)))) (q (q (q (w 0x89c3d7878d0322 0xe5c1b581a0844f 0x89c3ed8291072a 0x1eba0d0c2a30312) (w 0x6843a1887f0336 0x89e2b988868343 0x60a151c31f1395 0x249c65745c191aa)) (q (w 0x1a7606d843c8d1f 0xa560f682951391 0x135c02982350fb6 0x1a866e9869f8056) (w 0x178613485e104cd 0x2222351c57511f9 0x1743ed46a58d42 0x13242e685cf0b4e))) (q (q (w 0x14c441885f046a 0x217c2648b9f0056 0x1da44be82f31106 0x8d4425881d05f6) (w 0x2eb202ec0530056 0x26142a085db069a 0x32bc1fa86cb135e 0x68442f8475173e)) (q (w 0xbec3b4897d1106 0xac11a884b103a 0x21fc6ff84b100a6 0x1744468553110a) (w 0xbec3b4897d0aea 0x176352884b103a 0x1f8c16e8235140d 0x1aae33b857c8d4f))))) (q (q (q (q (w 0x68442f836f0d4e 0x68442f86aa8d67 0xac029884b00ba 0x63c4e48dd28d6f) (w 0x1adc35387db046a 0x14c40e86b30f1a 0x1a9e02e884b0056 0x3382359c1f91749)) (q (w 0x37c3c684b51612 0x22145ce81390d66 0x1ae416e85530542 0x8d42be86770fc6) (w 0x1a9c44681a110be 0x207442586a500ba 0x136202ec02b00a6 0xdb43ed8c371aa6))) (q (q (w 0x60c3d742dd846a 0x1a8416e8bac896b 0x14c2ad805d046a 0x262c133405d8056) (w 0xac029824b046a 0x1e3216ec05d03b6 0xa7a0c7c36f031e 0x136404e841d0906)) (q (w 0x99c48182dd0ab6 0x14c02e81db046a 0x106c29f429f8056 0x240c11a829f0d4b) (w 0x1740ed80530056 0x63c133429f8d42 0x1740ed802b046a 0x8d45d6418f80a6)))) (q (q (q (w 0x1a9e029802b0d43 0x12d60d081390969 0xa840c78cfd0af5 0x222435384b5173a) (w 0x1740ed8903010e 0x19dc4fb88c71116 0x212c14f897d0afa 0x217c0d0805305ba)) (q (w 0x1762698dd50056 0x221434f818f0d4d 0x8d402e8c370aa6 0x14e015855b00a6) (w 0x18d202ec2351461 0x174015418f841e 0x221a107c053110e 0xb76029829f8dd2))) (q (q (w 0x221a25ac4b118ad 0x77616e805303ba 0xac11a828d1849 0xaa2bdc053110e) (w 0x14c4438c25046a 0x2614096887e8c6b 0x14ec33c8541025b 0x18d41378389046a)) (q (w 0x16cc2bd884b12fa 0x83c446802b0342 0x286c2f0457b83ba 0x18d611a8053110e) (w 0x774029802b053e 0xaa14fc57b1116 0x22342c7888b0c6a 0x83c0ee829f0dd2)))))) (q (q (q (q (q (w 0x7764448053110e 0xac0ee869b09b1 0x13620eec053110e 0x83e02988870d0a) (w 0x15b4137850d11b9 0x14cc218429f8ae2 0x13640298887175a 0x18cc09844318056)) (q (w 0x222c67e85d70e52 0x2f9c6ac878d0a82 0x10c41a687db06d6 0x136402988870056) (w 0x118a098c20f111a 0x22340d082fd19fa 0x19fc38983868863 0x21fa231c1a10e52))) (q (q (w 0x222c23185db0962 0x136427585410862 0x10c61a6884b111a 0x189c231c9fd00a9) (w 0xa7a2bdc88b193a 0x10c42bd82fd19fa 0x212c26c88030342 0xa7c2998bac8863)) (q (w 0x212c0d082fd19fa 0x77410781310862 0xac40e8053110e 0x15ee5d6802a853f) (w 0x15ec29989fd1939 0x20740ee81310862 0x83c14f888b00aa 0x156029888709b2)))) (q (q (q (w 0x136402a8627153d 0xa7c4458053110e 0x7741498b9280ab 0x14c443857300aa) (w 0xe2409686788263 0x6844458cfd12fa 0x2b92096c84b111a 0x4c40968d650c2a)) (q (w 0x155c4428af71266 0x15b42b9854104de 0x14c443888310be 0x5f402a81dd1006) (w 0x200c11d8053110e 0x284079405583ba 0x4b622c869c81e7 0x14c443851b0475))) (q (q (w 0xa245c141318fb6 0x4c403c82350fb6 0xae02988870056 0x15444284d71725) (w 0x53a098c2dd0056 0x154442813109ae 0xb7440185570056 0xbcc1b5839080ab)) (q (w 0xac02982268263 0x16d4604402b80aa 0x19840838c290c0e 0x1af437f896f0d82) (w 0x305419c40538866 0x2a9202ac35b1772 0x28320a7c6770e1e 0x83400f8241059a))))) (q (q (q (q (w 0x46c1c480bb0232 0x2a8c23640bb830a 0x7760f4808882fb 0x284481420f8c7e) (w 0x83c15886d903ba 0xe120eec1dd05e2 0x232c1c240bb8176 0x16dc03886d8841f)) (q (w 0x19ca113c1dd04da 0x1b6403888a310e2 0xd2c11381e903ea 0x24ea113c1dd0c76) (w 0x1d3442a87b90332 0x21c04a826f187e 0xba413682670b56 0x228c438834d044e))) (q (q (w 0x2560ee863b01da 0xba413680710b55 0x2541a2834900e3 0x25611a81dd10e2) (w 0x77642182fd105d 0x2132113c14d107d 0xa244e44007800e 0xb764b48606853f)) (q (w 0x182218c3f71bb5 0x196c5f442938526 0x9a410a890288b3 0x434376457b846a) (w 0x16d604e857a8b57 0x107a2ebc0d912ad 0x17645ea45358a6a 0x279c0894615820e)))) (q (q (q (w 0x494087462785ce 0x2312092cd590a3e 0xdc313812504b6 0x189c1dd82b30562) (w 0x96e34a89cc824b 0x7342ab8c7d1001 0x275c0dc43bb874a 0xac40e582e90776)) (q (w 0x34ec17489028373 0x23120e5c2e70372 0x65c3b843bb9ae6 0x1a313c7b71126) (w 0xfe43b587b1032a 0x155c34888b6800f 0x321fcc1cb118a 0xfe42e88d55005e))) (q (q (w 0x6e417389e70396 0x72e0e580790566 0x142c284851f1a19 0x6e401f82e90396) (w 0x30fc6a382648373 0x9961d8884a8397 0x2e7c08743f990ae 0xa7614e88948c6b)) (q (w 0x43a31dc94d0f61 0x72c004863f8006 0x6e400a89e7024a 0x49615882e705d2) (w 0x6e4004899b0c7d 0x1d2a0e5c2b105d2 0xb3e42987b7059e 0xcf400985ef0c7d))))))))) (q (q (q (q (q (q (q (q (w 0x6e44f380090396 0x1e20dcc2b105ce 0x148c6aa41cb8652 0x351416a42e78636) (w 0x44c18d82e705de 0x336a16ac1b90566 0x2312173c9e7063a 0xee45fc803f0a12)) (q (w 0xa6c46242e98b5a 0x29540b38b810a66 0x6dc6278b8705d2 0x8541108d29024a) (w 0xc1c9839104f2 0x44c1f983131492 0x496159836d132a 0x25213cc4290095))) (q (q (w 0x974145828504fa 0x9761c8832900f2 0xa346c281d31325 0x9761c8825d1492) (w 0x27bc4ee8b0310fd 0x1dac3d888971132 0xdac09282b303a6 0x339213ec00300f2)) (q (w 0xcf413e828d0886 0xa6e6868c3684fb 0x72c14d82850881 0x49412e833d04fa) (w 0x9f611a853a84bb 0x361427381d319da 0x97418981131a1a 0xc5c60682d484bb)))) (q (q (q (w 0x496092825d0b66 0x231212ec1e90289 0x36b214dc49b13d6 0x5140f8807903a6) (w 0x97609282eb04ba 0xbda16ac0d30829 0xd2c008828d0516 0xbac16a81c70466)) (q (w 0x75c43487c305da 0x97444881d31012 0xa346774011824a 0x8cc2a988a28467) (w 0x74c6768935113e 0x4427184e51122 0xb5c1c5834484bb 0x33b216ac3131886))) (q (q (w 0xb541898d8503a6 0x46008812504ba 0x514179858d18ad 0x51418a8cc10a4e) (w 0xfcc2f285e90956 0xc4c36e4125932a 0x1b7212ec28503d2 0xa140f4831311f2)) (q (w 0x310c1c5814485ab 0xdc416a83c305d3 0xc8c36e4125824a 0xa140f483130fce) (w 0xba627385df05d2 0xa3414582790111 0xba427383f31886 0x1ef2092c1250022))))) (q (q (q (q (w 0x134436986330e36 0x4941f98cf484f3 0x33d417482d485ef 0x496092801105ee) (w 0x9e217bccc519e9 0x6c43bb888b1982 0x210c25882f70312 0x9e609288c30022)) (q (w 0xf74211842f0d05 0x3b4547848d05ca 0x7fc17680591116 0xa040db82a1062a) (w 0x1e6c25888791152 0x210c09288c304f2 0x1ef43a881890022 0x111c2bb865683ff))) (q (q (w 0x12c417f8b750192 0x954660828186b6 0xb4c0c481ff036a 0x49446182790f36) (w 0x25720ffc0111086 0x9560088cc1062a 0x95461782810a39 0x50c461835b05a6)) (q (w 0x50e00888430f36 0x7fc0a181910f79 0x50e09282790f36 0x34340448d0f0701) (w 0x1e40c48cc500d6 0x1f9c39086dc80d7 0x22614281e90626 0x31340a68a870fb5)))) (q (q (q (w 0x124426886d30c66 0x24d41c041ff977a 0x51427282331146 0x343425881ff062a) (w 0x1ac0448c410fee 0x4403c81250286 0x2260fb8a6c80d7 0x496431825d1b09)) (q (w 0x50e21984b10919 0x1ac0efc31703bd 0x7fe0928cc50496 0x1ae092824b00d5) (w 0xbbc00c81b1021d 0x974174837715f6 0xfcc14281e905aa 0x7fc035831703be))) (q (q (w 0x25542a2406b8022 0x21fc3c787b10622 0x72a092c8370ed6 0x5dc1c641cb80d6) (w 0x1e40e58d851b5a 0x1e40e9801100d6 0x232c3de401180d6 0xbcc6ae80ed070a)) (q (w 0xb5a035cb8b0996 0x160c1784177842e 0x74e07d84708397 0x6e417741df8902) (w 0x10401f84ca8373 0xe601c82088083 0x29c40bb8d0d1341 0x2a2a0ffc2170566)))))) (q (q (q (q (q (w 0xb1c0e481cd074e 0x29a43b142099a56 0x236433b838510b2 0xbc2119c62d118e) (w 0x7fe15982ed03fe 0x1d4c397848116d1 0x9563a2873d0e5a 0x329a12ec64f0d31)) (q (w 0xa246a742798a46 0x6e60dc82ea8503 0x2162163c1ef0636 0x212c18d823304ba) (w 0x19dc1c28c510ec6 0x60431688c712de 0x5ac35a423385e6 0x9762d0858482d7))) (q (q (w 0x196203ac0750411 0x764339420983ae 0x63e26e818e85ab 0x11ba038c34300e1) (w 0x4b42c442e9963e 0x4b61b6834714aa 0x1ec217bca3b0f49 0x24a084c7a90212)) (q (w 0x24e1608241040a 0x1ee2102c26f1bd1 0x154c44f42c19aae 0x9cc16586388623) (w 0xc4e0dd8ae684e7 0x72e32582170395 0xc560c383670ed5 0xc5e1aa84c31235)))) (q (q (q (w 0x230c3bc8a111059 0xdac53743299136 0x53454b8918867b 0xe0610a8ae086cf) (w 0x216215fc2bf0e69 0xbdc3de438b8b02 0x7760ee8814871b 0x209c42a82fd1175)) (q (w 0x3a40dd817a8727 0x5ee23085b081d3 0x7a41a7821d1715 0x1e141b18844869f) (w 0x53c45e436393a2 0xa2408943b98ef2 0xf7631b826c8787 0xf72130c26109f9))) (q (q (w 0x7dc0858bf9046e 0x14fa1f9cbfd1a86 0x11ca20ac539037e 0x216a220c2e312d2) (w 0x111e25584b1146e 0x11ce41281070f6d 0x12602480110055 0x130e0c483d913b5)) (q (w 0x17ca07ec54b01f9 0x17d227ec46f12e2 0x82c2ed82cb048a 0x1ef228ec387070a) (w 0x582293c757061a 0x18642fe80e10486 0x1b9a070c3b30c8e 0x130c09041618512))))) (q (q (q (q (w 0x130e1438c4c8487 0x130e261818918f1 0x1ec4003836b030d 0x270c0fc8d568a8b) (w 0xa3c0a886c70f72 0x1eb468d863d170e 0x36e40c541f98a8a 0x62e0c4854503f2)) (q (w 0x62a0fcc3d91899 0x10e20c5cc4d0986 0xcac1cb44c38866 0xd242eb83448657) (w 0x160621987228a8b 0x362a2d6c63d00f1 0x2c1c0c045b1829a 0x17ce2d08a7a8baf))) (q (q (w 0x199c5238a351811 0x72c17746378dfa 0x7c40dc41cb83e2 0x2d145ea87828c73) (w 0x1ef424387568c7f 0xf3c34486168caf 0x1124161804701c6 0x32430f81190236)) (q (w 0x121c0c28b1b0c5a 0x8c30f811a808f 0x18c40c280470c5a 0x8e181848701ea) (w 0x26ca023c31d1b79 0x8d408040c99836 0x11ba161c57d0203 0xf3e4ba87e31732)))) (q (q (q (w 0x112640f82830f61 0x18c232cc5e10005 0xf84304465b810e 0x1a0e48f8b9c8cf3) (w 0x4b408985951945 0xc7458646858b42 0x10cc029848a8d13 0x2c5c65883c68d2b)) (q (w 0x6e415e82ea8d37 0x1a7e00880068d3b 0xb2254c14d0951 0x317c1ff46a78022) (w 0xb5c1108289057a 0x2e94050826b10a2 0xaf600887cf03ea 0x1ade008885105ad))) (q (q (w 0x8741448d4307fd 0x28413582bd0d6e 0x443e781f5174a 0x1ade3538078857b) (w 0x28431742bd857a 0xaf43e786b70c5f 0x88c19642bd8022 0x4402182ef009a)) (q (w 0x13623f846c8087 0x1ee235bc01113b5 0x44a35dc74d011a 0x139417782f1044a) (w 0x146c14c857085e3 0x14943dc42998022 0x1aec3b988871172 0x330403c82990aaa))))))) (q (q (q (q (q (q (w 0x19d43d842998006 0x19d63a2889710fe 0xdc20f85310531 0x18a431786b705e2) (w 0x164c0fd83d518ba 0xa646ae81b88533 0x3214cc1fb0b26 0x1aee17382f1858e)) (q (w 0x8cc3d7863b0211 0x441a6836f00d6 0x15bc03b406b85e6 0x1ac0aa41098a66) (w 0x4245388d2b0272 0xcb40f788f501da 0x2c159844b0012 0x4400186bb13fa))) (q (q (w 0xaf435b862f1a5e 0x1dc2035c0090016 0x221445987b703ce 0x42666085570e96) (w 0x14a42b8853107a5 0x8944fe844b0a5a 0xe469782b300d6 0xc14c86bb0212)) (q (w 0x4435b862f00f2 0x894196406b8016 0x5a452d80b08213 0x34ac2b6815502ca) (w 0x107c29b853114e2 0x26c00580090022 0x112c08480411a5e 0x4469782b30006)))) (q (q (q (w 0x1ef2020c06b0016 0x222c45f87771a32 0x10cc34c80ae8213 0x2bc4ba814e815f) (w 0x1a7c660823b088a 0x2400582bd04fe 0x10403c88c51b02 0x8fc35a40418006)) (q (w 0x29841868d370542 0x22ec3b988870f72 0x23c00640af9172 0x330462e8555015e) (w 0x10c27284d301da 0xf5431481bd0b26 0xaf403c804103f6 0x1ac04d80090016))) (q (q (w 0x10e0fa89c28083 0xbc4020c06b0082 0x138c2c983b68137 0x10416380790136) (w 0x32020c06b0086 0x26a4092404385ce 0xa72035c9ef06c6 0xd8c03581250852)) (q (w 0x107a04dc04904aa 0x1cc04d817100de 0x35d40dd82a106ea 0x17fc12782eb0b92) (w 0x10c110821d0512 0x10400582bd0022 0x7d4135826f0012 0x7d4344869f0142))))) (q (q (q (q (w 0x89c11887728087 0x145c314409b8f72 0xf540fd8c5c815f 0x53e0218382824b) (w 0x26c21980f71501 0xa7445c87b90ee6 0x2c15e891d029e 0x10402481250012)) (q (w 0x379c5d4409b815e 0x4960058cc2815f 0x1de43df8247150d 0x5560f78d6e829f) (w 0x1aa0b8c00b0d39 0x9bc1ba84c501d2 0x8a46ba85a3081a 0x3294337806f08ea))) (q (q (w 0x35bc53284b90a46 0x554177803302e2 0x172469d82a1083e 0xaf402080110f86) (w 0x247434f80090016 0x1ae49787b68067 0xcc6b6831b0019 0xcc02188c48067)) (q (w 0x35c0ff40338136 0xacc545844b01b6 0x2404f84668087 0x26e11a86b280df) (w 0x3a628282250a5d 0x30da092c10d0249 0x251c5d44155846a 0x9d46868c1682e3)))) (q (q (q (w 0x8a62918bae837b 0x28ca118c4810931 0x12440914233987a 0x8ee1b78d2a8247) (w 0x45c3188131036d 0xc3ba41318312 0x183c45c82930262 0x23415080111052)) (q (w 0x4c640787bb0e9e 0xbcc30586310ee9 0x155445c8293072e 0x91e04680111052) (w 0x4c4123819b112d 0x1eec150880f0e9e 0x6d4305806c8263 0xe3c32d80b280db))) (q (q (w 0xc84111833d0eea 0x20a417980610522 0x1292059c0ef0022 0x3d416f865f0c06) (w 0x93454f88b281df 0x203c2aa85571172 0x1e640778303117e 0x1b43ba80b30366)) (q (w 0x20a406a80cf0262 0xaec3dd82a10022 0xdac01a406d8022 0xc0c0918896806b) (w 0x152428b88c1117e 0xd41c785571166 0xa5c2b8850d0f76 0x1dd4008882916be)))))) (q (q (q (q (q (w 0xc30981b70167 0x331c44440ef901e 0x340c4608caf0263 0x231c3648aef02ce) (w 0x1eec44b808d1252 0x44414818901de 0x184c059874f0eea 0x1b6407806d0006)) (q (w 0x184c1b582930729 0x4c4172406d80da 0x1dd4008882901ea 0x1b43cc87bb112e) (w 0x146c030406d8006 0x22e42ab8b5f1166 0x170a059c80f0aaa 0x1bdc09581410046))) (q (q (w 0xc3ba8889198e 0x155c0a680111052 0x66c04685551172 0x210444b80b30e9e) (w 0x1b640787bb00da 0x46c08e80b901c5 0x2a6c0c783e50b2e 0xc3409185bb0c32)) (q (w 0x230445f82cb04e6 0x9bc1388be9153e 0x156c40788a50fda 0x1b4c311867f09d6) (w 0x1b3446c86cb130a 0x1b442b81ab09a2 0x16342ea88c08167 0x1b3c6eb89330a82)))) (q (q (q (w 0xbcc18688bf0a2e 0x19fc4c280b30712 0x6ac26886d30d96 0x2302059c06d10ae) (w 0x229c05984b10146 0x203c198880f088a 0x31bc051c7750262 0x1fac499880a8167)) (q (w 0xc3445f85171bae 0x22cc036885705e6 0x118a077c80f0aae 0x48e54f85171266) (w 0x16fc2288b1909a9 0x134409188bf0b76 0x19ec33e88d9128a 0x109c09880ef13e6))) (q (q (w 0x6ac45288730846 0x1d3c03688570eea 0x22cc05988b90146 0x1672077c80f0aae) (w 0x186c38480e305ea 0x2e42dd86470d16 0x46c08e88bf08a6 0x109c098812309a2)) (q (w 0x73c45288730846 0x19ec30f88d9008a 0x22cc4f9867d128a 0xc240d5874f0aae) (w 0x28c05988b901de 0x1b442b880f0eea 0x1062022c003112e 0xdc481406d8922))))) (q (q (q (q (w 0xc0c17040a3807a 0x2e611a80448167 0x1fea077cabb1111 0x47619c86650e3e) (w 0x174a091c48703a5 0x1dd444b8a110922 0x20a42f3860b117e 0xd5442b80111362)) (q (w 0x23643648339069a 0x18ac31688c70cce 0x30e2095c045114e 0x225c022828d149a) (w 0x123c3a7413186f6 0xd6c3cc80450852 0x12c444b811d069a 0x3bc3dd411d912e))) (q (q (w 0x4c400888290256 0x22e2077c11d1172 0x914152411d8aca 0x12c416585db07f6) (w 0x156c1c2820b1556 0x1afc33b871f023a 0xd5419c866d0cca 0x225c07788571256)) (q (w 0xa2403040ef8fda 0x2fa4095c045023b 0xbb2077c0ef1182 0x30e43064131863a) (w 0x6740cd877510ae 0x59e0228189032e 0x63e02288a71885 0x272420d84d918f9)))) (q (q (q (w 0x1140c780b904d2 0x142205cc14d1082 0x15ec10a8221083a 0x1140a6884100c2) (w 0x47445c418f8172 0x63c08ec8b30aa6 0x11205cc0450172 0x1a94134411d823a)) (q (w 0x8d40778840831f 0x59c08e818f0456 0x13642a988b9112e 0x47605c80451166) (w 0x11408e81ed00c1 0x6ac2fd826a8357 0x8d442080ef1172 0x59c05c80450456))) (q (q (w 0x98463840b9912e 0x9a4133818f013a 0x225c08e80450172 0x182077c12b0173) (w 0x225c6378045050e 0x1eec05c80ef1172 0x1860d883d8808b 0x191205cc36d1a35)) (q (w 0x15ac2f840ef8442 0x4ae6ad8d42823b 0x7dc42482b107b9 0x1f3a0b3c011046a) (w 0x4ac06985b7145a 0x8d40b3897f173a 0x5340b5412b8022 0x318c628416787f2)))))))) (q (q (q (q (q (q (q (w 0x21320b5cd430022 0x44425818f8902 0x6ac4df81668357 0x35c076812b105e) (w 0x1f3c08587630f52 0x444bf816b046e 0x87416b4167810e 0x21440b5816704d6)) (q (w 0x59e6a1801103ee 0x59c004800b0579 0x192c2698a608013 0x7dc0088ccb065a) (w 0x11400482a10256 0x4442580f7022e 0x59e00887a90b66 0x7dc665831b18a1))) (q (q (w 0x440b388590256 0x59e008884b031e 0x134c3d4843300cd 0x332c1e1831d01d2) (w 0xa8441781f710a2 0x1ff409580450012 0x59c3b1884b0022 0xb5a004c0110ffa)) (q (w 0x241ac82670632 0x7dc42881670ec6 0x3142004c0110ffa 0x4ae0088359044a) (w 0x317c095822118a1 0x1ff400481f70022 0x15541ff80098022 0x154c3b9412b8ab6)))) (q (q (q (w 0x5ae2aa875c82cf 0x63e1aa8b2d1751 0x26420d5cc5d0089 0x1daa0d9c4ad095e) (w 0x5ac3b941cf804a 0x74e5aa8db902d7 0x112122c13d1779 0x26540bb4247897a)) (q (w 0x23642de417786da 0x2b2c28c862d09e6 0x21b42c687ad02fe 0x9ac285812d010e) (w 0x62417981770686 0x32cc43c83a3072a 0xe9c12e800f002a 0x1d9c07d80190752))) (q (q (w 0xdb41c885d1131a 0x4405c881b0056 0x318c089412d8272 0x18c44db417f868a) (w 0x9ac4d280870542 0x1d9c0bf8177025a 0xbcc4ca85d1131a 0xdb41ca81890722)) (q (w 0x2e4008881b0032 0x2e414280308173 0x2e400886a08173 0x158c34240b986da) (w 0x4b66b9836d132a 0x126c1f380ef1189 0x119405c8d730b9e 0xc46518221043a))))) (q (q (q (q (w 0x87411085ca82ef 0x5de0bb80311946 0x2e429985050775 0x4b40088bad15c6) (w 0x328c10a822106da 0x2312096c1770062 0x2e45e541778172 0x44537417f8022)) (q (w 0x956096836d049b 0x2e5a12ec27f00f1 0x89401842618172 0xdb414b8b5f0722) (w 0x9a4130874a84d3 0x8c068417782ee 0x155c3db88b5011a 0x5dc05281b702b2))) (q (q (w 0x330412a80790312 0x2e4008802b025a 0x5fc05c807904fe 0x209c2558d028047) (w 0x231c364842909a2 0x6a43d28a7d030a 0xac5a680b90e72 0x29609680110ebe)) (q (w 0x2941348b33104d 0x4440f80110172 0xc2052c011024e 0x2aec65e40d19aa2) (w 0xb7c15083470272 0x11c435a86330cc2 0x313c29985070792 0x85c1128c5f175a)))) (q (q (q (w 0xdb4148839105e6 0x49c018801100f2 0x4b405c802b1982 0x62405280230022) (w 0x2342608d7882ef 0x5fe26185250b1a 0x5fe0bf81e70ea1 0x1cb41d8808d1589)) (q (w 0x34606880228353 0x79e3b580fb19f1 0x346068817717e5 0x326c10a822118bd) (w 0xc601884d7009e 0x1140d4855502fd 0x624011802b0062 0x446bf812d1982))) (q (q (w 0x34405c80a500f2 0x4b4126402382ee 0x2e4001836d0046 0xc627481128047) (w 0x1232027c58b0089 0x18da052c6370956 0x24dc02240b98956 0x4b62b1852a81a3)) (q (w 0x33d20bbc1bf0ae1 0x2df450b417f9aa6 0x154c45d828d10b2 0x9bc0c188c70cee) (w 0x6a61368267010e 0x6463cd81911131 0x167a126c41b135d 0x4cc66042559156)))))) (q (q (q (q (q (w 0x504631821908ea 0x6a412a882b0402 0x222c44c800b09d6 0xb2410580e08017) (w 0x129c1c383850802 0x19dc42c815f02ba 0x231c0bf86251372 0x120423e84770c56)) (q (w 0x25fc41581411576 0x22a443b800b116a 0x34c05b81390fe2 0x1ef40c880cd01b2) (w 0x12cc50b834d1116 0x2e0a8879b1132 0x2de04381850f79 0x9bc0438a511275))) (q (q (w 0x99c63d88590332 0x28437888ab0016 0x2743a887bd0bde 0xa241a040d3948a) (w 0x41c44540d984ce 0x3645fe882b01c3 0x1ef463180d301da 0x64c097877681a7)) (q (w 0x197c30180b70312 0x2fe406780e105c6 0x318c43c834b0542 0x76c04e87510f7a) (w 0x284378800b0432 0x7a441585ef148a 0x3142005ccf501a6 0x120442c876312be)))) (q (q (q (w 0x1e1a05bc84b08fe 0x4a462840cf8282 0x1d8c23a80b707fe 0x33c23f848110b2) (w 0x2de426884b102e 0x512067c41b0a79 0x21643b1831d0252 0x214423a847f0902)) (q (w 0x21c33940d39096 0x1d8c3198c1b168a 0x134407680f70da6 0x215407380d305ca) (w 0x2dc016812b00f2 0x212c42888490f0e 0x2de3d480e5109a 0x1d8a069c27900f1))) (q (q (w 0x65c62640d9839e 0x61c090813d048a 0x39e13d8c4c81c3 0xa095c28b1745) (w 0xa1c16a412f813a 0x1a643278a6882bb 0xacc11f86b50e32 0xc640b0415f808a)) (q (w 0x5fe2c2804482c3 0x1120c8c5890089 0x15d42d7419389ae 0x80648f80448353) (w 0x112105c5830089 0x15d421f423f8b42 0x9561598044848b 0x112130c5a30089))))) (q (q (q (q (w 0x15d426c4269856a 0x9ce265804484e3 0x11213fc8e30089 0x2d4c02242938faa) (w 0xa962ba8b948533 0x112159cc330089 0x315402242b59a0a 0xb1e69780448577)) (q (w 0x112164cd2b0089 0x15d46ac42cb8e42 0xbc66dd804485cf 0x112196cd750089) (w 0x158c02243318896 0xcf661680448673 0x1121a0c8db0089 0x15d45d6407780ee))) (q (q (w 0x14602880448687 0xbe208fc11f0089 0x70402242f98aea 0x9de13b80448383) (w 0x1f9a108c5750421 0x159c02243478aea 0xd6624480448697 0x171a1adc5950089)) (q (w 0x29c402243638aea 0xdd62ba85fe86db 0x112048c0910089 0xc8c022438f9842) (w 0xe562ba8d548647 0x1120ffc1ff0089 0xe4022407580ea 0xede4d180448073)))) (q (q (q (w 0x1120e5c1cb0089 0xd3c02243bb8be6 0xc5e18b8044869f 0x11211dc23b0089) (w 0x15d433a43c38d36 0x4262ba810887a7 0x112092c5750249 0x10c02243e78d06)) (q (w 0x79e2ba81e68087 0xe1a022c12d0089 0x1394282412d847a 0xf1a089c1131a1a) (w 0x10541fa846b0622 0x7ce0f9889a847b 0x134413783690da5 0x260c25143119352))) (q (q (w 0xda6259847f1662 0xfe654384331591 0x1e921fdc0231059 0x10063af881f032e) (w 0x161c40b83d90bd5 0x1004206c1890006 0x108e2a988268803 0x64c4124427904a)) (q (w 0x15542a987f902aa 0x64c0aa443f904e 0xd5c0a087a6888b 0xb4c0158785106e) (w 0x10cc23f82fe86af 0x5421588628897 0x4bc27f4015801e 0x66c00d442b8006))))))) (q (q (q (w 0x61c3d8401b8fbe 0x2c403e81c6830f 0x1f614784ff0132 0x181a04cc58f0871) (w 0x71e40f883701f6 0x10e66078a05012d 0x22228cb2b1811 0x12ac174402d805a)) (q (w 0x19840e344538d5e 0x118e14481bc838f 0x346a233c9431131 0x1c7c0c7446b8202) (w 0x15b411e418f8cfe 0x13941e283bf09c6 0x8f60eb886909ce 0x154c03c8935113d))) (q (q (w 0x304427284e30aaa 0x3aa1dfc4e709ca 0x1f1a075c0791ada 0x3761df83b701ba) (w 0xede17e847f0831 0x10cc22081070f69 0x24d441182a70fb6 0x140c0ed83c901d6)) (w 0x20ec27284e30a0a 0x37606e823d03ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1425561),(3,12886147105),(4,127005874454574),(5,1116995523670524024),(6,15302197383),(8,1581239),(9,15302197387),(10,107215269806113),(11,15302197395),(13,5387097863744825597983),(14,1121530462466408600),(17,16980123835),(18,83569393803297),(21,1491030),(22,127006479409216),(23,136904835449001),(24,16443138216),(25,16711606407),(26,1085473625619013777),(28,842273745229897842),(29,14564114486),(32,12550856839),(33,124257364795506),(34,9335174029557993185394),(35,1121523313090437255),(36,1523798),(37,11275468816),(38,12618117935304398225478),(39,124258908258418),(40,1099002566376079474),(41,104878779481596708480540703),(42,940929337986776363627123548186),(45,37783175050991663111733270),(46,1139543212044017839),(48,869290946692620441),(51,34760233245086644238139423),(52,1026923531324424346),(53,69517846773262505013010464),(54,36574175444388092634726425),(55,1035930730847658123),(56,58639802157850232190361751),(57,12483518599),(58,6936818045460558168178),(59,131956630470770),(60,1425454),(61,914331891708084358),(62,4888541088111703573110825805815950),(63,1121530463137489065),(66,1666466560019718194),(68,1040432130981740683),(69,127558785302702),(71,132506654679185),(72,15302197362),(73,2515266397298923009770605854867484),(74,1080966727188471920),(75,13651108582384124518455),(76,37783396492984790827851801),(77,127006143799431),(81,102816082485383),(82,567633027192184585793323448632406668689430),(83,1116992773347090489),(84,594245071879327059109264850984),(87,37781330205429910439452694),(89,11437526291493953937430),(91,12886179904),(92,1032518461565267794112427778074),(93,239478555724302879372056982676053456799775627191435274),(95,9335174016363987919017),(96,1042415336882693115867868577814),(97,7650795550),(98,15839559848),(99,1116998272919207993),(100,1026921332099719318),(101,125356876300444),(103,15839084687),(104,1139547609016713330),(105,136905372278830),(108,105563317084184),(110,1876154),(111,842259452384034902),(112,1121502420288675873),(114,12886179873),(115,92368641204257),(116,9150666051479267647654),(119,127006882013353),(121,96768768680071),(126,136905372573865),(128,13087760559),(129,837769589873172507),(132,12618689922695858905176),(136,12215058583),(137,127005606871206),(142,72846525437937515333279914),(143,1139544858761191538),(144,10201727009),(145,12618117929805699014681),(146,6863013050369298194547),(147,12215058455),(148,1121528812863299737),(149,9187347839653445312657),(150,11806208974138261200928),(151,10268844175),(152,1121496924475826326),(154,16106913839),(155,756688306791784479),(157,9335174024610325127337),(158,1121502421430018193),(160,3579064714899308666909),(161,309519770017719185218528862230),(162,125356675096744),(164,11806479223652350337056),(167,86447494099212237502341152),(169,1022419930287661190),(170,1135039062660833455),(171,824242854582894622),(173,139102986330280),(174,1026918033564770446),(175,3793263718511453111298992850067481),(176,8892204442472773132441),(177,8523413681683813367961),(179,131951596724248),(181,131953073520664),(184,13023964301730452537376),(186,1135033556780458077),(187,132502963708072),(188,113643491624268673533354039),(189,138555110105305),(190,56826525278669262588713089981120331782),(191,134155586912370),(195,85772107784222),(197,842269347316768798),(198,1139516820946133137),(199,8783303496237146274366720655712288),(200,134154512908402),(201,15504007282),(208,704545),(209,8412584589108406648985),(210,85771571437601),(211,1035933474257379361),(212,138554908508275),(213,127006881923186),(214,9664208929),(215,15571148995),(217,14315123814493904764994),(220,1121499123901980838),(222,1121528813870416040),(223,15906201768),(224,76473745587088684855001202),(226,23757373539),(227,1072112295786884207889086873625),(228,873792345753075846),(229,9039945028248259444850),(230,124804368777350),(231,83567246057496),(232,1764730584649793254458840997609486),(233,7121289977152964534296),(234,873791246241448070),(236,1597608),(238,9150449853955188408377),(239,12618009843414642122777),(240,869295894494945425),(241,14351810109017361276934),(242,11806208971939372072975),(243,103368765905215941753102391),(249,1135043455740772441),(252,869290946088607774),(254,1139543212044009646),(255,842273745968218226),(256,7158178972145177116786),(258,96218407903247),(259,34759864332723166975877142),(260,9187564028380759531673),(261,134705409581170),(263,19647258430245742634549270),(264,8375659580162179407987),(275,1080966172666748955),(276,136905372663977),(278,37783211944467164335308832),(279,1134990677303369817),(280,29319845718422572568412185),(281,1026926830463344782),(285,9334894775044075135090),(287,139104933027954),(289,96218610008097),(290,14161166451),(291,126035128894307206712221727),(294,129754922868879),(295,824254950418817166),(298,102816619585650),(299,16108011567),(301,16980426947),(302,126455515381784),(303,124258371461259),(304,136905641074802),(306,12618437700773613142038),(308,100617327632498),(312,15436898419),(313,842273746773524594),(314,15302197415),(315,76473745650164369412382834),(316,136905372328105),(317,756683908745273375),(318,129757540212911),(319,127558852591730),(320,132506654728361),(321,26296202859679909463449626),(329,124259109585010),(330,1040455770481967273),(332,124259378307186),(333,8486479671585578270872),(334,131951596798041),(335,1085494515534741673),(337,869297543762387097),(338,6863013045421294633075),(341,1044962122311000233),(342,11289920813158069854226),(343,11289920815357093109778),(345,136905574072434),(346,9298276030114566692978),(347,837753100084912186),(348,702645111263797276),(349,1135043460707270770),(350,100615112966208),(351,282270278373169389826809610246),(352,16108011550),(353,11806758476516061282336),(355,842274297670066290),(356,846779546565165170),(357,138555109695602),(359,69520318826139907474710550),(362,125356070994062),(363,15302221992),(364,16980516913),(365,62476231120297846563851675032787419202),(366,12654984380961251581974),(370,436897544447172630),(371,9298280536463375671411),(372,42041297796418856933272514776873041942),(376,1098993770350174322),(378,4612122915974116999197),(379,864791192133902366),(380,188024206590019),(383,3579064712150798041117),(384,16108011616),(386,11806208973589042167833),(392,29079742750146929419105613692732178458),(393,4462635250373628241199814742769802),(394,85772107784223),(395,37783138157490869429854222),(401,16376160370),(403,16106971232),(404,113648325319781065383968884),(405,74962293016045332288766104),(406,1139547610493157490),(408,124256760512626),(409,22951780374),(412,139104932913266),(414,1121523312553697394),(415,136354877866097),(416,16107061278),(417,846779546498056307),(419,6863017558368448749683),(421,58639839069354975934070898),(423,842273747377660018),(425,7158178974346951868550),(427,837755300718526519),(428,107214867447922),(429,76473745650164368942637170),(431,788218455946100879),(432,1117025212095135911),(433,1121528811319795827),(434,138546787590233),(435,2213875024315052974094),(436,36574249231376483040362525),(438,842273747041992818),(442,6863013051470286495859),(446,131956831895610),(447,138554573111420),(448,100617193595030),(449,1425521),(453,136352327729185),(454,1116998272918429726),(455,1139547610090733682),(457,9150666030035837517881),(458,1135044010865786995),(472,1540294300385599510),(473,14794739153262386675778),(475,36574175444400187866800160),(476,8356976724428044529208138765180960),(477,1139547609419292786),(481,8523422702079556730994),(485,16108011688),(486,136355548889177),(487,1022573837773095336522956595222),(489,45944494325615876601405472),(491,136351924822074),(492,869290946692645017),(494,7158142941151282643090),(497,1085468127255666827),(499,58639802121807688792850546),(500,15532703502249109282872),(503,10588976090494949449784),(505,69822624248208382640726150),(508,36574249186310247579598873),(509,869297544634531894),(511,131956831944768),(512,12214255649),(514,1080990364205138054),(515,4612231007312976248857),(516,136905372336158),(517,4612208489316382900256),(518,100065826226209),(519,1080992019110232231),(520,34760196378635486537949206),(521,58639839069354975732777094),(522,15168258216),(524,4464621020978478514208),(528,6825840304955759009824),(529,131953609990198),(531,131956831862838),(533,132502292471953),(536,15168037003),(539,4888360322568326008179209514721302),(540,34760233267604642777718822),(541,37783211944479809054662688),(542,14228807826),(543,9298239979876734877750),(545,1085468127255675049),(546,9298240004066326732914),(547,9003096581040084066368),(548,55009666959171736945557530),(549,36574249231376482302165021),(550,544755279586764154399802687632),(551,1035923581605855366),(552,916150892673274579493197406263),(553,344385862230143263264654369651575134355478),(556,16980517033),(559,1059731987518848873676346228762),(561,9187564043226448273583),(563,138555109081181),(565,103366643810479),(569,1035927976699158551),(572,1292596320880222230),(577,1121523314097250473),(581,1558296054108479519),(582,3394570237169742635030),(585,37783396411922745173434393),(588,3579082729849386254368),(592,1558314197057159242),(593,1540294300385599558),(596,1558290556013469727),(602,37783396497493888416022560),(603,562990639311306781),(604,1121528812863414441),(605,131954281414720),(609,4464634546622243987481),(611,1121515067424448672),(612,16980222122),(615,309521584070535900715876286496),(621,846779546028187787),(624,206716307021912),(630,1121502421832769696),(637,1022423230030520473),(638,460560845968145248022874546198),(640,3247018815225405685786),(647,455617245211614288446318968863),(649,4464580488031405129753),(650,13282160193960348811304),(652,16926990787607296603275286),(654,64475265903537215234865257122017591328),(658,34759864332708323501744142),(659,1116976274834137118),(663,9150666051479267508390),(666,130305416847502),(673,131956831649820),(674,846779545692635279),(675,96723215973969593341706272),(679,3394592767815082098710),(680,138554573168844),(684,213862528630830),(686,1121502421430042769),(692,1049434931854647462),(701,102816082632846),(702,96721223748140275230769184),(704,34760011906660913178165262),(712,13872496542212319518776),(716,188022327369750),(717,309521584070553912365539541018),(722,15839223947),(724,71633467020665991259979826),(725,824242854582894678),(726,103366643630126),(728,102265050619931),(730,102816082632849),(732,136901614297174),(736,19647110820264355939172366),(747,3394570222326268510230),(748,1292580927314640918),(752,8486322025807343861928),(757,12215189558),(758,14351864145614343323654),(760,8597218666330316988586),(762,14315123789751604543522),(763,2312442300355490579888528234397714),(764,1012665177679264893948108488729),(766,15089887040847405711394),(768,10201784459),(769,3514655),(770,3547451),(771,11437499272096421175318),(772,16617236399593237087901235419493253126),(776,138553901154351),(778,26297162157928485549760526),(783,3449113),(784,3514649),(785,3547417),(787,126454038577185),(792,16926990841650492131713038),(793,3547423),(794,616563056342643179739413627014),(796,9187518983037966016681),(797,16912195614),(798,103366643802266),(799,86444911419898189041623054),(800,14352026281799475060742),(801,842274297670353043),(803,15052993570294320398402),(804,8892357570358467223712),(806,37783396492984789082775574),(808,3186995),(809,9335169524304802750481),(810,1121496924475957398),(811,1116976276444995614),(812,8486322025807008301209),(814,126457260597382),(816,3547447),(817,127004733939783),(819,3416379),(821,1558308698827866138),(824,157785422118938),(825,1026927379413794958),(828,16617236399591422518548664261655207942),(831,3547457),(832,3187043),(835,14647165200672710262850),(837,14942313105852063088706),(838,11437499272096353927190),(839,37783211994024354570240032),(840,16980582641),(841,3318087),(842,36574249208858484165500959),(843,9187352347652193116329),(847,12282167329),(849,126457394577523),(850,15167996047),(851,12281446447),(852,1121523315976298665),(853,124526517599276746249011232),(855,34760196396650438494257174),(860,3383643),(861,136901748514951),(863,3514715),(867,80273610948638),(872,96768768655505),(879,3481959),(891,3579060201952221806617),(894,3416435),(895,3449203),(906,4464548965583463874585),(910,11806208973589243494429),(917,102816283967515),(922,282270278373146871828672757766),(941,684627416971264024),(977,12953542686),(997,837749804301860922),(1005,1376342),(1007,80273610948704),(1009,3383607),(1013,1121528813870317752),(1019,16912810108),(1122,16108011694),(1123,3383583),(1124,2629919),(1127,1288061931168718870),(1128,86447346525242053827764246),(1132,3449209),(1135,102261024088091),(1141,2892063),(1142,3088695),(1148,1933507),(1153,102816082608270),(1159,10551929455768729026591),(1160,86441775162645191313514527),(1161,94012136865822),(1169,11437526296992653131814),(1172,10551974489564368805902),(1177,16980517096),(1180,139104396001482),(1182,6752197464743610499168),(1183,1139513522008596634),(1184,80273610948694),(1185,1135043453593067613),(1186,3514721),(1188,1085473625417785504),(1189,3449143),(1190,138544975421470),(1191,3514711),(1192,4243165515952637394966),(1197,1134987379708313724),(1199,1121523315305160857),(1207,3449175),(1209,26599578080260235488083990),(1210,3383639),(1211,3088727),(1215,1040432131183337622),(1216,136351656386614),(1218,3416445),(1219,136903694680231),(1220,1116998272918749241),(1224,14315123807345938333762),(1228,100616656593031),(1238,102816149790886),(1239,129755929600175),(1240,1085473625686343855),(1244,3416411),(1245,2842967),(1248,9298280537558256320614),(1252,1040428282691272873),(1254,16108011715),(1255,1040432130981970062),(1259,15503745190),(1261,12886081569),(1269,132505715417264),(1271,16912711773),(1275,3383667),(1277,85772310077578),(1280,37783211921949166198521888),(1287,125356607864982),(1288,13872496542762679066649),(1289,1135043453391888414),(1291,103366643761299),(1296,76171218835662161023672476),(1297,6863008486290155315225),(1304,139104396001450),(1307,139104597450972),(1314,96218677321870),(1321,1693481561116835896),(1326,1396207697464320022),(1330,136905372278929),(1332,13872496542762007986201),(1337,139104060383445),(1341,136905573990569),(1342,6715398548333900587023),(1347,10551929440923711389721),(1355,1292566082363932698),(1359,136905372786864),(1362,931027632500050764523907579929),(1366,3579082729849385910298),(1371,102815746965565),(1372,16926990841650492131721238),(1373,10551929453568162258970),(1374,8486412110995305644166),(1376,1121530462130856089),(1379,26599578134303431016497166),(1381,26599578080272879938953242),(1384,1085494518957400233),(1390,136904701657289),(1391,2515308503280075497729613917339700),(1394,1121523315976634537),(1398,11437373169657520209951),(1403,16175087821),(1406,7545972555182002948031948809470034),(1407,116009685147786),(1415,1139544860908806301),(1416,12618009843415447429145),(1425,916178996508921049908308009042),(1426,7626953570371634206016490371997718),(1427,86749319432977109074837529),(1432,12987052816778924843040),(1443,6973711533054597242934),(1444,14564352146),(1447,11806353092076122865689),(1452,37782510927659966658904096),(1455,132506721984657),(1458,931043344219167655751412547668),(1466,37783211944482009621430304),(1475,103366643654795),(1476,7121271971550816567440),(1478,76473449966252761090031648),(1479,139104932995303),(1483,1425511),(1486,102816284008602),(1487,9187505488733100589209),(1489,1121502421899804825),(1490,96218677297287),(1492,11806479192865622130720),(1498,1121523865061089449),(1499,1121523315305275561),(1502,11275534360),(1506,1040455770549117094),(1507,2332729673507802039258933757231136),(1510,131953610326070),(1513,103375185313602399407587400),(1514,10551929453568162258958),(1518,163421989087055435124835434502),(1520,117269494144196338226946082),(1522,9335137994166119268546),(1524,16980517040),(1526,14942159955973921529862),(1528,122105197422654854925770786),(1529,16107307038),(1531,571996609764109550677930729494),(1532,873796744135131270),(1534,1040432681274695830),(1535,7158124910807975280774),(1536,8523413684433464967302),(1540,13651113095329600725047),(1549,824254950418882710),(1551,136905372827849),(1554,8892366571509669814442),(1556,12617969311018801094687),(1568,12483625018),(1569,125356138160296),(1574,1376286),(1579,36574286124867380446691360),(1585,101716571013289),(1586,127008760971335),(1587,14832787602),(1588,102265051127866),(1589,139104396050608),(1590,1135007168165814326),(1596,6494042136800023224465),(1598,124258371461295),(1600,102816753770665),(1609,9187577558973266985127),(1615,136905372410025),(1616,139104932995102),(1618,136905574195369),(1621,139104597450940),(1623,1585335794821431328),(1632,16644243545),(1640,15503081502),(1642,128104850071694),(1643,127555698098265),(1647,14564303000),(1658,16644374648),(1659,1540294300922478614),(1661,1134973634403524694),(1665,1139543211641413819),(1670,1859752),(1674,1121502422705234089),(1681,1085463728873414798),(1688,1026921882392518791),(1689,18777373889419200718953653516160606242),(1697,1040432681274720431),(1698,1040456870597681302),(1705,1040437629345456297),(1709,124806986326186),(1715,16980517032),(1718,1974501),(1720,136905372475561),(1721,139104932995265),(1725,132504104534062),(1727,100065758928919),(1730,1376352),(1732,10469466139),(1734,102264782405655),(1741,11437373169657520111647),(1746,1121523315305357481),(1759,837770698042949747),(1760,74962256293718159898493070),(1771,1121530463808970936),(1776,16174915754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37427384e304f9 0x3766b688a30706 0x1b1c0ab80330cad 0x1efc31d849281d7) (w 0x1ef429387a705d2 0x9407580330082 0x3b4300810f0eae 0x1ebc00887a9085a)) (q (w 0x9606b8c670f62 0x6244ed807d01c9 0x28dc3df407d995e 0x25d4364834100fa) (w 0x443de847f08de 0x27c56087b10f5e 0x116c012800302ae 0x2d24633843d048a))) (q (q (w 0x35c21683a701da 0x11bc4bb85be804b 0x1ef4293806c80fb 0x233c0a6867080db) (w 0x1ac51b861081cb 0x1e42ab88c5107a 0x33040b984fc80d7 0x20e04180490376)) (q (w 0x1ac041824f0019 0xcc020803700e6 0x4421680ed021e 0xf0463382bd004a) (w 0x35c21e845b08ba 0x2fe4198406b81ba 0x914035810d039a 0x6aa035c0d7074e)))) (q (q (q (w 0x2bfc06b806b048a 0x67449e800680d7 0x4406b82bd00d6 0x27c20f4025804a) (w 0xfdc01286010006 0x155c1674025804a 0x1ce0ce885480d7 0x1974001841d0111)) (q (w 0xfc087843d077a 0x242041c02501ae 0xe9c04181d5048a 0x37406b8025007e) (w 0x20e1b288c2804b 0x2e94051853700a1 0xf4088841f0006 0x9408a8037007e))) (q (q (w 0x35c21e845b048a 0xde4688858804b 0x205200dc01b0d8d 0xc7c4a4403d81ca) (w 0x14606e8c42807f 0x5a044c0dd078d 0x374009401781ba 0x3606e800c8027)) (q (w 0x2e7a051c0dd17c9 0x37469840d781ba 0x43606e8d4481d7 0x312088c0dd141d) (w 0x37406540c581ba 0x45606e82d68197 0x1a20a2c0dd0289 0x374339406981ba))))) (q (q (q (q (w 0x5ce06e82d482af 0x1922048c0dd0121 0x37413a41bb81ba 0x8f606e863483af) (w 0xf0a064c0dd0191 0x3740d1424581ba 0x6f606e81bc8347 0x572119c0dd0465)) (q (w 0x374231415d81ba 0x2ce07d80b281bb 0x100c08c86790235 0x30e061807884eb) (w 0xbdc293812507e5 0xbcc2d987ad0f52 0x7e60d881f8857b 0x6b2167c7a30f4d))) (q (q (w 0x41c199418b8316 0x15ec0eb41ad90ba 0xbec0f242d59206 0x340c42341e580f2) (w 0x13440f2887b0956 0xc3b28481195e 0x243c043883105aa 0x19fc1cf839b0c2a)) (q (w 0x25d436486b50c66 0x79642e81070b32 0xa5c04780510005 0x65c423873f0eca) (w 0x7960f2819d0336 0x186146806100a1 0xe220f2c1e510c1 0x91214bc2fd05b2)))) (q (q (q (w 0x12a216bc19315ee 0x1eaa16cc39f073a 0xe7425041e583ca 0x243c41842e9873e) (w 0xe6c30a80871206 0xb644184365873e 0x21821c1c7ab1206 0xe0c04e873f0336)) (q (w 0x26e46cd81db06ca 0x1ad435686330cc2 0x21743d581070666 0xe0e16c87aa86cb) (w 0xd941dfc5570ffd 0x21aa1b2c1e510d6 0x30921e1c1e50aae 0xf1611a81e505a6))) (q (q (w 0x37841cc80d70b9d 0x9842e643c7846a 0x148413e808904e2 0x35c1e38235023a) (w 0xbf417d88770eca 0x37841e2828d108e 0xe641e187ff046a 0xd9417981e505a6)) (q (w 0xa9c2d4853a823b 0x17342c6826104e2 0x173c2908089022a 0xbcc0f283a106aa) (w 0x35c08e883106ca 0x6fc2f0427d8732 0x6fe13c828d0ae2 0x21ec0df827d108d)))))) (q (q (q (q (q (w 0x79416982790d22 0x8ac25b878884fb 0xe5c2f8887b0362 0x211c1468be90ae6) (w 0xe7413e887705fa 0xd9417981e505a6 0x211a13ec11d1062 0xc0c17d8877037e)) (q (w 0x794169827d0eca 0x41c07241bf86ca 0x211c39f819910ba 0x15c4146828f0f56) (w 0xe7c1ce81bf0a96 0x21ac1df811d1062 0xe6c026411d83ca 0x15543ff404d873e))) (q (q (w 0x6fe08e819990de 0x474437855310d5 0xa540eb852e83cb 0x64c22282350672) (w 0xa560d687aa84fb 0x6b435689b90705 0x26ec33543658f56 0xe743d5885d035a)) (q (w 0x15fc1508b9d0272 0xe8438081e504fa 0xd94418811d073e 0x253c14a411d837e) (w 0x3b4098411d823a 0x14fc2218d0c835b 0x4541448696837f 0x47440c8399037e)))) (q (q (q (w 0x206425c81bc83cb 0x26ec026427d823a 0x454518429585d2 0x21821b2c19315a2) (w 0xd9443d83c3852a 0x206413e887710ba 0xe6416b427d823a 0x356c15a427d84fa)) (q (w 0x1c1418581e285af 0x1c3c27c8b650b7e 0x13435889750dbe 0x41d0839b08fe) (w 0x20640088847075e 0x2b043b241e3823a 0x47440c84750902 0x21dc291809086cb))) (q (q (w 0x9f4435850d03c6 0xa2406241e38ba2 0x21740f18c6b0a92 0x222062c8610496) (w 0x7942a083f5183e 0x21dc38f82610baa 0xba425882950d72 0x78e2c6839910c2)) (q (w 0x21dc4b7836502f9 0x218417482950d7a 0xe6c062887b03c6 0x43e88865075a) (w 0xefc42e83ab000a 0xde2000c27d10d6 0x1954686400582a6 0x10c12a80d1004a))))) (q (q (q (q (w 0x1d92062c11d1032 0x12c4118854f035a 0x1eac0ce80c510f6 0xe741cd885d10c2) (w 0x9540088847073e 0x21da062c11d1032 0x21ec42e80c50786 0xb941b7878881a3)) (q (w 0x2174020847f00ea 0x47440c88610f56 0x3b406880c510ee 0x217423f850081a3) (w 0x3440ff813910c2 0xe741cd80c510ee 0x31608e8819073e 0x11fc280814d0f55))) (q (q (w 0x20c41cf839d0736 0x242062c861018a 0x155443587ff067a 0x21dc000886f0aa6) (w 0x662000c85d018a 0x1d9418e8bfd0fd6 0x3b423a848110ee 0x2174199846d009a)) (q (w 0x47440c839f0736 0x12e40188130818b 0x11d443b876506ca 0xccc17c804d01ee) (w 0x43d5886110ba 0x2064435855310de 0x15f4418404d823a 0xe6417682f30706)))) (q (q (q (w 0x4442387ab033a 0xa8408e881910c2 0x19fc4dc86fd0afe 0xe8402686b50d5a) (w 0x155c3ff8001073e 0x17443d404d90d6 0x3944a884b11062 0x1ffc02680ed10ba)) (q (w 0xe6c2a9855710de 0x1eac0ce839f073a 0x47440c8011108e 0x4138886b10c2) (w 0x1af44b780c4809b 0x21843d582d901a3 0x21ba098c831009a 0x5f60268555171e))) (q (q (w 0x4e40cccb870825 0x11fc3c4850106de 0xe6c0be887706d2 0x6741cf8399073a) (w 0x218400888470f56 0x217408e88190082 0xba2098c0010262 0x2184098887b01a2)) (q (w 0x253c06240d1809a 0xe84150857f0e02 0x1344308001073e 0xe2410281848003) (w 0x312098c67f0c66 0x3b417981310d6a 0x674000897f1a86 0x218400888470f56))))))) (q (q (q (q (q (q (w 0x1ffc08e881903ee 0x2132000c04d01a2 0x2162026c89b0046 0x111c42d82db047e) (w 0xf6c277842f095e 0x99423784d1195e 0x1b24425848112e6 0x18b446388d912de)) (q (w 0x214c0a688cf07fe 0xc6c1ca40c58002 0x3b403540d18a3e 0x1e40c982730156) (w 0xad40f7821d0446 0xb1c35d800d05ae 0xb241a680110072 0x5440a983308073))) (q (q (w 0x5940b4803904aa 0x20fa01cc2c90476 0x1c455b406b812a 0x19dc17582ef070e) (w 0x60c2e088c705e6 0x240c133808704de 0x275c1258009046a 0x3ac0e4400983ee)) (q (w 0x2a5c0c040718472 0x366c02f82be812b 0x198455d8bd505c6 0x482055c0010c66) (w 0x62419083970522 0x6400a40eb800e 0x90c1438c78802b 0x3ae07580030312)))) (q (q (q (w 0x125c06b83f51579 0x173c0f481eb06b2 0xc9466a826b0af6 0xf9a08ec003067a) (w 0x40463e846b000a 0xdf418b837e82a3 0x544180834107fe 0x134444d4151867a)) (q (w 0x1b2423a858d0bba 0x261c6498541130a 0x26b44d7862b118e 0xd341bb89ef0c7e) (w 0xe445f9802b0362 0x3ac0a880111746 0x284043833d064a 0x9e420d812f013e))) (q (q (w 0xdf20a8c003023a 0x17941a68bf306ce 0x26b41c7822b0a66 0x8fc13b849504ce) (w 0x4bc13c81510776 0xc94075811d010e 0xdfa08ec003067a 0xc041ff837d16b2)) (q (w 0xf9c002834482a3 0x554050809f0416 0x544080857b046a 0xd6c2e785cb08ea) (w 0x9bc14482850442 0x3ac001833d023a 0xbbc0934005864a 0x91412b411d81da))))) (q (q (q (q (w 0x35c466f855111f2 0x35c412b4151800a 0x7020a8c1511b4a 0xc84125815100ee) (w 0x99a0a8c0051ae2 0x7403c85e30a66 0x70419c8277008a 0x766b88321047e)) (q (w 0xdf4022c14d0129 0x291204ac2670456 0xdf4022822b019e 0x2544c38cdf0aa2) (w 0xddc0f08bf3024e 0xa146b8832101d6 0x1e419e8d15069a 0x440a88005003a))) (q (q (w 0x15ec1b5835e803b 0x1e42768d15003a 0xe3a00ec00502a2 0x318c03b40958532) (w 0x337c11f83230146 0x2545398533000a 0x99c03b40cf8776 0x29cc29980cf04ee)) (q (w 0x28c122835b012a 0x8fc191800519be 0x92c03b40cf8776 0x19dc1c284ba82a3) (w 0x49c467834082cb 0x2d40b288c706fa 0xd341b9816f02da 0x320429985e50bc6)))) (q (q (q (w 0xc6c0a8807918c6 0xfac1f6832d05e6 0x9141ad80cf0936 0x337c19180950146) (w 0x1407583bb047e 0x243c1a04095803a 0x231c015837d0076 0x28c64080768147)) (q (w 0xc8c12282b301d6 0x2d60028cdf0b8a 0xec2ab8aed0f6d 0x99c0c880790542) (w 0x15bc24d853308ae 0xacc12280b513d6 0xbcc015800519be 0xc8c10e8217044a))) (q (q (w 0x22f205ac7e30b8a 0x32941f082cd1a66 0x12bc256811b0232 0x134407d8b4f0712) (w 0x22b444d877910b6 0x2e5a067c0010fea 0x224c5d488371902 0x3ac0678caf109a)) (q (w 0x7404a802b000a 0x32bc41640cf85e6 0x1b2412280cf103e 0xc8c05a86770c3a) (w 0x11d404a80eb0b8a 0x15ea05ac00519be 0x91405188c5049a 0x126c2a083b5183e)))))) (q (q (q (q (q (w 0x337c2c682610baa 0xbc4d680a2819f 0x147c29182210436 0x1b2c4c280cf0b96) (w 0x11d42588caf0d92 0x28e0758005016a 0x154c03c82791129 0x218c12288930aae)) (q (w 0x28e0028cdf0146 0x28c43e8cdf0489 0x22f205ac005012a 0x155c2a9807904f2) (w 0x25405180b5116e 0xbac06a823c8147 0x1fc0f881cb0066 0x1fe18d851f035e))) (q (q (w 0x7a42e582610535 0x43c1c082ef0436 0x337c03f831b04d2 0x2d60518033000a) (w 0x86c10a81e90115 0x1fc18d80b505d6 0x1fe0028cdf0146 0x8844e68697005d)) (q (w 0xc6c5db84b90b9e 0xcf445b408b80fe 0x22f42aa80790aa6 0xe2451187608147) (w 0x32bc369867f16b2 0x2d419e8852816b 0x261403c85d50abe 0x32bc36585530aaa)))) (q (q (q (w 0xcf444940b58962 0x4d4067c0790aa6 0x8b205ac0a3016a 0x12043b183550aca) (w 0x33a06ac02b056e 0x28c05a80d50aaa 0x215421d883e816b 0x28c05a829d112a)) (q (w 0x2d6258868e8147 0x29ec2c682290145 0x154c22288b68147 0x8a445e855500f2) (w 0x3560c98ae4819f 0x1fc04580cf0145 0x3ac002801d012a 0x10d40e185f6819f))) (q (q (w 0x3ec17d8b1105be 0x3541ff413586ba 0x19844ba843f026a 0x137c12486d30d92) (w 0x120405a8caf0816 0xac53d858d0406 0x111403c40b5865e 0x1dcc2a985550ee2)) (q (w 0x22c0518229016a 0x1400e809500fe 0x173a05ac0cf01d6 0x320411a89870ad2) (w 0x8a444a855500f2 0x1fc04580a3016a 0x3ac002801d012a 0x12bc2568ade800b))))) (q (q (q (q (w 0x64c15d401d8002 0x24420d857a80ff 0xb4400e408b98fa 0x13442df811907be) (w 0x22b444d81f30652 0x1c7204ac5b3022e 0x366c01540a3833e 0x94c1c486770fc6)) (q (w 0x41c0e880b584b2 0x163401282f0819f 0x3560028090804b 0x106c0ab40eb9982) (w 0x4ae0da812a826b 0xc6c5da821b0371 0x2f5404382d482a3 0x15f45f8807882cb))) (q (q (w 0x23ac59841698712 0x5be47685ba82db 0x720bec8c70d55 0x16ec2688caf058a) (w 0x231c1ed88d90d92 0x2aec56582830c5a 0x21541c9819d033f 0x6b645d88271142)) (q (w 0x32bc16283df0039 0x1b242dd85bf09a2 0x2ae431688c711b2 0x434341af8302) (w 0x70600083b2836b 0x26420e1c0010d15 0x432341cb8002 0x78e00085ec83a3)))) (q (q (q (w 0x2f1a0f2c00117d9 0x416d41eb8002 0x7ce000873483df 0x2ea101c0010c11) (w 0x45ee40bb8002 0x6ce00081b2840b 0xdb2000c00104e9 0xcbc02440398072)) (q (w 0x37e06f80488417 0x61a016c0110059 0x75c0894187862a 0x79e0f3887e8227) (w 0x85608385d91575 0x164415481e30395 0x273c13841cb85be 0x27e11b8431013e))) (q (q (w 0x954163807505d9 0x85e17e8b2480eb 0x11846eb8c9f0fed 0x86e43e83d10112) (w 0x86e10d82290fed 0x86c28180ef1a19 0x13ac45e89c1153e 0x37606e8a9e8437)) (q (w 0xf8400f84af0405 0x251408d811909a2 0x2ae402f865f0c42 0x3d40cb863105be) (w 0x7c0a5800080bf 0x46c0c0892909a2 0x65c3108603128a 0x15dc556420381ea)))))))) (q (q (q (q (q (q (q (w 0x704157814b095e 0x185c30c865103c6 0x8405e845501c6 0x65c08d811907ca) (w 0x72c0f940bd858a 0x52c01384af07be 0x1b4c0c0892909a2 0x2f430e8623118e)) (q (w 0x28442df82e1058a 0x17c10187170cbe 0x9e248819701ea 0xe24035825300f1) (w 0x231c33e88cf030a 0x21540cb861d0c42 0x7c00040bd8022 0x228444386af0a4a))) (q (q (w 0x65c05e811b0fd2 0x63dc814b0922 0x1ac00080770085 0x63dc814d044e) (w 0x83425784ad0151 0x1b241c484d10482 0xf8446382cd0cee 0x4640008181041e)) (q (w 0x1ee40cb80bd0236 0x600888550922 0x1b4200fc28d0655 0x7b402840778516) (w 0x102400f40a98516 0x2a431385530f72 0x484008828b00ee 0x65c08b8189000e)))) (q (q (q (w 0x189c0478c4c80ef 0x155408b81210f72 0x65c03b80790aae 0x62401f80e680ef) (w 0x66c3dc403f8242 0xf6402540a98e9a 0x1e409081890336 0x7e401f80a90aaa)) (q (w 0xfc054855500f2 0xfe4ed81a50242 0x1e9a025c0730f71 0x1052039c82f033a) (w 0x7c40ec40a99a1a 0x7241d181cd0a16 0xe941d1841e817b 0x734600850b04c6))) (q (q (w 0x2f605e81c90746 0x9e401840e7889e 0x734027817f0596 0x10140e4825b074e) (w 0x1602018c0e7017a 0xfc4a0814d0962 0x1f7c20f8087013a 0x96c4ad82350f96)) (q (w 0x1b1c05e83a50746 0xc601880e70392 0x13e25585e90c75 0x18e2031c0630409) (w 0x2f6068813b0636 0x7e205fc151017d 0x34614581a504f6 0xf6406881890345))))) (q (q (q (q (w 0x166a068c0030312 0x1de40a682a70962 0xd341b583710ec2 0x3d61b5846a81cf) (w 0x6a08bc25900f1 0x224a006c00d0026 0x1cc41b4013834e 0x2c410f80568037)) (q (w 0x13c43204057815a 0xf8401082130366 0x46c0598b310b7e 0x188c33086c90e1e) (w 0x3ec09186b512ea 0x243c3ab40218606 0x1da460487030c66 0xa742aa85ac80e7))) (q (q (w 0x49c2eb86910272 0x10cc03982b70eae 0x1d7c3b587691982 0x3642ae803e815b) (w 0x1dac66080730312 0x175c09f82b880e7 0x2b43ab812706de 0x1cc15b802301b2)) (q (w 0x330405f875f0ed6 0x13343b4843308ea 0x163411f8bbd0ed6 0x1ce3b5822f1982) (w 0x1cc056ca7b1779 0x117a039c4751982 0xd5424686bf01da 0x6e2058c14d0916)))) (q (q (q (w 0x12e45da831b081e 0x6a41de8bbd017a 0x1d8c05882b7015a 0x330423a801101b2) (w 0x1cc3b584b10ba2 0x2c63ab87690866 0x2b666084750159 0x335c1a682f31401)) (q (w 0x33045328523089a 0x1e42da83128167 0xa742a885550b4a 0xf042c687630166) (w 0x2b40d4846508d2 0x175c09c813f0eaa 0x49c24682b70ba2 0x1da421980730962))) (q (q (w 0x2ef4058876b0eae 0x35c468a88c4815b 0x2ef405682e706d6 0x175c15b813f0eaa) (w 0x12c42e88cc1091a 0x1da421980730ed6 0x1ce05881270eae 0x330403980e101b1)) (q (w 0x3612039c0eb0ed6 0x5443ed40ad898e 0x11d4660802b0092 0x12fa058c0730902) (w 0x1b0c1848ba90146 0x7440da83050bfa 0x123446383fd0cee 0x28e07b80e5119e)))))) (q (q (q (q (q (w 0xd4433b812d0089 0x1c46780a3118e 0x3dc44787dd109a 0x1bf422840458f62) (w 0x233c224862b05e6 0xa9c3d8814d10fe 0x62405640a3903e 0x11d402280110146)) (q (w 0x10cc23d84851982 0x21fc03987b101ee 0x5446c240458162 0x11441b8cc108ea) (w 0x5f40b240a38162 0x22542aa80b380f2 0xbec114887f10c6 0x1cc3d88cc108ea))) (q (q (w 0x20dc0518d85103e 0x2312039c0b1008a 0xb9c6b8827102aa 0x3614039884d0046) (w 0x2c402288371982 0x6240568006808b 0x330423a80b1008a 0x13d4033404581d6)) (q (w 0xdbc0cc4073842a 0x28e02480df10be 0x2b64468cfb0969 0x315c1a6858d1955) (w 0x28c3c684b30e2a 0x221c02480ad0082 0x44425830d0832 0x212051c88b10fe)))) (q (q (q (w 0x1e6c49f8b0f0542 0xdc09c84ab08ce 0x2a1c37e86af0822 0x1ad435680f70c66) (w 0x4444c81090f7a 0x114a042c0450146 0x188c05d40ad8866 0x2b2058c67f0c66)) (q (w 0x37e01680bf861a 0x1ea4062c0c5105d 0x4406f80bf01cb 0x19344ba83b881bf) (w 0x3ae18680450762 0x3aa096c355099d 0x3ae022830d0832 0x3ac3d4802d0189))) (q (q (w 0x316008804501be 0x37e0088b8d0f51 0x1ee406f812d0f7d 0x36343d4806d061a) (w 0x21406280f70022 0x2fa062c0450146 0x1741ff40bf808a 0x1a9c016807904e2)) (q (w 0x1140518011017e 0x216a02ec0c5010a 0x4402e80eb00b6 0x17604280450146) (w 0x2e34509863b18ad 0x1ea403687b9061a 0x28c008805d01ee 0x1ad202ec085008a))))) (q (q (q (q (w 0xc34237814b0162 0x213421980f707f2 0x1743ee888f0f62 0x1140518011010a) (w 0xa84063805e80bb 0x4e4421893f0046 0x1e6c2338abb119e 0x1ad40a086af0c66)) (q (w 0x20ac08487bd01f6 0xac02288a90fe2 0x2b4015405f80ba 0xac02280a701d6) (w 0xfec40a406d824e 0xfe4357814d0962 0xac18180c70f4a 0x1f240134085824e))) (q (q (w 0x127c0a684dd007a 0x1abc20883f900fa 0xb741d8403d8866 0xf601e87a50f4e) (w 0x205c4278411004d 0x9a03ec7a90f9a 0x193441687f5115a 0x284c26140a38822)) (q (w 0x1f401180a30f4a 0x1b4042803d065e 0x1740158045024e 0x2ec026403d80be) (w 0x20dc33b861d0c66 0x5340a583cf0d6a 0x49c18181e70132 0x207c21983f90986)))) (q (q (q (w 0x1f7444787b11132 0x1740158045007a 0x1ad402681c6807b 0x10041818cf70c9a) (w 0x1c0ca80f70022 0x68403b87b11132 0xd2a01ec045007a 0x5c4657404d86de)) (q (w 0xd442fc811880bb 0xab430c833701c6 0x100c32881c103a2 0x13440d9842f086a) (w 0x1b241ed846f060a 0x199c30f896f0cee 0x18ac31688c70dee 0xb4c4218037029a))) (q (q (w 0x4442c87f11152 0xde3de80f705ca 0x7fc1a6802516e9 0x54c1a588c31286) (w 0xdc0218041009a 0x1ef407b82e50f36 0x392012c8791116 0x4401687a901ee)) (q (w 0x3dc00040378092 0xc345c640018f72 0x1064024800100bf 0x2a92036c045061a) (w 0x1b4c366867f11b2 0x2c9c0a7407d995e 0x4024804500fa 0x1b418684190092))))))) (q (q (q (q (q (q (w 0x11401e8025006e 0x163421682f08003 0x12cc09f8c57155a 0x22341a68406806f) (w 0xdc3c6804d0696 0x4442587af061a 0x57a01bc0430752 0x17c1a0406d861a)) (q (w 0xd2c3bd408580da 0x1efc38a82f5069a 0xc3403680850c76 0x10401b80430752) (w 0x1e411a8038806f 0x401b86a7016e 0x11401e80250022 0x2364529827e8003))) (q (q (w 0x233c4b9862d0792 0x1ec4012c0f7029a 0x2264186887f006f 0x25ca01cc011109a) (w 0x3dc0a688cf07de 0x21643f88930f62 0xf402288370072 0x444268899061a)) (q (w 0x1b43d840398002 0x226443f803d0072 0x1a7c0088001109a 0xe60c98bf68003) (w 0x76c27b81ab1169 0x53456585190792 0x210c07d87bd00db 0xac01e80451056)))) (q (q (q (w 0x9a04cc001014e 0xd5c3d380a382b2 0x2c640a87c91072 0x2fe3dc82270359) (w 0x2fc02f84370f7d 0xdec01580b100ba 0x26420c803d024e 0x26600080a7008a)) (q (w 0xdc43a886530bd1 0x13442558467031a 0x231c3cd82f30d92 0x1ef446782e500da) (w 0x20ac42c884301f6 0x13bc28a406d8056 0x70c0f786e50ac2 0x1344657842f095e))) (q (q (w 0x25bc36483db08de 0x18b446386f711b2 0x20543d288cf029a 0x2fe181830f1042) (w 0x18b437b83e91049 0x1e94467814d004a 0x1382012c0bf102a 0x53431681af11b2)) (q (w 0x13dc28940c5919e 0x1edc125802109de 0x3143d98cd10186 0xac01280bf0162) (w 0x72010c045024e 0x138453482d107c2 0x46408d84d1195e 0x25d431186c90e1e))))) (q (q (q (q (w 0x7607d81df0d6a 0xf4022802100d9 0x1e2010c0990002 0x151c2be82e104a2) (w 0x1ef4101867d0cbe 0x21e445487f11056 0x1f44164025814e 0x1b620c882700be)) (q (w 0x187c4a28caf0129 0x1f633d867d11b2 0xb9444e87e5004d 0x9e03c80c30aae) (w 0x231c02f81650681 0x4042be867700fa 0x741e48039004e 0x94036832f0056))) (q (q (w 0x8401e8045024e 0x1e2012c001014e 0x97c100405f8116 0xe41ea841700fe) (w 0xfec40b406d8326 0xa412c80aa80fb 0x5945ea81df00f2 0x1b4c364863312ea)) (q (w 0x8c46187bd195e 0xac415885901f6 0x18f453e407f865e 0x6141b580350272) (w 0xb943198783150e 0x10fc09387a50da6 0x205c03e8023195e 0x4015803d008a)))) (q (q (q (w 0x1ea201ac0250042 0x1f3442780b70146 0x54c5c4407d8606 0x356c04883e7050a) (w 0x1f411980a1013a 0x404037808b046a 0x3ec1978045004e 0xf2401c83030056)) (q (w 0xd407d8303003a 0xac01e804500fe 0x7601280210002 0xa3404e80f5036d) (w 0x212010c2330376 0xc0c0158837006e 0x33c02f4025903e 0x2ca013c02b0326))) (q (q (w 0x1ec401388930aae 0x9e40f88630056 0x154c03c80211129 0x8c03688930aae) (w 0x207c4318027109a 0x3ec01280451132 0x7444c881f0606 0x4015803d008a)) (q (w 0x2252010c077003b 0x155c2a98079003e 0xb7c1508292803f 0x1ad404086610112) (w 0xf4420e812300ae 0x64c01c83c907aa 0x61c090801f1126 0x3ec4318189000e)))))) (q (q (q (q (q (w 0x100401088990606 0xf4000802b003a 0x1040cc4001808a 0x233c09c876106de) (w 0x29c35a86330302 0x1ddc3b380ad0762 0x11417287550ed2 0x24cc3b9401d8002)) (q (w 0x12bc0f7850d0ac2 0xf6c23784d1085e 0x25cc46c896f0d92 0x233c0a6862d118e) (w 0x104026401f8ba2 0xb7c2c6816e8043 0x24fc1a482a1023e 0x1d7c06381af0272))) (q (q (w 0x7c3b0836f0042 0x1ddc3b3876d003a 0xb943aa87630ed2 0x29a00ec001008a) (w 0x5a41a682f300ea 0x1d840f181e50a3a 0x11c40a581470052 0x5240c08185119e)) (q (w 0x19fc3198975130a 0x1abc36986c90d96 0x743bc84b1195e 0x1d9c3ac876d008a) (w 0x43b187690eee 0xd1c0fe816a803b 0x2ab4255815b0422 0x10cc0228761029a)))) (q (q (q (w 0x1a8a010c0010ed2 0xac4086807b00e2 0x47417680210082 0x1d5c076876705e6) (w 0x1dca010c1270002 0x84012c419171a 0x43b18777008a 0x7a45f080788043)) (q (w 0x17d41a88bbd0a1e 0x9543b087590eda 0x7ec0fa825c804f 0x9c0f180590eb6) (w 0xc1c08e82ed04d2 0x1ddc3ac82f30616 0x41407f812701da 0x9e00087690eae))) (q (q (w 0x1ddc0228021004a 0x7aa010c0010ec6 0x12c4219858f1646 0x32bc36489f712ea) (w 0x10c0208152804b 0xbd43b0875503fe 0x1de4012802700ba 0x7407681270042)) (q (w 0x1d64022876b039e 0x1d5c3b187770ed2 0x85c237401d8002 0x18b446c894b12de) (w 0x1a5405c862a8043 0x49c487814d003e 0x1ddc3b480450eae 0x1d843b580110ebe))))) (q (q (q (q (w 0x7e000801d0046 0x61c090837103a5 0x400e801f0312 0x6240e98120803f) (w 0x1ddc3ac802501ce 0x5043aa801f0ef2 0x1da43ab80450ed6 0x400e80110ebe)) (q (w 0x2ac16a8116804f 0x11c404380290ec2 0x18cc4ba8185119e 0xa665786d30d92) (w 0xd63b581e1026d 0x2d7c2df85610ee5 0x2ef412382250e22 0x74c1a6836b0ec2))) (q (q (w 0x624090803505e6 0x5043aa80270052 0x1de43b58757024e 0x74008875f003e) (w 0x43b48777008a 0x5c08782a48003 0x16c422401d83ae 0x4019801c803f)) (q (w 0xbc0fe8394803b 0x8441a380bd118a 0x76000801d0636 0x74013c0d50001) (w 0x2a1c0a580ba803b 0x19fc319862305f6 0x205441787c91072 0x3dc1d882070d6a)))) (q (q (q (w 0xbe52e81308053 0x12400e802901a9 0x44200ec001008a 0x2f4014c017021e) (w 0x250201ac0010066 0x1e411a84310c86 0xcc2dc88850aae 0x6e40f48144806f)) (q (w 0xe418d80288073 0x1aba014c0010066 0x224c348803382ea 0xe603c88c50aae) (w 0x11401b80f70052 0x7401a82710002 0xd614f81bc8053 0x3434065836f02a9))) (q (q (w 0x120c20e8a44806f 0x8d41a18035006e 0xa400e8001006b 0x149417d80b4806f) (w 0x1554015882710aa 0x24cc07e821a807b 0x23c1e986af0962 0x155401e8517037a)) (q (w 0x4022803700f2 0xde0148d7f0056 0xf663e841b05a9 0xe401b8271003a) (w 0xac0008045006e 0x406a80291afe 0x405e8c4c803b 0xb7c04982e08053))))))))) (q (q (q (q (q (q (q (w 0x19841c283890c0e 0x104435a84b10cfe 0x49c17d8b110d5e 0x1ec421980290f4a) (w 0x1ebc3d9879f0f52 0x1472014c01d008a 0x31f40f187a706aa 0xfc4032867f130a)) (q (w 0x1b4c36580f101f2 0x32bc3578499155a 0x1ee465087bf0c76 0x10cc2ab855300f2) (w 0x1ecc3cf87a90f6e 0xa413887b10f5e 0x9c00e8001008a 0x81c40a4007800e))) (q (q (w 0x81c620401d8f4a 0x4401580450046 0xa60088127189a 0x15e424d84d315b9) (w 0x147c2e5858d0b4e 0x1bf40148da50642 0x11421983b10d5a 0x44093802b0002)) (q (w 0x7e00f88368053 0x4e400f811300d1 0xa41738207150e 0xec435a86330002) (w 0x440158127008a 0x2534357401f800e 0xac022801f0f62 0x1c0148011024e)))) (q (q (q (w 0x224a00fc00101aa 0x155c6bd40298066 0x1146b98d710052 0x44093802b0002) (w 0xdf410382c08053 0x9c40158045007a 0xa44628011024e 0x7e013801f000e)) (q (w 0x61c090813d1b09 0x7c003800101c2 0x2b1c04680d2800f 0x2f404781270e5a) (w 0x1d5c3b48001008a 0x7e0038bbd000e 0x49c01a82070ec1 0x155403c8bbd017a))) (q (q (w 0x114219801f0ee6 0x1d5c3b480d90002 0x31f43b0401f800e 0x126455683f1029a) (w 0x12c43488778804f 0x42ab8079004e 0x1da421987570ed6 0x7c3b88271008a)) (q (w 0x1dc40b3800701b2 0x2ef200fc007003e 0x1c000801f000a 0x1d840118778803f) (w 0x1da435782070962 0x40708011024e 0x1143b5801f0eae 0x1c5de401f800e))))) (q (q (q (q (w 0x6000801f000a 0x452003c02102c9 0x7e04e89cf049e 0xa5a010c8c90585) (w 0x16ac06440278cee 0xc6462040298002 0x6fa019c0011b7e 0xcc11a89030836)) (q (w 0x210c2108dbe806f 0xd4c395403987ae 0xe404d82350012 0xb404f803700d6) (w 0x400181f713ae 0x41c05688448013 0x1f240ee8815004a 0xac1eb8843105e))) (q (q (w 0x1e0838006805b 0x1c316896f04c9 0xd0a003c10702ca 0xe63e281eb168e) (w 0x8d4005847f000e 0x13ac0008003005a 0x2a2003c0090056 0x41f98319026a)) (q (w 0xcbc09281f713ae 0x3a2005c0010013 0x41f983191a1a 0xa020c1f713ae) (w 0x175a005c0010016 0x10cc0a688a90366 0x260423f847d020e 0x41c10340438416)))) (q (q (q (w 0x17aa026c20b008b 0x1564021804d0502 0x13ac00080030496 0x10e2ad80070016) (w 0x10cc48780c10c59 0x82c4c08107054e 0x10cc269806680af 0x92c4c08057054e)) (q (w 0x15e10580010006 0x3bc2f185331391 0x128c2bc83c90b1a 0x166269896f0dfe) (w 0x60c21480630cd5 0x128a02dc62d0d7a 0x16c4b7805918ca 0x12ac41685eb03da))) (q (q (w 0x7ac01280ff020a 0x40c4138433003a 0x13ac125882b0f8a 0x15c022820b065e) (w 0x2c10580010006 0x102003c043000e 0x7dc41b80370136 0xc00480010006)) (q (w 0x840b240098002 0x20dc02b82068017 0x41c00080030016 0x244c4887f103e) (w 0xfca003c007109a 0xc740fb804713ae 0x257c62040098002 0x2e01a800108ea)))))) (q (q (q (q (q (w 0x704340870715f9 0x1ab421286fd0366 0x30a425784ad0962 0x205441f843303d6) (w 0xaa00ec8390f92 0x592010c2350072 0x74010810708f2 0xac2d984eb0016)) (q (w 0x20da005c0dd0012 0x1c004800b006a 0x17aa005c0010006 0x76000895f0012) (w 0x19c31684d30181 0xa9c0838433121e 0x2401d801c8043 0x24015824b0042))) (q (q (w 0x400180070016 0x136c50b86c6800f 0x1e9c489809b06de 0xa0462640098496) (w 0xcbc15e84190f72 0x18ec259877b0012 0x13ac000800303d6 0x1ebc23f87a90f3e)) (q (w 0x1c3de80070f62 0x2e4af8c4c8013 0x132431d401d8002 0x7423a80d703d6) (w 0x4001824b1226 0x1ec43cf87ad09d6 0x11c1f940358f5e 0x2201bc001063a)))) (q (q (q (w 0xcd200ec007003a 0x14e41a680590cd2 0x15341158c4d009e 0xfd4255863b0992) (w 0x7423a80d703d6 0xd401b87a5054e 0x1eb427580010006 0x1ebc21987b10f3e)) (q (w 0xb52003c009000e 0x276c0008003013a 0x19a419d4009800e 0x134c29f80c10456) (w 0xa9c335806707e2 0x10cc0a6810700a6 0x2400d801f081a 0x68400080030496))) (q (q (w 0x76003838b13b6 0xd626986a902e5 0x103421982a700ce 0x2400d809d006e) (w 0x68400080030496 0x74003801513b6 0x348c1b085348013 0x274147842b0ae2)) (q (w 0x5e200ec0010006 0x253c38784a30cc6 0x10e438089f703b6 0x5e201cc47f012e) (w 0x253c3878bd30a22 0x1a4c491865f0fc6 0x7146e086db03b6 0x743dc803909a6))))) (q (q (q (q (w 0x11fc17b840d054e 0x1ec4275838b003e 0x2743d4818b0036 0x10cc4ed80010006) (w 0x7e00381a10012 0x423a895f02e5 0xf2424181728073 0x1c044a780390946)) (q (w 0x103404e81a1012e 0x7c01a8001006e 0x6c00a89db013a 0xc00487a90316) (w 0xaa003c0070002 0x7a401940098052 0x42c60d401b9882 0x7e0008bff02ae))) (q (q (w 0x641d280310a7d 0x40b080508033 0xce083868c8053 0x441982091881) (w 0xc1048050806b 0x3c00c40378002 0xa41ba8cf4801f 0x106c00f401990f2)) (q (w 0x10c42a4893911f2 0x102c1aa87cc803f 0xe623f858f004a 0x21f43fb83750051) (w 0xc741a381448083 0x6c00080390032 0xdd46c240198012 0x10400c88630052)))) (q (q (q (w 0x9c42188125003e 0x660008003000e 0x1e9a00dc4591acd 0x41c0a1401f805a) (w 0x260423f80830f7a 0x1346368aac8053 0x943df402d829a 0xa4016879f0f7a)) (q (w 0x10c4004801f0866 0x4001800704e2 0x1ca012c01b0032 0x22dc4168029854e) (w 0x205a016c14d0866 0x41c36086b9031e 0xb425881430916 0x1c00080030496))) (q (q (w 0x4a4626802d8866 0x1c13884310012 0x6201cc0010006 0xc0038271007a) (w 0x35c01c40198002 0x3c00d8025006a 0x1c1388af70862 0x3e00c80010006)) (q (w 0x20dc40f84330051 0x3c3d888df1126 0x9c421880090496 0x640008003000e) (w 0x9c40008003007a 0xc641a3400f800e 0x106c0b940198002 0x6601e8019082a))))))) (q (q (q (q (q (q (w 0x6e23f833f0799 0x1ef41c684190f71 0x41c21140258f52 0x6c012820708e6) (w 0x642188009003e 0xc0038271001e 0x294315401f8002 0xb4213890f020e)) (q (w 0x242198019029a 0x1c1388431001e 0x3c16080010006 0x1141604025800e) (w 0xdf401284750076 0x3c00c84310012 0x4001800704e2 0x1c0078301003e))) (q (q (w 0x9c40008003007a 0xdc00e4009800e 0x40018af7051e 0x542a9804b001f) (w 0x1c138803f034e 0x3c44a40158012 0x218c44989db0aa6 0x1c1388009002a)) (q (w 0x20b44878844800f 0x3e63485d68013 0x1c146828100a1 0x15c0958bcc802b) (w 0xac219800105fe 0x660038011103e 0x6c427d81630bd5 0x440a80190f06)))) (q (q (q (w 0x3a00cc0070022 0x58c620400f8b62 0x8400781b109f6 0x92c0008019020e) (w 0x1c008802b0866 0x354c27d80ca801f 0x1c000802302aa 0x142007c015001e)) (q (w 0x400ac3d90516 0xf6400b800c8033 0x64006c0010312 0xc003800f0312) (w 0xc7c4d8400f8002 0x1845f4837700a2 0x40018007051a 0x440bb8658802f))) (q (q (w 0x660008003051a 0x8ac0ed86a504d9 0x199c4a5833b0066 0x2aec153862b0c5a) (w 0xac2d8837d084e 0x3c13880070022 0x7e00b80010006 0x7c0d883d90795)) (q (w 0x4001800f000e 0x540064017802e 0x3600080030312 0x400182710079) (w 0x1c007800d002e 0x11fc00587bc801f 0x1dec21982ff08ea 0xac3d881f90f4e))))) (q (q (q (q (w 0xc00780070022 0x112c3de400b8002 0xd8c3d887a70ef6 0x1c008802b0032) (w 0x3c160800b001e 0x3c00381f90016 0x1ec2005c0010006 0x4007800701a2)) (q (w 0x3c167400b8016 0x1e003800b065e 0xf8c221810b0061 0x2440008c1b1332) (w 0x1c048400b800e 0xc644cc83f2801f 0xc0fb89d7001e 0x8dc0ea40158002))) (q (q (w 0x7a408582eb07ba 0x418c8c1b1332 0xc00589cd0122 0x5600380150002) (w 0x91a00bc661005d 0x21c188401f86aa 0x230c233831706aa 0x5340008003000e)) (q (w 0x18cc00f80088043 0x12400386d30d96 0x41c17e81ae8013 0x7e657882d115a) (w 0x2164258816d121d 0x18aa012c85b102e 0x20c4888355048e 0x82014c0071302)))) (q (q (q (w 0x1c0048029003e 0x124012814d0092 0xaac1108bc48013 0x1c0c9809103da) (w 0x2cc200fc0010006 0x1ad43698c29093a 0xf5c083819f002e 0x20bc41c884303ba)) (q (w 0xc0038837102a 0x2fa200bc0490002 0x8600380910512 0xffc2a983b71169) (w 0x8400d81ad084e 0x1c00080030012 0x5c0a6801f0092 0x9c44a4009802a))) (q (q (w 0x2bc2a988c71136 0x224c44c8107121e 0x24426881f1312 0x7c00a8049002e) (w 0x5600380d48013 0x7b40eb40098012 0x4bc001815d04d6 0x5e004800113b6)) (q (w 0x4c193819d07fd 0x244ed8017003a 0xd02004c00701aa 0x1efa005c0070016) (w 0x2c1c6805d0042 0x1c00080030682 0x1ef423f87a70f52 0x2e00487b10092)))))) (q (q (q (q (w 0x2c4ed801d0681 0x2600a8009000e 0x2e0d883d90121 0x64010831f1441) (w 0x7c000800300c2 0x50421340138012 0x7c024801b0a86 0xc0400480110026)) (q (w 0x1c0058013003e 0x2e00480010006 0xfc45f480550f7d 0x1ae44c2828d094e) (w 0x1b2436583410c0a 0x11fc25984d10da6 0x7e43de877b1b12 0xc00587b10f4e))) (q (q (w 0x3400380490002 0x2600380d50012 0x642005c007069d 0x26bc1bc80db0bbe) (w 0x15140ea83e70402 0x8d42bd80a10836 0x2c03780070752 0xc003808b001e)) (q (w 0x3600f80090002 0x15ec050815307cd 0x2c037808b0752 0x2400f800d001e) (w 0x2e0008003000e 0x3600082a3001d 0x8640c8817b0265 0x26b44fd80db019a)))) (q (w 0x3cc0ea8201173a 0x1418f82850596 0x1c00f806f001e 0x2c00680230022) (w 0x80030012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h45 h55 h59 h61 h86 h90 h95 h103 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u109 := (R u45 Z2276 45)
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
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4021,(R u1 Z11 1),(R u1 Z11 1)⟩,Z967,(R u34 Z1912 34),Z3335⟩,⟨⟨Z288,(R Z4116 u107 107),Z288,Z288⟩,Z1200,Z2230,Z3620⟩,⟨Z528,Z1403,Z2636,Z3840⟩,⟨(R (R Z747 u31 31) u47 47),Z1623,Z2946,Z3943⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),(R u40 Z2025 40),Z3437⟩,⟨⟨(R u103 Z345 103),Z4145,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1235,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3690⟩,⟨Z596,Z1438,Z2690,Z3874⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),Z2992,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z2117,Z3498⟩,⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),Z2374,Z3741⟩,⟨(R u45 Z627 45),Z1481,Z2753,Z3905⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R Z3097 u64 64),Z3981⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4085 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1161,(R u98 Z2157 98),Z3579⟩,⟨(R Z483 u2 2),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨Z697,Z1515,(R u55 (R u40 Z2865 40) 55),Z3924⟩,⟨Z935,(R u40 (R u34 Z1812 34) 40),Z3223,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4027,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R u34 Z1922 34),Z3351⟩,⟨⟨Z302,(R Z4121 u107 107),Z302,Z302⟩,Z1215,Z2235,Z3637⟩,⟨Z532,Z1411,(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u40 Z2031 40),Z3460⟩,⟨⟨Z374,Z4149,Z374,Z374⟩,Z1251,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3706⟩,⟨Z604,(R Z1443 u90 90),Z2695,Z3879⟩,⟨Z795,(R u98 (R u65 Z1695 65) 98),Z3012,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4066,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1094 18),(R u34 Z2126 34),Z3525⟩,⟨(R u1 Z426 1),(R u18 Z1302 18),(R (R Z2378 u109 109) u112 112),Z3758⟩,⟨Z632,(R (R Z1497 u95 95) u125 125),(R u117 Z2781 117),Z3911⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R (R Z3118 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4090,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3593⟩,⟨(R (R Z509 u66 66) u90 90),Z1381,(R u98 (R u82 Z2587 82) 98),Z3813⟩,⟨Z705,Z1525,(R u40 Z2878 40),(R Z3929 u107 107)⟩,⟨Z948,(R u98 Z1828 98),(R (R Z3227 u125 125) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1948 98),Z3385⟩,⟨⟨Z317,(R Z4134 u112 112),Z317,Z317⟩,Z1225,Z2242,Z3644⟩,⟨(R (R Z561 u79 79) u107 107),Z1418,Z2664,Z3859⟩,⟨Z781,(R (R Z1654 u95 95) u128 128),Z2968,Z3953⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1046 u53 53),(R u45 Z2070 45),Z3465⟩,⟨⟨(R Z403 u104 104),Z4154,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1273,(R u45 Z2332 45),Z3721⟩,⟨Z614,Z1452,(R u117 Z2732 117),(R Z3897 u79 79)⟩,⟨Z815,(R u34 Z1719 34),(R Z3017 u90 90),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R u55 Z1136 55),(R u34 Z2134 34),Z3553⟩,⟨(R u65 Z441 65),(R u18 Z1308 18),(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z650,Z1502,(R Z2805 u86 86),Z3916⟩,⟨(R u18 Z894 18),(R u103 Z1778 103),Z3177,Z3989⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4096,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1184,(R (R Z2195 u47 47) u59 59),Z3602⟩,⟨Z516,(R (R Z1393 u95 95) u123 123),(R u55 Z2601 55),Z3820⟩,⟨Z718,Z1542,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3934⟩,⟨Z952,Z1852,Z3319,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z999 82),(R u103 Z1997 103),Z3417⟩,⟨⟨Z332,(R Z4139 u112 112),Z332,Z332⟩,(R Z1229 u86 86),(R (R Z2270 u107 107) u112 112),Z3663⟩,⟨Z588,Z1428,Z2679,Z3864⟩,⟨Z785,Z1659,Z2978,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1069 117),Z2100,Z3491⟩,⟨⟨(R u1 Z408 1),Z4162,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1282 u90 90),Z2343,Z3733⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3901⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1732 98),(R (R Z3093 u59 59) u64 64),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z194,Z4077,Z194,Z194⟩,(R u55 Z1148 55),(R u98 Z2148 98),Z3572⟩,⟨(R u65 Z449 65),Z1349,Z2538,Z3769⟩,⟨Z671,Z1509,(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3920⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z1799,(R (R Z3200 u61 61) u64 64),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,Z2226,Z3615⟩,⟨Z521,Z1399,(R Z2618 u59 59),Z3830⟩,⟨Z722,(R (R Z1552 u86 86) u90 90),(R (R Z2933 u59 59) u61 61),Z3939⟩,⟨Z962,Z1905,Z3325,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4023 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,Z970,(R u40 (R u34 Z1916 34) 40),Z3337⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z4117 u107 107),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1202,Z2231,Z3632⟩,⟨Z529,Z1404,(R (R Z2641 u119 119) u123 123),Z3841⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2947,Z3944⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1010 82),(R u40 Z2026 40),Z3439⟩,⟨⟨(R Z347 u79 79),Z4146,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1236,(R (R u45 Z2298 45) u47 47),Z3691⟩,⟨Z597,Z1439,Z2691,Z3875⟩,⟨Z791,(R u98 (R u65 Z1689 65) 98),Z2994,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u18 Z1088 18),(R u34 Z2119 34),Z3505⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1296 18),Z2375,Z3745⟩,⟨(R u45 Z628 45),Z1490,Z2767,(R Z3907 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z3111,Z3982⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4086 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1167,(R u98 Z2158 98),Z3582⟩,⟨(R Z484 u2 2),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨Z698,Z1516,(R u55 Z2866 55),Z3925⟩,⟨Z938,(R u34 Z1813 34),(R (R Z3224 u125 125) u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u98 Z1936 98),Z3355⟩,⟨⟨Z305,(R Z4122 u107 107),Z305,Z305⟩,Z1216,Z2236,Z3639⟩,⟨Z541,Z1412,(R (R Z2646 u119 119) u123 123),Z3849⟩,⟨Z778,Z1643,(R (R Z2964 u123 123) u125 125),Z3948⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u40 (R Z2034 u39 39) 40),Z3462⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,Z1256,Z2329,Z3716⟩,⟨Z610,(R Z1444 u90 90),Z2696,Z3881⟩,⟨Z796,(R u34 Z1714 34),(R Z3013 u90 90),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4068 u107 107),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1129,(R u34 Z2128 34),Z3539⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),(R (R Z2379 u109 109) u112 112),Z3759⟩,⟨(R u45 Z633 45),(R (R Z1499 u95 95) u125 125),(R u117 Z2782 117),Z3912⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,(R (R Z3119 u123 123) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4091,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1180 u95 95) u119 119),Z2174,Z3594⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1389 u95 95) u123 123),Z2594,Z3816⟩,⟨Z710,Z1529,Z2898,(R Z3931 u112 112)⟩,⟨Z949,(R u98 Z1839 98),(R Z3229 u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4033,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z986 18),(R u98 Z1949 98),Z3392⟩,⟨⟨(R Z323 u39 39),(R Z4135 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1226,Z2247,Z3649⟩,⟨(R (R Z563 u79 79) u107 107),Z1425,Z2665,Z3860⟩,⟨Z782,(R (R Z1655 u95 95) u128 128),Z2971,Z3954⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4052,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,(R u45 Z2076 45),Z3467⟩,⟨⟨(R Z404 u104 104),Z4155,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1274,(R u45 Z2333 45),Z3722⟩,⟨Z615,Z1455,(R u117 Z2733 117),Z3898⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),Z3071,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,(R u55 Z1139 55),(R u34 Z2135 34),Z3559⟩,⟨(R u65 Z443 65),Z1341,Z2488,Z3764⟩,⟨Z652,Z1503,(R u63 (R u55 Z2811 55) 63),Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1779 103),Z3196,Z3990⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4097,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1187,(R (R Z2196 u47 47) u59 59),Z3603⟩,⟨Z517,Z1394,Z2604,Z3821⟩,⟨Z719,(R (R Z1547 u86 86) u90 90),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3936⟩,⟨Z953,(R (R Z1875 u39 39) u53 53),Z3321,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4037,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),(R u111 (R u103 Z1999 103) 111),Z3420⟩,⟨⟨(R u103 Z333 103),(R Z4140 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,(R Z1230 u86 86),(R (R Z2271 u107 107) u112 112),Z3665⟩,⟨Z590,Z1429,Z2680,Z3866⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),Z2989,Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1070 u86 86),(R (R Z2111 u107 107) u109 109),Z3493⟩,⟨⟨(R u1 Z411 1),Z4163,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1285 u90 90),Z2345,Z3735⟩,⟨Z619,(R (R Z1473 u31 31) u61 61),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3902⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1735 98),(R (R Z3094 u59 59) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4078,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1150 u31 31),(R u98 Z2151 98),Z3574⟩,⟨(R u65 Z450 65),(R Z1362 u31 31),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨Z681,Z1510,Z2859,Z3921⟩,⟨Z917,(R u40 (R u34 Z1800 34) 40),(R (R Z3201 u61 61) u64 64),(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z244,Z4101,Z244,Z244⟩,Z1196,Z2227,Z3616⟩,⟨Z522,Z1400,Z2623,Z3833⟩,⟨Z723,Z1606,(R (R Z2934 u59 59) u61 61),(R Z3940 u79 79)⟩,⟨Z963,(R u40 (R u34 Z1906 34) 40),Z3327,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4025 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z971 18),(R u40 (R u34 Z1917 34) 40),Z3339⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z4118 u107 107),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1213,Z2232,Z3633⟩,⟨Z530,Z1406,(R (R Z2642 u119 119) u123 123),Z3842⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u40 Z2028 40),Z3452⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,Z1247,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3694⟩,⟨Z598,Z1440,Z2692,Z3876⟩,⟨Z792,(R u98 (R u65 Z1692 65) 98),Z2997,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z158,Z4064,Z158,Z158⟩,(R u18 Z1089 18),(R u34 Z2122 34),Z3521⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),(R (R Z2376 u109 109) u112 112),Z3746⟩,⟨Z630,(R (R Z1495 u95 95) u125 125),Z2768,(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z3113,Z3983⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4087,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3589⟩,⟨Z486,Z1369,(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨Z700,Z1519,(R u55 (R u40 Z2869 40) 55),Z3926⟩,⟨Z940,(R u34 Z1815 34),(R (R Z3225 u125 125) u128 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),(R u98 Z1937 98),Z3357⟩,⟨⟨Z308,(R Z4123 u107 107),Z308,Z308⟩,Z1217,Z2240,Z3641⟩,⟨Z546,Z1413,Z2647,Z3854⟩,⟨Z779,Z1646,Z2965,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z2064,Z3463⟩,⟨⟨(R Z401 u104 104),Z4151,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1259,(R u45 Z2330 45),Z3718⟩,⟨Z611,(R Z1446 u90 90),Z2697,Z3895⟩,⟨Z797,(R u34 Z1715 34),(R Z3015 u90 90),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z172,(R Z4070 u112 112),Z172,Z172⟩,(R u55 Z1133 55),(R u34 Z2131 34),Z3540⟩,⟨(R u65 Z437 65),(R u18 Z1305 18),(R u40 Z2446 40),Z3760⟩,⟨(R u45 Z634 45),Z1500,(R u117 Z2787 117),Z3914⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,(R (R Z3120 u123 123) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3595⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R u55 Z2595 55),Z3817⟩,⟨Z713,Z1530,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3932⟩,⟨Z950,(R u98 Z1840 98),Z3317,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4034,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),(R u98 Z1950 98),Z3395⟩,⟨⟨Z329,(R Z4137 u112 112),Z329,Z329⟩,Z1227,Z2265,Z3651⟩,⟨(R (R Z564 u79 79) u107 107),Z1426,Z2670,Z3861⟩,⟨Z783,(R (R Z1656 u95 95) u128 128),Z2972,Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4054 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 Z1064 117),(R u45 Z2077 45),Z3488⟩,⟨⟨(R Z405 u104 104),Z4156,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1277,(R u45 Z2339 45),Z3724⟩,⟨Z616,(R (R Z1469 u31 31) u61 61),(R u117 Z2736 117),Z3899⟩,⟨Z820,(R u98 Z1730 98),Z3087,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4075,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u55 Z1142 55),(R u34 Z2137 34),Z3560⟩,⟨(R u65 Z446 65),Z1343,(R Z2511 u53 53),Z3765⟩,⟨(R (R Z666 u79 79) u109 109),Z1504,(R u63 (R u55 Z2815 55) 63),Z3918⟩,⟨(R u82 Z901 82),(R u103 Z1791 103),(R (R Z3198 u61 61) u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4098,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,Z2223,Z3613⟩,⟨Z518,Z1395,(R u55 Z2606 55),Z3823⟩,⟨Z720,(R (R Z1548 u86 86) u90 90),Z2912,Z3937⟩,⟨Z960,(R u117 (R u103 Z1881 103) 117),Z3323,Z4015⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4039 u107 107),Z88,Z88⟩,(R u82 Z1007 82),(R u111 (R u103 Z2002 103) 111),Z3432⟩,⟨⟨(R u103 Z336 103),Z4141,(R u103 Z336 103),(R u103 Z336 103)⟩,(R Z1231 u86 86),(R u45 Z2283 45),Z3666⟩,⟨Z591,Z1430,Z2681,Z3868⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),Z2990,Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R (R Z2112 u107 107) u109 109),Z3495⟩,⟨⟨(R u1 Z414 1),Z4164,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1286 u90 90),Z2348,Z3737⟩,⟨Z621,Z1478,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3903⟩,⟨Z830,(R u98 Z1736 98),(R Z3095 u59 59),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4081 u107 107),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1156,(R u98 Z2152 98),Z3575⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨Z694,Z1513,(R u55 (R u40 Z2862 40) 55),Z3922⟩,⟨Z922,(R u40 (R u34 Z1810 34) 40),(R Z3203 u64 64),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z275,Z4102,Z275,Z275⟩,Z1197,Z2228,Z3618⟩,⟨Z524,Z1401,Z2624,Z3835⟩,⟨Z735,Z1617,(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨Z964,(R u34 Z1910 34),Z3328,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4026,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u40 (R u34 Z1918 34) 40),Z3341⟩,⟨⟨Z300,(R Z4120 u107 107),Z300,Z300⟩,Z1214,Z2233,Z3635⟩,⟨Z531,Z1407,(R Z2643 u119 119),Z3847⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z3946⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u40 Z2029 40),Z3456⟩,⟨⟨(R u40 Z363 40),Z4148,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1248,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3697⟩,⟨Z603,(R Z1442 u90 90),Z2693,Z3878⟩,⟨Z793,(R u98 (R u65 Z1694 65) 98),Z3003,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,(R u18 Z1093 18),(R u34 Z2125 34),Z3524⟩,⟨(R u1 Z424 1),(R u18 Z1299 18),(R (R Z2377 u109 109) u112 112),Z3756⟩,⟨(R u45 Z631 45),(R (R Z1496 u95 95) u125 125),(R Z2776 u53 53),Z3910⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),Z3117,Z3984⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4089,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3591⟩,⟨Z498,Z1370,(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨Z701,Z1520,Z2872,Z3927⟩,⟨Z941,(R u98 Z1827 98),(R (R Z3226 u125 125) u128 128),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),(R u98 Z1938 98),Z3384⟩,⟨⟨Z314,(R Z4133 u112 112),Z314,Z314⟩,Z1218,Z2241,Z3642⟩,⟨(R (R Z560 u79 79) u107 107),Z1414,Z2652,Z3858⟩,⟨Z780,(R Z1653 u95 95),Z2966,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u45 Z2065 45),Z3464⟩,⟨⟨(R Z402 u104 104),Z4152,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1260,(R u45 Z2331 45),Z3719⟩,⟨Z612,Z1447,Z2699,Z3896⟩,⟨Z814,(R u34 Z1716 34),(R Z3016 u90 90),(R (R Z3970 u79 79) u107 107)⟩⟩,⟨⟨⟨Z175,Z4071,Z175,Z175⟩,Z1135,(R u34 Z2132 34),Z3543⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),(R u40 Z2450 40),Z3762⟩,⟨(R u45 Z638 45),Z1501,Z2793,Z3915⟩,⟨(R u18 Z891 18),(R Z1769 u39 39),(R (R Z3122 u123 123) u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4095,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,(R (R Z2193 u47 47) u59 59),Z3596⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),(R u55 Z2600 55),Z3818⟩,⟨Z717,Z1536,(R (R Z2907 u119 119) u128 128),Z3933⟩,⟨Z951,(R u98 Z1841 98),Z3318,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R u111 (R u103 Z1995 103) 111),Z3412⟩,⟨⟨(R u103 Z330 103),(R Z4138 u112 112),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1228,Z2269,Z3661⟩,⟨Z565,Z1427,Z2678,Z3863⟩,⟨Z784,(R (R Z1657 u95 95) u128 128),Z2977,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1065 117),Z2088,Z3489⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,Z1280,Z2341,Z3730⟩,⟨Z617,(R (R Z1470 u31 31) u61 61),(R u117 Z2745 117),Z3900⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1731 98),(R (R Z3092 u59 59) u64 64),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4076,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u55 Z1145 55),(R u98 Z2145 98),Z3561⟩,⟨(R u65 Z447 65),Z1344,(R u117 Z2525 117),Z3767⟩,⟨(R (R Z670 u79 79) u109 109),Z1507,(R u63 (R u55 Z2824 55) 63),(R Z3919 u79 79)⟩,⟨(R u82 Z909 82),(R Z1796 u107 107),(R (R Z3199 u61 61) u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,Z2224,Z3614⟩,⟨Z519,Z1398,(R u55 Z2613 55),Z3824⟩,⟨Z721,(R (R Z1551 u86 86) u90 90),Z2922,Z3938⟩,⟨Z961,(R u117 (R u103 Z1894 103) 117),Z3324,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4041 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1008 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3434⟩,⟨⟨(R u103 Z342 103),Z4142,(R u103 Z342 103),(R u103 Z342 103)⟩,(R Z1234 u86 86),(R u45 Z2285 45),Z3670⟩,⟨Z595,Z1437,Z2682,Z3873⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2991,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R (R Z2116 u107 107) u109 109),Z3496⟩,⟨⟨(R u1 Z415 1),Z4165,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1290 18),Z2355,Z3739⟩,⟨(R u45 Z622 45),Z1479,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3904⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R (R Z3096 u59 59) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4082 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1158,(R u98 Z2154 98),Z3578⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨Z695,Z1514,(R u55 Z2863 55),Z3923⟩,⟨Z934,(R u40 (R u34 Z1811 34) 40),Z3221,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z282,(R (R Z4115 u107 107) u112 112),Z282,Z282⟩,Z1199,Z2229,Z3619⟩,⟨Z525,Z1402,Z2630,Z3837⟩,⟨(R Z746 u47 47),Z1620,(R (R Z2938 u59 59) u61 61),Z3942⟩,⟨Z966,(R u34 Z1911 34),Z3333,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
