import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (lf 90119) (lf 133603213631667) (lf 14832803997) (lf 3211625)) (node (lf 1812111379) (lf 846779546229620890) (lf 130857723248842) (lf 131951596797976)) (node (lf 51131384569883) (lf 14564270279) (lf 1693419988130267224) (lf 16644333688)) (node (lf 88859811120682653817520134) (lf 1540278906820018198) (lf 3244331) (lf 16644595832))) (node (node (lf 2617319431) (lf 1396146674501730326) (lf 123709890961569) (lf 3424633)) (node (lf 1237015) (lf 139101174472861) (lf 16175194343) (lf 15369207836)) (node (lf 18144022470673) (lf 14832738445) (lf 8389500989) (lf 123157516910646)) (node (lf 102816082649227) (lf 53332287234073) (lf 3359035) (lf 131955757547606))) (node (node (lf 110510650499207) (lf 31339772715033) (lf 1908965) (lf 10939924496)) (node (lf 118209782145159) (lf 581699) (lf 132506990739632) (lf 827422)) (node (lf 53328528744465) (lf 1728595) (lf 3227907) (lf 131953878499386)) (node (lf 1360113478899384334) (lf 136904298930329) (lf 3342661) (lf 16643981413))) (node (node (lf 17043571204103) (lf 136352328261784) (lf 108807751456828358694338600) (lf 138548129792016)) (node (lf 17044376608787) (lf 1876173) (lf 68727597867123) (lf 1597603)) (node (lf 352291) (lf 5973385237) (lf 3391773) (lf 639043)) (node (lf 62126769446953) (lf 122060556353690) (lf 3293533) (lf 62126769446953)))) (node (node (node (lf 1138823) (lf 1089971177395601554) (lf 139103322218709) (lf 3309933)) (node (lf 3422773267) (lf 35738222026797) (lf 130857051963562) (lf 10469228572)) (node (lf 121508719763613) (lf 1044953874296258696) (lf 136905574121688) (lf 105564793733166)) (node (lf 127005875298439) (lf 999917878962077846) (lf 3506479) (lf 15033172046))) (node (node (lf 2617434119) (lf 101167352135846) (lf 123709958062240) (lf 3187075)) (node (lf 47832447000599) (lf 35738222010417) (lf 16040911023) (lf 136349911810076)) (node (lf 35736342749209) (lf 6510207053) (lf 14020088509751603462204) (lf 131953610063926)) (node (lf 837765199679471754) (lf 119311441764505) (lf 3375425) (lf 15369764960))) (node (node (lf 2885804043) (lf 66524816023605) (lf 57731273252903) (lf 105562780467216)) (node (lf 963870385950048390) (lf 1630403) (lf 7852679219) (lf 16241279006)) (node (lf 123705863938201) (lf 12470512450370236071954) (lf 3326211) (lf 12885450816)) (node (lf 1071953480082833550) (lf 9150593986187708924056) (lf 3457359) (lf 131956831289446))) (node (node (lf 25840603750411) (lf 4094124059) (lf 136904835915977) (lf 10939990040)) (node (lf 32437673615371) (lf 56630687948871) (lf 112434528969722038816768052) (lf 14362632278)) (node (lf 1400995) (lf 14564368595) (lf 3473695) (lf 15033172035)) (node (lf 132503030849681) (lf 1810525) (lf 3490145) (lf 132503030849681)))) (node (node (node (lf 1204363) (lf 7852171315) (lf 139103053717661) (lf 3457393)) (node (lf 10403111059) (lf 68723839311925) (lf 13429734148748914294828) (lf 102265050841116)) (node (lf 17044242358287) (lf 1663115) (lf 1024115) (lf 15369355310)) (node (lf 1035927981061849222) (lf 48934106603545) (lf 3309875) (lf 16107044942))) (node (node (lf 10134610055) (lf 100617260679318) (lf 16309346531) (lf 3342715)) (node (lf 47830836371463) (lf 1441187618644951072) (lf 1657386792527921200) (lf 12214255646)) (node (lf 53330676293663) (lf 6510206993) (lf 139104597410012) (lf 12482797626)) (node (lf 3288702989) (lf 136903762043081) (lf 3506497) (lf 136354475212896))) (node (node (lf 10403045515) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 101715631349911) (lf 11953940565911115726914) (lf 134706483716307) (lf 12214255651)) (node (lf 123705863905425) (lf 16309215443) (lf 3514795) (lf 123158187999296)) (node (lf 26941189365777) (lf 14832787659) (lf 3293523) (lf 133057014022256))) (node (node (lf 43433863667727) (lf 11584825526706189451290) (lf 16040960203) (lf 10201096216)) (node (lf 102814874558603) (lf 127008023044231) (lf 139104664576213) (lf 1876131)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 3195173) (lf 1876163)) (node (lf 32439284441139) (lf 53332555702301) (lf 3228003) (lf 32439284441139)))) (node (node (node (lf 1597587) (lf 7852236853) (lf 15101321431) (lf 3309941)) (node (lf 14161240211) (lf 95509714816837451367415836) (lf 16980484301) (lf 10469621788)) (node (lf 1288047087694561294) (lf 630797) (lf 2072701) (lf 12214362166)) (node (lf 7046897705) (lf 66526426882073) (lf 3473719) (lf 123159664394326))) (node (node (lf 13355901063) (lf 66524279136309) (lf 860261) (lf 83572547584016)) (node (lf 100615582834823) (lf 106115490054304) (lf 132507124990184) (lf 1597470)) (node (lf 35736342732817) (lf 7584096329) (lf 1139544861982818492) (lf 123157785346106)) (node (lf 26941189316623) (lf 123709622493337) (lf 3195205) (lf 16107044965))) (node (node (lf 112159850864778) (lf 136902151184537) (lf 1071983720075411622) (lf 126453501706256)) (node (lf 6789122479188201341064) (lf 1679561) (lf 134156727894194) (lf 12885426211)) (node (lf 1008911880453062808) (lf 8929188018558074372242) (lf 3490073) (lf 131954281152576)) (node (lf 35737416622097) (lf 14967005339) (lf 3473751) (lf 138554706460786))) (node (node (lf 3288473615) (lf 102816351084699) (lf 16040878283) (lf 123155503644696)) (node (lf 12550627467) (lf 729161) (lf 1135041812513980628) (lf 16107462768)) (node (lf 56628540153895) (lf 1761367) (lf 3326245) (lf 16107724912)) (node (lf 63225610002451) (lf 15101305037) (lf 3424615) (lf 63225610002451))))) (node (node (node (node (lf 155659) (lf 133602945163411) (lf 16980353229) (lf 3309929)) (node (lf 3422724115) (lf 102816283967642) (lf 130857723248810) (lf 133051108442136)) (node (lf 85837127663781805736280084) (lf 15638012103) (lf 1693419988130267192) (lf 16912449571)) (node (lf 100617059360903) (lf 999917878962176198) (lf 3359023) (lf 16912449603))) (node (node (lf 4764803079) (lf 1396146124410372118) (lf 123709958095064) (lf 3449251)) (node (lf 17044108140563) (lf 105565801365660) (lf 16175194287) (lf 126454307012636)) (node (lf 35736342749213) (lf 15906480269) (lf 8389369917) (lf 12214640694)) (node (lf 12550791339) (lf 66526963769369) (lf 3391803) (lf 133055269191766))) (node (node (lf 110511187435657) (lf 66524279136297) (lf 1941733) (lf 95667175669776)) (node (lf 819738705199775878) (lf 614467) (lf 1990771) (lf 1875998)) (node (lf 53330676293657) (lf 63227757764691) (lf 3260675) (lf 133053390143546)) (node (lf 1360112928808026126) (lf 136903761928345) (lf 3162443) (lf 16644874360))) (node (node (lf 25840603766799) (lf 1531963) (lf 108807751488355205353373736) (lf 85772107743256)) (node (lf 17044376608779) (lf 1876181) (lf 66528306159701) (lf 639011)) (node (lf 417827) (lf 7852499029) (lf 3359007) (lf 1597518)) (node (lf 62126769446929) (lf 122060556288154) (lf 3318163) (lf 62126769446929)))) (node (node (node (lf 1204359) (lf 1089973376418857106) (lf 139103322218701) (lf 3285391)) (node (lf 5570256915) (lf 35738222026781) (lf 1941613) (lf 10469269532)) (node (lf 8117414157133615939732) (lf 1663051) (lf 136905574121656) (lf 11677491246)) (node (lf 819750800901554310) (lf 999917328870719638) (lf 3522863) (lf 827470))) (node (node (lf 10134560903) (lf 101167352135830) (lf 123709823844512) (lf 3219847)) (node (lf 30238650327059) (lf 1441187618913452080) (lf 1974385) (lf 138548935098396)) (node (lf 53328528793625) (lf 6510207049) (lf 139104664527037) (lf 136351656640566)) (node (lf 3288703019) (lf 123709622509769) (lf 3408193) (lf 126458870415456))) (node (node (lf 2885902347) (lf 66524816023593) (lf 1612345848116297798) (lf 9664225296)) (node (lf 1253401) (lf 1663171) (lf 7718330419) (lf 16643981342)) (node (lf 123705863938193) (lf 14430150867) (lf 3350935) (lf 13087801408)) (node (lf 1071952929991475342) (lf 14967087315) (lf 3490127) (lf 133056342933606))) (node (node (lf 43432789794827) (lf 3959840811) (lf 136905372803273) (lf 100065759117336)) (node (lf 10404224881745549475850) (lf 127008023060679) (lf 112434676543674628493180980) (lf 15033720928)) (node (lf 1466531) (lf 14832804051) (lf 3490079) (lf 15033983072)) (node (lf 132504104607889) (lf 68725987057749) (lf 3514795) (lf 132504104607889)))) (node (node (node (lf 1335435) (lf 4094107701) (lf 139103053652125) (lf 3482023)) (node (lf 12013723795) (lf 35738221912093) (lf 13429788191944442740780) (lf 105563585773596)) (node (lf 10551681742394114621454) (lf 630859) (lf 1024059) (lf 131953073193006)) (node (lf 3825541159) (lf 53332287348809) (lf 3326259) (lf 16241279054))) (node (node (lf 11208351879) (lf 1515577) (lf 8929260084949279064226) (lf 3391869)) (node (lf 47832447049751) (lf 106115557171377) (lf 132507192107185) (lf 12482723870)) (node (lf 18143888220177) (lf 7583948817) (lf 139104597409980) (lf 13087752250)) (node (lf 7315267629) (lf 119311441666201) (lf 3522881) (lf 138553498501216))) (node (node (lf 11476885643) (lf 106115288719513) (lf 1071984270166999238) (lf 123154966773776)) (node (lf 119307817394327) (lf 1646787) (lf 134706483585203) (lf 12215148598)) (node (lf 123708011454617) (lf 14430134419) (lf 3547567) (lf 12885729344)) (node (lf 62125695688749) (lf 14832787611) (lf 3342675) (lf 136355548954736))) (node (node (lf 96216999387275) (lf 103916399648939) (lf 16040960171) (lf 13087473688)) (node (lf 10537361547) (lf 963880284776317062) (lf 139104933028053) (lf 15435874339)) (node (lf 1867938) (lf 16443449557) (lf 3227941) (lf 15435874371)) (node (lf 63225610018867) (lf 68725987057693) (lf 3260771) (lf 63225610018867)))) (node (node (node (lf 873787397950750854) (lf 1499191) (lf 1827031) (lf 3342709)) (node (lf 14161436819) (lf 106115557187741) (lf 139104396091597) (lf 117658213859356)) (node (lf 1288046537603203086) (lf 14832738507) (lf 8389566557) (lf 13087719478)) (node (lf 1400875) (lf 66526963769429) (lf 3506487) (lf 14362124374))) (node (node (lf 13356032135) (lf 35737953558569) (lf 893029) (lf 85771570872336)) (node (lf 118207768879239) (lf 106115489988768) (lf 1085498367919587504) (lf 639006)) (node (lf 53328528777233) (lf 6510157841) (lf 1958111) (lf 12483076154)) (node (lf 11142049619144025096206) (lf 136903762026649) (lf 3227973) (lf 16108003440))) (node (node (lf 112160656171146) (lf 105565532897432) (lf 1908841) (lf 131951059927056)) (node (lf 7969714099905612644488) (lf 1745097) (lf 134156727763122) (lf 12886237248)) (node (lf 1008911880453062800) (lf 1744981) (lf 3522841) (lf 133053792796736)) (node (lf 62126769446959) (lf 14966939803) (lf 3490135) (lf 138555109113976))) (node (node (lf 97317584773263) (lf 103366643826858) (lf 16040878251) (lf 10201374744)) (node (lf 837755303000948874) (lf 860233) (lf 1135043461982748884) (lf 16241279011)) (node (lf 30239724199943) (lf 1540279456911474758) (lf 3162407) (lf 16241279043)) (node (lf 92487031301390908245950482) (lf 16980386013) (lf 3457383) (lf 92487031301390908245950482))))) (node (node (node (node (lf 286739) (lf 133603213598867) (lf 14832738461) (lf 3342697)) (node (lf 1812127763) (lf 1548349) (lf 130857723052202) (lf 136349643374616)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 1693419988130136120) (lf 16912769148)) (node (lf 127005875364007) (lf 8191327264458147414166) (lf 3440943) (lf 16913031292))) (node (node (lf 2617368583) (lf 101717107957911) (lf 1013431976714764448) (lf 3506553)) (node (lf 30238650343447) (lf 138551351550108) (lf 1958119) (lf 131951865233436)) (node (lf 53328528793629) (lf 5302181903) (lf 68727329366077) (lf 15369420854)) (node (lf 11745452171) (lf 123709622509781) (lf 3277117) (lf 136353804124246))) (node (node (lf 1006739467) (lf 66524279136281) (lf 2007269) (lf 100065222246416)) (node (lf 963853893275631750) (lf 680003) (lf 7852679267) (lf 15435874334)) (node (lf 88521223381137) (lf 47834460741651) (lf 3285391) (lf 136351925076026)) (node (lf 1071953480082866342) (lf 8265118743802991411352) (lf 3244363) (lf 16912449637))) (node (node (lf 43432789811215) (lf 4094124083) (lf 136905372803303) (lf 10200793112)) (node (lf 32437673631771) (lf 1026937276964864194) (lf 68727597867093) (lf 1335374)) (node (lf 811043) (lf 6241820693) (lf 3408159) (lf 14362001475)) (node (lf 106114751783057) (lf 120960373571738) (lf 3375457) (lf 106114751783057)))) (node (node (node (lf 1335431) (lf 3825639475) (lf 123709890863261) (lf 3375473)) (node (lf 5570453523) (lf 68723839311931) (lf 68727060930637) (lf 10940022812)) (node (lf 8117414155484147122316) (lf 1486229663507824650) (lf 136905573990584) (lf 13087653934)) (node (lf 1035927981531652258) (lf 1777753) (lf 3162419) (lf 1876046))) (node (node (lf 11208302727) (lf 828762948696850582) (lf 1859683) (lf 3244411)) (node (lf 47830836371475) (lf 1441187618913452064) (lf 7584194609) (lf 286750)) (node (lf 35736342749201) (lf 7583948873) (lf 139104664395965) (lf 138550679928886)) (node (lf 4094009387) (lf 136904298930391) (lf 3440961) (lf 131956428636256))) (node (node (lf 5033385995) (lf 66524816023577) (lf 1612345848116297766) (lf 13087408144)) (node (lf 84628054252200188107210772) (lf 1728707) (lf 7718199347) (lf 16912449566)) (node (lf 123708011454621) (lf 133605092925651) (lf 3449251) (lf 12885540928)) (node (lf 1450033) (lf 14967087307) (lf 3539279) (lf 136354877866086))) (node (node (lf 25840603750407) (lf 3959840795) (lf 1080992019110461640) (lf 102264782405656)) (node (lf 102814874558611) (lf 118210990497927) (lf 139104933028083) (lf 1876003)) (node (lf 1859747) (lf 16443416787) (lf 3522847) (lf 1876035)) (node (lf 105564995960976) (lf 53332555767837) (lf 3539297) (lf 105564995960976)))) (node (node (node (lf 1597579) (lf 3825639445) (lf 9298167940976408625308) (lf 3539313)) (node (lf 14161207443) (lf 68723839311917) (lf 16980517101) (lf 10469531676)) (node (lf 1288047087694594070) (lf 761933) (lf 942139) (lf 102266795671606)) (node (lf 3825606697) (lf 66526963769431) (lf 3359031) (lf 16643981390))) (node (node (lf 13355835527) (lf 35737953558581) (lf 1876069) (lf 3416479)) (node (lf 100615582834835) (lf 106115557105825) (lf 132507192074417) (lf 12885426206)) (node (lf 35736342732825) (lf 7584096333) (lf 139104597278908) (lf 12482887738)) (node (lf 7315365933) (lf 136903762043033) (lf 3547567) (lf 15435874405))) (node (node (lf 13624369291) (lf 136902151184567) (lf 1071984270166999206) (lf 9664503824)) (node (lf 101715631349909) (lf 1679555) (lf 133605898215603) (lf 12482723875)) (node (lf 123708011454609) (lf 133605092909203) (lf 3383707) (lf 15369502784)) (node (lf 35737416622121) (lf 14832722075) (lf 3359063) (lf 138554572243056))) (node (node (lf 96216999387271) (lf 103916399648923) (lf 15906660555) (lf 10201186328)) (node (lf 12550643867) (lf 1035937878814244998) (lf 1135043461982863588) (lf 15436374118)) (node (lf 1368103) (lf 14564368533) (lf 3260709) (lf 15436636262)) (node (lf 32439284424723) (lf 12839492372788570325020) (lf 3342691) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 1396146674501828646) (lf 1843297) (lf 3252619)) (node (lf 86321931657363) (lf 139101174472891) (lf 1135039063399366860) (lf 123155772080156)) (node (lf 1318945) (lf 15906480331) (lf 8389566525) (lf 12214452278)) (node (lf 32438747504683) (lf 53332287332377) (lf 3522871) (lf 15369683030))) (node (node (lf 7305658333200028598407) (lf 35737953558553) (lf 958565) (lf 9663922192)) (node (lf 118209782161559) (lf 106115221553312) (lf 132507124990128) (lf 14362001438)) (node (lf 53330676293661) (lf 7583899665) (lf 1949918) (lf 15369453626)) (node (lf 1360113478899417126) (lf 136904298930377) (lf 3260741) (lf 16241279077))) (node (node (lf 1171471) (lf 136352328261814) (lf 66528037642343) (lf 133050571571216)) (node (lf 7969822190145161576584) (lf 1876169) (lf 133605831098546) (lf 1597475)) (node (lf 1335331) (lf 5973385299) (lf 3244315) (lf 136352327729216)) (node (lf 62125695688721) (lf 14161633435) (lf 3539287) (lf 62125695688721))) (node (node (lf 720655664502898824) (lf 103366643826842) (lf 16040681643) (lf 15369175064)) (node (lf 1286173) (lf 598025) (lf 2039929) (lf 16241680498)) (node (lf 56628540203047) (lf 1540279456911474710) (lf 3309863) (lf 16241942642)) (node (lf 92487031319405306755432466) (lf 15101304989) (lf 3506535) (lf 92487031319405306755432466))))) (node (node (node (node (lf 9518817198302440800262) (lf 837769598262853778) (lf 16980353181) (lf 3244397)) (node (lf 5570224147) (lf 35738222026805) (lf 129757540335786) (lf 138548666662936)) (node (lf 121506840682651) (lf 14564270217) (lf 1693419987324829752) (lf 100067235512366)) (node (lf 127005338427527) (lf 999917878962176150) (lf 3457327) (lf 14362001486))) (node (node (lf 4764852231) (lf 100617327796375) (lf 123709958095008) (lf 3539321)) (node (lf 47830836387863) (lf 1581121) (lf 1958063) (lf 133051376877596)) (node (lf 18144022437905) (lf 1504245711217672206) (lf 68727329235005) (lf 126456051843126)) (node (lf 12550758539) (lf 136903762043093) (lf 3350935) (lf 138552827412566))) (node (node (lf 1812062219) (lf 35737953542169) (lf 1892455) (lf 102264245534736)) (node (lf 963870386017198226) (lf 811075) (lf 7852679251) (lf 16107044894)) (node (lf 106113677893785) (lf 63227757748243) (lf 3293443) (lf 138550948364346)) (node (lf 1071953480082866318) (lf 9150562459341049888920) (lf 3440975) (lf 16913309820))) (node (node (lf 43433863553039) (lf 4094124075) (lf 132506789404873) (lf 10200834072)) (node (lf 32437673615379) (lf 1630279) (lf 68727597867061) (lf 14362001443)) (node (lf 1368227) (lf 7852433429) (lf 3440927) (lf 14362894422)) (node (lf 132504104607919) (lf 122059885199514) (lf 3440993) (lf 132504104607919)))) (node (node (node (lf 1597575) (lf 4094074931) (lf 139103322218653) (lf 3441009)) (node (lf 12013707411) (lf 35738221977629) (lf 68727060930605) (lf 100066027552796)) (node (lf 18144022454287) (lf 1679563) (lf 136904768684216) (lf 11677581358)) (node (lf 1035923583015338118) (lf 53332287348821) (lf 3277107) (lf 15435874382))) (node (node (lf 13355786375) (lf 101167352037526) (lf 13060808269526108487714) (lf 3277179)) (node (lf 30238650327047) (lf 1441187618913386528) (lf 7584161841) (lf 1335326)) (node (lf 53328528793617) (lf 7584096335) (lf 139104127525053) (lf 105565599039546)) (node (lf 7315234859) (lf 123709622509721) (lf 3473729) (lf 133055940280416))) (node (node (lf 11476770955) (lf 66524279021593) (lf 1612345848116068390) (lf 9664315408)) (node (lf 84628054252200188107210760) (lf 1859779) (lf 63228563054643) (lf 11678277678)) (node (lf 106113677861009) (lf 16309199059) (lf 3482023) (lf 117660629778496)) (node (lf 35737416622125) (lf 14967087259) (lf 3162451) (lf 138553901154406))) (node (node (lf 43432789794823) (lf 3959775259) (lf 1117020816129425608) (lf 105563317338136)) (node (lf 10537361555) (lf 127007083520135) (lf 136905641320661) (lf 1335397)) (node (lf 434217) (lf 14295916693) (lf 3178789) (lf 1597541)) (node (lf 1466419) (lf 68725987057741) (lf 3162467) (lf 1466419)))) (node (node (node (lf 1335443) (lf 7852204085) (lf 1843423) (lf 3277173)) (node (lf 12013756563) (lf 68723839311901) (lf 16175177933) (lf 13087506460)) (node (lf 1288047087694594062) (lf 893005) (lf 207816020082746) (lf 105565330604086)) (node (lf 7046832169) (lf 53332287348761) (lf 3424567) (lf 16912449614))) (node (node (lf 11208417415) (lf 31339772813337) (lf 827491) (lf 3383707)) (node (lf 118207768879251) (lf 106115490054320) (lf 132507057856689) (lf 548894)) (node (lf 53328528777241) (lf 6510190609) (lf 139104060407996) (lf 117660227125306)) (node (lf 1433647) (lf 136904298930389) (lf 3178821) (lf 15436914790))) (node (node (lf 13624500363) (lf 136901614297241) (lf 1071984270166769830) (lf 15369109520)) (node (lf 119309428072601) (lf 1745091) (lf 134156727894226) (lf 12483584058)) (node (lf 1008894837687255184) (lf 16309182611) (lf 3424537) (lf 126456722931776)) (node (lf 62125695688745) (lf 14967005387) (lf 3424599) (lf 136355683172466))) (node (node (lf 79174434898054) (lf 103916399583387) (lf 15906463915) (lf 117657945423896)) (node (lf 12550627475) (lf 598087) (lf 1117027414004498644) (lf 16107044899)) (node (lf 30239724216359) (lf 16443482325) (lf 3309861) (lf 16107044931)) (node (lf 63225878470707) (lf 15101305045) (lf 3359079) (lf 63225878470707)))) (node (node (node (lf 1006706695) (lf 1396146674501828630) (lf 1585320401323098144) (lf 3375481)) (node (lf 116558702747794) (lf 139100906021021) (lf 1974511) (lf 10469810204)) (node (lf 18144022470681) (lf 15906611405) (lf 8389501021) (lf 117659958689846)) (node (lf 10994520700901422022666) (lf 66526963769417) (lf 3211577) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 66524816023607) (lf 1876195) (lf 9663963152)) (node (lf 118209782145171) (lf 1597507) (lf 132507124957360) (lf 15033171998)) (node (lf 35736342700049) (lf 7584096273) (lf 3162371) (lf 126456320278586)) (node (lf 1360113478899417102) (lf 123709622395033) (lf 3293509) (lf 16242221170))) (node (node (lf 17043571204107) (lf 136351858475160) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 1269787) (lf 1745101) (lf 2007157) (lf 1335363)) (node (lf 319523) (lf 6241820755) (lf 3326235) (lf 138551351017536)) (node (lf 62126769446957) (lf 122060556353738) (lf 3244381) (lf 62126769446957))) (node (node (lf 792713258540826760) (lf 103366643761306) (lf 15235375275) (lf 126454038577176)) (node (lf 33537051025429) (lf 7047159881) (lf 66527500640313) (lf 16643981347)) (node (lf 88858040197222780681601030) (lf 1540279456911376406) (lf 3162411) (lf 16643981379)) (node (lf 102816619585683) (lf 16980353237) (lf 3539303) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c223eec3510705 0x1922384c1dd03c6 0x190e384864303b6 0x17da384c32f0f29) (w 0x18dc2b145f78c6e 0x4543f0c5a90fbf 0x1f9631185848fc7 0x1f9e3d5845d0f61)) (q (w 0x1a023f4c6370b51 0x1fae3e987ad0746 0x159a2d9c5530b65 0x16c23f6c5f90c46) (w 0x1fbe2b582b10aa2 0x18823f8c0df04f9 0x1fd62d687f38c46 0x183e31086230c1d))) (q (q (w 0x15b428285530c4d 0x1fe621884528fef 0x160a3fdc3b305c9 0x188c2f347fd8c6e) (w 0x117428046218c42 0x20063ef85e48fff 0x18dc30f48038232 0x201e31b85e4900b)) (q (w 0x15da2d0c6370b41 0x20260b885bf0bc6 0x153c2fd480b85a2 0x1fa63f48582901b) (w 0x8aa402c8050b29 0x1884282480f8466 0x15b62a9856c9023 0x124c2b9861d0c0d)))) (q (q (q (w 0x181e0d181ca8927 0x9fa409c17d0379 0x6fc06f88158336 0x15542b18583022e) (w 0x2e40c1822e8ac7 0x205e06f827e8b07 0x15a240cc1db0561 0xe2240dc5870c26)) (q (w 0x81400d481d8176 0x18a42c6481f82d6 0x208640d81168b1b 0x4623f8c2850fe1) (w 0x16a2411c12b014a 0x125425c45a18b42 0x209e20b8426904b 0x1284232818508a9))) (q (q (w 0x20ae27684da9053 0x462416c4950901 0x10a2417c2af0fc2 0x1ba400d4831877e) (w 0x17ac2f448338ece 0x172241ac5b10bd3 0x17ac2e545c98c26 0x15362a685968b97)) (q (w 0x6a2d1c6350b45 0x6a309c7050f0a 0x6a36dc74b0db6 0x6a375c6eb0ed6) (w 0xb9236bc7330dae 0x1fea204c40b0812 0xfec413440b8752 0x161e2a785868ff7))))) (q (q (q (q (w 0x3ea41bc5af0382 0x6a41cc0150032 0xb341ef46f18de2 0x18dc2ca483b8596) (w 0x20fe3fa8504907b 0x884420c83d0b51 0x21162a8859a9087 0x14c2423c56b0442)) (q (w 0x109a424c443088a 0x188c2eb484b87f6 0xdfc426c5670baf 0x175631b85d4909f) (w 0x15342b346378c3e 0x15ac422822290a3 0x21562a985dc90a7 0x1b4e38d86d30035))) (q (q (w 0x171a2a9c5530b15 0x8fc3d2458b8bae 0xb9242bc74f0e3e 0xe5439548598806) (w 0x179242dc7210e3e 0x18d4319485d8baa 0x15462a8856a8c67 0x1c843a8823f0f61)) (q (w 0x167c31585708ad7 0x1ba40b9459f82e2 0x1c140b946e98f3a 0x217e14e87058f8e) (w 0x15d40fe85450b1d 0x21862db82d08a8b 0x218e0b4816b04f5 0x219622184450a65)))) (q (q (q (w 0x1c14431c86302e6 0x5c42a5857890cf 0xb4410a88088a97 0x15e6276850c842b) (w 0x5ca404c4190a79 0x21a60b3850d088a 0x9ea435c44509b1 0xaba436c27d00a6)) (q (w 0xd4c1c3486f906a 0x59c0b5823090e3 0x21d60d181c490e7 0x21de16482cd0715) (w 0x1362249c49302e1 0x10c4241487989da 0x21f641b82ae90f7 0x1f52089c8510225))) (q (q (w 0x15a243fc7cf08ca 0x126c25e48818b92 0x167442a837e9107 0x221640685d890ab) (w 0x8a22cbc7e50b2d 0x1f960b9816702d6 0x1e74443c84f0231 0x80435948898d86)) (q (w 0x1b3428885130d92 0xa3414586aa9117 0x1cfc14586a2911b 0x1a9c1458742911f) (w 0xb2416784589123 0x22563f781189127 0x6a128c59f04a1 0x6a2cfc6cf0e1a)))))) (q (q (q (q (q (w 0x6a386c87710e6 0x135a372c7630dca 0x462439c43f088a 0x63a44bc1c11036) (w 0x394351418f82ce 0x142a44cc73f0d8a 0x8aa44dc441088a 0x12fa44ec0b503fe)) (q (w 0x153c308489f860a 0x228e22d84be9143 0xd2c17248a58a0e 0x22a62d482ac914f) (w 0x14fa2cbc5970385 0x1c2b7853f8c52 0x116c28148ab82e2 0x138e2718504915b))) (q (q (w 0x12f2457c3a30a09 0x1fa415748b1839a 0x165410f48b3837e 0x201428345558aaa) (w 0xa1415648058442 0x1a1245ac27d0b52 0x63245bc23d047e 0xa1440a418d82ce)) (q (w 0x22e61228504902b 0x1142457c245115d 0x10fc21948bb82fa 0x153c2cc443382da) (w 0x14c02a84888b33 0x22fe19f864e917b 0x1e42460c23f0561 0x1174283433f867e)))) (q (q (q (w 0x231624a84829187 0x14c22a7c54f0b5d 0x153c30848c789be 0x137c14285348a9f) (w 0x232624a85308c23 0x2162465c23f0d69 0x23361ef885987fe 0x233e07b835307cd)) (q (w 0x87a468c37309ed 0x87a469c2ad1082 0x44e12280a50226 0x9fa463c48b118d) (w 0x137c29a48d587a6 0x3dc1f048d787d2 0x16662cc85fa91b3 0x8722fdc4670971))) (q (q (w 0x73425f48db82fa 0x237e1bb853691bb 0x238616582cd07cd 0x170a2e7c6290b9d) (w 0x76432d45c38c52 0x6dc0ed87138e26 0x1c4e321871291c7 0xf9a472c2450eb9)) (q (w 0x188c2fc48e786a2 0x23a61fc82e48bf3 0x23ae1d283f70845 0x1922476c37105c9) (w 0x12e2477c7590666 0xeac172446f88de 0xef417248f1874a 0x23d627c850891e7))))) (q (q (q (q (w 0x141247bc3f711d1 0x11b428448f98732 0x23f62c381be91f7 0x6a47fc18f0461) (w 0x87a334c6730cd2 0x14fc2db49018a9a 0x1e4a29fc2d1000e 0x7d445545b789b6)) (q (w 0x14b427d41f183e2 0x97e12f82b88a5b 0x240e284844511e9 0xa0a482c2010461) (w 0x73426049078402 0x24261b985308983 0xe1a437c86f083d 0xc3c1f1490b86a2))) (q (q (w 0x102c40e490d8806 0x243e1cb841e903b 0xe1a488c3fb0a69 0x1912489c38b0602) (w 0x5c2383c70700c6 0x84426485458a8a 0x14541a887d0922b 0x21ee252887a922f)) (q (w 0x246608a884d06f9 0xf8248dc801083d 0x45218dc3e70636 0x80426e491d814e) (w 0x24860aa8426923f 0x462491c43109ad 0xab2492c21f10a2 0x134c27b4927852e)))) (q (q (q (w 0x20fe41f82ac9253 0x24ae29d8465097d 0xb92496c1470571 0x228a1dcc3bf0772) (w 0x9341588507039a 0x23ce1db88f29147 0x213a497c0e50229 0x24c648e80a7072e)) (q (w 0x198a453c2cb114d 0x1202499c6390242 0x80426c49358932 0x24e61888488926f) (w 0x87c422c8450bb5 0x24f6142827e9277 0x45449fc851043d 0x1c4436781729283))) (q (q (w 0x17b42b6891c8d9f 0xdf442681188e23 0x213e42781149287 0x69c48349458166) (w 0x24b614d892c928f 0xca42e0c5c105a1 0x252e01d84549293 0x16524a6c42d0911)) (q (w 0x17ac2ed4595900e 0x201e0d3881e8bb7 0x249a4a7c1510851 0x16724a8c5ed0b66) (w 0xe41c3459d8b6a 0xa1440b49538706 0x25561c68422902f 0x255e4a982f50705))))))) (q (q (q (q (q (q (w 0x108a4acc38d083d 0xdc0c7495b875a 0x4524aec2290456 0x1174225495f8166) (w 0x179c2eb837c92c3 0x2596252853c92c7 0xbca2ddc5bb05a1 0x259e22984550076)) (q (w 0x14c24b4c4650a11 0xfe41ef496b89da 0x16fc168496d861e 0x25be18783de8b7f) (w 0x14f24b8c4fb09ad 0xeec2864973893e 0x25de1b883de92eb 0x87a4bcc0f907cd))) (q (q (w 0x127c237497b8166 0x25f61ff853088df 0xab24a8c951083d 0x9f24bfc5070fea) (w 0x105c21149818536 0x2616126883e9307 0x8a24c3c065022d 0x10ca4c4c22b006e)) (q (w 0x23c04f4433859e 0x82e0b5820a811f 0x13da0c5c1670315 0x111427c44f7888a) (w 0xbce16482f289f3 0x6a2104c16b0411 0xb341ac41a982d2 0x6460b3819086b3)))) (q (q (q (w 0x13d217ac2c905e9 0x5ac10344f5888a 0x13ee22284fa840f 0x12724c5c44108d9) (w 0x106c473449d8886 0x1c4e153871291cf 0x24a2468c44511a1 0xddc2964929888a)) (q (w 0x256e20c895a8a5b 0x13aa22fc43908bd 0xb0c18644eb887a 0x67e0b0819e861b) (w 0x118a230c43908c1 0x10f427444638872 0x7f60b181fc89d3 0x5fa0fdc16303f5))) (q (q (w 0x10ec248417f82be 0xd2616283488923 0x10ba0c0c15f0301 0x1064475442f82ca) (w 0x245621e891491d7 0x1a006c00d02e5 0x152400345478a8e 0x15062a080068a93)) (q (w 0x5c2003c543000d 0x15c40b845438ade 0x15c62b981708adf 0x5c22b9c57502e1) (w 0x16e416841718aee 0xb462de82d08aeb 0x145a2bbc62d0a2d 0x18c428b45b98c5e))))) (q (q (q (q (w 0x158631a85608a2f 0x15622abc6230aad 0x16d42ad45598bd6 0x16d631485ee8ab7) (w 0x15fa2bdc6290af5 0x18ac2b7457f8c52 0x15d631585748adf 0x15022dec61d0be1)) (q (w 0x18742b845418c3a 0x16ee30e85ba8ae3 0x1a2f5c60b0be5 0x182c2b940078c16) (w 0xb4630582d08ae7 0x17822e8c5e30ba1 0x178c2a345e18bc6 0x16fe2f185be8a8f))) (q (q (w 0x164a2afc5a70abd 0x169c2a445938b4e 0x59e0b3801a8a93 0x6a0b6c16d0035) (w 0x5a400d415d82ba 0x5ae0b5801a82d3 0x6a2d3c6df0035 0x1abc00d45e38dde)) (q (w 0x17c637a801a8bdf 0x6a2f9c6fd0035 0x1a3400d460b8df2 0x188e380801a8c3b) (w 0x5ca00dc6410035 0x5c0b940138026 0x5ce3708172802f 0x10be21b82c7085d)))) (q (q (q (w 0x24a221bc7710de1 0x1114296462986da 0x5b6167816c8a5b 0x169a0aec6dd02b9) (w 0x1dbc2f145a7857e 0x5ce3b881728bc7 0x17c22f7c6b90bdd 0x1df42f945f18eea)) (q (w 0x182e3bc860a8be7 0x188a30ec6970c39 0x193400d46238f02 0x18ae14e88628037) (w 0x24c2316c1631229 0x105c29e462f8256 0x18d618784808c63 0x5aa320c2a90a05))) (q (q (w 0x1abe009868d801a 0x23fa36ec28b0559 0x164236fc00b012a 0x18dc1be46e18a8e) (w 0x1fcc28346ef8a0a 0xdb426e46f18ace 0x220408b46f589b2 0x128429e46f9864e)) (q (w 0x2c405685488dfb 0xa542a547018232 0x10340a584268edf 0x1df63fa85068ee3) (w 0x73422d87f58562 0x256a48ac4bd0972 0x29c48c492987f2 0x2636178838a9263)))))) (q (q (q (q (q (w 0x14d2377c0a90ddd 0x2a41be498f86da 0x264e01981669323 0x180a377c2450ddd) (w 0x49c4a149958b7e 0x14124cbc399014e 0x187c4ccc2ad0c22 0x266e2ee85d50b66)) (q (w 0x124624885bf0c11 0x18262b7860108bd 0x1236247848d1015 0x452247c233124d) (w 0x13cc298499d81be 0xd0418583de933f 0x1b7e04d86de9343 0x268e06f81ef04f9))) (q (q (w 0x14c24d2c0350715 0x4f443749a789ee 0x26ae0cc845e9353 0x104e208841305c9) (w 0x24224d6c08b0a91 0x50c156490986e2 0x26c62338452935f 0x1fe24d9c3030971)) (q (w 0x10c424047f9894a 0x85c27549b5894a 0xd2210bc5010a0e 0x21e1bd837f010e) (w 0x26ae28089ab0a09 0x16ee2dd85df07e9 0xaf22efc4970c69 0x127c412463583d6)))) (q (q (q (w 0x2636060898c904b 0x107a302c54b0c09 0x26de1568835906a 0xf8a4dcc41b0a79) (w 0x1ffa4ddc0f90622 0x131c1be49bd898e 0x6241778458937f 0x1164181845485df)) (q (w 0x270e14e827e9383 0x464192c32506fd 0x258e4b1841e938b 0x26a24e3c4950a6d) (w 0xbc41c449a98516 0x272e10482829393 0x20924e6c9b30705 0x132410f49cf860a))) (q (q (w 0x12544e789cc93a3 0x3c413f49cd893e 0x2641ac49d3834e 0xc3c4b689d587c6) (w 0x275e20b82df07f2 0x25ca4ecc2e906f5 0x127424049db882e 0x277e24c89a693bb)) (q (w 0xab24f0c2010451 0x100417246118c22 0xc7c24e4401880a 0x2796176838893c7) (w 0x62a4f3c1eb0979 0x27a622a84530076 0x9fa105c20b0461 0x2b41c049eb8a5e))))) (q (q (q (q (w 0xe9c1724347868e 0x3044e443a78762 0xf0c1dd82e493db 0x25a41bb88f48777) (w 0x27541ef48f588ca 0x27be12c850e93ab 0x14da4f8c0ef07c1 0xc3c49a49f38542)) (q (w 0x14dc13b8486926b 0x14ec187890d0932 0x129421949f5926a 0x27e64fa853d13ef) (w 0x20924fdc1ff0461 0xd5c26e49fd88b6 0x280642c896a93ff 0xf7a501c0a50229))) (q (q (w 0x25aa502c31f063a 0x28141d34a078806 0x9f2502c3510836 0x28145034a098402) (w 0x8044ae4a05874e 0x282e2da8542940f 0x23ee16d84f311f5 0x2642506c4f305c9)) (q (w 0x267c1724991872e 0x38c380499f90b2 0x10041f14701822e 0x277e4ef82e4941f) (w 0x152a310c621083d 0x9ea508c1df03c2 0x2cc08c4a13853a 0x16fc30c84e8942b)))) (q (q (q (w 0x285e1a884d689d3 0xe1a50cc0f9128d 0x135a50dc355017e 0x24241724a1d89de) (w 0xa0a50fc495139e 0x125425e4a21840a 0x28962df86189447 0x269a4f8c35713e1)) (q (w 0xac24d3c2df0936 0x1fcc2d48507095e 0x28a6270883e944f 0x23cc1d683f913a9) (w 0x277e20489de93ab 0x59a515c09b06b1 0x1c7204ac037012a 0xd8410a4a2d8662))) (q (q (w 0x40c0ca81b10632 0x66c0df4103820a 0x1c7419986448363 0x1ca41978720842b) (w 0x25461f9895086c3 0x21ba517c32f0e51 0x1caa518c29707e6 0x28b43224a33849a)) (q (w 0x28de0d18282946b 0x26da51cc5130e29 0x6fa51dc3a3049a 0x3a42a44a3d8fd2) (w 0x7542a14a3f81ce 0x11fc0e54a41839e 0x73c0ea81709487 0x5c00986d2948b)))))))) (q (q (q (q (q (q (q (w 0x3d413f4a478e4a 0x291e0068a469493 0xda61b9836909ad 0x1222525c1a304fd) (w 0x10c41b44a4d8866 0x23a61b888e8949f 0x107a443c0a7110d 0x289410b4a5187d2)) (q (w 0x28963928a46842f 0x1fd2523c20504f9 0x27fa3fac1db08ba 0x1c6e38d86d3103e) (w 0x294e13f809704f5 0x18640fe851309d5 0x1eba30cc2110b22 0x144c28887390402))) (q (q (w 0x15ac1da867894ab 0x4ec3444a57847a 0x296642c83e08277 0x201252dc1750381) (w 0x114c22c845b02ea 0xb941b883e088a7 0x297e113828294bb 0x5aa421c8430561)) (q (w 0x81c26e4a618126 0xe1c18082f494c7 0x29961a982f58716 0x194a533c7f30a05) (w 0xd4426e4a698666 0x22ae0d688aa94d7 0x2972531c35114c5 0x59c0e54a5d8636)))) (q (q (q (w 0x8f44214a6d82d2 0x62e0c584589087 0x122252bca570e41 0xc1422b4a6f8352) (w 0x29ce203869894e3 0x191a53ac18f0415 0x226c3e14a7783ba 0x29ee2bf854294f3)) (q (w 0xe223f4c7e90379 0x87253ec3050606 0x25da53fc5a9107a 0xc7c243497788f2) (w 0x1162540c30f07c6 0x2972541c033006a 0x21dc1c5838705d6 0xd641b583e2950b))) (q (q (w 0xdac1ac4a8792f2 0x2a2e0be87aa9513 0x2a36172834f14b1 0xb6c1ff898f14b1) (w 0xa5440543ff91c2 0x202e23584b8852b 0x14cc1e88273090d 0x14bc46a498f8a62)) (q (w 0x122429d83e291ab 0x11c41eb853c951f 0x14d413a8a8e9523 0xf2c29a48d591aa) (w 0x235423982730a7a 0x26c103898f1522 0x11ce27684d909ae 0xc76241831d0911))))) (q (q (q (q (w 0x235639a83330c8d 0x1d444c7c32f0e99 0x19c038863c951f 0x1aec031864e9523) (w 0xcbc3a84a939522 0x2a5e5348788952b 0x1c824c5c3051315 0x2a661978a8b9516)) (q (w 0xdf254dc2e9110d 0x2a3c3ac4a9d8166 0x2a8619786be953f 0xfe41f14aa38d76) (w 0x88a552c417061e 0x5f417480a910aa 0x1edc3c6867d0f3a 0x26ec34648558e4a))) (q (q (w 0x129c367885511d2 0xef420b83c10a7a 0x81c1c682cd03de 0x135c1a884d90136) (w 0x215617086ae8d1b 0x1ea4553c32f0f19 0x215417287bb1553 0xf2555c2cd0136)) (q (w 0x1724193805d018e 0xe34174837b0bb2 0x1e841978798807b 0x264201ec03d018f) (w 0x19fc556c0a91276 0x2abe3cf87ab0e4e 0x5f410e88451321 0x1c3c38e87870cea)))) (q (q (q (w 0x634557803d0f12 0xc4429e816b094e 0xb340f7830b07ae 0xf604d82330682) (w 0x1e1c3c48aad0ce9 0x236c367418d8e3a 0xdec2ee859d06c2 0x634063838d05d2)) (q (w 0xf44ee84a7155e 0x2aac18083c3060e 0x11cc1a8868d10aa 0xda41a082cd03de) (w 0x26c4c5850b0466 0x1c7201ec4d909ae 0xcbc3e440c786c2 0x1aec0728698831b))) (q (q (w 0x39435243078e6a 0x1eca1b0c7410d8e 0x107a346c7390a26 0x110c357470f87e6) (w 0x25941eb89b510ab 0x136426b809b059a 0x2154240403d807a 0xf44b9849f07ae)) (q (w 0x136426b809b059a 0x215655186c6807b 0x1aea46dc0b31249 0x2646363898b865e) (w 0x1e443e482e9064d 0x2aae1978786936b 0x1aba556c1db0e99 0xb3401e85090882)))))) (q (q (q (q (q (w 0xf626c84d70136 0x2abe3a680710d69 0x4c558c00d0be5 0x3436b4ab38f7e) (w 0x71255ac73d0026 0x4c006816902ce 0xcbc3054ab782e6 0x2aee19787ba9573)) (q (w 0x71c0e280511325 0x2af619886469327 0x5c55a4abf8e6a 0x2b060b98168956b) (w 0x2ada529ca531325 0x294c13f4ab7802e 0x3400985ee94a7 0x2b0e36180170d86))) (q (q (w 0x1b6a562c3330c79 0xccc3a64ac7802e 0x4c5634ac98c92 0x13ea563c755001a) (w 0x1d3237ac4d90dea 0x18842824acb8662 0x2b3619886488c43 0x1162567c9c105e5)) (q (w 0xba43a74ad18862 0x10c422a4ad38eae 0x2b36566874c88ab 0x1cd246fc8df09ed) (w 0x2b5632387390662 0x13d256bc3310dd5 0xcc419f44f591be 0x237e24a84ba867f)))) (q (q (q (w 0xbd256cc8f10851 0x263c3ac4adb86aa 0x196e197865a95bb 0x197256fc4a508ad) (w 0x19d2570c66109c2 0x129c3034ae38666 0x2b960d184888c0f 0x29a63c48a690f59)) (q (w 0x2b9e3c383310ca1 0x196e19f865b0c9d 0x254c0614a6994d2 0xa9413f4ae9870e) (w 0x1434182846c95d7 0x11b42874aed8a16 0x2bb427c837305b6 0xc4407983e288db))) (q (q (w 0x2bbe08e842895db 0x2bc636186b911ed 0x76c579c45d0961 0x2bde0aa842895eb) (w 0xada524c29f1491 0x12842fd4af9853a 0x119425084ba8bf7 0x2bf602a80fa95f7)) (q (w 0x2bfe35d83310c79 0x14ca580c5150d91 0x3d41f04b03892a 0xc1418087f8960b) (w 0x2a1620d8a84960f 0x1bba584c5130d99 0xc7424e46ef8732 0x2c2e58486b2863b))))) (q (q (q (q (w 0x19b2586c2550451 0x19aa587c7450732 0x29e2588c72b0732 0x19e2589c7a9072a) (w 0x1ec258ac3950732 0x2c5e58a8685072e 0x2c663cc83a30ced 0x1e1a58bcb170f4a)) (q (w 0x20ca58dc675072e 0xc0c172470d8e1a 0x23ac1e983f90706 0x255a475c4170846) (w 0x1a0258ec3830606 0xcbc3634b1f865e 0x2c8e253853c9643 0x10a2592c3310d75))) (q (q (w 0x47c5014b278772 0x11041e285089407 0xf1616e844505c6 0xf82594c4a90a79) (w 0xa6c15c4b2b87d2 0xff44134b2d84b2 0x2cc62068b26965f 0x23a2599c0710e39)) (q (w 0xb3404a48e98756 0x1f7620d87dc812b 0x28922efc49f0bbd 0x2c5458c4b3584a6) (w 0x2c660a38b2c962b 0x1aba4bec4f112f9 0x132430c46af802e 0x237e24f88de8c33)))) (q (q (q (w 0x207252bc2a714ad 0x21cc4b8481d801e 0x23ee17188fa92e3 0xffa274c43d09d1) (w 0x4f451842e385c6 0x123621d848c87ff 0x2752518c4a30a79 0x238452e43b7876e)) (q (w 0x25b620b896c93ab 0x27d2357c1730d5d 0x50c51d49f58806 0x27e620189f89477) (w 0x1aaa1dbc417076d 0x2ad252ec7b3024a 0xc44d24ab58e7a 0x2400580fa934b))) (q (q (w 0x2cb60f484be81f7 0xbca1a2c3450b7d 0xbce3fc84311296 0x12fc2208ab70d9d) (w 0x1e5c19886609297 0x18ec1988698966f 0x2cee174844e9673 0x196259ec1750391)) (q (w 0x110c25d4b3f8662 0xba43e744bb8882 0x5cc0b34b418f2e 0x1afc0aa8ac49687) (w 0x1964199878e968b 0x2d261988794968f 0x2d2e3c7832f0f55 0x1f6a5a2c32f1689))))))) (q (q (q (q (q (q (w 0x1aea5a6c7cf08ba 0x15c0d44b45968a 0x14ca02bc4830902 0x18142304b4f8566) (w 0xc7618e848288c3 0x18163e5845d0fad 0x34009801714d9 0x5c3114b5182e6)) (q (w 0x2d4e3e1800d0026 0xe1a567cacf08b1 0x2440614b5586da 0x2d6620b83e296af) (w 0x12f25adc09104f9 0x80437a4b5d893e 0xcf619e848c96bf 0x1f0c3df84e10f8d))) (q (q (w 0x184c2708ab296c3 0x3400980170c46 0xccc3c94b6196c2 0x4c00b816c96c7) (w 0x59a5b2c43f001a 0xdb427c4b67802e 0x13e62b985a486db 0x27722d2cb110e3d)) (q (w 0x277616782cb05aa 0x15225b4c35112a5 0xf8a5b5c0e301c2 0xc444bc4b6d81ea) (w 0x22742c185ee92f3 0x2dc6357828296df 0x121a5b9c0750395 0x9ea4fbc48513ee)))) (q (q (q (w 0xe41174b758402 0x278401b822a96ef 0x1abc1154b798402 0x14ca5bec03716f7) (w 0xc0447644f589ea 0x23b61c3838b10ee 0x8aa5bfc1830395 0x6141144b81817e)) (q (w 0x2cae1a08b2a9707 0x264a5c2c47f07c9 0xba435d499381ee 0x25664ac850e970f) (w 0x9141cc80a91009 0x2e260fb821e900b 0x19f400980170cd1 0x5a25c5c67d001a))) (q (q (w 0x1bd25c6c017001a 0x2e4612a8b8f96ca 0x5c009800d0dc9 0x5f438e4b938f1a) (w 0x220c1724b958f1e 0x142a441c4f302e6 0x12de15b8533096e 0x4c00681691189)) (q (w 0x11145b28173002e 0x2b5c00d44b7896e 0x5c009800d1726 0x29e415c850f0842) (w 0x12dc25a84b30a6e 0x108627e82b703d6 0xa74259c5151569 0x2d9435788791566))))) (q (q (q (q (w 0x108427e8a79002e 0x110422184b88843 0x12de276850a896b 0x2312231c99508c5) (w 0x2d940b484b9893e 0x6a425c48c582e6 0x6a60db8b6504c6 0x6a439e829d0a65)) (q (w 0x1254462800d088a 0x11045a788de8353 0x12540d48013088a 0xacc46f41a98842) (w 0x10840d480170882 0x6a400b84450a66 0x12ec55b41a9892a 0x108636781e70946))) (q (q (w 0x29433b41a98352 0x34375473d8166 0x1cda462c013002e 0x265633686b3014e) (w 0x1cf433580a70e3d 0x49c095865295af 0x6e009801a969f 0x17c2462c7a91189)) (q (w 0x1edc0098017001a 0x2e6600b8ab2972f 0x1f325cdc17d112d 0xf825cec72b02fa) (w 0x106c1a8831b11da 0xc0c18287dc973f 0x2e8603883268607 0x2cc1104ba385d2)))) (q (q (q (w 0x6f402488aa974b 0x131422640498382 0x16662cc844c898b 0x5a25d3c1db055d) (w 0x1e225d4c0b70176 0x1c444b4bab80e2 0x1ecc28887ae975b 0x7640318894975f)) (q (w 0x164e2c9861a9763 0x186e22284410a11 0x190e47186430eb1 0x238e33f81290d89) (w 0xb3c16682d712e1 0x2ed610084da9767 0x279a5dbc093070d 0x45a4f3c49f092a))) (q (q (w 0xfac2df4bb980c6 0x26be12689ae9777 0x2922148c2910edd 0xfac2e0476f8346) (w 0xfbc5dd4bbd87de 0x62405c822e9777 0x140c29284b0977f 0x2f060be844c8a4b)) (q (w 0x60c08001033d 0x2b3a0c0c35711b1 0x15245de4a839506 0x125c18784849787) (w 0x2f163b88b26892f 0x2f1e1fe814d104d 0x1e1a5e4c3fd084d 0x119c25f4bcb8666)))))) (q (q (q (q (q (w 0x22b626f88ac979b 0x19463d08bcb0ca1 0x17025e5c52f0979 0xcc0c84bcf8736) (w 0x6463ef81168067 0x2f463ef826d0229 0x4542b382651201 0x16a25e9c2691203)) (q (w 0xc6429f4bd597a2 0x2f6628a87a297af 0x1cda57dc49515f5 0x5242154bd997b2) (w 0x2f7620b83e097b7 0x14d25efc4df1191 0x25542834be189da 0x227c18f82e492ab))) (q (q (w 0x161c0e1489f897a 0x1034479842897c7 0x12545ae4be5884e 0xeec24c8a0096bb) (w 0x10c42394be78786 0x2fae1b184ea97d3 0x2fb603680690a8d 0x227a5f7cad70d79)) (q (w 0x206c0df489f86e2 0x2fce2188ace97e3 0x8ba5fac1e90979 0x16a405087fd14b6) (w 0x20ca52dc2af105e 0xc142094833816a 0xc162bc84b717c2 0x2d72209c3e91191)))) (q (q (q (w 0x122c4b54bf7839a 0x116c43784b107d2 0x12de2bc84b7071a 0x95c23483c30a1d) (w 0x27fe10189fe97f3 0x190622e864115e5 0x244648888d10845 0x1e8a5fdc151084d)) (q (w 0x19c0df47a38a22 0x19e3af879703b2 0x1cb45fec23f0559 0x8fc3474bff8ebe) (w 0x300e1ca8b489803 0x20fa370c6e103f9 0x68c0e34c058a36 0x1f7c0f788b4980f))) (q (q (w 0x1bc245aca1511b6 0x8fc50a86f188b6 0x1d3438e86bb097e 0x2d2402e8331067e) (w 0xcfe08e8c071806 0x6fa460c1d91181 0x2c9240ac2af102a 0x2c962d487df142a)) (q (w 0x2a4c59288c11595 0xa52603cb49145a 0x20bc19b82350476 0x1b3a14ac0b3112a) (w 0x47419f8337980e 0x257c4d68a9c867f 0x1aec2e0805f00c2 0xcc419d87610dc6))))) (q (q (q (q (w 0x107c21c836307de 0x1fcc2f485070a0a 0x16c459287df0baa 0x8fc15885a90b5a) (w 0x17e0e68a2d1596 0x2cc44a80650f2d 0x1d7c39686cd047e 0x1e5202fc1cd00be)) (q (w 0x17c5a4406180ca 0x1b2c030829480bf 0x1f0437f875d0fb6 0xe4c1c7885b0efe) (w 0xcfc0e6805f072a 0x6ea02fc11d06f2 0x9fc117819b02ea 0x46414280df0142))) (q (q (w 0x154c2b682af022e 0xcc45c941bb8b66 0xcee288875a852b 0x14141568527083d) (w 0x1fcc2d485e5067f 0xcfa293c5670fbe 0x20f42f485a90c3e 0x139c0fe433f8b36)) (q (w 0xa142c78a29107e 0x7bc044827d000e 0x87c06f8047004a 0x2cc50a895f174a) (w 0x8fc293833f0c7a 0x192c08e82630c8a 0xe5432486610c7e 0x2784288865c800f)))) (q (q (q (w 0x163c5be801a8b1f 0x1c2c7c89d0cae 0x18fe14a86610cbe 0x197a4d6c8511749) (w 0x17e02f8007800e 0x28a64fd89051565 0x3400981670461 0x8c63578173002e)) (q (w 0x107a516c0f516e1 0x195c1184acb9806 0x18fc068805f052a 0x107c08082ac80bf) (w 0x15442f485a912be 0x87a31fc59b107a 0x149c19f895f1346 0x2b0c51280b3047e))) (q (q (w 0x181a4d1c395054a 0xa9413e4b4982ea 0x73425f87d496e3 0x141c158845b095e) (w 0x159c3ef87f30b52 0xc9450a4c03822a 0x1e5c2d487df0baa 0x37c13e828517fe)) (q (w 0x18fc10f81ef1806 0x1aac366823f0166 0xe544d183258e5a 0x17c0a28b531347) (w 0x1c243e94c07823a 0x10c41ad89709813 0x2b4c28883490eb6 0x9c5b5874d0ba6))))))))) (q (q (q (q (q (q (q (q (w 0x2a741bf80e10682 0x15b42ea8a1512be 0x2cc20f85ed0bca 0x1a4c38b839507e6) (w 0x1d2435a875f0eba 0x151a013c3790db2 0x45c05880ad01c6 0x1c74038835b8232)) (q (w 0x9242f681710ada 0x254420f81d5039e 0x1c6434783f307fe 0x302e1ca87230da2) (w 0x15762a0855d01d5 0x5ec0348c0d8112 0x46408a86950d16 0xcfc4a88ba5043e))) (q (q (w 0x302c11f80b30a4e 0x8fc4a8417b872a 0xe540bd86b10d12 0x37c0f78b7082f7) (w 0x2cc31f8c03043e 0xe540bd8324867f 0x1c43ca417b84c6 0x9a601ca15064b)) (q (w 0x17c0a2811d180e 0x302e07c8282980f 0x1874607c1a10d5e 0x8045594c118d42) (w 0x9e40e34c1396e2 0x45c050805d0456 0x2dba60ac0df022a 0x14446098c1501f2)))) (q (q (q (w 0x107c0e685ed0ada 0x227460883f307fe 0x303c3094b6f8b06 0x22741ca8b6f0f8e) (w 0x2844ce4b6f8b06 0x8ac14187df133b 0x73415786af0b52 0xa5c0d08073038e)) (q (w 0x1f6c35486cb0c46 0x22742c18b6f0f86 0x2dbe28886a680e7 0x206c0e14c0f8402) (w 0x66c609c1191823 0x8ac14181750142 0x1c46078c158452 0x2dba60bc6cf0d32))) (q (q (w 0x305c07c861d16f2 0x305e039889d0d12 0x306610087bf0d5d 0x2dc260dc1a70bdd) (w 0x151c5224c1d9832 0x80437d87bd0ef6 0x1b405080ad0456 0x1ef608b811500d2)) (q (w 0x1b2407c8b790bdd 0x144460e80df0f7a 0x107c12485ed0ada 0x305c1f983ff12a2) (w 0xe5403986cf113a 0x305e0d38aea8f7b 0x1e5c03886af1829 0x1b343e380730d9e))))) (q (q (q (q (w 0x6245264c1d8f7a 0x2e4115822f04f2 0x3e41ed861316f2 0x1ef644e87bd183a) (w 0x1b3c10083251829 0x293628887d6864b 0x1f6c3658073064a 0x1ce08e81450f7a)) (q (w 0x27845bc80f902cd 0x1f6c0398a4d0f02 0x22740a2811d0f7a 0xc96100833a80e7) (w 0xc94115899d16e1 0xe5420f85ed0ada 0x1d743af869307e6 0x301c03986b50677))) (q (q (w 0x267602f8145023a 0x301e4a88c0f16e1 0x1fcc156851d0a09 0x8cc2f685e70b66) (w 0x1ac1958bc2981f 0x2b4607841f0d32 0x37c08a81170162 0x1a2c344825d180e)) (q (w 0x254429386950d3e 0x2ed2345c3950466 0x137c270875b07b2 0x2dc42f387f30a0a) (w 0x9c1f98325083e 0xe54119868b0d26 0xe54119833e864b 0x1cb219fc6ab0ebe)))) (q (q (q (w 0x1f1c366833f0462 0x11429f4325864a 0x41405880ad0632 0x2dc406f8115022e) (w 0x158412e8a4d0402 0x16ac1c9838f0fbe 0xfcc14b89510b52 0x1f6c35486cb124e)) (q (w 0x1dfc3e086ff0eba 0x267411980d1064a 0x11608e805f028a 0x45a02fc063112d) (w 0x114462425d8fc2 0x3ac2af85d2808b 0xe02045c08b0692 0x88a075c2c1058a))) (q (q (w 0x1b3a18cc16302be 0x724367433f8346 0x73402e81750372 0x58c04486e08373) (w 0x1c1c0ec88b28abf 0x66c32281a30d9e 0x1b86549833e8d17 0x1b3a383c68b142a)) (q (w 0x195632a81a303b2 0xd240028a45067d 0xbdc5dd88610b9e 0x2a741bf83ef07d6) (w 0x8d405980eb083e 0x161578655055a 0x6cc25683170921 0x73c19f41b38a52)))))) (q (q (q (q (q (w 0xcfc18c854a867f 0x143426f81b3177a 0x141c68393071e 0xab40ca82350caa) (w 0x16a42f280eb055e 0x1f7c319854d0bae 0x2cc38385650ace 0x9f414285110d16)) (q (w 0x226c35740058506 0x51408e80050633 0x51457f80f5008a 0x2cc49f895e800b) (w 0x16a40598554867f 0xfae14282ad144a 0x13c35782e100b1 0x7bc1f5827f021a))) (q (q (w 0x257c0238c0c809f 0x28545d280eb004a 0x2cc3ef883d0baa 0xab451281630b52) (w 0x13c13e828507d6 0x3f408e826301ea 0x1411980d51586 0x13e414c4005828a)) (q (w 0x140a28b36809f 0x16612b8318800b 0x8ac05c80131581 0x226c07a80590506) (w 0x140228257113a 0x356031882e800b 0x112086c16d0911 0xa9413d42998632)))) (q (q (q (w 0xb8614b8698854b 0xfae294843b0365 0x22ea1f7c89b0019 0xfbc0b6443b85d2) (w 0x144455943ef89ba 0xf6407b83ef0923 0xa64152c2a500a6 0xa663828005008a)) (q (w 0xcfc0f78b6509b9 0x2b40358bd687df 0x158408a8117020a 0xe3c2d485ab0fbe) (w 0x2544493801d0726 0x1b4c38e83f3052e 0x1c8c36887190d1e 0xf6407b83ef020b))) (q (q (w 0x2dba1f7c0df01f2 0x257c3ef85a9124e 0xfbc07c80f7020a 0x8cc082c70501be) (w 0x2b0c002811d0532 0x15a415488fc8533 0x1c408c892507df 0x9fc0cd81a30d9e)) (q (w 0x13a40d944ad850a 0x107c1958329071e 0x18cc2d485e5055e 0x2baa0d9c5650fbe) (w 0x1c436784e98346 0x234c11a81b3142a 0x1a5434f8699095a 0x12b65b881ef0166))))) (q (q (q (q (w 0xe3c28684df07d5 0xabc20f838d0726 0x175c2d485e501d6 0x15942b387df0c66) (w 0x13e618c8b7087d7 0x13e22aac1a316e5 0x13e602280050532 0xf232ac3eb0231)) (q (w 0x1aba01ec4d309aa 0x20f42d489270d42 0x134e0f780b3043e 0x13e41198b71144a) (w 0x2b0c14c8005023a 0x24941f78a148533 0x1c121f7c0b300e2 0x12c0e142998532))) (q (q (w 0x2de430e44d582ea 0x80455844f98d4e 0x1a2e12b889d1136 0x17bc08a83f307d5) (w 0x1a2c11580a10172 0x37c07c84f9052e 0x144412b889d023a 0x1a2e3578b7089f3)) (q (w 0x13e612b889b09f2 0x8ac05c80f90c25 0x1a5627c8257113a 0x12243098bbf0865) (w 0x80413c80f907b6 0x13e412b889d0d2a 0xa6412b889b0d16 0x165638045000a)))) (q (q (q (w 0x2312022c1d901a9 0xad40e34005800a 0xe5420f40d584fe 0x107c1ca865e8533) (w 0xfcc59b42b59596 0xad615a84f99672 0x196c2328b3f0f1d 0x1a2e20f838d13de)) (q (w 0x2e4a34aca790d5d 0x27bc22d844f05d2 0x107c345838d02fa 0x159c3ef85f90bca) (w 0x1a2e5498a35142a 0x1b3c32d81e71295 0x47427c865b8d16 0x53c57f814f028e))) (q (q (w 0x37c06a86ce89f3 0x257c02e8a930dc2 0x15b451a811d142a 0x2bfc08e82b50bda) (w 0x3560a7814709f2 0x13e63c983310cb9 0x1a2e59b82010a22 0x14370c0d5029e)) (q (w 0x184c28885f28e0f 0x8a406988688f8f 0x35412987070456 0x6845a14707800a) (w 0x2a4c06f86cf0506 0x17b42b68119022a 0x8ac0508229056a 0x1a2c11580b91297))))))) (q (q (q (q (q (q (w 0x53c0a3811d0e0e 0x1406a8253113a 0x66c4a640059586 0x2e8c0e184510616) (w 0x2312345c17d05d2 0x6e450a4005800a 0x16562ca821e8373 0x41c13f81a3066d)) (q (w 0x1418c815b0212 0x1e18c8007023a 0xcde575800d100d 0xa5c32a80710ec6) (w 0x13f41e783e9095a 0x12b605985111136 0x1e4c14b80710ca9 0x13a436784ad0d4e))) (q (q (w 0x2cc28883cf07d2 0x1b6c0078336895b 0x12b43ad8205182e 0x2894288889b079e) (w 0x140038145023a 0x268c01343378e0a 0x1c0a2833716a6 0x9f2003cac3023a)) (q (w 0x1b32083c109020e 0xf3c5b841098a22 0x140038107820e 0x1e432b86ae800f) (w 0x87c41e85a90562 0x28940f780b311b6 0x1c119811d159a 0x28942698ac680f3)))) (q (q (q (w 0x47403c81450e0a 0x1408380070466 0x1e602c80079586 0x51400382950b1d) (w 0x293219bc145166e 0x2b8440844ad8402 0x12b41ca8295083e 0x140a283e9023a)) (q (w 0x1e410083370466 0xa560a28b37000e 0x1c08e80730675 0x1ce03c829502b6) (w 0xc9419bca4d0fb5 0x47403980d10677 0x1e414a80070402 0x1a039c005020e))) (q (q (w 0x1408380731116 0x252a003c6e1000b 0x34c05c8ac310d2 0x2274003822b0452) (w 0x51c0a780d504a6 0x16462811d000a 0x1e11e80a911a5 0x1f54039c32f0f2d)) (q (w 0x35659986b080f3 0x236a083cb1f0ce9 0x28cc335414780e2 0x23943374295916e) (w 0x2a433244ad916e 0x1a1a269c37915ae 0x144434144e98a22 0x195603881188b1f))))) (q (q (q (q (w 0x163c34346a7814e 0x1c1e28887048dc3 0x201e0b980131719 0x12c2408c61b0d5d) (w 0x125448a454f8a9e 0x141446b841e90d3 0x16b42d887f30bd2 0x92414981709117)) (q (w 0x76c40c82af0496 0x235e24a87d2916f 0x16cc2b681b90561 0x21cc3df41b98a76) (w 0x137c1f4862091cb 0x9ea299c5330a6e 0x2ae43b141b18362 0xeec00780150032))) (q (q (w 0x110c24a84991022 0xeea4a5c53b000a 0x21cc4a6c4d7059e 0x25ac1e584031022) (w 0xc3c1f2487389da 0x226c1dd885912d7 0x26c40883c301ae 0x21cc104801901ee)) (q (w 0x35e29d80051296 0x9ea408c32f1725 0x252e2218873900e 0x8cc28681730775) (w 0x28543ef85a9055a 0x20443c8872900e2 0x12644a582850a56 0x1b3c08e8443092a)))) (q (q (q (w 0x35e06b853b000a 0x126629b83cf04f9 0x120a295c7bf1731 0x252e29d8b65100e) (w 0x252c24083cd1091 0x14ec00280d716ca 0x35e56188c5158e 0x267632f823f0c89)) (q (w 0x14dc314847707c9 0xa7c07a853504fa 0x16da314ca49080e 0x14141a084cd09be) (w 0x7bc2ee8627153a 0x18fc110821f0372 0x1a64059823f072a 0x6e635d871d0f2a))) (q (q (w 0x16de3958c030d95 0x1fda31fc32f0fa5 0x1b1c394895f047e 0x2c824d1c395065e) (w 0xab42d487df12be 0x14d41428a2f047e 0x37c1e789a309be 0xcbc0a386c69347)) (q (w 0x9f40f78a2f047e 0x27be0388a14828f 0x16a43ef832f0d8e 0x28bc519c23f055a) (w 0x18fc4d18147050a 0x1f7c4f78ac2828f 0x27be11f82ad0b52 0x1b3c0dc8495028d)))))) (q (q (q (q (q (w 0xfa441a4a2f8c52 0x51c0dc4835855a 0x88c2fd8b9c828f 0x126429b81ef10b2) (w 0x293639587810f86 0x293414288b1105d 0x1c405985670a9a 0x14ec39586cb0b6e)) (q (w 0x14cc14289ee8b6f 0x28944f7c395047e 0x28bc0a381b90b6e 0x293631486cf023a) (w 0x13ac10b816f08bd 0x185c30089ab098e 0xcbc19482d10aea 0xdfc20f835f05d2))) (q (q (w 0x1fcc2eb85e5153a 0xcac1ca85670fbe 0x1d7438b80b3142a 0x1d2435a874d155e) (w 0x146408e8a4d0ea6 0x125424c416f8d9e 0x1eb42d482ad050a 0x28540f781db0fbe)) (q (w 0x1c40598925112a 0x1d443c487210ad6 0x47406b816f0d7e 0x35e367853b000a) (w 0x9f20b7c4950f21 0x59c11442d18d5e 0x1266006801308bf 0x227444d86af02e6)))) (q (q (q (w 0xb422bac0d704ae 0x12543054a4d90ca 0x2dec05c86e5065e 0x22741e780f90a6e) (w 0x69c3724ab190ca 0x2ac65588a4c9583 0x9dc13a89890219 0x43629d80f907b6)) (q (w 0x120a13ac0711829 0x14ec1188b650886 0xba43db4acb84e6 0x1c45898889159e) (w 0x14ec56186af16ca 0x2e41bcc22706f2 0x4745c98acb0142 0x2b0413a8c1a9113))) (q (q (w 0x43444489890506 0x14367811d1562 0x231406b889d0a76 0x2b0643282309113) (w 0x2b1c42483951069 0xa14462823116a6 0x222411980d11582 0x1408e80d70aea)) (q (w 0x106c3cc40d18a76 0x1a9414b87d481af 0x20d640382828aeb 0x106c57348898d5e) (w 0x2b8620d86e8959f 0x16fc52240d181a2 0x2bc194853e95cf 0x45c08c80e101c6))))) (q (q (q (q (w 0x16a41cd839f0fbe 0x1a6c038892712a2 0x1e9c35e87a510ae 0x1b9c3a787870e3e) (w 0x16a2070c7650f36 0x2f3a1cdc2b10ac6 0x14ec25e439f8652 0x1e841cd81cd092a)) (q (w 0x158e3678071065e 0x2c4e1f883ed0b81 0x2dac589839f083d 0x46408b832b015e) (w 0x16a42d887df0bd2 0x1c42b18285055a 0x1e9442b86bd0d36 0x1e643a787870e3e))) (q (q (w 0x1b3c3b2879b0dce 0x158e1958b12873f 0xa4c1cd824b0a96 0xe6e0388285051e) (w 0x38c01485491625 0x45c0e0832b010a 0x20bc2d487df0ffa 0x38e038839b055e)) (q (w 0xe6e14680b30089 0x1ecc39086530e72 0x15a413388fc8d37 0x10b422d8bc08dcf) (w 0x193c1cd87968e3f 0x1121cdc71d0e6a 0x161c330806704ce 0x2cc50a85690a26)))) (q (q (q (w 0x144c39640679526 0xe6c55e80670f37 0x47458586e90d36 0x11413381be80cf) (w 0x2fa432c439b83b2 0xe6c327865d0d16 0x14542fc85870b92 0x2cc50a85670ad2)) (q (w 0x28d434dca930a76 0x1e9434d87208f4b 0x1ba408e869b95aa 0x1b3c57f806780ce) (w 0x1b3c03386bf01a2 0x16a4247406781a2 0xa5c08c87df07d6 0x1a44059807107e6))) (q (q (w 0x1c5439a86b30e8e 0x123e289879687d7 0x21fc3e78bcd05e5 0x161c2e487d50d16) (w 0x7340ed87d90bf2 0x144c28a85670ad2 0x2cc0388a15105e 0x123c58487a58a76)) (q (w 0xfae1f5879b111a 0x1cfc589846512b1 0x5dc0be82330a96 0x1cc436a8897112a) (w 0x24ac39f44658e76 0x7341548ba502fa 0xa4c197874108ca 0x1534059832b051e)))))))) (q (q (q (q (q (q (q (w 0x28543ef85e50ace 0xe3c4a4446580e2 0x8d42a58b13083e 0x20bc15681cf03aa) (w 0x1f7c2d485e508ca 0x1c40598a150656 0x1b54398873b0d22 0x119638a87350d66)) (q (w 0x8cc285871f0f1d 0xab42768be908e6 0x14542fc85a90f26 0xa2c49785670fbe) (w 0x9941f7450b8d32 0x14ec345426584ce 0x17242c385670bf2 0xfbe0388a150ad2))) (q (q (w 0x1f4238fcb5d0f91 0xfbc38f8be915f6 0x99441781cd03b6 0x2cc28580710a2a) (w 0x2d7439443ef9586 0xabc285c1cd03b6 0x39408b87df0b52 0x1ac434780710516)) (q (w 0xfac23283ef0e3a 0x1c7e0a286cf023a 0x1a741f7828b0f49 0x1e2439086bf0e72) (w 0x514367811d0e3e 0x19e06886e900ce 0x193c32f826517f9 0x1f7c2c385a90736)))) (q (q (q (w 0x2a4c0598a150ad2 0xe6c51a87208737 0xe6e374811d15aa 0x18f435f8b251181) (w 0x1ac408e8a930d96 0x34437486cf0736 0x234316439b80ce 0x1fcc2eb8505153a)) (q (w 0x236c2b381cf03aa 0xe5411f8a15112a 0x2cc39a874500e2 0x1f6c2d48bfe8c5b) (w 0x1c450a85130fbe 0x1c7e316888d0372 0x8fc42bcb5d0fa5 0x16a40e681db055a))) (q (q (w 0x285413287df105e 0x18b438f81b900e2 0x2f4445441b98166 0x1ce403888db17a6) (w 0x2cc0dc87890ad6 0x1c7e2a58b128373 0x107c1258249039e 0x16a42f282ad055e)) (q (w 0x39419581170fbe 0x216c34780710516 0x1c8438e87150e56 0x6e439186d10e32) (w 0x104c20f41b98dd2 0x16c426f8a330bd2 0x2544156883f0d9a 0x1acc1458395047e))))) (q (q (q (q (w 0x1b2c35f86b10d76 0xe6c0a281b90d12 0x1ba4367811d00ce 0x1a2c3ab406781a2) (w 0x2b343a841b997d2 0x6e43ad439b80ce 0x2abc28985150ebe 0x159c2fc853b0e9a)) (q (w 0x257c2b485c90b0e 0x6e635a871701ca 0xcbc4d58bdf0eb1 0x16fc301874d05d2) (w 0xc5417b83e907da 0x9c1ca8945083e 0x1d243a981b90eba 0x1f7c2f285670fe6))) (q (q (w 0x1c5c34980e512be 0x1cbc1cd81450d6a 0x1b3c08e80670ea2 0x107a013c0d10dd2) (w 0x15442f487010ac6 0xa4c0c9825080cf 0xabc15881c1051e 0x2ad20dcc5890b62)) (q (w 0x11ac441425181a2 0x226c29d850f0a1a 0x1c4247439b84ae 0x180e28987048827) (w 0x14541428be109f1 0x2dea27cca9314b6 0x1c4c1cd80d381a6 0x56c20384f9039a)))) (q (q (q (w 0x1b3c12b889b023a 0xe6e01382510c06 0xeec3c8849b1401 0x1e4c2bc84b70786) (w 0xabc2d788a10a2a 0x226c3b186990516 0x100c4a644b784ae 0x2f842bc84ed0796)) (q (w 0x296c28a82851122 0x95c44d84b700e2 0x12541e18a008797 0x1e4428a87930af2) (w 0x76c44d80710ec6 0x1f4406985788787 0x14545ae82571136 0x5141e581cd03b6))) (q (q (w 0x1b3c08e86030736 0x2b0c128802701a2 0xa1418287ae81a7 0x56c0ec8a5b0a2a) (w 0x1dac44d811d0ca6 0x76c5ae87ac82b7 0x1a741458a5b039a 0x144c3d9815b028a)) (q (w 0x1b3c08e878900e2 0x34c39c802704ae 0x34e06986bf01a2 0x22cc2d4826f0321) (w 0xbdc043415b855e 0x6462a485d31626 0x107a128c56d06b5 0x8bc58980a11006)))))) (q (q (q (q (q (w 0x8cc12581750a96 0xac40e0828f0526 0xaa44524293855e 0x1c403386250a76) (w 0x17b217bc1cd072a 0x152c589841f04a2 0xbdc1568249148a 0x76c0e781d50e82)) (q (w 0x19c2d885890526 0xcac55e81450d22 0x1cec39a839500e2 0x4743a286d50e62) (w 0x9a408b42518dd2 0x56c54982938dce 0x198217bca93023a 0x764389851316ba))) (q (q (w 0x34c12882f7039a 0xbde06886cf004e 0xa2c34c80710525 0x2b428a8190860b) (w 0xe544d4892f07da 0x1d84371878b0d32 0x1b403880690f2a 0x16a43ef85d502b6)) (q (w 0x237a0c8c305055e 0x1c413481170de2 0x1aa434c86a5072a 0x734446828b0552) (w 0x2d743cb430583b6 0x1c41adc7910a26 0x235c25e439b839a 0x14ec3e985130fb6)))) (q (q (q (w 0x92438f841e896f 0x16c43ef82ad0bca 0xcac0728067022e 0x1f1438187970d56) (w 0x1e4227cc3950f06 0x2d7435245d396ba 0x16fc16080868c4b 0x21e5208a450b9e)) (q (w 0x10f621e84390a01 0x5840b180e504e1 0x18941f6843d010e 0x92418a85d30656) (w 0x16a42f282ad083e 0x1f7c2d187f30bae 0x76c0e685650ace 0x3943124087872a))) (q (q (w 0x145427c8087022e 0xc141cd84b70a26 0x7340ed81cf03aa 0x94417b81450322) (w 0x34437486cf023a 0x261a043c0d3004e 0x99c13481bf1036 0xa2c34e81450ca6)) (q (w 0x4740ad8071023a 0x2d743d9425180e2 0x7340ed87ad0a26 0x21c39c878904a2) (w 0x2bfc043c0d10d9e 0x1b1c4fe821684a3 0xfb43f9832f0656 0x1b3428a85ad07e2))))) (q (q (q (q (w 0xe5428982af10de 0x1b2c35b86c10516 0x47412881450d12 0x34c04386b30d76) (w 0x1b32069c0d10dd2 0x76c363851316ba 0x1b3c35980d3039a 0x21c35f808701a2)) (q (w 0x1d6c5f38578810f 0x95c28985150ebe 0x1cbc3a58755004e 0x1d62013c0d1010e) (w 0xfb4197821713fa 0x1fcc2f2841f07e2 0x14542b387df0ebe 0x1a4c07281170a26))) (q (q (w 0xcac1988649028a 0x1d741ca874d155e 0x1ba4367811d004e 0x1cbc3a887490ea6) (w 0x21c35a80d1010e 0x5d4119822e804f 0x3460e082b1010f 0x296a013c41b004d)) (q (w 0x21045d240d38262 0xbde24a894a84a3 0xe6e09882510561 0x25721f8c5231809) (w 0x20642ba44b78d5e 0xdd404744f9855a 0x1b92047c0dd01b2 0x149a06cc0f901ee)))) (q (q (q (w 0x22221baca15047e 0x28922bac89b01ea 0x1ba40388131116a 0x3d436785750466) (w 0x1c141ca83748aeb 0xdd60988b53144a 0x29142888bbb0365 0x8d43e086ff0fb6)) (q (w 0x16a407582ad047e 0x20bc2b387df0bae 0x4c40598a150656 0x1c41ba41b380e2) (w 0x1ba42ba86290d9e 0x16413a43759726 0x4c436780f504ae 0x34e03880d280b3))) (q (q (w 0x144429182990fad 0x4c40dd80d30bda 0x12ec3dd40d380e2 0x34c0e681db0d5e) (w 0x4c413a82010a76 0x124438240d38e0a 0x18a413e820103fe 0x2d8441f41bb81ea)) (q (w 0x2d4c5b2839516be 0x34c11981bb050a 0x18a407a81310d9e 0x2e4c1ba80590dd2) (w 0x34e0598a2480b3 0x6e00680170035 0x6ee28c83190549 0x14ec152cb650911))))))) (q (q (q (q (q (q (w 0x6ec1ed886704ee 0x6ee44d888900b2 0xab414288630209 0x37c08b87df0b52) (w 0x1c9416841058262 0x1c413e81ef11b6 0x2854392888886eb 0xa1415685a90fbe)) (q (w 0x8cc08283750262 0x1b3c03881310376 0x41657080591726 0x6cc35482970fb5) (w 0x6ce098853b02f6 0x28bc0a389ef0b6d 0x6ce09886cf0366 0x268c0718a2f1161))) (q (q (w 0x216c395841f02f6 0x1c8c36887190d1e 0x45c3ef85e50366 0x1c4098853b01be) (w 0x41402c8b930d9e 0x2054458814681c7 0x5ec2d88589145e 0x1a3c42d872b00ce)) (q (w 0x6cc39186d10e32 0x1c4098853b01c6 0x41402c8b930d9e 0x38c1cf80e081c7) (w 0x1643678131020a 0x8bc016808e81c3 0x184a016c0b91312 0x17cc3058511105a)))) (q (q (q (w 0x15440dc891f03b6 0x18740ae85e302da 0xf6407c83db022e 0x4c4065853b01be) (w 0xf92047c89d0436 0xb5c16582d5082a 0x305c0b540e3859a 0xb40478888820b)) (q (w 0x9c27e82571136 0x1645c986cf00e2 0xb4047414781c2 0x23e098853b0f7a) (w 0x57635489270fb5 0xc9429380b90c25 0x23c119815d072a 0x3dc07c853b056a))) (q (q (w 0x45c3ef85e50b52 0x2ac2047c13101be 0x21ca086c0f7021a 0xab41428ac1044a) (w 0x23c424810d0466 0xf3c08b87df0b52 0x1c4098802701be 0x41413a408f8d9e)) (q (w 0x4c4013889d005a 0x51c04780e30d9e 0x38e5c9805901c2 0x2dc410082250675) (w 0x23c098853b01c6 0x2e4c02c80e1028e 0x2b2c050837881c7 0x4c401682751562))))) (q (q (q (q (w 0x19c2d8402d8d9e 0x1bb43b686a1072a 0x22245a982ad086a 0xb41198a4d050a) (w 0x9c0a3808f01c6 0x2e4c36780710262 0x1e9a016c0e100b2 0xb437440598f46)) (q (w 0x1f542898740805b 0x3862478734811f 0x10c06e800d0191 0xeec28684f305ca) (w 0x17cc28a86d68087 0x37614687a48193 0xb3c00a82cb14dd 0x2892082c53b01c7))) (q (q (w 0x4c43828ab501ba 0xb43748b930d9e 0x436098869a81bb 0x20ac55a85151565) (w 0x51e07783d9040e 0x25aa0aecb6510f1 0x10c16f815d06b2 0x5c2038849040e)) (q (w 0x17ca021c4071092 0x2cc492887903ee 0x5c3578013001a 0x8cc55a8a2516ca) (w 0x212408681470086 0x1c408280dd080e 0x4c436780271726 0x12da013c02d0dd2)))) (q (q (q (w 0x283412b889b17f2 0x95c44d83bb0a1a 0x226c35784988087 0x32206ec01704ae) (w 0x41600780150032 0x184a086c5130c8d 0x5400c86d70a26 0x5ac22f4015801e)) (q (w 0x95c44d80dc828f 0xb429d802701c6 0x4c41f586ce804f 0xfbc38e40dd8dd2) (w 0x6e20aec1310e6a 0x39408b85510a16 0xfbc39186d10d1e 0x3740ae807108ca))) (q (q (w 0x1ba409886cf0196 0x37601384fd005a 0x2ad20aec5110e85 0xa8c29b417b8c06) (w 0x10e02184030936 0x107c1f482a30a69 0x15e43ef838d0bca 0xd843e8811709da)) (q (w 0x10a0d9c1db0262 0xf0c28a81b301c6 0x95c0bd8ab50796 0x1b3c29d802701ba) (w 0x1c52013c02d0262 0x2ffa021c1310c5a 0x16a43ed879704ca 0x104c50a87df0a26)))))) (q (q (q (q (q (w 0x1b3c021879b0262 0x2f5446940dd8dd2 0x8fc5e982b101c7 0x1c4132882e8367) (w 0x1e520dcc0b30262 0x2cc09881b90366 0x2f4c07182ac8367 0x7340ed8857047e)) (q (w 0x289409880b30366 0x37437486cf0086 0x37644582b08087 0xcd419c834517d9) (w 0x4c448c81150dce 0x29cc29b40e384d2 0x151a0d9c2850516 0x2c4056822f09aa))) (q (q (w 0x15b408b81190142 0xd8c28040b18aa6 0xca425f85bf08b6 0x2c42f68627083e) (w 0x14ec1198249148a 0x4c4038832b072a 0x1fcc45241b9839a 0x6e60dc82ad0b5a)) (q (w 0x5ba0ddc1310525 0x1d845f680ad01c6 0x5c40dd878b0dc6 0xa1c0d980dd0496) (w 0xe5409882850512 0x1e3a06ec78b0dc6 0xb9c22d80e38ff2 0xd8c1bd85010ffe)))) (q (q (q (w 0xe5419c85bb06be 0x5be18a878b0ec2 0x1fcc0b782f70f21 0x16a42d687930baa) (w 0x374157886f0a2a 0x144c1ca878d091e 0x4c4367819101fa 0x1c40dd815a81bb)) (q (w 0x37609886cf01ba 0x56e0ed81cd06b5 0x5be19483630b75 0x17942828beb083d) (w 0x45c2b387df0fe6 0x15cc30b851504d2 0x6461ca87030f8a 0x9a426f87f7022d))) (q (q (w 0xaa40c884070a6a 0xa141828287051a 0x7540e783950262 0x6e43ea419180e2) (w 0x14ec38187c50f06 0x76c0e683950262 0xdec17489aa8367 0x2c4c1fa835f06c6)) (q (w 0x17b4313841f0652 0x178405886010bba 0x924522856f0a96 0x73c0ed83950466) (w 0x4c4038832b03aa 0x19c0b7841e8163 0xab441f85b10bd2 0x1c419583950162))))) (q (q (q (q (w 0x2d7437b40678262 0x5be5ae87768163 0x5bc0338b5d0f71 0x64428981b30162) (w 0x3740e681db02b6 0x9c0218ab516a6 0x9e367802d0dd2 0x9a016c32b1779)) (q (w 0x161c0d840278836 0x2854492856903de 0x9c46240438166 0x19e2cb8222804f) (w 0x1f2013c0271585 0xcbc3a040b18642 0x56e0be8b3a81bb 0x5be11f83950a0d))) (q (q (w 0x29020c8c2e908a1 0x4f44a841b18b6a 0x6e660086a88367 0x6ee38e823f0f29) (w 0x7de512823f16a5 0x26da103c32f0d49 0x5c30e4265872a 0x1cd213ac013001a)) (q (w 0x5c30540dd81ba 0x15a143c013001a 0xcbc372428d8a76 0x9e0138ac68527) (w 0xb5613d81ef0445 0x1a4a182c3db0505 0x14543974321824a 0xcee289872e864b)))) (q (q (q (w 0xd16092812f0c75 0xd6e3a285130fb5 0x5c00680131571 0xde652e86cc86eb) (w 0x18d21cfc6af171d 0x4ec31e43c3829e 0x1c4359413b868a 0x29dc3a043cb8e6a)) (q (w 0xf960a78a9687b3 0xfae24a8b650519 0x24ba1f7c443100d 0x5f45f143f5824a) (w 0x144c3ec44138ad2 0x5743a344158a2a 0xfac0bd415d882a 0x15c2218374882b))) (q (q (w 0x14ec5c98b65118a 0xf6c41a4375882a 0x2d9440386af0912 0x105629d81eb0976) (w 0x14ec15e8005159e 0xaf400280d716ba 0x124206bcb5d0a76 0x96442f839f002e)) (q (w 0xaec00286e8873f 0x35c1cf841b0a76 0x35e29d84bb16ba 0x1c141a283f30cb5) (w 0x2b0c46286e904ea 0x226c49684150a76 0xd4c41b0352 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,623993719151244479538979348567),(3,26296534923593984359268377),(6,1867911),(9,1867915),(10,16913031354),(11,1867923),(13,15302000656),(19,1008928924963815577),(22,123315045737123898500702274),(25,126456052375695),(30,1121529912039489715),(33,31240650926959899702097563424307535886),(34,19647258389713345988182033),(36,3367548648892260790728930442054176270729756678),(39,2515266397298923014271456770277404),(43,1071986468854382766),(44,138554707198038),(47,14508844000472858901004305),(48,1116958680366063631),(51,16624574905800796888285198),(57,138546787524705),(60,138554572243041),(67,100615380738087),(69,34457485285851971472023562),(71,138554572750960),(74,116009685147786),(88,8154384206473894936712),(99,131956429209654),(100,1089973374204067974),(104,6491118844266153468700924303376398),(105,100061396852759),(106,100059182391311),(107,72846045777535261981671577),(108,102814740168782),(110,131953878376506),(112,16912957518),(113,1094502266088243278),(117,188022327369750),(125,102265051635847),(129,25942769225122153478127861994331950864809295323162),(130,16241942714),(131,131951596675096),(132,16912375838),(134,102264246083600),(137,299598114081900267279946555406),(157,85771571437601),(163,7158165463545855164550),(173,108202698242195238399959087),(174,16913416378),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(183,113643491624268673533354039),(184,14905419600110310195234),(185,195),(189,2064570),(191,10846928735012546469894),(192,1094496770007195795),(197,71939609680754869359984774),(198,1080990361252012111),(199,126455515504774),(200,13208332681419566997542),(207,1342104577746755594),(212,5050916746116275504429019960885401),(216,107295856132375647535620130),(217,4612122915974116999197),(220,9150404801458388541468),(221,1116992768381034553),(248,16616688732438838669006218255830958086),(251,136351656190009),(253,11289920813158069854226),(254,11289920815357093109778),(259,1080949678986092572),(260,133053122240658),(261,8929061901822569136274),(266,100065222729782),(267,511805285337479959051515661745160391819330),(280,15302320278),(296,11843201539279130247199),(302,1445673074652561422),(303,9150454358654328242328),(306,299610809352780439751368310816),(314,15302098972),(323,16107995248),(326,1062973771840176302),(328,123617277192009961460531234),(329,657601420891922529),(330,1116992773347090489),(332,12987052816778924843040),(338,15973564586),(346,871585959133831136440144814112),(360,125356943564954),(362,93698687838172068329078806),(368,702630266581557309),(369,1139532765811146906),(375,8781690634857973473415),(377,8966189604093008986312),(378,8486502191235264069766),(379,139104396017887),(385,133606300901577),(386,1004414329884655786),(387,102265051004955),(390,181424519471114),(396,16711614643),(397,122059885224090),(398,1135039063466459306),(400,7084252339176946802719),(402,105565599457344),(411,138555110080632),(413,105565599539264),(414,2535581007851665233704727221649425),(415,26296202859679909463449626),(418,702640713216827423),(419,12618090908207934595091),(420,1522279351851835410),(428,1089988771796639890),(429,138555109621880),(432,1080966175620202523),(436,133605831155925),(438,138554908754131),(442,123160269111470),(444,1135030261869674529),(461,240186664156269352916145717279),(467,9187505488733838868674),(475,75264561522086766211317954),(476,8412728726838417309849),(477,9187505488733100589209),(481,1085473625417654417),(482,1121522216330772632),(485,102258474082319),(492,8855274904080005603375),(498,8265010628270916247648),(501,1139543211842683054),(503,1941675),(504,37783396393906147640672288),(506,10551974491763392094230),(511,4612122915974116933661),(512,1026942224498704541),(516,9335079445721964413122),(517,8412692696941886718105),(521,10588894999310626013198),(522,1085490118696329361),(528,16174817326),(535,23757471843),(537,16242229475),(539,125903880405126),(541,108202661326189092844003375),(542,206716307021912),(553,4827785482278861670450123736801302),(554,1094505566905884838),(560,2434149150677748454006948261855266),(561,2434166482744992868098160277864488),(566,76171514204273412019093688),(567,9150670557827942875336),(569,1139547611231699126),(582,2535581007851665260734022372622370),(583,16912072763),(585,307042076661049923723839471650),(587,132507124736170),(590,138554573168844),(598,1116998270905163831),(601,1523827),(602,16175186149),(603,1035953270970310830),(604,139104396001450),(605,132507124932784),(608,132506990739505),(610,13208395741161340067878),(617,819738700904062999),(625,13872496542212319518776),(628,138548666589208),(629,13724936101522781667380),(634,1139547061408858300),(635,136355885498580),(636,792357796324418850233786949664),(637,138555110105300),(651,224308694499386),(658,7627097172625338603273428251639856),(661,1982578),(662,136355885326525),(665,626468993438280442822187745312),(671,2028448957264014187361744988487686),(672,14647012050793696149510),(673,14315123789751604543522),(674,2312442300355490579888528234397714),(675,14942159955973048975366),(676,15089733908562725388294),(677,15089887040847405711394),(678,3449143),(679,1445717610041507888),(680,3514655),(681,3547439),(682,8781492448434473541767),(683,3449113),(684,3514649),(685,3547417),(686,163425615864559321056148537350),(687,282270278373146871828672757766),(688,3416349),(689,123314123386407214178123805),(693,9150593972441799458873),(694,3547423),(696,14647165183078376472610),(697,14794739135668052885538),(699,217711624732730),(701,3186983),(703,3186987),(705,828762948495417479),(707,3481903),(709,2810191),(710,3186995),(711,133051108532248),(713,3055923),(714,1589801458478759958),(716,1400676665629884454),(718,3547447),(719,783706608773414958),(720,2629947),(722,9150548930945954291766),(723,80273610948675),(729,3547457),(732,219910647988282),(733,307039356319737415769300418588),(734,3252579),(735,14942313105852063088706),(736,15052993570294320398402),(737,3187019),(740,3481935),(741,3514703),(743,3187027),(744,3318099),(746,3383639),(747,3449175),(749,3514711),(751,16175087821),(756,3514721),(757,3285347),(759,80273610948638),(760,1035908187906162790),(763,3383655),(764,3449191),(765,132506990731465),(770,9150675058121249792105),(771,102816082608270),(772,2271889873848535090615370251567138),(773,1080944184179867760),(775,3088753),(776,96723400612527874823880736),(777,1134987379708313724),(780,1819518576525467666),(781,16711983320),(784,36574286124867380446691360),(785,1116972981198831736),(788,139104865443997),(789,16980123835),(791,3579060201952221806617),(792,1949921),(793,3416445),(795,3088727),(799,1117024657037074511),(800,7627097171416228316220263823319101),(801,8855301942176215605295),(808,131955757809750),(810,10551893420373096783894),(820,684627416971264024),(838,138553499009120),(842,12349497464),(851,86441406191725022686732313),(855,1867955),(871,1425454),(873,819735405792378934),(875,837749804301860922),(877,864771402066083904),(878,11806208973589243494429),(879,1035943925054292115),(880,138554706690072),(882,80273610948686),(884,1753174),(885,1008886590141939808),(887,4464634531228745654297),(890,1135043461848514738),(892,23879015370781403396653070),(894,16175128798),(898,2064508),(899,2064499),(900,136347495833697),(902,67102135172563114608607318),(903,12987070831177165439005),(904,13023793146800791306265),(905,1080959577744744497),(909,73450582312183234219262006),(926,963853886832238615),(951,139100771704989),(952,1013431975707648145),(958,1445722007819452472),(995,1135040156803350662),(1006,133605160050886),(1007,3383583),(1008,2629919),(1009,1445673074652561430),(1010,15302328503),(1011,9150621011627119288416),(1012,1445681871819456550),(1013,9150666047626010296409),(1014,2941215),(1015,1292568830941724704),(1016,102816283074587),(1017,3449209),(1018,299615645461891771489036132384),(1021,16980385952),(1022,3383599),(1023,13872496542763753201752),(1024,2892063),(1026,4464580488031405129753),(1027,1867947),(1028,15973753047),(1029,1121528814340243657),(1030,3481959),(1031,100617260548153),(1032,925793),(1033,11142297321521979711530),(1035,102815746203675),(1036,11806425149669892284448),(1038,68916963040788673358667911),(1039,8965991420966902775942),(1040,1364608281359892494),(1041,10551974489564368805902),(1042,16980517096),(1043,15101296800),(1044,9187564043226314105007),(1046,1139543212849643722),(1047,19647258394216945615552526),(1048,1013431975439237273),(1049,64684283546847403920375894),(1051,1445681871819423758),(1052,107214867234971),(1053,14899970243),(1054,3383607),(1055,36574286084320138514333728),(1057,19647073926779507122053142),(1058,2810167),(1059,1292563883072208918),(1060,16980418780),(1061,139103322226848),(1062,2810143),(1063,26599578080260235488083990),(1064,2547999),(1065,1292563332980850710),(1066,16107962398),(1068,1139536064882999490),(1070,2892119),(1072,14315123807345938333762),(1073,16980082875),(1074,16980418748),(1076,626470506440229363530265460768),(1077,133606032556210),(1078,103366643826827),(1079,29319845722916825407553568),(1080,999917878961684627),(1082,1071959527463968934),(1083,122060220686486),(1084,1139547611231699122),(1085,133606502359210),(1086,19647258394225192422604814),(1087,9298280537558256320614),(1088,2744607),(1090,2941271),(1091,26599578080260235488075790),(1094,1134992872366907451),(1095,8486340029205837258813),(1097,130857387450534),(1098,19647110820264355939139598),(1099,14508844000472858901004302),(1100,1035930179346415643),(1101,16711983288),(1102,842274297670213779),(1103,72846562308902719162171568),(1104,3481969),(1105,7626978365444732549724533231452185),(1107,8412683687543608795336),(1109,16616688737389691836617105506075492358),(1110,1693488165703065656),(1111,13872496542762679066649),(1112,132507124990001),(1113,19647258394225192691040270),(1115,67132504457827065467285634022837059613),(1116,13872496542762075086873),(1117,13208332681418425950255),(1118,130857051578507),(1119,79172421296206),(1121,13872496541113814548536),(1122,1835104),(1123,139102985822317),(1124,139104597450972),(1125,864757652734271518),(1126,76472970805837486410498242),(1127,999917328333758611),(1128,136355885498585),(1129,19647258430258388293386262),(1130,102264245985338),(1131,1139547061072363632),(1132,999920077649698963),(1133,26296202859679909463449614),(1134,132507124957233),(1136,14899765402),(1137,1035911484024561697),(1138,15369650290),(1139,133605092835482),(1140,8412728729038313152706),(1141,70428341721278438826328219),(1142,68916963067816319242567830),(1143,1080969473349509184),(1144,8412728726839155589314),(1145,9187505493132019597506),(1146,623997044361412295409798979800),(1147,1026944424931295426),(1148,13872496542762007986201),(1149,9335174029561080512725),(1151,8486326530506415587462),(1152,151046518514938761147261861910),(1153,9298280542513307254996),(1154,1094477526070509718),(1155,1094477526070542490),(1156,139104060383445),(1157,1094496769738989718),(1158,139103120760986),(1159,12986944727638752886809),(1160,76473708765680675019522236),(1161,999917328870744214),(1162,596759038729228549665967243296),(1163,1080982122229792827),(1164,26599578134303431016529942),(1165,1292586425544015904),(1166,10551929440923711389721),(1167,1094498968359362743),(1168,1013431976714576017),(1169,134156727935186),(1170,16926990841650492131688462),(1171,11806479192865420607517),(1172,136904298913997),(1174,869297544769020057),(1176,26599578134303431016529945),(1177,5756068777307792465944),(1178,139104194674893),(1179,1099011914909311159),(1180,130857051701387),(1181,1544765462205054998),(1182,102815746965565),(1183,1292563883072307222),(1184,16926990841650492131721238),(1185,26599578134303431016497166),(1186,26599578080272879938953242),(1187,1094477526070411403),(1189,15839559903),(1191,1013431976445812881),(1193,999917878962176135),(1194,113647329078528383396937784),(1195,69521425955105635693035714),(1197,136904298954967),(1198,1035929081647349934),(1199,10551929453568162258970),(1200,13208413754460270772294),(1201,29319845722928921511723030),(1202,1892574),(1203,71939646596776410226426050),(1204,1121530463808970968),(1206,15101214925),(1207,122060556353741),(1208,9298276039463033012434),(1209,1974494),(1210,1121530461929537689),(1211,8818566106408933826770),(1212,122059885076619),(1213,11437373169657520209951),(1214,139104530301141),(1215,36573843362462369485094944),(1216,869297544366366874),(1217,15101296856),(1218,36574286084320138514137113),(1220,101167352135815),(1221,7584096286),(1222,8523395679382683443335),(1223,105560700362816),(1224,16106922014),(1225,71938244446040934288015515),(1226,963872585039691799),(1227,36573216146123571549315086),(1228,7626978369070845925781767211909152),(1229,849303339624973870246088081440),(1230,9150404794861318774800),(1231,76473745632148872733720770),(1232,122060555313227),(1234,999917328870269063),(1235,9335169527061703000269),(1236,29319845722916825340444701),(1238,10588822942266880737311),(1239,11806461196059701379097),(1240,8892402627248079315142),(1241,1085498367919333575),(1242,100954161410866409458188302),(1243,29319845722916825407619104),(1244,1949911),(1245,122060556165259),(1246,113643491673817066601381971),(1247,12618099930801560543254),(1248,1071983720075436198),(1249,1139516821147566234),(1250,846837428314321367590311813142),(1251,139104395952316),(1252,8523395679932774531207),(1253,8929066404872709161106),(1254,9335137990867450216649),(1255,139104395927753),(1256,11437508310082001494038),(1257,103366643654795),(1258,8412715216039937900698),(1259,133056008208589),(1260,12618036865563303231567),(1261,1974497),(1262,138554573177027),(1263,626472622208469602207538938050),(1264,1094477526137757862),(1265,138554573168861),(1266,8191327264457543041159),(1267,139104395731089),(1268,8781695141208057626798),(1269,9335119975917305544858),(1270,8523395679932774801543),(1272,1094496770006950035),(1273,1139540462862344349),(1274,139103389196475),(1275,133056746307754),(1276,1139543761531543739),(1277,842273746773524627),(1279,133605830877331),(1281,10551785325185745502233),(1282,76473745663674070997852354),(1283,8966153550553824026798),(1284,1094478076094898330),(1285,13097638680886774136866),(1287,68916962982239678911193242),(1288,123616834470152191827386402),(1289,1139516821147631786),(1290,10551929453568162258958),(1291,134156727894231),(1292,133603213631627),(1293,8966117537701804040339),(1294,1121529913046376658),(1295,9335137994166119268546),(1296,1094477525197996179),(1297,139104396099760),(1298,1490998),(1299,1042470036902331519248535846944),(1300,842273746773524594),(1301,1089988771796639923),(1302,125356876316829),(1304,16175055023),(1307,102816284008602),(1308,102266796220470),(1309,4464548965583463874585),(1310,1445681871819456526),(1311,123615100291544634567647238),(1313,8781672607813335302286),(1315,1094478076094660755),(1316,139100771664029),(1317,103366643802266),(1319,133606166700245),(1320,1585388571379564576),(1321,71938244450550581296488618),(1322,1008906933858443360),(1323,67707852753721205614714937),(1324,76472970805837486276231322),(1326,9298167905236373741599),(1327,6899906535768877908119),(1328,873796744135131270),(1329,8966135551548611543186),(1330,8486502191231237513350),(1331,1896081971361939512),(1332,16107962512),(1333,133605831139506),(1334,71938244391981243870298246),(1335,8781668103664690380938),(1336,8781690629910171271334),(1337,139103052611612),(1338,599232499111764944048062873734),(1340,15369437304),(1341,11031603344631304355874),(1342,1049460773398061206),(1343,1445686270402904102),(1344,1017935575335125146),(1345,8781690634858845749391),(1346,8523422700980447428758),(1347,599230082293228958457462407307),(1348,1089992620221554834),(1349,8486511180284925698087),(1350,626471110534659216713761439898),(1351,123158188138560),(1352,79170139185167),(1353,9664061455),(1354,1008911877231206464),(1356,69521499588903459315114023),(1357,255042247670909129261354000398),(1359,131956429291584),(1360,123152886259742),(1361,15033311262),(1362,15101173914),(1363,15368855649),(1364,15369764977),(1365,117655328268374),(1366,864753256096997423),(1367,105557411618831),(1370,1523770),(1371,130857185968303),(1373,131956764057679),(1375,102264245854266),(1377,30),(1378,79172421148702),(1379,1572928),(1380,105562780868672),(1384,1094505566838505638),(1385,8486466149785069477952),(1387,963870386016215063),(1388,68917073752784360724512928),(1389,73450730043779953600913542),(1390,131954281029696),(1391,127558852591782),(1392,1826902),(1393,83570467209233),(1394,1071980969685639343),(1395,16617053857906804223007045228454862882),(1396,67103352950441142543122578),(1397,9298023807093816131738),(1398,122060555919499),(1399,123709958062113),(1400,123709890822174),(1401,13577348635934797389872),(1402,111225640025577860217970735),(1403,1013431976446140561),(1404,1139516821147680944),(1406,914332989407846546),(1408,16240828446),(1409,139104597450940),(1410,999920077649698973),(1411,133606166700233),(1412,16911917086),(1413,16912957470),(1414,1121502422369714342),(1415,9150422813659485626426),(1416,9150404799260976144438),(1418,1008923974476701785),(1419,1117015867252736089),(1420,1121502422637977753),(1421,963853889651286094),(1422,70428415494743934782554306),(1423,1080947479962837016),(1425,1818799),(1427,68917073752778312739192985),(1428,15503966383),(1429,122056126210131),(1430,1085498367650685073),(1431,15100805277),(1432,564568668182836499153134264473),(1434,106115288473654),(1438,1071953480082636839),(1440,1135033558256771143),(1442,106113677533214),(1443,126453501796454),(1444,102816082411559),(1445,126458870505574),(1446,9298276032309361516649),(1447,1008885483583037465),(1448,130857185960078),(1449,2031736),(1450,9039904513996642492566),(1451,819740354534367366),(1452,123709823729818),(1453,846779546229465235),(1454,16980517040),(1455,9298276039463032807607),(1457,133048558297105),(1458,227),(1459,1026927378876678278),(1460,1094496769738989703),(1461,123615100178952994481725446),(1462,999920077112828061),(1464,9298023807094353002650),(1466,1094478076094898346),(1467,896317493198766215),(1468,1094477526137757831),(1469,125356675096726),(1470,1026921882392518791),(1471,8781474434036232470663),(1472,968375087236792467),(1473,1040432681274720431),(1474,1022438075786420378),(1475,56630687883294),(1476,11437499272096421175318),(1477,1245208),(1480,9298253493974353764530),(1481,78),(1482,1035927975088218151),(1483,1884262),(1485,255032272593907155633241767950),(1486,9150620988537844391975),(1487,1094500068206264470),(1488,12322780866295170981919),(1489,100949106358957323512569887),(1490,11437373169657520111647),(1491,11806425149670160719904),(1492,7932973744041330139274),(1493,1008859096243494927),(1494,23878056036510077672480790),(1495,138554707279968),(1496,19647110815760756311769105),(1497,138555110088899),(1498,1099011913835569335),(1499,8191327264458147258515),(1500,10551749296938616569873),(1506,564568668182714883271296229521),(1507,15101075613),(1508,123709957603485),(1509,9335137999663945719984),(1512,15237276345301798739990),(1516,133055269781590),(1517,1013430876934217881),(1518,123709823795354),(1522,75264044999740252650471581),(1526,122406174417886809864421391),(1527,963870386016665623),(1528,1292559484488859662),(1529,8966189603542111928454),(1530,1085498367919120529),(1531,16980516913),(1533,1013431976714248337),(1534,11806461178467179749408),(1540,136355548954721),(1541,102816283967627),(1544,1292558934397468686),(1545,14206428078128464511811598),(1548,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7424a88651295 0xad215dc02706ea 0x106c3748a151002 0x2b0c51288c5068a) (w 0x2a4c49681a90576 0x9c3678375082a 0x1abc09786568353 0x3d4374827d0086)) (q (w 0x10c37442b58836 0x2b0c15a813b0836 0x8cc1598b35118a 0x35c0e68a930352) (w 0xdd401386cf082a 0xc7455d88068087 0x18ac5c98b65118a 0x10c1ba80270a76))) (q (q (w 0xa3422187e48087 0x10c12980d796ca 0x39431d413b804e 0x9cc4ae41a98c8e) (w 0x110c4dc89670906 0x2d940b982dd0882 0x17ba146c53b0fca 0x5d406c859f175a)) (q (w 0x262413e886d0142 0x1215ac22b0452 0x14ec35786e910ca 0x4740e689b9056a) (w 0x227414682b9056e 0x10c129853b0276 0x4ac3374005804e 0x50c33240278262)))) (q (q (q (w 0x4ac5c540438262 0x4ac09286628277 0x199409b86888287 0x179452841438286) (w 0xad643287e4851b 0x14ca143c7bb050d 0x38a15bcb53092a 0xfb410b845b08ba)) (q (w 0x1fcc2f28793121e 0xce419a851505ce 0xfd431785670fbe 0x1d8434c8795060e) (w 0x29c19787350f16 0x6dc14e80d681c7 0xba43e442b5856a 0xd1619788870577))) (q (q (w 0x2e4c19783eb050d 0x1e421bac1b7053a 0x137c49140e381c6 0xba447c87d10f92) (w 0x18bc3f985150682 0x1d041b085671262 0x38c19786a70fa6 0x10740db8005020e)) (q (w 0x8cc43182b70a32 0x10740db8005162e 0x1ba415a825506ea 0x19d41d1879481c7) (w 0x1fac15bc32f056b 0x2b0c20d80e286eb 0x10740db80050286 0x2e4c197828681c7))))) (q (q (q (q (w 0x101c29b8495073f 0xe8c3a243eb8542 0x2b1c1f580e287eb 0x1abc4038a1281c7) (w 0x6e32b801a87d7 0x105634383a30fb5 0x1b321fac3f50cd9 0x19b221ac6870d4e)) (q (w 0x10d428986b30d4e 0x247221ac5ed0ada 0x1e5a22fc675060e 0x2b0a1f9c69907e6) (w 0x145434144658276 0x6dc06b44918cda 0x24dc28887be81af 0x1f943828b65088a))) (q (q (w 0x144429540d781ae 0x1c145b28b5f0933 0x35c12a849b82f6 0x10741ba841e81af) (w 0x4bc0a0866486eb 0x18f409586388283 0xcec3af41418282 0x38c06b8ac689ab)) (q (w 0x2d94357887881af 0x13ce0c6878e81c7 0x244510847b123d 0x125402b447b8dbe) (w 0x1bf4219850b893e 0x149e0388a9a8a1b 0x14ce15380d712e5 0x2c1413e82e31455)))) (q (q (q (w 0xdd2171c0f5080e 0x37c1f481151002 0xc1a1bac3e707be 0x15be08c811500e2) (w 0xf7a2bac36912e1 0x2594503457988f2 0x8042cbcb910b13 0x126624c87048b3f)) (q (w 0xfd61fa85130829 0x168e3ea85110fa1 0x16d620f832f07e5 0x16de038848f0795) (w 0xcbc3c985110f2d 0xec53a45a38b46 0x12da105c6df0416 0x1e9a2e9c2551136))) (q (q (w 0x345b345e18a22 0x1d022f1c01302e6 0xc041e445f3922e 0xe7a1e4c3870716) (w 0x2d5427b45338a66 0x219440344f791a2 0xfaa300c29d16ea 0x144c34343eb90ca)) (q (w 0x4bc00d46038cda 0x187628980788c2f 0x1aca312c32f0f1d 0x2a244bc462d9602) (w 0x20840df46359376 0x9d635082748caf 0x1bf414e8865096d 0xf244bb8368896f)))))) (q (q (q (q (q (w 0x2da21b4c35116d2 0x6dc321465b8836 0x134e10d84d28c87 0x2d6a179c4a505e5) (w 0x4431a468b8126 0x118621c84608c6b 0x1120a2c1451789 0x4b45d84045825a)) (q (w 0x1b464708a0e8d37 0xb8a0f8c16303e1 0x226c23642e3853e 0x1b9e22088ea88db) (w 0x155210bc43d042d 0x18d40ae4555894e 0x12ee25d889e8c6b 0x1bb655a85150a55))) (q (q (w 0xda61a8836905e9 0xcf2378c3511349 0x12c427384e5049e 0x1ce2127c5010a0e) (w 0x14cc5d7433d8a2a 0x2d04549888689cf 0x2594280c6cd0d0e 0x181412747018a22)) (q (w 0x15a43f988a112ca 0x77405381190ace 0x1bec34187d100c6 0x1b243bd87d90cba) (w 0x93e19b80590e02 0x164302c3990dc1 0x1402127c337049e 0x140612785110dfa)))) (q (q (q (w 0x1bf43e582e90f25 0x19743418063110e 0x181412785010d92 0x5540a9833700b2) (w 0x260202cc11d09ce 0x165c39c424f81ea 0x6dc3d9851314aa 0x1b1219bc53300b2)) (q (w 0xe6431c44e7970e 0x1cfc17487348a03 0x2d04289859f0b2f 0x4642b385d706fe) (w 0x14f40db84a51526 0x144c2cf89948c0b 0x1a1a341c0a70d0e 0x2c3c28987db0732))) (q (q (w 0x6dc34186050b3e 0xcdc0aa81531586 0x1cda19bc11d00b2 0xcdc3d385130b3e) (w 0x1b1a02cc059036e 0x14543594337968a 0xcde4b983368b3f 0x55a302c3fb1221)) (q (w 0x37c4e1415785c6 0x15b40df81170336 0x122c25886150aa6 0x7343d684f50fce) (w 0x55c1298af9096e 0x14cc0db865300c6 0x55e02c829d023a 0x221a129c2e90f11))))) (q (q (q (q (w 0x2c5c33c82531756 0x25943d58157029e 0x14cc3cc8337023a 0x55e29987af067a) (w 0x55c02c829d0c09 0xb8e28a864684a7 0x26f41be44b78cba 0x2c3c3a287410e7e)) (q (w 0x2d8c3e844f58a2a 0x159c3f985d709ea 0x19b227ac0a70232 0x18c27a46058a2a) (w 0x25945ec84b70922 0x5540a982530a1a 0x16408e81b702ae 0x25943d54157866e))) (q (q (w 0x2c5c443867884a7 0x1c417483e50f32 0x25cc12987ad0f12 0xcdc08e85330f32) (w 0x265c0d4893084a7 0xf7c1018afc87cb 0x6a225bc4dd07c2 0xe6449883e500c6)) (q (w 0xf7c23c84b68353 0x1e521f2c34107f6 0x6a41c087cd05d2 0x15bc2b385d707ca) (w 0x2b8c34041a9814e 0x19440d4863907cb 0x54c4b989650c02 0x14f4129814d02aa)))) (q (q (q (w 0x16408e833702ae 0x1640db85d280b3 0xb3426b405992ca 0x6a6587873682af) (w 0x1992129c1270c75 0x47c35543379266 0xfe459344d78d9a 0x47c12944f597f6)) (q (w 0x59c5864253866e 0x1a540068013002e 0x95444d84fd02e6 0x212c19e87ae82e7) (w 0x16424c853307d6 0x95414e86ec84ab 0x212c46242558932 0x5ec1008b90853b))) (q (q (w 0x95402c82b907d7 0x3ae07587648573 0x6dc159858902f5 0xaf2159c2b904aa) (w 0x95402c82b307d6 0x164299829c84ab 0xfec424405984aa 0x2bcc30787fe84ab)) (q (w 0xace0ff816a853b 0x120a15ccb230d9d 0x26541be42bd894e 0x14443ea43eb8e6e) (w 0x126628887da8907 0x1962286c11f0d39 0x23c44ab456f8666 0x2ad22c4c35112da))))))) (q (q (q (q (q (q (w 0xd441ef45d38a26 0x109c0f584ba8c03 0x18ac24d41eb8852 0x182c14986ea8c1f) (w 0x194e30786ec8ca3 0x12de1a883fb096d 0x14cc462814d16ca 0x194c30786cf00b2)) (q (w 0x15e425b414d8936 0x18f225bc35107f6 0x94c19b86890266 0x1b3c25b80588267) (w 0x94e207842680b3 0x2e2c13a811f1585 0x23141298058866f 0x194c0a6853d0a66))) (q (q (w 0x16624d860f0d9e 0x1cfa0a6c32f0cf1 0xe543d642538a2a 0x1d1224dc7d30f42) (w 0x1fcc10b44b78a2a 0x1665918058842f 0xdd22bcc1ff1701 0xf22307c3510622)) (q (w 0x80c05f84db06e6 0x21c21e4c3551436 0x9343fa4653817e 0x1b6c30586690cbb) (w 0x10c35a46838be2 0x63c4824695804e 0x1b2423d80c48d93 0x11ee2d1853d094e)))) (q (q (q (w 0x10d42ea848f07d5 0xd041f4841f0bca 0x1ba418883e707c6 0x11ec367841d162e) (w 0x16d4388810687d7 0x107458b80f31322 0x23c1f580df0dd2 0xddc27d410788f6)) (q (w 0x80c1ab84db07c2 0x10d42b6845e86ef 0x3bc2da89910bda 0x23c083868306ee) (w 0x11ec02c86e90d9e 0x2c8c20e8b170b46 0x1272083c0590d2a 0xc440d389f71502))) (q (q (w 0x23fa1bbc43301f2 0x1a0a1f5c1ff017e 0x105221ac6cf06ee 0xfac21a83a30b1e) (w 0x2c8c34a810700b2 0x2864341443580b2 0xe8c50c866888bf 0x129c1e486cf08be)) (q (w 0x107421a853d0d2a 0x28ea21ac10700b2 0x1acc33286b5111a 0xf7c1ba80f307d2) (w 0xda418880a111ce 0x26e41a883c90d06 0x41c0ae8059083a 0x16434a84350d9e))))) (q (q (q (q (w 0x41e21a83f51646 0x1f1a1b4c18f13f5 0x2d41b4437586ee 0xdd6083837506d3) (w 0xdd21bbc1310d8d 0x146c43743759646 0x5b45af43c98a3a 0x14f425383691432)) (q (w 0x5741bac10706ea 0x148428f886e87eb 0x144c1e4873f053a 0xa7430e8746853b) (w 0x16436784d503b6 0x4c4585429d86ea 0x1641ba84d5053a 0x23e1ba808f1646))) (q (q (w 0xe5437480bd1215 0x41c1fa808f071a 0x41e0d08c0a811f 0x9f40ff89d302d5) (w 0x1644c741a1853e 0x9341978674853b 0xa7436786250fea 0x16434a82b7856e)) (q (w 0x66c14288b286eb 0x2a1a1e4c28304fa 0x2f44a380110622 0x231c57a43f586ea) (w 0x63c11744358ffe 0x1b3c3fa823308bf 0x4a1fac29d07ea 0x5a21fac3f50f6e)))) (q (q (q (w 0x9f613f827d03fe 0x1fcc45084350c49 0x21bc2d685af07d2 0x238413e8285055e) (w 0xa740ed808f07ea 0x10d607c83f58d9e 0x22dc20f83630b7d 0x1fcc2d485e50ffe)) (q (w 0x159c3ef83350672 0x3dc1494363822a 0x2aaa1fac3f5086a 0xc444fb4435817a) (w 0x1b240d380130886 0xfd41ca8375086a 0x11ee05e8832886b 0xfac141879d100d))) (q (q (w 0x10d423d870d03fe 0x10d61fa839506ea 0x3e423d80f70e19 0xdd41fa8395086a) (w 0x1a2435c81a086eb 0xdd4098813d011e 0x3c434441a1853a 0x1a2407685ee81e3)) (q (w 0x4f409881a101e2 0x4a076c29d06ea 0x14c2078c0ed0f76 0xfa426f83e308ee) (w 0x6861268a3b107e 0x1a021bac7e9055d 0x126c14281a106d2 0x7fc1f5827d0506)))))) (q (q (q (q (q (w 0x1074078860b0032 0x3b402c8759011e 0x3e407b860a81e3 0x1d641bb80ed01e2) (w 0x258a076c05901da 0xf9c1f1834107d2 0x1ba41ca831101e3 0x68605082b7017a)) (q (w 0xfa420389a90d31 0xcbc39a831107c6 0xd44105427d83b6 0x1ba4105c3870712) (w 0x1b3c13e838d072a 0x101c447886e84fb 0x9f44c742b787d2 0x3b404780590342))) (q (q (w 0x263c098898a8343 0x1b920d0c0590342 0x59c116427d816a 0x63c116436982d6) (w 0x1cd428a87930406 0x238433a827d06d2 0x1fd4119824d065e 0x2e7c376418f8d9e)) (q (w 0x194c334843708f6 0xe341ca83a30dd2 0x286c374418f831e 0xf8415b838d072a) (w 0x17c428a87cb06ae 0x3b4047818f0e7e 0x1b3c14e81db0342 0x18b420389f0831f)))) (q (q (q (w 0x4f409885ef0d12 0x23c0d0829d031e 0xe1c374418f81da 0x1ad20d0c38d072a) (w 0xd8c331422d8642 0x19ec33386710cca 0xf7a13ec7f5049a 0x4541a087df051a)) (q (w 0x2f437489911232 0x8cc22f80a104fa 0x3cc02a80df0fea 0x63c02c86cf131e) (w 0x45c038878e80ab 0x223c15785a90fbe 0x76c06f80550d8a 0x1b3c076898f01e6))) (q (q (w 0x124202ac18f00b2 0x28405e86650c1e 0xe8c374820b04fb 0x3b402a838d072a) (w 0x82e04886e480ab 0xabc1f682170b59 0x1a6428a828b1352 0x85e22e87350ec2)) (q (w 0x3bc203883b06d1 0xcd419c820b042e 0x14643fa8233065e 0x82e367862503b6) (w 0x85e048847b0cd1 0x68404c83510191 0xe541d186e9042e 0x63c4c780550416))))) (q (q (q (q (w 0x15602c808f01da 0x1a22047c0f30d11 0x4c404785ef01de 0x63c4c78055027a) (w 0xba43c8405580b2 0x107c2f285d506f6 0x1ba424d834107d2 0xc4447383e707c6)) (q (w 0x1d0420e85150fa2 0x23e02a87c901da 0x45c064c0710f21 0x63e15785a90fbe) (w 0x107c19483ed15cd 0x1ee43bb86f7031e 0x45c3ef85e50516 0x17cc17a418f80e2))) (q (q (w 0x9240c7849b04fa 0x16a415689af0656 0x1e4403881170fbe 0x3cc36386a50516) (w 0x1b3c20e808f01be 0x1543a080590eb2 0x11e429e408f81da 0x80c1ab84dd07ce)) (q (w 0x182c3a085150fa2 0xa2c407883e81e7 0x3bc26d86a509be 0x2640d085150fa2) (w 0x182c07980970122 0x1d0402c8759011e 0x1d641bb805501da 0x24e202ac05900aa)))) (q (q (q (w 0x152047c4a7034a 0x7fc14140559646 0x145439a40ed8346 0x4f4098868881df) (w 0x4c435d40f3845a 0x101c1f0413d8e9a 0x1d5c09886c4831f 0x1b6c09885ee8343)) (q (w 0x15602a8c08834b 0xa0c24482cb02d5 0x1d32105c0ed0346 0x144c2cb421795a6) (w 0x26426e422d9682 0xfa41ef4097812e 0x25cc02a40998682 0xa362db8b0a84fb))) (q (q (w 0x199214ec11d0ff5 0x19d215bc6c70cba 0x149415543218252 0x17dc2d9860d0c3e) (w 0xb241c142ab8bfe 0x2fc53242c9859a 0x20640ed8836866b 0xd8e1a988d88673)) (q (w 0x2fba1b4c31107bd 0x854394437789a6 0x23c41a8896c842b 0xfae1d2884913be) (w 0x1f221f6c3990ce9 0x1f21fac6590666 0x96c44d407d80b6 0x27e04f80da84b7)))))))) (q (q (q (q (q (q (q (w 0x1c5a06dc4ad0e2d 0x1ad455787571736 0xd40188388886b 0x4b4091863a806b) (w 0x117e56286c6886f 0x50433c8b4f0d7d 0x11de30b88c48283 0x1baa09ec13d0f11)) (q (w 0x1e43d9447b865e 0x19bc08f86b480f3 0x4a4331448f8d26 0x1356197873889a7) (w 0x1d2a28dc24508a5 0x18fc3d8451f8252 0x90c0bc82208a4b 0x163e19787b282f3))) (q (q (w 0x134a2cbc14b0851 0xcbc3d844d38246 0x16d6176881c8b47 0x1d4434e81230d7d) (w 0x7a40e440f381e6 0x16de42381148393 0x1a222dfc0c113c9 0x123c2698665026a)) (q (w 0x123e477874c826b 0x10a2170c2e10f2d 0x8f439444d3875e 0x5f432245f38d02) (w 0x2edc574460d8cb2 0x185e44088228c1f 0x1cd426ac4d50e81 0x18b605286548c3b)))) (q (q (q (w 0xab40e6828514a5 0xdac1b889568ccf 0xdc62c7879686d7 0x2c8a33dca93037d) (w 0x5f439446838832 0x1bee0ed86a58f92 0x1c060ed83cb037d 0x294386c8470ca9)) (q (w 0x1a2409c863c8e23 0x199e33382b08273 0x1c32388c17d0e21 0x2dd238fc0a5048a) (w 0x2e9a029ca0900a6 0xa1441747378fc2 0x4e621b81388e87 0x89c0b580310395))) (q (q (w 0xc45bf443783fe 0x55e16781568eb7 0xdde56b83770d61 0x19a3b6c03b16ed) (w 0x1c4443477b82fa 0x1e6e42683808f27 0x1e1c38e88db0d75 0x1b1446d87268f3b)) (q (w 0x20e447047a38f3e 0x1e9e03281188f4b 0x20ba1b6c36d12d1 0x17023d7c06503c6) (w 0x134a1cec39d0742 0x106c19a43a18832 0x17065f88118866b 0x20429f47bd80c6))))) (q (q (q (q (w 0x64c455436586ca 0x6fc042804b0052 0x154c08c81170382 0x15220c9c2130ada) (w 0x6fc04280290096 0x1ff432a81170382 0xbd2014c0710fbe 0x1182025c00b0dbe)) (q (w 0x64c15740858332 0x4520c9c5b30562 0x20605180cd0102 0x342043c0870381) (w 0x109a051c5b30aa6 0x2cc421340d191ee 0x16a430888f8837f 0x9342b387df0fe6))) (q (q (w 0x1fcc2d4899888c3 0x7f229fc5670fbe 0x2e9a275c4eb0b26 0x2441414593852e) (w 0x7fe0ff822b03fe 0x1d42076c0f701d9 0xbc03f40d781ae 0x36e14a80da805f)) (q (w 0x260a308c1290d4d 0x268419346df87f6 0x15a42eb85c90702 0x1efe50a80b30ace) (w 0x210a3e3c0df0df1 0x1d323e5c0a50252 0x29c1be41bb8376 0x4a448e47d18732)))) (q (q (q (w 0x15b415687f10faf 0x46a3ecc1290b66 0x1fbc08b47e580e2 0x159c3ef8a268fd3) (w 0x1fbe197876a8fd7 0x76c40c80711479 0x1fde20b80048fe3 0xce0e380330389)) (q (w 0x8220e3c1db0f95 0xefc4a7409b8136 0x10265fd8409077f 0x199e0d184a70ccd) (w 0x1902204c4170811 0x12e2320c4df0916 0x65c30447cb8346 0x6fe0a481be832f))) (q (q (w 0x1092304c30f16d9 0x187c45147f991ee 0x12ec21348018b52 0x145438a44bb8852) (w 0xfae1d583ea9007 0x203e1ef8afd07c1 0x205653e8b9f1205 0xab240dc399110d)) (q (w 0x14421b47e38fc6 0x1cba028c2270396 0x1d420e5c745047e 0x76c0de4027804e) (w 0xe041ae8348837b 0xfec0ae422786fe 0x195c13488b2886f 0x9bc12e82ae9043)))))) (q (q (q (q (q (w 0x976038882104ce 0x99c39b482b83b6 0x20ce0ed8821022e 0x195a41ac40716d9) (w 0x9ec06f86578336 0x1cdc08b48378792 0xf2441b80df050a 0x26fc47c43c983b6)) (q (w 0x132426686ee8e6f 0x20de11e82208ddf 0x1e6e059879b1429 0xc623d7c12d0f5d) (w 0x129c5724225844a 0x19ee321867a8633 0x1e4e174812b0f25 0x1afc41cc129004d))) (q (q (w 0x11234ac6950cf2 0x1f3c3518659052e 0x76c3af40458eae 0x2ab43c8483f8faa) (w 0x19544408ba09083 0x212e03886c4908f 0x14ce46285330d9d 0x122215ec1a30579)) (q (w 0xe7a42bc2cf0596 0x14cc46281b70842 0x10865498896873f 0xdfa042c2fb0109) (w 0x14ce1cb82fb8152 0x241202cc41700b1 0x1aea01cc03b0072 0x2d9443543218642)))) (q (q (q (w 0x216e1008907100e 0x5a40b682cd123d 0x1a2e5ba868b10bf 0xf22201c403134d) (w 0x29fc40c486380e2 0x21ae038819290cf 0x108a436c5d5137d 0xba43df486f875e)) (q (w 0xb941d385be8f7f 0x1ffc22e84c490e7 0x14e029868a898b 0x1a2e1ab83510189) (w 0x3fc36a87310ab9 0x3341348047003e 0xab408c8081019e 0x17742d9856d0ab6))) (q (q (w 0x29c094891906fa 0x1ad4090864881ff 0x194a09cc1390d26 0x106c30046538836) (w 0x115625284548c03 0x20e21b1c41b06c5 0x2c19a46938196 0x125e24f8496866b)) (q (w 0x255a2dac2d90b69 0xb2458e47ff8592 0x82e253820a9073 0x2b6216dc2db06d5) (w 0x10e40cb436b8832 0x14613c8050832f 0x20522c4c4190b11 0x13f413e48158762))))) (q (q (q (q (w 0x16d616e85b484fb 0xfaa16dc2d705b5 0x2fc02543eb875a 0x205629d88148097) (w 0x196a43cc3af0cb5 0x11c50a4881876a 0x1943cd48838aba 0x20c275488985d2)) (q (w 0x33410f821106ce 0xe6405482451172 0x187c2ee859d0ab6 0x266c1be40838baa) (w 0xd9e1ca86208423 0x1ac207fc39901fd 0x99435f44eb9196 0x942af42658d6a))) (q (q (w 0x2e944bd828f008e 0x16741568a1512be 0xe7a147c5b30ada 0x194561405980b2) (w 0x5cc02c439f8036 0x5ce20b896480b3 0x211a445c0710d99 0x143433c488f85d2)) (q (w 0x9343a2450d8286 0x81426e48918cda 0x4403b435586aa 0x8342af489d8016) (w 0x13ae27586ca913f 0x1f4a0e5c1cb0e29 0x228e3948759047e 0xade36282b70d95)))) (q (q (q (w 0x1972452cbab0d7d 0x1e4433a8795056a 0x32436342b58f1e 0x1a4414b87468193) (w 0x8fc469465d911a 0x12041f78488911b 0xaee15d879087df 0x285a240ca390e59)) (q (w 0xa8a244c859087e 0xf144328a7904b2 0xfec20388590912 0x1bb4276815709fa) (w 0x966442838082af 0x55c16e80e30dd9 0x436086866082af 0xa8e3e285130e75))) (q (q (w 0x13720abc15702f5 0xf84530809102da 0xd444a98311070e 0x1aaa1e2c41b0c02) (w 0x38a244c6910a26 0x1bb40ab817b1092 0xb6016841e82af 0x1bb6332824d0d95)) (q (w 0x1b22081c2f90205 0x196c37442f996f2 0x2c8a424c38d072a 0x105c27a4865882e) (w 0x1dc63b8836a89eb 0x149a1cfc39f1725 0x48c3a548a98732 0xe6440048ab8d2e))))))) (q (q (q (q (q (q (w 0x22d615d89449003 0x97e02c82a104bd 0x22de36583990cc9 0x107a190c3210e99) (w 0x179415782ad0206 0x15943ef85610b52 0x106c56d41038516 0x68c42b45618016)) (q (w 0xe1a2b2c4a70cce 0xd3620d834d0752 0x287a1d4c3eb0845 0x2d2439744038806) (w 0x11c2ae485780ba 0x2041108b89004a 0x156c2ce8823022a 0x1c3c28286270ada))) (q (q (w 0x1d24412875f09c2 0x107434983a30db2 0x2e2442b48c1814a 0x15b42ce88230442) (w 0x230456e4857814a 0x17b4313850708b6 0x1c5c3ae83a310ae 0x2b7242bc66f01b6)) (q (w 0x138422d875f104a 0xe8c31388af0a0e 0xbf617e836489c3 0x334110802500d2) (w 0x16744118115019e 0xc54270856d0ab6 0x1b643a48753083e 0x29420e86930746)))) (q (q (q (w 0x138c5f68618804b 0x208c040821f115e 0x15b42ad859d0fe6 0x1b3c01285ed0bce) (w 0x1d2434980a510ae 0x19bc1d1841d0db2 0x9606d87170eba 0x1bc21b2c4a515a1)) (q (w 0x207c51b44e18836 0x1a4e1df88f689c7 0x28406f88151371 0x184432a81170f3e) (w 0x19640a8867f0d8a 0x164c2d487df0666 0x1f3c20b8429023a 0x1dd4479884b0d46))) (q (q (w 0xff41fd83f70f6e 0x1dd447b83f90f1e 0x122c40546598f6e 0x16ac3198529093e) (w 0x142411984df055a 0x10a4235811d0a1e 0x23cc14b86590f92 0xfe447b87cf0d46)) (q (w 0x1dd420b83fb07fa 0xb92214c3e90f6e 0x2cba294ca4f160e 0x18c0c945ab8296) (w 0xa5c351419383b2 0xe541bd46338f9e 0x1a1409486ca8cb3 0xe643be88188de3))))) (q (q (q (q (w 0x2c544c2477d849a 0x1a8609186a08f3f 0x1ede1d7841915dd 0x1b0a405c0f3026a) (w 0x202a350c7550d42 0xefc3fc46c380b2 0xb9c2994755882e 0xa1413f865c8ff3)) (q (w 0x15d62ba89528cbb 0x2d42405c1e514d1 0x20143d84815894e 0x1dc240fc7210cf2) (w 0x17441a447718296 0x25ca1a4c08d0c32 0x103c41345d18836 0x68c253831c881f))) (q (q (w 0x18661ca870e863b 0x2945018245127d 0x212e0908bb88e1f 0x3421a4c4e50691) (w 0x275a068c4171062 0xdfa1dcc3b9075e 0x118a272c2e9072a 0x6660cc82ff09fe)) (q (w 0x28da17fc3170925 0xc4303431794c2 0x9141104031806e 0xbee1cc82fa88c7) (w 0x8aa249cbcb1191 0x11c045483184ae 0x60c0c2827c8117 0x22be0a98b2690af)))) (q (q (q (w 0x23063fd831d02b9 0x2e0a463c059158d 0x12945f948cb8d5e 0x30405f86da91a3) (w 0x220c08a48d980b2 0x19cc1d585889107 0x277c37048db8cfa 0xeac46d86730cfa)) (q (w 0x25921d2c3ad074a 0x20221d2c3a50832 0x18e41f2867d893e 0x236e1d2842287cb) (w 0x19cc30183fb0789 0x138a248c491074a 0x68c4bc84a71326 0x2e9c15786cf039a))) (q (q (w 0x4d408a87df0b52 0xd4448583fd0142 0xe9420c86730cb6 0x1994337867d0d02) (w 0x19a2271c6e10922 0x196c50d8201020e 0x41c3078a36820f 0xc2c33a88470d9e)) (q (w 0x242c47382e70142 0x199409a87dd06a2 0x10641d280df0922 0x41e27186e107fa) (w 0x41c14b83fd0cc5 0x236c1fd866f0d0e 0x106457b41078832 0x41e1f28107074a)))))) (q (q (q (q (q (w 0x12544e78909078d 0xa5e1b2852a8403 0x19e21b2c4730a55 0x29ac29540438086) (w 0x19e409d8664874b 0x186030865e878f 0xf9616782cb0631 0x159c0cd854d05a9)) (q (w 0xb560be81191826 0x1eac3d6845d103d 0xaea239c7b11516 0x6540e04491865e) (w 0x159c2a68177174a 0x41a0bbc5690b0e 0x183e1bb84e3814a 0x1f543e781dd1735))) (q (q (w 0xfec5ee467d80c6 0x18ee0aa863a8dc3 0x20ea26ec4dd0a55 0x13723eec41707f6) (w 0x133e1a0842d099e 0x1ef60ee81270f79 0xb4c20c83ad0ffd 0x9640ad42d3859a)) (q (w 0xc0c47b425985d2 0x138e271873c8607 0x14aa39ec8530f4d 0xf043aa45618ac2) (w 0x4d4350874b0eab 0x1e9e08e80f30272 0x1e9c09186970ea9 0x3cc09c81350d42)))) (q (q (q (w 0x1ae43aa47a7823a 0x3cc09c81350d42 0x13d23aac7a7023a 0x4e4350811d0d72) (w 0x13d23d3c13501e6 0x1a8408e87a71156 0x4e607981350272 0x13d60378b6b0ac5)) (q (w 0x158e31e81290c71 0x158c09f812d0cc9 0x58c0af8066827f 0x258439f406782c2) (w 0x21ec29541638e82 0x1ae403887628ac7 0xd461a8852a8d43 0x14aa26cc4d90a55))) (q (q (w 0x10c429544db89b6 0x1346268852a8863 0x14aa104c4c30411 0x13c429544ed89da) (w 0xd3e1a7852a89e3 0x14aa1acc4c306b1 0x13bc295435786ae 0x816102852a89df)) (q (w 0x14aa101c2030a55 0x130c21947a791ce 0x1ffe26189028867 0x14aa40fc91f0a55) (w 0x25f4295487b92e2 0x236e26188f49157 0x27e246fca050a55 0x281c29548e78986))))) (q (q (q (q (w 0x23d626189d691d7 0x14aa1dbc4c3076d 0x298c29548fd93e2 0x240e546852a91ff) (w 0x14aa482c4c31395 0x291c295471b8e36 0x1bd637a852a9213 0x14aa488cb5f0a55)) (q (w 0x196c29542f385e6 0x245e50b852a8cb7 0x14aa48ccb790a55 0x2dd4295491f926e) (w 0x24b64f0852a9257 0x14aa497cbb30a55 0x2e7c2954931976a 0x24de26189f69267))) (q (q (w 0x14aa236c4c308d9 0x130c27b41818302 0x248e491852a89ef 0x14aa0aec4c302b9) (w 0x130c31a45898b12 0x1b26364852a8c6b 0x14aa49cc9ff0a55 0x18042954097812e)) (q (w 0xf601e852a8c03 0x14aa1b6c4c306d9 0x130c21b4907920e 0x115622a852a886f) (w 0x14aa49fca090a55 0x216c295485f90be 0x14e029852a90b7 0x14aa440c8810a55)))) (q (q (q (w 0xe4295468b8d16 0x251e50e852a8073 0x14aa071c0e30a55 0x212429543c5878a) (w 0xd561aa852a9093 0x41217cc2f90a55 0x14a429541058986 0x21e643c852a8a53)) (q (w 0x14aa1dcc4c30771 0x242c29549499432 0xd361a6852a9217 0x14aa04dc4c30135) (w 0x130c20145758aea 0x1386270852a8807 0x14aa261c4c31181 0xc0c29548c191a2))) (q (q (w 0x14ae4ce86488607 0x1eca349c69317f5 0xcc43d94415882a 0x5360a6868091a3) (w 0x138a429c8530235 0x214258494d82a6 0x253e20d8964810b 0xe0a168c29b05a1)) (q (w 0x26cc4d843838836 0x255e5b2850a92a3 0x29c24acc0bb0dd5 0x50c35f43018602) (w 0x2e9c0ed854e8287 0x25c04989328a9f 0xb9204bc8ff074a 0x177c24a88ab12a2))))))))) (q (q (q (q (q (q (q (q (w 0x2c6c3c448ab8862 0x110c22084c091ff 0x67a260c1db0f76 0x226c0fb4951835e) (w 0xf0430d41f78466 0xff4582425b84b6 0xff4215461b882e 0x1174155815a9137)) (q (w 0x1eec3c682f3172e 0x1f0c36784c112e6 0x1c940fb825b057a 0x5ec48b891f0dd2) (w 0x105c12a87050e0e 0x110422282dd087e 0x27a20fbcac70886 0x96e220843f094a))) (q (q (w 0x7de3dd81f71551 0xfbc46483cd12e5 0x111421f8707093e 0xfbc1eb89728557) (w 0x7dc15588e5093e 0x2a9c3dd41f7887e 0xaac24f84b50557 0x2e5c22e82588557)) (q (w 0x96c3e180b30f76 0xd0401e86e912e6 0x1c1c26c88e5122e 0x111421f841704aa) (w 0x1ea4367878d0e4a 0x2b0c0fb80590556 0xaac43287a8807b 0x1f74204403d807a)))) (q (q (q (w 0x69437541f7807a 0xdf431b8506834b 0x966098875884ab 0x1a1c3ea87bd0cc1) (w 0x1acc095866c84b7 0x4e01e80128557 0xb9215ec03d0ee1 0xf420542dd807a)) (q (w 0xbce01e885885cb 0x23c21e6c03d1039 0xf4453440b807a 0x110601e88f2887f) (w 0x3200bc03d002d 0xf446d400d807a 0x111601e899e8887 0x287a1d3c03d074d))) (q (q (w 0xf446f44b5807a 0x100601e84008983 0xeda1ddc03d0775 0xf435743b7807a) (w 0x1abe01e89028c6f 0x2332383c03d13a9 0xf452c4725807a 0x1e3601e8a848ee3)) (q (w 0x2df23d4c03d156d 0xf447647bb807a 0x1f0e01e8b7a8f7b 0x2f9240ec03d1265) (w 0xf40a24859807a 0x8c601e8230828b 0xbda453c03d1295 0xf440342f7807a))))) (q (q (q (q (w 0x162601e8588900f 0x11ba368c03d0da1 0xf447b446f807a 0x236e01e8b50919b) (w 0x6fa46fc03d1459 0xf41b541bf807a 0x102601e840886d7 0x21ca2f1c03d0bc5)) (q (w 0xf40714873807a 0x14a601e852881c7 0x3421dcc03d0771 0xf440a40d1807a) (w 0x100e01e8402902b 0xc0a349c03d0d25 0xf44654303807a 0x22be01e88ae9197))) (q (q (w 0x25a168c03d05a1 0xf44744097807a 0xf601e88aa91cb 0x33a231c0a908c5) (w 0x33618a80cd05fa 0xbf63b280b301d5 0x1ea226dc52d09b5 0x1284198864b03d2)) (q (w 0x19c2250c7690ec2 0x140388ba10c2e 0x1da43b084a10e16 0x128620b82c30582) (w 0xac230bc5130e61 0x25ca455c23f17ee 0x1d22250c6b70942 0x12fc0e681e70562)))) (q (q (q (w 0x16cc30f850708b6 0xe541bd85dd0baa 0x192a25fc2c50582 0x112c032845b165a) (w 0x17642e4880d064e 0xb0c16080b301d6 0x12843b98765058e 0x23b6289878291d3)) (q (w 0x116c30388250e62 0x1144225817500ba 0x17642e4880d064e 0x112e16382c30582) (w 0x127c3b088e90d6d 0x1ada412c49f1372 0x23c63b088e99742 0x17f42e582c30582))) (q (q (w 0xb04163845111e7 0x1dcc412870b02fa 0x172c47444a18942 0xb0445d48258bfa) (w 0x21643b448e9858e 0xafc35b87550262 0x23a23aac11d0e92 0x12943b98761104a)) (q (w 0x1da2412c2c30582 0x23de1fd88e9865e 0x211a481c8250a79 0x19c41bb87690256) (w 0xb043fb84170d6e 0x1d84481870b0586 0x23a2481c21b0e16 0x209425087771012)))))) (q (q (q (q (q (w 0x209638587611206 0x196217ec2fd0d6d 0xbf232cc2c50582 0x55c3bf8961110a) (w 0x12843bb82c70582 0xfec20583c4910b 0xd44197876912da 0x14542898783110a)) (q (w 0x1ddc3b982bf0e62 0x2092442c7610942 0xcbc3bb46838d06 0x1ddc34188e89207) (w 0xbf2341c7610942 0xbf248bc6830bb6 0x17419385c70bae 0x1d8441282c30c0e))) (q (q (w 0x11440ba8683110a 0xb0416389170bfa 0x18c447442fd8ee6 0x1d8425484a10eee) (w 0x23b217ec2fd104a 0x6244e082dd09e2 0x207c1b487310b4e 0x105c15f892312da)) (q (w 0x1c642188939094a 0xc3c537436985fa 0xa5c4e0803905ba 0x129415f85a70312) (w 0xbf438c84311272 0xc4445e8b588943 0x12941b4834f0942 0x252430b43698862)))) (q (q (q (w 0xfec1fb87830942 0x2ca417e871906d2 0x172c4784369882e 0xb0c16089610bfa) (w 0x12863858773058e 0x12a643288f30e15 0x20640ab82331259 0x1c6402c87490b5e)) (q (w 0x1d545d085c905fa 0x16416187610d6e 0x12a42288175082e 0xb1c3b982c10e16) (w 0xda443284a10efe 0x1dda163c2fd0e32 0x105c163836992e6 0x1da41978760858f))) (q (q (w 0x1744254c777058e 0x171e4b984a88b5f 0x14ec152c8070549 0x19c405388468b97) (w 0xb0c160870b0fee 0x10c441446178ec2 0x160c10185a68c63 0x28433882571062)) (q (w 0x112c1bd80eb072e 0x18c42e587730622 0x185c3b082c50582 0x1643a481310b8e) (w 0xb1c3b482fd0e32 0x16bc3b286b70952 0xb1625184be8407 0x232c3b9844b0ec1))))) (q (q (q (q (w 0x4c425482c50466 0x1adc2d787650cb2 0x1643a482c70ed2 0x1d82162c2fd0e32) (w 0x1724162870b1742 0xb0c16086590bb2 0x1da435b85af0eca 0x80c3bf42c5858e)) (q (w 0x112c0754203858a 0x240c3b987610836 0x1c62075c7690ec2 0x3ac05082fd0462) (w 0x106c30b876481d7 0x1643a486b70262 0xb163b482fd0e32 0x3b42d340eb81d6))) (q (q (w 0x211c385808f0062 0x28428a87610e62 0x1adc09882c30582 0xbf438c80590e92) (w 0x3b610184330ed2 0x1cc43b087cb1205 0x80c28887830a2a 0x28c0ed8776858f)) (q (w 0x2e842e689730897 0x1d84163870b00e2 0x1adc09882c30582 0xbf438c80590e92) (w 0x3ac10184330ed2 0x72432540eb81da 0xcbc198805d0eee 0x3b616182c1064e)))) (q (q (q (w 0x16cc37c8817055d 0x7142e6805d039a 0x6140d180ed0c0e 0x1adc09882c30582) (w 0x1d843b480590e92 0x145439880eb094a 0x3b617e87190406 0x1bf42e680a10895)) (q (w 0xb145d0884700e2 0x3ac3b080ed0e16 0xb043b486b70262 0x1c6402c87490586) (w 0x3b60b980eb85fa 0xfac47d88730b4d 0x128447b877f1376 0xcd43b082bf0956))) (q (q (w 0x3ac20c88e701da 0xbf438c85110f06 0xda410185150e62 0x3aa0b9c0eb0832) (w 0x110421141c993b6 0x128447a88f70efe 0x14443b08783082e 0x3b40758203057e)) (q (w 0x21940e4877702e6 0x3dc0b340eb81d6 0x60c04783e50416 0x19b4204833c81db) (w 0x37c2cf87d7065e 0x15b4082815d0a2a 0x113c19982e30bfe 0x12dc22e817505d2))))))) (q (q (q (q (q (q (w 0x1f442cf416782ae 0x1024370866d0682 0x12dc082815d0a2a 0xcbc19e417382ae) (w 0xb8c0b381730393 0x113c2fe85db0666 0x12dc374845d05d2 0x55c077872f066a)) (q (w 0x5d40c180ed0dae 0x10cc04780590a2a 0x106c5914167888e 0x3bc43281c882e7) (w 0x23c06c820a8307 0x80c2aa88be8407 0x1f1c35f42bf8f12 0x1d4174820b01e6))) (q (q (w 0xafc1978a690f32 0x2924185805d10ca 0xc7418c89b90c0e 0x23c0b381830346) (w 0x111c21984ab094e 0x106415e407580b2 0xdcc208853882cf 0x19d43eb87868307)) (q (w 0xafe03a8b46857b 0x8bc15780511279 0x1f7c11985a90452 0x1740e681170fd2) (w 0x231c0d18607038a 0x14625381851126 0xa1c15f851511aa 0x6143e58704830b)))) (q (q (q (w 0x3dc23d41858a22 0x80c10582870986 0x6142aa81e900f6 0x3b40d18607038a) (w 0xa1a03dc08f094e 0x1be203ac25300ea 0x7a417482e300ca 0xc2c0b984bd0dd2)) (q (w 0x94c03a882d092a 0x10cc03d80ef02ba 0x229c37e407b894e 0x105c0e44185892a) (w 0x61414380ef12ca 0x14603d805102ba 0x150c2bd857f0001 0x7040d682490496))) (q (q (w 0x76c3808819174e 0x61e5873b0daa 0xa142fd82f30a6d 0x1d0424a88b1055e) (w 0x1f7c2c385a90002 0x4141e581170ad2 0x55c192815d096e 0x1b3c02c821b0a2a)) (q (w 0x6252844700a2 0x25421f846708ad 0x1ee4a982f11392 0x2dc17588cd0829) (w 0xd8c1a9878d0706 0x6161c6878501ee 0x44c2b384c914cd 0x182406f84d7022e))))) (q (q (q (q (w 0x105412283f9154a 0x1444366815d0932 0x24a42c7411389d2 0x111c20d811310fe) (w 0x44e22d85110f2e 0x1fcc2a689d10a05 0x47444d84d68393 0x9140e485670232)) (q (w 0xb742348499082a 0x13a422d80710226 0xc405d84570d9e 0x254366872d0142) (w 0xbc44f689c90696 0x57420d861312a6 0xe343cb84a50f0a 0x278c24240958a22))) (q (q (w 0x3e40d389048227 0x2b7c52f815d0393 0xbac1c4811308ce 0x12141a5831f05ba) (w 0x3e418889791376 0x57420d8095034e 0x14441c684a50f0a 0x120c466858e812b)) (q (w 0x6141c1844305d6 0x1e5c04a836306a6 0xe34288878502ba 0xb74552858e812b) (w 0x14443c2834b0227 0x80e09587b2830b 0x66c12d8c1315ee 0x1c40e3875f120a)))) (q (q (q (w 0x184c05d86cd09d2 0x1444396815d0836 0x135a105c0a10906 0xc2c3d988470c36) (w 0x13a4366832f05ce 0xd4c05b838307ce 0x106c05087970416 0x1b3c0be8483071a)) (q (w 0x1f3c0ae8433063a 0x8a6288872d012a 0xafe1c6841b070d 0x106c1c482ed0225) (w 0xd2c241838d0f0a 0x184c3cb8511057e 0x144411482bf06a6 0x198401f809e8227))) (q (q (w 0x45c4258687023a 0xba04fc6ab1406 0x19841918389006a 0x66c0e681dd090e) (w 0x15a42c381c30382 0xe3420d82df013e 0x2543e7817d0866 0xbb416e402f8a22)) (q (w 0xbc1c383890696 0x120c1c687850836 0x1b3c288879700e2 0x57404a8433063a) (w 0x4742128a5c805f 0xf541c282e70df2 0x106c017830b07ba 0x3dc07a80df071a)))))) (q (q (q (q (q (w 0xc74367879700e2 0x57436680950866 0x8cc287402f8a22 0x1134386845b169a) (w 0x159c26584d70bf2 0x2ec08d885309d2 0x1e5c038802f0142 0x3d407b86130d9a)) (q (w 0x1b3c0be811301be 0xe340ae8483063a 0x1cb404a87cf0866 0x8f4386402f8a22) (w 0x174401741138252 0xbc00881c8805f 0x1274243401182ba 0x69c18889731502))) (q (q (w 0xbc0068612805f 0x25421985110836 0xe34008865302ba 0x177c41f87e8805f) (w 0x1db416e80710466 0x1441c4834b0d9e 0x48c06085bf12a6 0x3e435586130d9a)) (q (w 0x1e5c01780df01ea 0x4402c86530ebe 0x106c1c680950866 0x46288878502ba) (w 0x1d7c41f808709f1 0x161c2d4897300b2 0x1c408b85690fbe 0x48c06080510d9e)))) (q (q (q (w 0x3e435586130d9a 0x106c06f80f501ee 0x1e5c02c875f02ba 0x89424c402f8a22) (w 0x13a40d3824d0506 0x1d7c06080bd0c26 0x15e4017851100b2 0x5a2028c15d0466)) (q (w 0x20fa043c1a70f76 0x106c32e887d12e6 0x21c0ba80590ebe 0x8cc2bc8051045e) (w 0x57401785110f0a 0x144117808711be 0x14443c282330af2 0x26dc3d9405182ba))) (q (q (w 0x274c1f483fd050a 0x25602c875f1376 0x12c1a980bf0f19 0x72618782dc817b) (w 0x624180834b0da2 0x62625289ed131a 0x21cc16e85b504c1 0x2f43098059061e)) (q (w 0x440288095036e 0x574288841b0f0a 0x86431041dd805e 0xab40ea804f0932) (w 0x16cc05181cf10e6 0xff43d9841f0bda 0x1e1428a83e9080a 0x1643af87c50e06))))) (q (q (q (q (w 0x2f430980c101fa 0x14404a802f036e 0x144420d815d0022 0x21c46f404f8696) (w 0xb6c1f04087845e 0x13c1f140a38696 0x21c05181dd07ce 0x2f430980c10312)) (q (w 0x14443c2841b012a 0x6dc017815d0022 0x2bac0ae404f80a2 0x2564b98482810f) (w 0x1d7c043819b0fe2 0x13c288879700b2 0x14443cb807100a2 0x226a027c41b005e))) (q (q (w 0x4c434387b3075e 0x13c08e86c30252 0x1b3428880590ebe 0x18dc51b404f8a22) (w 0xbc02786cf00a3 0x1ef41b1402f82ba 0xa0c48280930136 0xc3c017815d0836)) (q (w 0x1ecc1978094809f 0x1e1420d89530816 0x184c2888797061e 0x57402780f707ba) (w 0x22e2027c5110622 0x21e2b384c90fe6 0x13c49b89730939 0x21c38740958836)))) (q (q (q (w 0x3d435586cd1406 0x21e0ae851101be 0x1264043886f0d0d 0xf8c3cb858f12b6) (w 0x4424b831f0906 0x24dc288802f0e5a 0x13e04a841b009e 0x188420f84c90b29)) (q (w 0x25612280a50256 0xe2427480870415 0xd2c16e82ed0b6a 0x1cb4008841b12a6) (w 0x5a40d186cf005e 0x5740d385110f0a 0x102c2c74087809e 0x106c4678785010e))) (q (q (w 0x5f43cb849f0906 0x1b3c4dc84a50f9e 0x1cb40ae804f0346 0xb52043c511005e) (w 0x9dc373807106f2 0x28410586cd01ea 0xd2c16e87ff14fa 0x21c24c83a712a6)) (q (w 0x12943e7879702fa 0xbc39689b9093e 0x233c0b481a30d9e 0x69c28887850836) (w 0x1eca043c04f02ba 0x218c197875f1242 0x2ec12d84e909ae 0x68c367819b0142)))))))) (q (q (q (q (q (q (q (w 0x1e1420d88cf02d2 0x1b34027815d034e 0x1f3a04dc4830a22 0x26c4e4809f0826) (w 0x66c017872d00e2 0x233c0b481a30d9e 0x5740d387850836 0x1b3404382df009e)) (q (w 0x9e41e989730a22 0x1e5c4a980df01ea 0x69c3c288cf02d2 0x144420d804f02ba) (w 0x120a04dc41b07c6 0xf4c3cb82d9030a 0x1e14467816912a6 0x13c0ae81a70a22))) (q (q (w 0x26e043809b0836 0x26c2ef836d0865 0x106c467816912a6 0x5740d385110f0a) (w 0x120a04dc087009e 0xedc3d9897300e6 0x14443c2841b0136 0x177c262848280e7)) (q (w 0x17e43f984470866 0x120c28883708137 0x1f3c25289731012 0x106c008809b013f) (w 0x1cc24c80870a22 0x5f404f40118b0a 0xbc396801100e7 0x144420d81a30d9e)))) (q (q (q (w 0x1cb2008c15d009e 0x68c367802f00e6 0x57402785110836 0x70c445879680e7) (w 0x1b3c0cd801100e6 0x13c0ae85110346 0x4423e88088023 0x1e5c33088d1009e)) (q (w 0xb9403d40738a22 0x18b40be86870f9e 0x1e142a9856d0386 0x1f3a03dc79700e2) (w 0x21e0ba817d08b2 0x304c05283cd0d0d 0x173419382e7010e 0x106c197848300f6))) (q (q (w 0x69c0cd802f0e5a 0x11f423f830f0616 0x13c0d186cf00e2 0x1444008879702ba) (w 0x3d4104898080f7 0x1ec0988a5d0ebe 0xbc288815d083a 0x2f1c3af407b8016)) (q (w 0x21a04dc12909ae 0x21e609884705ce 0x1a4c274860f0136 0x106c039807b0f66) (w 0x66c017872d0f0a 0x1c423e847f0616 0x57402781a30d9e 0x1ce28880110f2e))))) (q (q (q (q (w 0x1eca03dc071010d 0x29403d812b0136 0x1a1c5d487bc80f7 0x184c1b1835300f6) (w 0x1cb43c2841b00e6 0x1b3c0d3819b005e 0xc3c185815d0346 0x1e5c027847d08fe)) (q (w 0x144436685110022 0xbe1e887bc8023 0x5cc28a83cb0d9d 0xbb403885ee809f) (w 0xe9c22283891726 0x11c41b1853109ee 0x2c8c29e802f0d9e 0xb2c02780110836))) (q (q (w 0x18ac0ac402f861e 0x1ce02e8a9300fa 0x1ee15a8071056d 0x29b418c81870865) (w 0x1f625383e50c0e 0x21e16e834b0e49 0x104184840b00e5 0x3c53e85b505da)) (q (w 0x3c47380871526 0x174467807d0d9e 0x44027802f106a 0x1c437240418836) (w 0x1f436780410bde 0x106c027802f119e 0xe8c04a402f80ba 0x18141f4833d0083)))) (q (q (q (w 0xf8437088030d66 0xd4c04880bf016e 0x14540ab84b70dae 0xa0a03ec0110836) (w 0x2984467808788fa 0x1c435086e501b2 0x233c0498086812b 0x1b3c04a85ef01ee)) (q (w 0x106c03e89b9094e 0xfec039407d805e 0x11f441a83e3010f 0x2ec015800b120a) (w 0x1f406080310d9e 0x4420d88e7005e 0x21e07a80868017 0x3d404383a900e5))) (q (q (w 0x4420d88e70016 0x1b3c05d802b001e 0x26e4017807d0062 0x27ac49b400b8966) (w 0x13c0d380f91376 0x4420d800b0622 0xae1ea85368017 0x88c5d28047113d)) (q (w 0x15b42ce895f142a 0x14ec43a402f81d6 0x192409386b48063 0x19ca027c13f0cde) (w 0x1bd2039c6b90a3e 0x2f243d9407d8862 0x135c08e86cd0256 0x105c10186cc810f)))))) (q (q (q (q (q (w 0x102a043c0870127 0x2561a883c512da 0x10c422a88ad09b1 0x87c11081ef02ea) (w 0xe2a04dc54d0fe6 0x27e20d82f106a2 0x57c0b281910de5 0xed420d88708147)) (q (w 0x17440a40bd816e 0xa643d640bf942a 0xa5a07ec3e907f6 0x294089413f85e2) (w 0x27c01b813e8227 0x73c10c8196806f 0x4fe15d862e813f 0x1a4a0acc0910ac1))) (q (q (w 0x14b45c24169882e 0x6160be846282e7 0x61e5fe87e11429 0x15020c4c0b7070d) (w 0x3ac2a3419181d6 0x7760758548832f 0x2182101c0eb0b75 0x3ac246420b81d6)) (q (w 0x8960758a3e8433 0x122114c0eb16d5 0x3ac5f6404981d6 0x7c607581f084b7) (w 0x157a13cc0eb0ab9 0x3ac1ce429781d6 0xa60758028856f 0x21aa147c0eb051d)))) (q (q (q (w 0x3ac01642bf81d6 0x40e0758102805b 0x64a0ccc0eb0331 0x3ac441419381d6) (w 0xb0e07584f48583 0x241a066c0eb0199 0xc3c39240eb81ea 0xb1e02c8a24858b)) (q (w 0x242a06bc05901ad 0x14340a142d58836 0x66621c81988287 0x1e4a16cc8e507d5) (w 0x99436542db872e 0x164c344426589d6 0x22ba16fc6b50d9a 0x7e411142e387f2))) (q (q (w 0xbae1a883e083f3 0x25a176c2450199 0x14c11542f186aa 0x19b2029cc191232) (w 0xbf639a86b30c22 0x17a41be8b2b083d 0xc062d485b10baa 0x2041bf80230581)) (q (w 0x15642a885db019e 0x8e052897b0b36 0x33c040801f04f1 0x91433a401f808e) (w 0x96436342c18f2a 0x1cbc09886b284b3 0x1b34098875e8613 0xb241d780c2863b))))) (q (q (q (q (w 0xe5c44342c990ee 0x106c164431f85d2 0xc8e3ee80148593 0xd2e41d84070f49) (w 0xd8e34082bb05f5 0xda612280a51281 0x25621b6c0a10e85 0x3d41684371816e)) (q (w 0x19e21b9cb0b05a3 0x49c3264379820e 0x64164437d8d72 0x231402c8167001e) (w 0x10c44f4400f88ca 0x2bc44904019894a 0x106c57b841b0756 0x47c34b88cc8593))) (q (q (w 0x11941bc81430592 0xeac57b42c9801e 0x106c49043838836 0x3c0a183830592) (w 0x474206836a801f 0x4cc232837906fa 0x504213800f0282 0x3e08e841b001e)) (q (w 0x3a099c5110d55 0x9ea007c11d0742 0x25a0a0c8070c6e 0x5045b280590966) (w 0xa6c150817a8283 0x49446241418282 0x3c0bdc2751586 0x11dc561400f8282)))) (q (q (q (w 0x9d617282d48283 0x9ee0b6816b0749 0x5ae0b6816b0de9 0x1ce20b6c1a10f55) (w 0x59c02741a18612 0xc743d94135826a 0x21dc48982dc8537 0x9643d642a18836)) (q (w 0xb26378875c84b3 0x1582039c0730269 0x7a436740b7816e 0x4c00b81a4826b) (w 0x1edc0d2c00f001a 0x3e0d2800f00e6 0x1ce0c885c50619 0x106c5c583970dd1))) (q (q (w 0x7bc2674191918a 0x6960be843b0446 0x1b3a0c8c4170321 0x292c2b683098caa) (w 0x28ec20f82850bda 0x1f4a18ec3e9079e 0x404101436b85ee 0x131c3cf8621062a)) (q (w 0xcac00080ff0686 0xcf4077859f0e76 0x612685150a22 0xc74230899b1389) (w 0x80e12685110e0a 0x243c1b3886d0bc9 0xa144e38990862b 0xfa410884c70f3e))))))) (q (q (q (q (q (w 0x64420d8203062a 0x80e12685110e0a 0x8463f985d70e6d 0x1afc33386a70d9d) (w 0x159c2d682030ed6 0x80e0c8824d0422 0x18a418a81010d31 0x80c3c486bb057a)) (q (w 0x16b42b3831d855a 0x2d4c12680010422 0x1c1420d8191118e 0xfa44cd40018a22) (w 0x94c44884e5062a 0x64419e80ef064a 0x80c5c942538a2a 0x1f2c56e420396a6))) (q (q (w 0x80c3a880d70d9e 0x42198b5304a6 0x6288870500b2 0x28402c82610f85) (w 0x2492000cae10002 0x91401183690586 0x1b5439d86ef0082 0xcf407788030b3e)) (q (w 0x9435a40418a2a 0x16b42b3831d0ea2 0x10431580db0422 0xddc288870516a6) (w 0x106c0c880010dd2 0x18ac155833c8003 0x1a5428885150126 0x14ec43440018002)))) (q (q (q (w 0x106066841e804b 0x2302011c1ef0045 0x26004841b0bc6 0x23e426f83411261) (w 0x1f642ee86270fa2 0x18fa049c24d1832 0x40404540cd807a 0x15b448e811904d2)) (q (w 0x1e7c310862706be 0xd0449184df0a0a 0x22e053824d01fe 0x64420d88c71586) (w 0xdfc203899a81af 0x93415d813f06c2 0x35c40880ef814e 0x2d4c570824d004a))) (q (q (w 0x944c881910002 0x2b1c5a98191049a 0x14741b340d780b2 0x9341f88a3b0203) (w 0x35c382833b027f 0x2b845a980590322 0xcbc43486c681af 0x4fc04987050d76)) (q (w 0x35c563853b049a 0x2d4c02c80010322 0xbbc16e40d795c2 0x24e449a84f10dd6) (w 0x14ec21880091246 0x101c34e40098ed6 0x213c4cd80e50407 0x1afc20d879906fe))))) (q (q (q (q (w 0xba400487aa8423 0x1a3407f83410422 0x1afc05380930e72 0x1e6400081910f12) (w 0x1d443d8824d0836 0x16434a805901ae 0x14cc136893a8013 0x146c2b382e712be)) (q (w 0x2a429d84310136 0x2f4410f4093848a 0x35e313861f0b3a 0x114a108c1e712ad) (w 0x8417642538862 0x17940678221083e 0x1754074855b0b3a 0x8629989450bba))) (q (q (w 0x7a067c53b04a5 0x24ec29942538c32 0x33c37a82e703de 0x2a612280a90862) (w 0x22c012832f01dd 0x40c882950902 0x1ac4395841b0dd2 0x1ca2130c0090e3a)) (q (w 0xcc4322832f13ce 0x120438e82610e2e 0xdac38242618012 0x1d143ca8513065e) (w 0x1e3c06b88c28557 0x22c077832f0e6a 0x4fc38280250836 0x1c1401289910322)))) (q (q (q (w 0x64414a82ab027e 0x106c1bb86e90002 0x1f4a045c2610012 0xcc432f832f13ce) (w 0x1d143ca85130e0a 0x20c3fc40ef8eba 0x24e1228093019e 0x1d4c39782170041)) (q (w 0x1cfa155c2450db2 0xb0e39a808309ca 0x84658182110925 0x91415d86f70041) (w 0x8422e86248043 0x10f428384df0422 0xaac16180d71172 0x91420d853b0126))) (w 0x218a32 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150593989482216579097),(2,123160269013145),(3,26296534923593984359268377),(4,9150593989484297256985),(5,14429347855),(6,135),(7,1761313),(8,16913195123),(9,139),(10,16913031354),(11,147),(12,1044962119358201970),(13,1179664),(15,26127463991406715145169588564263474929107327959055),(16,189337447846500158944259220297579306239908996077264918),(17,243656797988058827403621361387006377295897),(18,626470505886827041318978912288),(19,8265006119717513207839),(20,1022662088029581465168818470943),(21,1139540461721452699),(22,1010265462141132823407404638240),(23,71946777681972486200700469567958466566),(24,1004405533053411494),(25,8781686107067412504746),(26,999917878961627271),(27,127008022519922),(28,896319142465953906),(30,9335137999664616849522),(32,32156158261736723930535863493422338690502059180038),(33,1008889883777048600),(34,5111736730572487595988783275958294),(36,411077715827796721407849408258558233034758),(37,8486502191233452327059),(39,105563317993505),(40,12550791322),(41,846779546632380530),(42,74962256289212361784475745),(43,1071986468854382766),(44,1581239),(47,14508844000472858901004305),(48,1116971880478400527),(51,247723820377620494),(57,2804242887868810346502),(58,8855473085561743728755),(60,138554573062268),(61,41210936217135629292404751375379202063),(62,1135043461042815090),(64,708186330525489717430808944659),(65,6957173539756478022558477596229657),(66,61146921975065661993044060364001869858),(67,138546786869273),(69,5030592246247691432413543606255641),(71,15168037003),(73,21102916590854707924702587518830016566092370223126),(74,1013430876867412082),(75,1017931725769457778),(76,122059347435603),(77,127247965455200005283831830),(79,19442231328228242143259605249863049250),(81,1612415116274950179),(84,343045836609964079838411107733397622415385),(88,8154384206473894936712),(91,1035946122064060530),(94,136903627317395),(95,10552325787929100419103),(99,131956429209654),(100,131948911910927),(102,5132063719922967702471800307589199),(103,4685788799547349843983141706326038),(104,123708078555289),(105,100061396852759),(106,100059182391311),(108,102814740168782),(109,1116998272919207993),(110,131953878376506),(112,16912957518),(113,16980582514),(117,842273747042017394),(118,1017916332405285031),(119,1116994970223124544),(120,549706433878633453079281008662),(121,123158188490785),(125,102265051635847),(126,871586261070430856250487660576),(127,460550267830307604527801688089),(128,309521583406471140555536924704),(129,47688082829932397421023843468236267546),(130,13087752307),(131,123709487775768),(132,16912375838),(134,138550948528144),(137,23878683261842329021177881),(153,138548935024668),(154,132503030603822),(156,12886179873),(157,83569393541151),(158,123158187851809),(159,309521583406453126157295681561),(160,15033565217),(161,123155772538913),(162,8302034738949739716753),(163,7158165463545855164550),(166,1080987066072424472),(171,2039994),(172,1035946122198278258),(173,108202698242195238399959087),(174,16912957555),(177,886437612163849164542370693178),(179,1013428126678753425),(180,123708078497937),(181,76171477094560799264915570),(182,1035951072483262497),(183,113643491624268673533354039),(184,14905419600110310195234),(185,74962440743135703331070106),(187,86743637538542289527496718),(188,11437526317883373985814),(189,15033663521),(191,10846928735012546469894),(192,999920076105867378),(193,9335115470120399896733),(194,93696215596118192817561625),(195,299607786041985620508739362830),(196,8191327264458147045523),(197,71939609680754869359984774),(198,1080990361252012111),(199,1139532765609566362),(200,14966521945),(201,1072086299564918101250582765585),(203,1823976541990764550),(204,4132543599405718667321),(207,1342104577746755594),(208,1008911882129981473),(210,7261870192064704909931283600498710),(212,9150548933144977547322),(216,107295856132375647535620130),(217,4612122915974116999197),(220,9150404801458388541468),(221,1116998272918601785),(222,11142342363015744405542),(223,1013431974969450649),(227,34154552728566677006180377),(228,116561857282242),(229,9150449853955188408377),(238,1841990940500246534),(245,596759038323855101889428586641),(248,247605841542286926641138581510),(251,139103321661585),(252,11437499269896189689875),(253,11289920813158069854226),(254,11289920815357093109778),(255,842274297670353043),(256,9335169526510336524440),(257,1139533865858891804),(258,102816350888050),(259,1080949678986092572),(260,100067571810419),(261,1747451636638908488),(266,131953610326070),(267,1035945574924869696),(268,309519165997517732022256468002),(274,15089702383366206349318),(275,103375628089502813068115986),(276,15089589791726120427526),(278,1135033562417520711),(280,1499286),(295,106115422896285),(296,11843201539279130247199),(297,144818764769525249363497481750292591097528628357107408886223257615),(298,36573843362474465589395478),(300,1080987068757049377),(301,14942074387581001416719),(302,23878683279857277890461727),(303,9335169500118231785624),(304,5030592246247691432413542868058137),(306,5030592236878368486226102289956894),(314,7933018792681987555442),(316,17530678889124769464139782),(317,7932973730296428019826),(318,8486502173637977514081),(323,1966192),(326,138550947733519),(327,71946777681974601931646337049015083037),(328,123617277192009961460531234),(329,657601420891922529),(330,1116992773347090489),(331,34456525915544701768908806),(332,12987052816778924843040),(333,1135030264285593633),(334,16980385825),(336,968390482211733654),(337,16912957541),(338,1949898),(345,7158178974346951868550),(346,5030631862443314122602504318738464),(347,15052993577442018426905),(348,1818670),(349,1080990361923018823),(350,86446091993499562355712026),(351,8782530970267713599941270992846879),(352,1116976275706552375),(354,9335052415876789240002),(355,1581110),(356,1116998270905679905),(360,12953542813),(361,1121522766153703619),(362,118761685434482),(364,1139534415347245250),(365,31133418915283602346598425),(366,116561924391106),(367,792357794553531445545344958494),(368,1134992873239355453),(369,8302034753795630047385),(370,977399330331181209),(373,999920077984972914),(376,1017931725500735602),(377,139103053611202),(378,8486502191235264069766),(379,16980517087),(380,69520134538887693346193522),(381,12618117929805699014681),(382,86445058975836382423367727),(383,37480722248650126090633250),(384,794824606286236820655181135894),(385,8597196169775274279026),(386,1004414329884655786),(387,102265051004955),(388,10552321279929883025430),(390,181424519471114),(395,58639802121807689665298566),(396,124258371461295),(397,122059885224090),(399,255044967754003262176997089294),(400,105563317452833),(401,15101092026),(410,126458267099283),(411,10470228001),(412,34154552733070276633559054),(415,26296202859679909463449626),(418,39881505067943283270796285638770630670),(419,12618090908207934595091),(420,4612231018311381049395),(421,139103120679098),(422,968391028141899890),(423,14295916658),(424,14430134386),(426,1017931725836279922),(427,14161174642),(428,963886882650996851),(429,138555109621880),(433,846823530906563873359207784503),(434,1139547610090487922),(438,57127316186261854995341326),(440,8265109703064537874528),(441,138551418396702),(442,19647258394225192691089440),(443,117659959230487),(444,118207701319704),(449,1013428127148810385),(461,240186664156269352916145717279),(463,1179663),(467,1121515618656944322),(476,1013429226190348403),(477,1121515617918664857),(479,1013431975439179921),(481,1085473625417654417),(483,123155503128600),(484,463043376060961994285355622414),(485,102258474082319),(492,8855274904080005603375),(498,13087760559),(502,684613669787197518),(503,15973761226),(504,37783396393906147640672288),(505,1134992874514653262),(506,1080990364070625359),(511,4612122915974116933661),(512,121509458231453),(513,9335169526510336360563),(516,1139534413803233425),(517,1013429227600052418),(519,139103321718941),(528,43523100605247801761456150),(532,75264118786715991558070319),(535,23757471843),(536,15504007282),(537,15436898419),(538,569510453225519528251844984854),(539,123709890707571),(541,108202661326189092844003375),(544,1121520016837673154),(559,131951059656734),(560,710654055225011278907630157849),(561,11437526309087280939033),(566,9298280541413661147251),(567,1117025214578606280),(569,5030631862445970836595770831593519),(576,138550948839478),(577,138554572169328),(580,138550948626460),(583,131954281414720),(584,8855473036627033055303),(587,16174915754),(588,138555109081203),(589,9150666047630171045977),(598,1116998270905163831),(601,1523827),(602,1139543211440177346),(604,139104396001450),(605,72846562295392468492222624),(608,9335174016915689980018),(616,134705409843314),(617,1013431976378761369),(618,1080987068354125882),(620,134155586650226),(621,9150580471538992431218),(622,124258908258418),(624,118207097659506),(625,1013393482733314071),(626,103367622153040725921095702),(627,126449676247070),(628,138548666589208),(629,1116998272918429726),(630,139104933027954),(631,136905641074802),(633,131956831207521),(637,138555110105300),(640,5608458783280471924752),(645,1139543212044009646),(651,224308694499386),(658,1117024664016584783),(659,255042247670909137507758366745),(660,1040450824625995890),(661,9150449851753615007760),(665,12618009843414642122777),(671,710654055225011279457386168352),(673,14315123789751604543522),(674,2312442300355490579888528234397714),(677,15089887040847405711394),(678,3449143),(679,34156139369243294849949728),(680,3514655),(681,3547439),(682,842269348726972551),(683,3449113),(684,3514649),(685,3547417),(689,129757875617906),(690,11806758476516061282336),(693,9150593972441799458873),(694,3547423),(695,1035907086716551247),(696,14647165183078376472610),(697,14794739135668052885538),(698,623996741539576004203577925746),(699,217711624732730),(703,3186987),(707,3481903),(708,8486515702033475453042),(709,2810191),(710,3186995),(715,1013431976445845649),(716,1400676665629884454),(718,3547447),(719,12483190814),(720,2629947),(721,1117015860944183375),(722,9150548930945954291766),(725,15100780689),(729,3547457),(730,999917328266371207),(731,16926990787607296603275286),(732,219910647988282),(734,3252579),(736,14508844018487257410486286),(737,3187019),(740,3481935),(743,3187027),(744,1974487),(745,1523837),(746,3383639),(747,3449175),(749,3514711),(752,138552827338838),(753,167),(756,3514721),(757,3285347),(759,80273610948638),(760,1035908187906162790),(761,8855256894083166642233),(763,3383655),(764,3449191),(768,120960709116018),(769,138550948593688),(771,102816082608270),(772,999920077314154653),(773,1080944184179867760),(774,8486322008206566809616),(775,8301854571868054609943),(780,106390084357094681826557981),(782,131956429242426),(785,1116972981198831736),(789,16980123835),(790,86441110935733452277014553),(793,9298194926832661831741),(794,1135029166250483827),(795,179),(797,8301904116418535981072),(800,7627097208897392872371151748735037),(801,1080969473349263407),(808,1080987065670254726),(810,10551893420373096783894),(811,51683349887643250088689678),(813,118761685311602),(820,684627416971264024),(829,11142914389993918423082),(830,41875550215019623198408184581956222993),(837,950343094393421938),(838,138553499009120),(842,123158188458017),(845,2398328957001978265617),(848,13086613519),(850,8855473083357954695207),(851,86441406191725022686732313),(855,76472749363838310507823218),(868,69520134534379144305754226),(871,1425454),(873,819735405792378934),(877,864771402066083904),(878,11806208973589243494429),(879,16980386008),(880,139103322128538),(882,80273610948686),(884,1753174),(885,1008886590141939808),(886,1116976274834137118),(892,23879015370781403396653070),(893,72544035498842526474166311),(894,16175128798),(898,2064508),(899,999918428382363802),(900,136347495833697),(902,195611453197918226425913270294),(904,255039526444008785631066185753),(905,1080959577744744497),(909,68311208710241123220471862),(911,299605367821352953635194265625),(914,9335052415876587913410),(926,195611150781955346336275677201),(941,8781474434036232544391),(951,139100771704989),(952,9335052415876453646490),(957,31131869222130632009891854),(958,299615645498780756036223762457),(973,26297162157928485549760526),(974,64684246315537051739750414),(977,569517102317698549896393785358),(979,118211057238130),(980,15973351599),(983,34155069282443883503075345),(991,4503239656761006345797381390589966),(1000,12618117929806504124441),(1006,16980385987),(1007,3383583),(1009,19647258430245742634549270),(1010,10551893420373029634070),(1011,9150621011627119288416),(1012,19647110820264355939172366),(1013,86744892178370621763682336),(1014,2941215),(1015,123158389465167),(1016,279798327561762288056119066655),(1017,3449209),(1018,299615645461891771489036132384),(1019,14966702233),(1021,16980385952),(1022,3383599),(1024,1020135438932980290398430953497),(1026,4464580488031405129753),(1027,171),(1028,15973753047),(1029,1080987068824690863),(1030,3481959),(1031,8191345276106266869906),(1033,11142297321521979711530),(1034,1433742),(1036,11806425149669892284448),(1037,36573216092080926179401742),(1038,118207835979890),(1039,1017928977057505394),(1040,160950038534037874867708354574),(1041,10551974489564368805902),(1043,15101296800),(1045,34155069282443334821085215),(1046,1139543212849643722),(1047,19647258394216945615552526),(1048,1121496924475826326),(1049,279794096099992167325771186190),(1051,11437274089914821189654),(1052,8597218688323234226386),(1054,3383607),(1055,9298239982621621100591),(1056,1080969468920078383),(1057,19647073926779507122053142),(1058,2810167),(1060,608052477799702617),(1062,2810143),(1063,26599578080260235488083990),(1064,2547999),(1065,16624574865262352122691598),(1066,16107962398),(1067,8191178623677325320289),(1068,9187491980682326179997),(1069,102816619380850),(1070,2892119),(1071,56524034345510701504708722),(1073,463043376061025054576750100511),(1074,1843375),(1075,279794095989347741577211330592),(1083,122060220686486),(1084,1013428123927109746),(1085,9298276030116244635762),(1088,1121514514984001650),(1091,26599578080260235488075790),(1092,255041945254986797511415685137),(1094,36572404390318332344270870),(1095,255041945144283810672975011862),(1096,9150422813657874776121),(1098,19647110820264355939139598),(1099,14508844000472858901004302),(1100,1035930179346415643),(1101,123709554950301),(1102,9866182799),(1104,3481969),(1105,9150666030035837517881),(1106,123151745146895),(1108,299612622557006382263531986969),(1109,96723400707105666021908512),(1113,19647258394225192691040270),(1114,4868347791147642144683789977378842),(1115,1116976276444995614),(1116,13872496542762075086873),(1117,13208332681418425950255),(1120,1040449172807925874),(1121,13872496541113814548536),(1122,1835104),(1124,139104597450972),(1126,123709890822338),(1129,19647258430258388293386262),(1131,1139547061072363632),(1132,968374535333167168),(1133,15973343374),(1134,132507124957233),(1136,14899765402),(1137,1035911484024561697),(1141,8486344548204064129138),(1143,1080969473349509184),(1150,999920074092601458),(1151,1008923974476439630),(1152,151046518514938761147261861910),(1154,6899902032168378056819),(1155,842273747041992818),(1156,846779544618819698),(1158,139103120760986),(1159,12986944727638752886809),(1160,9298276030114566692978),(1161,999917328870744214),(1162,596759038729228549665967243296),(1164,842274297670066290),(1165,1292586425544015904),(1168,1013431976714576017),(1171,11806479192865420607517),(1173,846779546565165170),(1175,138555109695602),(1176,1098993770350174322),(1178,139104194674893),(1179,129755929460851),(1183,846779546565034098),(1185,26599578134303431016497166),(1186,26599578080272879938953242),(1187,1121520566325100658),(1188,102816619257970),(1190,8301904116411758010391),(1191,1892567),(1192,1342132616232787978),(1194,113647329078528383396937784),(1199,10551929453568162258970),(1202,1892574),(1206,15101214925),(1207,122060556353741),(1209,1974494),(1210,1121530461929537689),(1212,122059885076619),(1215,36573843362462369485094944),(1217,15101296856),(1221,7584096286),(1223,105560700362816),(1224,16106922014),(1230,9150404794861318774800),(1238,10588822942266880737311),(1242,100954161410866409458188302),(1245,122060556165259),(1254,9335137990867450216649),(1260,12618036865563303231567),(1262,138554573177027),(1267,139104395731089),(1273,1139540462862344349),(1274,139103389196475),(1285,13097638680886774136866),(1288,123616834470152191827386402),(1290,10551929453568162258958),(1297,139104396099760),(1298,1490998),(1300,842273746773524594),(1304,16175055023),(1307,102816284008602),(1313,8781672607813335302286),(1323,67707852753721205614714937),(1328,873796744135131270),(1332,16107962512),(1337,139103052611612),(1341,11031603344631304355874),(1345,8781690634858845749391),(1349,8486511180284925698087),(1351,123158188138560),(1352,79170139185167),(1353,9664061455),(1354,1008911877231206464),(1356,69521499588903459315114023),(1357,255042247670909129261354000398),(1359,131956429291584),(1360,123152886259742),(1361,15033311262),(1367,105557411618831),(1370,1523770),(1375,102264245854266),(1377,30),(1378,79172421148702),(1379,1572928),(1380,105562780868672),(1396,67103352950441142543122578),(1398,122060555919499),(1401,13577348635934797389872),(1403,1013431976446140561),(1412,16911917086),(1413,16912957470),(1415,9150422813659485626426),(1416,9150404799260976144438),(1419,1117015867252736089),(1420,1121502422637977753),(1423,1080947479962837016),(1425,1818799),(1431,15100805277),(1434,106115288473654),(1438,1071953480082636839),(1440,1135033558256771143),(1445,126458870505574),(1446,9298276032309361516649),(1449,2031736),(1451,819740354534367366),(1452,123709823729818),(1454,16980517040),(1458,227),(1464,9298023807094353002650),(1481,78),(1482,1035927975088218151),(1483,1884262),(1486,9150620988537844391975),(1488,12322780866295170981919),(1489,100949106358957323512569887),(1490,11437373169657520111647),(1491,11806425149670160719904),(1494,23878056036510077672480790),(1507,15101075613),(1517,1013430876934217881),(1518,123709823795354),(1530,1085498367919120529),(1531,16980516913),(1533,1013431976714248337),(1534,11806461178467179749408),(1544,1292558934397468686),(1545,14206428078128464511811598),(1548,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc44c889e70c79 0x8601086bb0d6a 0x18642ee855b003d 0x179c2998945110e) (w 0x33c04d82e70ace 0x10200fc513048a 0x1ac037855b0bca 0x251444385dd0baa)) (q (w 0x1b5400f822d0a66 0x2c2c07082a30a26 0x3bc12280210e0a 0xddc37481910116) (w 0x98400480010836 0x860048a24803f 0x24c3c080cd0f29 0x8a020c53b0a32))) (q (q (w 0x2a403e81b30dfe 0x8e13180410e0a 0x2fc50a807b0d9d 0x20c01283630fd6) (w 0x8c5a9813f0e0a 0x1ba40008191052a 0x98c004841b06ee 0x102011c021003e)) (q (w 0xddc37480010322 0x9601080090836 0x64401280a916a5 0x8420d86e90002) (w 0x20c10b8532804b 0x10613185190c56 0x159c0ba854d08c5 0x68c0f380bf038a)))) (q (q (q (w 0x1864351406b8a76 0x1f7c0f785e5049e 0x1c435382db0f46 0x1741a2407b8dd2) (w 0x1ec367881500d6 0x1043828245158e 0x285203dc41b0dd2 0x15642a885e904a6)) (q (w 0x2e540c285b70b36 0x22e3c786e3048a 0x159c3c887f31185 0x22c36780bf00d6) (w 0x1c1403d874d0f1e 0x945a982450082 0x1ba400081910046 0x98c004841b06ee))) (q (q (w 0x7e5618021003e 0x1eaa010c0bf0611 0x141c23182fb0892 0x1fcc2a685d70136) (w 0x843c44023848a 0x1ec401185670d7e 0x6441bb801f0e42 0x106c00486e90002)) (q (w 0x1a5412f83728003 0x4dc095811d0d12 0xb4434640098002 0x47434a814304be) (w 0xbea000c0010012 0x105c0004009909a 0xcbc17b86808003 0x105c33c86750002))))) (q (q (q (q (w 0x4274801f8002 0x195409a8b5c8047 0x18e4197856d0d02 0x9627283310bba) (w 0x9433f803d163d 0x19dc339853b004b 0x19e433a86850836 0x7fa020c001082e)) (q (w 0x207c498809102e6 0x14c115868b0cd2 0x252460c80011232 0x107c42e84e480d7) (w 0x8cc03e83f10cfe 0x1c143018c1900d6 0x19dc34281910082 0x19e433a86650836))) (q (q (w 0x8c00084170086 0x9633980248083 0x1c141f8891b0041 0x10433580db004a) (w 0x1a140c8853b0046 0x19d4332841b0cee 0x19bc20b80430cf2 0x427440238002)) (q (w 0x8cc0358602804b 0x420d8377004a 0x180c07a885a8083 0x9402081b30cc6) (w 0x8c1bb801f0e0a 0x106c0c884170cf2 0x198a011c0010cde 0x1f7c2f2861905a2)))) (q (q (q (w 0x19ac34286030042 0xf1c332868700b2 0x19dc20b867906ee 0x7c01180590836) (w 0x600086750002 0xfba00fc34f128d 0x2d9431b8807060a 0x600081570a76)) (q (w 0x1f7c2d4856b0ac9 0x178c5414023817e 0x106c29d88db16ca 0x682012c001000a) (w 0x144428a87050ede 0x1dc303404181e6 0x68c07682310eb6 0x10e047853b156a))) (q (q (w 0xf6c40a889d1209 0x2afc035c1a30632 0x145421980430866 0x1de0008005004a) (w 0x1ce4021c04300d5 0x10cc28a8001000a 0x572035c02500ee 0x3b4019407796ba)) (q (w 0x7a429d81a30062 0x10cc0f480770063 0x1ac0008005004a 0xf6c2aa83168067) (w 0xf9418c80ed0462 0x40028075011e 0x6ec3ce40758866 0x1740f78287065e)))))) (q (q (q (q (q (w 0xc641ed8815146e 0x10cc000800501ba 0x94035803300ea 0x8c39040778836) (w 0x1ba403b87510e72 0x4002841b00ea 0x1454019806b004a 0xf6c028402382ae)) (q (w 0x400280230632 0x167c011c0250866 0xc413180428067 0x10cc00080050066) (w 0x8c42a4025804a 0x1040024023804a 0x70a002c0230002 0x12011c16102be))) (q (q (w 0x14ec3d44005882e 0x1ea2012c00503ce 0x202c3d4403183ca 0x16002853b004a) (w 0x12012c0310281 0x600087f7082e 0x18dc15283d709b9 0x6000853b16ca)) (q (w 0xabc15681e30a55 0xce07b885a800b 0x17d2020c9ad1429 0x2c8a021c42f03ba) (w 0x437e40518002 0x1d6000896480d7 0x1d343ca88ab0e39 0x1ee0a5840e80ef)))) (q (q (q (w 0xb203ec2fb0cdd 0x91c2a5802d856e 0x144367408b8652 0x246000853c811f) (w 0x108a049c4030845 0x12941fd89350a52 0x16b2054c0010862 0x2bc08c40bf8136)) (q (w 0x33640e86e8815f 0x33e0af81bd0ded 0x35e000834b125d 0x76c38981f70d01) (w 0x224429f40ed8d9e 0x1b3a077c2fd161e 0x6d417f412b9462 0x92412582a915e6))) (q (q (w 0x16b43f98954826b 0x4de000845d055a 0xa1429b86410a69 0x5060008a30827f) (w 0x1a720a1c8ab1449 0x5ce00086e1031e 0x8ba0c8c3fb0405 0x17320d0c00110ae)) (q (w 0x1b3c0ed8ba3057e 0x1b5439d8b230e6a 0x20ac15c41a38002 0x4060827c836b) (w 0x1ce44e680dc8183 0x23841a886e10ee2 0x376000874701be 0x1b5434882290a2d))))) (q (q (q (q (w 0x6f6000827d003a 0xc2c4ec858b1741 0x101c0c783e30682 0xba406f8395037a) (w 0x1cfc06e86e90e6a 0x43a381410d9e 0x2e840c985cc837b 0x3bc0a8830b0c8e)) (q (w 0x1ce41fd87fb07c6 0x37c0a086cf037a 0xba43a386d50e76 0x1d1406e86e90e6a) (w 0x403a873f0966 0xf8c18581a281df 0x1d04197873907f6 0x1d1c06f873501de))) (q (q (w 0x12cc06e86e90e7e 0x22aa077c00100ea 0x405983950602 0x243425a898282a3) (w 0x23840a8873907f6 0x438a86e90e8a 0xa3c0c7869082a3 0x5bc12a86270682)) (q (w 0x64e00080b3072a 0x19b41df88890c8d 0x243407f86af0e6a 0x64c39c86e10682) (w 0x72c0a8874108ba 0x37437480ef0e2a 0x1d43a287470e7e 0x406f88e10966)))) (q (q (q (w 0x14c4268805681bb 0x235c24f8407031e 0x15e00084ab0d52 0xc02077c0c11039) (w 0x37c15788b30222 0x1ba45fb80ff8002 0x37c13e884901de 0x504367826f04d2)) (q (w 0x134428541118002 0x5cc0c881519192 0x37c0a080570222 0x168a02bc70501ca) (w 0x1f4c41586cf10ca 0x81c18341118f2a 0x1144125817e8327 0x172440682ad1746))) (q (q (w 0x17742ec842f0b66 0x65c4ec85f50afa 0x1bdc3e482bb044a 0x5fe07380e9065e) (w 0x9340d080b90ce9 0x77c07f41a18466 0x92c0d081710d9e 0x11740cb897f0492)) (q (w 0x1e443c7878b0dc6 0xf8c1a0830b02fe 0x1ba40c98407031e 0x9f40778849003a) (w 0x39c07480e501be 0x1f2207fc0010436 0x3b20bfc001036a 0x97444787ad014e))))))) (q (q (q (q (q (q (w 0x5fc02886cf1056 0x52433a417f8616 0x117459786cf0efa 0x1e3c34c87891646) (w 0xf8c374817f0f22 0x3fc0b9819106a2 0x9a407280df0222 0x38207fc00104de)) (q (w 0x15c07f87d5036a 0x406e84b300ea 0x28405980cc80af 0x1a3c07fc8d3019b) (w 0xe7c41741118372 0x54406981cd03d2 0x63c17586e916ba 0x3fa0a4c001080e))) (q (q (w 0x3fe3ed8481047e 0x197c0a8c1f70b45 0x2cc3ca86850f5e 0x1e3e9872b000e) (w 0x1c069888d1449 0x101c0a482eb0dd2 0x9a402b811101fe 0x37c06e80e504da)) (q (w 0xaba003c0010966 0x11ba02bc5a9026a 0x44b940dd939a 0x44603882b881ff) (w 0x37209ac9010fc5 0x25206ec001092a 0x60c150414987f6 0xa14407830f08ea)))) (q (q (q (w 0x5645fe82f30e4a 0x25c40e82d51226 0x41a58351144a 0x3761a880dc82b3) (w 0x1ce41fd8167101d 0x41998647065e 0xd4419a80dd0e82 0x195a0b3c73501ae)) (q (w 0x127c5ae8485039a 0x1c437c830b092a 0x1ba417481410d9e 0x5ce39f873502ce) (w 0x58c21785eb0b71 0x58e08b85670bf2 0x5cc0b183cb011d 0x1cd40b386e905d2))) (q (q (w 0xaba0b1c7450e7e 0x2fdc0b3c82104ce 0x1b3c08b87df0b52 0x1c45c941738282) (w 0x58c0a086cf02e6 0x5ce03a84b3000e 0xd342da82c50541 0x1e5415a80550182)) (q (w 0x1b3c4158833114a 0xd44143814900a2 0x20cc15c417f8002 0x64e00087d30307) (w 0x1f441bd80ed0935 0x26d418583df0682 0x20ac0b380fd0576 0x1ba40c980510d9e))))) (q (q (q (q (w 0x159c2eb80d702fe 0x17942d485690b92 0x3b600081170fbe 0x407681830f21) (w 0x3f6000811081db 0x15a43ef88a100ad 0x2e9c2d0827080af 0x5c40fd8289033a)) (q (w 0x454056825b0b22 0x1fd4124824b00ae 0x7dc45280551092 0x76c549877d0cea) (w 0x1b8c22e80510d9e 0x1e543c8878f0f16 0x5fc37480ed01fa 0x40b180d70436))) (q (q (w 0x12cc003807502e6 0x180418586f880ab 0x244c1c5840105ce 0x9f407780c101f6) (w 0x97202bc00106a2 0x254367830311ba 0x1d1c02b87b31462 0x15e000849f01c2)) (q (w 0x212414c809913b1 0x198204ac00104fa 0x1a1c12e816903b2 0x1ecc51888010d9e) (w 0xba437c830b012a 0x175c2f280570dd2 0x1d1c08b85670fbe 0x424f80e10f9e)))) (q (q (q (w 0x15c146812a80af 0x6d43ea40578002 0x1d1c3ed80e100ae 0x12cc03a80d700aa) (w 0x1aa202ac001000e 0xfec203856b0206 0x2cc3df813507d2 0x1c08b80dd0dd2)) (q (w 0x1f3437f87c10966 0x154395874500ea 0x2fd436740578002 0x127c02b807100c2) (w 0x16a40a14057892a 0x37437440958fbe 0x12cc03a809981a6 0x1c02b8095022a))) (q (q (w 0x26408a405780aa 0x15c03b85a90fbe 0x15400384b300ea 0x28409a84d480af) (w 0x149411f807782b2 0x289408b87df0b52 0x26616282e4812b 0x1da056c1490a49)) (q (w 0x8fc1a581490b52 0x290a03bc001144a 0xe2c17a87250076 0x1f7c08a80a11226) (w 0x1b3c25380ad00ee 0x52404a805d00e2 0x41a58351012e 0x12b40a8899c8077)))))) (q (q (q (q (q (w 0x1f4c39581350666 0x1c02b80550e8a 0x256272818c80ef 0x1ce4390856b0269) (w 0x4fc5fd8004815b 0x439387290cd6 0x145c1078a10800b 0xcfc158873b0e82)) (q (w 0x1411f8bfd026a 0x25405683fb08c2 0x22842d480a300ee 0x1f7c3f985d70bf2) (w 0x34c08a85670ad2 0x1c03a803b0dd2 0x1602b84b300aa 0xb5448980990ce9))) (q (q (w 0x1cd409a80a1014a 0xd2c1a88a25047e 0x34c09a403b8002 0x1ba438e87350376) (w 0x1c00287950076 0x1b72002c4b300aa 0x107c24485ed0b66 0xc3c30083e9080a)) (q (w 0xe341d782e50f66 0x294374868705aa 0x8fc09a80a10166 0x1d1c3ed87850e5a) (w 0x12cc0038055000a 0xc4c0268072800b 0x174c0024007864e 0xc340018226800b)))) (q (q (q (w 0xc4c10585c30b9e 0x4542b385d70df2 0x1361ca89148077 0x1622002c005158d) (w 0x15600083511226 0x15e00281311189 0x1ce08e87fb0219 0x1cc14e81450c05)) (q (w 0x4a402b83230272 0x2b1c0008005025a 0x8ec0f082b0800b 0x1ce03780ae80af) (w 0x142203bc1570009 0xd4427684c11072 0x457b40998002 0x2b60a980d08147))) (q (q (w 0x25d2057c00112dd 0xfb43ca40c189de 0x184032850081a3 0x35e090813280c3) (w 0x28c49083bd1199 0x16ac34840e18002 0x19b4093811f0c8e 0x3042076c733015a)) (q (w 0x3be429811b04d6 0x7c207ec40713e5 0x40e40981d703a6 0x332021c1650085) (w 0x1dec279411181be 0x1c4539828c8237 0x46e00082eb0236 0x1f343c785d70129))))) (q (q (q (q (w 0x25650a877b0ace 0x10c111845d0b31 0x3243c78b950f2a 0x1ba404a807100da) (w 0x39406f81570236 0x39c137811104da 0x1dea04ac51501d2 0x44404a87ab114a)) (q (w 0x25628a826d04de 0x11d417280fd0d0d 0xd442008601015e 0x39c07d82f481cf) (w 0x25c1a882d51226 0x29403a8059019a 0x2cc37480a110ee 0x25e28985150002))) (q (q (w 0x1a94066c32f1729 0x1e3c3c5810281cf 0x1b403480c904d6 0x39c077822300e2) (w 0x15a42c385670a9a 0x10a073c6cf022a 0x1134036806903ea 0x2a2c3f380ef0446)) (q (w 0x39c28a87ab0f5a 0x4542b3854d0bf2 0x1b3c02c8095012e 0x31c0ab807500a2) (w 0xc400d404380b2 0x6e021812f094e 0x6c367877b172d 0x3c37480b300ea)))) (q (q (q (w 0x10c0878059144a 0x1b3a00dc26f04da 0x6c3d580510ef6 0x1d4087826d04de) (w 0x289400786e90166 0x9200dc0590086 0x1d45cb4031894e 0x2bb400686e4812b)) (q (w 0xa3434c840711fa 0x5f407780710002 0x1ba40598125012a 0x6c02c8a25001e) (w 0x10c28a80310d9e 0x2a2c45280ee812b 0x6c01886cf012a 0x3c3748a250166))) (q (q (w 0x6e03a80590086 0x6a018c0df1039 0x83414b401b81fe 0x5f403682230442) (w 0x167408a8119008e 0x6c30e40438ada 0x142c0f38a22808f 0x25624f843302ba)) (q (w 0x70c0cd849704e9 0xf2c08b85690b0e 0xc451886cf02fa 0x294374866d012a) (w 0x1cfc39980a10166 0x11c02c871500ea 0xba018c0010036 0x5040234097967a)))))))) (q (q (q (q (q (q (q (w 0x67c00181fc81cf 0x15342bf858d0446 0x8e412185670a86 0x1c3432a8c130356) (w 0x1b3c0be83cb175a 0x1cd4018809501ce 0x1d439f86d50e76 0x55c3a280590e2a)) (q (w 0x1512018c0470036 0x8840d58089041a 0x7043f281790446 0x154c2b6859d0386) (w 0x1cd41e584e50bba 0x2cc25986cf02fa 0xc400786e9004a 0x1cfc36a873b093e))) (q (q (w 0x1ce402c871500ea 0x11c00d81570e8a 0x253426986e88037 0x1c5400d80b309c6) (w 0x19b2012c00100b2 0x2eb438f83d902d2 0x1cd402886cf02fa 0x1c540ab8745004a)) (q (w 0x1d402c87330e7e 0x15437440258036 0x164050832301a6 0x432018c01b00ea) (w 0x2c8c1c186cf0cfa 0x144c03a85890292 0xc8c01285150062 0x6a023c0010036)))) (q (q (q (w 0x19431d4051978e 0x12240c887bf104e 0x1d407283071132 0x4028801b083a) (w 0x54c171882680a3 0x196000801b0646 0x1e5416080d11185 0x213a044c7910f1e)) (q (w 0xfd417487bf00c2 0x2241fd87fb02aa 0x408a85670fe6 0x8b417d860280c3) (w 0x175c032806106b6 0x1ba402881150ace 0xc40ab8075008e 0x9600d80250a2a))) (q (q (w 0xccc1c680a30c89 0x1640128a24808f 0x10dc0828092804b 0x55c012801b02ba) (w 0x79c04b40618002 0x1b3c2ee805d00de 0xba4293837f110e 0x1cfc39a866d0352)) (q (w 0x176374815700ea 0x41fd82010845 0x144004811480cb 0x180c24086e900ba) (w 0x1ba4032835b045a 0x16401880ad0ba2 0x9424f801b00ea 0x52004c06102ae))))) (q (q (q (q (w 0x2416782cb105a 0x7aa004c025093e 0x21c30140158002 0x2b407687fb0a26) (w 0xc8c004811d0036 0xd4c0c440098036 0x16740c2401b8002 0x211417d40258bba)) (q (w 0x41c54031830a 0x17600083e680a3 0x26ea030c0010635 0x4383406f8002) (w 0x24e00087248113 0xbd204ac00115d1 0x44bc40978002 0x396000818081a7))) (q (q (w 0x18d2073c00110b1 0x413e40e98002 0x3be00080f081db 0xd2078c001031d) (w 0x402540358002 0x3ee00081be8097 0x12ea07ec0010ae9 0x42cb41038002)) (q (w 0x60008608820b 0x2b0a086c40908bd 0x73408140098012 0x43e0db81ec8207) (w 0x62a088c1b711d5 0x6dc3644115836e 0x12e0db804a8237 0x6208fc1b705f1)))) (q (q (q (w 0x3c3744019836e 0x49623582dc8243 0x2152093c0ff14d1 0x142095c009000a) (w 0x88445d82e70142 0x4b60be883d0bee 0xa2c344807b1589 0x4be1fd86c7026e)) (q (w 0x40a03ec21700f9 0x52c07341038eea 0x304092850e826b 0xe3c0cc40c18776) (w 0x2162458084824b 0x42c1b7809d06b1 0x215204ec40701e2 0x1bb203bc00900ee))) (q (q (w 0x1aec584812f021a 0x1b2c36286b30d6a 0x55c03b8009000a 0x1ae4415876280ef) (w 0x1dc3a587330ef2 0xa7403a808f0012 0x240028b0b0256 0x2654a813c800b)) (q (w 0xb2002c1570009 0x3b4375402d8652 0x1607f800480ef 0x18ac00240ed84c6) (w 0x42e0d3800481e3 0x1207cc0f90009 0x3d400240f781ee 0x43613f800481eb)))))) (q (q (q (q (q (w 0x12095c2810009 0xa0c002412f853e 0x4fe076819e826f 0x120a0cc190009) (w 0x9cc0024143840a 0x54613b8004828b 0x120a9c81f0009 0x1bc00241579452)) (q (w 0x566076857680df 0x145a0aec0ed0b71 0x444002416381da 0x5964fa80048223) (w 0x120b3c71b0009 0x244400241719212 0x34e069800482e7 0x120bccb190009))) (q (q (w 0x394002417f9256 0x606076827881cb 0x1206cc0d90009 0x2dc4002411b8236) (w 0x61648380048307 0x120c4c93f0009 0x216c002418b90be 0x63e0768544831b)) (q (w 0x20a0c8c3c90009 0x218c002408381da 0xe601c80048327 0x120cbc3550009) (w 0x2524002411f823e 0x67e0768950833b 0x12000c0010009 0x3ac00241a18566)))) (q (q (q (w 0xbe076802e81d7 0x12019c0330009 0xb44002405380a6 0x10e0768042800b) (w 0xd4417880fd02d5 0x1de03b862281db 0x3f61fb834f17b9 0x2e9401780730375)) (q (w 0x1362017c0b30b3a 0x18f2039c14509f6 0x1ec02741458812 0xddc1d682d480f7) (w 0x1f43ae41a38142 0x3dc07c85f080fb 0x6a612882ac834f 0x3920dac23f0081))) (q (q (w 0x4da072c35709b6 0x1c5a09bc8070c6e 0x2abc10b86b50f36 0x17dc45d41b78dd2) (w 0x206443385a90996 0x29ec0cf41b982fa 0x8d410e419f835e 0x4bc04e41af83e6)) (q (w 0x2ae05581f8813b 0xe02097c1a50701 0x175c11184cd1682 0x5f44af85670a9a) (w 0x1f3c366872d0166 0x23c28880110bc2 0xaa0d2c13701be 0x12e424a882d02a2))))) (q (q (q (q (w 0x2ac024402b893e 0x2e9c0ed8057035e 0x2abc5ca878b0dc6 0x126038806d0192) (w 0x1e3c3ab82090325 0x3c407b808f0f92 0x10cc09b81a50056 0x2104265843a80af)) (q (w 0x15c0be81c110a6 0x69401580f1011e 0x159c2fc80b30866 0x37c4af85690b0e) (w 0x161c2d48049026e 0x159c2b487df0a9a 0x3c406f808f12be 0x10cc09b81a50056))) (q (q (w 0xfc01a807e8093 0x182c089868105ca 0x210432181cd0eb2 0x3436d4035811e) (w 0x70402d803503b6 0x15a42c3805702fa 0x124374800b022e 0x3e4078802b02ca)) (q (w 0x10cc04780f501ee 0xd60d2813701be 0x1afa024c0f10349 0x19941978333028a) (w 0x1aec0be8339047a 0x215202bc08f0d6a 0x6e411e86650812 0x2c54986e909ce)))) (q (q (q (w 0x1ad401586c700ae 0x23c01a86c50092 0xd60d281370866 0x642015c4330055) (w 0x35404787290412 0xac07b80f10e2e 0x23c0d280350d62 0x33c36c402b826e)) (q (w 0x1d4015403582c2 0x1262058aa08057 0x24da02bcbf71129 0xde202dc3110216) (w 0x5a432f407f865e 0x33e02c8a9e8157 0x432089c059151d 0x1bc07c805b0a5e))) (q (q (w 0x18dc0c8405b8216 0xac047800b0226 0xb6436f400b850e 0x2e008800b00df) (w 0x68404781931725 0x33c143802b001a 0x144403c802b00b6 0x2e4c0c98ac68023)) (q (w 0x23c02d82870342 0x16e015800d00b2 0x8cc1a380070fd1 0x11b42e685dd003a) (w 0x1c40c982bf0342 0x1e5c3af883f1682 0x178407487030f8a 0x23c02c85110906))))))) (q (q (q (q (q (q (w 0x1d4005802b00b6 0x19840b484e8800f 0x1d7c5a683330efa 0x120c24c85e10f2e) (w 0x1c02d808f0a22 0xac02c800b0022 0xab2003cac300ea 0x73c0ea808b0522)) (q (w 0x16a42f2800b805a 0x1e07f80068023 0x7632a884d09c9 0x272015c38d0209) (w 0x3cc013805b81ea 0x1c14007811d01e2 0x1a013c511000e 0x35c3304079853a))) (q (q (w 0x21c3438169165e 0x474288802700f2 0x2ac3424027800e 0x3cc02d8694810f) (w 0x1c007811d00f2 0x13a41dc889a80b7 0x1c08e85110536 0x48c153805b0266)) (q (w 0x1e00380270252 0x5ec0bc813b1189 0x1e623f812a804f 0x1c288805b0d99) (w 0x16c078810880b7 0x3345454007800e 0x19d202dc1db06ea 0x4ba045cb95106e)))) (q (q (q (w 0x2d941b2409d85d2 0x31408d40ab800e 0x1d40198099001a 0x2660558007011e) (w 0x29840cb80e500f1 0x1e9c40e80d30186 0x1e604c800706a2 0x28404580290091)) (q (w 0x2894030865b02c6 0x76c0038351103a 0x1ff401a883d011e 0xdc54f88190b52) (w 0x36c28c808f00f2 0x1c14386950132 0x2d5c1a880968093 0x1260248007129e))) (q (q (w 0x4b436280290f1d 0x5640b185bd085e 0x1c0478351144a 0x20642d487fd006a) (w 0x12401b8a9f03b6 0x36c28c8007050e 0xa604786950132 0x15b401780d50231)) (q (w 0x5d4173837f0bba 0x10c456188c1022a 0x1ba4003808f094a 0x1ca43528040805f) (w 0xad419786c70192 0x1a5406d8a9f08e6 0xbe006802e806b 0x1ba41bb8b17006a))))) (q (q (q (q (w 0x1a5404c808f0052 0x253c00380dc8053 0x19bc16d8756806b 0xde35a87510e9a) (w 0xf2024c07100ad 0x14ca01ec49f000e 0x1ac427386cb0106 0x15e28c86650d7e)) (q (w 0x15c02489150f29 0xddc58b803d006e 0x127c24a80350dd2 0x1c04786950052) (w 0x2a2014c09901b6 0x1c443ab4035800e 0xde35a87170e9a 0xf63168b95038d))) (q (q (w 0x19ba024c06f0051 0x1bec44a4037806e 0x34458880710e1a 0x1c40454057916e) (w 0x16a444a883d01aa 0x6d2037c81903b6 0x3243e987290d4a 0x1fd4365407980de)) (q (w 0x15c03c86c70d8a 0x4e202bc0db006e 0x19402b407980f6 0x124374837700f2) (w 0x2640478029006a 0x66c06f81848053 0x2a8403887f10fd2 0x23c0ed80071726)))) (q (q (q (w 0x14c038836c8093 0x12411986ed023e 0x1c5c9808f03b6 0x12634a8a9f050e) (w 0x1c08b80df0319 0x14e5c9808f00e2 0x3fc03a81490091 0x15e04c8029000e)) (q (w 0x1d74557881b0e9d 0x19635a866f042e 0x1a043d088a90f91 0x50403881910fa6) (w 0x1ee04780071726 0x22dc36586ed0fe9 0x1ec36386c50d7a 0x12403c805700ca))) (q (q (w 0x26401480ff00ea 0x6cc0c04029811e 0x23fc3cb82bd0102 0x1f7c2ab86e30cea) (w 0x1a40368071114a 0x206444a85a90b5a 0x42024c37703b6 0x1ca450a88950fbe)) (q (w 0x1a043dc86f70faa 0x12406487ad0f22 0x158a024c3770dd2 0x6b410988a1010a) (w 0x20bc2b4815f0336 0x1c432a8bad0b82 0x23c0ed8447000e 0x19d411e871c80af)))))) (q (q (q (q (q (w 0x1b402b85f280db 0xa40478a9f0092 0x1a544a783771586 0x159a024c4fd01fe) (w 0x1d343ae80210136 0x1e60038ac30e2e 0x1a540248b17005d 0x722017c94f06ee)) (q (w 0x7c00c83ef08d2 0x1c21884a5011e 0x1f4c04d87288033 0x195444a856703b6) (w 0x7e003808f00e2 0x1c743ca80bf1031 0x23c03c801f0f22 0x10aa00fc0071586))) (q (q (w 0x4e41fe80010a52 0x7a024c007023a 0x6406d804900d6 0x253c3748377005e) (w 0x1c454c83388033 0x19d401e871c805f 0x20642d487df005e 0x23c00c803710aa)) (q (w 0x2eb2017c2870d2a 0x295a01ec08f1532 0xf405082d5065e 0xa1c04781db000e) (w 0x8f4358403d80da 0x2a7c01e80498cca 0xbe34a8019005e 0x17940d5854b0059)))) (q (q (q (w 0x5f43ef84351826 0x208c1208237014a 0x1d7c5578757006e 0x1d4438b874d0cde) (w 0x1a5435a86d90ea6 0x1ed400587ce805b 0x1c34545817d0cfe 0x17942d48071112a)) (q (w 0x1cb201ec6550fbe 0x1c8c390866b0016 0x16a42f28023007a 0x19542b487df0b0e) (w 0x42005c071112a 0xf64218221107a 0x243a017c0ff005d 0x10c0d485ed0a46))) (q (q (w 0x1c745ca878f0f2e 0x1c00587890cea 0x5f401e400b811e 0x1afc35886c50d9a) (w 0x1ab436086650d76 0x19fa005c08f0016 0x1534047823d013a 0x1c9a01ec5f90bae)) (q (w 0xf4390866b05b6 0x12404786550ace 0x1ba41bb800b00da 0x23c34a802d005e) (w 0x4fa005c0190052 0x88c2c0818f0006 0x304c0d5854d0ae2 0x18b40be84350ace))))) (q (q (q (q (w 0xdc120860f046e 0x1d343378aaf0eae 0x1ad436c87530e2e 0x40a001c08f000e) (w 0x183424f86330296 0x289438686a502fa 0x22543ef85a9055a 0x1c432a806f0d36)) (q (w 0xb43078a24805b 0x16ac170402d811e 0x20f432785a9055a 0x2e5430782210d36) (w 0x23c014802d0e3a 0xb600c800b0006 0x16a449385ab0d11 0x8840ec883d0c7a))) (q (q (w 0xbe366808f1086 0xbc050805506ed 0x199435886c502fa 0x23c0148007005a) (w 0xb600c800b0006 0x8f401e81070ced 0x23c32a8567144a 0x1b414a80070346)) (q (w 0x2c00c8003005a 0x64001802d0092 0x9403e40038016 0xdfa012c66f0eae) (w 0x8842cd85db0056 0x94471817d05d2 0xddc07380db0592 0x4e4512804f0642)))) (q (q (q (w 0xc08e800f0242 0xe04780190016 0x236436d803900a1 0x1d3c025819d06a2) (w 0x23c0038b93063e 0x1d443378aaf0eae 0xc03a808f0d6a 0x1a7c008400b8d2a)) (q (w 0x62407a869d0cc6 0x249c15682b1050a 0x161c01187df0b52 0x2e4c03880530ad2) (w 0x442007c08f000e 0x3a008c08f000e 0x1d438280110466 0xcbc07f86c6801f))) (q (q (w 0x3c00cc6bf1726 0xa400186950016 0x67446c80548017 0x37c01d400f800e) (w 0x4d4196835d0306 0x2b2405383810a4e 0x3c3a78065042e 0x19bc3a98b930282)) (q (w 0x2c07f87590eae 0x14c2b385d7000e 0x1d40478aaf0d6a 0xa1a007c0290006) (w 0x16a400882331032 0x4604780530fbe 0x674019800d0bdd 0x1d40078011000e))))))))) (q (q (q (q (q (q (q (w 0x1ca007c00301fe 0x62407e8b5908fe 0x3ac01480f507fa 0x1c09c80e70006) (w 0xe007800b023a 0x125435f804d0d95 0x3e07880028017 0x19d2008c07f0ce9)) (q (w 0x11e40cb4023829a 0x196c04a8b570f4e 0xd44001805905aa 0x343754025800e) (w 0x29402185ed083e 0x64008808f000e 0x22405780f707d2 0x941c683b1074e))) (q (q (w 0x1d41a880d31696 0x1c04880ff050e 0xc07f8059018e 0x117438487e68033) (w 0x29402185ff089a 0x44047817d000e 0x34c5a580ed085a 0x1d4007805906a2)) (q (w 0x1c00180ff050e 0x3fc1438aa30032 0xc02c80ff018e 0x175c24885328023) (w 0x1eaa00cc6a70ace 0x175c2fc8019013a 0x23c35385670a9a 0x243c00283f28033)))) (q (q (q (w 0x1e3c3c480430bda 0x1ba4003808f0032 0x1c8200cc0230006 0x1c743358727063e) (w 0x3fc42a801901aa 0xddc374800f011e 0x1d400180590022 0x16241d580248023)) (q (w 0x4403a80071012 0x8e051856e8033 0x8a012c7c9071a 0x250c1a0896d0882) (w 0x1c407f87c9004a 0x2740474023811e 0x175c2fc8023004b 0x23c35385670a9a))) (q (q (w 0x175c2fc80248047 0x8c2b3867f0a9a 0x1ba40088b930042 0x1d402c801906ee) (w 0x38431e40238006 0x8c35d86c70666 0x8e00180ff0022 0x1c9c39480470a4d)) (q (w 0x8c358871d0cd6 0x1ba4008808f01fe 0x1d400180590032 0x1f441a4821e8047) (w 0x1f341cc82451172 0x175c2a687f30f9e 0x12bc18981988053 0x56c5d6870d0722))))) (q (q (q (q (w 0xa40be888f0a4e 0x23c01085670bf2 0x127c00a4021800e 0x1174549879102aa) (w 0x1e5416088050082 0x3c0108b950f1e 0x8c3748011011e 0xc02c801906ee)) (q (w 0x13fc0ad400f80ea 0x1042ee85ff06fe 0x1c40be82e90086 0x3c33a86850cfe) (w 0xddc3748007011e 0x1d400180590032 0xc4365400f8046 0x3c33284e70d8a))) (q (q (w 0x643748075011e 0x169454d400f8046 0x35438e866b0e4e 0x1ba4011800f0d62) (w 0x16404780750032 0x9c561400f8006 0x3c00283368023 0x1c07140038006)) (q (w 0x3e1498370800b 0xb5405e828701a6 0xc44083b506a2 0x76c44b4015800e) (w 0x1d4454588a50f5a 0x1c45ca40198d7e 0x22ea010c39b112a 0xaec3e48a150fda)))) (q (q (q (w 0x1e5a011c6c70192 0xcbc0ed869907fe 0xb845d34027931e 0xa63ef85a9065e) (w 0x1e5c17082190a9d 0x116c01486550dc6 0x8cc11d82350a1e 0x76c1c9838f0042)) (q (w 0xa64c8898f004e 0x225c21782350361 0x1a943dc80230082 0x1b1c3ac80c90dee) (w 0x23c00380190052 0xae05988548053 0x37c4c880271169 0xe341dd830f01de))) (q (q (w 0x23c01580190052 0x1400a86e90006 0x16a013c0c700ea 0x18542588521033e) (w 0x1e5c44b804300d2 0x2e543c7878b0dc6 0x8d4287845b065e 0x76c01082330476)) (q (w 0x14003808f131e 0x644c580750dd2 0xac03a8015011e 0x282a014c0150dd2) (w 0x1c3421781ab046a 0x28540bb8c13175a 0x1a943dc80230166 0x1d6406486f70f22)))))) (q (q (q (q (q (w 0x8e04780070d8e 0x8a000c4050001 0x1d400a86e90052 0xc01380010776) (w 0x2e40a34015818e 0x20c412b819d0066 0x9e00380030282 0xd4405e80d304f5)) (q (w 0xa600380031102 0x17742ff854d025d 0x85c50a80430ace 0x23c557874d0eae) (w 0x52015c0b3000e 0x3a00ac02701fe 0x34c00182d50cb6 0x2292007c00706a2))) (q (q (w 0x17a416f8117083e 0x17fc2fe85b30ada 0x2ec02882e71176 0x37c076816b085a) (w 0x2bc030809307d2 0xb941d9830f0002 0x34c5a5800f071a 0x1c1a88287016e)) (q (w 0x1d404780150006 0x8fc5ce8bac8003 0x263c0ed80210376 0x1ba404780b30032) (w 0x4374802310aa 0x6063801500ea 0x1d343ae801d0ead 0x8404f85048033)))) (q (q (q (w 0x8fc1ca818702de 0x1c4033832b0f9a 0x2cc32a85670fe6 0x1c34092837e805b) (w 0xb40be82e902b6 0x159c2eb85f90652 0x1ba4059808f0caa 0x2d7428e8b40805b)) (q (w 0x1774313850506fe 0x6a40218395039a 0x2e543c787950042 0x23c00c802d0376) (w 0x1ba405984ab000e 0x1d400a80010ba2 0x2a2c38687888033 0x23c05980190ad6))) (q (q (w 0x5400085d10dd2 0x404132401980ea 0x2c1ca86cd07e2 0x1ad427586bf0d96) (w 0x1744374849f0032 0x651280150002 0x674019800d00ed 0x1c03a80150002)) (q (w 0x2e745d687948003 0x20f45ca82208017 0x206444a85a900e2 0x2e0ed800b047e) (w 0xa4374802b0e2d 0x2f6c022401580ea 0x5a41e0808f0852 0x190c21040198006))))) (q (q (q (q (w 0x40018169011e 0x66c24b80c08043 0x2a4c0208c130466 0x2cc00c817d0042) (w 0x5a403a8007011e 0x5451280010006 0x1601486e9000a 0x177432a88510049)) (q (w 0x23c05980430bfe 0x8e42b94015800e 0x1040ca81d102ba 0x2cc0be806300be) (w 0x1c5c3ae87570c92 0x1c04786d90ea6 0x125408784bc8033 0xc204808f093e))) (q (q (w 0x23c00580228043 0x6401082150166 0x10240a486e9006a 0x400180070a32) (w 0x5a4477400b800a 0x1ac3a680198006 0x15c45140218002 0x2cc00f823f0376)) (q (w 0x1ac0108a25000a 0x63a00fc94f0dd2 0x5dc11c81d1011a 0x285402084350e7a) (w 0x1ba40db86490166 0x2abc00c85d102d2 0x400180070e9a 0x143ae87530db2)))) (q (q (q (w 0x1c5c00f875702fa 0x34c0b54019811e 0x21e41d783510036 0x21a00dc003000e) (w 0x5f40da889703b2 0x3ec0b48a93008a 0x23c00180cb0166 0x6400d86e9144a)) (q (w 0x14000800b003e 0x20bc24740059586 0x5fc0ab82850142 0x19ec0e0819b02ea) (w 0x2a4402985690b0e 0x23c32180071726 0x3fc001840908be 0x60028b930002))) (q (q (w 0x9c0038b6502e5 0x4ba000c0050002 0x2002c5d70bf2 0x3fc12c40098012) (w 0x2600080090017 0x7042c2854d0009 0x48409e88a505d2 0x48405981db011e)) (q (w 0x240988a8b144a 0x23c000807502da 0x1656180010016 0x1c05a80b90315) (w 0x178c0ab40098006 0x1c075810b0012 0x1407d80028013 0x600081390012))))))) (q (q (q (q (w 0x4c0b5400581e2 0x545cb4009800e 0x2e4c56186e9058e 0x403a80110052) (w 0xb9405880ae8017 0x5ac00784e1007e 0x2dc07f80d3050e 0x1d4002800706a2)) (q (w 0x2c0018001029e 0x50c0728170801f 0x1e0068009000e 0x188c004c0b30039) (w 0x69c36980d90dd6 0x164374808f001a 0x1c07c80f70002 0x1403a800b001e))) (q (q (w 0x24462401190aa 0x2b0c5a98b93172e 0x23c00883c3166a 0x1ba4005800300ea) (w 0x5ea004c001001e 0x2c002800701ea 0xa002c1270012 0x60008005015a)) (q (w 0xb5c0004003859a 0x1e1658000800b 0x2772004c7ef0001 0x243ee8001094a) (w 0x3400b860b0ec6 0x1942004c0010026 0x2e0068013002e 0x7bc3b380b310a5)))) (q (q (w 0x144443d84dd05a6 0x1743ee80df0f0a 0x2d9400180010012 0x59c0be8007000a) (w 0x1f743c2851102a6 0x1a8400580090eea 0x4c0068b650d72 0x3fc04780010006)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h40 h59 h61 h79 h84 h86 h90 h95 h103 h109 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1274,(R u109 Z2362 109),Z3794⟩,⟨(R u1 Z411 1),(R Z1498 u125 125),(R (R u117 Z2747 117) u125 125),Z3936⟩,⟨Z681,(R u98 Z1827 98),(R (R Z3092 u59 59) u64 64),Z4014⟩,⟨Z941,(R (R Z2196 u47 47) u59 59),Z3521,Z4100⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1366 u31 31) u59 59),Z2474,Z3860⟩,⟨Z512,Z1542,(R u127 Z2837 127),Z3954⟩,⟨Z779,(R u98 Z1949 98),(R u61 Z3186 61),Z4041⟩,⟨Z1063,Z2241,Z3589,Z4120⟩⟩,⟨⟨Z174,Z1402,(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨Z558,(R u34 (R u1 Z1663 1) 34),(R (R Z2911 u104 104) u128 128),(R Z3973 u79 79)⟩,⟨Z795,Z2064,Z3321,Z4061⟩,⟨(R (R Z1154 u31 31) u55 55),Z2268,Z3641,Z4149⟩⟩,⟨⟨Z305,(R (R Z1446 u84 84) u90 90),Z2671,Z3917⟩,⟨Z619,(R u98 Z1740 98),Z2966,Z3992⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2132 34),Z3452,(R Z4079 u103 103)⟩,⟨Z1200,(R (R u109 Z2325 109) u125 125),Z3747,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1285 u90 90),Z2367,Z3816⟩,⟨(R u1 Z423 1),Z1502,(R (R u117 Z2752 117) u125 125),(R Z3940 u79 79)⟩,⟨Z713,(R Z1850 u104 104),(R (R Z3118 u123 123) u128 128),Z4019⟩,⟨Z963,(R Z2221 u123 123),Z3542,(R Z4105 u103 103)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1389 u95 95) u123 123),(R (R Z2486 u104 104) u128 128),Z3866⟩,⟨Z522,Z1617,(R u127 Z2850 127),Z3959⟩,⟨Z783,(R u40 Z2013 40),(R Z3203 u64 64),Z4046⟩,⟨(R Z1070 u86 86),Z2253,Z3614,Z4134⟩⟩,⟨⟨(R u1 Z206 1),Z1407,Z2604,Z3903⟩,⟨(R Z564 u79 79),(R u98 (R u65 Z1689 65) 98),(R u61 Z2919 61),(R Z3978 u79 79)⟩,⟨Z816,(R Z2089 u45 45),Z3327,Z4065⟩,⟨(R Z1180 u95 95),Z2275,Z3684,Z4154⟩⟩,⟨⟨Z314,(R u61 Z1457 61),Z2681,Z3921⟩,⟨Z632,Z1763,Z2989,Z3996⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2145 98),Z3464,Z4085⟩,⟨Z1218,Z2329,Z3762,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),Z2374,Z3829⟩,⟨(R u65 Z443 65),Z1513,(R Z2776 u53 53),Z3945⟩,⟨Z735,(R u117 (R u109 Z1898 109) 117),(R u63 (R u61 Z3125 61) 63),Z4027⟩,⟨(R Z967 u84 84),Z2227,Z3560,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),(R u117 Z2525 117),Z3872⟩,⟨Z530,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z787,(R u40 Z2020 40),(R (R Z3224 u125 125) u128 128),Z4051⟩,⟨(R u18 Z1088 18),Z2257,Z3618,Z4139⟩⟩,⟨⟨(R u65 Z231 65),Z1418,(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨Z597,(R u34 (R Z1729 u2 2) 34),Z2946,Z3983⟩,⟨Z821,(R u109 Z2102 109),Z3337,Z4070⟩,⟨Z1185,(R u109 Z2307 109),Z3704,Z4162⟩⟩,⟨⟨Z320,(R Z1468 u31 31),(R u117 Z2729 117),Z3926⟩,⟨Z652,Z1792,Z2997,Z4004⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),Z3489,Z4090⟩,⟨Z1236,Z2344,Z3769,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1306 18),(R u127 Z2414 127),Z3848⟩,⟨(R u65 Z450 65),Z1525,(R u117 Z2787 117),(R Z3949 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),(R u40 (R u34 Z1918 34) 40),Z3177,Z4036⟩,⟨(R u18 Z985 18),Z2233,Z3577,Z4115⟩⟩,⟨⟨(R u65 Z129 65),Z1398,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨Z546,(R (R Z1655 u95 95) u128 128),(R (R Z2906 u104 104) u128 128),(R Z3968 u79 79)⟩,⟨Z791,(R u40 Z2028 40),(R Z3228 u125 125),Z4056⟩,⟨Z1135,Z2262,Z3633,Z4145⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1439,(R Z2646 u123 123),Z3912⟩,⟨Z612,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z3987⟩,⟨(R Z826 u79 79),Z2114,Z3437,Z4075⟩,⟨Z1190,(R u109 Z2315 109),Z3721,Z4166⟩⟩,⟨⟨(R u40 Z363 40),Z1490,(R u117 Z2738 117),Z3931⟩,⟨(R u109 Z664 109),(R u40 (R u34 Z1810 34) 40),(R Z3016 u90 90),Z4010⟩,⟨Z926,Z2170,Z3496,Z4096⟩,⟨Z1251,(R u109 Z2357 109),Z3787,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1277,(R u109 Z2363 109),Z3799⟩,⟨(R u1 Z414 1),(R (R Z1499 u95 95) u125 125),(R (R u117 Z2748 117) u125 125),Z3937⟩,⟨Z694,(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),Z4015⟩,⟨Z960,(R Z2217 u123 123),Z3536,Z4101⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1367 u31 31) u59 59),(R (R Z2482 u104 104) u128 128),Z3861⟩,⟨Z513,(R (R Z1547 u86 86) u90 90),(R u127 Z2841 127),Z3955⟩,⟨Z780,(R u98 Z1950 98),(R u61 Z3187 61),Z4042⟩,⟨(R u117 Z1064 117),Z2242,Z3591,Z4121⟩⟩,⟨⟨Z185,Z1403,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R Z559 u79 79),(R u34 (R u1 Z1666 1) 34),Z2912,(R Z3974 u79 79)⟩,⟨Z796,Z2067,Z3323,Z4062⟩,⟨(R (R Z1155 u31 31) u55 55),Z2269,Z3661,Z4150⟩⟩,⟨⟨Z308,Z1447,Z2673,Z3918⟩,⟨Z620,(R u98 Z1742 98),Z2968,(R Z3993 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2134 34),Z3460,(R Z4080 u103 103)⟩,⟨Z1202,(R (R u109 Z2326 109) u125 125),Z3756,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1286 u90 90),Z2369,Z3823⟩,⟨(R u1 Z424 1),Z1503,Z2753,Z3941⟩,⟨Z720,Z1852,(R (R Z3119 u123 123) u128 128),Z4020⟩,⟨(R Z964 u84 84),(R Z2222 u123 123),Z3543,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1390 u95 95) u123 123),(R (R Z2487 u104 104) u128 128),Z3868⟩,⟨Z524,(R (R Z1628 u31 31) u64 64),Z2859,Z3960⟩,⟨Z784,(R u40 Z2016 40),Z3221,Z4048⟩,⟨(R u18 Z1077 18),Z2254,Z3615,Z4135⟩⟩,⟨⟨(R u1 Z211 1),Z1412,(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z565,(R u98 (R u65 Z1692 65) 98),(R u61 Z2930 61),(R Z3979 u79 79)⟩,⟨Z818,(R u109 Z2091 109),Z3328,Z4066⟩,⟨(R Z1181 u95 95),(R u109 Z2303 109),Z3686,Z4155⟩⟩,⟨⟨Z315,(R u61 Z1465 61),Z2690,Z3923⟩,⟨(R Z643 u45 45),Z1780,Z2990,Z4000⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2148 98),Z3465,Z4086⟩,⟨Z1228,Z2341,Z3763,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1299 18),Z2375,Z3830⟩,⟨(R u65 Z446 65),Z1514,(R Z2778 u53 53),Z3946⟩,⟨(R Z745 u31 31),(R u40 (R u34 Z1906 34) 40),(R u63 (R u61 Z3128 61) 63),Z4030⟩,⟨(R u18 Z972 18),Z2228,Z3561,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1394,Z2538,Z3874⟩,⟨Z531,Z1643,Z2889,(R Z3965 u79 79)⟩,⟨Z788,(R u40 Z2021 40),(R (R Z3225 u125 125) u128 128),Z4052⟩,⟨(R u18 Z1089 18),Z2258,Z3619,Z4140⟩⟩,⟨⟨(R u65 Z237 65),Z1426,(R Z2641 u123 123),Z3909⟩,⟨Z598,(R u98 Z1730 98),Z2948,Z3984⟩,⟨Z822,(R u109 Z2103 109),Z3339,Z4071⟩,⟨Z1186,(R u109 Z2309 109),Z3706,Z4163⟩⟩,⟨⟨Z329,Z1478,(R u117 Z2730 117),Z3927⟩,⟨(R u109 Z653 109),(R Z1794 u103 103),Z3003,Z4005⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u98 Z2157 98),Z3491,Z4091⟩,⟨Z1239,Z2345,Z3771,Z1239⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1341,(R u127 (R u109 Z2420 109) 127),Z3849⟩,⟨(R u65 Z452 65),Z1529,Z2793,Z3950⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1936 98),(R u61 Z3183 61),Z4037⟩,⟨Z1023,Z2235,Z3578,Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1399,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨Z547,(R (R Z1656 u95 95) u128 128),(R Z2907 u128 128),(R (R Z3969 u79 79) u103 103)⟩,⟨Z792,(R u40 Z2029 40),(R u127 Z3260 127),Z4057⟩,⟨(R Z1150 u31 31),Z2265,Z3635,Z4146⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1441 u84 84) u90 90),Z2647,Z3914⟩,⟨Z613,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z3988⟩,⟨(R Z827 u79 79),Z2117,Z3439,Z4076⟩,⟨Z1191,(R u109 Z2317 109),Z3722,Z4167⟩⟩,⟨⟨Z387,(R (R Z1495 u95 95) u125 125),(R u117 Z2739 117),Z3932⟩,⟨(R Z665 u79 79),(R u40 (R u34 Z1811 34) 40),(R Z3017 u90 90),Z4011⟩,⟨Z934,(R (R Z2191 u47 47) u59 59),Z3498,Z4097⟩,⟨Z1259,(R u109 Z2358 109),Z3789,Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1280,(R u109 Z2364 109),Z3800⟩,⟨(R u1 Z417 1),Z1500,(R (R u117 Z2750 117) u125 125),Z3938⟩,⟨Z695,(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),Z4016⟩,⟨Z961,Z2218,Z3539,Z4102⟩⟩,⟨⟨(R u1 Z100 1),Z1370,(R Z2484 u128 128),Z3863⟩,⟨Z518,(R (R Z1552 u86 86) u90 90),(R u127 (R u117 Z2843 117) 127),Z3957⟩,⟨Z781,(R u40 Z1965 40),Z3195,Z4043⟩,⟨(R u117 Z1065 117),Z2250,Z3602,Z4122⟩⟩,⟨⟨(R u1 Z195 1),Z1404,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1668 1) 34),(R u61 Z2917 61),(R Z3975 u79 79)⟩,⟨Z814,Z2068,Z3324,Z4063⟩,⟨(R Z1177 u95 95),Z2271,Z3665,Z4151⟩⟩,⟨⟨Z309,(R u61 Z1454 61),Z2678,(R Z3919 u79 79)⟩,⟨Z621,(R u98 (R Z1745 u66 66) 98),Z2977,(R Z3994 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2135 34),Z3462,Z4081⟩,⟨Z1216,(R (R u109 Z2327 109) u125 125),Z3758,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1290 18),Z2370,Z3826⟩,⟨(R u1 Z426 1),Z1504,Z2767,Z3942⟩,⟨Z722,(R (R Z1877 u45 45) u53 53),(R (R Z3120 u123 123) u128 128),Z4021⟩,⟨(R Z965 u84 84),Z2223,Z3553,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1391 u123 123),Z2488,Z3869⟩,⟨Z525,(R (R Z1629 u31 31) u64 64),(R u40 Z2875 40),(R Z3961 u79 79)⟩,⟨Z785,(R u40 Z2017 40),Z3222,Z4049⟩,⟨(R u18 Z1081 18),Z2255,Z3616,Z4137⟩⟩,⟨⟨(R u1 Z212 1),Z1413,(R (R Z2616 u55 55) u59 59),Z3905⟩,⟨Z588,(R u98 (R u65 Z1694 65) 98),(R u61 Z2931 61),(R Z3980 u79 79)⟩,⟨Z819,Z2093,Z3333,(R Z4067 u103 103)⟩,⟨Z1182,(R u109 Z2304 109),Z3688,Z4156⟩⟩,⟨⟨Z317,(R u61 Z1466 61),(R Z2696 u84 84),Z3924⟩,⟨Z650,Z1781,Z2992,Z4002⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2151 98),Z3467,Z4088⟩,⟨(R (R Z1229 u84 84) u86 86),Z2342,Z3764,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1302 18),Z2381,Z3832⟩,⟨(R u65 Z447 65),Z1515,(R u117 Z2781 117),Z3947⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 (R u34 Z1916 34) 40),(R u63 (R u61 Z3137 61) 63),Z4034⟩,⟨(R u18 Z981 18),Z2229,Z3572,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1395,Z2541,Z3875⟩,⟨Z541,Z1646,Z2892,(R Z3966 u79 79)⟩,⟨Z789,(R u40 Z2025 40),(R (R Z3226 u125 125) u128 128),(R Z4053 u103 103)⟩,⟨(R u18 Z1094 18),Z2259,Z3620,Z4141⟩⟩,⟨⟨(R u65 Z238 65),Z1427,(R Z2642 u123 123),Z3910⟩,⟨Z603,(R u98 Z1731 98),Z2958,Z3985⟩,⟨Z823,Z2106,Z3341,Z4072⟩,⟨Z1187,(R u109 Z2311 109),Z3716,Z4164⟩⟩,⟨⟨Z332,Z1479,(R u117 Z2732 117),(R Z3928 u103 103)⟩,⟨(R u109 Z654 109),(R Z1795 u103 103),(R Z3013 u90 90),Z4006⟩,⟨Z917,(R u98 Z2158 98),Z3493,Z4092⟩,⟨Z1247,(R Z2354 u45 45),Z3774,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u31 31) u59 59),Z2435,Z3854⟩,⟨Z486,Z1530,(R Z2805 u86 86),Z3952⟩,⟨Z777,(R u98 Z1937 98),(R u61 Z3184 61),(R Z4038 u103 103)⟩,⟨Z1025,Z2236,Z3579,Z4117⟩⟩,⟨⟨Z139,Z1400,(R u34 (R u18 Z2561 18) 34),(R Z3897 u79 79)⟩,⟨Z548,(R (R Z1657 u95 95) u128 128),(R (R Z2909 u104 104) u128 128),(R Z3970 u79 79)⟩,⟨Z793,(R u40 Z2030 40),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4058⟩,⟨(R (R Z1151 u31 31) u55 55),Z2266,Z3637,Z4147⟩⟩,⟨⟨Z300,(R (R Z1442 u84 84) u90 90),Z2652,Z3915⟩,⟨Z616,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z3990⟩,⟨Z830,(R u34 Z2119 34),Z3445,Z4077⟩,⟨Z1192,(R u109 Z2320 109),Z3724,Z1192⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z1496 u95 95) u125 125),(R u117 Z2742 117),Z3933⟩,⟨Z671,(R u40 (R u34 Z1812 34) 40),Z3071,Z4012⟩,⟨Z935,(R (R Z2193 u47 47) u59 59),Z3505,Z4098⟩,⟨Z1260,(R u109 Z2359 109),Z3791,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1282 u90 90),(R u109 Z2365 109),Z3813⟩,⟨(R u1 Z421 1),Z1501,(R (R u117 Z2751 117) u125 125),Z3939⟩,⟨Z701,(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),Z4017⟩,⟨Z962,(R Z2219 u123 123),Z3540,(R Z4103 u103 103)⟩⟩,⟨⟨(R u1 Z101 1),Z1381,(R (R Z2485 u104 104) u128 128),Z3864⟩,⟨Z519,Z1606,(R u127 (R u117 Z2847 117) 127),Z3958⟩,⟨Z782,(R (R Z1984 u47 47) u55 55),Z3196,Z4044⟩,⟨(R u117 Z1069 117),Z2252,Z3613,Z4123⟩⟩,⟨⟨(R u1 Z205 1),Z1406,Z2594,Z3902⟩,⟨(R Z561 u79 79),(R u34 (R u1 Z1669 1) 34),(R u61 Z2918 61),(R Z3977 u79 79)⟩,⟨Z815,Z2080,Z3325,Z4064⟩,⟨(R Z1179 u95 95),Z2273,Z3683,Z4152⟩⟩,⟨⟨Z310,(R u61 Z1456 61),Z2679,Z3920⟩,⟨Z630,Z1746,Z2978,Z3995⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2137 34),Z3463,Z4082⟩,⟨Z1217,(R (R u109 Z2328 109) u125 125),Z3760,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1293 18),Z2371,Z3828⟩,⟨(R u65 Z440 65),Z1512,Z2768,Z3944⟩,⟨Z726,(R u117 (R u109 Z1886 109) 117),(R (R Z3122 u123 123) u128 128),(R Z4022 u103 103)⟩,⟨(R Z966 u84 84),Z2224,Z3559,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1392 u95 95) u123 123),(R Z2513 u53 53),Z3870⟩,⟨Z529,(R (R Z1630 u31 31) u64 64),(R u40 Z2878 40),(R Z3962 u79 79)⟩,⟨Z786,(R u40 Z2019 40),Z3223,Z4050⟩,⟨(R u18 Z1083 18),Z2256,Z3617,Z4138⟩⟩,⟨⟨(R u65 Z226 65),Z1414,(R (R Z2619 u55 55) u59 59),(R Z3906 u103 103)⟩,⟨Z590,(R u98 (R u65 Z1695 65) 98),Z2932,Z3982⟩,⟨Z820,(R u109 Z2096 109),Z3335,Z4068⟩,⟨Z1184,(R u109 Z2306 109),Z3697,Z4157⟩⟩,⟨⟨Z318,(R u61 Z1467 61),(R Z2697 u84 84),Z3925⟩,⟨(R u109 Z651 109),Z1782,Z2994,Z4003⟩,⟨(R u18 Z891 18),(R u98 Z2152 98),Z3488,Z4089⟩,⟨Z1235,Z2343,Z3765,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1303 18),(R u127 (R u109 Z2411 109) 127),Z3847⟩,⟨(R u65 Z449 65),Z1516,(R u117 Z2782 117),Z3948⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1917 34) 40),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4035⟩,⟨(R u18 Z983 18),Z2230,Z3575,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z1397,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z542,(R (R Z1654 u95 95) u128 128),Z2898,(R Z3967 u79 79)⟩,⟨Z790,(R u40 Z2026 40),(R (R Z3227 u125 125) u128 128),Z4054⟩,⟨Z1129,Z2261,Z3632,Z4142⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R Z2645 u123 123),Z3911⟩,⟨Z610,(R u98 Z1732 98),(R (R Z2959 u123 123) u125 125),Z3986⟩,⟨(R Z825 u79 79),(R u109 Z2109 109),Z3434,Z4073⟩,⟨Z1189,(R u109 Z2313 109),Z3719,Z4165⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1481,(R u117 Z2736 117),Z3929⟩,⟨(R u109 Z663 109),(R u40 (R u34 Z1800 34) 40),(R Z3015 u90 90),Z4009⟩,⟨Z922,(R u98 Z2160 98),Z3495,Z4095⟩,⟨Z1248,(R u109 Z2356 109),Z3784,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3858⟩,⟨(R (R Z510 u66 66) u90 90),Z1536,(R u127 (R u117 Z2834 117) 127),Z3953⟩,⟨Z778,(R u98 Z1948 98),(R u61 Z3185 61),Z4039⟩,⟨(R Z1048 u53 53),Z2240,Z3582,Z4118⟩⟩,⟨⟨Z172,Z1401,(R u98 (R u82 Z2577 82) 98),Z3898⟩,⟨Z554,Z1659,(R (R Z2910 u104 104) u128 128),(R Z3972 u79 79)⟩,⟨Z794,(R u40 Z2031 40),Z3317,Z4059⟩,⟨(R (R Z1153 u31 31) u55 55),Z2267,Z3639,Z4148⟩⟩,⟨⟨Z302,(R (R Z1444 u84 84) u90 90),Z2670,Z3916⟩,⟨Z618,(R u98 Z1739 98),Z2965,Z3991⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2122 34),Z3449,Z4078⟩,⟨Z1197,(R (R u109 Z2323 109) u125 125),Z3745,Z1197⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1497 u95 95) u125 125),(R u117 Z2745 117),Z3934⟩,⟨Z677,(R u34 Z1813 34),Z3091,Z4013⟩,⟨Z938,(R (R Z2195 u47 47) u59 59),Z3517,Z4099⟩,⟨Z1273,(R u109 Z2361 109),Z3792,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
