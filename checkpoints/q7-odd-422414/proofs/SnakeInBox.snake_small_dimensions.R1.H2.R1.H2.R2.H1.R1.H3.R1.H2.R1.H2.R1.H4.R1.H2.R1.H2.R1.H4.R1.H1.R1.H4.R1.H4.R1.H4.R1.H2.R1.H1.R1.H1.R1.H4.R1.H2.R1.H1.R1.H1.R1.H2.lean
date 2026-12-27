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
private def s2573409 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094124075) (lf 136355885498580) (lf 141838208024582)) (node (lf 1677910035) (lf 15906611405) (lf 3244331) (lf 1677910035)) (node (lf 53328528777241) (lf 14967087307) (lf 3391869) (lf 53328528777241)) (node (lf 1450033) (lf 136355080093896) (lf 1753174) (lf 1450033))) (node (node (lf 13356032135) (lf 35738222026781) (lf 207816020082746) (lf 13356032135)) (node (lf 1253401) (lf 6241820755) (lf 3408193) (lf 1253401)) (node (lf 123708011454617) (lf 68725987057741) (lf 85772107743256) (lf 123708011454617)) (node (lf 1466419) (lf 1941613) (lf 133056342933606) (lf 1466419))) (node (node (lf 1140973575) (lf 1441187618913452080) (lf 1958111) (lf 1140973575)) (node (lf 10537361555) (lf 122610110881943) (lf 3440993) (lf 10537361555)) (node (lf 3825541129) (lf 139103053717661) (lf 131951865233436) (lf 3825541129)) (node (lf 1396146674501828630) (lf 16175194287) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 3422724115) (lf 127008023044231) (lf 3490073) (lf 3422724115)) (node (lf 1812127759) (lf 136904298930391) (lf 3285391) (lf 1812127759)) (node (lf 1941681) (lf 16242229475) (lf 105565599039546) (lf 1941681)) (node (lf 66524279136281) (lf 134706483716275) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 9799024774) (lf 3959775259) (lf 1693419988130267224) (lf 9799024774)) (node (lf 5838659603) (lf 6510157841) (lf 3506479) (lf 5838659603)) (node (lf 35736342700049) (lf 14832722075) (lf 85771570872336) (lf 35736342700049)) (node (lf 62126769446959) (lf 16040960171) (lf 1982578) (lf 62126769446959))) (node (node (lf 109961364447366) (lf 12953559227) (lf 8389501021) (lf 109961364447366)) (node (lf 119309428072601) (lf 14832804051) (lf 3522881) (lf 119309428072601)) (node (lf 19596214312) (lf 15101305037) (lf 1245208) (lf 19596214312)) (node (lf 102816619585683) (lf 16980517101) (lf 136355548954736) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 106115557105825) (lf 3227907) (lf 96216999387275)) (node (lf 12550627467) (lf 999917328870719638) (lf 3162467) (lf 12550627467)) (node (lf 1433771) (lf 15101321431) (lf 100067235512366) (lf 1433771)) (node (lf 101717107957911) (lf 7584194609) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 12013707411) (lf 7047028807) (lf 3359007) (lf 12013707411)) (node (lf 157231907782670) (lf 136903762043033) (lf 3539313) (lf 157231907782670)) (node (lf 1062952877965000844) (lf 131407143526567) (lf 126456320278586) (lf 1062952877965000844)) (node (lf 66524816023577) (lf 134156727763122) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 4765048839) (lf 102816351084699) (lf 136905641238713) (lf 4765048839)) (node (lf 118207768879251) (lf 1522279351851835410) (lf 3359031) (lf 118207768879251)) (node (lf 88521223381137) (lf 14161633435) (lf 105562780467216) (lf 88521223381137)) (node (lf 12953460911) (lf 16040878251) (lf 133055269191766) (lf 12953460911))) (node (node (lf 10403045515) (lf 16980091067) (lf 14020088509751603462204) (lf 10403045515)) (node (lf 7969822190145161576584) (lf 14564368533) (lf 3342661) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 14832803997) (lf 136349643374616) (lf 100617059360903)) (node (lf 102266796662930) (lf 2072813) (lf 138555109113976) (lf 102266796662930))) (node (node (lf 3288473613) (lf 106115221553312) (lf 3449251) (lf 3288473613)) (node (lf 51131384569883) (lf 66526963769431) (lf 3359079) (lf 51131384569883)) (node (lf 12550791339) (lf 123709890961569) (lf 102266795671606) (lf 12550791339)) (node (lf 828762948696850582) (lf 1085498367919587504) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 14161207443) (lf 14564270217) (lf 3490079) (lf 14161207443)) (node (lf 4362346525) (lf 136904298930377) (lf 3375481) (lf 4362346525)) (node (lf 1360113478899417126) (lf 1071983720075411622) (lf 138550948364346) (lf 1360113478899417126)) (node (lf 136902151184567) (lf 68727597867093) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 11208351879) (lf 846779546229620890) (lf 136904768684216) (lf 11208351879)) (node (lf 118209782145171) (lf 14430134419) (lf 3522871) (lf 118209782145171)) (node (lf 123705863938193) (lf 120960373571738) (lf 131951059927056) (lf 123705863938193)) (node (lf 132504104607919) (lf 130857723248810) (lf 131956428636256) (lf 132504104607919))) (node (node (lf 9731940491) (lf 139101174472861) (lf 139104597410012) (lf 9731940491)) (node (lf 3959660571) (lf 1540279456911474758) (lf 3490135) (lf 3959660571)) (node (lf 100067236438150) (lf 139103322218709) (lf 105563585773596) (lf 100067236438150)) (node (lf 7852171315) (lf 16175177933) (lf 7852171315) (lf 7852171315))) (node (node (lf 792713258540826760) (lf 1745101) (lf 3383707) (lf 792713258540826760)) (node (lf 121508719763613) (lf 123709622509781) (lf 3539303) (lf 121508719763613)) (node (lf 1548459) (lf 123709823844512) (lf 123157516910646) (lf 1548459)) (node (lf 35737953558581) (lf 1990771) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 46731190542357) (lf 893005) (lf 3227941) (lf 46731190542357)) (node (lf 6509830169) (lf 8265118743802991411352) (lf 3187075) (lf 6509830169)) (node (lf 1071953480082866342) (lf 136905372803303) (lf 131954281152576) (lf 1071953480082866342)) (node (lf 136352328261814) (lf 139104933028083) (lf 136352328261814) (lf 136352328261814))))) (node (node (node (node (lf 1138823) (lf 4094124059) (lf 138554908754132) (lf 1138823)) (node (lf 3691192343) (lf 7584096333) (lf 3359023) (lf 3691192343)) (node (lf 35736342732817) (lf 14967087259) (lf 3416479) (lf 35736342732817)) (node (lf 35737416622121) (lf 136355549880520) (lf 1835104) (lf 35737416622121))) (node (node (lf 9740205152083657170950) (lf 68723839311931) (lf 2072701) (lf 9740205152083657170950)) (node (lf 84628054252200188107210772) (lf 7852499029) (lf 3440961) (lf 84628054252200188107210772)) (node (lf 123708011454609) (lf 53332555702301) (lf 100065759117336) (lf 123708011454609)) (node (lf 32439284441139) (lf 68727060930637) (lf 136354877866086) (lf 32439284441139))) (node (node (lf 3154255887) (lf 1441187618913452064) (lf 1949918) (lf 3154255887)) (node (lf 10537361547) (lf 999917878962176198) (lf 3490145) (lf 10537361547)) (node (lf 1400875) (lf 139103053652125) (lf 133051376877596) (lf 1400875)) (node (lf 1396146674501730326) (lf 1958119) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 5570224147) (lf 117661167575174) (lf 3522841) (lf 5570224147)) (node (lf 157232310468630) (lf 123709622509721) (lf 3441009) (lf 157232310468630)) (node (lf 1548429) (lf 1612345848116297766) (lf 1523770) (lf 1548429)) (node (lf 35737953542169) (lf 134706483585203) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 1105927) (lf 103916399648939) (lf 1693419988130267192) (lf 1105927)) (node (lf 5838659591) (lf 7583899665) (lf 3522863) (lf 5838659591)) (node (lf 53328528744465) (lf 14967005387) (lf 95667175669776) (lf 53328528744465)) (node (lf 62125695688721) (lf 15906660555) (lf 2031736) (lf 62125695688721))) (node (node (lf 1006739467) (lf 106115557187741) (lf 8389500989) (lf 1006739467)) (node (lf 6789122479188201341064) (lf 16443416787) (lf 3547567) (lf 6789122479188201341064)) (node (lf 1368103) (lf 16980386013) (lf 117657945423896) (lf 1368103)) (node (lf 133603213631667) (lf 16175177933) (lf 138554572243056) (lf 133603213631667))) (node (node (lf 96216999387271) (lf 106115490054320) (lf 3293443) (lf 96216999387271)) (node (lf 837755303000948874) (lf 1777753) (lf 3228003) (lf 837755303000948874)) (node (lf 12550758539) (lf 1827031) (lf 105564793733166) (lf 12550758539)) (node (lf 100617327796375) (lf 7584161841) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 14161191059) (lf 14564270279) (lf 3408159) (lf 14161191059)) (node (lf 1318945) (lf 136904298930389) (lf 3309941) (lf 1318945)) (node (lf 1433647) (lf 1071984270166999238) (lf 131953878499386) (lf 1433647)) (node (lf 66524279021593) (lf 133605831098546) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 9597689991) (lf 103366643826858) (lf 136905574121688) (lf 9597689991)) (node (lf 100615582834823) (lf 133605092925651) (lf 3424567) (lf 100615582834823)) (node (lf 106113677893785) (lf 122060556353738) (lf 1179664) (lf 106113677893785)) (node (lf 11879702673) (lf 16040681643) (lf 136353804124246) (lf 11879702673))) (node (node (lf 11476787339) (lf 139100906021021) (lf 139104664527069) (lf 11476787339)) (node (lf 1269787) (lf 16443482325) (lf 3342675) (lf 1269787)) (node (lf 127005875364007) (lf 16980353229) (lf 138548666662936) (lf 127005875364007)) (node (lf 133053122240658) (lf 1941709) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 82208726765350394861289480) (lf 178126521466952) (lf 3482023) (lf 82208726765350394861289480)) (node (lf 85835946946058649289785356) (lf 53332287348761) (lf 3424615) (lf 85835946946058649289785356)) (node (lf 11745452171) (lf 123709958095064) (lf 105565330604086) (lf 11745452171)) (node (lf 101167352037526) (lf 132507124990128) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 12013756563) (lf 15638012041) (lf 3522847) (lf 12013756563)) (node (lf 6509830173) (lf 123709622395033) (lf 3424633) (lf 6509830173)) (node (lf 1360113478899417102) (lf 1908841) (lf 1572928) (lf 1360113478899417102)) (node (lf 136901614297241) (lf 68727597867061) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13355835527) (lf 102816283967642) (lf 1024115) (lf 13355835527)) (node (lf 118209782145159) (lf 133605092909203) (lf 3211577) (lf 118209782145159)) (node (lf 123708011454621) (lf 122059885199514) (lf 133050571571216) (lf 123708011454621)) (node (lf 12953460881) (lf 130857723052202) (lf 133055940280416) (lf 12953460881))) (node (node (lf 10537279629) (lf 16980091037) (lf 139104597409980) (lf 10537279629)) (node (lf 3959644179) (lf 1540279456911474710) (lf 3539287) (lf 3959644179)) (node (lf 126455515504774) (lf 139103322218701) (lf 1277980) (lf 126455515504774)) (node (lf 7852204085) (lf 16980484301) (lf 7852204085) (lf 7852204085))) (node (node (lf 792721505079378060) (lf 14228750536) (lf 3211529) (lf 792721505079378060)) (node (lf 8117414157133615939732) (lf 136903762043093) (lf 3342697) (lf 8117414157133615939732)) (node (lf 1400973) (lf 1859683) (lf 133053121708086) (lf 1400973)) (node (lf 35737953558569) (lf 7852679251) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 86321931657363) (lf 630797) (lf 3309861) (lf 86321931657363)) (node (lf 4362346513) (lf 9150562459341049888920) (lf 3219847) (lf 4362346513)) (node (lf 1071953480082866318) (lf 136904835915977) (lf 133053792796736) (lf 1071953480082866318)) (node (lf 136351858475160) (lf 136905641320661) (lf 136351858475160) (lf 136351858475160))))) (node (node (node (node (lf 1204359) (lf 3959840811) (lf 138555110105300) (lf 1204359)) (node (lf 5838675991) (lf 6510190609) (lf 3440943) (lf 5838675991)) (node (lf 53328528777233) (lf 14832787659) (lf 3383707) (lf 53328528777233)) (node (lf 62125695688745) (lf 16040960227) (lf 1884262) (lf 62125695688745))) (node (node (lf 84122371432583) (lf 35738221977629) (lf 8389566557) (lf 84122371432583)) (node (lf 84628054252200188107210760) (lf 7852433429) (lf 3473729) (lf 84628054252200188107210760)) (node (lf 1008894837687255184) (lf 68725987057693) (lf 102264782405656) (lf 1008894837687255184)) (node (lf 32439284424723) (lf 200118633341004) (lf 138553901154406) (lf 32439284424723))) (node (node (lf 3154239499) (lf 1441187618913386528) (lf 3162371) (lf 3154239499)) (node (lf 12550643867) (lf 999917878962176150) (lf 3514795) (lf 12550643867)) (node (lf 163831125205002) (lf 9298167940976408625308) (lf 136349911810076) (lf 163831125205002)) (node (lf 1396146124410372118) (lf 1958063) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 3422773267) (lf 126457260597382) (lf 3244315) (lf 3422773267)) (node (lf 157232310468622) (lf 136903762043081) (lf 3457393) (lf 157232310468622)) (node (lf 1941693) (lf 1612345298024710182) (lf 117660227125306) (lf 1941693)) (node (lf 66524816023605) (lf 134156727894226) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 1006706695) (lf 103916399648923) (lf 1693419988130136120) (lf 1006706695)) (node (lf 5838921751) (lf 7584096273) (lf 3309875) (lf 5838921751)) (node (lf 53330676293657) (lf 14967005339) (lf 100065222246416) (lf 53330676293657)) (node (lf 35737416572945) (lf 15906463915) (lf 2064508) (lf 35737416572945))) (node (node (lf 1812062219) (lf 139101174472891) (lf 8389369917) (lf 1812062219)) (node (lf 7969822190145161576596) (lf 14832836821) (lf 3178821) (lf 7969822190145161576596)) (node (lf 30239724199943) (lf 15101304989) (lf 123155503644696) (lf 30239724199943)) (node (lf 133602945163411) (lf 1974509) (lf 136355683172466) (lf 133602945163411))) (node (node (lf 79174434898054) (lf 106115490054304) (lf 3326211) (lf 79174434898054)) (node (lf 1286173) (lf 53332287348821) (lf 3260771) (lf 1286173)) (node (lf 1532075) (lf 1843297) (lf 1425454) (lf 1532075)) (node (lf 101167352135846) (lf 1657386792527921200) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403111059) (lf 15638012103) (lf 3440927) (lf 10403111059)) (node (lf 2214830105) (lf 123709622493337) (lf 3342709) (lf 2214830105)) (node (lf 26941189316623) (lf 1071984270166999206) (lf 133053390143546) (lf 26941189316623)) (node (lf 94300641405253634983526424) (lf 2007157) (lf 94300641405253634983526424) (lf 94300641405253634983526424)))) (node (node (node (lf 11208302727) (lf 103366643826842) (lf 136905574121656) (lf 11208302727)) (node (lf 118207768879239) (lf 16309199059) (lf 3473719) (lf 118207768879239)) (node (lf 123705863938201) (lf 122060556353690) (lf 123154966773776) (lf 123705863938201)) (node (lf 16174686383) (lf 15235375275) (lf 138552827412566) (lf 16174686383))) (node (node (lf 13624270987) (lf 12953559197) (lf 139104664395965) (lf 13624270987)) (node (lf 1946378259) (lf 16443416725) (lf 3359063) (lf 1946378259)) (node (lf 127005338427527) (lf 14832738461) (lf 100066027552796) (lf 127005338427527)) (node (lf 133053390676114) (lf 139104396091597) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 88520417992841) (lf 1679561) (lf 3514795) (lf 88520417992841)) (node (lf 85837127663781805736280076) (lf 66526426882073) (lf 3457383) (lf 85837127663781805736280076)) (node (lf 12550758539) (lf 123709958095008) (lf 1490998) (lf 12550758539)) (node (lf 100617260679318) (lf 132507124957360) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 14161240211) (lf 1679563) (lf 3178789) (lf 14161240211)) (node (lf 2214797329) (lf 136904298930329) (lf 3449251) (lf 2214797329)) (node (lf 1360113478899384334) (lf 66528037642343) (lf 123158187999296) (lf 1360113478899384334)) (node (lf 136902151184537) (lf 13724918087124272185396) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 11208417415) (lf 1548349) (lf 1024059) (lf 11208417415)) (node (lf 819738705199775878) (lf 16309182611) (lf 3350935) (lf 819738705199775878)) (node (lf 106113677861009) (lf 1810525) (lf 136349106503696) (lf 106113677861009)) (node (lf 16174817457) (lf 129757540335786) (lf 136354475212896) (lf 16174817457))) (node (node (lf 1171471) (lf 1581121) (lf 139104597278908) (lf 1171471)) (node (lf 3959644171) (lf 1540279456911376406) (lf 3318163) (lf 3959644171)) (node (lf 126456052375686) (lf 123709890863261) (lf 123155772080156) (lf 126456052375686)) (node (lf 1499191) (lf 1974511) (lf 1499191) (lf 1499191))) (node (node (lf 792721505079361672) (lf 1630279) (lf 3490065) (lf 792721505079361672)) (node (lf 8117414157133615939724) (lf 119311441764505) (lf 3244397) (lf 8117414157133615939724)) (node (lf 1941675) (lf 23757471843) (lf 136351656640566) (lf 1941675)) (node (lf 35737953558553) (lf 7718199347) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 116558702747794) (lf 14832738507) (lf 3326245) (lf 116558702747794)) (node (lf 6509830161) (lf 9150593986187708924056) (lf 3244411) (lf 6509830161)) (node (lf 1071953480082833550) (lf 136905372803273) (lf 136352327729216) (lf 1071953480082833550)) (node (lf 1531963) (lf 139104933028053) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1204363) (lf 3959840795) (lf 2039929) (lf 1204363)) (node (lf 47832447000599) (lf 7584096329) (lf 3457327) (lf 47832447000599)) (node (lf 53330676293661) (lf 14832787611) (lf 83572547584016) (lf 53330676293661)) (node (lf 35737416622097) (lf 16040960203) (lf 1966192) (lf 35737416622097))) (node (node (lf 110511187435657) (lf 68723839311901) (lf 8389566525) (lf 110511187435657)) (node (lf 101715631349909) (lf 14564368595) (lf 3506497) (lf 101715631349909)) (node (lf 1008911880453062800) (lf 15101305045) (lf 105563317338136) (lf 1008911880453062800)) (node (lf 11289920815357093109778) (lf 200119438647372) (lf 133057014022256) (lf 11289920815357093109778))) (node (node (lf 3154239495) (lf 1441187618644951072) (lf 3195139) (lf 3154239495)) (node (lf 12550627475) (lf 999917878962077846) (lf 3539297) (lf 12550627475)) (node (lf 12550791339) (lf 1843423) (lf 138548935098396) (lf 12550791339)) (node (lf 101717107957927) (lf 16040911023) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5570256915) (lf 598087) (lf 3391773) (lf 5570256915)) (node (lf 157232310435854) (lf 119311441666201) (lf 3482023) (lf 157232310435854)) (node (lf 1941645) (lf 131407277777063) (lf 123157785346106) (lf 1941645)) (node (lf 66524816023593) (lf 134156727894194) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 4764803079) (lf 103916399583387) (lf 1693419987324829752) (lf 4764803079)) (node (lf 100615582834835) (lf 1728595) (lf 3326259) (lf 100615582834835)) (node (lf 53330676293649) (lf 14966939803) (lf 102264245534736) (lf 53330676293649)) (node (lf 62126769446929) (lf 16040878283) (lf 123159664394326) (lf 62126769446929))) (node (node (lf 2885804043) (lf 12685107357) (lf 68727329235005) (lf 2885804043)) (node (lf 7969822186296669536392) (lf 16443449557) (lf 3293509) (lf 7969822186296669536392)) (node (lf 56628540203047) (lf 16980353237) (lf 133051108442136) (lf 56628540203047)) (node (lf 133603213598867) (lf 16980484301) (lf 138554706460786) (lf 133603213598867))) (node (node (lf 95667109314694) (lf 106115489988768) (lf 3350935) (lf 95667109314694)) (node (lf 33537051025421) (lf 53332287348809) (lf 3342691) (lf 33537051025421)) (node (lf 102816082649227) (lf 1585320401323098144) (lf 131953073193006) (lf 102816082649227)) (node (lf 101167352135830) (lf 132507124990184) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 12013723795) (lf 15638143177) (lf 3473695) (lf 12013723795)) (node (lf 2214830097) (lf 136903762026649) (lf 3252619) (lf 2214830097)) (node (lf 11142049619144025096206) (lf 1071984270166769830) (lf 136351925076026) (lf 11142049619144025096206)) (node (lf 106115288719513) (lf 68727597867123) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 10134610055) (lf 103366643761306) (lf 136905573990584) (lf 10134610055)) (node (lf 118209782161559) (lf 16309215443) (lf 3506487) (lf 118209782161559)) (node (lf 106113677893777) (lf 122060556288154) (lf 126453501706256) (lf 106113677893777)) (node (lf 106114751783057) (lf 130857723248842) (lf 126458870415456) (lf 106114751783057))) (node (node (lf 13624369291) (lf 16980123837) (lf 139104127525053) (lf 13624369291)) (node (lf 1946378251) (lf 1761367) (lf 3424599) (lf 1946378251)) (node (lf 127005875298439) (lf 16980353181) (lf 102265050841116) (lf 127005875298439)) (node (lf 3825639475) (lf 16980517101) (lf 3825639475) (lf 3825639475))) (node (node (lf 6493974569610265067656) (lf 1745097) (lf 3547567) (lf 6493974569610265067656)) (node (lf 121506840682651) (lf 66526963769369) (lf 3506535) (lf 121506840682651)) (node (lf 1450155) (lf 123709958062240) (lf 117659958689846) (lf 1450155)) (node (lf 1515577) (lf 132506990739632) (lf 1515577) (lf 1515577))) (node (node (lf 14161436819) (lf 1663115) (lf 3195173) (lf 14161436819)) (node (lf 4362346521) (lf 136903761928345) (lf 3539321) (lf 4362346521)) (node (lf 1360112928808026126) (lf 13282196226605859799080) (lf 126456722931776) (lf 1360112928808026126)) (node (lf 105565532897432) (lf 13724936101522781667380) (lf 105565532897432) (lf 105565532897432)))) (node (node (node (lf 13355901063) (lf 35738222026805) (lf 942139) (lf 13355901063)) (node (lf 963853893275631750) (lf 1089988771796639890) (lf 3375425) (lf 963853893275631750)) (node (lf 123705863905425) (lf 53332555767837) (lf 138548129792016) (lf 123705863905425)) (node (lf 16174686353) (lf 130857051963562) (lf 138553498501216) (lf 16174686353))) (node (node (lf 1140973579) (lf 35738222010417) (lf 139104060407996) (lf 1140973579)) (node (lf 10404224881745549475850) (lf 119311441748119) (lf 3375457) (lf 10404224881745549475850)) (node (lf 3825541159) (lf 139103322218653) (lf 126454307012636) (lf 3825541159)) (node (lf 1396146674501828646) (lf 16175194343) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 1812111379) (lf 118210990497927) (lf 3424537) (lf 1812111379)) (node (lf 8117414155484147122316) (lf 123709622509769) (lf 3309933) (lf 8117414155484147122316)) (node (lf 1548465) (lf 16309346531) (lf 138550679928886) (lf 1548465)) (node (lf 66524816023607) (lf 134706483716307) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1237015) (lf 15906480331) (lf 3162411) (lf 1237015)) (node (lf 6510092321) (lf 14967087315) (lf 3277179) (lf 6510092321)) (node (lf 1071952929991475342) (lf 131957033582792) (lf 138551351017536) (lf 1071952929991475342)) (node (lf 4094124083) (lf 138555110105330) (lf 4094124083) (lf 4094124083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152a2d9c2970585 0x14420c7c18b031e 0x63e0c7850b0312 0x1342285c04302e5) (w 0x141423444d18a0a 0x38c2dac49f0a97 0x121627a84848b6f 0x16e62cb83750b39)) (q (w 0x12a22ddc505093d 0x115425344a988ae 0x8522dec471048e 0x13d427945bf8166) (w 0x102c2e1c4a30b83 0x13d427145c5848e 0xd7c1b544e389e6 0x1726173825a8b8f))) (q (q (w 0x13022e5c5050905 0x1022279c4f309ea 0x152c25f45cd86ea 0x13c22e8c0e70b9f) (w 0x141425f45d38a0a 0x12bc25e847a8bab 0x120a2ebc2530252 0x174c24845bb8b76)) (q (w 0x11ce22b84728ba7 0xe9c23c84ef09b9 0x1176262845c874f 0x85a23cc12f02e1) (w 0x5cc05984dd8286 0x1164234848301ca 0x24c09881d288b3 0x120e0c4824688d3)))) (q (q (q (w 0x139e24384e708dd 0x222ecc095058d 0x77c0df45db835e 0x5ec01a839a837f) (w 0x177e27380e48bbb 0x10ea2dfc21d0b7d 0xf3a2f0c15902ba 0xd1c1aa45e38752)) (q (w 0xcac2f3c1210bcb 0x17ae1fc83e88bd3 0x17b612285b501cd 0x129c261c4c50985) (w 0x114622884928bdf 0x17c6126815f04a1 0xce619d833904b5 0x8dc21f8161049d))) (q (q (w 0x172616e85c88be7 0x121a2fac32b0bc9 0x12940ba848788a6 0x17e628284908bef) (w 0x127a2fdc5c30819 0x17fe0e185fd8bf2 0x70c300c455092d 0xcac1aa460388e2)) (q (w 0x12de27a84b68c0b 0x182615e860788da 0x11b225ac5050969 0x18040e2450588a2) (w 0x115c245460b88e2 0x122e0c8824e88af 0x1402306c33304b5 0x115423845018a06))))) (q (q (q (q (w 0x15d40ef859c88ab 0x13ec23b44718ab2 0x11f223bc1290936 0x105a227c129089e) (w 0xd24221447d87f2 0x183e06482168937 0x8a412581570425 0x184e11682148c23)) (q (w 0x2230ac5ef0489 0xa641624617829e 0x186e0a8839a8c33 0xe621d3c3a70251) (w 0xfe4209461d86be 0x121624284928c3f 0x124e11b819d049d 0x18860f781210be1))) (q (q (w 0x14fa311c13302fd 0x39a312c5690442 0x11dc0f645bd8b7a 0x5d427380e683db) (w 0x23c0d481ce88ef 0x18a622984e48c4f 0x18ae0ac81650735 0x91a316c37307a9)) (q (w 0x51c0bd462f830e 0x121624281768c63 0x11d4222c4f90889 0x102a319c1290002) (w 0x16ec122463586e6 0x174c207463782e6 0x77c29846398386 0x87426e463b83ba)))) (q (q (q (w 0x18f60f0840c89bb 0x125231fc12f06c9 0x77c123449588a6 0x190e14685868c83) (w 0xe62322c375081d 0x114c25246478752 0xea421c445389ca 0xcbe197860c89cb)) (q (w 0xabc200460d8626 0x90c2fe81c08c93 0x193618382168c97 0x5ea327c0c70629) (w 0x1352328c15902be 0xaac14f4495892a 0x194e159843e89ab 0x10f232ac32b06a5))) (q (q (w 0x61c28c4657845a 0x5ac0c485198a9e 0x14660c785188a9f 0xc6a32cc1e10af9) (w 0x13d4269465b852e 0x1976194825a89a7 0x197e00e80210591 0xf3a330c2ad04b5)) (q (w 0xb7c12d43818702 0xbc412d466385b2 0xc9e193865c8ccb 0x104a32ec2d50819) (w 0x121c0b9466786fe 0x19ae09d81d48cd3 0x12b2336c4510381 0x11161298001088a)))))) (q (q (q (q (q (w 0x18ca256c3e90b11 0x10120d1c1a3034a 0x7ec12641a5886a 0x19be0d581d48c67) (w 0x85a338c1ab0435 0xabc21c46738452 0x185630a834e8ceb 0x176233bc2970589)) (q (w 0xb4c1a745d98b92 0x19ee195843c8cf3 0x19f6164826b0589 0x15262a480430a19) (w 0xaea30ec3c30c39 0xc5233fc0e30c0e 0x38a340c31b04fa 0x6ac1f54683810a))) (q (q (w 0x70428280e68d0b 0x1a2611382428d0f 0x90a1f1c3e30801 0xde41ea45fb8bf6) (w 0x96a346c4410d17 0x1992176c2f305da 0x2e407142eb85d6 0x21416986088ccb)) (q (w 0x3bc29046098d06 0xebc1cb468f8a0e 0x1a4e13b839e8d23 0x18060e086010971) (w 0x38c34ac5050381 0x131c23986828d2f 0xaec30380e68d33 0x19c60aa86708c0f)))) (q (q (q (w 0x94a34dc62b0425 0x841b644b18962 0xd3c2ea84908d3b 0x131425c44918382) (w 0x175608f83568973 0x1a7e26384a90d11 0xb1224cc4ab0931 0x712350c2c3003e)) (q (w 0x99416146a38932 0x7409d46a58d42 0x38a353c1cd039e 0x12dc15d46a9811a) (w 0xf0c22144c18982 0x1ab61fc84388d57 0x1abe13a83290625 0xc4a129c4af04a5))) (q (q (w 0x10141f244af84ea 0x197e32f81d28d63 0x105a359c3bd0885 0xab418946b585de) (w 0x1ae6064831a8d6f 0xe0235dc08d0381 0x1a7c1a74381877a 0x103c2e182428d3f)) (q (w 0x1afe19c84388d7b 0x96a360c34706a5 0xde41e746c384ea 0x73c00e81cc8d8b) (w 0x1b260f884168d8f 0x196a034c06900f9 0x8f428c465b8696 0x69615981a48a33))))) (q (q (q (q (w 0x2225c44b0001 0x111c000444d889a 0x62248000888f 0x4a2224c4750251) (w 0x13f4210412988f6 0x108627f842088eb 0x117a233c50308cd 0x1314230445f89ea)) (q (w 0x118e255846288c3 0x11fa23dc4f90991 0x13ec223447f89f2 0x12ae27784ca888f) (w 0x1332000c4ef0001 0x12f422544c589c2 0x94e25e82528897 0x1132247c49d091d))) (q (q (w 0xaac1f1444d893a 0x127607c860887c7 0xe5a25ec3470885 0x5409d44c984ea) (w 0x132e00c81d4802b 0x19aa266c2210485 0x1232270c00500e2 0x1704207448d8896)) (q (w 0xaac1f544ef88da 0xefc22144f587ce 0x22c044844c89f3 0x8d412744fb81ce) (w 0x133e22684ce89fb 0x13fe19e811906a9 0x91c281c5c3081d 0xf3c0c083730b87)))) (q (q (q (w 0x8b421f460987a6 0x19fe042867e8d97 0xe7a366c3ad07a5 0x6400446cf82ba) (w 0x21407a86068da3 0x94c26f460785aa 0xe8c2eb43a5874a 0x674114824e8747)) (q (w 0x1b4e05980e289bf 0x138236ac3fd0871 0x100421c44e180ee 0x1b6608386148daf) (w 0xd061a0834304b5 0x19d236dc0670899 0x9b41e74675855a 0x171e1e185c68dbb))) (q (q (w 0x102420781bb07ed 0xaf403182908377 0xeac26440638572 0xae61de85e28523) (w 0x132612185ef069d 0xc5a2f1c34b0885 0x17322f7c0c904ee 0x9b41b643db87b6)) (q (w 0x8b410b46df86e2 0x1306260834e8dc3 0x1b62371c3a9087d 0x1b7416146d98442) (w 0xae613782b88dbb 0x1b761de83a90dba 0x1b9618b8075053d 0x96419482750d5e))))))) (q (q (q (q (q (q (w 0x53410b4259868e 0x1b5a374c2290dcf 0x6ac0e646d7875e 0xcd4198825a8dd7) (w 0xe5e36783968663 0x4e2367c1f10495 0x4e61b6836b0042 0x96a376c1b503a9)) (q (w 0xb6c12d46ef86fa 0xbbc12d42db85ca 0x7d412842ef85ee 0x1bce20184168de3) (w 0x1062372c6e50625 0x88c12146f583ea 0x1be611c843e8def 0x10fa348c2750d21))) (q (q (w 0x6ca37dc3b10462 0x1bf6109821700e6 0x75237fc3c306c1 0x8ec21f47018352) (w 0xcbc35647038762 0x1c1e0b2843c8e0b 0x9fe140827f0625 0xb6a140c3330d59)) (q (w 0xa0414b834b04fe 0xedc21d427f85b6 0x1c26114824a8503 0x96a385c3b10875) (w 0x13ea36ac32f0daa 0x96a27dc0e5016e 0x13cc1a746d78dae 0x1c3604680e689e7)))) (q (q (q (w 0x932387c1170499 0x13ac1fa471183e2 0xa5c1f243f584a6 0x1c560cd824e8e27) (w 0xb12338c0c90ce1 0xf9238bc29b0132 0x6bc10d471987f6 0x1c761d483d28e37)) (q (w 0x91a275c25309d5 0x170424f840f0796 0xfbe1f785fa8797 0x100a36bc3390dad) (w 0x1c8620a871f855e 0x1c600e80710011 0x1a7a391c14302e5 0xc9430a469f864a))) (q (q (w 0x7a42ae4725844e 0x1ca61af839e8e4f 0x13222a8c41d0aa1 0x1122395c2d703d2) (w 0x78c121472d8306 0x60c09441e3843e 0x87e06282168307 0xa9e15782a707c9)) (q (w 0x13ac0dd472f86be 0x13ae0cd84fc8377 0x170a398c1af0429 0x84a2e1c18906ea) (w 0x5d2399c21700e6 0x1c416347358256 0x4ac31c40718586 0xdae1b5837106e6))))) (q (q (q (q (w 0x91a39bc19507a5 0x1bc00445ff8bfe 0x1cee0d883ea8e73 0xb24162826b04c9) (w 0x1cf614b83ea84cb 0x74a39dc2970e75 0x7742ff473f8266 0x88408182448bff)) (q (w 0x1d0e09d86ec8e83 0x5c2224c47f0891 0xe3c35b447f8b76 0x1ade21a84028b77) (w 0x6e00c801b06e1 0x1ae414f82a9062d 0x1d1609785968553 0xf3a1ddc3bb087d))) (q (q (w 0x82c1ce474786fa 0x1d2621c843b060a 0xc5a21bc4370c99 0x110a326c39f0882) (w 0x19323a5c3870616 0x10de21b843d041a 0x82c22182ff0879 0x1d243a584370712)) (q (w 0xf9c1f280770362 0x10c289420b87f2 0xe26137837e85ff 0xaea21bc7450ab1) (w 0x2e429d464d811a 0x10742cf47458ac6 0xd3a3a5c5670e93 0xeb41cc474d864a)))) (q (q (q (w 0x234343474f877a 0x1d4e0b282168ea3 0x5ec0bc80310da1 0x1002368c2170e66) (w 0x752399c43b0566 0x1cda3aac1310126 0x13d420247578782 0xf040bc44f587ce)) (q (w 0x13ce279840c8783 0x1d6610d81590429 0xdc23adc6df04c5 0xd7c1b6475d86be) (w 0xec439986fa8ebf 0x8c437e47338462 0x100632984008ec3 0x5fa329c7070871))) (q (q (w 0xec41cc47078292 0x1d961e281490ec7 0x1d9e0a38651042d 0x9921ffc40107fd) (w 0xf0c1b744018536 0x104620883d686df 0x144a3b4c3f90875 0x1db62c1876b8c86)) (q (w 0x1dbe16286a10139 0x1dc600b801d02f9 0x74c0e687390882 0x1dd60a4874e8ee7) (w 0xe2620a8389082d 0xabc12b837f0831 0xf321c4c3890806 0x8cc10f477786ea)))))) (q (q (q (q (q (w 0x1dee116824a8ef3 0xf421ebc37d07ad 0x32a1e8c379077e 0xdf4197477d806e) (w 0x9bc13585c68eff 0xec42f0861c8f03 0x7c4384478387f2 0x1e1e0f881cc8f0b)) (q (w 0x1e262b782d50a49 0x14b23c5c1f10831 0x16723c6c2d105aa 0x1e3e3c6853105a6) (w 0x1e462c782d70a55 0x16022c9c78f0b26 0x188a3c7c52905a6 0x9b43524623878e))) (q (q (w 0x8dc12547938586 0xcc0bc47958322 0x73403781b48067 0xf14221479783a6) (w 0x17760a985dc8f33 0xd5a019c03302f9 0x9b420c42ed85da 0xc7418a42c38586)) (q (w 0x1e6e19685e486af 0x1ada19ec33d05d9 0xd2c2d946b78566 0xa461de82908b67) (w 0x1b1230dc3c50c35 0x1e343c846c5877e 0x17761e285dc8f1b 0x1c92161c2e50585)))) (q (q (q (w 0xd1c3574725820e 0x1cae086872a8d5f 0x1e4600180050195 0x171c1af869d04c5) (w 0x1a760fd824a84c7 0xe0a364c2eb0d91 0x175a1b6c36d0dbe 0xdd42d6407980f2)) (q (w 0x1d6c1b843838b42 0x175e036809c86e3 0xf4a36fc19d0f09 0xffc140475b877a) (w 0xa2c1d14281876e 0x1e160c887088517 0x102a155c2ab0805 0xf14368440b86ea))) (q (q (w 0xa5c350479d82a2 0x1e8606283168f3f 0x85a3d1c2770d71 0x1bfc1ce47a5845e) (w 0x6ac10946ff8736 0x1bac00e81ce8f4f 0xffc21d46eb8356 0xb2413586608f53)) (q (w 0xab420b4661858a 0x24c05747ab87fa 0x1ebe17a809e8f5b 0xd5a201c1ab0805) (w 0x1c843c54357851e 0x105438f84188e43 0xb5404386388f17 0x17dc120463983c2))))) (q (q (q (q (w 0x161409785548bef 0x8dc0ce824a8f63 0x1ed61fc84148f67 0x10ea323c3bd0c8d) (w 0x20c29547b7845a 0x104421d452b811a 0xea411b819d0f66 0x41408085068823)) (q (w 0x149404285648203 0x148c04285568f73 0x3e428a452b8a56 0x4bc2d1455781ea) (w 0x198418a45a38aba 0x1a061a582970d02 0x9b6136826f0b65 0x1d8a2d9c08d0385))) (q (q (w 0x5343d34763829a 0x125624a83628f77 0x166a3dec1890489 0x16f23dfc59f0836) (w 0x13b23e0c1870086 0x63c2bc448f891e 0x65c127418f8a9e 0x84c0e3817889db)) (q (w 0x153e0d583e8838f 0x5c40ba802f0289 0x4dc04981d28af3 0x1f0e0978362826f) (w 0x193a307c1550c1d 0x54c0bd464f853a 0x1f1e1bc84148f8b 0x1cda17ac2f5082d)))) (q (q (q (w 0x9d41cd4737875a 0x13fc17643ab8756 0x64408984fc89ff 0x1f26196835489fb) (w 0x1afa31ac3ed0c69 0x6409e46bf875e 0x4f62a580e48033 0x1f2e2a5820701c5)) (q (w 0x38c23681ff0cd9 0x159420f859083ff 0x1f361a383148cdb 0x10f203dc07b01b5) (w 0xec43b440db87f2 0xd9413483768f9f 0xea43ad426986c6 0xdde1af820a86cb))) (q (q (w 0x1d6e02380450895 0x1c0a03bc0770361 0x5841cd47d1866e 0xee437747d382ae) (w 0x74a1dcc3d307aa 0x127c03f85cb0e6a 0x1ce2377c2450bda 0x1cfc0e680330ee2)) (q (w 0xcc3b947358266 0xa4614886d48067 0xd023b8c08f0011 0x11f43da80db04de) (w 0x1dce0ac82808683 0xd923eac15f06c9 0xe8435647d78302 0xdcc30a83cd063a)))))))) (q (q (q (q (q (q (q (w 0xe8623e87b50596 0x7cc1bd82f70831 0x19ec32483528fb3 0x47e08f83548c93) (w 0x1b961fe83870dc9 0x16423edc3f90ca5 0x6fc2ad45918836 0x77c29a41bf8af6)) (q (w 0x1f7e168858a8fbb 0x17ea246c48d034d 0x10bc20645fb884a 0x13ba3f0c4f10486) (w 0xf540ef870d06e6 0xf432185730aaa 0x3ac31887df0b16 0x18c60c3864089df))) (q (q (w 0x137612284dd02e5 0x190624f854b0e19 0xbfc32086310ae5 0x13bc2a6858b0aaa) (w 0x1b6c32644ef81d6 0x12c401f80410d52 0xd3c15183210512 0x12d42e084c3081a)) (q (w 0x128c25386410a96 0x15cc0ef8247093e 0x162c2c681810aaa 0xfe07584ef0fbe) (w 0x74c0a1812b02dd 0x874059807f042e 0x11cc12280e501ce 0x1022020c4a908ae)))) (q (q (q (w 0x5be1ea8373084a 0xcc09886170f49 0x190a1eac0c50c4e 0x131c27b834f02de) (w 0xf542a681870082 0x5ec098861682df 0xf417f854d02fa 0x162c2b9862702de)) (q (w 0xce098803282df 0x1e92098c16f0b19 0x106c2c4416f82ae 0x4c4062816e87ab) (w 0x115e20d857a8263 0x49c01f87df0261 0x10bc1a7403f81d6 0x12fc217c40d0486))) (q (q (w 0x11b42a585c1093e 0x127c278842e89df 0x10be24b85f90986 0x16ca01fc03f0a25) (w 0x8bc10a457b8a0a 0x1e940ad80de8c2f 0x56e09380c5045e 0x56a318c7df069d)) (q (w 0x90a01fc03f014e 0x127c354834f01a2 0x125c2fc84550986 0x1c6c20d855a814f) (w 0x3460ef8009018e 0x6841f785db037d 0x56e10b821b043a 0x10bc0ad80b301c9))))) (q (q (q (q (w 0x12409580d109de 0x5ec0bc803d0096 0x16341688193028e 0x3ac01f858b01a3) (w 0x423280be82b7 0x4b40228065017f 0x16cc0e080e701c6 0x13bc217869f025b)) (q (w 0xb442aa81df011a 0x162c0fe858d037f 0x3ac2b9815b0a9a 0xfbe064821a82b7) (w 0x124232c19302f5 0x11a43138009029e 0x156e03f86d288d3 0x5da2a1c41b0a85))) (q (q (w 0x139e073817789ce 0x86c095807f0286 0x169a10dc1cd039e 0x176e3ac81ab0d9a) (w 0x11c044844b0305 0x2cc07280e3008a 0x131c239841b0bb6 0xd3c0c0818903ca)) (q (w 0x14ec19287250d3e 0x60e16884690a9a 0x594234c15d042d 0x9dc31545db87a6) (w 0x1632320c155042e 0x106c2d641838306 0x4440c1858a8b5b 0x324004418381d6)))) (q (q (q (w 0x115e0d584568c87 0x115c0e7855b0eb1 0xb441a784c708e6 0x15f42bf8539064a) (w 0x3ac0ad81838306 0x14ea0adc03f0222 0x15cc16881d70d3e 0xac22244578b1a)) (q (w 0x354045808904f6 0x1d6405980e301ca 0x119c0fc85ad0356 0x128416782cd0a96) (w 0xc94113869f093e 0x15f42d885450d12 0x4440ad81d708ae 0xae2c180eb007e))) (q (q (w 0x189c0e780930c85 0x534187869a807f 0x12860a8854c82b7 0x4ac0b6817d0a99) (w 0x12320b6c181007a 0xbfc250406580ca 0xf2413c83a482fb 0x8bc37343a58862)) (q (w 0x10c610e86e68793 0x1aa21e4c0c50791 0x17b2246c08d0d2a 0xecc1cd44a18086) (w 0xe7a2adc2ef0767 0x8442ad841707c2 0xac03981b3061e 0x15f6113853a8ab7)))))) (q (q (q (q (q (w 0x15320adc55b02b5 0x84c2a081470312 0xfec0c0821d0772 0xfa434482470486) (w 0x12342a581a1093e 0x2cc18685550d52 0x127c34485428773 0xee42aa86a90a96)) (q (w 0xf442d243b98166 0x15340c4812f0b56 0x874109814702ba 0x16cc12382430302) (w 0x152c0d08451093e 0x157c354848d08da 0x3ac0ad81d70772 0x56e1e480b30056))) (q (q (w 0x1854263816d0d45 0xe921dcc2cb069e 0x9ec16782cd07ea 0x12fc06a8245069e) (w 0x152c2338501093e 0x35611386a908d6 0xb3420b83ed0749 0x9141a782cb059e)) (q (w 0x152c280849f097e 0x5941cc427b88d6 0xf840a68217074b 0x1c341dc8759082e) (w 0x68429d822704f6 0x9ee1ea808d0eb2 0x9ec1dcc3250a75 0xac1e4815b01d6)))) (q (q (q (w 0x10c412143d18aaa 0x2340e085f9093e 0x1d642aa83f58342 0x56c07583d103ae) (w 0xf84177841682b7 0x594315839904ea 0xbba1e8c759042e 0x56c2c643e184ea)) (q (w 0x10c60d5875882b7 0xad400480250f59 0x7cc31384170806 0x85c1f0862a8a03) (w 0x49c320814d0a02 0x7cc01f43e18eb2 0x2409b8360807f 0x844064830f073e))) (q (q (w 0x7cc313803f0356 0x4de0a683b2807f 0xf240ad803f07c1 0x5341e8402b8056) (w 0xae0158572807f 0x12820adc6430861 0xac2c1439f830e 0x85c124817a8057)) (q (w 0xece168834e8493 0xf2629d83250b19 0xde42c243d18c62 0xd3c16586f50ed6) (w 0x12fc0e2812f0772 0x1c34236854b08a2 0x68417f8555011a 0xee43c2854c8773))))) (q (q (q (q (w 0x18421dcc58d03ea 0x44c07583b903ea 0x9242a643b9823a 0xf417f817d0166) (w 0x1554075870d0d52 0x3ac1e884c708e6 0x44e08e81130772 0x5f638481570ce5)) (q (w 0x1634124c1ab07a9 0x7bc308802b0226 0xae2c1802b0226 0x1b9a1dcc14d0425) (w 0x49c06cc0d901ae 0x5b438643e18056 0xb440ef849082db 0x15fc2af85b1011a))) (q (q (w 0x1624181803e8923 0xfe2c6802b0836 0x7f40df80d10a99 0xfc248858b0ae6) (w 0xac18e80eb07c2 0xc0c3ac403f8342 0xfe015803f01a3 0xc0c2aa83f50ae5)) (q (w 0xfc0eb802b01d6 0x100a01fc02b01a2 0x36401541bf8566 0xab409b834481b3) (w 0xfc0df81f3082e 0x4de01580d90602 0x49c01f80eb0305 0x16c20c1c13701b2)))) (q (q (q (w 0x60c22b81bf8b5a 0x36401f81ab01d6 0xfe01580d1026e 0x44c0f7830302f9) (w 0xae2c1802b007e 0x1054156826f05f1 0x1c9c291403f882e 0x196429340d18c76)) (q (w 0x106c29740d98c76 0x114c1e641138a66 0x60e1d48608826f 0xd160f381e50251) (w 0x75c31743e18906 0x1060c384a90082 0x12a4239816d048d 0xec4015416d8882))) (q (q (w 0x8c43b443f58882 0x10fc181821488a7 0x1b9a250c2310923 0x6cc06385018462) (w 0xac1fa84a108a6 0x8c423441b38882 0xc661c6831887eb 0x10f410a843f07c6)) (q (w 0xe3619b8233018a 0xfb425643e38ef2 0x1934206828f07ba 0x5b40d084bb09ee) (w 0xb4405381c30382 0x162c29d808d03be 0xf8c07580a78aaa 0xac0d985830ae6))))))) (q (q (q (q (q (q (w 0x135418c416d8882 0x31421e80db087e 0x6ce3bc83370466 0x2bc049814b0e71) (w 0x7cc177825b004e 0xccc159821700fa 0x10fc21d84910606 0xadc0f986270366)) (q (w 0x6cc09383b10462 0xadc0b681f30c4e 0x1ea2013c4410056 0xc6610a81ab07ea) (w 0xc0c37d43dd8462 0x8c418cc31907eb 0xac0b6802708a7 0xd2c2c040278882))) (q (q (w 0x1a2013c0270057 0xd2c2c7416d856a 0x91c22c849e88d3 0xea422083d288b3) (w 0xc8c18f84b08923 0x11bc10086688647 0xd6c1b987c28943 0xe7c10081728963)) (q (w 0x11bc2438513030e 0x155417f808d0e1a 0x160407585630a47 0x16322a0c0270a9a) (w 0x156e2b18543883a 0x75c20a84b10b09 0x90c1fc83770416 0x107c269849f0b12)))) (q (q (q (w 0x884332846d0a96 0x158c2aa808d0a76 0x1534075855b0417 0x9c2c085410222) (w 0xb440ef84c88963 0x160405385828b1f 0x3ac25885410222 0x9c2b144b18ae6)) (q (w 0x89409f81ec8a83 0x129c122824702ea 0x1104366413f8912 0x87406d858883db) (w 0x122617f86ef083e 0x12240c084910a31 0x7cc0758127066e 0x12c42a085430a9a))) (q (q (w 0x161c1da8704824f 0x11f41d082f705de 0x1294314841f0b12 0x7cc29d8221048a) (w 0xea417b87048743 0x161c20f858908fa 0x4441d0c3a10312 0x15340758543024e)) (q (w 0x49e2a084b103e6 0x160a1dac23b0dc5 0x82409e4127824e 0x4f61228637093e) (w 0x12cc191826700c5 0x17441a74063889a 0x113c0e9832300fe 0x8940eb81e70256))))) (q (q (q (q (w 0x5d6122824702ea 0xbfc250820301c9 0x113617f80eb027a 0x146420e83650a3d) (w 0x158c2268181030e 0x14ea226c0270a9a 0x107c03144898442 0x1b64332831f0112)) (q (w 0x1142c5853b05a2 0x152c25a813d008e 0x18e2448245093e 0x6240c083650b0d) (w 0x18c09ec41d0b1a 0x3ac2b1844d0222 0x49c01385810a9a 0x9e1a585730b06))) (q (q (w 0x10c0c380ff0ddd 0x121c3918216824f 0x1c341cf846f043a 0xbfc07f8555011a) (w 0x86a226c513030e 0x189c0d9858d0492 0x153406280ff03e6 0x103c0b7862c8437)) (q (w 0x4c414681d70b0e 0x86c2c583e305a2 0x314226804109ee 0x11042c082ff0a26) (w 0xd3a098c0ff0a9a 0xa241918253059a 0x76c2278129050a 0xe7c3e084bf044a)))) (q (q (q (w 0x1554386808d0a96 0x160417f85130a76 0x5be098854d01fe 0x116c14481410045) (w 0x2dc045844700a6 0x39c22c80b5019e 0x117422a821d01ca 0x5d2011c13f024e)) (q (w 0x11bc2a58487093e 0xb44144832309f6 0x7cc01140538c62 0x16040de80a1080e) (w 0x8e07f854d030e 0x131c01180530b15 0x144c29d81870082 0x4c40b7858105fe))) (q (q (w 0x16ca011c0ff0a9a 0x67c1b240418bfa 0x24012805680a7 0x85c398814b02ae) (w 0x91a045c22f0076 0x17ea05ac0ff0082 0x98c38f40b7885a 0x11043e3841905ee)) (q (w 0x22c2c440cf86f2 0x1634062803d0836 0x161409782688117 0x11ec06784db06ba) (w 0x7640ed872d089e 0x6242c3840703ae 0x16cc0978584819f 0x6242c380cf0d1a)))))) (q (q (q (q (q (w 0x121c24f84dd0302 0x152c20d845109a6 0x22c386846d08de 0x3142c080ff0b1a) (w 0xcdc03d81b28117 0x1ee062808b0466 0x76406a80b304f5 0x101c07f844103ae)) (q (w 0x1d62045c41b064a 0x6842a586a90166 0x22c121864b093e 0x23407f858d044e) (w 0x1402045c53b0aaa 0x8c03d808b07ea 0x15342c08555004e 0x13bc217812c80f7))) (q (q (w 0x77c06683e30b1a 0x1ec2c580a705a2 0x15342c08555011a 0x85a03dc1fd01fe) (w 0x372045c2310296 0xac4034403b8076 0x24c36380b10156 0x6ac30b4025804a)) (q (w 0x1a62c680c507aa 0xf8c10a81a90365 0x1a606280690466 0x7cc2c5845308ad) (w 0x31c0044025804a 0x110432040a78192 0x943138009014e 0x8c03d858100d2)))) (q (q (q (w 0x1632055c02701fe 0x162c16883dd0d3e 0x29c05581d703e6 0x1604034853b004a) (w 0x3fc013802300f6 0x962c885948047 0x15aa034c21d02d1 0x156a03dc5ab083a)) (q (w 0x107c2c440ab8046 0x30418681b10bd6 0x8ec01d40cd8ac6 0x158c19b8523019a) (w 0x3fc2a680270156 0x106201dc0230b02 0x158a066c25b06fa 0x72c05840cf883a))) (q (q (w 0x96c3ec82730d4e 0xbbc20c841707fa 0xd0c1dd40b183e6 0xd043cb40d58476) (w 0x7cc11d80d50162 0xec01180270156 0xee20e850e804f 0x15342ad80ff0415)) (q (w 0x2ae01380230b02 0x158a058c41b0ad9 0x2ac0f9855b0742 0x8c07f854d004e) (w 0x2ae2e38584804f 0x153403187d10a85 0x9c2b1813d01fe 0x8e2a680230b02))))) (q (q (q (q (w 0x1da2013c2310f75 0x8a031c3b10476 0x712011c5830696 0x100c20b40d5890a) (w 0x41c087850881bb 0x41e083869e824f 0x162a096c7dd0a89 0x1c72098c55503be)) (q (w 0x1dc1f3413d82be 0x8c2b9407787ca 0x4fe180843e8047 0x15820a0c0f30a71) (w 0x8dc140414b883a 0x5be05c80e482d3 0x5d607980fd0a11 0x6c62c3818b0a25))) (q (q (w 0x16ba0d9c0f30cc9 0x15c2105c41f083a 0x7b2058c20b0162 0x1720f6c023033a) (w 0x16c01a804f0026 0x47412781630c56 0x1db2009c0230882 0x1daa009c01303da)) (q (w 0x8c009804f8336 0x1db2009c58303da 0x3bc29e40238336 0x73c363877080b7) (w 0x143c05c850883db 0x86e11487148417 0x149a112c03f0879 0x1c52119c0ff01f2)))) (q (q (q (w 0x66c2834249822e 0x1482131c0fd01f2 0x1c72134c0f901e6 0x2aa139c441033a) (w 0xc7c0dd837306ea 0x170425f85890cf2 0xa1c141841f04ba 0x6cc24e846d0a96)) (q (w 0x158c29d858b0e8a 0x66c12540ab810a 0x92c0cd81248367 0x5ac0098237049a) (w 0x2ac2c3427b869a 0x5ac00985290157 0xc641398423069a 0xd340b580130b26))) (q (q (w 0x160413d81f1046e 0x14a416b858a84e7 0x9a41a5827284f7 0x1f441a6816b0026) (w 0xac606b843e84e7 0x1422139c2730ae5 0x40608085210216 0x42e1a6834b0b25)) (q (w 0xc3629487450d05 0xac18cc4c708e6 0x3ac131824e8647 0xc961e4834e84c7) (w 0xd06292841f0a5d 0x4c09280c502f9 0x156c0d9834d02d6 0x11042ed4343849a))))))))) (q (q (q (q (q (q (q (q (w 0xac1e880c5033a 0xf221bcc1f10ed6 0x42c1a783790492 0x156c1a6816b0026) (w 0xaa085c34303e2 0x2cc0718529010a 0xd340b580130dd2 0x156c08584c708e6)) (q (w 0xd340b5801304c6 0x9263c783248217 0xd340b580130696 0xd340b580130646) (w 0x42c114810b046a 0x98c11a826884c7 0x42c1a6816b0026 0x98e13d834e8217))) (q (q (w 0xc8e07e80f90a0d 0x15fa1a1c14b0afd 0x42c2b94379883a 0x8e4387410b84e6) (w 0x7c40d5861084e7 0xe861c8868486fb 0xf76270806d0e36 0xfe401f823701b5)) (q (w 0xfd620f856287c7 0x156c1f183fd8b12 0x7c415b80a1069a 0x8f408586aa856f) (w 0x3e438180aa87c7 0x2ac19b842305a6 0xadc16980f90d66 0x156c11e810b0846)))) (q (q (q (w 0xade11487ba8157 0xf542c6442d8156 0xe82216c42d07ab 0x854059867f051e) (w 0x3e40d584430f4e 0x5a21d0c22d05a6 0x66c36744118822 0x42c1d0822d0e66)) (q (w 0xe84208876b047a 0x2ac216823d0216 0x8f408586b28157 0xa416182628743) (w 0x38c2a58059097e 0xe4018826500fe 0x49406587910336 0xc4c059831d01ae))) (q (q (w 0x197a014c34d0636 0xa413b80090136 0x6b42c082970be2 0x992014c6ab0d4e) (w 0xc60e982c90042 0xc7407185cf04c5 0xe618d83130166 0x1ac202cc74501c5)) (q (w 0xacc18940cb854e 0x13d41f4838f080a 0xb0e1c7831284c7 0x97c17e8331054e) (w 0xb2416282650f22 0x1aac13181c90d02 0xa2131c2970886 0x42c05080f90156))))) (q (q (q (q (w 0x98a014c16b047a 0xa42c081f1069a 0x2ac050823d0216 0x98e08b84ea8053) (w 0x1c82014c2b70051 0x106c2c6441183e2 0x1bb40108742885b 0xa41ea442f89c2)) (q (w 0x95c13786f28053 0x111e0f8872106fe 0xe418a80370e71 0x1fc3ed82970d4e) (w 0x12fc1a7831d0136 0x1dac13980590a96 0x8f4085816b0b02 0xe3c01c403780fe))) (q (q (w 0x10fa02cc2970e7a 0x1602139c237070a 0x1fc07c80a100b2 0x28401b81f10392) (w 0x110c1d080ab01f2 0xf8c014823d0216 0x16611b870a806f 0xb14164826b05f9)) (q (w 0x1e44197870285fb 0xb14164868104d6 0x8f4085829704ca 0xf8c2c08029006e) (w 0x7c413d40378156 0xb2c23e827a84d7 0xa4050803704d6 0x2640da86a6806f)))) (q (q (q (w 0x13840da426b82d6 0x42c13581cf0062 0x162018c16b047a 0x42e11b83b107fe) (w 0xc62c0803103e2 0x4ec35380050369 0x2ac01841b58f2e 0xc61f180370052)) (q (w 0x13c3674037856e 0xc41d08733045a 0x14ca014c0370052 0x4ea018c525083a) (w 0xa429440218042 0x1dac08e85f08053 0xa61d0802903de 0x1bfa01bc5df02e5))) (q (q (w 0x16ec153404f8612 0x2ae14b879f05fa 0x63a0b9c34b0f3d 0xf0c394418f82d6) (w 0xce2208032847b 0x13fa135c3c70e69 0x3ec1cf41118222 0xc261848216854f)) (q (w 0x2ae14b80ab04c9 0xfcc1f881eb0515 0x7ae204840f079a 0x1efa145c41f0acd) (w 0xe0c0f5439f8052 0x11bc2e086290d56 0x62c04280e708da 0x146c29785a70086)))))) (q (q (q (q (q (w 0x6fc012842d0b5e 0x9416a811283d7 0x158a012c1bf03d6 0xf542c6841d056e) (w 0x6fe19586488227 0x6fa0f5c0290b05 0x6fe0f58113045a 0xe0e28d841f0a1d)) (q (w 0x15ac2b483db0575 0x162420f87890ade 0x39c23685c1096e 0xe0c1a08043010a) (w 0x6fc0b486ab0cda 0x3ac0f581230242 0x82c33f41698226 0x6b43be41bf8c0e))) (q (q (w 0xe0e1f583150626 0x19fc0df80430415 0xe3c1c141bf85aa 0x82e147832b0626) (w 0x14a410581bf0b15 0x48c09082b70b02 0x5a422181eb0236 0x19920b4c11301d6)) (q (w 0x1b7c22341bf810a 0x82e35580b102d2 0xcac33d86e50d95 0x7ac1058443045a) (w 0x5a40f881b502d2 0x156a0dac6ab02d6 0x82e0da816906fa 0xd4421c83af05d5)))) (q (q (q (w 0x6d4105847d07f2 0x5a60f5816903e2 0x151a0dac0f50a11 0x1a3c20d820b81da) (w 0x19cc0628351804a 0xdf60b4824f02ae 0x86c1be822b06a1 0x3d4012435182d2)) (q (w 0xd4410d852f0a36 0x8a4126402582d2 0x960b4802503de 0x2c210fc22b043d) (w 0xca41764025804a 0x92194c11f05db 0x6d2012c16909be 0x2c20dac68f01da))) (q (q (w 0x57c3884025804a 0x7c40b4835184a2 0xa2c2cd4025804a 0x9401487330c0a) (w 0x8dc388428b82d2 0x960b480250516 0x93c2ad81570f4d 0x156a012c02502d2)) (q (w 0x160a012c0250452 0x940b480290c0a 0x1ddc27185cc804b 0xa2e0d4800882d3) (w 0x14521bec7990a99 0xe6202dc17500b6 0x8d42454175878a 0x15943dc82ba8743))))) (q (q (q (q (w 0xf6e076853c875f 0x1a921cfc39f0a99 0xf8e14b86af0cc6 0x8d611a81910495) (w 0x44a125c2970625 0x44a15bc2b70e66 0xcac1c1410b8216 0xcac1398313852e)) (q (w 0x9401485830236 0x42c22182b70a9a 0xb0c189411b8226 0x153401282970656) (w 0x9419f8354804b 0x46c22180290b06 0x44c15b854d0216 0x42e2e081ba804b))) (q (q (w 0xe2012c7990049 0x1f12089c29704ee 0xabc17e40498092 0x1c5c0d6809907d2) (w 0x26430c411b8536 0x9ce0f485c28377 0x27a15bc13b0cdd 0x110c1e282b707ba)) (q (w 0x150c1d742b787aa 0xc741a784bf096a 0x9dc18d8317051e 0xb0e15b834d0b26) (w 0x30c19286990a51 0x2cc2c0834d0b26 0xacc20240c38586 0x6b414e83e9062a)))) (q (q (q (w 0x30418c83248567 0x160406180090566 0xd342c983d5056e 0x1bfa061c0250466) (w 0x32413b81550ea6 0x6a404c866a82ab 0x5560aa80088133 0x2663cc80c30132)) (q (w 0xd3404c811b02b5 0x1fc01c40998186 0x46c00480ab04ee 0x2c41a685e3052e) (w 0x9411980990186 0x23c09d87008073 0x1e6401c8155011f 0x109c21286148133))) (q (q (w 0xf14047815a8157 0x23e01c80990886 0x10a430a40998162 0x2ac2b481690856) (w 0x150c2b840ab883a 0x15341a181890156 0xd0c07f808f004a 0x1ec3cc8025011e)) (q (w 0x25c33b407b811e 0x1ec16582d10b02 0xfba01cc0390132 0x942b9407b829e) (w 0x170c0f48528811f 0x9ec047854d0b0a 0x2ae09d81d28133 0x852058c08b0071))))))) (q (q (q (q (q (q (w 0xa8c12940c38516 0x12fc2e683e1069e 0xa0c14385c1093e 0x46e071846d0a96) (w 0xe405882310185 0x11fc12240b1814e 0xa3c18e84c08187 0xb4413b831b062e)) (q (w 0x1fc04c80970b02 0xcdc36c853a8133 0x158c13b8317063a 0xa5c21741558312) (w 0x16040adc2c5058e 0x15340aa82cb05a2 0xcdc312861482ab 0x5542b94169863a))) (q (q (w 0x2c401c80250132 0x55607f85728133 0x74204cc0250132 0x107c2c481ad0276) (w 0x14a43b880090ac6 0x15342e181d703d2 0x16040dd800883a3 0x6ee0e882cb05a2)) (q (w 0xb2c16887170b01 0x168414e831502d2 0x6ec2b48009083e 0x62404c80b10072) (w 0x23c07f854d011e 0xb441628580811f 0x1fc08d40998596 0x2cc2e181d70156)))) (q (q (q (w 0x23c012854d0ae6 0x44c1a040ab8b0a 0x16040ad807f012e 0x2ac16582d105ae) (w 0x42c25140978162 0x88436c8245063e 0xdd42b1853b083e 0x2ac06080088157)) (q (w 0x6242118283050e 0x22055c54d0b0a 0x1d4004406d80da 0x25c055806d0132) (w 0xe4058808f0ae6 0x942b980ff004a 0x54c34940398b0e 0x1e6401c408f878a))) (q (q (w 0x25e07f81408073 0x12204cc3370629 0xe42c54049878a 0x2ae3b986468073) (w 0x191a058c3ad0ead 0x1d41f540c182b2 0x1acc01c407380e6 0x43c086850680eb)) (q (w 0x14e408285108217 0xcac3294105824e 0x3ac2fa410d87f2 0x44e12a86be821f) (w 0x1e00380c90551 0x1b5c33182970d5d 0x3642a9411b85b2 0x3ec078850881b3))))) (q (q (q (q (w 0xc8c2ab852c824f 0x54e0aa85828283 0x55629c80ed0a4d 0xdaa0acc0f70a41) (w 0x42428a415b83c2 0x562084c10b0a5a 0x97c2ec410b81e2 0x15d4078853c82b3)) (q (w 0x180c0714097812e 0x3ac276814082d3 0x42e08581548377 0x1ef20aac57d0b19) (w 0x5c0bf41d18b6a 0x5e0d481cb0012 0x186a06ac12f01a9 0x5843118017006a))) (q (q (w 0x9ac0e6879702ae 0x5e09983c70e7e 0x111201ac16701bd 0x1a2a033c2a100ce) (w 0x37e3628161077e 0x204051805f01c5 0x59e19e835480bf 0x5fe1fb848f034d)) (q (w 0x14020c5c18b0a15 0x57c09f41a78606 0x4fe22083b10fa6 0x1720e6c4cb0cd5) (w 0x6543b5405d82c6 0x57c02e42538326 0x36606880d880bb 0xa4212fc32b0d81)))) (q (q (q (w 0x4242ba426b8752 0x1dfc21c41018202 0x1d1c13541098826 0x422135c3bd0752) (w 0xea4135836107f2 0xc141ce40df81be 0xf941d885e10ca6 0xc241ce410987f2)) (q (w 0x158c0a686fb0462 0x4260848589083e 0x9ae04180f70bfd 0x1e3a084c3b10211) (w 0xd8c1a787b103e6 0x1344261826d0b06 0x127c253810d012e 0x87418e824100c6))) (q (q (w 0x6241d887690d5a 0xd841ad85850ae6 0x1e62031c37303ae 0x1da4356862b0602) (w 0x18c2a683b1078a 0x11f430f83f90cce 0x37c2c3810906c2 0x1bfc18086aa80c7)) (q (w 0x158c1d8814d0df6 0x18c3c18589083e 0x37e091825080c7 0xaea084c1310ae5) (w 0x1192086c2d5010a 0x3dc34141318292 0x11cc12185bf0507 0xeea143c0f70952)))))) (q (q (q (q (q (w 0x3c429d42918462 0xa8610e822f0486 0xa8e22081490749 0xaa6236854b0795) (w 0x51c11481910da1 0xade00982f88567 0xb0e0b281610f39 0x660bd801902f1)) (q (w 0x1752135c18904d5 0x47c19c82c785e6 0x5843b486fc85af 0xd1c16b42d982ae) (w 0x59e08a816685af 0xf3c0c083730b89 0xc1c1f442f387a6 0x9d43d042f98cae))) (q (q (w 0xc0e0ab824e85fb 0xaca08dc2df0235 0x16dc12142b38882 0xc4e1198574860b) (w 0xd420b8c18902e1 0x8a40e3431f83e2 0x11043c28191028e 0xdc1018636828f)) (q (w 0x39410081d0806f 0x2b20e3c189006e 0x13ca02ac0af00aa 0x7740e140ad87da) (w 0xb8417a809e815f 0x95c13780dc83a3 0x3760d5878b06fe 0x3720cac1950781)))) (q (q (q (w 0x7240ca81ab002e 0xada00bc1cb029e 0x27a0a7c2c10f5e 0x4920cac0130696) (w 0x1dec2f881610562 0x1d8a158c23102fa 0xdbc3c582b786c2 0x7c0e581ab04de)) (q (w 0x7e14581c90882 0x1064201837b056d 0x11040d5801f082e 0xc4a00fc2570392) (w 0x72e119852d01ee 0x7c1ea832f0df5 0xf0c06e401f8356 0x1acc00f81c90886))) (q (q (w 0xe1c21c4233803e 0x95e18a831709aa 0xa7c10b83930635 0x95c3d5803f086a) (w 0xfc219804e84af 0x10fc372843c807f 0x95c1068211007e 0x6a40d584430466)) (q (w 0x7c04d80930392 0xcec148403f8516 0x9641758654809f 0x26c0d586ab01ba) (w 0xa2c0e4803f003e 0x27a00fc01f0d66 0xa9a01fc2db05de 0x169429f8517044e))))) (q (q (q (q (w 0x22c00b409f8aee 0x5e2a6801f0192 0x7a064c2bf0d71 0x1c7c0e840dd8c1e) (w 0x53c064800683a3 0xfc156826f04fa 0xc35b8417082a 0xc0ca85ee800f)) (q (w 0x5c0b580dd000e 0x7240d581a9003e 0x105c15587cc807f 0x1c01f800303a2) (w 0x72400f801702d6 0x37410681ab0352 0x7c06e820d0116 0x51c0d5839e800f))) (q (q (w 0x6ac0f88732802f 0x1c240cd82b0803f 0x5c0a38013003e 0x7e0a88174802f) (w 0x5e00b82290771 0x2b201fc4410bc5 0x164c0dd879503ae 0xc743ca81ef007e)) (q (w 0xec411b843b087e 0x7bc2f8408b8b16 0x156a056c26901d6 0x2b2045c0170116) (w 0x5e2056c0eb0742 0xf22064c1330292 0x47412440dd84c6 0x12fc2ee834b009a)))) (q (q (q (w 0xcc12882350a96 0x7c43ca80ad02ca 0x64422086cf0ca2 0xf40b740338116) (w 0x14ec2b184410ca2 0x7c436780ad046a 0x22c0198191002e 0x22e3ca87488067)) (q (w 0x5c019856703e2 0x5c0458566815b 0x8dc3a4408b8066 0x51e01980170ace) (w 0x1704207803f0f19 0x6fc234403f88da 0x1f442cf414f8ace 0xfc0a7853d083a))) (q (q (w 0x14b42ce85670b72 0x3240c8824f01d6 0x22c0eb81ef028e 0xcc0c884410b32) (w 0x167a01fc0ad002e 0x159c01f841d0922 0xce00b81910066 0xcc01fc1eb0a99)) (q (w 0x22e17f84768067 0xf1c1b8801b0e0d 0x21c15e401b8266 0x44c36440ad85a6) (w 0x10742c4858d07f2 0x160c0128563083e 0xa63cc854d0052 0x32607581b10115)))))))) (q (q (q (q (q (q (q (w 0xa4019c3470065 0xa400b87988053 0x7c43c24017807e 0x5c1a38029004a) (w 0x5c1a38024807f 0x51e25e80168267 0x7c43c3800703a5 0xe241b38410829f)) (q (w 0x19842c0417583e2 0x3242948085060e 0x13c0b0817d087e 0x1c0ba822d0ef6) (w 0x7c401f854d068e 0x5c18f81230c42 0x4cc0a781470256 0x1fc06440078052))) (q (q (w 0x1534003804f839e 0xc7c09181f1007e 0x4cc0a7812b002e 0x6ac02740078052) (w 0x48c0a7812b000e 0x153409981f1063e 0x1b7c0148017007e 0x1e01980250052)) (q (w 0x14a42c080a900e1 0x38c02b80810112 0x120400082ff01e2 0x172c0b88579005e) (w 0x57c24f853b0a96 0x17dc120822f02c6 0x15cc3d38189043a 0xc00583910b0e)))) (q (q (q (w 0x4ec00a8021039a 0x1c1e283690a9a 0x4ac22186b303fa 0x6ac0ea81cf03ae) (w 0xe72000c4310166 0x10c410781650622 0x600087bb0d0a 0xa8405381d70dd5)) (q (w 0x3c4071854b093e 0x1d6405985730a76 0x1fc00381ab045e 0x1442000c7bb0002) (w 0xe093853901de 0x1d7a00ac34b0495 0x5343a740178786 0x9607681be8043))) (q (q (w 0x562014c3bd0755 0xb0c00f402f84aa 0xce0af82d8803f 0x1d201fc34907c5) (w 0xb8408d404f880e 0x1c6171817280af 0x1d605f802d0e19 0x6e4152806102fd)) (q (w 0x78431e80a30382 0x126423182d5010e 0x18625a84f10976 0x20611682f90429) (w 0x14b2042c2d109e5 0x62051c26907b6 0x6bc1f540a78292 0x8c38440a98536))))) (q (q (q (q (w 0x32600981408047 0x322077c2af0809 0x32607582630742 0x12208dc1df0ded) (w 0x9ec13940498326 0x16142c385290b16 0x4ce0ef864a824f 0xff209dc5510abd)) (q (w 0x9429e41478f9e 0x152c261834f0ace 0xbc4165849f094e 0x15ca012c2e50b02) (w 0x960eb80250486 0x176075805d0201 0x9429384c90a59 0x9c411d823700ba))) (q (q (w 0xc7416582f705e2 0x51c0eb821d065e 0x51c11b8062804b 0x40c28a4025804a) (w 0x176082853d0aea 0x943da826f08f9 0x962ad83fd065e 0xc5201dc03b0a3d)) (q (w 0x1a8413b82c500da 0x18e1a58015052e 0x1b629b841d0a8d 0xff401287db0ab5) (w 0xb440b98580804b 0xd1c19441018596 0x1c11c86328207 0x51e28280e8820b)))) (q (q (q (w 0x10020a7c32b0df5 0x85a002c0050696 0xb7416241598606 0x15620b8c34b0526) (w 0x2540044175891a 0xf0c3ae417d8122 0x64e163832682ff 0x656397878104b5)) (q (w 0x1a20d4c1190f35 0x1a612382430302 0x7a416a85030905 0x6e612e80ac835f) (w 0xdb2065c0cb0d41 0x12a43f041bb826a 0x16720dfc4bb096a 0x7262ac852d0c72))) (q (q (w 0x17920e6c34b0d65 0xb443a641d1867e 0xd1c17685e683a7 0x9e41d341218242) (w 0x7ae0f081c283ab 0xd20e7c1f3039d 0x1d40714035856a 0xae433a82fa80eb)) (q (w 0x5fc2c441ef8752 0x7c639e858882ff 0x7ce0c8822d0f39 0x836003814d0ec1) (w 0x17840ab83f90d39 0x18ca0abc22d000e 0x8b4003824f0066 0x36c0b0869c8067)))))) (q (q (q (q (q (w 0x36e11680070d96 0x83e2f4820d0656 0x5d4042848d0ab9 0x147407e859c8423) (w 0x10342e986ba842b 0x3f607e82d10a1a 0x1aec0468043028d 0x85407e85590a2a)) (q (w 0x10ec0d083ed0422 0x584059831d0426 0x17cc18181d703ea 0x93412781590436) (w 0x1534107822d0b02 0x39207ec1f3000e 0x51e24684730a92 0x5d4168840d09ee))) (q (q (w 0x5840d083b882c3 0x83c0f9822d0b02 0x75c07e811d01d6 0x10c3a84161800e) (w 0xc7404285590a2a 0x184c0ae81a10d96 0x16040b080b30dc2 0x3ac0f9854d041e)) (q (w 0x1c0eb80fd023a 0xecc0a384c682bb 0x68433980b302ea 0x195c04085e1063a) (w 0x8342c0815d07da 0x3ac0f98007041e 0x2060eb80fd023a 0x168c0c584f90b51)))) (q (q (q (w 0x121c10985b30286 0x11b423781a108a2 0x23402180e70d0e 0x7d4040855d0a3a) (w 0x4c116858103ae 0x7cc003854d041e 0x10e07e811d01d6 0x83c02187b30045)) (q (w 0x36c06b81248047 0xcc107877b0336 0x83401181570ce6 0x7ec1fc80588067) (w 0x1c10680230066 0xce00386328047 0x165c2cc83750391 0x1f32021c59d086e))) (q (q (w 0xfac2c440598656 0x35e1e287668103 0xde2002c0050b11 0x25c085800305ae) (w 0xc075810281b7 0x1bc2001c0970216 0x36c2b04097832e 0x3ec07b850681b7)) (q (w 0x40e30e858881fb 0x1622085c2970b11 0xd7c2c4414787ce 0x5761ef858882af) (w 0x16220b0c3f90b11 0xa742c44175852a 0x66e0d585888317 0x16220d5c3fb0b11))))) (q (q (q (q (w 0x196c2c441ad835a 0x7ce1ec83608393 0x16220fac27f0b11 0xf64399420d8e76) (w 0x84627a8588841f 0x16220b9c1730b11 0xf6414042158e26 0x8763b48588842f)) (q (w 0x1622113c54f0b11 0x1a042c4422f8f76 0x8d61ec86fe8467 0x162211bc26d0b11) (w 0xddc2c4423988fa 0x8f611e85888477 0x1622120c64f0b11 0xfc2c4407780ee))) (q (q (w 0x2ae1ec80aa807f 0x1622039c0730b11 0x9c2c44015802a 0x5e00b8588804f) (w 0x1622000c0010b11 0x1c642c442478862 0x92e3ed85888493 0x1622031c0630b11)) (q (w 0x2a42c441018202 0x6560ca85888153 0x1622038c0710b11 0x19dc2c4424d8ce2) (w 0x5c60b8858884ab 0x47a065c0cb0b11 0x182c074411f8326 0x95e1a586aa8327)))) (q (q (q (w 0x96619680eb0bc9 0x45e08b822b02b1 0x2120acc237079d 0x11c417942378212) (w 0xef42c582370aea 0x10ec1f681590b02 0x67c0ce815f00ba 0xedc0de83bd07a6)) (q (w 0xcbc1958337063a 0x1743ea843e80bb 0xefc09e405d876e 0x57c1eb86d4827b) (w 0x174125821d0666 0x84012405d876e 0xedc362805d03e6 0x840f980aa8043))) (q (q (w 0x8410b813d00ba 0x1ac040402180ba 0x17615a816d00fa 0x1ae3de8189026d) (w 0x7c4039806f0465 0x160a03ec20d00e7 0x21c0f540ab8f1e 0x4f60d284ac826f)) (q (w 0x1320acc5e30045 0x9dc09a824f023a 0x8f40bc817b02ca 0x6440a480190206) (w 0x1c1a381fb0026 0x14a414185808033 0x40e07c859e809b 0x3f429380f50a21))))))) (q (q (q (q (q (q (w 0x4d60ab821081fb 0x3ac07c87c90b3d 0xd1c081415f8416 0x1abc331410382be) (w 0x51a031c10b00c6 0x4ac0ab80170c6a 0x17040e081c30342 0x42c164401788a2)) (q (w 0x29a0a3c34b04c2 0xd34009844104a6 0x596220873682bf 0x4a0b6c3470ed9) (w 0x5960b6834702ca 0x1440c6807901a5 0x119c110874103c6 0x1462a5849f08d6))) (q (q (w 0xc3402884930ae5 0xa1414485630e8a 0x1db42c183d10a76 0x94092805b0b02) (w 0x1461a5834702ca 0x59402d83190b01 0x14a202dc34b068e 0x144c0b2805b00a2)) (q (w 0x16e08e809680a3 0x1aa401e80b301ad 0x9840bf40798e1a 0x47a00ec147003a) (w 0x4bc09b4097868e 0x35e04882c481a7 0x95208fc2750c19 0xf1409841478696)))) (q (q (q (w 0x29e1e280a68263 0xc520b6c3c70375 0x2a403e417b8216 0x158c0b7853a8153) (w 0xaec1ab834e82df 0x127c25384b50986 0xaf4007807482ff 0x115425c80a500be)) (q (w 0x20c35d849708c2 0x17c00680be801f 0x1582006c02d014a 0x3fc2bf407581fe) (w 0x45e0628116814b 0x4e61e181570271 0x167a03ac0750acd 0x19f412d40a5814a))) (q (q (w 0x244002418d8696 0x2461a5878e800b 0x8ba0c8c6fb0049 0x6763ac830f0c56) (w 0x2461a380910b05 0xfd420d820f0b19 0x60e2208182833f 0x89a0d2c1a1001d)) (q (w 0x43432e83ed051e 0x66c14384bb09ee 0x1f44186410d83d2 0x7a40c185870552) (w 0x15cc048858b0056 0x109c04241bb800e 0x2160f480b70e56 0x2440dd858d0296))))) (q (q (q (q (w 0x2de015858b000e 0x67c05b810d0ae5 0x2de015858b000e 0x160a086c3370a79) (w 0x2de00381cb016e 0x1aa405682070c01 0x5c0ad846d04ba 0x784043844102ae)) (q (w 0x12643e581c082b7 0xdaa0ddc4f709e2 0x320dec44102ae 0x1804056400d83a6) (w 0x6f4108825d0342 0x21e0f0808702ae 0x6e2056c0b70aa9 0x7840ad81bd00c2))) (q (q (w 0x161c1ba858480c3 0x158c0dd840f0042 0x156c21181e100c2 0x14ac2c080910b16) (w 0x2b405b819f0696 0x108c030858a8043 0x4d408381a480c3 0x4d60fe80610b1a)) (q (w 0xaa403c81270a99 0x2142c681830b0e 0x24406881350b16 0xd2c2958581033e) (w 0x2160568021016e 0x16040cf809100c1 0x2b405b834b0a56 0x184043858a80c3)))) (q (q (q (w 0xd2c2c0819f0122 0x8c2b94061815a 0x4ac2288136810f 0x66403c817908da) (w 0x1c32068c44102a2 0x118422a84c3001a 0x1ec40698169092e 0x1912006c58503c2)) (q (w 0x34423685870b82 0x1614006854d00f2 0x784043858d0ae6 0x24404280610b16) (w 0x2dc1a5852b0b02 0x160c056802103fa 0x1d2a010c0f9001b 0x28c0a08105022e))) (q (q (w 0x3401080eb0396 0x94006c529068e 0x1860d381908043 0x1e62168021001a) (w 0x672042c1750491 0x1e422080210336 0x58411882248043 0x1d62043c00d0696)) (q (w 0x3c29d81a1018a 0x15542b981dd020e 0x7dc043858d03fa 0xac0108347004a) (w 0x160c03c800d0122 0x1842c6400f868e 0xd1c0e540218836 0x75c34b400f801e)))))) (q (q (q (q (q (w 0x84c3e981a10e12 0x8a40a680b3061e 0x9422086e90aaa 0xd2c003852b001a) (w 0x324051400d801e 0x361a3800d001e 0x14a2007c0210049 0x3c0cf400d801a)) (q (w 0x99c0088066801f 0x17e415e864d0386 0x127c0df8321017a 0x88c08d858f060a) (w 0x1bc02a401183be 0x17407780090102 0xc2c09881f90eca 0x1dd403b808f02da))) (q (q (w 0x11040ab83970036 0x594009800f0696 0x1012010c025001a 0xe641878301006a) (w 0x6c03b82a30eca 0x11040ab83970292 0x34009800f0696 0x5ba00dc0250042)) (q (w 0x75c034849f0a96 0x6b421f81ed02c6 0xf402580090602 0xec409880490736) (w 0x59400185730292 0x34009800f0882 0x1552010c55b0fa2 0x4fc053402b811a)))) (q (q (q (w 0x6c010800d0026 0x162c16880108037 0x16341a585810ac6 0x1604015813b0296) (w 0x6c2c680210696 0x4420e80748023 0x6c3a5801b0b1a 0x31c1234011804a)) (q (w 0x1ec3aa80090037 0x34009800f0336 0x3c0ab801e8043 0x7e008800d0026) (w 0x8400f815f0019 0x1c32008c5830022 0x64128401f8af6 0x11040b28197023a))) (q (q (w 0x440068013001e 0x16c27e8050801f 0x440068013001e 0x4c1598010801f) (w 0xd72006c00f001a 0xd1c006400f899e 0x13e2008c799001b 0x343554013801a)) (q (w 0x8608c81d08033 0x110a01ac0110a99 0x6541a9403d801a 0x55c1e1832b0d22) (w 0x5c2514049801a 0x12e1198580802f 0x79c11f81d50eed 0x26429e405183ca))))) (q (q (q (q (w 0x43202ac00d00b2 0x26c02740598656 0xcdc1da405b801a 0x16c119405d8a8a) (w 0x18dc070817e80c3 0x1f5c00680b3048a 0x13c08080610b02 0x153410482030166)) (q (w 0x302030c00d0162 0xea4272843f02ba 0x174030805500b2 0x1762ad80b90166) (w 0xdd422583450d79 0x40400585870b0a 0x3405d80bd009e 0x6bc08a85288017))) (q (q (w 0x1e641ba879b0a9a 0x161c2c2853b0b06 0x2c02a810b0b02 0x80c05c80b30b16) (w 0x6402e855b001a 0x12a005c56307ea 0x192c025c07f011a 0x1560968535009f)) (q (w 0x16c409d81df009d 0xac0998554809f 0xcdc0bd85810b16 0x80c0058055009e) (w 0x2cc2b180b9040e 0x912005c00d07ea 0xe02027c49f00a2 0x3435940518dba)))) (q (q (q (w 0x1760ff830480ab 0x14600683a900a1 0x142030c32b00c5 0x80412240518216) (w 0x152c24f87d7006e 0xde058854d01ca 0x153401b805305fd 0xde00585630162)) (q (w 0x5c4017811f0319 0x162c093803900b6 0x184008854d0b06 0xdf2017c00d0216) (w 0x14e0068587038e 0x11bc2a58629009d 0x2243ad8128809f 0x7940f3804f01c6))) (q (q (w 0x160c01c81010b86 0xbfc0d7852905ae 0xdd4008854d0312 0x14c2c585870b0a) (w 0x342b1802f0b02 0xfd40058019006e 0x47c2e4402f8ab6 0x20c0a3867d0a52)) (q (w 0x77c2b1805d00fe 0xde006810b0aaa 0x158c084802b00b9 0x162c01b85810aaa) (w 0xae1fa802f0016 0x1b426384a90999 0x5418e8335069e 0xb8c2e4859f04ea)))))))))) (q (w 0x160429981470596 0x17403f808d0106 0x15c42d8855f03be 0xfd4005802f0056) (w 0x5c573019e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122058341539954),(1,12886179873),(2,1035946122064060530),(3,1581239),(5,136352328269856),(6,223),(7,513464784553852934),(8,175),(9,1974503),(10,120960709116018),(11,97024819964834275916177430),(12,231),(13,102816619323506),(14,127008022519922),(15,3209985700643714891790),(16,139103321694353),(17,139102583791803),(18,2039994),(19,139100771770482),(20,16174915754),(24,138550948593688),(25,1116998823077740696),(26,46),(29,138550948528144),(30,238),(31,1035951623783383154),(32,1445703312900284454),(33,5030631862445970836595770831593519),(36,139103724904562),(37,84670046199831),(38,1288147151373213722),(40,9335169526511208947826),(42,241),(43,139103322185943),(44,139103052759068),(47,86448526675474819022266387),(48,139103322169458),(50,34456525915544701768908806),(53,34156139369243294849949728),(56,1013428123927109746),(57,124259243548786),(62,1017931725769457778),(66,136904366006386),(69,5312878491851538300950),(75,15100747921),(79,623991300118711864744724520982),(82,1135030264285593633),(84,1017931725500735602),(85,123159664853081),(87,11437274089914821189654),(90,29319661151888348744646694),(95,2139948428184489377798),(97,19647258394225192691089440),(101,623996741539576004203577925746),(102,9187564034979037544632),(106,31131869222130632009891854),(107,8191327264458147045523),(108,1116998272919207993),(109,864793393506025505),(110,1135013218701025373),(111,1013416031379914897),(126,105563317993505),(129,138546786869273),(131,4612122915974116999197),(132,136352328237113),(133,14430134386),(135,16980385825),(136,1013431972486389905),(137,139104597319885),(144,15101075609),(147,614090803520912368480878452768),(156,1044962119358201970),(158,9150580471538992431218),(163,118761685434482),(167,16980385979),(169,15033958433),(170,138548934615101),(171,15504007282),(172,139104194404539),(176,139104933027954),(179,123709957578905),(185,118761685311602),(187,1292558934397468686),(190,118207768879242),(197,14161174642),(199,1080969473349263407),(201,2029367048981885141006),(202,127008157302898),(205,102816619585650),(209,2176963526717463412742),(212,15100780689),(213,136905641074802),(216,131951059410991),(217,106115490054289),(218,85772108693537),(228,118211057238130),(229,123158188458017),(230,1974487),(231,1121496924475826326),(247,9335169526510336524440),(250,1139547609486778482),(266,134155586953330),(269,106115422748817),(270,1139547610761625714),(271,106115422830749),(274,626472924513693461712236642456),(281,118207835979890),(282,129755929460851),(284,1139547609419415666),(285,1139547610426032242),(288,999920076105867378),(294,102816619257970),(299,1892567),(300,15100780577),(303,16980386008),(306,8486502191235264069766),(309,4169256924873861939225),(365,136903762043084),(373,136904298930380),(375,136903761952921),(382,999920077314154653),(383,9664061455),(385,106115489947808),(388,995407130697097386),(408,14832697501),(434,16980517040),(454,1139547057717338269),(459,15973761226),(465,37783101318056363772248104),(517,13872496542763753201720),(528,219910647988282),(548,20065976360),(552,3449143),(559,3449113),(569,3547423),(570,217711624732730),(571,1771099121151471960078),(572,11142297321521979711530),(577,11806425149669892284448),(579,3481903),(586,1400676665629884454),(588,3547447),(589,15973753047),(597,3252579),(599,122060556353741),(609,3514721),(610,3285347),(616,3383655),(627,1734183115005916004366),(661,117659959230487),(677,3383583),(685,2064570),(713,1117015867252736089),(734,2398328957551801188366),(740,119311441690777),(747,819740354534367366),(762,16980385952),(764,3383607),(772,596759038729228549665967243296),(774,1139532765609935048),(799,13208332681418425950255),(828,12986944727638752886809),(830,999917328870744214),(858,1121530461929537689),(865,14228742344),(892,1139540462862344349),(893,16980345019),(897,16980344989),(914,4612122915974116933661),(924,98416425255046),(933,138553499009120),(945,139104194674875),(950,16107962512),(951,67103352950441142543122578),(956,139100771664029),(968,102265051635847),(969,8597218688323234226386),(977,122059885076619),(984,126456051392551),(987,1139544861982597307),(1000,2072733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573409,get4 s2573409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc07880590e05 0xae00580ff0e96 0xbe07585f50075 0xbc08781110061) (w 0x3ec07b802b0006 0x292015c00d0016 0x36c2b0841d0fa2 0x36a017c00b0056)) (q (w 0xbc005802b04b2 0x7d43c984128017 0xae006810b02c2 0x1ad2017c00d095d) (w 0x6a429b40378356 0x149407a80ed0a1e 0x8140bb40398242 0x1be201dc19301d2))) (q (q (w 0x6140d1404f866e 0x2cc025405388f2 0x16e06a858480b3 0x3c0e283750929) (w 0x161c2c287b10b16 0x81c012805b008e 0x2f405d820900b2 0x13c299400f883e)) (q (w 0x54017838b0b92 0x99200ac10b0662 0x51c33e80150f22 0x1c025807d0216) (w 0x160403f80830032 0x107420f800d011a 0x8140298584802b 0x71402380450b0e)))) (q (q (q (w 0x11b422887b10076 0x1534071846f090e 0x1534003800f002a 0x1554007c0190022) (w 0x1f4429d4011800e 0x160c00880f30ab6 0x6dc032401180aa 0x4bc02381c50386)) (q (w 0x126407180e7005a 0x442b1401588e6 0x155400785628023 0x7bc1a9400f800e) (w 0x156c016c00d0656 0x3c0088121039a 0x40c018400f804a 0x48401c85f5083a))) (q (q (w 0x3e00780eb0022 0x46006829901ad 0x1832018c00d0591 0x343b74039801a) (w 0x12e00682648077 0x902027c00d0f45 0x340b34053801a 0x6006800080b3)) (q (w 0xbf202dc00d0195 0x5ac09c400d801a 0x18e02a876c80bb 0x18fc12e807f0061) (w 0x4bc2fc84d10386 0xbbc01b80cc80cb 0x94007800a806f 0x2a007c1fd0017))))) (q (q (q (q (w 0xe34005402582b2 0x1a610f800a80cf 0x2a036c14d0015 0x864005406f8456) (w 0x1de007814480eb 0x2a03cc19b0015 0x8c4005407b845a 0x206007847480fb)) (q (w 0x2a043c00f0841 0x1de400540898df6 0x13e027800a811f 0x2a048c7b70015) (w 0x3c05f405380a6 0x26e184800a8133 0x2a051c21b0015 0x1d8c00540018002))) (q (q (w 0x29e0a7800a814b 0x2a056c24d0015 0x9c00540238046 0x36006800a804f) (w 0x52005c01b0015 0x16c004400f801e 0x3f200ac10b0152 0x104121401b8042)) (q (w 0x1060ef801e8043 0x14e0c5813d00a5 0x147202dc44900ed 0x19c0474077812e) (w 0x15e02b825e80cf 0xec4044809b0469 0x106c2c6806d00fa 0x1a4037830280db)))) (q (q (q (w 0x1be03b853080d3 0x30a03ac39500e9 0x14a203bc1890f62 0x892044c7b1015e) (w 0x1f4036816103ee 0x23e036823b0056 0x8e2013c06d004d 0x9c047409b83ee)) (q (w 0x23c08982ea811f 0x1b40b080270136 0x1cc0298074804f 0x8cc027809d0e72) (w 0x9c036810b0392 0x155403f808880a7 0x17e401a806d0466 0x742b98483093e))) (q (q (w 0x9c06c803500a6 0x14e03685870396 0x95c2eb810b0095 0x1612025c05300da) (w 0x204255835d00ca 0x1b401a810b0aaa 0x742b98483093e 0x108c03685870096)) (q (w 0xd40e5802701b2 0x15cc0938042803b 0x55c05240438396 0x742c080430786) (w 0x76013806d006a 0x10e12b806d00a1 0x164c2b986090b15 0x741de83a90086)))))) (q (q (q (q (q (w 0x7601380d90396 0x9aa021c06d0091 0x15c00e40498f62 0x17e404485548097) (w 0x15cc2c38483093e 0x6c001405181b2 0x6c01680508037 0x74021804b0a56)) (q (w 0x200dc027006a 0x6e00d801d80da 0x13402f81070131 0x117c29480ab0b1a) (w 0x11402385830a96 0x120c2de849f0946 0x9e2c3852b0312 0x9c29481dd0aa9))) (q (q (w 0x95c00d80350ae6 0x1b0a00dc0550396 0x21402e839706f6 0x1b40ab83c3006a) (w 0x162c00b8482804f 0xd42b985870aaa 0x6541ac401780da 0x3ac001832d001a)) (q (w 0x4c00b402d80da 0x6c01380d9005a 0x155200dc2570a56 0x6c2b985290092) (w 0x7402a8587006a 0x9e03d80328037 0x9404883850429 0x102c2c5402d8046)))) (q (q (q (w 0x6ca019c06509e2 0xb41f6803303ae 0xd7401381250b0a 0x19c0858087098a) (w 0x161c03d8423006a 0xf0c011802b00aa 0x155400d806d004a 0x8a012c01b000e)) (q (w 0x94036801b00c2 0x7241c780728047 0x51c0b9803b0bae 0x1b4085801b000e) (w 0x9e1a78582804b 0x1b4041800f098e 0xbc18e8529006a 0x161401282cb05b6))) (q (q (w 0x1b401e80190216 0xae00d80070aaa 0x13641b183750b15 0x4bc0368083001e) (w 0x541ad8529006a 0x1c085804f0b0a 0x1542c380190046 0x1554015806d0036)) (q (w 0x144a015c01b000e 0x131c146867901ba 0x161c2c28583001e 0x6c2c0806d006a) (w 0x8c02a85550a52 0x6c003802b0a56 0xb7c01240238032 0x64036849b007e))))) (q (q (q (q (w 0x75c06f40258046 0x11dc00f81810362 0xbfc09180a28057 0xd400387b10056) (w 0x9429585810046 0x6c02a8019000e 0x1e00d80070aaa 0x3ac03480a30369)) (q (w 0x872003c01b000e 0x6e036807d0762 0x42c0a3804f02f9 0x8e036800705d2) (w 0x1632012c7b10169 0x15cc0c4853b0e4a 0x5541d1806a8057 0x76420c83730b1a))) (q (q (w 0xb3401281d703b6 0x15cc0158189059e 0xb601a85830b0e 0xb4165802b0b0d) (w 0x8c2c080350b06 0xae2aa80190036 0xf34215805b00ed 0x11dc007804509d2)) (q (w 0xdcc3d885850b1a 0x75c0ed81d90832 0xd42b98189004a 0x642c0801b00da) (w 0x160404680230b06 0xcd4006401b8046 0xbbc00d8586801b 0x1554003802b001a)))) (q (q (q (w 0x2c0498008801b 0x1c03c81cf015a 0x13c004400b80da 0x2c02a800c8037) (w 0x1c0be81468017 0x36036810b009e 0x18fc26b84c3004d 0xd6c04a803104ba)) (q (w 0xe418e80150012 0x17241738275005e 0x13c2c2800d0596 0x1c036810b000a) (w 0x1600c80350016 0x15cc0c481090049 0x161c2c080350b06 0x15540058019000a))) (q (q (w 0xd94213858c800b 0xb440c084f7081a 0x162c0128021001e 0x15cc08487b10b0a) (w 0x1604046806d006a 0x640058005039a 0x1b400085550b06 0xd40c7808a8003)) (q (w 0x160008007012e 0x75c0a18029006d 0x1417f801f09ce 0xd40468585025e) (w 0x1c04b801900da 0x8c2c085550002 0x260538000800b 0x140468109002d))))))) (q (q (w 0x95c2c080130aaa 0x42c008801a8017 0x1c036807105c6 0x11dc0c3806e801b) (w 0xbfc04f812f0082 0x2840468059012e 0x16042aa8035000e 0x240058573001a)) (q (w 0x600e80050002 0x164003400582a6 0x60008003000a 0x1c000811d0145) (w 0x484003400380c6 0x10006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h40 h59 h61 h79 h84 h86 h90 h95 h103 h109 h117 h123 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2573409 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u61 Z1456 61),(R (R Z3015 u90 90) u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z513 15),(R u98 Z1948 98),Z3521,(R u15 Z513 15)⟩,⟨Z790,(R u109 Z2304 109),Z3874,Z790⟩,⟨Z1182,(R (R Z2697 u84 84) u114 114),(R (R Z4103 u39 39) u103 103),Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1503,(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u65 Z130 65)⟩,⟨Z565,(R u34 Z2122 34),Z3615,Z565⟩,⟨Z822,Z2343,Z3918,Z822⟩,⟨Z1235,Z2753,Z4155,Z1235⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1628 u31 31) u64 64),(R u127 Z3260 127),(R u15 Z305 15)⟩,⟨(R u109 Z651 109),Z2203,Z3760,(R u109 Z651 109)⟩,⟨(R u18 Z984 18),Z2374,Z3957,(R u18 Z984 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 Z2841 127),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),Z1792,Z3437,(R u1 Z414 1)⟩,⟨(R u15 Z735 15),Z2255,Z3823,(R u15 Z735 15)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4050,(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1404,Z2947,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u61 Z1467 61),(R (R Z3092 u59 59) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z525 15),(R u40 Z2029 40),Z3542,(R u15 Z525 15)⟩,⟨Z794,(R u109 Z2311 109),Z3896,Z794⟩,⟨Z1191,(R u117 Z2730 117),(R (R Z4111 u39 39) u103 103),Z1191⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u86 Z1528 86),(R u61 Z3185 61),(R (R Z191 u66 66) u84 84)⟩,⟨Z610,(R u98 Z2148 98),Z3619,Z610⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u109 Z2357 109),(R (R Z3928 u39 39) u103 103),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1273,(R u117 Z2781 117),Z4163,Z1273⟩⟩,⟨⟨Z329,Z1646,Z3321,Z329⟩,⟨(R u109 Z664 109),(R Z2222 u123 123),Z3765,(R u109 Z664 109)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u127 Z2414 127),Z4017,(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1370,(R u40 Z2875 40),Z1370,Z1370⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1802 34),Z3460,(R u65 Z440 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2259,Z3832,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u86 Z1126 86),Z2633,Z4059,(R u86 Z1126 86)⟩,⟨Z1413,(R (R Z2961 u123 123) u125 125),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1490,Z3112,(R u1 Z104 1)⟩,⟨Z542,(R (R Z2089 u33 33) u45 45),Z3572,Z542⟩,⟨Z814,(R u109 Z2320 109),Z3903,Z814⟩,⟨(R u86 Z1210 86),(R u117 Z2739 117),Z4121,(R u86 Z1210 86)⟩⟩,⟨⟨(R u65 Z231 65),(R u86 Z1535 86),(R Z3203 u64 64),(R u65 Z231 65)⟩,⟨Z616,(R u98 Z2158 98),Z3641,Z616⟩,⟨Z960,(R u109 Z2362 109),Z3938,Z960⟩,⟨(R (R Z1282 u81 81) u90 90),(R u117 (R u86 Z2788 86) 117),Z4167,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z1657 u95 95) u128 128),Z3333,(R u40 Z369 40)⟩,⟨Z681,Z2229,Z3784,Z681⟩,⟨(R u117 Z1064 117),Z2474,Z4034,(R u117 Z1064 117)⟩,⟨(R Z1391 u123 123),(R Z2907 u128 128),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1840 98),Z3465,(R u65 Z447 65)⟩,⟨(R u15 Z780 15),Z2266,Z3858,(R u15 Z780 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2646 u123 123),Z4064,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1427,Z2977,Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1498 u125 125),(R (R Z3122 u123 123) u128 128),(R u65 Z126 65)⟩,⟨Z554,(R u109 Z2103 109),Z3579,Z554⟩,⟨Z818,(R (R u109 Z2327 109) u125 125),Z3914,Z818⟩,⟨Z1217,(R (R u117 Z2748 117) u125 125),Z4137,Z1217⟩⟩,⟨⟨(R u86 Z276 86),Z1542,(R (R Z3224 u125 125) u128 128),(R u86 Z276 86)⟩,⟨(R u15 Z621 15),(R (R Z2191 u47 47) u59 59),Z3722,(R u15 Z621 15)⟩,⟨(R (R Z964 u81 81) u84 84),Z2367,Z3946,(R (R Z964 u81 81) u84 84)⟩,⟨(R u18 Z1297 18),(R u86 Z2795 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z402 u104 104),(R u98 Z1739 98),Z3341,(R Z402 u104 104)⟩,⟨Z713,Z2250,Z3792,Z713⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2487 u104 104) u128 128),Z4041,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1395,Z2912,Z1395,Z1395⟩⟩,⟨⟨Z472,(R u40 (R u34 Z1917 34) 40),Z3491,Z472⟩,⟨(R u15 Z784 15),Z2271,Z3866,(R u15 Z784 15)⟩,⟨(R Z1177 u95 95),Z2678,Z4075,(R Z1177 u95 95)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2992,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u61 Z1457 61),(R (R Z3016 u90 90) u114 114),(R u65 Z24 65)⟩,⟨(R u15 Z518 15),(R u40 Z2025 40),Z3536,(R u15 Z518 15)⟩,⟨Z791,(R u109 Z2306 109),Z3875,Z791⟩,⟨Z1187,(R (R Z2699 u84 84) u114 114),(R (R Z4105 u39 39) u103 103),Z1187⟩⟩,⟨⟨(R Z165 u2 2),Z1504,Z3177,(R Z165 u2 2)⟩,⟨Z588,(R u34 Z2134 34),Z3616,Z588⟩,⟨Z823,Z2344,Z3923,Z823⟩,⟨Z1236,Z2767,Z4156,Z1236⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1629 u31 31) u64 64),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u15 Z308 15)⟩,⟨(R u109 Z653 109),(R Z2217 u123 123),Z3762,(R u109 Z653 109)⟩,⟨Z1023,Z2375,Z3958,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 (R u117 Z2843 117) 127),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1794 u97 97) u103 103),Z3439,(R u1 Z421 1)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2256,Z3828,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2616 u55 55) u59 59),(R (R Z4053 u39 39) u103 103),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1406,Z2948,Z1406,Z1406⟩⟩⟩,⟨⟨⟨Z88,Z1478,(R (R Z3093 u59 59) u64 64),Z88⟩,⟨(R u15 Z530 15),(R u40 Z2030 40),Z3543,(R u15 Z530 15)⟩,⟨Z795,(R u109 Z2313 109),Z3900,Z795⟩,⟨Z1192,(R u117 Z2732 117),(R (R Z4112 u39 39) u103 103),Z1192⟩⟩,⟨⟨(R u1 Z195 1),Z1529,(R u61 Z3186 61),(R u1 Z195 1)⟩,⟨Z612,(R u98 Z2151 98),Z3620,Z612⟩,⟨Z917,(R u109 Z2358 109),Z3929,Z917⟩,⟨Z1274,(R u117 Z2782 117),Z4164,Z1274⟩⟩,⟨⟨Z332,(R (R Z1654 u95 95) u128 128),Z3325,Z332⟩,⟨(R Z665 u79 79),Z2223,Z3769,(R Z665 u79 79)⟩,⟨(R u86 Z1057 86),(R u127 (R u109 Z2420 109) 127),Z4019,(R u86 Z1057 86)⟩,⟨Z1381,(R u40 Z2878 40),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1827 98),Z3462,(R u65 Z441 65)⟩,⟨Z777,Z2261,Z3848,Z777⟩,⟨Z1129,(R Z2641 u123 123),Z4061,Z1129⟩,⟨Z1414,(R (R Z2964 u123 123) u125 125),Z1414,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1495 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R u65 Z115 65)⟩,⟨Z546,Z2093,Z3575,Z546⟩,⟨Z815,(R (R u109 Z2323 109) u125 125),(R (R Z3906 u39 39) u103 103),Z815⟩,⟨(R u86 Z1211 86),(R u117 Z2742 117),Z4122,(R u86 Z1211 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1536,Z3220,(R u65 Z232 65)⟩,⟨Z618,(R u98 Z2160 98),Z3706,Z618⟩,⟨Z961,(R u109 Z2363 109),Z3939,Z961⟩,⟨(R (R Z1285 u81 81) u90 90),(R u117 (R u86 Z2789 86) 117),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z374,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,Z374⟩,⟨Z692,Z2230,Z3787,Z692⟩,⟨(R u117 Z1065 117),(R (R Z2482 u104 104) u128 128),Z4035,(R u117 Z1065 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2909 u104 104) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1841 98),Z3467,(R u65 Z449 65)⟩,⟨(R u15 Z781 15),Z2267,Z3860,(R u15 Z781 15)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2647,(R (R Z4067 u39 39) u103 103),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1430,Z2978,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1499 u95 95) u125 125),(R u63 (R u61 Z3125 61) 63),(R u65 Z127 65)⟩,⟨Z558,Z2106,Z3582,Z558⟩,⟨Z819,(R (R u109 Z2328 109) u125 125),Z3915,Z819⟩,⟨(R u86 Z1222 86),(R (R u117 Z2750 117) u125 125),Z4138,(R u86 Z1222 86)⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1546 86),(R (R Z3225 u125 125) u128 128),(R u86 Z287 86)⟩,⟨(R u15 Z630 15),(R (R Z2193 u47 47) u59 59),Z3724,(R u15 Z630 15)⟩,⟨(R (R Z966 u81 81) u84 84),Z2369,(R (R Z3949 u39 39) u103 103),(R (R Z966 u81 81) u84 84)⟩,⟨(R u18 Z1303 18),(R u86 Z2799 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z403 u104 104),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3352,(R Z403 u104 104)⟩,⟨Z720,Z2252,Z3800,Z720⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2488,Z4047,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1399,(R u61 Z2918 61),Z1399,Z1399⟩⟩,⟨⟨Z486,(R u40 (R u34 Z1918 34) 40),Z3495,Z486⟩,⟨(R u15 Z785 15),Z2273,Z3868,(R u15 Z785 15)⟩,⟨(R Z1179 u95 95),Z2681,Z4076,(R Z1179 u95 95)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2994,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 Z1465 61),(R (R Z3017 u90 90) u114 114),(R u65 Z25 65)⟩,⟨(R u15 Z519 15),(R u40 Z2026 40),Z3539,(R u15 Z519 15)⟩,⟨Z792,(R u109 Z2307 109),Z3881,Z792⟩,⟨Z1189,(R u117 Z2727 117),(R (R Z4108 u39 39) u103 103),Z1189⟩⟩,⟨⟨Z172,Z1512,(R u61 Z3183 61),Z172⟩,⟨Z590,(R u34 Z2137 34),Z3617,Z590⟩,⟨(R Z825 u79 79),Z2345,Z3924,(R Z825 u79 79)⟩,⟨Z1247,(R (R (R Z2776 u22 22) u50 50) u53 53),Z4157,Z1247⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1630 u31 31) u64 64),Z3317,(R u15 Z314 15)⟩,⟨(R u109 Z654 109),(R Z2219 u123 123),Z3763,(R u109 Z654 109)⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),Z2381,Z3959,(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 (R u117 Z2847 117) 127),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1795 u97 97) u103 103),Z3445,(R u1 Z423 1)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2257,Z3829,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2620 u55 55) u59 59),Z4054,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1407,(R (R Z2959 u123 123) u125 125),Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1479,(R (R Z3094 u59 59) u64 64),(R u1 Z89 1)⟩,⟨(R u15 Z531 15),(R u40 Z2031 40),Z3560,(R u15 Z531 15)⟩,⟨Z796,(R u109 Z2315 109),Z3901,Z796⟩,⟨Z1199,(R u117 Z2736 117),(R (R Z4113 u39 39) u103 103),Z1199⟩⟩,⟨⟨(R u1 Z205 1),Z1530,(R u61 Z3187 61),(R u1 Z205 1)⟩,⟨Z614,(R u98 Z2154 98),Z3632,Z614⟩,⟨Z934,(R u109 Z2359 109),Z3931,Z934⟩,⟨Z1277,(R u117 (R u86 Z2783 86) 117),Z4165,Z1277⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1655 u95 95) u128 128),Z3327,(R (R Z348 u79 79) u103 103)⟩,⟨Z671,Z2224,Z3771,Z671⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2435,(R (R Z4022 u39 39) u103 103),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1828 98),Z3463,(R u65 Z443 65)⟩,⟨(R u15 Z778 15),Z2262,Z3849,(R u15 Z778 15)⟩,⟨Z1135,(R Z2642 u123 123),Z4062,Z1135⟩,⟨Z1418,Z2965,Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1496 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),(R u65 Z117 65)⟩,⟨Z547,(R u109 Z2096 109),Z3577,Z547⟩,⟨Z816,(R (R u109 Z2325 109) u125 125),Z3909,Z816⟩,⟨(R u86 Z1212 86),(R u117 Z2745 117),Z4123,(R u86 Z1212 86)⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1540 86),Z3222,(R u65 Z233 65)⟩,⟨(R u15 Z619 15),(R u98 Z2163 98),Z3716,(R u15 Z619 15)⟩,⟨Z962,(R u109 Z2364 109),Z3944,Z962⟩,⟨(R (R Z1286 u81 81) u90 90),Z2793,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z384,(R u98 Z1735 98),Z3337,Z384⟩,⟨Z695,Z2233,Z3789,Z695⟩,⟨(R u117 Z1069 117),(R (R Z2485 u104 104) u128 128),(R (R Z4038 u39 39) u103 103),(R u117 Z1069 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2910 u104 104) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u117 (R u109 Z1886 109) 117),Z3488,(R u65 Z450 65)⟩,⟨(R u15 Z782 15),Z2268,Z3861,(R u15 Z782 15)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2652,Z4070,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1439,(R Z2989 u50 50),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1500,(R u63 (R u61 Z3128 61) 63),(R u65 Z128 65)⟩,⟨(R Z559 u79 79),(R u109 Z2109 109),Z3613,(R Z559 u79 79)⟩,⟨Z820,Z2329,Z3916,Z820⟩,⟨(R u86 Z1223 86),(R (R u117 Z2751 117) u125 125),Z4139,(R u86 Z1223 86)⟩⟩,⟨⟨Z300,Z1606,(R (R Z3226 u125 125) u128 128),Z300⟩,⟨(R u15 Z632 15),(R (R Z2195 u47 47) u59 59),Z3756,(R u15 Z632 15)⟩,⟨(R (R Z967 u81 81) u84 84),Z2370,Z3952,(R (R Z967 u81 81) u84 84)⟩,⟨Z1341,(R u127 (R u117 Z2834 117) 127),Z1341,Z1341⟩⟩,⟨⟨(R Z405 u104 104),Z1746,Z3397,(R Z405 u104 104)⟩,⟨Z721,Z2253,Z3813,Z721⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4048,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1400,(R u61 Z2931 61),Z1400,Z1400⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1936 98),Z3496,(R (R Z510 u66 66) u90 90)⟩,⟨(R u15 Z786 15),Z2275,Z3869,(R u15 Z786 15)⟩,⟨(R Z1180 u95 95),Z2690,Z4077,(R Z1180 u95 95)⟩,⟨Z1447,Z3003,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u61 Z1466 61),Z3071,(R u65 Z28 65)⟩,⟨Z522,(R u40 Z2028 40),Z3540,Z522⟩,⟨Z793,(R u109 Z2309 109),Z3895,Z793⟩,⟨Z1190,(R u117 Z2729 117),(R (R Z4110 u39 39) u103 103),Z1190⟩⟩,⟨⟨Z185,Z1516,(R u61 Z3184 61),Z185⟩,⟨Z603,(R u98 Z2145 98),Z3618,Z603⟩,⟨(R Z827 u79 79),(R u109 Z2356 109),Z3925,(R Z827 u79 79)⟩,⟨(R Z1260 u17 17),(R (R (R Z2778 u22 22) u50 50) u53 53),Z4162,(R Z1260 u17 17)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1631 u31 31) u64 64),Z3319,(R u15 Z317 15)⟩,⟨(R u109 Z663 109),(R Z2221 u123 123),Z3764,(R u109 Z663 109)⟩,⟨(R u86 Z1051 86),(R u127 (R u109 Z2411 109) 127),Z3960,(R u86 Z1051 86)⟩,⟨Z1369,(R u127 Z2850 127),Z1369,Z1369⟩⟩,⟨⟨(R u1 Z424 1),(R u40 (R u34 Z1800 34) 40),Z3452,(R u1 Z424 1)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2258,Z3830,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2627,Z4056,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1412,(R (R Z2960 u123 123) u125 125),Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1481,(R (R Z3096 u59 59) u64 64),(R u1 Z92 1)⟩,⟨Z541,Z2064,Z3561,Z541⟩,⟨Z797,(R u109 Z2317 109),Z3902,Z797⟩,⟨Z1202,(R u117 Z2738 117),Z4115,Z1202⟩⟩,⟨⟨(R u1 Z206 1),(R u86 Z1534 86),Z3196,(R u1 Z206 1)⟩,⟨Z615,(R u98 Z2157 98),Z3639,Z615⟩,⟨Z935,(R u109 Z2361 109),Z3937,Z935⟩,⟨Z1280,(R u117 Z2787 117),Z4166,Z1280⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1656 u95 95) u128 128),Z3328,(R (R Z352 u79 79) u103 103)⟩,⟨Z679,Z2228,Z3774,Z679⟩,⟨Z1063,(R (R Z2458 u47 47) u64 64),Z4030,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2906 u104 104) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1839 98),Z3464,(R u65 Z446 65)⟩,⟨(R u15 Z779 15),Z2265,Z3854,(R u15 Z779 15)⟩,⟨(R Z1150 u31 31),(R Z2645 u123 123),Z4063,(R Z1150 u31 31)⟩,⟨Z1426,Z2966,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1497 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R u65 Z125 65)⟩,⟨Z548,(R u109 Z2102 109),Z3578,Z548⟩,⟨Z817,(R (R u109 Z2326 109) u125 125),Z3912,Z817⟩,⟨Z1216,(R (R u117 Z2747 117) u125 125),Z4135,Z1216⟩⟩,⟨⟨(R u65 Z238 65),(R u86 Z1541 86),Z3223,(R u65 Z238 65)⟩,⟨(R u15 Z620 15),Z2170,Z3719,(R u15 Z620 15)⟩,⟨Z963,(R u109 Z2365 109),Z3945,Z963⟩,⟨(R u18 Z1290 18),(R u86 Z2794 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z400,(R u98 Z1736 98),Z3339,Z400⟩,⟨Z701,Z2242,Z3791,Z701⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2486 u104 104) u128 128),Z4039,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1394,(R (R Z2911 u104 104) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z452 65),(R u117 (R u109 Z1898 109) 117),Z3489,(R u65 Z452 65)⟩,⟨(R u15 Z783 15),Z2269,Z3864,(R u15 Z783 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2673 u50 50),Z4073,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z2990 u50 50),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1501,(R u63 (R u61 Z3137 61) 63),(R u65 Z129 65)⟩,⟨(R Z560 u79 79),(R Z2114 u97 97),Z3614,(R Z560 u79 79)⟩,⟨Z821,Z2342,Z3917,Z821⟩,⟨(R u86 Z1224 86),(R (R u117 Z2752 117) u125 125),Z4140,(R u86 Z1224 86)⟩⟩,⟨⟨(R u15 Z302 15),Z1617,(R (R Z3227 u125 125) u128 128),(R u15 Z302 15)⟩,⟨(R Z643 u45 45),Z2200,Z3758,(R Z643 u45 45)⟩,⟨(R u18 Z972 18),Z2371,Z3955,(R u18 Z972 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u127 Z2837 127),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),Z1781,Z3434,(R u1 Z411 1)⟩,⟨Z722,Z2254,Z3816,Z722⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u117 Z2525 117),Z4049,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1401,Z2946,Z1401,Z1401⟩⟩,⟨⟨Z512,(R u98 Z1937 98),Z3517,Z512⟩,⟨(R u15 Z787 15),(R u109 Z2303 109),Z3870,(R u15 Z787 15)⟩,⟨(R Z1181 u95 95),(R (R Z2696 u84 84) u114 114),Z4078,(R Z1181 u95 95)⟩,⟨(R u61 Z1454 61),(R (R Z3013 u90 90) u114 114),(R u61 Z1454 61),(R u61 Z1454 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
