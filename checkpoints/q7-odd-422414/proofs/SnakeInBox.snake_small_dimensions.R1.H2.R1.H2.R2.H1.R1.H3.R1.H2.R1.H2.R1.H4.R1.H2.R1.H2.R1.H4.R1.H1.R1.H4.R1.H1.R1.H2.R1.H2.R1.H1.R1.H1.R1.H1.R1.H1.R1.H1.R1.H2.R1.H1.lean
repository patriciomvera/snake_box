import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2082628 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10200793112) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 14027399367) (lf 13429734148748914294828)) (node (node (lf 25840603750411) (lf 1335363) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622121) (lf 132505178595473) (lf 13872528070709319761976)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 2007221) (lf 53332287348821) (lf 3522863)) (node (node (lf 10805813397) (lf 136354877866086) (lf 10805813397) (lf 10805813397)) (lf 12550758555) (lf 106994141370980030466244642) (lf 3424615))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 113813212455051) (lf 13577380161132188991536)) (node (node (lf 97317584773257) (lf 16107462768) (lf 97317584773257) (lf 97317584773257)) (lf 132503030849681) (lf 102158438002440724053245970) (lf 8658034785)) (node (node (lf 101715631349911) (lf 16107044931) (lf 101715631349911) (lf 101715631349911)) (lf 101167352135846) (lf 136903761928345) (lf 3522875)) (node (lf 105563922071696) (lf 1482909) (lf 1612345848116297798) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 15369207836) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 7315628109) (lf 1666395641519816754)) (node (node (lf 5570256915) (lf 131953073193006) (lf 5570256915) (lf 5570256915)) (lf 63225610018867) (lf 5973385237) (lf 3547567)) (node (node (lf 50029859676187) (lf 126458199326806) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023577) (lf 14698569883) (lf 3342663)) (node (lf 1482925) (lf 680003) (lf 66527500755017) (lf 3539321))) (node (node (node (lf 11476885643) (lf 786462) (lf 11476885643) (lf 11476885643)) (lf 26941189316623) (lf 13893198023) (lf 16712114419)) (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 47834326425623) (lf 3490079)) (node (node (lf 120409073868947) (lf 15704342624) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 995415378645057692) (lf 3391835)) (node (lf 100616656707719) (lf 113812943986823) (lf 9150666052578913616040) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 14564335817) (lf 15906726093)) (node (node (lf 113809185431691) (lf 14362632278) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 941365585509941392) (lf 136905574121688)) (node (node (lf 118209782145171) (lf 15369502784) (lf 118209782145171) (lf 118209782145171)) (lf 31339772796951) (lf 66526426882073) (lf 3359031)) (node (node (lf 14832345229) (lf 133057014022256) (lf 14832345229) (lf 14832345229)) (lf 12953542813) (lf 1089999767986790562) (lf 3178857))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 129207314800843) (lf 132507057856689)) (node (node (lf 7674566190327676371080) (lf 100067235512366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 133605361377491) (lf 8657838145)) (node (node (lf 101715094446217) (lf 1687648) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 1794139) (lf 3473729)) (node (lf 417827) (lf 175926222979120) (lf 128108608643271) (lf 3391859))) (node (node (node (lf 2885804043) (lf 133051376877596) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 13758980237) (lf 134706483716275)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 63225610002451) (lf 16443416787) (lf 3162391)) (node (node (lf 50029859659795) (lf 136353804124246) (lf 50029859659795) (lf 50029859659795)) (lf 101717107974297) (lf 53332555817045) (lf 3342667)) (node (lf 1368103) (lf 1679561) (lf 136905372803303) (lf 3359103))) (node (node (node (lf 1155085) (lf 15704342558) (lf 1155085) (lf 1155085)) (lf 1360112928808026126) (lf 936862535504150670) (lf 16443662517)) (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 1540278906820018198) (lf 3227941)) (node (node (lf 981886983818403986) (lf 15436914790) (lf 981886983818403986) (lf 981886983818403986)) (lf 9150449853405433594024) (lf 14631485646) (lf 3244381)) (node (lf 127005875364007) (lf 127008023044231) (lf 1630361895557480490) (lf 13825605648)))) (node (node (node (node (lf 1105927) (lf 13825671192) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 15638012041) (lf 16175177901)) (node (node (lf 113811198697611) (lf 1335392) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783085) (lf 1728595) (lf 1121530463204868280)) (node (node (lf 963870386017198226) (lf 133053792796736) (lf 963870386017198226) (lf 963870386017198226)) (lf 1396146674501828630) (lf 66526963769369) (lf 3506487)) (node (lf 157232243359758) (lf 12550774941) (lf 893029) (lf 3441003))) (node (node (node (lf 84122371432583) (lf 102265050841116) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 1053962173263995018) (lf 132506990739632)) (node (node (lf 7674638256168252833928) (lf 13825851438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 1089988771796639890) (lf 3227907)) (node (node (lf 7969822190145161576596) (lf 15705161834) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 1558296054712647754) (lf 3178821)) (node (lf 1466531) (lf 1441222253865271344) (lf 127558852821158) (lf 3539315))) (node (node (node (lf 5033517067) (lf 11677319198) (lf 5033517067) (lf 5033517067)) (lf 11879686285) (lf 14832738445) (lf 134156727894194)) (node (node (lf 12013756563) (lf 119858981978166) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 14564368533) (lf 3326235)) (node (node (lf 50031738707987) (lf 126458467762266) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184567) (lf 53332555767837) (lf 3359063)) (node (lf 30239724199943) (lf 1876173) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 11677319203) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 62128917192777) (lf 9150688575524852891828)) (node (node (lf 30238650327059) (lf 15369453626) (lf 30238650327059) (lf 30238650327059)) (lf 7852204085) (lf 14564384919) (lf 3326247)) (node (node (lf 1279072873654468628) (lf 16108003440) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1531963) (lf 1585320401323098192) (lf 3440993)) (node (lf 8486285992611741450374) (lf 1035945575865442438) (lf 129207851638955) (lf 9664503824)))) (node (node (node (node (lf 4764917767) (lf 10201374744) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 58829979607051) (lf 70926084186217)) (node (node (lf 1187857) (lf 15436374118) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 50033618214931) (lf 1941725)) (node (node (lf 48932092846101) (lf 14630469699) (lf 48932092846101) (lf 48932092846101)) (lf 101717107957911) (lf 136903762043081) (lf 3391803)) (node (lf 106113677893785) (lf 1581237) (lf 1941733) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 117658213859356) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 7315497035) (lf 1990771)) (node (node (lf 1812127763) (lf 11677769774) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497287824) (lf 6241820755) (lf 3350935)) (node (node (lf 1269787) (lf 119861129461846) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 14832853203) (lf 3293509)) (node (lf 1417379) (lf 106115288670369) (lf 1908841) (lf 3252619))) (node (node (node (lf 13624254603) (lf 548894) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 114912858300559) (lf 66528306159701)) (node (node (lf 10182981059645284720658) (lf 126456051843126) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816619585683) (lf 1761367) (lf 3359007)) (node (node (lf 102814874558611) (lf 136354072559706) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 14832853197) (lf 3490135)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 136904835670185) (lf 85771570872336))) (node (node (node (lf 1171471) (lf 12482723875) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 132505178595533) (lf 70926621024313)) (node (node (lf 47832447049751) (lf 133053390143546) (lf 47832447049751) (lf 47832447049751)) (lf 16443154611) (lf 118211661586583) (lf 3408175)) (node (node (lf 10537361557) (lf 16644874360) (lf 10537361557) (lf 10537361557)) (lf 172627285327898) (lf 1859683) (lf 3162467)) (node (lf 3825606697) (lf 7047028807) (lf 1062978719843958954) (lf 131951059927056))))) (node (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 14564270279) (lf 16175177963)) (node (node (lf 25840603750407) (lf 1687587) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688745) (lf 132505178579089) (lf 136905641238745)) (node (node (lf 100615582834823) (lf 119859653066816) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 53332287348809) (lf 3162419)) (node (node (lf 10805813389) (lf 131957099724906) (lf 10805813389) (lf 10805813389)) (lf 102816283967642) (lf 133606435250403) (lf 3457383))) (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 129207314784459) (lf 13577380161132188794928)) (node (node (lf 114910844559497) (lf 16241680498) (lf 114910844559497) (lf 114910844559497)) (lf 106114751766673) (lf 102158438020455122562727954) (lf 8658034753)) (node (node (lf 119307817394327) (lf 16643981379) (lf 119307817394327) (lf 119307817394327)) (lf 101167352135830) (lf 1117012018962530504) (lf 3350935)) (node (lf 1335331) (lf 1417373) (lf 1612345848116297766) (lf 3506545))) (node (node (node (lf 1138699) (lf 126454307012636) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 14027432139) (lf 1666395641519685682)) (node (node (lf 10134659219) (lf 133052584837166) (lf 10134659219) (lf 10134659219)) (lf 63225878454323) (lf 7852499029) (lf 3383707)) (node (node (lf 32437539397651) (lf 128657222615126) (lf 32437539397651) (lf 32437539397651)) (lf 94298575369917379513745432) (lf 14698504347) (lf 3162443)) (node (lf 1876141) (lf 811075) (lf 66527500754985) (lf 3187075))) (node (node (node (lf 13624369291) (lf 827422) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 113813078204559) (lf 136905641320661)) (node (node (lf 954862087519248530) (lf 105565599039546) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061901273753084066) (lf 1540279456911474758) (lf 3522847)) (node (node (lf 120409073868939) (lf 16107044960) (lf 120409073868939) (lf 120409073868939)) (lf 136902151184537) (lf 1794263) (lf 3440987)) (node (lf 127005875314855) (lf 127008023060679) (lf 1925227) (lf 102264245534736)))) (node (node (node (node (lf 1335435) (lf 102264782405656) (lf 1335435) (lf 1335435)) (lf 12416524425) (lf 15638077641) (lf 15906726061)) (node (node (lf 96216999387271) (lf 14630469667) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 1080978823360118928) (lf 136905574121656)) (node (node (lf 118209782145159) (lf 126456722931776) (lf 118209782145159) (lf 118209782145159)) (lf 31339772698647) (lf 66526963769429) (lf 3408183)) (node (node (lf 8117288054694580748428) (lf 136355548954736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581243) (lf 1876069) (lf 3309929))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 129206509461643) (lf 132507057660081)) (node (node (lf 7674638247921714299016) (lf 102266258800686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 133605092909203) (lf 3162371)) (node (node (lf 119309428072601) (lf 1687653) (lf 119309428072601) (lf 119309428072601)) (lf 35737953558581) (lf 51133398278219) (lf 3506497)) (node (lf 811043) (lf 1441222253865271344) (lf 128108608643239) (lf 3424627))) (node (node (node (lf 5033287691) (lf 136349911810076) (lf 5033287691) (lf 5033287691)) (lf 1417387) (lf 14832771277) (lf 134706483585203)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 14295916693) (lf 3490073)) (node (node (lf 32437673615371) (lf 14630518874) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297269) (lf 53332555817037) (lf 3244369)) (node (lf 30239724216359) (lf 1745097) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 16107044894) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 1712209) (lf 134706483601589)) (node (node (lf 30238650343447) (lf 119859250413626) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 14564384979) (lf 3260709)) (node (node (lf 981886983818403978) (lf 15704342629) (lf 981886983818403978) (lf 981886983818403978)) (lf 9150449853405433594008) (lf 53332555800657) (lf 3293533)) (node (lf 127005338427527) (lf 963883583378350214) (lf 130307900334283) (lf 117657408552976)))) (node (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 8560262142083443769480) (lf 132507057627309)) (node (node (lf 113811198697607) (lf 1335397) (lf 113811198697607) (lf 113811198697607)) (lf 97318524526737) (lf 50033618231379) (lf 16443613405)) (node (node (lf 963870386017198214) (lf 136352327729216) (lf 963870386017198214) (lf 963870386017198214)) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 157232243326990) (lf 1532077) (lf 958565) (lf 3457387))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 129205167055019) (lf 1679437) (lf 132506990543024)) (node (node (lf 1204243) (lf 117659421818926) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 1089990970954113170) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 16107815024) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 1558296054712647706) (lf 3195205)) (node (lf 1859747) (lf 12953526449) (lf 1044962122311188646) (lf 3277173))) (node (node (node (lf 9597722763) (lf 12214255646) (lf 9597722763) (lf 9597722763)) (lf 15906250925) (lf 15906480269) (lf 134156727763122)) (node (node (lf 14161240211) (lf 12214599734) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 16443482325) (lf 3391773)) (node (node (lf 50031738707979) (lf 128657491050586) (lf 50031738707979) (lf 50031738707979)) (lf 101717107875993) (lf 53332555702301) (lf 3408215)) (node (lf 56628540203047) (lf 1876181) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 11678277678) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 53331750363153) (lf 2039929)) (node (node (lf 47830836371475) (lf 126456320278586) (lf 47830836371475) (lf 47830836371475)) (lf 12416622771) (lf 119311441649815) (lf 3244331)) (node (node (lf 1279072873654468620) (lf 16241279077) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 32439015923739) (lf 1585337444088905816) (lf 3490145)) (node (lf 8486322021408760414342) (lf 1646665) (lf 129758144512202) (lf 15369109520)))) (node (node (node (node (lf 9597689991) (lf 15369175064) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 12175256454401242972170) (lf 70926084186161)) (node (node (lf 88520417992841) (lf 15704342563) (lf 88520417992841) (lf 88520417992841)) (lf 132503030849705) (lf 63227757748243) (lf 16376496348)) (node (node (lf 10330573028832560988180) (lf 786499) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 101717107859607) (lf 119311441666201) (lf 3440955)) (node (lf 106113677861009) (lf 12953428125) (lf 2007269) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 119857237147676) (lf 110512261177481) (lf 110512261177481)) (lf 8633859947400709554314) (lf 6241787981) (lf 64329148555315)) (node (node (lf 3422740499) (lf 15369355310) (lf 3422740499) (lf 3422740499)) (lf 8855301943827363070096) (lf 7852433491) (lf 3449251)) (node (node (lf 17044376608787) (lf 14362083414) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 14832853195) (lf 3342661)) (node (lf 1417385) (lf 106115221553312) (lf 66528037642343) (lf 3375481))) (node (node (node (lf 10403045515) (lf 1687582) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 14027448519) (lf 66528306159669)) (node (node (lf 86321931657363) (lf 128655075131446) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 48934106587207) (lf 3408159)) (node (node (lf 120407060603027) (lf 827488) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 14832853149) (lf 3539287)) (node (lf 100617059377319) (lf 56630687883271) (lf 9150666052579048063144) (lf 9663922192))) (node (node (node (lf 17043571204107) (lf 12483584058) (lf 17043571204107) (lf 17043571204107)) (lf 1450033) (lf 114912858316945) (lf 13872528070710125199448)) (node (node (lf 47832446984199) (lf 136351925076026) (lf 47832446984199) (lf 47832446984199)) (lf 1515701) (lf 14430036119) (lf 3440943)) (node (node (lf 121506572230805) (lf 128658296356966) (lf 121506572230805) (lf 121506572230805)) (lf 1414162721943142426) (lf 63229100089443) (lf 3309923)) (node (lf 7046832169) (lf 5973352521) (lf 129207784521898) (lf 133050571571216))))) (node (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 15638012103) (lf 132507057873101)) (node (node (lf 9961448974183116652550) (lf 1687715) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 35737416622097) (lf 132505178546321) (lf 136905641107641)) (node (node (lf 118207768879239) (lf 12885688384) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 66526963769431) (lf 3277107)) (node (node (lf 14832378013) (lf 133056611369066) (lf 14832378013) (lf 14832378013)) (lf 12953542837) (lf 1053968771944571042) (lf 3506535))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 120410282221707) (lf 13577380161131920359472)) (node (node (lf 114910844690577) (lf 16643981347) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607917) (lf 133605092925651) (lf 8657969249)) (node (node (lf 119307280507017) (lf 14362984534) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 977398781112287384) (lf 3375425)) (node (lf 319523) (lf 864793395117523100) (lf 1612345848116068390) (lf 3539313))) (node (node (node (lf 1006739467) (lf 128653330300956) (lf 1006739467) (lf 1006739467)) (lf 3288702989) (lf 14832738507) (lf 1666395090623021106)) (node (node (lf 10403094675) (lf 136351119769646) (lf 10403094675) (lf 10403094675)) (lf 32439284424723) (lf 14564368595) (lf 3244303)) (node (node (lf 50031738724379) (lf 131955757547606) (lf 50031738724379) (lf 50031738724379)) (lf 94300641436780481642561560) (lf 990912328639266970) (lf 3244363)) (node (lf 1876149) (lf 630857) (lf 108807456308923179341512744) (lf 3219847))) (node (node (node (lf 13624500363) (lf 1875998) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 13893197967) (lf 136905641320629)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 1540279456911474710) (lf 3178789)) (node (node (lf 837755303000948874) (lf 16241279072) (lf 837755303000948874) (lf 837755303000948874)) (lf 136901614182553) (lf 1794255) (lf 3490139)) (node (lf 127004935774343) (lf 127008023109831) (lf 1630362445917470794) (lf 105562780467216)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 15638143177) (lf 130307900154029)) (node (node (lf 113809185431687) (lf 14631067738) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 1080978823360086160) (lf 136905573990584)) (node (node (lf 819738705199775878) (lf 128655746220096) (lf 819738705199775878) (lf 819738705199775878)) (lf 30239992635415) (lf 53332287332377) (lf 3424567)) (node (node (lf 17044242358287) (lf 136355683172466) (lf 17044242358287) (lf 17044242358287)) (lf 12550840477) (lf 827491) (lf 3342697))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 129207314768011) (lf 132506789224625)) (node (node (lf 7674638256168252850316) (lf 105564793733166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 133605361344659) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 1876174) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 51133398278171) (lf 3522881)) (node (lf 1368227) (lf 175930450911288) (lf 128108608413863) (lf 3473779))) (node (node (node (lf 2885902347) (lf 286750) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 15906513101) (lf 133605898215603)) (node (node (lf 12013723795) (lf 13825916982) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 14832836821) (lf 3277083)) (node (node (lf 50029859659787) (lf 14630559834) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719529) (lf 53332555816989) (lf 3162451)) (node (lf 56628003282983) (lf 1876169) (lf 132506789404841) (lf 3408255))) (node (node (node (lf 112709673787531) (lf 16241279006) (lf 112709673787531) (lf 112709673787531)) (lf 97318524510351) (lf 62128917192781) (lf 16712114389)) (node (node (lf 47830836387863) (lf 12483035194) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 119311441748119) (lf 3309861)) (node (node (lf 981886983751221386) (lf 15705350250) (lf 981886983751221386) (lf 981886983751221386)) (lf 9150449853405433495704) (lf 70925010313305) (lf 3318163)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 130307900334251) (lf 119856431841296)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 1663051) (lf 8855504637150434525356)) (node (node (lf 927820697673220230) (lf 1876131) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030849709) (lf 63227757764691) (lf 2007277)) (node (node (lf 963870385950048390) (lf 1687619) (lf 963870385950048390) (lf 963870385950048390)) (lf 1396146124410372118) (lf 136903762043093) (lf 3211577)) (node (lf 1288046537603203086) (lf 1532061) (lf 1876195) (lf 3539307))) (node (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 5436448843) (lf 132506722107568)) (node (node (lf 1543675923) (lf 119858445107246) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 1744981) (lf 3293443)) (node (node (lf 7969822190145161576584) (lf 16242032754) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 1558296054712582170) (lf 3227973)) (node (lf 10773348927599370633250) (lf 12953526433) (lf 127558852591782) (lf 3309941))) (node (node (node (lf 10403029131) (lf 12482723870) (lf 10403029131) (lf 10403029131)) (lf 1417357) (lf 8707854109071898132620) (lf 133605831098546)) (node (node (lf 14161436819) (lf 12214640694) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 14832803989) (lf 3490077)) (node (node (lf 85232590957988797898440714) (lf 131956025983066) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614297257) (lf 12839352759550854397980) (lf 3424599)) (node (lf 56628003266567) (lf 125358554317000) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 774704907479523466) (lf 12214255651) (lf 774704907479523466) (lf 774704907479523466)) (lf 96768768688270) (lf 62128917192721) (lf 70926621122617)) (node (node (lf 30238650327047) (lf 128655343566906) (lf 30238650327047) (lf 30238650327047)) (lf 1482931) (lf 14430134471) (lf 3309867)) (node (node (lf 10805813403) (lf 16242221170) (lf 10805813403) (lf 10805813403)) (lf 172627285393450) (lf 1585337444088905808) (lf 3514795)) (node (lf 1384489) (lf 5436416071) (lf 129758144512170) (lf 126453501706256)))) (node (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 12175328511995280900106) (lf 62129454063665)) (node (node (lf 97316510998665) (lf 15704809578) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783057) (lf 63228026183699) (lf 3129472)) (node (node (lf 119307280507029) (lf 1876035) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 136903762043033) (lf 3473723)) (node (lf 88521156264080) (lf 1581229) (lf 1892455) (lf 3375473))) (node (node (node (lf 900803498022609030) (lf 10469769244) (lf 900803498022609030) (lf 900803498022609030)) (lf 8633913990596238000266) (lf 7315529805) (lf 64329148424243)) (node (node (lf 5570224147) (lf 126455514972206) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 6241853525) (lf 3482023)) (node (node (lf 17044376608779) (lf 14362124374) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023605) (lf 121510733439179) (lf 3162439)) (node (lf 1482921) (lf 581699) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 11476787339) (lf 14362001438) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 114912858267791) (lf 13724904574675183108148)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (lf 133602945163411) (lf 48934106587159) (lf 3440927)) (node (node (lf 102814874558603) (lf 1876064) (lf 102814874558603) (lf 102814874558603)) (lf 136901614280857) (lf 14832803997) (lf 3211609)) (node (lf 96218610196615) (lf 12027736542807803314182) (lf 8855486620552901755048) (lf 9663963152))) (node (node (node (lf 25839664226315) (lf 12885426211) (lf 25839664226315) (lf 25839664226315)) (lf 35737416622125) (lf 132505178595529) (lf 13872528070710125199416)) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16443187381) (lf 972895731106496662) (lf 3457327)) (node (node (lf 10537361549) (lf 131956831289446) (lf 10537361549) (lf 10537361549)) (lf 12550824107) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 11879653543) (lf 7047094345) (lf 1941613) (lf 136349106503696))))) (node (node (node (node (node (lf 1335431) (lf 95667712540696) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 13490512009) (lf 132507057873069)) (node (node (lf 96216999387275) (lf 14362001443) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446959) (lf 1080978823360118984) (lf 136904835801273)) (node (node (lf 118209782161559) (lf 12885729344) (lf 118209782161559) (lf 118209782161559)) (lf 31339772796967) (lf 53332287348761) (lf 3309875)) (node (node (lf 14832345237) (lf 136355146301546) (lf 14832345237) (lf 14832345237)) (lf 12953542829) (lf 1089997568963535010) (lf 3539303))) (node (node (node (lf 13355835527) (lf 10469228572) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 129206375243915) (lf 132507057856721)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 133605361361107) (lf 8657969217)) (node (node (lf 101715631349909) (lf 14631419994) (lf 101715631349909) (lf 101715631349909)) (lf 100617260679318) (lf 1117012018828214424) (lf 3440961)) (node (lf 352291) (lf 1581121) (lf 1612345298024710182) (lf 3359091))) (node (node (node (lf 1812062219) (lf 131951865233436) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 15906480331) (lf 134706483716307)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (lf 63225878470707) (lf 14832804051) (lf 3277077)) (node (node (lf 32437673615379) (lf 133055269191766) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719541) (lf 1810525) (lf 3260747)) (node (lf 1026919682631073954) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 3416479))) (node (node (node (lf 7453250302387237781643) (lf 15435874334) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899384334) (lf 13893165199) (lf 16443662549)) (node (node (lf 17044108140563) (lf 13825949754) (lf 17044108140563) (lf 17044108140563)) (lf 8929061900174174208146) (lf 1540279456911376406) (lf 3195173)) (node (node (lf 981870491076804746) (lf 16643981408) (lf 981870491076804746) (lf 981870491076804746)) (lf 7084382990303170461848) (lf 1761487) (lf 3539291)) (node (lf 100617059360903) (lf 127007486173319) (lf 1630362445917470762) (lf 9664225296)))) (node (node (node (node (lf 89070240874630) (lf 10201096216) (lf 89070240874630) (lf 89070240874630)) (lf 15637749897) (lf 14564270217) (lf 16175177933)) (node (node (lf 113811198713999) (lf 786467) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 1080978823225868432) (lf 136904768684216)) (node (node (lf 963853893275631750) (lf 131954281152576) (lf 963853893275631750) (lf 963853893275631750)) (lf 1396146674501828646) (lf 53332287234073) (lf 3473719)) (node (lf 157232243359766) (lf 1532085) (lf 860261) (lf 3391851))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 981897982156300426) (lf 132506990739664)) (node (node (lf 7674638256168252850312) (lf 11677491246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 981902380739747986) (lf 3195139)) (node (node (lf 7969714099905612644488) (lf 15436726374) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 50033349713947) (lf 3547567)) (node (lf 1400995) (lf 175930450911280) (lf 127558852821190) (lf 3506547))) (node (node (node (lf 5033385995) (lf 1335326) (lf 5033385995) (lf 5033385995)) (lf 1450157) (lf 15906611405) (lf 134156727894226)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3293467)) (node (node (lf 50031738740763) (lf 15369715802) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719513) (lf 51133398229021) (lf 3227987)) (node (lf 56628540153895) (lf 1745101) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 112710479093899) (lf 16643981342) (lf 112710479093899) (lf 112710479093899)) (lf 97318524477583) (lf 53331750395921) (lf 16712114357)) (node (node (lf 47832447000599) (lf 12483076154) (lf 47832447000599) (lf 47832447000599)) (lf 3825639445) (lf 14564384967) (lf 3326245)) (node (node (lf 1286173) (lf 16107044965) (lf 1286173) (lf 1286173)) (lf 9150449853405299277976) (lf 12987084341976316444752) (lf 3375457)) (node (lf 6715398561535624495238) (lf 1035945575462789254) (lf 130307900137643) (lf 9664462864)))) (node (node (node (node (lf 4764852231) (lf 10201333784) (lf 4764852231) (lf 4764852231)) (lf 58827026571307) (lf 58829979623499) (lf 1974385)) (node (node (lf 927837190347636870) (lf 15435874339) (lf 927837190347636870) (lf 927837190347636870)) (lf 106114751783081) (lf 63228026216531) (lf 2007261)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 119311441764505) (lf 3359035)) (node (lf 88521223381137) (lf 12953493661) (lf 1908965) (lf 3244397))) (node (node (node (lf 92919001391241) (lf 13825703964) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 5570207763) (lf 11677728814) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320592) (lf 5973385299) (lf 3326211)) (node (node (lf 7969822190145161560200) (lf 16644685944) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 1558295504352788506) (lf 3260741)) (node (lf 1384611) (lf 12953460897) (lf 127008761233574) (lf 3342709))) (node (node (node (lf 11476770955) (lf 12885426206) (lf 11476770955) (lf 11476770955)) (lf 1941677) (lf 14027448523) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 15369420854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 16443416725) (lf 3522845)) (node (node (lf 85232590957989897410068490) (lf 133055537627226) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 136901614297241) (lf 14832853205) (lf 3473751)) (node (lf 56628540137479) (lf 1630279) (lf 132506789159081) (lf 83572547584016))) (node (node (node (lf 918828892453707914) (lf 12215148598) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768655502) (lf 12396716465226405969936) (lf 66528306077785)) (node (node (lf 47830836371463) (lf 131953878499386) (lf 47830836371463) (lf 47830836371463)) (lf 12148170901) (lf 14430134423) (lf 3359023)) (node (node (lf 86322065875085) (lf 16643981413) (lf 86322065875085) (lf 86322065875085)) (lf 172627285393434) (lf 1585337444088873040) (lf 3539297)) (node (lf 3825541159) (lf 5973286983) (lf 129758144315562) (lf 128652524994576)))) (node (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 129206509478091) (lf 13577380161132188991568)) (node (node (lf 114910844559501) (lf 16107044899) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607919) (lf 102157552558725185994768402) (lf 8658034801)) (node (node (lf 88520954929289) (lf 15704342595) (lf 88520954929289) (lf 88520954929289)) (lf 828762948696850582) (lf 136903762026649) (lf 3506491)) (node (lf 105563922071704) (lf 1581213) (lf 57731273482311) (lf 3457393))) (node (node (node (lf 900812294115631238) (lf 10469810204) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 5436448781) (lf 1666395641519816786)) (node (node (lf 3422773267) (lf 128654538260526) (lf 3422773267) (lf 3422773267)) (lf 32439284441139) (lf 7852466261) (lf 3514795)) (node (node (lf 32437673631771) (lf 15369683030) (lf 32437673631771) (lf 32437673631771)) (lf 35737953443865) (lf 14698569931) (lf 3211591)) (node (lf 1876137) (lf 614467) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 13624270987) (lf 14630469662) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 14027448463) (lf 13724918087123332661300)) (node (node (lf 99516339658901) (lf 133053121708086) (lf 99516339658901) (lf 99516339658901)) (lf 133603213598867) (lf 48934106488855) (lf 3473695)) (node (node (lf 120407060603019) (lf 15435874400) (lf 120407060603019) (lf 120407060603019)) (lf 106115288604825) (lf 14832738461) (lf 3359067)) (node (lf 127005338443943) (lf 127007486189767) (lf 9150634525732254580904) (lf 95667175669776))) (node (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (lf 26941189365777) (lf 114912858284177) (lf 13872528070710125068344)) (node (node (lf 100615582834835) (lf 13825998912) (lf 100615582834835) (lf 100615582834835)) (lf 1482901) (lf 1777753) (lf 3506479)) (node (node (lf 14832345243) (lf 133056342933606) (lf 14832345243) (lf 14832345243)) (lf 12550824091) (lf 106994141352965631956762658) (lf 3408231)) (node (lf 12416524455) (lf 7047159881) (lf 13429720636300764741676) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x263e3f78289116d 0x2646144828f1159 0x26443ef82870fc9 0x264e20483d49323) (w 0x1c9436cc7cb0db1 0x1bea4cbc18f132b 0x259a37dc7810f7e 0x1c924ccc95f0b76)) (q (w 0x26541d7499b8f96 0x267e0a7818e933b 0x26864ac886f11f6 0x1caa396c6c10e59) (w 0x268e37083b10d7e 0x1c9c4d2c7bf0f79 0x26a60a788ec934f 0xf524d5c5830b5d))) (q (q (w 0x1f2c37b451b8a36 0x1ef43df8770935b 0x26be33f85770f7b 0x1dba4d8c5bb0cf5) (w 0x1f2434e49b38db2 0x1f2c3e446c38d86 0x26de34e876f136b 0x1f2c38b49b98aee)) (q (w 0x21ac23a87da8e2f 0x1ce43b686ec9377 0x26fe1e389bd836a 0x169c3c1c6bd0f05) (w 0x270e0ff83229383 0x1a744dac9b50f75 0x1bda4e3c9b1138b 0xca419146f79336)))) (q (q (q (w 0x272e10185e09393 0x273623d847f07a9 0x6444e7c6c10dc5 0x274634e87d5029e) (w 0x17fc39a87b90f2d 0x8cc13c45ff878e 0x274e0e982628f2f 0x275608181e70649)) (q (w 0xec24ebc6470be5 0x153442349d9850e 0x1f4c34e49db92aa 0x1a7436087d493bb) (w 0x1b7a371c6e313bf 0x267a4f0c6fd0f42 0x3fc19149e381f2 0x279e072832293cb))) (q (q (w 0x6424f4c4750aed 0x87413249eb829e 0x6c416f800e93db 0x1b943e1870293df) (w 0xc3a166c1b5059a 0x17c2fb4703866a 0x27840c849f184ea 0x27d6075819293e7)) (q (w 0x1c924fbc2f305c1 0xeb41ba89f98e2e 0x27f6301862e93f7 0x194a4ffc51d0d1d) (w 0x180c2f94a018cc2 0xebc4ca81929407 0xe7c1ca88e2940b 0x2826444800e940f))))) (q (q (q (q (w 0x1cac505c7750ee5 0x283e15583ba941b 0x66443086a910ad 0x1aee35d870c9423) (w 0x1d7a386c9b30ae9 0x28563b78a138f96 0x1c6250bc6bf0e3d 0x286636d87198f8e)) (q (w 0x23b250bca170ec9 0x240a50dc8e30d52 0x3a50ec94b0d52 0x21fc007488d911a) (w 0x2246448800e90ff 0x1baa43dc87b001d 0x3640da86c70f36 0x1b1e3e7869c81b3))) (q (q (w 0x146a375c9df0e25 0x7a413945178a2e 0x277e50683ae8a37 0x99c37ec6bd0df9) (w 0x240b44a1f8e52 0x2254007416982d6 0x1f2c384416b87aa 0x22564d3867e8e13)) (q (w 0xdda510c7090e49 0x1afc3884a23857a 0x16642cd869a944b 0x1d563df8754944f) (w 0x28ae2738a298dba 0x1b723a8c7cb0ea1 0x32c08a4a2d8d76 0x21de43b800e945f)))) (q (q (q (w 0x2522380c6c10e01 0x28c648088cf066a 0xf52519c1e9064d 0x14144374a358ab2) (w 0x14144704a3790c2 0x1dba51cc8d3119e 0x1afc3704a3b8ea2 0x28f628e868c8d7f)) (q (w 0x259a51fc203038d 0x29064698905066a 0x6d438a87c50dcd 0x29161ab83229487) (w 0x222649f8889038d 0x1bba523c731078d 0x26f235cc1b50d72 0x1a32377c3c705de))) (q (q (w 0x199451f49bd8cc2 0x6b4346868f0b36 0x29262cd8650947f 0x17da525c23304e5) (w 0x1c643854a4d8466 0x294618a8377149f 0x17d2529c6610ca1 0x1f1c3b04a558b06)) (q (w 0x19523a9c7530ec3 0x125c2994a578b06 0x296e330868894b3 0x297634f86a71225) (w 0x297e43086a110dd 0x298634f86a512cd 0x298e48286a11225 0x298c35486a312cd)))))) (q (q (q (q (q (w 0x77c2e685b494c7 0x234c35088e094cb 0x13540c380e294cf 0x28ac0c9418785fe) (w 0x29ae42888b314d3 0x16d2536c16900cd 0x7a413c4a6f83d2 0x29ce24b895094e3)) (q (w 0x266c3e4497f92fe 0x9e253ac69d075e 0x268c0c94a778462 0x29e6439800e9347) (w 0x31426a817b01c5 0x1356442800e82f7 0x21b4442c57b10d1 0x29f62bd896094f7))) (q (q (w 0x252a17bc2f701c5 0x260253fc83d0282 0x193a540c95f0d42 0x64a541c5950b36) (w 0x7c2542c26713c2 0x80c31a41f1835a 0x18c420585de950f 0x1dd43e94a898c66)) (q (w 0x64a370c6e10fa7 0x1a844c54a8b8dc6 0x1a2a530ca6112c6 0xc8a546c5970b36) (w 0x18d2547c0ff05b2 0x1e7a548c409081a 0x14144624a938d7a 0x95c2fb4a959166)))) (q (q (q (w 0xf3c2474a978496 0x8741bc4a998796 0xdb40de836a9537 0xdb614283b086d7) (w 0x1eaa50fca1f0761 0x190438d8a9d8f7e 0x15c02e80a6953f 0x1e9e3e587a69543)) (q (w 0xdda551c7250759 0x2a961d689f993f2 0x1b94553c7c30d55 0x87c554c1b50002) (w 0x144433f4217842e 0x2aae3e387a8843f 0x38a556c27b0c65 0x103c01f4aaf89a2))) (q (q (w 0x99437b83ae9563 0x1ab435580008def 0x1ab638c877e8d57 0x1be23bfc2490479) (w 0xcd44124ab38f8e 0x8744624ab58666 0xcd44564ab791f6 0x11f41ea4ab99152)) (q (w 0x1b0636087209577 0x161a10fc339043d 0x17ea2c3c1b30b2a 0x17ea390c06100c6) (w 0xec255ec05d00be 0x180c2fa4abf866a 0x1af635e87289583 0x9e2561c6570d35))))) (q (q (q (q (w 0x1af43cf4ac58426 0x1e7e527830e8d7b 0x123a527c6030d35 0xcd442b4ac78c06) (w 0x2b2e16386449593 0xc4251ac5571469 0x1b92510c3ad1442 0x2b360da874d0f86)) (q (w 0x1e4a3d4cab30f51 0xc0434d47938f42 0x92c12782748f43 0x2b3e0fe82749567) (w 0x1e3a568c2c706ed 0x2b4e385878f8f8e 0x1852258c4c90961 0x1efc3c8462b8c56))) (q (q (w 0x103c10847918f56 0x2b5636083748f57 0x18d256bc5cb0c5d 0x1f0c3a64ad984f6) (w 0x1d0a56dc7310e9b 0x101410847438f86 0xa143fc4add880e 0xc8a4c8c9911182)) (q (w 0xce44894adf857a 0x2b8e3df878095c3 0xaea572c4cd07a9 0x8242ef4ae78382) (w 0xf52574c62f0c66 0xe92575c4cf081e 0x6ec1b74aed849e 0x2bc610e88e295df)))) (q (q (q (w 0xe92579c4c707a9 0x6ec15b4af585ea 0xbcc1b342b78572 0x1a3410685dc8573) (w 0x7fc0f84af78d12 0x2bee1938af98646 0xeea402c805001d 0x2a9c3984afd85f6)) (q (w 0xb82398c3c70002 0xb145544aa785ea 0x6dc0074aff857e 0x2c062bc8650836f) (w 0x1a2a581c2db064d 0xb6c1c14b058b72 0x2c26267869a960f 0x20e2585c6c106ed))) (q (q (w 0x1612586c939028a 0xec1ea45858b2a 0x100c1f5403b837e 0x2c464ef8572961f) (w 0x193a3d1c7750f45 0x14643444b1389a6 0x8343464b158bb2 0x1fc3f04b178d12)) (q (w 0x26cc2b94b199152 0x59258ec18f1637 0x63a0b2c0d106fe 0xb6c32a4b1f81da) (w 0x2c8e16983229643 0x19fa592ca190321 0x15ca4dac69d136a 0x1d843e64b27936e))))))) (q (q (q (q (q (q (w 0x102c20085b49653 0x2cb62c1864e9657 0x2c7c597ca1906f1 0x28b40c94b31827e) (w 0x95c0e34b338622 0x1a3458b869b05f6 0x1a8c44a83ac966b 0x17a41b98644912b)) (q (w 0x2ce61558630966f 0x15da59dc5c90c69 0x1cc259ec4e71476 0x18d259fc4990926) (w 0x1a0413d8b418b72 0x15da5a1c3410762 0x4fc0c74b459366 0x3b42838a2a968f))) (q (q (w 0x6c0204b49963e 0x9e2020c0b1015a 0x28542b94acf959e 0x1b840c84a158a66) (w 0x1c8c3a446e18d3a 0x2d2e000841d0d6e 0x107c5a6c6090be5 0x2d463d18772969f)) (q (w 0x187a5a9c2db0ca1 0x71a2dec5bd08e2 0x10ac4584b558c16 0xb825abc5830bf6) (w 0x193c32a82370cd6 0x24439858316ae 0x1bae375831096af 0x63a512ca250eb1)))) (q (q (q (w 0x180c4604b598dc6 0x28b6516831096b7 0x2bdc1798607038d 0x11a25aec68d162e) (w 0x2cf4535846b00f2 0x29ae45b85671166 0x5043bb89cf163d 0x1ac235882d0aee)) (q (w 0x22cc044806708d2 0x22dc2b288b50ace 0x27a45ad406b90a2 0x201c03587df136e) (w 0x17b45ae84ff0a3e 0x21cc331864f0ca6 0x187a5afc8b71176 0x23043b985bb0f46))) (q (q (w 0x11a423584810aee 0x1dce45b88bd0112 0x1e8e2728a290325 0x11bc2348b3f00f2) (w 0x1f7c4dc846f88d6 0x29ac1ec83db0ee6 0x17f445c8871115e 0x159445a88bd0086)) (q (w 0x22cc42880f9116e 0x2d7c4628a950ace 0x2d6a5afc8b70ace 0x22dc5af8b5b8d4a) (w 0x22a4458856707de 0x13fc4dc4b5f96ae 0x21cc331865316ba 0x2d140c74b619176))))) (q (q (q (q (w 0x22dc5b08a9516c7 0x159c459885101f2 0x22dc2348b5b08d6 0x2d5c454856707de) (w 0x2d5e5af805b0272 0x198c28a8b5d0ca5 0x2d862a68b2696bf 0x3e4515ca2b031d)) (q (w 0x2d5e5ab88b096cb 0x2d7e3318b2d16bd 0x22c25b3c237160d 0x17342d84b698ace) (w 0x199c3274b6b83c6 0x194a5b7c58316db 0xf6c2374b718cce 0x2d8c3ef846f87b2))) (q (q (w 0x201c076806b1692 0x17b45ae84ff0a3e 0x22bc331864f0ca6 0x22ec45c887310e2) (w 0x159445a88bd0086 0x15da035c8b710a2 0x1f2c1e3876f08e6 0x1a7459387c90a96)) (q (w 0x435b87230e76 0x21c445780f701e6 0x11bc5b14b499172 0x1dcc3ef8b4914d6) (w 0x17f445c8871115e 0x53c45b88bd0086 0x11be2b288b510a2 0x11ba535c2a90775)))) (q (q (q (w 0x53c03588c5152a 0x159445a8851116e 0x2d9c45588b3096a 0x11be294856880d7) (w 0x11bc45a85570a89 0x2dbc5b483ef00d6 0x3b45b1406b96ae 0x2d7427f851f100e)) (q (w 0x22ec43986630ca6 0x2b1a237c8510272 0x2a541e785fd0ee6 0x22dc235846f118a) (w 0x22c402d88b308d2 0x2dbc5b483ef00d6 0x11be5ad88b680d7 0x17ac5b6406b80d6))) (q (q (w 0x1d62035c06b0ee7 0x139c3e9c69d0fa6 0x19542f68382958f 0x1b8c4cf4b4993de) (w 0x21445adc0f916af 0x2db64598565116a 0x2d265a488ab1162 0x2dc23e6c7cd0d39)) (q (w 0x3c5b48b4901a2 0x2dc25a4c87300d6 0x11bc5a488a905ba 0x1ae439806b001e) (w 0x2d264288b571155 0x15345b8c3951059 0x2dd64db857316e7 0x22d442880ed1692)))))) (q (q (q (q (q (w 0x22dc40388b10aca 0x22cc5ae84ff0a3e 0x21cc3318b5f0ca6 0xca444a4b5d9176) (w 0xe240f088ad0642 0x19ac54b8167038e 0x17b432983830cae 0x22ec4398b2105b6)) (q (w 0xc92335c0050006 0x2dde0f08b5f86a6 0x394076880716aa 0x214445d88731692) (w 0x19ac333865305aa 0x2dd4455466b916a 0x2a5433588a916da 0x159445988b5116e))) (q (q (w 0xf1a335c8c50ace 0x19ac458473b8e76 0x11bc3b9806b16ba 0x189c344406b96de) (w 0x19ae0778b3c88df 0x2b1a3b9c7750eb1 0x8dc4f74b3d81f2 0x2d5636087d49693)) (q (w 0x1c4a5aec69d06f6 0x1a9445b47138e5e 0x2dbe27f868e96db 0x2dd62b383ef08d1) (w 0x2de602e8b490471 0xc84191802903e1 0x2df60a78b5c96f7 0x1ac5bfc60907a9)))) (q (q (q (w 0x3e40c7406b9176 0x22ec2528b7e9703 0x1db43da4b8380d6 0x2e161e3865d0e72) (w 0x19ec340846d05e2 0x1e743dd85bd0c3e 0x2a5436185bb0d4a 0x13142648af7118a)) (q (w 0x2e0c30483d5096a 0x22ec45c88af0d4a 0x22f403585fd0c72 0x81419245bd9182) (w 0x16f62de88b69707 0x2e1e3b8875509c9 0xc8a2dec6030b79 0x7fc3474b89819e))) (q (q (w 0x16c25c5c5d10b62 0x2e3e2e88b8d83c6 0x2e4633282d50ca1 0xf5426284c71669) (w 0x22ec03586090cc2 0x1cd41e34b3590e6 0x2e4e45d8b7e8e6b 0x16bc2d8802d07d5)) (q (w 0x2e5e1f385b6972b 0x272e2d789cb0b6d 0x84c455814f06f1 0xf9c42885fb1692) (w 0x1944458858308c2 0x1dd438f8b930992 0x22cc54a84e30eb2 0xf5c035849109ea))))) (q (q (q (q (w 0x16f42c18b351396 0x1594458406b9176 0x1ae45b806b116a 0x1aa230c5c90d11) (w 0x1984327406b8c06 0x1d66330869a8b7b 0x2cd610984150bed 0x2c9a5c9c14f06f5)) (q (w 0x2e6e2a38b9989fe 0x22dc330875915ee 0x17725cec8bb00d6 0xb543294b9f8406) (w 0x2db45ce4ba18cca 0x53c29a4b6d9182 0x1ce639c83c6973b 0x168432b85790c9d))) (q (q (w 0x1efc3dd87811362 0x1a7c3e487cf0f96 0xc9445447818b76 0x1f3e2a3869a8f7f) (w 0x26c4561c5471585 0x1a7c3b787bb0ade 0x91e12385fe9747 0x2de22ffc7bd0cf5)) (q (w 0x1f7c329824b011a 0x11ac23a865708d2 0xf5c3dd8ba31362 0x21cc3e487810f96) (w 0x107c34e85f70d3e 0x22f454a88b10d3e 0x22dc5b488c51182 0x1ac45d83d516da)))) (q (q (q (w 0x18bc2ea81c68f03 0x111422582f5152e 0x21cc33087590ca6 0x1e0445d83d500d6) (w 0x5045b888aa8f7b 0x11e445847c9829e 0xf5403587bd15d2 0xf1a3c0c7811176)) (q (w 0xebc45647bd95b6 0x1d963ba87648f97 0x1a723efc5570eb1 0x1f7c45a4adb96aa) (w 0xeb44cd875e8fbf 0x105445681450a6a 0xe4c54b839d1156 0x1a3441681c70652))) (q (q (w 0x13342ae82f5162e 0x22ec43987590a8e 0x1e04331865300d6 0x1aa41ce88ac8ebf) (w 0xbd445b8b17038e 0x22ec4398759099a 0x1f7a4cdc6630ca6 0x1e04035899b0ebe)) (q (w 0x22f44e388c08ebf 0x266e2ab869a8fbf 0x17d42f98065085d 0x2b6e56d837696ab) (w 0x2c9a5b6c6a1116d 0x2a545b6869b0a8e 0x1ac3af88c5116e 0x15d23afc7810cce)))))))) (q (q (q (q (q (q (q (w 0x2da43af4781936e 0x1a7459485328ebf 0xdf412582389653 0x21cc52a865500ca) (w 0x1d7c03585830be6 0x21ce2e4862e8ebf 0xc825b4c3330761 0x1a325b6c3230052)) (q (w 0x31c17b4b7186a2 0x16160d9858485ef 0x7ba173c1b105cd 0x166c33841ef835a) (w 0x16260d985888ce3 0x8e2172c1b105c9 0x6bc11e4239835e 0x8ee0d7823a847b))) (q (q (w 0xb8a0f9c1ad03e5 0x6c417042e38362 0x18562cc861485c3 0x17722edc5970bb5) (w 0x165c2f045dd8b2e 0x177e2cb85de8bc3 0x26424fbc1b113ed 0x166c5754991874e)) (q (w 0x1dfe0d7877e95d7 0x26c2112c1a70449 0x163c2e249b18d3e 0x19762c9865c8b8b) (w 0x10725bcc6a90aed 0xefc20d441d877e 0x171e2c785c68837 0xb3a32fc5930cbd)))) (q (q (q (w 0x6a416542cf8352 0x7660d281d88597 0x128a300c5910c01 0xf0424f44a38782) (w 0x12861e084a0893f 0xf72111c1a70445 0x6ac2bf43dd877a 0x15f60d5857c8aff)) (q (w 0x87a2c0c1ab0b01 0x1664315421f8d42 0x2dde0818b768c57 0x2a9a4f4c6a513d1) (w 0x6a41664aa78362 0x2d2e1df8b4a859b 0x2c4210bc1a7042d 0xf0459f4b118d52))) (q (q (w 0x19ae283866a967f 0x235ac6b50001 0x1abc00046b78d6e 0x1ac635880008d5f) (w 0x6d2000c6b30001 0x1b9c0da46b38dca 0x1b9e37481b48dcb 0xf1a0dac6ed0369)) (q (w 0x1cdc1e346e98e66 0x1bb63ea869c878f 0x1b4a34ec7d10d39 0x1dd436546d38f8e) (w 0x1b563ba86d48d97 0x1de236bc72f0dad 0x1f0c39e472f8f86 0x1b263e186c88e67))))) (q (q (q (q (w 0x1b92357c7c50d5d 0x1f1437446e58f8a 0x1cde3dc874e8dd3 0x1b9a358c7b90d61) (w 0x1ee439a46e78f72 0x1cf63cd87468e6b 0xf1a000c79b0001 0x1db436743c78f36)) (q (w 0x1d1e3b6876a8d9f 0x1ce235ac76d0d69 0x1c8c36847398eda 0x1bc639186f08da3) (w 0x3a35bc7230d6d 0x6cc00741ad835a 0x68e0d1800e8367 0x3a0d7c1af001d))) (q (q (w 0x6e400741b18362 0x1c8e440800e8373 0x3a3a7c893001d 0x2264007476b909e) (w 0x1dd6451800e8edb 0x3a3bcc8a1001d 0x229c007479b9056 0x3e44e800e8f73)) (q (w 0x71a003c007038d 0x340e3400b8016 0x71e1e1857e801b 0x16022bec3c30af9) (w 0x16340e3457f8786 0x15f62c6857c838f 0x16222bfc58d0afd 0x113431545818b2a)))) (q (q (q (w 0x18ae38c83768b13 0x6c23e1c31913ed 0x18ca3e2c00b000e 0x170c4df47c7889e) (w 0x33c57d47d18b82 0x92c11d47d5800a 0x1b0c392482b8706 0x220639683ae909f)) (q (w 0x1c1a449c6bd0c45 0x18ac36d47078d6a 0x22660a08b808c57 0x2c4a44ec60f15d1) (w 0x132432a48a1898e 0x95c30a48a38ca2 0x3dc07986b6914f 0x1d843e64b138326))) (q (q (w 0x2e9606784ae9747 0xeba5d3c0d5095d 0x213c1d848939126 0x2c9659283789753) (w 0x2eae1d889a70d01 0x2c006800714f1 0xaf4248865294f3 0xc8c0f1836e975b)) (q (w 0x50458f4baf9606 0x2c0615e8b009763 0x2ece34585ab0641 0x268a4e4c2bd1391) (w 0x7f41904bb581f2 0x2ee639683ac976f 0x2eee1eb80e509d1 0x22ec1ad836114f1)))))) (q (q (q (q (q (w 0x2efe42783ac977b 0x279a5e0c0250359 0x195c31f4bc3857a 0x2f1e39c878a978b) (w 0x2f2628480ed0f45 0x1d6a5e5c60316a9 0x93c15a4bcd9772 0x1d041ee42b58776)) (q (w 0x229c34d4bcf8d6e 0x1a6a5e8c66d114f 0x181c3184bd38cda 0x1f5606a87d497ab) (w 0x19c634d83010ce1 0x128253cc8bb14f1 0x157c1ea44a18f7a 0x1ae43cc455d8aba))) (q (q (w 0x2d7e0f18b5e8f7b 0x14da584c4cd1611 0x172c2d74b37966e 0x102c3184bd787c6) (w 0xec44564bd98c66 0x2f762c185f297b7 0x197634082f10cb9 0x2f7e33384a50c9d)) (q (w 0x194232ec65d0cf5 0x2f8e16a8be18cd2 0x15525f2c3d70b5d 0x17ca3b4c7350ed2) (w 0x2a5f3c6050846 0x11041234be9872e 0x1792123c61f0c4a 0x15ca21bc441086e)))) (q (q (q (w 0x2fae1d6861f941a 0x8e25dccbb90eed 0x10b42a24bed8496 0x10142d84bef82c6) (w 0x275c5274bf18b6e 0x11145aa49d78c06 0xb925f9c58317ba 0x63a5fac38305ea)) (q (w 0x10344fe4bf78e1a 0xb5c3284bf98812 0xb6c1904bfb8cd2 0x4dc06180e297fb) (w 0xca41d640c3826a 0x300615783ba97ff 0x89637386f30449 0x16c42d7802d03dd))) (q (q (w 0xc9417982e68dcf 0x13fc3464c03864e 0x2c9c603c329180b 0xca43454c09875a) (w 0x126c07984e89817 0x303e30285f2981b 0xf52608c5d307a9 0x16ba609c5190a2a)) (q (w 0x147c1ea4c158b9e 0xd8c1dd4c178a42 0x133422589929833 0x19bc1b28a789327) (w 0x91c2dc86890d1e 0x12f42838503100e 0x22bc45c85750aee 0x12f61b1868e848f))))) (q (q (q (q (w 0x306e337834b0d15 0x18fa5a6c4231699 0xc9a60ec6c7153a 0x16b427e4c1f85b2) (w 0x1a3c34683250992 0x1a32610c357020e 0x124427e4c238696 0x309e1aa868e984b)) (q (w 0x8143474c298ba2 0x180c615c5d50c62 0xe841d18a78985b 0x30c62a6882d185f) (w 0x2cdc110849d0d6d 0x15245b9873b1156 0x21c445788b90a96 0x16ac1924b378bd2))) (q (q (w 0x15341d1882c9867 0x30ce3438c32986b 0x1b1a61bc4ef0b5d 0x19946114c39953a) (w 0x30ee5c586e69847 0x1d6261ec4ad0ca9 0x3ac0c74c3f946a 0x310e1ab868c9883)) (q (w 0x311633282d70ca5 0x311e3ac83950ac1 0x31261ea860f0eb1 0x1942625c4a7146a) (w 0x2dea5d3c64f174e 0x8242ee4c4d85b6 0x314632b868a989f 0xf52629c60f182d)))) (q (q (q (w 0xf141ee4c55883e 0x2e435b8b4b0e82 0x14c42998019009e 0x8e21e2c4e509c6) (w 0x19b457b4741849a 0x1d0c20e4c578796 0x161c2f9441d948e 0x17542e481f08e87)) (q (w 0x1914176865e98b3 0x19b41ea4c5b8c7e 0xca41b18bda98bb 0x1dec2be8c5a97b7) (w 0xf1e1e387390f66 0x181c3d9c2a70c65 0x1a3c1ab8c3a98bf 0x2f465e883d49877))) (q (q (w 0x2f4e51a8bd307a9 0x2c4a630c507164d 0xf7209ec191027a 0x318e27284e30032) (w 0x148a1e2c4970789 0x31963018bf91612 0x1d0e20a859d0e85 0xeea607c41f181d)) (q (w 0xe6453c4c67833a 0xf2c2b04c69873a 0xa2c14686b898d7 0x170c0e785a28517) (w 0xa3631e8310839f 0x14c2636c0f90325 0x178c24b83c50e86 0xb321e2ca130ea2))))))) (q (q (q (q (q (q (w 0x1114572474385d6 0x31be2dc85b495cb 0x22b4638c329177d 0x1a34283880706c6) (w 0x11e455d4c7389fe 0x2fe458483d49577 0xf3c2914bf98c06 0x2e044544c758792)) (q (w 0x31e62e68b3898ef 0x2bca63dc2df0705 0x27143404af3888a 0x31fe0a6841c98fb) (w 0x30ea165c7050595 0x10d463f47058b92 0x15d45d185310a66 0x140c28086c30ede))) (q (q (w 0x22bc45c85e3164e 0x5c2744ba3892e 0x1cec58986b7031a 0x14cc23684190292) (w 0x1dcc3b285750a62 0x140c280876f0d7e 0x22fc59386c313ba 0x125c43888af1172)) (q (w 0x2c4e4598ba31182 0xf162b983c50edd 0x2f6c6078c5d0d19 0x17242e9827b0b0e) (w 0x15d423589fd0c66 0x22ec36187250ede 0x201c54a86031162 0x180c1e284ff0a0e)))) (q (q (q (w 0x22cc4618871115e 0x2e8e39c87b4878b 0x2aac2988c5b082e 0x15ec4ee87cd0eca) (w 0x141c4038705117a 0x141454a85030a02 0x22fc2c08b2709fe 0x230c24b8b13078a)) (q (w 0x159c45988af1172 0x22c42b288b510a2 0x2a543308c72878b 0x22c42b388b3164e) (w 0x2e5a1e2c8b7078a 0xf9c2da4b1383da 0x1f240c84b9783da 0x8e25edc07910a2))) (q (q (w 0x2dcc2f985f50856 0x22ca61dc603186a 0x272a639c8b10ace 0x318a63fc5af081a) (w 0x320652387330fa6 0x318a2ffc5ff0aed 0x1f2a641ca470e66 0x1dcc3d74c85873e)) (q (w 0xf1e1e38c83190f 0x30c2644c6570c85 0xd5c645c32503c6 0x3b407c88071152) (w 0x1dbc3a884e501ca 0x19cc1e384710aee 0x15242a588af1172 0xf1e2ce85e3092e))))) (q (q (q (q (w 0x22a434083291915 0x320c07280f907f2 0x1d444d284e509c6 0x22bc45c876f0ee2) (w 0x22a62ce85490a96 0x22a42bb84711901 0x21441e388a9918a 0x152c45788b91182)) (q (w 0x125c45b83c50a92 0x167445a88c318e6 0x320613d8c84878f 0x17343d886310e5a) (w 0x15e432b8c2f0c7e 0xf1c61d8603149e 0xf142a6882d0a8e 0x230c6398497116e))) (q (q (w 0x1ada1e3c8b1116a 0x14dc42880b9029a 0x1cec5ed8469082a 0x11ac238801907ae) (w 0x1d942bb84e509c6 0x27743b786bf0ee6 0x161c61d88c10d86 0x21c445788b9078e)) (q (w 0xf142a4854b1162 0x230c6398497116e 0x11c464143c7916a 0x27743b787730aee) (w 0x22bc45c88c10d86 0x29e460d81ee990b 0x18d431781fd04a6 0x1d543b8857708d6)))) (q (q (q (w 0x16c41eb83e709c6 0x19c2645c5c90b5e 0x30ba338c3cf0c1e 0xe7c55c85b703c6) (w 0x320c1eb83f90d02 0x1dc43a889a509c6 0x22e423585770ede 0x322c462859d115e)) (q (w 0x17346174ab99162 0x30c2645c54d105a 0x322c31a85b103fa 0x152c2ce8c851572) (w 0xf142a6882d0a92 0x230c6398497116e 0x2ae61e38581116a 0x1cec59b84190d6d))) (q (q (w 0x191400c83d90176 0x1e3c55584e509c6 0x27743e687730eca 0x22fc55c88bd0af6) (w 0x21c445788b9078e 0x22dc1e285490a96 0x22d44618c73092e 0x17441b2868e878f)) (q (w 0x15344168c2f1573 0x91a59bc8b7078a 0x2304361876f0f3a 0x22c42f18c351876) (w 0x316a123c3c5116e 0x22fc2bd87cd1556 0x2cdc45e8587048e 0x141c39c88070f6a)))))) (q (q (q (q (q (w 0x15ac2828a950a06 0x136424b83c709fe 0x22d42a5854918e6 0xf1445b88af1172) (w 0xf7c60a42479186 0x201e23589b8878f 0x91e4588565048d 0xbe42d7820314f1)) (q (w 0x195432783df17e2 0x1aa1efc5830ebe 0x1ae2c18759078e 0x1d7c2eb847d13f9) (w 0x30ec5278647185e 0x2cde2a6882d0a8e 0xf7c03584911151 0x151c45788b90b3a))) (q (q (w 0x230461a85490a96 0x22dc1e28247166e 0x16fc0ec406b9162 0x138407b85a10b4e) (w 0x7662968b81031e 0x1adc20a814d0a6d 0xf5c1ed80f308d2 0x15fc0ec84e309ca)) (q (w 0x291c5ed86f10e5e 0x15dc23584710e76 0x1dcc3b28a0b15c6 0x22e44ee86c70d7e) (w 0x18e44588871115e 0xf142a4854b048e 0x214403588bd116e 0x23042f185671166)))) (q (q (q (w 0xf1412388b5166e 0x17a2035c8b1116e 0x291c024872f038e 0x15dc07b8471167e) (w 0x282c3c78b590322 0x1f34295852d0d7e 0x22e44608c8513ba 0x91c31c8871115e)) (q (w 0x22dc1e285490a96 0x21442b388b3117e 0x3943df41c79162 0x7f4102818f1702) (w 0x322c31a8c310f92 0x1f240f18c7683b3 0x76422d85b51862 0x322c42885671166))) (q (q (w 0x11ac640863483b3 0x1b64392876f0aee 0x16740e38c8b03b2 0x22dc1e2854d105a) (w 0x1f7c46241c79162 0x22aa0ecc6570cc2 0x2dcc32887c91446 0x29e415587ca87bf)) (q (w 0x18bc31a861104f6 0x764462867b0b72 0xf7c32b86610cd2 0x1c9438c857708d6) (w 0x1b0c3e68a0b134a 0x71c2c289dd0d8e 0x22dc1e2824710a2 0x30c2035c8b500d6))))) (q (q (q (q (w 0x2a520e3c661162e 0x22d427f81c70ace 0x22dc03583c5048e 0x18741d8406b9162) (w 0x269439285770d02 0x277436386c31416 0x7662358b62838f 0x1ae458856500d5)) (q (w 0x11d44f48b510c49 0xf1624b84e4848f 0x1e8a1efc49709c5 0xde2295c0ed092e) (w 0xaf419045bf942e 0x1bc6337868c8c3b 0x31a23d1c5d518d1 0x1efe3d186350556))) (q (q (w 0x1f263088bbd0d15 0x2ef453c866f0d21 0x18bc31a86110556 0x2ce463447cb8f46) (w 0x29e4337868a8fbf 0x20b615282ab177a 0x21c634d89930d11 0x22b2454c6c106f1)) (q (w 0x1a8446286a90f7e 0x2c223dfc6a51182 0xf543d1866d0f92 0x22ec3df847908fa) (w 0x1a8446286a9115a 0x2ef23dfc6a51182 0x1e8c3ef86910c22 0x11e423e83d50cda)))) (q (q (q (w 0x231446087bf0f96 0x1aa435086a5115a 0x22dc458806b1176 0x1e8e1b0868e80d7) (w 0x18ba3dfc6b50f69 0x1f26307869b0d06 0x14ca3e5c2130bcd 0x290433e47df828a)) (q (w 0x15341ca882e9157 0xbbc05b80d8915f 0x7e412281190982 0xebc0b981710a66) (w 0x1cb436b8a13075a 0x1bba06cc7770ede 0x7e4122843f0982 0x238208cc17302e2))) (q (q (w 0x144440442ef8682 0x1bbe11983828daf 0x9d245ac5830bf5 0xd045f548b98426) (w 0x52c35b48bb8a22 0xa0435948bd828e 0x53435a48bf84fa 0x153458848c18292)) (q (w 0x285e19d83ac918b 0x2a5613e82810369 0x21da59bc2f50705 0x2d4646b800d0016) (w 0x28525b9c29f04e5 0x1c5a84bbd8a9a 0x133c262864e96a3 0x3056045827697b7))))))))) (q (q (q (q (q (q (q (q (w 0x2f6a617c23500cd 0x6840964c318b06 0x30ee14a8274986b 0x9e262dc4c5095d) (w 0x1d6a634cacf03e6 0x28ec5bc4c739102 0x31de0258b4a9477 0x1dfe13b877f04f1)) (q (w 0x9da534c0ed14d1 0x77c2d84c818542 0x2e962628ba4990b 0x1d4e29b875309c5) (w 0x17ec2fa8447085d 0x2e8e5d1865c9917 0xeea46bc8d716a1 0x27725a8c2a906be))) (q (q (w 0x16ec5d54c8d8d52 0x10440204bab850e 0x7ca020c0b1041e 0x22443b4c8f8406) (w 0x77c1394877811a 0x324e12786329923 0x99a64ac1410321 0x2b8c2d14c978392)) (q (w 0x326e3808c969933 0x32760dd82951511 0x122254dca9b11d9 0x3340d84c9f8886) (w 0x193c17c82e09943 0x8c45fa4ca38caa 0x329e0f48324994b 0x32a60d781ad04f1)))) (q (q (q (w 0x7ba655c24d0c61 0x32b62d785b70406 0xa144aa84810fd9 0x8744b04caf850e) (w 0x258c24087ee9963 0x23b2659c287050a 0xab40574cb19962 0x32de1f18cac996b)) (q (w 0x17ca3cfc79f06ed 0x16d23a0c5fb0e82 0xf942db4cb9881a 0x32f616386429977) (w 0x190a65fca8d12f1 0x1c041314cc19556 0x3316163830e9987 0x2aa25b4c28716d1))) (q (q (w 0xb9a663c3c30b1a 0x2ac3f44cc985ea 0x9401385b69997 0x333e2dc8620999b) (w 0x1872668ca9107a9 0x98c1ba8cd38392 0x259266ac7010d82 0x17242d84cd78ca6)) (q (w 0x2d062358b4099b3 0x190266dc5ad03e1 0x19845a94cdd8af6 0x33862e9862e99bf) (w 0xbd42fc837d05c1 0x338e304869b088a 0x1a6c29e837d0bf1 0x14fc1be85fa8a7b))))) (q (q (q (q (w 0x10345d3868b13ee 0x35467183d51826 0x2f6c33086510c9e 0xb8429e8c468bf3) (w 0x2f6c2fc81c50b32 0x194432780d519c6 0xe4c3e2453d8cc2 0x1a244fb82f30b2e)) (q (w 0x35429e868d162e 0x14f633086510c9e 0x17e62fa84470bf5 0x311e42d807f0fd1) (w 0x20da671c0f909c9 0x3396473885b027e 0x23dc435813f108d 0x33a6102868a99cf))) (q (q (w 0x211a675c6070be9 0x3e45994ced8282 0x188414388fe9667 0x2b5656a86ec99df) (w 0x33c611186b50de9 0x25d400580070ee9 0xa5c14887c499e7 0x2c003887a99eb)) (q (w 0x6b41394cf791e2 0x33e60058007035e 0x1a67dc8650015 0x33ec3b54cfd90ca) (w 0x16c5e04cfb99fa 0x33da5e0c27504e6 0x3467c4cf7801a 0x21940068cfa99f3)))) (q (q (q (w 0x33f6006887e99f7 0x24241138231000e 0x1c0058cfc99ff 0x40c1934cfd9212) (w 0x92c1c14d0183ce 0xbcc18b83689a07 0xf9c0174d0583fe 0x34265f883ea9a0f)) (q (w 0x16c2685c5830b6d 0x7fc1394d0d8b06 0xf5c2db4d0f840a 0x124432a89109a23) (w 0x345626384ae9a27 0x1dfa68bc2570d35 0x1a6a68cc2790456 0xf441e985990ac2))) (q (q (w 0x184464e4d1b8b36 0x347e30585f49a3b 0x7fc1384d218456 0x11d44994d23840a) (w 0x349e0d683269a4b 0x34a64ac85111029 0x20c2695c2f3064d 0x18c2696c8ed0a9a)) (q (w 0x79c1934d2f8c06 0xd6c1b080069a63 0x34d62bd88d89a67 0x2abe09a8aaf0259) (w 0xa4414b83850019 0x34e61198c8a9a6f 0x17ea69dc5071209 0x165c5ca4d3d8466)))))) (q (q (q (q (q (w 0x10343d54d3f879a 0x35061198d0e8f57 0x33346a1c1eb04ed 0x351e0ee8c149a8b) (w 0x352604580870359 0x352e011802904ed 0xc941908d4d9942 0xa6c14a8cfa9a9f)) (q (w 0x354e35488609aa3 0x2e7a6aac22b19d5 0x355e345868d081a 0x12326acc66d0d19) (w 0x9ca245c48b0792 0x8f2246c24d04a6 0x343c6adc27700ba 0x357610281ff0376))) (q (q (w 0x357e14385bb0c41 0x33ea4efc9df0aed 0x18bc31a861103fa 0x358e1808a4e9ac3) (w 0x2f626b2c5c90c61 0x21a26b3c611049e 0x1aa437b821d152e 0xe4c42a8861193e)) (q (w 0x215c3ed8285188e 0x200237bcd67073a 0x94283803f0186 0x158c559827310ba) (w 0x15d4194854d10be 0x1cb450584ff075a 0xf3c37689dd1372 0x218424481a10d52)))) (q (q (q (w 0x6ec0e086f710a2 0x209c127824b08d6 0x359c1ce88570746 0x217428285fe8def) (w 0x1a6c43786570ace 0x11e4235855717a6 0x16e443088651576 0x3645934d698c62)) (q (w 0x3662a681450aea 0x21843548d6910be 0x11ac431884d0dee 0x215c1d18827049e) (w 0x359c1ce839310aa 0x213406c46f78c22 0x217206cc6a910c6 0x16e42ff85050ac6))) (q (q (w 0x1a6c32b886f0c62 0x36442f8bd30aae 0x120c43083d50d52 0x215441388570dee) (w 0xe4c1d1824f073a 0x1844432846b1ace 0x155e3548bbe81b3 0x2a7432246f790ae)) (q (w 0x35a617d868a9acf 0x18da6b5c6a9164d 0x11ac3c04d6d840a 0x175410286349adf) (w 0x15dc23586349ae3 0x1aa41d6872b1416 0xca41b0820510ae 0x35ce27f85d50d16))))) (q (q (q (q (w 0x20046bac333177d 0x1aa4432860f182e 0x9ec3184d7790a6 0x1aa46bb884f075e) (w 0x9ec40386369aef 0x3342403c6a9075e 0x30e43204cd190ca 0xaf46bdca7b1af3)) (q (w 0x7f42d8832110ce 0x180c307858119a2 0x201a668c86d0baa 0x195c27f8cd1109e) (w 0x19b46bb86a90d0a 0x1a162ea8d730cc2 0x1a14403c38b10ad 0x2aec42d468590c2))) (q (q (w 0x1a3c33682050c6a 0x33ec2ea8685162e 0x35ea342c865071e 0x16c44298867058e) (w 0x1a3c2c081ff06aa 0x21b432b85d5185a 0x334634288550cc2 0x215c6b9c6951671)) (q (w 0x2c5c2ea8cd10d52 0x189c34d4cd190c2 0x19bc17d868c9aef 0x33466688cfb1af7) (w 0x86419f83d9137d 0x1e0c2f383ad0b42 0x2c9c21d878f0e4a 0x26e43e686c30d3a)))) (q (q (q (w 0xe6453d88570d52 0x217440084b517b6 0x183c6098c1707aa 0x2134432869b0bfa) (w 0x16e427f886310b2 0x16142e9886105d2 0x219c3418a4f10d2 0x35ac42b44b58b92)) (q (w 0x218425a85470732 0x1a1442a85d519f6 0x1bda25accd109fe 0x2184345832906c2) (w 0x1f343c785e68def 0x215c53d86a9043a 0xaac433886110a2 0x35842d885fd1aa2))) (q (q (w 0x19842c0862f0c6a 0x21544fe88690dee 0x218435489de8def 0xaac42b846b09fe) (w 0xeb24dfc6f704f6 0x15dc3bb872d1816 0xd8434549df8d52 0x19b44ef88571817)) (q (w 0x18c430783d510c2 0x11ac27f8865137e 0x1a1467d86f70812 0x35a2342c4b519a2) (w 0x12d625a86850cde 0xf52342ca7b10cd 0x304c62d46f7890a 0x277e10e85e6937f))))))) (q (q (q (q (q (q (w 0x26ae20684031355 0x2aa53dc5d10b61 0x3643194cd184f6 0x18e031816c9aa3) (w 0x15345d889b30ae1 0xd4419045718a0e 0x1aa41998ba89ac3 0x15ec4e0869c9ad3)) (q (w 0x35f620585e09383 0x35fe2828509102d 0x35fc412850712cd 0x24ec28888129aff) (w 0x360e69d89009b03 0xbe432580d505cd 0x35fc6c089489b0b 0x204428389249aff))) (q (q (w 0x361e17c83209b03 0xb9a6c4c05d04e5 0x362e1928321019a 0x363601a81050269) (w 0x9da4f8c23513e1 0xa9467d4d899b12 0x321c32242a58556 0x9da643c497078a)) (q (w 0x3a6c7c2090406 0x25b4699800b001a 0x35fa699c36106b6 0x33e26c8c4ff0d1e) (w 0x364e2ca858503be 0xf4c2cb85250d11 0x1da6cac3cd0b36 0xaa446b4d9780b2)))) (q (q (q (w 0x20435b42a38546 0xf3c2924d998e76 0x94c2c44d9b8792 0x13b62768ba48b13) (w 0x2d425cfc597173d 0x199c4cd4ba58336 0x1f1600687c49337 0x34726cec47d19c1)) (q (w 0x8ac61d4d1d8386 0x34c60858d309b3f 0x357a663c1ab198d 0x1aa41d64d5f8d3e) (w 0x12861e084a09b43 0x107262bc3d318ad 0x69c678441d877e 0x355e5468d5699e3))) (q (q (w 0x30824e3c69f138d 0x1a8445d4c218a2a 0x33be3528cee9177 0x17fa3e8c58f0fa1) (w 0x1a8c5e645ff8d42 0x2d0e3518b429b47 0x44608880050225 0x3272089c6a90cd5)) (q (w 0x24652466b8386 0x2da63538b68993b 0x2eaa416c29f1059 0x1b140424bab8d4e) (w 0x23c467b40858d62 0x32960f38c028d8b 0x18d4318844d0911 0x36962bd85a299ef))))) (q (q (q (q (w 0x165c12b8cf914f1 0x8f26d3c6350c66 0x17bc0328da9849a 0x9cc6c48da88bdf) (w 0x36ae3be857e9b53 0x2d526d6c2f50645 0x36c61e88daf8b32 0xd1c53c4db38b2a)) (q (w 0x140f84db5869a 0x16643184db785ce 0x8c1924db98b2e 0x36f6330868a9b77) (w 0x355a6dfc6611aad 0x8a40dc4dc183d2 0x370e16a82dd19fa 0x17826e2cdc10649))) (q (q (w 0xd0a6e3c5b117e2 0x22221a1c6e50e2a 0xe6467d46e5873a 0x37262b2885e8e2b) (w 0x372e2f980650471 0x92411c4dcd8bea 0x2f7652a8bdd00ca 0x362a6e7c6490d35)) (q (w 0xf6459f4dd183fa 0x24c048876a9ba7 0x1a2c17c83229bab 0x37660068ca89baf) (w 0x1c005800d0f71 0x34242db4ddb92f2 0x1a2c26785249a13 0x252c1e2893a899f)))) (q (q (q (w 0x18446a84ddd92ca 0x377e06581669aa3 0x33e2229c45300ed 0xc8a6f0c387070a) (w 0x18443194de3820e 0x379e24b863e9bcb 0x37a662681fd17f9 0x1c005800d0365)) (q (w 0xb443e24deb8b2a 0x37be00681ac9bdb 0x19f26f8c0ed0789 0x12a43274df38b76) (w 0x37d60f185868953 0x37b26fbc2a104e9 0x9e26fcc3830722 0xa41914dfb8116))) (q (q (w 0xc8a6fec2db17fa 0x37fe01481e11bda 0xf12145c28b0e75 0xe4c67d4e018a12) (w 0x19b4266868c9c07 0x1a1634286409c0b 0x1a3a6ddc0251b75 0x11a2703c40b0812)) (q (w 0x79c13c43e187c2 0x382e1278d889c13 0xc8a706c2890fb5 0x7a41904e0f8212) (w 0xc940f18dec9c23 0x78c6844e138646 0x385e16383109c2b 0x386617d8d0f1bd5)))))) (q (q (q (q (q (w 0x1a2c605835b1bd5 0xd2c1aa8dea9817 0x158c2b283ea9c37 0x387e1b3868c9c3b) (w 0x206c005800d1009 0x3a402c81b000e 0x25b4006800b000e 0xd4c0ed83249037)) (q (w 0x3400381ae9c43 0x158c2b389269c47 0x2c00384d49c4b 0x20ea713c92d001a) (w 0x6444f58e29827e 0x277c3c886409c57 0x172437347918af6 0x19043d482629c5b))) (q (q (w 0x31462dc8c508f53 0x1e0c54e85a30c82 0x1c7438d857b03a6 0x87471683750eda) (w 0x38be163830504b6 0x206c7178b7314f1 0x6bc1c586c51582 0x37ac3e28a5319e6)) (q (w 0x340058007035a 0xe641ce8673197e 0x2dcc19088d696e7 0x1f140068007035a) (w 0xe743398cbf0016 0x4fc4224b738732 0x1c641ba8377043a 0x1a2a717ce2b0db6)))) (q (q (q (w 0x2dce5b985d51ae6 0x38a26b9cc170d21 0x2b4c1874e29829e 0xb1c569c1d313be) (w 0xca41c586c51b4e 0x18a41a888d70bfa 0x17243b6857b0c4e 0x2c00680070eea)) (q (w 0x37ac2cc87c514a6 0xd6c30186111036 0x9ca6d3cb7306c2 0x6bc0d68a79105a) (w 0x1844006800b000e 0x2dcc1b0835b0b32 0x15ec569482d9b4e 0xe2c3624ad3858e))) (q (q (w 0x96c373876d15a6 0x294c3ba8da7105a 0x1f1400680071036 0x184446b8deb0016) (w 0xca42cc85fd0c06 0x2dcc1b0835106b6 0x10e425d8bc6905b 0x19041fc81fb0b8e)) (q (w 0x168c2d385e90c8a 0x15ec10e8ad304c6 0x1c3c3c987830dfa 0xb1c187870b1556) (w 0x2b0469941fb83a6 0xe2c362870b83f6 0x1c8c3b68a5319e6 0x185c0d881af0e9e))))) (q (q (q (q (w 0xd4446b83290ce6 0x2dcc1ad83611bd6 0x294c3858cf28e1f 0x185c1b889f70472) (w 0xd4446b83290ce6 0x2dcc1ad83611bd6 0xe2c478470b84b6 0x162c48e89690e16)) (q (w 0xd841ad870f000e 0xecc697470b96e6 0x294c67981fb1a66 0x25a41c586c513ee) (w 0x2c2c58597123a 0xca433986170e16 0xd846f5835111ae 0x25d2385cb7306b6))) (q (q (w 0x1a6c0fd85610952 0xe7c1d98d2f1036 0x235c19486730c2e 0x162c1e88deb06a2) (w 0xf4c2928969123a 0xd8c1e685970d12 0x342cd838b0d8a 0xd6c1b0882d0e16)) (q (w 0xd4412d8e2d16e6 0x2dcc1ad83611bd6 0xa7c6dc8cf887a7 0xd841ad83d314f2) (w 0x3ac40943d396e6 0xe741e944a981f2 0x162e350878087a7 0x1e6c448854d1119)))) (q (q (q (w 0x1c2e005800d000e 0x2c00680071121 0x20b635089b88e1f 0x24760a2814f104d) (w 0x23a2569c1411061 0x2dce405885501da 0x12a440480ed119d 0x74c075881c8953)) (q (w 0x9944f089ea978f 0x1c3e4ae870e9a67 0x2c00680070ed9 0x346794da792d2) (w 0x34ce03f8d329c63 0x2602661ccc30dd9 0x34ca719c8e103a6 0x120431a4e35843a))) (q (q (w 0x38e607c83129c6f 0x9e271dc13f1881 0x195c5804e3d83fa 0x2b8c33e87030b46) (w 0x347a381c9a50d76 0x84c1314b01845e 0x38fe12782729a3f 0x1c94720c287075d)) (q (w 0x391636c89631c87 0xc52723c3330759 0x6d205cc0b9058a 0x7de2c981f705e2) (w 0x39260808105035d 0x298a3d1c5d10f45 0x2dbc6ee4e4b8cde 0x39363b98ddc96df)))))))) (q (q (q (q (q (q (q (w 0x393e142807f1345 0x158c43080f91275 0x32f624b8cbc9ca3 0x1a22729c6571809) (w 0xaca72ac59b0b2e 0x81c1594e57840a 0x2ea272cc0ad0152 0xd947134e5b866a)) (q (w 0xb6c3294e5d86ba 0x2bbe0e08aee9cbf 0x1232730c5bf0a69 0x94c056448d83d2) (w 0x77413b4e6384b2 0x53c03f81909ccb 0x39a603f885c9ccf 0x27ba735c3411b41))) (q (q (w 0x39b66c482770116 0xc92737c42d0bf5 0x362a738c1ed0206 0x363c6e34e738c72) (w 0xcbc35c4e758b62 0x10b45044e77866e 0x39ee0e985a29cf3 0xe4c73ec38f1111)) (q (w 0x3a062b289249cff 0x9d2741c3930015 0x3a1e55e8e85846a 0x9d2744c7930bcd) (w 0x33346844e8b8122 0x2b36566849e999b 0x1dfa746ce770e75 0x52c3554e8f8126)))) (q (q (q (w 0x3a4e2e4868a9d23 0x160c53dc1df14f5 0x3a5e09f88389d2b 0x2222454c8a90dd9) (w 0x168a74cc29b052a 0x107c2fb47d18fa2 0x24e274ec6051d37 0xc245ac4e9f9d02)) (q (w 0x53c56d4ea195b6 0x12ba751c85d1272 0xc52752c6551146 0x1e445c4ea78392) (w 0x9da45cc19106f2 0x356c6484ea980f2 0x273c36088b89d57 0xde450c81949d5b))) (q (q (w 0x3ac607a86aa9d5f 0x2222759c3fb0e61 0x14ca75ac3a10746 0x17544a24eb78942) (w 0xca4518828f1b7a 0x3ae648083ad075e 0x3ae275dc5cd1a5d 0x24043548eb5109e)) (q (w 0x3af60cb893b0fd6 0x36c2da802b0229 0x13fc4a08135026e 0x225633e88950b76) (w 0x24ea75fc4751275 0x3afc312867716f2 0x26945498a0b112a 0x3ae439387290e56))))) (q (q (q (q (w 0x1fac52e89491462 0x7f410389451b7a 0xa6c10482050532 0x19de13d89011d6a) (w 0x120c09a8d4b0129 0x362455d83d50a46 0x80c6c7820f0cce 0x2f6434d8759041a)) (q (w 0x225649f86330c62 0x180c6d48d930ca1 0x2f6244ac8950d2a 0x24fc44a855d0d32) (w 0x225675a83a30742 0x16c46c485830479 0x16ec4a08c9103be 0x1c9c4d2867d0b72))) (q (q (w 0x195c4a48a31075a 0x2404353869b0eb2 0x3ae65188bbe94bb 0x36a275fc9010d4e) (w 0x36f460b82030c12 0x1a5475f8365162e 0x3ad41d1893f14ba 0x3af433b8895128a)) (q (w 0x12dc21a84a094bb 0x14cc5ce85730aea 0x3ab416287670eee 0xfcc49d814f1d46) (w 0x151c2ad855d1272 0x22544a286a714ba 0x233c474893f127a 0x240442e86770c72)))) (q (q (q (w 0x11b414546779d7a 0x29763548a74912b 0x240413d8ebd9276 0x1b6438b88b89d7f) (w 0x3ab437648b98e4a 0x3b06353813f1d5b 0x323a761cbd91469 0x112c3194c8f804a)) (q (w 0x161460b8603149e 0x198452985c90d1a 0x24fc1948a311b7a 0x3b1445c83ac9d8b) (w 0x1aa44748839027e 0x194a45cc9011276 0x3b044a24ec58a72 0x23a441c89011172))) (q (q (w 0x19de75f885d0cee 0x240445cc5571275 0x240440983331d83 0x9ca33bc677119e) (w 0x1612763c2130392 0x35d44094ec98c12 0x15343ef4ecb919e 0x3b3e75e89009d9b)) (q (w 0x24ea768c4bb0cbd 0x3d418a4ed38d52 0x1acc4a086ab03ae 0xdd410982411922) (w 0x1c4c19581470296 0x29d45df8adb0e32 0x24f448b87cd0dda 0x7d44a382c7110e)))))) (q (q (q (q (q (w 0x3afc42e8eb51da6 0x3b5647488cf1202 0x183c2ea8c170d1d 0x19dc76a4ed786ca) (w 0x217409f8ada9db3 0x3b6e4678947058e 0x240476c88391da6 0x240276cc8e90cee)) (q (w 0x17447644eb99d72 0x3546de8c170c9e 0x3ad41708365162e 0x3ae433087590742) (w 0x3ae676c893f1daa 0x4fc4808a311549 0x1d6412b8af49d93 0x3ae441c8edb1d92))) (q (q (w 0x23a476c82bd10ba 0x251a57ac9011da6 0x23a415e82c70cee 0x3b4c7654677919e) (w 0x1cc257ac90115ea 0x3d402584b7086a 0x14cc2b9857501e2 0x282c4cf89eb173a)) (q (w 0xddc38f86bf0eca 0xfcc49d814f0d52 0x245c2ad855d1272 0x2174443893f127a) (w 0x4fc4fc4eb98a8e 0x3d402286aa93f3 0x4fc5a3819101e2 0x1afc0b982450d66)))) (q (q (q (w 0xcac1bb871f0daa 0x245c1d783ad0662 0x24044678887127a 0x27e4769813f0a8e) (w 0x24044678eb91072 0x23a433b8af510ba 0x91613d8ba8808b 0x222233bc2c715b5)) (q (w 0xa4614882970732 0x34bc6ae49f9808a 0xe7c0224af5841a 0x4fc3508eac9d73) (w 0x3ae441c89491276 0x27e642e88e913f2 0x3ab275cc4750f01 0xf4c4a2893b0d4a))) (q (q (w 0x23a41cf8839027e 0x217402289f90522 0xa462a68780808b 0x64a4fcc71915a1) (w 0x52c355808301ea 0x3a8445f86bf028e 0x3a865df8a75191a 0x3a86750832b177d)) (q (w 0x9a42d3821d0afd 0x1b2407e80130032 0xafc16288bf0e5e 0x74c1878313198a) (w 0x1bb43968c0881fb 0x169c1fc85c68d93 0x2e456d45c78b46 0x2e63768713058a))))) (q (q (q (q (w 0xf52604c5b91c6d 0x3b263198a91089e 0x38da765c30b0325 0x72c1874ed3855e) (w 0x63418a4337866e 0x51c7484ed584d2 0x3ac60788eb09d23 0x86c0e881cb15fd)) (q (w 0x87456a41cb842a 0x1adc6d581ce83a3 0x3a820e7c2c515fe 0x3f41d54ad58d52) (w 0x1c043898ae31cd6 0x1aa437686c70e5a 0x2b0e3018ac281fb 0x25245188ad501f9))) (q (q (w 0x24ec443893d122e 0x74207ec8cf1202 0x14f45298943057a 0x16e42d1857915ab) (w 0x2b8c0e986610d16 0x25126d5c8cf0d8e 0xa1c2dc8ed99a5e 0x6413385a504f6)) (q (w 0x8540da86b50026 0xdd418a89430436 0x36ac4a382c703a2 0x368419483310656) (w 0x1cb4380871315c6 0x1bb436380b90e32 0x221c49e89170f9a 0x233c0e9893b0d52)))) (q (q (q (w 0x11445988e901fa 0x9741d540fd9202 0x240451888b88757 0xa1c6b289449b43) (w 0x179c13185fd04f6 0x15e42c18943043a 0x1bb43c7870115aa 0x295256ac9410f9a)) (q (w 0x84c60b89430c12 0xdd44de881303a2 0x1c641948333060e 0x233c49f87cd1172) (w 0x24ec354894115aa 0x22e647480451166 0x191256ac66d1575 0x15f4768c6411da2))) (q (q (w 0x1ae43978edb8f6e 0x1ace198832b0d66 0x85435983ab061d 0x2aac396871306ea) (w 0x7443e686ed0e32 0x24f445c8947058e 0x22cc46788e9110e 0x19cc49d86a9008a)) (q (w 0x1cbe2c1853c8d67 0x240407e86b31b41 0x1ace0c6885c81fb 0x22e641c813f10b9) (w 0x3b761bc8da1873e 0x9ec2dc85bb1db1 0x4c00c82670b4a 0x99c13d8d2e9db3))))))) (q (q (q (q (q (q (w 0x16e42dd8017128a 0x1df42bf85a30b4e 0x73c76c83131cee 0x250c76e821b042a) (w 0x74c443893d122e 0x15fe10e8edc839f 0x8541978ed91551 0xcdc18783150436)) (q (w 0x221c49e891706ea 0xb1c0e7421b83a6 0x2b8c2bf89430436 0x2e438c87010e26) (w 0x74c3e686ed0d8e 0x86e1cc86e4839f 0x24e40f284ad1cf1 0xf54444853717e2))) (q (q (w 0x22d42fc860b082a 0x3b74109837314aa 0x2f8432a88a30922 0x27743b2893f057a) (w 0x1c642bf89430b06 0x1a840e789410f9a 0x73c6d08ada839f 0x368456841cf8d42)) (q (w 0x1f3438c81cf128e 0x11445988cf11d2 0x24ec4a486a101fa 0x36ac1b0821a839f) (w 0xdce2148924866f 0x250c1098ea30bf6 0x161c16381d106ea 0x1f3438c8337128e)))) (q (q (q (w 0x251435288cf0b3a 0x1744605433787a6 0x86e1ce821b0853 0x22845e8457f8cc2) (w 0xb82372c3cb079e 0x15fc32780d50732 0x15fc5294c0b8cc2 0x3f419b89411816)) (q (w 0x23a402288b31276 0x12ec566457f839e 0x15e4320864505e2 0x3a8c29483730bf6) (w 0xc5435982670506 0x221c49e8cc50172 0x1c4c3808aab15b6 0x84c0e889430dda))) (q (q (w 0x1f3438c8375042a 0x86a05cc2c70d4a 0x8562bc86410cae 0x17d42d885fd199d) (w 0x2e40e4825d042a 0x1e744a183750426 0x1b0c0e887191556 0x15fc4a382c70f9a)) (q (w 0x233c47483371282 0x251435280451166 0x24ec07e81cf07a6 0x20c04086b4808b) (w 0x3f606a82e08173 0x18ca0e7c77d1db5 0x12a442e42158c06 0x9762668ec88437))))) (q (q (q (q (w 0x2222141c5831a11 0x222219bc34b06aa 0x1d7428943738baa 0x94c2fb45138dd2) (w 0x184c608457f8492 0x1bda309c6330c6a 0x184e30986b38906 0x3944d68c970649)) (q (w 0x1d0a374ca050e4a 0x1bde1bc8375017e 0x35323a1c0710159 0x7a465383211b12) (w 0x1df65e183768ebb 0x1c9436c8717133e 0x2bd2566c14f075e 0x36246a74af58536))) (q (q (w 0x1912608c1db1817 0x9ec53a4c978af6 0x35365f38bd2999f 0xb745488c4b095d) (w 0x19444de864f17b6 0x2822625c93f0cc2 0x53c74f4d4f81fe 0x2174354827b1d5a)) (q (w 0x24ec45988e914ba 0x7a471f4da19202 0x36f42068c4e9b57 0xbd46c54c4f937a) (w 0x93c12582729c7f 0x1774206868c9cf3 0x2222751cc1b0cde 0xbec1028ead849e)))) (q (q (q (w 0x19f456185749db3 0x1c9c39589a51416 0x34bc23585b9075a 0x25243548ed9042a) (w 0x8345c64ac38652 0x3b6642789d8971b 0x1aa41948ac3128a 0xb545bd4ac39276)) (q (w 0x2b0276dc1bd008a 0x70476d85871b96 0x180c4808ac304b6 0xa147674dcb9b42) (w 0x199c1ea84830fd6 0x6ec1d2855d149e 0x3afc10a8a8917b2 0x36843018901127e))) (q (q (w 0x1945f64dcb9b96 0x161c5608bed8be6 0x180c6d0825b1b96 0x3afe2c18be29b97) (w 0x2cd61bc8b350a69 0xebc39287171426 0x28d42ae8939161a 0x2b5a586c547127e)) (q (w 0x9ec1588b0d090a 0x162a56bc6031202 0x151c56b821508d6 0x23a40de81c11ac6) (w 0x96c480893b0d52 0x92c4444ad79b42 0x180c5ee8a551d76 0x1145618dd0961b)))))) (q (q (q (q (q (w 0x2f76756825b161a 0x92c56085ab1b15 0x2f746978ebb1112 0x1146e58ad7161a) (w 0x3684561894904b6 0x7242d24ac39202 0x25141438ebc95af 0x36844808ac3161b)) (q (w 0x2f763618e429587 0x297413e86f70759 0xc1449e888903ea 0x1b0c392821d008a) (w 0x23a435486ed0d82 0x39a43f54dcb8c72 0x9ec15389ed1ba3 0x24fc0dd86111512))) (q (q (w 0x39a647486ed0e02 0x372e0228be31b95 0x24923dec7bd0c01 0x18cc3f58ead8902) (w 0x17f453a827b050a 0x372c4a3857b13be 0x1f343c789411cd2 0x372e49d86a911d2)) (q (w 0x1c946e58e411289 0x24ec35485850d86 0x10e43004dcb9286 0xb32734c9df0bd2) (w 0x50e1ba83790286 0x50c38e87931cd1 0x1ae42bc88390f32 0x24f41748be30742)))) (q (q (q (w 0x8740228305110e 0x2ffa0a1c63911d2 0xcc3ca82110e5a 0x2cac1f5857913be) (w 0x38dc2d885b50bfa 0x17340f186310c6a 0xcc0a188888067 0x50e30b804511d2)) (q (w 0x50c3088ead0c65 0xde445c88e88287 0x1b045b588e91d6a 0x1fac0a185810dda) (w 0x9ec142828104fa 0x24ec35480451d7a 0x372c4748943043a 0xb361438a5c8287))) (q (q (w 0x251245cc41508d1 0x24045618143059a 0x2ee20a1cda11276 0x153434685750652) (w 0x3ad449c866d1072 0x17545fc8bd307aa 0x2f643f5846b0906 0x9ec14282151a5e)) (q (w 0x1aa449f860314ba 0xaf419489fa9587 0x1144748a531896 0x10e43cc860093f7) (w 0xb0c4ef85e90d72 0x15ec3e681d10f1e 0x221c49e89fb128e 0x9ec474821d0c2e))))) (q (q (q (q (w 0x161453a827d0502 0x1aa44a08ac31286 0x24fc55d89248587 0x180c4fe88710cda) (w 0x180616185c9127e 0x1fac30880331111 0x29d413d82851aca 0x1142e48c1b11d2)) (q (w 0x1aa416186011286 0x24040a18b0d1276 0x148434740339b42 0x17a20a1c3570b9e) (w 0x15ec161c7cd0f1e 0x1e6627f89bc8c03 0xbd44fdc2fb0641 0x2c3610686309587))) (q (q (w 0x362a595c2dd1879 0x7246c54bb983b6 0x312e1278e58987b 0x338a167c707059d) (w 0xe4446b47078a5a 0x159449b4da1871a 0x2afa734c9591b97 0x31b442d4ead850a)) (q (w 0x3af639286d91d6b 0xa1419a807f1769 0x3b3e24b8642976b 0x2e0276dc0e50789) (w 0x2c6934edd8d7e 0x349e6f6800d000e 0x15cc76fc505126d 0x3b8e2e68e369dc3)))) (q (q (q (w 0x2332384c7091545 0x22647344ee58aca 0x27864f082689cd3 0x24c13b4ee78326) (w 0x235c2ea88dc9dd3 0x3bb677288d09dd7 0x3bbe1de83c109d1 0x724130827700d5)) (q (w 0xb3a778c27b00f2 0x1fb2167c1a9017e 0x3bce03f8c470aca 0x11a26a1c0931a85) (w 0x28b45c04ef587ae 0x2445674a2d81f2 0x3be603f8a049def 0x2a52306c60d0bed))) (q (q (w 0x273c5c04efb8656 0x37ee1198dfa9dfb 0x1a3a77fcc170d19 0x93c6b24f018bb2) (w 0xa646a34f0384ae 0x1a3454e8c889a8f 0x285429984ff0ec6 0x1341344c89892e)) (q (w 0x5046444f058392 0x3c1e04982789913 0x2a742728e530c85 0x277436383290ee6) (w 0xa1477c4e538dd6 0x3c261428a749df3 0x16c2753c2bd1d4d 0x1f62785ce930c92)))))))))) (q (q (q (q (w 0x3c3644c8c6d00fe 0x23442b989b31929 0x3c3e51c882f1632 0x1fa2788c411007d) (w 0x32244c44d259a4a 0x50458e4f13908e 0x3c2e2e48f0a963b 0x325278ac5d10e1d)) (q (w 0x330436d4f178dc6 0x16d2660cc95092e 0x3bc46364f198ba2 0x14142b289589e37) (w 0x1492770c5731dc2 0x1a2c2668f1d881a 0x14943474f1f8d1a 0x175415686349e43))) (q (q (w 0xa4c13a4f238902 0x2022793c2271e4b 0x2032177cab505de 0x200255acab515c2) (w 0x2b8626c84a901de 0x9da675c22f19d5 0x9da794c29903b6 0x2552795c1db1706)) (q (w 0x3cbe0358f2d97ba 0x394a711c00b1c45 0xd743464f31892e 0x3340994f338cde) (w 0x26f433682e505ee 0x3ccc01b8365162e 0x3cde1c987c49e6b 0x3ccc1ca81a11e6a)))) (w 0x20ba79cc4ff1caa 0x19845d34f3b96c2 0x3ccc79a87c49e7b 0x1e6b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(25,117660630597718),(29,954875282531164297),(32,70427603630808318149271692),(34,117660227911766),(49,981896331680506002),(53,1425454),(66,163421989087055435124835434502),(92,122406174417886809864421391),(97,534854176828936409132123234440),(108,132505178316830),(126,950361788171845811),(136,117659959230615),(137,29319661219450040407744537),(140,3166841946426044148032764345832170247262806042),(158,1012721393541574235948121825294),(161,1121523314298642585),(178,98416760938634),(180,119859250954395),(181,7822338331537795268742),(189,121508115734677),(195,14832279698),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(227,38690090848694061415014456),(229,2028404386284037923464322595741730),(231,1010270902122921207444747485234),(232,576519580135342127),(236,63171096878244788470759446),(247,819750800968704134),(248,1035923583082487942),(249,1035927981128999046),(251,14905496164052754554914),(253,163354646046384696539016463816118745096239),(266,132506923434160),(267,2170465435547780508135207559380998),(269,963870386016665623),(271,13872496542762679066649),(273,10994520702001000833034),(274,2150183021712667094620374800023562),(284,837765199746654346),(285,1053937981860438154),(286,1053944578930204810),(290,97315369525304),(291,38689795660256485415714833),(302,8892357585753643548848),(321,73450914551752541345202310),(325,18777373889419200718953653516160606242),(326,93696068076206599713513494),(328,576514084724932637),(337,7121262966551994310710),(338,1085473625149415454),(346,72542670448848202592682128),(347,1080969475564880016),(348,7084382990303103352984),(353,576519582752784426),(357,14757656497436332810258),(358,62128917061679),(359,282270278373146871828672757766),(368,837769598330101906),(369,1089973376620331187),(370,1089971177462849682),(371,1089973376486105234),(375,1116992773347090489),(379,116560246309013),(411,9187442420744721891414),(417,2028399433919380983149711151349784),(437,1116998273120780440),(438,11806492703664302841873),(441,75264524651110567131840598),(469,96718788228417968880836647),(482,12618090910408166268950),(483,1121523315976560841),(489,16712081601),(494,1468229558448218118),(495,12618090910408166268998),(496,7674777890850203615367),(525,1486237360156401674),(526,32040223946946570214768650),(532,75264635322574957832405161),(539,1630361895557636173),(553,1067447680156934282),(560,1121530463808970968),(567,9187577559523492823249),(581,131955422773392),(582,1067480117562171565),(591,12470404365078758055954),(592,282280555275775397087943393298),(593,12470512453668838203410),(596,963870386016215063),(600,1103514963975757970),(602,136905372303390),(606,1121523865061171353),(615,75264192537659647664259224),(618,113259496685702),(630,119861331779735),(649,2434136767347830231678982132613144),(651,1026940026482163865),(653,1040432131049119914),(661,34759975017706601956188174),(670,1121529913650462902),(683,6510092344),(686,125359158263965),(696,29319808824933322751975449),(702,194620672491619),(703,129206173704365),(704,16242262243),(706,15705358563),(707,16242229475),(708,130307833077937),(709,66526963794000),(734,136905506963666),(735,190769227186202),(738,13282160193960348811304),(739,891425031574052344718489354278),(749,1117024664621465768),(750,1080992019110232232),(751,1117020816129196200),(752,1117024664621220008),(759,130305752514731),(764,129207784546474),(767,4464634540575601393744),(768,4722884455657577725994),(774,1058458625931321514),(777,75264524628591469214933137),(778,1080994218401956012),(782,101167352037427),(783,1445725855640420440),(789,157783878418458),(814,931043344366741608341088960596),(815,1675405039931916340),(821,9150670557827942441133),(824,1117025764669882573),(827,576523978181894170),(834,916148777717380206680179359774),(846,3473536),(853,14351864145614343323654),(854,2941243),(855,14499438098204019736582),(856,14647012050793696149510),(857,1085492868750647441),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,3023169),(863,3514655),(864,3547451),(865,3383424),(866,837768498281513018),(867,3440768),(868,9187577497391689596993),(869,3514649),(871,3318043),(872,3350811),(873,3416349),(874,3514653),(875,6715299456500600873014),(876,3383583),(880,70370824765454),(881,2351232),(882,75264598469623057699586261),(883,8560329705972183711912),(884,6511109100019722132640752141066254),(885,576491542320398358),(886,3539072),(887,1058448728716075162),(888,136903694680245),(891,6368958896100904042723409526079528),(893,2941231),(894,3481903),(896,3547439),(897,69955552220664109067963232467118645286),(898,75264524642109967362801817),(899,846779097754209934174106935323),(900,170982648586296),(901,68916815309192502525001821),(902,1292603468309823568),(903,98967590600800),(905,3547447),(906,106114416181278),(907,3383611),(908,3416379),(912,129207784136843),(913,80273610948675),(918,3547457),(919,1121529913650503862),(920,2028448957264014187361744988487686),(921,3187015),(922,14647165200672710262850),(923,3252563),(924,14942313105852063088706),(925,15052993570294320398402),(926,3285323),(928,8670987639222433071242),(929,62870636653085369849487502),(931,3318109),(934,3187027),(935,80273610948709),(936,3383639),(937,27506309415048039130251290),(938,3449175),(940,136905507045596),(942,1040432681274704047),(943,8966176081197418266670),(944,3416411),(946,3514715),(948,247616118703174372530829410332),(949,80273610948638),(950,1035908187906162790),(953,3514711),(954,1089951383434608754),(956,1080944184179867760),(958,11585384041230308163607),(959,8633913992245169733770),(960,70375254491216),(961,3481959),(967,3416427),(968,287236849716500806075570077743),(969,3481963),(971,1058448728514674830),(972,136905506619481),(973,702641815480746012),(975,2176968032516785356826),(976,15839494325),(977,1121523315305357481),(979,3383667),(980,287236849347309189185243791398),(981,8006792252681929171110),(985,1085497266528428177),(988,1116972981198831736),(990,277331515718200797126260490274),(991,13761568335255637671942),(993,837771247530205330),(994,1026919683100868776),(995,1085489020191482032),(996,9187564037178396377293),(997,1630397080600928354),(998,3408000),(999,16376496221),(1000,487304456093550977346198510397108112375842),(1001,2809984),(1002,1035943925054292115),(1007,12765561280206010277917),(1026,810742502202212376),(1027,12549881886),(1037,1053941280395296874),(1045,8633918497494601515146),(1046,66526963761232),(1063,2629760),(1080,9187577556774378307793),(1081,1121528814205984976),(1083,7637771781922016583734),(1085,837749804301860922),(1087,864771402066083904),(1088,238052857880624),(1090,1053905541636317214),(1092,963869287847886934),(1094,981864992377716826),(1096,80273610948704),(1097,4722875449006535221296),(1098,153824247165813226898073070772647151149090),(1100,10551947485560401289245),(1102,74962293182703809416765640),(1104,133605831188693),(1105,133605831123122),(1107,1099010266179010764),(1108,70372703944730),(1109,7626800087267668160892827654226016),(1111,6899901992032109551670),(1114,1094503917571096746),(1116,936862535235256395),(1117,544988887400325145),(1118,123615100291544634567647238),(1119,117269494144196338226946082),(1120,122407096840658888262115334),(1122,3579078226248617820189),(1131,819754099772031030),(1166,85768014356507),(1215,8929260079443331440723),(1223,783705507583754289),(1224,1080959577744744497),(1225,125359158403281),(1226,2629919),(1227,176473696845846),(1228,1117019159009239136),(1229,133606502260949),(1230,157788509052976),(1231,1288079525166702614),(1232,10552654622728702066710),(1233,38688024556625685324677134),(1234,3449209),(1235,3088705),(1236,837722313356206107),(1237,1094503917571219657),(1238,3383599),(1239,38690090862204860297248824),(1240,13872496542763753201752),(1241,2892063),(1242,576527280542253112),(1243,2891904),(1244,70375254458448),(1245,1080943081916342302),(1246,136905506881720),(1247,75264044968212307621019794),(1248,4722884455657577693222),(1249,824256599686439062),(1250,3088512),(1251,544999334170386520),(1252,100615380738099),(1253,74962256293719262832951494),(1254,1026937277300465809),(1255,3547423),(1256,576510784042164238),(1257,11142297321521979711530),(1258,828762948495417479),(1259,8966203116540420317386),(1260,11806492730053185962031),(1261,8855419025868775497821),(1262,3506304),(1263,13355929156955920621615),(1264,1292558934397468686),(1265,10551947485560669921311),(1266,828762948696744083),(1267,101167352135703),(1268,1585329197751664657),(1269,1288079525166702606),(1270,11142315338119512449038),(1271,1094477525801844870),(1272,1062978716488294539),(1273,166578092195854),(1274,1288059732078305294),(1275,837771247731761298),(1276,1878064270491967514),(1277,100617462104230),(1278,132506923630800),(1279,1121523864993988761),(1280,136905506832562),(1281,132506923581642),(1282,4722659243235783917582),(1283,10536615994),(1284,963850593868234838),(1285,3514721),(1286,2892097),(1287,1085473625417785504),(1288,725165861938143262),(1289,3383643),(1290,38689205310399632647012378),(1291,1441222253865246745),(1292,2580767),(1293,105565599572026),(1294,119859653386330),(1295,38688024556625686398550030),(1296,4722659247635441270806),(1297,172635338530842),(1298,2810167),(1299,1876188),(1300,2810143),(1301,3247018808625449877526),(1302,3209985700644520189978),(1303,963870386218524806),(1304,9150548936445525671993),(1305,1040432131183337622),(1306,125359158419656),(1307,136345415245854),(1308,1117010367546597430),(1309,1544788004408262721),(1310,1121530462063755417),(1311,9187573042176412975271),(1312,1116998272918749241),(1313,11548112178695171801122),(1314,1121496924475826326),(1315,14315123807345938333762),(1316,133606032556210),(1317,1058448728581857446),(1318,1062978718233223343),(1319,134156593750236),(1320,2176963526167573512214),(1321,136905506963634),(1322,1094504467595583658),(1323,1094503917571162290),(1324,12765664863547799822362),(1325,136905507012824),(1326,6510092336),(1327,16644055070),(1328,16644964481),(1329,16644571265),(1330,1085494517078286505),(1331,136351656714294),(1332,3247018808625449869326),(1333,869295894494970001),(1334,539802914745270831757384581259),(1335,1044962120432017583),(1336,1040432130981970062),(1337,8486484121853924925523),(1338,8590467120),(1339,842269348726947979),(1340,810743601982406702),(1341,1121523315976298665),(1342,1053905541636317280),(1343,981870487116439579),(1344,136354877939814),(1345,16309330130),(1346,1771099121151404851214),(1347,1085481871218122919),(1348,74962293209726508034556072),(1349,70370824732686),(1350,16711983288),(1351,842274297670213779),(1352,132505715417264),(1353,3481969),(1354,122105197422654854925770786),(1355,15772237997),(1356,131955691233424),(1357,11585393006650604249114),(1358,3449203),(1359,1418697662014439474),(1360,6494024117452704669832),(1361,226507985788984),(1362,4722659249284775821338),(1363,102266796662930),(1364,2028404384168011861222355525255174),(1365,3416435),(1366,132506990542897),(1367,455616342022563348727372857480),(1368,977373487780929670),(1369,11745468558),(1370,1116998270905163831),(1371,9150422825756194070571),(1372,1121523315305160857),(1373,1085492868750647503),(1374,129207784038539),(1375,11806492734451232464944),(1376,132506923581610),(1377,12282405030),(1378,96218408665131),(1379,576509136654090262),(1380,864757652734271518),(1381,13651108582383788974135),(1382,455617247536043656621444169759),(1383,96218677321870),(1384,1414193508872806426),(1385,6862891406993494630427),(1386,9187582063122516156623),(1387,1612380482799722566),(1388,132506722107441),(1389,70372704010266),(1390,7416487435123968778406),(1391,101167351906355),(1392,819738700904062999),(1393,3449191),(1394,1026942225639629000),(1395,8855301946026721869968),(1396,74962293209726508034818248),(1397,134704738697353),(1398,864793395117564060),(1399,1116998273120706712),(1400,7084387452663326171179),(1401,1026942225236975816),(1402,1085469777194246313),(1403,75264635363109006095352008),(1404,69519986937908557633470598),(1405,8486326530506415587462),(1406,106115020226720),(1407,16616688732438838669006218255830958086),(1408,129207784399021),(1409,1094477526070509718),(1410,136905573728361),(1411,1094477526070542490),(1412,15839469781),(1413,238048227246106),(1414,1085497264984948905),(1415,977398780709625990),(1416,436899747295928368),(1417,1040455772629557383),(1418,1121530462063894697),(1419,136905573990569),(1420,6715398548333900587023),(1421,1292603468309823576),(1422,316941969902793790640902873110),(1423,1288077324264357913),(1424,1094498968359362743),(1425,828762948898046099),(1426,265735469839630350),(1427,70375254491224),(1428,576511335945879578),(1429,1094498968963309715),(1430,1099011915513651410),(1431,157783878352922),(1432,3209999204295301636121),(1433,3209985700644520189966),(1434,856749416570244497907391094810),(1435,102816485294234),(1436,1085497268139204777),(1437,1121528813870252208),(1438,4722762847470307696671),(1439,2028466291749516060052333485178886),(1440,132502963167313),(1441,931027632500442595834974445593),(1442,1292603468309790800),(1443,1288061931101593622),(1444,8966176068551625236614),(1445,32039338462675541940060166),(1446,129207784661197),(1447,129207784562893),(1448,869287647553724561),(1449,1099011914909311159),(1450,8707921672962785788108),(1451,576510784042164246),(1452,70370824765462),(1453,4722776358268451610655),(1454,576493191252230170),(1455,1040432130579177622),(1456,576514084724998173),(1457,38689205292379182997913622),(1458,3247018808627060531226),(1459,8966176068551893532811),(1460,11806425149669825175577),(1461,1085494518957400233),(1462,101167352135815),(1463,6937200651737007762204504865112086),(1464,1121530462130938039),(1465,963872585039691799),(1466,69520909405732027682111622),(1467,100616656593031),(1468,1585320401054597185),(1469,8486331036855090659496),(1470,4722776342874684735519),(1471,1067482319605629128),(1472,1288077325875011610),(1473,824256049930616982),(1474,289712427268365160154757873716),(1475,1589819052812550166),(1476,950360688727310483),(1477,1121523315976634537),(1478,1040455771153162409),(1479,1121523315976364201),(1480,1121529913046130869),(1481,11584965138294637936671),(1482,8560329705974331457736),(1483,1044962121035997319),(1484,119305602343004),(1485,121510598541409),(1486,12765561280205473407007),(1487,1080992019110232231),(1488,1121529911972389045),(1489,511805949951477851509452113648690531991618),(1490,106114214731921),(1491,9003105606939157643476),(1492,70373106712624),(1493,36574175471422335386845231),(1494,134156726722611),(1495,41210997066852412905024768521708699798),(1496,10551947485558790660121),(1497,75264635322574957228515506),(1498,316949223273126925947675861009),(1499,828762948696940713),(1500,73146875104243433854066857),(1501,1540340484101824594),(1502,38689205305894383349112858),(1503,8590467128),(1504,792729753094414482),(1505,101167351095319),(1506,1666466560019808338),(1507,69518842685763405895426071),(1508,4464503924087350042638),(1509,8892389113699881304268),(1510,188574834630712),(1511,252561531298705554139634548742),(1512,75264487762133718606119112),(1513,9187541523578440220872),(1514,1085496718383251629),(1515,1085494518957662409),(1516,132506990485680),(1517,133605831155925),(1518,70376328011823),(1519,133605831139541),(1520,133605830860978),(1521,133605830877365),(1522,127558852821063),(1523,1085496717980950733),(1524,8412584586908913606795),(1525,4722803382616941142072),(1526,8707921672960638042283),(1527,8670960626972128403595),(1528,127008761258150),(1529,73450951463264434129682638),(1530,8929066404872709161106),(1531,38689205310393581507395606),(1532,1085496718115152076),(1533,133605830910133),(1534,1094477526137757862),(1535,175934276632641),(1536,1085473625417711761),(1537,8929061901822569136274),(1538,136905573728345),(1539,136905572950073),(1540,1085481321462112361),(1541,828762948562706598),(1542,12618090908207934595091),(1543,1085496717980852429),(1544,828762948562706601),(1545,1121521666105204940),(1546,792729752825897095),(1547,1121521666105114777),(1548,1121502421899804825),(1549,136904768413877),(1550,576524531696156754),(1551,842273746773524627),(1552,9187518998433074962585),(1553,1121529912375042229),(1554,972895730300797011),(1555,1121523865061089449),(1556,1121523315305275561),(1557,1121528814205862057),(1558,1121528814138753193),(1559,71031845175179849388621963),(1560,1094503917571219669),(1561,75264229494205337832972438),(1562,475424591429361582716973351048),(1563,1044962122311344343),(1564,3039360),(1565,1085463729074946190),(1566,8929061902373466046503),(1567,9187573053174482428104),(1568,1288059732078313497),(1569,1121530462130856089),(1570,1121529911972421813),(1571,113259361722383),(1572,75264598474123358255087816),(1573,4868293345967713892560297736126604),(1574,73450729886136926427529384),(1575,9187573055373639614641),(1576,136901546647657),(1577,9187564046524983484569),(1578,8670996651920655474888),(1579,1121528264047395029),(1580,9187564044322335940742),(1581,981904030141407378),(1582,1121531012692148424),(1583,1085496716772614289),(1584,576514084792098841),(1585,103375185313602399407587400),(1586,1117025214511390934),(1587,7121271971550816567440),(1588,8486322025257252274310),(1589,995415378108162204),(1590,1288077325875011598),(1591,127006881923177),(1592,12416188481),(1593,188574834630704),(1594,136354006221005),(1595,32039338462675541940101126),(1596,1085497268072095913),(1597,1094477525197996179),(1598,576527279736946744),(1599,74962256293719262833090758),(1600,1085463728604979342),(1601,56826565873199333472240387547522990146),(1602,1044962122311000233),(1603,34760233285634986286137366),(1604,338951812293590947470893084732620796059677),(1605,8670987648019868237962),(1606,28723388481),(1607,1049465169229701263),(1608,1040428282691272873),(1609,132506990543021),(1610,1288079523287638030),(1611,13651108587333000773682),(1612,1896072624640639014),(1613,1950150451093954574),(1614,8929066404873044705419),(1615,941365585442832528),(1616,98416425255046),(1617,8966135548799832473746),(1618,73146875099735434166681735),(1619,1040432681274695830),(1620,788210208669253766),(1621,1085495065357689003),(1622,8523413684433464967302),(1623,65894168840314705865482287),(1624,1053944573828915243),(1625,7711671320714378879023),(1626,72845455238512378637303944),(1627,69823804979450584575099014),(1628,1040450824424702118),(1629,1040455773166624934),(1630,111829918476942290041921591),(1631,15369437304),(1632,287236849089221406437960556558),(1633,576487143736950822),(1634,11437499272096421175334),(1635,29922832695026112912244742),(1636,133053390676114),(1637,62871743471230694559121424),(1638,8523413693231168536719),(1639,11879317569),(1640,7674498634683864121393),(1641,101167351095335),(1642,130873009199293903900368938),(1643,1098993769745629280),(1644,1121528813870399654),(1645,8597079050343285055622),(1646,13651113095330943262770),(1647,1121529913046163639),(1648,1121528814205796553),(1649,12617969311018801094687),(1650,113262181187611),(1651,1080966175620202523),(1652,1121530463204548777),(1653,1085496717980688557),(1654,8855139778501212889115),(1655,911186135677808726171221499951),(1656,163425616307353245215308726278),(1657,8929034874177625145458),(1658,68915892971992665942253714),(1659,8892375591904674709648),(1660,8412526042313250930856),(1661,98967590600734),(1662,864790096045736000),(1663,58035339234529919429312576),(1664,824256600088977543),(1665,102816283992218),(1666,1116998273120755879),(1667,69823103782471361639809159),(1668,8523413693231168536710),(1669,1094503917571063974),(1670,1094503917638443174),(1671,101716571013289),(1672,127008760971335),(1673,8338793110309358428224),(1674,995415378779332754),(1675,16376365229),(1676,6862977020473640075402),(1677,15369715868),(1678,1117025214175502509),(1679,1360181098931675174),(1680,129207784300717),(1681,833262149740863630),(1682,1080977169931051089),(1683,68915671624575129729958038),(1684,9150566928848098377817),(1685,833266548525547670),(1686,837755298839748666),(1687,132506923630768),(1688,968374537145409671),(1689,27505239328232134907518993),(1690,8486321992267675230262),(1691,8412584595155854942355),(1692,71032730812578761746538634),(1693,864740062561566745),(1694,1058470170803527855),(1695,1040457423172321486),(1696,1058448729185837225),(1697,1040445325188653191),(1698,1040455770549117063),(1699,96218610016391),(1700,788221753809838223),(1701,96768768532615),(1702,616566986052672832370374303944),(1703,64684283546847403920375894),(1704,132502963724318),(1705,8657575966),(1706,1085496717980590253),(1707,9187577558973266985127),(1708,136903694917816),(1709,70729023428980979902275750),(1710,1053944579802652841),(1711,111225640025577860217970735),(1712,1121502422369714342),(1713,132506923532469),(1714,1121528814205984944),(1715,1896078671618916402),(1716,436884901674221593),(1717,53332488683585),(1718,8892393620597372297385),(1719,114907555831900),(1720,1121528812326559913),(1721,75264635327079107953885337),(1722,70373106704409),(1723,1099010815867715793),(1724,576524531696156722),(1725,16711876789),(1726,1117024664621293736),(1727,136353804386393),(1728,963883580156289113),(1729,963875879346765849),(1730,134704335896755),(1731,1103483076057931942),(1732,96768768655499),(1733,8929061902373466046630),(1734,65289927187896921448718471),(1735,128104850071694),(1736,1044952773643403353),(1737,70730536080009972552138919),(1738,136904567341208),(1739,918845935957803149),(1740,136126905203972540194209550650157849239558),(1741,119311374590104),(1742,1121528814205788361),(1743,1085496714558021774),(1744,842273197151985718),(1745,188574364868664),(1746,13208386729564038815782),(1747,1035926881885814886),(1748,8744810635517526139046),(1749,1040432130981994666),(1750,101167352160406),(1751,8671001163217602461900),(1752,1058471821681836238),(1753,129207985979598),(1754,7121276478999942758446),(1755,599232499111751435999570624679),(1756,16175112368),(1757,101167351849095),(1758,136905507012792),(1759,9187573055373639614631),(1760,75264635363083714307678375),(1761,4929100957977402469016370397888576),(1762,75264635363083714307678358),(1763,9150666051479267508390),(1764,13892272158),(1765,16644792440),(1766,8707921672960638042284),(1767,1094504467058622643),(1768,963849490866233359),(1769,17115838912022541379696567684838801414),(1770,932341339932188702),(1771,9187523484988258820246),(1772,564555066033151200969620537478),(1773,1116991675178483832),(1774,103372086783084842814472214),(1775,981870491076845706),(1776,8412584595155787833512),(1777,968375087236792473),(1778,132505111232685),(1779,13651113095330339184727),(1780,73450729886136926427553966),(1781,124806650757288),(1782,8412557571359201657000),(1783,68915413320611904489603206),(1784,103367400738063698075312153),(1785,113643749955257346237980728),(1786,1089995916675719335),(1787,1085463728873414798),(1788,68915671624569631903293594),(1789,8670811983992216232071),(1790,1094477526137757831),(1791,68915671629080378624761991),(1792,103367622207080622914215958),(1793,102816418168862),(1794,136904030462136),(1795,136903225057464),(1796,824254950485901447),(1797,96218878623883),(1798,648580472037040158),(1799,968375087236792467),(1800,1040432681274720431),(1801,69823878640316744065187990),(1802,69823804974949733793865862),(1803,11437499272096421175318),(1804,1022418831984132266),(1805,1121521114201645228),(1806,120409946644614),(1807,616567892008974100318041473176),(1808,824254950418882710),(1809,1026919682631098536),(1810,1761370),(1811,113261778665640),(1812,981870484633411611),(1813,10552519480646496935950),(1814,75264524642109965081100456),(1815,579421830598376856809151651854),(1816,8929251051358054056050),(1817,9150620988537844391975),(1818,32342123247851515010080785),(1819,1085495067438088337),(1820,11437373169657520111647),(1821,10551803352778528759833),(1822,797233352721899662),(1823,8929061902373466038438),(1824,1441222257086570543),(1825,1855553422804656175),(1826,10589512032595038707759),(1827,1441222253865263129),(1828,968367938397724810),(1829,134703060787329),(1830,129666223359703027364331542),(1831,38688024556625135568863249),(1832,120402966142999),(1833,616532829433490040237800701974),(1834,16711983320),(1835,8855301948225745174700),(1836,4868293345967603203088656224075916),(1837,576527277119430704),(1838,1121509569329463449),(1839,1099011913835569335),(1840,3394610777814538207258),(1841,8744693534779314937998),(1842,792729753027199111),(1843,10551947470166701629457),(1844,86447346227986333660602397),(1845,1441218407722131481),(1846,73449143430113391803678865),(1847,1058470171944239243),(1848,1040432681274515591),(1849,6863017558368784269427),(1850,74962256293718159898493070),(1851,123617129618052973334986786),(1852,11745468582),(1853,13208337187768711438383),(1854,963873136138584150),(1855,117660294905942),(1856,14698594390),(1857,1026923531458642059),(1858,1058442681200525451),(1859,1058470169058599051),(1860,1914089222441812010),(1861,932341891634380939),(1862,20106601885204116591857456178595725346),(1863,70729798237268071574225031),(1864,117570471193471488694116358),(1865,1121530463808970936),(1866,9187573052624927580329),(1867,7895909072372517560347),(1868,8892294512816187367510),(1869,1062978718568915114),(1870,1085496716705767594),(1871,14362034262),(1872,21269676413699336429233194601407594527),(1873,75264487744095128357609640),(1874,8966135553199758000274),(1875,1396214301983170582),(1876,96768768655375),(1877,579425760714622238660811366566),(1878,96718788480624496352813073),(1879,2176904968926251892750),(1880,117570471175457090184601610),(1881,16617155289764583561958757454873444358),(1882,1288142748964544526),(1883,470969739345987537323130502859129507495954),(1884,576522881220706321),(1885,1085496718316142761),(1886,1445768735922511886),(1887,1094503917570941109),(1888,117660629778488),(1889,8892393618399221735600),(1890,1099011914574028978),(1891,96768767647783),(1892,72846193342493848220860592),(1893,10551794345579810906126),(1894,12765583798204147130397),(1895,13651113095329869389874),(1896,112443752355270242096021554),(1897,1085495067438227601),(1898,6288294709540321106910483858055195),(1899,9187564046524983091353),(1900,576522879072927791),(1901,12618253053189092474967),(1902,1932092072588992538),(1903,1117005963795832919),(1904,106394622287662012103868503),(1905,8892371088853192482961),(1906,14698332214),(1907,1734183115005848895502),(1908,932341891634348167),(1909,75264229273503114548084790),(1910,12214550582),(1911,188022327369750),(1912,3288653839),(1913,648567827518971919),(1914,936862535503691847),(1915,932341341543014539),(1916,4722659242686028103697),(1917,1000285777286411092848720338978),(1918,1950106471098474522),(1919,9187577552374452387993),(1920,1121515067961442473),(1921,136905372786861),(1922,11142585547498675355659),(1923,932341341542989959),(1924,70373106638865),(1925,75264598474125005106340006),(1926,708148855891274656407001358367),(1927,2765589166402293044535220424176188106706698271),(1928,1049431081818857606),(1929,22747317947832846522321793694194231069282861989919),(1930,9187528014426208043104),(1931,576510782163099662),(1932,1121523314097201318),(1933,10551929453569303175199),(1934,1049458024551973016),(1935,9187577548526832779416),(1936,75264192524147749270519960),(1937,1121528812259319953),(1938,788225053955334286),(1939,842269349196734606),(1940,824254950418817166),(1941,824254950418858126),(1942,8855419010474136051759),(1943,8855419035765453832257),(1944,616532829433508057385089253398),(1945,136903694655641),(1946,5050884557255889749239927051329681),(1947,1026923531458732200),(1948,616552174903362916216799961177),(1949,55011880753130709554233398),(1950,9187573047676253159636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082628,get4 s2082628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1479fcf231e5d 0x15944a78393071e 0x3cd672a8f349e83 0x161460b86091d35) (w 0x19846de8ba70ba2 0x2a3428f85650ace 0x3d0e14389889d37 0x22bc42480f91e61)) (q (w 0x1f1474d8b270a9a 0xdf479a812b151a 0x6847a08393071e 0x3cc679c82bd072a) (w 0x217c7a0cb61104d 0x3ce42b28f31072a 0x22642a68b1a9e63 0x240c1ca88331637))) (q (q (w 0x3cc47a2c8571192 0x3302798c5651e72 0x259405981b50172 0x26f4172823f0cae) (w 0xaf47998f350d1a 0x20f448d888f12b6 0x36f41c98f148167 0x2cc27f8ddd05ae)) (q (w 0x1d5418a81d312be 0xca419583310d76 0x29fc44c8a2d0dba 0x3e41ca81a1107a) (w 0x2184482894b11a6 0x15942b382bd1e62 0x17641ea42e580d6 0xdc1b281329983)))) (q (q (q (w 0x1d9426e85329e2b 0x294c58b8dea9e63 0x2c0b34f358cc2 0x3e446e4f39801a) (w 0x3c8c53a8b59050e 0x1ac2b281391e72 0x3d1e1c98e551e66 0x4ca62acc550be5)) (q (w 0xc004811501c6 0x161c2ec8c550476 0x2ae4347866d0d2a 0x388c01b8365162e) (w 0xe4c79a8f470706 0x13fc72a8f330ace 0x12d45ee886a9e93 0x3d260358f490726))) (q (q (w 0x3cd43b08a591221 0x15340a083930db6 0x232448188331132 0x3ccc2b28f4910ae) (w 0x1b8c44c4a5989fe 0x252c4698f49907a 0x159452c8f4b90c2 0x3b7676e89dc94b3)) (q (w 0x26e41ea846b08a9 0x315411d806500ae 0x1a5c34a85870bb2 0x2c5c55c868f0cda) (w 0x3d1c1c18e2306ca 0xe3c1c98f351caa 0x3d1e1438b108477 0x209c25a854d10d6))))) (q (q (q (q (w 0x3d1411d8f4d90be 0x3d2c1c9806b0aca 0xe540d08a590aca 0x390c4aa423b85ca) (w 0x3ce45c08f230db2 0x388a721c5650272 0x234472183831e7e 0xeba721c06b0aca)) (q (w 0x1d5439283c51e86 0x3e45c086dd0db2 0x23744578f469e7f 0x3ce47918e9b1e7e) (w 0xe4c2b283830272 0x2372457ca8d071e 0x1ddc14389cf18da 0x151c03c85731622))) (q (q (w 0x182420f875916ea 0x305c2c2800508f6 0x36f432985d118b6 0x15942b3866114a6) (w 0x107e7918a8d0a42 0x23727a1cbdd108d 0x5045888f3f050e 0x3c8c20f8f430a9a)) (q (w 0x1ac72188af1c46 0x3d34546838f0726 0xe4c03585651e8a 0x3c8c722412b8256) (w 0x234c41e870f1132 0x4ac43089051296 0x15941c9838f0476 0xe540d08a5900d6)))) (q (q (q (w 0x30e4321412b85ca 0x21b4172c4970477 0x3c243f7441f90be 0x107a52cc905115f) (w 0x379220fc68d0cae 0x390e2408de5854e 0x15940358bdd12aa 0x37b47918f2c9c8b)) (q (w 0x1ac2b289031c8a 0x3222722c357151a 0x322641989110a9a 0x2f74423854d1e25) (w 0x390c16d82bd00d6 0x390e16d82bd1912 0x32245ac8bdd19d9 0x3152644c2db057a))) (q (q (w 0x3946444ced96fe 0x390c6f68f231e2a 0xbdc546806b1c8a 0xd5c27f868d0cda) (w 0x252c17289649913 0x13fc34686571912 0xb6c15e83570aca 0x390e72281a085cb)) (q (w 0x15345558ecf1091 0xaf4722cb270f9a 0xd5c346865705b6 0x391632b8e449d9f) (w 0x355a789c609182d 0x37b47098f231c8a 0xc9416d82bd151a 0x3b3c091839306ae)))))) (q (q (q (q (q (w 0x1a3432b823a9c8b 0x3b3e16d8965057a 0x37fc448842116e9 0x11ec1c983251c26) (w 0x3947678521182e 0x3c5c4e78079031e 0x259453f84970dda 0xb947218e45107a)) (q (w 0xd5c5478a8d0aca 0x4ac16d83950342 0x15345cc841e85cb 0xb94430885f104e) (w 0xd5c2b282bd05b6 0x6b2172c3950256 0x3ccc34782031d06 0xc8c1908b6d0246))) (q (q (w 0xd5c5468a8f05ca 0x3c2c485412b8256 0x125c0e481d31222 0x1d8435d8533062a) (w 0x28b436d86dd0652 0x50415e80f91132 0x107e6f28dec85cb 0x120479182e51192)) (q (w 0x215c419890f0a9a 0x379635486a51212 0x74c6ee8f0b12bd 0x2cc18a84ff0392) (w 0xcc419586bb0eaa 0x226451686dd0652 0x20f415e88d301f2 0x1204791841f14fe)))) (q (q (q (w 0x218448286a712c6 0xe540d08de512ba 0x2ce2b28a1d0ace 0x124424b8a011221) (w 0x23240728a448663 0x1d9c4e78899031e 0x15340a083310a66 0x107e35488571066)) (q (w 0x37961c9838f0e1d 0x241435389631e46 0x2cc1ca81a1083e 0x1ac2b2812b143a) (w 0x2047588a468167 0x14d464a84b7086a 0x1d841fd89cf0a66 0x1f343c086ed164e))) (q (q (w 0x4ae0a0854d16b2 0x390e443893d122e 0x21742b289391276 0x1aa42b388cf1072) (w 0x3662722c5671276 0x127425b84350106 0x273c2998535192a 0x1bb4593876107f6)) (q (w 0x5042a687cd0f02 0x391416d89471b33 0x245c03583951072 0x159449c8887127a) (w 0x24ec48086a910ba 0x2172722c5670166 0x24e4467806b1c86 0x390e41c85650ace))))) (q (q (q (q (w 0x3ac62b3893b072a 0x3ccc34782031d05 0xc845b681231412 0x3ac41ab8a8f0646) (w 0x24ec48086a91c8a 0x2ce2b380b3127e 0x240c19a80f91441 0x288642f895911a2)) (q (w 0x1bac0a083351095 0x391615e80f916b2 0x159c7228a391e75 0x141458d4e4594c6) (w 0x244c41988c91d63 0x39165318e451d9f 0x1a0413d8c0910d5 0x1cb44d283b113b2))) (q (q (w 0x15342b987770ee2 0x21bc4138505066a 0x684722885710a6 0x1ac2b28a21072a) (w 0x1dc615e80b314c6 0x2202510c32906d9 0x3c243f64c09850a 0x180c4c34e4580d6)) (q (w 0x1645ba4f0b9316 0x38dc0558b6b0bae 0x11ac30182ad0b02 0x2242b289b91e5e) (w 0x37b401b8b77111a 0x14144a782d90726 0x3c5616d856512b2 0x3cbc23582ad0c65)))) (q (q (q (w 0x10ac2fb4f179372 0xe4c78b8dec9e5b 0x25644a785051e2a 0x2ddc0d84f158aca) (w 0x17d42fb8deb0856 0x212c6cc898c9e2f 0x3cfe4918977114a 0x25ac48f889b1b31)) (q (w 0x211a4b5c985108a 0x2c9c53a854d050e 0xb6c79f85050c06 0xfd42bd8c82930b) (w 0x212424b83df0c8a 0x152c2a48835107e 0x26e43b98a9d0a9a 0x25ac4ee86c7164e))) (q (q (w 0x26141be8f1692d7 0x3cfc282896b0726 0xb6415e806b1e2a 0x2442641c2db05a2) (w 0x23f448188331b32 0x1ac641890710fa 0x1dc416d83950342 0x1dc62b280b314c6)) (q (w 0x209c641c50516c1 0xe543b8886f10be 0x1dc60598a630aca 0x3c5672d8ef11515) (w 0x1cb44e78f1b0761 0x1a041eb8c6e9e2f 0x3c5c3ad87c109ce 0x38e40e481d312a2))))))) (q (q (q (q (q (q (w 0x3e428283350e12 0x217c4ac88d11206 0x21bc095884a8f83 0x248c4bb88a511c2) (w 0xcd45df4c6f80d6 0x31bc2828f3b1e2f 0x31bc767885698df 0x1ac2b283950f82)) (q (w 0x3912767c0b314c6 0xd246934e45832e 0x80c1904f1b86a6 0x9ec1948e371e77) (w 0xe3c53a8bbf0e16 0x15944a78b271e5e 0x8dc7964f438726 0x39147a181a09e5b))) (q (q (w 0x15944ac89030a0a 0x3b3c3b880b314c6 0x27747988b589c8b 0x3d0e2a68f31964e) (w 0x21bc4258f458282 0x3d2e0a08f309e8f 0x2c7278dcf1b0645 0x14b42724b1d8a9a)) (q (w 0x2c9c5ac87731e9b 0x14147a8c9dd1e9f 0x3d562828f411ea7 0x3d4c0728c710645) (w 0x3d067a385051e82 0x3947a3c3931e35 0x244c4198505163a 0xe547a0890910ae)))) (q (q (q (w 0x298c3b88ecf1c8a 0x65c7a447718166 0x290407c8e4f0fde 0x39164828a6311a6) (w 0x22be0358197115d 0x2e432d8a9514e9 0x3cc54e8c950c86 0x27745ac86c70d7e)) (q (w 0xaf416d8965092e 0x246c447895b00d6 0x218453f883d1296 0x2ffc1914ecf8aca) (w 0x1b0c5ac872501ca 0x22bc53f8ecf1e83 0x24144a589671c8a 0x1ac2b2877110c2))) (q (q (w 0x6823b8c0b314c6 0x11b439848af872a 0x3d2609588389d9f 0x245c46788af032e) (w 0x24e442e8887127a 0x298c3b8893b0aca 0x3d4e2b3806b0166 0x1dc44808f090fd5)) (q (w 0x159c03580b314c6 0xebc0348cd09eaf 0x224369872502e6 0x282436d86d908d6) (w 0x40c07f818f17ee 0x5042a680e5023e 0x159449c81971072 0xb6c7a3856710ba))))) (q (q (q (q (w 0x65c41c8d99128e 0x24e442e8f531eae 0x24fc443893b1202 0x298c3b88917127a) (w 0x159c2b2806b0166 0x188444087a480d3 0x19842fe868b0b72 0x397434540b3850e)) (q (w 0x1ca45498cef0b72 0x3bfa369c287075e 0x1b4c499860f18e2 0x17f42cc806b0d2a) (w 0x1d62369c0690726 0x18c23b8c6611d8a 0x38c23d2c5d5055a 0x3e4545488192ea))) (q (q (w 0x24cc3d28e2697ef 0x388c2fa4cd197ba 0xe4c6684e319bd6 0x22bc3698cd1871e) (w 0x1a447f806900d6 0x2c5a369c0691252 0x16546f58445182e 0x1d64330853d0bee)) (q (w 0x136403485689d8b 0x1e9676b87a49ea7 0x1e941c9838f19f9 0x1aa43528909121e) (w 0x3d663d28de49eaf 0x3d6e48286a712c6 0x1b4c4578f5712ba 0x3d761428e5a8da7)))) (q (q (q (w 0x3d7e3fe83350fc1 0x1c263848f150625 0x233449b80f9066a 0x39a44254f1590b6) (w 0x3232734c8e110de 0x151c30f4f618d7e 0x3c5447f4f63875a 0x3d9603486d314c6)) (q (w 0x349a258c4b10a89 0x1a2c09183250406 0xe4c1c786950d1a 0x17da7b3c357151a) (w 0x6b41904f69885a 0x3db6003800b1ed7 0x23fc0358f6719a1 0x1ba637483ae99a3))) (q (q (w 0x3d941ca8cd10341 0x3d5c7ad4cd180d2 0x2a341ca81a119a2 0x1352668cf6506ae) (w 0x3d5e0b1837f16da 0x2c842bb8491170d 0x174055858508d6 0x7f40f1823700ae)) (q (w 0x24dc71384d50a0a 0xc8c1c180e5023e 0x2a3c16d8bfd1bfa 0x10ec2a887d0970f) (w 0x2c9c571827d067a 0x1b1c53a8bbf105a 0x220c48a89310af6 0x24bc73787d1926a)))))) (q (q (q (q (q (w 0xc9470981c90b0e 0x3bc43e84f5b925a 0x385453a8a8b125e 0x31cc27247d18b02) (w 0x2fbc4998491050e 0x1f447b486990c06 0x2ddc26a8f5b01ca 0x24dc41b8e270a0a)) (q (w 0xe4c54784d910b6 0x31ce1be8bef871e 0x135428282370fa1 0x216c49b88371c4e) (w 0xe0c07287d189b2 0x2e1c639832316da 0x1ac1c9838f1eae 0x1a447f8a8f072a))) (q (q (w 0x33441ca81a114c6 0x1a44948f651ea6 0x289c2828f62970f 0x37946938ddb19fa) (w 0x4841a983490726 0x33445318b870652 0x4ac41b4b879eca 0x233448a88831256)) (q (w 0x33467128c7390b6 0x25527a9c4d705ed 0xe0a7abc8470282 0x99a7adc7c51c46) (w 0x1c044e7836d1d96 0x1fa437682850e5a 0x21bc7ae87da9d97 0x3b5c308870e9ebb)))) (q (q (q (w 0x65c6684f6392ba 0x388c79c83829ecb 0x3d967b289249ecf 0x3ccc7b7c39319f9) (w 0x2404487851d0f4a 0x3d9435486a51212 0x154439d4f659252 0x334449445518aa6)) (q (w 0x21ba2a9ca63032e 0x2492668c8531e2e 0x1ac4578f650aa6 0x24922a9cb8700d2) (w 0xc925c3cb8700d2 0x3c243ed4c9b9936 0x24d416d8f469ecb 0x389442d88371b32))) (q (q (w 0x24a448a88831256 0x65c68d810700d6 0x2a1c1924f478ac6 0x3c6a543c353055a) (w 0x3dc61c98f1b9bda 0x1b4c53180691e8d 0x1a64578553170e 0x3cc22a9c0f91df1)) (q (w 0x3bcc5fb46d3829e 0x1f8a457c56511a2 0x2c6403f80f916ae 0x2fdc4634b1980d6) (w 0x1ac4578b1913a2 0x1fc54548af8066 0x1a44574b8781f2 0x257c22b88729e8f))))) (q (q (q (q (w 0x84c0e986030bee 0x38d46998a8512c2 0x258c07c828500fe 0x1aa435388d30fde) (w 0x1ac7a38a1d1436 0x3d1e2b280690066 0x6847a38a111ec9 0x180c4394a1180d6)) (q (w 0x23ac09588309e8f 0x231c43c88e511de 0x3dd609f8b589ee7 0x3dde468883b01f2) (w 0x53c2a68edd105d 0x1aa47b98f770da6 0x338a76ec56500d6 0x38e424883290f32))) (q (q (w 0xaf40e586610ca6 0x2b441bb837912ca 0x1b7438c86bb0eaa 0x29fc47689e30db6) (w 0x223c48d88d31296 0xcc0358edd12b6 0x198443647998aca 0x153456d86c9058e)) (q (w 0x209c42a86a9123a 0x1e64430885310be 0x1a42b28a11032e 0x23346238bf68d93) (w 0x3b7635489289423 0x3d947bbc0331422 0x354c034806b0d92 0x1b24034806b1eee)))) (q (q (q (w 0x3dde6728b589aa7 0x354425a4f7981f2 0x3dee13d828710d6 0x23347bc8f7d94ea) (w 0x3b740cb806b1eff 0x1a401986c91aa6 0x354e19a8e4e8d93 0x215447d8bb50fc5)) (q (w 0x354c3f64bb5918e 0x3d844f14d5392b2 0x3d742b280f91aa6 0xa144ce8e669aa7) (w 0x354c46888530fc2 0x252a6a9c56514c6 0x2ed46a988611c8a 0x1b24531806b0aca))) (q (q (w 0x28425dac0690066 0x3ab26a9c03314c6 0x311c43787db1d7a 0x1ac5da8d5310a6) (w 0x1b2453180690066 0x23ec7588830976b 0x159403587c116ae 0x2d6c4a54d5381f2)) (q (w 0x15945318d5311da 0x354e0a78f4296b7 0x234c463882f11a2 0x1594531803316b6) (w 0x141419a8bea96b7 0x2184429885f0a9a 0x15945ad882710de 0x3c525adca630066)))))))) (q (q (q (q (q (q (q (w 0x65c5ad803314c6 0x1b2603486c9176a 0x1ac4648b8710ad 0xd9474d8f3496b7) (w 0x33f410982bd1222 0xe84757837715a2 0x1fc36d87190746 0x215c0a789e301f2)) (q (w 0x23242b28a1d0342 0x23fc53187e511c6 0xcc03587e516b6 0x4aa5adc0690d92) (w 0x2e1e47e887d120e 0x240c5dac56511fd 0x215c4648b8717d7 0x15341724b879066))) (q (q (w 0x243c42b8833083e 0x298c5f582e58d4a 0x23245ad8197170e 0xcc03586c9120a) (w 0x39464d441f80d2 0xd5c364ca8b0dda 0xa1442a807f16b7 0x1a4035841f0fc6)) (q (w 0x326e6968f4a970f 0x20c4019856511d6 0x3ac639583ae9c8b 0x65c42a8e4511cd) (w 0x1f125c3c069170e 0x17245bd8e458746 0x2a343478f330baa 0xaf45ae4ebd86ae)))) (q (q (q (w 0x97c75e81230646 0x3bcc0a78acd1322 0x27aa76ec35700d6 0xa143f68f159ec2) (w 0x1ac0d08edd16b6 0x2d6e2b28b87083e 0x1b6438b877d168d 0x4fc3bec3af0e4a)) (q (w 0x3cd615e8ada9dbb 0x255459d8f2316f6 0x1ac13d8287195e 0x20ec09f8edd0aca) (w 0x8745ae4edd8aca 0x2cec5bd8845057a 0x211c2408f23042a 0x1534566827b050e))) (q (q (w 0x3b7676e814f0da6 0xcc0358b5b032e 0x2e1c20f835700d2 0x3d0e62386c896b7) (w 0x1a0c68b83a10f89 0x14841918cf70baa 0x9ec4c88ebd0246 0x2a340d0855b1e86)) (q (w 0x2d6c035856906ae 0x33943be4cf7883e 0x22a23bec357106e 0x1b8275ec25f19ca) (w 0x345c3e24f4b99ca 0x3af675e8f4a9ebb 0x33dc0cb877d8efa 0x107c034806b16b6))))) (q (q (q (q (w 0x51441b4b5b970e 0x2d6c7be4b87924e 0x305c7994b5b80d6 0x258c3198f630c1e) (w 0x2b3413d8cb3050e 0x2a3403585651296 0x2d6c476841f06ae 0x21845ad892900d2)) (q (w 0x8241584acd96b6 0x33de78487e296b7 0x326c4184f0980d6 0x23ac78481971937) (w 0x3c262b280690066 0x22a27a5c1e31b15 0x1afc4f58f8184be 0xa143f6814f13ba))) (q (q (w 0x8744544f8394ea 0x18cc30189531f0b 0x20ec6578955027e 0x32be143827b0aca) (w 0x120410a8f851089 0x53c369854d108e 0x29d413d8287195e 0x1ac7848f83032e)) (q (w 0x3c262b280690066 0x53c7a0cf351e81 0x159478488ed1296 0x1fa2784c41f00d2) (w 0x1ac7848a75050a 0x3e1e67281909f0b 0x3e2649982151261 0x3e2e2c9858f0cf5)))) (q (q (q (w 0x3e140cb8ebd14e9 0x3c24034806b11ce 0x1b243928a209d7b 0x65c7b24a218d86) (w 0x1414593854d104e 0x1ac2b2885f10de 0x3af456680690066 0x3af44308ebd10b6)) (q (w 0x26f47998d8a959b 0x3a741338c170392 0x1b7c10989610dfa 0x1fc7338d331c6a) (w 0x1ecc3874e9d86ae 0xbd45bd47b39ec6 0x12043d9866f1d26 0x3a7275ec3570f4a))) (q (q (w 0x287475e87ef050a 0x1a450d806b0aca 0x298c1ab86a3197e 0x3c2635486a712c6) (w 0x1a3a7b2c1fd0c61 0xc845b6812318b2 0x24a27c2c3570646 0x107c56686a91e12)) (q (w 0x2b3656686a910c2 0x240c3f286e31ccd 0x354c4194f098aca 0x15944818f09032e) (w 0x2414019806b11fe 0x215c0348acd11c6 0x18ac7334f09959a 0x159450e814f0fca)))))) (q (q (q (q (q (w 0x373416a85868c57 0x85443982a719fa 0x3a4c2c24f8d8c06 0x125c48886610c9e) (w 0x1c7c3b28ecd0922 0x3e34486821d06f6 0x65c79184811066 0x159450e814f0c56)) (q (w 0x1a4471803300d6 0x243c7c282bd06ae 0x298c56689050d4a 0x362a20fc41f1e12) (w 0x2b3447f462b9bea 0x2f6464f441f883e 0x287630185f7042a 0x107e566841f10ad))) (q (q (w 0x2332566c6a919ed 0x1aa42b38c471d96 0x13f40168cda99ef 0x1a341928d850406) (w 0x41c1ab8de313fe 0x33de035851d19ee 0x1fa4756899513d5 0x311c46689371c4a)) (q (w 0xc926fac6a90ace 0xdb4756c1c90652 0x1b6437e872504ce 0x1fa44f582850dbe) (w 0x1aa42b38c471c4a 0x99c75683b09d97 0x37d40838eca9d5b 0x1a40358acd19ee)))) (q (q (q (w 0x72c1bb4acd883e 0x246c447895b11a6 0x159c56689288397 0x9ec10a4acd883e) (w 0xebc12f837899ef 0x3aca6fac72b0e3e 0x15cc26080b5087e 0x5c40b9899f0aea)) (q (w 0x37d436a86bf1416 0x38945c388370a9a 0x20448a88831256 0x1aa42b185670106) (w 0x2d47b08e2a816b 0x159c034806b11ce 0x2b340cb841f0ac6 0x1a620f85671252))) (q (q (w 0x378a05ac56710b5 0x2d20b8c3291e6a 0x159c47f841f00d2 0x17243474069883e) (w 0x24e407c88d082e7 0xa143548a20883f 0x1aa4374443f80fe 0x2332260c07f050a)) (q (w 0x107c77c45538aa6 0x1aa45fb46e98d52 0x3252566c07f1443 0x20bc758ceb10d7e) (w 0x1fc3748acd0d52 0x15941ca806b050a 0x1f8409587d88dd3 0x1fb43f387dd0fe2))))) (q (q (q (q (w 0xe54354806b0dd2 0xe543548e430aca 0x24942a987e88dd3 0x153478745538d52) (w 0x1ba42a947dd905e 0x10fc035455380d6 0x15444ce813c887f 0x3b842828b7908e6)) (q (w 0x26f462d8e5e8dd3 0x3d143ec47e78cc2 0x159421f87eb0fda 0xd5c260443f8d52) (w 0x1ba449b47f180d6 0xa1460487770fe2 0x311c3f488370a52 0x249448a88831256))) (q (q (w 0xe542a9843f0ad2 0x38c221fc6a900d6 0x154e3018215054e 0x3cc43c081491d9d) (w 0x1d0a374c5010a06 0xb340354743854e 0x26767788a748fe3 0x37ac1ae83011d25)) (q (w 0x297477d8e38959b 0x2de635486ed0e26 0x2d6409d80b9133a 0x20ec09dc0f90d52) (w 0x15944a6888b1232 0x1aa45ac499d80d6 0x2e45bc4c0981f2 0x52441a883f1052)))) (q (q (q (w 0x20a60358c090282 0x38b44398e631599 0x3d5c42184811e46 0x20a40e98c090282) (w 0x1ac034899d0fe2 0x20ba414c0790aca 0x1aa441488d11e8a 0xe5451088298aca)) (q (w 0x3d8464a483f887e 0x20a441f88d1105e 0x20a621f83950aca 0x24f448b86a90255) (w 0x159449c8839110e 0x1ac1ca8829119e 0x2c9c3aa87069053 0x1c1e07c86c716b2))) (q (q (w 0x14d241fc6a90e11 0x1f343c08761086a 0x31bc3e0499d8a96 0x1f0603586a90aca) (w 0x221c49c8f49119d 0xe543e08917127a 0x1aa403585651052 0x220c48a813a8f83)) (q (w 0x23341ca88371256 0x4ee3e0892500d6 0xe3c1c987a51c4d 0x4ec5454829925a) (w 0x233449280f90d52 0x6cc752413b8f82 0x279a3e0c2db1bfa 0xd5c5938b591912))))))) (q (q (q (q (q (q (w 0x2cec6448b7a9443 0x9ec59384811e46 0x1aa45108a5d1eae 0x1c2a510c3570aca) (w 0x276c1c783931e46 0x2a342b287f11442 0x366441c47f186ae 0x245c49e88871272)) (q (w 0x1f9c3f88887928e 0x1ac1ab8a8f072a 0x159409d843f0d52 0x2340f68d068fe3) (w 0x3ce2510c0310206 0x159468d8393071e 0x7f41bf8320959b 0x1545668037014e))) (q (q (w 0x159454781670112 0xd241c98f3880ab 0x159468d805506a6 0x1a421f813b072a) (w 0x4b426882f680ab 0xc40818b6d026a 0x16140f18e2285ef 0x3a945b38383071e)) (q (w 0xdfe1c982db17fa 0x1c8c0d1874f1b31 0x1f043cd888d0eea 0x13461c7800a8347) (w 0x26e4797846b1969 0x1c8e35489590a0a 0x14140728adf12d5 0x1ac3918f3f1eaa)))) (q (q (q (w 0x2614391474f8d52 0x1d3c79682370706 0xdfc2688037110e 0xbdc0d180890726) (w 0x346c354806b151e 0x3d9a0d1c565072a 0xdfe1c982f78f8a 0x346c0d183530692)) (q (w 0x15943f8839500aa 0x15609d843f00d2 0x24b46fc822d1c4d 0x2ddc7b841a3871a) (w 0x1352116c92d0206 0x29a391c16302c2 0x2dec74981250566 0x1740de868d1e36))) (q (q (w 0xb44180838300ae 0x2cc3b840578382 0x12c2059c6a905b6 0x28d4243868b084a) (w 0x2a40538e070412 0x1aa403c86c88567 0x30a462b80c2884b 0x1094159806d182e)) (q (w 0x389c14380370166 0x15c41483931266 0x2a3c26a8723125a 0x4ec2b48395045a) (w 0x154034806b087e 0xe0c0fe8aa080af 0x1f42059c2db17fa 0x2cc5f7837d13ce))))) (q (q (q (q (w 0xe4c1c78e27006e 0x1aa454784d500ae 0x24941ca822d0e46 0x1a4035843f0276) (w 0x389a02bc0550ad2 0x15c1a983490726 0x3d6a02ac13b00aa 0x1f1202bc38f0726)) (q (w 0x140b640b385f2 0x12043a1413b8006 0x34005816c845b 0x11ec62580ac8567) (w 0x1152212c071182e 0xf54031847b1cc6 0xe407080db02f6 0x1c421281350262))) (q (q (w 0x8b4546813b145e 0x151c12b845481c3 0x4c427f8c170ae6 0x5b436c80db0ede) (w 0x224232845f0322 0x1aa403880e100f2 0x2a3409d8a2f0272 0x11ec0448e5880e3)) (q (w 0x36c0bb8c1702da 0x3c8c01b812d026a 0x4ec51780710566 0x53c4634071951a) (w 0x5de0bf8a2681c3 0x159403883650565 0x22bc0bb83a10746 0x1c08a40718d52)))) (q (q (q (w 0xf5401c85d9026a 0x305c347868d0cda 0x1e45fb887682ef 0xcc0bb80731cb2) (w 0x1574039818a82ef 0xdc09b8521182e 0x5de0bb80db001a 0x11ec1ea8c171ab1)) (q (w 0x2d5c446417b88fe 0x34005800701f2 0x5dc79186c511ae 0xcc2b283a102f6) (w 0x22bc03883a318e2 0x151c36940718d52 0x1c451388f1129e 0x1c601986a90aca))) (q (q (w 0x389c3d282cd1265 0x24b450883a10746 0x1aa4035806900e2 0x1a3a038c0550066) (w 0x5de60b83d50ba6 0x4da0bdc5d50d1d 0x62c01b8073182e 0x2792039c0db001a)) (q (w 0x2d6c317417f81a2 0x1f145bd422d8c66 0xd5c54681430bb2 0x2dec18e8134859b) (w 0x19b41ea81430822 0x2a3460b868f0d1a 0xb3462e414386ae 0x305c799868f0d1a)))))) (q (q (q (q (q (w 0x362a166c357151a 0x104634789bd0406 0xc8c5ba80e503b1 0x3a6c6c582e703c6) (w 0x2a34159841109fe 0x184031813b0272 0xd5c0bf816d00b6 0x1c0d640638aca)) (q (w 0x26f42088d8b0016 0x1f147b6413b951a 0xb9c1018dbc82db 0x62c08e8323064a) (w 0x5b45bb81b700de 0x157c1ab8a8d0276 0xc94100812c80df 0x1bc06d80ff001a))) (q (q (w 0xb341e483a100c6 0xd5c54686a90746 0x1be039806e80c7 0x1aa43f482851e85) (w 0x57c0ad84d480e7 0xe847138b7700de 0x156c1d182cd00e6 0x1ac03480630ad2)) (q (w 0x1c41ab8a8d00aa 0x1be0d88f6a80c7 0x1c602a80630f31 0x1ac03886a91efd) (w 0x1c603180550066 0x20c4142807f1d61 0x1ce35487e311d6 0x13043f68d530fb1)))) (q (q (q (w 0xd5c354806b00e6 0x326c47540738aca 0x15940398edd0d52 0x1ce1ab86a900d6) (w 0x1c4039877d11cd 0xcc354806b00c6 0x222c57f406380aa 0x53c76a8eef129a)) (q (w 0x20c040826104be 0x2d643b987010e26 0x1aa464686ed1516 0x1c6140827d01f2) (w 0x3e4039c335107d 0x256208ec8c711f6 0x1aa45ac8e5b029e 0x29d2038c0f900e2))) (q (q (w 0x323435f81911f02 0x1c4468813b829e 0x1aa40358565023a 0x1cc49b40718066) (w 0xcc03888cd01f2 0x1cd43a5847680e3 0x1aa47a78c8c80e7 0x2c9c1d08d2c823b)) (q (w 0x2a1c31986110d8a 0xa1447b87e30902 0x39452e827b050e 0x23ac47d8505023a) (w 0x47603585650d52 0x22a20bfcab7130d 0x3c2c55b814f0d52 0xa1c4c584810c66))))) (q (q (q (q (w 0x3e0c4ac8a5d04f6 0x62e03586a90aca 0x130c54a87470aa9 0x10ec33d868105e2) (w 0x2c9c36189b90f76 0x25540b78e370b72 0x297413d8287195e 0x15947c1894d1116)) (q (w 0x4ec282806b0d52 0x1aa4035811d0316 0x15403180710066 0xc9478286b4823b) (w 0x64c07280f701e6 0x4ee38089cf0322 0x2e20c5c0f316b1 0x74409d88a9017e))) (q (q (w 0xcf47c48a95043a 0x26e45df846b0652 0x9ec28286a90dda 0x24ac4418915050e) (w 0x474473893714ba 0x154019806300e2 0xe5441b405580d6 0x1ac466812b00c7)) (q (w 0x24ac44189150d52 0x1c602a85671c4a 0x3d4c26a815d0345 0x27fc3468203003e) (w 0xc8c09a8131151e 0x1c40838357064a 0x15428e856700d2 0x13f400183ec80e3)))) (q (q (q (w 0x159c49b411d885e 0x155a038c07100aa 0x3664031415d866a 0xca46f182db126a) (w 0x24ac0ae88cd177e 0x1aa471289151106 0x1ac02a80710ace 0x1aa4750806a80e3)) (q (w 0x2464445894d11d6 0x5762b188d10ac6 0x80c00f8cdb09f9 0x1a3419281351b0a) (w 0x68e1ab89ff1bc6 0x256428e815d020e 0x3bec1d6415d8ac6 0x1c9405c83af03b3))) (q (q (w 0x1afc4cf86c301e2 0x3c540a786a91bea 0x2454441892b119a 0x5742b3806b11ce) (w 0x576034805500e2 0x68e083851d0345 0x97e1a482d51bc5 0x1a40ae81a3126d)) (q (w 0x57603880550ace 0x159c3548f171199 0xace2b388e684c3 0x53c3548171177d) (w 0x5741308e250566 0x1eca02ac05500e2 0x25741d087a50902 0x230439681d880e3))))))))) (q (q (q (q (q (q (q (q (w 0x2d6453a86ed0106 0x256c035815d9516 0x5c607c891b111e 0x257c2e48dbd16dd) (w 0xea4542832903a6 0x24ec07c828500fe 0x7647ac87ee83b3 0x1b7436c87550e4a)) (q (w 0x258c1ca883d1132 0x1ac4a581710d4e 0x24ec469896712ba 0x1594494417180aa) (w 0x5c602a817103b3 0x296475e8bdd12c5 0x1544b3895d00d6 0x8b2130c56902e2))) (q (q (w 0xe4c7b182cd08f2 0x1a9c4b18ebd071e 0x259c4ae856904c2 0x1540ec817100aa) (w 0x986351870882e3 0x982212c2ad1dc5 0x1544698a4101f2 0x23040c542618ce6)) (q (w 0x4ec0c5c0830172 0xa04194833d036a 0x1cb453a83ad04fa 0x223c4ad806b0dda) (w 0x252c49d86a31236 0x15449d817104c2 0x2dea09dc05503b2 0x5c60de82d10692)))) (q (q (q (w 0x1fc69981cb04cd 0x53c03887ef050a 0x258c53185651296 0x1c6437e89dd0d4e) (w 0x2e0436d86df0d7e 0x15944a5814f00d6 0x24ec469813b11da 0x3fc752407180aa)) (q (w 0x1a9c4b141b58646 0x25741428a751d3a 0x72e2b2894b11da 0x298a130ca631e81) (w 0x3e4038815d0f32 0x223c4ad806b11a6 0x252c09d893b1236 0x2f72038c0550aca))) (q (q (w 0x3af43f7415d8d4e 0x5744b1895d0396 0x252c0a7826100d6 0x4ec47680710aca) (w 0x1c602a892900aa 0x1afc56d8bc30329 0x334c134413b93ba 0x1c0410e81d10397)) (q (w 0x72c1ba42618dda 0xc9400f8c588397 0x7fc2d8433d826a 0x159c494443f841a) (w 0x15602a807108ef 0x1daa038cdc910b5 0x5ea23dc10301fe 0x1994346417b86ca))))) (q (q (q (q (w 0x135c098447f86ba 0xd5c60b81770d1a 0x12c60bd8cfa82ef 0x130641b838d1c4d) (w 0x15564668335126d 0x1e6a364c6a919a1 0x1c260058007001a 0x2c4057805308a5)) (q (w 0x3dec36440538c66 0x1c8e02a885114ba 0x1c23a1c6a91ef9 0x1d1e4138b110a9a) (w 0xdc029848110b5 0xa1c142886b0fb6 0x21bc282874704f6 0xe3c42e8cfb0e86))) (q (q (w 0x1544288393072a 0x14e02a885500d2 0xc941008b990269 0x209c78d854d06a6) (w 0x219442f83950726 0x14c2b1810710aa 0x1c8c03480550d52 0x1c006877880a7)) (q (w 0x125c32247238016 0x1d0c4284747858e 0x18ec37b474380aa 0x1a0410e81d113be) (w 0x16e443485fd0cf6 0x120471b82150c66 0x21ac3ed885b10c6 0xa1c13e82850502)))) (q (q (q (w 0x1eec3c98a5d04f6 0x1bb4361869d0d82 0xc1443785050d52 0x15442887430d92) (w 0x14e02983710066 0x2a3434a86091dfd 0x19ee5f685f484fb 0x193c32880d513ed)) (q (w 0x193c07e86508d93 0x15405a805281fb 0x1bde62d864e80a7 0x49460b806d014d) (w 0x29e0a986b480db 0x21820a9c5d51b79 0x3f2029c05500a6 0x1563308a5305ea))) (q (q (w 0x33f2053c151014d 0x36f41ae83651e06 0x180c43889fc82a3 0x281c41947438b92) (w 0x24423a7c54d0e97 0x53c45447718e5e 0x1a3432b8c1c8efb 0x338c48884ff0af6)) (q (w 0x27743b9833114a6 0x338c1e28d128663 0x240c19889130a0a 0xca415e88ff0aca) (w 0x215c07c8e39062a 0x1c4c4ee877303a6 0x159c47f43318dda 0xcc43cdc9010f33)))))) (q (q (q (q (q (w 0x242c2c2890d115a 0x1ece3048c548663 0x2c0467e85d919d9 0x3ccc347868d0cda) (w 0x238c27f85051226 0x240c48482c7078a 0x141427247d18aca 0x14f432a89130922)) (q (w 0xaf446487d11222 0x244c28287068fa3 0x161c2d185b91b7a 0x1dcc48287d10af2) (w 0xc5434e878313ba 0x1c4c71c832901f2 0x215c464890b0dda 0x74c47f85651206))) (q (q (w 0xcc43cd890b1192 0x14c46488ad120a 0xf5c45c85308663 0x125c1e284e90ada) (w 0x3cda2b6c7650ee6 0x242402a8a5317f6 0x18fc1948c5080ab 0x1e143d78e390b46)) (q (w 0x125c2bd856d0e22 0x1e9424080551222 0x242403c807f0fca 0x240c352890f03a6) (w 0x159c48080f90aca 0x1afc63640559192 0xd122b6c8c910ae 0x9040fc82eb1486)))) (q (q (q (w 0x99c1348e39062a 0x1542b686ff0e22 0x23fc2b3890101f2 0x241c08b890d0b0a) (w 0x242c0e9885710fa 0x24143508a631192 0xd1602988fe80ab 0x3ccc616824919f9)) (q (w 0x303c22b8c17042a 0x180c4848ac10be6 0x1d642ae82e48adb 0x2404481856d0b0e) (w 0xd142b385651b3a 0x1a9448780550c06 0x2414484833114c6 0x15602988c9115a))) (q (q (w 0x13a428182c9179d 0x1dcc24b83c51ca6 0x1c1437242e593ba 0x193c5d380d518b6) (w 0x2444198c66114a6 0x2424041808105ca 0x22b42ce88fd10fa 0x23242b3890101f2)) (q (w 0x241454585651206 0x215c48080f900aa 0x14c1a285671192 0x1c1615e83148dcb) (w 0x24442db8ea70ca9 0x13941e283d70922 0x1b944898505167a 0x240407c8055120a))))) (q (q (q (q (w 0x27743b988c910ae 0x159448186ed0e26 0x1b9602983450ace 0x12042308c530c5d) (w 0x8743be47078b92 0x1d3c3748b268efb 0x1984383890f0efa 0x23f443e89071212)) (q (w 0x159c2b289031202 0x2040418581121a 0x2414545807f0fca 0x232442b890101f2) (w 0xfe432e46e98ace 0x1abc3da873f07ba 0x1c1e04180810172 0x1cec15e8e770dd5))) (q (q (w 0x90c10983f50706 0x17942f4856f087a 0x53c297852d11c6 0x126438381950272) (w 0x141459e84e50926 0x160431c86e91226 0x1eec3c986e50af2 0x1a7435f87731416)) (q (w 0x240c07c89dd0d86 0xd142b385651202 0x23f443e8907121a 0x215c46488ad120a) (w 0x15be02a859d00a6 0x17e2372c4910a89 0x72468846e99692 0x23f443e82e48efb)))) (q (q (q (w 0x159c480859d1192 0xb963b885651206 0x159c48087d30789 0x1c1a3b8c5651206) (w 0x1eec27284990926 0x27743618b3d0ee6 0x14143b8850501f2 0x23f443e82e51226)) (q (w 0x3e42b289030b3a 0x20c46485671202 0xb9645688570102 0x23242b38bf71201) (w 0x15bc1a2885705ca 0xb96029890500aa 0x35920a8c5c902a1 0x38b42d88ed703fa))) (q (q (w 0x2aec47f456f8b92 0x1d0c4fe87718cda 0x17240a8856f0b02 0xb9453186a5121e) (w 0x14c482890900aa 0x54624a873080ab 0x1a2c5bd85d51aad 0x1cea172c3570642)) (q (w 0x20c0c686b7133a 0x170c10b456f8102 0x15bc1ed868104d2 0xc8c19383290392) (w 0xf141ec80e501e6 0x244c282865907be 0x195c15e82ed05ca 0x15ec24b8c1d0c8a))))))) (q (q (q (q (q (q (w 0x1eec47e887d120e 0x1d5434e86fd0d86 0x242c45686c7153a 0x238c10e8b7c842f) (w 0x3a922b7c2bd05b6 0x24442b786550faa 0x24044818857042e 0x16141a285670aca)) (q (w 0x22b402a8905121a 0xf64606421780a6 0x15242a5841d1696 0x107624b85330a6e) (w 0x170e0a0814f0e95 0x241c0408083083a 0x1b1c3aa85e310fa 0x1d0232cc7cd0ec2))) (q (q (w 0x3dc20a841d0086 0xdc40a781950a6e 0x1eca20ec4970bc6 0x2c0416683c9079e) (w 0x107447189090e83 0x1d844ee86bf0cb2 0x22b436387550f9a 0x240c42b89110b0e)) (q (w 0x242c2b389010aca 0xd0a3a1c90710fa 0x196c120868103f2 0x190c13382690b3e) (w 0xc9415e81c90c8a 0x3dba1a1c3050646 0xf14072834306a6 0x1d0c489850507be)))) (q (q (q (w 0x196420e88e302e2 0x1d5454e87610d7e 0x1f344ee87bb0dfa 0x125c361869d0d8e) (w 0x241c08b89110b0e 0x159448188ad10fa 0x242c2b3890110ae 0x198479a82e48687)) (q (w 0x1b451f441d829e 0x2ff419187c10376 0xb6c5478c4d1bd2 0x1074471406d86ae) (w 0x1e4481890900da 0x1b6456807f0fca 0x167e2728dd309cd 0x1ed439d85c10cb9))) (q (q (w 0x2c9c0c586b70a92 0x20c040859f01e6 0x1d5436187bb0a0a 0x152c593418b8d8e) (w 0x1b448985050316 0x22b447e887d120e 0x18e448589011206 0x238c54787e680db)) (q (w 0x62e4818357083a 0x277435f89eb10ad 0x65409c8b66883b 0xc8c54780e50f82) (w 0x93c54445c185b6 0x33f42dd890f04ae 0x170419483530d02 0x141420e88e302e2))))) (q (q (q (q (w 0x1eec35f818b1226 0x240c48486c313ba 0xd0c036890b1202 0xd142b3856510ae) (w 0x14c4828055042e 0xcf44ff406d80d2 0x5c61ab851d020e 0x3c8c76b8abb0459)) (q (w 0xb945bd866d0376 0x8745c9418b86ae 0x3c8c1c98dec842f 0x215c484807f0fca) (w 0x1ec44e78192845b 0x99a172c4970c8a 0x7243078479155a 0xb94072832502ee))) (q (q (w 0x1b0410b88e3045a 0x125c32287b10e02 0xd5c456890b0af6 0x240c03481711202) (w 0x62c15e88570aca 0x2414352890f068a 0x242402a806d14c6 0xb7437b417780a6)) (q (w 0x5dc48889bd0cc2 0x5c41ab890d0b0a 0xd140c5856500d2 0x298c48286a5121e) (w 0x14c484805500da 0x3b242bf83a482e3 0x264c2ae8ae51c0a 0x1d644de82db05aa)))) (q (q (q (w 0x15b430185871b3a 0x243c1a2818b02e2 0x1b453186a506ae 0x15402989051212) (w 0x2a3c1d180e280db 0x68c79981311c26 0xd5c610851d020e 0x5de2a6883282e3)) (q (w 0x191432b82bd1765 0x16dc5dd83248317 0x13fc76d8dac8347 0x20ca116c3571e66) (w 0x8b467e83a31b32 0x16045c786c70eaa 0x23f443e89071222 0x22b448481711202))) (q (q (w 0xe8c58e8832845b 0x17440728ba119fa 0xcc427f8c3309da 0xd5c11689bd1b7a) (w 0x2414481890902e2 0x215c034805500da 0x8b602983450aca 0x305c55d860f10e5)) (q (w 0x1724749868f0cda 0x241448486a5121e 0x182433d42e586ae 0x1b1c3aa81a30286) (w 0x125c1ab8741171e 0x24042b289031222 0x62a0a1c90902e2 0x15e43638c1d153a)))))) (q (q (q (q (q (w 0xd5c48884970286 0x159448181711202 0x147c5d341439212 0x50c2c189bd0cc2) (w 0x1594484817106ae 0x1a41a282e5045a 0x1a6036805500a6 0x19442dc83170b61)) (q (w 0x26d43dd86570d02 0x2c9a0a1c3290d86 0xc8c15e82170e9e 0x141448883c501ca) (w 0x1f3438c86c70eaa 0x3a0c5784171921a 0x194c383866904d2 0x21fc24884990926))) (q (q (w 0x7240f184e509ce 0xc8c19080e501fe 0x24240b886390ade 0x14142ce88fd10fa) (w 0x1b1c3aa86c30f76 0x39c448686ed0e02 0x159c480890510ae 0xf7a0b8c5651206)) (q (w 0x62e488858117ca 0x85e0a684190a6d 0x3cc10b83f9179d 0x124427284e301ee) (w 0x16e40c5856f0ca6 0xca44da86810cae 0x1eec3aa876102e2 0x141436186c70f9a)))) (q (q (q (w 0x1594480890310ae 0x21f448683450ace 0x154456890511fa 0x244c531806d0b3a) (w 0x9a20b8c05300d2 0x1ad405c853700a2 0x19142be877b1182 0x3940798323057a)) (q (w 0xf7c1e281c90032 0x2a743b087010346 0x1b1c3e686ed0eaa 0x23f443e84970b3a) (w 0x159c48085e3115a 0x14642b85651206 0x2a741e28bc30c89 0x15e436384970eaa))) (q (q (w 0x159c480850500a2 0x159448189111226 0x195c3e7853280a3 0x53c3e689b50ec2) (w 0x33f41c9860b11c6 0x14419483530692 0x125c489850510ae 0x240c48885671202)) (q (w 0x5c41a28a630aca 0x2414034805500da 0x84c5ae405180a6 0x21fc0a7842b116a) (w 0xaf416d82dd11c6 0x240c2b38e71036a 0x50c2c188570aca 0x160c2b389010a0a))))) (q (q (q (q (w 0x244c0b8834500a2 0x154036806914c6 0x388a028c053120a 0x15610480538492) (w 0x216a034c3991c4d 0x66c623806d9f0e 0x2e637689cf0332 0x3692034c39d00d1)) (q (w 0x3ad4776414383a6 0x62e352893282e3 0x1a8449b41a387a6 0x68e02881a3036b) (w 0x1c22116c2c703a1 0x8b446642e5827e 0x8b6035893111ce 0x8b4198c38b00a1))) (q (q (w 0x165c1048006845b 0x99c0e485b11a12 0x8b449a433d84f6 0x260c1e98986845b) (w 0x24a40d1822c8687 0x3f40de85dc8347 0x26f43308dbd0a42 0x26d2116c36307a6)) (q (w 0x5c402243458a0a 0x1bb44e789270ac6 0x3de40384171988e 0x249c2b18045119a) (w 0x144035839f18e6 0x1442c2822d036a 0xe6407e422d8346 0xe741cc8dea87f3)))) (q (q (q (w 0x239c715885a883b 0x1bb40b889cf0a52 0x12660cd8493988e 0x15b61dd82ab0839) (w 0x15b62b6835f0839 0x389a24cc1990931 0xcf619e8c470552 0xca41af83451bb5)) (q (w 0x158c022833d0776 0x1bb43808c73124e 0x3f432b806b00a2 0xe6407e86610346) (w 0x68c028839f073a 0x1c3464a433d845a 0x174420e43458a9a 0x124a2b7c3631b7a))) (q (q (w 0x10741af83bb0552 0x14424c833d073e 0x7f42d8433d80d6 0x124e1af83bb0412) (w 0x12661ce83991bb5 0x19841fc45c187a6 0x124c2e08a6107f3 0x15b42b78a608b83)) (q (w 0xfe40da45c18b82 0x297c09f8b2487f3 0x311c47d884b156e 0xfe42b7865980d6) (w 0xd0c2e081990336 0x8b419e86a50d42 0x21aa0d1c1a300a2 0xe2c0d1422d9c1a)))))))) (q (q (q (q (q (w 0x1f1475241a380a2 0xfe617a8be0867b 0x15be27b84eb0261 0x170647389ed1261) (w 0x196e47b821d1305 0x197637687010b81 0x1a0617b85631111 0x24a232eca610cb9)) (q (w 0x335437641a38346 0x206c36286a1043a 0xe641e982ab1bb6 0xd3c1dd827b073a) (w 0x36f4623865c8d6b 0x2d4410481fd1b16 0xe6413d86b500d2 0x5b2034c34f0776))) (q (q (w 0x984473416d801a 0x1a8432c426180d6 0x311c1e9893104c2 0xe7c03580690336) (w 0x19660d18051069e 0x24c4028834f04c1 0x1ac034819b188e 0x21aa130c1a300a2)) (q (w 0x23dc32d8ce7164a 0x196462382610d4a 0x68c1cf80690336 0x3002034c06b00a2) (w 0x8740e541a38336 0x1b7c37e86db0e32 0x1a619880688397 0x98649982890fd1)))) (q (q (q (w 0x19ea034c0691251 0x1a42b6c6030ada 0x19dc3ba465980a2 0x2c53080fd027e) (w 0x1a540038709001a 0x33ec33d859904fa 0x2d44151841d0d8a 0xe641cf83bb049e)) (q (w 0x27e436d427d80a2 0x36f40c889890547 0x23dc46e886b19ce 0x15da32ec6a514c2) (w 0x1143b78dbd1dbe 0x19dc71286d9126a 0x20dc67283450322 0x197447388cd10b6))) (q (q (w 0xad46928c470412 0x19641dd806904fa 0x24a4028839f00d6 0x184323854484fb) (w 0x122411c8a4f0ce2 0x2f642f8824b146a 0x16541e98a1d042a 0xedc15ac6030cf6)) (q (w 0x5c448e88a88913 0x20c41a2885482e3 0x399a0b8cc4702e2 0x23ec3fe8e3313c2) (w 0x249c0b886a114be 0x84c235841d0b9a 0x311c50e8d2f042a 0x19ec24483b707a6))))) (q (q (q (w 0x664034806b0c06 0x5c6028827d0336 0x1a5400680fd19e5 0xe7420e867b0b32) (w 0x2e403543b78732 0x209a05cc05104fa 0x249c2a68d2d1c56 0x12264ee87810d7e)) (q (w 0x84c4de8f131d89 0x1c6456883791312 0x21ac67381910db6 0x298447b897111ba) (w 0xe741cc80b90d4a 0x66c623819900d2 0x5c4028806b04fa 0x92c50e40b99252))) (w 0x19ec0cd83b91bd6 0xd641af86030ada 0x5c602880b900d2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(25,117660630597718),(29,954875282531164297),(32,70427603630808318149271692),(34,117660227911766),(40,12886327449),(41,1026919682966642856),(42,1049464069583937707),(43,125356876300442),(49,13825957916),(52,128656686301337),(53,1425454),(54,1288142755609149454),(55,828762946549137542),(56,737310),(57,277328795044833385046067396624),(66,163421989087055435124835434502),(83,122407096840672632358789126),(89,1103507265045233832),(90,1761310),(92,7600896329066311172249),(97,534854176828936409132123234440),(108,132505178316830),(112,6863008500583537827867),(126,9003105606937009897652),(136,117659959230615),(137,29319661219450040407744537),(140,3166841946426044148032764345832170247262806042),(142,38219726978965011892785803203463151766),(149,21269676413706892252481255383740178461),(157,55617339787097109709406222),(158,1012721393541574235948121825294),(161,108203104088588605979025455),(168,156546505898354161178027518096747805097990),(169,1121529914052772009),(174,7583834159),(178,98416760938634),(180,119859250954395),(181,7822338331537795268742),(182,8412544060560386654376),(184,8892258487318038823065),(185,1121528813870317752),(187,7084252339178893434944),(189,1121528812863299737),(191,9150639005139001606187),(195,14832279698),(197,131955220815969),(209,1085473625417654417),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,136353267327073),(219,92918531571846),(220,95117554827398),(227,38690090848694061415014456),(229,86747216783386328040857614),(231,1010270902122921207444747485234),(232,576519580135342127),(236,1794144),(247,819750800968704134),(248,1035923583082487942),(249,1035927981128999046),(251,14905496164052754554914),(253,163354646046384696539016463816118745096239),(266,132506923434160),(267,12765628834200420605963),(269,963870386016665623),(271,13872496542762679066649),(273,10994520702001000833034),(274,2150183021712667094620374800023562),(278,1080943078694838302),(284,837765199746654346),(285,576524531696025650),(286,1053944578930204810),(290,97315369525304),(291,38689795660256485415714833),(302,8892357585753643548848),(303,1094492919233421465),(304,1080977169930657839),(321,73450914551752541345202310),(325,18777373889419200718953653516160606242),(326,93696068076206599713513494),(328,576514084724932637),(337,1292596318933803034),(338,1085473625149415454),(345,14429929530),(346,4888642612494806252656800275218576),(347,1080969475564880016),(348,7084382990303103352984),(353,576519582752784426),(357,14757656497436332810258),(358,9187397383648332578969),(359,282270278373146871828672757766),(368,837769598330101906),(369,1089973376620331187),(370,564555065922452715526213066779),(371,1089973376486105234),(375,1116992773347090489),(379,68916815340722098231640220),(408,12550783129),(411,9187442420744721891414),(414,4929190102657622598936509646438546),(417,1053948423730757738),(418,38689205305889981880049678),(437,1116998273120780440),(438,11806492703664302841873),(441,75264524651110567131840598),(447,8412697185146740474012),(469,96718788228417968880836647),(475,71031513183341513828270194),(482,12618090910408166268950),(483,1121523315976560841),(489,16712081601),(494,1468229558448218118),(495,12618090910408166268998),(496,7674777890850203615367),(508,16309305525),(520,75263602102221206694822057),(525,1486237360156401674),(526,15235293352),(527,8043744286519219970071),(530,1085494517682217105),(532,75264635322574957832405161),(539,1630361895557636173),(543,127008761127081),(553,1067447680156934282),(560,1121530463808970968),(567,9187577559523492823249),(571,1761376),(573,824242854582894622),(575,1121529912375025817),(580,539804123671027380595592921102),(581,131955422773392),(582,1067480117562171565),(585,8523413681683813367961),(588,136352395231352),(591,12470404365078758055954),(592,282280555275775397087943393298),(593,12470512453668838203410),(596,963870386016215063),(600,75264524574530681231843358),(602,136905372303390),(606,1121523865061171353),(608,927844339119620124),(615,75264192537659647664259224),(616,1026923530921771147),(618,113259496685702),(630,119861331779735),(649,2434136767347830231678982132613144),(651,1026940026482163865),(653,1040432131049119914),(661,34759975017706601956188174),(670,1121529913650462902),(680,123314123386407213708361757),(681,72846451628431127596040337),(682,1117005969499889721),(683,6510092344),(686,125359158263965),(695,7933050312382290796692),(696,29319808824933322751975449),(702,194620672491619),(703,129206173704365),(704,16242262243),(706,15705358563),(707,16242229475),(708,130307833077937),(709,66526963794000),(719,465523393786755840861655188370248951742470),(734,136905506963666),(735,190769227186202),(736,91282533384974779801788430),(737,864741160529420315),(738,13282160193960348811304),(739,891425031574052344718489354278),(749,1117024664621465768),(750,1080992019110232232),(751,1117020816129196200),(752,1117024664621220008),(759,130305752514731),(764,129207784546474),(767,4464634540575601393744),(768,4722884455657577725994),(774,1058458625931321514),(777,75264524628591469214933137),(778,1080994218401956012),(782,101167352037427),(783,1445725855640420440),(789,73148387746265227249221801),(813,8855491099955487432747),(815,1675405039931916340),(821,9150670557827942441133),(827,576523978181894170),(829,1062978719843827886),(832,68915671611059932532801622),(834,916148777717380206680179359774),(846,3473536),(853,14351864145614343323654),(854,2941243),(855,14499438098204019736582),(856,14647012050793696149510),(857,1085492868750647441),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,3023169),(863,3514655),(864,3547451),(865,3383424),(866,837768498281513018),(867,3440768),(868,9003105606937009922230),(869,3514649),(871,3318043),(872,3350811),(873,38689205310399632579715103),(874,3514653),(875,6715299456500600873014),(876,3383583),(880,70370824765454),(881,2351232),(882,990912328102002771),(883,8560329705972183711912),(884,73450914529229594131062918),(885,576491542320398358),(886,3539072),(887,1058448728716075162),(888,136903694680245),(893,2941231),(894,3481903),(896,3547439),(897,69955552220664109067963232467118645286),(898,1396214294466838550),(900,8412526040113757782044),(901,68916815309192502525001821),(903,98967590600800),(905,3547447),(906,106114416181278),(907,3383611),(908,3416379),(912,129207784136843),(913,8855464075063215849584),(918,3547457),(919,1121529913650503862),(920,2028448957264014187361744988487686),(921,3187015),(922,14647165200672710262850),(923,3252563),(924,14942313105852063088706),(925,15052993570294320398402),(926,3285323),(931,111829881506892948957519927),(933,105557411708956),(934,3187027),(936,3383639),(937,27506309415048039130251290),(938,3449175),(940,136905507045596),(942,1040432681274704047),(943,8966176081197418266670),(944,3416411),(946,3514715),(948,247616118703174372530829410332),(949,80273610948638),(950,1035908187906162790),(952,75264672261099652354932800),(953,3514711),(956,1080944184179867760),(958,127008760193063),(959,8633913992245169733770),(960,70375254491216),(961,3481959),(967,3416427),(968,287236849716500806075570077743),(969,3481963),(971,1058448728514674830),(972,14429978688),(973,12885606464),(975,2176968032516785356826),(976,15839494325),(977,1121523315305357481),(979,3383667),(980,287236849347309189185243791398),(981,8006792252681929171110),(988,1116972981198831736),(990,277331515718200797126260490274),(991,13761568335255637671942),(993,837771247530205330),(994,1026919683100868776),(995,1085489020191482032),(996,9187564037178396377293),(997,1630397080600928354),(998,3408000),(999,16376496221),(1006,2765589166402293044535220424176188106639589407),(1007,12765561280206010277917),(1026,810742502202212376),(1027,12549881886),(1037,1053941280395296874),(1045,8633918497494601515146),(1046,66526963761232),(1063,2629760),(1080,9187577556774378307793),(1081,1121528814205984976),(1085,837749804301860922),(1087,864771402066083904),(1088,1089970077414260850),(1090,1053905541636317214),(1092,963869287847886934),(1094,981864992377716826),(1096,80273610948704),(1097,4722875449006535221296),(1098,153824247165813226898073070772647151149090),(1100,10551947485560401289245),(1102,74962293182703809416765640),(1104,133605831188693),(1105,133605831123122),(1107,1099010266179010764),(1108,70372703944730),(1109,7626800087267668160892827654226016),(1117,544988887400325145),(1118,123615100291544634567647238),(1119,117269494144196338226946082),(1122,3579078226248617820189),(1131,819754099772031030),(1166,85768014356507),(1215,8929260079443331440723),(1223,783705507583754289),(1224,1080959577744744497),(1225,125359158403281),(1226,2629919),(1227,176473696845846),(1228,1117019159009239136),(1229,133606502260949),(1230,576514084724908058),(1231,1288079525166702614),(1232,10552654622728702066710),(1233,38688024556625685324677134),(1234,3449209),(1235,3088705),(1236,837722313356206107),(1237,1094503917571219657),(1238,3383599),(1239,38690090862204860297248824),(1240,13872496542763753201752),(1241,2892063),(1242,576527280542253112),(1243,2891904),(1244,70375254458448),(1245,1080943081916342302),(1246,136905506881720),(1247,75264044968212307621019794),(1248,4722884455657577693222),(1249,824256599686439062),(1250,3088512),(1251,544999334170386520),(1252,100615380738099),(1253,74962256293719262832951494),(1254,1026937277300465809),(1255,3547423),(1256,576510784042164238),(1257,11142297321521979711530),(1258,828762948495417479),(1259,8966203116540420317386),(1260,11806492730053185962031),(1261,8855419025868775497821),(1262,3506304),(1263,13355929156955920621615),(1265,10551947485560669921311),(1268,1585329197751664657),(1269,1288079525166702606),(1271,1094477525801844870),(1272,1062978716488294539),(1273,166578092195854),(1274,1288059732078305294),(1276,1878064270491967514),(1277,100617462104230),(1278,132506923630800),(1279,1121523864993988761),(1280,136905506832562),(1281,132506923581642),(1282,4722659243235783917582),(1284,963850593868234838),(1285,3514721),(1286,2892097),(1287,1085473625417785504),(1289,3383643),(1290,38689205310399632647012378),(1291,1441222253865246745),(1292,2580767),(1293,105565599572026),(1294,8892389102701946159248),(1295,38688024556625686398550030),(1296,8523328107792261324935),(1297,172635338530842),(1298,2810167),(1299,1876188),(1300,2810143),(1301,3247018808625449877526),(1302,3209985700644520189978),(1304,9150548936445525671993),(1305,1040432131183337622),(1306,125359158419656),(1307,136345415245854),(1308,1117010367546597430),(1309,1544788004408262721),(1310,1121530462063755417),(1312,1116998272918749241),(1314,1121496924475826326),(1315,14315123807345938333762),(1316,133606032556210),(1317,1058448728581857446),(1318,1062978718233223343),(1319,134156593750236),(1320,2176963526167573512214),(1321,136905506963634),(1322,1094504467595583658),(1323,1094503917571162290),(1325,136905507012824),(1326,6510092336),(1327,16644055070),(1328,16644964481),(1329,16644571265),(1330,1085494517078286505),(1331,136351656714294),(1332,3247018808625449869326),(1333,869295894494970001),(1334,539802914745270831757384581259),(1335,1044962120432017583),(1336,1040432130981970062),(1337,8486484121853924925523),(1338,8590467120),(1339,842269348726947979),(1340,810743601982406702),(1341,1121523315976298665),(1342,1053905541636317280),(1343,981870487116439579),(1344,136354877939814),(1345,16309330130),(1346,1771099121151404851214),(1348,74962293209726508034556072),(1349,70370824732686),(1350,16711983288),(1351,842274297670213779),(1352,132505715417264),(1353,3481969),(1355,15772237997),(1356,131955691233424),(1357,11585393006650604249114),(1358,3449203),(1359,1418697662014439474),(1361,226507985788984),(1362,4722659249284775821338),(1363,102266796662930),(1364,2028404384168011861222355525255174),(1365,3416435),(1367,455616342022563348727372857480),(1368,977373487780929670),(1369,11745468558),(1370,1116998270905163831),(1372,1121523315305160857),(1373,1085492868750647503),(1374,129207784038539),(1375,11806492734451232464944),(1376,132506923581610),(1377,12282405030),(1378,96218408665131),(1379,576509136654090262),(1380,864757652734271518),(1381,13651108582383788974135),(1383,96218677321870),(1384,1414193508872806426),(1385,6862891406993494630427),(1386,9187582063122516156623),(1387,1612380482799722566),(1388,132506722107441),(1389,70372704010266),(1390,7416487435123968778406),(1392,819738700904062999),(1393,3449191),(1394,1026942225639629000),(1395,8855301946026721869968),(1396,74962293209726508034818248),(1397,134704738697353),(1398,864793395117564060),(1399,1116998273120706712),(1401,1026942225236975816),(1402,1085469777194246313),(1403,75264635363109006095352008),(1404,69519986937908557633470598),(1405,8486326530506415587462),(1406,106115020226720),(1408,129207784399021),(1409,1094477526070509718),(1410,136905573728361),(1411,1094477526070542490),(1412,15839469781),(1413,238048227246106),(1414,1085497264984948905),(1415,977398780709625990),(1417,1040455772629557383),(1418,1121530462063894697),(1419,136905573990569),(1420,3772978849047096969314635392213007),(1421,316941969865886791146456473629),(1422,38689205305894379926560790),(1423,1288077324264357913),(1424,1094498968359362743),(1425,828762948898046099),(1427,70375254491224),(1428,576511335945879578),(1429,1094498968963309715),(1430,1099011915513651410),(1431,157783878352922),(1432,3209999204295301636121),(1433,3209985700644520189966),(1434,856749416570244497907391094810),(1435,102816485294234),(1436,1085497268139204777),(1437,1121528813870252208),(1438,4722762847470307696671),(1439,2028466291749516060052333485178886),(1440,132502963167313),(1441,931027632500442595834974445593),(1442,1292603468309790800),(1443,1288061931101593622),(1446,129207784661197),(1447,129207784562893),(1449,1099011914909311159),(1450,8707921672962785788108),(1451,576510784042164246),(1452,70370824765462),(1454,576493191252230170),(1455,1040432130579177622),(1456,576514084724998173),(1457,38689205292379182997913622),(1458,3247018808627060531226),(1460,11806425149669825175577),(1461,1085494518957400233),(1462,101167352135815),(1464,1121530462130938039),(1465,963872585039691799),(1466,69520909405732027682111622),(1467,100616656593031),(1469,8486331036855090659496),(1471,1067482319605629128),(1472,1288077325875011610),(1473,824256049930616982),(1474,289712427268365160154757873716),(1475,981897978933895195),(1476,950360688727310483),(1477,1121523315976634537),(1478,1040455771153162409),(1480,1121529913046130869),(1482,8560329705974331457736),(1483,1044962121035997319),(1485,121510598541409),(1486,12765561280205473407007),(1487,1080992019110232231),(1488,1121529911972389045),(1489,511805949951477851509452113648690531991618),(1490,106114214731921),(1491,9003105606939157643476),(1492,70373106712624),(1493,36574175471422335386845231),(1494,134156726722611),(1495,41210997066852412905024768521708699798),(1496,10551947485558790660121),(1498,14698414144),(1499,828762948696940713),(1500,73146875104243433854066857),(1502,38689205305894383349112858),(1503,8590467128),(1504,792729753094414482),(1506,1666466560019808338),(1507,69518842685763405895426071),(1508,4464503924087350042638),(1509,8892389113699881304268),(1510,188574834630712),(1511,252561531298705554139634548742),(1512,75264487762133718606119112),(1513,9187541523578440220872),(1514,1085496718383251629),(1515,1085494518957662409),(1516,132506990485680),(1517,133605831155925),(1519,133605831139541),(1521,133605830877365),(1523,1085496717980950733),(1524,8412584586908913606795),(1525,12885639232),(1528,127008761258150),(1529,73450951463264434129682638),(1530,8929066404872709161106),(1532,1085496718115152076),(1534,1094477526137757862),(1535,175934276632641),(1537,8929061901822569136274),(1538,136905573728345),(1539,136905572950073),(1541,828762948562706598),(1543,1085496717980852429),(1544,828762948562706601),(1545,1121521666105204940),(1546,792729752825897095),(1547,1121521666105114777),(1548,1121502421899804825),(1549,136904768413877),(1550,576524531696156754),(1551,842273746773524627),(1553,1121529912375042229),(1554,972895730300797011),(1555,1121523865061089449),(1556,1121523315305275561),(1557,1121528814205862057),(1558,1121528814138753193),(1559,71031845175179849388621963),(1560,1094503917571219669),(1562,475424591429361582716973351048),(1563,1044962122311344343),(1564,3039360),(1565,1085463729074946190),(1566,8929061902373466046503),(1567,9187573053174482428104),(1568,1288059732078313497),(1569,1121530462130856089),(1570,1121529911972421813),(1571,113259361722383),(1572,75264598474123358255087816),(1574,73450729886136926427529384),(1575,9187573055373639614641),(1579,1121528264047395029),(1581,981904030141407378),(1583,1085496716772614289),(1584,576514084792098841),(1585,103375185313602399407587400),(1586,1117025214511390934),(1587,7121271971550816567440),(1588,8486322025257252274310),(1589,995415378108162204),(1590,1288077325875011598),(1592,12416188481),(1594,136354006221005),(1595,32039338462675541940101126),(1596,1085497268072095913),(1597,1094477525197996179),(1598,576527279736946744),(1599,74962256293719262833090758),(1600,1085463728604979342),(1601,4722911471756978610205),(1602,1044962122311000233),(1603,34760233285634986286137366),(1605,8670987648019868237962),(1606,28723388481),(1607,1049465169229701263),(1608,1040428282691272873),(1609,132506990543021),(1610,1288079523287638030),(1611,13651108587333000773682),(1612,1896072624640639014),(1614,8929066404873044705419),(1615,941365585442832528),(1616,98416425255046),(1617,8966135548799832473746),(1618,73146875099735434166681735),(1619,1040432681274695830),(1620,788210208669253766),(1621,1085495065357689003),(1622,8523413684433464967302),(1624,1053944573828915243),(1625,7711671320714378879023),(1627,69823804979450584575099014),(1628,1040450824424702118),(1629,1040455773166624934),(1630,111829918476942290041921591),(1631,15369437304),(1632,9187528012779088347305),(1633,576487143736950822),(1634,11437499272096421175334),(1635,29922832695026112912244742),(1636,133053390676114),(1637,62871743471230694559121424),(1638,8523413693231168536719),(1639,11879317569),(1640,1116992771736477726),(1642,130873009199293903900368938),(1643,1098993769745629280),(1644,1121528813870399654),(1646,13651113095330943262770),(1647,1121529913046163639),(1648,1121528814205796553),(1649,12617969311018801094687),(1650,113262181187611),(1652,1121530463204548777),(1653,1085496717980688557),(1654,8670996659617572446408),(1655,911186135677808726171221499951),(1656,163425616307353245215308726278),(1658,68915892971992665942253714),(1659,132506923434033),(1660,8412526042313250930856),(1661,98967590600734),(1662,864790096045736000),(1663,58035339234529919429312576),(1664,824256600088977543),(1665,102816283992218),(1666,1116998273120755879),(1668,8523413693231168536710),(1669,1094503917571063974),(1670,1094503917638443174),(1671,101716571013289),(1674,995415378779332754),(1675,16376365229),(1676,6862977020473640075402),(1677,15369715868),(1678,1117025214175502509),(1679,1360181098931675174),(1680,129207784300717),(1681,833262149740863630),(1682,1080977169931051089),(1683,68915671624575129729958038),(1684,9150566928848098377817),(1685,833266548525547670),(1686,837755298839748666),(1687,132506923630768),(1688,968374537145409671),(1690,8486321992267675230262),(1691,8412584595155854942355),(1692,71032730812578761746538634),(1693,864740062561566745),(1694,1058470170803527855),(1695,1040457423172321486),(1696,1058448729185837225),(1697,1040445325188653191),(1698,1040455770549117063),(1699,96218610016391),(1700,788221753809838223),(1701,96768768532615),(1702,616566986052672832370374303944),(1703,64684283546847403920375894),(1704,132502963724318),(1705,38689205305893832049811485),(1706,1085496717980590253),(1707,9187577558973266985127),(1708,136903694917816),(1709,70729023428980979902275750),(1710,1053944579802652841),(1711,111225640025577860217970735),(1712,1121502422369714342),(1713,132506923532469),(1715,1896078671618916402),(1716,436884901674221593),(1717,53332488683585),(1718,8892393620597372297385),(1719,114907555831900),(1720,1121528812326559913),(1721,75264635327079107953885337),(1722,70373106704409),(1723,1099010815867715793),(1724,576524531696156722),(1725,16711876789),(1726,1117024664621293736),(1727,136353804386393),(1728,963883580156289113),(1729,963875879346765849),(1730,134704335896755),(1731,1103483076057931942),(1732,96768768655499),(1733,8929061902373466046630),(1734,65289927187896921448718471),(1735,128104850071694),(1736,1044952773643403353),(1737,70730536080009972552138919),(1738,136904567341208),(1739,918845935957803149),(1741,119311374590104),(1742,1121528814205788361),(1743,1085496714558021774),(1744,842273197151985718),(1745,188574364868664),(1746,13208386729564038815782),(1747,1035926881885814886),(1748,8744810635517526139046),(1749,1040432130981994666),(1751,8671001163217602461900),(1752,1058471821681836238),(1753,129207985979598),(1754,7121276478999942758446),(1755,599232499111751435999570624679),(1756,16175112368),(1757,101167351849095),(1758,136905507012792),(1759,9187573055373639614631),(1760,75264635363083714307678375),(1761,4929100957977402469016370397888576),(1762,75264635363083714307678358),(1763,9150666051479267508390),(1764,13892272158),(1765,16644792440),(1766,8707921672960638042284),(1767,1094504467058622643),(1768,963849490866233359),(1770,932341339932188702),(1771,9187523484988258820246),(1772,564555066033151200969620537478),(1773,1116991675178483832),(1774,103372086783084842814472214),(1775,981870491076845706),(1776,8412584595155787833512),(1778,12550733920),(1779,13651113095330339184727),(1781,124806650757288),(1782,8412557571359201657000),(1783,68915413320611904489603206),(1784,103367400738063698075312153),(1785,113643749955257346237980728),(1787,1085463728873414798),(1789,8670811983992216232071),(1790,1094477526137757831),(1791,68915671629080378624761991),(1792,103367622207080622914215958),(1793,102816418168862),(1794,136904030462136),(1795,136903225057464),(1796,824254950485901447),(1797,96218878623883),(1799,968375087236792467),(1800,1040432681274720431),(1802,69823804974949733793865862),(1803,11437499272096421175318),(1804,1022418831984132266),(1805,1121521114201645228),(1806,120409946644614),(1807,616567892008974100318041473176),(1808,824254950418882710),(1809,1026919682631098536),(1810,1761370),(1811,113261778665640),(1812,981870484633411611),(1813,10552519480646496935950),(1815,579421830598376856809151651854),(1816,8707921674059747000488),(1817,9150620988537844391975),(1818,32342123247851515010080785),(1819,1085495067438088337),(1820,11437373169657520111647),(1821,10551803352778528759833),(1822,797233352721899662),(1823,8929061902373466038438),(1824,1441222257086570543),(1826,1026919683100835997),(1827,1441222253865263129),(1828,968367938397724810),(1829,134703060787329),(1830,129666223359703027364331542),(1831,38688024556625135568863249),(1832,120402966142999),(1834,16711983320),(1835,8855301948225745174700),(1836,4868293345967603203088656224075916),(1837,576527277119430704),(1838,1121509569329463449),(1839,1099011913835569335),(1840,3394610777814538207258),(1842,792729753027199111),(1843,10551947470166701629457),(1844,10552654602935479500887),(1845,1441218407722131481),(1846,73449143430113391803678865),(1847,1058470171944239243),(1848,1040432681274515591),(1849,6863017558368784269427),(1850,74962256293718159898493070),(1852,11745468582),(1853,13208337187768711438383),(1854,963873136138584150),(1855,117660294905942),(1856,14698594390),(1857,1026923531458642059),(1858,1058442681200525451),(1859,1058470169058599051),(1860,1914089222441812010),(1861,932341891634380939),(1862,20106601885204116591857456178595725346),(1863,70729798237268071574225031),(1864,117570471193471488694116358),(1865,1121530463808970936),(1866,9187573052624927580329),(1867,7895909072372517560347),(1868,8892294512816187367510),(1869,616567589814480239901418004633),(1871,14362034262),(1873,75264487744095128357609640),(1874,8966135553199758000274),(1876,96768768655375),(1877,579425760714622238660811366566),(1878,6491118844266153752437046743785486),(1879,2176904968926251892750),(1883,470969739345987537323130502859129507495954),(1884,576522881220706321),(1885,1085496718316142761),(1887,1094503917570941109),(1888,117660629778488),(1889,8892393618399221735600),(1891,96768767647783),(1894,12765583798204147130397),(1896,112443752355270242096021554),(1897,1085495067438227601),(1900,576522879072927791),(1903,1117005963795832919),(1906,14698332214),(1907,1734183115005848895502),(1908,932341891634348167),(1909,75264229273503114548084790),(1912,3288653839),(1913,648567827518971919),(1914,936862535503691847),(1915,932341341543014539),(1916,4722659242686028103697),(1918,1950106471098474522),(1920,1121515067961442473),(1921,136905372786861),(1923,932341341542989959),(1926,708148855891274656407001358367),(1928,1049431081818857606),(1932,1121523314097201318),(1933,68915671624570731414888598),(1934,1049458024551973016),(1935,9187577548526832779416),(1936,75264192524147749270519960),(1937,1121528812259319953),(1938,788225053955334286),(1939,842269349196734606),(1940,824254950418817166),(1941,824254950418858126),(1944,38689205310399632579485722),(1945,136903694655641),(1946,98414881103898),(1947,1026923531458732200),(1948,68916815309192502525001883),(1949,1049439880529461417),(1950,9187573047676253159636),(1954,4722803382067117940765),(1955,1121528814138876112),(1957,73148535320217816925634729),(1958,103366589081324454855008278),(1960,38689205305894383684673558),(1961,134702188167317),(1963,8855419025868774957083),(1966,9003038049643661779112),(1967,9150404794861318774800),(1970,1085497268139008167),(1972,1062978719373934731),(1977,4422025862302559067013470593867807),(1978,576493189977055254),(1979,7600896313669523333142),(1987,10552465453950152466446),(1989,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec33b859905c9 0xedc36288d719f6 0x1a41ce839f083a 0x5c4530835906be) (w 0xe2c02880b906c6 0x36c417b40b980a2 0x36c471141719bd6 0x19ea13ecdeb1916)) (q (w 0x5b2172c603083a 0xe6420e867b0b32 0x3fc0d643b7873a 0xee6191832116da) (w 0x1a405c834f076d 0x3a5c47443b780a2 0x17d41be8b7a8adb 0x165c2cc8563172a))) (q (q (w 0x5b46f58171079a 0xedc1c48385070e 0x14405c834f00d2 0x311c692848882e3) (w 0x664697892914c2 0x7f410183bb13fe 0x1a42b48107064a 0x1ac0b88ba5069e)) (q (w 0x6da1dbc0510172 0x141412343cd885a 0x21ac3ed885d10de 0x1894499422d845a) (w 0x64c36f8a9304c2 0x84453085b9045a 0x394091811f0822 0x349462381bd064a)))) (q (q (q (w 0x1bfc35f8f86823f 0x72442d826104ce 0x24a42b18c47023e 0x2e941a783bb056a) (w 0x2e403583b7073e 0x47e0b8805100d2 0x17dc2fe86231265 0x2a4c37e82650426)) (q (w 0x349442d81930dbe 0xf345308929188e 0x362c07280ff1b7a 0xaac10481fd064a) (w 0x1a41db811f04f6 0x2e945bb81bd069e 0x14405c806b02e2 0x22a2034c0510716))) (q (q (w 0x87438486a1027e 0x1b1440d8d1b0932 0xe7c1e9870f19f6 0x3aba05cc39d0732) (w 0x87407c813f00fe 0x159405c806a823f 0x2d6205cc05100d2 0x3409f87790d4a)) (q (w 0x1c2407c800b000e 0x235c3628cfb1a36 0xe741cc839f0e1e 0x21ac09589548247) (w 0x227c4b78921108e 0x2e4091412b91ba 0x15942b3804500a2 0x11e431940b980d2))))) (q (q (q (q (w 0x8b675c87da82e3 0x2e605c82e500a1 0x11402885650245 0x2e605c80690ace) (w 0x23ac41d841f168d 0x209c641886e8247 0x2d62130c3d31b92 0xcc405c42b594c2)) (q (w 0x11d403f83448173 0x209c2a6822c85cb 0x2c644f5422d9b92 0x3dcc4ee86bf0246) (w 0x15942b3812b045a 0xf4c5d2839f00d6 0x26245118a008257 0x1d847668491092e))) (q (q (w 0x211c4f186db0e32 0x237443589551eae 0xf4c09586a511ee 0x14405c839f0aca) (w 0x4ae0348567008a 0xcc66e4854d104d 0xcc40918f0d0fb9 0x1afc7348505164e)) (q (w 0x114035856513ba 0x45409941238ace 0x293c0018009030e 0x161c2fb86670472) (w 0x19ec10784571576 0x319475d8d2f042a 0x6fc0dd85670c06 0x261c08f87fc830f)))) (q (q (q (w 0x297c53388fb1096 0xaac0c381230d42 0xd7c1cf8ba500d6 0x159c02280510172) (w 0x48a08fc12b00d2 0xe7c095811f14c2 0x1a402880b9174a 0x48e116886a823f)) (q (w 0x47e028838b023d 0xd7c155838b030d 0xe2c54d89608257 0x1b6c38c83d30256) (w 0x234c2b28a7f1702 0x159c49d8861073e 0x13fc74d8ddc8257 0x61e2b285671572))) (q (q (w 0x74c109895f056a 0x1d5407c8a8504ca 0x2e0436f86fd0dba 0x263c2b3893b10c2) (w 0x29fc03f812b12c6 0x47c46988610fde 0x1ac0348565073e 0x14405c8ba506be)) (q (w 0x47e1cf82608173 0x4ae1ce839902d9 0x8b63698ad31e61 0x25143f586a505c9) (w 0x22cc41c885d1272 0xe7c68d812a8473 0x14405c8261869e 0x1f6215ac0690aca)))))) (q (q (q (q (q (w 0x1afc696854d1cce 0x4ea172c9dd045a 0x23ac41d8ef3027e 0x15941cf811f05ca) (w 0x187208fc34f0716 0x1c6469783770406 0x399c0e586db130e 0x1ff447d814100fe)) (q (w 0x1a8452f884b12b2 0x15b403f813a868b 0x47c42e87eb11d2 0xf4c035838b068a) (w 0x1a42b285670556 0x2e9405c834f073e 0x48a08fc051056a 0x26cc7154123873e))) (q (q (w 0x1fb4779834593d2 0x13fc17288eb12aa 0xe7c1c581bd0822 0xd121dbcba5069e) (w 0x25643f68ef30a0a 0x159417288eb12aa 0x159409183b70716 0x2e415a839f174a)) (q (w 0x48e034811f00a2 0x84c15e837511ed 0x26f474d8a010716 0x14cc24884971312) (w 0x325436d87190ec2 0x1fe44238f5700fe 0x29844ed886b12aa 0x2e942b281230d4a)))) (q (q (q (w 0x2e41a7839f056a 0x1ac08f806900a2 0xad45d2811f0472 0xe7c03485650ace) (w 0x4ec476411f80a2 0x1fbc03f834f0716 0x218453f82b5174a 0x14405c839f0aca)) (q (w 0x48e034811f116e 0x258415e8f3b1a5d 0xe2c47681cb06ee 0x4ee36d87190556) (w 0x167c27f838b0821 0x61c021895f03aa 0xc8407280ff0362 0x10cc0e48213064a))) (q (q (w 0x263c166826704ca 0x1bf409d896314c2 0x325436e86df0eaa 0x2ddc5d287ef00fe) (w 0x48c13081bd0376 0x24ec4a58a7f107a 0x256c44788b710c2 0x15942b3839f023e)) (q (w 0x14405c834f00d2 0x20545ab880a80a3 0x2e661b8b8a80d3 0x47e28380ed1ea1) (w 0x240c42b880d1202 0x159c2b2825b00a2 0x346f5833c8247 0x2c003888c8277))))) (q (q (q (q (w 0x36f46c54187801a 0x23aa0e5c1e30ba2 0x1a408f883b1eea 0x20542a6822c80d3) (w 0x75603480ed0ffe 0x8b641c8b611271 0x7561c58d7f03aa 0x159412d805100d1)) (q (w 0x1ffc6a9881480d3 0x1440348b7301da 0x8b42b3856504b6 0xe64095841109fe) (w 0x7541a88d1b0716 0x1442b28567073e 0xcc4630406984b6 0x144034885d1002))) (q (q (w 0x1a61cf856704b6 0x1c8a0eac60318f1 0x1a4091422d92e2 0x20440768f7680d3) (w 0xe2c492825b00a2 0x204428889368247 0x20dc5b08e248473 0x96c02882390246)) (q (w 0x239c6728ada84c3 0x10442788323057a 0xd441c583990256 0x48c2b18d1b04c2) (w 0x253c0c3412390b6 0x61e28888fa8257 0x1a447f839f0245 0x48e1a586f080d3)))) (q (q (q (w 0x98671385671111 0x202a133c2b311d1 0x38944924187830e 0x35fc2b18d288567) (w 0x20446728b1e856b 0xb9621883e0859b 0x283a198c2390ae5 0x2b0c6c5433d869a)) (q (w 0xd3e3e28a52868b 0x26f45ed85d90a49 0x130c5d143b79b7a 0x271c238843b134a) (w 0x20b459386c70b76 0x122603f852a8867 0x267a24cc6031b99 0x167e1e2856d9452))) (q (q (w 0x63a30ec1bd0c55 0x53c3f1462599ca 0x64c0c7807f0fda 0x42408581b28c57) (w 0x19761cd8be88cb3 0x16ba338c1bd1e95 0x1c6f746b58b2e 0xe743e246df8016)) (q (w 0x239c0a789268de3 0x1bfe371818f0def 0x31f2383c39f0339 0xbe4173470d8b76) (w 0x1c8e69688ea85f3 0x2c3a3a0c91d06ed 0x23aa279c02b09e6 0x2c8a3a1c8310282))))))) (q (q (q (q (q (q (w 0x36dc6c5474f81fe 0x267c41d477596f6 0xe9c0344779968e 0x1ebe0cd8a6a8f4b) (w 0x1c223d9c9f304c9 0x141c4a247099082 0x11d442347c19042 0x141c47447d18fb2)) (q (w 0x141c41c47d39016 0x141c40a47d58ffe 0x96612c84528fbb 0x2b820d2c1a503ed) (w 0x174405c41f7860a 0x114e1a58dd68173 0x2a223f3c6a713b1 0xd5420847f19b72))) (q (q (w 0x72e1aa81ca8823 0x26ba2c8c5910f79 0x1a9412347bd8d42 0x184e0e18612848f) (w 0x1042414c6a71c81 0x6f40e54411837a 0x20fe3518e5a8397 0x184a12ecdb904b9)) (q (w 0x6c41c14613854e 0x1fb42a687d89083 0x9361268e228fb3 0x91a428c1451779) (w 0x3b45a342478b76 0xe1c1c28dda90cb 0x210c0a2895090ef 0x22be0ed8a4a910f)))) (q (q (q (w 0x371a45ac2d90361 0x141447648b783d2 0x416548b991d2 0xddc5d687de8003) (w 0x2ee2165c7171426 0x4fc1bb4717837a 0x23a65db8b7a9183 0x1c3a4b5cd5b04e5)) (q (w 0x26164448ddb0a0a 0x1ee2a8807b0d6d 0x216a2a8c4df0b41 0x91c3ed42cd859a) (w 0x258a123c86f10c2 0x26be4c589450a0a 0x23ea4ecc34d19f1 0xa5c1dd49e19172))) (q (q (w 0x279e2a6895893cb 0x27b648e8e2910bd 0x36224f9c2271c45 0xb7470749f783b6) (w 0x283e0438e84940f 0x2aa508c3411755 0x2c0a057c0af0306 0x3bd2511c2db15f2)) (q (w 0xe4c2684a2f88d6 0x28fe1c78cfe89a3 0x3ce40ed8d2317f9 0xe3c1c9816300b6) (w 0x290e16d82310706 0x353a52cc2db1d49 0x65c0964a6b820e 0x8d47374a8781b6))))) (q (q (q (q (w 0x129625286529513 0x2a5611982d90705 0x4b20bbc1771205 0x2a2096c1311562) (w 0xe5442540398072 0x12dc175828a9537 0x2c9c4ce8adb08e2 0x5141488ecd075a)) (q (w 0x1b0c392854d14ba 0x1282145c9dd0eca 0x213c1b642eb817a 0x6a40d5864486db) (w 0x29760438df6909f 0x2102550c497192d 0xf52420ca950466 0xa6c4fb489d913a))) (q (q (w 0x2a561258ac093ef 0x76c1394aad8932 0x181c3354ab18536 0x19ae34c8ec28c0f) (w 0x4ca55bc0d51711 0x104a203c403080e 0x10ba566c5d70076 0x126c0a8445988b2)) (q (w 0xeb44e4837682a3 0x1dfa24dc72b0e3e 0x79c74749c98046 0x9e410289f295bf) (w 0x8c41c149f384ee 0x129633384a495c3 0xb74578c4ab0ca9 0x165c2cc862e95f3)))) (q (q (q (w 0x1ad635a8c7e95ff 0x86a338cb8d0ce1 0x94403b41f783ee 0x2c5c15c86508437) (w 0x8c463442518d1a 0x16542cc85f28573 0x2ad655a88c8961f 0x240a588cda90c65)) (q (w 0x53c2994b19829e 0x391c07589969647 0x2c962ca8dae932f 0x2d2604582dd035d) (w 0x2c8a3e3c44b0f8d 0x309a2dfc14f0b7e 0x2c8c42d4b4b8baa 0x2d6e25582e096a3))) (q (q (w 0x2bda3e1c0cd0f85 0x11440204af79caa 0x16a432740418896 0xd6c5ad4b618d12) (w 0x2dc4346864f0ca2 0x27961af89e496b7 0x6641cb839b1bd6 0x1c7c3b28ecc96cf)) (q (w 0x2c9a5b7c3790922 0x1b9a5b8c94b1a52 0x2de62ca81bf0b2e 0x24a44938ecd106d) (w 0x128405e8b4696fb 0x12dc495883710b6 0x15d42b9899d07f6 0x1afc505892916a2)))))) (q (q (q (q (q (w 0x24743e689dd0ec2 0x298c31c85470943 0x39e46f54b8989b2 0x41c71081e9116e) (w 0x2d425c7c05104be 0x26743b0850b05d6 0xfcc3e686ff164e 0x24dc42d855d029e)) (q (w 0x1364494892b125a 0x298c1b886390a8e 0x13d42d742eb9712 0x1bfe2ca85971506) (w 0x2a0e06d8101025d 0x2f62175c2eb124d 0x2f7c2b04b518c06 0x2e265f98583089e))) (q (q (w 0x2c8a5c9c3c918d5 0x2d5c3b280e5184a 0x1aa44874b9993ba 0x1a9c5514ba38d4a) (w 0x20f44b1891d0596 0x28025d9c94b120a 0x1423e1c4f70f86 0xd9c127824b04e6)) (q (w 0x1b242d582fb074a 0x2d865b084fc8d93 0x15d43b78a1316f9 0xe9412780411a4a) (w 0x2d8424884c70ac2 0x1b246118357033e 0x151c2e48bb31746 0xca43308b170d12)))) (q (q (q (w 0x1061b889bd0f86 0xbcc3e2824f0f8d 0x2bdc5ef86510ac2 0x26f45c980410b0a) (w 0x1063308b171caa 0x1af63f386bd19dd 0x161432882f31c89 0x3954020855d0b9e)) (q (w 0x198434489bd162e 0x2bcc08e404185d6 0xbec7188a97088a 0x2e4c5c48af70c06) (w 0x198458b8e55137a 0x21843538b98823b 0x1b264a5890512c6 0x2e8c4938b9910b5))) (q (q (w 0x15742e984050d92 0x1a243e18041023a 0xbac33089bd1caa 0x24a2020c3710a8e) (w 0x1a846ed411d836a 0x1a844b041b58e1e 0xdc4035821d02fe 0x2564350894a85d7)) (q (w 0x47425089268d93 0x128631c854709b2 0x29844db8a610661 0x1041cf84a08663) (w 0x2c5c20e8b5a8943 0xdc402084a10cc2 0x128614388c48083 0x4744948b9b0081))))) (q (q (q (q (w 0x26de5d185728f87 0x24743a08bad0a65 0x1dbc50987770d82 0x161443989b6923b) (w 0x13fc275864f123a 0x24a42b0844f0896 0x1043e18661099a 0x62c2b94af38a8e)) (q (w 0x2bde21485848317 0x13ac500864f0f8a 0xf445798399073a 0x1f0c33084cd0ac2) (w 0x1572579c9270082 0x1f0c28c8af3125a 0x13ac3294af38082 0x17cc54b8deb05ea))) (q (q (w 0x2d6e33089fd0baa 0xb2e5c382cb106d 0x24a45ad891d136d 0x62a48ec66109fe) (w 0xf4c49482cb0ede 0x249c33084ff123a 0x1584225844f088a 0x1043e184cd0a8e)) (q (w 0x2c942ae418b95e6 0x1464579818b0abe 0x216a020c0410f86 0x1f820c5c837192a) (w 0x3052165c7f503a6 0x27bc415451983d6 0x7b40858b028abf 0x20ae1778a1e8f87)))) (q (q (q (w 0x397c0f184f71605 0x26de0ef8f18923b 0x7ae1f481eb0b6d 0x2334408861f16d1) (w 0x187e49488ff1266 0x287e22784451499 0x397a381c3350e05 0x347a579c4c709a6)) (q (w 0x74c46e4b2584f6 0x2c5c70f4b5b92fa 0x134e26384d3188a 0x3ada020c04111cd) (w 0xfec285876101e2 0x2c9c3e68b59133a 0x20dc42d81410b16 0x24a44958927126e))) (q (q (w 0x151c531863909b2 0x162e6c489ee8a17 0x1c0a285c50b1199 0x142a381c7270b76) (w 0x1041c58041072a 0x111422785f28a17 0x313a5b0cbdf0ac2 0x13342694b69840a)) (q (w 0x24a45d1861e89a7 0x17546b68dbc8c3f 0x21cc2c28a530f8a 0x2c5c27f861e96fb) (w 0xd3a30fc06b0cc2 0x26dc30f434f9bd6 0x13ac277864f0b0a 0x112c3408b7d162e)))))))) (q (q (q (q (q (q (q (w 0x158434c838f0726 0x19842a384d909a6 0x2c5c1bf44d39a36 0x134c28e8f3306ff) (w 0x142c33080411a36 0x187e2758a0089a7 0x17dc340837d162e 0x1a641c78393088a)) (q (w 0x2df633084d90ac2 0x131c2668c4506fd 0x134c29e859516fa 0xe2c28586610082) (w 0xdfe02083950082 0x131e2c2869716a5 0xa5470882fb0d01 0xdbc50381b889a7))) (q (q (w 0x1441c786811d06 0x18bc3e185cd09a6 0xb6c26c87c7113a 0x134e227844b15e6) (w 0x2c0c27d86591395 0x2472285c1e91486 0x2eba44ece830d2e 0x4240b3491d85b6)) (q (w 0xe3c44e855f123a 0x346c3e18b8f0a16 0x158426984c71726 0x1045798d1b1726) (w 0x131e020839506fe 0x196458181e11445 0x17dc1c782370d02 0x15842278445143e)))) (q (q (q (w 0x136468d8b611712 0xe541bf839315e6 0x23b2227c4c70082 0xe2c02044c78d42) (w 0x2ffc4de444f889e 0x26f4276832289a7 0xb6c72f83931c36 0x113c020866119be)) (q (w 0x4240d7404186fe 0x2a921bfc3271a62 0x329c1938329057a 0xbec191444f83d2) (w 0x142e6938ded09db 0x26222afc0231c11 0x2a123e1c6a507a6 0x247603f889d83a6))) (q (q (w 0x214a503ca271891 0x2c5a0fbc4a903ee 0x5147304a1f8cc6 0x290e51484e89447) (w 0x24944668b3310b5 0x2a9601281f2950b 0x14ce36d87610a65 0x2bce1b0835b19f1)) (q (w 0x2cce1398c8f04e9 0x2b4e0c7899f15a5 0x2174467889d1281 0x171e0e485c6913b) (w 0x11825b0c07f0325 0x143c39d4b7d8cda 0x361c346450d8a1a 0xb4c707450f8696))))) (q (q (q (q (w 0x2e263088880970f 0x1e742ba84410c45 0x642220c46d0ede 0x39c35b4623827e) (w 0x2e3e102871681cf 0x2e661a58d871d25 0x2e6e0018009021d 0x1cc25d6cc1b1101)) (q (w 0x324a5d7c4b90182 0x94c59d4bb38c22 0xa9c4404b3b90e6 0x1cb43808eac854f) (w 0x2ee622685f6976f 0xa2a22cc44308b1 0x47c411428b8d4a 0x25942b38051128e))) (q (q (w 0x1a843e1898c9777 0x2f0e0f38796977b 0x240a3a8c75109c9 0x21c7934bdd878a) (w 0x3c1c04881b097c3 0xb64065838297cb 0x2fb616c832317d3 0xc8c0f382d90359)) (q (w 0xd541914bef864a 0x2fde0f485b697e7 0x24125fdc2fb06dd 0x125c5944c0180d2) (w 0x30361a483229813 0x298a60ac1610ad1 0x13a260dcba31d26 0x1aec3aa83150efa)))) (q (q (q (w 0x127420c87be8efb 0x3b3429a8ed103ae 0x1e0c3b28a9d0b46 0x15ec38e871f0e36) (w 0xfe448882c715a2 0x298c339890d0b0a 0x242c48288fd10fa 0xe84419814505d2)) (q (w 0x84c5b78652893b 0x12742f985f70b0e 0x28d45728903028a 0x1e8434688330a8e) (w 0xc0417d83a105ea 0x2ecc2dc85d519fa 0x298c439862f19c2 0x12764828ba31212))) (q (q (w 0xbec3d089930d19 0x1dc443847bf8602 0x2e8c4848a630baa 0x4fc42b4b6f920a) (w 0x19043d886c115a2 0x2874163890d0af6 0x19843598abb1222 0x242453186570cda)) (q (w 0x9ca610c9051746 0xd9c0288c3b191e 0x308434d89930d1a 0x6ec48487bf060a) (w 0x238c12786310496 0x2e8c781890b0726 0xe8c4198a63120a 0x215c2b8879a9843)))))) (q (q (q (q (q (w 0x240c3468357101a 0x242434d8a351326 0x2e8c1278bd908d6 0xe8c4198a63120a) (w 0x2e8c3b88c211192 0x1dc65318909120a 0x1efc3b88b6f19f9 0x15a23b8c90914c6)) (q (w 0xc8c13784f116ea 0x23245618b6d16f6 0x1a3451a849d15ca 0xbec17a87a111c6) (w 0x175467e838f0602 0x21cc3178ce11766 0x24145d187710c66 0x29b224eca631212))) (q (q (w 0x2b0c1dc826f04d6 0x335a135c2f505f6 0x1392137c491092e 0x1d541d483770612) (w 0x1d9c3b1872d0d82 0x9ac469826f0fbe 0x9ec49d8f1f00a2 0x252c0a282f50a8e)) (q (w 0x1a3427f86a9107a 0xf54228847705f6 0xbec3468e0515ca 0x28d42ae8a1b0e1e) (w 0x257434d8de51766 0x18bc2ea8ce10c66 0x127435486a712c6 0x93c387426b94c6)))) (q (q (q (w 0x18bc2ea826b0cde 0x1a9c4b18a630c66 0x38d2135c49d0d52 0x30ec4b0806b1966) (w 0x117c4308a970fde 0x286c2b484570902 0x2c5c3878de50496 0x298c2b0866d0f7e)) (q (w 0x112c4a586a712c6 0x1274354895d1326 0x3674494426f84d6 0x19b455d89288753) (w 0xe8c137869b0897 0x257453186a712c6 0x9be135849d0d52 0x81433680511e41))) (q (q (w 0x175431888710536 0xea43df826f0e1e 0x1a9c4b1895d14c6 0x9be24e86a904d6) (w 0x1aa44ae87bf14c5 0x21c21d4c26b093a 0x258c4ae85d50896 0x112a228c6a90d4e)) (q (w 0x9ac353896312ba 0x112e24e86a914c6 0x93c335847704dd 0x1144387844b0d36) (w 0x25744b1826b0752 0x298c24e86a90d4e 0x257c659891c84d7 0x1fbc13b85b500d6))))) (q (q (q (q (w 0x38dc22f845b10c2 0xd5446980ef1252 0x205c17d870f03fe 0x1a2c6098c171276) (w 0x18442cc8a6308de 0x189c30185890c1e 0x2414353896304d6 0x18d2137c26b0d2a)) (q (w 0x1c3a1d4c5d519d2 0x112e60b817b1e66 0x25940358d910911 0x19843f7829b040a) (w 0x17541d48f230c6a 0x21842b3893b102e 0x3772228c5651296 0xfe41d08ad31452))) (q (q (w 0x3a4c27f8585071e 0x24ec076894b0d1a 0x1c3c72582fb102e 0x159c2b2886108a2) (w 0x180c137844b1252 0x1a9c4b186110c1e 0x9ac2cc8a63120a 0x273c432885684df)) (q (w 0x2fac24b8ecd0ece 0xe8447189111066 0x20341ea838f17b6 0x305c2e985851202) (w 0x1a343458c1b1826 0x16645318e4b05f6 0x9ac5d186030c1e 0x2ed2225c26f0d52)))) (q (q (q (w 0x139a228c26f0d52 0xaf41eb8311144a 0x13142c286530b6a 0x2a4407783d517b6) (w 0x7fc1aa8b171192 0x36f43308329040a 0x1754301860f0b32 0x9ac308844b19fa)) (q (w 0x141c5318ba30d52 0x267c3a5431184de 0x273c42b80ed1762 0xc4448883df0eb6) (w 0x11de13785070d52 0x22b43c987cb159d 0xf1403c807f0eae 0x215c3f280ed0a56))) (q (q (w 0x23fc4858f230af6 0x160423b83d70b5e 0x114448183111222 0x180c48685fd0a0e) (w 0x18442258cfd0baa 0x24045318ba304d6 0x5ea188c26f0d52 0x1e641884451982e)) (q (w 0x112c67e8451101a 0x2e8c35486110c1e 0x298c135859904de 0x9be3b983de84d7) (w 0x2c2188c4970a6d 0x21ba12ac24f04aa 0x39f4019444b896a 0x1226222842e88ef))))))) (q (q (q (q (q (q (w 0x127600580071bb1 0x32ac61d45619b3e 0xbec7114589852a 0xd941ae8e228e97) (w 0x1d8e16388f68eaf 0x1d9e0e982c70f51 0x1dc640680ef1191 0x1ff23cdc2ef1569)) (q (w 0xb1c18a47a9850a 0x1f2e3018d4c8f7f 0x296c5c58c2d0b01 0x35dc34848718baa) (w 0x21c47818e26923b 0x5aa50dc4610cde 0x2c003860f078e 0x2cec4398deb001a))) (q (q (w 0x166c3378a1b1576 0x5ae2308b7d10e2 0xca413d826b1751 0x18446b8866f19fa) (w 0x18d4317868f0d12 0x168c1d585e6878f 0x1f343928ae30f1e 0x33e453c86c30d8e)) (q (w 0x2204346857b0652 0x369c1ea8a530cda 0x37ac3e2881b19fa 0x184430786030c52) (w 0x16e457f826b0bfa 0xeae1e385d50ba6 0x168c32083070761 0x1b1c3928ae3153a)))) (q (q (q (w 0x195c0378eeb0d86 0x33f42dc826b0d1a 0x1f1452988810af6 0x37ac5608007001e) (w 0x1754005800d1c46 0x2ea2183c61715fe 0x369c18386298652 0xf1c2ea826b19fa)) (q (w 0x2ecc1d5863304f6 0x9ac54543079af6 0xf1e6ce8bd28757 0x2412183c16b060d) (w 0x9ac5df826b0f02 0x35ba40dc30708d6 0x356455d487384d6 0x206c194887312ba))) (q (q (w 0xeb4482481b860e 0x2b4c475487384d6 0x166c56a47798ef2 0x205c53f89969103) (w 0x265e135890511a6 0x1de250dc55702ed 0x184434d47798dc6 0x33f2385c5470e16)) (q (w 0x9ac38583a3177e 0x1c2e17d8329162e 0x11e4385846f078d 0xf1e2a38881123a) (w 0x9ac43983ad02ed 0x151c51383c682ef 0x2d521e3c3071036 0x1a32237c5f30886))))) (q (q (q (q (w 0x734661447998e2 0x17a421c85910502 0x1f343c7821d13be 0x2b8c2e38c0a839b) (w 0x239c0e686c71162 0x24c42bd824f0726 0xcec35c878d152a 0x19cc5df8329067e)) (q (w 0x24bc441892b0c2e 0x19842c38935047e 0x389c13588ff08f2 0x5ac1e38b4b0246) (w 0x2b8c61e85a2839b 0xe4c49a857b0d8e 0x1a3c2dc8a951262 0x24bc0e6881106ae))) (q (q (w 0x161c5a581231c4e 0x5ac47f84790cc2 0x24920e6c3c704d6 0xf5c07284e109fa) (w 0x16e419485a10dd6 0x1b1c57186890d1a 0x190432286570922 0x1b1c54e892f058e)) (q (w 0xf1c0b581cd119a 0x2b645d4428184d6 0x1a443c0832908d6 0x151c51a85d31252) (w 0xf1c47f892d04d6 0xe4c6158e268677 0x19bc14088e70d2a 0x1a32140c3c7126a)))) (q (q (q (w 0x1b0c392828117fe 0xa0613583c711fe 0x397406a839305c1 0x94432786511e66) (w 0xf1c0e689bd0cc2 0x24d42bd828084a3 0x24bc2f1858504a2 0x1222128c16b078e)) (q (w 0x17cc0328a4f0676 0x9444988ac10c06 0x333c6974281878e 0x19bc1258e270baa) (w 0x9ac47f8ac10502 0x9461e382511262 0x1c9412884d30b0d 0x5ac1e388ff0d86))) (q (q (w 0xd54608416b84d6 0xa061158e2284a3 0x23fa19dc3d90b41 0x53c594433f8aaa) (w 0x16c223cc92711ce 0x134e6e38ccd1b1e 0x53c3228b0b0f61 0x16861158f248aab)) (q (w 0x194a2e3c77309d1 0x31022e9c30105ea 0x9ac53a46918282 0x1e3624086328e17) (w 0x206e31685ab04e5 0x2222440c5751275 0x9cc64885ab17aa 0x2772458c2331d32)))))) (q (q (q (q (q (w 0xe54022491d84d6 0x28962e6863493bf 0xfaa514c139031d 0xd846de43eb804e) (w 0x29b6028852494c7 0x29e64de8c171e3d 0x9ca548c38b0089 0x2a941394a959b7e)) (q (w 0x2ad61278aa584ea 0x15d2381c7030759 0x1a9c76c4ad388ea 0x18242118a4c8d4f) (w 0x2b6613586c295ab 0x3a7a585c5651271 0x50442e4b6f8a9a 0x12dc2b289391652))) (q (q (w 0x2494238846d0a26 0x24ec5b785750ae6 0xccc1358917127a 0x1dbc48088cf066a) (w 0x2a8c4ef883915b2 0x9ac361826b1202 0x2a64234446d9522 0x277e1198ac08a27)) (q (w 0xfaa551c6a11275 0x289413b85b30802 0x2efa1f5c5cd03be 0x2a4451889011546) (w 0xdcc31844018ce6 0x89c2f385fd071e 0x35cc40943738426 0x18c4199860f0d2a)))) (q (q (q (w 0x2a9459983ad1a1e 0x11449f88cf06e6 0x1e4c36187251202 0x25141e9826b0d3a) (w 0xe3c74c437388da 0x1144a0857b06e6 0xdce23689451286 0xdcc53d8f0308ed)) (q (w 0x277c200894907a6 0x11b44a28045128e 0x161c1c788b086e7 0x251402283730b02) (w 0x153c29a437388da 0xe0c24f87390272 0x18fc15e82c9096e 0x1e243c5874d0c82))) (q (q (w 0x19fc33e83ff0b8a 0xb2620a8917127a 0x195c52785471101 0x282c4a48a310592) (w 0x21c450987a7134a 0x2fe439287270e56 0x20e42358443075e 0x27f413d826b1202)) (q (w 0x173475d8c79072a 0xe3c1c9888903ea 0x15e44a3893f119e 0x1142fb85870b3a) (w 0x11b44a285810c06 0x15d42a68b0a8593 0x1cac4928a0b1276 0x11ac1ca83af1072))))) (q (q (q (q (w 0x161c2c085cd13fa 0xffe13d890104d6 0x3aea200ce7d0089 0x11b44a2840107fe) (w 0x114164822f0b0e 0x8be022838b0b02 0xb262a683951071 0x24041e38a3106d9)) (q (w 0x11b44a280450716 0xdcc45989b909fe 0x24ec24087eb08d6 0xffe2368945124a) (w 0x374444e80510951 0xdcc45986e710ba 0x9ec76982ab045e 0x100623689450c6a))) (q (q (w 0xccc1838c171025 0x240441f8ba91292 0x24fc467860f0802 0x18d413d862f124a) (w 0x10061ff846d128a 0x10042e68e7f0089 0x1b1a23bc46d128a 0x251c4a1814315c6)) (q (w 0x8545928ac08a9f 0x74c2a786ed0e02 0x10042dc84771282 0x11b44a288cf07fe) (w 0x8be11783731166 0x25141e98aa31291 0x8be117826b08da 0x3b021b9c26b177d)))) (q (q (q (w 0x54c51843ff9522 0x251444483ff0652 0xe3c548822f08da 0x1160228393008a) (w 0x2f425b804b0e61 0x1d944ce87df173a 0x277435f81910026 0x2c9c1fd813f16b2)) (q (w 0x864554422f8f02 0x6441bc80490026 0x1c644ee86bf16b2 0x140c39d40498f9a) (w 0x1eec5a143ff8a02 0xf1446844018e4a 0x11de1d3870a88db 0x307225bcb3f09c5))) (q (q (w 0xe4c116454f8af6 0xc942d9c1db071e 0x18fe1c5826a8b8b 0x33d4605838713b1) (w 0x25c42d982d105b2 0x164621c85908dcf 0x1b9c380c373121d 0x16cc19385c50652)) (q (w 0xd3419487008b67 0x21c15d45c5845a 0x1712373cd8904f2 0xc842e2c39305f6) (w 0x21ac1358b588e63 0xe141c3822c8e77 0x4e439881db0e76 0xe162d980e50706))))))))) (q (q (q (q (q (q (q (q (w 0x9ac4878a0510d5 0x9cc03c827b19ea 0xe14168831d04f2 0x16cc5f480e512e2) (w 0xc840ed8056870b 0xe041be85c512e2 0xd043804381870a 0xdf41384385921e)) (q (w 0x9ac3e645b399ea 0x139c20f885e8b8b 0xcd4471470187be 0x2ea442b473191f6) (w 0x53c47b473b84d6 0xe74135478992aa 0x6ec30887f08f17 0x1f7e1638b5c8f4f))) (q (q (w 0x123a0b5cbf902d5 0x179448f48718812 0x2aa440c3bf0786 0xee1ea803b0812) (w 0x227607c8567128d 0x22c621582350bf5 0x27f2459c0eb16ad 0x1eca467c2150412)) (q (w 0x7f43cb47b380fe 0x29aa48fc23304ea 0x26c09849438206 0x17c22c409b8266) (w 0x1dc21185f688b3 0x264c12e442384b2 0x264e64c86c684bb 0x35e24ecc2950f89)))) (q (q (q (w 0xdf42af49df8af6 0xe5410d49fd916a 0xe540cf40a98152 0x3382054c2a90152) (w 0x218210dc2b70d2a 0x86a154c86b0d4a 0x36ec10880a90716 0x10343458e070792)) (q (w 0x2d6455586848153 0x1a10dc26b0b8a 0xc7405482b78726 0xc644fe8a8d003a) (w 0x2a616888b50206 0x2a434785d9056d 0xb4445a8319151a 0x139c1ec8bae8153))) (q (q (w 0x1d5421b80810c8a 0x2a2c5ac878f1556 0x9ac2e286c7164e 0x24c46c0857b0716) (w 0x24d448a8883125e 0xacc03889291256 0x39415e85290aca 0x22d408581030022)) (q (w 0x39044aa42b785b6 0x86c32183070a5a 0xf3c292868d0cae 0x1a423584690862) (w 0x377459389b90f4a 0xac6dd80e5057a 0x15a418c81030152 0x1cb43638a9d0eaa))))) (q (q (q (q (w 0xb6c45a810b0dda 0x7340ae87c08437 0xc1e27f87a500d2 0xc1c342ca7d12bd) (w 0x13fc34686570c82 0xaf43638a9d0436 0x22d408583190206 0x2eec4ab421b856e)) (q (w 0x15a431f821b10da 0x27f408582db056e 0x108c665421b916a 0xdf41ca82091df2) (w 0x19b4352868b00d2 0x1f141ea8933090e 0x24a45808b4d0f96 0xb44294856500e2))) (q (q (w 0x2a400e8dbb01ca 0xb6c2c38319151a 0x240a00ec21b116a 0x293c1c5895502ba) (w 0x2a346768e050cda 0x15cc2a687d0856f 0x115c72c8ddd0aee 0x67c12c87551416)) (q (w 0xe5436389dd0bf6 0x1a6c27f826b06fa 0x19b43468a4f0716 0x2a346768b011c0a) (w 0x39415b85690b0e 0x40c05489fd1b76 0xb6c10d85870632 0x22d4085801d0ad2)))) (q (q (q (w 0x257c08f881c803b 0x2a64a888671282 0x764fe801d00d5 0x259449d8c871295) (w 0x17441c98dea833f 0xb4400e85b70b6a 0x7645a802b063a 0x240210dc4491b2d)) (q (w 0xc1e48882b797ba 0x12d2211c4431771 0x6ec26844438726 0x277c3fa4449951a) (w 0xeac03f87f70ff6 0x121e1e9826b055a 0xf430784830c6d 0x844207812515d6))) (q (q (w 0xa6c243806a807b 0x2d2c3458657007a 0xaf422487c50baa 0xc7407282d105b6) (w 0xc64546801d0006 0xb6c2c08cd90886 0x2fe40b9403d863a 0x180c2fb8587084e)) (q (w 0xb6c01e82371582 0xf618c8a8d003a 0x4964ab8cdd12a5 0x5044248cdd1089) (w 0x5044a84173824a 0x2d6455581731086 0x67a0b9c26b0b8a 0x2f420cfc9650d0a)))))) (q (q (q (q (q (w 0x1a0c5368f1f079e 0x190c24b8124846f 0x9ac53a88fe824b 0xc6454685b30887) (w 0x9c413d82d905a2 0x9c618e801d0462 0xe2c1358a8b10b5 0x1ac072827100f2)) (q (w 0x112635287a484e3 0x3424241c4fb0b6d 0x1442b1810e890f 0x57443545b38006) (w 0x161c2fa817311fe 0xe2c26886951852 0x39415e868d0cae 0x96c1be85b3151a))) (q (q (w 0xc6400e803d04e2 0x249a0b9c2db05b2 0x9ac41b8929163a 0x209c250885e8b8b) (w 0x1714435886110ae 0x3940b984ff0716 0xf4138825b0b66 0xf61ca82d9003a)) (q (w 0x43a0b9cd251251 0x3bdc02882718ace 0x2a34001837d09a2 0xb6418c801d007a) (w 0xc661358c00807b 0x128654683571b29 0x376c6da86a10f49 0xd1e1a683470e1e)))) (q (q (q (w 0x13462b185670081 0x22843278539174d 0x76c1a68c0a8b67 0xecc0b6434d852e) (w 0x159449643b399f2 0xe641a683b31a36 0x20021a6c39d073e 0x61c15a89cf13d6)) (q (w 0x1a8441686ed0a22 0xece32b89b4856b 0x64a2e2c0ed133d 0xbd460646379366) (w 0x1f0616a8c0c8c87 0x23b23e5c0ed0325 0x159c49d47d193a2 0x7f45b48d8a9087))) (q (q (w 0x28643a048458396 0x20f4430894b10ca 0x219647688171276 0x255442385711041) (w 0x1e94352886b128a 0x2ac2a2846b10ca 0x19343ac82590bd6 0x83c11b81651b76)) (q (w 0x6741db8f1f0bb2 0x19846de8b9b021e 0x362c15e80cd09e2 0x1440358d61064a) (w 0xe7c1dd8411069a 0x32fc0b683d3108a 0x5961a8838b0ce6 0x25144aa852b1041))))) (q (q (q (q (w 0x1e9435287c310d6 0x252c2958964846f 0x8dc40b893b10c2 0xec03c80970aca) (w 0x1ac5cd819d00ee 0x13fc1e98673197e 0xf241a8839f0776 0x1441c584110a4a)) (q (w 0x33543d8403b869a 0x190410e81d10c36 0x25944b087910d0a 0x1ac476896312be) (w 0x2a7a03bc38b069a 0x196c4c183750af6 0x1a943e188f712fa 0x2fcc15e80770f4a))) (q (q (w 0xf4c1a6806b0076 0xee1c583510396 0xaf4499844900ed 0xec2b384f115f6) (w 0x19b434a861d0cf6 0x7846ab8dbf0cae 0x10440e5884502ca 0xd34035816d07a6)) (q (w 0xd443398cbf0716 0x24a407688428077 0xe7401d4077933e 0x218452f87a48077) (w 0x24ec0768b56812f 0x24a42b285671296 0x596028881711da 0x72e0728f350645)))) (q (q (q (w 0x29843d28165012d 0xe2c1a6806b0076 0x746371807682cb 0x34ba11bc78b13b9) (w 0xc844b083518406 0xddc1bc82bd043a 0xabc11b83470e1e 0x1c6435f814f02ca)) (q (w 0x7644a580770db6 0x14440b803b012e 0xe2c1a6806b11da 0x1c3c383833c843b) (w 0xd3410e805102ca 0x252c03b86bf046e 0x1ac01d809703b2 0x14440b838b11da))) (q (q (w 0x159408e4077869a 0xd3403580770f4a 0x1344527421d8076 0x120430e86670ad2) (w 0xaac10a84990d66 0xcf4028839f033a 0x25e43c5834702da 0x1ac03b87a50d42)) (q (w 0x59401d834d0716 0x159c08e4165843a 0x5941758b311292 0x23ec412839f1096) (w 0x25c03b87a50d42 0x1441c5806b0076 0x131a01dc399069a 0x47203bc17f05d6))))))) (q (q (q (q (q (q (w 0x7fc3a5409787a6 0x5fe0488ca082cb 0x6761a586651d25 0x87667c81db12d5) (w 0x8de3f786a10ff9 0xe74175c3990369 0xd1e09f87b2867b 0x2e7a0e5c1cb16b1)) (q (w 0xf4192434d8b5a 0xb40158b02807b 0x5946f58a488893 0x7fc16d8b070496) (w 0xb6c191832705f6 0x2444550890282cb 0x1266486890b1202 0x15ca263c5051361))) (q (q (w 0xf4190452b8a0a 0x15c62ea8634807b 0x40c0f08353063d 0x7841aa803c8b5b) (w 0x9362cc824c8c37 0x194a30ec05106dd 0x142253c667094e 0x273c0ca466d9c22)) (q (w 0x2ef413541958eb6 0x1c1e01d826a8db7 0x9aa2d9c4d10b65 0xd243a74097812e) (w 0x1d3e3528ad28e97 0x1102228c1bf08a1 0x36e412e44418d4a 0x154e467855284bb)))) (q (q (q (w 0x5aa112c1a70449 0xf2c566416b87a6 0x1af61d386bc8f23 0x1c023d2c3c1175d) (w 0xa6c1f5470189b2 0x5461e0815087d7 0x2efa0e3c6a9038d 0x9ac1d746a38d46)) (q (w 0x8cc13a43af874e 0x1a7e34f870c8d53 0x1e423d9c34b1d45 0x24c7324485890a) (w 0x1f0e2e885848f23 0x1d4639284ff0ea1 0x37aa421cda309c9 0x2b82422c393071e))) (q (q (w 0x1744422416382c6 0x24b6564885290cb 0x21841d68a0d0a55 0x9ec754494190ae) (w 0x25d4020869a9363 0x2a020c59b0b32 0xd3213ec27d1b66 0x1a144c9434d880a)) (q (w 0x1d62202c95f12ca 0x1dd412ec9bd04ba 0x93c0dd81c10726 0x2522ccc2571e06) (w 0x95c12e47758d66 0x13fc6ac425d849e 0x25430984051372 0x18c42dc8f0304d6))))) (q (q (q (q (w 0x95c127863308d6 0x26e427f83c68c27 0x3c0c1358613080a 0x9cc0f381c91876) (w 0x11ac31885b90496 0x95c12785990c66 0xe4c0e082e70012 0x184e01d825d0646)) (q (w 0x3941358a8b1aa1 0x9742c385f50c26 0x95c01d8c3b00f2 0x3c0c2cc824f0496) (w 0x2aac092897e84bb 0x4240dc41258476 0xa1c2e041098216 0x1b644d681910f12))) (q (q (w 0x170655e891e8b33 0x34e2309c2f50f89 0x12941ea45c18b82 0x36a46c4860f13de) (w 0x77c31883e307d2 0x1e262e6829b14ca 0x18ba4bfcd8f1a5d 0x1814237863300aa)) (q (w 0x11be5e580558bf2 0x1baa302c02709f9 0x205c4b3833901d6 0xb44f981329327) (w 0x41427e8021004e 0x264e4c988608043 0x26b6405834111f5 0x77c64282090b15)))) (q (q (q (w 0x16c24d9cf370b17 0x183c3e285cd1eca 0xf5419889df8726 0x159c4d98cad07c6) (w 0xcc616d86ff17be 0x9f41ea85c1196d 0x158c2b38b010dd2 0x1ba616d86ff17be)) (q (w 0x192c1f186b509f9 0x1bfc26888a707aa 0x1ad619c89b487c7 0x24dc4d9c511119a) (w 0x25642a68a9a93fb 0x193c32b88111366 0xf8c1e489cb09ea 0x1bfc2b1856714c2))) (q (q (w 0x26ce16f82db021a 0x26cc5eb89df07a9 0xcc437f8bdf0dd2 0x193c34184fc8663) (w 0x13ac325868c8d07 0x16bc1c383670d06 0x43437f80b90f8a 0x16f205cc2df05b6)) (q (w 0x2e619880b909ea 0x1442c586ff1e6d 0x2e62b389290172 0x1afc3488391106d) (w 0x3ac49387050e22 0x16dc0e485630ace 0x204416d8567119a 0x16dc37f81e50f8a)))))) (q (q (q (q (q (w 0x2e40f5805107d2 0x1b7a05cc0b50ace 0x16bc2db82030726 0x1bfc05c865509ea) (w 0x43637b885a8173 0xec519861d0645 0x152c2a48e8c83cb 0x233449b84790cfa)) (q (w 0x2454493892b1106 0x298442d86c7134a 0xcc62dc83f30b96 0x15d42b7879b02ed) (w 0x11ac35983690342 0x2ecc1ce8a0b0e5a 0x1e2c07189dd0dda 0x8fc19889cb0746))) (q (q (w 0x16bc10186df1252 0x158c24884f50b6e 0x16dc10181e50ace 0x294c27b84f50b5e) (w 0x195432884ab0cae 0x5de05c86ff17be 0xb842db81e31eb9 0x134425584f51b0a)) (q (w 0xcc60bb80b90dfe 0x20dc408854d1175 0xc644938929126e 0x158c2b3805100d6) (w 0x93c28d83678076 0xfa633083a30496 0x10fc0f184830649 0x5dc37f83e90f8a)))) (q (q (q (w 0x234a1f4c3310c9e 0x27f440843f39326 0x38aa23cca6107e6 0x11e2241ce29165e) (w 0x1f142e6820f0266 0x16c43308657057a 0x311c71788e68aeb 0x364359827300d6)) (q (w 0x1545d9824b049e 0x15d40dd83a31b8e 0x2fc41ea8661057a 0x1f141ce836880ab) (w 0x16dc2778055041a 0x2f7c2b185670b62 0x328c06680c70dfe 0x19840bb80b907d2))) (q (q (w 0x341202ac3310c9e 0x2aca06cc43f0de2 0x1f140f78bb30eea 0xda42e68f6486d3) (w 0xda65eb83d50c1e 0x11e60ef805108f1 0xbbc1d689951c55 0x216c47f88e70136)) (q (w 0xe745598079012a 0xe8c4e584ef01b2 0x7bc69083e30792 0xda453084790f8a) (w 0x158c2b3866100aa 0x195c15e86ff17be 0x31c00480050c9e 0xcc41f48ca3019a))))) (q (q (q (q (w 0x23b202ac1770172 0x252c46988171166 0x8ac55240b990c2 0x3d4c57880e2818f) (w 0x38ac3a1819081b3 0x12ac16f865482ef 0xcc60fe8b8283df 0xda63bf822904f1)) (q (w 0xf8e18e84f70ca9 0xfa600280090129 0x12223cc3350d45 0x239c56d82bf058a) (w 0x220c466810d023a 0x7d442d89151256 0x389c2b185671262 0x12607e86610ace))) (q (q (w 0x1984024824f0f4d 0x1fc2024c05501fa 0x6ec308824f0eb2 0x268215fc05509a2) (w 0x1acc4948c47056a 0x1ac028891d0d7e 0xc94072846b0076 0x18c43f88203041a)) (q (w 0xad43d442c58c66 0x311c235892914ea 0x13d42eb84850c6a 0x193c1ea87c509d6) (w 0x14438386950ca2 0x183c01d806b0632 0x10415f821d058a 0x158c5ef80550c72)))) (q (q (q (w 0xdbc0b642b58ace 0xad402442c58076 0x1ac53a8318856b 0x9ec383803b0536) (w 0xb144a18326890b 0x15d636f87c50016 0x10426c82b5090a 0xafc2b385630c72)) (q (w 0x2c543e240498092 0x1245298661140e 0x1045ef84d1057e 0x1262b385630c72) (w 0x258c4c58e6b1041 0xc64376872d02ba 0x240a15ac03b0e0e 0x1afc42b88e3133e))) (q (q (w 0xcc407289dd14ea 0xad4035821d04f6 0xad60dd803b0e0e 0xafe02881071c41) (w 0xad2242c7790169 0x158c2b386390082 0x104215ac2bf0092 0xad42de858b89d6)) (q (w 0x1d6412b87c4856b 0x1afc24d45cb94a6 0x239c47f81771c52 0x9d4139807907c6) (w 0x93c125836710b6 0x1c1c2b185670746 0x1b8c0bb43678076 0x172c1b3857487c7)))))))) (q (q (q (q (q (q (w 0x10426884d9056a 0xad62b385630c72 0x258c4b389991155 0x24b4437436794c2) (w 0x187639888c68aeb 0x237448783351315 0x219c6f9886e8d07 0x24bc6f989368dd3)) (q (w 0x159c19f89330de3 0x15436389a50cae 0xad407e866114c2 0x153411746f78092) (w 0x1bfe1cf8837045f 0x24ac441892911ce 0x1bdc42d8915124e 0xad407e866114c2))) (q (q (w 0x1262b185670092 0x269437886ff067d 0x24a447389330d8e 0x2454493892b1106) (w 0x1ba215aca6110b6 0x1ba64358575138a 0x1542b185670569 0x205a15ac0fd0cae)) (q (w 0x21844a588ed03a2 0xc646af893283a3 0x3943ce8f2b00d6 0x27445ab86c300f2) (w 0x61c38646f18076 0x1bc447b88e3135a 0x216c01d8a61124e 0x24dc53081d1125e)))) (q (q (q (w 0x17f4305827d057e 0x159c2b1846f16aa 0x192c3028f2a830f 0xafc698810b0a4e) (w 0x92c213827d036e 0x182434d85f30cf6 0x2be40c383c90bf2 0x1545ef84d1056a)) (q (w 0x18e4020804908de 0x172a0c3c5670ac6 0x61c2de853d0b16 0x18e402084d10092) (w 0x2c5a024c5670ac6 0x19842de85cb09d6 0x158c31c804109a2 0x155c47f41878ace))) (q (q (w 0x9f605a899703a3 0xad62b185670f36 0x4cc09880370341 0x38c15a80511a1e) (w 0x2d4c1c5839506fa 0x1240f78bdf0ca2 0x2f02213c4f7030e 0xe0c0b3805b1c7a)) (q (w 0x4bc04581a080b7 0x6dc0ee8035005e 0x158c06c805b0462 0x13dc02481ef17be) (w 0x144213864b09ea 0x1241c58049072a 0x244c10f880c80b7 0x1c941d689971192))))) (q (q (q (q (w 0x9ac36386c3134a 0x158c1c580b50f36 0xe540c386570092 0x16e213804900b6) (w 0x192c02d89c31605 0x16e02484f7084e 0xdf41b58d0f00a1 0x19540c3812f8716)) (q (w 0x7be024805b1642 0xa6410381a10185 0x1446c483950716 0x19544f78048843f) (w 0x30c04381a0884f 0x8041ca838b04ea 0x109c118821f03fa 0x16c5ef8051020a))) (q (q (w 0x9f2061c1ef0092 0x1e6c2b18567072a 0x30c0c381058716 0x30e024805b1642) (w 0x12402d8b210209 0x841f64105830e 0x1441ca80d9080e 0x7bc06184fd020a)) (q (w 0x1545ef805b0c9e 0x159c2b186390082 0x21c61a40218092 0x15613982750402) (w 0x16e10382991869 0x9cc02a81dd084d 0x3641c584f100b6 0x4bc1be8bdf072a)))) (q (q (q (w 0x13ac32a8b210c9e 0x14402481870042 0x61c1ca838b056a 0x8427580491642) (w 0xe4c1ca86808043 0x136402080490042 0x862b185670c72 0xe746f54041908a)) (q (w 0x95c3ac40498042 0x1e41f1885a80ab 0x159c13583a31566 0x1042b180510092) (w 0x204202dc0211bd6 0x249c46688e71166 0x1a8c43740c390b6 0x30a06cc79b10ae))) (q (q (w 0x12402d856704d6 0x121202dc5630082 0x39413585630746 0x2bbc68b86490646) (w 0x28ca082c4d100aa 0x144268848d1b9e 0xa4c507412f820e 0x21ac14787da830f)) (q (w 0x4a4093825483df 0x11640d6809501ae 0xc9c1278ab313e2 0x191c0b483231a62) (w 0x2a5c1d1860b0c92 0x41c09785851a2e 0x12402d810500a2 0x158c2b38deb0082)))))) (q (q (q (q (q (w 0x9ca020c02109a2 0x3ca432c83271692 0x10414c802103b6 0x16e56e83ec8093) (w 0x16c27e87ab0a4d 0x64202dc56706d6 0x23b2082c26b168a 0x115423581051152)) (q (w 0x145c09c817d0dd2 0x2a0c06b8af509fe 0xdc0cb80db150e 0x84c6a3826b00b6) (w 0xa6413b807904e6 0x36202dc69b0cae 0x16c07281011516 0x1a6c1d286490cce))) (q (q (w 0x17b42f880790eb2 0x134413982770466 0x160c13581bb0b2a 0x351c0db84ab0092) (w 0x10414c8a0f0042 0x35e0808a8680b7 0x2e406cc79b03a1 0x35c1d240b984d6)) (q (w 0x6ec2b185670172 0x36f41008d47036e 0x12402d820303fe 0x2e60208299141e) (w 0x15cc493854d106d 0x1b644d2876f06ce 0x13fc42d81910dba 0x10bc1e483ed09fa)))) (q (q (q (w 0x377c32b8695149a 0xe5463d86530272 0x1aa411989ef00f2 0x80c6de8d2f0172) (w 0x158c2b3805b03fe 0x12ac024858304d6 0x283c0108d47036e 0x2cca024c0410532)) (q (w 0x16e31986350bda 0x2dfa05cc515143d 0x19843ac80b9162a 0x104010859509a2) (w 0x3d7c0e4870281af 0x9cc3f087fd0fea 0x36e449827b051e 0x36c4b186830aad))) (q (q (w 0x17f42f688ff04d6 0x37ca06dc5830d36 0x1fe47af83ad134e 0x29d2080c7fd0fea) (w 0x404499826b051e 0x36c32b88ff04d6 0x160c268856701ae 0x2ff206dc0490042)) (q (w 0x4060ed88af040a 0x35c082c2391371 0x159c0b9826b0ace 0x5cc06d82bf1252) (w 0x36e02480410ace 0x2ac460585ed1619 0x13f2083c29b03b6 0x13444dc84ff13ae))))) (q (q (w 0x1f444a5412784d6 0x352c013812710c2 0x8cc2f8809500f2 0x159c1398d8904ee) (w 0xa6c1a8826b0ac6 0x124010804101b6 0xa6c083805b08d6 0x842c1804101b6)) (w 0x93 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(14,9187320822455002652810),(16,133605831139508),(25,117660630597718),(28,62871558931738411075223692),(29,1581239),(30,1121499123901980838),(32,133605092655272),(34,14362787926),(36,8966176083945660514479),(40,1425561),(41,1026919682966642856),(42,136905506914477),(43,125356876300442),(45,596758131813980357348623253679),(49,13825957916),(52,824229107063062575),(53,1425454),(54,1288142755609149454),(55,828762946549137542),(56,737310),(57,277328795044833385046067396624),(59,9150639005139001679915),(61,1115169304938632429110081844723050369817632774),(66,163421989087055435124835434502),(75,16174923905),(77,65288783350142316842197135),(83,122407096840672632358789126),(84,8486484176283106279526),(87,7674638254518985408648),(89,1103507265045233832),(90,1761310),(92,1121529912308179113),(97,8043708259927399268480),(99,71032878224385271357874344),(107,1121529913650372788),(108,9150512907648507248737),(112,6863008500583537827867),(115,1012654900665982928595003195398),(126,9003105606937009897652),(128,8966176068551893704873),(130,9150512885654650363984),(132,968374536809668746),(134,119860593377307),(136,117659959230615),(137,29319661219450040407744537),(140,3166841946426044148032764345832170247262806042),(142,16644685953),(143,4722803382067117940761),(145,136903694672053),(146,69290918202838283242896288751320490034),(149,981883686357368922),(150,455612715245090992391564951686),(157,73450656238788712510881960),(158,1012721393541574235948121825294),(161,108203104088588605979025455),(168,2332724718724998253256490438705158),(169,1121529914052772009),(174,7583834159),(177,986391134678147211),(178,1094477526070411414),(181,1121528814138851532),(182,8412544060560386654376),(184,1085497266461581488),(185,131955220938833),(187,10552519497145680912398),(189,1121528812863299737),(191,7637758287066455728262),(195,1058442131310518411),(197,1288142753595351054),(202,1544751716363321358),(206,9187573055923462529205),(207,4908922549543368172644305232871446),(209,1085473625417654417),(210,1819518574713471015),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,1116991675178483841),(219,92918531571846),(220,95117554827398),(227,4464621025927824416824),(229,6789226048229627650074),(230,1121528812863488183),(231,1010270902122921207444747485234),(234,1085496718316282025),(236,1794144),(242,74961924036126762446684310),(245,1040455773166362759),(247,1080943079768596510),(248,1035923583082487942),(249,1035927981128999046),(251,117659959230487),(253,163354646046384696539016463816118745096239),(266,132506923434160),(267,12765628834200420605963),(269,111611974221965),(270,579424854020289055635369484460),(273,10994520702001000833034),(274,262473513392659557448776220682),(278,1080962878159519856),(279,2596396046595079620666413895901213),(283,136349106577424),(284,1117005967486885977),(285,576524531696025650),(286,1053944578930204810),(290,97315369525304),(291,74958713987363625830318110),(294,130304208887976),(296,1121496924341788841),(300,130302598029450),(302,1121528810715930797),(303,1094492919233421465),(304,98967590600790),(307,12482953274),(309,1572993),(311,15827824379233628250182),(312,932328695884038278),(320,8670996634326321684648),(321,73450914551752541345202310),(325,2292159902540304564310505339240477),(326,93696068076206599713513494),(328,576514084724932637),(337,1292596318933803034),(338,1085473625149415454),(339,73148904228073844054827122),(340,16107184158),(345,13825163350),(347,846816881224440323224990384150),(348,69520134529876093897367686),(351,118209782292633),(353,576519582752784426),(354,74961813355662319786721432),(356,7896048690010562191446),(357,8486322008206566809616),(358,10552465453950153457751),(359,282270278373146871828672757766),(368,837769598330101906),(369,1089973376620331187),(370,4746623651983399795855580090941575),(371,1089973376486105234),(373,1116998822004064385),(375,1116992773347090489),(379,68916815340722098231640220),(380,1103514962096447634),(387,846824134927031085112714854422),(392,12765664862997775466522),(396,105565397712943),(408,100617193595030),(411,9187442420744721891414),(413,13208337187768711700553),(414,136352395231361),(415,1117005970171936825),(417,1053948423730757738),(418,1089973376754573478),(419,17833426938439130755080209),(422,131957033328807),(423,9187573048773214306472),(436,8633913992245639692430),(438,576496490189807633),(441,12885434424),(447,64986515114354248252702858),(448,1080966727188471920),(450,1080969471806275609),(468,1121530463808782505),(469,105555196821518),(471,21475369008),(473,1103452285570842680),(475,75264598406561664846864536),(476,828762948696744074),(482,12618090910408166268950),(483,1121528812863611072),(486,8670956114573656211590),(489,16712081601),(494,1468229558448218118),(495,12618090910408166268998),(496,7674777890850203615367),(500,113259563843727),(501,72846304045474638944657577),(505,9150404799263593463858),(508,16309305525),(511,123314123386405015691821122),(512,124528251687765581851271193),(514,73148646198809851159380006),(515,7416487435122425118868),(520,1121515066954801321),(525,1486237360156401674),(526,15235293352),(527,8043744286519219970071),(529,129206643695786),(530,1085494517682217105),(532,75264635322574957832405161),(537,2596448045215476163395107301294146),(539,1630361895557636173),(543,127008761127081),(544,1855545175393804336),(545,13825998896),(548,1094484123408851079),(549,132502694854686),(551,571983612963129092403693576218),(552,1121528812057993369),(553,1121523862846480534),(560,1121530463808970968),(566,846816880043501910492797386774),(571,532528),(572,8120705079),(573,824242854582894622),(575,1121529912375025817),(577,8043483010117646147598),(579,8523413688830437548166),(580,995415378242396298),(581,131955422773392),(582,1067480117562171565),(585,8523413681683813367961),(588,7505090787060779112545626662371378),(589,129361814882706616601763866),(590,8412526041763293757582),(591,12470404365078758055954),(592,136904567341239),(593,12470512453668838203410),(594,133605092925618),(595,133605361361074),(596,963870386016215063),(600,75264524574530681231843358),(602,136905372303390),(603,465522895143708307142464802077541291606022),(606,1121523865061171353),(608,927844339119620124),(611,113643491678320666228826199),(615,75264192537659647664259224),(616,16309264599),(617,614090803558139187331616596134),(618,113259496685702),(630,100617462104214),(633,119310837670039),(645,8412557571358731862166),(646,123314123386405014953541657),(647,1121515066753458342),(649,72543408422209337580191886),(651,1026940026482163865),(652,1040428282691068039),(653,1040432131049119914),(661,12987084355170791555159),(665,1292583676697788442),(670,1121529913650462902),(679,4722888963655520280658),(680,108202698242201286385262615),(681,8892389114798721630353),(682,34760233285631685872205855),(683,6510092344),(686,125359158263965),(687,824254950485975175),(688,72846451628415734097707150),(694,1544784703926820886),(695,7933050312382290796692),(696,1121528812326486185),(698,1116998272918429726),(702,194620672491619),(703,129206173704365),(704,16242262243),(706,15705358563),(707,16242229475),(708,1085495065290580110),(712,33853944677216247882252322),(716,68626263640122990783184016406401507342),(719,34759975017706603835285526),(720,1058442131310518414),(726,824256599686324359),(729,134156727894237),(734,136905506963666),(735,3394610782212584718367),(736,71032730812578761746538665),(737,864741160529420315),(738,10551947485560669724697),(739,1932092074401251350),(745,16309174453),(749,1117024664621465768),(750,1080992019110232232),(751,1117020816129196200),(752,1117024664621220008),(759,130305752514731),(764,129207784546474),(767,4464634540575601393744),(768,4722884455657577725994),(771,9150670557278186627245),(774,1058458625931321514),(777,125356339462312),(778,1080994218401956012),(781,1121499123834757255),(782,9150449853955188408377),(783,1121529912442413234),(785,1288061931101593614),(786,10552465453950152466454),(788,101713416036400),(789,86446239720610822038478870),(795,194065882857486),(799,1532033),(801,100617461899414),(812,1022435325195247754),(813,8855491099955487432747),(814,1026926829188128907),(815,1675405039931916340),(821,1085492869354709168),(822,1040432681274720409),(824,8929264587446643253417),(827,576523978181894170),(833,9150666030035837517881),(834,1053968764360220768),(840,10551947467966604615705),(846,3473536),(847,544997684231733304),(849,8120705080),(851,62126769504303),(853,14351864145614343323654),(854,2941243),(855,14499438098204019736582),(856,14647012050793696149510),(857,1085492868750647441),(858,4722911482202137485337),(859,15089733908562725388294),(860,15089887040847405711394),(861,3449143),(862,510065452324945934145810792495),(863,3514655),(864,3547451),(865,3383424),(866,837768498281513018),(867,3440768),(868,136354072633434),(869,3514649),(871,3318043),(872,3350811),(873,38689205310399632579715103),(874,3514653),(875,6715299456500600873014),(876,3383583),(877,133049564938337),(879,1026919682631073959),(880,70370824765454),(881,2351232),(882,990912328102002771),(883,594269253753459172555980325003),(885,576491542320398358),(886,3539072),(887,1058448728716075162),(893,2941231),(894,3481903),(896,103371201177185291808202822),(900,810742502202245148),(901,12885434416),(903,98967590600800),(905,3547447),(906,106114416181278),(907,8929061902373466005673),(908,3416379),(912,129207784136843),(913,981886983817895994),(918,3547457),(919,1121529913650503862),(921,3187015),(922,14647165200672710262850),(923,3252563),(924,14942313105852063088706),(925,105556874756126),(926,3285323),(928,1414216051008692274),(929,8043618171433854951451),(931,111829881506892948957519927),(933,100617461899411),(934,3187027),(935,1585329197751697425),(936,1445774783236685846),(937,27506309415048039130251290),(938,3449175),(939,9187505471138766872729),(942,1040432681274704047),(943,8966176081197418266670),(944,3416411),(945,8855274888140710928435),(946,3514715),(947,2353044271366085089298874074783786),(948,247616118703174372530829410332),(949,80273610948638),(950,1035908187906162790),(952,7084369463005371957271),(953,3514711),(958,1042415336882693115867868577814),(959,8633913992245169733770),(960,70375254491216),(961,3481959),(964,601711705507443278377498566825),(965,1417345),(966,1085497266461343889),(967,3416427),(968,932341891634372743),(969,3481963),(971,1058448728514674830),(972,14429978688),(973,1116998272919207993),(975,2176968032516785356826),(976,15839494325),(977,1121523315305357481),(978,2028471242300489109506482273075206),(983,869295894494912657),(985,9187559539074045223080),(988,1116972981198831736),(990,4464634536726706651192),(991,11437499272096353927190),(992,1094475326912929942),(993,1121524965713928361),(994,1026919683100868776),(995,132505983885488),(996,9187564037178396377293),(997,1288077324264349710),(998,3408000),(999,16376496221),(1001,7896044216647773003834),(1002,7895909108658951888924),(1004,8043483056850581823504),(1006,8043465016613079294039),(1007,4722884429266077171738),(1011,1441214007528063023),(1016,9150670557827942449320),(1026,810742502202212376),(1027,12549881886),(1037,72846377854976078946623658),(1044,175929444278319),(1045,5030488237823817948158127096774670),(1046,66526963761232),(1055,66524816007216),(1056,71031291808897980798419078),(1057,36573253062157757336453142),(1058,15235244200),(1063,203417369329699),(1064,38689205305894383349358621),(1074,1121524415823896763),(1080,1080983221607956624),(1081,175934746132536),(1083,1116998823010697336),(1085,837749804301860922),(1087,864771402066083904),(1088,199027308986435),(1090,1053905541636317214),(1091,8486484144393913065499),(1092,963869287847886934),(1094,981864992377716826),(1096,80273610948704),(1098,153824247165813226898073070772647151149090),(1100,10551947485560401289245),(1102,8929156439474142699543),(1104,133605831188693),(1105,133605831123122),(1107,1099010266179010764),(1108,70372703944730),(1112,1058470171138973835),(1113,4722776342875020189721),(1114,842273747645841542),(1115,74962256293718160435437736),(1116,963872582959571002),(1118,123615100291544634567647238),(1119,117269494144196338226946082),(1120,1414162721943052317),(1122,3579078226248617820189),(1127,132506923434153),(1131,819754099772031030),(1140,8486331036855090684078),(1166,3506368),(1167,1058448728514699406),(1184,58033162252971208316747806),(1185,824242854582894678),(1205,8633913992795529773222),(1215,8892389086209204625550),(1218,9150548929847785488473),(1223,783705507583754289),(1224,1080959577744744497),(1228,1117019159009239136),(1229,133606502260949),(1230,576514084724908058),(1231,1288079525166702614),(1232,10552654622728702066710),(1233,38688024556625685324677134),(1234,3449209),(1235,3088705),(1236,837722313356206107),(1237,1094503917571219657),(1239,1117024663345430617),(1240,96218407903247),(1242,576527280542253112),(1243,1121523314097250473),(1244,70375254458448),(1245,1080943081916342302),(1246,136905506881720),(1247,75264044968212307621019794),(1248,4722884455657577693222),(1251,544999334170386520),(1252,70729023424472431063023751),(1254,1026937277300465809),(1255,3547423),(1256,576510784042164238),(1257,11142297321521979711530),(1258,828762948495417479),(1259,8966203116540420317386),(1260,72846193157825370428661928),(1261,8855419025868775497821),(1262,3506304),(1264,1117010367815032890),(1265,10551947485560669921311),(1266,869290946692645017),(1267,9150566911255912357917),(1268,1585329197751664657),(1269,1288079525166702606),(1270,119857236893723),(1271,1094477525801844870),(1272,1062978716488294539),(1273,68915671633582329186009230),(1274,1288059732078305294),(1275,1085468127255666827),(1276,1878064270491967514),(1277,100617462104230),(1279,1121523864993988761),(1280,136905506832562),(1281,132506923581642),(1284,963850593868234838),(1285,3514721),(1287,1058442681200550027),(1288,36574175471422335386771481),(1289,3383643),(1290,38689205310399632647012378),(1291,1441222253865246745),(1293,8043645193034236928056),(1294,8892389102701946159248),(1296,8523328107792261324935),(1297,3394610777814538207261),(1298,1085494517749383337),(1299,1876188),(1300,157240564899862),(1301,3247018808625449877526),(1302,3209985700644520189978),(1303,932356183070220359),(1305,1040432131183337622),(1306,125359158419656),(1307,136345415245854),(1308,1117010367546597430),(1309,1544788004408262721),(1310,1121530462063755417),(1311,7084391993653530525760),(1312,1116998272918749241),(1313,1292580927314640918),(1314,1121496924475826326),(1315,14315123807345938333762),(1317,1058448728581857446),(1318,1062978718233223343),(1319,134156593750236),(1320,2176963526167573512214),(1321,136905506963634),(1322,1094504467595583658),(1323,1094503917571162290),(1324,73450582451812418142527634),(1325,136905507012824),(1326,1085463728873414795),(1327,16644055070),(1328,16644964481),(1329,1121529913448865961),(1330,1085494517078286505),(1331,136351656714294),(1332,3247018808625449869326),(1335,1044962120432017583),(1336,1040432130981970062),(1337,8486484121853924925523),(1338,8590467120),(1339,842269348726947979),(1340,616567893005260431327701336248),(1341,1121523315976298665),(1343,981870487116439579),(1344,136354877939814),(1346,7896134305130243047438),(1348,1058470171944280203),(1349,70370824732686),(1351,842274297670213779),(1353,3481969),(1354,616567590663134050083889602730),(1355,15772237997),(1356,131955691233424),(1358,3449203),(1360,111829881547431942942285874),(1362,8486322025807343861928),(1363,102266796662930),(1364,2028404384168011861222355525255174),(1365,3416435),(1366,1085496717980680366),(1367,455616342022563348727372857480),(1369,11745468558),(1370,8486322025257453830312),(1371,116010826260627),(1372,1121523315305160857),(1373,1085492868750647503),(1375,11806492734451232464944),(1376,132506923581610),(1377,12282405030),(1378,96218408665131),(1379,576509136654090262),(1381,13651108582383788974135),(1383,96218677321870),(1384,1414193508872806426),(1386,1058466322714157231),(1387,1612380482799722566),(1390,7416487435123968778406),(1391,70729798237272470224715911),(1393,3449191),(1394,1026942225639629000),(1395,8855301946026721869968),(1396,74962293209726508034818248),(1398,864793395117564060),(1399,1116998273120706712),(1401,75264044855604722401665196),(1402,1085469777194246313),(1403,75264635336085756714516649),(1406,106115020226720),(1407,16175112400),(1408,129207784399021),(1409,1094477526070509718),(1410,136905573728361),(1411,1094477526070542490),(1412,15839469781),(1415,15772459210),(1416,72846414644858892733243558),(1417,1040455772629557383),(1419,136905573990569),(1420,8043645142454151405595),(1421,316941969865886791146456473629),(1422,38689205305894379926560790),(1423,1288077324264357913),(1424,1094498968359362743),(1425,12765561280206010277919),(1427,70375254491224),(1428,576511335945879578),(1429,1094498968963309715),(1430,1099011915513651410),(1433,8597218666330316988586),(1434,856749416570244497907391094810),(1435,102816485294234),(1436,1085497268139204777),(1437,1121528813870252205),(1438,4722762847470307696671),(1440,132502963167313),(1441,931027632500442595834974445593),(1443,1288061931101593622),(1447,129207784562893),(1448,132506923376816),(1451,576510784042164246),(1452,70370824765462),(1453,8855473083357954695207),(1454,576493191252230170),(1455,1040432130579177622),(1456,1288055334031769617),(1457,38689205292379182997913622),(1458,3247018808627060531226),(1459,1022423230030520473),(1460,9187573055373639557289),(1461,1085494518957400233),(1462,101167352135815),(1464,9150566928850178768986),(1465,963872585039691799),(1466,69520909405732027682111622),(1467,100616656593031),(1468,127008962429102),(1469,8486331036855090659496),(1472,1288077325875011610),(1474,289712427268365160154757873716),(1475,968375087236817043),(1476,8929309629489828135026),(1477,1121523315976634537),(1478,1040455771153162409),(1479,8929061901823307538601),(1480,1121529913046130869),(1481,121510666248348),(1482,8560329705974331457736),(1483,1044962121035997319),(1484,9187564043223428407462),(1485,117657945956491),(1488,1121529911972389045),(1490,106114214731921),(1491,9003105606939157643476),(1492,70373106712624),(1493,36574175471422335386845231),(1494,75264561540078071956439154),(1498,14698414144),(1499,1072111387911986405949902807054),(1504,792729753094414482),(1505,8670811988390866698375),(1506,1666466560019808338),(1507,69518842685763405895426071),(1508,4464503924087350042638),(1510,188574834630712),(1511,252561531298705554139634548742),(1512,75264487762133718606119112),(1517,133605831155925),(1520,842269349196734603),(1521,133605830877365),(1522,62568515887658852229988495),(1523,1085496717980950733),(1525,12885639232),(1526,842274297670353043),(1527,6899911046515867697290),(1529,1121496924475957398),(1530,8929066404872709161106),(1531,1040455772025577647),(1532,1085496718115152076),(1533,1116998273120665752),(1534,1094477526137757862),(1537,8929061901822569136274),(1538,136905573728345),(1539,136905572950073),(1540,4722884447410435317786),(1541,828762948562706598),(1542,824258249557745814),(1543,1085496717980852429),(1544,828762948562706601),(1546,963883582505574547),(1547,1121521666105114777),(1548,1121502421899804825),(1550,576524531696156754),(1551,842273746773524627),(1553,1121529912375042229),(1554,972895730300797011),(1555,1121523865061089449),(1556,1121523315305275561),(1559,71031845175179849388621963),(1560,1094503917571219669),(1564,3039360),(1565,1085463729074946190),(1567,9187573053174482428104),(1569,1121530462130856089),(1570,1121529911972421813),(1571,113259361722383),(1574,73450729886136926427529384),(1579,1121528264047395029),(1581,981904030141407378),(1583,1085496716772614289),(1585,103375185313602399407587400),(1586,1117025214511390934),(1587,7121271971550816567440),(1588,8486322025257252274310),(1590,1288077325875011598),(1592,12416188481),(1594,136354006221005),(1595,32039338462675541940101126),(1596,1085497268072095913),(1598,576527279736946744),(1600,1085463728604979342),(1606,28723388481),(1608,1040428282691272873),(1610,1288079523287638030),(1614,8929066404873044705419),(1615,941365585442832528),(1616,98416425255046),(1618,73146875099735434166681735),(1619,1040432681274695830),(1620,788210208669253766),(1624,1053944573828915243),(1625,7711671320714378879023),(1628,1040450824424702118),(1629,1040455773166624934),(1630,111829918476942290041921591),(1632,9187528012779088347305),(1634,11437499272096421175334),(1635,29922832695026112912244742),(1636,133053390676114),(1638,8523413693231168536719),(1639,11879317569),(1640,1116992771736477726),(1649,12617969311018801094687),(1650,113262181187611),(1653,1085496717980688557),(1656,163425616307353245215308726278),(1659,132506923434033),(1660,8412526042313250930856),(1661,98967590600734),(1662,864790096045736000),(1664,824256600088977543),(1665,102816283992218),(1668,8523413693231168536710),(1669,1094503917571063974),(1670,1094503917638443174),(1671,101716571013289),(1674,995415378779332754),(1675,16376365229),(1676,6862977020473640075402),(1678,1117025214175502509),(1680,129207784300717),(1685,833266548525547670),(1686,837755298839748666),(1687,132506923630768),(1688,968374537145409671),(1690,8486321992267675230262),(1691,8412584595155854942355),(1692,71032730812578761746538634),(1693,864740062561566745),(1694,1058470170803527855),(1695,1040457423172321486),(1696,1058448729185837225),(1697,1040445325188653191),(1698,1040455770549117063),(1699,96218610016391),(1700,788221753809838223),(1701,96768768532615),(1706,1085496717980590253),(1707,9187577558973266985127),(1710,1053944579802652841),(1713,132506923532469),(1715,1896078671618916402),(1716,436884901674221593),(1717,53332488683585),(1722,70373106704409),(1725,16711876789),(1726,1117024664621293736),(1727,136353804386393),(1728,963883580156289113),(1729,963875879346765849),(1732,96768768655499),(1733,8929061902373466046630),(1734,65289927187896921448718471),(1735,128104850071694),(1737,70730536080009972552138919),(1741,119311374590104),(1744,842273197151985718),(1746,13208386729564038815782),(1747,1035926881885814886),(1748,8744810635517526139046),(1749,1040432130981994666),(1758,136905507012792),(1759,9187573055373639614631),(1760,75264635363083714307678375),(1761,4929100957977402469016370397888576),(1762,75264635363083714307678358),(1763,9150666051479267508390),(1764,13892272158),(1765,16644792440),(1768,963849490866233359),(1770,932341339932188702),(1773,1116991675178483832),(1775,981870491076845706),(1776,8412584595155787833512),(1779,13651113095330339184727),(1781,124806650757288),(1782,8412557571359201657000),(1784,103367400738063698075312153),(1789,8670811983992216232071),(1790,1094477526137757831),(1791,68915671629080378624761991),(1792,103367622207080622914215958),(1793,102816418168862),(1794,136904030462136),(1797,96218878623883),(1800,1040432681274720431),(1802,69823804974949733793865862),(1803,11437499272096421175318),(1804,1022418831984132266),(1805,1121521114201645228),(1806,120409946644614),(1808,824254950418882710),(1809,1026919682631098536),(1811,113261778665640),(1812,981870484633411611),(1815,579421830598376856809151651854),(1816,8707921674059747000488),(1817,9150620988537844391975),(1820,11437373169657520111647),(1821,10551803352778528759833),(1823,8929061902373466038438),(1828,968367938397724810),(1830,129666223359703027364331542),(1831,38688024556625135568863249),(1832,120402966142999),(1834,16711983320),(1835,8855301948225745174700),(1838,1121509569329463449),(1839,1099011913835569335),(1845,1441218407722131481),(1846,73449143430113391803678865),(1848,1040432681274515591),(1849,6863017558368784269427),(1850,74962256293718159898493070),(1853,13208337187768711438383),(1856,14698594390),(1859,1058470169058599051),(1860,1914089222441812010),(1861,932341891634380939),(1863,70729798237268071574225031),(1864,117570471193471488694116358),(1865,1121530463808970936),(1866,9187573052624927580329),(1874,8966135553199758000274),(1877,579425760714622238660811366566),(1885,1085496718316142761),(1887,1094503917570941109),(1891,96768767647783),(1894,12765583798204147130397),(1897,1085495067438227601),(1900,576522879072927791),(1903,1117005963795832919),(1906,14698332214),(1907,1734183115005848895502),(1908,932341891634348167),(1909,75264229273503114548084790),(1912,3288653839),(1915,932341341543014539),(1918,1950106471098474522),(1920,1121515067961442473),(1923,932341341542989959),(1928,1049431081818857606),(1933,68915671624570731414888598),(1934,1049458024551973016),(1937,1121528812259319953),(1939,842269349196734606),(1940,824254950418817166),(1941,824254950418858126),(1945,136903694655641),(1950,9187573047676253159636),(1954,4722803382067117940765),(1955,1121528814138876112),(1958,103366589081324454855008278),(1961,134702188167317),(1967,9150404794861318774800),(1972,1062978719373934731),(1989,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3662b380d91251 0x293a06dc04900a2 0x83419081078c92 0x842688d2f0406) (w 0x23a206dc0db0082 0x41e1028583020e 0x38cc5e386d70f79 0x24a447f882b1346)) (q (w 0x20aa093c79b04d6 0x214c42b886703a6 0x41c5278657024e 0x36c13d82ad188e) (w 0x9ac02084d10ace 0x1ac02880210b06 0x18ba06dc0d70092 0x233a083c6330412))) (q (q (w 0x36e02080db08d6 0x204449b82391421 0x262a093c92f1266 0x23fc76c8821070a) (w 0x9ac2b380d70f36 0x36c024805100d6 0x4be1a086a28253 0x49e18c8567024d)) (q (w 0x205c14383411751 0x9ac093896312ce 0x36c02880210b06 0x12403581290632) (w 0x2bc623404981ae 0x1c9442d859900f2 0x1a6c22683a5075a 0x15da057c26b114e)))) (q (q (q (w 0xeb43958a0b0472 0xc64057863508d6 0xd54106820b1252 0x192410e806b0652) (w 0xcc41938b03064a 0x165426885630ace 0x16140f1826b0376 0x10415f80210092)) (q (w 0x20441a08936815f 0x1a6c2fe89330d7a 0x1ac32489290632 0x8241068d890642) (w 0x30a42da85b90b9a 0x2bc27884fb0cb2 0x13442b382bf03c6 0x8402485850082))) (q (q (w 0x36e2778a5a815f 0x49e4db84ef0d1d 0x159c06141298ba2 0x2bc13581698ac6) (w 0x2ea44d889d083a3 0x249c47f833f11ce 0x77c094826b10b6 0x159c0e880511aba)) (q (w 0x1242c280410ac6 0x24da094c0af0042 0x195c27f833f136a 0x12ac2d4865309fa) (w 0xdc73681af0422 0x2bc13585670a32 0x36246488e490252 0x1242c2804103be))))) (q (q (q (q (w 0x68455740378042 0x9ac4dc89288253 0x60409941d182e6 0x4a40e884ff1b1a) (w 0xdc04a83e9006a 0x362464882771c92 0x1242c281df0ace 0x68201bc0210082)) (q (w 0x13bc09a81330302 0x81c14c85b509f6 0x1040ef80370412 0xde01080490b0a) (w 0x4d647f85571251 0xde057803701b1 0xdc06cc3290269 0x36c4db40378ace))) (q (q (w 0x161402080370ba2 0x204201bc0210092 0x23fc14388cd1ad2 0x1ac49985671252) (w 0x2bc2b3803700a2 0x1acc05c8104806f 0x1fa4156863508d6 0x204407583331c9e)) (q (w 0x216c49488cd11fe 0x17343c4805100d6 0x1242c280af006e 0x842ca856704d6) (w 0x47408240378082 0x2894028846b1252 0x16542b385850f12 0x8402083d30556)))) (q (q (q (w 0x1acc6334049806e 0x34bc1cf8667041a 0x165426888cf149e 0xdc02082ab0042) (w 0x1afc0bb40af8092 0x2e64dc89dd10c2 0x120c47685ff11f5 0x13f427f80b914be)) (q (w 0x392404a8079004e 0x191c2dc8d8f0426 0x34bc50e89f10cae 0x159c1c58603149e) (w 0x2e941e984d10ac6 0x14402d846b16ce 0x8402485830076 0xdc02082ab015e))) (q (q (w 0x16146c98eaa804f 0x221c1bc40498376 0x2b8c36087230b4e 0x16e36386ed0f02) (w 0x16c57185a712bd 0xf5c56e81c90d8e 0x199c28b84fd07aa 0x1d434d84550c8e)) (q (w 0x8d42f685f11c92 0x15e426885630426 0x122c5b381bb0b2a 0x29842b38ba502e6) (w 0x1242c180d7004e 0x14414b835f0716 0x16e01b80210082 0x194c20984f7080d)))))) (q (q (q (q (q (w 0x1a541ea80e30a2e 0xb844f884a50c12 0x8040ee83e9012a 0x16c13982750406) (w 0x2d9c245838b0092 0x1445d2835f052e 0x10401085950ace 0x16e01380370076)) (q (w 0xec0138a6102d2 0xdc1c580d7006e 0x2be1c5803680eb 0x298a05cca610185) (w 0x161405780b90ba2 0x842b1856700ea 0x9c01b803b0082 0x1c94439402180b6))) (q (q (w 0x9ac1918a410d86 0x194c1cc82fb09ee 0x9e010866905ea 0x8417a861f1af5) (w 0x82013c027006f 0xbfc2b740418732 0x8417a865305f6 0x8403ac66900b7)) (q (w 0x13ac27b8132815f 0x30e2e980208173 0x8406182ff0171 0x2bc050802105f6) (w 0x2840d0805a8143 0x16e01086690082 0x10401081a100e9 0x249c2df88e680eb)))) (q (q (q (w 0x1c8c71488a88143 0x9d4109885b0142 0x124427584f70136 0x194c1c782fb05fe) (w 0x842b1856705ea 0x16c028804104d6 0x16e010866900ea 0x2dc42ab85c31651)) (q (w 0x124450d879b04d6 0x1e6c33482f50ca6 0x10401380210ac6 0xe8401b805b016a) (w 0x13dc27640278042 0xde013802105aa 0xb5401b86690ca5 0x2762010c021004e))) (q (q (w 0x2f9413c40278536 0x17cc12685fa806f 0x191415e8a328083 0x16e31c85790b0e) (w 0xd243a589d500dd 0x26e6bf84e480eb 0x28646c80f910cd 0xce019803b0089)) (q (w 0x142057cebf0e5d 0xa6c2b840b9954a 0x35e2dc8ad68187 0x36e42d8ce31199) (w 0x892082c2350dcd 0xddc1ba804d0482 0x20041a0886e823b 0x4661fd8118826b))))) (q (q (q (q (w 0x33ea0b4c29b1821 0x261a0bbc2930532 0x60648688db157e 0xaea0e8c05f0911) (w 0x7760df81c315fe 0x63a103ce290e85 0x198458b42118a66 0x9ac1d6880c843f)) (q (w 0x90607c88cc844b 0x384468425596b2 0x9f610f834e81c3 0x16d2156c29b1d75) (w 0x78e0f18bfd041a 0xad664a8c6d105d 0x25f2170c0f911c1 0x26244aa89831542))) (q (q (w 0x142440042ff928a 0x206c2fa435190de 0x12721afc6310c66 0x3c6a1b3cab30c86) (w 0x10f42f2436b9c42 0xbec1a74377886a 0xe164de821f1caa 0xf8e47a857b11e5)) (q (w 0x26e21f6cd3511b5 0xd2467e43fb8a0a 0x109e4f786ee880f 0x29e21c2c0550709) (w 0x83c788442f8cc2 0x10f62b28902886b 0x115661889ab07a9 0x116635c87b70cbd)))) (q (q (q (w 0x11be01e8cc90641 0xc62242c14f0a6d 0x53c42b44898076 0xd24029448b8076) (w 0x40c2d6831f094b 0x2c7c1bd880d057a 0xec48489cf0d82 0x238c13586ed0426)) (q (w 0x79c783809304ee 0xec42b803b10fe 0xec245843c86f7 0xdee01d88e306f6) (w 0xdec21ec48900d5 0x12260498bc286f7 0x24041bd887f087a 0x1f3c604448b8076))) (q (q (w 0x42f380bf0bfa 0x180434e84190f26 0x160431d8b131216 0x23f413583051222) (w 0xdc4008890110fa 0x195c01d8903121a 0xbec4f9441985da 0x1064268cdfd0957)) (q (w 0x84c049803b1212 0x134220cc1e71e0e 0x1262268c1e70126 0x13442c08b131872) (w 0xec484826b0832 0x2c4c2a7890a8833 0x243413589110b02 0x244424b84190076))))))) (q (q (q (q (q (q (w 0x2404484890309a2 0x122c21e85650076 0xec480887f06f6 0x1066168836e86f7) (w 0xc9c19280310416 0x20b2105c03b005e 0x10f64c58963135e 0x1aa245c547144d)) (q (w 0x289c309449982ba 0xf2420582e489d7 0x379c49e42e58006 0x164c2c6894d12e6) (w 0x138e28284e289db 0x1fda092c1250f99 0x21a2277c7f51542 0x13d6433885f1542))) (q (q (w 0x13de3fc807f10d5 0x13f64ee89b91c99 0x1fac3fd84ef0fd9 0x1ac3e6836d1556) (w 0x160458982451dd2 0xc9c5818329057a 0xdec01d826b064a 0x13be2b28003000a)) (q (w 0x1f6c3eb811f0fdd 0x13d228ac7eb0fda 0x31345b6886d057a 0x2edc1948dd100fe) (w 0x1bb43e68aab06da 0x1ac142803b04d6 0x14401d826b0a2a 0xdec27781e703da)))) (q (q (q (w 0x186c2b28003000a 0x340c1c88dde89df 0x7401e834b000e 0x159400184ef0052) (w 0xb1200ec4a10c36 0x37f40f18aef05f6 0x2e5c58985970b02 0xb16028803b07ce)) (q (w 0x1fc5b080e5176d 0x1afc142836d026a 0xdb64ee86ed0a2a 0xec135806b00a2) (w 0x1594001800506f6 0x77401344ef803a 0x282c4f4846b0702 0x9ac4ee851509fa))) (q (q (w 0xaf40cf82d10076 0x3946bf8dfd16da 0x9ec01d826b0c52 0x2fbc20c8326833f) (w 0xc01d819f1e56 0x34020cfc1e704ee 0x16020cfc19f06fa 0x2e5c589859709a2)) (q (w 0x24c0f38f07033e 0x141bd801d09de 0x37b200ec5650006 0x165c1928327041a) (w 0x7761068bfa833f 0x12240288b970076 0xdf45b64419803a 0x189c24744198832))))) (q (q (q (q (w 0x115c20584230bee 0x18cc1c982b08817 0x4d2158c03b0b9a 0x2ea428a86bf16c2) (w 0x9ac158899113ba 0xac6028806b0076 0xec1928aef033d 0x11a42f582b0833f)) (q (w 0x39401184190816 0xc002837b033e 0x2e5c24480510aca 0x2c4c00e81ed07ce) (w 0xac64c88ba8833f 0x67c01e85c90652 0xec13581ed172e 0x1224001800506f6))) (q (q (w 0x2c046ff419f803a 0x33ac158440b807a 0x102c194834b000e 0x186c01d826b0b0e) (w 0x340c1c881668563 0x37f416d834b000e 0xc30d84a10562 0x9ac1b642b1800a)) (q (w 0x1440cf82b10076 0xdec00e848900d6 0x762b28003000a 0x5d40be8e570159) (w 0x17ac583862f02ce 0xc01d84690be2 0x11246fe808d000a 0x259c5d58962815b)))) (q (q (q (w 0x251408f895482fb 0x1cb43f3822510d6 0x2a40be85770eee 0x774056846b0902) (w 0x2bbc7528d7f0b0a 0x37f416d80510652 0x141bd803b04d6 0x1ac00e85650006)) (q (w 0x259c50888168153 0x35fc4dc843d12be 0xec135846b0902 0x74001800506f6) (w 0xd040be40ad80d6 0x39aa0bec967102e 0x21ba0cfc6ed0e5a 0x25244ac81dd823e))) (q (q (w 0xc002837b033e 0x67e2b2803b04d6 0x5f40cf815d1041 0x35fc001800506f6) (w 0x20741a081c682fb 0x5f44c0897d12be 0xc002837b1afe 0x20946f8886e82fb)) (q (w 0x67e4a4898d12b2 0x1ca0bec17d00d5 0x2c9c1ec843b0a92 0x35fc40b83df1372) (w 0x203c411891d0ee6 0x20544098819103a 0x7404c803b04d6 0x1002039c6170aca)))))) (q (q (q (q (q (w 0xec1358d7f0d86 0xc002837b00e6 0x25640ee8966844b 0x5f403982251292) (w 0x159401d826b015a 0x13f2039c0510152 0x12046be8d7f03c6 0x159401d826b08d6)) (q (w 0x82c0728a21172e 0x1cc1f3808d03da 0x2f3470040a9803a 0x20844a289550682) (w 0x27ea056c9891316 0x109462f80071bda 0xb14685815d015a 0x82c2cb80e50152))) (q (q (w 0x7b41f38b971442 0xec135806b00e6 0x1594001800506f6 0x1782039c01d011a) (w 0xd0440240a985ca 0xca4190819f05a2 0x141bd8d7f1752 0x9dc13d8f270006)) (q (w 0xec13589dd0ee6 0x23403981e71e52 0x1452c8565003a 0x32040548b970b0a) (w 0x37ec2b2808d1e52 0x2a603981e7003a 0x14c6f68349063d 0x253c4c283de815b)))) (q (q (q (w 0x2b40e2893f12ea 0xc4581802f07ae 0x27743b980a90206 0x3c1c79482771e4e) (w 0xec135807303ce 0x7600e808d0aca 0x7401e83931bfd 0xdec01d8372805f)) (q (w 0xbc1948003000a 0xbc250801c805f 0x34642508006803b 0x24c0f38003003a) (w 0x8146de8b8e805f 0x9dc00e802f0412 0x11ba017c09303ce 0xbc1a5832105aa))) (q (q (w 0x144017c1e7000a 0x2dcc5ac88548063 0x21ac7488b1e80e7 0x23aa046ca17117e) (w 0x15940398b731e9a 0x9ac47687d31ad6 0xcc001800506f6 0xec48e87730062)) (q (w 0x227c0464073803a 0x29d4410892112de 0x1cc376872d02ba 0xc002837b0022) (w 0x247435f80310066 0xec135802f00d6 0x1dcc2724031803a 0x2360028ca480e7))))) (q (q (q (q (w 0x2bfc16a825d000d 0x78466480a996da 0x2b65b6801d000a 0x2a20bec00508dd) (w 0x2a6056817d02a6 0xf1c30886870c5d 0xec1a58355000e 0x2a62b380a915fe)) (q (w 0x2b601d84ff0399 0x2b44dc8cb314e9 0x159c1bd802f00d6 0x1400180a908d6) (w 0xc2017c03b04d6 0x243a017c02f0ace 0xc648287e513d2 0x592054c00315bd))) (q (q (w 0x2c8475280d3019e 0x1a841a140ad85b6 0x24415c415384d6 0xa54139417d8006) (w 0x2b9a0eec1e7044e 0x8346e341e1837a 0x40c04641e38b62 0x7b627f8ce2811b)) (q (w 0x3a92105c23114e1 0x6ac2f3422585aa 0x1b6c4b241ab834e 0x237c44e8b588563) (w 0xac40a789350076 0x255c1c588f910da 0xae62b289348563 0x57446142b18562)))) (q (q (q (w 0x1e32162c2b11222 0x2622168cf231712 0x35d441142e582ba 0xc7e158826b1222) (w 0xec41a08f471319 0x15cc3bb872d19ee 0xd0e158891104d6 0xd0c2a38d630aa5)) (q (w 0x2cec5d6434392ea 0x26945a1898d0b92 0x1bb45b5872d0d8e 0x244413583430b02) (w 0xa9c16843438562 0x38fc5bd42a79e46 0x7c4153834b071e 0x2d0c4c68f23005e))) (q (q (w 0x1b1c36189a50e4a 0x244413584810686 0x244446182e50562 0x7344c441f18562) (w 0x13fc288898d058a 0x237c158882303e2 0x1c2a0e6c935063e 0xac448887fb050a)) (q (w 0x1444b281cd1186 0x7c665086ee839b 0xa1601480230f2d 0xa9e0dd820312d5) (w 0xd9a158c5671269 0x208c46f80791c42 0x39407680f90322 0x25d44ee8b590d7e)))))))) (q (q (q (q (q (q (q (w 0x7364b286db039a 0x7360e682b1128d 0x53c158c2b912ad 0xae61ca81cd11f2) (w 0xae442481410561 0xbcc51941cd839a 0x7360e6886c8563 0x2792073c0e70a19)) (q (w 0x7a460f42b98332 0x7a42b38114858b 0xb466a180091b12 0x7f610481fd0b69) (w 0xdca172c24f1c31 0xb94708431f874e 0x23fa172c1e904e6 0x8cc0f482d9006e))) (q (q (w 0x1c8443f40378076 0x1bbc17280cb0abe 0xec11980371466 0xc1c0a78194806f) (w 0x2a2c42b41959206 0x9ac538834380f2 0x28cc1b3c0e50076 0x241431b852a86db)) (q (w 0x17c448985450a8e 0x9ac2b28d091c36 0x240411580e51c22 0x32c06781e906fe) (w 0xdb411a885710fe 0x360a1b9c03b1466 0x295c0ca437b8076 0xdc471837306f6)))) (q (q (q (w 0x33c0f4837f01ca 0x21fc07f880d10ae 0xec519836d046a 0x15b4183437380f2) (w 0x203428488571206 0x244c5968bb51202 0x814711834b05fa 0x33c07f837304ee)) (q (w 0x8ac11a837f10fe 0x238c0f4890906da 0x28cc072803b006e 0x142463e43079c22) (w 0x24042dc8e1b1226 0x34642da85b7101a 0xac01181031a62 0x384419483070006))) (q (q (w 0x7a401d826b1466 0xdc6648307806e 0x1e41eb8a6886db 0xcc4106827714de) (w 0xb4c0668d8b06de 0xc1c01b81e90076 0xec480836d022e 0x33601d88570ce6)) (q (w 0x159442b80ed0329 0x33f468c807911fe 0x241698d8b06aa 0x240418388e303d2) (w 0xec0668913006e 0x22f455581ce822f 0x215c1098b5d0f9a 0x41443f80110abe))))) (q (q (q (q (w 0x6f40e082e91732 0x244c08b82e71806 0x23f443e826b019a 0x238c2f181e90b3a) (w 0xdc0e68307057a 0xec4808d3b0076 0x240c24b85548023 0x15e447f856510ae)) (q (w 0x362c013835703c6 0x238c0f4890905a6 0xdc0e68307057a 0xc1c664803b115a) (w 0xdc008880d1202 0xa0201bc03b115a 0x1d7413982f306a6 0x2424008880d006e))) (q (q (w 0xec456830703d2 0x35141068dc28023 0x7a401d875d04e6 0x33f41298a54806f) (w 0xb5401b820900a6 0xec4848d0d0b06 0x4201bc30703d2 0xec45680370f32)) (q (w 0x2fdc22e86328023 0x23fc3ae81e903c6 0xec45680110b02 0x33601d88fe806f) (w 0x32ec42b87cb1201 0x203437689cf019a 0x9ac01b80cd86ae 0x442c0807903d2)))) (q (q (q (w 0x36a401d88ad0eba 0x22b400881e904da 0x13cc09140378076 0x13fc287411797ee) (w 0x45c65d8901158e 0x16045fb83d704d6 0xec45681e90022 0x1414515411781ca)) (q (w 0x240c42b8905029e 0x23fc65d85651202 0x39408b81959226 0x1dfc02980091806) (w 0x238c338803704ee 0x2fdc1eb81e91212 0xec45680110b02 0xec51f403786fa))) (q (q (w 0x6e407f8aee822f 0x6520e7c03b047a 0x2e3408b88e301ca 0xf5c01b8a331c22) (w 0x7a4008858117ee 0x9da08bc03b115a 0x9ac1a580530686 0x28cc07281e91212)) (q (w 0x160401b8e11171a 0x45c01d88ad0022 0xec4568367006f 0x9c06681e2822f) (w 0x45c6538a3305e6 0xdc538827300f2 0x7a4484826b0b02 0xde01d8011115a)))))) (q (q (q (q (q (w 0xb7451980e50755 0xdc049809110fe 0x33601d88ad10ae 0x38443ae82d5004d) (w 0xec06688fe822f 0xfec6de8912819b 0x1f94135890508ea 0x23fc1f289010076)) (q (w 0xaec104820514de 0x29c41248037121e 0x22b40f480cd04ee 0xc13841958076) (w 0xd240f1c8ff0012 0xb545198909022e 0x9240ca829b19fa 0x7a4066827714e2))) (q (q (w 0x94e01d88ad006e 0x215c48084911791 0x94c3bf837f1cbe 0xbf41a48913101a) (w 0xa6c67e82d5033a 0x9dc1248195022e 0x7a448480cd14e2 0xec01b8011115a)) (q (w 0x1dfc2558bfc819b 0x65603c803b1212 0x67601d8205080d 0xaf45ae85651631) (w 0x43c47f819d1c22 0x924109826b10ae 0x238c004800304ee 0x7a401b81950462)))) (q (q (q (w 0x22b4066807914e2 0x370a0cec03b0022 0x29c401b8a330662 0xec45681e904ee) (w 0x440ca8003033a 0x7a40668079006e 0x23fa0cac03b115a 0xec1048a6f07ca)) (q (w 0x6760f4807904ee 0x97c51981e306fd 0x6540ce8cfd05aa 0x1e453882770492) (w 0xec45681e9019a 0x7a456140cd806e 0xa4c14c8cfd032b 0x676066803b115a))) (q (q (w 0x386a0f1c03b17f5 0x3fc3ae81e30496 0xb741bf8d091466 0x9cc6c4803710fe) (w 0x14640f48277011e 0xec45680cd033a 0x397c28483b283c7 0x78c1aa8d5d1226)) (q (w 0x33c07f8901101a 0x21fc16e8a3306fe 0x9cc6c485190652 0xdc066819d0eba) (w 0x9ac45681e90022 0xa9c31a40118076 0x33147638374806f 0x33616387130d82))))) (q (q (q (q (w 0x6762a4854b148d 0x1a9441283d31041 0x234a0f1c8170d42 0x252a124c8dd0d4a) (w 0xfca129c9550d4a 0x3bc46e425f964e 0x1a842bb426d9042 0x196c3528cb084e3)) (q (w 0x1de035807707a6 0x54e4b086a502a5 0x1de12d807704d5 0x1da140c3d304d5) (w 0x9aa03bc26b0716 0x1bec0a141e383c6 0xb4e582814393a6 0x112059c59b0165))) (q (q (w 0x179c01087951dfa 0x157445082070af2 0x9ac01d83d5146a 0x1c241a387f285cf) (w 0xabc152800d0d8a 0xa96135827b0556 0x1614319869501f9 0xb8c0da82a5144a)) (q (w 0xe7c1ce83d3154e 0x1dc135803b0716 0x120411b42a585ea 0xa9452f807f012e) (w 0x23ea152c26b07a6 0x112183c8ed0d42 0xec717856318da 0xdd438f86bf04d6)))) (q (q (q (w 0x297c18382bd00ee 0xe2c1cf83d314ce 0xa96152826b0076 0x16f42c284291bd5) (w 0x2a9c17180d50cc2 0xec530838b073a 0xa9406ac2f504d6 0xb8e32a81cc854b)) (q (w 0x9ac1e9861105d5 0x31e43d081b485d7 0x1e2c175826b07a6 0xf5c54085b50b9a) (w 0x3b9c53481c903a6 0x78c02281f71afe 0x8dc03f80510ace 0xec533807704b6))) (q (q (w 0x9ac1e98a5f012e 0xbae1cc826a846f 0x2dd20c7c2a3031d 0x2ac12c821b0006) (w 0x78c0758ee700f2 0x74c13587af073e 0x175c106820f1502 0x184417581b5084a)) (q (w 0xabc769878d0902 0x299c03b8a5f046e 0x25c135803b07a6 0x369435683748157) (w 0x19a40e6420f858e 0x8de19e826a8437 0x18ca12cc26b07a6 0x228c3288abb0d26))))))) (q (q (q (q (q (q (w 0x17f423e82e6855f 0xabc2c28c79144a 0xec533815314be 0x18fc15587c7037e) (w 0xc1a157c26b07a6 0x2a041c581d3041e 0x299c59c8c790b72 0x83e13583d30076)) (q (w 0x73410786990155 0x25c0558259055e 0x2ae152807702a6 0x83e47b86a511d9) (w 0x96642386a51079 0x8b611686a50e1d 0x994165828916b5 0x1dc135803b04d2))) (q (q (w 0x1a9427b42658156 0x1fe154807f0fde 0x1d9c194865705a5 0x179c1df861903f6) (w 0x1be42c7878f0bd2 0x19cc4e9857b0286 0x257c352897c8287 0xb2e09f82a8855f)) (q (w 0x9ac055803b0491 0x50c5bc896885a7 0x1fcc5298289039a 0x16544b6897111e2) (w 0xa9403b825b0076 0xb4c135838b0156 0x198457b834e8513 0x1f466342e794a6)))) (q (q (q (w 0x9fc196801301d2 0x331418a82690c82 0x1a2c0e4865704c6 0xb1c03b85d10b62) (w 0x4e135836103ea 0x179c13f832d0b21 0x15ec0a181fb0bd2 0x24843fc8013055e)) (q (w 0x2ac03b889f12de 0x1f60fa81530ce6 0x1fbc0a18013055d 0x96c03e86a5131e) (w 0x4e0a980ab00ee 0x1f6055807f04c9 0x1141eb85650e01 0x148428e85af172a))) (q (q (w 0x1f45c585d109fe 0x1aec54e801303c6 0x1c6c37e87930ee6 0xb1c1ba871d0e3e) (w 0x7342c0820f045a 0x1dc01d828905ce 0xe641ce80ab054a 0x4e169826b0716)) (q (w 0x1afc71d8ba503c5 0xaa416383750e3e 0x9640df82e7039a 0xa9403b820f045a) (w 0xe2c1cc839d0156 0x4c169826b073e 0x1ca009c0ab14c2 0xd6c11640778922))))) (q (q (q (q (w 0x1fe20185b480fb 0x1f2055ca010399 0x83a03ec26b06c2 0xe2c10386250546) (w 0x92415480eb073e 0x78c135803b0502 0x1440108567039a 0xaa2074c56304b6)) (q (w 0x9644e782cb1702 0x74c2d1839f0f0e 0x36f415785790b72 0x924009872f0a7a) (w 0xe2c107803b008a 0x1e2c03e826b01d2 0xe7c12c41438502 0x3e41c5820f168e))) (q (q (w 0x11414082490552 0x1afc135803b01d2 0xaa407c83150e22 0x50c0e682c7008a) (w 0x924074838b041e 0x50e135803b0502 0xec12482af03a6 0x8b20fdc26b0502)) (q (w 0x1e2c2d885d10732 0x7ec0a181c904d6 0x173c03f42638502 0x10743d185d1099e) (w 0x1440a181c904c6 0x3a43c5807d03f6 0x1fe12d826b0502 0x4c13581d5046d)))) (q (q (q (w 0x2ab2074c07f14c2 0x4c12d826b0716 0x212a0a1c07f14c2 0x7ee03f883d0d42) (w 0x19ac36481451669 0x18fc18385950a8e 0x1d943c386c10556 0x2ce42dc85a30f0a)) (q (w 0x29840098603083a 0x15e401d8a6703a6 0x7ec0748a810286 0x516135807f073e) (w 0x293c3338abb012d 0x4c20e88cf028a 0x1654135807f14c2 0x4e07481430b0e))) (q (q (w 0xaa203fc3d300f9 0x1a2c6c780790906 0x83c53085f70426 0x1f1c2ac844519f2) (w 0xe641cf839d07a2 0x1a5c009806b0716 0x3a613583b50d32 0x50e3458e051981)) (q (w 0xe7c183848314bd 0x51603c826b0716 0xe641ce8cf90286 0x9ac1da80e9161e) (w 0x74e34b801300d6 0x50c0e9866b14c1 0xe641ce8b0f19f2 0xed4009806b0d2e)))))) (q (q (q (q (q (w 0x7420e9c0e904d6 0x84c0e9853b08ca 0x83c511825883a3 0xe2c1cf841504a6) (w 0x9ac1e982130a8e 0x2c3c0a18cf883a7 0x1ac34b8399073a 0x3a413583b50026)) (q (w 0x7ec29d81d283f7 0x6d44bf8a6083a7 0x1ac1358399073a 0x7440e981fb8026) (w 0x80c3188a6083a3 0x17d42ca8deb0286 0x1a5c1cc839d04e6 0xed4009806b0d32))) (q (q (w 0x3a60e880e904d6 0x3a41dd839d00fd 0x2bd4530407f84d6 0x3a41dd807f036a) (w 0xe641ce801300d6 0x25a03fc26b0716 0x84c53081450aca 0x298469781d51666)) (q (w 0x289c67c803b03f6 0x4c035839d00fe 0x12f204bc26b0732 0x11403c851d1b1e) (w 0x38ec5c0819103c6 0x9ac009806b0076 0xec12486bf0552 0x83c1cf82590596)))) (q (q (q (w 0x3a613583d30716 0x734109872f1529 0x3a438f8ad106f2 0x92410782590596) (w 0x33e404b83d315e6 0xe7401d807f144e 0x9ac1c58399073e 0x8b203fc01300d6)) (q (w 0x1fc04bc29f052e 0xe641ce801300d6 0x25c035407f84d6 0x9ac1cc839d0026) (w 0x2f41788aa8812f 0x163c00c82210432 0x6ac44086450c82 0x2a746d285a70bce))) (q (q (w 0x1c7438d87830f26 0x7d4568879f14a2 0x15ec16381c90bfa 0x36a40ef8a8102a6) (w 0xe2c53082a70c62 0x1ac04b807f04d6 0x212a00cc2370026 0x369433c886f027e)) (q (w 0x2f6135839f0f06 0x164c33a82f108b1 0x19040d382190976 0x1c743d683750c8a) (w 0x1b2205ec57b017a 0x105429784910a8a 0x1e543d885e50c8a 0x6409c80bd019a))))) (q (q (q (q (w 0x7d40a982c70af6 0x2a040e486990bfa 0xa9c3188da903be 0x1fc135838b14c2) (w 0x8dc009806b012e 0x2f607e81cc8033 0x36a46c986950032 0x298411b82a70c62)) (q (w 0x4c035839d012e 0xec1cc838b00fe 0x28f40f1401984d6 0xec5c08e3b008a) (w 0x190432b82a904d6 0x1c7c38d86bf153a 0xe7c12c807d15a2 0x29ec157857b058e))) (q (q (w 0x54c009806b0b02 0x8b40df82e7039a 0x641e980d5073a 0xb2c135807f0732) (w 0xe7c00c83d304b2 0xf4c124401384d6 0x4c135803b14ce 0x4c1e9820e8027)) (q (w 0x4c183826b0716 0x1b8c009c26b0716 0x9e403c86e08033 0x31c4489407d8026) (w 0x1fe009803b17da 0x80427f81331afd 0x23840f98b1b1a1e 0x142ce807d00fe)))) (q (q (q (w 0x4c2b3894912ce 0x1f600c8b80800b 0x144c08a3311c2 0x31406880cb0272) (w 0x212c2b3894910de 0x160b0895902b2 0x1fe03c819310dd 0x4c03c8a8b10dd)) (q (w 0x25c6678274812f 0x25e00988771226 0x244a062c0130dd9 0x25e41398d37199e) (w 0x2b3c77b80930f72 0x159c4a440cb8026 0x1afc03f40cd81f2 0xaf406683150e22))) (q (q (w 0x140e4886f0706 0x3bdc56780930f72 0x1fe06581db11c2 0x159c04b80f91291) (w 0xe0c16c88e110de 0x6e2002c07f000a 0x93c5598e8b0126 0x1403f8b371bb6)) (q (w 0x142c17089488197 0x93c04b80e50ace 0x145e0807f12f2 0x24dc002c86f0196) (w 0x215c0f7873a80ff 0x3d12065c575012f 0x20cc42b8beb0026 0x33648280211202))))))))) (q (q (q (q (q (q (q (q (w 0xd94068cd8f0d1d 0x1d7416a817681ab 0xa7460c40e99c22 0x144047856881fb) (w 0xa64149849c8287 0x54e0e48368828b 0x7e4163832b0239 0x5661a98168823b)) (q (w 0x7320b4c2d50399 0x19940e6417785ae 0x6ae32881cc834f 0x7320dac64f0399) (w 0x160c0e641d18ca6 0x7564f781cc83a7 0x7320f1c6390b01 0x19340e641f58c92))) (q (q (w 0x7ee32381cc83f3 0x15da100c0130761 0x4c2b9420f8026 0x88633081cc8433) (w 0x19fa116c6670399 0x4c33e42378026 0x94e31c84b28493 0x188212cc4ad0399)) (q (w 0xb6c0e642638026 0x9a633181cc84cb 0x732135c2df0399 0x4c1d6427f85ba) (w 0xa260098a8a8503 0x2c9a14bc6390b0d 0x2c840e642a58026 0xaae00986ea8553)))) (q (q (q (w 0x2d8a157cb030399 0x2e840e642cb8026 0xb560098a1485a7 0x1b0a16bc0131679) (w 0x4c4da42d98026 0xb7600986c685b7 0x277216fc0130f99 0x4c34e42e18026)) (q (w 0xbae3af81cc85cf 0x732178c8a30399 0x4c5ac43079336 0xcb64eb81cc8657) (w 0x732198cba70399 0x2f6c0e6433d9846 0xd1e0098a168687 0x32721a7c0131371))) (q (q (w 0x4c4e0435b8c72 0xdb60098c1c86cf 0x7321b7c0130f01 0x397c0e6437397fa) (w 0xde66de81cc86eb 0x7321bdcc450399 0x26f40e6437d987e 0xeae5f181cc874f)) (q (w 0x7321d6cb910399 0x4c14843b19d4a 0xece00986008523 0x33421dace950399) (w 0x4c36943bb8026 0xf960098b1a87a3 0x2c721f3c0131f15 0x4c4ce43f38026))))) (q (q (q (q (w 0x47e009811e8803 0x732034c01300d1 0x4c33b43f987f2 0x102e0098432880f) (w 0x21421a2c6390689 0xedc0e644198026 0x10766df81cc876f 0x1c5a211c01318f9)) (q (w 0x2cac0e644258c72 0x10ce009849a8853 0x113a21ec01316ad 0x4c59444458026) (w 0x113e5b481cc8893 0x73222cc0131811 0x4ec0e6445d960e 0x11be0098ba88277))) (q (q (w 0x73223ecf3d0399 0x296c0e644818b7a 0x123e00987de8913 0x73224dc0131165) (w 0x4c16144a19a1a 0x8be009822e8587 0x2b1a255c0130a55 0x16cc0e644ad8026)) (q (w 0x12f600989408967 0x7320e5c0130395 0x18e45fa416582ca 0x4c31c8404899f) (w 0x8ee009823a880b 0xbfa253c4a70399 0x1540e642ff8c72 0x956009825480ab)))) (q (q (q (w 0x1ad213ec27d0399 0x4c4e844d18026 0x87e10f81cc89df 0x732010c0210399) (w 0x4c0c041018202 0x91600982448303 0x732217c42f0399 0x11540e64225844a)) (q (w 0x18e4009812488ab 0x13b631c84ec824b 0x2320cfc639033d 0xe140e6408d8c72) (w 0x109e21381cc870b 0x73217cc63905f1 0x18e427e40ad815a 0x45c0e644f38026))) (q (q (w 0xfee00983fa822f 0x97a141c2830399 0x11fc0e640138026 0x11fe3e081cc84bf) (w 0x732066c0cd0399 0x2bc0e640e981d2 0x7367af87e4815f 0x13de42589e712cd)) (q (w 0x2a27ec333063d 0x3a22284c2990526 0x2562285c2e70af6 0x107a286c94b0a0a) (w 0x3692288c0e51466 0x6f43d945158b76 0x149e23888948a2f 0x21ca295c5470549)))))) (q (q (q (q (q (w 0xa92297c0c50e5a 0xa92299c8ed0e46 0x1f245fc453d8a9a 0x154e3aa82dc8a9f) (w 0x12c188456d878a 0x1aac0a681910adf 0x20b415283f5033a 0x1afc2b680f301ee)) (q (w 0x7422b8c2e10eca 0x7dc21e4573857a 0x1e0c173457790a6 0x160609c86e485cf) (w 0xd7e308824b06bd 0x4ca2c1c2e70b45 0x22e42994435886a 0x331442a458791f6))) (q (q (w 0xfec27b458b9c72 0x8a474544f786de 0x6ec1138aa48b1b 0x9244d382808b1f) (w 0x92619f893711fe 0x5c22c8c27b08ed 0x27ac6ea41718c1e 0x164e03c888d10f6)) (q (w 0x231c46884ef10a5 0x1440a18c808b2f 0x166e4f28cfa8b33 0x32e22d1c5050d3d) (w 0x279438a44038806 0x32417145a7873a 0x135c1818f5301c6 0x1ca454982628193)))) (q (q (q (w 0x15ca071c829050e 0x130c1b642878cae 0xff419d4495892a 0x135e24b8c628677) (w 0xb722b9cd8f0939 0x8ac0f145ad953a 0x9dc1398ccd0b5f 0x78a2d8c1e919f2)) (q (w 0x16ce6548d09046a 0x20ba2cac5951a7d 0x1164696854d13f2 0xc6400845b785be) (w 0x16562ca85b08023 0x9dc11981e31999 0x1a9c13645b184e6 0xa022dec2ab0ee2))) (q (q (w 0x125c11d45bf866a 0x72e19481ca8b87 0x172e19a8505038d 0x70c0df81c504c1) (w 0x39544c2426189b2 0x70c0df81c509fe 0x122c4ae82a504c2 0x70e2fe8262837f)) (q (w 0x1dac23d802f06a1 0x9862a984e4838b 0xbc43781351085 0x3945cd810f038a) (w 0x217401d88570922 0x14141304135819e 0x310c430885d10de 0x316c25784c9026a))))) (q (q (q (q (w 0x33c24880e50aca 0x273423441358ace 0x1d5404d41c58112 0xbc00e803305ba) (w 0x33c24880e5021e 0x32841d8409b8ace 0x94c04d81030366 0x26e2b380cf0aca)) (q (w 0x14240518349026d 0x161411240a3837e 0x163450782d11c46 0x24479480a31d16) (w 0x28e0df8b9b00a2 0x27cc09d856106d1 0xfc09b83490636 0xc0518a9913ee))) (q (q (w 0x12bc26583cb18b6 0x14404880cf04a6 0x6fc04d85671736 0x60c0ba8c2e807f) (w 0x162400582250b0a 0x6844fb81170bbe 0x6fc1e5803b1532 0xc742c283b08147)) (q (w 0x3624507875d0307 0x48434680a3014a 0x132462d8469007e 0x2440678253095e) (w 0x26c2b38b9b00a2 0x29c40c18278807f 0x24401f842b00ca 0x94c04d8b9b00a2)))) (q (q (q (w 0x71201fc0cf0ace 0x159401f409b837e 0x28e1ab83a6807f 0x142052c5c705c1) (w 0x29401981218416 0xfbc1eb84910112 0x38420c1c4af0796 0x39d415d81f91aba)) (q (w 0x7a413b8229046a 0xec028846714e2 0x1ac521862a838b 0x129408b41f98066) (w 0x29c40f4827713ee 0x12440e281f90122 0x4820e2c1bf07ae 0x28c0e2412188ce))) (q (q (w 0xf2c1f781830242 0x159462d84af04a6 0xac087813501ca 0x28e01f84f9019e) (w 0xf5c24880a51411 0xfc27c802b0146 0x1a6a01fc0cf01ca 0x14478382850bde)) (q (w 0xc08885130862 0x454011802b0052 0x13241e78d15007e 0x28e0678565095e) (w 0x16d4090c58507f1 0x3c1c14d862d00a6 0x10c423480511a96 0x8c01580290006))))))) (q (q (q (q (q (q (w 0x4440518a4f037e 0x94c68a803f022a 0x159425784c9079e 0xa42cc40a3819e) (w 0x60e51d84e4826b 0x1a6a0e2c2f505e1 0x1440a281c50bda 0x17842da8121037e)) (q (w 0x351c783814504be 0x28c09a80511a96 0x12bc12983cb0992 0x8c2b28c5b1a2a) (w 0x45408880290056 0x159c0df803f019e 0xb741638d668057 0x3c3b6887b0af6))) (q (q (w 0xfe0fd88a6801f 0x108402c803907a9 0x6fc4e680890136 0x1662a383848073) (w 0x1972044c3bb10ad 0xe6c67c409b837e 0x6fc1ea40a3837e 0x4460df8a34819f)) (q (w 0x2a006c1bf0019 0x6fc003400b837e 0x4860df8bd0800f 0x305a09ac1bf17f1) (w 0x6fc2ae41c5837e 0x7ee0df87c483f3 0x26fa105c1bf1575 0x6fc5724225837e)))) (q (q (q (w 0x94e0df8cf88453 0x37fa130c1bf1bd9 0x6fc6f04263837e 0xaee0df837c850b) (w 0x15a17ac1bf1c61 0x6fc78d4057837e 0xbde0df82f6863b 0x5b21a8c1bf1c45)) (q (w 0x6fc574416d837e 0xec60df856086fb 0x1aca1e7c1bf0ead 0x6fc24e43d5837e) (w 0x4ee0df813a87df 0x5aa029c1bf00a5 0x6fc10e416b837e 0x10860df86de843b))) (q (q (w 0x9f21b5c1bf06d5 0x6fc013427d837e 0x10ae0df842e804f 0x512217c1bf08a9) (w 0x6fc08b4145837e 0x11560df8508822f 0x15ca245c1bf0a9d 0x8402241bf837e)) (q (w 0x4fc35f8b81080e 0xe7c476883d05c2 0x218401d88d30716 0x101e4328584827f) (w 0xdbc43784ff00b1 0x21844dd83fb069e 0xe5c2cd405990ba 0xf224ec1990736))))) (q (q (q (q (w 0x98e0e0834b04c6 0x216448b80f90149 0xf041de89150ace 0xae41cb80a2894b) (w 0xefc24240a3853e 0x138a15cc8590782 0xae2242c3c1077a 0x191215cc2e10eca)) (q (w 0x159448a44af8b5a 0x132e14d82768993 0x1614271c3430661 0x13e62448221026a) (w 0x2ac0158bf31089 0x132401080ad04ca 0x142625288cb122a 0x14141f983951069))) (q (q (w 0x159c48d8859122e 0x248c2648919122a 0x1d4a289c0e50a12 0x159c48d89170a0a) (w 0x144c0b28139122a 0xefc1de85091246 0x246425288cb0782 0xae447243bf8992)) (q (w 0xae62648919077e 0x22c409d84631a31 0xed45fb83ad0082 0x12ba1dfc1e903a6) (w 0xae615c83c10786 0xef42b380a5122d 0xef405243c38782 0x3941e143bd8782)))) (q (q (q (w 0x121452289228783 0x3b43b982bd101e 0x245c1de82e10572 0x216448d83c10ace) (w 0xae648a84a51196 0x273c10089b10325 0x5840d643bd8e5a 0x5860f38a891082)) (q (w 0x55420d873d0d99 0x142c1618439009e 0x15b432b8c0682ab 0x132a0d6c23b0556) (w 0xf5431943c183be 0xf5630d80068787 0x11ba231c0210ad1 0xe0447b4485851e))) (q (q (w 0x2acc59b83ee894b 0x252a257c233123e 0x132615288ed087a 0x1262063c1bb018d) (w 0x240c1bc820904a2 0x1a2a24cc03b06aa 0x1ac19480791b1e 0x57418f82890442)) (q (w 0x2d1c41d839f1206 0x126420f82e10d7e 0x363c1bc449990be 0x1ac194808f0997) (w 0xe2c481815d0aae 0x11d43f6849911d6 0x252c0108463069e 0x139224cc21f09fe)))))) (q (q (q (q (q (w 0x8841d445098f4a 0x1443ee834e8a27 0x24e4289846b1296 0x144e24c89550042) (w 0x44c1eb89b709f1 0x11344a58451102a 0x30c31888d108d6 0x240c289829b04a2)) (q (w 0x12644aa83d30baa 0xa9a089c0211272 0x147c1988209080e 0x8410f822106f2) (w 0x1e4068425186ca 0x946128805081a3 0xa9e02883650995 0x7e402c84830a65))) (q (q (w 0x11f410985ed0d36 0x147c29082731496 0x87c110841d09fe 0x1e40a1845f0186) (w 0x118c0108365054e 0x1660288251076a 0xed402c829b089d 0x1d0202cc05104a2)) (q (w 0x131438c80ab057a 0x1764299852505be 0xde41c5839f09fe 0x1641b08113043e) (w 0x1f0c1bc41f98042 0x116c2b44251876e 0x149426681210752 0x87c6cd85b50806)))) (q (q (q (w 0x9440ff820d0442 0x11f2090c02100b2 0x1612106c0210686 0x48610f820d0242) (w 0x94618f85bd1191 0xd54687804505d6 0x366c09a81f90652 0x17b41e5802100b2)) (q (w 0xaf410681211612 0xa9e10f84c50156 0xcc64858e7b1191 0x57441083331dd5) (w 0x94416e8ae30662 0x16e40dd81bd008a 0x258c08f886a82bb 0xc6401980e31042))) (q (q (w 0x9cc175815d06ea 0xa9c1bc841d0b72 0x2ac2fe85ed057a 0x44c1e584c51612) (w 0x113c106857903f2 0x366c0908135085e 0x87c110802100b2 0x2374136831281c7)) (q (w 0xb7435386bb16b6 0x215a0aec021008a 0x574482880d023e 0xc20aec021008a) (w 0xb64392876f0502 0xe940c481850162 0x343c6a085ed0d36 0xca41aa815d00d6))))) (q (q (q (q (w 0x1024206840f06f2 0x10bc22780e30a4a 0x366c1068121026a 0x8410f822109fe) (w 0x16408981bb037a 0x84271403183f2 0x152c2a48b8480b3 0x11942e040b18572)) (q (w 0x34f4580813b123e 0x2f3a071c02107f2 0x140c0238149002e 0x15b4144832b014a) (w 0x1832090c2b9092e 0x10ac2c2840d0452 0x12cc1bc83a70496 0xf5209ac22100aa))) (q (q (w 0x934319415d84c6 0x31a0c2c2951876 0x16ac13c4189849e 0x88403c84b30496) (w 0x7e61448489070a 0x16141e38c5708f9 0x7e40c484630042 0x217c089841f0256)) (q (w 0x14e424041138042 0x44c0c48585070a 0x44e27f805104be 0x397471380d118d9) (w 0x9f2068c8cd00e2 0x44e27f811304be 0xe340fcc3910275 0x141413840218042)))) (q (q (q (w 0x8a61fd8936843f 0x12aa0e5c1cb063d 0x1afc505862300f6 0x233401d88ff0866) (w 0x39407c80f701e6 0x220c49585630066 0x20dc473852900e2 0xcac15c856519ca)) (q (w 0x3394294807108e6 0x7642b289370fd2 0xec21988fe80f7 0x282c07280f9119a) (w 0x141403d820f0596 0x1c44738ce5126e 0x158c01985650a52 0xaf4460407b83b2))) (q (q (w 0x2e0407288cd148a 0x3144e786c1168e 0x1c4473883719ca 0x158c01985650a52) (w 0x1594166407b80f6 0x93e03d85630066 0x93a107c507041d 0x66c07e424f8032)) (q (w 0x34e4390835a81fb 0x309c101803c84a3 0x1594499426386aa 0x9f607c828884db) (w 0xa9e1b3830d09d1 0x2c2166c213091d 0x1dbc11b821905da 0x1b7436c83f5134a)))))))) (q (q (q (q (q (q (w 0x2e045b282cb145a 0x25bc34180b181f2 0x1ac210cc98b11ba 0xae435b42eb8572) (w 0xc6615c8768861b 0x1ce2198c2b90e69 0xae452343558572 0xd8615c86aa86b7)) (q (w 0x33c21cfc2b90d5d 0xae416743a58572 0x4f615c813c859f 0x102a053c2b9014d) (w 0xae414543a98572 0xed615c83fe8517 0x212117c2b9045d 0xae429340858572))) (q (q (w 0x46615c8118876f 0x672000c2b90001 0xae4073419d8572 0xae615c857081cf) (w 0xa1e16d82870555 0x96016802508d1 0x42016c3710065 0x6f402440118076)) (q (w 0xf2e23a87e28093 0xf562ba84bd10dd 0x2374469874f0fc1 0x100e1b0835a87ff) (w 0xb4c1a58ab718b5 0xb9c6d24407867a 0xb8431e807285cf 0xce407784d10556)))) (q (q (q (w 0xfd421d87a480e7 0xa9402380170557 0x1dbc4fa8b81041e 0x3bc27286bf05b2) (w 0x8da107c2e10ee6 0x320211bc335051a 0x37ac020428d8116 0x3cc0a6830c8813)) (q (w 0x6442a583b501ee 0x1afc1b7834f0512 0x8d47b4440b85c2 0x103e3b188dc881b) (w 0x49e1028209024d 0x121c104c2b1194d 0x41432c42b183d2 0x10ae14088fe883b))) (q (q (w 0x18a1c3c387067e 0x24a426c82b30a9a 0x1b5408c442f8ace 0xa941b7855708ee) (w 0x23fc41b8141191a 0xacc05a838b072a 0x24a4441892b09b2 0x389a08cc42f0ace)) (q (w 0x24ac11788370742 0x136415988831252 0x159c08c88e7016a 0x9d416688cc885f) (w 0x10ba166c29b1e56 0x1e407282cd0746 0x8bc277843d106e 0x136415980b508c6))))) (q (q (q (q (w 0x239c49488831256 0x159c2b18119021a 0x146c1c98aec8233 0xb3601d824b0746) (w 0x1072217c22b1b55 0x386c3ae8ca7024e 0xa5c0f481e30076 0x49e2b1856708c6)) (q (w 0x13ec32c81fd0209 0x78c01d875d194e 0x159c231829703d2 0xafc12941058ac6) (w 0x11bc11c827b0692 0x24dc0828329038e 0xa5c0f1842f024e 0x24cc494856308c6))) (q (q (w 0x159c01d88ff0232 0x10fc1668e26820b 0x7ac1588487194e 0x49e082856703d2) (w 0x3662b3803b01b1 0xaf434784f10645 0x15ec17386410b72 0x370432b8d211262)) (q (w 0x2a742b184630392 0x7ae2b3892f05ba 0x118c0f5803d1ce5 0x7ae0e085630ace) (w 0x4261928e0b0211 0x72428a8d211261 0x3640f589370212 0x2b8c499856308c6)))) (q (q (q (w 0x24bc082811905ba 0x70a06cc567024e 0x8d474385f504f6 0x4262dd85151262) (w 0x13540848517126d 0x76c0f38421170e 0x24cc2b184630392 0xb7457182d90f3a)) (q (w 0x49c49781050232 0x432082c0d90ace 0xa24195807914ee 0xc84072810b1942) (w 0x2d42b18105064a 0x13bc47341058ace 0x1e4045837f116a 0xacc13b82731b12))) (q (q (w 0x24cc24287e909b2 0xca4237827b016a 0xec47f8119020a 0x8e40e341098ace) (w 0xc5c606834b126e 0x4240ed831b0842 0x23fc06c81050652 0x159c49989290076)) (q (w 0xbec21040d98232 0x10aa082c1ff070e 0x3ac408810506c6 0xca4662831304ce) (w 0x8ea082c1c9119a 0x10f416380e5184a 0xd3432b839311ce 0xacc4ff8a3d0a3a)))))) (q (q (q (q (q (w 0x1c4c06c8105119a 0x46416c8725018a 0x159c2b18463016a 0x4e4681410989b2) (w 0x3ac133832b0217 0x2d408488110936 0x36446684d90566 0xe2447f41278ace)) (q (w 0xc4c41b83330387 0xb8435f80eb0d22 0x10820f3c0c50e26 0x27fc28e82031e66) (w 0x233415981e71022 0x1c4c06c81050392 0x2d416c8725018a 0x13642b3856308c6))) (q (q (w 0x4345684127824e 0x79e06286c111ce 0xb6439285bf11fd 0x2120f5c937119a) (w 0x7fe3a785350096 0x7ac1c488370a9a 0x24cc12d88830322 0xb843b286bf0ede)) (q (w 0x24a416c81e7024e 0xacc08c856308c6 0x2d407880f509b2 0x49e2b380d9119a) (w 0xcaa031c14100c5 0x23340f38063024e 0x2d426c82b301b2 0x18e2b3856308c6)))) (q (q (q (w 0x62c2a6814103fd 0x2ca093c883106e 0x27fc51e81090406 0x20440938389067e) (w 0xc3c07a80f101d6 0x79c03182bd062a 0x158c23181c9020a 0x24a426c82b3016a)) (q (w 0x1dbc392893304b6 0xb843b286bf05b2 0x233408c80c50e26 0xc7a031c56701b2) (w 0x2ae426040b38616 0x94449882e7125e 0x195c1c986410af2 0x27fc51e851d0b72))) (q (q (w 0xc7c1948309067e 0x5bc1c488ff0166 0x118c07a80f1024e 0x136415980b50ac6) (w 0x1dbc499825b1252 0xb843b286bf05b2 0x233408c82dd153a 0x110a059c56701b2)) (q (w 0x9dc41b827b0712 0xa2419580790282 0x136415980b50166 0x70a059c0630ace) (w 0x20dc13b827b1ad2 0x20444fa869100f2 0x136415980b50166 0x233417086bf1252))))) (w 0x2ce031856701b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(2,9150517408498885935224),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,4746653355892999837050313785360439),(8,15503646784),(9,9150404799261177479218),(12,287),(14,963884132261617799),(16,981887534379540594),(18,936862535503896711),(19,1085466478256726191),(21,14161666199),(22,14362001467),(23,136903090692231),(24,136903828775026),(25,14362820694),(27,72846414644858892733243561),(28,64080706283422559432220811),(29,1581239),(30,1121499123901980838),(31,72544183275542322406326386),(32,1058470170803470504),(34,14362787926),(36,8634098645877877235881),(40,1425561),(41,98967926169768),(42,136903963025522),(43,12550733978),(44,1099002568523849842),(45,111834013960417611940257874),(49,14429839527),(52,100611824025647),(53,1425454),(54,1288142755609149454),(55,828762946549137542),(56,737310),(57,4464630028179209642009),(58,824258249356419210),(59,1932160244524965910),(61,986390583445758096),(62,47832447049754),(63,1116995523670524024),(66,13903901385238838151036934),(68,136352328237086),(70,6863013050369298194547),(75,1080969473349320734),(77,106114147655819),(80,1035927976699158551),(81,1085473624813707417),(82,47834259308566),(83,14942272559708702466054),(84,8634008573885799587975),(85,136903291977842),(86,8338910223695779127410),(87,1121525515335147634),(88,164715609117155299606560010449384571658266),(89,14429937839),(90,1761310),(92,8486322025807008301209),(94,9003029023752843591794),(97,1121528812326477993),(98,432),(99,8671005642625155195053),(100,1103506163989913714),(101,9150666030035837779998),(102,105563586183232),(103,14228750536),(104,389324404360432968406357478699224722522199),(106,9187451422445478813838),(107,1612416770911297606),(108,14429905071),(109,12618500788002036047954),(112,8043618185727237677083),(113,8670987648018593210482),(115,16617317561419300461217300369379508230),(116,69822255308818908762226718),(126,1121502421832638609),(128,8670811988390866919538),(131,132506990543017),(133,102816283992091),(134,119860593377307),(136,14832853192),(137,616563659883116681634249392217),(139,8892371076209278574706),(142,52174531574135881825906638357912756270),(143,436899197472727065),(144,284757040223115861967535071254),(145,136903694672053),(146,70730646931578211273465906),(148,3894678260242995697281561525354632),(149,981883686357368922),(150,455612715245090992391564951686),(151,8120705049),(154,9187514494281745539186),(157,8043744285425212391538),(158,123623216985037856336748558),(159,1581152),(161,981902376779784335),(162,810745251450986638),(168,2332724718724998253256490438705158),(169,8633913992245639495719),(170,19109822912281026497771649029147680786),(172,1085468127255666841),(174,1121499123834781831),(176,71032730817071915745009831),(177,986391134678147211),(178,842273745968218226),(180,100617462112370),(181,136905372819660),(182,828762948831117480),(184,132505044361392),(185,131955220938833),(187,102816485367922),(189,1121528812863299737),(190,8486434621845811880075),(191,7637758287066455728262),(192,96723216208178772049739824),(193,29319698144469983294922774),(194,72845455288060222754848910),(195,1058442131310518411),(196,1058472368484507821),(197,1288142753595351054),(199,4243016879569862082582),(202,127005875413167),(206,14315123814493904920648),(207,846825948315760485068392259672),(209,1085473625417654417),(210,1819518574713471015),(211,136905640812658),(213,134155586650226),(214,616528899539132577154924429334),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,134155586912370),(219,92918531571846),(220,95117554827398),(223,1049437680969285774),(226,136903761952921),(227,4464621025927824416824),(229,824194469896380442),(230,9150449851753615007760),(231,5030616993865876554747850454548614),(232,134154512908402),(233,129208120270962),(234,842271545871089778),(236,1794144),(238,8892172917275381571719),(240,1080969475833340048),(241,15705333875),(242,74961924036126762446684310),(246,12618550275370731888671),(247,1080943079768596510),(248,71031291772857638706036870),(249,1035927981128999046),(250,134705409581170),(251,117659959230487),(252,65894353217732935349936242),(253,98968060395688),(254,127006882013353),(256,175926222979120),(259,981886983817388059),(260,1040432131384664214),(261,132505379938511),(262,1121520566660702322),(263,2028481147332366490944535259242521),(264,3394610782210705539094),(266,132506923434160),(267,12765628834200420605963),(268,2765619107595204950145381918234197714673066010),(269,16443154546),(270,70729023460508926341406892),(271,1585333595798167632),(272,16712114290),(273,10994520702001000833034),(274,9187460452737296728210),(276,1117005963795816528),(278,16443416690),(279,30226724568576032986357789),(283,7626953570371634206016490975977494),(285,63779392602162),(286,1053944578930204810),(288,927841584635174935),(290,11878801464),(291,74958713987363625830318110),(292,9150512907648506953832),(294,130304208887976),(295,120409006768272),(297,810744701695393960),(298,927841584635174938),(300,120410684416114),(302,1121528810715930797),(303,1121515066619011186),(304,842273747646120104),(305,1121515067021910185),(306,102816619585650),(308,136905641074802),(309,102816350888050),(310,16107921520),(311,15827824379233628250182),(312,1585333595798175824),(318,47832447049742),(319,100617327632498),(320,21475369016),(321,71032915262005098922950770),(322,869297544232296616),(323,63473070155292609173970966),(324,2080555022),(325,279804675603064521460401061917),(326,1085463728604979335),(328,53332421509149),(331,15436898419),(337,1292596318933803034),(338,6510313560),(339,6936868843000473018281953585455155),(340,1017928977057505394),(341,2028471242300673572443619741220870),(342,1085496718316134569),(343,842273746773524594),(345,13825163350),(346,86444911419900391755866126),(347,846816881224440323224990384150),(348,20106906160968600185674331473817387039),(349,1121526064285810802),(353,58830449360938),(354,8523238035801190350995),(356,7896048690010562191446),(357,3579064711049407315990),(359,34456525915544701768908806),(360,8523328103945447071883),(361,1121511768218574962),(362,3579082731499056414746),(363,396364600662482975),(364,413),(365,66528238829624),(366,420),(367,416),(368,428),(369,124258908258418),(370,8523418179786486702250),(371,517972787999858726),(373,1787947744971800582),(375,1116992773347090489),(376,124259109585010),(378,1062978716756705448),(379,8043622688235273388188),(380,1103484175300837491),(383,7505085835300621971024521898885170),(387,129757070663794),(390,1841990940500246534),(392,12765664862997775466522),(396,30226576990133590396829724),(398,6899906536868456636566),(399,532536),(405,2080587798),(406,8892389110400876626034),(408,1787984033285242952),(411,9187442420744721891414),(413,13208332681419567013961),(414,1121515066753458290),(415,1117005970171936825),(417,124259378307186),(418,837770698042949747),(419,175926222954521),(423,6510280784),(424,98967590625448),(426,1824012830304206920),(429,1747451636638908488),(431,8892389116445841547437),(432,1751918947952836614),(435,517972787932479526),(436,8633913992245639692430),(437,6899906538517992513686),(438,63779392733266),(439,6510313552),(441,842274297670320242),(442,1098993770350174322),(443,1630361895557537869),(444,136904768422002),(445,1121511768487010418),(446,9150670557827942711496),(448,1080966727188471920),(450,136903963377778),(463,1769933346462318598),(466,17531121683048928624328710),(467,136903694680178),(468,36574212409954727766007896),(469,124257096343666),(470,1121520564311597170),(471,21475369008),(472,8892389088408227872910),(473,517972787932512298),(474,15052993577442018517068),(475,2292159902540046377447467346436130),(476,828762948696744074),(477,136351656189982),(478,130872677081342682534764566),(479,41376988307056557189834117586112340082),(480,1085494515534733454),(481,1085497266796888209),(482,12618090910408166268950),(483,1121528812863611072),(485,6862837375895211745338),(486,8670956114573656211590),(487,1121498023584948377),(488,3579082731498989117471),(489,16712081601),(490,9150449851750125592606),(494,1468229558448218118),(495,12618090910408166268998),(496,7674777890850203615367),(497,8634112156672665083962),(498,29319808829440772280672285),(499,206716307021912),(500,113259563843727),(501,72846304045474638944657577),(502,8634112154473641828406),(503,810744151738220686),(505,3579078226246335963158),(508,15168086130),(509,66526963753040),(511,12987588791867315814454),(512,53332421484570),(513,247613398103517339262421909510),(514,8634112117639264075814),(515,9187460451086150049906),(516,1058456975187476648),(517,247617327665900988302778163214),(518,1062978719373975691),(519,8855274924974552252467),(520,1121515066954801321),(524,3579078226249758760989),(525,1486237360156401674),(527,8043744286519219970071),(528,98967590600871),(529,66527433523256),(530,6863017558368448749683),(531,71031291772857637833588850),(532,1017933924591100018),(538,576945347090337350419834077318),(539,1630361895557636173),(542,50031738740758),(544,1855545175393804336),(546,69822218379288215059652634),(548,50583642456090),(549,132502694854686),(553,1121523862846480534),(554,810745251450986635),(556,517964540790104090),(558,842273747041992818),(560,1121530463808970968),(561,14631420018),(566,846816880043501910492797386774),(567,4362534960),(571,532528),(572,8120705079),(573,824242854582894622),(575,824258247879999602),(576,136904365981810),(578,62126769504273),(580,136904768684146),(581,9187564045424934985936),(582,1067480117562171565),(583,517946396431958042),(585,8523413681683813367961),(586,517967839459205205),(589,409860005374976025),(590,869290945887281182),(591,12470404365078758055954),(592,1058473471284396146),(593,12470512453668838203410),(594,1080964527627829306),(595,120410818887794),(596,963870386016215063),(597,1585333595798208599),(598,48384350666774),(599,1058448728514576526),(600,75264524574530681231843358),(601,134155587002482),(602,136905372303390),(603,465522895143708307142464802077541291606022),(611,113643491678320666228826199),(612,8043618136251496128534),(615,6899902032168378056819),(617,614090803558139187331616596134),(618,113259496685702),(619,846849518568709254457613541448),(629,120958292951208),(630,1666451723256750181),(631,50031738740750),(633,8043744249685446623254),(634,916146359718112981084990226462),(635,9150566931047121608784),(638,4362526745),(644,3813563557349565451057300626683036591835922438),(645,517973337956999210),(646,1117012560395837527),(647,1121515066753458342),(648,571994192503022884788084400151),(650,108203325485551235583762470),(651,1121528264047124661),(652,1040428282691068039),(653,1040432131049119914),(661,14831853656),(663,12885688376),(670,53332421574685),(680,108202698242201286385262615),(682,34760233285631685872205855),(687,824254950485975175),(694,517963990832963606),(695,104576326557677773400432651),(698,1116998272918429726),(699,7896026202248860622902),(702,194620672491619),(703,129206173704365),(704,990912328101421083),(705,57181517660198),(706,15705358563),(707,9150566962938932068410),(708,1085495065290580110),(709,93698613726890970654892070),(711,8486344547104082747565),(712,1450049),(713,5801308951070280309111458366570630),(714,4685766519046782039918553760858227),(715,981886985562406926),(719,34759975017706603835285526),(720,1058442131310518414),(721,4464621029226963460152),(723,869290946088607774),(727,1022413334291767411),(728,571992983282095897931664375923),(729,38385799324028820287287117882892271731),(731,460568706494856046176872620058),(735,175929981149239),(737,522480784801194034),(738,10551947485560669724697),(741,4464621025927757307959),(749,1117024664621465768),(750,1080992019110232232),(764,129207784546474),(771,9150670557278186627245),(778,1080994218401956012),(782,9150449853955188408377),(815,1675405039931916340),(822,1040432681274720409),(834,1053968764360220768),(849,8120705080),(861,3449143),(863,3514655),(866,837768498281513018),(869,3514649),(871,3318043),(872,3350811),(876,3383583),(882,990912328102002771),(887,1058448728716075162),(896,103371201177185291808202822),(903,98967590600800),(905,3547447),(908,3416379),(913,981886983817895994),(921,3187015),(923,3252563),(931,111829881506892948957519927),(933,100617461899411),(934,3187027),(935,1585329197751697425),(936,1445774783236685846),(938,3449175),(942,1040432681274704047),(944,3416411),(946,3514715),(953,3514711),(958,1042415336882693115867868577814),(959,8633913992245169733770),(967,3416427),(968,932341891634372743),(971,1058448728514674830),(976,15839494325),(988,1116972981198831736),(991,11437499272096353927190),(1001,7896044216647773003834),(1002,7895909108658951888924),(1004,8043483056850581823504),(1016,9150670557827942449320),(1026,810742502202212376),(1027,12549881886),(1055,66524816007216),(1057,36573253062157757336453142),(1058,15235244200),(1063,203417369329699),(1080,1080983221607956624),(1090,1053905541636317214),(1092,963869287847886934),(1096,80273610948704),(1100,10551947485560401289245),(1112,1058470171138973835),(1115,74962256293718160435437736),(1122,3579078226248617820189),(1127,132506923434153),(1131,819754099772031030),(1167,1058448728514699406),(1185,824242854582894678),(1205,8633913992795529773222),(1218,9150548929847785488473),(1228,1117019159009239136),(1231,1288079525166702614),(1232,10552654622728702066710),(1234,3449209),(1236,837722313356206107),(1245,1080943081916342302),(1251,544999334170386520),(1252,70729023424472431063023751),(1255,3547423),(1258,828762948495417479),(1261,8855419025868775497821),(1264,1117010367815032890),(1265,10551947485560669921311),(1266,869290946692645017),(1268,1585329197751664657),(1269,1288079525166702606),(1270,119857236893723),(1275,1085468127255666827),(1281,132506923581642),(1284,963850593868234838),(1285,3514721),(1287,1058442681200550027),(1289,3383643),(1300,157240564899862),(1303,932356183070220359),(1305,1040432131183337622),(1307,136345415245854),(1308,1117010367546597430),(1312,1116998272918749241),(1314,1121496924475826326),(1318,1062978718233223343),(1326,1085463728873414795),(1330,1085494517078286505),(1336,1040432130981970062),(1337,8486484121853924925523),(1339,842269348726947979),(1343,981870487116439579),(1346,7896134305130243047438),(1348,1058470171944280203),(1351,842274297670213779),(1355,15772237997),(1360,111829881547431942942285874),(1362,8486322025807343861928),(1365,3416435),(1369,11745468558),(1370,8486322025257453830312),(1371,116010826260627),(1372,1121523315305160857),(1376,132506923581610),(1378,96218408665131),(1381,13651108582383788974135),(1386,1058466322714157231),(1393,3449191),(1402,1085469777194246313),(1406,106115020226720),(1408,129207784399021),(1416,72846414644858892733243558),(1419,136905573990569),(1423,1288077324264357913),(1425,12765561280206010277919),(1435,102816485294234),(1437,1121528813870252205),(1440,132502963167313),(1447,129207784562893),(1448,132506923376816),(1455,1040432130579177622),(1459,1022423230030520473),(1467,100616656593031),(1472,1288077325875011610),(1481,121510666248348),(1490,106114214731921),(1506,1666466560019808338),(1520,842269349196734603),(1523,1085496717980950733),(1527,6899911046515867697290),(1529,1121496924475957398),(1531,1040455772025577647),(1538,136905573728345),(1541,828762948562706598),(1542,824258249557745814),(1543,1085496717980852429),(1546,963883582505574547),(1551,842273746773524627),(1569,1121530462130856089),(1579,1121528264047395029),(1586,1117025214511390934),(1588,8486322025257252274310),(1590,1288077325875011598),(1594,136354006221005),(1595,32039338462675541940101126),(1600,1085463728604979342),(1606,28723388481),(1610,1288079523287638030),(1615,941365585442832528),(1616,98416425255046),(1619,1040432681274695830),(1620,788210208669253766),(1630,111829918476942290041921591),(1649,12617969311018801094687),(1650,113262181187611),(1661,98967590600734),(1662,864790096045736000),(1664,824256600088977543),(1668,8523413693231168536710),(1671,101716571013289),(1675,16376365229),(1678,1117025214175502509),(1680,129207784300717),(1685,833266548525547670),(1686,837755298839748666),(1687,132506923630768),(1694,1058470170803527855),(1696,1058448729185837225),(1699,96218610016391),(1700,788221753809838223),(1706,1085496717980590253),(1707,9187577558973266985127),(1713,132506923532469),(1725,16711876789),(1727,136353804386393),(1728,963883580156289113),(1732,96768768655499),(1735,128104850071694),(1741,119311374590104),(1744,842273197151985718),(1747,1035926881885814886),(1762,75264635363083714307678358),(1764,13892272158),(1765,16644792440),(1773,1116991675178483832),(1779,13651113095330339184727),(1781,124806650757288),(1789,8670811983992216232071),(1793,102816418168862),(1797,96218878623883),(1800,1040432681274720431),(1802,69823804974949733793865862),(1803,11437499272096421175318),(1806,120409946644614),(1808,824254950418882710),(1811,113261778665640),(1820,11437373169657520111647),(1832,120402966142999),(1848,1040432681274515591),(1849,6863017558368784269427),(1856,14698594390),(1863,70729798237268071574225031),(1865,1121530463808970936),(1894,12765583798204147130397),(1903,1117005963795832919),(1906,14698332214),(1912,3288653839),(1915,932341341543014539),(1920,1121515067961442473),(1934,1049458024551973016),(1945,136903694655641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac24780791589 0x18c05988e7021a 0xb8435f80d9119a 0xacc05a856308c6) (w 0x1a2031c56709b2 0x43424d88cd0396 0xacc05a856311ce 0x2044035892909b2)) (q (w 0x1a62b3806300a2 0xa94195840101cd 0x15340a080830102 0x220c49588370316) (w 0x2d41ca82e10d7e 0x14440884d90566 0x24a4031806b00d2 0x34ac19240638ace))) (q (q (w 0x2061d0820680d3 0x197a041c14504ed 0x98c20840b3868e 0x11dc7788314816b) (w 0x3660628713058e 0x72a073c3290501 0xbcc0e840eb829e 0x81402940f185fa)) (q (w 0x212029c27704f2 0x7405440f583ae 0x42600b830c820b 0x4361a78b410845) (w 0xc6208cc20f05ad 0x52419541278876 0x5400b8366828b 0x343c6028936802b)))) (q (q (q (w 0x24a402b84ab054a 0x10542a285470566 0xa220a4c9270426 0x1b3c24f815701ee) (w 0x5437986f50e6e 0x179412183a50446 0x1ac09c88e70292 0x12443c782e11416)) (q (w 0x195c32280c10976 0x15ec16f8aab0c82 0xf6c28184e680d7 0xbac19880f71252) (w 0x106c3a2885b0566 0x1ac28582c30872 0xb843b988831256 0x191406086410976))) (q (q (w 0x1ae16f8aab0af6 0x136026804f0585 0x55c2b1813d1249 0x1d2417586d1002a) (w 0x55421c841b0e8a 0xe0c109850b0586 0x13403582bd017e 0x220c2bd82e10d7e)) (q (w 0x13647389270272 0x11643e982bd0215 0x200403183d10b86 0x15ac6c08565102a) (w 0x13e40b80631026 0x1ffa035c36f102d 0x2054035854d0746 0x35fc110804f102e))))) (q (q (q (q (w 0x2042027c65700c6 0x13e027806b8aca 0x18c40982c70b85 0x5043ea40bf902a) (w 0x20040fb83950422 0x202440b80bf0fa6 0x125c27f8d7f016a 0x2fe0318813102a)) (q (w 0xcac05280470211 0x20040fb840b028a 0x2fc2a5856b076a 0x200c40c8815092e) (w 0x35fc05a8813102e 0x33a05ac4ff00c6 0x2fe56a8d411e02 0x13c402806b0169))) (q (q (w 0x35fc32b82210cde 0x2c8c400404f80c6 0x2d60318813092e 0x1d9405a80570fa5) (w 0x205c22c82e10272 0x13fc6bf804f162e 0x15e0318813102a 0x2c5c6bd8d171009)) (q (w 0x15c2b28d80816b 0x205c02780b50a8e 0x15e27f80631afe 0x2d42a383d11001) (w 0x35fc27f8817009e 0x30603188131016 0x2052084c8450965 0x2d402b81090182)))) (q (q (q (w 0x35fc02784ff162e 0x2a5c2c240c180c6 0x2ac07885cf03f6 0x30429c853b0222) (w 0x2c5c05a80570966 0x13fc02786890d1a 0x112027c0631afe 0xca02bc0630246)) (q (w 0x222405ac0630726 0x35fc027850700ae 0xcc131806309fe 0x35fc0278507008a) (w 0x15a202bc4ff00c6 0x171443040c180c6 0xb8435f894b009e 0x3c603180571276))) (q (q (w 0x218458f839514fd 0x24ec17086bf009e 0x15c07888ed00c6 0x422027c05703b2) (w 0x44202bc3850442 0x3c61c284890b9e 0x215a085c4ff0245 0x13c0cf8111825e)) (q (w 0x3b403182e10ee6 0x7dc039846c827b 0x5061708773033e 0x18c4a4812f1201) (w 0x5561a082808293 0x13c1e282b712b2 0xb64392813d00c6 0xec0a482e10ee6)))))) (q (q (q (q (q (w 0x4f40a08044827b 0x52209ec063009e 0x4bc47f41418076 0xec2b289370293) (w 0x1cc4664157827a 0x13c0ab8045126e 0x1ce09e856500c6 0x235a09ec4971085)) (q (w 0x21ba0abc39d0732 0x55448141118222 0xb6408f872512b2 0x4460a0803b0222) (w 0x159401d81491b96 0x4bc4b341118222 0x44601d8111120a 0x3d60a5814701e9))) (q (q (w 0x4be4ac811f10dd 0x5060318111008a 0x23440a3c577118d 0x51c25141498672) (w 0x46c24880b7050e 0x11402781f709ca 0xb843b986cb00c6 0xff4261835b0e9a)) (q (w 0xf9c0a4842305b6 0xd3c16c843b0f76 0x444039804f054a 0x363a05bc14100c6) (w 0x85469787f108be 0x1a8c097411b8c06 0x4441778063008a 0x5061c58902825f)))) (q (q (q (w 0x2dc097811f100d 0x5040318111008a 0xa1a05bc12f016e 0x3bc03bc2e100ee) (w 0x2dc4b388d30672 0x4440228073009e 0x2de0888ee500c6 0x21ba077c33900ed)) (q (w 0x3bc4bb88a50232 0x114039804f016e 0x2de088806303ee 0x2dc46980ef12cd) (w 0x114039804f03ee 0x1392039c0630222 0x269435d8755046e 0x3be19486a2816f))) (q (q (w 0x44664682b904dd 0x1ffc1ca80eb1015 0x1a8c15282ef0a9a 0x203440b8825009e) (w 0x20444008565102a 0x3bc471c411980e6 0x4be0358814823f 0x7dc409804f0ada)) (q (w 0x46401d806300e6 0xb3c29680128283 0x53400b832f19c6 0xa2416b80770ee6) (w 0x13c21e82e10656 0x1cc4048813104a 0x46401d84a90282 0x2004039812f00c6))))) (q (q (q (q (w 0xb24152401380e6 0x24ec019804f1272 0x1ce0318e8100c6 0x5c023843b0a11) (w 0xa24152877307ea 0x252c17084ad0656 0x15b4445894d09e6 0x24ac44182aa8233)) (q (w 0x11c00b82a5069e 0x1dcc272832b0512 0x12b4494812f85c2 0x3b408c85650283) (w 0x1ce031804f00e6 0x20e20a3c12f0959 0xc449d83f30042 0xcc009804f1272))) (q (q (w 0x574087402180c6 0x150412c839302ca 0xcc13280130156 0x860108063008a) (w 0x39419180b5066d 0x4c01982650042 0x860398063008a 0xd2c6cd8ab70449)) (q (w 0x4c031833d05a6 0x2d6134820a8157 0x1541ba85470991 0x1dcc27284910442) (w 0x18c055813b05c2 0x43e0098031009e 0x5020a4c063080d 0x43c2b280ed009e)))) (q (q (q (w 0x43e039802101da 0x1a2a040c0810655 0x35ec17d84c51e3a 0x3b4031808106f6) (w 0x840398013034e 0x13242a380548297 0x84076804f0726 0xc40a580630276)) (q (w 0x14ba039c01300e6 0x4bc48288d30666 0x3b4170877309ce 0x8408780730aca) (w 0x7241894021809e 0x76c0b64073877a 0x247c1f740ed807a 0x672087cd3d08ca))) (q (q (w 0xf7c1fa84d70e66 0xb84152834f0ee6 0x216c6e488610297 0x18c2ce885d10c6) (w 0x216a0aac021009e 0x35c229415d8042 0x67e29480708317 0x12d45f9851719f5)) (q (w 0x2cc2e183a3057a 0x209c1ec83550f6a 0x15242a5854d07be 0x3940fb87730e4a) (w 0x15b417082d9054a 0x218c0098673009e 0x215c031885d10ce 0x5540ae8dc910c2))))))) (q (q (q (q (q (q (w 0x14ac02a40b38042 0x20ba0aac013009e 0xa942a683a109fa 0x4ec43080ab009e) (w 0xc44308dc902aa 0x215c00980b30aca 0x86010815d00c6 0x18c2b681191b91)) (q (w 0xe641ce813a8167 0x15a405980310233 0x7dc0228013009e 0x556010803b00c6) (w 0x57603180b30ad1 0x15940e1c14110b5 0x7dc022804f02ba 0x1c20ecc03b00c6))) (q (q (w 0x7dc022804f0282 0x14a42b2803b00c6 0x2052010c1550042 0x205c40c804f0296) (w 0x167401080631026 0xd820aac02100d6 0x7ae0ce81e7842e 0xf7c24583d9103e)) (q (w 0x1d542a3846b078e 0xd3c07980f70ec2 0x57416f82dd054a 0x205c40188190026) (w 0x205424b85691002 0x207402780631026 0x6420aac02102aa 0xd840a685370096)))) (q (q (q (w 0x1d844e78471033a 0xa941a780f301ee 0x20840ae82df018a 0x13c40a849702aa) (w 0x204c40b88031032 0x1ac010880100c6 0xf44405404b8042 0x88402a85470212)) (q (w 0x205440b80631026 0x4c02580310042 0xe540404109900a 0x2ac40483e50ffe) (w 0x204c40a804f0096 0x7dc010881700c6 0x2004031804b0156 0xc440081090042))) (q (q (w 0x1ac01080130096 0x13e0ec804b8042 0xc403181190095 0x840358013009e) (w 0x86547806e8027 0xef403c832914ee 0x6c2025c0130326 0xdac51982c51c16)) (q (w 0x740f4804b01ca 0x114019885d1202 0x82027c01300c6 0xca44f08a771ce2) (w 0x64c1de899f00f2 0x1440f4801100c6 0x119c5fb40218026 0x329c104805b00a6))))) (q (q (q (q (w 0x7a424b802101ca 0x1df2010c01300a2 0x1cfc0f1839f0352 0xfdc00b83dd095e) (w 0x1e4023813913c2 0x2e044f180a5028a 0x8451c80f918da 0x3142ce801300a2)) (q (w 0x2aac17086bf05ba 0x28dc24b806305be 0x31435f804f0a1a 0x4c028856905c2) (w 0x16442d8401780c6 0x114019890103d2 0x3fc2d9402180c6 0xca45388e71194e))) (q (q (w 0x18c0c983bd00f2 0x1652035c1e90026 0x28cc02d88b7004e 0x39426e8b5f0412) (w 0x4c028801100d6 0x47c237402780c6 0x3143898a41120a 0x16e17086bf18da)) (q (w 0x3140138a391dbe 0xb7c55582e10d7e 0x18c00b85650042 0x8451b801300a2) (w 0x5c2b2801300a2 0x3140278020802f 0x912010c2e10d7e 0x329c10485950652)))) (q (q (q (w 0x4403580e516be 0x314009805100c6 0x51a013c2e10d7e 0x234a027c0270482) (w 0x9c027805b80b6 0x4c0288021002e 0x16bc28d402790b6 0x11bc233827b17ee)) (q (w 0x28cc194805303f6 0x7a45af8ca70412 0x13e00980510022 0x3e4468814b00b5) (w 0x18c16f8aab09da 0x21840a5885e80d7 0x574072804f00d6 0x84013856509da))) (q (q (w 0x4c02882df1556 0x5e00b80630b3a 0xd5c0f4803d0689 0x8600b801300a2) (w 0x1e46bd8ab307dd 0x4c55c80278512 0x13fc03180450482 0x4c00b802100a2)) (q (w 0x1be27f8d7a80d7 0x6a4163812111d5 0xfbc1b481c9062a 0x31438980e100de) (w 0x11414480790656 0x26a44a5406f80c6 0x2ae401380508103 0x296009801709fe)))))) (q (q (q (q (q (w 0x10041888c770321 0x2ae17087650d7e 0x6340708da10569 0xb8435f85e30156) (w 0x3e443a80f701e6 0x67420b85308213 0x85c1868361076a 0x234c281810911b6)) (q (w 0x3cc07b841f10ea 0x13b405284dd01f2 0x13fc55c806b0aca 0xb843b280170026) (w 0x8402282df1556 0x504022406b80c6 0x90403580630042 0x2960318021008a))) (q (q (w 0x3e420f814b11a5 0x2942b284ed02ba 0x11416f8aab00d6 0x862ce80630042) (w 0x216a035c11d1c2d 0x3fc17c40a58042 0x13c6218e11007a 0x4c028835703d2)) (q (w 0x4666bd8e02809f 0x3ccc701411d90aa 0x125c0d682c710aa 0x2ae4031885d1b92) (w 0x29c200411f8026 0x1d1c2be877b06aa 0x178c08e82df1556 0x217442688630b3a)))) (q (q (q (w 0x29e0098ab900c6 0x162c67d808f02a5 0x1a34194835d012e 0x215465e865708c2) (w 0x1c4c16f8aab10ba 0x2ae46e48063018a 0x3ec05381190026 0x2ae40278853023e)) (q (w 0x52c27f85010a06 0x218442e80a51b92 0x144031802110c6 0x5e00b859d0026) (w 0x8616585810305 0x13e05b87270b7d 0x18c019894306d5 0xd4c362408f8026))) (q (q (w 0x4f204bc0131ce6 0x238c30e88c701f2 0x11447589e111f6 0x1e402940a580c6) (w 0x278c3be86dc814f 0x143407c82c7092e 0x2de031802d1472 0xb1c24b85790aa9)) (q (w 0xb451c850d016e 0x11942bf40b780c6 0x3ee115827304f2 0x46654b84651565) (w 0x155436e85790ef9 0xb1c07c849713c6 0x18c0478044823b 0x1b140ed8096811f))))) (q (q (q (q (w 0x157c04a8796812f 0x25c119816106d6 0x25e544801300ea 0x150c25783e9099d) (w 0xa5c47382331a7a 0x388204bc297012e 0x1d465483b101fe 0x4c04680950026)) (q (w 0x14140a0411f9512 0x4f60c68139926e 0x95409e8c6d1199 0x47c09ec2e10d7e) (w 0x181c047809706e2 0xa5c03185691512 0x47e0098051002e 0x4c0288d21012d))) (q (q (w 0x25e0318569052e 0x5cc04b82290059 0x24a40318017023e 0x1d40ac8252812f) (w 0x1efa08fca890026 0x3e4027414781f2 0x23fc49b88cd0a0a 0x181c08f8a89011e)) (q (w 0x18c2b480970542 0x4c0288017052e 0x181c047811f00b6 0x18c2b48a890542) (w 0x4c0288017052e 0x37ec0f8404f812e 0x34f40b0836b0a86 0x239c54480131602)))) (q (q (q (w 0x15a414b801300a2 0xcfc542411f80c6 0x12bc3778079057a 0x1444738d3d0a86) (w 0x47c2b482970026 0x25e0318017012e 0x195c7108d171c4d 0x12ac26380ff0a8e)) (q (w 0x24bc49b84d500ea 0x15a4136801300a2 0x2a24046892900c6 0x4c02882970ad2) (w 0x172c499411f80c6 0x16c47f8937119a 0xb643b787bb023e 0x13c04b8371005a))) (q (q (w 0x31b2016c063002e 0x242c46c80a101b2 0x5aa027c2e10d7e 0x18c2b4802d17ce) (w 0x7ea04bc017052e 0x1d41dc84251a42 0x47e14b801306ae 0xd3c27f8d7b01a1)) (q (w 0x1afc019852902e6 0xb404b811f05c2 0xa5c03185691512 0x3460098051002e) (w 0x2e0463680f5028d 0x239c4978883119a 0xcc12d80d10132 0x31438982e10d7e)))))))) (q (q (q (q (q (q (q (w 0x15a4544802d023e 0x14400b829700c6 0x1ac23b40998026 0x256c47688d301f2) (w 0x1c4c16f8719120a 0x348404c406b818a 0x96c019811f00d6 0x144544802d0bc6)) (q (w 0xa5c03185690026 0x2fc0fd406b802e 0xe3c0e286ef18ae 0x2c0469e85f90a86) (w 0xb404b806b0466 0x4c02880630ad2 0x432016c017052e 0x302035c83f04f6))) (q (q (w 0xbd2016c02d033e 0x2e4a04bc6031ac6 0xdf404b83510742 0x280c22b816b119e) (w 0x303c2b286031582 0x5c14b802d1aaa 0x215204bc01300a2 0x10f204cc565014a)) (q (w 0x23b446980a581f2 0x109205fc94b10c2 0xfba068c01306a6 0x43c068804108ca) (w 0x106458801300ea 0x28e428280a510dd 0x15d40e3886a81eb 0x2aa086c85710de)))) (q (q (q (w 0x3e407980f710ea 0x3d4086814f0b3e 0x234419a81c68157 0x240c286895912aa) (w 0x178c03180990156 0x104458808f0aca 0xa5c01680971a42 0x2ae0098051002e)) (q (w 0xd84042819d0e9d 0xa241fb83db029a 0x13a40ae832b028a 0xb8407c876f0ee6) (w 0x23bc43c88c705b2 0x96c42a88f711e6 0x47e24b801300a2 0x13bc3478079037d))) (q (q (w 0x53600988d706ca 0x3ccc0a682a313c5 0x34840478041029e 0x5c14b802d1162) (w 0x33ea0a6c01300a2 0x195c3468b1706ba 0x53442982c70476 0x348404784970082)) (q (w 0x5c14b802d1162 0x7120a6c01300a2 0x159408f814d169e 0x348402088b1011e) (w 0x5c14b802d012e 0x25e055801300a2 0x1a3c346866f037d 0x574194807909fe))))) (q (q (q (q (w 0x217c20f831f0512 0x18c05580971206 0x104458808f0aca 0x5c14b802d1a42) (w 0x159405f801300a2 0x348402088b1011e 0x14400b8297005a 0xe3c08740418026)) (q (w 0x1440168d210082 0xb600b82970026 0x261c60682bd1541 0x18c0198505130a) (w 0x106009805101a2 0xd8204bc4eb1819 0x70c055c0f301ee 0xcec24a835b0086))) (q (q (w 0xddc03a85050956 0x1c471389370af6 0x24ac44189310452 0x1440688033125e) (w 0x1e3c16c876f0026 0x18c16e8ae305be 0x5c01680c10a52 0x1a3c06b850e80eb)) (q (w 0x1a205fc01306ae 0x13fc0e180e50316 0x1a616e8ae3017e 0x13fc26d8bc51885) (w 0x125420140bf8026 0x70c15280f3086e 0x13542bd8043017e 0xf6c49588831262)))) (q (q (q (w 0x24bc034885b07b2 0x1d41ab816d0e96 0x144068808d0066 0xb7c555878f0026) (w 0x1a600b802d00c6 0x14403480171a39 0xd5c12e40758026 0x24a403480750026)) (q (w 0x3cc07b830c80eb 0x52c0908401076a 0x3942a38096817f 0x4c2cf82d5021f) (w 0x26020a5c14f1b4e 0x52c27f85050246 0x254453988f31b4e 0x48e031803310ce))) (q (q (w 0x141402080e51341 0xb8435f80330a1a 0x10603182df1556 0xcc0ae80e5012d) (w 0x48c02082a50a8e 0x1594009805101a2 0xb4031801700ea 0xfbc0068592812f)) (q (w 0x159400980510016 0x57408782a48247 0x48c04b810b021f 0x18c01982e10d7e) (w 0x34403a8565011a 0x85a046c01300a2 0x25e17080bf0eca 0x34741e381710389)))))) (q (q (q (q (q (w 0x4c028808d052a 0x72a046c075002e 0x241447688610102 0x1d603a8565011a) (w 0x27dc13081630ad1 0x4c0288063011e 0x8c403f408d8726 0xc04076407f8f72)) (q (w 0x1fc076c3571886 0x40c0e184ff0a0a 0x1441b580e501fe 0xd5c5f7407f8026) (w 0x2341c9807e8297 0x3945148b36811b 0xdac1188ef70016 0x18c42e8013011e))) (q (q (w 0x95c22f8632811f 0x53614a822704ea 0x54e17086bf011e 0x3b43dc82310009) (w 0xdac07f84ff0a0a 0xdac072815d0026 0x54c076c1050aca 0x4c0288063011a)) (q (w 0x4c028808d029a 0x40c0258860811b 0x12e009805101ca 0x307c0ee8e0b1121) (w 0x4c028804b06d6 0x405d81448207 0x2a8410b836d05da 0x15944a58861092e)))) (q (q (q (w 0x7241b383db1252 0x1afc3b28aab0206 0x1a1417082df018a 0x2414447896112be) (w 0x1d41b8808d1276 0xb40318017060a 0x219c02788f280eb 0x10d2027c063008a)) (q (w 0x1a343478c810606 0x5ec1e7800b03e6 0x14427f8505126e 0x45402280170026) (w 0x18c00180750012 0x151c372405d80ba 0x19402e82a501b6 0x1dcc03a804500c2))) (q (q (w 0x176060806305c2 0xd7406f84350d1d 0x141449b817b0016 0x2408a804509fe) (w 0x93c031800300ea 0x4c028805d14ba 0xa6c0f940098182 0x151402f827504f2)) (q (w 0xa9406d85470922 0x2974127815f0012 0x4c028800300ba 0xb843b98075008a) (w 0x260608063002e 0x1760f980950efd 0x9e2014c0291391 0xa4099801b003e))))) (q (q (q (q (w 0x174003835d01be 0x5ec55282a1049e 0x14427f8505126e 0x1d402280170026) (w 0x2411e80c100c6 0xa8402e401b805a 0xa6c01b401f954a 0x1c1d0824e8053)) (q (w 0xa4552801f0542 0x8f400d834f08d6 0x4c02880c10012 0x26016801700ea) (w 0x28e428689e310dd 0x11428285650132 0x1afc27f83c700c6 0x6e03a800905c2))) (q (q (w 0x6c1a78a2f0e01 0xc0488c6900ca 0x1d4022801300a2 0x18c00b82e10ee6) (w 0x165a00fc0090aca 0x2640c0857b1596 0x68201bc565005a 0xdc1ae812d0742)) (q (w 0x48c03c859301ba 0x1afc16c872518d2 0x28407282df1556 0xb843b9870109c2) (w 0x242b2804502ba 0xa455282a104f6 0x18c00d834f08d6 0x7c11e801700ea)))) (q (q (q (w 0xde0098051005a 0x9421884470f41 0xa401b8e8f000e 0xa941a7854708d6) (w 0x242b2801f0036 0x26016801300a2 0x2e200dc2e71261 0x240dd82950496)) (q (w 0x1d400b801300a2 0x7e06c82888013 0x1d1c4a58e5110c2 0x1a1416f8aab004b) (w 0x2448288ed11a6 0x1d4022802d002e 0x35ec46b400980c6 0x18c022802701f2))) (q (q (w 0xe3c67d403789fe 0x24dc0bd803700bf 0x4c02884ff0a0a 0x1aa01bc063008a) (w 0x90442b88530aea 0x18c02281c3126e 0x90402f406180ea 0xd3c23580610186)) (q (w 0x4c02880370386 0x18c0048075008a 0x17e14a858e806f 0x1d40098051006e) (w 0x48201bc0170012 0x219c44b89510142 0xecc20b835a80c3 0x84c00a814506c2))))))) (q (q (q (q (q (q (w 0x3e46368497042e 0x14340028987114a 0x1d9435f80451472 0xb7c55584ed05c2) (w 0x85c1748000800b 0x21d446d88d71542 0x107c07c80f301ee 0x140bd802709ba)) (q (w 0x18c022801300a2 0x2aac170876506e2 0x627f856505be 0x44378d7b0961) (w 0x13fc28285010a06 0x5603180450026 0x3cc43a81eb11b5 0x1dcc0228ce3083e))) (q (q (w 0x1a8c225406b8eca 0x215c42984f50612 0xf641ed84e100d6 0x540ae82a50e02) (w 0xdc2b284ed00c2 0x4c028805f008a 0xb843b9800900ea 0x18c00b82df1556)) (q (w 0xde4948015805a 0x19cc1fb84bf0001 0x16c671836d054e 0x252c43084971542) (w 0x234c34280370aca 0x2aac00a896112be 0xb417082df0ee6 0x14402f8063008a)))) (q (q (q (w 0x5c00480750026 0x2603189248003 0x39cc0e485b90035 0x24bc76f83570d1e) (w 0xb400b801309fe 0xd540d240158382 0x168c4e384950037 0x24cc2bd851508e2)) (q (w 0xb643dd83e71262 0x10ec49782dd15c6 0x24c201bc2a5069e 0x195c15e86410af6) (w 0x24dc1ab8dc5148a 0x70c49780e5006e 0x2416f8aab002a 0x14400b802d0002))) (q (q (w 0x56034823f0026 0xf434784df01ad 0x13fc76f8357004e 0xb74571801300a2) (w 0x24dc5f0814a807b 0xd3c01b80e502e6 0x8fc497803d0386 0x216c00a807f0376)) (q (w 0x400980510012 0x25a004c017005a 0x29cc4bd88f3029e 0x56433889712a2) (w 0xcc00a810b0081 0x159416f8aab09da 0x5c17086bf0246 0x4c028810501a2))))) (q (q (q (q (w 0x43c0048063005a 0x41417086bf0246 0xcc009805101a2 0x18c01680090aca) (w 0x3cc07b81e6806f 0x229424b83d1033a 0x14344d0886f130e 0xcc281850513c2)) (q (w 0x254c26f843c807b 0xb9c2d2888507c6 0x39cc2dc81c90b06 0x13fc01e83570d1e) (w 0xb843b286bf0026 0xcc00a82dd15c6 0x159416f8aab09da 0x5c031802d0012))) (q (q (w 0xdb201ec0370382 0x345c24b857b0cae 0x1062a38959130e 0x254c44d81111219) (w 0x227c088895480bf 0x69428a4069921e 0xd5403485a3138e 0x17c2bd84950676)) (q (w 0xd3c21d82dd15c6 0x6c28a405f854a 0x152423885a3138e 0x17c6e4886b10d2) (w 0x159427682dd15c6 0x10ec03182df1556 0x49200dc2a5069e 0x37145228657057a)))) (q (q (q (w 0x39400d804106ae 0x8fc01e815d054a 0x1440198015006e 0x242b284ed0026) (w 0xb400082df1556 0xa4200ac063002e 0xe443f5883908ea 0xca45478a0917c2)) (q (w 0x240449c808f0502 0xb64392801300c6 0x6e2b282e10d7e 0x18c00980ed00a1) (w 0x541c0801b0726 0x4c0288009020a 0x2601680630002 0x21419183290909))) (q (q (w 0x13bc10b80e5057a 0x10f455080f301ee 0x15944a58861092e 0x14412d88ed1252) (w 0x2aac17087650026 0x223c031893b05be 0x6e0258326802b 0x10144cc83571aad)) (q (w 0xaf432b801b0392 0x252c24b8aa106da 0x1a1400a89290aca 0x24144b0895f12c6) (w 0x31400980091276 0xb7c55582e10d7e 0xb403180170002 0x5612081c28013)))))) (q (q (q (q (q (w 0x23dc46e80f9003d 0x6e0318045121e 0x3bc4023844102a1 0x2e040a381d70c8a) (w 0x15ec00fc2c718da 0x220c49888cd11ce 0x54281801b1256 0x1afc16c804f10b6)) (q (w 0x1c4c16f8aab05c2 0xb400b8001018a 0x560318009008a 0xb7c555840f05fd) (w 0x236c4f188f48037 0x21d4055403792a6 0xf4421e819d042e 0x13b424b811f0e8e))) (q (q (w 0x18c02280610af6 0x23ac00f88d0807b 0xdc2bd803d1116 0xb843b286bf05b2) (w 0x2aac27680c50e26 0x6c022806105be 0x400480150aca 0x7e0318017005a)) (q (w 0x214c442874710a9 0xde03180451b92 0x7c2818471069d 0x1594030801b006e) (w 0x416f8aab002a 0x24022802d002e 0x94476401580c6 0x5448288d30d0a)))) (q (q (q (w 0xb400b82df1556 0x560318009008a 0x24c4466804d1701 0x304294885b125e) (w 0x1afc009805104b6 0x114016801705c2 0x541b880630012 0x9c03c80d48037)) (q (w 0x1afc00980f918da 0x1544013401f85c2 0x2b8c3448b170b72 0x379a012c4ff05ba) (w 0xfb401288d10cae 0x4c0288005003e 0x18c02282df1556 0x1a32002c4ff0aca))) (q (q (w 0x125c1b6865701ce 0x372442b888510de 0x14142808503000a 0x5416c872509fe) (w 0x18c022856500c2 0x5c004801b005a 0xc241db8200800b 0x21ac27a85490582)) (q (w 0x3724426885710a6 0xf641ed84e100d6 0x574152834f0e02 0x15942768061000a) (w 0x1dcc16c87250036 0x416f8aab05c2 0x24022802d002e 0x13fc00f400180c6))))) (q (q (q (q (w 0x7b400f400585ae 0x252c430849700b6 0x446989290aca 0xb843b98009008a) (w 0x6031801300a2 0x68c1ac835f04a5 0x26156829f0026 0x56000803b02ad)) (q (w 0x63c00bcd2d0421 0x11424b801501f2 0x81c03180010076 0x107c0c788ea802b) (w 0x1ec103801511a2 0xa7c1568009050a 0xec00980630146 0x15bc27740098002))) (q (q (w 0x234c46380e1017e 0x2aac42782e10eca 0x20200ac49705be 0x5407c8b810242) (w 0x1afc55584ed109e 0x11424b82e105be 0x3f43b783fe802b 0x106476680b71426)) (q (w 0x11424b80130a9a 0x401d88d300c6 0x2d9c24988d68037 0x20bc1cb839b0332) (w 0xec00988c70036 0x81c00b401b8002 0x2d9c24986c4802f 0x5c1cb839b0332)))) (q (q (q (w 0x4c00d80f9023a 0x401d8045092e 0xe2c000401780c6 0x107c103818e8037) (w 0xec46888eb00c6 0x124c09540258002 0xe5c1cd819916ce 0x4c00d8017004a)) (q (w 0x94a004c0090002 0x2e940cd8afd073a 0x4c00bc07b053a 0x108468440258002) (w 0x2d9c4f28027800e 0x18c1cb839b0332 0xe2c012402d8026 0x2401bc565005a))) (q (q (w 0x2ae403740098002 0x107c05984ff0a1a 0xec0228013002a 0x4004813f0b3a) (w 0x2600d80630ad2 0x2200ac063004d 0x4c0288001006e 0x107c2db88d28013)) (q (w 0xec022832b01f2 0x6e10380630002 0x125c21e8109001d 0x1b14006800711ae) (w 0x2794095870f0016 0x6c1cb839b0332 0x18c000803b008a 0x2600980510012))))))))) (q (q (q (q (q (q (q (w 0xe6c0cc89e51c4d 0x242b28025072e 0xe2c00980510002 0x153422440098002) (w 0x2154413849713da 0x1140608dc910c2 0x2403180010076 0x1440048001093a)) (q (w 0x66c2d3400b8026 0x4005849d00f6 0xe2c00980510012 0x8bc41740018002) (w 0x235443a88d3118e 0xcc19580f9083e 0x69c7494009840e 0x2e000801306ba))) (q (q (w 0x4c02881950011 0x29c64a400d80c6 0x1ddc07289cf194e 0x23ec4f084ab07e6) (w 0x1440f480630066 0xcaa007c8ed0026 0x3c1ab8ca701ca 0x14447587231062)) (q (w 0x18ca007c2070026 0x4ec22f8295091a 0x18c08b835300a6 0x6e0f480010026) (w 0x81c00681cb001d 0x1622006c001019a 0x3e59d85c908be 0x36031800d0011)))) (q (q (q (w 0x5a4015821b03a1 0x96000801308fe 0x4a013c0630b0d 0x347409d403782b2) (w 0xf60008063006e 0x9a020c5050751 0x4d2013c2070396 0xc409d80630002)) (q (w 0x4012802706ae 0x3400480630026 0x4066846300c6 0x11541e583fa801b) (w 0x3844653875d1942 0x12940e383291ce2 0xcc47688fb13c2 0x1440ca801100c6))) (q (q (w 0x9fc28840118026 0x2442c989eb0512 0x3ec1b480a900f2 0x1440f4800100c6) (w 0x9e17086bf0026 0x255428689e90fd9 0x3943ae899f0532 0x9c09d8b5f06a6)) (q (w 0x4403180330002 0x4c02881950036 0xb8435f82d90ede 0x1e40298ca6804f) (w 0x252c21e84ef01ca 0x6c00881e9004e 0x460098051032a 0x6e413f80ff03c9))))) (q (q (q (q (w 0x3ec05483690122 0x65400080630276 0x9e009805103d2 0x329c09d817f06d1) (w 0xbc01883bf1c22 0x7a40ca801106ae 0x4c028800100c6 0x27841d484a48023)) (q (w 0x23b447988ef11f6 0x18c00980510002 0x4c028803d01d6 0x14341d48954805f) (w 0x25344a5895112b2 0xf40318033005e 0x42318011004a 0x243a017c01300a2))) (q (q (w 0x241448589130082 0x9401e802f120e 0x18c019801300a2 0xbe00084630022) (w 0x4d2020c2950c65 0x4ec009804786ae 0x40a480630062 0x42318011005e)) (q (w 0xbe07c80768023 0x231c47d861d13c2 0x12e03180330002 0xf5c0218471096d) (w 0x16d4250877f11ba 0x235c0df81df0782 0x235403180330002 0x23841388ab310ea)))) (q (q (q (w 0x3dc3b787731472 0xb84200807901f2 0x13bc21e805b05b2 0x4c028804b029e) (w 0x10e1d080630066 0x240c468847912b1 0x1c4c03940438086 0xf042338a648097)) (q (w 0x13e1d1813a809b 0x17e0008063009a 0x10e00880430019 0x1ddc671852d0955) (w 0x3e4058804b0eb6 0x23bc47d861d13c2 0x447688c711c6 0x18c019801300a2))) (q (q (w 0x2f4116820a80c3 0xa6c08d80490052 0x40318d1d0276 0x23541d488e08053) (w 0x864052806991b2 0x1441d0802901ea 0x400684630026 0x53c02180630066)) (q (w 0xcc02d801100c2 0x49a014c01100c6 0x9c425583f50972 0x1d6c3bb84e719c6) (w 0x256428683350096 0x25344a588d1083e 0x4c02880291206 0x340b780630066)))))) (q (q (q (q (q (w 0x3c09d40118022 0x401880630016 0x50c01c877e8017 0x16ac4b581e1032e) (w 0x147c02c868b0b52 0x97c0d3835d015e 0x118c00580630382 0x3e00980510002)) (q (w 0x161402080b50179 0xa5405c80c7049a 0xa6000801300a2 0x4401883a1009d) (w 0x360008063001a 0x46430854d07a9 0x65400883a1104d 0x11ea01cc01300a2))) (q (q (w 0x44222827b05a2 0x14441389ed118a 0x215c00084630026 0x2184437850510be) (w 0x3a44dd83fa8023 0x144013801b06a6 0x118c03180330026 0x6e000886f10c2)) (q (w 0x4400d805f0219 0x118c00980510072 0x141442a885f0002 0x2184031803310de) (w 0xea44354011801a 0x9401e401b90c6 0xcc28288670036 0x6e000806310de)))) (q (q (q (w 0x4400d85750d45 0x4231801300a2 0x34430886f10ae 0x3c14588268023) (w 0x2134431886110ae 0x2c435885510be 0x4c02884630022 0x209a007c00d0002)) (q (w 0x33ec00dc28b0746 0x144005886b001e 0x218442b84630026 0x215442f884d10c6) (w 0x40088031001a 0x1a2c22585dc8017 0x97c0d3835d0a42 0xc433980130382))) (q (q (w 0x18c023400f8002 0xc4009800f19f6 0x6c43540258002 0x3c67d80250052) (w 0x218442b84630016 0x215442f884d10c6 0x40088031001a 0x22006c3990017)) (q (w 0x26005803b00c6 0xe6c0cc89e50275 0x4031800d0012 0x26005801300a2) (w 0x21bc41385050a79 0x24430885f093a 0x18c019801300a2 0xe6c09d400d8016))))) (q (q (q (q (w 0x3e0008063072e 0x15341e989bb06dd 0x24413886110be 0x3407e8031001e) (w 0x4c02880010016 0xa6c02483ea8013 0xa841e1400b80c6 0x3fc04881ae801b)) (q (w 0xdcc157805305ca 0x6540568265003a 0x4009806303d2 0x461c982f6801f) (w 0x212a00dc04d071e 0x14144e7886f1132 0xa94062850d1472 0x6c004401d808a))) (q (q (w 0x4c028800108c6 0x961c780088037 0x20a008c0110011 0x4c02880630286) (w 0x15ac4f487d8804f 0x13dc00e876f13b6 0x3c031804505b2 0x4c028800908c6)) (q (w 0x77c01380010036 0x44012801300a2 0x18c0fc4011804a 0x4200dc38d0002) (w 0x832008c009072a 0x40188057108a 0x5f2008c0090022 0x34c0158167063a)))) (q (q (q (w 0x161418086ef03a2 0x6f40e083f902ee 0x1612012c0010026 0x403180ad0232) (w 0x18c09d8227156a 0x1612013c0250002 0x403180ad0202 0x34c34a81d08053)) (q (w 0x6dc21381d5149a 0x161448f809308ca 0x9c014817d0002 0x82c34a81068073) (w 0x6dc13582f10356 0xa40be829b0f22 0x21c41f0403d8002 0x31d41a185230862))) (q (q (w 0xac0da80c9026e 0xd410281a10252 0x6dc3c880931a8e 0x24071846300c6) (w 0xae00980510002 0x12441dd8ce300d1 0xb8c3b9856b13b6 0x9ac17084f7003a)) (q (w 0x5f401c803d0056 0x940138029008a 0x1440008463019a 0x4403180090026) (w 0x40138462803b 0x96004801300a2 0x44000801d0062 0x2262008c009072a))))))) (q (q (q (q (q (q (w 0x3c469883d0032 0x118c430894b0012 0x24ec00980510002 0x241ca80630022) (w 0xc4014805a801f 0x4c02880250033 0x3c43080010012 0x7603180111276)) (q (w 0x7400c801b0011 0x1440008861001e 0x4449d80090026 0x26004838b00c6) (w 0x3342b2833f063d 0x1f2007c0090002 0x65442d88cd19ca 0x18c019856500a2))) (q (q (w 0x52008c0090026 0x14400081d31a42 0x6600480130aca 0x6e40e7827f1465) (w 0x8746c4851b0037 0x408b82a1051a 0x146400d401d83d2 0xa4c6c48c0b0a36)) (q (w 0x7a400e88b71bd6 0xc1c006401b8002 0x566f58014801b 0x14400c801b001d) (w 0x44004801300f6 0x1542ac81c48033 0x64000801301e2 0x242b28011002a)))) (q (q (q (w 0x351c141896a8023 0x18c0dd81df0532 0x159400980510002 0x1ec00880198012) (w 0xe84008c0090026 0x15941d180148037 0x56008801b0012 0xcc466827d0195)) (q (w 0x1e4004856500c6 0x762ad869a8037 0x7f470e83c90c2a 0x19b43ae828303ea) (w 0xd4c5bb80371c2a 0x18c00485650002 0x4c02881df0376 0x74c15684d2804b))) (q (q (w 0x242b2800100c6 0x9e009805103be 0x38742a283c9007d 0x9e4001815f00ca) (w 0x42ad801b0efe 0x134c0088019004a 0x242b280630016 0x6ec013896b03fa)) (q (w 0x54009805103be 0xd942e883788007 0x4c00080150006 0x180c15087f08007) (w 0x104c3a883ae8017 0x19c067809f013a 0x12442a0860904f6 0x10340438a0f046a))))) (q (q (q (q (w 0x129c0e883f1085a 0x86c4ea81b301ca 0x1d2c23f81690756 0x14400080630692) (w 0x4600485650026 0x7ec204853f05c5 0x1b200ac0011bd6 0xca414087250db2)) (q (w 0x22c0d9827f0772 0x34842d0818700f2 0x2c2ed8011002a 0x144000807b019a) (w 0xcc00485650026 0x52005c00300c6 0x2400583a10746 0x283c0d782728017))) (q (q (w 0x4600980510532 0x91a00ccedf0041 0x219c43581ef0a0a 0x23fc0b9801910de) (w 0x44127855b1252 0x76c07280ff079a 0x2c7108b77006e 0x242b2801300a2)) (q (w 0x2e00180630066 0x8c0ba81790261 0x6fc19680950a8a 0x2d44697840d193e) (w 0xa6c57a8603119e 0x4c028806318ca 0xe841d180150aca 0x24000824f0ab6)))) (q (q (q (w 0xa0414781cc8023 0x87c49b4019875e 0x23fa00dc72b1416 0xcc136801b0032) (w 0x15940b9800b00c6 0x159449480110012 0x180c00640118012 0x2400980510002)) (q (w 0x4c0c48050801b 0x3e005800e8033 0x6400480150742 0x92200dc0030016) (w 0x8649789370b76 0x434a85eb0179 0x9b42b280208047 0x7432b800d0006))) (q (q (w 0x56c12c85450046 0x414c8a0f036e 0x4c02880111a8e 0x2c00d81bd0ab6) (w 0xaea005c009001e 0xe9c29081c50c12 0xd5c006c0010026 0x3e004800b0026)) (q (w 0x341b2835d0029 0x3c00480130032 0x389a005c0030016 0x14411481731a3a) (w 0x242b280330026 0x388423f800300c6 0x144000813901ca 0xcc00485650026)))))) (q (q (q (q (q (w 0x4e4019400d80c6 0x3e03180090aca 0xc0048565125d 0x376c0778cfc8023) (w 0x3524588401982da 0x24ca00dc293030a 0x1414235801b0752 0x6449589370452)) (q (w 0x18c2b280330022 0x3400485850852 0x39423f80511c42 0x4c001800b001e) (w 0x242b289290002 0x36004852900e2 0x242b2813d0065 0x34044800d00c6))) (q (q (w 0x4602d8860801f 0x340318033001e 0x50427f83a6801b 0x3e00485650002) (w 0x3884522813503f5 0x18c019800f01ca 0xc0058585075a 0x14400683570002)) (q (w 0x2429480710026 0x36c2488480801f 0x14a400080130226 0xb843b985850066) (w 0x15940058063001e 0xe00680030012 0x6bc154854108b9 0x592005c0010366)))) (q (q (q (w 0x340400580ff182a 0x4031826502c6 0x242b2801300a2 0xcfc282802e8017) (w 0x15940008937119a 0x2c03180450012 0xc00580890006 0xc00580450022)) (q (w 0x7c028400180c6 0x18c00580450026 0x1440978004801b 0x3e400485650026) (w 0x13fc031800b008a 0x242b288cd001a 0x216c00180010016 0x159449480090aca))) (q (q (w 0x5c02840018012 0xe00080090026 0x4c028802d0716 0x1600080090aca) (w 0x235c4c280f90281 0xe6c24e819913ca 0x15940098051072e 0xec03180450012)) (q (w 0x172001c0030002 0x279404d8007002a 0x93c1cb839b0332 0x4c028800301fa) (w 0x401d80090aca 0x838b000a 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h61 h79 h94 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082628 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3919 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u98 Z1826 98),(R Z2779 u62 62)⟩,⟨⟨Z314,Z3991,Z314,Z314⟩,Z1187,Z2047,(R Z3096 u59 59)⟩,⟨⟨Z542,Z4068,Z542,Z542⟩,(R u94 (R u82 Z1332 82) 94),Z2224,Z3543⟩,⟨⟨(R u94 Z709 94),Z4156,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u94 Z1481 94),Z2513,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,Z1882,(R Z2881 u55 55)⟩,⟨⟨Z396,Z4010,Z396,Z396⟩,Z1218,Z2088,(R u63 Z3270 63)⟩,⟨⟨Z597,Z4095,Z597,Z597⟩,(R (R Z1389 u95 95) u123 123),Z2269,Z3596⟩,⟨(R (R Z827 u79 79) u112 112),(R u126 (R u94 Z1545 94) 126),(R (R Z2615 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3954,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4030,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1239,(R u34 Z2132 34),Z3339⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,Z1413,(R u111 Z2315 111),Z3651⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1668 1) 34),Z2655,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3972 u79 79) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1135,(R u111 Z1995 111),(R u126 Z2992 126)⟩,⟨⟨Z498,Z4048,Z498,Z498⟩,Z1282,Z2185,Z3465⟩,⟨⟨Z663,(R Z4136 u112 112),Z663,Z663⟩,Z1438,(R Z2377 u112 112),Z3735⟩,⟨Z951,Z1779,Z2699,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1836 98),(R u126 Z2787 126)⟩,⟨⟨Z330,Z3996,Z330,Z330⟩,Z1192,(R Z2059 u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,Z1344,Z2233,Z3572⟩,⟨⟨(R u94 Z717 94),Z4162,(R u94 Z717 94),(R u94 Z717 94)⟩,(R u94 Z1529 94),(R Z2539 u97 97),Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,Z1892,Z2898⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,Z1225,Z2102,(R u63 Z3274 63)⟩,⟨⟨Z605,(R (R Z4105 u39 39) u112 112),Z605,Z605⟩,Z1394,Z2276,Z3617⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1627 u16 16) u30 30) u31 31),Z2623,Z3835⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3958,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z2947⟩,⟨⟨(R u65 Z441 65),Z4035,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1251,(R u98 Z2151 98),Z3422⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,Z1423,Z2330,Z3670⟩,⟨Z917,(R u98 Z1735 98),Z2678,Z3880⟩⟩,⟨⟨⟨Z247,(R Z3976 u79 79),Z247,Z247⟩,(R (R Z1155 u31 31) u55 55),(R Z2007 u119 119),(R u126 Z2998 126)⟩,⟨⟨Z515,Z4054,Z515,Z515⟩,Z1288,(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨⟨(R Z667 u79 79),Z4142,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1442,(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3745⟩,⟨Z961,Z1792,(R (R Z2726 u55 55) u61 61),(R Z3906 u39 39)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3928 u39 39),Z88,Z88⟩,Z1021,(R u98 Z1841 98),(R u126 Z2794 126)⟩,⟨⟨Z342,(R Z4000 u112 112),Z342,Z342⟩,Z1210,Z2064,(R Z3123 u128 128)⟩,⟨⟨(R Z561 u79 79),Z4076,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1364 u31 31) u59 59),Z2242,Z3578⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u94 Z1534 94),(R u34 (R u18 Z2560 18) 34),Z3805⟩⟩,⟨⟨⟨Z172,Z3945,Z172,Z172⟩,Z1063,(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z405,(R Z4022 u39 39),Z405,Z405⟩,Z1229,(R Z2114 u97 97),Z3321⟩,⟨⟨Z614,(R Z4109 u39 39),Z614,Z614⟩,Z1399,(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1631 u16 16) u31 31),(R (R Z2642 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3963 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1114 82),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,(R u98 Z2158 98),Z3449⟩,⟨⟨Z637,Z4127,Z637,Z637⟩,Z1427,Z2342,Z3716⟩,⟨Z934,(R u98 Z1740 98),Z2682,Z3884⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,(R Z1176 u95 95),Z2028,Z3015⟩,⟨⟨Z524,Z4058,Z524,Z524⟩,(R u18 Z1303 18),(R u111 Z2203 111),Z3506⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4146,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1447,(R (R Z2457 u16 16) u47 47),Z3760⟩,⟨Z966,(R Z1798 u97 97),Z2745,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,Z1872,Z2870⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,Z1214,Z2077,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z581,Z4083,Z581,Z581⟩,Z1370,Z2257,Z3591⟩,⟨Z815,(R u126 (R u94 Z1539 94) 126),(R u98 (R u82 Z2586 82) 98),Z3817⟩⟩,⟨⟨⟨Z185,Z3950,Z185,Z185⟩,Z1070,(R u34 Z1911 34),Z2912⟩,⟨⟨(R u1 Z417 1),Z4026,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1233,(R u34 Z2122 34),Z3328⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1404,(R u111 Z2303 111),Z3639⟩,⟨(R u82 Z902 82),Z1649,Z2647,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3967 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),Z1988,Z2968⟩,⟨⟨(R Z483 u2 2),Z4044,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1273,Z2170,Z3460⟩,⟨⟨Z650,Z4131,Z650,Z650⟩,Z1432,(R u126 Z2363 126),Z3722⟩,⟨Z938,Z1754,Z2693,Z3896⟩⟩,⟨⟨⟨Z300,Z3985,Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),Z2040,Z3089⟩,⟨⟨Z531,Z4062,Z531,Z531⟩,(R u82 Z1323 82),Z2211,Z3538⟩,⟨⟨(R u94 Z703 94),Z4150,(R u94 Z703 94),(R u94 Z703 94)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2488,Z3765⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),(R Z2751 u125 125),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3920,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u98 Z1827 98),(R u126 Z2781 126)⟩,⟨⟨Z317,(R Z3993 u39 39),Z317,Z317⟩,Z1189,Z2053,Z3111⟩,⟨⟨Z546,Z4069,Z546,Z546⟩,(R u82 Z1334 82),Z2228,Z3553⟩,⟨⟨(R u94 Z711 94),Z4158,(R u94 Z711 94),(R u94 Z711 94)⟩,(R (R Z1499 u95 95) u125 125),Z2525,Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,Z1886,(R Z2883 u55 55)⟩,⟨⟨Z398,Z4012,Z398,Z398⟩,Z1222,Z2089,(R u63 Z3271 63)⟩,⟨⟨Z598,Z4099,Z598,Z598⟩,(R (R Z1390 u95 95) u123 123),(R Z2270 u112 112),Z3613⟩,⟨Z830,(R u126 (R u94 Z1546 94) 126),(R (R Z2616 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨Z194,Z3955,Z194,Z194⟩,(R u18 Z1083 18),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1242,(R u34 Z2134 34),Z3341⟩,⟨⟨Z624,Z4119,Z624,Z624⟩,Z1415,(R u111 Z2317 111),Z3661⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1669 1) 34),Z2656,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3973 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),Z1997,Z2994⟩,⟨⟨(R Z510 u66 66),Z4050,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1283,(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨⟨Z664,(R Z4137 u112 112),Z664,Z664⟩,Z1439,(R u127 (R u111 Z2420 111) 127),Z3737⟩,⟨Z952,Z1780,Z2700,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3924,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1010 82),(R u98 Z1837 98),(R u126 Z2788 126)⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,Z1197,(R Z2061 u112 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z558,Z4073,Z558,Z558⟩,Z1349,Z2235,Z3574⟩,⟨⟨Z719,Z4163,Z719,Z719⟩,(R u126 (R u94 Z1530 94) 126),Z2541,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z1894,Z2901⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,Z1226,Z2106,Z3317⟩,⟨⟨Z610,(R Z4106 u39 39),Z610,Z610⟩,Z1395,Z2281,Z3618⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1628 u30 30) u31 31),Z2624,Z3837⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3959,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z1942 98),Z2948⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1256,(R u98 Z2152 98),Z3437⟩,⟨⟨Z632,(R Z4124 u112 112),Z632,Z632⟩,Z1424,Z2331,Z3691⟩,⟨Z922,(R u98 Z1736 98),Z2679,Z3881⟩⟩,⟨⟨⟨Z275,(R Z3977 u79 79),Z275,Z275⟩,Z1156,Z2011,Z3001⟩,⟨⟨Z518,Z4055,Z518,Z518⟩,(R u18 Z1290 18),(R u111 Z2197 111),Z3493⟩,⟨⟨(R Z668 u79 79),Z4143,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1443,Z2446,Z3747⟩,⟨Z962,(R Z1794 u97 97),Z2732,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z1850,Z2795⟩,⟨⟨Z345,Z4003,Z345,Z345⟩,Z1211,Z2065,(R u126 Z3220 126)⟩,⟨⟨(R Z563 u79 79),Z4077,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1366 u31 31) u59 59),Z2247,Z3579⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u126 (R u94 Z1535 94) 126),(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,Z1064,Z1905,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z406,Z4023,Z406,Z406⟩,Z1230,(R Z2116 u97 97),Z3323⟩,⟨⟨Z615,(R Z4110 u39 39),Z615,Z615⟩,Z1400,(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),(R u94 Z1643 94),(R Z2643 u119 119),Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3964 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1115 82),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),(R Z4041 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,(R u98 Z2160 98),Z3452⟩,⟨⟨Z638,Z4128,Z638,Z638⟩,Z1428,Z2344,Z3718⟩,⟨Z935,(R u98 Z1742 98),Z2690,Z3885⟩⟩,⟨⟨⟨Z288,Z3982,Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),Z2029,Z3071⟩,⟨⟨Z525,Z4059,Z525,Z525⟩,(R u82 Z1316 82),Z2205,Z3521⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4147,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1464,(R (R Z2458 u16 16) u47 47),Z3762⟩,⟨Z967,Z1799,(R (R Z2747 u119 119) u125 125),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3933,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R Z1874 u39 39),Z2874⟩,⟨⟨Z384,Z4007,Z384,Z384⟩,Z1215,Z2080,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R Z588 u16 16),(R Z4085 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1375,Z2258,Z3593⟩,⟨Z820,(R u94 Z1540 94),(R u98 (R u82 Z2587 82) 98),Z3823⟩⟩,⟨⟨⟨Z186,Z3951,Z186,Z186⟩,Z1072,(R u34 Z1916 34),Z2921⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1234,(R u34 Z2125 34),Z3333⟩,⟨⟨Z619,(R Z4115 u112 112),Z619,Z619⟩,Z1406,(R u111 Z2304 111),Z3641⟩,⟨(R u82 Z906 82),(R (R Z1657 u95 95) u128 128),Z2652,Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3969 u39 39) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R u111 Z1989 111),Z2969⟩,⟨⟨Z486,Z4045,Z486,Z486⟩,Z1274,Z2172,Z3462⟩,⟨⟨Z651,(R Z4133 u112 112),Z651,Z651⟩,Z1433,(R u126 Z2365 126),Z3724⟩,⟨Z948,Z1766,Z2695,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z302,Z3986,Z302,Z302⟩,Z1182,Z2041,(R Z3092 u59 59)⟩,⟨⟨Z532,Z4063,Z532,Z532⟩,(R u94 (R u82 Z1325 82) 94),(R u111 Z2214 111),Z3539⟩,⟨⟨Z704,Z4153,Z704,Z704⟩,(R (R Z1473 u31 31) u61 61),Z2499,Z3773⟩,⟨(R u18 Z983 18),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),(R u98 Z1828 98),Z2782⟩,⟨⟨(R Z323 u39 39),(R Z3994 u39 39),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1190,Z2056,Z3113⟩,⟨⟨Z547,(R Z4070 u112 112),Z547,Z547⟩,Z1341,Z2229,Z3559⟩,⟨⟨(R u94 Z713 94),Z4159,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u94 Z1527 94),(R Z2537 u97 97),Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,Z1887,(R Z2884 u55 55)⟩,⟨⟨Z399,Z4013,Z399,Z399⟩,Z1223,Z2093,(R u63 Z3272 63)⟩,⟨⟨Z600,(R Z4103 u39 39),Z600,Z600⟩,(R (R Z1392 u95 95) u123 123),(R Z2271 u112 112),Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),(R u94 Z1547 94),(R (R Z2619 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3956,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1088 18),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1247,(R u98 Z2145 98),Z3385⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,Z1420,(R Z2327 u125 125),Z3665⟩,⟨(R u82 Z914 82),(R u34 Z1719 34),Z2670,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3974 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),(R u111 Z1999 111),Z2995⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,Z1285,(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨⟨(R Z665 u79 79),(R Z4138 u112 112),(R Z665 u79 79),(R Z665 u79 79)⟩,Z1440,(R u127 (R u111 Z2422 111) 127),Z3739⟩,⟨Z953,Z1789,(R (R Z2721 u55 55) u61 61),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),(R u98 Z1839 98),Z2789⟩,⟨⟨Z333,Z3998,Z333,Z333⟩,Z1200,(R Z2062 u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z559 u79 79),Z4074,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1355,Z2236,Z3575⟩,⟨⟨Z735,Z4165,Z735,Z735⟩,(R u94 Z1532 94),(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z1898,Z2904⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,Z1227,Z2109,Z3318⟩,⟨⟨Z612,(R Z4107 u39 39),Z612,Z612⟩,Z1397,Z2283,Z3619⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2630,Z3839⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3961 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R u98 Z1943 98),Z2958⟩,⟨⟨(R u65 Z446 65),(R Z4038 u39 39),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,(R u98 Z2154 98),Z3446⟩,⟨⟨Z633,Z4125,Z633,Z633⟩,Z1425,Z2333,Z3697⟩,⟨Z924,(R u98 Z1737 98),Z2680,Z3882⟩⟩,⟨⟨⟨Z277,(R Z3978 u79 79),Z277,Z277⟩,Z1158,Z2025,(R u126 Z3003 126)⟩,⟨⟨Z519,(R Z4056 u112 112),Z519,Z519⟩,(R u18 Z1297 18),Z2200,Z3495⟩,⟨⟨(R Z670 u79 79),Z4144,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1445,Z2447,Z3756⟩,⟨Z963,(R Z1795 u97 97),Z2733,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,Z1852,Z2802⟩,⟨⟨(R Z348 u79 79),Z4004,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1212,Z2067,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨(R Z564 u79 79),(R Z4079 u39 39),(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1367 u31 31) u59 59),Z2252,Z3582⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 (R u94 Z1536 94) 126),(R u98 (R u82 Z2577 82) 98),Z3809⟩⟩,⟨⟨⟨Z175,Z3947,Z175,Z175⟩,Z1065,(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4024,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1231,Z2117,Z3325⟩,⟨⟨Z616,(R Z4111 u39 39),Z616,Z616⟩,Z1401,(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),(R u94 Z1644 94),(R (R Z2645 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3965 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u94 (R u82 Z1119 82) 94),Z1955,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4042,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R u98 Z2161 98),Z3456⟩,⟨⟨Z643,Z4129,Z643,Z643⟩,Z1429,(R Z2354 u62 62),Z3719⟩,⟨Z936,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691,Z3886⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3983,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2031,Z3084⟩,⟨⟨Z529,Z4060,Z529,Z529⟩,(R u94 (R u82 Z1319 82) 94),(R u111 Z2207 111),Z3524⟩,⟨⟨(R u94 Z700 94),Z4148,(R u94 Z700 94),(R u94 Z700 94)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2459 u16 16) u47 47),Z3763⟩,⟨Z970,(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R Z1875 u39 39),Z2878⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,Z1216,Z2083,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z595,Z4088,Z595,Z595⟩,Z1381,Z2259,Z3594⟩,⟨(R (R Z825 u79 79) u112 112),(R u126 (R u94 Z1541 94) 126),Z2594,Z3826⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3952 u112 112),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1074,(R u34 Z1917 34),Z2922⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u34 Z2128 34),Z3335⟩,⟨⟨Z620,Z4116,Z620,Z620⟩,Z1407,Z2307,Z3642⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1663 1) 34),Z2653,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3970 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,Z1991,(R Z2990 u62 62)⟩,⟨⟨Z488,Z4046,Z488,Z488⟩,Z1277,Z2174,Z3463⟩,⟨⟨Z652,(R Z4134 u112 112),Z652,Z652⟩,Z1436,(R u126 Z2374 126),Z3726⟩,⟨Z949,(R Z1769 u39 39),Z2696,Z3898⟩⟩,⟨⟨⟨Z303,Z3987,Z303,Z303⟩,Z1184,Z2043,(R Z3093 u59 59)⟩,⟨⟨Z534,Z4065,Z534,Z534⟩,(R u82 Z1329 82),(R Z2220 u123 123),Z3540⟩,⟨⟨(R u94 Z705 94),Z4154,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u94 Z1478 94),Z2511,Z3774⟩,⟨(R u82 Z997 82),(R u34 Z1811 34),Z2753,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1008 82),(R u98 Z1829 98),Z2783⟩,⟨⟨Z329,Z3995,Z329,Z329⟩,Z1191,(R Z2058 u112 112),Z3117⟩,⟨⟨Z548,Z4071,Z548,Z548⟩,Z1343,Z2230,Z3560⟩,⟨⟨(R u94 Z716 94),Z4160,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u94 Z1528 94),(R Z2538 u97 97),Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3940 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,Z1888,Z2897⟩,⟨⟨Z400,Z4014,Z400,Z400⟩,Z1224,Z2096,(R u63 Z3273 63)⟩,⟨⟨Z603,(R Z4104 u39 39),Z603,Z603⟩,(R (R Z1393 u95 95) u123 123),(R Z2275 u112 112),Z3616⟩,⟨(R u18 (R u1 Z836 1) 18),Z1606,(R (R Z2620 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3957,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z2946⟩,⟨⟨(R u65 Z440 65),Z4034,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1248,(R u98 Z2148 98),Z3417⟩,⟨⟨Z630,Z4121,Z630,Z630⟩,Z1421,Z2329,Z3666⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),Z2673,Z3875⟩⟩,⟨⟨⟨Z244,(R Z3975 u79 79),Z244,Z244⟩,(R (R Z1154 u31 31) u55 55),(R u111 Z2002 111),(R u126 Z2997 126)⟩,⟨⟨Z513,(R Z4053 u39 39),Z513,Z513⟩,Z1286,(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨⟨(R Z666 u79 79),(R Z4139 u112 112),(R Z666 u79 79),(R Z666 u79 79)⟩,Z1441,(R u127 (R u111 Z2425 111) 127),Z3741⟩,⟨Z960,Z1791,(R (R Z2722 u55 55) u61 61),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3926,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1012 82),(R u98 Z1840 98),(R u126 Z2793 126)⟩,⟨⟨Z336,(R Z3999 u112 112),Z336,Z336⟩,Z1202,(R Z2063 u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4075,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1363 u31 31) u59 59),Z2241,Z3577⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u126 (R u94 Z1533 94) 126),(R u34 (R u18 Z2557 18) 34),Z3803⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,Z1058,(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,Z1228,(R Z2112 u97 97),Z3319⟩,⟨⟨Z613,(R Z4108 u39 39),Z613,Z613⟩,Z1398,Z2294,Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z2641 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3962 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1260,(R u98 Z2157 98),Z3447⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,Z1426,Z2338,Z3701⟩,⟨Z926,(R u98 Z1739 98),Z2681,Z3883⟩⟩,⟨⟨⟨Z282,(R Z3979 u79 79),Z282,Z282⟩,Z1161,Z2026,(R u126 Z3004 126)⟩,⟨⟨Z522,Z4057,Z522,Z522⟩,(R u18 Z1302 18),(R u111 Z2201 111),Z3496⟩,⟨⟨Z671,Z4145,Z671,Z671⟩,Z1446,(R Z2456 u47 47),Z3758⟩,⟨Z964,(R Z1796 u97 97),Z2736,(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3931 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,Z1860,Z2859⟩,⟨⟨(R Z352 u79 79),Z4005,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1213,Z2076,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z565,Z4081,Z565,Z565⟩,Z1369,Z2253,Z3589⟩,⟨Z814,(R u94 Z1538 94),(R u98 (R u82 Z2583 82) 98),Z3813⟩⟩,⟨⟨⟨Z184,(R Z3949 u39 39),Z184,Z184⟩,Z1069,(R u34 Z1910 34),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z415 1),(R Z4025 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1232,(R u34 Z2119 34),Z3327⟩,⟨⟨Z617,(R Z4112 u39 39),Z617,Z617⟩,Z1403,(R (R Z2302 u47 47) u61 61),Z3637⟩,⟨(R u82 Z901 82),(R u94 Z1646 94),(R (R Z2646 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3966 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u111 Z1986 111),Z2965⟩,⟨⟨Z455,Z4043,Z455,Z455⟩,Z1268,(R u98 Z2163 98),Z3458⟩,⟨⟨Z644,Z4130,Z644,Z644⟩,Z1430,(R u126 Z2361 126),Z3721⟩,⟨Z937,Z1746,Z2692,Z3895⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3984,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R Z2034 u39 39),Z3085⟩,⟨⟨Z530,Z4061,Z530,Z530⟩,(R u82 Z1322 82),(R u111 Z2209 111),Z3536⟩,⟨⟨Z702,Z4149,Z702,Z702⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2460 u16 16) u47 47),Z3764⟩,⟨(R u18 Z972 18),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,Z1881,(R Z2880 u55 55)⟩,⟨⟨Z395,Z4009,Z395,Z395⟩,Z1217,Z2086,(R u63 Z3269 63)⟩,⟨⟨Z596,Z4093,Z596,Z596⟩,(R Z1388 u95 95),Z2265,Z3595⟩,⟨(R (R Z826 u79 79) u112 112),(R u126 (R u94 Z1542 94) 126),Z2597,Z3829⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3953,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4029,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1236,(R u34 Z2131 34),Z3337⟩,⟨⟨Z621,Z4117,Z621,Z621⟩,Z1411,(R u111 Z2313 111),Z3644⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1666 1) 34),Z2654,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3971 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,(R u111 Z1993 111),(R Z2991 u62 62)⟩,⟨⟨Z497,Z4047,Z497,Z497⟩,Z1280,Z2179,Z3464⟩,⟨⟨Z653,(R Z4135 u112 112),Z653,Z653⟩,Z1437,(R u126 Z2375 126),Z3733⟩,⟨Z950,Z1778,Z2697,Z3900⟩⟩,⟨⟨⟨Z308,Z3988,Z308,Z308⟩,Z1185,Z2044,(R Z3094 u59 59)⟩,⟨⟨Z541,(R Z4067 u39 39),Z541,Z541⟩,(R u94 (R u82 Z1331 82) 94),Z2223,Z3542⟩,⟨⟨(R u94 Z707 94),Z4155,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u94 Z1479 94),Z2512,Z3786⟩,⟨(R u82 Z998 82),(R u34 Z1813 34),(R Z2778 u62 62),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
