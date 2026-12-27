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
private def s2568089 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10200834072) (lf 548871) (lf 548871)) (lf 15637749927) (lf 1053962173398221003) (lf 1695919)) (node (node (lf 112710479126669) (lf 1687587) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 133605361344659) (lf 25636634718)) (node (node (lf 84023517438318590189256710) (lf 117660629778496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772813337) (lf 1794139) (lf 3408183)) (node (node (lf 8117288054694580748428) (lf 128658296356966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 581699) (lf 1612345848116297798) (lf 3211625))) (node (node (node (lf 4764917767) (lf 133051108442136) (lf 4764917767) (lf 4764917767)) (lf 90067113590792198824411146) (lf 15906513101) (lf 1666395641519816786)) (node (node (lf 113811198697611) (lf 16107462768) (lf 113811198697611) (lf 113811198697611)) (lf 32439284424723) (lf 14832804051) (lf 3449251)) (node (node (lf 10330573028832560988180) (lf 15704342595) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614297269) (lf 120410617757850) (lf 3473729)) (node (lf 417827) (lf 56630687899719) (lf 62129454243881) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 126454307012636) (lf 110510650499207) (lf 110510650499207)) (lf 1417387) (lf 62128917192777) (lf 16712114419)) (node (node (lf 1812127763) (lf 131953073193006) (lf 1812127763) (lf 1812127763)) (lf 8929043885775664726162) (lf 12617996333166656798742) (lf 3162391)) (node (node (lf 1269787) (lf 14362124374) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 6510338139) (lf 3342667)) (node (lf 1026919682631073954) (lf 7047028807) (lf 59930565173291) (lf 3539321))) (node (node (node (lf 2885902347) (lf 827422) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 63227757764691) (lf 13872528070709319761976)) (node (node (lf 46731190542357) (lf 136351656640566) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796967) (lf 66526426882073) (lf 3309861)) (node (node (lf 120409073885339) (lf 1876064) (lf 120409073885339) (lf 120409073885339)) (lf 1532061) (lf 133606435250403) (lf 3318163)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 16175177963) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 5436448843) (lf 62129722695729)) (node (node (lf 17043571204103) (lf 14630469667) (lf 17043571204103) (lf 17043571204103)) (lf 132503030800529) (lf 1089990970819895442) (lf 8657969249)) (node (node (lf 100615582834823) (lf 15369502784) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023607) (lf 50033349713947) (lf 3522871)) (node (node (lf 1288081172555055118) (lf 131957099724906) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 598083) (lf 15638257891) (lf 3391851))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 8707854109071898132620) (lf 134706483716275)) (node (node (lf 927837190414786694) (lf 100067235512366) (lf 927837190414786694) (lf 927837190414786694)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3383707)) (node (node (lf 119307280507029) (lf 14362984534) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 53332555816989) (lf 3178821)) (node (lf 1466531) (lf 118211393167559) (lf 108807456308923179341512744) (lf 3424627))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 1417357) (lf 132505178595533) (lf 16443662517)) (node (node (lf 5570256915) (lf 105565330604086) (lf 5570256915) (lf 5570256915)) (lf 3825639445) (lf 119311441649815) (lf 3391773)) (node (node (lf 50029859676187) (lf 131955757547606) (lf 50029859676187) (lf 50029859676187)) (lf 172627285393434) (lf 6376087583) (lf 3342675)) (node (lf 56628540153895) (lf 7047159881) (lf 1630361895557480490) (lf 3359103))) (node (node (node (lf 13624254603) (lf 16107044894) (lf 13624254603) (lf 13624254603)) (lf 62125695688745) (lf 50033618214931) (lf 136904835801273)) (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501730326) (lf 53332287234073) (lf 3244331)) (node (node (lf 981870491076804746) (lf 16241279072) (lf 981870491076804746) (lf 981870491076804746)) (lf 1581229) (lf 1876069) (lf 3490145)) (node (lf 8486322024707295297670) (lf 12175256454401242972170) (lf 16175177901) (lf 13825605648)))) (node (node (node (node (lf 89070240874630) (lf 117657945423896) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 7315529805) (lf 13577380161132188991536)) (node (node (lf 25840603750407) (lf 1876003) (lf 25840603750407) (lf 25840603750407)) (lf 8855234388183685070992) (lf 6241820755) (lf 3187075)) (node (node (lf 118209782145159) (lf 133053792796736) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023605) (lf 12765570287405265141786) (lf 3440955)) (node (node (lf 106113677893785) (lf 136355548954736) (lf 106113677893785) (lf 106113677893785)) (lf 1679561) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 14027448463) (lf 134156727763122)) (node (node (lf 10035389090457605750792) (lf 13825851438) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133602945179827) (lf 16443416725) (lf 3326221)) (node (node (lf 119307280507017) (lf 1876174) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184565) (lf 14832853205) (lf 3293509)) (node (lf 1417379) (lf 127008023109831) (lf 136905372803273) (lf 3178869))) (node (node (node (lf 900812294652502150) (lf 12214255646) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189349391) (lf 132505178595473) (lf 2039929)) (node (node (lf 10403111059) (lf 119858981978166) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 972895731106496662) (lf 3440927)) (node (node (lf 50029859659795) (lf 14630559834) (lf 50029859659795) (lf 50029859659795)) (lf 12550824091) (lf 12987084341976450695256) (lf 3539287)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 15772442795) (lf 3473791))) (node (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (lf 35737416605713) (lf 102158438002440724053245970) (lf 1121530463204868280)) (node (node (lf 30238650343447) (lf 15369453626) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 136903762043081) (lf 3440943)) (node (node (lf 1286173) (lf 15704342629) (lf 1286173) (lf 1286173)) (lf 864793395117523100) (lf 958565) (lf 3309923)) (node (lf 2751782921) (lf 113813212455051) (lf 1974503) (lf 15369109520)))) (node (node (node (node (lf 1543626759) (lf 15369175064) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 14832738507) (lf 1085497268139327664)) (node (node (lf 113809185431691) (lf 15436374118) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 5973385237) (lf 3293443)) (node (node (lf 963870386017198214) (lf 14630469699) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524279021593) (lf 120410684874907) (lf 3350935)) (node (lf 105563922071704) (lf 1876173) (lf 1044962122311188646) (lf 3375473))) (node (node (node (lf 1122313) (lf 119857237147676) (lf 1122313) (lf 1122313)) (lf 3288702989) (lf 936862535504150670) (lf 66528306159701)) (node (node (lf 7674638256168252850312) (lf 11677769774) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602945163411) (lf 48934106488855) (lf 3326223)) (node (node (lf 7969714099905612644488) (lf 16242032754) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 14832853149) (lf 3342663)) (node (lf 1876137) (lf 1035945575462789254) (lf 9150666052579048063144) (lf 3252619))) (node (node (node (lf 5033271307) (lf 1687582) (lf 5033271307) (lf 5033271307)) (lf 1360113478899417102) (lf 941365585509941392) (lf 66527500640313)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 53332287348821) (lf 3178789)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 12953542829) (lf 1859683) (lf 3539291)) (node (lf 100616656707719) (lf 14027399305) (lf 62129722712109) (lf 85771570872336))) (node (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 133605361361107) (lf 2007261)) (node (node (lf 47830836371475) (lf 133053390143546) (lf 47830836371475) (lf 47830836371475)) (lf 101167352037526) (lf 136903761928345) (lf 3162419)) (node (node (lf 1279072873654468620) (lf 16241279077) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 175930450911280) (lf 2007269) (lf 3424615)) (node (lf 7046766601) (lf 129207314800843) (lf 1925327) (lf 133050571571216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10939990040) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 1053955576194228362) (lf 1080992568866095278)) (node (node (lf 918828892453707914) (lf 1687715) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751766673) (lf 1089990970954121427) (lf 8658034801)) (node (node (lf 84023517546404981246148614) (lf 119859653066816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136309) (lf 51133398278219) (lf 3424567)) (node (node (lf 17044242358287) (lf 131956831289446) (lf 17044242358287) (lf 17044242358287)) (lf 614467) (lf 1612345848116297766) (lf 3309929))) (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 90068884478223274941366282) (lf 14027432077) (lf 1666395641519816754)) (node (node (lf 113811198697607) (lf 16241680498) (lf 113811198697607) (lf 113811198697607)) (lf 63225878470707) (lf 16443416787) (lf 3482023)) (node (node (lf 10330573028832560988168) (lf 16107044931) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115288719529) (lf 1810525) (lf 3506497)) (node (lf 811043) (lf 56630687883271) (lf 66527500755017) (lf 3539313))) (node (node (node (lf 92919001325703) (lf 128653330300956) (lf 92919001325703) (lf 92919001325703)) (lf 11611234445) (lf 53331750363153) (lf 136905641320661)) (node (node (lf 3422740499) (lf 133052584837166) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 12617996332616565440534) (lf 3211543)) (node (node (lf 17044376608787) (lf 15369683030) (lf 17044376608787) (lf 17044376608787)) (lf 32439015923739) (lf 6510338135) (lf 3178833)) (node (lf 1368103) (lf 5973352521) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 5033385995) (lf 1875998) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 63228026200147) (lf 136905641238745)) (node (node (lf 46732801187861) (lf 105565599039546) (lf 46732801187861) (lf 46732801187861)) (lf 31339772796951) (lf 66526963769429) (lf 3326245)) (node (node (lf 120409073868947) (lf 15435874400) (lf 120409073868947) (lf 120409073868947)) (lf 12953493661) (lf 1053968771944571042) (lf 3375457)) (node (lf 127005875298439) (lf 1663051) (lf 15906726093) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 6241755211) (lf 62129722499121)) (node (node (lf 25839664226311) (lf 14631067738) (lf 25839664226311) (lf 25839664226311)) (lf 132504104607889) (lf 1089990970954113170) (lf 8657969217)) (node (node (lf 118207768879239) (lf 126456722931776) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136297) (lf 12765570287955625001034) (lf 3178809)) (node (node (lf 1288081172555022350) (lf 133056611369066) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 630851) (lf 128108608643271) (lf 3441003))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 114912858300615) (lf 134706483585203)) (node (node (lf 927837190347636870) (lf 102266258800686) (lf 927837190347636870) (lf 927837190347636870)) (lf 92487031301390908245950482) (lf 14564368533) (lf 3211529)) (node (node (lf 101715631349911) (lf 14631419994) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297257) (lf 53332555767837) (lf 3195205)) (node (lf 1859747) (lf 113812943986823) (lf 108807751488355205353373736) (lf 3473779))) (node (node (node (lf 110512261177481) (lf 286750) (lf 110512261177481) (lf 110512261177481)) (lf 1941677) (lf 114912858316945) (lf 16712114389)) (node (node (lf 5570453523) (lf 12214362166) (lf 5570453523) (lf 5570453523)) (lf 7852204085) (lf 118211661586583) (lf 3490077)) (node (node (lf 32437539397651) (lf 133055269191766) (lf 32437539397651) (lf 32437539397651)) (lf 172627285327898) (lf 6376054815) (lf 3359063)) (node (lf 56628540203047) (lf 5973286921) (lf 15906726091) (lf 3383707))) (node (node (node (lf 10403045515) (lf 16241279006) (lf 10403045515) (lf 10403045515)) (lf 35737416622097) (lf 63227757748243) (lf 136905574121688)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 66526963769369) (lf 3309867)) (node (node (lf 981886983818403986) (lf 16643981408) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581213) (lf 827491) (lf 3514795)) (node (lf 1384489) (lf 12175328511995280900106) (lf 15906480301) (lf 117657408552976)))) (node (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 5436448781) (lf 13577380161132188794928)) (node (node (lf 9961376916589078724614) (lf 1335397) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 8855301943827497320592) (lf 7852433491) (lf 3195139)) (node (node (lf 819738705199775878) (lf 136352327729216) (lf 819738705199775878) (lf 819738705199775878)) (lf 35737953443865) (lf 121510733439179) (lf 3473723)) (node (node (lf 106113677893777) (lf 136355683172466) (lf 106113677893777) (lf 106113677893777)) (lf 1745097) (lf 15504007367) (lf 3309933))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 13893198023) (lf 1099011914909499570)) (node (node (lf 7674566190327676371080) (lf 117659421818926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213615283) (lf 1761367) (lf 3162383)) (node (node (lf 119307817394325) (lf 15436726374) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280857) (lf 121510733455517) (lf 3342661)) (node (lf 1482915) (lf 118211393151111) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 900812294652559497) (lf 12482723870) (lf 900812294652559497) (lf 900812294652559497)) (lf 26941189316623) (lf 132505178579089) (lf 66528306077785)) (node (node (lf 12013723795) (lf 12214599734) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 118761685827734) (lf 3473695)) (node (node (lf 32437673615371) (lf 15369715802) (lf 32437673615371) (lf 32437673615371)) (lf 12550758555) (lf 12987084341976450695248) (lf 3359067)) (node (lf 88859811120682653817520134) (lf 13490512009) (lf 1062978719843958954) (lf 3506559))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 102158438020455122562727954) (lf 136904768684216)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 101167352135846) (lf 119311441666201) (lf 3457327)) (node (node (lf 51129237069837) (lf 15705350250) (lf 51129237069837) (lf 51129237069837)) (lf 1581121) (lf 1876195) (lf 3342691)) (node (lf 3825606697) (lf 129207314784459) (lf 1974479) (lf 126453501706256)))) (node (node (node (node (lf 2617368583) (lf 126454038577176) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 15906480331) (lf 1990771)) (node (node (lf 96216999387271) (lf 15704342563) (lf 96216999387271) (lf 96216999387271)) (lf 63225610018867) (lf 7852499029) (lf 3326211)) (node (node (lf 963870385950048390) (lf 786499) (lf 963870385950048390) (lf 963870385950048390)) (lf 94300641436780481642561560) (lf 120960977617098) (lf 3375425)) (node (lf 105563922071696) (lf 1876181) (lf 1908841) (lf 3408241))) (node (node (node (lf 9740205152083657170950) (lf 10469769244) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315267629) (lf 1712209) (lf 66528306159669)) (node (node (lf 7674638256168252833928) (lf 15369355310) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213598867) (lf 47834326425623) (lf 3490065)) (node (node (lf 7969822186296669536392) (lf 16644685944) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 14832803997) (lf 3162443)) (node (lf 1482925) (lf 1646665) (lf 8855486620552901755048) (lf 3375481))) (node (node (node (lf 1812062219) (lf 14362001438) (lf 1812062219) (lf 1812062219)) (lf 1360113478899384334) (lf 1080978823225868432) (lf 13872528070710125199448)) (node (node (lf 14161436819) (lf 128655075131446) (lf 14161436819) (lf 14161436819)) (lf 1482901) (lf 53332287348809) (lf 3195173)) (node (node (lf 120407060603027) (lf 133055537627226) (lf 120407060603027) (lf 120407060603027)) (lf 1581243) (lf 63229100089443) (lf 3244381)) (node (lf 127005875314855) (lf 15638143177) (lf 62129722466349) (lf 9663922192))) (node (node (node (lf 9887797121271134789642) (lf 12885426211) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106114751783085) (lf 133605361377491) (lf 1941725)) (node (node (lf 30238650327047) (lf 136351925076026) (lf 30238650327047) (lf 30238650327047)) (lf 100617260679318) (lf 1117012018962530504) (lf 3277107)) (node (node (lf 10805813403) (lf 16242221170) (lf 10805813403) (lf 10805813403)) (lf 1441222253865271344) (lf 1892455) (lf 3457383)) (node (lf 11879653543) (lf 120410416439435) (lf 1925295) (lf 136349106503696))))) (node (node (node (node (node (lf 1138823) (lf 95667712540696) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 1053962173263995018) (lf 1974385)) (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 106114751733905) (lf 981902380739747986) (lf 8658034785)) (node (node (lf 100615582834835) (lf 12885688384) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 51133398278171) (lf 3473719)) (node (node (lf 1288046537603203086) (lf 133056342933606) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 680003) (lf 1612345848116068390) (lf 3342697))) (node (node (node (lf 9597689991) (lf 10469228572) (lf 9597689991) (lf 9597689991)) (lf 90068884532266470469812234) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 783705509597364358) (lf 16643981347) (lf 783705509597364358) (lf 783705509597364358)) (lf 63225610002451) (lf 14295916693) (lf 3514795)) (node (node (lf 88520954929301) (lf 16241279043) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719513) (lf 53332555817045) (lf 3522881)) (node (lf 1368227) (lf 12027664485213765386246) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 110511187370119) (lf 131951865233436) (lf 110511187370119) (lf 110511187370119)) (lf 1450157) (lf 62128917192721) (lf 136905641320629)) (node (node (lf 5570224147) (lf 136351119769646) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 119311441748167) (lf 3277079)) (node (node (lf 17044376608779) (lf 126458199326806) (lf 17044376608779) (lf 17044376608779)) (lf 1414162721943142426) (lf 6510338079) (lf 3211601)) (node (lf 30239724216359) (lf 7047094345) (lf 1630362445917470762) (lf 3219847))) (node (node (node (lf 5033517067) (lf 15435874334) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 63227623530515) (lf 136905641238713)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 53332287332377) (lf 3211559)) (node (node (lf 120409073868939) (lf 15704342624) (lf 120409073868939) (lf 120409073868939)) (lf 1581237) (lf 1089997568963535010) (lf 3440993)) (node (lf 8486322024707362447522) (lf 58829979623499) (lf 15906726061) (lf 105562780467216)))) (node (node (node (node (lf 1335435) (lf 10201096216) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 7315497035) (lf 62129454063665)) (node (node (lf 25840603766799) (lf 786467) (lf 25840603766799) (lf 25840603766799)) (lf 7084346957107568115856) (lf 1744981) (lf 8657838145)) (node (node (lf 118209782161559) (lf 128655746220096) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 12765570287955625000986) (lf 3359035)) (node (node (lf 10551960965571011592206) (lf 136355146301546) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 696393) (lf 15638257863) (lf 3457387))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 14027448523) (lf 134156727894226)) (node (node (lf 1187857) (lf 105564793733166) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 16443482325) (lf 3227913)) (node (node (lf 119307817394327) (lf 1687648) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297241) (lf 53332555702301) (lf 3227973)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 136904835915977) (lf 3506547))) (node (node (node (lf 110512261243017) (lf 1335326) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 132505178595529) (lf 16712114357)) (node (node (lf 82814444134824463330082835) (lf 13825916982) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12416622771) (lf 118761685926086) (lf 3359007)) (node (node (lf 50031738724379) (lf 136353804124246) (lf 50031738724379) (lf 50031738724379)) (lf 1414162721943142426) (lf 53332555800657) (lf 3424599)) (node (lf 56628003266567) (lf 14027399367) (lf 130307900137643) (lf 3408255))) (node (node (node (lf 11476787339) (lf 16643981342) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 63228026183699) (lf 136905574121656)) (node (node (lf 17044108140563) (lf 12483035194) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 136903762043093) (lf 3359023)) (node (node (lf 981886983818403978) (lf 15435874405) (lf 981886983818403978) (lf 981886983818403978)) (lf 1482909) (lf 860261) (lf 3539297)) (node (lf 3288670247) (lf 120410416455883) (lf 8855504637150434525356) (lf 119856431841296)))) (node (node (node (node (lf 1006706695) (lf 10201333784) (lf 1006706695) (lf 1006706695)) (lf 58827026571307) (lf 7315628109) (lf 13577380161131920359472)) (node (node (lf 9961448974183116652550) (lf 1876131) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 8855301943827497287824) (lf 6241853525) (lf 3227907)) (node (node (lf 963853893275631750) (lf 1687619) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524816023593) (lf 121510733439131) (lf 3506491)) (node (lf 106113677861009) (lf 1876169) (lf 15504007335) (lf 3342701))) (node (node (node (lf 13356032135) (lf 13825703964) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 13893197967) (lf 133605831098546)) (node (node (lf 7674638247921714299016) (lf 119858445107246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619585683) (lf 48934106587207) (lf 3211535)) (node (node (lf 119309428007049) (lf 15705161834) (lf 119309428007049) (lf 119309428007049)) (lf 106115288604825) (lf 14832853197) (lf 3162439)) (node (lf 1417385) (lf 127008023044231) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 1138699) (lf 12885426206) (lf 1138699) (lf 1138699)) (lf 25841409253391) (lf 132505178546321) (lf 66528306077753)) (node (node (lf 14161207443) (lf 12214640694) (lf 14161207443) (lf 14161207443)) (lf 1515701) (lf 118211594469526) (lf 3490079)) (node (node (lf 50029859659787) (lf 126458467762266) (lf 50029859659787) (lf 50029859659787)) (lf 102816283967642) (lf 12987084341976450662480) (lf 3391835)) (node (lf 100617059377319) (lf 14564335817) (lf 1941613) (lf 3539327))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 120410953392339) (lf 16443613405)) (node (node (lf 47832447000599) (lf 128655343566906) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135830) (lf 136903762043033) (lf 3506479)) (node (node (lf 10478164980977407000588) (lf 16107044965) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1441222253865271344) (lf 1908965) (lf 3359079)) (node (lf 7046832169) (lf 120410282221707) (lf 1974447) (lf 128652524994576)))) (node (node (node (node (lf 4764852231) (lf 128653061865496) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 13758980237) (lf 64329148555347)) (node (node (lf 113809185431687) (lf 15704809578) (lf 113809185431687) (lf 113809185431687)) (lf 63225878454323) (lf 6241820693) (lf 3350935)) (node (node (lf 1253401) (lf 1876035) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 120960977617050) (lf 3408193)) (node (lf 319523) (lf 125358554317000) (lf 66528037642343) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 10469810204) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 62128917192781) (lf 13724904574675183108148)) (node (node (lf 1204243) (lf 126455514972206) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 12617996333166656897094) (lf 3522833)) (node (node (lf 7969822190145161576584) (lf 119861129461846) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084382990303170461848) (lf 14832738461) (lf 3195211)) (node (lf 1876141) (lf 5436416071) (lf 1925227) (lf 3424633))) (node (node (node (lf 2885804043) (lf 14630469662) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 1728595) (lf 13872528070710125199416)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2007221) (lf 66526963769431) (lf 3227941)) (node (node (lf 102814874558603) (lf 136354072559706) (lf 102814874558603) (lf 102814874558603)) (lf 1532085) (lf 106993846205060452603936802) (lf 3293533)) (node (lf 127004935774343) (lf 14564270217) (lf 13429720636300764741676) (lf 10939924496))) (node (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783081) (lf 120410953375891) (lf 16376496348)) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (lf 1515577) (lf 977398781112287384) (lf 3309875)) (node (node (lf 10537361557) (lf 16643981413) (lf 10537361557) (lf 10537361557)) (lf 12953460897) (lf 57731273482311) (lf 3539303)) (node (lf 12416524455) (lf 129206509461643) (lf 1892559) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 1679437) (lf 62129722695761)) (node (node (lf 17043571204107) (lf 14362632278) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607913) (lf 1089988771796639890) (lf 8658034753)) (node (node (lf 118207768879251) (lf 12885729344) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 51133398212635) (lf 3506487)) (node (node (lf 1288081172555055126) (lf 136354877866086) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 811075) (lf 1612345298024710182) (lf 3359083))) (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 102816082665643) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 927837190414786698) (lf 16644333688) (lf 927837190414786698) (lf 927837190414786698)) (lf 63225878437907) (lf 14832836821) (lf 3547567)) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184567) (lf 53332555817037) (lf 3547567)) (node (lf 1400995) (lf 12027736542807803314182) (lf 66528037642281) (lf 3391859))) (node (node (node (lf 92919001391241) (lf 133051376877596) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 12396716465226405969936) (lf 16443662549)) (node (node (lf 3422773267) (lf 102266795671606) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 119311441748119) (lf 3490073)) (node (node (lf 32437673631771) (lf 128657222615126) (lf 32437673631771) (lf 32437673631771)) (lf 172627285393450) (lf 6376087639) (lf 3162451)) (node (lf 56628003282983) (lf 5436416009) (lf 1630362445917274154) (lf 3416479))) (node (node (node (lf 10403029131) (lf 15704342558) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 63228026216531) (lf 136905641107641)) (node (node (lf 99516339658901) (lf 13825949754) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 66526963769417) (lf 3309863)) (node (node (lf 837755303000948874) (lf 16107044960) (lf 837755303000948874) (lf 837755303000948874)) (lf 12953428125) (lf 1089999767986790562) (lf 3473761)) (node (lf 8486285992611741450374) (lf 58829979607051) (lf 16175177933) (lf 9664225296)))) (node (node (node (node (lf 1335443) (lf 13825671192) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 6241787981) (lf 13577380161132188991568)) (node (node (lf 25840603750411) (lf 1335392) (lf 25840603750411) (lf 25840603750411)) (lf 8855301943827497320616) (lf 5973385299) (lf 3162371)) (node (node (lf 118209782145171) (lf 131954281152576) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 12765570287955624935450) (lf 3391803)) (node (node (lf 88521223381137) (lf 133057014022256) (lf 88521223381137) (lf 88521223381137)) (lf 11953940565911115726914) (lf 15638257831) (lf 3178861))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 8633913991695816810658) (lf 14027448519) (lf 134156727894194)) (node (node (lf 10035389090457605750796) (lf 11677491246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 102816619602099) (lf 14832803989) (lf 3244301)) (node (node (lf 101715094462601) (lf 1687653) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 12839352759550854397980) (lf 3260741)) (node (lf 1384611) (lf 118210990497927) (lf 136904835915945) (lf 3539315))) (node (node (node (lf 900803498022609030) (lf 11677319198) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941189349415) (lf 114912858284177) (lf 9150688575524852891828)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 1482931) (lf 118761685926038) (lf 3408159)) (node (node (lf 32437673615379) (lf 14630518874) (lf 32437673615379) (lf 32437673615379)) (lf 12550824107) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 56628540137479) (lf 14564270279) (lf 15772442827) (lf 3441023))) (node (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 136905573990584)) (node (node (lf 17044108140551) (lf 12483076154) (lf 17044108140551) (lf 17044108140551)) (lf 100617327796375) (lf 119311441764505) (lf 3408175)) (node (node (lf 981886983751221386) (lf 15436914790) (lf 981886983751221386) (lf 981886983751221386)) (lf 1417373) (lf 893029) (lf 3162467)) (node (lf 3825541159) (lf 129206509478091) (lf 1974507) (lf 9664462864)))) (node (node (node (node (lf 2617319431) (lf 10201374744) (lf 2617319431) (lf 2617319431)) (lf 58827831877675) (lf 14027432139) (lf 16175177937)) (node (node (lf 96216999387275) (lf 15435874339) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 7852466261) (lf 3260675)) (node (node (lf 963870386017198226) (lf 14362001475) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524816023577) (lf 121510733373595) (lf 3522875)) (node (lf 88521156264080) (lf 1745101) (lf 15503777959) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 13893165199) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 11677728814) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213631667) (lf 48934106587159) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 16107815024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 121510733389981) (lf 3211591)) (node (lf 1482921) (lf 1035941177416278150) (lf 136904835670185) (lf 3342709))) (node (node (node (lf 1812045835) (lf 548894) (lf 1812045835) (lf 1812045835)) (lf 1360113478899417126) (lf 1080978823360118984) (lf 66528305946681)) (node (node (lf 12013756563) (lf 15369420854) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 1777753) (lf 3522847)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (lf 12953542837) (lf 12987084341976316444752) (lf 3490139)) (node (lf 96218610196615) (lf 15638077641) (lf 62129722712141) (lf 83572547584016))) (node (node (node (lf 7453250302387237781643) (lf 12482723875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 133605092925651) (lf 2007277)) (node (node (lf 30238650327059) (lf 131953878499386) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 136903762026649) (lf 3522863)) (node (node (lf 1279072873654468628) (lf 16108003440) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 175930450911288) (lf 1941733) (lf 3408231)) (node (lf 7046897705) (lf 129206375243915) (lf 1925351) (lf 131951059927056)))) (node (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 14832771277) (lf 63228563054643)) (node (node (lf 113811198713999) (lf 16107044899) (lf 113811198713999) (lf 113811198713999)) (lf 63225475784723) (lf 14564368595) (lf 3416479)) (node (node (lf 48929945346057) (lf 15435874371) (lf 48929945346057) (lf 48929945346057)) (lf 101717107974297) (lf 120960977551514) (lf 3440961)) (node (lf 352291) (lf 1630279) (lf 62129454243913) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 15369207836) (lf 92918464454791) (lf 92918464454791)) (lf 11879686315) (lf 53331750395921) (lf 13724918087123332661300)) (node (node (lf 1812111379) (lf 128654538260526) (lf 1812111379) (lf 1812111379)) (lf 8929061901273753084066) (lf 12617996333166656897046) (lf 3490067)) (node (node (lf 7969822190145161560200) (lf 14362083414) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405299277976) (lf 995415378645057692) (lf 3244363)) (node (lf 1876149) (lf 5973286983) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 5033287691) (lf 786462) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 50033618231379) (lf 13872528070710125068344)) (node (node (lf 46731190509587) (lf 133053121708086) (lf 46731190509587) (lf 46731190509587)) (lf 1499191) (lf 53332287348761) (lf 3260709)) (node (node (lf 120407060603019) (lf 827488) (lf 120407060603019) (lf 120407060603019)) (lf 1532077) (lf 106994141370980030466244642) (lf 3342685)) (node (lf 100617059360903) (lf 15638012041) (lf 13429734148748914294828) (lf 95667175669776))) (node (node (node (lf 112709673787531) (lf 1335363) (lf 112709673787531) (lf 112709673787531)) (lf 97318524493969) (lf 133605092909203) (lf 1056863)) (node (node (lf 47832447049751) (lf 13825998912) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558581) (lf 1117012018828214424) (lf 3359031)) (node (node (lf 14832345237) (lf 16644874360) (lf 14832345237) (lf 14832345237)) (lf 106115221553312) (lf 57731273482279) (lf 3178857)) (node (lf 11342766217) (lf 129207314768011) (lf 1892527) (lf 10200793112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22da4cac47b0999 0x22b24cbc7ef04de 0x1f924ccc26f04f2 0x26664cc87df04da) (w 0x266e1c083870b01 0x26760ce81a30b05 0x9624cfc3d50739 0x1f2c3ba49a1811a)) (q (w 0x1b363e586cc9347 0x269e0c389a58e36 0x26a64b1859d12d5 0x1c6a4d5c4eb1035) (w 0x26941bc49ad8f96 0x259c275881e935f 0x55c0c349b19322 0x21b447d85411367))) (q (q (w 0x1a9c39249b592ba 0x258a4dbc37b0e4b 0x1c8a4d5c9871356 0x26e636a837b0d4a) (w 0x1c7c4ddc7bf0f79 0x26f613c837a8e3f 0x13fa4dfc15711d9 0x13cc1ce49c187aa)) (q (w 0x27163e586ec9387 0x1d924e3c6cd0f75 0x1ef63de89c98f7e 0x15142aa49cb8aaa) (w 0x273e2ce865a939b 0x27464aa815711e5 0x62c4e9c6cd0ec5 0x1aa43e4868093ab)))) (q (q (q (w 0x27663e587ba93af 0x1d8c4edc7cb0f91 0x277e2aa89dd8d02 0x1f6a386c7cb0e19) (w 0x1b824f0c869088a 0x278e0d687310ec2 0x1a8c3bd49e5871e 0x1eea4f4c58713cf)) (q (w 0x27ae34089db93b6 0x26b437649ed939e 0x27664ec86fe8ddb 0xbd24f7c3f90a35) (w 0x105c4cf49f185fa 0x27d63e5879893e7 0x113c1ce49f78f92 0x1a9c36b49f98896))) (q (q (w 0x1cb43dc879093f7 0x1aea2eec38f0bba 0x27f63d086bb8ed6 0xbe24ffc1cb04ad) (w 0x1e62500c10903be 0x9b41bd4a03938a 0x25642948844940b 0x28263e98680940f)) (q (w 0x282e34086a70fa9 0x1e7c36946d78dae 0x3ac17a46d38de6 0x161c0e182fa941b) (w 0x28462228554941f 0x24f2509c10b09a5 0x253a50ac5410a86 0x285650a893f0a8e))))) (q (q (q (q (w 0x237250bc1570311 0x217250cc98303b6 0x217a50dc5410a8a 0x286e50d894f0a92) (w 0x214c50ec21b04b1 0x196430a4a1f909e 0x1e641bd85551443 0x42511c71b0ec6)) (q (w 0x1be2512c1a90576 0x6b415586d90f86 0x1be618482e48557 0x134a513c02900a1) (w 0x79a514c3cd07aa 0x1dd2515c035075a 0x1b4c0c4477593ea 0x28b6078818a93eb))) (q (q (w 0x1c6a517c2cd0579 0x13d43394a318e1a 0x28d632086309467 0x28de1bc89a50315) (w 0x28e61b5836111c5 0x4da51dc8870021 0x1dac3b44a3d8652 0x1c0a520c723147f)) (q (w 0x1f2c3a94a438d42 0x1c3a522c7630ea7 0x29263678a478f8e 0x42445c88b0021) (w 0x223c008487d90fa 0x21e643c80109497 0x1b8c1c7869d0e65 0x1f3e3e78680949b)))) (q (q (q (w 0x147a505ca0b0e11 0x270a527c53507da 0x29041bc49c389de 0x294e35186f294a3) (w 0xba2390c72104b6 0x2c0b54a5585fa 0x1804456416b82da 0x2254008416d91fe)) (q (w 0x295e3e586fe912b 0x197a52cc9d905d1 0x295c38d4a5b8e3e 0x15dc2bc867c94af) (w 0x297e3df874c94bb 0x1f2c3a54a618da2 0x1b4652186d08e97 0x1f4243ac8750021))) (q (q (w 0x1a043798a638f3e 0x1bda532c25b0de7 0xc244a646f78d4e 0xbea533c901119e) (w 0x14d41ce4a6983c2 0x233c26e88e094d7 0x1d2c3b14a6d91a6 0x29c635286d494df)) (q (w 0x25aa539c4f50cdd 0x29d646989050612 0x1bd253bc32d05e9 0x1a9636a825b0d4a) (w 0x221e4a188870381 0x1b8a53cc729071d 0x278a34ec1ad0d3a 0x147a164c38f0592)))))) (q (q (q (q (q (w 0x190433746e387f6 0x152c2a1885e93c7 0x29ee2bc862e8a87 0x27143b14a7d8ae6) (w 0x11f42674a7f84b6 0x6940d482fa9503 0xd2452387009507 0x19043174a8585d6)) (q (w 0x2a263e38754950f 0x25aa545c6410cd5 0x244a546c6830d12 0x25aa547c9050d0a) (w 0x2a3e547868d0d0e 0x223c4b083690381 0x61635281849523 0xb6c257817f01d1))) (q (q (w 0xb6e1fd851a82ff 0x2614257c46712a9 0xde44d687c88d4b 0x16742c247c98d02) (w 0x26e64dc818a935b 0x42549c7750c29 0x2a0c008487190e2 0x220e44180109507)) (q (w 0x150c49f854510b5 0x258c2a28864952b 0x2a662ad8866952f 0x156c4b24a9b90d6) (w 0x2a6c2a28969153b 0xb4616880e8953f 0x2a86431854512c1 0x223e44785451099)))) (q (q (q (w 0x2a8e2b985790c59 0x2a9612d86d30315 0x21020f3c1a503cd 0x2a9e4798865028e) (w 0x1b5636a876b0fa5 0x26423e9c6d70315 0x2a3654689670d0a 0x2aa62ba85790cd9)) (q (w 0x2aae08282b505e9 0x23123cec6a30f39 0x116a556c8b309ba 0x1e1a557c393072e) (w 0x86c1a547878f96 0x2ace135837a9563 0x19fc135872106f5 0x280e50186108e43))) (q (q (w 0x1c4455ac7bf0f51 0x1f2c3d24ab78c46 0x148420c84028f4b 0x80c14647cb8a3a) (w 0x2ae60fe81e4851b 0x255255dc3b3006d 0x1c8255ec8d10396 0x11d41ce47218396)) (q (w 0x1f1c3804abf87c2 0x1f0c3474ac18f4e 0x6b400186d91587 0x2b1e10a821d158b) (w 0x197a564c6390cbd 0x1f1c3d34acb89d6 0x2b3610d825c8f4f 0x2b3e4c683091219))))) (q (q (q (q (w 0xde2568c3e30b85 0xa569c2590dda 0x1982347c6910d1e 0x1bba348c2e913b2) (w 0xc2441149d98f8e 0x28c41a54ad5860e 0x7960d281e495af 0x79455d83d900a5)) (q (w 0x23ec10d88c483cb 0x2b6e226839c95b3 0x97256ec2a30699 0x1a9c38b4adf8396) (w 0x1c5e1868aca8d4f 0x1592565c1cb0b0d 0x23b22b2c1ab0ae6 0x9bc30a4ae186aa))) (q (q (w 0x2b9633f8ae3888a 0x2162573c59d0cc1 0xfe4574c92d0a8a 0x18dc33e4aeb9436) (w 0x1ffc2a2881495db 0x2bc6184885495df 0x2bce469854510a1 0x146c535c53114d5)) (q (w 0x265c501825895eb 0x42501c67f116e 0x295c173488f911e 0x18842ea8aec94af) (w 0x22dc2a2884e95ef 0x217c04687ee95f3 0x2bf60b1851c95f7 0x146c57fc3a914d5)))) (q (q (q (w 0x25942a288669603 0x1e363cf878c9607 0xb7433e479f8e26 0x19f416e864e960b) (w 0x2c261518348960f 0x1c04585c7c70f11 0xd2c3cf85c4961b 0x2c3e25184868f3f)) (q (w 0xd2a588c55b0b91 0x1e2a34fc69f0e1e 0x18842e487a90f7e 0x1ea635383468e1f) (w 0x1e22589c79d15c9 0x1e262e4825913b2 0x1ca43a3c7c30e8d 0x1cee3e1873a93b3))) (q (q (w 0x26f258ac3f90a41 0x9ac3fb49bd8cfe 0x9341368b179182 0x2c5e4cc8b169633) (w 0xbd2573c67f15cd 0xc344894b1b852e 0x2c7e1d484d2963b 0x1de2590c47b0a41)) (q (w 0x151448247798f7e 0x296432e47bf90aa 0xc401a84d49647 0x2c9e253839c964b) (w 0x2ca620f8a29099e 0x2cae01780350871 0x95c2c185c10c21 0x12a41ee839c965b))))))) (q (q (q (q (q (q (w 0x2cc61228370965f 0xbf418682f91191 0x2cd61d984d49667 0xcfa59bc29705f5) (w 0x86c4714b39836a 0x2cf6250839c9677 0xa4e14a81b50525 0x243214ac29706a9)) (q (w 0x170a59fc90b0ab6 0x1dec5964b4195ee 0x1a8435187990de2 0x1bfc38187050d52) (w 0x19fc186859d05d2 0xb3419e46a18396 0x19bc10585ba8d47 0x81c33946a98cd6))) (q (q (w 0x1a8613786a08dff 0xbd4381c1fd03cd 0x35c5a1c2fb165b 0x200e4018010968b) (w 0xe3c0018ac30e51 0x2b0e16782bc8e53 0x2d1e2ff85fb0ac5 0x2d2614c82a11589)) (q (w 0x16740e58a930b05 0x6bc0084a938cfe 0x2d2e15b82fa835f 0xe7425485ed0cf9) (w 0x2d3e15b8354969b 0x18625a8c24506fd 0x12a433e4b5384c2 0x2d5e24f851a96ab)))) (q (q (q (w 0x2d6649e814d106d 0x17cc3f4826b1161 0x16dc3354b5b962e 0x158e2b9856296bb) (w 0x12e0dc804b0739 0x1e82528ca510aa1 0x11ec26747a18ed6 0x14d41f9851e96bf)) (q (w 0x284e4e18a1296c3 0x82e335820b0cdd 0x2d8e454808d0fc1 0x2d960c389d30aa1) (w 0x2c8428d81410a46 0x106428e4b6788f6 0x3cc0c34b698a42 0xadc31a4b6b8a96))) (q (q (w 0x2dbe3e386ce96db 0x197a5b8ca490311 0x15424edc68113b6 0x2a243e64b7393ba) (w 0x2926524834a96eb 0x100a5bbc14716d6 0x2de628e851b00e6 0x2dee17386d10315)) (q (w 0x2df6169862b0c9d 0x296e3438a5b06ed 0x2dfe2e483430c4d 0xae01583d300a1) (w 0x1ca23aacb6f0ea9 0x61a22fc46908be 0x272c3304469828e 0x1424e5c59d09d6))))) (q (q (q (q (w 0x9605d80b7004a 0x2dbe230829b13c9 0x15425c0c3b109a9 0x622522c50d148a) (w 0x1d0236ac6810daa 0xc1f5869b0e32 0x1da63d0876887d7 0x29323d0c2b70c5d)) (q (w 0xb9a526c1ad092e 0x1b5c0c34a0b9416 0x1d344e485509707 0x12fc530818a8e9b) (w 0x2e162948b729393 0xdfa115c22b169d 0x7ec0f34b87850a 0x2e2e36b89b29713))) (q (q (w 0x20aa3e6c7cd0d01 0x2e3e2948b8d86c2 0x2e460ec832905f1 0x1dea399c733071d) (w 0x16742c0868114c6 0x1dac3a7477b9182 0x298e35387d48e9f 0x1c225c9c681069a)) (q (w 0xcc26747098e4e 0xbf41bf4b95899a 0x2e541db84cc972f 0x2e6e4e981889733) (w 0xbcc17a803103cd 0x2e7e0ab8b92973b 0x1a025d0c0ff030d 0x16742c049f793ee)))) (q (q (q (w 0x1d9452f84be9747 0x2e9619182f28ecb 0x18ba5d3c0d505e9 0xe3a5d4c6450562) (w 0xc9c17c472d8e5a 0x2eb6320862c9757 0x19f25d7c5f91161 0x55c1a64bb18c82)) (q (w 0x2ed61cf84d09767 0x148c5dbc4d716e5 0x2eee10085ba9773 0xe3a5dec1570a1d) (w 0xfcc28d47318e62 0x177611d85dc977f 0x13ac26781071009 0x2e344554bc189ae))) (q (q (w 0xe3a5c6c1570292 0xde445649d993b2 0x1d5e3b587569787 0x1a025e2c1650a41) (w 0x3fc1734a6394c6 0x2f264f688c0978f 0x22f23bdc77b1179 0x298c1a44bc99792)) (q (w 0x27764ee855294c7 0x2dd63408b750a19 0xdea5e5c3b10999 0xc9c3374bcd860e) (w 0x289e0ff8a26979f 0x158a067c0cf05a1 0x6a416142d18356 0x7a60d281e88587)))))) (q (q (q (q (q (w 0x159a2b1c5790c9d 0x6a416045678356 0x8b60d3822c8583 0x8c2117c1a7045d) (w 0x6a415f4231834e 0xaf60d482bc857f 0x16e22f6c5770bd9 0x15d42dd45b98aea)) (q (w 0x193e0d48a2e8b77 0x2ae2517c373162d 0x15e45974ab9834a 0x2cbe0d58b46962f) (w 0x88a5a3c57916f9 0x6945154223833e 0x273e34189ce9457 0x18f22d4c56d0b51))) (q (q (w 0x1a344e6463d8ae2 0xfa61c183e8939b 0x16aa112c19f0449 0x15c431f45ab8ada) (w 0xab60d082ac8c7f 0x177a154c1a10551 0xe1423945df8ade 0x11be1c2846e88e7)) (q (w 0x882238c38508e1 0x6740e94221833e 0x7460ce81d083a7 0xe921d3c381074d) (w 0x68c2ae43a58702 0x157e0d1855e8abb 0x1c5a516c5451459 0x15244d947178d0a)))) (q (q (q (w 0x2d6e1b98b5a9367 0x28425bec1091721 0x6a45614a118d12 0x2e462a28a169587) (w 0x2cca155c1a10555 0xe0c1f54b33862e 0x2b1e0cf8ac687d7 0x117a528c68d14a1)) (q (w 0x1504522445f870a 0x272e34289ca948b 0x2dba511c6871445 0x1a640014b6f870a) (w 0x1a6e34d80028d33 0xa349c6930005 0x1a5c00146958d2a 0x33635f80cc8007))) (q (q (w 0x6b234bc6d90359 0x1b740d646bf8db6 0x1b6e36f81ac8db3 0xe3a0d6c6e10359) (w 0x1cbc1c746dd8e56 0x1b7e3ea8680871f 0x1b22340c7d10d01 0x1dac36346c98f8e)) (q (w 0x1b2e3b586ca8d8f 0x1af2066c76b0199 0x1f0c3b746bd8e4e 0x1c9e3e187348dc3) (w 0x1b02359c7c30d65 0x1f1439e46c18f86 0x1a4e3e286928e57 0x1b7235fc7c50d7d))))) (q (q (q (q (w 0x1ee435646dd8f8a 0x1a563dc86948d5b 0x1cb236cc7b90db1 0x1e5c001472d8f72) (w 0x1b6e3cb86da8007 0x1d721c7c797071d 0x1d8434c472f8ec2 0x1cc63b087308d33)) (q (w 0x1ae2358c7190d61 0x1c6434d46b98e32 0x6960d280108d37 0x420d9c1b30021) (w 0x69c00841ab8356 0x6a60d48010834f 0x420d8c1b10021 0x224c008471990fe))) (q (q (w 0x1cf642680108e6b 0x423aec8990021 0x228400847619146 0x1dbe41480108ed7) (w 0x423cbc8a70021 0x1f7400847b9913a 0x2600481c08023 0x702006c00d0381)) (q (w 0xe1c2ae400f801e 0x15761c3855e8383 0x15720e0c56b0381 0x15cc2b3455d8ad6) (w 0x159e2b98b2e8abf 0x2e823e1c4a3168d 0x6845b747c58a96 0x1f46176864e8f8f)))) (q (q (q (w 0x1f5600680090351 0x1f7600380d51685 0xd54414c2410461 0x21fe00580d9109b) (w 0xde2449c9d70e35 0x1a6437e48998e4a 0x227638482e68dfb 0x228631784a30c69)) (q (w 0x17b2451c189109d 0x35424248a78496 0x2d1e06d8484965f 0xd2a5b7c89306f5) (w 0x1c7c3304b7196e2 0x1a6c3a4471f86f6 0x3c00488709743 0x11743184bd1801a))) (q (q (w 0x1ac0524bd3852e 0x43c0888870814b 0x50422e851c97ab 0x20a45a74bd7897e) (w 0x2f6636b8b6a9053 0xdda5edc47f09a9 0x224c1bb4bdd8e4a 0x2f860c3884e97bf)) (q (w 0x1882506c2971419 0x1cc43c14be38c6e 0x2e5406888708f07 0x1cc4384be5899e) (w 0x2e5428d851d01a2 0x9141484be7899e 0x1ce41d3429186fe 0x229c33e4be98d36)))))))) (q (q (q (q (q (q (q (w 0x147a5f6c64b17d7 0x192c33e4bef8282 0x2fce0a087c497e3 0x1f725fac45d099d) (w 0xb742b147dd81b6 0x2e344274bf78cfa 0x2f4645d8bd0971b 0x16a2238c9d908e1)) (q (w 0x14f41ce45a983ee 0x1a743ca453b8a76 0x2d562538b5493b3 0x135c5fccb73116d) (w 0x2d565aa8bf697f7 0x13325fecb7f0a21 0x3542444bff88ba 0x22b2600c4d3099a))) (q (q (w 0xb2c31e4c0386f6 0x11dc316463d8cc2 0x18f432d4c058c8e 0x301e21d8b528c7b) (w 0xac4324c6490c5d 0x196c2d4865e9813 0x1cb43ad852e8b53 0x1884065846e8eb7)) (q (w 0x10740594c0b8c46 0x2f860758be0981b 0x183c30a84150bb9 0x134a607c59d0bbb) (w 0x170a608c581073e 0x2f9a205c4150816 0x29042a84be788f6 0x8b2609c3771483)))) (q (q (q (w 0x32c5d04c158482 0x73c31086231816 0x16042c380550ca6 0x4341cf88711152) (w 0x2f0426784cd172a 0x137426b886f115e 0x32e275880509c6 0x2e860b283ff0a3d)) (q (w 0x15425e0c0cf0275 0x175433e47658eca 0xed61da84d2982f 0x30661aa82cf0581) (w 0x21c260dc07306a9 0x121a60ec10b020e 0x21fa60fc51f01b2 0x3ac5fa487f81b6))) (q (q (w 0x308e22e86249843 0x147a612c3e30a3d 0xadc17944038806 0x30a61af8bd0984f) (w 0xe72615c2fd06ed 0xdfa29bc5370a66 0x1ba4111428b8516 0x179c33e42238db2)) (q (w 0x11741f18b408dd3 0xb0a5a0c51d0a3e 0x30b617d82f9059a 0x30be45683391009) (w 0x30c627884ed0739 0xed2116c0710459 0x13dc1ce43b58222 0xce41bf4c3389f2))))) (q (q (q (q (w 0x129c20f899e986b 0x307e60f851a933f 0x19cc326833b17a1 0x20142ee859b0cd6) (w 0x155424a84df09b6 0x177645788b90aa6 0x62a61bc3390ce5 0xbe261cc0b1023e)) (q (w 0x43433984d30b22 0x1934190866c8b23 0x178c1a985d29877 0x159261ec3f316c2) (w 0x2ad43104c3f8bee 0xad417d4c418f9e 0x31163b185529887 0x16bc623c32b0ce5))) (q (q (w 0x312e023813c9893 0x31361b6836f17a1 0x2ff410f846d0d35 0x14945c787331156) (w 0x21bc45788b90a4e 0xdbc4154bfd8b92 0x120431a4c4f8a52 0x314e5358bb098a3)) (q (w 0x146a62ac0f1030d 0x2ec262bc4250836 0x11ec6188c570a6a 0x316e20f839c98b3) (w 0xcb440284df0aa9 0x1914159863098bb 0x2ec41b0853e98bf 0x30a616a8c2898c3)))) (q (q (q (w 0x29ac1ce85e71761 0x2d1c3174c6388f2 0xadc5ce4b478c5a 0x319e0ab884e98cb) (w 0x27ba634c2070b75 0x2144514c6b893e 0x31b61f68c1e9147 0x31be1cf855b0b01)) (q (w 0x31c61c9864b0d51 0xc9c34d81cf1151 0xdec2e188ad07ce 0x1ccc2a9860d0c0e) (w 0x188417e846308da 0x167c20386370ce6 0x161c1ce86a90b36 0x30041cf83a90b02))) (q (q (w 0x22f4460855b18e2 0x17e42fe85f3117e 0x1d8c3bc8ab51616 0x275c3e787cd0e36) (w 0x21bc45788b91176 0x118e46185011162 0x118a639c4a30739 0x21c2231c8b717f6)) (q (w 0x1602438c09d0132 0x19ac347859b0746 0x18843138637018e 0xb1c31f4c758ab6) (w 0x29e263bc6210c4e 0x22fc45e83e518ea 0x143403185f90bfa 0x1d5c3bc8ab50a16)))))) (q (q (q (q (q (w 0x28243e784db09b2 0x21bc45788b916e6 0xf9646184671162 0x300e17e83391805) (w 0x2fec23183e51165 0x2fb41ce43e5916e 0x2fb61cb8c6c88c7 0x2dca63ac5fd1161)) (q (w 0x1cdc31086dd092e 0x8c26683a508ba 0x22e42c08583073e 0x2ad43bc88b3115e) (w 0x2c042664c798f9e 0x18dc1f1862108ba 0x166c303866b0b86 0x230421e844118f2))) (q (q (w 0x2ad458585530be6 0x275c3e787cd0ec6 0x22cc2fc88bf0ab6 0x230c45a88b11176) (w 0x29ac5f8839c9603 0xce43058bc297e3 0x2f0e38d866f188a 0x213c5b984b90fa5)) (q (w 0xe7c4588439010a 0x201426f8b728973 0x1f1a5e1c9d71786 0xa5c17988a90392) (w 0x18dc33286210c46 0x170c2eb85d91786 0xe840e184b907c6 0x22e42cd85810b06)))) (q (q (q (w 0x1f3c55a87790ab6 0x2f0e46187cd1616 0x183426f837b185d 0x1d8c38d855316e6) (w 0x12e42c082fd13ae 0x2dca25cc7cf0ef2 0x31744544c2f896a 0x16042d086070f8e)) (q (w 0x175c2ec83bb185e 0xf8c1f685c3073a 0x18dc31086230972 0x31c45e1866b0ce6) (w 0x22e445d85f31182 0x1de44eb87630ab6 0x1f3458587cf156a 0x22f458085f9117e))) (q (q (w 0x12e646188b1116a 0x1d8c25c843b0aa5 0x22dc1f28c7513ae 0x14dc28f43e597f6) (w 0x12f401083a68973 0xea460043a7897e 0x129c63547c78726 0x2f0e215851a9603)) (q (w 0x2f823dec7bd0aa1 0x1dec1cf84d3171a 0x22f45048a710ab6 0x2fee26b88b51186) (w 0x2fea5f0cbe1099d 0x23144588b730be6 0x1cdc21e86dc97f7 0x154c2f983a51182))))) (q (q (q (q (w 0x194c2c085830046 0x138c065845d0c42 0x2fec2808b7309ce 0x156c45888af1172) (w 0x2ad43bc89d70ec6 0x230c46288bd0f9e 0x8d42e240cb8966 0x7bc0d685d90c22)) (q (w 0x18ec33085830e62 0x1674220843d0c72 0x22bc45c88c11792 0x1eec3cc855b10de) (w 0x2c2c3e7877913ae 0x17cc329c8bd0f9a 0x22c40658aad0a9e 0x22fc46289d70ec6))) (q (q (w 0x1b7439b40cb9186 0x2ebc63a80ca8a9f 0x14fa065c3e5116e 0x9dc34e43e58726) (w 0x7242c14bfb84e6 0x3fc0c541c98b4a 0x317616282aa985f 0xfb428988a71761)) (q (w 0xfec5b3884e98d7 0x2d9e07588b117aa 0x143a5eac0d70a39 0x133a63cca090eae) (w 0x18b263dc47f021e 0x142c45a4c7d8c86 0x21c421c83e318d6 0x31143ab84450fbe)))) (q (q (q (w 0x230445889d71412 0x18b431780db08ba 0x1aa416883d107ae 0x19043358baf18ea) (w 0x32c45b88bb118a 0xe923efcbf909ae 0x252438c5830046 0x1542c2818b039e)) (q (w 0x30741cf884f1152 0x133c26680eb021a 0x11745c6850c983b 0x10f439986b9183a) (w 0x22bc45c89dd088a 0x139c27188bd0b3a 0x28243ab8a711182 0x13ac40287cf0ef2))) (q (q (w 0x31d426b8651155a 0x265457f8be68d73 0x1ae445a4b8d9176 0x1f7c3288aad171a) (w 0x22dc4588bf909ae 0x112456d40cb8196 0x1ae64db876c8893 0x13ee1c8839709f5)) (q (w 0x32a3efc0ff1365 0x2cf2065c8b10be6 0x27ac33049b78832 0xaa637d82a893d7) (w 0x122237dc7310f69 0x3445c04adb893e 0x8c2c04b3d81b2 0x170c5fe86070b06))))))) (q (q (q (q (q (q (w 0x156c3298c770a06 0x2c2c5048757117a 0x1f3c3bc87cd0f4e 0x230422087310f6a) (w 0x149c29288af1172 0x22fa5c0c0cb116e 0x1d8c2aa8b81175e 0x31d42f988b713ae)) (q (w 0x2e0645888b51186 0x2e362a684e7181d 0x188422e850517c1 0x23142cd866b0c6e) (w 0x135c065877b0b02 0x1e9c5048a710ab6 0x22f43e787790f9a 0x16745ff8c7697c3))) (q (q (w 0x1ed41d280230b06 0xefc53c87310e4e 0x22e44608be1073e 0x32c2928527115e) (w 0x156c26b88b3116e 0x1f3c3bc87cd0f4e 0x22fc2fe85f3117a 0x230c4588b81175e)) (q (w 0x319c28843bf916a 0xe9a5f0ca090eae 0x2fda5fcca790e4e 0x19ca5fec3970bce) (w 0x31345ffc5af0676 0x22dc06585291056 0x1d8c3cc85dc983b 0x313c2f988c113ae)))) (q (q (q (w 0x32c45b88b10b7a 0x1f343d38c768bbb 0x22f42ee88bf0ab6 0x1cc440287b5183a) (w 0x137455684db09be 0x119c5c084d70a9a 0x149c29283bf0966 0x22dc45788b9116a)) (q (w 0x228a1dfc8c30196 0x87c45545dd8282 0x22b4235835b0d36 0x18dc01183791816) (w 0x181c33e85810b06 0x17242e185d50c16 0x1ccc53c83e30e8e 0x22e422e84910a36))) (q (q (w 0x1404291886f115e 0x31da235c55b0816 0x188424d88a38df6 0x102c329844108d6) (w 0x2c2c3d387790aaa 0x1f343e7871b0ec6 0x22fc460855b13ae 0x22bc45c85f90be6)) (q (w 0x22c41df80cb116e 0x11ae4618c75117a 0x1602329c2db17c9 0x1aa4462487190e2) (w 0x18dc1cf83a90ef6 0x117428c86210872 0x1dee45888bb0ca6 0x166c3048c030ce5))))) (q (q (q (q (w 0x31dc2e184b50b02 0x201460f87b507c6 0x136c26f8c710e62 0x22ec4598aad09ba) (w 0x230426b88af1172 0x2e0645e88c30ab6 0x18dc33e8421114d 0x194c3bd845d0c42)) (q (w 0x102c5a085dd1702 0x29c458587a70ef2 0x28243e687cf0e36 0x17cc45f855b13ae) (w 0x11ac26b84950bf2 0x230c1df8c75117a 0x32c29188b71162 0x19045e488c4877f))) (q (q (w 0x268c438446b8c6e 0x13745c6855d0f32 0x1a722eec59d09ce 0x22b432e86538622) (w 0x31341b5863703d6 0x183c2ea85d90cfa 0x1f3c4eb89bb0f32 0x21bc460859d0bba)) (q (w 0x20ac1df861b0a46 0x22f4399854d0a52 0x139c53c87270dc2 0x149c29288b9115e) (w 0xd222eec0cb116e 0x1f345f08a470a0e 0x18bc455845d052e 0x32c1df8b8f0c5a)))) (q (q (q (w 0x2312283c2d1116e 0xefc320846b0bba 0x17e42fe85f30a0e 0xdea283c8b51162) (w 0x1c6c2aa86610c1a 0x1f3c4eb8a3f1376 0x271c38b45dd9412 0x2d9c42788a9030e)) (q (w 0x18dc1d484d501d6 0xb44602862d09fe 0x5044e188050bfa 0x14744f788c507da) (w 0x11ec26b8c590a36 0x148c45b88bb17ce 0x22c428383bf0196 0x28443b486148ef7))) (q (q (w 0x92c1b84769888a 0x313419983391852 0x2ec4105866f100a 0x135c55684df0c82) (w 0x298c45548059166 0x17b4527814106a2 0x19f4317824b052e 0xb442f9846b1162)) (q (w 0x1dec63a8805175e 0x22dc45883bf0a0e 0x12fa065c0cb0a46 0x119c25e43bf88ce) (w 0x3cc23389c888d7 0x11ec1d484cc8a0f 0x201614b82f28ef7 0x19b2415c64d0cdd)))))) (q (q (q (q (q (w 0x267c335484f8952 0x1a9c1a5486f8cfa 0x1a242f988c090e3 0x32e45b88b10196) (w 0x1432453c6790cd5 0x29d432e48ab829a 0xc406a81a4915b 0x22de1d984d2916b)) (q (w 0x22e629483611059 0x8e420984990591 0x5de0bc817703e6 0xaaa0bcc31711c1) (w 0xc5c6094239818e 0x54c34d42ab89d6 0x99c34b42c9829e 0x55434c441384c6))) (q (q (w 0x10442ef449982a2 0x22f62948a509177 0x6b245fc30f06ed 0xd52460c26304ce) (w 0x3443a49c7859e 0x272600488d7001e 0x2ab6254849f0c59 0x127c2424b67873a)) (q (w 0x147c06c851a9703 0x2cbe24f8b2e971b 0x272237dc6fb0c79 0xcd41bf49c991ae) (w 0x1a345044b8f850a 0x2dc102802a975f 0x167438f4bc98166 0xf7c012471f84da)))) (q (q (q (w 0x21d2106c0bb041a 0x31421efc09d0132 0x18ba5f0c875144a 0x15425f2c2b30c8a) (w 0x15240c44be78ec6 0x1ac4474c038292 0x30762f988689827 0x170c3c589bb15ce)) (q (w 0x186c2ad8b550baa 0x2c0c28b83e309ae 0x30c4436830d15d6 0x2ba41f689c315de) (w 0x15145508a951436 0x1f04075889c9853 0x18dc4478717166a 0x18d4316829701ae))) (q (q (w 0x15ec1688c2910d6 0xc3428c83fb15d6 0x270c5778c3110da 0x2a5450d8ae907da) (w 0x219238bc5451542 0x2ba438b87c18bfa 0x2cdc57947178a8a 0x86c56e834d113b)) (q (w 0x17e4581860115f2 0x8240294add95d2 0xde43df4053826a 0x794102837f026b) (w 0x2a4c43684f5032e 0x58402982f915e6 0x19fc55d8add10a6 0x2a7c43583b309a6))))) (q (q (q (q (w 0x286c59a847b0bf2 0x10ec2fe8a97152a 0x1f6c13781410862 0x17cc434860115f2) (w 0x14e353872515d2 0x4d633f835b0269 0x70c12b821b10a6 0x2c0c39286f700a6)) (q (w 0x2be43ed826f0bf2 0x2ba42f988690c02 0x1ebc576862080a7 0x108428f805303cb) (w 0x134c550899f0896 0x2a7c435845d0766 0x286c59a847b0bf2 0x2ba42fe8a97152a))) (q (q (w 0x1af405740538722 0x1114214807903ca 0x10c617d8af280f3 0x96c31381cb1139) (w 0x1e8c3cc86f70f4a 0x17545358078913b 0x1114137889d0c26 0x2cac042809d0fb6)) (q (w 0x19fc1c880530872 0x11741d9885f1542 0x2be42f9886910d6 0x11ec2fc8a9f0c02) (w 0x2a5c54a8a1b166a 0x2b92029cae90bfa 0x2743ed826f113a 0x167421c8b2b010a)))) (q (q (q (w 0x30c44e1886d1382 0x2a5c57c8a9f00a6 0x17f430085f910d2 0x134c42f8aa10be6) (w 0x21ac23a845d0766 0x286c5748b3508f6 0x21c40f24053952a 0x13545948bc280f3)) (q (w 0xe7423a8af483cb 0x2b765508a951436 0x1c5c447811115e5 0x13344cf851d01a2) (w 0x79456e83fb0856 0xe7423a885f15d2 0x113c50d8a951542 0x223a0f2cae90896))) (q (q (w 0xb421c4add81a2 0x2bd2576c3b3166a 0x1482594ca1b1542 0x135421c809915ba) (w 0x2a545768b290752 0x2ca60f28a1b15d2 0x1e7e2ea821b0f3d 0x14540b2842910a6)) (q (w 0x1fc5278bc38282 0xe7457c8b03153e 0x10e41d486010bf2 0x17f454b8aa10132) (w 0x11ec23a81e515d2 0x30a654a8a1b1652 0x31161d9809d0871 0x2a5450d847d1651))))))))) (q (q (q (q (q (q (q (q (w 0x2ca4614888e9653 0x7945748a95188a 0x30a6535851c9653 0x2b9a626c5f315d1) (w 0x2a5c57c81cb14b2 0xc3457485fd0c02 0x135c626886914b3 0x30c443684d501d6)) (q (w 0x2ca41f68a95099a 0x313e5508a1b15d2 0x2a540878111111d 0x319c6278af298cf) (w 0x133426a84f315de 0xea450d8b2907f6 0x2d02279ca9515d2 0x21b2627cb0b0f4e))) (q (q (w 0x166c2ce83e11862 0x31d66338af298d7 0x160c0e181cb1576 0x2a7c627877718d6) (w 0x17f43008a9715f2 0x223c435809d0082 0x11f428c847b0a26 0x2a5455083a909e6)) (q (w 0x286c1fd83ed03ca 0x2ca45758b0315d2 0x31d2020cc4d10d2 0x2a5426684d50e2e) (w 0x7965748a1b07f6 0x268c3dd89f115cd 0x301454f859d0b02 0x133c26b857b05a2)))) (q (q (q (w 0x13ce50d8a9508ea 0x2bcc27983b110c9 0x133c276871710da 0xecc44780d101ae) (w 0x11d428e81e5073e 0x2a84020839d14d6 0xfb4575885f152a 0x2ba450d8b2907f6)) (q (w 0x160a020cc4d10d2 0x292276c78b0ef2 0x14844cf843915da 0x29626686010a36) (w 0x2ba23c5c6370ce1 0x7e45264abb8bf2 0x2b942eb85d9058e 0x188431380b10aae))) (q (q (w 0x1aec51f87990b8a 0x1bd44e28b0b0f4e 0x212c33f8a1f0dde 0x9bc222886110ae) (w 0x33250fc8530436 0x1cb406f814b054e 0x1eb41f4873f0d2a 0x21bc31b86210e1e)) (q (w 0x184c2ce85d710da 0x215c425867f15ca 0x86c137844510c2 0xb1c36c873e81bf) (w 0x71c2eb85d907d2 0x17142e486210c4e 0x1bdc3c387a504ae 0x28a20a5c7a30f32))))) (q (q (q (q (w 0x52c1eb80df01d6 0x287c042808b0872 0x218442588530436 0x229a045c3bb04de) (w 0x167443680df9862 0xa5431347878b36 0x1e640a587a50422 0x2184425878715ca)) (q (w 0x184a3c3c26f10d6 0x86c0a5c5d50296 0x20943c388530116 0x145453585350a72) (w 0x212c280867f0a46 0x11ec435845d10c2 0x1e2045c26f088a 0x594429821b0296))) (q (q (w 0x154045851f0282 0x218442585010cfe 0x111423d886b08ba 0x2b04174408b84de) (w 0x19cc31b82fd0c42 0x1dd42c1414b8cd6 0x21b40a5859b15ca 0x2bbc57981cb0d42)) (q (w 0x42c08880eb098e 0x2be4045888f00a6 0x2a842f9860110d2 0x1043ed885f15d2) (w 0x21ac23e845d1606 0x2a5450d847b153e 0x108403c40539576 0x19c0a0845d1786)))) (q (q (q (w 0x147c0b288530436 0x11ec54f886b1606 0x11f41d9888f1576 0x14c1d4839d14d6) (w 0x286c54a847515d2 0x180457c40539542 0x14e574805300f3 0x214a045c60115d1)) (q (w 0xde410d87bf06b6 0x175433e86370e1e 0x19fc222826f0c26 0x313c38e879b183a) (w 0x1464289808b15f2 0x21ac54f805307c6 0x2ba454a845d08f6 0x286c02087db10be))) (q (q (w 0x133a029cabb1606 0x79438b83b315ba 0x2a5416d851b0a3a 0x21b2045ca1b15d2) (w 0x118c1ce80d709e6 0xecc1d48c67111e 0xfb40f28af3073e 0xb6c28d851d0116)) (q (w 0x217c5748a951542 0x21a40298abb1436 0x31ac58987668117 0x135c4cf83dd0aae) (w 0x29ac29a83a9099a 0x21a4222808b0a46 0x2a54550867f189a 0x1f6c42f8a1b15d2)))))) (q (q (q (q (q (w 0x2ba403c80530082 0x134a020cae90f82 0x2bd2029c4cd116a 0x2a8426a83a90866) (w 0x1e65748a1b152a 0x22e4b58a5915dd 0x2bcc26b8c311386 0xfec2198c67099a)) (q (w 0x2a545508b690a42 0x2ba42f989671436 0x1e407580410a8a 0x10ce04c888e83cb) (w 0x267c052843915da 0x2ba454a8aa10992 0x286c28b807901a2 0x2bfc26640a583ca))) (q (q (w 0x286c54a8aa1014a 0x30c404540a595d2 0x2bcc5ca810b09ae 0x146c633888f07da) (w 0x79406880a505b6 0x17cc4b3807901d6 0x286c5748a951542 0x2d5203cc0410a8a)) (q (w 0x2274308408b8baa 0x2cac6228085132e 0x92c2f684210872 0x19fc4d4808b17ee) (w 0x15144b4847508ba 0x181426384c50082 0x2a7c3008af90a32 0x286c03c847b0bf2)))) (q (q (q (w 0x2ba42fe8a97152a 0x2bcc39087be814b 0xb54004832b066e 0x18442cd866d05fa) (w 0x2143f78997113a 0x17ac21c8b2b188a 0x19fc33e85d50842 0x131c262896908ba)) (q (w 0x2a7c3008af90a32 0x286c03c847b0bf2 0x30c457485fd152e 0x29402085451542) (w 0xa7c06641e5952a 0x1b6434a80e101da 0x58439f883b0e5a 0x87410a88ed07d2))) (q (q (w 0x14042e185c50436 0x1174446895f1236 0x504020854512d2 0x2a7c581860115f2) (w 0x286c03c847b0bf2 0x2ba42fe8a97152a 0x3363d5878d0f5a 0x182409a8ab111d9)) (q (w 0x15142d0859f019a 0x17f454b81410082 0x17e4581860115f2 0x1ebc353872515d2) (w 0x72c17c8af2819b 0x279c06685830386 0x18dc33386210f56 0x131c4b4845d03ca))))) (q (q (q (q (w 0x17e454f860115f2 0x2a5c50d807908f6 0x101c0098ae90bfa 0x1042a28aa11862) (w 0x2a5405284f515de 0x70c0e58430814b 0x180457c85fd152e 0x1a7c37740cd95d2)) (q (w 0x265c04680e184b2 0x86c1ce844b0fde 0x59421c88ed07aa 0x2c0c052888f00d6) (w 0x2a8430085f915f2 0x11f4020854515d2 0x50454a84c508ea 0x29650d80790a32))) (q (q (w 0x4d650d8aeb0a3d 0x147a0b0c5fd15d1 0x29450d8ae9086a 0x170c0e184ec83cb) (w 0xf744d4808b006e 0xfec1ce8c31111e 0x79428f83e307da 0x2c0c0b08a97153e)) (q (w 0x2ba455080a5026a 0x11ec23e80410a8a 0x131c2628a1b08ea 0x259a045c079152a) (w 0x1042a2808b189a 0x29610d80e08117 0x72c549814b12d5 0x23b40b28c6715e6)))) (q (q (q (w 0x1fbc4cb808d014a 0x117421d83d7089e 0x286c03c847b12d2 0x50457c80410a8a) (w 0x2ba41d484d301d6 0xb460940e1952a 0x134c07081358872 0x1e423e8ae90752)) (q (w 0x4d2070ca951436 0x1e423e8ae90996 0x23b209aca951436 0x19c0b284290f3e) (w 0x4d426983b3111e 0xe740a08af908fa 0x2c0c23d8a9f01c2 0x259c2fe8a970bf2))) (q (q (w 0x2ba4300851f0be6 0x2a5403c84750116 0x1042a28aa11436 0x2bcc0e58184826b) (w 0x294476816518ce 0x1fbc4cb80eb011a 0x4d4217844b09a6 0x50454f80e1073a)) (q (w 0x259c54b8af91606 0x17f430085f90a3e 0x15145748aa10be6 0x1e423a847b0082) (w 0x2960458a1b152a 0x386052842d15d1 0x72c2c18c4f0eed 0x166c54b8af9153e))))))) (q (q (q (q (q (q (w 0x3841f085fd0c02 0x134c633802715e6 0x2c0c1ce888f0752 0x2bac1f683fb0a32) (w 0x2ba4550808b014a 0x11ec4b4847508fa 0x151454a8a1b00f2 0x3064476408b8082)) (q (w 0x2ba43008af90436 0x11ec23e80410a8a 0x1e40458515152a 0x19aa052c2111436) (w 0x18dc2cd89a91862 0x1e9c3bc86210b06 0x21456f86ef0de2 0x293c53583a90872))) (q (q (w 0x11ec4b4845d1542 0x15142f989670a2a 0x180457c81cb0082 0x144c57485fd152e) (w 0x2a5450d80790116 0x2592070c2df014a 0x151457480e10bf2 0x37c4d440e18082)) (q (w 0x1e428a8a4f0b36 0x2ba40458aa11436 0x1042a28967152a 0x86c14b8ae081bf) (w 0x97409ac6270422 0x1df43bb86f70f4e 0x14544b4845d0b06 0x2aec54f8b030116)))) (q (q (q (w 0x1e423d80410a8a 0x58654b8a951436 0xd544cb8a1d11d9 0x334633806d0132) (w 0x1bdc3d38627052e 0x25a422e877d0eee 0x2a7c581808b0a2a 0x286c03c847b1576)) (q (w 0x259c0428a97152a 0x2be402085450be6 0x1eba066cae90c02 0xd6c31387bf1132) (w 0x23b434e8693053e 0x86c10a821d049e 0x22344af891b0cfe 0x2a7c581896908ba))) (q (q (w 0x2a5403c847b1576 0x71c02085451436 0x10ca0c2ca97039a 0x1e423e8ae9013a) (w 0x5d20f2ca951436 0x1b24031805901c6 0x1bbc1f486dd0d3a 0x9643c4840d0bb2)) (q (w 0x6140f289971406 0xe9439b87390e56 0x71c0e680cd0b02 0x259c57c80df02c2) (w 0x10e42f98601010a 0x14e41dd83a91076 0x14042a18aa114d6 0x148c446895f1236))))) (q (q (q (q (w 0x2a7c0708af31606 0x11ec02085451576 0x144c57485fd152e 0x2a5450d80790116) (w 0x241419380a480b3 0x1c9437b89bd04b2 0xbf431b86210f5e 0x18544d486730cd6)) (q (w 0x10ec4b4845d0cfe 0x259c4cb83d7133e 0x1fbc57c808d089a 0x17e454f8b03089e) (w 0xe742fe8a9708f6 0x11d40458059083e 0x15145508a1b00f2 0x2965748a950082))) (q (q (w 0x1bdc3d2813504b1 0x2a7c05287a30f32 0x17f42fc8a971606 0x117457c8997011a) (w 0x259c28a847b12d2 0xe7422787ef089a 0x1e423a808b083e 0x1645508a1b152a)) (q (w 0x1804020854515d2 0x105c22c404195d2 0x133c1e78c2880b3 0x2b5c1bc407989aa) (w 0x29617783548117 0x316a066c0d30351 0x37e290851f0942 0x18d431682d30579)))) (q (q (q (w 0x133c1e783b681c3 0x4d623e80e389aa 0x18d20b0c47b0c69 0x5d623d862d05a6) (w 0x11ec0ba82bd0c69 0x6161148c1882eb 0x134a0f2c21b12c9 0x10861d98b35093e)) (q (w 0x20ea0f2c1e511d9 0xeb41ce44318a72 0x7f416182f4875b 0x10ce61681e7036e) (w 0x2b1221ac9cf12d5 0x1f8a226c1cd038e 0x84414a44c584de 0x25fa14ac25705d6))) (q (q (w 0x153c1d244ed9552 0x1e9c31244f38702 0x150e37b82568a2f 0x2f322a7c2a305c9) (w 0x1bb412b455784da 0xe1c2b58ac48bd7 0xf6c1e884d28cff 0x1a8629c851e8d3f)) (q (w 0x2f1424384a10a3d 0xd1c0e188048d93 0x1b6637b86a704ae 0x258a376c4a1090d) (w 0x70c59b46ef8396 0x1c3e2ad89568de3 0x74a38bc3d10771 0xee2372c6930dca)))))) (q (q (q (q (q (w 0x156c4ad471d879e 0x1cae2ad86228e43 0xaf239bc6410f41 0x106416785d3069e) (w 0x174a3b3c5e30cfa 0x1dd633e8513069e 0x172c33d83510a3d 0x2d1c336864f0eea)) (q (w 0x1d9c1ce8c3107b6 0x1904317862d01b6 0x1dd46304777955a 0x1ddc0df8577057a) (w 0x18b406d8767155a 0x1f523b3c6410c5e 0x193c166857506be 0x1d9c337820b0cd6))) (q (q (w 0x1904317862d01b6 0x216404687e88ecf 0x1bbe37788d28eeb 0x20d23bbc0ff097d) (w 0x1e1e4738859028e 0x23dc43481471089 0x1e6e0a3883a8f13 0x1baa3cfc7a90dbd)) (q (w 0x1d82110c2210d32 0x1e964bd800d0012 0x9ee13e827b0fa9 0x23c4006800910f1) (w 0x1eb6431800c8f53 0x1cf23d7c8630011 0x1ea23d6c7af0f5a 0x128424447a9801e)))) (q (q (q (w 0x3c3d647af8a2a 0x3c43e47ad90c6 0x1efe4848009001a 0x121232fc7bd0cbd) (w 0x92c33e47bd8942 0x20163e185150f83 0x223e2cc85f70abd 0x227610181fd04bd)) (q (w 0x18ba453c445126d 0x13ac3fe48b58ace 0x13ac409491b9092 0x11144e5495f92ba) (w 0x23b4294882e937b 0x280e23f80e29397 0x2250dc1df05f5 0xb4250fc331066e))) (q (q (w 0xefa526c5ef0be2 0x156c46c474d8e9a 0x2a4e19b837e94b3 0x2a562678b950225) (w 0x9fc0eb809b04bd 0x19bc1ed8bba8137 0x5c01d41d78cda 0x1044eb40178796)) (q (w 0x2a5e1bd871b04ff 0x2a7e04c809d0e79 0x9b4550c59d0c21 0x2aee03981669563) (w 0x2b06020868d16e5 0x216256bc2030c31 0x17cc5bc4add8be6 0x193416a866e95bf))))) (q (q (q (q (w 0x2b9619b866c95c3 0xe72573ca9b10c9 0x1c1db445588aa 0x1712574c4891802) (w 0xc9c1794aeb8436 0x17cc2fe85ba95db 0x156c4f4868095df 0x2bce0a68c7893d3)) (q (w 0x205257cc3270ce5 0x25aa57fc4dd09c2 0x2c0e57f882309be 0x2c4e49f84eb1021) (w 0xdfa594c4eb0ffd 0x2f0e13e8b378646 0xb4c31580db0585 0x2c0c589894c979b))) (q (q (w 0x203c26f89289827 0x313616982f2983b 0x313e26683d11731 0x1eae3d589e70b05) (w 0xbe417980d30585 0x318626e891298b7 0x1ee2633c10d10b5 0x25cc50f800d001e)) (q (w 0x19ca50fc3370662 0x304a635c4cd07a2 0x19aa63ac4d70ce6 0x15e41cd857509fa) (w 0x1a40414c79872a 0xa0c14289c898ff 0x320e073813e9903 0x3216399808f0d35)))) (q (q (q (w 0x320e61983331905 0x321e1c8839709f9 0x1eba597c4c7165d 0x15d45dd47af81b2) (w 0x2e3e0ca8b8e9777 0x5a57fcaff1625 0x15245de401783e2 0x1f5600787d483e3)) (q (w 0xefa3bbc54b0eed 0x44450d43bf8a8e 0x285e2a48a169437 0x2eba589c54b185d) (w 0x68c33f4baf8a8a 0x2ac63418ab08cff 0x31aa5dec68d06ed 0xe142384c2f89e2))) (q (q (w 0x31ae1cd8c7088e3 0x75a110c19f0441 0x1a0c4f641d79552 0x31c60df8c8293db) (w 0x141a155c6850555 0x67422645078a92 0x152e2a58bd8889b 0x29e05380050151)) (q (w 0x2a608b80070231 0x1f1a08bc54708d5 0x150445e411989e2 0x616005818488d7) (w 0x1c7a2abc68b0aad 0x1a0c607471f8d16 0x1a5435b8094917b 0x1ea647887a897b3)))))))) (q (q (q (q (q (q (q (w 0x59a607c1df1859 0x1472641c005000e 0x156c2c14c898a46 0x323651f85509917) (w 0x79a647c7730ab9 0x134a648c2c3000e 0xb417c4c93876e 0x325e320866c992b)) (q (w 0x75a64cc64103ad 0x327617c8c9b83c2 0x221a64fc61d0b01 0xd943d64ca186d2) (w 0x32962ca862e9947 0x1cf2653c3a108bd 0x1e5a051c0a30142 0x25fc004800d001e))) (q (q (w 0x253c1df893e92ff 0x27c05a4ca992d2 0x32ae0ea82f0813f 0x1ffa656c10d05e9) (w 0x119c3104c6798ce 0x31940fd8c26995f 0x27f64fe80b098cb 0x24006800f0355)) (q (w 0xabc3ea45738ae6 0x3400781a49963 0x19762ce865c9967 0x2e5265ac47b0c59) (w 0x50c34d4b9588f6 0xa143d64143828a 0x30fe61f85d2828b 0xadc613803105e9)))) (q (q (q (w 0x76465882f4996f 0x2fec3994cb98062 0x13541e78b269977 0x2b9c3114b27899e) (w 0x32560178c9495cf 0x32f61eb83d50ce5 0x1ffa65fc3ab0871 0x1e9c3114cc1821a)) (q (w 0x331613787da9987 0x3222663c10f05e9 0x44417c4c8988ba 0x138407a86909993) (w 0xa8c1734691861a 0x2b9419885729997 0xcac2b94ae58cda 0x1d45904ccd8642))) (q (q (w 0xcf43374ccf80e2 0x34007880299a3 0x334e40c80091032 0x3c00680090f71) (w 0x240d34cd592e6 0x244414cd7801e 0x3366498800f001a 0x21643c3808d16e1)) (q (w 0x72c4664b7191ce 0x124c2794cdb9266 0x188c1e0840d0976 0x17242e282eb0c4e) (w 0x290c55a85870b06 0x1c4c38889e70f1a 0x24e4151855b068e 0xaf449982d1150e))))) (q (q (q (q (w 0x70c0ec81dd119a 0x4c4738935125e 0xdac0208b7083bb 0x774107803f0fd2) (w 0x17d445888e70436 0xa1c1ad85ef126a 0x336444185b3066e 0x20e201fc36906ca)) (q (w 0x62450b81dd828e 0xda42f98cd88e27 0x51c4214b7186ca 0x291c1a383490436) (w 0x239c66ec7130d9e 0x1dd424180dd052e 0x4b40998add02d6 0xe74229819709ea))) (q (q (w 0x32f40208b8d0196 0x186422489f30bea 0x19e433b86410c96 0xdac1ad866d0ce6) (w 0x16cc54985ef0372 0xfa06ecb71050e 0x16406e816b00ee 0x29c2f78369045e)) (q (w 0x1164211835b0bea 0x19b433b8619197a 0x2dc42d9828706d6 0xfc5878af4807f) (w 0x32f402c867309ea 0x6e433686770c32 0x2a4c0cb8c9701ba 0xdac5b882870b66)))) (q (q (q (w 0x114c1ce403f8be6 0x19dc3258619197a 0x2dc42d982870372 0x2dc42d9803f0cda) (w 0x1660ab81dc807f 0x72c5758b0d05c9 0x4ce2fa8bd081bb 0xfc19b83310bd2)) (q (w 0xa8c2ad80dc83bb 0x3741ad87a881bb 0x1d840ee85f10eba 0x3c0048cd5150e) (w 0x27242b9800d0faa 0x15dc2ea85e10bd2 0xcdc193833105fa 0x124c3c141dd807e))) (q (q (w 0xf040fa85ab081a 0x161c2e486270c46 0x86c06e82570b06 0x1e344f38a530ab6) (w 0xb9438087a70e0a 0x287a06ec1cb0546 0x1ea4224c0dd0bde 0x1d7454387a506b6)) (q (w 0x18140d487350e32 0xc9c4e482fd0ca2 0xfc19883370ae6 0x2a1c22487a488b3) (w 0x18141a084498c9e 0xc9c4e482fd0ca2 0xfc19883370ae6 0x17841ad88f08bc3)))))) (q (q (q (q (q (w 0x242b4891d12de 0xfc19b833108b2 0xd6c22487a888b3 0x342b4891d12de) (w 0xbf4328860508b2 0xcdc2b983271392 0x25ea224c03f0662 0x19f406e853f196a)) (q (w 0x18141b585ef19aa 0xc9c4e482fd0ca2 0x24742b483990ae6 0x19ac1cd84fd12de) (w 0x1ea419c83950aea 0x1124007857906b6 0xfc198833703ba 0xcdc19881330be2))) (q (q (w 0x3c440840dd807e 0x86c46d413381fe 0xda406e41dd918e 0x112634289dc81bb) (w 0x1dbc52585291115 0x34007800908b3 0x3c0048a4a8ad3 0x1a144ef45e1801a)) (q (w 0x5340ab88248e03 0x1dbe0a4882e8e0b 0x4cc40380f3119d 0x9643698a168267) (w 0x17864b085e08f07 0x3400780090eb9 0x3c3d249f392de 0x1e0e04687828f4b)))) (q (q (q (w 0x261a2a1c5430dbd 0x1e0a50fc8e10396 0x11ec03c47838436 0xf441ed899480f3) (w 0xf341ea89949497 0x2c3607f82e8879b 0xde25b8c14718a9 0x315638d8bd184da)) (q (w 0xbaa66fc30706ed 0x6b2670c0c10542 0xb2e2b881ef0596 0x32a2671c0411411) (w 0x2344dc4ca98e9e 0x15d433549b984d6 0x26644874ce58af2 0x80c14749999632))) (q (q (w 0x2cc102828e9633 0xc245b74ce7816e 0xccc19d8cd896df 0x30f42fd822c99d3) (w 0xadc318422d8ba6 0x159c2e88230987b 0x2ce60dd8b388ba3 0x55c675c08d0311)) (q (w 0x33be18b8bbc99db 0x74a678c10905f1 0x74e12b82590036 0x33ce18583030d39) (w 0x1a3a67ac78d0b89 0x3ac3e94cf782a6 0x33ee0a3883699f3 0x2f7a438c8710dbd))))) (q (q (q (q (w 0xb8c5c14cfd8a8a 0x55c5314cff94c6 0x285642d893d142a 0x340631a88a10909) (w 0xd8e1b18367110d 0x191632283310cdd 0x1432681c0fb0d1d 0xbf467e4d0588e2)) (q (w 0x32ee21e8cba9a0f 0x2f7a684c68d0f91 0x24fc3468d0b8082 0x343e60989da9a1b) (w 0x18fa688c5291155 0x1043e64d138926 0x345e1a48a471a2b 0x1b7a611c6371845))) (q (q (w 0x1046874d198082 0x298a68dc94d1a1f 0x18044944d1d8546 0x1c542948c8c9a3f) (w 0x3486341865c991b 0x2c22691c52913b9 0x3ec0c54d25948e 0x53c0a9868f0122)) (q (w 0x2ebc67f841314e2 0x33f267fccfd0f92 0x157267fccff05fe 0x8412e85870436) (w 0x1b8436081010032 0x153c14c82a10826 0x4060e582e505d2 0x160c2c383c10b55)))) (q (q (q (w 0xa846708a629a4f 0xb92670c6df0e12 0xbaa0e2c30b038a 0x33da185c25d0306) (w 0x3dc6814cf7829e 0x1e7e10d879e9a07 0x2d2434d8c8f0391 0x1a3467f41c98542)) (q (w 0x33bc08083748543 0x1c9437b87090ef2 0xa8434686df0f9e 0x250448b894d14ce) (w 0x240449f8041110a 0xa5c3cf4101919e 0xa863b38a87128e 0x19b42cd85830ab2))) (q (q (w 0x1f3c3bc81cb0c82 0x17bc4a44c8f919e 0x6412d826d19ff 0x86410981ad0d32) (w 0x1e7c1a382eb128e 0xbfc647894b0546 0x1c245de82fd060a 0x338452387250dee)) (q (w 0x250448b87cd0dbe 0x24fc3468041110a 0x23a408088cf0396 0x4064808d1f1166) (w 0x34325dec24f06e9 0x2522533c90114ce 0x86c12b826d0be2 0x1bdc1508561128e))))))) (q (q (q (q (q (q (w 0x251a150c9450dbe 0x34ae3cf8d298bee 0xa844678d0d05c2 0x10449f868d128a) (w 0xa864748d1f1166 0x34363118d130c4d 0x1a7437087b70382 0x1b8618282ff0d2e)) (q (w 0x84c3708bbd05c9 0x1e9c3928709068e 0x1e7c3e686df148e 0x2504150894b0546) (w 0x22cc46788e9110a 0x24fc34680411a3e 0x15843b342a18ca2 0x4041508a668ac3))) (q (q (w 0x51c42d41019202 0xa861a5836b106e 0x1614370c59d19fd 0x1b842c14a678042) (w 0xba467987730aba 0x86410981c914ce 0x250448b89470542 0xa820e4c1cb110a)) (q (w 0x299c56242a18436 0xbac10c82130606 0x245c1a381c505ca 0x8660e588851282) (w 0x251c10c82a30391 0x291c38487790542 0x1f3436f87cf19c2 0xd9465041c98396)))) (q (q (q (w 0x291c1508d288433 0x1a140e489450f9a 0x70431d86228393 0x23a2150c771035a) (w 0x347c45988cf0392 0x24fc4a681010082 0x323c19b82188393 0x1dc61fc89288dc3)) (q (w 0x1dc461f867b0a3d 0x5044a38211142a 0xa8c584879f068e 0x1f3452386e11296) (w 0x3744a48689119e 0x1dc62d78ae48dc3 0x285632083690432 0x18b406d83650579))) (q (q (w 0x2a1a533c641142a 0x1b844a28a67142a 0x22cc020893f0202 0x28560e488e91a3e) (w 0x28544a582a31a55 0x233c47486e1128a 0x1a2468f88b30082 0x4040e480dd1292)) (q (w 0x23c34c4101927e 0x36c15e41c98122 0x233e099885a8dc3 0x96250ac79f128d) (w 0x114c22a46d38da6 0x299e10d834688ab 0xd2c1a380c718b9 0x2ef63468d0695cb))))) (q (q (q (q (w 0x28ea62ec55b0c4d 0x1a3467e4c8f820a 0x325c1ed8c689943 0xf6c3374c6993c6) (w 0x30ee61d864d0b76 0x1a34670c0410f91 0x31564eb8c5499e7 0x177a572cae506ed)) (q (w 0x9b468449d993b2 0x177a67fc94919fb 0x17223cac40d0f2a 0x341e2ad87cd1616) (w 0x17ec2f78cff1165 0x344e68f88b299ff 0x341c34e879515d5 0x2c2c572829d0ab6))) (q (q (w 0x99c131871b148e 0x1e7c3e489d70f9a 0x22144a0894519fa 0x86c346810105be) (w 0x31544a4479591d2 0x1a3468987950be2 0x10449f8cff128e 0x1e1469347959202)) (q (w 0x17cc4944ae58d3a 0xb3c16a82f299fb 0x344e0e488c099ff 0x316a628c2b918a1) (w 0x70c62d4d2983aa 0x1e5419183629a57 0xa141b14d2d8202 0xd8e3ca8d2d06fe)))) (q (q (q (w 0x4043ca83230431 0xdfc14282189a5b 0xab2696c7951a5a 0x27542aa42ad8dfa) (w 0x275626e893a8dfb 0x34be1c083850985 0xab60d080c70559 0x10e25f3c4d717cd)) (q (w 0x9d41bd4d31873e 0x23451b4d33860a 0x34de17f86969a6b 0x34e61ce85b70ce5) (w 0x1f6269ac26b1a69 0x13743fd4d3b811a 0x229e45387e89a7b 0x34f25b2c14916c9))) (q (q (w 0x137c4054d3d811a 0x129c1ed84fc9a7f 0x201a6a0c66f0cda 0x202a0bccad502f2) (w 0x1ffa58ecad5163a 0x350e259813301ea 0x19ba66bc00d19ad 0x1d6a6a2c64d0666)) (q (w 0x19045a34d478922 0x1d5c25b850c9a93 0x3c00681689a97 0x35361368a5082d3) (w 0x3212532c1cb14c9 0x11b424784090122 0x27ec286850f1806 0x1b7c5b98a890786)))))) (q (q (q (q (q (w 0x52429487cd13ba 0x3216135889888db 0x25c4490889b08d9 0x2e126a7c98b1086) (w 0x352c5c14b8589ba 0x2d926a5cb731412 0x141425f4b658a52 0x35465b98b830e9e)) (q (w 0x2a8c4bd4d539412 0x1e964bd87a49aab 0x2f7a4bdc8a713bd 0x6941794d578612) (w 0x356e29f8a5c9ab3 0x3576422814912b1 0xd526afc68f0f1d 0x1d6a6b0c7d519ae))) (q (q (w 0x11b44c74d6392a2 0x21a44ac889f12ea 0x1cca6b2c8451246 0x21b26b3c52d0a56) (w 0x352a6abc8511aae 0x51c5c14d6982ae 0x35b6346892c9ad7 0x298a6b7c7871705)) (q (w 0x1e1c36a4d71852e 0x24ac0a688349ae7 0x1b560a386d49aeb 0x21c26bbc1db18b5) (w 0x86c4384d7984a2 0x35f63c381889af7 0x24dc6bfc5ef1269 0x15c42b6865a9b03)))) (q (q (q (w 0x359c32983769b07 0x1ab635686ae8ca7 0xdec0e182fd05f1 0x3fc46846af84b6) (w 0x5443944d85927a 0x2a24204850e9b0f 0x362629387cd13ba 0x221449e846d106d)) (q (w 0x362e4a589171282 0x220a6c6c35d0019 0x35826c7c16502c6 0x231a6b0c35d06be) (w 0x80462d4d9182ae 0x35660d48d589b27 0x35463468d51175d 0x2e0a56ccad91319))) (q (q (w 0xca46254d9581f2 0x1b0e36181029897 0x32b2379c6f304b9 0x2dba6cbc31f0562) (w 0x36526ccc68704da 0x365604881c90932 0x31526cdc07d0165 0x15642c34d9d8d16)) (q (w 0x424082873c9b3f 0x368e02e86989b43 0x369646683091275 0xcee19d85af0cd9) (w 0x34004800f0ed5 0x25d449189e49b4f 0x14943994da9913e 0x36b626e8b729b57))))) (q (q (q (q (w 0x18b431780db0c9d 0x28e651c88309b5f 0x238a69ccc6b1a71 0x36243994db186be) (w 0x23c04881830d36 0x2e7e10d8b9e9b67 0x36d614b82b711c6 0x28e2314c6290cd9)) (q (w 0x130251cc14902ae 0x18f2653c4bf194e 0x14943da87330b46 0x3e45b98d950d36) (w 0x1374048808f194e 0x1f3c52f89d70f76 0x36542938b729b2b 0x86c5d94d9589ba))) (q (q (w 0x36de29488309767 0xf9e0aa83e70a21 0x21626dcc36519b1 0x6440ca87751afa) (w 0x36e26bec6df13f6 0x72c6454db986d2 0x36f634489369b77 0x2bca6dfc6851275)) (q (w 0x3744c64af38a52 0x13744ed4dc19312 0x219c67687f49b87 0xd942b94dc591ea) (w 0xd944bf4dc786d2 0x33144344dc986d2 0x23dc10d8988998b 0x4345e08cac9b97)))) (w 0xa2e0ca828a9783 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(18,515043509127709532471063355532),(21,109412682498185),(31,136905372475576),(32,95),(37,954875282531164297),(41,972895730300936330),(44,981870484633411611),(60,8966144560948835467414),(69,4722659249284238884890),(77,788223404620783751),(79,62871780364736984255660168),(81,932341339932188702),(82,6899906535768877908119),(83,113261375783055),(84,117659959230615),(101,11677712430),(102,98416425255046),(103,116560246309013),(110,16712081601),(111,8412701700842472407194),(112,8966135548799832473746),(113,8486470663288824971398),(128,117660227911766),(139,12618090910408166268998),(140,9187568539678377894089),(153,963870386016215063),(154,69521315270132641979064454),(161,123615100178952994481725446),(162,7121253957703136583710),(165,5050894460773731803735194545209366),(176,1094498968963571890),(180,68916815309192502525001883),(181,119859250954395),(182,12885426222),(186,73450582456316567458594962),(187,3166841946426044148032764345832170247262806042),(188,1116992773347090489),(191,14832279698),(194,8929066404873044705419),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,194620672491619),(226,11437526291494759424041),(228,122406174417886809864421391),(232,10847144907794660253702),(233,747804643539490373091471999016),(235,9187577558973266985127),(238,8633913996085943459883),(242,1053944573828915243),(243,1035923583082487942),(244,1035927981531652230),(248,12765561280205473407007),(261,136905573990569),(262,70427603630808318149271692),(268,117660697559126),(272,163425616307353245215308726278),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(277,8966176068551893532811),(278,584378731273516571565011337371),(279,1053944579064430763),(280,1053937981860438154),(284,282280554095039643588122443803),(317,68915892971992665942253714),(319,3383424),(325,1085473625417654417),(326,7084382987553988771984),(328,72542670448848202592682128),(329,1080969475564880016),(330,6288294749438710112992674367979542),(336,549957784193497929607120731413282958934050),(340,14757656497436332810258),(341,4464548966684787482649),(342,282270278373146871828672757766),(350,837769598330101906),(351,1089973376620331187),(352,1089971177462849682),(353,1089973376486105234),(356,123615100291544634567647238),(357,14905496164052754554914),(360,15705358563),(365,990912328639307915),(389,6288294709540321106910483858055195),(413,1121530463137374361),(433,7896044221049846505558),(455,14794739153262386675778),(466,1468220762355195910),(467,846849518089057878094811643976),(470,8523422700980582056135),(474,1040450275608289415),(479,12618090910408166268950),(486,1094495120404390089),(495,7637771781922016583734),(498,995415378108162204),(499,104576031423285595711201291),(500,1486237360156401674),(501,32039338462675541940060166),(513,70730278001249820706291850),(517,1630361895557636173),(521,117269494144196338226946082),(528,968391031765778567),(536,121510732496924),(537,599232499111764944048062873734),(538,113648177151315388454928472),(548,544988887534764112),(550,2089335797133173826439968242941962),(554,1085492868750647441),(556,8043483057952845250653),(559,2028466291749516060052333485178886),(561,75264487762133718606119112),(564,10551960980964509982742),(565,3579078226248617820189),(566,174243681544441050604823563028229368569885),(567,12470404365078758055954),(568,282280555275775397087943393298),(569,12470512453668838203410),(588,122407096840658888262115334),(599,8486484121853924925523),(604,8412701696994047139994),(610,6862837375892594237487),(630,15369437304),(633,30226318708690562383929350),(637,136354006221005),(643,34759975017706601956188174),(651,1878064824006098994),(667,1026942225773822109),(669,125359158263965),(673,4722789847626051567654),(677,576508583139819545),(679,11437499272096421175334),(683,11806425149669825175577),(686,194621209395299),(687,16242262243),(688,1121529913650503862),(689,1117027414004367540),(690,16242229475),(691,1859759),(692,68916815309192502525001821),(697,124806650757288),(712,75264155639668449299849369),(724,7627077366491404415415201427030088),(725,13282196226605859799080),(732,1117024664621465768),(733,1080992019110232232),(744,124806113878154),(750,316949224232501754411876884536),(751,1639371844329504812),(752,98967590600800),(757,1445681871819456550),(758,1080994218401956012),(788,9187573050975391776947),(798,931043344366741608341088960596),(799,1675405039931916340),(802,1121529912375124149),(804,133605830860978),(807,837771247731761298),(809,29231460159024047231260292869598845366721489158173),(814,113643749955257346237980728),(815,316949224343182218854402818104),(831,29922832695026112912244742),(832,28455207006),(839,14351864145614343323654),(840,38690090808156164995727385),(841,14499438098204019736582),(842,14647012050793696149510),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,128107534688406),(848,120410080518298),(849,7084382990303103352984),(850,8929260079443331440723),(851,3547451),(852,75264635363109006095352008),(854,2203913),(855,6491118844266153752437046743785486),(856,3350797),(857,3186959),(860,1589841041568497712),(861,3514641),(862,3547409),(863,14499591230488700059682),(864,3186967),(865,118477903405421912725274630),(867,3514649),(868,599229175598864247485581377675),(869,3514653),(870,3383583),(872,2547999),(873,1292559484488859662),(874,4722789853672291672078),(875,19261292638),(876,130873009199293903900368938),(877,14794739135668052885538),(878,14499591248083033849922),(879,28992077918),(880,950361788171845811),(881,990912328437547147),(882,2068969203979630533421375311396870),(884,134156593627341),(886,1089992620221554834),(887,1035927976296177703),(888,100615380688935),(889,4722789847075960176654),(891,3547439),(892,11437526296992653131814),(893,511805949951477851509452113648690531991618),(894,316941969976567251738812399630),(895,1121515066820534441),(896,544988887534731344),(897,1035929630799093894),(898,85768014356507),(900,3547447),(902,3383611),(903,8634058074443668545626),(905,86446239585475346231975950),(907,1049465171377447046),(908,80273610948675),(910,1035947225669755014),(911,36574175471422335386845231),(912,8929205975224974860378),(914,3547457),(915,3187015),(916,2028448957264014187361744988487686),(917,13651113095330943262770),(918,14647165200672710262850),(919,3318109),(920,14942313105852063088706),(921,15052993570294320398402),(922,80273610948709),(923,1121529913046163639),(925,3187019),(926,80273610948638),(931,3187027),(933,3383639),(934,2596433184796368979650289248952342),(935,3514711),(937,3383643),(938,2842911),(939,3514715),(941,247616118703174372530829410332),(942,1035908187906162790),(944,1089951383434608754),(946,316941969976585270539126980630),(947,1121529913650462902),(948,316946806048821131826755403793),(949,1080944184179867760),(951,6862891406993494630427),(952,75264635322574957832405161),(954,113259361722383),(955,12617969311018801094687),(956,3449191),(957,8966104026902922125513),(961,32342123247851515010080785),(963,113262181187611),(964,1080966175620202523),(965,1121523865061097589),(966,3481963),(970,117660630597718),(971,1116972981198831736),(973,702614322387607579),(974,3481969),(975,4722848419710780194863),(976,1099011914909311159),(978,1089970077414260850),(979,3416435),(980,837768498281513018),(981,1670892643272114214),(982,98967590600734),(983,133055739748507),(988,1053922586415644778),(990,995415378779332754),(991,864790096045736000),(992,16376365229),(993,136355885244595),(994,1288077325875011610),(995,8929206035155875651785),(996,70375052943408),(997,8634062630277010899082),(998,27918336094),(999,28186771550),(1000,837771247530205330),(1001,576512431430483982),(1002,1026919683100868776),(1006,1035943925054292115),(1007,10551947485560669921311),(1025,684627416971264024),(1026,9150571464888822374555),(1044,73450877460088965743984778),(1045,136903694680245),(1062,8633918497494601515146),(1063,1121523865128444088),(1079,9187577556774378307793),(1080,576512433309696026),(1082,819735405792378934),(1084,837749804301860922),(1086,864771402066083904),(1087,1053958323832209555),(1089,113259496685702),(1091,963869287847886934),(1093,981864992377716826),(1095,1089998668676251814),(1097,21542994014),(1098,125903880405126),(1100,238052857880624),(1102,833262149740863630),(1104,133605831123122),(1105,61479228978961233119319965065135325250),(1107,1080977169931051089),(1109,104575551798932480008347677),(1110,7626800087267668160892827654226016),(1114,134156727500975),(1115,972895730904776839),(1116,6899901992032109551670),(1117,1639371844329545772),(1118,500915750973232424705161973518060919259202),(1119,1441222253865246745),(1120,122105197422654854925770786),(1127,963870386016665623),(1165,9150287705671201398812),(1199,9150566928848098377817),(1213,72543149884024840413495384),(1215,1116991675178483832),(1226,1094495120471548102),(1227,783705507583754289),(1228,8855301942176215605295),(1229,196819561537603),(1230,196819561537571),(1231,125359158403281),(1232,11142049619144025038865),(1233,3383655),(1234,2629919),(1235,1445707159513022486),(1236,1117019159009239136),(1237,1117019161626460249),(1238,13208413754460270542886),(1239,157788509052976),(1240,1117024659184681049),(1241,1288079525166702614),(1242,86447346669393527331102742),(1243,1026942225236975816),(1244,316941062212147251161759662097),(1245,3449209),(1246,299615645461932319828600889361),(1247,837722313356206107),(1248,1117012018828288152),(1249,1026940026482163865),(1250,3383599),(1251,102816485294234),(1252,819754099772031030),(1253,837755298839748666),(1254,12986944725439260139551),(1255,13872496542763753201752),(1256,8486484160886587252763),(1257,2892063),(1258,1117005963795832919),(1259,27717009502),(1260,277331515718200797126260490274),(1261,4722911482202540408888),(1262,576514084926357584),(1263,576514084926324816),(1264,1080943081916342302),(1265,136905506881720),(1266,2028448957264014187371642338213922),(1267,3481959),(1268,38689869460746878073749542),(1269,4722911475605470642232),(1270,4464634545523806421080),(1271,1058466873409683663),(1272,100617260548153),(1273,1035926881885814886),(1274,1364642366220353550),(1275,24764219486),(1276,1026937277300465809),(1277,3547423),(1278,13614057440757258764296),(1279,11142297321521979711530),(1280,828762948495417479),(1281,73450730012249808406995078),(1282,11806492730053185962031),(1283,8855419025868775497821),(1284,28723642462),(1285,4722789852024635015190),(1286,101167351095319),(1287,108205613165563492789141574),(1288,12987016787982040104977),(1289,8412683683694915035271),(1290,579420620639697219831214784559),(1291,1288079525166702606),(1292,8855198355534348337206),(1293,968374537145409671),(1294,11142315338119512449038),(1295,9150620988537844391975),(1296,911162559004888571988586995760),(1297,1020099166546597750554042572848),(1298,1094477525801844870),(1299,109962371203209),(1300,118211527385238),(1301,7933005284633293947047),(1302,10551974489564368805902),(1303,1080959577744744497),(1304,2629947),(1305,1121523864993988761),(1306,136905506832562),(1307,38689094508314357125005326),(1308,864741160529420315),(1309,963850593868234838),(1310,55314591967526261657600136),(1311,3514721),(1312,11843386209406458495064),(1313,3449143),(1314,38689205310399632647012378),(1315,3416379),(1316,157783878352922),(1317,1094502817254269129),(1318,1974499),(1319,120410416455834),(1320,3579091739248066830384),(1321,3481903),(1322,1396217593001721878),(1323,1445686270402904086),(1324,8486321992267675230262),(1325,544999332492353592),(1326,1876188),(1327,3449175),(1328,2810143),(1329,576512433309761562),(1330,38689426680315922522431502),(1331,1414189110826254383),(1332,1040432131183337622),(1333,125359158419656),(1334,1117010367546597430),(1335,2892119),(1336,3514655),(1337,1121530462063755417),(1338,1116998272918749241),(1339,1121496924475826326),(1340,14315123807345938333762),(1341,133606032556210),(1342,16309330098),(1343,1589797059895279630),(1344,986407080079573139),(1345,824241204979908742),(1346,2176963526167573512214),(1347,136905506963634),(1348,3416411),(1349,136905507012824),(1350,16644964481),(1351,16644571265),(1352,106114953052256),(1353,1121502421899878560),(1354,7969961829223346929810),(1355,70373106712624),(1356,1053905541636317214),(1357,1089999759597133854),(1358,1053905541636317280),(1359,932325396946477086),(1360,111225898316026438285582384),(1361,16309330130),(1362,28411527860064937010446350),(1363,1035930179346415643),(1364,16711983288),(1365,842274297670213779),(1366,133605831155925),(1367,131955691233424),(1368,111225640025577860217970735),(1369,11806492703664302841873),(1370,3449203),(1371,1418697662014439474),(1372,1035929631336022183),(1373,914332989407846546),(1374,8486484158686758821927),(1375,38552236809435220029373140682057236616),(1376,53332488683585),(1377,102266796662930),(1378,2028404384168011861222355525255174),(1379,2170465435547780508135207559380998),(1380,113643749955256794804297784),(1381,13208332681418425950255),(1382,11142315338119445266446),(1383,9150639008432972570679),(1384,1630414672786972770),(1385,4722659243236857823246),(1386,1116976274834137143),(1387,8892393620597372297385),(1388,9150639005139001606187),(1389,1089990971155439762),(1390,1974302),(1391,8892384606801786192076),(1392,16711876789),(1393,111225898279992692725637137),(1394,487304290122605574901487157182466651111458),(1395,916148777717380206680179359774),(1396,4908912642396202648349303235002568),(1397,13355929156955920621615),(1398,1121502422369714342),(1399,128106997809320),(1400,864757652734271518),(1401,38689205319406830962040861),(1402,1026941125658230984),(1403,13651581469692323971154),(1404,1121523865061171383),(1405,79171280035855),(1406,990912328639144083),(1407,117657945710681),(1408,1058466323519676623),(1409,136349643120727),(1410,15839494325),(1411,9150675061427435962580),(1412,1414193508872806426),(1413,3416427),(1414,11437373169657520111647),(1415,1103514963975757970),(1416,13355960682153647882282),(1417,1288077325875011598),(1418,1058466323049865370),(1419,134704738697353),(1420,8855301948225745174700),(1421,101167351906355),(1422,1116998270905163831),(1423,972895730905194646),(1424,1094495120404332698),(1425,316949224343213723158590046230),(1426,118211594215559),(1427,8412710711340798935190),(1428,684613670324084766),(1429,936862535503896711),(1430,69519986937908557633470598),(1431,119861331779735),(1432,864793395117564060),(1433,7084297404314104045593),(1434,968389382498336903),(1435,869295345208991904),(1436,1116998273120706712),(1437,7084387452663326171179),(1438,1040449725315375251),(1439,8634112159971199967296),(1440,916185044975410292786373419106),(1441,8486326530506415587462),(1442,69519986919883712622649478),(1443,9003105606939157643476),(1444,16616688732438838669006218255830958086),(1445,1094477526070509718),(1446,594281949430136196598580445356),(1447,1094477526070542490),(1448,106115221528736),(1449,1085497268139327537),(1450,1117025764334338265),(1451,990912329109119178),(1452,8043744272225300602907),(1453,95667175825457),(1454,1121530462131003561),(1455,1094495120471548054),(1456,129207314784410),(1457,6715398548333900587023),(1458,316941969976580766935741079574),(1459,8966144564797260792008),(1460,120410617782426),(1461,1288077324264357913),(1462,1094498968359362743),(1463,4722911470105966075952),(1464,86441664356074460052430873),(1465,576514084926357592),(1466,4722789871818260496410),(1467,3209999204295301636121),(1468,8634067138824709456076),(1469,28411823044005510452002830),(1470,100616656593031),(1471,7505387856700126030729720984199195),(1472,981904030141407378),(1473,576512431430516758),(1474,38690090776634818311151645),(1475,869295894494970001),(1476,1035925232752582790),(1477,4722789871266356781078),(1478,120960977551507),(1479,106114214731921),(1480,10551974509357457203214),(1481,4722789853673566847002),(1482,1094495120471548039),(1483,106114684551225),(1484,8486475169637500305608),(1485,1589822347588878350),(1486,8486331036855090659496),(1487,316944992291129787567034458143),(1488,1058466873409495179),(1489,13208413754460270772294),(1490,869295345343209638),(1491,950360688727310483),(1492,1121529913046130869),(1493,1121502422369616022),(1494,136905506963666),(1495,235301998436383),(1496,136905507045596),(1497,94904624852840169098043423),(1498,972895731106103367),(1499,977351494393905244),(1500,995414823251222622),(1501,1080992019110232231),(1502,101711335661599),(1503,1058466873409683661),(1504,534855084556336815274632355976),(1505,869295345141883040),(1506,986403780672577675),(1507,11437373169657520209951),(1508,62871485144761566481203340),(1509,1040450275608510671),(1510,134704335896755),(1511,1121530462130938039),(1512,1441222257086570543),(1513,134156726722611),(1514,990912328639078547),(1515,846817485871376203669716557846),(1516,163421989087055435124835434502),(1517,1094492920239800467),(1518,238052857880632),(1519,70375052943416),(1520,601707171482019217629267410998),(1521,1666466560019808338),(1522,1121529913046163637),(1523,15201094468231064436828),(1524,252561531298705554139634548742),(1525,1099010266179010764),(1526,8929215044004330725581),(1527,120960977551387),(1528,9187541523578440220872),(1529,1288114711418036255),(1530,118761685434451),(1531,1117025764334338260),(1532,465523227633263795387406823731204733861954),(1533,123616834470152191827386402),(1534,1117025764669882573),(1535,1121523315305160857),(1536,8929206035155875692742),(1537,1288079523287638030),(1538,133605831139541),(1539,1085497268138287153),(1540,133605830877365),(1541,916177787583101432530488442964),(1542,62871706699349633019265160),(1543,73146875099735434166681735),(1544,108206830817305543899406434),(1545,136353804386393),(1546,102266259726474),(1547,16376365165),(1548,8929066404872709161106),(1549,914333540640178315),(1550,963883580156289113),(1551,8929215044004330766538),(1552,118761684885527),(1553,1666466566462398514),(1554,120960977158219),(1555,1094477526137757862),(1556,1026941125658214554),(1557,175934276632641),(1558,8929061901822569136274),(1559,1121514518809747640),(1560,1121521666105204940),(1561,1121521666105114777),(1562,1121502421899804825),(1563,1121523865061171353),(1564,47525417897482564647499574857294815246),(1565,75264487744095128357609640),(1566,1099011913835569335),(1567,1090000867967975594),(1568,4722888963654916227154),(1569,842273746773524627),(1570,7933036814230610911367),(1571,1121523865061089449),(1572,1121523315305275561),(1573,65288746528717261354746001),(1574,1103483076057931942),(1575,8597218685024632193230),(1576,1094498968963309715),(1577,9187573053174482428104),(1578,576522881019158575),(1579,130306826453197),(1580,9187573048775831920855),(1581,8929061902373466046630),(1582,13651108587333000773682),(1583,1121529911972421813),(1584,9150449805020680085568),(1585,75264598474123358187970760),(1586,73450729886136926427553966),(1587,824241750708305944),(1588,9187573055373639614641),(1589,1121528264047395029),(1590,73148129640483477639520461),(1591,13208765036330985783399),(1592,75263159357832243644145800),(1593,1103507267192979656),(1594,1044952773643403353),(1595,112443752355270242096283730),(1596,136904567341208),(1597,1094493471136735379),(1598,1121529913046376658),(1599,918845935957803149),(1600,7121262966551994310710),(1601,102265051635847),(1602,1950129011758063633),(1603,119311374590104),(1604,120406858768467),(1605,13208386729564038815782),(1606,95207631098035764162396189),(1607,64684283546847403920375894),(1608,599232499111751435999570624679),(1609,69521204589668203077222534),(1610,101167351849095),(1611,136905507012792),(1612,9187573055373639614631),(1613,75264635363083714307678375),(1614,75264635363083714307678358),(1615,108203177911593697836425286),(1616,53330676482079),(1617,106114416181278),(1618,1099011915244781735),(1619,3813567641901164702995433131325063964951396358),(1620,129666223359703027364331542),(1621,6789226075725204103318),(1622,968375087236792473),(1623,13651113095330339184727),(1624,8412557571359201657000),(1625,8412526040113757872262),(1626,1099011914909573335),(1627,1094477526137757831),(1628,68915671629080378624761991),(1629,153824247165813226898073070772647151149090),(1630,136903225057464),(1631,7674777890850203615367),(1632,968374535332282392),(1633,1878064824006230066),(1634,1080943078694838302),(1635,968375087236792467),(1636,968375087236694151),(1637,11437499272096421175318),(1638,1121521114201645228),(1639,1094495120404078731),(1640,616567892008974100318041473176),(1641,810742502202212376),(1642,1053941280395296874),(1643,1026919682631098536),(1644,113261778665640),(1645,1035941176207073319),(1646,4746623636263194523599776988258318),(1647,1441222253865263129),(1648,8590467120),(1649,3506304),(1650,16711983320),(1651,4868293345967603203088656224075916),(1652,1121509569329463449),(1653,10551960974367440191505),(1654,86441664500191848225300497),(1655,1441218407722131481),(1656,828762947891437703),(1657,6510092336),(1658,1914089222441812010),(1659,117570471193471488694116358),(1660,680113918785609742),(1661,7895909072372517560347),(1662,16174989398),(1663,12282405030),(1664,8966135553199758000274),(1665,117570471175457090184601610),(1666,3858184104722370473047683692431122950143557650),(1667,38689869460746878073782314),(1668,53332622712880),(1669,8590467128),(1670,112443752355270242096021554),(1671,74961296707188076745490488),(1672,104575662488404121520398365),(1673,16616688747293212372292601788047179791),(1674,3408000),(1675,70372704010266),(1676,3539072),(1677,74961296707188076409700408),(1678,4722884448507799199770),(1679,14362730582),(1680,13872496542763753201720),(1681,4722803383716654219293),(1682,1878064270491967514),(1683,891425031574052344718489354278),(1684,73146875104243433854066857),(1685,8929061902373466046503),(1686,963872585577275478),(1687,1540282755446235158),(1688,936862535503691847),(1689,11806492703664235683857),(1690,38689094508313807369191441),(1691,960671696029278924051612762146),(1692,616566683599825468032627966121),(1693,5756032695184325312527),(1694,614061784394123961498654203919),(1695,7084234324780115484736),(1696,9187577548526832779416),(1697,819738700904062999),(1698,136903694655641),(1699,247616118703169868931202039836),(1700,9187573047676253159636),(1701,316941969976585272188394004506),(1702,34155733495852522252279855),(1703,40213893342616941440632325605832384543),(1704,240188780735828503131500830742),(1705,316941969976580766939499192342),(1706,15369650290),(1707,9150404786067171975198),(1708,828762946549137542),(1709,1031444175664021660),(1710,8855419025868774957083),(1711,13466420430076284846086),(1712,125356876300442),(1713,539769967974524117407022727196),(1714,4908937401194774354797805257343023),(1715,123314123386407213708361757),(1716,316941969976585272188394233887),(1717,4722789853672291672086),(1718,13825482817),(1719,62266542601580739373031446),(1720,806214708352213018),(1721,62266542601580739373031438),(1722,981897978933895195),(1723,73148535320217816925634729),(1724,38689094481293310190370831),(1725,4722848419710780170266),(1726,510089633719287038197308833839),(1727,16174923882),(1728,13825343594),(1729,1693423836756484184),(1730,8043744286519219970071),(1731,136128068440738034159215693611858126782470),(1732,4722803383716654194714),(1733,40213568967672790863403695985217888287),(1734,1026923530921771147),(1735,986401580642427014),(1736,6863008500583537827867),(1737,73148609107194111763841193),(1738,95792025181533057869450124081160874152893710782947343),(1739,1094492919233421465),(1740,4464621024277013389359),(1741,62870046285209169762017416),(1742,62128715735087),(1743,1612413468081176614),(1744,824242854582894622),(1745,122406174399872410482499590),(1746,1117005969499889721),(1747,8855464075063215849584),(1748,594245071879327059109264850984),(1749,1010189298781447905144931418178),(1750,4722911471757179977815),(1751,9003105606937009922230),(1752,105564726624314),(1753,95790106771065475211005310197282827682784129258242063),(1754,330786365831175203159243917802190783504415),(1755,7084252339178893434944),(1756,13826007208),(1757,108203104088588605979025455),(1758,131955220815969),(1759,136353267327073),(1760,1053948423730757738),(1761,38690090862204860699959352),(1762,708172431494522345095739170863),(1763,15235293352),(1764,136352395231352),(1765,8855491099955487432747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3a262c4c511ed 0x1c4c41246cf9a4a 0x29c449585291396 0x23a24e5ca0913ba) (w 0x229c4e54cfb99f6 0x6ba4e5ca8d0eea 0x51c4384d2587fe 0x37166e289569b9b)) (q (w 0x352e6b4876f1a95 0x20226e7c12d05f1 0x25626e8c8131716 0x354a6a8c9491aa2) (w 0x358a6a9c4df01e6 0x244454d638922 0x21226e9c00f001a 0x23aa6eac95d16ca))) (q (q (w 0x37446a988391ad6 0x204c2948d4a9ad7 0x352e6b580f30ffa 0x33626b5c9771b4d) (w 0xc741918da786d2 0x203c275893a9ba3 0x298e3c38a629baf 0xc8c18e83690f59)) (q (w 0x169c0ce86e49bb3 0x169e137861504b6 0x1b964ae815711f5 0x23ea4a9c9531ba5) (w 0x1af461c4dd389d6 0xc844154c3993f6 0x23a45ac83489057 0x376e04687e296b3)))) (q (q (q (w 0x2daa6e9cdd31011 0x216a6eec80f0f0e 0x2a4a675c7eb19d6 0x20d26efc2850326) (w 0x375c2a84de18292 0x379667f8c5a9bc7 0x2f5a6f3c4ed0fa9 0x2f5e3e78b8314be)) (q (w 0x229c37e4de981e6 0x1f5454346fd8eea 0x1f041b28dc71bd7 0xf6c5774ded8c82) (w 0x13f26f7cc9713c6 0x325c4f18aad0b6e 0x13f46e38aac9be3 0x37ce64b89e307b6))) (q (q (w 0x37a26fac36b1add 0x37a626f8b730a46 0x11040a38d63097d 0x24644ac8a5f081e) (w 0x2dcc3e789df11d6 0xfc6f48d531706 0x358e07984df064e 0x37de6a98de91255)) (q (w 0x103c4dd849b0df5 0x1f3c2ce89ed0882 0x25546fcc70116e6 0x257448c895112b2) (w 0x37dc2f985fd1bd2 0x358c26f861b1aa6 0xefc53089b29ac7 0x37a4473892b1272))))) (q (q (q (q (w 0x29866b180f309be 0x103c2208d47097d 0x25444ac817114be 0x2dcc3e789df1232) (w 0x37a42f98d531a96 0x3cc26f811d14c2 0x120408a4a6186b6 0x2e9417a863503b2)) (q (w 0xd40714d478646 0x378a6a5c2f909aa 0x504291818713a6 0x165431a4d638a36) (w 0x18a26fbcaed1bd3 0x16344ca46298b12 0x165c26a458d95f2 0x13242cc4dfb85f2))) (q (q (w 0x32d42c6866305de 0x163623d8df70c52 0x14822cccde905e5 0x1e1c0c346299ac6) (w 0x1b345f389949ac7 0x148c6178187076e 0x2c8428d86290282 0x3ac088810f1a4a)) (q (w 0xede23d85f71a96 0x3321b1c19306c5 0x13c42dd4be785b6 0x30be1938bcf0cda) (w 0xa0e14182490169 0x19b26f4c367032d 0x11a448d4df7979a 0x2d9c2694dfd9ba6)))) (q (q (q (w 0x10be217844f0896 0x2343f681570fc5 0x13fa3f6c18b030e 0x4440d54b67872e) (w 0x115c1414dff821e 0x13fc1cd83970faa 0x1354267802b1456 0xb0c00580db0156)) (q (w 0x1840c4402b85ea 0x1b7c53886f704ba 0x10ca055c08f1412 0xa0e3ee8c2d006a) (w 0x134a22bc1b71aed 0x30246d343b18762 0x2d0a515c5f3149a 0xda46bbc7d50012))) (q (q (w 0x38060758d6e9b4f 0x24d250aca1511d1 0x1a9c473892b1766 0x28546a5847b0dbe) (w 0x352a701c2f5052e 0x38047014e0588f6 0x17bc515832306d6 0x28ae1ad85f30be2)) (q (w 0x37d2700c3650585 0x2d62701c0eb0be6 0x17cc1b5851d1a96 0xd9416187dd01ae) (w 0x35da5acc2f5052e 0xc74191836914ba 0x148c3538e0316b2 0x9342f88b730dbe)))))) (q (q (q (q (q (w 0x28ae1ad8a611456 0x28ac06e85f31bad 0x16345974a2b823a 0x16246f982f90c5a) (w 0x325c4f185af0b1e 0x1cc066458d8c82 0x16645acc6290a3a 0x166608880eb08f6)) (q (w 0x37ce4958b651069 0x1d8c2a885230b32 0x24a41b58d630d9a 0x16662c685fd01d6) (w 0xe54701c3690fa9 0x24a42698c0509fe 0xac40ed85970b2a 0x16342cc82f505f2))) (q (q (w 0x55c49545978bfa 0x381e0c3859991ce 0x29741b583690ad1 0x1b343b185510a46) (w 0x37442cb45699c0e 0x165e530811d0bfa 0x37b423d8b591739 0x44430180eb076e)) (q (w 0x15442918df314ba 0xdac6b186cd0ec6 0xede075824d1252 0x8646a382971429) (w 0x2e2c49e421985a2 0x2f9a50ac8e90432 0x11ec0b08cb50cf2 0x278c597862c96b3)))) (q (q (q (w 0x2d944aa4be78c82 0x266c37d4e099082 0x27b42ce8d830936 0x1eec3bc843d0882) (w 0x275c3e789df140e 0xdac6ea8e0916e6 0x28540888b5917ce 0x186c1db85f905a2)) (q (w 0x173c31443b781d6 0x24a42b4847b02c2 0x3ac08e824d0c06 0x35ac4f6875c8ad3) (w 0x37522e7c00d12fe 0x5842e7836713b6 0x18dc2bc8d1b0222 0xb4431a862f0fba))) (q (q (w 0xc8c17685690bf2 0xedc17e831d064e 0x298408e824d01d6 0x24a21dbc5971456) (w 0x1b5c70345699c0a 0x281c52289588b9f 0xfac57946298f12 0x239c440892b106a)) (q (w 0x24ec3148701087a 0xdac2e780ed01de 0x33640ec8a8300aa 0x11745e681d706d2) (w 0x16f42b489291a96 0x28ac530824d0c06 0xae415882f90b2e 0x13fa2b4c3b705ea))))) (q (q (q (q (w 0xf3e26784d5079e 0x32d423d8c050c82 0x24f210cc2d10432 0x17e44748947173e) (w 0xe442028b2a8c53 0xecc02984ff1382 0xea421c4053800a 0x2d403f8069073a)) (q (w 0x65a217c42f0132 0x7ec1bf842f06d6 0x2a0c0f381b903fe 0x18a46028c9900a6) (w 0x15a42fc82d10432 0xbd417c82970572 0x28ac530811d049a 0x374427fc3b70b2e))) (q (q (w 0x18a62ce89ea8ad3 0x1b5e4a28949129a 0x14e17d80531685 0xda43ea83991ab5) (w 0xf3c23d805306d6 0x17e416886d7180a 0xc7419383230ad2 0x165c1db84ff05fa)) (q (w 0x28ac530811d049a 0x17f42c68dd680a7 0x13fe1938dd6876f 0xede08e85fd076e) (w 0x15a626b89e31bad 0x163619383231b91 0x29244d945978ad2 0x2d6436bc95f02ae)))) (q (q (q (w 0x304c6e98ad90222 0x3ac26b824d13c6 0x1b5a37dc5f905a2 0x304c6e98ad902c2) (w 0xb4437d832705da 0x93407585970bf2 0x13fe27f85688b2f 0x7ec676842f0ff5)) (q (w 0x289c3cb81e714e2 0x2ecc1d483b30e2a 0xae44af84d3180a 0x304c6e9898d052e) (w 0x13b417a82f90432 0xb4426b824d13c6 0x165c2c684ff0bf2 0x47402984eb076e))) (q (q (w 0x3ac6fa405394c2 0xdac6f942198bfa 0x37ec2c78df6876f 0xbe417a8a611252) (w 0x36c700442f8432 0xac6f4829089ff 0xf3c1cd83650faa 0xbe40f182f508ae)) (q (w 0x93417a842f09fe 0x24a410c8053023a 0x17f46e88a611456 0x1ac03380b48057) (w 0x7ec0d28d250a3e 0x38041798b9d03fe 0x15442aa85230876 0xdac6b186cd0ec6))))))) (q (q (q (q (q (q (w 0x44408786fd076e 0x380210cc24d01d6 0x86417a8d4b0fba 0x9343018219849a) (w 0xb0a1dbc9291ba2 0x8040f38b9d000e 0x2be4337864d18b6 0x135c6eb8327085f)) (q (w 0x298408e824d076e 0xede01580531456 0x20dc0e6852b09e5 0x181c1b185830b02) (w 0x111421e8aeb0fd6 0x156c2208b0b0ef2 0x1f343e789df16e6 0x25144a488e9128e))) (q (q (w 0xb0a1b1c9411296 0x115e5ce8c2f0c9a 0x30c22b4c2db0349 0x1164042843907e2) (w 0x277c5b987d30876 0x75c1b586790ad2 0x131c22b81b718b6 0x3ac088810f0992)) (q (w 0x299a22bc42f1552 0x23e44ad8847191a 0x2443e945699316 0x1244399869b01de) (w 0x18940d183870ad6 0x281c22085690c46 0x277c5b980ab0f4e 0x35c527836b0f9a)))) (q (q (q (w 0x193420382c3017a 0x70c0eb8c310c6e 0x115c17a82f9052e 0x2aa421785f906c6) (w 0xfec0d240ab849a 0x38040a082f30a3e 0x3ac088810f1706 0x38043ee8bd481df)) (q (w 0x3be077845785ea 0x1ccc1648143105d 0x27b44ce899b0936 0x38246c184410b3a) (w 0xdac0488dd5140e 0x275c3dd8b830fa6 0x2dcc20787cf0ef2 0x6d45a6414393be))) (q (q (w 0x79c1d4839b072e 0x2cd426784d5079e 0x3ac17a82f909fe 0x2dcc29180ef0286) (w 0x2ac12685f906c6 0x24416440ab823a 0x133c0758b830fa6 0x1ccc3da8c7708ba)) (q (w 0x2bac2e4840d0e62 0x1f342ad8b0b0f4e 0x22944be8ad9131a 0x374c4d58993124e) (w 0x10bc27fc5f91826 0x135c27284e909d6 0x2ae126811d0156 0x147426584c7157d))))) (q (q (q (q (w 0x48c0a08039149e 0x282436380eb1706 0x382201cca5d1b4e 0x2dcc6ea8a070c52) (w 0x11b441f456986d6 0x254c6c18891123a 0xda46e48d770f4a 0xe42b480eb06d6)) (q (w 0x2dcc3dd843b0a46 0x17e41b189d713be 0x16e418e82fd049a 0xe605583270646) (w 0x139427484eb09fd 0x2ac193803909ae 0x934029802b076e 0xd6c5158a61023a))) (q (q (w 0x2e7415887ac8057 0x17f401588588073 0x2ae382834880a7 0xb445f38c591be1) (w 0xbe42dd88590bf2 0x325c4f18c9907b6 0xd8e193803f10c6 0x86c575860b0db1)) (q (w 0x21642fc88671536 0x277c36f87cd1616 0x21941b1842f09ae 0xc9c01f886900a6) (w 0xac429811d049a 0xede2fe885886c7 0xa5c42e81611a8d 0xdac438879f0e0a)))) (q (q (q (w 0x293401c88670436 0x214c12683690bde 0x218442b8df88073 0xe4434861b09d6) (w 0x21b40298865023a 0xac6ec802b06c6 0x13961b48ca28073 0x6dc1438d930c31)) (q (w 0x2a6c57585d509ca 0x219442985ef10ce 0x99460b8aa0850f 0x18ec18c8731035a) (w 0x11044f586370c72 0xa1c434859d13da 0x2dcc21d8523081e 0x218442588570e02))) (q (q (w 0x2c2c4eb879909d6 0x219401c886b0f9a 0xac1b1886d00a6 0xae1ad802b1bb2) (w 0x51c0468b9b1421 0xe647a88430fea 0x23aa029ccfb19d5 0x169a143c82f0292)) (q (w 0x16745714319803e 0xd406d843286c7 0x32b426984cf05f2 0xecc0f344e5821a) (w 0x11dc0ff8bc089d3 0x13fe08684cf05f2 0x15a65ce8c9118b5 0x16363f1879f0fe9)))))) (q (q (q (q (q (w 0xc622c7c4f50b21 0x62412d8153029e 0x23413784450fa6 0x1bdc1b18a0914e2) (w 0xc664eb86df0f32 0xc74191836919a5 0x2e0c5068b928b23 0x20722d3c21b0b2f)) (q (w 0xd34407821b0bf2 0x3ac35382f5052e 0x1ff40a38b830dbe 0xac40487ff06d6) (w 0x30d2015c02b0b22 0x278c6348c991b9e 0x29ac6f64591864a 0x162427b84f5168e))) (q (q (w 0x19042c885af0b5a 0x16461928c9713c6 0x23ec42487750da9 0x16e606e828b0be6) (w 0x165a36ac5f91275 0x21240a386d515b2 0x13b42dc859111f6 0xac192836b049a)) (q (w 0x17cc3ba8d728b2f 0xac192836b0516 0x9740c18b928517 0x24d414b81c30436) (w 0x3ac37b82f505f2 0x17f44738d6f0dbe 0xac192836b0bee 0x297400481e68daf)))) (q (q (q (w 0x2d4429188a7050a 0x35f45b989df06fe 0x24a436cc24d09ba 0x3ac17a82f90562) (w 0xac192836b1ade 0x17e436b828b0b2e 0xa1401e81e68df7 0x272c0ca837f026e)) (q (w 0x352c23b847b019e 0x9340868cad05f2 0x17e437d8137864a 0x165c328802b06d6) (w 0x2f5a37dc6d70516 0x50e0a18b730a46 0x37e237ec4dd0ca2 0x2a9c3c481471066))) (q (q (w 0x1eec3538d830692 0xa5c3cbc9d70dbe 0x137437e80eb05ea 0x186c015832506d6) (w 0x1bf636b828b0b2e 0x1bf44a38cfb0b4d 0x1bec015832506d6 0x1bf613787688b4f)) (q (w 0x23cc47484dd1bf1 0x169c47788e511ee 0x1b5c14585970c36 0x13fc27484d28b4f) (w 0x1e5a274c10d05f2 0x37e447947978c36 0x1e5c47788e511ee 0x32b414b84e909ae))))) (q (q (q (q (w 0x1b5c37d86030b4e 0xac192836b049a 0x165e14585970c36 0x34b22d3c3250b71) (w 0x26cc41c45b9832a 0x353c4ab46fb88d2 0xd940fd8de68f2f 0x35f43d6c37f16a2)) (q (w 0x35bc07582f505f2 0x1fae015836b064a 0x86627284d70431 0xd32419c5f90fd5) (w 0x86c0c180eb1636 0x23aa389c7130df6 0x239441788f908da 0x1e5c389887711de))) (q (q (w 0x1b7c3538a0914e2 0x293c619842e8e27 0x2e0c23481411092 0xc942768a0914e2) (w 0xe426b842e8f2f 0xe61268989131a 0x86c1a6818304b9 0x70c3d681950072)) (q (w 0x3ac17a82f9052e 0x1b7c35386f70f2e 0xc9412685a70e26 0x30cc5358c6c8073) (w 0x10bc27b84f509f2 0x1fac389803911f6 0x1b5c1b5832509da 0x20cc126802b0b2e)))) (q (q (q (w 0x13b61b286d88073 0x1b5c01583250431 0x17e412685970bde 0x24a427682f88433) (w 0xc941b58d6f01d6 0x1b5c01c85ef0056 0x14a10cc2190bf2 0x3ac22b40538b72)) (q (w 0x13745b981430a46 0x3ba0a1c651049a 0x50c02984e51772 0x934389828b0c06) (w 0x29c4015832506d6 0xe436b82191412 0x156c5a040398b2e 0x3be10d8b1080a7))) (q (q (w 0xfc2c8414387c6 0xe41db403f864a 0x216c27481368433 0xc9412684d709ba) (w 0x2b744348df910da 0xdac30d803f10da 0x218442b88630056 0xfe01c821910ca)) (q (w 0x14a442e8c6d10b1 0x13d46198b730a46 0xc9421784d709ee 0xe456e413790c6) (w 0xda41b281448517 0x21b20a2c19506fe 0x275c09b879906c6 0xfc145886510d2)))))))) (q (q (q (q (q (q (q (w 0x20940a287db0432 0xdac01583250072 0x11b44ac402b849a 0x227c4ba898f108a) (w 0x6545c340399246 0x4de4fa8258807f 0xaa0a2c9f706c5 0xfec6ac402b86b6)) (q (w 0x207c26f89488433 0xa2e126899884b3 0x350a165c19d0595 0x150468843b785be) (w 0x115e2a28468885f 0x28121f3c54907cd 0x1a0c1b144e58d16 0x13a62b789d886c7))) (q (q (w 0x2d22276c6890ed1 0x15045b245458342 0x165e2a0874c8b23 0x329a2d3c68b17a1) (w 0x150423645478a8e 0x15063438b6e88db 0x36d2116c5e30459 0xe5c20145498a92)) (q (w 0x100e3e584870942 0xe044928117122d 0x86610c851e8b73 0x2cda11fc23f0461) (w 0x1ebc5934285850a 0x1b662f9892c8daf 0x2aea389c61f0b91 0x18d428e851b0572)))) (q (q (q (w 0x1da607984688e9b 0x86c6e5826f0fe9 0x211c0468c028f2f 0x1eb643587f912b6) (w 0x27aa3d7cd2f122d 0x25523f5caff1352 0x6a2417c841029a 0x13744764833856a)) (q (w 0xc154489191d2 0x21a43b488448553 0x1da443248e9903e 0x2514479881b1082) (w 0x252447488f6923b 0x21243b4886c91d3 0x1da64a6882311f6 0x24962c1802309e5))) (q (q (w 0x1ce41d249539746 0x1ce648d883a874b 0x246e27584450fad 0x1d4c1a48bd31155) (w 0x6dc694470d8e1a 0x27060a383489333 0x26624e5c4d717e9 0x86c6e649d98646)) (q (w 0x23b44b2885f1076 0x24b24fac0cb0056 0xdac4fa89f78bf2 0x27d61ad80cb0056) (w 0xd94502c60119b1 0xd6c4fa83691332 0x25fc26e85e0941b 0x18a448e4887910e))))) (q (q (q (q (w 0x1fca3b4c8e90ed2 0x28fc3f586291422 0x36a23f5cc131412 0x2b2431d89df087e) (w 0x259c3fb85a30b4a 0x27ac3f58983131e 0x304c3e789bb1a1e 0x25ac50887fa8fd7)) (q (w 0x1da40c987eb1322 0x29c46098a050466 0xc941918a09147e 0xd6c50682fd063a) (w 0x377442c431d93ea 0x252426e89668ed3 0xdac3b447eb9322 0x24b23b4ca0914e2))) (q (q (w 0x1da63b4819512f6 0x25344a28df9127d 0x186c3b489171282 0x64c0ca88e88ed3) (w 0x277c50488a714e2 0x23ea3b4c76912ce 0xa5c53188919122 0xda444381d5174a)) (q (w 0x30243b48c130322 0xc742fd860105a2 0xdfa18ec9f506b6 0x2f0c502427d84fa) (w 0xd944fa876986d2 0x18e44a9431d863a 0x33542ce89cf0ab6 0x11041b489f30f4a)))) (q (q (q (w 0x2a445b989df081e 0x1f3c3bc89bb1b06 0x23a6300893a910f 0x27644748365110d) (w 0xc744fa84b306b6 0xda41b28d6a910f 0xd6c4ec8887123b 0xd22443c9f50bf6)) (q (w 0xa5c1b588e70f0e 0x1b7c35381d5174a 0x24546fc893292a7 0x26ec6c189531522) (w 0x302430d87cf11d2 0x17ec443860105a2 0x1d324a9c35b13ea 0x229c0c98a0708f6))) (q (q (w 0x259c5b989df0a46 0xd6c443860112a6 0x27d418e85fb05a2 0x1d341b287688e9b) (w 0x1eac313474d93ea 0xbe414b845d0386 0x4341928cad099e 0x23d4404855b0b3a)) (q (w 0x30423b4c8f911e6 0x2074234855b01d6 0x135c39c87ff1042 0xe7c0e189ac8e73) (w 0xc9426982f90f57 0x102c2794887821a 0x160c48d80230892 0x1ce42ad81930b02)))))) (q (q (q (q (q (w 0x221c410881d102e 0x13ac26b84b30b3a 0x282453884e709c6 0x1f3c3bc87cd1616) (w 0xda41b289f28047 0x135c27587690046 0xc742fd89d90e9a 0x2d02011c35b13ea)) (q (w 0x253c39cc1410a72 0x11a44d98b831076 0xe7c26980eb10be 0x2c2c3d387790b02) (w 0x28243e687cf14e2 0x25944d489690ab6 0x135c01188ed12c6 0x27d418e85fb0e9a))) (q (q (w 0x1bc42c3402386b6 0x134c22e839f0c4e 0x1ce44af46f1899e 0x4344d98b831bfa) (w 0x1de443686f101d6 0x1f3c5388b0b0f4e 0x25ac2ad8a090f9a 0x261c4c9898d11f6)) (q (w 0xc742fd835b0046 0x8e3a684d713ea 0x1f3c3bc88871bad 0x1804496860109ae) (w 0x32b427f8e028e73 0x25bc4d583250322 0x1ce449d44ff89ae 0x8c60484ff0c02)))) (q (q (q (w 0x27d418e85fb05a2 0x30244c740238e9a 0x70c0ea89e91ad6 0x134c1b482f9073e) (w 0x26244d8810d064a 0xc9626b82d11306 0x334c3e78779110d 0x2a444f9897f09d6)) (q (w 0x8c1b283691786 0x17ec3a684d7064a 0x1b64011c9f5063a 0x8c2fa80cb0056) (w 0xac2fe892c8047 0x8c2ff80230196 0xc7615a8cc68047 0x1bc2192c39f1745))) (q (q (w 0x12a41e744ff8ab6 0x31ec15c810f0c62 0x43c54043cf88fe 0x2d403e81988e73) (w 0x7fc0f3474d8172 0xadc5968b4a83ff 0x221e21d8d308ed3 0x254e15a810f1685)) (q (w 0x41455587031885 0x25ee0868a828e07 0xbda27fc10d09fd 0x36c616497f85fa) (w 0x2cb462149d985f6 0x19e428f49f5856a 0xb4403a87a11a02 0x3632502c22b06aa))))) (q (q (q (q (w 0x14a42cb4a0d86be 0x75444e8c268b2f 0xd7c0b2806b02d2 0xadc114835506ba) (w 0x1b241fd88fe913b 0x240448885971206 0x281615b8a048b2f 0x132c535844f0871)) (q (w 0x2641fd85210a3e 0x2424515c8ff142b 0x11040488d86948b 0x1f4c5c186390a4e) (w 0x29264f68b730e02 0x241c47e8a451206 0x167437e87e510f6 0x15442a80eb0196))) (q (q (w 0x291648388fd1bf2 0x59441885911205 0x4545228a6182ba 0x3ac40584eb10fa) (w 0x2c544814a4590aa 0x21344808d5311fe 0xad408780d101aa 0x242c42a8a450016)) (q (w 0x2643a64a459016 0x23fc21d8b8903fe 0x1f9431487011666 0x13ac485859d0dfa) (w 0x291443e80cb1016 0x20c423689028e9b 0x298e0ae8165148b 0x240c0b185f91099)))) (q (q (q (w 0x240447f88551aa6 0x1d3400582b512a6 0xd84418474d9016 0x28142cbc5971523) (w 0x434082887d14c2 0x11043994a6181d6 0x1c0458586390816 0x156c3e689ed16e6)) (q (w 0x23fc34d85f9121a 0x24042cb80f901fa 0x242c43d890711fa 0x2a422cbc0551222) (w 0x241c47e8a9188da 0x5fc09d4aa190f6 0xfec527851f1386 0xca402388ff02ff))) (q (q (w 0x165c5508903141a 0x1f94530890910fa 0x2444485859d0dfa 0x215453087690e06) (w 0x23f453145978196 0x2912531c87b120e 0x298c43e816302b2 0x29843b489110b2e)) (q (w 0x215443d890711fa 0x5143f245978196 0x2a4448141458196 0x244443d890711fa) (w 0x312c0c78bc0948b 0x11d45068329008e 0x21f43b48145148a 0x2404381810d099e))))))) (q (q (q (q (q (q (w 0x21542cb84d709ba 0x1d3448589090196 0xc5c3eb41458046 0x165e2ce871f0dfa) (w 0x24ca3a6c00b1409 0xc5c4dc4a0587f6 0x165c40d87f310ca 0x26e6366818a8b2f)) (q (w 0x200440b8a491041 0x32a522c813101a 0x5160a28a4998aa 0x1ff4409846d1041) (w 0x205c400880d0ffe 0x255423689849003 0x247c4b688651082 0x2344dc446d912e))) (q (q (w 0x9b448d87d71446 0x293c1ce491b89d6 0x1345e049b98752 0x1365068a6b0652) (w 0x216a511c10d191d 0xd844224a619b16 0xc5c650886894c7 0x514011890f103e)) (q (w 0x2a861fd89369523 0x21a46a88aab8d92 0x3ac08687eb0e9a 0x2afe0058023121e) (w 0x2aaa564c3610071 0x5fc49b4aab8016 0x2aac17c81ff0016 0x25dc50683290ed2)))) (q (q (q (w 0x2afc3b488691592 0x5fe0a280cb1522 0x18dc28f85cd0cf9 0xaac52d8523140e) (w 0x17ac1bc42ab862e 0xaac381881e8b9b 0x21341aa87eb06c2 0x5fc3b582b512a6)) (q (w 0x5fe0a28023121e 0x16444d8810d0fd5 0x256401c876901d6 0x5740b28869108a) (w 0x1da46b240398196 0x1dac068816302b2 0x514065817f0072 0x23fc29186e28073))) (q (q (w 0x5fe481814596e6 0xc5c40b880d1bf1 0x28ac48142ab8e3e 0x13ac37e87e51716) (w 0x238c40588550b3a 0x17ae07589091216 0xc5c30d8a450ffd 0x2552155c71f0556)) (q (w 0x1b8e47988651716 0x374c4af8b8b0ffd 0xaae37182ab09d6 0xc5c40c8a15101d) (w 0x1bf607585970e3e 0x1ffc48d8a151bad 0x1c0e07584eb1032 0x1bf44b78a151265))))) (q (q (q (q (w 0x17ac15587030b2e 0xe40658023022a 0xaae07580550016 0x238c42a8b8b02fd) (w 0x148c3b2417f89ba 0x165e290851f08ba 0x4343ca8c5502fd 0x32c01180eb0556)) (q (w 0x11046d5417f8072 0x15542a8869b0557 0x339a076c4eb01da 0x20c40c7807d06de) (w 0x15542a8843b0a52 0x30c12a8b928bd7 0x139c2798db3135a 0x202c2f584dd09c6))) (q (q (w 0x285c042809101da 0x1d8c53887790fca 0x28243e783191b12 0x240c0ab8b8b13ae) (w 0x21ec48588e310aa 0x15406588fd120e 0xe401182df1492 0x11d44dc88fe8633)) (q (w 0x13743ca84cf09a6 0x2924484814509ae 0xe4011817f0632 0x35a4155855482ff) (w 0xc362810309ba 0x24404780ed0d36 0x36243b18a71142e 0x55c5c589d71412)))) (q (q (q (w 0xfe4077890c81db 0x37e4291851f07c6 0x1d8c48388fd0aa2 0x3be3e68b0b13ae) (w 0x1e54405810d1501 0xaae26b84dd09d6 0x240c15580ef11fd 0x32c16f885501da)) (q (w 0x238c43d890711fa 0x242c011887d017a 0x36740bf80390046 0x31bc48640ef8196) (w 0x10ec47f85f90872 0x241c47e87011bf2 0x5fe3e787790b3a 0x153430785bf1179))) (q (q (w 0x138c2ce85110a1a 0x11ec21942ab89ce 0x11742c082ab1206 0x43426984cf073e) (w 0x137427587951016 0x1d5c3bc817f09ae 0x275c50487cf0f32 0x242c2ce890711fa)) (q (w 0x504039806b0016 0x23f407688548633 0x3b605e887b120e 0x27bc5c681431219) (w 0x148c47f80ed1206 0x241c47e8b731bf2 0x3b63e68b0b01b2 0x135c26e84cf0f29)))))) (q (q (q (q (q (w 0x34406c80ed0287 0x32c16f831910fa 0x3bc6ce890b11c6 0x3b601c80cb0046) (w 0x3be5c481ff0169 0xc660688a231005 0xd2a1fcc4bf0f29 0x55c36f86a71b96)) (q (w 0x24dc2fc854d91ee 0x34222dfc0cb12b2 0x1e242f5c1891af2 0x16fc550851f0a72) (w 0x32c5048a7110d2 0xe447b8023121e 0x17ac43445bf81da 0x243c0658a0914e2))) (q (q (w 0x8c2df814111ee 0x327a2dfc03901da 0x1c0432d863d077a 0x11746d981430b46) (w 0xfac0f885110a4a 0x36242a687b50b7a 0x3ac048808f0392 0x21a45c58b9102ae)) (q (w 0x25d4491889f12b2 0x275c3dd80bd11ee 0x1de4504875714e2 0x372c68343eb8f9e) (w 0x263c49b85f91312 0x147c28e83e30902 0x50a2a6cb730a46 0x26c43f58a2308fa)))) (q (q (q (w 0x8c1f5854d09ba 0x12f408143eb8ed6 0x18f42c083170c3a 0x168c1de89eb0cb6) (w 0x1d0c3628447071a 0x72434780030f6a 0x6240468091011e 0x1de420788691706)) (q (w 0x2dcc3dd8a710e9e 0x275c50487cf0e02 0x50405e8923113e 0xfac06880d90286) (w 0x32c16f85bf0ed6 0x260c01c8023121e 0x180447f400381da 0x25c3e987da8073))) (q (q (w 0x3ac177825f010a 0x11045fd8d66812f 0x360c4408915106a 0x275c3dd870116e6) (w 0x7544d689f281db 0x134c17c839f0386 0x3b426b84dd1252 0x25c1bb82fd0622)) (q (w 0x9e438d87790c02 0x1f244eb87cf04c2 0xd741af80390452 0x8c114835506c2) (w 0x14943598a78812f 0x2dcc50880950882 0x3b64eb87630e02 0x117426982ab0649))))) (q (q (q (q (w 0x135c26e81430f2a 0x3ac00c8d8901da 0x23f45c58a1702ae 0x275c3cc88e3120e) (w 0x1de4504875714e2 0x1eac61643258f9e 0x43403c838d89a6 0x137427587951016)) (q (w 0xc94481814509ae 0x242c42a87cf0ef2 0x51602a800b1212 0x126c3998bfb0f91) (w 0x267431489ed0622 0x1f3c3bc859d1336 0xfae4eb87bb1b06 0x285c07680190dc5))) (q (q (w 0x247c479886512aa 0x360c21e844107d6 0x275c3dd870116e6 0x1ffa076ca0914e2) (w 0x1536075810d1bfa 0x1ffc6e989b312bd 0xbe22d1c0eb021a 0x16fe4d681c31856)) (q (w 0x29e434780c30691 0x285c0ab80191b12 0x23cc43289550dc6 0x16fc44b891f12da) (w 0x1e542d184d3073e 0x137427584e309ce 0x15401180ed09ae 0x282453889d70e36)))) (q (q (q (w 0x1f3c3bc86df0d4e 0xfac502851e81db 0x2dcc21e84410a46 0x156c5bf45eb8e02) (w 0x117423d881d1042 0x147c28e83e307fe 0x1ffc6e985391706 0x29c4075810d0a9a)) (q (w 0x1f343d38b0b1412 0x134c1cf85be8c3b 0x1de44eb871b0c3a 0x1e5427584d70f9e) (w 0x24ca31ec02309ba 0x50c26984751372 0x18f44b789ab021a 0x17ac26b84dd0f2a))) (q (q (w 0x934011814501da 0x16fa04bc003012e 0x275c3e7871b0ef2 0x10f422083ea81db) (w 0x319a0a2c70116e6 0x255a1f5c0eb1706 0xaac2fd8b4b0e42 0x26b45d181c30ad6)) (q (w 0x133c269845d073e 0x137427583eb1a3e 0x1de44cd814509ae 0x28243e787990eae) (w 0x24ca155c59d13ae 0x5b415585bf8c02 0x504126802302ca 0x1e5423d838c8557))))))))) (q (q (q (q (q (q (q (q (w 0x5fc26b84dd0286 0x2e0c481877901d6 0x242c42a83250f9e 0x3b20bfc0550016) (w 0x1e541f584d3073e 0x51426b84dd09d6 0x8c155817f0b7e 0x1cc0a08003049a)) (q (w 0x18c204bc09700d6 0xbf465540ed88ee 0xd741af8377001e 0x20444a182b51446) (w 0xc746ac417f9476 0x13ac0bf837705fa 0x1c6c01c814509ba 0x194a0bfc02313ae))) (q (q (w 0x2dcc38d82730882 0x9ce4eb87c90e02 0x26ac4a283291959 0x21040f5827309ba) (w 0xd741b0835f19ae 0x25bc3ae82b506aa 0x225c48f896d1216 0x27620bfc02302fe)) (q (w 0x31ec0a184d30f56 0x25ec4014273821e 0x13ac3ca82730557 0xe40a284d709ba) (w 0x9ce2df87cf0ef2 0x25c001802302fe 0x6cc08e833e82ff 0xaae1558d59035e)))) (q (q (q (w 0x137427583191505 0xc6643e875d028a 0x2dcc18ecdb71205 0x40a0a2c145064b) (w 0x2e0c53c80190d82 0x20dc42d8d891806 0x2824538893d1282 0x138c27384cf0207)) (q (w 0x51426b84dd09d6 0x16743e787791336 0x36b44a2414585be 0xe345db84ce871b) (w 0x5144aa88410a52 0x2f40a0816302b2 0x25c18c80d901a2 0x25c139817f0046))) (q (q (w 0x147204bc0230006 0x21467c41458a72 0xbf4130825f05f2 0x28340ea8ca10f92) (w 0x110c04a417f8452 0x1a6c34a87330d6e 0x33ba04ac01901f2 0x2ca139c9d70e36)) (q (w 0x180449b43198092 0xe04b8003071b 0x25e0d680191b45 0x8c4898d9d1321) (w 0x23a22dfc003118a 0x11c2001c5bf0006 0x272c28645bf818a 0x3ac504875716e6))))) (q (q (q (q (w 0x9b44d745eb9706 0x194e0688b448c7b 0xa359c8931565 0x127c64946b795ba) (w 0x20d2360c4890726 0x2dcc362c5290be6 0x1b8e0658a6109ba 0x1bf64808b851061)) (q (w 0x1c0e294883f02fd 0x2dcc26e894302fd 0x8c37186fd0e06 0x68c313417f8e9a) (w 0x1ccc34d86e38342 0x45c07e80f90742 0x5fa37ec467077e 0x5fe35b800306c2))) (q (q (w 0x1c8600185f31255 0x13fc423417f82fe 0x135c27581491002 0x2ad43628b730bd6) (w 0x1f3c2368d4f0ef2 0x1c0c418446d8196 0x13fc42146c58a52 0x5243fe8841108e)) (q (w 0x2dcc2f584d709d6 0x1f3c3bc8ab50d8a 0x8c2f7846d0bde 0xd840bf86b70006) (w 0x11e02380b482ff 0x17cc0758de11705 0xd541b082290ed2 0x1adc001817f056e)))) (q (q (q (w 0x36b451d417f8e42 0xad4426445988b2 0xaaa22cc45908db 0x119c62e44ff92a6) (w 0x13fc1b084588bd7 0xc2f7817f0046 0x24444f4890c82ff 0x17d40bf44599216)) (q (w 0xefc49c417f8006 0x1ade2f9843301d6 0x285a362c6fd10b1 0x2c35b47039b2a) (w 0x1e5426e8a090e9e 0x1d96001817f0046 0x17cc47f8273101d 0x8c2198273821a))) (q (q (w 0x1d943d5c00b0006 0x1b04071476582fe 0x1ff62f780028d83 0x1d94400c5f50005) (w 0x6845c988768ecb 0x9ac50e41a1833e 0x111c48588f31302 0x68422f83a3003a)) (q (w 0xef428286dd0e8a 0x1e543d784c1097e 0x24342a488548343 0x2484381886688bf) (w 0xa5c473879f1136 0x186c0058d010be6 0x26ec6c18a7105a2 0x1e5426e8a090f9e)))))) (q (q (q (q (q (w 0x17cc49945058196 0x141601185050dbb 0xc381c5f311cd 0xa5c3cf89348e8b) (w 0x1d1413985f31686 0x8c0bf80cb0006 0x5fc00187650a0a 0x9ce3fe80030bea)) (q (w 0x43c3ee85f301c5 0x1b141f388588a0b 0x17cc49c8467126a 0x360c3e78ab50eae) (w 0x154429385250f76 0x16e43ca89d70ec6 0x5fc0018a090e9e 0xef45fc46c58046))) (q (q (w 0x1b144c286a5022e 0x28243a787950b72 0x14943dd8d830aaa 0x275c3b185510a4e) (w 0xaaa352c17f0046 0xc13986a50a0a 0xa0c0a145058046 0x13ac3ca85a309a6)) (q (w 0x29c428284d709ba 0x5fe0bf80231412 0x141615c87dd0c69 0xc16885f31106) (w 0x20043fe827302fe 0x9ce2fa80ca82ff 0x8e20bfc17f0e41 0xd2c188831504c6)))) (q (q (q (w 0x86c5ef87c90f3e 0x1b7c35385ef12ae 0x9cc30d88eb12a2 0xc11cc90305be) (w 0x17bc48642738046 0x1de455a86f08d4b 0x14c48646c58ab6 0x17bc2918ab51616)) (q (w 0x24445b987cf0f9a 0x156c6c046f19216 0xa5c49989390c4e 0x1d161fd807506aa) (w 0x1d123b2c1a91099 0x11c410474588ba 0x1d143b240478ff2 0x2ad428e851f10fe))) (q (q (w 0x18145b987cf0a46 0xc2f7800302fe 0x43436287ce8e8b 0x2444480880b0d4a) (w 0x251a362c4d71216 0x1d1c605855b0bde 0xddc32b83110826 0x275c3e7871b156a)) (q (w 0x22144a589410f92 0x138c26e8501128a 0xa5c656881c8e8f 0x195c62086250ab6) (w 0x275c38d837705fa 0x26aa3b2c7cf156a 0x24e43b2896f009a 0x147c22e84a10a72))))) (q (q (q (q (w 0x17bc27584d70a42 0x185c023404d8be6 0x11d45068625160e 0x11e28e8a5d08ba) (w 0x2774627843b0c31 0x11c29185130cf6 0xddc130826b0cae 0x1a41aa82970f92)) (q (w 0x2ad4026806f00ea 0x17cc4eb87cf0e36 0x32c362874709fe 0x1d1426b84dd09d6) (w 0x17d4001817f0046 0x36c5d340478006 0x2084029881c809b 0x4341fc40539036))) (q (q (w 0x1f7421943f981d6 0x117418b805307f2 0x2dcc291851d17be 0x28243a7817f0de2) (w 0x1f3458587cf156a 0x8c02380030bde 0x43430e89aa80a7 0x1ce401182ab0866)) (q (w 0x14e42a643f989ae 0x1e54275851d0286 0xfe43ca414389ba 0x8c02984dd09d6) (w 0xc2fa817f008e 0x2134667874c808f 0x14e15b8b4f0bde 0x1dd412d826b0b19)))) (q (q (q (w 0xbd40e180ef052e 0x1b7c37b80cb05f2 0xfec47f8bdf05fa 0x3ac28f806f00d2) (w 0x28243a78795097e 0x1174011805308f6 0x25fc5ef406f8a3a 0x21f40d2c1a50352)) (q (w 0x17bc21d80eb00de 0x13743a789df097e 0x120423d87951412 0x11c029851d08ba) (w 0x1be011800302fe 0x13743ca847b0285 0x148c5048b7314e2 0x11c001805300de))) (q (q (w 0xc2fa802302fe 0x16d402583e0808f 0x210437e882480a7 0x14a42dc8847106e) (w 0xfa42e4406f8a4a 0x25434a8ac70e7e 0x62429580fd01f2 0x20e449e855b1706)) (q (w 0x25544ad895710ba 0x29c403789191112 0x1f3c55a8a090e9e 0x277c20787cd1616) (w 0x17cc360406f96e6 0x1bc259809587d6 0x2f7c18a8311062e 0xc944eb87bb1b06))))))) (q (q (q (q (q (q (w 0x1be0a0805502ba 0x2ad429283e70df9 0x1cf46c4874f0eae 0x28243e78b7308ce) (w 0x1cd438c875d1476 0x1ee444582ab0ec2 0x504001802300de 0x1be00185ef008e)) (q (w 0x8c19289f117bd 0x1bc06b80d102b2 0xaac51d406f808e 0x1d5c062850c8287) (w 0x282408185291706 0x24f448b883710b6 0x50c0ae80950207 0x11c0a0802305be))) (q (q (w 0x138c27584dd0006 0x40a04ac06f09ce 0x34406c8159099e 0x11c0a082df012a) (w 0x138c27584dd09ae 0x692037c06f09ce 0x1cf443e8b8301d6 0x8c037816302ca)) (q (w 0x1ada037c0470282 0xc3ca87210bea 0x1bc0118a090e9e 0xc2fa87aa812b) (w 0x254037804702de 0x40e2fa8432812b 0x13ac0a0815987d6 0xc023809509ba)))) (q (q (q (w 0x17d45a1409580de 0x25406b80d102df 0x2de204ac0470006 0x12fc39e845d05b6) (w 0x5fe504874f17ae 0x6963dc8d7b10f1 0x2ff40bf80eb0205 0x2540018b730a46)) (q (w 0x40e03780230f2a 0x2dcc2918bfd15bd 0xc023810301b2 0xc5c5ef4103812a) (w 0x10cc0bfc3eb11fe 0x17cc25981410046 0x1bc02386530bea 0x40e00181030bea))) (q (q (w 0x13ac3ca873902b1 0x8c08184d709ba 0x1bc00180470282 0x1be00185ef012a) (w 0x14c30c828d18c9 0x14e214839d0b6a 0x14c21d8dd713bd 0x5a40868b2f0996)) (q (w 0xd7c33b85f302de 0x57416e8679113a 0x1214155807300ce 0x1e8445080d90af2) (w 0xc01182b716da 0x14e168806f008e 0x3bc473879f1b89 0xbf406585f305f2))))) (q (q (q (q (w 0x684075845f17be 0x154033806b052e 0xb4430281a51a02 0x1bdc52f81411b12) (w 0x277c21d86df13f6 0x360c11c8b730a4a 0x137406587cf1376 0x27c46e140958f2a)) (q (w 0x34406c86330c6e 0x1e54168809501ae 0x11c00180230bea 0x4fa04ac05300de) (w 0xbe440789c303fe 0xc5c2f3817d02f6 0x1f0c5ef867d05fa 0x5fc5a180e308be))) (q (q (w 0x148c52e816b0be6 0xc065814116e6 0x11c02984b304e6 0x3be04a806f0046) (w 0xc0b78d710e05 0x13ac36f89fb0b46 0x14c0238141012a 0x14e00185f501de)) (q (w 0x1cf407584dd17ad 0x5943b485150286 0xb44023802316da 0xdc204ac06f00a6) (w 0x12fc075816f100a 0x1cc0af851b08ba 0x2dcc52f8523034a 0x302426e81410f9e)))) (q (q (q (w 0x8c001804700a6 0x32c3ca82d100de 0x18d204ac023012a 0x202a06cc0d701b2) (w 0x9845b984eb1a12 0x292c1e68619021a 0x14d45358675164e 0x6a4039851b0a46)) (q (w 0x11ec0b08cb51546 0x3640018023012a 0x11c03782d100a6 0x11e3fe80030bea) (w 0xc029c5f31275 0x43c03c406f808e 0x10842448b34812b 0x8a41aa40ef800e))) (q (q (w 0x3b632380ec8207 0x56615c847f0c69 0x5a600581650d91 0x147a09ac10f0269) (w 0x2f6a0b7c3f502ca 0x5f62af81ab1bfe 0x233a0b4c3fb02d1 0x17644f2417f876e)) (q (w 0x6960e586f88343 0x2e4041c2470105 0xeb44ca41ff8166 0x82c351862e8473) (w 0xcf455442738cde 0xe72146c1bf0372 0xb5c07442ab92ee 0x2322074c139027a)))))) (q (q (q (q (q (w 0x1064200413d963a 0x1040ab850c85af 0xc964d9875505b7 0x10466f80f1134d) (w 0x1040e586f2875b 0xf362d98c46876f 0xaf216dc2db10b1 0x378c49643eb88fe)) (q (w 0x29c03b43f98082 0x100667286a8814f 0x83620f84270419 0x117e335858b0c59) (w 0x18b4317833107d5 0x2a4a27fcbcf0cde 0x13322a6c3370dfe 0x1045b9445f88be))) (q (q (w 0x9f619a827c8abf 0x21622c6cb310c31 0x284a192c92b064a 0x282c46445a3875e) (w 0x20d22dac041027a 0x10be496892b085e 0x133c07080d30c69 0x11c406284688b73)) (q (w 0x104497883510b2 0x15446c483c3091e 0x28fc49682db0aa6 0x1f345048a8914e2) (w 0x148c238c0410e0a 0x185e2598a8f0c36 0x2a2427185bf05b5 0x1f342e78b731b12)))) (q (q (q (w 0x216429d81570776 0x24b449789311276 0xd0430d85230966 0x24ac0208617151e) (w 0xf961c883e485b7 0x6c22dfc3110d2d 0xed42ff820d014e 0x29e2138199067a)) (q (w 0x134c106c0eb0649 0xcb43278a870b16 0xdc41228241014e 0x11fc250853f05aa) (w 0xb5c105845f08ba 0x148c320866b13c6 0x29e1a082db02d6 0x943ba8cdd10b1))) (q (q (w 0xdc40cc80cb048a 0x107c213832d0bea 0x14fc14b864f059a 0x1004602862f08fe) (w 0x278c05382d11732 0xb6c1f286410416 0x1f42012c0410682 0xb44627862f08fe)) (q (w 0x9429d85ad0d3e 0x19ac67289e30682 0x1002012c2db0c82 0x17dc32083e50bde) (w 0x1a24346890e814f 0x14ec106869e859b 0x17dc627845d014e 0x19ac6728523004a))))) (q (q (q (q (w 0x24b2012c2db0c82 0x86c1a640a79b7e 0x1d644fd86a71b8a 0x1041a087050a1a) (w 0x22d41f5862c841b 0x259216bc5ff05a2 0x32c10d8ad90d0a 0x24aa16dc0410682)) (q (w 0x148c25980a708e2 0xc96012836b0c36 0x19041058dc709fd 0x961a08025064a) (w 0x11aa192cac111fd 0x210c4c483b584da 0x2ee401243eb921a 0x117e0538041125a))) (q (q (w 0x289c0cc80bb0419 0x9142fa80cb05f2 0x16341b882bd0cd2 0xb3c22e8b2f08fe) (w 0xb44543862d052e 0x13d41a085230be2 0x109420f864109e2 0x117c253853f084e)) (q (w 0xd2a05dc041004a 0x86c3b686a71aea 0x1041668550841b 0xfae10683ea884f) (w 0x1c140558bd30a19 0x1d8c3a9876d0d4e 0x117421740ab8082 0x32c2ff82d10c5a)))) (q (q (q (w 0x109c3b1875307d6 0x190449684d70176 0x104291802508be 0x210c0a6870c8177) (w 0x8360208763041a 0x36f41f5c0410aa1 0x2f9c64e420d841a 0xb5c2ff832705a2)) (q (w 0xb5e32080dd06ca 0x32a217c77105a1 0x2ec06e820d05ae 0x135c1a08523125a) (w 0x104012845f0c82 0x24c429d40bb9256 0x9422f84f10176 0x35d438688348177))) (q (q (w 0x2ac213420d8082 0x190426b892d0bde 0x1d8c6de85508157 0x3744968041041a) (w 0x24ac32084d70156 0x2ec012845f0a46 0x32c6a689088157 0x258415585fb06d6)) (q (w 0x2ac29e853b0bde 0x129c22f84f10176 0x104291802509ae 0x20d46018858804b) (w 0x1fcc0e587e08157 0x836512884c8177 0x2d2a16bc45d1769 0x155a213c1e30222)))))))) (q (q (q (q (q (q (w 0x24dc466880f1482 0x117e020892d11fe 0x30f2238c229034d 0x237227fc4a1095a) (w 0x3342286c9830396 0x12842568c5f0416 0x9601288e6895b 0x341229dc0410f9d)) (q (w 0xf0c2718a8901ee 0x2dcc3e68b831b12 0x21640a480410892 0x24bc495893b106a) (w 0x2a3c30d84b3125a 0x941b088cd0a46 0x15460208b748893 0x1126012835b0891))) (q (q (w 0x100426b83251259 0x190429185f50bfe 0x12b2192c44907ca 0xb3422f43e5894e) (w 0x2b5c64b445f925a 0xb4454387d50b66 0x135c22f44a78be2 0x32c320820b08bf)) (q (w 0xd7466c44ad8082 0x107c25384ad06be 0x14fc33d835d06be 0x94291828d07ca) (w 0x37aa146c3250892 0xccc1af83258ae6 0x13d467289e30416 0x11243208025051a)))) (q (q (q (w 0x13d42f7845e851b 0xd741af85730416 0x9429185fb0196 0x112414687670c82) (w 0xd84012835b0082 0x19e43d0428d804a 0x1ae21f2ca4d0667 0x203c1fc826d062e)) (q (w 0x2a3c47f893b126e 0x34613832907f3 0x19e41ae835f194a 0x17fc21381431162) (w 0xe6415b85230966 0x941f284ff0a7e 0xb441994143851a 0x50e14680250286))) (q (q (w 0x5640be859301c5 0x2c1e7847f020a 0xd841468143000e 0x18f40c340e3804a) (w 0x10447f8859126e 0x50e1fc88b0820b 0x32b419480090ed1 0x17ec0a1810d1b2e)) (q (w 0x148c2fb853f0732 0x17bc1af84ff056e 0xd84146802501c6 0x1a1447640e3804a) (w 0x38c1ad80248287 0x278c59782f481c7 0xadc61e835f199a 0x38c01286410e6e))))) (q (q (q (q (w 0x10432f4025851a 0x566020818681c7 0x12f20bec0410315 0x1042aa41878082) (w 0x62602081888317 0x28420c6c0410319 0x104287428d8082 0xf3e020850a8667)) (q (w 0x13021f2c0410aa5 0x10426143f98082 0x112602084be884f 0x28da22fc0410a21) (w 0x1043e944a78082 0x12ce0208aa4895b 0x294225ec04116f5 0x10423444bf8082))) (q (q (w 0x13060208a0a88d3 0x1a02261c04113b5 0x1045c944ff8082 0x143e0208b828a17) (w 0xe9a065c0410195 0x1044ef43a78082 0x154e02088aa8a23 0x31022aac04113d1)) (q (w 0x1044de458b8082 0x164e02089dc8b1b 0x13b22e7c04113d9 0x1045b844ed8082) (w 0x150602085408c2f 0x1e7a30ec0410e01 0x10469146338082 0x191e0208d068c7b)))) (q (q (q (w 0x355a2a1c0410a85 0x1046b4464f8082 0x197e0208a648ca7 0x21c2334c0411b11) (w 0x10469a467b8082 0x1a560208c388d03 0x3662351c0411aa5 0x1046ce46a98082)) (q (w 0x1ae60208d1c8d6f 0x4da362c0411bf1 0x10401541378082 0x18a602086288057) (w 0x1fb2364c0410df5 0x1046b746df8082 0x1bce0208e068de3 0x8a37dc0410f5d))) (q (q (w 0x10402340238082 0x1ace02086b2808f 0xa22cc04108b1 0x1042ee40038082) (w 0x1bf60208b8a8bbb 0x1ba2cbc0410b2d 0x3744c740418082 0x1d3c1fc406f8d12)) (q (w 0x4cc0bf88508dff 0x1c06321820a82ff 0x1dba382c21b16ed 0x5f2386c1591366) (w 0x1f40c04719811a 0x1cd62ff80ca8e43 0x3134337473997a2 0x1054309473f8642)))))) (q (q (q (q (w 0x10f43b1879907ca 0x1d1608888b6882b 0x19cc33785b118e5 0x594052825e8e8f) (w 0x1a7c2dd40a58452 0x1a7e0a381888b77 0x5f23a9ca3f0315 0x452369c08d0da6)) (q (w 0x1ca23acc0050016 0x1ca2064c4910192 0x1aba05fc49d017e 0xbe224ec7250dee) (w 0x134c33983d11776 0x1e921e8c4f5065a 0x3462357c335065e 0x2646cd476193f6))) (q (q (w 0x1dbe2f18c3e8ecb 0x142a3cfc26119c1 0xfbc3b747a18436 0x1e9613789a08edf) (w 0x1eae342806f1325 0x240a3d7cd3f1209 0x117461e47c9877e 0xad406883548f9b)) (q (w 0x1f3631b87cc8f9f 0x278a19fc2d5067d 0x45a3e8cbe718b2 0x119c22f47d38e9e) (w 0x1fb652f84488fbb 0x177a22fc75508bd 0x1e0c42f47559abe 0x24123c1c7ef12ca)))) (w 0x17cc16689670d16 0x1ff616a8cd6859b 0x400c5f905a1 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,74962256289190918019350625),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(17,136352395354240),(18,1094496220117393614),(21,869295341987176495),(28,12886335552),(31,869295894494912657),(32,9150620989088540393569),(35,74961887142613322904313953),(37,954875282531164297),(38,116010826260627),(41,16644972664),(44,981870484633411611),(55,9187568525928710422625),(60,8966144560948835467414),(65,918831641232777354),(69,4722659249284238884890),(74,73450656243292862095245459),(75,16616688715104353277841031299877453839),(77,788223404620783751),(79,62871780364736984255660168),(81,932341339932188702),(82,542274261241364605049249054859),(83,16644685953),(84,117659959230615),(85,1288142753595351054),(93,8486322008206566809616),(95,16617236399593237087901235419493253126),(100,16617236416925606785221221818539524102),(101,1425454),(102,98416425255046),(103,116560246309013),(108,133605830647955),(110,16712081601),(111,8412701700842472407194),(112,8966135548799832473746),(113,38690090862204860565749816),(116,534854175943384603354314457224),(118,133605092925618),(119,8929206034605582499975),(128,117660227911766),(129,842270998598467723),(130,72543150100197619171278870),(139,12618090910408166268998),(140,9187568539678377894089),(153,963870386016215063),(154,69521315270132644193656966),(155,1771099123350428139534),(158,9150449851754151936057),(161,102263239417914),(162,120410617389210),(165,5050894460773731803735194545209366),(172,157232243359766),(176,1094498968963571890),(180,8929210537655454359691),(181,119859250954395),(182,12885426222),(183,990912328303599755),(186,73450582456316567458594962),(187,3166841946426044148032764345832170247262806042),(188,1116992773347090489),(190,157232243326990),(191,117659959230487),(194,8929066404873044705419),(195,1540279456911474758),(196,157232243359758),(197,1585337444088873040),(198,1288046537603203086),(208,153825742750172195953045889649568328777762),(210,93696215596106098189680687),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,194620672491619),(226,11437526291494759424041),(228,122406174417886809864421391),(232,10847144907794660253702),(233,747804643539490373091471999016),(235,9187577558973266985127),(238,8633913996085943459883),(242,1053944573828915243),(243,1035923583082487942),(244,1035927981531652230),(248,12765561280205473407007),(255,515044717463179285298995609736),(261,136905573990569),(262,73450877460084016599351430),(268,544759813611972031365770264710),(272,163425616307353245215308726278),(273,2150183021712667094620374800023562),(274,10994736881380184383498),(277,8966176068551893532811),(278,71032730817081812624703643),(279,1053944579064430763),(280,1053937981860438154),(284,601708682971479263127449272524),(287,1053939631262097546),(300,8855401009271242760281),(313,616567893005251421378190950552),(317,68915892971992665942253714),(318,869290946692645017),(319,3383424),(321,599232500034174211926862971030),(322,869295344739156113),(323,8043618171433854951451),(325,1080969473349263407),(326,1585329197751664657),(328,72542670448848202592682128),(329,1080969475564880016),(330,6288294749438710112992674367979542),(336,549957784193497929607120731413282958934050),(340,1338782651207984607975840436797446),(341,1080980472493310064),(342,282270278373146871828672757766),(350,837769598330101906),(351,1089973376620331187),(352,1089971177462849682),(353,1089973376486105234),(356,123615100291544634567647238),(357,1819518574713471015),(358,13893107841),(360,15705358563),(363,972895727079022663),(365,9150638998538911440939),(389,6288294709540321106910483858055195),(396,62871558931738411075223692),(398,8043645193034236928064),(402,9187573048773214306472),(409,1558296054712582170),(413,1121530463137374361),(415,1116998273120665752),(433,111225640025575111036100625),(454,16107561072),(455,14794739153262386675778),(466,1837515931799576582),(467,103375185313602399407587400),(470,4722659247084074647577),(472,1040450275608486038),(474,34155733482339522803261469),(475,4722830383870988599310),(479,12618090910408166268950),(486,1121528812863414441),(487,1558296054712647754),(488,75264487744112170787610774),(495,7637771781922016583734),(498,1585337444088905808),(499,12765628834200420605963),(500,1486237360156401674),(501,1585337444088905816),(508,1540279456911376406),(512,9187577558973267247304),(513,599233709255209296722970951818),(517,1630361895557636173),(521,117269494144196338226946082),(522,15200693639617891115056),(528,968391031765778567),(531,1540278906820018198),(535,75264635336085756714516649),(536,121510732496924),(537,599232499111764944048062873734),(538,113648177151315388454928472),(548,1540279456911474710),(550,2089335797133173826439968242941962),(554,1085492868750647441),(555,10551974491763392094230),(556,599233709660938544266187636774),(559,1292583126337929242),(561,75264487762133718606119112),(564,1288061931101593622),(565,3579078226248617820189),(566,70729060353993773749002378),(567,12470404365078758055954),(568,842269349062525062),(569,12470512453668838203410),(588,122407096840658888262115334),(590,1072111387911986405949902807054),(595,4722659243235783917582),(598,70370824732686),(599,8486484121853924925523),(601,1771099121151404851214),(604,8412701696994047139994),(606,2066283061724846407694),(607,436899747295928368),(608,576491542320398358),(609,576527280542253112),(610,8855274904080005603375),(626,1441214007528063023),(628,33853944681719847509622818),(630,4169432588351825117201),(633,30226318708690562383929350),(637,136354006221005),(639,3473536),(642,8966153571994233585811),(643,34759975017706601956188174),(645,576493191252230170),(646,8855473083357954695207),(647,70370824765462),(648,70375254458448),(651,1878064824006098994),(667,1026942225773822109),(669,3440768),(672,66524816007216),(673,576487143736950822),(674,2028404386284037923462673126735878),(675,465523393786755840861655188370248951742470),(676,40379195047750879291899890658758221855),(677,576508583139819545),(678,1121515067424448672),(679,11437499272096421175334),(680,576511335945879578),(681,12765561280206010277917),(682,4722884455657577693222),(683,11806425149669825175577),(686,194621209395299),(687,70375254491224),(688,1121529913650503862),(689,1117027414004367540),(690,16242229475),(691,1859759),(692,599232499111769452597506064552),(697,124806650757288),(709,576524531696156754),(710,36574175471427282584936465),(711,9187518998431128805529),(712,38689205305894379926560790),(713,70375254491216),(715,542278793643060787966204633110),(716,981897980946931739),(721,8412683683695116361863),(723,175929444278319),(724,7627077366491404415415201427030088),(725,13282196226605859799080),(730,614076294640189578897028169750),(732,73450582442805770187129014),(733,8855486620552029077654),(735,960678044181140015910979174434),(742,4722659243236857823270),(743,544999334170386520),(744,124806113878154),(750,38690090848694061415014456),(751,1639371844329504812),(752,98967590600800),(757,111829881547431942942285874),(758,1080994218401956012),(779,10551803352778528759833),(782,66526963761232),(788,4722911480553876947000),(793,576519580135342127),(798,576514084724932637),(799,1675405039931916340),(802,1121529912375124149),(803,4722884455657577725994),(804,133605830860978),(807,1116992771736477726),(809,38689205310399632579715103),(814,113643749955257346237980728),(815,4722830383871055749134),(820,576514084724908058),(829,70372703944730),(831,29922832695026112912244742),(832,4722659242686028103697),(839,14351864145614343323654),(840,38690090808156164995727385),(841,14499438098204019736582),(842,1072082975572320985181528924174),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,1288061931101593614),(848,120410080518298),(849,4722803382067117940761),(850,132504036917312),(851,3547451),(852,544997681681326127),(854,2203913),(855,8929093428119875035250),(856,3350797),(857,576496490189807633),(859,7583834159),(860,576523978181894170),(861,3514641),(862,3547409),(863,14499591230488700059682),(864,599232500292500697545736077446),(865,118477903405421912725274630),(866,2596448045215476163395107301294146),(867,3514649),(868,10552519480646496935958),(869,3514653),(870,3383583),(871,1292596318933803034),(872,2547999),(873,1771099123350428106769),(874,16644923512),(875,73148424797396405465604246),(876,1974368),(877,14794739135668052885538),(878,16175120486),(879,86446239720610822038478870),(880,950361788171845811),(881,203417369329699),(882,9150566947541339070491),(884,134156593627341),(886,1089992620221554834),(887,1035927976296177703),(888,7600896313669523333142),(889,10552519508142810456086),(891,3547439),(892,11437526296992653131814),(893,188030850195478),(894,576510784042164246),(895,1932092624492609558),(896,1121529912375287977),(897,16174759994),(898,32341975673898374504095769),(900,3547447),(902,10552375365460568563734),(903,8634058074443668545626),(905,109412029908191688335450154),(907,1049465171377447046),(908,1288055334031769617),(910,1035947225669755014),(911,36574175471422335386845231),(912,66496823744058005491163275),(914,3547457),(915,3187015),(916,2028448957264014187361744988487686),(917,13651113095330943262770),(918,14647165200672710262850),(919,3318109),(920,14942313105852063088706),(921,15052993570294320398402),(922,1892398),(923,1121529913046163639),(924,1441278882942427201),(925,3187019),(926,80273610948638),(927,1121515066753458342),(930,972895730905047175),(931,75264524628593670587252920),(933,3383639),(934,73450730007735765633810571),(935,3514711),(937,1932114615396401232),(938,2271899769509577041454780643360774),(939,3514715),(940,117657945956491),(941,247616118703174372530829410332),(942,1035908187906162790),(944,2351232),(946,62871780292669494613074056),(947,1121529913650462902),(948,73450729886136376067539078),(949,1080944184179867760),(951,1090000316333138090),(952,75264635322574957832405161),(954,113259361722383),(955,12617969311018801094687),(956,3449191),(957,8966104026902922125513),(961,70727473542144631037624367),(963,113262181187611),(964,1080966175620202523),(965,1121523865061097589),(966,3481963),(970,117660630597718),(971,594281947880267333963476230187),(973,702614322387607579),(974,3481969),(975,11879317569),(976,4722848400468722704410),(978,11142342353119804121105),(979,3416435),(980,837768498281513018),(981,1089977221353717857),(982,86447125308448151752818735),(983,864774697312247872),(988,1053922586415644778),(990,995415378779332754),(991,864790096045736000),(992,16376365229),(993,136355885244595),(994,1288077325875011610),(995,8929206035155875651785),(996,846816880412436791966988501014),(997,8634062630277010899082),(998,1094477526070108243),(999,842273747041968275),(1000,75264598415575463251869847),(1001,15827824379233628250182),(1002,1026919683100868776),(1006,12765664862997775466522),(1007,10551947485560669921311),(1013,1117024663345430617),(1014,1896063827473743894),(1022,1026922431410167976),(1024,15436898511),(1044,73450877460088965743984778),(1045,136903694672053),(1047,8486484144393913065499),(1049,842273747645841542),(1062,8633918497494601515146),(1063,1121523865128444088),(1079,9187577556774378307793),(1082,819735405792378934),(1084,837749804301860922),(1086,864771402066083904),(1087,1053958323832209555),(1089,113259496685702),(1091,932356183070220359),(1093,981864992377716826),(1095,1089998668676251814),(1096,1117010367815032890),(1098,125903880405126),(1100,238052857880624),(1102,73450656099160081296490635),(1104,133605831123122),(1105,61479228978961233119319965065135325250),(1107,1080977169931051089),(1110,7626800087267668160892827654226016),(1114,134156727500975),(1116,6899901992032109551670),(1117,1639371844329545772),(1119,1441222253865246745),(1120,122105197422654854925770786),(1140,16644431992),(1166,131954348720240),(1170,59485062437019639940397353019881619527),(1193,69521167570066619963170950),(1199,9150566928848098377817),(1226,1094495120471548102),(1227,783705507583754289),(1228,8929061902373466005673),(1231,125359158403281),(1233,3383655),(1234,2629919),(1236,1117019159009239136),(1238,13208413754460270542886),(1240,1117024659184681049),(1241,1288079525166702614),(1242,86447346669393527331102742),(1243,1026942225236975816),(1244,68916852360328629752225946),(1247,837722313356206107),(1248,1414162721943052317),(1249,1026940026482163865),(1250,3383599),(1251,102816485294234),(1252,819754099772031030),(1254,12986944725439260139551),(1255,13872496542763753201752),(1256,8486484160886587252763),(1257,2892063),(1258,1117005963795832919),(1264,1080943081916342302),(1265,136905506881720),(1267,3481959),(1271,1058466873409683663),(1273,1035926881885814886),(1274,69520134534379144305860742),(1275,1925216),(1276,1026937277300465809),(1277,3547423),(1278,13614057440757258764296),(1279,11142297321521979711530),(1280,828762948495417479),(1281,73450730012249808406995078),(1283,8855419025868775497821),(1286,125356876300427),(1287,108205613165563492789141574),(1291,1288079525166702606),(1292,8855198355534348337206),(1293,968374537145409671),(1295,9150620988537844391975),(1296,911162559004888571988586995760),(1297,6752197464743073595478),(1298,1094477525801844870),(1300,118211527385238),(1302,10551974489564368805902),(1303,1080959577744744497),(1304,2629947),(1305,1121523864993988761),(1306,136905506832562),(1308,864741160529420315),(1309,963850593868234838),(1310,55314591967526261657600136),(1311,3514721),(1313,3449143),(1315,3416379),(1318,1974499),(1319,120410416455834),(1321,3481903),(1322,1396217593001721878),(1323,1445686270402904086),(1324,8486321992267675230262),(1325,544999332492353592),(1326,1876188),(1327,3449175),(1329,131953945608220),(1331,1414189110826254383),(1332,1040432131183337622),(1333,125359158419656),(1334,1117010367546597430),(1335,2892119),(1336,3514655),(1337,1121530462063755417),(1338,1116998272918749241),(1339,1121496924475826326),(1340,14315123807345938333762),(1341,133606032556210),(1342,16309330098),(1343,1589797059895279630),(1346,2176963526167573512214),(1347,136905506963634),(1349,136905507012824),(1350,16644964481),(1354,7969961829223346929810),(1355,70373106712624),(1356,1053905541636317214),(1357,1089999759597133854),(1358,1053905541636317280),(1359,932325396946477086),(1360,1080984320716398704),(1363,1035930179346415643),(1364,16711983288),(1366,133605831155925),(1367,131955691233424),(1368,111225640025577860217970735),(1370,3449203),(1371,1418697662014439474),(1372,1035929631336022183),(1373,914332989407846546),(1374,8486484158686758821927),(1377,102266796662930),(1378,2028404384168011861222355525255174),(1379,2170465435547780508135207559380998),(1381,13208332681418425950255),(1382,11142315338119445266446),(1383,9150639008432972570679),(1384,1630414672786972770),(1385,4722659243236857823246),(1386,1116976274834137143),(1388,9150639005139001606187),(1389,1089990971155439762),(1390,1974302),(1392,16711876789),(1394,487304290122605574901487157182466651111458),(1395,916148777717380206680179359774),(1396,4908912642396202648349303235002568),(1397,13355929156955920621615),(1398,1121502422369714342),(1399,128106997809320),(1400,864757652734271518),(1402,1026941125658230984),(1403,13651581469692323971154),(1405,79171280035855),(1406,990912328639144083),(1408,1058466323519676623),(1409,136349643120727),(1410,15839494325),(1412,1414193508872806426),(1413,3416427),(1414,11437373169657520111647),(1415,1103514963975757970),(1417,1288077325875011598),(1418,1058466323049865370),(1419,134704738697353),(1420,8855301948225745174700),(1423,972895730905194646),(1424,1094495120404332698),(1425,316949224343213723158590046230),(1426,118211594215559),(1427,8412710711340798935190),(1428,684613670324084766),(1429,936862535503896711),(1431,119861331779735),(1434,968389382498336903),(1436,1116998273120706712),(1437,7084387452663326171179),(1438,1040449725315375251),(1439,8634112159971199967296),(1441,8486326530506415587462),(1447,1094477526070542490),(1449,1085497268139327537),(1450,1117025764334338265),(1451,990912329109119178),(1453,95667175825457),(1454,1121530462131003561),(1455,1094495120471548054),(1456,129207314784410),(1457,6715398548333900587023),(1459,1117012018358452376),(1460,120410617782426),(1461,1288077324264357913),(1462,1094498968359362743),(1468,8634067138824709456076),(1470,100616656593031),(1471,7505387856700126030729720984199195),(1472,981904030141407378),(1478,120960977551507),(1479,106114214731921),(1480,10551974509357457203214),(1482,1094495120471548039),(1483,106114684551225),(1484,8486475169637500305608),(1486,8486331036855090659496),(1488,1058466873409495179),(1489,13208413754460270772294),(1492,1121529913046130869),(1493,1121502422369616022),(1494,136905506963666),(1495,235301998436383),(1496,136905507045596),(1497,94904624852840169098043423),(1501,1080992019110232231),(1502,101711335661599),(1503,1058466873409683661),(1506,986403780672577675),(1507,11437373169657520209951),(1508,62871485144761566481203340),(1509,1040450275608510671),(1510,134704335896755),(1512,1441222257086570543),(1516,163421989087055435124835434502),(1518,238052857880632),(1520,601707171482019217629267410998),(1521,1666466560019808338),(1522,1121529913046163637),(1523,9187573047676252913815),(1524,252561531298705554139634548742),(1525,1099010266179010764),(1526,8929215044004330725581),(1527,120960977551387),(1528,9187541523578440220872),(1529,1288114711418036255),(1531,1117025764334338260),(1534,1117025764669882573),(1535,1121523315305160857),(1536,8929206035155875692742),(1537,1288079523287638030),(1538,133605831139541),(1539,1085497268138287153),(1542,62871706699349633019265160),(1543,73146875099735434166681735),(1544,108206830817305543899406434),(1545,136353804386393),(1546,102266259726474),(1548,8929066404872709161106),(1549,914333540640178315),(1550,963883580156289113),(1551,8929215044004330766538),(1552,118761684885527),(1553,1666466566462398514),(1554,120960977158219),(1555,1094477526137757862),(1556,1026941125658214554),(1557,175934276632641),(1558,8929061901822569136274),(1560,1121521666105204940),(1561,1121521666105114777),(1563,1121523865061171353),(1565,75264487744095128357609640),(1567,1090000867967975594),(1570,7933036814230610911367),(1571,1121523865061089449),(1572,1121523315305275561),(1573,65288746528717261354746001),(1575,8597218685024632193230),(1576,1094498968963309715),(1577,9187573053174482428104),(1579,130306826453197),(1580,9187573048775831920855),(1581,8929061902373466046630),(1584,9150449805020680085568),(1585,75264598474123358187970760),(1589,1121528264047395029),(1592,75263159357832243644145800),(1594,1044952773643403353),(1595,112443752355270242096283730),(1596,136904567341208),(1598,1121529913046376658),(1599,918845935957803149),(1600,7121262966551994310710),(1601,102265051635847),(1602,1950129011758063633),(1603,119311374590104),(1604,120406858768467),(1605,13208386729564038815782),(1610,101167351849095),(1611,136905507012792),(1612,9187573055373639614631),(1613,75264635363083714307678375),(1614,75264635363083714307678358),(1616,53330676482079),(1618,1099011915244781735),(1620,129666223359703027364331542),(1622,968375087236792473),(1623,13651113095330339184727),(1624,8412557571359201657000),(1625,8412526040113757872262),(1626,1099011914909573335),(1627,1094477526137757831),(1628,68915671629080378624761991),(1629,153824247165813226898073070772647151149090),(1630,136903225057464),(1631,7674777890850203615367),(1632,968374535332282392),(1633,1878064824006230066),(1634,1080943078694838302),(1636,968375087236694151),(1637,11437499272096421175318),(1639,1094495120404078731),(1641,810742502202212376),(1643,1026919682631098536),(1644,113261778665640),(1645,1035941176207073319),(1648,8590467120),(1649,3506304),(1650,16711983320),(1652,1121509569329463449),(1655,1441218407722131481),(1656,828762947891437703),(1657,6510092336),(1658,1914089222441812010),(1659,117570471193471488694116358),(1662,16174989398),(1663,12282405030),(1664,8966135553199758000274),(1665,117570471175457090184601610),(1669,8590467128),(1670,112443752355270242096021554),(1673,16616688747293212372292601788047179791),(1674,3408000),(1675,70372704010266),(1676,3539072),(1680,13872496542763753201720),(1683,891425031574052344718489354278),(1685,8929061902373466046503),(1689,11806492703664235683857),(1691,960671696029278924051612762146),(1692,616566683599825468032627966121),(1693,5756032695184325312527),(1694,614061784394123961498654203919),(1696,9187577548526832779416),(1698,136903694655641),(1700,9187573047676253159636),(1706,15369650290),(1708,828762946549137542),(1710,8855419025868774957083),(1712,125356876300442),(1717,1080962878159519856),(1718,13825482817),(1727,16174923882),(1729,1693423836756484184),(1730,8043744286519219970071),(1735,986401580642427014),(1736,6863008500583537827867),(1743,1612413468081176614),(1744,824242854582894622),(1746,1117005969499889721),(1751,9003105606937009922230),(1752,105564726624314),(1756,13826007208),(1757,108203104088588605979025455),(1760,1053948423730757738),(1765,8855491099955487432747),(1773,6862837345655286128655),(1775,1121502421430018193),(1778,1089973376754573478),(1779,6789212565475876470904),(1783,1121529911771070632),(1784,75264598406561664846864536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb361668d6d11fd 0x1d52401c78f0bbd 0x32a3aac21f042e 0x8dc1a548058bea) (w 0x4f60bc813c9023 0xbaa0bcc58905a1 0x313c33545898546 0x120e5748482902f)) (q (w 0x12b240cc08d0311 0xddc4824837859a 0x1c344754839859a 0xbf468546c98d92) (w 0x71c2a1470d8cde 0x172420684e904ce 0x3454585821b15d6 0x19963328b9c90e3))) (q (q (w 0x239c43885f51161 0x17bc49a855b06be 0x22043028d0b061e 0x190449c82331266) (w 0x336416688ff0e1a 0x17c42f983cd1056 0x1de4695858290e3 0x221649c855b0a76)) (q (w 0x224e3118ab50a75 0x17bc49a835f1109 0x203c19686730b36 0x20ac66c893310e2) (w 0x23fc3868641079a 0x1c362f982cd0be2 0x3ac25d84d11251 0xbf42c084c1073e)))) (q (q (q (w 0x1de4335866f0b36 0x189c31b845d0a76 0x2ad449982a30c46 0x17c438688cd0a76) (w 0x338225dc2cd0be6 0x2de42d9841716a6 0x19dc1af8cd90a36 0x193425d88e70b7a)) (q (w 0xb3431b858b08ba 0x12ee2f9893911fe 0x22c41cf8cdb0aa9 0x24e449985f51802) (w 0x12ec49584671252 0xb3431b858b0c96 0x17cc38689390be2 0x30ac33744bb8cf2))) (q (q (w 0x23fc13f871b0976 0xaf225dc2cd0be6 0x351467480db06be 0x1904139862d0c5e) (w 0x9ce2f9870d13c6 0x9cc49c855b0975 0x17cc49985bd05a2 0x9ce2f98d7f0be2)) (q (w 0x160225dc79d09fd 0x369447f44d18742 0x138407984489057 0x2a5c3ce8a2090e3) (w 0x1d3c213488589fe 0x22c61368a969157 0x172228bc5171a29 0x338245bc19f0346))))) (q (q (q (q (w 0x42451e48bd859a 0xb3467140438086 0x233e4d28158918b 0x1c0248cc78d09fd) (w 0x1adc4804701955a 0x278c6198d409237 0x4061ad8100927b 0xa52017c02f03d1)) (q (w 0x278a0f4c6f70e12 0x40448d42959866 0x2c0433741019166 0xe5c1c9864b08c6) (w 0x36c16048b38a62 0x250e22283e49237 0x402458c68b1161 0xab2080c9290c02))) (q (q (w 0x156c68643018602 0x25be1708d269297 0x4060808cfd1291 0x18624bdc2cd1a15) (w 0x2934324497f88aa 0x1e5c26242b38566 0x1ca2262c25b04ba 0x7c4062848f00be)) (q (w 0x643ab86690aa6 0x143c6718a710312 0x164c2af83c3028e 0x154e20483e883e3) (w 0x17400c82171589 0x29c428781890696 0x192668a8a4719c6 0x1ca626c84db0e65)))) (q (q (q (w 0x137c0c58a6f077d 0x264e1b988bc8f2f 0x16fa37fc6ff19c5 0xde41bb827104ea) (w 0x10fc2218a7884e3 0x10fe2ad898284eb 0x16fe28d8abb0a39 0xd744cdc35f1ad5)) (q (w 0xbe44d0c1d5133b 0x2eac5468022934b 0x25ec48749a19342 0x269417e89a1134f) (w 0xc7c1948d6a9343 0xc8c17e89a6863f 0x26961af82d51ad6 0xb3428749ab85e6))) (q (q (w 0xd646b549af90d2 0x26ac0ea89af06ae 0x268407583550282 0x98404280a486af) (w 0x357467084ad0f96 0x189c22e8361135e 0x3ac434853b156a 0x260c2ad86011342)) (q (w 0xb344c785fb1312 0xa5c2ff835b121e 0x2961ab82b706a2 0x25dc17981d51ac1) (w 0x2941a9834f134a 0x43c088876a814b 0x9ec1a7825e86af 0xd661668d1484f7)))))) (q (q (q (q (q (w 0x17220cbc12d032d 0xc2447149199232 0x2a5c42a49a191f6 0x6bc14749a5859a) (w 0x55c47b41af8362 0xda416649ab92b2 0x26ee151850a935f 0x116a12bc26d04ad)) (q (w 0x123c239445b87aa 0x2d21fcc3f9084e 0x12e1ce804b07aa 0xd22239c21b0a85) (w 0x33dc69b448f8306 0x1514247850f0982 0xdcc1668d190d4e 0x105e20b8c0c891f))) (q (q (w 0x288a260c0450275 0x23425949bd8212 0x275e67088549397 0x217a449c55b1125) (w 0x2b9a4ecc8690d12 0xb341ac850f0f4e 0x27761af800893b7 0x24d449985eb1251)) (q (w 0x258a4efc92b1272 0x1a8c40d49e5953a 0x2554432894512c6 0x27a61af8572928b) (w 0x27ae0a0850f10b1 0x17bc06e8403059a 0x19e46a049ed8be6 0x143c0a0851d13e3)))) (q (q (q (w 0x93430188b3090e 0x19f2459c2cd1552 0x147428f8b0f0b96 0x100a2e5c35113e2) (w 0x21524f8c5fd06a2 0x28264348a058d6e 0x172c1ad89f11166 0x3ac15a82b713da)) (q (w 0x20cc088810905da 0x157c64484488b97 0x259a459c53b14be 0x27ac20149ed8d6e) (w 0x3ac15a82b70c02 0x32c2fd82cd0222 0x172e41985cb06b6 0x240c40587971201))) (q (q (w 0x166c30a826d1222 0xb340c58c7504b2 0x240c51c88548f2f 0xa2c3d6837913b6) (w 0x2bbc1038361016a 0x13f433786730c6e 0x10141c88397083a 0x17cc3cb843b0872)) (q (w 0x34644fd872513be 0x14ec55a84ff0f3a 0x1eb61668ce3147e 0x24a4047843d0a8d) (w 0x24bc4408c1d1256 0x1e5c42c84ad126e 0x28fc3d685ef0bf2 0x14ec671879d14be))))) (q (q (q (q (w 0x10f6166894509fe 0xbb455482af13b9 0x4c21e888f0b5e 0xcc2e58109004e) (w 0xbbc4198c950222 0xa5c15b80eb05da 0x17e42fe89e4887b 0x14ec55a892d0c4e)) (q (w 0x25a449f894f08ce 0x172c0888297087a 0x10f641982cd056e 0x17fc29d8ab513bd) (w 0x10f406585fb0c02 0x20cc0888297059a 0x10f61ad82b70b96 0x8c22a3c41d18fd))) (q (q (w 0x2402121c0b50486 0x28322e5c9110f92 0x1fca0dacaa9036a 0x2343fa87f91126) (w 0x3741668289106e 0x179c22986188f2f 0xf740988b17009e 0x1e5c065404f841e)) (q (w 0x19b431b804f0502 0x6d43ea85b3079a 0x3ac15782b7052e 0x2aa421e800505de) (w 0x17bc2f88add05da 0x30c46198114809f 0x256c39589568263 0x211c3958842836b)))) (q (q (q (w 0x25520dac1b50292 0x1e9c0da88410292 0x6d616683590a1e 0xa061668ce111fd) (w 0xabc1768aa904f6 0x8a412f8261056a 0x216213dc2ef087a 0x2141ad82cd095a)) (q (w 0x122213dc0eb04f6 0x9ec06544538946 0x180c2d78a0c84f7 0x4c420c8425187e) (w 0x1433c866f0cda 0x312450644199552 0x5bc5d086030262 0x19ba0b7caa9000a))) (q (q (w 0x30fa212cadb08a6 0x16dc301839d07ee 0x283432586771892 0x2aa4027843d056e) (w 0x19bc1a7827b049a 0x21a21fbc2ed0ce6 0x164449547978d6e 0x16461668835125a)) (q (w 0x215441283b510b9 0xd6c2c8886910be 0x5bc07583f709ae 0x9ec126834f0832) (w 0xad4176843d009e 0x24b20b7c361056e 0xa2c4eb427b914e 0xed60428099095a))))))) (q (q (q (q (q (q (w 0xd621fbc50f10bd 0x21ac4328a9b1986 0x140b282188833 0x132626483b88433) (w 0x132403b84230871 0x14098839107e2 0x8640da84188847 0x108c33786370cf2)) (q (w 0xd8407585f90bfa 0xa5c1a783511552 0xbb421e816f06b6 0x32a0dac2b7056a) (w 0x3ac0da80a1076a 0xb340b7804f087a 0xcb463c404f86b6 0x1a14071416f9552))) (q (q (w 0x6d63b08a1681c7 0x207a1a7c63312c9 0x21a44a489590a0e 0x1be015868900de) (w 0xed63f789971395 0xd3e015834f11d9 0x3ac17a82971a2d 0x10f63c1894e8833)) (q (w 0x50e56c82db0285 0x21a2053c0dd014d 0x1c944fd84e502b2 0x13260fe87fc85b7) (w 0x75416983691bcd 0x194417c82f5193a 0x3362283c023064e 0xc9c0ea8c9b0c9a)))) (q (q (q (w 0x14ea2c8c3690046 0x135c316845d0fda 0x1f444f186411252 0x17fc6f285fb05a2) (w 0x8c1938aa90b22 0x141e300850701d6 0xfda21ec9970879 0x217c476883b028e)) (q (w 0x11cc4b245919bbe 0x32c4768967132e 0x17e42fe8b9d0b22 0x32c0158023064e) (w 0xbbe17781c301d6 0x259c4cb84b310bd 0xdfc1228cb288e7 0x17e41a744b3850a))) (q (q (w 0x8c576834f852e 0x379a177c0cb05de 0x7ec1484591848a 0xb3c2c8462d86fe) (w 0xc9c328837f050a 0xbbc1a782f4850b 0x24b40658023064e 0x8e28380cb0056)) (q (w 0x24b2177c3650965 0xbba1a7c9370d12 0x108a177c3271552 0x16fc0b58d590132) (w 0xc9c5548115098e 0x2054382893e82d7 0x23b44b2883b10be 0x101421c808500de))))) (q (q (q (q (w 0x13f438e851d0722 0x43c06880d513f2 0x192c26b816b0016 0x75c64c8c470cf2) (w 0x76c10080cb045e 0xd941b48cb303aa 0x17e41b582ef032a 0x2bb417a8031069e)) (q (w 0xc601183271552 0x1f540118a8d059e 0xc41b483271552 0x263a037c023151a) (w 0x75c64c86370e56 0x3ac17c85fd1432 0x1c445388ab508d2 0x17e41a489890e2a))) (q (q (w 0x23dc422878910d2 0x64c14b82df126e 0xc9c0378031050a 0x188a037c023151a) (w 0x326431b896913ca 0x3ac17c85fd03ae 0x1c445388ab508d2 0x17e40a383490e2a)) (q (w 0x24b4476883b10be 0xa140c9806f0d12 0x2a341938031052e 0x10f447640318046) (w 0x35c28e89f70196 0x32645e686790586 0xbd40ea81db03ae 0xc8c0db803105f2)))) (q (q (q (w 0x65a037c0230d12 0x8043168c4706d6 0x1bc191803103aa 0x1f4438084fc821f) (w 0x16bc0dc85f905a2 0x278c1bf812d07b6 0x24b40b5cc97040e 0x1a24037810f18b6)) (q (w 0x1be19181b70046 0x6dc17c816b18b5 0x2adc533410f8646 0x156c0cb82f5052e) (w 0x311c1b58637131e 0x32c31681d71932 0x7540ed82011432 0x23dc2fc8989021e))) (q (q (w 0xc416f806f126e 0xc60118a8d0646 0x2472037ca8d0045 0x37bc2b4410f8062) (w 0xc9c1b2816b8bfa 0x1a240378031125a 0x36e2011c023021e 0x8e01880230c02)) (q (w 0x29c01540318be6 0x8c0658031125a 0xc620c850e8057 0xd6c01185f50055) (w 0xae02782f88047 0x31d46c788b31251 0xf340758b2f098e 0x24ec65b82f50b66)))))) (q (q (q (q (q (w 0x1c6c1bb8cef05fa 0xd7c66c82cd04fe 0xadc5268b6d0566 0x24b401188ff023a) (w 0x5943a6406f8be6 0x2df46568d591a02 0x3364037880f0652 0x2934159850506be)) (q (w 0xadc2fa85f10be6 0x43e16a89e880df 0x32ca0cbc0031259 0x9043e7422f86be) (w 0xace2708a5a850b 0x56466784991255 0x220448a88590eb2 0x15cc53d42ef81d6))) (q (q (w 0xadc5a782410992 0x2db2191c2d503fa 0x1f3c06a82850ba2 0xc8c17d42858016) (w 0x1da2191c2b705ea 0xc8c06c85670b2a 0xadc003828505f6 0xbd40fe810e850b)) (q (w 0x2772087c2b705f6 0x7f431782d90af2 0xc8e15b82fb05ea 0x15e417d81fd045e) (w 0xbd4087862f05b2 0x32940f3410f856e 0x6dc16e8cff116a 0x2144fc80b883cf)))) (q (q (q (w 0x4ac09784a70022 0x6bc6ac826d0d02 0x220c45086010196 0x1dac44a873d0356) (w 0xadc01182cd10fa 0x4be142811501d6 0xca46138c99032d 0x340416885730bf2)) (q (w 0xb3408a812f02ca 0x43c1af82850046 0x4be15b81e700de 0x4120cbc8cf17a1) (w 0x159c16880cb0bf2 0x2342534105859a 0xa2c3f7885f120a 0x32c301843913f2))) (q (q (w 0x19dc001889d0ba6 0x18bc39b84cb0af2 0x1ac076810516da 0x8c166815d00e6) (w 0x50415b806f01d6 0x1ce087812f06a6 0x220c30081970195 0x1cc43e876b0e7a)) (q (w 0x1bc01182cd0282 0x1ce08780eb050a 0x309c195800315f5 0x3b656985cd0386) (w 0x3b442a86d30fc9 0x132c21c89f90516 0x3b607582cd022a 0xca468086790431))))) (q (q (q (q (w 0x15e466b80ed021a 0x180c5b6862f1142 0x8ac11482d10196 0x8440d3806d00ea) (w 0xa140118073169e 0x79c037810f06be 0x1b9c0e94073856e 0x5045a7821105de)) (q (w 0x271425381590122 0xca41ba871b0d9a 0x7ac0ed8c2705fa 0x336442c888304da) (w 0x17f4065893711fe 0x79c039857b0bfe 0xadc01182cd05be 0x43c1af80eb050a))) (q (q (w 0x1f34438407380de 0x1c6c270874b14b6 0x9b419583751276 0x336442c880f1252) (w 0x8c166893711fe 0x11244a640ed85fa 0x41616d8a5b0ea2 0x2154405854b1201)) (q (w 0x241958c13020a 0x50422e86370af2 0xb444148b6d0c5e 0x32c07685f90bfa) (w 0x1415b8023059a 0x24ea076ccb705fa 0x24a431b832b0566 0x22d40b68cd9101e)))) (q (q (q (w 0xb54076824d0c02 0x32dc084811105fa 0xadc011835f00e6 0x1be08780eb00de) (w 0x240448885eb1205 0x2442039c90d1216 0xb34486890b1126 0x4162db866481db)) (q (w 0x2ff2087c53517d9 0x13744e7412f8a6a 0x65e1f6843882bb 0x11b20d3cb0f17d5) (w 0x13741f541ab82c6 0xae01582f2835f 0x9ac4c4897f0fe9 0x2c0d541d384da))) (q (q (w 0xe4c23a8c288357 0x76419482f083b7 0x14d436b41e78212 0x764195802a83fb) (w 0x8ae27280ca8433 0x9ca117c7ab0599 0x29c166427381ba 0xa160038952814f)) (q (w 0x250a09ac0070269 0x1a1402342b38d12 0xb6600389f4808f 0x105216dc3910b45) (w 0xe6c0ed42dd8d12 0x8b61f9822c83b7 0x412111c19f0445 0x1a2c39c41058b5a)))))))) (q (q (q (q (q (q (q (w 0x3261c280c885df 0x1772025c1b90095 0xb342da42f18d1a 0xca60cf8754864f) (w 0x342a0e9c26103a5 0xb341bc434f8d0e 0x1944023437586e6 0xb6e1ca82da808f)) (q (w 0x11621bcc6830c51 0xc8461d4395859a 0xf3608683d08737 0x15220e9c97303a5) (w 0xcbc00443d1859a 0xeac1ce432f866a 0x10562d782d0866b 0x10661af835d0ae5))) (q (q (w 0x1062081c1650205 0x2bc442844238b5e 0x11660a6883a887b 0x32a236c6791969) (w 0xdac41d41d583aa 0x12ce5e681d6894f 0x4c600581310e8d 0x132640980f111a1)) (q (w 0x18d2282c59910b1 0xab2283c47f0576 0xbac1748549858a 0x15a6184834e8a97) (w 0x2a1c5d8824b0fa9 0x164613c88848af3 0x259c4b589a91159 0x10f44364595951a)))) (q (q (q (w 0x168e4d088c68b33 0x237448783091321 0x219432e886c8b6b 0x7c629481f08b7f) (w 0x21a43ed830d0b19 0x2194428886d0ffe 0x92c5d8458d90be 0x21a413c87da8497)) (q (w 0x147c37685208b9b 0x174e60984488ba3 0x307c61f85e31861 0x146c28f849f00e2) (w 0x305461f407187fe 0x14d403883f30bc6 0x1e54011810080e3 0x21643bb88cc87e7))) (q (q (w 0x18411a822287ff 0x21b2111c349068e 0x5da2eec7ff062e 0x2e541f941778786) (w 0x3382314c4d709ba 0x16414345cd8b9a 0xa1e320820a80b3 0x143c316c0ff1199)) (q (w 0x197610d867a8c9b 0x199640983071205 0xc92340cd9111a1 0x173442a4683850e) (w 0x9b430945cd859a 0x91c05982928d0f 0x21b427087fe8527 0x1a2e492858089c3))))) (q (q (q (q (w 0x280a346c14d0cf5 0x14a449546cd800e 0x102420885c28da7 0x7dc0f785828813) (w 0xf2c4fe86148daf 0xb5419243cb8792 0xb564f1828719ca 0x13be23b84ef099d)) (q (w 0x23ca376cdaf0cdd 0x236a380c8f50ab6 0x1374288470594b2 0x1cde10d89fe8e57) (w 0x21f205fc3c7017d 0x16aa1e3c1070216 0x1bac11245ab8f0a 0x1bae2fc88fe844b))) (q (q (w 0xb5239ccc611209 0x16746dd42d58496 0x1d2e320893c8e8f 0x10e23a6c32d19e1) (w 0x1d4621d860715a2 0x241401182cd0315 0x322c3a8827f0ec6 0x1e3401a89e70386)) (q (w 0x24442ad82cd09fe 0x274011890d121e 0x19ac31b858a806b 0x244c01a84d7096a) (w 0x322c2aa859b0b3a 0x156c48789010386 0x13fc4f38911121a 0x1eba01ac023059a)))) (q (q (q (w 0x135c0118673065a 0x1a743db863e8cd7 0x10045ae87bf0466 0x189c31b82c7092e) (w 0x16040e384b50b16 0x1cfc335859b1916 0x5b443d89070ca2 0x242c486855b0be6)) (q (w 0x13fc4f389110bfa 0xb342fc8d150f4e 0x8c39c84d70046 0x12d61f58904838f) (w 0x172c0878beb0a46 0xbf431b82f901d6 0x17f44858379139e 0x1eec3b185f3121e))) (q (q (w 0x8c16685f904fe 0x172c0a088b2821f 0x202c42a80f316d6 0x338c3a78a711202) (w 0x1d344828023059a 0xd40e3810f1226 0x17cc4858ce30e9e 0x21f416685f90bfa)) (q (w 0x241201ac0231202 0xb54489410f8046 0x101426b86290a46 0x182c20e818b0b26) (w 0xf8c13085c7016a 0x70c0148b2b0a86 0x86c2f9890f013a 0x1d8c0b688e3121a)))))) (q (q (q (q (q (w 0x17e427f878d04fe 0x18dc0ae4029859a 0x5765d8867d1226 0x137c489874d1015) (w 0x8c16683eb035e 0x171c2ea815d0a46 0x576011890d07c6 0x5040a384b91061)) (q (w 0xa5c1e887a11206 0x10e465f803305f6 0x242c484885502ba 0x86c2f9890f0bfa) (w 0x1d8c0b688e3121a 0x13fc3c6827f0f76 0x8c166806f0bf2 0x8c037809d0052))) (q (q (w 0x240c1e888548053 0xa5c3d0814101be 0x113c21689f91142 0x5b448682d10052) (w 0x242416685f90bfa 0x43c011806f11c6 0x8c43e8901006a 0xd63d288548053)) (q (w 0x17cc0b6890f0436 0x1f9416684ff14a6 0x576011890d11c6 0x1f942f98035121d) (w 0xb3427f8a530436 0x17e40ae40358046 0x71e25d861482bb 0x1f940a0881910a9)))) (q (q (q (w 0x12b425b84b487a3 0x148c166827f0ec6 0x2154046802310aa 0xa5c313845d0a3a) (w 0x29c43f283d1109a 0xb3468a87a7118a 0x24442fe890b0ab6 0xa40ae80cb00de)) (q (w 0x8c2fc890d1202 0x8c046885487a3 0x31c07c818c896b 0x12d442a83e70552) (w 0x240c233858b058e 0x242c2ad83d100e6 0x29c43ab87a70bfa 0x1bc48888c51a2a))) (q (q (w 0x23f416682df0196 0x1f9443e801310f6 0x2404014815d0682 0x180401185f9121a) (w 0xa401188bc8053 0x1ce014860116b6 0x29ac03781a715e9 0x259c3f5861c82bb)) (q (w 0x112c5f5418d9322 0x10d44b141a788a2 0xf4613f87bb0a22 0xdc17e81df0455) (w 0x304c084803d0276 0x12a4258818d07a2 0x10ec04e81a70c6e 0xb342fe8d190e4a))))) (q (q (q (q (w 0x29ac23189f90046 0x113c2fc84510896 0x4ec215815c8277 0x112c22784510bf2) (w 0x164c2918a5c8277 0x8c166813b12c2 0x8fc121413b8876 0x69e59582f882bb)) (q (w 0x69a115c6b70195 0x7fa11fc4390066 0xbe408480270332 0x266a121c0050046) (w 0x7645ce82af0456 0x8fc1f685fd0486 0xd8404e85f30c02 0x1cc014813b05fa))) (q (q (w 0xa46858005000e 0x1c01182cd000a 0x25e4657894080e7 0x4ee2b8856b12a2) (w 0x69a121c6010195 0x219a0d3c23f005a 0x8fe432885d0bd6 0x1c0148a2f1131)) (q (w 0xb343008d19000a 0x23443442af8046 0x144465443d18fee 0x17cc157442b99c6) (w 0xbf45178a96855f 0x25ac38f8966886b 0x12c64b58815062e 0x12d668c872519dd)))) (q (q (q (w 0x25344ae86a310d9 0x140038029096a 0x1ce0398023059a 0x12c403986b7103d) (w 0x304c00280070052 0x206c18b82f080e7 0x1cc4c3898312c6 0x1400380291826)) (q (w 0xcd2039c5f30196 0x312c01b84fb0956 0xa3c0dc81fb0086 0xf408480b90526) (w 0xa2021c023013a 0xb3400280070f3e 0x8ac18f41fb8046 0x2d41248547034e))) (q (q (w 0xa4021818f03f6 0xf42f98005000e 0x10e03982af013a 0x10c21d86b70319) (w 0x1400380290be6 0x10e30085fd0196 0x1ce015835f1971 0x8c4bd418d8086)) (q (w 0xbf400280070052 0x5bc021418d831a 0x321468c4043831a 0x5ae169816a82df) (w 0x7642f982f503ae 0x424196874d03c6 0x19ba0c6c6010086 0x18045ce804302d6))))))) (q (q (q (q (q (q (w 0x2bbc42741e38bfa 0x5ac33641fb89fa 0x2e740f181fb07b6 0x6342fe86010086) (w 0x21a467b8b6a82d7 0x227c47b88bf0826 0x9b440f892312ea 0x346454b8a710e4a)) (q (w 0x4c01182cd118a 0xa40b582fd0196 0x10c1f98005000e 0x5ae0c685f30c02) (w 0x7641958df118b5 0x17f4168816b036e 0x5ae0c680430bf2 0x303a0c6c6010455))) (q (q (w 0x2ec456d41d9800e 0x78e4db83ed0836 0x30c44db841b1761 0x44459a84f11552) (w 0x5ac21d81a70e8a 0xaac22287f083f7 0x7ec07783ed073a 0x444210843b034e)) (q (w 0x17cc0b5874509e2 0x135c01182cd0a22 0xb3421a816b0e8a 0x69e2f9824d0046) (w 0x9b421d81970555 0x135c2788a970a22 0x4441d9842101de 0x17cc01182cd0e8a)))) (q (q (q (w 0x65e0b581a7013a 0x3114391843b0ea5 0xe644bb840509ca 0x26dc12541fb800a) (w 0x7ec00489f9188a 0x135c278847b0bf2 0x1d140888b350842 0xc84195819702d6)) (q (w 0x17cc01182cd05fa 0x12cc17a4197834e 0x17f40888b3505f2 0x7ee0b581a78be6) (w 0x7ea147c1971551 0x1ce0cb828f00e6 0x1c4fc81e31889 0x13c40888421166a))) (q (q (w 0x1cc4b087451862 0x34620cbc6010196 0x1fbc6428023059a 0x1cc01182cd032e) (w 0x1ce0b586010196 0xfb4004836f0639 0x69c62283210656 0x14442af80350876)) (q (w 0x180406582cd11c6 0x1d1461884d7120a 0x1400380291212 0x1cc01185f9121a) (w 0x111462287e4806b 0x3bc28883ed0876 0x17e416880350646 0x24142f9890f059a))))) (q (q (q (q (w 0x30c426b81110bfa 0xa401189090e8a 0xd6002800700e6 0x1ce1d5804507c1) (w 0xdc20b5c1111669 0x1a146e041978f82 0x11b428e41a7859a 0x11fc56141e388f6)) (q (w 0x7ee3208bad0c5e 0x25aa147c0f11365 0xa4e46988150d22 0x5f40ac808919ed) (w 0xaae1b486ae8113 0xaca117c22f12d1 0x1aaa157c26f14fe 0xdac42342d38d26))) (q (q (w 0x3c4117850f028e 0x23e401188df10d6 0x17f449c42f586b6 0x984155837e863f) (w 0x1bdc18f898513fe 0x17e44c58d190436 0x237c4618195045e 0x24e41ad88f90046)) (q (w 0x21aa155c2f51042 0x262c10d83b7011a 0x237c46189850bf2 0x24e41ad88f90046) (w 0x24e42fe82ab0ff2 0x1adc4c7422f845e 0x8bc48888c30be6 0xc4c54b422f9272)))) (q (q (q (w 0x7dc0d042ab84ce 0x1e740e386870792 0xacc146849509fe 0x1acc135844505ba) (w 0xbc20d0c27f0ec6 0x180449c41f789d6 0x784023422f845e 0xdcc4bd41e183be)) (q (w 0xb3432a8d0a85bb 0x8c47f42f586e6 0xc7e0a688308627 0x189a191c3e316fd) (w 0x1a3c396829f08ca 0x177c274878f0f22 0x7411d81f50c12 0x9742a183c100be))) (q (q (w 0x279c68c86f71916 0x103468a87a709fe 0x31da14fc55b1232 0x149c53c43358f6a) (w 0x1d9c117437f8a4a 0x5860b0822e8733 0x1a2441180dd103d 0x234a1d9c8150d0a)) (q (w 0x6221e4c8dd0d12 0x1a244a7441b96c6 0x1674149442192b2 0x25ac377896312ce) (w 0x3d446e4293951a 0x23423940f5903e 0x234c37787ef01fe 0x12b40a38dda886b)))))) (q (q (q (q (q (w 0x11962568d3b0a1e 0x3746e5868903c9 0x69a0a1c0cb0286 0xb320d3c9650d12) (w 0xb320a1c24d0286 0xd6c0a141e581ba 0xecc1664143859a 0x29e2f980a68767)) (q (w 0x11b6476868511f5 0x2eb416887710ae5 0x2b0c15f80db0c82 0x8c546835b06d2) (w 0x29c15fc2cf059a 0x11fe31a822e88e7 0x12ae47b868911d9 0x12c642286891075))) (q (q (w 0x11742ac861f08fd 0x29c434f89d88967 0x2a3225ac0a70e2a 0x5e464b44b7814e) (w 0x12ee1178179950e 0x12c425a83470546 0x12dc19c83c90956 0x29c23981430046)) (q (w 0x12d6166836b06b6 0x13966b586890bc1 0x1c54538861713b1 0x5e411782a3068e) (w 0x12c41d984e5066e 0x50c01183c90956 0xdac1ad80a708e6 0x12d4166836506d2)))) (q (q (q (w 0xf420a1c0a7151a 0x276404687ef0d12 0xecc0788a8482f3 0xfc0a384b58546) (w 0x139425584b1066e 0x8bc1b4835b06d6 0x17f416886ef150e 0x8c1e48473125a)) (q (w 0xd940a1817913b2 0x13ee05382cd096e 0x1e2419b803f0969 0xd6c1b58d6b0956) (w 0xb3401183c906d2 0x1434543822f13b2 0x1a2449b85fd05a2 0x50c239817909f6))) (q (q (w 0x29c25b83650046 0x1a244c1403f859a 0x51c4ec414392c6 0x55c367828e82f3) (w 0x29c01183c8851f 0x10bc19240a7859a 0x1392217ca870c82 0xcc427244738b6e)) (q (w 0x12d651a822e8663 0xcc616683370661 0xd6c255828f13b1 0x8c0f283c90842) (w 0x945d8428f859a 0xda42398482866f 0x13d46a28c4f18d6 0xa3c1d983391466))))) (q (q (q (q (w 0x17e41668337045e 0xa3e01f81e50bee 0xcc461886770cdd 0xa3c2bb85e50bc6) (w 0x2d82147c1e5007e 0x30c469c422d845a 0x314c2b243379552 0xcdc1c885e3045a)) (q (w 0xd9419884e51552 0x17dc0f282cd06d2 0x2762147c28f007e 0x12c44fd81790f8a) (w 0x72c2c1836b0efa 0x325c0a185590b36 0xf2401f85610ece 0xd6c25580230202))) (q (q (w 0x26bc19882cd051e 0xdac258442183ca 0x3fc1ad84ab08d2 0x4040f283c913b2) (w 0x29c41668023051e 0x276407f82eb0e0e 0x108411782a30202 0xf24147835b0956)) (q (w 0x72c166802303ca 0x79401183c90286 0x79601f85f7059a 0x79454685ef007d) (w 0x7962fd80ca807f 0x29cc1d9428f807e 0x8c3e286170202 0x188c31b89d9059a)))) (q (q (q (w 0x1c543888a71156a 0xdac25883311612 0x17fc0a1855b0546 0x8bc0d3803f0196) (w 0xda427281b9085e 0xd9425b80dd057e 0x12c40bc82cd051e 0xb341b584b701ba)) (q (w 0x374255403f814e 0x11b4166835b007e 0xfe166835b007e 0x50e3e280a78ec2) (w 0x1c240bcc03f1a31 0xa3e366822e834f 0xafe01f8ce1121d 0x88a0e3c03f038d))) (q (q (w 0x88e0f982a305fe 0x8ba166cb2910d9 0x186c161433188f6 0xac6158822e8587) (w 0x8ba1d9c62f045d 0x186c2b143c98c62 0x10be512822e8843 0xb021bdc03f06f5)) (q (w 0x186c24442c18c36 0x62e01f818a88db 0x8ba1f5c03f07d5 0xfc33044738c82) (w 0x120e01f865a88f7 0x8ba23bc477045d 0x186c243447988f2 0x122630d848a890f))))))))) (q (q (q (q (q (q (q (q (w 0x8ba240c481045d 0xfc309448b8c56 0x12c601f860e8957 0xf9225bc03f0c21) (w 0xadc11743e5807e 0x1396321822e856f 0x8ba15dc2bb045d 0xfc1bb42b98572)) (q (w 0x13ee01f861486ef 0x8ba256c03f0959 0x186c58744fd9642 0x158630d85648a4f) (w 0x8ba2afc03f0abd 0x186c5fb45639762 0x15ce30d8c008acb 0x9fa2dbcc05045d))) (q (q (w 0xfc261427f807e 0x16a601f85a88987 0x345229dc03f0a75 0xfc67145cb807e) (w 0x13fe01f84fe8bc3 0x143a285c03f0a15 0x2654117450f807e 0x183e62c822e8bcb)) (q (w 0x8ba308c61b183d 0x186c3e3461398c6 0x185e30d8b548c2b 0x8ba30fc61b17f9) (w 0x1dec117462b955a 0x46630d81188c5f 0x10ca0bac175045d 0x186c61644338c36)))) (q (q (q (w 0x144601f85108c63 0x61231acbe5045d 0x2f8411741858c36 0x155601f85548c83) (w 0x8ba2c5c03f0b15 0x22d41174643950e 0x196e5ca822e8cab 0x164a330ccb5045d)) (q (w 0x309c1174593807e 0x1a1601f86908cd7 0x8ba343cc97045d 0xfc68b40e181c2) (w 0x1e603c822e8d13 0x8ba319c03f0c65 0x2ea4117469193c6 0x18f601f863c8d57))) (q (q (w 0x150a323c03f0c8d 0xfc3274543807e 0x194e01f86528c9f 0x197a357c03f1b05) (w 0xfc334465f807e 0x19ee01f867a8cd3 0x1a8a359c03f1a65 0xfc35c46a3807e)) (q (w 0x1b1601f86c48d73 0x8ba141c61b0505 0x37c411746cd97ce 0x1bc601f86f08d9f) (w 0xe52383c61b1331 0xfc00143958c36 0x1c46628822e8007 0x165a37ec03f0df9))))) (q (q (q (q (w 0x186c0974597807e 0x3be30d80ee825f 0x102360c61b0d81 0x2541174041807e) (w 0x5a630d8168812b 0xeb206cc0d9045d 0x9411743ad807e 0xede01f83b6804b)) (q (w 0x8ba2dcc5b9045d 0xfc2a842398472 0x836106822e8aa3 0x1dba38ac03f1131) (w 0x186c201471f8c36 0x1cb601f8a968807 0x8ba24ec03f0939 0x2eb411747399a92))) (q (q (w 0x1d36545822e8e7f 0x8ba322c645045d 0xfc4dd4295852a 0x192601f86488ea3) (w 0x2f72138c03f04e1 0xfc5914753807e 0x1d8601f89188eab 0x2fb20f8c03f03e1)) (q (w 0xfc0d747678c36 0x1da601f88b2835f 0x1bfa1fbc03f07ed 0x1bc11746ff807e) (w 0x109630d842480df 0x3b2018c03f0061 0x186c60c40ed8c36 0x1dc630d8ada8edf)))) (q (q (q (w 0x8ba28bc03f0a2d 0x186c229477b94fa 0x7f630d81fc88a7 0x17423becc7d045d) (w 0x92c11745d18c36 0x193601f864c8497 0x8ba192c325045d 0x15e411746838d06)) (q (w 0x1a3601f868c8af3 0x1e822c8c03f0b21 0xfc2df4783807e 0x6d601f81b48b7f) (w 0x8ba143c287045d 0x141c11746298c52 0x1c630d80708a0f 0x8ba1e5c03f0795))) (q (q (w 0xfc15541fb83f6 0x5be01f816e8557 0x19723a5c74b045d 0x186c09d465d807e) (w 0x76630d81d88277 0x8ba16ac2d5045d 0x13bc117478f96be 0x68601f81a089df)) (q (w 0x8ba3c8c61b1235 0x186c21546ed8dda 0x78c117442b807e 0x22e01f808a83c7) (w 0xa7a117c03f0e55 0xfc232429f807e 0xd1411a8374807f 0xc1417f82e30d2e)))))) (q (q (q (q (q (w 0xf321a2c6a70e4a 0xb721e6c32d0b1e 0x264c1934465860e 0x13fc2ad8cf4864f) (w 0x253c26e895c8b1f 0x23d42aa88f28c37 0x217c4f084aa8e57 0xa74533479590d2)) (q (w 0x322a3cec1790d4e 0x6dc1cd479f8b3a 0x23cc6dd88c6836f 0x110465d439b91ea) (w 0x1eae291855e8f43 0x1eb60bc87251071 0x1ebe46482a301d9 0x242c4868dbb1191))) (q (q (w 0x1f1e15187828f6f 0x148c26b855f11a5 0x1f3630088cc8f93 0x179c3e7c6b711b9) (w 0x10ec5a988dc8bcf 0x198c28886b71326 0xd6c46485e70cfa 0x30c446980cb09ae)) (q (w 0x14a42af45e791ae 0x1f343e485e68cc7 0x1f4626b855e8bcf 0xd3a3eac5fd1199) (w 0x238446b89c3027a 0x187c3e747ed9192 0x179c1ad88c90fda 0x179e3e487cd0196)))) (q (q (q (w 0x1a3446e812f11a1 0x13a230fc8c70d6e 0xaac2c7830f04c6 0x17c446c82dd19e6) (w 0x236c20388730c0a 0x2332155c0cb03ba 0x22c4688141149e 0xaac46e826d08d6)) (q (w 0x135c30f84f5100e 0x179c0ee88c7105a 0x2332155c8d30196 0x2c141b882410e3e) (w 0x234c3d585e306e6 0xaae2f384d70556 0x23443d0812f11b9 0x144418885290a56))) (q (q (w 0x238416e8cf30abe 0x135c465887311aa 0x17d446e446b905a 0x33cc288830f0f42) (w 0x232c43988d505ba 0x201c416852b09ae 0x135c2af846b09ea 0xb72155c2ab11a6)) (q (w 0x235c61889c3027a 0x2d9a155c2ab06e6 0x87c2a9446b8722 0x2364382858f0b86) (w 0x29e439d84ff0f1a 0x154e2de88cb11aa 0xeec26b85110faa 0x1a362fc88cc8c3f))))) (q (q (q (q (w 0x233230fc61f11b6 0x17c4382471f9602 0x1c7c46d8beb0b86 0x12a423a8af507c6) (w 0x1754235861f073a 0x14b429588d10c2e 0x157c3c685230a52 0x231c26b88d709fe)) (q (w 0x20b4469811d0bce 0x1c1422e8c76823b 0x1ecc2fe851b00e2 0x23341c783ed0c02) (w 0x37446888dd0882 0x2ad429185290a56 0x235429d855f0a22 0x23242f384d71196))) (q (q (w 0x194441688d30556 0x235c08e8c31080e 0x1f54220855280e3 0x17542f188db0a22) (w 0x234409788dd0c2e 0x1f241f585290a56 0x13d4203827f0ec6 0x234c03888071386)) (q (w 0x135c46b85e7118e 0xbc0254071905a 0x2724640820f013e 0x159458285fd0cce) (w 0xf6c58b85ed0a8e 0x235c5f584a9073a 0x51c099850e805f 0x6ec21088511866)))) (q (q (q (w 0x2fac2548611005e 0x23343f087670bf2 0x148c46b8605051a 0x10ec416852911a2) (w 0xd6c46384d70316 0x1cd4382402f80e2 0xf8c2e385c303ba 0x1842025c5d511b6)) (q (w 0x13fc3c6804b16ae 0x37430b807106b6 0x148c01788dd0bde 0xbe416852911a2) (w 0x2374025c5f31199 0x170c3058992813f 0x17f4308870507c6 0x181446b84630726))) (q (q (w 0x13fc3c688db0ece 0xc443d0899281bb 0x17e406e88e105e2 0xbc464809f119a) (w 0x232c43988d50316 0x14ac291807109ae 0xbe416852911a2 0xbc038c27f0ec5)) (q (w 0x14ea017c8d30fa2 0x4761df80dd94be 0x5540c4805f0fb9 0x157c1de837f0d1e) (w 0x47407c80fd0c3a 0x4ce2f0875714e2 0x83e017836b1191 0x1c6c46e860d06e9))))))) (q (q (q (q (q (q (w 0x1e841ba42ab84fe 0x120c1888639013e 0x232c43988d508f6 0x27343dd871b11c2) (w 0x214413f876309ae 0x17bc382438f91a6 0x16a4248857b0b16 0x1afc34e87810e66)) (q (w 0x135c465887311aa 0xefe302827f0f76 0xefc1ba82631009 0x130c18883150556) (w 0x103c1c783c505ea 0x1d8c10789cd0abe 0x135c470827f0e36 0x12b2107c85111a6))) (q (q (w 0x50428742ab810a 0xe3e26e855e85eb 0x24b21dfc9e709fd 0x4042f98053071e) (w 0x19821c7c52305be 0xe3e526838f0cf2 0xf6e07080d90a39 0x1086261830911fd)) (q (w 0x40421084dd1259 0xf6c198893b05be 0x18dc1b485f3149a 0xe3c16f835f0f82) (w 0x16c44378618871f 0x14d41228bf107b7 0x6f41c7824b08e6 0xf6c535438f8bd2)))) (q (q (q (w 0x19e412285e9037a 0x10860a086b887b7 0x18940a0845d1851 0x32c1cd82a30d72) (w 0xb7c2cd85b10bea 0x2ad43bc8637037a 0x1f042f885ef0a76 0x11ae1c783db06be)) (q (w 0x1ebc1ba863303a5 0x1f8a0e9c2df0546 0x74c471847b82de 0x186422a85f50196) (w 0x17bc0bc872508d6 0x17c412286370c96 0x6f41ed835f0f82 0x74e1c783690bd2))) (q (q (w 0x91647185a305b9 0x2b6448681a51301 0x91415183470c66 0x32c0bc87090d4e) (w 0xda416f85f50bde 0x6961c781d306be 0x6920e9c1470d71 0x23432f41a58be2)) (q (w 0x1e144b78d0c871f 0xc1436d869d0f66 0x11ae16e83db85fe 0x8cc30288ef10ee) (w 0x120e29d8ab50ef2 0x12a60e5826715c9 0x1c02241c35f0905 0x17bc328848306be))))) (q (q (q (q (w 0x238a241c3691b62 0xd7c122451b85ba 0x120c1af88f28a57 0x120e1b482df0a56) (w 0xf6a296c82f0d71 0x67c4a885ef0e1e 0x2c241a38309029a 0xa8c119860506ee)) (q (w 0x1de40bc86a70e4a 0x120c296853b156a 0x1ae22a3c1a506de 0xda42a38903029a) (w 0x210a2a3c483034a 0x17bc18483db0ab6 0x209c418883d05ba 0x1de455a852d0a8e))) (q (q (w 0x8cc30284830a76 0x8ce0d2836906de 0x240a241ca750f59 0x11644a7431f863e) (w 0x5360a6895c88b3 0x2122119c5f10465 0x135c376414d829a 0x11cc296ca4d0abe)) (q (w 0x5322a3c24b0a46 0xc7c22c85470ad2 0xda41b781a505be 0xb720a6c3410466) (w 0x17bc32e86a5159e 0x5341b485f50196 0x116632e80ca863f 0x17bc2fa852d12ca)))) (q (q (q (w 0x92c29184730682 0x8cc16f814d063e 0xda416f852a829b 0x151c476424b829a) (w 0xb7c0a6824b06be 0x6d4428414d8466 0x4fa119c8c711a2 0xde201ec32f007a)) (q (w 0xf74266424b89ba 0x1e218fc0b31792 0x5d40b080d901a6 0x14741a8816081b3) (w 0x5d619888d701b2 0x2c9c4fd80eb02b1 0x234c1f585350eda 0x1904428865b09ae))) (q (q (w 0x235c06c833102ca 0x5d40f181410a46 0x23342fe880082eb 0x1a8c428417582ea) (w 0x201c618810111a6 0x162a0f1c8d71866 0xcd2197c4610936 0xcbc3ad873108ce)) (q (w 0x2354220868d0e0a 0x103c01781711196 0x234c26b85110abe 0x404328853b156a) (w 0xcd63ea88d71862 0x1d6c1e2c3c509a1 0x17bc0f18705065e 0x1f5446c833511ba)))))) (q (q (q (q (q (w 0x232c46a8c310202 0x103c017817111ae 0x234c26b85110abe 0xe9a0f1c53b0ef2) (w 0x78c107433588ce 0xe9e3ea870483c7 0x15641d3836f0459 0x1d6c24d84910c42)) (q (w 0x101c0b888cb11aa 0x157c28081e3005e 0x14ec55a84d711a6 0xe9c220809e874f) (w 0x27e46984d70a22 0x149455a85031145 0x157c29d87610886 0x232c46a87050a22))) (q (q (w 0x22a40ee87d511b6 0xa342f788dc874f 0x9ac1ba8723147e 0x101c1d3836b1192) (w 0x1d82135c6511152 0x236c0ee87d50e0a 0x22a40f183e307de 0x236c0ee858e874f)) (q (w 0x10a446c85d50bc6 0x10ec46683a70bfa 0x135c13587e10102 0x14f404f88d1041e) (w 0x234c0f188a9005e 0xd8446984d70a22 0x14ea040c7cd005e 0x3074496409f956a)))) (q (q (q (w 0x83e184837683c7 0x3552018c2fd0061 0x9ae0df877b0dc2 0x15d44c98c070b25) (w 0x258452e85230aee 0x6f40df81b90f7e 0xc2426e82f0874f 0xfbe08881d887bb)) (q (w 0x24c2077c11101dd 0x6e43df822b0c02 0xe9c4bb81bd037e 0x20fc0a388628373) (w 0x9ac151836b0d12 0x8c1ad88f111ae 0x9bc1c741b98372 0x6fe0b780ca837b))) (q (q (w 0x21543ed80d50146 0xd427040a38046 0x1222135c73d1b42 0x12121c7c06f02d2) (w 0xfec337842509ca 0x27e21d3c0990872 0xe7c1d3845118d6 0x297c224842709ae)) (q (w 0x6e442d845d0a76 0xe5c0988aae874f 0x121c34841318372 0x1b32098c0d50262) (w 0x4c421c83fb084a 0x112421384d7073e 0x17e4168853b14be 0x21b419683a70146))))) (q (q (q (q (w 0x1174075885f008e 0x3546d0810910b6 0x37606e84488147 0x3ac051875904d6) (w 0x28e42d80d508ba 0x216c43684dd01b9 0x28e2fe80a28263 0x7da135c5fd0801)) (q (w 0x21a4135886d0bba 0x8c42f8cc110aa 0x131c1c984a3021a 0x90a0fbc5f30146) (w 0x9ae42a886904da 0xb4434882ed0c85 0xff423685fd0006 0x7dc2f9885f07f6))) (q (q (w 0x35426387450e7a 0xc3c0d043a78146 0x1f6c2fc8867134a 0x2154425885710c2) (w 0x9ac434885f1982 0x180406580230be6 0x27e421c41a18146 0xe9c0d0826b8132)) (q (w 0x1d14265873d03ee 0x6e406a80a3098e 0x6862508bea8147 0x27e422585f90946) (w 0xaac0dc85f30872 0x3ac15541f781d6 0x23425642ab8146 0xbcc0158bcc861f)))) (q (q (q (w 0x19bc65e86731776 0xc3c3eb83170ff6 0x3ac39685fd05fa 0xa2c08684c70146) (w 0xc3c3f242f38046 0x180406582f3074f 0x7dc15585f30872 0x7de051802301d6)) (q (w 0x117a155c023074d 0x264c15542f382ae 0x18042f980cb0516 0xbcc4d9428b8046) (w 0x28c075828a8557 0x32c45883568517 0x35443e86010be6 0xbf426387450046))) (q (q (w 0x1854229840085e7 0x17f416885f30c86 0x2d4104833e86af 0x10b41ab8b391632) (w 0x26401186010be6 0x35403483fd07f6 0xa2c176810d098e 0x682034c1f705e6)) (q (w 0x22c2145c57308a6 0x24144b38815062e 0xbb6011804112d6 0x19bc339848b0209) (w 0xa2c23b839d05da 0x17cc0dc80cb0e8a 0xfec1fe86010bfa 0x43426380d507e2)))))))) (q (q (q (q (q (q (w 0x1a46ac806903ee 0x1a606a84c70e8a 0xfcc29d8a5f0ba5 0x41608a80350086) (w 0x35643b582fd1161 0x32c08280d50212 0x117407586010be6 0x41603480d50052)) (q (w 0x180406580a70dbd 0x1f417a81808213 0x143a086c109031e 0x12941c7810d00b2) (w 0x1d6407587bd090a 0x3540518069020a 0x4560dc826a821b 0x454300803f0195))) (q (q (w 0x57c350418187f6 0x28c07584790302 0xfec03480d5071e 0x143a0c0c105021a) (w 0x121c25081f797de 0xfec05180eb0302 0x1a406a8105021a 0x28e45585e080d3)) (q (w 0xe3c1f9839f08ba 0x1a426580d501d6 0x4360c78720820b 0xe7c22e80a31475) (w 0x1a42658033020a 0x1fd2034c0d501d6 0x4163f087f31b76 0x213411881bb0581)))) (q (q (q (w 0x1c643fa41818ede 0x8bc489423190ce 0x16443f7426b920a 0x9e44c9428b89ba) (w 0x9ac14587fb0583 0x17843a784490fd6 0x1374377426b8202 0x1c2422482e9143e)) (q (w 0xbf42f081790e9e 0x1294251813f0802 0x11744fc844f093e 0xf458c428b8372) (w 0x37201ec1b9027e 0x81c03940dd89ae 0x91c1ce80e70012 0x2cc05c83ed0106))) (q (q (w 0x129409489f90872 0xb40138033000a 0x91c01e40738372 0x214201ec0b30172) (w 0x113c14580df05ea 0x32c2f985fd085a 0xf2041c1b90c02 0x3ac039808301ba)) (q (w 0x9c054810108ba 0x180406a811b005a 0x2faa01ec0690be6 0x11a442440738916) (w 0x213409884dd1122 0x2fac31b87c30b2a 0x1124538827f0f76 0x40422e85e10e9e))))) (q (q (q (q (w 0x149c24584ba8107 0x144c1f680830cde 0x17e400284390a32 0x20e2fe86010be6) (w 0x5040fb813107ed 0x128c25080df0802 0x20c21689f9089e 0x654096812b031e)) (q (w 0x2a422e80eb007a 0x35408d802d0066 0x6e403485fd0be6 0x66c1ad8c82807b) (w 0x164c42f408382f6 0x14e40cd835b007e 0x10b4041851f0a46 0x20e30080cb0876))) (q (q (w 0x2fac29382950261 0x3760dc845d10be 0x137404682d50ff5 0x32c21a8769095a) (w 0x1da469e84ac81bf 0x10d406f85270cde 0x146428983ed01ba 0x4b409580830872)) (q (w 0x17e4054810101d6 0x35408d802d0066 0x17f430080cb0be6 0x682041c03d00d2) (w 0x3762438527072e 0x144c06f84d70ed1 0x32c2fe84350a32 0x9aa06fc5f30c02)))) (q (q (q (w 0x10ec22d83d70e9a 0x11741ce80df0872 0x6e423c85f30202 0x10e420f81f681bf) (w 0x17e406e80df07da 0x153414840dd8be6 0x137417487fb05fa 0x23422480bb09ae)) (q (w 0x12b43a7870916c6 0x10d406e85e102f2 0x32c2f9810108ba 0x52a06ec5fd0c02) (w 0x166c3ca82d50b82 0x71c3cc852309ae 0x4c42a185930a22 0x1f6c2228cc504fe))) (q (q (w 0x21940e5886910be 0x20c06e885110ce 0x17f42f980cb007a 0x117407585f90c02) (w 0x35408d802d0066 0x17e45f5403380d2 0x121425187bd072e 0xce2f980d50066)) (q (w 0xf64b386ef0769 0x214016817d0e79 0x42041c0d501d6 0x21d43b5875d037a) (w 0x148c2c940dd8e7a 0xf6065803d03ee 0x72c06fc59b0295 0x331443281c70ab6)))))) (q (q (q (q (q (w 0xf4428858d10d2 0x32c06e810b0462 0x10e4300843b13f2 0x17f42f08a710106) (w 0x1a406a845d01d6 0x17cc2fc8331098e 0x6e401984cb08ea 0x72c06f886c807b)) (q (w 0x21941b181c70ab6 0x217c43489e1198a 0x20e42888670fb6 0x166c2c5878b0ff5) (w 0x1fd4082855b0f3e 0x72c29d8779037a 0x37e1e8817c81bb 0x1c240e58a5501b9))) (q (q (w 0xc3c3f940dd82f2 0x3745b184ac81cf 0x20c06ec0df01ce 0x9fc2f0879914e2) (w 0x45430080cb0bfa 0x117407585f3007a 0x11d426584c700d2 0xf62fc80330662)) (q (w 0x117407580dd0195 0x20e2f08a71098e 0x16c16380c70551 0x143c2c5862716fe) (w 0x236c3828013095a 0x2ad443988cb10ea 0x31e2e58b0b0a76 0x17e42fe86010105)))) (q (q (q (w 0x17cc019833100d2 0x156c5bf87c68107 0x3763dc875d10f2 0x206c337830d143d) (w 0x189417e81cb0c6e 0xe6c1518ccb05d6 0x9c08583e10b36 0x18040c080cb01ba)) (q (w 0x1c243bc8ab51616 0x5e429d85cb018e 0x1174075808313f2 0xf8c26584c701aa) (w 0x11d41f6839d0a32 0x17e401e83fb0bfa 0x6e4019833100d2 0x8443b788528107))) (q (q (w 0x2c2c31385c90546 0x14ec2e58a99156a 0x20c428886710ca 0xf41f185190bfa) (w 0x1a406a845d0662 0x1a4201ec5f90066 0xbf4186886d084a 0x1ffc06581cb05d2)) (q (w 0x3ac39e810b0c02 0x5e438484c701aa 0xf4034885110ca 0x331427d40838066) (w 0x180408a843b0196 0x2092063c8690872 0xf3c29480dd86d6 0x10f42ce80c707c6))))) (q (q (q (q (w 0x1174321886d0b7e 0x1eec3cc82d110ba 0x21a42f0875704fe 0x72c12140c790ca) (w 0x31c06fc29705d6 0x1c2442f84cb01d6 0xf4428886502f2 0x11dc03480830bf2)) (q (w 0x37c1d940c78066 0x31c31b885101d6 0x21940bc870905a2 0x197a063c5f900d2) (w 0x28454f80cb198a 0x19c443640df810a 0xba43cf859b05fa 0x180406581cb1b76))) (q (q (w 0x20c06f80c708a6 0x131c06a80eb10d2 0x1de40bc870910ce 0x1a442888650a76) (w 0x17cc2fc8033007a 0xaac46340838bfa 0x43436440c791a2 0x17cc5f540df8dbe)) (q (w 0x12841cb80d508a6 0xf426384cb0ae6 0x152a082c5f90066 0x23404887e70176) (w 0x15430080cb16c6 0x12b438480bb8682 0x306a086c1790a1e 0x4541f8807500e6)))) (q (w 0x1d62fe810c80e7 0x20c2fc80eb00e6 0x132c08284770be6 0x26da039c0690066) (w 0x45403e818f0632 0x1f60dc89f90132 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9150666050926625734753),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(17,1581239),(18,995415378846400626),(20,7896138809285666750528),(21,1121499123901980838),(23,977381185167450166),(24,824191171227279386),(25,117661905838231),(26,136903090692231),(28,12886335552),(30,120410684907671),(31,6862891436129814568982),(32,1117019163707097185),(33,963884132261617799),(35,1035928528602734689),(37,16174727222),(38,116010826260627),(39,1121499123834839191),(41,16644972664),(44,981886983817388059),(52,116012369764503),(55,12550856818),(56,353),(57,8117517765765581955211),(58,512563700261477855322481877014),(60,8412701704137785655410),(62,4482937472762150993446152633983115),(64,119309226369078),(65,116012369502238),(68,963203791195364248658964037649),(69,292766414593671194),(74,68916852360312683276427378),(75,16616688715104353277841031299877453839),(77,788223404620783751),(79,371),(81,47834259308566),(82,1080966727188471920),(83,287),(84,117659959230615),(85,1288142753595351054),(93,3456928599947381502508704468747445687514480655),(95,136128400686889749762659555718424179056646),(99,539798078894022058797917528086),(100,2028471242300489109506482273075206),(101,1425454),(102,98416425255046),(103,116560246309013),(108,68917110632761708053446770),(110,12952256540),(111,389319585949463541228573144937806210261014),(112,8338874179505261527154),(113,4464634536726975152184),(115,8486150848330982481942),(116,534854175943384603354314457224),(118,70730646814484620961644594),(119,8043748803868984664179),(122,8855256894083166822423),(128,14362787926),(129,986391134678147211),(130,116012369502323),(132,8043712763524475510806),(135,12281708608),(138,7822351843439678726283),(139,12618090910408166268998),(140,9187460451637516640371),(142,517963990832963606),(151,1117025213437550707),(153,164715775270654772721044123433514182131743),(154,8486488680436113793171),(155,1771099123350428139534),(157,1666451723256750181),(158,1116998272919207993),(161,47832447049754),(162,120410617389210),(166,16174653495),(172,157232243359766),(174,579418808948415062281202778248),(176,1017933926738837618),(180,8080637788417044865139),(181,968389382498607239),(182,12885426222),(183,4362461201),(186,986406528108871734),(187,386577386038335467288934402468910880497690),(188,432),(190,157232243326990),(191,117659959230487),(194,6899902034917157068915),(195,1540279456911474758),(196,157232243359758),(197,193520556769360),(198,13892460609),(203,9003002005453882687644),(210,132505849405495),(211,311),(212,98416089710726),(213,8634062617631083839635),(214,14905419600110310195234),(215,1585333595798208599),(216,95117554827398),(217,99515601338502),(218,50031738740750),(219,1121528264047124661),(220,229),(222,4169428061659701960721),(223,11677474833),(224,194620672491619),(226,11437526291494759424041),(228,122406174417886809864421391),(232,10847144907794660253702),(233,517946396431867933),(234,100616656707630),(235,9187577558973266985127),(236,6863013050369096867955),(237,120410953392282),(238,8633913996085943459883),(240,824254950284402785),(241,117661569843289),(242,1925166),(243,824256599686324359),(244,1072112596985051201050039861270),(248,247617327665806401165731291165),(253,9187496480433126162546),(254,68916926165320968877293683),(255,515044717463179285298995609736),(261,136905573990569),(262,70729060313450380912541810),(263,175929981149239),(268,1121499123834757255),(272,163425616307353245215308726278),(273,52174531574135881825906638357912756270),(274,14905446625006609326090),(277,11677868097),(278,1058470171944525996),(279,66526963753040),(281,981886985562406926),(284,571997215002210520882378014834),(287,916146359718112981084990226462),(289,1695790),(290,1116998273187889210),(293,4464621029226963460152),(299,11142342363015744405542),(300,8855401009271242760281),(312,117277610963816738915106833),(313,16712081624),(314,117269494288329120636485649),(317,131955220938833),(318,869290946692645017),(319,413),(320,13825998896),(321,569516196250901509626647462003),(322,8486470650642897944723),(323,136903694557298),(326,1585329197751664657),(327,8486470661086043594866),(329,614090803521047506708350033967),(335,156548001685547136136507382776407676731426),(336,549957784193497929607120731413282958934050),(341,3357676757270472679446),(342,282270278373146871828672757766),(343,34155733486820580630077454),(344,100617462112370),(345,1585329197751697425),(347,102816619585650),(348,100617327632498),(349,102816350888050),(350,837769598330101906),(351,131954281152560),(352,7583834129),(353,837768498751094899),(356,123615100291544634567647238),(357,1819518574713471015),(358,1116976276981882910),(360,15705358563),(361,9777071615334374522886),(362,136903963377778),(363,972895727079022663),(364,8486344547653704138899),(365,118210990121095),(366,532536),(375,175937363517505),(376,4464621025927824416824),(384,18942837722587165978532398015749111814),(389,6288294709540321106910483858055195),(393,13825925184),(398,8043645193034236928064),(399,4361238062473167932601977978077324),(401,7505387883296789250697935456788507),(402,9187505468389987778674),(403,74960485185570011720581142),(404,2271899778879121177442568313651206),(407,517967839459205205),(408,120410953375858),(409,1558296054712582170),(410,846849518568709254457613541448),(411,75264487744112172197150889),(413,1121530463137374361),(418,71952335094392443547660377490425331735),(423,8120705080),(428,3408064),(442,21475369008),(443,21475369016),(444,544997684231733304),(445,175926222979120),(447,117269494288334069109948482),(454,16107561072),(458,70730646814484068185931814),(460,1121525514999611506),(461,7261682063565781206096727329161263),(466,1837515931799576582),(470,292764214429433881),(472,1040450275608486038),(475,463901001343385614),(479,359),(482,13208332681419567013961),(483,7932964726946336424000),(484,134154512908402),(485,34155438284886500071055374),(486,1121528263040491673),(487,1558296054712647754),(493,33801217360022313011377338762068873468206637219874),(494,4464621025927757307959),(495,7637771781922016583734),(498,193520556802128),(499,12765628834200420605963),(500,1486237360156401674),(501,193520556802136),(503,7932937721842857205875),(505,14362820694),(507,6442663958),(508,846853145309220564801958363154),(511,12618500788002036047954),(512,9187577558973267247304),(513,579422134970316159343226077299),(516,1630361895557537869),(517,1630361895557636173),(521,117269494144196338226946082),(522,1121524965713928361),(523,7564079388915934544008),(524,15235244200),(525,86444911500994319892078618),(528,85219869155383),(529,1121524415823896763),(533,8043744249685446623254),(535,842271545871089778),(536,121510732496924),(537,569508639874179046496250413171),(538,4868347812307017084648201017221151),(543,8855473046524315656291),(548,1540279456911474710),(550,2089335797133173826439968242941962),(554,1085492868750647441),(555,10551974491763392094230),(556,95664692748314),(559,1292583126337929242),(561,75264487762133718606119112),(562,4362526745),(564,1288061931101593622),(565,4126125166018348756271647798104110530652635170),(566,981901281160478835),(567,12470404365078758055954),(568,842269349062525062),(569,16712114290),(571,118211795902578),(572,120410819158130),(573,837748699890663471),(575,124258908258418),(576,120410684416114),(577,136352328237152),(581,134704335839346),(583,1115127105272572548936901141727481802067623942),(588,122407096840658888262115334),(590,130872972157190267312922638),(595,12952797212),(596,32702437332454480851705718958519573840384426868770),(597,1657386792527724592),(598,2080555022),(599,8486484121853924925523),(600,1657386792527921232),(601,97863179329587),(602,136903291977842),(603,1657386792527921200),(604,8412701696994047139994),(606,2066283061724846407694),(607,436899747295928368),(608,65289410679054060817121415),(609,66528238829624),(610,747788327911460538984306098190),(612,8043600154838469697559),(628,33853944681719847509622818),(630,4169432588351825117201),(631,968391028141899890),(633,30226318708690562383929350),(637,1657386792259289136),(638,986406529451376754),(639,424),(642,119860593377307),(643,1017931725836279922),(645,32438948806682),(646,8855473083357954695207),(647,2080587798),(648,6510280784),(651,63779392602162),(653,105565598990392),(667,1026942225773822109),(669,420),(672,66524816007216),(673,26391433527334),(674,2028404386284037923462673126735878),(676,282270278373169389826809610246),(679,11437499272096421175334),(680,50583642456090),(682,517972787932479526),(683,11806425149669825175577),(686,194621209395299),(687,6510313560),(688,15436898419),(689,136905037152370),(690,1117022464725647475),(691,1859759),(692,8120705079),(697,8043753311868605218931),(700,75264045004242751826755698),(708,11437499272096353927190),(709,63779392733266),(711,517973337956999210),(713,6510313552),(715,66196141802114400809312278),(716,1116998272918429726),(723,175929444278319),(725,15053083657681976754216),(730,9150666030035837517881),(731,124259244089458),(732,68312278770055771986509938),(733,8855486620552029077654),(741,416),(742,131954281414686),(743,544999334170386520),(744,8080637785666051260531),(751,1639371844329504812),(752,428),(754,986407080079966322),(757,111829881547431942942285874),(775,9187505489833484804210),(776,8117553798412569755763),(777,75264524628595319854661746),(781,1117012560395837527),(788,66195551420748845068066905),(789,124259378307186),(790,927841584635174935),(791,8080646800015688802418),(792,6863013045421294633075),(793,58827831918639),(794,1121520564580032626),(798,53332421509149),(799,1675405039931916340),(800,559615093345517799776568885302),(801,136904365719666),(802,1121515067424546930),(803,517972787932512298),(804,17780452848009533727281872568055971858),(806,927841584635174938),(807,136351656189982),(809,3579082731498989117471),(810,134152365400178),(813,986407080079450226),(814,58827831894042),(815,463901001410535438),(816,1099002568590942322),(817,53332421574685),(818,8043645190834743615543),(820,53332421484570),(821,842274297670320242),(829,3959767066),(831,29922832695026112912244742),(832,8043618185727237677083),(833,9187505488181733982322),(834,4464580488031405129753),(835,136904768422002),(836,3959832602),(837,7261360160768999016161786257309768),(838,15772074038),(839,14351864145614343323654),(841,14499438098204019736582),(842,1072082975572320985181528924174),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,1288061931101593614),(848,120410080518298),(849,436899197472727065),(851,3547451),(852,544997681681326127),(853,1121520564311597170),(854,2203913),(855,206716307021912),(856,3350797),(857,1441187618577784849),(859,7583834159),(860,63225878470682),(861,3514641),(862,3547409),(864,569518312461471699435135221875),(865,118477903405421912725274630),(866,299615948062349129859136684098),(867,3514649),(869,3514653),(871,75263971163203469512474738),(872,2547999),(873,981897974974750749),(874,16644923512),(875,1612345298024603689),(876,1974368),(878,16175120486),(879,86446239720610822038478870),(880,950361788171845811),(881,203417369329699),(882,9150566947541339070491),(884,134156593627341),(885,15772155968),(887,1035927976296177703),(888,927843788288942102),(889,10552519508142810456086),(891,3547439),(892,11437526296992653131814),(893,188030850195478),(894,50031738740758),(895,48384350666774),(896,8634112156672665083962),(897,16174759994),(898,8634112154473641828406),(899,6863017558368448749683),(900,3547447),(902,1121528812863488183),(904,1017933924591100018),(905,109412029908191688335450154),(906,29058670640),(907,1049465171377447046),(910,1035947225669755014),(914,3547457),(915,3187015),(916,123314123386405015691821122),(917,70730646787462470421659686),(918,4362534960),(919,3318109),(920,14942313105852063088706),(921,15052993570294320398402),(922,1892398),(923,91277847448039477437923375),(924,9187496482084272898162),(926,80273610948638),(927,136904365981810),(930,972895730905047175),(931,886401642377635721902182293551),(933,75264044981721456765763698),(934,136904768684146),(935,3514711),(936,517946396431958042),(937,29058670648),(938,36574286156372784414244886),(939,3514715),(941,247616118703174372530829410332),(944,58830449360938),(946,62871780292669494613074056),(948,8080367511959618904086),(949,1080944184179867760),(951,6899902032168378056819),(952,981904029939548275),(954,113259361722383),(955,12617969311018801094687),(956,3449191),(958,1121520566325100658),(961,481917599077490714),(963,113262181187611),(964,1080966175620202523),(965,1121523865061097589),(967,986407080079573106),(968,950359589014364275),(971,131945757794334),(973,702614322387607579),(974,517972784979550255),(975,108203325485551235583762470),(978,11142342353119804121105),(979,3416435),(980,837768498281513018),(983,579425458704555253046377447483),(987,7261682063566002567025611843829807),(990,995415378779332754),(991,864790096045736000),(994,1288077325875011610),(995,4243233054552609906714),(997,8634062630277010899082),(1001,15827824379233628250182),(1002,15503638582),(1007,10551947485560669921311),(1013,1117024663345430617),(1024,15436898511),(1025,1747458235386396716),(1026,1974318),(1032,1414190210337841178),(1035,75264635318065312367788238),(1036,1288055334031802385),(1045,1117005970171936825),(1062,8633918497494601515146),(1082,819735405792378934),(1084,837749804301860922),(1086,864771402066083904),(1087,1053958323832209555),(1089,113259496685702),(1091,932356183070220359),(1093,981864992377716826),(1096,1117010367815032890),(1112,62126769504303),(1115,199018785882147),(1116,6899901992032109551670),(1117,1639371844329545772),(1120,122105197422654854925770786),(1122,3506368),(1140,16644431992),(1189,921139219294373828201833463858),(1199,9150566928848098377817),(1225,532528),(1230,131953946067056),(1231,125359158403281),(1233,3383655),(1235,131954281152568),(1237,8855419042361449373723),(1238,13208413754460270542886),(1240,1117024659184681049),(1241,1288079525166702614),(1242,86447346669393527331102742),(1244,68916852360328629752225946),(1246,824242854582894678),(1247,837722313356206107),(1248,1414162721943052317),(1249,1026940026482163865),(1250,3383599),(1251,102816485294234),(1255,13872496542763753201752),(1256,8486484160886587252763),(1257,2892063),(1258,1117005963795832919),(1264,1080943081916342302),(1266,1053968764360220768),(1267,3481959),(1270,131947838316591),(1271,1058466873409683663),(1273,1035926881885814886),(1275,1925216),(1276,1026937277300465809),(1277,3547423),(1279,11142297321521979711530),(1280,828762948495417479),(1282,105560699953182),(1283,8855419025868775497821),(1284,131954280620062),(1286,125356876300427),(1287,108205613165563492789141574),(1293,968374537145409671),(1295,9150620988537844391975),(1300,118211527385238),(1302,10551974489564368805902),(1304,2629947),(1308,864741160529420315),(1309,963850593868234838),(1311,3514721),(1313,3449143),(1315,3416379),(1319,120410416455834),(1321,3481903),(1323,1445686270402904086),(1327,3449175),(1329,131953945608220),(1331,1414189110826254383),(1332,1040432131183337622),(1333,125359158419656),(1334,1117010367546597430),(1336,3514655),(1337,1121530462063755417),(1338,1116998272918749241),(1339,1121496924475826326),(1340,14315123807345938333762),(1354,7969961829223346929810),(1356,1053905541636317214),(1360,1080984320716398704),(1363,1035930179346415643),(1368,111225640025577860217970735),(1370,3449203),(1372,1035929631336022183),(1374,8486484158686758821927),(1379,2170465435547780508135207559380998),(1381,13208332681418425950255),(1382,11142315338119445266446),(1383,9150639008432972570679),(1386,1116976274834137143),(1388,9150639005139001606187),(1390,1974302),(1392,16711876789),(1397,13355929156955920621615),(1402,1026941125658230984),(1403,13651581469692323971154),(1406,990912328639144083),(1409,136349643120727),(1412,1414193508872806426),(1413,3416427),(1414,11437373169657520111647),(1417,1288077325875011598),(1418,1058466323049865370),(1423,972895730905194646),(1426,118211594215559),(1427,8412710711340798935190),(1434,968389382498336903),(1437,7084387452663326171179),(1438,1040449725315375251),(1439,8634112159971199967296),(1441,8486326530506415587462),(1454,1121530462131003561),(1457,6715398548333900587023),(1460,120410617782426),(1468,8634067138824709456076),(1470,100616656593031),(1472,981904030141407378),(1478,120960977551507),(1479,106114214731921),(1480,10551974509357457203214),(1483,106114684551225),(1484,8486475169637500305608),(1489,13208413754460270772294),(1495,235301998436383),(1497,94904624852840169098043423),(1502,101711335661599),(1503,1058466873409683661),(1506,986403780672577675),(1507,11437373169657520209951),(1509,1040450275608510671),(1510,134704335896755),(1516,163421989087055435124835434502),(1521,1666466560019808338),(1524,252561531298705554139634548742),(1525,1099010266179010764),(1529,1288114711418036255),(1535,1121523315305160857),(1537,1288079523287638030),(1544,108206830817305543899406434),(1545,136353804386393),(1552,118761684885527),(1553,1666466566462398514),(1554,120960977158219),(1556,1026941125658214554),(1560,1121521666105204940),(1561,1121521666105114777),(1563,1121523865061171353),(1570,7933036814230610911367),(1579,130306826453197),(1589,1121528264047395029),(1592,75263159357832243644145800),(1595,112443752355270242096283730),(1601,102265051635847),(1603,119311374590104),(1605,13208386729564038815782),(1616,53330676482079),(1624,8412557571359201657000),(1628,68915671629080378624761991),(1634,1080943078694838302),(1636,968375087236694151),(1637,11437499272096421175318),(1641,810742502202212376),(1643,1026919682631098536),(1644,113261778665640),(1645,1035941176207073319),(1657,6510092336),(1659,117570471193471488694116358),(1665,117570471175457090184601610),(1673,16616688747293212372292601788047179791),(1680,13872496542763753201720),(1683,891425031574052344718489354278),(1708,828762946549137542),(1717,1080962878159519856),(1727,16174923882),(1730,8043744286519219970071),(1743,1612413468081176614),(1757,108203104088588605979025455),(1765,8855491099955487432747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568089 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2086c4730801 0xd8429f83f1022a 0x20c01e80eb00e6 0xcc265810508ee) (w 0x1f4084407380d2 0x1d623b850f00b2 0x1b7c09281270ec9 0x16430080cb01be)) (q (w 0x17842878a710282 0x27e4084407d81d6 0x1d403e81b908ee 0x20c01e80eb00e6) (w 0x44c01984cb020a 0x1ce06a8069000a 0x20c01e80eb0211 0x12b4046824280eb))) (q (q (w 0xc0417440118022 0x72c3f387d705d6 0x1c2402d8b63011a 0x39c0bc850f095a) (w 0x4c08586010196 0x3ac03a83410022 0x17f4041806901aa 0x46019810500e6)) (q (w 0x234c06388b9079d 0x2394156407591a2 0xba40f48343058a 0x1d40e589ff05d6) (w 0x1bdc384814100b6 0x5e428784ad0eae 0x1d6009845d0bc2 0x122c1be8401064d)))) (q (q (q (w 0x1f61308355052e 0x1f40a0845f02b1 0x1d44aa82ab11e6 0x107420b80b504c2) (w 0xf8c20280cb0722 0x17cc622860102ba 0x3ac013802d0216 0xf4263806908ba)) (q (w 0x1cc2fe80830bf2 0x41423b801113f2 0x832008c1b90066 0x1bf40a088790c02) (w 0x3ac008888b0a1e 0x20c2fc803d01aa 0x22c2008c10500e6 0x9e43488550b32))) (q (q (w 0x1cda016c5130f79 0x258c476896704de 0x1bdc46989650fde 0x221c019c1790b26) (w 0x193c42a403d8146 0x1d60d382e880e7 0x1f60dc8c311529 0x270a041c1b90739)) (q (w 0x6e453540c78372 0x3e0dc800e81bf 0x22006c1b90019 0x6e461840098372) (w 0x4160dc846281cf 0x267a084c1b90c1d 0x6e430941138372 0x4960dc85368237))))) (q (q (q (q (w 0x2bd2093c1b91865 0x6e461441298372 0x4b60dc8cb08257 0x2c9a098c1b91971) (w 0x6e403c414b8372 0x5760dc8cd680f3 0x28320bdc1b90971 0x6e404a41818372)) (q (w 0x6860dc89b8812b 0x11520d3c1b90471 0x6e44fc41c78372 0x7de0dc81fc83d3) (w 0x1a0a0fec1b90649 0x6e42bc42078372 0x8c60dc874a841b 0x18ca06cc1b901b1))) (q (q (w 0x180449641b98546 0x9ae21182d08473 0x103c09080bf0245 0xc84098802a817f) (w 0x5cc03d41218376 0x1aec53880af0312 0x1ccc35885e100f7 0x12ac2b785d90bae)) (q (w 0x4c613783cb092a 0x7c06082d3002d 0x5f40c480b1033a 0x27ec35e869504b6) (w 0xf9409887a30dee 0x7e038826f051a 0x15c37a86bb015d 0x9bc10e81370f4a)))) (q (q (q (w 0x1ec356803a80af 0x13ec11e81f9023e 0x5f414683e50956 0x28fc3cc80af0162) (w 0x1bd44e286bb14e2 0x1ab403d403b84de 0xa341f2811f002e 0x2c45388a3f02fa)) (q (w 0x1e9410a85e10d76 0x41c4803b04b6 0x15c137801f0716 0x3fc37d4001810a) (w 0x86c3b04017922e 0x23941c383830196 0x2f2c00883b0803f 0x15e33c83c88077))) (q (q (w 0x22bc0e583bf0b0d 0xe042f8891f0bea 0xe045654071870e 0x1aa4491407b870e) (w 0x2032057c92700e2 0x247c01d84f50aae 0x1de448a801700f6 0x9fc38d853b14be)) (q (w 0x1c449188af10ae 0x22bc47e80af11fa 0x17e4490401786b6 0x180400b8915003e) (w 0x27c3134017922a 0x5c03788ca80e3 0x2484300801e80f7 0x7e03d89150bf2)))))) (q (q (q (q (q (w 0x1c203dc5310209 0x7e00f8385070e 0x14ec14b8779141d 0x264c47e401f803e) (w 0x1c600b88cb0046 0x17ec10887611241 0x98412988af04be 0x2142c381c300e2)) (q (w 0xe0429d84ad0ef2 0x247c42b83870706 0xe0448f801f01d6 0x7e00b88cb070e) (w 0x1c9417785f31245 0x232c01188fd02f2 0x5e48a801f002e 0x7e090821902b9))) (q (q (w 0x1d82038c0231199 0x2204fc5bd167e 0x9e439640af8432 0x160416b86268163) (w 0x147c5c68166823f 0x4de275855e8263 0x15220b3c0c90891 0x2c4c1758b0d00b6)) (q (w 0x5c4fd87090f8a 0x1b3c20a868682e7 0x7e631587388377 0x143446e80f505d1) (w 0x86629d88b11486 0x8ec136826709d1 0x8f6369855e8477 0x169c12fc5b505b9)))) (q (q (q (w 0xdcc137c27f0e36 0x244129817284f3 0x3fc25681790e5a 0x54400e8be882e7) (w 0x143c05184db00b6 0x5c233811d095a 0x2be09080ae82a3 0xb72090c4070105)) (q (w 0x1b440ac428b8062 0xd74004428d85ce 0x58c0b2876a8523 0x29c4128869e852b) (w 0x21a42f082bf0cf6 0x504154c84511ee 0xaae065815b02c6 0x1c163c24d1685))) (q (q (w 0x159c06580d701a2 0x25c34f42d38e22 0x29c414e823503e6 0x1a2433d89a7057e) (w 0x25d444f85e10a1e 0x5c42288f710d2 0x2f401182d3012f 0x56e0ad81630282)) (q (w 0x23740b1842111ed 0x200414742bf82b6 0xa3e06b80d102c2 0x50414781431291) (w 0xafc0ad88dd10d2 0x252459e893682b7 0x21a40a0850f01fe 0xa3e0ad802311ba))))) (q (q (q (q (w 0x143c4d382e30d11 0xaac53488dd11ee 0x35c0688141051e 0x3460ad886902c6) (w 0x38a06bc0a51099 0x148c4c889671362 0x12d440f8991061a 0x41c06983c90c6e)) (q (w 0x1204068851d00f2 0x3d412c876881a7 0x2374069894901a2 0x5c044827481c7) (w 0x80c1238d6a8113 0x2e40598c71027e 0x2243fb818f0092 0x2143c4812501ca))) (q (q (w 0x143c538843b09b2 0x17842c9855f095a 0x23dc2918975113e 0x1e22024c869024e) (w 0x3fc0244089828a 0x2da44b380e310d2 0x252424080d10a3a 0x512024c8dd01a6)) (q (w 0x6ba05cc48101a2 0x2e4422846913a6 0x34428e852312ce 0x3fc4c888f70902) (w 0x124069894910d2 0x1fac2af404991ba 0x147429184b512ce 0x12415c80d1012a)))) (q (q (q (w 0x10bc02b40498902 0x2c003851d0092 0x1a22024c48101a2 0x3440a288f70f12) (w 0x1a6202bc0db052e 0x2f1c17582cb039e 0x15a04ac01701fe 0x94c4c940b986b6)) (q (w 0x290c07f8b1305d6 0x29c448788690a76 0x52c4a440d3918a 0x2e430080cb01a6) (w 0x1c00580cd052e 0xad446e8b6915fa 0x15e06880db00ae 0x24da05cc0ff0959))) (q (q (w 0x17e449b405780ae 0x3341c6884c819b 0x15e06880570016 0x34e00582b501ad) (w 0x2f40a28789012d 0x34c011804901a2 0x21fa04bc0d1162a 0x33da069c6010bf2)) (q (w 0x21a40be818901fa 0x178453888f7113e 0x344c2a140d7802e 0x5c27f8a53159a) (w 0x94c06b841281c7 0x70c17b82fd0e5a 0x8c487886901c6 0x3544ba889f017a))))))) (q (q (q (q (q (q (w 0x372c23e894901b6 0x23dc06589890f3a 0x2f602480d30c02 0xa8c2fe843f0c4d) (w 0x172c3d380bd11ba 0x34c47b845d1312 0x25c05ec5f90092 0x237404487c6812f)) (q (w 0x262402480cb012e 0x23dc06880bd162a 0x12649b80570c02 0x2b1a02bc55b1311) (w 0x5c34c4089802e 0x2f600b869a812f 0x1cc2068c0170eb5 0x5c53c40d3802e))) (q (q (w 0x35e00b873281ab 0x1a4a06dc0170d1d 0x5c24c40e3802e 0x3d600b82c881cb) (w 0x1132083c0170441 0x5c0e44125802e 0x52e00b8d02827f 0x33da0adc0170a89)) (q (w 0x5c156418f802e 0x80e00b86c48393 0x1922110c0170651 0x5c2474247802e) (w 0x9d600b872884b3 0x2f620f8c01703e1 0x5c0bb428f802e 0xa7e00b829e82ef)))) (q (q (q (w 0x4ca155c01706fd 0x5c05f4133802e 0x32c13184a8802f 0x1ce413585590bf6) (w 0xbfc40f84f509ee 0x19ac4c188dd060e 0xbf433682010b5e 0x1d8c39289a306ee)) (q (w 0x243c25f83eb0eda 0x26741ad8a070416 0x194444f897506c2 0x1d205fc50108e6) (w 0x1d646e80cb0a1a 0xfac56a87530ed9 0x42c291807d11ba 0x1e428e8b690222))) (q (q (w 0x196c26b80490662 0xadc08882fa80fb 0x42c59a89368403 0x1f40a083ad103e) (w 0x23744b3835b121e 0x21a41988b250402 0x1dac550852080fb 0x124198807d052a)) (q (w 0x32c086827880fb 0xec1d4806f0c02 0x134c49b835b121e 0x8062da834e821b) (w 0x259c03e823d14c5 0x90a105c10d09ae 0x1bc487823d84f2 0x43426b80bf0416))))) (q (q (q (q (w 0xd6c4b3807d12b2 0x11fc1cf8d9e80fb 0xbac27a8297099a 0x16d45218779103e) (w 0x1d4286853b060e 0x243c4c186010196 0x1f400880eb06b6 0x24dc2fe806f11ba)) (q (w 0x1f6011870c80eb 0x2d0c5e682b1032d 0x1a403780050bfa 0x1804011815f0a2a) (w 0x29e053869e817f 0x43642a88e31062 0x11ea0cbc16f0fb1 0x1f6a053c197014e))) (q (q (w 0x32c08680a702de 0x4361fd86a0814f 0x8c04280a1014d 0x92403b40a180de) (w 0x2d0c15883710482 0x8c00285fd0c02 0xfec290806900de 0x1a404c80a080d3)) (q (w 0x1e0c4764069821a 0xa5c39f800312ca 0x180416880cb08fe 0x142fc85f30bfa) (w 0x1bc03480bf0282 0xfdc3cd88ec80d3 0x44219407790be 0xfec00580050a42)))) (q (q (q (w 0x26426240a180d2 0x6fc3f740a7810a 0x134c0738003120a 0x17f430085f3022a) (w 0x293c0ed80110342 0x140b48165178a 0x2fe034802307f6 0x28605f85fd0141)) (q (w 0x56442a826d19e5 0x10cc53880eb00ee 0x17cc2fe85e10552 0x32c050814102be) (w 0x1a4011800b000a 0x2322034c601017e 0x1f8203bc8e30d72 0x28646e88d30566))) (q (q (w 0x440d08a290871 0x2fe28f85210942 0x5fc1498b030b2d 0x3a63a680e9021b) (w 0x128438e871707a6 0x40428f85390a42 0xf5c07441698ba2 0x5a421c83d507b2)) (q (w 0x66c05f81010ba2 0x44250853901be 0x14290851f0bfa 0x32c03483fb0016) (w 0x10e2074c5f30c02 0x32c019843b0342 0x2c2e884a10c02 0x148c29085fd0bf2)))))) (q (q (q (q (q (w 0x1a41fd85f30a3e 0x10e2019c0e906b6 0x217a074c71d0226 0xf2089c0cb086a) (w 0x1f1407f8b130176 0x1c24050859313c2 0x17840bc8a71147e 0xcc19881010226)) (q (w 0x17cc2fc86010196 0x17f428f852308ba 0xce1fd852100d2 0xf61fd80df0a3d) (w 0xe4c08a83a90ba1 0xcc1fd800b007a 0x1d3c5368186807b 0x28c2f0802701fe))) (q (q (w 0x9e1cf810108ba 0x5a401381950219 0x13f41dc81010a42 0x3a408a87170e9a) (w 0x147c2fe801108f2 0x17cc01e84fd0a42 0xfec00580050066 0x9e30080cb00d2)) (q (w 0x135c053855f0ddd 0x17cc21b84d30ede 0x5e437b806d0016 0x147c29185fd0bf2) (w 0x9c1fd84fd0022 0x148403486010196 0x1114000403387f6 0x63f088dd11b6)))) (q (q (q (w 0x1f6c43281cb055d 0x2e201ec85110d2 0x44c01e8001010a 0x180406585f30bfa) (w 0x4040138099010a 0x147c291803300d2 0x1f8a000c5f907f6 0x20645b187f50f8e)) (q (w 0x32c2f08a710312 0x29c407f841a804f 0x36408085e1007e 0x57c0a08069004e) (w 0x17e4168800102ca 0x2322013c6010196 0x2cc0ca82611326 0xf4c0bf80ff016a))) (q (q (w 0x7a408a850f0772 0x36408080e108f2 0x5041fd800b000a 0xb44013806700d6) (w 0x1a400081650bf2 0x1d042eb83e88017 0x231c05e8aeb0ec2 0x1c1446d88dd03ba)) (q (w 0x2c2c07f80f910e6 0xd2c46340278b96 0x5e4353814103ba 0x17e4034800102ca) (w 0x1552019c6010196 0x72c05e859f074a 0x23dc47988770736 0x1ae447a403d8f8e))))) (q (q (q (q (w 0x9c01980f7007a 0x29c43bc81890032 0x2c2f0853b0a1e 0x32c0a080550a02) (w 0x5942fc85f30c02 0x214a005c0690002 0x2c43380278cba 0x50430080cb0bf2)) (q (w 0x62fe800102ca 0x1472005c0eb02f9 0xefc64540338662 0xef420780c8807b) (w 0x1563c482a8807f 0x19e34482e30a1d 0x62c00a8155002d 0x48c0ac8a2d07d6))) (q (q (w 0x3c43638a71147e 0x1d3414385ba802b 0x1a659d890c802f 0xa3a035c29f0b1d) (w 0x28c4107406d80ba 0x1b2c0bb40999612 0x157c2c98ca11326 0xb72050c149175e)) (q (w 0x83c47f40a785fa 0x24ec466827f0e36 0xccc02f828e816b 0x2ac29481490566) (w 0x238a055c881106a 0xaaa05cc90302ae 0x38c36140bb81b6 0x3860ab828a8193)))) (q (q (q (w 0x142074c3f502f5 0x14605980b7040a 0x361b7836d0019 0x1332059c4f505a9) (w 0x1a7406b40b78022 0x4562f18562821b 0x1542028c31f00a1 0x210a091c50f1842)) (q (w 0x23d40e9815586d6 0xd6c433802311b6 0x255c0f8815482d3 0x25c444d88f501b2) (w 0xd6c0b488670046 0x42c59a416985a2 0x5a42fe89348217 0x5a40a1894682d3))) (q (q (w 0x50e01188db10ce 0x219c0a1814702a9 0x1da20a1c35b11ea 0xb7448641558282) (w 0x742aa41698286 0x18c3b041778036 0x89c065406380c2 0x1d342d680de82f7)) (q (w 0xa5c259418b85aa 0x6fe17e834e832f 0x4ce5d781330fa5 0x7402d840f02cd) (w 0x12b42af874f077a 0x253c2f086ff0a1e 0x47444489510856 0x24bc440803e823b)))))))) (q (q (q (q (q (q (q (w 0x16c00e855f0a22 0x1d3c224850f095a 0xfe37f892d0bc2 0xaaa0b3c4790ef9) (w 0x45c1de83350e4e 0x17842af85110e9e 0x77601f885883a7 0x1b9a102c3e701b5)) (q (w 0x23aa0e8c1d1012e 0x253a105c2a308ce 0x88c6654227937e 0x90607f85888447) (w 0x21a2124c0490ed5 0x2154436859905e2 0x3e407e80bc84d7 0x74c0a8866904ea))) (q (q (w 0x5443ab83e682a3 0x260447981570bc2 0x219444b8955095e 0x3e407e820482a3) (w 0x229423386530556 0x186c4da886d131a 0xfcc26d84dd1122 0x226c099890c83a7)) (q (w 0x4cc4ac420592ae 0x1e7a149c90f113e 0xa4c12585cf0596 0x156c19783c501a6) (w 0x103c29d8779040a 0x772125c55f0a22 0x110428842938c5a 0x67c0ce825c852b)))) (q (q (q (w 0xaae3e288cc8553 0xd9c0c8827d19b1 0x9f626e82028323 0x236446a820311c1) (w 0xabe41582dc855b 0x62a158c1af1275 0x2f43b942b589ae 0x1abc4be42b98aba)) (q (w 0x20b40f888d0857f 0x234c46a8873118e 0xb2e18a872c8593 0xb4e1f988910265) (w 0x141449d80991199 0x24da04cc8ff11ce 0xb8e06582d78d6e 0x91a176c5f1126d))) (q (q (w 0x21cc46d86fd01f2 0xc24188831511aa 0xa8c4e042ef82ae 0xbce47d88e11092) (w 0x1e0a17ac20f118d 0x4a40a083e30e26 0x4a622e821b0256 0x1c6c0a3806706ed)) (q (w 0x504019406784fe 0xbde2af850f0a46 0x17c417dc5ff05c5 0xc3603c83f28603) (w 0xc020aac1550a1d 0x1adc4c4430f8bfa 0x67412b889e8633 0x17f418788fe84af))))) (q (q (q (q (w 0xc7e35b8990861f 0x104a190c6b711ed 0x6241ba82a9031e 0xc9e1f78046864b) (w 0x133c02081d90505 0x18c2141c92d09a6 0x1040038771164a 0x1bcc0758283125a)) (q (w 0x186a020c5e114e2 0x178453881dd1366 0xef437180ba83bb 0x6d408b8467011e) (w 0x14ec55a85e10e9e 0x24ac05dc5110abe 0x8144c641178196 0x74c2fa8116840b))) (q (q (w 0x4ec2f0875714e2 0x3e407e853b156a 0x24b42f783f303ba 0x239c466830f0082) (w 0x24d43c3865c8083 0x17bc4738805022f 0x156c57b858e83bb 0x2ad449a89330436)) (q (w 0x32c5bc845d0a76 0x239c0ee85390bea 0xc3c020812f0bde 0x7762b488fa8083) (w 0xbca141c2df0131 0x9fc38d82df041e 0x261a179c1790d4e 0xb741078acf0ab6)))) (q (q (q (w 0x1c6c5bc845d0c4e 0xca629d8ab504fe 0xa8c194853905e5 0x17bc141812f03ba) (w 0x1062f9830f0082 0xc8a064c2a70191 0x23bc169412f88ba 0xa0e47688fb10ee)) (q (w 0xa169c5f911cd 0x238406580eb03b2 0x1784538831f136a 0x24ac440813285e7) (w 0x2ad41f9813b09ba 0x254434b43238a76 0x203a194c157031e 0xde407982fd1402))) (q (q (w 0xfcc26e8933007e 0x2362197c047064e 0xcd613f871b041e 0x32c197820f1199) (w 0x10436a89370d6e 0x17e4187827f0e36 0xb8a197c5f9125a 0xb7c1798323064e)) (q (w 0x231a171c041061e 0xb8c04c41dd83ba 0xa0e14188ea8133 0x25744ac85d90495) (w 0x156c14180bb15d6 0x74c08e820501f2 0x32c1f9813b02a2 0xc009860101de)))))) (q (q (q (q (q (w 0x2ad42f0875714e2 0xcbc1ac8b0b0a76 0x2ee04c830f0082 0x87c14786b304b1) (w 0x3dc3e38751042e 0x23840ab81b501f6 0x22944ae898d136a 0x29c413f871b12fa)) (q (w 0xc5c064411d8bc2 0x22c45d9808f05de 0x1bf40bb86010196 0x236443988d10466) (w 0x97c0bc86a711b6 0x26405d81dd023a 0x83c020830f065e 0x1c6c05d81dd023a))) (q (q (w 0x24b204cc32f04fe 0x26405dc967031a 0x18e406840998082 0x24cc15f89cf02e2) (w 0x1374641840f0882 0xfcc20182b1045e 0x24dc35b80cb064e 0xc00280071276)) (q (w 0xcbc13f87bb0ec6 0x2642808041061e 0x5a42ad811e8193 0xbc41f980eb09ae) (w 0xa8c18483dd05ce 0x97c19a859d119a 0x290c06481dd1276 0xcbc29d8ab50ef2)))) (q (q (q (w 0x32a064c30f0082 0xb2c274411d863e 0x5043ce88110476 0x17141f1840d0a3e) (w 0x372c2ad85390ec2 0x227c4c1898900aa 0xd6458581790d4e 0x32c190811d0d6e)) (q (w 0xcbc064830f0c02 0x10405d80990082 0x10242eb84b08083 0x50461280b880ab) (w 0x86c32e8099813e 0x4dc29180390196 0x244c471830f1016 0x1eba01cc041121a))) (q (q (w 0x6bc32b83f3064e 0x9fc3b188e30abe 0x50428f80b88193 0x1dc5008046823b) (w 0xf8c0648523023a 0x238c57585c30196 0x2cfc17e83591616 0x73407a4137921a)) (q (w 0x32c06b803d0cba 0x10241e184e30cb2 0x21ec2c9855f0192 0x2c2c48588e3120e) (w 0x3264868b3f06b2 0x238c11b80991021 0x18ec14e80ec8133 0x148c205809909d2))))) (q (q (q (q (w 0x1b5c01c81370192 0x21ec2f78b3f121a 0x1814485891311c6 0x5e4353853b0ef2) (w 0xc3c02083591616 0x30c14e82468073 0x2412064c50f0d12 0x1e4a01cc0410072)) (q (w 0xf0c45d84e301a6 0x35e2c9855f0812 0xc9c464814b1995 0xf0c27183f301aa) (w 0x164c2af81af0812 0x9fc3b1890710f6 0x2bac065853b1486 0x2c2c2e1806511c6))) (q (q (w 0x196485858f06b2 0x143c02380eb03b1 0x194291811d00ee 0x2bac2e180cb07c6) (w 0x2cfc1ac8b0b11c6 0x14e44184065921a 0x204404c80b9028e 0x12342b2407791c6)) (q (w 0x238c0ab81470a5e 0xa9c11040998a46 0x19ec34481890032 0x1e4c39780990a1e) (w 0x1dc06b840b0bbe 0x238c48380650baa 0x178453886051226 0xd6458581790d4e)))) (q (q (q (w 0x24341878b3f0072 0x10448280410bde 0x19602086ea8073 0x47203bcaeb02d9) (w 0x20c429c8145025e 0x238c0a080b9028e 0xd64585853b156a 0xa74092816c8133)) (q (w 0x27c285805f054e 0x90a04fc90b120e 0x176447f809f0436 0xd6458588e300ee) (w 0x242c487859d0b06 0x2640c4853b0ef2 0x17845388b3f121a 0x104489803900ca))) (q (q (w 0x1d140234039861e 0x224447382f50083 0x1c0c4d5820309ae 0x1c6c47988fb11de) (w 0x23b4187803904fe 0x1de2f9850480cb 0x35427782db0241 0x139c4af83f3137a)) (q (w 0x256410184dd09c6 0x14009818f00ee 0x1a044a88889008e 0x55c4ae89550ad2) (w 0xe41878065044e 0x76c0d088e680cb 0x80c26b88910bca 0x23dc47688fb11de))))))) (q (q (q (q (q (q (w 0xe418788f30e06 0x26440c6893a80ef 0x11241f9409f80a6 0x1474019818308ba) (w 0xafc1888523064a 0x4c314834f07d6 0x5042fa80470196 0x9fc3dd87630e36)) (q (w 0x1bdc2f0874f14e2 0x83c0ba401382f2 0xe84138844681af 0x63c22e8743030e) (w 0x3fc07e851d10e6 0x1da415f8523081e 0xfcc26e822f035e 0x504009833501ae))) (q (q (w 0x9fc3dd87630e36 0x1b6430285e10e9e 0x1dc04f8039061e 0x20d2009c0650282) (w 0x148c2af84d70c5e 0xcc401981450256 0x4760f082f881af 0x32c08e82ad0b69)) (q (w 0x130c17e8311064a 0x61c1de80d10936 0x3fc07e851d08ba 0x148c20780eb0306) (w 0x8bc0d782bf0ed2 0x140406b83f309ba 0x1eec3b1871b028e 0x17843a78a7104fe)))) (q (q (q (w 0x1dc04f81790dee 0xc3c01c80650282 0x4e00980bb0026 0xc32023c111008d) (w 0x102032c0eb01fe 0x239c476820309ae 0x1c0c47b88f311de 0x9f4476407791f6)) (q (w 0x23cc477807707e6 0x91447d870311ee 0x22a03bc30f0072 0x32c13685f915b2) (w 0x14c49d89910c02 0x21c0a5834480a7 0x21e28781790162 0x14e03b801300a5))) (q (q (w 0x17bc045c65d1269 0x27e2f985f50196 0x472058c2d703c9 0x22c065892d037e) (w 0x27c28780eb0162 0xabc009807700a6 0x14c018834e8117 0x8f2018c01300ee)) (q (w 0xc40458077013e 0x6a40b040138026 0x1c44000833102d6 0x31c58f80828063) (w 0x4c2f988fe80a7 0x22e00986ea80ef 0x232422e83e70295 0x138c02085b901aa))))) (q (q (q (q (w 0x80c1f984d709ce 0x23fc03b890f04fa 0x241c43d80390cd2 0xb4405c890b1226) (w 0x238c48186fd121a 0x4c04585e10eae 0x1060098905061e 0xa2018c03101b1)) (q (w 0x55407f88c90e22 0x401883f309ba 0xe4020891311fe 0x4c045830f05a2) (w 0x12c2009c013120a 0xdea014c5d7081e 0x94059403184ee 0xc618280308073))) (q (q (w 0x1de416e86d70191 0x220449a853b0ab6 0x239a020c933125e 0xb5203bc92b01c2) (w 0x96012811501ce 0x194c29181f905a9 0x2c24466408b87e6 0x24ac0bc86a702ae)) (q (w 0x1bf204fc07711ce 0x239c01283f30c5a 0x1dc009809f1256 0x22c16881fa804b) (w 0x27c49582d111ce 0x1dc1808013004a 0x4240c54025925a 0x22e0af80e880ef)))) (q (q (q (w 0x2f8a04fc32b0e0d 0x37c374855b0252 0x17bc27880e7126a 0x17d406588e704e6) (w 0x2c629d8ab51266 0x2ce00983591616 0xc9414e8a671afd 0x29c447384ad01fa)) (q (w 0x5e435386f70bc2 0x60c01f40bb925e 0x9cc2f784d70082 0x32c05d88e70026) (w 0x9405983f30bea 0x1e1a020c27f0e36 0x27c473828b001a 0x4d41f788830026))) (q (q (w 0x10449b80250456 0x51402682c2801b 0x203c1968a77036e 0x3ac07981410f0e) (w 0x178453884ad0312 0x117426c8c76809b 0x63c0a2803f0f62 0x239c0a087870306)) (q (w 0xfe29d8ab51102 0x24d42ad81770516 0x239c49986510bf6 0x10400683f3009a) (w 0x8ac00980250602 0x361808041126e 0x10639f85fb05a1 0xcc42398109102d)))))) (q (q (q (q (q (w 0x6ea04fc013009b 0x46c0fe84f90656 0x45c355873f06de 0x239c2f7827305a2) (w 0x27c00985f50196 0x2ce1808025001a 0xcac0458b7d1ab1 0x2fac1068391190e)) (q (w 0x270441a853905aa 0x12041688655052e 0x6dc23980410bf6 0x24dc47380130456) (w 0x27c0bc86a70166 0x24b40128301001a 0x9cc26b8292801b 0xd6458580b107e6))) (q (q (w 0x4c012800d0be2 0xcda045c2fb0083 0x11745f1409f814e 0x3362053cb990802) (w 0x8b40738ae1013e 0x27e033883506de 0x11745f58c570cf9 0x2c631186270c6e)) (q (w 0x14e404f89350ab6 0x19c1518933106a 0x2ad402088cd11ce 0x158400680250a76) (w 0x12da04fc0130116 0x19fc13a82230bb6 0x24dc66d855b0afe 0x2f401f8933125e)))) (q (q (q (w 0x6740f7801b05fe 0x90416e805b029e 0x233407f8b130f8a 0x27c1f9829311ce) (w 0x1e645388a430d4e 0x9fc2f0853b02f2 0x9400986510116 0x9201fc041001a)) (q (w 0x106009803f00ee 0x233407f82b502a9 0x34012804107e6 0x742020c013007e) (w 0x20d2045c1ef033a 0x24b444081f106d6 0x27e473892b125e 0xb22059c1570d71))) (q (q (w 0x4fc15040bb86d6 0x1d440c487c70426 0x71455a85e114e2 0x346151853b1486) (w 0x34406ac36b0f0d 0x15ec07b85ff0196 0x2204473892f1276 0x34406a850e81a3)) (q (w 0x24d42ff845881a3 0xfcc03c814111ce 0x34407585f701fe 0x13740aa40d5813e) (w 0x135c29981a681af 0xcc417b803316d2 0x5043c380d707e6 0x35449d892d0a1e))))) (q (q (q (q (w 0x133a068c09f01a2 0xce427a8a731846 0x53c04582ea81ab 0x203a045c2a31996) (w 0x3fc07883f301aa 0x35647382a301d6 0x6c0458255068d 0x12b428782eb00b6)) (q (w 0x1a9c47382a301aa 0x14ec0bc8a43156a 0x1e3a070c0d10af6 0x3c41f9880f09ea) (w 0x3362074c0eb01fe 0x78c3228bff06ce 0xfcc0aa86f109ae 0x38449680e900ee))) (q (q (w 0x20b203bc09f01a2 0x1dc466409f86d6 0x259203bc5fd0046 0x13d461b40d18286) (w 0x3a65c787a881c3 0x7a40ff83d30871 0x14c406f8535010a 0xdac41681310d3e)) (q (w 0x17243d283e30fc2 0x29c410d870511ba 0x2c2c0bc86f70bc2 0x401180770b96) (w 0x72c1b5884081e7 0xa8c3e3830b028e 0x14ec521821b01e6 0x3ce03b81790dee)))) (q (q (q (w 0x5fc04281f7017d 0x115c34f80df01d6 0xdac0ca882d0262 0x17243d283e30fc2) (w 0x86c38288d311ba 0x5e437b85e114e2 0x8c03b85cb1616 0x2fe06880f30002)) (q (w 0x21043d281930fe5 0xc2c0a3850d0396 0x3cc05f82a30f8e 0x14ec52180d10436) (w 0x1dc01181790dee 0x1f1c66d830a817f 0x86c05f80710546 0x5e437b853b1486))) (q (q (w 0x1c6011807701a2 0x2fe01186810cb9 0x1f1c5d98abd0615 0x1a9c03880bf0546) (w 0x14ec0bc8a430dee 0x34410d80770046 0x190c24082bc80e3 0x3ce13e88e10e7e)) (q (w 0x235446988dd06ca 0x8c06c83f311b2 0x1dc16880cb00e2 0x42626f831a81fb) (w 0x446134826502b5 0x1cdc0e582eb0f12 0x2441b58841107a 0x1f14589846902a6))))))))) (q (q (q (q (q (q (q (q (w 0xfcc06880fd01fe 0x29c4065807101b2 0x1bdc29d8a430bc2 0x1dc01182d102f2) (w 0x32c05f80d080e3 0x24408840bf80e2 0x72c1db89510616 0x55c0a989ab0e6e)) (q (w 0x14ec521821b13a2 0x2fc32e81790dee 0x1c406580d100ee 0x8c0a3809e80e3) (w 0x9d4276828e813f 0x168401e805503da 0x2f41a4829d0d2e 0x19ec10f821701b6))) (q (q (w 0x1a9c13f879901f2 0x642e58b0b02f2 0x143c2f08a710312 0x91c2d08c1080ab) (w 0xfcc34480c3053a 0x934382808100aa 0x21cc46a807711b2 0x3ac29d87790046)) (q (w 0x3cc1f940558a1e 0x27c02a80d906ca 0x1c411c80d105a2 0x237446a807711b2) (w 0x15601180bb0046 0x189c311849308dd 0x2fe1b58aa68177 0x25434540f380ee)))) (q (q (q (w 0x164c10b84110c0e 0xf8c29185c90b86 0x148428e88270776 0x15c424981450256) (w 0x156c313862308ba 0x2ad43bc8a430546 0x2562e58b0b0a76 0x14bc205857d0051)) (q (w 0x1d243af82b307f2 0x1e643b180f5051e 0x2c2c2f0874f04fe 0x53c0a981470b96) (w 0x65c051402982ae 0x73c1d182eb0b0e 0x28e29d87791486 0xa207cc36b104d))) (q (q (w 0x2c4c3b480a309b2 0x25406c83f301fe 0x54c2f08a710046 0x5040a380f9029e) (w 0xa41b587888053 0x1dc12682d101e6 0x1661b580588053 0x1ae406c40298052)) (q (w 0x203a04ac3f30046 0x93449580ab0322 0x1d5c538827f0ec6 0xd9430089370bc2) (w 0x3dc07d80f1012a 0x29c401487c50a1e 0x1dc16880550bc2 0xa6038823901a2))))) (q (q (q (q (w 0xa202ac3e30c8d 0x744d640718bf6 0x1de407d81cf095a 0x2ad406a401d8a76) (w 0x336c17540958a76 0x19fc181893a8147 0x197c2a7821303e6 0x2ec0e081cb076e)) (q (w 0x3d404a87730e92 0x54c0a781830552 0x5e437b8ab50b7a 0x28c07f80fb0a02) (w 0x290c15180290bf2 0x1dc03880cb0a76 0x1ae204ac6b90046 0x27fa02cc09500b2))) (q (q (w 0x24dc04ac3430222 0x17e40518933125e 0x54c03284ad0122 0x1bdc29d8a430282) (w 0x31c40740ab82f2 0x157c29189ef177e 0xfcc3c7833109ae 0x143c3e280eb01e2)) (q (w 0x2ae2f08a710156 0x160c372859b01c1 0xb94194855d0606 0xd0c10982690ee6) (w 0x13241db865f01ea 0x290c0c180fb1b0a 0x2af44e8853b0ef2 0x55c444802300ee)))) (q (q (q (w 0xbac04880948177 0x2af44a880bb095a 0x55c0a989d11356 0x1bdc29d8a430046) (w 0x203a04ac07702f2 0x68c15c40bb8072 0x160c2ce893a81ab 0x24cc49b8cdb0176)) (q (w 0x3542fc853b0ef2 0x3ec078808f07e6 0x143c0c487c501ee 0x8c02c80ab012a) (w 0x29c406580290b7a 0x27dc03b80710bc2 0x139c14a40598052 0xa4011868c80e3))) (q (q (w 0x1662fa802980b2 0xa8c18581cb017d 0x14ec521821b0f8e 0x25603b81790dee) (w 0x60c03283b712a9 0x1c2c08440658282 0x7cc1f9815501ae 0x36414c82e9031e)) (q (w 0x28c66d88810e6e 0x8c1b989330a0a 0x5e437b853b1486 0x55c03284ad0122) (w 0x17cc03b821b012a 0x32c03b82d10cba 0x164065865d013e 0xa42f7802901a2)))))) (q (q (q (q (q (w 0x1640a384a680b3 0x34411c845880cb 0xa202cc06500b2 0x239a014c0590bde) (w 0x22202cc0290c02 0xbac04882a50536 0x19629d8a43095a 0x3c41f980e11011)) (q (w 0x23ec035806501fe 0x1cac3cf859b0b42 0x23d443b88ef0736 0x231c0e5853b0ef2) (w 0x25603b88f30046 0x20241b2836901d1 0x23cc0de87e301e2 0x32c01188c700ee))) (q (q (w 0x27e01488f700b2 0x23c051c2c50391 0x12b417582e90122 0x72c04a809f0a1e) (w 0x231c47980590196 0x1dc011853b1486 0xa4381802911ee 0xbac05182e880b3)) (q (w 0x1de02d81cb0122 0xa602c802905a5 0x18411a80970449 0x3ec0c183b70cbe) (w 0x2dc029405981ee 0x14e04183a9018e 0x1c240ac807702f9 0x38c35a406193f6)))) (q (q (q (w 0x214a03bc0190126 0x30403b408f8052 0x2e5c174405b80b6 0x1cdc1db826100b6) (w 0x1804065821b0396 0x219c42580ad011e 0x1c2437b802910ca 0x16e2fe85f902f2)) (q (w 0x90c0688029004d 0x90a013c5f900b6 0xa8c0bc86a714ce 0x16e068802910a6) (w 0x219439b8add1989 0x90c2fe802910a6 0x17e406881790dee 0x18f406e4027804e))) (q (q (w 0xa7c565407793c2 0x21742f98076811f 0xa442840778052 0x2162013c0270046) (w 0x9e01380918052 0x217a047c08f15d5 0x17e402d40938052 0x18dc54c862280b7)) (q (w 0x46401d840110ca 0x24201dc53b156a 0x17e4048405b80b6 0x65403b8858812b) (w 0x80c1f982cd01b2 0x16c013802304fa 0x254434886105a2 0x9e014886510da))))) (q (q (q (q (w 0x9c03bc5fd0121 0x190c370873e804f 0x25c03b82d0812f 0x9c04a802306ca) (w 0x2442f9809300b6 0x332c075811e804f 0x5e43848a990546 0x16e29d8ab50ef2)) (q (w 0x32a03bc59d0d09 0x8a4065409183be 0x25612686028127 0x32a04fc24d1571) (w 0x93442640a3830a 0x26e04d80ca8157 0xa12056ca1b0195 0x93416c40b7849a))) (q (q (w 0x29605280ca8177 0x6aa05fc1030195 0x23a406540c7849a 0x32e23880ca81a3) (w 0x214206ac24d0225 0x9e0148023004e 0x21b4013856910a9 0x14a014c0270026)) (q (w 0xfc47640d989de 0x31ac04140dd90a6 0x23fa041c11901ce 0x15ac31140e1804e) (w 0x1adc07040e38ae2 0x3860f285f9126e 0x161428b859b0f15 0x134c267839f08ba)))) (q (q (q (w 0x5e438482eb01d6 0x40427a853b0ef2 0x3862f780e081d3 0x21b442f84dd04d5) (w 0x3d6135885e81e7 0x162a07cc26d096d 0x14ec55a86230416 0x9c06e88e281fb)) (q (w 0x135c2ce805a81bb 0x3cc07a88690202 0x21b443288530b32 0x38416f80270026) (w 0x1ee1c9807a80b7 0x22c17f87b11295 0x1f145e3818f02a6 0x5e438489fb01fe))) (q (q (w 0x22e29d8ab50546 0x243459f80990d71 0x2c207ac0e1004e 0xfc033843113ca) (w 0x2ad4013885901ea 0x38406e82a30a76 0xc1c00a40678486 0x21dc26b84f51012)) (q (w 0x5601388e311de 0x155431182e10a35 0x15cc200839f0c6e 0x20c08c8397002a) (w 0x23cc29d8ab50bc2 0x9c07088f50e02 0x1ed431f401591d6 0x1ddc24b817701ca))))))) (q (q (q (q (q (q (w 0x3f458987c50536 0x5408085eb08ce 0x1d3c0bc89fb05be 0x194429d8ab50bc2) (w 0x23d438088f310ee 0x23b442988eb01c2 0x255a00ac06700b6 0x13d433240b18166)) (q (w 0x32416e840102ae 0x38c2ad86230c6e 0xc429d8ab50546 0x1b2018c27f0e36) (w 0x1d4404380f701f6 0x25544e889b31722 0x5e44fd80270062 0x14ec55a82a301c6))) (q (q (w 0x1d42036c0e10162 0x1b8c45b88890a12 0x2ad4058806d033e 0x3842e58b0b0a76) (w 0x21e4d586b880db 0x22344b1803112c9 0x21c013811900da 0x255a018c0e101ea)) (q (w 0x1f7c00d819d0116 0xc40808b130482 0x1c244fd82df01ea 0x6e32880e102f2) (w 0x13d416e83070ffd 0x215411f81010076 0x16c16f80270036 0x2ad400a82a300ce)))) (q (q (q (w 0x3d200ac0e10a76 0x3740138859004a 0x260a00ac067002a 0x169c47b401b80ae) (w 0x9fc38d802711c6 0x18245754025802a 0x243459f87b70e6e 0xc6416f890b121e)) (q (w 0x172c5858015004a 0x5e437b853b0ef2 0xa8c319802701c2 0x1cd400ac015004a) (w 0x238c0dc890c804b 0xc60708025004e 0xfa012c0250d6e 0x944b388690bfa))) (q (q (w 0x5600a8031004e 0x9606f8a4f0209 0xc632182cf012d 0x10200ac01505be) (w 0x9c2fe88ff004e 0xa400a80e105a2 0x5416885fd125a 0xb4201dc0e10052)) (q (w 0x38401480150bfa 0x201400ac03b10b2 0x85413189fe8077 0x1814380846a807f) (w 0x23bc43b8651002a 0xfc29d8ab50ef2 0x23cc01481790dee 0x38447a802711c6))))) (q (q (q (q (w 0x38416f82d10062 0x5401d85f10052 0x86c0e5808e8083 0x21ec486890b167e) (w 0x38c2e58b0b0ef2 0x15e29d8ab50546 0x384020803b05ba 0x3a440e405b804e)) (q (w 0xb7c0e581b90482 0x19e15181790e12 0xa8c03386331301 0x16c17e830715ba) (w 0x104070802700ae 0xc401d8029002a 0xa407082df05a2 0x5a00ac0150be2))) (q (q (w 0xe5c03d40178022 0x9c0098a088053 0x9c03440138486 0x4e2f980128063) (w 0x237401386b71191 0xee2f980150486 0x143c14b80eb058d 0xd645238099069a)) (q (w 0x21544868031167e 0x90c2fc802711c6 0xc601d8013006a 0x4c01a818d0491) (w 0x10601880010076 0xd2a02bc3210485 0x291c0c68dcb1356 0x90c2fc802706b2)))) (q (q (q (w 0x1e5c020803100ae 0x21f2018c2430062 0x438882490d6e 0x90c0098035004e) (w 0x2e432e404185a2 0x90c01388e3121a 0x372c4d5850a80b7 0xb4432182970d6e)) (q (w 0x104121805b00ae 0xc42fc803b0026 0x17f412180271412 0x2e043de82d48027) (w 0x4e2f980128063 0x5600980151199 0xee013801311fd 0x5401d800d10b1))) (q (q (w 0x1cfa006c013004e 0xd0400640138062 0x9e1ad800c802b 0x2d201dc3610019) (w 0x1f2a020c0270486 0x271c1aa80a30f22 0x1542e84057801a 0x32024c0491306)) (q (w 0x10bc006405586ba 0x19e0b2800c80b7 0x32034c1630019 0xd54006406d86a2) (w 0x21e15b800c80f7 0x32045c17b0019 0xaec006408f8126 0x25e1af800c8127)))))) (q (q (q (q (q (w 0x3204cc3530019 0x18d400640a39172 0x2ae055800c8163 0x32059c015020d) (w 0x4b400640b58c82 0x2de05b800c8173 0x32064c1810019 0x29400640bb8176)) (q (w 0x1be037800c814b 0x3205fc0bf0019 0xac00640dd8832 0x13e027800c8057) (w 0x32063c0c70019 0x10c00640e18a0e 0x32e065800c8087 0x3200fc01f0019))) (q (q (w 0x540b940af815e 0x396148800c81c7 0x162006c0750019 0x540304059802a) (w 0x90c0f28934802b 0x19e40738b5c80c3 0x26428f853501be 0x6b417f872c80eb)) (q (w 0x23fc46688810c16 0x136c26c859301a6 0x40430882930a46 0x1540ae81eb00ea) (w 0x15bc2eb85d907c6 0x8442ad858f0ec2 0x18404580271266 0x90c02081e50052)))) (q (q (q (w 0x122014c24310b2 0x57403a810117e6 0x6c3b083e300aa 0x5e44fd88dd10d2) (w 0xa449640498422 0x22c02081e50092 0x24d2014c0610486 0xb0414740498486)) (q (w 0x1d8402f88ff1102 0x27ec0c480190ab6 0x50428780f702f2 0x29a030c93300ae) (w 0x1c1443a84d3075e 0x14ec55a8061005e 0x3ac03480670076 0xbe02b81410a1e))) (q (q (w 0x189a030c2350501 0x3dc06180c50e0a 0x17403080b280eb 0x1243268101005e) (w 0x5e44fd81890032 0x15c0a0850f00ea 0x6629d8ab50486 0x207c27a82db014d)) (q (w 0x1dac3e280f10202 0x143c00c88dd0036 0x14ec55a817913f6 0x15c03480670282) (w 0x26c2e640198486 0x6439e80550012 0x90c02b806700d2 0x1040138029012e))))) (q (q (q (q (w 0x29d43a9400983ca 0x35c49d4019920a 0x233407980ff0032 0x20aa00cc10102f2) (w 0x24cc49d8d21004e 0x13431b827f0f76 0xa6168800d0cc2 0xffc26b8097040d)) (q (w 0x2c439f874f08ba 0x40401380190bc2 0x240f282d10052 0x156c49940098486) (w 0x2b422e82970c4e 0x1c04784030f96 0x26429d8ab50006 0x90c496806f126a))) (q (q (w 0x144200cc00903ca 0x79c04d8c1304f6 0x392014c003015a 0xc014802f812e) (w 0xbf416e8b3e8053 0x11c22e82f90c4e 0x8c06884030f96 0xa5c036853b156a)) (q (w 0x1400380910052 0x90c037892d0006 0x660f280090032 0xa619581d50055) (w 0xa4045805502b9 0x3562020c0090032 0x8c39e887d177a 0x2fc0348029005e)))) (q (q (q (w 0x2400c804100f6 0xa404b80b88083 0x24b400480190082 0xa3a004c8050486) (w 0xccc287805f01ee 0x7451c82b31806 0x2154485831d1062 0x27ec464890310f6)) (q (w 0x1d5c13f876302f2 0x28c05040198bc2 0x21cc46a88d1105a 0xec00c820f0c9e) (w 0x6601381790e4a 0x9c00c8201121d 0x212429480a08033 0x2574452897d0076))) (q (q (w 0x9c00c886d1226 0x6601380090906 0x52400ec03b1069 0x14a400e40419256) (w 0x7640784f50246 0x24ac00e80f11199 0x5e44fd804102b2 0x40402082aa803b)) (q (w 0x90c0bc89fb003a 0x2400c824310b2 0x7603686428033 0x201400c82431259) (w 0x234453686628033 0x1dc426a4041905a 0x4ca023c04709a6 0x11c47f892913aa)))))))) (q (q (q (q (q (q (w 0x156c4408ba3073e 0x24bc27f89e70046 0x24cc0018007014a 0x24d442c892b1276) (w 0x79400c8009100a 0x1bc121892d0486 0x1a8c66940078032 0x28ec0d981b1065a)) (q (w 0x11e014873d1ab2 0x7e045801f0195 0x13c287814100f5 0xbc360404981d6) (w 0x7e014801f0092 0x2162007c097001d 0xa40db800f003e 0x11c04b80ae803f))) (q (q (w 0x24ac014800f0192 0x90c004801f036e 0x24b44028019000e 0xb4432140098486) (w 0x1c004808703ca 0x1baa003c7350032 0x9c004c00704de 0x6613c890e801f)) (q (w 0x7e25680590311 0x244c46487471219 0x13fc4f3826f1216 0x9c003800f0032) (w 0x6601386ea801f 0x202c08084f509a5 0x19407580f101fe 0xe542d0839f00d6)))) (q (q (q (w 0x72c00c890d0f6e 0x242c464887b120e 0x279c007802710aa 0x1c35b800709fe) (w 0x11aa014c0cd0033 0x1e9c52989e7007e 0x6c4c4835909fe 0x23744c1890f0052)) (q (w 0x1c00c889f12ea 0x3e0078651004e 0x6614d82ff05c9 0x3b2014c5ef001d) (w 0x3ec044829b0c76 0x1554035806500ea 0x24343db81cb0b4a 0x244c464887b120e))) (q (q (w 0x13fc4f388551216 0x287a017c53b156a 0x1c13f871b041e 0x1be4152813e808f) (w 0x226c4c689711182 0x1ac2f988808093 0x155401e804d8ada 0x294c1db89ff0092)) (q (w 0x14ec521801909fe 0xf42b680888093 0x7c03a80fb04ce 0x178453884ad0cbe) (w 0x14ec5218019156a 0x9444c9401f833e 0x972024c049003e 0x230407d8089027e))))) (q (q (q (q (w 0x15040f582e9054a 0x26044f983090df2 0x12444b896d130e 0x294c0a680470032) (w 0x1c29d8a4309fe 0xa401780730096 0x66003800f004e 0x874693814b0efd)) (q (w 0x1efc03581eb00ca 0x2cfc0e5814d1596 0x232443d8907121a 0x279c30288551216) (w 0x17cc49a402989fe 0x36ec0268554805f 0xf6a023c1cb005e 0x156c6dd803f0ada))) (q (q (w 0x7c128802f0e5a 0x18140e58047033e 0x13fc4f38a530ca2 0x7e36e853b156a) (w 0x73420680db1005 0x294c12e858f0ec2 0x204139402f89fe 0x17bc0148add003e)) (q (w 0x1c01380190ca2 0x2f42d5400f801e 0x96c01083c103ea 0x3a00cc555007a) (w 0x1ac2aa400f80aa 0x67c12b887a803f 0xf62f988dc8053 0x3c2fe82d711fd)))) (q (q (q (w 0x9c00785f1000e 0x8c35b88fe801f 0xfe49b800f000e 0x2e4fd800b0939) (w 0x62023c5f1007d 0x156c031802f049e 0x5e437b82a90182 0x19b433b86188033)) (q (w 0x336419585b30512 0x1fa421d809700aa 0x24b426b816f0a22 0xfc007831300fa) (w 0xc4c0074049800e 0x1362f7803e8097 0x84311863b0111 0x93c03d8555052e))) (q (q (w 0x98c133802f0422 0x1c540a080c100c6 0x29c40bc84ad0312 0x156c29d8ab50bc2) (w 0x944129801e8043 0x24d4010801f9326 0x24cc49788811276 0x1c01f8605009a)) (q (w 0x21640258049008e 0x240a017c5f90043 0x2ec43e80011472 0x8c256818901d6) (w 0x17f42f08a71006a 0x4063887c807f 0xec0cc40478046 0x21f4236807f00a2)))))) (w 0x20c05b83970896 0xd40118007079a 0x8400785fd0be6 0x93))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,9150666050926625734753),(3,46),(4,1117024664755372214),(5,130872971774374953070354446),(6,131955824672880),(7,1491059),(8,14161666199),(9,9187496482084272357490),(10,130870426294833415283007510),(11,616566683599771424287813656690),(12,163354646046384696537134810343959167164430),(13,8855491124144945102947),(14,136904365531250),(15,284758551601791829441408942095),(16,1687667),(17,1581239),(18,75264487762128769931346074),(19,193),(20,1360219041746509859),(21,136901547188390),(22,995413179554685074),(23,1925235),(24,9187460451088028811378),(25,990912328974418034),(26,136903090692231),(28,9187460451637449138290),(29,157),(30,113811668205622),(31,75263270047251101215088654),(32,74961444560393532481478710),(33,117661637206151),(35,70730241053705828676665391),(36,75263676019780447498035264),(41,968390482010407065),(42,181),(45,98415552807026),(54,1466523),(55,1499250),(56,66528037576777),(57,136352328237086),(59,36574175471421784959795225),(60,986406526230118514),(73,12013690994),(74,1080992568866095151),(75,173),(79,1035929631335964719),(84,117659959230615),(85,1053940179675463727),(88,136904365744242),(90,68312389301861840631775286),(103,116560246309013),(106,72544035498885960337907759),(107,8080218893171848110102),(108,7933032308978427805810),(110,1859752),(112,124259243548786),(113,34457595885250522737139743),(119,8043748803868984664179),(124,13577312604388730609711),(128,14362787926),(133,968389382498361479),(134,247613398103517349159771635746),(135,12281708608),(138,1121525514597146738),(141,9187564036628237844594),(147,136903761952921),(158,1116998272919207993),(166,16174653495),(176,1017933926738837618),(179,1121520566727778418),(181,968389382498607239),(183,4362461201),(186,986406528108871734),(188,432),(191,117659959230487),(196,157232243359758),(197,1121523315506872434),(210,132505849405495),(227,132505379938449),(235,9187577558973266985127),(244,116562259992721),(254,1121495274805854322),(257,36574212409954727766007896),(259,1121515066552057970),(262,9187496483181502464114),(263,175929981149239),(268,594280738806909810935880679471),(280,9187473961886441472114),(311,9150666030035837132847),(316,1117024661197561903),(319,413),(323,136903694557298),(326,2066283061724846440470),(342,614087779435304772844225495094),(360,15705358563),(374,15503835248),(408,120410953375858),(413,1121530463137374361),(444,544997684231733304),(445,175926222979120),(460,1121525514999611506),(483,7932964726946336424000),(495,7637771781922016583734),(562,4362526745),(569,16712114290),(581,134704335839346),(598,2080555022),(606,2066283061724846407694),(607,436899747295928368),(608,65289410679054060817121415),(633,30226318708690562383929350),(669,420),(715,66196141802114400809312278),(731,124259244089458),(752,428),(801,136904365719666),(816,1099002568590942322),(849,436899197472727065),(859,7583834159),(891,3547439),(927,136904365981810),(930,972895730905047175),(934,136904768684146),(938,36574286156372784414244886),(954,113259361722383),(956,3449191),(975,108203325485551235583762470),(1002,15503638582),(1045,1117005970171936825),(1086,864771402066083904),(1112,62126769504303),(1238,13208413754460270542886),(1270,131947838316591),(1282,105560699953182),(1284,131954280620062),(1319,120410416455834),(1323,1445686270402904086),(1334,1117010367546597430),(1336,3514655),(1368,111225640025577860217970735),(1370,3449203),(1390,1974302),(1434,968389382498336903),(1439,8634112159971199967296),(1472,981904030141407378),(1525,1099010266179010764),(1570,7933036814230610911367),(1636,968375087236694151),(1645,1035941176207073319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568089 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x18dc19681d70055 0x119c35186211016 0x2ad448280491202 0x17f459f85f30a76) (w 0xfc04687e5010a 0xd401780471206 0x3c01180070042 0x260c00c89888057)) (q (w 0x624005826304da 0x29c40bc8651095a 0x3e44ba400b8bc2 0x262200cc56d0ade) (w 0x6435b8983003e 0x17f4014802b0016 0xbc01180070be6 0x9fc3cc81790dee))) (q (q (w 0x82005c00f0042 0xc08740198bfa 0x27b4007800b0032 0x2c00c80070006) (w 0xbf46644003801e 0x243c3cf83790386 0x8c489890d1216 0xa5c28c80aa803f)) (q (w 0x6c0f48627188a 0x7c0b786b70fee 0x3bc22e849f09ae 0x14021816b0e8a) (w 0x1de455a85f90006 0x8400380190a76 0x842f9800b001e 0xc0118a088007)))) (q (q (q (w 0x842f9800f000e 0x1614380dc8007 0x2332005c00300dd 0x832007c80f060e) (w 0x22c4176401981ba 0x3e47f8007001e 0x3c400dc01502f1 0x203c4668933003f)) (q (w 0x3e00780070006 0x1ffc47f846510a1 0x2372007c00b001e 0x17e400740219162) (w 0x244c0e580768047 0x202c464890f1216 0x3a014c13d0432 0x7c485402b8bfa))) (q (q (w 0x1c42a880b1192 0x1c35b800300de 0x17cc001802b001a 0x165c06a401f801e) (w 0xa1c01b84d7013a 0xb404f833d0412 0x941d58beb0462 0x400e805b149e)) (q (w 0x190c39f80930062 0x404003805508e6 0x8c16880a902fe 0xc007806f0056) (w 0x1c0158029003e 0xc037801f0202 0x3e013800f0be6 0x10e417e80850979))))) (q (q (q (q (w 0xa5c24585130cde 0xc00d8006803f 0x1600180048037 0x23fc13684bf1259) (w 0x4542918007126e 0x1426b81270bf2 0x2400780030732 0x162f7800300de)) (q (w 0x49c19d85350031 0xc02a818b08e6 0xf5c00f4009801e 0x13e408d40198e9a) (w 0x3c0d2873f040e 0x40200fc0030162 0x8e07580ff00f2 0x1a014ca5706f5))) (q (q (w 0xeac00c402b812a 0x293c02d84f917d6 0x11cc0078001004a 0x74011802b0006) (w 0xb4400186430e7e 0x24168801f0012 0xf7c0cd4019800a 0x11404f8139006e)) (q (w 0x2d427c84c10756 0x233400080250022 0x1cfc00e8093019e 0x59c00780070c86) (w 0xec001800505a2 0x13e42d8874c8023 0x3c001873f0236 0x6400482d10022)))) (q (q (q (w 0x25c0fe4009800a 0x3c02a84730676 0x5c01c40118006 0x1cfc049801309ea) (w 0x5e00780030c86 0x14004801105a2 0x24c27a8b808033 0x534321873f040e)) (q (w 0x6400180b1001e 0x24002801105a2 0x4c2f980388023 0x3c00186430126) (w 0x443ea82d1002e 0x1a004c0050012 0x2456e8869140a 0x462fe88fe8013))) (q (q (w 0x24008826f000d 0x1b401140118be2 0xf1c59a887c8027 0xcc400788ff0002) (w 0x19d430c40178006 0x9842cd81c70066 0xa43aa87750282 0x336c49d84bd051a)) (q (w 0x18dc2db80071056 0xc0b082970cc2 0x584009800505a2 0x9e400282d10006) (w 0xb4400180e1002e 0x4400280070012 0x4085805a8027 0xc19881610026)))))) (q (q (q (q (w 0x1400882d1001e 0x35c00d89868003 0x6c4b1401381fe 0x408080ff0026) (w 0x2334000c0090022 0x4c101803c8027 0x23840ba88d914da 0xc00088d511a6)) (q (w 0x261a000c0090022 0x138c27940138612 0x101c1018071135a 0x4042f980d9001a) (w 0x1de407580ff01f6 0x72c47f853b0036 0x241c48289131216 0x44003800f0006))) (q (q (w 0x83c49d40178012 0x3200cc27f0e36 0xc00c85f30d6e 0x540094019800e) (w 0x6408080ff01c6 0x1c001801702f2 0x432009c0090022 0xab455884e30bb2)) (q (w 0x101c18a831100e2 0x17cc0298021001a 0x3c00185b7119a 0x236c46a887305a2) (w 0x9fc3cc88d911c2 0xec0204003800e 0x4c46488d30006 0x40048011000a)))) (w 0x9c005800900e6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3920,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1000 82),(R Z1899 u97 97),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z288,(R Z3993 u39 39),Z288,Z288⟩,Z1215,Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z534,Z4068,Z534,Z534⟩,Z1397,Z2276,Z3574⟩,⟨⟨Z719,Z4153,Z719,Z719⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1044,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z342,Z4010,Z342,Z342⟩,Z1247,(R u98 Z2148 98),Z3333⟩,⟨⟨(R Z588 u16 16),Z4093,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1424,(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨(R u18 (R u1 Z838 1) 18),Z1754,Z2654,Z3831⟩⟩,⟨⟨⟨Z174,Z3955,Z174,Z174⟩,(R u94 (R u82 Z1107 82) 94),Z2028,(R u126 Z2992 126)⟩,⟨⟨(R u1 Z417 1),Z4030,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1285,(R Z2195 u59 59),Z3422⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,Z1447,(R u63 Z2385 63),Z3670⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),Z2707,Z3864⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3973 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2067,(R Z3096 u59 59)⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,Z1343,Z2233,Z3495⟩,⟨⟨Z654,(R Z4134 u112 112),Z654,Z654⟩,(R u126 (R u94 Z1536 94) 126),Z2525,Z3756⟩,⟨Z961,Z1850,(R u126 Z2781 126),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R u34 Z1906 34),Z2872⟩,⟨⟨Z305,Z3997,Z305,Z305⟩,Z1227,(R Z2115 u97 97),(R u63 Z3272 63)⟩,⟨⟨Z546,Z4072,Z546,Z546⟩,Z1401,Z2294,Z3579⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4158,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u34 Z1714 34),(R u119 Z2621 119),Z3803⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,Z1955,Z2947⟩,⟨⟨(R Z351 u79 79),Z4017,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1256,(R u98 Z2157 98),Z3341⟩,⟨⟨Z595,(R Z4103 u39 39),Z595,Z595⟩,Z1428,Z2333,Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),Z1777,Z2670,Z3837⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u94 (R u82 Z1119 82) 94),Z2040,(R u126 Z2998 126)⟩,⟨⟨(R u1 Z424 1),Z4035,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1302 18),Z2205,Z3452⟩,⟨⟨Z622,Z4120,Z622,Z622⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 Z2398 63),Z3706⟩,⟨Z926,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3977 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1189,Z2077,Z3117⟩,⟨⟨(R Z510 u66 66),Z4054,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2241,Z3521⟩,⟨⟨(R Z666 u79 79),(R Z4138 u112 112),(R Z666 u79 79),(R Z666 u79 79)⟩,(R u126 (R u94 Z1541 94) 126),Z2541,Z3762⟩,⟨Z969,(R Z1874 u39 39),(R u126 Z2794 126),(R Z3906 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3929,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,(R u34 Z1917 34),(R Z2881 u55 55)⟩,⟨⟨Z317,Z4002,Z317,Z317⟩,Z1231,(R u34 Z2122 34),Z3318⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,Z1407,(R Z2302 u61 61),Z3593⟩,⟨⟨Z815,Z4163,Z815,Z815⟩,(R u98 Z1735 98),Z2630,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,(R u119 Z1994 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z378 u16 16),(R Z4022 u39 39),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1265,(R u98 Z2163 98),Z3380⟩,⟨⟨Z600,(R Z4107 u39 39),Z600,Z600⟩,Z1433,(R u126 Z2361 126),Z3639⟩,⟨(R u82 Z902 82),Z1789,Z2690,Z3842⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3964 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1132,Z2047,Z3071⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),(R Z2220 u123 123),Z3463⟩,⟨⟨Z631,Z4125,Z631,Z631⟩,(R u94 Z1479 94),(R Z2458 u16 16),Z3724⟩,⟨Z940,(R u98 Z1828 98),(R u119 Z2739 119),Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3982,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1196,Z2088,(R Z3121 u123 123)⟩,⟨⟨Z518,Z4058,Z518,Z518⟩,(R Z1388 u95 95),Z2257,Z3539⟩,⟨⟨Z671,Z4143,Z671,Z671⟩,(R u94 Z1547 94),(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u18 Z973 18),Z1882,(R u127 (R u119 Z2837 119) 127),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3933,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨⟨Z330,Z4006,Z330,Z330⟩,Z1236,(R u34 Z2132 34),Z3325⟩,⟨⟨(R Z563 u79 79),Z4083,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1414,Z2320,Z3613⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1740 98),(R Z2644 u123 123),Z3826⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,(R u18 Z1088 18),(R Z2006 u111 111),Z2968⟩,⟨⟨Z404,Z4026,Z404,Z404⟩,Z1277,Z2179,Z3390⟩,⟨⟨Z613,(R Z4111 u39 39),Z613,Z613⟩,Z1439,(R u126 Z2365 126),Z3651⟩,⟨(R u82 Z909 82),(R Z1796 u97 97),Z2695,Z3854⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3969 u39 39) u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1153 u31 31) u55 55),(R Z2059 u112 112),Z3091⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),Z2224,Z3488⟩,⟨⟨Z650,Z4129,Z650,Z650⟩,(R u94 Z1528 94),Z2488,Z3741⟩,⟨Z951,(R u98 Z1838 98),Z2757,Z3896⟩⟩,⟨⟨⟨Z247,Z3986,Z247,Z247⟩,Z1202,Z2096,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z525,Z4062,Z525,Z525⟩,(R (R Z1392 u95 95) u123 123),Z2269,Z3553⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4147,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R (R (R Z1630 u16 16) u30 30) u31 31),(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨(R u18 Z986 18),Z1892,(R u127 (R u119 Z2846 119) 127),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3921,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R Z1901 u97 97),(R u119 Z2855 119)⟩,⟨⟨(R Z298 u66 66),(R Z3994 u39 39),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1222,(R Z2111 u97 97),(R u63 Z3269 63)⟩,⟨⟨Z536,Z4069,Z536,Z536⟩,Z1398,Z2281,Z3575⟩,⟨⟨Z735,Z4154,Z735,Z735⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1046,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z345,Z4012,Z345,Z345⟩,Z1248,(R u98 Z2151 98),Z3335⟩,⟨⟨(R Z590 u16 16),Z4095,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1425,Z2329,Z3618⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,Z2655,Z3832⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,(R u82 Z1108 82),Z2029,Z2994⟩,⟨⟨(R u1 Z420 1),Z4031,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,(R Z2196 u59 59),Z3424⟩,⟨⟨Z619,Z4117,Z619,Z619⟩,Z1464,(R u63 Z2388 63),Z3689⟩,⟨Z917,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3974 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,Z2070,Z3111⟩,⟨⟨Z478,Z4050,Z478,Z478⟩,Z1344,Z2235,Z3496⟩,⟨⟨Z663,(R Z4135 u112 112),Z663,Z663⟩,(R u94 Z1538 94),(R Z2537 u97 97),Z3758⟩,⟨Z963,Z1852,(R u126 Z2787 126),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3925,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u34 Z1910 34),Z2875⟩,⟨⟨Z306,Z3998,Z306,Z306⟩,Z1228,(R Z2116 u97 97),(R u63 Z3273 63)⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,Z1403,(R Z2297 u61 61),Z3581⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4159,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R u34 Z1715 34),Z2623,Z3805⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,Z1985,Z2948⟩,⟨⟨(R Z352 u79 79),Z4018,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1259,(R u98 Z2158 98),Z3352⟩,⟨⟨Z597,(R Z4104 u39 39),Z597,Z597⟩,Z1429,Z2342,Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,Z2673,Z3839⟩⟩,⟨⟨⟨Z186,(R Z3961 u79 79),Z186,Z186⟩,(R u94 (R u82 Z1120 82) 94),Z2041,(R u126 Z3003 126)⟩,⟨⟨(R u1 Z426 1),Z4036,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1303 18),Z2211,Z3456⟩,⟨⟨Z624,Z4121,Z624,Z624⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 Z2401 63),Z3716⟩,⟨Z935,(R u34 Z1814 34),(R u119 Z2729 119),Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3978 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1190,Z2080,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3524⟩,⟨⟨(R Z667 u79 79),(R Z4139 u112 112),(R Z667 u79 79),(R Z667 u79 79)⟩,(R u126 (R u94 Z1542 94) 126),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z970,(R Z1875 u39 39),(R u126 Z2799 126),Z3907⟩⟩⟩,⟨⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z1025,(R u34 Z1918 34),(R Z2883 u55 55)⟩,⟨⟨(R Z322 u39 39),Z4003,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1232,(R u34 Z2125 34),Z3319⟩,⟨⟨(R Z559 u79 79),Z4077,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1411,Z2307,Z3594⟩,⟨⟨Z817,Z4165,Z817,Z817⟩,(R u98 Z1736 98),(R u119 Z2632 119),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u119 Z1996 119),(R Z2962 u123 123)⟩,⟨⟨Z401,Z4023,Z401,Z401⟩,Z1268,Z2170,Z3382⟩,⟨⟨Z604,(R Z4108 u39 39),Z604,Z604⟩,Z1436,Z2362,Z3641⟩,⟨(R u82 Z903 82),Z1790,Z2691,Z3847⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3965 u79 79),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1135,Z2053,Z3085⟩,⟨⟨(R u65 Z446 65),(R Z4041 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3464⟩,⟨⟨Z632,Z4126,Z632,Z632⟩,(R u94 Z1481 94),(R Z2459 u16 16),Z3733⟩,⟨Z941,(R u98 Z1829 98),(R Z2751 u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,Z2089,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z519,Z4059,Z519,Z519⟩,(R (R Z1389 u95 95) u123 123),Z2258,Z3540⟩,⟨⟨Z680,Z4144,Z680,Z680⟩,Z1606,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨(R u18 Z981 18),Z1886,(R u127 (R u119 Z2840 119) 127),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u98 Z1937 98),Z2912⟩,⟨⟨Z332,Z4007,Z332,Z332⟩,Z1239,(R u34 Z2134 34),Z3327⟩,⟨⟨(R Z564 u79 79),(R Z4085 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1420,(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1742 98),Z2647,Z3827⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3952 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1089 18),Z2011,Z2969⟩,⟨⟨Z405,Z4027,Z405,Z405⟩,Z1280,Z2185,Z3397⟩,⟨⟨Z615,(R Z4112 u39 39),Z615,Z615⟩,Z1440,(R u126 Z2374 126),Z3661⟩,⟨(R u82 Z910 82),Z1799,Z2696,Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3970 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2063 u112 112),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4045,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2228,Z3489⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,(R u126 (R u94 Z1530 94) 126),Z2499,Z3745⟩,⟨Z952,(R u98 Z1839 98),Z2769,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3987,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1210,Z2102,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,(R (R Z1393 u95 95) u123 123),(R Z2270 u112 112),Z3559⟩,⟨⟨(R u94 Z700 94),Z4148,(R u94 Z700 94),(R u94 Z700 94)⟩,(R (R Z1631 u16 16) u31 31),Z2594,Z3789⟩,⟨(R u82 Z997 82),Z1893,(R u127 (R u119 Z2847 119) 127),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3922,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R Z1903 u97 97),Z2859⟩,⟨⟨Z300,Z3995,Z300,Z300⟩,Z1225,(R Z2112 u97 97),(R u63 Z3270 63)⟩,⟨⟨Z541,(R Z4070 u112 112),Z541,Z541⟩,Z1399,Z2283,Z3577⟩,⟨⟨(R (R Z745 u16 16) u31 31),Z4155,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3940 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1048,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z347 u79 79),Z4013,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1251,(R u98 Z2152 98),Z3337⟩,⟨⟨Z592,Z4097,Z592,Z592⟩,Z1426,Z2330,Z3619⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1768 u39 39),Z2656,Z3833⟩⟩,⟨⟨⟨Z176,Z3957,Z176,Z176⟩,(R u94 (R u82 Z1113 82) 94),Z2031,Z2995⟩,⟨⟨(R u1 Z421 1),Z4032,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),Z2198,Z3427⟩,⟨⟨Z620,Z4118,Z620,Z620⟩,(R (R Z1468 u30 30) u31 31),(R u63 Z2392 63),Z3690⟩,⟨Z922,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3975 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,Z2074,Z3112⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3500⟩,⟨⟨Z664,(R Z4136 u112 112),Z664,Z664⟩,(R u126 (R u94 Z1539 94) 126),(R Z2538 u97 97),Z3760⟩,⟨Z965,Z1860,(R u126 Z2788 126),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3926,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R u34 Z1911 34),Z2878⟩,⟨⟨Z308,(R Z3999 u112 112),Z308,Z308⟩,Z1229,Z2117,(R u63 Z3274 63)⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,Z1404,(R Z2299 u61 61),Z3589⟩,⟨⟨(R Z750 u31 31),Z4160,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u34 Z1720 34),(R u119 Z2626 119),Z3806⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R u119 Z1987 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z353,Z4019,Z353,Z353⟩,Z1260,(R u98 Z2160 98),Z3353⟩,⟨⟨Z598,(R (R Z4105 u39 39) u112 112),Z598,Z598⟩,Z1430,Z2344,Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,Z2681,Z3840⟩⟩,⟨⟨⟨Z187,(R Z3962 u79 79),Z187,Z187⟩,Z1129,Z2043,(R u126 Z3004 126)⟩,⟨⟨Z429,(R Z4038 u39 39),Z429,Z429⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3460⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,(R (R Z1473 u31 31) u61 61),Z2446,Z3719⟩,⟨Z936,(R u98 Z1826 98),Z2736,Z3882⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3979 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,Z2083,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z513,(R Z4056 u112 112),Z513,Z513⟩,Z1370,Z2252,Z3536⟩,⟨⟨(R Z668 u79 79),Z4141,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u126 (R u94 Z1545 94) 126),(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨(R u18 Z971 18),Z1880,Z2802,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3931 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1027,(R u34 Z1922 34),(R Z2884 u55 55)⟩,⟨⟨(R Z323 u39 39),Z4004,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1233,(R u34 Z2128 34),Z3321⟩,⟨⟨(R Z560 u79 79),(R Z4079 u39 39),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1412,Z2309,Z3595⟩,⟨Z820,(R u98 Z1737 98),(R u119 Z2633 119),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3949 u39 39),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R u119 Z2000 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z402,Z4024,Z402,Z402⟩,Z1273,Z2172,Z3384⟩,⟨⟨Z611,(R Z4109 u39 39),Z611,Z611⟩,Z1437,(R u126 Z2363 126),Z3642⟩,⟨(R u82 Z906 82),Z1792,Z2692,Z3848⟩⟩,⟨⟨⟨Z194,(R Z3966 u79 79),Z194,Z194⟩,Z1141,Z2056,Z3086⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 (R u82 Z1325 82) 94),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨⟨Z633,Z4127,Z633,Z633⟩,(R (R Z1499 u95 95) u125 125),(R Z2460 u16 16),Z3735⟩,⟨Z948,(R u98 Z1836 98),Z2753,Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,Z2091,(R u126 Z3220 126)⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,(R (R Z1390 u95 95) u123 123),Z2259,Z3542⟩,⟨⟨(R Z693 u16 16),Z4145,(R Z693 u16 16),(R Z693 u16 16)⟩,(R (R Z1628 u30 30) u31 31),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨(R u18 Z983 18),Z1887,(R u127 (R u119 Z2841 119) 127),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3935,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,(R u98 Z1938 98),Z2920⟩,⟨⟨Z333,Z4008,Z333,Z333⟩,Z1242,(R u34 Z2135 34),Z3328⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,Z1421,(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2652,Z3829⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,(R u18 Z1095 18),Z2025,(R Z2990 u62 62)⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,Z1282,(R Z2191 u59 59),Z3399⟩,⟨⟨Z616,Z4114,Z616,Z616⟩,Z1441,(R u126 Z2375 126),Z3663⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),Z2700,Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3971 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),Z2064,(R Z3093 u59 59)⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,(R u94 (R u82 Z1332 82) 94),Z2229,Z3491⟩,⟨⟨Z652,Z4131,Z652,Z652⟩,(R u126 (R u94 Z1533 94) 126),Z2511,Z3747⟩,⟨Z953,(R u98 Z1840 98),(R Z2778 u62 62),Z3899⟩⟩,⟨⟨⟨Z275,Z3988,Z275,Z275⟩,Z1213,Z2103,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z530,Z4065,Z530,Z530⟩,Z1394,(R Z2271 u112 112),Z3560⟩,⟨⟨(R u94 Z703 94),Z4149,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u94 Z1646 94),Z2597,Z3792⟩,⟨(R u82 Z998 82),Z1894,(R u127 (R u119 Z2849 119) 127),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),Z1905,Z2871⟩,⟨⟨Z302,Z3996,Z302,Z302⟩,Z1226,(R Z2114 u97 97),(R u63 Z3271 63)⟩,⟨⟨Z542,Z4071,Z542,Z542⟩,Z1400,Z2285,Z3578⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4156,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1051,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z350 u79 79),Z4014,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1254,(R u98 Z2154 98),Z3339⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,Z1427,Z2331,Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1769 u39 39),Z2665,Z3835⟩⟩,⟨⟨⟨Z184,Z3958,Z184,Z184⟩,(R u82 Z1114 82),(R Z2034 u39 39),(R u126 Z2997 126)⟩,⟨⟨(R u1 Z423 1),Z4034,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),Z2200,Z3437⟩,⟨⟨Z621,Z4119,Z621,Z621⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2394 63),Z3697⟩,⟨Z924,(R u34 Z1812 34),(R (R Z2724 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3976 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,Z2076,Z3113⟩,⟨⟨Z497,(R Z4053 u39 39),Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3505⟩,⟨⟨(R Z665 u79 79),(R Z4137 u112 112),(R Z665 u79 79),(R Z665 u79 79)⟩,(R u94 Z1540 94),(R Z2539 u97 97),Z3761⟩,⟨Z966,Z1872,(R u126 Z2793 126),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3928 u39 39),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u34 Z1916 34),(R Z2880 u55 55)⟩,⟨⟨Z314,(R Z4000 u112 112),Z314,Z314⟩,Z1230,(R u34 Z2119 34),Z3317⟩,⟨⟨Z554,Z4075,Z554,Z554⟩,Z1406,(R Z2300 u61 61),Z3591⟩,⟨⟨Z814,Z4162,Z814,Z814⟩,(R u34 (R Z1729 u2 2) 34),(R u119 Z2627 119),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1071,(R u119 Z1990 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z377 u16 16),Z4020,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1262,(R u98 Z2161 98),Z3375⟩,⟨⟨Z599,(R Z4106 u39 39),Z599,Z599⟩,Z1432,(R Z2354 u62 62),Z3637⟩,⟨(R u82 Z901 82),Z1781,Z2682,Z3841⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3963 u79 79),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1130,Z2044,Z3015⟩,⟨⟨(R u65 Z440 65),Z4039,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 (R u82 Z1319 82) 94),(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨⟨Z630,(R Z4124 u112 112),Z630,Z630⟩,(R u94 Z1478 94),Z2456,Z3722⟩,⟨Z937,(R u98 Z1827 98),(R u119 Z2738 119),Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3981,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2086,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z517,Z4057,Z517,Z517⟩,Z1381,Z2253,Z3538⟩,⟨⟨(R Z670 u79 79),Z4142,(R Z670 u79 79),(R Z670 u79 79)⟩,(R u126 (R u94 Z1546 94) 126),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R u18 Z972 18),Z1881,(R u127 (R u119 Z2834 119) 127),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3932,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,(R u98 Z1932 98),(R u119 Z2888 119)⟩,⟨⟨Z329,Z4005,Z329,Z329⟩,Z1235,(R u34 Z2131 34),Z3323⟩,⟨⟨(R Z561 u79 79),Z4081,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1413,Z2311,Z3596⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1739 98),(R u119 Z2639 119),Z3823⟩⟩,⟨⟨⟨Z139,Z3950,Z139,Z139⟩,(R u18 Z1083 18),(R u119 Z2003 119),Z2965⟩,⟨⟨Z403,(R Z4025 u112 112),Z403,Z403⟩,Z1274,Z2174,Z3385⟩,⟨⟨Z612,(R Z4110 u39 39),Z612,Z612⟩,Z1438,Z2364,Z3644⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),Z2693,Z3849⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3967 u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1151 u31 31) u55 55),(R Z2058 u112 112),Z3087⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),Z2223,Z3467⟩,⟨⟨Z634,Z4128,Z634,Z634⟩,(R u94 Z1527 94),(R Z2461 u16 16),Z3739⟩,⟨Z949,(R u98 Z1837 98),Z2756,Z3895⟩⟩,⟨⟨⟨Z244,Z3985,Z244,Z244⟩,Z1200,Z2093,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨Z524,Z4061,Z524,Z524⟩,(R Z1391 u123 123),Z2265,Z3543⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4146,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R (R (R Z1629 u16 16) u30 30) u31 31),(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨(R u18 Z985 18),Z1888,(R u127 (R u119 Z2843 119) 127),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R u98 Z1942 98),Z2932⟩,⟨⟨Z336,Z4009,Z336,Z336⟩,Z1245,(R u98 Z2145 98),Z3331⟩,⟨⟨Z574,Z4091,Z574,Z574⟩,Z1423,(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2653,Z3830⟩⟩,⟨⟨⟨Z173,Z3954,Z173,Z173⟩,(R u82 Z1103 82),Z2026,(R Z2991 u62 62)⟩,⟨⟨(R u1 Z411 1),Z4029,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1283,(R Z2193 u59 59),Z3408⟩,⟨⟨Z617,(R Z4115 u112 112),Z617,Z617⟩,Z1446,(R Z2377 u112 112),Z3665⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),Z2706,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3972 u79 79) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z2065,(R Z3094 u59 59)⟩,⟨⟨Z466,Z4047,Z466,Z466⟩,Z1341,Z2230,Z3493⟩,⟨⟨Z653,(R Z4133 u112 112),Z653,Z653⟩,(R u126 (R u94 Z1535 94) 126),Z2513,Z3749⟩,⟨Z960,(R u98 Z1841 98),(R Z2779 u62 62),Z3900⟩⟩,⟨⟨⟨Z277,Z3991,Z277,Z277⟩,Z1214,Z2106,(R u63 Z3235 63)⟩,⟨⟨Z531,(R Z4067 u39 39),Z531,Z531⟩,Z1395,(R Z2275 u112 112),Z3572⟩,⟨⟨(R u94 Z716 94),Z4150,(R u94 Z716 94),(R u94 Z716 94)⟩,(R (R Z1657 u95 95) u128 128),Z2598,Z3793⟩,⟨(R u82 Z999 82),Z1898,(R u127 (R u119 Z2850 119) 127),(R Z3919 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
