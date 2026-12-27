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
private def s2568089 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1417357) (lf 120410953375891) (lf 3375389)) (node (lf 385039) (lf 133602945163411) (lf 122610245066907) (lf 3391835)) (node (lf 31337759285257) (lf 9150449853405299277976) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 56628540203047) (lf 14027399305) (lf 134156727763122) (lf 131957099724906))) (node (node (lf 11208351879) (lf 1071953480082833550) (lf 16443482325) (lf 3359023)) (node (lf 3422740499) (lf 31339772796951) (lf 1859683) (lf 3342697)) (node (lf 7969822190145161576584) (lf 1532085) (lf 132507057873069) (lf 100067235512366)) (node (lf 1035927981128999046) (lf 128656552321162) (lf 2039929) (lf 1035927981128999046))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 122609976631447) (lf 3440955)) (node (lf 46731190542357) (lf 35737953558581) (lf 131407143526599) (lf 3539315)) (node (lf 120409073868939) (lf 1441222253865271344) (lf 70926084186217) (lf 119859250413626)) (node (lf 1400875) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 1400875))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 119311441666201) (lf 3375433)) (node (lf 3691175943) (lf 106115288719513) (lf 132506789404873) (lf 3473791)) (node (lf 106113677893785) (lf 118210990497927) (lf 1085498367919390896) (lf 126458199326806)) (node (lf 102816082649227) (lf 131955422757008) (lf 3195139) (lf 102816082649227)))) (node (node (node (lf 9799024774) (lf 26941189349391) (lf 981902380739747986) (lf 3473695)) (node (lf 95667109314694) (lf 1089971177462849682) (lf 999920078253801626) (lf 3539291)) (node (lf 119307280507029) (lf 172627285393434) (lf 130307900334283) (lf 128653061865496)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 66528306159669) (lf 100617059377319))) (node (node (lf 13356032135) (lf 26941189365777) (lf 48934106587159) (lf 3506479)) (node (lf 10134659219) (lf 1396146674501828630) (lf 15705358563) (lf 3506539)) (node (lf 6107144219) (lf 12953493661) (lf 16175177901) (lf 136351119769646)) (node (lf 7046832169) (lf 7315497035) (lf 70926621024345) (lf 7046832169))) (node (node (lf 5033287691) (lf 132503030849705) (lf 999917878962176150) (lf 3350935)) (node (lf 117108525703317) (lf 35737953558553) (lf 1071984270166999206) (lf 3252619)) (node (lf 981886983818403978) (lf 178126521466952) (lf 13577312604388730732592) (lf 131953878499386)) (node (lf 32438747488267) (lf 183623811153934) (lf 2007277) (lf 32438747488267))) (node (node (lf 918828892453707914) (lf 63225475784723) (lf 1117012018962530504) (lf 3457359)) (node (lf 84023517546404981246148614) (lf 136901614297241) (lf 136905372803273) (lf 100065222246416)) (node (lf 105563922071704) (lf 126457260597382) (lf 64329148424243) (lf 126458467762266)) (node (lf 837765199746654346) (lf 63227757764691) (lf 3350935) (lf 837765199746654346)))) (node (node (node (lf 4764852231) (lf 1360113478899384334) (lf 5973385299) (lf 3195173)) (node (lf 97316510998665) (lf 12416622771) (lf 14832853205) (lf 3408231)) (node (lf 101715631349909) (lf 12550824091) (lf 1071986469458690218) (lf 102265050841116)) (node (lf 127005875314855) (lf 7181393995) (lf 16712114419) (lf 127005875314855))) (node (node (lf 9740205152083120300038) (lf 35737416622097) (lf 1540279456911376406) (lf 3359031)) (node (lf 14161207443) (lf 101717107957911) (lf 57731273252903) (lf 3342701)) (node (lf 6107127827) (lf 1581213) (lf 16175194347) (lf 119858981978166)) (node (lf 15637749927) (lf 14027432139) (lf 13872528070710125068344) (lf 15637749927))) (node (node (lf 13624254603) (lf 132504104607917) (lf 1777753) (lf 3506497)) (node (lf 30238247673875) (lf 66524816023605) (lf 1071983720075411622) (lf 3539321)) (node (lf 10805813397) (lf 14228750536) (lf 132507192107217) (lf 1572928)) (node (lf 10994520702001000833034) (lf 7583965261) (lf 3129472) (lf 10994520702001000833034))) (node (node (lf 139279) (lf 63225878437907) (lf 50033349713947) (lf 3359063)) (node (lf 118207768879239) (lf 106115288604825) (lf 1117024664621465768) (lf 126453501706256)) (node (lf 1417385) (lf 7047159881) (lf 1666395641519685682) (lf 1884262)) (node (lf 3288703019) (lf 50033618214931) (lf 3514795) (lf 3288703019)))) (node (node (node (lf 9597689991) (lf 792729753094504590) (lf 16443416787) (lf 3326245)) (node (lf 7674638256168252850316) (lf 1515701) (lf 14832738461) (lf 3539303)) (node (lf 6789122479188201341064) (lf 12953542829) (lf 1941613) (lf 126454307012636)) (node (lf 127005338427527) (lf 120410282221707) (lf 16443662517) (lf 127005338427527))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 122610110881991) (lf 3506487)) (node (lf 7748434236364146507923) (lf 101167352135830) (lf 1612345298024710182) (lf 3482023)) (node (lf 50031738707987) (lf 1581121) (lf 16040943791) (lf 131953610063926)) (node (lf 12416524425) (lf 15906513101) (lf 136905641107641) (lf 12416524425))) (node (node (lf 11476885643) (lf 132503030800529) (lf 12691900403601361141784) (lf 3195205)) (node (lf 47832447000599) (lf 106115288719541) (lf 62129454243881) (lf 3359103)) (node (lf 19193348110) (lf 6912925767) (lf 132507057856721) (lf 133053792796736)) (node (lf 96218878664843) (lf 7583965201) (lf 8658034753) (lf 96218878664843))) (node (node (lf 3154239499) (lf 133602945179827) (lf 1558295504352788506) (lf 3490135)) (node (lf 819738705199775878) (lf 7084382990303170461848) (lf 1925227) (lf 136349106503696)) (node (lf 1368103) (lf 15638012103) (lf 134706483585203) (lf 2031736)) (node (lf 1417387) (lf 120410953392339) (lf 3277077) (lf 1417387))))) (node (node (node (node (lf 1138823) (lf 1941677) (lf 133605092909203) (lf 3359007)) (node (lf 96216999387275) (lf 133603213598867) (lf 122610245001371) (lf 3440987)) (node (lf 10330573011789929414664) (lf 1531963) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 56628003266567) (lf 15638143177) (lf 1099011914909499570) (lf 136355146301546))) (node (node (lf 13355835527) (lf 1071952929991475342) (lf 16443416725) (lf 3408175)) (node (lf 5570224147) (lf 31339772698647) (lf 63229100089443) (lf 3391851)) (node (lf 7969822190145161560200) (lf 12550774941) (lf 15906726093) (lf 105564793733166)) (node (lf 1384489) (lf 1679437) (lf 70926621122665) (lf 1384489))) (node (node (lf 1138699) (lf 132503030849709) (lf 118211661586583) (lf 3473723)) (node (lf 10182981059645553156114) (lf 31339772813337) (lf 131407143526567) (lf 3277173)) (node (lf 837755303000948874) (lf 12953526433) (lf 62129722695729) (lf 1523770)) (node (lf 32438747504683) (lf 5436399631) (lf 136904768684216) (lf 32438747504683))) (node (node (lf 112710479093899) (lf 63225610018867) (lf 136903762043033) (lf 3359055)) (node (lf 5838659591) (lf 136902151184567) (lf 132506789404841) (lf 3506559)) (node (lf 106113677893777) (lf 127007083520135) (lf 1085498367650955440) (lf 128657222615126)) (node (lf 129205167055019) (lf 131955422724240) (lf 3260675) (lf 129205167055019)))) (node (node (node (lf 1105927) (lf 26941189316623) (lf 1089988771796639890) (lf 3490079)) (node (lf 88520417992841) (lf 1089973376486105234) (lf 990912328639266970) (lf 3318163)) (node (lf 88520954929289) (lf 172627285327898) (lf 130307900334251) (lf 131951596797976)) (node (lf 96218610196615) (lf 1663051) (lf 66528305913909) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 62125695688749) (lf 47834326425623) (lf 3522863)) (node (lf 12013707411) (lf 1396146674501730326) (lf 16242229475) (lf 3539307)) (node (lf 32437539397643) (lf 1581237) (lf 132507057627309) (lf 102266795671606)) (node (lf 11879653543) (lf 6241787981) (lf 70926621024313) (lf 11879653543))) (node (node (lf 2885902347) (lf 106114751783057) (lf 972895731106496662) (lf 3375425)) (node (lf 954862087519248530) (lf 66524816023607) (lf 8781695141208057757862) (lf 3375481)) (node (lf 1279072873654468628) (lf 1679561) (lf 13577380161132188794928) (lf 133053390143546)) (node (lf 58827831894059) (lf 183623811121166) (lf 2007261) (lf 58827831894059))) (node (node (lf 1171471) (lf 32439284424723) (lf 977398781112287384) (lf 3490127)) (node (lf 100615582834835) (lf 106115288703129) (lf 136905372803241) (lf 102264245534736)) (node (lf 105563922071696) (lf 126458200121478) (lf 63228563054643) (lf 128657491050586)) (node (lf 1053937981860438154) (lf 63228026200147) (lf 3416479) (lf 1053937981860438154)))) (node (node (node (lf 2617434119) (lf 1360112928808026126) (lf 7852433491) (lf 3227941)) (node (lf 114910844559501) (lf 1482931) (lf 14832853197) (lf 3424615)) (node (lf 119307817394325) (lf 12550758555) (lf 1071986469458493610) (lf 105563585773596)) (node (lf 127004935774343) (lf 6107521035) (lf 136905641320661) (lf 127004935774343))) (node (node (lf 84122371432583) (lf 62126769446959) (lf 1540278906820018198) (lf 3408183)) (node (lf 12013756563) (lf 100617327796375) (lf 1612345848116297798) (lf 3285391)) (node (lf 3959644171) (lf 1482909) (lf 16175194343) (lf 1490998)) (node (lf 12416589993) (lf 14832738507) (lf 13872528070709319761976) (lf 12416589993))) (node (node (lf 10403045515) (lf 132503030833297) (lf 66526426882133) (lf 3522881)) (node (lf 1677910023) (lf 35737953443865) (lf 1908841) (lf 3187075)) (node (lf 8117288054694580748428) (lf 1630279) (lf 132507192074449) (lf 126456722931776)) (node (lf 10994736874783114616842) (lf 5436448785) (lf 1958111) (lf 10994736874783114616842))) (node (node (lf 3154255887) (lf 11289668611578937106450) (lf 1558296054712647754) (lf 3408215)) (node (lf 118209782161559) (lf 136902151184553) (lf 1080992019110232232) (lf 128652524994576)) (node (lf 1482921) (lf 99135754527527676485877768) (lf 1666395090623021106) (lf 1917034)) (node (lf 7315234859) (lf 63227757748243) (lf 3547567) (lf 7315234859)))) (node (node (node (lf 11208302727) (lf 1071953480082866342) (lf 14832836821) (lf 3211559)) (node (lf 7674638256168252850312) (lf 2007221) (lf 995415378645057692) (lf 3178857)) (node (lf 7969714099905612644488) (lf 12953542813) (lf 1639371844329504812) (lf 128653330300956)) (node (lf 127005875298439) (lf 129206375243915) (lf 16712114389) (lf 127005875298439))) (node (node (lf 110512261243017) (lf 62126769446953) (lf 122610110881943) (lf 3522871)) (node (lf 15944596496403) (lf 101167352037526) (lf 131407277777123) (lf 3391859)) (node (lf 120407060603027) (lf 175926222979120) (lf 16040911023) (lf 136351656640566)) (node (lf 15637881001) (lf 14027432077) (lf 136905574121688) (lf 15637881001))) (node (node (lf 13624369291) (lf 132504104607889) (lf 136903762043093) (lf 3227973)) (node (lf 3691175955) (lf 101717107974297) (lf 66527500754985) (lf 3383707)) (node (lf 19193315342) (lf 5839052807) (lf 132506789224625) (lf 136352327729216)) (node (lf 129204361732267) (lf 132505178579089) (lf 8657969217) (lf 129204361732267))) (node (node (lf 3154239495) (lf 133603213615283) (lf 122610379350227) (lf 3539287)) (node (lf 963853893275631750) (lf 9150449853405433594024) (lf 59930564976683) (lf 100065759117336)) (node (lf 30239724216359) (lf 13490512009) (lf 133605898215603) (lf 128658296356966)) (node (lf 15906218155) (lf 133605092925651) (lf 3211543) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 133605361344659) (lf 3408159)) (node (lf 96216999387271) (lf 837769598330101906) (lf 999920078253867210) (lf 3473755)) (node (lf 10330573028832560988180) (lf 32439015923739) (lf 131407546245347) (lf 1245208)) (node (lf 10846928735012546469894) (lf 14564270217) (lf 133605831098546) (lf 133057014022256))) (node (node (lf 11208417415) (lf 1450033) (lf 9003002018649834406036) (lf 3440943)) (node (lf 5570256915) (lf 11437233557518980268054) (lf 194621209395299) (lf 3441003)) (node (lf 1269787) (lf 1532077) (lf 15906726061) (lf 1425454)) (node (lf 7046766631) (lf 5436448843) (lf 70926621122649) (lf 7046766631))) (node (node (lf 1812062219) (lf 106114751783081) (lf 122609976533143) (lf 3506491)) (node (lf 86321931657363) (lf 66524279136309) (lf 127008828350631) (lf 3309941)) (node (lf 981870491076804746) (lf 12953460897) (lf 70926084186161) (lf 126456320278586)) (node (lf 58827026571307) (lf 5033746447) (lf 1121530463204868280) (lf 58827026571307))) (node (node (lf 95118293082253) (lf 32439150206995) (lf 136903762026649) (lf 3408207)) (node (lf 5838921751) (lf 101717107875993) (lf 136904835915977) (lf 3539327)) (node (lf 106113677861009) (lf 127008023044231) (lf 1085497268139327664) (lf 133055269191766)) (node (lf 129204361715851) (lf 1728595) (lf 3293443) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 1360113478899417126) (lf 1089990970819895442) (lf 3522847)) (node (lf 114908697059465) (lf 7852204085) (lf 999919527894007962) (lf 3514795)) (node (lf 119307817394327) (lf 1414162721943142426) (lf 129207851638955) (lf 136349643374616)) (node (lf 127005338443943) (lf 6107537483) (lf 1675403390463148084) (lf 127005338443943))) (node (node (lf 13745036271623) (lf 35737416622121) (lf 1540279456911474758) (lf 3277107)) (node (lf 10403111059) (lf 1396146124410372118) (lf 16242262243) (lf 3178861)) (node (lf 50031738724379) (lf 12953428125) (lf 15906480301) (lf 105565330604086)) (node (lf 12416524455) (lf 7315529805) (lf 13872528070710125199448) (lf 12416524455))) (node (node (lf 5033385995) (lf 132504104607919) (lf 999917878962077846) (lf 3440961)) (node (lf 954862087519273109) (lf 66524279136281) (lf 1044962122311188646) (lf 3424633)) (node (lf 10805813403) (lf 1745097) (lf 13577380161131920359472) (lf 136351925076026)) (node (lf 58827026554891) (lf 183623408467982) (lf 1941725) (lf 58827026554891))) (node (node (lf 25839664226315) (lf 63225878470707) (lf 1117012018828214424) (lf 3539279)) (node (lf 118207768879251) (lf 136902151184565) (lf 132506789159081) (lf 105562780467216)) (node (lf 434221) (lf 1646665) (lf 1666395641519816786) (lf 131956025983066)) (node (lf 1053944578930204810) (lf 63227623530515) (lf 3449251) (lf 1053944578930204810)))) (node (node (node (lf 4764917767) (lf 97318524510375) (lf 14564368595) (lf 3260709)) (node (lf 6493974569610265067656) (lf 12148170901) (lf 14832853149) (lf 3457383)) (node (lf 101715094446217) (lf 102816283967642) (lf 1062978719843958954) (lf 119857237147676)) (node (lf 100617059360903) (lf 7181262859) (lf 136905641320629) (lf 100617059360903))) (node (node (lf 92919001325703) (lf 62125695688721) (lf 122610110882003) (lf 3424567)) (node (lf 14161240211) (lf 828762948696850582) (lf 1612345848116297766) (lf 3375473)) (node (lf 6107127819) (lf 1417373) (lf 16175194287) (lf 126456051843126)) (node (lf 11879653513) (lf 15906480331) (lf 136905641238745) (lf 11879653513))) (node (node (lf 11476787339) (lf 106114751733905) (lf 66526426882121) (lf 3547567)) (node (lf 3691192343) (lf 66524816023593) (lf 66528037642343) (lf 3219847)) (node (lf 1812127759) (lf 5839069255) (lf 132507192074417) (lf 128655746220096)) (node (lf 10994736881380184383498) (lf 7583965257) (lf 1949918) (lf 10994736881380184383498))) (node (node (lf 3154239499) (lf 102816619602099) (lf 1558296054712647706) (lf 3424599)) (node (lf 118209782145171) (lf 136902151184537) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 1482925) (lf 14027399367) (lf 134706483716307) (lf 1966192)) (node (lf 7315267629) (lf 63228026183699) (lf 3383707) (lf 7315267629)))) (node (node (node (lf 13355786375) (lf 8781442908838841073806) (lf 16443449557) (lf 3244331)) (node (lf 7674638256168252833928) (lf 1499191) (lf 14967070935) (lf 3211625)) (node (lf 7969822190145161576596) (lf 1581243) (lf 16175177963) (lf 131951865233436)) (node (lf 819750800968704134) (lf 129207314768011) (lf 16712114357) (lf 819750800968704134))) (node (node (lf 900803498022609030) (lf 62126769446929) (lf 119311441649815) (lf 3359035)) (node (lf 46732801122323) (lf 100617260679318) (lf 128108608643271) (lf 3424627)) (node (lf 120407060603019) (lf 175930450911288) (lf 1080995317913796782) (lf 105565599039546)) (node (lf 15637749897) (lf 15906611405) (lf 136905574121656) (lf 15637749897))) (node (node (lf 13624500363) (lf 8855301943827497320616) (lf 119311441764505) (lf 3293509)) (node (lf 5838659603) (lf 136901614297269) (lf 13282196226605859799080) (lf 3408255)) (node (lf 157231907782670) (lf 6912794631) (lf 1085498367919587536) (lf 119861129461846)) (node (lf 129205167038635) (lf 132505178546321) (lf 3162371) (lf 129205167038635))) (node (node (lf 122887) (lf 102816619585683) (lf 121510733439179) (lf 3211609)) (node (lf 963870385950048390) (lf 9150449853405433594008) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 56628003282983) (lf 14564335817) (lf 134156727894226) (lf 131956831289446)) (node (lf 1450157) (lf 133605361361107) (lf 3424537) (lf 1450157))))) (node (node (node (node (lf 1204363) (lf 26941189349415) (lf 1089990970954121427) (lf 3440927)) (node (lf 79174434898054) (lf 1089973376620331187) (lf 999920078253867162) (lf 3490139)) (node (lf 10330573028832560988168) (lf 172627285393450) (lf 131407546245323) (lf 126454038577176)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 2007157) (lf 136355548954736))) (node (node (lf 13355901063) (lf 35737416622125) (lf 1761367) (lf 3457327)) (node (lf 5570453523) (lf 1396146674501828646) (lf 133606435250403) (lf 3457387)) (node (lf 3959660571) (lf 1532061) (lf 16175177933) (lf 131953073193006)) (node (lf 3825606697) (lf 6241755211) (lf 70926621122617) (lf 3825606697))) (node (node (lf 2885804043) (lf 97318524493969) (lf 999917878962176198) (lf 3522875)) (node (lf 99516339658901) (lf 35737953558569) (lf 1071984270166999238) (lf 3342709)) (node (lf 981886983818403986) (lf 106115221553312) (lf 70926084153393) (lf 128655343566906)) (node (lf 58827831877675) (lf 183623811153990) (lf 16443613405) (lf 58827831877675))) (node (node (lf 774704907479523466) (lf 63225878454323) (lf 136903761928345) (lf 3440975)) (node (lf 47832446984199) (lf 136901614297257) (lf 136904835915945) (lf 95667175669776)) (node (lf 88521156264080) (lf 117661167575174) (lf 1990771) (lf 1785946)) (node (lf 129205167022219) (lf 50033618231379) (lf 3326211) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 1360113478899417102) (lf 1744981) (lf 3178789)) (node (lf 114909770817679) (lf 11363716797751741530132) (lf 1810525) (lf 3342691)) (node (lf 119307280507017) (lf 12550824107) (lf 1071986469458690250) (lf 100066027552796)) (node (lf 100616656707719) (lf 7181279307) (lf 1675405039931916340) (lf 100616656707719))) (node (node (lf 40133852274697) (lf 62125695688745) (lf 1540279456911474710) (lf 3391797)) (node (lf 12013723795) (lf 101717107957927) (lf 1892455) (lf 3244397)) (node (lf 3959644179) (lf 1581229) (lf 1080994218401956012) (lf 117659958689846)) (node (lf 11342766217) (lf 7315628109) (lf 13872528070710125199416) (lf 11342766217))) (node (node (lf 9597722763) (lf 132503030849681) (lf 999917328870719638) (lf 3473729)) (node (lf 1237015) (lf 35737953542169) (lf 1071984270166769830) (lf 3449251)) (node (lf 10537361557) (lf 1745101) (lf 132507192107241) (lf 119859653066816)) (node (lf 58827831861259) (lf 1712209) (lf 16376496348) (lf 58827831861259))) (node (node (lf 3154255887) (lf 63225610002451) (lf 1794139) (lf 3342675)) (node (lf 100615582834823) (lf 136901614280857) (lf 136904835670185) (lf 1179664)) (node (lf 160532187676712) (lf 7047028807) (lf 1666395641519816754) (lf 136354072559706)) (node (lf 1417261) (lf 63228026216531) (lf 3482023) (lf 1417261)))) (node (node (node (lf 4765048839) (lf 97318524477583) (lf 14832804051) (lf 3309861)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 14832803997) (lf 3506535)) (node (lf 119307817394313) (lf 12953542837) (lf 1071985919098699946) (lf 1277980)) (node (lf 127005875364007) (lf 129207314784459) (lf 16443662549) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 119311441748119) (lf 3473719)) (node (lf 14161436819) (lf 101167352135846) (lf 1612345848116068390) (lf 3457393)) (node (lf 6107389979) (lf 864793395117523100) (lf 16040943847) (lf 128655075131446)) (node (lf 15637815465) (lf 14832771277) (lf 136905641238713) (lf 15637815465))) (node (node (lf 13624270987) (lf 132504104607913) (lf 66526426882073) (lf 3178821)) (node (lf 5838675991) (lf 66524816023577) (lf 62129454243913) (lf 3416479)) (node (lf 19193348118) (lf 6912811079) (lf 132507191877809) (lf 131954281152576)) (node (lf 102816082665643) (lf 5436416017) (lf 8658034801) (lf 102816082665643))) (node (node (lf 122891) (lf 100617462112403) (lf 1558296054712582170) (lf 3473751)) (node (lf 118209782145159) (lf 136901614182553) (lf 1117024664621220008) (lf 133050571571216)) (node (lf 12081004712) (lf 14564270279) (lf 134706483716275) (lf 1982578)) (node (lf 11879686315) (lf 12470512453668838203410) (lf 3211529) (lf 11879686315)))) (node (node (node (lf 10134610055) (lf 1071953480082866318) (lf 14564368533) (lf 3309867)) (node (lf 1812127763) (lf 31339772796967) (lf 14967062742) (lf 3309929)) (node (lf 7969822186296669536392) (lf 12550840477) (lf 132507057873101) (lf 136349911810076)) (node (lf 1035923583082487942) (lf 119860459298954) (lf 1117027414004367540) (lf 1035923583082487942))) (node (node (lf 900812294115631238) (lf 106114751783085) (lf 122609976631495) (lf 3391803)) (node (lf 29139004497941) (lf 1515577) (lf 128108608643239) (lf 3473779)) (node (lf 120409073868947) (lf 175930450911280) (lf 1974385) (lf 117660227125306)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 136905573990584) (lf 8560118009301034123400))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 136903762043081) (lf 3342661)) (node (lf 47832446984211) (lf 106115288719529) (lf 136905372803303) (lf 3441023)) (node (lf 88521223381137) (lf 127008023060679) (lf 1085498367919587504) (lf 1753174)) (node (lf 129204227498123) (lf 114912656949392) (lf 3187075) (lf 129204227498123))) (node (node (lf 3154239495) (lf 133603213631667) (lf 122610245066955) (lf 3359067)) (node (lf 1253401) (lf 9150449853405433495704) (lf 1630362445917470762) (lf 105563317338136)) (node (lf 30239724199943) (lf 15638077641) (lf 134156727894194) (lf 136354877866086)) (node (lf 15906250925) (lf 133605361377491) (lf 3490073) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c923c4c3ff088d 0x1c8a3c5c6ef046a 0x1bb2391c235047a 0x1b9e39186e70466) (w 0x180a391c37d06a1 0x1e3e325878d8db6 0x1b3c312479182ae 0x1de23cac6930f27)) (q (w 0x192a3cbc77109aa 0x4dc0ab47998db6 0x194e2f986528f37 0x182c1a085f10ca1) (w 0x1b3636786cc8f3b 0x4dc3a1479f8c9a 0x1e8e25384c68f43 0x1882230c46106a1))) (q (q (w 0x13542d647a58db6 0x1da409b87448f4f 0x17d436c85d08f53 0x1eae36d86ca8beb) (w 0x18f23d6c6db0db1 0x17bc34a463d8db6 0xae23d7c4b90d2b 0x1eb436547b1835a)) (q (w 0x1e9c3d9c5d10f5b 0x18863cc86208f6b 0xae23d5c7ab0c61 0x6c427b47b7857e) (w 0x1eee1ff84848f73 0x1ad23dec3b10e45 0x17cc30647bf8db6 0x4dc3e1c1590f83)))) (q (q (q (w 0x88a3e2c5d10dca 0x60410647c783c6 0x3bc0ca82ba8f93 0x1f362ba850e8f97) (w 0x17423e7c2330681 0x17cc37247d18dc6 0x183630687d38ba2 0x1f5631386b90c11)) (q (w 0x1f5e25c81790579 0x5623ecc0f10899 0x72c10747db826e 0x1f7e14180088fbb) (w 0x11323f0c2cb054d 0x144a3f1c37506fa 0x5623f2c21f00ae 0xa4414247e78faa))) (q (q (w 0x1fae0b087508fd3 0x170a3f6c51d0ab9 0x16442c047ef88c6 0xcfc3c7815a8fe3) (w 0xcc4193873c8fe7 0x1fde27485ba8feb 0xd1a334c6b90cd1 0x1a3433547f984ae)) (q (w 0x18d23fdc6290cd7 0x1b6c33f45ed8bda 0x1ff62f886448cff 0x18143ffc6d70c7d) (w 0x1ff63fe86869003 0x1742401c3270e85 0x1f4c31d46df8dbe 0x118622e84608fa7))))) (q (q (q (q (w 0x189a402c1970435 0x193c10888078bde 0x52400381469013 0x52636d8630828f) (w 0x1962318c7ab0555 0x19f61a4867d0daa 0x182c15585f10c71 0x19d636786748f57)) (q (w 0x19c2405c4310c0e 0x1efc30146718db6 0x20362f686068c07 0x1b82056c0ad01f9) (w 0x189e2e886270d72 0x17cc315480f8422 0x204633a86668c57 0xaf2409c1d9043d))) (q (q (w 0x124c1a84815832e 0x17c62f8860a902f 0x1de240cc4630b7d 0x1ccc3a8881b8596) (w 0x207e32b8348903b 0x17a60b785e90c31 0x86a30cc5910b7d 0x78c289482183c6)) (q (w 0x20963ff86329047 0x15fa413c2ad0612 0x129c28848298b22 0x20b6404833e9057) (w 0x1a0236dc6db0cc5 0x16442dd482f8dae 0x175c2ed875a9063 0x20d633486089067)))) (q (q (q (w 0x175c3bc48378796 0x20ee29385609073 0x20f63a885d90ef1 0x20fe0c684e3099d) (w 0x19da420c32f02ed 0x1e4c31a48438d2a 0x1e4e405815a8c6b 0x199a422c14700bd)) (q (w 0x65c11148478d9e 0xcfc3cc86d89093 0x78411146d98ba2 0x212e26a84b68f33) (w 0x1dca3cec79d02b5 0xa54065484d8946 0x1c5c0948766852b 0x8443ea815a909f))) (q (q (w 0x214e0d8856290a3 0x15842af837f09e9 0x1d14093871890ab 0x1b8e34686e290af) (w 0x18340ad460b8c16 0x20e641c877490b3 0x216e075827d0571 0x21761be83830ac5)) (q (w 0x144a42fc5ef0d6d 0xc2a430c1f90406 0x5cc17e48638396 0x1b3c35e42fd85fe) (w 0x12341d983a085ff 0x6043b44865890e 0xfe41a848678e62 0x21ae325833c90d3)))))) (q (q (q (q (q (w 0x177231ac6350425 0x430786d38da6 0x7140e6886d82de 0x21c636b86ba90df) (w 0x12e2439c1cb0425 0x1b5c348487582f2 0xb2c3aa46918d76 0x188419f48778f06)) (q (w 0x97c15a4879841e 0x177c2ee8000856b 0x177e0fb81ec8bbb 0x18fc43dc6d70c45) (w 0xb24165870c90fb 0x1d340e5872890ff 0x17ce2f986468e53 0x145a323c1810971))) (q (q (w 0x145a440c05900b6 0x1442441c05500ae 0x1efc33148858a3a 0x1adc2f7864e8cc7) (w 0x193e41282a68bdf 0x205a35bc51d0b9d 0x205e24287bf8922 0x121a35dc87b0d75)) (q (w 0x1ae43534825827e 0x221e14d85ce90f7 0x22260fc81fd043d 0x1a8a445c26d0611) (w 0x223631986a38dae 0x882447c4190815 0x18fc1854891848e 0x1b3c35245eb8bd6)))) (q (q (q (w 0x15b427e863f8d7a 0x224e1c281be8d7b 0x132a44ac5f3060d 0x604153489782f2) (w 0xdec1bc81be9133 0x1c9c11886f49137 0x1d6a393c2050466 0xffc246489d859a)) (q (w 0x22863678692913f 0xd42318c6310b5d 0x6dc27a48a38836 0xd4227ac55d0ac2) (w 0xc02452c41d070a 0x105c1a8430182e2 0x22a622b85b0914f 0x22ae3a984a30ea9))) (q (q (w 0x13ca456c4d30b85 0x22be2dd85bf0376 0x67a458c87b0a01 0xaf4459c2b9035a) (w 0x22de14c8346916b 0xd2400086d30cad 0x2ec017802d0caf 0xb608281070182)) (q (w 0x12a2017c2930509 0x21b205dc53b0a72 0x15fa082c26104d6 0x9fc15e41078942) (w 0x1b4e26985bc84c3 0xd1a45cc27f0629 0x10742e748bb83fa 0x22fe27785ba917b))))) (q (q (q (q (w 0xd9a01cc03906a1 0xffc22448c186ee 0x124c1cb84889187 0x1f6623087d8918b) (w 0x16ea463c4210af9 0x16fa464c4ef08be 0x1122465c5bb0376 0x20aa466c44f06ee)) (q (w 0xecc243482b8a6e 0xc440a148cf891a 0x35c0ab48d18166 0x235613f858491a7) (w 0x181213bc2770571 0x20040ac48d78dae 0x16c246dc30911b3 0x195a2d8c5d10f5a))) (q (q (w 0x133a1c6c38d0726 0x15f23d6c37f06ea 0x200418548dd894e 0x121402d83a091bf) (w 0x20340ad48e1890e 0xc142b9480d8552 0x95c2af48e38a06 0x1a0646b868091cb)) (q (w 0x235e09b84770f36 0xf9e1f883e70cad 0x11da1f8c4d30ac5 0x1a12473c3910252) (w 0x55a342c6a70d72 0x6402046a7824e 0x562020c09d0132 0x20404cc5d10c16)))) (q (q (q (w 0x1ae6291850e8c17 0x1602474c27f0afd 0x1f4c15448eb84be 0x23ae2c388ea8fa7) (w 0x2162476c60d02ad 0x202c0ab48ef80e2 0x64427184c89017 0x1744371867891e3)) (q (w 0x18343cd46e38862 0x1b7636e85d091e7 0x63c47ac2e50575 0x197e32f834891ef) (w 0x19e247cc5590b75 0x39437146798d1a 0x23f62f986e491f7 0x18ea47fc5d1061a))) (q (q (w 0x9c224463b8caa 0xda42234655888e 0x940cf49018caa 0xd42481c2b70572) (w 0x3940ab49058a46 0x242626a84b2920f 0xada485c1b30575 0x2c415c490d85be)) (q (w 0x13240d685c2921f 0x9e42bf491189ce 0x196c1a449138b2a 0x132401483668cb7) (w 0x1ee42684915898e 0x137c2dd47b9898e 0x246617182ba922f 0x173a48dc5910af9))))))) (q (q (q (q (q (q (w 0xe2c289491d8b22 0x4dc186491f8382 0x248e17482ba9243 0x1602492c1b109e5) (w 0x11da493c59504f2 0x19741a44929826e 0x12e40d284dc8cbb 0x14c42ea41a58966)) (q (w 0x1a1e34686869257 0x1742496c1410919 0x14c427a48fd91fa 0x3260648424925f) (w 0xe7a498c4910b9d 0x24ce288850f00ba 0x1a4a47ec8fd0611 0xd641e34693908e))) (q (q (w 0x24d626f855c908f 0xada49bc07102b1 0x56249cc2b9004a 0xa5249dc071106e) (w 0x127444f42958156 0x24f62ed8774913f 0x23da3d3c5d70f4d 0x179400048f781de)) (q (w 0x179e2f380008bcb 0x22f0c5e10001 0x183c0b740018bc6 0x183e308816e8bc7) (w 0x5ba308c61302dd 0x185c0b746138c2a 0xa3e317828e82df 0xdca1a4c6590691)))) (q (q (q (w 0x1b942e843738cc2 0x174637085d08c2b 0x17f2147c6d7051d 0x1a342ff45fd8d9e) (w 0x178636a85e08bff 0xd22307c6d50c1d 0x1b2430843498daa 0x185e364865a8c23)) (q (w 0x184a000c6b30001 0x1a2c2f246138d66 0x18be345865c8bcb 0x12ca2f3c6490bcd) (w 0x5541e646499086 0x19d433484790866 0x1b7436f85d1105e 0x196e1c888468cb3))) (q (q (w 0x1fa232ec7ff0611 0x8c1b446618562 0x1a361de85608d17 0x7ae18a81f903d5) (w 0xcfa359c5f50c95 0x17bc2a546c98ca6 0x1b561cc84888d9f 0x13d236bc8110799)) (q (w 0x105c46344f58a4e 0x15fc20c85848dc3 0x210e41a81588dcb 0x14cc2ea4847879a) (w 0x24fe101852e918f 0x10224a0c82f0db9 0x2dc20449438162 0x1b3e367833e928b))))) (q (q (q (q (w 0xc2a4a3c6b30681 0x179c33748d991b2 0x97c1f285808cdf 0x210e42183c89293) (w 0x41a4a5c07107b2 0x97c3db410784be 0x25360d582b68f6f 0x5da4a7c6530679)) (q (w 0xcf24a8c2ed05e6 0x8400446b38d66 0x25562c3856c92a7 0x1a8234fc62f0d3d) (w 0x21c42b649578bce 0x256e28e893292b3 0x10b427e887b0ced 0xfbc1c883590946))) (q (q (w 0x24fe49f85ce92bb 0x166c2e7495f8b36 0xf941c5848492c3 0x25961f2844892c7) (w 0x17be1a085ef0a99 0x1a0a2cfc29b0b3d 0x167c2e7496785fe 0x25a61d9850e8b3f)) (q (w 0x25ae24b849906a1 0x3262cb83fb0191 0x23d2358c5e90d61 0x106c45e48f58322) (w 0x111c058840c917b 0x1384263496d889a 0x157a4b7c35f0a66 0x1e8a4b8c56106fe)))) (q (q (q (w 0x129c28747a38a6e 0x16cc146858c92e7 0x165c1fd857c8b1b 0x16362c685ac92eb) (w 0x16b613c85990afd 0xeae1d583a7078d 0x143a4bbc1fd0abd 0x5da4bcc51f072e)) (q (w 0x14c43f6497b8652 0x25f61a9844c8fdb 0xe9e1d783a709f9 0x17521d7c1f903d1) (w 0xd8c268497f8a6e 0xde426443638336 0x1f3435b498189a2 0x24ca3e6c5310a3a))) (q (q (w 0x25ce25389730766 0x260e18a82930511 0x26161be83830fd9 0x25924c3c3590859) (w 0xf942b84965819e 0x2d41d084889313 0xe86470840b000e 0x32a4c5c27f056d)) (q (w 0x2a609081230152 0x74e308861d03a5 0x173a308c0290339 0x1844263461d8a4e) (w 0xa4414546118992 0xd024c6c2bd0576 0x116c1a8498f857e 0x1640f4499188be)))))) (q (q (q (q (q (w 0x131c1bb89149327 0x263e329898e932b 0x1196233846506a1 0x1c8e20d83b70e45) (w 0x5da4cbc1270615 0xbd42e149998532 0x167416e85bc9337 0x1ae61cb86b8933b)) (q (w 0x231429183130a29 0x12742ea499f872e 0x1ae42e9899e9343 0x268e29b84aa933f) (w 0x16fa4d2c27d0579 0xf9422549a785ba 0x26ae17385c29353 0x6cc2e149ad89ce))) (q (q (w 0x147429884eb0abe 0x26c601b8120935f 0x131a4d9c0271181 0xfbc4c349b58872) (w 0x269e2ca89a6936f 0x24724dcc4050b09 0x94c2b249bb8f7e 0x14f42ea452b8a56)) (q (w 0x26fe06a8156937b 0x27061de83b50909 0x26444e084931239 0xd424e1c3ff093a) (w 0x9ec2c049c5876e 0x19404a49c78b2a 0xd44293891c80cb 0x272e1fe87bf1393)))) (q (q (q (w 0x25162be89450afd 0x22ba4e6c1b709e5 0x67a4e7c34d0b36 0xd424e8c4eb09be) (w 0x94c2b049d38b36 0x257e4af835093ab 0xd424ebc5c70b75 0x11a24b0c7bf12c2)) (q (w 0x11a628e8985117a 0x5da4ecc167068d 0x277619789db8656 0x17a24efc34d0935) (w 0x56a4f0c2370476 0xecc45149e381ca 0x261445e83509147 0x138c47249e58a3a))) (q (q (w 0x27a6141831493cf 0x16ca453c3b3114d 0x18bc36245b38f66 0x1b160e785028c5f) (w 0x1ece26383830f71 0x27ae1a785270b3d 0x27b627382f70b85 0x27be27382e70b79)) (q (w 0xada3fec7fd0615 0x16742df49f184be 0x235e06a88d693e7 0x27d62e787230b75) (w 0x20324fbc3591275 0x19ac35449f981aa 0x19ce4ac86728d53 0x23824fdc5f30615))))) (q (q (q (q (w 0xbcc2e149fd882a 0x28062e585ba93ff 0x16ba501c12d08e9 0xb5c39d4a05903a) (w 0x28260f18314940f 0x83a505c24b0441 0x4cc2f346218c42 0x8b42f14a0d825e)) (q (w 0x4d42f24a0f844e 0xb3c19e4a118262 0x20ee1ed883a9427 0x2856113822d02dd) (w 0x15f250bc2930629 0x88250cc41d082a 0x129c50c4a1b810a 0x287e0b58118943b))) (q (q (w 0x1022510c243043d 0x177c1114a23882a 0x2d424245df8442 0x35c3c94a258912) (w 0x289e0c684c88f27 0x26da4a1c4151285 0xe7a36bc3590dae 0x28a628b8511076a)) (q (w 0xd1a2c6c62f0b19 0x102317c25505e2 0x10604e81bd070e 0x15fa1c3c1b10341) (w 0x86a13dc27b0b2a 0x7f42b04a2b831a 0x28be1788176945b 0x4a40ac4a3185d6)))) (q (q (q (w 0x207423187049467 0x1efc2434a358592 0x28e60bc8210946f 0x1702348c6910ad9) (w 0x18ac51c45c18b0e 0x28f620d84869477 0x28fe0b8824310a9 0x72c10785eb0c45)) (q (w 0x29061d883de8bd7 0x28da51eca3d06a1 0x290e227844906ee 0x22522c2b30629) (w 0x105c4e24a47815e 0xa12246c48d0912 0x27162c2857d052e 0x113c224837706d1))) (q (q (w 0x1612200c4011493 0xa5c2c24a4b87fe 0x1612526c3ff0afa 0x29361ff8a4d050a) (w 0x28f2527c1e11305 0x65c15d4a3d919e 0x294e0fd855e94a3 0x1cca52ac1cb0ee5)) (q (w 0x29543a14a35946a 0x296624a871694af 0xc1a327c64f0611 0x5f4436487d90fa) (w 0x128c2b6417d8306 0x2976438857094b7 0xa9a52fc62b0419 0xde42264a6184da)))))))) (q (q (q (q (q (q (q (w 0x81c1834a638706 0x12241de851494cb 0x21f41094a67872e 0x25f6228897c90fb) (w 0x29a6010802309a1 0x113c224835f1479 0x29ae2da85ce947b 0xc1c4f8c17913e1)) (q (w 0x29b631585f3041a 0x1dc2537c4ad09a1 0x16043bb4a718302 0xd441fe8a3694e7) (w 0x29de26f84c894eb 0x1daa1f8c3cf07e1 0x13a42ae476b8946 0x1454187828494f3))) (q (q (w 0x148c2e783b30526 0x11f4187851494f7 0x174c244447d8b9e 0x11fc2ea4a7d8a2e) (w 0xc4453e447f8a0e 0x11f423f830f0b9a 0xe0c4a285bd0fd2 0x2dc53d83511322)) (q (w 0x28642c8857f0afa 0x11fe192817688fb 0x16fc46587e90522 0x15fc2be80b708fa) (w 0xed428b447d8b22 0xd641e543b58a22 0x29ee1ec854c8a0f 0x1cca53ec08110b1)))) (q (q (q (w 0x22643924a7f94e2 0x1d24093871c9133 0x2a0e09387169503 0x6cc2de4a858e86) (w 0x14c42908510950f 0x225644a86149513 0x7460e885e50c3d 0x8fe122823f02ed)) (q (w 0x87c10d805312a5 0x2a2e0eb817692a7 0x2a360ca80ef0579 0xc52547c5350435) (w 0xabc17d4a9183f2 0xd9a549c1ad0522 0x6b410d4a959302 0xd4c2684a978366))) (q (q (w 0x2a6e20b84089533 0x177a54ec2030b9d 0x28fa54fc22303b6 0x2a862948a3f8a6a) (w 0x76c551c5250a21 0x14e42ea4aa58a72 0x6cc0d68218954f 0x2aae05d857e9553)) (q (w 0xaf2556c53b0ba9 0x14742af4aaf8522 0x2ace2018a489563 0x28a255ac1950579) (w 0x14dc2674a298a72 0x14c429984a8956f 0x2aee25187349573 0x25404d83bb00d1))))) (q (q (q (q (w 0xeee0f18a288137 0x145a3e3c5390f8d 0xe0c4494a2983c6 0x2af60f18a969127) (w 0x3e255fc2f3068d 0x286a07cc4490caa 0x21410c46558316 0x7c01282209583)) (q (w 0xadc52385d31587 0x14e45104ac58576 0x2a260ed8a88958f 0x16f42df83831249) (w 0xf841a583e2924b 0xf8e1a783de87c3 0x174c0fd81ff0435 0x88402a81ec9593))) (q (q (w 0x6b40b88a971597 0xa6c35b4acd8366 0x137c299855e959f 0x2b4e298886095a3) (w 0x159202dc05b0285 0xa642df4ad58366 0x16f256cc59d15af 0x16742e74adb85e6)) (q (w 0x2b7e1c8847695bb 0x12ca570c3dd06a1 0x1a4425946938d26 0x25b400283688d23) (w 0x72c27f4ae3881a 0xe0c1bb87a295cb 0x2b9e27384c88f47 0x84251ec49d1479)))) (q (q (q (w 0xb8c15b47fb8ff6 0x128c3d785d095d3 0x1de422b87048f5f 0x2bae16f834688af) (w 0x15e4576c0b70515 0x115c3af4aef852e 0x212629d884895e3 0x2bce22383791201)) (q (w 0xa2a02ac0550435 0x2bd615d82b7015e 0x2bde1f286871405 0x8823f2c1e50fc9) (w 0x6c4110405580aa 0xbb40bb4af9836e 0x11442e18af095f7 0x12a40c6817695fb))) (q (q (w 0xd2c1a7846a95ff 0x250e21b89429603 0x25e23c4c49d0f11 0x14e441149798a62) (w 0x24d629989349047 0x279a581c1650c5d 0x165c49849e78a66 0x14ae1ed852a9263)) (q (w 0x28aa41fc533107d 0x76c5634a2b8a76 0x2ac62988ab0958f 0x32255ac0f71569) (w 0xce451a40c988ba 0x1f9629c87e488bb 0x3223dac5d70f69 0x1c52740c9892e)))))) (q (q (q (q (q (w 0x25ce29b8972892f 0x50a51ac1951319 0x17520a1c003000a 0x128c25a4a4f8a6a) (w 0x2c1e1018176960b 0x86c02a81fb03d9 0x2c2e1ac84b69613 0x1b5a586c3b1073d)) (q (w 0xf945244b0f8722 0xa2c002819e9623 0x2c561b4844c9627 0x16f258bc01f0575) (w 0x16444924b198b22 0x13244c084f69637 0x29d43df86d489ef 0x143c02e81e88dab))) (q (q (w 0x15dc2e74a758a22 0x130e261857e963b 0x1d4258fc1ab15e9 0xf643774b218496) (w 0x2c9612281769647 0x11aa54aca9509a1 0x140a593c5bd083a 0x3cc15c4b298722)) (q (w 0x1a1634285029657 0x16ba596c27502ed 0xffc2be4b2f89aa 0x2cce0c884aa9663) (w 0x2cd618a83231659 0x145259bc0850445 0xae24d1c5131346 0x2ce6012818f165a)))) (q (q (q (w 0x2cee2cd841b0b7d 0x170a58bc021162d 0x88a1bfc37f06fa 0x7f402a4b3d832a) (w 0x1f1c29c8882967f 0x2d0e07a82b89683 0x2cb25a2c197056d 0x2d1e15c82bb0322)) (q (w 0xf2a5a4c1911529 0x9b41544b4b879e 0x16f456d8afa969b 0xb74173817695b7) (w 0x2d3e24e836695f7 0x2d463e8866b0799 0xaea17cc2f90b7d 0x1f125a9c2e50312))) (q (q (w 0x49c38a4b5580e2 0x2d660ac87db16af 0x128c572863f0add 0x8325adc26d0c7f) (w 0x181a35dc56f0d76 0x128c5ac856f05fe 0x1d8c39f87650ec2 0x72c093871a8ec3)) (q (w 0x18143ff83070612 0x1b5c3a2476396b2 0x1d1c3a083910e96 0x2e412f87610ec6) (w 0x44c0a38081080e 0xf6c0b38463021a 0xdfc512872506a2 0x15943de85d30a6a))))) (q (q (q (q (w 0x166c22888e513ce 0x161c2e585c90b22 0xcc418e85bd0b86 0x95c2758abf1562) (w 0x2c3c39f411393ba 0x1d1c3a587450e82 0x201c52a82128daf 0x2c6436b8b590c12)) (q (w 0x118c2288ab113ce 0xc7429a87250102 0x170c08b81bf02f2 0x59c2de85c911ca) (w 0x13ac12b8abf0662 0x174c40b411793ba 0x170c2318117111e 0x23942b2837f1482))) (q (q (w 0x2c6408985bd0b92 0x95c2758abf02ce 0x1d9a089c33113ba 0xf6c1a841178722) (w 0x17242cd856506fe 0x16f44ee84eb04ae 0x44e4ee84eb0226 0xa9a36bc13716ad)) (q (w 0x1cfe0c08ae5111a 0x1cfa3a5c52902ed 0x184239fc26d0946 0x104c34f47618a66) (w 0xdbc0d484dd0752 0x12e428185730ade 0x72c39f820d096a 0x21ec34a88070946)))) (q (q (q (w 0xa9c31988710c6e 0x2212319c18104da 0x254408946378a62 0x1a7e26f87608227) (w 0x1c0607280d50e01 0x1c42089c32f0225 0x35c397473f8252 0x239a380c7010df6)) (q (w 0x1f543ed472f905e 0x297c30a4761841e 0x1cec0c0877e8ecb 0x12741ff8a428f7b) (w 0xde41c18788910b 0xdd41be8788911b 0x1e2425e8af291cf 0x22341a888a30dc2))) (q (q (w 0x127424388cf113e 0x394155478987fe 0x290e09389be911b 0x41a52fc1ab0445) (w 0x16bc3f084b50b0e 0x41e36685ed1142 0xcfa0eec1dd1545 0x2c3e3258aa38466)) (q (w 0xab25abc2c90679 0x3c4004426b84d6 0x139c4ff4b5d81da 0x2d7e2ce883c93ff) (w 0x1c125b0c08102b5 0x3943af4b6381aa 0x23401f4b65893a 0x1b9c3ab403f8702))))))) (q (q (q (q (q (q (w 0x6cc12e408d8e4e 0x176c2ec878684bb 0x1c9e16589468dcf 0x14544cf85391325) (w 0x9fc2c045158a1e 0xc060ba83009327 0x21aa4cfc7fd08ed 0x65c5644b678f1a)) (q (w 0x2dae1ce851696d3 0x66e0cd80ef0575 0xd425b6c56715e9 0xc840bb4b6f87fa) (w 0x2dce0f2821e96e3 0x2a525bac87b09fd 0x4cc2ee4a6994d2 0x2de626f85bc96ef))) (q (q (w 0x1852573c18d15cd 0x8f453d49fb93f6 0x1614372840896f7 0x2df603582208813) (w 0x5725bfcacb1455 0x2e0e1858b819002 0xbb62ca82ed0b7d 0x2ac25c2c0e10bb9)) (q (w 0x31407e4b8789c6 0x2e264b887be81fb 0x16021c3c021070d 0x5e45474b8b88f6) (w 0x104c2c74b8d8382 0x13ac23285c2971f 0x26225c8c2f70a4e 0x8944a349898b0e)))) (q (q (q (w 0x2e5613688fc9727 0x13a442e89d712e1 0x14d45588acc93af 0x175c5974b978376) (w 0x183449b4b998b0e 0x2e763ff888a9737 0x12d425c836f09b9 0x84c0aa82ac973f)) (q (w 0x4be0978b769743 0x2e12186cb810619 0x5ec0824b7781b6 0x5ee0e181c902fe) (w 0x15ca0bfc1cb1129 0x11f244ac56f171e 0x139c56d4b81894e 0x1ec03a85e495b7))) (q (q (w 0x2e160e1820c80eb 0x15825c7c0b70509 0x2a525d1c51d0a62 0x7fc2894ba5894e) (w 0xf6c57041ff83ee 0x1e9451c82ba95c3 0x1e963f9864b019e 0x5da51cc1cb060d)) (q (w 0x291a129c25904a6 0x294415b80551586 0x9245cb4ac3832e 0x2b1602a8ac4972f) (w 0x2c225d3c97912c1 0x3ac0044ba982f2 0x2c641c189cc9757 0xe0c2df49cd8c32))))) (q (q (q (q (w 0x13ce4ce859d09e6 0xebe287805d075d 0x2c3a5d6c4a70b59 0x1ac428d4baf8bea) (w 0x1b7435185028d63 0xa4c14c82b69763 0x2ed61ab84b29767 0x26e25dbc0810fb5)) (q (w 0x62457a49b98502 0x7fe02b81fe9773 0x133a5ddc2cb0e1d 0x5244354bbd86a6) (w 0x56c3ea8212977f 0x33c5e1c1c11783 0xadc15c831502f2 0x82c1108724978b))) (q (q (w 0x82e112806b02f2 0xd02205c40b0915 0xd6432342398472 0x2f2616085e2978f) (w 0x170a59bc1e3166d 0x2b425e5c35109de 0x84a5e6c20303fa 0x1b625e7c1790096)) (q (w 0x19f422c4bd18462 0xf4c21884330822 0xf4e283835907ae 0x11aa22cc4e7099d) (w 0x16fc2de841b0706 0x2f4e120821e8cfb 0x281c37d4bd583ae 0x227437f46fb90fe)))) (q (q (q (w 0x35c5b0487f90fe 0x91c0c48220913b 0x6244858220940f 0x167417785be97af) (w 0x2f6e2c8894497b3 0x2dc25eec4ef06a1 0x6044074bdf864a 0x18460d58610901f)) (q (w 0x3a607485e10bf5 0x174c393820b10b1 0xb9416d81768bf7 0xc9c0b54be18572) (w 0x2f960728a7c97c7 0x2e2e2c88b8b1239 0x174c27582590abd 0x1ccc5b28a7c97cf))) (q (q (w 0x2fa63928427093e 0x2f9a5f5c427093d 0x2fb65ef8be79722 0x1d445f7c5db0eea) (w 0x2fa65f48be317e3 0x2fce37c82cb0dd1 0x17ee5df85fb0555 0x20740408b6713c5)) (q (w 0x2d9e41e87510e66 0x144a5dfc72517d2 0x1e9419f4be9873a 0x2f7c5f387750466) (w 0xc9c0b587510102 0x2fc43928bbf05d2 0x11fa3d2c32702d6 0x29f25f8c2e505b6)))))) (q (q (q (q (q (w 0xc4415c8bf5819e 0x2f160408bc497ef 0xd643d78b6b0ee5 0x2d1c0bc87710956) (w 0x2d1e3bb85d30576 0x9fc5fcc30f17ea 0x2fdc47b8bc50012 0x1c9442d832517be)) (q (w 0x2fac3d2883d177e 0xa523d2cbbf17e2 0x4a43b64bbf8846 0x1774356471d8e3a) (w 0x2fde1b4844a97d7 0x1d2a01dc03b023d 0x213c04c474b9722 0x1d440408bef093a))) (q (q (w 0x182a5c8c15f0ebe 0x127438b87670252 0x57c5c8883d0ebe 0x1e963d2872517c6) (w 0xaea51dca3b0575 0x174c172825910a6 0x2e465968be090a7 0x2d2a5f0cbe50e65)) (q (w 0x133c3b987ed06a6 0x19a43b887dd09be 0x18240bc8181100e 0x1dd44f1823110a2) (w 0x176c39986ef16ca 0x127c040874317c2 0x141a5a5c75f0ba6 0x1c923fdc1810ff6)))) (q (q (q (w 0x1c925a5c7a51696 0x97c5c54be197c2 0x222c184851d0eee 0x18140e587ff0ee6) (w 0x20409386a71706 0x1ccc38b8b650eea 0x127c5f087430bb6 0x1d7c3928b4b02be)) (q (w 0x2d9c3af4b4b8f4a 0x2d2e3a88b4b0e4a 0x216430a80cf1475 0x2d9e19a81769477) (w 0x2625c5ca9d02ed 0x2660af8717024e 0x27ea5f0c19115e9 0x2643774be38396))) (q (q (w 0x1d0c04086d90462 0x5da04cc7a50e4a 0x27562e9874b13aa 0x2bd45f2c1ab0abd) (w 0x1d2c0bb891d09d6 0x174c24a83350666 0x170a5f7c83d05d2 0xadc49c810d13a2)) (q (w 0x236a5fdc2e90572 0x2045f78717024e 0x1e943a18725093e 0x176c3ba8bfb04be) (w 0x1d445a58099107a 0x236e5998af48133 0x2902535c52714d5 0x14742898ba312e2))))) (q (q (q (q (w 0xafc15d4b338ba6 0x2d2e108834102f2 0x5ee399817b0611 0x5e40bd80f31245) (w 0x1ccc0798b4a82f7 0x5ec41e87790e4e 0x1ffc403864b0422 0x1814304878d0ec2)) (q (w 0x1bbc09b8bb70462 0x1c9404087430ece 0x5ee04c849d0f4a 0xf22491c2d10679) (w 0x144c4ea838b079e 0x118c5ec874b135e 0x1dd441e8bef8ba6 0x72c3b987d10bb6))) (q (q (w 0x1ffc334830b0382 0x2edc30286090be2 0x1d0c3b3884f0102 0x1e94392817b02be) (w 0x2663a88099093a 0x1cc20bdc4df0b85 0x84a3aec75d01ca 0x17c451947a58382)) (q (w 0x46420f829497f7 0x3bc49c82958242 0x6c14a441f8066 0xa5607789390576) (w 0x170a5fec1370e55 0x2ffe232835109d2 0x5da600c4eb0b85 0x31c08c4c0389de)))) (q (q (q (w 0x16fc60189d2980b 0xba42328bd90b86 0x18640d88af4980f 0x5dc605c5c31813) (w 0xa2c0d88b18981b 0x54c08482b90576 0x5dc47b800900c6 0x18e24c82e9181a)) (q (w 0x5dc15d81af0231 0x18e03180c501d6 0xaec0bb801b1809 0x22084c0ef11ee) (w 0x18a0a9c13d0276 0x4240a9833305d2 0x18e1748335180e 0x2b444dd819f15e9))) (q (q (w 0x5d40b8852912e2 0xa6c19b41098ba6 0x301c24985270b9e 0x1e0a084c2e90212) (w 0x2f3c2f241538e52 0x33c07180dd0576 0x18ac3e0815902b6 0xa2e06e88ec833f)) (q (w 0x1ca617b84eb0fdd 0xe7c225800306d1 0x301617289b0979f 0x2caa313c6270425) (w 0x472606c2db04f2 0x263c51d40c7818e 0x20ea4c7c0810c2a 0x2ef43b8483b8ba6))))))))) (q (q (q (q (q (q (q (q (w 0x11440d583d30862 0x2f9c2e1855f0dde 0x5dc1e9c2f709d6 0x19d4334874b064a) (w 0x181c30483210eea 0x20453e89e30bb6 0x3fc2e9873301ca 0x28ee3bc875f0e4a)) (q (w 0x2f1413f832517f1 0xc9c20f80090282 0x216c3af8bd10dde 0x102a20fc72505d2) (w 0xd3c24983991376 0x2460381410696 0x1dd414a83250e96 0x107c2ed8321064e))) (q (q (w 0x28ec174885b093e 0x17ea205c7790132 0x1ccc40e80e50bb2 0x2844145441f8b42) (w 0x5bc0cf807b00ea 0x89c11682bf05a2 0x185432986d9067a 0x1d9c3af85d90e4a)) (q (w 0x5be3af840b083e 0x9fc1878b470011 0xc9442d8bc5052a 0x564092832717e2) (w 0x33c5b285f10e66 0x5bc0408a7d0fa2 0x102c2ec87250132 0x18d4156416f8ebe)))) (q (q (q (w 0xa2e2ed8bae833f 0x275c15f82250675 0x124c24887bf17fe 0x1d2c1e9440b8ba6) (w 0x174c19a833302ee 0x1adc3b943d381fe 0x2e0c3bb81cb0b22 0xf4c38b81271116)) (q (w 0x19d4334864b0816 0x18243c687750ffe 0x17642ed86050c0e 0x20453e89e3107a) (w 0x178a1e9c73301ca 0x38c0ac812f1246 0x89c11685f10ca6 0x263c3e8861514fa))) (q (q (w 0x102e040883d0ef2 0x89418489f10421 0x182408487ff100e 0xa2c0ac87750c0a) (w 0xba438b8295024e 0xf4c040840b00c6 0x1d7c0b78743093e 0x84a031c0990e4a)) (q (w 0x2d22084c30713e2 0x11820b7c5d3094e 0x128454c429587b6 0x174c08b8503079a) (w 0x28cc401871687a7 0x1dc44f68bde8817 0x182440382110302 0x1b6441e84630816))))) (q (q (q (q (w 0x1d0c040849d0ece 0x17c4205441f8e66 0x20f404087670fa2 0x8c43ba86ef17da) (w 0x18c24e841f0466 0x1c92205c7430e4a 0x6c4e8441f931e 0x1fbc3ba81210576)) (q (w 0x20f42ed846305d2 0x102c20f801b81e6 0x214a20fc09900c6 0x2f7c0798c05052a) (w 0x8cc11887750dde 0x1c9404c840b083e 0x132214ac74300c6 0x102e2e981bb035a))) (q (q (w 0x1dda20fc81d128d 0x2e543b885fb9702 0x1dcc399880f083e 0x20d45f7441f8bd6) (w 0x7e438b8b331466 0x26bc0bb833503fa 0x176c2318bd90eea 0x17ac3b9841f107a)) (q (w 0x12743b381370102 0x107c00d898e883f 0x18c14a87250132 0x1f442f88bb68037) (w 0x127420fc7670133 0x45c3b945eb8e4a 0x19a45f783c90c6b 0x275430481f9079e)))) (q (q (q (w 0x2f645f387db02ee 0x20ec23085eb107a 0x8cc11887750dde 0x20414a801b044a) (w 0x1c94031849d0ece 0x18e2e98a688037 0x16fa14ac2f71801 0x2c2a2f5c2ef0b2a)) (q (w 0x2eec38f474b8302 0xbdc27385bc9007 0x9b41f785729077 0x174c1d7851090a7) (w 0x9b45328a60875f 0x15fc05b87e89247 0x2e3c2bf498f8afa 0x1fd438949d18afa))) (q (q (w 0x7762e981dc8feb 0x1cf24eac9cf1795 0xf9424549d7864a 0x6e00d875093e3) (w 0x1fd251dc3e90cad 0x24823fac129026e 0x1a1449449218396 0x14941d746858396)) (q (w 0x7de0fb817694cb 0xc743a14a69836e 0x2c2e0c08b049533 0x67a5a3c5f31241) (w 0x67e3b38b650102 0xe442818b470d55 0x1ccc13681cb0946 0x6040e5826d033e)))))) (q (q (q (q (q (w 0x1ddc3b88a990e66 0x67e392801b0ee6 0xbae17882eb1081 0xc325a3c31d0035) (w 0x5e41e9430d824e 0x201c334887b0426 0x11bc04089210c86 0xc3438b43d38396)) (q (w 0x1d9c5b280810662 0x1ddc13681cb07a6 0x6c3b987330e86 0x6c18e819f0e4a) (w 0xe44094894a833f 0xd1c12b89dc861b 0x139c4ee43d385d6 0x236609388d8975f))) (q (q (w 0x2eee3a481cb0f01 0x134c25884cf0ef5 0x2eec2a5854d09f6 0x5e41e483cb06a6) (w 0x18ac3348211041e 0x17d430a85d10d6a 0xcbc51744b18ba6 0x236227dc347116e)) (q (w 0x72c0b087170102 0x1cc41c84b08a97 0x6dc3778b231632 0x8943ba82f104aa) (w 0x1dcc3a1854b09f6 0x152c1e9832b1082 0x67c392801b0e86 0x4220cfcb470ee6)))) (q (q (q (w 0x201c30287ff0396 0x72c43e41098c12 0x1c5c09389368963 0x20408484fb82c2) (w 0xb841a381650dde 0x59431789dc8a97 0x1c5c3ff899690fb 0x1cc3ee83310c46)) (q (w 0x152c112887d0dde 0x1dcc00d87430396 0x67e5a38725033e 0x18121e9c3d30035) (w 0x29c4108454b973a 0x18241a98807156e 0x1cc09381591276 0x6dc0d58b230dde))) (q (q (w 0x5dc3ba87170c5e 0xcc419587330e86 0xd1c11281fd033e 0xf4e00d872507a6) (w 0x27ac02c85750915 0x1efc1ef81e90d6e 0x2e8c4b8850d03f2 0xebc08985d31666)) (q (w 0x70418540598a3a 0x7a63a183451666 0x146455b84d30a91 0x6041a985130ee2) (w 0x24ec1c581c102f2 0x2c8c4a5820f0422 0x201c0f487750f16 0x181430487ff10be))))) (q (q (q (q (w 0x1c5c37784fb024e 0x59404087330e86 0x67c2e983d302c2 0x6c175801b0e4a) (w 0x2eaa0f4c01b063a 0x6a175c2b91272 0xc640bb43d393ba 0x2d543b34317862e)) (q (w 0x20e42a4c7430dde 0x6ac0d887ef1562 0x67c24f80f30576 0x7a41e98b0305c2) (w 0x2dbc2c0462f8036 0x144c25585c90a46 0x2246cc5d30a2e 0x2f0c46c4939873a))) (q (q (w 0x6441b583891272 0x43408581790362 0xae415b80cf01d6 0x1972085c49d11ee) (w 0x49c085860504be 0x1d0c377871709f6 0xb841a3805907c2 0x18bc1988b030102)) (q (w 0x6c0cf81e90e4a 0x49c4fb405987a6 0x1d7c38b87711646 0x5bc3a187750dde) (w 0x16412b81ab15ea 0x67c317849d0662 0x2c0c47b817305c2 0xc7400d81e907a6)))) (q (q (q (w 0x26d4488401b8036 0x2c6457a40598ba6 0x279a085c19109ce 0xd643be419f8a3a) (w 0x1dbc09b874c83d3 0x18be16e89f287a7 0x1fe2018c0310205 0x2ecc57a410385be)) (q (w 0x1dbe50c89448cbb 0x186450c84ef08d5 0xd643c947f99632 0x14c428e8a748f27) (w 0x236e0b988da91b3 0xaec22780291491 0x3d407b80089273 0x252e196897a928b))) (q (q (w 0x263415e80b71479 0x26d64c682bd0166 0x11b24fbc17317c1 0x113c1bb84c112ea) (w 0x250c2be44c18892 0x11b2517c5910c32 0x113e224844f06ee 0x16ca51ec33102cd)) (q (w 0x4dc18445b389aa 0x9c21e88c094e3 0x1c440948740804f 0x9de07582768253) (w 0x10f64818b1315e9 0x303415d819102ed 0x1e6c38a471181e6 0xcbc38847158d4e))))))) (q (q (q (q (q (q (w 0x1f9c10742e185c2 0x6600c803e8e23 0x23c201fc2050119 0x176c5bd408d8a66) (w 0x23062e98bd68fcf 0x1f3a02cc4e700b1 0x14ec56147cf8bb6 0x29d62e98ac491e3)) (q (w 0x42a561c2e71815 0x176c551410b85ce 0x2b1629c8b369547 0x42a561c1731585) (w 0x1764393410b82e6 0x145629185148e4f 0x5da1f1c34d07c5 0x95457541fb83f6))) (q (q (w 0xae4576893895d7 0x141a589c34315db 0x2cde039854d0cc6 0x56413f81270e85) (w 0x1f4406785f10572 0x49c54c4b4790b2 0x1c143f587171533 0xce442c815901ae)) (q (w 0x234a3f5c7d10be2 0x58c38287171532 0x1fac03786ef02ca 0x1fae3af87d10be2) (w 0x234e3b9897f0ee1 0x1a9a49dc1271275 0x2c7c0bb4a9981ae 0x40c0bb4b1f868e)))) (q (q (q (w 0xf642834b6f865e 0x1dcc0bf874296f7 0xd1c0d5890d04be 0x21043f582df063a) (w 0x2cdc377490d8656 0x1dd446987971646 0x4b43b44b378ebe 0x89459b4b9d8e32)) (q (w 0x1fac16f8aeb068e 0x2104486897f09f2 0x1fac1958b6f0656 0x62429c88208fd7) (w 0x2cde13e8008921b 0x12225b7c5390a21 0x6ac21e4bab8622 0x25245014bbb95ea))) (q (q (w 0x18f631e867f0612 0x2c8a33fc1731771 0x27da5dcc17704aa 0x91447849f785be) (w 0x1ffc4314bbd85be 0x19fa431c1370c0a 0x2fd45894bc385be 0xcac18e87250fd6)) (q (w 0x5dc16f8b1e9627 0xc74197832b1626 0x240e4a689029627 0x2d1a490c25f1241) (w 0xcc41a187170102 0x24da4a6cb130e4a 0x49c2a686ef0c06 0x1c5c5dc879704aa))))) (q (q (q (q (w 0x8943a1877502ee 0xcac1a388bb0662 0x277212ac31d129a 0x95612a860385be) (w 0x5da565cacb0435 0x1ac42c4b1385be 0x9141a34b1f8432 0xc745e189dc968f)) (q (w 0x1a9c38b4bb984aa 0xaec19880cf0e86 0x1f442f882df0312 0x2ee425485ad1082) (w 0x95618e8255154e 0x25345dcc10313b9 0x95612a8a4f04aa 0x33c3b381791369))) (q (q (w 0x20453e87db0426 0x1f4430a85f10c56 0x253639287430396 0x1c5a431c863176d) (w 0x83c3c58163132e 0x181430487ff100e 0xffc26080cf02b6 0xb8404088630ece)) (q (w 0x1d0c0e5894d0baa 0x1c943f5877511a6 0x253612a84af063a 0x265e19589f71081) (w 0xcac3c58aeb1081 0x33c1ff84c0936b 0x204431815b0ece 0x26d43ee86290be2)))) (q (q (q (w 0x265c2ea82e10102 0x1fac3ba88d30e86 0x12bc4a6831d0e4a 0x231c12a8aad04aa) (w 0x20c5b9425584aa 0x9fc459826085c3 0xaf405b898c8983 0x624554898a8fd7)) (q (w 0xc84192805302ee 0x218e13f81e1062a 0x466062815f0231 0x2daa07fc0ff089d) (w 0x1602227c53903ca 0x9f418a43fb87f6 0x125424348b383c6 0x253629c82e091a7))) (q (q (w 0x10341a684151629 0x22ce4598008881b 0x1d4c3ac87af0ea9 0x10362068a48931b) (w 0xd4211cc2d50471 0x7e431b42d589ea 0x28fa46cc8d909eb 0x24ac3aa45218a42)) (q (w 0x26d62e68b88932f 0x47a487c0b7121d 0xe221bdc37706f6 0x236251fc4ed0072) (w 0x2d42c24aeb954e 0x128c5944b158166 0x28ee1f98a3a96d7 0x191419e87b70611)))))) (q (q (q (q (q (w 0x6cc54546518ca2 0x11323dbc2210446 0x78418a4a8b8052 0xfee2cb83fa96e7) (w 0xa045c4c4030b09 0x2f5e0bc8054978b 0x1222200c0f50801 0x20221ccc3990282)) (q (w 0x1f82404c7cf0466 0x137c4ca4be18302 0x2f9e43f872c932b 0x1ac0408a0b0e49) (w 0x11d609b84749417 0x235a5f6c79b0d02 0x1ccc3b98705022e 0x1d860e5876091af))) (q (q (w 0x1e465ab80d50f21 0x189a340c68115bd 0xa0400446278302 0xedc3464bef810a) (w 0xedc1de892e8d1b 0x140578bf697e3 0x2fe627589aa97ef 0x19825ffc4030509)) (q (w 0x24842bf4c01815e 0x1a1434484a10be6 0x1a1609b839115be 0x2d1a490cb9b0ddd) (w 0xca4196817705e2 0x2edc3b3416182c2 0x20cc37387568653 0xd861b087d88dcf)))) (q (q (q (w 0x72c3ecc12d133d 0x20ce3b98717022e 0x2d1e3b981171251 0x30164e280af0b09) (w 0x2d1e36e882f168d 0x25c2603c83d091e 0x126a605c51d0a62 0x25cc25383bd12ea)) (q (w 0xb2c16b80e8981f 0xcf4051839300fa 0x194c23a89290fb6 0x1854476882f0be2) (w 0x1d4409b86dd0fa2 0x123c213883d0ef2 0xd2c4ef43938ece 0x33c4d484748fb7))) (q (q (w 0x24a63e888f30d0e 0x24045f884170935 0x1c5c4a08a029353 0x20a455684a893bf) (w 0x1a242f9830904be 0x20cc096872515be 0x123c3b987670e2e 0x100c3304c118726)) (q (w 0x298c2548af30afe 0xc0c608896b09ca 0xe4c2c885bb0c32 0x14c443083368cc3) (w 0x1f6c45788a70532 0x18644bf85910606 0x176c59185ee9823 0x1d9a2f7c7510eea))))) (q (q (q (q (w 0x25ac53180cf17da 0x25fc57983e51822 0x16442dd848f0cc2 0x176c43546618726) (w 0x1c5c3ba81370c7a 0x1fc2435c7670ea2 0x21aa531c4411802 0x16442dd848f09be)) (q (w 0x1a32435c619057e 0x126c148817703fa 0x12a445789750afe 0x232c30c87db10d6) (w 0x1d9a435c5d30b22 0x2d9a342c7730d0a 0x1394254857f0522 0x1864465886b12d6))) (q (q (w 0x19841c985910b76 0xecc4538bce90d7 0x303c14c817710c2 0x164446586190fb6) (w 0x176c49448a78ba6 0xde43b387510eea 0x21ac453896b09d2 0x18642dd866114c6)) (q (w 0xc0c24783930b22 0x293c342872486f3 0x123c3424393891e 0x24045ff8aaa8cc3) (w 0x19843928aad0baa 0xcac181883904aa 0xcc43ed83790726 0x9440bb439386f2)))) (q (q (q (w 0x94629989e70d1a 0xe4a330ca550e49 0x1f6c4d443938b96 0x277a435c51d12e6) (w 0x24041f287671072 0x123c43587db181e 0xe4e1bc83310726 0xb62d585a90059)) (q (w 0x12f42628b090abd 0xa4c14280af0896 0x1a3424d86e107f6 0x126a262c5d3049a) (w 0x165c2e3859904a2 0x1314128c7250d0a 0x1612262c303091e 0x131425489c517ee))) (q (q (w 0x942262c7db0606 0xedc34682d5049a 0x123c26284170936 0xe4c3ed85d306f2) (w 0xcac5fb828484a3 0x2fc424d841707f6 0xde41818251181e 0x20e45a342518fb6)) (q (w 0x1ccc4df870485ab 0x21f449044c5826e 0x4dc3e885f1098a 0xde412887671072) (w 0x2772128c3790662 0x126c37084a9177a 0x13162e9824d0d1a 0x131439285cb0d09)))))))) (q (q (q (q (q (q (q (w 0x17c438a44c5891e 0x191453887668d0b 0x6c415d80cf0d0a 0x277412f8ab105be) (w 0x126c1f183fb04b6 0x303c5f8851d125e 0xb52262c7db098a 0x1a163b382d5891e)) (q (w 0x1bbc51980291415 0x24a45cd87c106d2 0x4dc41c87170c2a 0x303c3ed85d3091e) (w 0xde412884c50d0a 0xde419887670726 0x164446589dc84a3 0x1c92128c37904a2))) (q (q (w 0xe4e2478a4f1066 0x13163ed8c0f17e1 0xf943da88eb11f9 0x1dd44ef8771025a) (w 0x1a1637387790e2e 0x1a12370c5b30ee1 0x123c6038c0f098a 0x94420d849b08a2)) (q (w 0x1b843ba46858ece 0xb5c5a389850f46 0x11443bc87510e0a 0x25ac24c8461107a) (w 0x1d9c24782510d0a 0x1b8608b87d88d0b 0x11b4346824d0035 0xe4c2e987db0936)))) (q (q (q (w 0xcc434282510836 0x131216ac2d50d0a 0x2ed21c9c9e50932 0x22842be858d0942) (w 0x1b7c2c384130d96 0xe8c1f287b50bea 0x126c4ef87710f2e 0x11442b3848f181e)) (q (w 0x1dd441c87790836 0xcc412882d50726 0x2ab216ac7670d0a 0x20a42c084a9086a) (w 0x17cc392830904be 0x2b7c4cf86890396 0x1dcc38b8117025a 0x4b431e43938b22))) (q (q (w 0xb5424783928b1b 0x117c4b5876704a2 0x19121c9c25105aa 0xa4c185858115ee) (w 0x144c43081770382 0x16443f6853109d6 0x135c1b94685825a 0x40432f83d506ae)) (q (w 0x24f419f833d13c2 0x2fc06086850eea 0x18f432586010296 0x1c5c3b88751025a) (w 0x118c2c884510e0a 0x29c44a48474817f 0xca430287ff105e 0x3545c140c18e4a))))) (q (q (q (q (w 0x2be439981c100d6 0x2a9c29c8a750a26 0x2c644e68b1b0182 0x1c5c0bb812d05e6) (w 0x164419781130e0a 0x1d9c23180bf0656 0xe8c1db83bd0766 0x106c2478c0f0936)) (q (w 0x25ac1c9825105aa 0x2fe12882d508be 0x1302060c72f0db9 0x1ba2080c2611516) (w 0x1cb20a5c6f10302 0x94604087530c4e 0x56216ac1991435 0x110413043738d02))) (q (q (w 0x17ba1c9c9930322 0x116223ac75108ba 0x134222cc53b031a 0x66629d83650332) (w 0x5da26bc53b15cd 0xecc41145ef8646 0xb2c0834601877a 0x105c20d8900820f)) (q (w 0x105c21089928c7b 0x1df40c087388d03 0x271c46582f88d0b 0x1d0a17cc4170842) (w 0x1eac5b040bf817e 0x1c411e879c8e5f 0x1c5c06087728f57 0x3062478767107a)))) (q (q (q (w 0x1f6632684d5020d 0x41a435c0d50e5d 0x1dc43cb864d0302 0x1dd43bc82cb0f9e) (w 0x1314399883d020f 0x18f4553849b0e4a 0x19363ed80c1181e 0xf8c1cf824f05c1)) (q (w 0xb8628e892f1046 0xe7c02880570129 0x2ac42898169037a 0x94c0bb830f0036) (w 0xc8419283fb05c2 0x1314497849b07c6 0x1462e987db0a3a 0x33c3e3868b0895))) (q (q (w 0x5243f082a902f2 0x1de4165833d0c96 0x105c1fd841b04be 0x5263ed86010936) (w 0x20f40a481070e49 0x2fc32680510e66 0x1463a880c1181e 0x142060c18110d5)) (q (w 0x2fc18e80bf064e 0x41e0d989cc80a3 0x1dcc3ba830d0ddd 0x2c620a4c7670e2e) (w 0x52404e80410372 0x118c0bb8169020e 0x22bc19283b7077e 0x12a44ba827b0936)))))) (q (q (q (q (q (w 0x164405f8a4f155a 0xbe2170c0510fb6 0x2b5458c42f98836 0x522186c17709d6) (w 0x9740dc84c5813a 0x9760b484e71632 0xefc1868bdf137a 0x17341908325076e)) (q (w 0x14405f82f90936 0xbbc23f42e185c2 0xb8423186191196 0xb860288591017e) (w 0x15f4254845904b9 0xc3446584350872 0xc941db83bf02ee 0xbe424d85cd0642))) (q (q (w 0x232c23f425d8b22 0x9742318bd905f3 0x1442c880bf05c2 0xb8601f847484bb) (w 0x1dc40c0893d1059 0xfe01f87330ea2 0xc3629884eb0ab9 0x106269804105c1)) (q (w 0x6e404e8081007d 0xc3408380411632 0x5dc465846302d2 0xc8419283b7077e) (w 0x1f6c31e849b0b9a 0x164405f8aa70e4a 0xfe028825d181e 0x232c020c4350fe1)))) (q (q (q (w 0xecc2898177061e 0x126c2e68321064a 0xbe2170c5d30b22 0xb8420b841b138e) (w 0x164405f825d007e 0xc9c05f831d00a2 0x172c474403f817e 0x9762ea8ab900a3)) (q (w 0x6e417281690989 0x130c0bb898b0366 0x9fc2e58321064a 0x126c1df83b70baa) (w 0xfc05f825d0d02 0x146254805082d3 0x5a601f80bf02d2 0xc8423f85cb0725))) (q (q (w 0xfc05f816900a2 0x1fca028c0bf064e 0x1d443ba82330102 0x1b9c2368101019e) (w 0xb940bb41018e4a 0x4046068b2b02d3 0x1f6c607849b0c02 0x24ac192868104fe)) (q (w 0xc9c01f80bf00a2 0x63c2604101817e 0x79c0bb894504c2 0xecc30085130642) (w 0x1a04607849b077a 0xc9c2e9803f064a 0x14602880bf0202 0x146028831d017d))))) (q (q (q (q (w 0x1864080c9430571 0x9fc4c9832515f6 0xfc02880bf0b22 0x2cb414c82b8807f) (w 0x2a5c15d405182ee 0x1462e980510312 0x2cfa05fc01f1679 0x2fec3e8425d8ba6)) (q (w 0xbe606b880a85c3 0x10b21c9c21f0e49 0x4042c143bd8c92 0x16443fb89c88203) (w 0xd6434983cc88eb 0x130e2c988ca8983 0x87a010c0210341 0x1cfa0d0ca8f070e))) (q (q (w 0x56a1c3c1570f36 0x256430244c580e2 0x164e2cd89168b07 0x7840a08a450431) (w 0x18f609381588c03 0x2882200c49d0801 0x1c07d46498a6a 0x14a4516464d8006)) (q (w 0x194c3158b4a8d03 0x1a4e0e588fe8d17 0x11e2338c671085d 0x7fc11146e7905e) (w 0x7841598b2d0436 0x259c23c41ff8a72 0xb9c15c473f8ae6 0x141c40889b68fb7)))) (q (q (q (w 0x28bc4e186188fef 0x204616d82b89017 0x16fa416c13f093d 0xa6c14c88870e46) (w 0x85c10a88448537 0xa4c14c8bb305d6 0xf941f78a72842b 0xc24150842e842f)) (q (w 0x194c2f986750676 0x85c50186890d06 0x19f400d82150e66 0xa4c24782250ebe) (w 0x114438b8767025a 0x235a10ac2990b7e 0xfc15c84ab0a1e 0xefc10a88190876))) (q (q (w 0x16fc59d88a306a2 0x5dc3b382990526 0x123c3df896b0e86 0x15842e78bdf0d02) (w 0x15742758a79126a 0x1d442ed87750ba6 0x7f40bb4215907a 0x13ac10a859d042f)) (q (w 0x20f42e985610aba 0x8563a885db0eea 0x6c2e1837f08d5 0x13ac2af82490366) (w 0x24ec3a143bf8ba6 0xcd419283590e2e 0x1dd441e84df0ee2 0x1d7c10a83cf0bb6))))))) (q (q (q (q (q (q (w 0x174c4bb87510dde 0x1a0e3a885db0eea 0x21161ee83db12c1 0xa6e10a829b1079) (w 0x1ccc22e80c10ee1 0x10ec21c82bb099e 0x6c2e183bf0e0a 0x9240d9859b0e4a)) (q (w 0x13ac2af89f50356 0x3062ed87750ba6 0x85441e829b042e 0x45c1e442178ea2) (w 0x218430487730cd2 0x25c438b8a411466 0x1d9c0388217066a 0x2b843778683093a))) (q (q (w 0x176c3ba85d30b36 0x8540608177079e 0x85e3a8829b107a 0xdcc392806b0c91) (w 0x12ac31b87731066 0x1d9c24f812d06f2 0x1c8c4da87430e2e 0xc945e68335091e)) (q (w 0x85c2e781f903fa 0x85414d80c102ee 0x174c3a885db0eea 0x133c3b840c1907a) (w 0x8562e9835306b2 0xaac1e5820b0675 0x19dc329863b0cd2 0x174c10a84310cf6)))) (q (q (q (w 0x6b415f8451079e 0x5dc173873301b2 0x15642de85290532 0x119438289910ebe) (w 0x176c3ba852711f2 0x172441e80c10ea2 0x2a1c2b142158182 0x5da10bc5d309d6)) (q (w 0xa6e232829517b2 0xccc3a18a8305f1 0x2de43b8832106b2 0x11444c8875f0532) (w 0xa6c3828b5f15ae 0x176c3ba85290a4e 0xbe63a8883d0182 0x1cc22887930ebd))) (q (q (w 0x170c377845f0ee2 0xd4425684c90e4a 0x6ac12481b304b2 0x85c2b1859b0b22) (w 0x174c17c817709d6 0xa6c38282150a3a 0x176c3ba85290a4e 0x30641e80c10ea2)) (q (w 0x11e210ac3cf078d 0x80404e421787de 0x2fac28d409d83fa 0xbe656381768403) (w 0xcee1218a530c91 0xde603888370989 0x1d421dfc0c10ba9 0x1cca1e3c7750bb6))))) (q (q (q (q (w 0x1dc43b987770c66 0x4b43fe8a028c93 0x1a0e3bb871707de 0x16fa3fec4eb17bd) (w 0xbbc0bb48379332 0x232c41b487d85ee 0x13fc2518776906f 0x1d0c3b981cb0ee2)) (q (w 0x221c34081769147 0x235e1368748914f 0x232c2df8a9d1331 0x2d7c17785c491d7) (w 0x248606088c691f3 0x20ca324cafb0c91 0x1d9c41e89910932 0x9c439f4833891e))) (q (q (w 0x71c10043f587ea 0x4e41fa473f839e 0xfd652787248273 0x1e400783f312ad) (w 0x1f74106842d034a 0x1a9431586751142 0x16840e588a30d56 0xc0c1e3853f107a)) (q (w 0xd643b987770946 0x16443b7400f8ee2 0x11443b3895d0eee 0xe823b7c75f107a) (w 0x1fa22e3c5910b8e 0xa4405b817705ce 0x1f7641e88290afa 0x16842de82bf0c92)))) (q (q (q (w 0x14c4299853f107a 0xf1c29a87251572 0x17341d046498e86 0x1fa606083c70a62) (w 0x19ec31d88990e65 0x23a412f83e5085a 0xafc3f488290afa 0x14a42e385bd0c92)) (q (w 0x14c441e84510182 0x1d7c1ac85351572 0x1fa61e385330ee2 0x226641e8a8717bd) (w 0x22642c885cb0741 0xf1c298883d0182 0x24a60fe86489147 0x228c3a1800f0b22))) (q (q (w 0x1dbc3f48565044a 0xdb41c1845f0ebe 0x20f4228834b069a 0x1dcc29987711572) (w 0xefc29a87250a62 0x153c324400f878e 0xf1c3df85cf153a 0x2644419861c86db)) (q (w 0x2ae441e836d0ede 0x14c43b985330ee2 0x1d0c1e385350e4a 0x97c481873286db) (w 0x149c5ad863f0aca 0x16d42dc83510eee 0xdb42c3859b0b22 0x14cc3b8883d0e86)))))) (q (q (q (q (q (w 0x14d439285310ee6 0xdb600783c7077e 0x73403f83570cad 0x228410682110972) (w 0x1aac35283eb0c56 0x128c1c884fd0d7a 0x1c44005886e8a9f 0x4fc04080090346)) (q (w 0xe640f58bdf024a 0x98c2a787670f7e 0x14c43b980c104de 0x1dc40c082250746) (w 0xf1c29a87250a66 0x12e41e284fc8017 0x18ac34a887b0422 0x2c2b786c10d7e))) (q (q (w 0x1c9448187330302 0x14cc3b884a30a6a 0x8941e385310ee6 0x1d9c3df8baa8017) (w 0x21ec27e838b0722 0x2c12f856f0d7e 0x1ddc29384a30aca 0x16442da85b906a2)) (q (w 0x20f406085870b36 0x14c43b985330ee2 0xdb400783c7077e 0xf1c2aa88988017) (w 0x20f43fe856483d7 0x106c4fe454f878e 0x149c4c883510ede 0xdb400581eb0a9e)))) (q (q (q (w 0x2ae441e80c1001e 0x14c43b985330ee2 0x1a0a005c3c7077e 0x72c419875f17b6) (w 0x126424987430ece 0x173c2a78351091e 0x20f42b285b50706 0x1c9429887731572)) (q (w 0x146445e83c70a6a 0x24a2007c3bf0016 0x7ae1e3855503d6 0xdb60c0826d0d75) (w 0x72c1b68bbb0e65 0x128c11287250e86 0x1bba20dc7710eee 0x18ac107849980e6))) (q (q (w 0x97c129856f0d82 0x205a2a7c225078e 0x1d9c1f2875f08be 0x2ca42b68bc70716) (w 0x1a8c43888a10a06 0x60410686230c4a 0x3042a789030e66 0x161c11285350e4a)) (q (w 0x1ddc25185b90b3a 0x20f400781eb0b22 0x14c43b985330ee2 0x1d7a22fc3c7077e) (w 0xeb403f89910ff6 0x98c358886f0746 0x14fc2b6856f014e 0x1dc43bb84a3044a))))) (q (q (q (q (w 0x68c3998725038a 0x106c22f832502ee 0x1dcc2c385910b72 0xf1c29985350a62) (w 0x2c00781eb0b3a 0x842005c83d077e 0x2c360862b0932 0xc940c0817704b2)) (q (w 0x89439287710e66 0x16742c885b90836 0x3c0f58587107a 0x14cc29a85310ee6) (w 0x2d82005c3bf078e 0x8440bc82bb019e 0x1b0431587c10932 0x240c12f82530ade))) (q (q (w 0x16e43bb84a30016 0x7ac2c3859d0b22 0x1dcc392800f044a 0x14cc29885350ee2) (w 0x2e1e3883d077e 0x2c1e38557077d 0x1ddc3fb8766801f 0x2b4448e88450ee2)) (q (w 0x1fe1e783c7107a 0x1dbc053c9950ee1 0x199435184fd0942 0xf3c3b383910792) (w 0x14641ed89e50ee6 0x116c3af807f0aa2 0x1c8c007883d15c2 0x238400583c708a2)))) (q (q (q (w 0x2b841ed841513ca 0x2c39183c70182 0x15b43e186c080ff 0xf9409285870946) (w 0x121424685cf0ee6 0xee452080c112f2 0xf8c4e4877707be 0x140a0f5c83d078e)) (q (w 0xe440e583c90d52 0x1d0c46c87730946 0x562129c205078e 0x97c18a83ad824a) (w 0x21c4281856f0382 0x19b433287c10d46 0x1dcc25183910792 0x173c2c385b51562))) (q (q (w 0x12ac0f5876704a6 0xee43bb8ad10ee2 0x1fc1f183df1392 0xf3c1e3883d001e) (w 0x3e005837d0e46 0x14642a8895d014d 0x1dcc22d875f08a2 0xf6c4f288e10ece)) (q (w 0x15f43bb80c10e46 0x2c5708415083a 0x2b8445e883d078e 0x12a203fc3c70016) (w 0xf6c4f2807f1242 0xf1c007849900ff 0x1fc005400f8016 0x2b740bb407f878e)))))))))) (q (q (w 0xf1c41e82430492 0x29c535855e814f 0x14d403f83df0772 0x1c8c1be800f0e4a) (w 0x2e41e83c70016 0x2f9a007c7270df1 0xd4c1e6407f8df6 0x94e339842c814f)) (q (w 0xab21dcc4bb0951 0x35c1bc43bf84da 0xde60728378882b 0x245c20dcaf30b75) (w 0x8bf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,14564196481),(7,9150233614644098236432),(12,114910240563337),(13,14966702233),(16,1035927981128999055),(19,14564253847),(22,46525596582924153230980564185069527050),(23,102266796662930),(24,46528334626506628647457288874960748550),(28,954875282531164297),(29,65289410679062857111486612),(31,133605495619799),(32,9187573046026918617266),(40,67404514350054094482522262),(42,1071953480082833547),(44,9187519004481060266153),(45,914332989407846546),(49,8523413698179507732623),(50,53199119357155448965939336),(58,222654258888719),(63,1116998272919207993),(70,1085494518957400233),(76,70374851567663),(77,435806883542358030672054009992),(78,936843840987472008),(83,183631797108750),(84,534854176828936409132123234440),(86,963870386218524806),(93,16040878255),(95,8781474434036232544391),(96,14966849665),(99,65288783476248604570755222),(100,1094492921246490777),(116,25993897478173524536410118),(124,67103352950441142543122578),(126,64684246671374755394920582),(127,74961592138866218083991577),(128,604188189753717388217981264050),(129,1085473625350676640),(130,17833685210871661313736710),(131,9187573055373639557289),(132,86747216783386328040857614),(133,1121523313292009641),(137,16712081601),(139,14630608971),(140,55616380669045303061651592),(148,981886983817609243),(151,213858971246598),(156,4243192539749424783379),(161,102265051635847),(163,119859250954395),(164,1080992568060379280),(165,8486322008206566809616),(169,9150639005139001606187),(176,106114617417881),(180,833266548458487961),(183,601709892007997355495731306630),(189,1121528813870317752),(190,31131758528153741401669642),(191,576519580135342127),(204,1040455773166362759),(205,1040432681274515591),(207,1085496718316282025),(208,596759038619039029267589882026),(210,891425031574052344718489616454),(232,17531121683048928624328710),(233,32038452888361113923944458),(238,1058470172212813997),(244,1080990361923018823),(245,37555153553317587737659642414168334350),(251,98967926169768),(253,130304208887976),(255,581888342498510284646044065931),(256,33853944681715447718035462),(261,130845172359183),(266,183632468197446),(267,12765664862997775466522),(284,11806492734451232350225),(287,106114953126063),(296,69520318997290987234385962),(297,35063091961362347096424518),(298,1117014766332076160),(302,1004398935782244491),(304,1094477526070509718),(309,11437247068317056942099),(315,828762948898070675),(317,1121529913046163637),(325,7583834159),(327,15385107005820423782420),(330,1121528812863299737),(333,1121528812058017945),(346,828762947891413043),(362,8781690607368437637255),(368,70374851321870),(373,828762948696744074),(374,1121529912375124149),(380,8892389088408227872910),(382,1116998273120780440),(383,3449203),(384,1116998273120706712),(390,9187564045975697359017),(395,12953542824),(404,157244792987695),(413,8892402627794412347534),(420,216059672625224),(432,8191322754810601742471),(433,8781690634857973473415),(438,2353044271366085089298874074783786),(441,481935743770640398),(444,391857152744415249),(445,7416487435122425118868),(447,136903225057464),(451,1288131758479073302),(454,3357685765020355543046),(457,1071953479747092526),(460,8191345281055344517259),(464,599233709365916789913845137612),(467,1630361895557636173),(469,183624683593798),(470,19194404878),(471,8707921672963121168558),(474,1071985919098724522),(476,131407344902371),(477,8670987648018593210506),(478,31435871780660690543067206),(479,11437499272096353927190),(483,16107700353),(489,1117012566838542363),(496,16107839632),(497,14295900304),(499,27506272503542194532073478),(504,1085498363892015185),(506,16175054894),(509,133605092925618),(512,8486488680434569994374),(516,8966135553199758000274),(517,1040455773703315625),(518,599232500440088165882096926854),(522,391857152744169489),(525,75264635318068610969821394),(527,119855357845551),(542,599232499111769452597506064552),(551,1058470171944280203),(555,136349643120727),(556,1121523314097250473),(558,977399328853729337),(559,75264635367608206870896850),(560,119311441690777),(562,136903761952921),(564,1117025214511390934),(570,9187573055922724602068),(574,1121529913650462902),(575,12550832296),(587,8929066404873044705419),(588,9664061455),(600,3947868971642804027406),(608,3837386691975114735630),(609,1121529912375287977),(610,19193315345),(619,1121523315976298665),(633,75264487744095128357609640),(634,132506923581613),(635,74962256325246109491724454),(637,10552406893410900205585),(643,1504258906229702670),(650,71032730817081812624703643),(656,9150670557278186627245),(661,1085495067303846033),(676,119859250856064),(677,1292596318933803034),(705,1292596872448065618),(710,124830593980743725642899485),(713,1121528813870317781),(719,1117025764334338260),(726,133605830877365),(728,576527280542253112),(729,4722911480553876947000),(736,1121523865061097589),(739,5050926653566004660210368975110348),(744,3473536),(750,213856219643910),(751,71939720181062681064751242),(752,216055242899462),(753,213308745809960),(754,222652312666118),(755,224851335921670),(756,224853617901608),(757,1121529912375025817),(758,3449143),(759,102816418168989),(760,3514655),(761,3547451),(762,3383424),(765,1121525515335155826),(766,3449113),(767,3514649),(768,542274261241364605049249054859),(769,12953526455),(773,8590319642),(774,2351232),(775,216057524879400),(776,589329584920792334981152489639),(777,220455571390504),(778,3539072),(779,218258695880776),(780,136905506881720),(782,134156593627341),(784,1445681871819456526),(787,4722830383870988599310),(789,3547439),(791,136903694672053),(792,316949224343213723158590046230),(793,2434173912501107104681488659439663),(794,15705260107),(795,132506923581610),(797,3547447),(798,157234122432526),(799,287236849716500806075570077743),(803,13208332681418425950255),(806,117657945956491),(807,2176968032516785356826),(808,129361814882706616601763866),(809,3547457),(810,8781442908838773792903),(811,3099395317538511470598),(812,4722776358269995270214),(813,12322906983029065572432),(814,1089973376754573478),(815,224306009833544),(816,128654537875499),(817,3023183),(820,3481935),(821,3514703),(823,186368428949510),(824,1860035030454779926),(826,3449175),(828,3514711),(830,9187577548526832779416),(831,8929061902373466005673),(832,132507124760749),(834,8855473083357954695207),(835,3514715),(837,1072111387911986405949902807054),(838,1085498366912733360),(840,35063091988392191936053318),(841,4722848400468722704410),(842,3481959),(847,75264524642109965081100456),(849,3416427),(851,157234122432534),(852,2974031),(856,4132561606655254822952),(857,8590467128),(859,134156593750236),(860,1071985919098839245),(862,35063092006408789468790858),(866,13355924648406880313355),(868,238052857880624),(870,3449209),(871,4722875449006535221296),(873,136905573728361),(874,8966117539350064611467),(875,119857236893723),(876,8590467120),(877,3383631),(878,3408000),(879,3440768),(880,65890405186610261322448925),(881,576509136654090262),(882,133605831123122),(883,1878051077896093722),(893,1116992773347090489),(896,117659959230487),(906,1288149350664855574),(910,1080983767806246939),(913,14832836817),(915,66524816007216),(916,1121528812796190873),(919,252231818856939542),(927,277331515976455218006417620998),(933,13208337187767973240879),(942,981902378725490711),(944,3948013091778749390862),(945,70730203930465924903460878),(946,576487143736950822),(949,8634058074443668545626),(964,1094502817254269082),(965,95667176218673),(966,3383583),(967,2629919),(968,576496490122526745),(969,463919145969459214),(970,2941231),(971,136354877808745),(972,8781492448434473517195),(973,157236270161942),(974,4722659247634971279374),(975,3088705),(976,12482994203),(977,1094503917571219657),(978,1360181098864492558),(979,13872496542763753201752),(980,1035947773545725979),(981,4722875425365424259089),(982,1071983718934585510),(983,4722884455657577693222),(984,824256599686439062),(985,74962256325246109492125894),(986,544999334170386520),(987,71937986182618902122774670),(988,74962256325246109491986630),(989,8966117539901095993546),(990,9150620988537844391975),(991,14832853192),(992,3547423),(994,70374851567630),(995,1058448728514674830),(996,11142297321521979711530),(997,828762948495417479),(998,8966203116540420317386),(999,1441214007528063023),(1000,3506304),(1001,576491542320398358),(1002,2482463),(1003,108205613165563492789141574),(1004,6511255160321369749598027043495974),(1005,1121496924475957398),(1006,604188189753600277585306419329),(1007,1094477525801844870),(1008,11437526296992653131814),(1009,999917328803635350),(1010,1062978716488294539),(1011,1657386792259166225),(1013,8929174493463661822102),(1014,132506923630800),(1015,1121523864993988761),(1016,136905506832562),(1017,576496489652731918),(1018,105559223697435),(1020,75264598406561664846864536),(1023,3416379),(1024,2580767),(1025,9150404801458388541468),(1026,8781690611216795689130),(1027,3481903),(1028,4169256925423617753102),(1029,9187573047676051587223),(1030,252231819058135054),(1031,4722830383871055749134),(1032,824258249557745814),(1033,8781442908839042203787),(1034,1040432131183337622),(1036,1121530462063755417),(1037,136343804387383),(1038,136352328237113),(1039,213310893555784),(1040,8781708627814328426662),(1041,1062978718233223343),(1042,8191345281055680061587),(1043,2176963526167573512214),(1044,136905506963634),(1045,1094504467595583658),(1046,1004420377198420115),(1047,3416411),(1048,136905507012824),(1050,2744607),(1051,136905573990572),(1052,16644964481),(1053,1121530463137374361),(1054,16644571265),(1055,1085494517078286505),(1056,12953485480),(1057,43985431379982),(1058,9187564045974623625361),(1059,40686628061198),(1060,1040432130981970062),(1061,13208413754460270542886),(1062,128650578813027),(1063,14631010331),(1064,216198623187353614),(1065,111829881506892948957519927),(1066,74962293218737005958398120),(1067,1035930179346415643),(1068,8590114830),(1069,842274297670213779),(1070,1085498366644265136),(1071,3481969),(1072,130857655943341),(1073,1094477526070583435),(1074,8634076146023963771018),(1075,8486484158686758821927),(1076,986406530055766216),(1077,252231818856939545),(1078,1918659564040838266886),(1079,32340684347767820887670790),(1080,3416435),(1081,11142315338119445266446),(1082,1612380482732572742),(1083,9150639008432972570679),(1084,4722659243236857823246),(1085,3481963),(1086,136901614207129),(1087,1116998270905163831),(1088,1071985919098314891),(1089,1071985919098216587),(1090,1094495120403939478),(1091,15839494325),(1092,130853629173902),(1093,1414193508872806426),(1094,1396163716999208998),(1095,1103514963975757970),(1096,8781438401940410212494),(1097,8006792252681929171110),(1098,112443752355270242096021554),(1099,8781695141208057757735),(1101,7416487435123968778406),(1102,157236001628185),(1103,1094495120404332698),(1104,3449191),(1106,134704738697353),(1107,8892402629996455788712),(1108,113643749955257344492765209),(1109,8634112159971199967296),(1110,136903694680169),(1111,9187577558973267247304),(1112,1914089222441615402),(1113,71031291808897980798419078),(1114,8486326530506415587462),(1115,106115020226720),(1116,1094477526070542490),(1117,106115221528736),(1119,1121530462131003561),(1120,8228072111824878878862),(1121,8966117539351138853014),(1122,1058467972921270426),(1123,16175128798),(1124,1121530462063894697),(1125,136905573990569),(1126,999917328870744214),(1127,999919527894032538),(1128,98416760938634),(1129,999919527893639322),(1130,1094498968359362743),(1131,8855274888140710928435),(1132,1085496717980680366),(1133,8929246551057766998185),(1134,1099011915513651410),(1135,157783878352922),(1136,8634076146574324023500),(1137,7505387856700126030729720984199195),(1138,8892402629997260972201),(1139,1094495120404390089),(1140,1099011914909311159),(1141,136905574023384),(1142,8590147606),(1143,8590114833),(1144,1040432681274704047),(1145,70374851567638),(1146,1040432130579177622),(1147,100616656593031),(1148,75264192533143952133660801),(1149,576509136654090295),(1150,70372704010266),(1151,576493191252230170),(1152,8486502191785355919560),(1153,8486331036855090684078),(1154,130307900211400),(1155,157236001693722),(1156,13208413754460270772294),(1157,824256049930616982),(1158,8670811988390934077609),(1159,116010826260627),(1160,9187550532427432263849),(1161,1121529913046130869),(1162,8781695141208057888968),(1163,1121530463808970968),(1164,1121502422369616022),(1165,136905506963666),(1166,136905507045596),(1167,1071986469457453099),(1169,777520040665255826518918438959),(1170,9187577558973266985127),(1171,1121529911972389045),(1173,16175161566),(1174,8191340772507713495179),(1176,133606502260949),(1177,8781713157805590659276),(1178,1121528814205984976),(1179,19193348113),(1180,69521425950599285541626006),(1183,1099010266179010764),(1184,2842752),(1186,118209782145162),(1187,70373106712624),(1189,12953387165),(1190,1058442681200550027),(1191,238052857880632),(1192,136902151184556),(1193,8781442908838840983698),(1194,1666466560019808338),(1195,198463056855046),(1197,8892402629447102709964),(1199,9187559541275551695048),(1200,1121526064285843656),(1201,999920078252826699),(1202,999917878961135639),(1204,8781713157805590683853),(1205,14832697501),(1206,73148203422957272563351750),(1207,1085494518957662409),(1208,1085498367919333552),(1210,133605831139541),(1212,1085496717980950733),(1213,106114416181405),(1214,999917324843294791),(1215,15772475614),(1216,1071983720075436198),(1217,8929066404872709161106),(1219,1540287703315832914),(1220,1666466566462398514),(1221,1094477526137757862),(1222,599233709660938544266187636774),(1223,9003105606937009922230),(1224,136903762043084),(1227,1085489568872742976),(1228,12416549032),(1229,1121523865061171353),(1230,136904768413877),(1232,15973703895),(1233,1090000867967975594),(1234,842273746773524627),(1235,1121529912375042229),(1237,1121523865061089449),(1238,1121523315305275561),(1239,1121528814138753193),(1240,65288783422205408773849233),(1241,119311374540951),(1242,1085498366912848048),(1244,1094498968963309715),(1245,1121529913717514440),(1248,1067475172176052429),(1249,1121529912576647383),(1250,8966135548799832473746),(1251,1121529911972421813),(1253,9187573055922657452232),(1255,1121528264047395029),(1256,9003105606937009897652),(1257,136905641001160),(1258,75264487744112721952964777),(1259,105564726624314),(1260,7121271971550816567440),(1261,12953419944),(1262,1581224),(1265,157236001693710),(1266,132506923507916),(1267,1085497268072095913),(1268,1094477525197996179),(1269,1117025764669882573),(1270,1121523315305160857),(1271,1121530463137489065),(1272,990912328102002771),(1273,136903694680245),(1274,1121530463473434833),(1275,8929264569304701395113),(1276,252231819058159630),(1277,70372703944730),(1279,1121523315305357481),(1280,136904768725208),(1282,931005870027791523546487750760),(1283,8781474434036165386382),(1284,1058448728716075162),(1286,224854087524358),(1287,1747432393037717551),(1288,222657211752454),(1289,1441222253865246745),(1290,1819489987075645487),(1291,102816485294234),(1292,133605831155925),(1294,1094503917571219669),(1295,475424591429361582716973351048),(1297,981904030141407378),(1298,999920078253801619),(1299,8781695141208057569449),(1300,8781708649256550097071),(1301,1040428282691272873),(1304,106115288629401),(1306,73146875099735434166681735),(1307,999919527893991578),(1308,1414189110826254383),(1309,34759827421229969580310534),(1310,106113677852816),(1311,4888595568657767060404891605606545),(1312,114912589840528),(1313,1288061932712206361),(1315,98416425255046),(1316,8486502191235264069766),(1317,1094498968963571890),(1318,73450582456316567458594962),(1319,16175055023),(1320,1040432681274695830),(1323,128655343083563),(1324,14832853020),(1325,13651113095330943262802),(1326,1878064824006098994),(1327,8781447412438468468878),(1328,11437499272096421175334),(1330,8670987650767305162925),(1331,71032730830600308289519770),(1332,128105185681579),(1334,130873009199293903900368938),(1335,8929296117045101379750),(1336,172629432950834),(1337,134154512908402),(1338,8228076619823022727334),(1339,9187564047074940698790),(1341,13577380161131920097297),(1342,8590319638),(1343,126456051392551),(1344,1080966175620202523),(1346,12483526683),(1348,1085496717980590253),(1350,824256600088977543),(1351,1085464278964977830),(1352,102816283992218),(1353,1116998273120755879),(1354,8781690634858845749382),(1355,1071958427885191337),(1356,1288077326143430681),(1357,995415378779332754),(1358,16376365229),(1359,71937949244090909535092874),(1360,1117025214175502509),(1361,175929444278319),(1362,129207784300717),(1363,15772401839),(1364,833262149740863630),(1366,15503966383),(1367,833266548525547670),(1368,132506923630768),(1369,73450730043779953600913542),(1370,968374537145409671),(1371,1058473471284658342),(1373,8486321992267675230262),(1374,8781708627814932406441),(1375,1121502421899878560),(1376,6494042137350181625991),(1377,1121515066954801321),(1378,8670811983992216232071),(1380,1067475718978773158),(1381,71939720181063231424790694),(1382,8781704123665549222057),(1383,132506923532469),(1384,1121528814205984944),(1385,132506923385005),(1387,136905573990581),(1388,16711876789),(1389,9187577554022981533865),(1391,1558304301117038618),(1392,132505379938449),(1393,4908912643605202259445476209877192),(1394,13355929156955920621615),(1396,1121502422369714342),(1397,1085496717980975290),(1398,4908912643605091443856000754811030),(1399,134704335896755),(1400,136353804386393),(1401,8597218688323234226386),(1402,8929061902373466046630),(1404,1071984816164249742),(1406,1044952773643403353),(1407,8634098642579275219111),(1408,119311374590104),(1409,106114214731921),(1410,13208386729564038815782),(1411,15906275496),(1412,71939831077705953421156518),(1413,108203104088588605979025455),(1414,119860794843274),(1415,1855553422804656175),(1416,8486502191231237406803),(1417,869296445190471852),(1418,133605830647955),(1419,101167351849095),(1420,136905507012792),(1421,9187573055373639614631),(1422,1094504467058622643),(1423,6494042137350181486614),(1424,97318524297280),(1425,9664602193),(1426,869293696008708268),(1427,75264192537659647664259224),(1428,1630361895557619754),(1430,842273747646120104),(1431,113643749955257346237980728),(1432,1099011914909573335),(1433,8892389112047794995344),(1434,6899906535768945041562),(1435,842273747645841542),(1436,6899911046515666509959),(1437,136904030462136),(1440,8670987630975357599883),(1441,968375087236792467),(1442,1040432681274720431),(1444,71939609680763665520074886),(1446,11437499272096421175318),(1447,1004423126850265222),(1448,70373710807054),(1449,824254950418882710),(1450,70374851567633),(1451,1441222253865263129),(1452,1288149350664855566),(1454,118207768879242),(1455,134703060787329),(1456,19193520150),(1457,10200997911),(1458,122610243788823),(1459,12080971933),(1460,8744797145060078903469),(1461,13355960682153648021546),(1462,6863017558368784269427),(1463,1062978719843737770),(1464,12550766760),(1465,842270998598467723),(1466,1914089222441812010),(1467,213858702778378),(1468,1121530463808970936),(1469,12322934004626560786446),(1470,1071953480082833423),(1471,4827792911429812183138106617438374),(1472,1121529913650503862),(1474,11142099159290017587238),(1475,1085496718316142761),(1476,1094498968694833299),(1477,134155184013480),(1478,1085464278963937319),(1479,950361788171845811),(1480,6899906536868456636566),(1481,97315369525304),(1482,576523978181894170),(1483,1085469777194246313),(1484,13873054991866326212664),(1485,8590147601),(1486,8486484144393913065499),(1487,891425031574052344718489354278),(1488,767614100285683728870908674075),(1489,132506923434160),(1490,73451025250240728497700998),(1491,75264524664632913973436616),(1492,71939831077705953421156391),(1494,1094503917570941109),(1495,136904835915969),(1496,576519582752784426),(1499,157236270161967),(1500,132504104657056),(1503,134702188167317),(1504,211692274780913678),(1505,8929093428670369226921),(1506,1094498968694874259),(1507,13208332681419566800943),(1508,14314966166514163875880),(1509,9187451442788792991913),(1510,136905372786861),(1512,70373106638865),(1513,8781438404139701903502),(1514,8781492448434943303822),(1515,1071953480082612263),(1516,136903694655641),(1518,1121524414548639913),(1519,1532072),(1520,93696215596106098189680687),(1521,576519580135317530),(1522,8892402629997260775591),(1524,8781713157805120503947),(1527,73448995856160250357997706),(1529,9150404794861318774800),(1530,10134487087),(1531,69521204589670402100715667),(1532,1121528812863414441),(1534,837769592356388891),(1537,1121524413810245804),(1538,8966135548799832473751),(1540,616564567462943139589759860905),(1541,132506923376816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ea1cfc007073d 0x7aa246c83d0016 0x157c29a87250932 0x7f425587710aca) (w 0xd2c249852b179a 0x14ae41e800b1062 0x166c203cae3080d 0x1f7430c454f8b9e)) (q (w 0x229a2aac83d0016 0x256c1d883b3061a 0xc3641e85310a1e 0x6922abc353112d) (w 0x1afc1a486950d3a 0x15b42d48371071e 0xd6434882530d7a 0x20d449b41a58946))) (q (q (w 0x49442142538792 0xdc62428a370716 0xf1c060808107e9 0xd442748a008b53) (w 0xf1c41e84930922 0x1f8c3af45b98016 0x60439780cf01ca 0x20f41bf82bf0182)) (q (w 0x10561ac84148c93 0x33c1f285830989 0x10543af844d088e 0x192439982e90e0a) (w 0x14d43b887250946 0x302c2af8ad10ee6 0xdd441887770182 0x1bbc2dd858706fe)))) (q (q (q (w 0xf1c27483cf07ba 0xe821bfc00b107a 0xd2c1a684751256 0x2c41e85b90182) (w 0x14ac1a84415878e 0x16ec0bb859b0a52 0x2c41e8bf9133a 0x21140f54475878e)) (q (w 0x137c2ac87710956 0x10541b889cb08ea 0x3042d4883d078e 0x223a0f5c3cf0b72) (w 0x289424289170b22 0xf24283838b0ee2 0x1ccc4f186090cd2 0x2c06083cf03d6))) (q (q (w 0x16e42d4883d078e 0x149c2e341eb884e 0x164c26f89350fda 0x258c1e64371922e) (w 0x182433a86690866 0x14ae4f180e50c0e 0x28dc1c58125108d 0x14745d34559890a)) (q (w 0x12243e083ac8b07 0x1304259838b0d32 0x12ac2c187730946 0x134c2ac89cb0eee) (w 0x14ac399841508ea 0x7ac1b8877106b2 0x20f41e3800b084e 0x7ae2dc80c10b52))))) (q (q (q (q (w 0x16dc0bb83250879 0xd44293861d110e 0x137c57983f91396 0x2c5fc85b908ea) (w 0x30441e83c7149e 0x7f41bf856486e3 0x13a44ce81770a52 0xf1c0058bf906e2)) (q (w 0xdc60f5875f107a 0x12241a9838b0799 0x5640678125089a 0x1afc3e0866902b6) (w 0x2c475437f8d82 0x1dc44d7884c875b 0x30419288c702ee 0x105641e83c70016))) (q (q (w 0x10f640689650ae1 0xbdc1f2882501f1 0xc9420a81770ada 0xafc21e826d0e86) (w 0x16a41bf83710e66 0x16742c380c10016 0x1d7c1d685910eee 0x3e641e85b903d6)) (q (w 0x160c1f28a5b0ee5 0x13a457987710956 0xdfc1e385c302f6 0x161c060800b0b52) (w 0x1d7c1d685910eee 0x3e441e85b903d6 0x48401280fc81f3 0xdc3f781bf0246)))) (q (q (q (w 0x13ac5fc825905ee 0x486199817681fb 0x2fe42d489e30e65 0x48e41e83c70016) (w 0xf341e787ed0c69 0x48c30486690a0e 0x13ac07c85a906b2 0x12b2091c83d078e)) (q (w 0x20c42998911135e 0x48c3b841eb89d6 0xf1c41e81eb0ebe 0x20d41e641238016) (w 0x1dcc06a839102b6 0x1c141a987670e66 0x170c2cd82f712da 0x30409189af1196))) (q (q (w 0x20c45fc80f90b52 0x20f400583c709d6 0x48619a81208247 0xe9c39f43718246) (w 0xd7409c84fd0a06 0xdcc42384a30d46 0x2d6409b87770c0a 0x12a43a183910aaa)) (q (w 0x2d7c56783210ee6 0x1d9c2d4853f02ea 0x137c3b8837101f2 0x240209cc83d078e) (w 0x128c260875f0a9e 0x12ac18687730722 0x5dc294891d0eee 0x13a426f87710272)))))) (q (q (q (q (q (w 0xf1c00580c109a6 0x1d9c09185a9107a 0x25b43af413981f2 0x211c1a9847907de) (w 0x20c43bb87670182 0x20bc41e800b0272 0xdc442781590c0a 0x1dca060c5a901f2)) (q (w 0x3041c5839115a6 0xf1c29485cf0b36 0x30607c8767107a 0x1d0c15f826d13f1) (w 0xc842e287050e66 0x5dc5af88f9133a 0x4e441887770182 0x48c2d4883d0016))) (q (q (w 0xe2c43088368183 0x1dcc417853108ee 0x213c0ac83730c0a 0x2c24684e912d6) (w 0x1d9c2d4883d078e 0x172c060848f01f2 0x30642c800b8182 0x3e6005833d0ea1)) (q (w 0x48e38a83870e81 0x1ccc382884f0f21 0x48a09cc00b0ea2 0xec4499430d8c1a) (w 0xbfc36f43718a1e 0x62453a43738ade 0x17421c3c2e706ff 0x2be426443ad90be)))) (q (q (q (w 0xf1e2e984f700c6 0x10ca20ac1db17a5 0x10ac1e6443d8cf2 0x1b72215c66b02ba) (w 0x2c36c447594ba 0xaec4d985c2891b 0x156c25f821a8983 0x5763ea815c8a57)) (q (w 0x1f422a7c8b10ba1 0x15662f885558016 0x156e27185330ac5 0x11aa1b3c02306cd) (w 0x204310456d8036 0x86a2c1c2330f9e 0x8410d45939636 0x1f6419e4021843e))) (q (q (w 0xa2605b82888b3b 0x16a629183971045 0x884265837506cd 0x14d4271818d0ab6) (w 0x132e14f8b9e86cf 0x153a2dbc66b0fa1 0x2b842b1454f8722 0x16ee00586b28b73)) (q (w 0x5da2e2cae10ac9 0x11e2191c323063e 0x71c43645c78722 0x5641858047001a) (w 0x1ffc3e885f111da 0x1c412940478dba 0x16de2db865a84a7 0x18861ea83d10cbd))))) (q (q (q (q (w 0x1b8a246c3390919 0x22ec005463586b2 0x121402d84868c93 0x12160c48bde80b7) (w 0xc7400544878576 0x29d418c8b128cb7 0x197c41c82548cbf 0x24642428275047e)) (q (w 0xea4358465f890a 0x19ce2dd87568ccb 0xaf424382bf0cbe 0xafc3394487890a) (w 0x14c18a465f85be 0x5da339c1e11552 0x197e19282990cbe 0x2c4764683856e))) (q (q (w 0x1a0c0c483170d23 0x121c0678315024a 0x8940358600862f 0x1c7436c885910ca) (w 0x15cc1f283270d22 0x121c06786df05fe 0x14e43c0877d0946 0xc743ab800b0f0a)) (q (w 0xc4412f85d30a76 0x1d5a341c31704fe 0x89411f800b0fe6 0x1a0c111821b00d6) (w 0x33c18b82750566 0x121415b4317890e 0xc5e18b830f0cbe 0x228422888ad0965)))) (q (q (q (w 0xd6425186df0c6a 0x121e00586dc890b 0x197e4d6802708b1 0x1a0e3a682cb0e79) (w 0x1a463b681370e91 0x215234ec32f0015 0x23fa352c1710a52 0xdf404b46bb84da)) (q (w 0x1d9201cc3510072 0x41418440978396 0x23b40ac80e100ee 0x2c30a85f30f82) (w 0x554184437d8672 0x1f4c0978bc88d7b 0x17cc08286bd11da 0x1af619c800b0c2a))) (q (q (w 0x36c1be816d008d 0x2c30a87c102ae 0x69c19e40478672 0x23ca0b6c3390016) (w 0x6dc3f6437d81aa 0x3543ce47119746 0x6ac3e347158592 0x1c760f18539043e)) (q (w 0x22e08f808b0239 0x28a2397c0571619 0x128c1b9473f8a72 0x2cdc18780be86e7) (w 0x1e4c38247418ba6 0x29f23b6c7710ebe 0x1d0439280cf0cb6 0x1dbe42687708e83))))))) (q (q (q (q (q (q (w 0x1dd23c2c2050a79 0x2c5fa47918516 0x1d7c24287728f27 0x175429d87710eee) (w 0x2c3c987250f8e 0xac458b82b3019e 0x9fc3a08b3701ee 0x5c45ef4485863a)) (q (w 0x1bdc1b986f08e83 0x964060806f0de6 0x159212cc1130016 0x229401e852707b6) (w 0xf60df8385021e 0xf412482590e49 0x13ac5fc85bd0b0e 0x9fc12f874102ee))) (q (q (w 0xc15980cf04ea 0x29da01ec2b1090a 0x12b401e810f8a66 0x5ea01ec2b304fe) (w 0x268c255839b13ca 0xf40f386370a3a 0xf6158848504fe 0x79e4c8846501f5)) (q (w 0x15b433e834f12bd 0x10dc45f42598b6a 0x24b45ef87bf0b96 0x50424e80570912) (w 0x172c1cc434f890a 0x6dc2e185bd03ce 0xd3c30081fd02ee 0xc13a827d093a)))) (q (q (q (w 0x5221a7c2b1090a 0x5dc1238149864e 0x86413a803d03fa 0x9d6159848503c2) (w 0xc74060434f869e 0x306067834f00d6 0x2d0422284590955 0xacc13f8aa703fe)) (q (w 0xc07d80c1090a 0x306392827d090a 0x88c13a85d3119d 0x197c2558b4103c2) (w 0x121413f831117be 0x13c1e041ff8566 0x172c2e481ff00ae 0x16f41f081e7111e))) (q (q (w 0x9fc0db82470b86 0x3cc01e800304fa 0x12141588bdf0182 0xacc0678b1f0e4a) (w 0x1c9424281e10016 0x1114268404f863a 0x6c24e80fa80af 0x1e3458787508183)) (q (w 0xc743ba800b16c2 0xf601e804f019e 0x5da027cb230ee9 0xfa07dc2df05b2) (w 0x29d20f3c5d31342 0x7fe122818905be 0x216213ac2791021 0x9f624e875f01ae))))) (q (q (q (q (w 0x5da158c7c50e85 0x7fe197832b03fe 0x41e0d5810715e9 0x200453842d98216) (w 0x1d7c38b87671532 0x142424587430e0a 0x964468857b123a 0x19343fc867d09de)) (q (w 0x97c21d85911632 0x6c57482bb15ea 0x44c1988ac303fe 0x966171831d02ee) (w 0x59c03480890071 0xb8c19883470c9a 0xc74561846b0696 0x1b0201cc1ff0036))) (q (q (w 0x72c0bf854514da 0x1dcc31f876f0ade 0x1d0c3ba87710eee 0x97c18e81ff0e4a) (w 0x44c01c87db00d3 0xe618e82e30216 0xe421d80691169 0x166c2e488db075e)) (q (w 0x63c4928b1b0b0e 0x2b0c08582d904b2 0xc740ff81770226 0x12c201cc32f05c6) (w 0x1d0c377877300e6 0x20413e841e80d3 0x1c9400d87050e86 0xae412f88fc8113)))) (q (q (q (w 0x20e40444259819e 0x22618e81ff0072 0x21044fb84a70119 0x1d0c04481090ee6) (w 0xc74392889d0102 0x1d7c0ff801b0e0a 0x2bc43b68603093a 0xe4040849d0036)) (q (w 0x1f42046c1ff0e4a 0x6c455841098d3a 0x72c15b877304fb 0x5dc184830b04be) (w 0x22412d810901f6 0x18143ff85f1026e 0x1d0c0468767176e 0x3ee18e81ff0e4a))) (q (q (w 0x2240bb8a3d0205 0x4240ff80fb0036 0x2343b38bb70be2 0x7fc18e87430e4a) (w 0x19843a140898656 0x3ee1ec83ca811b 0x2de2081c1ad1331 0x269a084c2dd0b2a)) (q (w 0xb7413c85950202 0x107442e846a8203 0x5ee2998b7902f6 0x96e0bb81891595) (w 0x23b204bc179012d 0xf415d425984b2 0xb661718ae9007b 0x40e45c81f90205)))))) (q (q (q (q (q (w 0xcf43ad88a90dfd 0x181c3c686cd0c96 0x40c15e43118016 0x1d62081c27f0572) (w 0x2c3aa875306e6 0x238420c83a0869f 0x124c4f5437393d6 0x27ac43488e0870b)) (q (w 0xf415b43998f7e 0x1e042e286f2807b 0xf2118c2330462 0x12221ecc18f05ce) (w 0xff42c040c18182 0x2d1400d43db8b2e 0x107e044800a883b 0x9da242c49d0f75))) (q (q (w 0x14200427785b6 0xb5629d82d48803 0x289a275cbb90015 0xd2c1b044ef8a76) (w 0x8e62ec823886c3 0x1eaa28ac3970a29 0x14d40d045458bb6 0x15b605b8bf68343)) (q (w 0x28fa295c5330a55 0x57c07e434d869a 0xd9e124836681fb 0x1aca118c2250461) (w 0x2c19f45b58bb2 0x9c4d5433f8672 0x64417382bb099a 0x14e410f44cd89ce)))) (q (q (q (w 0x175c2d945c583c6 0x175e005898c8b67 0x13ca2ecc53112b5 0xf741a644f385ba) (w 0x9460058250869b 0x19c21eec0810e49 0x22422edc64b08a2 0x5045b9460180d6)) (q (w 0x18fe1128b7c8c07 0x6942d185a50779 0x1dbc2e7840f0a32 0x14fc3b983730742) (w 0xe143af877106b2 0xe2c10a41a58eee 0x13b40c780c10aca 0x5dc15b82b9024a))) (q (q (w 0xcbc1a183450616 0x19a433d85f309d6 0x49418540c18cee 0x19ec06085f30daa) (w 0x33c0c780090866 0xd0c0bb82b70572 0x13ac2bc85c9065e 0x231c3b8835907ca)) (q (w 0x33c01d40c1949e 0x10b4219845115e2 0x32c0bb86450cf2 0xcbc1a18351060e) (w 0x15fc30e825f0662 0x26e4527808d0182 0x13ac0d283fd0b5a 0x1dc41ac83e50e86))))) (q (q (q (q (w 0x95449584a90ebe 0x17c4194403b918e 0x1c5c096830b0c8a 0xc741988743011a) (w 0x2244958a4f0e4a 0x6bc1c440c18ece 0x167c21b84430aa2 0x2bb42ea865d09da)) (q (w 0x238401d839907f2 0xd0c18e88c7070a 0xcac197817709d6 0xea0c7c41f1072) (w 0x63c4dc805b07fe 0xcc418e88c70952 0x20e4495841f1072 0x22412a403b883e))) (q (q (w 0x20e201dc03b00b7 0xee01d805b0182 0x16a060c089149d 0x1b843b3405b9072) (w 0xe3c01684b4831f 0xf24251812b0e0a 0x33c3bb830b09f6 0x17f445085f10cd6)) (q (w 0x18a415c857f0ffe 0x84c12f86230c4a 0x1bbc0bc807300d2 0xf3c1c08ae1037e) (w 0x12443df84ed0aca 0x17342e58717031e 0x277416f82570662 0x1d0c254808d0ee6)))) (q (q (q (w 0x304392831d1256 0x95446384eb0ee2 0xec247805b0112 0xb8c083402d8ef2) (w 0x10c201dc173005a 0x2bd4067861908a2 0x16e01682e30576 0x842034c4f302ed)) (q (w 0x5e40c487250f16 0x18ac33a831d00b6 0x2c8c283866d0cce 0x12bc034817306b2) (w 0x302457e405b805a 0x59418e876d08a2 0xb8c034817300b6 0x16e2578427005a))) (q (q (w 0xd1c195803b02ed 0xb4171805b063a 0x1c9202dc32f095e 0x5dc10880698312) (w 0x2c644fb408982f2 0x23601682e309ce 0xcac0bb8771063a 0xee046803a8183)) (q (w 0xd1c083c32b02ee 0xcbc02d80c08257 0x12dc1ae886c80b7 0x7c413382710086) (w 0x2243bb80090a8e 0x1dc458d802502f2 0x2345a182b9056e 0xc2c0bb825f0346)))))))) (q (q (q (q (q (q (q (w 0xb8c195832f0612 0x22844038743005a 0x181430386090ffe 0x1d0c3af863d024e) (w 0x41a012c05b063a 0xaea02dc3470c92 0x2f0c0c480bb1016 0x1c439286ef140e)) (q (w 0xb4171875f0102 0x22619789db00d6 0x5dc25487f91785 0x594125832b11e2) (w 0x1c439286ef154e 0x107c01682e30102 0xb8c09540c1865e 0x30402d4107805a))) (q (q (w 0xb41718089084e 0x11aa012c025063a 0xaec08683831016 0x12a430c8b191432) (w 0x5dc0468bc30312 0xb4171832f154e 0x22640587f880b7 0x24744dd803f0cf9)) (q (w 0xe0c29e80890a0a 0x164430c8b190baa 0xb417182bb15ea 0x943ba4089811a) (w 0x2361988716804b 0x4340444025804a 0xaec57a81770c32 0xb64197810705c6)))) (q (q (q (w 0x14ec5374089805a 0x27cc2798279004e 0xb8c15d8ae902e6 0x13cc4204027805a) (w 0x18f2060c02d0076 0x1d0c3e885f10102 0xcc401287250e2e 0xc7401c805b063a)) (q (w 0xb417183470656 0x2a9c013817680b7 0xec197819703fe 0x1dca013c05b0182) (w 0xe44bf8089012e 0x9c39287430656 0x894012802d0182 0x94a012c31d00b6))) (q (q (w 0x9e3b38117026e 0x9601681130049 0x21a013c0270ddd 0x178430d402d95c2) (w 0x27c4048013030e 0x1e345b081590d22 0x1e0c16b87088027 0x10ec0e582bf0c32)) (q (w 0x107c328830b067a 0x1ffc32580250ea2 0x2d64302878d0be2 0x127439287430dae) (w 0xee55281768073 0xfec1a8405b894e 0x2c2402a85270fbe 0x6342af835f06ca))))) (q (q (q (q (w 0x174c2718249107e 0x25e57c8ab08113 0xdc42b08a690ab9 0x1764060c3b50a3e) (w 0x436011844a820f 0x4ae38180d50e61 0x1de416680d50fa5 0x1edc08f41878e0a)) (q (w 0x112c00e80230052 0x20401c401d81e2 0x1ecc22540238e4a 0x24fc1a8857906be) (w 0x16c2014c1e70ba6 0x6dc5154039859a 0x78423f818f89de 0x69614180090036))) (q (q (w 0xc640058b570ea1 0x213c0ab878d0c96 0x35424e81770bde 0x9fc39981a50e0a) (w 0x6fe5b0872482af 0x17c40df81e1031d 0x1de416682a90c72 0x1c1406a815700b2)) (q (w 0x97c3998009034a 0x2d8202cc28304fe 0x63e382815781aa 0xa9416483190ea1) (w 0x3540c786070bda 0x64c0bb87330e0a 0x174c1b284d102f2 0x1640cc801b0e4a)))) (q (q (q (w 0x11fa02cc25f04fe 0x10fc26384d10362 0x1662e980590b0a 0x1a041e78ae1004d) (w 0x63e2e9834b0f72 0x20bc27088390db9 0x45c0c7847906a2 0x1d9c3a18773026e)) (q (w 0x171a0c7c5d3098e 0x63c0bb4193826e 0x174c26884c70362 0x63e24e83e5087e) (w 0x20a40c7805b14c9 0x131c26881b102ee 0x25d42e98585087e 0x6445c5405b80b2))) (q (q (w 0x10fc577828509a2 0x1640f385d30806 0xacc014418f80b6 0x14a4296852509ee) (w 0x8a0ccc1710ba6 0x20ac40280238036 0x66419a81f903fa 0xaea0ccc5d30b22)) (q (w 0x5dc205819100ae 0x1644ba85d30332 0x15e0c7857d00b6 0x20e40c3c1870e65) (w 0x1b5c46f8b588333 0x6f408f8198834b 0x164412f817709c6 0x1d8c3a141bd8992)))))) (q (q (q (q (q (w 0x7f410d87250102 0xcd427b80c103f2 0x164412f81bd02e2 0xbea0dec98106a2) (w 0x6f40dd8177065e 0x174c26484d10872 0x2bc0558975093a 0x16c02c8057138a)) (q (w 0x6f60c7857d0b22 0x6fe20588411525 0x674340802d1111 0x138c5f2402d82ee) (w 0x25bc1a88527005a 0x63400d8198805b 0xcf43c78b588333 0x1d443a1808b0df6))) (q (q (w 0xcbc444806b010e 0xcd43dc8439037e 0x67455280290696 0xb441c819902ee) (w 0x12742e98591037a 0x142be825f12ea 0x271405780ab000e 0x16c02c818f00ae)) (q (w 0xb61be87428053 0x15e3b387330e0a 0x32a02cc1db0041 0x56202dcbbf1712) (w 0x1612045cb590252 0x242a055c4030506 0x764111418f8356 0x11042c241998bbe)))) (q (q (q (w 0x174c19d419d8566 0x1dcc0138742837b 0x6662e98198804f 0x6fe0028007010d) (w 0x1ccc38280d511d9 0x6842dc81be83b3 0x1c0f68249043e 0x157c0e081a0800f)) (q (w 0x1a242f985c90616 0x1c4e283e508f2 0x57410940078492 0x29fc0e5808101aa) (w 0x1c00d87250e0a 0x1ccc3a181370722 0x174c0bb87670ee6 0xa44e8849d12ea))) (q (q (w 0x1c0fe86a4800f 0xa42e989d10b22 0x7f448e8854800f 0x79c2e981710a52) (w 0x2b84013415d8052 0x6862e98561079e 0xd342b183cf004d 0x5dc21a843f09da)) (q (w 0x149c2e4857d06a2 0x25d42e9815d0342 0x1b643a84027893a 0x9c112841f004a) (w 0x1e443a84007800e 0x1e6c3a74027804a 0x1f4436c85f10e7a 0x96c112818f019e))))) (q (q (q (q (w 0x107c2e980270e4a 0x2d4a013c171004a 0x9a0aec01b01e6 0x2b0a013c007093a) (w 0x2c1c48e41a1886a 0x1b5c2f8865083ff 0x6743a187510116 0x8c10f821b00d6)) (q (w 0x174c19a81fd03f2 0x8e012841f093a 0x5da045c60d0115 0x3012011c0270046) (w 0x1e5c50240278882 0x67641c87750ef2 0x1e1a10ac6830e55 0x94e39c87570596))) (q (q (w 0x672023c137008d 0xa436f86cd0b0e 0x8c4e885911072 0x2cbc3bc4255800e) (w 0x1dd436f86cd0ee2 0xdec2b642719072 0x27142258331177e 0xf9422887050b0a)) (q (w 0x1d0c0c987b5059a 0x1d9c3b887730e66 0x9c415f8775004e 0x164441c86dd105e) (w 0x9543bc849d0b0e 0x8c4e885910052 0x2c0c3774007800e 0x6c55281771736)))) (q (q (q (w 0x2cbc0ce82cd0e0a 0x1de409b86df0d9a 0x1dc439987430eea 0x1c24e88390ece) (w 0x8e4e885870052 0x1c9403580cf1181 0x1d0c04c87c511e6 0x24cc29281770ece)) (q (w 0x174c24e81071072 0x15e408688c0804f 0x57455a80f708da 0x7e41cd81770012) (w 0x148c2e7850f075e 0x2f14013834b076a 0x41c4ba81e70046 0x8e2e9849d000e))) (q (q (w 0x246c23e81a103fd 0x1e0f380070046 0x246c0ff84351195 0x4e2011c1e70b22) (w 0xdc0b54027893a 0x6c54b811f023a 0xc9c18780cb004e 0x174c2bf88e9063a)) (q (w 0x110400380ab12ea 0x14c52f8952806f 0x5aa029c315028a 0xd4015811b010a) (w 0x14c0f080090316 0x25d424e85d300b6 0x10fc22080070156 0xc9c00d80370af2))))))) (q (q (q (q (q (q (w 0xae003831d000e 0x1c24e831d0271 0xae003802b064e 0x15e401587b104c1) (w 0xae0038441006e 0x149c570837507bd 0x6a01ac55f0ac6 0xc7418782fd152e)) (q (w 0x161401180378ba6 0x14e003802b11aa 0x91c0da816b0151 0x174c02a8327063a) (w 0x1f7c00340998036 0x20c0b540ab8b0a 0xc9c18e821f0152 0x78404c81ab035e))) (q (q (w 0x174c00d80f10156 0x14c003802b12ea 0x127419381388133 0x3c62c187748153) (w 0x264086c31d0151 0x266003802b11aa 0x1c01588d50219 0xdec00e8368821b)) (q (w 0x43400d832700b6 0x15f402980990896 0xa44ba85d30056 0x20c50f401d800e) (w 0xa610d821f035e 0xae0da8247143d 0x86c014818b0155 0x16c18e843b0056)))) (q (q (q (w 0x174c1878975064e 0x161446a857d006e 0x1c011801d086a 0xc9c18e80270036) (w 0x7421a800711aa 0x2ca2003c00708fe 0xca40e586050d46 0x763b387430ee6)) (q (w 0x22a011c2031239 0x2c19a888900d6 0x127400d88410ba6 0x1c12013c17717be) (w 0x1aa41e440298e2a 0x15a01bc4fd0057 0x2c5ef849d004e 0xcd418640279082))) (q (q (w 0xae4067800b093a 0x8c1808a9d0aee 0x2c7440a405383ce 0x3cc00d81e716d2) (w 0x266120894c80b7 0x2e408a81110139 0x1f943978009010e 0xae455a81fd1112)) (q (w 0x14942bb8575028e 0x12a454e8861066a 0x14c00d80f300b6 0x5dc5ef8841004e) (w 0x1c0f3849d0ba6 0x25145f782bc804f 0x9c2e98189140e 0x91c2e9865480a7))))) (q (q (q (q (w 0x27644d836880b7 0x274225889308d9 0x27ec3a1409d85fa 0x27406280b9024a) (w 0x86c0e0805b0016 0x216204ec5d3048e 0x15dc2cb809d019e 0x1ac48e85cf066e)) (q (w 0x86c11081e30a16 0x2c0b881e70ba6 0x242018053094e 0x91c4a6800700b6) (w 0x3b408c409d804e 0x31600580568157 0x127406280ab066d 0x6bc02d800902e2))) (q (q (w 0x2534029809d035a 0x672055c027048e 0x161c0ac86070d9a 0x1ac4f48581024a) (w 0x2ac2e281e30fbe 0x6b40d88b191562 0x100c02984a7013a 0x2534003805b0012)) (q (w 0x130a029c027048e 0x2324482409d88b6 0x79c2c8891d013a 0x5e42ce409d804e) (w 0x1ba437c86f117e6 0x1b3c112823d0436 0x2e6a055c00b0eea 0x2ac3a786ed0fea)))) (q (q (q (w 0x2c2e785190a16 0x2d5439e40ab894e 0x316005874f0dda 0x2fcc19e879f165d) (w 0x3b637c86f10dea 0x1dd4005823d0db1 0x161c3a8800b01da 0x12742e9809d0156)) (q (w 0x14c00384a703ce 0x24340d9898a8157 0x2c2a440ed8312 0x127402780ab01da) (w 0x1d9a027c053004e 0x8840f1806b0562 0x2c24e85d3151e 0x9c027824904fa))) (q (q (w 0x1c1453f886a809f 0x129c029c07f0e66 0x13c392801b000e 0x3ce2bb86b68157) (w 0x2ac40d881bb056e 0x2ac013800703ce 0x129c07989028157 0x79c05580530366)) (q (w 0x6c00384a7004e 0x14e04e804f0e4a 0x1dd411980290e65 0xb5c2da40298ea2) (w 0x8cc16b89468157 0x2c3ba87790e0a 0x1c943a880530036 0x4a027c09d009e)))))) (q (q (q (q (q (w 0x2c19e864b0102 0x1b6c1e54013895e 0xcf404a864b00d6 0x109419b806102a2) (w 0x158c01a83cf07c6 0xd9400480430026 0x1d4426783530872 0x1c9415f81bb0372)) (q (w 0x15dc2bd828104b6 0x63c15e82610576 0x5c40f3849d0ba6 0x64414e800b0346) (w 0x9c003804f0952 0xd600e87248027 0x6dc0dd80551316 0x4c2228945099e))) (q (q (w 0x128424e85d30322 0x1c02784a9004e 0x1bfc1be873c8027 0x10e005872d0e9e) (w 0x139c22c84390b85 0x1c0c023870880a7 0xb43b340478dfa 0x10c399800b008e)) (q (w 0x13c013849d0346 0x3c374402d8026 0x1c41108225048e 0x1f143b3400f80d6) (w 0x3e00787430016 0x1cf43e286010189 0x14c005800f0e9e 0xb400d8acd031a)))) (q (q (q (w 0x12a4013849d0ba6 0x3e0098007009e 0x1d4440e85b50ef1 0x3c24e8148805b) (w 0x45c5d8400f809e 0x91c51581c10ee6 0x12a400584a1093a 0x3c0038027009e)) (q (w 0x1c940058028801f 0x204009800f0036 0x2a2007c00f0e4a 0x3c04480130036) (w 0x1c013804f0952 0x4c250801c8027 0x9c00780890e4a 0x127402780070952))) (q (q (w 0x1dcc08b8036801f 0xf3c39285190102 0x12a44f380890ab6 0x9c12b84a1093a) (w 0x2762009c00f000e 0xcc42cb81bb15c2 0x79c38886b71562 0x4c007802704ae)) (q (w 0xa60d28742803b 0x2ccc57c81c100d6 0x174c24e831d1562 0x4c00d81611606) (w 0x3c0138257003a 0x12a457f8b7e8027 0x1dc200ec1710ba6 0x5e436f88a10972))))) (q (q (q (q (w 0x112c1a883531136 0xf042ba859708c2 0x14345ae80670b9e 0x12840f381e50a16) (w 0x2c0c1f0816102e2 0x129c04e80131072 0x914178831d003a 0x3c00380270036)) (q (w 0xe24220837a806f 0xd4406584610b02 0x1f941fd85230b92 0x62c0df8087050a) (w 0x86c10f81b1035e 0xf8418e801d006e 0x2c0c178824502c2 0x9c00385d30036))) (q (q (w 0xde009800f004a 0x48c06680cf0171 0x173c2bb860d0b2e 0x22c035821f0a16) (w 0x253402d80090806 0xd1c1988167028e 0xdc0f3849d0ba6 0x91404e80131072)) (q (w 0x9c0078007063a 0x1ac198808a806f 0xc7401b81ad0442 0x9c24e85d3048a) (w 0x3c04e80131072 0x1274040808a806f 0x27419880131072 0xc7401b800f0e4a)))) (q (q (q (w 0xc740074013801e 0xd4122801c806f 0x128424e8013006e 0x1e0078027000e) (w 0x3e2007c4c50ddd 0xae440e85f50c96 0xcac14c84410016 0x1c2cc82930b02)) (q (w 0xa4c0208ad88027 0x1754003c013000e 0x143c0fd85168027 0x9dc3e58008804f) (w 0x39439a403585b6 0xde217842d06b2 0xc1c02581f103a5 0x9241bf40418612))) (q (q (w 0x21401980648087 0x11e4a08ade8067 0x2422027c3910791 0x4a2029c3590946) (w 0x164446540618dae 0x19e2f8842a80cb 0x174c03580810725 0x22e03e83e68113)) (q (w 0x1c9204acbfd0e61 0x1940bb409d95f2 0x2d84035809c8153 0x1f442f885d310b2) (w 0x2e60c8803c813b 0x1b9a062c249170d 0xe44243855500ce 0x14ac28840678102))))))))) (q (q (q (q (q (q (q (q (w 0x32e2e9855f0ac2 0x33600280071565 0x178a079cb531721 0xb041638a0f170a) (w 0x72403c8626821b 0x37e06f826a80f3 0x44630c80651331 0x16fa060c9790181)) (q (w 0x128c3a24115931e 0x2aec39b41198e8e 0x48e0e587c88237 0x1372094c38513c9) (w 0x187c0ea41398d42 0x4460118110828b 0x14c428e89690bb1 0x2b440d5869e828f))) (q (q (w 0x1354585410f821e 0x28743d183508293 0x17a4363858e82a3 0x59e012875082bb) (w 0x10ba0b5c3ad0a99 0x1451a418b8cf2 0x2d40588102800b 0x2c613f88d50812)) (q (w 0x6540eb8243151d 0x63e0778004816b 0x29ea0d0c0d50f35 0x11c3b941af8cc6) (w 0x23b40518478808f 0x4c63e886870262 0x1ada0daca471411 0x6c456541bb936a)))) (q (q (q (w 0xa4440a41c982e2 0x79e0e0821883ab 0xc020fdc3390b75 0x940f6800901d6) (w 0x3ee0d780fa83db 0x238a0d7c5371749 0xf9424482038716 0x15ca10cc8d3092a)) (q (w 0x177430b826907da 0x146c35886ad0d5e 0x440fa81a90a86 0x84c3b2836f0092) (w 0x1a5430a862b160a 0xea436e88710ba2 0x1602024c4a31762 0xc1a10fc421082e))) (q (q (w 0x18ec2f98a61171a 0x11f43bb425584da 0x9a6525877684c3 0x295a135c1130015) (w 0x2c2a138c00b063a 0x1b4c13ec7c90f2a 0xa6607287328523 0x84a152c00b004a)) (q (w 0x278c3af42a98102 0x19142f88763110a 0x1d0c12f8271060e 0xa1c39980af0166) (w 0x9418e8331005e 0x2ce04082930016 0xac62548adb02ed 0xa1c05b85911236))))) (q (q (q (q (w 0x20e418e832f005e 0xbe149800b004a 0x1dda05bc5850eed 0x277400542878b32) (w 0xe2c44f87668567 0xf2402781250ebe 0x1ffc335830b0a0e 0x1cc10986230c52)) (q (w 0x6041e78ae10dde 0x13e00580250e66 0x4943af87890dad 0x1ffc450830b0e96) (w 0x9439986230c4a 0x159415484d30016 0x95c05986e5009e 0x279c3b881810952))) (q (q (w 0x1d0c19880250e66 0x2c1388773063a 0x9b404084b0809f 0x2c01287330302) (w 0xaa402787768553 0xc743a189e70ee2 0x15fa027c00b0ee6 0x12a402780b30b92)) (q (w 0xac28042a9895e 0x1d7c1528bc08057 0xd443d688e702f2 0xac1c8876707b6) (w 0x1dcc05982710102 0x14cc02785270a32 0xaa43b8855b079e 0xf2a015c00b04ae)))) (q (q (q (w 0xf3c04084b10aae 0x1dc429984e30ab6 0x19a443d84ff0946 0x1d0c13683070c86) (w 0x95c0128733063a 0xac3bb84ad0016 0x1dcc138804f0a32 0x15ac05b402b8566)) (q (w 0x18f2027c3e50942 0x20e205bc6450be2 0xee458c42a58056 0x9b43bb82a99052) (w 0x1d0c38b80b7060e 0x9415282f50e66 0xcc418e80b304e2 0x17c452140b78016))) (q (q (w 0x1ddc13683070c8a 0x1c140bb82f30552 0x9439987430e2e 0xcc418e80b304e2) (w 0x2dc005832b065e 0x52c11a8684816f 0x2c0128213041e 0x20e20a5c02b04e2)) (q (w 0x2de040802b016e 0xdb415f85870521 0x1a8c27f85410c66 0x1f24251827d0c46) (w 0x1844264420f8b42 0x4dc2a581a084fb 0xa4601287328343 0x164415842a58016)))))) (q (q (q (q (q (w 0x1b443642a99052 0x8a4161800d01a2 0x83453082ad0426 0x9c427384c902f2) (w 0x1b60d1826d016e 0x13fc11482c30cc9 0x128c10786330a06 0x9c437a806d0ee2)) (q (w 0x68c3b985a10056 0x83c036877081a3 0x814068878b0dde 0x52a036c77304e2) (w 0x118c48a40d18932 0x34448884e708ce 0x21ec2f6806d0e0a 0xc1c3218641100e))) (q (q (w 0x12b43a1817704da 0x2cc13882a90eee 0xc74195832f016e 0x1c12036c2a50016) (w 0x19142f88a431606 0xaa43bb826d060e 0x9c43a181770e2e 0xc74195832f0166)) (q (w 0x1b4152800b0662 0x62a015c02b1072 0xddc55b406d87ca 0x2de3f887768167) (w 0x1d0a068c9510015 0x1ccc3b3831d0342 0x24720a5c00b004a 0x300c20341a1807e)))) (q (q (q (w 0x2f6457989cf065e 0x1c1417a87ef08c6 0x2c0d087770296 0x52e015826b12fe) (w 0x3444c885c90b7d 0xac0a585250a46 0x2d842a587428297 0x354198831d00c2)) (q (w 0x1c1400580250e66 0x52c00d80070eee 0x1454462414b840a 0x8364c889d48343) (w 0x148c0d089bb0955 0x3440bb820d0696 0x9ac005832f0656 0x52c24e802b12fe))) (q (q (w 0x1f0409389068297 0x12d419886990e2e 0x1dc425084d30302 0xac5c0847d1632) (w 0x1d0c012875f0e66 0x344005814b063a 0x1a9c04641a18d3a 0x1ccc072831d0e86)) (q (w 0x2c012814b0ebe 0x39415686390be2 0x6843bb826d0ebe 0x1ccc0a5831d0e86) (w 0x6040d0c00b004a 0x2c01287330ee2 0x2c9c27280b2841b 0x5e44ee89ff09ce))))) (q (q (q (q (w 0x8344bf801b0342 0x2c0a5869d01a2 0xaca059c02b040a 0x20e4015800b033e) (w 0xc7446c414b8166 0x20e401582050016 0x247c23b41a18166 0x26d43b3812d0616)) (q (w 0x95c32d8743091e 0x1a5c34386990be6 0x277447284d3096a 0x20e4015851d0a62) (w 0x128401287330302 0x1c5c0a587710342 0x83600580b30662 0x290403987a50a25))) (q (q (w 0x1adc2cb8ae10dde 0x12d434c862b041a 0x1c444728c0b09a6 0x147429889dd04ae) (w 0x1dc40c088390056 0x2c01280b30e66 0x52c0d084ab0942 0x2be403581a48057)) (q (w 0x20e428981c10b7a 0x124c1d981770e86 0xcac198832f0d1a 0xac3928539063a) (w 0x2c1a185cd0b96 0x16f459d8bdc80e7 0xc7419880288167 0x20e2014c06b0016)))) (q (q (q (w 0x5dc0598029136a 0x14e42e5832b065e 0x2c1a1802b0e4a 0x5da014c1c100e6) (w 0x172c195832f0166 0x52e039800b0686 0xcbc0bb80971071 0x1c9429c800b0656)) (q (w 0xa40a580978056 0x6c42af88388053 0xcbc10d81770166 0x14e42e685cb0656) (w 0x2c1a1802b0e4a 0x342014c02900e6 0x2c0148347065e 0x5dc5cb883880e7))) (q (q (w 0x1c94014834700e6 0xc74195832f0056 0xd641bc40298016 0xf3c00580250e66) (w 0xf7a039c08f0dde 0x2ce6058ba313d6 0x2cc00980730ebd 0x67c1a38771011e)) (q (w 0x25c41c8ba3172e 0x14e40148177063a 0xcac0158725065e 0x1c45bd40138016) (w 0x118c57c899a8053 0x564382875f00d6 0xac3928a43120e 0x9439985f10016))))))) (q (q (q (q (q (q (w 0x1d0c1988717024e 0x164a039c00b063a 0xc2c3bb81c11702 0x49c03986451116) (w 0x254439987430e2e 0x940bb80130226 0xc741958331065e 0xac39285390016)) (q (w 0xcbc0158725164a 0x1c92009c00b0656 0xcac197802b164a 0xa3443640738016) (w 0x540e781c70146 0x12e427f85730ade 0x190434a887b05fe 0x222c32788270c86))) (q (q (w 0x9b40bc85190346 0x6343b887730946 0x14d40e4855f1612 0x4c005831d1072) (w 0xacc015872500e6 0x16ac093871e811f 0x2c1988695160a 0x169c146815c812f)) (q (w 0x15cc2b781c70826 0x25c32186bf060e 0x122c3b340978946 0x15cc1c5847107ca) (w 0x95435586c109fa 0x128c0478125012e 0x14640d1877304da 0x6343b881790b9a)))) (q (q (q (w 0x14d40e4855f1612 0x4c005831d1072 0xacc015872500e6 0x25e4e88776811f) (w 0x2c2457f85c9011e 0x14d415981c90abe 0x1c9419780731072 0xcac18e80130056)) (q (w 0x1c12039c00b004a 0x241c521875f1032 0x17c417f856f0b0e 0x34444586450c82) (w 0x128c13683310e2e 0x1c9425684d70ee2 0xaa43bb87730056 0x44c017832f02ee))) (q (q (w 0x2c009832b00e6 0x2c1988717024e 0x2c18e8743054a 0x241c009c60d0017) (w 0xbe00586148057 0x22a039c2ad0c76 0x2e6a045c3d507a2 0x3343bb408f8016)) (q (w 0x33624788868167 0x34617b8af90b85 0x1e620a5c00b0c15 0x2afc0bb415d8ba6) (w 0x67e2e9823f1112 0x686123824102ed 0x5aa0d2c5d31009 0xb04020416b8016))))) (q (q (q (q (w 0x10a020c1a704da 0x20ac3bb404385ca 0x6c61ff8776834f 0x1dda0e3c2790eed) (w 0x15fc3bb41c98b2a 0x8362be8776839f 0x12b2107c4a70eed 0x15dc3bb42298ace)) (q (w 0x95e2ba8776847f 0x1dda135c00b0681 0x165c3bb42718b22 0xa3600585ae84f3) (w 0x1dda152c3fd0eed 0x9fc3bb42a9880a 0xa0e141877684ff 0xcf2140c2810eed))) (q (q (w 0x2c2a642b18016 0xae600588588567 0x1dda15ec5670955 0x2c3e942c391aa) (w 0xb7e48e877685b3 0x23ea171c9270eed 0x25d43bb42f38016 0xbf6005865885eb)) (q (w 0x16c2180c00b0be9 0x3243bb430b8016 0xc3600586de8193 0x1f42187c00b0db9) (w 0x2c2e843198016 0xcee4988776866f 0x1dda19ec00b11d9 0x1f343bb43419386)))) (q (q (q (w 0xd164e587768687 0x284a1a6c9a70eed 0x2c43c435f8016 0xda6526877686cb) (w 0x125a13dc27b0eed 0x2c3d7436d8ace 0xdce414877686e3 0x1dda1bacb310eed)) (q (w 0x271c3bb43779632 0xdee4dd877686f3 0x2d5a1bec00b11f9 0x22143bb437f8016) (w 0xe3e0058b508703 0x1dda0bfc00b02fd 0x2eb43bb43938c32 0xe6e48987768733))) (q (q (w 0x29f21d0c00b101d 0x2c4fd43ad8016 0xece00588ee875f 0x2e520b7c16f0eed) (w 0x23743bb43b98016 0xf062b3865c877b 0x19fa1e4cb1b0eed 0x159c2eb43cb8ace)) (q (w 0xf464dc8776879f 0xe121eac00b11e5 0x159c3f543858ace 0xf862b3840c87bf) (w 0x1dda1f1c8630eed 0xfc3bb43e7962a 0xfb60058626807f 0x1dda1fcc4850eed)))))) (q (q (q (q (q (w 0x2c36443fb8b1a 0xffe005894687fb 0x1dda201c00b0d15 0x20c43bb44059236) (w 0xbb61768776880f 0x1c52204c00b0d75 0x2c31a440d8016 0x104e005894e881f)) (q (w 0x18c2170c00b05c1 0x2c5d844178016 0x1086005854e883f 0x1b8a212c00b0b6d) (w 0x4243bb442b8016 0x96600582588213 0x1dda1a7c567069d 0x159c4c141038206))) (q (q (w 0x10c60058474885b 0x1dda1edc3db0eed 0x8c3bb41018202 0x2a605487768047) (w 0x2720ffc1ff0eed 0x2c349409d8016 0xe60058038886b 0x1f120c3c00b030d)) (q (w 0x1943bb44398016 0x1e003877680cb 0x76202bc00b00ad 0x3b43bb41d98016) (w 0x1e6005807881db 0x2f4221dc00b1725 0x2c5f1443f8016 0x5460a887768883)))) (q (q (q (w 0x12023c00b008d 0x159c0c740058ace 0x4460888776831f 0xa22221c8c30eed) (w 0x4543bb42898ace 0x2c60588776822b 0x4c2094c5670251 0x2c07d41318016)) (q (w 0x6be0d7877681f7 0x1dda005c00b0091 0x17ac3bb4049843e 0x9d613a8776843f) (w 0x2dd2222c7970fcd 0x28e2225c3370946 0x99e01785f304ce 0x1caa22dc4d51609))) (q (q (w 0x11ae3a387451616 0x11b6017865301f1 0x11c6396826d069d 0x1d4c3aa8b0b0e59) (w 0x10d6136843488eb 0x29ca23bc07f03f5 0xf94106447d84be 0x8c0fe89b4841b)) (q (w 0x124634a8336890b 0x194c3a8881b0561 0x12661978497805e 0x13a4253c9f50ac9) (w 0x124c0fe89610957 0x14a424c802304e2 0x14a425587be895b 0xee2255c5cb03fa))))) (q (q (q (q (w 0xa7c2b744af824a 0x1d1c08c8b0503f6 0xbfc45087450e7a 0x4944f8429f861a) (w 0xa7c13683b90ae2 0xbfc2c386810762 0x2584269832f061a 0x7e415e863709d2)) (q (w 0x12b41928529179a 0x28da14fc4ab153a 0xee42b8812507ca 0x14d4392846b04da) (w 0x134c274829f0ba6 0xbfc4508587053a 0x7e415e8637061a 0x12ac1928a9d179a))) (q (q (w 0x5fc118429f895a 0xa741368471067e 0x1cf421f86ea8463 0x2b8429a87250462) (w 0x194c14f85650abe 0x166c15e8637005e 0x2f340fe81f90b0e 0x14a42558325153a)) (q (w 0x7ea118c4ad065e 0x1dea14fc73d042a 0x5fc0a9875517c2 0x17cc14f826d060e) (w 0x2364392802f0c76 0xcbc14e82bd1542 0xec62568231064a 0x54c165892304d5)))) (q (q (q (w 0xc1c31d86530e4a 0x9520a9c26d0be6 0x956256802f03fa 0x54c12a81271005) (w 0xc9414e802f0772 0x54e2568231066a 0x54c38981270771 0xa7c2568335065e)) (q (w 0x8c4192832f053a 0x47c03f831082a7 0x50c056875f13c6 0x28dc223806b0032) (w 0x5d417d80cb043a 0xc941978171053a 0x12f40948681066a 0x157c0fc8511097e))) (q (q (w 0xd4420c84230b0e 0x14a40dd8971070a 0x7f40a983b10a66 0xc4200cc4ad0462) (w 0x3942ea8b610036 0xec429981bb0b0e 0x1c9411881fd02a6 0x1fe3af832f0032)) (q (w 0x28da056c49d088d 0x21fc10a801b095e 0x64056807f053a 0x12f40dd83510832) (w 0x157c0a985110252 0x7e41d8853312e2 0x8c41c2832503fa 0x6629484ad065e)))))))) (q (q (q (q (q (q (w 0x2252037c06f0741 0x17a436186a10996 0x1fe16082c70c26 0x7bc29f80ad83f6) (w 0x32e18682ff1142 0x5c429a81d70041 0x32c19281188043 0x275c15e84f50b42)) (q (w 0xc9414f40cb865e 0x32c19287448233 0x32e197829d0232 0x1fa08ccb9d0771) (w 0x4b40e086370ed6 0xac444583070596 0x9b415e81ef0a7e 0x228401785f30ca6))) (q (q (w 0x32c08c830d05fe 0xee208fc019066a 0xcbc08f874f025a 0x1c6a08fc0cb0032) (w 0x18dc165807f0946 0x47c38981f903f6 0xc3445082ff0232 0x7bc29f82bd0196)) (q (w 0x1fe00c832f066a 0x125a065c81d01f1 0x1fe197807f179a 0xb2c146879f0561) (w 0xcd400c86d68233 0x265c43b81fa823f 0x1c942e985310882 0x4a61978aa10d4a)))) (q (q (q (w 0x134c3bc81190ea1 0x14a409485330abe 0x1c9208cc11f065e 0x2e8c29a87730882) (w 0xe7c14241298d02 0x126c254804910c2 0x154c39183b7022a 0x8c13884a70252)) (q (w 0xa7408f811915a2 0xcd400c852902ea 0x1260fe830300fe 0x1d0a08ac2250919) (w 0x1260248119864a 0x1c8c07c82bf0725 0x1b5c1fd81290c96 0x4640fe87670e2e))) (q (q (w 0x126429485cf091e 0xcd400c80490b0e 0xe02024c07f065e 0xda413483e7015e) (w 0x2be2c3847c80ff 0x5da08ccaf902ed 0x19f42de8a9d09ce 0x18c0ed8228823f)) (q (w 0x5dc2e982210436 0x7941144063832e 0x100a094c009152a 0xb2c158412d819e) (w 0x54e15f82588287 0x1ba0fcc0f70009 0x10f418c406f846a 0x87612b893e8437))))) (q (q (q (q (w 0x5fa060c5310181 0x9144ed423184da 0x25ea11ac32f068e 0x9161968347048a) (w 0x95611a832f12a1 0x1ac18d809b001d 0x9b43a186730572 0xbc0c387c104be)) (q (w 0x6e40d9817104aa 0x2774178870501aa 0x73a04dc0250e66 0x1b3412f87711732) (w 0xc340c3853b0176 0xbc404d831d159a 0x943ba82bf13ba 0x26e11a82550ef2))) (q (q (w 0xd1c18e8acd1081 0x26c12688b70a6a 0x1c5c09381d88137 0x61e012816302ca) (w 0x1bbc1d984fb16c5 0x1d0c18c85f1030e 0x26c18e80250e66 0x29433783f68137)) (q (w 0xd64207821b0822 0xae419e804500fa 0x10bc1f280b6814b 0xc6416c867904be) (w 0x2ce401e41b981b2 0x5620bac17505ba 0x18744c841cf8026 0x56a0ecc2710222)))) (q (q (q (w 0x194c3e0826b0c7e 0x22cc09f8008846b 0x1d42126c195089e 0x1ac4444255863a) (w 0x1f04380863d1462 0x52c390802f067a 0x94395870f024e 0x4d40ac42579342)) (q (w 0xfc0ec413580ee 0x966570856083b3 0xa1638280d50679 0x127a146c3d902ed) (w 0x904560429f800e 0x222450b8176858f 0xbc629c81e30e3a 0x2af202cc17100b1))) (q (q (w 0x174c41042fb8ba6 0x64426084ce860f 0x64627385d305ce 0x7d4119822d0d61) (w 0x2a8c12981fa83eb 0xce4129c3010c96 0x51e0a38ace8623 0xa3207dc23d01f5)) (q (w 0xeac32b417582ea 0xe3c2398479008a 0xfbc22a8453071a 0x174c0fe8058847b) (w 0x44423d840480b3 0x6c14f80590952 0x87c05441fd88a2 0x23a0fec45103fa)))))) (q (q (q (q (q (w 0x1d0c38b86ef024e 0x54e0a981fa843f 0x22431e428d824e 0xebc2f882250382) (w 0xcb60938319091a 0x174c1dd888106d9 0x41e0a38106865f 0x241c035812505e1)) (q (w 0x39415c414793c6 0xd1e25187808673 0x2be18580af05b1 0x10521b4c49d0885) (w 0x5cc00e438d8a72 0x1e003816e803b 0x212a0b7c0e5081d 0x7421cfc5b312fa))) (q (q (w 0xe4459484fd03e6 0x7ce2488b0483a3 0xb6418c85690315 0xe616680d90072) (w 0xf341ac885702b1 0xc2415f82b48317 0x12843eb42b58562 0x88a184c3d10502)) (q (w 0x113c0f284a110ea 0x14e403583090012 0x261c2c3820c8613 0xe54362420d8f4e) (w 0x2f4132828e872b 0xd2430782d10b16 0x2f60c2861b0bc2 0x9961be82a10679)))) (q (q (q (w 0xe3a147c00b0895 0x7945f442a186b2 0xdf646b87388693 0x2a420eac1d514a1) (w 0xaea1d5c33d024a 0xb9c05c43af955e 0xd7c13940b98216 0x1d3c09b873c8217)) (q (w 0x123410582ac84e7 0xec6017863b04da 0x174c3f78bd90231 0x70404443b78036) (w 0xc642f881590812 0x123459086ee87b3 0x10e4112801b00e2 0xf6609b83d9050a))) (q (q (w 0x943a8813702a5 0xa7c3b383d90e66 0x7ea1ecc743093a 0x34c5088a15059e) (w 0x81400d87050572 0x12743b380250ea2 0x1c941c3832281a7 0x73c24e884f01a6)) (q (w 0x75c59a40d387b2 0x2dac3b842cf82ee 0x8a43b981c10816 0x624486805114ea) (w 0x14618f82cf02e2 0x14400d80ab0e09 0xcdc15c887b019e 0x49442780d30ef2))))) (q (q (w 0x12743b3829f039e 0x146012875107b2 0x94069c48d0ea1 0x107a028c051039f) (w 0x1dcc0cb83910ede 0x1c940e081e30442 0x14403580810112 0x12743b3829f0ba6)) (q (w 0x334023405187b2 0x7043b984210a32 0xc7c42740cd8ece 0x1dbc0c68177019a) (w 0x75c3b98391083e 0x22411085c50382 0x2263b385d300d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(2,6863013050369096867955),(3,71032915302524851386892402),(5,284759156212289103443089768486),(7,19194314774),(9,287),(12,132505849405495),(13,14966702233),(14,70730536273670254154342569),(16,72846266976328511858794669),(17,136903963025522),(18,1581239),(19,8781708649256550039720),(20,1504264404861640721),(21,5838921754),(22,16644571318),(23,432),(24,46528334626506628647457288874960748550),(25,435807790716356108556700885127),(26,824258249356419210),(27,12618608874393092939858),(28,4464630028179209642009),(29,1058470169327034536),(30,1121499123901980838),(31,121510666362994),(32,6368961373794592712843636861444142),(33,8892335046861966876825),(35,128649035210778),(36,16174653495),(39,97863179329587),(40,122609976402096),(41,108203325485551235583762519),(42,1071953480082833547),(43,119859251167384),(44,8671005665165546217645),(45,1004398935513636999),(48,119859250954267),(49,4685788804385340815992760294506611),(50,136903694557298),(51,7084031659498214383642),(52,100616656707630),(54,1932160244524965910),(55,508963386433069073),(57,30239925518358),(58,222654258888719),(60,463903200903553035),(63,8338914727845095194738),(68,67405658066201612940894223),(69,34155512103393492073570314),(70,1581084),(71,213009),(74,981886985562406939),(75,9003029023752843591794),(76,1058442131310518411),(77,15705055407),(78,128108071297046),(82,513466988409577494),(83,183631797108750),(84,1121515066552057970),(85,8120705049),(86,61484056204830836598152633371479957548),(87,63473070155292609173970966),(88,8338910223695779127410),(89,1035946121862733938),(90,8892172917275381571719),(91,136903291977842),(92,136904701305001),(93,16040878255),(94,38091735721478972322813673483535752210114934816774),(95,8781474434036232544391),(96,1085496717980836020),(98,1085496718316134569),(99,65288783476248604570755222),(100,968391028410359922),(101,175938505015478),(104,75264413894063489994137742),(105,1572912),(111,11437373171306787553299),(116,25993897478173524536410118),(118,8670811988390866919538),(120,1080899648455303210),(121,6899906538517992513686),(124,21476409400),(125,4169432573506874384398),(126,75264524574524632911257745),(127,74961592138866218083991577),(128,9187496482082192269426),(129,842273745968218226),(130,17833685210871661313736710),(131,1085498367852429530),(132,9187564043223428407410),(133,792374110366181863118170431506),(134,960732746783178471124440047654),(135,75264524664630714949877934),(136,136903963377778),(137,16712081601),(138,1450049),(139,14630608971),(140,8781699616766715854990),(141,8634112154473641828406),(143,75264635322567810402910360),(144,1376413),(145,91277847448039477437923375),(148,4827785478651235886601713935761523),(149,981884784526180375),(150,130872971774374953070288910),(151,213858971246598),(152,6107512851),(154,19193880587),(156,15053083657681976754216),(161,175929981149239),(162,14905446625006609326090),(163,10552596058890377551927),(164,886401642377635721902182293551),(165,385050),(168,1058472920589369458),(169,100609676501018),(171,157233854144537),(174,8228090126223186968715),(176,106114617417881),(179,1499200),(180,833266548458487961),(181,62129386946608),(182,175926222921769),(183,56630755123255),(186,1121499123834781831),(189,75264524642103368145567896),(190,31131758528153741401669642),(191,58827831918639),(195,106113677795387),(197,827030392925076498823437172750),(199,6863013050369298194547),(200,9187519002831188582569),(201,1558304301049856059),(204,70730388533078430749868174),(205,1040432681274515591),(206,113648177709826069652488308),(207,75263860388161236459847822),(208,98967926202513),(210,8523400165387843002538),(211,1062978720179241074),(215,8671010163816297185394),(216,120410953375858),(218,71031291772857638706036870),(220,75259838525024071626186777),(221,9003096606338113560752),(222,8892375601248845799566),(223,9866182799),(227,100617462112370),(228,136905640812658),(231,1499184),(232,7342497225312351914061631659786246),(233,32038452888361113923944458),(234,1040432131384664214),(236,1121528812997894258),(238,1058470172212813997),(243,792729752825872427),(244,1080990361923018823),(245,1121528813870317737),(246,5030616993865876554747850454548614),(249,517972787999858726),(250,4021732517377980375087),(251,98967926169768),(252,7932937721842857205875),(253,532536),(254,75264118777687355249541209),(255,1121517265575280754),(256,33853944681715447718035462),(257,7505387883296789250697935456788507),(261,130845172359183),(262,7627032830268672713277070407041111),(263,129208120270962),(266,9150449853955188408377),(267,12765664862997775466522),(268,503678055113035390572941681966875486412827),(269,47834259308566),(270,72544183275542322406326386),(271,12483526800),(276,15705333875),(280,517972784979566639),(282,130875001411683892525989910),(284,1441218405574451217),(286,57495885442121480643095490468843241478),(287,134705409581170),(290,869295894897623197),(294,71032730817071915745009831),(296,8486367065094702358570),(297,9150666030035837132847),(298,1531968),(299,71939166810271715758932022),(300,8892402629995918655633),(301,589330187723301519778324537516),(302,1004398935782244491),(304,1121525514999611506),(306,32439418675226),(307,517972784979550255),(308,1017933926738837618),(309,175926222979120),(312,16712114290),(313,981890284365807643),(314,824258247879999602),(315,100617461899411),(316,16443416690),(317,1121520564580032626),(318,71939646596776408078753966),(319,102816619585650),(320,100617327632498),(321,102816350888050),(322,10200997914),(323,16443154546),(324,950359589014364275),(325,7583834159),(326,100609676501021),(327,34760565381062160053256230),(328,1581110),(330,1121528812863299737),(332,12214525975),(333,1121528812058017945),(335,14967062642),(336,56630687907854),(338,120410819158130),(340,120410684416114),(344,21475369016),(345,1657386792259289136),(346,792376532571739135309227974682),(348,180238),(350,15436898419),(353,1017928977057505394),(355,6457139642003507781767),(362,1040428282691068039),(364,30790016974870),(367,136905037152370),(368,6107144206),(369,1121511768218574962),(373,828762948696744074),(374,1121515067424546930),(376,1058448728514576526),(377,48384350666807),(378,124259244089458),(380,8892389088408227872910),(381,8670974120177146650793),(382,409875400350056518),(383,3449203),(384,413),(387,8670974120176542671014),(388,487323399945460903733452494106917327126543),(389,66528238829624),(390,420),(391,416),(392,1117024661197561903),(395,1080966727188471920),(396,428),(401,12550733981),(404,157244792987695),(406,122599909056541),(407,581900131001166700160738517107),(411,424),(412,5838921742),(413,129757070663794),(414,213014),(415,21475369008),(416,1121516718302879858),(417,8892389110400876626034),(418,9187564036628237844594),(419,8855491060922825105507),(420,8781713157805120544907),(422,1121515066753458290),(423,70730646814484620961644594),(431,175926222954521),(432,999917328266371207),(433,8781690634857973473415),(434,292760367212609550),(435,8892371099301103132841),(436,986407080079573106),(438,6899902034917157068915),(440,517972787932479526),(441,136904365719666),(442,1099002568590942322),(443,136904768422002),(444,1121511768487010418),(445,1121526064285810802),(446,8855274924974552252467),(447,175926222970905),(448,986406526230118514),(450,1117025213437550707),(454,1058442131310518414),(455,4966629390),(457,136903694680178),(458,1630361895557357579),(460,1058472918307479666),(461,1121520564311597170),(463,7261652348470038093121286408962086),(464,463901001410535438),(467,1630361895557636173),(469,102816283992086),(470,385046),(471,100617462005910),(472,71935329310973804155158543),(473,180241),(474,1071985919098724522),(475,616561545148524707405278421134),(476,63225878470682),(477,8670987648018593210506),(478,1099007517198532722),(479,11437499272096353927190),(480,837770698042949747),(483,614090803558139192279955792038),(484,9187559539074112217202),(485,6863017558368448749683),(487,70730646814484068185931814),(488,1017933924591100018),(489,1117012566838542363),(490,6107389974),(492,14967038138),(493,120410818887794),(494,1425423),(495,7785363769252576936051),(496,569519521498012310903213572211),(497,842273747377414258),(502,463901001343385614),(504,1085498363892015185),(506,16175054894),(508,990912328974811250),(510,29058670640),(511,4362534960),(512,1035948325248360595),(514,136904365981810),(515,136904768684146),(516,517946396431958042),(518,292764215570276366),(519,56630755123222),(521,29058670648),(523,36574286156372784414244886),(525,75264635318068610969821394),(526,8523400165938068603033),(527,58830449360938),(530,481941791085092944),(533,48384350666774),(534,6899902032168378056819),(536,63779392602162),(538,4243233054552609906714),(540,6107389966),(541,11878801464),(544,58827831894042),(546,13577920657409238900753),(549,517973337956999210),(551,1058470171944280203),(555,136349643120727),(556,1121523314097250473),(557,108203325485551235583762470),(558,977399328853729337),(559,75264635367608206870896850),(560,119311441690777),(562,136903761952921),(564,1117025214511390934),(566,1572920),(570,7261682063566002567025611843829807),(571,1116998272919208001),(575,12550832296),(578,9187564047074134958194),(579,3408064),(582,532528),(587,16644571191),(610,19193315345),(614,1121523315976364201),(643,1504258906229702670),(656,9150670557278186627245),(674,508942495779045393),(682,3506368),(684,2351296),(724,1058466322714157231),(729,544997684231733304),(736,1121523865061097589),(749,1445774783236685846),(750,213856219643910),(751,71939720181062681064751242),(752,216055242899462),(753,213308745809960),(754,222652312666118),(755,224851335921670),(758,3449143),(760,3514655),(761,3547451),(765,1121525515335155826),(767,3514649),(769,986391134678147211),(784,224307956056145),(789,3547439),(791,136903694672053),(795,132506923581610),(797,3547447),(798,157234122432526),(803,13208332681418425950255),(809,3547457),(821,3514703),(828,3514711),(830,9187577548526832779416),(834,8855473083357954695207),(835,3514715),(840,1080983769819512859),(842,3481959),(847,75264524642109965081100456),(849,3416427),(851,157234122432534),(860,1071985919098839245),(862,160950038792278780000107315206),(877,3383631),(896,117659959230487),(904,132506923434153),(915,66524816007216),(916,1121528812796190873),(927,1058470170803527855),(942,981902378725490711),(944,3948013091778749390862),(951,128658296430691),(962,1080995317913796655),(966,3383583),(971,136354877808745),(976,12482994203),(980,1035947773545725979),(990,9150620988537844391975),(991,14832853192),(992,3547423),(995,1058448728514674830),(996,11142297321521979711530),(997,828762948495417479),(999,1441214007528063023),(1008,11437526296992653131814),(1023,3416379),(1025,9150404801458388541468),(1027,3481903),(1033,8781442908839042203787),(1034,1040432131183337622),(1038,136352328237113),(1039,213310893555784),(1046,1004420377198420115),(1053,1121530463137374361),(1056,12953485480),(1060,1040432130981970062),(1061,13208413754460270542886),(1063,14631010331),(1064,216198623187353614),(1065,111829881506892948957519927),(1066,74962293218737005958398120),(1067,1035930179346415643),(1069,842274297670213779),(1074,8634076146023963771018),(1075,8486484158686758821927),(1079,32340684347767820887670790),(1080,3416435),(1081,11142315338119445266446),(1085,3481963),(1086,136901614207129),(1088,1071985919098314891),(1089,1071985919098216587),(1092,130853629173902),(1094,1396163716999208998),(1104,3449191),(1109,8634112159971199967296),(1111,9187577558973267247304),(1115,106115020226720),(1119,1121530462131003561),(1123,16175128798),(1126,999917328870744214),(1129,999919527893639322),(1132,1085496717980680366),(1144,1040432681274704047),(1146,1040432130579177622),(1147,100616656593031),(1152,8486502191785355919560),(1155,157236001693722),(1156,13208413754460270772294),(1159,116010826260627),(1173,16175161566),(1179,19193348113),(1180,69521425950599285541626006),(1183,1099010266179010764),(1189,12953387165),(1190,1058442681200550027),(1194,1666466560019808338),(1195,198463056855046),(1200,1121526064285843656),(1212,1085496717980950733),(1215,15772475614),(1219,1540287703315832914),(1220,1666466566462398514),(1224,136903762043084),(1229,1121523865061171353),(1234,842273746773524627),(1240,65288783422205408773849233),(1248,1067475172176052429),(1255,1121528264047395029),(1257,136905641001160),(1265,157236001693710),(1270,1121523315305160857),(1271,1121530463137489065),(1283,8781474434036165386382),(1286,224854087524358),(1287,1747432393037717551),(1290,1819489987075645487),(1291,102816485294234),(1297,981904030141407378),(1307,999919527893991578),(1309,34759827421229969580310534),(1312,114912589840528),(1316,8486502191235264069766),(1319,16175055023),(1320,1040432681274695830),(1324,14832853020),(1328,11437499272096421175334),(1331,71032730830600308289519770),(1337,134154512908402),(1338,8228076619823022727334),(1343,126456051392551),(1344,1080966175620202523),(1346,12483526683),(1348,1085496717980590253),(1350,824256600088977543),(1357,995415378779332754),(1359,71937949244090909535092874),(1361,175929444278319),(1363,15772401839),(1366,15503966383),(1368,132506923630768),(1370,968374537145409671),(1378,8670811983992216232071),(1380,1067475718978773158),(1381,71939720181063231424790694),(1387,136905573990581),(1388,16711876789),(1394,13355929156955920621615),(1397,1085496717980975290),(1400,136353804386393),(1401,8597218688323234226386),(1406,1044952773643403353),(1408,119311374590104),(1409,106114214731921),(1416,8486502191231237406803),(1430,842273747646120104),(1444,71939609680763665520074886),(1446,11437499272096421175318),(1447,1004423126850265222),(1449,824254950418882710),(1456,19193520150),(1458,122610243788823),(1459,12080971933),(1462,6863017558368784269427),(1463,1062978719843737770),(1464,12550766760),(1467,213858702778378),(1479,950361788171845811),(1483,1085469777194246313),(1487,891425031574052344718489354278),(1488,767614100285683728870908674075),(1492,71939831077705953421156391),(1495,136904835915969),(1507,13208332681419566800943),(1509,9187451442788792991913),(1514,8781492448434943303822),(1515,1071953480082612263),(1519,1532072),(1541,132506923376816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a066c18d0645 0x8a43b984d10722 0x29e2e980cd060e 0xcbc3b9876f03a1) (w 0x36c38b80a7057a 0x22415c82e101c2 0x21ec33583030e4a 0xc642f88135066e)) (q (w 0x1c12044c7670e66 0x22410281570036 0x14439983190be2 0x1461ec849d053e) (w 0x1cca044c0d50759 0x6c3828089039e 0x29e02882250e4a 0x943a8811500a1))) (q (q (w 0xafc22e83b6819b 0x1d4439383ff0ef2 0x1ac377824b0482 0x1441128159126e) (w 0x1ccc18c85f1014e 0xc6c0694115819a 0x8941ec8115109e 0xffa069c49d00a2)) (q (w 0x3c12587510592 0x17c4069870501aa 0x29c06687330632 0x1ca028c051044a) (w 0x6cc0fb407394fe 0xd42053c2210446 0x442066c051119a 0x148c16f40d388c6)))) (q (q (q (w 0x6ac0db84ce822b 0x12c026841e82af 0x2bf40d680a6809b 0xae404e872500d6) (w 0x27602885d3075a 0x6ae2d482fb1795 0x2b5a0d9c1d70e49 0x14424f41b78392)) (q (w 0x1c5c3178b66839f 0x2bc42288743065a 0x75e02880250ea2 0x2bc40eb862f08fd) (w 0x104a0fbc45100a2 0x88639982550592 0x1d4415f81630489 0xec416c800f0e2e))) (q (q (w 0x9b42f881270e4a 0xc6414280890572 0x1d7c06c85d30e86 0x884017400f80a2) (w 0x7dc399800f01b3 0x35c04e400f8e0a 0x1443af800f02e6 0x13943df400f8e0a)) (q (w 0x67a0fbc111080e 0xdfc3a882ed02c6 0x1c9432587170dde 0xc04093806b00e2) (w 0x35c14282b9075a 0x58e3a180510ebe 0x1ccc1a6809d03ad 0x3c578845102c6))))) (q (q (q (q (w 0x1443af870501ae 0x1ac444872482c7 0x67e2e982b9075a 0x6dc04e8bdf02c5) (w 0x1c14578845101ae 0x3e028875f001e 0x2f1c156825f009d 0x2ac0b3404f8302)) (q (w 0xe4399409d8ef2 0x3c04e875f0ef2 0x77c0d3403980a2 0xe6400381770a4a) (w 0xd8c1a840078006 0xf4435c82790012 0x174c1078007077a 0xc6403680ae800f))) (q (q (w 0xbc4392406d859a 0x1ccc03687788157 0x1d7c01c800f0e02 0xe63828051013a) (w 0x1d7a036c20b1119 0x30c018409d80a2 0xd7c2fc85f705a6 0xac42628355065a)) (q (w 0x1d443a180010bc2 0x11421783f307d2 0x17c433c864b0022 0x10ac19e82b90bfe) (w 0x27406b83190602 0x2e45b84011801e 0x3c0cf840f0ee2 0x27406b80110072)))) (q (q (q (w 0xc406c80108063 0xa941c183508023 0xb8c16e8b010b7a 0x1440bb834d0392) (w 0x103c3b840318072 0x1440188191015f 0x35c14f8039001e 0x1c92018c011013a)) (q (w 0x1c33e82af0332 0x9c401180b70102 0x19e4035842f07ca 0x14418c82b9015e) (w 0x35c14f8039001e 0x1e0188011013a 0xc4003827f0755 0x1e04e80d70022))) (q (q (w 0x1d4439982c908d9 0xf941bc81768023 0xc618c8679085e 0x133a003c0070021) (w 0x9b41568179175e 0x1d0c39983530c76 0x174c18e842b005e 0x943af8039001e)) (q (w 0x94028870100a2 0x125412b4011800e 0x2c0415f893f0372 0x17ec19581f7023e) (w 0x174c0898271063a 0x943af8039001e 0x73c0088051000e 0x1d7c00780ae8023)))))) (q (q (q (q (q (w 0x4401280510e02 0x22003c705000e 0x1ac15f815d10b6 0x1c2e9815b046a) (w 0x29440758128801f 0x1ac15f88490336 0x1442e9815b046a 0xffa008c197000e)) (q (w 0x174c40e875100da 0x17c44f1802f0c76 0xac201cc7330632 0x51c3c6864b103a) (w 0x18c15f843a80db 0x33c47a8a5103aa 0x6c02881670022 0xc642f8802f000e))) (q (q (w 0xf02008c09d0072 0x6c1748197007a 0x5da031c011000e 0x1ac057cad91112) (w 0x5da05bc5d30572 0x1d0c5ea80b995b2 0x131403583b10dde 0x1d4439980e513c6)) (q (w 0xc642f8801b0ba6 0x27b402880630ebe 0x30e003801108a2 0x1d9a057c5d3015d) (w 0x119405740d98f42 0xd5422c8a3b0746 0x1ac022835306b6 0xcf415c842b085e)))) (q (q (q (w 0x19e400880070036 0x30c028875f0632 0x144031875f0532 0x1060208b4c8023) (w 0x2db2022c2ef018d 0x5dc0c4800702d2 0x2fc04387c680c7 0x18c0f1824d01e6)) (q (w 0x113c00385d3006a 0xbc40df842c80c7 0x2be0f1873f0906 0x2417c80eb16a5) (w 0x63c0438007006a 0x2ba05fc44f000e 0x1c00d874300c6 0xe2031c051093e))) (q (q (w 0x14840318303017e 0x127c15e80070036 0x18e00880510ebe 0x18c3ba879701f5) (w 0x1dc4377835900e2 0x44028875f0ea2 0xd4021817680c7 0xefa057c44f000e)) (q (w 0x2bc01c40bf81ca 0x14424f8521013a 0x1c00d8011057a 0x120c56281b4813b) (w 0x77439f824d01e6 0x6c3a1844f000e 0x14424f82bd000e 0x1d0c0368732815f))))) (q (q (q (q (w 0x144057875f0ea2 0x18c00880070036 0x2b240ed8b6e80c7 0x212c5a9817902ee) (w 0x2401a835901d6 0x63c3ba87790ee2 0x6c15e849f089e 0x14418688a1000e)) (q (w 0x18c181875f0072 0x18e0288011013a 0x2a244bc829b000d 0x127c003801b00c6) (w 0x1b600882bd00a2 0xba401a83cb0075 0x123201ac2bd000e 0x1d0c39980e50082))) (q (q (w 0x18ec18787ff0ea2 0x8143af8035005e 0x6c227806309f2 0xaf4028849f000e) (w 0x6ac0bb40358022 0xed41908465139e 0x1b401a81e303ba 0x1442e9849f00c6)) (q (w 0x4415e80070036 0x1c17283ca806b 0x141c1f884b68083 0x6f2031c5d306b2) (w 0x18c25b806b09a6 0x1bba031c24306b2 0xebc12780cf0766 0x6c2e981771596)))) (q (q (q (w 0x2b242af406d800e 0x134c0bc806d0486 0x1dbc1ac84b306e2 0xc3445087730ee2) (w 0x1d7c01a80110ba6 0x1c00d804100a2 0x33c077800e8083 0x22007c0070036)) (q (w 0x3cc4d280b504ba 0x3e003801b001e 0x3c0bc835906e1 0x1dc418c802f0be2) (w 0x1043af87510ee6 0x3e01a80510022 0x1d9c5b283b10571 0x1dbc187887110a6))) (q (q (w 0x174c3a887430e66 0x3c3af80350022 0x114405c404180a2 0x86121802080db) (w 0x5bc228829500d9 0x1c00d80210072 0x3c3af87330082 0x3e008877100a2)) (q (w 0xadc2de829716d9 0x1de40bc84d305d2 0xd6402983710966 0x2284028875f000e) (w 0xba401e4021861a 0x14c1b8877902f2 0x1dd43b7802106b2 0x1c3af87730ee2))))))) (q (q (q (q (q (q (w 0x44007830d1142 0x342010c03500a2 0x3944f180b700d6 0xc642f880070ba6) (w 0x1b617984510083 0x6c02983590ef2 0x1d7c18688a1000e 0x1dc401a877300a2)) (q (w 0x1ccc00787750022 0x22dc420400f8042 0x87c1258b0302ca 0x8600780070023) (w 0x8201ac161000d 0x6c0078035063a 0x71c15b400f800e 0x3c003819705b6))) (q (q (w 0x10e02180068043 0x144124801d06cd 0x174c1278258803b 0x8541968802813b) (w 0xaa057c75103f6 0x6c0108733150a 0x8600380510ebe 0x6c007820f0075)) (q (w 0xa0440a402b800e 0x69416a800903da 0x5dc120805514ea 0xee00785d3032e) (w 0x2ba02ac33b0139 0x87c00d802b0076 0x1192015c021000e 0x1c0fb80230926)))) (q (q (q (w 0x840bb802b001e 0x6bc5654021839e 0x5c40c6824700b6 0x6c00780510ba6) (w 0x8610f8021000e 0x8e0108b670666 0x1443af83390e65 0x12542e7402b80d6)) (q (w 0x2d3c1a5852f0077 0x23c40d7823f02ae 0x23dc0218b49083a 0x73c00785d305ca) (w 0x6c0c6817100a2 0x3141e34043800e 0x6340078051041e 0x87204ec0070036))) (q (q (w 0x1745a7848b0696 0x177c1118003027a 0x10c00784950056 0x14400e83c70042) (w 0x2745658157039e 0x1c00d818d02e2 0xdda00ec0230ba6 0x8c00e82f709ce)) (q (w 0x215200ec007001e 0x862e9851d049e 0x2441c485db067d 0x89402f83510126) (w 0x7941f284810a46 0xe741a48083129a 0x33c1ed8a7306d6 0x71c14387cb0012))))) (q (q (q (q (w 0x174c16d827704ea 0x1c00d800f00a2 0x1b6c0c54023839e 0xafc158864b0f1a) (w 0x241c5828105d6 0x264289806b010a 0x5dc0ed8525071a 0x1d4401084f10046)) (q (w 0x6c00785d3043e 0x74028875f000e 0x2943b840218242 0x3c0108b53019e) (w 0x73c23780070036 0x8600e80510ebe 0x7c0a6814f0239 0x4641a180870916))) (q (q (w 0x302c55883491482 0x9245cb851d0e22 0x6c02885d308d2 0xccc19a8177000e) (w 0x73c007821f092a 0x1dd414c8544803f 0x7c3a8881d0dde 0x7e01080510ebe)) (q (w 0x6c007851d00a9 0x6a011c1cf000e 0x2ba015c00700b2 0x5dc19980438042) (w 0x15600e80210056 0x3c2e48509012d 0x9ac10583cc80b3 0xd6420b86530db6)))) (q (q (q (w 0x1e5c36886cb0532 0x1dc43bc8733103a 0xec2c3819d0ea2 0x4ec245838b00b2) (w 0x241548043092a 0x91c02d894d0eea 0x7c011805502e6 0x73c003801b0ba6)) (q (w 0x8400e80510ebe 0x148c1bd401f801e 0x1c1c9846708ca 0x1c1748021801e) (w 0x82011c1cf003e 0x73c003802b10fa 0x7e00e801f0046 0x96c42a8ba900c5))) (q (q (w 0x1443af85d3049e 0xe941eb80bc8043 0xa84283813300c6 0x1c449b82390eea) (w 0x1c00d8205088a 0x294071830f0ef2 0x73c237800f0ee2 0x194c18c866b0be2)) (q (w 0x228418086b5005e 0x212a011c1ef061a 0xcc3ba800917ae 0x1bbc0af80210482) (w 0x2d4c13a81770046 0x1c5c067866b1142 0xd640528319061a 0x1d0c3b88779051a)))))) (q (q (q (q (q (w 0x1c00d85d30ea2 0xa74028875f08de 0x7400f84a907a2 0x1d7a010c1cf001e) (w 0x8402880238072 0x281c40981768043 0xae2e980830342 0x5dc0bc80630ee9)) (q (w 0x22845a982bb0052 0xc3406786ef0cd6 0x24052802b0632 0xe6c1e887cb0ee2) (w 0x1c00d800f05d2 0x12a4028875f08de 0x8400e81cf003e 0xdc1f284048053))) (q (q (w 0x1d7c007800703fa 0xa418c86790952 0x8400e801f00a2 0x1ccc5b280a4803b) (w 0x20b4081401f8ee2 0x180c546800901d6 0x6c007805104fe 0x8c010c1cf000e)) (q (w 0x6a011c051003a 0x1443af80070082 0xd4c22c80308053 0xa4036819f08a2) (w 0x3c011873316ca 0x1d7c0e780070036 0x7c028801d0042 0x1d7c0e7846f001e)))) (q (q (q (w 0x3e028801d0042 0x3c00380110035 0x1c00d8035063a 0x179c3474007801e) (w 0x1c463400f894a 0x6e0038a4e8023 0x1c9200ec0071255 0x1c553401f954e)) (q (w 0x8e003897e8043 0xd440dd8419146d 0xa600383851816 0x7a015c0210e49) (w 0x1c2ea401f8296 0xce0a187328063 0x192c09382650561 0x1c55640358602))) (q (q (w 0xa2c01dc7250073 0x56a020c0110eea 0xe043af404381c2 0x156020875080a3) (w 0x283a02cc28b0f0d 0x16e0ac833f025e 0x1d9a02ec531020d 0x45c10b4047808e)) (q (w 0xaf4575405f8ece 0x16a031c00700aa 0x20413388730306 0x6c39287730ee2) (w 0xc642f883010c96 0x18c3a1802f0c56 0xf94101405b80aa 0x49c10c871680c7))))) (q (q (q (q (w 0xe7a036c007024a 0xf7c4878179057e 0x1c0fc8a4907c2 0x261c1ac823c8107) (w 0x74a042c0dd07de 0x1c9c2c481f102da 0x20c399819d0812 0x1f406780850ebe)) (q (w 0x10e41ea81350e4a 0x1de43b883290eea 0x192c02d876701b2 0x19ac2f883010d96) (w 0x228418c86870cf2 0x178a041c055061a 0x13e40414085825e 0x7e400440838e86))) (q (q (w 0x55415040878802 0x12241f2838b0436 0x49c38b849511a6 0x2460038359024a) (w 0x24419e80cf0569 0x1d7c1ac884b02f2 0x1dc415e844f010e 0x22843a183010c96)) (q (w 0x32c01785f3061a 0x20c3bc828b0e4a 0xc04325805b0eea 0xfac40f408380aa) (w 0xd5c1d381310bba 0x11c08b83950326 0x1dcc3b383190d0e 0x1dd4484845b002e)))) (q (q (q (w 0x1dcc3a187790ee2 0xc34450876f01b2 0x16c04184870d46 0x8940f3404780aa) (w 0xf1439282b30a06 0xc0435a828b0786 0x5640bc809380d6 0x1b4484845b0f2e)) (q (w 0x1d0c3bc87710eea 0x1a8c023876f0ee6 0x121c2f888a105fe 0x16c0418319061a) (w 0x1224139404780aa 0x1d4202dc007024a 0x18c02d4047808e 0x49c389849511a6))) (q (q (w 0xbfc39e812504e6 0x1c24386a3061a 0x18e00d872480b7 0x20e00388d30e2d) (w 0x1d7c02a80910ee1 0x49c04180470362 0x20e06c8743024a 0x14606780e500a1)) (q (w 0x25e003814b07e9 0x2ad415d81c7014d 0x26607b8539032a 0x23dc54f81c702ed) (w 0xe0018195151a 0x1dc11d82370d79 0x204015409d891a 0x3a2009c01302b2)))))))) (q (q (q (q (q (q (q (w 0x64c09883e501fe 0x109c3b987670722 0x1c06783190d0e 0x12a417a800d00ee) (w 0xcf418c85f102b2 0x4c02a8047053a 0x2422009c0830e86 0x1dc41ac8077001e)) (q (w 0xc3445084f90eea 0x56419e80dd01c6 0x832053c3190be2 0x1dc43b381930852) (w 0x29c25487730eea 0xcf436586790d0e 0x4c3af83010632 0x1de404b804700aa))) (q (q (w 0x1dd2009c0830e86 0x17c40ac800d013a 0x4c399833d0632 0x4e0418743012e) (w 0x564035809907b9 0x6c452483190be2 0x266003833d019e 0x1de449c82bf0615)) (q (w 0x26425483750b0e 0x33c0d8836908a2 0xc2204cc007067a 0x1c941ac85390006) (w 0x29c3bf80590e1a 0x1ac067830d1142 0x35c18c85f102b2 0x8ec0b54003867a)))) (q (q (q (w 0x114c30d81850c42 0x8342f385e11096 0x1dc43cb807706b2 0x1de414e87750102) (w 0xc0436580030952 0x3418688a10cf2 0x37418c85f102b2 0xcf404b80990ebe)) (q (w 0x4c041804700aa 0x3622885b28007 0x12a202cc0330e99 0x1fc1fc80cd072e) (w 0x1c3424a80c90362 0x39406a871f0ebe 0xcc067873b006a 0xcf4180864b00b2))) (q (q (w 0x11c00980030106 0x34a001c75100aa 0x1f40214013807e 0x14588875e8067) (w 0x10e07a80b2800b 0x11e08a89910221 0xb9c0c484370575 0xfc08881ff080a)) (q (w 0x1c06c801e80ab 0x17c0028192803f 0x52c34380cf0e4a 0x1d9c3a18319067a) (w 0x16003877301b2 0x7643af806707e9 0x1dcc06c87670006 0x8cc3b04059800e))))) (q (q (q (q (w 0x40402a405f8102 0xbf403b808a80ab 0x1d7c1ac82a1084a 0x1dd402f872500aa) (w 0x1dcc08b800500b2 0x1dc43b3801f0952 0x1602080030e86 0x3f4022804902ed)) (q (w 0x1bbc231877502be 0x1c438b875f013a 0xd406780e501c2 0x1ccc02b83d50872) (w 0xc00287430ece 0x12144f78176800b 0x7e084853304e2 0x9c1cb815103ed))) (q (q (w 0x14dc10784cd0736 0x9c41a0845e804f 0x106a020c0070362 0x1c0d882710682) (w 0x1560e58364808b 0x20411980230ee6 0x1c3ba8aad0e4a 0x1b202bc7430022)) (q (w 0x23640a587730ede 0xaf43a18a4f0e4a 0x166003830d05fe 0xc3417f806d02a5) (w 0x21c227876f0ee6 0x1dd41458725057a 0x1424386a300b2 0x54a02cc0570e86)))) (q (q (q (w 0x1643af87710122 0x15e3a1800500ae 0x1c94040823300a9 0x1dd401387730072) (w 0x52a00fc743003e 0x1d0c020875f0122 0x7c3b8801b0e4a 0x6e001800500ae)) (q (w 0xaea013c01f0089 0x35c38282e90792 0x9c3af80a5019e 0x15c00f87710036) (w 0x6e002846f0006 0x240445783e512a9 0x27042e7401f800e 0x15cc2c383e5127e))) (q (q (w 0x26c39240278ade 0x20431e808c8073 0x1c3a18aad0e4a 0x1c3a02ac3190be2) (w 0x118c4cd40578662 0x20431e805680b3 0x29fc5d0405f804a 0x72c02f826d086a)) (q (w 0xc342f683190be2 0x1543b9802f0c56 0x254220405f804a 0x8ac0824067804a) (w 0xab4540806b845e 0xcc438c81230302 0x278c353813300f6 0x1dcc14880e5120e)))))) (q (q (q (q (q (w 0x1c9402f807f0ebe 0xc342f683190be2 0x94254802f0c56 0x19c3b9405f80aa) (w 0x1aa033c05f0e4a 0x6041f68ba100f6 0x1ea409986910246 0x18ac18685ed0396)) (q (w 0x1540338441005e 0x17e02f87250ee6 0x15e012812700ad 0x182033c33110ad) (w 0x26c02f40618662 0x1f22010c02100bf 0xeb2035c30500d6 0x162036c12500a2))) (q (q (w 0xb1425a83d309a6 0x1a3c1538085094a 0x283418281c3045e 0x1d7409583ed0742) (w 0x22842f6815501c2 0x15443387a9061a 0x1aa02cc137004a 0x16415c82ad00f6)) (q (w 0x4cc3d4869110ce 0xc342f68025026e 0x16602a802f0c56 0x299c23089b11295) (w 0x1845d087170382 0x18ac02f8125024e 0x1bc3778187005e 0xafc15e87710eea)))) (q (q (q (w 0x35438280cf14c2 0x2fc3af826d00e6 0x17b4012872514fe 0xee40038055061a) (w 0x1b402c40618042 0x17c030814b09f2 0x9439980210e4a 0x1660038a4f0043)) (q (w 0x9b45d0818100cd 0xc342f681cb086a 0x17e02a802f0c56 0x55402883ed0ed1) (w 0x17c09b83ad024a 0x1c9422080550396 0x164392844100ae 0x1c010892b0ee6))) (q (q (w 0x98c43740218e86 0xae4156807b04de 0x512028c30d0bda 0xe8402581f10bca) (w 0x36c070815507da 0x2b9400586468097 0x39c027821a8017 0x2f1c03c80df001e)) (q (w 0x18ec27c818106b2 0x3e18688a1005e 0x1012013c007004d 0x1132027c373171e) (w 0x1c2444055800e 0x166003844880af 0x219202fc00715e5 0x1c1b04061800e))))) (q (q (q (q (w 0x19e0f48646800f 0x1c92035c5390e49 0x784392406d832a 0x1c605d872480df) (w 0x1c92039c36d0e49 0x2a3439240778776 0x1fe55a872480f7 0x1c92041c2050d3d)) (q (w 0x180c3924085862e 0x22e0768724810f 0x9f2046c205021d 0xf8c3924091840a) (w 0x25e1638724812b 0x26627289d30b7d 0x17a001c0210005 0x17e2e185bf1312))) (q (q (w 0xfe0238045007d 0xa2c023c0210ea1 0x17e231805e8137 0x1d7c06f80e70bb9) (w 0xafc164870b00be 0x2984156810d00f2 0x1df43a4868506fa 0x18ac14e80470136)) (q (w 0xc3417f802f0c76 0x1cf4007875280bf 0x19c3be400f8042 0xfc3af800f0516) (w 0xa7402f82610942 0xc015830d1142 0x10c426985c0801f 0x1641a983e5096e)))) (q (q (q (w 0x18ec15680cf00aa 0x118c18688a1005e 0x74007403f8ebe 0x2642e1400f8046) (w 0x16c1dc405988ca 0x3c01087551156 0x29643b7802680b7 0xc3417f805b006a)) (q (w 0x9e007874304da 0x1d0c010800500b5 0xd1c3be4005804e 0x1cf45518748804f) (w 0xd6180864b0042 0x1d52002c03b0009 0x14010873d0462 0x1dd4002828b001e))) (q (q (w 0xdcc149804e800b 0x16e002829d009f 0xc02d80710061 0x3c201ac03500bf) (w 0xafc3a887730396 0x8401884bb06ee 0x16c2548035000a 0x1602f800f0006)) (q (w 0x89c3e4403580c6 0x26440bd405b838a 0x149c0f581ad00b2 0x132404680830122) (w 0x76202cc4df0a66 0x60400540418082 0x1d543a988ab0396 0xc3418786a31142))))))) (q (q (q (q (q (q (w 0x1d0c01a81fb0017 0x1c2202fc021001e 0x60411880bf007e 0xfe136802f0c76) (w 0x9b401f817f0ef5 0x2c02f82bf0592 0xc3a1800f0042 0xa74254804f006a)) (q (w 0x3e2005c003001e 0x1641148377057e 0x192c01a800b09be 0x3c14e80210602) (w 0x1cb2001c003000a 0x2a6c08840058516 0xc399400b9446 0x8400d80468007))) (q (q (w 0x1e1401840038006 0x6e16881f4801f 0xa005c00b0809 0xc7400140218606) (w 0xd619380028063 0x18201fc0310059 0x285c18a80730512 0xc8400140478006)) (q (w 0x1660a08002809f 0xa02fc13f0005 0x9fc0014067862a 0x1ce0d9800280e3) (w 0xa037c06f0005 0xc9400140798506 0x23618980028107 0xa048c2c30005)))) (q (q (q (w 0x1dc001409984f6 0x26e596800280ef 0xa04ecbdf0005 0x21c0014085810a) (w 0xf601e8002810f 0xa052c1030005 0x2c4001408b8116 0x25604a8002814f)) (q (w 0xa057c1750005 0x840e840038156 0x2c6010810a8157 0x1dca010c0210095) (w 0x264445f404b8056 0x15c24987bf0b96 0xf940304057811a 0x3941ac81250866))) (q (q (w 0x5dc02b875f120e 0x1dbc20f838b009e 0xbc3e087330ee2 0xfc01583190cf2) (w 0x12c03780730382 0x28c08d85728097 0x7a02bc0db0142 0x241c3af8463000e)) (q (w 0x1ccc3b78009050a 0xc3417f802f0f82 0x11c02f8059024a 0x1e015803f0096) (w 0xc0436580390339 0x12a41ba80450b0e 0x114404180a8803f 0x101433c83e5006e))))) (q (q (q (q (w 0xc401683190132 0xac254801f0ebe 0xb5c0064007800e 0x13406780e900aa) (w 0x24c0ac82b9013e 0x5e400b875f06a6 0x1dbc22d80531212 0x1dc43b987970ea2)) (q (w 0x1f0434a887b0ef2 0x9414e802f066e 0x1ec22b400d810a 0x1dc4004875f130e) (w 0x9a41f283190cf2 0x1c41e88091010e 0xac00384a9001a 0xb9c034803c801b))) (q (q (w 0x1cc0278176802f 0x7e003800d002e 0x25a016c0830135 0x2437780af00da) (w 0x21c092805f011e 0x7c00b802d00ce 0x1e0318007001a 0x36035888100ed)) (q (w 0xf9423c8035109d 0x2ac3b78767080a 0x45c09a80330262 0xcdc3e0868710f6) (w 0x12a43b9802f0632 0x1d9c399803f0056 0x220c0014017800e 0x1c15e8077001a)))) (q (q (q (w 0x22c04e400380d6 0xe3a001c0170006 0x4d4055807d06ba 0x1dcc3b781170262) (w 0x1f0443d87710ece 0x1c001802f066e 0x10c04a8008801b 0x3403880a700fe)) (q (w 0x5c00380030952 0x1e12880038076 0x562004c3110ead 0x204006c2b90042) (w 0x13e43a9872d002f 0x94c00fc5550be2 0x1d52010c0310006 0x1d4c3ad872d0292))) (q (q (w 0x2419b869504a6 0x2601880030042 0x7e0018031003d 0x1bfc3af846300a9) (w 0x14406780d501ca 0xf3c26c8353051e 0x60400f875508ea 0x2401887530e5a)) (q (w 0xa2c00183370d2a 0x17c400b401f8006 0xc3be87390aaa 0x5e27c8031003e) (w 0x201c34a805b0159 0x1e04243833710e2 0x1df43ab8017004e 0xc4001801f0e72)))))) (q (q (q (q (q (w 0xa9a004c0090b42 0x2200bc2630582 0x16241a7401f803a 0x15c070886f04c6) (w 0x136c1b8828f00a2 0x1cb43aa84750302 0xcdc34a87530eb6 0x1ef2010c30d05fe)) (q (w 0xc180864b0286 0xae04083ec804f 0x15c070822d10dd 0x17c415c83a1001a) (w 0x17b400b82ff0632 0x824246400d861a 0x84a006c02b001a 0x2854070886f00ea))) (q (q (w 0x1c9c0d182ab04de 0x1dec0bb82cb0fc2 0x9c00b800d0efe 0x17b419b88070092) (w 0xac2013c003061a 0x107c1d4848d0036 0x6e180864b0896 0x15ba015c20707f9)) (q (w 0x3a42c4862d0162 0x541ac886f0002 0x192c10482b900ae 0x73418682ff0602) (w 0x12d426d84b90e6e 0x1a5408d802f0056 0x6c1fe8735066e 0x1cd408d873b0e6e)))) (q (q (q (w 0x84001802f004e 0xc0048031003e 0x12341128c0a8003 0x41c0e08961000e) (w 0x18dc06085310a3a 0x2e7c5bb869a800f 0xa3c0d18051039a 0x604024864702ee)) (q (w 0x1d4c39687551156 0x6e19b86950a7e 0x1d7a006c1810019 0x22407287070e52) (w 0x1240068177075a 0x60c1d48200801b 0x201c109844b083e 0xd744ab401f866e))) (q (q (w 0x7c1038371173e 0x27c026822d044e 0x52c1d68081091a 0x3439a811b0e6e) (w 0xcdc34a85a10a7e 0x42d080070036 0x2415e80030062 0x6a42f381388003)) (q (w 0x7cc108801506de 0x13c000400786e2 0x1601880048003 0xa004c08d0c6d) (w 0x1d52002c739000a 0xa006c7810516 0x5c50a40158102 0x8440e685e50ea2))))) (q (q (q (q (w 0x38406d863b0426 0xc017862b0572 0x1d443e78774802f 0xc0432580170546) (w 0xc00680030572 0x400a80110062 0x140088000801b 0x60008023001a)) (q (w 0x204017812d0759 0x941458750800b 0x363ba80010006 0x1200ac2d10561) (w 0x4400640178466 0x7c10380068023 0x18ac04f84a3009a 0x1dcc3b88007805e))) (q (q (w 0x2040a583ad0b42 0x7429f8005044e 0x4006801102ce 0x59c00040058006) (w 0x70411283648003 0xc31b80090052 0xaf4040805d0a62 0x44002800d0006)) (q (w 0x89c00340098002 0xeb43c1877f07fa 0x1e01780810296 0x5f4437835d06e1) (w 0x54113822d003e 0x1dc43b783fd009a 0xbc04086530ee6 0x1c1d6814b013e)))) (q (q (q (w 0x3400480030a7e 0x600080050022 0x272002c3110005 0x494052400780ca) (w 0xc5b08159019e 0x2600180810002 0x354006c3ad0005 0x1cca008c6ff0e5a)) (q (w 0x1dd41198705081a 0xc04080010082 0x36380800c802b 0x34008801508ed) (w 0xc642f88008801b 0x5c001400d801a 0x36018800c8023 0x2142003c001000d))) (q (q (w 0x29fc04087750466 0x1d7c00180e50ea2 0x5e0418176802b 0x1cca00dc0010bf5) (w 0x340038463002a 0x163a880050036 0x143ba80110ea1 0x124c0ff4005803a)) (q (w 0x7dc13884651076 0x1e0068001009e 0x101405484670689 0x404c800d0032) (w 0x1c00780028023 0x1400384a90022 0x20ec00b40038e66 0x4006804f04e2))))))))) (q (w 0x1e4009800a800f 0x12a4006800106e6 0x125c0028003000e 0x156400440018e66) (w 0x310002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h79 h94 h95 h97 h112 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u94 (R u82 Z1119 82) 94),Z2103,Z3451⟩,⟨(R u39 (R u15 Z320 15) 39),Z1277,Z2315,Z3735⟩,⟨Z579,Z1446,(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨Z935,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125),Z4158⟩⟩,⟨⟨(R u65 Z126 65),(R Z1180 u95 95),(R u98 Z2160 98),Z3536⟩,⟨(R u1 Z420 1),Z1344,Z2488,Z3800⟩,⟨Z616,(R u126 (R u94 Z1533 94) 126),Z2783,Z4017⟩,⟨(R Z967 u81 81),(R (R Z1901 u97 97) u103 103),Z3071,(R Z967 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1211,Z2209,Z3593⟩,⟨Z472,Z1395,Z2632,Z3841⟩,⟨Z664,(R (R Z1631 u16 16) u31 31),Z2870,Z4055⟩,⟨Z1023,Z1955,(R Z3121 u123 123),Z1023⟩⟩,⟨⟨Z275,Z1236,Z2258,Z3652⟩,⟨(R u15 Z529 15),Z1426,Z2679,Z3884⟩,⟨Z815,Z1781,(R Z2909 u128 128),Z4118⟩,⟨Z1063,(R (R Z2061 u103 103) u112 112),Z3319,Z1063⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1132,(R Z2112 u97 97),Z3464⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1285 u81 81),(R Z2326 u125 125),Z3741⟩,⟨Z595,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2732,Z3935⟩,⟨Z948,Z1850,Z2969,Z948⟩⟩,⟨⟨(R u65 Z130 65),Z1185,Z2174,Z3542⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3808⟩,⟨(R u15 Z622 15),(R u94 Z1538 94),(R u126 Z2794 126),Z4032⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z3088,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1215,(R Z2219 u123 123),Z3613⟩,⟨Z498,Z1400,(R Z2642 u123 123),Z3854⟩,⟨(R Z668 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2882 u55 55),Z4061⟩,⟨Z1037,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u126 (R u94 Z3221 94) 126),Z1037⟩⟩,⟨⟨(R Z298 u66 66),Z1245,(R Z2270 u112 112),Z3684⟩,⟨Z536,Z1430,Z2690,Z3901⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1795 u97 97) u103 103),Z2922,Z4127⟩,⟨(R Z1070 u81 81),Z2067,Z3328,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3489⟩,⟨Z391,(R u82 Z1316 82),(R u126 Z2361 126),Z3786⟩,⟨Z603,(R u94 Z1479 94),(R Z2748 u125 125),Z3945⟩,⟨Z952,(R u39 Z1866 39),(R u126 Z2992 126),Z952⟩⟩,⟨⟨(R Z164 u2 2),Z1190,(R (R Z2195 u47 47) u59 59),Z3572⟩,⟨(R u65 Z447 65),Z1370,Z2604,Z3817⟩,⟨(R u15 Z631 15),(R u126 (R u94 Z1542 94) 126),(R u127 Z2834 127),Z4040⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R Z3094 u59 59),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1223,Z2223,Z3618⟩,⟨Z515,Z1407,(R Z2646 u123 123),Z3864⟩,⟨(R u94 Z709 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2888,(R (R Z4070 u48 48) u112 112)⟩,⟨(R Z1044 u17 17),(R u39 Z2014 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z1044 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1254,Z2294,Z3716⟩,⟨Z547,Z1437,(R Z2695 u114 114),Z3912⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),(R (R Z2935 u59 59) u61 61),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u18 Z1077 18),Z2077,Z3337,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1176 u95 95),(R u98 Z2151 98),Z3496⟩,⟨Z403,(R u94 (R u82 Z1325 82) 94),(R u126 Z2375 126),Z3792⟩,⟨Z612,(R u94 Z1528 94),Z2753,Z3955⟩,⟨Z962,Z1887,(R u126 Z2998 126),Z962⟩⟩,⟨⟨Z186,Z1199,Z2201,Z3578⟩,⟨Z455,(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z637,Z1606,(R u127 Z2847 127),Z4046⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),Z3113,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R Z2249 u48 48),Z3633⟩,⟨Z522,Z1421,Z2654,Z3880⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1763 39),Z2897,Z4076⟩,⟨Z1052,(R u39 Z2021 39),(R u63 Z3271 63),Z1052⟩⟩,⟨⟨(R u39 Z316 39),Z1265,(R (R Z2302 u47 47) u61 61),Z3722⟩,⟨(R Z559 u79 79),Z1441,Z2700,Z3916⟩,⟨Z917,(R u98 Z1828 98),Z2948,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2091,Z3417,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 (R u82 Z1120 82) 94),Z2106,Z3460⟩,⟨Z329,Z1280,Z2317,Z3737⟩,⟨(R Z587 u16 16),Z1447,(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨Z936,(R u98 Z1839 98),(R Z2962 u123 123),Z4160⟩⟩,⟨⟨(R u65 Z127 65),(R Z1181 u95 95),(R u98 Z2163 98),Z3538⟩,⟨(R u1 Z421 1),Z1349,Z2499,Z3803⟩,⟨Z617,(R u94 Z1534 94),(R u126 Z2787 126),Z4019⟩,⟨Z970,Z1905,Z3082,Z970⟩⟩,⟨⟨Z194,Z1212,Z2211,Z3594⟩,⟨(R Z484 u2 2),Z1397,Z2633,Z3847⟩,⟨(R Z665 u79 79),(R u94 Z1644 94),Z2872,(R (R Z4056 u48 48) u112 112)⟩,⟨Z1025,(R u39 Z1965 39),(R (R Z3122 u123 123) u128 128),Z1025⟩⟩,⟨⟨Z282,Z1239,Z2259,Z3680⟩,⟨(R u15 Z530 15),Z1427,Z2680,Z3885⟩,⟨Z817,Z1782,(R Z2910 u128 128),Z4119⟩,⟨Z1064,(R (R Z2062 u103 103) u112 112),Z3323,Z1064⟩⟩⟩,⟨⟨⟨Z88,Z1135,(R Z2114 u97 97),Z3465⟩,⟨Z384,(R Z1286 u81 81),(R Z2327 u125 125),Z3756⟩,⟨Z596,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2733,Z3936⟩,⟨Z949,Z1852,Z2981,Z949⟩⟩,⟨⟨Z139,Z1186,Z2185,Z3543⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3809⟩,⟨Z626,(R u126 (R u94 Z1539 94) 126),Z2795,Z4034⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),Z3089,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1216,(R Z2220 u123 123),Z3614⟩,⟨(R Z510 u66 66),Z1401,Z2643,Z3858⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1735 98),(R Z2883 u55 55),Z4062⟩,⟨Z1038,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u126 (R u94 Z3222 94) 126),Z1038⟩⟩,⟨⟨Z300,Z1247,(R Z2271 u112 112),Z3686⟩,⟨Z541,Z1432,Z2691,Z3902⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1798 u97 97) u103 103),Z2932,Z4128⟩,⟨(R Z1072 u81 81),Z2070,Z3331,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3491⟩,⟨Z395,(R u94 (R u82 Z1319 82) 94),(R u126 Z2363 126),Z3787⟩,⟨Z604,(R u94 Z1481 94),(R Z2750 u125 125),Z3946⟩,⟨Z953,(R u39 Z1867 39),Z2994,Z953⟩⟩,⟨⟨Z172,Z1191,(R (R Z2196 u47 47) u59 59),Z3574⟩,⟨(R u65 Z449 65),Z1381,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u15 Z632 15),(R u126 (R u94 Z1545 94) 126),(R u127 Z2837 127),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R Z3096 u59 59),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1224,Z2226,Z3619⟩,⟨(R u15 Z517 15),Z1411,Z2647,Z3866⟩,⟨Z719,Z1746,Z2891,Z4073⟩,⟨(R Z1046 u17 17),(R u39 Z2015 39),(R u127 Z3260 127),(R Z1046 u17 17)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1256 u17 17),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z548,Z1438,(R Z2696 u114 114),Z3913⟩,⟨(R u82 Z907 82),Z1824,(R (R Z2938 u59 59) u61 61),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u18 Z1083 18),Z2080,Z3339,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1177 u95 95),(R u98 Z2154 98),Z3500⟩,⟨Z404,(R u94 (R u82 Z1332 82) 94),(R Z2377 u112 112),Z3793⟩,⟨Z613,(R u94 Z1529 94),(R (R Z2779 u50 50) u62 62),Z3956⟩,⟨Z963,Z1888,(R u126 Z3003 126),Z963⟩⟩,⟨⟨Z187,Z1200,Z2203,Z3579⟩,⟨Z460,(R (R Z1392 u95 95) u123 123),Z2621,Z3835⟩,⟨Z651,(R (R (R Z1627 u16 16) u30 30) u31 31),(R u127 Z2850 127),Z4048⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1228,Z2252,Z3635⟩,⟨(R u15 Z524 15),Z1423,Z2656,Z3881⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u39 Z1764 39),Z2904,Z4077⟩,⟨Z1053,Z2053,(R u63 Z3273 63),Z1053⟩⟩,⟨⟨(R u15 Z317 15),Z1268,Z2303,Z3724⟩,⟨(R Z560 u79 79),Z1442,Z2710,Z3923⟩,⟨Z922,(R u98 Z1829 98),Z2958,Z4153⟩,⟨(R u82 Z1109 82),Z2093,Z3424,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,Z2109,Z3462⟩,⟨Z332,(R Z1282 u81 81),(R Z2323 u125 125),Z3738⟩,⟨(R Z588 u16 16),Z1464,Z2727,(R (R Z3931 u48 48) u112 112)⟩,⟨(R Z938 u17 17),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),Z4162⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2166,Z3539⟩,⟨(R u1 Z424 1),(R Z1362 u31 31),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3805⟩,⟨Z618,(R u126 (R u94 Z1535 94) 126),(R u126 Z2788 126),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z3083,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1213,Z2214,Z3595⟩,⟨Z486,Z1398,Z2636,Z3848⟩,⟨(R Z666 u79 79),(R u94 Z1646 94),Z2874,Z4059⟩,⟨Z1027,(R u39 Z1971 39),(R Z3123 u128 128),Z1027⟩⟩,⟨⟨Z287,Z1241,Z2265,Z3682⟩,⟨(R u15 Z531 15),Z1428,Z2681,Z3886⟩,⟨Z820,Z1792,(R Z2911 u128 128),Z4121⟩,⟨Z1065,Z2064,Z3325,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1151 u31 31) u55 55),(R Z2115 u97 97),Z3467⟩,⟨Z386,(R u18 Z1303 18),(R Z2328 u125 125),Z3763⟩,⟨Z598,(R (R Z1473 u31 31) u61 61),Z2745,Z3938⟩,⟨Z950,(R u39 Z1854 39),(R (R Z2990 u50 50) u62 62),Z950⟩⟩,⟨⟨Z146,Z1187,(R (R Z2191 u47 47) u59 59),Z3559⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3810⟩,⟨Z628,(R u94 Z1540 94),(R u126 Z2799 126),Z4035⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R Z3092 u59 59),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1217,(R Z2221 u123 123),Z3616⟩,⟨(R Z511 u66 66),Z1404,(R Z2644 u123 123),Z3860⟩,⟨(R u94 Z700 94),(R u98 Z1736 98),(R Z2884 u55 55),Z4063⟩,⟨Z1039,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u126 (R u94 Z3223 94) 126),Z1039⟩⟩,⟨⟨Z303,Z1248,(R Z2275 u112 112),Z3688⟩,⟨Z542,Z1433,Z2692,Z3903⟩,⟨(R u18 Z894 18),Z1799,(R (R Z2933 u59 59) u61 61),Z4129⟩,⟨(R Z1074 u81 81),Z2074,Z3333,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1156,(R u98 Z2145 98),Z3493⟩,⟨Z400,(R u82 Z1322 82),(R u126 Z2365 126),Z3789⟩,⟨Z605,(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z3951⟩,⟨Z960,(R u39 Z1868 39),Z2995,Z960⟩⟩,⟨⟨Z175,Z1192,Z2197,Z3575⟩,⟨(R u65 Z450 65),(R Z1388 u95 95),(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R u15 Z633 15),(R u126 (R u94 Z1546 94) 126),(R u127 Z2841 127),Z4044⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z3111,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1225,Z2231,Z3620⟩,⟨(R u15 Z518 15),Z1412,Z2652,Z3868⟩,⟨(R u15 Z735 15),(R u39 Z1751 39),Z2892,Z4074⟩,⟨(R Z1048 u17 17),(R u39 Z2017 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 Z314 15),Z1262,(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z554,Z1439,(R Z2697 u114 114),Z3914⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2946,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u18 Z1089 18),Z2083,Z3341,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1178,(R u98 Z2157 98),Z3521⟩,⟨Z405,Z1341,(R u127 Z2420 127),Z3794⟩,⟨Z614,(R u126 (R u94 Z1530 94) 126),(R u126 Z2781 126),Z3957⟩,⟨(R Z964 u81 81),Z1898,(R u126 Z3004 126),(R Z964 u81 81)⟩⟩,⟨⟨(R Z189 u66 66),Z1202,Z2205,Z3589⟩,⟨Z469,(R (R Z1393 u95 95) u123 123),Z2623,Z3837⟩,⟨Z653,(R (R (R Z1629 u16 16) u30 30) u31 31),(R Z2855 u103 103),Z4050⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1230,Z2253,Z3639⟩,⟨(R u15 Z525 15),Z1424,(R Z2673 u50 50),Z3882⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1765 39),(R Z2906 u128 128),Z4114⟩,⟨Z1058,Z2056,Z3317,Z1058⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1273,Z2307,Z3726⟩,⟨(R Z564 u79 79),Z1443,(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨Z924,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z4154⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2096,Z3434,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1130,(R Z2111 u97 97),Z3463⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1283 u81 81),(R Z2325 u125 125),Z3739⟩,⟨(R Z590 u16 16),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2729,Z3934⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),Z2965,Z4163⟩⟩,⟨⟨(R u65 Z129 65),Z1184,Z2170,Z3540⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),Z2525,Z3806⟩,⟨(R u15 Z621 15),(R u126 (R u94 Z1536 94) 126),(R u126 Z2793 126),Z4030⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z3084,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1214,(R Z2217 u123 123),Z3596⟩,⟨Z497,Z1399,(R Z2641 u123 123),Z3849⟩,⟨(R Z667 u79 79),(R (R Z1657 u95 95) u128 128),Z2877,Z4060⟩,⟨Z1032,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u126 Z3220 126),Z1032⟩⟩,⟨⟨(R Z294 u66 66),Z1242,Z2269,Z3683⟩,⟨Z532,Z1429,Z2682,Z3900⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1794 u97 97) u103 103),Z2912,(R (R Z4124 u48 48) u112 112)⟩,⟨Z1069,Z2065,Z3327,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1153 u31 31) u55 55),Z2117,Z3488⟩,⟨Z388,(R Z1311 u30 30),Z2329,Z3774⟩,⟨Z600,(R u94 Z1478 94),(R Z2747 u125 125),Z3944⟩,⟨Z951,(R u39 Z1855 39),(R (R Z2991 u50 50) u62 62),Z951⟩⟩,⟨⟨Z159,Z1189,(R (R Z2193 u47 47) u59 59),Z3564⟩,⟨(R u65 Z446 65),Z1369,Z2594,Z3813⟩,⟨(R u15 Z630 15),(R u126 (R u94 Z1541 94) 126),(R Z2802 u114 114),Z4039⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R Z3093 u59 59),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1218,(R Z2222 u123 123),Z3617⟩,⟨Z512,Z1406,(R Z2645 u123 123),Z3861⟩,⟨(R u94 Z703 94),(R u98 Z1739 98),Z2886,Z4069⟩,⟨Z1043,Z2011,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1043⟩⟩,⟨⟨(R u15 Z308 15),Z1251,Z2276,Z3706⟩,⟨Z546,Z1436,Z2693,(R (R Z3909 u48 48) u112 112)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z4131⟩,⟨Z1076,Z2076,Z3335,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1161,(R u98 Z2148 98),Z3495⟩,⟨Z402,(R u82 Z1323 82),(R u126 Z2374 126),Z3791⟩,⟨Z609,(R u94 Z1527 94),(R Z2752 u125 125),(R (R Z3952 u48 48) u112 112)⟩,⟨Z961,Z1886,(R u126 Z2997 126),Z961⟩⟩,⟨⟨Z184,Z1197,Z2200,Z3577⟩,⟨(R u65 Z452 65),(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R u15 Z634 15),(R u94 Z1547 94),(R u127 Z2843 127),Z4045⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z3112,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1226,Z2233,Z3632⟩,⟨(R u15 Z519 15),Z1413,Z2653,Z3875⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1752 39),Z2895,Z4075⟩,⟨Z1051,(R u39 Z2018 39),(R u63 Z3269 63),Z1051⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1264,(R (R Z2300 u47 47) u61 61),Z3721⟩,⟨Z558,Z1440,(R Z2699 u114 114),Z3915⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),Z2947,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u82 Z1103 82),(R Z2089 u33 33),Z3352,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1179 u95 95),(R u98 Z2158 98),Z3524⟩,⟨(R u1 Z417 1),Z1343,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3799⟩,⟨Z615,(R u94 Z1532 94),Z2782,Z3959⟩,⟨(R Z966 u81 81),(R (R Z1900 u97 97) u103 103),(R Z3015 u114 114),(R Z966 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1210,Z2207,Z3591⟩,⟨Z471,Z1394,Z2624,Z3839⟩,⟨Z663,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2859,Z4054⟩,⟨Z1021,(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z1021⟩⟩,⟨⟨Z244,Z1235,Z2257,Z3641⟩,⟨Z528,Z1425,Z2678,Z3883⟩,⟨Z814,Z1780,(R Z2907 u128 128),(R (R Z4115 u48 48) u112 112)⟩,⟨Z1059,(R (R Z2059 u103 103) u112 112),Z3318,Z1059⟩⟩,⟨⟨(R u39 Z319 39),Z1274,Z2313,Z3733⟩,⟨Z565,Z1445,(R (R Z2722 u55 55) u61 61),Z3925⟩,⟨Z934,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨(R u82 Z1115 82),Z2102,Z3437,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
