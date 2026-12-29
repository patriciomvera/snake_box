import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7852171315) (lf 1585318751787155488) (lf 119859250413626)) (node (lf 12013723795) (lf 56630687948871) (lf 132506990739664) (lf 12013723795)) (node (lf 50029859659787) (lf 12322848423588720623686) (lf 3359023) (lf 50029859659787)) (node (lf 3288670217) (lf 119311441748119) (lf 3309941) (lf 3288670217))) (node (node (lf 84122371432583) (lf 170427993604118) (lf 127558852821158) (lf 136353804124246)) (node (lf 47832447000599) (lf 5436416071) (lf 2007157) (lf 47832447000599)) (node (lf 121506572230797) (lf 132505178579089) (lf 3440961) (lf 121506572230797)) (node (lf 10994736881380184383498) (lf 8120901657) (lf 83572547584016) (lf 10994736881380184383498))) (node (node (lf 909820593553113227) (lf 1116994424628740264) (lf 136904835915945) (lf 136355548954736)) (node (lf 118209782161559) (lf 12175256455500821782538) (lf 136905574121688) (lf 118209782161559)) (node (lf 87971601793174) (lf 133605361377491) (lf 3424599) (lf 87971601793174)) (node (lf 352295) (lf 120410684874907) (lf 136349643374616) (lf 352295))) (node (node (lf 647199) (lf 1532063) (lf 1941613) (lf 647199)) (node (lf 88520954929301) (lf 6241755211) (lf 3547567) (lf 88520954929301)) (node (lf 160532187676712) (lf 14295916693) (lf 3457383) (lf 160532187676712)) (node (lf 1466419) (lf 121510666272924) (lf 128653464518686) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 12685058227) (lf 194621209395299) (lf 136351925076026)) (node (lf 14161436819) (lf 118211393167559) (lf 1990771) (lf 14161436819)) (node (lf 120407194837147) (lf 13960339654) (lf 3309875) (lf 120407194837147)) (node (lf 15637749927) (lf 972895731106496662) (lf 3424633) (lf 15637749927))) (node (node (lf 110511187435657) (lf 12416639127) (lf 66528037642343) (lf 131956025983066)) (node (lf 30238650327047) (lf 14564270279) (lf 1675405039931916340) (lf 30238650327047)) (node (lf 8117414157133615939732) (lf 50033618231379) (lf 3227973) (lf 8117414157133615939732)) (node (lf 102266125508746) (lf 119311441666201) (lf 102264245534736) (lf 102266125508746))) (node (node (lf 95118293049483) (lf 1414163272303001626) (lf 1117020816129196200) (lf 95118293049483)) (node (lf 118208171532423) (lf 113813212455051) (lf 3129438) (lf 118208171532423)) (node (lf 2214846489) (lf 981902380739747986) (lf 3391835) (lf 2214846489)) (node (lf 401449) (lf 120960977551514) (lf 113260167282716) (lf 401449))) (node (node (lf 792721505079361672) (lf 21475328048) (lf 132507057873101) (lf 792721505079361672)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 3490073) (lf 7969714099905612644488)) (node (lf 12081004712) (lf 16443482325) (lf 3359083) (lf 12081004712)) (node (lf 63225878470707) (lf 778319) (lf 1294366) (lf 63225878470707)))) (node (node (node (lf 581639) (lf 16443187381) (lf 16242262243) (lf 126457662455886)) (node (lf 117108525703317) (lf 118210990497927) (lf 1666395641519816754) (lf 117108525703317)) (node (lf 120407194820755) (lf 5436465225) (lf 3522871) (lf 120407194820755)) (node (lf 12416524425) (lf 5973401685) (lf 3416479) (lf 12416524425))) (node (node (lf 352267) (lf 101717107974297) (lf 66527500754985) (lf 128658296356966)) (node (lf 84023517438318590189256710) (lf 15638077641) (lf 134706416484532) (lf 84023517438318590189256710)) (node (lf 1302559) (lf 63228026183699) (lf 3211591) (lf 1302559)) (node (lf 11879686315) (lf 1117012018962530504) (lf 128652524994576) (lf 11879686315))) (node (node (lf 2080514059) (lf 12550824091) (lf 1630362445917274154) (lf 2080514059)) (node (lf 7895918115861830975622) (lf 129207314800843) (lf 3260675) (lf 7895918115861830975622)) (node (lf 2214830097) (lf 5973385299) (lf 3375457) (lf 2214830097)) (node (lf 7583703085) (lf 6241869901) (lf 128653330300956) (lf 7583703085))) (node (node (lf 936845490254913672) (lf 696393) (lf 130307833036972) (lf 936845490254913672)) (node (lf 7969822190145161560200) (lf 14832771277) (lf 3490079) (lf 7969822190145161560200)) (node (lf 6912663591) (lf 1761367) (lf 3178861) (lf 6912663591)) (node (lf 133602945179827) (lf 6376087583) (lf 119858981978166) (lf 133602945179827)))) (node (node (node (lf 11208417415) (lf 1499191) (lf 1612345848116068390) (lf 126458199326806)) (node (lf 1237015) (lf 127008023044231) (lf 134156727894226) (lf 1237015)) (node (lf 6862900449933387776138) (lf 114912858316945) (lf 3522875) (lf 6862900449933387776138)) (node (lf 3959791659) (lf 8120901717) (lf 3441023) (lf 3959791659))) (node (node (lf 13624254603) (lf 136901614297241) (lf 136905372803303) (lf 1884262)) (node (lf 87421443301511) (lf 15638012041) (lf 206716307144808) (lf 87421443301511)) (node (lf 10551960966121102983190) (lf 133605092925651) (lf 3490127) (lf 10551960966121102983190)) (node (lf 15906349229) (lf 12765570287955625000986) (lf 86871619387416) (lf 15906349229))) (node (node (lf 5301854219) (lf 4094124061) (lf 129758144512202) (lf 5301854219)) (node (lf 7896026205551422750854) (lf 981897982156300426) (lf 3350935) (lf 7896026205551422750854)) (node (lf 88521357631633) (lf 7852499029) (lf 3162467) (lf 88521357631633)) (node (lf 132503030833297) (lf 121510733389981) (lf 100066161770526) (lf 132503030833297))) (node (node (lf 1812127763) (lf 1745101) (lf 1657386792527921232) (lf 1812127763)) (node (lf 50031738724379) (lf 8707854109071898132620) (lf 3260709) (lf 50031738724379)) (node (lf 100066833784966) (lf 12617996333166656897046) (lf 3457393) (lf 100066833784966)) (node (lf 133603213598867) (lf 5973352481) (lf 136351656640566) (lf 133603213598867))))) (node (node (node (node (lf 1138823) (lf 4094074901) (lf 1859683) (lf 126456320278586)) (node (lf 14161207443) (lf 56630687883271) (lf 132506990739632) (lf 14161207443)) (node (lf 50031738740763) (lf 114363102478534) (lf 3440943) (lf 50031738740763)) (node (lf 7046832169) (lf 118211661586583) (lf 3342709) (lf 7046832169))) (node (node (lf 92919001325703) (lf 1396146124410372118) (lf 127558852591782) (lf 1753174)) (node (lf 30238650327059) (lf 5973352521) (lf 66528306159701) (lf 30238650327059)) (node (lf 121506840682645) (lf 132505178546321) (lf 3522881) (lf 121506840682645)) (node (lf 129205167038635) (lf 136903762043093) (lf 85771570872336) (lf 129205167038635))) (node (node (lf 86321394720907) (lf 1531963) (lf 136905372803273) (lf 1966192)) (node (lf 118208171532435) (lf 12175328513094859710474) (lf 136905574121656) (lf 118208171532435)) (node (lf 1318945) (lf 120410953375891) (lf 3490135) (lf 1318945)) (node (lf 166029477363750) (lf 120960977617098) (lf 1245208) (lf 166029477363750))) (node (node (lf 9961593097067841011718) (lf 1499295) (lf 62129722712141) (lf 9961593097067841011718)) (node (lf 84122774184073) (lf 7315497035) (lf 3383707) (lf 84122774184073)) (node (lf 1417385) (lf 14832836821) (lf 3539303) (lf 1417385)) (node (lf 32439284441139) (lf 121510263619740) (lf 131951999451166) (lf 32439284441139)))) (node (node (node (lf 1105927) (lf 16443154611) (lf 133606435250403) (lf 1523770)) (node (lf 7748434236364146507923) (lf 127007486189767) (lf 64329148424243) (lf 7748434236364146507923)) (node (lf 120407060603027) (lf 13893189830) (lf 3359031) (lf 120407060603027)) (node (lf 12416589993) (lf 118761685827734) (lf 3449251) (lf 12416589993))) (node (node (lf 900812294652502150) (lf 12282388631) (lf 62129454243913) (lf 133055537627226)) (node (lf 47830836371463) (lf 15638012103) (lf 136905641320661) (lf 47830836371463)) (node (lf 8117414157133615939724) (lf 63227757764691) (lf 3293509) (lf 8117414157133615939724)) (node (lf 4094009387) (lf 136903762043033) (lf 113259361976336) (lf 4094009387))) (node (node (lf 95118293082253) (lf 1414163272302936090) (lf 1117024664621220008) (lf 95118293082253)) (node (lf 118209782210711) (lf 129207314784459) (lf 3162371) (lf 118209782210711)) (node (lf 2214846481) (lf 1089988771796639890) (lf 3490139) (lf 2214846481)) (node (lf 7583703081) (lf 120410617757850) (lf 117658213859356) (lf 7583703081))) (node (node (lf 936836693155217544) (lf 21475328032) (lf 132507057873069) (lf 936836693155217544)) (node (lf 7969822190145161576596) (lf 14832738507) (lf 3359007) (lf 7969822190145161576596)) (node (lf 1368103) (lf 14832803989) (lf 3391851) (lf 1368103)) (node (lf 63225610002451) (lf 778271) (lf 102266795671606) (lf 63225610002451)))) (node (node (node (lf 4764917767) (lf 12685058197) (lf 1892455) (lf 133054732320846)) (node (lf 117110136348821) (lf 127008023109831) (lf 1666395090623021106) (lf 117110136348821)) (node (lf 120407194820747) (lf 7583965263) (lf 3359035) (lf 120407194820747)) (node (lf 15637881001) (lf 5973401673) (lf 3359103) (lf 15637881001))) (node (node (lf 614411) (lf 136901614297269) (lf 66528037642313) (lf 131956831289446)) (node (lf 87421443301523) (lf 14027399305) (lf 136355885252788) (lf 87421443301523)) (node (lf 2214846491) (lf 12470512451469814947858) (lf 3342663) (lf 2214846491)) (node (lf 15906218155) (lf 1117012018828214424) (lf 131951059927056) (lf 15906218155))) (node (node (lf 253969) (lf 1548349) (lf 1630361895557480490) (lf 253969)) (node (lf 7896026205551489900690) (lf 120410416439435) (lf 3285391) (lf 7896026205551489900690)) (node (lf 270365) (lf 6241820755) (lf 3490145) (lf 270365)) (node (lf 3288670225) (lf 6241869853) (lf 131951865233436) (lf 3288670225))) (node (node (lf 7674638256168252833928) (lf 178126521466952) (lf 131957301805228) (lf 7674638256168252833928)) (node (lf 1269787) (lf 15906513101) (lf 3522847) (lf 1269787)) (node (lf 100616656707719) (lf 48934106587207) (lf 3342701) (lf 100616656707719)) (node (lf 133603213615283) (lf 6376054815) (lf 126456051843126) (lf 133603213615283)))) (node (node (node (lf 13355901063) (lf 30239992635415) (lf 1612345298024710182) (lf 128657222615126)) (node (lf 17044108140563) (lf 963883583378350214) (lf 134156727894194) (lf 17044108140563)) (node (lf 8043618171440365453450) (lf 132505178595529) (lf 3277117) (lf 8043618171440365453450)) (node (lf 7181017131) (lf 5973385241) (lf 3473791) (lf 7181017131))) (node (node (lf 11476885643) (lf 136901614280857) (lf 132506789404873) (lf 131957099724906)) (node (lf 118208171548823) (lf 1663051) (lf 206716307144792) (lf 118208171548823)) (node (lf 10805829787) (lf 118211795902611) (lf 3162451) (lf 10805829787)) (node (lf 15906218125) (lf 12765570287955624935450) (lf 102264782405656) (lf 15906218125))) (node (node (lf 647179) (lf 11658617006051033448476) (lf 129758144512170) (lf 647179)) (node (lf 1253401) (lf 1053955576194228362) (lf 3449251) (lf 1253401)) (node (lf 88521357598865) (lf 14564368595) (lf 3342691) (lf 88521357598865)) (node (lf 132503030800529) (lf 121510666338508) (lf 102265185058846) (lf 132503030800529))) (node (node (lf 3422740499) (lf 14228750536) (lf 1657386792527724592) (lf 3422740499)) (node (lf 32437673615379) (lf 1695823) (lf 3309861) (lf 32437673615379)) (node (lf 126455112851590) (lf 12617996333166656798742) (lf 3482023) (lf 126455112851590)) (node (lf 837769598330101906) (lf 1585318752055656528) (lf 1490998) (lf 837769598330101906))))) (node (node (node (node (lf 1204359) (lf 7852236853) (lf 63229100089443) (lf 128655343566906)) (node (lf 12013756563) (lf 12027664488512367419398) (lf 132506990543024) (lf 12013756563)) (node (lf 87421711769747) (lf 114363102478534) (lf 3522863) (lf 87421711769747)) (node (lf 11879653543) (lf 118761685926086) (lf 3252619) (lf 11879653543))) (node (node (lf 110511187370119) (lf 12416639155) (lf 127008761233574) (lf 126458467762266)) (node (lf 47830836371475) (lf 7047094345) (lf 66528306159669) (lf 47830836371475)) (node (lf 6936696433977169445004) (lf 941365585509941392) (lf 3547567) (lf 6936696433977169445004)) (node (lf 129204227498123) (lf 119311441764505) (lf 86871082516496) (lf 129204227498123))) (node (node (lf 95117487743115) (lf 33539064487979) (lf 136905372803241) (lf 1982578)) (node (lf 118209782145171) (lf 120410416455883) (lf 136905573990584) (lf 118209782145171)) (node (lf 2214846493) (lf 133605092909203) (lf 3539287) (lf 2214846493)) (node (lf 1450033) (lf 990912328639266970) (lf 86871887822876) (lf 1450033))) (node (node (lf 114910844559501) (lf 12483739806) (lf 62129722712109) (lf 114910844559501)) (node (lf 101715631349911) (lf 6241787981) (lf 3244303) (lf 101715631349911)) (node (lf 1482921) (lf 16443449557) (lf 3211625) (lf 1482921)) (node (lf 63225610018867) (lf 778331) (lf 133051511095326) (lf 63225610018867)))) (node (node (node (lf 73735) (lf 12685090997) (lf 15705358563) (lf 117661569302606)) (node (lf 86321931657363) (lf 113812943986823) (lf 63228563054643) (lf 86321931657363)) (node (lf 102814874558603) (lf 1712209) (lf 3424567) (lf 102814874558603)) (node (lf 11879653513) (lf 118211594469526) (lf 3187075) (lf 11879653513))) (node (node (lf 1138699) (lf 12282290327) (lf 62129454243881) (lf 136354072559706)) (node (lf 47832447049751) (lf 13490512009) (lf 136905641320629) (lf 47832447049751)) (node (lf 8117414155484147122316) (lf 63228026216531) (lf 3342661) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 136903762026649) (lf 119856431841296) (lf 4094042157))) (node (node (lf 112710479126669) (lf 1414162721943142426) (lf 1925227) (lf 112710479126669)) (node (lf 118209782145159) (lf 120410282221707) (lf 3187075) (lf 118209782145159)) (node (lf 270367) (lf 1089990970819895442) (lf 3244381) (lf 270367)) (node (lf 401425) (lf 1810525) (lf 119857237147676) (lf 401425))) (node (node (lf 936845489248239752) (lf 175925887369248) (lf 130307900154029) (lf 936845489248239752)) (node (lf 7969822186296669536392) (lf 15906480331) (lf 3408159) (lf 7969822186296669536392)) (node (lf 3691323431) (lf 16443416725) (lf 3457387) (lf 3691323431)) (node (lf 11289920813158069854226) (lf 6376087639) (lf 113261912113206) (lf 11289920813158069854226)))) (node (node (node (lf 11208302727) (lf 16443220149) (lf 1612345848116297798) (lf 1687630)) (node (lf 954862087250813074) (lf 118211393151111) (lf 134706483716275) (lf 954862087250813074)) (node (lf 120409073868947) (lf 5436465169) (lf 3391803) (lf 120409073868947)) (node (lf 15637749897) (lf 8120901719) (lf 3383707) (lf 15637749897))) (node (node (lf 10403029131) (lf 101717107875993) (lf 66528037642281) (lf 133056342933606)) (node (lf 100615582834835) (lf 15638143177) (lf 2039929) (lf 100615582834835)) (node (lf 2214846487) (lf 12470512453668838203410) (lf 3342667) (lf 2214846487)) (node (lf 12685025453) (lf 1794139) (lf 1179664) (lf 12685025453))) (node (node (lf 647185) (lf 4094124085) (lf 130307900334283) (lf 647185)) (node (lf 7896026202252887867526) (lf 129206509461643) (lf 3293443) (lf 7896026202252887867526)) (node (lf 270361) (lf 7852433491) (lf 3514795) (lf 270361)) (node (lf 7583703081) (lf 12839352759550854397980) (lf 136349911810076) (lf 7583703081))) (node (node (lf 1204243) (lf 1679561) (lf 1974385) (lf 1204243)) (node (lf 32437673631771) (lf 14027432077) (lf 3178789) (lf 32437673631771)) (node (lf 127005875314855) (lf 48934106587159) (lf 3285391) (lf 127005875314855)) (node (lf 133602810945683) (lf 6376005665) (lf 128655075131446) (lf 133602810945683)))) (node (node (node (lf 13356032135) (lf 170427993702438) (lf 128108608643271) (lf 131955757547606)) (node (lf 30238650343447) (lf 1035941177416278150) (lf 134156727763122) (lf 30238650343447)) (node (lf 121506840682651) (lf 114912858284177) (lf 3350935) (lf 121506840682651)) (node (lf 3959775243) (lf 8120901705) (lf 3506559) (lf 3959775243))) (node (node (lf 13624369291) (lf 136901614182553) (lf 132506789404841) (lf 136355146301546)) (node (lf 100615582834823) (lf 58829174317131) (lf 206716307046488) (lf 100615582834823)) (node (lf 10805829783) (lf 133605361361107) (lf 3277139) (lf 10805829783)) (node (lf 401451) (lf 12765570287405265141786) (lf 117657945423896) (lf 401451))) (node (node (lf 253959) (lf 103916332548268) (lf 129758144315562) (lf 253959)) (node (lf 10330573015638421454868) (lf 1053962173263995018) (lf 3482023) (lf 10330573015638421454868)) (node (lf 88521223381137) (lf 14832804051) (lf 3359079) (lf 88521223381137)) (node (lf 97318323159184) (lf 995415378645057692) (lf 113260301500446) (lf 97318323159184))) (node (node (lf 5570224147) (lf 1630279) (lf 1657386792259289136) (lf 5570224147)) (node (lf 50029859659795) (lf 44535523139655) (lf 3326245) (lf 50029859659795)) (node (lf 126456052375686) (lf 12617996332616565440534) (lf 3424627) (lf 126456052375686)) (node (lf 1089973376486105234) (lf 1585318752055656480) (lf 113262180548666) (lf 1089973376486105234))))) (node (node (node (node (lf 1204363) (lf 12416622771) (lf 194620672491619) (lf 131953878499386)) (node (lf 14161240211) (lf 12027736546106405347334) (lf 132506722107568) (lf 14161240211)) (node (lf 87421711769739) (lf 13960339658) (lf 3277107) (lf 87421711769739)) (node (lf 12416524455) (lf 118761685926038) (lf 3375481) (lf 12416524455))) (node (node (lf 92919001391241) (lf 12416639143) (lf 1908841) (lf 128657491050586)) (node (lf 47832446984211) (lf 14027399367) (lf 1675403390463148084) (lf 47832446984211)) (node (lf 8117288054694580748428) (lf 1728595) (lf 3178821) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 136903762043081) (lf 100065222246416) (lf 129205167022219))) (node (node (lf 112709673787531) (lf 1414163272303001642) (lf 1080992019110232232) (lf 2031736)) (node (lf 100615985488007) (lf 129206509478091) (lf 136904768684216) (lf 100615985488007)) (node (lf 2214846493) (lf 133605361344659) (lf 3359067) (lf 2214846493)) (node (lf 401453) (lf 120960977617050) (lf 102265050841116) (lf 401453))) (node (node (lf 114910844690577) (lf 4094042145) (lf 1639371844329504812) (lf 114910844690577)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3277079) (lf 6789122479188201341064)) (node (lf 1482925) (lf 14564368533) (lf 3342697) (lf 1482925)) (node (lf 32439284424723) (lf 778327) (lf 136350046027806) (lf 32439284424723)))) (node (node (node (lf 188423) (lf 12416622741) (lf 16242229475) (lf 119860592590926)) (node (lf 99516339658901) (lf 127008023060679) (lf 1666395641519816786) (lf 99516339658901)) (node (lf 120407060603019) (lf 5436465229) (lf 3473719) (lf 120407060603019)) (node (lf 15637815465) (lf 1777753) (lf 3219847) (lf 15637815465))) (node (node (lf 221195) (lf 828762948696850582) (lf 66527500755017) (lf 1785946)) (node (lf 47832446984199) (lf 14564335817) (lf 136905641074869) (lf 47832446984199)) (node (lf 8117414157133615890572) (lf 50033618214931) (lf 3162439) (lf 8117414157133615890572)) (node (lf 7315365933) (lf 136903761928345) (lf 126453501706256) (lf 7315365933))) (node (node (lf 918828891648401546) (lf 12550824107) (lf 1630362445917470762) (lf 918828891648401546)) (node (lf 6715326495144419672198) (lf 129206375243915) (lf 3227907) (lf 6715326495144419672198)) (node (lf 2214830105) (lf 1089990970954113170) (lf 3318163) (lf 2214830105)) (node (lf 925745) (lf 6241869909) (lf 126454307012636) (lf 925745))) (node (node (lf 936845490254913676) (lf 21475229728) (lf 132507057627309) (lf 936845490254913676)) (node (lf 7969822190145161576584) (lf 13758980237) (lf 3440927) (lf 7969822190145161576584)) (node (lf 3691307015) (lf 9003002018649834406036) (lf 3539307) (lf 3691307015)) (node (lf 11289920815357093109778) (lf 6376087631) (lf 117659958689846) (lf 11289920815357093109778)))) (node (node (node (lf 13355786375) (lf 16443154581) (lf 1612345848116297766) (lf 119861129461846)) (node (lf 954862087519248530) (lf 127007486173319) (lf 134706483585203) (lf 954862087519248530)) (node (lf 120409073868939) (lf 132505178595533) (lf 3506491) (lf 120409073868939)) (node (lf 1400875) (lf 5973401625) (lf 3408255) (lf 1400875))) (node (node (lf 11476770955) (lf 136901614297257) (lf 13282160193960348811304) (lf 136354877866086)) (node (lf 118207768879251) (lf 14564270217) (lf 66528306077785) (lf 118207768879251)) (node (lf 2080595991) (lf 120410953392339) (lf 3359055) (lf 2080595991)) (node (lf 15906250925) (lf 12765570287955625001034) (lf 85772107743256) (lf 15906250925))) (node (node (lf 253963) (lf 4094124077) (lf 129207851638955) (lf 253963)) (node (lf 7896026205551489900678) (lf 129207314768011) (lf 3326211) (lf 7896026205551489900678)) (node (lf 270353) (lf 7852466261) (lf 3539297) (lf 270353)) (node (lf 7583703057) (lf 121510733455517) (lf 1277980) (lf 7583703057))) (node (node (lf 1812111379) (lf 1745097) (lf 62129454063665) (lf 1812111379)) (node (lf 50029859676187) (lf 15906611405) (lf 3195173) (lf 50029859676187)) (node (lf 127005875298439) (lf 12617996333166656897094) (lf 3375473) (lf 127005875298439)) (node (lf 133602945163411) (lf 6241787937) (lf 131953610063926) (lf 133602945163411)))) (node (node (node (lf 891803995751907463) (lf 170427993702422) (lf 127558852821190) (lf 133055269191766)) (node (lf 47830836387863) (lf 1035945575462789254) (lf 133605831098546) (lf 47830836387863)) (node (lf 86322065875085) (lf 132505178595473) (lf 3375425) (lf 86322065875085)) (node (lf 7181131819) (lf 5973286937) (lf 3539327) (lf 7181131819))) (node (node (lf 13624500363) (lf 833265998702641304) (lf 136904835915977) (lf 1917034)) (node (lf 118207768879239) (lf 58829979639883) (lf 136905641238745) (lf 118207768879239)) (node (lf 10671579287) (lf 133604958691475) (lf 3359063) (lf 10671579287)) (node (lf 401447) (lf 121510733439179) (lf 119856968712216) (lf 401447))) (node (node (lf 647175) (lf 1532087) (lf 129207784521898) (lf 647175)) (node (lf 10330573015638421454856) (lf 5436448843) (lf 3514795) (lf 10330573015638421454856)) (node (lf 88521290514576) (lf 16443416787) (lf 3424615) (lf 88521290514576)) (node (lf 131953275011240) (lf 121510666338460) (lf 126454441230366) (lf 131953275011240))) (node (node (lf 10403111059) (lf 56630687899719) (lf 132506789224625) (lf 10403111059)) (node (lf 32437673615371) (lf 5436465227) (lf 3309867) (lf 32437673615371)) (node (lf 3288670247) (lf 119311441748167) (lf 3277173) (lf 3288670247)) (node (lf 4094074931) (lf 1585318752055590944) (lf 117660227125306) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc02324c3410709 0x9ea325c31307d2 0xa9c183464d855e 0x14c2d7464f8616) (w 0x194e2ca855c8ca3 0x140a275c59509d5 0x165428f45038b16 0x195e08181388cab)) (q (w 0x148a32cc319060d 0x196e137852389c2 0x14842c4c58b0b11 0x1976205841e8a43) (w 0x9ea32fc2b10611 0x165428046618752 0x198e27585508a03 0x138e27185930991))) (q (q (w 0x164a332c5950b0d 0x13242a886678b2a 0x161a335c4010cd3 0x1654289466d8ca6) (w 0x14ac2a784fa8a27 0x1582337c27302c2 0x161a338c41b09ba 0x19ce26486678cce)) (q (w 0xf0a332c6650a15 0xe0c185467585a2 0x19e60c4844a8cef 0xc2433dc2e90c99) (w 0x19fe17483088cfb 0x9ea340c5950aed 0x9ea341c319063a 0x5c40e146858592)))) (q (q (q (w 0x1a260e7826e8d0f 0x167a2cec59d0991 0x13ce27984c909c2 0xe2a345c2590ba5) (w 0xf9c30b468d817e 0x19f4185461787ca 0x1a3e169830a8cfb 0xe2a348c2110965)) (q (w 0x1572349c2a7055e 0xc5c13d455d8d02 0x7ea340c2a7053a 0x144c28f4695840e) (w 0x1a6611a80e68d2f 0x14e22a9c5550aa5 0x136c28645398aaa 0x151e2ca854689b7))) (q (q (w 0x164428a469b8aa2 0x1a7608380088a2b 0xa4c181469f820a 0x16662cc84c88d43) (w 0x18ba330c3a50cc1 0x165428546a387ca 0x884352c51f0a17 0x15062c585408d4f)) (q (w 0x14fa354c37b09de 0x136c277453f8b2a 0x1ab603f80d88d57 0x17e2282c4e10a09) (w 0x15422fcc5ef072a 0x137c27846af8a7e 0x7bc269850689bf 0x149c13941ef89f2))))) (q (q (q (q (w 0x58426c84fc89a7 0x13c604183c689b3 0xe1a27ec3e70bfd 0x165429b45078686) (w 0x1ac62c885488a6f 0xc22359c2930611 0x10e430c46b58512 0x140c28646b78c3a)) (q (w 0x143616983c28a07 0x164a35cc2590bad 0x164e264826d0caa 0xe9419dc33b070d) (w 0x6140c484868cab 0xabc15a84868d77 0x15e626e85788d7b 0x15a235fc2f308e5))) (q (q (w 0xa5c18445698b2a 0x1b060e6826e8b2b 0x15f2361c3270795 0xa54184457d8b16) (w 0x58c0b382408d8b 0x9ac34b82488483 0x1b1e2c684ca8d2f 0x1b260b0800109ea)) (q (w 0x132e26684cb0001 0xc22266c2a7053d 0x133418346cb8036 0x67c30444cd8616) (w 0x184e1f486128d9b 0x18522f6c3e90bd9 0xfa430746cf87d2 0x5c4110460f87ca)))) (q (q (q (w 0x1b4e18d827a8da3 0x106a270c4e10a31 0x1374287451982e2 0x1b5616a830a89bb) (w 0x1b5e01d803d08bd 0x183236cc2d10615 0x96434b460d87ce 0x183236dc1e90d2f)) (q (w 0x1a9410f460d87d2 0x15ec2b646a584d6 0x87426e85608adb 0x67c22844dd8836) (w 0x15ae2c8856a8ac3 0x114a2bdc35f0695 0x138412346dd880a 0x1b860b8821c8dbf))) (q (q (w 0x1842371c3e50c49 0x163429d46e587d2 0x73c0e685b28a77 0x1ba621384c08dcf) (w 0x157a375c3410795 0xa4c185455f8b16 0x1bb61b1827a8b17 0x1bbe1788693070e)) (q (w 0x1204242818f0891 0x1bce14a838c8de3 0x1bd613d8363078d 0x140e11085030385) (w 0x12c237bc35d04f5 0x1be626084c70422 0xf2417886f70ddd 0xf418346ef8512)))))) (q (q (q (q (q (w 0x13140c984468df7 0x157420c46fd8982 0x1b1c293455d88fa 0x1b22293c2730002) (w 0xf0a363c1e303ce 0x9e41f046ff86b6 0xf418543df87be 0x1c061a0838687c3)) (q (w 0x1262346c6610d19 0xcf41e3870386d2 0x1c1e16883028e0b 0x64e26081930989) (w 0x1c261c682a9070d 0x582385c0530b4d 0xbac1e341ef83de 0x27c09c470d8796))) (q (q (w 0x1644276470f87e6 0x132433384ba8b23 0x1c4633483fc8ccf 0xedc389c6b10b2d) (w 0xa9c21147158992 0xf416d47178562 0xaa16dc3c70786 0x64438cc017055a)) (q (w 0x1c7621c84868e37 0x149a2a4c5910a91 0x1322194c32f0652 0x109c243432f8b36) (w 0x164613784bd038a 0x4e22cdc6630801 0xa4c1c6466381ea 0x1c8615d83068e3f)))) (q (q (q (w 0xb0c26b851d0a69 0x1aac10f42c38002 0x166e2cd81388e47 0x1aa605686a90271) (w 0x10f60ba843d0841 0x1322392c4f30cad 0x14b413945978b2e 0x13ce27981388a5b)) (q (w 0x167a2a1c5550a85 0x1324126872789c2 0x144629285108e53 0x1496264821f0b3e) (w 0x1cae1c2801b070d 0xfea396c1550e21 0x1444111472f8cd2 0x1cac14e83848e63))) (q (q (w 0x8de11b84c68e67 0xffa39ac31308f5 0x5341dc87378d36 0x2b409c47398206) (w 0x14ac2a785808e77 0x105239ec273094e 0x61c263473f8852 0x10823a0c4410842)) (q (w 0x126a3a1c44102ea 0x9ca3a2c4ad03e2 0xc4c39745298a52 0x108400e829a8e5f) (w 0xa5c2124747883e 0x107c33c84248e93 0x1d2e21c84c08cf3 0x11723a6c2d5060d))))) (q (q (q (q (w 0x9323a7c1970576 0x40c1dd47518206 0x9ce29582728ea7 0x12ca295c2cb0785) (w 0x1d5624c849f0416 0xc1a339c6730979 0x9ec3abc2c7062e 0x1d6e1d684c48eb3)) (q (w 0x13222a5c5550a95 0x2441b747278e4e 0x1c9e393824886df 0x116c22c803f05b1) (w 0x132438983b88ebb 0x1d7e14083008e27 0xe123b0c2810c95 0x10e424047638526))) (q (q (w 0x195605b86548ecb 0x166a32bc3f10cad 0x1354000459b87d6 0x135e26b800089ab) (w 0x2267c4cf0001 0x13d40b0400189a2 0x13d627b816089a3 0x58227bc4f902c1)) (q (w 0x167c264416189f6 0x13a62aa84e88993 0x14ba27cc58d0ab1 0x163c27a44fb8b1a) (w 0x133e2c284ce89eb 0x2294c5850a51 0x15d427b40018aea 0x13562a784d489ef)))) (q (q (q (w 0x135a139c54f04e5 0xfcc39d44d78a3a 0x14be15f875e8a3b 0x6dc0b18449090d) (w 0xc1a2a7c6f108e2 0x964135455585d6 0xd24044849a8ab3 0x10bc218866e8aeb)) (q (w 0x1636271851e8b0b 0x87a2c7c2c5060d 0xd74381459f8a22 0x126c1af849e8cdf) (w 0x121c0db84708e07 0x12ac3a5473b8902 0x1d9e2c6826e8ebf 0x156a3b4c0830691))) (q (q (w 0x148425e476b89ae 0x1634135452184de 0x1dbe0d984728edb 0xde23b8c45908be) (w 0x159421b47738142 0x9643b6456589ea 0x135c29982868eeb 0x1dc616887708eef)) (q (w 0xedc13e83270709 0x14de29b85470c96 0xe1a2a3c2bf0e29 0x3cc0a047158176) (w 0x1dee20184928ef3 0xe2c1c280830699 0x1dfe13b828f0efb 0xe2a3c0c0c10715))))))) (q (q (q (q (q (q (w 0x2ec1c5428f851e 0x1e1620587548f07 0x11623c3c0bb0281 0x15341ea47898816) (w 0xb2c22c43d58a52 0xbbc035452988d2 0x1bae08786ea8a9b 0x1e2e21282ab0841)) (q (w 0x102c3c482eb0eb9 0x1e3e14c838a8f1b 0xd2a045c08d0115 0xdda3c8c3c9010e) (w 0xc9c1bb47938502 0xf641eb827a8f2b 0x117c17b876e87b3 0x3243c7476f88b2))) (q (q (w 0x19a633483fe8f2f 0x108420f801d02f1 0x1d0426382270f33 0xc8424042278842) (w 0x11a422c479b88d2 0x1e7e221827a8f3b 0x1e861d383a304f5 0x117c236803b0351)) (q (w 0x10fc20f446d88b2 0x107c15487468f47 0xebc1d6827a8f4b 0x1d2c1b486f88f4f) (w 0xbc432647a98872 0x110c37c464d86c6 0x1e441e147ab84ee 0x9dc15886f88f23)))) (q (q (q (w 0x16642be848e8f5b 0x1ebe2138418891f 0x3ba3d8c2330989 0x6c40ee4027804e) (w 0x1ed618684868f67 0x1ec23c9c32d0f25 0xd1c24f47b1895a 0x89e20582268f6f)) (q (w 0x214112825103f5 0xbb41e14225840e 0xbc413d47b985ee 0x1ef602580688f77) (w 0xc1a2bac5750931 0xa4c20f47bf85a2 0x1f0e1ad86748f83 0x6a23e2c2c50f21))) (q (q (w 0xd7c13d47c78366 0x1dce1cb87728f93 0xf223e2c2790f89 0x4c14347cb87b2) (w 0x1f0a009c37906ee 0xb1c3ce428786c6 0x122e245821e8f3b 0xe1a20ac27d0829)) (q (w 0x12623e1c345018a 0x1f3e19c87cd8956 0x120232cc2c70cb1 0x10e435087d185da) (w 0xbb418347d3862e 0x1f5e16383028fab 0x1cea369c3170da5 0x1f6613d831b0886))))) (q (q (q (q (w 0x89a3edc345070d 0x62c24342278872 0x1f7e05686568fbb 0x1bda39dc7d10e75) (w 0xc5c2c742eb85d6 0x1d260bb87488b1f 0x1b523e8c35b0699 0x61421147e18526)) (q (w 0x107c15a86788fc7 0x110411e84c68fcb 0x1e8e14587a28883 0x9ea3f3c2590495) (w 0x11dc13747e985e6 0x162428f8401097a 0x16742cc84e30aa6 0x1fae196837888ef))) (q (q (w 0x5023c1c6610f05 0xcb41bb4105820a 0x1fbe270824a8fdb 0x12023f8c5110441) (w 0x13a3f9c27b05ee 0x3e41dc404f85de 0x1fde04180088feb 0xa541c547f98032)) (q (w 0x1ff6205845e8ff7 0x1ffe185831905b9 0x1bcc14a83c10615 0x19f61ad867c8783) (w 0x1bcc14a88018716 0x201618f83069007 0x201e0e381c909a1 0x9aa173c2e708cd)))) (q (q (q (w 0x7240b0480984aa 0x654263480b838e 0x126238dc7190e36 0x102c406c36506b6) (w 0x20461ad8348901f 0xb0a409c2f308b9 0xd6c3b442c38066 0x205617482dc8ed3)) (q (w 0x1ac037818d0e31 0x73c21485208e33 0x12f433684188a43 0xad413d466d8852) (w 0x7cc256849a902f 0x2066145827a83e7 0x1b4240dc3eb0bd1 0x5442e2481d8a22))) (q (q (w 0x207e14a830482a3 0x208606280cd0011 0xc2a411c31b0605 0x20400448258512) (w 0xf241ae87ba904f 0x82c0fd47bb8796 0xc22414c49f0932 0x20ae1858815902a)) (q (w 0x1a9e12c86a704d5 0xe341c382a90539 0x20be1a0849e905b 0xd0424c820b093d) (w 0x20ce0d586c89063 0xd0441881fb093d 0x1bd638686f49063 0x20d606480c30011)))))) (q (q (q (q (q (w 0x107c212818902f1 0xa4c400871e906f 0x20ee30b860f1073 0x202c0f3816f09a9) (w 0x9bc404821f0442 0x114c2b785230a22 0xaec16a8627033e 0xb4185840302aa)) (q (w 0x2ec41a88370b7e 0x180441d80990192 0xa4c13182610be2 0x15be30b860f1036) (w 0x734314831f0b59 0x20041c6483b839e 0x147c28582210132 0x1e0c2df815504de))) (q (q (w 0xc2c18482e91076 0x1e0e13185f102e2 0x1f5634087d50de1 0x73c29083f50ab9) (w 0x18b43ea86290852 0x5c433083a50756 0xe3c144829504fa 0x78c21886c887eb)) (q (w 0x6640ce800f00f6 0x70c110821d0832 0x147c280850b0ca6 0x1c2290c17104de) (w 0x121c2d68449032a 0x7140e6883b0893 0x18b433686290a42 0xbbc38c452182e2)))) (q (q (q (w 0x73441d85ad060e 0x100c24f862a85df 0x87420d81e103d2 0x9bc28f850b0ca6) (w 0x55429087a105de 0xe3c1bf83f50b7e 0x17c40b882610c02 0x1e0c144827d04c6)) (q (w 0xfd63b5840885df 0x674007807b03d2 0x88410e841b033e 0x140428586530386) (w 0x14060b8826f0a3e 0x1c6c13d86550011 0x1bc03882ed0072 0x18a42d68307090a))) (q (q (w 0x7140e781cd1076 0xa2414a827d0a02 0x148608381408a17 0x1c540a080870d39) (w 0x54c2df85cd0176 0x1124314455d82aa 0x7140e781cd1076 0xa2413e850b0a02)) (q (w 0x1e0c14a82ef0aba 0x98c13085f10c02 0x1b8c30b860f1036 0xd6c1c542ef8ade) (w 0xbba224c2950de6 0x100c22942ef87ca 0x142e0f486a48a03 0x92c405819d09a9))))) (q (q (q (q (w 0x78c29184e104d2 0x106c26e856303ce 0x1f1c22c44dd82e2 0x1c2437a455d88be) (w 0xa4c2124563870e 0xb143dd83028adf 0x54c36d45f184ea 0xa6426e86e48c1f)) (q (w 0x20c41c6840304fa 0x2c36d86130682 0x17240a982590bda 0xfa400483c10bfa) (w 0x424079826104c6 0x206c17781410226 0x5b413e841a8783 0x58418584030c32))) (q (q (w 0x1354168845f0816 0x67c0cc819d0c36 0x144c329824b032e 0x187c0f181e70a3e) (w 0x96436d869704d6 0x13f42e5800b02a6 0xf0430680090bde 0x98407981090226)) (q (w 0xbbc40d814104c6 0x15a4280424b87ce 0x9ac30c851f084a 0x67c353825902e2) (w 0x53c40d826109fa 0xc2c168861b0576 0xf061f3860d05de 0x186437381710a05)))) (q (q (q (w 0x106e18e87170636 0x4a430f82530a15 0x9ec1e38361067a 0x186c0cf841b07b2) (w 0x17c427e82d102aa 0x42413083090616 0x6c2de83c10b96 0xbbc40d80b90032)) (q (w 0x4a61f3860d0132 0xc2c18382a70f75 0x106e16981130783 0x2406381290bdd) (w 0xbbc40d860d0836 0x22063c24b07ce 0x31c30a80c90836 0xfa4177881b0496))) (q (q (w 0x5040618622818f 0xbbc40d80c70222 0xa4c41b40c787ce 0x31c09d881a8253) (w 0x31c09e881a8277 0x18c26784e4818f 0xc2a125c00f00c7 0x22177c3070dde)) (q (w 0xbbc1a1841b85a6 0x31e06385631006 0x872177c5050385 0x31c35144cf83d2) (w 0xaac1c540c78276 0x31c367413b856a 0x4441a18562818f 0xc00380d489bb)))))))) (q (q (q (q (q (q (q (w 0x31c1f3862289cb 0x13f61ae834a818f 0xa7a280c4390841 0xaa414f42ab8556) (w 0x142e22184808a07 0x144e34a88170985 0x58c0c5848708e5 0x19ec15a84c3047e)) (q (w 0x116c22f87a704f6 0x224289824f03e6 0x7ce406849b0932 0x144e22d82ed08bd) (w 0x1d3441b837f0535 0x11a422381a90006 0x59c0b2827505e6 0x224289824f03f6))) (q (q (w 0x116416781a8888f 0x1a540b384c3088e 0x7cc289824f03f6 0x7ce24d84990112) (w 0x93e02a80610b49 0x93c2ee80530b55 0x116a036c06d049f 0x14742f1444788d6)) (q (w 0x8722b4c5f70d6e 0x15a62fb85690d56 0x874287857908f1 0x5ac2b484798bf6) (w 0xa5c1848425061a 0x109c0f082d50012 0xa6c41b450f8826 0x174a2b4c2d90006)))) (q (q (q (w 0x11e431485e301ee 0xc3421381e10a1e 0xa5c212816b0612 0x3a40a182d50012) (w 0xa5c21287f9002a 0x4b42b482d50012 0xd841308251047e 0x9ec3e7866f067a)) (q (w 0x117c28984470dfa 0x116c0dd81b908c2 0x81c0b486950346 0x7cc2608193098a) (w 0x6e624d84990112 0x15d43b8826100d9 0x126c24c80890d2a 0x1cc35a824e80db))) (q (q (w 0x98409d823f01ca 0xac403682b10572 0x6dc0dc82770572 0x111c289845b0376) (w 0x81c0b486950346 0x7cc2608193098a 0x1b624d84990112 0x1a42039c6df0991)) (q (w 0x11c2072c49b0e06 0x120c243813b85e6 0x6e620584248347 0xd220f9c40b0841) (w 0xf4c2eb420786ba 0x17541d085b6849f 0x18b41d085be84a3 0x11e61e985c6888f))))) (q (q (q (q (w 0x20b2180c2bf0601 0x93c317450f868a 0x12942c28638849f 0x15d620285f28ad3) (w 0x5a22c2c31307fd 0x172e0ec85bf83b6 0x462241c4390905 0x11143ee4119807a)) (q (w 0x17be15f83ba8bdb 0x113a191c32304f5 0x55c2d245f1833e 0xad4154865c8be7) (w 0x183601f81a8856b 0x12f2309c2d70011 0x1b229fc53f0b0e 0x129a30bc49b03e2))) (q (q (w 0x5543b346198b06 0x1014338832e8c37 0x18a6158844a8c3f 0x17061ca83970b81) (w 0x7f22dec3a10b79 0x125e10584970112 0x16f62e085bd0c41 0x17ca0d1c4450345)) (q (w 0xba440945c1829a 0x18861c087688be7 0x1d4a027c039009d 0xc6c28543f187e2) (w 0x18ae1f687ea8a17 0x1e4a297c3ef0a5d 0xfac2ce465387de 0x68e0b181a28cdb)))) (q (q (q (w 0x35a251c4a30ad1 0x1dca069c0d3000a 0xfb43f640d787ce 0xfb61f4858487cf) (w 0x151a1f4c3e90e5d 0x12cc24d454787de 0xf341e344b38e06 0x161620284168ad3)) (q (w 0xc5630a83150b69 0x1854338c2810c71 0x1a4614e838a8cf7 0x1a5e210878b0895) (w 0x1a7631c84290c8d 0x1162351c04b00dd 0xca222dc45b0c1a 0x854261432984fe))) (q (q (w 0xc16a84cc842b 0x1a9615c802a8c1b 0x146a258c35f0961 0x10a425c451b89ee) (w 0x1aae1a0872a8d4f 0xe1c1c682a90dd9 0xac415784c68d6f 0x15a619385688563)) (q (w 0x1732367c1e9043d 0x10e43cc46db81ea 0x1b6e08186da8dbf 0x17d2371c6f70e55) (w 0x1c42372c5eb033e 0x1bbe06385bb0742 0x1bd607c81030b89 0x17fa37bc0f70b8d)))))) (q (q (q (q (q (w 0x1c6e2dd85db013e 0x5c4177c2ef0991 0x1d4e18f84868e5f 0x8822b1c3410ac5) (w 0xc44194769815a 0x209c1c3476b8386 0x1e0e0f382228ee7 0x77a05fc0bf0011)) (q (w 0x1c0fd418b8316 0x1ac0c681de8f17 0x6dc037479380de 0x10c09241bb8376) (w 0x1f3e22a83068f8f 0xc1a3eac2d30ff1 0x3fc26547dd85a6 0x1fae21c84c281ff))) (q (q (w 0x1db23f6c7ef0991 0x11721f5c3eb029a 0xd223f7c4690596 0x1efa400c49f0e06) (w 0x31c264480b85e6 0x9b440bc5231027 0x2a605484ca84db 0x1fd23b6c0c70ed9)) (q (w 0xd54254481b87a6 0x209e06385968953 0x1d92419c3d30cd1 0x9ea41dc4690642) (w 0x1af624286bd05ee 0x3fa41ec16d0439 0x28c05440fb81f6 0x1ce0cf80728153)))) (q (q (q (w 0x124a07fc0990441 0x101c248c4910952 0x134426c84f90b06 0x17402b84d4880f) (w 0x13641ab86188953 0x1af61b186bc89f3 0x20fe22f803b0781 0x1172420c2d10aba)) (q (w 0x1e7a421c1b1036e 0x11be242848708de 0x11bc191c3210645 0x211605a800888df) (w 0x73c423c0c70ecd 0x12f41ab84a69093 0xb8c23343578972 0x119e0e7876685c7))) (q (q (w 0x164a25cc2a90845 0xebc2634593839e 0x114a1d7c239087e 0x1d9e20285970ad6) (w 0x15823dbc1f70f6d 0x14c2f44561857e 0x213603086149097 0x14720e9c1d304dd)) (q (w 0x96a391c0ad0e46 0xa0428c425b8a36 0x213e02985b48a37 0xc7c22281db090d) (w 0x185403085e890a3 0x1ed621387b490a7 0x176a39ac1cf0e69 0x131a42ac5fd00c2))))) (q (q (q (q (w 0x76435148578872 0xb7e16f83ba8d47 0xf442cb86690d62 0x216e18f86a290b3) (w 0x39a42ec02900d5 0x1b3431e408f811e 0x9e11a80268c7b 0x1c9a11ac04300d5)) (q (w 0x55c2d146cd83d2 0x12b4262472782a6 0xe5425e485f8476 0x15602a85b490c3) (w 0x24407548638c2a 0x54c2e44865875a 0x7a419684928b93 0x126c044869490cf))) (q (q (w 0x216429640898932 0x17409a813709ae 0xca41bd486980ae 0x10bc25e432986f2) (w 0x1c4426b83cf0a5a 0x15c1948135014a 0x138c2c3839500ba 0xb7a194c5990a82)) (q (w 0xf4438883fb0266 0x165c2a886b10652 0x1d42099c39509c6 0x6c40b442df833e) (w 0x51c2e341b1831e 0xfee0b885848653 0x18223a8c0610bbd 0x1a9e30186070d4e)))) (q (q (q (w 0x52e0a3814b0b45 0x18ea2d1c1790d2d 0xe2231dc607033e 0x5442d24389871e) (w 0x51c331414b8296 0x169642585b482a3 0x212e0a681550b71 0x5260a481470b6d)) (q (w 0x5242dc814f0b89 0x53e1d086088293 0x16de3fe81b30f11 0x21ae2e183a10c8d) (w 0x2520a7c14f0b75 0x496092812b06d6 0x21b630581030c5d 0x5460a7815104a1))) (q (q (w 0xf6a437c7e50715 0x40c2d4487185e2 0x21ce09c80530b5a 0x21ba1e2c10f0789) (w 0x67c31f486f8526 0x1f5435048758c16 0x19e431487630efe 0x1a5c14987c10fca)) (q (w 0x1a5e149838a8cf3 0x19ca3bfc1a708bd 0xaa41d947d5884e 0x19ca1d9c387071a) (w 0x11e430044298852 0x5ee00e817a88f3 0x198e33186570b99 0x1f962dd83970bfd))))))) (q (q (q (q (q (q (w 0x182243bc03d0999 0x44c2b146ef8dde 0x1bc159802a90f3 0x654352487b80d2) (w 0xc061f78300832b 0x1aa21f2c3e51035 0xfbc2f743f387e6 0x17be15787ac87df)) (q (w 0x5a2237c1d908dd 0x1a7433941b38366 0x17fe1ca85fe8d4b 0x188a352c6a50c85) (w 0x14cc14246a9872a 0x14ce3a88610850b 0x15bc43781890cf1 0xd041e141898f82))) (q (q (w 0x1d460cf87288cf3 0x187632083950c39 0xeca2ffc5ff0c11 0x7dc062849d06ca) (w 0x141a1b2c3450f86 0x73c0e143b3818a 0x141e0aa85ba8387 0x212a3d6c3cd0e21)) (q (w 0xda424e481b84c6 0x1adc1f1822b10df 0x21f601f83068457 0xfe40e7869d08f9) (w 0x190c271857708ce 0x43c3e543f98d4a 0xc1618e83048f97 0xc76046815d01cd)))) (q (q (q (w 0xe3c1ca83870c45 0x3040a885b890ff 0x195c22341518132 0x26406085b9029e) (w 0x54c0a685c4829f 0x17160a685de8b73 0xfaa42ec15d10b9 0x119c32043eb84b2)) (q (w 0x98c2f3446787f2 0xfe61fc8467029a 0x1a42233c58d0d81 0x16361a6827706b6) (w 0x2ac052827f0a4d 0x9aa13fc62b07ce 0x1914251826f035a 0x19cc333851f07a2))) (q (q (w 0x1792251c4e30e22 0x9fc2ee45e58266 0x9f418485330ca6 0x179431a427f87ce) (w 0xf44186826304fe 0xe54388866b079e 0x16742a1802d0c46 0x16642c4859084ff)) (q (w 0x19ac18684e30a3e 0x53a2c8c3f90a67 0xc7c2d2414f8196 0xa742a7c54f0bbb) (w 0xd34131827704f2 0xe840a7887f0716 0x137c13f8591071e 0x97c1fc80070b3a))))) (q (q (q (q (w 0x191433d83e684ff 0x19ac2a1830d0e9a 0xa7631183950b3a 0x1d322c6c58d1059) (w 0x53c2c682630bba 0x167426f85330742 0x9fc14e800707f2 0x4cc2f4427f84be)) (q (w 0x18fc16f85e88267 0x1c9403d8868853b 0x1324270829d0bd2 0xe641ce829d8c16) (w 0xb7e12f82630b22 0x2132099c2630265 0xc34264c5e90e9a 0x1322299c2630cd6))) (q (q (w 0xe2c19c868104c6 0xe84354814f10fe 0x167426f8533071e 0x97c13f82df07f2) (w 0x4ce099863884ff 0xf9c13e83090cf5 0x19ac2a1830d0c8a 0x17a2264c3950b3a)) (q (w 0xaec1de860b0206 0x21fc19382630aba 0x167426f854b029e 0xe8420784c90c46) (w 0xb7c12f827f0946 0x4ce09986228993 0xea423483170de1 0x3141b2882d0cc2)))) (q (q (q (w 0x2409983450f86 0x9fc1fc82df0992 0x98c42941338c5e 0x21d43b3863e84ff) (w 0xf2415d86390c8a 0x4cc12f8711079a 0xb4433d837685bf 0xf341e383c9064e)) (q (w 0x188c2ce87110a86 0xf241a1861286cb 0xb7c1b287ad078e 0x12dc20a42df8266) (w 0x1014060848f0716 0x18e4322863f0b86 0x157c1c783cb064e 0x1b7431f40c18b32))) (q (q (w 0xaec31c864510ea 0xe842cb856b0182 0xf2a060c3950c46 0xe5431183b30c26) (w 0x217418a4365871e 0x9ec334830d0b86 0xdc1e683e30782 0xe842ae845f0792)) (q (w 0xcdc00482d70a52 0x188c1d980c106ca 0x103c16f838f072a 0xde1fc813304be) (w 0x3b2060c6d30611 0x188a156c2a9055a 0x106c33d42df8ce2 0xe542ce854306ee)))))) (q (q (q (q (q (w 0xc9c1a383410c46 0x4cc01b83c70792 0x10341eb8754862b 0xe1c1b280cb02a2) (w 0xe8426f86230682 0x1c442ce838f072a 0xf34099803704be 0x1b4c1814037862a)) (q (w 0x21fc0a786228197 0x18ba0a8c3950742 0x98c2a743158946 0x53c13b82790b1a) (w 0x5443118087069a 0x137c18a83950742 0xdc1fc825f0b3a 0x45408b8008829f))) (q (q (w 0x1ae443a87ec822b 0x3cc08781518c16 0x240858150862b 0x45608a80f3062a) (w 0x53a0a8c3150011 0x9aa08ac037022a 0x138c305851f0d72 0x103c36b80090216)) (q (w 0xdc08a825f0266 0x53e156829e822b 0xa7e0428087093d 0x97c31782630539) (w 0xa762c8839d0732 0xdc14e825f02a1 0xdc08a840d053e 0xf0c16f879482a3)))) (q (q (q (w 0x1c442a083cd0c2a 0x183431183950b32 0xd0411583c2853b 0x43c22e8469053a) (w 0xdc004803d0076 0x4cc08a815107f2 0x21fc25086668267 0x21403f8087093a)) (q (w 0xde08a80370266 0x4560ab81550b41 0x98c099c14d0bd1 0xc7c3a64037806e) (w 0x8ae33783da82a3 0x1f7214ec0370c8d 0xd1424f42ad863e 0xb341e142df83ee))) (q (q (w 0xc561b080e8859b 0xd9613c82ed0f21 0xf0a166c2cd05b5 0x104216dc2db05ae) (w 0x79410e43a18fc2 0xea606187da83cb 0x68a1d9c4390f49 0x1b7c21c8421030a)) (q (w 0x68e16e830a830b 0xfe6399840b1051 0x3a4077820f012d 0x18541f7862e841f) (w 0x50c1ff43ef8c7e 0x55c2d54415818e 0x123e0a685e08843 0x1c42251c1450b99))))) (q (q (q (q (w 0x6ec23844b7818e 0xf6a238c48505ee 0x1f1a264c27504ee 0x2409f81fb0412) (w 0xdac1b48387093a 0xbc41ed86e306ba 0xea426483df08e2 0x12b43a5420984c6)) (q (w 0xfe61d483f888e3 0x14ce0cb81c50e5d 0x186c19387150b85 0x56410481c50a8e) (w 0xf7c1e6863f10c6 0x31c30a82430c5e 0x121429986388413 0xbc417b878d08ba))) (q (q (w 0xfe41ae82eb07b6 0x90c10482630bf6 0x8aa104c0c70992 0x8ae3c6840b05ee) (w 0xbae35882ff07e1 0x19a217fc0c70ea1 0x17a4317859705d6 0x111411b42eb818e)) (q (w 0xf340a682ea846f 0x82610485e90c2a 0xfc2175c0c70cd1 0xfe6063814d0e6e) (w 0x16d42ab81d70cb5 0x17a40a18159082a 0xc4c31f82bf07f2 0x14da0ebc62f0c2a)))) (q (q (q (w 0x2ec2e14415818e 0xfb4299c1550282 0x41c0eb84150aa2 0x17a41d487970012) (w 0xc4c31f82bf07f2 0x18541e683df0456 0x75e10486430c5e 0xee42e180f30f0d)) (q (w 0x19a4358814302aa 0x8ae06383cd0b2e 0xc9c11587390bd1 0xf3426487330626) (w 0x82432186150c5e 0x12020ebc0c703ae 0x82606386470faa 0x185410483e90c85))) (q (q (w 0xbdc326838f079a 0x8260eb836307b6 0xf341d5872d0b85 0x31c0eb8209071e) (w 0x826148868c83af 0x1732115c0c709c5 0x20424f429182a6 0x9a21d4c3871052)) (q (w 0x5c42d343db839e 0xd7443743df8b5e 0xfe6130885287db 0x182a20ac2610265) (w 0x17da0ebc1d707f2 0x1c4a1fcc63302e2 0x31c09c44c9818e 0xdde06383768273))))))))) (q (q (q (q (q (q (q (q (w 0xff2200c0c70801 0x31c1dd43fd818e 0xee606383b88777 0xffa1dbc0c7076d) (w 0x31c1bd43ff818e 0xdf6063837c86f7 0xef21bcc0c706f1 0x31c29243bd818e)) (q (w 0x1496063866689c7 0x167229bc0c70b31 0x31c1974547818e 0x153e0638728865f) (w 0x4a279c0c709e5 0x31c3354013818e 0x163606387f48aaf 0x186a2c8c0c70c3d))) (q (q (w 0x31c0394597818e 0x1666063883280e7 0xbba2cec0c70ecd 0x31c42c42ef818e) (w 0x177606387ec8b57 0x1b322c9c0c70b25 0x31c21445e5818e 0x179e06386a48853)) (q (w 0x21ca309c0c70cc5 0x31c339461b818e 0xde06380368c3f 0x11da233c0c708cd) (w 0x31c3924477818e 0x190606387748c6b 0xc1a063c0c70539 0x210c242429d8e76)))) (q (q (q (w 0x195c37b465388d6 0xb1435046578272 0x215c10884b08cb7 0x10c09344b18e96) (w 0xe6c1cf852c8cc7 0x846108823e8737 0x1fea19dc0c50675 0x110c3e4439f819a)) (q (w 0x125a333c4c7098a 0x125e262822f04be 0xc3e18783d107fd 0x19a6001800701a1) (w 0x1c72335c3430e3d 0x120a0dbc765036e 0x1dc09c466f88d6 0x1aa03bc09b01ba))) (q (q (w 0x194097409b8242 0x10c083812680cb 0x4e60b2844a8243 0xdec1be83910669) (w 0xabc1548706866b 0xabe19684c88553 0xef21bdc54307cd 0x15241de444b865a)) (q (w 0x152628587588993 0x131a338c1e90c0d 0x21f402045ed8bda 0x19ce21c87468083) (w 0x1802221c443090d 0x1d72243c6130cae 0xbaa309c45905d2 0x15e41974657861a))))) (q (q (q (q (w 0xdf62a1837c8af3 0x1a6233dc31f0909 0x852011c023017a 0x10742604215841a) (w 0x5940b381de8d03 0x130410884c683bf 0xcbe2b6832e8423 0x20622b6c1bf0441)) (q (w 0x1a0c1838309058a 0x7be0ff81ee8d23 0xeea189c3130801 0x60c2b2469987a6) (w 0x1a8629c85468acb 0x211a352c30d0aad 0x157c29b46cd838a 0x1b7e129876c8dbb))) (q (q (w 0x149a20bc6dd082d 0xfc403e83510066 0x3c2a585ab0b1a 0xa8c07a84f30a8e) (w 0x14b2151c2eb096e 0x14ba1a8c3910726 0x3e434c43918d42 0x6b410186c887e3)) (q (w 0x1dc06e8181001a 0xf1a006c0df04de 0x156203bc3c30232 0x3413540dd828a) (w 0x37e1978452801b 0x153a08cc7311025 0x11a42a4418183d2 0x9be12a81608407)))) (q (q (q (w 0x5fc10e824504d5 0x114e168883e865f 0x13c2174c2e90a99 0x9407644f180fe) (w 0x82613a8208804b 0x1bb2293c0bd1089 0x39e07380eb056e 0x19204dc11d0135)) (q (w 0x193435e406580ce 0x3ae1cb85a080cf 0x150425b856906f1 0xd7c1a6411d8a6e) (w 0x14be0e78642872f 0xe5e3e883970989 0x16e42e0810d0cc5 0xe842b745498286))) (q (q (w 0xc022887a8743 0x1fac1d6823e808b 0x59c23784ab0ebe 0x9e40d1454d82c6) (w 0x8cc25687ea8347 0x15a600188768467 0x9ec2c6c67f0615 0x5ee0bd83088b43)) (q (w 0x9611c87a70049 0xff233fc6830611 0xe542004699872a 0x1b8e06688028d7b) (w 0xd92090c1590241 0x143416642f785ee 0xb6e28682da859b 0x1902022c1630089)))))) (q (q (q (q (q (w 0x12d401b436582a6 0x9605e8024806f 0x4ea286c4b50bcd 0x4ee241871d0a9a) (w 0x222a6c1c70ac9 0x158c1c681110532 0xc1a088c34110f2 0x1d722f3c64f0fd2)) (q (w 0x6c4240464188e6 0x144c2348613090a 0x12063c581a88363 0x7e61a281f9093d) (w 0x182a151c3d30545 0xbc42aa44858d72 0xf2427e83ca8aab 0x11640d9845e8797))) (q (q (w 0x117e16987ca8367 0xde227ec2630b81 0x7a432246138b7a 0x19343f9424d849a) (w 0xb5c37546b986c6 0x102c3a081b28dd7 0x185e25686168ddb 0x56e010815b01d1)) (q (w 0x302378c6e704d9 0x1aac31146f78512 0x1ea2355c38f072a 0x171a383c4390d72) (w 0x1b6c30080f70dea 0x1b6e0cf85dc81ef 0x5162f181450ba5 0x177223dc1cf08f5)))) (q (q (q (w 0x143a07cc0f904b2 0x12243d54259800a 0x174e05387828a1f 0x1bd624182f30e39) (w 0x110a101c2790405 0x1312221c27b0da6 0xcf4143849d044a 0xc6c36987bb0956)) (q (w 0x102c14f422585a2 0xce41d283868637 0x1c0c40687728e23 0x14a40d847138672) (w 0x22604484c48363 0x155a2bac5750be9 0x67c343471d872a 0xa1c154827a8e4b))) (q (q (w 0x203c15a827a850f 0x254109812a8553 0x18d204ac0070086 0x40c1de409f813e) (w 0x15e423e4213865a 0xd6e1ad80e8856b 0x211a23ec28d0cbd 0x40c2a745798dce)) (q (w 0x197e43a862f0bd2 0xb1416387298c16 0x97c0f08263060e 0x1cb605e8239045e) (w 0xc6413185c10d49 0x1572396c38f0e5a 0x784394472f858e 0xad43034731858a))))) (q (q (q (q (w 0xc6436986e70cbe 0x1cc418383c3061a 0x125c21384950e5e 0x98c39684c7098a) (w 0x2f411781e10006 0xad613c825f0472 0xc1a18cc25f0e51 0x6a418c82c70be6)) (q (w 0xad40fe87c502ce 0x7840018263000a 0x97c11c80bd045e 0x12ac23e827a856b) (w 0x131c262820b03fa 0x8bc00282b50f4e 0x7f612f8239017a 0xae4012812301dd))) (q (q (w 0x8e405e827b07c6 0x131c26283690f4e 0x8e40fe85550f4e 0x13141b6827a804b) (w 0x16343d380ed0562 0x5dc11c80bd02f6 0x9400a801d02e6 0x201c07d870e802b)) (q (w 0x9612a85e90b86 0x1c6c2ed80570019 0x204c29185bb0fca 0x2c3b68847004a) (w 0x137c27480150c46 0x1c3a006c25f0a8e 0x962e185e910da 0x98c00a881b0019)))) (q (q (q (w 0x17a404f85c2801b 0x1b8c00640158c5e 0x1a0c174881e801b 0x50c01082950d1a) (w 0x23a04fc0bd0892 0xd8c032408f8462 0x1ac341809101d2 0x12e3de804b036a)) (q (w 0x7c048828d0761 0x5a40b98023004e 0x98c2dc808f0096 0x50c27e8021013e) (w 0xd6a011c0bd001a 0x334379402786c2 0x8e011881a8097 0x1bec16480470081))) (q (q (w 0x11e18f86ca8083 0x24641b83831051 0x1cca04fc4450bd9 0x2f613b83a30672) (w 0x502066c1590a41 0xa4c2d040e982b2 0x3ee34d83b681db 0x48e3b1833901d9)) (q (w 0xea20b9c6810709 0xe320bdc385083a 0x126424e841d0102 0x5ec20e81f883fb) (w 0x5ee0fe84bf070a 0x14b20fec1f11001 0x12dc2ab83cf0622 0x151c2a9830f0736))))))) (q (q (q (q (q (q (w 0x8c60e488468417 0x3f4279807d0779 0x159203ec5470a96 0xa2c411428d854a) (w 0x63e0c787e28527 0xc0214ac2770ded 0x6e432242b18d42 0x177413382ee8373)) (q (w 0xf3c1e884d2856b 0xb1e04c86d08573 0x252180c0950241 0x256083812106ce) (w 0x25218cc1e909c5 0x1ad413d40958c9a 0x20bc322435b8d06 0xe8e24f864486db))) (q (q (w 0xe8a123c6c7048d 0xea61938403091a 0x19121d8c43f0971 0x514136425984b2) (w 0x5a20a2c6070d16 0xf12222c1b708e2 0x4621e2c2d307b2 0x4660c081e90382)) (q (w 0x1912224c40b0c2d 0x7c432243418682 0x7d60fa864483e3 0x1912238c4ad0c89) (w 0x1274322447d8936 0x102e2058644891b 0xd32208c4890821 0xce4322434d8912)))) (q (q (q (w 0xcf619e86448673 0xd2a19fc33f0c89 0x12241a7434b8912 0xd1e1a38644869f) (w 0x19121a2c3450c89 0x7dc32244958956 0x125e244857a83ef 0x1be2207c489081d)) (q (w 0x1c1432244998912 0x12763aa86448937 0x1df224fc7850c89 0x197432244ab8912) (w 0x12e63818644895b 0x1912262c4890f51 0x1e243224227844e 0x13f6324864489d3))) (q (q (w 0x17ba290c4890f21 0x1ec4322452d8912 0x15ee41886448aab 0x1912036c06d0c89) (w 0x12cc32240e581ca 0x168641486448967 0x19122b1c5630c89 0x200432245bb8e8a)) (q (w 0x17be3fe86448bdb 0x6222dbc5b70c89 0xb7c32241898912 0x17ce3db864485bf) (w 0x191217bc48905ed 0x75c322429f853e 0x192633c864483af 0x1912258c4890961))))) (q (q (q (q (w 0x8cc32241f383e6 0x4ee09d86448467 0x1f421cbc489072d 0x12241d0465d8912) (w 0x197e3e686448743 0x19121e5c4890795 0x185c32246798dda 0x936244824c8c2f)) (q (w 0x1912340c6ab0c89 0x894322468d8dd6 0x7e60fc8644844b 0x1912244c4890e0d) (w 0x44432241fd83fa 0xc6e18d86448223 0x1912154c2a90c89 0x48c32240918122))) (q (q (w 0x1a6e38986448247 0x1912350c7010c89 0x22432246ab8e22 0x2f605e86448113) (w 0x19120bdc17b0c89 0x111432243ed87da 0x1ad642f8644888b 0x181a224c4490c89)) (q (w 0x10342dd46458d16 0xf942ea42338466 0x180c1fd85ea87cb 0x5542e1468b8c0a) (w 0x1b9e0f482fe8da3 0x14da375c6ff0a41 0x112a315c62b0a82 0xae426581010066)))) (q (q (q (w 0x2ac2ab84b70542 0x151c2a5862b014a 0x2ae40b82688067 0x39e13c836b01cd) (w 0x4060da826104b9 0x1a403583230315 0x6d60f0848c8317 0x171a134c2cb0c91)) (q (w 0xf34175436b82a6 0xf961f2862c8897 0x10a22a9c55307fd 0x144440945c7872a) (w 0x1bb613185fa8c5b 0x1ac38c82b70709 0x173e0a985ce870b 0xdb414f80810ac5))) (q (q (w 0x12840da40818af6 0xe6e26b839a836b 0x5a22bdc32d0025 0x1abc20046f38476) (w 0x1bde19680d68d5f 0x143a1bec37d0a8d 0xde21d9c6730766 0x3ec1ff453f8a7e)) (q (w 0xa5434280ca81f7 0x186c08184c88197 0x97c14ac5ad0b52 0x14c15d800905a6) (w 0x1c5c09144c9864e 0x170426443a18742 0x17a41c0839f0616 0x31a264c0990106)))))) (q (q (q (q (q (w 0xce411683970742 0xe7c04183090d06 0xb4c26482290702 0xe041cf80090616) (w 0x150430940c78106 0x34400686230a6e 0x31c04183270132 0xcf413d40d18a4e)) (q (w 0x1b2c2c684110e2e 0x49a114c4250db2 0x50c2e0804307c2 0xf4093422d8b72) (w 0xd8411641278072 0x8b634782070692 0x18042e6819f0fcd 0x145435883bd0c4e))) (q (q (w 0xe5e24380f709da 0x49c0ae80530529 0x26415d82d5072e 0x17a4334822d064e) (w 0x97c1a48361040e 0xc2c04180c701a2 0x198a063c0d10d1e 0xdf431140d182ba)) (q (w 0xe0c13e8099064e 0x16c2063c0c7045b 0xa562d385af07f6 0x17642f083fb0bbd) (w 0x157c374829500a6 0x125c06987a70a6e 0x36400d858d0db2 0x1bf214ac0c70106)))) (q (q (q (w 0x125c13b8295063e 0x34c3d386cb0696 0x20c06c801b0b1a 0x17042bc40d3818e) (w 0x34c19e86830da6 0x31c04180d90d96 0xa56354864681a7 0xde21cbc6af06f1)) (q (w 0x34c2a38543052a 0x8a431183270132 0x20c06c801b0032 0xaec07d40d3818e) (w 0x6c365830b061a 0x191c14a853e81f7 0x190c31180990d3a 0xc2c16e81b90dfa))) (q (q (w 0x6c00c8003064e 0xd7c13c8277069e 0x169440880470692 0x31c04180d901a6) (w 0x34e16a8008808f 0x3660238083017d 0x155c1e8839b0b85 0x3ec279807d005e)) (q (w 0x18bc18680990016 0xaec36283270bd2 0x31c06c80cf0616 0x36602383830106) (w 0x11c06c80bf1095 0x11c1c186d50106 0x2fe02383830db2 0x204a06cc677008d))))) (q (q (q (q (w 0x3ee328870b103a 0xb4c3fc856f0132 0x31c05f841101b2 0xe0c33f80470682) (w 0x3662f48047066e 0xb1a1cdc3831055 0x17642ef88130a22 0x1c5c07642c7818e)) (q (w 0x3b61c183090ff2 0xe840b587f11025 0x176404c833901da 0xe0c1c08309018e) (w 0x4a2076c047058e 0x3b4208856f0032 0x2fc02380c7058e 0x64094817c81db))) (q (q (w 0x11c05f8411018e 0x186c068848682fb 0xfee093830a858f 0x128c1dc811908f1) (w 0x50c2fd83fb01ee 0x137c2a583e1058e 0x26400180cf0a8e 0xd8404180ed064e)) (q (w 0xe041c184ab06ba 0x3de063804701b2 0xe041c181a30955 0x3dc05f81a3808e) (w 0x3640d140f781b2 0xedc31741a3817e 0xaec2a3854b049e 0xf7c11042c78616)))) (q (q (q (w 0x14c16380d10e16 0x14442a484f301e6 0x68c00180cf1026 0xd740be856f01ee) (w 0x264255841106c2 0xe040638083064e 0x2fc02380d90706 0x34442740f781da)) (q (w 0xc06780ed021a 0x5e2068c083018e 0xe8415980f1030e 0x57c18480030246) (w 0x264068867f01f6 0x3dc19c80ed0702 0xc06780470706 0x108a068c083018e))) (q (q (w 0xc2435a81790c52 0x25c33f816501f6 0x25e19c80cb0006 0xc2a078c2530de1) (w 0x3c40958049009e 0x12608683390196 0x25c02486830469 0x26406880e101c6)) (q (w 0xce407683830702 0xc067804701ee 0xc22024c083018e 0x364024833910e2) (w 0x126023838301ee 0x186a027c6570611 0xce4341854709be 0x36404c80490612)))))))) (q (q (q (q (q (q (q (w 0x11c1c180f701da 0xce434185c08093 0xc24024804701ee 0xe6a024c0470706) (w 0x11c02480d9017e 0x4540758396808f 0x126193830d063e 0x81a04bc263008d)) (q (w 0xc3435740bf877e 0x3542de86cb06f2 0x20c19380990c46 0x4b412840c7812e) (w 0xffc129844707a6 0x147c2a8826b0802 0xb7401e80390456 0xc5c1b0835d066e))) (q (q (w 0xe0c184830d0da6 0x93c17540cb818e 0xf401c820d025a 0x199c0c982dd047e) (w 0xd841af835d066e 0xc2418686d3062e 0x32c04b83810706 0x1b2c23380488073)) (q (w 0xe4024c62301aa 0xe604b80830132 0x25c04180990091 0x11c01c82d5106a) (w 0x11c06487f68073 0x3fc34483f88093 0x32c42485f68197 0x8ac28f853709b6)))) (q (q (q (w 0xd6c2bc40cb812e 0x32c09484110672 0xb2402380c9012e 0x12601c804905aa) (w 0x6c00c82291029 0x20c04b80d509ca 0x1a0c2bc40cb8092 0x9dc37e40cf867a)) (q (w 0x19f4067834b092e 0x35400d8309018e 0xb7401c80cb0106 0x32e04b804909ca) (w 0x33e13c82c50691 0x9dc1af86fd018d 0x19f41a783490372 0x6c06780cb05a2))) (q (q (w 0xe402480d50032 0x182200dc0970106 0x20c069403987ca 0x126023801b0172) (w 0x152c1bc83950071 0x13a01cc5470a86 0x224127840d083a 0x4f409380390982)) (q (w 0xb741b0835f04c2 0x264310834f0692 0x2fc04b8623064e 0x11c00d80bb019e) (w 0x2e420d80490106 0x6e02380830036 0xe6023813f0781 0x6e00d822d0615))))) (q (q (q (q (w 0x35a024c27d06f9 0x188c2e185470a86 0xc9c3fb80c90172 0x13e04b85fb008e) (w 0xa42044c6d10035 0x151c127854b076e 0x50c18582bb024e 0xd2410383610092)) (q (w 0x13c04183270132 0x11c04480bb0c46 0xb4c01c401b8036 0x75a00dc04f0036) (w 0xa5425e4039869a 0x1263ce81b0808f 0x13e3b1801b0d2d 0xaa2041c7d30f42))) (q (q (w 0x1162044c40b0f3a 0x25e16887711016 0x5a205cc33d0cbd 0x2fe32982370aaa) (w 0x1e62063c33f0cbd 0x32e205816503e2 0x32c0d9817503f5 0x1592065c40b03e6)) (q (w 0x33e25e84bb094a 0x1cf2068c5110ed1 0x19aa069c3d1079e 0xaa414740c5818a) (w 0x187c32340d584f6 0x1b206bc4ad084e 0x6e40bb80d7097e 0x1e3c14c838f095a)))) (q (q (q (w 0x1a6c24f40d78816 0x3662058007068a 0x32e0fd81390195 0x32c25981650b45) (w 0xce406a827505da 0x35c06c840b0b42 0x38619c83868197 0x32a06ac2a901aa)) (q (w 0x11a400482ed0efe 0x35c06c80d50816 0x13a4179874d04fe 0x35c06c8009007e) (w 0xfe20580d50a26 0x102c3a185bb02d1 0xdfc30b86788197 0x69c06588370b42))) (q (q (w 0x35c00382cf034a 0xfc20580d50a26 0x5e40b184808197 0x5ec1d181f303ea) (w 0x241a281f905be 0x144c06b803f0196 0x132a01fc40b01aa 0x412065c05f00b6)) (q (w 0x8c426c40d582b2 0x6fc06840d98416 0x1dda068c813108e 0xe4c01780fd0022) (w 0xcb431584f306fa 0x784250847c8023 0x16405482b881c7 0x3ae2ab84b70622)))))) (q (q (q (q (q (w 0x75c1ee82f10081 0x6414c81b88083 0x6f42ee401981ae 0x35e3228607028a) (w 0xa1c33a82f10f7d 0xdb43508259081a 0x1fe043808500fe 0x211a042c0ad09e5)) (q (w 0x2dc35b40ed837e 0x3c60a18140816f 0x1dea07bc0c3007d 0x202406c40fb864e) (w 0xff410080d281b3 0xa842c485510976 0x166c39184ef09d6 0x34e056851d07e6))) (q (q (w 0x138a07ec2a50c3d 0x81a07fc525036a 0x51c15140398072 0x16cc34186fa820b) (w 0x16e442485e300a6 0x436131833d021e 0xb4c08686d3060d 0xb4c1e0410d867a)) (q (w 0x3c05284d68247 0x4a6169864e824f 0x182c12485530a2d 0x12141e685b901e6) (w 0xda424681e1061a 0xb4c18382f104f6 0x1c08780770252 0x48c086826304be)))) (q (q (q (w 0xab413185a480ef 0x4342c980d6821b 0x16e4242811301e6 0xc26640d78226) (w 0x35c091410d85a6 0xb4c41283c481af 0xa2434983028253 0xb4c094801b08be)) (q (w 0x1c1e54129821a 0x35c087807705a6 0xb4c06b81290b16 0x1dc08b812280ef) (w 0xab40a582ea80ef 0xf340fd81670d7e 0x179c186864907da 0x11743df860d081e))) (q (q (w 0x1dc169800708a6 0x44c08b810f0076 0x16442d740d78246 0x17a402985b107be) (w 0xc2c266827d0102 0x1dc1698003055a 0x10340918113022e 0x2042b4412981ae)) (q (w 0x48c08b80d7081a 0x118c160412d80ee 0x135c2f880df0a6a 0x17d42fb86e50bd6) (w 0x15ac05680a50aea 0x1dc2fd4139904e 0x10ac1428590827b 0x180c345817109ae))))) (q (q (q (q (w 0x17420a2c6e70c0e 0x28c0a286050c1e 0x157c0078139027a 0xbec096853709e6) (w 0x43c079802d076a 0x48c08b80d70252 0x3c19a413980ee 0x1344363853b0506)) (q (w 0x6b42a181cb0c46 0xbbc04081ff03ce 0x1b9c2a786db0a8e 0x176c2f1819f02e2) (w 0xed42ec85e10bbe 0x7ac111413d881a 0x181402e8171028a 0x204c28881190c06))) (q (q (w 0xdc409a85370abe 0x4e42fd812d021a 0xbec06b8129027a 0x45c0798077005a) (w 0xca202ec1230226 0x43c08b80f30232 0x162c31185fb015a 0x1dc09182d300ba)) (q (w 0x39c34a848c81af 0x1a4419e82cd06d2 0x43c003814b0292 0x1dc2c586ad022e) (w 0x17bc0a180030226 0x174091803b05a6 0x39c06b85e881cf 0x17a206bc1230226)))) (q (q (q (w 0x17ea073c1230226 0x39c06b80f3010a 0xb4c02e858b0c46 0xf1a02ec0770246) (w 0x1b742c240778682 0x35e24584ba810b 0x352073c40b0b41 0x5342ed40b38166)) (q (w 0x43e33885f6821b 0x2a4075839909a5 0x674364405980b2 0x67436341178332) (w 0x138412485dd0332 0x102c3cc41199026 0x83c18a83868247 0x4b61ec82688253))) (q (q (w 0xe3209ac1570b69 0x108209cc38b0cba 0x55c2d7405580aa 0x3244018054827b) (w 0x7fc03d876a80ab 0x874110863b085a 0x5160b886870832 0x184431282b10c61)) (q (w 0x14442af80ab028a 0x210c40985370a0a 0x904237830d038a 0x62c035806905d2) (w 0x9f408f810904f6 0x56c0778129004e 0x2c00287150716 0x15401082090282))))))) (q (q (q (q (q (q (w 0x98c2fd82611006 0x18ca013c1430192 0x1ac30f83230d3a 0x50c31b85cf009a) (w 0x427380b081df 0xdc4370822100f6 0x1414343803102e2 0x47e2fd88130a22)) (q (w 0x4a603882f500d1 0xe3c005811f01dd 0x19840a18129038a 0x4c401383ab074a) (w 0x154010826301b6 0x1ec21a876a804f 0x18ec11080ab03fe 0x18f4191821d0c3e))) (q (q (w 0xbbc03585050a22 0xfc08d804d1026 0x2c00280030222 0xeac1d2838f0282) (w 0x7c0b582630bf6 0x8409481c50532 0x9c3cb866100aa 0x7e064814304c2)) (q (w 0xdac02ac4850bc9 0xa6400f81390212 0x17ec13080f3004e 0x140a182630282) (w 0x7e09986d10192 0x14ca013c0c309b9 0x22077c1330286 0x4cc01380ef0226)))) (q (q (q (w 0x3fc2ea4027803e 0x139c05885fb02a6 0x1d402f805b0002 0xdc42e48055010e) (w 0x17ec07980db06d6 0x15414f40758da2 0x1d441c8659081a 0x1c5413d838f0756)) (q (w 0x98c2fd87090caa 0x2ec393836b0262 0x46c04380f30da2 0x2ec0a18141004e) (w 0xcc424940558da2 0x5b40b78403022e 0x9542e884cf0dae 0x14dc288857d02a6))) (q (q (w 0x7a42f281811026 0xc1a03ac0f30dce 0x152c1f740878d06 0x1e4c2348547049e) (w 0xa413d82f90376 0xd942e840b180d6 0xbcc22e84850db6 0x21c058869304f6)) (q (w 0xa4403a86ab0082 0x98c2fd836b004e 0xec01a803d01e6 0x2ec39380550282) (w 0x3c2013c1430da2 0x9c00fc01f0d3e 0x2ec3684035906a 0xd60138035019a))))) (q (q (q (q (w 0x1ac037818d0055 0xee08383008057 0xd408a80bb003d 0x7e20a8133004e) (w 0x9e115851f01b1 0x72430a80cb09a1 0x78c3b6884704ae 0x5c400f821d03ce)) (q (w 0x2406488030c5a 0x185201ac2630bf6 0x3cc1de863f057e 0x50440185470a96) (w 0xa641c6832702b2 0x504084862f0192 0xf631c81590192 0x18e414c8139007d))) (q (q (w 0x5040848035007a 0x182c00480c902b2 0x30c06a403584c2 0xe140154035806a) (w 0xf60ac80948057 0x65426381910421 0x76c23f82108083 0x106020806900d6)) (q (w 0x7c1e683190ddd 0xd406680bb0132 0xea02ac2610dda 0xee0ac812106c2) (w 0xd7402a83410071 0x2ec003801b0076 0x112a00dc035019a 0x11412e4039803e)))) (q (q (q (w 0x4ac04981590202 0xc3419180390242 0x9840ac801b0056 0x2ec02181070006) (w 0xaa00dc035019a 0xc0ac8381007a 0xae06680bb0086 0x98c0ac80410035)) (q (w 0x33405d80430006 0x49200dc0350056 0x41c021801f0dbe 0x33405d8159000e) (w 0x5940ef887a8057 0x10c05d801b0056 0x56401a8003019a 0x165414b87fe8037))) (q (q (w 0x79c10f40038006 0x162015c8130a22 0x8ac2a88635061e 0x155c3da861e806b) (w 0x166417e83f08073 0x129c10084e28077 0xea201ec2730b02 0x5c428d822303c2)) (q (w 0x150406b83788083 0xdea021c58909b6 0xae2019c66d0066 0xf9c150857b09f6) (w 0x151c25b85570a86 0x12f433284ce808b 0xe540194055884e 0x16ac09383508067)))))) (q (q (q (q (q (w 0x182a008c0450022 0x11631785fb0fbe 0x22a02cc2750535 0xd1c0fb80b50216) (w 0x20e4008862280d3 0x104c31a809900ae 0x1a9435940118206 0x182a035c04f071e)) (q (w 0x1d642680610022 0x9ac0e9825704dd 0xc7c427408789aa 0x7b425485088117) (w 0x24a04ac1ff0127 0x992049c1ff00f6 0x16dc0b440b18262 0x102c00382d503fa))) (q (q (w 0xa2c21d84ac8187 0x240fb84b904f6 0x1e74154804f0186 0x30e205843d0e92) (w 0xce438f80990b35 0x40c359830d0da6 0x1d4426804f071e 0x25436d40c98c16)) (q (w 0xaec08182ff00fa 0x14c2da831f060e 0x30c305863f0432 0x17ea04ac075109a) (w 0x40c323829501a6 0x32430580950c46 0x15203ac62f00ea 0x15bc3e0838f02d6)))) (q (q (q (w 0xa940674055809e 0x1d60a68074812b 0x3aa061c0a909a1 0x17fa01ac035073a) (w 0x18d2027c38f009e 0x21243214035806a 0x11da03ac0750193 0x53403a40cf8bf2)) (q (w 0x34e26a84fe80eb 0x213403a808b0f7d 0x2b4021408b8192 0xcf418d80e681ab) (w 0x22a06bc40b0936 0xa2c182408b829a 0x174062800881b3 0xa941ea40c58e92))) (q (q (w 0xb942ac804701b7 0xc2413e83770656 0xe5438e8699061a 0x15444098523076a) (w 0x151c2a1822b0b0e 0x31431186470c16 0x1d40458411109a 0x6b4252828c818b)) (q (w 0x211c13585250c3e 0x13e209804f0aae 0x17ea02ac0550bf5 0x188c29b839501aa) (w 0x314027841100aa 0x11d432388130a46 0x17da027c84d0116 0x14dc1ca80d5019e))))) (q (q (q (q (w 0x62431180c50c8e 0x21340458411009e 0x208438f404f829a 0x187a02ac05d0682) (w 0xd6406d40c58aca 0xb94292861f01ba 0x8ac38e84b70a3e 0x188c3058395076a)) (q (w 0x191c426807500aa 0x1a40044055809e 0x15442585b90046 0x213402e804f0262) (w 0xda011c0b100ea 0xb84161404f8dc6 0x3c1578213014a 0xc419780c280ab))) (q (q (w 0x9ac126825504ae 0x188c02788470bf6 0x18bc43686350066 0x14dc26d822b0a3e) (w 0x182c420881309c2 0x2134011840f0c8e 0x18440286148067 0x14c06f85b50576)) (q (w 0x18e431f840510ea 0x21aa034c0230066 0x12f41c782950f02 0xe2203ac69d0c8e) (w 0x11dc0238099064e 0x17ec0f484e30926 0x1a7439f827d00ea 0x191c31f8643080a)))) (q (q (q (w 0x157c11585870c72 0x182c03485370afa 0x37a019c0330046 0x1244122844f05c6) (w 0x95c26c85730b06 0x1a629b857d04aa 0x1a40c1817f0109 0x1a6202876d108e)) (q (w 0x2203ac39f006d 0x1a0420680b70d1a 0xf5c25b849d10d6 0xd0403b870d079a) (w 0xa5409b811c80ef 0x175c07980770c46 0x21b4305864701ea 0xae203bc0230066))) (q (q (w 0xccc1ba84bd085e 0x426583530a7a 0xaec03e83bb077a 0x15c2d4831f060e) (w 0x161c098805310aa 0x151c007854b0456 0x1d2000c60309e6 0x188a03ac429071e)) (q (w 0x81427c407d8b8e 0x10a435381d503a2 0x430388470eda 0x1dc019822b0b0e) (w 0x180401186030c12 0x14602880868003 0x16fa027c04f1099 0x843518071011e)))))))))) (q (q (q (w 0x1442da830d02ba 0x188c01280a50d7a 0xdc08285d7009e 0x147c317800f0262) (w 0x151c26f822b0aa2 0x2132010c4f30132 0x84321863900ea 0x8c03b80010c8e)) (q (w 0x4010864300fa 0x1dc32380230c72 0x18bc01a86148043 0x134014827a804b) (w 0x94341806f00e2 0x170c2da86ab02ba 0x71431185d700a2 0x1141f580a3013a))) (q (q (w 0x26401085fb108e 0x13cc007851f09be 0xcc323822b0a8e 0x8ba000c00100ee) (w 0x240f0801d01ca 0x103431f85f305fe 0x17418f87bf0612 0x18402986150b6a)) (w 0x43 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117012566837821471),(1,8634116677870652891271),(6,136903090692231),(8,571990864304171751467387191327),(9,846849518089030855946956030024),(10,8043492068447211708448),(12,1058472920454586482),(13,118208171581585),(15,1761313),(16,41210956499565485624672951155086843930),(17,136354945515551),(19,3357663238224246734873),(21,32439284187155),(25,1116994969887047711),(28,1085464275340427296),(29,104575441059910245935218717),(30,35365286459720864111190038),(31,1058472920454709362),(32,886458763679773548575596142614),(33,127243907144467899847467030),(35,1693489813695438952),(36,1085496717980836020),(37,968389382498607239),(42,57491443557272826046170042417432182807),(44,963883583713894534),(46,14698537099),(49,2877827193384189640710),(50,66498631664601462463430801),(51,132505983983792),(52,896304860460459356844454273056),(53,127008023109664),(54,9187577556224219463794),(57,58827899101234),(59,1116994964317003803),(62,117655865270375),(63,8486488680432690946162),(64,8338914727845095194738),(65,1121528813870309583),(68,8892389116448593272946),(69,1117021915707818015),(72,4685796232327918672635962653196402),(73,4206132398073284124695),(74,62476170258213150711462573319217618988),(75,1080993118353580239),(77,8154397715624180719752),(79,1121528812863619241),(84,1751930493697449994),(85,491568),(89,716158662683549841),(92,1121520566727778418),(94,9187514494833447780466),(95,616566986015693764833307975794),(96,132505379922118),(98,299615343193543383532345630764),(99,1121520566324584562),(100,1966112),(101,26105995282),(102,716158662482206859),(104,47832447057951),(105,164378196393990),(107,71032915284526946693070962),(108,1040445326933696657),(112,972895731307430002),(113,124252666609715),(115,71032915243979706371031154),(116,716158662750683281),(118,319520),(120,87421510402081),(123,8671010164365583343730),(124,50031738830877),(125,1666456670857748530),(126,66526359724105),(134,102265185058849),(135,8855274924974552252467),(140,2213875031462415384582),(145,8671014676762847412338),(150,71032472544650382047158386),(153,1294369),(154,1179681),(157,616566985978867816384903127154),(158,126453501706273),(167,569517102945257196904988704902),(168,1085496716705276043),(176,222104838832168),(185,75264635322574959376261330),(192,517946396431958042),(194,9187564044875917443254),(199,127006882013353),(219,1121528813870252205),(225,166033839439910),(242,1396179110094872614),(247,34456636623030742931537938),(249,1058473471284396146),(251,100617327632498),(257,1121528814138679501),(266,136904768463029),(274,75264524660120517112094834),(275,9187564045425673175154),(277,413),(281,9187564044872695849074),(291,6368825186185023938097789209231366),(293,2877827196133102977034),(301,2250764014361208225820),(310,4026925088),(323,1058466323519627468),(326,33853797224876791600390188),(329,1085494517682487497),(330,16644751449),(334,1085496168627699919),(340,1058472920589369458),(341,1049465171377447046),(343,517964540790104090),(346,265735470309449754),(365,990912328639283339),(371,1639371844329545772),(375,3221569574),(379,1067473522573025395),(383,58827831918618),(393,1585329197147611168),(398,55616380669045303061651592),(401,132505379938449),(413,972895731307700371),(414,120410819158130),(416,120410953375858),(419,120410684416114),(427,13873626949019069382708),(429,968390482010407057),(434,483357),(437,102265050841121),(439,73752592536779443454320793),(446,47834259308566),(456,3948067152569081397327),(471,1121523314298642585),(472,1121523315372531878),(473,75264524642109967228846195),(485,8080637785666051260531),(490,3431499767861029175324),(492,121510733349021),(493,21475762236),(500,62128581705807),(501,3959676957),(506,4206335084793312657414),(515,7504788693721075031186426613301288),(517,129208120270962),(519,15436898419),(520,15705333875),(523,57181517660198),(544,1121523315305160857),(545,9187564032779678744752),(546,75264524642104469267742834),(548,1121525515335147634),(557,1062978719843827884),(563,262161),(566,8670987640872774353051),(567,1121528812594897041),(568,136905640812658),(573,202317723697232),(577,1121528814205984944),(578,12483526717),(580,9187564043225978699891),(582,134154512908402),(583,128653464518689),(586,136905641074802),(588,1121523865061326963),(598,1058473471284658290),(600,9187564043225643245683),(610,9187564043225978830963),(615,1396179110363324454),(617,213310893555784),(618,222652312666118),(620,224853617901608),(621,3449143),(624,3547451),(625,3691397142),(632,120960977133715),(633,17594266632214),(634,216057524879400),(635,220455571390504),(638,986407080079966322),(640,1121528813870399654),(641,1035947225669755014),(642,3547439),(643,102264782405665),(645,1121528814205788361),(646,131956831363160),(647,1121528812863561843),(648,3547447),(652,1612345298024710199),(653,13208332681419566997559),(656,8117553798412569755763),(658,8121122904),(660,1085496717980950733),(661,1058466873409683661),(662,136903225057395),(663,1966129),(667,420),(668,3514703),(673,3514711),(675,428),(677,3514715),(678,4132543606551738744881),(686,1058470170803519626),(687,3449191),(688,13355929156955451023419),(689,986406526230118514),(693,3416427),(694,170427993694230),(702,3449203),(711,132505849684173),(715,393241),(718,517972787932512298),(719,238047958810646),(732,10604478497),(736,10604380193),(738,126454441230369),(741,132503232192657),(743,126454307012641),(745,11437373171306787553299),(758,8338910223695174844530),(760,1630362445917470779),(767,1117010367815032890),(774,1058472370632253579),(779,1121525514999603314),(780,1837532977048485940),(782,1117024663345430617),(783,8121024600),(794,409860003831472150),(800,72544220164525770350887084),(805,1504264403250921542),(806,14832836817),(812,129206509478033),(813,8523382168583667310797),(816,119311441690777),(823,9187564045425672847533),(826,1058466873409683663),(829,1085497266461343889),(833,116562259992721),(835,1360143716006101034),(840,1040451924674601105),(848,986407080079573106),(856,3416411),(860,1085495068377948360),(861,132505111175335),(862,1585333595127021600),(863,131957301846188),(864,21475098641),(865,120410080493651),(867,17833685210871661313736710),(868,1918659564040838266886),(870,1450016),(871,1396179110363324438),(872,1245217),(873,132505379938511),(875,129207784136843),(877,58827899101210),(883,517972784979566618),(885,8117553800061971415155),(889,1121498023584923801),(890,1121528813870227632),(891,12618090910408098897945),(900,118211594494102),(902,120410617782426),(910,66526292607008),(912,13960339531),(914,11142315362309506523184),(917,118761685926023),(919,8670987641972487307402),(922,202317723697231),(925,1085496168627699915),(933,1121530463808970968),(935,129758143275051),(937,1085495067438088337),(939,132506923425997),(941,1121530461929537689),(942,8707921672962785788108),(944,12322934004626561294410),(946,1121528814205984976),(949,747734221765796387574675292166),(950,491552),(951,1080993118353596618),(956,87971601760283),(973,1085496718383489169),(975,1121528814004502732),(976,136903762043084),(977,1121523315976560841),(979,136903761952921),(983,1612416766616059942),(985,97318256050320),(988,130306826453197),(999,1067482319538487503),(1003,1058460275534569670),(1004,9187564044874642219212),(1013,1121530463808970936),(1015,1085496717511073962),(1027,26038665265),(1033,432),(1043,416),(1051,1040455772025569414),(1053,9187564045425673085073),(1054,170427993702441),(1056,1058470171944542394),(1059,393248),(1060,925728),(1061,10604445729),(1062,1687583),(1064,1121528812259319953),(1065,1687710),(1067,1121528813870317752),(1069,8892262983769364078737),(1072,206716307046487),(1073,1687696),(1074,75263491412736369298186390),(1075,111829881506892948957519927),(1078,119859249930267),(1082,15704997931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x158c025807f0011 0x213403e805d0682 0x13cc04c80210c86 0x8c30586390c8e) (w 0x8600080770066 0x1c24206812d0cc1 0x170c1a080810d42 0x2b404e85d70c46)) (q (w 0x26430585fb07d6 0xcc011802109e6 0x60a6800100ee 0x130a010c09f0889) (w 0x1312011c4710476 0x1e82012c489074e 0xf1c1e484b10596 0x1dbc1e44033804a))) (q (q (w 0xde1d3850e806b 0xda427882db0011 0xcdc0b983870e56 0x126421f827a808b) (w 0x12543ad4045808a 0xa1c25886748097 0xb4414982030912 0x1b6c04984f2809f)) (q (w 0x1e4125405185fe 0xb5c1e54061805e 0xe1a037c0070226 0xdf203ac34309e2) (w 0x174c1fa80af0082 0x5c4140851b00b6 0x157c4098511089a 0x1bdc31740418a6e)))) (q (q (q (w 0x7c31140778b86 0x1c400b82aa80f3 0x210407d8674802f 0xb4406c83d880e3) (w 0x219c205407180e2 0x16416c407d8806 0x1b2202cc55d106e 0x42f4407f814e)) (q (w 0x129c1aa8012810b 0x13dc27a857f0a62 0x21e363821c8027 0x32403c83950a19) (w 0x102428c408f8c8e 0x1364267827d0ab6 0x14442af82550612 0x1db418f81c70392))) (q (q (w 0x16d442388130a6e 0x182c31c846702e2 0x17fa049c08f089a 0x2bc363409d8036) (w 0x6c110821d0c46 0x18e42da805b02e2 0x72428884850c2a 0x211c409876d038e)) (q (w 0x24c042860b08ce 0xad412281188127 0x88404c80af0ef2 0x187c2888431043a) (w 0x182c31c81711026 0x462052c0790286 0x88404c80af0ef2 0x724409851102e2))))) (q (q (q (q (w 0xe5405240ad8156 0x191c042809300f2 0x296071821c8127 0x34a058c21904c9) (w 0x3c0d581a100f6 0x133c10e82210062 0x101a007c1710d0e 0x95c267825502da)) (q (w 0xf6c007860303d2 0x5c420b400f839e 0x30e09980c8816f 0x8ac28f800f0c85) (w 0x15f440985110a0a 0x24c25a844d0a6e 0x70c230874e801f 0x17f40b887350ec2))) (q (q (w 0x8ac2bb86030c0e 0x151c29c88130a0a 0x18e40208614819f 0x87403d82208083) (w 0xc4004800b00c6 0x5c42d481c30166 0x141c1b5860702ae 0x204c28885050c06)) (q (w 0x30c30682fb0262 0x22018c0c9003e 0x67405980630016 0x1a1c36885d70ba6) (w 0x4d41b2815702e2 0x141403c86390a5e 0xbec09888130a22 0x324018801f0c1a)))) (q (q (q (w 0x1e4067800b8186 0x3c00580410192 0x133a005c0c900f2 0x1444305863902e2) (w 0x1f3c036400f9026 0x16d424a831f0cf6 0x211c0e281cd0886 0x24c00587570432)) (q (w 0x2842cf4031801e 0x1de03b85c30a8a 0x1e9c025879f098d 0x4f442d85ce80f7) (w 0x100c21380b70286 0x9ec24a806d0982 0x8ec0b4846b0a16 0x86403d87a7047a))) (q (q (w 0xc400787570da2 0x170a018c0930016 0x4fc386407b8b2e 0x9f427e838d0f42) (w 0x2041a084030a32 0x86413285370abe 0xc8c2da40818c72 0x11ac0b48467013e)) (q (w 0x185c02487a10eba 0x6c431409f817a 0x100c28c803b0bae 0x185431c862f013e) (w 0x14dc2af85470a96 0x86404082650c16 0x24c018800f0016 0xee020860a8017)))))) (q (q (q (q (q (w 0x2c311800f0062 0x2c01d80788017 0x602005c031001e 0x5840e084d5005e) (w 0x95c12a84cf107a 0x2ac28880af014e 0x7a440984e300f2 0x178c2ed8849039e)) (q (w 0x1c41578600805f 0x11ec2fe83f700c2 0x1dac0d7821b0e6a 0x10d405780a704b6) (w 0x14142be8043040a 0x16a4292861f0aee 0x8ac40985370156 0xdac0e7815702a6))) (q (q (w 0x2c04586070bfe 0xc60648079003e 0x3c407981c10301 0x138c2888099099e) (w 0xc401dc1e91026 0x324005808b005e 0xc401d86088063 0x2c045802f0192)) (q (w 0x11c04a871c805f 0x16d400d8623052a 0x1b040e384850bd2 0x11d4209884704d6) (w 0x22c11585870a3e 0xbe01786470016 0x182c018c03b0bd1 0xbc005808b0083)))) (q (q (q (w 0xfc07b8090805f 0x31200cc40b0032 0x1db430e81c704aa 0x1c7201fc849108e) (w 0x212401f861d01fa 0x64209860b0c46 0x22c01785e90432 0x218201fc6470016)) (q (w 0x182c12a871d051a 0x211c2c3876d038e 0x6431184130456 0xfc23a808b0bd2) (w 0x191c10c800b005e 0x149428880a48033 0x109c0f9403f9026 0x102c01f861f02d6))) (q (q (w 0xbc00c8079072a 0x116a00cc6470016 0x1b5c004402f88e6 0x943d0803300ea) (w 0x13c20f83b3003a 0x6401784390a02 0x11b401a401d8016 0x7600e85290596)) (q (w 0x60424980f30d85 0x115c29b857d03d2 0x1172012c403032e 0xce02e82d10352) (w 0x190c32583730625 0x14e411585510c2a 0x15f40f484930a8e 0x1e8402240438a6e))))) (q (q (q (q (w 0x182c01d8042808b 0x1bc0d4845d0576 0x11cc20182650066 0x6400e80450c46) (w 0xf0a019c2190016 0x9b201dc4b1098a 0xd9c03284850da2 0x854257874b0f4e)) (q (w 0x76c244827b02d2 0x120c2968325038a 0xcc02784390eca 0xf2a021c00b0032) (w 0xf8c0bc809b000a 0xec415b86bb03ba 0x1ae4326806706c6 0x10c22a803b0dd6))) (q (q (w 0x8640198439008a 0xce00e800b0032 0x7422e80250c15 0x17f2012c0330596) (w 0x124c08781e90e6a 0x8ac29b85770afa 0x1afc3dc865b064e 0x864012846105ee)) (q (w 0xcc00e84030016 0x14841bf818e803b 0x122401d87b30a56 0x10e43f786f50f36) (w 0x9d413c82cb003a 0x7600580190066 0x9609981310081 0x110437940338192)))) (q (q (q (w 0x1dc01dc7a710ae 0x80c305862303d2 0x64019801d0106 0x12c41c340418016) (w 0x9a021c3ab0176 0x9e2e1807b038e 0x10c311807d0765 0x21342be85e9004e)) (q (w 0x182c30a862f0a6e 0xcc00e80190016 0x20ec2d4401d8082 0x9e28381570076) (w 0x74013814d0061 0x7600c800b0066 0x6406486cd0cdd 0x76012801d0016))) (q (q (w 0x1c063872f04f5 0x59c13c802e804b 0x39c2f681fb0692 0x102c04b87a3004a) (w 0xb5c0898034804b 0x48c0b1802e804f 0x1574165827b087e 0x9e20580d7004e)) (q (w 0x7ec13c81670c81 0x102c07385ed0692 0x140038058805f 0x992002c40b005e) (w 0x7c0128005004e 0x86400580190192 0xa9c0104005803a 0x12424a82a904f6))))))) (q (q (q (q (q (q (w 0x10e4224806d095a 0x6400e840b000a 0x1c92002c2190016 0xf52003c0ad04ce) (w 0x67c2b08451057a 0x134c05380ca8017 0xd640058463007a 0x15ac30f85250866)) (q (w 0x10cc009400b904e 0x161c1ca88610a4a 0x5b42a385430456 0x204c282819f0386) (w 0x147c1ed825704aa 0x2c1f440138456 0x1e43238013072a 0x18fc047841302a6))) (q (q (w 0x324019860b000a 0xcf41b7400b8c86 0x1a4424a83d7075a 0x18c04c802a8027) (w 0xc004802d019a 0xe05982fb0026 0x1b1c12a807f09c5 0x1cd402d8465048e)) (q (w 0x5bc31c80030c2a 0x175c0e1872502da 0x190c099852f026a 0x8ac2bb863f033e) (w 0x1e4409850509c2 0x14019860b0016 0x170c0a9814d02ae 0xc22001c0c902aa)))) (q (q (q (w 0x2e3a9831f002e 0x4e2d4809d0071 0x5e0cd81c70d0d 0xc1c13e87af0e75) (w 0x1f6200cc6d30182 0xa5401f401d8b1e 0x9ac2da84850036 0x18e432381710d82)) (q (w 0x147c058800f081a 0x21a010c0050456 0x6430a805b00be 0x1444007840d0172) (w 0x5c400185370abe 0x18fc39281c9002e 0x18e440985050c16 0x15c4173400f800a))) (q (q (w 0x174c2b083910196 0x6c00586230c2a 0x18bc07c85d702b2 0x7140e685b5001e) (w 0x18e43928171002e 0x141423a863f10ea 0x209c2b588130a22 0x84058860b000a)) (q (w 0x1c31c400b8006 0x182c09980790286 0x1440985050c7e 0x2e400e40078016) (w 0x12140e280128017 0x182413588470d82 0x214001822b0a3e 0x16d404c80e8801f))))) (q (q (q (q (w 0x121407986c10d9e 0x204c288876d0dce 0x14115851f0c7e 0x1af2009c00f010a) (w 0x160c3118357051a 0x7242da84d90036 0x1b0412b848504aa 0xc23a826b108e)) (q (w 0x154428f80070826 0x4c323822b0b0e 0xbba007c085001e 0x4e0b6861f0306) (w 0x153426c82710c31 0x1cc05581e3038e 0x10dc13884a6802f 0x95426c85670b06))) (q (q (w 0x12ec009801704ae 0x8ac2c3829510c2 0x11d43058031033e 0xc00080070826) (w 0x1431f8079003e 0x16d2000c647001e 0x211c36081c50276 0x8ac28f81850822)) (q (w 0x410c80070006 0x172c09d400f800a 0x141c0ab80230b52 0xc0c284110872) (w 0x140008219000e 0xec2e14013801e 0x4d40aa81d90642 0x17c423087650906)))) (q (q (q (w 0x18fc413856b0026 0x8640c28403001e 0x400380050006 0x1e8419d827a8003) (w 0x42fd4003806e 0x1e042800584c6 0x3e3d080e106b5 0x53c34187d704f5)) (q (w 0xc7404688650052 0x343068009016a 0x17042dc801f0286 0x142009c84b0472) (w 0xc004401790da 0x1540a886590c46 0x209c02986b10b6a 0xbec436862f0c6a))) (q (q (w 0x21042268265001a 0x182c003840f0186 0x12d403486388007 0x15ac305863f000e) (w 0xc0618475104e 0x16a418f829c8007 0x7143a9401980a6 0x21d402982ef0b6a)) (q (w 0x10e4208850102d6 0x30c001804f000e 0x44317401b800e 0xc00d860b05f6) (w 0xa1c16880be8007 0x30c1328007044a 0x5411c84c68023 0xc2431182ab0a06)))))) (q (q (q (q (w 0x16d404c831f001e 0x34436805309e6 0x182c00380c304ca 0xc06187570022) (w 0x2e206800a801f 0x631f8001002d 0x30c001800f0016 0x89a005c60b000e)) (q (w 0x1ee43b2400f8112 0x123424a87d90da6 0x17400481f7068e 0x400c4009801a) (w 0x3c13280090872 0xc00380c30016 0x1c842ce40018bd2 0x8cc23781688007))) (q (q (w 0x123c0cf80030096 0x212c11c85c50026 0xe2e08851063e 0x85c0268215025d) (w 0x1fac35c803b02d2 0x10e40db83af10ae 0x8e418f88510006 0x212c2dc85c1021a)) (q (w 0x50c00380c304ca 0x17a442680050002 0xe1218001800a 0x2002c25f0001) (w 0xc0f7400184c2 0x15c05488068007 0x136c42381e50442 0x17ec2f480ed0a6e)))) (q (q (w 0x42f4814d000a 0x1ac0008852800f 0x188c06885fa8013 0xc10e40098012) (w 0x18e426d800702e2 0x71c0e4856d0146 0x8ac28f884704d6 0x17ec004853709b6)) (w 0x409980050bd2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h28 h32 h48 h55 h59 h61 h62 h95 h96 h97 h112 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1297 18),(R (R u48 Z2460 48) u64 64),Z4055⟩,⟨(R u65 Z446 65),Z1763,(R (R Z2906 u119 119) u128 128),(R u65 Z446 65)⟩,⟨Z633,(R Z1979 u55 55),Z3536,Z633⟩,⟨(R u18 Z982 18),Z2200,Z3848,(R u18 Z982 18)⟩⟩,⟨⟨Z172,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z4122⟩,⟨Z522,(R u34 Z1800 34),Z2965,Z522⟩,⟨Z706,Z2053,Z3616,Z706⟩,⟨(R Z1048 u17 17),(R u48 Z2242 48),Z3895,(R Z1048 u17 17)⟩⟩,⟨⟨(R Z244 u71 71),(R Z1442 u96 96),Z2682,Z4163⟩,⟨Z548,(R Z1874 u33 33),(R (R Z3118 u123 123) u128 128),Z548⟩,⟨(R (R Z772 u71 71) u111 111),Z2102,Z3719,(R (R Z772 u71 71) u111 111)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z2320,Z3938,(R u23 (R u7 Z1141 7) 23)⟩⟩,⟨⟨(R u23 (R u7 Z320 7) 23),(R u127 (R u95 Z1595 95) 127),Z2753,(R u23 (R u7 Z320 7) 23)⟩,⟨Z592,(R u34 Z1910 34),Z3339,Z592⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2152 98),Z3789,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,(R (R Z2379 u112 112) u126 126),Z3976,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1319 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4063⟩,⟨(R u65 Z452 65),Z1777,Z2912,(R u65 Z452 65)⟩,⟨Z648,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3560,Z648⟩,⟨(R u82 Z1000 82),(R Z2220 u123 123),Z3860,(R u82 Z1000 82)⟩⟩,⟨⟨Z185,(R u95 Z1373 95),Z2652,Z4129⟩,⟨Z529,(R u98 Z1827 98),(R (R Z2991 u50 50) u62 62),Z529⟩,⟨Z720,Z2065,Z3635,Z720⟩,⟨(R (R Z1070 u81 81) u87 87),Z2258,Z3902,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨Z281,(R (R Z1470 u31 31) u61 61),(R Z2697 u114 114),Z281⟩,⟨Z556,Z1882,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z556⟩,⟨(R u48 Z784 48),(R Z2112 u97 97),Z3735,(R u48 Z784 48)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z2326 u111 111) u125 125),Z3949,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R Z400 u71 71),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2782,(R Z400 u71 71)⟩,⟨Z613,(R u98 Z1932 98),Z3437,Z613⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),Z3801,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1248,(R u63 (R u48 Z2390 48) 63),(R (R Z3980 u62 62) u126 126),Z1248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1329 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4108⟩,⟨Z498,Z1781,(R (R Z2934 u59 59) u61 61),Z498⟩,⟨Z657,(R u48 Z2016 48),Z3579,Z657⟩,⟨(R u82 Z1010 82),(R u48 Z2224 48),Z3875,(R u82 Z1010 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1423,Z2656,Z4153⟩,⟨Z534,(R u98 Z1837 98),(R (R Z3016 u114 114) u126 126),Z534⟩,⟨Z724,Z2083,Z3644,Z724⟩,⟨(R u82 Z1103 82),(R Z2270 u112 112),Z3913,(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z302 7),(R u95 Z1485 95),(R (R Z2724 u55 55) u61 61),(R u7 Z302 7)⟩,⟨Z560,Z1892,Z3323,Z560⟩,⟨(R u48 Z792 48),(R u34 Z2119 34),Z3758,(R u48 Z792 48)⟩,⟨(R u32 Z1197 32),(R u48 Z2331 48),Z3956,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z404 u71 71),(R u34 Z1720 34),(R (R Z2804 u114 114) u126 126),(R Z404 u71 71)⟩,⟨Z617,(R u98 Z1942 98),Z3465,Z617⟩,⟨(R u23 Z935 23),Z2170,Z3810,(R u23 Z935 23)⟩,⟨Z1265,(R u63 Z2398 63),Z4040,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1341,(R (R Z2619 u55 55) u59 59),Z4118⟩,⟨Z512,Z1792,(R (R Z2959 u123 123) u125 125),Z512⟩,⟨Z665,Z2041,Z3596,Z665⟩,⟨(R u23 Z1025 23),(R u48 Z2235 48),Z3883,(R u23 Z1025 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1430,Z2678,(R (R Z4157 u62 62) u126 126)⟩,⟨Z543,(R u98 Z1841 98),(R (R (R Z3093 u28 28) u59 59) u64 64),Z543⟩,⟨(R Z747 u31 31),Z2093,Z3686,(R Z747 u31 31)⟩,⟨(R u82 Z1120 82),(R Z2299 u61 61),Z3919,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z315 7),(R u32 Z1503 32),(R (R Z2747 u119 119) u125 125),(R u7 Z315 7)⟩,⟨Z564,(R Z1900 u97 97),Z3328,Z564⟩,⟨Z805,(R u34 Z2134 34),Z3765,Z805⟩,⟨Z1224,Z2364,Z3964,Z1224⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),(R u1 Z417 1)⟩,⟨Z628,Z1955,Z3493,Z628⟩,⟨(R (R Z964 u81 81) u87 87),(R Z2193 u59 59),Z3829,(R (R Z964 u81 81) u87 87)⟩,⟨Z1280,(R u48 Z2453 48),Z4048,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1305 18),Z2488,Z4059⟩,⟨(R u65 Z447 65),Z1766,(R (R Z2907 u119 119) u128 128),(R u65 Z447 65)⟩,⟨Z634,(R (R Z2005 u111 111) u119 119),Z3539,Z634⟩,⟨(R u18 Z983 18),Z2211,Z3849,(R u18 Z983 18)⟩⟩,⟨⟨Z175,(R (R Z1367 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),(R (R Z4123 u62 62) u126 126)⟩,⟨Z524,(R u34 Z1810 34),Z2968,Z524⟩,⟨Z710,Z2056,Z3619,Z710⟩,⟨Z1058,Z2252,Z3896,Z1058⟩⟩,⟨⟨Z275,Z1447,Z2690,(R (R Z4164 u62 62) u126 126)⟩,⟨Z551,(R Z1875 u33 33),(R (R Z3119 u123 123) u128 128),Z551⟩,⟨Z777,Z2103,Z3722,Z777⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2323 u111 111) u125 125),(R (R Z3939 u62 62) u126 126),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z322 7),(R u127 (R u95 Z1598 95) 127),Z2756,(R u7 Z322 7)⟩,⟨Z593,(R u34 Z1911 34),Z3341,Z593⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3792,(R u82 Z906 82)⟩,⟨Z1236,(R (R Z2381 u112 112) u126 126),Z3977,Z1236⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1323 82),Z2525,(R (R Z4064 u62 62) u126 126)⟩,⟨Z455,Z1778,Z2922,Z455⟩,⟨Z651,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3572,Z651⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),Z3861,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u95 Z1379 95),Z2653,Z4130⟩,⟨Z530,(R u98 Z1828 98),Z2994,Z530⟩,⟨Z721,Z2067,Z3639,Z721⟩,⟨(R u18 Z1081 18),Z2259,Z3906,(R u18 Z1081 18)⟩⟩,⟨⟨Z287,(R (R Z1471 u31 31) u61 61),(R Z2699 u114 114),Z287⟩,⟨Z557,Z1886,Z3317,Z557⟩,⟨(R u48 Z786 48),(R Z2114 u97 97),Z3739,(R u48 Z786 48)⟩,⟨(R u23 Z1189 23),(R (R Z2328 u111 111) u125 125),Z3950,(R u23 Z1189 23)⟩⟩,⟨⟨(R Z401 u71 71),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2783,(R Z401 u71 71)⟩,⟨Z614,(R u98 Z1936 98),Z3460,Z614⟩,⟨Z917,(R u98 Z2161 98),Z3803,Z917⟩,⟨Z1251,(R u63 (R u48 Z2392 48) 63),Z4034,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1331 82),Z2594,Z4111⟩,⟨Z504,Z1789,(R (R Z2938 u59 59) u61 61),Z504⟩,⟨Z659,(R u48 Z2019 48),Z3589,Z659⟩,⟨(R u82 Z1011 82),(R u48 Z2228 48),Z3880,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1424,Z2664,Z4154⟩,⟨Z539,(R u98 Z1838 98),(R (R Z3017 u114 114) u126 126),Z539⟩,⟨(R u7 Z726 7),(R Z2088 u33 33),Z3651,(R u7 Z726 7)⟩,⟨(R u82 Z1109 82),(R Z2275 u112 112),Z3914,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 (R u7 Z308 7) 23),Z1500,(R (R Z2726 u55 55) u61 61),(R u23 (R u7 Z308 7) 23)⟩,⟨Z561,Z1893,Z3324,Z561⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z2122 34),Z3762,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1199 32),(R u48 Z2333 48),Z3957,(R u32 Z1199 32)⟩⟩,⟨⟨Z405,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2805 u114 114) u126 126),Z405⟩,⟨Z618,(R u98 Z1943 98),Z3467,Z618⟩,⟨Z951,Z2172,Z3817,Z951⟩,⟨Z1268,(R u63 Z2401 63),Z4044,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1355,(R (R Z2620 u55 55) u59 59),Z4119⟩,⟨Z513,(R Z1794 u97 97),(R (R Z2960 u123 123) u125 125),Z513⟩,⟨Z669,Z2043,Z3602,Z669⟩,⟨(R u23 Z1027 23),(R u48 Z2236 48),Z3884,(R u23 Z1027 23)⟩⟩,⟨⟨(R u65 Z237 65),Z1436,Z2679,Z4158⟩,⟨Z545,Z1852,(R (R (R Z3094 u28 28) u59 59) u64 64),Z545⟩,⟨(R u95 Z753 95),Z2094,Z3697,(R u95 Z753 95)⟩,⟨(R u82 Z1121 82),(R Z2300 u61 61),Z3924,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),(R Z1525 u62 62),(R (R Z2748 u119 119) u125 125),(R u23 (R u7 Z316 7) 23)⟩,⟨Z565,(R Z1901 u97 97),Z3333,Z565⟩,⟨Z808,(R u98 Z2145 98),Z3774,Z808⟩,⟨Z1227,(R (R Z2376 u112 112) u126 126),Z3965,Z1227⟩⟩,⟨⟨(R u1 Z420 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2883 u55 55) u64 64),(R u1 Z420 1)⟩,⟨Z630,Z1958,Z3495,Z630⟩,⟨(R (R Z966 u81 81) u87 87),(R Z2195 u59 59),Z3830,(R (R Z966 u81 81) u87 87)⟩,⟨(R Z1282 u81 81),(R (R u48 Z2456 48) u64 64),(R (R Z4049 u62 62) u126 126),(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1306 18),Z2499,Z4060⟩,⟨(R u65 Z449 65),(R Z1768 u33 33),(R (R Z2909 u119 119) u128 128),(R u65 Z449 65)⟩,⟨Z645,(R (R Z2006 u71 71) u111 111),Z3543,Z645⟩,⟨(R u82 Z997 82),(R (R Z2217 u111 111) u123 123),Z3854,(R u82 Z997 82)⟩⟩,⟨⟨Z176,(R u95 Z1368 95),(R (R Z2646 u119 119) u123 123),Z4127⟩,⟨Z525,(R u34 Z1811 34),Z2969,Z525⟩,⟨Z718,(R Z2059 u112 112),Z3620,Z718⟩,⟨Z1059,Z2253,Z3897,Z1059⟩⟩,⟨⟨Z276,Z1452,Z2691,(R (R Z4166 u62 62) u126 126)⟩,⟨Z554,Z1880,(R (R Z3120 u123 123) u128 128),Z554⟩,⟨(R u32 Z780 32),Z2106,Z3724,(R u32 Z780 32)⟩,⟨Z1182,(R Z2324 u111 111),Z3940,Z1182⟩⟩,⟨⟨Z395,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2757,Z395⟩,⟨Z597,(R u34 Z1916 34),Z3385,Z597⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3794,(R u82 Z907 82)⟩,⟨Z1239,(R u63 (R u48 Z2385 48) 63),Z3978,Z1239⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u82 Z1325 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4103⟩,⟨Z486,Z1779,Z2932,Z486⟩,⟨Z652,Z2011,Z3575,Z652⟩,⟨(R u82 Z1008 82),(R (R Z2222 u111 111) u123 123),Z3866,(R u82 Z1008 82)⟩⟩,⟨⟨Z194,(R u95 Z1384 95),Z2654,Z4131⟩,⟨Z531,(R u98 Z1829 98),Z2995,Z531⟩,⟨Z722,Z2076,Z3641,Z722⟩,⟨(R u18 Z1087 18),Z2265,Z3908,(R u18 Z1087 18)⟩⟩,⟨⟨Z288,(R (R Z1473 u31 31) u61 61),Z2700,Z288⟩,⟨Z558,Z1887,Z3318,Z558⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2115 u97 97),Z3745,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2329,Z3951,(R u32 (R u23 Z1190 23) 32)⟩⟩,⟨⟨(R Z402 u71 71),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2789,(R Z402 u71 71)⟩,⟨Z615,(R u98 Z1937 98),Z3462,Z615⟩,⟨(R u23 Z922 23),(R u98 Z2163 98),Z3806,(R u23 Z922 23)⟩,⟨(R Z1259 u17 17),(R u63 Z2394 63),Z4038,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),(R (R Z4113 u62 62) u126 126)⟩,⟨(R Z509 u66 66),Z1790,Z2947,(R Z509 u66 66)⟩,⟨Z663,(R u48 Z2020 48),Z3591,Z663⟩,⟨(R u82 Z1012 82),(R u48 Z2229 48),Z3881,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1428,Z2665,Z4155⟩,⟨Z541,(R u98 Z1839 98),Z3071,Z541⟩,⟨(R u7 Z729 7),(R Z2089 u33 33),Z3670,(R u7 Z729 7)⟩,⟨(R u82 Z1113 82),Z2276,(R (R Z3917 u62 62) u126 126),(R u82 Z1113 82)⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),(R u32 Z1501 32),Z2732,(R u23 (R u7 Z310 7) 23)⟩,⟨Z562,Z1894,Z3325,Z562⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z2125 34),Z3763,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1200 32),(R Z2354 u62 62),Z3959,(R u32 Z1200 32)⟩⟩,⟨⟨Z406,(R u98 Z1735 98),Z2859,Z406⟩,⟨Z621,(R u98 Z1944 98),Z3488,Z621⟩,⟨Z952,Z2174,Z3823,Z952⟩,⟨Z1271,(R u48 Z2444 48),Z4045,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2623,Z4120⟩,⟨Z518,(R Z1795 u97 97),(R (R Z2961 u123 123) u125 125),Z518⟩,⟨Z701,Z2044,Z3613,Z701⟩,⟨(R u23 Z1037 23),(R u48 Z2240 48),Z3885,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z238 65),Z1440,Z2680,Z4160⟩,⟨Z546,Z1855,(R (R (R Z3096 u28 28) u59 59) u64 64),Z546⟩,⟨(R u95 Z756 95),Z2096,Z3703,(R u95 Z756 95)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z2302 u61 61),Z3929,(R u23 (R u7 Z1132 7) 23)⟩⟩,⟨⟨(R u23 (R u7 Z317 7) 23),(R (R Z1548 u96 96) u126 126),(R (R Z2750 u119 119) u125 125),(R u23 (R u7 Z317 7) 23)⟩,⟨(R Z588 u28 28),(R Z1903 u97 97),Z3335,(R Z588 u28 28)⟩,⟨Z814,(R u98 Z2148 98),Z3784,Z814⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z2377 u112 112),Z3969,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨(R u1 Z421 1),Z1746,(R (R Z2884 u55 55) u64 64),(R u1 Z421 1)⟩,⟨Z631,Z1959,Z3496,Z631⟩,⟨(R (R Z969 u81 81) u87 87),(R Z2196 u59 59),Z3837,(R (R Z969 u81 81) u87 87)⟩,⟨(R Z1286 u81 81),(R (R u48 Z2458 48) u64 64),Z4053,(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4061⟩,⟨(R u65 Z450 65),(R Z1769 u33 33),(R (R Z2910 u119 119) u128 128),(R u65 Z450 65)⟩,⟨Z646,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3559,Z646⟩,⟨(R u82 Z998 82),(R (R Z2219 u111 111) u123 123),Z3858,(R u82 Z998 82)⟩⟩,⟨⟨Z184,(R u95 Z1372 95),Z2647,Z4128⟩,⟨Z528,(R u98 Z1826 98),(R (R Z2990 u50 50) u62 62),Z528⟩,⟨Z719,Z2064,Z3632,Z719⟩,⟨Z1069,Z2257,Z3901,Z1069⟩⟩,⟨⟨Z277,(R (R Z1469 u31 31) u61 61),(R Z2696 u114 114),(R (R Z4167 u62 62) u126 126)⟩,⟨Z555,Z1881,(R (R Z3122 u123 123) u128 128),Z555⟩,⟨(R u48 Z781 48),Z2109,Z3733,(R u48 Z781 48)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z2325 u111 111) u125 125),Z3945,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨Z399,(R u32 Z1620 32),(R (R Z2779 u50 50) u62 62),Z399⟩,⟨Z612,(R u34 Z1917 34),Z3427,Z612⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3800,(R u82 Z910 82)⟩,⟨Z1247,(R u63 (R u48 Z2388 48) 63),Z3979,Z1247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1328 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4104⟩,⟨Z497,Z1780,(R (R Z2933 u59 59) u61 61),Z497⟩,⟨Z653,(R u48 Z2013 48),Z3577,Z653⟩,⟨(R u82 Z1009 82),Z2223,Z3868,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1391 u123 123),Z2655,(R (R Z4132 u62 62) u126 126)⟩,⟨Z532,(R u98 Z1836 98),Z3007,Z532⟩,⟨Z723,Z2077,Z3642,Z723⟩,⟨(R u18 Z1094 18),Z2269,Z3912,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1484 95),(R (R Z2722 u55 55) u61 61),(R Z296 u66 66)⟩,⟨Z559,Z1888,Z3321,Z559⟩,⟨(R u48 Z790 48),(R Z2116 u97 97),Z3756,(R u48 Z790 48)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R u48 Z2330 48),Z3955,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨(R Z403 u71 71),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2795,(R Z403 u71 71)⟩,⟨Z616,(R u98 Z1938 98),Z3463,Z616⟩,⟨(R u23 Z934 23),Z2166,Z3809,(R u23 Z934 23)⟩,⟨(R Z1260 u17 17),(R u63 Z2396 63),Z4039,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z4114⟩,⟨(R Z510 u66 66),Z1791,Z2948,(R Z510 u66 66)⟩,⟨Z664,Z2040,Z3595,Z664⟩,⟨Z1023,(R u48 Z2230 48),Z3882,Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1429,(R Z2670 u50 50),Z4156⟩,⟨Z542,(R u98 Z1840 98),Z3085,Z542⟩,⟨(R u7 Z735 7),Z2091,Z3680,(R u7 Z735 7)⟩,⟨(R u82 Z1115 82),(R Z2297 u61 61),Z3918,(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 (R u7 Z314 7) 23),(R u32 Z1502 32),Z2745,(R u23 (R u7 Z314 7) 23)⟩,⟨Z563,Z1898,Z3327,Z563⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z2131 34),Z3764,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1202 32),Z2362,(R (R Z3960 u62 62) u126 126),(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1736 98),Z2878,(R u1 Z411 1)⟩,⟨Z622,(R u98 Z1948 98),Z3489,Z622⟩,⟨Z963,(R Z2191 u59 59),Z3826,Z963⟩,⟨Z1277,(R u48 Z2450 48),Z4046,Z1277⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z4121⟩,⟨Z519,(R Z1796 u97 97),(R (R Z2964 u123 123) u125 125),Z519⟩,⟨Z702,Z2047,Z3614,Z702⟩,⟨(R u23 Z1038 23),(R u48 Z2241 48),Z3886,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1441 u96 96),Z2681,(R (R Z4161 u62 62) u126 126)⟩,⟨Z547,Z1866,Z3111,Z547⟩,⟨(R u95 Z762 95),Z2100,Z3716,(R u95 Z762 95)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z2307,Z3930,(R u23 (R u7 Z1135 7) 23)⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),(R u127 (R u95 Z1592 95) 127),(R (R Z2752 u119 119) u125 125),(R u23 (R u7 Z319 7) 23)⟩,⟨(R Z590 u28 28),(R u34 Z1906 34),Z3337,(R Z590 u28 28)⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z2151 98),Z3787,(R (R Z827 u96 96) u112 112)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z2378 u112 112) u126 126),Z3975,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z443 65),Z1754,Z2904,(R u65 Z443 65)⟩,⟨Z632,(R u7 Z1962 7),Z3524,Z632⟩,⟨(R u18 Z971 18),Z2198,Z3847,(R u18 Z971 18)⟩,⟨(R u18 Z1293 18),(R (R u48 Z2459 48) u64 64),Z4054,(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
