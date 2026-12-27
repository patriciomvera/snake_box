import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2463378 : Store4 := (node (node (node (node (node (lf 548871) (lf 3825639475) (lf 6510338139) (lf 3383707)) (node (lf 47830836371475) (lf 1745097) (lf 1062978719843958954) (lf 12214255651)) (node (lf 2214830105) (lf 14832771277) (lf 3514795) (lf 133055269191766)) (node (lf 129205167038635) (lf 14564368595) (lf 3490127) (lf 129205167038635))) (node (node (lf 1663131) (lf 1396146674501730326) (lf 1859683) (lf 9664462864)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 202317388120112) (lf 11677728814)) (node (lf 1417385) (lf 113813078204559) (lf 3309861) (lf 16241279077)) (node (lf 15906349229) (lf 119311441649815) (lf 3318163) (lf 15906349229))) (node (node (lf 11745239183) (lf 12416639157) (lf 2007269) (lf 1875992)) (node (lf 121508719763613) (lf 14564335817) (lf 133605831098546) (lf 133053121708086)) (node (lf 100617059377319) (lf 5436416017) (lf 3473719) (lf 100617059377319)) (node (lf 96218677297294) (lf 51133398212635) (lf 3178857) (lf 96218677297294))) (node (node (lf 7674638256168252833928) (lf 102816283967642) (lf 7047274569) (lf 133051376877596)) (node (lf 88521357582479) (lf 14698520779) (lf 208914994790492) (lf 15435874371)) (node (lf 15637749927) (lf 120410953392339) (lf 3178821) (lf 15637749927)) (node (lf 97318323159184) (lf 6510321755) (lf 3391859) (lf 97318323159184)))) (node (node (node (lf 4764852231) (lf 12416622771) (lf 6376087639) (lf 3506559)) (node (lf 47832447049751) (lf 1630279) (lf 7315742797) (lf 14630469667)) (node (lf 53328528744465) (lf 15906480269) (lf 3244303) (lf 126458467762266)) (node (lf 15772016811) (lf 16443449557) (lf 3342675) (lf 15772016811))) (node (node (lf 11611021453) (lf 100617327796375) (lf 133606435250403) (lf 128652524994576)) (node (lf 120407194837147) (lf 126458200129735) (lf 64329148555315) (lf 128654538260526)) (node (lf 1876141) (lf 114363102445710) (lf 3162411) (lf 1876141)) (node (lf 26941189316623) (lf 118761685827734) (lf 3490145) (lf 26941189316623))) (node (node (lf 113811198713999) (lf 32439015923739) (lf 1612345848116297798) (lf 86871887822876)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 13724904574675183108148) (lf 119859250413626)) (node (lf 100067236446375) (lf 114912791199888) (lf 3391803) (lf 100067236446375)) (node (lf 3288719401) (lf 12765570287405265141786) (lf 3359083) (lf 3288719401))) (node (node (lf 5570224147) (lf 103915929829532) (lf 15638257833) (lf 102265185058846)) (node (lf 87971601760398) (lf 15772278987) (lf 3129438) (lf 119860592590926)) (node (lf 15637749897) (lf 119861130461395) (lf 3293509) (lf 15637749897)) (node (lf 63225878454323) (lf 6510321749) (lf 3342709) (lf 63225878454323)))) (node (node (node (lf 1171597) (lf 12685090997) (lf 6376054815) (lf 86871082516496)) (node (lf 14362787991) (lf 56630687948871) (lf 892973) (lf 15704342563)) (node (lf 10805821596) (lf 44535523106831) (lf 3359007) (lf 1876064)) (node (lf 7315234859) (lf 48934106587207) (lf 3490135) (lf 7315234859))) (node (node (lf 43432789811215) (lf 101167352037526) (lf 1876069) (lf 11677319192)) (node (lf 12550660251) (lf 7047028807) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 30239724216359) (lf 5436465229) (lf 3359023) (lf 30239724216359)) (node (lf 1360113478899384334) (lf 53332287348809) (lf 3309923) (lf 1360113478899384334))) (node (node (lf 113811198828687) (lf 1414162721943142426) (lf 128108608643271) (lf 102265050841116)) (node (lf 17044242358287) (lf 58829979639883) (lf 2007257) (lf 126456320278586)) (node (lf 3825541159) (lf 50033618231379) (lf 3522875) (lf 3825541159)) (node (lf 401453) (lf 990912328639266970) (lf 3285391) (lf 401453))) (node (node (lf 14228553877) (lf 21475229728) (lf 1630362445917470794) (lf 119857371365406)) (node (lf 18144022470673) (lf 5436448843) (lf 3227907) (lf 126457662455886)) (node (lf 58827831877675) (lf 5973385299) (lf 3162443) (lf 58827831877675)) (node (lf 92487031301390908245950482) (lf 6510321693) (lf 3219847) (lf 92487031301390908245950482)))) (node (node (node (lf 1269903) (lf 31339772796951) (lf 12986944728738600517712) (lf 9664225296)) (node (lf 50031738724379) (lf 98531217785703672605851654) (lf 7315726385) (lf 11677491246)) (node (lf 352291) (lf 12322848423588720590862) (lf 3490079) (lf 15435874405)) (node (lf 12684992683) (lf 12617996333166656897046) (lf 3391835) (lf 12684992683))) (node (node (lf 43433863667727) (lf 3825655849) (lf 958565) (lf 13825064984)) (node (lf 1286173) (lf 14027399367) (lf 133605898215603) (lf 12214640694)) (node (lf 56628540137479) (lf 53331750412305) (lf 3522863) (lf 56628540137479)) (node (lf 96768768688294) (lf 12691760790363645214744) (lf 3424615) (lf 96768768688294))) (node (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 1044962122311188646) (lf 10469769244)) (node (lf 10551960966121102950414) (lf 120410416455883) (lf 1777849) (lf 14630469699)) (node (lf 7046897705) (lf 50033618214931) (lf 3473729) (lf 7046897705)) (node (lf 97318524493969) (lf 120410617757850) (lf 3482023) (lf 97318524493969))) (node (node (lf 30238650343447) (lf 680003) (lf 130307900334283) (lf 126454441230366)) (node (lf 53328528793625) (lf 5436448781) (lf 3350935) (lf 14362083414)) (node (lf 102816082665643) (lf 7852466261) (lf 3359055) (lf 102816082665643)) (node (lf 133603213631667) (lf 121510666338508) (lf 3473789) (lf 133603213631667))))) (node (node (node (node (lf 1161964990027153414) (lf 7852171315) (lf 6510338135) (lf 3408255)) (node (lf 47832446984211) (lf 1745101) (lf 129207784521898) (lf 12482723875)) (node (lf 53328528777241) (lf 15906513101) (lf 3547567) (lf 14630518874)) (node (lf 15772000427) (lf 14832804051) (lf 3539279) (lf 15772000427))) (node (node (lf 1663147) (lf 1396146124410372118) (lf 63229100089443) (lf 9664503824)) (node (lf 10404369013426366930962) (lf 127008023109831) (lf 202317387923504) (lf 11677769774)) (node (lf 1482921) (lf 114363102478534) (lf 3326245) (lf 128658296356966)) (node (lf 1433647) (lf 118211661586583) (lf 3375457) (lf 1433647))) (node (node (lf 13892722831) (lf 12416639145) (lf 1892455) (lf 15435874328)) (node (lf 121508719730829) (lf 15638077641) (lf 2007157) (lf 12482797626)) (node (lf 127005338443943) (lf 6510223377) (lf 3506487) (lf 127005338443943)) (node (lf 1450033) (lf 12765570287955625001034) (lf 3211625) (lf 1450033))) (node (node (lf 1543675923) (lf 103916399665309) (lf 7047274537) (lf 10603487262)) (node (lf 720663361889681550) (lf 15772262603) (lf 25502318700) (lf 15704342595)) (node (lf 12416589993) (lf 133605092925651) (lf 3195205) (lf 12416589993)) (node (lf 1466419) (lf 53332555816989) (lf 3424627) (lf 1466419)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 6376087631) (lf 3539327)) (node (lf 118209782210711) (lf 47834058006599) (lf 7315742765) (lf 786467)) (node (lf 6509830169) (lf 8707854109071898132620) (lf 3244315) (lf 128657491050586)) (node (lf 15772115115) (lf 16443482325) (lf 3359063) (lf 15772115115))) (node (node (lf 11611119757) (lf 101167352135846) (lf 128658297356515) (lf 133050571571216)) (node (lf 12550643867) (lf 1646665) (lf 1666395641519816786) (lf 133052584837166)) (node (lf 1876149) (lf 113813011087502) (lf 3244331) (lf 1876149)) (node (lf 25841409253391) (lf 118211594469526) (lf 3514795) (lf 25841409253391))) (node (node (lf 11745353871) (lf 172627285393450) (lf 1612345848116297766) (lf 10469269532)) (node (lf 1302559) (lf 1663051) (lf 16443662549) (lf 12483035194)) (node (lf 126455515512999) (lf 114912791167120) (lf 3440955) (lf 126455515512999)) (node (lf 3288719377) (lf 121510733439179) (lf 3391851) (lf 3288719377))) (node (node (lf 3422773267) (lf 3825606689) (lf 1049465172316979368) (lf 10603749406)) (node (lf 87421510402190) (lf 15772377291) (lf 3162371) (lf 13825212494)) (node (lf 8560118009301034123400) (lf 133055269994707) (lf 3342661) (lf 8560118009301034123400)) (node (lf 32439284424723) (lf 53332555767837) (lf 3252619) (lf 32439284424723)))) (node (node (node (lf 1269901) (lf 16443220149) (lf 6375989279) (lf 95667175669776)) (node (lf 1269787) (lf 47834057990151) (lf 130307833233580) (lf 16241279011)) (node (lf 10805821584) (lf 43435743043599) (lf 3408159) (lf 15435874400)) (node (lf 3288702989) (lf 48934106587159) (lf 3539287) (lf 3288702989))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 827491) (lf 12214255640)) (node (lf 14698143899) (lf 5973352521) (lf 134706483716307) (lf 117659958689846)) (node (lf 56628003282983) (lf 53331750412361) (lf 3408175) (lf 56628003282983)) (node (lf 1360112928808026126) (lf 53332287348761) (lf 3342691) (lf 1360112928808026126))) (node (node (lf 1187857) (lf 103916399648939) (lf 127008828350631) (lf 10469531676)) (node (lf 10551681742394114621454) (lf 12175256455500821782594) (lf 2007225) (lf 128655343566906)) (node (lf 7046766631) (lf 63227757764691) (lf 3350935) (lf 7046766631)) (node (lf 401449) (lf 120960977617050) (lf 3375473) (lf 401449))) (node (node (lf 1237015) (lf 175925618933792) (lf 1630362445917470762) (lf 10603986974)) (node (lf 2214846493) (lf 6241755211) (lf 3260675) (lf 128656685744206)) (node (lf 58827831894059) (lf 6241820755) (lf 3195211) (lf 58827831894059)) (node (lf 102816619602099) (lf 105180088500219139439820828) (lf 3375485) (lf 102816619602099)))) (node (node (node (lf 1400975) (lf 31339772698647) (lf 12986944728738600517664) (lf 113259361976336)) (node (lf 32437673615379) (lf 98531217821732469624815622) (lf 7315529777) (lf 113261375242286)) (node (lf 417827) (lf 12322848423038629232654) (lf 3522847) (lf 15436914790)) (node (lf 15906218155) (lf 12617996333166656798742) (lf 3490139) (lf 15906218155))) (node (node (lf 9961593097067841052678) (lf 3825655833) (lf 1876195) (lf 14362001432)) (node (lf 10478164982626875818004) (lf 14564270279) (lf 134156727894226) (lf 15369420854)) (node (lf 88858040197222780681601030) (lf 5436465169) (lf 3162419) (lf 88858040197222780681601030)) (node (lf 792729753094504590) (lf 14564384981) (lf 3457383) (lf 792729753094504590))) (node (node (lf 7674566190327676371080) (lf 103366643826858) (lf 127558852591782) (lf 15369207836)) (node (lf 10551960965571011592206) (lf 129206509478091) (lf 15638143161) (lf 786499)) (node (lf 11879653543) (lf 63227757748243) (lf 3506497) (lf 11879653543)) (node (lf 97318457409704) (lf 1810525) (lf 3506545) (lf 97318457409704))) (node (node (lf 47830836387863) (lf 811075) (lf 129758144512202) (lf 128653464518686)) (node (lf 2214846481) (lf 14027432139) (lf 3416479) (lf 14362124374)) (node (lf 11745468587) (lf 5973385237) (lf 3408207) (lf 11745468587)) (node (lf 102266796671155) (lf 121510666338460) (lf 3506557) (lf 102266796671155))))) (node (node (node (node (lf 1543626759) (lf 3825639445) (lf 6510338127) (lf 3441023)) (node (lf 30238650327047) (lf 1876173) (lf 1941613) (lf 13825064995)) (node (lf 6509830173) (lf 15906611405) (lf 3383707) (lf 14630559834)) (node (lf 12550791339) (lf 16443416787) (lf 3162451) (lf 12550791339))) (node (node (lf 909820593553129612) (lf 101717107957911) (lf 106993846205060452603936802) (lf 15369109520)) (node (lf 10671595675) (lf 117661570236615) (lf 202317119488048) (lf 15369355310)) (node (lf 1876137) (lf 936862535504150670) (lf 3162407) (lf 133056342933606)) (node (lf 26941189349415) (lf 118761685926086) (lf 3408225) (lf 26941189349415))) (node (node (lf 96217938927759) (lf 101717040857256) (lf 57731273482311) (lf 15704342552)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 7852679253) (lf 113262180548666)) (node (lf 127005875314855) (lf 114912858316945) (lf 3522871) (lf 127005875314855)) (node (lf 3288719405) (lf 12765570287955625000986) (lf 3309929) (lf 3288719405))) (node (node (lf 1812127763) (lf 103916399599773) (lf 13282128667113555558440) (lf 95668115193886)) (node (lf 87971601793174) (lf 129207314800843) (lf 25502318684) (lf 16241279043)) (node (lf 11879653513) (lf 133605361361107) (lf 3227973) (lf 11879653513)) (node (lf 32439284441139) (lf 6241869909) (lf 3539315) (lf 32439284441139)))) (node (node (node (lf 13422952585) (lf 12148170901) (lf 6376087583) (lf 9663873040)) (node (lf 12215107735) (lf 56630151028807) (lf 7315742765) (lf 1876003)) (node (lf 6509830161) (lf 1695823) (lf 3277083) (lf 133055537627226)) (node (lf 1053944579064430763) (lf 14832803989) (lf 3424599) (lf 1053944579064430763))) (node (node (lf 1171471) (lf 101167352135830) (lf 133056343867619) (lf 10469212184)) (node (lf 14698127515) (lf 5436416071) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 125356406571176) (lf 1712209) (lf 3309867) (lf 125356406571176)) (node (lf 1360113478899417126) (lf 1777753) (lf 3539297) (lf 1360113478899417126))) (node (node (lf 13892837519) (lf 172627285393434) (lf 1612345848116068390) (lf 95667980976156)) (node (lf 18144022454295) (lf 50033081294923) (lf 16443662517) (lf 12483076154)) (node (lf 126456052383911) (lf 114912656949392) (lf 3473723) (lf 126456052383911)) (node (lf 401455) (lf 121510733373595) (lf 3457387) (lf 401455))) (node (node (lf 5570256915) (lf 21475295280) (lf 1925227) (lf 113260301500446)) (node (lf 1318945) (lf 1053962173398221003) (lf 3187075) (lf 13825253454)) (node (lf 1400875) (lf 133055538430163) (lf 3162439) (lf 1400875)) (node (lf 63225878470707) (lf 6510321741) (lf 3449251) (lf 63225878470707)))) (node (node (node (lf 1400973) (lf 1499191) (lf 53332555800657) (lf 100065222246416)) (node (lf 32437673631771) (lf 56630151012359) (lf 130307430383788) (lf 100067235512366)) (node (lf 10805805200) (lf 12322848423588720623686) (lf 3440927) (lf 15704342624)) (node (lf 7315267629) (lf 48934106488855) (lf 3211609) (lf 7315267629))) (node (node (lf 25840603750407) (lf 1515577) (lf 860261) (lf 12482723864)) (node (lf 120409073901723) (lf 7047094345) (lf 134706483716275) (lf 119858981978166)) (node (lf 56628540203047) (lf 5436465225) (lf 3457327) (lf 56628540203047)) (node (lf 96218744414351) (lf 53332287332377) (lf 3359079) (lf 96218744414351))) (node (node (lf 26940249612303) (lf 103916399583387) (lf 127558852821190) (lf 113260167282716)) (node (lf 10551960966121102983190) (lf 12175328513094859710530) (lf 16443449529) (lf 13825065027)) (node (lf 3825606697) (lf 63228026200147) (lf 3375425) (lf 3825606697)) (node (lf 401425) (lf 120960977551514) (lf 3408241) (lf 401425))) (node (node (lf 17044108140563) (lf 581699) (lf 1630362445917274154) (lf 10604027934)) (node (lf 53328528793629) (lf 7315497035) (lf 3293443) (lf 133054732320846)) (node (lf 10994520702001000833058) (lf 7852433491) (lf 3244363) (lf 10994520702001000833058)) (node (lf 133602945179827) (lf 121510733455517) (lf 3391869) (lf 133602945179827)))) (node (node (node (lf 1663119) (lf 1396146674501828646) (lf 12986944728738600452128) (lf 117657408552976)) (node (lf 50029859659795) (lf 118211393167559) (lf 7047094321) (lf 117659421818926)) (node (lf 811043) (lf 114912858300615) (lf 3178789) (lf 15704342629)) (node (lf 12685025453) (lf 12617996332616565440534) (lf 3244381) (lf 12685025453))) (node (node (lf 9961593105863934074886) (lf 3825639449) (lf 1908965) (lf 14630469656)) (node (lf 10478164982626875817996) (lf 15638012103) (lf 134156727894194) (lf 126456051843126)) (node (lf 88859811084653856798556166) (lf 6510223437) (lf 3359031) (lf 88859811084653856798556166)) (node (lf 96768768688270) (lf 14564384969) (lf 3506535) (lf 96768768688270))) (node (node (lf 7674638247921714299016) (lf 103366643826842) (lf 127008761233574) (lf 126454307012636)) (node (lf 88521357615255) (lf 13893214411) (lf 134155989614776) (lf 827459)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 3522881) (lf 12416524455)) (node (lf 97318457409680) (lf 53332555817045) (lf 3539313) (lf 97318457409680))) (node (node (lf 47832447000599) (lf 11953940565911115726914) (lf 129758144512170) (lf 133051511095326)) (node (lf 53328528793617) (lf 14832738507) (lf 3449251) (lf 15369683030)) (node (lf 129204361732267) (lf 7852499029) (lf 3440975) (lf 129204361732267)) (node (lf 133053122248883) (lf 121510666272924) (lf 3539325) (lf 133053122248883))))) (node (node (node (node (lf 2617368583) (lf 7852204085) (lf 6510338079) (lf 3473791)) (node (lf 47830836371463) (lf 125358554317000) (lf 893035) (lf 14362001443)) (node (lf 2214797329) (lf 14832738445) (lf 3211535) (lf 15369715802)) (node (lf 129205167055019) (lf 14832836821) (lf 3277139) (lf 129205167055019))) (node (node (lf 10537279629) (lf 101717107859607) (lf 106994141370980030466244642) (lf 126453501706256)) (node (lf 102815008792731) (lf 126457663258823) (lf 1990771) (lf 126455514972206)) (node (lf 1482925) (lf 114363102478478) (lf 3309863) (lf 133056611369066)) (node (lf 26941189349391) (lf 118761685926038) (lf 3473761) (lf 26941189349391))) (node (node (lf 113810124972175) (lf 1531963) (lf 57731273482279) (lf 16241279000)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 7852679221) (lf 117660227125306)) (node (lf 127005875364007) (lf 114912858284177) (lf 3359035) (lf 127005875364007)) (node (lf 3288719401) (lf 12765570287955624935450) (lf 3342697) (lf 3288719401))) (node (node (lf 3422740499) (lf 103916332548268) (lf 15638257865) (lf 100066161770526)) (node (lf 87971601793166) (lf 14698537163) (lf 25502253148) (lf 117661569302606)) (node (lf 15637815465) (lf 133605361377491) (lf 3260741) (lf 15637815465)) (node (lf 63225610018867) (lf 6241869853) (lf 3309941) (lf 63225610018867)))) (node (node (node (lf 13423149193) (lf 16443154611) (lf 6376054863) (lf 85771570872336)) (node (lf 14362591383) (lf 56630687899719) (lf 893005) (lf 15435874339)) (node (lf 88521357631633) (lf 44535523139599) (lf 3490077) (lf 827488)) (node (lf 3288703019) (lf 1761367) (lf 3473751) (lf 3288703019))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 133056612303075) (lf 10603446296)) (node (lf 120409073885339) (lf 5973286983) (lf 1666395641519685682) (lf 12214362166)) (node (lf 1368103) (lf 53331750412365) (lf 3326251) (lf 1368103)) (node (lf 1360113478899417102) (lf 53332287348821) (lf 3162467) (lf 1360113478899417102))) (node (node (lf 13892968591) (lf 172627285327898) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 18144022421519) (lf 58829174317131) (lf 1103514964915290292) (lf 15369453626)) (node (lf 1384489) (lf 1728595) (lf 3506491) (lf 1384489)) (node (lf 3288719377) (lf 120960977617098) (lf 3539307) (lf 3288719377))) (node (node (lf 5570453523) (lf 21475295264) (lf 59930565173323) (lf 117658348077086)) (node (lf 18144022470681) (lf 1679437) (lf 3195139) (lf 15369617486)) (node (lf 58827026571307) (lf 133055538446547) (lf 3342663) (lf 58827026571307)) (node (lf 63225610002451) (lf 53332555702301) (lf 3187075) (lf 63225610002451)))) (node (node (node (lf 1663117) (lf 31339772796967) (lf 53332287299617) (lf 102264245534736)) (node (lf 50029859676187) (lf 98530627489893313900199942) (lf 7315726417) (lf 102266258800686)) (node (lf 319523) (lf 12322848423588720623630) (lf 3473695) (lf 16241279072)) (node (lf 11879686315) (lf 12617996333166656897094) (lf 3359067) (lf 11879686315))) (node (node (lf 43432789794823) (lf 3825655861) (lf 893029) (lf 548888)) (node (lf 14698373275) (lf 7047159881) (lf 134706483585203) (lf 12214599734)) (node (lf 56628003266567) (lf 6510223439) (lf 3506479) (lf 56628003266567)) (node (lf 792729753094504590) (lf 53332287234073) (lf 3408231) (lf 792729753094504590))) (node (node (lf 114910844690577) (lf 102816351084699) (lf 127558852821158) (lf 119857237147676)) (node (lf 10551960966121102983182) (lf 12175328519691929477186) (lf 1908921) (lf 14362001475)) (node (lf 7046832169) (lf 63228026216531) (lf 3408193) (lf 7046832169)) (node (lf 97318524526737) (lf 990912328639266970) (lf 3457393) (lf 97318524526737))) (node (node (lf 17044108140551) (lf 614467) (lf 1630361895557480490) (lf 15369224222)) (node (lf 2214846489) (lf 6241787981) (lf 3326211) (lf 119861129461846)) (node (lf 10994736874783114616866) (lf 6241853525) (lf 3342667) (lf 10994736874783114616866)) (node (lf 133603213615283) (lf 121510733389981) (lf 3416479) (lf 133603213615283)))) (node (node (node (lf 1400987) (lf 1396146674501828630) (lf 12986944728738332016672) (lf 119856431841296)) (node (lf 50031738740763) (lf 127007486189767) (lf 202317388120144) (lf 119858445107246)) (node (lf 10773348927599370633250) (lf 114912858267791) (lf 3227941) (lf 15705350250)) (node (lf 15906250925) (lf 119311441748119) (lf 3342685) (lf 15906250925))) (node (node (lf 10671497359) (lf 3825541145) (lf 1941733) (lf 786456)) (node (lf 121508719730843) (lf 13490512009) (lf 134156727763122) (lf 128655075131446)) (node (lf 88859811120682653817520134) (lf 6510223433) (lf 3424567) (lf 88859811120682653817520134)) (node (lf 96768768655502) (lf 1794139) (lf 3539303) (lf 96768768655502))) (node (node (lf 7674638256168252850316) (lf 103366643761306) (lf 1908841) (lf 128653330300956)) (node (lf 88521357615247) (lf 129207314784459) (lf 7852630109) (lf 1876035)) (node (lf 11342766217) (lf 102158438020455122562727954) (lf 3547567) (lf 11342766217)) (node (lf 97318457376912) (lf 53332555817037) (lf 3359091) (lf 97318457376912))) (node (node (lf 30238650327059) (lf 1679561) (lf 129758144315562) (lf 11677319203)) (node (lf 6509830175) (lf 15906480331) (lf 3482023) (lf 128657222615126)) (node (lf 12550774955) (lf 7852433429) (lf 3457359) (lf 12550774955)) (node (lf 133053390684339) (lf 121510263619740) (lf 3359103) (lf 133053390684339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a82394c3670749 0x184a395c621039e 0xc52396c1d5039a 0xa1a397c337080a) (w 0xae419347318582 0x18042da47338656 0x1cde22785550e6b 0x1554288c6010a21)) (q (w 0x155239dc0d50e73 0x27c06a473d8c02 0x1d0600d83268e7f 0x1d0e0248345064d) (w 0x156a2aec5030ab9 0x1d1628c82730a02 0x1b2a3a3c1d504e5 0x10a422a4749813e))) (q (q (w 0x1d3630085308e97 0x1d3e07f8407083d 0x1d46384809f0da1 0x13a23a9c5110b45) (w 0x1d5e28087558c12 0x1d6e06c87598a32 0x1d7628285ff09d1 0x1d3a3afc6010b45)) (q (w 0x18042ff47618ea6 0x1d9627487638b46 0x18042a34767883e 0x1dae1a186108ed3) (w 0x113c3b6c4ff0b75 0x1dc60ae822c8edf 0x14c23b0c76101a9 0xb941e745318e7a)))) (q (q (q (w 0x1dd611a822c8ee7 0x1cc23bbc367079d 0x18042e9477985f6 0x1df600e83288ef7) (w 0x1dfe1a28347050d 0xaa23c0c02101cd 0x146a3c1c32b0e66 0x61c0e0451b8a06)) (q (w 0x1e1e3a685d28f0b 0x145a3c4c1cd04e5 0x8b23c5c5350bb2 0x4bc119478d80e6) (w 0x100c37b478f889e 0x102438147918802 0x35a3c8c7910df2 0x1e5607f8793813e))) (q (q (w 0x1e5e195801907a9 0x101c338479985ce 0x1034339479b8802 0x6ba3cec79b0e06) (w 0x1994334879f82e6 0x3fc07d86208f43 0x1bdc15187088f47 0x14742f7853a8f4b)) (q (w 0x3aa0f8c11f03e2 0xb041d4453b8116 0x1dec2da47a78572 0x7423f45b5893e) (w 0x1e406c47a9837a 0x8240fd47ab81f2 0x1ebe3b485548f5b 0x15923bcc3810ef1))))) (q (q (q (q (w 0xfcc13e859d0bd6 0x1ec60a384568b3b 0x1ece2fa85f70b49 0x1a523dac05101cd) (w 0x16ac2d447b78096 0x10743ddc55b0f73 0x1efe2ec857e8f7b 0x14dc2c0c5ab0b01)) (q (w 0x13f627e853e8a6f 0x155a29fc7530839 0x165a3e0c5f50bee 0x17dc2a447c38c02) (w 0x17ca3e3c5130f8b 0x1ef413847c98f86 0x9f427c856a8f7b 0xa8c19147cb8a46))) (q (q (w 0x1f3e30284e88f9b 0x1f4634f80510dd1 0x14d23e9c04d0dd1 0x15640d887d589fe) (w 0x1f6602686ea8faf 0x1f64201804d0dcd 0x101420786f88fb7 0x1a823edc7db0fbb)) (q (w 0x1c1a3efc69d0806 0x14f23f0c7110802 0x1f962aa87e38c02 0x78c12647e78442) (w 0x150e28085428fd3 0x14543f5c5ed0b19 0x1fb6300858a8a2b 0x150e28c85430445)))) (q (q (q (w 0x13a429a85d90c0d 0x140c29c45358362 0x8ca3f7c1b10a73 0x1fb42d147f1828e) (w 0x1fce2fb85f48fdb 0x39a280c5010a31 0x1440de4519809a 0x1fde37e812c8feb)) (q (w 0x148a3fcc56104f9 0x15ac27cc11f09f2 0x702102c27d040a 0xf52291c185009e) (w 0x12c07347fb85ce 0x104420186728ffb 0x200622084bc8fff 0xe8c19548038876))) (q (q (w 0x7c12d480587b2 0x6c130480784ba 0x202e3dd82709013 0x203636584030d8d) (w 0x3aa407c1850d41 0x14407548118096 0x2056214847c9027 0x107240bc7d704e1)) (q (w 0x18042bc48198806 0xc6440ec5a31037 0x20862fb8598903f 0xc8a411c7bf0a2d) (w 0xf3a412c329003a 0x51c0e0482785ce 0xaa4415c0231053 0x20b60278329064e)))))) (q (q (q (q (q (w 0x20be39283570e11 0x13a4138873d0bfd 0x148e29186689063 0x19ba3a2c74501b1) (w 0x1ffe3ff86f9080e 0x20ce38984070cf1 0x20d633e84230cf5 0x1c5c41bc4230e29)) (q (w 0x1c4241ac835080e 0x1c0a41cc677080e 0x6f241dc659012e 0x20fe027883d830a) (w 0x1e2e0d8878b01b1 0x1c0a420c4ff0bad 0x1252421c65907ce 0xd32422c43f0606))) (q (q (w 0x1722423c2810506 0x5cc12748498c02 0x72c3eb82729097 0x178e2f685e28faf) (w 0x213600a801b00b1 0x17222efc6010bbd 0x140c2f2484f8e7a 0x4d43eb861e8bcb)) (q (w 0x100437487d1008e 0x9ba3e8c02d080a 0x214627287d78f82 0x972429c8490be5) (w 0x93242ac2090422 0x18ea42bc26f0f5e 0x102c38148598216 0x17bc275485b8dd6)))) (q (q (q (w 0x47c001851d10bb 0x17820b7c16f10bf 0x14c413845e18bee 0x218e0e58861835e) (w 0x13ae27684eb0005 0x11ca276c7c50b6d 0x17522dbc5050b92 0x14ca2e4c4e70fe6)) (q (w 0x219e2a488658bee 0x93a434c38307fd 0x101437a47af8f5e 0x1014358486b8e2e) (w 0x1014374486d8d6e 0x94242dc85b0802 0x4d40d9486f83da 0x140e281855090e3))) (q (q (w 0x10b2439c135089d 0x1da42f9442d8876 0x150243bc24d10eb 0x984365487989fe) (w 0x120a43dc1e303da 0x120a43ec01f0042 0x220600d887f803a 0x220e37584030dcd)) (q (w 0x22163ee879105ca 0x15623bdc77b0af1 0x101c336488789fe 0x104c3394889880a) (w 0xb94444c8890dd6 0x221c2eb488b8f3a 0x223601681ae910f 0x223e35b84070ccd))))) (q (q (q (q (w 0x18fa448c1ed0961 0x1f7444148938476 0x9bc3f2821e9107 0x1a842038664912b) (w 0x1c54203867a912f 0x226e2ec85cc9133 0x6740de489d8a9a 0x56c0de489f8332)) (q (w 0x16ee43c85ba9143 0x13b622784ed10dd 0x11ca437c5f70b95 0x11da43cc24f113a) (w 0x140c125489d8846 0x1e1e3c381ae9147 0x21b22e5c8650b95 0x10143654865809a))) (q (q (w 0x10043e948a58d8a 0x1f4e42d830d0fb2 0x1b2a453c1350439 0x1c22454c6c90802) (w 0x1c2a455c7130802 0x1bc2456c7150802 0x1612457c713080a 0x17bc2b845858bde)) (q (w 0x9f416985610ae3 0x22ce17283d89163 0xa9a45ac48709cd 0x22de1d583a70576) (w 0x128a45cc36707b1 0x17b42dc48bb890e 0x1dc63b8814a917b 0xc9a45fc2a30655)))) (q (q (q (w 0xe1c14348c18032 0xc043d383a71187 0x231e0288326918b 0x108c2a285e50961) (w 0xbf41e945e58446 0x232e09381e09193 0x11ca3bcc7790751 0x173425081ad088e)) (q (w 0x13ec27f85d30a66 0x151c2a4854d0a0a 0x111e0b98487049e 0x7760ef812103b9) (w 0x128a0efc1890381 0x14419544fb8f0e 0x17360ae814a89ff 0x139a3b8c7710465))) (q (q (w 0x233628287878be6 0x9f4001885d0ac1 0x7940f5885e8ac3 0x233e01f80e690bb) (w 0x8ca43cc17310f1 0x7e413048d183f2 0x1f2e3e5811e91a7 0x7b439281350d55)) (q (w 0x141429e821f0442 0x1a7a282c2730aaa 0x10aa29ec69d0812 0x101438a442b8876) (w 0x101435048d58de6 0xaec15248d78d36 0x202e405841a91b3 0xfee1fd828307f9))))))) (q (q (q (q (q (q (w 0x176a1fec343083d 0xd9c1d345db8b56 0x23761c584ba91b7 0xc8a46fc36507a6) (w 0x1f9413948e185ca 0xbc30a47e5843e 0x23241ec48e38d2a 0x23960fc84c09193)) (q (w 0x144a473c4530859 0x1d9420d48e98bee 0x23b6410860291d7 0xf84477c4e90786) (w 0xb342b048f18802 0xb0c15c845a91e7 0xf4c01083ce91eb 0x23e6243847091ef))) (q (q (w 0x1fb61cd87ed083d 0x1582474c8e90b31 0x4ea1a8c35906a2 0x4ee227844908c6) (w 0xf5247dc09501a9 0xc9c00f88fd8602 0x23fe173804f037a 0xf1a480c2a30755)) (q (w 0x22840e0490387c2 0x230601088c09143 0x15da482c07b0c7d 0xc16a84f70aa6) (w 0x24260238328920f 0x12f22edc5db0b51 0x81c137490b83f2 0xcfc24f490d89c6)))) (q (q (q (w 0x29c073490f88c2 0x3b407f8665008e 0x244e05480e69223 0x3e43184915821e) (w 0x107c40e8314922f 0x246e19b849e9233 0x234a48ec3e311d5 0xcdc20f491f8316)) (q (w 0x13a42ff86010b46 0x248e0ad814a9243 0x24962d884270891 0x13a2493c7590e7d) (w 0xfc447549298c06 0x24b61f088ea9257 0x13a42fa85f70c05 0x9f2497c4e10beb))) (q (q (w 0x42c318456b8ad6 0x1254090846a9263 0x12fc1d3822509ba 0x24ce14184cb0776) (w 0x24ca3abc7570b35 0x11ac26e49338d4a 0x24d60fd87ad0246 0x484235824509b9)) (q (w 0x12fc49a81f7092a 0x24de14184cb0776 0x139a49cc04d01d5 0x134195493b8f82) (w 0x24fe30384e8927b 0x16d422449418bb2 0x1a9449989368b6b 0xa0c021834c9267))))) (q (q (q (q (w 0x24de15483230656 0x127c2ebc9410bad 0x24ce49989369287 0x233627488cd0bfd) (w 0x24de205848507c2 0xf842ff875f0831 0xecc318475f89d2 0x24de49b86a0928b)) (q (w 0x1a6a2c8c5ab0b21 0x24ce34f8933126e 0x13a412885030c15 0x251e43a84e6926f) (w 0x2dc34b8949849a 0xe2c25f809303c6 0x24cc1ec83cf07b6 0xba41534933890a))) (q (q (w 0x132c25d494b874a 0x11e64998479129b 0x16b4499c55d04dd 0x25460728664929f) (w 0x15124a9c0ed01cd 0x87c30585458abe 0x74073495589d2 0x16ac2fd84e692af)) (q (w 0x10a44a649598b52 0x1514111447988f2 0x257615383a492b7 0x3b40e1805f0c25) (w 0x199202ac02d00aa 0xc8a4afc613008e 0x1d4c06b49618552 0x27c1a180fd083a)))) (q (q (q (w 0x13402186650c26 0x1a5c2008327005a 0xf8420088cc8ea7 0x25962fb892892c7) (w 0x128a4b1c48512c5 0x52c1154967866e 0x258e4b186a092d3 0xbfc4b183cf0d3d)) (q (w 0x1a9423c8287060a 0x251e4a3824a88f3 0xc624b5c9310839 0x15f420f84a300aa) (w 0x18042f685a30ba6 0x100c1cb858b0b1a 0x35202ac945066e 0xd3c02a457d8112))) (q (q (w 0xc244b0869b0522 0xa1c35082ff0606 0xd9c34e86a506ca 0x1a9c23c89630d3e) (w 0xa9c1d44055890a 0x115a4b6c08b0613 0x12f24b7c469028a 0xf524b8c4cd03ea)) (q (w 0xbfc1828483003e 0x9f24b9c365050e 0x25cc34f45658aca 0x10a423c86a512c6) (w 0x1d9420c405580aa 0x11524b1c33708f3 0x117c24f4973854a 0x15264b2854892eb)))))) (q (q (q (q (q (w 0x84c12e4965849e 0xc9c196875e92ef 0xb6c23f84010036 0x25ee2d1841c92f3) (w 0xb4023875b0cc9 0xd0c20b83270c26 0x4343094417865a 0x10740c58753068a)) (q (w 0x17fc30085a3082e 0xb6c20083e109d2 0x25e41d683a700e6 0x105e02a82db08fe) (w 0x1a6c19b84010ebd 0xa1c20b895d075a 0x235c27444178d4a 0x10642d485ab0c12))) (q (q (w 0x235c4ae8337075a 0xf6c18088c10d36 0x1a7c46482df079e 0x1a843528287082e) (w 0x135626a822c882f 0x18042d189170839 0x2062304c4e90bfe 0x184c300810d0b46)) (q (w 0x13a419683450bfe 0x1a7420182db12c2 0x23cc041839c8ea7 0x109c227813906a2) (w 0x9f42b485a10b62 0x106439783b1075e 0x168c2c685b90afe 0x181c30085ed0bb2)))) (q (q (q (w 0xa4420185ff0c0a 0x1a6c041c4e9066e 0x1a8c33f86990ea6 0x1a9414382ef08da) (w 0x1a7420186950d4e 0x251420c458d87c2 0x100c2ff86010b46 0x258434d833709d2)) (q (w 0xb7c1e783db0602 0xa1c201858d0d3e 0x25822c6c69d0d4a 0x1634350475f85b6) (w 0x113a2c6c417094e 0x149c213813b000e 0x9f42b485a10b62 0x106418c83b1075e))) (q (q (w 0x17642d185b90afe 0x181430386010bda 0x1a8c33f86990bfe 0x4ee19b82910806) (w 0x13d423085a11249 0xd64002800306a2 0x162c18c83970736 0x16ac30085bd0af2)) (q (w 0x100c20c85a90b46 0x11aa1a8c3370522 0x25141a8457982c2 0x19fc34c87530d36) (w 0xbbc23684a70d46 0xd461f0869d0d4e 0x4ec34e840309d1 0xf6c18089610d36))))) (q (q (q (q (w 0xd4434f82df079e 0xa1c177846d094e 0x1a9c20b869d0d4a 0x12fa09dc58d042a) (w 0x1a821a8c4cd03ea 0x20c34a413b8276 0x20e351867f0d32 0x9f220bc09f078d)) (q (w 0x103427445698ad2 0x16363a0847e8b17 0x257a2d4c4210975 0x107a2d8c0ff021a) (w 0x18044bd45bd903e 0x1a842a383e101f2 0x18c4206809f04a2 0xc9c045832d0cca))) (q (q (w 0x6c0b68697126a 0x25744a5847f0316 0x78c35283bb074e 0x151e2d5859a84a3) (w 0x41434b89110c99 0x168c2a8841d0496 0x17fc30586010abe 0xcb41a683e109d2)) (q (w 0x1a841df853d12c2 0x1cbc16680828b37 0x7e42cd869b0522 0x11fc0b6824b0d2e) (w 0x78c02a846d094e 0x157c2a886a107c2 0x181c2ec857f0c16 0x14f4353869d09d2)))) (q (q (q (w 0x125c3c34083877e 0x23ac20e83910892 0x16e42ff86010b46 0x24c427486050bda) (w 0x166404182cb0786 0xf8427486030bee 0xefc29e82830d42 0x15412886a70d3a)) (q (w 0x132c25f84bb0842 0x2dc1ec40838276 0x125e00f83d884a3 0x14f61dd894b08fe) (w 0x24c12b89370d2d 0x78c23f83d902da 0x1546076841c84af 0xa4439789410afd))) (q (q (w 0x95c16582e50d36 0x1a7420184cb097e 0x20c34f86a10a7a 0x20e09d86a700aa) (w 0x87a09dc73d0b2d 0x253c20d42578112 0x157e011847a8a7b 0x1524126459788fa)) (q (w 0x162c3b1841c8b33 0x23b41e2458b87c2 0xa44397459b89d2 0x17b615183a48b73) (w 0x157e40a84290abd 0x35a041c0550106 0xa2418c45f78062 0x17641d4857f0bff)))))))) (q (q (q (q (q (q (q (w 0x13a43ad860700e6 0x176611d82728aff 0x11aa267c441099d 0x10fc24a446b887a) (w 0x124e21f8492892b 0x5da300c7d30f39 0x9d414d41778232 0xb5e13b82d68537)) (q (w 0xb4a16ac27705a9 0x10d423242d384ee 0x132621c84c888cb 0xd721afc27906bd) (w 0x4640ba435d84f2 0x4fe08b813e82eb 0xa6209ec1170279 0x9d414b429984ea))) (q (q (w 0x109608e8424852f 0x1eaa213c11d084d 0x1f6c3ff4603880e 0x181e432888e8c0b) (w 0x77a34bc40d0e7d 0x1004481473d8096 0x1d4e20387948e7f 0x241a0f8c11b03e1)) (q (w 0x1f443cd476384ee 0x5be08c816e8f2b 0x24623cdc4030fd9 0x100449647ab880a) (w 0x1d8620387608fa3 0xa2c5c4070b15 0x13dc00144f589ea 0x13be277800289ef)))) (q (q (q (w 0xa278c4f10005 0x147408f400389e6 0x147628f811e89e7 0x9f208fc521023d) (w 0x159c13e451f8ac6 0x13a630584e884fb 0x16ba287c5ab0a1d 0x17bc2b645218bde)) (q (w 0x14962f785248ac7 0x15ca294c5ef0a51 0x17c427745678be2 0x147e2f8851e89df) (w 0x1472278c5eb09e1 0x17ac2b2451d8bd6 0xe2e880028acb 0x13d213ec5d104f9))) (q (q (w 0x16842b444f58b42 0x14be2a9852e8ad3 0x109227bc55309ed 0x9ec213442584f6) (w 0x10962198424884f 0x10ba213c433084d 0x10442be442f8876 0x15b6076826e8aa7)) (q (w 0x9322b9c2890645 0x8943d640998132 0x24a43f984e28afb 0x16ae43a84e28b43) (w 0x128a2d7c2d111dd 0x221c25145d18bae 0x17ae1c188dc8baf 0x17be25e83850981))))) (q (q (q (q (w 0x39a2f8c82301ad 0x35c332460b8126 0x23e444d893e8fa7 0x20427b47ed8d52) (w 0x207e06c8819810e 0x1582432c0b101cd 0x16a2149c2930516 0x210425145a9869e)) (q (w 0x2376396827090eb 0x1302476c93b04e1 0x84c40348ef8842 0x175e2eb827091e7) (w 0x1622481c1c304e1 0xd3c25f490789ee 0x38e03980e29223 0xc5a3acc75901a9))) (q (q (w 0x17c6018833b0be2 0x23be0f1834f11dd 0x233248cc1710f95 0x249635488cd890e) (w 0x17423bac1e30ee9 0x17d427245d1890e 0x24d60cd8494925b 0x250623d893b8906)) (q (w 0xe942f6831d085a 0x253e03983a89297 0x17123c6c1e30f19 0x255c1ea45c58ad2) (w 0x257e1b088f692af 0x1f2a4b0c0b301cd 0x127a248c491091e 0x15bc14c4979890e)))) (q (q (q (w 0xb944a0497b89ee 0x25f61a783a69283 0x25fe13888870949 0x9ba4c0c7b90831) (w 0xd3c1d249838216 0x261639783c30512 0x11524c3c36d0749 0x24c447549898542)) (q (w 0x2636214847a9317 0x263e17b82f30629 0x264618c800509ed 0xe5c1cd806906bd) (w 0xd7c4c885889327 0x26561cb839b00d2 0xf52145c3330516 0x2666056899785d6))) (q (q (w 0x161c04182ab04f9 0x1a8c1cb8993069e 0x20a13ec6ab0d32 0x161e352828706ca) (w 0x12b4255806f06b9 0x266e05683d49327 0x23da4cec2d70629 0x26861ed899f86ce)) (q (w 0x161a2e3c4f90b8d 0x2b41ff458785be 0x1ecc20d49a39172 0x1eec20d47b389ca) (w 0x9fc14089a2934b 0x268e1b3808305d6 0x12b44c9806f120d 0x2b445c406f8956)))))) (q (q (q (q (q (w 0x66c13f8494934f 0x10a44c6848300aa 0x117415e845680ab 0x97c10581fc9353) (w 0x14fc06a49ab84c2 0x26b6055825e8a7f 0x13924d7c55504e5 0x124427349b18fe6)) (q (w 0x26d63a586a69367 0x8aa4bec07312f9 0x5b412549b783f2 0xfdc1fa82869373) (w 0x120c18289349377 0x14ac0bb493588f6 0x2cc4cb451d8a3a 0x1d9420e452b8cca))) (q (q (w 0xf6c4dec337132f 0x184a295c6a10a56 0x39c318803f0212 0x2cc4dfc0ed0cca) (w 0x1994350852b1383 0x26742b887f88a57 0xec414882f31387 0x27161bb83370b72)) (q (w 0x1192295c52b0d3d 0xfa41f685c58b8a 0x107420f8157056e 0x21043dc849f0946) (w 0x128a4e3c93f0eaa 0x121c4e3477b8ef6 0x1a8c22183371393 0x11c24e5c6a90d32)))) (q (q (q (w 0xd3c16584ab09be 0x193405483d307aa 0xcdc20e49cd87e2 0x21bc3dc89cd139f) (w 0x1f3c49487550bc6 0x1a7c4e586a70846 0x10724e5c6a90cca 0x1aaa4acc3f112b2)) (q (w 0x14ae29586a11396 0x19324abc0a912ad 0x3b43328957020a 0x14ae350869f0a56) (w 0x7fa4abc14908ad 0x272e11982310412 0xf6c33289c11379 0x14ae34f86a10a56))) (q (q (w 0x3ac1d4802d0bfd 0xd6c040839c8bff 0xef41dd82869383 0x26741c884aa877b) (w 0x1fe42908571084a 0x10741d783b109be 0x1efc3dc848f0e9e 0x24fc3aa89c70bc6)) (q (w 0xe4607f83370f9e 0xa24290c46708a9 0xb2c16f872f050e 0x108403749d188f6) (w 0x10741f484df13a2 0x1efc3dc8485006e 0x1d544e3857f0bc6 0xcdc22187cf127e))))) (q (q (q (q (w 0x15fe233898880df 0x1a8c352895f00dd 0x14ac355867f0d32 0x1be34e86a10d3e) (w 0x13d408f81d104e1 0x8fc11e807500ee 0x146c049826f01aa 0x18c42d683d50aba)) (q (w 0xeb41de874f05be 0x3fc1c8869d00de 0x1a6435186a5066e 0x14ac35086ab0cfe) (w 0x1be221869f08da 0xe461f483af0831 0x15ac23181d109f1 0x243c486849f0946))) (q (q (w 0x243633f86990d46 0x243424282eb08f5 0x3fc20e83e907da 0x24fc42089290fe6) (w 0x13a42ae87550f72 0x1a7c29586a1066e 0x1be03786a7085a 0x1cc61c383010e61)) (q (w 0xf6c35083370c11 0xf3a037c52b00de 0x245c4e3460986d6 0x243622186990d46) (w 0x266a0abc1570b89 0x121c48645c585c2 0x12b248bc6a9066e 0x13e40ba84c703d2)))) (q (q (q (w 0x262633f86a30a5e 0x15ac1f484c509c1 0x128c0c784631312 0xb3c4878473093e) (w 0x1a8c3f68337090e 0x17cc2e984230d32 0x21bc3e785e30eba 0x245c35386a91252)) (q (w 0x1bc29586a10d56 0x138624d84e680df 0x267401b84f70aed 0x14ae14889c10632) (w 0x245e279852902e9 0x26263e785e30955 0x265a4e8c45f08a9 0x274e1f083371262))) (q (q (w 0x133a037c6a100de 0x135425e42138426 0x119c2c3805489ab 0x206c3e1898480ab) (w 0xc1417f83ce8b0f 0x27561808286930b 0x25e24ebc0710191 0xfa44ca49d9866e)) (q (w 0x1d544b185810b22 0x12fa4cac3370522 0x55a4edc4cd03ee 0xe4425183ed0516) (w 0x121c4ec899512c6 0x1d742e985a3066e 0x55e3aa85910b02 0x1a82145c33712d5))))))) (q (q (q (q (q (q (w 0xa2c350439193a6 0x26d2145c75d0b46 0x26524b5c2890522 0x1aa402a86a7138a) (w 0x19fc34c86a313b2 0x1d742e986a1094e 0x267c34e87550b02 0xe4434f828b07b6)) (q (w 0x159202ac45f00de 0x267413e85750762 0x1a64351846d12d6 0x25140ab427d894e) (w 0x1a8c19b827d0d52 0x1604253867f0d32 0xfb41f487550b22 0xf6c4cf869d0d42))) (q (q (w 0x1bc1c8869f0516 0x7e44b4405580aa 0xe5c165857280df 0x18220abc35711e2) (w 0x9f64a089350506 0x164420c832d02ad 0x55e3ae87550b46 0x39a145c2a308a9)) (q (w 0x184c0548391808e 0x40c08486650c9a 0x15ce31880ed01f2 0x2542304c3810ee5) (w 0x24c43e840cd819a 0x2cc3e94935875a 0xe5c1a783d90126 0xc8c1938289005a)))) (q (q (q (w 0x1a7c2b988ea8fa7 0x15434d83ad126a 0xba419545738d42 0xa8c4c388470086) (w 0x15c416a4935877e 0x1cc06642d58ff2 0x24c1918289073a 0xe143b940cd81da)) (q (w 0x10c19349518716 0xa8c3be87cc92d3 0xa2c42089748efb 0x1aa421785a7090e) (w 0x1df41968935083a 0x1aa22d3c69f0d42 0x1e1c24284870b2e 0x24c42d3842d0eba))) (q (q (w 0x15cc35080550d36 0x107419e82d48ae7 0x168c16583c5019a 0x1fac41083b1075e) (w 0x24a40ab875d11e2 0x1a6c34c86a30f9e 0x1372066c35700aa 0x169e2618157846a)) (q (w 0x336492846d0199 0x16c407f80e70cc9 0xf1420e809301da 0x24a43ae88210b46) (w 0x39a3c3c0550d36 0x19343328935814a 0x3b42d8810501fe 0x33419687868b63))))) (q (q (q (q (w 0x1a7c2b9869d06ae 0x265a066c6ab0d42 0x25a43094573865a 0x1d742d1841d0686) (w 0x9f23c3c0550d36 0x16c43c3427d85ca 0x15cc02a869b05ca 0x1a6c06689250b62)) (q (w 0xf52066c6a100aa 0x1d0424145739376 0xe1c30445b185d2 0x1d0646083d48c13) (w 0x1e1e0e881d309f1 0x7c24b5c08901b1 0xb2c19349758402 0xd3c4788043130f))) (q (q (w 0x2096412829d0106 0x1322041c29d0105 0x1a822f3c5690bce 0x2414c498b9316) (w 0x265617e88c28533 0x268e1b389a30ee5 0xc9a4dac0b7123d 0x274e02189c585d2)) (q (w 0x277619683430c26 0xe924a6c3631299 0x1dfc41240838106 0x3f44df48258d4a) (w 0x277420e88250c26 0xd3c1b183c50126 0x1a7c3aa85470106 0x15434d869d1346)))) (q (q (q (w 0x262c1d680cd0d42 0x1a844c58765128a 0x9fc3af4083924a 0x1d7e3c0832a819b) (w 0x7ea412c0890d2d 0x243c45849258416 0x108c49f87ed1082 0x121c02a86990d46)) (q (w 0xa643ad47ed8d52 0x20643e787eb0736 0xcfc2b587f90ac6 0xa661f683e9082a) (w 0xa1a2b1c2e51335 0x257c3be82c30b8a 0x10bc3f686a70516 0xfa41ed86a50ac6))) (q (q (w 0x1a7c1f8864d07da 0x1a6c350808307c2 0x107a2e2c6ab00aa 0x19fc34c86a30532) (w 0x168c02a86a10106 0x105448642998eba 0x1fb424386a70532 0x171434e85630d52)) (q (w 0xfa41ed80550d36 0x19341f0869f07da 0x1aac350808307e2 0x158e0f688948533) (w 0x1fb42438343138d 0x19fe35486990d46 0x11c08780e30731 0x19fc3aa86130b22)))))) (q (q (q (q (q (w 0x1a7c05480550d36 0xf4c1a785c50d3a 0xf6c05483d505ca 0x199402a869b0d3e) (w 0xfc432686ab0532 0x20c1f083e907da 0x17844e640e38d42 0x1aa4211892910de)) (q (w 0x193405483d505ca 0xf8434f83db07e2 0x15434d86a10106 0x38c20a89c88b8b) (w 0xf5417286a90b8a 0x1aac14c86650152 0x19341ed86990d46 0x20c1f0869f07e2))) (q (q (w 0x268402a869b0d42 0x1a8404183e10d3e 0xcb417387d281c7 0x168c2808591083e) (w 0x38c34e875d0eaa 0xf8434f80550d36 0x1a744a280830d42 0xdb202ac6a101c6)) (q (w 0x10c19440838702 0xa6600c832a81c7 0xa1a290c29f0a41 0xb9c39945c58606) (w 0x19361ab83988c27 0x156350893100a9 0x1ca233fc357072d 0xb2c2dc46a3853a)))) (q (q (q (w 0x1a9602b81148b73 0x1ad2354c10b0c65 0x294059864f123a 0xb9c49086b08fa7) (w 0x23ac3e983db07aa 0x1a543db81bc8fdb 0xff240cc1c3039a 0x1d9601f86150eca)) (q (w 0xff4327810f0c29 0x1d7447585a307c6 0x1fb435a876501ce 0x201407543e38fa6) (w 0x1ad435980b305ce 0x181c43684010806 0x1f4e1f0880a8ecb 0xf8a3f6c18908fd))) (q (q (w 0xcdc35843e38eca 0xbe41bd82049163 0x2f405d81550326 0x121c23f86be8327) (w 0x5b40d74205890a 0x24362ae827086f7 0xf6c1f083d50d69 0x24c61f8880a923b)) (q (w 0x10724a2c1cd1015 0x1aa448685ad123a 0x72c00c801d0c0e 0x1adc02686b10672) (w 0x16f2303c03f0c2a 0xe9c1d583ad0512 0x61c13045bd880a 0x181e30387b68d53))))) (q (q (q (q (w 0x120a3dbc3e10f79 0x404319491d8852 0x139c2fe855d04e2 0x193c35a83e7040a) (w 0x29400f80210166 0x81400f8818840b 0x257e04880ea840b 0x1d9401188191061)) (q (w 0x181c10280e701da 0x206630383270d6e 0x81407380ed07c5 0x26ca4c5c6b70c0e) (w 0x9bc1388155047a 0x16b42d2855d0fe6 0x1ae434086af083a 0x39c35b863301da))) (q (q (w 0x1ad24d0c607040a 0x8141ed83e10ff6 0xed44d049a38d6e 0x268635b8633076e) (w 0x2064196898b1346 0x1d963b286b69033 0x221c45d48199032 0x75435f898b84e2)) (q (w 0x43c1ea861505d6 0xfc41f0864f0d6a 0xf8c3b289a107b6 0x181c10280e701da) (w 0x1adc40c86b1066e 0x994131812c840b 0x181e04d84f687c7 0x1d96137820709c9)))) (q (q (q (w 0x1d0a40cc23d04dd 0x82c13042db85b6 0x10844e8474384be 0xe241c084ba9343) (w 0x268e03d86328713 0xe224d9c18704bd 0x13c19543898852 0x271e1c08368937f)) (q (w 0x2726450814d0381 0x81433349cd8312 0x239e25388e693a3 0x24ee4c684291275) (w 0x7de0fb84cd0979 0x6e22d4c5a911f1 0x103406b49dd8286 0xa7c14349df812e))) (q (q (w 0x1d94035816e853f 0x1fcc0d780d30962 0x157429c851b0bbe 0x22ec2ee85d30baa) (w 0x1cc2418899106a 0x10b41a78133026e 0xf6435083a90e2e 0x13c1ed87311172)) (q (w 0x1b6c3cc801b0032 0x19cc221870f0e22 0xcb4016879d0ffe 0xf62069c8890646) (w 0x1ffc3ce83a30032 0x19f2099c8890642 0x177c2588717080e 0x78c396826d0aaa))))))))) (q (q (q (q (q (q (q (q (w 0x20d41188233046a 0xd3c09a8483111e 0x22e41ec8897085a 0x6c0218019009e) (w 0x20cc190812f0f3a 0x4cc3ff88890546 0x1ffc1518298826f 0x111c33442999112)) (q (w 0xf5444c8093016e 0xd34181830108f6 0x14c3ce87ff0f4e 0xc862538443085a) (w 0x177429c81370361 0xb42d888991176 0x10b41908323064e 0x19cc1a188890886))) (q (q (w 0x23f41a64321894e 0x1ffc3e682990f4e 0x23022eac79d1112 0x223e1e783d9118a) (w 0x223c1b383210cf9 0x20e402985d51066 0xc863ce88890ffe 0x12fc27381e310ed)) (q (w 0x11fc4a585d5890a 0x4bc0e181ba90ef 0x212c22788bb112e 0x20d43b487351082) (w 0x22d42f585f30bf2 0x19a443b88990856 0xa2418f80b7003e 0x24c14c83a51066)))) (q (q (q (w 0xf641ed83870716 0xa1c1b0832d079e 0x20e43ff88890f3a 0xd1c3ce888905ce) (w 0x222218fc889068a 0x1e7218fc31f12d2 0xe1c1e9484b87b2 0xb9c18f4877850e)) (q (w 0xf4218fc79d1112 0xc8c19587310032 0x222441c888f85ce 0x23f63ff83a50f3a) (w 0x23044a5c3010699 0x23f414e831f1096 0x222441387ff1112 0x22243ce82e70f3a))) (q (q (w 0x131c26287ca9097 0x177c23984ab02e2 0x169c25544c59092 0x174c2ae85df0e8e) (w 0x4340ea88bb0bba 0xd0c14383bd0586 0x1e743cc88888e8f 0x19cc41c87470602)) (q (w 0xd841a7831f0c22 0x1ffc3ce83670cfa 0x1d1c17383228e8f 0xd9c41a88991112) (w 0x1d1e42587ff0f3a 0x1314227812f0a45 0x22ec44b85d30e6a 0xb7417781d50642))))) (q (q (q (q (w 0x16d4143846308c2 0x1d1c144829d0746 0x19f441a8343090e 0x212c1a7836706c2) (w 0x22243ff88391132 0x19d433586630f3a 0xc8618f86110ce6 0xa1c291c3030b61)) (q (w 0x11ec3ff8839053a 0x23822d8c88b1112 0x120c0cd85b1108a 0xd9c1b0842d08f6) (w 0x222c3ce88890ffe 0x238439883a48e8f 0x175421647998ee6 0x2dc241847f0cd2))) (q (q (w 0xc041438951003e 0x222c1ec809307b6 0x1dcc3ff8799053a 0x230441c879d1112) (w 0xc84445874707b2 0xc86221879d1112 0x17b22eac4850945 0xa8c41c87cb911e)) (q (w 0x11fc2e985d49097 0x6c421785d58e9a 0x1e72447c28b039e 0xffa4b4c88905ce) (w 0xf541b083051376 0x1174217879908fe 0x22e43e6883911ea 0xcac00d879d0532)))) (q (q (q (w 0x19e43ff82a312d2 0x6c23ccc8890642 0xb0c44745d58baa 0xcb41ea8301050e) (w 0xa8c195802d0f9a 0xc7c30888391172 0x225c00d879d0532 0xa8c4b4832b009e)) (q (w 0x222419086790ffe 0x1f2a14cc799025e 0x19e4151829906c2 0x22243ff88390642) (w 0x212c3ff42998f3a 0x230218fc79d1112 0x23241e783218602 0x1e74444879985b2))) (q (q (w 0x1b2c24289488f97 0x78c00f80b708fe 0x22e41ed84bf0126 0x1e74445877312a2) (w 0x23f414e87cb050e 0x101c41c87ff1112 0x17ac413484b8532 0x1f2c143884b0856)) (q (w 0xa7418f879d1072 0x1f2e3ff888911fa 0x209a2ddc5bb089d 0x25e2425c4dd0716) (w 0x174c0998327065a 0x212c22f84490e6a 0x1f2c41a88990512 0x23f4173831f1066)))))) (q (q (q (q (q (w 0xeec1d3879d1112 0x3cc3eb41338ffe 0xf6c1fa8659116a 0x101c3ce8889104e) (w 0x226409982350532 0x222c24b84828267 0x1f2c216879d0266 0x1e641434133863e)) (q (w 0x1ffc47e829d0266 0x4ce444879d1072 0xc7e44487970f39 0x131447f85551205) (w 0x21e42318461112e 0x1b6c44484870b6a 0x1c5c1a7868b0e1e 0x1ffc3ce813306ce))) (q (q (w 0x20cc1778299080e 0x2b4365865901e2 0x20d41ea8093016e 0x20cc21685b11132) (w 0x188418f82890546 0xd9c444832d068a 0x1ffc0998361050e 0xa6420388390f3a)) (q (w 0xbbe3ce88890e82 0x2224177829d0f2d 0x2224173879d0ffe 0x10c44442ef8f3a) (w 0x14e439581b0863f 0x13c22788970b7e 0xa24016831f026e 0x1d1c41a8323064e)))) (q (q (q (w 0x101c44487cd1066 0xf2c3ff83670532 0x4de3ce813305de 0x3ec2ee80d30fdd) (w 0x1cac14e832d1176 0xd1c3108897005e 0xa1c44483cb0e66 0x20e41b082ef0602)) (q (w 0x20cc3ff879d026e 0x101c09987471132 0x4bc2ea40d38532 0xcb422a88f5085e) (w 0x1ccc00d80d30586 0x1cac14e83cb06ce 0xd1c3108897005e 0xd841778301050e))) (q (q (w 0x20e43ce87ff0266 0xa642038889026e 0xc04143829d137e 0xd8417783cb026e) (w 0x1ffc444879d0266 0x232443b40d39072 0x4ce1d583a70576 0x9c209bc04b01a5)) (q (w 0x2cc42d42998f5e 0x8ec44a42ef81a6 0x6741058268863f 0x3b4039831e8797) (w 0x18fc045886d01ce 0x220c09b82ef01d6 0x8ec42843f581a6 0x12fc1e984c307b6))))) (q (q (q (q (w 0x78c0f6871706ce 0x21b407380ed07ea 0x3ac31f885b0116 0x34c441813705de) (w 0x9840f1831e87eb 0x1b2c262c80f092f 0x3b4436863f07ea 0x3ac07380730116)) (q (w 0x34c0d1888305de 0x68c26243f5826e 0x3ac31f807301da 0x34c09b86cb016a) (w 0x7041148260898b 0x3ac2628205101e 0x1b2c09b81a3016a 0x125c31f44c581a6))) (q (q (w 0x37404586b7101e 0x3b406981a300e6 0x16c405880ea8b63 0x1b2c09b84c50f22) (w 0x8ec3f244c581a6 0x16d63f382728b63 0x1314365886501a5 0xe0c4ea44c5826e)) (q (w 0xae42dfc3d907aa 0x175627f88c70573 0x1c4406982e70166 0x83c0fd472b87ea) (w 0x6f239ac4c10976 0x2304352c01f0d4a 0xfd406980eb01d2 0x7c0e04741826e)))) (q (q (q (w 0x3ac05287408e8f 0xca23a0c13701a6 0x130438b47978ef2 0x1f8c10f81e303da) (w 0x10ac11d82730aaa 0x13fc07682a30746 0x70c00f802301ce 0x1cc0df81c10e7a)) (q (w 0x34c04586b70c7e 0x13143a0872b0f22 0x9ba262c13707ea 0x3b43ccc23b0fce) (w 0x1adc31f80730f3b 0x1e4406987410116 0x131639584c5025e 0x7c27f82a31391))) (q (q (w 0x13143d7c0e70042 0x1cac3c887410116 0x4de069813707ea 0x216c1fac96101a5) (w 0x1cae069804b098b 0x13023a0c3670981 0x1f2e1b384bb041e 0xd9c3e581fb0981)) (q (w 0x1f5e0c289aa8f97 0x3ac03985b10c71 0x6fc0e081c3003e 0x3b409b840501a6) (w 0x34c0f6804b0e56 0x2d43eb47e390d6 0x101406987e30d8a 0x1f8e10a885b026e))))))) (q (q (q (q (q (q (w 0x22e400e80230381 0x1014373885b0fc6 0x262a3f1c1370806 0x1e7431c47e583aa) (w 0x4bc02580eb00e6 0x34c39582ef0fc6 0x14ea395c137080a 0x21b4177879d8096)) (q (w 0x101437380d30e56 0x8c2395c1370806 0xb9c2ea47e3828e 0x4dc201808b0dfa) (w 0x34c395805101d6 0x3ac1d183d88bab 0x24417384ff00a2 0x34c395805101d6))) (q (q (w 0x175606980b30baa 0x1cac028802101d5 0x29435247e781a6 0x3a407587e7118e) (w 0x1a96069872b00a2 0x78c0f684c10e19 0x1ad431e80730b62 0x62421581850d92)) (q (w 0x272401184ff0746 0x34c39580510116 0x10042ea86f70d4a 0x70c07681370806) (w 0x16d611d85b48fcf 0x13fc01181c1025e 0x1440e187e70546 0x22c35a863d00e6)))) (q (q (q (w 0x175420186f70d4a 0x34c39581370802 0x16ec11147e781da 0x130438681ed0846) (w 0x534215812303f6 0xa243d282a30746 0x624011870b09fe 0x6fc0de86c9025e)) (q (w 0x1cc02887e7107e 0x1bdc352808b0d6a 0x4dc20085d50806 0x22c3d780d30e56) (w 0x1442ea86f70d4a 0x4dc20184010e56 0x1343af413781a6 0x216c15180d3029b))) (q (q (w 0x5840a444ff8f22 0x18f222ac45508ba 0x42c31e45bb8476 0x1cc3cc863c8bab) (w 0x1a962ea879501d2 0x1a92395c60101d1 0x1c0c06981350b76 0x13fc45581370d3e)) (q (w 0x34c045872a8d4b 0x1a9435a472b8f22 0x4043cc46a58e56 0x1adc05281350cb2) (w 0x39c039808b0c7e 0x1e44069860101d2 0x4dc35284010d42 0x1ada27fc4ff1156))))) (q (q (q (q (w 0x1f6407346019126 0x34c05980d3061a 0x21ec2d846a589fe 0x22e40e5810710d6) (w 0xfc00e801b0c42 0x1cc045886d0c7e 0x220c26282ef01ca 0x1a8427f80d30d4a)) (q (w 0xc1424a44c5826e 0x1cae433824a8d4b 0x78c0f682610d89 0xbbc07280d28ebf) (w 0x1d7c0e585b08f2b 0x186c45c810910d6 0x18e401f801d0036 0x1e54039808b040a))) (q (q (w 0x34c373869b05de 0x101420184ff026e 0xa8c22e4109898a 0x34c0268108898b) (w 0xcac15c83268213 0x4241fa84fe8573 0xfd615082868213 0x13b227fc2a308a9)) (q (w 0x13b609a81730846 0x1a7c27684830e15 0x8b2276c1370802 0x52c091815d03fe) (w 0x13b435a875f9396 0xa243d282a3085a 0x7c049838f0656 0x2c420086c90042)))) (q (q (q (w 0x4dc08480dd0166 0x6b2276c4a701a6 0x15343ea8795839a 0x93c20081370d3e) (w 0x1a7c049870b02e6 0xe9a3ccc1370802 0xc0c14383630776 0x4d43cc87af88fe)) (q (w 0x230419587a70f4a 0x8400f87e1071e 0x2cc20086c90d3e 0x2c409b810901ba) (w 0x1e9c3d747a581a6 0x78c11a88568f4f 0x1e6409782330462 0x24c07688c10f4e))) (q (q (w 0x1b24010801f0fc2 0x2cc3d286b50162 0x1004069810901ba 0x2cc20084ed0e1a) (w 0x73435044ed81a6 0x24c2234799826e 0x4dc05886cb0d42 0x111e276879901a6)) (q (w 0x120c210873704e1 0x1a8408480ed026a 0x153239bc799026e 0x11fc04c848510ea) (w 0x1cdc35b877103c6 0x7c08480dd026e 0x29432c87030042 0x1e6406980b10d96)))))) (q (q (q (q (q (w 0xa24460832d0886 0x8422387150656 0x22ac27680d30166 0x34c0598021117e) (w 0x111e242847e8133 0x16d205cc0b90229 0x14ec10244ed839a 0x20122dac0d30132)) (q (w 0x6b239bc09905ce 0x3b427647a58a72 0x16d409a810900e6 0x18fc200863c89db) (w 0x1a84200869e8b6b 0x1cdc2da84ed0d3f 0x7b410e44ed826e 0x34c27680ea8e6f))) (q (q (w 0xa2c38d44ed8132 0x22fa3d3c43b087a 0x8ec28247af85ce 0xe8c12886d1039a) (w 0x1af403980ed0656 0xb9c45c86430d4e 0x3ac09b853b0f5e 0x264069810909da)) (q (w 0x125e07684968a0b 0x15742ecc1cd0bb1 0x22a40b984770b9e 0x16d416580ed092e) (w 0x1084011810900e6 0x14ec22a82e9115a 0x4dc15180d30132 0x13b428288ab117e)))) (q (q (q (w 0x1adc20086b48b6b 0x1a7e09b869e8f5f 0x1a7c2da87791201 0xa8c45f83290f5e) (w 0x13b43d385051156 0x26606980990a76 0xa8c45f87971201 0x141629881ac89db)) (q (w 0x14c637784050e21 0x16d616382bd0751 0x26406982ef01d5 0x1a7e3d684dc85df) (w 0xa84143838b097e 0x10ac1de872908a2 0xf4c04585310f96 0xf6417582471192))) (q (q (w 0x34c177810901ba 0x18fa3bcc09910b6 0x11d23cbc639080a 0x87c2a0889b090e) (w 0x5cc3cb80730476 0x21ac0f6813711ae 0x34c177808b10da 0x235416587790132)) (q (w 0x42406e83d905d6 0x26442d80d305de 0x150424b88a48a83 0x1cc42d83d90046) (w 0x22c436810901ba 0x26406982ef0f2e 0x150609a85e4892f 0x10bc2a08455115d))))) (q (q (q (q (w 0x82c12f818b11aa 0x4dc46b81e303fa 0x21b408480dd00e6 0xe8c1a780d30116) (w 0x125c1b3886b05de 0x13720fec09910b6 0x9a4091821108d6 0x84c1ff827f08aa)) (q (w 0x5fc21783d50182 0x98412e818b0046 0x42406e813703fa 0xe8c1cf80d30116) (w 0x125c1b3836105de 0xc7a06ec09910b6 0x22940f6810901da 0x125c1b3886b01ba))) (q (q (w 0x22c436807310b6 0x26406982ef0f2e 0x8c426c83a68133 0x6cc258812f069e) (w 0x15342a587d50bc6 0x264070802d0496 0x235c0b980d30212 0x78c3b840dd826e)) (q (w 0x264070813701ba 0x22bc21180d30212 0x21c40f6872a81bb 0xb40b980dd10da) (w 0x22bc09b88d70132 0xf541ed88b481bb 0x34c06f801d03fb 0x17cc42d80990212)))) (q (q (q (w 0x22dc1a784b10bbe 0x26408480d301c2 0x84e43588af0846 0x229410981e31011) (w 0x26406f886b01ba 0x26206ec0d30212 0xc1424042138036 0x1252177c2df07aa)) (q (w 0x97c177847d0342 0x235421680df0426 0x38445b836701ba 0x216c04c810901a6) (w 0x37443f88d48427 0x216c45b8367085a 0x424069809901c2 0x5b439581b281bb))) (q (q (w 0x21b409a81ed01ba 0xb410988a50ebe 0x21ac457813711ae 0x34c07088b706ce) (w 0x37642d80990212 0x84e31084050c35 0xbbe08480ed04e1 0x34c01f82130396)) (q (w 0x128218fc13711ae 0x10bc243845708be 0xa841d4449791aa 0xc1414383bd0a83) (w 0x6c4097849708fe 0x15542ac874d1082 0x14c4070802d063e 0x73c45c801b01ba)))))))) (q (q (q (q (q (q (q (w 0x4dc46b803f0426 0x37c1ec836107aa 0x42404c885b003a 0x5b443040dd81a6) (w 0x3860e5827081bf 0x37206fc0df04c1 0x2660698099009a 0x37604c81370fbd)) (q (w 0x210444284470945 0x1f942ac816d0dfe 0x42407680e110c6 0x100c06e81cf0132) (w 0x2d44af40e18686 0x121c2e488ba826f 0x84e19684a2839f 0x221423f8327090a))) (q (q (w 0x5b40b988410dfe 0x3b413888610ab2 0x73404c88830212 0xdec130431f81ba) (w 0x16c42aa81e30e9a 0x37a1bdc1cd0bb2 0xf541c1836b03f2 0xdec35982e704a2)) (q (w 0x1b1c05a80eb00e6 0x11c31d81cd063e 0x3b406980e10c3a 0x2643c888830212) (w 0xae2023c40301ba 0xe0c1ea40df85ce 0x22ea070c25106d6 0x2cc3c8431f8686)))) (q (q (q (w 0x220a1bdc09901a6 0xb41bd879101be 0x26420186fd008e 0x28402980b8808f) (w 0xc283850d0076 0x92c003806b09de 0x261a001c1ad049e 0x5b4446403b865a)) (q (w 0x32c00181ae8143 0x2643c883bf0fba 0x34c34586db01ba 0x9c42aa87690e9a) (w 0x42407680470f32 0xcb430283268007 0x221423f84850946 0xc0b681730e2a))) (q (q (w 0x3b413885591082 0x37404c88830212 0x220a001c0470f32 0x203406980b50ff6) (w 0x2e604c87910006 0xb4130822901d5 0x4bc0d681b102da 0xdae1c1836a86f7)) (q (w 0x8ac0fc82e704a2 0x1d342aa82ee8807 0x220c05c840306f6 0xc4068791016a) (w 0x37402387990132 0x1f6c07540b981a6 0x1e4406980b5044a 0xb406f42ef8132))))) (q (q (q (q (w 0xbbc130816d10c2 0x220c08480ed0172 0x11c3cc871101ba 0xc40680d3016a) (w 0x34a05cc0990f22 0x11c04c87dd0fb2 0x11c05c8136808f 0x1e440698003101a)) (q (w 0x79412540038132 0x26615e82a8808f 0x120a05cc4230959 0x1842069c47d05fe) (w 0x186a06ec0330072 0x42606e866d005e 0x186a09bc2910631 0x2241cc41e5866e))) (q (q (w 0xaf645380548553 0xc5a177c0790e89 0xb0c26e42ff866e 0x228c274437b8582) (w 0x12143bd872e8807 0xcdc241847d0596 0x5d427a852c888f 0x13be05a8260892f)) (q (w 0x97c283c0190379 0x14b633b812c8a1b 0x115a152c9a90549 0x5740dc45318852) (w 0x227c12f454b82c6 0x2c4365454d82f2 0x172616883148b63 0x195a2efc0b504bd)))) (q (q (q (w 0x97a2f2c3e107e2 0x181605880e70036 0x22e232bc4230d79 0x130c488472b803a) (w 0x1dc62f288428e8b 0xe9a3bcc4870cf5 0x1040de477b811a 0x141a3cbc1850f23)) (q (w 0x96e12d8261033a 0xfc433889990c91 0xd2a3ccc3db07c2 0x18ba1a4c34904fe) (w 0x21bc239434b8216 0xb441e347ad9252 0x1f5624389428f5f 0x11ca3e9c0030fa5))) (q (q (w 0xf8433847d982e6 0x1924081862e8fb7 0xb1c15d874a8fbb 0x26342148522858f) (w 0x11a422b452385d2 0x148c174893a8fbf 0x1f8617583688a47 0x111e33981cd088d)) (q (w 0x6b408481c300b9 0xcec18c41b38366 0x37602e861101ba 0xa240de84470cc9) (w 0x11f40cf88810cda 0x111e29184290306 0x5b40c589470cd1 0x19cc24280d30f32)))))) (q (q (q (q (q (w 0x78c2238597092a 0x14dc0d944478852 0x19940ad815f01ba 0x62400a852d108a) (w 0x4bc336816d0336 0xa1c15087e081bb 0x130433b848301a6 0x6ce21484470bde)) (q (w 0x148c144800301b9 0x115c011898d1102 0x6cc0c1852d08d2 0x10a422384bd099a) (w 0x11544b8852c81bb 0x11740b081890306 0x6ce06e874b0852 0x120c16588f10ce5))) (q (q (w 0x12ec1b28671069e 0x1d2c23382870996 0x10a40d980d301ba 0xb9419340dd8cee) (w 0x108c3b7893e8367 0x18e41d986e6888f 0x1c541d9864488ab 0x191c1d9871688cf)) (q (w 0x17be00d81b88a47 0x1ea2332c1ff0455 0x17bc0df474b8312 0x1dbe06e867c8bdf) (w 0x6fa3ccc07d0c5d 0x20f20b0c16702c2 0xa443cd41678096 0x147c000813e8f37)))) (q (q (q (w 0x11942e085c30a4a 0x19ca000c43502a6 0x4fe3d18611021a 0x271a0a9c9a30d65) (w 0x10f42bc4525873e 0x105e20684168af3 0x1932154c4110551 0x104c2fb45c18812)) (q (w 0x103620687928bef 0x25aa326c4111381 0x101c3aa46b38822 0x179e21c85e68f27) (w 0x125a16ac27705a9 0x41449844978232 0x17c620985f08f47 0x1eda248c4370921))) (q (q (w 0x104440f47a98802 0x104e209852a8823 0xbfa204c4090cfd 0x10144e742ff880a) (w 0x19fe20289628a57 0xf22d7c40b0b5d 0xf4a01ec4f10a12 0x108c225450987b6)) (q (w 0x1f8617282b88f6f 0x22d22cbc43f0b2d 0x1e0a3f2c5a50fe6 0x7c28347e78046) (w 0x1e6e19b879a8fdf 0x10b23ffc04b1269 0x12419448058972 0x171e2e384649013))))) (q (q (q (q (w 0xcee310833b0dd5 0x203623e80d30929 0x1e0a152c2a508b9 0x12e41ec480f85d2) (w 0x170437c481f885e 0x11da413c7170e06 0xb24007483385a2 0x12ae1ab84aa8593)) (q (w 0x20d6037815b136d 0x4b241cc43b0259 0xe14267483d83e6 0x20fe1b384ba899f) (w 0x13da3f2c7e50a55 0xbac128484380ee 0x97c132883c9097 0x7cc12c485184c2))) (q (q (w 0x1e1c2b5425984c6 0xeac15d88c290af 0x2ac12c485b874e 0x20340cf847c84b3) (w 0x21960a3822a90c7 0xc9a284c34f0a11 0x1392433c01b0046 0x17cc3a2c3c50e8a)) (q (w 0x21ae3aa875d0a8e 0x19ea436c2910cd9 0x1f8a06ec67d01ba 0x7b410f48718116) (w 0x9041218838843f 0x21de4bb890a90eb 0x21e600f80231171 0x4b243dc7f309cd)))) (q (q (q (w 0x4d4358487f8dde 0xb4438148838de2 0x1e431d48858dd6 0x5cc35f463b8112) (w 0x18ec0a948898d5a 0x18ee388812c82a7 0xc5a38dc71b0259 0x13a229bc1af0a6e)) (q (w 0xd9c09947a58f4a 0x120c40282608267 0x201612880b70316 0x9c2445c4d31215) (w 0x3dc31f488d839a 0x8ec07b826e911f 0x5de0bb824a912b 0x10e40a88207023d))) (q (q (w 0x226601c86ea912f 0x1e7c35f81350e45 0x5940ed479f8362 0x12fa02dc05f00b6) (w 0xc3ae416583f2 0x11bc23d86fe83b7 0x11be1658421090a 0xcdc37380cd1281)) (q (w 0xfa42b440cd865a 0x218c0d0850c8ad3 0x14360c3847d101a 0x13a2451c7870bd1) (w 0x229e2ae88a58006 0x1be4453885904e1 0x138627089969153 0x1242455c75d0be6))))))) (q (q (q (q (q (q (w 0x5b4157840303d2 0x1214237847d0e5e 0x1be421086870dae 0x11be001893f0f7e) (w 0x127c48784451385 0x1c0413e86e708de 0x1efc42086fb0dae 0x1bdc0668003127e)) (q (w 0x108422186f90dfe 0x1e1c100817684fb 0x129c21385b30a5e 0x1bdc066876704fa) (w 0x22ac1f083ed07d2 0x1a1c37d84e90a06 0x74c0e880030886 0x229c137850d0d8e))) (q (q (w 0x73434e86f910b2 0x33621086ff1152 0xfb41f482070bcd 0x121c45a84e304de) (w 0xfb41f4856a84fb 0x17cc487827c884f 0x121c3ae85550ba6 0x81c45184c884fb)) (q (w 0x108c42c827c888b 0x1be400186d7019a 0x9f60b6880c819b 0x15a2237c2eb0905) (w 0x73434e456987da 0x15240bb480d8a1a 0x1e1c42c826f0402 0xc37c81cd03a2)))) (q (q (q (w 0x152629786870df6 0x10942d988a9114e 0x203436340cd819a 0x22a437f8421019a) (w 0x1f5415b8766819b 0x81c3c38427067e 0x216445a84e304de 0x76c00186f90be6)) (q (w 0x121c34386fb0dae 0x109637c885904e2 0x10922d9c1470bdd 0x3360668425914e) (w 0x20c2337c1530cdd 0x155413846878006 0x96e0c2825a901b 0x6ca451c365050d))) (q (q (w 0xd0c373861d0092 0x9b2456c32d066e 0x230e2ee88af8aba 0x1c02463c1f9100d) (w 0x264c16d87731146 0x127c4ce84df0dce 0xaac3b382b7055e 0x15ac2bb8589115a)) (q (w 0xfb41f485490dee 0x15742f083db07c2 0x24a445588410f7e 0x1bec36b893f09d2) (w 0x75430e80cd0dfa 0x1a7437c88590006 0x33637f88a9039a 0x33436381870f21))))) (q (q (q (q (w 0x18740e6869d0386 0x33637f88a903aa 0x6f216dc04501cd 0x1094066449f8312) (w 0x109644d8472819b 0x6f226fc3e10839 0x15bc14d4549809e 0xbac402429b89ee)) (q (w 0x178605288ce8b13 0x70230ec18504c1 0x50c3ef469d8096 0x1be624387ac8d8f) (w 0x1d1237ec2af0891 0x6da380c7f31042 0xd0c26f41b7825e 0x1d1604284ea89bf))) (q (q (w 0x15820ddc16d0375 0xdfc03180050566 0x106c20e84e505f2 0x2f405d80d701aa) (w 0x143c28087b90be6 0xfc4126854f0ed2 0x14fa031c407012a 0x2ee203809f07c2)) (q (w 0xc9a05ec33d10ad 0x20c217cc7331296 0x26c275433d839a 0x1d1603f874486ff) (w 0x1c023c8c1730805 0xae23d6c3e1013e 0x1f7e2418881003e 0x1eb604f87e90f59)))) (q (q (q (w 0x201628f85950771 0x215e0cb819f08fd 0x25d242cc1730495 0x228e127824b00d6) (w 0xb5c14683330629 0x5da454c5770ad6 0x14bc3c3817783d2 0x1a5c3c6824c9157)) (q (w 0x9c42aa85110ed2 0x108c25848ad813e 0x235e146844891ab 0x26b2332c1410cc9) (w 0x142c05148fd830a 0x9e41ce40a389e2 0xf84272450b84ea 0x244611b84f291ff))) (q (q (w 0x792051c0370145 0x11a422d41e58686 0x24c6018875a88b7 0x6f2496c3e11259) (w 0x250e0bc893583ae 0x1e661c781530f31 0x6fa4a3c03901b1 0xf124a4c1d90282)) (q (w 0x1d8a1c9c5470726 0x4d429a476385e6 0x1d541c987588a6b 0xcc430439391d6) (w 0x7344b3494b8396 0x257e175847e92a3 0x1e224b0c3e10c3d 0x15aa3ddc52b0f76)))))) (q (q (q (q (w 0xe4a1f5c3ef07d6 0x78c2cc4393813e 0x4bc11a823087df 0x1ad24b1c1b104e6) (w 0xf1a37bc6f70112 0x24a44cb882105e2 0xad42f3496787be 0x25ae0ae845692d3)) (q (w 0x113a4bac1ed0b31 0x121c37949778522 0x1954131887e930f 0x52e0af814a9317) (w 0xf5a4c6c3e10e15 0xd4c2b043d787b6 0x268e0cb812c9327 0x17c23dbc1350f6d))) (q (q (w 0x23ea2f8c2d1012e 0x4bc0b549a981ea 0x5b424284fa82d7 0xd2e07f834a89f7) (w 0x1f7407c80f50c59 0x1896312812c8fbb 0x190a4d5c3f10ca9 0x261c27349c18766)) (q (w 0x31c1c68070938f 0x211423f40c5818a 0x187c04f8616871b 0x273e06c80d5005e) (w 0xea21e8c0ad07a1 0x121c49749d58546 0x27861a1860e925f 0x1462233c4670dfd)))) (w 0xfc3c04519814a 0xfc04580e88f03 0x17c162800e807f 0xf80b2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,95),(7,6494010606653822582924),(29,113808983597131),(30,193138595101796551330933891078),(31,968374535937319057),(35,1414162722278776874),(42,11677712430),(45,62870562861605474578579596),(49,2028481140682241370808809882378269),(55,73450729886136926427529384),(65,133055538471123),(76,128108541427911),(80,1360181105307025455),(81,14955417426364607916704153666395979791),(92,13651113095330943262770),(93,29319808793396580555415574),(94,2028481146123219314910669719347234),(98,6936786507619185672332),(102,1753174),(105,129207784546474),(110,1040418382992457758),(111,1026941125456511118),(112,8929210537655118815386),(113,114363102445713),(132,927828394320977935),(143,14905419600110310195234),(153,8966144560948835467414),(155,100949106390486919353589774),(157,2842945),(158,10847144907794660253702),(159,10604380193),(165,126455515504777),(166,113812742340767),(169,117659958239255),(171,134155989614649),(176,128104850071694),(178,1099011913835569335),(179,102816149790879),(181,8560118009301033877543),(183,2170465435547780508135207559380998),(186,1342104577880981547),(187,777516413888008653463013933100),(201,25942769225122153660684405521057138665577108447258),(217,1058466322915647630),(219,792729753094307879),(221,792729752825872427),(231,58830046756912),(237,413),(238,11879694480),(239,129204361674894),(242,113259362132049),(248,282280554095039643588122443794),(251,133605830910133),(254,1711488268481282155),(258,12215115830),(265,202324166148144),(271,11437499272096421175318),(296,120410617757883),(299,11437373169657520209951),(300,842273747780321437),(301,102816284008621),(318,129207784276011),(325,1044962122311327951),(329,2028456387322359838346025126608914),(331,12027664488512367419398),(332,265738769112760346),(333,252565762575990229080561827846),(335,8523422699330979070151),(338,1040455773099507878),(340,12617969311018801094687),(348,8412701699742960402574),(350,93698170950993854387904562),(355,1094503917571219657),(356,15637741705),(361,1486237360290627659),(362,32040223946947669793529928),(363,1486246157188956235),(365,788217906391629969),(375,232749654376484134973912326158),(380,995409330659524750),(383,1504255607157899278),(388,8486475169637231820950),(399,1657383493254381585),(400,121509928083611),(413,113259362123857),(414,6308618272),(420,14027440272),(421,10603995169),(424,133604757135541),(430,12470404365078758055954),(431,12470512453668838203410),(437,133055739773139),(445,134154445988024),(447,117570471193471488694116358),(452,1094503917571219669),(454,1058460824954568874),(456,932333094467485841),(457,240188780772735502077399400479),(478,125358889951436),(485,103915862761628),(488,990912328639266973),(491,986403780672307293),(497,1026924631440031901),(501,123314123386407213708361757),(503,98412599402522),(506,8523422700980582056135),(509,14832844956),(510,12986944728738331623441),(513,51681006338090),(516,12618090910408166268998),(518,10551947470165694996494),(520,1012721393541574235948188950542),(521,31243321878943707634555287773012210295862385197087),(523,12765561280205473407007),(530,1914089222441812010),(531,15052993577442286829634),(533,15705358563),(534,16242229475),(535,16242262243),(546,35365286531782855188946978),(547,4243233078744483151910),(554,963883576465236046),(557,127006881947814),(562,1621353597059530792),(563,128657222615129),(565,128108541313192),(567,129207784661162),(572,436900847076180048),(584,32946327961798488759795746),(585,15906717868),(586,15906472108),(587,19949416053143706691321862),(591,129204428857486),(597,13651113095330339184727),(610,1040455773166624934),(612,1675403390463148084),(615,134706416476340),(618,8966135552647921811606),(623,12986944728738532950033),(624,14019962396866335088672),(628,3539038),(629,1751936541212688390),(630,8523422700980246069390),(631,986391134678106271),(632,1787965338231652358),(633,14315123789751604543522),(634,1823994135250616326),(635,1842008533760098310),(636,15089887040847405711394),(637,8744526850458294542350),(638,3449143),(639,8523413693780991590574),(640,3514655),(641,3547451),(642,1445681871819456550),(643,96768768688283),(644,120406858768467),(645,1540282755446235158),(646,129207784399023),(647,3514653),(648,3383583),(650,2810143),(652,113810192195741),(653,3547423),(654,262473513392659557448776220706),(655,14499591248083033849922),(656,127008761307337),(657,133048558100567),(658,119861331779735),(660,3186987),(661,1585320401323024416),(662,810742502202261534),(663,3350827),(664,1094503917638443174),(666,3800452647788931833870),(667,232756908816962640674497576974),(668,3547439),(669,968374535870169230),(670,3579091739248066756640),(671,240188780772685932243049463830),(672,1040450275608436886),(673,1292563332980850710),(674,3547447),(675,3514715),(676,113811266068650),(677,101716571013289),(678,842269349196808334),(680,12987232960764153921616),(681,10551929453568162258970),(686,3547457),(687,133606502392039),(688,247613398103517356855681761286),(689,4243016880121228558358),(690,14647165200672710262850),(691,3219787),(692,14942313113000029519938),(693,15052993570294320398402),(694,21476155448),(696,3187019),(697,8412701696994047139994),(700,128108541313191),(702,102266997989527),(703,127008761372873),(704,3514703),(706,3187027),(707,8377170021388453065394537611518026),(708,129208053096635),(709,436899197002973215),(710,1062978718636040394),(712,3514711),(715,15772459234),(716,51681006338074),(717,423388948615282714),(718,2028478672963555933725056765018140),(720,7785513054),(723,127557845295161),(724,13356541721272637874250),(725,21140242540),(727,481935743771099215),(728,87421577068602),(729,127005875372207),(730,128107534688406),(731,1860046026913366058),(732,12323339328593695793231),(733,119852807692343),(734,532377691032703401500782886926),(735,8412701700842472407194),(736,12618090910408166268950),(738,1067478470241165512),(739,259998239548003133278107533346),(740,100949253964441708053258310),(741,2973999),(742,126456253759655),(744,58830180974640),(746,119853277724705),(747,59378997002272),(748,1441182120482701337),(749,3023201),(751,986391685037899935),(752,87971601817745),(753,3449203),(754,119857237205085),(755,35365286459720864111280180),(757,133605831188693),(758,1040450275608510671),(759,11812593830),(760,32342123337914710390710289),(762,3121246),(763,10551893412126692425745),(767,6774859662702258768415708425093199),(768,12214599737),(769,10551974489564368805902),(770,103366643679391),(771,123615100291544634567647238),(772,1058466323519676623),(773,87971601694747),(777,120410416423054),(782,102816284008602),(786,810742502202146832),(797,98967590600800),(806,12618090908207934595091),(811,8486321992267675230262),(818,73146875104243433854066857),(823,963870386419318807),(831,53332488683599),(835,393248),(843,10551947470165694996502),(846,96218677297311),(847,9003056061843550683315),(849,8966104026902922125513),(850,15906611372),(852,1058448728716075162),(857,10551929453568162258958),(867,127008761045161),(891,8043744286519219970071),(892,58830449524778),(894,13208337187768711716937),(896,126039482614137331198418970),(909,1035926881885814886),(916,1094495120471548102),(917,1094495120403939471),(918,11678122033),(919,1504255607157899334),(920,125359158403281),(921,113813011112078),(922,1094498968359354550),(923,11437499272096421175334),(924,2629919),(925,11843233051280771596310),(926,129204361674911),(927,1558298803491651610),(928,1094498968963571890),(929,102816485294234),(930,14351864157160289329175),(931,96218408771726),(932,837722313356206107),(933,129758144102575),(934,3383599),(935,1585320401054597151),(936,8486484160886587252763),(937,10551974509357457203214),(938,3506270),(939,2842718),(940,423355959239458838),(941,423355959239426062),(942,3383390),(943,8929260061856581927062),(944,29319698112917294823981078),(945,32039965665507388009103366),(946,1711543786435682336),(947,436900846807679008),(948,3383611),(949,711647912471961630),(950,3481959),(951,1058472916629209118),(952,14631010397),(953,1058466873409683663),(954,100615380738099),(955,1094495670428688586),(956,128653464543262),(957,972895731106365598),(958,127008023118031),(959,1026937277300465809),(960,111611168940177),(961,1035945575932575886),(962,1058448728514674830),(963,1842027226665984034),(964,175925618925600),(965,232747236229651964539936358414),(966,101167351095319),(967,108205613165563492789141574),(968,481936841134981167),(969,28723388447),(970,166029410254886),(971,102816149790865),(972,819741999438946327),(973,31133418919791602167971862),(974,968374536943952026),(975,747786514375139103323181146126),(976,747772005199160331514836926478),(977,436900846807416861),(978,423364756406353958),(979,125908511481958),(980,436899197003104288),(981,29319698112943136233275424),(982,1032536902406401418325934956575),(983,104576031423286146071388186),(984,1044962122311065775),(985,4280081525947692154912),(986,932341340871843994),(987,108203104088588605979025455),(988,3514721),(989,3579082724899838877728),(990,3579091739247529820192),(991,3481935),(992,3121473),(993,3383643),(994,3416379),(995,2580767),(996,3121499),(997,8966135553749580988598),(998,1040449725382910154),(999,3440734),(1000,53332421574688),(1001,436899197539975200),(1002,58830852178000),(1003,1089973926376104090),(1004,13355929156955920621615),(1005,981871586695684126),(1006,86871888371745),(1007,8670996659618042208458),(1008,8670996655768945770638),(1009,1040432681274695830),(1010,481938492617252896),(1011,1035945575932321934),(1012,172635338530842),(1013,3449175),(1014,129758144315567),(1015,11812593819),(1016,1040432131183337622),(1017,3416445),(1018,932341891634380959),(1019,963869287847886934),(1020,14315123807345938333762),(1021,120960977592474),(1022,96218006151322),(1023,96218006151325),(1024,133606032556210),(1025,16309330098),(1026,247614909629780805311978291224),(1027,12617998514),(1028,936862535235526801),(1029,3579091739248066691104),(1030,27649245216),(1031,1058472370632253582),(1032,96217939001494),(1033,932341340804694166),(1034,1094504467595583658),(1035,216198623187435534),(1036,175925417476121),(1037,3383631),(1038,2892111),(1039,8634098664021563957402),(1040,3416411),(1041,2744607),(1042,86441553801713007995387935),(1043,103372086783084842814472214),(1044,1040432130981970062),(1045,1040443126635159694),(1046,7896143326083057901743),(1047,8929260079443331440723),(1048,6308626464),(1049,13355924648408021327914),(1050,73450729886136926427553966),(1051,1053905541636317280),(1052,124806650757288),(1053,981870487116439579),(1054,8412557571359201657000),(1055,1099011914909573335),(1056,3481969),(1057,123615100178952994213257234),(1058,15906513068),(1059,14295900304),(1060,3383659),(1061,129207314825403),(1062,792727553399988360),(1063,2974017),(1064,68915671624569631903293594),(1065,3121515),(1066,102816753819802),(1067,129206173704365),(1068,1414189110826254383),(1069,8412710711340798935190),(1070,2028404386284037923462673126932486),(1071,247607957051759260403119570950),(1072,216198623455870990),(1073,129207784317098),(1074,1040432681274720431),(1075,13960339627),(1076,121510196510876),(1077,8965919312239735300122),(1078,7600770183740147687454),(1079,3416427),(1080,8523364137141049614495),(1081,13208332681418425950255),(1082,124806986391724),(1083,73450582312183786861117594),(1084,133605361377451),(1085,27985281116),(1086,15772434587),(1087,927840490828922958),(1088,15772434575),(1089,8486430115490425069607),(1090,981897975645864011),(1091,3023169),(1092,8633913996085943459883),(1093,1094498966815842487),(1094,21475221536),(1095,6442721311),(1096,13651108582383788974135),(1097,6442917943),(1098,175925551685657),(1099,14905496164052754554914),(1100,927794302950825999),(1101,3481963),(1102,13355960682153647882282),(1103,103915594293390),(1104,96218677321870),(1105,6368958896100904042723409526079528),(1106,432),(1107,321),(1108,4549806655356813774617112810719870451108642882),(1109,67963150245877619886192060354712141858),(1110,55617339620463924637597727),(1111,29058596912),(1112,927841585306673206),(1113,1058466323049865370),(1114,25502244956),(1115,1035946125889749142),(1116,1094495120404332698),(1117,202317320814640),(1118,3449191),(1119,1040449725315760270),(1120,13960339611),(1121,24763629616),(1122,8412710711340798976150),(1123,133603280773303),(1124,120410617782426),(1125,99517681959056),(1126,7181418588),(1127,87971601793169),(1128,1094477526070509718),(1129,1094477526070542490),(1130,13651108587333000773682),(1131,13208337187768711635017),(1132,119311374598343),(1133,1094495120471548054),(1134,175933538566176),(1135,1094498968963555482),(1136,1058466322915647686),(1137,6715398548333900587023),(1138,1094498968359362743),(1139,124807925784691),(1140,2842911),(1141,436900847076180000),(1142,59379802308640),(1143,133597307232307),(1144,53332421525578),(1145,134702725243058),(1146,127007620407462),(1147,14765744338),(1148,199018786078794),(1149,86441664356061815668711446),(1150,103366643802269),(1151,208914994700379),(1152,1040449725517127830),(1153,21476286496),(1154,52782396858391),(1155,1526756559844163590),(1156,936862535235395729),(1157,1099011914909311159),(1158,29058531360),(1159,1657384043413250121),(1160,117269494108169190139822114),(1161,986376289995956366),(1162,986375740105826446),(1163,247605539200129040543652315170),(1164,145657470096019569166547312004427082432546),(1165,1657384043480358991),(1166,1094503917571096746),(1167,1094503914618151066),(1168,436900846807670816),(1169,126455716888743),(1170,103916332564659),(1171,3468397745861227175958),(1172,3407966),(1173,436900846807285789),(1174,63778184740955),(1175,63778855829596),(1176,3468343687822224572433),(1177,29058596896),(1178,788225053955334286),(1179,423370803921633306),(1180,113810125045910),(1181,1094503917571113162),(1182,113813011087519),(1183,3473502),(1184,1058470171944542412),(1185,842269349196734606),(1186,3579091739248066682912),(1187,86441664446142054620454934),(1188,824254950418817166),(1189,355810211904356369),(1190,133605831139541),(1191,118761685827607),(1192,1657384043010449455),(1193,87421510336545),(1194,423369154989801494),(1195,8560329705972183711912),(1196,3984933620767533563933),(1197,1950088878576943126),(1198,8486475169637500305608),(1199,129758144454826),(1200,981863890114289680),(1201,792372905794208177751364730894),(1202,51681006272538),(1203,3579091738697572548634),(1204,289712427452832603640900894772),(1205,1044962122311082153),(1206,69521204589668203077492895),(1207,127008761110697),(1208,133605830877365),(1209,8560329705974331457736),(1210,517965638153986074),(1211,13208332681419566997542),(1212,202317321011280),(1213,252563344724350999822212415494),(1214,118761684885527),(1215,57179973746720),(1216,15827743316089871466576),(1217,175928370462745),(1218,130306826453197),(1219,128656685768782),(1220,522480785271013458),(1221,62266653421680964301078556),(1222,1053962166686457949),(1223,12322848430735546228806),(1224,67963555842068352477073370509482319890),(1225,19109680895795185690677187267669409798),(1226,1026942225639629000),(1227,436900847076114464),(1228,129207382007965),(1229,120960977551517),(1230,6775141880085588885621298107613254),(1231,133605428519127),(1232,127006881423459),(1233,1026919682966642856),(1234,11843246596168608317472),(1235,1094495120404332701),(1236,86441775194167088290963478),(1237,927827291655610446),(1238,103366643761309),(1239,226503153811488),(1240,27985346652),(1241,1058449279075868826),(1242,1094503916765667511),(1243,1094477526137757862),(1244,172634801659954),(1245,1026942225773822109),(1246,436900847076106272),(1247,113813011087535),(1248,1035883995898519639),(1249,3724368744495445259213762556098501381221564482),(1250,129206576603278),(1251,1711496515086417998),(1252,1035927981598785678),(1253,1089973376687325334),(1254,1058472368484507790),(1255,5801308944721869864786460504481814),(1256,12214255646),(1257,129206576603281),(1258,1040450275608486038),(1259,66498742345067553988231308),(1260,1657383493724545103),(1261,133604757168309),(1262,1040428282691272873),(1263,10551947455322220896270),(1264,702640713217220636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2463378,get4 s2463378 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2463378 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225a02cc1690591 0x8543cc405f822e 0x4de207813682d3 0x26a2162c40b0b91) (w 0x43c2f042c9880e 0x17260f98876881f 0x171a26fc40109bd 0x46448b45c7886a)) (q (w 0x3c607885f08bc3 0x18a203c4070a7d 0x46c42e406381ea 0x17c620087ac8a7f) (w 0x24b2205c40b0f5d 0x101445444018802 0x1e6600e80e0880b 0x11e20cdc19b0259))) (q (q (w 0x121c38a447983ca 0x1ebe43686788f5b 0x203a285c50b0dad 0xa244a7485d809e) (w 0xa5e2b7829690db 0x25722b7c16d049d 0x48c332487786c6 0x225e04a824c8ccb)) (q (w 0xff23d0c7a10cf5 0x5e409648a981fa 0xba41c689c482f3 0x245e01181bc871b) (w 0x21e40de85070e55 0x127e020849e8e57 0x2112496c10b0c69 0x6f423f8327033e)))) (q (q (q (w 0x67e0c482e9009e 0x19224a7c0ad0ae5 0x9c24d4c0b10156 0xdd416a45058a0a) (w 0x11ba16ac3c7078a 0x3fc33643c78312 0x20c41f084e088df 0x322270c75d0be6)) (q (w 0xb943c1420d841a 0x278e0e18506938b 0xdb414083810611 0x46c08e84b08613) (w 0x220443181bc93cb 0x23561ab88d490c7 0x218a184c309116d 0x8c07048638312))) (q (q (w 0xbac07045df8bbe 0x8400c878293cf 0x27ae1ed83ce93d3 0x27b6086810b0c19) (w 0x27be33d840b0cd9 0x19da4f8c5eb07f1 0xd6c4c9467781fe 0x9bc3ba824c86b7)) (q (w 0x5e22a7c55b0a9e 0x5e60df81c102c6 0x24e22cbc43b0b2d 0x2dc07047758166) (w 0x1fee05987fa81c3 0x243249cc1cd0361 0x7342504993839a 0x27d62f984e493e7))))) (q (q (q (q (w 0x19ba070c2e701c1 0x404320416982d2 0x27de0ea81ce8cdf 0x27e62ac88410941) (w 0x27221fac3f50e51 0xbac3bb49fb830a 0x27fe0c5847e93fb 0x280631a81010ca1)) (q (w 0x1c2a176c2fd05d9 0x20841e28a03916a 0x19ea502c0030fe6 0x281e338866d0b5e) (w 0x2826001809f0789 0x1baa2a8c0030aa1 0x3fc38a446f88de 0x1bac086861a9417))) (q (q (w 0x188419d89f6941b 0x19c0f849f78e2a 0x105c3e488b483e3 0x1c0c38a88850ce6) (w 0x1f26505867a882f 0x102c3abc0030ead 0x283e07b862c8817 0x18e2466c0031199)) (q (w 0x42c3224a118216 0x1ee4508841a9427 0x17ea508c9c70bf6 0x280c19b89819302) (w 0xc4754a158006 0xcdc4c088b4942f 0x1f2650b87c90006 0x21aa29bc0330a6d)))) (q (q (q (w 0x1cea1f7c00307de 0x1cee001889500f2 0xfe23f4c7e90e01 0xf0a435c27f0502) (w 0x5cc42c847711de 0x21243e1876905a2 0x41c31048598006 0xfba44ac9ed0c7e)) (q (w 0xc144f843ef813e 0x1fa22afc55f0852 0x1fa62aa85570ed2 0xcbc19987650bcd) (w 0x265c2ae87f306f2 0x13a449484010fa2 0x75431448ef8006 0x27b62fa8a029303))) (q (q (w 0xe9440d82890589 0x16bc45a834f0be6 0xc3f449f1866e 0x280e2d2852a8fd3) (w 0x121c38a8a1309c1 0xc49487f309ce 0x286e2af8a1987b6 0x28321f7c3ef0cd9)) (q (w 0xc37584e1081e 0x23bc449826e89c3 0xc274855d01da 0x23be00d80e69127) (w 0x11fc477889309c1 0xf0c1658277040a 0xd3c1e2809312da 0xc494882112ba)))))) (q (q (q (q (q (w 0x25741c183f9060a 0xfec50c84a707b6 0x235a270ca1b10d6 0x92c10185e7056e) (w 0x11ec23f842102da 0xc1433f840106f2 0x19ac33982cb059a 0x28241e183f90cf2)) (q (w 0xc1ed834f0706 0x21ac27083ef12ba 0x140c41088bd1432 0x286c27489290f9e) (w 0xb3600184a707b6 0xde645a88590be5 0x11c44ec82891341 0x206c4248841058a))) (q (q (w 0x121c19b85f30bf2 0x17c21f7c2d1116a 0x138628984018f8a 0x17542f8c003132d) (w 0x1ba4381833707b6 0xc2c342cd859a 0x17560798a0e8b0f 0x1baa20bc7c9082d)) (q (w 0x1eb22fcc0031422 0x24a43f984e70cfe 0xde438a47c98006 0x73408587a890b3) (w 0x21641bc8645066e 0x216650a870286f3 0x102c08780450c15 0x260a305c9f70e2a)))) (q (q (q (w 0x10642d6855d0476 0x182c1f78645066e 0x15426c8871040a 0x17e420b885906f2) (w 0xfec1d683db0abe 0x1f221bcc003059a 0xeb42fc83ad07b6 0x120220bc3db059a)) (q (w 0x22dc116816d0972 0x65435888a30116 0x139c11a823b047e 0x157428187f31306) (w 0x106c40585ad0b4a 0x1bac37686390216 0x228a0cac003094e 0x74c0e8826f0476))) (q (q (w 0x13a441887c50aba 0x11fc0b680031252 0x106631f870f094e 0x106620c840f1129) (w 0x10641d683db0cfd 0xf6c1d6819507f6 0xc1417e8379082e 0x656166838707f2)) (q (w 0x70c0e6874b00a9 0x27c07b87e904e2 0xf6c38186730c7e 0xc1c383f9060a) (w 0xde41a588ea86f3 0xeb41ed8417032a 0x1ba20cac003059a 0xb4447c42cd866e))))) (q (q (q (q (w 0x19b407d861a86f3 0x10665098714882f 0x120629585870b45 0x1f7432c80f30ce5) (w 0xd2c447867289d3 0x17e619b866c8b0f 0x17d600185f5138d 0x16bc43784c30b51)) (q (w 0x16a61688929125e 0x182e1bc88531169 0x16a23e4c3db13d9 0x1f0444645a98006) (w 0x1fa602580248fbb 0x1c52405c92d0d95 0x22c26a48318b5e 0xaf2429c96d03f2))) (q (q (w 0x130427e860103c6 0x1adc418834f0f9e 0xaf6001842b0e26 0xb441e187c313e9) (w 0x216600186eb0e2a 0x1ff226ac52509a9 0xfbc3654871814e 0x23f21f7c6c50da6)) (q (w 0x1782438c8710182 0x9c4239823703a2 0x53c2ae884904de 0x271c41c85fd0be6) (w 0x68c4ed88fd04ca 0x261c37986ed0842 0x17cc0b685b6829f 0x23f405f89c704c2)))) (q (q (q (w 0x1ac4237814f0972 0x21c421086f3130e 0x1c520a7c3db07de 0x5e426e45b78c16) (w 0x36447f802d0986 0x16b42d2851b0fe6 0x1204168867b0a56 0x16dc1a580030876)) (q (w 0xe94039845308a2 0x10841ed89db074e 0x2fc30e417990e2 0x182e25c88fd0903) (w 0xfbc3058179029d 0x8ec29e414f87b6 0x1bac35886390216 0x29c3f441798006))) (q (q (w 0xb40f285bc8a7b 0x2341a5802503b2 0x2fc09685b713ba 0x23f413282530a7a) (w 0x134418384bf02f2 0x10840a783ad077a 0xfbc30589db0876 0x134c4db414f87b6)) (q (w 0x182c0a78165028e 0x11ca0a7c3db07de 0x116a0b2c6f3130e 0x1b1c09641438286) (w 0xfe414288fd04ca 0xfbc0a785eb03ee 0xfec176819507b6 0x73419b81ce829f))))))) (q (q (q (q (q (q (w 0x1b1436986cb00aa 0x42c2ec41798006 0x5942e786390aba 0x1084055825f02da) (w 0x231c02a86eb0d62 0x1eec31043ef8006 0x15543a681af0066 0x103c07681cd04e6)) (q (w 0x137411a877b018a 0x2ac4038015096a 0xc0b6805513b6 0x11441f788c7135a) (w 0xfec0a78179074a 0x1762019c3db032a 0x1ac431c810b134a 0x1e220d7c0030dd6))) (q (q (w 0x1c543008379109e 0x1afc2ec864486f3 0x168c2ae88491066 0x3b41bc841b0b5a) (w 0x2ac12f80c502da 0xde600183ad0842 0xfbe00183370631 0x231c02a8379035d)) (q (w 0xc1c1d689db07b6 0xcc001843b077a 0x6541fd814f02f2 0x2ac12e403387b6) (w 0x53c0bc80330972 0xce1ed819507f6 0x794446840f08dd 0x7342fe81cf0aba)))) (q (q (q (w 0x1bac379869b138e 0xfbc4578582839f 0xe9426e8289046a 0x9840e684b9096a) (w 0x16dc073802d0036 0xde600180550842 0x16c0e6810910c1 0x984180816d0036)) (q (w 0x1dec1c184b907f2 0xd2c02a819502f2 0xc1ed84210b6e 0x5e40e7846906f2) (w 0x8aa1bcc3db032a 0xfbe0fc8875028a 0xf6c0ca817906f2 0xc207847886f3))) (q (q (w 0x11be4c985ac88b7 0x116c23cc34b1289 0xeb40d785b70006 0x30406180bf06f2) (w 0x98c41c83ef00aa 0x10840bc803304ca 0x53c1ed819507f6 0x1f7445a40338006)) (q (w 0x98e1ed81ce8187 0x1884168833b0a6d 0x5aa1bcc0030e2a 0x14e413981ad046a) (w 0x7942a885ad0aba 0x5fc096846906f2 0x7740e6800d02da 0x1814087825f01da))))) (q (q (q (q (w 0x360018055014e 0x1dec25b896b09b9 0x5fc09680a788d2 0xa14055825d04be) (w 0x98c0fb800d03ee 0x231c14283db02f2 0x30a0b5c3db02f2 0x1ef20d6c715112a)) (q (w 0x79444a81dd8006 0x15420781cd035a 0xd3c3bd41ad8006 0x18a212ec7150b5e) (w 0x6c4a5805b13e2 0x29c130437982da 0x16c09f8378814f 0x97409680a70036))) (q (q (w 0x6b4001805503ee 0x25bc096405b84ca 0x30413281f700b6 0xa14131816b017e) (w 0xf6c0bc83070602 0x73401c82ee80b7 0x1adc30086730c7e 0x3b433f80a78006)) (q (w 0x6bc0fb80ab018a 0xc46383ad00aa 0x231c02a81af001a 0x3600183ad03ee) (w 0x19cc31f80f7014d 0xa141ed800c814f 0x26c4299400d860e 0x130c22c812f0362)))) (q (q (q (w 0x4b425d81cd08d2 0x39401683a10a4a 0xc02a81f701ce 0x31423c80a6818b) (w 0xc0e783ad00aa 0x7e426a88e4814f 0x99406080a7018b 0x5e402d800d017e)) (q (w 0xcc2f583f9050a 0x6541ed886b029e 0xc3e4400d87f6 0x16e3dc852a8067) (w 0x16a2006c00d0065 0x29e36286d307b6 0x1c5205fc1850a79 0x53e1d685a90cfe))) (q (q (w 0x16bc50583370b15 0x25741a78831140e 0x21ac17680bf029e 0x17ac1fc85f5060e) (w 0x340ca80a70856 0x16a05fc3db07f6 0xc2d787550832 0x5ae4ae814f869e)) (q (w 0x5ac268814f0975 0x17d405f82bd0856 0x2fe006886b07b6 0x53e0fc8481118d) (w 0x73c09f837910b1 0x2ac060806104c2 0x1bc463814b0242 0xf6c44589b7106a)))))) (q (q (q (q (q (w 0xd3c48584c303f2 0x10ac0a7805511ca 0x2fc42980c50006 0x21ac0ca83fb014e) (w 0x17ac1fc83070602 0x36019800d0856 0xce1c1838712b9 0x1d742d1880b0a55)) (q (w 0x6541ed86c50d96 0xbf418289ff0006 0x342af803307f2 0xc4de400d90d6) (w 0x186337865a8067 0x19ca037c0030b35 0x196438a862101e2 0xc06a40a78e06))) (q (q (w 0x30600180d8817f 0x107a062c003072d 0xc20d40d58006 0x35e00180d681b3) (w 0xf1206dc00301b5 0xc1e140f18006 0x5ae001841c829f 0xe720bcc0030735)) (q (w 0xc1cc41958006 0x6be00183c8835b 0xc620e7c003062d 0xc18a425d8006) (w 0xaf6001831a84c7 0x1e2a176c0030eb5 0xc1fe42ef8006 0xc1e00188fa85fb)))) (q (q (q (w 0x168218ac00312a9 0xc3e743178006 0xc6e00189288633 0x24fa1bcc0030ea9) (w 0xc4ce43878006 0xe660018990872f 0x1d621cdc003126d 0xc4c7439d8006)) (q (w 0xf0e00185fe8743 0x270a1e2c00312b1 0xc02a43c98006 0xfbe001876680ab) (w 0x1e8a1fdc0030805 0xc3ea43fd8006 0x106e00184468807 0x166220ec0031311))) (q (q (w 0xc37c441f8006 0x11660018790888f 0xcf222dc0030ba1 0xc380433d8006) (w 0x120600187a488f3 0x14d21c9c0030725 0xc4b344b78006 0x1356001896489a3)) (q (w 0x25d2299c0031261 0xc4e745358006 0x14f6001892a8a6f 0x1eca285c0030a15) (w 0xc49045518006 0xb5600182d48abf 0x251a2c5c003124d 0xc45445998006))))) (q (q (q (q (w 0x166e0de80548007 0x199a2d0c59102f1 0x1520b4c15302d2 0x14540ca45a9837e) (w 0x16de01880c08a2b 0x15aa2dec86d04b9 0x1521dac3b5076e 0x9c444681c30b66)) (q (w 0xcbc1ef816a8b9f 0xe9c10784ce8ba3 0x208c17f420f845a 0x11ae2da846a85ff) (w 0x13da267c09501ad 0x2bc42845b580ea 0x14442d180d48beb 0x18162cc83370bff))) (q (q (w 0x15861b9806d0ac1 0x171a305c81d02d5 0x14e44b145c782b2 0x83c26e466f8aba) (w 0x19fe28d88a4841f 0x1fcc18d46f981b6 0x40420786608e03 0x3dc33e81070c56)) (q (w 0x61c450467d8c8e 0xfce2cf83f28eab 0xe6a2cfc1c30d0d 0x207412e475982e6) (w 0x23823adc33701aa 0x53a15dc2c10576 0x15c1a6475d87c2 0x1dee1e581bc8ecf)))) (q (q (q (w 0x6ba3c5c35700dd 0x146c06b479191d2 0x13c3f347a38b06 0x13c01247a5831a) (w 0x1ece17388c110ce 0x17de0e788230bed 0x26ba3d1c7a3039d 0x12dc35647bb83b6)) (q (w 0x3c225bc79f0da2 0xd5c0ca479f86ae 0x18fc41d873a8f7b 0x178c18c47c98d6e) (w 0x1f561ed816a8f9f 0x18e23eec1db0ba5 0xf9c23c407b80f6 0x5f60be893488f3))) (q (q (w 0xc5a3f3c59106f1 0x7343dd47e9930e 0x36c1898194903b 0x24cc45240db835e) (w 0x20d61f080d89063 0xe1a39cc739017d 0x121c18b483b9136 0xca416c829e862f)) (q (w 0x5aa14fc77f064e 0xcdc06a42d98686 0xc7e0ea831e9093 0x17c2427c58106f1) (w 0xb440d7485387c2 0x1ad435886bf06ae 0x1c0638084e690b3 0x93c002817110bd)))))))) (q (q (q (q (q (q (q (w 0xde4280839d01ae 0x15aa42fc31b0f8a 0x17da430c3af0762 0xfc42f845f78062) (w 0x16862d0837890d7 0x754343486d8522 0x223e079826e90e3 0x11da39cc73904dd)) (q (w 0x256c45244779076 0xe6e0f6839a9077 0xd323e3c7c7112d 0x11c437142c18582) (w 0x13221a6c27704f6 0x17cc38084e306fa 0x221c4a844c983b6 0x224e068824c910f))) (q (q (w 0xe7418a837f1221 0x2294281853f1126 0xba40c484828a7f 0xb9617287de9127) (w 0x22323efc0790b15 0xe415e4887910e 0xbbe01782ee9153 0x22be04485150d65)) (q (w 0x21a61ea886907b1 0x17ba299c0fb0a65 0x12c020813f0b3e 0xcdc22d48d78452) (w 0x1bc446a86e691c3 0x1b9e37486f50de6 0x19e438980f90c85 0x20de41b871281f3)))) (q (q (q (w 0x1f0613887c111fd 0x235633d89d90cd9 0x6b2474c3b30c19 0xc643f58a170a12) (w 0x23ae0e688ba8a13 0x23a3dec2910f79 0x2e438548ef877a 0x21b441781ac8173)) (q (w 0xa240bc80cc91f7 0xcb41f7882691ff 0xc643f588ff0652 0x2c402680e701da) (w 0x209e0fc80730116 0x20ba47fc7ad13e5 0x12be25684af0846 0xc642f180cd0a46))) (q (q (w 0xcb4201482f88ce 0x137422f80990652 0x134233882f0986 0x22c11281e3075a) (w 0x45204cc82703f2 0x97a015c02b0052 0x39c08a805d0796 0x214202cc0b100b2)) (q (w 0x1640bf80b1087a 0x5fc0158025063a 0x115c4b7843d025a 0x134073809908ba) (w 0x10bc058822903e6 0x23ec066402b83f2 0xc642c885e30dce 0x276447f405986f2))))) (q (q (q (q (w 0x130c257409988ce 0x148c04c845f09ba 0x1b9c23383ad019a 0xc640ed85e30ba6) (w 0x10bc152805900aa 0x8a4015808b00e6 0xae0f181f9044a 0x8a401581850d39)) (q (w 0x16624585e08057 0x233a04cc8950679 0x15404c833d01da 0x8a4015873d0162) (w 0x39c076833c8057 0x22c0fc802b0f32 0xecc3cd40998162 0x1a84318869b0d4e))) (q (q (w 0x26406681c1054a 0x1e6407380e101da 0x279c2ef842f04a6 0x7e404580b10056) (w 0x19ca015c22900e6 0x208c45440998fb6 0x235c0e041f38b32 0x152112c229030a)) (q (w 0x161c1128253867a 0x19dc388402b8056 0x7960f2833a844b 0x1dc218ec0990be1) (w 0x10ba22ec0b70156 0x119e26288bf05d2 0x11f2007c029001d 0x19fc2064029830e)))) (q (q (q (w 0x11f60e684a4881b 0x4b2245c3e10725 0x8ba252c15d10aa 0x12cc25c84dd0a4a) (w 0x12be0a382a4845f 0x22c42e81891051 0x20a44f444c580a2 0x15c4604523803e)) (q (w 0x5042f745258fde 0xbec1944599825a 0x1f1c18342fb8656 0x17863b888b48bbf) (w 0x18c61ce878d083d 0x1952015c02b0461 0x1db41c3423184ca 0x90412d812c8cef))) (q (q (w 0x57437781f90b9a 0x231c1fe82308d37 0x242c22983a908aa 0x136426986eb025a) (w 0x7340ae86ef0482 0x7e434d87f100aa 0x20543f44231844e 0x130c463817f0342)) (q (w 0xff4479887e87fb 0x5921fec14503f2 0x30a0b2c7950b96 0x1ba433683e701e6) (w 0x984269c0b70162 0x1bcc4c5816502da 0x984269865482cb 0x231c0b2817f04ca)))))) (q (q (q (q (q (w 0x242c21084290de6 0x1540a2812f03f2 0x1520b2c3fd028e 0x1554446827113c6) (w 0x19b407980bf0a22 0x24c05580b10caa 0x3ce03981f904c2 0x6c42680e7082d)) (q (w 0x248c0e6850501da 0x9540c280550296 0x8b409780f302da 0x201c0b281f90462) (w 0x90c43f414b83f2 0x201c10880f30332 0x7e40a588d1136e 0x52e11a883081e7))) (q (q (w 0x254c0474165936e 0x222c21588bf02ca 0x9540c5801b0046 0x19c20b2c8c7136e) (w 0x144405f89a908f2 0x2dc3c485550aae 0x15405880730126 0x7e413080190382)) (q (w 0x2c427489b7046a 0x7e40b282610156 0x1fbc0e6805482cb 0x15540bfc2710386) (w 0x95623c85568463 0x5fa1fec7ef00a9 0x2fc4d4867104aa 0x7e427482310a22)))) (q (q (q (w 0x2dc05880ab0126 0xe8c472423180e6 0x95619587830856 0x12f42e484410259) (w 0xcac12a814508a6 0x247c0cc801b0046 0x7e40b2823111a6 0x20e4400401b918e)) (q (w 0x7e44698199094a 0x17320a2c21102ba 0x222c229883904b6 0x51401080190656) (w 0x8cc116815d0422 0x3cc0fc88c70036 0xae015822a8037 0x66a079c23b0c89))) (q (q (w 0x4840074145887e 0x59608c851c801f 0x15820ccc0190a45 0x9e41ad419b84f2) (w 0x8ae21c82d48423 0x8c60e187f500a9 0x187212ac2730f12 0xbfc060425b816e)) (q (w 0x1ccc2e2832685ab 0xd6e22d867a85ff 0x3a20bc4870789 0x15f425f400f8032) (w 0xecc1f0863c894b 0x20c2269c0d502d6 0xd3c07844d98476 0x1386270875281e3))))) (q (q (q (q (w 0x141631e80790d69 0x1b2a28ec7a90ce1 0x1c0c35b863f0fbe 0xcec2fb45238ce6) (w 0xb4433986eb0c42 0xcee38186eb0e2a 0x127a2b0c2370f0d 0x754308457d83ae)) (q (w 0x35a28ec51d0b8b 0x226433945c98bfe 0x173601686028b97 0x3122fbc3e10dd1) (w 0xdac1ec45ff8522 0x22f4227436b87aa 0x51424146038632 0xb9c4a7414588f6))) (q (q (w 0x1a6e17589a68c3b 0xf2234ec9c900a9 0xbce13182f304ee 0x109a350c72d0d0d) (w 0x1a9e06c80d50666 0x596125818f02c9 0x22920c9c2b30325 0xb440e746e78a8a)) (q (w 0x1cf60b984d48e67 0x128a3a9c8c30945 0xec41f544a3839a 0x321f5c16b0e9e) (w 0x544225474f9172 0x19fc267415982b2 0x155410b826c8897 0x5cc0ed84590902)))) (q (q (q (w 0x18b4082863e899f 0x42c08086588c5b 0x108c36841018c5a 0x195c35f47898da6) (w 0x1e3602889c88caf 0xaee30482bb050d 0x120a304c7e70329 0xa1a241c47b09f6)) (q (w 0x6ba163c389058e 0x13ee1ab8389813e 0x78c3ccc7cf0961 0x1f1e0e5890c8f37) (w 0x1f6e38a883711f1 0x1bea26bc4d70055 0x10cc38287210956 0x8d43dd44ab8872))) (q (q (w 0x1f7e3e388a48df7 0x16323f4c2e90fd9 0x13c4fd458d85d2 0x17c424d87008fdb) (w 0x42c31648018d0e 0x208e3b888cc900f 0x10c32f832705ce 0x196419689e113a6)) (q (w 0xb9c411865e904f 0xae42f0482385d2 0x15430780410fde 0x70c0e681d50be6) (w 0x209c32d845b03b6 0xe4444a45e19046 0x17921c8c0ed09d2 0xe442f883db07aa))))))) (q (q (q (q (q (q (w 0x215c251859a905f 0x6423f838d090a 0x76c2e9882f003e 0x196441185e10cbe) (w 0x1e0444a44a3904e 0x19522f0c0ed09d2 0x178432c84a30066 0x70c0e6859a8bc3)) (q (w 0xbac32f845b0f03 0x8c00e85e10bca 0x19642518655066e 0x2cc274817e8bc3) (w 0x19641ed85e507aa 0x5fe2f088a50aba 0xcdc0bf88070be1 0x5fe32c84a30caa))) (q (q (w 0x232a251c02d05d9 0xbec14345e18246 0xa041dd88768bcb 0x168c40d8262900f) (w 0x7ec492820c9047 0xa8c3d385e4841b 0x209e2f683630bcb 0x1c4a252c4a509b9)) (q (w 0x20cc348482f9382 0x1baa41cc119023a 0x1322426c7150816 0x1e1c25484c98bd2) (w 0x121c023847307f6 0x229428183871136 0x1e1c26445e9862e 0x12a44b484a08993)))) (q (q (q (w 0x11c23983fb0bd2 0x140c1c3889b1082 0xbdc18b837d114a 0x2462023c4870e02) (w 0x8e417b8047056a 0x2104136845b0942 0xdf4452855d070e 0x11e2438701062e)) (q (w 0x191c085833d0d55 0x71c11f87ba856b 0x8fe15a8716838f 0x2741ce8069035d) (w 0x73a15ac3790a8e 0xf4c16583db0c16 0x1f541e7445b87b2 0x1e8c28882cb0b46))) (q (q (w 0xf3e22d809301ae 0x21ac418850f0325 0x64e1f883790a7a 0x21aa22dc67d0d0d) (w 0x20406d44a9866e 0xe5412e40db86b2 0x1fc21acc55f066e 0x8c19542098412)) (q (w 0x17a633e88528a1f 0x20c22dac5b50769 0x182e3c38317040e 0xfbc323c2b7084e) (w 0x22ec20186e50be2 0x19f439381db0ba6 0x1982355c6930e42 0x17c41ed886b1332))))) (q (q (q (q (w 0x17a438686ab0cfa 0x198633e826e8bd3 0xd0c37a88090c55 0x19f6196823f066e) (w 0x198436082370991 0x4bc2268725028e 0x18ac1448049037e 0x126c24e867d0dea)) (q (w 0x116c0e183370686 0x22f411f87210d26 0x17a40ed85550632 0x9c409d873e847f) (w 0x8fe11f87168277 0x7f647c82cb03f9 0x12fa0dcc1b900a9 0xb1222dc38b0706))) (q (q (w 0x19bc2c142c5909e 0x22c07283c301da 0x75407d86868787 0x126e24f805481f7) (w 0x16da24ec79700a9 0x1fe2018c0310b7a 0x18b21efc3dd07be 0x18fc44a834b081e)) (q (w 0xa1c14e89088697 0x694125449f8efe 0x8fa0d2c1ed0e6e 0x100411f424b8e82) (w 0x1306260823e8803 0x932077c0ef0c69 0x150c2db45e983d2 0x16de04f824c8a87)))) (q (q (q (w 0x59206dc09d01b5 0x18ae0aa81ed046e 0xf4220bc0f5082d 0x20ea1e8c2e71376) (w 0x6ae1cd81ed0356 0x8fa1cdc815047d 0x129c0ff436786ce 0x7d60fa823e83ff)) (q (w 0x8fa266c4cd047d 0x12ec11f44bd897a 0x12fe25f823e8977 0x10ba214c429047d) (w 0x12d411f442f894e 0x12e625c823e896b 0xdb2259c4b3047d 0xd8c11f436d894e))) (q (q (w 0xd961b2823e86c7 0x8fa1b7c4a706dd 0x132c11f41f983f2 0x18b645c823e8997) (w 0x8fa216c4a70859 0x237c11f466191ca 0xd461a8823e8cfb 0x8fa2f5c5eb047d)) (q (w 0x1ca411f4693929a 0x1a8e351823e8d57 0x1d7a360c7cb047d 0x129c4e546e5894e) (w 0x1c3649d823e8deb 0x1f5a0fbc1f7047d 0x20fc11f4717894e 0x1c964ed823e8e43)))))) (q (q (q (q (q (w 0x8fa393c735047d 0x236c11f472990f2 0x4ce099823e8e6b 0x8fa39fc971047d) (w 0x129c3324741923a 0xc2625383088ccb 0x382395c72b047d 0x3411f40e1894e)) (q (w 0x1d7e3bb823e801b 0x8fa1fac3f5047d 0x129c107477791a6 0x14c6298823e841f) (w 0x8fa00dc01b047d 0x11e411f422f845e 0x20e253808288f3 0x8fa233c4a708cd))) (q (q (w 0x129c1b547979006 0x1e8e4fe823e86d7 0x8fa3a7c74f047d 0x138411f469b8d36) (w 0x1f2e4cf823e89c3 0x12aa163c2c7047d 0x129411f44a7894e 0x12ae413823e894b)) (q (w 0x8fa3eac9b5047d 0x116c11f47d7900e 0x1c2c0b98794847f 0x3b43dd445b8d92) (w 0x1d4e3d687528f2b 0x102a401c8850fb5 0xeb426e440b87ce 0x59c45081e0900f)))) (q (q (q (w 0x2c412f8265081e 0x12c3bd81850096 0x2c40c2825f04c2 0x7640eb812c8163) (w 0x76602589cc82cf 0x15ba0f0c0a51021 0x8ec31a456f8a06 0x1cde37387368ef7)) (q (w 0x14445f80230fe9 0x1cc37382209013 0x1eec0e187ef1022 0x1cdc50047bb825e) (w 0x2c43dd80ed0ffe 0x1e543fe4737825e 0x17bc0e081c3003e 0x1a1a39bc04b0e6e))) (q (q (w 0x70c00f87fd01da 0x88c09785ef0382 0x18d402581ed0dce 0x1cdc05880730476) (w 0xe1c21184248dcf 0x1cde37886f3084b 0x4bc0a3845b00a9 0x1b443db86ac88b7)) (q (w 0xcfc05e47958da6 0x18ec085834a817b 0x1b2c2af86c48697 0x1eee2af86b08f6f) (w 0x14f23acc1ed0eb1 0xeb435b86330206 0x1f9c2e041038c9e 0x99e0ce82668a7b))))) (q (q (q (q (w 0x18cc10280f70ccd 0x18ce0f184be8b83 0x1ab23ffc5c11061 0x206c018481589aa) (w 0x5b43c040318a22 0x20ee34384d5104f 0x1be241fc17b0a91 0x7240d841ab8356)) (q (w 0x33c3a284f30262 0x22340e689f88263 0x232435d83bc8363 0x208c0b541c986ce) (w 0x1ac435b85c1066e 0x72435586a30512 0x232414383db0596 0xd9c33e83d30c5a))) (q (q (w 0xfd442586bb0856 0x1b041b388c9077a 0x2dc36041c98d76 0x19f42f581c88cfb) (w 0x72405b83d28393 0x18ca0e4c3670d82 0x1ab42a8824d0986 0x1d3c04980b70b82)) (q (w 0x140c1ed8367132a 0x1f2c35b88490b5a 0x17041d686b10d76 0x216c102808c8aa3) (w 0xd9c3e5855104fe 0x18ce17385518d76 0x1cc431988c10c59 0x15462a887cb0d76)))) (q (q (q (w 0x2cc19684070ccd 0x1adc45980931182 0xd9c2e085ed0856 0x1cc3e583db0392) (w 0x144a319c5510e6a 0x11fc183848510f6 0x1ca435686670c9e 0xf3442580b30d36)) (q (w 0x1cc3e583db0b82 0xc1e1b385510e6a 0xc1e18382eb0c59 0x1704272805b0bf5) (w 0x1adc31986b107b6 0x18c4e8405b8f96 0x16c26184bf03c6 0x1abc34086b90d5a))) (q (q (w 0x1adc4dd864f06ce 0x1aac0e4842b0542 0xc1c3e586bb0aa2 0x7cc0e0869480b7) (w 0x94439482cb003a 0x114c02d82050cce 0xd9c2e083070856 0x1cc35582890392)) (q (w 0x18cc35885510e6a 0x1872031c15300b7 0x54e081827f0d76 0x1aec143838107a1) (w 0xb4c23841038206 0x15c424386bf0cae 0x1ae415585210ff2 0x10bc35f86b10d5e))))))))) (q (q (q (q (q (q (q (q (w 0xbdc35882bb0206 0x1aec18d886f07de 0x1f4435a8a1707d2 0xcdc2e083ad0d6e) (w 0x1adc1d685c107de 0xd4c1be841c8207 0x40c0a987ba8393 0xeb42e087d10d6a)) (q (w 0x58409641038d6e 0x1ac42af86b682a7 0x115437541618b82 0xd4e4748620860f) (w 0x88635a85bb0441 0x19021c0c4870849 0x103c31243cd8216 0x4940958061020e))) (q (q (w 0x14b2030c6410252 0x4ac320806101ee 0x1e5a030c129024a 0x1a1a083c12b03f6) (w 0xb6a20ec711079a 0x89432d86250152 0x4940768105021a 0x2a638881290256)) (q (w 0x107602a81cd0839 0x1c441f0834b1001 0xd2e09581250252 0x8b4320823b0d75) (w 0xf4c26e839f03fe 0x200413783db046a 0x1c4421e844100c2 0x10960ed85550256)))) (q (q (q (w 0x190408580191075 0x1b3c38884250126 0x109a085c34b0e0e 0x10c4243860b121e) (w 0xd2e38886df0d1a 0x25040a285b90ddd 0xf84383834b0e3e 0xa1421d880104e2)) (q (w 0x4941bc85810e22 0x1fdc1e682858256 0x76c2aa85d30216 0x4a409287110e36) (w 0x9f41fd410b8256 0x8d440380d4884b 0x11c10e80a9017a 0x115c35d812f03da))) (q (q (w 0x10c4220843b0f62 0x42c36f868d087a 0x131c1f483790f72 0x1c1c4528545062e) (w 0x165c38f88cd07c2 0x42e20e87110d9e 0x3b4112804b1225 0x1543d8871b050a)) (q (w 0x1e5c3fb81e308b2 0x1c1c32d8721020e 0xf841f885550ba6 0x110421d88cd03b6) (w 0x4ac0928711087a 0x41e08586cf0252 0x1c7c3cb81e30849 0x4a421d810b020e))))) (q (q (q (q (w 0x191c4ec41078d9e 0x10c4470855f0a56 0x174c38886df0d1a 0xd2c343410b83b6) (w 0x1e9c46681db0ba6 0x1ee4030810b0dde 0x494058852d0f26 0x1c7c38881290256)) (q (w 0x41c21f843b0052 0x21841f74061883a 0x1a1c10380bd0f0e 0x1b7c34684311062) (w 0xfb41f480610fee 0x1c440958129024a 0xa438f83170152 0x1c1c083843f0876))) (q (q (w 0xcf2014c71107c2 0x1c440148055079a 0x137405e86fa8053 0x17cc1d683af0eca) (w 0x76c50b85f10aaa 0x1a3421e84310882 0x1843fb87110dbe 0xa4092812b0252)) (q (w 0x4fa014c711079a 0x43419e40618086 0x2a602780550c22 0xc3400d80e106dd) (w 0xcac174835a81c3 0x41c19680e2820f 0x1dac08340e38086 0x19cc1d180e30152)))) (q (q (q (w 0x245c4df40a9811e 0x17140e6804300aa 0x23c1d180a90386 0x10c3bf83248153) (w 0x1cc2c384a281c7 0xbc17641078152 0x41e083832a805f 0x14dc085c09f0f21)) (q (w 0x9ca086c61f0c2e 0x15540b781a7047a 0x71c15a8477006a 0x6c21182ed03b6) (w 0xba430f810d0c52 0x1864306862705ce 0xbc165830d0c46 0x23d4255402f869e))) (q (q (w 0xbba092c44308ce 0x98408641298396 0x49409782290252 0xbc17380230042) (w 0xca409f82cb069e 0x1cc054839f020e 0x42e0858696805f 0x154011859f0379)) (q (w 0x74083813f005e 0x161c40e402f820e 0x89c11a81c100aa 0x41c011802f0086) (w 0x137422f847c821b 0x70402a81db0ba6 0x4a61c2832d073e 0x1b2a095c57909b9)))))) (q (q (q (q (q (w 0x116c085814f07c2 0x17742e985390f86 0x15422f826108fa 0x8a409588290516) (w 0xe7c1a780730252 0xd8c2178385065a 0xca43bf83470b0e 0x10c08682cb0152)) (q (w 0x8c17482e7005e 0xbe01481070042 0x23a054c02901c5 0xe8c047402f805e) (w 0xd0c339402f805e 0x38e33d86110806 0xdba017c02f0119 0xa2430441078ff6))) (q (q (w 0x4361d1814c8217 0x332094c3a30121 0x1e92095c02f0116 0x1fd40df883f028e) (w 0x37c1b4413f80a2 0x1d9c41640df8052 0x4fc06f82810506 0x1314070819901ce)) (q (w 0x386017808b00a2 0x4fe11484530979 0x21043dc84d311fd 0x117c44685590ab6) (w 0x536080832d08ae 0x1ee426981cd0ea5 0x8bc11a888d0ab6 0x1e0c09f814d08a2)))) (q (q (q (w 0xcb402a812b0656 0x38408083850116 0xbc207877f06ca 0x134c381413f8052) (w 0x156c3e187b9029e 0xcb43b8888d0aaa 0xd3c09f82cb0202 0xbc20780550256)) (q (w 0xa43bf836501c2 0x1dfc1c1808b020e 0x1c32083c029005e 0x1f84174880f06de) (w 0xbc1a2808b020e 0x40423741078052 0x5360b98298827f 0x134c2d88715039a))) (q (q (w 0x7c1b78741027e 0x24c05989e90042 0x4ac2078101020e 0x22c19680e100aa) (w 0x2cc06f40e1805e 0x22c070884706d2 0x37e017804d005e 0xd3c039810b0651)) (q (w 0xbc06f804d0256 0x8c453825481bf 0xbc35b863f0476 0x23c411040e181be) (w 0x190a083c34f00e6 0x41e08381350bb2 0xd3c08388f10d69 0x76c2aa831909fa))))) (q (q (q (q (w 0xbc02680df0d3a 0x20243b387fc820f 0x42e14584ff0586 0x22842f0824506f5) (w 0xdea095c04d1012 0x127c095814902ba 0x10bc25983630956 0x110c3be81250216)) (q (w 0x1341cf80df020e 0x137a083c029005e 0x41a085c8bb0bb6 0xba401082dd0046) (w 0x24407082cb05ce 0x37c094402181be 0x860178021127a 0x3b406f810d0121))) (q (q (w 0x42a010c02f0042 0xdb4006402f8686 0xa1a006c28307ee 0xa446240918052) (w 0x386014812c81bf 0x1cc2083c0290779 0xa44dd410b8052 0x49601484ec821b)) (q (w 0xae2094c0290b7d 0xa441e412b8052 0x4fe0148850825b 0x15ca099c0290265) (w 0xa41fa41498052 0x5be01485f482bb 0x268a0d3c02907c5 0xa43bf41bd8052)))) (q (q (q (w 0x81e01482e4838f 0x23ba10ec0290b31 0xa417f42218052 0x89e014829e844b) (w 0xb1a117c0290fc1 0xa415d42458052 0xa0601483d084ab 0x54a0b3c02902cd)) (q (w 0x241c1af40298052 0x21b4304837100da 0xbb41ce80370522 0x1a1c1be844480db) (w 0x54e18b88cd1062 0xf6c16c87c70b59 0x142a07ec0fd07aa 0x11da141c6d70112))) (q (q (w 0x9ec13b805502e6 0xecc31b41738d86 0x17b401089d4850b 0x18da14cc107050f) (w 0x1f636b850b00fa 0xa7e13c827b1121 0xae613c82770711 0xaee13c82770eb9)) (q (w 0x8bc36188250db1 0x2fc01680930f0a 0x22413c8275115e 0x37c03984068587) (w 0x9ec13a887281bf 0xb6607b8636858f 0xb961c3889b11f1 0x19aa174c27b04ee))))))) (q (q (q (q (q (q (w 0x176431b42ef85b2 0x1a640ed855505b2 0x28411742d98cd6 0x1b6436a80b509de) (w 0x78c36d82bb0e5e 0x14e43df85470962 0x22941c383790bc6 0x9ec13b82750632)) (q (w 0x1b8c0e682d904f2 0x382050c69905d2 0x1284242839b0302 0x10a40fb845f08d2) (w 0x48413e8480816b 0x2d42988957025e 0x73410a81db0ba6 0x2d637184290d32))) (q (q (w 0x4863708677058d 0x1a6417480a1016a 0x1b6c427872e8143 0x60639786da816b) (w 0x2d613b82750169 0x8be36187cf053d 0x10a427f427d8142 0x1b5434c82150242)) (q (w 0x5cc371827d016a 0x1f63f3807d0142 0x230407a832d10d5 0x22cc08686530db6) (w 0x2861b386a30f46 0x1b6407ac7570571 0x1fb436180a10243 0x1fb2050c07d042a)))) (q (q (q (w 0x4820b9c07d042a 0x5cc090c6c30d82 0x28610a80a10856 0x85421587ed0241) (w 0x26143f4412180fa 0x3d436c825506ce 0x28409081730d86 0x76437140a180fa)) (q (w 0x1444e4816d08ee 0x9ec13b80a10cd6 0x15b2050c07d042a 0x1cc22780e90436) (w 0x229430488bd0aba 0x9ec13a80510632 0x1b5c03e86e104f2 0x23e437140f58142))) (q (q (w 0x9dc17782c30243 0x4bc335807d04f6 0x146c3b6889b089e 0x19ac14185930b1e) (w 0x9d405086d701ea 0x11da050c6e104f6 0x1434371834d00b2 0x1124258846303ce)) (q (w 0xe1c45e85e31136 0x9dc13a82470632 0x68c13c86dd04f6 0x284216822f00fa) (w 0x2d436a40598dc2 0xb9c095405980b2 0x6bc05b86d88143 0x9e413b86a90126))))) (q (q (q (q (w 0x3d617286e2816b 0x151c13d8277016a 0x9ec3cd807d06f2 0x1f205ac22f04f2) (w 0x16405a84291126 0x1640c086d480b3 0xde42c0827704ea 0x16613d827701ea)) (q (w 0x2b4274814d0d85 0x1b8c04980b3016e 0x1fac14280c480fb 0x2d613c82750632) (w 0x512062c6d70db6 0x10a44b780f585d6 0x164357836706a2 0x1b0c1648652828b))) (q (q (w 0x22c3ea869b0cd6 0xd9c36d88b700e6 0x9ec09080590d5e 0x160c28d830d018a) (w 0x1b6c397857b10de 0x4820a6c27504ee 0x31413d814d028a 0x1b6c397857b10de)) (q (w 0x37a090c27504ee 0x230406fc3db065a 0x24c059866b01fe 0xd9c36d87731166) (w 0x51609086d5018a 0x1ecc34c81cd00f9 0x2b433584e901be 0x18b404980b30026)))) (q (q (q (w 0x1b540a282e711ee 0x1b6c06283670242 0x208415d86da8027 0x4e00986d90636) (w 0xf0a03ec50f1051 0xeb43ce86990396 0x43c30c83390f56 0x14ec072802d01da)) (q (w 0x1abc045827704ea 0x2292062c0a500b2 0x14434c81cb0cde 0x14ec01680c50daa) (w 0x394087861901da 0x164357808b014a 0x29405a86d6814b 0x31608782da814b))) (q (q (w 0x1e62052c0a50db5 0x4e009827904f6 0x9d430140df83c6 0x207434c40e584f6) (w 0x4bc07286e10fe2 0x37c1168233046a 0x41405a86d70116 0x16435780a50ca6)) (q (w 0x3fc34340a58db6 0x2d605286db0cd6 0x70c0d481bf0d31 0xb4227812f016a) (w 0x9d418c82ed117a 0x29433580ff04f6 0x2d603986e10db6 0xc640f188bd0f1d)))))) (q (q (q (q (q (w 0x9d437080b50026 0x4e02c86af04f6 0x2d6452855d0b9d 0x1abc052866b01fe) (w 0x4e00986db00b2 0x166143810b0f99 0x29614380831201 0x1d600980751085)) (q (w 0x19400582b10535 0xe4302875b0b92 0x19ca005c013066e 0x242032c63f0e76) (w 0x1d0c07040df86c2 0x3960c387550a9a 0x14c201fc10f007d 0x3ec310410588d2))) (q (q (w 0x1dac28e410f8ce6 0x24412285408243 0x5141b183a6828b 0x4242414145848a) (w 0x42602e81e5039a 0x10a44b7873f01c1 0x57c0758108829b 0x21f4070810502b6)) (q (w 0x6c2082c4291102 0x117c075820d09d2 0x48c2668957097a 0x1214181814d020a) (w 0x4943a7847b00aa 0xb8c0c481830316 0x34c43e8881002a 0x25ea069c429028a)))) (q (q (q (w 0x18241d8809d0012 0xd5c29e82ed073a 0x25dc34740eb8026 0xb12082c117023a) (w 0x4c20a83df055e 0x48e00982928213 0x154c016809301c9 0x71c4e941258d66)) (q (w 0xe9402182c0828b 0x53a0a6c32b0646 0x554451415b86e2 0x1574281827104de) (w 0x168418883ee82bf 0x17c09c84f482e7 0x4c04482570446 0x1e407b856280bf))) (q (q (w 0x9ac0d240f78476 0x60600984f08273 0x13da0c1c01309e9 0x4c20841878026) (w 0x69600985648317 0x15aa0d4c0130ff1 0x4c28f41af8026 0x72e00984ea8363)) (q (w 0x179a0f3c0130731 0x4c209420d8026 0x8be00983c88437 0x1242119c0130b39) (w 0x4c30342458026 0x95e009849684ab 0x109a135c0130ad1 0x4c20242758026))))) (q (q (q (q (w 0x9e6009874484ef 0x28a13dc01306fd 0x4c1da40a38026 0xa0e009885e84fb) (w 0x2012142c0130a7d 0x4c43042938026 0xf6009803c8537 0x1a9a05ec0130179)) (q (w 0x4c1f5429f8026 0x11e00980468563 0xf7a0c9c0130325 0x4c2da42b98026) (w 0x4c600981308577 0x1dda009c01300d9 0x144406b406d8156 0x1f22160c5550126))) (q (q (w 0x841ec42c38baa 0xb1e17380b30eea 0xb1c05684e90679 0x6661b3819900aa) (w 0x185a164c7df0c1d 0xb26164844b0fbe 0x13a416487df0c21 0x65c0c642c980aa)) (q (w 0xafc01287b300ba 0x71c0a280a9004e 0x1a82012c2e70086 0x6c01280a1009e) (w 0xf641b28587061a 0xb22012c2c705ce 0xc3400d802d009e 0xb1c01280a10086)))) (q (q (q (w 0x18a407e8714804b 0x15543a680c30f42 0xb4021872d11ba 0x15417383d507b6) (w 0x20b4182858d0256 0x6c01281290122 0xd942c3862d061a 0xb1c17383d507b2)) (q (w 0x9400c8612804b 0x17606186d2804f 0x940cc832111ed 0xbe442b800e8153) (w 0x17ac2158111071a 0x6400f80a90122 0x2b447b802705ce 0x3e16380250332))) (q (q (w 0x9343b485550b9d 0xf6c274809300ba 0x7c41480550e82 0x2441c584bf03c6) (w 0x6400783270602 0x2b447b802705ce 0x664163830d0036 0x167c3f7400f804a)) (q (w 0x9605984e904a6 0x941c8804f04a5 0x1b92012c0250142 0x13c09540278042) (w 0x9405682e700bb 0x9fc14e814c8143 0x9c054c2e70502 0x3c173836b001e)))))))) (q (q (q (q (q (q (q (w 0xb9c1b54027815a 0x30e01280ad001e 0x8b4063820b03fd 0x10bc14584db0226) (w 0x4402689990042 0xa1c02c80a90086 0x28401380c3117e 0x3c1738025015a)) (q (w 0x10c03086a0801f 0x9617382c70256 0x2dc02e800f016e 0x154a007c2e7001e) (w 0x1ada013c0890a2a 0x10e35f864f082e 0x2112012c0a10049 0x1d7c11f81fb024e))) (q (q (w 0x6cc407842d044a 0x3c173820708fe 0x9405b8019003e 0x19cc4358648809b) (w 0x22447180d680b3 0x1b044f4405d8a02 0x9405b804d0856 0x12241694061801e)) (q (w 0x61c3ec84770aee 0x195c35f88890d5a 0x21bc04480810d02 0x93c35640a98636) (w 0x229428180931112 0x1340078025016e 0x106a061c0a100aa 0x4d40c38461052e)))) (q (q (q (w 0x1d6436886830f2a 0x1fc03c8645018f 0x35c00280a90186 0xc641ce8501117a) (w 0xefc186806106f2 0x13405080550126 0x2a60078025016e 0x30e33d873d0cd1)) (q (w 0x2240d580ef0ca1 0x30c05485c1019a 0x3c05080550126 0x13403080ad0166) (w 0x88a077c025016e 0xd409a80c703de 0x6ac37c86d10da6 0xc6445e88a50a8a))) (q (q (w 0x7142f48130806b 0x12dc348871d0da6 0x1fc04280cf018e 0x22f4077838f006a) (w 0x229418c85390a06 0x30c05485c100c2 0x154007830d009a 0x2cc05b80930142)) (q (w 0x2b42744035804a 0x19ca026c0250166 0x19ec23f8485078a 0x24c05080550eb2) (w 0x134193832d003e 0x64173800f0cce 0x2cc33480ad0c92 0x372030c025016e))))) (q (q (q (q (w 0x15433480610e7a 0x2cc05b80930142 0xe72030c025006a 0x284113837900ba) (w 0xd445f80cd0126 0x3c012801905ce 0x12fa02ec061009a 0x1144085838b0d3e)) (q (w 0x1741b2872711ee 0x64193832b016e 0xd401282e7001e 0x154444881480bb) (w 0x2a4044839c8153 0x13405b80930142 0xd445f80cd00c2 0x3c012801905ce))) (q (q (w 0x1b2c0f685de8143 0x1dcc1ed84070cb2 0x24c0448027069e 0xcac14480b7015a) (w 0x1840268327065a 0x28445f80cd00ba 0xd4012801905ce 0x193c1e286b6804f)) (q (w 0x28423f8485004e 0x64193832d009a 0x3c012801f015a 0xd9c1e9400f85ce) (w 0x11c40c88256803f 0xa6a012c2d11066 0xbdc0cd40278742 0x19340514035855a)))) (q (q (q (w 0xe72026c7bd0522 0x19a202ec41f0432 0xcdc1e7406181fe 0x2a60c986868143) (w 0x257a061c12f0835 0xeb41f740c78312 0x37615b85c6819f 0xaea077c2090fc5)) (q (w 0xa5415e407780ee 0x72c15c40fd806e 0x98c0e78009055e 0x52207fc09d0782) (w 0xb8c42b410b85c2 0x44e135811e8223 0x20e1d480830755 0x6f2030c0610d95))) (q (q (w 0x47e0df81c102c6 0x49e44a840f0201 0x152094c3630749 0x49c2c340498092) (w 0xe744be806e8257 0x6042ba82d680df 0x5e415680d48263 0x5161f682750536)) (q (w 0x106a0a4c03704a9 0x88a0a6c0070012 0xe540f3416383da 0x153402a41818102) (w 0x50e0a18054831b 0x64634480130e11 0x1520b9c17305d9 0x39402a4125824a)))))) (q (q (q (q (q (w 0x1bb4342803481cb 0x240b98a1707de 0x16440d6839d05da 0x64e2d0803586f2) (w 0x1644375803502f1 0x1c4a01ac37910da 0xd601a86f102e6 0x1520bcc0090079)) (q (w 0x16140d44197895e 0xd43d785a08333 0xccc10885fe806b 0x21c3f587bf0742) (w 0xc641c38a1707de 0x149a0cdc29110da 0x1c0a09ec13d0306 0x2240b141838e92))) (q (q (w 0xa441d0821a82c7 0x61a0d5c52b066e 0x66c35841ad810e 0x22435c80890d02) (w 0x6fe2af86f08367 0x9e0c080270a55 0x9ba01ac1b30069 0x76c2aa86870c56)) (q (w 0xcf40d9c31b0f8a 0x71e2a98858838b 0x1c520e7c11f0fc5 0x26440041ef82a6) (w 0x1662fc80588133 0x1ae434081530d7d 0x18e044806283f7 0x73a0c0c1810535)))) (q (q (q (w 0x72a077c14701de 0x34c06641cf856a 0x1f2069c0730112 0x200203ec2a3009e) (w 0x9e427941ff8bee 0x72e00481ca840f 0x3ba104c0ef00a9 0xfb40b5408f811e)) (q (w 0x9f414f40ef865e 0x82e077823d09f2 0x168c12a80ef0535 0x5cc0ed839d006e) (w 0xdc142417385da 0x1a1c17681d103a6 0xf4c08580de8437 0x10dc48d40df815a))) (q (q (w 0x46c1fd410b886a 0x25402e888e844b 0x302113c1db0aaa 0x24c284423d810a) (w 0x5241ce423f873a 0x7c066414985da 0x93e4268702803f 0x13ca0dbc1b700a9)) (q (w 0x98e04f827b0e0a 0x1e2c27d80810ec5 0xad401e426b800a 0xc340d1832b0596) (w 0x12342394279805a 0x243c13a427b82e2 0xa06305848704fb 0xa0a145c86300a9))))) (q (q (q (q (w 0xe7420f806703d2 0xcdc07f852a83d3 0x74c0e882848507 0x8d431842978d0e) (w 0x14ac1ed87a2853b 0x67e0cf8054853f 0x1ba14ec29d1061 0x1be1f087d1075a)) (q (w 0x4dc15e82f10261 0x10e421b84e28263 0xbb403580a2826f 0x10042ab406b862a) (w 0x103400282968147 0x1bac38186b70436 0xab6365868b0e1e 0x9ca15cc7dd0215))) (q (q (w 0xdc060427383a6 0x16da15dc25500ea 0xcdc28186c503da 0xaf645882cd114a) (w 0x3c215fc8530d91 0x40c2d183a70f86 0x14d4066816b00e6 0x27c24583e10176)) (q (w 0x21411b826281e3 0x86c41881d303a2 0x1a2435a85350d0e 0x21615f82b901e2) (w 0xafc04280f10dd1 0x21605a82ad057a 0xe5a078c3370d89 0x6c415782b712f2)))) (q (q (q (w 0xcdc0ff416b8ace 0x7fe11c82728363 0x214a11ec0370479 0x1a2410d41b18362) (w 0x1ad428286c90e0a 0x2d40d8c1b10dd2 0x162c06981ee84c7 0x1a2c38787030d6e)) (q (w 0x21405a82630d96 0x1cc3dc854e810b 0x4c62c0813081a7 0xa9a0f7c0f110a5) (w 0x34c05d42638556 0x1ba05dc3370a56 0x73a139c1ef013e 0x17c41688109052a))) (q (q (w 0x3c436983ef058a 0x1b3434186d10d8a 0x61c14d8408839f 0x14040826b0246) (w 0x162c20684d107ba 0x11b40f7809f0726 0x27941bc85470b22 0x48e1ab83190bc6)) (q (w 0xa6c0df828f0811 0x140408187035e 0x162c20684d107ba 0x48c0e7809f0726) (w 0x16442f184a713ca 0x3341ab83790632 0x522091c08504e6 0xee413b82af03ce))))))) (q (q (q (q (q (w 0x7442ca809b0416 0x3bc0b5829d03a6 0x1c14344868704de 0x16041f785f106ee) (w 0x11b40d5846d06f2 0x76c2e985a30aaa 0x1a241bc85910b02 0x9bc22f85a68293)) (q (w 0x73e20181ab862e 0x15541d681490e16 0xb3437481db07de 0x21409186c90e12) (w 0x146c2de80c08247 0x5262d1881b0b5a 0x155c13881890f01 0x82e2708401005a))) (q (q (w 0x1540e680a304e1 0x28e09181ef0416 0x7bc04f83e10175 0x16dc10081f08177) (w 0x146c281826f0d2e 0x17f40e981d10aba 0x17dc4c388b511da 0x85405d86f30dda)) (q (w 0x28e09180a303de 0x139c0e184850e95 0x16942ae87f304e2 0x25fa05dc52b0b5a) (w 0x117c0c480410f02 0x7be266824109ba 0x15d412e828d0349 0xb5428b82d70f7e)))) (q (q (q (w 0x252407040c18182 0x7bc060802d02fa 0x11b438285330c3e 0x212403b863c8183) (w 0x1a2406080d10292 0xaec13b40778e0a 0x16b42d1851b1036 0x1dc1d688490c7a)) (q (w 0x1de23687050d12 0xa242c08263045d 0x30403983a90a9e 0xfb423687050e12) (w 0x30637480bb07d2 0xeb442480d30ec1 0xb3438480770182 0x1ba405d83e907da))) (q (q (w 0x21c068813080ef 0xde414e82910102 0x11b403b80cd0322 0x1ba419e80550d92) (w 0x54a03bc7090d12 0x1dc38586890e0a 0x1de04281230146 0x1dc0c1829d0d95)) (q (w 0x21607882be80ef 0x1dc29180770361 0x7344bf40778196 0x2ee41580548147) (w 0x10a44b7873f01e9 0x1bb434281528183 0x34414e40d38de6 0x22f4082871902e6))))) (q (q (q (q (w 0xa6c0cd40f58632 0x4c612186648247 0xedc343878704e9 0x73c34886451032) (w 0xcdc2af810b075a 0xcc0ed85d30aaa 0x1dc05a842d078e 0xd64176403384a6)) (q (w 0xbb20bec3790b02 0x52c116407b80f6 0x22dc1a784b103c6 0xc642f182ed00e6) (w 0xa7404d803c8337 0x108c0cd814d01f6 0x10b40d183c70de6 0x94c34286c50de2))) (q (q (w 0x53445541a580ee 0x26c068803d028a 0x3ec400829d03a2 0x1bb40d1807b0d0e) (w 0x1bc40ed85a30d0a 0x140c1bc85910d8a 0xcc0d280cd114a 0x932019c253016a)) (q (w 0x78c26180930b56 0x1ee26084bb07a6 0xd9c29583db11ed 0x76c2d180770066) (w 0x2040f3829a81a3 0x9c2af41a38742 0x1b4407882910026 0x16040ed85a30d9a)))) (q (q (q (w 0xc6445e810506f2 0xa440d18012804f 0x157c295810b01ea 0x414013817d066e) (w 0x160445e80d1019a 0xde418c85a30ba6 0xcc05a83bf03b6 0xa2435540d180ee)) (q (w 0xb2c039822103e6 0x32c1ec81331192 0x26644d540f586ce 0x54c40086f307b6) (w 0xcc06886ed0d0a 0x209c1c0403380ee 0x66c01680d18d0e 0x1541e38715106e))) (w 0x1c4c2168077067a 0xbec033016a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1585320401054195729),(5,17448186490643560464836796347494694943),(6,8154429270511809306781),(7,1794255),(9,2312449737668424247267662166745110),(13,102816619053134),(15,990912324880449622),(16,14161666199),(18,7342497225312352008643822783447046),(19,313094008960965313897971608870522101956639),(20,1049437680969285774),(21,102816686727334),(23,3948040130968699535377),(24,1022603762376443580140264611857),(25,7600896328510849941535),(26,313094008879944619647467889291617976451103),(29,113808983597131),(30,23575750736072334194630662),(31,968374535870193809),(33,8633895967395527704607),(35,32342455289248690408390690),(36,113809185431598),(38,3813583975953095399874167421898407295639011343),(42,1425454),(44,7600770212877876592670),(45,986406528108871734),(46,2176972536115204710426),(47,51509958133631061579194132508990234642),(48,102265185058849),(49,8080493622094966546455),(50,711621521373921306),(53,122514779394514645811241173380281888104470),(54,842273747042017394),(55,7932536850888888934426),(58,1841990941372784663),(59,981897980946939935),(61,68312426362022755339960379),(62,1040449725315604655),(65,981902929555538035),(66,8043708259921694244896),(71,8523359632991129419918),(72,14228750536),(76,981871586695184414),(80,66196436693304502038814734),(81,57179973738528),(82,8523377664983972364403),(83,70730203939526456780783695),(84,3689785682599610654746),(88,12550791327),(90,15503646752),(92,916146359274931756155043266610),(93,1040443126634889262),(94,30226724537062931430776866),(95,1288047087694594070),(96,1058472920723415154),(97,752164366870962246),(98,788217356501598353),(99,129758144454831),(102,1753174),(103,119303521828896),(104,639574376186699808),(105,1053955570153406496),(106,1585320401054597152),(107,1288047087694594062),(108,1585320401323098144),(109,856757880895007686586643243027),(110,31738066301526758991953954),(111,990912328974794909),(112,12081004712),(113,1053929183887818782),(114,1058448727105191982),(117,19109721485375612037220243545558081558),(119,1585320400450592800),(120,927843784329928762),(121,128649974456375),(122,542282722651911475217882677279),(123,517946396431867929),(124,126454441230369),(125,253969),(126,12322888955435275247623),(127,454633859523945114543345161980447652306971),(128,1277985),(129,119309226369078),(130,1612415116274950179),(131,14564384972),(132,960673812940915499691307376719),(133,202316918300751),(134,121510733349021),(135,10604380256),(136,129206375030957),(137,247617327739620395210714185762),(143,833264898855452814),(144,8043492064049836064798),(145,555359932556746787041540696226421193048095),(146,708172733762614003680923615263),(147,1302561),(148,972895731307823218),(149,33),(150,842273747646120104),(152,837770147750289523),(153,986406526230118514),(155,3113061),(156,777520040665255825968759955489),(157,3579078218550895443994),(158,30829305680793253087166470),(159,6899906535768945041562),(161,127006881947694),(162,8276094731444385803449840840212502),(164,874050957662197947152369704974),(165,1515552),(166,517972787932028935),(167,1558296054712647754),(169,513469188103487520),(171,134155989614649),(172,1612345298024603689),(173,12765561280206480253002),(174,69823546729544850863652978),(175,1072090532096612891803812970528),(176,113261912195126),(177,93695994163116321102151711),(178,6368939089060275454118814315561000),(179,98967926202513),(180,117659959279639),(181,65305790046642308780054723606140805196),(183,8080516178031825715357),(185,2028481147029839834080958077984790),(186,1342104577880981547),(187,777516413888008653463013933100),(188,23576673127328011427905551),(190,64987363700614830198358047),(191,1277980),(192,454633859523935209813773013425043617865751),(193,981886979790856219),(195,224852409729030),(197,123623216985037856403873806),(198,842268248410013742),(200,4665493985154719288114523450630166),(201,62263258774868300262531094),(202,1540278906820018198),(203,8523413693231168675886),(204,1526775254897754184),(207,15772278830),(211,103916399558813),(212,1747451636638908488),(213,1441270635195867168),(214,15089828484155772690450),(215,1837523629186318408),(217,34760528474056617219178528),(219,792727002435403815),(220,96768433111086),(221,792729752825872427),(222,98967926169768),(223,8486430071511235362848),(226,4243228573493239406624),(227,470998320466051795553780915749505871372314),(228,517967839459205205),(229,1751939289991757839),(231,1441270635195662368),(236,1058472368484507807),(237,413),(238,436899746758918176),(239,129204361674894),(240,96217939026070),(242,13825605713),(243,1012735900393213761052850970642),(244,2332742053813671556461868345450522),(250,100617462112370),(251,124257364779122),(252,102816619585650),(253,1053942376013676576),(254,14021155919491226230882),(255,175925551767584),(258,12215115830),(259,247604632505755320172889235479),(260,1040432129304018990),(262,4317051569790144544820),(263,70125667499463421895819379),(264,284756435391235138336973930502),(265,202324166148144),(269,247611886318976961277103169558),(270,824257699667894444),(271,11437499272096421175318),(274,3959767075),(275,265742616732360733),(277,7018003432872599576237763172302874),(280,932338592024764462),(281,247617025508246573941046968348),(286,10551893424771143294983),(287,66192267688615845080326166),(290,4021768550023289962530),(293,1017933926738837618),(295,8634058124470977789978),(296,120410617757883),(298,15089702383366206349318),(299,2140029502325308669958),(300,842273747780321437),(301,120409074057391),(307,103916332548273),(314,1837523630058872904),(316,34397790741342739308932007512756051974),(317,1630361895557357613),(318,123324010890775817366544477),(320,7464191684445751428183154479087648),(321,479173069921986525033259859857750337249307),(322,16616546745664767841152858179516882950),(323,127008090284239),(325,15772434478),(329,30226429398166602210934808),(331,247605841542210358849799577606),(332,127008023109836),(333,15052993577442018517068),(334,824191169549557786),(335,871580820129452313876338696224),(338,1040455773099507878),(340,12617969311018801094687),(344,8276094658304262991257186722897949),(346,409868250168680467),(348,6778789967),(351,8043618138999738548256),(352,1445740694684819470),(353,981884784794664991),(354,481935193277063238),(358,981897974974726225),(374,17594266599438),(377,55497419007054343473973257905663180870),(380,995409330659524750),(381,113813212414094),(382,1585320401054203921),(387,117661569327182),(388,8486484176836486152307),(396,420),(397,416),(398,8043492038210171961374),(399,202317320953873),(413,579421832443497172223551340570),(414,385056),(420,14027440272),(425,79170810601488),(430,12470404365078758055954),(435,120410953375858),(444,428),(448,63229100089386),(451,424),(459,827043686533867342118183862342),(462,17594266632214),(482,486442091438931997),(483,129207784661167),(485,103915862761628),(491,986403780672307293),(503,53332220182560),(505,123313975794438577060413468),(510,11812429870),(513,7181500496),(515,29319845686869884500394006),(517,481935193209544730),(524,15704342561),(525,517972787932479526),(532,129208120270962),(533,15705358563),(534,15436898419),(535,15705333875),(547,7181451306),(554,963883576465236046),(556,58827831918639),(558,12550627421),(562,1621353597059530792),(565,1049465171444301974),(572,15385386260885707923482),(585,15906717868),(586,15906472108),(589,129204428611630),(590,102816149545006),(594,73753035258635561605455986),(595,1666451723256750181),(596,53331615809565),(602,134705409581170),(604,124808731189362),(607,134154512908402),(612,4206344092544605233186),(613,16443416690),(615,481917599413043247),(616,436899196801646618),(618,3959767066),(619,128105655492774),(620,3691249689),(623,1585320401255530513),(628,10604478497),(636,15089887040847405711394),(637,104576326557677776622018591),(638,3449143),(640,3514655),(641,3547451),(643,96768768688283),(652,113810192195741),(653,3547423),(656,127008761307337),(658,932341340938920081),(660,3186987),(661,1585320401323024416),(663,3350827),(666,63225878470682),(668,3547439),(669,968374535870169230),(673,195611150781955346336275677201),(674,3547447),(675,3514715),(676,113811266068650),(677,101716571013289),(681,10551929453568162258970),(686,3547457),(687,53332220174368),(688,15089887043596923052066),(695,238055743512602),(702,129204361732241),(703,127008761372873),(704,3514703),(707,1294369),(708,129208053096635),(712,3514711),(717,96768432914478),(719,1450016),(724,96768164479022),(727,481935743771099215),(729,127005875372207),(731,1414180314733232159),(738,86871082672158),(741,927828391099752463),(742,10552181678238582693913),(743,175937364090912),(744,12986944727088460570656),(747,59378997002272),(748,1441182120482701337),(752,12148154512),(753,3449203),(754,69823399137573463825432678),(759,11812593830),(760,53332488618016),(763,981897974974750798),(764,927828391167139870),(768,12214599737),(772,47834259308566),(773,15089918592433411866656),(797,98967590600800),(806,12618090908207934595091),(811,8634112154473641828406),(816,1017928977057505394),(831,287),(835,393248),(841,124259244089458),(845,1058466323385000050),(846,1035927981263011886),(850,15906611372),(852,1058448728716075162),(853,986407080079966322),(857,10551929453568162258958),(864,8338914727845095194738),(867,127008761045161),(883,788217356098625591),(890,837770147146154099),(891,8043744286519219970071),(894,13208337187768711716937),(896,884828),(907,842273197621723251),(912,1099002568590942322),(914,115461271756914),(917,986406527706718322),(921,12322906976431257542670),(922,986407080079573106),(923,70730646877534465519370282),(924,252219173399379990),(927,124257096343666),(929,102816485294234),(931,96218408771726),(935,8154429267762761384050),(936,8486484160886587252763),(944,29319698112917294823981078),(946,1711543786435682336),(948,3383611),(950,3481959),(951,1058472916629209118),(952,14631010397),(955,842273747041992818),(956,128653464543262),(957,102258474164279),(960,11409670193),(961,1035945575932575886),(962,1058448728514674830),(963,1842027226665984034),(964,8634112156672665083962),(965,517964540790104090),(966,8486434619096563007647),(975,12765664863547799822362),(980,436899197003104288),(982,15704367200),(984,1044962122311065775),(986,932341340871843994),(987,927843783725760544),(988,3514721),(990,103367400792108542871592982),(991,3481935),(992,522470889196224544),(993,3383643),(994,3416379),(997,120960977657970),(1000,53332421574688),(1001,436899197539975200),(1003,1035946126091075698),(1005,13356496678130075566154),(1010,481938492617252896),(1011,343),(1014,1035941726299537583),(1017,3416445),(1022,96218006151322),(1023,12214272054),(1024,6510313504),(1025,896339319089546946716262817888),(1029,12482723873),(1030,27649245216),(1032,96217939001494),(1033,932341340804694166),(1035,216198623187435534),(1038,3758481440),(1039,8634098664021563957402),(1040,3416411),(1044,1040432130981970062),(1047,126450683027543),(1048,458784),(1050,1585320401255989280),(1051,1053968764360220768),(1052,1630431714076123171),(1055,113811266068653),(1056,3481969),(1059,14295900304),(1060,1585320401054588960),(1065,53332421509152),(1074,1040432681274720431),(1075,13960339627),(1076,986400482137440410),(1078,463919145969901590),(1079,3416427),(1080,262161),(1081,13208332681418425950255),(1082,124806986391724),(1089,8486430115490425069607),(1090,981897975645864011),(1091,486442091371946016),(1094,21475221536),(1098,1179681),(1099,1414162721943052317),(1101,3481963),(1102,13355960682153647882282),(1103,103915594293390),(1104,96218677321870),(1106,432),(1110,55617339620463924637597727),(1112,927841585306673206),(1114,25502244956),(1115,1035946125889749142),(1117,202317320814640),(1118,3449191),(1120,13960339611),(1124,120410617782426),(1126,876636),(1130,111229809408600771780157470),(1132,119311374598343),(1136,58830382293040),(1139,124807925784691),(1141,202317320814639),(1142,59379802308640),(1144,53332421525578),(1147,14765744338),(1148,199018786078794),(1150,103366643802269),(1153,21476286496),(1154,52782396858391),(1159,1657384043413250121),(1162,986375740105826446),(1180,166029410222094),(1185,842269349196734606),(1200,981863890114289680),(1209,8560329705974331457736),(1216,128652524994609),(1219,128656685768782),(1222,1053962166686457949),(1228,129207382007965),(1229,120960977551517),(1237,927827291655610446),(1241,1058449279075868826),(1244,172634801659954),(1250,8671005662968670707854),(1251,1711496515086417998),(1259,66498742345067553988231308),(1260,1657383493724545103),(1263,10551947455322220896270),(1268,126458200187035),(1269,120410617757789),(1271,856725236946700783730016108570),(1281,1873550777474736160),(1282,15385638519639512858650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2463378 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb3c0e484610465 0x20dc3ed88b50892 0xa7404a83c70e2a 0x334148833d00aa) (w 0xc6c45e886f02fa 0x10b40ed85f30632 0x1dc1df80b50e26 0xcc375870f0d96)) (q (w 0x8cc1018896816b 0xdf419a8331041a 0x16cc475805482fb 0x138c0be88bb0386) (w 0x1da43f98841116a 0x173c2aa85570ab2 0xefc06087150f5a 0x306375870f0d96))) (q (q (w 0x23dc1ff81110d49 0xd9c34d872b018e 0x8a402081ba8223 0x74445b862102be) (w 0x23b42fe81c303aa 0x1ec26183db09c6 0x10ac3d687210496 0xd9c38782150222)) (q (w 0x223203dc6cb0fae 0x1542e580f50582 0x30437580cb00f6 0x334482801280f7) (w 0x2d4060871300f6 0xefc019868b0dd6 0x1ac1ce403380ee 0x84419782b080d7)))) (q (q (q (w 0x1934304804d030e 0x1acc2a9823d0762 0x1ab401a82910112 0x1b3434186d10d8a) (w 0x14040ed85a30196 0x6ca026c3790b22 0x3dc31c407b8e3a 0x22409b8172816b)) (q (w 0x6b2060c1db0be6 0x3bc0b9829b0c9a 0x1af435c80350522 0x168c06581050182) (w 0x22f41bc859103b6 0xc440640358632 0x95406b403183aa 0xde4280823d052e))) (q (q (w 0xb447381de8197 0x3d621780a1074a 0x3de063857d0929 0x11fc2d680950add) (w 0x34182852b0c9e 0x31a006c6b107b6 0x2b432783c5090a 0x3dc16f800d07aa)) (q (w 0x22c4018861501ea 0x10bc35686b10206 0xadc1f48000801b 0x2c40b848f0a56) (w 0x28c0e688870292 0x37a000c38f0072 0x15fc1e38043021a 0x22c40008055001a))))) (q (q (q (q (w 0x1dc35886810206 0x2662000c0330886 0x12a4295865107b6 0x2e21781db0b46) (w 0xe9422881571061 0x36416f89ea801b 0xd3c00683ad020e 0x7b425684b10986)) (q (w 0xc642f181db0b46 0x1b12006c42f0842 0x1192005c00d0016 0xf1c3698403056e) (w 0x1541f4816b0b86 0xcf407781ff0a56 0xefc36687b701e2 0x174c2d185550886))) (q (q (w 0x2c1bc858103b6 0x712005c00100ee 0x1ea006c46d0572 0x76c2aa833d039e) (w 0x111c3484031866e 0xc201cc119023a 0x36006855f075a 0x1b12005c0010016)) (q (w 0x6000800b016a 0x22c40b980ef0301 0x1ae4356868102c2 0x16040ed85a30d62) (w 0x158414d400b86f2 0x12a4077868700d6 0x76c2d186cd0d06 0x45c06040318112)))) (q (q (q (w 0xc6427e803102c6 0xf2021c0890326 0xcf404d8871000e 0x10c362868502c6) (w 0x13f400586b30aa6 0x3341bc83190a02 0xcc03b83bf0002 0xf6c4cc86be8003)) (q (w 0x12a440081cf0c9e 0x155435881031162 0x1364149404383b6 0x2664369406b86ee) (w 0xf6c03584610806 0x12a4077852b0ca2 0x1b3436887b701e2 0x10c1c781db0b46))) (q (q (w 0x15540e781c4812b 0x28e2af83ad03b6 0x36021800d0129 0x25640082810d0d) (w 0x1bb43628685038a 0x174c021800d0de2 0x21c401e400d83b6 0x1a1400388830136)) (q (w 0xd40b186b30aa6 0x34066804d0016 0xde418c850109fa 0x601980770002) (w 0x24c20383db0f95 0x1294265815d1192 0x1cd4355807308a2 0x1d8201ac6c106ce)))))) (q (q (q (q (q (w 0x18d446480790126 0x3c401a83ad020e 0xa5a01ac05b06ce 0x8f405080390216) (w 0x76c1bc85d30a02 0xd4069842906ce 0x1dc02d86c10852 0x33201ac0010066)) (q (w 0x464112400b8016 0xdc018810b052e 0x76c2e9808905da 0x20042b081448063) (w 0x1bb434288310d0e 0xde42d185910062 0x2c044823f03b6 0x1dc1df8035019a))) (q (q (w 0x18c009400b8066 0x1ac4340805b019a 0x4f2018c3bf0d7a 0xb3201ac151022e) (w 0x88a01bc0d5106a 0x7b410f809b006a 0xa1c1dd85e4806b 0xd3c1eb40438886)) (q (w 0xb2c25888b5009b 0x195c1c088f90492 0x662031c0930d7a 0x17c45a835d07da) (w 0x2e4258827b06ea 0x13f42f981ed0846 0xc6c43783190bc6 0x27c38286890136)))) (q (q (q (w 0x76c2e98487121e 0x1e6037870880bf 0xf6c3648027003d 0x1b142af852b0506) (w 0x76c2d186830d9a 0x7e04983790b02 0x9e36484df0c2d 0x14ac148810b05e5)) (q (w 0x26e1d883af066e 0x332050c5f90639 0x1ad2056c29f0136 0x50402a40b590a6) (w 0x3060c480548173 0x152063c1c100a9 0x51c02a40d3830a 0x12e025805481ab))) (q (q (w 0x152022c04500a9 0x13c02a40d9836a 0x1460288054809f 0x152020c04100a9) (w 0x5ec02a40df83ae 0x3d644f805481e3 0x15207bc8a100a9 0x141c02a41038e2e)) (q (w 0x4462a58054821b 0x15208bc78500a9 0x204c02a411d8bde 0x5064148054827b) (w 0x1520a3c7b100a9 0x1ff402a41499286 0x55e408805482a3 0x1520aec8fd00a9))))) (q (q (q (q (w 0x26cc02a415f8d8e 0x5ae354805482c3 0x1520b9c7b500a9 0x149402a417b84b6) (w 0x6062a4805482fb 0x1520c2c21d00a9 0x1e3402a418990ca 0x6663f680548327)) (q (w 0x152058c0b100a9 0x1b9c02a40298052 0x59e0b380548337 0x1520d1c83f00a9) (w 0x78402a41a583b2 0x6c63a38054835b 0x152062c0c500a9 0x4c402a411f823e))) (q (q (w 0x6d613c80548263 0x15203ec07d00a9 0x1e7c0664055811e 0x6ee0b68230811f) (w 0x70621c84330959 0x6ca0e4c77b1061 0x11b418c85e30382 0x6ce19e81c903da)) (q (w 0x6ca0e6c0930a69 0xb2c0ad41b38256 0x1d9419384e7048a 0x1f441f0832d067e) (w 0x9c364804910a6 0x1ee42a38683001e 0x15540ff85f306f2 0xa7c066415b83b6)))) (q (q (q (w 0x1b1400f80850aa6 0xde428087b902b6 0x7e0d986cb0cd2 0x1264004c0090899) (w 0x1d4443884c9007a 0xc6445e82ed00ba 0x8dc2f981370d0e 0x1760ed855504de)) (q (w 0x174042c0990ce5 0x46c10b821903d6 0x4dc0aa823702ca 0xc34007868704de) (w 0x155400f81b308da 0x229428181db0be6 0x126400486f080bb 0x3ec264821b007a))) (q (q (w 0x4dc3438319117a 0x9bc17682370be6 0x85c08d81db0aaa 0x8dc0b281eb0432) (w 0x1a1c0aa88a50a06 0x17cc09b855504de 0x514066400983b6 0x19b43c38801053e)) (q (w 0x46c10c80090ce6 0x4dc0aa823702ca 0x1554236868704de 0x140c0ed85f30b46) (w 0x261bc8591114a 0x1dc04cc0a10ce5 0x6cc02e80090237 0x2a2004c33d003e))))))) (q (q (q (q (q (q (w 0x694004401f8126 0x26095833d042a 0xa2a009c0890025 0x4334405d8852) (w 0x18603081458d96 0x2072090c1210ce5 0xabc1cb41558ef6 0x1720adc577035e)) (q (w 0x4ac19e80090366 0xb2c0b8889c8013 0x1c3c18285006a 0x1acc2a98163005a) (w 0x22942a2851b0112 0x704066831b10de 0x59618c85e303da 0xfca089c90f0225))) (q (q (w 0x32c25882cf06e6 0x1bac41b87db0e02 0x34113868b0f5a 0xefc18d886f042a) (w 0xc642f181ed0382 0x1184035400d8012 0x2354400855f01de 0x3433c86730cda)) (q (w 0x76c2e985a3071e 0xc642f181ed0382 0x1baa006c00900c2 0x4044868b0436) (w 0xc642f181ed0382 0x19b42fc80a28197 0x3406680cb0ce6 0x1840f681c100f6)))) (q (q (q (w 0x2418c85e3001e 0x23e4024803a801b 0x1b4c3658027057e 0x21bc0ed85a30f12) (w 0x9e00680090636 0xee004805f0a69 0xec02fc75100f1 0x1e62db87028077)) (q (w 0x7fc03c803b02c9 0x76c2aa807b0072 0x3400488a50a06 0x34042802703da) (w 0x362c3800d0236 0x185c0b680450d39 0x1b4c365831f0702 0x76c2e982150da2))) (q (q (w 0x132013c00d0012 0x44a01dc4b10596 0x9ec2438801098e 0x21bc2e98423095a) (w 0x178c0f681c10636 0x76c2aa81ff0632 0x1e60e880dc809b 0x1bc4406823713b2)) (q (w 0xe40268831037e 0x3c03d81db0ba6 0x1c02026c0270012 0x1eb441b87db0076) (w 0xc642f181cd009a 0x7b4004831b10de 0x26e40c9403b804e 0x344528503042a))))) (q (q (q (q (w 0x312026c02703da 0x258429a87710126 0x76c2e9831f1002 0x2401d807b001a) (w 0x13403d8803004e 0xc6c43780270076 0x734073400d8012 0x4ac006402781da)) (q (w 0xee4388626801b 0x15542ec80090c89 0x1b12026c00d03b6 0xc4c196802d064a) (w 0x23ac49c82890596 0x1b4c09a887311f2 0x76c2e986d10f12 0xc6445e88a50a72))) (q (q (w 0x34004831b10de 0x28e0f68458810b 0x214051812b0099 0x1c01a400d801a) (w 0x58c04486b30aa6 0x10c2e68634800f 0x146c0068669028a 0x183201ac6cb114a)) (q (w 0xeb4300804905fa 0x10e2bf82870086 0x1e06680070c5d 0x1b22026c0451129) (w 0x33404480eb001e 0x1841868521006a 0x1a0c221842f0d96 0xd600686690012)))) (q (q (q (w 0x81a030c2b704e9 0x1bac023821b03a2 0x704006800b0d16 0x11e18c85e303da) (w 0x1a1c46a80791091 0x11c33986630cda 0x174c2d1800d0886 0x8e411b800903b6)) (q (w 0x11c0218006808f 0x76c2d1842f042a 0x1ec45285450a36 0x110c418823b0012) (w 0x55a003c00d006a 0x1c0cd85350126 0x362c380078392 0x34405804d004d))) (q (q (w 0x360aa8007800e 0x178c0f681c10389 0x340f684590632 0x9e405800d800e) (w 0x76c2aa80f304d9 0x1c01384cf0012 0x140c00680270272 0x1e00388a50a8a)) (q (w 0x3615182fb0531 0x4dc01c81530c89 0x1c26c81db0be6 0x54a003c12b0012) (w 0x2633d86630cea 0x1adc35a83e11001 0x1c1024027800e 0x10e0078026806b)))))) (q (q (q (q (q (w 0x1ffc031815903d1 0x1ae43408667004e 0x76c2f986570d7e 0x22f400386ad0d7a) (w 0xc6c43783190bc6 0x11e0038205033e 0x166c19381c30425 0x5b416586170092)) (q (w 0x121c1c088f9063e 0x1b4c36886cb0f12 0xc6c43781db0ba6 0x3444c68800809b) (w 0x1c5202fc05f00c7 0x3c02f871301a2 0x1c2202fc04f033e 0x1f6c27d800f00c6))) (q (q (w 0xde42a387830596 0x67c026831b10de 0x1a1a031c05f019a 0x4dc13e40799302) (w 0xec03c84871002 0x17cc2e980390316 0x43c452851b03b6 0x334031802d0092)) (q (w 0x19ea01cc19f00be 0x198c33a8673012a 0x76c2e980390cf2 0x6ec26a4039833e) (w 0x14429d80930d0e 0x8c2cf81808077 0x144026803b0f06 0xe60238039033e)))) (q (q (q (w 0xe4013805b1389 0x1c01c81fb000e 0x12407d8614804f 0x9e0038667004e) (w 0x70c0b3802f0c2d 0x11e0d181848077 0x1b4c365803b0d91 0x1c2c18f861e8077)) (q (w 0xbd4159822a809b 0x1ea43e088ed116a 0xf8404f813b0fa6 0x1f0c3f98841009a) (w 0x9c42aa85570ab2 0x18fa02dc121061a 0xf940d7873900ea 0x23b41a0823505ee))) (q (q (w 0x60c31088ad0bae 0x1a2c38787030f5a 0x59c090803b00b6 0x3c39f80470386) (w 0x9c01c819f0856 0x45201dc035004f 0x14ec07481ad02fa 0x275a02dc0510116)) (q (w 0x12fc08a84cb07f2 0x59c06380210452 0x5c16e813d04ce 0x27a40a880470046) (w 0x10ac39f805b0f06 0x14401d800f033e 0x15200bc039004e 0x13c00b804300fa))))) (q (q (q (q (w 0x1c413380c88043 0x211c2f082f9022a 0x5cc433801500ae 0x6c406385a90176) (w 0x10c06a802100a2 0x5619e812b002e 0x5e07685190201 0x52010c5870029)) (q (w 0x1ada00ac021002e 0x5400386670002 0x13e429781768003 0xfb40e981d102b6) (w 0x214c3df87c506ee 0xc6c1f785f10d0e 0x19b43398337070e 0x51401986630cea))) (q (q (w 0x5e000846d002a 0x1adc03b800b0061 0x2e00a80070cce 0x21043df85a30159) (w 0x11b41c381db0abe 0x19e400a866d077e 0xcc33980a10ede 0xcf400b800b002a)) (q (w 0x100c3058060802f 0xcdc33a86630abe 0x19ec3bc87e50bae 0xcc339866d066e) (w 0x60008015002e 0x400580150065 0x600080170012 0x2005c0d50de9)))) (q (q (q (w 0x52c1074017806a 0x11ac04583ef075a 0x5c000808b0262 0x5c000808b0016) (w 0x14ec00f86548017 0x1a143768045007e 0x54005833703ca 0x20ba005c0170002)) (q (w 0xfbc22a88530136 0x16040ed85d30b46 0x24544d5401f86f2 0x79440080450bee) (w 0x860008015066e 0x155401085cf003d 0x2c066801503b6 0x55a011c01708da))) (q (q (w 0x9e184808b0166 0x8400a845507dd 0x182c13a40318016 0x42c1d8801f11c2) (w 0xcdc082855f0a56 0x168c2e988bd0062 0x3340cb81db0632 0x54011842f0016)) (q (w 0x354013400b802e 0x1adc00a808b0dea 0x126c3104023800e 0x9e34381c303aa) (w 0x1cc43683ad0355 0x106c224812f0dea 0x1bac3898291106e 0x22f40ed8555002a)))))))) (q (q (q (q (q (q (q (w 0x1c5400386b70632 0xc421781968063 0x1adc01180cd004e 0x400a80070016) (w 0x12c1044007867a 0x1cd401080ce8017 0x400380170116 0x17c40d687708047)) (q (w 0x5c04580230042 0xeb40e740238002 0x842aa83ef003e 0x8c00a80cd03b6) (w 0x129446c8142803f 0x12e425a81bd0052 0x3c443a818903ea 0xa94025811d0282))) (q (q (w 0x5c00f80d50016 0x1c00080150046 0x9c38a4001867a 0x1c345870f02a6) (w 0x161c000c33d0002 0x91c000c001024e 0x2e0cc8000800f 0x200ac5890001)) (q (w 0x12a432e401781a6 0x200fc3810de2 0x2dc00040218206 0x9e05780008047) (w 0x2014c0ab0001 0x984000403184be 0xd600381748067 0x201cc1f90001)))) (q (q (q (w 0x1984000403b84ca 0x10e1288000807f 0x95a022c1f70001 0x45c0004047800e) (w 0x1460c680008097 0x202ac12d0001 0x1c940004057827e 0x17e12c800080b7)) (q (w 0x2030c49d0001 0x57400040638292 0x1d63bb800080e3 0x203bc1610001) (w 0x5bc000407b82d6 0x2160d3800080fb 0x200dc01b0001 0xac000408b82f6))) (q (q (w 0x25622e80008057 0x204dc0b10001 0x1d0c000409f89ae 0x1b603680008147) (w 0x2055c0e50001 0x1c0124001824a 0xb2c1ed899a800f 0x121c39b84750a56)) (q (w 0x226c0ed85a3003e 0x3dc070401f870e 0x2b60c78686804b 0x19c03486570961) (w 0x2b4023406780fe 0x19603286b6808f 0x14605180510049 0x1a632f84a90de5))))) (q (q (q (q (w 0x1940348047003d 0x146c06b8005004e 0x24c1ce8067114a 0x1618c85e30042) (w 0x9c00280590ce5 0x1600a800f0042 0x3e4013842303f9 0x226c002841909d2)) (q (w 0x540ed83870be6 0x7e01681b6800b 0x14011808d0265 0x1acc00f8222808f) (w 0x7ec2a2851b0112 0xcc0f189030012 0x1ae4054864e8013 0x154c02c401f8d02))) (q (q (w 0x240498027003e 0x146c0ed8555019a 0x4c3754009914a 0x1adc33987130d16) (w 0x11c06683bf0012 0x1400a8017001e 0x2e401540058b0e 0x12a430d40098486)) (q (w 0x9c40ea806102fe 0x3c03e8031033a 0x76c2aa800900aa 0x1404580170046) (w 0x226c01181fc801f 0x20dc0ed83870be6 0x3e00a800f0e2a 0x1400780390115)))) (q (q (q (w 0x42c37640058b0e 0x4e45880b4801f 0x61c268829b0005 0x2040438681007a) (w 0x2fc2a980d70dee 0x168c452851b019a 0xc642f184a703b6 0x14ac41c80fe8007)) (q (w 0x76c2d183370abe 0xe1c44d83790b02 0x560ed85d3001e 0x63c0d485290069) (w 0x121c47083e9121e 0x1c2c077852b0702 0x168c37487050e12 0x1cda00fc1db0ba6))) (q (q (w 0x271a013c337130e 0x17cc216828b002a 0xd603783e103b6 0x53c0ca830f02f1) (w 0xd5c04486b3013a 0x46401a80cd038e 0x214c1f08343004e 0x146c2c88547003e)) (q (w 0xa2c45283790026 0x1bf2013c42d0142 0x3bc295806b056e 0x1db42d186e90e12) (w 0x76c2e9800f070e 0x24c02080aa807b 0xf4429806f03ca 0x10840ed85a3006e)))))) (q (q (q (q (q (w 0x2c009838f0516 0x19fc0004037800a 0x140098037019a 0x243c03540018016) (w 0x157c29580ef090e 0x168c37487090e16 0x76c2e9800f071e 0xf8419b89c6806f)) (q (w 0x76c2f9803710a6 0xf60c886e8806f 0x17cc00a83e1138d 0x154c044803d03b6) (w 0x229428d8037019a 0x9c05080010026 0x62c380050016 0x22942ae860104dd))) (q (q (w 0x30a000c5870002 0x5b419580c70512 0x23e41c080490596 0x1c243858423009a) (w 0xd5405e86868017 0xcb419382cb11e2 0x1e42f887650092 0x1574348871d131a)) (q (w 0x226c00585f3114a 0xa2c0ed85d3070e 0x192c0da4013885a 0xe74144814d012e) (w 0x1cc02f841b05da 0xac1168017025e 0x18c07080550482 0x5600480530092)))) (q (q (q (w 0x226c00583e11199 0xa2c0ed85d3070e 0x18a005c013085a 0x90401540138092) (w 0x2407880d901c2 0x14095800a804f 0x5443886208017 0x19cc38987030e2a)) (q (w 0xa2c002812b0016 0x79a005c001085a 0xa443de812301b6 0x1bcc37f83370ba2) (w 0x146c34887230e16 0x16442c085a3114a 0x174c00783790a8e 0xd400f401583b6))) (q (q (w 0x17dc4e340358142 0xad441c81ca806f 0xb1429587330212 0xdc19b855f05a2) (w 0x17cc2c0889b001e 0x5400f85a30ba6 0x76c1bc8387006a 0xa2c00580050142)) (q (w 0x3f4003400f885a 0x160444d82d10846 0x1bac1bc82b5070e 0x1c4c3818715110a) (w 0x2c095800f0ce6 0x1e002842d0516 0x9c4005c02d0f01 0x146c23c867101ae))))) (q (q (q (q (w 0x14ac2d685a50aba 0x1b40bf80930ee2 0xe400d80c100f6 0x1dc45028a02801f) (w 0x5c03a806d0126 0x3c215803f069e 0x4003801b000a 0x9c400589de801f)) (q (w 0x24c23c85570a26 0x30403d806d02fe 0x2542d7400b8072 0x18ec1a780f100ea) (w 0x10ac38a8045007e 0x3c33987030016 0x1c00d8009000a 0x604d85870002))) (q (q (w 0x1ad432780970815 0x1633386bf0d62 0x1afc35887e50d6d 0x2e04680a4800f) (w 0x19ec338802f0c21 0x29a007c5c50ce6 0x3d402081e50be2 0x76c2f989c704d2)) (q (w 0xc38140158ee2 0x3343b8878b0ce2 0xc3401480230016 0xe01080930002) (w 0x19c432483e713dd 0x12c47380828017 0x140403980d7005a 0x6e0498379073a)))) (q (q (q (w 0x6c410808f0ded 0x24c04c831b073a 0xb3200dc7710516 0x1dc412785f100de) (w 0x2c2a980cd0126 0x141bc85010a8e 0x8c014801b0126 0x92001c0210006)) (q (w 0xa002c0130092 0x1d3c18540038b0e 0x12d426e88d9020e 0x57c0a184690222) (w 0xc401d80850926 0x1041a48011003a 0x40288033009e 0x24425c857e8017))) (q (q (w 0x41c0008129074a 0xa8434980908027 0x1d3c185801308a6 0x150c1a940138002) (w 0x38c1548169060e 0x1c4b9845f0fce 0x21a41a783db04fe 0x78c40f804307aa)) (q (w 0x4bc0098015019a 0x9a41e581a10372 0x7400883490016 0xcc02e804f0082) (w 0x400b80510062 0x6401240078006 0x4e01d80708023 0xb0a006c0190019))))))) (q (q (q (w 0x3c1968169080e 0x3401188c1012a 0x17400280110026 0x1c04980010006) (w 0x77419d4005802e 0x37c0f28023012a 0x4408680930386 0x5c003800100ba)) (q (w 0x57a002c003000a 0x5b407084730842 0xa4000800b0026 0x106424383871136) (w 0xc02e800509d2 0x5c05140058002 0x155c1384007800a 0xff404a81c3140a))) (q (q (w 0x16c049834f0046 0xc02e8005000e 0xf2a001c5870002 0x1603d807700ae) (w 0x14217809f028d 0x9c03a80090372 0x3540158241023e 0x47c00c80030002)) (w 0xc06a802b0482 0x4ac19e809b0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h69 h76 h95 h96 h97 h112 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u124 Z3071 124)
  have good : Claims4 f s2463378 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1290 18),(R u63 Z2385 63),Z3881⟩,⟨Z525,(R u98 Z1736 98),(R Z2751 u125 125),Z3983⟩,⟨(R u32 Z789 32),(R u98 Z1942 98),Z3337,Z4121⟩,⟨Z1058,(R u98 Z2145 98),Z3686,Z1058⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1366 u31 31) u59 59),Z2488,(R Z3909 u112 112)⟩,⟨(R Z640 u5 5),Z1780,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z4025 u112 112)⟩,⟨(R u82 Z906 82),Z1997,Z3495,Z4147⟩,⟨(R u82 Z1120 82),Z2205,Z3756,(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 Z329 69),(R u124 Z1424 124),(R u98 (R u82 Z2587 82) 98),(R Z3933 u76 76)⟩,⟨Z713,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨Z948,(R u56 Z2030 56),Z3577,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2285,Z3793,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z405,(R (R Z1499 u95 95) u125 125),(R u56 Z2653 56),Z3958⟩,⟨Z755,(R u69 Z1887 69),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4091⟩,⟨(R u82 Z1000 82),Z2091,Z3632,(R u82 Z1000 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u62 Z2332 62),Z3835,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1316 82),(R u63 Z2394 63),Z3885⟩,⟨Z531,Z1746,(R u56 Z2756 56),Z3997⟩,⟨Z795,(R u98 Z1950 98),Z3385,Z4127⟩,⟨(R u69 Z1065 69),(R u98 Z2157 98),Z3706,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z276 69),Z1381,Z2525,Z3913⟩,⟨Z648,(R (R Z1796 u67 67) u97 97),Z2921,Z4029⟩,⟨(R u82 Z912 82),(R (R Z2009 u111 111) u119 119),Z3517,(R u82 Z912 82)⟩,⟨Z1135,(R (R Z2221 u111 111) u123 123),Z3762,Z1135⟩⟩,⟨⟨Z336,Z1464,(R (R Z2615 u55 55) u59 59),Z3940⟩,⟨Z722,(R u98 Z1841 98),(R Z2989 u60 60),Z4055⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2061 u112 112) u120 120),Z3591,(R (R Z964 u67 67) u81 81)⟩,⟨(R u56 Z1189 56),(R Z2302 u61 61),Z3801,(R u56 Z1189 56)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1552 u96 96) u126 126),(R u124 Z2682 124),Z3965⟩,⟨(R (R Z775 u95 95) u111 111),(R u69 Z1894 69),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4104⟩,⟨(R u82 Z1012 82),(R (R Z2112 u73 73) u97 97),Z3639,(R u82 Z1012 82)⟩,⟨Z1242,(R u62 Z2341 62),Z3849,Z1242⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1325 82),(R u63 Z2401 63),Z3897⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z1763,(R u62 (R u56 Z2768 56) 62),Z4007⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),Z1965,Z3460,(R Z4134 u112 112)⟩,⟨(R u18 Z1083 18),Z2172,Z3722,(R u18 Z1083 18)⟩⟩,⟨⟨Z309,(R (R Z1392 u95 95) u123 123),Z2541,(R Z3922 u76 76)⟩,⟨(R u69 Z658 69),(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨Z922,(R u56 Z2014 56),Z3536,Z922⟩,⟨(R (R Z1154 u31 31) u55 55),Z2228,Z3773,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z346,(R (R Z1473 u31 31) u61 61),Z2623,Z3945⟩,⟨Z735,Z1866,(R u128 (R u124 Z3109 124) 128),Z4059⟩,⟨(R u18 Z972 18),Z2065,Z3596,(R u18 Z972 18)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2324 u111 111),Z3823,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3971⟩,⟨Z779,(R u34 Z1906 34),Z3321,Z4108⟩,⟨Z1032,(R u34 Z2119 34),Z3661,Z1032⟩,⟨Z1259,(R u62 Z2345 62),Z3868,Z1259⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1344,(R Z2456 u64 64),Z3904⟩,⟨Z628,Z1769,(R u56 Z2872 56),Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u55 55),Z3465,Z4141⟩,⟨(R u82 Z1107 82),(R Z2193 u59 59),Z3735,(R u82 Z1107 82)⟩⟩,⟨⟨Z320,(R u32 Z1399 32),(R u34 (R u18 Z2561 18) 34),(R Z3928 u76 76)⟩,⟨Z671,(R u98 Z1826 98),Z2958,Z4042⟩,⟨Z937,Z2020,Z3543,Z937⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2247 u60 60),Z3787,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R Z1494 u95 95),(R Z2644 u123 123),(R Z3952 u112 112)⟩,⟨(R Z749 u31 31),Z1880,(R u128 (R u124 Z3116 124) 128),Z4083⟩,⟨(R u18 Z985 18),Z2077,Z3617,(R u18 Z985 18)⟩,⟨Z1214,(R (R Z2328 u111 111) u125 125),Z3830,Z1214⟩⟩,⟨⟨Z518,(R u34 (R u1 Z1668 1) 34),Z2732,Z3975⟩,⟨Z784,(R u34 Z1918 34),Z3328,(R Z4115 u112 112)⟩,⟨Z1051,(R u34 Z2131 34),Z3680,Z1051⟩,⟨Z1274,(R (R Z2376 u112 112) u126 126),Z3877,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u18 Z1297 18),(R u63 Z2388 63),Z3882⟩,⟨Z528,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3985⟩,⟨Z790,(R u98 Z1943 98),Z3339,(R Z4124 u112 112)⟩,⟨(R u69 Z1059 69),(R u98 Z2148 98),Z3688,(R u69 Z1059 69)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1367 u31 31) u59 59),Z2499,Z3910⟩,⟨(R Z643 u5 5),Z1789,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4026⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3496,Z4153⟩,⟨Z1129,Z2211,Z3758,Z1129⟩⟩,⟨⟨(R u69 Z330 69),(R u124 Z1429 124),Z2594,(R Z3934 u76 76)⟩,⟨Z717,(R u98 Z1837 98),Z2965,Z4051⟩,⟨Z950,(R u56 Z2031 56),Z3578,Z950⟩,⟨Z1182,(R Z2297 u61 61),Z3794,Z1182⟩⟩,⟨⟨(R u1 Z408 1),Z1532,(R u56 Z2654 56),Z3961⟩,⟨(R Z772 u111 111),(R u69 Z1888 69),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4093⟩,⟨(R u82 Z1007 82),Z2093,Z3633,(R u82 Z1007 82)⟩,⟨Z1235,Z2333,Z3837,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),(R u63 Z2396 63),Z3886⟩,⟨Z557,Z1751,(R u56 Z2757 56),(R Z3999 u112 112)⟩,⟨(R u32 Z796 32),Z1955,Z3445,Z4128⟩,⟨(R u69 Z1069 69),(R u98 Z2160 98),Z3716,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1389 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3915⟩,⟨(R u69 Z652 69),Z1799,(R (R Z2933 u59 59) u61 61),Z4031⟩,⟨(R u82 Z914 82),(R (R Z2010 u111 111) u119 119),Z3521,(R u82 Z914 82)⟩,⟨Z1141,(R (R Z2222 u111 111) u123 123),Z3763,Z1141⟩⟩,⟨⟨(R u69 Z340 69),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3941⟩,⟨Z724,Z1852,(R u124 Z2994 124),(R Z4056 u112 112)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2062 u112 112) u120 120),Z3593,(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 Z1190 32),Z2307,Z3803,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1623 32),(R Z2696 u120 120),Z3967⟩,⟨(R (R Z776 u95 95) u111 111),(R u69 Z1898 69),Z3317,(R Z4105 u112 112)⟩,⟨Z1021,(R (R Z2114 u73 73) u97 97),Z3641,Z1021⟩,⟨Z1247,Z2342,Z3854,Z1247⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1332 82),(R u63 Z2402 63),Z3900⟩,⟨Z618,Z1764,(R (R Z2801 u120 120) u126 126),Z4011⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z1971,Z3462,(R Z4135 u112 112)⟩,⟨(R u18 Z1088 18),Z2174,Z3724,(R u18 Z1088 18)⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3923 u76 76)⟩,⟨(R u69 Z659 69),(R u34 Z1810 34),Z2946,Z4039⟩,⟨Z924,Z2016,Z3538,Z924⟩,⟨(R (R Z1155 u31 31) u55 55),Z2230,Z3774,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1478,Z2636,Z3947⟩,⟨(R Z745 u31 31),(R Z1874 u5 5),(R u128 (R u124 Z3110 124) 128),Z4060⟩,⟨(R u18 Z974 18),Z2067,Z3613,(R u18 Z974 18)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2325 u111 111) u125 125),Z3826,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z512,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),(R Z3972 u112 112)⟩,⟨(R u32 Z780 32),(R u34 Z1910 34),Z3323,Z4109⟩,⟨Z1038,(R u34 Z2122 34),Z3663,Z1038⟩,⟨Z1262,Z2351,Z3873,Z1262⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1349,(R Z2458 u64 64),Z3906⟩,⟨Z630,Z1770,(R u56 Z2875 56),Z4022⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u55 55),Z3467,Z4142⟩,⟨(R u82 Z1109 82),(R Z2195 u59 59),Z3739,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z322 u5 5),(R u32 Z1400 32),(R u98 (R u82 Z2577 82) 98),(R Z3929 u76 76)⟩,⟨(R Z694 u30 30),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4043⟩,⟨Z938,(R u56 Z2021 56),Z3553,Z938⟩,⟨(R Z1178 u119 119),(R u124 Z2252 124),Z3789,(R Z1178 u119 119)⟩⟩,⟨⟨Z401,(R (R Z1495 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3954⟩,⟨(R Z750 u31 31),Z1881,(R u124 Z3117 124),(R Z4085 u112 112)⟩,⟨(R u82 Z997 82),Z2080,Z3618,(R u82 Z997 82)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2329,Z3831,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z519,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3976⟩,⟨(R u32 Z785 32),(R u98 Z1932 98),Z3331,Z4116⟩,⟨(R u69 Z1052 69),(R u34 Z2132 34),Z3682,(R u69 Z1052 69)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2378 u112 112) u126 126),Z3878,(R (R Z1282 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1302 18),(R u63 Z2390 63),Z3883⟩,⟨Z529,(R u98 Z1740 98),Z2753,Z3993⟩,⟨(R u32 Z793 32),(R u98 Z1948 98),Z3341,Z4125⟩,⟨(R u69 Z1063 69),(R u98 Z2151 98),Z3697,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z244 69),Z1370,Z2511,Z3911⟩,⟨(R u69 Z646 69),(R (R Z1794 u67 67) u97 97),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4027⟩,⟨(R u82 Z909 82),(R Z2006 u111 111),Z3498,Z4155⟩,⟨Z1130,(R (R Z2217 u111 111) u123 123),Z3759,Z1130⟩⟩,⟨⟨Z334,(R (R Z1441 u76 76) u96 96),Z2597,(R Z3935 u76 76)⟩,⟨Z718,(R u98 Z1838 98),(R u62 Z2971 62),Z4053⟩,⟨Z952,Z2041,Z3579,Z952⟩,⟨(R u56 Z1186 56),(R Z2299 u61 61),Z3799,(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z417 1),Z1534,(R Z2671 u60 60),Z3963⟩,⟨(R (R Z773 u95 95) u111 111),Z1892,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4097⟩,⟨(R u82 Z1008 82),Z2096,Z3635,(R u82 Z1008 82)⟩,⟨Z1236,(R u62 Z2335 62),Z3841,Z1236⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u82 Z1322 82),(R u63 Z2398 63),(R Z3895 u76 76)⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z1752,(R u62 Z2762 62),Z4002⟩,⟨(R u32 Z797 32),Z1958,Z3446,Z4130⟩,⟨(R Z1071 u81 81),(R u98 Z2161 98),Z3719,(R Z1071 u81 81)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),(R Z3918 u76 76)⟩,⟨(R u69 Z653 69),(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2011,Z3524,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,Z3764,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z341 69),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3943⟩,⟨Z725,Z1854,(R u124 Z2995 124),Z4057⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2063 u112 112) u120 120),Z3594,(R (R Z967 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2311,Z3806,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u1 Z424 1),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2700,Z3969⟩,⟨Z777,(R Z1899 u97 97),Z3318,Z4106⟩,⟨Z1023,(R (R Z2115 u73 73) u97 97),Z3642,Z1023⟩,⟨Z1248,(R u62 Z2343 62),Z3861,Z1248⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1341,Z2446,Z3901⟩,⟨Z621,Z1765,(R (R Z2805 u120 120) u126 126),Z4017⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R Z1979 u55 55),Z3463,(R Z4136 u112 112)⟩,⟨(R u18 Z1089 18),Z2179,Z3726,(R u18 Z1089 18)⟩⟩,⟨⟨Z317,Z1394,(R u34 (R u18 Z2557 18) 34),(R Z3924 u76 76)⟩,⟨Z660,(R u34 Z1811 34),Z2947,Z4040⟩,⟨Z935,(R u56 Z2017 56),Z3540,Z935⟩,⟨Z1167,Z2236,Z3784,Z1167⟩⟩,⟨⟨Z361,Z1481,(R (R Z2641 u119 119) u123 123),Z3949⟩,⟨(R Z747 u31 31),(R Z1875 u5 5),(R u124 Z3113 124),Z4079⟩,⟨(R u18 Z981 18),Z2070,Z3614,(R u18 Z981 18)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2326 u111 111) u125 125),Z3827,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z513,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3973⟩,⟨Z781,(R u34 Z1911 34),Z3325,Z4111⟩,⟨(R Z1044 u5 5),(R u34 Z2125 34),Z3665,(R Z1044 u5 5)⟩,⟨Z1265,Z2362,Z3874,Z1265⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1363 u31 31) u59 59),(R Z2459 u64 64),Z3907⟩,⟨Z631,Z1777,(R u56 Z2878 56),Z4023⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,Z3488,Z4143⟩,⟨(R u82 Z1113 82),(R Z2196 u59 59),Z3745,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z323 u5 5),(R u32 Z1406 32),(R u98 (R u82 Z2583 82) 98),(R Z3930 u76 76)⟩,⟨(R Z695 u30 30),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨Z940,(R u56 Z2025 56),Z3572,Z940⟩,⟨(R (R Z1179 u95 95) u119 119),(R u124 Z2257 124),Z3791,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R (R Z1496 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨Z751,(R u69 Z1882 69),(R u124 (R Z3121 u123 123) 124),Z4087⟩,⟨(R u82 Z998 82),Z2086,Z3619,(R u82 Z998 82)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2330,Z3832,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z522,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3978⟩,⟨Z786,(R u98 Z1936 98),Z3333,Z4117⟩,⟨Z1053,(R u34 Z2134 34),Z3683,Z1053⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2379 u112 112) u126 126),Z3879,(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),(R u63 Z2392 63),Z3884⟩,⟨Z530,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 (R u56 Z2755 56) 62),Z3995⟩,⟨(R u32 Z794 32),(R u98 Z1949 98),Z3384,Z4126⟩,⟨Z1064,(R u98 Z2154 98),Z3703,Z1064⟩⟩,⟨⟨(R u69 Z275 69),Z1375,Z2513,Z3912⟩,⟨Z647,(R (R Z1795 u67 67) u97 97),Z2912,Z4028⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),Z3505,Z4159⟩,⟨Z1132,(R (R Z2219 u111 111) u123 123),Z3761,Z1132⟩⟩,⟨⟨Z335,Z1447,Z2598,(R Z3937 u76 76)⟩,⟨Z721,(R u98 Z1839 98),(R u62 Z2972 62),Z4054⟩,⟨Z961,Z2044,Z3589,Z961⟩,⟨(R u32 Z1187 32),(R Z2300 u61 61),Z3800,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1548 u96 96) u126 126),(R u124 Z2681 124),Z3964⟩,⟨(R (R Z774 u95 95) u111 111),(R u69 Z1893 69),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4103⟩,⟨(R u82 Z1009 82),Z2102,Z3637,(R u82 Z1009 82)⟩,⟨Z1239,(R u62 Z2339 62),Z3848,Z1239⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u82 Z1323 82),(R u63 Z2399 63),Z3896⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z1754,(R u62 (R u56 Z2767 56) 62),Z4005⟩,⟨Z805,Z1962,Z3456,(R Z4133 u112 112)⟩,⟨(R u18 Z1077 18),Z2170,Z3721,(R u18 Z1077 18)⟩⟩,⟨⟨Z308,(R Z1391 u123 123),(R (R Z2539 u81 81) u97 97),(R Z3919 u76 76)⟩,⟨Z654,(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),Z4036⟩,⟨Z917,Z2013,Z3525,Z917⟩,⟨(R (R Z1153 u31 31) u55 55),Z2224,Z3765,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z342 69),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨Z729,Z1855,(R Z3016 u126 126),Z4058⟩,⟨Z970,Z2064,Z3595,Z970⟩,⟨(R u56 Z1192 56),(R (R Z2323 u111 111) u125 125),Z3809,(R u56 Z1192 56)⟩⟩,⟨⟨(R u1 Z426 1),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2706,Z3970⟩,⟨Z778,Z1905,Z3319,Z4107⟩,⟨Z1027,(R (R Z2116 u73 73) u97 97),Z3651,Z1027⟩,⟨Z1251,Z2344,Z3866,Z1251⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1343,Z2453,Z3902⟩,⟨Z622,Z1768,(R u56 Z2871 56),Z4018⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u55 55),Z3464,(R Z4138 u112 112)⟩,⟨(R u82 Z1103 82),(R Z2191 u59 59),Z3733,(R u82 Z1103 82)⟩⟩,⟨⟨Z318,(R u32 Z1395 32),(R u34 (R u18 Z2560 18) 34),(R Z3926 u76 76)⟩,⟨(R u69 Z664 69),(R u34 Z1813 34),Z2948,(R Z4041 u112 112)⟩,⟨Z936,(R u56 Z2019 56),Z3542,Z936⟩,⟨(R Z1176 u95 95),Z2241,Z3786,(R Z1176 u95 95)⟩⟩,⟨⟨Z399,Z1490,(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨(R Z748 u31 31),(R Z1877 u5 5),(R u128 (R u124 Z3115 124) 128),Z4081⟩,⟨(R u18 Z983 18),Z2076,Z3615,(R u18 Z983 18)⟩,⟨Z1211,(R Z2327 u125 125),Z3829,Z1211⟩⟩,⟨⟨Z517,(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3974⟩,⟨(R u32 Z783 32),(R u34 Z1916 34),Z3327,Z4114⟩,⟨(R Z1046 u5 5),(R u34 Z2128 34),Z3670,(R Z1046 u5 5)⟩,⟨Z1268,Z2364,Z3875,Z1268⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1364 u31 31) u59 59),(R Z2460 u64 64),Z3908⟩,⟨Z634,Z1778,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4024⟩,⟨(R u18 (R Z900 u2 2) 18),Z1991,Z3491,Z4144⟩,⟨(R u82 Z1115 82),Z2200,Z3749,(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z328 69),(R u32 Z1411 32),(R u98 (R u82 Z2586 82) 98),(R (R Z3931 u76 76) u112 112)⟩,⟨Z707,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z4045⟩,⟨Z941,(R u56 Z2028 56),Z3575,Z941⟩,⟨(R (R Z1180 u95 95) u119 119),Z2276,Z3792,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z403,(R (R Z1497 u95 95) u125 125),Z2647,Z3956⟩,⟨Z752,Z1886,(R u62 Z3194 62),Z4088⟩,⟨(R u82 Z999 82),Z2089,Z3620,(R u82 Z999 82)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2331,Z3833,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z524,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨(R u32 Z787 32),(R u98 Z1937 98),Z3335,Z4119⟩,⟨(R u69 Z1057 69),(R u34 Z2137 34),Z3684,(R u69 Z1057 69)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2381 u112 112) u126 126),Z3880,(R (R Z1286 u73 73) u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
