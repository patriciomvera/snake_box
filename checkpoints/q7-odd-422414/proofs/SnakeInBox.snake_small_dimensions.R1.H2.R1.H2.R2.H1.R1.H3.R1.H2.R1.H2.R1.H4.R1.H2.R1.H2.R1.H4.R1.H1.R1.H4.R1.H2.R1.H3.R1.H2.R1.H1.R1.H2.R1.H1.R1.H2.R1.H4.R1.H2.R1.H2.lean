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
private def s2539082 : Store4 := (node (node (node (node (node (lf 155655) (lf 92487031301390908245950482) (lf 12765570287955624935450) (lf 3318163)) (node (lf 47830836387863) (lf 3825606689) (lf 1612345298024710182) (lf 15369109520)) (node (lf 87971601760398) (lf 129207314800843) (lf 134156727763122) (lf 117659421818926)) (node (lf 10994520702001000833058) (lf 102158438020455122562727954) (lf 3457327) (lf 133056342933606))) (node (node (lf 1663117) (lf 12685090997) (lf 6241755165) (lf 3285391)) (node (lf 48932092911641) (lf 1876169) (lf 8121032745) (lf 1875992)) (node (lf 10805813393) (lf 15906611405) (lf 1693419988130267192) (lf 128655075131446)) (node (lf 12684992683) (lf 14564368595) (lf 3506491) (lf 12684992683))) (node (node (lf 43432789811215) (lf 101167352037526) (lf 12913148743045081579550) (lf 3408249)) (node (lf 12550643867) (lf 127008023109831) (lf 129758144315562) (lf 126454307012636)) (node (lf 56628540153895) (lf 114912858267791) (lf 3416479) (lf 15704342595)) (node (lf 97318524477583) (lf 52232641470487) (lf 3162439) (lf 97318524477583))) (node (node (lf 6493974569610265067656) (lf 172627285393450) (lf 128658297356515) (lf 3441023)) (node (lf 1302559) (lf 15638077641) (lf 202317388120144) (lf 133051511095326)) (node (lf 7046897705) (lf 114912858316945) (lf 3178789) (lf 14362280022)) (node (lf 401449) (lf 66526426882121) (lf 3342675) (lf 401449)))) (node (node (node (lf 2617368583) (lf 133603213615283) (lf 121510733373595) (lf 3342691)) (node (lf 47830836371475) (lf 175925618933792) (lf 127558852821190) (lf 9664659472)) (node (lf 18144022470673) (lf 1679437) (lf 8121131123) (lf 126455514972206)) (node (lf 12550774955) (lf 133605361377491) (lf 3309875) (lf 16241328242))) (node (node (lf 1400987) (lf 16443220149) (lf 14832853149) (lf 3457393)) (node (lf 1269787) (lf 1630279) (lf 1925227) (lf 983064)) (node (lf 811043) (lf 1695823) (lf 208914994790492) (lf 117660227125306)) (node (lf 15906349229) (lf 14832836821) (lf 3408193) (lf 15906349229))) (node (node (lf 43433863667727) (lf 3825655849) (lf 14832771233) (lf 3539321)) (node (lf 14698143899) (lf 1646665) (lf 893035) (lf 10603487262)) (node (lf 88858040197222780681601030) (lf 114363102445710) (lf 3547567) (lf 13825253454)) (node (lf 96768768655502) (lf 12617996333166656798742) (lf 3244363) (lf 96768768655502))) (node (node (lf 3422740499) (lf 103916399583387) (lf 827491) (lf 9663873040)) (node (lf 18144022421519) (lf 1663051) (lf 1990771) (lf 12482723875)) (node (lf 11342766217) (lf 14027399313) (lf 3326245) (lf 128657491050586)) (node (lf 97318457409680) (lf 14564384981) (lf 3473751) (lf 97318457409680)))) (node (node (node (lf 4765048839) (lf 133053390684339) (lf 120960977551514) (lf 3457383)) (node (lf 47832447049751) (lf 680003) (lf 127008761233574) (lf 11677319192)) (node (lf 2214846481) (lf 7315529805) (lf 8121131093) (lf 102266795671606)) (node (lf 129205167055019) (lf 133055538446547) (lf 3424567) (lf 129205167055019))) (node (node (lf 10537279629) (lf 1396146674501828646) (lf 14832738461) (lf 3391859)) (node (lf 50031738724379) (lf 56630687948871) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 1876137) (lf 43435743043599) (lf 3129438) (lf 126456320278586)) (node (lf 26941189349415) (lf 1761367) (lf 3522881) (lf 26941189349415))) (node (node (lf 96217938927759) (lf 3825639449) (lf 1712289) (lf 3391869)) (node (lf 1286173) (lf 5973352521) (lf 7315497005) (lf 10603749406)) (node (lf 127005338443943) (lf 44535523155985) (lf 3490073) (lf 133054732320846)) (node (lf 3288719405) (lf 119311441649815) (lf 3457359) (lf 3288719405))) (node (node (lf 5570453523) (lf 103366643761306) (lf 1876195) (lf 95667175669776)) (node (lf 10551960966121102983182) (lf 12175256455500821782594) (lf 1666395641519816786) (lf 14630469667)) (node (lf 15637815465) (lf 63227757764691) (lf 3326247) (lf 15436914790)) (node (lf 32439284441139) (lf 52233044189267) (lf 3391835) (lf 32439284441139)))) (node (node (node (lf 13423149193) (lf 11363716797751741530132) (lf 6241869909) (lf 3359083)) (node (lf 12215107735) (lf 630857) (lf 7047274537) (lf 13825064984)) (node (lf 2214797329) (lf 15906480331) (lf 134705476960436) (lf 119858981978166)) (node (lf 3288703019) (lf 6241853525) (lf 3359035) (lf 3288703019))) (node (node (lf 112710479126669) (lf 101717107957927) (lf 6376087583) (lf 3309941)) (node (lf 50031738707987) (lf 98531217785703672605851654) (lf 130307900137643) (lf 117658213859356)) (node (lf 125356406571176) (lf 12322848423588720590862) (lf 3260675) (lf 14362001475)) (node (lf 1360113478899417126) (lf 52232775721031) (lf 3227973) (lf 1360113478899417126))) (node (node (lf 13892837519) (lf 8120639513) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 130307430383788) (lf 10604027934)) (node (lf 126455515512999) (lf 5436448785) (lf 3440927) (lf 15369683030)) (node (lf 401455) (lf 118761685827734) (lf 3293521) (lf 401455))) (node (node (lf 14228553877) (lf 103916332548268) (lf 1892455) (lf 113259361976336)) (node (lf 88521357582479) (lf 13893214411) (lf 134706483716275) (lf 100067235512366)) (node (lf 32438747504683) (lf 63227757748243) (lf 3326251) (lf 16242221170)) (node (lf 32439284424723) (lf 52232909905995) (lf 3244381) (lf 32439284424723))))) (node (node (node (node (lf 548871) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3514795)) (node (lf 30238247673863) (lf 21475295280) (lf 128108608643271) (lf 126453501706256)) (node (lf 87421510402190) (lf 14698537163) (lf 1099011914909499570) (lf 119858445107246)) (node (lf 10994736874783114616866) (lf 120410953392339) (lf 3522863) (lf 15436021862))) (node (node (lf 1269903) (lf 12416622741) (lf 12839352759550854397980) (lf 3375473)) (node (lf 84626873552489231146975240) (lf 1745101) (lf 108807751456828358694338600) (lf 15435874328)) (node (lf 319523) (lf 14832738445) (lf 1693419988130136120) (lf 12214796342)) (node (lf 15906218155) (lf 14832804051) (lf 3522875) (lf 15906218155))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 14832836817) (lf 3424633)) (node (lf 14698127515) (lf 117661570236615) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 30239724199943) (lf 114363102478534) (lf 3449251) (lf 983107)) (node (lf 96768768688294) (lf 47834326425623) (lf 3211591) (lf 96768768688294))) (node (node (lf 7674566190327676371080) (lf 172627285393434) (lf 133056343867619) (lf 3473791)) (node (lf 18144022454295) (lf 14027399305) (lf 202317388120112) (lf 10604183582)) (node (lf 89464347826477860678582280) (lf 14027448521) (lf 3195173) (lf 14630559834)) (node (lf 401425) (lf 66526426882073) (lf 3359063) (lf 401425)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 120960977617098) (lf 3359079)) (node (lf 47832446984211) (lf 175925618933792) (lf 127558852821158) (lf 10469212184)) (node (lf 2214846493) (lf 5436448843) (lf 66528306159701) (lf 128654538260526)) (node (lf 129205167038635) (lf 119861130461395) (lf 3391797) (lf 129205167038635))) (node (node (lf 1663131) (lf 1499191) (lf 121510733455517) (lf 3482023)) (node (lf 32437673631771) (lf 47834058006599) (lf 59930564976683) (lf 86871887822876)) (node (lf 10773348927599370633250) (lf 44535523139655) (lf 25502318700) (lf 119859250413626)) (node (lf 15906218125) (lf 16443449557) (lf 3440961) (lf 15906218125))) (node (node (lf 10671497359) (lf 3825655833) (lf 1810593) (lf 3187075)) (node (lf 120409073901723) (lf 5436416071) (lf 7315742797) (lf 95668115193886)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 3383707) (lf 15369617486)) (node (lf 96218677297294) (lf 12617996332616565440534) (lf 3293515) (lf 96218677297294))) (node (node (lf 5570224147) (lf 102816351084699) (lf 860261) (lf 85771570872336)) (node (lf 52229017165847) (lf 50033081294923) (lf 64329148555347) (lf 548899)) (node (lf 15637749927) (lf 941365585509941392) (lf 3162407) (lf 133055537627226)) (node (lf 97318457376912) (lf 14564384969) (lf 3490135) (lf 97318457376912)))) (node (node (node (lf 13745036271623) (lf 1482805) (lf 990912328639266970) (lf 3506535)) (node (lf 47832446984199) (lf 811075) (lf 1908841) (lf 12214255640)) (node (lf 18143888220177) (lf 7315628109) (lf 8121131061) (lf 12214362166)) (node (lf 15772016811) (lf 1744981) (lf 3473719) (lf 15772016811))) (node (node (lf 11611021453) (lf 1396146674501828630) (lf 995415378645057692) (lf 3424627)) (node (lf 32437673615379) (lf 47834057990151) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 1482925) (lf 52232104534031) (lf 3162371) (lf 128655343566906)) (node (lf 26941189349391) (lf 52232775721043) (lf 3547567) (lf 26941189349391))) (node (node (lf 113810124972175) (lf 8120639541) (lf 120960776274080) (lf 3416479)) (node (lf 10478164982626875818004) (lf 7047094345) (lf 130307900154029) (lf 113260301500446)) (node (lf 127005875314855) (lf 5436465225) (lf 3375389) (lf 13825409102)) (node (lf 3288719401) (lf 118211661586583) (lf 3490127) (lf 3288719401))) (node (node (lf 15944596496403) (lf 102816283967642) (lf 1908965) (lf 100065222246416)) (node (lf 10551960966121102950414) (lf 12175328519691929477186) (lf 1666395641519816754) (lf 15435874339)) (node (lf 12416524425) (lf 63228026200147) (lf 3424553) (lf 15704342629)) (node (lf 63225610018867) (lf 52233044189259) (lf 3473755) (lf 63225610018867)))) (node (node (node (lf 1171597) (lf 12416622771) (lf 6241869901) (lf 3391851)) (node (lf 14362591383) (lf 11953940565911115726914) (lf 66527500755017) (lf 14362001432)) (node (lf 88521357631633) (lf 14832771277) (lf 66528306077785) (lf 12214640694)) (node (lf 7315234859) (lf 7852466261) (lf 3391803) (lf 7315234859))) (node (node (lf 1171471) (lf 100617327796375) (lf 6376054863) (lf 3342709)) (node (lf 10671595675) (lf 118211393167559) (lf 129207851638955) (lf 119857237147676)) (node (lf 1368103) (lf 12322848423038629232654) (lf 3293443) (lf 14630469699)) (node (lf 1360113478899417102) (lf 52232775720983) (lf 3260741) (lf 1360113478899417102))) (node (node (lf 13892968591) (lf 66524279021593) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 7315726417) (lf 15369224222)) (node (lf 126456052383911) (lf 5436416017) (lf 3473695) (lf 126458199326806)) (node (lf 3288719377) (lf 118211594469526) (lf 3162451) (lf 3288719377))) (node (node (lf 1237015) (lf 103916332548252) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 87421577519247) (lf 129207314784459) (lf 133605898215603) (lf 102266258800686)) (node (lf 58827026571307) (lf 63228026183699) (lf 3359023) (lf 983141)) (node (lf 63225878470707) (lf 50033349713947) (lf 3293533) (lf 63225878470707))))) (node (node (node (node (lf 1161964990027153414) (lf 102816619602099) (lf 121510733439179) (lf 3162467)) (node (lf 47832447000599) (lf 21475295264) (lf 128108608413863) (lf 128652524994576)) (node (lf 1318945) (lf 15772278987) (lf 133605831098546) (lf 11677769774)) (node (lf 102816082665643) (lf 133605092925651) (lf 3162419) (lf 133056611369066))) (node (node (lf 1400975) (lf 16443187381) (lf 14832853205) (lf 3408241)) (node (lf 84628054252200188107210772) (lf 1876173) (lf 1049465172316979368) (lf 15704342552)) (node (lf 352291) (lf 15906480269) (lf 1693419987324829752) (lf 12482797626)) (node (lf 12685025453) (lf 16443416787) (lf 3350935) (lf 12685025453))) (node (node (lf 25840603750407) (lf 1515577) (lf 1810649) (lf 3449251)) (node (lf 120409073885339) (lf 126457663258823) (lf 129207784521898) (lf 133051376877596)) (node (lf 56628540203047) (lf 936862535504150670) (lf 3482023) (lf 117661569302606)) (node (lf 792729753094504590) (lf 12617996333166656897094) (lf 3342663) (lf 792729753094504590))) (node (node (lf 7674638247921714299016) (lf 172627285327898) (lf 133056612303075) (lf 3506559)) (node (lf 18144022454287) (lf 15638143177) (lf 202317387923504) (lf 11677319203)) (node (lf 11879653543) (lf 14027448465) (lf 3227941) (lf 15369715802)) (node (lf 97318524526737) (lf 66526426865689) (lf 3408215) (lf 97318524526737)))) (node (node (node (lf 2617434119) (lf 102266796671155) (lf 990912328639266970) (lf 3408231)) (node (lf 30238650327047) (lf 581699) (lf 1044962122311188646) (lf 10603446296)) (node (lf 18144022437905) (lf 6241755211) (lf 66528306159669) (lf 133052584837166)) (node (lf 15772000427) (lf 133055269994707) (lf 3359031) (lf 15772000427))) (node (node (lf 1663147) (lf 31339772796967) (lf 121510733389981) (lf 3539313)) (node (lf 50029859676187) (lf 56630151028807) (lf 58830516477995) (lf 10469269532)) (node (lf 1417385) (lf 52232238784587) (lf 25502318684) (lf 12483076154)) (node (lf 8707709976289488486540) (lf 16443482325) (lf 3473729) (lf 8707709976289488486540))) (node (node (lf 11745239183) (lf 8120639543) (lf 1777873) (lf 3219847)) (node (lf 14698373275) (lf 5973286983) (lf 893005) (lf 100066161770526)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 3211543) (lf 126457662455886)) (node (lf 1450033) (lf 119311441748167) (lf 3342667) (lf 1450033))) (node (node (lf 3422773267) (lf 103366643826858) (lf 893029) (lf 86871082516496)) (node (lf 17044242358287) (lf 58829979623499) (lf 64329148555315) (lf 13825064995)) (node (lf 12416589993) (lf 1728595) (lf 3211559) (lf 14630715482)) (node (lf 97318323159184) (lf 119311374647496) (lf 3539287) (lf 97318323159184)))) (node (node (node (lf 22541666230281) (lf 3825639475) (lf 120410617757850) (lf 3539303)) (node (lf 84023517546404981246148614) (lf 598083) (lf 8121032807) (lf 12482723864)) (node (lf 2214830105) (lf 14027432139) (lf 112434528969722038816768052) (lf 113261912113206)) (node (lf 15772115115) (lf 5973385299) (lf 3506487) (lf 15772115115))) (node (node (lf 13758505101) (lf 1396146674501730326) (lf 6376087639) (lf 3473779)) (node (lf 50029859659795) (lf 56630151012359) (lf 1630361895557480490) (lf 10469531676)) (node (lf 1876141) (lf 12322848423588720623686) (lf 3187075) (lf 12483231802)) (node (lf 26941189316623) (lf 48934106587207) (lf 3178821) (lf 26941189316623))) (node (node (lf 113811198713999) (lf 3825541145) (lf 1859683) (lf 3441021)) (node (lf 121508719730843) (lf 7047159881) (lf 130307833233612) (lf 117658348077086)) (node (lf 127005875364007) (lf 44535523123217) (lf 3359007) (lf 119861129461846)) (node (lf 3288719401) (lf 118761685926086) (lf 3539279) (lf 3288719401))) (node (node (lf 29139004497941) (lf 103916399665309) (lf 1941733) (lf 102264245534736)) (node (lf 10551960965571011592206) (lf 120410416455883) (lf 1666395641519685682) (lf 15704342563)) (node (lf 15637881001) (lf 63228026216531) (lf 3162411) (lf 15705350250)) (node (lf 32439150206995) (lf 51133398278219) (lf 3490139) (lf 32439150206995)))) (node (node (node (lf 1269901) (lf 12685058227) (lf 6241869853) (lf 3457387)) (node (lf 14362787991) (lf 1679561) (lf 66527500754985) (lf 14630469656)) (node (lf 10805829789) (lf 15906513101) (lf 66528306077753) (lf 15369420854)) (node (lf 7315267629) (lf 7852499029) (lf 3440955) (lf 7315267629))) (node (node (lf 43431850270727) (lf 101167352135846) (lf 6376054815) (lf 3252619)) (node (lf 102815008792731) (lf 127007486189767) (lf 129758144512202) (lf 10469810204)) (node (lf 30239724216359) (lf 114912858300615) (lf 3326211) (lf 827459)) (node (lf 1360113478899384334) (lf 48934106488855) (lf 3293509) (lf 1360113478899384334))) (node (node (lf 113811198828687) (lf 12416614568) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 7315726385) (lf 126454441230366)) (node (lf 1384489) (lf 12396576851988690042896) (lf 3490079) (lf 128657222615126)) (node (lf 3288702993) (lf 1777753) (lf 3195219) (lf 3288702993))) (node (node (lf 30238247673875) (lf 103916332482716) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 87971601793174) (lf 14698520779) (lf 134156727894226) (lf 11677491246)) (node (lf 58827831877675) (lf 102157552558725185994768402) (lf 3408175) (lf 1876088)) (node (lf 63225610002451) (lf 12765570287955625001034) (lf 3342685) (lf 63225610002451))))) (node (node (node (node (lf 1543626759) (lf 133602945179827) (lf 121510733439131) (lf 3309923)) (node (lf 30238650327059) (lf 21475229728) (lf 127008828350631) (lf 133050571571216)) (node (lf 18144022470681) (lf 15772377291) (lf 2007157) (lf 15369355310)) (node (lf 129204361732267) (lf 133605361361107) (lf 3277107) (lf 15704457322))) (node (node (lf 1663119) (lf 12685058197) (lf 14832853197) (lf 3441009)) (node (lf 84628054252200188107210760) (lf 125358554317000) (lf 128108407095464) (lf 16241279000)) (node (lf 417827) (lf 8707854109071898132620) (lf 7852630109) (lf 113262180548666)) (node (lf 15906250925) (lf 14295916693) (lf 3375425) (lf 15906250925))) (node (node (lf 43432789794823) (lf 3825655861) (lf 1810641) (lf 3473785)) (node (lf 12550660251) (lf 126458200129735) (lf 1941613) (lf 10469965852)) (node (lf 56628540137479) (lf 114363102478478) (lf 3514795) (lf 119860592590926)) (node (lf 96768768688270) (lf 12617996333166656897046) (lf 3162443) (lf 96768768688270))) (node (node (lf 7674638256168252850316) (lf 1414162721943142426) (lf 1876069) (lf 3539327)) (node (lf 52229017165851) (lf 15638012041) (lf 202317119488048) (lf 12214255651)) (node (lf 12416524455) (lf 14027432081) (lf 3309861) (lf 126458467762266)) (node (lf 97318524493969) (lf 66526426767385) (lf 3424599) (lf 97318524493969)))) (node (node (node (lf 4764917767) (lf 133053122248883) (lf 120960977617050) (lf 3424615)) (node (lf 47830836371463) (lf 614467) (lf 127558852591782) (lf 286744)) (node (lf 2214846489) (lf 6241787981) (lf 7852679253) (lf 11677925422)) (node (lf 12550791339) (lf 133055538430163) (lf 3408183) (lf 12550791339))) (node (node (lf 909820593553129612) (lf 31339772796951) (lf 14832803997) (lf 3359091)) (node (lf 50029725442067) (lf 56630687899719) (lf 1630362445917470794) (lf 95667980976156)) (node (lf 1482921) (lf 52232238784583) (lf 25502253148) (lf 15369453626)) (node (lf 1433647) (lf 16443416725) (lf 3506497) (lf 1433647))) (node (node (lf 13892722831) (lf 66524279136281) (lf 1777825) (lf 3375485)) (node (lf 981886983952629915) (lf 7047028807) (lf 892973) (lf 102265185058846)) (node (lf 100617059377319) (lf 5436465229) (lf 3424537) (lf 128656685744206)) (node (lf 3288719405) (lf 119311441748119) (lf 3359055) (lf 3288719405))) (node (node (lf 5570256915) (lf 103366643826842) (lf 958565) (lf 9663963152)) (node (lf 10551960966121102983190) (lf 58829979639883) (lf 64329148424243) (lf 14362001443)) (node (lf 11879653513) (lf 50033618231379) (lf 3309863) (lf 15435874405)) (node (lf 1466419) (lf 1794139) (lf 3359067) (lf 1466419)))) (node (node (node (lf 40133852274697) (lf 7852204085) (lf 1810525) (lf 3342697)) (node (lf 118209782210711) (lf 630851) (lf 7047274569) (lf 548888)) (node (lf 2214830097) (lf 14832738507) (lf 134706483601589) (lf 117659958689846)) (node (lf 1417261) (lf 6241820755) (lf 3522871) (lf 1417261))) (node (node (lf 13758603405) (lf 1396146124410372118) (lf 6376087631) (lf 3539315)) (node (lf 50031738740763) (lf 98530627489893313900199942) (lf 130307900334283) (lf 113260167282716)) (node (lf 1876149) (lf 12322848423588720623630) (lf 3195139) (lf 13825065027)) (node (lf 25841409253391) (lf 48934106587159) (lf 3195205) (lf 25841409253391))) (node (node (lf 11745353871) (lf 8120639529) (lf 63229100089443) (lf 3473789)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 130307833233580) (lf 119857371365406)) (node (lf 100067236446375) (lf 5436465169) (lf 3408159) (lf 14362124374)) (node (lf 3288719377) (lf 118761685926038) (lf 3244369) (lf 3288719377))) (node (node (lf 46731190542357) (lf 103916399599773) (lf 2007269) (lf 9664225296)) (node (lf 88521357615255) (lf 129206509478091) (lf 1666395090623021106) (lf 983075)) (node (lf 1400875) (lf 50033618214931) (lf 3244331) (lf 16241279077)) (node (lf 63225878454323) (lf 51133398278171) (lf 3539291) (lf 63225878454323)))) (node (node (node (lf 1400973) (lf 16443154611) (lf 6241820701) (lf 3539307)) (node (lf 48930482233367) (lf 1745097) (lf 8121032777) (lf 827416)) (node (lf 10805829777) (lf 14027432077) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 11879686315) (lf 7852433429) (lf 3473723) (lf 11879686315))) (node (node (lf 25840603766799) (lf 101167352135830) (lf 6375989279) (lf 3375481)) (node (lf 120407194837147) (lf 127008023060679) (lf 129758144512170) (lf 15369207836)) (node (lf 56628003282983) (lf 114912858300559) (lf 3350935) (lf 15435874371)) (node (lf 1360112928808026126) (lf 52232641470535) (lf 3342661) (lf 1360112928808026126))) (node (node (lf 44532435656719) (lf 1531963) (lf 133606435250403) (lf 3408255)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 7047094321) (lf 128653464518686)) (node (lf 3825606697) (lf 14027448525) (lf 3522847) (lf 133055269191766)) (node (lf 401453) (lf 66526426882133) (lf 3277139) (lf 401453))) (node (node (lf 30238650343447) (lf 103915929829532) (lf 1612345848116068390) (lf 9664503824)) (node (lf 87971601793166) (lf 15772262603) (lf 134156727894194) (lf 113261375242286)) (node (lf 58827831894059) (lf 102158438002440724053245970) (lf 3440943) (lf 128658296356966)) (node (lf 92484965266054652776169490) (lf 12765570287955625000986) (lf 3211615) (lf 92484965266054652776169490))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c23c5c38907a9 0x11ea3c6c1e303b2 0x11f23c7c28d0526 0xa9a3c8c1230252) (w 0xb5c1a3479385be 0x1e3427347958696 0x1e6632e860a8f2f 0x169c2aac65d0aa9)) (q (w 0x1e76322857e8f37 0xa1a3cfc65d0b4d 0x2dc07747a18f36 0x1e9601283468f47) (w 0x16c21b0c361068d 0x1e9e14485b18a92 0x157414485470b5d 0x1eae32286428f53))) (q (q (w 0x191431347ad8b56 0x78c14446438c86 0x1ec622f84888f5f 0x147a3d9c65d0af5) (w 0x2dc39847b5892a 0x199429847b78ece 0x15743ddc5470f73 0x14c23dfc0f30f7b)) (q (w 0x18fc3e0c54b0cb6 0x1f1632e863e8f87 0x196a3e3c2590a45 0x1e6431f47c98cba) (w 0x12543da847b0f97 0x166632e85988f9b 0x12043e7c5450c21 0x1f4e0b3823e8fa3)))) (q (q (q (w 0x1ed23e4c7c90c7d 0x18fc29047d58f86 0x15ee3cf857a8faf 0x102a3e2c7c50b19) (w 0x1f0c29047d98602 0x1f76122823e8fb7 0x102a3efc16b094d 0xc543c947e18712)) (q (w 0x188a3f1c3490f27 0x139c32d87e58cba 0xd223f3c4950a62 0xac07f47e9804e) (w 0xd2c3ca82c68fd7 0x157e2a4855e8fdb 0x8fa3f7c1910395 0x1ecc31147f18416))) (q (q (w 0x1fd60ec82888fe7 0x156a3fbc7c30a45 0xf123fcc5810c56 0x1ec11f47fb8552) (w 0x1ffe05b80f08ffb 0x10423f1c7e30695 0x2006181834b0046 0x123c401c1750479)) (q (w 0x12543cb480582a6 0x201e0bf81ba8f2f 0x402404c3650691 0x192c2c2480b823e) (w 0x80609582010ac2 0x8c22c2c0970205 0xeac27e480d849a 0x1462407c38507ae))))) (q (q (q (q (w 0x144c2954225844a 0x75425084e29023 0xb5c16f83d89027 0x205e3f2860a902b) (w 0x190c271481989c2 0x132424a881b8a4a 0x71c01384c0903b 0x20862cc85a6903f)) (q (w 0x16e23c9c3a10f25 0xa6c2fc88238c7a 0x55424545f98846 0x209e02e80fe904b) (w 0x193a414c0570df1 0x18ac2e8482b8a96 0x174e30185d2905b 0x16a22a1c5430b21))) (q (q (w 0xa1c417c6510ca6 0x20ce21a86d69063 0x166a41ac65d0bdd 0x20e62ab88378ca6) (w 0x16fa41dc8350c9d 0x15a414d883d8a7e 0x21061b182a6907f 0x2102421c2c10685)) (q (w 0x19842984841884e 0x1c0c02e8746908b 0x10dc21d8754908f 0x212e2a285809093) (w 0xa9a426c5ad037a 0x10f43a2484f86be 0x10ec36a48518da6 0x1632428c851087e)))) (q (q (q (w 0x1eb4291458d8cba 0x21562c685a690a7 0x7bc1314857846a 0x16562a3859490b3) (w 0x156442dc6450bcd 0x217e32e85e290bb 0x8da2acc5430ab1 0x198a430c55d0b2a)) (q (w 0x14c42c088638c56 0x160a432c1bd0b03 0x9343b045838a92 0x55412148678e2e) (w 0x21ae329865090d3 0x178a2a3c5470ab9 0x16407f455d8f3e 0x71a437c0c710db))) (q (q (w 0x1d6409c487180ba 0x21d62da829a90e7 0x14fe095853f0ad1 0x72a2b4c05b0395) (w 0x9c413682390046 0xc0c2084877830a 0x21ee02b80fe90f3 0xd2a43ec47709fd)) (q (w 0xa4136487f87a6 0x15c081488184de 0x1302442c0c71107 0x17408148878322) (w 0x222e22f84be9113 0x173a446c84d050d 0x194c2f8488f8cba 0x14122f2c5e51123)))))) (q (q (q (q (q (w 0xb041a4489388be 0x225e416855a912b 0x1c022c8c79d0b21 0xd0a3cec6cb087a) (w 0x226e1a48899804e 0x227636d843d0eb1 0x227e37f843f0d95 0x1d52419c8330da9)) (q (w 0x20ce419843d0872 0x123a450c3030815 0x5540e548a382aa 0xd1c163802d114b) (w 0x196a453c05b0692 0x1e7e29882870f3e 0x22a637184390ed9 0x1d4a455c49508fd))) (q (q (w 0x1d82456c6e3087e 0x3ca457c6e3087a 0x205c27347a98f52 0x22ce22b86de9163) (w 0x11dc27e48b58dc2 0x63c0e348b788e2 0x3ca45dc05b1173 0x1b023fcc1bd0ff2)) (q (w 0x22f639886dd0156 0x18a2332c6030cc9 0x130423248bf8a8a 0x6a426048c18056) (w 0xc7426c48c38342 0x197430c48c588ea 0x992464c63f118f 0x75c14448cb82fe)))) (q (q (q (w 0x75c4268288919b 0x233e3f984e2909b 0x182319c6450c65 0x1862468c01f004a) (w 0x197431746198fca 0xa1246ac5a711a7 0x236629688d7905e 0x193a426c1451099)) (q (w 0x237625788db918e 0x18ba46fc8d30c45 0x2386296882b9056 0x238e10d822104dd) (w 0x14a4472c86b0c81 0x32c07f48e78a42 0x23ae410826291d3 0x16440df48ed850a))) (q (q (w 0x23be32585328b23 0x23c609580050ac2 0x142437148f382f6 0x23de329863091eb) (w 0x8ca47cc8d30c7d 0x18fc2c785230776 0x18bc318854b0a82 0x8cc3e285228a83)) (q (w 0x150427a83c10766 0x18c4329860c8783 0x163e12687868a83 0x18be0dd857b050d) (w 0x14ce29a85330009 0x14bc29ac86b0c49 0x23ee28484f48c63 0x166c2bec6530af9))))) (q (q (q (q (w 0x23fe12c869a91fb 0x2406125824d0d51 0x1be2410c82104c9 0x93c3464903849a) (w 0x15262a485a2920b 0x1202483c07b0205 0x11c42314909828a 0x242e2cc864e88c7)) (q (w 0x13122c9c5450b25 0x1312486c0290056 0xf02487c025004e 0x14921e0c1fb0a12) (w 0x1f942e74911892a 0x18a42a285ac8b9f 0x13943f2c2890a8b 0x24560fd84f69227))) (q (q (w 0x8ca48bc8cf0375 0x187248cc28510aa 0x246e2cf861d8c56 0x24760d081a5038d) (w 0x184248fc165038d 0x7ec13145938b26 0x248e329861a9243 0x246e132891b0961)) (q (w 0x6ea492c54904c1 0x15f430d47f38fe6 0x176e32585da8afb 0x186e14d837d0b6a) (w 0xbc42da864b0b8d 0x109442045c78536 0x249e264852e9083 0xf5c15d83e9054d)))) (q (q (q (w 0xb64162492987b6 0xf62495c3db07ae 0x1052496c3eb0576 0x1324272492f8712) (w 0x24ce322860e9263 0x3f2467c8cf0379 0x1f4c0ac4935889e 0x24de160834a8fa7)) (q (w 0xd1a49cc4270821 0x109c153493b8046 0x24fe213840a927b 0x25060e3802901fd) (w 0xf5c4a1c3a9054d 0xd1a40ac31b102a 0xaec1a1494580ba 0x252618b840e928f))) (q (q (w 0xf624a5c13303d9 0xfac15347938f26 0x4b412e494d87d2 0x25461d182a6929f) (w 0x24f24a9c0530f19 0x112c07e4955884a 0x25661f1852292af 0x4b40f4495b8a12)) (q (w 0x7bc13941e983d6 0x257622580fe83d7 0x257e0648415004e 0x3fa4b0c33d07a9) (w 0x1634311496388a2 0x259e015834692cb 0x164c11a496992ba 0x64c0e5459388fe))))))) (q (q (q (q (q (q (w 0x237646e852e92d7 0x213a4b6c61d0965 0x14c1a2484f86c6 0x59c0ac434586ca) (w 0x25c63e9824292df 0x25ce3a584370ec9 0x152c4bac64f0a5d 0x1447785b48a97)) (q (w 0x5c00988ef8536 0x294053807700e6 0x7e447840178226 0x22c423e407783e2) (w 0x1462458c495028a 0x10dc3b649778452 0x12c07f49798ea6 0x1c6421b871492f7))) (q (q (w 0x1a6421b869c92fb 0x2606105824292ff 0x21243a384350e89 0x1d6421d874a9307) (w 0x261610582728eb3 0x144441fc83f0255 0x10ec3ae49878a26 0x10ec33c49898e9e)) (q (w 0x10ec380498b8cf6 0x10d4381498d8dfe 0x10d434e498f8e02 0x92c34849918d36) (w 0x51435149938df2 0x8cc11b89930496 0x265620e852e9327 0x47c07f49978992)))) (q (q (q (w 0x11824cdc04b1333 0xb64161446188e2 0x267e02c8100933b 0x13f24d0c38907ad) (w 0xe1c20789a3875a 0x23ae4758286934b 0x213c4d3c3010685 0x117c38482b10dfe)) (q (w 0xa224d4c2a90e0e 0x19ca42ac23310aa 0x1e324d5c6f9007e 0x10524d6c1cd038e) (w 0x20407749499292 0x82c28249af887a 0x26ce24384629363 0x1fda4dac6530aad))) (q (q (w 0x224432f49b78a12 0x26ee29883fd1373 0x26f600a825b014d 0x123a4dfc2eb11dd) (w 0x102a4e0c2e105ae 0xa124e1c40f0056 0x152c2f7485390a6 0x9ca4e2c3fd0bdf)) (q (w 0x12ee06584150976 0x624e3c4c9095d 0x26d42f849c985ba 0xa6c41185d68be3) (w 0xdbc47745d786ba 0x2b4200482386ee 0x8a413649b585de 0x2ac07749cb843e))))) (q (q (q (q (w 0x19a4084868a939b 0x273e16083da8213 0x24ea48fc91f0395 0x964292493b8056) (w 0x274e1ee89d18d22 0x9643e1c7c30a49 0xd8617a836093ab 0xd1a4ebc20b09fd)) (q (w 0x2fc07f49d98606 0x27760f7850093b7 0x27722cac5950bd5 0x6544c249df8a0e) (w 0x278e0b2815893c3 0x199629886650bd5 0x1ef43d149e58792 0x27a632f853093cf))) (q (q (w 0x14c432886530cbd 0xa6a32fc5290ca3 0xf8c34845bf8b7e 0x27b622a84c493d7) (w 0x97426284f90479 0x1364096818d02b2 0x63615187070a2e 0x18423ddc7bb0be9)) (q (w 0x11ec431c53110c6 0x10e44f8c49513df 0xf5404b82a90d96 0x1c24383894d1252) (w 0x1c3c0c684fd08aa 0x68c4f6418d8546 0x27b638384d90f9a 0x197431f89030a41)))) (q (q (q (w 0x131422a847b0c16 0xaa426c84950346 0x1c1c28383ab07aa 0x14924f9c7090546) (w 0x1c2424a847b0f96 0x27de02c810293eb 0x14c24fcc82f0a5d 0x27f631589fb8cc6)) (q (w 0x11ea4f8c9f10e11 0xd3424a88199032 0xaa404c8059068e 0x11544a6892907aa) (w 0x63438789f309fa 0x1c2415184c70e0e 0x27f4314418d8e06 0x12544f9c4e10c53))) (q (q (w 0xb1c1a1834d0e1e 0x1c24263818d131e 0x1c1c4a683d4831b 0x41407e49ff8546) (w 0x14c42a5865a9403 0x280e30185ea8a97 0x1aba4f2c09113c9 0x141c4f64a05883a)) (q (w 0x11544f849ed8546 0x27b4504c4fd140f 0x1c0438782b1086e 0x63437f82c513fe) (w 0x1c3c4f587090e06 0x63416289ff0e02 0x99c2a48666831b 0x242c29742678a62)))))) (q (q (q (q (q (w 0x7bc06686fb04c6 0x105c1d685010152 0x131c0c684150816 0xf5418282c4831b) (w 0x106c003882293db 0xf241e2833b0936 0x179c2e8851f0a52 0x1914315863f0c9e)) (q (w 0x196c33086630cba 0xc1437f85310562 0x131c38286e50dfa 0x1c24387850705d2) (w 0x27ac25b84fd0e06 0xc1c380870f131e 0x12dc27e83ab13da 0x190c270418d831a))) (q (q (w 0x16c4142449b8f6a 0x179e08280fe896f 0x199c321c5b30b2d 0x3fa4ffc5310466) (w 0x93c4ff4a0b804e 0x240c3ed4a0d810a 0x122c11d81568fb7 0x1362507c45f094e)) (q (w 0xa8c1eb8a0f025a 0x13f428283ab0e0e 0xb0a507c18d08be 0x129c2628489060a) (w 0x117c508c12d0346 0x285632182369427 0xa8c5078a1309b1 0xf520c6c18d0e0e)))) (q (q (q (w 0xf741ea4a0f858a 0x285e16383429427 0x1b2a50cc65313d1 0x138c298843912a6) (w 0x197431586230cc6 0x125423d860b0c22 0x9426284550e1e 0xd0c1a382a90e12)) (q (w 0x198e10f85188c17 0xf5c38049538e0e 0x149423d83dd0562 0x1974322863f0c1e) (w 0x27fc32d866100f6 0x125437c89030a62 0x1b2c08d80da9437 0x107405480b70d5e))) (q (q (w 0x138c29782630f1a 0x16cc311864f0b46 0x14c432d86670cba 0x81c10586fb04f2) (w 0x115438784951436 0xc940f7895309fa 0x182c37f84370e12 0xc64190831d09a6)) (q (w 0x131c0c68707054e 0x125428387da89a7 0x254e0ac823c8fb7 0x89428c812f0fb6) (w 0x10dc26985010e1e 0xc64263860b0dfe 0x6341538709063a 0x4bc0ac44d38e0e))))) (q (q (q (q (w 0x102c381460b847a 0xc8418c84d30fb7 0x134e383818d054e 0x198e27e86630a09) (w 0x6342698a1b88be 0x244077418d8e0e 0x1be412787c289a7 0x138c21c8628943b)) (q (w 0x13c02c878d0d96 0x27543484a1f868e 0x96434849d587ba 0x288e31f89d09443) (w 0x25c512c2c507b1 0x25d40908a04944f 0x197431184e30f1a 0x275422985310cb6))) (q (q (w 0x1c0c50f86ff086e 0x25d638484950712 0xa6c302864b0b69 0xd4c288845d13ab) (w 0x184c27087b508f6 0x197430186230c7e 0x12541e285e30bd6 0x1bfc4c689eb0562)) (q (w 0xc744ba8701142e 0x1bf418483190642 0x12a427487050dca 0x1c3c0c6836d098e) (w 0xc1450b45e38e12 0x178c0c682a7070a 0x217c51145eb8e0e 0x1bfc15889eb078a)))) (q (q (q (w 0x263c38084950bd6 0x1c1c1538387070a 0xdb4384870f0bc6 0xd344f945eb831a) (w 0x263c2f584c7092a 0x178c1538387070a 0x1c24387818d0e0e 0x17ae4f583c48bc7)) (q (w 0x902309c49508f5 0xba4262497582da 0x287e0a9848a940b 0x28a626280290821) (w 0xe1c15383190642 0x16e62dc829a9457 0x1242515ca2b0e05 0x166a3efc4890fbe))) (q (q (w 0x2866132859b9432 0x1bec08186cb016e 0x5dc01281950052 0x1bfc18c8437098a) (w 0xe1416083d3054e 0x28b622f818d0e0e 0x632517c22904dd 0x1f7c51683ef0716)) (q (w 0x28c62f1870708be 0x28c41518a1109b1 0x1c1c22f87df145a 0x6343838a2b0bc6) (w 0x285a0c6c5e308be 0x178e153884f05ee 0x1c0c49fc2fb127d 0x12960b584a49423)))))))) (q (q (q (q (q (q (q (w 0x14c22dec5bd0535 0x1e942604a2b8872 0x1492516c2f706be 0x1f261278a2b0f92) (w 0x27d2518c45509f9 0x198c22a870f04b2 0x20f42b849f58e0e 0x144412d81490536)) (q (w 0x183c3da852508fa 0x198432e86450c7e 0x1b2c3e48a2b0cb6 0x125438286e50dfa) (w 0x1c1c33184550e1e 0x96c04b8a1c84b7 0xaa415682b507b6 0x1c3c24a843713ea))) (q (q (w 0xf743488a110e12 0x63451686ff141e 0x96e38382a70612 0x178c37f82b113dd) (w 0x1c243878495086a 0x1c04383866308aa 0x1c1c1538a1104b6 0x96408a828484b7)) (q (w 0x17d630185f48ae3 0x1bea3e4c0cd0829 0x5dc054826b04ce 0x20f60f784c1082a) (w 0x8ca2e8c9fd0ba1 0x27b425e49ef8122 0x27f63ea870893eb 0x2634508c3e9141d)))) (q (q (q (w 0x1c3c15889f0943b 0x28b63808a2b8e12 0x240c11983bd0a49 0xc1426043bd8df2) (w 0x82c37d826102ee 0x18fc2cb85a3077a 0x196c333865d0b66 0x1c244f884950a62)) (q (w 0x28b437f83bd83de 0x1404380870f031a 0x12f22cbc4fd08aa 0x16ce25f85a3805a) (w 0x16cc22a89eb0f99 0x1bee38486ff0562 0x28b6266841b0a51 0x192c32785b50536))) (q (q (w 0xf8432d86050cba 0xef44fe853108ba 0x13a438286e50dfa 0x4ec11e43bd8952) (w 0x148423e82451206 0x1974322863f0c1e 0x1154298865b0cc2 0x125437d83bd0a0a)) (q (w 0x1c243878393031a 0x1c042cb825b0a0e 0x166e2cd8262877b 0x141227cc4f913e9) (w 0xaa450484f9140e 0x96c0c683e907aa 0x184c38444f98e1e 0xef627c83bc8b6b))))) (q (q (q (q (w 0x1f6437f82b11411 0x20f227cc709084a 0x174419a460f8602 0x198612c88528ba3) (w 0x114c348810507c6 0x1c2415885d1069a 0x102c3ec82e90dfe 0x96c2cb8507075a)) (q (w 0x1c041de87030e1e 0x165c1d584f88b2f 0x1c0c387825b0e02 0x1f6450744f9877a) (w 0x17461f484250b2f 0xea437dc3070815 0xef438184f9141e 0x1c0c0c6860f04b6))) (q (q (w 0x165a307c501077a 0x13e430783ab075a 0xef612d83bd0e06 0x263c27cc4250fb1) (w 0x944b183468b2f 0x10e426086cb0052 0xfa42e8870313da 0x6341de8a1d0b2e)) (q (w 0x26e41ff425b84b6 0xb041ea43bd8a62 0x222c22f85a28b2f 0x96e0c6825b0b47) (w 0x17aa2e8c0230201 0x16d4308862b0bd2 0x183e02080f08bd3 0x16ca308c2a90671)))) (q (q (q (w 0x18ae12d818d09f6 0x20f61a683650f2d 0x188c41e87e9142d 0x196c4f8865d0552) (w 0x28ac37f85310e1e 0x11544c787090e02 0xa9c1d2862b09fe 0x62315c25b0e0e)) (q (w 0x11dc112465b82d2 0x146623b8518844b 0x1362253c473094d 0x11d426a44d988ea) (w 0x135e23a84d689ab 0x60a32ec3ad12ed 0xa3c1794183824a 0xbc614782f085e7))) (q (q (w 0x1452251c46b0945 0x49c101451588de 0x7fe09381fe8407 0xe020a4c1230291) (w 0xa441be43818522 0xdfe148837e86fb 0x5320c0c1250301 0x48c0a5414d8246)) (q (w 0xae614682b88297 0x116a15bc28d056d 0x4a422c445b8252 0x1176094845c88b3) (w 0x25aa3d1c4390f45 0x49c100490380ae 0x258e02c89688403 0x26fa479c12511e5)))))) (q (q (q (q (q (w 0xa444114969851e 0x14ee29d80049047 0x1229ec53d0009 0x14e400245378a6e) (w 0x14e62b0812a800b 0x4aa2b0c5630255 0x159c09545638aca 0x58e2b981628257)) (q (w 0xa6a10cc58b0431 0x16ec14d45658b6e 0x11062ff84408537 0x862298c6670a61) (w 0x19142a742198ca6 0x58e32281628a9f 0x18122a8c6030aa1 0x192c2e045678c96))) (q (q (w 0x15ae325856a8ae7 0x17722bac64b0ae9 0x193429b458b8c9a 0x158632685608a6f) (w 0x158a2b2c64d0ac9 0x18f42dc45638c7a 0x1631080048b6f 0x172a14dc6210535)) (q (w 0x18042ec45b98c02 0x170630085fa8b77 0x16f229dc6010a75 0x16942bc45bd8c02) (w 0x14f62d2853c8af3 0x116222dc29308b5 0xa4c22e44598526 0x116e234845a88bb)))) (q (q (q (w 0x117222cc46908b1 0x11c4232445d88d2 0x169623b865c88cb 0x2302269c43d09a5) (w 0x10f44f245cb8052 0xe141c3862a8bb3 0x1776383825b054e 0x17ee1f083df0b79)) (q (w 0x1641a345ff878a 0x1b2c1af82f70c03 0x180e21b84390dfe 0x18161a683670f2d) (w 0xbfe27d82ff0979 0xffc35780af12d1 0x1c1420b843107fa 0x41414240af8dca))) (q (q (w 0x14841cd80af08a6 0xab415a8a210a4a 0xbfc27f845513e2 0x27a4448849506da) (w 0x21143d585310b62 0x180c4fd88bf0c0a 0xaa41a140af8e12 0x115417b89f10737)) (q (w 0xbfc05784ff0dfe 0x125442287ab13a6 0x1c244fd88bf0c0a 0x288429040af8c06) (w 0x1eac057850705ff 0x1c243878495108a 0x177412d8603031a 0x3b419d40af8e06))))) (q (q (q (q (w 0x216c41684030796 0x27a442289fb1122 0x11542f4870e8c07 0x26a44c682fb097a) (w 0xbec38085e3097a 0x63438380af0712 0x1774151825b06da 0x2bc0c685a2815f)) (q (w 0x6360588262815f 0x17764f4886b0a55 0x1be432486431325 0x1ec51080970a42) (w 0x263c21c880f0d96 0x141c24a84c90bba 0x141427e870f03de 0x1c1c153870908c2))) (q (q (w 0x17a6057870b0e06 0x12543e089eb1445 0xe14380898f0e1e 0x1c1c15387090bd2) (w 0xe1c21289c28bd3 0x17a638382a70bd2 0x169a310c2ef1375 0x18a4272462b8f82)) (q (w 0x162629d85888c7b 0x14fc2df82d113a1 0x138427181df03c2 0x188c31f85130a22) (w 0x1bf438287c10bba 0xd1a322c4950dca 0x1b2c1af805905f2 0x191421b84390dfe)))) (q (q (q (w 0x1c24381870f0992 0x17a418480af0e16 0x192e17e84108c8b 0xd7c302898d0c51) (w 0x77c0f0812a8c9b 0x288c28984e30bf6 0x1c143e085dd0c46 0x285a329c6e50dfa)) (q (w 0x2634329465d85ea 0x1254380864d0cba 0x198c38784c90712 0x17a415183090c8a) (w 0x1c2c38484610e0e 0x190c11945e9815e 0x19361d189a28c8b 0xe9627f83a50a09))) (q (q (w 0x1bfa333c0a901fd 0x18744fd480f8b2e 0x1c0a460c70b138e 0x263421b83851386) (w 0xe144c7496b8dfe 0xbbc46e4977870e 0x1094326870308aa 0x17724c9c4c9082e)) (q (w 0x268e22a84fd0a0e 0xbbc38584c91182 0x1bfc4c989c30e06 0x2bc3858707054e) (w 0x26e622a88c09353 0xbbc4dc82c30fbd 0x1c1c1c383850e06 0x2bc38585e90dfe))))))) (q (q (q (q (q (q (w 0x26a638382a71352 0x13924ddc4170a95 0x26fe1a683650f1a 0x3cc04780890a79) (w 0x274402c86ca93a3 0x194c01d849f0b7e 0x1c1417482ed068e 0x1c3c1c986e50dfa)) (q (w 0x188c4df87b90a8e 0x1f6c08284c90f82 0x114c4d188c105d2 0x1c043e08623137e) (w 0x1c2c26489bb0b2e 0x1b2c04788228fb7 0x127c17683c50792 0x149438182a900b2))) (q (q (w 0x216c2058343068e 0x1f0442282e90c7e 0x13f412c84551182 0x11341d587010d22) (w 0x26ec3ed83dd07d2 0x132438786e50e0a 0x147414247db8e16 0x26e417686530a56)) (q (w 0x1f0432785a70992 0x17aa176c1050e16 0x114c17687df0552 0x2114311885b137e) (w 0xe8438187010f82 0xdb41c383a3070a 0xa9c2f489a90fb6 0x1c2c264870f0e0e)))) (q (q (q (w 0x264c4b542ed815e 0x263a2f5c70b0dfe 0x194e1d484250b2e 0x165a3edc8a1131d) (w 0x17ac32987db07d2 0x17a405782ed12ee 0x1002176c707054e 0x1074058852f1076)) (q (w 0xcd415487de8bd7 0x1ee446085d308aa 0xaac47746538e0e 0x6c06b47db8566) (w 0x28c24b5c0bb01fe 0x22fc272497786da 0xaa422a87de9327 0x223c4638335095e))) (q (q (w 0xd9c3c684e50c46 0x16444a488f869a 0x231c22a84ae912b 0x14bc1b6864f0cc6) (w 0xa8c3838417138a 0x10742f789b49353 0xd5c48945ef8d5e 0x1a44338878d04b2)) (q (w 0xa1a489c1050242 0x196408f85b10f1a 0x17bc20e852f0d96 0x114c08289130d5e) (w 0x1c3c264888f1352 0xbb42f4870705de 0xa122f7c0af0e16 0x19642d8888f9442))))) (q (q (q (q (w 0x1abc20e852f1227 0x18ac14449a98e1e 0x1e344dfc259136b 0x1c3c4d481210d22) (w 0x13244dd8453020a 0xbb42f786ff06be 0x1e22f7c0af0e16 0x35c4d4c0db044e)) (q (w 0x271611488809377 0x14ba29ac5350a55 0xd0c15483c507ea 0x274617482ef0dfe) (w 0x198c3ef836d0ff5 0x27444e387fb88aa 0x1ee4491886b1406 0x1324383870113d2))) (q (q (w 0xbbc42186fe93a3 0xf343ef49d385d2 0x1c1c46084551346 0x1c2c4e9870b0992) (w 0x274e01b89ba9347 0x17a422689a313a1 0x17bc1ee82ed0546 0x14922f7c0af0e16)) (q (w 0x17824d1c2890f5a 0xdb428049d18a7a 0x27b609d848e93cb 0x1ef407749f18926) (w 0x281e0be883e93eb 0x194a2a5c4c90a95 0x7bc3ee465385de 0x18f6264863c8fbb)))) (q (q (q (w 0x1c2c1a683670f1a 0x14aa504c2ed015e 0x13940f081df130e 0x115415584af0656) (w 0xaa41a187df0dfe 0x1c1c205836d078a 0x1c3c37286fd0e0a 0x1fec46049878992)) (q (w 0x1c04383898705d2 0x188c4f4886b1246 0x1c2c3dc8a030f82 0xa8c2f4870113d6) (w 0x17bc38184270612 0x2bc504870f05da 0x1abc05f86ca8ff7 0x9641428115021e))) (q (q (w 0x187c2d886911183 0x198c1748455095e 0x1fec1c489490816 0x1c2c383870f0992) (w 0x1c0c21382a3015e 0x8f2057c2ed0bde 0xe7441f45ef82ca 0x1b2c1af88948ff7)) (q (w 0x263c21b84390dfe 0xe244c648958e06 0x109c18a835f0816 0x263417a8600930f) (w 0xbf42054a098f3a 0x2824511c389143b 0x2bc44a8427130e 0xce2057c5e905da)))))) (q (q (q (q (q (w 0x25a215ac03d056a 0x10dc1ff840106f6 0xdee154833485db 0x14b432a87ab05fd) (w 0x2bc3868509082e 0xffa17fc709092a 0x17941e345e99076 0xdd41f1808107fe)) (q (w 0xbfe17f870e8bcb 0x20ee20b86510a59 0x1c3444ac70f0a12 0x10dc4074987815e) (w 0x16ca407c703131e 0x203c4c34a09898e 0x10941d183a905fe 0xa1217fc707054e))) (q (q (w 0x17a429649878c56 0x1e9c32c45e98162 0x9c16383488f4f 0x63427783fe9457) (w 0x173c19a418d8a5a 0x157414445cf89c2 0xf8c12c8081078e 0x4743c686910d96)) (q (w 0x173a2aec1050242 0x131c26c81a3140a 0x118c24a82b10b66 0x17fa2e7c6ff0e12) (w 0x11643ef86070552 0x23dc50184f108aa 0x17fe23c89e90f72 0x1b2c34880ad0bc9)))) (q (q (q (w 0x193c51645e5823e 0x1c1c2e787c10bfe 0xdd425486fd0e0a 0x1c3c057870d0a12) (w 0x288414445cf869a 0x115426384bc8bff 0xff4278852905d2 0x16a441a88d310d6)) (q (w 0x4643484a058b4e 0xd9433885ff145b 0xd943c6862b08a6 0x1c3c17f84530b9e) (w 0x17fe3c685fe8b9f 0x1abc20e85e5140a 0x14242e781050aba 0x2bc386870f06ea))) (q (q (w 0x1074418852c8abb 0xdec1ea45cf8a12 0x14aa1bdc36d07ea 0x11542d985e5898e) (w 0xdec2964a0589e2 0x193c47b85d3140a 0x1bfc3e089e90f72 0xd34057870d0a12)) (q (w 0x173a1bdc2ff08a6 0x68c26c45cf822e 0x12f4519c4c51463 0x28843158282946b) (w 0x114c1bd83650f1a 0x1c3c2ae870105fe 0x1f042d3888e86f7 0x244c296455d820a))))) (q (q (q (q (w 0x223e0828509083a 0xdee387855d06f5 0x2bc38685090bb9 0xdec38584c90e1e) (w 0x244e0f787fc86f7 0x25ba51bc259136d 0x1be411f82430fbe 0x21415481ef08aa)) (q (w 0xf1427a84f100f6 0x18fc42f88d3078e 0x1c3c12c85090a46 0x1c041ba869107ba) (w 0x1c1c153837b07d2 0x25a21bdc0af0e1a 0x104251cc2b30556 0x23244e34a0b9416))) (q (q (w 0x232628484570f6a 0x28ee348862b1181 0x27ac51bca370d21 0x28f638780af0e1a) (w 0x1c0251fc3831385 0x1c1c1538a3f147a 0xdee1bd870305fe 0x115c1a383050e15)) (q (w 0x1e6445f85b5107a 0x164290863f0c8e 0xf541548a210a12 0x263c4078709092a) (w 0x10dc37f84390d96 0xac1a545b58e06 0x16407f810107a6 0x47444786ae901f)))) (q (q (q (w 0x1bfc36585b5101e 0x1c0c4c784370872 0x203e06480fe8b6b 0x11444ec483d80b2) (w 0x263441ec059107a 0x1c342da8a3f0f3a 0x263c450898c8b6b 0xdec2da83e90742)) (q (w 0xbfc38382a7015e 0x10742f442ff8e1e 0x16d603d810086f7 0x17a626784cd107d) (w 0x1382447c4650fbd 0xdd438049d98992 0xdb4174840a947b 0x28d61808a34947f))) (q (q (w 0x63620e80b10319 0xa24520c54509cd 0x20c641889969487 0xffa4cbca41050d) (w 0x17fa520c0ad083a 0xff22ffc121020a 0x5dc4454a4586da 0x29264358528948f)) (q (w 0xf52525c4c90a51 0x11542794a4d871e 0x294622f84bc949f 0x294e187830d0669) (w 0x30c52ac3070821 0x293e0f78a4e94af 0x1be252cc0270821 0x13d40f7822f047e))))))))) (q (q (q (q (q (q (q (q (w 0xdf252dc24500f6 0x297627984f100e2 0x30c2084a5f91a6 0xbce179833494c3) (w 0xf62531c3891385 0xc342574a658552 0x296c1e34a678626 0x185e29f861694b7)) (q (w 0x292a534c2bf07a9 0x30c4974a4b8a12 0x29b60668a5494d7 0x122a537c3071451) (w 0x182a538c49105b6 0x1462539c519044a 0x87410742298452 0x29d61398271041f))) (q (q (w 0xa2253bc0c104e1 0x296c3fb4a798b4e 0x211442d863313d6 0x1c0444a86fb06da) (w 0x1bee387870d0a12 0x27a4319886b1409 0x1c0c1ba8509108a 0x1c3437d870f0e02)) (q (w 0x216e264852a8df7 0x1c3c38688958a12 0x1bec38589e910d6 0x140405488588df7) (w 0x95c1414859881e 0x137429049eb83c2 0x29161748a44940b 0x28da52dc2b10789)))) (q (q (q (w 0x15c43574a3787ba 0x14ba53dc6910ae3 0x128428985110bd2 0x1a4412c85250fee) (w 0x1b9437e870507ba 0x21ac42287ab0e1e 0x29f605782c913d2 0x122253fc4c90e15)) (q (w 0xba438487b11372 0x23042928411092a 0xb64172869104b2 0x29fa460c0af07ba) (w 0x1e3438484e50f62 0xda417082d70f2e 0x4aa4dcc0af069a 0x144c2de828303be))) (q (q (w 0x1fdc20d84190942 0x1c0c12c8a7d0a4a 0x114c1ee88c10d22 0x1c3c37286fd0e0a) (w 0x21143d585310b62 0x17a2460c0af0592 0x14b4289851113d6 0x62c26c4a7d8a5e)) (q (w 0x1c1420b8a7c8317 0x16c438786e50dfa 0xb244f4886b0a62 0x2a0637d8a7f815e) (w 0x23042ffc5ff14f5 0x1c3c37d89b91502 0x27ec45f85310b62 0xb9417084528df7))))) (q (q (q (q (w 0x13140c584bc9183 0xd3c26684e08317 0xbec51d84109503 0x122422a84f09477) (w 0x1e5c1ea870906da 0x114c1a6836905ae 0x28ec17f894d1182 0x16c431988bf0bfe)) (q (w 0x1c1c298884513f6 0x1c3c38685090df6 0x27a4435885a9477 0x1c342848a3b0e16) (w 0x16c453d485b8e1e 0x105c214852d0cb2 0x1c3c386850910b6 0xfec1fa82ec90b7))) (q (q (w 0x127c278803d06e6 0x139c22a8339066a 0x19c43c684bd0552 0xd9c18e8315149a) (w 0x1c3437287050546 0x293201ec34d0e06 0x1c2a176c29f05ae 0x181401e87090ca6)) (q (w 0x114c1a682ed05fe 0x22442e988bf0bfe 0x27ec51b85b10c66 0x14c442289e90f72) (w 0x1c3c38685090df6 0x293201ec85b0e06 0xf21fdc29f057e 0x1c3c38685091076)))) (q (q (q (w 0x16c45168288807b 0x18b4338878d1442 0x17fe05789b906d2 0x1c3c2ff855d08a5) (w 0x1bec01e80af07d6 0x16c44358a7c8abb 0x1c142ffc53113d2 0x1572302c6e50dfa)) (q (w 0x8f201ec03d14fe 0x5dc130455d8416 0x10b421582a68ca7 0x13141908a30885b) (w 0x15dc0c146e5897a 0x32452a46fb8ac6 0x20ee05f8a0a8e0b 0x84242dc1570915))) (q (q (w 0x26e612182410436 0x40c1ec803b0c21 0x28861c6840a8c23 0x60629c85750301) (w 0x15d6422863309e1 0xbfa516c18304c9 0x296a518c29f0546 0x8fa332c66506ea)) (q (w 0x275422d4a37879e 0x293618d82a69477 0x9ba52ac07901b9 0x1f3c23d426f8416) (w 0x27564ea845c94b7 0x14e253dc1a700c9 0xe6a53fc45d0ace 0xf141fe839b85d2)))))) (q (q (q (q (q (w 0x2882541c85f106a 0x288651a86e50546 0x285a542c2c10911 0x210a543c34305b2) (w 0x3fa544c2c10fd2 0xc045104a8b8176 0x2a3621684109443 0x1e9618287a50989)) (q (w 0x210a547c93b0821 0x14242964a918606 0x15962b285c29527 0x170e0ef81e10a7d) (w 0x127624e814108f9 0x2a0a54ac09101e5 0x8541004a8386ea 0x16f431c8514952f))) (q (q (w 0x2a6618b89428c73 0xd1a54dc2f1138d 0xf341a14a9d860a 0x2a8617b8342953f) (w 0x1c1c153838504b5 0x2a8e3f5834a84b7 0x1402552c2bb1135 0xc5c4a84aa78a0e)) (q (w 0x7fe2c381fe92a3 0x24622c3c1ef09fd 0xb943ef4aa983f6 0xc741534aab8912) (w 0x2abe1c388a0955b 0xf1a558c3030f29 0x28f42014ab386ea 0xd1c1a482e90582)))) (q (q (q (w 0xfdc1e28700947b 0xd2451e82a90582 0xf121fbc5f51406 0x292c3854a3d86ea) (w 0xbfc54182f70c9e 0xd1c16082d90e02 0x1c1c518884f1012 0x27f4027870f07ba)) (q (w 0x114c1ee870f0a12 0x4843838a31109e 0x2022541c03d0dfe 0x2bc16c8ab5809e) (w 0x213c2298a830e1a 0x1bfc09087071462 0x1ee2541c703007a 0x1c3428489fd07ee))) (q (q (w 0x213c40482d9015e 0x1c1c01e86ff1462 0x214a1fbc3dd0e1e 0x13c1fb49fd8a12) (w 0x213c22987031506 0x1bfc09087071462 0xb6417f43f7807a 0xfdc027880906c2)) (q (w 0x1c1c518884f08a6 0xf601e86ff0242 0x1c3a1b0c64f14f9 0x10c417f82c90c0a) (w 0x26fa01ec03d082e 0x1e3438786910232 0x15c201ec03d0ce2 0x1c3c01e86910c56))))) (q (q (q (q (w 0xbfe15d878a807b 0x270a1fbc1ef0479 0x14442f445718742 0x2c41ff46058a26) (w 0x26fe22f87de8ce3 0x2a0e28c813309b1 0x76437c8829038d 0x64c26046f9839a)) (q (w 0x2ae60c78270956f 0x131c26484c10e41 0x2af62d882869577 0x1c8a55fc1190d25) (w 0xd5c2724ac184b2 0x16401387151576 0x18b455f8abc9587 0x266c33980251586))) (q (q (w 0x9ca55fc1d90046 0x2afc4144ac38322 0x2afe22f84c49053 0x16c414381150d25) (w 0x107455d852f0cb2 0xac06486b10e32 0x1be255dc0bb0052 0x17a237ccabb0052)) (q (w 0x139255dc49f0942 0x6541394ac5899a 0x14f40fa8711158f 0x28c10c801303de) (w 0x139c28d8abb00ea 0xf9c1f285bf09ca 0x24c43908ac5002e 0x1ec38d86e70e26)))) (q (q (q (w 0x22fc2d5854f0b52 0x1c8c12c828b0b5a 0x47c33981e30d26 0x3fc08e86b1020a) (w 0x28e41486f90206 0xc0c39088310e31 0xd5c38a8347153a 0x19cc35881e30146)) (q (w 0x41408f8451023a 0x28e41486f901fe 0xa1c0fac5451261 0x151602d83468517) (w 0x1be613b82750271 0xa12414c0b30a79 0x74c29c4ac584a6 0x2d429d41cf839e))) (q (q (w 0x10c421782a69593 0x9c410e82729597 0x2b3e38e8138959b 0x2b461d583a109f9) (w 0x2b42569c0810d25 0x16c1a54ad188be 0x2b5e1d0838a95ab 0x2b6648f815b0395)) (q (w 0x28c3664adb8326 0xea61d4893c95bb 0xd2249ec11d01fd 0x5bc4e44adf80ba) (w 0x7224e4c06300ce 0x12544d14ae180aa 0x14943e5847e9347 0x294422f8a328f97))))))) (q (q (q (q (q (q (w 0x25de4bb89c69467 0x249a571c1510385 0x6f2465c8cb1216 0x7ec279490b8276) (w 0x237e46f84e095cb 0x1e922a0c54109e1 0x131c2724ae7863a 0x2bae20b852c95d3)) (q (w 0x138c23e81b10961 0x2bb645f87cf0c3a 0x1fce498817f0fe5 0x2462410c821050d) (w 0x87413f49198496 0x2152578c1a515df 0x215c14448558496 0x10441d18a4c95e7))) (q (q (w 0x832526c2d7082a 0x2bd628284fd043e 0x72a57bc02915b1 0x1e4c1a44af98052) (w 0x215e42b82848f27 0x141257dc3890a09 0x87e1c484fd043e 0xe2410f820d0a09)) (q (w 0x2bf60c78a74843f 0x161257fc1e30515 0x5541204b0180ae 0x215e48088569607) (w 0x2b62582c3d30829 0xd241a382c1005a 0x2c261258af2960f 0x55a551c0591545)))) (q (q (q (w 0x2c2e244849102d6 0x1eba586c117050d 0xc8426c4b0f8232 0x6ec47e82609623) (w 0x2c56172848e9627 0xd1a58bc2c10921 0x2702526c34b149a 0x84411f4b198276)) (q (w 0x26e40ac812f02ce 0x2c760ec81b89637 0x23b60f7824511d9 0x130258fc45709e1) (w 0x159415b4b21898e 0x23dc27a4565851a 0x22c60ed88b09647 0x8c2592c5830371))) (q (q (w 0x2a143b84b2783f6 0x273a594c47108e6 0x1e4e16089370f26 0x273e1d083cd0fc5) (w 0x23c22bdc57b0371 0x123a595c29308d2 0xafc5854b2d8582 0x68c0d5802e965f)) (q (w 0x2cce0d484d89663 0x1482532c3dd14c9 0x124c2714b358a12 0x2ce615f83d8966f) (w 0x2cee13981770c5d 0x2cf61c683a30821 0xf8c3e34b3f8f92 0x98409d83f68f8f))))) (q (q (q (q (w 0x2d062c185490372 0x2372472c8e50a55 0x7c41304b438992 0x2d1e284876a968b) (w 0x14e25a4c1fb1231 0x1cc272853309a2 0x2941ac801300ea 0x4e2009c017014e)) (q (w 0x26f40094017835a 0x1bc43b1893b120e 0xf8c02c84350e76 0x153c08e86bb1306) (w 0xa242d585ad117e 0x47c33e81d7020a 0x264421a876d04b2 0x1db2039c4511066))) (q (q (w 0x6b621a80a587c6 0x4c2a885af0f5d 0x1cec3788763035a 0x260c02c80730b6a) (w 0x76c0898833086a 0x18b42d887ae8027 0x1db2009c1130026 0x10d400984d184b2)) (q (w 0x153c0d680a68027 0x16d458682550b56 0x4c00a81db0226 0x260c419805900e6) (w 0xd944e483448027 0xac00e80130cfa 0x20cc02c843501fe 0xb1a009c0731306)))) (q (q (q (w 0x4c34e40a785b2 0x2a2c35d4013886a 0x20cc02c80730026 0xb1a009c4351306) (w 0x2a8c014809d114a 0x211c4c780ff0202 0xd8c42488330026 0x3fc49d8983086a)) (q (w 0x20cc4248435108e 0x1daa039c9830026 0xf8c4fe8853154e 0x10d426884350eda) (w 0x8ec453829f0716 0xb408181cb013a 0x212442383470056 0x4144c18013131e))) (q (q (w 0x20cc0398991086a 0x9641f189a28027 0x1cc2288012835b 0x12fc18c84c48027) (w 0xc660ec891680e7 0xd1602180490cd9 0xd14369803f0cf1 0x134644f803c868b)) (q (w 0x139a2a7c2b10671 0x1243df455186ae 0x211e04883c68b6b 0x1ada424c2fb1271) (w 0x241e39386d30156 0x1cc25f8b3304e1 0x24964928530922f 0x71a49cc7790271)))))) (q (q (q (q (q (w 0x2646138898f8046 0x268e36d8139030a 0xe3a43bc1a510ed 0x1b6c09c49bd8746) (w 0x10743d38926954f 0x239429047a7822e 0x13fc1d2822491cb 0x2cce53882c2844b)) (q (w 0x122a5a5c45f0921 0x8841364b4d88be 0x5b40b381c2969f 0x2d4e1d1838a96a3) (w 0x6160c2891d04e1 0x116a48ec21b169d 0x2d5629f8b4f8c12 0x16125abc2ef0669))) (q (q (w 0x32c1384b59818e 0x13d646984f496b7 0x2d7604b80250205 0x1e125afc5090ea1) (w 0x14243434b618a12 0x3fc012827096c7 0x115c38f4b65818e 0x2da6013892e96cf)) (q (w 0x1312175c2eb1045 0x141c4f24b6b8322 0xa7414f843293cb 0x2dbe26486de96db) (w 0x71a5b8c09907ad 0xa9a5b9c18f009a 0x268a5bac36706d2 0x6a40d3812d0266)))) (q (q (q (w 0x9cc0d2898e9347 0x12542714b7784da 0xcda5bdc1d916f3 0x10dc17787b90ba6) (w 0x27a449184b096fb 0x2e0617786d696ff 0x103a5c1c2ef0801 0x150423d4b85818a)) (q (w 0x27ce26489f28a83 0x1ec25c3c17f0961 0x8325c4c2e505b2 0x117c5734b8b82a6) (w 0x1aaa5c6c30514a2 0x17ac0d581a901ba 0x216a06ec4c709b2 0xc1451945eb894e))) (q (q (w 0x5d41204b8d971a 0x198c183838a971f 0x117c36d829f057e 0x268c105885a9723) (w 0x2a9c25380dd0d9e 0xa9c1d2864d097e 0x37622f86db00e6 0xebc06e812d09b1)) (q (w 0xb0c1c284fd0a2e 0xc1c36b84370056 0x12fc0398b91054e 0x117c36d82e9005a) (w 0x28ca06ecb8d0da6 0x89411f43af8546 0x129c42d82070a2f 0x2e3c2454b91825e))))) (q (q (q (q (w 0x2a9c27f820d02a6 0x198c1e98b910a32 0x64c0ca82c3075e 0x29440d18b8d0db6) (w 0xebe22f80dd098a 0x6e41a281cd00c9 0x7c3658581037e 0x13140bb890f0326)) (q (w 0x214416e82d701ba 0x29c409d82bf171a 0x83200fc45f075e 0xa7451940dd8482) (w 0x12440b5802d094e 0xb7600f87b108be 0x4cc0aa89a30419 0xd140ed88ce875f))) (q (q (w 0x243c18280650cda 0x124409d87b10926 0x12fc26384c5003e 0xebc365845f05ba) (w 0xb84173851909fe 0x12440b584a7053e 0x69c099801f0f62 0x12fc03984d90356)) (q (w 0xd1a00fc45f05ba 0x1541a340658602 0x4cc13e42dd86ca 0x1f444fd427b84f6) (w 0xf8c34a427d88ae 0xb8425342e78e6a 0xa7c151836a875f 0x20ae415852a8fa3)))) (q (q (q (w 0xb6c50748cf89e2 0x940e149a387aa 0x846108823c971b 0x207a583c05b160d) (w 0x2e340e4481f8326 0x2e3e00f86e0971b 0x22e25c8c0850d19 0x2b4c38b48b980ae)) (q (w 0xea61f583a895a7 0x2b5a009c3b10025 0x11cc2524ad7879e 0x258e2238962894b) (w 0x2aca423c43d108d 0x11c42e54ab3886a 0x290621c8a408b97 0xbb2307c43f0c1d))) (q (q (w 0x10e43ff42ed85be 0x2a5621e8a948fff 0x198a595c1291655 0x11bc31c4663916e) (w 0x199621b86648c73 0x24625a4c1151691 0xa7432e4b93822a 0x17a623685e88cbb)) (q (w 0x181255dc46b1575 0x10fc301460588da 0x28f621a8a3c8c07 0x1e9a310c4370c41) (w 0x146427f47a783c6 0x1fc34a4b95874a 0xb0c3d84b978e22 0x2e6e22b847c9733)))))))) (q (q (q (q (q (q (q (w 0x5225cec4cb107d 0x182422e4b9f8022 0x2e8e23a85b29743 0x129a5d2c029131d) (w 0x2a2a5d3c48b14e2 0x15c4a04ba980ae 0x5262b681489283 0x123a251c6170945)) (q (w 0x56412046178552 0x2eb6028880a9757 0x2ebe25f807309b1 0x2ec63c084950f11) (w 0x2ece3bf84950f0d 0x12425dac77d0271 0xc143f64b339666 0x2ba645f8ae8976f))) (q (q (w 0x12d25dcc5090ebd 0x141c2814bbb85de 0x2efe1058224977b 0x1a325e0c37509e1) (w 0x10c44a64bc387c6 0x2f1e1f28564978b 0x2f263be85090ef1 0x11c409c4bcb8272)) (q (w 0x2f3e1028138979b 0x2f4634383570ea1 0x2f4e363841d0ed9 0x13f25eac4950a41) (w 0x3142084bd78712 0x2f6e18387c897b3 0xf5c1ed82d91285 0x2f7647b84f29287)))) (q (q (q (w 0x2f7e5d781a7097d 0x2e9a5f0c1db0cd9 0x55411e4be382e2 0x94016834697cb) (w 0x2fa63288a9297cf 0xffe1ff89e50a59 0x1ee43e085f50c9e 0x2fae15886d293cb)) (q (w 0x7e370801f0dbd 0x22fc309832f09c1 0x14ac32786570f32 0x2c0a5f6c509092a) (w 0x7ec1194bef812e 0x20ae41584f297e3 0x247648e8b511799 0x275a415c1fb1055))) (q (q (w 0xb44974a2f945e 0x10142cb4b518052 0x109c4208343129a 0x10e434d869d0582) (w 0x1a325f9c6a1087a 0x2fce5f98bf592c6 0x138a5fbc86b0a5d 0x125426481db0c62)) (q (w 0x14c34886690d52 0x10f434686a300ba 0xc044ae86a50d36 0x1a345f984170812) (w 0x1a34300869b087a 0xd0a318c69b087a 0x25345f9c3d5080a 0x109c21282a70576))))) (q (q (q (q (w 0x2fd2318c6a10c62 0x18c6318869d0872 0x265e08b81e3132d 0x2362318c4470c61) (w 0xf4c4ab4bf59202 0x25fc203843f0d1a 0x18c434c843b0d36 0x142408b8bf492af)) (q (w 0x1a4c4cd86690d52 0x1a9c4ab83d9012e 0x10a434584070712 0x1a844bf8427129a) (w 0x10ec21f868d0d36 0x257c20b86310d32 0x1a644bf843f0d1a 0x1dd409c46318c62))) (q (q (w 0x257e3a5813892af 0x2fd605b80ab0d75 0x1d425fcc1770385 0x1fc34d4bfb8086) (w 0x5142c94bfd8122 0x1c440bf87208b27 0x2c405b86aa97ff 0x10dc21c86d29803)) (q (w 0x2b4e5fe8ad29807 0x12ca602c7710271 0x2c942984c0785d2 0x1c8c0a28782964b) (w 0xb6c172878a9813 0xb5c16f878a85cb 0x120c18189a285bf 0xa9c54c864d0f16)))) (q (q (q (w 0x103c4a4892f05ca 0x24411a42e58712 0x7643f28b7a8907 0x25260ec82868fcb) (w 0x9820fcc1f9046d 0xc9426c41838306 0x268e10b812a864b 0x5e012801b002d)) (q (w 0xcdc15882ef0efd 0x5143bf4a998672 0x302e0de88070e42 0x2e1a4fcc9f90505) (w 0x43c36e4c0d8992 0x9344da4c0f8d46 0x30461058500936b 0x18f24a7c133129d))) (q (q (w 0x1fb43a24c1386ae 0xc6401d87c10666 0xc6623c82e9092a 0xcce112860b1729) (w 0x12b418c862316f5 0x182e321880c8633 0xcce394820b0665 0x29fe284851314fd)) (q (w 0x144416884cd13a9 0x148427384e30a12 0x16ac2d687ab117e 0xb442f449d58506) (w 0x19ec1b3865c982b 0x20cc4288111146a 0x23fc4ea465d8daa 0x27563b087570e72)))))) (q (q (q (q (q (w 0x23fc29287ad0505 0x1eb63b0849513aa 0x25024eac8ff0505 0x1f04142865d020a) (w 0x1484324863f0b62 0x1154377875714fe 0x1c0447f875d0ec2 0x7340ef81e103b2)) (q (w 0x1eb43b08479092a 0x2f7c0d489908cbb 0x1eb60c884bf175e 0x264628389d71771) (w 0x305e31685b113a9 0x114a60cc76109c6 0x41460dc41707ba 0x1eac142852f0a4a))) (q (q (w 0x27a442285b110d6 0x15243294c1d8a62 0x249c0278659038e 0x194e1a7830f0e8a) (w 0xd4c3a28a2b05b9 0x7bc32985bd0592 0x144c28884ff0256 0x1ce439488e50a0e)) (q (w 0x125423c86ef0eae 0x23a2329c34d0992 0x21444c1811f00a2 0x194c60e88bb9176) (w 0x194e2648495069a 0x39c0e380510da9 0xa14130826302ee 0x28ae09d8b8c91d3)))) (q (q (q (w 0x1ca44c88717101a 0x141c27f81ef11d2 0x190c2a487ab0a42 0x138431686270b62) (w 0x132424a865313e6 0x71c0bb84b28ca7 0xb7402a88c705d2 0x13844288623183b)) (q (w 0x194a60fc4c913e6 0x77c0f0867b11fe 0x125460c81cd03c6 0xcca329c4c90ec2) (w 0xa0c259886702fe 0x18b431185b1118e 0x1c040ec8b7b0632 0x1d7c23c84550ca6))) (q (q (w 0x1974264876108ae 0xd1c0bb8c068633 0x18ea199c055038e 0xa44e5465d8b86) (w 0x85c32e8514980f 0x65c0bb8bae8cbb 0x1d82610c18304c2 0xc3c2de4c2393aa)) (q (w 0x138c2728511093e 0x16cc263852b0a5e 0x16a42d6886b117e 0x1d5c39c89d5184b) (w 0x1164303875d08aa 0x1312613c7610632 0x6544e54c29860e 0x272e4eb820b172a))))) (q (q (q (q (w 0x8340bb8133175d 0x30ae27f81ef04c2 0x29fc1298a051021 0x1d840ef81e10b86) (w 0x116430486ef0eae 0x16a44358c270632 0x1c02616c5ab0f56 0x1c5a617c7ad03b2)) (q (w 0x2d1424581ef1006 0x21cc2a481511842 0x14840bb81870c92 0x115426384dd097e) (w 0x18242bc875d0eb6 0x84c380831908b2 0x30840f887168427 0x19642498549104a))) (q (q (w 0x94c109881111ca 0x27ac0ef85c314fe 0x1d6c22a86ef0eae 0x30b43b085790eba) (w 0xc6422c8609184e 0x84e61381d90e02 0x11541098c2f0e51 0x28ea109cc270eba)) (q (w 0xb4c187839d0a12 0x24c4493852b09c6 0x14245a745798992 0x200e408852b0b86) (w 0x1d5c39c84c90af2 0x16a443583190dde 0x84c3b085ad117e 0x14242898b548af3)))) (q (q (q (w 0x200e264880290e7 0x2e3251dc5791845 0x2eb436a4a7f82aa 0x4ec11a807b01d6) (w 0xa1447284930916 0x1f0453f871710ce 0x21cc32c864f0c86 0x77c40187010cf6)) (q (w 0x7340ec81e303c2 0x1bbc3ab84c91476 0x1d8418c875b08aa 0x2f8a109c2130af2) (w 0xc6653f882502aa 0x52a2bcc34d1835 0x2034119856b001a 0x200e56986d4801b))) (q (q (w 0x122c2498a0909c5 0x2d3e0c78b769477 0x30625aac5a713a9 0x1d6c24a85b3098e) (w 0x1d525bbc7610632 0xfe417484170816 0x2c7c4e38a4b06da 0x177446388d310d6)) (q (w 0x1d7c5dc86230c4a 0x1d74264865309c6 0x1d6c24a821316ee 0x2ee21fcc7610632) (w 0x189639485071856 0x17a425f81771689 0x127c25084c70732 0x1484295852d0a46))))))) (q (q (q (q (q (q (w 0x166443587ab0c4a 0xa0c2d385a90b56 0x1bbc39c87ad0e52 0x171a5bbc7610e2e) (w 0xc34288832d093e 0x14ac49884e307e6 0x21ac45f89c7124e 0x16a42d688c70f82)) (q (w 0x171e26482830b4e 0x2f8e26481810961 0x1ce45bb85c70eb9 0x219c3b082130eae) (w 0xb3430243f987f2 0x184c09f85210a4a 0x22fc51d875b092a 0xa0c2d585ad0f56))) (q (q (w 0x1d8410986ef0e72 0x5dc0dc88ff0276 0x1ecc3b084c7097e 0x30940954b778f32) (w 0x204c2d4886b1022 0x2ebc0cb85ad117e 0x28ec09d81b902ee 0x16b445f8b7b0eb6)) (q (w 0x1c0437787570e72 0x1ecc5bb89d50ec2 0x14aa409c7610e02 0x2dde2718a3b8a3a) (w 0x204e3b0881316a9 0x204a5aac11d16c9 0x242a409c75d07f2 0x1d6c1ae848b00be)))) (q (q (q (w 0xc2c1968493093e 0xa1c49884e316f6 0x4ac2d888bf0b76 0x94c12b86590cae) (w 0x1d5c39c85c70a56 0x264426482130dde 0x3034258872902f6 0x1ecc46387c1138e)) (q (w 0x17e26487610426 0x138c2648a3b0b8d 0x1d8402f86230c9e 0x1c0410987570e72) (w 0x17e40984c907f2 0x1ce43b088670b8d 0x17c40982130eae 0x12540a2847c80bf))) (q (q (w 0x16c3f7417b8eb6 0xd760c98568865b 0x14ac29083971575 0x21ac3d58a9307f3) (w 0x91414185a90b56 0x13cc0f781f7047a 0x5543af8bb909e2 0x84c377873908be)) (q (w 0x2b7c4d388328b77 0xaa41a6832f0e8a 0x204c60b84e69027 0x16ec3ad84950c26) (w 0x234c3cc82130f82 0x7bc25d45bb8ec2 0x13cc428898306da 0x1d7c5dc832d09e2))))) (q (q (q (q (w 0x12ee109845f02aa 0xcb43f780fb10a1 0x11f4561813b1302 0x1d6c23184950416) (w 0x1e6410987c10976 0x16ec394876111a6 0x2b9207dc7010eba 0x14b2196c75f1772)) (q (w 0x16ac43587ab07f2 0x13cc0f982830b52 0x1ce43af8bb909e2 0xa0a1fcc2130dde) (w 0x16ee31684bb8b62 0x1254309881309ce 0x1f041fc845f0eb6 0x1d8446987990426))) (q (q (w 0x3ec38b805f10ce 0x3ee3ae805f0e02 0x139c3a283530535 0xdf455d87d90bbe) (w 0x105c1f883970eaa 0x22fc295852d099a 0x1ce42d485ad10d6 0xa6e1b686ef0eae)) (q (w 0x13cc03881f713aa 0x84c3af8bb909e2 0xfe63e0876111a6 0x159428f83990a59) (w 0x1334165832f0c0a 0x1eac45f8b7b09ce 0x16a42d585ad10d6 0x125437787570e72)))) (q (q (q (w 0x4fc4ea832f8ec2 0x1254309847d0022 0x84c1fc845f0eb6 0xfe63e087610f32) (w 0x177e1f883970c35 0x139424f84cd1526 0x16a4435807109ce 0x17a230dc5ad117e)) (q (w 0xe54168825304ae 0xb4628f852109c6 0x136c294830f0bbd 0x22fc30d82d1093e) (w 0x16ac2d6886b0f56 0x13cc61180710b52 0x1ce43af8bb909e2 0x1d8410986ef0eae))) (q (q (w 0xcbc122828285a3 0x4409d813f0aba 0x1d6c24a861308fa 0xfe439482d108be) (w 0x1e6410987c10ec2 0xa6c14142d191a6 0x13c4279807103e6 0x1d84109875f1772)) (q (w 0x1c422f817a80e3 0x84c3e0876110ce 0xb4438b88d30f32 0x17e3ae80fb00be) (w 0x84c3ab87390b8d 0x17c3b088ff0ec2 0x17c2d38c2280bf 0x1c6431847c80bf)))))) (q (q (q (q (q (w 0x1f5a07dc20b1101 0xcb441588d309ba 0x1d7c109871710ce 0x23920bdc7611772) (w 0xa6e47f87611412 0x5ec18c875b092a 0x17c0ec87011772 0x189429042d18ec2)) (q (w 0x14c442285490f56 0xcbe02880fe865b 0x41405480e70daa 0x14e40f7800c81cf) (w 0x1484283851309fe 0x291a006c7ab0a86 0x39c2958265098e 0x167432a82850c4a))) (q (q (w 0x1d5c196800d0b56 0x11e439487010dde 0x189429543f98e2e 0x14c44f4854910d6) (w 0x7bc2a1880c89b7 0x141c31284ff0b3a 0x3ac142459d8e2e 0x8d403d8bad0daa)) (q (w 0x14ac32c85b10c86 0x122c09d84db0b3a 0x219c1fc849309ba 0x7840ef83190e2e) (w 0x78c33d81d90e02 0x1ca4168876100be 0x184c5cf847c81d7 0x60c2cf87cf07f3)))) (q (q (q (w 0x14e40f785770ad6 0x141c28984ff0ac6 0x12541fc4183892a 0x8ac0c1829a87f3) (w 0x77c10986ef0eae 0xb4402f81d903c2 0x60e3b084950eba 0x99214dca2b0b39)) (q (w 0x15240bb828501ce 0x131c32484bf0b62 0xcb414d88e50a42 0x1d6c24a818310ce) (w 0x1c040e682d101d6 0x17c0f1867b03b2 0x3ae39487610eba 0x14842b685130ac1))) (q (q (w 0x21143e787ab07f2 0x28b20c1c49513f6 0x1524474820100da 0x15ac1fc86150b62) (w 0x7342b185390aee 0x60c0f1867b0e02 0x77c0ec81e10ec2 0x1d5c377821300be)) (q (w 0x4ec5fc82648537 0x1e64142847d01ce 0x192431f85b10a92 0x60c14d85130a42) (w 0x73410986ef0eae 0x76438081e103be 0x125402f81e30cf6 0x118c27488ff0ec2))))) (q (q (w 0x7341158a7f0eb6 0x1d8402f81d90e02 0x13820c1c0eb0e52 0x29f42df829b861e) (w 0x144416685c30c0a 0x184c29085250a26 0x1f3c2d8886b0f56 0x14c44f48845117e)) (w 0xb4624a81e113f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(6,38458471680446370885533940347085354022574523482146),(9,14630510679),(11,71335035919336430667890831),(15,1040418382992457758),(30,11677712430),(47,14362001456),(50,1058466322915647630),(56,468430992672800806),(57,129207784546474),(59,2028404386284037923462673126932486),(81,12215115830),(82,981834202763419673),(83,126458401571015),(87,133604085973038),(110,6863017556719449718934),(115,64683988362882637732519963),(117,1017931176013021270),(125,133603280773303),(132,702640708921843736),(149,14905419600110310195234),(164,14462490573459618586630),(165,10847144907794660253702),(166,10847144912192706764806),(177,127243279689435022388150280),(189,8929188002057010241585),(192,247605539200129040543652315170),(193,963872587120459862),(194,842269349196808334),(197,1058470170937868475),(198,940939013525358918276846411805),(214,4464575984431307948057),(231,14315123789751940145186),(244,11879694480),(245,102815746965555),(250,176478797561904),(252,11437247068317056942099),(255,14757656497436332810258),(256,282280554095039643588122443794),(257,11289920815357093109778),(263,133053592027315),(264,8929061902373466046630),(265,14362107990),(268,15385107005820423782420),(271,8966135553749580988598),(274,133605830893746),(276,16443408573),(301,73450914479689449346547758),(307,423370803921633306),(311,1094478076094898330),(317,12685099164),(318,4243233078744483151910),(325,58829241188384),(333,1657384043480326221),(346,100949106390483070995275783),(347,12027664488512367419398),(348,12027736546106405347334),(360,2454426607916706385213075680010274),(366,113813010899089),(367,1094495120404390089),(370,8966167083895043580058),(371,102260554784826),(373,2028466291749516073564784185065478),(374,1089990971021205705),(376,1486237360290627659),(377,6775141880085588885621298107613254),(383,8966104026902922125513),(396,127008761110703),(402,15906209933),(407,788217906391629969),(409,896331460222980056011221336171),(418,927828394320977935),(430,129206509232294),(432,1020159310901284993233670651938),(445,4280068013498871275549),(446,12470404365078758055954),(447,12470512451469814947858),(448,12470512453668838203410),(461,114363101438023),(466,133605831123122),(468,1026942225773961431),(471,15638077608),(478,423388948615282714),(480,36574249222369283047620663),(507,101167352037427),(509,8929264583050610270409),(511,940939010906204986586681794586),(534,1026942225773822109),(544,14462675245236683915294),(556,194620672491619),(557,194621209362531),(558,194621209395299),(560,15705358563),(561,16242229475),(562,16242262243),(577,11437373169657520111647),(589,36574286174413574424428624),(590,13208413748962376736809),(593,2434149150677748454006948261855266),(594,128108541313191),(595,15638003880),(603,29058596896),(605,29058596912),(616,113261375897646),(617,10551929453568162258970),(618,15906717900),(619,15906717868),(620,15906472108),(634,1860050425496617010),(636,1058466323251216591),(650,13724918087124272185396),(651,1094498966547349654),(652,16443408564),(664,3539038),(665,1751936541212688390),(666,24764121196),(667,1769950939722170374),(668,14315123789751604543522),(669,1823994135250616326),(670,1842008533760098310),(671,15089887040847405711394),(672,35063091988392191936053318),(673,3449143),(674,114363102478511),(675,3514655),(676,3547451),(677,7181418588),(679,100949106390486919353589774),(680,1657381842778980369),(682,3383583),(684,2547999),(686,1094477526137757862),(687,3547423),(688,14499591230488700059682),(689,14647165183078376472610),(690,247614002861602096447494873094),(691,3187043),(692,113811198918822),(693,3186983),(696,120960977674453),(697,3187015),(698,522480785271013458),(700,87967172075601),(701,1445681871819456550),(702,2973999),(704,2482270),(705,3547439),(706,968374535870169230),(707,134156727894067),(708,1382641371768307718),(709,3219795),(710,3383607),(711,128649974456375),(712,1400645325454360590),(713,31435871654542306642878486),(714,2810167),(715,1040450275608510671),(716,3383611),(717,51681006338074),(721,133606502392039),(722,16443482301),(728,3547457),(729,15839617250),(730,3468343696068628963350),(731,14647165200672710262850),(732,3318091),(733,24763629616),(734,14942313105852063088706),(735,15052993570294320398402),(736,3318109),(737,1842027226665984034),(741,133056746512539),(743,4464630029825859624977),(744,87971601801366),(745,3514703),(747,247613398288011824690650169360),(748,396364600662482975),(749,3187027),(750,7785513054),(751,2028476197083329784508317662986258),(753,71032878431571747421151432),(754,25503309940),(755,87421510336545),(756,32946327961798488759795746),(757,8523413685532976595112),(759,828762948696940713),(760,2842911),(762,3514715),(764,247616118703174372530829410332),(765,122408203798455938494070850),(767,36573695815546221785268258),(768,114363102478495),(769,27506272499040244306853919),(770,36574323072387726801436706),(773,1950125162796302374),(775,10551893412126692425745),(776,6774859662702258768415708425093199),(777,1612355193965133894),(779,127558852329543),(780,3023211),(782,3481963),(784,481935743771099215),(788,3022942),(789,2629726),(791,216198623455870990),(792,14831837208),(793,3449203),(796,297140974714950986839901093940),(798,58830180974640),(801,3547447),(802,1950089428668399638),(805,120960977576090),(806,133605831188693),(808,3121246),(809,73450582433776573786939478),(813,13423141001),(814,297140974715023048830978760738),(815,63778922938460),(816,544999332492083225),(817,133605831114962),(818,4243215057748501389391),(819,87971601694747),(824,104575551798932480008347677),(882,129207784677578),(892,1026924631440031901),(893,262473513392659557448776220706),(898,129207382007967),(940,125908444364895),(965,1094495120471548102),(966,11678122033),(967,196819561537603),(968,196819561537571),(969,8523422700980246069390),(970,113813011112078),(971,13577587343758350671952),(972,3383655),(973,2629919),(974,963865988372881454),(975,6308626464),(976,19260637216),(977,10551947470165694996502),(978,129207784571087),(979,481935191666040849),(980,28411823012470417455759374),(981,3449209),(982,129207784399023),(983,175925618802705),(984,1094503917638443206),(985,3383599),(986,1693419988130259032),(987,8486484160886587252763),(988,3506270),(989,2842718),(990,2351198),(991,423355959239426062),(992,3383390),(993,544992735825428536),(994,3088695),(995,1693419988130127897),(996,120410617757883),(997,36573843430029008950460454),(998,4464634540025912688710),(999,3481959),(1000,117112015798416),(1001,8486326530506415726742),(1002,544999333499224152),(1004,1058466873409683663),(1005,2028456387322359838346025126608914),(1006,100615380738099),(1007,1040456873416392902),(1008,1094495670428688586),(1009,8412692695292820635790),(1010,4464598511226074816544),(1011,544992186069549104),(1012,114363102486726),(1013,111611168940174),(1014,1035945575932575886),(1015,1058448728514674830),(1016,1094477526137757846),(1017,3947963552182848315406),(1018,175925618925600),(1019,544999332895195192),(1020,232747236229651964539936358414),(1021,19441987909594579362542394847122489378),(1022,101167352135703),(1023,10551947470165694996494),(1024,120960977592518),(1025,963870386419318807),(1026,1040440377856114857),(1027,11142315338119512449038),(1028,113812742217870),(1029,87421241925774),(1030,1396182408629731366),(1031,120407261962382),(1032,208915330334773),(1033,71032287897005179066261575),(1034,8412710711340798976150),(1035,3023207),(1036,3984965150913935835206),(1037,4464598511777978187824),(1038,4464594007628595003440),(1039,129758144102575),(1040,265738769112760346),(1041,247615514129579597174357114886),(1042,1044962122311065775),(1043,932341340871843994),(1044,123615100291544634567647238),(1046,3481935),(1047,3121473),(1048,481935191129194525),(1049,119861130018911),(1050,3383643),(1051,3416379),(1052,2580767),(1053,990912325283471517),(1054,14698537119),(1055,2028448957264014187371642338213922),(1056,1026942225773895887),(1057,1040449725382910154),(1058,3440734),(1059,12617969311018801094687),(1060,129207314784410),(1061,3481903),(1062,31131906138136776894717966),(1063,125358554357967),(1064,117661569892447),(1065,544999332492279840),(1066,2029367054479845957654),(1067,30239120162838),(1068,94909679945352030904270907),(1069,8560329705972183711912),(1070,2810143),(1071,3383639),(1072,1292563332980850710),(1074,423364756406321166),(1075,117659958689849),(1076,1040432131183337622),(1077,3416445),(1078,113810192195738),(1079,113812004143263),(1080,932341891634380959),(1081,299616854350871959857212489762),(1082,14315123807345938333762),(1083,6899915550115629490349),(1084,120960977592474),(1085,96218006151322),(1086,133606032556210),(1087,7933050325029493072014),(1088,12617998514),(1089,96217939001494),(1090,102816082550934),(1091,1062978718233223343),(1092,932341340804694166),(1093,1094504467595583658),(1094,216198623187435534),(1095,8929278100997123145926),(1096,3416411),(1097,1094503917571162290),(1098,208915330392171),(1099,2744607),(1100,114363102445711),(1101,13960339654),(1102,125908443971679),(1103,927837191353917486),(1104,120960977617103),(1105,1044962120432017583),(1106,1040432130981970062),(1107,7896143326083057901743),(1108,119857371611231),(1109,1612355193964904486),(1110,113260301844575),(1111,117658348355679),(1112,36573806514018464341286929),(1113,8633787858466026315806),(1114,8929278060856559296542),(1115,16309330130),(1116,102816149790879),(1117,7896048733446774857823),(1118,8486340030308973068315),(1119,3481969),(1120,128107870232736),(1121,129206173802669),(1122,15906513068),(1123,3383659),(1124,4464630038625644118090),(1125,481935741623328794),(1126,1441182670238515217),(1127,522480785942134866),(1128,792727553399988360),(1129,3383667),(1130,3039553),(1131,25568935968),(1132,63777848885280),(1133,3121515),(1134,486447590205521994),(1135,203966655561808),(1136,24898338908),(1137,102816753819802),(1138,544999333834850360),(1139,4464634542775094444088),(1140,435613606198507254152271488331905304559666),(1141,265739869027041306),(1142,833264341313912858),(1143,247613398103517356855681761286),(1144,247607957051759260403119570950),(1145,2170465435547780508135207559380998),(1146,86869271273502),(1147,3416435),(1148,3088755),(1149,1666398390298755122),(1150,2580783),(1152,466999),(1153,129204361674911),(1154,711635265403674654),(1155,7600896314770914394139),(1156,13208332681418425950255),(1157,1360178899908419598),(1158,15772434587),(1159,15772434575),(1160,1693419987257720888),(1161,101167351095319),(1162,13651108582383788974135),(1163,1058470169796755610),(1164,247725469443760150),(1165,3984978658961421320218),(1166,8375664084311025746090),(1167,96218677321870),(1168,1414193508872806426),(1169,3416427),(1170,51681006338090),(1171,25502244956),(1172,8412683686994054316182),(1173,1035946125889749142),(1174,118211393167510),(1175,1094495120404332698),(1176,202317320814640),(1177,3449191),(1178,119307683184790),(1179,1040449725315760270),(1180,1089970077414260850),(1181,13960339611),(1182,87421711761550),(1183,129207314825421),(1184,96768768606367),(1185,8412710711340798935190),(1186,936862535503962271),(1187,968388282987135177),(1188,21475221536),(1189,99517681959056),(1190,125358889951436),(1191,1515693),(1192,1026942225236975816),(1193,8486331036855090659496),(1194,125359158419656),(1195,1053941280395296874),(1196,13872496542762007986201),(1197,13872496542212252172313),(1198,121506706440334),(1199,927840490828922958),(1200,7969961829225159319755),(1201,14832754847),(1202,3023159),(1203,114363102093454),(1204,2028466290842674116885172300431366),(1205,990879889623326868),(1206,1914089222441615402),(1207,126456253759655),(1208,1035928531555958934),(1209,125908712800351),(1210,824256049930616982),(1211,13356541721272637874250),(1212,119860592836703),(1213,87971601793169),(1214,981897980679020598),(1215,119860592631832),(1216,1094477526070509718),(1217,119861130412127),(1218,1094477526070542490),(1219,6308692000),(1220,1053959974374162527),(1221,963883579619401744),(1222,963883581632667694),(1223,96768768688283),(1225,233653469315120),(1226,208914457780253),(1227,57179973591057),(1228,87421510361230),(1229,10671571089),(1230,119311374598343),(1231,113810192195734),(1232,1094495120471548054),(1233,122105824769582096451960866),(1234,1094498968963555482),(1235,1058466322915647686),(1236,66498742218954119836770444),(1237,6715398548333900587023),(1238,93468153200689),(1239,10551929440923711389721),(1240,1094498968359362743),(1241,133056142303399),(1242,544987235649716256),(1243,544998783139381304),(1244,1089973376687325334),(1245,8117522243524672831628),(1246,133055739805907),(1247,8966176092744169619654),(1248,127007620407462),(1249,14765744338),(1250,134702725243058),(1251,199018786078794),(1252,7674741838959682371724),(1253,1094503917235429559),(1254,86441664356061815668711446),(1255,8412692696942356586638),(1256,1526756559844163590),(1257,8117522268263885807770),(1259,1099011914909311159),(1260,202317321011280),(1261,986376289995956366),(1262,134156727762995),(1263,133604756594739),(1264,1094503914618151066),(1265,126455716888743),(1266,8965919312239735300122),(1267,3468397745861227175958),(1268,3407966),(1269,21475827753),(1270,127558852591655),(1271,11437373169657520209951),(1272,127006881423399),(1273,58830852178000),(1274,423355959239458838),(1275,113810125045910),(1276,59379802374192),(1277,3473502),(1278,544998782736465952),(1279,423369154989801494),(1280,87421510402081),(1281,3514711),(1282,13872496542763484381233),(1283,145657470096019569166547312004427082432546),(1284,15772434541),(1285,990912325283471514),(1286,4464535452035131523097),(1287,8486475169637500305608),(1288,8486470664938361307336),(1289,118211594469465),(1290,1950088878576943126),(1291,8486466158589753508040),(1292,51681006272538),(1293,8966176092744169717970),(1294,120960977617101),(1295,1044962122311065769),(1296,8929282601847367581903),(1297,1094495670428688589),(1298,8486475169637231820950),(1299,69521204589668203077492895),(1300,1058470172011749578),(1301,11812593703),(1302,94911671576630320288858138),(1303,73450582312183786861117594),(1304,14295613486),(1305,1094503917571113162),(1306,1058470171944542412),(1307,8006855317920656318642),(1308,2028466291749552967052931537059858),(1310,12618090910408166268998),(1311,120960976576587),(1312,1558295504352436253),(1313,468418345470132256),(1314,12766097270135124099163),(1316,229255959904348),(1317,1711434386572664924),(1318,8412701699742960402574),(1319,1666456668710273139),(1320,1094504467595583690),(1321,12322848430735546228806),(1322,66498742345067553988231308),(1323,129207382007965),(1324,120960977158287),(1325,1914087023150121030),(1326,916177787583101432530488442964),(1327,1022640630961644136171813126228),(1328,120960977551517),(1329,133605428519127),(1330,118207567044679),(1331,1630361895557636173),(1332,1040450275608510665),(1333,1094495120404332701),(1334,129207382007995),(1335,129207784669403),(1336,127008761258150),(1337,9039940540592490430638),(1338,1089973926376063130),(1339,103366643761309),(1340,226503153811488),(1341,71636529436903901433528456),(1342,940931148387020655640126701602),(1343,127005875372207),(1344,202317119479885),(1345,134706080940236),(1346,1044962122311327951),(1347,8486479672687237652682),(1348,127008023118031),(1349,87971601817742),(1350,8412701696994047139994),(1351,990912328505090250),(1352,1040451924875935951),(1353,208915330392156),(1354,10551929453568162258958),(1355,282280554205729115229634494482),(1356,6774904233074746505169469876854798),(1357,109419962008151630853816396),(1358,129206576603278),(1359,8006855317922267128010),(1360,1058460275534569670),(1361,113812742340767),(1362,118211460325577),(1363,810742502202261534),(1364,4243016880121228558358),(1365,1040456873416532166),(1366,1067478470241165512),(1367,1094495670428672207),(1368,120410416423054),(1369,12618090910408166268950),(1370,13893157009),(1371,129758144315567),(1372,103366643802266),(1373,36574027906474746008993826),(1374,29058531360),(1375,1094503917571096746),(1376,100059383775257),(1377,1058448728716075162),(1378,175929981050912),(1379,129205167079578),(1380,122407096840658888262115334),(1381,125359158263965),(1382,102816485294234),(1383,819754099772031030),(1384,1094503917571219669),(1385,117659958239255),(1386,113813011087535),(1387,119861331779735),(1388,1035927981598785678),(1389,1058472368484507790),(1390,12214255646),(1392,932341891634348177),(1393,1040428282691272873),(1395,1067482319471370445),(1396,233662126358576),(1397,25503178868),(1398,128452353312716612721983535),(1399,103915862720668),(1400,103915862761628),(1401,2066283060625804623894),(1402,1094498968359354550),(1403,1035927981598662798),(1404,96218408771726),(1405,1094498968963571890),(1406,1089973926376104090),(1407,58829241057297),(1408,968374536943952026),(1409,1040432681274695830),(1410,8080642289268698595479),(1411,968388282986971311),(1412,2029358041783033077782),(1413,1040455772025569454),(1414,175925081907217),(1415,175925618745361),(1416,15906611372),(1417,2176941007070529142798),(1418,1040450824424702118),(1419,1040455773166624934),(1420,127007620407335),(1421,8929260061856581927062),(1422,166029410254886),(1423,13651113095330943262802),(1424,129206173646957),(1425,1878064824006098994),(1426,423364756406353958),(1427,11437499272096421175334),(1428,125908511481958),(1429,3652689537967054798854),(1430,1044962121573064870),(1431,8523413693780588937390),(1432,1067464173972308110),(1433,1040455773099507878),(1434,1693419988063158328),(1435,202325776760880),(1436,1040450275608436886),(1437,56523849801454888566390798),(1438,8929210537655722918042),(1439,8929210537655118815386),(1440,130873009199293903900368938),(1441,58830449508426),(1442,1414162722278776874),(1443,1089990964712218714),(1444,4243016879569727856662),(1445,1094503917571063974),(1446,1094503917638443174),(1447,102816284008621),(1448,133605361377451),(1449,121510666354899),(1450,103366643671197),(1451,100949253964441708053258310),(1452,968376736504078478),(1453,986391685037899935),(1454,968374536675516570),(1455,1089984367642452046),(1456,1089999760805240938),(1457,1089950282781990928),(1458,103366643679391),(1459,8486321992267675230262),(1460,1094495120403939471),(1461,1058470170803527855),(1462,121510666248348),(1463,128653464543262),(1464,972895731106365598),(1465,102816149790865),(1466,125358554357905),(1467,14021182887209833275440),(1468,1657391190574424112),(1469,1657391190574424111),(1470,481935193277063182),(1471,486447590205538346),(1472,8043492043707663343646),(1473,104576031423286146071388186),(1474,990912328639144093),(1475,13355929156955920621615),(1476,1094503917571219657),(1477,8523233530552564129959),(1478,11812593830),(1479,1058472916629209118),(1480,711616573571579927),(1481,247725469242433558),(1482,133605830852786),(1483,837769590141607959),(1484,73450914556265487358607560),(1485,13208386729564038815782),(1486,18112901908010467452966108524538298402),(1488,224308023345251),(1489,15772459234),(1490,11812593819),(1491,127008760987814),(1492,96218006151325),(1493,8486331036854822174870),(1494,96217938968721),(1495,129207784276138),(1496,133056342933609),(1497,128658296356969),(1498,98967590600824),(1499,1058472370632253582),(1500,1089988765688963158),(1501,13355924648408021327914),(1502,1094498968359288949),(1503,1094498966815842487),(1504,13651113095330339184727),(1505,711635267551420446),(1506,1026942225639727261),(1507,20106601897586539520666268628722851846),(1508,16242221173),(1509,1089970077414260853),(1510,124806650757288),(1511,8412557571359201657000),(1512,1089984369185931345),(1513,119857237393501),(1514,1693419988130259000),(1515,1099011914909573335),(1516,990912328102273181),(1517,129207314825403),(1518,1878064824006230066),(1519,129207784317098),(1520,711647909250457630),(1521,60149737274712662657345770250830151714),(1522,1040432681274720431),(1523,13960339627),(1524,66528171769948),(1525,7600770183740147687454),(1526,36574249280924876914024527),(1527,8523364137141049614495),(1528,11437499272096421175318),(1529,66801232180508277658476742),(1530,981870484633411611),(1531,27985281116),(1533,8929151935873978343439),(1534,117651435413527),(1535,8633913996085943459883),(1536,711654509138894875),(1537,113260301639771),(1538,1035926881885814886),(1539,134702725243035),(1540,1035927977906790439),(1541,747786514375139103323181146126),(1543,126454441230369),(1544,1099011913835569335),(1545,481936842477142033),(1546,269897830263117157667541680162),(1549,114359947468889),(1550,124829228619986729459089515),(1551,529891536007277875601754357840),(1556,129207784661162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c166860509c1 0x1eac45f86131222 0x169c2d585ad0f32 0x125410986ef0e72) (w 0x4ec5708744865b 0x84c309847d055a 0x152451643f9892a 0x73430283f90c2a)) (q (w 0x77c28985630aee 0x1d74196828501ce 0x84c3b082d103c2 0x19ec39c87570dde) (w 0x17c0ec870103c6 0x158e028885089b7 0x51c15b81c90652 0x184c23e83f90276))) (q (q (w 0x24421fcc4950426 0x18fc29784e10af2 0x18343cc886b0c46 0xa1408284db07f2) (w 0x144c2e185c5065a 0x76438081e1039a 0x125438b81e30cf6 0x5ec22f875b05a2)) (q (w 0x60c43380eb0eba 0x84c02f87610e52 0xcb639c87570dde 0xfe40f885c30b89) (w 0x16c42a4879911d2 0xcb429086490c7e 0x117c3ad849505a2 0x60c38b886702f6)))) (q (q (q (w 0x1d5c39c872901d6 0x1c040e682130dde 0x17c0f1867b03b2 0x14aa075c7610eba) (w 0x211443587ab140a 0x117c4338bb913d2 0x1d840ec870102aa 0x1d6c24a80708307)) (q (w 0x15402888510306 0x6440e181c70276 0x73410980eb0f5a 0x78c33d81d90e02) (w 0x1c63b0875d00be 0x1d12075c193038d 0x14ac5f6864f183a 0x194c3af8bb90bba))) (q (q (w 0x1c040e682130992 0x17c0f1867b03b2 0x1d6c0c1c0710ec2 0x17c0ec87010632) (w 0x127c18687fa85a3 0x271c29788110a56 0x211430e886b001a 0x3626489fb13d2)) (q (w 0x12da196c0550ac5 0x12c448d861f01ce 0x3419681c702ee 0x1d5c39c84c902f6) (w 0x77c0e682130dde 0x19ec0ec870103c2 0x1c5c3b0805f03c6 0x60c03882d110ce))))) (q (q (q (q (w 0x21ac4088be2801b 0x13244fd89e90c3a 0x84c37787571176 0x1c40f081df01cf) (w 0x19ec00687290ec2 0x76438081cd03c6 0xd4c60f400d80be 0x16fc3a28051093e)) (q (w 0x170c1ce82dd038e 0x14ac174830d02ee 0x271c25888110a5e 0x27ec4f4861d10d6) (w 0x84c37787570e72 0x19ec0ec8701039a 0x13243b0805f03c6 0x2a44cc417b80e2))) (q (q (w 0x5dc404891b10a2 0xcb40e481c7090e 0x73410984c902f6 0x78c33d81d90e02) (w 0x12a4006846100be 0x734073400d80e2 0x76438081e103be 0x1d8402f81e30cf6)) (q (w 0x36006872900e2 0x71a02fc61d0961 0x9141fb407180b6 0x2ec4bd40e782aa) (w 0x60e0c7827282f7 0x84e0a780570395 0x20ca168c4c916fd 0x2222196c8510602)))) (q (q (q (w 0x78c2a843f78152 0x14141d2838a87f3 0x14bc255840089b7 0x21ac44883fe8ac7) (w 0x15b6046853287ff 0x183a0e2c1770389 0x7643cf45778f7a 0x16760ec82828af3)) (q (w 0x15b2059c0b30a65 0x5fc492456d810e 0x2dec4b2880c8b3f 0x143427945c7828a) (w 0x1836303812b08b2 0x29320dcc1790371 0x186e262890f0052 0x187e0cf81a70981))) (q (q (w 0x994130806d152d 0x1e8c48982628c4b 0xa1c2d385550b32 0x115c27b4599816e) (w 0x1bbe0ba8a1e8ca7 0x87610e82210479 0x992380c0490ffd 0x1ef60bf880711fa)) (q (w 0x1ac23ebc5090d89 0x162410147fb849a 0x16260c78a768407 0x204614682910795) (w 0x4ec0da81c90079 0x80a409c1cd0076 0x247a101c12700da 0xac4484482b80b6)))))) (q (q (q (q (q (w 0x219e123853890c7 0x71a444c0410f7d 0x2b0434948bb83ca 0x4ec30b48e99202) (w 0xec45698b908c2f 0x23fe02480f291fb 0x246e0f3814f0391 0x19ca432c14510c9)) (q (w 0x13024b2c689049a 0x18843a0497b860e 0x166a4c8c2910e76 0x54c108499983de) (w 0x151c0d987fe8423 0x2dc3dc879f1432 0x4ec122824093ab 0x261a502c1bd0512))) (q (q (w 0x1b8c3668a1f849a 0x28ee05a88ee945b 0x35a523c0b70e21 0x153404a4a778072) (w 0x15361698638812b 0x8da31cc1d91369 0x136426045918b22 0x2b7e2638b7a9583)) (q (w 0x1202570c1fb0b35 0x13243a744818562 0x1adc13a895e95cb 0x1fee3fd86c696ff) (w 0x2e4638a824d0ea5 0x2b3e567824d1769 0x1d8c378873b107d 0x2e7e01d8066907f)))) (q (q (q (w 0x14ea0acc16902b1 0x105c20941698172 0x7bc11b441385d2 0x67e0cf813897c7) (w 0x1e1a5f6c1451735 0x1b3a5fcc77f17aa 0x1b3a606c7270092 0x76c33c4c178fe6)) (q (w 0x307604086a89833 0x294260fc6810271 0x19f2610cabf0346 0x6f2611c7470086) (w 0x308e33e8c2303b6 0x14ba11cc239174d 0x2aec2724c2595ca 0x243c5db4c2789ce))) (q (q (w 0x272e22f89ca9857 0x19d2616c8c50981 0x3bc01f867d016e 0x30c2064c2f81e6) (w 0xebc54883fa881b 0x2ca45428aab0fbe 0x8421d7c4790582 0x11cc2444211825e)) (q (w 0x30c616083d89523 0x892619c4950f85 0xf444ce42258472 0x76c31485508473) (w 0x26762648b608c53 0x22563c088950efd 0x18025b0c4c90cbd 0x2ec43646018606))))) (q (q (q (q (w 0xa8c19089ba90db 0xac6104c3589b2 0x243c23a85850272 0x90410381530b66) (w 0x308622f8097047e 0x203a61bc0591539 0x12c3f5480f8096 0x12c04b81008fd7)) (q (w 0x89622f82249873 0x18403382e30031 0x30ee2e880fc85c7 0x10c3a94c3d812e) (w 0x2fec3434c3f8d12 0x6ae0d5832497f7 0x23f2172c47305c9 0x10ec2a743258456))) (q (q (w 0x23f621b8b568a9f 0x28ba08dc11b02f5 0x11ac251417b840a 0x60609281808947) (w 0x177a439c12910e5 0x10d454c45df8522 0x1de0938076886b 0x15da2dac43f0b69)) (q (w 0x10dc5c14577887e 0x21ce2378872945f 0x4e254cc027167d 0x2fac36e41a38346) (w 0x2e0e1f1866896af 0x2fae33a83570e4d 0x1aca620c2e70e51 0x19aa621c72b083a)))) (q (q (q (w 0x4243464c45821a 0x4240838c448213 0x311e1588766988b 0x153a624c3c91566) (w 0x30fc3a98c4b86ae 0x1ce261fc6890f06 0x2c446548119022 0x2ebe0d48bae9197)) (q (w 0x2e9a5d8c5091761 0x140ff4c4d82aa 0x1d6c1f186a2800b 0x313e28885be83ff) (w 0x138a628c35b0b79 0x125426485090a6a 0x1c3c384870d0e16 0x11f400885648e13))) (q (q (w 0x148424a8c048acb 0x171415b470b9796 0x17160bf8b40856f 0x283a386c35918a1) (w 0x2d061c4893f129a 0x2a1458b816b075d 0x1b4c1ab8c16875f 0xd1436f8be10cda)) (q (w 0x301605582629797 0x1b5c465c41d1195 0x305e36786df0d56 0xa9a628c0bb01f9) (w 0x10743a34a6994d2 0x270c326866298a7 0x17bc4a94c558712 0x1aac089866c8bdf))))))) (q (q (q (q (q (q (w 0x862084cc450212 0xaa4309407580ea 0x30b454e41138686 0xb40e34219860a) (w 0x1340754953868e 0x30b62d887f481d7 0x2784230817b1729 0x1f4c4c04c458416)) (q (w 0x31c62247d38416 0xd1c0d388c498af 0xc1402d81c70982 0x1d042f441a78326) (w 0x3043554c598dea 0x15ec1434c5b818e 0x30a60c98c288af7 0x2e3230fc61f03d9))) (q (q (w 0xc043f64c5d839a 0x31860e6898e98bf 0x2332631c2b10ea1 0xe84512462b8c56) (w 0x13da466c38f053e 0x71a512c1270252 0x1a72632c90f17be 0xdd43294c6784b2)) (q (w 0xf2463187808ca7 0x233449547819566 0x318e0c98c64919b 0x31965ad802d167d) (w 0x1fb2634c1990401 0x25c2635c02b0046 0x28bc3694c6d89f6 0x2d745ad4c6f8dbe)))) (q (q (q (w 0x24bc3f64b5b98ca 0x98a5aec30300b6 0x16bc2d082850fba 0x16be1c3884e8b43) (w 0x1d723eec11d0201 0x1d1a632c6df087a 0x300e60186d7087e 0x1502589c17f1625)) (q (w 0x14621d9c3b30772 0x10fc3a543b987d2 0x10fc3a64c718db6 0x43c34c4c738dba) (w 0x1a3421f869898eb 0x11ec5e3852498ef 0x169c2d587990f56 0x290c3d7835906b6))) (q (q (w 0xd6612c849503c6 0x1b721adc0130019 0x1d925e3c7670872 0x1d3236dc6db0872) (w 0x19f23b2c767086e 0x10dc5a34c79886e 0x235447d4b4796be 0x2e8e2388ba291ab)) (q (w 0x26a5aecc6b16b9 0x2c4c3674c7b907a 0x10f401d804f0f1a 0xc0c3ce800d0fda) (w 0x2d743e9897103de 0x27da589cc7b18ca 0x31ec5898c7d8192 0x9641f1881a9627))))) (q (q (q (q (w 0x1d3434c849515ca 0x764006843b0ea6 0x6b43a9498d931a 0x10ec3a6869918f7) (w 0x32060f1800d18ff 0x21ec4cd81051316 0x2c4c428898d0192 0x317c02c809a931b)) (q (w 0x31b420a4b13931a 0x2c4c02d8c6b1856 0x2c4e4c68c5f0602 0x46421d8c7b0e99) (w 0x262c318800d03c6 0xc1c064899b0822 0x26364c68b1310a2 0x140428c81331581))) (q (q (w 0xc1c205842516a2 0xe2462a8461127e 0x2b7c2604ac1931a 0x134256fc2bb18e6) (w 0x1e643118adf0396 0x2b0411d88ad0c26 0x8c5a882a908aa 0xa9c15d8c73125e)) (q (w 0x1e2c183840b084a 0x24fc4a683d7012e 0xe2445b8c5508c2 0x10e4365498d931a) (w 0x213c1a146cb8e06 0x2b7e1f483d11583 0x2b5e1f48ad70cc5 0xe141e9884f1135)))) (q (q (q (w 0x1cac5fa88ea9627 0x2fd60ec8c170872 0x139c09f82531829 0x22ac29585210a3e) (w 0x1eac45f87910f1e 0x16ac2d6879910d6 0x125414385a70b52 0x15a408286cb03b2)) (q (w 0x4fe601845317ce 0x305634e84390d19 0x22fc2738c5d0f2d 0xd341b285210c8e) (w 0x22a409f849504b2 0x8ec28382a90726 0x141427e83d50cc6 0x300c5e38ad71626))) (q (q (w 0xd6c04b8c150db6 0xf4c560413f931a 0x12ec30a4797870a 0x76412c86131583) (w 0x2f1c0d386cb1152 0x9645214c179806 0xaa460b4c2b892a 0xc1456f879707aa)) (q (w 0x4fc56fc45508c2 0x25c60a86db1806 0x1e5a09fc98d06b6 0x193442783d30fd2) (w 0x25c36d8c03027e 0x1934331898d06b6 0x1b6c6018adf027e 0x26341ad8097182a)))))) (q (q (q (q (q (w 0xa9c17c8a9e827f 0x4fc36d892d070a 0x29523cbc98d06b6 0x2fd419384d70352) (w 0x2fd23f4c1050896 0x1fa422984310212 0x7bc103801b009e 0x24ec1a387d30d96)) (q (w 0xbe43cb854512e2 0x1b6c4968385054e 0x1e5e4c6835b027e 0x13f41eb82070771) (w 0x4fc3d287970a0a 0x24a21dcc98d06b6 0x14161af884f070a 0xd0c1548c171829))) (q (q (w 0xee422a8461060a 0xd6c09f86db0a0a 0x24ec2c243b9931a 0xee44c6835b00b2) (w 0x4fc02c810108a2 0x113c2e843b98772 0xee4601813f126a 0x2fac61545d1931a)) (q (w 0x4144bf89ad11d6 0x40440580a90052 0x1e5e4bc8c030b0a 0x1e3c290860516f1) (w 0x1e643d588bf0f22 0x5742d385ab0b5a 0x9ec12c80170512 0x3f4082811d12fe)))) (q (q (q (w 0x15c01181e90f1a 0x81c24a87970096 0x315c26a897903de 0xb1414e82c90a2e) (w 0x1d944b985d107b2 0xee4601813f06b6 0x24342c24017931a 0xd6c00b81e9921e)) (q (w 0x5e4c683b91806 0x84c0e3802b0c3d 0x15c5d688830326 0x5c23084fb12e2) (w 0x300c09f835b1256 0x1b8200bc98d0772 0x1b7209fc6dd1192 0x1f92109c75b087a))) (q (q (w 0x234c58f427b8992 0x1ed43e6863f077e 0x1b8445a88f50766 0xb16457843d092a) (w 0x271c463864f0a55 0x2cfa1d9c4570992 0xb1463243b9819a 0xefe59e8414858b)) (q (w 0x5c419830318d6 0xdb450944d590a2 0x184c58f851f0552 0x19543cc88d30f56) (w 0x174624a84570c9e 0x1daa30fc9610815 0x2f1c464813f0872 0xccc22b8686827f))))) (q (q (q (q (w 0x1e6446386cb0c26 0x18fc0e681d903c6 0xd0c488881d0552 0x4fc60a82e904b2) (w 0x13246018bc707ba 0x1da421c86de827f 0x1f4e21c867c8f2f 0x263c427813503d9)) (q (w 0x2c6c48f854505ba 0x334011802910fe 0x5c45084110706 0x292a2a2c30309aa) (w 0x2f243be87e98ba2 0x202e3b887790eea 0x111c49d8b050685 0x20762a2830309aa))) (q (q (w 0x2f243be85d10a51 0xa9a294c4c90ef2 0x109440e892d1016 0x5c2a28417084e) (w 0x28744a6454589aa 0x10fc3a8481d879e 0x271c45a845710ff 0x13242708623118e)) (q (w 0x1b7c21f874e9143 0x21fe43f86e09253 0x102c469836d163d 0x228427082e90c46) (w 0x24a426484950a12 0x73451548a190fe 0x2bb4144847d09a2 0x191c08285b10f32)))) (q (q (q (w 0x148422986490c7e 0x14244508259069a 0x207463b88ad092a 0x115c2648c7109aa) (w 0x31cc494801710fe 0x23e43da44d18a8a 0xf744568509163e 0x12542848540903b)) (q (w 0x20741ec82a9115a 0x1354268892b06da 0x24a400b887f08ae 0x1fa2268c54518e6) (w 0x105c45685418a12 0x31cc494887f09a2 0x134626a80170a8a 0x5c18384631451))) (q (q (w 0x96446c454589a2 0xc1c37285448fd3 0x134600b846309a2 0x5c1f4884f027d) (w 0x1e5c36d8c0309aa 0x305209fc4d11152 0x4143f2854584b2 0x20765e386cb08a6)) (q (w 0x30ac290811916c5 0x3054450c49504b2 0x1eac40e834d06ca 0x1b2c0ec8b7b0c4e) (w 0x2de240ecc03178e 0x4ec0e688ab102e 0xd240e581c70552 0x2d8a47cc05b17ce)))))))) (q (q (q (q (q (q (q (w 0x964450852103c6 0x189c3d58c15092a 0x23e41a6836509c2 0x5c601813f103a) (w 0x13245e388a9092a 0x1b8209fc4d10f2e 0x150240ec76b0872 0x1354454813f082e)) (q (w 0x1e5c00b881d178e 0x2cc426c413f89a2 0x243c48684bd06be 0x300c09f83050f4a) (w 0x4fe00b846309a2 0x115c464839b0f99 0xe6e3bc87751792 0x1dd45e484c90935))) (q (q (w 0x1864270449b892a 0x237c58f44d1895e 0x1f4c5f044d58992 0x32443c41db83b6) (w 0x1f3621d86988c33 0x1d843e9c43b0ea5 0x32452c81029143 0xefa46fc0971193)) (q (w 0x5c09f80c90606 0x23e404b8c7c91f3 0x41464048f9827e 0x3244cd898b01fe) (w 0xefa47cc8f9027e 0x5c06488f9004e 0x253c5d548f9827e 0x25c45ad8aef025a)))) (q (q (q (w 0x3f408e8b011636 0x5c47c80970192 0x24d61ad88f9827e 0xac58d84511289) (w 0x1642c28b590202 0x4fc00b8935012e 0x11fc5328910926b 0x1eac2d38799092a)) (q (w 0x25c466494f8b56 0x4fc47c89351306 0x2c4c1ea4017802e 0x192e064864a827f) (w 0x1a64330c5090cc1 0x3421d87510ea6 0xf8c3e948f9820a 0x343e688f9001a))) (q (q (w 0xbf406684108f9b 0x1986330887e8fa7 0x23e639384370e55 0x24d63a389950d6d) (w 0x20cc4b0c303151d 0x7640de497190a2 0x160c3ce813b131b 0x115432c831914e2)) (q (w 0xec26488dd0a5e 0xd0c1a48c6505d2 0x109415382bd134e 0x20cc4b88417084e) (w 0x25c600b8851113a 0x25c24caca911555 0xd6c4b889630c32 0x96457289f89427))))) (q (q (q (q (w 0x2876006843b0ea6 0x181c2e4845b1535 0x24c4210870d0b6e 0x231c43588bf184a) (w 0x16a42d6849f0a22 0x27f440d88530b4e 0x9641f181e30f5e 0x47c34c86b71316)) (q (w 0x260c1f78105023a 0x2b944c487370e92 0x32450545b78876 0x16da40dc9830b93) (w 0x5c23c881b0e0a 0x2afc50e49fd9306 0x9c0128631077e 0x266c43d895d0f1a))) (q (q (w 0x27f420b844b0192 0x5c006843b0ea6 0x25c6509898312e2 0x27f64b88a89002d) (w 0x241c60c87bd0e4d 0xd144948bcb087e 0xe241e6888e8f7b 0x1c9c21f86ce911f)) (q (w 0x18b412c8c2c920f 0x122424984e318ee 0x284e0ec89fd002e 0xc9c26b865b14f5) (w 0x30c011801d0f7a 0x1f4c17e89b90822 0x284c15f83d3054e 0xe0c2328319113e)))) (q (q (q (w 0x5c08289c30712 0x13244568c7112e2 0x270a17ec9fd1252 0x114c3dec3eb111e) (w 0x31c44b8801705fa 0x76455e42fd93fa 0x1424278889f0c6e 0xa443f8455114a)) (q (w 0xdb41c4890d0046 0x414183840b0822 0x223e4fe8971002e 0x196c33080630211) (w 0x26e40618023003a 0x212449f83cf0712 0xfac4a68c770fa6 0xbf4447845307ba))) (q (q (w 0x27f44568c7112e2 0x22fc0ec84e285fb 0x122432b889f0926 0x11942648a4b0632) (w 0x21fc45680171252 0x115447084f08caf 0x101428486570dca 0x1e2c1ea887f06da)) (q (w 0x10944a682a7057e 0x22b417e8417084e 0x27f44b8801718e2 0xbf446f897085fb) (w 0x25c06480fd0896 0x19f217ec97105fa 0x1c0a32bc43706ae 0x19e232dc6ff086e)))))) (q (q (q (q (q (w 0x2b9449a466198f2 0xd5c57f87688dff 0x1ada37fc6ff086e 0x308c5fd80430b9e) (w 0x4ec1c78a31037a 0x47423283190916 0x5c04b844f07ae 0x124c2d387b303c6)) (q (w 0x1ebc2d587ab0a42 0x964082811f0cc2 0x25e45a38c0312fe 0x173e4fe82fd12e2) (w 0x130410281a904fd 0x31c013827304e2 0x7a2381cb59032a 0x173c38189b91366))) (q (q (w 0x25c08e844f07b2 0x25c44fe82fd1806 0xbf44b88c03187a 0x1bbc11241e993fa) (w 0x1bfa112c45f1842 0x198412c87af105e 0x41408e811f12fe 0x25e40f48225187a)) (q (w 0xbf46018971002e 0x10dc35d41e993fa 0x10fc33642258d6e 0x2c641b542fd8cf2) (w 0x241c2c187d3037a 0xd1427287f30c5a 0xe0c44f8b7503b2 0x11944e184c90632)))) (q (q (q (w 0x31c41a680171252 0x173e601885103d2 0x130422a84c7119d 0x10441b68029121a) (w 0x14242e783070816 0x298c43f8c03115a 0x7a42238c0310a2 0x1bfe1c1884e8b9f)) (q (w 0x22fc0de89f109cd 0x5c31b86350b06 0x1b3a381c1e9069a 0x165a394c729087a) (w 0xd7c427894d0706 0x5c23c8b2903d2 0x1b2c3c687028f67 0x13c449b8ad50076))) (q (q (w 0x11542328509060a 0xb041b283af1152 0x25342cb836d103a 0x7a41af84791652) (w 0x173c3d980170b9e 0x132429a89308e07 0x19b40f1834d18ca 0x14240f485cf06ca)) (q (w 0x22bc006843d0dc2 0x172c57486348a6b 0x10441b6845509e2 0x14d419687d9146a) (w 0x19b437081e30a12 0xd3400688af087a 0x7a42e7835f06ca 0x26f2196c7031066))))) (q (q (q (q (w 0x11e459485971082 0x14d60f48443002e 0x14d4419889d1081 0xcb619685cf03d2) (w 0x213c4a683850b2d 0x5c29ac4791652 0xcb40f485cf06be 0x213c4208aae802f)) (q (w 0xcb400b8833113a 0x30ec00bc1e90b9e 0xcb422881e8865b 0x206a196c017012e) (w 0xcb400b81e908a2 0x8422e7c1e9088e 0x186400b42118dde 0xd6c0f484470b9e))) (q (q (w 0x10fc38a4017865a 0x1ef20f4c0170d9a 0x1232196c85118e2 0x14aa1adc4930276) (w 0x114c082843f91ae 0x22b41268509065a 0xcb649484c903d2 0x234c58f836d1385)) (q (w 0x31cc24a85210c7e 0x21fc2848929065a 0xcb60f488ad049a 0x24fc31f836d09e9) (w 0x13d61ee894d0a46 0xf5c469836d11f5 0x2aa4142807b0b4e 0x7ec27a8453020a)))) (q (q (q (w 0x241a27ac24d0a12 0xcb427a85cf94da 0x21fc6388851115a 0x16ec498432d83d2) (w 0x22b412684f583c6 0x270c1c18b7505fa 0x7a463888511252 0xa0a2ddc32d069a)) (q (w 0x173c12681fb11aa 0xe0c5ba82fd03c6 0x214445689c306da 0xcb40f4887f18e2) (w 0xbd44a642fd8b76 0x1b3448283c085eb 0x1dc2196c017087a 0x514579449b8936))) (q (q (w 0x258417e45bb849a 0x1b3421e87168b9f 0x10f43704635802e 0x10f419686e08ddf) (w 0x126a196c00d0e52 0x11c43be8a35075e 0x1342381c3dd129a 0x1352268c4c908ae)) (q (w 0x2f243ba8771092a 0xe0c42787790efa 0x11c4427472986da 0xd7c3ec8a350706) (w 0xebc394861e8f67 0xd3438187b308ca 0x1c0e17e85cf06be 0x1bbe5dc85090ddd))))))) (q (q (q (q (q (q (w 0xee2394c33d0771 0xd8c3ef43b98606 0x173c2328729113a 0x1352394c2fd0e06) (w 0x12543af84d1147e 0x1bbc2e7834d058a 0xb163818c65115e 0xb1410987290659)) (q (w 0x18da162c703115e 0x19b427881e30976 0x3421e824d0dc2 0x1f64510836d08aa) (w 0xd9445786ef058a 0x1c0c17e85cf0c6a 0x19ec21e866c858b 0x1b3421c871885fb))) (q (q (w 0x1744295432d802e 0x20cc1d784c9178e 0x207445485091806 0x12ee23282c50f2e) (w 0x210a268c2f71299 0x179425e45cf860a 0x13443da864110d6 0x300c36d883307ba)) (q (w 0x1cac21c86ce8ba3 0x148425b86488bcb 0x17442298105049a 0x173c5e38463092a) (w 0x14241968c031066 0xb1425d881d1152 0x1b6c4a688328ba3 0xf6400b80988c6f)))) (q (q (q (w 0x18dc4198c030582 0x2c9c2f24703858a 0x12fc0c881c90276 0x76c36584bd067e) (w 0x138427384c7039a 0x19243238643117e 0x118c19685450a42 0xd7c3818bc7092a)) (q (w 0x142425d834d06ca 0x300c2e888a9103a 0x10e433641db858a 0x298c0ed42c58cfa) (w 0x1a3421e869a867f 0x214221cc635049e 0x13d417e443d92c2 0x93421e834d06ca))) (q (q (w 0x214431a8c65115e 0xc9440142fd867e 0x1f642d7843c864b 0xbf419f8851113a) (w 0xbe442142fd83b6 0x22644e7433f929a 0xcfc2308663079a 0x76c36d8c0307d2)) (q (w 0x1b2a19fc2fd1066 0x2f1c13d843d960e 0x114c08285451512 0x300c00b88a9067e) (w 0x9ee17e87971066 0x8cc29081ef1779 0x189c32187ab0a8a 0x22a424a84e10c5a))))) (q (q (q (q (w 0x165c5e384610992 0x14144a6838500f6 0x9ec1a6835f109e 0xcb436d8c030f2e) (w 0x9ee0ed82fd1066 0x1e6430984550cc5 0xaa41e689110c7e 0x210c1a1824f178e)) (q (w 0xf741f484d1182a 0x9ec45481db065a 0xbf44198c030db6 0x1b2c26387e4867f) (w 0x5c5f38b070982 0x22a42298545020a 0x9ec19f85cf178e 0xc1417e88331806))) (q (q (w 0x9ee17e8c0304f6 0xcfe17e85451151 0x300c13d83650589 0x46452142c585fa) (w 0xcfc16281e3182a 0x165c5e388a9092a 0xd7c4278637070a 0x300c36d827b069a)) (q (w 0x76e0ed82fd1066 0x9ee0f4824d1159 0x1eac11a835b0a41 0x1ec32c86550c86) (w 0x105c15f83d91496 0x142449481e903b6 0xb142a08c72858b 0x1194494827b115a)))) (q (q (q (w 0xa9c4a6887f082e 0x31c40ed8425084e 0x234c3278a9284f7 0x1014372845509e2) (w 0x253420b83d506da 0x76c284842718e2 0x118c18386e4858b 0x9ec45682c5057e)) (q (w 0x109c638887f054e 0x119213dc1db084a 0xa9a162c3af0b9e 0x223217ec3eb0efa) (w 0xcfe00b870f1812 0x118c1538a351015 0x11145f982c50576 0x9ec2128427082e))) (q (q (w 0x277c290427b83b6 0x1e64321863f0466 0x125422a847b0c2a 0x31cc4568663049a) (w 0xa9c3c582a9057e 0x1ec21281e9129a 0x22dc0ed84271286 0xa9a0f4c27b0712)) (q (w 0xe2445b894d05fe 0x1094213827b03d2 0x111c0ed41e983b6 0x9ee21c81e983d2) (w 0x319432084c91491 0x118c24a8a210a42 0x1bbc42884170426 0x239a162c1e903b6)))))) (q (q (q (q (q (w 0x319424484c90926 0xb1415e89a708ca 0x210420b86ef04f6 0x109c44e82a710a2) (w 0x22bc0f481db084a 0x115446e42c583d2 0xd0c17484050cc6 0x21444208417057a)) (q (w 0x1094213889d054e 0x76c0f484c9058a 0x1f2c1dd800c85ff 0x2d743ce81450b26) (w 0xb1442886350552 0x7a4109849504f6 0x198c20283430427 0x109463282ff08c2))) (q (q (w 0x21440ed889d1082 0x9ee0f488af058a 0xc044d38a330425 0x2274420842704f6) (w 0x22bc162885103b6 0x15045e341e983d2 0x105c3cb8465075e 0x20cc601881d1152)) (q (w 0x1e92109c1e903b6 0x300c10985cf08c6 0x151213dc1e91066 0x1f145f842c583d2) (w 0x12542f282c50a42 0xcf45e384630316 0x20541ea859700f6 0xd7c221884f0746)))) (q (q (q (w 0x76c284821304f6 0xcb436d8c031066 0x62e0f4881d1152 0x1b2c27f81ef0b8d) (w 0x9344738b070a0e 0x2a245e38461092a 0x76c20b80170992 0x62c454832d1806)) (q (w 0x84e0f487971066 0x7bc31682c50c89 0x118424a850309c2 0x1ec2cb84c9178e) (w 0x213c2828385075a 0x1e5c109834d0886 0xcb436d8c0303b6 0x7a4419818b1152))) (q (q (w 0x9ee0a286ca8427 0x193433189510dc9 0x764560847c858b 0xbfe1268495028a) (w 0x115422f8bc7087a 0x1b6c0ed8017058a 0x62c41988a9065a 0xd6e0f48c030426)) (q (w 0xfac15d813f1259 0x20cc0c586db06b6 0x9ea09fc1e91806 0x190c26082370326) (w 0x184c40c8615098e 0xaa419e81ef092a 0x117c1ea8501178e 0xe141d6807b08aa))))) (q (q (q (q (w 0xd8c4278505058a 0x84c09f834d0886 0x20cc0ed88a90316 0x7a419686db1806) (w 0x19cc1ab8afe827f 0x214a0c5c7150e42 0x107441f41db968e 0x131c26b852f032e)) (q (w 0x14bc32b8c5283d3 0x132462c421389ca 0x78c28885130426 0x78c4c9427b8cc2) (w 0x2d7c5b185ad06ae 0x19a2196c853050a 0x192c09f433d822e 0xd5c4ca849a86b7))) (q (q (w 0x270c3a58681079a 0x11941ee835b129a 0xbf21ddc13f101e 0xbf609f83e90c96) (w 0xbf617e8a630775 0x8921ddc11503b5 0x2ec4e944398236 0x9ec21ec225027e)) (q (w 0x149429184a1093e 0x16b443587ab117e 0x198458785a90b56 0x25fc22783e907ba) (w 0xc9a13dc973129a 0x7a409f87eb006a 0x1eac29284a1093e 0x144c2d485ab10d6)))) (q (q (q (w 0x45442982850a22 0x2534184897f07ba 0x10e4227827b12e6 0x240417e897904f6) (w 0x4fc00b80a3089e 0xd6c5d1894c83d3 0xf343d8427b83d2 0xfa41ee81db1436)) (q (w 0x25f44bf824f12e6 0x124c3b28979002e 0x16ac3d585251222 0x93c1ee8115050a) (w 0x25e400b897d12fe 0x25cc4a6844f087a 0x7a61f481e904f6 0x132413dc4370ed1))) (q (q (w 0x9ec3a742fd95ca 0x7a622281e884f7 0xcb2193c01711d1 0x47c0828853133a) (w 0x29743c2443d827e 0x159c2ed84c908b2 0x146c24a8875087e 0x2f44270444388d6)) (q (w 0x1226290899d0a12 0x1334221c7410885 0x122428d843f0992 0x16b446987ab117e) (w 0xec414285a70b56 0x10f41f283e707de 0x126e09f811f020a 0x1a9c2648509087d))))))))) (q (q (q (q (q (q (q (q (w 0x126e082849b0d4a 0x2c3c25dc35703e9 0x19ac34586c303c6 0x3dc20744d18d6e) (w 0x126c1c489a109af 0x7a4193813f08a6 0x101e20380fc8937 0x236427ac1150d41)) (q (w 0x1afc5eb85039792 0x10a4153847108ee 0x126c20b8427084a 0x78c25d449b864e) (w 0x41408f8689050a 0xc9c4aa813f08a6 0x126c3a9877d0f0e 0xfe45b1449b83d2))) (q (q (w 0xcb421f851b16be 0xcb609f811f020a 0x12ee09f84d707ad 0xd6c15384710b65) (w 0x16b445f832d098e 0xe0c0828327050a 0x7a424d84530976 0x7a422984bb0712)) (q (w 0xa9c28186be89af 0x22dc50d8a0e8a07 0x109421485030712 0x126c26b8417084e) (w 0xa9a213c1e9064e 0x114c25d838306b6 0x109c3be89550efa 0x7cc03a435b83d2)))) (q (q (q (w 0x1cec378876b0bd2 0xf941f3841d0942 0x2d1c0ed852d0a42 0x16ac3d585a910d6) (w 0x5c4be824d050a 0x76e22f858680eb 0x127409d8b4d0ec9 0x5422e84a702c6)) (q (w 0x1c342f4860702ba 0x2aec292899707ce 0x25f412687370dda 0x11b43d581e3002e) (w 0x144427482fd0992 0x2aea0f9c9790a26 0x10dc1fc873b0de2 0x25e4288851303e6))) (q (q (w 0x12542d1876483e7 0xbf403a81f30a42 0x1eac45f8213098e 0x16ac2d6879910d6) (w 0xa140f185a70b52 0x47c112897f0cc2 0x4fc2298105023a 0x25e400b897d049a)) (q (w 0x25fa03ac35b03d2 0x16c414281f3822a 0x23621f2c9270cb2 0x9ea0f9cb4703e6) (w 0x5c4be824d07ca 0x2b2c112841712f2 0x109e1ad897300ea 0xa9c0578321156d))))) (q (q (q (q (w 0x1d941c2895105fe 0xb1422a845f141e 0x7a44bc801712fa 0x109c1ad897300ea) (w 0x105c565822503e6 0x25cc4bc824d00ea 0x1d600b835b12fa 0x6b20f4c3871385)) (q (w 0x16dc34c898b03c6 0x10ec09f8105023e 0x6b41f68452835b 0x344c1875912aa) (w 0x25540f481f380ea 0xd6e03a89830eb2 0x246463f850703b5 0x2141f181e310a6))) (q (q (w 0x41408f86991316 0x76e126843b027e 0x1a640f780851725 0xfb41c383ab0a02) (w 0x2a321d5c43b1306 0x1adc05f89db004e 0x10ec0ed84530756 0x5c1ad800d0146)) (q (w 0x260c3ac8955027e 0x2fe03a88a100ea 0x6b40f9857108a5 0x1d644c18955001a) (w 0x1a620f9c0751142 0x29b4393435b87c6 0x10ec12687510782 0x2fc0f9800d0146)))) (q (q (q (w 0x1d644c189551142 0x1d609f801700ea 0x19aa05fc7a70d05 0x267a0f9c1150232) (w 0x4fc421846115ae 0x16ec03d894e8757 0x41447482848783 0x1e9c3b543ed802e)) (q (w 0x1f5c2848b630f0a 0x2c1a24dc8d9084f 0x20c584449d802e 0x1a040f18359028e) (w 0x4fc082811f0d42 0x20e00b871d08ce 0x2fe3b380bf0d81 0xd6600b8b07015d))) (q (q (w 0x5140ec83c10fe9 0xf0600b813f0146 0x4141e080bf0efd 0x28c480811f023a) (w 0x119e5448017027e 0x1db43c388310d8d 0x4141ac81d908ce 0xd6603a813f023a)) (q (w 0x2392233c41d0935 0x2fc24a84c9084e 0x1b0c2338768817f 0x1e9c34440bf817e) (w 0x109e3b687870d8e 0x24045448359017e 0x1d4082811d023e 0xd6600b813f0146)))))) (q (q (q (q (q (w 0x119e09f896308a5 0x119c4a682f90755 0x2fa1d5c35900ea 0x4fc051824d03e6) (w 0x259c07f40bf802e 0x2fc213449b827e 0x18c424d890100a6 0x4fc05184531596)) (q (w 0x1d41d78359002e 0x1a2a05fc3ab08ca 0x2ec4292433d867a 0x1e3414144278a46) (w 0x4041e887e28937 0x126a1e8c3e9027e 0xebc21386490b62 0x4fc051890108ca))) (q (q (w 0x4644264427802e 0x1aa434487830e1e 0xf4401d8053084e 0x2fc1ee849d1202) (w 0x1d41d58465075e 0xd6400b813f0146 0x119c1e688b6817f 0x202c60d839a8757)) (q (w 0x2ca4544889b0756 0x1d41ac80bf0efa 0xd665b188d8817f 0x1d405f8c37027d) (w 0xeae4aa8618817f 0x1d405f83d1827e 0xe6422b8a5e884f 0xe6c3bc8bc90c7e)))) (q (q (q (w 0x255c542870b0a52 0x2ca451a8acf17ae 0x4d415284730efa 0x4dc238813108ee) (w 0xfbc220858b002e 0x4fc07083b10652 0x2fe03a80bf084e 0x5600a814102c5)) (q (w 0x3400983d100e9 0xc0c4a24141817e 0x1d409f801710b6 0x11c405f800d0026) (w 0x5060a084730262 0x4c0a08303142d 0x1d603a80bf001a 0x2fe3a884370ed5))) (q (q (w 0x78c51982fd13f1 0x46c5458661004e 0xa7420b844b16da 0x260c1f583fb027e) (w 0x29c422f82fc8283 0x21ac45f813b0426 0x78c2d485ad10ae 0x47c1128661050a)) (q (w 0x5042298105023a 0xfec15f83d900f6 0xc9c00b897d027e 0x50603a898307d6) (w 0x196c1e0811912fd 0x46c545866100ae 0x260c09f844b16da 0x84c00a860482c7))))) (q (q (q (q (w 0x22fc39b86ed0a42 0x16b432b886b0f56 0x265c0f185a90b56 0x8944bf8661050a) (w 0x4fc082811d023e 0x5624a801712fa 0x1d9400a816308a5 0x25e419382c90282)) (q (w 0x5603a898307d6 0x4c03a8aa50019 0x30245794015802a 0x50600b87230e1e) (w 0x2b920b1c3590d11 0xd645bc849507f2 0xc9e14485ad117e 0x22521acc1e31855))) (q (q (w 0x72c0a087090b76 0x16a409d886b14e2 0xb44d6828915e6 0x1ec07b80f90822) (w 0x28c474811f020a 0x11942258017027e 0x12ec1c4813f1192 0x112c38283eb0896)) (q (w 0x3de03a8015027e 0x22520a0c0c9027d 0x2c2c435833f064e 0x45414483d30b52) (w 0x9c268878d082a 0x2da4232880f00ae 0x18c40a0895d0076 0x10a420b801711d2)))) (q (q (q (w 0x101c1eb4141827e 0x22fc2714327827e 0x124c0f982890b5a 0x13640968157091e) (w 0xf4c23184c1098e 0x1054372878d004a 0xc1c43d895d125e 0x23a431880c9101e)) (q (w 0x114c21483270282 0x4fc00b83eb01ee 0x3de00a8075053a 0x28a0a0c1ad0019) (w 0x228400b800d03b6 0x10ec35b4157827e 0x55c0a041ad8d72 0x3dc3e680f71142))) (q (q (w 0x2bcc4f68c7e8283 0x1a64042811903c6 0x203c4c541578876 0x55e16c824d02ae) (w 0x1eac2978abb0a49 0x144c2d485ab10d6 0x45442982850a22 0x1cdc376863107c6)) (q (w 0x34051843b049a 0x5c20b8429035a 0x5407b88a1027e 0x340ab80a2835b) (w 0x5c0d684531182 0x228400a8075027e 0x4fa03ac14101ee 0x31fc3ad40f796ca))))))) (q (q (q (q (q (q (w 0x1d44b1813e8283 0x1d430c813e82af 0x1c5200ac157002a 0x1d600b87170876) (w 0x55e34c843b0d35 0x1cca0d6c3f90d09 0xd341ac41db924e 0x111c00a4327802a)) (q (w 0x78c0fa8b0e867f 0x77c24f883e83eb 0x22fc49884e103c2 0x1074210841f0a26) (w 0xa141f2843f0b5a 0x93c00a834d022a 0x7d21acc01712fa 0x10e20fac015069a))) (q (q (w 0x7d4330813f06b2 0x25e400b897d049e 0x9ee4bf827b05fa 0x1dfa17ec115087d) (w 0xd7c29a4359864e 0xd643c3439b802a 0xd6600b88e903ea 0x2bd21e0c4510029)) (q (w 0x4fc00b80ff018e 0xf541a083c107a3 0xd7c427894d070a 0x9ec1cd8461002a) (w 0x1a0412781f487cb 0xf943be871d0eea 0x5413d8365002e 0xf440828a4287cb)))) (q (q (q (w 0x23a402c849503c6 0xe1435486a30cd2 0xd3409f8017109e 0x1a841cd801506ca) (w 0x9ec1cd846107ca 0xd6608c835887a3 0x1a0c2a083f30765 0x1a1433e868716c6)) (q (w 0xebc1b283590d12 0x5413d83d108ca 0x15041f884d486b3 0x1a9435384950a12) (w 0xd3435486a30d3a 0xd6400a8465075e 0x4c006827b07a2 0x541a688b084f7))) (q (q (w 0x541a6828a86b3 0x63c56c428b83c6 0xe244aa89c28767 0xb7e13d801505be) (w 0xf521e8c5c9027d 0x2bfc3c243e585ae 0x107c22143f18d0e 0x2a4c24f84cd0992)) (q (w 0xfbc244843d065a 0x474268810504f6 0x1a22196c13f023e 0xfc419687870516) (w 0x234c0828015069a 0x1eac2d4886b0b4e 0xfb42d688bf0b56 0x4fc08f801711d2))))) (q (q (q (q (w 0x7d4353428b8762 0x1e1a196c6870f0a 0x58c46c81f50a12 0x18c447481f3065a) (w 0x105c212842916ea 0xb7c13d8015002e 0xcb61e8827a82c7 0x58e16f828b02c6)) (q (w 0x4fc145c11f101d 0x58c15082a506d6 0x520b1c27b002a 0xe0c30f42a19082) (w 0xd8c1af82a7129a 0x58c13d82a1002a 0x17457b80fe8543 0x115c04183590e0e))) (q (q (w 0x2f5c49c8a850ee2 0x1df438e87750d02 0x4c423b813508e6 0xd94150813708e2) (w 0x4fc00b81630652 0x20e1d8827b002a 0x55c48081f51315 0xcb403a813f023e)) (q (w 0x18640418989067e 0x1d619f827b027e 0x1d94109845f1411 0x1d4330832703c6) (w 0x16b445f85a910d6 0x25f44bc824f050a 0x2bd2041c115002e 0xda41c28a0f08be)))) (q (q (q (w 0x894226808316ea 0x1d44b98015002e 0x282427240839306 0x16b43b288bf08be) (w 0x4643d7832703c6 0x25f41278015069a 0x58e4bc8075002e 0x20c0b1811b0cc1)) (q (w 0x177c47d4083827e 0xf9c236842111a6 0xbf43f485a700fa 0x4541428b490776) (w 0x2d1c1278013044a 0x5c4be80bf03f6 0x2a44dd407d91f2 0x4640f1831f11d6))) (q (q (w 0x5433087d106d6 0x46c09f811d12fe 0x5409f807d05da 0x2fc0fd89791306) (w 0x25f419f897f0106 0x1f8203ec8f9002e 0x2fe03a8083860e 0x7d600a845107a1)) (q (w 0x266a03ec33f00fa 0x58c3308213818e 0x58e03e813f12fe 0x78c3d883270281) (w 0x262c17082d70232 0x22841c38b75054e 0x2fc207875902ae 0x58c0658849067e)))))) (q (q (q (q (q (w 0x1d403e8015027e 0x5060ca84c0817f 0x1d41538315063a 0x544c182ed12e6) (w 0x55c10987d082af 0x2fc03e813f002a 0x5c1078ac682af 0x5422480f700ea)) (q (w 0x55c0fa813f0196 0x1da03ec07d017e 0x4f43b787310e7e 0x215458481450286) (w 0xbfc35140bf83e6 0x8640cb80bf0d52 0x2434014807b08aa 0x404545825b0f1a))) (q (q (w 0x114402c81a701fe 0xd7c09f80170146 0x1d400a836306ca 0x13e200bc07d0736) (w 0x28cc23885e3070e 0x340098301146a 0xd8c1af8075002e 0x243200bc01500fa)) (q (w 0xc1407f893708c6 0x114403a813f00b2 0x1f4009800d002a 0x11c41d54013802e) (w 0x1d409f8013146a 0x5403e836306be 0x4c437813e8027 0xcf2009c3c100fa)))) (q (q (q (w 0x454359401583e6 0x4c3e040178d2a 0x1f6493876880eb 0x2fe0c589010509) (w 0x2192065c36d0c41 0x1b7c390877f0092 0x4c3dd40f78026 0x1aea0abca2f027f)) (q (w 0x1a2a0b1c69d022a 0x4c2a5418b821e 0x4c4cc89e483eb 0xc843268432841f) (w 0x1e7a10cc5a308be 0x23a44c342258026 0x2dc107425b8026 0x5142c081be84f7))) (q (q (w 0x2fbc05f41bf8026 0xa14122879f0f1a 0x2fe00985310b62 0x2fc08f8c3911d1) (w 0x4c29885b1050a 0xa860fa86c2817f 0x7d4152c1e30d09 0x14c42d888e90506)) (q (w 0x41461e811b0026 0x83c05882a1017e 0x7d436f40bf882e 0x29a205fc417017e) (w 0x43c33442d7916e 0x2fa170c11105bf 0x29f205fc41704f6 0x1e1c13dcacb0592))))) (q (q (q (q (w 0xbbc3ba86f50ee6 0xff461282a1051e 0x16c4448886b0162 0x105c29889e9041e) (w 0x2db451342a18026 0xbb408e8c5085db 0xdb415042ed812e 0x2fc230864d0cc6)) (q (w 0x1f6328807c817f 0x2fe0098417017e 0x1ada150c0b1041d 0xa842d8886b04f6) (w 0x1d2420b853113d2 0x4c3a586ed0e6e 0x51c595427b8ea6 0xbb423d847f0d62))) (q (q (w 0x30042678513055a 0x14b453e84950172 0x27ac360820f0a5e 0x86435e86ad0d6a) (w 0x105c15080bf04f6 0x27a443585310b62 0x2e600988451266 0x1bcc56582c90bd1)) (q (w 0x184a176c7710e7e 0x14fc156860908ba 0x12543c8878f14fa 0x11b420b89eb05da) (w 0x144c28885a3099e 0x105c297852d098e 0x14c42d884a909d2 0x211449989e910d6)))) (q (q (q (w 0x291451942ed8026 0x9ea17ec0131436 0x2e605c80bf05da 0xa0c0b081691345) (w 0x78c1ab83f9056a 0x1e0c371811b0d12 0x14b417e80b7099e 0x10bc218820f0a5e)) (q (w 0x1bdc3a1877b0d8e 0x174c31180b90efa 0xa842d8889110d6 0x14c44f487b90f82) (w 0x4c05f827b082e 0x16e415682f28173 0x144c2d1812b0ece 0xa641a984c7099e))) (q (q (w 0x27ac53e852f0a5a 0x1ee42d8886b0ba6 0x12a420b853113d2 0x1d1c37887630e76) (w 0x2e405f876d0026 0x2fe01280fe8173 0x2e20b4c10b0315 0xbbc4e340b9888a)) (q (w 0x83e24a83f88317 0x9ee36981110cf1 0x11c4098847310b5 0xad612c86a0855b) (w 0x1dd2176c45f165d 0x32e3a588b70196 0xbce4eb820b14e5 0x198c17ec4550315)))))))) (q (q (q (q (q (q (w 0x193c1b682ff918e 0x1c9c39981db0c42 0x2dbc0248b3a83b7 0xffc612852f0152) (w 0x76414385a910d6 0x84c334431d8026 0x7ca109c115022e 0x84c3458c5b1336)) (q (w 0x45435541f381c2 0x96a109c1690d1a 0x87413f431f987a 0x8764408155169e) (w 0x82c10e831d015d 0x76c5b6831f04b6 0x87622584170172 0x31144eb8c071729))) (q (q (w 0x874230825b0416 0x87620b80b903b6 0x76c10e81f30425 0x30920edc4170172) (w 0x1b7a10ec0130ca2 0xc76009810b0a96 0x1884491850712ed 0x1b0c17789e916c2)) (q (w 0xc76009831d0d6e 0x1ccc0c588db124d 0xc7c5b843278e4e 0xc7c0f9831c863f) (w 0x11541938c110896 0xe8c1d6864d07d2 0x76e05c841703b6 0x7ce0098a1f0e21)))) (q (q (q (w 0x73433a8b9f01e1 0x14c43cf85770abe 0x7cc61e86cf015a 0x5c00986b30e4e) (w 0x2e4219831b0646 0xc6e1d18a1083e7 0x2e439a844b03e5 0x2db40ed82190636)) (q (w 0x10cc19083170282 0x76c5b682190636 0x76e08a869c8283 0x50403ec41700f9) (w 0x76c2bc41f38026 0xc8418b8887015e 0x7cc10c831b0866 0x2e40a0872b0d76))) (q (q (w 0x8ca057c01316da 0x2904369414183d6 0x20bc4a441db8d6e 0x10c45e282d683d7) (w 0x18841b681f3885e 0x105c39787270e66 0xc5e05e887a8433 0x1bd43b985ff0f0d)) (q (w 0xb2410e86210e82 0xdb420b84711596 0x105c10e431d8026 0x54437c8588863f) (w 0x1dd2190cacb14e2 0xc7c19083238c42 0x111416b836d063a 0xb5e218842f082e))))) (q (q (q (q (w 0x7ce238831d03e5 0x7cc16b8b2f1595 0xdb420b831f0646 0xb5e21781f30cc6) (w 0xb5c4eb85a501f5 0x2e4057821903e6 0x86606a818283e7 0x12c216bc1e10301)) (q (w 0x249a18ec74f15ca 0xdb45b841eb83d6 0x1f6009807c863f 0x188439941f383e6) (w 0x1624190c4170e4e 0x1184326866306da 0xc8e05c80af03e6 0x14b437a86050f0d))) (q (q (w 0x1884164815d0a5e 0x2644565813910d6 0x9dc06589e9043a 0x198c1b6841704ea) (w 0x32e00984610c9a 0x1d4c5728b7b0e99 0x18840ec80f6843b 0xf43e08623043a)) (q (w 0x2d5420b832305e6 0x198c1b683210196 0x2e40f984610c9a 0x1f603e8013015e) (w 0x32e105821901f5 0x17fa07bc41703e9 0x1cd4392872d0dd2 0x2b2c16484170026)))) (q (q (q (w 0x2e605c80af0e5e 0x9cc06584fb16e1 0xc5c2c480d5122e 0x10c45d1894d0896) (w 0x2e403e8191015e 0xab417682c48197 0x1244c640d588be 0x7ce3a986e31812)) (q (w 0x240405f807b0281 0x2f605e80a301fa 0x169c0a0c24d0505 0x86600981d90f82) (w 0x1c4c373871b14f9 0x2b2c16484170432 0x169c4f4886b007a 0x4c05780cb0f82))) (q (q (w 0x27ec425803d03e6 0x4c03e80cb01aa 0x21142a1844b017a 0x2e8c00980af0172) (w 0x30462240bd80fa 0x1f405780bd1396 0x4c31c407d8172 0x2e627a86be815f)) (q (w 0x1b7a05ec0130779 0xc6c1c740cb9702 0x1d4a06ac07d141e 0x2f141fd41f396be) (w 0x23b4121421d9596 0x3ba156c1551606 0x4c07940ef8026 0xb1600983c481e7)))))) (q (q (q (q (w 0x3d2078c01301e1 0x4c20040f58026 0xbce00983fc85db 0xf2a18bc0130791) (w 0x4c1e3431b8026 0xc8e00984028643 0xce2193c013066d 0x4c19a432d8026)) (q (w 0xcde009833a866b 0x1fe219cc0130f7d 0x4c3d4433b8026 0xcfe00989b6867b) (w 0x27fa1acc0131399 0x4c506435f8026 0xdae009837a86c7 0x17721bdc0130fed))) (q (q (w 0x4c29843838026 0xe6e0098844871f 0x1ee21d5c01313d1 0x4c4fd43bb8026) (w 0x99e0098266877b 0x6321e0c01313e9 0x4c529418d8026 0xf1e0098610878b)) (q (w 0x249201ec0130079 0x4c33843c98026 0xf4600989f28797 0x15d213ec01304f9) (w 0x4c3ea43e78026 0xfc6009865e87db 0x166a1f9c01317d1 0x4c4da43fb8026)))) (q (q (q (w 0x10060098c1287fb 0x158a168c01305a1 0x4c2cf44038026 0x1056009863c880f) (w 0xffa20fc0130af1 0x4c59243ff8026 0x109e0098a2c8843 0x204a219c01310c9)) (q (w 0x4c50c44378026 0x10ee00988888873 0x2b8221ec01313a9 0x4c619443f8026) (w 0x110e00986288883 0x30ba224c0131891 0x4c3e1444b8026 0x11c6009881088cf))) (q (q (w 0x1e02239c0130c55 0x4c3f3447f8026 0x126e00989e68913 0xc8a009c01311fd) (w 0x255406a449d8152 0x12ee0e3803c81ab 0x1b32268ca03062d 0xc6a192cad3064a)) (w 0xdd40ed44d590ba 0x1d720edc7450e8e 0x21ac2ef086a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425616602537183590800834566),(6,1753174),(9,10551893420373096783894),(10,10470162465),(11,102265050841121),(15,1040418382992457758),(30,1425454),(47,1914089222441812010),(50,1058466322915647630),(56,113811266068650),(57,129207784546474),(58,413),(59,247607957310063223078939590662),(62,1094496220117393614),(65,1094503916833038551),(74,118477903405421912725274630),(81,12215115830),(82,981834202763419673),(83,126458401571015),(87,66524144853024),(89,117570471193471488694116358),(92,15369207841),(94,50583642456090),(95,94018982895770),(101,8634058098081557733406),(106,69521647338553068435914952),(110,6863017556719449718934),(115,1040432130981044275),(117,129204428857489),(119,1288047087694594070),(120,1288047087694594062),(121,1288047087694561294),(122,1288046537603203086),(123,1810539),(125,133603280773303),(132,86871888756769),(137,108206535633400155970789474),(141,10671595665),(149,14905419600110310195234),(159,347),(160,175929981067312),(164,14462490573459618586630),(165,10847144907794660253702),(166,10847144912192706764806),(171,481935743771074586),(172,126455515504777),(177,119857237147681),(180,10469253151),(189,8966135536155247419546),(192,30225285546890752019488808),(193,102816284008602),(194,842269349196808334),(197,1630361895557619791),(198,114860719424482289627127837),(207,1026919682966642856),(209,1067478468093370536),(211,15772278959),(213,1941645),(214,13577857559734986276943),(220,11142099159290017587238),(223,463901001343385614),(226,792729752825872427),(231,14315123789751940145186),(237,856720401538786439463030382670),(244,133605428519125),(245,58830046486560),(249,133054732345422),(250,876636),(252,11437247068317056942099),(255,1035945570160394329),(256,282280554095039643588122443794),(257,34456821090472030252523526),(263,1657391190238683153),(264,8929264587446643253417),(265,10604478497),(268,8120623151),(270,73148535509389344589406365),(271,8966135553749580988598),(274,393248),(276,16443408573),(284,119310837670039),(301,1490976),(307,32438948806682),(311,1094478076094898330),(317,927828394321231905),(318,517972787932479526),(325,14698143889),(333,1657384043480326221),(336,1094425293093298205),(338,128652524994609),(342,69822218379288214656778266),(346,15368921145),(347,15052930516600733884422),(348,12027736546106405347334),(354,1540279456911474758),(360,7181451306),(363,30225285546892401421156395),(366,113813010899089),(367,79167052046352),(368,9663946783),(369,6494010606653822582924),(370,1094502817254269082),(371,102260554784826),(373,2028466291749516073564784185065478),(374,1558296054712582170),(376,1486237360290627659),(377,1558296054712647754),(378,8412701705241391390923),(382,1630427866859266127),(383,124830556947708862035353679),(395,1540279456911376406),(396,127008761110703),(397,1540278906820018198),(398,13356496664934795034666),(399,972895729227120723),(400,1540279456911474710),(401,1558295504352788506),(402,117659959279639),(403,1504246261309063182),(406,1504246261309030414),(407,788217906391629969),(409,896331460222980056011221336171),(410,1504246261309063238),(411,1504245711217672206),(412,17594266599438),(413,14508844000472858901004302),(414,2066251526631850164238),(415,66528171720760),(418,927828394320977935),(428,10551803340134145040406),(429,927808049665204302),(430,129206509232294),(431,30790016974870),(432,1020159310901284993233670651938),(433,544983387359035417),(437,522467590057451549),(445,66528238829624),(446,12470404365078758055954),(447,12470512451469814947858),(448,12470512453668838203410),(449,950380),(455,432),(461,420),(466,133605831123122),(468,1026942225773961431),(469,416),(471,1089998118585032911),(473,1035930730847658126),(476,1089991520709894331),(477,428),(478,424),(479,1089991520709853338),(480,17594266632214),(482,1504253408134668358),(483,827009236169709322316370542671),(484,3959832618),(485,12765561280206010277917),(488,7181500496),(498,972895731106586825),(499,63779392733266),(502,66528238952536),(504,7785513052),(505,8121114716),(507,932341340804661275),(508,202317119479825),(509,3959832602),(510,66524144861216),(511,15385679030045926711322),(512,58829174079505),(513,114860718492224522377584666),(515,58827831918639),(518,990912328639266973),(521,986403777450582091),(522,7181303856),(527,385056),(528,26391433527334),(531,100066161590302),(534,1026942225773822109),(537,463901001410535438),(538,6774904233079173723743311811403790),(539,3288653839),(540,3959767066),(541,355801964828868625),(542,409860004838113311),(543,63225878470682),(544,66527366414392),(545,57179906629649),(548,846820508149126327687409426454),(549,708167595791243854139286085654),(556,194620672491619),(557,194621209362531),(558,194621209395299),(560,15705358563),(561,16242229475),(562,16242262243),(563,66527433523256),(568,188030850195478),(569,30789479956497),(575,846824135369716858559388114966),(576,13208332681419566997542),(577,11437373169657520111647),(580,66527366348848),(589,409860003831472150),(590,1558330689328922698),(593,297137347494716228791800496162),(594,128108541313191),(595,15638003880),(603,29058596896),(605,96768432914478),(616,1932092624492609558),(617,10551929453568162258970),(618,1292580927314640918),(620,15906472108),(621,1094498968896454834),(636,1058466323251216591),(642,8966144558749409992854),(650,13724918087124272185396),(651,1094498966547349654),(652,16443408564),(665,1751936541212688390),(667,1769950939722170374),(668,14315123789751604543522),(669,1823994135250616326),(670,1842008533760098310),(671,15089887040847405711394),(673,3449143),(675,3514655),(676,3547451),(678,2434178864865653283477311055216692),(679,12322888959833724805134),(680,1657381842778980369),(682,3383583),(684,2547999),(686,1094477526137757862),(687,3547423),(688,14499591230488700059682),(690,487301631484064890391735115939970007236679),(691,3187043),(692,113811198918822),(693,3186983),(694,14351864157160289329175),(697,3187015),(699,355801964828901393),(701,216198623455920160),(702,2973999),(705,3547439),(706,968374535870169230),(708,103366643802269),(710,3383607),(711,128649974456375),(712,16624574905800796888285198),(713,31435871654542306642878486),(714,2810167),(715,1040450275608510671),(716,55617339620463924637597727),(718,21475295279),(720,15791237168294516752410),(722,16443482301),(728,3547457),(729,15839617250),(730,355810211233259542),(734,14942313105852063088706),(735,15052993570294320398402),(736,3318109),(737,1842027226665984034),(738,130873009199320292917641263),(741,133056746512539),(745,3514703),(747,247613398288011824690650169360),(748,396364600662482975),(755,87421510336545),(756,32946327961798488759795746),(757,8523413685532976595112),(759,8486331036855090684078),(760,2842911),(762,3514715),(764,247616118703174372530829410332),(765,122408203798455938494070850),(768,120410483581087),(769,27506272499040244306853919),(770,36574323072387726801436706),(773,1950125162796302374),(774,549957784193497929607120731413282958934050),(775,10551893412126692425745),(777,1612355193965133894),(779,127558851551271),(780,120960977592479),(781,8670996659618042208458),(782,3481963),(784,481935743771099215),(786,6368958896100904042723409526079528),(791,216198623455870990),(793,3449203),(801,3547447),(809,111829881547431942942285874),(814,297140974715023048830978760738),(817,133605831114962),(818,4243215057748501389391),(819,87971601694747),(882,129207784677578),(893,262473513392659557448776220706),(895,8412701704141611344079),(896,86441553765684210439553055),(898,129207382007967),(965,1094495120471548102),(966,11678122033),(968,196819561537571),(969,8523422700980246069390),(970,113813011112078),(973,2629919),(976,19260637216),(977,10551947470165694996502),(981,3449209),(982,129207784399023),(984,1094503917638443206),(986,1693419988130259032),(987,8486484160886587252763),(995,1693419988130127897),(996,120410617757883),(999,3481959),(1000,117112015798416),(1005,2028456387322359838346025126608914),(1006,87421711728782),(1007,1040456873416392902),(1008,1094495670428688586),(1009,8412692695292820635790),(1013,111611168940177),(1014,1035945575932575886),(1015,1058448728514674830),(1016,1094477526137757846),(1018,175925618925600),(1021,100066027577372),(1022,101167352135703),(1023,10551947470165694996494),(1024,120960977592518),(1026,1040440377856114857),(1027,11142315338119512449038),(1028,113812742217870),(1030,1396182408629731366),(1031,120407261962385),(1035,3023207),(1039,129758144102575),(1040,265738769112760346),(1041,247615514129579597174357114886),(1042,1044962122311065775),(1043,932341340871843994),(1044,123615100291544634567647238),(1045,113811198918825),(1046,3481935),(1050,3383643),(1051,3416379),(1052,2580767),(1053,990912325283471517),(1054,14698537119),(1056,1026942225773895887),(1057,1040449725382910154),(1059,12617969311018801094687),(1061,3481903),(1063,125358554357967),(1068,94909679945352030904270907),(1069,8560329705972183711912),(1071,3383639),(1072,1292563332980850710),(1073,108202661326189092844003375),(1075,117269494108169190139822114),(1076,1040432131183337622),(1077,3416445),(1078,113810192195741),(1079,113812004143263),(1080,932341891634380959),(1081,4464639043075850993704),(1082,14315123807345938333762),(1083,6899915550115629490349),(1084,120960977592474),(1085,96218006151322),(1086,133606032556210),(1088,12617998514),(1089,96217939001494),(1090,102816082550934),(1091,1062978718233223343),(1093,1094504467595583658),(1096,3416411),(1097,1094503917571162290),(1099,2744607),(1101,13960339654),(1105,1044962120432017583),(1106,1040432130981970062),(1107,7896143326083057901743),(1109,1612355193964904486),(1113,8633787858466026315806),(1114,8929278060856559296542),(1116,102816149790879),(1117,788225053955334286),(1118,8486340030308973068315),(1119,3481969),(1121,129206173802669),(1122,15906513068),(1123,3383659),(1125,481935191867514909),(1126,8929260079450915717270),(1128,792727553399988360),(1137,102816753819802),(1140,1491001),(1143,247613398103517356855681761286),(1144,247607957051759260403119570950),(1145,2170465435547780508135207559380998),(1146,86869271273502),(1147,3416435),(1149,1666398390298755122),(1150,12322906976431257542726),(1152,466999),(1153,129204361674911),(1154,711635265403674654),(1156,13208332681418425950255),(1157,1360178899908419598),(1158,15772434587),(1159,15772434575),(1161,101167351095319),(1162,13651108582383788974135),(1165,824254950418817166),(1166,8375664084311025746090),(1167,96218677321870),(1168,1414193508872806426),(1169,3416427),(1171,25502244956),(1173,1035946125889749142),(1174,118211393167510),(1175,1094495120404332698),(1177,3449191),(1179,1040449725315760270),(1181,13960339611),(1182,87421711761550),(1183,129207314825421),(1184,96768768606367),(1187,968388282987135177),(1188,21475221536),(1189,99517681959056),(1190,125358889951436),(1193,936862533759131790),(1194,125359158419656),(1196,13872496542762007986201),(1197,13872496542212252172313),(1199,927840490828922958),(1200,120960977600719),(1202,100065222270992),(1204,2028466290842674116885172300431366),(1205,990879889623326868),(1206,1914089222441615402),(1207,126456253759655),(1210,824256049930616982),(1213,129758144454826),(1216,1094477526070509718),(1218,1094477526070542490),(1222,166029410222094),(1223,96768768688283),(1226,127008761389254),(1229,10671571089),(1232,1094495120471548054),(1234,1094498968963555482),(1236,66498742218954119836770444),(1237,6715398548333900587023),(1238,93468153200689),(1239,10551929440923711389721),(1240,1094498968359362743),(1244,1089973376687325334),(1245,8117522243524672831628),(1247,8966176092744169619654),(1248,127007620407462),(1249,14765744338),(1250,134702725243058),(1251,199018786078794),(1252,7674741838959682371724),(1255,8412692696942356586638),(1256,1526756559844163590),(1259,1099011914909311159),(1260,202317321011280),(1262,134156727762995),(1264,1094503914618151066),(1265,126455716888743),(1269,21475827753),(1271,11437373169657520209951),(1275,113810125045910),(1280,87421510402081),(1281,3514711),(1282,792372905794208177751364730894),(1283,145657470096019569166547312004427082432546),(1285,990912325283471514),(1287,8486475169637500305608),(1290,1950088878576943126),(1293,8966176092744169717970),(1297,1094495670428688589),(1298,203417369329699),(1303,12765628834750780792858),(1305,1094503917571113162),(1307,8006855317920656318642),(1308,2028466291749552967052931537059858),(1309,16617195854582279560451134474103775238),(1310,12618090910408166268998),(1312,1558295504352436253),(1315,6863008500583537827867),(1318,8412701699742960402574),(1319,1666456668710273139),(1320,1094504467595583690),(1323,129207382007965),(1325,1914087023150121030),(1328,120960977551517),(1329,133605428519127),(1331,1630361895557636173),(1333,1094495120404332701),(1335,129207784669403),(1338,1089973926376063130),(1339,66498483964537087903039633),(1340,226503153811488),(1342,940931148387020655640126701602),(1343,127005875372207),(1344,202317119479885),(1345,134706080940236),(1347,8486479672687237652682),(1349,87971601817742),(1353,208915330392156),(1354,10551929453568162258958),(1355,282280554205729115229634494482),(1356,8929210537654111912079),(1358,129206576603278),(1360,1058460275534569670),(1361,113812742340767),(1362,118211460325577),(1363,810742502202261534),(1366,1067478470241165512),(1368,120410416423054),(1369,12618090910408166268950),(1370,13893157009),(1371,129758144315567),(1372,103366643802266),(1373,36574027906474746008993826),(1374,29058531360),(1375,1094503917571096746),(1377,1058448728716075162),(1378,175929981050912),(1380,122407096840658888262115334),(1381,125359158263965),(1382,102816485294234),(1384,1094503917571219669),(1385,117659958239255),(1386,113813011087535),(1388,1035927981598785678),(1389,1058472368484507790),(1390,12214255646),(1393,1040428282691272873),(1394,128656685768782),(1395,1067482319471370445),(1397,25503178868),(1400,103915862761628),(1402,1094498968359354550),(1404,96218408771726),(1405,1094498968963571890),(1406,1089973926376104090),(1408,968374536943952026),(1409,1040432681274695830),(1413,1040455772025569454),(1414,175925081907217),(1416,15906611372),(1418,1040450824424702118),(1419,1040455773166624934),(1421,8929260061856581927062),(1422,166029410254886),(1424,129206173646957),(1425,1878064824006098994),(1427,11437499272096421175334),(1428,125908511481958),(1430,1044962121573064870),(1432,1067464173972308110),(1433,1040455773099507878),(1434,1693419988063158328),(1435,202325776760880),(1436,1040450275608436886),(1440,601709891971126388097375912136),(1441,58830449508426),(1442,1414162722278776874),(1445,1094503917571063974),(1446,1094503917638443174),(1447,102816284008621),(1448,133605361377451),(1449,121510666354899),(1451,8486430102296889712670),(1452,968376736504078478),(1458,103366643679391),(1459,8486321992267675230262),(1461,1058470170803527855),(1463,128653464543262),(1464,972895731106365598),(1465,102816149790865),(1466,125358554357905),(1467,14021182887209833275440),(1468,1657391190574424112),(1469,1657391190574424111),(1470,481935193277063182),(1471,62266653421680964301078556),(1473,648584872768233488),(1474,990912328639144093),(1475,13355929156955920621615),(1476,1094503917571219657),(1477,8523233530552564129959),(1478,11812593830),(1479,1058472916629209118),(1480,113261912113209),(1482,133605830852786),(1483,837769590141607959),(1484,73450914556265487358607560),(1485,13208386729564038815782),(1486,18112901908010467452966108524538298402),(1488,224308023345251),(1490,11812593819),(1491,127008760987814),(1492,96218006151325),(1494,96217938968721),(1495,1067482319471222954),(1497,128658296356969),(1498,98967590600824),(1499,1058472370632253582),(1501,13355924648408021327914),(1503,1094498966815842487),(1504,13651113095330339184727),(1505,711635267551420446),(1506,1026942225639727261),(1510,124806650757288),(1511,8412557571359201657000),(1513,119857237393501),(1514,1693419988130259000),(1515,1099011914909573335),(1516,990912328102273181),(1517,129207314825403),(1518,1878064824006230066),(1519,129207784317098),(1520,711647909250457630),(1521,1396214294466838550),(1522,1040432681274720431),(1523,13960339627),(1526,108203104088588605979025455),(1528,11437499272096421175318),(1531,27985281116),(1532,13873005512194010202168),(1534,117651435413527),(1535,8633913996085943459883),(1538,1414162721943052317),(1540,1035927977906790439),(1541,747786514375139103323181146126),(1542,7600896314764337471503),(1543,126454441230369),(1544,1099011913835569335),(1550,65976536391703),(1551,810742502202146832),(1555,911160442019496553499058372642),(1556,129207784661167),(1560,1040450275608486038),(1562,8744531398045702766732),(1564,968374535937319057),(1566,118209782218911),(1567,100953792367916138611007535),(1568,117660227149882),(1569,981886983817895994),(1571,8486484108109022879815),(1573,12322888959833657188366),(1574,1040455771018879144),(1575,123314898239734150616121410),(1581,102814739316764),(1584,96218677207089),(1585,15772434607),(1587,119854888337465),(1588,2312442299146564760276648040136722),(1589,126458200187035),(1591,856725236946700783730016108570),(1594,113254932422687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87226bc04101e5 0xaa4196421d8852 0x73453f803c89eb 0x3c2281c2871292) (w 0x160c502451b8156 0x157c1c745298b62 0xd8229ac0f50a63 0xd861c780750b62)) (q (w 0x37a2a0c86b0755 0x6ae26c81ab0352 0x1b122a2c5b1071d 0x46434381150236) (w 0x152e353810f0dc2 0x8922b1c191123d 0x5fc1334571839a 0x15e644883228aeb))) (q (q (w 0x4e22c0c19115b1 0x161e0c78185123e 0x71a248c1550921 0xdd405e458b95e2) (w 0x167e1a683348b37 0xc8a2d1c3750645 0x6f401e45af8be2 0x16e617485a28b6f)) (q (w 0x1ffa2ddc19b04c9 0x29e22e3c0b70b5e 0x10cc38845c980ea 0x9922e7cc0b0e62) (w 0xdd418d45d19072 0x11ce08c84728bb7 0x188a2eec6330735 0x11ea2efc4e700ea)))) (q (q (q (w 0x78c27245e3855e 0xa8620e82a08bcb 0x22ea1ffc41d07fd 0x43c4d74187830e) (w 0x17fe50183ba8be3 0xcda308cae50705 0xf0e2e980f50786 0xc9a30fc1d90b91)) (q (w 0x2c8c1d54435886a 0x106451d83228c4f 0xacc15588910836 0xbbc30183ab0c42) (w 0x11bc23483e68557 0x49409484b48c53 0x18a414682aa8c57 0x248c31583750c06))) (q (q (w 0x3d2155c2ef0756 0xcc418d46038092 0xe3a198c32301ea 0x25b41de44b7896e) (w 0x18ae2188a768c53 0xef2316c7d11375 0x13241c146318c3a 0x13d627a848e8c6b)) (q (w 0xcf231bc15b0385 0x174c1dd433d864a 0x18a617786288c73 0xdd431ec2ef0645) (w 0x1b4c36b86df0dc2 0x19162a0852e8c83 0x994003817d11e1 0xeec2a383c101e2))))) (q (q (q (q (w 0x16fa323c3ab106e 0x8921a7c353069e 0x14241b54117822e 0xac426883ba86d7) (w 0x19260f1822489a3 0xcf21f8c50907e1 0x208c162433d91d2 0x193622b83e68c97)) (q (w 0x1b0a328c16d1719 0x18c425a4655883a 0x18c61268734896b 0xe3a32bc10b0d8d) (w 0x7ec1334659942a 0xc5c2ca8bf084cf 0xe022cac3e3010a 0x196e18b831b072a))) (q (q (w 0x1914295839d0a29 0x98a28ac0750c9e 0x2cc433465f81da 0x1dc32f83c106be) (w 0x131232fc38f0a92 0x186a330c3050326 0x1fc24d43018602 0x164e24a85928c37)) (q (w 0xcea338c049066d 0x194c3a2433b807e 0x1d1c3a8874f0e9a 0x1a065b784e28ca7) (w 0x19c2343c2b10bb5 0xf2338c013112e 0xc14232469b883e 0xeaa35ccb17126e)))) (q (q (q (w 0x1b8436e88b517ba 0xce01982e28d77 0x30e2171c5310ffd 0xd5c19646c5823e) (w 0x59c47181388d97 0x1bbe17489c68db7 0x1bc616582cf09c1 0x1be601488a518d5)) (q (w 0xc561a583150691 0x1c0e1e0891307f5 0xb12242c4850949 0x151414144a586da) (w 0x1c1e3e783bc8a8b 0x59c07d822104b9 0x6a4445861084bb 0x1c2628380fb0312))) (q (q (w 0x82c38489c512bd 0x15f418e470982a6 0x42c0f5457d963a 0x31c3a386d3083a) (w 0x5dc13981eb819a 0x15f63a78b7f0afa 0x9dc13981eb0d6d 0x1d3c07d857d0312)) (q (w 0x82c4eb845508be 0x55401e81530276 0x318401e41898e12 0x15542d38949050e) (w 0x1adc369810b01de 0x9cc05480c1018e 0x9ea0f5c07b0416 0x41401288d101fe)))))) (q (q (q (q (q (w 0x1c2663a86d28afb 0x278c0ec857d0af5 0x9a40c7803d02b2 0x8fc09d81eb02ee) (w 0x22040c4820b04ba 0x2b243a341898416 0x1b4c04d80ef16a2 0x97603d86ed0e6e)) (q (w 0x25c3a283e3062d 0x534154856f04ba 0x11e4402855510be 0x11842d3862f0012) (w 0x2efc4a481d90af6 0x19440ca857d007a 0x5b40b986990ea6 0x9a40d0895f02ba))) (q (q (w 0x220411081eb02ee 0x6244c0855d00f6 0x12da0a6c20b0456 0x26a0b9c55d048a) (w 0x118449b81730bce 0x654012802d177e 0x5ce07d855d04d2 0x3bc62d83ff0dad)) (q (w 0x1fd42d385a90aaa 0x31c03d80a9019a 0x9cc01181cb007a 0x84c2ae82450416) (w 0x5cc13980c1018e 0x76401e41738416 0x62614381cd174a 0xffc2d441eb8b4e)))) (q (q (q (w 0x9a65d2803c84bb 0x316c36b825d0311 0x84c0f5855501de 0x31c06080a90416) (w 0x26c20c4c07b019a 0xd2c3f6846107a6 0x5ec23b813883d7 0x7ac0a9848709fe)) (q (w 0x684012802d0696 0x5cc0c4898513c2 0x21f20a9c0fb0416 0x26140d086db179a) (w 0x5ce11081670416 0x121c5e68b4f12dd 0xac011834b177e 0x8fc0b3822102e6))) (q (q (w 0x82c07d81530486 0x5cc137414d829a 0x54e105823f0486 0x1a920b3c2b10949) (w 0x11d40d14173821e 0x6261c4809a82f7 0xca0d0c1210c55 0x49437d4033825a)) (q (w 0x7ae12785948347 0x161a121c0230df1 0x14c1a3425d818e 0x33454c405386ca) (w 0x97602b825c84df 0x60a1ffc8710079 0x24143664183819a 0x11de21b848288eb))))) (q (q (q (q (w 0x12963ca8aad068d 0xdea2aec2e90b3d 0x311c3aa457b8a0e 0x23ea21ac435065a) (w 0xb6c242457d86ea 0x121631c8c4a85b7 0x1c6221ac6390869 0x37a2c3c69d00fe)) (q (w 0x1cd2067c0cf003a 0xdea06fc69504b2 0x2dc393437b849e 0x18f22cac6d30e8e) (w 0x5944ba459f816e 0x186e30d86988b53 0x80a315c53101e1 0x11d4371462f842a))) (q (q (w 0x18c631887108c7b 0x194636e8bd50dc5 0xa1230dc61b0e4d 0x186c38a46db849a) (w 0x19b230dc6d30e8e 0x33c06c46f983c6 0x36615882c4819f 0x5ee25e817b0989)) (q (w 0x12f638f80910db9 0x29aa262c36d0641 0xec19b46fb860e 0x2de440b86128e17) (w 0x1c3e3c682248e1b 0x1c5e13081990345 0x1ca634682590dc5 0x1cbe122823f012e)))) (q (q (q (w 0x2a9a3a4c0970d19 0x9d45b981e503ce 0x1d2e18985f884eb 0x84c2c482750425) (w 0x162637c822484eb 0x1d4622a8a5b0779 0x1bdc3a18b9d0f0d 0x11ac24a8499092e)) (q (w 0xc9a235c4e709ca 0x115c309449985de 0x5fc3a747598562 0xf0e2a383c28e9f) (w 0x15da3adc17f0871 0x291c38c45778222 0x1b845ab85da8ebf 0x1f1c34e45db8dae))) (q (q (w 0x196a370c7550eda 0xf0c2bc42b38566 0x12417783ab0776 0x15e61ab85e48787) (w 0x1da43aa87590ecd 0x2f0c37145e58eda 0x15962b2847a8cb7 0x1a2a3aac1150d51)) (q (w 0x6e429c476584b2 0x6e61238249039e 0x12ba0fcc08b03f1 0x146a185c30b0622) (w 0x8b414143118a62 0x1d420384210b4e 0x2d9c390422d82fe 0x108649d89f6880f))))))) (q (q (q (q (q (q (w 0xe6c256893310c5 0xac431c8337037e 0x146e2ff831a837f 0x1da65688b89054d) (w 0x26a23b5c22701b5 0x2dc191476f8062 0x7bc2ee84f68ee3 0x1de60eb8abc8eeb)) (q (w 0x1d8c3bb8bc10ead 0x1a22234c46f08d2 0x19422bec67d0afa 0x43c371475791ea) (w 0x9142e447778d52 0x1de63bc838e8eff 0x1e8a3c0ca030641 0x45a3c2c2850f36))) (q (q (w 0xc1455b478f83c6 0xece02d83b28f2b 0xbe401a8be7005d 0x1aaa017c04f1276) (w 0x1054361403582d2 0x7340ec84ba82d3 0x1e6607f82128f2f 0x1b1c3b2c7650505)) (q (w 0x8d404680768f37 0x1acc355813b101a 0x2e945b9887b171a 0x7840ef803d0cd6) (w 0xa0c0e681d903c6 0x12dc2d88643020a 0x1af435887fb071e 0x12ca03bc6c70d6a)))) (q (q (q (w 0x5dc26484e10656 0x1e5c36184951156 0x55402680eb0d82 0x78c5c6866b0276) (w 0x1d431186c7039a 0xef43e783ab1246 0x1dc1c785b10f36 0xe3c2d8876480ef)) (q (w 0x1b1c03b803d03b2 0xcae097894a80ef 0x63c0638acd04b9 0x19ac08487788d7b) (w 0x16c0278059007a 0x1b02361c0770d6e 0x131c24384550e1a 0x1e541ae86610f2e))) (q (q (w 0x1dc35b86c70326 0x94c141435d8552 0x213c0ec8393184e 0x1afc03a85a70c46) (w 0xd3436386b50d5a 0x78c0b446ad868e 0xd341b2866b06ba 0xd2c35686af068e)) (q (w 0x1de03b86b70d86 0x89408280ff0069 0xb4013802b0f2e 0x5d45d3403580ee) (w 0x11dc54a40778916 0x16c42af86430512 0xa0c26e852a82d3 0xd7610a860c82eb))))) (q (q (q (q (w 0x9c223bcbaf097d 0x103c57a8bd70b4a 0xc54153448b8712 0xf961f28a0e862b) (w 0xe141608b290629 0x47c19743158b2e 0xec0e084f4865f 0x4a45dd86f48383)) (q (w 0x18ec28a44dd824a 0xf242e184ed0a2b 0x18742648b450962 0x18d41c78549077a) (w 0x14562e185148b4b 0xa141fd80e30465 0x190c2d8824703e2 0x2dc211460d871e))) (q (q (w 0x17f40fd8921180a 0xe3c2a485c30a2a 0x17f63068645061e 0x1694276854d09c5) (w 0x22fc5a284b10792 0xe3c2a483bd0c3a 0x19141878635073a 0xb4c50343c98992)) (q (w 0x138c124830f0792 0xef445f8283082a 0x18d41ce838f0b62 0x32187c4c90c8a) (w 0xcd41628753075e 0x280c2e984ad09d6 0x1c18b42c589d2 0xbc41be853b065a)))) (q (q (q (w 0x13dc4e383f500de 0xb5424b8783058a 0x1d0c37b85bf059e 0xeec50185d30ef6) (w 0xeac47b83bd0c3a 0x13243228635073a 0x128a162c5e10b9a 0xb1414c8a6708ae)) (q (w 0x19141de861d09be 0x4ac26485150b86 0x1dec0f086f703be 0x1b8c43887528533) (w 0xa641e885fd069e 0x13a40fd892108ca 0x170c28a803d02ee 0xc3c0e681d90b4a))) (q (q (w 0x15243bd87430dee 0x191431a839d071e 0xa6639a87870992 0x1b8c03d80a91401) (w 0x1834142823307f6 0x16c414c824703e2 0xa6639a838f0c86 0x12da162c17d10e5)) (q (w 0xdbc31042cf849a 0x92c30f42d58832 0x74c12a85c8861f 0xf04035832283a7) (w 0x1ae1dd85f5016a 0x152c35382590509 0x9563c480750b4e 0xcc61bb80890661)))))) (q (q (q (q (q (w 0xd2a10dc21b10d1 0x85c25b4335805a 0x123a1a7c5c30c6a 0x24721b7c17102ca) (w 0x147425b437d834a 0x2f941be826c875f 0x7021bec1550386 0x201a0e0c5510926)) (q (w 0x14241f643c983b2 0x198a251c6a907eb 0x125425182550ea2 0x210c15483cd0d46) (w 0x25341ee82f71542 0x1a6435483e90d42 0x253417c869885ef 0xf3433142f98d42))) (q (q (w 0x213c17c834307d2 0x11841f486a10d32 0xef43e7811285f3 0xfa43508699109e) (w 0x70c01e41138d52 0x11ac0e681b10947 0x5dc0cd813b0596 0x12d423e8613095e)) (q (w 0x188c3e7861d0aca 0xef4286850b05d2 0x12541f6811300ea 0x1a8c17c825508ae) (w 0x1aa41ee83b10d3e 0x1a94350894d0612 0x265422a89c68227 0xb0435283bd0c3a)))) (q (q (q (w 0x213c089884305d2 0xbdc350869907d2 0xfa43508699109e 0x1aa41fa82548227) (w 0x1fc41e78c108337 0x7bc51b85008363 0x6c434a80b704c6 0x9144748c3d0d1a)) (q (w 0xfb422085490a0e 0x2d0434e844f071e 0x1a841f583dd0336 0x1aa435181130652) (w 0x2aec2de835c8337 0x14b42958419099e 0x142434f86970d1e 0xe6c31980750c9e))) (q (q (w 0x26520b0c49f02c2 0xdb41e684f108aa 0x147c0b0869d127e 0x1d41cd863f0c66) (w 0xf7412a8509067e 0x12a4350894d0612 0x6c6354819b08f2 0x6c44df83cd1435)) (q (w 0x66c1f483eb0d42 0x6c61c488588337 0xef4154882d11f9 0xbf2165c3570fbe) (w 0xb2e1de82cb0c3a 0x2654154870b1391 0x20b430e818b08aa 0xbde01c83bd05de))))) (q (q (q (q (w 0x193c1b682ff04a9 0x1074493862107e2 0xb2c33442f98992 0xfac17c868b05ee) (w 0x1aa41f486a1129a 0x1a94227844d0226 0x142431a42cb8336 0x2534511825505ef)) (q (w 0x1a9422286a90d42 0xb2e165869d0336 0x14442df85c316f1 0xfb41a98623042e) (w 0x13241e8807508ce 0xf7434f86970d1e 0x1a94350894d0612 0x1aa424a819b0226))) (q (q (w 0x1402089c2cb0d46 0x1af20cdc3ad0746 0x174c1e342178d42 0x150c5f142cb8776) (w 0x5140de857f04e6 0x1a9217cc6930d46 0x15e453a84ab157e 0x174c31181bb064e)) (q (w 0xe3c1dd80750b06 0x25c34c835705f2 0x9c02c802500f6 0x76407f80fd0076) (w 0x266c33482170d22 0xd5c16542f9818e 0x31c07c80590d32 0x1a4c1fe86a881f3)))) (q (q (q (w 0x41407c8b5903b2 0x31c4cd866905f2 0x3e608982170d22 0x24f4334878f0d15) (w 0x179c20f803d065e 0x10fc1508254842f 0x32405d869d0d16 0x1a5434982170152)) (q (w 0x10741e5421781f2 0x78c58685a7106a 0x19a41b6869d0d16 0x1b141eb80c90176) (w 0x1a5410b80970b0a 0x175207cc11301f2 0x3f41e381050a52 0x185c3654217812e))) (q (q (w 0x212c4168493037a 0x10cc35183bd0bbe 0x1e341ab82170d26 0x8c33486990d22) (w 0xec025805900ae 0x89207cc11301f2 0xa860f182178222 0x89401e81cd103d)) (q (w 0x139a165c6a5083e 0x17e217cc5210502 0x125424f817502c2 0xd345ba839305f2) (w 0xb2c082810b08a6 0x105c29584c7099a 0x19a42d3863f0c9e 0xa8403a83f3117e)))))))) (q (q (q (q (q (q (q (w 0x1aa417b8509077a 0x1a8434f869704aa 0x58607c868d0226 0xf5409d84fb0479) (w 0x184c24a82a908fa 0x222c25f845d0d46 0x189429f81770c12 0x1a94274869f0d1e)) (q (w 0x2ddc26384cf048a 0xa04474890104a6 0xef43e788bf0d52 0xbf6075803c8597) (w 0xa0c17fc1cd03b2 0x20dc0b086a50596 0x16c44f583ab10d6 0x19a43548695071e))) (q (q (w 0x3e4089868d0222 0xe144ee83fa8597 0x114c34e8b75016e 0x249c28384170362) (w 0x20dc43582cb0c6a 0x1a8408281610756 0x44c34681110cd2 0x1a920d8c69501f2)) (q (w 0x138c62684c908be 0x2e3445f81cd02e2 0x96c28181550b5a 0x5840d882cb8926) (w 0xba43f0869c8613 0x1a9434c89c70316 0x2d345968455118e 0x140c0aa88250b4e)))) (q (q (q (w 0x5840d8830904b6 0xafc4aa807c8613 0x96c0aa88a3165a 0x5840d886a10596) (w 0x1ec4d042cb8612 0xc2638080130d3a 0x1ec0c487a30d39 0xc2434c8c310b2e)) (q (w 0x76414385a70aaa 0x3e434682cb0d22 0x44c0b081b10d2a 0xb2e0d8841e8313) (w 0x19a41b2805512a5 0x1a3411282a1039a 0xb2c01e81b101f2 0x18d42e18c4e8597))) (q (q (w 0x27645408ac506a6 0x1a3c3548495044a 0x1a8c0d8869f0d2e 0x1a6431185a70312) (w 0x992184c0750596 0x27ac41b81df0346 0x107c1d58225158a 0x169c0d8869f0d52)) (q (w 0x20c34e80b700ea 0x1a340b083090d4a 0x1972184c69501f2 0x2ac0698a7d073e) (w 0x1a2c14382850a5a 0x35403e82c90852 0x193c1658309082e 0x62403a85a70aa6))))) (q (q (q (q (w 0x1a540b084e90362 0x1a8434f86970d1e 0x34e07c868d0226 0x21ac4938bdb0d49) (w 0x1ec10980ef0aae 0x44c1c489a10852 0x105c06980f90d1a 0x53418f80bc81ab)) (q (w 0x35434e807d0652 0x105c06980f90226 0x105c1f986a881ab 0x35606a816184aa) (w 0xca4496814d0131 0x1a842148acb00fa 0x60a0c4c0d301f2 0x19c401e8b710416))) (q (q (w 0xaec03d82e90d32 0x26844aa892f0552 0x2b434e878b0712 0x1a34350868b0426) (w 0x44c05480d301f2 0x2b606a81610312 0xf206ac4570315 0x7340ec816196e6)) (q (w 0x62606984150307 0x4140d8c2ff0449 0x5d2165c1890d4a 0x13942738abb04a6) (w 0x1d42d886230c9e 0x1a5c3478509071e 0xe1444983e48613 0xe4c18482550416)))) (q (q (q (w 0xc2447485448613 0xd945ba82ff0d52 0x62435282cb08a6 0x2b406981130d42) (w 0x22fc1d784e28313 0xa1c2a085ad0a56 0x6c435284c90306 0x6241a68453020a)) (q (w 0x1aa408980ad01a6 0x2b41508668815b 0x952056c0f90d1a 0x3e615480d39696) (w 0x952089c4c70c89 0x29434e418395f6 0x29618b831b06ea 0x1a520c4c07f0159))) (q (q (w 0x7dc1314107820e 0x6260c48bfc8363 0x7de160802b15a9 0x195c39187a109a5) (w 0x1b8c06082430ec2 0x73405480c703ee 0x2dac3c341f7931e 0xaa412a846304fa)) (q (w 0x72c56a814d0276 0xca402d802b0766 0x1aa20fbc1f70f06 0x694038410d821a) (w 0x20ac5668271176a 0x21dc5da407183ee 0x7020fbc5a91606 0x3cc2ad88bf105a)))))) (q (q (q (q (q (w 0x8141ab81f700f6 0x1a2408881cd0076 0x3ce02b86e3009a 0x1340e682170d11) (w 0x97437181cb0386 0x219a0e0c77d159a 0x15b411284b703ba 0x57437b877b0e86)) (q (w 0x218426b415d8222 0x7bc3a9811102ba 0x2b3412e86e304e6 0x1a2409d87230efa) (w 0x26140ad816516e6 0x1db20adc0710382 0x3520aec78716fa 0x1e1a06ac3bd0c3a))) (q (q (w 0x1c43a980d50f5a 0x1e0c12a84630eda 0x104c4e340d582b6 0x187427b836d124e) (w 0x1d41de86330c9e 0x30a43c384570736 0x9543c181ef01aa 0xf9a06ac15b08c6)) (q (w 0x187425786210a4e 0x9ca0adc2ef077a 0x6145da40d581aa 0x5960c88acd0ac6) (w 0x9c45da80271185 0x7060b28191159a 0x5c45a680f315f9 0x5940e08ae302a2)))) (q (q (q (w 0x1c43a980d504e6 0x3ce01180718322 0x546344810d0dc5 0x5961c480270f91) (w 0x2a4232831915f9 0x5941dd85470c1e 0x1b8c3a9815101e6 0x596026868900ae)) (q (w 0x2a40b2818f01a9 0x1b8c1dd85470c1e 0x1340a886890ea6 0x307421d416580ae) (w 0x54434487530dc6 0x5943b08057009a 0x1e0c1ce864c82a3 0x11941b984910c42))) (q (q (w 0x624391815304aa 0x3c054853310ea 0x1ec19b860f0552 0xd541a8882d0a8e) (w 0xef41dd843b00d6 0x1bdc3bd874302ba 0x4343c3876d05de 0x1d4c02b86e30076)) (q (w 0x1a22007c15101e6 0x3e02d800f009a 0xd4c273828108cd 0x3ce03a8623093e) (w 0x94c12b85e916ed 0x16fc2e1810d8506 0x600082b282a3 0x19b20aec0490c55))))) (q (q (q (q (w 0x444346416585be 0x16420b2c1650232 0x5c609281270246 0xdd40e0c50907cd) (w 0x77605b82628387 0xc9a0fbc0b50661 0x91c38b42059472 0x103210bc15f03f6)) (q (w 0x102a12ec303085a 0xace18189610dfe 0xacc4aa88411549 0x7ec0db86588567) (w 0x222c12a426784ce 0xb7e1c482548597 0x952103c20704a9 0x13fc12a42098412))) (q (q (w 0xc2627e825485ff 0x95218fc50104a9 0x13a4232433188be 0xd4e1c2825486a3) (w 0xe321aac38704a9 0x13a41c8435d89d2 0x82e105825486e7 0x9521c2c4e90b95)) (q (w 0x13a42314387925e 0xe364d282548713 0x9521c8c66304a9 0x1ec412a43939436) (w 0xe961d28254873f 0x9521d6ca5104a9 0x26fc12a43af8f16 0x87e10f8254878f)))) (q (q (q (w 0x26e21e5c4e91635 0x28cc12a43cd89d2 0xf962748afc87a3 0x9521f3cb9504a9) (w 0x2bd412a43f59732 0x104e5a88254881b 0x95220ac9a104a9 0x136c12a42e585ca)) (q (w 0x10ee55f8254885b 0x9ba222c51704a9 0x13a423f426f89d2 0x113e2828254889b) (w 0x84222fc4e91199 0x13a41dc421189d2 0x1f603e82548773 0x9520f4c1e904a9))) (q (q (w 0x3ec12a44638fc2 0x7ce27481f281f7 0x952232c98504a9 0x13a4320446b969a) (w 0x5360a6825488fb 0x95223fc4e90ca5 0x13a435d415382a6 0x12b627486b88923)) (q (w 0x9521dfc4e9077d 0x1bec12a40838106 0x12fe27485da895f 0x952266ca6304a9) (w 0x13a423444cf8ed2 0xc5618a825488d3 0x872245c48b04a9 0x66c12a421d89d2))))))) (q (q (q (q (q (q (w 0x9563c685b68337 0x7b20abc41d02ad 0x9dc08d88b9123e 0x63c02b80c704e2) (w 0x9c413980570b16 0x9920f6c0c7031e 0x100e058841d0806 0xd226bc05715b5)) (q (w 0x41411244db822a 0x13960fd835e89bf 0x17e1de845700bd 0x1c42273c4951735) (w 0x13a6399873117da 0xc7a275c1fb0ae9 0x1d2c29544ed8af6 0x2aca27dc5091526))) (q (q (w 0x69413c44fd8bfe 0x28c08786cc89ff 0xdb418445018d26 0x142e28084b68a0b) (w 0x142a286c4390e21 0x1eb442d450b91d2 0xbee17d8bd88a23 0x1b1a28ac3310f59)) (q (w 0x2c9c36745178eaa 0x2c43b6451d8906 0xb6458a451f8d8e 0x99e133853485b3) (w 0x14e409e81d50379 0x87a09ec0e90ada 0x104c24541d5819a 0xea426641d583aa)))) (q (q (q (w 0x2fdc2ab448b8e3a 0x1ac42608359098e 0x12bc20987110d9a 0x14042048bdb0192) (w 0x105403d84cd082e 0xe1a1acc2df0916 0x25521acc359060e 0xebc0ea8461057e)) (q (w 0xd64266871d0916 0x178a1accad303ab 0xdd431342d385a6 0x17e264805e875f) (w 0x2e408c811b183d 0x1a8409a8131026e 0x102603d8a008173 0xad63be82b5096d))) (q (q (w 0x2a9a245c4291709 0x4dc35080b9021e 0x2e615a81350262 0x226c1b281650b11) (w 0xd2a098c09b07a6 0x2e44274135809e 0xce215ac343026f 0xd0e01d813100f6)) (q (w 0xd0c08280d70211 0xe9c09a80230036 0xce209ac2b50746 0x4d41a5403f807e) (w 0x112c05b85ae826b 0xa2215ac67d0cea 0x169c47981b304a2 0x74c03584b5008a))))) (q (q (q (q (w 0x53422b833900ea 0xc1433e82b50d0a 0x19dc33486830606 0xfc17483290cfe) (w 0x270418a403f86da 0xcea0d9c479095a 0x9cc15a41d383ae 0x6cc09d823b03a6)) (q (w 0xfc181802d0056 0xd240b282e906da 0x1ec09883cf026a 0xb42b881c6807f) (w 0x4d40b2803f007a 0x26c55a8135004e 0xfc1e9809a807f 0x1144551403f8132))) (q (q (w 0xdca098c03f07a6 0x213c1d181310c32 0xf9a098c0b9007e 0xcac0e5820d090e) (w 0x2a8c4a0802918d6 0xd942288827018e 0x4c41a9803f00ba 0xfa098c0b9109e)) (q (w 0x146a09ac4511546 0xdb403d81350552 0x2e44278353001a 0x1144437803e826b) (w 0x19d423986948367 0xe3c321890117e2 0x6cc051803d00f6 0xfc09a83650262)))) (q (q (q (w 0xd241e9809c8263 0x276098803f00b2 0xa7c08288a70e1d 0x24ec1c580ff1336) (w 0x27404b860100b2 0x543874131807e 0x25ac02c80ff0486 0xe8c1d3836508a2)) (q (w 0x25c09880b9109e 0x208201fc03f013a 0x10145a9409d82fe 0x4d60f7842c8263) (w 0x25320d9c0b9054d 0x2e43ef41c78172 0x94605c87e283a7 0x4e2144c0b90725))) (q (q (w 0x2e41e341398172 0xad605c8792854f 0x273a18ac0b91499 0x2e45ba433b8172) (w 0xdce05c88408687 0x113a1c9c0b9179d 0x2e417a43a38172 0xf1e05c895485eb)) (q (w 0x2b2a1e7c0b91789 0x2e40cf44058172 0xc0605c8300833f 0x133a225c0b90949) (w 0x2e410e444f8172 0x97605c825c843b 0xea2159c0b90565 0x27441c040b98172)))))) (q (q (q (q (q (w 0x134428d839500de 0xce41e080470562 0x816102832c80df 0xa3c01e817f0969) (w 0x30c2196c7250526 0x1a5a1c0c597007e 0xe5639c8471010a 0xea614882931229)) (q (w 0x11c6148828f0ee1 0x1b421f1c3e30d2d 0xa3c238832307ee 0x18744e343f78522) (w 0xa4c1478473877a 0xa4414981c0890f 0x16c42ce41c18e86 0xa4c14686130c2a))) (q (q (w 0x27c34b44a5849a 0xbfc2838523013f 0xcc411a823103de 0x8ca118c5430f56) (w 0x141c17f81ef013e 0x1eac2a185210a4a 0x4ec23584930662 0x76414185ab0462)) (q (w 0x1d0c252873f049a 0x1bf405787410dfa 0x27e24381c10e86 0x8c639285dd0751) (w 0x4fe39d813f08e1 0xe6c49986130e85 0xea639f8293051a 0x1cea243c3030629)))) (q (q (q (w 0x2b0c0548323019a 0x1d02252c291051e 0xa3c252847388e6 0x27c1dd85f50526) (w 0x8c414882930eea 0x2c449e86b48463 0x11c419186d10152 0xe52058c291051e)) (q (w 0x280c058873b043e 0x1c9419883bb0bea 0x27c1d482310a2a 0x198404f40b18456) (w 0x27e1d482310662 0x1cdc19b803b0161 0x174c147828d013e 0xa4c14784730776))) (q (q (w 0x2c61988a6e813f 0x105c18381130759 0x105c5a140b18162 0x44e3a08293051e) (w 0x30c109809d0e49 0x1d0405480c9019a 0xb4232832c813b 0x44c0ec809d0822)) (q (w 0x1d0437e809f0e26 0xcc4239409d8162 0xa4c147809d0632 0x2761d4809f0e26) (w 0x1ec448849d02a5 0xa3c146851b0756 0x1cec04f87130522 0xcc43a040b1813a))))) (q (q (q (q (w 0x187430989c70e7e 0x2a419185f30f9e 0xa3c1468153088a 0x1c4c10582910526) (w 0x27439d8743013e 0x96408784b68227 0x44c04b86970da2 0x27c38980b10e72)) (q (w 0x17fc32540b18e86 0x1bac39e8297051a 0x27439d82950006 0x44433b400387c6) (w 0x1d0a089c6d10b8e 0x1682001c7390006 0xfdc05481050bea 0x1c9404b8b010202))) (q (q (w 0x1cdc04e873b0162 0x8c604f87130006 0x1cfc16083351149 0x11c42f987cf0c26) (w 0xa3402d82310da2 0x1cec04f87130526 0x1cdc0588725013a 0xcb2118c7430006)) (q (w 0xd3424442938162 0xc1449b83470e7e 0xc39b82930e82 0x8c437e81d90e86) (w 0x16402781128007 0xa4414780030076 0x2c4392809d0e76 0x27409f40038e6e)))) (q (q (q (w 0x2c32058c0b10e4a 0x19dc2fb81e30b62 0x47408f83230d6a 0x25c2c281010152) (w 0x27439d8291051e 0x2c4368809f0e26 0x224424e8102813f 0x1ce428d83ab00f6)) (q (w 0xa44147828d013e 0x2c4368809d0e76 0x27e31c8336813b 0xa34001809d0076) (w 0x16c42814003851e 0xfa4128409d871e 0xa058c2c10702 0x318c58540038382))) (q (q (w 0xa7c14441018662 0xa7c1534103854e 0x8ec54182fe8227 0x40c089838b07b2) (w 0xcc41658073089e 0xf42080c10101a6 0xb42538103853a 0x34c1cf816b0202)) (q (w 0xafc1c5828881a7 0x34c19880730366 0x129c18283f48203 0xd4c089c4d9025a) (w 0xa7c039843b0596 0x103208fc3310202 0x2e9c253823b0a22 0x1364089812d07ae))))))))) (q (q (q (q (q (q (q (q (w 0x1cc227843b0596 0xcc408083a5053e 0xb41d64101823e 0xa8c1e841138202) (w 0x47e08081130972 0xcc4097820710b5 0x4fc5c5817a827f 0x37209fc33108d6)) (q (w 0xb6c2538077025e 0x17aa03bc331027e 0x1dc1f38445025e 0xb0c1e98c63032a) (w 0x12e406983310512 0x1de08f81010226 0x40408984b90205 0xcc457381b281a7))) (q (q (w 0x47c08980d300ee 0x34e097851880ef 0x37634c85f10e89 0x4060f181110b91) (w 0x114a081c42908a5 0x2b3409c41138686 0x47e0c88563030a 0x120a097c5d101dd)) (q (w 0x190c26982370c5e 0x2ce209fc0030abe 0xf5a0b5c1b3089e 0x5ae227816b06a6) (w 0x5ac039841300ed 0x2e4430f40738662 0x1140da813e82d7 0x24419c838f0b92)))) (q (q (q (w 0xbcc1e288ee827f 0xdd41f083df12d2 0x1204379417b8006 0x1f6a094c1230252) (w 0x156407741918006 0x71c1ea41b38466 0xa140af8624836b 0x7062d88549050e)) (q (w 0xd341dd85d30409 0x8c600185fa840b 0x14f2119c0030a75 0xc43a42518006) (w 0xa3e00185be851b 0x14da148c0030a65 0xc2fc42938006 0xa5e00185e8852b))) (q (q (w 0x181214fc0031591 0xc41442a38006 0x2ce00180b2854f 0xd82101c0030405) (w 0xc32342bf8006 0xb0e001865e8583 0x12165c0030bad 0xc0a840058006)) (q (w 0x436001810c82a3 0x4f216dc00309f5 0xc037413d8006 0x1be06084648007) (w 0x20f40618213083d 0xbce16f8243007a 0x19d2182c7790cd5 0xc1618283110ef2))))) (q (q (q (q (w 0x84c18287790cd9 0x226a182c05b007a 0x13c1824311857a 0x104421484870076) (w 0x20f4194814d0606 0xc140118ab0860b 0xc1417989c3078e 0x1a6c2b88ba485e7)) (q (w 0x1e62182c0c90426 0x164084432d820a 0x1a6a196c32d009e 0x121c182832d00b6) (w 0xfc1e54305860a 0xc0c02d8314865b 0x6d218ac3050186 0x6d612e829d0576))) (q (q (w 0xc0c1df82f3065a 0xefa12ec0c305e6 0xc1406182f30606 0x6d41d08136865b) (w 0x97419683811086 0x4de1818305062a 0x4dc17982b30771 0xa140f18964826f)) (q (w 0x6d61c785b1044a 0x97604884d509a5 0xd0405381030211 0x121c02c8105009e) (w 0xbcc214880085e7 0x121c02c804f0212 0xf1c1b9831085e7 0xbcc1818411060b)))) (q (q (q (w 0x10cc36e42b38566 0xcf2179c6cd17c2 0xf409b82f303b2 0xacc027803b062a) (w 0x121c02c8879060a 0x21e41e38373128e 0x4cc462404f8606 0x112c231819b041a)) (q (w 0x13040328bb70712 0xa409b83030602 0x19602780cd0046 0x194230821f18d5) (w 0x4ce09b804f019a 0x12d42e684cb05e1 0x2ffc3888251170e 0x22437384070e42))) (q (q (w 0x66e1d589230122 0x2a45ff82650e21 0x13c066838f0a92 0xc5401e8065026e) (w 0x125c15b827c841b 0x1ba4274814504a2 0x1a9413ec4eb0e62 0x66c106808700fe)) (q (w 0x151c49980f1000e 0x4cc1dd839b0782 0xf405483ef0652 0x13c0668065062a) (w 0x1d6c367407f826e 0x41c359419b8dbe 0x1404006809104ce 0xf4054819b00fe)))))) (q (q (q (q (q (w 0x30c0648137062a 0x13c06680650266 0x9f40fe8236820f 0x1cc43998045028a) (w 0xe3c32182670a6a 0x4f2022c39b1266 0x1dcc39981d10362 0x3a413e85cf0dea)) (q (w 0xec40228087011a 0x160c2a48933020e 0x1404099838f0736 0xca4032819b00fe) (w 0x2a418a803d026e 0x11602780c9019a 0x32406183650211 0xc0c0278023068e))) (q (q (w 0x1fe1b684f880cb 0x115422585dd09ee 0x7ec36f83010982 0x2a418a803d09d6) (w 0xc0c09b86cd0052 0x33406486cf0046 0x1d6c00f4087809e 0xc5401e86cf010e)) (q (w 0x11406480cd0152 0x2ffc2864087809e 0x2441e0408d807a 0x3340548315011a) (w 0x24dc006808700ca 0x13c0118303008a 0x1fc12e408d826e 0x1941a582a90152)))) (q (q (q (w 0x112c49b800d010e 0xc0c04680290982 0x116022804f0046 0x1141b289ab0c55) (w 0x8c1a38065010e 0x4dc18a804f0152 0xb7c20740458606 0x75c02181ba809f)) (q (w 0x1fe3838b9a80cb 0xd7c1dd84ef0f01 0x216127808506f6 0x57c043c199152d) (w 0x41e37c8282811b 0x1b52084c10f0d29 0x1ca41414133897e 0x3642838504826f))) (q (q (w 0x8bc1e0413d8f6a 0xad4006414587f6 0x6c62dd852e8337 0x166a0e8c3310819) (w 0xac404f41d7882e 0x7f60c9897a813f 0x32402b8b311621 0x7f638281fd060e)) (q (w 0x12106c21b1605 0x1619c849b008e 0x25210dc1870079 0x124c27a40958526) (w 0x8be1dd85df0ba6 0x93e1f483cf1375 0x68212ec4610721 0x67a0d0c0390ed6))))) (q (q (q (q (w 0x5b60e481cb02da 0x35c3b783a71385 0x10a406181650062 0x52061c213020a) (w 0x282a0cfc105101e 0x414064819f0852 0x5bc00c40c38186 0x1f200cc06300ce)) (q (w 0x464344886d07e6 0x540568105082e 0x18e08281c708a6 0x114c05d8037049d) (w 0x5403181050862 0x6c223862c806f 0x41405d886d1516 0xde0618015006e))) (q (q (w 0x18e08d84db0159 0xda033c1d90a89 0x43c367403780c6 0xe9c06b80a9087e) (w 0x4142808b7106a6 0x1b7a031c0370426 0x130c087877705ee 0xd4c1d381ab070a)) (q (w 0xdc0158213020a 0x1ca4033402b8052 0x22940b7c03d021e 0xdc014802b141e) (w 0x9e427f80328057 0xac06d80d7044e 0xdc1098031020a 0xac026816e8057)))) (q (q (q (w 0x2b4217803100c6 0xd0c1b480370426 0x1a12015c367038e 0x59200fc01f0222) (w 0x592015c0370056 0xae01b802b06ca 0x24b415d803f07a9 0xfe02a803c8067)) (q (w 0x71c22980330809 0x4140b28213005e 0xcfa017c02b006e 0x3dc5fc403384b2) (w 0xcc1ee80a108a6 0x41428480750c7e 0x35c0d0807880c7 0xe601c80190046))) (q (q (w 0x114c1f483eb038e 0x30c031807980fa 0x84c082802b015a 0xdc3bb802f02ca) (w 0xbc061807880c7 0x59410981050056 0x131c1f8402f806e 0xf7422985b3082e)) (q (w 0x18c01783890066 0xdc08280ad0eee 0x874109402f8056 0x30c082845300fa) (w 0xbc1c0802b006e 0xfac1e78038805f 0x59401781c707d2 0x41401b802b0426))))))) (q (q (q (q (q (q (w 0xbe0ba85208057 0x96413a80670079 0x5940568777021e 0xf6a015c0370056) (w 0xae2019c3d90676 0xa9a01bc28d0ae6 0x61401e4039808e 0x1e609d80f880c7)) (q (w 0xb4a050c11f0079 0x30e17582511742 0x1b5a06bc13b0469 0x1b5436e86d30cca) (w 0x52c119856e81b7 0x3e61088c4c81ef 0x1b5c36f837502b5 0xa1208fc6d51166))) (q (q (w 0x1d42d38225042e 0x56e20f83ab106e 0xf7407181d708a5 0x280c0828a3d0a36) (w 0xdaa0b7c3750776 0x5b4581417586ea 0x616048835882db 0x5b60aa820d02d9)) (q (w 0xf04078807b0076 0xab20cfc3bb0a8e 0x43c34e41a180f6 0x1e1407381dc8357) (w 0x6843d18557106e 0x6240d940e7816e 0x1d4c36d87148343 0x10f4073803c8367)))) (q (q (q (w 0x5740cf803c81cf 0x13cc22a80f8833f 0x8ac2da8005007a 0x21a2002c19f016a) (w 0x107c01e80f9149e 0x1424562800500f6 0xe3c1d585b111ee 0x39c37487270e6a)) (q (w 0x2d631884b6800b 0x2d424d81890a15 0x161c5f84005800a 0x190c04e8719049a) (w 0x14395876d071e 0x7ec47481a0800b 0x39e39a8723016e 0x24418d81690bd9))) (q (q (w 0x2c4154800d06ea 0x19d41b280550692 0x18c4057803d0202 0x1404e80e70e22) (w 0xd1c2dc800c81cf 0xb8c2fa803b0162 0x6d41b280b70776 0x39e04e800501ce)) (q (w 0x3415481eb0d39 0x19f402a80b11012 0x934057803d0202 0x39c395876d0e32) (w 0x70a002c005013a 0x2be128860908b2 0x70a073c0e10eed 0xda0b4c0f908aa))))) (q (q (q (q (w 0x3d4166800b07be 0x157c301851b09fa 0x17d4191830d071e 0xde2cd83750776) (w 0x23c0448807015d 0xf40ec803701d2 0x11a451280e702d2 0xe3c1d5858311ee)) (q (w 0x43c34a80b706ea 0x11e4002802b001a 0x2be002810f0d3a 0x43c34a80b7087d) (w 0x1db412684e482d3 0x140404881690e56 0x14015800d015e 0x1db41678718800b))) (q (q (w 0x5a60c48720815f 0x17841bf80910a15 0x28bc035839704a2 0x11c0b482ef0b3e) (w 0x2d405b82e30936 0x248c1dd85f509ba 0x27405741698756 0x67c0b4861a833f)) (q (w 0x140708077013a 0x5b604d816c82d3 0x2d20cfc00500ed 0x2440cd41a1813a) (w 0xb8c24d803b00f6 0x224160419b8e46 0x1c6c37387210936 0x2dc126825304ae)))) (q (q (q (w 0x2c401d82e2836b 0x340da84b68163 0x67c0d0819b0162 0x274057809d02d2) (w 0x18d2058c109015f 0x62c4f58439058a 0xe3c2d880b704f6 0x5a607083ab1246)) (q (w 0x5a40c5c04d02d9 0x39c015847902e6 0x1407080b100ee 0xf0c3844169815e) (w 0x1dc0b4803d02e6 0xac00680b1016e 0x1a74057800501c2 0x712002c0af021e))) (q (q (w 0x16c41418439039a 0x5a601d80b7071e 0x5a401e81d90459 0xa6412684830276) (w 0x2c405b853502e6 0x190c00685010122 0x140cf802b071e 0x2bc087869d015e)) (q (w 0x2c602a816c800b 0xd1c15e80210031 0x1a94403803b1012 0xf40ec838f0b06) (w 0x1a5417080b106ca 0x3840158105033e 0x8600280af021e 0xd2415e80310031)))))) (q (q (q (q (q (w 0x414170836500aa 0x2bc00280e10426 0x7640a08298800b 0xe3c2d88005007a) (w 0x2bc010819f0a02 0x1dec0ad8722800b 0xc607c803c8043 0x77c0f080470585)) (q (w 0x1bdc39182250672 0x94c0e740558ef6 0x89425b808f0166 0xb92057c5b502ba) (w 0x60c11d846b121a 0x1cd20a0c33100e6 0x624272415b8042 0x56c0d0850b049a))) (q (q (w 0xa220adc4a9013a 0xcc421286e50262 0x140a08a6f0263 0x7420a0c15b0662) (w 0xb3c285416986aa 0x61405a80550337 0x504198821f001a 0xc6a02ac00502b6)) (q (w 0x163442f848300f2 0x1c545c881b30b4e 0x5a4144836d00aa 0x50410f800d030a) (w 0x114002815b0662 0x10a452b4055800a 0x1407080550426 0xa6014879680ab)))) (q (q (q (w 0x15ac000859d0295 0x7842e185390bc2 0x1d42d3854503be 0x2c72000c3bb1406) (w 0xe41e040798246 0x30344c640398672 0x1243a784388247 0x384091898d01ca)) (q (w 0x2e9a091c38f0b06 0xf4091813b0422 0x27402a835101f2 0x5f42e0812a81f3) (w 0x299c1ce85130846 0x27ac31a81f505a2 0x19d4337867f08aa 0x62c18c801f0d12))) (q (q (w 0x84c068802b07de 0xeac49180750b4e 0x7645bb8544803f 0x188c39a87330992) (w 0x5ca0a0c0750c9e 0x7641c78583100e 0x1240db831c8297 0x5041d589230296)) (q (w 0x44400f803d0246 0x27400280f901c2 0x1154599414180aa 0xf4091813b0282) (w 0x3e40158111003e 0x1540708005013a 0xa6200fc005008a 0x15428580f9859e))))) (q (q (q (q (w 0x116c3774123803e 0xe405486090822 0xbd423140398782 0x1cd417b87328283) (w 0x56e12682988297 0x43c0ad84e50d29 0x1404015800d0122 0x5a602a8123003e)) (q (w 0x3413d867f0001 0x34c25340018056 0xaa41b6848f063e 0xf7416c85d9108e) (w 0x7c400083430206 0x7bc241813b0d2a 0xd7c5018543024e 0x11e40f483bb0736))) (q (q (w 0x43c088809107de 0x384109842902b6 0xac006850102d2 0x7c0028123020a) (w 0x6002804500aa 0xdd406c82b102f5 0x1dfc12040058112 0xaa4455813b086e)) (q (w 0xec1cd89330066 0x77c0f081a2803f 0xf41c48c288067 0xf419a81ca81a7) (w 0x5f40ce84b081b3 0x184c00881488247 0x139c09181d90ac2 0x1a7c34786a308ae)))) (q (q (q (w 0x94c12c82570d4a 0x48e631803c8023 0x107c01e81cd01d5 0x49e11282a10d12) (w 0xa3c24b86f108f5 0x18d41a78a670a1e 0x1e1c264845703ea 0x22fc3e7861d024e)) (q (w 0x1bdc3c183bd044a 0x8c400641278ef6 0x1a8c05687b50256 0x11b4189819d0d1e) (w 0x57c12982590a56 0x12dc1f9863f0c9e 0x49c2848075044a 0x1143a941278002))) (q (q (w 0x27c07680028293 0x5ce122870282d3 0x5f61bf82510bc1 0xca0c2c2df1255) (w 0x7741438949042a 0x155c2aa88370b4e 0x2dc3c287a3025e 0x4be2a385a08067)) (q (w 0x8841118121019d 0x1e5c52085990d8e 0x17d40c98bb506da 0x61c2d0891b1256) (w 0x3c4380803b007a 0x1a24019807b025e 0x12a400080e10aee 0x1cd43b680b70ef6)))))))) (q (q (q (q (q (q (q (w 0x1f6093832900fa 0x33e3918145096d 0xa1414380690119 0x20dc2d381dd04ca) (w 0x23605b85570aaa 0x3c401d83a31539 0x1d4c019807b011a 0x1dec09384a900fa)) (q (w 0x1db405b80cf0456 0x22404340338e6a 0x10e41fd84b702be 0xcc00682250782) (w 0x1db405b80cf0456 0xce093877b0e6a 0x19d203ecc67096d 0x4040e6803d01d6))) (q (q (w 0x21e06f85c90c3e 0x702046c1a70079 0x95c20f81df0346 0x8941c784b704a6) (w 0x12a404380b70ec6 0x5cc25b40cf8456 0xcc067808701d7 0x1b6c3af4087824e)) (q (w 0x252067c0750b4e 0xfec12c86e700d2 0x1c5cb82850db6 0x151c06783c101e2) (w 0x21c03a83bb0b4e 0x80a04ac0330762 0x134c24189ef028e 0x439887110c62)))) (q (q (q (w 0x22463440cf824e 0x1c6c1e083fb0872 0xa1436d82570ebe 0x2b1404380cf044a) (w 0xe6c2d385470a86 0x25400680750776 0xb5a019c1270066 0x13245bc862903be)) (q (w 0x1ccc398872d083e 0x1d42d38ac50c46 0x19d2043c72b0e6a 0x78c01e834d0666) (w 0x2de45bd84e1039a 0x21c2ca84c9092a 0x1ccc398873501c2 0x5f2043c0750c46))) (q (q (w 0x28bc03583230832 0x3c400385f505de 0x1e1e083bb0a8e 0x1ec003801f0e4d) (w 0x248c04383c101e2 0x1ccc1dd83ab0a8e 0x1ba439a87310e56 0xec409380330002)) (q (w 0x2dc03e876c800f 0x1e003801f81d6 0x27c07682e709a1 0xba416e406b85de) (w 0x78c0c086750966 0x2de401e81df03c2 0x1ac2ca84c916f6 0x1cac396862301c2))))) (q (q (q (q (w 0x1d42d38735158a 0x1ac4d7869480d7 0x151c00687310e66 0xeac491801f0776) (w 0x96c0198001000e 0x7e06f84b6800f 0x1b1c215830704b9 0x2b412c84b68067)) (q (w 0xe1c027803300d7 0x522019c0a905be 0x10a420882e902d2 0xfbc37b87830d8e) (w 0x2ac019800d0152 0x4a400186a2809f 0x14aa03ec39b1266 0x1c5a043c46f08da))) (q (q (w 0x15240af807d1226 0x1f625b8245071e 0xc45e84290071 0x24cc09483ef01c2) (w 0x65c09c40038736 0x2cc0a782070a72 0x1ec0478241047e 0x2bc01e807d0006)) (q (w 0x8940af83ef0252 0xeac491839b1266 0x12dc12c8253048a 0xe03a864f010e) (w 0x96400180450d31 0xcc00684b7009e 0x1c09380010156 0x2bac0414003803e)))) (q (q (q (w 0x60c18f84610a0e 0x20dc435826303de 0xca4495403385be 0xe40a087528073) (w 0x3bc03d84150172 0xce16f80330aae 0xe60cc80870401 0x57c327825300d2)) (q (w 0x12dc1e083fb0872 0x8ac019822500ea 0x22410a80388067 0xfec21c815f0c9e) (w 0x89403a84b70782 0x7c0018033001a 0x1c09380010456 0x23c0bd400384b6))) (q (q (w 0x199415881f70d0e 0x17d450185d30a8e 0x1a1c3b640078776 0x1a1c16d401f8f06) (w 0x7c1f083df0f6e 0x38407185950892 0x1d4327810b001a 0x18cc23483bb1406)) (q (w 0x812019c02b0736 0x19940b7839901d2 0xac42cd868703ee 0x1bdc3c1876d0ea6) (w 0x17d45018547001a 0xe6c31984690776 0x38460740398056 0x1a72027c0010006)))))) (q (q (q (q (q (w 0x34094804f000e 0x18cc2348933021e 0xcc01c802b0736 0x38438480010006) (w 0x2dc34e40078006 0xce001810f0212 0x5941b28a8708a5 0xba4015810501c2)) (q (w 0x342cd85a3082e 0x1a741dd85f50056 0x43c00080070066 0x2dc34a40078006) (w 0x13441f088228067 0xc8c04f80e9008e 0xbbc1e2802b001a 0xac00682b1145e))) (q (q (w 0x208c00488aa808f 0xedc1f083b501ea 0x149c1408b788013 0x3ca034c7b50882) (w 0x1f6015800d07c2 0xbe1298513005d 0xca041c0e70005 0x153a019c003021e)) (q (w 0x1344074808f0186 0x17d42e98129008e 0xddc1cd89330776 0x2a04004802b001a) (w 0x1d4311802b001a 0x24cc24a87910a8e 0x17d417680bd0736 0xeec2a380dd0776)))) (q (q (q (w 0x1c02780830066 0x2600080030056 0x1a41f0802f02a1 0x34004841b0832) (w 0x193c31f86230b4e 0x20c24a879100ea 0xac1cd8933009e 0x1d432780870006)) (q (w 0xf842ec82008013 0xafc0d8802f055e 0xddc34a89eb03ba 0x193c31f85a7017a) (w 0x1e441c7854900ea 0x11e1cd8933092a 0xb2c270852705f1 0x106c20c806907c2))) (q (q (w 0x43c088800d008e 0xac03a863f0c46 0x2404384950652 0x13c00380830066) (w 0x1e00180750c9e 0xafc14a839900d1 0x18fc311807d1502 0x1a72004c49500ea)) (q (w 0x1e001810f000e 0x153c1ee834d0205 0xac006810509a2 0x4a404380088067) (w 0x1d432783ef001a 0x42c015839b1266 0x20c00080070006 0xf7c14b4001809e))))) (q (q (q (q (w 0xfb41c1825307c2 0x437689eb17aa 0x169c0068509009e 0xc01580750c7e) (w 0xf7408140018106 0xdb41aa83210686 0x41405480e3081e 0x11e214802b001a)) (q (w 0x394023803304f5 0x102a019c0e101c6 0xf741b681030aba 0x1a621483170636) (w 0x40c20583dd02cd 0x153c04f834d05d2 0x414158806901d2 0x280c2e9802b001a))) (q (q (w 0xcc06e84290776 0x174c2a38001009e 0x84c01583bb1406 0x114003800301c2) (w 0xd6c3a94001800e 0x1e04286948007 0xefa019c1890781 0x19f2027c0c9060e)) (q (w 0x1db2034c66b0806 0x1cd2041c735031a 0x1e0068c41000e 0xf2042c1930079) (w 0x63c01e40878396 0x2560aa803c8113 0xf202bc0570079 0x16c01e405180a2)))) (q (q (q (w 0x17602e803c80b7 0xf2026c04d0079 0x79401e409f83ce 0x2be481803c8157) (w 0xf2059c91f0079 0xf9401e40b7910e 0x2f6571803c8173 0xf2061c98f0079)) (q (w 0x2ae401e40cf8fde 0x3865d6803c81bb 0x17ba071c3190079 0x21ec01e40e7835e) (w 0x3b6441803c81d7 0x562077c8850079 0x2b0c01e40f3835e 0x406413803c81eb))) (q (q (w 0xf2084c6370079 0x9d401e41118486 0x49e2b4803c8243 0xf2094c1af0e1d) (w 0x7b401e412f8766 0x5165d4803c8283 0xf20a3c32f0079 0xdf401e407180e2)) (q (w 0x35606a803c8293 0x952007c00f0079 0x135c01e414f835e 0x56657c803c82ab) (w 0xf20afc5810079 0x2c401e416783fa 0xf60b6803c8163 0x2eda0b4c02b0019))))))) (q (q (w 0xac003416d80b2 0x5561158154800f 0x5ce1158001084d 0xbc151829b02a1) (w 0x18fc0f082bf0ca2 0xf8445f886b0b4e 0xeac03a854507be 0x1b2424a8441077a)) (w 0x18f40a8c6dd0db2 0x40b981690456 0x2e7 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,113255671062606),(2,258939181378331225745441353314291429497358996488773638),(3,837732756502274081),(4,299612623036671285368201682972),(6,1753174),(7,102813934747694),(8,60154828491331006631724864658259492913),(9,10551893420373096783894),(10,10470162465),(11,102265050841121),(12,7674746342559309742220),(15,846820508149148860528953253910),(16,6715155338014593867808),(20,10403037233),(21,1761313),(23,1711574588062638133),(24,8523413677836461826094),(25,30238717501466),(26,1277980),(27,20106906165921267037176037952750567446),(28,569518312129042977291371798554),(30,8523359632989988438062),(31,113809185431598),(34,1794255),(35,846817181352754732743461691419),(38,9731956782),(39,1058466323317907571),(40,87420906364974),(41,113813010768017),(42,129208119935007),(43,10671480878),(45,13892706350),(46,113810124955694),(47,63229100089386),(49,842268248410013742),(50,1360130521329647633),(51,458799),(52,7708172398803540567055427149717520),(53,14429397024),(55,842273747042017394),(56,1058448727105011758),(57,1058472920454709362),(58,413),(59,129208120197234),(60,166029410254883),(62,66525755678753),(63,517972787999858726),(65,940939013525822839617947066397),(66,15771983918),(67,93469629595694),(68,12550758446),(70,15772278830),(74,127005875298350),(78,15503646752),(79,97318121644078),(80,1058448727105191982),(81,12215115830),(82,12618554794363857715222),(83,126458401571015),(85,97318390079534),(86,1761304),(87,129203757637678),(88,69823362221554121311395886),(89,93469830922286),(90,102266795671584),(91,1062978718233223214),(92,842273196212117550),(94,1040428282355720238),(95,94018982895770),(97,96768433020974),(101,8634058098081557733406),(103,1058448727910498350),(105,1058472370967044142),(106,8486344540505536135214),(107,1396207697464320022),(108,932353985658077230),(109,569518312424578215683681878046),(110,103366643630126),(111,12482723897),(112,87421241925678),(113,127008761110574),(115,8486331036855090683951),(117,87971601793070),(118,87421510402094),(119,102815008735278),(120,1288047087694594062),(121,126455045496879),(122,1058448728715903022),(123,30829305680793253087166470),(124,128655343149088),(125,103366643867762),(128,932333094467485742),(129,986407079609893021),(131,1441238751841288222),(132,8486322025807008301102),(134,940945662838754743720752840738),(136,963884131992952878),(137,990910679505698961),(139,3221463057),(141,10671595665),(143,579421832738645061460455710750),(144,6899793932026177134622),(145,15772434478),(147,113810863341614),(148,9664061472),(149,14905419600110310195234),(151,1035941726299537454),(152,8671010167668145307762),(153,6937153602761295863205643621220374),(154,1017933376915390515),(155,175932464037918),(156,12081004712),(158,7627032830268672713271571842261071),(159,282276625233717865230715060255),(160,12550660142),(162,87971601817646),(163,87421510361134),(164,69823841746828046554710062),(165,128655343640634),(166,102816619053134),(167,1360166255457517582),(168,8486213909173810692126),(169,842273745968218226),(170,1058472366940020782),(171,481935193209544730),(172,91269868142638),(173,128655343165495),(174,355810211233259546),(175,8671005645374336647214),(176,102816149545006),(177,119857237147681),(178,10604380193),(179,129207314407470),(180,704545),(181,927841584031326240),(182,1058472370632253599),(183,62868385780973069826007071),(184,247723820377620494),(185,1035930179480789047),(186,4464630029828477116445),(194,8486488680436113522802),(196,3691241495),(198,114860719424482289627127837),(200,247614305093061503704348508178),(205,12214804512),(213,119852807495711),(214,13577857559734986276943),(220,7870322672225898957079418149060642),(223,32342566095827116572925966),(225,544998783407841367),(233,127008761249990),(234,986406528108871734),(237,856720401538786439463030382670),(249,113257550340174),(252,11437373171306787553299),(255,1035945570160394329),(260,102816485367922),(261,102816619585650),(263,1657391190238683153),(265,10604478497),(268,8120623151),(269,1058441029919817774),(274,393248),(276,16443408573),(279,8523143403577723453454),(280,14942407690241203429452),(281,222653386473478),(284,119310837670039),(301,1490976),(308,11812429870),(311,986405978688839795),(317,927828394321231905),(325,14698143889),(327,1837523629186318408),(328,213857293451270),(335,14942272545964605792262),(338,128652524994609),(341,4243233072146943696927),(351,544990536667824162),(362,481935193746874447),(379,8121114731),(381,8670960626971792859293),(382,129204428611630),(383,134155586650226),(388,134155586912370),(389,1630361895557537869),(391,30239724142617),(400,1540279456911474710),(401,1558295504352788506),(402,117659959279639),(403,1504246261309063182),(405,12148154512),(408,129208120270962),(411,1504245711217672206),(418,927828394320977935),(424,15705333875),(430,117661972979827),(431,30790016974870),(433,544983387359035417),(439,127006882013353),(452,15436898419),(454,1017933926604423282),(455,432),(457,842273747646120104),(461,420),(465,968388832742522994),(466,124259109585010),(469,416),(471,522480784801194034),(477,428),(478,424),(479,986405979695562867),(480,17594266632214),(481,32342123373969347006685210),(484,1360145915297783822),(486,837770147146154099),(505,8121114716),(508,202317119479825),(509,3959832602),(510,66524144861216),(511,932341891298746414),(512,58829174079505),(516,87421509443607),(527,385056),(528,114363102126230),(531,100066161590302),(534,1017933376915914866),(538,70730646931632084994351118),(544,66527366414392),(545,57179906629649),(548,846820508149126327687409426454),(550,846820507706404471567714803734),(551,1058472920589369458),(556,194620672491619),(557,194621209362531),(558,194621209395299),(559,8486484176836486152307),(560,15705358563),(562,842273747041992818),(563,66527433523256),(564,1666451723256750181),(570,819742001720664094),(571,129207784415402),(574,7018293144695921463842028973703194),(575,7505070978810781986970028349177906),(577,11437373169657520111647),(578,463918595676708878),(581,120410617634973),(584,70730646661362233630933022),(588,12322906976431257542670),(593,96768433111086),(603,458784),(605,96768432914478),(606,8486322015906839584791),(610,1540347076943732758),(620,15906472108),(623,1318960),(630,7748434218219788238904),(640,12214255649),(645,1490998),(651,10469965857),(653,47834259308566),(654,767579045237236939775961128998),(655,981870488727281691),(664,287),(666,17044175241230),(668,14315123789751604543522),(674,458800),(675,3514655),(676,3547451),(691,3187043),(696,1450016),(700,202317387915281),(702,111833681743350910123655184),(705,3547439),(708,86871082532894),(711,128649974456375),(713,36573806387904480635379734),(717,517964540790104090),(718,21475295279),(721,12765664862997775466522),(724,100617193595030),(728,3547457),(730,355810211233259542),(737,1842027226665984034),(738,130873009199320292917641263),(745,3514703),(754,886435798775263908915116195919),(762,3514715),(773,1950125162796302374),(776,128656685826126),(783,3758481440),(787,63779392602162),(793,3449203),(794,950379),(798,100066161795102),(801,3547447),(804,262161),(808,13872987458213081710622),(810,1053928081825964123),(813,86867391995934),(819,87971601694747),(832,13577857567431432994846),(880,1693473321020981338),(892,86871082672158),(898,129207382007967),(900,113260301500449),(916,10603667486),(919,968374537144442910),(932,968374535332282392),(939,13872987458213014601758),(940,108203325485547936780312655),(941,58827831894042),(955,10604183585),(981,3449209),(999,3481959),(1006,87421711728782),(1013,111611168940177),(1014,1035945575932575886),(1022,101167352135703),(1028,113812742217870),(1046,3481935),(1051,3416379),(1053,990912325283471517),(1061,3481903),(1077,3416445),(1078,113810192195741),(1079,113812004143263),(1081,4464639043075850993704),(1101,13960339654),(1109,1612355193964904486),(1119,3481969),(1122,15906513068),(1125,481935191867514909),(1140,1491001),(1146,86869271273502),(1147,3416435),(1149,1666398390298755122),(1156,13208332681418425950255),(1157,1360178899908419598),(1158,15772434587),(1159,15772434575),(1169,3416427),(1171,25502244956),(1177,3449191),(1196,13872496542762007986201),(1197,13872496542212252172313),(1229,10671571089),(1238,93468153200689),(1269,21475827753),(1271,11437373169657520209951),(1280,87421510402081),(1281,3514711),(1328,120960977551517),(1331,1630361895557636173),(1349,87971601817742),(1382,102816485294234),(1390,12214255646),(1400,103915862761628),(1416,15906611372),(1424,129206173646957),(1434,1693419988063158328),(1435,202325776760880),(1458,103366643679391),(1463,128653464543262),(1467,14021182887209833275440),(1473,648584872768233488),(1479,1058472916629209118),(1480,113261912113209),(1485,13208386729564038815782),(1497,128658296356969),(1510,124806650757288),(1513,119857237393501),(1519,129207784317098),(1523,13960339627),(1540,1035927977906790439),(1543,126454441230369),(1562,8744531398045702766732),(1567,100953792367916138611007535),(1568,117660227149882),(1569,981886983817895994),(1589,126458200187035),(1591,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5ca0bdc13b010d 0xedc47d417382aa 0x5ce10c817282fb 0x8dc48481fb08b9) (w 0x159c14880930016 0x6f40b481b903f2 0x30240ec841f0b3a 0x160c321893302aa)) (q (w 0x1d41c7839b0b4e 0x1b8c39a84a90456 0x1e0c3bd86f70002 0x8ac05a400b82e6) (w 0x55608e8144816b 0x8ac25b824d0041 0x1472010c4a9016a 0x24c04584a101ee))) (q (q (w 0xe3c1af84670c86 0x23dc0be408b83f6 0x5a41d5835f0116 0x7ec364822b08ea) (w 0x15423c86e30d9e 0x82045c0210016 0x4140a24007800e 0x1ec07080148127)) (q (w 0x145c0fd824d06be 0x1c04580210126 0x1b8c23a80668117 0x2a41fd40938456) (w 0x7ec1af807b1402 0x24c1268007016b 0x8400580550116 0x8cc1bc84f6800f)))) (q (q (q (w 0x8dc2b3814308b2 0x5e4204812b0a72 0x18cc1fd82610152 0x92412386430a92) (w 0x7ec05a838f0736 0x1c39a86f70ef6 0x12a4049802102d2 0x22c005805508f2)) (q (w 0x107c1988122800f 0x1c12010c00b000e 0x8401580770262 0x2c02a8007171e) (w 0x2e0bd8236800f 0x1a0a010c00111e9 0x1c07c40558c92 0x1e609280788117))) (q (q (w 0x24e03d80d702b1 0x10c1ab84ab064d 0x119a021c0650af2 0x299c118828f093e) (w 0x170c095839d10e6 0x249c23c81df0c6a 0x54414189eb005e 0x1b8c36f86c90db2)) (q (w 0x248c11580010c7a 0x18fc2d383ab10d6 0x1c045816900ea 0x51c0288092805f) (w 0xe3c321802f01c2 0x24e20b82be80cb 0x41403281450029 0x1c045815b005e))))) (q (q (q (q (w 0x1e003815b00ce 0xbe34281190d49 0x892032c0070145 0x31ac075408b854a) (w 0x402051c02b020a 0x456e40b582b2 0xfc2c440d7800e 0x11ec09d82a901b2)) (q (w 0x125422b89331736 0x1b8c36f86dd0736 0x89206cc08d0002 0x52c25b80830022) (w 0x193c4998923006a 0xe6c1d585490bea 0x1141c783bb00ea 0x23400380d902aa))) (q (q (w 0x36639484b68023 0xe8c21040eb8002 0x15c41ff40f7812e 0x17407b87ed005a) (w 0x4606b801101d6 0xb624a86f90d01 0x29c164809308a5 0xd9401f8809058e)) (q (w 0x1b6403a8623005a 0x437186dd0d92 0x44082802b0146 0x11440804011811a) (w 0x174043815917ce 0x4406b809501d6 0x2dbc37c8b768127 0x188c32780b1020e)))) (q (q (q (w 0x1b8c1c780750b62 0x24c280802b0002 0x2360468011000e 0x254046805d0169) (w 0x4404981050a02 0x17620f8011800e 0x169c00081d9026d 0x24e008808d80ea)) (q (w 0x28e02e802b02da 0x1a02053c03b0791 0x1b8c36e81d9092a 0x14a058c0750c46) (w 0x14e082802f0fd6 0x1d6c05ac0bb002d 0x14c08280ff0152 0x17400880010162))) (q (q (w 0x28c05880590146 0x1a2a02cc0110002 0xfca051c69d02ea 0x45405140b19886) (w 0x1dc01a81690162 0x24c082886d008a 0x166a06bc05900ba 0x1cd43b6851f17a6)) (q (w 0x5a4082886d01ae 0x24c02e804500ee 0x13245bb405980b2 0x35e39981d90b3a) (w 0x14c05386670eb5 0x188c327858301ae 0x4403a838f0b4e 0x24c02e810500b2)))))) (q (q (q (q (q (w 0x414049886d0a2e 0x324076401180ba 0xf3404a845f012e 0x612029c011012e) (w 0x4ec1e64059812e 0x125406986df00fe 0x96c00086dd0dc6 0x3432d80da80bb)) (q (w 0x4008805d08be 0x1d2412c875680bb 0x1b7c3ac800d00ff 0x18fc36986e301a6) (w 0x1f3c00086dd00ea 0x174008825b077a 0x24c03f81328127 0x18fc501805d00f6))) (q (q (w 0x4437180750776 0x13a02ec25b0002 0x1fe02e825b00a6 0x1f3c3ac81f30c21) (w 0x19243444093877a 0x1540458093014f 0x14c006801100fe 0x51a029c25b00ba)) (q (w 0x174029807f8192 0x96c04b845e80a7 0x326008805300ba 0x1c9c398820f0ce9) (w 0x2ba069c0110e6a 0x19e415888ab0276 0xef43e7822503c6 0x443248678815f)))) (q (q (q (w 0x35c3ac81ac81af 0x22fc0088495015e 0x1b1a057c3bd0f9e 0x121408b803b0fba) (w 0x2bc3a9868903c6 0x38402a80e10022 0x1d1c001844c815f 0x7c0ff84488007)) (q (w 0xe05280030562 0x32400680af00f6 0x4402983bb1406 0x196c220401f80ba) (w 0x752029c6e30e52 0x166008800700b2 0x125409e83f91705 0x22fc31f8a03014e))) (q (q (w 0xef403a83bb01ae 0x59c03f800d08c2 0x154075801f00b2 0x26b200fc0eb00fe) (w 0x73417e808500ae 0x37c2924055844a 0x125407080971882 0x16639a873101a6)) (q (w 0x22c14381e300d1 0x193c1c785490b62 0x1761dd85f500ea 0xa1c0a380510051) (w 0xef445f805900ba 0x1d431f838f0b62 0x96c0aa801f00aa 0x20ea00fc41f01d6))))) (q (q (q (q (w 0x7a014c11d0852 0x7e0758065013a 0x19d439981e30801 0x1cca02ac0110e4e) (w 0x4439386750086 0xa0420c810c8087 0xafc45f886b0b4e 0xeac03a807d02a2)) (q (w 0x84c0688009077a 0x1b6436486e302d2 0x436e80110da6 0x844ac4009803e) (w 0x1b8c0b482810d1a 0xdc4086405d8002 0x115402e802109e2 0x140436481690062))) (q (q (w 0x1b4c371807d000e 0x193c31f86230b4e 0x2e3c1cd863300ea 0x7c00080110012) (w 0x1404026803c8043 0x23400f802b000e 0x212c48540318012 0x841a283bd045e)) (q (w 0x19b41ab86f90012 0x4400086d30062 0x2420086de8013 0x1b4c01886f90cda) (w 0x62000c0010022 0x130426c88c5053a 0x86c3f58085003a 0x58a004c051028e)))) (q (q (q (w 0x21ac02c8035031a 0x22fc2fa87ab106e 0xef41dd839b0756 0x7c280828b02aa) (w 0x98a00cc001000e 0xeac05a8837026a 0x24230828b0032 0x401581470152)) (q (w 0x182004c01f020a 0x7bc073823d01e6 0x169c2ce83fb048a 0x7405480b500ea) (w 0x1404082804b1336 0x40048007003e 0x1a9412c82828013 0x55400a40198f0e))) (q (q (w 0x7c0008009003b 0x1a6424a84428043 0x30fc12c86a30cd2 0x5a41de8545105a) (w 0x240ec801f0022 0x1440ac40098042 0x2c2008c147012a 0xd408a80830146)) (q (w 0xeac2fa883710d6 0x46c0b480770776 0x7c00080090516 0x6446580348043) (w 0x169c0ec801702c6 0x84008811b00ea 0x7c28080090516 0x62008c001000e))))))) (q (q (q (q (q (q (w 0x15142d382450b8a 0x138a00bc075071e 0xaa424784931642 0x22fc015804f014a) (w 0x5a41dd8a03077a 0x5fc00c4021803e 0x6ec09d80210086 0x9c012807b029e)) (q (w 0x2ec54580fd0076 0x212c41685a7002a 0x4141de8075117e 0x4004801d03b2) (w 0x1da00cc011003e 0x5c02a40218052 0x76400c80150042 0x40048011003a))) (q (q (w 0x6003801f0a02 0x4bc000400784be 0x4604480008013 0x1e1c5d9858f1669) (w 0x5e03a863f0e42 0x200cc0b90001 0x654000401d8412 0x860668000803f)) (q (w 0x2012c0c50001 0x9ac0004029818e 0xf606080008063 0x2021c26d0001) (w 0x9cc000404b84e2 0x13e1058000809b 0x2028c2770001 0x2d940004055816e)))) (q (q (q (w 0x176067800080b3 0x2030c0630001 0xe4c000406381ba 0x1a60b0800080cb) (w 0x203ec26f0001 0x3ec000407f81de 0x22623280008107 0x2045c0f50001)) (q (w 0x54c000408d829a 0x2760908000812f 0x2051c1410001 0x524000407180e2) (w 0x2be06a8000814f 0x2058cacd0001 0x122c000400f801e 0x2de4378000816b))) (q (q (w 0x205cc2fb0001 0x57c000406f80de 0x605080008177 0x4e2003c007027d) (w 0x192433940a18166 0x2c403080a08167 0x28602f871e80c3 0x2434060c5e50e8d)) (q (w 0x1d5a062c38906ea 0x4b408440c788ea 0x1044214827f15e2 0x1340588061004e) (w 0xbfa031c01100c6 0x17c36f40b18452 0x66c057405f8dba 0x28439040c98022))))) (q (q (q (q (w 0x284019805e8143 0x2140bb80c90152 0xe245ef80c280bf 0x1c8c17b87208143) (w 0x28405483c10312 0x1b8a02fc0c900be 0x1d431f805f018e 0x2a4019850a80bf)) (q (w 0x8406440338192 0x32401180ba8143 0x2c605880428177 0xc24283863d0ca1) (w 0x1b5c065832306da 0x118402f80330da6 0x1d431f83bb0bea 0x2ec06480a90142))) (q (q (w 0x9410940338012 0x1404126835e80bf 0x121433640a183de 0x24425e86d3013a) (w 0x22c004803b0142 0x14040b480710002 0xf410940718066 0x1c603880330117)) (q (w 0x1d32050c09f02c9 0x24c3ab87670556 0x14040b48017049a 0x11f401c80750c7e) (w 0x17d400c80a900be 0x2401981690776 0x274016400980e2 0x2ba00bc6dd0dc6)))) (q (q (q (w 0x7bc4f78011049a 0x190c3118017085a 0xac031838f00ea 0x1184019850102d2) (w 0x2a016c00900e2 0xec21681ef0062 0x188c00b80910a6a 0x941c780750c86)) (q (w 0x2401680a90426 0x5a4280807108c2 0x1b4a004c0330056 0x22005c6dd023e) (w 0xbbc32a40098146 0x243a016c59b0b46 0x2400080890712 0x15c41344001810a))) (q (q (w 0x401e82130063 0x4402d80608003 0x4403580ae8067 0x9c030405b8056) (w 0x16c0088089077e 0x15f433d405b8012 0x1041ab843480c7 0x2bc015806a8083)) (q (w 0x27c055806480d7 0x104031806900cb 0x2c02681ef08fe 0x2241cd863300d6) (w 0x4019805b0022 0x17c01880338012 0x3c42c440318066 0x73425d803b007e)))))) (q (q (q (q (q (w 0x2a41dd8547044a 0x44201fc0110066 0x24019803f0056 0x2e397800a807f) (w 0x91400587fd0781 0x2a41c785b1050a 0x4018803f0066 0xf4019400b8012)) (q (w 0x2c00b810b006a 0x2e00080750c46 0x1d7200bc8f50921 0x3040ed802d02ae) (w 0x8401e803508be 0x17d405483c100f6 0xcc1de87cf0776 0x2c0f78017007e))) (q (q (w 0x23ec01c402d8002 0xac0b4805f018a 0x7bc01f8017005a 0xe6c3e786330016) (w 0x401980a9077a 0x13c1d280b08017 0x423080090016 0x4402640018022)) (q (w 0x15c11d80868017 0x24008800b00fe 0x600080290002 0x2ca004c0a10179) (w 0x2c0f7838f0c16 0x184034813b001e 0x4402581a50946 0x7341fe850a802f)))) (q (q (q (w 0x7400b8139017a 0x64030800f0016 0x4e2007c0010022 0x3c10980510012) (w 0x4400c801d0096 0x30c004c0010016 0x2404585710022 0x2c4426f84528013)) (q (w 0x8e40138055118a 0x6945e685a906de 0x19419581cd0096 0x21405381270946) (w 0x254071835100ba 0x17401180010012 0x24071809506a2 0x44053400b8002))) (q (q (w 0x24071800b009e 0x107463740018002 0x2004c6d70d56 0x2e20f80018146) (w 0x3e0f781770099 0x461de884b0375 0x5e3a380370ea5 0x74a00cc2130015)) (q (w 0x7cc1b484f108aa 0x124193401d84f6 0x40c1a6801d0047 0x146c19082a907ba) (w 0xba405a836d020a 0x280c2e9842914c2 0x5a41cd86330776 0x114c1d0835c803b))))) (q (q (q (q (w 0xac0828327069a 0x3c313402d85d2 0xb40ec81f30022 0xeec2e9801d01d2) (w 0x2d4214836d14c2 0x4005805f0426 0x1b8415586a4801f 0x10a00ec1690056)) (q (w 0x11540f7817708ee 0x70c00e83af0022 0x1ddc34e850903b2 0x43c0b480750c7e) (w 0x1c240058001001e 0x39400b401d8016 0x11a400e804901d2 0x4007839b0c66))) (q (q (w 0x11e400581690056 0xd340118708801f 0xd7417483a10206 0x6401280b5077e) (w 0xac08283bb0ba6 0x1a7200bc0010016 0x20404786a3000a 0x280c2e987770006)) (q (w 0x18cc23483bb0bea 0x1e401581690736 0x400b838f0b06 0x2c384800b001e) (w 0x42007c045000b 0xaa444d401183b2 0x5940b4836502de 0x3c00580050356)))) (q (q (q (w 0x1a34394895a800b 0x1403a863f0dc6 0x266c002c00b02d2 0x3e4cd81288017) (w 0x5200bc001000a 0x9c26081a9186a 0x2c07f801f0036 0x5c082800500b2)) (q (w 0x132459b848c802b 0x7640a7802f0276 0xc05282a90076 0xac03e835100f6) (w 0x41407f800b01fa 0x160c1dd8a03000a 0x403a8623071e 0x2dc00b8169002a))) (q (q (w 0xa40028017020a 0x2640394003800a 0x1ec0548096800b 0x234000801301e2) (w 0x23400080490006 0x2005c5310006 0x2e3c000816b0b6a 0x113c08940138006)) (q (w 0x9421480b9071a 0xcc4082821302ca 0xc94009800300ee 0x164a002c003000a) (w 0x23a43bb8c0f0562 0x5a42808709064a 0x4002825b0056 0x20c00f8476800b)))))))) (q (q (q (q (w 0x362009c0030662 0x4200ac0050016 0x5dc000808d0092 0x303c029800300de) (w 0x4c00a81690426 0x2e440034005800a 0x400185b50e2a 0x142a003c00d064a)) (q (w 0x1c0568001061e 0x64422d830a800f 0xa7c24c83370c0e 0x1a740a182d505de) (w 0x248c03680470906 0xd7c2e98a030c86 0xe3c1d581bf0a6a 0x43c34f86a50776))) (q (q (w 0xc9402488e902e2 0x84c28081650e12 0xc003802b02d2 0x13b2003c001000a) (w 0xeec0f78a03098a 0xc943bb865b06c6 0x92c213802b02d2 0xc003868d0d9a)) (q (w 0x2c397861e800f 0xc02780010056 0x26c04b400b800e 0x574000400d8006) (w 0x1a72008c003011a 0x43c02f86a50786 0x234000801102d2 0x2c00680a90006)))) (q (q (w 0x22008c005000e 0xeec2fa803d0042 0x2c00680a90022 0x2002c005000e) (w 0x2003c8e900ce 0x260028029001e 0xa400180bf0111 0x140038009020a)) (w 0x2344748066800b 0xc00080050652 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1259,(R Z2300 u61 61),Z3756⟩,⟨Z519,(R u32 Z1623 32),(R (R Z2620 u55 55) u59 59),Z3911⟩,⟨(R (R Z775 u95 95) u111 111),Z1892,(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨(R Z1044 u5 5),Z2089,Z3540,Z4155⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R u82 Z1325 82),(R u62 Z2349 62),Z3823⟩,⟨Z584,(R u98 Z1737 98),(R u56 Z2665 56),(R Z3933 u76 76)⟩,⟨(R u112 Z818 112),(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),Z4045⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3595,(R u82 Z1107 82)⟩⟩,⟨⟨Z309,(R (R Z1392 u95 95) u123 123),(R Z2404 u48 48),Z3859⟩,⟨(R u69 Z652 69),Z1789,(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z926,Z1991,Z3331,Z4093⟩,⟨Z1161,Z2183,Z3642,Z1161⟩⟩,⟨⟨Z400,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2537 u81 81) u97 97),Z3883⟩,⟨Z724,(R u98 Z1837 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3978⟩,⟨(R u18 Z985 18),Z2041,Z3488,(R Z4122 u124 124)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2231,Z3706,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1268,Z2311,Z3774⟩,⟨Z525,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨Z779,Z1905,(R u62 Z2966 62),Z4028⟩,⟨(R u69 Z1057 69),Z2102,Z3560,(R Z4165 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1332 82),(R u112 Z2359 112),Z3829⟩,⟨Z618,Z1746,Z2700,(R (R Z3938 u76 76) u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4054⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3615,(R u82 Z1120 82)⟩⟩,⟨⟨Z320,(R u32 Z1399 32),(R u112 Z2476 112),Z3864⟩,⟨(R u69 Z659 69),Z1799,(R u62 (R u56 Z2755 56) 62),Z3961⟩,⟨Z938,(R (R Z2009 u111 111) u119 119),Z3339,Z4106⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3665,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1481,(R u34 (R u18 Z2551 18) 34),(R Z3895 u76 76)⟩,⟨Z729,Z1852,Z2912,Z3985⟩,⟨(R u82 Z999 82),(R u112 Z2055 112),Z3496,Z4128⟩,⟨(R (R Z1232 u96 96) u120 120),(R u112 Z2250 112),Z3721,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1286 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3789⟩,⟨Z531,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨(R u32 Z785 32),(R u34 Z1917 34),(R u62 Z2977 62),Z4034⟩,⟨Z1064,(R (R Z2116 u73 73) u97 97),Z3575,Z1064⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1363 u31 31) u59 59),(R u112 Z2370 112),Z3835⟩,⟨Z628,Z1763,(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R u82 Z909 82),Z1971,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4059⟩,⟨Z1130,Z2170,Z3619,Z1130⟩⟩,⟨⟨Z334,(R u32 Z1406 32),(R u128 (R u112 Z2481 112) 128),Z3874⟩,⟨Z671,(R u34 Z1810 34),(R u56 Z2769 56),Z3967⟩,⟨Z950,Z2015,Z3437,Z4111⟩,⟨(R u56 Z1186 56),Z2205,Z3684,(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨(R Z748 u31 31),(R Z1874 u5 5),(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1009 82),Z2067,Z3506,Z4142⟩,⟨Z1236,Z2277,Z3735,Z1236⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R Z1311 u30 30),(R u62 Z2335 62),Z3801⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R u34 Z1719 34),(R u56 Z2654 56),(R Z3928 u76 76)⟩,⟨(R u32 Z794 32),(R u98 Z1937 98),(R (R Z3017 u124 124) u126 126),Z4040⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3589,(R u18 Z1077 18)⟩⟩,⟨⟨Z288,Z1369,(R u63 Z2398 63),Z3848⟩,⟨Z637,Z1769,Z2736,Z3950⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1983 u55 55),Z3323,Z4081⟩,⟨(R (R Z1151 u31 31) u55 55),Z2175,Z3635,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z341 69),(R u32 Z1413 32),Z2511,Z3879⟩,⟨Z720,(R u98 Z1827 98),(R (R Z2805 u120 120) u126 126),Z3973⟩,⟨(R (R Z966 u67 67) u81 81),(R u56 Z2027 56),Z3463,Z4117⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2221 u111 111) u123 123),Z3694,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z1548 u96 96) u126 126),Z2594,Z3906⟩,⟨Z755,(R u69 Z1882 69),Z2947,Z4017⟩,⟨Z1025,Z2080,Z3525,Z4148⟩,⟨Z1247,Z2287,Z3745,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1260,(R Z2302 u61 61),Z3763⟩,⟨Z520,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2623,Z3912⟩,⟨(R (R Z776 u95 95) u111 111),(R u69 Z1893 69),(R Z2962 u123 123),Z4024⟩,⟨(R Z1046 u5 5),Z2091,Z3543,(R Z4156 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R u82 Z1328 82),(R Z2351 u48 48),Z3826⟩,⟨Z586,(R u98 Z1739 98),Z2671,(R Z3934 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),(R (R Z3094 u59 59) u64 64),(R Z4048 u124 124)⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3596,(R u82 Z1109 82)⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),(R u112 Z2472 112),Z3860⟩,⟨(R u69 Z653 69),(R (R Z1794 u67 67) u97 97),(R Z2751 u125 125),Z3956⟩,⟨Z934,(R (R Z2005 u111 111) u119 119),Z3333,(R Z4099 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2185,Z3644,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z401,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3884⟩,⟨Z725,(R u98 Z1838 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3979 u124 124)⟩,⟨Z995,(R u112 Z2042 112),Z3489,Z4125⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2233,Z3716,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨Z528,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z2642 u119 119) u123 123),(R Z3918 u76 76)⟩,⟨(R u32 Z780 32),(R u34 Z1906 34),Z2968,Z4029⟩,⟨Z1058,(R (R Z2112 u73 73) u97 97),Z3564,Z1058⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1341,Z2362,Z3830⟩,⟨Z621,Z1751,Z2710,Z3940⟩,⟨(R u18 (R Z900 u2 2) 18),Z1959,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4055⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3616,(R u82 Z1121 82)⟩⟩,⟨⟨(R u69 Z328 69),(R u32 Z1400 32),(R u128 (R u112 Z2477 112) 128),Z3866⟩,⟨Z660,(R u34 Z1800 34),(R u56 Z2756 56),Z3963⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),Z3341,Z4107⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3668,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),Z1490,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨Z731,Z1854,Z2920,Z3989⟩,⟨(R u82 Z1000 82),(R Z2060 u120 120),Z3498,Z4130⟩,⟨(R (R Z1233 u96 96) u120 120),(R u112 Z2254 112),Z3722,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z146,Z1288,(R Z2327 u125 125),Z3791⟩,⟨Z532,(R u34 (R u1 Z1669 1) 34),Z2647,(R Z3923 u76 76)⟩,⟨Z788,(R u34 Z1922 34),(R u62 Z2978 62),Z4036⟩,⟨(R u69 Z1065 69),Z2117,Z3577,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1364 u31 31) u59 59),(R Z2380 u126 126),Z3837⟩,⟨Z630,Z1764,(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨(R u82 Z910 82),Z1973,Z3317,Z4060⟩,⟨Z1132,Z2171,Z3620,Z1132⟩⟩,⟨⟨Z335,(R u32 Z1407 32),(R u112 (R Z2483 u111 111) 112),Z3875⟩,⟨(R Z694 u30 30),(R u34 Z1811 34),Z2789,Z3969⟩,⟨Z952,(R u56 Z2017 56),Z3451,(R Z4112 u124 124)⟩,⟨(R u32 Z1187 32),Z2211,Z3686,(R u32 Z1187 32)⟩⟩,⟨⟨Z460,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨(R Z749 u31 31),(R Z1877 u5 5),(R (R Z2934 u59 59) u61 61),Z4005⟩,⟨(R u82 Z1010 82),Z2070,Z3510,Z4143⟩,⟨Z1239,Z2278,Z3738,Z1239⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1316 82),(R u62 Z2337 62),Z3803⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R u34 (R Z1729 u2 2) 34),Z2655,(R Z3929 u76 76)⟩,⟨Z805,(R u98 Z1942 98),Z3085,Z4042⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3591,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1381,(R u63 Z2399 63),Z3849⟩,⟨(R u69 Z646 69),Z1777,Z2745,Z3951⟩,⟨Z917,(R Z1984 u55 55),Z3325,Z4083⟩,⟨(R (R Z1153 u31 31) u55 55),Z2177,Z3637,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z342 69),Z1414,Z2512,Z3880⟩,⟨Z721,(R u98 Z1828 98),(R u56 Z2871 56),Z3974⟩,⟨(R (R Z967 u67 67) u81 81),(R u56 Z2030 56),Z3464,Z4118⟩,⟨(R u56 Z1192 56),(R (R Z2222 u111 111) u123 123),Z3697,(R u56 Z1192 56)⟩⟩,⟨⟨Z512,(R (R Z1549 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z761,Z1886,Z2958,Z4018⟩,⟨Z1027,Z2083,Z3536,(R Z4149 u124 124)⟩,⟨Z1248,Z2294,Z3747,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1262,Z2307,Z3765⟩,⟨Z522,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2630,Z3913⟩,⟨Z777,(R u69 Z1894 69),(R (R Z2964 u123 123) u125 125),Z4026⟩,⟨Z1051,Z2093,Z3553,Z4159⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u82 Z1329 82),(R u112 Z2356 112),Z3827⟩,⟨Z588,(R u98 Z1740 98),(R Z2696 u120 120),(R Z3935 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),(R (R Z3096 u59 59) u64 64),Z4051⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3613,(R u82 Z1113 82)⟩⟩,⟨⟨Z317,Z1394,(R u128 (R u112 Z2473 112) 128),Z3861⟩,⟨Z654,(R (R Z1795 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨Z935,(R Z2006 u111 111),Z3335,Z4103⟩,⟨(R Z1178 u119 119),(R Z2191 u59 59),Z3651,(R Z1178 u119 119)⟩⟩,⟨⟨Z402,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3885⟩,⟨Z726,(R u98 Z1839 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3981⟩,⟨(R u82 Z997 82),(R u112 Z2046 112),Z3491,Z4126⟩,⟨Z1211,Z2239,Z3718,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1282 u73 73) u81 81),(R Z2324 u111 111),Z3786⟩,⟨Z529,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),(R Z3919 u76 76)⟩,⟨Z782,(R u34 Z1910 34),Z2969,Z4031⟩,⟨(R u69 Z1059 69),(R (R Z2114 u73 73) u97 97),Z3572,(R u69 Z1059 69)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1343,Z2364,Z3832⟩,⟨Z622,Z1752,Z2719,Z3941⟩,⟨(R u82 Z906 82),Z1960,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4057⟩,⟨Z1126,(R u98 Z2160 98),Z3617,Z1126⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1401 32),(R u128 (R u112 Z2478 112) 128),Z3868⟩,⟨(R u69 Z664 69),(R u34 Z1801 34),(R u62 (R u56 Z2767 56) 62),Z3964⟩,⟨Z941,Z2011,Z3424,Z4108⟩,⟨Z1182,Z2198,Z3670,Z1182⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨Z735,Z1860,Z2921,Z3993⟩,⟨(R u82 Z1007 82),Z2064,Z3500,(R Z4131 u124 124)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2273 u76 76) u124 124),Z3724,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z158,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3792⟩,⟨Z536,(R u34 Z1714 34),(R u56 Z2652 56),(R Z3924 u76 76)⟩,⟨(R u32 Z789 32),(R u98 Z1932 98),Z2989,Z4038⟩,⟨(R u69 Z1069 69),(R u34 Z2119 34),Z3578,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1366 u31 31) u59 59),(R u63 Z2394 63),Z3839⟩,⟨Z631,Z1765,(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨(R u82 Z912 82),(R Z1979 u55 55),Z3318,(R Z4063 u124 124)⟩,⟨Z1135,Z2172,Z3632,Z1135⟩⟩,⟨⟨Z336,(R u32 Z1411 32),Z2488,Z3876⟩,⟨Z707,(R u34 Z1813 34),(R (R Z2800 u120 120) u126 126),Z3970⟩,⟨Z961,Z2018,Z3460,Z4114⟩,⟨(R u56 Z1189 56),(R (R Z2217 u111 111) u123 123),Z3688,(R u56 Z1189 56)⟩⟩,⟨⟨Z471,Z1532,(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨(R Z750 u31 31),Z1880,(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨(R u82 Z1011 82),Z2076,Z3517,Z4144⟩,⟨Z1241,Z2281,Z3739,Z1241⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1319 82),(R u62 Z2339 62),Z3806⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u98 Z1735 98),Z2656,(R Z3930 u76 76)⟩,⟨(R u112 Z807 112),(R u98 Z1943 98),Z3086,Z4043⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3593,(R u18 Z1089 18)⟩⟩,⟨⟨Z307,(R (R Z1389 u95 95) u123 123),(R u63 Z2401 63),Z3854⟩,⟨Z647,Z1778,(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨Z922,Z1985,Z3327,Z4087⟩,⟨(R (R Z1154 u31 31) u55 55),Z2179,Z3639,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z346,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2513,Z3881⟩,⟨Z722,(R u98 Z1829 98),(R u56 Z2872 56),Z3975⟩,⟨Z970,(R Z2033 u48 48),Z3465,Z4119⟩,⟨(R u32 Z1196 32),Z2223,Z3699,(R u32 Z1196 32)⟩⟩,⟨⟨Z515,(R (R Z1550 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R (R Z773 u95 95) u111 111),(R u69 Z1887 69),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨Z1032,Z2086,Z3538,(R Z4150 u124 124)⟩,⟨Z1251,(R Z2297 u61 61),Z3749,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1265,Z2309,Z3773⟩,⟨Z524,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2636,Z3915⟩,⟨Z778,(R u69 Z1898 69),Z2965,Z4027⟩,⟨Z1053,Z2096,Z3559,(R Z4160 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1331 82),(R u112 Z2357 112),Z3828⟩,⟨Z590,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2699 u120 120) u124 124),(R Z3937 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,(R u62 Z3194 62),Z4053⟩,⟨(R u82 Z1115 82),(R u98 Z2152 98),Z3614,(R u82 Z1115 82)⟩⟩,⟨⟨Z318,(R u32 Z1395 32),(R u128 (R u112 Z2475 112) 128),Z3862⟩,⟨(R u69 Z658 69),(R (R Z1796 u67 67) u97 97),Z2753,(R Z3959 u124 124)⟩,⟨Z937,(R (R Z2008 u111 111) u119 119),Z3337,Z4104⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),Z3661,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z403,(R (R Z1473 u31 31) u61 61),Z2541,Z3886⟩,⟨Z728,(R u98 Z1841 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3983⟩,⟨(R u82 Z998 82),(R u112 Z2052 112),Z3495,Z4127⟩,⟨Z1214,Z2243,Z3719,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1285 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3787⟩,⟨Z530,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),(R Z3920 u76 76)⟩,⟨(R u32 Z783 32),(R u34 Z1916 34),(R u62 Z2971 62),(R Z4032 u124 124)⟩,⟨(R u69 Z1063 69),(R (R Z2115 u73 73) u97 97),Z3574,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z244 69),Z1344,(R u112 Z2368 112),Z3833⟩,⟨Z625,Z1754,(R (R Z2721 u55 55) u61 61),Z3943⟩,⟨(R u82 Z907 82),Z1963,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4058⟩,⟨Z1129,(R u98 Z2163 98),Z3618,Z1129⟩⟩,⟨⟨(R u69 Z330 69),Z1404,(R u128 (R u112 Z2480 112) 128),Z3873⟩,⟨(R Z667 u73 73),(R u34 Z1802 34),(R u62 (R u56 Z2768 56) 62),Z3965⟩,⟨Z948,(R u56 Z2014 56),Z3434,Z4109⟩,⟨(R u32 Z1184 32),Z2200,Z3680,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3898⟩,⟨(R Z747 u31 31),Z1866,Z2922,Z3995⟩,⟨(R u82 Z1008 82),Z2065,Z3505,Z4141⟩,⟨Z1235,Z2276,Z3733,Z1235⟩⟩⟩,⟨⟨⟨Z159,(R u18 Z1303 18),Z2329,Z3800⟩,⟨Z557,(R u34 Z1715 34),(R u56 Z2653 56),(R Z3926 u76 76)⟩,⟨(R u32 Z791 32),(R u98 Z1936 98),Z3001,Z4039⟩,⟨Z1076,(R u34 Z2122 34),Z3579,Z1076⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3841⟩,⟨Z634,Z1768,Z2732,Z3949⟩,⟨(R u82 Z914 82),(R Z1982 u55 55),Z3319,Z4079⟩,⟨Z1141,Z2174,Z3633,Z1141⟩⟩,⟨⟨(R u69 Z340 69),(R u32 Z1412 32),Z2499,Z3877⟩,⟨Z719,(R u98 Z1826 98),(R (R Z2801 u120 120) u126 126),Z3971⟩,⟨(R (R Z964 u67 67) u81 81),(R u56 Z2021 56),Z3462,Z4116⟩,⟨(R u32 Z1190 32),(R (R Z2219 u111 111) u123 123),Z3691,(R u32 Z1190 32)⟩⟩,⟨⟨Z472,Z1534,(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨Z751,Z1881,(R (R Z2938 u59 59) u61 61),(R Z4013 u124 124)⟩,⟨Z1023,Z2077,Z3521,Z4147⟩,⟨Z1242,Z2283,Z3741,Z1242⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u82 Z1323 82),(R u62 Z2348 62),Z3809⟩,⟨Z572,(R u98 Z1736 98),(R u56 Z2664 56),(R Z3932 u76 76)⟩,⟨(R u112 Z812 112),(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨(R u82 Z1103 82),(R u34 Z2137 34),Z3594,(R u82 Z1103 82)⟩⟩,⟨⟨Z308,(R (R Z1390 u95 95) u123 123),(R u63 Z2402 63),Z3858⟩,⟨Z648,Z1780,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨Z924,Z1988,Z3328,Z4091⟩,⟨(R (R Z1155 u31 31) u55 55),Z2181,Z3641,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z362,Z1447,Z2525,Z3882⟩,⟨Z723,(R u98 Z1836 98),(R u56 Z2878 56),Z3976⟩,⟨(R u18 Z981 18),(R u112 Z2039 112),Z3467,Z4121⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2226,Z3703,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z518,(R (R Z1552 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),Z3910⟩,⟨(R (R Z774 u95 95) u111 111),(R u69 Z1888 69),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨Z1038,Z2088,Z3539,Z4153⟩,⟨Z1256,(R Z2299 u61 61),Z3752,Z1256⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
