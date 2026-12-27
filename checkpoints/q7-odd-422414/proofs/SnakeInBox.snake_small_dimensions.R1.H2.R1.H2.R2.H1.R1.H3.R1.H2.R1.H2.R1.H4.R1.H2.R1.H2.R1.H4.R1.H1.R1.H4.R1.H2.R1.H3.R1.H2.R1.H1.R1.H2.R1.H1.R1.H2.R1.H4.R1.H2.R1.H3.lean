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
private def s2539050 : Store4 := (node (node (node (node (node (lf 155655) (lf 1396146124410372118) (lf 121510733455517) (lf 3473755)) (node (lf 14228553877) (lf 5436416071) (lf 127558852821190) (lf 3359103)) (node (lf 2214846481) (lf 113813011087502) (lf 1099011914909499570) (lf 117658348077086)) (node (lf 129204361732267) (lf 12617996333166656798742) (lf 3309863) (lf 15435874371))) (node (node (lf 1400975) (lf 8120639529) (lf 6376054863) (lf 3359079)) (node (lf 14362787991) (lf 50033081294923) (lf 136904835670185) (lf 117657408552976)) (node (lf 417827) (lf 123709085573321) (lf 1693419988130267224) (lf 15033172003)) (node (lf 26941189349415) (lf 66526426882121) (lf 3424567) (lf 15369683030))) (node (node (lf 25840603750407) (lf 401441) (lf 15101272225) (lf 3375473)) (node (lf 120409073901723) (lf 15772377291) (lf 129758144315562) (lf 13825064984)) (node (lf 56628003266567) (lf 102158438020455122562727954) (lf 2031840) (lf 128654538260526)) (node (lf 401455) (lf 1794139) (lf 3260741) (lf 133055940280416))) (node (node (lf 44532435656719) (lf 47834058006599) (lf 958565) (lf 3252619)) (node (lf 10551960966121102983190) (lf 15906480269) (lf 202317119488048) (lf 13825704014)) (node (lf 7046897705) (lf 16443416787) (lf 3244303) (lf 13825949774)) (node (lf 133603213615283) (lf 990912328639266970) (lf 3244369) (lf 133603213615283)))) (node (node (node (lf 2617368583) (lf 100617327796375) (lf 1008927827197329612) (lf 3211615)) (node (lf 30238650343447) (lf 7047094345) (lf 127008761233574) (lf 3473791)) (node (lf 53328528744465) (lf 53331750412361) (lf 66528306159701) (lf 15369224222)) (node (lf 12550791339) (lf 119311441649815) (lf 3326251) (lf 117661569302606))) (node (node (lf 1663147) (lf 136901614297257) (lf 1843297) (lf 3506535)) (node (lf 84628054252200188107210772) (lf 12175256455500821782594) (lf 59930565173323) (lf 15369109520)) (node (lf 1482921) (lf 123709085524113) (lf 16712114409) (lf 16241279011)) (node (lf 1360113478899417102) (lf 66526963769417) (lf 3326265) (lf 136353804124246))) (node (node (lf 10671497359) (lf 614467) (lf 63229100089443) (lf 3482023)) (node (lf 990879889489084564) (lf 6241755211) (lf 7315742797) (lf 827416)) (node (lf 88859811120682653817520134) (lf 133605361377491) (lf 3227907) (lf 12214362166)) (node (lf 97318524526737) (lf 51133398278171) (lf 3211591) (lf 16241279077))) (node (node (lf 7674566190327676371080) (lf 56630151012359) (lf 2007269) (lf 3449251)) (node (lf 88521357615255) (lf 43435743043599) (lf 1666395641519816786) (lf 1278053)) (node (lf 15637749927) (lf 16443482325) (lf 3359007) (lf 1523813)) (node (lf 12416622771) (lf 120410617757850) (lf 3342675) (lf 12416622771)))) (node (node (node (lf 4765048839) (lf 100617260679318) (lf 1008927826794610844) (lf 3440993)) (node (lf 47830836371475) (lf 15638012103) (lf 7047274537) (lf 10470162448)) (node (lf 123705863954589) (lf 5436465169) (lf 136905641320661) (lf 136350046027806)) (node (lf 1053944579064430763) (lf 118761685827734) (lf 3457327) (lf 15369617486))) (node (node (lf 13758603405) (lf 102816283967642) (lf 12986944728738600452128) (lf 3342697)) (node (lf 10671595675) (lf 129206509478091) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 1876149) (lf 1728595) (lf 1121530463204868280) (lf 11677491246)) (node (lf 96768768688294) (lf 103972048106303450790821912) (lf 3440961) (lf 126458467762266))) (node (node (lf 113810124972175) (lf 1679561) (lf 133606435250403) (lf 3391859)) (node (lf 1302559) (lf 6241755149) (lf 130307430383788) (lf 16241279000)) (node (lf 127005875364007) (lf 133055538446547) (lf 3326211) (lf 123157516910646)) (node (lf 97318457376912) (lf 12765570287955625001034) (lf 3195211) (lf 133056342933606))) (node (node (lf 7674638256168252833928) (lf 118211393167559) (lf 57731273252903) (lf 3187075)) (node (lf 87971601793174) (lf 12322848423038629232654) (lf 134706483716307) (lf 16241623154)) (node (lf 15637881001) (lf 52232775721043) (lf 3522847) (lf 16241868914)) (node (lf 16443154581) (lf 6510321755) (lf 3473751) (lf 16443154581)))) (node (node (node (lf 1269901) (lf 8120639543) (lf 6510338079) (lf 3539297)) (node (lf 47832447049751) (lf 14027399305) (lf 8121032745) (lf 100065222246416)) (node (lf 123156108132496) (lf 6510223377) (lf 1117027413064843444) (lf 548899)) (node (lf 15906250925) (lf 66526426882133) (lf 3277107) (lf 136353267253326))) (node (node (lf 43431850270727) (lf 102816283967642) (lf 15101305041) (lf 3457387)) (node (lf 14698127515) (lf 15772262603) (lf 130307900137643) (lf 11677319192)) (node (lf 56628003282983) (lf 50033618214931) (lf 893021) (lf 123156980039726)) (node (lf 1450033) (lf 136904298930391) (lf 3547567) (lf 15033213024))) (node (node (lf 13892968591) (lf 1876173) (lf 1876069) (lf 3539315)) (node (lf 52229017165847) (lf 14832771277) (lf 7047094321) (lf 11678220334)) (node (lf 1384489) (lf 6241853525) (lf 3482023) (lf 128655075131446)) (node (lf 1378131176212152338) (lf 121510733439179) (lf 3440975) (lf 136355683172466))) (node (node (lf 5570224147) (lf 117661570236615) (lf 1612345298024710182) (lf 3416479)) (node (lf 1318945) (lf 114363102478534) (lf 134156727894226) (lf 100066161770526)) (node (lf 163830319898658) (lf 48934106488855) (lf 3260709) (lf 14630469699)) (node (lf 30239992635415) (lf 6510321741) (lf 3211609) (lf 30239992635415))))) (node (node (node (node (lf 548883) (lf 101717107957927) (lf 121510733389981) (lf 3490139)) (node (lf 1237015) (lf 5973286983) (lf 127558852821158) (lf 3383707)) (node (lf 53328528793617) (lf 1712209) (lf 133605831098546) (lf 119857371365406)) (node (lf 12550774955) (lf 12617996332616565440534) (lf 3326247) (lf 15704342595))) (node (node (lf 1663119) (lf 8120639513) (lf 6376054815) (lf 3408231)) (node (lf 48930482233367) (lf 58829174317131) (lf 1049465172316979368) (lf 119856431841296)) (node (lf 811043) (lf 114912858284177) (lf 1693419988130267192) (lf 1876003)) (node (lf 26941189316623) (lf 66526426882073) (lf 3473719) (lf 126458199326806))) (node (node (lf 43432789794823) (lf 3825606689) (lf 15101206689) (lf 3408241)) (node (lf 14698373275) (lf 1053962173398221003) (lf 129207784521898) (lf 14362001432)) (node (lf 56628540137479) (lf 120410953392339) (lf 3162371) (lf 133052584837166)) (node (lf 3288719377) (lf 52233044189267) (lf 3293509) (lf 136354475212896))) (node (node (lf 82209907429036952849055752) (lf 56630151028807) (lf 1876195) (lf 3375481)) (node (lf 10551960966121102983182) (lf 1695823) (lf 1990771) (lf 14362574934)) (node (lf 11879653543) (lf 14295916693) (lf 3490065) (lf 14362820694)) (node (lf 133603213631667) (lf 120960977617050) (lf 3162451) (lf 133603213631667)))) (node (node (node (lf 4764852231) (lf 101167352135846) (lf 1008927827197329564) (lf 3318163)) (node (lf 47830836387863) (lf 7047159881) (lf 1908841) (lf 3506559)) (node (lf 6509830169) (lf 5436465225) (lf 7852679253) (lf 126454441230366)) (node (lf 129205167055019) (lf 118211661586583) (lf 3359023) (lf 119860592590926))) (node (node (lf 909820593553129612) (lf 101717040857256) (lf 53332555800657) (lf 3539303)) (node (lf 1269787) (lf 12175328513094859710530) (lf 59930564976683) (lf 126453501706256)) (node (lf 1876137) (lf 1008921229322191048) (lf 16712114393) (lf 16643981347)) (node (lf 1360113478899384334) (lf 53332287234073) (lf 3350935) (lf 123159932829786))) (node (node (lf 11745239183) (lf 680003) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 990879889489084556) (lf 6241787981) (lf 893005) (lf 1875992)) (node (lf 100617059377319) (lf 119861130461395) (lf 3260675) (lf 113261912113206)) (node (lf 97318524493969) (lf 51133398212635) (lf 3293511) (lf 16242221170))) (node (node (lf 7674638247921714299016) (lf 98530627489893313900199942) (lf 1892455) (lf 3473785)) (node (lf 88521357615247) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 1876124)) (node (lf 12416589993) (lf 14832803989) (lf 3440927) (lf 1876154)) (node (lf 12148170901) (lf 1810525) (lf 3359063) (lf 12148170901)))) (node (node (node (lf 13422952585) (lf 1515577) (lf 6510338139) (lf 3473761)) (node (lf 47832446984211) (lf 13490512009) (lf 66527500755017) (lf 86871082516496)) (node (lf 123705863954577) (lf 6510223437) (lf 136905641320629) (lf 11677319203)) (node (lf 11879686315) (lf 118211594469526) (lf 3506479) (lf 126457662455886))) (node (node (lf 112710479126669) (lf 12550815914) (lf 12986944728738332016672) (lf 3359083)) (node (lf 102815008792731) (lf 13893214411) (lf 1630362445917274154) (lf 1277976)) (node (lf 125356406571176) (lf 50033618231379) (lf 7852630109) (lf 113261375242286)) (node (lf 96768768688270) (lf 123709622509781) (lf 3473729) (lf 128657491050586))) (node (node (lf 113811198713999) (lf 1745097) (lf 128658297356515) (lf 3424627)) (node (lf 18144022454295) (lf 14027432139) (lf 7315726417) (lf 16643981336)) (node (lf 100067236446375) (lf 1744981) (lf 3350935) (lf 12214640694)) (node (lf 97318323159184) (lf 12765570287955625000986) (lf 3244363) (lf 136354877866086))) (node (node (lf 1812111379) (lf 127007486189767) (lf 1612345848116297798) (lf 3219847)) (node (lf 87971601793166) (lf 114912858300615) (lf 134706483716275) (lf 16644276344)) (node (lf 15637749897) (lf 48934106587207) (lf 3178789) (lf 16644522104)) (node (lf 1499191) (lf 6241869909) (lf 3490135) (lf 1499191)))) (node (node (node (lf 1400973) (lf 66524279136297) (lf 6376087639) (lf 3162467)) (node (lf 118209782210711) (lf 15638143177) (lf 108807751456828358694338600) (lf 12483428368)) (node (lf 123156108116112) (lf 101553310987325458780586000) (lf 2039929) (lf 13825064995)) (node (lf 15906218125) (lf 53332287348809) (lf 3309875) (lf 119861129461846))) (node (node (lf 25840603766799) (lf 102816283967642) (lf 123709890896033) (lf 3506539)) (node (lf 120409073885339) (lf 129207314800843) (lf 129207851638955) (lf 12214255640)) (node (lf 56628540153895) (lf 63227757748243) (lf 208914994790492) (lf 11677769774)) (node (lf 3288719401) (lf 136903762043081) (lf 3178821) (lf 15369764960))) (node (node (lf 113811198828687) (lf 1876181) (lf 827491) (lf 3277173)) (node (lf 52229017165839) (lf 15906513101) (lf 202317388120144) (lf 12215091254)) (node (lf 3825541159) (lf 7852466261) (lf 3514795) (lf 133053121708086)) (node (lf 1378164161560985618) (lf 121510733439131) (lf 3457359) (lf 1378164161560985618))) (node (node (lf 3422773267) (lf 126457663258823) (lf 128108608643271) (lf 3441021)) (node (lf 18144022437905) (lf 936862535504150670) (lf 134156727894194) (lf 12483543070)) (node (lf 163834346430498) (lf 52232641470487) (lf 3309861) (lf 15033172035)) (node (lf 1396146674501828646) (lf 123709890978005) (lf 3342681) (lf 1396146674501828646))))) (node (node (node (node (lf 1161964990027153414) (lf 101717107957911) (lf 123709890928797) (lf 3539291)) (node (lf 17044108140563) (lf 7047028807) (lf 1044962122311188646) (lf 3408255)) (node (lf 6509830175) (lf 53331750412365) (lf 2007157) (lf 123155906297886)) (node (lf 129205167038635) (lf 119311441748167) (lf 3162411) (lf 16241279043))) (node (node (lf 1400987) (lf 66524279021593) (lf 6375989279) (lf 3424615)) (node (lf 48932092846103) (lf 58829979623499) (lf 1117020815994978472) (lf 123154966773776)) (node (lf 160535408869410) (lf 123709085573265) (lf 1693419988130136120) (lf 15435874339)) (node (lf 25841409253391) (lf 53332287332377) (lf 3522871) (lf 128657222615126))) (node (node (lf 43433863667727) (lf 175925618933792) (lf 1013430876934635680) (lf 3441009)) (node (lf 720662262378037388) (lf 1679437) (lf 1941613) (lf 14630469656)) (node (lf 88858040197222780681601030) (lf 133605092925651) (lf 3187075) (lf 136351119769646)) (node (lf 401449) (lf 52233044189259) (lf 3342661) (lf 15436914790))) (node (node (lf 114910844690577) (lf 56630687948871) (lf 1908965) (lf 3408249)) (node (lf 10551960966121102950414) (lf 44535523139655) (lf 64329148424243) (lf 14631010394)) (node (lf 12416524455) (lf 14832836821) (lf 3424537) (lf 14631256154)) (node (lf 102266796671155) (lf 120960977551514) (lf 3195219) (lf 102266796671155)))) (node (node (node (lf 2617434119) (lf 101167352135830) (lf 1008927827197264028) (lf 3375457)) (node (lf 47832447000599) (lf 14027399367) (lf 8121032807) (lf 3539327)) (node (lf 6509830161) (lf 6510223439) (lf 8121131093) (lf 128653464518686)) (node (lf 15772016811) (lf 118761685926086) (lf 3408175) (lf 123159127523406))) (node (node (lf 10537279629) (lf 136351858458792) (lf 12986944728738600517712) (lf 3211625)) (node (lf 50029859659795) (lf 12175328519691929477186) (lf 58830516477995) (lf 128652524994576)) (node (lf 1482925) (lf 941365585509941392) (lf 16712114361) (lf 100067235512366)) (node (lf 1360112928808026126) (lf 66526963769369) (lf 3375425) (lf 14630559834))) (node (node (lf 13892722831) (lf 811075) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 990878240020267148) (lf 7315529805) (lf 130307900154029) (lf 15435874328)) (node (lf 127005338443943) (lf 133055269994707) (lf 3285391) (lf 117659958689846)) (node (lf 97318457409704) (lf 52232909905995) (lf 3342663) (lf 16644874360))) (node (node (lf 7674638256168252850316) (lf 98531217785703672605851654) (lf 57731273482311) (lf 3506553)) (node (lf 88521357582479) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 15436316774)) (node (lf 11879653513) (lf 16443416725) (lf 3473695) (lf 15436562534)) (node (lf 16443154611) (lf 53332555817045) (lf 3408215) (lf 16443154611)))) (node (node (node (lf 13423149193) (lf 3825655849) (lf 6510338135) (lf 3490145)) (node (lf 30238650327047) (lf 14564335817) (lf 66527500754985) (lf 9663963152)) (node (lf 123705863938193) (lf 5436448785) (lf 134706483601589) (lf 12214255651)) (node (lf 15906218155) (lf 1777753) (lf 3522863) (lf 128656685744206))) (node (node (lf 1171471) (lf 12550815898) (lf 123709890961617) (lf 3391851)) (node (lf 120407194837147) (lf 129207314784459) (lf 1630361895557480490) (lf 10603446296)) (node (lf 1368103) (lf 63228026200147) (lf 958573) (lf 117659421818926)) (node (lf 96768768655502) (lf 136903762043093) (lf 3506497) (lf 133055537627226))) (node (node (lf 11745353871) (lf 1876169) (lf 133056343867619) (lf 3473779)) (node (lf 18144022454287) (lf 14832738507) (lf 7315726385) (lf 10604478494)) (node (lf 126455515512999) (lf 5973385299) (lf 3416479) (lf 15369420854)) (node (lf 1466419) (lf 12765570287955624935450) (lf 3342667) (lf 133056611369066))) (node (node (lf 1812127763) (lf 127008023060679) (lf 1612345848116297766) (lf 3375485)) (node (lf 87971601760398) (lf 114912858267791) (lf 134706483585203) (lf 10603487262)) (node (lf 8560118009301034123400) (lf 48934106587159) (lf 3195173) (lf 13825065027)) (node (lf 31339772796967) (lf 6241869901) (lf 3539287) (lf 31339772796967)))) (node (node (node (lf 1663117) (lf 66524279136281) (lf 6376087631) (lf 3309923)) (node (lf 12215107735) (lf 15638012041) (lf 136904835915977) (lf 9664225296)) (node (lf 319523) (lf 123709085573325) (lf 66528306077785) (lf 14362001443)) (node (lf 1062946280693907596) (lf 66526963769431) (lf 3359031) (lf 123159664394326))) (node (node (lf 43432789811215) (lf 466993) (lf 15101304993) (lf 3539307)) (node (lf 12550660251) (lf 14698537163) (lf 129758144512202) (lf 1523736)) (node (lf 30239724199943) (lf 63228026183699) (lf 3129438) (lf 15369355310)) (node (lf 3288719401) (lf 1117012018962530504) (lf 3195205) (lf 126458870415456))) (node (node (lf 1187857) (lf 125358554317000) (lf 860261) (lf 3309941)) (node (lf 17044242358287) (lf 15906611405) (lf 202317388120112) (lf 1523868)) (node (lf 3825606697) (lf 14564368595) (lf 3547567) (lf 136351656640566)) (node (lf 102816619602099) (lf 121510733373595) (lf 3490127) (lf 102816619602099))) (node (node (lf 5570256915) (lf 126458200129735) (lf 128108608413863) (lf 3473789)) (node (lf 2214846489) (lf 114363102478478) (lf 134156727763122) (lf 10603749406)) (node (lf 102816082665643) (lf 12617996333166656897094) (lf 3326245) (lf 827459)) (node (lf 1396146674501828630) (lf 123709890977997) (lf 3359067) (lf 1396146674501828630))))) (node (node (node (node (lf 1543626759) (lf 101717107859607) (lf 123709890863261) (lf 3162463)) (node (lf 17044108140551) (lf 5973352521) (lf 127558852591782) (lf 3441023)) (node (lf 2214797329) (lf 5436465229) (lf 8121131123) (lf 10604027934)) (node (lf 15772000427) (lf 119311441748119) (lf 3309867) (lf 16643981379))) (node (node (lf 1663131) (lf 11511308765289750265880) (lf 105784551419033653416149022) (lf 3457383)) (node (lf 48932092846089) (lf 58829979639883) (lf 1925227) (lf 9664503824)) (node (lf 1417385) (lf 123709085556881) (lf 1693419987324829752) (lf 15704342563)) (node (lf 1360113478899417126) (lf 66526426865689) (lf 3211577) (lf 133055269191766))) (node (node (lf 9961593105863934074886) (lf 581699) (lf 1859683) (lf 3457393)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 893035) (lf 15033171992)) (node (lf 88859811084653856798556166) (lf 133605361361107) (lf 3195139) (lf 12483739702)) (node (lf 401425) (lf 51133398278219) (lf 3162439) (lf 15705350250))) (node (node (lf 6493974569610265067656) (lf 47834057990151) (lf 1941733) (lf 3424633)) (node (lf 10551960965571011592206) (lf 44535523106831) (lf 63228563054643) (lf 15033663584)) (node (lf 11342766217) (lf 16443449557) (lf 3244315) (lf 15033909344)) (node (lf 133053390684339) (lf 990912328639266970) (lf 3277139) (lf 133053390684339)))) (node (node (node (lf 4764917767) (lf 101167352037526) (lf 995415378645057692) (lf 3408225)) (node (lf 30238650327059) (lf 14564270279) (lf 7047274569) (lf 9663873040)) (node (lf 88521357631633) (lf 53331750412305) (lf 13724918087124272316500) (lf 133051511095326)) (node (lf 15772115115) (lf 118761685926038) (lf 3440943) (lf 13825253454))) (node (node (lf 13758505101) (lf 102816351084699) (lf 12986944728738600517664) (lf 3309929)) (node (lf 155037179535378) (lf 120410416455883) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 1876141) (lf 1008921229187940496) (lf 16712016089) (lf 12483674158)) (node (lf 97318524477583) (lf 103971162662587912732344344) (lf 3408193) (lf 15369715802))) (node (node (lf 96217938927759) (lf 11953940565911115726914) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 990879889489035404) (lf 7315628109) (lf 130307833233612) (lf 15704342552)) (node (lf 127005875314855) (lf 133055538430163) (lf 3293443) (lf 119858981978166)) (node (lf 97318457409680) (lf 50033349713947) (lf 3162443) (lf 128658296356966))) (node (node (lf 7674638256168252850312) (lf 98531217821732469624815622) (lf 57731273482279) (lf 3539321)) (node (lf 720663361889681550) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 15704752234)) (node (lf 15637815465) (lf 1761367) (lf 3490079) (lf 15704997994)) (node (lf 16443187381) (lf 53332555817037) (lf 3424599) (lf 16443187381)))) (node (node (node (lf 1171597) (lf 3825655833) (lf 6510338127) (lf 3514795)) (node (lf 47830836371463) (lf 15638077641) (lf 8121032777) (lf 95667175669776)) (node (lf 123156108132508) (lf 6510223433) (lf 1103514964915290292) (lf 1523747)) (node (lf 11879686285) (lf 53332287348821) (lf 3162419) (lf 133054732320846))) (node (node (lf 17043571204103) (lf 12550750362) (lf 15101305049) (lf 3441003)) (node (lf 12550643867) (lf 14698520779) (lf 130307900334283) (lf 286744)) (node (lf 30239724216359) (lf 63228026216531) (lf 958557) (lf 119858445107246)) (node (lf 96218677297294) (lf 123709622509769) (lf 3522881) (lf 136354072559706))) (node (node (lf 13892837519) (lf 1745101) (lf 133056612303075) (lf 3506547)) (node (lf 18144022421519) (lf 15906480331) (lf 7315529777) (lf 1277987)) (node (lf 126456052383911) (lf 6241820755) (lf 3449251) (lf 126456051843126)) (node (lf 63225610002451) (lf 12765570287405265141786) (lf 3359055) (lf 136355146301546))) (node (node (lf 3422740499) (lf 127008023109831) (lf 1612345848116068390) (lf 3391869)) (node (lf 87421510402190) (lf 113813078204559) (lf 133605898215603) (lf 95668115193886)) (node (lf 1400875) (lf 52232775720983) (lf 3227941) (lf 14362001475)) (node (lf 31339772698647) (lf 6510321749) (lf 3178841) (lf 31339772698647)))) (node (node (node (lf 1269903) (lf 3825541145) (lf 6376087583) (lf 3342691)) (node (lf 14362591383) (lf 1663051) (lf 136904835915945) (lf 113259361976336)) (node (lf 352291) (lf 114912858316945) (lf 66527500640313) (lf 14630469667)) (node (lf 1433647) (lf 53332287348761) (lf 3408183) (lf 14362124374))) (node (node (lf 43433863553039) (lf 466977) (lf 15101272273) (lf 3285391)) (node (lf 14698143899) (lf 15772278987) (lf 129758144512170) (lf 548888)) (node (lf 56628540203047) (lf 102157552558725185994768402) (lf 2040033) (lf 126455514972206)) (node (lf 3288719377) (lf 1117015867454554312) (lf 3227973) (lf 128657893703776))) (node (node (lf 26940249612303) (lf 1630279) (lf 893029) (lf 3342709)) (node (lf 10551681742394114621454) (lf 14832738445) (lf 202317387923504) (lf 1278019)) (node (lf 7046832169) (lf 14832804051) (lf 3383707) (lf 1523779)) (node (lf 133602945179827) (lf 120960977617098) (lf 3539279) (lf 133602945179827))) (node (node (lf 5570453523) (lf 1646665) (lf 127008828350631) (lf 3539325)) (node (lf 53328528793625) (lf 114363102445710) (lf 1099011914909499570) (lf 113260301500446)) (node (lf 11745468587) (lf 12617996333166656897046) (lf 3162407) (lf 1876035)) (node (lf 1396146674501730326) (lf 123709890977949) (lf 3391835) (lf 1396146674501730326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce23edc3490719 0x1a5a3eec6a50386 0xbaa3efc1c70382 0x11ca3f0c30d082e) (w 0x11d23f1c247049a 0x9723f2c11d0246 0xa3417e47e7852a 0x1f7c27047e98602)) (q (w 0x1fb601d81a88fd7 0x15a23f7c6830c41 0x19a42c745698d06 0x1fce34185ac8fe3) (w 0xbf23fac02105f9 0x1fe602987f7863e 0x9142dbc55d0b6d 0x9142ad85b48ff7))) (q (q (w 0x19a433347fd8ade 0x1912400c5b10fff 0x912333c6670cd2 0x11442404803838e) (w 0x162e341858a900b 0x201e08284190865 0x1832404c48d0a41 0x1a2c29e480b8ad2)) (q (w 0x15bc407c55b101b 0x14f2409c0e51023 0x198c40ac55f0d02 0x20663418662902f) (w 0x201a40dc6830c19 0x1a0c340481d9016 0x14f4410c60d103f 0x198a412c4331047)))) (q (q (q (w 0x202423988278fde 0xc643494829891a 0x20b62ac86269057 0x594106482f88f2) (w 0x207640e80e09063 0x202240fc81f0cc5 0x20642ce4833902e 0x20d61d686c29033)) (q (w 0x148a41bc2bb07bd 0x5a42524839902e 0x20f61a483de9077 0xbfc41fc2d30fcd) (w 0x210e34186409083 0x123429e84e10d02 0x211e01182fe908b 0x212618f832304b9))) (q (q (w 0x9f2425c02701e5 0x15c2426c3010fd2 0x185c2b145718aba 0x213e09f81a68ac7) (w 0x832428c177046d 0x162c320485383c6 0x215e1d186c690ab 0x91242cc1e30465)) (q (w 0x205c292485b8382 0x1644324856c90bb 0x218612f837c90bf 0x218e23c81350421) (w 0x1e6a432c05b0369 0x1eaa433c413082a 0x219e433879d0836 0xf92420c8410601))))) (q (q (q (q (w 0x21a615e8301003e 0x1c0a3f5c48d0fd5 0x1c12435c4130832 0x21b643587ab083e) (w 0x21be08281010d49 0x1ec228fc51f09c1 0xbfa438c79b04ee 0x44c07a4873864a)) (q (w 0x165e338859690eb 0x7ea43bc09b01ed 0xd9c27c48798432 0x146243dc345071e) (w 0x126426e41ef83de 0xa541c841bd837a 0x210c310487d851a 0x1372440c4db10ff))) (q (q (w 0x1234441c5270cce 0x2240724885898e 0x7a40f2488781fe 0x20fe1ae883e9113) (w 0x3ca445c1510905 0x154396488d80b6 0x224630b8614911f 0x225621888938b6a)) (q (w 0x177244bc6490bb5 0x22662c985dd8c2e 0x10c244dc5570b41 0x106c381480b9016) (w 0x227e34185fc913b 0x2e43b248a18c1a 0x154c2e248a3816e 0x229e2be824f114b)))) (q (q (q (w 0xbe2454c32104b9 0xff445448ab84ee 0x22b6343853c9153 0x22be39b805b0f15) (w 0x22c620e84210f35 0x1642459c0570f15 0x16cc0d588b58ab2 0x22e602b878c916f)) (q (w 0x22ee20b84210f39 0x1e2245ec31d04b9 0x1c0245fc6ff0846 0x22fe45f84250842) (w 0x16b4460c6830b39 0x17ba462c1ff1187 0x15ae2b588c78cd2 0x1a22464c6830bd5))) (q (q (w 0x14f42c888cb8c92 0x1652466c1ab0b23 0x233e0d585958aba 0x23463a682190f51) (w 0x19da469c1510421 0x156c2b748d58cf2 0x15be3f985ea8ab7 0x2f446bc05701e5)) (q (w 0x236e02d81b291b3 0x15e40ed854d0b31 0x23763d081328a9b 0x15f246fc5bb049d) (w 0x6da2a9c1250aa6 0x23860c4857d80b2 0xf92471c01f036d 0x15407948e5857a)))))) (q (q (q (q (q (w 0x108c20a870491cf 0x118c23484fa91d3 0x23b61c5830091d7 0x9411948ef87d2) (w 0x8411d48f1846a 0x1d9c20a876291e7 0x23de0c4873891eb 0x130247cc05501ed)) (q (w 0x75411a48fb8316 0x23fe29f86d291fb 0x10c2480c451097d 0x1a0c2eb4903882a) (w 0x17fa483c60d120b 0x242e2f689098cf2 0xbfa486c27705fd 0x189423b490f84e2))) (q (q (w 0x244e44b856c9223 0x16822abc5571221 0x108c39a45a18fe2 0x8c17c47f18dee) (w 0x1e8248ac2ff1223 0x1bda48bc7090846 0x1c0248cc733084a 0x107c3cd489d913a)) (q (w 0xf7a44ec89d0846 0x5440db491b857a 0x1ec248fc029123b 0x1bea490c7d1066e) (w 0x107c3db48e191c2 0x123423b49238e22 0x1c442128798924b 0x1c4421187a8924f)))) (q (q (q (w 0x1ff63fe80e49253 0x23a43ce84190e01 0x1ef420c870a91d3 0x24b6224870c9257) (w 0x11243df492f8e1e 0x24bc20c87c11263 0x1c2420c87ba9267 0x118c23484f8926b)) (q (w 0x24e60c481b2926f 0x217c072493b80b2 0x185c345493d8356 0x25062ac8646927f) (w 0x250e01384c108ad 0x251639a839d0e89 0x251e23382db09a1 0x25261298257065d))) (q (q (w 0x198c4a5c6830c65 0x253e0df8244929b 0x22de0df88b70489 0x194a4a8c85509b9) (w 0x1a0c32746538cd2 0x18ce3f9863292a7 0x1a8a2aec55d0cb1 0x22bc028813f116e)) (q (w 0xd420b84130f16 0x1d3c09f87b08fe7 0x22de09f88b6915f 0x167a4aac9530c81) (w 0x8ca4abc6510cf2 0x7a411a495983aa 0x14ec46a866492b7 0x42c36146658a46))))) (q (q (q (q (w 0x16862d081ac92bb 0x257e3c6841d0f55 0x15cc4b0c6710a85 0x1a6a4b1c125000a) (w 0x25963b086fb00a2 0x19424b3c5070e21 0x254c33149698cf2 0x13ac4ab81fc92d7)) (q (w 0x14941bb81fc92af 0x157c2aa86630b3e 0x14921bbc64f0ca2 0xdec1b881fd1032) (w 0x1b1a1b8c37709da 0x19e431143778446 0x150c002437b8ca2 0x141c27645438a8a))) (q (q (w 0x155611186c28a8b 0x157e10b82190da5 0x1e5a2cfc2190e59 0x1d2a311c7c1082e) (w 0x1e2a327c751082e 0x19464af8413082e 0x11e240cc21d0d69 0x118c22a495f827e)) (q (w 0x25b62ac85a288ab 0x25be0ea823b0ecd 0x25c601280270985 0x130a4b9c2bb0601) (w 0x1e224bac0210046 0x149a4bbc78d082a 0x210c2eb4979891a 0x15662ac85b29087)))) (q (q (q (w 0x25ee20b84190dfd 0x25ec3c684250e09 0x25f643682bb12f7 0x191a4bfc177036d) (w 0x260612285598ab2 0xd40d4498389be 0x1d4420c86f8930b 0x262610b86c6930f)) (q (w 0x25da4c5c0bf07d1 0x230c0fe48bb9176 0x1ce420c86f692ef 0x1efc20c870c931b) (w 0x18e63248638931f 0x189a4c8c1630365 0x19e431a496d92da 0x215642a81a88c6b))) (q (q (w 0x1d9a4c9c0570c9d 0x22ca4cac761082e 0x194417188b90826 0x265e09f81fa9167) (w 0x26663b284130ecd 0x266e3de84130f61 0x26763de84170f25 0x178e2dd86710bc5)) (q (w 0x16ec2e7c6710b9d 0x1b1a4cfc24f0552 0xfec45449a1811a 0x9c41d9825c9153) (w 0x9ea4d1c393071e 0x26961c9838f051e 0x269e1db82710721 0x137a4d4c34907d1))))))) (q (q (q (q (q (q (w 0x19a431249ab898e 0x25464a881aa935b 0x5524d7c44101e1 0x9dc18048319062) (w 0x26ce1fe83e49363 0x9724dac01f05f9 0xff41ef49b787fa 0x6cc01280f29373)) (q (w 0x26f61b2825c9377 0x26fe16c887d071e 0x13ba4e0c05b05f9 0x80422485a50aba) (w 0x270e13882f88abb 0xf8a4e2c28f071d 0x4b40e949c785aa 0x20fe41f83909393))) (q (q (w 0x272e1d983b704b9 0x1f7a4e6c35f04b9 0xfec4db49cf80a2 0x141c1d1852493a3) (w 0x74409381ce93a7 0x7460ea823a839f 0xe324eac43d01e5 0x110c07949d785e6)) (q (w 0x276e460864093b3 0x27544eec02705f9 0x11dc4b681fe93bf 0x27860c681b692db) (w 0x22f24f1c6390965 0x215426f48bd8642 0x279602d830090ab 0x8424f3c16502a9)))) (q (q (q (w 0x10743d749e99062 0x25842dd49eb8f22 0x1eda4b0c24f000a 0x3ca4f6c799083a) (w 0x10743a549ef8092 0x107436249f18e9e 0x111c27d49f38d82 0x27de0f1821093eb)) (q (w 0x22c43c5841b0f11 0x1e8421087909163 0x27ee0f1823a93f3 0x1a7a4fec8a70249) (w 0x1cd24ffc6a10842 0x1cda500c7330842 0x1ae2501c7350836 0x1b32502c72d042e))) (q (q (w 0x8045028217027e 0x44c0794a0583fa 0x118c2294a078092 0x1e5420b87be88a7) (w 0x1ccc20b87389413 0x102c12b840c9417 0x103618c84328817 0x192a506c05701e9)) (q (w 0xd241c74a0f8c2e 0x284e1b484f89423 0xbe250ac34707c6 0x1ccc45e8a178576) (w 0x1cf4228873f04ca 0x27141c94a1984be 0x7f44618244938b 0x15362a681249187))))) (q (q (q (q (w 0x286e0dc81b30fbd 0x3824e3c9c707d1 0x140a50ec4230116 0x11fc22a4a1f83c6) (w 0x288e283885c9443 0x1a12512c823085d 0x14f41e88a279212 0x28ae20983f11453)) (q (w 0x121a516c2a112c1 0xf7a517c297051a 0x8d2518c3e3004e 0x131c2574a338182) (w 0x28de1498014946b 0x28e619c833312c1 0x11e423984910289 0x28f616c83e49477))) (q (q (w 0xf5251fc2770725 0x26440db4a4187e2 0x26d601389b49323 0xaac2a885ab0ba9) (w 0x88c2934a43800a 0x14417f4a458d72 0x205e40b8526948f 0x283c30a4a498446)) (q (w 0x292e15787f6941f 0x1244526c1c509b9 0x170c305857b024a 0x19d429d835b049e) (w 0x78c27d4a4f8c82 0x294e15e82fc94a3 0x2956214898d00a2 0x136a52bc2410861)))) (q (q (q (w 0x3ca52cc48f062e 0x5841224a5b8166 0x19042d681c509ba 0x104c52a873694bb) (w 0xfdc527842f14ab 0x18b42e1849b049e 0x15d42bd86730c16 0xc5c3998697024a)) (q (w 0xc0c18683130632 0x1c4c39884dd09be 0x10a42a0851b0e76 0x297e52e86410c1a) (w 0x10bc092835b114d 0x1cec389873114ba 0x229e18b83130c1a 0x41437b805114b5))) (q (q (w 0x229c29d4a5b81f2 0xc6434b8a550cea 0x229e181830d0e66 0x3ca526c4991499) (w 0x14436c810f016a 0x104c4c68a0b0e6e 0x229c2184a558852 0x183452f87df14aa)) (q (w 0x295628884a4914f 0x1ae252ec1d509f9 0x241c1754a5f81fe 0x141452e4a618866) (w 0x298e18684da94bb 0x10ca4fdc18f13f5 0x1a04341860d061a 0x113c2394a658a7a)))))) (q (q (q (q (q (w 0x24fc2f94a678c3a 0x14f249fc3810a7a 0xfc45124a698d0a 0x29b61d686b894d7) (w 0x14f433b86790d09 0x17141274a6f8a76 0x29c608586b88b8b 0x128a539c3a30d71)) (q (w 0x81429884d1024e 0x14441da84fd071e 0x111c2614a7584ae 0x130c279820a94ef) (w 0x49c0c38155045a 0x95c39e851509a2 0x203e407860294f3 0x11cc29e88cb0c4d))) (q (q (w 0x1cba53dc48d1197 0x29e427e8a7d83c6 0x14c253ac73d14ea 0x79444481290946) (w 0x128c115853094f3 0x29e40f084d1024e 0x95c28883b509fa 0x20a40ca8a7694f3)) (q (w 0x148a53bc73d09a2 0x188434186630b3e 0x654261844708e6 0xe3412f84d1091a) (w 0x95c39e850506ce 0x209c2934a7f8e7e 0x209e39f848d08e6 0x3da2cec81b0b39)))) (q (q (q (w 0x97c4134a8180ae 0xc02541c21d0726 0xe2404e8a8580ae 0x1cb41ca86b91506) (w 0x2a0e53f84f9088e 0x1924543c6890a79 0x29ee53d873e9513 0x1cb435c821d104d)) (q (w 0x2a0c536838d04be 0x1d1453f84f9088e 0x2a0e53a873d14f2 0x1234440c88108e5) (w 0x27402b82fd0606 0x272c4d1838d04be 0x13e42238a830e72 0x29d453c874514fe))) (q (q (w 0x1cfc12b84c50e7a 0x14fc026832e94eb 0x9f417c830104ae 0x191e544864694f3) (w 0x1d142468a7f89b6 0x9f417c830314f2 0x1cfc2628a751406 0x10740858a6494eb)) (q (w 0xe544e587390d72 0x29e612b873d071a 0x18343208a5709bd 0x295e29e86810d06) (w 0x1074262830d07e2 0x1a0440d842c9507 0x1ae240dc53d07e2 0x14fc39c4a8b873e))))) (q (q (q (q (w 0x17ca541ca83151b 0x26449f4a8f8c2e 0x95c2828a76927f 0x2a462238a7a94ef) (w 0x107453b8a9389f2 0x1cd4541874504ca 0x29d4399827b14f2 0x1d14539873f0e6e)) (q (w 0x9ec53c87351506 0x29d639b8a750e66 0xfa453bc0b90db1 0xafc13d4a7594ea) (w 0x1c51c4a79871a 0xdf4178849307ea 0x176c290853b0702 0x192433186750bde))) (q (q (w 0x1a1c34486830cd2 0x1ccc29e82650d02 0x1cec3898731057e 0x1d14282829f098a) (w 0x13e439b873f0a22 0x1d145018a73096e 0x1cd425b84f90a22 0x13e41b38a790582)) (q (w 0x136a25bca75096e 0x1bda53ac8090cce 0x16e42d24a8381e2 0x14f40fe868d152b) (w 0x2a6601180f2952f 0x2a6e046821d152d 0x1cd254ec10b1449 0x167c41c4a9f9516)))) (q (q (q (w 0x136c507842c9073 0x2a8e119872e9543 0x2954241820902a5 0x49c2684aa588a2) (w 0x1cf412b838f154a 0x114427c850306ce 0xafc13c4aa5896e 0x2954553c4c30902)) (q (w 0x13442288127032a 0x13e439e8257154a 0xe3225bc4b708a2 0x1b434b4a5584f6) (w 0xd402f80f90372 0xc64026869680bf 0x1a04341860d085a 0x29645274aa58a7a))) (q (q (w 0x1a0434186411553 0x1c4c398853d154a 0x1bda552c73f0e76 0xbf2555c69700a2) (w 0x2aa42164aa5954a 0x1a04341860d0c82 0x1cec38987310a7a 0xe541c64aa98e7e)) (q (w 0x1ccc1868aa8955b 0x9f417c4aa5954a 0xfc42098aa49553 0xb6c16b82c5098a) (w 0x2abe39e84b704ba 0x1bda558c30d09bd 0x137429e841f139e 0x1a0c32486410d12)))))))) (q (q (q (q (q (q (q (w 0x123423986210c4e 0x130c223853f0e8a 0xbf412f873f0042 0x14fc28c462185f2) (w 0x1cd24e7c73d03da 0x11cc1ca8265071e 0x19a433186250a4e 0x1a0434380830d06)) (q (w 0x1cb42cf853d152e 0x14fc3a28a7d091a 0x7544e784f9088e 0x1884399841d0e7e) (w 0xb5c16d8aaf0e72 0x131425b873d04ba 0x12342828838939f 0x20e40aa820a9073))) (q (q (w 0x1d140f785190252 0x10744e784fd0a7e 0xb5c26286210e66 0x12dc12e873f05b6) (w 0x188655787390e7a 0x20e6105812902a9 0x18844e7c3df0e6d 0x12dc12e82dd05ae)) (q (w 0x63c0f246218e7a 0x146424f8483029e 0x140c26181ed0266 0x1334310845109f2) (w 0x1cf425b825d05ae 0x18862628aa4896f 0x1882552ca710861 0x104c16282db07e2)))) (q (q (q (w 0x130c27b8aa28c43 0x1cf431084d1032a 0x28aa310c739096e 0x188414f84b70662) (w 0x17c17746218e72 0x19042ec843309be 0x17bc34186690c1a 0xc3420a837d0bd6)) (q (w 0x264070405f9516 0x994198805e8bb3 0xb6c1708aa90e66 0xd1c12e873905ae) (w 0x1cdc1a487350e7a 0x131439f84b70c42 0x205a310c53f00bf 0x191a557c72d043a))) (q (q (w 0x1f7c37b84dd083e 0x2ace17e804d00ae 0x29261ca8a490d71 0x291255ac2230d71) (w 0x9ec1c84ab78cc6 0x1b6255dc09b1573 0x13743ef8abd822a 0x14f434086830c82)) (q (w 0x1ccc20e8a49088a 0x12341a487371566 0x19c42dd4a498e7e 0x1434227824f0c36) (w 0x136c40484730616 0x185c32086630c52 0xdf42f585f30d06 0x28045398265091a))))) (q (q (q (q (w 0x292439a8aa90e66 0xb1416b82dd05b6 0x138c39d87130e62 0x12dc19884c5094e) (w 0x1cfc310874500be 0xd1415f8aa880bf 0x1cf402f84b704ba 0xdf44648ab68be7)) (q (w 0x17cc399826514e6 0xd145018735091a 0x17c39e825d068e 0xcc439f86210e8a) (w 0xc0c53f45f3896e 0x280c2f984c5091a 0x17c12e8347068a 0x18843a284b70e7a))) (q (q (w 0x29cc1be405f8e7e 0x1886305865c8be7 0x2222524c48d08e5 0x130a101c5310406) (w 0x13340994ab3853e 0x13361b0851304ba 0x127c55fc14f0905 0x144c0ef84fa9583)) (q (w 0x3e403886969587 0x183c216842f0632 0xfc429d86770cf2 0x941f240718826) (w 0x58c03887370c1f 0xb8424184c302ce 0x127c16b82dd05b6 0x14141b084cd04ba)))) (q (q (q (w 0x114425b84c50e7a 0x63c101407180be 0x122c2408483070a 0x130c399830d1542) (w 0xd2c16b82db1156 0x13ec262873d04ba 0x12dc02f845100e2 0x143c31085ca80e3)) (q (w 0xc3418b800f04da 0x10b429d837d06fe 0x19e430686750bda 0xf442fe85ff0d06) (w 0x1cd40ca84c3053e 0x95c1a9834509a2 0xf0420983f100e2 0x138c39e873b0e62))) (q (q (w 0x11ac25b8331098a 0x1c628d805f08a2 0xb74101c60f0985 0xb861a3825d05ae) (w 0x17c038873708a2 0x1c6546873d096e 0x295a266c5bf049d 0xb6c4558733061a)) (q (w 0x131412e834b05ae 0xfc420983c100be 0x1b622dfc4b70e7a 0xc4c21880f9019e) (w 0x196c31f85c1049e 0x183433a853b0a1e 0xa7c1e885fd0d06 0x6540cd839b0986)))))) (q (q (q (q (q (w 0xd8c1af84d10e6a 0x16fc12b8353068a 0x1cec398841307e2 0x114419884c509c6) (w 0x12dc038851b00be 0x1cda038ca8d0e7a 0x1cf403880cf85c2 0x1c602f8451096e)) (q (w 0xc34170c8230859 0x6542528aa68b7f 0x9e424045ed824e 0x120441d84888bfb) (w 0x188624584da8c1f 0x130c33bc18f0e5d 0x1cf41a2825d05ae 0x12da41dc451096e))) (q (q (w 0x17c41d83c10696 0x95c2f684d094af 0x1cf4228883b14ae 0x1cf4067807100be) (w 0x17e02f8451096e 0xac4038c6770981 0x104c40d40cf80be 0x29541ca8733061a)) (q (w 0x33e39e825d019e 0x1a2c2148a0b0a79 0xe5421686150c2e 0x1ccc5058a55061a) (w 0xf7c1f582d9136a 0x33c39b89c7056a 0x2a3439e825d0852 0x183452f8430819f)))) (q (q (q (w 0x12de29e86810d06 0x1a0c086860d1205 0xc0c18f86810d2e 0x10541588aa90a7a) (w 0x24c1c145ed8e6a 0x11e40a18a39145a 0x170c305861d089e 0x1f841cd8397049e)) (q (w 0x17bc31285db085a 0x1a0c33486490c1a 0x105434086870d12 0x24e29e830d04ca) (w 0x1c4c39885ed0e66 0x97416284a70e76 0x1054396873f0e7a 0x10b20a1c3f10e6a))) (q (q (w 0x1a04341860d1516 0x1ccc186853d082a 0xf7c1f582d91552 0x10540a18737056a) (w 0x50e39a873d04ba 0x22f433bc2b11551 0x50c546468b84ba 0x26e20a1c0cf09c6)) (q (w 0x20ee39b881b856a 0x113c51d800908f1 0x170c305861d0b02 0xbbc1cd8397049e) (w 0x183431285db085a 0x1a2434186690c92 0x1c4c39886810d0e 0xc3413284150e76))))) (q (q (q (q (w 0x123c3058a668b03 0x1c0028a390a9e 0xbbc1be83810672 0x1a0c31485d70bd6) (w 0x10b430a860d0c2e 0xce61868265082a 0xce22ebc1690945 0x1cc42f687331516)) (q (w 0x129c271873b0e26 0xfc439a873f058a 0x1cd420a853c8673 0xb6455487330b02) (w 0x1cdc15a83df07d6 0xb1425384e30672 0x33c39a873d04ba 0x2a340a181f30e7e))) (q (q (w 0x1cc4049872c819f 0xe32049c73b0e26 0x1894239825f077e 0x104c29e86870cd2) (w 0x111c39c8745091a 0x1cf412e82b1097a 0x944e3414380be 0xac426081430e6e)) (q (w 0x50e39e825d00be 0x98c19cc5c3049d 0x111c2bd84730c16 0x14340ae84f9024a) (w 0x202429384e10a0a 0x185c33686290c96 0xc34246842d0c2a 0x1cdc15a83de877f)))) (q (q (q (w 0xe541df83eb07e2 0x50c3998a0b14aa 0x1cec38987310e72 0x1cf412e82c50e7e) (w 0x14f20a1c0cf0e8a 0x1fd42604581883e 0x149a2e1c2b1063a 0x17ae10e8581103e)) (q (w 0x14622f6c44709f1 0x185627c850303da 0x111c3a28223104d 0x160a314c73d0c2a) (w 0x8940a2824f114a 0x202429384750a1a 0x1a0c33486630c4a 0x17ac2c086810d0e))) (q (q (w 0x1cec38987310dee 0x18542238745091a 0x26c55741458e7a 0x98c1348393028a) (w 0x123420e862904be 0x1ae441d873f0e8a 0x170c3998a55072a 0x974162805f0286)) (q (w 0xb820a1c0cf0e7a 0x1ccc1588aa90606 0x1cc44a283f1077e 0x1d14162873b0e26) (w 0x51639a841b0e7e 0x1a2c39982651195 0x97420d81450e72 0x111c39f8745091a))))))) (q (q (q (q (q (q (w 0x1cd439e80cf0c2a 0x25141df41458286 0x2aa439c87331402 0xf7c1f582d907fa) (w 0x50c0a28737056a 0x1cfc39d87130e62 0x1d1439e825d058a 0x43455540cf819e)) (q (w 0x178c1274143820a 0x29e403841458682 0x180a112c3b500e3 0x296c36c42698c2e) (w 0x1a0c30684310e5e 0xcbc1f8853d0d02 0xf045018aa90606 0xa8404942e18e72))) (q (q (w 0xb8439982650fc2 0x129c271872f03c6 0x19242ed873907e2 0x1cfc39a853d0d12) (w 0x293a049c3c11406 0xdcc189847309a6 0x183451284310736 0x19a431286810d06)) (q (w 0xf44538853d0d0e 0x19e42ff8093053e 0x1ce41f8853d0d0a 0x95c39d87130e62) (w 0x1cfc39a83c11406 0x111c02f82250a7e 0x33c28884fd09f2 0x89606183e88127)))) (q (q (q (w 0x29e4260802507d1 0x8bc39742e1876a 0x160e26083e9077f 0x176a2e1c0f90861) (w 0x9943f085e39512 0x160c14f82bb0e66 0x1cd420a851109fa 0x1cdc29f873905c2)) (q (w 0x33c39f805f0126 0xb8604c81fc8127 0x1cfa2f5ca790979 0xecc52a45ff9066) (w 0x185e5058a010c07 0x167c0fe83790a4d 0x198c2d28a7d0e5a 0x1a0434686830b72))) (q (q (w 0x1cfc53d848d0a7a 0x42c53545a583aa 0x16943a245b98d72 0x111c27e87350126) (w 0xa425e462989f2 0x14ea336c4bf0c97 0x93c33cc4cb07ea 0x1a0c33886750b76)) (q (w 0x113c1d086810c36 0x1cc42d285ff0a7a 0x129c271873b0e26 0x167c09a820a8b4b) (w 0x189429184750426 0x1a1c34186690cc6 0x140c223853d0d02 0x1d141a9848d0b4a))))) (q (q (q (q (w 0x33c282873f0126 0x17aa2cfc7350c52 0x2a4428145a589e6 0xe3412f8a930b4a) (w 0x1d14067805f0766 0x292439f45a58126 0x1c602f80708b77 0x1ce403883950b71)) (q (w 0xbf2038c59f0b4a 0x994549459f8286 0x1cfc1fd88370e66 0x124c18281448b4b) (w 0xdf423982eb00f2 0x17bc31285db0702 0x1a1c34486690c92 0xa7c0a2c53d04ca))) (q (q (w 0x138c39d87310b06 0x160a249c73706a6 0x178c17545838576 0x111455e86968b73) (w 0x9942dc83030622 0x1cc40a245b98e7e 0x33c1a984e30e76 0x1cfc14f80930e8a)) (q (w 0xefc25f414580e2 0x25140a284470a06 0xa7c39985b90e72 0xda41ef83e3106e) (w 0x24c067805f0c52 0x51639a80710e6e 0x111c39c84930e65 0x13e427e85a5106e)))) (q (q (q (w 0x5141ca836706ca 0x33c39f805f0e6a 0x1c439b80930e8a 0x51641b8a548127) (w 0xf7a1dfc3b307f6 0x24c52a83650582 0x160c06780710e6e 0x13f4038873700be)) (q (w 0xd9c1b481448927 0x1c439b80930926 0xfec39c4071819e 0x1cd45018415106e) (w 0x844ec82fc8127 0x107c26086f7004a 0xecc1df873714f2 0x262a049c6170126))) (q (q (w 0x263420987370576 0x1c430b80930e72 0x10c2038c0cf00be 0x24e1f885811042) (w 0xf4a067c0ab07a5 0x20da0a2c53d144e 0x9943f043bf87f6 0x160613b838c8927)) (q (w 0x160e48084510c95 0x3d2038c05f00e2 0x17c42f945a5803e 0x16e62dd86270c92) (w 0xbba2f1c03d01c5 0xe442ed85eb84be 0x204c34480830c92 0x85c12245db8a7a)))))) (q (q (q (q (q (w 0x17c27b866c8bdf 0x29ec3a245f180e2 0x185e39f82650a7e 0x189618183250fd5) (w 0x190431288471551 0x1a0453d868304be 0x1ccc29f853d0e8a 0x280c39f87350c2e)) (q (w 0xd842f884fb088e 0x17c6038873d04ba 0x7ba28bc4690a2d 0x11a428c41ef88d2) (w 0x128e23284a28a33 0x1342252c4650949 0x119c26744d188ce 0x185e459886c899f))) (q (q (w 0xab2137c24704dd 0x92415542ad8492 0xaa612482a88557 0x126a0bdc11f02f5) (w 0x1184287449b88ba 0x76e09081da8a1f 0xd020ecc12103b1 0x92c19f43418496)) (q (w 0x5e608f8178867f 0x51a0a4c11d0291 0x91c1364147823a 0x9ae123826a84db) (w 0x112a226c1230899 0x48c227444b8246 0x189e20c8886889f 0x2782314c993130d)))) (q (q (q (w 0x104c520464980aa 0x1a0602b89de8c97 0x21aa341c2491485 0x47c4b146858fe6) (w 0x1a261248a2c8d0f 0x29aa3f9c41714c1 0x92c51c481f8826 0x207620c881c9043)) (q (w 0x12049c4190125 0x1544002454f8a9e 0x151e2a380048aa3 0x122a4c5490009) (w 0x15cc09240058a96 0x15ce2ba81248a97 0x4922bac5770249 0x15ec09245778af2))) (q (q (w 0x15e62de824e824b 0x109a127c5c1049d 0x181c213457b8c12 0x14f6346853c884f) (w 0x186a2b2c6690ac9 0x19c42e345bd8ce2 0x15fe338857e8b83 0x109a2c2c6710b09)) (q (w 0x19cc2e844278ce2 0x174633985e48b8f 0x15ca2a3c6730a8d 0x19cc2bc45738ce6) (w 0x152633085488af3 0x13322bac6610ae9 0x18fc00244cd8cc2 0x15de31f8576800b))))) (q (q (q (q (w 0x172a127c63f049d 0x182c2a745cb8c16 0xce630583388a9f 0x16a22c4c5ab0b11) (w 0x16ac2a845a98b56 0x1136126844c8aa3 0x113a225c24d0895 0x116c226444f849a)) (q (w 0x112e22d844a889b 0x115a227c45b089d 0x108c2ec445788c6 0x176601289428b57) (w 0x17c22f2c423127d 0x1c412e8345068e 0xe6419c45f18e7a 0x18261be86078742))) (q (q (w 0xac4305c05705f9 0x107c39986f7063a 0xc9c3f5461b883a 0xae425e463f8606) (w 0x101c36c466189ee 0x14d429b8a4e8cd3 0x98c55a85270a46 0x198427d844714f6)) (q (w 0xb1438987310e76 0x22b43ff8815091a 0xbe2131c73f0c36 0xac453d867184be) (w 0x98c27d8733088e 0x2a1c4a0863f0cc2 0x148a131c61b0e7e 0x1ffc1318505156a)))) (q (q (q (w 0x14fc3a2848d115a 0x1c430d805f0e7e 0x1d12131c7370be2 0x12f4223853f0b72) (w 0x12f450c8a01056a 0xd2415a87350d16 0xcc402f873d04c6 0x98e2f8825700e2)) (q (w 0x98e131805f0b05 0x148a2dcc2051111 0x250433184dd047a 0x28122f8ca87102a) (w 0x148c396866f152a 0x1bdc0418ab50136 0x17c4501841f10f6 0x754282848d098e))) (q (q (w 0x14fc28184f90e8a 0x1cf412e873f08a6 0x186e13187410e6e 0x123440a8a73156d) (w 0x1cd4501853f0e8a 0x97439f861b068a 0xfec518461b8e7a 0x1cf412e861b068e)) (q (w 0x19861538a288c37 0x16b2339c28713f9 0x191c26f468d902a 0x166e2a7859a904f) (w 0x154c2e282871489 0x143426d84dd038a 0x20542f886410cc6 0x123438987310e76))))))))) (q (q (q (q (q (q (q (q (w 0x15c15982fc9077 0x107c39986f7063a 0x1d14263883b083a 0x1d0439f87370a7e) (w 0x20ee30d82c504c6 0x191a435c2b707c9 0x191e18e863f1402 0x137430381c50249)) (q (w 0x1cec40a8641156e 0x2aa243dc7130e62 0x280443d4887855e 0x123439a8647110e) (w 0x18543a284c70692 0x95c162883b0a7e 0x1cfc229873d0c36 0x32230dc2630e82))) (q (q (w 0x2a540fe46478166 0x22261af8a129077 0x229627d83610a05 0x1cca459c0e30ded) (w 0x18e454348cb8b02 0x1cda481c741146a 0x280420e83451462 0xd14501493f8e66)) (q (w 0x101436c4943868e 0x141424585f09317 0x240c22384f90bfa 0x264e3a084c70e8a) (w 0x1cb424582090905 0x7540418a970be2 0x111c45284f90a0a 0x264c1c78ab51206)))) (q (q (q (w 0x1d145188737054e 0x1ccc4c584c70a7e 0x1d0430d873d04ba 0x111c48149b984c6) (w 0x276413c860e93b3 0xd1c1a28737054e 0x186c399853f0e7a 0x264a4efc2630e82)) (q (w 0x26e439b83b3054e 0x1ccc4c589df1462 0x97430d82630e82 0x137a4c9c53f0e7a) (w 0x26e618183250fbe 0x277e04b80910aa1 0x15c37b49e181ca 0xd424b85c513c2))) (q (q (w 0xa7c15282fd10f6 0xd4c38987310e76 0x20342ad853f0e8a 0x131c40a86411372) (w 0x12642a9487b81f2 0x13e430f85050be2 0x1c4c39d8447089a 0x21ec4e749e189c6)) (q (w 0x11144f08903053e 0x1cd440a86411372 0x262c3a2846b0b02 0x21ee29f8741098e) (w 0xe0437b80971041 0x15c24b82a506fa 0xbf4293873704be 0x198c46383df05f2))))) (q (q (q (q (w 0x240c40a88ad053e 0x1ae427c8223088e 0xecc21f83670e6a 0x1cec4c5887b072a) (w 0x1d0429f87450e26 0x208605e80f2854b 0x13dc25881771545 0x18e4263887b888e)) (q (w 0x17ca4e7c741150e 0x231c4e7860f04be 0xcc41a28735115a 0x97430d8993054a) (w 0x98c29f87450e7a 0x17ce4c5893e854b 0xd941fd85811405 0x264e48d8a02927f))) (q (q (w 0x24fc4c983b30b01 0x186c15289430be6 0x183a152c73d04ba 0x177422382eb04be) (w 0x17ce39e880d1206 0x99e133826112c1 0x2c40798017018d 0x126424b89fc927f)) (q (w 0x17b619885ec9287 0x12bc12f84470c1d 0x1904482894b05d6 0xc0c19387df09be) (w 0x243602b890c9327 0x1f7c11183111305 0x3e408a86b90d2e 0x264c33484450db2)))) (q (q (q (w 0xa9c29f8745098e 0x1d04152861b0e7a 0x1a34122498384c6 0x1f7c4e7c2231327) (w 0x284e36c81150d72 0x111450cc0f90e8a 0x1ccc18e853f0cd2 0x8da334c2a51306)) (q (w 0x1cbc0bb8983936a 0xcc430a84470962 0x1ccc17c825f06fa 0x289e39e829f054e) (w 0x1854307833110c1 0x289c51a8861888e 0x29a44068635151e 0x289e263873d0e6a))) (q (q (w 0xa7c15388ab0e65 0x27841c2860e9453 0x11ac39e8903088e 0x28a43a28741098e) (w 0xc406549e18e82 0x10fc4f08a268063 0xa9412b861b0a7e 0x98c3a08669072a)) (q (w 0x91440085268cd3 0x27862a885e89003 0x122c513c135090d 0x3ba516c25f1453) (w 0x20440704a398106 0x27d60ea89f49023 0x1ccc2f9c2a70be5 0x209e26388269477)))))) (q (q (q (q (q (w 0xdf412f887b0c1d 0x131c39e83df0662 0xa7c430890290f7 0x18d439a873d10f6) (w 0x1d044068a8f14d2 0x95c30d873514e6 0xa94334873707fa 0x271a131c2630e8a)) (q (w 0x1cdc131834914ee 0x98e29f82a50cd2 0x1ccc37b831d1219 0x1cdc501841d083e) (w 0xf7c1a48a008cd3 0x21861fe82d3063a 0x1fc450082af0c15 0x243615b83de90f7))) (q (q (w 0xff4430887b0692 0x186c15282630cd2 0xa9619e868884c7 0xcf620e83d307aa) (w 0x97230dc25f05d5 0x232a334c73d1316 0x218639b8a03083a 0xbaa43dc4c50cd9)) (q (w 0x912465c4db1086 0x88c045837f0ade 0x1f7c35c86f70746 0x15be07c81150222) (w 0x13440ca8ab31195 0x1234132866d098a 0x232e399873f08aa 0x183c30e825f0c11)))) (q (q (q (w 0x2a3c27484470896 0x11ac534880d12d2 0x182433a86788c13 0x1cec39e88cb102a) (w 0x141c19b84a70e62 0xc0c3a282630e86 0x19e655a82448c13 0x19e4465c1070d71)) (q (w 0x1a3422283250d2e 0x111430483250fbe 0x1b62304c7450cd2 0x1d1419b86090ade) (w 0xe322b7c2630e86 0x182619883c70c36 0x19b426881951545 0x13b427481d5088e))) (q (q (w 0x132c4a185228c37 0x186c304853b156a 0x198c33a89690bba 0x1ccc40a8a69101a) (w 0xd4c38987310e76 0x1d0c283873d04ba 0x19a4222830304c6 0x186e0ca84d08c13)) (q (w 0x262e25e89438986 0xe342c082f308aa 0x1cbc32386f69483 0x2ad434682450202) (w 0x1f7c36c8a4106c6 0x111430483250d2e 0x1cd4334873d04ba 0x15be3a282630ade))))) (q (q (q (q (w 0x15bc304c0f91425 0x28ec39f456f8e8a 0x17c4320848d1372 0x19a42228303102a) (w 0x1d1413187430a0e 0x28642b78741098e 0x191e1118a228adf 0x834108860f13cd)) (q (w 0x97c0ea84470e5a 0x13b42748083011a 0x23244a9837f06fa 0x88c28385250cc6) (w 0xcdc35c83950e8a 0x9742b783b30e6a 0x15be13187430e7a 0xf924dcc3390c5d))) (q (q (w 0xaec1f249e79532 0x20244a68a349427 0x1ae24a6c5070892 0x1d0c53986478c8e) (w 0x28ee3a282631433 0x1cd2520c3431461 0x1cf412e8a411476 0x15be2b787370cd2)) (q (w 0x112417e82bf0e81 0x1fbc4a085bb0c4a 0x15c29186630cd6 0xe3412f8ab50a0e) (w 0x280c430873f091a 0x1074399841f0dee 0x9c18045bb8e6e 0x15c07980f50716)))) (q (q (q (w 0x189408886d88c4b 0x107c39986f70b76 0x16ee39b8a03083a 0x15c312c0bf01e5) (w 0x21842218a5290c3 0x1fc4500886180ae 0x16ee3a185bb1482 0xd74501891b1401)) (q (w 0x98c2b785bb0766 0x1d14334873d04ba 0x16ee26589fc8adf 0x136a334c4570c1d) (w 0xcdc39a47f1898e 0x15442e6826c9407 0xa7c05583e49477 0x291615d898a9487))) (q (q (w 0x294e122855909c1 0x19e252bc53f0add 0x19e608a80f90fbe 0x9ba52dc0ab11f9) (w 0x4d4241426f8016 0x299e19883d094c3 0x1264270815d0a45 0x29ce263853a94d7)) (q (w 0xe3253cca710865 0x111c2754a7b869e 0xbb413782ea94fb 0x2a265388a2484df) (w 0x12f2546c4510c29 0xb241754a9188a2 0x1c2a84a938596 0x1e41a04a9985de))))))) (q (q (q (q (q (q (w 0x17a2551c37d0702 0xe0403c83411532 0xc241308aa786fa 0xc2616083e484c3) (w 0x9fc1274aab8172 0x2a8c19885e700e2 0x1d0c398873b06fa 0x9741a38070849f)) (q (w 0x75453e45e78e7a 0x2a8e01183e494fb 0x13ac274807f067d 0xf92557c953067f) (w 0xab41754ab38172 0x2ade1a48a30855b 0xc3453c4abd87d6 0xe4253cc80d1122))) (q (q (w 0xb242574ac584be 0x29b453c4ac7859e 0x154c3184a798e8a 0x179e15a85e68c63) (w 0x2b264d480b90821 0x10ba565c2750719 0x94c0384acd9126 0x2b22567c73d151a)) (q (w 0x1c4160825104a6 0x1fc4f04ac98692 0x1fe27484eb067e 0xc22539c50714e5) (w 0x9442684ad18186 0x2a44261805f032a 0xa44241405f88a2 0x7bc41c4ad38912)))) (q (q (q (w 0x202c0704ad58a32 0x2b5e0ea81fc9017 0x63c56cc0b7046d 0x2b762d6824495b7) (w 0x299a56fc3310c29 0x17c5678a67853e 0x2b7e2238ade959f 0x1d12323c3950c8d)) (q (w 0x113250cc7351432 0xa9c2a589030b7a 0x126439f8acf0e82 0x1ae41118527091a) (w 0x1d14389873b072a 0x29a448488ad0ffe 0x131c3a04acf89c6 0x2b8e402873e95c3))) (q (q (w 0x1cfc40289d90901 0x149c1f2848d053e 0xa6c35c822314ee 0x27661318395051e) (w 0x1cfc26f880515c1 0xa5c14687eb0fbe 0x2b8613183030652 0x88c567853710b9)) (q (w 0xe544ec86b90e6e 0x22b43ff8745088a 0x28d24ecca790e72 0x18d4153866115be) (w 0x6142684acf94d2 0x2b3c56d874095bf 0xfac36c83ff0e6e 0x98c129872f0e7a))))) (q (q (q (q (w 0x29e439c8a19159f 0x19e633c86d895cb 0x28645708ae513b2 0x16dc53c87390e8a) (w 0x276654389410a7a 0x286614d82970889 0x12f2572c3ff0db1 0x136a56fc4c315be)) (q (w 0xf92573c3070996 0x13a253bc2b514ee 0x1cfc1988481088e 0xca414687eb071a) (w 0x272c50c84450606 0x250433c8a770ade 0x22b454385b70ca6 0x1ce44ec873d0a7a))) (q (q (w 0x1d143a1850714f2 0xf9414f826e8fd7 0x1cbc09280bb0b96 0x123424c84970606) (w 0x19e42f884450db2 0x16dc2ee8647098e 0x1fac3a0853d101a 0x27641b787130e76)) (q (w 0x1d0c2838a790e72 0x29e439c8ae50e8a 0xf3c1e3833c8fd7 0x125c2748039066a) (w 0x138422382ef05d6 0x1a5c3ef84bd04be 0xc9c16d82d314f6 0x1d0c389873b04ae)))) (q (q (q (w 0x29ea01cc3030e6e 0x1d0219ec253051a 0x18fc01c873f0be6 0x1114181833d14ae) (w 0x24242ee89410cf2 0x2a1c32385b70ca6 0x14f44568a69101a 0x141c53c873913b2)) (q (w 0x1fac39b87450e86 0x94c13a8a7a8073 0xf1c22a866c878f 0x1b6426284070ade) (w 0x2354539853b0e82 0xe41f58a690c8e 0x1d143a185070fd6 0xe653c873913b2))) (q (q (w 0x2ad42db88cb0489 0xca432686970fbe 0x11122b7c26315c2 0xedc3a2856f0c12) (w 0x1ce44ec803904c6 0x1ce401c8acf14f2 0x112c274403994f2 0x100c200825c8adf)) (q (w 0x130c16e861a8803 0x2fc1844403897a 0x10c22f9c6f70613 0x186e18686099046) (w 0x17ce39c85f307d6 0x1ae402481090d2d 0x18fe07c86f701e6 0x1ce42f98647817e)))))) (q (q (q (q (q (w 0x173c46f45f38dee 0xe6c13282c9055a 0x124e1ac830d0926 0x126a2f9c5f30e6d) (w 0xfdc1fc86799372 0x10c4219815f0516 0x250444884db09be 0x137a3f5ca87101a)) (q (w 0x131c3f548cb9086 0x1cec235830d1373 0x1d0401c851b0e62 0x13a429984ae93b3) (w 0xf8c1f28331053e 0x10c253cc6d9016a 0x224453c8ab5861a 0x29a440686530c6a))) (q (q (w 0x276439f8449115a 0x1d0c3a086f70e6e 0x279a2f9c5f30e72 0x1bdc36c89d9816a) (w 0x17ce39b85f301f2 0x79a567c1530905 0x2b86108820f03d2 0xfac37b86470c35)) (q (w 0x17ce39b87390be6 0x3dc1c880350bd5 0xcec04883828bd7 0xeec1da825c8c8f) (w 0xab41b984e895cb 0x237c2de85cf0896 0x10c41cb839b0a66 0x225c44884cb100e)))) (q (q (q (w 0x2a1c40687eb0ca6 0xdce082830d115a 0x97c403c49d0901 0xa7c15a87e104ba) (w 0x111c03f4ae9897a 0x10c41fb853315d2 0x225c44884c50086 0x20343f585db0ca6)) (q (w 0x11ac28d88ad150e 0x1cec39e8a41061a 0x17cc3a187130e62 0x1cd439c80390e6e) (w 0x1fc53b8ae480ff 0x1cf408283730e6a 0x1d0c28d87310e76 0x1cdc25385f30e72))) (q (q (w 0x10b203fc03908d6 0x154a1b9c3f7072e 0x296426d85c50922 0x14ce38987310e76) (w 0x14cc26282c10979 0x41421883f707f2 0x20344488a871282 0x1cdc2f98739061a)) (q (w 0x1fe03f873f08aa 0x14ce1b282d90fcd 0xfac39c830d096d 0x1faa03fc5f300fe) (w 0x146c398873b14be 0x57c33c44b788d6 0x176e15b8ab282bf 0xe418684c7096d))))) (q (q (q (q (w 0x1cec2a946798e82 0x142c29d47e78e26 0x12443f385c507ee 0x131c1518a5909b6) (w 0x1cc439d8903061a 0x205433a86410892 0x1d0c33c873f0e82 0x1fe03f85f30e72)) (q (w 0xa8e2a5858502f1 0x17ce456865309d1 0x1fa33cc03d0ff9 0x182203fc0390a7e) (w 0x1f9e1f8830d14e2 0x295a03fc73900fe 0xe252fc25304ae 0x12fa03fc07f0a7e))) (q (q (w 0xcd41524a77888e 0x12742f3805e854b 0xc342638aa080bf 0x2a8616c825c8bcf) (w 0x8d2574c0810199 0xc343f84aeb83c6 0x2a3c1fb8aa695db 0x99440685bf0bba)) (q (w 0x78427e4aa7861a 0x9840af4aef8a26 0x16fc1b984df07f2 0xc342638aed154e) (w 0x177440a86410c1a 0x11ca0afc80d151e 0xc345524261905a 0x1f9e3f3873895e3)))) (q (q (q (w 0x20543068af10e71 0x97c1328ae295e3 0x1cfc2498aa695c7 0x1cec576874100be) (w 0x1ce427187130e62 0x20342ee88150c82 0x2bc41f58ab70e6a 0x1fc3f387370072)) (q (w 0xe6c266405f8916 0x2b8c156824f0ba6 0x138c398873b094e 0x1d04545815e849f) (w 0x1cc439d830d049e 0x1774271851b0e26 0xfe41fb880d151e 0xfac55b87350e72))) (q (q (w 0x1f9c39b803915e2 0x3ca02fc05f00fe 0x41436c86f70176 0x16f42a5407f81f2) (w 0x14fc02f415f889e 0xa7c33840398072 0xcdc515837d00bf 0x14408780f2849f)) (q (w 0xdf402f83d08927 0x93a2e9c8c9113e 0x1834547842d0606 0x1202127c815101a) (w 0x14407947e784ee 0x1b6434b80b51193 0x3e407f81090dee 0xd7441b4aa78d72)))))))) (q (q (q (q (q (q (q (w 0x2a0e0698a8295c7 0x2bc61ca8a71103d 0xfa405580bf1165 0x97c01a837d0662) (w 0x2892459c2f905fa 0xe545788737154e 0x2a9e39c80390e66 0x252402682bf0601)) (q (w 0x2bc61e0827714f6 0xaae46f85cf0555 0x97c1c180831505 0x2a0e07c80ab05f2) (w 0x22aa579c04d05f9 0x1882423c277108e 0x184c26387e71282 0x2bc4218874108ae))) (q (q (w 0x1cdc39c88470606 0x131c33687408c43 0xc5c1898a4f098a 0x207c40a860d0862) (w 0x29c4310873f08aa 0x1ccc38987310e76 0x1cdc55387390072 0x10c418982aa8c43)) (q (w 0x183414f83d31506 0x231c484839b072e 0x29a412788151456 0x1ccc398873b115a) (w 0x14c2127c3370072 0x93a527c5050426 0x167c453424f894e 0x131c40a8a2b053e)))) (q (q (q (w 0xe4399824f0e82 0x3cc37b424f866e 0x2ac07c8143020a 0x242430683d30862) (w 0xe43998a69102a 0x2a0e05880f28b3f 0x50c08286d90dee 0xc0c2cf4aa781f2)) (q (w 0x188439a8337049e 0x93e3a187390e6e 0x1a5a2cfc3030c11 0x1834218831915e6) (w 0x2a9c01c8733102a 0x188601c87330576 0x1cbc453814300fd 0x1ccc3a084c7102a))) (q (q (w 0x167c310407f8072 0x1ccc127807f154e 0xf9203fc7390072 0x9c453d41438802) (w 0x1fd4261424f84a6 0xd94571459f857e 0x1cbe4da83e48c43 0x17223fac2bd1155)) (q (w 0x7142a948a78af2 0x125409d8474954f 0x12560fa85228277 0x174a571c09901c9) (w 0xe1c29845d3866e 0x2bd614f82fc95e3 0x1c41988a2b009a 0x1c257bc91504e2))))) (q (q (q (q (w 0x19742874af984e2 0x2a2439c465d8672 0x2bee005826c9513 0x2b261a48ac9106d) (w 0x2a9257ec48b090d 0x208c54f88470606 0x197254fc0390e66 0xafc17e4aa586b6)) (q (w 0x1a5c580c04d15ff 0x14ea581c3030632 0x2be41c64aa5954a 0x1cf44248af695f3) (w 0x1a5c081863e95ef 0x2ac581843115ee 0x2be4198834507a6 0x2b2439b880d04d2))) (q (q (w 0x1ce401c87330e6a 0x2a2c544839500fe 0x40e39c8a891046 0x136c32d84910aed) (w 0x2a941ad83130a1e 0x190433a8a590a76 0x40c3a084c7102a 0x1cc439d8a9f0e7e)) (q (w 0x1fc27187390e26 0xac43fb407f9512 0x2a24536807e8207 0xac417c407f8e72) (w 0x18fe12886768aef 0x1c232dc7fb0c31 0x1c639e825d068a 0x245233bc84b0601)))) (q (q (q (w 0xb544e647f784e2 0x7662cc81d88ff7 0x10ca2ccc1d509dd 0x29644cf4823941e) (w 0x112454389031282 0x131c01c87310e76 0x2bec40949038e82 0x277c45688c70702)) (q (w 0xc5c2e288df0b82 0x267e1fc83f70856 0x9724e6c2bb1565 0x290442382970bb6) (w 0x115c481873f0fce 0xfdc1f5873d139a 0xfc439b86d907f2 0xe4399873900fe))) (q (q (w 0x267c21945db8e86 0x1fc38987310e76 0x205430680390e72 0x10ac25b8944933f) (w 0x240c263873f133e 0x176c39a89cd0e82 0xfdc1f580390e66 0x1b641f8873707f2)) (q (w 0x12de3a1873900fe 0xc64206839d0fd5 0x240c26388150c1a 0x10363a087310e76) (w 0x1440878a3906fd 0x10344068697151e 0x1cdc05a80390e66 0xf8c19885db0e6a)))))) (q (q (q (q (q (w 0xfac05a83e50576 0x1bdc01c87330e6e 0xfe436c8743096e 0x1ce403f83f107ee) (w 0x18d44b48a78881b 0xaec3a0844914d2 0xfac36c80b507ca 0x1ce403f83f10e6e)) (q (w 0x26e23f5c0390e66 0x1fac206842b073a 0xaec3a085db0e6a 0x12dc37b80b507ca) (w 0xfac398873b0e86 0x1fc1f887370db2 0x2af401c87330e72 0x1ce403f83f10e6e))) (q (q (w 0xc0c15e88b2881b 0x18342ad8a8f0866 0x103439a8815101a 0xfc439b80390e66) (w 0x1cd4545807f0e72 0xd3a03fc739081a 0xa6c307440d86ba 0x13417f44b78902)) (q (w 0x1fae00f83008bb7 0x912403c273100d 0x16b4219852709b2 0x22b440a88910ffe) (w 0xd1c48d48b3901a 0x251650784e09207 0xf5a4cfc33706fd 0xbfc14f82771406)))) (q (q (q (w 0xdf439a49b985fa 0x26e412f82770792 0x26e61348a8f05fe 0x1fe39c8a7100fd) (w 0x1d024e6c33706f9 0x174c158867514e6 0x9dc147873514ae 0x297c45e887305fa)) (q (w 0x14fc3a283950e7a 0x1d1428385ff009a 0x22f422283950a7e 0x1ccc08a873d14be) (w 0x21ca2e9c07f0072 0x1d0c131828f009a 0x297c45e84450ba6 0xe439981150e7a))) (q (q (w 0x20322e9c73700fe 0x1d0c28385ff1372 0x22f4439828f04c6 0x1cf401c873314be) (w 0xe5403f853f0e8a 0x111439b85d3009a 0x45439e8a5f117a 0x174e03f80390e66)) (q (w 0x21cc525828f14ad 0x22f422285d3009a 0x1ccc08a873d14be 0x16ea2e9c07f0072) (w 0x13741e881590666 0x65c3208269039a 0x123440a880d0372 0x1cfc39a806f00d2))))) (q (q (q (q (w 0x9cc1388293053e 0x1cc439d887305fa 0x1ccc52f88bd0e26 0x14fc3a2873d0072) (w 0x1ccc026827f00fe 0x295c1f581150072 0x174c1ff8737080e 0x242c1c1403980fe)) (q (w 0x41c4e7419787a2 0x1a5c3ef87450d72 0x1b6403f853f0072 0x1fe13887da8073) (w 0x12922e9c35d1461 0x16ea2ffc29b02de 0x114430746978a1a 0x146409684d08e27))) (q (q (w 0x152c2c2817a8e7b 0x242e032811a90e7 0x1b6a4dcc10b0d75 0x8dc3a349cf8162) (w 0xaf447780f693bf 0x10543a7874d017e 0x10a4314864f0826 0x28e60c684c09407)) (q (w 0x1d2a520c189046d 0x13043ac4a4b861a 0x6a252bc4c5098e 0x16544ef8a6d82ee) (w 0xfc41f2874e94e3 0xe8c35d4a7987d6 0x88c3ae4a898eba 0x295c18884de9517)))) (q (q (q (w 0x295e02b80230e96 0x8452b8a710c99 0x70400f8a070d32 0x29e42184a57806a) (w 0x26e64dc8a710c32 0x7c0118629006a 0x15c3a5830f037e 0x12434c8a570ea2)) (q (w 0x295e0c5823a8c53 0x130a314c629111d 0x12642dd488f88a2 0x6fc4d54a71892e) (w 0x63c0c487590e5a 0x28407b4a79846e 0x3cc08886da953f 0x277a55ec629139e))) (q (q (w 0x18a417e89cf0052 0xfc4472874e93bf 0x2af43a889cf07d6 0x43c53c86989593) (w 0x184c4a086db0e8e 0x3cc07c8ac90862 0x2af43a88629139e 0x1d424efc9df0606)) (q (w 0x277c501cabd1406 0x15662ac89aa93bf 0x1cb40df803f1371 0x1a640148189061e) (w 0x1b6c3a3810f046e 0x1d4450189df0e96 0x18a44e780f3157a 0x26e61d68a248c53))))))) (q (q (q (q (q (w 0x153a4e7c05905f9 0x101412e49df815a 0x6ec0924a03880e 0x1fe615887f894f3) (w 0x1b6a55ec7550265 0xd7427c4ac9880e 0x22c35d4af786ce 0x2bee0c5823695f3)) (q (w 0xc0257bc45115ed 0xd741a54b0380b2 0x26440ab81b6960b 0x26da583c18d02af) (w 0x44407949b786ca 0x28da585c0b31613 0x2c36034806d02da 0x704400c48d1001))) (q (q (w 0x2a442288942961f 0x78428984fa9287 0x2c4628e853a83c3 0x1a1a2f6c5ed1469) (w 0x6a406f84ef00f6 0x19042ca857112a6 0x263c49989ab0c9a 0x4e40a080830986)) (q (w 0xe443e084550662 0x14cc4d483e90e72 0x21a4010801f00b2 0x11ac3dc87bb0ef6) (w 0xd443688e90e0a 0x37e4bd82f90606 0x21b41c5801f07d1 0x2c4e4bd82f711d2)))) (q (q (q (w 0x8440f4823703cd 0x263409f8987041e 0x8400f80591352 0x24ac17b813510da) (w 0x2c4c474897b04ee 0x261e09a81b685ef 0x25ec47482770fd5 0xf9406186fa8fd7)) (q (w 0x23a443e832f05b2 0x6aa589c05d10da 0x26ac326859505ee 0xbf401a859f131e) (w 0x11ac22a8b1305f2 0x2c4e382831912f6 0x1fac43e8a3d065d 0x21b44bd88e91156))) (q (q (w 0xfa44df89b490fb 0xd2458949bf87be 0x17443e892b137e 0x21b44bd88e9126a) (w 0x21f620086d480bb 0x21b412e834307be 0x25ec15e893511d2 0x25ec18f832310da)) (q (w 0xc7c579897a863f 0x26fe1f4886c863f 0x28f612e836507c5 0xc7a589c9ad08e9) (w 0xc7e436897b057a 0xc04299801f07c1 0x24d458ac2bd05f2 0x23a41c6886d12f6))))) (q (q (q (w 0x2c6616c832e962f 0x9c418f89bf136a 0x246c474897b162e 0x21b415e886d12f6) (w 0x255426d49bf92f6 0x259c24684e912ab 0xdec2744b178e22 0x200c52784e886f7)) (q (w 0x193432085b712a6 0xa5c08681c71356 0x293e18c825d15ca 0xb64436886912f5) (w 0x1a4c3828935149e 0x1c3c1a18331063e 0x293e474886d0692 0x25ec52782bd05f1))) (q (q (w 0xc7c3498319162e 0x24cc4c784c70e0a 0x23a443683490e1e 0x2382527c9bf0662) (w 0x19043f78479026a 0x71c02e89ab131a 0x9c41c5825d0566 0x24cc18c8a4f04be)) (w 0x263c4df83490686 0x21b44bd88e9126a 0x17618f86930e0a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(24,990904628702060698),(28,11677712430),(46,8634085119680932732958),(47,114363101438023),(56,73450914479689449346547758),(63,8966104026902922125513),(73,436899197002973215),(103,12765845008632473411666),(111,304926567784362766187317906395531688861728),(129,1058459725644046478),(146,222108060024866),(157,13208413748962376736809),(161,8412701696994047139994),(162,423388948615282714),(163,10847144907794660253702),(164,10847144912192706764806),(171,1035927981598785678),(175,4206335085348504535074),(188,19998818347),(189,19999309867),(203,232760536037201907819716591638),(222,1657391190573965353),(231,11879694480),(232,102815746965555),(236,219905949851666),(237,168232929878034),(240,1121529913046163637),(247,136355885252793),(257,1058470172011749578),(274,120410617757883),(295,8929206035155875651785),(304,1914087023150121030),(305,1094498417932353582),(307,2028456387322359838346025126608914),(308,3514715),(309,12027664488512367419398),(310,12027736546106405347334),(311,6775131975356348764950071230414920),(337,450385254390497314),(338,2332724719933924086383570313297926),(340,1486237360290627659),(341,262473514573395310948597170242),(342,6775141880085588885621298107613254),(368,11437373169657520209951),(379,8265037648218741792807),(388,129207382007967),(399,1008893187681148958),(412,14942313105852063088706),(414,8929206035155875668169),(415,916177787583101432530488442964),(416,12470512453668838203410),(440,299616552599009877521965965362),(441,12986944728738264948816),(443,123153423269945),(445,1616856045618741330),(479,8670983144970466771151),(483,8929264583050610270409),(512,1026942225773822109),(513,129207784677578),(517,123160135155868),(518,133055538471123),(531,117571578160276287869534238),(549,194620672491619),(550,194621209362531),(551,194621209395299),(553,15705358563),(554,16242229475),(555,16242262243),(585,932332544577454225),(586,113643491678315715204898855),(589,13282196222757367775272),(593,128108541313192),(594,136355079848104),(603,9150625517433354133702),(614,14647165200672710262850),(615,15906717900),(616,15906472108),(647,1675405039932162132),(651,134706416484532),(652,136355885252788),(655,13577348622738778431536),(665,125359158403281),(670,3539038),(673,1751936541212688390),(674,1666398390298755122),(675,1769950939722170374),(676,1787965338231652358),(677,213311967002658),(678,4206308036808745959442),(679,1823994135250616326),(680,1842008533760098310),(681,224856839094306),(682,117655865049145),(683,1896072624640409638),(684,176478797561904),(685,3514655),(686,284758551601710759150759493654),(687,16643465271),(689,3514641),(690,3449113),(692,3383583),(693,2810143),(695,111838699131638170830815314),(696,3547423),(697,216060746072098),(698,218259769327650),(699,1058460275534569670),(700,14499591248083033849922),(701,118478272524987259750563870),(702,113811198918822),(703,3186983),(704,1040450275608510671),(705,133606502392039),(706,3186987),(708,3350827),(709,3383599),(712,2482270),(714,3547439),(715,3186995),(716,1666430276136091730),(717,1382641371768307718),(718,2892087),(719,129207784571087),(720,1400645325454360590),(722,87971601801366),(724,3350841),(725,10551929453568162258970),(731,3547457),(732,102266997989527),(733,32946918311655342468300834),(734,3187043),(735,436900847076180047),(736,3187015),(737,12987232960764153921616),(738,15052993570294320398402),(739,3219787),(741,3318087),(743,3187019),(744,3219795),(745,120960977674453),(747,1049465172316979367),(748,1090000867498418331),(749,114363102445713),(750,3514703),(753,86441664446133808216096785),(754,396364600662482975),(755,32342603034359509086306383),(757,6774859662702258768415708425093199),(758,13356541721272637874250),(759,1441182120549810201),(760,544999333834850398),(761,522480785271013458),(766,8560329705974331457736),(767,136355079987377),(769,69521536631065378811396296),(771,122408203798455938494070850),(772,436900847076114464),(773,114363102478495),(775,9150625517433353994438),(778,9150679560628882538706),(779,123159933214815),(781,436900847076106272),(784,1058466323519676623),(785,1089994268951330911),(786,120407261962382),(787,10551974489564368805902),(788,12215115830),(792,198468560027682),(793,2974017),(794,3416427),(796,3481963),(799,8671005660219488985293),(803,103367400751573946060759059),(804,129204361674911),(805,1558298803491651610),(807,1008919578443243574),(808,123159933730911),(809,3449203),(813,194067560792096),(814,297140974715023048832254017602),(816,3948026620722459328591),(818,4464634542775094444088),(819,3088753),(820,74962330094208005954928838),(822,15839617250),(824,114363102478407),(825,247614909555980318217855107106),(827,932353985255563406),(828,232756605736840407239085965329),(832,1013431426153570463),(833,32039412254177977467813894),(834,539785080026943203427597344800),(835,3689646075959501275142),(836,2028466290842674116885172300431366),(837,581901340111485295569820836040),(838,2629726),(843,299616854609126362047215632418),(905,74962366992199753001402566),(919,990912328505090250),(926,1117027413668823244),(1005,1094495120471548102),(1006,1008901983707070513),(1007,11678122033),(1008,1504255607157899334),(1009,196819561537603),(1010,196819561537571),(1011,1044962122311327951),(1012,113813011112078),(1013,8523404679431622713439),(1014,11142049619144025038865),(1015,3383655),(1016,202317321011280),(1017,29319698112943136233275424),(1018,1040451924875935951),(1019,118211460325577),(1020,1058459725644292241),(1021,1026942225236975816),(1022,28411823012470417455759374),(1023,3449209),(1024,4464575984981600763936),(1025,175925618802705),(1026,1094503917638443206),(1027,1121523315976560841),(1028,1693419988130259032),(1029,240188780772685932243049463830),(1030,3506270),(1031,2842718),(1032,423355959239458838),(1033,423355959239426062),(1034,3383390),(1035,544992735825428536),(1036,711635265403674654),(1037,1058469622188753101),(1038,29319698112917294823981078),(1039,53332421574688),(1040,102815075917966),(1041,13614134027244456771616),(1042,436900846807679008),(1043,58830180974640),(1044,4464634540025912688710),(1045,711647912471961630),(1046,3481959),(1047,1914086473058533414),(1048,8486326530506415726742),(1049,544999333499224152),(1050,963836847221055574),(1051,1058466873409683663),(1052,8486331036855292018862),(1053,1950089428668399638),(1054,1094495670428688586),(1055,68916704768359992030445718),(1056,8412692695292820635790),(1057,3023183),(1058,544992186069549104),(1059,127008023118031),(1060,1026937277300465809),(1061,111611168940174),(1062,1035945575932575886),(1063,11142297321521979711530),(1064,12550619179),(1065,1094477526137757846),(1066,3984857034282886316046),(1067,1008872843427651671),(1068,133603213631658),(1069,175925618925600),(1070,544999332895195192),(1071,2482463),(1072,123709756661919),(1073,108205613165563492789141574),(1074,932341891634348191),(1075,123159933796447),(1076,120960977592518),(1077,120960977576090),(1078,123159933337695),(1079,123154966257695),(1080,8043712770668483002454),(1081,477436538968670242),(1082,1013397337400287374),(1083,968374535870169230),(1084,1396182408629731366),(1085,15772434541),(1086,8412710713539150725150),(1087,3023207),(1088,3984965150913935835206),(1089,4464598511777978187824),(1090,4464594007628595003440),(1091,69521315265630145689002184),(1092,133605831188693),(1093,1044962122311065775),(1094,932341340871843994),(1095,1094503917571096746),(1096,3514721),(1097,2892097),(1098,11843246596168608251936),(1099,3481935),(1100,2744623),(1101,3449143),(1102,119861130018911),(1103,3383643),(1104,2892123),(1105,10537361498),(1106,133605831123122),(1107,12064621030353373036610),(1108,8412728729038447321295),(1109,1040449725382910154),(1110,3440734),(1111,8486484158686758821927),(1112,119861130412127),(1113,4464548966684518973472),(1114,3481903),(1115,31131906138136776894717966),(1116,1008893737302753358),(1117,123159665295455),(1118,1026944424327389391),(1119,117661569892447),(1120,3383607),(1121,2066283061725987340310),(1122,1445686270402805782),(1123,3449175),(1124,932333094467485841),(1125,184175446065200),(1126,423364756406321166),(1127,1950085030084919310),(1128,1117010367546572857),(1129,1040432131183337622),(1130,3416445),(1131,113810192195738),(1132,113812004143263),(1133,932341891634380959),(1134,963869287847886934),(1135,14315123807345938333762),(1137,96218677297307),(1138,120960977592474),(1139,96218006151322),(1140,123159664902239),(1141,16309330098),(1142,7933050325029493072014),(1143,66196621656208826298458254),(1144,1532082),(1145,102816283836559),(1146,123159665131615),(1147,1008909132344590382),(1148,96217939001494),(1149,1062978718233223343),(1150,12550619187),(1151,15100477464),(1152,1094504467595583658),(1153,1094495670428672207),(1154,3383631),(1155,2892111),(1156,3416411),(1157,1008921227375681692),(1158,120960977617101),(1159,968388282987126926),(1160,114363102445711),(1161,2744607),(1162,13960339654),(1163,125908443971679),(1164,927837191353917486),(1165,120960977617103),(1166,1040432130981970062),(1167,1040443126635159694),(1168,8929260079443331440723),(1169,1117012564959494239),(1170,1612355193964904486),(1171,1117005967889727583),(1172,1117010365936238687),(1173,1035951070201561183),(1174,8633787858466026315806),(1175,8929278060856559296542),(1176,8634085096041432768608),(1177,73148646171804746002489439),(1178,125909115060319),(1179,16309330130),(1180,102816149790862),(1181,113812004274351),(1182,232747236229651964539936358414),(1183,990879889623326868),(1184,3481969),(1185,1094503917571113162),(1186,194070782279728),(1187,15906513068),(1188,123159598211216),(1189,3383659),(1190,4464630038625644118090),(1191,1441182670238515217),(1192,3984965120673943175182),(1193,3383667),(1194,203966655561808),(1195,35063091961344752762634262),(1196,12550750259),(1197,102816753819802),(1198,117654254436385),(1199,13208332681418425950255),(1200,247613398103517356855681761286),(1201,3689646074309831180294),(1202,837748151007035408),(1203,1116979576859156510),(1204,3416435),(1205,3088755),(1206,31435871654542306642804758),(1207,1008899785354903603),(1208,15772434587),(1209,1058466322848465038),(1210,15772434575),(1211,1445686270402904086),(1212,1693419987257720888),(1213,123159128031327),(1214,1058469071358771295),(1215,96218408665131),(1216,202863653814304),(1217,114363102355626),(1218,1360165705768886314),(1219,96218677100583),(1220,123151745228855),(1221,129207784538314),(1222,1008901984646586414),(1223,1053965468711075935),(1224,96218677321870),(1225,51680804995104),(1226,123159128260703),(1227,11437445227251558137903),(1228,123159933567071),(1229,1035951074228093023),(1230,1035951073422786655),(1231,103367400751576146292432918),(1232,1008859098928046103),(1233,68917073721256414755258518),(1234,1035946125889749142),(1235,1013428127551529110),(1236,1094495120404332698),(1237,202317320814640),(1238,3449191),(1239,1013429223841546390),(1240,1040449725315760270),(1241,1013430326440575130),(1242,13960339611),(1243,8412728729038447386824),(1244,4464548966684787212313),(1245,792729752423358606),(1246,1026942225639637192),(1248,936862535503962271),(1249,968388282987135177),(1250,118211594494102),(1251,120410617782426),(1252,99517681959056),(1253,1026944424662982860),(1254,103367400751576146292432966),(1255,114363102478511),(1256,1026944424931451080),(1257,13872496542212252172313),(1258,1013431422864801934),(1259,7969961829225159319755),(1260,990912325283471517),(1261,3023159),(1262,114363102093454),(1263,122407096840658888262115334),(1264,1526756559844163590),(1265,1914089222441615402),(1266,932356186829086879),(1267,990912325283471514),(1268,1035928531555958934),(1269,125908712800351),(1270,1117012568180719711),(1271,87971601793169),(1272,981897980679020598),(1273,119860592631832),(1274,134156726853683),(1275,1094477526070509718),(1276,125908444364895),(1277,1094503914618151066),(1278,30226244885683271100596258),(1279,963883579619401744),(1280,963883581632667694),(1281,1026944424931295389),(1282,93700237342158460817915926),(1283,123705729695889),(1284,1053965471932301407),(1285,1008919577906372654),(1286,113810192195734),(1287,3023201),(1288,1094495120471548054),(1289,1058466873409659034),(1290,1094498968963555482),(1291,1058466322915647686),(1292,1049462423001047200),(1293,93468153200689),(1294,10551929440923711389721),(1295,1094498968359362743),(1296,133056142303399),(1297,544998783139381304),(1298,436900847076180000),(1299,127558852591655),(1300,127006881423399),(1301,53332421525578),(1302,127000640020519),(1303,127007620407462),(1304,14765744338),(1305,120409074057375),(1306,199018786078794),(1307,13356040329),(1308,129758144315567),(1309,252563344724350999822212415494),(1310,68916852369334729294020762),(1311,1040449725517127830),(1312,12550791322),(1313,120960976511003),(1314,1058470171944542412),(1315,936862535235395729),(1316,1612355193965133894),(1317,927841585306673206),(1318,202318260568105),(1320,1099011914909311159),(1321,468418345470132256),(1322,8486475169637500305608),(1323,1058448728716075162),(1324,1657384043413250121),(1325,12549775387),(1326,133604756594739),(1327,123709353738286),(1328,127558852821031),(1329,1657384043480358991),(1330,436900846807670816),(1331,12766097270135124099163),(1332,3407966),(1333,13873608934620693921833),(1334,1360181098931675150),(1335,63778922938460),(1336,36574027906483543310090274),(1337,1711434386572664924),(1338,36574286174413574424428624),(1339,129758144053347),(1340,1819509228327788578),(1341,8929206035155875692742),(1342,1666456668710273139),(1343,59380607991888),(1344,113810125045910),(1345,87971601817742),(1346,113813011087519),(1347,3473502),(1348,1116992769119412278),(1349,1116992766971658265),(1350,74962366992199753001500882),(1351,3514711),(1352,1094504467595583690),(1353,12322848430735546228806),(1354,3547447),(1355,423369154989801494),(1356,67963555842068352477073370509482319890),(1357,4464535452035131523097),(1358,436900847076179993),(1359,963870386486984846),(1360,1026942225304133832),(1361,120960977158287),(1362,63140763971218915807341201539184787522),(1363,224856839168034),(1364,8486466158589753508040),(1365,129207382007965),(1366,118211594469465),(1367,1022640630961644136171813126228),(1368,1657384043010449456),(1369,120960977551517),(1370,12986944728738600443936),(1371,133605428519127),(1372,8486475169637231820950),(1373,69521204589668203077492895),(1374,819754099772031030),(1375,1044962122311065769),(1376,1121523315976364201),(1377,1121529913046130869),(1378,118761685434439),(1379,1630361895557636173),(1380,1013431425952038966),(1381,1040450275608510665),(1382,11843246596168608317472),(1383,8560329705972183711912),(1384,129207382007995),(1385,127008761258150),(1386,74962440756647601322213550),(1387,1396214294534086678),(1388,12550750365),(1389,15772115101),(1390,226503153811488),(1391,1058470170937868475),(1392,1089973376687325334),(1393,86441664482175249685929998),(1394,1121521666105204940),(1395,202317119479885),(1396,8117522254519789109388),(1397,133603213631642),(1398,1657383493724545103),(1399,1121529911972421813),(1400,75264635327071961598066839),(1401,114363102478481),(1402,114363101986891),(1403,1094503917571219669),(1404,819702964561371159),(1405,129205167055002),(1406,127006881923177),(1407,129206576603278),(1408,129206576603281),(1409,113813011087535),(1410,119861331804371),(1411,1058472368484507790),(1412,1013397337870123150),(1413,1013412731167154318),(1414,7674741838959682371724),(1415,4464575984981600755744),(1416,14020070490954846142553),(1417,1896072624640639014),(1418,8412701705241055846598),(1420,1008927826593251472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539050,get4 s2539050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x974470c2db0b3d 0x12f4474893504e2 0x285a4dfc97d12f6 0x130c0ca89bf128e) (w 0xd241a18455097a 0x25f4436897b11d2 0x285c299838c92fb 0x9c443e49bf906e)) (q (w 0x25ec41b88e9137e 0x1744be893510da 0x131426f405d88d6 0x293e58a858090fb) (w 0x162c260864110f9 0x70c0d58457162b 0xaf44364b178fce 0x10042084b1b92f6))) (q (q (w 0x13041f2834305ba 0x28bc2448457137e 0x1fac4d488ab126a 0x2c6c180802110da) (w 0x17438588e904ee 0x2c540d5441192f6 0x97414b8b16937f 0x22ac18183e505b2)) (q (w 0x26a413b8301006a 0x1fac18f8693126a 0x1644c6802110da 0x23a413b8b1b0602) (w 0x4d44bd805d0e16 0xd0c527431f8822 0x1743858277063e 0x21b44bd88e9126a)))) (q (q (q (w 0xaf4112876680bb 0x17420c897b10da 0x11d40d084b0863f 0x2504416863909ba) (w 0x1fae2ca81a88823 0x21b41f280c30ecd 0x25ec15e805d0832 0x1344bd4a4f90da)) (q (w 0x16543ee81aa962b 0x16423c898d0c56 0x97c01a8b1505ee 0x25f449982f905fa) (w 0x10644bd88ab1256 0xf64474834900ba 0xbde436831f149e 0x40432680df119d))) (q (q (w 0x1f7413883031356 0xc8c352898d0076 0x9744bd83d90fd2 0x24d41a18a4f05b2) (w 0x24ac474886d05ee 0x106418f897d131e 0x4d44df40df80ba 0xc0c2408a2f08ae)) (q (w 0x1fa401080df052e 0x1f7413883d90692 0xc8c352898d0076 0xd0c52782d904ba) (w 0x24d443688e9063e 0x17420c897b05ee 0xb6412e82711606 0xd0c52783d905ee))))) (q (q (q (q (w 0x23a44bd886d063e 0x271c51e405d926a 0x37e1c9838f051e 0x194217bc05500b9) (w 0x8da18fc05d017e 0x2f407b47dd91ee 0x1f72436c76700ba 0xbdc0cf886d01d2)) (q (w 0x230a3eec05d0ece 0x2314122486d842e 0x1d9c410805c9187 0xbde17b87dd1043) (w 0xfa41f2835f1541 0x2704462c28d0fbb 0x7b40f248cf93ca 0x3da474c50309f2))) (q (q (w 0x940ab48f7817e 0x9448581b29257 0x24ce01281b69217 0x55a41fc83f05fd) (w 0x9c01289e504ee 0x189402e493581e6 0x140a4bec65112f7 0x26361a484f903da)) (q (w 0xd244c681e50a05 0x1d840608a40931b 0x194417b841700ba 0x26fe02a8876931f) (w 0x233a51ec151041d 0x105404d87a1057a 0x263c02d80f705ee 0xe2c1f448cf80ba)))) (q (q (q (w 0x279402d80f7149f 0x16c07b80a1057a 0x233e467805d131e 0x233a550c2350ec5) (w 0x3da467c05d017e 0x1744c7805b004e 0x2704058890a962b 0x16c07a80f7162a)) (q (w 0x55a485c05d131e 0xbfc17e82770052 0x55c0c48764962b 0x1744c7805b0136) (w 0x104c467879b1216 0x230a58bc2f7082a 0x6dc09a8b1b842e 0x2c5c13b89e50052))) (q (q (w 0x1b14041805b0372 0x1e6c485809b0e9e 0xbdc20988cf082a 0x279607c805d131e) (w 0x233c4f2893b0ec9 0x24d44c782f70826 0x233c3cd890b0136 0x1054209898f00b6)) (q (w 0x19da17bc05d05ee 0x9dc02e867780ae 0x54a467c8670ca2 0x242e240848902d2) (w 0x1b1249ac2170d89 0x2f43b2498f8216 0x263c34289e581e6 0x2c5e30b80f48d0b)))))) (q (q (q (q (q (w 0x1eac02e89350d09 0x2c5a342c8cf1336 0x233e433805d0136 0x1a1646786850e9d) (w 0x1a1420986171041 0x1a164c487508c2f 0x3ca410c1071005 0x2fc02e82e31172)) (q (w 0x21b245cc61700ba 0x1a940df810712de 0x193c36380490042 0xc7c07880830136) (w 0x17445c88bb12fa 0x1d8245cc2f70e72 0x121a467c1d50476 0x3c402e496f8536))) (q (q (w 0x6fc436497d863e 0x8434f8109119e 0x26c31486c10092 0x1ccc18f897d0106) (w 0x105417b805d0f12 0x1222084c8b9082e 0x15c08448b984ee 0x231417e410980ba)) (q (w 0x25ec30b48c58602 0x9d412e41098212 0x233e09a8a2e8c2f 0x13ba4bdc2771215) (w 0x79c106497d8662 0x2b840aa812902ca 0x2f420987649313 0x69a58bc05d017e)))) (q (q (q (w 0x2f43b34b1d8382 0x13a258bcb1700ba 0x70c34d4b1f8892 0x2c8e26284c09643) (w 0x9aa592c5850a95 0x2c6a453c247114e 0x21dc3144b278382 0x13b2594c05d162e)) (q (w 0xaf44774b2b92d2 0x16540d348ef962e 0x20c07c8b26965b 0x2c9e594813f0212) (w 0x2ca636384130d89 0x2c9c39c84130e6d 0x3dc17b88ef1652 0x1f1239ccb1700ba))) (q (q (w 0x23be23184650fce 0x1db2593c2bd1361 0xaf4180838b044a 0x17439c80f7164e) (w 0x7042f74b27962e 0xa411b89988bdf 0x2c9c4cd89b1162e 0x20fc51f47398e72)) (q (w 0x210241fc2771362 0xe424ccc35d070a 0x3da4cdc29b0522 0xc7e39c805d063e) (w 0x265258bc2751215 0x19441f48029046e 0x17418f810901d2 0x4fc2ae4b278e72))))) (q (q (q (q (w 0x1574485899c8abb 0x8dc0c78a0908ae 0x20c17b8a0b03aa 0x26c327810901d2) (w 0xc7c1c5833100ba 0x194459383490c46 0x42407482350e72 0xaa17bc31f00ba)) (q (w 0x265218fc1950336 0x8da17bc73905ee 0x42402e899501d6 0x3ae17b802105ee) (w 0x2b12084c40307c9 0x9d41c8455d872a 0xbdc02b80ea8c47 0xbde47a80eb80ba))) (q (q (w 0x219c02e80c1153d 0x2bac1a6464f81d6 0xaf411283e506be 0x17417b80c10c9e) (w 0x15c07588671176 0x17607588bb00ba 0x8ea075c30309bd 0x16b40ea858b14da)) (q (w 0xbde0e085ef10da 0xf92327c2bd1189 0x1946112834d06be 0x2bd239cc3191355) (w 0x5dc4c248678606 0x22ee1af834c90db 0x25ba47ac13f0f79 0x141c3da496f84e6)))) (q (q (q (w 0x265629f805c930b 0x4ca4cec29104f9 0x444372419d833a 0x282644e805d0836) (w 0x279213ec28f04f9 0x22c444e80571412 0xe8c40049e58836 0x112427548018446)) (q (w 0x12fc16b84c29413 0xfc02286929417 0x1bfc01d869e94db 0x246401c4a6d94da) (w 0x1e3440f878a953f 0x2bae13282ee958b 0x1382593c30d0d3d 0x1144094b298622))) (q (q (w 0x23d647a8750965f 0x26ca598c09906fd 0x265c01c49b3856a 0x2cce04487fc932f) (w 0x14c259ac30d05d9 0x1f8259bc295052e 0x12fc14f84c51196 0x8ea465c30d0986)) (q (w 0x7c0d94b398182 0x2cf605e82369677 0x5f459fcb3b046d 0xd3a5a0c7090266) (w 0x1c240994b4386be 0x13ec45281ee968b 0x2d1e569827883df 0x120a5a4c4510911))))))) (q (q (q (q (q (q (w 0xd7c1a54b4b88a2 0x1edc1d686c4969b 0x154c30f844c969f 0x2d4e15382ea96a3) (w 0x8da5aac0bd10ed 0x8407b4b578182 0xfc43724b598136 0x2d76283879696b7)) (q (w 0x8da5afc5070d5d 0x2f40798b618042 0x2d96224875696c7 0x2d9e1288253081d) (w 0x1c325b4cb5b0dcd 0x2741c74b6b898e 0x62402581b296db 0xc9c194825c96df))) (q (q (w 0x49c0968b4096e3 0xb2c3394b418332 0x137429d84db02ba 0x19ce24684dc82bb) (w 0x17042a54b738382 0x2dde10b86b496eb 0x17454e4b798df2 0x42c35a4a9d8852)) (q (w 0x29a431a84b096f7 0x2dfe05d83e296fb 0x29fa1bdc37b08e5 0xfc43814a7f898e) (w 0xa6c14788049703 0x2e160a781e49707 0xafc548845111c1 0x2e2609a8878970f)))) (q (q (q (w 0x12945674b8b952a 0x2e1c15f8942971b 0x2e3e0b8820e970f 0x6aa5c8c2c10695) (w 0x7044654b939132 0x2e4430a4b958e0a 0x1144384825304ea 0x2d040f18ace9723)) (q (w 0x12fc5a284a50df6 0x1c24505825d114a 0x49c2684b9788a2 0xd1427c8515172e) (w 0x282c5c8825d04f2 0x11443848029097e 0x95c4a14515970e 0x2e5e0f7820c9723))) (q (q (w 0x4a42528acf03be 0x53c5c784829733 0x14645a284fb03ca 0x2e4430a838b1732) (w 0x1c240c6818f04f2 0x130c5488195170e 0x1aa5c7c4510a2a 0x6b40d38a6d0372)) (q (w 0x63400d86f70b22 0x1454261817712ea 0x2e1c45f8293051a 0x2e3c569813504ea) (w 0x83c0f2451588a2 0x1bdc29f8b94971f 0x25d437f825f0366 0x14540c384bf0332))))) (q (q (q (q (w 0x1bea28acb8708a2 0x19b42688a0b031e 0x250a28ac4510a2a 0x13ec28984a504a2) (w 0x61c4858b4503be 0x12240b48029031a 0x2e1e28a880508a2 0x4b40a88b4103c9)) (q (w 0x29b40e189509683 0x25d415f806b0d26 0x122409a88050916 0x12fc26284c30a2a) (w 0x2d0437b8451170e 0xa5c14e851909f6 0x12240b484a504a6 0x6640968515100a))) (q (q (w 0x12fc50584d10336 0x1c120cdc451170e 0x130c14f853f1456 0x13e41a387030662) (w 0x201424e825d0a22 0x11445c38a0b0a2a 0xbf20cdc19b0e12 0x264a28ac32500a6)) (q (w 0x2a1a4a8c10b042e 0x65a417c449105e 0xe8c35e4197866e 0xa5c2524b418ee6) (w 0x215e1ce8856970f 0x215c369839f0f85 0x20d641a879c90af 0x2e4612982570659)))) (q (q (q (w 0x20d642b88350f51 0x215e360839f0f11 0x2e563df839f0d9d 0x2e66368839f0f81) (w 0x82a5cdc0210361 0x16458a4b9d83ce 0x2e6e5cd81b4962b 0x1ad20cdc19b0e1d)) (q (w 0x4343824b9f811a 0x1d2a437c86f0d26 0x2be43a64ba1808a 0x26de1db89b695f3) (w 0x2c124f2c36f13c9 0x11942eb4b05870e 0x1a0621c86808baf 0x267a598c4231661))) (q (q (w 0x118c2ec499f8836 0x178e21285e28bb3 0xcf21b9c41506e5 0x108c323433d852a) (w 0x191e2118ae2882b 0x1852571c4191019 0x118432e4615926e 0xaae12482aa8cbb)) (q (w 0x221a502c1f31409 0x105c2f3488784a2 0x16ee22f85ba8bcf 0x1a5a538c45d14e1) (w 0x106c4e6469788be 0x2e8e1dd824e939b 0x2ad259ac4171669 0x105c2df4ab5882e)))))) (q (q (q (q (q (w 0x16fe20e8660882f 0x11a0cbc41b032d 0x13ea023c5490ac2 0x1af220dc8a50a32) (w 0xf8a2b0c7470112 0x9e4402466187d6 0x2e9e2248474974b 0x27f25d4c2bb1189)) (q (w 0x119c33644c98992 0x120c56984a49757 0x2ebe02a8a82975b 0xbfa4ddc0551375) (w 0x18c424d4bb180a6 0x2ece12f84868c63 0x2ed635283110f19 0x13425dbc04f10e9))) (q (q (w 0x1f625dcc4bf1416 0x4ca5ddc7d1091a 0x2d1c2444bbd8f9a 0x2efe15f884c968f) (w 0xfa243ec94110f9 0x1e725e0c45709ee 0x2f0e3e087ab133e 0x12d25e2c5070f4d)) (q (w 0x141427f4bc7854e 0x2f2e0c58b3e9793 0x13a25e6c29d0029 0xe8c35a4bcf866e) (w 0x2f4e20389ca97a3 0x2f563e685070f95 0x7740994bd78266 0x2f6e1b0851697b3)))) (q (q (q (w 0x2f7635783110f2d 0x1d325efc5070eb9 0x12342914a899512 0x2f8e1a484f897c3) (w 0xf92043c0870aa1 0xb041124be58176 0x2fa60ee823097cf 0x6c25f5caa70b89)) (q (w 0x14fc382417d82fa 0xe4c14789bc97db 0x2ec36a49bd871e 0x78c0ee851697df) (w 0x2fa605b8be88a2f 0x2fc65dc8199097d 0x2eb25f9c1c30d25 0x5441054bf582de))) (q (q (w 0x1986198866097ef 0x2fe6010802905f9 0xbc25fdc2650dfd 0x26a25fec80d0bba) (w 0x1725ffc0250052 0xf642c04c018d02 0xff445482f91396 0x107c36186c504ee)) (q (w 0x300e02e86cb0846 0x300c602cc010d69 0x1af40bb8b569807 0x137432685950352) (w 0x1b4c24684c70386 0x14435c868f132a 0x1ad4366803500b6 0x275436786c30846))))) (q (q (q (q (w 0x17460183dd0576 0x182c36184230d6a 0xf7636184230d6a 0x182e1c683d905f1) (w 0xfec12e82711396 0x1b2c1ee805d07fa 0x1b1420f8c0487bb 0xf7602e843907ba)) (q (w 0x1aca601c43900b9 0xf7402e89f307fe 0x30163e3813287bb 0x301e3c9813f0e95) (w 0x302604c80890d85 0x1af24b6c13f12d9 0x26e602e87671372 0x302e20e841f0dfd))) (q (q (w 0x1af437d808b0ec5 0x2be66048af8981b 0x12ca607c0890d99 0x1eec0994c118c6a) (w 0x30563e281329827 0x22660d4889905d9 0x14f260bc29f0965 0x4fc3e94b2d965a)) (q (w 0xd2406f4c198eba 0xa4414d87da81bf 0x306e04c81fe8537 0x26060e0898116e5) (w 0x21e423a850513e9 0x1ffc44d89ad0a46 0x307607e86c693eb 0x24f260fc0450f19)))) (q (q (q (w 0xcc2044c21808a 0x2f0a064c0c9018a 0x5c0ce4c23951e 0x3f4385419d8042) (w 0x8644c94c258d9a 0x309e0f184fc9327 0x25de10b89770bdd 0x32a614c311104d)) (q (w 0x17440a4c2b87d6 0x7bc41c841a985b 0x20e60f1876283df 0x131425484bd0f49) (w 0x1a82254c29f088e 0xc3418c878915e6 0x162c32084df0606 0x14b41058135034e))) (q (q (w 0x1e74223883909f6 0x12a414f81c10a7e 0x12b426187a48a5b 0x20e614f844702ee) (w 0x18fe3c4863f1489 0x14b43a6813f1659 0x70429f805d1072 0xc0c186863e8a5b)) (q (w 0x1740e08b2c8c7f 0x2bce3a6813f0a7e 0x7be3b181e303dd 0xce20afc50702bd) (w 0xaec3cd4c2f87ee 0x1a8419388869863 0x227445f8101148a 0x2fc459f48878e02)))))))) (q (q (q (q (q (q (q (w 0x30d63b18c338316 0x148a61bc7a5088e 0x25045b985350aaa 0x12342d885b30ffe) (w 0x14d42914c398f52 0x22b44a087ff16e6 0x221a61dc48d150e 0x91407c8c3b16c6)) (q (w 0x1d8c2a087a908d6 0x1e9422385551872 0x221e61b87350f52 0x30de0e08c370e69) (w 0x29445e24887910e 0x2d8c3804c398a0a 0x7540fe80d91877 0x30e407c84fb0e9a))) (q (q (w 0x148c12287630a0a 0x20543ff8555187b 0x190432285b7152a 0x30fe3d484dd0c9a) (w 0x31061f583950889 0x310e3b18189167d 0x12ca622c1351735 0x6e46214c4782ee)) (q (w 0x131c3d4848d187e 0x30f40f788d09887 0x16dc54a88150ffe 0x2dcc32686410c8a) (w 0x111c62187350382 0x123422487a708d6 0x7be44384c70f52 0x6cc17e8177182d)))) (q (q (q (w 0x41461d488780a6 0x305e3b1824501f2 0x7bc29f805d0a79 0x5ec0d34c3b8b6e) (w 0x3126270846f187b 0x28ac10f83350b75 0x18fc18b879b0d86 0x1ddc26e84e10952)) (q (w 0x111c3ce846b0e3a 0x17440a86410f4e 0x30c2254c1ef0a7e 0x2ac3c4864b8c96) (w 0x20e426182371196 0x11b423781a702ee 0x30cc39a853f0f3a 0x12a441cc44703de))) (q (q (w 0x14f4406859504d2 0x12a60f7853f00ba 0xcc40bb8a1f15e5 0x1e6c2628a2b097e) (w 0x312441c863f09ba 0x2034320859504d2 0x14b423588150a7a 0x187c2c48c330e6a)) (q (w 0x1d8c25484e3089e 0x30ec60b844700ba 0x1e940f7853f0f3a 0x70461a87348953) (w 0x12a622387a50952 0x221c0e481cb11b9 0x2a9411f881e8a5b 0x1e6a31fc4c707e2))))) (q (q (q (q (w 0xd417e863f057a 0x78429687350356 0x11bc3c486a10ec6 0xc0c189830d0632) (w 0x305c4d584dd14b2 0x190433a85950c72 0x205429e8a870b5a 0x146c223879f0eee)) (q (w 0x131c29f879d00ba 0x12a422487a703de 0xfe41fb85c488df 0xc4c1ad865c8a5b) (w 0x14b43048a6f144a 0x20543208a59154e 0xc0c443463f898e 0x257431f465d8f12))) (q (q (w 0x1ddc254844908de 0x17428d871d0f3e 0x7be0f7853f0f3a 0x57a237c1771771) (w 0x23440ea81fb026e 0x2f1461c84fb0e9a 0x1ea438e879f0a0a 0x1d8c61987350a7e)) (q (w 0x130a0afc4470f4a 0x15543d444a98582 0x57c291463f8a7e 0x30f42c787ff1136) (w 0x56424c8bad026a 0x30cc39a863f0aa6 0x111c38e879f0ec6 0x187c2c487a50f46)))) (q (q (q (w 0x14fc3d481ef0896 0x18fe1fc8c2e82bf 0x20e62d6815f1859 0x754465c13710f1) (w 0x1b0a579c4fb0e9a 0x1e7c60b8553043e 0x1e7441c8bb98e3a 0x7bc225861f02be)) (q (w 0x138c5ce415f986e 0x30be29f8c2c9073 0x13b25a8c50716a1 0xfcc1ab88a311fa) (w 0x29cc28382cb0b8a 0x12642a9861f089a 0x131c4d584dd092e 0xd6424b85c49863))) (q (q (w 0x12cc29285230592 0x11340bb8a730a0e 0x2a9c39a861f167e 0x30c40dc823d0382) (w 0x1ea43b186e3098e 0x23543ff8941185e 0x16c42d9894b12a6 0x1e7c3bb85ad0b5e)) (q (w 0x30de0af81ef0e3a 0x18c261dc1511735 0x26ac26e831702c2 0x131c38e879f182e) (w 0x2ad432e84309893 0xfc45f2879a8cbb 0x12cc14f865d07d6 0x1cd43508b3f02ee)))))) (q (q (q (q (q (w 0x31240dc81c1038e 0x25742638a870c72 0x1743ce860d0c82 0x197628d853f185e) (w 0x2f145a88499187d 0x1ea4223871d0f3e 0x30dc3b186e30cba 0x30fe0af84c703de)) (q (w 0x17ec0ff80a3075d 0x222c2a981350e9a 0x122c24b84990906 0x8fc292852306b2) (w 0x1e8c223871d0f3e 0x5445fa45fb83de 0x17ea5facc3b1116 0x30c429d86450ffe))) (q (q (w 0x1ea438e879f0eee 0x30fc2a08429098e 0x1e8c5fa88d1048a 0x1d8c371865d088e) (w 0x230461b81ef02be 0x9cc45845fb92a6 0x101420383ff04ba 0x122c1ca8481088a)) (q (w 0x26ac26e85250606 0x19f433d89410ffe 0x15043d488150bf6 0x91407c8c3f098e) (w 0x111c3d18bf511a2 0x1d8c371865d0f42 0x17ee61b81ef02be 0x149429d83031881)))) (q (q (q (w 0x190433186751356 0x234412280f90bf6 0x1e8c2238c3f17ea 0x1b8c32e85410f52) (w 0x131c0f78c370ec6 0x2bcc5a845fb82be 0x1e7c2828bc51872 0x1e860f784470e3a)) (q (w 0xfd417180db084d 0x4d42e285fd0356 0x12042a9854b051a 0x125c24c84450906) (w 0x148c1ca83590916 0x111c07c823f0a4a 0x20542c585410852 0x23043d0853b07d6))) (q (q (w 0x1ffc26385fb0e6a 0x19743d48c310c8a 0x254c61b87630dc6 0x1c740f787a302be) (w 0x91206dc7770f3e 0x19743d480db0aaa 0x7bc0af8c370dc6 0x30c44e40db8ec6)) (q (w 0xd40bb8b0b046e 0x120c09a81ab034e 0x19f44a084dd0916 0x111c2c5881501b6) (w 0x1b8c32e85410f46 0x131c0f78c370ec6 0x36e2fd873502be 0x5dc1f988a3046d))))) (q (q (q (q (w 0x4d416581a70b8a 0x1964241853b0b2a 0x122c24b8b510aa6 0x26ac26e81bd1862) (w 0x1cd406d86410cea 0x1e7c3bb84c70bf6 0x1ea43d184470e3a 0x30dc3b186e30cba)) (q (w 0x52206dc1ef02be 0x5260d381a90012 0x2f92213c04f1615 0x12cc44e829f07fe) (w 0x9e22fdc94b102a 0x1204222828d064a 0x29cc1ca848b07d6 0x198c33a85250a46))) (q (q (w 0x11340bb84270bf6 0x2d4430f8b3f022a 0x71455387350d42 0x150426381c1038e) (w 0x1e8c223871d0f3e 0x1d8c371865d0f52 0x6e40f7815f186e 0x51a06dc0db047a)) (q (w 0x2be4380415f801a 0x109e588842c83df 0x12c210dc21b0aa5 0x2d1c4a5805912fe) (w 0x54424584dd0c82 0x124415145fb9116 0x190431c84dd0962 0x1e8c2638815150e)))) (q (q (q (w 0x30d43d284c70bf6 0x1c743cf853f00ba 0x1e6a2fdc19f01b6 0xf3414f83eb07be) (w 0x2c7c51a8a730662 0x17c44a5895311aa 0x1e9c5e286410c86 0x1e942638c4309ba)) (q (w 0x1e8c24680db186a 0xf362fd87a917ea 0x305c25882150545 0x205454385ad0c72) (w 0x131c06d871d0f3e 0x1743ce8c350f4a 0x17ee3a6819f0a7e 0x8dc05980bb1139))) (q (q (w 0x252c40a84b102ee 0x190e15184b08bfb 0x754478465d898e 0x18f454a81fb0f43) (w 0x1e8c24181350cba 0x1374245848d0932 0x1d8c37185fd0c82 0x1e7c61a87a5098e)) (q (w 0x1d340cf80db0e3a 0x17ec46885fb0f52 0xe9451243cd879a 0x169c31f8339044e) (w 0xc4c0b08573024a 0x137426f8c170512 0x2a1c40a89410b5a 0x146c38e879f0eee))))))) (q (q (q (q (q (q (w 0x14fc3ce895d00ba 0x1d8c56d86e28ae7 0x17ee0888b628b4f 0xffc32ec0bb1425) (w 0x20544bfc89d117e 0x1372509c6e30bf6 0x1e92579c5230a6a 0x17f437145a78b4e)) (q (w 0x2c2e26380db0ec6 0x2a845bf81e30699 0xd4c1f9879b1146 0x14ec1f582cb0672) (w 0x4943b186e31872 0x26ac26e81bd092e 0x1ea458586410cea 0x1c743cf87770ae6))) (q (q (w 0x169c26383cd0e6a 0xd6c5124b1183e6 0x49431f833914de 0x26ac10a8313062e) (w 0x16b4320895d182e 0x14fc617805d0f3a 0x131c38e879f0eee 0x216c07e86c28c7f)) (q (w 0x17f42fd85ad0e02 0x23442a087630dc6 0xf3439a80db0c7e 0x2c443a685a7098e) (w 0x152c2bf8148879b 0x15f60c6857c8293 0xfc43cd865d0dc5 0x2ec37145fd87d6)))) (q (q (q (w 0x1b8c2fd897e9623 0x1d8c5098c2c92ff 0x25fc02e4a138f4a 0x2a865888aa092ff) (w 0x14b43c482830559 0x10c41f883f90bfa 0x1e943cf87770866 0x2ac32545d58baa)) (q (w 0x192e14f84bb046e 0x284a588c1e311e1 0xd457a4a139616 0x2c2e1aa85f295eb) (w 0x1714296850b144a 0x225c2ea8313062e 0x1e74543895d1772 0x36c3cf877700ba))) (q (q (w 0x25fc5858a708bab 0x36c38e87770a4a 0x190426f84e10aaa 0x1e9c3b18a130cc6) (w 0xf3422887a9178a 0x11141f58a6e9617 0x25fc07c84d3072a 0x1ea412285230a4a)) (q (w 0x2c2c2aa83030a7e 0x175429f87a9178a 0x16b41e684510f4e 0x1d8c50986630c1a) (w 0x14e421845558f4a 0x19c423945d589be 0x20b448484d30c96 0x1ddc5438a69154a))))) (q (q (q (q (w 0xc4c18180db0f3e 0xc343c485fd062e 0xc343c485fd085e 0x1743ce895d0baa) (w 0x2bca269c51b0a7e 0x1ea42468663047e 0x19d422a84e309a6 0xf34509860d0c82)) (q (w 0x2c4446845d58f46 0x138c26985d5048a 0x1d8c2aa87a308aa 0x190430685ad079a) (w 0x134e3d28a130cea 0x1556263863f0ae5 0x2a840bb889d16f9 0x1d8c06d81e310b2))) (q (q (w 0x2ec153879a8ae7 0x5dc16382370636 0x131c06d84b1146a 0x36456b8aa08bab) (w 0x18d454a8a69113a 0x8fc08085d50c7a 0x36638086e30ec6 0x1d3406c88d10489)) (q (w 0x15d42fd85e10ae6 0x126424b87630dc6 0x131c4d5842909ba 0x16b438e879f0a82) (w 0x129c22b8a130c82 0x134c2aa87a9079a 0xf3602780f281b3 0x6ca269c04f117d)))) (q (q (q (w 0x15ce4ba8555831a 0x131c54386390c85 0x24e402984d28aeb 0x36c38e879f0aea) (w 0x70439a81c50372 0x169c06c81c70d42 0x18e425840d98ec6 0x134e1f8843081b7)) (q (w 0x1aa2bac0590365 0x2c44f745a7946e 0x17f602a81b68bab 0xaec44e463f8296) (w 0x71c5944643917e 0x140c452834a8c97 0x134e18c84d28ce3 0x2faa38ec0950a85))) (q (q (w 0x2c6417e47358626 0x23c38e479b8fd2 0x2dcc4ed88788e3b 0x1042a7479d827e) (w 0x234638e854a90b3 0x231242fc85f0351 0x24e62618975004a 0xec62bc85f90761)) (q (w 0x17e60c981990981 0x2afa4aec44909dd 0xa7c17d497f82e2 0x284e0a58b9c93df) (w 0x83a51bcaf50965 0x1bc2550c1350106 0x86436d4abf8a0e 0x166e2cd81da95af)))))) (q (q (q (q (q (w 0x2b6257ac9df0249 0x159c0574b0b8312 0x6d401c40af8a92 0x6e401a81350346) (w 0x48403d859a8a93 0x166e00d80cc8acf 0x2ba58cc26512bd 0xc645934b7d8086)) (q (w 0x2ee624f8486964f 0x6ca5f5c3690a2d 0x2e8437c4c178392 0x157c54586ba9743) (w 0x2ece09a8bb29517 0x2e7e1b78af9173d 0x2332616c04501c9 0xf241bf48cd827e))) (q (q (w 0x20345128811151e 0x2ac60e08ab08793 0x2ad2617c2c10981 0x298a618cab1141e) (w 0x2ad2531cab5141e 0x1a8a4a2c30d128a 0x224c42d4c3587e2 0x2e4c5754c37956a)) (q (w 0x53c5ce4aeb827e 0x4d4109820e9727 0x9b25cec1ab048a 0xb1c1ea4c398506) (w 0xfbc53486091212 0x310e2a9852c987f 0x802624c1c11325 0x134426045a18b42)))) (q (q (q (w 0x31362628b729897 0xf4a627c1650905 0x11e2152c3d5054a 0x131c3ca43d384ca) (w 0x2b5e56b86f287ab 0x31463a582190f31 0x2af655e82191779 0x1eb438f877913f9)) (q (w 0x31561f887b298a7 0xf9a62bc03505f5 0x64c09943e787d6 0x316e09f8ba698b3) (w 0x31763b68be10ee5 0x1bea62fc1531759 0x5d2630c761008a 0x131442a4c63826a))) (q (q (w 0x4145bd485582ee 0xe7c04583c896f7 0x1b5407f86b28793 0x1b041d6879898cb) (w 0x31a61d6877298cf 0x1af2635c6a90265 0xe7c3664c6998d2 0x31be20b86e098db)) (q (w 0x314065836b0101 0x138453884de818b 0x31c64a384c086d7 0xf82639c4b70721) (w 0x23bc63943e18172 0x1fd41e34c7384ee 0x1f9c25b860f170e 0x1fd6235827711de))))) (q (q (q (q (w 0x2e4a5c3c46b18e5 0x11942404b938252 0x31d613b839098e7 0x205a63bc18f0985) (w 0x9dc4204c79891a 0x31f6263867298f7 0x120a63fc4c714dd 0x1e92640c14f02de)) (q (w 0x2c446b4b95972a 0x1af41cf876291af 0x321602b8afe9907 0x212a312c0490c49) (w 0x26c07a484b8092 0xa6400a4c878092 0x3c214cc06700da 0x322e04d8c898b4a))) (q (q (w 0x2e7a5e6c1731799 0x10745a94b9f83e6 0x175608785d496a7 0x8d2610c4251841) (w 0x104c2694c8d83ba 0x134e22e86308827 0x2d42151c11f0545 0x106440546318246)) (q (w 0x202e2128b2e8833 0x18c2597c41d17f9 0x1074152463188c2 0x6560ca8132854b) (w 0x1c2a5a8c4c70f7d 0xc443b04bfb97f6 0x2d043b14bfd8d36 0x1acc07d8690991f)))) (q (q (q (w 0x267c13287b081f7 0x199c4044c918702 0x141c5dd46678ce6 0x32560a88bac9927) (w 0x1d8e3b1839d0ecd 0x1b32002c00503b1 0x148a0ecc7a30746 0x56c151415d82ba)) (q (w 0x1ffc23a84b10a46 0x190432287ef1296 0x131c224850709ba 0x1cfc3a18741091a) (w 0x229a39dc73b0e8a 0x3052008c4750022 0x1cfe5eb8523091a 0x284a3a0c3191869))) (q (q (w 0x5a43fa48a78252 0x3c23fac7e71172 0x2b2c12e4a138162 0x325e44486149597) (w 0x1b5264cc3491462 0xe7460940fb81f6 0x1dca5dec8dd177a 0x97c52447638ec6)) (q (w 0x31c457f4c1385f2 0xa40d94c71857e 0x155602585549937 0x216a587c223161d) (w 0x42c35e4c9d8b6e 0x114c646841a993f 0x27da646c1e313f6 0x3232418c1e31062))))))))) (q (q (q (q (q (q (q (q (w 0x10a42a049f7817a 0xbf40cc8946991b 0xafc02c81b30982 0x2e40a14199831a) (w 0x2f405b86d4928f 0x328e11186d09943 0x12a2411c82309c1 0x41437f44a9831a)) (q (w 0x329e2fc81d2994b 0x332654c1b91735 0xaec42641eb83d6 0x32b61b680cc9957) (w 0x253a657c2650f2d 0xd7455c468d8d1a 0x13ba4a7c34f04a6 0x6ca55cc1210246))) (q (q (w 0x25725f8c97517e2 0x32bc3e8495d866e 0x2692657c99f0702 0x6345f8494f929e) (w 0x32c6014865097e3 0x32c411b4cb396ae 0x9c00f884c9963 0x434085868e996b)) (q (w 0x32e64448408996f 0x2d666598b5916ad 0xaf402c89a91099 0x1c0c212878a9977) (w 0x20043604c0b9816 0x32fe1d98518997b 0x330638484250f21 0x330e38584250f25)))) (q (q (q (w 0x1b02662c0fd0d81 0x362663c6b5084a 0x107c3854cc993ca 0x107c3d74ccb8f62) (w 0x10743c94ccd8e12 0x10743514ccf8f62 0x2d7420e898499a3 0x2eae2318baa930b)) (q (w 0x17265dccb51975 0x1bea430c09f10c2 0x20c4669c0d90846 0x2a0265dc8611976) (w 0x218465d8cd5817e 0x88c1d1888290c3 0x1e4c360848d07aa 0x14fc06c84210f32))) (q (q (w 0x220e02e8a010382 0x2006400853f0f31 0x36421087930d82 0x281c07c89ff038e) (w 0x17444180bf11ce 0x1e4a441c861117e 0x71c08384211002 0xf944ff83dd01b2)) (q (w 0x17416080bf140e 0x20064418861117e 0x218602e853f1931 0x265428c812d1895) (w 0xf7c1fd8bff09fa 0x2184229881b0582 0x220e400834900ba 0x9c46618c4d0981))))) (q (q (q (q (w 0x26540db8a9e932b 0x249c52487ef0c82 0x13cc10482050a62 0x2ffc12f84471106) (w 0x330c14d89a9003e 0xf7c1fd825d04e2 0xe3c04d87db0582 0x2184229881b1396)) (q (w 0x20041a4893700ba 0x1cdc20f86f68537 0x200645e82f88def 0x218602e83b30712) (w 0xee41d98b050c29 0xe2c45e89149107 0x1d924cac05d068a 0x1ad2500c6fb083e))) (q (q (w 0x2802582c6c5083e 0x33346058995143e 0x287e14d8cc90136 0x1741a2838b1001) (w 0x19043318af29003 0x88c5248c4b8fde 0x1bdc49181c1091a 0x332c02e81990a7e)) (q (w 0x88c5294c4d9816 0x97c6264c99891a 0xafc4308801071a 0x302c50f844708a6) (w 0x332404d8b05199a 0x20c450048018536 0xd1412e82b3139e 0x2004666805d134e)))) (q (q (q (w 0x32fa418c29b1992 0x13e41c781df0772 0x200402e88310a06 0x268a418c29b1992) (w 0x218618e88bd068a 0xbe412f8c4d1609 0x20c42238453057e 0x33244008ccd10c2)) (q (w 0x21da418c05d0536 0xa6c6648057136a 0x110c02e49a39062 0x15c07a89a3143f) (w 0x1692418c8311002 0x200402e89af0882 0x169614d88311816 0x27cc50d8bfd1931))) (q (q (w 0x3d443a802501f2 0x14fc4f68c0b10ee 0x1a5c339487580ba 0x25043f287e30a46) (w 0x16c42d987ef0ffe 0x67412281590b5a 0x3c407c89f30446 0x15400f81cf0fbe)) (q (w 0x77c24688750092 0x2e5c4fb84cf13da 0x9ec128827f0a7e 0x27ac02e85a50722) (w 0x302c4008cc9199e 0x21da0acc29b1062 0x5640cec97512e2 0xa6c4188c0b1992)))))) (q (q (q (q (q (w 0x6cc0138ca682b3 0x2edc47c818d0c7e 0x114c27b89e900aa 0x33244d2805d02b2) (w 0xa6c4188c0b1002 0x1c2c4a6870e82b3 0x133e26389808537 0x1ffc320867502b9)) (q (w 0x28d41d386371296 0x1124263848d129a 0x1696061865082bb 0xfa41f283fb0699) (w 0xaf465a863780ba 0x18fe45f8159113a 0x148412f83311559 0x254c3ff8a49163e))) (q (q (w 0x112433a867b0fde 0x275c1ef4651891a 0xa6c20f87b48d2f 0x1aba14dcccb129a) (w 0x1bdc52488870892 0x7040e387ef1296 0x221412f86630372 0xa7c11182f912f2)) (q (w 0x332c1ca829b160a 0x1c323f1c4c71816 0x1a8a3f2c7b3083e 0x4bc0e94801883e) (w 0x273c28a8b3b117a 0x9447689891322 0xf941a180c3003e 0x18fc0ac805d1236)))) (q (q (q (w 0x19445394831857a 0x1f1c5ea87cd10eb 0xbe2476c7c50f96 0x17421c89b5149e) (w 0x246e41882bd0c7e 0x2f543e686510a75 0x14fc328c4c70f96 0x269c12e87c50f8e)) (q (w 0xfac1fe83fb1236 0x18fc0ac805d1062 0xe1c48689ca9063 0x10943cb490d80ba) (w 0x28d449784491237 0x131c26d86411296 0x1c342128794925f 0x246e48d870e9347))) (q (q (w 0xf7c4a98331163d 0x24bc26d829f0c82 0x268c263848d0a0e 0x6e4622492f9236) (w 0x10441228475153e 0x19ac07c85b70fde 0x148c222866f0cc6 0x141c49782230606)) (q (w 0x331c29f8927091a 0x330431f805d121a 0x56448d8449098e 0x10464188cc31346) (w 0x141c58f896b1011 0x1741ca83b9124e 0x1234283837a921b 0xe4412f853f124e))))) (q (q (q (q (w 0x10444d28331121a 0x246c224863f00ba 0x20c466189a302b2 0x1046283887486f7) (w 0xfac208853f124d 0x330c4d1891b06f6 0x18fc0ac805d1062 0xb0422a820286f7)) (q (w 0xb04201837b02b2 0x80e0ac845506f6 0x1f8a1bdc3b7049d 0x56402e83b3117a) (w 0x1f946668c0b0c7e 0x2c123f1c2031246 0x3e44c088318446 0x332c37b805d088a))) (q (q (w 0x148c0838b5e90eb 0x243624682231932 0x21d41818325160a 0x7045b986450ffe) (w 0x1746058ccb0dee 0x249443f867290eb 0x6cc12f81350372 0x1645fc82ff036e)) (q (w 0x148c0e38b5e925f 0x2c142468223121a 0xc9426d86450ffe 0x1f8c43a892f0606) (w 0x123402e81591816 0x1f942638ccb1246 0x107c38747e38406 0xfac20848758f6a)))) (q (q (q (w 0x332c31f89230fc6 0x80c3f2815910ea 0x134231fc05d0a7e 0x25c425e831d063e) (w 0x18fc15f859f12ea 0x115402e82031816 0x17c414420382b2 0x2f54224894d00bf)) (q (w 0x29d218fc7cb0f8e 0x12343e38bd5098e 0x131c4aa8b1e8c7f 0x70c4008bf28fc7) (w 0x20a605f88e49003 0x24363d484210f31 0x24be05f8aa301ed 0xaf431b494d8136))) (q (q (w 0x25560ac8203017e 0x80c4aa809b19a9 0x1e4c65e879892ab 0x71c06c896b8842) (w 0x281c4ff80f301f2 0x255402e8203017e 0x2554011863692ab 0x18de1018159017e)) (q (w 0x2fc4df8b591311 0x80c0ac86370136 0x332431bc05d0a7e 0x262422189c092ab) (w 0x21dc5aa80f5004e 0x1744aa809b00ae 0x25e24aac20302b2 0x1fbc24684770aba))))))) (q (q (q (q (q (q (w 0x15762d887ff0b5a 0x2554458809b129d 0x5660ac82030c6e 0x21aa101c9950719) (w 0x10843704637817e 0x174088886b81b2 0x30c1f24955917e 0x10943b04995856e)) (q (w 0x10743b249a58daa 0x1cba4e7c761135f 0x22fc44e872f857a 0x27de0e081aa93af) (w 0xffc06c84230da9 0x227402e89d7149f 0x12de63984b693af 0x275c600882913ad))) (q (q (w 0x4443704a759992 0x279a54fc42100ba 0x2a8e45889e7817e 0xffc3704aad953e) (w 0x17406c8421155a 0x275e53a88b113ae 0x29d64eb884702b1 0xd24334c3850cd1)) (q (w 0x1d8421286fa955b 0x19341118c9c9677 0x120424584dd198e 0x2ff60e08a7502b2) (w 0xadc1f280b91349 0x2ff413a825d132a 0xd0c22b8bf51232 0x56407c8a310692)))) (q (q (q (w 0x131c4938cc113ae 0x28c215bca751346 0xadc22283b7155a 0x29d466089d702b2) (w 0x2e436e42b780ba 0xb0456883e5134b 0x70426e42b7856e 0x24642458941155b)) (q (w 0x29cc5fa84810cfa 0x5644d18457098e 0x29c233ec91b124e 0x14ec1d386d70dbe) (w 0x198c33a85250a46 0x100c22384e912a6 0x331c28382230cfa 0xe3448d833107b2))) (q (q (w 0x272c12e82750fb6 0xfac1fe83fb07fe 0x1746608927056e 0xade53a89d702b2) (w 0x10f415b894d13ad 0xadc04d80bf01e2 0x17429f89d700ba 0x1ccc20e8736856f)) (q (w 0x19f6668869e874f 0x1b824d7c9af0dc1 0xd3c52f81ab007e 0x115c5fa8483026a) (w 0x26c220838f0222 0x16b42c581c702b2 0x16c43ff85230916 0x3e4089867d1006))))) (q (q (q (q (w 0x261460589f30446 0xadc4eb853f13da 0x2cf21a7c05d14ea 0x28840ce4985831e) (w 0xe441a7898515c2 0x302c04d805d0882 0x322c4eb8a75056e 0x29d415b89d71816)) (q (w 0x78c05e88f2833b 0x4444d7434f96aa 0x1740ce834f1916 0x29d415b8c0b13ae) (w 0x1b8420e86e4833b 0x6ac467832c856f 0x193459d8595132a 0x2dc40e08a6d09be))) (q (q (w 0x131c5fa83431232 0x5644d184571462 0x67429f8cc10606 0xd3e60588bf00ba) (w 0xd3c467cad11675 0x302c45f8ab71816 0xd3e0ce805d0872 0x1382479c3431179)) (q (w 0x16544a081ab1452 0xc0c0ac86590caa 0xd0c2c04659833a 0x67418e88bd1396) (w 0x56423588ef00ba 0x1bdc3ef86589233 0x13a44d88b03006a 0x111c22b8507057e)))) (q (q (q (w 0xc9429f87f51246 0x1604198887504ee 0xc7423588ef1396 0x5641a7805d033a) (w 0x1bea32cc34f1232 0x115c30782f30b4a 0x245c44e832102b2 0x364211819d069e)) (q (w 0x195248cc05d0a7e 0x111c27485d910fa 0x20dc52283e50662 0x71c28389190c86) (w 0x24a421186930e1e 0xc94181853f01b2 0x1740ce834f063a 0x2d0a2ecc659113a))) (q (q (w 0x11ac47785811152 0x67402e843502b2 0x227448b88a88c87 0xd3c0ce805d0c86) (w 0xd142c045d98bb2 0x11ac47788bd1396 0xd3c18e81590c87 0x5662ec805d033a)) (q (w 0x245c45e88a91205 0xd3c2ec8159113a 0x32240acc19d00ba 0xd3c221819c869f) (w 0xd3e02e81590136 0x67402e84431545 0x17421c834f02b2 0x25fc5c945d9833a)))))) (q (q (q (q (q (w 0x176441481588cb3 0x332402e819d0872 0x10943a54159869e 0x12120cec1590df2) (w 0x242a1a7c48b026a 0x97413a80c31482 0x2cec5188343132a 0x109645f8cc102b2)) (q (w 0x254c58f83311461 0x330c24685230cc6 0x141c4d18457084a 0x14fc49382191236) (w 0x1096467819d00ba 0x1f122ecc2af1395 0x4fc461463f8c7e 0x1cbc212487d8432))) (q (q (w 0x1be4211874c919f 0x108c387474d82b2 0x24665f782349207 0x1f3452287f50c7d) (w 0xe541dc89cb08c6 0x12343f1497f80ba 0x1f345ea87c70f8a 0xcc41a188bd0f96)) (q (w 0xd0c23188bc8f8b 0x20de18e8837148a 0x14fc3fa87c50d2d 0xc0c4bf883708ae) (w 0x17421288cf063a 0x2f142838902884b 0x1f1615e85a48d2f 0xdc40ea891919a5)))) (q (q (q (w 0x36421182190e1e 0x10943a689290d2e 0x1d3a1b8c05d0a7e 0x10960ac86f9083e) (w 0x141c605805f0535 0x17e43a8ccb0892 0x2b1c14183c518a5 0x252c239813b146a)) (q (w 0x86429186630fde 0x112402f841106b2 0x22743fa8ccb091a 0x248c28384251816) (w 0x115c1b887e510ea 0x11d424a8a0880bf 0x19143f789530ffe 0x123422484db0c82))) (q (q (w 0xc0c3fa84c71996 0x22743f2845700be 0x248c28384251816 0x272a02fc37110ea) (w 0xafc455413b8562 0x904401869a8537 0x130c262818b0cce 0x4fc37b87f9097a)) (q (w 0x16dc3f789cb124a 0x19bc331821d04be 0x4ec4048b0505f2 0x333444e805d072a) (w 0x280224acc0b084a 0x216c0dc86f71796 0x148c33785b7048a 0x125422280f90432))))) (q (q (q (q (w 0xa6c6658455091a 0x1094605889d00ba 0x17c43a89230a0e 0x272c02e449586e2) (w 0x272333cccd113a 0x302c13b839102b2 0x1a5e1b88667113a 0x1bdc25f818b1401)) (q (w 0x136c27084c51002 0x20c4291866b1282 0x1a5c665848d08aa 0x17c1818325063a) (w 0x125449188750a0e 0x17e1b88c0b00ba 0xdc6351841f0d25 0x17e02e853f00bd))) (q (q (w 0x1cbc45f441f956e 0x334c5bf86d4892b 0x108c24a88bd068e 0x107c45f891701b2) (w 0x7ba20fc05f00ba 0xacc45541ef973e 0x2662211c05d1396 0x114c30a83851222)) (q (w 0x333460583b30846 0x227402e853f00be 0x2c5437b4423883e 0x211c66584cf092b) (w 0x108c22280f91062 0x56402e853f1246 0x107c3f2889d1816 0x148c0ea8bc88847)))) (q (q (q (w 0x2a543ff883103fa 0x123426d864d0c8a 0x114c29f84c71246 0xd1404185811996) (w 0xc7445e88611396 0x1743f284230606 0x22742128ccd1816 0x1852211c05f083e)) (q (w 0x198c3f78a49088e 0x332c12f838512f2 0x2c1445582f9043a 0x10941ca83b30276) (w 0x14fc211892300be 0x17444e8c0b199a 0x13144c0413b883e 0x2fe458a84c10dee))) (q (q (w 0x111441880f902b2 0x332c02e853f1246 0x302c211813b0536 0x108c15f841f113a) (w 0x248a09dc41f1816 0x107c02e853f1062 0x4ec19283708847 0xdc620f8c0b00ba)) (q (w 0x71c582810714a5 0x248c246842306e2 0xd142c08ccb0a7e 0xc0c18e88bd0cce) (w 0x22746058ccd0276 0x17e02e805f083e 0x17429f8219124d 0xd3c291413b833a)))))))) (q (q (q (q (q (q (w 0x19ec54a87ff03fe 0xe4453980830cfe 0x67402f83eb04ea 0x330a1a7c5071346) (w 0x14fc493834f0822 0xfac22b89a30276 0xff412e89cb1236 0x330402e805f07f6)) (q (w 0x75411a8b3a869f 0x20c201844712ae 0xe341c883d907b6 0xff466089cb033a) (w 0xdc602f805d0a0e 0x9d422a82c10805 0x4ec29f892706e2 0x330448d825d069e))) (q (q (w 0x17402f83fb07fa 0x1fd414d84568277 0xedc3e6825c869f 0x291447643718772) (w 0xd3c138845504ba 0xfac29f84370c16 0x4ec02e83fb07fa 0x2974291413b80be)) (q (w 0x1fbc54a866303fa 0x123422384730c56 0x14fc49386150432 0x1f6c12f82751986) (w 0xfec0ce89cb04ba 0x1741fe89bd0106 0x4ec1a4893700be 0x272c03f825c833b)))) (q (q (q (w 0x4ec0ce8349126e 0x17402f83fb07fa 0x17421c805e80ff 0x293c02e407f80fe) (w 0x332a03fc07f00be 0x1f9422b87f50822 0x302c43a892307d6 0x4ee03f805f113a)) (q (w 0x4ec14d84550b3d 0x67603f889d1816 0x28021a7c07f1061 0x1604179845515be) (w 0x10d445e835f071a 0x17409d819d063a 0x3334605889d00be 0x7543ce413b80fe))) (q (q (w 0x2c5428286f709f6 0x114c24682190cca 0x56426388471996 0x1094605805f07d6) (w 0x1f9444e813b1246 0xd3c41d419d80fe 0x13fc26d81d50c9a 0x131c6658453091a)) (q (w 0xd141b480830b02 0xc0c21a88bd10c2 0x17c02e87e5033a 0x248c2128ccd1816) (w 0x67603f889d0276 0x100a1a7c13f0ded 0x107e44486150ff6 0x4fc0e08c4b08e9))))) (q (q (q (q (w 0x1254211c219091a 0x107c22384511996 0x1094666805f02b2 0x67409d889d1246) (w 0x269a21cc07f1816 0x10e41db82710406 0x227409d8ccd00ba 0xd3a101c07f1816)) (q (w 0x2a542608201031a 0x2924440862b098a 0x97c17981d5091a 0x11441c684fd1996) (w 0xd141b48083088e 0xc8445e8861083e 0x6741018303086a 0x17c02e89230276))) (q (q (w 0x10946668c0b113a 0x17e02e853f00fe 0x12dc31f407f8c6e 0x1e4435483850622) (w 0x17403f89cb1462 0x17c3128457072a 0xecc31b83708277 0x4ea0cec05f00ba)) (q (w 0xada09dc19d156e 0x2c4018419d8baa 0x272c22082b700be 0x4ec02e803193d6) (w 0x272a09dc05d0882 0x4ec02e807f1756 0x1eca018c05d0062 0xc203fc795083a)))) (q (q (q (w 0x2a2a018c05d086e 0xc442ac413b82b2 0x1acc37781c71042 0xf8a101c6e10d22) (w 0x44c10142f381d2 0x17c02e84450222 0x3c21a7c0310276 0x1bac12e437187b6)) (q (w 0xf6e1fe83fb07fe 0xe3a1a7c05d069e 0x1b72179c05f05e6 0x1bac12e89b30182) (w 0xbcc1a1805f0222 0xc41a7805d088a 0xada1a7c05d07b6 0x107e222841d8222))) (q (q (w 0xd3c018805f00ba 0xc450182b68063 0xc602e834f13d6 0x111215bca9f00bd) (w 0x27e44e882b7077a 0xc406c805d1162 0xd3c2e98444869f 0x22c44e880d9056e)) (q (w 0xc6018805d13f2 0x1a4215bc3a30d81 0x220c506434f820e 0x17c02e88ab08a6) (w 0x21f4041855c877b 0x10d60ac8b14884b 0x56402e8b1504c5 0x704212885a84c7)))))) (q (q (q (q (q (w 0x56402f8629027e 0x44407c86ed084b 0x56402f86290abe 0x98c379805d108e) (w 0xc402e805f0222 0x16dc401869084c7 0x123455f85230cde 0x98c37984398dda)) (q (w 0x444089855f108e 0x17c314803101f2 0x1112131c05d02b2 0x125602e805f0d02) (w 0x12544e582b30779 0xef6131805d0062 0x18a410c834f0871 0x3ca21cc15900be))) (q (q (w 0x1bca267c05f13ba 0xf7426780510872 0x98c02f84451406 0x115c02e80310fea) (w 0x10e435944cf877a 0x149464985268873 0x1b3c44286cc89ff 0x1574410869a8abb)) (q (w 0x17c3ef84390bf6 0xe24420443980ba 0x1741d9805f01ea 0x19bc2db84388abb) (w 0x157c22b87f509fe 0x10e60ac805f0c52 0x1f4c3a28107116d 0x14421c86d30d62)))) (q (q (q (w 0x10d42af855d006a 0x115c3fa84cf072a 0x17c3148031077a 0x24da028c26302b2) (w 0xc7a1dec495070a 0x24541de88ed1882 0x1443e688ef108e 0x146018805d04c6)) (q (w 0xc40288c8500bd 0x98e4e8882880a3 0x17402883bd80be 0x112455744358062) (w 0x1f2c5ea866306b2 0x1f9c39f8651063e 0x291455e8be3180a 0x96423287cd11de))) (q (q (w 0x118c0958469025e 0x15ec2e881590262 0x17421482e30782 0x10d402f80d106de) (w 0x172028c03100a2 0x3644f28031077a 0xaf44e0431f80a2 0xc402f8159159e)) (q (w 0x118c02880d913ca 0xc7e18f84650256 0x279418f82bd1551 0xc6018805101b2) (w 0x41c1d382f7139d 0x2c433e803500aa 0x10f45b385d51506 0x20c4f9815913e2))))) (q (q (q (q (w 0xedc02f82750722 0x17c20f88b100ba 0x17401888b1076e 0x109408389f280a3) (w 0x2a0c33e8055074e 0x17c21e8b670baa 0x17217bc05d1162 0x111218fc05f083a)) (q (w 0x144667831f05ee 0x22c41db89ed0276 0x362028c05d0062 0x1444f280310fee) (w 0x1d1460c88c280a3 0x326209dc1590eba 0x21f43b642f7838e 0x4ec0ea873b0476))) (q (q (w 0x230456981b7140a 0x91446185ad026a 0x3b41f280291436 0x44c07c808301d2) (w 0x56402f86291516 0x24bc22b805d087a 0x10f4179834900be 0x10f4184805d076e)) (q (w 0x174018805100be 0x2a2c312820281d3 0x17c02e83ff02b2 0x17c1b8838e8277) (w 0x16cc4a084dc85e7 0x121c245834f048a 0x1314268812702a6 0x841c584550982)))) (q (q (q (w 0x26a41f484030fbe 0x189416088e713aa 0x4ec54583dd017e 0x3a422283ff05e6) (w 0x17c0ac805d076e 0x3a6028803104a2 0x289c4b5413b92aa 0x23408381c71186)) (q (w 0x27fa179c4210d82 0xa3c10c82f30c4a 0x1741ff886a85e7 0x18a218fc05101d2) (w 0x111450c80d905e6 0x17c0ac805d063e 0x3a448680510062 0x2d8c02f40318276))) (q (q (w 0x4ee4b587a281d3 0xbce0188c0100bd 0x144018882900bd 0x185c3ed403185e6) (w 0x1b0421086c280a3 0x1a6c325876085e7 0x17429f8030863f 0xc418182f68063)) (q (w 0xdc6601803085ef 0xc0c0e385591041 0x67402f43a78062 0x27c410e83a70cfa) (w 0x27cc03f89ed02b2 0x3fc05d0a7e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2435213440149367177222),(8,487301631484064890391735115939970007236679),(24,1704031),(28,11677712430),(35,193138595101796551330933891078),(40,601708682971479263127449272524),(46,1835103),(47,1294431),(56,73450914479689449346547758),(63,128657491869791),(67,123615100178952994213257234),(73,436899197002973215),(87,3320711189536635502598),(98,810735904394264716),(100,554663031879159509960057061521),(103,12765845008632473411666),(108,1753174),(109,1914089222441812010),(111,8966144560948835467414),(116,12550668383),(117,202324166148144),(125,86871888756769),(129,1058459725644046478),(132,1058470171944501402),(146,222108060024866),(157,614087780616310718679906385952),(161,8412701696994047139994),(162,423388948615282714),(163,10847144907794660253702),(164,6125540270295956640532462764884002),(171,1035927981598785678),(172,1499231),(174,20106926480519427773231094058375725081),(175,10847144907794660253719),(188,19998818347),(189,19999309867),(190,842269899086995622),(202,1067478468093370536),(203,34760011924705551143452694),(204,15772278959),(205,1058472916629209118),(222,1657391190573965353),(231,11879694480),(232,102815746965555),(236,1035945570160394329),(237,168232929878034),(240,1121529913046163637),(245,8117382642381584810124),(247,963870386419064855),(257,1053955572972519480),(269,15089981642828732096546),(274,120410617757883),(295,8929206035155875651785),(304,1914087023150121030),(305,8412728727938130313375),(307,2028456387322359838346025126608914),(308,3514715),(309,12027664488512367419398),(310,12027736546106405347334),(311,6775131975356348764950071230414920),(318,126458401571015),(332,6494010606653822582924),(333,1058472920455184591),(337,54978668748840),(338,57491443542417847953778846112267059206),(340,1486237360290627659),(341,32040223946947669793529928),(342,6775141880085588885621298107613254),(347,927808049665204302),(368,11437373169657520209951),(377,117661569376280),(379,4464575988828280659985),(388,129207382007967),(399,1657437925053431912),(412,14942313105852063088706),(414,1089990971021205705),(415,916177787583101432530488442964),(416,12470512453668838203410),(423,85771570913305),(437,111225639894958075378270242),(440,1810527),(441,1585320400987529296),(443,123153423269945),(445,8929237561452778873033),(467,481937390689263633),(472,2434136767347830231678982132613144),(479,8670983144970466771151),(483,8929264583050610270409),(484,29319919523416011876589593),(486,788217906391629969),(489,13208332681419566997542),(490,128656685768782),(493,123709890977992),(496,990912328639266973),(499,986403780672307293),(512,1026942225773822109),(513,129207784677578),(517,123160135155868),(518,133055538471123),(520,7932644950479119114332),(521,1585320401255530513),(522,12618090908207934595091),(523,53332488683599),(524,29319845686869884500394006),(525,1117026313418735794),(529,544992186337779759),(531,7708187195749282681807231766986832),(549,194620672491619),(550,194621209362531),(551,194621209395299),(553,15705358563),(554,16242229475),(555,16242262243),(567,129207784276011),(585,932332544577454225),(589,13282196222757367775272),(593,128108541313192),(594,136355079848104),(596,129207784661167),(603,1117019716349272262),(612,269903271019614747955890028578),(614,14647165200672710262850),(616,15906472108),(617,4427691511731091472418),(647,1675405039932162132),(650,1013423729169260689),(651,1103498469489172659),(652,136355885252788),(655,13577348622738778431536),(662,15052993577442286829634),(665,125359158403281),(670,3539038),(673,1751936541212688390),(674,1666398390298755122),(675,1769950939722170374),(676,51680335159311),(677,213311967002658),(678,4206308036808745959442),(679,1823994135250616326),(680,1842008533760098310),(681,224856839094306),(682,129204428857489),(683,1896072624640409638),(685,3514655),(687,16643465271),(688,102266795450391),(689,3514641),(690,3449113),(691,513446644826726406),(692,3383583),(693,2810143),(695,111838699131638170830815314),(696,3547423),(697,129207784308911),(698,113811266068650),(699,1058460275534569670),(700,14499591248083033849922),(702,129206509232294),(703,3186983),(704,1040450275608510671),(705,133606502392039),(706,3186987),(708,3350827),(709,3383599),(712,2482270),(714,3547439),(715,3186995),(716,1666430276136091730),(717,990885936803037332),(718,2892087),(719,129207784571087),(720,16624574905800796888285198),(722,1089991520709853371),(723,62871485216827956612153484),(724,3350841),(725,10551929453568162258970),(731,3547457),(732,102266997989527),(733,4021768550024229486626),(734,3187043),(735,481935743771099215),(736,3187015),(737,12987232960764153921616),(738,15052993570294320398402),(739,3219787),(741,3318087),(743,3187019),(746,10671595665),(747,128108541313191),(748,68917073739274662092333259),(749,114363102445713),(750,3514703),(753,10551893412126692425745),(754,396364600662482975),(755,3948071659467579261007),(757,6774859662702258768415708425093199),(758,13356541721272637874250),(759,1441182120482701337),(760,544999333834850398),(761,522480785271013458),(764,129206173704365),(765,123707608785053),(766,96218677297311),(767,136355079987377),(769,69521536631065378811396296),(771,122408203798455938494070850),(772,436900847076114464),(775,9150625517433353994438),(778,1117026313418997970),(781,436900847076106272),(784,1058466323519676623),(785,1040450275608436886),(786,120407261962385),(787,10551974489564368805902),(788,12215115830),(792,544999883187970088),(793,2974017),(794,3416427),(796,3481963),(801,73450766950778903862042828),(803,10551929453568162258958),(804,129204361674911),(805,202317119479825),(807,1026941125456511118),(809,3449203),(812,8929264587446643253417),(813,194067560792096),(814,8670960626971927077021),(816,120406858768467),(820,5030636815415312259349856510435528),(822,15839617250),(824,1094498968896454834),(825,1657391190574424112),(827,113812742340767),(828,232756605736840407239085965329),(830,981897978128883728),(833,32039412254177977467813894),(834,123157516910649),(835,3689646075959501275142),(836,2028466290842674116885172300431366),(837,581901340111485295569820836040),(838,423369154452783121),(905,74962366992199753001402566),(910,14351864157160289329175),(919,120960977600719),(922,247617327407619545277181337634),(924,1657383493254381585),(926,1117027413668823244),(928,981863890114289745),(945,1117015867253014617),(973,8265136754352538648718),(976,1531955),(994,1089991520709894331),(1005,1094495120471548102),(1006,8412701700842472407194),(1007,11678122033),(1008,1504255607157899334),(1009,35063092001903540909523024),(1011,1044962122311327951),(1012,113813011112078),(1013,1950085030084952078),(1014,11142049619144025038865),(1016,202317321011280),(1017,29319698112943136233275424),(1018,9150675058678522634447),(1019,118211460325577),(1020,1058459725644292241),(1022,28411823012470417455759374),(1023,3449209),(1025,175925618802705),(1026,1094503917638443206),(1027,1121523315976560841),(1028,1693419988130259032),(1029,355810211233259542),(1030,3506270),(1031,2842718),(1032,423355959239458838),(1033,423355959239426062),(1034,3383390),(1035,544992735825428536),(1036,711635265403674654),(1037,1058469622188753101),(1038,29319698112917294823981078),(1039,53332421574688),(1041,31435650401717407048925216),(1042,436900846807679008),(1043,58830180974640),(1044,120960977592479),(1045,711647912471961630),(1046,3481959),(1047,4243233078744483151910),(1049,544999333499224152),(1050,136354475982937),(1052,6863017558368784269427),(1054,1094495670428688586),(1055,8523422700980246069390),(1056,8412692695292820635790),(1057,3023183),(1058,544992186069549104),(1059,127008023118031),(1060,1026937277300465809),(1061,111611168940177),(1062,1035945575932575886),(1063,11142297321521979711530),(1064,12550619179),(1065,1094477526137757846),(1066,8744526850458294542350),(1067,963883576465236046),(1068,122406174417886809864421391),(1069,175925618925600),(1070,544999332895195192),(1071,1292559484488859662),(1073,108205613165563492789141574),(1074,932341891634348191),(1075,113808983597131),(1076,120960977592518),(1078,1360181105307025455),(1079,123155906691105),(1080,8043712770668483002454),(1081,477436538968670242),(1083,968374535870169230),(1084,1396182408629731366),(1085,15772434541),(1087,3023207),(1091,896331460222980056011221336171),(1092,133605831188693),(1093,1044962122311065775),(1094,932341340871843994),(1095,1094503917571096746),(1096,3514721),(1097,2892097),(1098,11843246596168608251936),(1099,3481935),(1100,232756908816962640674497576974),(1101,3449143),(1103,3383643),(1104,2892123),(1105,10537361498),(1106,133605831123122),(1107,8929061902373466005673),(1108,8412728729038447321295),(1109,1040449725382910154),(1110,3440734),(1111,8486484158686758821927),(1112,119861130412127),(1113,4464548966684518973472),(1114,3481903),(1116,1040455773166624934),(1117,133055739773139),(1118,1026944424327389391),(1120,3383607),(1122,8412701699742960402574),(1123,3449175),(1124,932333094467485841),(1125,11437526291494759424041),(1126,3800452647788931833870),(1128,30225580708303431048355863),(1129,1040432131183337622),(1130,3416445),(1131,113810192195741),(1132,113812004143263),(1133,932341891634380959),(1134,963869287847886934),(1135,14315123807345938333762),(1136,1067482319471370445),(1137,96218677297307),(1138,120960977592474),(1139,96218006151322),(1140,1094498968359354550),(1141,16309330098),(1143,125908511481958),(1144,1532082),(1145,68917073739273562312286415),(1146,8486511180284925698087),(1147,120407194779790),(1148,96217939001494),(1149,1062978718233223343),(1150,12550619187),(1151,15100477464),(1152,1094504467595583658),(1154,3383631),(1155,2892111),(1156,3416411),(1157,1040455772025569454),(1158,1117010369157464159),(1159,968388282987126926),(1161,2744607),(1162,13960339654),(1166,1040432130981970062),(1167,1040443126635159694),(1168,8929260079443331440723),(1173,1035927981598662798),(1174,8633787858466026315806),(1176,8634085096041432768608),(1177,96218408771726),(1178,119852807692343),(1179,16309330130),(1180,8670996659618042208458),(1181,113812004274351),(1182,232747236229651964539936358414),(1183,990879889623326868),(1184,3481969),(1185,1094503917571113162),(1186,3837359667078278545440),(1187,1026941125121343645),(1188,123159598211216),(1189,3383659),(1190,990912328974655647),(1191,8929260079450915717270),(1192,436900844592824345),(1196,12550750259),(1197,102816753819802),(1198,111829881547431942942285874),(1199,13208332681418425950255),(1200,247613398103517356855681761286),(1201,3689646074309831180294),(1202,837748151007035408),(1203,1116979576859156510),(1204,3416435),(1206,31435871654542306642878486),(1207,1040450824827379878),(1208,15772434587),(1209,1058466322848465038),(1210,15772434575),(1211,2029367053930090143766),(1213,8523413693780991590574),(1214,1666447868322136114),(1217,114363102355626),(1218,15772115103),(1219,96218677100583),(1220,8929260061856581927062),(1221,129207784538314),(1222,8966135553749580988598),(1223,119853277724705),(1224,96218677321870),(1225,544987235649716256),(1227,93698170950993854387904562),(1229,128107534688406),(1230,128108541427911),(1231,12618090910408166268950),(1232,1008859098928046103),(1234,14698365083),(1235,1013428127551529110),(1236,1094495120404332698),(1237,202317320814640),(1238,3449191),(1240,1040449725315760270),(1241,1058469622188712090),(1242,13960339611),(1243,8412728729038447386839),(1244,1008908579233300512),(1245,96768768606367),(1246,8412710711340798935190),(1247,968374536943952026),(1249,968388282987135177),(1250,118211594494102),(1251,120410617782426),(1252,99517681959056),(1253,1026944424662982860),(1254,12618090910408166268998),(1255,119860593377375),(1256,1026944424931451080),(1257,13872496542212252172313),(1260,990912325283471517),(1261,3023159),(1263,122407096840658888262115334),(1264,1526756559844163590),(1265,1914089222441615402),(1266,14630510679),(1267,120960977207455),(1268,1035928531555958934),(1269,125908712800351),(1270,1117012568180719711),(1271,936862535235256395),(1272,981897980679020598),(1273,119860592631832),(1274,1042418959786412277014991396902),(1275,166029410222094),(1276,125908444364895),(1277,1094503914618151066),(1278,30226244885683271100596258),(1279,963883579619401744),(1281,1026944424931295389),(1283,123705729695889),(1285,129207784546474),(1287,3023201),(1288,1094495120471548054),(1289,87971601817750),(1290,1094498968963555482),(1291,1058466322915647686),(1294,10551929440923711389721),(1295,14027071583),(1296,133056142303399),(1297,544998783139381304),(1298,436900847076180000),(1301,53332421525578),(1302,127000640020519),(1303,127007620407462),(1304,14765744338),(1305,120409074057375),(1306,199018786078794),(1307,109415461452963107158966287),(1308,129758144315567),(1309,252563344724350999822212415494),(1310,1040432681274695830),(1311,1040449725517127830),(1312,12550791322),(1313,120960976511003),(1314,1058470171944542412),(1315,936862535235395729),(1316,1612355193965133894),(1317,927841585306673206),(1318,202318260568105),(1320,1099011914909311159),(1321,468418345470132256),(1322,8486475169637500305608),(1323,1058448728716075162),(1324,1657384043413250121),(1325,12549775387),(1328,127558852821031),(1329,3984965147614998290464),(1330,436900846807670816),(1331,12766097270135124099163),(1332,3407966),(1333,13873608934620693921833),(1334,927828394320977935),(1335,63778922938460),(1336,4464603015927093018658),(1337,1711434386572664924),(1339,129758144053347),(1340,1819509228327788578),(1341,8929206035155875692742),(1342,1666456668710273139),(1343,58830852178000),(1344,113810125045910),(1345,87971601817742),(1346,113813011087519),(1347,3473502),(1348,1117010367546597430),(1349,16644489273),(1350,74962366992199753001500882),(1351,3514711),(1352,1094504467595583690),(1353,12322848430735546228806),(1354,3547447),(1355,423369154989801494),(1356,67963555842068352477073370509482319890),(1357,4464535452035131523097),(1358,53332488683545),(1360,101167350997015),(1362,63140763971218915807341201539184787522),(1363,224856839168034),(1365,129207382007965),(1366,202317388120111),(1368,1657384043010449455),(1369,120960977551517),(1370,1585320401323024416),(1371,133605428519127),(1372,203417369329699),(1373,69521204589668203077492895),(1374,9150404814659709632569),(1375,133051376935029),(1376,1121523315976364201),(1377,1121529913046130869),(1378,8265123242996249772064),(1379,1630361895557636173),(1380,1013431425952038966),(1381,69823878770938177635631308),(1382,11843246596168608317472),(1383,8560329705972183711912),(1385,127008761258150),(1386,74962440756647601322213550),(1387,136351656935481),(1388,12550750365),(1389,15772115101),(1390,226503153811488),(1392,1089973376687325334),(1393,28723388447),(1394,1121521666105204940),(1395,202317119479885),(1396,8117522254519789109388),(1397,2089320948200596116642836349575182),(1398,1657383493724545103),(1399,1121529911972421813),(1400,75264635327071961598066839),(1401,13873608934619888418864),(1402,247615513354622668202083311622),(1403,1094503917571219669),(1404,117659958239255),(1405,129205167055002),(1406,127006881923177),(1407,129206576603278),(1408,129206576603281),(1409,113813011087535),(1411,1058472368484507790),(1412,1013397337870123150),(1413,12550791325),(1414,7674741838959682371724),(1415,4464575984980996653081),(1416,16308986039),(1417,1896072624640639014),(1419,8523413693780588937390),(1420,108202661326189092844003375),(1421,2029358041783033077782),(1422,166029410254886),(1424,102264245461039),(1425,129206173646957),(1426,164383699566626),(1427,113259362132049),(1428,1657381842778980369),(1429,1878064824006098994),(1430,423364756406353958),(1431,409871001766641678),(1432,12617969311018801094687),(1433,232749654376484134973912326158),(1434,1504255607157899278),(1435,1121530461661241528),(1436,986391134678106271),(1438,12550750367),(1439,102816149790890),(1440,136351924822103),(1442,810742502202261534),(1443,1040455773099507878),(1444,1094503917571063974),(1445,1094503917638443174),(1446,121510666354899),(1447,1117012560865607769),(1448,128657893728352),(1449,12322906976431257542726),(1450,968376736504078478),(1451,120409073991839),(1452,8929210522810436542618),(1453,119857237205085),(1454,1089984367642452046),(1455,1089950282781990928),(1456,12550619279),(1457,12550668447),(1458,8486321992267675230262),(1459,121510666248348),(1460,123159933321309),(1461,128653464543262),(1462,972895731106365598),(1463,102816149790865),(1464,1026944424327389329),(1465,1657391190574424111),(1466,179776862355490),(1467,86865244250142),(1468,100066161795102),(1469,10603995169),(1470,222853085791429195569276534799),(1471,990912328639144093),(1472,981871586695684126),(1473,1094503917571219657),(1474,8523233530552564129959),(1475,9150625516333104226454),(1476,1396207701826396210),(1477,1950150455992967218),(1478,74961924229792541808378024),(1479,6863017556719449718934),(1480,117112015798416),(1482,1053965472469172313),(1483,9150679559526484951190),(1484,1089994262777110615),(1485,11812593830),(1486,792372905794208177751364730894),(1488,7600878300365559554063),(1489,9187568539678377894089),(1490,73450914556265487358607560),(1491,13208386729564038815782),(1492,8670996655768945770638),(1494,1117019716348870822),(1495,96218006151325),(1496,936862535235526801),(1497,127558851551271),(1498,1008919575893114961),(1499,1013406134097330321),(1500,1121523314097201318),(1501,1117025763930816617),(1502,74961665921321318558793817),(1503,1058472370632253582),(1504,8634098664021563957402),(1505,846824135148410040490903928854),(1507,13355924648408021327914),(1509,129205167063215),(1510,1908873),(1511,13651113095330339184727),(1512,711635267551420446),(1513,8412728729038313152669),(1514,136355684065397),(1515,9150675030637351862389),(1516,8412557571359201657000),(1517,134706416476340),(1518,1089984369185931345),(1519,1116992770998689846),(1520,1693419988130259000),(1521,1099011914909573335),(1522,990912328102273181),(1523,129207314825403),(1524,842273747780321437),(1525,1103503417291497651),(1526,136899801645086),(1528,15772434607),(1529,711647909250457630),(1530,1117019716348993711),(1531,1040432681274720431),(1532,13960339627),(1533,8486430102296889712670),(1535,133605361377451),(1539,8486430115490425069607),(1540,117651435413527),(1542,117660227715095),(1543,1035883993079472151),(1544,1878060425422651434),(1545,108206535633400155970789474),(1546,1035926881885814886),(1547,788225053955334286),(1548,9150620988537844391975),(1549,11437373169657520111647),(1550,123151745032223),(1551,8265069139324829949967),(1552,23878056036510077672480790),(1553,1062225701984066208323351543830),(1554,126454441230369),(1555,1099011913835569335),(1556,481936842477142033),(1557,720662262377971805),(1558,86441664446142054620454934),(1559,129758144454826),(1560,3984933619667954950176),(1561,129207784399023),(1562,981863890114289680),(1563,3579082724899838877728),(1564,12027736552154121953286),(1565,127005875372207),(1566,11143175551486863466534),(1567,3579091738697572548634),(1569,30226724577590381214236706),(1571,1630397080600928330),(1572,544987235649708064),(1575,1044962122311082153),(1576,1117005969499996217),(1578,1053962166686457949),(1579,936862535504150543),(1580,1026919682966642856),(1581,108203104088588605979025455),(1582,13873068562593491091512),(1583,9150625516330889363624),(1584,927843788423290895),(1585,8560118009301033877543),(1586,86871888371745),(1587,1117005963795832910),(1588,136351924887641),(1589,810742502202146832),(1590,1035883995898519639),(1591,927827291655602264),(1592,1058459723429658766),(1594,1040450275608486038),(1595,129207784521915),(1596,544992186069614648),(1597,69823878775441777262977166),(1598,1657391190507315248),(1599,63778855829596),(1600,1040455771018895529),(1601,117660227215449),(1603,968374535937319057),(1606,2031713),(1607,136353804664921),(1608,6937153602757642903437406078885910),(1610,9150625516330956480680),(1611,1117026313419071698),(1613,111612242813070),(1615,12483043361),(1616,12550627358),(1617,133049028067385),(1618,927828391167115297),(1620,11745411121),(1621,8671005662968670707854),(1622,9039895505144227512460),(1623,6937183316948720518830955654995990),(1624,1089991520709730458),(1625,8929210537654111953050),(1626,126458200187035),(1627,9664471073),(1628,8966135556498762973388),(1634,113254932422687),(1639,1035947774887903327),(1642,120410416078998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a0cec2f70f9d 0xef602e8031063a 0x2a2c1d3819d0fad 0x287c018419d82b2) (w 0x3cc05e88e887bb 0xf7420ec05f02b2 0x272c1a2838d05ea 0x174018831d117a)) (q (w 0x107e03f83bd08a6 0x1f1c354821d074d 0x56420f87cd0eaa 0xc402e807f064a) (w 0x107407c8a52874f 0x2a2c02b848d038e 0xd1436986cd0d1e 0xc0c02f8159117a))) (q (q (w 0xef4018805d064a 0xef422983a70d96 0x41c0ce43a780fe 0x10441e2815c833b) (w 0x1a9c3578b5f0d56 0x1a5434e86ad0d46 0x1fd4192819d0d62 0x17403f83a708ae)) (q (w 0xf0c3f1415d8062 0x1b4424685070822 0x1b4c36686c50d9e 0xc422b87f50606) (w 0x36403f83a702ba 0x6240ab407f93ca 0x17429f807e82bb 0x6764f3805e80ff)))) (q (q (q (w 0x564101ca8b0405 0x17402f81130222 0xf940148b56874f 0x2dc410143c38182) (w 0x56402e83fb07fe 0x1fa101c07f0062 0x80e1d38203033a 0x17402f81130c49)) (q (w 0x80c12a8259065a 0x3ca101c07f0062 0x80a12ac05b1256 0xdc403f805f1052) (w 0x137a03fc05d0a7e 0x333c4a0845110f6 0x200c17b81c70b66 0x8740188303020e))) (q (q (w 0x27b403f815913e2 0xcb6160883c8407 0x110c0ce43a780fe 0x273c0cec03100ba) (w 0x2f450343c586e2 0x27cc101867d0823 0x80e1e2805f00ba 0x71c40282f70275)) (q (w 0x27fc14b828d020e 0x24341a38b7104ba 0xe9c1f189f905e6 0x80c06089b306e2) (w 0xf14018805f00ba 0x63c260413b80fe 0x97416982db0407 0x22c419e89eb00fe))))) (q (q (q (q (w 0x10445c8428d8062 0x17c018805d051a 0x3a209dc13b078a 0x674018805d0876) (w 0x17429f83c50276 0x2c6c09f876c81d3 0x108c366413b869e 0x20c223813b0da6)) (q (w 0x2a0c03887df12e2 0x15c0cc80f301ea 0x17c0ac86290886 0x1741908325063a) (w 0x3a41de807f0062 0xefa038c05d0a7e 0x250c231868b068e 0x3644f282bb148a))) (q (q (w 0xc8418e807f00e2 0x1c6018805d01d2 0x3cc4d8845512e1 0x1fc02f8057057e) (w 0x364018805d0886 0x1c603880e913ca 0x1c4522846304c5 0xc8418e807f00be)) (q (w 0xc6018805d01d2 0x3a401888d900bd 0xd3c359403187ba 0x17e018881480bb) (w 0x1b2a038c2d50585 0x1c3203fc7550112 0x3a638186ff0b7e 0x71c04482170cf1)))) (q (q (q (w 0x3e408a86bd0d36 0xc42e140f58062 0x1f3c02288cc8277 0x566018870d0eb2) (w 0x1efa0cecca50f19 0xc44074263820a 0xb0e07e86b2851b 0x2892179c10b0d9d)) (q (w 0xfc44c42f78062 0xb74444840e867b 0x1b021b8c58308a2 0x10221d3c7990446) (w 0x1a921dec25104a6 0xefe65b86c7020e 0xc409f85910359 0x114416e8cb8878b))) (q (q (w 0x111c64b43dd8b06 0x107649b8aca8823 0x2aea20fc0fd0d1d 0x444509442196ce) (w 0x108604d84210847 0x105c63f851d14fd 0x250a212c031061a 0x10d60188a8d14ce)) (q (w 0xe4409682090835 0x114413a84d115a6 0xc430444398b06 0x12562ea83be8877) (w 0x192a267c2a71469 0x40434f44ff891a 0x1194567451d8dfe 0x1efa2acc4630256)))))) (q (q (q (q (q (w 0x88c36542f385e6 0x15ee63286e68abb 0x160e5bd8c1d0e09 0x1b022c8c451162d) (w 0x2a2c12245c3953a 0x29440f18ad48ba3 0x2b244c986f28ba7 0x111c26746098062)) (q (w 0x2b2462486f28c17 0x281c1a746178062 0xd3e06886b31942 0x29a2161c2c30da9) (w 0x1bbc15384c71822 0xe459f81770dc2 0xc430486170372 0x102c36e840f1622))) (q (q (w 0x18241a782c28c13 0x17b21a7c6dd0816 0x31fc2df86350a0a 0x102a2f6c2a714d2) (w 0x2d8c5b6443d887a 0xecc36e8c27087a 0x102c1a7835f06d2 0xda61af8602869f)) (q (w 0xb7416a82030db9 0x102c1b88369081e 0xd3e372834f16ce 0x1a621b4c0310bd9) (w 0xd3a1b8c6ab027e 0xaa1a7c40b0a7e 0x327c3b3440b80aa 0x10f62df87be881f)))) (q (q (q (w 0x226c34281d5132d 0x10f419888ad0a06 0xc422987bd0ea2 0x14ec52686308bdb) (w 0x250431c8675099e 0xa9c1e88601113e 0x1072300c031098e 0x1076202840717a6)) (q (w 0x190433a842715d9 0x131c31d894b1122 0x133a213c031061a 0x10743b384270822) (w 0x1dbc3b986010662 0x11ac1f5876b0ec2 0x8d448480ce8823 0x13dc067c03114d2))) (q (q (w 0x2e22213c33107d6 0x22b40ea8ad31136 0x1e643a580cf1406 0x33e01883eb0f22) (w 0x18063e386010f99 0x107623184270839 0x10745858b171405 0x11ac1f580cf0c02)) (q (w 0x101420e86150662 0xd3c20885411622 0x2ad412089aa819f 0x18ec4a588910c82) (w 0x16240bc4411861a 0x28d4259844d0c3e 0x1d9c15384c70822 0x67c23587610ede))))) (q (q (q (q (w 0xfac271853f1616 0x10760e282a282f3 0x12c2205c0b30815 0x2ee2213c79507aa) (w 0x5e4067414d829a 0x10442674179869e 0x10463b0876f0ece 0x1b042db810b0bdd)) (q (w 0x8dc0bb84270c7a 0x1e343a58447016e 0x109e0188b110072 0x6a401f8c370d49) (w 0x70412285ad0b16 0x2db406285d501f2 0x6c27985310426 0xe457780b711e2))) (q (q (w 0x2c4456c803102ee 0x10441c6847b084e 0xd3c29f8179088e 0x17ba213c0cf07d6) (w 0x1d2c360810b159a 0x216a258c0310f1a 0x1efc34284cf0c66 0x1d642f786ce89e7)) (q (w 0x18342db894b178e 0x3e4279842f0c32 0x2dc11b80c502ee 0x13ce0188395088e) (w 0x12c2300cb6b1861 0xfac588803909e6 0xb7c1ca8aef0a7e 0x109c018846315ca)))) (q (q (q (w 0x14fc0bc84470822 0x109e1f5834f019e 0x2a92279c0b70469 0x17bc1d585af11aa) (w 0x1d2c36084b1033a 0x1e343c7877507aa 0x109c27b84f28b5f 0x33c29f84470822)) (q (w 0x30c2208c3eb069e 0x1d9c01c84c7193e 0x109e01887610ede 0x3e459388950bdd) (w 0xc45b1810f0d82 0x146c271874b0b5e 0xfac58887330f1a 0x2ed419e44f38a7e))) (q (q (w 0xc43df86a5054e 0x69c1098c62867b 0x18642db8595048a 0x127c19e8b270276) (w 0x4c0bb81830266 0x8dc07c81cf0382 0xe40598b63021e 0x313c298413b8062)) (q (w 0x4cc24f8b6d09ea 0x2dc11a82370306 0x251219ec1e104b2 0x4ec19e44f58382) (w 0x14fc21384f303c2 0x2c4412c82c507d6 0xcf61f5853f084e 0x1b1c0e080451665))))))) (q (q (q (q (q (q (w 0xc43a886850e0a 0x2dc06280f9082e 0xe5401c84b103c2 0x12c409d80311622) (w 0xe540f08b110072 0x96429f83eb0062 0x1024213833d05be 0xef40bc84111112)) (q (w 0xd3c1f580cf0a7e 0x8643d08a96819f 0xc43db8b110e9e 0x280c13a83910106) (w 0x1eda09dc7af17a6 0xfac09d87ab084a 0x2ad209dc7b30eca 0x263c61841799122))) (q (q (w 0x14fc3d58b0b0e6e 0x1d943d984c70276 0xd3c1f580cf0f16 0x1d842df876e819f) (w 0xcc4585813b87d6 0x33c22988890c2a 0x2dcc3c94259869e 0x56219ec79907aa)) (q (w 0x190419e85bf0382 0x9642e98039102a 0xcc409d85fb07d6 0x33c22988890c2a) (w 0x4ee2a08031069e 0x1140e088cd0e9d 0x2c2c38187370ba6 0x1ec422988890bf6)))) (q (q (q (w 0x2d3c2f341598062 0x1ec424681590f56 0x1e2c3b287b30f6e 0x33c1a783eb0276) (w 0x1dbc1f583688277 0x14fc09d41598ec2 0x296455285c284b3 0x29a440a88d50c82)) (q (w 0x1e3c3ba83d50f26 0x102a19ec0310f1a 0x105c3df440b8312 0x24a1b4c39506d2) (w 0x3a42df8263061a 0xda452a8331087a 0xb7c1de80710816 0x222420482c5067a))) (q (q (w 0x146c0ac825908a6 0x138c1a780cf0276 0xbcc0bc407187d6 0xcc401885bf101a) (w 0x13e2074ca550127 0x114c074852b0126 0xfac19e80710bda 0xef409d851b09c6)) (q (w 0x222412c8409058a 0x56458880cf08a6 0x23542478aa480e3 0x1de4534841714fe) (w 0xc418684c70f5a 0x96420487ab058a 0x146c44484e307d6 0x1c43d887b30f16))))) (q (q (q (q (w 0x1c606784530276 0x1dcc1f58c9f1371 0x2b9c2e240938ece 0x14d42468673154e) (w 0x10d462e876d0a1a 0x205448486410cc6 0x1dac3a3821914d2 0x1dcc3af87690e2e)) (q (w 0x12c4c340cf8062 0x19044d6831f08ea 0x1db42468815115a 0x6345f8844708a2) (w 0x3a601880710ee6 0x101c20283eb019d 0x33e3b58a0304fe 0x2c9209dc43900e1))) (q (q (w 0x6a40d5817b0272 0x10845438c61116a 0x33c0e0813b0eda 0xd3c2038bd31406) (w 0x1c5c3b58071094e 0x3a43b080390ed2 0xd3a049c0930062 0xb5447d40cf9616)) (q (w 0xd9452a40e985ba 0x566204813b86be 0x24c0388adb069d 0x5e610c89f48127) (w 0x2ad2049c53f0125 0x1d9c40a860d081e 0xc404983eb0ec2 0x42c10b8c3684b3)))) (q (q (q (w 0xb74101825884c7 0xf7409d840905aa 0x24e04983bd00e2 0x4fc24681791159) (w 0x33c2c887370f62 0x1ebc038834f1406 0x24c3db874f0eca 0xb5410140cf8062)) (q (w 0xf7409d840905ba 0x1d9403880cf077a 0x1b12067c53f0126 0xfac074873704c6) (w 0xf743d581590eca 0x1e2c03880cf077a 0x27ea067c0930e9e 0x33c1a787651146))) (q (q (w 0x1ff2038c09300e2 0x24e018803d038e 0x186a067c0311891 0xc40a240e98062) (w 0x5165ae87988277 0x5665018bd3078d 0x392070c03101c1 0xc41be40e58062)) (q (w 0x80e018843282f3 0x38a12cc031085d 0xc407340e38062 0x98e01883d081cf) (w 0x10b216ac0310861 0xc41c042dd8062 0xbce018838285bf 0xf5a18fc03106fd)))))) (q (q (q (q (q (w 0xc4176433d8062 0xbbe01882ee85db 0xbc2175c03105d5 0xc440942f18062) (w 0xd96018893c869f 0x288a1b4c0310ff9 0xc454b437d8062 0xe060188a9a86ff)) (q (w 0x17c21c1c03110b9 0xc429e43bd8062 0xf4601888ac878f 0x20321ebc03114d1) (w 0xc454343dd8062 0xab601882ac880b 0x2a62137c03104dd 0xc440844078062))) (q (q (w 0x102e0188a928813 0xe2208c0310bd5 0xc441240398062 0x10860188a7e882f) (w 0x17ca212c031105d 0xc44a844278062 0x10be0188832885b 0x264a218c03114dd)) (q (w 0xc461444338062 0x10e60188826886b 0x233221ec0311659 0xc457544b18062) (w 0x13e6018854889e7 0xf22295c031187d 0xc463c43c98062 0x15260188c7e8a7b)))) (q (q (q (w 0x205a2c8c0311921 0xc441145af8062 0x174e018868c8b87 0x29922f3c031195d) (w 0xc445945eb8062 0x17c601888448bdb 0xe2018c0311859 0x2a3c16f45f38366)) (q (w 0x2be40f786f88c07 0x18260da803883df 0x3922b5c56b05e5 0xabc4554617807a) (w 0x189601680c68c37 0x17120acc3ff02b1 0x80a318c3a50756 0xb3c26f46339126))) (q (q (w 0xc4c306864105aa 0x18de02282ee859f 0x8341c781ed17b5 0x128e4cd84a283db) (w 0x18ee2da889104b1 0x258231ec85f01c9 0x69a1abc35700fa 0x56c4b1463f82b6)) (q (w 0x38c0d58075001a 0x362b8859501ca 0x134a321c90705a9 0x192e26e84d382c2) (w 0x9120a4c63f0291 0x382006c5b7001a 0x1ce04280a900e6 0x2a62db85951739))))) (q (q (q (q (w 0xb720f6c1ed0a61 0x18fe1ce83dd1122 0x39c328c571078d 0x199e16d84c08ccb) (w 0x1bc2335c5b7078d 0x41c357866f8baa 0x19e636880fd0e1e 0x1292319c30d0c65)) (q (w 0xa3c50b467b8252 0x70c3f6428f852a 0x19f61f882628387 0x122233fc84305dd) (w 0x194197448982a2 0x4ee19b813a8d03 0xe2345c3370679 0x15c4071468d8356))) (q (q (w 0xd44f746978bbe 0x2fe402c802a8d3f 0xbb237bc2bd136a 0x17c56e46978d2e) (w 0x1db425887468e67 0x1cee19b82f28e6f 0x174a39fc43b0dcd 0x194c1e84745820e)) (q (w 0x1e761f582d48e9b 0x1e86270805f0c81 0x1f8e1d1808b063d 0x147a3f2c1c709bd) (w 0x147e20287331282 0x28723f6c181182d 0x2a3c1ee47ef81fa 0x1ff60e087328ff7)))) (q (q (q (w 0x39a400cb2b07ad 0x278c2024803808a 0x203e1f88258901b 0x2046094812d0399) (w 0x1012409c0ab01c1 0x7bc1b448158c72 0x208618c82d4902f 0x7fc411c0770a99)) (q (w 0xf1c0e28a9503f6 0xc3410148258e66 0x1ce60e38738904f 0x1972417c5dd07b9) (w 0xa9c406465d8802 0x20c61f8843a901b 0x6aa419c8b50809 0x8ec41988379642))) (q (q (w 0x2f0401c8a2f026a 0x7c485888f0fba 0xbe42ac8021009a 0x17122acc301006a) (w 0x1712419c3970736 0x80a41dc30b060e 0x180c1ee4843873e 0x10c2422c2650c07)) (q (w 0x2a2c40b485d8a0e 0x6dc02581d2902f 0x82447141d39736 0x205640a84b490bf) (w 0x191a430c2190ee5 0x21ae3ad870f0cf2 0x8da1bbc3770f85 0x3945f94875831e)))))))) (q (q (q (q (q (q (q (w 0x21ee2ca85710352 0x1b4214ac295065d 0x234368432f842e 0xafc0c684c290fb) (w 0x220e15d89389103 0x221610b808906d1 0x25b2444c08d12ed 0x1141784893891a)) (q (w 0xd9601d8364912b 0x191a44cc21703fd 0xf422b5c0990ad6 0x7c520489d9626) (w 0x22c61868438915b 0x1e22459cb290d25 0x1e5c3ca879312ba 0x3fc36648b78f16))) (q (q (w 0x1ef245fc70b0f7a 0xe7c34748c39262 0xbdc330831e919b 0x26aa330c3d1118e) (w 0x87c57a48cf8382 0x3f40e087330812 0x1c8438286c70f56 0x137246ac7b90ef6)) (q (w 0x99439d48e396d6 0x22ce45986fe8e77 0x145a333c2d30ccd 0xc7a476cbeb195a) (w 0x362481c8451242 0x2f0a483c25f05be 0xbfc18184170a7e 0x3e41e888c7120e)))) (q (q (q (w 0x26c05e805701e6 0x2ab2483c1e30106 0x1124490490996a2 0x2e64276c4eb09da) (w 0x2e541e8865301b2 0xbfc1818420921b 0x1414298848b133a 0xe5402b8b95121a)) (q (w 0x26c10281d50a7e 0x2cf2483c90703c6 0x2b0423281330306 0x8240ee89070906) (w 0x362483c1e308ae 0x2a3c32988b71206 0x2422481c3dd07a2 0x13b2486cb9515da))) (q (q (w 0x243424585310a0a 0x2e541ca80d91732 0x17c3298641116e 0x2d1c481803907a2) (w 0x241c04d808308ae 0x7540f182050412 0x13b40c485fc89db 0x32cc4c2853f0412)) (q (w 0x13b60f1809b017a 0x30c65883870449 0x1bfc27a87048bfb 0x1c1227ac7051702) (w 0x244c44a48b79702 0x20c20449078062 0x243605580b70daa 0x1b8411b801b11d9))))) (q (q (q (q (w 0x13b448682369223 0x23b440586d49227 0x243448889130036 0x1892486c4ed0106) (w 0x3e42bd886f016e 0x62445681b68c4b 0x7c11b48ad8412 0x244e022870a9223)) (q (w 0x2dc5b48c6f0dcd 0xe5429f82370186 0x24341b68624922f 0xe429f8beb0a2e) (w 0x15ea1b6c4ed115a 0x2c9c5da451795b2 0x6e418184e08c4b 0x1382486c06700d2))) (q (q (w 0x24340e08ab5176a 0x18343708bcd022e 0x3842b685691282 0x6405b8b6909ea) (w 0x145c11b80ab0186 0xe429f80830916 0x6648884ed115a 0x81400c89170a61)) (q (w 0x18f45a2401986da 0x704536801302ea 0x4e01c886f039e 0x1bfc38288b70c01) (w 0x45c4058ac4822f 0x3e4064857a822f 0xed40408013022e 0xe542fe89030776)))) (q (q (q (w 0xe404185310906 0x19c437401388ae 0x29ec04f406781f2 0x1ac3ee832b04ae) (w 0x9ec014801b0042 0x18f432688b28193 0x3240e08a6d10f6 0x127c0b9816f00ce)) (q (w 0x119429781330942 0x6c01480130916 0x841178183031e 0xe41b6801902ee) (w 0x78c0ea853f115a 0x824102808303ba 0x10446a401389da 0x138200cc34f0876))) (q (q (w 0x21c2033c4770346 0x26b4484806707e2 0x17c1e8834f0c82 0x10ea033c01904be) (w 0xdbc0338705116e 0xc04181849f133a 0xa45fc88c50266 0x841178183031e)) (q (w 0x14fc009808303ba 0x122c27688ad0072 0x1904484406788ca 0x260a064c05f0876) (w 0x32624580c90606 0x45e06180b716d1 0xe429f80c9046e 0x11ec48883008193)))))) (q (q (q (q (q (w 0x32415f8c7708aa 0x22b400981e300ce 0x121c13b809e80cf 0x78c15f8c7708aa) (w 0x19c27680130412 0x16945ed8af08193 0xc0c39f4175844a 0x45e05b89b5022e)) (q (w 0x23b436a8b690031 0x5d418183890a62 0xa45fc8301109a 0x77411b80210036) (w 0x19c22b8483040a 0x22b401c80c9022e 0x82427680130a7e 0x312009c1e30106))) (q (q (w 0x15ec43780b7005a 0x77429f801301f2 0xafc22b401389da 0x239200cc8b91362) (w 0x25c411b40678186 0x45e0c584be8193 0xca4192879104b9 0x60e0e084e082eb)) (q (w 0x134a0e7c31105dd 0x5445a341dd8512 0x81604682de83c7 0x32d2112c18d1239) (w 0x2e6a195c025123a 0xbfa0a5c1330296 0x175a169c30105a6 0x4c107436d88fa)))) (q (q (q (w 0xeee41684048713 0x96223bccc50dfd 0xe241054259873a 0x65623381948713) (w 0x5d223ec349013d 0x3f44424175864e 0x8be117885e8943 0xf22195c01f0655)) (q (w 0x2f45ac40ff81fe 0xd5e12583568793 0x24a25fc51b1919 0x236c01c40938202) (w 0x91442d81b909db 0x145e40c86f889eb 0xe0a27cc4f91835 0x5c06245a58a0a))) (q (q (w 0x180619b85448bfb 0xcf413180ab1855 0xa46148836c8e7f 0x1b721b6c4390e19) (w 0xf041f583e51146 0x1f04461889c8fbb 0x16e427e48198f7a 0xe7c1f886c48b73)) (q (w 0x19b2426c20305aa 0x2243a7485f89a2 0x88c3b948718d8a 0x8741c1487b8d7a) (w 0x194632880e2910b 0x1c4244ec1c70a3d 0x21843a345178a2e 0xd9e1b38518915b))))) (q (q (q (q (w 0x1c1228cc1c70d25 0x319c58748b3983e 0x22e63c986c10f32 0x189a216c42d0d81) (w 0x9940bc4627806a 0x16762ce82d491ab 0x494553821f0489 0xec61d883390b8a)) (q (w 0x22ee1f288bb07d1 0x65625e81950985 0x1b32476c2bd128d 0x2643854903811a) (w 0xcc418f49098eae 0x55e0ab8038921b 0x74a488c03505e1 0x21fc52441d3831a))) (q (q (w 0x88c388487f8ce6 0x26c35a49178d6a 0x246e54a83c69233 0x98622382610809) (w 0x1cac3c384c90fad 0x11742468491091e 0xbb2264c4e109be 0x10bc37647d7854e)) (q (w 0xc443f249218de6 0x248e0e084de8fcb 0xcdc09d8a5b1001 0x249e5e88710924b) (w 0x1c2008c01108e5 0xb3425744739352 0x56c23a42c7858e 0x42c373415b82c2)))) (q (q (q (w 0x11243b649298d66 0x2d943ac492b8ede 0x1884147825c925f 0x12b44d68b18851f) (w 0x20bc17883c507a2 0x1fec17943c584ca 0x160c1ff82c2895b 0x16bc1bc81fe8c43)) (q (w 0x11d4227861f0436 0xf1c54a8405105a 0x113e545837c8437 0x130e25e88550985) (w 0x12da42ac2bf1605 0x972297c4810a5e 0x18fa498caf71706 0xb4065463f87e2))) (q (q (w 0x1d363a684ee926f 0xec006493983aa 0x2f3c3cf493d837e 0x118422d87ad0f92) (w 0x1a8c30086b088b7 0x1806262892288c3 0x1f443ec8c7d0fa9 0x1c0c4ae870c8f3f)) (q (w 0x105c61147d18e16 0x5c45ec494587ba 0x251e232820f0422 0x1c424a5c7df0e65) (w 0x8da4a8c6d301fa 0x1ccc2ad89171026 0x1802409c1c107ba 0x84c39946018c82))))))) (q (q (q (q (q (q (w 0x255649e83c692a7 0x170a4abca8f063d 0xafc51c45c38382 0x57602c815c92bb) (w 0xacc0178bf90055 0x1bba017c04d136a 0x42c359496b8842 0x25e621c86ee92db)) (q (w 0x2fe44bfc2370db9 0x25fa4c0c303136a 0x1b724bfc0270052 0x6e40e080391276) (w 0xefa49dc9810872 0x14fc07c857b1192 0xfac1f28b5a9193 0x2326464843b1307))) (q (q (w 0x13142fc89230be5 0x9400f84c118e2 0x1bbc02f86411192 0x14fc373897f1276) (w 0x212c1df48c99302 0x212e29f80f90af6 0x1b9c46480e90dc1 0x17ca074c84b0a7e)) (q (w 0x10e4425c1b90382 0x3a45ad82c10dde 0x1b8418680290046 0x3a629f86e71192) (w 0xf9449dc0c30db9 0x14fc37383eb16b6 0x25b421d40e981d2 0x2324370830d01d2)))) (q (q (q (w 0xd3a074c53f0dce 0x71c39948c9806a 0x6ac55080e692db 0x26060558ca1008a) (w 0x2cf24c3c1291391 0x17c300498f8312 0x63c11b80270982 0x70436e84390dde)) (q (w 0x70428f84168c03 0x5244c088508ddf 0x7cc1be88090426 0x198c1e385710b2a) (w 0x884579480980be 0xd5441d85530932 0x17c32086631012 0x2c443788abf1002))) (q (q (w 0x1bcc36f86d70dd2 0x23c40ea81c101d2 0x1b52300c6010dba 0x2a545b188cb11a2) (w 0x10cc1bf83c701f2 0x1bcc36f86d70dd2 0x2b5c47881d501d2 0x70436e86010db6)) (q (w 0x2e2c1e3460181d2 0x8dc0ea801f036e 0x1bcc36e818911e2 0x180436c80e90db6) (w 0x253c1ba86e29013 0x247440084091242 0x7543788abf0586 0x2ac061801f045e))))) (q (q (q (q (w 0x29044788b110daa 0x202436e8189131e 0x3a437986010db2 0x24ec462418985c6) (w 0x1b5407d8954845f 0x13402b80390d22 0x1b7c36b86e900b2 0x8bc1bac1890dc2)) (q (w 0x8be0c486e10dd6 0x11fc223887f0dd9 0x15f4440884b098a 0x3a4379818d12ba) (w 0x15f612f81890dc2 0x3a437981c10be1 0x7041a9836a8c03 0x17c3738641117a))) (q (q (w 0x1bb44d886e30c7e 0x1b7c36b86eb0c02 0xbf418180e90de6 0x15f40e389788c03) (w 0x18fc37383250d22 0xc0c07486f30dc6 0xc0430086d905fa 0x1b8411786e506ea)) (q (w 0x12344b5457d8312 0x15f413b86ed0332 0xc0418186010db2 0x8bc372837505fa) (w 0x62437080e90de6 0x5c45d640e992fe 0x5cc25241718906 0x13e43234189853a)))) (q (q (q (w 0x16dc2b88a95048a 0xe0c1ac853a845f 0x19d42a985c50a1a 0x190426e849700be) (w 0x17d4598429d80be 0xdd6319885a86b3 0x126058804901dd 0x13e6485838b11d1)) (q (w 0x31ea29dc2d304b9 0x7922bec46300ae 0x43c02441eb83d6 0x9dc477853a8093) (w 0x180645082628a77 0x18ce2c083450a75 0x1ef22dcc5b90a61 0x44c1e6463f98da))) (q (q (w 0x48c5e387268227 0x86441246d9823e 0x222c241875b026a 0x7042458bbb0e86) (w 0x1f2439484390842 0x1b8e3ec84a708ae 0x221c286883b0f2d 0x2a9c3a186af077a)) (q (w 0x6e40e081c709b2 0x131c3e487850e52 0x2fd43ad450d8606 0x1d0c286879f0866) (w 0x25042538457008a 0x14fc3ec84050c72 0x19cc22646e58cf2 0x3c2a7861d0a1a)))))) (q (q (q (q (q (w 0xbc4071834f015a 0x1ca429f87d90dca 0x156c33c84c70f0a 0xa9c4a083dd0bba) (w 0x1b962028639099e 0xcce1f983330b7d 0x1b945ee866f0e1d 0x2dc37845bf85c6)) (q (w 0x28da337c18b046e 0x1b96202834f0c72 0x42c376c7fd0e85 0xec2379c6d10446) (w 0xeac393c5ad059e 0xbdc02f83a51732 0x1f243c287290382 0x1b4408584290e86))) (q (q (w 0x19c3cb46f38de6 0x25041f585391562 0x1bcc3b88743080a 0x1bce10b87fc80cf) (w 0xfb41f7831713f9 0x1ff417b8417043e 0x1d0c3e487850e52 0x1c9a404c7b50216)) (q (w 0x1e1439481c100be 0xe9408587430f92 0x20245cc83ad0756 0x19e03386d10852) (w 0x87e0dd821f0e65 0x29c31882d100c5 0xf742b1843b082e 0x29e33c86ec80c7)))) (q (q (q (w 0x19c168c53f0f81 0x1b4405382230fb2 0x102403c833c80cf 0x29e1ee8269015a) (w 0xa7c1f5864305d9 0xf7a1d2c3e907c6 0x15a414f860d0f3a 0xe9405580e30d2e)) (q (w 0xeb65208066874b 0x2ac04186790811 0xeb61d680bd0e1e 0x7fa2b1c32f0eb5) (w 0xeb43b84643843a 0x8161d182048d2f 0x234a368c37905dd 0xa418041e983d2))) (q (q (w 0x1c9e33c88308ddb 0x1d0e1458aa70a59 0x10843c2843b082e 0x1f5402f86411356) (w 0x1e7639487c90cf2 0x10ec1f58aab0de1 0x1c9c3da879d0cf2 0x131c33787d48e4f)) (q (w 0x1f243c282cf154a 0x17c3b8867500ce 0x1c9c21582870cf2 0x12fc3ec442b8a36) (w 0x311c3ea442b8856 0x2ec14f8afb046e 0x1ed41f5853917ca 0x1dc4215881f05ee))))) (q (q (q (q (w 0x101431c80670de2 0x2ec4357442b8cf2 0x19c18683190f2e 0x30cc3b847858606) (w 0x28840bb84b30faa 0xbf40da81b3053e 0x1e143cb86af00a6 0x6e4186831909ae)) (q (w 0x101431c80670856 0x15da0d9c7270606 0xc2c325431d863a 0x10e426386411946) (w 0x1ca43ea805f0e66 0x1e5c337846b0cf2 0x10ae3b881b900ce 0x6bc1dc85ff090d))) (q (q (w 0x10ac13b883f18ea 0x1f043e58771075a 0x6be3d380670366 0x30cc0c58a210361) (w 0x1a5c3b8818b8722 0x19c0d987c1086e 0x912215c1af0f4e 0x1f643718ca30a1a)) (q (w 0x6cc3e086790a7e 0x17c2d684050c72 0xb42215c42b0faa 0x45422242d18366) (w 0x1fd4371830317ba 0x19e4253845705a2 0x10ac3d381b30f82 0xeb40c542d18de2)))) (q (q (q (w 0xb443ea877100ce 0x19a20c5c1af0f4e 0xedc05d8b7f1366 0x16fc3cb42d18772) (w 0x115c3ea87f50dc6 0x1e9c0c583b90cf2 0x1ed45e581b30f82 0x10ac0d7806705a2)) (q (w 0x1f2c3d3818b1396 0x1dc437881b30f82 0x19c33787708317 0x222c0be8946835f) (w 0xcbc412417d82a2 0x21ac01a81b5026a 0xf1c2b8817d0eb6 0x1ca40688771075a))) (q (q (w 0x62c03386790f92 0x7fa0bec1af08ae 0x4d41e38a9510fa 0x2d1a1d6c32f0316) (w 0x19c1d681b500b6 0x6bc22b818b06de 0x78a1d6c17d0e1e 0xeb43ad815110ca)) (q (w 0xdbc033817d0e1e 0x5f60d784570316 0x1d6c0f1832b1119 0x62c1b78067065e) (w 0x19e439981af08ae 0x1bc20d7c17d0372 0x6cc3e081af0222 0x19c04f8a3c835f))))))))) (q (q (q (q (q (q (q (q (w 0x84c0d7818b06de 0x5f40dc86790e66 0x6e433c87330ac6 0x14fc371417d82fa) (w 0x14340d987c10cf2 0x1dc461987d50f3e 0x1f04033853f0fb2 0x17c32084550366)) (q (w 0x19e0be84050c72 0x10ba0bec5fd01e5 0x6be369818b8a0e 0x6bc03382610c29) (w 0x97c1c286cd091a 0xe5415885771156 0x1b4c1d986cb1396 0x1b020d7c6c10772))) (q (q (w 0x6ce36589cb0566 0xee41d983850c29 0x1b0445e81b305f2 0x6ce22983b30d96) (w 0x22f4202882d1825 0x1b4c1d986cb0d82 0x6c401c42618772 0xa0426481b90342)) (q (w 0x11d45248177026a 0x19044168011102a 0x17c2028509053e 0x1124246842f04c2) (w 0x1b2436681b300ce 0xee4369839506de 0x1b3c36589cb058a 0x12dc2238a348023)))) (q (q (q (w 0x1b3c1dc84050c72 0x44455829f04ee 0x1b2c36083b3117a 0x1b2c36088bd035e) (w 0x62c03340118766 0xe1c613418b8da6 0x84c54586bd10a6 0x62c217853d0a0a)) (q (w 0xee436986cd072a 0xcd42de856e8317 0x6be2838a710a96 0x6bc42e83f313f9) (w 0x194c36486bf0d6e 0x6be24b816107a2 0xe142748447096d 0x6bc362881b0662))) (q (q (w 0xf4433186530a42 0x19c283837d00be 0x1b2c4e582c5072a 0x1b4c0c5846b094e) (w 0xe1454641af8772 0xee436581af0e26 0x6be0c583b3076e 0x101412f889716a5)) (q (w 0x182a0d8c3110c1e 0x6c620281b10c72 0x14bc12f89111619 0x225c31c84cf088e) (w 0xce0198405054e 0x1acc01981b10d1d 0xee436589cb076e 0x1b3c220843f0022))))) (q (q (q (q (w 0xd241684011835e 0x1b2c4e586bd16fe 0x3a400886c5086e 0x177420840118316) (w 0x15c360831107ba 0x23fa019c0bd01da 0x2d540e086bb0866 0x1a3c5b180f90066)) (q (w 0x263c35c80bd140e 0x177a019c6bd0022 0x3c420880f90152 0x155401c40ed8136) (w 0x2720c5c1b90382 0x280c03889a71622 0x1af401986cb07fe 0x112426741af8d66))) (q (q (w 0x4944ef82a48363 0x1140d581390282 0x1b3c61986b90382 0x9a42ca86350362) (w 0x1b041ee83c707ae 0x56412786cd08aa 0x1b1413f81af00ce 0x1adc35983ff1406)) (q (w 0x4436586c90d7e 0xfac35e80330d6a 0x7045b780388273 0x50635e84390372) (w 0xdaa0d7c1150d65 0x1afc35b805f0c82 0x2dc40c583530da6 0x50436781af088a)))) (q (q (q (w 0x14fc09c80110d96 0xc0c0d784448283 0x4600881390282 0xe42468bf50d99) (w 0xf1c283893d077a 0x1afc35b806708ae 0x71c21986bb0d92 0x1b3c26381010da6)) (q (w 0x10cc35d8adb1622 0x1acc36981c70202 0x1af429f80110d1e 0x19a008c0330d6a) (w 0x1ec27740339692 0xfb41f788de8273 0x2dec2ea86b28283 0x1220c5c6c7077e))) (q (q (w 0x9c452340498142 0x1d2a0d7c84904ba 0x1d4201ec699007a 0xe8c3db41b19342) (w 0xb7c17983370d8a 0x93e04480108367 0x97c4f7426183de 0x139c2818066854b)) (q (w 0x362158c331088e 0x93c60442c58722 0xb460558650849f 0xc2c27082430b5d) (w 0x90e02f8641092e 0x1a4a16fc0450ca1 0x40435a430b883e 0x1682185c30b020e)))))) (q (q (q (q (q (w 0x48608f8121023a 0xcdc195c507084d 0xfd42658430865f 0xaf420083e086d7) (w 0x1cbc47983de870b 0x22a43fb43a3857a 0x301a1d1c3a313a2 0x19a1d6c371007e)) (q (w 0xd2403343b79202 0x79e27181e68693 0x19a0efc1df00cd 0x13ec03343bd8a26) (w 0xf8627e806687bf 0x19a1f6c50100cd 0x138c22b43ef88a2 0x104627b806687eb))) (q (q (w 0x19a20fc4f100cd 0xd1c0334345868a 0xd36271834c868f 0x19a1a8c4e306a1) (w 0x26a403344278a22 0x10be27184548857 0x19a21fca1500cd 0x138c53d4441951a)) (q (w 0x1156402806688a3 0x19a22bc8a500cd 0x1f6c03344b39522 0x13263898066896f) (w 0x19a267c4e31745 0x138c4c444d7931a 0x13c62718ae089cf 0x19a27bc94300cd)))) (q (q (q (w 0x138c5af41e183c2 0x106e20d806689f7 0x19a27ecba500cd 0x138c5ea450197c6) (w 0x14262718bd68a07 0x19a286ca5100cd 0x2ffc033451191d2 0x148650880668a27)) (q (w 0x19a06fc0df00cd 0x19c4033452f9586 0x15be44780668ac7 0x1fd22bbcb9700cd) (w 0x138c45345a189c6 0xdee271837a8b7f 0xf222f3c4e30bcd 0x138c32c43c989c6))) (q (q (w 0x17fe27187c48bfb 0x19a038c07100cd 0x2c44033460b907a 0x14602880668c2b) (w 0x7b20a2c4e30289 0x2d2c03341ed89c6 0x15662ac80668c97 0x2062206c4e30819)) (q (w 0x11f4033465189c6 0x66271801888fb 0x22ea32cc8eb00cd 0xcb4033466989c6) (w 0x11ce2398066865b 0x19a337cab700cd 0x138c22d46719262 0x13e627c806688b7))))) (q (q (q (q (w 0x19a2dcc5b900cd 0x138c4a240678c66 0x56627181588c67 0x1742271c7df0d19) (w 0x4ca33cc05f0b5a 0x2c1a0e5c1cb0392 0x2c447c405580aa 0x1a5e10b86bc8d1b)) (q (w 0x16c4d8802911b5 0x1ae648d81fe8d5f 0x36a2cdc0250b35 0x1e5406dc4050892) (w 0x12345d346d38f26 0x137c0ee84dc8dc7 0x1bc618b873483bb 0x1d820c5c10b0315))) (q (q (w 0x1d2a387c7670bd6 0x16941f047138bd6 0x1d741ca844e8b4b 0x1ca60e085d08e4f) (w 0x113e1ca851b089d 0x113e227853f0eb9 0x1be2397c7fb133d 0x1cd635d862901fa)) (q (w 0x1d745ef8a8b17c1 0x1d5c02f86630a7e 0x112c00284ee8eb7 0x3c1e789df0c3a) (w 0x73c3eb82ed00ea 0x1a6401e86170bc6 0x1d2c39a87490e2a 0x194c1ee85dd0ab6)))) (q (q (q (w 0x142a241cf87a2 0xbb403a800f079e 0x1c541a780e305de 0x156c3a787350e92) (w 0xf4432983dd0bba 0x134447d8746801f 0xa7c15387590fda 0x1a2c12f82c485df)) (q (w 0x20c06e82ef05d6 0x2bd420442c5806a 0x2e84021872d058a 0x1d745ef8a6b001e) (w 0xc0c0e7853f064e 0x1cd43a487150ea6 0x1d6c235844f0df2 0x198c320874f0e96))) (q (q (w 0xf7413485dd00be 0x24943a3400f8c52 0xfac0ac8bdf01b2 0x1d5408a853f088a) (w 0xb163a7875b089e 0x1d2c34c8311039d 0x73c00782c4839f 0x11ac31486f90e9e)) (q (w 0xc4444e400f8eb6 0x2a2c34c875d06fa 0x1cd422281150a7e 0x3c1ff874b089e) (w 0x178c52182ec839f 0x1be439a8699007a 0x156c1ff874b0c52 0xd0c5bf403d8bba))))))) (q (q (q (q (q (q (w 0x2a2c1be87471512 0xf429f8b710eba 0x3c1ff875507ba 0x19e2007c1cf0606) (w 0x1a6439a853f038e 0x274a01ec00f064a 0x17c33186bb1516 0x211c06c853f0eba)) (q (w 0x3e3ad800f007a 0x2b3a01ec3ff00e1 0xad45f240719866 0xb161f78c32839f) (w 0x1cb2177cb0b0e8d 0x17c2d682ef0e52 0x310a177c53f0e6a 0x13aa144c28902c2))) (q (q (w 0x5fc2ba432783ea 0x7f40af81fa82ff 0x19bc20086da82bf 0x18a404e43438eaa) (w 0x19bc1a18251137a 0x2be41a1c7550692 0x9443aa88ec879f 0xd741c244018db6)) (q (w 0x15d636d875504ba 0x1d6449782a9095d 0x201c46f85cf098e 0x1d2c3a4875304fe) (w 0xa3c2ba83f50eb2 0x18d420b82cb0e96 0xbdc1fb875507ae 0x113c3a8881f0e9e)))) (q (q (q (w 0x105c1868735072a 0x113c3a883950e6a 0x1004389427f8e4e 0x1cd440f874f04fe) (w 0x9fe2278751072a 0x1a92147c8570f19 0x88c2e942a9919a 0x1a9410b85d28447)) (q (w 0x10061df86c70ea2 0x2002227c0830151 0x24d40ff44af866e 0x131c06d45758e9e) (w 0x42e08586ca8b9f 0x31aa2e9c5fb01d1 0x4c437581070baa 0x178e365812f0256))) (q (q (w 0xcba2e9c5d30ed5 0x45c3e3832f8892 0x118c234850d08ce 0x84c23685268c2f) (w 0x5540ea820f09de 0x1cbc04189cd13d2 0x11a428683370f9a 0x231c3ff88dd08c6)) (q (w 0x4bc60a83d10ca6 0xc6a236c1310256 0x5ec0e181a9008a 0x171426685890bc2) (w 0x116433985f1059a 0xe8419784290efe 0xe40e0846d0732 0x10144a088b50c2e))))) (q (q (q (q (w 0x1ebc23484630a1a 0x14fc3e685d3168a 0x4c409788dd182a 0x1f8c36542cd8256) (w 0xb36166876a8637 0x4c40aa822d041d 0x3f4409422d8256 0x8b404186cb031e)) (q (w 0x2d1423381170072 0x4ac097853f0ba6 0x8b6231876b0262 0x11441ca855d0a4d) (w 0x1f1c2248a4904be 0x1f3412d848d045a 0x26b43ff82cd0a7e 0x11a43b5850d07a2))) (q (q (w 0x4ac0978c1508c6 0x4044aa422d8262 0x1dfc39184590d52 0x6ac5d98636859b) (w 0xc0c1668175008a 0x222c01c81c104b6 0x6aa0bac46308ca 0x1194231804514c2)) (q (w 0x4ac0e685a6859b 0xbf4635801d025e 0x4d40d580350076 0xb343c884830902) (w 0x101445a889702ea 0x8b444580390382 0x119423185d3168a 0x5d609781310256)))) (q (q (q (w 0xf4444d807f03fd 0x4c429f8abc80ff 0x1fc0e6c12f0256 0x148a03fc1750eaa) (w 0x121460a84710a06 0x4c419b82f304be 0x1194097812b08c6 0x231c3ff81350f9a)) (q (w 0xfb4198831a845b 0x11a423188c7045a 0x237404c87cd0f5e 0x7540958131025e) (w 0x26454a81fd07a2 0x4bc0e688dd078e 0x1d5429f81310256 0xeba116c07f02ea))) (q (q (w 0x1fc438e82870bee 0xdfc08b80890f8e 0xd6c32c81d503ca 0x12345f080390a06) (w 0x120c60a853d027e 0x4bc09584630262 0x1dfc391846708ca 0x1ffc1b781350852)) (q (w 0x1f34202894107a2 0x5d429f81cd0eaa 0x1c2203fc22d00fe 0x25b203fc07f0baa) (w 0x1fc35486cb020e 0x1fe3758175039a 0x8d419881d51001 0x1bac1ff80bb16fe)))))) (q (q (q (q (q (w 0x4c4095876b0a12 0x11a4280853f025e 0xdfa0bac46300fe 0x17ec5a2809911fa) (w 0x7343b586eb0176 0x5d446e807f03e6 0x7360958131025e 0x2dfa116c25b0699)) (q (w 0x8b4375825b87fe 0x1fc23484630a1a 0x1dac0e6875502ea 0x178c07e8b4480ff) (w 0x4bc09581310d96 0x736181844482eb 0x8b610c839d0bd9 0x131c5538a590a59))) (q (q (w 0x1eec3bf872308b2 0x1d0c57642cd80fe 0x116445885eb156a 0x1fc3dd877f0e46) (w 0x154a18dc05f0c82 0x14b439984dd02c2 0x1dfc3918459059a 0x131c02f864114b2)) (q (w 0xec20b0c07f0f76 0xbdc16a835b0626 0x23bc52c81610a92 0x1164263831b0f22) (w 0x5d41b7877f0e46 0x263c5a28ae31122 0x1eec09781310256 0x17c32085ad00fe)))) (q (q (q (w 0x119c23181170f8e 0x1fc2a0851b0ed6 0x14c425f87cc822f 0x119423482f7072a) (w 0x1ff4109807f0f76 0x58608b803902ea 0x14e4491828909b9 0x1eec3bf872308b2)) (q (w 0x5d43fe81c100fe 0x45c01c805f0c82 0x22c330411782c2 0x2ec08b88dd073e) (w 0x1bac1e18b4502ea 0x1fc3dd83f10f5e 0x4bc095876b07d6 0x254a0b0c6cb0262))) (q (q (w 0x2ef41cb85310de2 0x11a417b843b072a 0x1dfc391846508b2 0x45c46e807f0f76) (w 0x5840958131025e 0x1fe03f87bb0216 0x18a085c04d10dd 0x1d1410f882b0aa6)) (q (w 0x6fc37a86fd0e0e 0xe448c8693021a 0xd42031c09f00b2 0x1cca08bc6150bfe) (w 0xc2c28c853f122e 0x27c1c58915064a 0xc0415f836c8257 0x4bc18185da825f))))) (q (q (q (q (w 0x20ac0974131809a 0x1c141c5813100c6 0xb52031c09f0256 0x326c581412b8c02) (w 0x14640e0804d0072 0x27c1c580630372 0x13442482fa80c7 0x4c60268300825f)) (q (w 0x20c45e85831191 0x58603182f900fe 0x18c0bac083069d 0x31c07d4289806a) (w 0x7c00b828901f2 0x5841af83630262 0x31e01d834e803f 0x1a1a00fc01f0601))) (q (q (w 0x87c05388150082 0x1ab430a8449069e 0xaf415f86a30d36 0x1a9c34e868f0d56) (w 0x19a063c0c7053e 0x662358019145e 0x1a6a098c1bf06c9 0x4d410481310476)) (q (w 0x31c01480270032 0xe1c00f82ff0616 0x22f2031c08300c6 0x1cfc066811906c6) (w 0xcc413186dd07d6 0x8c43b2828d00fe 0x6dc10482ff003a 0xe415e8029004e)))) (q (q (q (w 0x8c00f829f00c6 0x160c3fe4063803e 0xbfc0db83250072 0x18c02682070426) (w 0x60a063c01f0052 0x230c64685310916 0xf44320865309de 0x82c01c81d500be)) (q (w 0xe1c19881b70032 0x4c61b083450606 0x1f0c3de848d0ca1 0x4d42eb8531191a) (w 0x98c1f8876682c3 0x60c320889f0eca 0x1f9c01c848b0476 0x4c41048161123a))) (q (q (w 0xd8418183870662 0x2124191834507ea 0x31c14f82ff064a 0xafc15e8063009a) (w 0x1fc00f80270052 0x18e03f812e803f 0x27a00fc01f013d 0xb5200fc01f0716)) (q (w 0x1ff2063c6a5186a 0x145c3fe412f9516 0x7e00f809c8263 0x7c1c584430ced) (w 0x584414835082c3 0x1fc00f88bd06be 0x79423f841a82c3 0x9465a8987036e)))))))) (q (q (q (q (q (q (q (w 0x223405e86771376 0x16c192853f0886 0x22f40b08345003e 0x97c256416180fe) (w 0x110c46c801e8307 0x1a6c3a286bc840f 0x19da105c0390abe 0x14fc10542318716)) (q (w 0xc940b082070c52 0xe2c0504161803e 0x7c02b82ff040f 0x2c2436e416182c2) (w 0x26c02b8117136a 0x1b720b0c01f02c2 0xd8c22188d9127e 0x82e03f88bd06be))) (q (q (w 0x8ee00f809b01b1 0x58600f820b02c1 0x82e03f864f0695 0x175404d81170db9) (w 0x2fc1054117803e 0x58408b89490696 0x7c02b801f0136 0x20c0c182fe822f)) (q (w 0x45c02b823b0662 0xf645a64117803e 0xa433584f48417 0x7c3a886c7042e) (w 0x15d211dc11702c2 0xa2619880831456 0xa2409f85ef0d99 0xa24515874e8513)))) (q (q (q (w 0x16b41e8889b0662 0x15c08b815700be 0x1a044734289803e 0x1f9c4bd82970d5e) (w 0xfac2ce81fe851b 0x20459b80cd0abe 0x261c08d86290456 0x15c357899111ce)) (q (w 0x1742040c3450606 0x17c0b285ad166e 0x20401c81530382 0x107c1a28067035e) (w 0x6409a828d07ea 0x20c144846b108e 0x15c1c3811702c2 0x104a00cc07f003e))) (q (q (w 0x62033c9ab141e 0x9c159801d0052 0x8ec14f82bd057e 0x81a00cc1170142) (w 0x7c00c8a85022e 0x45c11880a08033 0x6600f801901f2 0x70a00ec31900cd)) (q (w 0xeb43f5401f8342 0x972013c43d078e 0x1fc45e406780fe 0x33603f89ca8103) (w 0x21020a9c07f0c1d 0x1fc220416180fe 0x4ce03f813282cb 0x14ca0d0c07f15c9))))) (q (q (q (q (w 0x1fc26441af80fe 0x81e03f883e8387 0x2dc2115c07f1189 0x1fc454423180fe) (w 0x37e03f80de8477 0x17620a1c07f0285 0x1fc028425d80fe 0xa2603f8a0280a3)) (q (w 0x3162146c07f0cb9 0x1fc424429780fe 0xb3603f88828567 0x23b20a5c07f0295) (w 0x1fc5d4431b80fe 0xcbe03f86708647 0xe120acc07f02b1 0x1fc1d1435180fe))) (q (q (w 0x72e03f81ca86bf 0x190a03fc07f136d 0x27841a04361811a 0x2114256835500fa) (w 0xd3c204804304ca 0x7de0fb87328683 0x12d40bb82370ebd 0x18d42ad80e30156)) (q (w 0x934124858d0b26 0x1d7c168823686c7 0xb461b181a902ee 0x1afa1b1c82f1129) (w 0x6463a4365873e 0xe160d0836d8b02 0xd8e124824706c5 0x92433e43878eea)))) (q (q (q (w 0x91c4af439d8496 0x256443c43a3849a 0xebe07e86be875b 0xec620286391469) (w 0x1dea1e1c24d0492 0x93419543d98a7e 0x1afa195c7870496 0x17c2d683af0bde)) (q (w 0xc8a1d7c6fd0e62 0x1dd40608b3910da 0x1dec1ce87e10ef2 0x9a427781d50a7e) (w 0xf743298595112e 0x91c1e883c7080a 0xebc125824d0492 0xf0c3c181c10656))) (q (q (w 0x5dc1d643af8e62 0x18ac2ca8a95109e 0x934123813f1492 0x4dc2a543ed8382) (w 0x1ba20fc7190efa 0x192c567816302ce 0xc0c030848b0d3a 0xd44a084df09ba)) (q (w 0x7cc1d681ab0b46 0x131407c83ef0382 0x1cc41f68781076e 0x7ec0de854c875b) (w 0x163c2c5889b0c82 0x13142c2841f075a 0x1df40bb83b702f6 0x1e0410c80030e32)))))) (q (q (q (q (q (w 0xe398878307da 0x1494051c0a30d7d 0x7ec0ea83df0a0a 0x226c3ff83ef03fe) (w 0x192c2458af2875b 0x1ffc32083ad026a 0x7f21d6c58f0b16 0x14141ef81d50146)) (q (w 0x1ffc44d85230a4e 0x1bc34e40a387de 0x1914270830300c2 0x122c0c4816f0146) (w 0x4d401a864b175a 0xc1d681a70352 0x1e041f782190382 0x1e0c398878707da))) (q (q (w 0x1cc428d80cf01f2 0xedc0c281328007 0x122c24f84dd098a 0x10f2030c3ef03c2) (w 0x2b3c09a812708de 0xc3c380610c96 0x7040f9805f0c82 0xe3c183ef0e62)) (q (w 0xc3c083bb0745 0x1d7c39883c3075e 0x1861dc836c8007 0xc0f9815d0ebd) (w 0x1f841ec878680df 0x10144d688971492 0x934124824707a2 0x1be3c0806f0eea)))) (q (q (q (w 0x1de2051c2bd0455 0x295c055833d0186 0x1e0a0aec24b0492 0x9240ae816f8762) (w 0xc1ee8269049a 0x1d7c125824d1272 0x62618e80cc82bb 0x1bc0ae82c50ebd)) (q (w 0x934124816f0006 0x1be04586be8007 0x231c0aec36502f1 0x5be125824707a2) (w 0x4ae12582490255 0x5e600186150e91 0x1d7a0d3c6ed1239 0x20bc178417982f2))) (q (q (w 0x1cc40df80ec83c3 0xc3c3f98395137e 0xd407c810f0d3a 0x924123887701e2) (w 0x2c400187490136 0x6fc05483c681db 0x3b43ba805b0e62 0x1a7407c8877006a)) (q (w 0x26c05880f1021e 0x1dda076c0030e92 0xf32076c0ed02de 0x3b43bd416f821e) (w 0x92c126874c81db 0x3b436f41fd82f2 0x91c0ae877681db 0xe243af415d8496))))) (q (q (q (q (w 0x1bf408287330426 0x26b423c81350ef6 0xc3a480ed07a2 0xb163c08247049a) (w 0x6e40d181b50e61 0x4d425f8787058a 0xd3c4d6803508f2 0x414126824707a2)) (q (w 0x1e043bd80ed0dfa 0x26b443142c58106 0xb140fe83d103aa 0x1d2412682470f02) (w 0xd8c37e42c58006 0x6bc455430f81da 0xf942ff81af86da 0x1dd406182bb02f2))) (q (q (w 0xc3e3af82c5061e 0x5e41b6840d147d 0x114597431d858a 0x3b437e8249048e) (w 0x1afa1b1c30f0ef2 0x3b437e877b01fe 0x1dd418e87770ef2 0x1dd2187c30f06c6)) (q (w 0x1ddc2b8829b0062 0x4ac0cb86050606 0x92412383f1073a 0x3b437e810502f2) (w 0xc3c04182c50ef6 0x92412389068257 0x1dec07686fd020a 0x4ac5f38778832f)))) (q (q (q (w 0x20c0cb8775022e 0xc3a4875f061e 0x92c12384ac822f 0x122c18185c28257) (w 0x9dc3f38395122a 0x20c095877706da 0x1dec07686fd020a 0x5e408b83f5058a)) (q (w 0x4140e082d0832f 0xd43bd80ed0dfa 0xa6e1628783040e 0xa6c3bb806f0255) (w 0x45c07686fd032e 0x1be07686fd070e 0x234c48e80831191 0x7f440a81d502ee))) (q (q (w 0x1bf4082824d0492 0x1dec001874901da 0x45e0378731058a 0x1f82095c27710a9) (w 0x65e3bd8249048e 0x5740cb812b0ee9 0x195432b8897151e 0x92c12681d509de)) (q (w 0x1bc398877b02f2 0x4ae08b8783058a 0x24740dc803506d1 0x20c109818d1736) (w 0x41409588d317ee 0x5443bd80ed0dfa 0x1bc39880030e92 0xe08b8783058a))))))) (q (q (q (w 0x9dc1b683b302c1 0x5e429f832a80df 0x2fc448540038006 0x94c0b240ed87de) (w 0x70a08bc53f0386 0xf7a095c2530a7e 0xe4424e82090e7a 0x45c095834b00ce)) (q (w 0xfbc1db8a0b065e 0x45e07684550066 0x1294095c25109ed 0x45c01481950a5e) (w 0xcc22a816907de 0x14fc0b2403381da 0x282c03382750696 0x13f2076c03307de))) (q (q (w 0x134409384a5057e 0x15bc1db8345022f 0xfbc07682531416 0x1c4288415d8a7e) (w 0xe3c5d684a50412 0xedc2688117024e 0x94c505832f0ade 0x14fc1f780ed08ae)) (w 0x7182ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,2435213440149367177222),(6,8782530966338077492384473463119886),(7,1013409982253522998),(8,15101255704),(9,1121499123834839191),(12,14161666199),(14,3948040130968699535377),(15,11142054122743451082769),(19,69520835506133846121111594),(23,114363102503057),(24,10551893420373096783894),(25,8671010169867101323378),(28,1425454),(30,8302030246898272804978),(35,193138595101796551330933891078),(36,963870386487009425),(40,69823546729544850863652978),(42,1058472368484507807),(46,10470162465),(47,413),(48,1121523315909517519),(49,954876934013632657),(51,14228750536),(55,1040455223410811022),(56,8671010169867101094002),(57,708186330525489717430808944659),(63,1013431426891849943),(64,123709286916303),(67,123615100178952994213257234),(73,355815158968401937),(81,120410416038030),(83,409868250168680467),(84,130872972157180921396854798),(87,3320711189536635502598),(98,810735904394264716),(99,106393737249296278226206736),(100,129207784399018),(102,123709622509772),(103,66524144853024),(108,1753174),(109,517973337956999210),(111,986406526230118514),(112,1288047087694594070),(113,1288047087694594062),(114,1288047087694561294),(115,1288046537603203086),(116,156),(117,202324166148144),(122,68008940267284168001904671),(125,86871888756769),(127,436899197472727065),(129,1058459725644046478),(132,1058470171944501402),(133,1008920126588837921),(137,1013406134097363089),(144,247723820377620494),(146,222108060024866),(149,1058472919582711922),(151,136351656042528),(152,9150404802556692004894),(153,12081004712),(156,13651108582383788711955),(157,517964540790104090),(160,117269494288334069109948482),(161,986399382491603098),(162,1117005965138223182),(163,10847144907794660253702),(164,6125540270296067348019052877791266),(165,824257699667894444),(166,1121523314097250473),(169,1117019716349132998),(171,1035927981263011886),(172,8523409193480435769459),(173,1612345298024603689),(175,767611684168065468537604784168),(178,9150643533480191475826),(183,788217356501598353),(184,1117019716349010086),(186,83015275634702),(189,19999309867),(190,810735904528507034),(191,113811266068653),(193,109407246106646),(196,8670983143871089336518),(197,15033180193),(202,1058470170803470504),(204,15772278959),(205,1058472916629209118),(206,1008919576832491553),(208,136903762043084),(211,8523328116040612044942),(215,1040453024387555530),(216,1008906378532282391),(217,103372308143959300899389462),(222,1657391190573965353),(229,98967926202513),(230,1013430876934242385),(231,8670960626971792859293),(232,102815746965555),(233,1058442131243597990),(236,1035945570160394329),(237,168232929878034),(238,111225603109568413039984674),(239,100617462112370),(240,43435675926542),(241,8523413693231168676015),(243,102266662445171),(244,8523229028602338467990),(245,66497783087353573571510412),(246,616564265231618840321659682931),(247,117659959279639),(251,247724370401951767),(257,1585320401054597152),(258,12618117929805699014681),(259,1040449725315334286),(261,121510397894859),(269,164715609238867092016240209026819557736482),(271,25841274978329),(273,544961395582771217),(274,1058472918307430542),(277,986402131404865678),(278,544988887064698912),(279,15975272211790069760031),(280,123709286916241),(285,1013431426891784399),(289,544983938725650465),(295,123698749366295),(298,8486434619096562925727),(300,12987052816778924843040),(301,1013430326775996573),(302,8302021240799134081227),(304,8301854575166589493271),(305,1558296054712647754),(307,2028456387322359838346025126608914),(308,3514715),(309,12027664488512367419398),(310,12027736546106405347334),(311,827042477460455760500823244872),(318,126458401571015),(319,119309226369078),(324,123709890822301),(326,8670956116774760177821),(327,1008923978100318286),(328,15637995687),(330,1008925627570028688),(331,98967926169768),(332,6494010606653822582924),(334,2454438987316287456170293789524002),(337,54978668748840),(338,936862531476611143),(340,1008885487341592592),(341,32040223946947669793529928),(342,827043686533867342118183862342),(344,97863179329587),(345,116562259992721),(347,927808049665204302),(353,10604478497),(355,1630361895557537869),(358,129207784661199),(359,1855536377958367264),(361,113813212414094),(362,1585320401323032608),(366,1585320401323098192),(367,355810211233259546),(368,11437373169657520209951),(373,1504246261309063238),(374,1504246261309063182),(375,123707273224246),(376,1504245711217672206),(377,1540278906820018198),(379,53332488683552),(388,129207382007967),(389,10604380193),(397,120410416414877),(399,1540279456911474710),(401,1058466322848104590),(403,111829918476946136319320103),(406,1058466873409724530),(407,1058472920589369458),(409,481935193746874447),(412,14942313105852063088706),(414,1558295504352788506),(415,916177787583101432530488442964),(416,18943588250979731433760804757630607382),(417,986406528108871734),(418,118211795902578),(419,120410819158130),(420,120410953375858),(422,117661972979827),(423,17594266599438),(424,986403781008228509),(427,247616118444883924500303011846),(428,15938383244286520385567),(431,123709756727503),(432,11437526309087280939033),(435,136355885293748),(436,2066251526631850164238),(437,7785373773),(438,127008090284239),(440,8486322008206566809616),(441,1585320400987529296),(442,3579064710501329395744),(443,136354475016249),(445,8302016736099458162803),(446,66528171720760),(447,30790016974870),(448,544983387359035417),(449,66528238829624),(450,1121523315238363340),(452,1121499123901980838),(466,542281209391555010140188172302),(467,136353266909241),(475,1062978720179241074),(478,136905640812658),(479,15033565217),(482,32342566095827116572925966),(483,432),(484,986391135013560435),(487,8080493622092751953943),(488,420),(489,13208332681419566997542),(490,128656685768782),(491,416),(493,123709890977992),(494,428),(495,134155586650226),(496,134154512908402),(499,986403780672307293),(503,129208120270962),(506,15705333875),(512,1008906381753581615),(513,129207784677578),(514,424),(515,8296332496021207130562548075782162),(516,17594266632214),(517,1504253408134668358),(519,15033909281),(520,124808731189362),(521,1585320401255530513),(522,12618090908207934595091),(523,53332220182560),(524,29319845686869884500394006),(525,1117016964482875506),(526,54978870100011),(528,7181500496),(529,123705729720470),(530,517972787932479526),(531,136905641074802),(533,986406529451376754),(534,927794854787211312),(535,15436898419),(536,7785513052),(537,66524144861216),(538,58829174079505),(540,7181303856),(541,53332488618016),(542,26391433527334),(543,1017933926604423282),(549,194620672491619),(550,194621209362531),(551,130872971697813208642543630),(553,15705358563),(554,1058473471284658290),(557,1666451723256750181),(560,916150590515426508145647042576),(569,8154429267762761384050),(571,113260301500449),(574,986404327475306610),(580,1040455772025577647),(585,932332544577454225),(586,123155973906465),(589,13282196222757367775272),(592,247724369865023502),(593,1049465171444301974),(594,136355079848104),(596,129207784661167),(598,47834259308566),(599,522480784801194034),(600,463901001410535438),(601,1062978720179503218),(603,986407080079966322),(607,991329),(609,71032730740451889146880014),(615,9187460451637516640371),(616,15906472108),(617,4427691511731091611682),(619,8338914727845095194738),(625,1360182754641494030),(627,8486340044054076768371),(630,932341891298746414),(632,837770147146154099),(633,255041945181199821217651351566),(635,1058472919716937842),(636,571996610391591634844800704626),(637,648584874647511056),(639,1657391190238683153),(647,1675405039932162132),(648,1017928976990388338),(649,120410953048178),(650,1013423729169260689),(654,927828394321231905),(655,544984488548368416),(656,986407080079573106),(661,436899196801646618),(662,15052993577442286829634),(663,1121520564311597170),(669,69823399137573463825432678),(673,1751936541212688390),(674,1666398390298755122),(675,1769950939722170374),(676,7785504860),(677,213311967002658),(678,4206308036808745959442),(679,1823994135250616326),(680,1842008533760098310),(681,224856839094306),(682,129204428857489),(683,1896072624640409638),(684,571994494476331470455060152434),(685,3514655),(687,16643465271),(688,102266795450391),(689,1017933376915914866),(690,3449113),(691,513446644826726406),(692,3383583),(693,26297162157928485549760526),(696,3547423),(697,129207784308911),(699,9150602974692983881842),(700,14499591248083033849922),(701,123155906789409),(702,69823841881953629843873951),(703,3186983),(705,15033679905),(706,3186987),(708,3350827),(709,3383599),(712,846820508149126327687409426454),(714,3547439),(715,3186995),(716,1666430276136091730),(717,120957755957396),(719,129207784571087),(720,9150625516333104226419),(722,7748434218219788238904),(724,3350841),(725,10551929453568162258970),(727,66527433523256),(731,3547457),(732,616567892599378012461369319538),(733,4021768550024229486626),(734,3187043),(735,6863017558368448749683),(736,3187015),(738,15052993570294320398402),(739,3219787),(741,3318087),(743,63229100089386),(746,10671595665),(750,3514703),(754,396364600662482975),(755,846820507706404471567714803734),(757,53332220174368),(758,544988887131815968),(759,1441182120482701337),(760,66527366348848),(761,96768432914478),(764,129206173704365),(766,8523413677836462268531),(769,48384350666774),(771,122408203798455938494070850),(772,96768164479022),(773,990912328974811250),(778,12550856818),(781,8523382168583667310797),(784,121510733004833),(785,1040450275608436886),(786,123159127916625),(787,10552181678238582693913),(788,12215115830),(792,123314123386405014953541657),(793,554663031952743786333545431062),(794,3416427),(796,3481963),(797,1445708812874612768),(798,14508844018487257410486286),(799,1035951066443358295),(803,10551929453568162258958),(804,129204361674911),(805,1058473471284396146),(809,3449203),(813,194067560792096),(816,66194370657973198062354454),(818,17044175241230),(819,129206643695786),(820,986405979695562867),(822,15839617250),(823,120960977657970),(825,1657391190574424112),(828,136351656050720),(829,136355079848117),(831,1661872248266997774),(833,32039412254177977467813894),(834,123157516910649),(835,3689646075959501275142),(836,2028466290842674116885172300431366),(837,12765664862997775466522),(838,96217939026070),(843,12482715703),(847,936862535234707471),(860,30790016876566),(872,100948589850123809736286222),(873,70730646877534465519370282),(876,1630431714076123171),(881,13208413755560050876454),(882,515045622238861879591110434838),(887,544988886594871328),(888,30226724537062932370300962),(889,30239724142617),(891,986402681496395916),(903,1008919578711621664),(910,14351864157160289329175),(919,517963990832963606),(921,3758489632),(922,12214255649),(923,8486340043495864393742),(924,202317320953873),(925,103367400792108542871592982),(928,981863890114289745),(945,1117015867253014617),(973,8265136754352538648718),(976,6979977264),(1000,7505070978810781734718419558088734),(1003,12322906976431257542670),(1006,120410080755805),(1010,202317387915281),(1012,113813011112078),(1015,1288077324264357913),(1016,202317321011280),(1020,1058459725644292241),(1022,3758481440),(1024,63779392602162),(1025,10551893420373029634070),(1027,1121523315976560841),(1029,355810211233259542),(1030,486447589735653418),(1031,1585320401255989280),(1032,12148154542),(1034,58830449360938),(1035,614082943732224436972640526350),(1038,29319698112917294823981078),(1039,53332421574688),(1040,1585320401322639377),(1041,4206308036808745959447),(1042,34458075460063491642376224),(1043,1585320401054588960),(1045,711647912471961630),(1046,3481959),(1048,53332421509152),(1049,123314123386405015691821122),(1050,136354475982937),(1051,11142671169219251716110),(1052,6863017558368784269427),(1057,12986944724889504055321),(1058,463919145969901590),(1062,12987489665942444179488),(1063,11142297321521979711530),(1067,963883576465236046),(1068,122406174417886809864421391),(1069,175925618925600),(1070,66528171884636),(1071,129207784538284),(1072,136351924559927),(1075,113808983597131),(1076,120960977592518),(1079,123155906691105),(1080,981884780364947479),(1081,477436538968670242),(1082,15772115098),(1083,968374535870169230),(1085,16644522041),(1088,129207784562863),(1090,544999332492271641),(1091,896331460222980056011221336171),(1092,3209981194295912431641),(1093,1044962122311065775),(1094,932341340871843994),(1096,3514721),(1097,36573806387904480635379734),(1099,3481935),(1100,1396146123604959254),(1101,3449143),(1105,10537361498),(1109,1040449725382910154),(1110,136351925583929),(1111,8486484158686758821927),(1112,58830382293040),(1113,8265069173412978876431),(1114,3481903),(1115,1008926173902381086),(1116,74961887246175770012672032),(1119,1035951070201561121),(1120,3383607),(1121,8634112177563386011744),(1123,3449175),(1127,202317320814639),(1129,1040432131183337622),(1130,12618036865563303231567),(1131,113810192195741),(1135,14315123807345938333762),(1136,1067482319471370445),(1137,13577857567431432994846),(1138,120960977592474),(1139,96218006151322),(1144,1532082),(1146,8486511180284925698087),(1147,120407194779790),(1148,96217939001494),(1153,1035883995227152407),(1154,3383631),(1156,8486322015906839584791),(1158,1540347076943732758),(1159,968388282987126926),(1161,8486213898727913283599),(1162,13960339654),(1163,136350045511710),(1165,311),(1166,1040432130981970062),(1167,1040443126635159694),(1169,202317387923503),(1171,1116979574979878942),(1172,15033663521),(1173,1053968769125081187),(1174,8633787858466026315806),(1175,8634112154473641828406),(1177,96218408771726),(1178,119852807692343),(1179,990879889489084561),(1181,14698119323),(1184,3481969),(1188,123159598211216),(1189,95667175751712),(1190,990912328974655647),(1192,136350046027809),(1194,30225580672271335360290833),(1195,1932092624492707862),(1197,102816753819802),(1198,129758144356527),(1199,13208332681418425950255),(1200,247613398103517356855681761286),(1201,3689646074309831180294),(1202,837748151007035408),(1203,1116979576859156510),(1204,3416435),(1207,1040450824827379878),(1208,15772434587),(1209,1058466322848465038),(1210,15772434575),(1211,2029367053930090143766),(1213,8523413693780991590574),(1214,1666447868322136114),(1217,909812896971366493),(1218,15772115103),(1219,12148154512),(1221,129207784538314),(1234,14698365083),(1235,1013428127551529110),(1237,202317320814640),(1238,3449191),(1240,1040449725315760270),(1242,13960339611),(1249,968388282987135177),(1250,118211594494102),(1251,120410617782426),(1254,12618090910408166268998),(1257,13872496542212252172313),(1260,990912325283471517),(1261,3023159),(1263,122407096840658888262115334),(1271,936862535235256395),(1275,166029410222094),(1283,123705729695889),(1285,129207784546474),(1301,53332421525578),(1302,127000640020519),(1304,14765744338),(1305,120409074057375),(1306,199018786078794),(1309,252563344724350999822212415494),(1310,1040432681274695830),(1311,1040449725517127830),(1316,1612355193965133894),(1317,927841585306673206),(1324,1657384043413250121),(1329,3984965147614998290464),(1334,927828394320977935),(1337,1711434386572664924),(1339,129758144053347),(1340,1819509228327788578),(1342,1666456668710273139),(1344,113810125045910),(1345,87971601817742),(1349,16644489273),(1351,3514711),(1354,3547447),(1362,63140763971218915807341201539184787522),(1363,224856839168034),(1365,129207382007965),(1366,202317388120111),(1369,120960977551517),(1370,1585320401323024416),(1372,203417369329699),(1376,1121523315976364201),(1379,1630361895557636173),(1383,8560329705972183711912),(1388,12550750365),(1395,202317119479885),(1396,8117522254519789109388),(1406,127006881923177),(1407,129206576603278),(1408,129206576603281),(1413,12550791325),(1420,108202661326189092844003375),(1421,2029358041783033077782),(1422,166029410254886),(1425,129206173646957),(1432,12617969311018801094687),(1434,1504255607157899278),(1440,136351924822103),(1448,128657893728352),(1451,120409073991839),(1453,119857237205085),(1456,12550619279),(1457,12550668447),(1460,123159933321309),(1461,128653464543262),(1465,1657391190574424111),(1466,179776862355490),(1467,86865244250142),(1468,100066161795102),(1470,222853085791429195569276534799),(1474,8523233530552564129959),(1475,9150625516333104226454),(1478,74961924229792541808378024),(1479,6863017556719449718934),(1485,11812593830),(1488,7600878300365559554063),(1495,96218006151325),(1499,1013406134097330321),(1503,1058472370632253582),(1524,842273747780321437),(1526,136899801645086),(1528,15772434607),(1529,711647909250457630),(1530,1117019716348993711),(1532,13960339627),(1533,8486430102296889712670),(1539,8486430115490425069607),(1542,117660227715095),(1543,1035883993079472151),(1548,9150620988537844391975),(1549,11437373169657520111647),(1552,23878056036510077672480790),(1554,126454441230369),(1559,129758144454826),(1563,3579082724899838877728),(1564,12027736552154121953286),(1565,127005875372207),(1566,11143175551486863466534),(1569,30226724577590381214236706),(1576,1117005969499996217),(1578,1053962166686457949),(1579,936862535504150543),(1581,108203104088588605979025455),(1582,13873068562593491091512),(1583,9150625516330889363624),(1584,927843788423290895),(1588,136351924887641),(1595,129207784521915),(1600,1040455771018895529),(1601,117660227215449),(1603,968374535937319057),(1606,2031713),(1607,136353804664921),(1610,9150625516330956480680),(1620,11745411121),(1621,8671005662968670707854),(1626,126458200187035),(1642,120410416078998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b603880290965 0x3b425c825709ed 0x77c567411780e2 0x652093c3ef0252) (w 0xfbc3258127170a 0x5c40948b8e824f 0xfbc0938291094a 0x15dc0948b8c82bb)) (q (w 0x2fc40c7815d0836 0x14fc0b282790716 0x3b425c803307de 0x4aa019c11700e2) (w 0x1c603880ed0972 0xcc1f788e100cd 0xce08b80ed00e2 0x1c60018085010d))) (q (q (w 0x21636087ef0f11 0x21e0e381010e65 0x1112076c3ff0889 0x244c60341178462) (w 0x57615d842a8257 0xc7a0b0c10f190d 0x159c100416986ae 0xc2b88a950b56)) (q (w 0x5e624f864a82e3 0x1834101874105ed 0xc64154419780be 0x17c3068197109a) (w 0x70e40f8750832f 0x7f6086865b1041 0x97c13b85e501b1 0x19c19786228407)))) (q (q (q (w 0x79433d8126848f 0x106c0948c5e8493 0x282c16b818d0492 0x14441a2824704a2) (w 0xd141c7424987de 0x922123c32f048e 0x91c1f782d718ee 0x70453684c28493)) (q (w 0x5cc125c06b0c4a 0x106c09981271902 0xe41f789750066 0x7c42cd86dc824f) (w 0x21dc09381df07be 0x25d400d84730492 0x63c25982db0b3e 0x94014818d030e))) (q (q (w 0x49e1f782471416 0xfbc560852f0265 0x59c07b824a82e7 0xcc099817902c6) (w 0x58e1f7897512e2 0xef41ef81eb0db9 0xe416d817302c6 0x63c1038473097a)) (q (w 0x6c15c818d030e 0x91c505897112ea 0x282c289812707de 0x1ff2093c3ef048e) (w 0x1d4c006416398a2 0x1140d5811d03ee 0x101445a83c71016 0x68c0b841678006))))) (q (q (q (q (w 0xd3c1e387330082 0x2c51d41718132 0x1024256839b015a 0xc19b872f069e) (w 0x75428283de82e7 0x98c205896082f3 0xcdc1d083990d12 0xf4c39241878006)) (q (w 0x1e8a091c11d0246 0xc13341df8c7e 0x7c61598b0083d7 0xe3402680cd0529) (w 0x98a066c30105f2 0x63c064424786aa 0x180c17384168193 0x92e09f83608493))) (q (q (w 0x181a126c0030d0d 0xc2a742678006 0x9e6001855084eb 0x237a148c0030671) (w 0xc2e242958006 0xaa600185788537 0x151a15cc0030a85 0xc20342c58006)) (q (w 0xb5e0018aa485a3 0x277a16dc0030b75 0xc4b142e78006 0xc3e001852c85f3) (w 0x1c7218ec00310b1 0xc057432b8006 0xce60018566815f 0x321a2c00316f9)))) (q (q (q (w 0xc318400d8006 0xd96001883286c7 0x1bc2023c003008d 0xc4aa43878006) (w 0xa76001829c871f 0x310a002c0030009 0xc0a043918006 0xe00183408283)) (q (w 0x1852130c0d104c1 0x641f443418792 0xe7615e80bf19aa 0xe3a1d1c6151349) (w 0x1bec34886e90dae 0x6421d6c0390586 0xac37b806b0326 0x7c4031802d0526))) (q (q (w 0xae15e804d0566 0x185421d83190d35 0x185401586150ece 0xfa41a3862107d6) (w 0xae1ce82bd07ca 0x1854031c0590759 0xe7401580a3009a 0xac18d86dc8057)) (q (w 0x9cc48a402b8c2a 0x28c026806280d7 0xaf41f2802b07fe 0xae1d1839d0c2a) (w 0x8aa031c01909cd 0x1b7405c82bd00b2 0x94413880cc8323 0x18c066c2bd06a2)))))) (q (q (q (q (q (w 0xac15e86690056 0x13441b40638172 0xaf43344193806a 0xae36e80b90056) (w 0xd7404081190195 0x334026801700ae 0x26c41b681af1156 0x2e40c880630056)) (q (w 0x8aa00bc2bd0dba 0x30c015c2bd16c2 0x2e449d4017802e 0xaf402c822b00c7) (w 0x2084342894a8103 0x21ba061c3dd1122 0xbd413e80fb01da 0x28c02b80f9009a))) (q (q (w 0x28c02b810a819b 0x3341ff88688217 0x15c02680fb0216 0x8ec03540cd8146) (w 0xaf41f2806b87b6 0x15c02680cd10de 0xd7c08540cd8146 0x12c438540cd819a)) (q (w 0x205a085c6f917e6 0x5c29f810b0382 0x13401a80810072 0x15c472806b019a) (w 0xf6c11d89c30146 0x138a035c2bd11ca 0xf1c2ca80c306e2 0x28c02680350072)))) (q (q (q (w 0x5c040806b019a 0xaf41f283eb035e 0x2fcc00f837080d7 0x7e02b804d0326) (w 0x97c3a3856b0df5 0x15c01a80810ab2 0x5c06c80cd0146 0xfa4198806b0cd2)) (q (w 0x7c39b406b857a 0x20401c83c70b2a 0x1ac00b80a3006a 0x2641a740178056) (w 0xae05c86da803f 0x3ea00bc063002d 0xd241f14063864a 0x20615c829480d7))) (q (q (w 0x28e0df803f0351 0x255a05cc40b06c9 0x22141bf83dd09ca 0xd5a061c21d011a) (w 0x1b72066c2810596 0x42e05e80fb8162 0x46639982210a95 0x14420c8c0fd0d79)) (q (w 0x41437d419387de 0x6fe1f5813a835f 0x298a0f8c30d0749 0x9940f0422b898e) (w 0x6360c68c2e83c3 0x134a11dc395082d 0x183412288270516 0x7a451e427d8b5a))))) (q (q (q (q (w 0xa4e553829a83d3 0xaf61a780430009 0x186213ec27d09c1 0xae40a042f5801a) (w 0xbac176800b0506 0xf1a175c0ad0796 0xb142e44319801a 0x6be0d78766858b)) (q (w 0x6d40db816b052d 0x6d649b830a82d7 0x24a20dbc39506d9 0x5b400a42978baa) (w 0xefa00ac06900da 0x41c34d4069852e 0x3a2036c0690022 0x1b603681078baa))) (q (q (w 0x4403680fd0df5 0xc2a036c06d0b06 0x641c6416d864a 0xe200cc9a704e2) (w 0x14fc2c1427180a6 0xa240b68444852f 0x160c00c82c301f2 0x10dc0da82c28033)) (q (w 0x662c180f90032 0x6405b80631369 0x2daa00cc58300da 0x21740ac842f0192) (w 0x3f406583eb007a 0xc2c016801112a2 0x6403680f9016e 0x6616185830a7e)))) (q (q (q (w 0x1cd404181d106fd 0x3e403680f10136 0x26c39a82170032 0x4400c80f901e2) (w 0x3e405e80f30042 0x24a401ec06d0032 0x6600c803d092a 0xa6201ec2170d71)) (q (w 0xc62031c1291022 0x155c1e8406d8382 0x170413640bd8436 0x2b420440c9852a) (w 0x2400584248197 0x2441bc82d081e7 0x5b613281de82b3 0x2c6410081d50561))) (q (q (w 0x9241a741b5827e 0x2c165816883a3 0xd3c17b8a8f0502 0x1eac1ee86030812) (w 0x1cbc38f87ad0c66 0x1e3c38d80cc82d3 0x2c0e882f7082e 0x2a3c18f8409069e)) (q (w 0xe2066c60307ba 0x1a0c34541d183c6 0x78e1ee82690a56 0x208210dc5fd1929) (w 0x50615c80470282 0x2e60ac80b91569 0x1b6a0acc317082d 0x6fc222424985de))))))) (q (q (q (q (q (q (w 0x2734256839501a6 0xcdc1ee8a8f01f2 0x47c08e81ac837f 0x2640b9876684db) (w 0xf5c4b48ab90e8e 0x28f2140c0d9066e 0x2641e7416b82d6 0x5440f4816a8533)) (q (w 0x38c041803502d7 0x7a61ee855b0812 0x362158c0fd0d89 0x22b41be41b7836e) (w 0xdc19c42cb8ee6 0xde1a7840906fe 0x9120d3c059034d 0xb460a885b71952))) (q (q (w 0xe20d3c277034d 0x20c2177c2df03d2 0xc663b08767061a 0xe427584470435) (w 0x2b40f9880b057a 0x29f446942bd85de 0x37403680390436 0xbbc28382bd0106)) (q (w 0x1d843b983d712d2 0x102215ec7690e2e 0xcac137885d0796 0x125c26c84d504ce) (w 0x148c092854b0b9a 0xb2c283855306d6 0x17c2ee81c50cc6 0x1d1c45683dd0866)))) (q (q (q (w 0x1da438b87610ee6 0x99e3b2846b057a 0x9be1ca836d0ec5 0x1d9c137887b0bd9) (w 0x261c41c42bd8ee6 0xe410981511876 0x1da434d838f010e 0x12ec48e431b8e2e)) (q (w 0x145410d805307ea 0xd4643d87fc8657 0xc6c195835f8072 0x1d9a15ec267057a) (w 0xc6e3b988ad0bda 0x11ac140836d072a 0xcae15e826705c6 0x17b21bcc26f0635))) (q (q (w 0x1d3c1168219036e 0x99c19587b70f56 0x9dc0c441b7857a 0x8bc2fa418986da) (w 0x36419b809905e6 0x14c17f806f04be 0xe4043869b064a 0x1dcc3a388ad019e)) (q (w 0x1d9413382bd036e 0x2c1cc80c8836f 0x12b439780e70506 0xb241e385711006) (w 0xcdc1ee8269067a 0x6440db40c98276 0x6de186827c81cf 0x462116c3190ec9))))) (q (q (q (q (w 0x113430f85bd154e 0x1da43b782a7146a 0x1d84019846b0db2 0x8b41eb87730c6a) (w 0x5aa133c76501ce 0x9bc40f409f813e 0x1b920b5c2670ece 0x131c4d580830606)) (q (w 0x88411e8a3d0546 0x1da40cf82d10426 0xf1c02f86410ede 0x5ac019877306be) (w 0x13720b5c0e704ce 0x1d9211ec45d08be 0x1534170416b82d6 0xa7c03780a701b2))) (q (q (w 0x71434d851500a6 0x10cc0438039152a 0x22b40678379078e 0x1da438b87730e8e) (w 0x1d940b5826701ce 0x12c04f406f8322 0x14e029809e8097 0xb5200ac02d0029)) (q (w 0x161a073c30507f2 0x2a9c187416b84ea 0x17ac21d83a90a3e 0x1d843b98767061a) (w 0x1bba133c7690e2e 0x177c59a426f861a 0x704261800d053e 0x1c5c3b480d118c2)))) (q (q (q (w 0x2ac1774275861a 0xaf6022806c8547 0xf92164c3ff0db9 0x15043b082c90546) (w 0xa8e03782c100de 0x112c19f83530461 0x3d430f85e9088a 0x194c36e8aa70d36)) (q (w 0x1ccc0438507072a 0x22b416482cb07a2 0x1da438b87610e8e 0x1dcc03785410782) (w 0xdbc23584a70546 0xb860eb834485a3 0x264204834f06fe 0x1c5c3b08747115a))) (q (q (w 0xa8c16880d90782 0x82c0b242d180de 0x82e1f783fb0806 0xd62177c3470325) (w 0x3d4222822f072a 0x24c34d82310dba 0x82c3b08747115a 0xa6417781650662)) (q (w 0xa8c1f784d701b2 0x5c2a0806f05a2 0x3442c1809380de 0xb0c1ff8aaa81eb) (w 0x1bc068809301ea 0x3d61c584f08127 0x5963b0826f0ecd 0x318401c85131239)))))) (q (q (q (q (q (w 0x3441a483a5006a 0x37c06c422f8ec2 0xb7c0b880830156 0x1d843a388ad1016) (w 0x9be634831a81bf 0xa8e20480ab0cc1 0x1b2168c11d1639 0x3443b4871718c2)) (q (w 0x86c177c03905bf 0x14210dc09307ea 0x1fe1fd83fd00fe 0x104401a817511a5) (w 0x2ac1f283e3123e 0xb2417781e917ea 0x5d6037821b0a82 0x16540688c6113ed))) (q (q (w 0x12c34d41e9878e 0x8fc14e404b8032 0x70446781bd060e 0x1d843b9876f098e) (w 0x86e02f86410ed2 0x12c01c81e9023a 0x24c0ba80d10202 0x1d82025c06f002e)) (q (w 0xd3c204871705c2 0x1dcc10c824f06fe 0x1bc1e086dd001e 0x76a007c04b0a82) (w 0x165c0af81470002 0x20940e2854b0afe 0x1d1c45680df0866 0x11ac3b487170ee6)))) (q (q (q (w 0xf4444d800f00de 0x1ac06c40018096 0x37e12e860a801f 0xb2a080c04b0e8d) (w 0x42d080d91682 0x12e049804b07ea 0x1fe1b6807f01bd 0xdfc004807b008d)) (q (w 0x5c41a78409006e 0xb8c3b48717104a 0x1fc06c88610132 0x1504037804b0202) (w 0xd9a000c1910002 0xcc425283e10252 0x25bc1018b31090e 0x226c0ea8c1b026a))) (q (q (w 0xf741e8837f151e 0x61a004c3950132 0x24419b88d504ca 0x11e04881e2806f) (w 0xa52025c1c703f9 0x1be05382b9066a 0x1d9a03fcb7504d5 0x2fc401c40a7991a)) (q (w 0x198c43d852281bf 0x141c3b6805f091a 0x2ad2080c0010ee6 0x19a0a3c30d05d6) (w 0xcb20afc2b3121e 0x1a6a0bacab507d6 0x21c0dc80390aaa 0x61e43d87330ffa))))) (q (q (q (q (w 0x20320ccc1990071 0xb7c2638673083a 0x1dbc3b6876905c6 0x1d943b9805f0c82) (w 0xc0c443869a83b7 0x136c0dc81c70072 0x131c246867316e6 0x1db43b981db0ec2)) (q (w 0x18d402f86410ede 0x61e0c3800107ae 0x1ac25f82c90ecd 0x25c057406b8ee6) (w 0x1d61e0800300ea 0x36403a80170ec1 0x4040c380ab00d6 0x1ae000876d0e2e))) (q (q (w 0x27141c9801704f5 0x29e408c40758692 0x303208cc31d0572 0x1ac204808300ea) (w 0x406881870202 0x1f4c39d87b68003 0x60c8800080d7 0x6406c83a10485)) (q (w 0x8c41ca80ec80eb 0xf8c1988347063e 0x36407c80ab01a6 0x32069c3ff0032) (w 0x1d82080c59504da 0x7141224187861a 0x13840dc8c3a8323 0x20c43b241c58916)))) (q (q (q (w 0xab20f1c18703b7 0xaa4141828b0fe2 0x8540c841e98b8e 0x2e6c2fc81d28323) (w 0x54407a814d0582 0xb5414f87dc829b 0x342ef861905da 0x7c40a680390382)) (q (w 0x53638b87690002 0xd463082250071 0x61c3b080d1029a 0x97c33f414d845a) (w 0x7164458489038a 0x704467800d0c99 0x1da40e28039001b 0xf9c11541d38e2e))) (q (q (w 0x247c24580f5004a 0x5444458489123a 0x74c01a8c610072 0x3440a6876f07ea) (w 0x9611681870ec2 0x9407acc83082d 0x9d40e84025830e 0x234a0a6c76107de)) (q (w 0x7140f8841108fa 0xd404f41c581a2 0x8bc3b080d1038a 0x318400641c5830e) (w 0x5343b781c50072 0x1c5c0c38025045e 0x3611680d10ed2 0x9e2012c91f0071)))))))) (q (q (q (q (q (q (q (w 0x102402183570272 0x2b1c1b1807101ca 0x12a41d5876f1256 0x1c5c3b4842f0d7a) (w 0x156c0c384170876 0x18d41e8865307ba 0x10e16f83d70072 0x10a038c2290b7d)) (q (w 0x10e3b0822d001a 0xd2455a83eb1461 0x183411680430273 0x2e42f5414d80be) (w 0x1db40c382650006 0x177402f860d0ed2 0xf444d6812307ba 0xf040a680d90173))) (q (q (w 0x1d841168043001a 0x190413e400d8ece 0x343a3404380be 0x1b741f58aaa8247) (w 0xfd402f860d156a 0xa2c24d414d8ec2 0x18b4254876f0842 0x2ad401c83f703d2)) (q (w 0x61c16f80e70322 0xf0428d87690e1e 0x190430685ad08d6 0x5341ee85dd00be) (w 0x1d840918001045a 0x10c55383648247 0x1da438b818701ce 0x334073c05f0c1a)))) (q (q (q (w 0x1dba066c7610132 0xe4424784211556 0x64455a86dd07d6 0x1da438b876d030e) (w 0x1d1c02f860d0b5a 0x3411681230ec2 0x10641f5866e8247 0x109c02889c70156)) (q (w 0x12dc041847b0b72 0x14626b83490a42 0x271c04480ab1039 0x1441ca81a10d7a) (w 0x8b41a18349030e 0x1460008123001a 0x26415180e70ec1 0x11ac02880d90e8e))) (q (q (w 0x4006822d0a36 0x36414c800280a3 0x1d5c3a587150686 0xed429d40038782) (w 0x16ba044c46b06da 0x1e62073c13515fa 0x30c35e414d856e 0x68618982d68187)) (q (w 0x3a0acc3a902b1 0x51c1f587650172 0x1da43b085eb156a 0x177402f860d0e2e) (w 0x9aa007c0ab07ba 0x26404a808f058a 0x1040eb824c8173 0x226c1a78201028f))))) (q (q (q (q (w 0xce410041c587a2 0x384072813f0082 0x149a070c571152a 0x1344b940e5843a) (w 0x74e19b8a2a83a3 0x1a6a0ebc41306e1 0x182a0f4c7650826 0x7c630d82af05b2)) (q (w 0x7f605f82c10cd1 0x222101c8310e9d 0x3943b94225899e 0x123405e40e58d7a) (w 0x4fc3b487170ee6 0x323c0618772817b 0x60401c40c381b2 0x5460a880388303))) (q (q (w 0xe2027c04f0071 0x16c01c405980b2 0x7260e4803880b7 0xe2114c6490071) (w 0x67c4bd422b8ff2 0x8c648e8038845f 0xe211fcbb70071 0x239c01c42438ae6)) (q (w 0x93647c8038848b 0x552127cb0b0071 0x223401c4155833e 0x9ae440803884bb) (w 0xe20a5c14b0071 0x67c27c426d92ba 0x9e65d7803884eb 0x138a089c1130071)))) (q (q (q (w 0x72c01c427b833e 0x5fe0bf80388397 0xe202ac0550071 0x24cc01c427d8d1a) (w 0x5be0b780388507 0x18a0c6c18d0071 0x1c401c4063833e 0x67e12a803880e3)) (q (w 0xe20d3c1a70071 0x27c01c405380a6 0x27e00c80d88073 0x30a12ac057177d) (w 0x28407840c38032 0xd8214ac01901f2 0x2d040728205145a 0x39a072c7730d7a))) (q (q (w 0x7cc02a40e784be 0xa8e00086fa8533 0x44a0bcc17903f5 0x71c36e869b0162) (w 0xa8c2a081138866 0xa6415142a9819e 0xab62838c5c8533 0x86405e805f0cc6)) (q (w 0xaa404f8299094e 0x50205ec7730eda 0x2b419b84ad0016 0xc8c0b487650736) (w 0x191c04c80ab006a 0x1da437d87670b56 0x15c402f860d0e2e 0x2e06c82e3078e)))))) (q (q (q (q (q (w 0x1c5c3b68873109d 0x5ec03b816a815b 0x7ec0ff8007023e 0x70409f84b1109e) (w 0x7040c880ac8283 0x165402f85ad0ed2 0xd4c1c340ad878e 0x8ac13881db02be)) (q (w 0x1ccc043869b002e 0x2c34b87690e2e 0x2e3b386fb0246 0x1b740e385d50d35) (w 0x2c043c6970e66 0x2c25380ac8017 0x2e05e853f081e 0xb5c16d829f048d))) (q (q (w 0xc0c18b831305fa 0x9c4418881f07e2 0x146c00b81e90eca 0x9a43b487170016) (w 0x64433a83dd1122 0x57e05e805f0b5a 0x78c2d5817501b1 0x22440af8761001e)) (q (w 0x1d9c37d83dd0ab6 0x1584070400f8016 0x2c0f9876d0df6 0x2f429f800f078e) (w 0x129c05681f300aa 0x2e05e853f081e 0x3e13381f306f2 0x15600580930df5)))) (q (q (q (w 0x9e2056c1130ee5 0x2b402a40bd8222 0x1dca007c0c3001e 0x3e061800f019e) (w 0x137202ac0b50285 0x131424581ff13b6 0x19b422a81350372 0x2a2c1c582290486)) (q (w 0x7cc09380830326 0x24c007819b07de 0x28412640ad8016 0x66c05683ef12e2) (w 0x3c0f9800b0126 0xfbc13a8126815b 0x2b606780ac8187 0x1dca06fc3ef01bd))) (q (q (w 0x2a540bc40ad815a 0x192a0a1c3c70706 0x50c2d781350916 0x6410c883507de) (w 0x50e007800b015a 0x2b40a1818b0f85 0xcc10583088287 0x66c05680190286)) (q (w 0x3e0058093001e 0x11ac37d80cd0ecd 0x24e007851b0016 0x2b63b381230df5) (w 0x10a066c4d10319 0x1c5c3b081870382 0x3340a1c7670247 0x146c2358019070a))))) (q (q (q (q (w 0x24a066c00b001e 0x36400b81fd035e 0x2b2066c0cd0127 0x15436e415f835e) (w 0x5c0498019015a 0x15606682b504a2 0x24e3b381d30ec9 0x8b2066c4d104d9)) (q (w 0x33620780cd00aa 0x1a6c1f886970095 0x8ac025c7670eca 0x8b2066c055019a) (w 0x33602a80cd081e 0x60a0b4c6970ff9 0xa7c07783010106 0x259409d80930156))) (q (q (w 0x1d9408683f1066e 0x27c07c82e30ece 0x3460b481af01a2 0x4dc24d40ef845a) (w 0xa442c4862f187a 0x1e84150839b06ca 0x7041f8837305ba 0x1d943b081870126)) (q (w 0x6404f845b0ece 0x18342ca865301de 0x34402f83c707a2 0x2c23584a7019a) (w 0x15602a800f0a36 0x13b41c282810df5 0x1d9402581c90456 0x3c005846b03e6)))) (q (q (q (w 0x5c02a818105c6 0x30f429a83268097 0x1654329858503ba 0xf1c1e8854b0c82) (w 0x1ff40e0821500be 0x11ac25387170ed2 0x111c007851b0016 0x12e02580d1059a)) (q (w 0x71c05a816f0d35 0x2b402186dd0382 0x1c5c3b38761030e 0x3c025846b0a36) (w 0x12e025822d0016 0x12a02ac4c503b9 0x12e007853f081e 0x772049c3ef04d5))) (q (q (w 0xc5c320839705b6 0x20c402f881f042a 0x1c5c3b281c10ffa 0x2c007851b08d6) (w 0x24c06180d90ece 0x12c0f9800b002e 0x2c02580de8127 0x146c23580930286)) (q (w 0x3c29f800b001e 0x4b412b885e8127 0x64c2b181e50696 0x30e2c18092816b) (w 0xfbc16080bf0211 0x2d61f780b4817f 0x2d405f853f0185 0x2c00780930032))))))) (q (q (q (q (q (q (w 0x57a005c04b03e6 0x9c4433400f802e 0x1d9c0f481db146a 0x17c306892b0ede) (w 0x3c00583d70c6a 0x3e2c1800f045a 0x1a6c0bb804f02ad 0x1dbc3b387390b9e)) (q (w 0x17c32081f30eda 0x2007c00f0016 0x22b4156404b8a7e 0x198c0f9853f0ee6) (w 0x1d82007c00f00be 0xba4181803505f6 0x233c4fb825f053e 0x1dbc09f895f146a))) (q (q (w 0x17c320876d1256 0xf444d683c70b2a 0x3c00583d70c6a 0x22431386bc801f) (w 0x15c400786fb015a 0xefa044c767078e 0x5c3b2404f809e 0x22406c809902e6)) (q (w 0x1d9c0af82e3100e 0x2c38b846b07ea 0x14fc00786fb0002 0x3e04386fb0002) (w 0x103c025c04b0df5 0xfac0e68438810f 0xb2c5398241072a 0x19d407c81f30ee6)))) (q (q (q (w 0x1dbc007840f00be 0x3c207853f0016 0x22608f82d0801f 0x1d9a049c4c703b9) (w 0xd6c28740b584de 0x108205fc54905ee 0xe4418b84170516 0x146c2a9865f017e)) (q (w 0x1da438b8767016a 0x1dcc08986fa816b 0x16b40c880b50002 0x7cc005876f00be) (w 0x16b40c880b50a7e 0x3c005876f00be 0xb4c1c2400183e6 0x19040ee400f84ee))) (q (q (w 0x33c0e087fd00be 0xe4416b82f6816b 0xc5c18982150cea 0x70421c87fd00be) (w 0x8ba05fc4c7019e 0xe141b682570afa 0x60b480008187 0x1d43398ae70525)) (q (w 0x1da438b8773091a 0xd5429f805f0c82 0x8fc0418845095a 0x1d8413287e50d36) (w 0x3e40f9876d033e 0x1dbc2638087081e 0x27c005805f0c82 0x14fc07240758002))))) (q (q (q (q (w 0x198c54a8a8f00ea 0x103c02f83c707ba 0x203ac001013e 0x12ac1764087881e) (w 0x28c3f2803f0622 0x28e249869a807f 0xa7436e80b1062a 0x1dcc456821b037a)) (q (w 0x131c21c86410a7e 0x704043804b00be 0x1da43b7800100ea 0x600581f30e2e) (w 0x19a005c0e70409 0x6ec411406784e6 0x2a5439981fb03fe 0x2c1b04075878e))) (q (q (w 0x2a3c1e38a95043a 0x43a3400b87ba 0x3360008628810f 0x1e6c4c3894915d1) (w 0x2fe412e80650236 0xa0c01286090036 0x6e4075401b8462 0x1a6c13885f305fa)) (q (w 0x28d439c8177053e 0x1d9c49584c70b9e 0x17c320876f0eda 0x960cc83d70c6a) (w 0x20c440f8a590341 0x1d9c3b284c707e2 0x19043b4876f0eda 0x1a6a032c05f0cea)))) (q (q (q (w 0x760dc81cb003a 0x1d92067c17f0295 0x33c3b78767003a 0x66422980170a5e) (w 0x7604380a7004a 0x7404381a70071 0x16c00d402580b2 0x740438151004a)) (q (w 0x3e465a82448037 0x7600d85830032 0x1cd400c805310dd 0xa0c12e40258002) (w 0x740a88025009e 0x400d80f90e6a 0x7605e86dc8037 0x6c00e804b0035))) (q (q (w 0x9618182a48037 0x245201cc3510035 0x12e13b86ef0606 0x13e0a9832105fd) (w 0x14e07c88d71251 0x3e402cc8d701d1 0x2c0201cc0390546 0x1a6c02dc8310606)) (q (w 0x1bec3b38765071e 0x10bc16687170ed2 0x57465540cf8036 0xd402d87651146) (w 0xe3c036869b0dba 0x6c37d87690e2e 0x40430c81e880b7 0x7043b48035009a)))))) (q (q (q (q (q (w 0x16c3b3404d8036 0x374023405b819e 0x1d9403681730082 0x1c5c3b486fb0ece) (w 0x892023c01b05c6 0x1d9c02380d9009a 0x11ac25380390df6 0x652023c01700b6)) (q (w 0xfbc560852f057e 0xe4043805b008e 0x14fc2c180390a7e 0x142c14840478072) (w 0x10c452c8313024a 0x131c467815b07e2 0x1db449587fd0eca 0x26b404487690ede))) (q (q (w 0xf443b386410b2a 0x6c023805f078e 0x146c032404d802e 0x11c02dc0170072) (w 0x24c3fe404d809a 0x11ac28d876f0382 0x1654044805f0c82 0x13401c801b078e)) (q (w 0xbc033401b808e 0x6a017c2b305fe 0x14fc2c180390a7e 0x2c4249401b8072) (w 0x6c16686dd03d2 0x1ce405880a2808f 0x1904023876f0dba 0x1d9c1ee805f1122)))) (q (q (q (w 0x21da023c42f0036 0x21c12a80570216 0x11c02d404d8036 0x17540cb4047809a) (w 0x3c06c80170dba 0xe4023801b00ae 0x11e01c853f0ece 0x6c023853f00a5)) (q (w 0xe6056801b8072 0x1d4411680510005 0xe00d80010df2 0xe4001801b0019) (w 0x54427840038df6 0xe60668002801b 0x71c0b0894d018d 0x7b410987330dba))) (q (q (w 0x10ec306839507d6 0x128c04d805f082e 0xc04d8c8d00e2 0xc04d800d0072) (w 0x584370400d8072 0x6c006830d0c4a 0x61a006c0390006 0x13607a80478036)) (q (w 0x1dca006c767001a 0x146006801b02ca 0x48a029c12902a9 0x8340f3805308d6) (w 0x343fe8213041e 0xc01c809b0036 0x32028c0510a36 0x17aa029c01b1172))))) (q (q (q (q (w 0x14e02880530ec6 0x10a02dc01b0ec1 0xc340e086ef0e56 0x34029846b00b6) (w 0x12442d4822680a7 0x1e84421804306ca 0x1ff4167830d0bd6 0x70402f8641047a)) (q (w 0x1654044805b00cb 0x146c1ee83c71122 0x402880d900a6 0x704054400d801a) (w 0x1d9a028c09b006a 0x5840f4400d801a 0x1d8455a813916d2 0x17c3068003001a))) (q (q (w 0x11c11d40538036 0x3401c809b0a42 0x9f45b4400d8006 0x26c00680470876) (w 0xe02680030072 0x192006c053010d 0xf1c44885950112 0x146c02d800107ba)) (q (w 0xc00680d9191a 0x13fc34d40018ece 0x6c3b987610eda 0x1e2c0a685e68007) (w 0x1ac0ec8590801b 0x360d9800d04ca 0x14fc00040398106 0x4441ff89d8808f)))) (q (q (q (w 0x400e82a2809b 0x1dbc0e38434803b 0x14e00d87610d36 0xd44000853f0039) (w 0x1a6c01f876e8003 0x60238000803b 0x6e00d801d0ec1 0x248a00ec5830001)) (q (w 0x281a023c4c50606 0x16e15180a701f6 0xa032c0bd00b9 0xe02d84051282) (w 0x121c2458b2309b9 0x640fe81b304be 0xf7454784051282 0x4d400d8001013e))) (q (q (w 0x8c010808304f6 0x2c454180f1006a 0x250445a889700ba 0x1940e080f9080a) (w 0x41518003014e 0x134019401b80b6 0x29c00d805d00a6 0x4151800300b6)) (q (w 0xc29f801c8007 0x7622385988037 0xc00d853f00d1 0x2d4406d40018002) (w 0x2001c7bf0f7a 0x63c000401b830a 0x13605d80008047 0x2029c0c10001))))))))) (q (q (q (q (q (q (q (q (w 0x2cc000405b816e 0x196119800080bb 0x2033c2370001 0x8d4000406b8472) (w 0x21e478800080e3 0x204dcb570001 0x256c00040a396c6 0x2a65f48000814f)) (q (w 0x2056c24f0001 0x31dc00040b18c2a 0x2de14680008167 0x205dc8750001) (w 0x261400040bd95b2 0x3361c480008183 0x2009c0130001 0xd0400040cf9466))) (q (q (w 0x36e12d800081a3 0x13ba000c1cf0001 0x23c03b8079125e 0x3962e7875681bf) (w 0xb5a073ca4b0405 0x1d4c3ac8313098e 0x3be1ea86d281d7 0x12b4330816d10ad)) (q (w 0x3943ac40f581b2 0x3ee02682c281cb 0x1a82084c17700cd 0x1c204410d88c2) (w 0x1e1ee855b01c6 0x23d2056c0ad01d1 0x2b2089c8af03ae 0x213c095411b825e)))) (q (q (q (w 0x48e0e08b1d0352 0x101408d88b50e6a 0x322094c0ad002e 0x22bc385890901aa) (w 0x2c740d4884f1832 0x27c20288b50382 0x25a400c845b0e6a 0x4a409780ad07ae)) (q (w 0x4a60338177015a 0x1ad2095c109109d 0xb9c092412d8bde 0x7dc00b84090f62) (w 0x64421e884f0246 0x8f403680410b5a 0x22402f86410382 0x48e0848405116a))) (q (q (w 0xc4c14f806f04c5 0x262c41883f1062e 0x5c08187510e9e 0xd40208ba10492) (w 0x1d4c1c7806d0d32 0x9a421781230e2a 0x21cc58e406f87ba 0x1be409f81038322)) (q (w 0x1bc37a87070e16 0x17c20285ad116a 0x24c3e7406f894e 0x7043fe80890256) (w 0x101445a805f0c82 0xd40128ba08247 0x233c51a81a5084a 0x24bc072875900da))))) (q (q (q (q (w 0x48c38a87530eae 0x17c32083d70c6a 0x48e62b86fe804b 0xc0c17281ab053e) (w 0x233c0e08a3504be 0x1c3409f892d084a 0x22d4012870b0df2 0x17c20286350c82)) (q (w 0x2b428d806f07ae 0x5dc03540258252 0x2b429f88f480df 0x4de0ea806e8257) (w 0x4140958201163a 0x22d439a809f0132 0x2b41e8889b080a 0x1c2c5bb81408273))) (q (q (w 0x22d439a84a70272 0x2b41e8889b080a 0x6ac10a81468273 0x4ac60d8b1d0402) (w 0x2640e08105047a 0x190439a809f015a 0x226c20288b500be 0xc0c34f412b87a2)) (q (w 0x28d40d5825f17f6 0x4fc21288cf0382 0x4ac385870d125a 0x18d432088b50272) (w 0x2b41eb805f080a 0x4a40128735013e 0xaf405c81c4804b 0xa1422e811f0922)))) (q (q (q (w 0x1094202882d18b6 0x2c7411e8873027e 0x70442d8089042a 0x22d402f86410b5a) (w 0x205205cc13f080a 0x69412f830313de 0x20b43718a490be2 0x6a208fc035080a)) (q (w 0x5ea094c405116a 0xc8c5d0412b82d6 0x1ac209cc0ad006a 0xec34a86a70232) (w 0x50e0da82f28283 0x51e012842f12e1 0x10220a5c19105f1 0x9405c80ab181e))) (q (q (w 0xc0c09140b9815a 0x233c258829f05d2 0x109412f81c1146a 0x1c2c386892d027e) (w 0x18e402f86410172 0x2e60568147080a 0x16b442d815b05f1 0x24bc1e889ad00be)) (q (w 0x37c3ab87530e2a 0x2e437c8409000e 0x51c05583d10ca6 0x52a003c0ad004a) (w 0x23c06c82070f1e 0xd420485ab0106 0x17c2d680450082 0xf1c2ca80890ae2)))))) (q (q (q (q (q (w 0x2e60d181fe804b 0x6aa06fc22f0159 0x4b4056412383ee 0x48a096c05f0b5a) (w 0xf1c1a785950382 0x7c06c4123815a 0x105461c8b30803f 0x4942e5831d0676)) (q (w 0x16543208089047a 0xf1c02f8215151e 0x1040e087fd07ba 0x19e454a80b8828f) (w 0x13aa05cc55f078e 0x6ac0fa817714ee 0x1ff426285350252 0xf1c2ca80b50382))) (q (q (w 0x1bd40a5c3d10ca6 0x1c23580ad0246 0x4ae09581ac829b 0xc740fa807d1001) (w 0x85429a81250206 0x2d43fe85b70b2a 0x1e3c23583c7004a 0x129c0a680450e36)) (q (w 0x22ca092c007015a 0x146c0e0853f036e 0x2b437f86f508d6 0x2b402f81310c82) (w 0x4960a68125000e 0x11438d83d50169 0x2b4003846b0246 0x2dac05a4123824a)))) (q (q (q (w 0x2b4003813188d6 0x48e09181250dea 0xcc427781f90255 0x36406f8a3f088e) (w 0x23c04c80950112 0xd3c2ca86530106 0x129c05683c707a2 0xfd406f801e812b)) (q (w 0x3c05c401f812a 0xd40038123015a 0x2b41718146812b 0x9406e809501b2) (w 0x48c00f846b015a 0x744415401f800e 0xe5440f84170e06 0x62413b836d0e0a))) (q (q (w 0x2dc01a87e8804b 0x1bd423586d50296 0xaec00f8007015a 0x7d425740958246) (w 0x2d43fe85350206 0x1c0c1e385950b6e 0x2b40128701012a 0x1c1c37a812308d6)) (q (w 0x96253801f000e 0x9400386f50261 0x1b200fc0ad003e 0x2e8405687530e2a) (w 0x9600f86f9015a 0x1be4036802b0271 0xae05687530e2a 0xc4c1cb82ab04c5))))) (q (q (q (q (w 0xfc440f8337050e 0x1d4c015874f1062 0x3641ee826905c6 0x9fc003802506da) (w 0x1d42015c4a7003e 0xae00f802b0492 0x24c24c839104b1 0x233c42d8aad062e)) (q (w 0x16dc1ee88910382 0x131c02f8641078e 0x1c542358751012b 0x9fc1b680d90ea6) (w 0x2b401582490eb2 0x1e00f8007004a 0x8c00fc0bd01d1 0xf1c227880a804b))) (q (q (w 0x1ff41d3802b808a 0x6c09940998382 0x84403580a7029e 0x704015401b841a) (w 0x1ff432080928057 0x2de3ca80a780be 0x11ac015871b0382 0x146c01280ad000e)) (q (w 0x1524285829a8173 0xc5c0ad83910aa6 0x10e422482cf135a 0x1e5402f83d10ffa) (w 0x1e4c3c7871b0f1a 0x1c05c81c10056 0xe4205cc025015a 0x1ff40ac85490442)))) (q (q (q (w 0x1e343cc81450f2a 0x2e4015878f0e36 0x14fc01280ad000e 0x2b404c80068057) (w 0x146c053402b8056 0x7044588bec8133 0x1c343fe8917015a 0x2b4012802b0dfe)) (q (w 0x1f403d8544804b 0x10241a780410232 0x2002015c3d10ca6 0x199a03bc07700f2) (w 0x3c1c289150042 0x2ab2010c02504ee 0x1b203cc45d08be 0x1f61e385950112))) (q (q (w 0xd92048c0910195 0x5ec5a882f70b12 0x52429f84cb0a72 0x70404987a503ba) (w 0xf1c2ca851b0ffa 0x2b402f864100f2 0x2c740bb801e8127 0x1ff410980cd026a)) (q (w 0x7e1e38595015a 0x7544be40b9800e 0x2e1c00d8a3f088e 0x5c22d807c8037) (w 0x20c07180ab0036 0xf441a7855b0ca6 0x1c05c80ad07ba 0x11c260401b804a))))))) (q (q (q (q (q (q (w 0x2b415f802315fe 0x6c01a805f0c82 0x116c036401b804a 0x2241e88653002e) (w 0x8e05683c70b2a 0x11e0e081770291 0x141c01580770231 0x1eaa015c0410f52)) (q (w 0x4ea03ec7b3012a 0x97c25680dd0a6e 0x12bc017825302a6 0x16841e88653021a) (w 0x12017c337006a 0x7cc03e802f0122 0x116c01d802b0082 0x8c1e88653002e))) (q (q (w 0xf1c2ca808908d6 0xbe05683f50b42 0xc9402389b500cd 0x7cc3fe8005021a) (w 0x13c12f84150082 0xf745478035005e 0x5c22d803b0056 0x11ac01183d10ca6)) (q (w 0x16841e385950112 0x9400d80ad07ea 0x2ca002c0b9000e 0x8e217801b857e) (w 0x230c03681c1023d 0x1e43de87bf0f86 0x52017c05f0c82 0x32a00ac325022a)))) (q (q (q (w 0x1ac435184fb00ee 0x10407480150282 0x1e41c7806d006a 0xbc1bd805f0c82) (w 0x5c0568089191a 0x561e385950046 0x45401680630189 0x1a8a016c05b015a)) (q (w 0xb402081410122 0x1b401a802b01d2 0x224646802f071e 0xf44329801508b6) (w 0x8c1e38595002e 0x9405c8005015a 0x1c440258704800b 0x1401280210312))) (q (q (w 0x7400d4015815a 0x194c3818087066e 0x5438083d1002e 0x940118025000a) (w 0x70437a8098802b 0x125c1f9829a8037 0x238c539855306d6 0x6c388822112ce)) (q (w 0x190433a80170e06 0x1bd40e0805f0ffa 0x2b4002870d0e0e 0x6e00a802508d6) (w 0x6ac24780f300fd 0x760e0847508f2 0x7409a80cd122d 0x84c38386f506de))))) (q (q (q (q (w 0x754043401d82b6 0x7438080170fa2 0x165449682e30ffa 0xf4432989ad078e) (w 0x54386801b0e16 0x1c01280ad000a 0x1e2c0648798800b 0x1340848128800f)) (q (w 0x6e1618004802b 0x15ec45981c10029 0x111c0a94015820a 0x14740a2832909d2) (w 0x8602282ec803b 0xe540768303003a 0x3e4256831f04be 0x2acc14f80db0662))) (q (q (w 0xf7454785dd07fe 0x7604f83d10ca6 0xc0c222835d0699 0xa7c00c80f905da) (w 0x4a409b88008047 0x35c01181c1028a 0x2acc1ee85dd003a 0x14fc06d83ff0662)) (q (w 0x1407d80150586 0xa5c0024015815a 0x7540bb8064803b 0x141c0e084af0252) (w 0x3f404f89510d8a 0x140568015003a 0x35c06a80068047 0x116c00e8023008a)))) (q (q (q (w 0x2b400a83d10ca6 0x11ac002809f0032 0x78414f8668800f 0x15ec0ce804d008a) (w 0x5604f8019117e 0x3b4181802108ed 0x19a41a6829f06ba 0x177400d804d01b6)) (q (w 0x6407c801507ba 0x560568007000a 0x25c36680370d89 0x17744a8800d0116) (w 0x116c1ee8269151e 0x6404f83d10ca6 0x165404485830a7e 0x1c0568015078e))) (q (q (w 0x1e0028477000a 0x1a006c5830009 0x97c48a4015802e 0xc2c04f8325037e) (w 0x14003800d0562 0x245c4e94007802a 0x198c00e87110d6a 0x1404f800700be)) (q (w 0xf52003c107000b 0x190408e84df0086 0x70402f843d0802 0x146c03381770c4a) (w 0x2ec00380ad08d6 0xc4c18ab4800f 0x17540bb802901de 0xf74448800500ce)))))) (q (q (q (q (q (w 0x9a001c0070176 0xc0e080070212 0x2ad43734003815a 0x2da41ee88910dc2) (w 0xc029800780ba 0x14443b4003800a 0x7c001400d878e 0x5602b800e8007)) (q (w 0xc00a80a11501 0x85c3594015800a 0x44c21e401b90b6 0x39400d810f0382) (w 0x2ec02c801702ee 0x224400280ad00ce 0xc1e385b707ba 0x56002810b002a))) (q (q (w 0x4d4104806f1639 0x1ff410980cd1502 0x141e38595015a 0x1408580150006) (w 0x5603480048007 0x32341bb40038006 0xe00180ad0ffa 0x16540d481770135)) (q (w 0xe00a8002803b 0x5660388990d81 0x77c1cf81b50d75 0x36407a8661051e) (w 0xf444d683c7152a 0x861328142803f 0x2b4097853f0005 0x1a8411186c28047)))) (q (q (q (w 0x4c03540258f52 0x10f401a817701ee 0x84c06681350356 0x7041e387330b2a) (w 0x2a2009c0ad000a 0x524088817d02ee 0x108a013c1f301d2 0x9c074846b0072)) (q (w 0x1ccc012807901a2 0x2a3c50381c10112 0x19041e3859507ba 0x8c009800d00be) (w 0x3605680050006 0x3402c811101d1 0x12001c0050006 0x42c00180f90146))) (q (q (w 0x2740934003800a 0x2e840228014800b 0x7042d683691182 0xc058400d90b6) (w 0x21403980ae8027 0x1c6c360828f01fe 0x11445985690aca 0xda42d685b10082)) (q (w 0x7bc06c81c110b6 0x250402a83b6802b 0x18f42b6811d02ee 0xc02280311842) (w 0x8e05681c108d6 0x9636082170e95 0x66c05680150046 0x160c001800503de))))) (q (q (q (q (w 0x160c00a40238a36 0x66c05680231516 0x2b200ac003000a 0x66c05681631016) (w 0xcbc08b40238006 0x1341ff8001087e 0xfbc07c82c30616 0x14fc01180030066)) (q (w 0xc00281ef002a 0x163fe80ac8003 0x7040b340158b06 0x545bc8025015a) (w 0x3841e340158b06 0x85c01086cc8047 0x26b4463889b015a 0x3413082488043))) (q (q (w 0x360008015015a 0x1be4385813f00e9 0xc00686f50e0e 0x2a2a006c001015a) (w 0x3600a800d0a7e 0x254461282651125 0x11dc0f7853f1516 0x3400c809f0e6a)) (q (w 0x4c0568001002a 0x1d2c01281708003 0x7bc05680031016 0x1bcc37c400d81b2) (w 0x1bcc12440258d6a 0x3400a8011015a 0x7ac22682c6801b 0xb9c3eb82f10c3a)))) (q (q (q (w 0x1b1409e8333054e 0x18d403d80d31836 0xdfc2ee8a8f152a 0xf1c1eb83c50cca) (w 0x3f436486cf07ba 0x14fc0228a8b0242 0x1cd4185847703de 0x3400c809f0586)) (q (w 0x5405680010006 0x1610b80048003 0x1692006c12d0df1 0xf740ea8a8f121a) (w 0x14fc4a889270702 0x3400c809f03de 0x435a86f9042e 0x60098003002a))) (q (q (w 0x364948049077d 0x2008c0c10001 0x7c0564013819e 0x25dc3a8401580a6) (w 0x75414a80150d8e 0x402980ad0026 0x1b4441340138106 0x177c06c830d002a)) (q (w 0x3e40e0801d0c32 0x22243a84015815a 0x1c40ea80150d8e 0x23dc01a80d9015a) (w 0x4c02980f101f2 0x8442d40138002 0x21341e386110b6e 0x62c18680ad01ce)))))))) (q (q (q (q (q (w 0x1d4447a803c802b 0x5605680150d8e 0xc3407384f31205 0x3dc07c80350362) (w 0x70400a808301e2 0x31a00ac001015a 0x250444885d5007e 0x31545ad858b120a)) (q (w 0x30dc2d685b30b6a 0x76186801910b6 0x14c21580290135 0x744188934803f) (w 0x1b1a00ec019061a 0x7421640218de6 0x704314801f0042 0x4405680010032))) (q (q (w 0x26ac3ac40198006 0xdd430982171282 0xc340e0839f1086 0x7435b8042803b) (w 0x1efa00ec1c1061a 0x7e0e08721014e 0x7c00e871b016d 0x1c00a401d8382)) (q (w 0x3400e846b0026 0x2b4008851b0002 0x1e52003c01901b2 0x1e3c38d878d017e) (w 0x640068629000e 0x4405680010006 0x6400687fc800f 0x405680071516)))) (q (q (q (w 0x23d410b8074800f 0x1c843dc86c70ea2 0x1a006c003015a 0x28a003c11b0a7e) (w 0x4003801181f2 0x402000c0030162 0x17c1e3864100f2 0x4e17a880e800f)) (q (w 0x1b1c36486b70d8a 0x7c403080ad0942 0x3c01a8003070a 0x1d4200ac36d072a) (w 0x1c543a9874f0026 0x18405880ad002a 0xd4001838503e2 0x3e1b68395001e))) (q (q (w 0x22dc382863b0bdd 0x70400786b50df2 0xe141b681f1072a 0x405880ad00c2) (w 0x85c0b8400f8006 0x2009c0ad0006 0x131c05a4015802e 0x2b400986b70d9e)) (q (w 0x132c02080808033 0x20c40658287072e 0x1b1440f80b5069e 0x4c36386c90d6e) (w 0x3fc3a84013815a 0xcc00986bb0e9e 0x7bc06c846b0336 0xc058800f002a))))) (q (q (q (q (w 0x9400c80928027 0x4c1e385950112 0x2c4056800f01b2 0x1b32007c46b0006) (w 0xc05686f30046 0x32c02082f88027 0x1aec3a7834f043e 0x2b400987150ea6)) (q (w 0x23c10a82f88027 0x92405281c28033 0x1e404480190d76 0x21c432085950082) (w 0x17c1e387fd000e 0x70400180b10026 0x2c40568025015a 0x46c00a800f0006))) (q (q (w 0xa22003c0030162 0x24222891504e6 0x1cd4161809f01f2 0x14fc545830b064a) (w 0xc00080b10b06 0x246c60d4009800e 0x2b40048c25027e 0x14fc5458735013e)) (q (w 0xc05880070b06 0x309448d824a8013 0x2435a89270016 0x160c39a853f12a2) (w 0x2c40568007013e 0x14a432540078006 0x2c6c0ea813507be 0xfbc05681c112ee)))) (q (q (q (w 0xd92004c08d0006 0x207c26582150aa6 0x1b1c36280b50ffa 0x5c00486c90d6e) (w 0x2606c846b015a 0x1adc36781c1014d 0x146c2358009000a 0x18a405680c30a7e)) (q (w 0xc00080b1000e 0x1600180b10236 0x17424981130205 0x165400d80790112) (w 0xf1c2d6860d0c82 0x2c431484a700be 0x5c00280ad0006 0x2629f8001000e))) (q (q (w 0x44c0e081090879 0x6c02e84930a7e 0x18342d680030162 0x4003801500be) (w 0x3aa000c005015a 0x340e1848f061e 0x233c1248aad0aa6 0x1d3c3ac821f098e)) (q (w 0x22400086bb0eae 0x190433a859500f2 0x146c058805f078e 0x1400a8003015a) (w 0xc058811b0012 0x70022 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h69 h76 h95 h96 h97 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539050 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1367 u31 31) u59 59),Z2362,Z3738⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u34 Z1800 34),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨(R u32 Z785 32),(R (R Z2010 u111 111) u119 119),(R Z2963 u125 125),Z3970⟩,⟨Z1053,(R Z2195 u59 59),Z3505,Z4091⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1412 32),(R u63 Z2399 63),Z3784⟩,⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z1854,Z2693,Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),Z2042,(R (R Z3092 u59 59) u64 64),Z3999⟩,⟨Z1130,Z2231,Z3575,Z4117⟩⟩,⟨⟨Z317,(R u32 (R u30 Z1620 30) 32),(R u128 Z2480 128),Z3826⟩,⟨Z660,(R u69 Z1898 69),(R (R Z2750 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨Z936,Z2089,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4029⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2276,Z3637,Z4138⟩⟩,⟨⟨Z362,Z1751,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R Z747 u31 31),(R u98 Z1950 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3949 u14 14)⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3385,(R Z4053 u29 29)⟩,⟨Z1268,(R Z2324 u111 111),Z3691,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1381,(R Z2376 u126 126),Z3752⟩,⟨Z518,(R u34 Z1811 34),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨Z795,Z2016,Z2968,Z3974⟩,⟨(R u69 Z1063 69),Z2205,Z3525,Z4103⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1429,Z2435,Z3791⟩,⟨Z588,(R Z1874 u5 5),Z2706,Z3911⟩,⟨(R u82 Z907 82),Z2055,(R u128 Z3108 128),Z4011⟩,⟨(R (R Z1153 u31 31) u55 55),Z2240,Z3587,Z4122⟩⟩,⟨⟨(R u69 Z328 69),(R u34 (R u1 Z1666 1) 34),Z2499,Z3830⟩,⟨(R Z720 u94 94),(R u34 Z1910 34),(R u56 Z2756 56),(R Z3932 u76 76)⟩,⟨Z941,Z2102,Z3321,Z4036⟩,⟨Z1211,Z2283,Z3644,Z4147⟩⟩,⟨⟨Z401,Z1765,(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨Z751,Z1971,(R (R Z2933 u59 59) u61 61),(R Z3953 u14 14)⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3460,(R Z4057 u29 29)⟩,⟨(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3706,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1393 u95 95) u123 123),(R Z2381 u126 126),Z3760⟩,⟨Z525,(R u98 Z1828 98),(R u56 Z2654 56),(R Z3896 u14 14)⟩,⟨Z807,(R u56 Z2021 56),Z2994,Z3979⟩,⟨(R Z1071 u81 81),(R (R Z2221 u111 111) u123 123),Z3540,Z4107⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1494 u94 94) u95 95),(R Z2459 u64 64),Z3800⟩,⟨(R u69 Z646 69),Z1881,(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨(R u82 Z914 82),Z2064,(R Z3121 u123 123),Z4020⟩,⟨(R (R Z1177 u95 95) u119 119),Z2247,Z3616,Z4127⟩⟩,⟨⟨Z335,(R u98 Z1735 98),Z2525,Z3835⟩,⟨Z724,(R u34 Z1923 34),(R (R Z2805 u120 120) u126 126),(R Z3937 u76 76)⟩,⟨Z961,(R (R Z2116 u73 73) u97 97),Z3327,Z4041⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2297 u61 61),Z3663,Z4155⟩⟩,⟨⟨Z405,Z1777,Z2604,Z3866⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1984 u55 55),Z2946,(R Z3958 u14 14)⟩,⟨(R u82 Z1011 82),Z2171,Z3467,(R Z4062 u29 29)⟩,⟨(R u82 Z1334 82),(R u62 Z2332 62),Z3721,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u32 Z1401 32),(R u63 Z2392 63),Z3764⟩,⟨Z531,(R u98 Z1838 98),(R u56 Z2665 56),Z3901⟩,⟨(R (R Z828 u76 76) u96 96),(R u56 Z2031 56),(R Z3017 u126 126),Z3989⟩,⟨(R u82 Z1115 82),Z2226,Z3559,Z4112⟩⟩,⟨⟨Z307,(R (R Z1498 u94 94) u125 125),(R u128 Z2475 128),Z3806⟩,⟨(R u69 Z653 69),(R u69 Z1888 69),Z2736,(R Z3922 u76 76)⟩,⟨Z924,Z2077,(R u62 (R u30 Z3197 30) 62),Z4025⟩,⟨Z1182,Z2255,Z3620,Z4133⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1740 98),Z2541,Z3841⟩,⟨Z731,(R u98 Z1942 98),(R u56 Z2878 56),(R Z3943 u14 14)⟩,⟨Z970,(R u34 Z2128 34),Z3335,Z4045⟩,⟨(R (R Z1256 u26 26) u29 29),Z2307,Z3683,Z4165⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1794 u67 67) u97 97),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z777,(R (R Z2005 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3964⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),Z2179,Z3493,Z4083⟩,⟨Z1355,(R u62 Z2343 62),Z3726,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1369,Z2364,Z3739⟩,⟨Z512,(R u34 Z1801 34),(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨Z786,Z2011,(R (R Z2964 u123 123) u125 125),Z3971⟩,⟨(R u69 Z1057 69),(R Z2196 u59 59),Z3506,Z4093⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u32 Z1413 32),(R u63 Z2401 63),Z3786⟩,⟨Z572,Z1855,(R Z2696 u120 120),Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),Z2044,(R (R Z3093 u59 59) u64 64),Z4002⟩,⟨Z1135,Z2233,Z3577,Z4118⟩⟩,⟨⟨Z318,(R u32 Z1623 32),(R u128 Z2481 128),Z3827⟩,⟨(R u69 Z664 69),(R Z1899 u97 97),(R (R Z2752 u119 119) u125 125),(R Z3929 u76 76)⟩,⟨Z937,Z2091,Z3317,Z4031⟩,⟨(R u56 Z1192 56),Z2277,Z3639,Z4139⟩⟩,⟨⟨Z379,Z1752,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R Z748 u31 31),Z1958,Z2912,(R Z3950 u14 14)⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3397,(R Z4054 u29 29)⟩,⟨Z1274,(R (R Z2325 u111 111) u125 125),Z3697,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1389 u95 95) u123 123),(R Z2378 u126 126),Z3756⟩,⟨Z519,(R u34 Z1813 34),Z2647,Z3885⟩,⟨(R u32 Z796 32),(R u56 Z2017 56),(R u62 Z2971 62),Z3975⟩,⟨Z1064,Z2211,Z3536,Z4104⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1441 u76 76) u96 96),Z2446,Z3792⟩,⟨Z618,(R Z1875 u5 5),Z2710,Z3912⟩,⟨(R u82 Z909 82),(R Z2058 u120 120),(R u128 Z3109 128),Z4013⟩,⟨(R (R Z1154 u31 31) u55 55),Z2241,Z3613,Z4124⟩⟩,⟨⟨(R u69 Z329 69),(R u34 (R u1 Z1668 1) 34),Z2511,Z3831⟩,⟨(R Z721 u94 94),(R u34 Z1916 34),(R u62 (R u56 Z2767 56) 62),(R Z3933 u76 76)⟩,⟨Z948,(R (R Z2112 u73 73) u97 97),Z3323,Z4038⟩,⟨Z1214,Z2285,Z3649,Z4148⟩⟩,⟨⟨Z402,Z1768,Z2594,Z3862⟩,⟨Z752,(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),(R Z3954 u14 14)⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3463,(R Z4058 u29 29)⟩,⟨(R u82 Z1322 82),Z2329,Z3716,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1394,(R u63 Z2385 63),Z3761⟩,⟨Z528,(R u98 Z1829 98),Z2655,Z3897⟩,⟨Z812,(R u56 Z2025 56),Z2995,Z3981⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3542,Z4108⟩⟩,⟨⟨Z288,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2460 u64 64),Z3801⟩,⟨Z647,(R u69 Z1882 69),(R (R Z2724 u55 55) u61 61),(R (R Z3918 u14 14) u76 76)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2065,(R u62 Z3194 62),Z4022⟩,⟨(R (R Z1179 u95 95) u119 119),Z2250,Z3617,Z4128⟩⟩,⟨⟨Z336,(R u98 Z1736 98),(R (R Z2537 u81 81) u97 97),Z3837⟩,⟨Z725,(R u98 Z1932 98),(R u56 Z2871 56),(R Z3938 u76 76)⟩,⟨(R (R Z964 u67 67) u81 81),Z2117,Z3328,Z4042⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2299 u61 61),Z3665,Z4156⟩⟩,⟨⟨(R u1 Z411 1),Z1778,(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R (R Z774 u95 95) u111 111),Z1985,Z2947,(R Z3959 u14 14)⟩,⟨(R u82 Z1012 82),Z2172,Z3488,(R Z4063 u29 29)⟩,⟨Z1341,(R u62 Z2335 62),Z3722,Z1341⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1403,(R u63 Z2394 63),Z3765⟩,⟨Z557,(R u98 Z1839 98),Z2671,(R Z3902 u29 29)⟩,⟨(R (R Z829 u76 76) u96 96),Z2033,Z3071,Z3993⟩,⟨(R u82 Z1121 82),Z2228,Z3560,Z4114⟩⟩,⟨⟨Z308,(R (R Z1499 u95 95) u125 125),Z2476,Z3808⟩,⟨Z654,Z1892,Z2745,(R Z3923 u76 76)⟩,⟨Z926,Z2080,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4026⟩,⟨(R u32 Z1187 32),Z2257,Z3632,Z4134⟩⟩,⟨⟨Z346,(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z733,(R u98 Z1943 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3944 u14 14)⟩,⟨(R u18 Z972 18),(R u34 Z2131 34),Z3337,Z4047⟩,⟨(R (R Z1260 u26 26) u29 29),Z2309,Z3684,(R (R Z1260 u26 26) u29 29)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1795 u67 67) u97 97),Z2623,Z3876⟩,⟨Z782,(R Z2006 u111 111),(R (R Z2960 u123 123) u125 125),(R Z3965 u29 29)⟩,⟨(R (R (R Z1048 u5 5) u22 22) u29 29),Z2183,Z3495,Z4085⟩,⟨(R (R Z1363 u31 31) u59 59),Z2356,Z3732,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1370,Z2368,Z3741⟩,⟨Z513,(R u34 Z1802 34),(R Z2644 u123 123),Z3882⟩,⟨(R u32 Z787 32),Z2013,Z2965,Z3972⟩,⟨Z1058,Z2198,Z3517,Z4097⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1414,(R u63 Z2402 63),Z3787⟩,⟨Z575,Z1860,(R Z2699 u120 120),Z3909⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),Z2046,(R (R Z3094 u59 59) u64 64),Z4005⟩,⟨Z1141,Z2236,Z3579,Z4119⟩⟩,⟨⟨Z320,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2483 u111 111),Z3828⟩,⟨(R Z718 u94 94),Z1905,Z2753,(R Z3930 u76 76)⟩,⟨Z938,Z2093,Z3318,Z4032⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2278,Z3641,Z4142⟩⟩,⟨⟨Z399,Z1763,(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨(R Z749 u31 31),Z1959,Z2922,(R Z3951 u14 14)⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3434,(R Z4055 u29 29)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3699,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1390 u95 95) u123 123),(R Z2379 u126 126),Z3758⟩,⟨Z522,(R u98 Z1826 98),(R u56 Z2652 56),Z3886⟩,⟨(R u32 Z797 32),(R u56 Z2019 56),(R u62 Z2977 62),Z3976⟩,⟨(R u69 Z1065 69),(R (R Z2217 u111 111) u123 123),Z3538,Z4105⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1446 u76 76) u96 96),(R Z2456 u64 64),Z3794⟩,⟨Z631,(R Z1877 u5 5),Z2719,Z3913⟩,⟨(R u82 Z910 82),(R Z2060 u120 120),(R u128 Z3110 128),Z4017⟩,⟨(R (R Z1155 u31 31) u55 55),Z2242,Z3614,Z4125⟩⟩,⟨⟨(R u69 Z330 69),(R u34 (R u1 Z1669 1) 34),Z2512,Z3832⟩,⟨(R Z722 u94 94),(R u34 Z1917 34),Z2789,(R Z3934 u76 76)⟩,⟨Z950,(R (R Z2114 u73 73) u97 97),Z3324,Z4039⟩,⟨(R (R Z1230 u96 96) u120 120),Z2287,Z3651,Z4150⟩⟩,⟨⟨Z403,Z1769,Z2597,Z3863⟩,⟨Z755,(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),(R Z3955 u14 14)⟩,⟨(R u82 Z1008 82),(R u98 Z2163 98),Z3464,(R Z4059 u29 29)⟩,⟨(R u82 Z1323 82),Z2330,Z3718,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u32 Z1399 32),(R u63 Z2388 63),Z3762⟩,⟨Z529,(R u98 Z1836 98),Z2656,Z3898⟩,⟨Z818,(R u56 Z2027 56),Z3001,Z3983⟩,⟨(R u82 Z1109 82),Z2223,Z3543,Z4109⟩⟩,⟨⟨Z300,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2472,Z3803⟩,⟨Z648,Z1886,(R (R Z2726 u55 55) u61 61),(R Z3919 u76 76)⟩,⟨Z917,Z2070,(R u62 (R u30 Z3195 30) 62),Z4023⟩,⟨(R (R Z1180 u95 95) u119 119),Z2252,Z3618,Z4130⟩⟩,⟨⟨(R u69 Z340 69),(R u98 Z1737 98),(R (R Z2538 u81 81) u97 97),Z3839⟩,⟨Z726,(R u98 Z1936 98),(R u56 Z2872 56),(R Z3940 u14 14)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2119 34),Z3331,Z4043⟩,⟨Z1235,(R Z2300 u61 61),Z3670,Z4159⟩⟩,⟨⟨(R u1 Z417 1),Z1780,(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R (R Z775 u95 95) u111 111),Z1991,Z2948,Z3961⟩,⟨Z1021,Z2174,Z3489,Z4079⟩,⟨Z1343,(R u62 Z2337 62),Z3724,Z1343⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1404,(R u63 Z2396 63),Z3773⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R u98 Z1841 98),Z2681,Z3904⟩,⟨(R u18 (R u1 Z833 1) 18),Z2039,Z3085,Z3995⟩,⟨(R Z1126 u94 94),Z2229,Z3572,Z4115⟩⟩,⟨⟨Z309,(R u32 (R u30 Z1617 30) 32),(R u128 Z2477 128),Z3809⟩,⟨(R u69 Z658 69),(R u69 Z1893 69),(R (R Z2747 u119 119) u125 125),(R (R Z3924 u29 29) u76 76)⟩,⟨Z934,Z2083,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4027⟩,⟨(R u56 Z1189 56),(R Z2273 u76 76),Z3633,Z4135⟩⟩,⟨⟨Z353,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z735,(R u98 Z1948 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z3945 u14 14) u29 29)⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3339,Z4048⟩,⟨Z1262,Z2311,Z3686,Z1262⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1796 u67 67) u97 97),Z2630,Z3877⟩,⟨(R u32 Z783 32),(R (R Z2008 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3967⟩,⟨Z1051,(R Z2191 u59 59),Z3496,Z4087⟩,⟨(R (R Z1364 u31 31) u59 59),Z2357,Z3733,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1375,Z2370,Z3750⟩,⟨Z517,(R u34 Z1810 34),(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨(R u32 Z794 32),(R u56 Z2014 56),(R u62 Z2966 62),Z3973⟩,⟨(R u69 Z1059 69),Z2200,Z3524,Z4099⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1418 u26 26),Z2404,Z3789⟩,⟨Z585,Z1866,Z2700,Z3910⟩,⟨(R u82 Z906 82),Z2052,(R (R Z3096 u59 59) u64 64),Z4007⟩,⟨(R (R Z1151 u31 31) u55 55),Z2239,Z3582,Z4121⟩⟩,⟨⟨(R Z323 u5 5),(R u34 (R u1 Z1663 1) 34),Z2488,Z3829⟩,⟨Z719,(R u34 Z1906 34),(R u62 (R u56 Z2755 56) 62),(R Z3931 u76 76)⟩,⟨Z940,Z2096,Z3319,(R Z4034 u29 29)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2281,Z3642,Z4144⟩⟩,⟨⟨Z400,Z1764,(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R Z750 u31 31),Z1965,Z2932,(R Z3952 u14 14)⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3445,(R Z4056 u29 29)⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2327 u125 125),Z3703,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1392 u95 95) u123 123),(R Z2380 u126 126),Z3759⟩,⟨Z524,(R u98 Z1827 98),(R u56 Z2653 56),(R Z3895 u76 76)⟩,⟨Z805,Z2020,(R Z2989 u26 26),Z3978⟩,⟨(R u69 Z1069 69),(R (R Z2219 u111 111) u123 123),Z3539,Z4106⟩⟩,⟨⟨(R u69 Z277 69),Z1490,(R Z2458 u64 64),Z3799⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),Z1880,(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R u82 Z912 82),(R Z2063 u120 120),(R u128 Z3114 128),(R Z4018 u29 29)⟩,⟨Z1161,Z2245,Z3615,Z4126⟩⟩,⟨⟨Z334,(R u34 (R Z1729 u2 2) 34),Z2513,Z3833⟩,⟨(R Z723 u94 94),(R u34 Z1922 34),(R (R Z2800 u120 120) u126 126),(R Z3935 u76 76)⟩,⟨Z952,(R (R Z2115 u73 73) u97 97),Z3325,Z4040⟩,⟨(R (R Z1232 u96 96) u120 120),Z2294,Z3661,Z4153⟩⟩,⟨⟨Z404,Z1770,Z2598,Z3864⟩,⟨(R Z772 u111 111),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),(R Z3956 u14 14)⟩,⟨(R u82 Z1009 82),Z2170,Z3465,(R Z4060 u29 29)⟩,⟨(R u82 Z1329 82),Z2331,Z3719,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u32 Z1400 32),(R u63 Z2390 63),Z3763⟩,⟨Z530,(R u98 Z1837 98),(R u56 Z2664 56),Z3900⟩,⟨(R (R Z826 u76 76) u96 96),(R u56 Z2028 56),(R Z3016 u126 126),(R Z3985 u29 29)⟩,⟨(R u82 Z1114 82),Z2224,Z3553,Z4111⟩⟩,⟨⟨Z305,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u128 Z2473 128),Z3805⟩,⟨(R u69 Z652 69),(R u69 Z1887 69),Z2732,(R Z3920 u76 76)⟩,⟨Z922,Z2076,(R u62 (R u30 Z3196 30) 62),Z4024⟩,⟨(R (R Z1181 u95 95) u119 119),Z2254,Z3619,Z4131⟩⟩,⟨⟨(R u69 Z341 69),(R u98 Z1739 98),(R (R Z2539 u81 81) u97 97),Z3840⟩,⟨Z729,(R u98 Z1937 98),(R u56 Z2875 56),(R Z3941 u14 14)⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2122 34),Z3333,Z4044⟩,⟨Z1251,(R Z2302 u61 61),Z3680,Z4160⟩⟩,⟨⟨(R u1 Z420 1),Z1789,(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R (R Z776 u95 95) u111 111),Z1997,Z2958,Z3963⟩,⟨Z1023,Z2177,Z3491,Z4081⟩,⟨Z1349,(R u62 Z2341 62),Z3725,Z1349⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u32 Z1411 32),(R u63 Z2398 63),Z3774⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z1852,Z2682,Z3906⟩,⟨(R u18 (R u1 Z836 1) 18),Z2041,Z3091,Z3997⟩,⟨Z1129,Z2230,Z3574,Z4116⟩⟩,⟨⟨Z310,(R u32 (R u30 Z1618 30) 32),(R u128 Z2478 128),Z3823⟩,⟨(R u69 Z659 69),(R u69 Z1894 69),(R (R Z2748 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨Z935,Z2086,(R u128 (R u127 Z3296 127) 128),Z4028⟩,⟨(R u32 Z1190 32),(R Z2275 u76 76),Z3635,Z4136⟩⟩,⟨⟨Z361,Z1746,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R Z745 u31 31),(R u98 Z1949 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3947 u14 14)⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3341,(R Z4051 u29 29)⟩,⟨Z1265,(R (R Z2323 u111 111) u125 125),Z3688,Z1265⟩⟩,⟨⟨(R u1 Z426 1),Z1799,Z2636,Z3879⟩,⟨Z784,(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123),Z3969⟩,⟨(R u69 Z1052 69),(R Z2193 u59 59),Z3498,Z4088⟩,⟨(R (R Z1366 u31 31) u59 59),Z2359,Z3735,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
