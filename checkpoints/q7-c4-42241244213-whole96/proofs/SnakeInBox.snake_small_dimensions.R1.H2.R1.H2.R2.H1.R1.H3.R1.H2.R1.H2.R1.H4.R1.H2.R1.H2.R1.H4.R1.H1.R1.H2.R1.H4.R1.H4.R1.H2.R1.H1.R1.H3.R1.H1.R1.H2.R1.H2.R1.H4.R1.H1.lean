import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 16107044965) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 31339772698647) (lf 136903762043081) (lf 3391803)) (node (lf 1269787) (lf 103916399599773) (lf 958565) (lf 3228009)) (node (lf 30239724216359) (lf 120410416455883) (lf 7315497005) (lf 102264782405656)) (node (lf 3288719403) (lf 50033618214931) (lf 1121530463204868280) (lf 126456051843126))) (node (node (lf 11611021453) (lf 3825655833) (lf 120960977551514) (lf 3293509)) (node (lf 51131384569883) (lf 696393) (lf 127558852821190) (lf 3359091)) (node (lf 1384489) (lf 7315628109) (lf 16175177905) (lf 102265050841116)) (node (lf 3288670225) (lf 6241820755) (lf 3285391) (lf 136351925076026))) (node (node (lf 3422740499) (lf 833265998702641304) (lf 121510733455517) (lf 3162451)) (node (lf 1310870) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3391869)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 134706483716275) (lf 13825064995)) (node (lf 32439284424723) (lf 9003002018649834406036) (lf 3490077) (lf 126457662455886))) (node (node (lf 12282175639) (lf 103366643761306) (lf 12986944728738600517664) (lf 3375457)) (node (lf 88521223381137) (lf 7047159881) (lf 1630361895557480490) (lf 9664225296)) (node (lf 3288703019) (lf 62128917192781) (lf 134706483601589) (lf 11677728814)) (node (lf 4094107701) (lf 1777753) (lf 3408175) (lf 15369715802)))) (node (node (node (node (lf 581639) (lf 16643981413) (lf 581639) (lf 581639)) (lf 1396146124410372118) (lf 136903761928345) (lf 3350935)) (node (lf 1286299) (lf 4094107681) (lf 2007269) (lf 3391851)) (node (lf 56628003266567) (lf 14698520779) (lf 130307900154029) (lf 119856968712216)) (node (lf 96768768688294) (lf 102158438002440724053245970) (lf 7315628093) (lf 136351656640566))) (node (node (lf 5301985297) (lf 8120639541) (lf 53332555817045) (lf 3293511)) (node (lf 103914654638221) (lf 1876169) (lf 127008761233574) (lf 3277173)) (node (lf 3825606697) (lf 14832738507) (lf 132506789224625) (lf 119857237147676)) (node (lf 97318524526737) (lf 5973385237) (lf 3416479) (lf 786499))) (node (node (lf 5570453523) (lf 33539064422427) (lf 121510263619740) (lf 3359063)) (node (lf 53328528777241) (lf 127007486189767) (lf 136904835915945) (lf 3383707)) (node (lf 10994736874783114616866) (lf 13960339658) (lf 134156727894194) (lf 1876003)) (node (lf 92487031301390908245950482) (lf 103366625961301253300994070) (lf 3195173) (lf 136353267253326))) (node (node (lf 117659959230615) (lf 4094124085) (lf 63229100089443) (lf 3490145)) (node (lf 417827) (lf 15638012103) (lf 129207851638955) (lf 9664462864)) (node (lf 7315267629) (lf 62128917192721) (lf 66528306077785) (lf 128654538260526)) (node (lf 7852236853) (lf 66526963769431) (lf 3244337) (lf 133055537627226)))) (node (node (node (node (lf 1269901) (lf 133056342933606) (lf 1269901) (lf 1269901)) (lf 101167352135846) (lf 1794139) (lf 3473729)) (node (lf 14698127515) (lf 175925887434784) (lf 1612345848116297798) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 15772377291) (lf 62129722695729) (lf 126454038577176)) (node (lf 11745444006) (lf 133605361361107) (lf 208914457788476) (lf 119859250413626))) (node (node (lf 5436088337) (lf 94300641405253634983526424) (lf 6241869901) (lf 3244363)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 62129454243881) (lf 3375481)) (node (lf 12416524455) (lf 14027432077) (lf 64329148555315) (lf 126454307012636)) (node (lf 132503030849681) (lf 14832804051) (lf 3547567) (lf 16107044931))) (node (node (lf 99516339658901) (lf 1414163272302936090) (lf 6376087639) (lf 3490135)) (node (lf 2214797329) (lf 126457663258823) (lf 1925227) (lf 3506559)) (node (lf 129204361732267) (lf 53331750412365) (lf 8121131123) (lf 16241279011)) (node (lf 133603213615283) (lf 119311441748167) (lf 3326245) (lf 15369683030))) (node (node (lf 84628054252200188107210772) (lf 4094124085) (lf 133606435250403) (lf 3309923)) (node (lf 1417385) (lf 15638012041) (lf 129758144315562) (lf 128652524994576)) (node (lf 12684992683) (lf 114912858284177) (lf 1693419988130267224) (lf 102266795671606)) (node (lf 16443154611) (lf 66526963769429) (lf 3408183) (lf 15435874400)))) (node (node (node (node (lf 1663131) (lf 136355146301546) (lf 1663131) (lf 1663131)) (lf 100617260679318) (lf 12765570287955624935450) (lf 3178821)) (node (lf 14698373275) (lf 614467) (lf 128108608643271) (lf 3375473)) (node (lf 127005875364007) (lf 6241755211) (lf 1657386792527921200) (lf 136349643374616)) (node (lf 3288719377) (lf 133055538430163) (lf 3162371) (lf 126456320278586))) (node (node (lf 936845490254913676) (lf 136901614297257) (lf 6510321741) (lf 3408207)) (node (lf 10738679958) (lf 56629748359175) (lf 66528037642281) (lf 3539321)) (node (lf 15637815465) (lf 44535523139655) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 1080961228892078224) (lf 16443449557) (lf 3375385) (lf 119860592590926))) (node (node (lf 30238247673875) (lf 102816351084699) (lf 53332555800609) (lf 3391835)) (node (lf 10625756950164750401552) (lf 5973286983) (lf 58830516477995) (lf 9663963152)) (node (lf 129205167055019) (lf 62127843434569) (lf 8121131061) (lf 11677491246)) (node (lf 133053390684339) (lf 118761685926086) (lf 3162411) (lf 133055269191766))) (node (node (lf 7969714099905612644488) (lf 499765) (lf 1876069) (lf 3424615)) (node (lf 1876141) (lf 58829979639883) (lf 7315742797) (lf 85772107743256)) (node (lf 15906349229) (lf 50033618231379) (lf 16712114409) (lf 119858981978166)) (node (lf 16443220149) (lf 66526963769369) (lf 3522871) (lf 16643981408))))) (node (node (node (node (node (lf 73735) (lf 16108003440) (lf 73735) (lf 73735)) (lf 1396146674501828646) (lf 119311441666201) (lf 3473723)) (node (lf 50031738724379) (lf 103916332548268) (lf 1876195) (lf 3309929)) (node (lf 56628003282983) (lf 129206509478091) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 3288719399) (lf 63227757748243) (lf 7852630109) (lf 128655075131446))) (node (node (lf 11611119757) (lf 8120639543) (lf 990912328639266970) (lf 3342661)) (node (lf 33537319477261) (lf 11953940565911115726914) (lf 127558852821158) (lf 3391859)) (node (lf 3288670247) (lf 7315496973) (lf 132507057660081) (lf 10469531676)) (node (lf 7583703081) (lf 7852433491) (lf 3293443) (lf 13825065027))) (node (node (lf 5570224147) (lf 1116994424628740264) (lf 121510733389981) (lf 3277139)) (node (lf 1261718) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3416479)) (node (lf 58827831877675) (lf 114912858300615) (lf 134706483585203) (lf 14362001443)) (node (lf 63225878470707) (lf 1761367) (lf 3522845) (lf 128656685744206))) (node (node (lf 14429659287) (lf 846779546229620890) (lf 12986944728738600452128) (lf 3408225)) (node (lf 88521156264080) (lf 99135754527527676485877768) (lf 130307900334283) (lf 113259361976336)) (node (lf 4094009387) (lf 53331750395921) (lf 1103514964915290292) (lf 11677769774)) (node (lf 3825639445) (lf 53332287348821) (lf 3440943) (lf 126458467762266)))) (node (node (node (node (lf 2617434119) (lf 16644874360) (lf 2617434119) (lf 2617434119)) (lf 101717107957927) (lf 1117012018962530504) (lf 3375425)) (node (lf 12550643867) (lf 4094042145) (lf 1892455) (lf 3441003)) (node (lf 56628540137479) (lf 129207314800843) (lf 1080994217999302828) (lf 10201333784)) (node (lf 96768768688294) (lf 102158438020455122562727954) (lf 208914994790492) (lf 12482797626))) (node (node (lf 5301985287) (lf 3825541145) (lf 53332555817037) (lf 3342663)) (node (lf 121506840682637) (lf 1745101) (lf 1908841) (lf 3309941)) (node (lf 7046832169) (lf 15906480331) (lf 16174948529) (lf 10469769244)) (node (lf 132503030849709) (lf 7852499029) (lf 3449251) (lf 1876035))) (node (node (lf 15944596496403) (lf 32439015923739) (lf 6510338139) (lf 3408215)) (node (lf 2214830097) (lf 127008023060679) (lf 8855486620552901755048) (lf 3408255)) (node (lf 10994736881380184383522) (lf 13960339654) (lf 134156727763122) (lf 15435874339)) (node (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3227941) (lf 119861129461846))) (node (node (lf 1253401) (lf 4094124077) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 811043) (lf 14564335817) (lf 129758144512202) (lf 9664503824)) (node (lf 7315365933) (lf 132505178595533) (lf 66528306077753) (lf 131953073193006)) (node (lf 12416622771) (lf 53332287348761) (lf 3162419) (lf 136354072559706)))) (node (node (node (node (lf 1400973) (lf 136354877866086) (lf 1400973) (lf 1400973)) (lf 101167352135830) (lf 51133398278219) (lf 3506497)) (node (lf 120409073885339) (lf 175925887369248) (lf 1612345848116297766) (lf 3309933)) (node (lf 100617059377319) (lf 1053962173398221003) (lf 62129722499121) (lf 128653061865496)) (node (lf 1450033) (lf 133605361377491) (lf 3129438) (lf 12483035194))) (node (node (lf 114910844690577) (lf 101717107974297) (lf 6241869853) (lf 3342667)) (node (lf 8117414155484147122316) (lf 1630279) (lf 66527500755017) (lf 3408249)) (node (lf 11342766217) (lf 15906611405) (lf 64329148424243) (lf 128653330300956)) (node (lf 132503030833297) (lf 16443416787) (lf 3383707) (lf 16241279043))) (node (node (lf 117108525703317) (lf 1414162721943142426) (lf 6376087631) (lf 3539287)) (node (lf 53328528744465) (lf 126458200129735) (lf 59930565173323) (lf 3539327)) (node (lf 12550774955) (lf 62127843434573) (lf 66528306159669) (lf 16643981347)) (node (lf 133603213631667) (lf 119311441748119) (lf 3162407) (lf 126458199326806))) (node (node (lf 101715631349911) (lf 4094124077) (lf 128658297356515) (lf 3342691)) (node (lf 1482921) (lf 1663051) (lf 129207784521898) (lf 131951059927056)) (node (lf 15906218155) (lf 132505178595473) (lf 1693419988130267192) (lf 12214362166)) (node (lf 12685090997) (lf 53332287332377) (lf 3424567) (lf 15704342624)))) (node (node (node (node (lf 1663147) (lf 133057014022256) (lf 1663147) (lf 1663147)) (lf 1515577) (lf 12765570287405265141786) (lf 3195205)) (node (lf 14698373275) (lf 680003) (lf 128108608643239) (lf 3457393)) (node (lf 100067236446375) (lf 6241787981) (lf 1657386792527724592) (lf 10469269532)) (node (lf 7583703087) (lf 133055538446547) (lf 3187075) (lf 128655343566906))) (node (node (lf 7674638256168252833928) (lf 136901614297241) (lf 53332555702301) (lf 3440975)) (node (lf 10738679958) (lf 56630687948871) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 15637881001) (lf 5436465227) (lf 1666395641519685682) (lf 11677319203)) (node (lf 1466419) (lf 14564368533) (lf 3277083) (lf 13825212494))) (node (node (lf 47832447000599) (lf 846779546229620890) (lf 53332555735073) (lf 3440987)) (node (lf 10805813401) (lf 7047028807) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 15772016811) (lf 62128917192783) (lf 112434528969722038816768052) (lf 113261375242286)) (node (lf 1482805) (lf 118761685926038) (lf 3244331) (lf 136353804124246))) (node (node (lf 7969822190145161576596) (lf 499757) (lf 827491) (lf 3457383)) (node (lf 1876149) (lf 12175256455500821782594) (lf 7315742765) (lf 10200834072)) (node (lf 15906218125) (lf 63227757764691) (lf 16712114361) (lf 12214599734)) (node (lf 1499191) (lf 103972048106303450790821912) (lf 3211577) (lf 15435874405))))) (node (node (node (node (node (lf 188423) (lf 16241279077) (lf 188423) (lf 188423)) (lf 1396146674501828630) (lf 136903762043033) (lf 3506491)) (node (lf 1270046982634954770) (lf 103915929829532) (lf 1908965) (lf 3342697)) (node (lf 30239724199943) (lf 13893214411) (lf 132507057873101) (lf 113259898847256)) (node (lf 3154468903) (lf 63228026183699) (lf 7852630077) (lf 131953610063926))) (node (node (lf 918828892453732493) (lf 66524279136281) (lf 120410617757850) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 1044962122311188646) (lf 3424627)) (node (lf 3825541159) (lf 100344827939109294114947084) (lf 16175145169) (lf 113260167282716)) (node (lf 7583703057) (lf 6241853525) (lf 3326211) (lf 14362001475))) (node (node (lf 3422773267) (lf 1531963) (lf 121510666338508) (lf 3293523)) (node (lf 1318945) (lf 98531217821732469624815622) (lf 132506789404841) (lf 3441021)) (node (lf 58827831894059) (lf 114363102478534) (lf 133605898215603) (lf 14630469667)) (node (lf 63225610002451) (lf 48934106587207) (lf 3244321) (lf 131955220676686))) (node (node (lf 118209782161559) (lf 102816283967642) (lf 12986944728738332016672) (lf 3440993)) (node (lf 319523) (lf 14027399367) (lf 130307900334251) (lf 117657408552976)) (node (lf 4094042157) (lf 62128917192777) (lf 1117027413064843444) (lf 15369355310)) (node (lf 7852204085) (lf 66526426882133) (lf 3457327) (lf 128657491050586)))) (node (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 101717107957911) (lf 1117012018962432152) (lf 3408193)) (node (lf 14698127515) (lf 3825606689) (lf 57731273482311) (lf 3457387)) (node (lf 88858040197222780681601030) (lf 14698537163) (lf 1974385) (lf 10201374744)) (node (lf 11812593834) (lf 120410953392339) (lf 208914994790460) (lf 113262180548666))) (node (node (lf 148439304372230) (lf 8120639529) (lf 6510321755) (lf 3424585)) (node (lf 121508719763613) (lf 1876173) (lf 66528037642343) (lf 3342709)) (node (lf 7046897705) (lf 14832771277) (lf 1085497268139327664) (lf 10469810204)) (node (lf 97318524493969) (lf 7852433429) (lf 3482023) (lf 15435874371))) (node (node (lf 29139004497941) (lf 1414163272303001642) (lf 6510338135) (lf 3424599)) (node (lf 53328528777233) (lf 127008023109831) (lf 9150634525732254580904) (lf 3441023)) (node (lf 102816082665643) (lf 13893189830) (lf 133605831098546) (lf 15704342563)) (node (lf 102816619602099) (lf 12617996333166656798742) (lf 3260709) (lf 14362083414))) (node (node (lf 31338296188951) (lf 4094124061) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 434217) (lf 15638077641) (lf 129758144512170) (lf 15369109520)) (node (lf 7315234829) (lf 114912858316945) (lf 66528305946681) (lf 133052584837166)) (node (lf 12685058227) (lf 66526426882121) (lf 3277107) (lf 827488)))) (node (node (node (node (lf 1663117) (lf 131957099724906) (lf 1663117) (lf 1663117)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3522881)) (node (lf 1532059) (lf 175925618933792) (lf 1612345848116068390) (lf 3342701)) (node (lf 127005338443943) (lf 1679437) (lf 62129454063665) (lf 131951596797976)) (node (lf 3288719405) (lf 119861130461395) (lf 2040049) (lf 12483076154))) (node (node (lf 792721505079361672) (lf 136901614297269) (lf 6510321749) (lf 3375437)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 66527500754985) (lf 3424633)) (node (lf 15637749927) (lf 15906480269) (lf 63228563054643) (lf 131951865233436)) (node (lf 132503030800529) (lf 14295916693) (lf 3211535) (lf 16643981379))) (node (node (lf 116560313385109) (lf 103916399648939) (lf 6376054863) (lf 3211609)) (node (lf 6509830169) (lf 1646665) (lf 59930565173291) (lf 83572547584016)) (node (lf 129205167038635) (lf 44535523155985) (lf 7852679221) (lf 100067235512366)) (node (lf 102266796671155) (lf 119311441649815) (lf 3260711) (lf 128657222615126))) (node (node (lf 101715094462601) (lf 4094124061) (lf 133056343867619) (lf 3359079)) (node (lf 1876137) (lf 50033081294923) (lf 1941613) (lf 133050571571216)) (node (lf 12685025453) (lf 1080978823225868432) (lf 1693419988130136120) (lf 113261912113206)) (node (lf 12416622741) (lf 66526963769417) (lf 3473719) (lf 16107044960)))) (node (node (node (node (lf 111062084173964) (lf 136355548954736) (lf 111062084173964) (lf 111062084173964)) (lf 3825655861) (lf 120960977617098) (lf 3227973)) (node (lf 1286173) (lf 811075) (lf 128108608413863) (lf 3482023)) (node (lf 126455515512999) (lf 7315529805) (lf 1657386792259289136) (lf 95667980976156)) (node (lf 3288702993) (lf 1744981) (lf 3195139) (lf 131953878499386))) (node (node (lf 5570207763) (lf 136901614280857) (lf 6510321693) (lf 3457359)) (node (lf 10738679958) (lf 47834057990151) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 15637749897) (lf 5436465223) (lf 1666395090623021106) (lf 12214255651)) (node (lf 32439284441139) (lf 16443482325) (lf 3326235) (lf 13825253454))) (node (node (lf 47832446984211) (lf 103366643826858) (lf 53332287299617) (lf 3490139)) (node (lf 10805813393) (lf 5973352521) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 15772115115) (lf 53331750412305) (lf 136905641320661) (lf 117659421818926)) (node (lf 3825639475) (lf 118761685827734) (lf 3326251) (lf 14630518874))) (node (node (lf 7969822190145161576584) (lf 499741) (lf 860261) (lf 3506535)) (node (lf 125356406571176) (lf 12175328513094859710530) (lf 7584194637) (lf 95667712540696)) (node (lf 1433647) (lf 63228026200147) (lf 136905641238745) (lf 12214640694)) (node (lf 31339772796967) (lf 136903762043093) (lf 3326265) (lf 15436914790))))) (node (node (node (node (node (lf 319495) (lf 16242221170) (lf 319495) (lf 319495)) (lf 1396146674501730326) (lf 136903762026649) (lf 3522875)) (node (lf 1270064574820999186) (lf 4094107697) (lf 1941733) (lf 3359083)) (node (lf 56628540203047) (lf 129207314784459) (lf 132507057873069) (lf 117657945423896)) (node (lf 1360113478899417126) (lf 102157552558725185994768402) (lf 7852499005) (lf 133053121708086))) (node (node (lf 5301739527) (lf 3825639449) (lf 1810525) (lf 3211591)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 127558852591782) (lf 3539315)) (node (lf 2751782921) (lf 14027432139) (lf 16175145137) (lf 117658213859356)) (node (lf 91882494582086001678942224) (lf 7852466261) (lf 3350935) (lf 14630469699))) (node (node (lf 5570256915) (lf 33539064487979) (lf 121510666272924) (lf 3342675)) (node (lf 2214830105) (lf 118211393167559) (lf 136904835915977) (lf 3359103)) (node (lf 10994520702001000833058) (lf 114363102478534) (lf 134156727894226) (lf 786467)) (node (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3178789) (lf 133054732320846))) (node (node (lf 14429905047) (lf 1548349) (lf 1859683) (lf 3473761)) (node (lf 352291) (lf 14564270279) (lf 130307900137643) (lf 119856431841296)) (node (lf 3288702989) (lf 53331750363153) (lf 2039929) (lf 126455514972206)) (node (lf 4094074901) (lf 53332287348809) (lf 3522863) (lf 131956025983066)))) (node (node (node (node (lf 109962438312073) (lf 131956831289446) (lf 109962438312073) (lf 109962438312073)) (lf 100617327796375) (lf 1117012018828214424) (lf 3440961)) (node (lf 12550643867) (lf 175925887434800) (lf 57731273482279) (lf 3539307)) (node (lf 88859811084653856798556166) (lf 15772278987) (lf 62129722695761) (lf 15369175064)) (node (lf 11812593830) (lf 133605092925651) (lf 208914994659388) (lf 117660227125306))) (node (node (lf 1187857) (lf 8120639513) (lf 53332555816989) (lf 3162443)) (node (lf 8117414157133615939732) (lf 1876181) (lf 62129454243913) (lf 3252619)) (node (lf 11879653543) (lf 15906513101) (lf 1990771) (lf 15369207836)) (node (lf 132503030849705) (lf 14564368595) (lf 3514795) (lf 15704342595))) (node (node (lf 10182981059645284720658) (lf 1414163272303001626) (lf 6510338127) (lf 3473751)) (node (lf 6509830173) (lf 117661570236615) (lf 9150666052578913616040) (lf 3473791)) (node (lf 11745468587) (lf 1712209) (lf 2007157) (lf 16107044899)) (node (lf 133602945179827) (lf 12617996332616565440534) (lf 3309861) (lf 14362124374))) (node (node (lf 48932092846101) (lf 499771) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 11879686315) (lf 132505178595529) (lf 66527500640313) (lf 136351119769646)) (node (lf 12148170901) (lf 66526426882073) (lf 3359031) (lf 1876064)))) (node (node (node (node (lf 1400987) (lf 133056611369066) (lf 1400987) (lf 1400987)) (lf 101167352037526) (lf 12765570287955625000986) (lf 3547567)) (node (lf 1794203) (lf 581699) (lf 1612345298024710182) (lf 3285391)) (node (lf 127005875314855) (lf 5436448843) (lf 1657386792527921232) (lf 133051108442136)) (node (lf 3288719401) (lf 133055269994707) (lf 2031856) (lf 15369453626))) (node (node (lf 936845489248239752) (lf 101717107875993) (lf 53332555767837) (lf 3359055)) (node (lf 10805797015) (lf 56630687899719) (lf 66528037642313) (lf 3449251)) (node (lf 12416589993) (lf 1695823) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 1080961229026328744) (lf 14832836821) (lf 3277077) (lf 117661569302606))) (node (node (lf 1237015) (lf 103916399583387) (lf 53332555800657) (lf 3359067)) (node (lf 6509830161) (lf 5436416071) (lf 59930564976683) (lf 85771570872336)) (node (lf 12550791339) (lf 53331750412361) (lf 8121131093) (lf 102266258800686)) (node (lf 133053122248883) (lf 118211661586583) (lf 3309863) (lf 131955757547606))) (node (node (lf 119307817394325) (lf 4094074909) (lf 133056612303075) (lf 3408231)) (node (lf 1482925) (lf 58829174317131) (lf 7584194667) (lf 136349106503696)) (node (lf 15906250925) (lf 1728595) (lf 1693419987324829752) (lf 117659958689846)) (node (lf 16443187381) (lf 53332287234073) (lf 3506487) (lf 16241279072)))) (node (node (node (node (lf 10537279629) (lf 136355683172466) (lf 10537279629) (lf 10537279629)) (lf 3825655849) (lf 120960977617050) (lf 3260741)) (node (lf 33537319477275) (lf 630857) (lf 127008828350631) (lf 3506545)) (node (lf 126456052383911) (lf 5436448781) (lf 16175177937) (lf 100066027552796)) (node (lf 7583703085) (lf 5973385299) (lf 3260675) (lf 133053390143546))) (node (node (lf 1812127763) (lf 136901614182553) (lf 6241755165) (lf 3490127)) (node (lf 1310874) (lf 56630687883271) (lf 108807751488355205353373736) (lf 3375485)) (node (lf 1400875) (lf 5302214727) (lf 134706483716307) (lf 12482723875)) (node (lf 63225878454323) (lf 16443416725) (lf 3375389) (lf 15369617486))) (node (node (lf 47832446984199) (lf 103366643826842) (lf 12986944728738600517712) (lf 3318163)) (node (lf 10805780625) (lf 7047094345) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 1417261) (lf 62127843434513) (lf 136905641320629) (lf 119858445107246)) (node (lf 4094074931) (lf 118211594469526) (lf 3359023) (lf 14630559834))) (node (node (lf 7969822190145161560200) (lf 103916399665309) (lf 893029) (lf 3211625)) (node (lf 1368103) (lf 12175328519691929477186) (lf 7584194605) (lf 100065759117336)) (node (lf 26941189349415) (lf 63228026216531) (lf 136904835801273) (lf 15369420854)) (node (lf 31339772796951) (lf 119311441764505) (lf 3359035) (lf 15705350250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a410c39307b1 0xd02411c1a50336 0xac2412c35b089e 0xd3c1a4482785d6) (w 0xd3417283489053 0x20b636486749057 0x178a417c4970c16 0x12b43fc45e38d6e)) (q (w 0xfe438848318fe2 0x20d6364860a9067 0x185241bc36d0691 0x20e614a86158b62) (w 0x20ce40988330fe1 0x183c41dc6b70d69 0x20f623884a08c1f 0x177a201c4030561))) (q (q (w 0x1adc332483f8d92 0x1194421c6b51083 0x15c2423c575108b 0x1b1c2c94849895a) (w 0x1b24330484b8b66 0x198436486c6909b 0x2146232884f8b26 0x17fa429c82d0d61)) (q (w 0x215e33088558d92 0x3bc310865f0b9d 0x1ac242dc2a310b3 0x217e2ba885d9096) (w 0x125c430c5ad0cf5 0x219642e884890c7 0xd322efc8350bbd 0xc2c20e486789d2)))) (q (q (q (w 0x21ae42e857290d3 0x84a436c3d70699 0x4d4267486f8436 0x21ce1c9841c90e3) (w 0xd2c413c327104d 0x21de193834a90eb 0x1b1c43cc6c90d31 0x12b42c9851d10f7)) (q (w 0xdb41b882b090fb 0x220618282b090ff 0x220e1a6882b05a5 0x982442c107030d) (w 0xd3c1a54887827e 0x222e0e9825c9113 0x1cd2446c19b0529 0x164a447c7e7085e))) (q (q (w 0x9b439a48918da2 0xf1c159834a9127 0x112c22687ca912b 0x1f3422887dc912f) (w 0x21d41a64897912e 0x129c09d821090eb 0x15bc28e4899822e 0x1a6414a84651137)) (q (w 0x1f8a44ec60b0cc2 0x17aa44fc7cb059a 0x7242e385eb8d76 0x19c06141c981de) (w 0x228e11182029143 0x1336174849d0999 0x1592452c26f051d 0x9c42c641f783ee))))) (q (q (q (q (w 0xbac1ee48a78ab2 0x21e433a48a985ca 0xac2455c5170ceb 0x22b617282d106d6) (w 0x752457c1ab0319 0x215430548b183d6 0x22d608c84a29167 0x22de36086c30cc5)) (q (w 0x2f245cc0630181 0x22f63ae88bb80c6 0x2f403080630eed 0x23062d986be917f) (w 0x184c461c66b0cd1 0x18f2463c463118b 0x19ac31f48c98d3a 0x16ae2d585f28c7f))) (q (q (w 0x232e36086c30c19 0x1984466c6c90cad 0x23462d78604919f 0x1972469c6c30c01) (w 0x233435f48d191a2 0x235e463829291ab 0x3bc2db86970b99 0x169c311404f809e)) (q (w 0xd122dbc5d10546 0x1b342c948d9859a 0x100e1ff840291b7 0x1f322f2c5ad0bc9) (w 0x7222ac44f08aa 0x1d8246ec7bb061a 0x1f8246fc75d089a 0x17ba470c7ef0896)))) (q (q (q (w 0x183c2ba48e38d92 0x2396471860a8c1f 0x16bc2fb48e7840e 0x23a635b864c8b5f) (w 0x1ac4475c6c90c91 0x179e2d885e691db 0x1f6a477c14f0319 0x862478c7770446)) (q (w 0xfa43c448f38232 0x198247ac77b0eee 0x1b0c36048f791d6 0x1dec11187f891f3) (w 0x23f604a80be91f7 0x17340e585a10bd9 0x16863e880fc8397 0x17422f6c6190545))) (q (q (w 0x21622d3c0ef0b4e 0x6422e8c2a303c6 0x82c0c8485982ae 0x108247fc14d04ba) (w 0x12242a44901861a 0x1092482c4831207 0x5c12e486d90da 0x2314149490784be)) (q (w 0x1e4c226878e9213 0x24360ab87609217 0x302487c0950185 0x11c4276491180ce) (w 0x245608c818e9227 0x18da48bc44d08c5 0x1b0c32c49198d92 0x2476166834a9237)))))) (q (q (q (q (q (w 0x17ca48fc2c70695 0x46425345e38bc6 0x248608c81908be7 0xd2416989238036) (w 0xdfc3f149258696 0x20d436349279022 0x9f4494c5930526 0x24b613e871c9257)) (q (w 0x1fca497c4ad0929 0x12242a3493188d2 0x55c0c649338906 0x1b4633586d0926b) (w 0x1dba49bc5ad0d35 0x1f7249cc75d07d2 0x13c249dc72b0866 0x142a49ec17102f2))) (q (q (w 0xdd249fc487065e 0x15d24a0c2a70556 0x51412849438aa2 0x66414a494584ea) (w 0x25261bb8424928f 0x1a924a5c193031d 0x1b2435046a58d6e 0x253e06d80bc929b)) (q (w 0x20d4343495180c6 0x3c407b82428d0f 0x1a9e2d886a68487 0x20d62c788cb0521) (w 0x254e3bc81070fc5 0x1a824aac6c30be1 0x7cc12f46a19182 0x23e435948c183d6)))) (q (q (q (w 0x2566305829092af 0xa444adc8b3049d 0x1eec22987dc92bb 0x258635d859892bf) (w 0x258e07780010b8e 0x15d24b2c4ab0ae5 0x1b0c351496787f2 0x166c2cc80008d47)) (q (w 0x166e46986768b33 0x112233bc5510a75 0x88c38c49698762 0x22cc128496b8442) (w 0x1dba4b6c2911167 0x1d524b7c7a1028a 0x113c3e349718446 0x113c3ba49738fee))) (q (q (w 0x113c3e449758ef6 0x113c3dc49778ff2 0x9924afc95f0896 0x41c10349798036) (w 0x25f61b782b092f7 0x181a4bfc1c304a5 0xc2c27545b18b62 0x259e11289669303)) (q (w 0x125a4c1c0570185 0x120c23a4985820e 0x261e42a86be88eb 0x16b42fa4989849e) (w 0x2636187834c9317 0x263e00b801909e5 0xd324c4c9890b1d 0x11343db49918616))))) (q (q (q (q (w 0x225c18589938f76 0x21e431b499588aa 0x265e2d6861090f3 0x25724ccc13f0321) (w 0x5640c6495d84da 0x1a6e4cb869a9337 0x2fa4cbc1c30a79 0x25c212499d802e)) (q (w 0x264e22a8992933f 0xa444d0c8e50409 0x269634e868c9347 0x5c44d3c1750319) (w 0x26ae097818c9353 0x25fa33dc98b0cf5 0x93a2cdc4970b36 0x1b0c344497f8386))) (q (q (w 0x1c1c06f86e48d13 0x9324c5c22f0332 0x113c3c949ad8b62 0x112c3c949af8f1a) (w 0x112c3f149b18f22 0x112c3f249b38fe2 0x113c3e049b58fe6 0x88c4bb49b78fe2)) (q (w 0x190635d86409373 0x1aec31749bb8c32 0x26f618584248c5f 0x26fe3b581990de5) (w 0x26fa4e0c17d0336 0x13dc2c849bf9046 0x27161c984249387 0x19e24e3c4f70a35)))) (q (q (q (w 0xb341a649c98d6e 0x26764ce818c9397 0x14f24e6c3b70561 0x82423485f90d4e) (w 0x273e00b818c8d4f 0x19624e8c0f70371 0x123c26e495592aa 0x17843468519030e)) (q (w 0x16cc2d485ad0d32 0x9442ff86010c06 0x16a60a2827509ee 0x15d22d6c6c30c95) (w 0x641a445e187de 0x147433a84948bff 0x1a360ad81908ceb 0x4724e9c9a509bd))) (q (q (w 0x86410989d58262 0x16cc35f859093af 0x44b0861893b3 0x7044b149618546) (w 0x25c05f49db837a 0x277e0e9821893bb 0x1db24f0c1d304c9 0x81c0e18811020e)) (q (w 0x182c2d985ef040a 0x11443af45b3852a 0x120c23949e38eba 0x1f0c22787f288e7) (w 0x1d6c227876093cb 0x27a617382ce93cf 0x1a7a484c90908c1 0xe4c1ed469f8cd6))))))) (q (q (q (q (q (q (w 0x27b61de854693d7 0xa4a4f7c391083e 0xa524adc26d12b6 0x3ba4f8c20511ca) (w 0x5b442d41cb8396 0x8a411683ad0646 0x294053858f0b22 0x182c2df86bf0522)) (q (w 0x1094194841e82db 0xeb60e9854c8647 0x217a2dfc49f08e9 0x213c23049f38aa2) (w 0x27de48d86ca93eb 0x10b44fcc593082a 0x255410249fb8896 0x25561bf81c3082e))) (q (q (w 0x129a4fec2f512c1 0x10724ffc2ed05ca 0x280e20f8a018032 0xa42502c27d0521) (w 0x26412f460f8c1e 0x1384125853c940f 0x10544ec86568497 0x12ac2a7857093b3)) (q (w 0x136a504c4a10a8e 0x23dc2324a0b89ee 0xde44b04a0d879a 0x12c40864a0f8702) (w 0x15d2508c4970922 0x972509c4610512 0x15da50ac1f103f2 0x211625683f9108a)))) (q (q (q (w 0x106250bc2cd07bd 0x26ac0c84a19885a 0x286e36585929357 0x118250ec2f30691) (w 0x18ca467c417119e 0x417e85a50c12 0x287e117857685fb 0x19a2510c0df0181)) (q (w 0x64441469f8d3e 0x37c512c0bf1447 0x12c40d18518944f 0x188432f85cf01de) (w 0xe9c0f4827b0546 0x1a6435f858b0b22 0x28ae0e985489453 0x28b613c81e50521))) (q (q (w 0x1642517c30d0691 0x1632518c4630516 0x145a516c279145a 0x2fa519c4af06ca) (w 0x28de06e8a358116 0x68c28c812d0529 0x1d7a51cc6990c16 0x118451dc44b145e)) (q (w 0x12f415184351452 0x1af432f867f0c42 0x9ec07785c90b9e 0x1d6c14a829303c2) (w 0xd3c1ad836106ca 0x1cec3ac85190a36 0x14342cb85670ec6 0x28e434c86610c16))))) (q (q (q (q (w 0x3bc1d385b6947b 0x1cec3ac8a3908c2 0xd941b086610ec6 0x28e60628a348b6f) (w 0x28ec35f85b70b15 0x16de1a7835b0eb6 0x37451dc08d017d 0x16443af892d147f)) (q (w 0x9e42c84a418896 0x208c52084630b6e 0x16de35f8661147a 0x133a51ec0631441) (w 0x15842ae80fd0a0e 0x290e06f80b89483 0x9822d7c5af0ca1 0x21042304a4584ce))) (q (q (w 0xd6c28b48418c9a 0x292621789f4948f 0x2782525c0890e39 0x13142514a4d82ba) (w 0xd5c2324a4f822e 0x294e21689f494a3 0x124205cc0570171 0x194252ac67108de)) (q (w 0x1b461e685930da2 0x1b2a52bc43d13e9 0x164c52cc6c10d86 0xa8a52ec58b14b7) (w 0x1ec37e46238c46 0xf3410d806d018a 0x198c325857508c2 0x162c36086c30d66)))) (q (q (q (w 0x153c1dc83bf085a 0x1ee216846080db 0x15c36085ad0799 0x153c216806d0b16) (w 0x16b635f858c80db 0x165428580f10995 0x152c1ed820d0b02 0x297e155855d07fa)) (q (w 0x2112530c06707b5 0xffc3b586fd045e 0xf6c062834f0a3e 0x112c03380c10692) (w 0x19437e48458ece 0x1dbc422876094c7 0x132a422c76514be 0x22c407985810b2a))) (q (q (w 0x1d401a4a5f83aa 0x17fc120837500e6 0x5ec26582610b02 0x142c078817702f2) (w 0x139452f81d10b2a 0xff42a3854b07b6 0x1bf201ac2ab0aba 0x1d64b3807380c6)) (q (w 0x162c36086c30d66 0x153c3aa84f5085a 0x13961dc83db0ec2 0x12b424888530aed) (w 0x17ba429c7670ed6 0x232c2c845ef909a 0x1d5c13780d50522 0x89427a842d121e)))))) (q (q (q (q (q (w 0x259c1ea834c92cf 0xf563aa83ff0dfa 0x1a744b3c6cf0b25 0x89428f885294cb) (w 0x1d5403186fd0692 0x214e1ed83d90566 0x214c039c3f900e5 0x151c23383d507b6)) (q (w 0x1d9401a876f09ca 0x124201ac75f108a 0xd43b043d59156 0x13961378756806b) (w 0xd601a82d30699 0x114c422c0d514a5 0xf841ff87610dfa 0x354506485387b2))) (q (q (w 0x31405e48ab80b6 0x1afc518851a94cf 0x1b1c36486610d32 0xd6c2168a318b26) (w 0x165422984f50ed6 0x1b1c426845e94d3 0xd6c2298593085a 0x29a65348760909b)) (q (w 0x2862535c66b0ca1 0xd5c05e89fd0102 0x117c02b805d00be 0x194432e8669079a) (w 0x2244529866b018a 0x1d8c39d87590eaa 0x194615d842d08a6 0x29662c98a590b21)))) (q (q (q (w 0x19440e9875704de 0x1b41ce854b085a 0x24e427a84530576 0x29a43b0876f0eba) (w 0xd43ad82d110a6 0x1b4a01ac7670ebe 0x94e2c982530b62 0xd2328c9870b21)) (q (w 0xc3c1684035933e 0x14507485387b2 0xf341e384b30862 0x1afc32685710b16) (w 0x1b3436486b70d62 0x1d6c2c982bb0d8e 0x1d8c39d8759061e 0x15743b7854f09ea))) (q (q (w 0x138c2a3875f0ece 0x261c49c8760930f 0x138c2a3855d13c6 0xee442983110eba) (w 0xd601a84e30a8e 0x261e33686151409 0x17e2534c0c5017d 0x81436985f98c2e)) (q (w 0x16c1128a6d8b26 0x29c606280c094df 0x286a539c0d513e9 0x10b452e4a758d86) (w 0x9d41274a778a9e 0x145c34f845e94f3 0x29f612e875694f7 0x752420c8410799))))) (q (q (q (q (w 0x57428580fd149e 0x1d5253fc47102e6 0x1314251811700ea 0x20943b5850701fa) (w 0x1b0436186b30c72 0x13d43b2842d0b16 0x29fc27982f30ec2 0xf6c15982cd0eb6)) (q (w 0x153c3b282ab07b2 0x1dbc2a683b90ac2 0xd423885470aba 0x128418782ce80eb) (w 0x5cc5208a7f89e6 0x1b2520c47101e2 0x128415987611272 0x290428580fd098a))) (q (q (w 0x1d7c03a875d13c6 0x15843b282ab09ea 0x11c42a3855d0ede 0x28044f7406d806a) (w 0x11c42a383bd00da 0xb441ec4035806a 0x117c5198a2880db 0x1b1c36486610d32)) (q (w 0x1d8c39d87590b26 0x1d6c1ad87670ed6 0x112c3b580758692 0xcac18a84f5085a) (w 0xd41588505065e 0xd6c28d49ef8eca 0x290608e82109403 0x4724f7c9ef0ec1)))) (q (q (q (w 0x1d7a540c21101e6 0xccc19589ef083a 0x27be3b280350562 0x128c08b815d03a9) (w 0x7c407e85650992 0x11c42a3854d09e6 0xac4195850913de 0x1d201ac765006a)) (q (w 0x29f203ac76b09ea 0x1d24f7c26704de 0x112c18a832f085a 0x15144f78a5894fb) (w 0x142c216817309e6 0xd427a876514fa 0xcbc1a449ef8896 0x27be4f7876094fb))) (q (q (w 0x20404f80af0e39 0x105c04fc0c504ce 0x1afc32d807b0b22 0x193436486b70cc2) (w 0x1d6c15d83c70c92 0x165449c851f0692 0xe3c1da83b10eba 0x27bc28282b1085a)) (q (w 0xd41bb84f50eca 0x1ee3b0844b0ece 0xd4179837713f5 0x1c7203dc76100f6) (w 0x113403a843d011a 0xcac18a83330842 0x1d841c9875d065e 0x1d7c1c882b10a0a)))))))) (q (q (q (q (q (q (q (w 0x1d63b2803500f6 0x164a03dc85d0aed 0xb441ee40af90f6 0x19bc35d861890bb) (w 0x2bc28b46198546 0x27be32f86aa90f7 0xf2a541c4ad0921 0x22c2542c66511d2)) (q (w 0x1bf2105c5810416 0x2a1e06280d51172 0x157c158850901f9 0x45c25145098766) (w 0x73c2a44a898992 0xec36d4a8b8abe 0x117c2308369018a 0x162c36086c30cc6))) (q (q (w 0x108201dc44b085a 0xec3af8a8d802e 0x128c2798133025e 0xcac199832f066a) (w 0xecc28482b10992 0xd427a87650a9e 0x82a01dc07508e2 0x128425183d102ba)) (q (w 0x1d6c1ad8a7b0956 0xcac19788d909e6 0x13d43b282b1072a 0x1d4238803b0a92) (w 0x27bc314403b806a 0x7a400682c30ab6 0xf1c1e5835b06ca 0x1afc325845f0b16)))) (q (q (q (w 0x196436486c30cc2 0xbcc20a89d90cae 0x142c3ae817309e6 0xec155839d071e) (w 0x1d64208844b085a 0x13d429787650ec6 0x11c4245803506ee 0xee2b3876b00ea)) (q (w 0xcac1998a8d09e5 0x11c4105c3910562 0xd403a803b0ebe 0xa8a01dc7610eca) (w 0xd6c51843358c3a 0xcac19788d90eb6 0x1d427a82b1072a 0x1d94216844b0822))) (q (q (w 0x2d438e4509806a 0xc9423180a3018a 0x1a5c30f82a306c2 0x162c0f4855b0d52) (w 0x1b2431a86610d7e 0xbcc20a89d90cae 0x5e40bd83e709e6 0xec4285875d02e6)) (q (w 0xaac1ce838f076a 0x1d64225842d0a12 0xddc27a852f0ec6 0x159c3b5807508e2) (w 0x1d843b280350076 0x28e105875e8077 0x11c401a87650076 0x133c53f403b80ea))))) (q (q (q (q (w 0x128205ac0f102e6 0x21c4254420b859e 0x12ac28b43258942 0x180653a86008a13) (w 0x5c061461d84a2 0xf5c158832b09e6 0x11c401a8765071e 0x18d60fc825e8c53)) (q (w 0x18a420883950069 0x1d43b28471064a 0x2d428546578076 0xc9431486570556) (w 0xec03a876508e2 0x11c401a87650146 0xc3c1a4403b80ea 0xb3c08d84a88147))) (q (q (w 0x82c26280fd039e 0x147c05140b588e2 0xe3c1d98549016a 0xec28385050562) (w 0x1d423880350eca 0xee1a78a1c806b 0x117a03ac26f0499 0x35c36d40b5909e)) (q (w 0x20a4231834906da 0x164c36386c90cc2 0x18a6181844b085a 0xf843b5884d0eb5) (w 0x1d94158862900da 0x1d7c04b83228c53 0x1d9415886290caf 0x213618183488c53)))) (q (q (q (w 0x245a314c6290ec1 0x1b6c36480d70cc2 0x164c1a7836d0d8e 0x1d7422683030692) (w 0x27f402e83ce90e3 0x11bc24b810b141e 0xa8c310865f0ce2 0x117c41283e707c6)) (q (w 0x198432686790c7a 0x1b3c36486b70d3a 0xaec22686c70d9a 0x1d6c46cc59306b6) (w 0x1d8c39d875910e2 0x1d94158831509a2 0x11343aa87670ed6 0xac432b842d0eba))) (q (q (w 0x20420c46578eca 0x1d8248bc9fd017a 0x195e314852f0cae 0x11bc5088007092d) (w 0x188432f86710bae 0x117c1f383e30546 0x1b2435b86610cf2 0x1cec3ac86c70d9a)) (q (w 0xd6c15d844d0ec6 0x12bc32f8a548baf 0x140008a0f0b46 0x19241e383cd0702) (w 0x198433586c90cfa 0xaec226845f0cd2 0x4d426544af86b6 0x1d6c2eb859293b3)))))) (q (q (q (q (q (w 0xc54268852f10e2 0x11340fd87670ed6 0x164a438c42d0eba 0x1d6c2eb875d089a) (w 0x1074213832d0692 0x14bc438875f060e 0x1d94158831509a2 0x1d9c3b586290eba)) (q (w 0x163a2ebc65703f6 0x73c2a546298a9e 0x175c3b046578abe 0x1d6446c87548baf) (w 0x117a438c7630e76 0xc8a46cc3cd11ee 0x188415149ef802e 0x28c623385469423))) (q (q (w 0x151c2a681f10ac9 0x29d61a780b494ab 0xc0c53fc36b0691 0x2a3e2ca85d6951b) (w 0x175c3b28a8d0561 0x33c52588bc8baf 0x27d445ec3c3018a 0x1d8403683e1081e)) (q (w 0x15c0058916881f 0x125c1ab838106f2 0x19e422f83c7079a 0x1adc33086590c9a) (w 0x1b3406286c90d86 0x164c4fa86c70d96 0x112c3b1873b0eb2 0x1d7448bc9390576)))) (q (q (q (w 0x10b42eb875b081e 0x119c3b387610896 0x103e3b28a8f14aa 0x2c1c0837913f9) (w 0x125c1a083c70966 0x19f431b86490922 0x19a4330866b0d92 0x175e15d845f11b2)) (q (w 0xc1c01a89ef09e1 0x103c3af87650562 0x18de4dd82a2881f 0x19c52f46498716) (w 0xf6c42984f102ba 0x1d5233ec76507fa 0x19ac32e49bb840a 0x1d5c51c871c8cbb))) (q (q (w 0x181c2318075019e 0x1b4c36486170cc2 0xd3c21685930d8e 0x1d8420889e30692) (w 0x209417a887093df 0x74c4f7875b0576 0x13c409f80750eae 0x6ec01a84d10a5e)) (q (w 0x181c3b0842d0ed6 0x1a7431e86d30c2e 0x1d9c3ae85930d9e 0x181e20889e30b2a) (w 0xd84248850f1451 0x27d423183e7078a 0x19e436386c90cc2 0x29a42c986cd0d6e))))) (q (q (q (q (w 0xbcc50c84150102 0x1b2c36186590c0e 0x16543b5842d0b26 0x1d8c39d87590ec2) (w 0x1d9c3ae841113c6 0x151c23380350cfa 0x181e207855d0a96 0x109232cc09b0849)) (q (w 0xff442984f1002e 0x96412987568cfb 0x109409f80810d97 0x18f2438c1bb09e2) (w 0x1d6c15d882514ca 0x152c43882f30616 0x19f43ae844d0aba 0x1d7c2ca87610ed6))) (q (q (w 0x103c3b380350c0e 0x19f6432876a8c0f 0x12be21684fd095d 0x117a33ec67d0ecd) (w 0xf02432c6611112 0x10b448b488980a6 0x245e3ae87670ec2 0x98445584e91051)) (q (w 0x28d406d80ad0dfa 0x1d740e987550116 0x215c22f48298eb6 0xd2409f834f049a) (w 0x354420485789e2 0xc3c42b484180b6 0x20a4455c75704de 0x6ec2088035088e)))) (q (q (q (w 0x20a63b0842d0eb6 0x3344c3c98708c1 0x289c02986db0e3a 0x1d544b888410dfa) (w 0x74c45540cd8eba 0xaac41483c1019a 0x24e421681bb081e 0x119c48b875b0ec2)) (q (w 0xd4303876f0a8e 0x219c13040cd8a96 0x1d6c0458a35015a 0x6ec01a84471156) (w 0x294a223c7610eb6 0x1bf2414c71d019e 0x20a40298841908a 0x33415984470782))) (q (q (w 0x245c3b0842d1272 0x1044303840f0556 0x14e2a384670a96 0x13b4066c01b09d5) (w 0x111e03080c08783 0x1b0c25586b30ae1 0x163c0da86c10a5a 0x140c0af816b01fa)) (q (w 0x1b6c310865f0d26 0xd5c1a8835d0546 0x119c3b585d7069e 0x1d643ad83c1095e) (w 0x13443b287630e76 0x27c2c7415f885a 0x196c36284611432 0xf0204fc42d0cca))))))) (q (q (q (q (q (q (w 0xec22f44af8a82 0x10b401dc665013e 0x84c03086fc813f 0x15d410d8971045e) (w 0x12bc04f86b70d6a 0x1d8449c8a7702be 0x153c2b083bf077a 0xe7401a852f00a6)) (q (w 0x1d9c303876f081e 0x35c52940538eba 0x1d842068a270db6 0x27e1f089170eb6) (w 0x27a0afc601049d 0x14c1dc854708ce 0x1d2029c607081e 0x117c334866b0c0a))) (q (q (w 0xd3c03186fd07f2 0x4fc0ae87570692 0x1b41ed885309e2 0x1d84303876f006a) (w 0x210203ac54b0376 0x1d9403a83e10806 0x1d84216840f0556 0x8bc531409f80a6)) (q (w 0x1adc01d440d92e2 0x1cc20685750d6a 0xefc1de806d07b6 0x10b404f854f0772) (w 0x181c3b7840f0ec2 0xd44324403b80a6 0x12441a080430966 0x19e431e83cd078e)))) (q (q (q (w 0x1b3c35b869d0c9a 0x14e2c982bb0d9a 0x1d8c3ac887105e6 0x1ce3af839d0a5e) (w 0x24b412c88570ead 0x109c22084f1084a 0x1cc3ad88690616 0x119c0dd87611272)) (q (w 0x103c01a85470a96 0x1d7c3b386070ede 0x14a039c75d0076 0xe7429787630eb2) (w 0xbcc303876f081e 0x1b2a029c03b0ece 0x153427681bb027e 0x1d8449c805308ce))) (q (q (w 0x107c43480810eb6 0xd403983bd083a 0xec3af8607081e 0x21a403640538eba) (w 0x24c272829080e7 0x10f4364871d0c16 0x3542c989f50d8e 0x100c20f86fd045e)) (q (w 0x1d9403683e1076e 0xedc03a409f8556 0x1dbc04f8869084e 0x1d7c02987610c0e) (w 0x1ca03ac40f0076 0x14c03a83b9077a 0xee207803b0ebe 0x112c3af830b133d))))) (q (q (q (q (w 0xee01d89e70ec2 0x14e05f8081082d 0x1ce2c989f7082d 0x209203ac2bb0681) (w 0x12ac2b8409f8576 0x9663b7820b1272 0x3321dfc2cd07b1 0xec066c91308e2)) (q (w 0x8bc307403b806a 0x12be1108294881f 0x158a2b0c133001d 0x121426645638912) (w 0x7de24481f6899b 0x132a2b2c4890ac9 0x121426744cb890a 0x142e243850a899f))) (q (q (w 0x12ea0a4c0e70291 0xa5c16244bb88fa 0xbfe14c82fe858b 0x52a17dc29905f5) (w 0x11f425e414b81ce 0x12fe23e84be897b 0x71a2adc4810ab5 0x39408641c781d2)) (q (w 0x140e23f8502821b 0xe1a1c5c29b0715 0xa6c1c443878536 0x51e07381468713) (w 0x43a088c0e50221 0xa5c161410f81ca 0xb0614b82c08587 0x11aa236c0eb08d9)))) (q (q (q (w 0x3ac237446b81d6 0x175e2258a1888df 0xbf20e4c0e90391 0x113450642fd8532) (w 0x188614c89fc8c0f 0x283a31ec44b14a5 0x113446c46498536 0x196e22588ce8c9b)) (q (w 0x22d1c5a30001 0x167400045a58b4a 0x62cf80008b3b 0x3ba2cfc5c701dd) (w 0x172c07745c78b92 0x172e2e680ee8b93 0xa8a077c5cf01dd 0x187c15145cd8c36))) (q (q (w 0xb8e31682e28547 0xb8a2c9c6d30b25 0x19ac2e042e38d6e 0x170e30b85c28b83) (w 0x18922e7c6bb0cdd 0x1aec2e946178d76 0x176635d85d88ba7 0x171a2cec6bd0b39)) (q (w 0x1af42e645c78d7a 0x186e35786808b9b 0xcd22e4c6af0b91 0x1a5c2ea43358d5e) (w 0x634b80008bab 0xa8a2e5c6970b95 0x197c32242a38d2e 0x168e32f85a28c3f)))))) (q (q (q (q (q (w 0x16f2312c65f1421 0x18242ee45bd8c12 0x17f630485fc8bbb 0x11b22d2c6090b49) (w 0xa74235446d853a 0x11be14e846e88d7 0x11aa236c47b08d9 0x11ec237446b88f6)) (q (w 0x11de241847688df 0x2552266c1350999 0xf94312460988a2 0xbe403a43e587da) (w 0x18b627b851680eb 0x22c2322c08314f1 0xc141a4465f841a 0x19ae13682908cd3))) (q (q (w 0x19be25984b510b5 0x146a33cc84b0c15 0x3fc10b40af815e 0x1a5e04080be8d03) (w 0x153234ec3b113d9 0x259a357c5490766 0x1da43b58a0b134a 0x1ad613d85a68d67)) (q (w 0x1ade15e82b512c1 0x28c235dc089017d 0x24dc28d46bd86ee 0x1b0e33c82948d83) (w 0x2e2362c3770a95 0x50c42d46c78102 0x1dac27b8a588d93 0x6ec43746cb8ed2)))) (q (q (q (w 0x2be27b80ae8d9b 0x1c7413780930ead 0x107a367ca050522 0x1882369c08106ee) (w 0xacc1a04385870a 0x20a652d858e8c43 0x105a420c6150521 0x13d41e0484591aa)) (q (w 0x215e33c829090a7 0x9d404188450b1d 0x219e299858e908b 0xddc209862107b1) (w 0x18860b9850a8827 0x21c6275886f89e6 0x302455c05b0795 0x1a0a467c3cb00ae))) (q (q (w 0x189434948d58c4a 0x12ea46cc16b0a06 0x1082489c5c70cfe 0x18410949178132) (w 0x1b3c10d8971125b 0x1082367c84b0c16 0x10cc4224955812e 0x13fc27e885a908b)) (q (w 0x21c6185887092e3 0x24224f1c37707b5 0xbe44fc49ed819e 0x105419c845e93df) (w 0x23a448d88c3078e 0x27de46d8a1b1122 0x2d2162c0090589 0x4b425d40b586b6))))) (q (q (q (q (w 0x27f642f857113f3 0xf6a506c37f13ed 0x20405d4a0f80c6 0x28661bb8a0e9423) (w 0xbcc20a4a2793de 0xec238837709d6 0xd0431382c49463 0x28e61fa84570b9a)) (q (w 0x2972525c0d50521 0x4a42b94a598aa2 0x1bf252fc4b90a3a 0x118c49c83f9117a) (w 0x298e1ad876f016a 0x22f43ae837f119d 0x233e23280d50dfa 0x8a429d81df0521))) (q (q (w 0x67c0d180ef0aa6 0x11642098625113a 0x233c1f0893907ea 0xd6c531842b0852) (w 0x230c535863f1096 0x1a942c986151122 0x1d6439d876f11b6 0x208c44e44138ec6)) (q (w 0xfe438e86fd01c2 0x3142318465085e 0x212c44888c30826 0x140a209c76f06b6) (w 0x208e2c5858f02d6 0x118c1ae80df0db5 0x1a44281489d818a 0x163c1a888d88d23)))) (q (q (q (w 0x22f42a884630b16 0x286c47c87590ec6 0x1bf41f883f51272 0x1282467c76f07f2) (w 0x233a46cc2cb0986 0x24e41fc86fd144e 0x2244461841307c2 0x284c2c744138ede)) (q (w 0x23e420988cf8aa2 0x236c50d88c31076 0x104e216876f1122 0xd6c42788bd08c5) (w 0xfe437e89390ed6 0x11c446c48bd8ede 0x11e023838891b3 0xd21c4c06307b9))) (q (q (w 0x187c3384a1391b2 0x175c023841494c7 0xb161628340808f 0x11c23783390921) (w 0xa8c31286430ce2 0x162c231856906a2 0x272448d88f91186 0x1d9c46d8a1b1122)) (q (w 0x1d643b184f51426 0x1bf451387690eda 0xfd41f483f107f2 0x64c14a4a1387c2) (w 0x1244255856f0a5a 0x1d9c1a78a658672 0x246c4618a3108c6 0x22444fd86151392))))))))) (q (q (q (q (q (q (q (q (w 0xddc2c988db1436 0x1894338846f0076 0xec1c782b1062a 0x1db43ac87630eca) (w 0xfe437e8a270ed2 0x284c1f083f507e2 0x190c53280469463 0x118c1a783510546)) (q (w 0x18544e4891b1186 0x164c46d8a1b1122 0x23641e0876708ce 0x289c3b48a131462) (w 0xf843b687590ec6 0x1bf41f883e907ea 0x24e445e8a8707f2 0x27d2023c4130ede))) (q (q (w 0x22f60238413950e 0xf32509c47114a9 0xd4432482bd000a 0x23a4461845f06ae) (w 0x1cec3b188db1122 0x11c45e875d13ee 0xaf623884ea808f 0x1192023c42d008d)) (q (w 0x80408648bd950e 0x12542bb81270006 0xa8c1ab84b305c6 0x27243ac87630baa) (w 0xc641a040039076 0x142d2410d8636 0x15c42598623024f 0xc321838b0aa2)))) (q (q (q (w 0xf341d08043021a 0x23a441d863f078e 0x1d8c15d88db1122 0x11c3b7873b0eb2) (w 0xe2a001c9390eba 0x8061e383cd0086 0x191a05dc08d0175 0xf34021838b024e)) (q (w 0xcfc26d4043878e 0xddc50484710ed2 0x286c34488db1076 0x20f2093c2b30eda) (w 0x10a171c0350986 0x20ec4fe45d5856a 0x31405d49f791b6 0x49c1e580bb80ae))) (q (q (w 0xcf423289f70b06 0x10f423682010e3a 0x17b433f86710c82 0x14343b185cd0c4a) (w 0x17543af88c30ece 0x1cec46d88e91122 0x27da093c4390eb2 0xf3219ec5cd0cfe)) (q (w 0xd5c15a84650176 0x10e42a8871d067a 0x1d643b18127087a 0x1d74023875f0ede) (w 0x23a4001850d1272 0x10d444888c311b6 0x2ee18884208007 0x18dc10041278122))))) (q (q (q (q (w 0xec16a82a293fb 0xf1c10083770c86 0xa8e3b687590ec6 0x1d9415883910075) (w 0x15c44fc85748c87 0x146c0b2858c93f3 0x14e40ee80ef09fe 0x12dc312867108d6)) (q (w 0x15444f98a5f0ae2 0x23e446d883b0d4a 0x28264b389371436 0x289e28b85830ae1) (w 0x1db415182b31079 0x1d643b184d11412 0x1d9c46d88e90e76 0x297e14689f29463))) (q (q (w 0x58407788a7028d 0x146c52f846d09ba 0x1d8c518876909ee 0x286c47c86890e76) (w 0x19c43b58967126e 0xcd431285db095a 0x289c25584b9096e 0x1d643b18439086a)) (q (w 0x259c49b88db1076 0xd6c44888c308ca 0x1d7449c80030ed6 0xe1a001c0470ede) (w 0xe1e29c85370092 0x12de282830709d5 0x22f2453c0910841 0x1d8c2a8833d06ae)))) (q (q (q (w 0x143444888c30eb2 0xe4c50148bd8916 0x1dbc45e876d144f 0x11c3af8003084e) (w 0xa4a45ec4350872 0x3bc13d858d02d2 0x1cec3b1845b0452 0xbfe17f83409463)) (q (w 0x28c41c3848d08d2 0x18942f686310c82 0x15c425a84b3066a 0x1d643b189f30aa2) (w 0x20ec35285930c2a 0x18fc50d88f911b6 0x28c621a84391122 0x109c1c9808d083d))) (q (q (w 0xcf2532c43d0e3a 0x1d8c1ab835b1462 0x154421a84390eb2 0x22f45188766867b) (w 0x29943b683c30ede 0x22f6023875f0006 0x282427b8a5f0a35 0x119445e876b1092)) (q (w 0x29943b68551067a 0x1d643b18439086a 0x11c3af876f0e76 0x236c41d80030786) (w 0x259c49b88911186 0x28e417988a6867b 0xfc41e187590ec6 0x49c3b448a7884e)))))) (q (q (q (q (q (w 0x1d7c21388a708d2 0xe1c21e871d0872 0x236c44886a50c7e 0x10e42a885ed0c82) (w 0xfd41e187590ec6 0xc6426d48a787e2 0x229c00148bd8642 0x1db43b7833d008e)) (q (w 0x1d7c2138003144e 0x230c4674003808e 0x286c448883b11f2 0xcf6001876f11b6) (w 0x1c72453c5a70d09 0x244a467c0cf1476 0x5ac0f0812d05aa 0x163c2b8857504b2))) (q (q (w 0x1dbc39d87630b16 0xc1c32142598ece 0xb8c26182bd1413 0x155c15142e3907a) (w 0x11c417182590566 0x1db43ae875f0ede 0x169a12cc76b0ece 0x4b434284fb03c2)) (q (w 0x27dc2c5858f0ae2 0x23e446d883b10be 0x4ac14742e39436 0x13ec077822d0aee) (w 0x80419c84db0b0a 0x17b4338864108da 0xb8c2ac85570c4a 0x1d643b182590ed2)))) (q (q (q (w 0x11c3b783370e76 0x185419e80b50eba 0x236c41d88e90b26 0xd5c50d88f90d12) (w 0x2244461845f06a2 0xa242c742598006 0xb8e50d88f910be 0xaec171855713f9)) (q (w 0x1dbc3ac876304b2 0x27d419e875d008e 0xd441ab88db11d2 0xc44888c308be) (w 0x2714048844884b3 0x9640018412867b 0x104e462846084b3 0xa9c01d49f78522))) (q (q (w 0x26224fec7651426 0x1c743ab82750386 0x109404080910136 0xf6c03283110eaa) (w 0x15441fc86fd07c2 0x208c35083869313 0x19c4349864108d6 0xe22349c6250bda)) (q (w 0x1a4c18a82b10596 0x1d942688989071a 0xfd41f087590ec6 0x1bf43af83f107d2) (w 0x122c2a8850d07f2 0x1bf41f08a0e8d27 0x97c27246a187f2 0xddc29d81bb0d9e))))) (q (q (q (q (w 0x15441fc86fd0d42 0x117413388db0d4a 0x19041c384d3058a 0x13e42e685ed0c4e) (w 0x23e431f858b0b1e 0x236c50d88910d4a 0x1d8c24586930ed2 0xfa41fa875f0eb2)) (q (w 0xb163b6855107e2 0x162c27a831109d5 0x18dc1c3445d8aa2 0x11743b4846909f2) (w 0x286c35288f90b16 0xb143b3847511b6 0x1d643b1876d0aa2 0xfc41f483f50ebe))) (q (q (w 0xa94153833c858b 0xcf61c9803b0622 0xc16283930d41 0x964023875f1272) (w 0x2a1c49c40478ede 0x2244461846304b2 0x11c3b5835b0006 0x5cc152850a8007)) (q (w 0x11c415e84f3006a 0x12a417484a2808f 0xb16542846084b3 0x75a22ec26d13d9) (w 0x994272c26103da 0x1a4e00d82608c6f 0x1a860ae808f04c1 0x1632367c60b0529)))) (q (q (q (w 0x9bc494482384de 0x27b61bb83c69313 0x1b42507c56d0b1d 0x20f43b346d18576) (w 0xe00187609463 0x84251cc1d3120d 0x16540014a5f83a6 0x29e621c862294ef)) (q (w 0x110e22184410561 0x1882467c0c5119d 0x188627584f30666 0x522542c0c513b9) (w 0x2ea2edc5c90bb6 0x213c2314a8d812e 0x29dc3b5835b151f 0x233c3b08a8d084e))) (q (q (w 0x18bc2f64a918ec2 0xaec18c8a9385fe 0xe941ad809f07ce 0x2a46548875e874b) (w 0x10e454ac8d50979 0x119409582e1086a 0x230c28b851b08c6 0x2a5e4b38891126e)) (q (w 0x2a5a43cc8790a35 0x16543b5835b09ee 0x159c3ac87630916 0x136a54bc7690006) (w 0x37405f4a998b06 0xbcc54c85369537 0x23420f842106ee 0x1daa54cc43d0e3a))))))) (q (q (q (q (q (q (w 0x2a64231835b14ee 0x224435286891186 0x1d9c23488db1436 0x1db43b4875f152e) (w 0x1daa53bca910ec2 0x2a5e1ad8a918b2a 0x29da54cc08d14d1 0x29de3b0875f119e)) (q (w 0x76254ec11b0945 0x2a7e10c821703d6 0x22444618a8508c5 0x2a5e2138003152e) (w 0x2a86165840107b9 0x1d7c3b08a9714ed 0x209e1d7882694ef 0xac254bc50509d5))) (q (q (w 0x117a551c40107fa 0x82a552c43507c6 0xac2553c4a105ce 0x169a204c409080e) (w 0x146c31184b1033e 0x1d8c5198a2d0a2e 0x1072516c73b0eb2 0x9bc1484aa9872e)) (q (w 0x2a560958a949557 0x2ab628b851b05c2 0x1642557c26f0525 0x17640a34ab18a26) (w 0x1a9429b41478b3e 0x22740294ab391b6 0x212c44886610cba 0xdfc50683eb0dfa)))) (q (q (q (w 0x1d8453b842d0eda 0x2276007803680a7 0xd6c506ca87151d 0x1d7455ac5950ed6) (w 0x29dc216800300a6 0x7e42b140538ec2 0xdf61be838494ef 0x24221c2c0b51521)) (q (w 0x10b41c24ab784de 0xf4401d4ab98006 0x20f423882e7154e 0x131c504804687a3) (w 0x156c15084bc898f 0x282606a84648543 0x2822553c32d0561 0x282611d86fd07d6))) (q (q (w 0x1d8255dc1d304bd 0xe1255cc3e11572 0xf843b0800314ca 0xe160298ab90ebe) (w 0x2184248846709d5 0x1d9c15d83c70c9e 0x190c1bb8307057a 0xd63af803b006a)) (q (w 0x151a316c35b0c59 0x1d9c23982bb13da 0x29ac316876b0982 0x1da442588910d32) (w 0x12ac177857d006a 0x2ae41f087610006 0xd61c2875d00a6 0x2d453584350085))))) (q (q (q (q (w 0x1d64021c2bb1122 0xf843b0852f0e76 0xd41e887671572 0xe143ae833700a6) (w 0x2a5201ac0031522 0x2a9428d84390baa 0x13dc3168043016a 0x212c34c866106b6)) (q (w 0x2a441e8c89114d6 0xe143ae80350ed2 0x1cec3ac87631572 0xc029852f0ace) (w 0x33201ac3e10ec2 0x18b428b876909ea 0x212c3b5869906b6 0x14c00184ab0982))) (q (q (w 0x2ad400143858ec2 0x13063ae8761085a 0xf9c1f182f50c49 0x19c41bb83c7082a) (w 0x14bc268846f0a8e 0x1c4b045d588ce 0xde41c0835706a2 0x18fc21689ef00ea)) (q (w 0x15e42ea43819122 0x124424a83810ed2 0x29ac32e89c90576 0xe1444888db0ece) (w 0x1cec3ac87630956 0x1d84216800300a6 0x105c0ea86c48703 0x8f405f80810116)))) (q (q (q (w 0x31406786fd0e3a 0x2d42318a0907d6 0x16042ca876b06b6 0xd43b0800300a6) (w 0x224432e884b0cc2 0xa2c258851c806b 0x118c55283e712e2 0x1dac1ad80b504f2)) (q (w 0x1d8c06687670b2a 0x14c001873b0eb2 0x13d42c786990cc2 0xe0401a854f0b16) (w 0x1d84216884b0d7e 0x1da427b8a90816b 0xd42a7858b016a 0x10b4001884b0d7e))) (q (q (w 0xd626083810ec2 0x2d615982bb1461 0x1d841ad88cf08c5 0x212c33080350ebe) (w 0x10a066c0031522 0x1da42638767074a 0x1d643b1850d0c5a 0x1a643b0852f0e76)) (q (w 0x1d74448863f1096 0xc0668427144e 0x12ac02980350ebe 0xcd2021c0031522) (w 0xbfc151863107ce 0x1d643b184d1016a 0x116451640b58a5e 0x1da427b83d1155a)))))) (q (q (q (q (q (w 0x1d643b1835b016a 0x182c29785670e76 0x18fc42586bf0d32 0x10e421a889114d6) (w 0x109c513875d0ec2 0xd43af8003019a 0xc548804300a6 0xd630c846e8007)) (q (w 0x1c74021c093017d 0x151a029c0c5019e 0x74c52040b5872a 0x11bc2e7859e819b) (w 0xe061668874866b 0x21c431082ab1551 0xe961858348870b 0x19741e586c7082d))) (q (q (w 0x12821e8c0c514d6 0xf444fa44c1859a 0x131e1bf83d19122 0xbf4315829f0585) (w 0x105c006803f0b4a 0xbf61e583c7082a 0x26322eac12310b5 0xfac455462b859a)) (q (w 0x193e24c834c8c63 0x13dc26089370a11 0x118c3b484770cce 0x1d8448e834f0c56) (w 0x13dc1e087688a13 0xd941b08a2909ea 0x18f4425866108c6 0x2a1c284876708ea)))) (q (q (q (w 0x1d6c39d87590ec6 0x16543b587610006 0x28744fd45098ebe 0xdfc001875b0d8f) (w 0x22ae10d858090eb 0x20453448cf8a9e 0x246c330841708c6 0x1c724c6ca1b1096)) (q (w 0x27be06280cf0d76 0xdfc4c6834f10e9 0x1d843af85090eba 0xd3c54745098eda) (w 0xe16185838490eb 0x282600183a50eb5 0x9ec3ab80530b6d 0x1b2c27b884b04de))) (q (q (w 0x2822029c76b0ed2 0x142402989ef10ea 0x1082029c7610b2a 0x3416145098886) (w 0xbf2006c3cb078e 0x28c3ad42c386fe 0x2a1c23142fd8006 0x230c17e85b7869e)) (q (w 0x2a5a504c7611122 0x22dc2c74a278606 0x131c1d2875e916f 0x1d74001875b0eda) (w 0x1d84504893914ea 0x15442c744c780a6 0x149417683249413 0x1d9416684c1123a))))) (q (q (q (q (w 0x27be4f789f4864b 0x27ba421c84308c1 0xc3ad83251272 0x131c23b80530ec2) (w 0x6ec4838756864b 0x163c29c826704de 0x1a9442586bf0aa2 0xc943b3846911b6)) (q (w 0x14c3b784c70ed2 0x68c2d340538eda 0x7740e44325833e 0xec1bb86c6898f) (w 0xea363c34b058e 0xd3c17e4757858e 0xbf63b0884f08be 0x1af650586bd0829))) (q (q (w 0x169c34286ad0541 0x145c28d812b02ca 0x287435e42a183d2 0x1894355855a8d7b) (w 0xe4c35e875e8d57 0x1a242c5854f0a8e 0x224450d86bf0cba 0x1d6c48e84731096)) (q (w 0x1dac3b484f70006 0x28a60308a2093df 0x7a435583a31129 0x224435f8a6b0b16) (w 0x1d643b186cb1096 0x1da427b80030eb6 0xd944f7875d0ed6 0x213c22f834f06c2)))) (q (q (q (w 0x14c297876105fa 0xca44e642fd8ed6 0x1d8442588648653 0x2196001875b059a) (w 0x1d744fe837707a1 0xd3c2a786bc912b 0x1974344845f0b16 0x224450d86610d7e)) (q (w 0x22543b484f71096 0x1af6001875b0ed6 0x1aca44ac30b008d 0x173c317846d05f6) (w 0xd841b285570bda 0x198435f845f0b16 0x22543b484f71096 0x122c43286bd0ebe))) (q (q (w 0xc3ad87590ec6 0xbf42b3876b0a5e 0x1b2a359c76100a6 0x15dc1a786c70512) (w 0x212c33086b108be 0x12b4001875b0c7a 0x21a235ec76b0ece 0x19f219ec393067a)) (q (w 0xcf423985470a9e 0x1d6c35e875f0726 0x1d8402982fd0006 0x59428c46bd8d66) (w 0x4944b880ef0b22 0xd841b284930c4a 0x151c22f857708ce 0x1a6435886bf1392)))))))) (q (q (q (q (q (q (q (w 0xde42a785590cc2 0x19f442588db06ee 0x1cec3ac876307a2 0xde63b58767095a) (w 0xd841a282b30545 0x1984535845f069e 0x19f442588910aae 0x1d6c3af830b0ed6)) (q (w 0x169a151c52f0006 0x14642bb81650252 0x1ac41b083650c46 0x29ec2ac85570d32) (w 0x13dc33e884b0d96 0x1d741bc82a30ed2 0x1acc3b384ad0d7a 0x1d8439d87590ec6))) (q (q (w 0xa8e17e876b00a6 0x1aaa17ec4ab094d 0x162c15081e906c2 0xde62db891c8543) (w 0xa82023c30f008d 0x1b2c42586990d7e 0x1d8c023876909ee 0x1dac297873b0eb2)) (q (w 0x1d741f183e70916 0xc3ad884f06f2 0x7a41d386aa808f 0xde61a780a28543) (w 0xf461c7855d0a8d 0xa862c882a10b15 0x118a2dbc75707b1 0x105c040837914d2)))) (q (q (q (w 0x224432e85b706ee 0x1d6c3ae833d0ebe 0xf8402987610006 0x27ec3af433d8546) (w 0xf141a282f30616 0x19c423784910566 0xd8415086250a1e 0x13443ac8763069e)) (q (w 0x28a1e2c3e307ce 0xddc4c6437186e2 0xc3ad83710076 0x190a287c0d70db6) (w 0xc2c1b8834906da 0x35c36d850f0ebe 0x1afc4e483c508c6 0x1dac297884b11b6))) (q (q (w 0xcf4001875b0ece 0x14c1518047109e 0x5942e543718ec2 0x145c28d86a90962) (w 0xe9c0f483610ab6 0x1afc519858b0542 0x13dc42586cb0d32 0x11c3b383710ed2)) (q (w 0x1d8439d87590ec6 0xa8c3b580530a5e 0x24741a78a0c808f 0xc3ad85671272) (w 0xfa4427833c86e3 0xcf63b082a3008e 0x48c24a80090581 0x18942e680ef0c4e))))) (q (q (q (q (w 0x162c1b081650ab2 0x1afc4e485170a32 0x212c46d86cb0d32 0x1d8c19e876909ee) (w 0xfa41fa873b0eb2 0x1d9c256800307e2 0x1dac3b082a306e2 0xc0c41b4047808e)) (q (w 0xcf61b5897c8547 0x29fc158436b8692 0xdc62db838f0eca 0xf1602385950edd) (w 0xea287c8390cd9 0xee3b282b1071e 0x102e15282ab0815 0xd342dbc019017d))) (q (q (w 0x190e27a852c8c4f 0x19f61f089f50ec1 0x1ace06285ff017d 0x29d4001875b0cfa) (w 0xcf233ec76107c2 0x1af61df891d071e 0xc0c01d46c78eca 0xdbc48f403b86e2)) (q (w 0x26ea01dc03b06df 0x15c032840d0376 0xac21b8c3db0a9a 0x1bf41b8838f0cd2) (w 0x118423183f9069e 0x236c2d584730eca 0x1b1c01d884b0cc2 0xdbc54380030eb6)))) (q (q (q (w 0x27d201dc0030eb6 0x24e4001875b0d66 0x159c49c8a750ace 0x14c3b0867d0076) (w 0xd2a01dc3c5008e 0x2334161404786e6 0x14e230866111d6 0xf2a161c3e908c9)) (q (w 0x24043ad436f9306 0x1d7c38e808d0006 0x109c3b0842d087a 0xebc1cc40038076) (w 0xdc613682508077 0xa521e2c32f0561 0x182c23285770a2a 0x236c42588c31076))) (q (q (w 0xdfc1e5440d9122 0xb3420183888cd3 0x19f606286ba8713 0x183a359c37f078d) (w 0x234412846c78aa2 0x1b6e179809e8d97 0x52a39dc083082d 0x1de22ecc59f0bb2)) (q (w 0x22404b871f1492 0x7b409780fc8eaf 0x9940c8818d1352 0x1d8e0ab812f84c2) (w 0x1b7406e843d0e3d 0x2fc3ba885106ba 0x1d5c2138421061a 0x9843b8475793ea)))))) (q (q (q (q (q (w 0x6343aa476584ce 0x1de23b4c1930336 0x30a3abc7570c7a 0x25c41bc30d10da) (w 0x112c22687790eee 0x14840c6483992ea 0x10b455b484f89e2 0x1d5e41c875690cb)) (q (w 0x13a44ac15704c1 0x1bc1d481e3007a 0x29420b812902ce 0x23341488293014e) (w 0x19b433086150b86 0x286420b403d84da 0x5b41fc88cd0dfe 0x1e142ca878911ea))) (q (q (w 0xb742ff877506b6 0xf8401e8463069e 0x1de4136842f0eae 0x25404b871f0ee2) (w 0x1cf43b980810112 0x174201ec8390efa 0x4a40b3831f0752 0x1c7a027c0a7014a)) (q (w 0x1be06280cf0d76 0x29e1498aaf0ec9 0x24220b3c43d130d 0x1e220b6c27d087a) (w 0x18c37f41e3845e 0xea60148754863f 0x170e21688c7155d 0x1e2447a83f9063d)))) (q (q (q (w 0xf6037803c863f 0x1dea037c47109e5 0x19e4452403d807a 0x1d9609f818c8ba3) (w 0x1e0c3aa8199138d 0x1d56130815d02ae 0x29a463c15d04c9 0x16543c287690cf2)) (q (w 0x20e400d8757063e 0xf405f80c50186 0x1d5a053c3490ef6 0x1dec01e80bf018a) (w 0x69421e88d68ed3 0x37c06d86dd0e3e 0x25c42c848d1818a 0xa441498129044e))) (q (q (w 0x19b4331861511f2 0x1df439e877308c6 0x1dec46886ff018a 0x1de2331c03d017e) (w 0xf4213842d1202 0xfcc33148d78ef6 0x2fc46886ff07ee 0x1dec18f85950f0a)) (q (w 0x1b72331c03d0186 0x1c7c3b880dd0eaa 0x198c133827d04de 0x235c2318667126e) (w 0x1da418f85950f0a 0xf405f80c50186 0x29e053834f0ef6 0x29c3aac8390ef5))))) (q (q (q (q (w 0x30c18f8756814f 0xf43bd80bf018a 0x1da634d89c6863f 0xc440d287830526) (w 0x1de406e84210dba 0x109c21e842d0e3e 0x3143ab87550cc6 0x1e141ad803d017e)) (q (w 0x29c3ba831f0b2a 0x55c1d4431f8ef6 0x1dc406e82610dba 0x99c13e826f0e3e) (w 0x2fc0538775063e 0x1140e4403d807a 0xfe411789f6814f 0x8a413c82908393))) (q (q (w 0x6540cb859e863f 0x198e4598aae8753 0x10bc22e475584de 0x9a4113829088bb) (w 0x6540cb80ee8eaf 0x9840f682649073 0x23463bf80fc9167 0x196a46bc5510a6d)) (q (w 0xebc2a3465b885e 0x6c40c649098772 0x242623889089273 0x6324bec3af0729) (w 0x47c0c849878a56 0x26ee0ad898d9356 0x21ba45bc551116d 0x137a437c2bd08e2)))) (q (q (q (w 0xa43ba49ef85ee 0x2516041894493ef 0x642164c2c90561 0x19ec24b49fd81fe) (w 0x283613a872a8cf7 0x256a50cc9a51415 0x257a4adc0c50326 0x110c5064a2d812e)) (q (w 0x268a506c95f0fde 0x7b414249a38442 0x268a520c1751463 0x31402b8a4984de) (w 0x1c2c0338975017e 0x264c51680c300c6 0x884137883494cb 0x152c20f854f084e))) (q (q (w 0x6ec0e187f70726 0x25d405f80c514ca 0x18c385895f00ce 0x29964c98a2d0186) (w 0x99c53ac1bb1345 0x243453dc26104ca 0x25d43858a650f26 0x15c0338063018a)) (q (w 0x264c51680c3017e 0x14ac1ba4a6582fa 0x23741a4882b0662 0x37c486830d126a) (w 0xcc604c833702fa 0x268c0dd890d04c9 0x1c2c02b80c502fa 0x1e4c04c80c30662))))))) (q (q (q (q (q (w 0x83c132433194ca 0xcc401e890d0322 0x1e4c0be80990186 0x1c2c53a82648663) (w 0x19c031877b121a 0x3140be8057016e 0x1e4c1988897121e 0x237648787928663)) (q (w 0x237405b890d04c1 0x27c246ec79302fa 0x99c46e490d8442 0x239c14a43318662) (w 0x268e47e879291bb 0xec455343318662 0xb944f8c4250842 0x25c53ac34d0692))) (q (q (w 0x29943f7830d14ff 0x2a462958940950f 0x7c40ea4a958066 0x30a54bc54d0a8e) (w 0x5c4c64aa7812e 0x2ab611d82129553 0x19d40dd80e31062 0x64c019895b0fea)) (q (w 0xd340c682b3115a 0x17fc00c8017069e 0x30c04080c10662 0x26cc39587ef14ca) (w 0x644e54675950e 0x19d454a818c956b 0x2ad455485ff002e 0x225c07f80c10186)))) (q (q (q (w 0x30c0448a65150e 0x2a5611d80e28ceb 0x19d455ac0170321 0x209c1ee46758186) (w 0x163255bc34b104f 0x15343fb4ab989f6 0x238c10281bb0386 0x11cc11082950c16)) (q (w 0xd3406282cd07ae 0x64c00b801b017e 0x15c0c781910d1a 0x19c3bd80630e16) (w 0xcc433a8a87112e 0x182c5554abd94ca 0x314110820711c6 0x1c2c02b8089017e))) (q (q (w 0x225c033877b00c6 0x3fc1988675150e 0x239c1484abf957a 0x2b06136822111cf) (w 0x18c3858057018a 0x225c33a80670ef6 0x2afc3958abd01fe 0x2632198c331150e)) (q (w 0x6400b834d059a 0x19c1988abd817e 0x299454388970cea 0x19d64ee895e8663) (w 0xf7c1ed82e705a1 0x151c0f8854c85a3 0x7542a64a658726 0x18da532c39314ca))))) (q (w 0x24343824a8782ae 0x5c061805700c6 0x1edc0c781910326 0x314198844d089e) (w 0x2afe4b981c30cea 0x2afc3c68099150d 0x7ec4af8331089e 0x157f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,11677712430),(6,6937391252185562137352696987500616),(26,282282369181081207639739269186),(29,133055538471123),(30,1490998),(33,120409073909917),(35,132505044304017),(39,212523165492200682788326650029407069528578917757329434),(41,10505725096662711347581582543027477927166791139360),(54,8486475169637500305608),(55,1094503917571096746),(57,423388948615282714),(58,826976288808761382545797021775),(61,544992735825428536),(79,100949475365906288218857546),(81,15772287183),(83,282280554095039643588122443803),(87,508965588073840688),(90,9003105606939157643476),(92,10738679831),(93,129207382007962),(102,73450729886136926427529384),(119,14905419600110310195234),(134,12322848430735546228806),(135,10847144907794660253702),(136,10847144912192706764806),(147,129207382007965),(151,1026923531123114138),(163,247605539200129040543652315170),(164,1342130966160048171),(165,1342130966965354539),(175,423371354281492506),(179,3579091737046895820829),(182,3579091737046358949917),(227,11289668611578937106450),(228,36573585135081778722373657),(229,2312442300355490579888528234397714),(241,1116992766971658265),(251,136355885252793),(256,6937420966373282454330931436748870),(261,8560329705974331457736),(289,136351858475181),(293,7505387856700126030729720984199195),(297,423370803921633306),(300,127008761258150),(336,63140763971218915807341201539184787522),(337,129206509478033),(350,1094504467595583690),(352,12027664488512367419398),(353,106389936675054051826204704),(354,240188780772721991280060792854),(356,8523422699330979070151),(360,1035946125889749142),(369,4464634535077707710497),(381,1486237360290627659),(382,127006881923177),(383,6775141880085588885621298107613254),(399,175929981050912),(401,120410617782426),(402,15089945614031377539106),(404,1026942225639629000),(408,11744837727),(410,282282369181081190045405478946),(414,1085492868750647503),(437,1085492868750631114),(439,12618266552442901160018),(440,1414162721406165018),(444,15772278865),(446,2332724719933924086383570313297926),(448,8523422702080295076047),(450,73148867582310617599099087),(451,916177787583101432530488442964),(452,8523422700980246511769),(453,12470512453668838203410),(466,129207314809039),(468,14315123789751940145186),(470,1094498968359362743),(479,1040450275608510671),(480,15839617250),(482,1067478470241165512),(488,1121529913046393045),(490,34156139369264188121284678),(498,122408203798455938494070850),(513,1026940026482163865),(516,1121521666105114777),(517,136354006221005),(518,36574175444404037701009440),(519,4464634531777024884761),(521,11843246596168608317472),(545,1026942225773822109),(547,12282232985),(554,14362075215),(558,29319919523416563444482077),(565,194620672491619),(566,194621209362531),(567,194621209395299),(569,15705358563),(570,16242229475),(571,16242262243),(599,1441182120549810201),(603,1085496717980950733),(605,13282160193960348811304),(606,13282196222757367775272),(607,13282196226605859799080),(608,1044962122311327951),(611,282280554205729115229634494482),(613,1080992019110232232),(614,136355079839911),(615,1117024664621220008),(626,8929066404873313271962),(641,13429734148749316948012),(644,8412701696994047139994),(645,131957301805228),(647,194067560792096),(685,13724918087124272185396),(688,109962371203209),(689,134706416484532),(690,136355885252788),(713,3539038),(716,1751936541212688390),(717,2332732149689300277561914638516250),(718,1769950939722170374),(719,14315123789751604543522),(720,963869287847886934),(721,1823994135250616326),(722,1842008533760098310),(723,15089887040847405711394),(724,279806791444465651411241377818),(725,3449143),(726,226507180834876),(727,2810167),(728,3547451),(729,4908912629092225638790574159167510),(731,1663136),(734,3350811),(735,133056142303399),(736,3514653),(737,29319919523412165397970976),(739,14499591230488700059682),(740,14647165183078376472610),(741,14794739135668052885538),(742,14499591248083033849922),(743,3187043),(744,51681006387248),(745,3186983),(746,16617053857906804222948496783695994914),(747,1558298803491651610),(748,262473513614047507931055063074),(749,262473513392659557448776220706),(750,3350827),(751,2629935),(752,13872496542762007986201),(753,2548015),(754,3481903),(755,3547439),(757,3186995),(758,14315123807345938333762),(759,2892087),(761,1044962120432017583),(764,3547447),(766,3350841),(767,13960339611),(768,2580574),(771,29319698144468883111936022),(772,2332704912893443004169322554933270),(775,4464634531777025081376),(778,3547457),(779,3187015),(780,13097638698481107927106),(781,3252585),(782,423371354281426970),(783,3318099),(784,1080993118353596618),(785,15052993570294320398402),(786,14942313105852063088706),(787,13893157024),(788,208923651702844),(789,129208120172751),(790,13577312603838975057999),(791,3187019),(792,103366736668787293322403865),(794,1103484725191131290),(795,1089973926376063130),(798,53332421574688),(799,3514703),(800,3187027),(801,1085495067505197165),(802,1414180314733232157),(804,247615514129579597174357114886),(806,29319845722928921377816598),(807,1049465722005741770),(808,173180329885756),(811,1121529911972389045),(812,120410617757883),(813,29319808829438021958082586),(814,3514715),(815,102266997989527),(817,2213875027614258954266),(820,103367400751576146292432918),(821,1441184320109936669),(823,20106703344301110340738612848971055138),(826,13825736799),(827,1666398390298755122),(828,2629726),(829,1400676115538296870),(830,1286177),(832,101167351906343),(835,2974017),(836,3416427),(838,15772016806),(840,14610325769466728251436),(841,111613048217754),(843,1310747),(845,3023169),(846,133605831188693),(847,3023201),(848,129205234262173),(849,3416435),(850,3449203),(851,284758551601710759150759493654),(853,2434178864865468816033824912195636),(855,133605831123122),(857,103367400751576146292432966),(858,15089887045795744907298),(859,2028456387322359838346025126608914),(861,1310877),(862,73451135912689123112706255),(864,1914091971287842864),(865,51680804995104),(866,134156727500883),(867,4464630028177397710880),(868,145657470096019569166547312004427082432546),(869,1562782060006162458),(870,100615380738099),(871,226503153811488),(872,3800452665933491200022),(873,120960976576539),(877,100952795824878851417890895),(925,104575551798932480008347677),(938,265738769112760346),(939,1441184319908610073),(945,125356876357786),(946,11812593707),(948,1445717609974202416),(1040,1094495120471548102),(1041,208914994790459),(1042,12322934001327489499206),(1043,68916704768359992030445718),(1044,63777983397948),(1045,13893189833),(1046,3383655),(1047,1445712111812001830),(1048,1117019159009239136),(1049,1117019161626460249),(1050,522468138336845856),(1051,120410953343130),(1052,14905419600110645796898),(1053,3449209),(1054,1094503917638443206),(1055,3383599),(1056,238048294404128),(1057,13909281932424078098464),(1058,4280068013498871275549),(1059,299616551934922587820161171488),(1060,13872496542763753201752),(1061,3383390),(1062,129206576603341),(1063,1085496716369977514),(1064,436900846807679008),(1065,15772434541),(1066,3383611),(1067,51681073496096),(1068,12550791334),(1069,2028448957264014187371642338213922),(1070,8486475169637231820950),(1071,544999332895195192),(1072,3481959),(1073,1914086473058533414),(1074,29319919523416563444482080),(1075,14020043460559512240179),(1076,1058466873409683663),(1077,544999333566332984),(1078,8080642292017678991511),(1079,8966198612941531087050),(1080,8855495625552529318092),(1081,1094495670428688586),(1082,941305654743367712),(1083,113813212455110),(1084,1508768004824498224),(1085,508966138500857936),(1086,4464621029226762076208),(1087,1026937277300465809),(1088,1026937277166215368),(1089,126458200187082),(1090,11142297321521979711530),(1091,103366643630123),(1092,73752592536779443454320793),(1093,1094478076094898346),(1094,1441214006924009504),(1095,8855419025868775497821),(1096,3506270),(1097,1080949679992578107),(1098,103366643802266),(1099,14631485535),(1100,1040440377856114857),(1101,111225640025567413313937456),(1102,62871522110316104501043340),(1103,8043712770668483002454),(1104,14429905050),(1105,1396182408629731366),(1106,175925820325936),(1107,13318999609771288756258),(1108,118211527385238),(1109,1121530463204868153),(1110,8892366596800853450951),(1111,132502896615594),(1112,102266998014131),(1113,102816485294234),(1114,1044962122311065775),(1115,1589837196633538620),(1116,14429716633),(1117,118208238665881),(1118,1630361895557636173),(1119,720660613042978870),(1120,102816753819802),(1121,3514721),(1122,2892097),(1123,129205167079578),(1124,3481935),(1125,3121473),(1126,3383643),(1127,1121523865060548665),(1128,819754099772031030),(1129,3416379),(1130,13318999627365622546498),(1131,1666398390298886226),(1132,8966203116541158547657),(1133,3440734),(1134,2066283060625804623894),(1135,117659421892654),(1136,15369715807),(1137,3383607),(1138,2629943),(1139,2213861520663399104534),(1140,3449175),(1141,3383639),(1142,3088727),(1143,11812593837),(1144,1117010367546572857),(1145,1040432131183337622),(1146,1117010367546597430),(1147,2892119),(1148,3416445),(1149,136351656443961),(1150,1532064),(1151,6936818046562217615533),(1152,120960977592474),(1153,133606032556210),(1154,16309330098),(1155,12617998514),(1156,1094503917571219669),(1157,117660227199034),(1158,2029367054479845957654),(1159,1532054),(1160,14429905056),(1161,2271889873848535090615370251567138),(1162,127005875372207),(1163,120960977551547),(1164,3383631),(1165,3416411),(1166,127008023118031),(1167,118211460325577),(1168,127005875364010),(1169,127007217606831),(1170,7896143326083057901743),(1171,8929260079443331440723),(1172,51681073430560),(1173,51680267993117),(1174,101167352135833),(1175,13208413754460270542886),(1176,1053905541636317280),(1177,16309330130),(1178,12550799535),(1179,3481969),(1180,132502896590993),(1181,119857237196893),(1182,129206173802669),(1183,131957301846188),(1184,131955691233424),(1185,1693419988063027256),(1186,11585037213481465929757),(1187,1441182670238515217),(1188,120410080493651),(1189,11745411121),(1190,3383667),(1191,86321998798998),(1192,118208037339289),(1193,8486484158686758821927),(1194,14765744330),(1195,3121529),(1196,226503422312480),(1197,6530872514072136622106),(1198,2176968029766798254106),(1199,14631419999),(1200,247613398103517356855681761286),(1201,247607957051759260403119570950),(1202,1693481561117065272),(1203,3473502),(1204,121510196510876),(1205,136349642858551),(1206,2213875032012305465370),(1207,9150422825756194070571),(1208,2292182186367447838471540521107490),(1209,133054732320863),(1210,113261912252470),(1211,136353267253343),(1212,111612981035162),(1213,11437445227251558113302),(1214,119861331804371),(1215,11585073225236054728730),(1216,1062978719844098255),(1217,1261591),(1218,13208332681418425950255),(1219,132505178333354),(1220,51681006321696),(1221,64683471745957233059831855),(1222,126456052441258),(1223,15772434587),(1224,129207314800838),(1225,14362984543),(1226,129206979223647),(1227,13651108582383788974135),(1228,11745411115),(1229,129205167063215),(1230,11812593824),(1231,14698561738),(1232,1445686270402904086),(1233,10738204730),(1234,3481963),(1235,103915594293418),(1236,12685009069),(1237,11745444009),(1238,1950091627960090666),(1239,113262180687930),(1240,119859250454586),(1241,126458467762271),(1242,128657491050591),(1243,126457662455903),(1244,1117005963661353015),(1245,129208052793519),(1246,1058466323049865370),(1247,131953073455153),(1248,131951059410991),(1249,1711429987989159996),(1250,1094495120404332698),(1251,1657386792460615728),(1252,3449191),(1253,127008023109834),(1254,1026942225639637192),(1255,11812593819),(1256,1080963428250878096),(1257,1914089222441615402),(1258,126456253759655),(1259,1035928531555958934),(1260,8855486620552901755047),(1261,2028404386284037923462673126932486),(1262,1794208),(1263,1094477526070509718),(1264,1094477526070542490),(1265,118761685434451),(1266,128656685744223),(1267,113261375381550),(1268,119311374598343),(1269,1094495120471548054),(1270,12618523257621661278278),(1271,13355929156954645700650),(1272,8412701700842472407194),(1273,544998783139381304),(1274,436900847076180000),(1275,927841582420713489),(1276,931039717331005828323848421448),(1277,53332421525578),(1278,11745443879),(1279,127007620407462),(1280,13577312604388260962352),(1281,14765744338),(1282,175925618802717),(1283,120409141239986),(1284,1711434386572542012),(1285,1630365194696540234),(1286,66800752493039338645856315),(1287,14020070482157679116345),(1288,10738647067),(1289,74962366992199753001500882),(1290,134702725243050),(1291,1040449725517127830),(1292,1914091971220881482),(1293,3407966),(1294,13960339531),(1295,1693419987324829721),(1296,10268885137),(1297,126458200187035),(1298,126458200187040),(1299,1085496717980852429),(1300,12282175633),(1301,1099011914909311159),(1302,13825695839),(1303,14698545359),(1304,103915862720668),(1305,13577312604388663763017),(1306,12550668445),(1307,12550643857),(1308,133603280773303),(1309,14698152093),(1310,14429659281),(1311,14698127505),(1312,103915862761628),(1313,84672664223889),(1314,102815746965565),(1315,13577312604388730871887),(1316,2176963526167170850838),(1317,1441205211099496473),(1318,1094503914618151066),(1319,1085494518957400233),(1320,106389051217824415813804064),(1321,436900847009071136),(1322,9150679560628882538706),(1323,436900846807285789),(1324,544998784078954588),(1325,3121246),(1326,63778922938460),(1327,1094477526137757862),(1328,118761685926071),(1329,2908499),(1330,8966135553749580988598),(1331,10335993889),(1332,1261601),(1333,3514711),(1334,423369154989801494),(1335,4464535452035131523097),(1336,1228833),(1337,436900847076179993),(1338,1026941125456904346),(1339,134706416484541),(1340,123314123386407214513717314),(1341,56523554653553556497571862),(1342,130306021105866),(1343,125359024103626),(1344,8486331036855292018862),(1345,13208413754460270772294),(1346,1794081),(1347,1089973926376104090),(1348,1121523315976364201),(1349,1121529913046130869),(1350,15772385499),(1351,436900847076114464),(1352,117112015560848),(1353,3724368744495445259213762556098501381221564482),(1354,9187311815254539993232),(1355,1094498968359354550),(1356,14698127393),(1357,10537353361),(1358,8560329705972183711912),(1359,1089973376687325334),(1360,1121523315238314134),(1361,1121521666105204940),(1362,12986944728738264948816),(1363,1794198),(1364,126456052441243),(1365,175925820325920),(1366,1121496924475826326),(1367,175925820260384),(1368,14020034453360123281457),(1369,522480785271013458),(1370,11745411227),(1371,68916704768358892518817942),(1372,1711431637256339501),(1373,1094478076094898330),(1374,968387731553378464),(1375,8929151969417069584439),(1376,17833685152318268350078998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2afc4e2801b0321 0x113422787b712be 0x1da45574abf8662 0x1da60628369034a) (w 0x250e4bb89b91285 0x64c10388e5155d 0x6c551818d1372 0x1efc1e984250646)) (q (w 0xcc4226844f0f6e 0x3fc33a80c512be 0x28b40618057157e 0x208424f847291cb) (w 0x26e45554ac394ca 0x250a562c0c50b2a 0x2b124a1c97707f2 0x70c10488e30c16))) (q (q (w 0x257c4728ac312e6 0x2afc07f81fb0cea 0x1edc51680c300ae 0xcc4227878d089a) (w 0x23943b487c491cb 0x113c3c686750dc6 0x1c923b4c9e50662 0x239606280dd1582)) (q (w 0xa54561c1930319 0x1e344728768958b 0x11343db80630e0a 0x2afc07f80c300ae) (w 0xcc42278675145a 0x5dc05580248ed3 0x634210801d0666 0x1da4188815b09e2)))) (q (q (q (w 0x19d44af878d11ca 0x1c1402b8abf01fe 0x1edc51680c300c6 0x96198844f089a) (w 0x1c14012815714f5 0x28b4061805700c6 0xcc4226844f0f6e 0x2282012c675018a)) (q (w 0x1edc0128975145a 0x96198844d089e 0x29d2055c119042d 0x1da63e88675861a) (w 0x239a472c7d113e1 0x20dc47248e792d6 0xc341a6834905ca 0x25c0128331089a))) (q (q (w 0x27c600c80c291cb 0x1e4404081bb12b5 0x6340448729012a 0x239406180170182) (w 0x1f9a4adc3310896 0x20b40d58495095a 0xa54119860b01fa 0x86c54a80e30fd6)) (q (w 0x64c019895b0426 0x26ac4c6818d01fe 0xb3404480170322 0xd341a482b3113e) (w 0x30406180c513e2 0x23943f0844d0f96 0x20b601283310896 0x6ec0e1854d0fd1))))) (q (q (q (q (w 0x18c3848057121a 0x11cc0ab87910ef2 0x6c1a683d702b6 0x20b40128067131a) (w 0x113422588e50f96 0x24360c980c50662 0x3fc46ec22111b9 0xd3400d819112b7)) (q (w 0x15c0c9890d059a 0x19c3bc80630e12 0x239422687cb105a 0x31401283310896) (w 0x11a433d8208921b 0x15343f481c30cf7 0x47c23980f303aa 0xacc44f82cd07ae))) (q (q (w 0x56c00d87e5069a 0x63c0c6879101fe 0x1de402b890d126a 0x11343e5882d00ce) (w 0x94198844b11ca 0x1f2c4168067157a 0x1134225802511ca 0xb3431340258662)) (q (w 0x46a08fc89712be 0xcc625084a9026a 0x6643f383730dcd 0x2b04394482d8336) (w 0x25438480890f22 0x30405f805700c6 0x239406a870891cb 0x225c08380c100c6)))) (q (q (q (w 0x26cc012875f0fba 0x244444b48e5823e 0x24344728778921b 0x1cac0638ac091cb) (w 0x1c2c3bd8089020e 0x268c02b806300ce 0x1d8444b80c1017e 0x26cc01288e50896)) (q (w 0xdcc374411f823e 0x23960cd81990fea 0x142a08fc9dd023d 0xb34254490d8666) (w 0x514136896c9347 0x25b604080991216 0xcc24f8c2cb0561 0x11a42cd4a95859a))) (q (q (w 0x1f922cdc107028a 0x112c3af859b09e6 0x7641094abd804a 0x2a7c08e80f30262) (w 0x11d455e8779157f 0xd34159889f059a 0x6400b80810786 0x25c04a844b0f22)) (q (w 0x14bc012811f016e 0x17944168186957b 0x112c012875f0c06 0x2043f2814506e2) (w 0xdc6012844b0ebe 0x12b41ed83fd0fd5 0x1f9c15883d5071e 0x119c27a851f065e)))))) (q (q (q (q (q (w 0xdc4197c4f309e2 0x22a4159889f020e 0xf0c2ff834d069e 0x1d7c00c801711c2) (w 0x112c3c880890e52 0x9408f80b7012e 0xd3c19743d5812a 0x86c4ae432f9152)) (q (w 0x3fc10c82170376 0xacc44f832f06e2 0xf0c06285ff069a 0x6400b88e10102) (w 0x2543c880890e52 0x2dc04b83d50ef2 0x2af43f4844b023e 0x1d82197c0970896))) (q (q (w 0x16a21b8c0250336 0x22439587610102 0xdc401280950f26 0xa4a1eac32f0fea) (w 0x41c2798467105e 0x943b0811f018a 0x180a2d4c27506e2 0x13c432284f50d82)) (q (w 0x16a43bd89d70376 0x5c08f80b7004a 0x22439587dd0032 0x122c1b880950f26) (w 0xd3415985ff069e 0x25c00c83d50fe6 0x13c21eac32f0fea 0x6400b85a98a3e)))) (q (q (q (w 0x9d432846c18bfe 0x1dea328c9450866 0x2043fb8abf0b36 0x943b0811f016e) (w 0x40c4b1459b8f26 0x12c33784950212 0x21842e080a5009a 0x13ec27c87f90e16)) (q (w 0xff41ff86030c0a 0xf6c4a282750ca2 0x1fcc2cd838f1276 0x22b4159839d0d82) (w 0x26cc1ea85ff069a 0x1f7439587931396 0x1ea43f687470ec2 0x22400c8095065e))) (q (q (w 0x25c4708081018a 0x12e012811f016e 0x30a026c4690a6d 0x27407140a58096) (w 0xcbe0cd88dc813b 0xf21cec32d06e9 0x14ea1eac04b1142 0xc3443643ff8d46)) (q (w 0x179c0c344f98096 0x1ba422586e68b37 0x15c062832e8c07 0xcbe1ea8107023e) (w 0xf56385844b0e11 0x19463b0844b0ebd 0x9427c83d5065e 0x70c101432f80c6))))) (q (q (q (q (w 0x12c19780c289f3 0x121426087fc865f 0xc344e546c18906 0x66c11085b2905b) (w 0xd341eb86590f32 0x1d9c3c08057018a 0xc344e280630e22 0x30c01288a1105a)) (q (w 0x16ce025811f065e 0x12ba416c0c514f5 0x1a3c30a84af8336 0x20b44d8814509c2) (w 0xe241ea82f3018a 0x15c360834b064e 0x26d4233801b023e 0x12c4508331061e))) (q (q (w 0x26cc4e58025059a 0x1de2193c32f0b66 0x19421c4c77b0896 0x209c50b4651804a) (w 0xd2c1c48651064e 0x16cc4d982cd1396 0x12c450832f0d82 0x272c55b8a16864f)) (q (w 0x112c3f3432f859a 0x177c0c345b38fea 0xa7423d89628bbf 0x20be16684a6904f) (w 0x194407f81071366 0x21b40cc88dc90db 0x3141b985250c06 0x26c2292c651023e)))) (q (q (q (w 0x239c133826f04c2 0xb3400d89b3020e 0x1654292834b0692 0x29402b806307aa) (w 0x3141c486510b66 0xc9c02588a1023e 0x1fba025c04b106e 0xf72052c7bf089e)) (q (w 0x1ba2193c2ef05d2 0x37c38543898052 0xf560cc822f0dd2 0x14960258a2d0185) (w 0xac41f082cb1041 0x152c2a783bd0aea 0x25dc4dc82050376 0x19c4ba8057014a))) (q (q (w 0x12c4af8323083e 0x16ce08f8525016e 0xef42a588b10b01 0x208424c82cb0562) (w 0x17e441d85b31546 0x11cc270868f0d16 0x19c0528a6508ce 0x9141798323083e)) (q (w 0x279401289e7028a 0x47c05b84250622 0x16ce025895f0a4a 0x180e382844f0e15) (w 0x137c12684f71125 0x17d42f889a511a6 0x110c2ca8221040a 0x180c02b895f0596))))))) (q (q (q (q (q (q (w 0x944f3814500c6 0x19c4ba89730386 0x29455183d90a4a 0x41c33d46518096) (w 0xf641598651136e 0x29401289e71546 0x25d44b981c300ae 0x296025852500ce)) (q (w 0xcc2328c9431419 0x11a44db86510596 0x234c35884e1049a 0x17d42f888e3134a) (w 0x70c05289b9040a 0x5142d9897308ee 0x25d402b802513ce 0x107c031860300ce))) (q (q (w 0xc444f282f30646 0x149408f80b7084a 0x26ba052c04b12be 0x109400d80a5105a) (w 0x47c05b805712be 0x18c301806712ea 0x1a9a052c04b0a4a 0xcc44db45b3820e)) (q (w 0x5744f284770b66 0x6ec0eb81ed04c2 0x2dc02b802513ce 0xddc0338975023e) (w 0xe4c4b9852507ae 0x75e025895f014a 0x47c06288e312b1 0x255c2b945b384ce)))) (q (q (q (w 0x129425585511412 0x26e42d9820701fe 0x1296213826712ee 0x12942d9897b136d) (w 0x129601289e71372 0x3cc0f984cb0b01 0x12942ca8331050a 0x2b453b8449054a)) (q (w 0x6c0a984770842 0x75c132825f02ba 0x47c05b8057004a 0xf5c1e9806712ea) (w 0xe4c4b9838d0a4a 0x2de025895f014a 0x5ee0b9817b0039 0x70c08f80c51491))) (q (q (w 0xe4c4b980b7135e 0x25d402b895f014a 0x1494031860300ce 0x5e4285404b8096) (w 0x2de1f083dc814b 0x2aba0bcc8a9123d 0x9446f41d78332 0xd3c28d40258096)) (q (w 0x29d2292c4f5094b 0x1da22d9c993132a 0xec421045f18132 0x264a301c659072e) (w 0x12c44b844d0be2 0x19461b489c68be3 0x265427885250691 0x4fc0a287d50a4b))))) (q (q (q (q (w 0x184442a893704a2 0x1c9c13682930c16 0x264c0628081011a 0x66c2f8890b112e) (w 0x12c08f8025089a 0x12c2d988968be3 0x196633a89928b67 0x1f442f8867b912e)) (q (w 0x2722f8c04b089a 0x16ec0168087005e 0x167400080610b6a 0x225c53f8992813b) (w 0x165a345c7ef0096 0x2654345468f8a1a 0x17c402584f70fe6 0x40427c86aa8d17))) (q (q (w 0x1a0c25e80ed043e 0xeac18d82df0c4a 0x16442c6851b0a32 0x1ea4012848b0d16) (w 0x23e430588e30fda 0xa4c30889370c1a 0x9bc08f80c506e2 0x25c2d940ed8be2)) (q (w 0x225c0c381450fe6 0x20fc3f780250096 0x17c41b882930c16 0x16ce137811f018a) (w 0x16cc08380ed0fe1 0x1a3c2b385f1004a 0x30a076c5f10ef6 0x1c0408045013a)))) (q (q (q (w 0x1154126818704a2 0x9402588970822 0x20fc07687470f52 0xdc4149860b10aa) (w 0x9bc08f80c50be2 0x51429287f2813b 0x184449b809d027e 0x264c08f80c50526)) (q (w 0x17c41b880250096 0xec41cb409d84de 0x17c43f7865881db 0x225c04e890b0132) (w 0x11343fa409d8096 0x27604e804b0fae 0x19ea1b8c1070fe1 0xe5e22687ef0096))) (q (q (w 0x2744ca85a90691 0x1d5222ac04b1326 0x3140a2896d07aa 0x242c0408025023e) (w 0x225c046872b0132 0x23943aa43d58096 0x265422a8349027e 0x26448583d50fe6)) (q (w 0x11343fc83970102 0x225c012811f018a 0x27402589930b2a 0x1d540cc86e4872f) (w 0x11541a4813f06e6 0xe5c01280c5132a 0x47c0408993013a 0x12c44b80991216)))))) (q (q (q (q (q (w 0x25b44c5875487ab 0x1c9c1ea87d5028a 0x20404c808d1216 0x225c012811f018a) (w 0x12c2ca83970fb6 0x264c44b8769013a 0x30a012c04b072e 0x9c4126404b80c2)) (q (w 0xba4169409d837a 0x13b419584f2823f 0x1f1401486f285a7 0xe5e1af851c8657) (w 0x1caa1b8c3710ef5 0x10f423043d584fa 0x149628384ec88ab 0xb4c27680a504c1))) (q (q (w 0xbac1768580814b 0x16ce4d685928b53 0x21e441245f184de 0x13cc27682f309ea) (w 0x264132465986b6 0x1a2e04a82608cf7 0x7de2a486af03ed 0x982353c8430ae9)) (q (w 0x96416747559352 0x20b623884a28ed3 0x62a41bc1f304b9 0xe5241fc1370262) (w 0x5343aa48438762 0x1d560f58836829b 0x20de1ae83690f89 0xd242ac0950f25)))) (q (q (q (w 0xfe437c40358966 0xfe4384486d8e72 0xa43c648798fd6 0x1e4c2178720912f) (w 0x169c339846c913f 0x22b604a82649153 0x38a458c0951141 0x26413048df8166)) (q (w 0x239e4fb86dc91c3 0x242e216843d0e51 0x1e024a1c5510f8d 0x153c362495788d2) (w 0x24ee485893a8d8b 0x118a4aec9a704b9 0xc5c2ea495f86b6 0x258e049841e8bab))) (q (q (w 0x219243dc4f710f5 0xb9c41e4865804a 0x3fc451496d85de 0x25d62ca80a492e7) (w 0x1b0a2f5c5eb0b3d 0x259a4bbc0d50442 0x1c2a431c46910c6 0x1fe24bdc3e907de)) (q (w 0x262e4bd871907d6 0x264e3e683f90e0d 0x150e0f8854303b1 0x26564c589930fb5) (w 0x269e38283eb0f6d 0x26b61ec82e900d9 0x26be3f983eb0e25 0x26c638b83eb0fed))))) (q (q (q (q (w 0x6224d9c1d90421 0x56c0c64189827e 0x4e409a818e936b 0x17fc00b8986826b) (w 0x261e15d86068273 0x26de213841f1275 0xb8e21682e30c79 0x26e63c2835b0ee9)) (q (w 0x25f2028c05100fd 0x12144ec407f87a6 0x25ee4bd899293b3 0x1d2334c4510cd1) (w 0x1134552407588a6 0x209e07588269327 0x1aaa4f2c93314a9 0x33c0b646ab8902))) (q (q (w 0x25c623f897082db 0x19ba2e1c44b0b85 0x112c029466f88fa 0x18c6226863080a7) (w 0x257a228c4510d65 0x112c22e46b3889e 0x72606a81c888bb 0x15224afc26d1251)) (q (w 0x107a2b2c6af0aca 0xb3c41e49e7884e 0x20f61858a74859f 0x27de36b835d0e49) (w 0x28360c7811301f9 0x220a50bc1ed0425 0x9642674a2d8036 0xd6c4c34a498946)))) (q (q (q (w 0x295603080bc930f 0x1eea453c8a70979 0x142a1afc6e906be 0x3f253bc4ed05a6) (w 0x1da42544a7b9016 0x2a9618788828ed3 0x2ade23b85450849 0x2af63ee86690f99)) (q (w 0x15443ec4ac18fee 0x2b2617c84e0958f 0xd2a007c2f1001d 0x84a266c18f099a) (w 0x74c0fb4acb80ca 0x2b3e1bf8536959b 0x3f44058551100d 0x2b4e24180fc95a3))) (q (q (w 0x158a56ac1cd01f9 0x58c0a345638766 0x2b662a8878895af 0x10822a3c3930a8d) (w 0xc3c2794adb8126 0x13cc2df834c95bb 0x9841408ad495bf 0x73412d4ae184ca)) (q (w 0xc94311425b84fe 0x29e62d38a7895c7 0xf6c1ef82e71399 0x96e047825a85cf) (w 0x273653b817709d9 0x842572c113031d 0xddc4f34ae78232 0x2ba600d834893cf)))))))) (q (q (q (q (q (q (q (w 0x163a575ca5b1411 0x1afc362c4170d8a 0x2bb6448884b0cba 0x2aa45bc8b708c1) (w 0x70c1024aef80ce 0x8d411c8ad295e3 0x18d631a8a2a95e7 0x2bd600b801b1389)) (q (w 0x3f248fc91f0561 0x41c3ba4af78f7e 0x235425f4af98f82 0x225e44b86de91ab) (w 0x1e0a0c4c0ff0311 0x27d257dc771028a 0x1e4c3808afd87f2 0x2bf438b4aff804a))) (q (q (w 0x3f257ec0250fee 0x1ff407e4b018fde 0x2c1617984de9607 0x204a2cdc59b0b25) (w 0x107a583c789020e 0xb9e1c9832305ce 0xbbe17482ef1041 0xb9617282eb1041)) (q (w 0x208424c830d1359 0xbbc15883290d3a 0xe4c20f8323138a 0xbbe0cc829285d7) (w 0x28aa4d6c1591355 0x1eea2bdcacd0af6 0x4fc0c343898712 0x66c1494acd84c2)))) (q (q (q (w 0x2c2e18384f09613 0x2732586c3730a59 0x822290c4ed0a42 0x52412649cd8382) (w 0x1b0e11186c28293 0x12ba587c1d30a95 0x10624d0c2211342 0x9442546cb8d96)) (q (w 0x2c4e1a487b69623 0x6542b281db104d 0x10400281bb032e 0x41c10388a3030e) (w 0x159c233877711e2 0x7dc5408564904f 0x74c2f8878e83ef 0x17e441381f70376))) (q (q (w 0x159c01285930bce 0x122c0be84d908ce 0x1f520fbc4690fb2 0x119c27a84d309d6) (w 0x13cc3ea482785e6 0xbcc233813f09b2 0x1edc426887089b3 0x21363eb834f06b6)) (q (w 0x1ae4540c5f91145 0x15942b986b98376 0x19cc2d381db0ab2 0x2c56233852f08de) (w 0x1f3c58a8ac710d5 0x21ae01287db0e86 0x941e084f514b9 0xc7a58ac7d508ce))))) (q (q (q (q (w 0x10e422c866f0cf2 0x1e942b48b1507e2 0x1f3401287db0e86 0x159435c85748ad3) (w 0x19cc2d381db0ab2 0x15a44f987d908de 0x1ddc478810710d6 0x1f6c23387430f9e)) (q (w 0x15b442b46b9804a 0xc7452c48578b0a 0x3bc2e7862508de 0x185418f84630b3e) (w 0xfc444888c30b26 0x314223486b87ea 0xc7c53c886a94b3 0xfc41fa899514b2))) (q (q (w 0x1f6c3a187cf0f4a 0x942c986150f9a 0x2c5e52c8706962b 0x1f3401289f514e6) (w 0x15c42a8846e94e7 0x2c662cf866f0b9e 0x2c64114855910bd 0x2c545398439086a)) (q (w 0x65435c88db1076 0x1d0c3e787a5032e 0x1ae63e680250fb6 0xd2426684e71619) (w 0x1e3a266c373031a 0x9bc2a78ac71456 0x185441d82910ae6 0x139e012859311b6)))) (q (q (q (w 0x6ec2a78549158d 0x17e441d88a30ae6 0x29ce012859311b6 0x1ddc4ce80c509cd) (w 0x12d4091822d14e6 0xcd258ac1930fb6 0x1e3a19ac5510ab2 0x2c761378b1b9336)) (q (w 0x163c2c881690669 0x2c860b4858c963f 0xc7c14880ef0ada 0x2c7c21c84590c4a) (w 0x164c50d861511f2 0x1e9458a83f507e2 0x943ed87430f9e 0x1ae43ae8b1d0f9a))) (q (q (w 0x2c8e23387d50326 0x292a592c4350c49 0x27cc01a4b27845e 0xd5c30c40358aee) (w 0x13342a887b708de 0x6740b486e50b1a 0x8a41468b1910a2 0x2c7c21c8435006a)) (q (w 0x286c46d88f91076 0x1d0c3e787a5162a 0x2c743e680250fb6 0x1f540c986b90eba) (w 0xd63eb8b2308ce 0x189421c85010b21 0x154419a846f0ce2 0x1f2a266c3f507e2)))))) (q (q (q (q (q (w 0x11642c745018616 0x262222cc293099a 0x564372878f01ae 0x2672266c5210362) (w 0x164c30a8293018a 0x119c2668025163a 0x1f5c3e680250faa 0x222c56344cd806a)) (q (w 0xa3c2b9813f04ce 0x20ec3bb878f030e 0x29cc2e885e50c2a 0x944b3859311b6) (w 0x119c08184b5045a 0x13343ae80350fb6 0xa242b485728207 0x3bc312843910d6))) (q (q (w 0x116413c827b066a 0x236c30a88f91076 0x1f3c3d285931436 0x40c01a80250e86) (w 0x1f6c3e683f507e2 0x15a613c86b488b3 0xa4c5938b1711e1 0x17463e687db051e)) (q (w 0x1f2c24780931599 0x1e3c19a82e30ae2 0x1744133826f04f6 0x20ec22c816d0e4e) (w 0x164c46d85e50c2a 0x13343ae810312ce 0x943ed87430f9e 0x24d201ac0350f9a)))) (q (q (q (w 0x632081c1590a42 0x40c3c742e38a42 0x1aec393445984de 0x148606284cd819e) (w 0x1c9a30cc5850ae5 0x9f43c786a18d42 0xd235ac26704de 0x28ac56340358d1e)) (q (w 0x28d439346b98a9e 0x2b36101877690d7 0x6341a4813f1609 0x2c5619286ac960b) (w 0x21aa582cb050f6d 0xa54435c0c5019e 0x174258bc8a50f1e 0x26c1ca45d184de))) (q (q (w 0xeb42b286350d5e 0x174458cc78f03a6 0x17463e68b1711e2 0x2c7e13785210521) (w 0x137c54785d514e5 0xfd442b85870eee 0x15dc2b984e707e2 0x1f343a187cf0f4a)) (q (w 0x236c41d8967134a 0x18541488165063e 0x14b2273c0250b26 0x9427a858910ea) (w 0xfc421c866e8bab 0x2c4a42bc851151e 0xbcc42b834f06ba 0x17a40d385d509be))))) (q (q (q (q (w 0x139c25584b50b92 0xa440b2818d027e 0x1e940be8521063e 0x259c4d287430f9e) (w 0x942c986150326 0x29ca273c7d70f9a 0x15cc35c8777020e 0x215e01288db1076)) (q (w 0x2b3243ac86b0521 0x4fc12e888b0376 0xa2c2ea81f709be 0x12ac247887504ce) (w 0x1e3c273875d10ae 0x26943e687db163e 0x17440c985f912ce 0x1f5c01285930c2a))) (q (q (w 0xd423487d90d1e 0x29c12841f788ce 0x29e26a81690be2 0x18940a28367034d) (w 0x5842e480ef0bd2 0x152423281bb0be2 0x153c2ab856d0872 0x119c053858d0b22)) (q (w 0x224446185930b62 0x8b41118a1b11f2 0x2c641468229050e 0x18542e881f711e2) (w 0x1a3c01287cd0b26 0x119c3a187cf0f4a 0xd423487d90fb6 0x15940ab8a14806b)))) (q (q (q (w 0x2c12053ca2b03a6 0x942c941a7869e 0x61a145c61503ef 0x1484557414b8296) (w 0x119c429851889cf 0x16543eb884b0d32 0x14022e8c035004a 0x196404087b70bae)) (q (w 0x4fc26c84f312ea 0x1f34246848f030e 0x1654081875d0fae 0x19742e88467006a) (w 0x942c988910bce 0x1f3414584e70f1e 0x2ac4547448f8faa 0x25c226cc84b0d7e))) (q (q (w 0x4fc16c85f1037e 0x13d441384ed104a 0x1f3423387430f4a 0x1f5c01289671192) (w 0x2a4a280c0350b2a 0x140428b8a33091a 0x1e943ec83850f6e 0x259c46489370f9e)) (q (w 0x1f2c42687d7004a 0xd42ca87cd0faa 0x7740a4438588ce 0x11bc33985dd064a) (w 0x213442883850a5e 0x10b421c84350f96 0x1f3c2c985b109b2 0x68c0cf80250e86))))))) (q (q (q (q (q (q (w 0xa2c14881030f1e 0x1d7422c87cd0a42 0x16543eb848f0336 0xe1623387d5006a) (w 0x9bc557845b1385 0x1a644e386bf0c16 0xa84144863c88b3 0x123627b842d1386)) (q (w 0xd24246830d0f95 0xd3c1b0835b0f6e 0x1afc58b89c71466 0x1e94425860b0d32) (w 0x1f3401285670f9e 0xd42ca87d709ee 0x1aaa246c38508d2 0xa4421c843503ca))) (q (q (w 0x123e27b89c30b1a 0x140621c84350c45 0x27d41b083a70d55 0xc942808a8f14ba) (w 0x1afc519848f04f2 0x13dc425860b0d32 0x79458a855a891f 0x1234290848e8ba3)) (q (w 0x1f3c3d2838508d2 0x1f3401285670e86 0xd601a85950fae 0x16321c2c13f14ed) (w 0x10b43e5448d90a6 0x17a61fa8a50891f 0x22fa32cc4391649 0xa2c27348278112)))) (q (q (q (w 0x149c0c744e78f9a 0x1e3a293c8b50232 0x9f435044e789ce 0xa2c435829304ce) (w 0x1a863ea87cd09ce 0x1f5c081819b0eb9 0x15cc1fa84ba8207 0x7743008148909b)) (q (w 0x67c19285210522 0x943e687d70336 0x17743a187cf0b2a 0x2454478414984de) (w 0x1d743e685210522 0x52413781930fa6 0x11ac33986a10516 0x296c2464601806a))) (q (q (w 0x65c0ca8335004a 0x9bc0a487db0c02 0x1f5423387430f9e 0x1a8401a846b0ce6) (w 0x46447843358516 0x56458e818b0522 0x21ac18f83a90eba 0x40c2ca87cd0fb6)) (q (w 0x1f3c14583350f1e 0x1f543e984670e86 0x64c01a846b0b9e 0x24543e941038d42) (w 0x209c3934335806a 0x15442ac88a8891b 0x2c4422c87cc8c03 0x2142413c10308b3))))) (q (q (q (q (w 0x14041b2887b05c2 0x163414881e5064a 0x1f3435f85211386 0x1f3c3d28b11004a) (w 0x209c42bc4f70e86 0x9bc14581030fae 0x33c24648278f1e 0x22945578223018a)) (q (w 0xcd4478829090eb 0x173c1d4875d0a42 0x1f3c2a8855908da 0x64c3ed80350e86) (w 0x86c57388f0866b 0x15c2454c5210522 0x70c45f497585be 0x1c9c0cc86e501c2))) (q (q (w 0x76c2d348bf887a 0x1f6423685650ce6 0x22a43ae8197117e 0x16c40dd82510102) (w 0x13540b485930be2 0x1d0c3e7858d0b1e 0x40c01a87d308ce 0x1c1c43a8335004a)) (q (w 0x16543e687db164e 0xa2c3c7826f104e 0xa4a0edc02514b6 0x1f343eb886b10ae) (w 0x25d423248278b2a 0x1afc2c7865907ea 0x20e442586610d62 0xcd447889150eba)))) (q (q (q (w 0xa4c18f82910326 0x1f6c01287cd10d6 0x1d0c3e787a5104e 0xa2c08180350fa6) (w 0x4b4453433583b6 0x2c5c4e3851906ca 0x21d627b87430f9e 0x69e35981a708c5)) (q (w 0x109c2168adb0f95 0x4fc26f82f3034e 0x64c0cd875d031a 0x13dc4b389a510ea) (w 0x1f5c330869910d6 0x165458880250f9a 0x1c9c2cb81a78ace 0xcd413c827b04fa))) (q (q (w 0x40c01a828b03b6 0x1f4c233852690eb 0x1c0884527806a 0x24c2474007830e) (w 0x4fc26a826114ba 0x1d742c985e7000e 0x1ae42cf85d30a4e 0x2c5c4788223045a)) (q (w 0x1f3c43a80250f9a 0x69c3ed84670e86 0x9e413d827d0e4e 0xa2c0ed833504ce) (w 0x2132088c0350206 0x169c358885f0d0a 0x1d740cb884b0c02 0x143401287cd126a)))))) (q (q (q (q (q (w 0x4440c9828710ea 0x9ec39381a70fb6 0x76c19a827904fa 0xd43a187cf0516) (w 0x4fc56e40358206 0x40e2a481bb049a 0x1c1a005c00b021d 0x31406780d5091a)) (q (w 0x4460ab895c821f 0x189411883f313e9 0x171c07785fb0cb2 0xd84096827904f6) (w 0x146c58b829305be 0x212c49b860b0a32 0x1d0c3e787a512ce 0x1f3408780250ace))) (q (q (w 0x29600c80a4821f 0x14620d3c1bb1259 0x27d20edc5730b0a 0x19643128a5d074e) (w 0x9ec1b0836501de 0x209c4e3821f043a 0x182c34c886b162e 0x2c4401287cd0f1e)) (q (w 0x1d0c3e787a508b2 0x174c003433589ee 0xe4415840078b3e 0xd6c1d287b688b3) (w 0x17ac0e3448d869e 0xa4c1338906838f 0x25e41a4448f83a6 0x13343e644d58bfe)))) (q (q (q (w 0xcd408744cd818a 0x43e350868f09ee 0xa8c43484590fb1 0xbfc2c187b7070e) (w 0x214417082d90a2e 0x18cc323848d05aa 0x10d40a487cb0c46 0x1a8c213842d0872)) (q (w 0x136449b88c90c2a 0x9bc4b385931436 0xd43e887cf0f4a 0x148401281a50dca) (w 0x2c6c3ea810f0f9a 0x43c0cd875d0326 0x2b5a0a4c68f0faa 0x215c26e827904de))) (q (q (w 0x2c444b3860b134a 0x1d0c3e7802509ee 0x43c0d1819b006a 0x10bc547410f8292) (w 0x23c408c8a5e8293 0x269426e43358436 0x1236216846288b3 0xc2c4388a7d09d5)) (q (w 0xdae1c8836a89b3 0x71a293c0251311 0x14e4116827b0092 0x1a8c58b8293063e) (w 0x212c50d86c30c16 0xd43a187cf1566 0x123c3bb41c7804a 0x9442586c30c16))))) (q (q (q (q (w 0x139c43585950fb6 0x123e08787d70f9a 0x139c4358245038d 0x123c56387d90f9a) (w 0x43c3eb85950fb6 0xc2c1b58868838f 0x1f44213842d0f96 0xd3c321436b8f9a)) (q (w 0x15bc2b588510b1a 0x63c07f84930956 0xa4447889150fa6 0x259c30586bf10c2) (w 0x1f6c01280351096 0x9bc0e381930b2a 0x1f5c3e685210f1e 0xdac314448f821e))) (q (q (w 0x1afc50789f489cf 0x42416045219096 0x140c2498491053e 0x2c3430b86950956) (w 0x156427a83a90b4e 0x1f4c1b5858f0b22 0x1f6c01a87430f9e 0x6540cb81930b2a)) (q (w 0x1f543eb81990dca 0x139c0814109866e 0x1d74137810908e2 0x164c2d8884b0d7e) (w 0x71c247896710c2 0x43c3eb878f004a 0x140429041038faa 0xc7c14885e90b4e)))) (q (q (q (w 0x1382084c84b0cc2 0x10e4081814505f6 0x14843db862f085a 0xc7c14881090752) (w 0xa2c4b389a5099a 0xd43a187cf0f4a 0x16543ed87cd004a 0x6540cb878f04de)) (q (w 0x1f5c0e3848f0eba 0x19041d44103821e 0x10d429c8387037e 0x286c57586a3085a) (w 0x1d7408187d9158e 0x1f3c3c7826f091e 0x1f3401280350e86 0x43c3eb85950fb6))) (q (q (w 0x64c4cd4103838e 0x29a14fc103038e 0xa4419a88f108e6 0x9414f884b0c16) (w 0x1f34081886b0b2a 0x2562053c10f0fae 0x42214fc84b0a42 0x2402084c84b0c16)) (q (w 0x1edc3e587270126 0x424213842d087a 0x1d740cb8195053e 0x1d0c3e787a5014e) (w 0x71c2ca87db004a 0x1f5c3e6810310d6 0x1f5435a80a7821e 0x16144b285d4853f))))))))) (q (q (q (q (q (q (q (q (w 0xb06012884b0d62 0x1ddc0dd817f0405 0x634445825d0eba 0x269416084dd027e) (w 0xa7c2c989670bf2 0xd40538267050e 0x64c2ca87db004a 0x1f34081886b038e)) (q (w 0x1c9a053c10f0fae 0x10f41bb87cb12c6 0x2acc5758427085a 0x1f340818025006a) (w 0x1f642ca87db158e 0xd608787d7014e 0x19642b9812b01dd 0xb041fa86b114ba))) (q (q (w 0x9ec143885f1096 0x29c563803504f2 0x71c0c9810310d6 0x943a187cf0f4a) (w 0x1f5c2ca87db0f9a 0x17243484035821e 0x13dc22c8966814f 0x43e0c988a48207)) (q (w 0x71e282830309e1 0xe5a12ec5051615 0x1abc1ca429f834a 0xd7437242fb8a9a) (w 0x164426b8418866b 0x23e448d86c486d7 0xe5e32c80ee870f 0x2b8a246c3690919)))) (q (q (q (w 0x10bc39d448f86c2 0x135e2e9859e899b 0xd22273c0db1475 0x12fa1cec82b073a) (w 0x12fe249849705b6 0xa3a281c1450b65 0x5040c345218c16 0x16ce23887688b0b)) (q (w 0x174e279801714e9 0xfea2eac6591071 0x13c21fdc5cd0caa 0x131a2e6c16f02ee) (w 0x116128824d008a 0x1382263c4690a79 0x17ae2348a1b0d12 0x7b60f681f30421))) (q (q (w 0x26ca2fdc19b1311 0x154439b41138226 0x18a6111871e8c03 0x1f22317c42d0fd5) (w 0x118423183e906ba 0x9940b882848c8f 0xc742c8465584be 0x1a3e10e88390c4a)) (q (w 0x1a4614b829b079d 0x1c9234ac1a10529 0xaec4c246a184fa 0xf9c1ab86068d47) (w 0xfa437b42b5856a 0xb0a323c64708c2 0x191c21e873913ee 0x1b8c1ad86f28587))))) (q (q (q (q (w 0x13242534647906e 0x13260c98928894f 0x10b435ac35d0f71 0x20a235cc46108ca) (w 0x78c37f46c5885a 0x66c49441e392d6 0x6cc0da80fc8dcb 0x6d649988068367)) (q (w 0x66437b82230db9 0x2802383c2930522 0xc44278473b8336 0x1cec34f86b28ebb) (w 0x1dde21686e68d3f 0x22323e5c27d0e69 0x188a3e6c6b3118a 0x57a3e8c43b086e))) (q (q (w 0xb5c10048278376 0x120423e85709053 0x246c18b8418906f 0x21362158a1b151e) (w 0x215e148888d0f95 0x2062434c5690a01 0x73c565486b92de 0xb7c35548758466)) (q (w 0x22a60cd86c29117 0x1b5a45fc1c302bd 0x125a478c0cf01ae 0xdf420b495988ce) (w 0xfa42bb437d8832 0xaec24b45778446 0x25960408a4292bb 0x25be3e184f70f89)))) (q (q (q (w 0x29ea314c6290e71 0x2142468c8d10446 0x14f24bcc3e706ae 0x257a4d9c1c306fe) (w 0x1e9c42d4a01819e 0x216a507c7df0e8a 0x216e3a788010f62 0x2582528c42d0fc9)) (q (w 0x5bc07e496186f6 0x1e840a2881882df 0x1ce44a287ea94b7 0x20524a2c7a11032) (w 0x108a539c79d028a 0x121c1e0442385e6 0x2ac606a871494fb 0x1f22563c2bb101d))) (q (q (w 0x3f2566c70507f2 0xfe43d04adb8fc2 0x1bdc1fc86d495bb 0x11842318acd06ba) (w 0x1bc0b982bc959b 0x2b7656e8700857b 0x1c92582c43d0e71 0x10f439a4b0b887a)) (q (w 0x2c4e2168acc961b 0x1cd258ac3eb0e21 0x1642064c7150192 0x29342394b1792de) (w 0x2c6e1ad88509633 0x1ae258ec93f09e1 0x2b34589877710f2 0x2c4e16683dc8d73)))))) (q (q (q (q (q (w 0x1e4258fc15d09e5 0x10f44fb489f913e 0x1c541f587d69647 0x2ca64e187e6964b) (w 0x1e3a595c9af0fa9 0x1c9a596c70107d6 0x1e82597c6f907d6 0x24cc1734b3195fe)) (q (w 0x1f22499c393012e 0x3a599c6f70052 0x1214175400f827a 0x133622584cc85d7) (w 0x18d259ac0dd0d75 0x113c2f44635839a 0x1236225848c889f 0x229a2f4c1f3142d))) (q (q (w 0x39c0a348a788fa 0x285e0738ad6828f 0x276a053c47f014d 0x113416149db81d2) (w 0x112e22586c48587 0xdf20b3c0cf02cd 0x10bc36b437d88a6 0x5cc07e444d8dce)) (q (w 0x114e041865a82e7 0x1fca32dc0290f89 0xacc4c846c589ee 0x2b5e15d87c89323) (w 0x2baa59bc1bb049d 0x2ce63fc87f71276 0x1c4a59dc6910f49 0x1e4a3eac7d507de)))) (q (q (q (w 0x1caa3c7c78f07d2 0x3cc0894b3d90da 0x278e1f089e28227 0x168453d83e91601) (w 0x1f5c1f487f494f7 0x1e3c3d04b3f903a 0xc3c58e80a29683 0x2d0e00d818c963b)) (q (w 0x1c025a2c19b030d 0x18d42b24b4781aa 0x74c5268b4988e6 0xd240bb893e9697) (w 0x56c187818d09e2 0x15a441c8928927f 0x2d364fa85010cb2 0x2d3e3a687af12e1))) (q (q (w 0x1e7a5a8c3cd0069 0x15445a9c29104de 0x7c01c4b558ada 0x184487401f81c2) (w 0xa4a01cc8b1132a 0x109c16245df8bbe 0xb16212842106ee 0xf841f483db0069)) (q (w 0x33c06a86f8921f 0x2b8a5abca590112 0x57c1b2839f03ba 0x133414889f5109a) (w 0x10bc50080830292 0x1974425860b04da 0x278c20b41499122 0x776448865d13ea))))) (q (q (q (q (w 0xd2c47582b316a1 0x38c23083730cc2 0x30c02b8061132a 0x290c19a484d817e) (w 0xfa44ca87b700c2 0x242c4268a8f13ea 0x213606d8a54866b 0xcd4426899514a5)) (q (w 0x19e44a349e38b2e 0x96c0d58ada8cf3 0x96e0ab89351356 0x8bc12d86790ebd) (w 0x21344f187090dce 0x96e2cb8335166a 0xe6415383af10b9 0x96e450825a866b))) (q (q (w 0x131a3afc56d0895 0x5645a444c786fe 0x2d3242ec1d304ca 0xc7c2b8822d0966) (w 0x236c41d855113e6 0x2afa4a3c84b0c16 0xcd416849e380ce 0x1a561168694866b)) (q (w 0x39c07482530e7d 0x2b6e1f4863c9487 0x112571c2291071 0x148c2784b49832e) (w 0x56c18789b50692 0x2b960d78ae48a47 0xd2171c15b05c5 0x2d661f48b519142)))) (q (q (q (w 0x5a43374a5394a6 0x262418f85710b1a 0x182c21a855104de 0xc6c42586bf0d62) (w 0x1e9c5adc85113ea 0x1fa43c887e30e8a 0x17525aec03507d2 0x262418f8aeb07ea)) (q (w 0x212c305826f128e 0x10e41168a0e96bf 0x16340b483f107ea 0x2d6c18f8aeb0522) (w 0x1e9c2a8826f1312 0x212c35f860b0e8a 0x294c3c887e90fc6 0x187c414416984b6))) (q (q (w 0xc7c0cb8839169a 0x21444fa8989086a 0x29ac425860b07d2 0x1d143ef87a71122) (w 0x1252414c52f0f22 0x19bc5078b5b85ae 0x1b9a507c7450f4e 0x3fc507819d003e)) (q (w 0x1c240c9834f031e 0xc7c1488b27045a 0x272449d8439086a 0x27d442889890c16) (w 0xc137884b11b6 0x1f8c01a83e91052 0x5fc507401f8f22 0xa440ca8197008a))))))) (q (q (q (q (q (q (w 0x9bc4c4831f086a 0x2724425860b0fbe 0xc6c2c985b111b6 0x14bc0fd89f510a2) (w 0x19642c748298fc6 0xc7c14888390ada 0x1afc305826f1312 0x20a42b6c3f51096)) (q (w 0x1d143ef87a70006 0x228400f47458f22 0x5a612d8a5302d2 0x96e470801b0c05) (w 0x1f62414c3110c05 0x2cec3e98743128e 0x1d4408447438796 0x4262a889430f66))) (q (q (w 0xb7c3d987511699 0x214408485710a76 0x1ac441b88db0d4a 0x8a44948197032a) (w 0x6ec425860b0522 0x6c130826504ce 0x107c2108377061a 0x42600189f5084e)) (q (w 0x6c264c4c90319 0x12ac32147d98c06 0x1f62321c5710b1a 0x5a4084889504ce) (w 0x2afa01cc0391142 0x2244535874300ae 0xc42586b1106e 0x161c42f410986ee)))) (q (q (q (w 0x182c4fa822f164e 0x1bec5af47439096 0x1c0438887170e06 0x1ac441b80650e86) (w 0xc0848abf1096 0xc7c2ea41098072 0x17563a58799155e 0x27d42138109083d)) (q (w 0x1343cd410982d2 0x163c13787990f3e 0x2d7c3cd404d96aa 0x3a414e847b08d2) (w 0x15b233bc6770a6e 0x1e7c40287b30ea2 0xa7423d85d48adb 0x1342b685370cee))) (q (q (w 0x1afc30583f516aa 0x13646d86a51096 0x194575826f15b9 0xddc20f890f084e) (w 0xfa401a856d009a 0x182c5aa858a809b 0x108427a84270d7e 0x134188884b09d6)) (q (w 0xe400184750212 0x2c84494404d82d2 0xa7428085690b4e 0xb7c1bb8ab301d6) (w 0x8b42b88837083e 0x1ac435f84270452 0x212c4fa885113e6 0x2d6c32c41098aa2))))) (q (q (q (q (w 0x50c0c580ef01fe 0x15ac17984df027e 0x190c210822d0b06 0x109c1a7831f0522) (w 0x1ac435f89c90d12 0x27d442881930c16 0x262442588db1436 0x1ecc3a8881704de)) (q (w 0x4243cf8811100a 0x62e1ae86de8213 0x4244fa84270175 0x165c0b48039009a) (w 0xcf41a5403996b2 0xd415d85d4809b 0x29ac1b740bb852e 0xd41f480351122))) (q (q (w 0xe420f83770726 0xe4c530410982d2 0x27d41f083e9006a 0x42421381690072) (w 0x42619e83448073 0xd20b4c0950071 0xfa4487834580ce 0x1f8c4a387e886df)) (q (w 0x1ac431e88370f4e 0x278c01a456b9096 0xc521856b07d2 0x15ae01c808102d2) (w 0x5a60b4863d16b9 0x15b609c80670669 0x165c01c856b02d2 0xfa42b6803482d3)))) (q (q (q (w 0x165c2b5803902d2 0x1b9a0b4c039012e 0x28542b2456b8d6a 0xe40e98a2b002e) (w 0x7a2b6c47302d2 0x5a401a83e90c7a 0x10b40ee401f8ada 0xe4040806703bb)) (q (w 0x15b40b48745003e 0x7744c487908b07 0x5c0c6819300ce 0x160c00f80390102) (w 0x7e01c80970ada 0xa1407987550199 0x5c0478907127a 0x1d12066c1d30032))) (q (q (w 0x33401a83e90c7a 0x7760b4801f0072 0x275a2b6c0dd1221 0x263c1b780670a8a) (w 0x77406687450c7a 0x77601c8169003e 0xdbe00c8017109d 0x7c2cb803903ba)) (q (w 0x25e405d89ec83bb 0x109c5858837083a 0x27d441d88e90c2a 0xd41f488db0b26) (w 0x147c1d240bb954a 0x112415383b700da 0x141405d8393083a 0x6400b809109e2)))))) (q (q (q (q (q (w 0x165c01c80cd0006 0x2460ee8169003e 0x24205dc34f0a59 0x165c01c801f06de) (w 0x35c06a86d4803f 0x246534801e8073 0x7e0488b57003d 0x30c03089950c79)) (q (w 0x7c3f58a691142 0x336450825a8123 0x180c1e6830d15ad 0x22844ca80570fb6) (w 0x1bdc05f80df0186 0x22444948a6b0332 0x5a63b780cd04ce 0x1e843b781d70ded))) (q (q (w 0xafc1c1859883bb 0x1d5c1e683cb0752 0x265402b87db1402 0x30c45087390e32) (w 0x77405f8b3501be 0x212c448860b14d6 0x1d4c40f81690f42 0x24453488090f6a)) (q (w 0x5a600f88130ede 0x1bdc0cc8a691311 0x19c17341dd803e 0x7c0ee87a086df) (w 0xc3436887c883bb 0x30c4ca8057058a 0x1f6c0ee80bf01be 0x1dbc0b48b4b06de)))) (q (q (q (w 0x24453488131016 0xe0c4b04169803e 0xf341e582bf056e 0x21444fa8a6b0636) (w 0x1ed43a9881f1122 0x15c3ed88131012 0x22840618061132a 0x6c13784c883bb)) (q (w 0x77442e82c50f42 0x1f6c02b8061132a 0x7c0b488a10186 0x93a048c09114d2) (w 0x184c30282910d9a 0x77604c88a082d3 0x29f215bc27d0e41 0x19c16842bf8906))) (q (q (w 0x107602a80b286df 0x2402264c09b0c05 0x19c5534505812e 0x160e18489168a3f) (w 0x11da2c9c19b0a31 0xc3426445d58c56 0x180e08388a28993 0x203a302c4f7169d)) (q (w 0x180e3b587850c06 0x2632321c9f11041 0x69436f467782ae 0x1b4655480be8d6b) (w 0x21ca34dc69b051d 0x31c39047438622 0x2ca43f247458e02 0x1d5e06b86e68eab))))) (q (q (q (q (w 0x1b2a3b7c0d70de1 0x1b2e012808304ea 0x944fa47d985f2 0x1ad606e86b48fb7) (w 0x1f96012882715d9 0x22e23ecc1450fb1 0x1dbc3f9482181b6 0x1c2c06886e88edf)) (q (w 0x6c448a40398072 0x212e1178aaa904f 0x1f9613a80830fc9 0x213e07d84830ac9) (w 0x2a3a42ec23b1595 0x1b143fa4873804a 0x225659a80388d8b 0x24f63dc835b0fcd))) (q (q (w 0xa3a4a1c0cf0e51 0x78c14a49478336 0x25e61ad8ab092c3 0x1b72465c8cb1611) (w 0x1b7a4c4c6ef020e 0x28f436f49e3966a 0x27c6045895093db 0x12ba08ac115094d)) (q (w 0x1dd438280d50826 0x104e01287bb0f8a 0x2fa253c8cb1385 0x41c3c248cb815a) (w 0x22ec38749f5901e 0x1cd406787f49177 0x1ce0128072941f 0xf1a353c0250d4d)))) (q (q (q (w 0x9423243c7804a 0x1186012846088cb 0x105a20cc0250831 0x9420a4417804a) (w 0x118e0128462882b 0xf3222fc02508bd 0x941e743cd804a 0xf2e01283ca879f)) (q (w 0xf2220dc0250835 0x941a043c9804a 0x24ae012892a8683 0x29b24f9c02513e5) (w 0x945374a15804a 0x211601288449487 0x236a42fc02510bd 0x9450d48db804a))) (q (q (w 0x224601288909437 0xbfa4b3c02512cd 0x9412942ff804a 0x806012820084a7) (w 0x2a4a086c0250219 0x940e44a53804a 0xe01280028393 0x2142006c0250019)) (q (w 0x942f84851804a 0x5b6012816c8be3 0x218a43dc02510f5 0x945594863804a) (w 0x211e012884694c3 0x257a4bbc02512ed 0x9452e495f804a 0x29b60128aea94bb)))))))) (q (q (q (q (q (q (q (w 0x2bb20afc02502bd 0x943614a6f804a 0x40e01281028d87 0x140a1b5c02506d5) (w 0x940574503804a 0x17ee01285fa815f 0xe1a494c0251251 0x942f54387804a)) (q (w 0x166e012859a8bd7 0x18720b3c02502cd 0x94348461d804a 0x29f60128acc8d23) (w 0x22a2500c0251401 0x9437248a9804a 0x22fe01288be8dcb 0x1152547c0251671))) (q (q (w 0x9435c4455804a 0x1ee012807a8d73 0x22da52bc02514ad 0x9400f48b7804a) (w 0x19e60128678803f 0x1032549c0251635 0x9443e440d804a 0xb1601282c490fb)) (q (w 0x2420a4c0250291 0x9c3244025804a 0xa013c07506aa 0x29ac1e64075831a) (w 0xd560c780028123 0x188a554c5951035 0x1192559c3f307ee 0x245400148c5918a)))) (q (q (q (w 0x2b361498b090326 0x1a6423183210a35 0x118a56bc3610cc2 0x158a575c3510856) (w 0x160410983db03e2 0x158e0ad892083e3 0x44a193c3270995 0x4940c344cb826e)) (q (w 0x61e2ca881e824b 0x2bb604580dd0179 0x1a453c12d114d 0x2cd437a4007824a) (w 0x49606780d70e6e 0xfa444888c308bd 0x231e04a88c69637 0x286a2dbc0c50b6d))) (q (q (w 0x2c4434c4b2191f2 0x49609287f69653 0x2312290cb110a41 0x1dc02a4b3986b6) (w 0x2cc05883bb03de 0x23c130825f0026 0x2c60a2825280ef 0x10520f7c27d1611)) (q (w 0x23ac1e643bb885a 0xdd601983749677 0x1ca5a5ca410319 0xdfc20d4b4d86fe) (w 0x2d560408416969f 0x8f611f823d01f9 0x8fe38c805b0f11 0x105a367cb110d9d))))) (q (q (q (q (w 0x19ac3954b5786fe 0x34433c4b598f26 0x2d6e35288da81a3 0x226a562c1591589) (w 0x226e4b386cf126e 0xe1a3f2c4330fc9 0xffc50d43878866 0x210642081f687ff)) (q (w 0x11824e9c9d312cd 0x3dc0db4b5d885a 0x26944b341b781e6 0x13dc58885ac96bf) (w 0x5de0bb899a8b5b 0xb224cdc0df11f9 0x21fc1a4834b0602 0xc061b484628593))) (q (q (w 0x72a5b0c0410395 0xd6c2324b6383be 0x1066217841896cb 0x244a328c1a50ca1) (w 0x6ec4b949138256 0x2d9e31f889092e7 0x21ca4e9c2f913a5 0x2c842c84b69885a)) (q (w 0x2dae1a788728b23 0x188a5b6c34f08c5 0x188a5b7c3e307ce 0x11921a9c35906a6) (w 0x10f4439435987d6 0x1066041841896e3 0x21124afc0cb12bd 0x24444848458aa2)))) (q (q (q (w 0x9bc2c840918576 0x192632483c68b23 0x224241fc157107d 0x2dd61e38b7394d6) (w 0x1e825afcb5f09c1 0x29a43724b778446 0xc8619080a696f3 0x1396463815d09c9)) (q (w 0x17c25bdc5510a71 0x70c1294b7d827e 0xa7426d87ae84a7 0xeac2ad4b7f8532) (w 0x1afc13785910b1a 0x56c2794b819622 0xc2c2e94b83861e 0xf2c47b84648ba7))) (q (q (w 0x2e1e1d2878c970b 0x2db2462c8c5164d 0x5743454b6d9186 0x8cc0e682129713) (w 0x10844b484248467 0x2e2e0d580fc92d3 0x1eda5c6c35b015d 0x1f1c3e187c1098e)) (q (w 0x24c43f844c78f72 0x2e3e1f586d49263 0x23a43ed89e70795 0x66c4e34b9191b6) (w 0x24449383ca9727 0xacc1e68034972b 0xd3c4288ac0972f 0x236c4748b970696)))))) (q (q (q (q (q (w 0x19c04a80bf018a 0x164a560c1d300ae 0x1fd22c9c7f50d8a 0x11a44934b97964a) (w 0x26c429dc5390a76 0x2cac46d86a5006a 0xd2c1a7887a924f 0x153c2c084ab023e)) (q (w 0xf845958b97124e 0x1654030820d0376 0x47e56081d300ce 0x86011802101c5) (w 0x38c01b8a4104c1 0x3e04a800f017e 0x54c04a848515c1 0x8400e8343001e))) (q (q (w 0x2a2424280fd02a6 0x2fc08f84a90946 0x254030820f039a 0xd2007c1d308ee) (w 0x29ac35284c7172a 0x164a010c89111b6 0x8e5cb8b2b0c5a 0x12ac2c0854f0a75)) (q (w 0xf8401a89b10046 0x1a9434c84c71656 0x8400188db1622 0x19c02b84770ed2) (w 0x83c2ca800f00c2 0x21640dd81d3041a 0x26fc494400f841e 0x99c04a8b788043)))) (q (q (q (w 0x19a2011c0031712 0x1f5c4488a6b172e 0x1a34011881b0fce 0x83c02b81d3001e) (w 0x3e03080670b2a 0x203c5cb80910f89 0x15c01a87690dca 0x99c23b8061041e)) (q (w 0x132405f80c504b6 0x74c00788290b2a 0x261a011c09500ce 0x1bf43ad876707d6) (w 0x6443b487610ed6 0x13240628023006a 0x96c23b8255017e 0x18404a800f1052))) (q (q (w 0x83c02b81d300ce 0x10bc439400f8b2a 0x47e3e582928047 0x1fd20e6c42d0f71) (w 0x270a106c64706be 0x23c49d42559642 0x17544d1425b8136 0xd7e04d89008687)) (q (w 0x13b2263c27d0dad 0x1f64395453b82b2 0x1e4c3ee87f30f76 0xb7c45345d59276) (w 0x4c446080fc8c5b 0x160403f82148dfb 0x1da203fc53f0a8a 0x16c1e642158232))))) (q (q (q (q (w 0x1d862ff80c28eb7 0x158e03385631549 0x288a3b3c0890185 0x17fa3b5c0171242) (w 0xd323ecc9cf0066 0x24ec4e1482990ee 0x21de41482b090b3 0x85a24ec49d13b1)) (q (w 0xa0451c48c1801e 0x8dc0b38ad30e4a 0x159449689018436 0x1f243db83e903a6) (w 0x18411949278f76 0xf1a493c595124e 0x23ac58782b306ee 0x2bdc305854f1132))) (q (q (w 0xa0413f8b270c1e 0x74c00f8a3904ce 0x8bc0b3872501aa 0x1edc1f489270e0a) (w 0x9fe2ca87c90f76 0x10b43dc839312c5 0x28e413381c9084e 0xfe411781670e4a)) (q (w 0x240424f80b68c1f 0x2b2c03285650432 0x7c307870510ea 0x74c3dd87c904fe) (w 0x4444eb40b78b2a 0x2b2c032823701fa 0x1af400f871910ea 0x9213fc1d3109e)))) (q (q (q (w 0x8dc07e460f9446 0x1abc24f8a5f03da 0x5c400d833d069a 0x28e404a89e115d2) (w 0xf8413f89950c1e 0x1ee62ca81d3109e 0x3f411b80390c0d 0x277c52f81ed00ae)) (q (w 0x1abc159849f006a 0xdcc19e834d1396 0x2ba40b8801b069e 0x28e42ca81d3109e) (w 0x277c02b864c8c0f 0x1abc01a82b3093e 0xd3c19e89cb069a 0x9942ff825b0032))) (q (q (w 0x16540e9884f0c0e 0x5640e346078f72 0x100c2b289d708e6 0x183c13f887500ca) (w 0x213c303801f0e32 0x23fa0e3c59503a6 0x8dc4eb8b011352 0x74c43a8acb00ca)) (q (w 0x288c51689e084ff 0x9fe0e3870b04fe 0x3f40e981531159 0x18410c8233022e) (w 0x213c0e3870b04fe 0x21020e3c59503a6 0x135413383730072 0x74c3fc822f1472))))))) (q (q (q (q (w 0x8ce0e3806b0b2a 0xcf41dc83af161d 0x74c42784d50d7a 0x99c1a788c484ff) (w 0x3540e98a3909aa 0x185417743af87f2 0x1bdc49a866d0006 0xd3c1b9852b08ca)) (q (w 0xebc51c84d504ce 0xbbe2ca81d301aa 0xbba069c0d310a1 0x1ac2ca827f132a) (w 0x1aba035c233038e 0x135419e80951632 0x16540e9884f00d6 0x2b0c001406b816e))) (q (q (w 0x71e0e988ac816f 0xc0cd8a690bbd 0x71c09f825702ae 0x1ac07f87c504ce) (w 0xf32119c1d3120e 0xacc03387b707de 0x11cc305889911d6 0x29a4001857b1612)) (q (w 0x1c143e4883f02ba 0x5c457b82370472 0x99c0f981c704ae 0x277c52f8057120e) (w 0x1ac0e987c50466 0x86c133884080d7 0x95c5348a5f1472 0x71e0e988ad1472)))) (q (q (w 0x220c23983d70759 0x122407e4233869a 0x45c24f85490c6a 0x5c400d834d0466) (w 0x71c04a89e1149a 0x240a0e3ca3903a6 0x27840b886fd15a6 0x8ce0f9813103a6)) (q (w 0x127c569811113a9 0x8cc00c834d0af6 0x864109813103e6 0x1ac0e98a39038e) (w 0xd7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(1,1425454),(3,411078048925822023393198867443441444667426),(5,10847144907794660253719),(6,846849518089030855946956030024),(7,1121499123834839191),(15,1117019163706990689),(16,1080959577744703520),(17,436899197002973213),(18,1117019163707261025),(19,454635022720153215127120197213664087130129),(26,1753174),(28,10201727009),(29,133055538471123),(30,1490998),(33,120409073909917),(34,52174511276858908223245567086349860904),(35,132505044304017),(37,12282183833),(38,1085492868750631110),(39,212523165492200682788326650029407069528578917757329434),(40,65288783476248604570755208),(41,1282437145588709876344517400990511179273355296),(53,133603213631566),(54,8486475169637500305608),(55,1094503917571096746),(57,50583642456090),(58,11812552750),(59,990911227651121309),(61,66527433523256),(63,5050921700294431971735152407011494),(72,463919145969901590),(78,1414162722278776874),(79,100949475365906288218857546),(81,15772287183),(82,8855495625551455412394),(83,277331515939561726010775109666),(85,1040432681274695830),(87,62129588273200),(88,481917599077490714),(90,9003105606939157643476),(91,11408908334),(92,10738679831),(93,1085497268139065425),(100,8855139800492855271457),(102,8929210523360460988570),(104,30789479899153),(105,436897547735474193),(118,133055739773139),(119,14905419600110310195234),(129,62129588420650),(132,8892357580805170086086),(134,1504253408134668358),(135,175933739196472),(137,8929061902373466005673),(138,1121523314097250473),(143,11806997156854105505824),(146,16241279009),(147,129207382007965),(151,1026923531123114138),(154,15637799081),(156,132505044115611),(163,30225285546890752019488808),(164,2292159902540304564307205126619165),(165,747805852612901954708832616486),(166,102816082665626),(175,32989308665882),(179,53332219985949),(180,129361814882669232803545114),(182,53332219920413),(183,1026919682966642856),(185,1067478468093370536),(187,1067482316853862573),(188,118211393167510),(189,130305685299354),(195,133057081180274),(196,96768767647783),(197,6862837367098044964922),(211,101167351930931),(217,1085492866602901649),(218,15369650290),(219,131953543487662),(228,544988887400284185),(229,2312442300355490579888528234397714),(230,981897974974750798),(235,1441184319505956881),(237,931042135182631542382517485616),(238,120410953179319),(241,136351656902713),(246,103916131229862),(247,1441214006319906845),(248,616567288136468207895427080342),(251,432),(256,846853145309220565352855535686),(261,8560329705974331457736),(262,131955220938833),(266,8523413693231168676015),(281,73449217253123432000053402),(286,1121521663957368985),(287,9150404799263056519191),(289,136351858475181),(293,7505387856700126030729720984199195),(297,517946396431958042),(298,62129588371516),(300,127008761258150),(301,12550627421),(302,1085496717511073962),(325,321),(335,1657386792259280913),(336,63140763971218915807341201539184787522),(337,129206509478033),(346,3579060206902842753046),(347,102265050865722),(350,1094503917571096749),(351,1925349),(352,596740296136219347712567869472),(353,871584748658485019619367772192),(354,542278793642921171429886263318),(356,8523422703179605336209),(359,73450914556265487358607560),(360,1035946125889749142),(361,129207784546474),(369,15772434607),(370,1094495120404390089),(371,8966144560948835467414),(373,1094502817254269082),(381,1094498968896454834),(382,127006881923177),(383,827043686533867342118183862342),(384,12987016787981905428497),(399,175929981050912),(400,277331515939638287204440408098),(401,120410617782426),(402,15089945614031377539106),(403,8855486620552029077654),(404,1026942225639629000),(405,1080977169931173935),(407,1040456872678252694),(408,1040455772025569454),(410,8929260079450915717270),(414,1085492868750647503),(416,1504246261309063238),(417,1089998117846769830),(418,12282159190),(425,123314603015258981840576578),(426,11812519982),(428,12986944724889504055321),(431,120960977592507),(437,940939005888303287318314573850),(439,1035946125889749175),(440,1035927976296177703),(442,8855378519866314465441),(444,15772278865),(446,57491443542417847953778846112267059206),(448,8523422702080295076047),(450,1080993118353195051),(451,126039482614135679782985754),(452,113259362123823),(453,12470512453668838203410),(459,2028481148842970340620963707944994),(462,1080985420496978064),(466,129207314809039),(468,14315123789751940145186),(477,1558298803491717194),(479,1040450275608510671),(480,15839617250),(482,1067478470241165512),(483,1540279456911474758),(484,12617969311018801217558),(485,1540279456911474710),(486,1540279456911376406),(487,1540278906820018198),(488,1121529913046393045),(490,10469769277),(498,122408203798455938494070850),(509,2434136767347830231678982132613144),(511,63779392602162),(513,1026940026482163865),(516,1121521666105114777),(517,136354006221005),(518,4464621025927824343072),(519,4464634531777024884761),(521,594273485251992125911155195951),(522,1558296054712647754),(523,1558296054712647706),(524,12765583798203610259485),(525,1558295504352788506),(526,544757697290793402271590973580),(529,990912328638873675),(545,1026942225773822109),(547,12282232985),(549,63778184716348),(550,8043483056850581823504),(551,12987052816778052313120),(552,12618090910408166268998),(553,29319808829438023770046493),(554,1585320401054203933),(556,1914089222441812010),(558,3579078226248215167005),(559,1585320401323098192),(560,1585320401323098144),(561,1585320401323032608),(562,1585320401054597152),(565,194620672491619),(566,194621209362531),(567,194621209395299),(569,15705358563),(570,16242229475),(571,16242262243),(582,12987016787981838319633),(583,18777373921608059924081185396179214370),(590,1080992017096958119),(594,1657439569421631536),(595,4169446096400049102880),(599,11806425144171730042905),(603,1085496717980950733),(605,13282160193960348811304),(606,13282196222757367775272),(607,891425031574052344718489354278),(608,1044962122311327951),(611,85771571142672),(612,1089991520709894331),(613,8929061901823307538601),(614,12765583798204147130397),(615,1117024664621220008),(619,10884029392041627942946),(620,1080993118353580239),(626,1090000314990772378),(627,14698127513),(636,11437499272096421175334),(640,15052993577442286829634),(641,481918149437308975),(642,14765744335),(644,8412701696994047139994),(645,131957301805228),(647,194067560792096),(655,14698602679),(656,4026990640),(657,132506923425967),(658,1085496717980573866),(659,3959816224),(669,1062978719843836079),(673,134704335896755),(675,1099011914909573335),(685,13724918087124272185396),(688,109962371203209),(689,1058459724167897239),(690,1117026313418735794),(692,1842027227269890082),(693,8043708236831950323793),(694,118209782194321),(699,13872496536165609562167),(705,120960977576123),(706,11142099159290017587238),(712,7248511035),(713,13577884630810639466543),(716,1751936541212688390),(717,26391433527334),(718,1769950939722170374),(719,14315123789751604543522),(720,963869287847886934),(721,1823994135250616326),(722,1842008533760098310),(723,15089887040847405711394),(724,1121530461661241528),(725,3449143),(726,63779258589244),(727,2810167),(728,3547451),(729,8966176092743230144678),(731,1663009),(734,3350811),(735,133056142303399),(736,3514653),(737,3579078221850168655904),(739,14499591230488700059682),(740,14647165183078376472610),(741,14794739135668052885538),(742,129206173704365),(743,3187043),(744,2434178864865948503441732438204450),(745,1058471271926030543),(746,70730204155715732374290479),(747,1558298803491651610),(748,262473513614047507931055063074),(749,262473513392659557448776220706),(750,3350827),(752,13872496542762007986201),(753,2548015),(754,3481903),(755,3547439),(756,103916131229846),(757,517972787932512298),(758,14315123807345938333762),(759,2892087),(760,3959832618),(761,1044962120432017583),(764,3547447),(765,62126366777376),(766,3350841),(767,13960339611),(768,1089956879851757596),(769,767595368392434672892147269682),(770,70726329902555008782991400),(772,2332704912893443004169322554933270),(778,3547457),(779,3187015),(780,13872496538914858180664),(781,3252585),(782,32989308600346),(783,3318099),(784,1080993118353596618),(785,15052993570294320398402),(786,14942313105852063088706),(787,13893157024),(788,1116992773615460380),(789,129208120172751),(790,297137347494756763937762803746),(791,1117012562409168989),(792,12618009843415447429145),(795,1089973926376063130),(798,53332421574688),(799,3514703),(800,3187027),(801,601708682971479263127449272524),(802,1414180314733232157),(803,1080977169931051089),(804,56826525286097205461726660409856114694),(807,1049465722005741770),(808,1657386792460754961),(810,842272098311438490),(811,1121529911972389045),(812,14942313113000029519938),(813,1080977167783157777),(814,3514715),(815,102266997989527),(817,2213875027614258954266),(820,12618090910408166268950),(821,1441184320109936669),(823,2454431560583041301546289728946210),(826,125359024103578),(827,126456388042927),(828,30789479956497),(829,120409074057386),(830,1286177),(832,101167351906343),(835,2974017),(836,3416427),(837,12617998506),(838,15772016806),(839,34711779049106740402409148945044988408885317853218),(840,188022327369750),(841,111613048217754),(842,1441218403963764753),(843,1310747),(845,202863922315312),(846,133605831188693),(847,34156139337732942140399648),(848,113260167282749),(849,108202661326189092844003375),(850,3449203),(851,36574286124867380446691360),(853,297140974714950986839901093940),(857,12987016787981905813536),(858,6862913961279206408241),(859,2028456387322359838346025126608914),(860,871584749101432061770966245408),(861,1310877),(864,125908511481958),(865,66524144861216),(866,131957099700320),(867,4464630028177397710880),(868,145657470096019569166547312004427082432546),(869,3394610777814538207261),(870,100615380738099),(871,3758489632),(872,126456052441248),(873,120960976576539),(877,100952795824878851417890895),(882,62126433886240),(899,96723215973965194959642656),(925,13577312604388260962351),(929,1094503916833038551),(930,837755302798901281),(938,114856808354507317928738876),(939,981863890114265121),(941,12617969311017995788313),(942,129758144454826),(943,4464548965035318673465),(944,13960339606),(945,125356876357786),(946,11812593707),(947,1286294),(948,1040455773099507878),(949,963884131993116827),(951,128652524994593),(955,981863890114289680),(967,963872582959571002),(997,131951865233469),(998,34155733486838174024327200),(1000,123314123386407213708361757),(1002,8634040080387332194393),(1004,932341340938920081),(1005,53332488683552),(1010,133596770164765),(1040,14429692057),(1041,208914994790459),(1042,12322934001327489499206),(1043,1085494516071653521),(1044,13893214406),(1045,13893189833),(1046,1094503917638443174),(1047,1044962121573064870),(1048,1117019159009239136),(1049,1117019161626460249),(1050,522468138336845856),(1051,206716307021912),(1052,14905419600110645796898),(1053,3449209),(1054,1058471271456170138),(1056,4026990624),(1057,121510666354899),(1058,4464630029828141572125),(1059,36574286124865180886564896),(1060,13872496542763753201752),(1061,1441218405171724313),(1062,100615851294873),(1064,53332220182560),(1065,15772434541),(1066,10402660410),(1067,11806997156850347401248),(1068,14020507366507517141052),(1069,594245071879327059109264850984),(1070,1121514516997619865),(1071,66528238829624),(1072,3481959),(1073,517972787932479526),(1074,3579078226248215167008),(1075,14020043460559512240179),(1076,247617327739620402908436430882),(1077,9150639005139001606187),(1078,9150287705671201398812),(1079,8966198612941531087050),(1080,8855495625552529318092),(1081,53332488618016),(1082,1094492919233421465),(1083,1026937277166190790),(1084,9150566928848098377817),(1085,62129588469840),(1086,544997684231667760),(1087,1026937277300465809),(1088,1026937277166215368),(1089,126458200187082),(1090,11142297321521979711530),(1091,103366643630123),(1092,73752592536779443454320793),(1093,2434178864865653283477311055216692),(1094,1441214006924009504),(1095,8855419025868775497821),(1096,428),(1097,1080949679992578107),(1098,10537336865),(1099,927843787483856943),(1101,4464621021529240895520),(1102,62871522110316104501043340),(1103,981886983817895994),(1104,14429905050),(1105,1396182408629731366),(1106,175925820325936),(1107,297137347494716231541116469282),(1108,544997681010171936),(1109,1121530463204868153),(1111,132502896615594),(1112,14429937847),(1113,102816485294234),(1114,1044962122311065775),(1115,36574249231379233027620896),(1116,14429716633),(1117,1031442522906509336),(1118,1630361895557636173),(1119,517946946456313882),(1120,9187320823005027131558),(1121,3514721),(1123,15772115122),(1124,3481935),(1125,121508719730842),(1126,3383643),(1127,1121523865060548665),(1128,9150404814659709632569),(1129,3416379),(1130,2434166482744992868098160277864488),(1131,1666398390298886226),(1132,8966203116541158547657),(1133,420),(1134,2029358041783033077782),(1135,544750442739634438176733528204),(1136,120409141239978),(1137,3383607),(1138,941366128016760879),(1139,927841588460568623),(1140,3449175),(1141,3383639),(1142,3088727),(1143,11812593837),(1144,85771571437601),(1145,1040432131183337622),(1146,1117010367546597430),(1147,2892119),(1148,3416445),(1149,136351656443961),(1150,1532064),(1154,16309330098),(1155,12617998514),(1156,1094503917571219669),(1157,119857237205085),(1158,131957301944492),(1159,945838393240854617),(1160,14429905056),(1161,2271889873848535090615370587144226),(1162,127005875372207),(1163,120960977551547),(1164,3383631),(1165,3416411),(1166,127008023118031),(1167,8412683688093633077452),(1168,127005875364010),(1169,127007217606831),(1170,7896143326083057901743),(1172,4026925088),(1173,3221487645),(1175,13208413754460270542886),(1176,1053968764360220768),(1177,133605361377430),(1178,12550799535),(1179,3481969),(1180,132502896590993),(1181,14631010397),(1182,8855419053355559501905),(1183,131957167612079),(1184,131955691233424),(1185,981870487184031777),(1186,777501306706093033125370069039),(1187,1441214007192518703),(1188,120410080493651),(1189,11745411121),(1190,3383667),(1191,86321998798998),(1192,118208037339289),(1193,8486484158686758821927),(1194,14765744330),(1195,8486321992267675230262),(1196,1612413468081176614),(1197,6161460244988922372118),(1198,13208332681419566997542),(1199,32438814482449),(1200,11807033199947459985440),(1201,990912328639144093),(1202,84122707042331),(1203,424),(1204,986400482137440410),(1205,136349642858551),(1206,1094503917571219657),(1207,1080992567254687822),(1208,279807395206457740615961870370),(1209,1396214301983711287),(1210,13872496542762075299913),(1211,53330005327897),(1212,8855121755855695503393),(1213,117657945710681),(1214,119861331804371),(1215,11585073225236054728730),(1216,1062978719844098255),(1217,1261591),(1218,13208332681418425950255),(1220,8486322008206566809616),(1221,136349643120727),(1222,126456052441258),(1223,15772434587),(1224,129207314800711),(1225,1585320400987529296),(1226,136353804386393),(1227,13651108582383788974135),(1228,11745411115),(1229,12550611089),(1230,11812593824),(1231,14698561738),(1232,34154183771167204275593238),(1233,1040455773166624934),(1234,3481963),(1235,7896134288640320413774),(1236,12685009069),(1237,11745444009),(1238,129205167055017),(1239,1053925882802675799),(1240,1089954680358510679),(1241,111829881506892948957519927),(1242,15772025007),(1243,115459191160925),(1244,8855364996965891448886),(1245,129208052793519),(1246,1058466323049865370),(1248,131951059410991),(1249,1711429987989159996),(1250,1094495120404332698),(1251,1657386792460615728),(1252,3449191),(1253,127008023109834),(1254,11437247068317056942099),(1255,11812593819),(1256,1080963428250878096),(1257,486447589735653418),(1259,1035928531555958934),(1260,1080992019110232231),(1261,247607957310063223078939590662),(1262,1794208),(1264,1094477526070542490),(1265,102265117949968),(1266,1117026313418997970),(1267,120406858768467),(1268,119311374598343),(1269,1094495120471548054),(1270,968376184734171152),(1271,13355929156954645700650),(1272,118210050629785),(1273,66528171720760),(1274,8855473083357954695207),(1275,7600761199081552486428),(1276,931039717331005828323848421448),(1277,53332421525578),(1278,11745443879),(1279,127007620407462),(1280,53330273763357),(1281,14765744338),(1282,175925618802717),(1283,120409141239986),(1284,1711434386572542012),(1285,1630365194696540234),(1286,8412539555311223431340),(1287,131951865233441),(1288,10738647067),(1289,74962366992199753001500882),(1290,30790016974870),(1291,30225396254380090710122536),(1292,1914091971220881482),(1293,416),(1294,13960339531),(1295,1693419987324829721),(1296,10268885137),(1297,126458200187035),(1298,126458200187040),(1299,1085496717980852429),(1300,12282175633),(1301,1099011914909311159),(1302,126458200187051),(1303,14698545359),(1304,103915862720668),(1305,13577312604388663763017),(1306,12550668445),(1307,12550643857),(1308,133603280773303),(1309,14698152093),(1310,14429659281),(1311,14698127505),(1313,544983387359035417),(1314,102815746965565),(1315,13577312604388730871887),(1316,9150666051479267508390),(1317,1441205211099496473),(1319,1085494518957400233),(1320,1053962166686457949),(1321,454634856505781752285016908601761049657410),(1322,100616052621465),(1323,53332219789341),(1324,12282175521),(1325,9150639005135377129515),(1326,7785513052),(1327,1094477526137757862),(1328,63779392733266),(1329,2908499),(1330,8966135553749580988598),(1331,10335993889),(1332,1261601),(1333,3514711),(1334,66528171753532),(1335,8965919311140156309530),(1336,1228833),(1337,8855491099955487432747),(1338,1026941125456904346),(1339,1080993118353195178),(1340,16617317571325240029249762260622311458),(1341,9150548929847785488473),(1342,871584748658467005220858331168),(1343,125359024103626),(1344,1950125162796302374),(1345,13208413754460270772294),(1346,1794081),(1347,1089973926376104090),(1348,1121523315976364201),(1349,1121529913046130869),(1350,15772385499),(1351,9150675051526998458428),(1352,117112015560848),(1353,508960090113040416),(1354,8523413693780991590574),(1355,1094498968359354550),(1356,14698127393),(1357,10537353361),(1358,8560329705972183711912),(1359,1089973376687325334),(1360,1121523315238314134),(1361,1121521666105204940),(1362,129208053055695),(1363,1794198),(1364,136905438937200),(1365,175925820325920),(1366,1121496924475826326),(1367,175925820260384),(1368,1080947480969617441),(1369,123314123386405014953541657),(1370,11745411227),(1371,8634098664021563957402),(1372,1711431637256339501),(1373,1094478076094898330),(1374,103371201321300480420937750),(1375,8929260061856581927062),(1378,11806974655902626807840),(1379,8855473044873370263623),(1380,13355924648408021327914),(1382,11806956639300933353504),(1383,13651113095330339184727),(1384,9150675030637351862389),(1385,124806650757288),(1386,8412557571359201657000),(1387,15200626076826045120544),(1388,1116992770998689846),(1389,544988887333396512),(1390,9150422813660022513722),(1391,8929282591400865906855),(1393,122105972343534686463975458),(1394,132503433502889),(1395,1040432681274720431),(1396,13960339627),(1397,12986944727088460570656),(1398,102814874517649),(1399,1040449723772100783),(1400,11437499272096421175318),(1401,1121521114201645228),(1402,133605361377451),(1404,8486430115490425069607),(1405,8633913996085943459883),(1406,8928908745346887942176),(1407,6862873409089941487648),(1408,98967590600800),(1409,1035926881885814886),(1410,1116978477548707933),(1411,9150620988537844391975),(1412,1441214007192444960),(1413,927827291655610446),(1414,1080949679992873053),(1415,1099011913835569335),(1416,413),(1417,1040450275608486038),(1418,8486186877131357364311),(1419,114856808354500720858873916),(1421,544988887400505424),(1422,1080993117078126762),(1423,129207784521915),(1425,7600761199081552584785),(1426,8855401009271242760281),(1428,369),(1430,7896044216647773003834),(1431,7895909108658951888924),(1432,9150422813659686715424),(1433,1117005966950203439),(1434,1286289),(1435,1414228693312036890),(1436,11843318655411645177888),(1437,1860035030454681622),(1438,1116978479696125980),(1439,1117024663345430617),(1440,1117010367815032890),(1441,13624541359),(1442,1360149213027319846),(1443,837753100084658209),(1444,427413596380028176164827685574127175172138),(1445,851278747609153692),(1446,517964540790104090),(1447,12765664862997775466522),(1448,12282183766),(1449,11807006180546168946720),(1450,1558330689396105298),(1451,12765664863547799822362),(1452,11806753962473153822752),(1453,371),(1454,1585320401255989280),(1455,58830449360938),(1456,2312442300355490579888528234397719),(1457,2312442301262406305528384630046738),(1458,12987016787981637378080),(1459,335),(1460,53332421509152),(1461,114905475416096),(1462,1932159145617358880),(1463,123314123386405015691821122),(1464,53331682918429),(1465,343),(1466,48384350765126),(1467,1116994966062047287),(1469,1666398390298886194),(1470,11476099122),(1471,199027308986435),(1472,13724918085474601885748),(1473,129207784562863),(1474,29319698144469983294652438),(1475,8670956117323575574586),(1476,15772123323),(1477,8892357563210970554536),(1478,508965588275159088),(1479,5608458770086332391440),(1480,66194370657973198062354454),(1481,1657386792460615727),(1483,1080981568514555993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c10c82331575 0xfa4230411183a6 0x7ce4608210838f 0x14920b9c48702e5) (w 0x53c457415582aa 0x5de0bb853a8423 0x244a10cc0e70bb5 0x254066423388fa)) (q (w 0x5260678148819b 0x7a11bc2870d1d 0x159c2cb401f8ace 0x9fe046894e84af) (w 0xbbe14a888d016d 0x8ca1d6c3e90d4d 0x89435343af832a 0x20ac1e283488773))) (q (q (w 0x9ce1398ab8878b 0x7ca26ac0830e55 0xba424e452581fe 0x21445b88b2e85d3) (w 0x214459187da893b 0x15ee32f854a8a57 0x118c1f5842d0e11 0x2d1c3c945db88ca)) (q (w 0x105e1bb84168bbf 0x1e82303c50b0781 0x217a307c701045e 0x1b144e94635844a) (w 0x19363ee87bb0fe6 0x1dc232fc1a51135 0x88c40e468f96ee 0x2a4c40e46a78f0a)))) (q (q (q (w 0x1af646188908d5f 0x2b2237ec2231555 0x69449447b7828a 0xade13782b68f73) (w 0x2e2a415c66f0465 0xaec1e341af835e 0x17be2f78462907f 0x3bc192822b0529)) (q (w 0xfee1fd86250c46 0x3b621080ed0849 0xc0c15583c509d5 0x13ac0b984f28607) (w 0x213e56387c482e7 0x2266230897908bd 0xf2c3c0805b0e21 0x32c374483f907e))) (q (q (w 0xa065c8f10e56 0x1ad451d48ad931a 0x22be1ad879c8d6b 0xd0418c829914a5) (w 0x11941ab85008633 0x58410c48c188c2 0x19c1094161849a 0xb7402748c58436)) (q (w 0x136163804c809f 0x1252478c5f903ed 0x7d403c46818d02 0x9b4392407980fa) (w 0x23fe0a2861c83eb 0x146a480c2210e11 0x66c28d469b8d36 0x1f2435787f89207))))) (q (q (q (q (w 0x20c136861c8d5f 0x1fe406b86f69227 0x27dc217856a924f 0x1be22b5c7db10a2) (w 0x16142cf492d845e 0x161610e821f0752 0x136a4a7c05d1399 0x292a18bc317063a)) (q (w 0x229218ec71912d6 0x140c2cd860b03fa 0x136e13781451622 0x25e637c80cf0e15) (w 0x25e406a80c70e55 0x1e6c2348798930f 0x255e4ab8782937f 0x24e24e6c3e910a1))) (q (q (w 0x32a4e9c0bf002e 0xac24eac0c51476 0x2c6a484c90912da 0xd74069496d885a) (w 0x2040dd80b081a7 0x277e594851c8163 0x1f3a4fbc27d0e61 0x11ec3ef8805159e)) (q (w 0xfa41e347cf8902 0x4fc0c9859a8fbf 0x292e13785029483 0x29363c985fb0fe9) (w 0x17c2529c1a512bd 0x74c17d4ab98302 0x103e4bd840e9583 0x1cca4bdc0811699)))) (q (q (q (w 0x144c2c84ac390f6 0x149a563c52710e6 0x66c3674ac98326 0x2b3e5b983ce9597) (w 0x1afc3908a451385 0x1cd427b8b110b22 0xc344e1c93b0b2a 0x17fc57487330692)) (q (w 0x1cca570c34f0146 0x6c187830d1386 0xadc42c49c38032 0xc4e7893514ea) (w 0x2c440c9819b0d7e 0x165439a872f015e 0x242a42cc9c315c2 0x21cc57bc4270842))) (q (q (w 0x240c03a4b1994d2 0x13c458e84f50b9a 0x2c4434c8b19002e 0x1cac4e188590e66) (w 0x216657085950e6a 0x31406a88b912f1 0x109c4aa890a9173 0x2cdc53749c38e56)) (q (w 0x20404a82b70e42 0x3144ee8729017e 0x270c0fb88730b62 0x1cd442c872506b6) (w 0x21ca570c72b0b2a 0x1cd442c872506b6 0x16de2db872b0b2a 0x2c660c9819b00e9)))))) (q (q (q (q (q (w 0x242c1888733015e 0x1c941ad801b0b6e 0x1cac2ca873510b2 0x1ca258ec9c30b6f) (w 0x277439380bf12f6 0x2c7443980c51172 0xd6c2db8ae10e6e 0x1cd439588590e4a)) (q (w 0x37c05f45b78b2a 0x24b452c862890b3 0x16dc39c828f0526 0xa570c28b12f7) (w 0xa3c0c9819b133a 0x7dc4208615018a 0x137a4cec5b70c52 0x4fc27b85170672))) (q (q (w 0x2c6439984ad125e 0x3fc08c89b50e62 0x16dc39c8193031e 0x286c3448b110d32) (w 0x18544bd896710c2 0x24b228bc99d03ee 0x1854062828f14aa 0xc0cd81f70bf6)) (q (w 0x26742db87390a2e 0x24be58c8ae08a2f 0x295228bc517002e 0x314147892d012a) (w 0x66c0fb86e50c2a 0x1c844ce85b70e72 0x55c497497b8a2e 0x145c390897b0006)))) (q (q (q (w 0x24be07989d08a2f 0x4be0ab8095025d 0x31406a84470df1 0x13d434c890292f7) (w 0x98400c84f11622 0xadc057873302ba 0x26760cd851704ce 0x21424bdc97b0e55)) (q (w 0x221a44dc19b1136 0x27cc4248007012a 0x1ac40fb85e703f6 0x8b40ed40079622) (w 0xe7c1a985690972 0x2c4434c86b1000e 0x28e439b860107fe 0x1ce4391871b0e5a))) (q (q (w 0x9e413d819b0b6e 0x267415b89070376 0x23f2003c51704ce 0x16dc39c86c3018a) (w 0x66c15b80070e3e 0x4bc15b40078a2e 0x1cbc28b80070e3a 0x1c943978a7e800f)) (q (w 0x66c43e41db800e 0x1caa1a9c5b70e72 0x272c1cfc72712da 0x16dc39c83530e62) (w 0x1ce21a9c349069e 0xd241a785b7073e 0x1c39281db0e52 0x24fc2568ac2873f))))) (q (q (q (q (w 0x1c741cf82cd0e62 0xd241a6834f06a6 0x16dc39c81db0e52 0x1e00387250a1a) (w 0x149c4948a450e41 0x6c00c8b1914d2 0x28e415b4007800e 0x196457141db84ce)) (q (w 0x1c8416a85271082 0x24844f082b10006 0x26dc00d83090722 0x109c48580970842) (w 0x1c8c38d872d0e5e 0x16dc39c872b003e 0x234c5a442d583b6 0x286c293884109f6))) (q (q (w 0xc39081450b22 0xc4449089e10e66 0x7c0fd872d0036 0x14bc2db87390e56) (w 0xc2604b82d503b6 0x271439383e90fb5 0x1ce439580970612 0x1f6a184c2d50b6e)) (q (w 0x1ce439588410ebe 0x1ca416a81db0b6e 0x103c37c41db8612 0xa142f4806700c2) (w 0x1ce40ed860104ce 0x96c2c542d58b6e 0x253413084f50d7e 0x11dc29c815d09e2)))) (q (q (q (w 0x6ec56a8a4f08ce 0x180439b82d5120e 0x1ce4395801f03b6 0x1cbc00387350b6e) (w 0xb540a9868a85ab 0x282412d8af682a7 0x2c4435f815304ce 0x1cdc2db87390e56)) (q (w 0x270c536415383b6 0x76c39b85b70e72 0x12a0a9c153056e 0x72437c81530032) (w 0x76e2db87390e56 0xb561338261056d 0x654114844f072d 0x24a44208661032e))) (q (q (w 0x242c18687251622 0x248400182d503b6 0x7c0a980190036 0x1ce4391871b0e5a) (w 0x21020a9c72b0b6e 0x76e2db81530c52 0x160c12d869312d1 0x242c0ed8267056e)) (q (w 0x1c920edc72b084e 0xd24160862513de 0x1a241a781931072 0xfd450d88730d86) (w 0xc39987db07e2 0x4fc0ab801b02ba 0x1ce4391871b0e5a 0x54c314871f0e56))))))) (q (q (q (q (q (q (w 0xadc13c81db0b6e 0x99c34580070e6a 0x54c3148841056e 0x6ec53740078b6e) (w 0xadc3048737142a 0x20404a80570e42 0x2fc06087291276 0x2774393871f0c52)) (q (w 0x1c06288b912f6 0x2922003c5b70e56 0x133a09dc4a30276 0x1b3a09ec2f1027a) (w 0x2ce44464153818a 0x5de0bb8a7683b7 0x96e19883d7152d 0xb3426085290695))) (q (q (w 0xff41c7806c8583 0x24641a0406d854e 0x120c1c042d58cc2 0xb34360887685e3) (w 0x1602184c3bf071e 0x2c543f843538af6 0xe5e0e782fa8703 0x2e021cfc471131d)) (q (w 0xc9429884ad8d5a 0x13dc04e84dd0be2 0x7dc2d88967134a 0x12b225cc26f0b5a) (w 0x222c28c44ad864a 0x13742f884b90a62 0x259c4d28937013a 0x16b41d581f70b62)))) (q (q (q (w 0x13dc2c8831b04de 0x12e416f86c88973 0x2bc28c821f0636 0x18544b38937114a) (w 0x9bc2d683ab03ee 0x24a225cc4f70b22 0x1d940c980bf018a 0x21ac3d082490102)) (q (w 0x5660ac81768493 0x8bc06a8acb0ed9 0xeac16f882a82ef 0x217c03d81e902ca) (w 0x119418d88410d9e 0x1ecc3a886bd08c2 0x5dc1fc822f01aa 0x9ec1fd41658e2e))) (q (q (w 0x26c41fb860b15ae 0x1f6c588822707e6 0x1d440cd8acb0dca 0x3543b688050f66) (w 0x59440f8aa90e2e 0x5960b2818682ef 0x162439d835f0f8d 0x1db44b38937084e)) (q (w 0xc6c2fd879e8637 0x1db40b2881b0dca 0x5960bb871701aa 0x2b2c40d8afd030d) (w 0x10b406a876d0442 0x5de0b287170fd2 0x61e3f480d50c79 0x58c3cf85251689))))) (q (q (q (q (w 0x182c56b83fb04d6 0x2c4410d82270bca 0x66c56586e512ce 0x1db440287b30ea2) (w 0x207c1fb83f301aa 0xfe440f8aa907f2 0x59438b81871362 0x188a0b2c1770f0e)) (q (w 0x1f6c428842906ae 0x22444618aeb1566 0x65c11586ce82ef 0x5960b287f6830f) (w 0x594115c0df13b9 0x1cdc06d8a348637 0x594137827d0f3e 0x1bd40cc892886bf))) (q (q (w 0x4941af892887e7 0x2cd437a819907f7 0xc6c1f944cf8eda 0xc6e1af81250eda) (w 0x2dc442085c1009d 0xfce21e889114ae 0x37c47e879f0106 0x1fa41fd81990dea)) (q (w 0xd7c26787370636 0x1db440287b30ea2 0x5960b281250fee 0x4b4170856f11a9) (w 0xd7e06d86ba8637 0xfee403812f02c9 0x81a267c2211081 0x4942934517844a)))) (q (q (q (w 0x1e1a1fdc3fb0f3e 0x21040c98223122a 0x1e7c13781650a4e 0x14c61ad8b708a4b) (w 0x23ca2b7c3ef0eb5 0x18405541eb83d6 0x8e06780228af7 0x2da22c1c01b0699)) (q (w 0x794420458b824a 0x16de19285690b5a 0x21cc42882e10a02 0x271c43d812b0f66) (w 0x49440b8b110d32 0x1cda095c751100a 0x21cc2138b71024e 0x162c3f4812b024a))) (q (q (w 0x5945628b52824f 0x49c554412b824a 0xfe41af8716824f 0x2dc439b8127103e) (w 0x1f1a093c12510a2 0x162e1a7835b0696 0x196431283f10fb5 0x6741b3836301de)) (q (w 0x2c44305831f0d2a 0x17a608c801e8bcb 0x1cdc3cf805715d9 0x88c5028aab040e) (w 0x63c07f85e90f0e 0x5940c988db0b56 0x179437a8b110c16 0x49c1fd8595103e)))))) (q (q (q (q (q (w 0x1d443d98805024a 0x1e7c29284ac8bcb 0x4ac0ac8787043a 0x137c40888170232) (w 0x3fc2df813f092a 0xd240c7818d05e6 0x14542c587c70566 0x179440d835b0a26)) (q (w 0x20143a883fb0326 0x236c4e4812502ca 0x259c4d28b110c16 0x4963fb8127069e) (w 0x2b9c48a81cf035d 0x4ae13a8a6c824f 0x1320acc5510b59 0x1f94092404d854e))) (q (q (w 0x13e40c4824c82cb 0x6260e185f90b62 0xfee214842b0bd9 0x25e216ac2d508bd) (w 0x247a214c0c50d76 0x5fc126442b90fe 0xffa292c1c309f2 0x162e0e182530da6)) (q (w 0x16fe38a805b0f09 0x4922dcc8e30b71 0x276c126454d8a9a 0x119c29a854c8bcb) (w 0x243c230453586ee 0x1cc35f88668c03 0x2c5a039cb1102be 0x16c21446098d42)))) (q (q (q (w 0x1e345c6879c8d17 0x154453046938f36 0x297235ec37f0d5b 0x582218c43109fa) (w 0x58609481c3043a 0x1b064c4802915f1 0x7621c9c3930249 0x73c09241d98a5e)) (q (w 0x7460e88124839f 0x4922afc55f0249 0x152c09245498a92 0x11c623881248a97) (w 0x49223bc52f08ed 0x151409245418a82 0x14fe29f81248a8b 0x4921ccc52f0731))) (q (q (w 0xe44092438f871e 0xe6e297839a8723 0x4920e9c1d30249 0x2714092455d8aba) (w 0x11d629784748d93 0x492369c9e50249 0x284c09246578cae 0x1c5e46c81248deb)) (q (w 0x49234ec69d0249 0x2d409243d187a2 0x1c6e5328124816b 0x2a7a38ec52f157d) (w 0x21bc09247278a5e 0x1cde2978a868e5b 0x4922b2c5650249 0x151c09242cf859e))))) (q (q (q (q (w 0x1d462978ad08a8f 0x4923adca2b0249 0x2c3c092475f94be 0x1e1e54b81248edb) (w 0x4923cfcaf50249 0xbac09247b393d6 0xb96172812485d7 0x492173c2e70249)) (q (w 0xbec09247c79516 0x1be037812485f7 0x4923f2c8750249 0x14bc54742bd857a) (w 0x1fde49981248fd3 0xcd2089c52f0225 0x14bc06643358a5e 0x132629784c8819b))) (q (q (w 0x492402ca390249 0x278409246438c86 0x132e29784ca900f 0x4920f8c52f03e1) (w 0x2aec0924811905a 0x139629784e4902f 0x492035c06b0249 0xe1c092407f80fe)) (q (w 0x4460888124870f 0xea31bc52f0c6d 0x14bc1a1403b8a5e 0x206e48281248687) (w 0x492076c52f01d9 0xe5c09247438e86 0x207e4848124872f 0x1f3a1cfc39f0249)))) (q (q (q (w 0x96c09247cf8a5e 0xd4e1a9812484b7 0x492184c3090249 0x2b04092406d80da) (w 0x14be2978ade9057 0x492093c1270249 0x224c3ce41258b66 0xa7e418829e8b67)) (q (w 0x1fd4362826f0d35 0x20b61f085808d37 0x1cdc1c981b50ec5 0xb8a0dac0951142) (w 0x22cc4d6814d15a6 0xb04189414d82ae 0x26ac24182ad0372 0x6d40978935131a))) (q (q (w 0xa0459a88a1029a 0x2fc13080a9003a 0x9945a58157012a 0x7604a815704c2) (w 0x10cc13a836b04a1 0x6a407e40a98106 0x18c4c3412f835a 0x31406080c50d76)) (q (w 0x55e47884f8829b 0x81a0d6cb431395 0x30c02b81b591e2 0x3fc3678193139e) (w 0x18c0ab874484a3 0x94406280c10d76 0x2fa0abc0ff003a 0x6440c9801702a6)))))))) (q (q (q (q (q (q (q (w 0x1b3a0a9c157031e 0x314293415783c6 0x741108701017e 0x5c0a980c300c6) (w 0x3fc0c781910326 0x1c040e188f10412 0x7403180570442 0xa060e18a1484a3)) (q (w 0x11620a9c25102a5 0x1f0c128c96708d2 0xfa43f542c18f82 0x2a040fb43138fba) (w 0x1c62dc807086d7 0x10ce3fc84cd0e71 0x116628d862d0a31 0x10a2247c365091d))) (q (q (w 0x16e658084cd81aa 0x18b63c9889f0fb5 0x1e743c98a930f19 0x1d1621e812a8e6f) (w 0x21020bac1750505 0x4fc58c428384de 0x212613785270c3a 0x932096c12d10d1)) (q (w 0x2ec1a042498492 0x1c8406787928177 0x1e843c7862c90cf 0x21be21987ea90d7) (w 0x1f7243ac8fb16b1 0x20c3f544d589aa 0x2c10148778e72 0x1a0c4fc400b840a)))) (q (q (q (w 0xdec1d58a6090fb 0x361bf800c86f7 0x1df432c8ad910f9 0x3f243ec7890ee6) (w 0x27f41014135826a 0x25fc1298289027e 0x286c46988db0b56 0x121410548878386)) (q (w 0x43c0c4420b8552 0x9bc58881f70c16 0x1e742298734821f 0x82e241820a8313) (w 0xaa63c98b2d0e6d 0x1ba2445c9a70f75 0x6644af489f971e 0x235611786789173))) (q (q (w 0x1dec37482210cf1 0xaa246cc0390e16 0x18bc3fc42a98bbe 0x8e411a80fc8bbf) (w 0x88c148420b8416 0x23ce1bf83fe846b 0x24163bc8901040d 0x29c2484c4f704a1)) (q (w 0x14ec001491580ae 0x15c53349198ffe 0x24ce0dd815e923f 0x24d624384831301) (w 0x2a74581810706d5 0x3d424284830006 0xdae3bf80f901f6 0x15c02d827f0e1d))))) (q (q (q (q (w 0x59c39788f1040a 0x1fbc2ca88d114f6 0x151c2d0881b0376 0x1dfc07a80fb01f2) (w 0x257e24184890eb6 0x27cc3ed828914d9 0x5742764979884e 0x1a9429c84690ffe)) (q (w 0x1d44243848311b6 0x6ec07a80f901f6 0x280c487897892f7 0x128c10783ff06ee) (w 0x120c0dd897b0ffa 0x202c3a887ef090a 0x3e407a895f0b2a 0xf342d043ff81f6))) (q (q (w 0x84c387805700ca 0x3d44f9821b045e 0x236c47480f901f6 0x243c0ee8a7a921f) (w 0x202c07c80f501f6 0xacc250801e83bb 0x1fbc242848303ba 0x257c2ca83ff1016)) (q (w 0x27cc00e8a7a83bb 0x257c07c80fb01ea 0x3d407d88d11016 0x1efa1ffc0f903ba) (w 0x24d452082f30176 0x218c3ff84ed02e6 0x81c02b83dd0566 0x16ac46483e114f6)))) (q (q (q (w 0x236c4b389f3020e 0xffc0018a9d1606 0x1214241880b11a2 0x257c0ee877f090e) (w 0x165407d80f901ea 0x1c3c4f8872e8177 0xfe453d827d03bb 0x3ec07a89f314da)) (q (w 0x202c3f7842d01f2 0xffe05d87e10b2a 0x180249ac48b003d 0x99c1448907041e) (w 0x128c5888a6d0cc2 0x23441cc89350ffa 0xabc24185951016 0x3e407d80f5090a))) (q (q (w 0xffc3f787e1085a 0x741b543998176 0x2d40dd85951016 0x2ec1cc881b0eb6) (w 0x2d615784890906 0x2d43cb89990be1 0x206c0dd81d50bd2 0x202c05a87ef01f6)) (q (w 0x7c3bf40bb8b2a 0x109c245858b055f 0x9bc22587e114da 0x70c157436b8fde) (w 0x13b43ff84690a72 0x236c352836b027e 0x121c24180bb0ea2 0x3d405a87970fde)))))) (q (q (q (q (q (w 0x202c24580fb01f2 0xddc21140bb8b2a 0x109c5308b5f0fc2 0x1d4453684690896) (w 0x23fc0dd80810a92 0xf043ff8503028a 0x122424180bb0006 0x1e5c13787ef090e)) (q (w 0x3ec07c80f5016a 0x29e205dc5951016 0x29b40df83f107ea 0x65c0ca8549121e) (w 0x120c281859b0376 0x1eac3a484790912 0x1ffc0a2826f0fde 0x121c00183c1153a))) (q (q (w 0x202c07a80b50f2e 0xacc25180ff0b2a 0x121405d87fd0942 0x75440d42af8906) (w 0x2344087836b81f6 0x1ff415788b50efe 0x121424185950176 0x3e407a80b50f2e)) (q (w 0x213438740b581f6 0x70c04080d50efe 0x140c47f89290e5e 0x2ee00187ef1402) (w 0x3140678a3b0e5d 0x25442dc410f8fde 0x52456380810e5e 0x1d2423c842d00e6)))) (q (q (q (w 0x1e5c13787ef0f56 0x200c07d80f501f2 0x35445d4149816a 0x1dfa157c7ef018a) (w 0x764109870f0442 0x107c2c083d3080a 0x2b1c55584270436 0x1fbc2428489055e)) (q (w 0x1e5c588860b01f6 0xabe05a85971006 0x217438780d51091 0x22fc0af877f0376) (w 0x1fbc2cb82af0102 0x2d4401879704de 0x14020a4c1490fc2 0x11e427b85b71466))) (q (q (w 0x68c3f787ab0e92 0x1efa157c0b51006 0x1ffc43881730db6 0x2abc21687e1055e) (w 0x1fbc1568483158e 0x200c448863f0f2e 0xab607d80f5016a 0x1f84216869700e5)) (q (w 0x1c3c062826f09ce 0xab4067872f01aa 0x182c34c81490b42 0x1fbc58187971622) (w 0x1ce07d80f901ea 0x11920a4c3850be1 0x43c247821b105a 0x3fc0e184b90406))))) (q (q (q (q (w 0x120c45a84a30efe 0x1d2424284790912 0x224446180730f56 0x155421a81591016) (w 0x1f840fb85f90b5a 0xafc3ff8255085a 0x2d4401879704de 0x66c05d40738fde)) (q (w 0xafc3ff80730006 0x1e5c13780b51006 0x2c0c54c82ac80e7 0x6ec2818003116a) (w 0x151c1b5881b0b42 0x182c34c87e10e5e 0x954588842d087a 0x1fbc24284890906))) (q (q (w 0x3d413780b51006 0x1cc3cb80f901f6 0x206c0dd81488177 0x120c03980bb0ffe) (w 0x1ce3cb80f9016a 0x1fbc06a80cf03b9 0x10140f840bb80e6 0x1a7a0a4c0650476)) (q (w 0x1ca0acc42d09ee 0x95c40541dd803a 0x12243ed83e10b02 0x2b2c10d87ef090a) (w 0x200c0ee80030176 0xd940964257816a 0x11e42c489030a32 0x66c3f787ab0e92)))) (q (q (q (w 0x1a6405d8acb0dca 0x200c0ee80031622 0x214205dc257016a 0x794247832516de) (w 0x1d2423c88411252 0x2ec2d088030f56 0x3e407a8439086a 0x43c05a87ef01f6)) (q (w 0x120c29d87ff0b5a 0x1cc05a8803090e 0x2ee3f7842d0fc2 0xc37280c50085) (w 0x1cc05a88030176 0x10f4397842d0fc2 0x6c48b40438fde 0x1f84021826711c2))) (q (q (w 0x1cc3f78427085a 0x95437289188087 0x120c39780cf04fa 0x2d440187ef090e) (w 0x21ca05dc04300e6 0x28dc37680d706d2 0x200c03980430176 0xe6a021c7ef016a)) (q (w 0x1ce19b806b0992 0x10c02688810211 0xd0c4ff8308809b 0x2b2c3ce40b58916) (w 0x3d610782fa8177 0x3e6374877708c5 0xe6a07dc5830321 0xacc56741098a0a))))))) (q (q (q (q (q (q (w 0x1a41eb8626821f 0x63c08c8a2c825b 0x19d41ca41dd831a 0xdd449241e58086) (w 0x7740f282a70556 0x95e033876b017e 0xab6107849f0a91 0x24dc46185db0b25)) (q (w 0x1f9a157c6110c26 0x2c244728b970312 0x12ac15781898526 0xadc4c3834f0946) (w 0x1e4c472869a855f 0x62430988c30bb6 0xabc24c807f0436 0x220c15b8597055a))) (q (q (w 0xc1a28377069a 0xecc0338073069e 0xe4412b8061130e 0x1fe0218b3510fe) (w 0x230c20a85db0fb9 0x6243058613119a 0x261c1a782b71276 0xd141bb807f05e6)) (q (w 0x2cd403380730006 0x21fc1c8825700c2 0xec403381090086 0x1cb203fc04310fe) (w 0x20f41878aa50736 0x10c1b6806700fe 0x19b430a818880ff 0x5143314109930e)))) (q (q (q (w 0x176c42a87f311ca 0xe6c03782b70212 0x25c5118019002e 0x2cd44c3807f0102) (w 0xc1a2806106ee 0x19c039834f04ae 0xe5404b81e480ff 0x1fe033807f1282)) (q (w 0x42623288f70791 0xddc02b810f0695 0x265203fc07f068a 0xd3c23281898b2a) (w 0x6241e4425781ae 0x230c12b834b0566 0xddc305861311d6 0x541da88de855b))) (q (q (w 0xd241ca8843017e 0xf2a157ca2f0bfe 0x23ac1bb85951316 0x99c15782570cc2) (w 0x35c0cc82ad0526 0x227c5c2402f805e 0xddc1a783730072 0x24ec54d877684af)) (q (w 0xf24475866108c2 0xacc06285951316 0x28bc2ff834b017e 0x1841bb805704ae) (w 0x1f1a12bc07f068a 0xc3423980250736 0xab63b5834d0be6 0xab415981890211))))) (q (q (q (q (w 0xa9c492834f0a52 0x8440ee80fd03ca 0xc2b18ae50ed6 0xddc02b80d7005e) (w 0x19c03f834500c2 0x2b3a017c04304ae 0xacc1a2837700ae 0x194c30a8aaa8213)) (q (w 0x262c3fc83cb045e 0x42431380c50b2a 0xbc38580730f26 0x184033834500fe) (w 0x1a2017c37700ae 0xbba039c02f0786 0x68450b407f8516 0x210450a82470aa6))) (q (q (w 0x19e45af8a6102ae 0x1c2c11087ed1262 0x4263fc877b0fe6 0x165408481530661) (w 0xe3c1b984770dd2 0x1fc3fa804d0696 0xd41eb830f0036 0x1dec385822100e6)) (q (w 0xbcc017837700ae 0x1ce0178068809b 0x21e421780b310d9 0xa44232846304ce) (w 0x54588860b0cc2 0xed41d8838d0032 0xd2c021834f067a 0x1342ca807307ae)))) (q (q (q (w 0x1cc2ca81e280e7 0x27ec4824073805e 0x1c4203fc37700ae 0x1fc08389f5095e) (w 0x1fc4fd877880ff 0x182c46d85ab06ee 0x1fe01788ad1622 0xbb40d68375017d)) (q (w 0x81a084c4c1152a 0x2cc4b584270bde 0x90402a89a90b52 0x24bc0dc80e3007a) (w 0xd3c0d689ab017e 0x16a44b04153871e 0x270458881310c16 0x10ac0a980030236))) (q (q (w 0x11dc29f838f0612 0x247405a80ff0212 0xbc02b807f0916 0x5400d804307a6) (w 0xc341878019060a 0x1a4039804d05e6 0x21bc3d0404d805e 0x1054050841a80e7)) (q (w 0x22440cc865d1252 0x1fe3ee86e90e56 0xacc1a5893b16d5 0x63203fcacf00fe) (w 0xacc001834b1522 0x36c1bb8acf00fe 0xbcc02b80bf01be 0x6c00c8395006a)))))) (q (q (q (q (q (w 0xd34186804d00c6 0xf5c5678034809b 0xddc02b804d0566 0x314017812c809b) (w 0x314313402f809a 0xd41bb8057021e 0xbe026802f00c6 0xac2026c6c10b35)) (q (w 0x10c201407f8086 0x2d602186f48143 0x2a8a07ec04301f9 0x10c22141098086) (w 0x4b602184088237 0x29d20a9c043065d 0x10c19441578086 0x63602182e68313))) (q (q (w 0x6ca0d0c0430a11 0x10c32141b38086 0x796021823c83bb 0x28320b7c04302dd) (w 0x10c1e242118086 0x6be02181ae847b 0x20f2123c0430591 0x10c18142578086)) (q (w 0xab6021881e8517 0x174a157c0430ec5 0x10c09342b18086 0x4be021812e824f) (w 0x145a021c0430269 0xeac2e8413580b6 0x16b412a88411252 0xa6c14e88d6857f)))) (q (q (q (w 0xc0a28b5e8593 0xb9e3c5829d0532 0xa7414c876516bd 0xefc0178b1285db) (w 0xc0e2ca87b485df 0x18fc1a080310d86 0x1b8414c82971122 0xc617681930362)) (q (w 0x88c3618915040d 0x6040c285950f6a 0xa640fb8b5f0bf2 0x1e8c0188003053a) (w 0x20bc3ef87a48063 0x29ac2fc88a301fe 0xa6c14b889103ee 0x16543da87a90303))) (q (q (w 0xbb60dd8031098a 0xa3a0d7c1af11dd 0x6040bf84ab0c32 0x1ea44518b7f0446) (w 0x1ac42fc86890f6a 0x286c5af85950c16 0xa7414c8b1103ee 0x606001803109a2)) (q (w 0x602147c2ef0f49 0x74417680fd035e 0x42417741818376 0xbb64fd87a8835f) (w 0x4fc33d83098f4e 0xa6c14e829916be 0xfa414741818302 0x2534358857507c2))))) (q (q (q (q (w 0x1ea411185510592 0x60401885950f6a 0x114c1f483028303 0x25c39187a90f4e) (w 0x30438180c501b6 0xa6c02b805b0186 0x1e9a147c1810f16 0xa64040841b012e)) (q (w 0x19ac39142c98536 0x16543da80db0446 0x1a405f80c50f16 0x185448d82c90186) (w 0xa3c34886530c96 0xa3e1e1818103f6 0xe4417895b0e05 0x6c4294805700c6))) (q (q (w 0x6b40a9834b0326 0xb9c14787a5059a 0x265a018c0310302 0x1d0a0c0c29b053a) (w 0x12dc2a3807f077a 0x15220d6c4710e2e 0x12ac2a7881112e6 0x17e435885770aea)) (q (w 0xfa41e3865311d6 0x16543da87a90446 0x1ebc238829b052e 0xc220d8c7a50062) (w 0xa6c14c81b1035a 0x1ed2018c0310f5e 0xa7401885950d5a 0xa7435640318536)))) (q (q (q (w 0x27ec3d341ad8536 0xa6403187b30363 0xfe438183e10536 0xa3e2ca87b50f52) (w 0xb2614d82990775 0xb540d9835d0dc1 0x138c3d188b30a5a 0x26f417286d309d2)) (q (w 0x46c22082eb0d92 0xa5c4b18093084e 0x1c0a049c3930532 0x210406a808d12a2) (w 0x1e9c049878b04de 0x1c8c14d829913f6 0x1ea42ca828f02ce 0x1b4c34e8a028127))) (q (q (w 0x11cc4fd87a70726 0x165414d82990126 0xfa45ba40938f52 0x88c0d680930f4a) (w 0xa5c2ca87b50f52 0x2612018c0310536 0x259a049c29d052e 0xa7414c811b9432)) (q (w 0x95a0b3c0310f62 0x20943d387a30132 0x232432e87a90592 0xa6414b89671122) (w 0x59c3d780310f62 0x6b60b185d882cf 0x20920d9c47109b1 0x4fc169425796ce))))))))) (q (q (q (q (q (q (q (q (w 0xb2641287a8851f 0xa6414b89671192 0x602169c0310f62 0x6060b3878b16b6) (w 0x6c216ac4710561 0x24c3d684710562 0xa6c14c88db1392 0x60416987a30eb2)) (q (w 0x24e0b382e70f5e 0x59e14d82970fbd 0x422049c0930f51 0x6c617782cd1052) (w 0x4fc5af89bb0f5d 0x7ec14e8299131a 0x282c3d742d38126 0x46e08d87ae85cb))) (q (q (w 0x24a184cb5b0a79 0xb4c0c084711706 0x24c16487a28127 0xc43d88299052e) (w 0xa6408d88910c7e 0xc601887b1053a 0x24e14d829716e9 0x46e14c829704ad)) (q (w 0x45c07e82bd0f5d 0x73c10b830d1416 0x1ed43818aad0476 0x15c1e3816707d6) (w 0x236c56789a511d2 0xa7414c829712ce 0xc43b987a90536 0x85c11d87028303)))) (q (q (q (w 0xf1c3da80ff07d6 0x23a402b8a83092e 0x259c46d8acf10c2 0x46c3d181810f5a) (w 0x1dcc14d829d052e 0x1ec43d287a90062 0x60618881728237 0xe4c32b84711512)) (q (w 0xdba12bc0310ee6 0xc43b982c98726 0xb92169c3370236 0x46c14e82d304ae) (w 0x1ea441286390d12 0x95e14b87b10532 0x209431c868905c9 0x1ec414b82990f52))) (q (q (w 0xc4403742d3853a 0x2a0c3d682d30f3e 0x18ec4e482570f6a 0xa7414c8297104a) (w 0x95e08d87b10f52 0x1e8c18680970d91 0x1fda08dc11b04ae 0xc43b9825780ce)) (q (w 0x30c2f48ab485a7 0x1ea417385950f6a 0x1ebc08d80310ee6 0xb9404c811085cb) (w 0x24a04cc0310ee6 0x264030870307d6 0x1e9401887730f52 0x9fa04cca8d05a6))))) (q (q (q (q (w 0x1c8c38182e580c2 0xc43b980cf01aa 0x59c47b81c685cf 0x26421382e70606) (w 0xb4c3d2811b0f52 0xa6c14c82ec8133 0x228204cc0990f4e 0x46e01887730112)) (q (w 0x1c0c53583eb078d 0xa5c35d80db1122 0x1ea408d87a50536 0xa6c14e83088237) (w 0x2ab404cc1bb0132 0xfac3da870300c2 0xc43b9809307d2 0x54e03381528127))) (q (q (w 0x84c10d827d1081 0x24c3d280670132 0x1dcc08d8723019e 0x2d2018c7a90062) (w 0x280a049c2a7072a 0x73420940998892 0x1c2c02d8a14816b 0x35c28783008237)) (q (w 0x6540ef85a682cf 0x5dc50a8841030e 0xc406a822112ee 0xa662388564852f) (w 0x1e72063c0c70cd5 0xa6e3c2881d0dfa 0xa76238898f0185 0x182c58486a71081)))) (q (q (q (w 0xac2cc42d39622 0x142cc42e78062 0x27d435382070082 0x16ac30181df0752) (w 0x1b0c40082d311b6 0x1d3c40e878502fa 0x61c2d340058062 0x1d3c400803102ee)) (q (w 0x5de3fa8ab10e2a 0x1e142df80710409 0x1e7404588f3102e 0x77c0f381e90e6a) (w 0x5dc113827704d2 0x1c543eb8b2504f6 0xb642b8407184ce 0x152a045c4b30922))) (q (q (w 0x115c1a0417786ee 0x36c16141df882a 0x6ec2a7854883cf 0x3ac4ae874a83d3) (w 0xe043e9427781ca 0x14ac1ae889e85a7 0x27343e442ed893a 0x10f413a88b68607)) (q (w 0xc2601886b684eb 0x57403784710149 0x2962d9884080df 0x1eca0aec17d13ad) (w 0x4a40224329880a 0x18542d882930522 0xcbe34284ba808b 0xcf63fa8b971131)))))) (q (q (q (q (q (w 0x32644780c908c1 0x3221a0c6cd02bd 0x4d2064c7f5172e 0xc41f24343820e) (w 0x60188000868b 0x16921b4c0310b45 0xc4312436b8062 0xdbe01885ec86db)) (q (w 0x16621bac0310c45 0xc42ce43858062 0xa8601882a08733 0x25c21cdc0310d55) (w 0xc402943ab8062 0xec6018866e80a7 0x14021d9c0310cb1 0xc44ed43b58062))) (q (q (w 0xefe01887d08777 0x2aca11bc031046d 0xc45b743c58062 0x13e018804e8793) (w 0x12e21e9c0311181 0xc418d43e58062 0xfc601883f28637 0x17921f9c03110d1)) (q (w 0xc41fd43ff8062 0xabe04a82ae8063 0x1e1400189f50369 0x100e04d818c87f7) (w 0xef407882410b01 0xfec08481dd1462 0x2b411081c9103a 0x2384459871504ce)))) (q (q (q (w 0x7403180bf0cf6 0x15c17583230fea 0xe4c20f84270806 0x26c3cf88070f0a) (w 0x9064a580028393 0x1fd450789f11561 0x27ec26982a0877b 0x159c31e82e1085a)) (q (w 0x119c1458815000a 0x27244fa8497092a 0x286c46d800311f2 0x203c03f8677062a) (w 0xcdc17782c700d6 0x1fd40e487e71002 0x2da2002c2b3077a 0x1f9c31e81df0676))) (q (q (w 0x18fc3e283bd0fea 0x140e488910cba 0xf6c1598377071e 0x18f43f3400587ba) (w 0xef43fa81c903bf 0x19da002c00507c2 0x2562145c33700d6 0x6ec1ec854d0566)) (q (w 0x272438a8209080a 0x236c11086a70b56 0xa2c00183fb13ea 0x140178057101e) (w 0xa2e19b806b0f0a 0x2072163c0630009 0x153c41786350afa 0x6ec103854b01fe))))) (q (q (q (q (w 0xf8446d8a150b56 0xb1c38a822105de 0x1e14002802f00ae 0xa2e145833700d6) (w 0x1fd414b80630e29 0x7243f3874f1002 0xc3c2800500ae 0x19c14587c5003a)) (q (w 0x11f418d4005800a 0x3360668804803b 0x55a0e4c1990a4d 0x132c0dc4157861a) (w 0x55e04b81568373 0x2062145c43d1069 0xb1e3c1879b0dfa 0x812186c393083d))) (q (q (w 0x81611185750a66 0x118218acb730795 0x23ac46183cb13ce 0x1e1a18dc60b0c26) (w 0x2b4c0b9433b88e2 0x9f41f88928871f 0xfc60ad875c877b 0xc4404b817b1219)) (q (w 0x229a0bdca8d07e2 0xa545b281e105c2 0xfee30586610526 0x1c020f5c1eb0155) (w 0xee63d08add0772 0xfea201c2330ae5 0x5ae28e851b02d6 0x14e41c284810b3d)))) (q (q (q (w 0x102607381c30282 0x93c30e81410775 0x81a127c1f70b62 0x178c10343bb86e2) (w 0x105602b82068827 0xf7a165c2cb00fd 0x5ba01dc3dd0076 0x4de0c78191026e)) (q (w 0x14820c7c9390005 0xa021efc26f0336 0x208a140c8bf0512 0x8840da441b8aa2) (w 0x5040fe824c836b 0xa24173859f0b0a 0x7f62f3821f043a 0x1dbc0678b350e65))) (q (q (w 0x6ae0d58002883f 0xa211c2bb05a5 0x9bc2674115822a 0x8240dd85348857) (w 0x1faa221c1070d46 0x9bc36344538cd2 0x11e6135829288d3 0x1f6c42f85871081)) (q (w 0x8141e54483845e 0x81641d85ab11d2 0x81a242c26f1599 0x185c018448781fe) (w 0x29ac22882d7001a 0x3644887db10a2 0xa018c2150005 0x19041b74215936a))))))) (q (q (q (q (q (q (w 0x43421a83570402 0x1f6c42888e91192 0x1fc2086c8db12ce 0x7ac09b42d78122) (w 0x1e42055c1190156 0x58209bc1c306fe 0x8142294161850e 0x2d0431e41eb91d2)) (q (w 0x58455542058f22 0x234c588860b0a4e 0xdbe2fd82879436 0x2112228cb410e6d) (w 0x9bc15f445386fe 0x1fb43fa87f3057f 0x8ec2bd44898e8e 0x1e0c15f8784891f))) (q (q (w 0x125e3be873d0ee2 0x1f221f2c4ad07c9 0x2a250c6b3038e 0x654022400b89ae) (w 0x11bc1b586728947 0x12ce41b880886d7 0x2102063c22f018d 0x12e6093821b056e)) (q (w 0x25fa201c27b0805 0x1b1a260c78904de 0x1fac3848879045e 0x1f2437e87748993) (w 0x1a3c4f944cb8f1a 0x113437444d38f42 0xe5c15e838e889b 0xab41778471061e)))) (q (q (q (w 0xaf62388a4f144e 0x2d721c7c5831241 0xe3a26bc7931682 0xbbc5a0438f859a) (w 0xbbc01a44e387c2 0x14061f083e909db 0x1e84347840d0f25 0xa282c4e3081b)) (q (w 0xfec28e40ab8156 0x138c31e43fb86b6 0x11f423f851889c7 0x1416282879c8a13) (w 0xd461a8843908c5 0x169c1e2c3c507a5 0x29b2113c351044e 0x143e39082b7087a))) (q (q (w 0x100a28bc6c30f41 0x210435883f504f2 0x1a3c39f8b1109a6 0x1e4c28b87a10aa2) (w 0x1a641fd43f58ee2 0x100e305847907f7 0xcea23cc5fb0f89 0x88c42045178722)) (q (w 0x14b65a084d28a33 0x12860e384a11039 0xf4a299c3d70e4d 0xd6c44d43d38792) (w 0x14d63c687930f3a 0x14ee23e847f148d 0x169a29fc97510f9 0xa139c39b04e6))))) (q (q (q (q (w 0x8cc03d4547904e 0x3945a2874e8a9b 0x149c13784a28aa7 0x1e744008a730acb) (w 0x10bc365457183ee 0x59e0d281668af7 0x137207dc0fb0005 0x16320a1c14309f6)) (q (w 0xa5223fc48108fe 0x2da43c8457d8346 0x1626457878c8b07 0x233a2bec21f0af9) (w 0x21ec2d68aab0956 0x16242c1458b84de 0x108631084208b27 0x772254c5330951))) (q (q (w 0x77615282a70802 0x11c454487c70301 0x44e11c81128303 0x2c4434c816b1251) (w 0x3ac081874c82d7 0x2d7449e42a781ce 0xe34165440188ca 0x1ea165c3db07ba)) (q (w 0xb2a17ec0ff05fa 0x102c15640a18142 0xe3620f87f2855b 0x11c428b84b700fd) (w 0x1e1457d810287bb 0x124a081c9570f06 0xa82205c47d08f6 0x3ac1b5441f86c2)))) (q (q (q (w 0x6fc138850286d7 0xb41cc85b484e3 0x1e4c2718790805b 0xd3c50e85d68733) (w 0x27ea232c7910b06 0x12344fa449386fe 0x135c3c844e39312 0x1b7c246879c89af)) (q (w 0x14ec18c448d8f22 0xf8c1ad86b30576 0x2b7439b431987ce 0x25c18880ec8a2f) (w 0x17c2218ace8a67 0xaec351894f06d6 0x7dc2fc84d1020e 0x18b21b5c8db1392))) (q (q (w 0x11b45af459995ba 0xecc19c82bb0ce2 0x27341f481c7021a 0xce644888c3089e) (w 0x20ca086c63d0219 0x14f22cec3e105de 0xbb444545a188d6 0x34c39242ed8a56)) (q (w 0x34e37c86d7167a 0x14ae318883f0e09 0x1c843c6835d16e1 0x10f453e45a38dbe) (w 0x16744ca40d381a6 0x9e01386f68b3b 0xd144f981ff0cd1 0x10c4479846b0ce2)))))) (q (q (q (q (q (w 0x1e843c885510d7a 0x7fe4488a6b0f3a 0xa0adc15b0005 0x644001415182a2) (w 0x46608c80028323 0xa0d4c1a90005 0x2494001414f829e 0x10c63468002868b)) (q (w 0x1c722d2c17d1539 0x5f419845a982fa 0x16b60be8a948663 0xa09cc1390005) (w 0x22d400145b39242 0x16e657780028b6b 0xa2e8c93f0005 0x2b9400145238a46))) (q (q (w 0xb8e17180028ba7 0xa08ec17d0239 0x5f40db45d79706 0x17663ec8002836f) (w 0xa108c2110005 0x158c00145e395ce 0x860be80208ac7 0xa0bec17d04b5)) (q (w 0xabc001425b93a6 0x49e0938002855f 0xa2f2c8870005 0x4bc00140438086) (w 0x17a64778002825f 0xa2f6c9bb0005 0x6e400145ef956a 0x123e24780028373)))) (q (q (q (w 0xa0bdc17b0005 0x12e400143f187e2 0x44e08980028973 0xa2f9c9230005) (w 0xe3c00145ff8da2 0xe3e0a680348007 0x11c2300c9911309 0x13b2301c4671366)) (q (w 0xbf2276c3e107d6 0x102412642fd8566 0x153c0bb83ca8c2f 0x290c2f0805b0376) (w 0x2c4435880350faa 0x5de389889114d6 0x9021e5c697117d 0x17e427c86cf01fe))) (q (q (w 0xd7c4b5424183ee 0x4fc05b45e18482 0x81c02b8766816f 0x17e415b835501fe) (w 0x1b0c0fb88410326 0x11bc4c246198446 0x210459a82b68c43 0x186414186790dbe)) (q (w 0x2cd437746198446 0xa0e11182828c47 0x72c13d81950a41 0x156445182070082) (w 0x27cc42f85f9096a 0x1e6408381f700f6 0x106111873f0f2a 0x17c0e5ca11049d))))) (q (q (q (q (w 0x17e4083820700ae 0x93e290819703ee 0x25b410044b58446 0x20e416d82df0c3e) (w 0x65425a874b0466 0x29ac23e85570ab2 0x1ec4f9885f0a42 0x9bc11183e91122)) (q (w 0x314286804108fb 0x18642f6838f07d2 0xe2a020c1fb0b2e 0x11bc02e83a314c6) (w 0x1a8c1e683c70aea 0x238c4308a6b0d62 0x17b21c5c5f50bee 0x9bc25a83a383f6))) (q (q (w 0x1043c987ed0fe2 0x10630c80c5071e 0x18f439c84e70fd5 0x70c55c43c794ae) (w 0x171c33f84bf08de 0x8742c281950b9e 0x1d4c4208527043e 0x7dc2f3826f1012)) (q (w 0x72a237c8db1392 0x148402b805f032e 0x72e0fb85f9040e 0x72c0fe8aa50f91) (w 0x3140a6838f129e 0x7dc2fc85b108de 0x204c13783a3160e 0x1043d087531012)))) (q (q (q (w 0x13440fd85970a1a 0x7a60f482028083 0x22120fec1610805 0x6b639f8799035a) (w 0x100e240847b0a71 0x6b2237c6970bc9 0x66c372857d043a 0x182c3ca879d0176)) (q (w 0x2ee0fb85e71622 0x1b3c39081a513c5 0x6b6588860b140a 0x236c3528403050d) (w 0x11ee0e184d1050f 0x22fc38a805712c9 0x9bc21582090042 0x70c0fd85fb13ea))) (q (q (w 0x7dc2fc84d10176 0x35c4f144818746 0x11ba25ac79310ce 0x9bc1e5446f818a) (w 0x12041e5c0c5096a 0x19cc1c185a08903 0x12fe2d3859f070a 0xe12143c1c3050d)) (q (w 0x1614104894f00be 0x168604083bc870b 0x203a2c9c5930f25 0xac423385fb0c02) (w 0xe8c05d88db1392 0x18c19445c789a2 0x1f1438a836b006a 0x171c2fd842b101e)))))))) (q (q (q (q (q (q (q (w 0x1041d180bb0902 0xb7411b432989a2 0x2da431e842d074e 0x1d3c40087e70896) (w 0x17ec13785271556 0x171e58886bf0c16 0x171a2f2c0a70b21 0xe8c52680bb0652)) (q (w 0xca654280bb89a2 0x171e05d814d1549 0xb42e780090c41 0xa3444280e70b0a) (w 0x314083894f0396 0x7dc2fc85e7071e 0x13ba004c8db1392 0x13d41798467027e))) (q (q (w 0x1cec04f86a3168a 0x1e643ce878d020e 0x179c58886990f26 0x2724448863f03ee) (w 0x2ec1c785c711b6 0xdac004409f8746 0xe6a004c38f09a2 0x117c27e821d07ce)) (q (w 0x251c216844b1326 0x1f8c3e0835b0e76 0x159c06b8009101e 0x1a64330860b071e) (w 0x2c4435f826f08fe 0x1fc41b587ba8013 0xca42e3809f0012 0xe3c24080410746)))) (q (q (q (w 0x2602085950176 0x10613f8a210b45 0x16ea04fc0df04b5 0x17402f80870002) (w 0xd2000ca1502be 0x2804314408780be 0x1784120887502c2 0x182c2d886a50f9e)) (q (w 0x134458881f711b6 0x24282815703f6 0x2ee004862b03f6 0x145c228865f13d9) (w 0x16243ce87a1081a 0x78c12041618f26 0x1ba40d286ce8397 0x1a12dc8fb0fea))) (q (q (w 0x21cc447844d14a6 0x28f40e54329841a 0x182c2f088750652 0x7ec0b0817b1622) (w 0x7f4120417b8176 0xc0c4e68753103a 0x16c4588848b09a2 0x236c352840303ee)) (q (w 0x7ec05d81610386 0x7ec12d81cb8012 0x1aba0fec0bb041a 0x9040e584570446) (w 0x182c33088750942 0x2ec0fd81611622 0x20411184c08397 0x7f42d88a9b0482))))) (q (q (q (q (w 0x2ec0b0803503ee 0x5ec01a81cb03f6 0x48c072800a8177 0x1b3c27c826b04d2) (w 0x100c0fb85f91082 0x2e0e188db0d4a 0x640ad852f0861 0x58623784b48247)) (q (w 0x2e1c3c840bb8176 0x211c216834f06ba 0x1b7c4108add0772 0x1a3c3d08793166a) (w 0x2a6c0c5417b83f6 0x1e441d2808d0f1a 0xeb4423842d069e 0x1e4c0bd80351682))) (q (q (w 0x5ee0fd868f0f42 0x5ec15b828b0e41 0x1e4c3d0868f0aa2 0x5ee268828703f6) (w 0x19f4065809f130d 0x1e7205dc0bb02f6 0x5ee05d87a11152 0xa6a0c5c5fb1039)) (q (w 0x7ec4548b110c16 0x2ec0bd818b0176 0x2040c2825282f7 0x17e402b84f914ce) (w 0x6160e181f7142a 0x148415b8a3b03fd 0x314004848b09a2 0x1e54111817b071e)))) (q (q (q (w 0x72e05d879d0336 0x17e42d885251149 0x72a0fec26f0c2a 0x5ec05d8223030a) (w 0xda41c1853c8397 0x8242e7810508d6 0x50448f80ef0b3e 0x1a940af824d0102)) (q (w 0x87c10e85f90b62 0x6140fb88db0512 0x1e843a988090386 0x13440bd838f0396) (w 0x3be05d80090916 0x2424581fb07e9 0x72e141817b8a1a 0x18c43b825d0141))) (q (q (w 0x21c20440a1966a 0x19cc01f80a108d6 0x4fc0bf85a70412 0xc740ca8197043a) (w 0x2abc55585f10dee 0x1fe426081d704de 0x1a9420181cb0ea6 0x236c30585f90b62)) (q (w 0x5ec0e18b1103ee 0x2424584d103f6 0x68201fc0ef0176 0x5342964087811a) (w 0x17c08282088143 0x5ee111818481df 0x8740bfc141097d 0x1d4c0c285f1043e)))))) (q (q (q (q (q (w 0x1a94077840302f6 0x13440fb88db0bf2 0x7ec05081c3071e 0xfc05d80090916) (w 0x2860fe81f6807f 0xa7205dc0df00d1 0xcc20bdc47102fa 0x5f602b83cd0566)) (q (w 0x2cfc0ca82690a99 0x2b2c36188410e9e 0xb7c03d41a18446 0x6843fa8b3f139a) (w 0x68611180351596 0x1e320e5c47105c5 0xfa40d0879d03b6 0x75e1118a4d006a))) (q (q (w 0x75c15881a10731 0x72c0bd84710916 0x686004803f03f6 0x72c0d0818b0f41) (w 0x2e420c5c009007e 0x2340d0c0c300ae 0x7fe0ea829883af 0xf7426185a501e6)) (q (w 0x135a104c1cb08e2 0x88c330884104de 0x8240e5817b1622 0x7ec004803f0316) (w 0xf9c1f182368483 0x2da429388410d7e 0x8de1378b110c7a 0x1e843a988090ff2)))) (q (q (q (w 0x82412087eb0bbe 0x72c0bd80350316 0x62e0fd8009007e 0x7dc42f85f903d1) (w 0x3fc255881083d3 0x7a623881e900f6 0x4f440881330b49 0x4c407e413388e2)) (q (w 0x1e603e80790486 0x15c0be85af040d 0x1e60fd80ff00f2 0x1f42bb88ed02f9) (w 0x1e4408813b0956 0x11c406a83e90852 0x7ec099838f018a 0xf7c3fa40798446))) (q (q (w 0xab411180790f26 0xfc0e5818b029a 0x1440ff40798012 0x10a439c85210436) (w 0x66c06a80cf04de 0x1e43d0881d0ff2 0xab40e580c50266 0x7ec004818b029a)) (q (w 0xfa40f44051807e 0x15642b94079871e 0x171430d85c90976 0x6640ca819701b2) (w 0x2c440b285210d62 0xe3c1f783ed04de 0x1d1c3c9850d0916 0x1e43ee81e90fda))))) (q (q (q (q (w 0x8240c581cb0446 0x7ec004803f00a2 0x177c429859080f3 0x14410480790f42) (w 0x2401f847103f6 0x1462678714807f 0x1a9429c813714c1 0x1654303407991b6)) (q (w 0x263c210407d807e 0x1f425b830701b3 0x14f4040894880fb 0x236c35281c304a6) (w 0x160424c83d88263 0x14f410d854f06ee 0x119c0e18af10a72 0x236c35281f70bf2))) (q (q (w 0x4de28583f08267 0x1e342c4819b02d5 0x4cc09dc73f0f3a 0xb2c02b8137149a) (w 0x122c0a681af0212 0x1f4004803f0ace 0x4fc27481308213 0x27540b5413188ce)) (q (w 0x1e342c4819b0456 0x1cfc3ce87930552 0x17c40cb84088267 0x2c443058555155e) (w 0x14e40fb85f901de 0x1a940e1853d0706 0x87c30b413791b6 0x16c40c28289043a)))) (q (q (q (w 0x70c46d86a503ee 0x3bc29e8383026e 0xfc40ab81330386 0x7dc46d85f90d4a) (w 0x1f423385670916 0x4ce01a8009007e 0xfc2ca850b0212 0x14c404387208213)) (q (w 0x4c43ce87930f1a 0x13c40ab8133029a 0x42418382a500fa 0x1f4199895480fb) (w 0xfc2ca8109060e 0x1e4c249879080fb 0x426237847a810f 0x1e42a7864f0b01))) (q (q (w 0x1c04233812d03ca 0xdfc179863109d6 0x4243c98791010e 0x142c03e889114d6) (w 0xfc00481af006a 0x42623d859280f3 0x250a03cc07900fa 0x180c3ee8757166a)) (q (w 0x1a941c780090782 0x12d4285807d11b6 0xd7c15b407980f2 0x88430a87010526) (w 0x12340b381a50cda 0x1e4c3c886df085a 0xa8c23d812d8f3a 0x32a098c07d00f2))))))) (q (q (q (w 0xa8c098803906be 0x2040af403980f2 0x250c13787571536 0xa3c2f840cb8fba) (w 0x236c35280cb0c06 0x42425a81c3071e 0x1f400480790072 0x1e441bc8b688073)) (q (w 0x100c1b787e680f3 0x32e0e188db0d4a 0x9bc39a8b350041 0x32c2fd86450263) (w 0x70c26881f70b62 0x43a03cca4d00f2 0xbcc05e834d00ae 0xdfc5a680870102))) (q (w 0x3143c98791085a 0x39c0bf40bd871e 0xa2410e821f049a 0x1a9407784030142) (w 0x7dc46d85f90b62 0x2f4050c1c3071e 0x2424584d100f2 0xf3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825632284031550256575039469273116),(1,1040449725315604526),(2,1080982120619196528),(3,1277980),(4,129208052826167),(5,34760380715454793553133600),(6,2332729674414680884921992781348896),(7,1121499123834839191),(14,4132543599405718667321),(15,126456119107681),(16,1080943079433035808),(17,53332421509149),(18,1117019163707261025),(19,30511612167709800151641673470340260763679257591842),(22,351299463840661510),(23,14161666199),(24,8523413693231168675886),(26,1753174),(28,72544219984356490380501038),(29,981902929555538035),(30,1490998),(31,136355213951031),(32,542280003749584642441136783392),(33,128105185640494),(34,8782565638935489725668479102959648),(35,132505044304017),(37,12282183833),(38,69520835506133846121111594),(39,3166841946426044148029137236295895989476368410),(40,8855121764100623228960),(41,156547503123621811077211596800599508926496),(53,102816619053134),(54,9187514494833447780466),(55,1080993118688862322),(56,39881180685570283089367971006958133280),(57,104581233963612967367802962),(58,11812552750),(59,990911227651121309),(60,594282251292597654938123165743),(61,66527433523256),(62,8670956105228008448055),(63,14228750536),(67,8043618148895813091386),(69,113652235457531251960594505),(72,463919145969901590),(73,74962071826273027373998194),(76,986404880721215644),(78,1414162722278776874),(79,132501419991086),(80,34760528483063816473927713),(81,15772287183),(82,8855274910680699306016),(83,277331515939561726010775109666),(84,114860719424477891580616733),(85,127005875159086),(87,62129588273200),(88,806229552631603247),(90,4868318108999924337143904681443375),(91,3288711211),(92,10738679831),(93,963870386621178001),(94,8043712763522529574945),(99,1441218405171699737),(100,106394327545145124940087408),(101,594277109557380097237282381856),(102,120409141239991),(104,30789479899153),(105,871584748658485024020568481824),(108,1080993118353580234),(118,986405979695562867),(122,68312352552513622515048562),(124,12987489691780497276944),(125,113812742389806),(126,12081004712),(129,594281949503770031258660683823),(132,4868360202588923095764957554655264),(134,282280555681621783307287576608),(136,842273745968218226),(137,9187316318854703898670),(138,1121523314097201198),(140,127005875298350),(141,5608242591804445614130),(142,126455112851503),(143,11806997156854105505824),(145,1058459722288357422),(146,8671010163818981802098),(147,8892371076209278074926),(149,544998783004925981),(150,72543592795042587267751968),(151,98967925956654),(152,8854941590977597669404),(154,11437526309087280939033),(156,132505043951662),(157,4868288392392064768499037862486048),(161,1630361895557357613),(163,30225285546890752019488808),(164,9187523502030688821363),(165,747805852612901954708832616486),(166,1761313),(167,11611234350),(168,129204227498030),(169,127008023109815),(170,1085496717980688557),(171,1794255),(172,34156102444244244965482528),(173,15771983918),(174,1035928531555762223),(175,32989308665882),(176,837732756300873761),(180,129361814882669232803545114),(181,2434168957718266375670545084858400),(182,53332219920413),(183,98967926169768),(185,1058470170803470504),(186,103916332548273),(187,579420621525262547955529220151),(188,118211393167510),(189,71032915266497704507621423),(192,9187537021628080119922),(195,25841274978329),(196,121510599155912),(198,986406526230118514),(199,132502560841774),(200,11409866798),(208,8080367511959618904096),(211,101167351930931),(212,97318390079534),(213,132503030833198),(214,837731656990654496),(215,1121523315238363340),(216,136904701567183),(217,8855495628301308387442),(218,30239120105494),(219,131953543487535),(220,594267440659900174887608541230),(227,12987052816778924843040),(228,32438747398161),(229,129208119345198),(230,981897974974750798),(231,100617462112370),(232,102816485367922),(233,102816619585650),(235,8080381022758501015584),(236,102266662445171),(237,34155733468823775514845216),(238,9187519000632232583282),(239,8855419001678512980000),(241,136351656902713),(243,7140022261010493788720833726439456),(245,1042420474522404676952757035030),(246,103916131229862),(247,1441214006319906845),(248,616564265231618840321659682931),(249,1121499123901980838),(250,927827290380279867),(251,432),(254,15975398314228970872879),(256,846853145309220565352855535686),(258,74961444560395727544991776),(261,75264155630656302309892268),(262,131955220938833),(264,824257699667869742),(266,15772024878),(268,32040223802814887383883816),(275,58488060295680909584238072413102014489),(277,14698094737),(281,277330306866150144393750085666),(282,1441218405239021600),(283,16617317568851476124234125975243472928),(286,130306356666570),(287,9150404799263056519191),(291,1040451924674601105),(292,6369290704535133238451958136061979),(293,7505387856700126030729720984199195),(295,3245440582458715550251161248784431),(296,517973337956999210),(298,62129588371516),(299,120410953146482),(300,127008761258150),(312,517972784979550255),(313,37363872909213406456434423825222731411863135125538),(314,36574249231377032057978909),(315,1612415116274950179),(319,120407060586646),(320,4243016879569996300310),(321,66524413354016),(331,2028481148238765635688335702958102),(334,129208119640178),(335,111230326025496487155851281),(336,7707612789455434058513330266013768),(339,15704399907),(343,1531950),(344,129207784661199),(346,3579060206902842753046),(347,12483526717),(350,72846451641947425848352882),(351,297140067983796383705297338400),(352,70730646877534465519370282),(353,871584748658485019619367772192),(354,542278793642921171429886263318),(355,96723216208175473514856480),(356,8486488680436113793138),(359,71032952232058840738758770),(360,1035946125889749142),(361,1035945572240769113),(362,1058472920723611762),(363,8485934667854972051478),(370,120408805449881),(371,1751943688910815250),(372,131957033328807),(373,1049459124130234482),(374,529900602249921688371410427936),(375,127008090284239),(376,8523418198480667705551),(381,1017933376915914866),(382,8522940745992001486887),(383,827043686533867342118183862342),(384,12987016787981905428497),(388,247614305093061503704348508178),(390,990912328974418034),(393,1117012560395837527),(394,48384350765078),(395,1630361895557537869),(396,4103816289599820338179000673535831432927764512),(397,794823699591872109683300106262),(398,96723215838844014482128951),(399,175929981050912),(400,277331515939638287204440408098),(401,120410617782426),(402,15089945614031377539106),(403,8855486620552029077654),(405,1080977169931173935),(407,15053047625036465766440),(408,1040455772025569327),(410,8486484176836486152307),(412,20106885895891063999733878431341166624),(413,8671010161618616500338),(414,106394327527096638616862799),(416,6752183903911110189082),(417,93696215596118192817561625),(418,7896143326083057901614),(424,1585320400450592800),(425,616567892599378012461369319538),(426,11812519982),(428,12986944724889504055321),(431,1286297),(438,1824012830304206920),(439,34760786755517787174002720),(440,1035927976296177703),(442,1837523629186318408),(445,517967839459205205),(446,57491443542417847953778846112267059206),(448,1035911484024758359),(450,422000315367260955034548346360129407729698),(451,126037084249175721389563930),(452,113259362123823),(453,28409287425890310251487321304264585782441577734191),(454,15704342561),(455,704545),(456,120410819158130),(457,120410953375858),(459,8338910223695510675570),(462,1080985420496978064),(463,129208119681138),(468,14315123789751940145186),(469,34156176172663297475412002),(471,277330306866150144393750110242),(472,299613227610234533879222730786),(473,1824012831176761416),(474,1837523630058872904),(477,767592344306610830799523930134),(478,3689785682599610654746),(479,15052993577442286829597),(480,15839617250),(482,1010265461218782099026634604569),(483,9150274177280133234720),(484,15052993577442018517068),(485,102262299353121),(486,1540279456911376406),(487,1540278906820018198),(488,1121520566459342962),(489,1010265461218782103424882802720),(490,10469769277),(498,19940732411275648207664597181636444194),(505,30226724577590380878692386),(509,68457675951880885720917213507196567584),(511,6368924221690545846916723656425478),(512,106394327545140722933628960),(513,203417369485362),(517,196819494412326),(519,64683139704580399163506713),(521,1364621477110136854),(522,1396198901371297830),(523,1558361475721682970),(524,12765583798203610259485),(525,1711434386572673083),(526,544757697290793402271590973580),(527,517249138452237740112278799983782725820488),(529,69521130518900802700566599),(532,10200817688),(533,32439284269081),(536,15771942958),(537,104581233684353502224728123),(545,7261870192064704909931283600498710),(547,12282232985),(549,63778184716348),(551,12987052816778052313120),(553,4464630029828477116445),(554,1585320401054203933),(556,61146921975065661993044060364001869858),(558,3579078226248215167005),(559,1585320401323098192),(560,1585320401323098144),(561,1585320401323032608),(562,856720401280441916896867254298),(564,4464630028177330602016),(566,194621209362531),(568,129208120270962),(569,15705358563),(570,15436898419),(571,15705333875),(572,8855364939788736389152),(573,8670487661039921250336),(574,4665350386226594070107875560579119),(575,25502195772),(577,544988887131619353),(578,11806956639300933345312),(579,1396207697464320022),(580,72544182793598880442703904),(582,871582331249702756118868475936),(583,1121523313090437166),(587,594281947880438504288783089696),(590,7895909108658951815200),(593,71946777714159531832676183560560132128),(594,1657439569421631536),(595,4169446096400049102880),(596,571996610391704227035112325235),(598,2434171436923296868801944423374882),(599,11806425144171730042905),(601,206724829847640),(602,12482723873),(603,1085496717980950733),(604,596756921264649077257536913440),(606,13282196222757367775272),(611,85771571142672),(612,614084151551045779337192636448),(613,96723216082074683948253216),(614,10201341985),(615,32989040082969),(617,9150422830153904881722),(618,981870487116668955),(619,106394622693050306305409056),(620,1080993118353580239),(621,481917599413043247),(625,58490900162348604317835842496829382688),(626,1058448728984338547),(627,14698127513),(630,1040445319886348313),(640,1040445321497026649),(641,481918149437308975),(644,202317723639856),(647,6862891423489994793018),(652,66524480462880),(655,14698602679),(656,4026990640),(657,132506923425838),(659,3959816224),(661,56829162284100301369451494536578220087),(664,508960089508675613),(665,129207314858099),(666,72543150073172173854728224),(669,1657386792058101839),(671,34348054017426506419979866338128772192913794408502),(672,134705409581170),(673,134704335896755),(674,124808731189362),(675,1085494516071407662),(676,134155586650226),(677,134154512908402),(681,1360219032015683619),(685,13724918087124272185396),(686,136905641074802),(687,136905640812658),(688,109962371203209),(689,1058459724167700526),(690,1072090532096612891804014297120),(692,1842027227269890082),(693,65894057930196371574030368),(694,118209782194321),(695,12618117929805699014681),(696,594281947880132255112048795680),(699,13872496536165609562167),(701,3579078218551633723421),(702,1441214006856851488),(705,8043618138999738548256),(708,8855364999164914704442),(709,792356888744416792031225405472),(713,8855419053361531928608),(716,614084152805609054171203846176),(717,26391433527334),(718,1117006517242740825),(720,5718941076141293961245),(722,8560329705972183662639),(723,15089887040847405711394),(724,8486340044052465868847),(725,3449143),(726,8523413693780991590447),(728,3547451),(729,127005875322926),(730,1044962122311065646),(731,1012669108237898796818969673760),(732,1040449723772100654),(734,3350811),(735,8855256894083166822423),(736,3514653),(737,3579078221850168655904),(741,14794739135668052885538),(742,129206173704365),(743,3187043),(744,131957167611950),(745,132503433453614),(746,70730204155715732374290479),(747,129207784562734),(748,932333643954790446),(749,106393515591103980252037152),(750,3350827),(753,1040432681274720302),(754,2271892346705413610077013898756130),(755,3547439),(756,11812577326),(757,517972787932512298),(759,11141341230),(760,3959832618),(761,127007217606702),(764,3547447),(765,62126366777376),(766,3350841),(767,126456052318254),(770,70726329902555008782991400),(771,1080993118353457324),(772,114856808354500725153955918),(775,1116994972370288697),(778,3547457),(782,32989308600346),(783,3318099),(785,126454374121488),(791,1117012562409168989),(795,842273197286178931),(798,53332421574688),(799,3514703),(803,1080977169931051089),(804,56826525286097205461726660409856114694),(806,8855491117553982111786),(808,1657386792460754961),(810,842272098311438490),(811,1121511768218574962),(813,1080977167783157777),(814,3514715),(821,1441184320109936669),(828,30789479956497),(829,120409074057386),(832,108205650081569638412247110),(835,2974017),(836,3416427),(837,684594975807381527),(839,1116994974383554617),(841,72544183180948030882267184),(842,1441218403963764753),(848,113260167282749),(850,3449203),(857,12987016787981905813536),(858,8080511660134721077297),(860,871584749101432061770966245408),(861,1310877),(865,66524144861216),(866,131957099700320),(868,986406529451376754),(871,3758489632),(882,62126433886240),(894,1441218405171912736),(899,96723215973965194959642656),(909,8338914727845095194738),(915,837770147146154099),(925,13577312604388260962351),(930,544998783340470301),(938,114856808354507317928738876),(943,842274297670320242),(944,13960339606),(947,1286294),(948,1040455773099507878),(950,1098993770350174322),(955,981863890114289680),(967,963872582959571002),(975,120410953048178),(985,986407080079573106),(987,109411734719758510718410799),(988,62126433763345),(995,1121520564311597170),(997,131951865233469),(998,34155733486838174024327200),(999,1666451723256750181),(1005,53332488683552),(1010,968374537346556018),(1012,9150566931048329642044),(1019,120410952876146),(1026,103366643867762),(1027,842273747041992818),(1032,1058473471284396146),(1035,846779546565034098),(1040,14429692057),(1045,8338910223695779127410),(1048,1117019159009239136),(1052,14905419600110645796898),(1056,4026990624),(1061,1441218405171724313),(1062,100615851294873),(1063,8855473096552094556231),(1064,53332220182560),(1067,11806997156850347401248),(1068,10336018577),(1069,594245071879327059109264850984),(1070,1121514516997619865),(1071,66528238829624),(1072,3481959),(1073,517972787932479526),(1074,3579078226248215167008),(1075,102265050841121),(1077,74961444560395731504414752),(1081,53332488618016),(1083,9150566931048664883227),(1084,9150566928848098377817),(1089,126458200187082),(1092,73752592536779443454320793),(1093,963883580156223566),(1094,1441214006924009504),(1095,8855419025868775497821),(1096,428),(1097,1080949679992578107),(1098,10537336865),(1099,927843787483856943),(1101,4464621025927287398432),(1102,62871522110316104501043340),(1104,14429905050),(1106,175925820325936),(1108,544997681010171936),(1109,1121530463204868153),(1110,126456052400174),(1112,14429937847),(1116,32438747373585),(1118,1630361895557636173),(1119,517946946456313882),(1121,3514721),(1122,118209782366265),(1123,15772115122),(1124,3481935),(1125,121508719730842),(1126,3383643),(1130,544961395582771217),(1132,819738704729604143),(1133,420),(1134,2029358041783033077782),(1136,120409141239978),(1137,3383607),(1138,941366128016760879),(1139,927841588460568623),(1140,3449175),(1144,311),(1146,1117010367546597430),(1148,3416445),(1149,136351656443961),(1150,1532064),(1152,981868287690743863),(1155,12617998514),(1156,517976086736068650),(1157,119857237205085),(1160,14429905056),(1161,50031738830877),(1166,127008023118031),(1171,136349106503713),(1172,4026925088),(1173,3221487645),(1174,702645112874147868),(1175,131953543487632),(1176,1053968764360220768),(1177,98410317701146),(1179,3481969),(1181,14631010397),(1184,131955691233424),(1186,777501306706093033125370069039),(1193,8486484158686758821927),(1194,14765744330),(1203,424),(1204,986400482137440410),(1205,136349642858551),(1206,544988887333396560),(1207,1080992567254687822),(1211,53330005327897),(1214,119861331804371),(1217,1261591),(1218,13208332681418425950255),(1219,10470228001),(1221,136349643120727),(1223,15772434587),(1225,1585320400987529296),(1226,136353804386393),(1229,12550611089),(1231,14698561738),(1232,34154183771167204275593238),(1233,1040455773166624934),(1234,3481963),(1235,7896134288640320413774),(1239,1053925882802675799),(1244,8855364996965891448886),(1247,8634112156672665083962),(1248,131951059410991),(1251,1657386792460615728),(1252,3449191),(1253,127008023109834),(1254,544988887064903712),(1260,1080992019110232231),(1262,1794208),(1263,62129386946608),(1265,102265117949968),(1268,119311374598343),(1274,8855473083357954695207),(1275,126454307012669),(1280,53330273763357),(1281,14765744338),(1283,120409141239986),(1284,1711434386572542012),(1285,1630365194696540234),(1287,131951865233441),(1290,30790016974870),(1291,30225396254380090710122536),(1293,416),(1295,1693419987324829721),(1296,10268885137),(1297,126458200187035),(1298,126458200187040),(1300,12282175633),(1302,126458200187051),(1305,13577312604388663763017),(1310,14429659281),(1311,14698127505),(1313,544983387359035417),(1317,58827831918639),(1318,1080966171593138208),(1319,1085494518957400233),(1320,1053962166686457949),(1323,53332219789341),(1324,12282175521),(1325,9150639005135377129515),(1332,1261601),(1333,3514711),(1334,66528171753532),(1337,8855491099955487432747),(1346,1794081),(1348,1121523315976364201),(1353,508960090113040416),(1357,10537353361),(1360,1121523315238314134),(1362,129208053055695),(1363,1794198),(1365,175925820325920),(1367,175925820260384),(1371,8634098664021563957402),(1374,103371201321300480420937750),(1379,508960090381312032),(1380,11878752288),(1381,62126165450784),(1383,47834259308566),(1387,15200626076826045120544),(1388,1116992770998689846),(1389,544988887333396512),(1390,9150422813660022513722),(1396,13960339627),(1397,12986944727088460570656),(1401,1121521114201645228),(1403,909812896971366493),(1407,6862873409089941487648),(1410,1116978477548707933),(1411,9150620988537844391975),(1413,927827291655610446),(1414,1080949679992873053),(1416,413),(1421,544988887400505424),(1423,129207784521915),(1430,7896044216647773003834),(1432,9150422813659686715424),(1433,1117005966950203439),(1434,1286289),(1437,1860035030454681622),(1438,1116978479696125980),(1440,1117010367815032890),(1442,1360149213027319846),(1447,12765664862997775466522),(1448,12282183766),(1450,1558330689396105298),(1451,12765664863547799822362),(1452,11806753962473153822752),(1454,1585320401255989280),(1455,58830449360938),(1456,2312442300355490579888528234397719),(1457,2312442301262406305528384630046738),(1460,53332421509152),(1461,114905475416096),(1462,1932159145617358880),(1464,53331682918429),(1469,1666398390298886194),(1470,11476099122),(1476,15772123323),(1478,508965588275159088),(1480,66194370657973198062354454),(1481,1657386792460615727),(1483,1080981568514555993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5040cb821d0bc9 0x149c0fe842d0e9e 0x32c2fd8aeb0be2 0x29342c981c308f2) (w 0x2c4433081f709a2 0x40425e40cb80f2 0xdb42ee86830296 0xbd427f83e70792)) (q (w 0x1cec4c9845f13be 0x1624043819b085a 0x1e743c987910f1a 0x5341c787cf0142) (w 0x1a642f386a50196 0x2c440fb88db0cc2 0x122c268803900f2 0x1f401f85670012))) (q (q (w 0x1d201cc03f0b2a 0xe40a8830b0b9a 0x4b40d4807480fb 0x11ec03e803902a2) (w 0x1f40ab807880fb 0x1c8203ec03f0b2a 0x1624298816b0d6a 0x1cfc3ce87930f1a)) (q (w 0xdd416c82fe81df 0x8ac38a410f8c66 0x11ec2fd842b0042 0x122c2b380ef04de) (w 0x3be004803f00fa 0x1f407780cb0211 0x2a1403ec03f0b2a 0x3be0b0807c8197)))) (q (q (q (w 0xfc077859500f1 0x71429e40798196 0x16942de8467010a 0xbd45ab84ab0792) (w 0x10b41bf845f0a3a 0x1624043819b019e 0x1e743c987910f1a 0x197435280a10f9e)) (q (w 0x224446d86610d32 0x13440fd80ef1622 0xe407880090916 0x32c03e838f029a) (w 0xe601f859500f2 0x116203cc4710bad 0xd9434c83e30756 0x18f413c827b043e))) (q (q (w 0x1b945658b691622 0x1cfc3ce87910336 0x2401f85670916 0x1f9c216823680fb) (w 0x9bc2fd847f0e9e 0x293403e8b110d7e 0x136403c817b006a 0xe40fd800908e2)) (q (w 0x2401c81ca80fb 0x8742d383d2810b 0x11fc3a78195032e 0x9bc2fd85271556) (w 0x1afc09d847906a2 0x2934588860b0cc2 0x1f4042817b006a 0xfc01c85670916))))) (q (q (q (q (w 0x181a03ec1fb0012 0x7541ca80f70556 0x362042c33b05f6 0x212043c4710622) (w 0x1f40a6808708e2 0x165401c81fb0012 0x4fc4564009807e 0x1e643cd879d1212)) (q (w 0xa0201cc00903f6 0x30405f808100ae 0x9e450b403f818a 0x8740cf814680fb) (w 0x242403e88411252 0x1e643cd879d0afa 0x24588860b0f2a 0x7ec5be88ac80fb))) (q (q (w 0x22fa03ec07d0386 0x2c4430582350492 0x70c00481f70b62 0x1f401f8038810b) (w 0xd3c1a3878c8073 0x2e4c15982f3067e 0x1e6c3ce89851416 0x2c4434c8799137e)) (q (w 0x286c34488db1392 0x205201fc0390012 0xe4004807d8bf6 0x70c5254087807e) (w 0x41c1c2838e8143 0x1d34406808703fa 0xfc0e184030142 0x179c2fc86a50072)))) (q (q (q (w 0xe600481f711b6 0x25ac136835f0e71 0x122c0058223010a 0xfe51086e88017) (w 0x20404b84650b25 0x1b7c38080df017e 0x1e4c0d686510442 0x224432e8b110d32)) (q (w 0x21e3ce80090f36 0x70c29380b70be1 0x154a050c3cb010e 0x9ec22c40cb81ce) (w 0x22a410e80d989ee 0x1e740cd888d0dca 0xe4245873f0f36 0x28458886990c16))) (q (q (w 0xdbc40a40398012 0x236c35281c30806 0x28401c81c31496 0x55c05e40398012) (w 0x66c01c87930d26 0x2f63ce80090142 0x2401c8a4b0719 0xe605e81c30142)) (q (w 0xbba050c3a70ab5 0x1a6422c40bd85e2 0x1b94588821d04f6 0x39e454819b1596) (w 0x1afc1f982a10fb5 0x2c441b28361043e 0x66c0578acb0dca 0x16b2077c4f71152)))))) (q (q (q (q (q (w 0x6bc17782ab05e2 0x15c24385ee81e3 0x21e25a808681ef 0x31406080f7017d) (w 0x101c1c8888881ef 0x426123855d0882 0x203408582b90929 0x8641ff86050a22)) (q (w 0x67c25682bf086a 0x7dc2d882a7158e 0x11fc29388db1392 0x87c10e86bf04de) (w 0x42e588860b1556 0xb741b183a710b5 0x295c5b8858f033a 0x37c39a8b0d0de6))) (q (q (w 0x1afc0fd85ff06be 0x87c10e852704de 0x1c54588860b1556 0x165c2b3810b0856) (w 0x42e0048039010e 0xf241f383e304e5 0x424087896e825b 0x1ccc38986f110a2)) (q (w 0x10b421c851314a2 0xc9415f843d086a 0xa9c56387b9095a 0x224431f85270ace) (w 0x9bc58886bf08fe 0x55c05487548213 0x1afc1af8735161a 0x19740fb85b11622)))) (q (q (q (w 0x42438a88151122 0x42c1378841043a 0x21c21580390b2e 0x2da43f340a98012) (w 0x28f4031820d0fee 0x3844ee8400821f 0x295c4288735041a 0xd440878035025a)) (q (w 0x205438a80a90f8a 0x87c23f81090e9e 0x210433086bf043a 0x2401c8b110856) (w 0x9bc08585970ace 0x21c01c8489010e 0x2a62cb85670012 0x8438a808110b1))) (q (q (w 0x29cc137842b0c3a 0x2405480870bf6 0x12b40de80008153 0x116c21680af051a) (w 0x33c15384f704aa 0x2c4435f826f08fe 0x1aec5074001871e 0x61c680c50002)) (q (w 0x46c0d28057007d 0x8740de88a5142a 0x1fb43fa86c507ca 0x2c4430580010e8e) (w 0x165c2b3838f071a 0x2a40048039010e 0xe608282068003 0xe201fc2fd0add))))) (q (q (q (q (w 0x17bc061403980be 0xea40e082e6810f 0x2a610e89290a06 0x2d0456e88210a1d) (w 0x7ec3d084d30f26 0x2bc1378084815f 0xf2c0008595010b 0x2bfc2c3885e815f)) (q (w 0x8d415b835f15ba 0x182c0fd87a10d1e 0x1654067c7931622 0x65c5b040e18002) (w 0x1b3c101820704f2 0x17e4588860b0522 0x4b401a410583ee 0x163c3f584390e36))) (q (q (w 0x172c35480a10896 0x27c1e386f7033a 0x1fe418e821d043e 0x1bf42938aab0ea6) (w 0x7ec163826f08fe 0x182c05784730002 0x3840048b110d7e 0x132a057c0010b2a)) (q (w 0x2aac3a980a902ae 0x1afc137847f0dfa 0x24588860b058e 0x42605780e103f6) (w 0x1bf43838b351289 0x182c0fd810904de 0x240fb85b11622 0x42ca80af01c2)))) (q (q (q (w 0x249a070c4b5015f 0x3dc111896b013e 0x7dc07bc5f90002 0x3141274109815e) (w 0x11f4409410b871e 0x136c146810b0fe2 0x384084826f08fe 0x2c4435f80010a1a)) (q (w 0x241c6838f018a 0x2be0008595015e 0x163c3f584e71609 0x38658886bf0896) (w 0x1bdc354819d0b95 0xf1c070809f0142 0x1d4c18e821d043e 0x1bf42938aab0ff2))) (q (q (w 0x1afc305826f08fe 0x33c00580011622 0xbcc5af400b815e 0x173c1b9846d0692) (w 0x1c1c05483a90996 0x9bc2938aab013a 0x21414188090ea6 0x2bc24580cf028a)) (q (w 0x182c16381f70b62 0x7ec00480011622 0x7dc07b800b8016 0x89401f8134810b) (w 0x224453581f70bf2 0x187c16d8200807f 0x2760ca88390466 0x81a050c569065d))))))) (q (q (q (q (q (q (w 0xb7c05081010172 0x27429085871636 0x7dc2fc8411011a 0x15642bb889114d6) (w 0x1ac411185750aae 0xc24016409d9622 0x17c02e83170c92 0x4042d2820708ce)) (q (w 0xebc29080a10242 0x2743c8896d05be 0x15d425585590aae 0x1e3c06b857709a6) (w 0x1cfc3ca879310ce 0x2bc245850d03f6 0x7dc2fc8b110d62 0x286c344889114d6))) (q (q (w 0xe3c0a680c50002 0x2c004838d010a 0xe41ff402d8446 0x6540cb847f0073) (w 0xb40a284db04de 0x17e458886bf0446 0x2141c781f70b62 0xb60058009071a)) (q (w 0xa340ca81970071 0x202452d84db04de 0x17e41c6802d0f42 0xe3c00481f70b62) (w 0x42ca80850016 0x1de42168ac68003 0x43b887850ef6 0x2e000803c8013)))) (q (q (q (w 0x22016c5630155 0x2d3a004c47509b2 0x1a94448865d0496 0xdfc50d868911b6) (w 0xd240c984a48073 0x282c09f82f300ea 0x1e644df84f71212 0x2c4434c879b0f3a)) (q (w 0x2b1a02eca1b0d12 0x187202fc81514a2 0x20415b8929016e 0x21603388a10ece) (w 0x220c00d8ac900e9 0x2c2e8805d010a 0x18f4519841e80bb 0x1e4427b842d16d2))) (q (q (w 0x1e6c3ce87990f26 0x2c4435f86990f2a 0x2762f48210810b 0xf6c4ec85430b01) (w 0x8ec0328405042e 0x5e42ec80e310ba 0x19c45080c10ece 0x1574222841c80cb)) (q (w 0x184107854b01c6 0x5d40978191005e 0x6c00a83050186 0x220c51180bf013a) (w 0x174423987c700ca 0x165c02e800b02ae 0xbe0ad85b2802b 0x2fc57480330371))))) (q (q (q (q (w 0x16cc2f78355029e 0x17600a800b0232 0x17403c8567092d 0x1760008597002a) (w 0x38c02a81750165 0xcc4a0892f073a 0x17cc05f8ae90026 0x123c2f7819106aa)) (q (w 0x165c00a805d0232 0x5340628a24802b 0x2fa02ac0150067 0x15402ec1190bde) (w 0x400a80c5007a 0x1f7401c87f2802b 0x288c01287931262 0xe601a888305e6))) (q (q (w 0x1caa02ac2050f25 0x1963fc87dd08a6 0x2c2b181230185 0xe409c88a080f3) (w 0x2c00a807902ae 0x27201cc0150b2a 0x542e980fd0356 0x1d9c2ec80e280f3)) (q (w 0x19c45087e50182 0x11cc0ab8079072e 0x2c01c80150a46 0xe4016800a8073) (w 0xd542948344805b 0x11dc2da89a304b2 0xe408c8015005a 0x2cec305402d8016)))) (q (q (q (w 0x64c1598995052a 0xd5407d805700c2 0x4640018035010e 0xe401681270436) (w 0x542ca800b002a 0x31402e80388007 0xe0008003007a 0x5655280670b51)) (q (w 0x572016c5fb0f09 0x19c45080398162 0xe601c80c280bb 0x20c011804f08c1) (w 0x9b4500866b085e 0x182c44888c30b82 0x7c3c940239622 0x1ce2027c00b0f42))) (q (q (w 0x1fac04480798046 0x7c01288090ea6 0x8b40ca8320804b 0x2abc18f841b14da) (w 0x1434043c26f1556 0x2763a387f909a2 0xc55788e50145 0x55c0128b110c16)) (q (w 0x92054c00b009e 0x13ec02240af82ae 0xbcc26f85eb04de 0x1fb40a2805d1106) (w 0x1a240fb87f30fe2 0x13c05780011436 0xcc001800b0152 0x1ca2022c1530067)))))) (q (q (q (q (q (w 0x9d456d84c906be 0x11402a803504de 0x2c019850102ae 0x2a606d8446809f) (w 0x1544054840f0e15 0xd4027806504de 0x2c0ab804500aa 0x19632e8168809f)) (q (w 0x184054843310ee 0xdfc13780530b3a 0x1fac3a987f90c5e 0x11401a8055009e) (w 0x1344245833702ae 0xaf2022c0330016 0x2c022803305aa 0x15c3b040458b2e))) (q (q (w 0xd2c01a82b3079a 0x2144535834f123a 0x13e01985011122 0x2a42ce800d16a1) (w 0x1fac01187390112 0x13c3d088090ea6 0xcc245833702ae 0x8bc234400d8016)) (q (w 0x1cac054859d0e16 0x5140ab87dd1226 0x343c987f90fe6 0xcc022848b0006) (w 0x5142b2400d8016 0x1e4c3f687f303ee 0x15940fb40338002 0x13c3d0880914b6)))) (q (q (q (w 0x11400180010066 0x128c336400d801a 0x13e2238986808b 0x31435d8055818a) (w 0x400680af807a 0xf4411e83c0801b 0x159c04240b1861e 0x78406c40b3801a)) (q (w 0xadc59a848c816f 0x19444f140b98562 0x1a6405c879b056e 0x224458889291186) (w 0xc3ce87930336 0x5400140b988ea 0x408140098012 0x2e5c31e40158006))) (q (q (w 0x1840ab85fb0fce 0x293403e805d0072 0x2e400480150006 0x401687708013) (w 0xf6c1fe823c802b 0x2c42a2801709e2 0x19c0ae80c3061e 0x24001800b154a)) (q (w 0x540014017801a 0x240ab80b2802b 0x42b885fb002e 0x2600480170006) (w 0x28c0ab834f0b05 0x27045148b96802f 0x1f9c21685c300a6 0xd3c01a85fb0e9e))))) (q (q (q (q (w 0xc3c05181571396 0x13442458337002e 0x2400a8003149a 0x2a241878172802f) (w 0x5400b84710f8e 0x1232004c009001a 0x1b9415b8b350bf6 0x293444888c302ae)) (q (w 0x244c09840158006 0x543ce87e714e6 0x1654001800902ae 0x40574003801a) (w 0x3e2001c0030013 0xadc0d2856d0a3e 0x7c410d88410d9e 0x2c44428866107c2))) (q (q (w 0x165c089832700ce 0x2c017800b00ce 0x22842d08724801b 0x8343a087bd0ada) (w 0x2c001800d06b6 0x7341728b0a801b 0xd7c1c04015934e 0x2da45b883190e62)) (q (w 0x19844288873002a 0x224431f8b110d32 0x73451f8b0a802f 0xd6c2c4820d158e) (w 0x1214596402d8006 0xb44288017091e 0xd40018b110c16 0x165c268800d0073)))) (q (q (q (w 0x147c19a400d8016 0x2c033800300a7 0x12a42bf83da80bb 0x17408c85b90b6a) (w 0x11dc2cb800b00ce 0x54439405d801a 0x2c016800310a2 0x68c2db401580ba)) (q (w 0xf9c00b8b8d076a 0x9dc54986b30a76 0x1a644e4801506b6 0xc458888db0cc2) (w 0x3423b805d006a 0x14a006c00b0006 0xc03387270232 0x149c0c98214802b))) (q (q (w 0x1845cb809080a7 0x3fc393805d80ae 0x213c029881510c6 0xc3e2879d101e) (w 0x2c0068015006a 0xc42188476801b 0x2c00a800d0232 0x543bd400d8006)) (q (w 0x287c385407d8002 0x20c43748a291316 0x1214051c7f9053e 0x1eec3c980010ef6) (w 0x2c4435886990c16 0xc3fa807d006a 0x14542c540af801a 0x15c04883e10a4e)))))))) (q (q (q (q (q (q (q (w 0x218c24880ff0e4e 0x1e4c3f882bb1262 0x2c4430580030f76 0x43bd88db1392) (w 0x11dc01840918fe6 0xd405780530122 0x1dec3c987f500fa 0x360018001001a)) (q (w 0x2b2c10d811d042d 0xd6c0fa407d80ce 0x13cc52d889b0a6a 0x64044803b093e) (w 0x764079807d012e 0x3fc4508b45027e 0x86c46285e7042e 0xc56586e503ee))) (q (q (w 0x66006800b00ce 0x7d203ec0f30239 0x122c09d83fb0112 0x2d140ec816300fa) (w 0x85c10988a101fe 0x2b2c37280cb0436 0x2c440fb85e70336 0x2c0338003001a)) (q (w 0x1e3200cc0190ace 0x1f6006800308f2 0xf2425885fd0461 0x2a4c4ef835902d6) (w 0x1b940f08ad706b6 0x2c4434c85091596 0x32c03e80918336 0x22440fb88c30bce)))) (q (q (q (w 0x6401a85970ace 0x3200cc00d0002 0x1f600580670b52 0x440b48b6d006d) (w 0x2284449888f0102 0x19c0c989c10ada 0x19741fb837c8023 0x2040b4845d0056)) (q (w 0x22844498735111e 0x1584008832b0ada 0xec17481490e2a 0x1f4550851f0fce) (w 0x1d3c00680670e4e 0xc3e2879d1002 0x4600585970032 0x6fc21d843710b5))) (q (q (w 0x4a419e82b5032a 0x37c02b89290a06 0x30c4498735014a 0xa43798b3513ba) (w 0x1f142998097102a 0xd43ce8b110cc2 0x6400680110006 0x213403880208057)) (q (w 0x8c39a8089166a 0x1f14008802b0fce 0x643a788010f3a 0x2934001800d0016) (w 0xf84428400d801a 0x2c03387b3005a 0x1d9c49d4011801a 0x19c008802d10e6))))) (q (q (q (q (w 0xe4c16840118016 0xddc5aa88a08033 0xe2015c06705a2 0x44005859709a2) (w 0x162c0208700806f 0x214400b835907c2 0x2c44016860b0cc2 0x2c2cb8003006a)) (q (w 0xf842c540398022 0x21402f860b10a2 0x165c2b38b11005a 0xde01c8037001a) (w 0x5c1f0858b1659 0x2c44016860b10a2 0x442cb8003006a 0x5e005803700c2))) (q (q (w 0x10c1a989e90229 0x73c2a2854102de 0x16cc0a78af30bc6 0x464055876906aa) (w 0x440058597002e 0x24200bc00d0006 0x7dc46185e70196 0x1e32016c0011122)) (q (w 0xb400b80030bf6 0x4401a85970ace 0x14c3ce4011802e 0x233401540178022) (w 0xae21684630cc2 0x1cd404080650831 0xac106856d1142 0x643f382f904de)))) (q (q (q (w 0x1a02015c7c500ce 0x2aac1a8823b003a 0x18543308b9707c6 0x7dc588810d10c2) (w 0xd4427805d12ce 0x1e74400880f0056 0x3400087850f8a 0x5c40a80030b2e)) (q (w 0x2adc2f1401d8022 0x53c432820b0fce 0x16cc2f985ef0326 0x19c5cb876906aa) (w 0x7408c80ab091e 0x1e740018597002e 0x5e00080110f0a 0x15ec39a856d0655))) (q (q (w 0x1f9c40a8a7305f2 0x1e140338257053a 0xc3e2879d0002 0x8344e085c2803b) (w 0x5c008879d0006 0xb4432e84168057 0x15b439a808302d2 0x19c3f3842d0056)) (q (w 0xc000878504de 0x19c00c80110f3a 0x443c2800d0006 0x37c06440198002) (w 0x1bcc59a8aa70182 0x17458886610cb6 0x1f144078019006a 0x5c00080110f0a)))))) (q (q (q (q (q (w 0xc19540198006 0x1cd2015c011002e 0x29cc17c857b166a 0x2a9c3f3829d102a) (w 0x1f143ce800d0056 0x6400b80110006 0x60407a81248057 0x11422a402d88e2)) (q (w 0x2004449873502da 0x29cc0308b970f3a 0x6400e802b005a 0x3400087850b2e) (w 0x2cd400b80110006 0xc00880170656 0x1cac063870a8023 0x1ba401a856d147a))) (q (q (w 0x1854358829f0146 0x259c0fb8b11126e 0x1e4c000877b0ff2 0x1fca00bc0030f76) (w 0x1fb43c982bf00a6 0x3400b85670e8e 0x293200bc0110fea 0x137200bc0170022)) (q (w 0x4fc3628aaf0d0e 0x1fcc23385b30326 0x19c092876906aa 0xc3c981190156) (w 0x3400080110ef6 0x360088a4d002e 0x19aa008c0670669 0x1b5c13680830682)))) (q (q (q (w 0xb2401e40178dce 0x12a00cc0030002 0xc44b401d812e 0x4600180108057) (w 0xb6001800111cd 0x20e2004c0090019 0xc7c1378a090766 0x182c35f844f0a4e)) (q (w 0x364488b111186 0x89a01bc5a7077d 0xe62938aab032a 0x3b201dc3510789) (w 0x63c04b80150036 0x9459840418012 0xadc020893b0fd2 0x2404f800b166a))) (q (q (w 0x674053858c8083 0x10fc2a8831f045a 0x2d6437482930256 0x1e4c3a387f90e56) (w 0x182c33086bf0586 0x2428680031622 0x9fc01a8043856e 0x1160058061002a)) (q (w 0xc02183350069 0x2c03080450152 0x1162a8840e8087 0x1e4c3fc870b04de) (w 0x12c0eb82ec8097 0xc00a8035132a 0x14e26880430016 0x1e4c3fc884b0e15))))) (q (q (q (q (w 0x182c33086b900bb 0x196588805f8006 0x104268804300a6 0x1bc41ae89cc8087) (w 0xcd2029c8190f86 0x9c03940718006 0xc4c3a987c91026 0x1f3c02983e907ce)) (q (w 0x23242b58071006a 0x1a94448865d12ce 0x2772013c00311b6 0x26540eb805381c6) (w 0x2c4433082c30152 0x2c00a80350006 0xdec1d8849080e3 0xaec5048143117a))) (q (q (w 0x24c43f9826f063e 0x1d1c3dd87f90fe2 0x5401a80710f26 0x2c4435f860b0016) (w 0xc4b389a510c2 0xadc01387e880e3 0x1c402f80610152 0x10400580431622)) (q (w 0x1dd40068788804f 0x1dc439e877d0ef6 0xe2006c0030002 0x1d4c3e48719030e) (w 0x7400f87a11012 0x2c4430588911186 0x21c3fc40398006 0x2428687930e8e)))) (q (q (q (w 0xe458886bf0c16 0x106013800d09a2 0x22c41c83a106d9 0x149c137858f0a6e) (w 0x138417b82710aa2 0x1fc449887f3028a 0x1fb43a387bb0ff2 0x2c4435f86b10f26)) (q (w 0x1a944b389a510c2 0x1c92021c00311b6 0x10a038c6e31172 0x9c00680410072) (w 0x10601284d68073 0x3444888c30022 0x24c43db87f2801b 0x1e4c3dd87dd013a))) (q (q (w 0x2c4435f860b0012 0x460018967134a 0x10e38288d50dc5 0x9c01c800d0021) (w 0x11dc00a8030801b 0x34001800b005e 0x265452b804a801b 0x7459a80070a3e)) (q (w 0x120c36a40118016 0xd44ca89cd06ba 0x10c069808d1142 0xc5888661003a) (w 0x440018b33005a 0x7243744015801a 0x3400880150f26 0x166406f89108023))))))) (q (q (q (q (q (q (w 0x1c34011401590d6 0xfe443c8b3d0df6 0x543a280068047 0x9e008800b166a) (w 0x20243a980790fd5 0x2cd400a8027005b 0x1fa2013c0110016 0x9c3c9872b04da)) (q (w 0x17a013c011166a 0x2c017c089109a 0xc60088b11004e 0x8c0308029002d) (w 0xac0388b110c16 0xac01680030ad6 0x440068031002f 0x9c1c480270016))) (q (q (w 0x2252006c003001a 0x34008c03d14b2 0x15401e40278002 0x36013800d0002) (w 0x9e3dd8a570e49 0x3600485950019 0x65c0ca8229006d 0x9b450088410fb6)) (q (w 0xb6033818c8057 0x23401681a10069 0x2c44305805d001a 0x2134006802d132a) (w 0x62016c00b011a 0xac4964019801a 0xb1416b80268057 0x15c030801b132a)))) (q (q (q (w 0x64c04b80c300ea 0x2c00c80351252 0xc601682b70006 0xd5c13b802b1609) (w 0x127401384b30fb6 0xc00e89950c1e 0x218458886b1006a 0x9e15b884112ce)) (q (w 0x1cac063801d0e15 0xc401387f90f26 0xb40058b110c16 0x208402f40198032) (w 0x7600c8b351622 0x1ca012c0250029 0xf841ed8377003e 0x197400180250ad6))) (q (q (w 0x231200fc0671122 0x2d6426a826d1266 0x7400f87930e56 0x2c588860b0032) (w 0x198400c8040803b 0x7600e800b1622 0x2c00c8b35005d 0x69c385401f9622)) (q (w 0x9b4063821b02be 0x7c3958b5909aa 0x182c00e87f90f26 0x6600c800b1622) (w 0x151c055806100a5 0xc444b4401d8012 0xb423884b7131e 0x7e0048019001a))))) (q (q (q (q (w 0x15c03089951721 0x7c0198aa7012e 0x95c01a802d003a 0x760058019001a) (w 0x7459a80a900c9 0x3425c401f8016 0x7c00580090032 0x141c1cb80fc804b)) (q (w 0xe7c52783c11142 0x36006800908e2 0x1f6c00a8a290045 0x342ea8017128a) (w 0x24ec00181f70b62 0x740058019003e 0x40084003804a 0xf4062804f0006))) (q (q (w 0x242ca80010006 0x942001c2450003 0x263f987f10d8a 0x2005c1d10001) (w 0x254000400d8136 0x5604780008023 0x200bc2610001 0x97c000401984c6)) (q (w 0x7e1328000803b 0x2011c1d30001 0x23840004025920e 0xae3af8000804f) (w 0x2016c76d0001 0x2c7c000402f8caa 0xce40380008063 0x201bc8c70001)))) (q (q (q (w 0x266c000403980ee 0x10e40b80008083 0x2025c4e50001 0x1ac000404f9712) (w 0x1560f9800080a7 0x2007c00f0001 0x2014000405d8222 0x19631b800080bf)) (q (w 0x2035c1550001 0xabc0004071940e 0x1d6415800080e7 0x203bc8b10001) (w 0x33400040798cf6 0x20e47e800080fb 0x2037c06f0001 0xc5b14001800a))) (q (q (w 0xe0018104800b 0x20043fa83bd0e69 0x24243c040858e9e 0x26e45b48778810f) (w 0x22e4b782c08113 0x1f6a046c27d000d 0x314041408f932a 0x25644a89868123)) (q (w 0x2b3c5c88423134d 0x21c3c24097806a 0x4fc00b40878f06 0x133c382409b84ce) (w 0x138c1b8409d8d42 0xb84050409f92a6 0x1ac411a85730aea 0xf3a051c2230c16)))))) (q (q (q (q (q (w 0x14fc0e340a58886 0xd43bd88f5139a 0x152053cad90f12 0x2da054c239022e) (w 0x2c4456586e50d32 0xa42057c7c30157 0x6540cb82270ad2 0xee30586610076)) (q (w 0x2c6212801b003d 0x4fc0038015002d 0x99c02a80ff168a 0x2b2c37281ef0436) (w 0x2d743f5401780e6 0x3ac5bd40b38ff2 0xf5c19840b781d2 0xd6c38a40b9933e))) (q (q (w 0x224439809d0442 0x2e449d864d10ae 0x11dc032813f0036 0x30c02081f70c2a) (w 0xd40258b3500e6 0x2e60cd892a813b 0x2ee06180bb017d 0x1b9204ec09d0786)) (q (w 0x5ac4b740c184ce 0x1a6419580e50a36 0x2704588859b11b2 0x30c03180c5841a) (w 0x122c2b38065027e 0x31e025809d00e6 0x19340b586a10dc9 0x3b405f832b01b6)))) (q (q (q (w 0x19409f801b018a 0x8344e0848b0ace 0x7dc2f380cb013a 0x276039804b018e) (w 0x2bdc35987cb00a1 0x28f404580870012 0x2cd405d813f0036 0x12c44888c300ca)) (q (w 0x4fc0324009813a 0x244e0809d009a 0x1acc1ea400980e6 0x21446186e50d42) (w 0x54026c93b1122 0x216040800d00a3 0x322004c0730012 0x7b407680ff168a))) (q (q (w 0x74017813f0036 0x30c06f800f003e 0xcaa00ecb35017e 0x230c450801d002e) (w 0x7dc30a85e71122 0x1cc04280730012 0x1f7418086e68013 0xacc08f8acf06fe)) (q (w 0xcc446186151276 0x22440fb89c101b6 0x2ec02b806908ee 0x30c025808302ae) (w 0x2403981b1006a 0x1c540f786f8802f 0x166a00ec8570442 0x7406e89c1013e))))) (q (q (q (q (w 0x55c09f8063010e 0x194061804b0106 0x185444888c300e6 0x5e00b800903ee) (w 0x36c08f81ef000d 0x2704061808300d2 0x5c0fb86150176 0x6200bc01100e6)) (q (w 0x3fc1078b45027e 0x99c10d80550186 0x179c03986e51596 0x1845cb401983ee) (w 0x1fd43f380c316ba 0x228444888c30032 0x4400b800902ae 0x262cb801114d2))) (q (q (w 0x146418e40178b2a 0x28540dd802504ce 0x30c02b806303c6 0x5c0fb8615007a) (w 0x60c20a80c28033 0x1fe447d877b0d86 0x7dc2fc80730032 0x2cd41ea4019802e)) (q (w 0x2fc0f38068803f 0x224446180bb0186 0x12e00c8035002e 0x1cc02580bb0711) (w 0xddc501404b8032 0x1bfa02ac4270a56 0x222c16983eb0886 0x17e401a80971722)))) (q (q (q (w 0x18e46d89c903ee 0x23a042c8a10095 0x2cd405f80df1276 0x22e5c88034810f) (w 0x22c3fc80450e15 0x15c030800f132a 0x6c061826700f2 0x12c45080ed00fa)) (q (w 0x2af404386b8801f 0x29ac02b8061132a 0x5c06188911186 0x3e025800f010a) (w 0xd2c49d8b6b0e55 0xf3c04182b301b6 0x1c1c189827d06fe 0x143403980a703d6))) (q (q (w 0x1ac40fb86151186 0x236c00480bb1622 0x55c4488a6b002e 0x1a402b8035001e) (w 0x28b403240178032 0x3c00c80170916 0xfcc49440178186 0x1ddc1b381990d2a)) (q (w 0x21c3ed8851016e 0x1a9455e80b30966 0x29ac46186150d62 0x22440fb8b1111b6) (w 0x19c0308595132a 0x55c004807300ae 0x260618017001e 0x22007c2bb0149))))))))) (q (q (q (q (q (q (w 0x2102004c0910022 0xea00bc679098e 0x6646e820711c6 0x1cc110800f0e21) (w 0x3e4e488e90b56 0x11636781950005 0x12e267827b0005 0x196588803b12ed)) (q (w 0x13e0a680c1009d 0x1ca028c08100a1 0x13e0048001009e 0x1ca034c00900dd) (w 0x1c413384cd0dca 0x8842098b4480fb 0x1f4385877b06e2 0x1f60398079027e))) (q (q (w 0x18e006806300e5 0x18c38589a10ef5 0x1cc03e81bb14d2 0x62031c057001a) (w 0x1d3c4fa8a690442 0x1e143fa87151002 0x34039805700c6 0xc6c2574019954e)) (q (w 0x222c3e2805b01aa 0x643dd87050eea 0xd4039800d00d2 0x3c4464063809e) (w 0x176c0fb86650c2a 0x13341ad80730112 0x1dec1b881b4801f 0x260c039800f0e16)))) (q (q (q (w 0x1a614b87e6801f 0x1c54400874f0b7e 0x1cc00787850fea 0x1eec44580b4801f) (w 0x544c3804c80fb 0x1bc03e800f0102 0x24027803500c6 0x22ac3e6404d80e6)) (q (w 0x1fc21381890aba 0x77418682eb0646 0x1cc00683930d92 0x3e2027c14d0012) (w 0x242c4618b350052 0x53444687cd0c26 0x884044406386b6 0x564384406f829a))) (q (q (w 0x13c031806f0e26 0x24000814d00e6 0x24ec006830c809f 0x2cd41ea84a7084e) (w 0x13c3f980290dd2 0x24000814d00e6 0x2c2c304404f809a 0x24dc4e38647166a)) (q (w 0x12bc306861111f2 0x1eec38287750f86 0x66c0a6804d009e 0x13e03980090002) (w 0x6c04c88cb004d 0xe4c364830d0646 0x2da4480406f801a 0x18e0a6835b00c6))))) (q (q (q (q (w 0x1f638582211595 0x1f403189770e09 0x13c036803d00de 0x1cc0a680010336) (w 0x271c3c1404f8012 0x76c3338221126e 0xd6c0cd83eb06b2 0x18c37d816a80c7)) (q (w 0x1fca031c19b06b6 0x1b60cd87470156 0x1b40318741015d 0x1d3c03240638336) (w 0x1e143fa87151002 0x14400740658f8a 0x194031848b0032 0x1cc0268567012a))) (q (q (w 0x1f0a007c04f006a 0x1ef43a087bb01de 0x254032803d001e 0x3e02680730012) (w 0x1cc0cd814d0d9d 0x24000800f03c6 0x1360068b908033 0x20043a785bf00d2)) (q (w 0x1f143c287f50e2a 0xd404a89951596 0x1cc00781e30032 0x6631189f6801f) (w 0x164074840b0009 0x6408382070406 0x3440c384cf032a 0x24039822112ee)))) (q (q (q (w 0x27240fb85f9029a 0xec494404f91b6 0x884025403b9622 0x1fb4385877b06e2) (w 0x12e00480730e8e 0xa028c595001d 0x1bec388827b020e 0x9a001c8410e1a)) (q (w 0x2cd404640598f3e 0x2c44330814d0d72 0x18c00f88d880c7 0x24420826700b2) (w 0x1cc02881e3029a 0x11c41888030803f 0x24c16740318012 0xbec00580fd098a))) (q (q (w 0x24238806b0062 0xd0c15d838a8017 0x1c2c3dd87f90fe2 0x1182018c00900e6) (w 0x78c01884cd00aa 0x19842688995006a 0x2c4488a6b1622 0x10440078051003e)) (q (w 0x161c0e34031807a 0x2cc420804b10be 0xeea02acb110cc2 0x154214868b01aa) (w 0x17e44ca803503c6 0x14400f800b03ee 0xf40188073001e 0x1c2c19c87048017)))))) (q (q (q (q (q (w 0x285411f805b02ee 0x9c038813f0376 0x210435882670966 0x265401a80091622) (w 0x25402881e30822 0x2e01e801f0016 0x1bec382844f0141 0x12cc01f807b0e16)) (q (w 0x1ac40cb848b0166 0x210436780550cc2 0xf4039850d1622 0xd44ca80950016) (w 0x3c02881e3003e 0x3e56580008017 0xcb407981b71139 0x38c2248285054a))) (q (q (w 0x255405f8391015a 0x5c400d80130162 0x1cc006807900e2 0x36004800b0046) (w 0x1cac3ee83d5070d 0xa5449d860d0f9a 0x66c04080150436 0x19c000805d0426)) (q (w 0x24029802300e6 0x195c4be85808027 0xac07e849b0abe 0x165c03a8af30152) (w 0xdc019847302e2 0x4c03a805f0022 0x34004800b0046 0xddc18a400d812a)))) (q (q (q (w 0xbc02b81f9005a 0x44011804300ba 0x4e03b80350012 0x1b5437586d90075) (w 0x10c13380290dd2 0x26540098015166a 0x1cc02980770b2a 0x254004800b001a)) (q (w 0x13b437d80aa8017 0x26bc5cb819b00da 0xd0a006c0350916 0x15e4408401391e2) (w 0x23740dd80ff0a92 0x11c4039819b1342 0x77c3fa401b8012 0x16c00d401f972e))) (q (q (w 0x87c2b483c88037 0x2b2c372863d09fa 0x1bec385870901ce 0x6cc00f801b0e1a) (w 0xd42ca848b00e6 0x13400f401b8012 0x88402d8acb0fea 0x66c055401f80e6)) (q (w 0x7c37d87150e26 0x159c245801b001a 0x1cc07880350b2a 0x2c19b8053007a) (w 0x3c039400d8012 0xe400b400f8012 0x210402383b704ce 0xbbc166800f017a))))) (q (q (q (q (w 0xcdc02980730b5a 0x99c012400f8012 0x161c3ed40179082 0x1c34385859d0146) (w 0x80c11f805b01ca 0x65c00b81bb142a 0x7dc42086cf0bf2 0x3c01a8acb1622)) (q (w 0xf40f1848b00e6 0x34004833700a6 0x55c005400d8016 0x8404d859a801f) (w 0x5454d809f1382 0x165419b8053003a 0x2c44330860b0012 0x34039800b001e))) (q (q (w 0x2419b8053007a 0x2c1c022400f8016 0x2403988090ea6 0x1c3437d8044802b) (w 0x12c00c804f020e 0x3c0f188410cf2 0x2419b8053001a 0x1200bc00b00e6)) (q (w 0x1fec3a583150092 0x4c02d83ef1486 0xd4001800900e6 0x1b3c0ca8197002e) (w 0x3c0f180151082 0x24005833700a6 0x1c7a001c00d00e6 0x210436e827d166a)))) (q (q (q (w 0x3c0f180030cf2 0x2c19b805300e6 0x1a001c0910012 0x1cc04180db0172) (w 0x4405d40058006 0x27041af811e800f 0x4588860b000e 0xc0048073000a)) (q (w 0x1602080028003 0x1c1c04180db0119 0xc0398b110c16 0x2440008595000a) (w 0x184008805c8003 0x180090002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  intro h7 h31 h32 h55 h59 h61 h62 h69 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4145,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1349,Z2257,Z3591⟩,⟨Z618,Z1534,(R u34 (R u18 Z2561 18) 34),Z3795⟩,⟨Z922,Z1880,(R u62 Z2773 62),Z3924⟩,⟨(R u7 Z1132 7),Z2077,(R Z3121 u123 123),Z4044⟩⟩,⟨⟨(R u69 Z276 69),(R u32 Z1400 32),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z681,(R u34 Z1720 34),(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨Z970,(R u34 Z1922 34),(R u128 Z2900 128),Z3945⟩,⟨(R u32 Z1199 32),(R u34 Z2122 34),Z3324,Z4063⟩⟩,⟨⟨(R u1 Z420 1),(R Z1441 u96 96),Z2362,Z3697⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1768,Z2678,Z3874⟩,⟨Z1025,(R Z1979 u55 55),Z2947,Z3993⟩,⟨Z1247,Z2166,Z3456,Z4108⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z1497 u95 95) u125 125),(R Z2458 u64 64),Z3758⟩,⟨Z814,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3904⟩,⟨(R u18 Z1077 18),Z2025,Z3001,(R Z4025 u112 112)⟩,⟨(R u18 Z1299 18),Z2223,Z3538,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4149,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3613⟩,⟨(R u79 (R u69 Z646 69) 79),(R u32 Z1618 32),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨Z936,(R u69 Z1887 69),Z2789,Z3930⟩,⟨(R (R Z1176 u71 71) u95 95),Z2088,(R u62 Z3197 62),Z4048⟩⟩,⟨⟨(R u7 Z310 7),(R u32 Z1407 32),Z2330,Z3649⟩,⟨Z711,(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),Z3847⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z2904,Z3951⟩,⟨Z1211,(R u34 Z2132 34),Z3331,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z426 1),Z1455,(R (R Z2381 u112 112) u126 126),Z3716⟩,⟨Z790,Z1778,Z2682,Z3881⟩,⟨(R Z1046 u5 5),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z4002⟩,⟨Z1259,Z2192,Z3489,Z4112⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u32 Z1501 32),Z2499,Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2745,(R Z3909 u112 112)⟩,⟨(R u18 Z1089 18),Z2031,Z3085,Z4029⟩,⟨(R u18 Z1306 18),Z2229,Z3547,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4155,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R (R Z1389 u95 95) u123 123),Z2276,Z3617⟩,⟨(R u69 Z653 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z941,(R u69 Z1898 69),Z2872,Z3934⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2096,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4055⟩⟩,⟨⟨(R u7 Z362 7),Z1418,(R u62 Z2337 62),Z3665⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2654,Z3858⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z2921,Z3955⟩,⟨Z1218,(R u98 Z2148 98),Z3339,Z4095⟩⟩,⟨⟨Z497,(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3722⟩,⟨(R u32 Z794 32),(R (R Z1795 u67 67) u97 97),Z2700,Z3885⟩,⟨Z1053,Z2013,(R u62 Z2966 62),Z4011⟩,⟨Z1268,Z2198,Z3496,Z4117⟩⟩,⟨⟨Z588,(R u62 Z1507 62),Z2525,Z3773⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u82 Z1107 82),Z2044,(R (R Z3092 u59 59) u64 64),Z4034⟩,⟨(R u82 Z1323 82),Z2235,Z3574,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4160,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3632⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1666 1) 34),Z2623,Z3826⟩,⟨Z961,(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),Z3938⟩,⟨(R u32 Z1190 32),(R (R Z2115 u73 73) u97 97),Z3317,Z4059⟩⟩,⟨⟨(R Z403 u71 71),Z1429,(R u62 Z2343 62),Z3682⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1756,Z2665,Z3864⟩,⟨(R u82 Z1009 82),Z1959,(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨(R Z1234 u96 96),(R u98 Z2157 98),Z3432,Z4104⟩⟩,⟨⟨Z515,Z1490,Z2448,Z3735⟩,⟨(R Z799 u15 15),(R u34 Z1801 34),Z2719,Z3898⟩,⟨Z1064,Z2017,(R u62 Z2978 62),Z4020⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3517,Z4121⟩⟩,⟨⟨Z613,(R u62 (R u32 Z1513 32) 62),Z2541,Z3787⟩,⟨(R u82 Z912 82),Z1866,(R u62 Z2761 62),Z3918⟩,⟨(R u82 Z1120 82),Z2065,(R u128 Z3108 128),Z4040⟩,⟨(R u82 Z1332 82),Z2242,Z3579,(R Z4139 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1363 u31 31) u59 59),Z2258,Z3594⟩,⟨Z628,(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨Z924,Z1881,Z2776,Z3926⟩,⟨(R u7 Z1135 7),Z2080,(R u62 Z3194 62),Z4045⟩⟩,⟨⟨(R u69 Z281 69),(R u32 Z1401 32),(R Z2327 u125 125),Z3641⟩,⟨Z685,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R u18 Z971 18),(R u34 Z1924 34),Z2901,Z3947⟩,⟨(R u32 Z1200 32),(R u34 Z2125 34),Z3325,Z4079⟩⟩,⟨⟨(R u1 Z421 1),(R Z1442 u96 96),Z2364,Z3703⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1769,Z2679,Z3875⟩,⟨Z1032,Z1985,Z2948,Z3995⟩,⟨Z1248,Z2170,Z3458,Z4109⟩⟩,⟨⟨(R u79 Z545 79),(R Z1498 u125 125),(R Z2459 u64 64),Z3759⟩,⟨(R (R Z829 u96 96) u112 112),Z1824,Z2732,Z3906⟩,⟨(R u18 Z1081 18),Z2026,(R Z3016 u126 126),Z4026⟩,⟨(R u18 Z1302 18),Z2224,Z3539,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1369,(R Z2270 u112 112),Z3614⟩,⟨(R u79 Z647 79),(R u32 Z1620 32),Z2594,Z3805⟩,⟨Z937,Z1892,(R Z2805 u126 126),(R Z3931 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2089,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨(R u7 Z319 7),(R u32 Z1411 32),Z2331,Z3651⟩,⟨Z712,(R u98 Z1739 98),Z2647,Z3848⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R u128 Z2905 128),(R Z3952 u112 112)⟩,⟨Z1212,(R u34 Z2134 34),Z3333,Z4088⟩⟩,⟨⟨Z460,Z1464,(R u63 Z2385 63),Z3718⟩,⟨(R u32 Z791 32),Z1780,Z2696,Z3882⟩,⟨(R Z1048 u5 5),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨Z1260,(R Z2193 u59 59),Z3491,Z4114⟩⟩,⟨⟨Z565,(R u32 Z1502 32),Z2511,Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125),Z3910⟩,⟨(R u18 Z1094 18),Z2040,Z3086,Z4030⟩,⟨(R u82 Z1316 82),Z2230,Z3553,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4156,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R (R Z1390 u95 95) u123 123),Z2281,Z3618⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z948,(R Z1899 u97 97),Z2875,Z3935⟩,⟨Z1182,Z2102,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4056 u112 112)⟩⟩,⟨⟨Z399,Z1423,(R u62 Z2339 62),Z3670⟩,⟨Z722,Z1746,Z2655,Z3859⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2922,Z3956⟩,⟨Z1224,(R u98 Z2151 98),Z3341,Z4097⟩⟩,⟨⟨Z498,(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3724⟩,⟨Z795,(R (R Z1796 u67 67) u97 97),Z2706,Z3886⟩,⟨(R u69 Z1057 69),Z2014,Z2969,Z4013⟩,⟨Z1274,Z2200,Z3498,Z4118⟩⟩,⟨⟨Z597,(R u62 Z1509 62),(R (R Z2537 u81 81) u97 97),Z3774⟩,⟨(R u82 Z907 82),Z1852,(R (R Z2752 u119 119) u125 125),Z3914⟩,⟨(R u82 Z1109 82),Z2047,(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨(R u82 Z1325 82),Z2236,Z3575,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4162,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1394,(R Z2302 u61 61),Z3633⟩,⟨(R u69 Z664 69),(R u34 (R u1 Z1668 1) 34),Z2624,Z3829⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),Z3941⟩,⟨(R u32 Z1191 32),(R (R Z2116 u73 73) u97 97),Z3318,Z4060⟩⟩,⟨⟨Z405,Z1430,Z2344,Z3683⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),Z1763,Z2670,Z3866⟩,⟨(R u82 Z1011 82),(R u7 Z1962 7),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨Z1235,(R u98 Z2158 98),Z3446,(R Z4105 u112 112)⟩⟩,⟨⟨Z522,(R Z1494 u95 95),Z2450,Z3737⟩,⟨(R u79 Z804 79),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨(R u69 Z1065 69),Z2019,Z2989,Z4022⟩,⟨Z1288,(R (R Z2219 u111 111) u123 123),Z3521,Z4122⟩⟩,⟨⟨Z614,(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R u82 Z914 82),(R Z1874 u5 5),(R u62 Z2762 62),Z3920⟩,⟨(R u82 Z1121 82),Z2067,(R u128 Z3110 128),(R Z4041 u112 112)⟩,⟨Z1341,Z2247,Z3582,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4147,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1364 u31 31) u59 59),Z2259,Z3595⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨Z934,(R u69 Z1882 69),Z2782,Z3928⟩,⟨(R u7 Z1141 7),Z2083,(R u62 Z3195 62),Z4046⟩⟩,⟨⟨(R Z299 u66 66),Z1404,(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨Z694,(R u98 Z1735 98),(R Z2644 u123 123),Z3837⟩,⟨(R u18 Z972 18),Z1929,(R u128 Z2902 128),Z3949⟩,⟨(R u32 Z1202 32),(R u34 Z2128 34),Z3327,Z4081⟩⟩,⟨⟨(R u1 Z423 1),Z1447,(R (R Z2376 u112 112) u126 126),Z3704⟩,⟨Z777,Z1770,Z2680,Z3876⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),Z2958,Z3997⟩,⟨Z1251,Z2172,Z3471,Z4110⟩⟩,⟨⟨Z548,(R (R Z1499 u95 95) u125 125),(R Z2460 u64 64),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2733,Z3907⟩,⟨(R u18 Z1087 18),Z2028,(R Z3017 u126 126),Z4027⟩,⟨(R u18 Z1303 18),Z2226,Z3540,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1370,(R Z2274 u112 112),Z3615⟩,⟨(R u79 Z648 79),(R u32 Z1623 32),Z2597,Z3806⟩,⟨Z938,(R u69 Z1893 69),Z2859,Z3932⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2091,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4053⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u15 15),(R u32 Z1412 32),(R u62 Z2332 62),Z3654⟩,⟨Z713,(R u98 Z1740 98),Z2652,Z3849⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R Z2908 u119 119),Z3953⟩,⟨Z1214,(R u34 Z2137 34),Z3335,Z4091⟩⟩,⟨⟨Z471,(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3719⟩,⟨Z792,Z1789,Z2697,Z3883⟩,⟨Z1051,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨Z1262,(R Z2195 u59 59),Z3493,(R Z4115 u112 112)⟩⟩,⟨⟨Z571,(R u32 Z1503 32),Z2512,Z3764⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125),Z3911⟩,⟨(R u18 Z1095 18),Z2041,Z3087,Z4031⟩,⟨(R u82 Z1319 82),Z2231,Z3559,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4158,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R Z1391 u123 123),(R Z2297 u61 61),Z3619⟩,⟨(R u79 (R u69 Z658 69) 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z950,Z1905,Z2878,Z3936⟩,⟨(R u32 Z1184 32),(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3295 127) 128),Z4057⟩⟩,⟨⟨(R Z400 u71 71),Z1424,(R u62 Z2341 62),Z3671⟩,⟨Z723,Z1751,Z2656,Z3860⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2932,Z3957⟩,⟨Z1227,(R u98 Z2152 98),Z3384,Z4099⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1478,(R u63 Z2399 63),Z3726⟩,⟨(R u32 Z796 32),Z1799,Z2707,Z3895⟩,⟨Z1058,Z2015,(R u62 Z2972 62),Z4017⟩,⟨(R (R Z1282 u73 73) u81 81),Z2205,Z3503,Z4119⟩⟩,⟨⟨Z599,(R u62 Z1510 62),(R (R Z2538 u81 81) u97 97),Z3784⟩,⟨(R u82 Z909 82),Z1854,Z2753,Z3915⟩,⟨(R u82 Z1113 82),(R Z2063 u112 112),(R (R Z3094 u59 59) u64 64),Z4038⟩,⟨(R u82 Z1328 82),Z2240,Z3577,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u69 Z244 69) u71 71),Z4163,(R (R u69 Z244 69) u71 71),(R (R u69 Z244 69) u71 71)⟩,(R u32 Z1395 32),(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2630,Z3830⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1917 34),(R (R Z2884 u55 55) u64 64),Z3943⟩,⟨(R u32 Z1196 32),Z2117,Z3319,Z4061⟩⟩,⟨⟨(R u1 Z415 1),Z1436,(R u62 Z2345 62),Z3684⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1764,Z2671,Z3868⟩,⟨(R u82 Z1012 82),(R u7 Z1965 7),(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨Z1236,(R u98 Z2160 98),Z3449,Z4106⟩⟩,⟨⟨Z528,(R (R Z1495 u95 95) u125 125),Z2453,Z3739⟩,⟨(R u79 Z805 79),(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨(R u69 Z1069 69),Z2020,Z2994,Z4023⟩,⟨(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3525,(R Z4124 u112 112)⟩⟩,⟨⟨Z616,(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1875 u5 5),(R u62 Z2767 62),Z3922⟩,⟨Z1129,Z2070,Z3111,Z4042⟩,⟨Z1343,Z2252,Z3587,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3596⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨Z935,Z1886,Z2783,Z3929⟩,⟨(R (R Z1151 u31 31) u55 55),Z2086,(R u62 Z3196 62),Z4047⟩⟩,⟨⟨(R u7 Z307 7),(R u32 Z1406 32),Z2329,Z3644⟩,⟨Z695,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨(R u18 Z973 18),(R u98 Z1932 98),(R u128 Z2903 128),Z3950⟩,⟨Z1205,(R u34 Z2131 34),Z3328,Z4083⟩⟩,⟨⟨(R u1 Z424 1),Z1452,(R (R Z2379 u112 112) u126 126),Z3706⟩,⟨(R u32 Z789 32),Z1777,Z2681,Z3880⟩,⟨(R Z1044 u5 5),(R (R Z2006 u71 71) u111 111),(R (R Z2959 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨Z1256,(R Z2191 u59 59),Z3488,Z4111⟩⟩,⟨⟨(R u79 Z557 79),Z1500,Z2488,Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2736,Z3908⟩,⟨(R u18 Z1088 18),Z2029,Z3071,Z4028⟩,⟨(R u18 Z1305 18),Z2228,Z3543,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4154,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1381,(R Z2275 u112 112),Z3616⟩,⟨(R u69 Z652 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2598,Z3809⟩,⟨Z940,(R u69 Z1894 69),Z2871,Z3933⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2093,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨Z353,(R u32 Z1413 32),Z2333,Z3661⟩,⟨Z720,(R u98 Z1742 98),Z2653,Z3854⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z2912,Z3954⟩,⟨Z1215,(R u98 Z2145 98),Z3337,Z4093⟩⟩,⟨⟨(R Z483 u2 2),(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3721⟩,⟨(R u32 Z793 32),(R (R Z1794 u67 67) u97 97),Z2699,Z3884⟩,⟨(R u69 Z1052 69),Z2011,Z2965,Z4009⟩,⟨Z1265,(R Z2196 u59 59),Z3495,Z4116⟩⟩,⟨⟨Z581,(R u62 (R u32 Z1504 32) 62),Z2513,Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R Z2749 u119 119),Z3912⟩,⟨(R u82 Z1103 82),Z2043,Z3091,Z4032⟩,⟨(R u82 Z1322 82),Z2233,Z3572,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4159,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3620⟩,⟨(R u79 (R u69 Z659 69) 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z952,(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64),Z3937⟩,⟨(R u32 Z1187 32),(R (R Z2114 u73 73) u97 97),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z4058⟩⟩,⟨⟨(R Z402 u71 71),Z1428,Z2342,Z3680⟩,⟨(R u79 Z751 79),Z1754,Z2664,Z3861⟩,⟨(R u82 Z1007 82),Z1958,(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R Z1230 u96 96),(R u98 Z2154 98),Z3417,Z4103⟩⟩,⟨⟨Z512,Z1481,Z2446,Z3733⟩,⟨(R u32 Z797 32),(R u34 Z1800 34),Z2710,Z3896⟩,⟨(R u69 Z1063 69),Z2016,(R u62 Z2977 62),Z4018⟩,⟨(R (R Z1285 u73 73) u81 81),Z2211,Z3505,Z4120⟩⟩,⟨⟨Z604,(R u32 Z1512 32),(R (R Z2539 u81 81) u97 97),Z3786⟩,⟨(R u82 Z910 82),Z1855,(R u62 Z2755 62),Z3916⟩,⟨(R u82 Z1115 82),Z2064,(R (R Z3096 u59 59) u64 64),Z4039⟩,⟨(R u82 Z1329 82),Z2241,Z3578,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 Z275 69),Z4165,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u32 Z1399 32),(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z674,(R u34 Z1719 34),Z2636,Z3831⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1918 34),(R u128 Z2899 128),Z3944⟩,⟨(R u32 Z1197 32),(R u34 Z2119 34),Z3323,Z4062⟩⟩,⟨⟨(R u1 Z417 1),Z1440,(R u62 Z2349 62),Z3686⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z1766,Z2673,Z3873⟩,⟨Z1023,(R u7 Z1971 7),Z2946,Z3985⟩,⟨Z1242,(R u98 Z2163 98),Z3451,Z4107⟩⟩,⟨⟨Z532,(R (R Z1496 u95 95) u125 125),(R Z2456 u64 64),Z3756⟩,⟨(R u79 Z808 79),(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z1076,Z2021,Z2995,Z4024⟩,⟨(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3536,Z4125⟩⟩,⟨⟨Z617,Z1532,(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨Z917,(R Z1877 u5 5),(R u62 Z2768 62),Z3923⟩,⟨Z1130,Z2076,Z3117,Z4043⟩,⟨Z1344,Z2253,Z3589,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
