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
private def s2518804 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 103366643761306) (lf 66528037642343) (lf 12482723875)) (node (lf 14698127515) (lf 50033081294923) (lf 1693419988130136120) (lf 119861129461846)) (node (lf 3825541159) (lf 102157552558725185994768402) (lf 3227973) (lf 3825541159)) (node (lf 63225878454323) (lf 12765570287955624935450) (lf 3219847) (lf 63225878454323))) (node (node (lf 111062084173964) (lf 4094107681) (lf 130307900137643) (lf 11677769774)) (node (lf 1310874) (lf 6241755211) (lf 3326211) (lf 15436914790)) (node (lf 58827026571307) (lf 14832804051) (lf 3195219) (lf 58827026571307)) (node (lf 7852236853) (lf 14832853205) (lf 9663963152) (lf 7852236853))) (node (node (lf 29139004497941) (lf 1876173) (lf 62129454063665) (lf 133053121708086)) (node (lf 10805780625) (lf 5436465227) (lf 3211559) (lf 983152)) (node (lf 7315365933) (lf 12617996333166656897046) (lf 3359079) (lf 7315365933)) (node (lf 101717107957927) (lf 1712289) (lf 10200834072) (lf 101717107957927))) (node (node (lf 1253401) (lf 126457663258823) (lf 134156727894194) (lf 827459)) (node (lf 56628540153895) (lf 62127843385361) (lf 3359035) (lf 56628540153895)) (node (lf 3288719405) (lf 14564384981) (lf 3457393) (lf 3288719405)) (node (lf 3825541145) (lf 1876195) (lf 95667980976156) (lf 3825541145)))) (node (node (node (lf 2617434119) (lf 4094124077) (lf 66528037642313) (lf 14630469667)) (node (lf 14698373275) (lf 120410416455883) (lf 7852499005) (lf 128657222615126)) (node (lf 89464347826477860678582280) (lf 133605361377491) (lf 3211591) (lf 89464347826477860678582280)) (node (lf 92487031301390908245950482) (lf 120410684874907) (lf 3441021) (lf 92487031301390908245950482))) (node (node (lf 5301985297) (lf 175925618933792) (lf 129207784521898) (lf 11677859886)) (node (lf 18143888220177) (lf 14027432139) (lf 3482023) (lf 16241279077)) (node (lf 10994736874783114616866) (lf 16443449557) (lf 3490135) (lf 10994736874783114616866)) (node (lf 16443154611) (lf 14832738461) (lf 9664225296) (lf 16443154611))) (node (node (lf 116560313417877) (lf 47834058006599) (lf 1657386792259289136) (lf 117660227125306)) (node (lf 811043) (lf 12322848423588720623686) (lf 3326251) (lf 811043)) (node (lf 12685025453) (lf 119311441748119) (lf 3539303) (lf 12685025453)) (node (lf 101167352135830) (lf 106993846205060452603936802) (lf 10201096216) (lf 101167352135830))) (node (node (lf 84628054252200188107210760) (lf 5973286983) (lf 8121131123) (lf 917571)) (node (lf 88858040197222780681601030) (lf 14027448521) (lf 3506491) (lf 88858040197222780681601030)) (node (lf 7583703087) (lf 119311441666201) (lf 3391859) (lf 7583703087)) (node (lf 101717107875993) (lf 1892455) (lf 113260167282716) (lf 101717107875993)))) (node (node (node (lf 40133852274697) (lf 4094124061) (lf 128108407095464) (lf 16241279011)) (node (lf 8117288054694580748428) (lf 14698520779) (lf 208914457788476) (lf 14630559834)) (node (lf 15637749927) (lf 133055538446547) (lf 3342667) (lf 15637749927)) (node (lf 133603213631667) (lf 120410617757850) (lf 3383707) (lf 133603213631667))) (node (node (lf 936836693155217544) (lf 680003) (lf 7584194637) (lf 12214362166)) (node (lf 10805813401) (lf 15906513101) (lf 3490073) (lf 128658296356966)) (node (lf 129205167055019) (lf 1761367) (lf 3490139) (lf 129205167055019)) (node (lf 16443220149) (lf 6376054863) (lf 9664503824) (lf 16443220149))) (node (node (lf 47832447000599) (lf 56630687883271) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 1876137) (lf 13960339658) (lf 3162419) (lf 1876137)) (node (lf 1433647) (lf 118761685827734) (lf 3391851) (lf 1433647)) (node (lf 3825655861) (lf 128658297356515) (lf 10201374744) (lf 3825655861))) (node (node (lf 1269787) (lf 14564270279) (lf 66528305913909) (lf 119860592590926)) (node (lf 127005338443943) (lf 941365585509941392) (lf 3408193) (lf 127005338443943)) (node (lf 7583703081) (lf 52233044189267) (lf 3252619) (lf 7583703081)) (node (lf 33539064487963) (lf 1612345298024710182) (lf 15369207836) (lf 33539064487963)))) (node (node (node (lf 1663117) (lf 103916399599773) (lf 1630362445917470762) (lf 11677491246)) (node (lf 10805797015) (lf 15772278987) (lf 3187075) (lf 14630649946)) (node (lf 15637881001) (lf 6241853525) (lf 3490127) (lf 15637881001)) (node (lf 1482805) (lf 6241869853) (lf 3506559) (lf 1482805))) (node (node (lf 3422773267) (lf 1679561) (lf 130307833233580) (lf 12214640694)) (node (lf 1319065) (lf 8707854109071898132620) (lf 3260709) (lf 15704391786)) (node (lf 3288703019) (lf 52232775720983) (lf 3514795) (lf 3288703019)) (node (lf 1396146674501828646) (lf 14832771233) (lf 9664593936) (lf 1396146674501828646))) (node (node (lf 14429659287) (lf 127007486189767) (lf 134706483716275) (lf 12483231802)) (node (lf 125356406571176) (lf 62127843434573) (lf 3408183) (lf 125356406571176)) (node (lf 11812593834) (lf 66526426882121) (lf 3285391) (lf 11812593834)) (node (lf 8120639543) (lf 827491) (lf 10201464856) (lf 8120639543))) (node (node (lf 1286299) (lf 15638077641) (lf 66528306077753) (lf 128656685744206)) (node (lf 126455515512999) (lf 63228026200147) (lf 3522881) (lf 126455515512999)) (node (lf 1466419) (lf 52232909905995) (lf 3449251) (lf 1466419)) (node (lf 1414163272302936090) (lf 127558852821158) (lf 133051376877596) (lf 1414163272302936090))))) (node (node (node (node (lf 188423) (lf 102816283967642) (lf 62129454243881) (lf 548899)) (node (lf 120409073885339) (lf 58829979623499) (lf 1693419987324829752) (lf 14362124374)) (node (lf 7046766631) (lf 120410953392339) (lf 3260741) (lf 7046766631)) (node (lf 32439284424723) (lf 12765570287405265141786) (lf 3375485) (lf 32439284424723))) (node (node (lf 13758505101) (lf 175925887434800) (lf 129758144512202) (lf 15369355310)) (node (lf 1310870) (lf 6241787981) (lf 3350935) (lf 15705350250)) (node (lf 58827831877675) (lf 16443416787) (lf 3277139) (lf 58827831877675)) (node (lf 93091568025198314593337364) (lf 14832853197) (lf 95667175669776) (lf 93091568025198314593337364))) (node (node (lf 46731190542357) (lf 1876181) (lf 1657386792527921232) (lf 12214796342)) (node (lf 319523) (lf 52232238784583) (lf 3424553) (lf 16241328242)) (node (lf 11879686315) (lf 12617996333166656798742) (lf 3424615) (lf 11879686315)) (node (lf 100617327796375) (lf 120960776274080) (lf 95667712540696) (lf 100617327796375))) (node (node (lf 48930482233367) (lf 126458200129735) (lf 134156727763122) (lf 1876035)) (node (lf 30239724199943) (lf 12396576851988690042896) (lf 3391803) (lf 30239724199943)) (node (lf 3288719401) (lf 119311441764505) (lf 3482023) (lf 3288719401)) (node (lf 8120639529) (lf 1908965) (lf 100066027552796) (lf 8120639529)))) (node (node (node (lf 4765048839) (lf 4094124061) (lf 66528037642281) (lf 1876003)) (node (lf 14698373275) (lf 129206509478091) (lf 208914994790492) (lf 14362214486)) (node (lf 11879653543) (lf 119861130461395) (lf 3293511) (lf 11879653543)) (node (lf 92487031319405306755432466) (lf 120960977617098) (lf 3473789) (lf 92487031319405306755432466))) (node (node (lf 1187857) (lf 1441184869865881632) (lf 1941613) (lf 133052584837166)) (node (lf 2214830105) (lf 14832738507) (lf 3547567) (lf 16242221170)) (node (lf 10994736881380184383522) (lf 16443482325) (lf 3359067) (lf 10994736881380184383522)) (node (lf 12685090997) (lf 995415378645057692) (lf 113259361976336) (lf 12685090997))) (node (node (lf 1237015) (lf 56630151028807) (lf 1990771) (lf 119859250413626)) (node (lf 10773348927599370633250) (lf 114912858300615) (lf 3359023) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 118211661586583) (lf 3309929) (lf 15906250925)) (node (lf 101167352037526) (lf 106994141352965631956762658) (lf 113259898847256) (lf 101167352037526))) (node (node (lf 119307280507017) (lf 5973352521) (lf 66528306159669) (lf 16241279043)) (node (lf 88859811084653856798556166) (lf 14027448465) (lf 3522875) (lf 88859811084653856798556166)) (node (lf 62125695688721) (lf 14564368537) (lf 3424627) (lf 62125695688721)) (node (lf 101717040857256) (lf 1612345848116297798) (lf 117658213859356) (lf 101717040857256)))) (node (node (node (lf 109962438246537) (lf 499765) (lf 1925227) (lf 983075)) (node (lf 8117414157133615939732) (lf 15772262603) (lf 1711431637323710524) (lf 15369715802)) (node (lf 12416589993) (lf 1744981) (lf 3359055) (lf 12416589993)) (node (lf 102266796671155) (lf 1810525) (lf 3408255) (lf 102266796671155))) (node (node (lf 936845490254913676) (lf 811075) (lf 7584194605) (lf 113261912113206)) (node (lf 10805813393) (lf 14027432077) (lf 3178789) (lf 15435956326)) (node (lf 15772016811) (lf 52232775721043) (lf 3244381) (lf 15772016811)) (node (lf 1499191) (lf 1576312102422495310) (lf 15369109520) (lf 1499191))) (node (node (lf 47832446984211) (lf 98530627489893313900199942) (lf 1666395641519816754) (lf 128655343566906)) (node (lf 1482925) (lf 13960339654) (lf 3277107) (lf 1482925)) (node (lf 1360113478899417126) (lf 118211594469526) (lf 3441003) (lf 1360113478899417126)) (node (lf 66524279136309) (lf 133056343867619) (lf 15369175064) (lf 66524279136309))) (node (node (lf 50029725442067) (lf 15638012103) (lf 112434528969722038816768052) (lf 13825253454)) (node (lf 127005875314855) (lf 1728595) (lf 3440961) (lf 127005875314855)) (node (lf 7583703057) (lf 52233044189259) (lf 3375481) (lf 7583703057)) (node (lf 33539064422427) (lf 128108608413863) (lf 126454307012636) (lf 33539064422427)))) (node (node (node (lf 1400987) (lf 103916332548268) (lf 1630362445917274154) (lf 113261375242286)) (node (lf 10738679958) (lf 15772377291) (lf 3195139) (lf 133055537627226)) (node (lf 15637749897) (lf 7852466261) (lf 3244369) (lf 15637749897)) (node (lf 3825639475) (lf 6241820701) (lf 3539327) (lf 3825639475))) (node (node (lf 5570453523) (lf 1745097) (lf 130307430383788) (lf 15369420854)) (node (lf 1319057) (lf 1695823) (lf 3309861) (lf 133056611369066)) (node (lf 4094009387) (lf 48934106488855) (lf 3162467) (lf 4094009387)) (node (lf 1396146674501828630) (lf 1810593) (lf 133050571571216) (lf 1396146674501828630))) (node (node (lf 118209782161559) (lf 127008023060679) (lf 134706483585203) (lf 13825065027)) (node (lf 1368103) (lf 62127843434569) (lf 3424567) (lf 1368103)) (node (lf 11812593830) (lf 66526426882073) (lf 3375473) (lf 11812593830)) (node (lf 66524279136297) (lf 860261) (lf 133051108442136) (lf 66524279136297))) (node (node (lf 12550643867) (lf 15638143177) (lf 66528305946681) (lf 13825343566)) (node (lf 126456052383911) (lf 63228026216531) (lf 3547567) (lf 126456052383911)) (node (lf 32439284441139) (lf 50033349713947) (lf 3473785) (lf 32439284441139)) (node (lf 103916399583387) (lf 127558852591782) (lf 10469965852) (lf 103916399583387))))) (node (node (node (node (lf 319495) (lf 1548349) (lf 66527500755017) (lf 13825064995)) (node (lf 1532059) (lf 58829979639883) (lf 7852630109) (lf 15369683030)) (node (lf 3825606697) (lf 133605092925651) (lf 3293509) (lf 3825606697)) (node (lf 63225878470707) (lf 121510733439179) (lf 3391869) (lf 63225878470707))) (node (node (lf 13758603405) (lf 175925887434784) (lf 129758144512170) (lf 126455514972206)) (node (lf 1261718) (lf 7315529805) (lf 3416479) (lf 917605)) (node (lf 58827831894059) (lf 14295916693) (lf 3359063) (lf 58827831894059)) (node (lf 12416622771) (lf 14832853149) (lf 100065222246416) (lf 12416622771))) (node (node (lf 117108525703317) (lf 125358554317000) (lf 1657386792527921200) (lf 12482797626)) (node (lf 352291) (lf 6376005711) (lf 3162411) (lf 352291)) (node (lf 12684992683) (lf 12617996332616565440534) (lf 3457383) (lf 12684992683)) (node (lf 828762948696850582) (lf 1859683) (lf 100065759117336) (lf 828762948696850582))) (node (node (lf 84626873552489231146975240) (lf 1646665) (lf 133605831098546) (lf 15435874371)) (node (lf 56628540203047) (lf 14027448525) (lf 3440955) (lf 56628540203047)) (node (lf 62125695688745) (lf 14564384969) (lf 3539313) (lf 62125695688745)) (node (lf 8120639513) (lf 1941733) (lf 102265050841116) (lf 8120639513)))) (node (node (node (lf 13745036271623) (lf 499771) (lf 108807456308923179341512744) (lf 15704342563)) (node (lf 1286173) (lf 13893214411) (lf 208914994790460) (lf 133055269191766)) (node (lf 12416524455) (lf 133055269994707) (lf 3162443) (lf 12416524455)) (node (lf 102816619602099) (lf 120960977617050) (lf 3539325) (lf 102816619602099))) (node (node (lf 5436088337) (lf 581699) (lf 7584194667) (lf 11677925422)) (node (lf 2214830097) (lf 15906480331) (lf 3383707) (lf 983141)) (node (lf 129204361732267) (lf 14832803989) (lf 3391835) (lf 129204361732267)) (node (lf 16443187381) (lf 6376087639) (lf 117657408552976) (lf 16443187381))) (node (node (lf 30238247673875) (lf 56630687948871) (lf 64329148555315) (lf 12483076154)) (node (lf 1417385) (lf 114363102478534) (lf 3440943) (lf 1417385)) (node (lf 15906349229) (lf 118761685926086) (lf 3342697) (lf 15906349229)) (node (lf 100617260679318) (lf 106994141370980030466244642) (lf 117657945423896) (lf 100617260679318))) (node (node (lf 7969822190145161576596) (lf 7047094345) (lf 8121131093) (lf 983107)) (node (lf 88859811120682653817520134) (lf 14027432081) (lf 3350935) (lf 88859811120682653817520134)) (node (lf 7583703085) (lf 14564270233) (lf 3309941) (lf 7583703085)) (node (lf 1531963) (lf 1612345848116297766) (lf 119857237147676) (lf 1531963)))) (node (node (node (lf 109962438312073) (lf 499757) (lf 59930564976683) (lf 100067235512366)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 3129438) (lf 126458467762266)) (node (lf 11879653513) (lf 5973385299) (lf 3408207) (lf 11879653513)) (node (lf 133053122248883) (lf 6241869909) (lf 3441023) (lf 133053122248883))) (node (node (lf 936845490254913672) (lf 630857) (lf 62129722466349) (lf 117659958689846)) (node (lf 1319069) (lf 15906611405) (lf 3195173) (lf 133056342933606)) (node (lf 15772115115) (lf 48934106587207) (lf 3211615) (lf 15772115115)) (node (lf 31339772796967) (lf 1810649) (lf 126453501706256) (lf 31339772796967))) (node (node (lf 47832446984199) (lf 98531217821732469624815622) (lf 1666395641519685682) (lf 12483166266)) (node (lf 1876141) (lf 13893189830) (lf 3391797) (lf 1876141)) (node (lf 96768768688294) (lf 1777753) (lf 3457387) (lf 96768768688294)) (node (lf 3825655849) (lf 133056612303075) (lf 126454038577176) (lf 3825655849))) (node (node (lf 50031738724379) (lf 13490512009) (lf 134705476960436) (lf 15369617486)) (node (lf 127005875364007) (lf 50033618231379) (lf 3473729) (lf 127005875364007)) (node (lf 97318524526737) (lf 51133398278219) (lf 3408249) (lf 97318524526737)) (node (lf 1414163272303001642) (lf 127008828350631) (lf 128653330300956) (lf 1414163272303001642)))) (node (node (node (lf 1663131) (lf 103915929829532) (lf 1630361895557480490) (lf 117659421818926)) (node (lf 10738679958) (lf 1679437) (lf 3285391) (lf 14630715482)) (node (lf 1400875) (lf 7852499029) (lf 3293521) (lf 1400875)) (node (lf 4094107701) (lf 6241755165) (lf 83572547584016) (lf 4094107701))) (node (node (lf 15944596496403) (lf 1876169) (lf 62129722695761) (lf 128655075131446)) (node (lf 10805813401) (lf 44535523139655) (lf 3326245) (lf 15704457322)) (node (lf 7315234859) (lf 52232641470487) (lf 3309923) (lf 7315234859)) (node (lf 1396146674501730326) (lf 1777873) (lf 9664659472) (lf 1396146674501730326))) (node (node (lf 14429905047) (lf 127008023109831) (lf 133605898215603) (lf 14362001475)) (node (lf 30239724216359) (lf 62127843434513) (lf 3473719) (lf 30239724216359)) (node (lf 11745444006) (lf 66526426865689) (lf 3408241) (lf 11745444006)) (node (lf 66524279136281) (lf 893029) (lf 10201530392) (lf 66524279136281))) (node (node (lf 14698127515) (lf 15638012041) (lf 1693419988130267224) (lf 133054732320846)) (node (lf 1384489) (lf 50033618214931) (lf 3178821) (lf 1384489)) (node (lf 63225610018867) (lf 12765570287955625001034) (lf 3539321) (lf 63225610018867)) (node (lf 103366643826858) (lf 127008761233574) (lf 11677319203) (lf 103366643826858))))) (node (node (node (node (lf 581639) (lf 4094124085) (lf 66527500754985) (lf 14362001443)) (node (lf 1794203) (lf 12175256455500821782594) (lf 7852630077) (lf 126458199326806)) (node (lf 7046897705) (lf 133605361361107) (lf 3342661) (lf 7046897705)) (node (lf 92484965266054652776169490) (lf 121510733439131) (lf 3416479) (lf 92484965266054652776169490))) (node (node (lf 5301739527) (lf 175925887369248) (lf 129758144315562) (lf 128654538260526)) (node (lf 1318945) (lf 7315628109) (lf 3449251) (lf 1876080)) (node (lf 10994520702001000833058) (lf 14832836821) (lf 3424599) (lf 10994520702001000833058)) (node (lf 12685058227) (lf 14832803997) (lf 102264245534736) (lf 12685058227))) (node (node (lf 116560313385109) (lf 1630279) (lf 1657386792527724592) (lf 113262180548666)) (node (lf 417827) (lf 6375989323) (lf 3244331) (lf 417827)) (node (lf 15906218155) (lf 119311441748167) (lf 3506535) (lf 15906218155)) (node (lf 101167352135846) (lf 63229100089443) (lf 102264782405656) (lf 101167352135846))) (node (node (lf 84628054252200188107210772) (lf 5436416071) (lf 2007157) (lf 15704342595)) (node (lf 56628540137479) (lf 114912858316945) (lf 3473723) (lf 56628540137479)) (node (lf 3288719377) (lf 14564384921) (lf 3359091) (lf 3288719377)) (node (lf 66524279021593) (lf 2007269) (lf 10469531676) (lf 66524279021593)))) (node (node (node (lf 22541666230281) (lf 4094124085) (lf 1049465172316979368) (lf 917539)) (node (lf 51129505521691) (lf 129207314784459) (lf 208914994659388) (lf 14362280022)) (node (lf 11342766217) (lf 133055538430163) (lf 3244363) (lf 11342766217)) (node (lf 133602945179827) (lf 120960977551514) (lf 3359103) (lf 133602945179827))) (node (node (lf 792721505079361672) (lf 614467) (lf 62129722712141) (lf 102266795671606)) (node (lf 2214797329) (lf 14832771277) (lf 3424537) (lf 1876088)) (node (lf 12550791339) (lf 16443416725) (lf 3473755) (lf 12550791339)) (node (lf 12685058197) (lf 6376087631) (lf 119856431841296) (lf 12685058197))) (node (node (lf 30238247673863) (lf 56630151012359) (lf 64329148424243) (lf 15369453626)) (node (lf 1482921) (lf 114363102478534) (lf 3522863) (lf 1482921)) (node (lf 15906218125) (lf 118761685926038) (lf 3359083) (lf 15906218125)) (node (lf 1515577) (lf 133606435250403) (lf 119856968712216) (lf 1515577))) (node (node (lf 7969822190145161576584) (lf 14027399367) (lf 8121131061) (lf 117661569302606)) (node (lf 100617059377319) (lf 14027399313) (lf 3375425) (lf 100617059377319)) (node (lf 3288670225) (lf 1794139) (lf 3342709) (lf 3288670225)) (node (lf 33539064487979) (lf 1612345848116068390) (lf 10469810204) (lf 33539064487979)))) (node (node (node (lf 1269901) (lf 499741) (lf 1630362445917470794) (lf 102266258800686)) (node (lf 8117414155484147122316) (lf 14698537163) (lf 3162371) (lf 128657491050586)) (node (lf 15637815465) (lf 6241820755) (lf 3457359) (lf 15637815465)) (node (lf 133053390684339) (lf 6241869901) (lf 3473791) (lf 133053390684339))) (node (node (lf 3422740499) (lf 11953940565911115726914) (lf 130307900154029) (lf 119858981978166)) (node (lf 10805780625) (lf 15906480269) (lf 3227941) (lf 15436021862)) (node (lf 1417261) (lf 48934106587159) (lf 3318163) (lf 1417261)) (node (lf 31339772796951) (lf 1810641) (lf 128652524994576) (lf 31339772796951))) (node (node (lf 12282175639) (lf 118211393167559) (lf 1666395090623021106) (lf 133053390143546)) (node (lf 1876149) (lf 1712209) (lf 3359031) (lf 1876149)) (node (lf 96768768688294) (lf 66526426882133) (lf 3539307) (lf 96768768688294)) (node (lf 3825655833) (lf 1876069) (lf 128653061865496) (lf 3825655833))) (node (node (lf 50031738707987) (lf 14564335817) (lf 66528306077785) (lf 126457662455886)) (node (lf 100067236446375) (lf 63227757764691) (lf 3506497) (lf 100067236446375)) (node (lf 97318323159184) (lf 51133398278171) (lf 3424633) (lf 97318323159184)) (node (lf 1414163272303001626) (lf 127558852821190) (lf 10469900316) (lf 1414163272303001626)))) (node (node (node (lf 1663147) (lf 4094107697) (lf 130307900334283) (lf 119858445107246)) (node (lf 10738679958) (lf 5436448843) (lf 3293443) (lf 15435874405)) (node (lf 32438747504683) (lf 14564368595) (lf 3162451) (lf 32438747504683)) (node (lf 7852204085) (lf 12839352759550854397980) (lf 85771570872336) (lf 7852204085))) (node (node (lf 46732801122323) (lf 1745101) (lf 62129722695729) (lf 12214730806)) (node (lf 10805813393) (lf 52232238784587) (lf 3162407) (lf 16241279088)) (node (lf 4094042157) (lf 12617996333166656897094) (lf 3342691) (lf 4094042157)) (node (lf 1396146124410372118) (lf 1777825) (lf 85772107743256) (lf 1396146124410372118))) (node (node (lf 117659959230615) (lf 117661570236615) (lf 134156727894226) (lf 14630469699)) (node (lf 56628003282983) (lf 62127843418129) (lf 3522871) (lf 56628003282983)) (node (lf 1450033) (lf 66526426767385) (lf 3441009) (lf 1450033)) (node (lf 8120639541) (lf 958565) (lf 10469269532) (lf 8120639541))) (node (node (lf 12550643867) (lf 1663051) (lf 1693419988130267192) (lf 13825409102)) (node (lf 3288670247) (lf 63228026183699) (lf 3195205) (lf 3288670247)) (node (lf 32439150206995) (lf 12765570287955625000986) (lf 3187075) (lf 32439150206995)) (node (lf 103366643826842) (lf 1908841) (lf 12214255651) (lf 103366643826842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168a362c3090699 0xd3a363c17302d2 0xfb222dc1c908b6 0xb42364c0c30192) (w 0x1122365c2d504de 0x16442a046cd8d8e 0x1b462c884ee8d9f 0x13e2173c2e705a1)) (q (w 0x1c40ff44f98956 0x1b562bc85768da7 0x15e42af46d789e6 0x5cc11445778aee) (w 0x1b6e1e783f68db3 0x132a1b4c3690489 0x100423e46dd8b22 0x12b42c784948dbf))) (q (q (w 0x1b8e2c885728dc3 0xfac372c6cf0ae5 0x1382373c4010dbe 0x14dc25d44e18b22) (w 0x1ba611b80cb0a0a 0x1204375c6e10ae5 0x120436b82288ddb 0x1bc625485448ddf)) (q (w 0x1bac36f46f387e2 0x1bde2b9847e8deb 0x135a265c6d10995 0xa541c546e38dc6) (w 0x1bee375847e8df3 0x104237ec1cf0391 0xc241c546ff8222 0x1c0e2c8855a8e03)))) (q (q (q (w 0x1b2c13147058b1e 0x4c40ae470785aa 0x1c2e07281528e13 0x722386c11d0401) (w 0x5a4114470f8322 0x1c4e2cc84948e23 0xcfa38ac20b0bed 0x4640e34717848e)) (q (w 0x1c6e07983fb0e33 0x1a52366c4010d99 0xb4a38ec68104ba 0x2ec051471f85d6) (w 0x13462bf84d08e43 0x62606581890966 0x6e2391c05d0149 0xca422f472583b2))) (q (q (w 0x88a393c305069e 0x6b423a4729841a 0x11bc107848c835b 0x59420584448e57) (w 0x1cb6381854082cb 0x15dc222472f8886 0x1b4a398c4830aef 0x138427746d3840a)) (q (w 0x1cd62b885008e67 0xe7e1cf82370a66 0x28a299c0f507f1 0x16431a473780b2) (w 0x160a39cc09f00ae 0x14e428c473b895a 0x136e25384da8a33 0x1cf62c2858709e1))))) (q (q (q (q (w 0x1644295473f844e 0x1d0e2c384e28e83 0x1d1603f80810c95 0x9123a3c7410b05) (w 0x974166474985d2 0x1d261d187488e97 0xda23a6c5950929 0xec4340436386c6)) (q (w 0xb941224369875e 0x18d41d686368e9f 0x1d4e2c884d68ea3 0x13ba3aac6d70901) (w 0x1d660de87578ea6 0x14923adc5790a4d 0x158c2cb475d8b22 0x133e25584ce8ebf))) (q (q (w 0x1d8631a81d90d1d 0x16123b1c0f50399 0x21405047658b0e 0x62c24e84d28ecf) (w 0x1a1406c418b8972 0x12e627e8236893b 0x128e06584a30979 0x118225ec297071d)) (q (w 0x1da61f084d387ce 0x1dae0ff801b03f9 0x10923b6c05d0145 0x3d40ad476f879e) (w 0x1dce2c885128ee3 0xb4a296c5870a59 0x95c169477584ba 0x129c2a183ee8eef)))) (q (q (q (w 0x1de617282d0894f 0x5723bdc2970715 0x98c00f877d81ea 0x163a3bfc2d305a2) (w 0x1b4624a82270da2 0x82c2f94781842e 0x85c2f047838ca2 0x1e1e20083ee8f0b)) (q (w 0x117a3c4c72d0891 0x5623c5c3e107ce 0x14e42cc478d825e 0x1e3e25485608b33) (w 0x1e4600e842707a9 0x1e4e1f282b10875 0x15cc2a7c5910a9d 0x1e5e0b382288f2b))) (q (q (w 0x159a2b5c5790ad5 0x1cf411247998b22 0x85c3cec48f0f37 0x1e862a785828f3f) (w 0x9123d1c7990ab5 0x5e40fe47a58606 0x159a3d4c11d0f4f 0x6ac0ff473b8e76)) (q (w 0x1d942ba47ab834a 0x1eb623f848b0aeb 0x7da3d7c0890141 0x1ec611287338e66) (w 0x12cc3d9c57f092d 0x15a23dac0cb0002 0xce40dd47b78b0e 0x12942b984d90902)))))) (q (q (q (q (q (w 0xce62b38569095a 0xccc0dd86e30901 0xcce19c8455067a 0x20e2c1790389) (w 0x157219cc499092e 0x11a422a433d8eca 0x75c0ec85dc892f 0x12960ec86148933)) (q (w 0x13aa26cc0890719 0x12c05244ab8956 0xfc607283f08acf 0x160a1e9c3e107a5) (w 0x74214456989c2 0x11a419946e38036 0x1ee60ec82288667 0x144a3ddc4010905))) (q (q (w 0x12a427a45138e06 0x1c0e10587b08953 0x15823d8c13102b1 0x111c11484a98952) (w 0x1c0e0c287028ac3 0x2823dec18508ad 0x21c1c847bf8036 0x8943ab81ba8f83)) (q (w 0x15562b185548f87 0x5240ac47c589ce 0x5623e4c1450f8f 0x6140fb47cb8216) (w 0x15462c385508f9b 0x1f160fc87c50831 0x147a3e7c4ab03e9 0x1f4627e851f8afe)))) (q (q (q (w 0x14323e9c2370602 0x8dc14384fd0afe 0x1d261d087488a1b 0x1f5631481670b71) (w 0x1f523ebc35b0905 0x1f523ecc15102d2 0x10b424847d58d8e 0x95c1b082448fb7)) (q (w 0x111a3eec353069e 0x15e42a147df885a 0x1f8e12e82d48fc3 0x9123f2c3a3071d) (w 0xe8c1c547e78746 0x1efe3df81588fd3 0x2823f5c01b02b1 0x34c0bb47ed8776))) (q (q (w 0xd841b282448fdf 0x1fce19082448fe3 0x12023fac3a10fcd 0x21c3f647f786b6) (w 0x1fee165834c8ff3 0xb423fec3c10141 0x1fb63f687ff803a 0x200616a801d0ff9)) (q (w 0x106a401c13302b9 0xba43a748058aaa 0xb3e17582ce8e9f 0x724403c10d01f1) (w 0xebc3494809839a 0x160c248480b8cea 0x1ecc27e480d895a 0x343d9c2370002))))) (q (q (q (q (w 0x1a4021803d0022 0x1ed2008c0a900ce 0xfb2021c17b0306 0x1e2620080e50f12) (w 0x203e33f83af0d39 0x18ca408c0870141 0x173a409c637075e 0x73240ac5cb075e)) (q (w 0xeb433748178322 0x19d21b4c3690ce2 0x80a342c6850762 0x11b437448198322) (w 0xec4344481b88de 0xec42d5481d8cf2 0xec430e481f8b5a 0xec433d48218c36))) (q (q (w 0xeb432548238d16 0x39431548258c92 0x6ec0de81850d6a 0x8a427784ad09ae) (w 0x1a1c1d68694895b 0x18741d6861e89af 0x17341d685ce904f 0x18540eb85c29053)) (q (w 0x75c07285d49057 0x20ae0dd81bf1056 0x20b621683990921 0x20be34583ad0d31) (w 0xf42418c0bb0141 0xc241a743d187c2 0x20d6195845e9067 0x89a41bc307071a)))) (q (q (q (w 0xa5416647338e66 0x1894126861b0e9e 0x20e61238623079e 0x1d5e0dd87570451) (w 0x1f520c5c18b0195 0x119241dc15f02b2 0xfd41e9483d8322 0x210623486ec907f)) (q (w 0xdf4421c52d0b25 0x79c0344845892a 0xa043d941e7801e 0xe3400e838a8503) (w 0x212610b8224908f 0x14aa3aac7550449 0x105a295c37d101a 0x9d400a480d885a))) (q (q (w 0x8dc39a851a9097 0x146e135831505c6 0xbd617e82f50f65 0xbf61b6836b0489) (w 0x1cd60d481b103f9 0x12523d9c7cb02b9 0x9fc16847cb8b26 0x170c0f28482909b)) (q (w 0x2de05b80a2909f 0x284428c01d0e0d 0xb9e14482e690a7 0x32c20181710889) (w 0x8dc28285370976 0x124418d81a1042a 0x100e2ad85830916 0x89242ac19108c1))))))) (q (q (q (q (q (q (w 0xb420cfc213033e 0x67c2464857852e 0x1ec050419f8426 0x2da42dc0a710b3) (w 0x814100485d80b2 0x218609a881890bf 0x178204dc04b0135 0x12341cc8205012e)) (q (w 0x166429440978916 0x161c2c94599892a 0x218e24a85938b0a 0x141c11b48658916) (w 0x219e03685c28a0f 0xd3a434c5830919 0x1d7c2a2486b80ba 0x10042a2c3eb092a))) (q (q (w 0x1743ee475f8c52 0x16c2e1486d8c46 0x21b611f886c90df 0x16442b984a508fd) (w 0x10a41e283eb0a82 0x18a421d8401028e 0x119c194834d048e 0x21c6312823f0c46)) (q (w 0x10041f586e50905 0x1242372c6250c52 0x165c24a48738e7a 0x18922b1c5630b2f) (w 0x1cbc1f5475f8ebe 0xb5c31484010e5f 0x1fc41a6824705a2 0x18b4438845f078a)))) (q (q (q (w 0x8fc215862310da 0x98c16a486d8c4a 0x1fc41a6486d90da 0x14a2438c23f0c46) (w 0x164c24848758a72 0xe642f04877892a 0x21ee1e2875e90f3 0xf142a2487d88be)) (q (w 0x10ec20081470852 0xebc11f86230c52 0xe4c201487f8c36 0xb642d180c10786) (w 0x156c22182d705ba 0x10041f585410b22 0xd5431085fd0c32 0x18b4126887e8a83))) (q (q (w 0x186c13088710c3a 0x21b6312861f10da 0x21b2438c0b900bd 0xa6413047c18f82) (w 0xc17a486d869a 0xd0c19f8405072e 0x160c293847d0916 0x16542c885790ae6)) (q (w 0x186c24a824d0b1e 0x18842fe86190532 0x189431684670856 0xe20f845f0c3e) (w 0xb2416b80b90785 0x25c2c285870a2a 0x186c1268019003a 0xc1ad85c30532))))) (q (q (q (q (w 0x9fc215861f104e 0xcac197832908ce 0x189420f845f0c5a 0xca4436829b0c3a) (w 0xe3e0841f08be 0x137a00cc0a70141 0x6ec2cd809789f6 0x29c05142f5892a)) (q (w 0x10162c387ca865f 0x123220fc4a50df5 0x7da28ac4950b26 0xb4430d45278422) (w 0x164e0fe86168b0b 0x10441fc81c301ed 0x33421d46fb879e 0x188c11f834f0df6))) (q (q (w 0xf3c22f84650652 0xa6412f46fb8006 0x51c208842907ee 0x10ec1e787c1819a) (w 0xc311823f0df6 0x1bee130834c8007 0x11d243fc3550699 0x220e31188818352)) (q (w 0xd54126834f0c39 0x15cc2a1848307d6 0x165402585910af2 0x129424a82f50b1e) (w 0x252442c4010c2a 0xe6403885e10166 0x111424881f70d8e 0x13ec2ad858309d6)))) (q (q (q (w 0x12542c7859b0b22 0x64430b821b041a 0x18b42008885031e 0x5e4441845f078a) (w 0xebc3128629056e 0xac421b82d10c36 0x188c12282ad056a 0x107a10dc42b0006)) (q (w 0x71a20fc40108ce 0x33c20f843781f2 0x118c31681ad08ea 0xb4430d83af0436) (w 0x189431482b1055a 0x86e3118003048a 0x107e0e380cf01f1 0xab410d838b0c3d))) (q (q (w 0x188c0018245056a 0x117c44084648437 0x86c441c3cf1103 0x164a001c6230006) (w 0x178210dc205041a 0x1bac241459380fa 0x221630a81dd0dd7 0x28a382c7050929)) (q (w 0x170a1a4c349077e 0x1b1c0f288878182 0x15cc22284831113 0x9841a8488b8ab6) (w 0x100c05f8878911b 0x110c222826b0d8e 0x163c2c8855b1116 0xebc1a483c3092a)))))) (q (q (q (q (q (w 0xc2430f82d10c36 0x100431085fd0c32 0xd2614e86250c52 0x8dc29d857f09f9) (w 0xb6c23683cd10f3 0x151c22186df07d6 0x164429c855b0ae6 0x100419f85250a52)) (q (w 0xf343974525849a 0x168c29b82dd0a7a 0x8dc2e180c10a0a 0xd641ab835b0786) (w 0x2084126852506aa 0xd2430e82d10c36 0xa7415682b50562 0x112c31085fd0c32))) (q (q (w 0xc179842b0826 0x189431686290802 0xe6405a85e08693 0x209c168827f108a) (w 0x187c1e182f3060a 0x91418f8321060e 0x149631183490006 0x14a619f875d1115)) (q (w 0x10a41cc827f0a55 0x2f41e285e10f0a 0xd641ad85c30a82 0x149430d824d0a52) (w 0x10041e1843b028e 0xc14413861d0c52 0xc7c19083070c3e 0x18b41a48623048a)))) (q (q (q (w 0x10ac00182f30c4a 0x14a638284428a4b 0x10ac314840105ae 0xc1c18288270a4a) (w 0xc3118349048a 0xfaa1a4c6250c5a 0x3042d145258802 0x151e13f84288a83)) (q (w 0xe3a397c0f307f1 0xad4447c4290036 0x22461838245055a 0x187a280c501046d) (w 0x97c1fb48919122 0xff244ac3ff1127 0x138a37fc3f70dfe 0x138e0fc8405880a))) (q (q (w 0xab4214801b0149 0x188c182834b048a 0x7fa44bc3cf0006 0xc2c00141b18362) (w 0xf3c37f889706de 0x10ea44cc3490c46 0x225c44c823f0f82 0xd2431183cf0dfe)) (q (w 0xf3c00186231122 0xa6416840038692 0x1d3c14582d08693 0xa3c3f447c1848a) (w 0x103a448c61f0fd3 0x141411b440f8222 0x225e0f285c28a0b 0x1b923bcc28b0ef1))))) (q (q (q (q (w 0x22041e2862d03ca 0x17444246e58c46 0xebc372824706a6 0x1894314862d0802) (w 0xd541b385c31122 0x9143bc861b0df6 0x9342a246e58c46 0x10041d687c10c36)) (q (w 0xf1431286290c5a 0x1b9430e86231102 0x151631182451122 0x1b960f280ab0449) (w 0x14c23e8c7d1046d 0x22c1c845318a72 0x145e2b18516910b 0x18a22b1c86d0845))) (q (q (w 0x1bea448c6250dea 0x1d7a44cc82106c2 0x1894316889b849a 0x120a44fc61d113b) (w 0x185425281bb0676 0x47414c84269143 0x64430b820d03ea 0x15cc26f84eb1142)) (q (w 0x163c2cd859109f6 0x1d7c3148401092a 0x186c26fc1790c4a 0x18743168003113e) (w 0x13ae22f83c508c6 0x109427dc01f0845 0x228605c80a2913f 0x21ec44f48a380ae)))) (q (q (q (w 0x2296312861b049a 0x229e21883970915 0x15fc2c184fd046e 0xd642c7853b0b22) (w 0x137c4488495079a 0x112c31085fd0c32 0x28a26fc6290826 0x36c0e344fd80ae)) (q (w 0x11fc1f681cf094a 0x16442bc85730a86 0xf1424a858f0b2a 0x100445284df08ca) (w 0x18b418980030c52 0x13ac2a284670c4a 0x1c405244df8c3a 0x101620281f68a87))) (q (q (w 0x119222cc4590ac5 0x91c43e845910f6 0x15140018361069a 0x149431444598c5a) (w 0x79443745638c4a 0x116426f4595894a 0x186c126887c88b3 0x137e31283a10df2)) (q (w 0xb5c16e85410785 0x145e28b82c88a83 0xb741e180bb0b45 0x934314851705ae) (w 0x1be413f861b0c4a 0x1514275832b0716 0xcae30e84590c3e 0x1874195832909bd)))))))) (q (q (q (q (q (q (q (w 0x116430f862d0a8a 0xe8437c86fa8657 0x116430f832b06c2 0xe8437c432b8a8a) (w 0xb4226fc82708b3 0x21b4213801b0ffa 0xcac44c84df06c2 0xdfa195c5450006)) (q (w 0xd3226fc4951086 0xf3c27d44eb84ba 0xc19584fb8ede 0x145e0f287548657) (w 0xcac001845d113d 0x210e3af862c8a8b 0x21b616b82eb0d99 0x1644123855b05a6))) (q (q (w 0x1254316858f0ebe 0x187444e861b0c52 0x11841e288270c4a 0x188c12283230a8a) (w 0xf9c0d645458656 0x11d61f38474835b 0x10ea208c3e30821 0xf9421c443b87ca)) (q (w 0x4a606281288873 0x952206c3db0819 0x8bc1434255845a 0x4ae062812a850f) (w 0x61a239c3df08e5 0x30c0744187818e 0xc06118830081d3 0x3b2093c0c5024d)))) (q (q (q (w 0x30c07540ed8186 0x3ae11682528187 0xf22129c0c90795 0x3241e643c98192) (w 0x62606381888797 0xa021e6c2310a35 0x127c0004281845e 0x12862508000893f)) (q (w 0x32a000c49b0001 0x12d4065449b8966 0x12d625b80ca8967 0x422065c4bb0195) (w 0x13540d141098986 0x12de27f82368347 0xeca11bc503046d 0x166c24a43b38a6a))) (q (q (w 0x68e2c381a2892b 0x422257c579095d 0x14e425841098af2 0x12ee2bf853a8963) (w 0x131225fc57f097d 0x160429044c38afe 0x62c08000898b 0x12da259c5810965)) (q (w 0x15c425a44b78b02 0x13562b88500896b 0x142a11bc559046d 0x14dc28e44ff8a6e) (w 0x127e29b849e8a03 0x1322281c5370a09 0x13b425044c989da 0x94e11982528943))))) (q (q (q (q (w 0xf2a1e4c2330791 0xf6412943cb8466 0xf261ec83c884a7 0xf521e5c3d90795) (w 0x6c3c843d587c2 0xc14183854489db 0x1416311832b048a 0x142e1ac83570a05)) (q (w 0x1d6c29e851b867e 0x18b43af874d0796 0x104c22586190c42 0xcac282829d05e6) (w 0x18743e0861b049a 0x8fc3128623104e 0x1de430d451d8a0a 0xbb43664521875e))) (q (q (w 0xa4c211453585ae 0x1cc140429388ba 0xea41be837f0bc2 0x1ce2fe86210726) (w 0x89424384890805 0xc6c03983c3014e 0xd442ca848308fe 0x1d7c123824b049e)) (q (w 0x18841498461078a 0xa7417985fd0c32 0x1f2c29686e10802 0x1d3436a849509f2) (w 0x14842cb878f0a6a 0x213a039c6250c52 0xb32125c35506ce 0xa2c3af824f848e)))) (q (q (q (w 0x1cc230861b078a 0x1d3436a824b0526 0x165c3c785350802 0x1ce29086250c52) (w 0x11fc2ca845b0949 0x92c0398467035a 0x18b4200874d0daa 0xc11f86250c52)) (q (w 0x1474282832b0a42 0xf1442140738c3e 0x20e4410828f0846 0xa3c30e87c10846) (w 0xc31180730612 0x1ce282823f0656 0x1ce039800309f5 0x110a125c0b90b85))) (q (q (w 0x189c2008293885a 0xc6e314862d00e6 0x11fa201c0750a4d 0x15cc222848d043e) (w 0x1f2c370878f0eca 0x25c415445b8b2e 0x16423f86150afa 0x1c9c025859500ba)) (q (w 0x1004216845b104e 0x18a4316817908ce 0x18941e8846508be 0x1cc3138623048a) (w 0x165c3c7831a8a0b 0x1b1a18dc2d70c4a 0x222c222835b110e 0x165c37083c30f1e)))))) (q (q (q (q (q (w 0x18b421684010636 0xc7c30e88270c52 0x18942828321060a 0x188c12280730c4e) (w 0x7dc2b4848c8637 0x10b40448617041a 0x1c40bc84670c52 0xc1c41b846508be)) (q (w 0xf4431182450636 0xb4218dc0730c4e 0x82c1124505851a 0x14860f288488a3b) (w 0x8a2293c26b0dd1 0x1b84277453783ca 0x123c369837e8a73 0x1b843e585830a5a))) (q (q (w 0x151638284468a77 0x72a0f9c1f30835 0x73c252859501b6 0x9ac133848307de) (w 0x5c4251830b0a0e 0x11b4221844502da 0x156c2b986f108de 0x1884370859708b6)) (q (w 0x156620085fd0c32 0xebc30d82e50a09 0x18b4440842d0ab2 0xf44311861f0c52) (w 0x8fc03986270c4a 0xe3a282c31b053a 0x208438245598522 0x32a2b4c2e50a6a)))) (q (q (q (w 0x1114285816d02e2 0x116c2ad888b08de 0x17f430c86210dc2 0xa2614482d08ae3) (w 0x21d41e18355067d 0x208412687130ae2 0x18742b482890c36 0x10b417983090802)) (q (w 0xe8c44086290c5a 0xc6c11f829d0a0a 0x189c31283d10c46 0x1c4050431b80e6) (w 0x15a603d80928a0b 0x11922bcc3211069 0x186a191c4610646 0x15542cb457f89d6))) (q (q (w 0x16063138629101a 0xebc18288470c3d 0x209a2c3c61b1042 0x20322c7c307060a) (w 0xf1414284910f42 0xe9c2bc861f0f0a 0x164621683930742 0x224c23383ff08b5)) (q (w 0x18b42c083c508be 0x166e3148627085a 0x18541ff81c307f1 0x5e402582f508b6) (w 0xf14191845f08ce 0x166c1a785950b02 0x18b4423861f050a 0x18a430d8591085a))))) (q (q (q (q (w 0x189c18d8623048a 0xf142c046d380e6 0x1c9c12f86fe8e4f 0xc1c182861f050a) (w 0x189c18d861b0c46 0xa142cd477980e6 0x211c369861f06c2 0x189c30d85910ef2)) (q (w 0x188c122831b00e6 0x1e1443b459b8c52 0x1de61c983a70da7 0xbac3c8c6c7088d) (w 0x156c426883585ae 0x20de314842d0dc2 0x102c421c2150945 0x14fc233845b091a))) (q (q (w 0xf14129845f033e 0x13bc22585fd0c42 0x16020cfc6e10b06 0xf0c053819f106e) (w 0xfa4370855b106a 0x18a421687790c5a 0x21342c0419f8c4e 0xef4194845f078a)) (q (w 0xf043b3419f833e 0x123423c82248ef3 0xa0c08e85710436 0xf1422e87270832) (w 0x160c2778629085a 0x189c2cb85550dc2 0x1e141134283814e 0x30405e85718d8e)))) (q (q (q (w 0x91c19f835b0b86 0xf0c05382830dfe 0x13bc2ad875b106a 0x187c30e86e10e9a) (w 0xc1c1908305063e 0xc6c2cd819f05e6 0x10b43168623048a 0x67e31480730c4e)) (q (w 0x189c30d85910b0d 0xe8427588268507 0x1dec4134587864e 0x16441b084ea8b23) (w 0x67c2c782830b0e 0x91418d80730c52 0x91c37f419f8c46 0x160428c83c50592))) (q (q (w 0x282141c6230e26 0x1024374458780f2 0x1e3c223458f8816 0x91c1e286fe8b23) (w 0x1dcc2a782c9082e 0xbb436384470ab6 0xf1420b459b85ae 0xbcc2c188810a9e)) (q (w 0xea43c2852b0922 0x1dce11f86230726 0x1b1c0f282dd0ac1 0x2f405f85c30b46) (w 0x1b1c1134561814e 0x12442c680bb09f2 0x15842f087850732 0x166c3b983c3014e))))))) (q (q (q (q (q (q (w 0xa14314862d085a 0x189c0cf831b0c46 0xea4369456180e6 0xe6443b459b8726) (w 0x8a2369c5e10f0a 0x1b1c0f287738a72 0x20de05e80bf0b86 0xf0c053862d0da6)) (q (w 0xb94314842d0b36 0x189c0cf85610c36 0xf1444a456180e6 0x2540d780468b37) (w 0xcf424640478122 0xe6410b88768123 0x9fc1428584812b 0x1bfc1798716835f))) (q (q (w 0x203419ec3c51102 0x1c4c2a88875035e 0x18a4311861d0f96 0x960128046835f) (w 0xd9c1da83bf047e 0x2542f081af00f2 0x67c11f831b077a 0x18a4216856106aa)) (q (w 0x120a04ac0730c4e 0x118a0d7c2290dae 0x36c1fd456185e6 0x26a1fdc24707fe) (w 0x48c374409b80e2 0x18a421688768b0b 0x5e437e46d38c4e 0x151621685448dfb)))) (q (q (q (w 0xb5c17686290d8e 0x21360cf80730c4e 0x94c16d8287082d 0x128c29f85110a0e) (w 0xe6c23c816d0886 0x123411381e303be 0x17843c288490922 0x10b42fe86190c42)) (q (w 0x5b440d848c8a23 0x474223821b02e2 0x92420b8419057a 0x1bfc30d83c508ba) (w 0xbcc19f8247059a 0x186431086230716 0x18a4216862d0bfa 0x9fc19e85808493))) (q (q (w 0x154430e86230492 0x1b842ad87cb0eca 0x926313871310ea 0x170c05380bd0a21) (w 0x9241aa835b0786 0x15443b284ef0ab6 0x112c30e87cb0dc2 0xa7411f831b07d2)) (q (w 0x67c04a861f0746 0x189c314884d0c5a 0x20c30b424980e6 0x212411285e1041a) (w 0xcf40558592867b 0x9fc393433d83ca 0x924184838b1102 0xe8c11f80730c46))))) (q (q (q (q (w 0x1ce0cf80950c3e 0xebc30d82e50ee9 0x208204ac61f104e 0xaa4172838b0612) (w 0xa2441042498746 0xc24148838a8513 0xe8c12482890523 0xc6c0cf8073012a)) (q (w 0xe0417f828080e7 0xb2204ac3af06fe 0x15c036419f848e 0xa06431848e8493) (w 0xbfe1c982898f0a 0x9143158469074e 0x226218dc0730c46 0x914190831b0fda))) (q (q (w 0x13e4112431b8c46 0x164e3a3837e8a23 0xc6e31683b70635 0x27c123804b0689) (w 0x114403883c50dfe 0x206e31182fb06fe 0x18ac316846905fd 0x188c12283a700e6)) (q (w 0x209c1d7857e85ff 0x10ac44f457f8c3e 0xc6c2bf82fe909b 0x9141d08321064e) (w 0xa1429542ff8c46 0x164c247431b885a 0x206a193c21100ea 0x160c3ae87410f32)))) (q (q (q (w 0x163427c822a8a57 0x100c227837e8b27 0x144c1644403891e 0x5e422a444f8886) (w 0x144e3e5853b0f6e 0x10ec0a38547089d 0x1004126889f0856 0x186c314862507a6)) (q (w 0x14f4123851a889f 0x11441e283c90dfe 0x1f2c38987b710ea 0x14ac247451b87d2) (w 0x18b42348399042e 0x146c2c188a68a57 0x1884311844f0dc2 0xbec20986290c32))) (q (q (w 0x18b4039862b08d2 0x1e3c366444f85ae 0x14ac24786250b16 0x11a43148399042e) (w 0x114049452b8c5a 0x89c0f282050b86 0x10ac21140938452 0x1144245827f078a)) (q (w 0x1d043cc876506fa 0x185a29dc4ef09e2 0x89c049820d00f6 0x73c12484a48127) (w 0x11442c86170e52 0x168c04980af0b86 0x178429c83c305d6 0x113c17586c70a56)))))) (q (q (q (q (q (w 0x188c12283c305ae 0x1cc315862905fe 0x79412540458c5a 0x2ec29d86c70456) (w 0x2d42f087850732 0xbec2348045014e 0x18a4039862b0c5a 0x85c39f848e808b)) (q (w 0xd32049c4690732 0x67e1798375033e 0x10ec0a3821b0919 0x5e41e2889f0856) (w 0x11fa10dc45508a2 0x84c10a84310b1e 0xd3c247848b0b2a 0x146410d82f3033e))) (q (q (w 0x1c4c2b985830f6e 0x188430d86e10f96 0x91418985fd0c32 0x18ac23486290c46) (w 0xbfc1e182d700e6 0x9260568092833f 0x10a4125c1470875 0xf4c252c423089f)) (q (w 0x14ae1a684eb0596 0x73c2ca81e510cd 0x8142b486168a77 0x14ec29c82230e52) (w 0x9242f0852b064a 0x67c17585a30d8e 0xbfc31182450786 0x18ac022861d0c52)))) (q (q (q (w 0x170a022c62d00e6 0x163406084f90a42 0x85c049848f0d8e 0x24e05384690732) (w 0x29c04988370bc1 0x1cc315862d008a 0x1bfc31240458c52 0xc964498624833f)) (q (w 0x186c141c2850505 0x156c20088350c4a 0xf0c16b86e108b6 0x1cc315846905fe) (w 0x189c314842d0c5a 0x1cf42494521808a 0x1e14363822b0732 0x2d405d81e50bc2))) (q (q (w 0x148405380b90b86 0x1143138469085a 0x18a4039862b0c5a 0x124e02580a2808b) (w 0x79442045218682 0x15cc3ae85208a57 0x18b40f284690902 0xbec1b585c306aa)) (q (w 0x91402283610c3a 0xefc039862b0c46 0x12842a64045808a 0x166c23e4521881a) (w 0x1e54406453b88a2 0x151e23483c70dbe 0x7222a6c5390679 0x108c313456980ae))))) (q (q (q (q (w 0x1e14246842b085a 0x67a040c3890102 0x67e3118247049a 0xb2413f8081071d) (w 0xbcc22883c5033e 0x160c2b58519108e 0x186c370874d0e26 0xb5c31684690c52)) (q (w 0x1bfc1e386248103 0xb2c31383d50b02 0x18ac311827f052a 0x67c043838e833f) (w 0xf0c039862b0102 0x206022861f05fe 0x1e020cfc303108d 0x2d42f088491112))) (q (q (w 0x18a431686e109de 0xe2416842cb814e 0x189c21685148713 0x187416580808a2b) (w 0xbfc3118245033e 0xe32040c0450c3e 0xc7c1b585c30a9a 0x914022861f0102)) (q (w 0x11631682ff0c46 0xf1c16882990c4d 0x1b3c3c7856310da 0x11a423f85730af6) (w 0xd341a782470b2a 0x209c2bf86250802 0x187c1d7861b0c52 0xb2e05c87368103)))) (q (q (q (w 0x28c1a5801d05a9 0x24c2f0436b8142 0x18a4040836b016a 0x187c41383af0c36) (w 0x24e1e088568103 0x67c410836b9022 0x2082040c62b0102 0xd8418f88270ef6)) (q (w 0x91403980450102 0x11631682ff0c46 0x1ba2040c399064d 0x145a0cfc4330862) (w 0xbec30e42ff842e 0x129614a84a4864f 0x100e1cc80750805 0x8a428bc4a90891))) (q (q (w 0x85c39f882c8ac7 0x145e28b82268af7 0x2f436385370b85 0x7fa29bc0bf014e) (w 0x1b5429d457f82f2 0x14ee448874d0ad6 0x9522cac2851089 0x1641a74255800e)) (q (w 0x276038809c8b37 0x1dba39bc2f306f9 0x41423f473f823a 0x122a3bdc40b0892) (w 0xc3c1a64795885a 0x208602c83509037 0x108a12ac2550591 0x16c1a8482d879e))))))))) (q (q (q (q (q (q (q (q (w 0xa8c15082c8906b 0x211614d838e906f 0x10cc223813f0919 0xf24229819b0196) (w 0x11f420485030a7a 0x15ac23488410ef6 0x1f2c3b2874d0daa 0xc02427c5970f1e)) (q (w 0x216622984510076 0xc2442348678f32 0x21be123835090db 0x21de15382a1082d) (w 0x188c441823b0655 0x1f463e8885890fb 0x10ea3cac4690f29 0x10a400181470472))) (q (q (w 0x1b6a001c3cf105a 0xfe2444c24707fe 0x652445c3fd04e6 0x1fc1004195834e) (w 0x8a2449c13500ff 0xc343f4489589de 0xa6c1c54899847e 0x17841088280913b)) (q (w 0x18b42348393074a 0x2294186889c914b 0x18ac44c80450476 0x189429a83c2913b) (w 0x1e3c29d851b06aa 0xa7431480b50b2e 0x18643108623008a 0x104c31684690576)))) (q (q (q (w 0x146e30e861f05f6 0x1f2c2b587650435 0x11a428d82390e9a 0x18b430e861f05f6) (w 0x11a4040851b8bc2 0x18b430e861f05f6 0xdfc0f8848e8a77 0x15ac296876508aa)) (q (w 0xe4c0f8c74d0f96 0x227430f82fb0a76 0x18b431584690c3a 0x10b4106848c8a77) (w 0x18b431584690c52 0x14ec31387cb0eca 0x222419f453b8c2e 0xd5c18b889108fa))) (q (q (w 0x12342478431073e 0x1cc13286190c42 0xfdc31243578c52 0x20e4444c24d07fe) (w 0xb6441b8443048e 0x18643108485073e 0xdbc03982650476 0x5c40f18728890b)) (q (w 0x229621f847e913b 0x141c25181df0446 0xd5c21984310736 0x1864310848d091e) (w 0x18a403982650bfa 0x1ca423c844486af 0xe7428384a302da 0x11b40cf8491090a))))) (q (q (q (q (w 0x83444e835708de 0x1b543b285190f1e 0x1c4c2cb84f90eb6 0x18a424a874d0f96) (w 0x18b42fe86190c42 0xdbc03982650c3a 0xf14123888886af 0xb6443b88370886)) (q (w 0x7e40478226890b 0x141c251812302da 0x123418e8485073e 0x1cac106889d0da6) (w 0x14643c78629085a 0x13e425585510eca 0x12543e587130b2e 0x186431083570c4e))) (q (q (w 0x99430e862d0bfa 0x185c29d836f00e6 0xd5e44d8624811f 0x2202242c20d0da1) (w 0x9fc39b483785e6 0x128a39bc00310fa 0x1cac222813701fe 0x14fc44f842b0876)) (q (w 0x10041e283cb07de 0x1cdc3128357049a 0x18b42fe86210826 0x8e422586170c3a) (w 0x23c30f853b00e6 0x1d94296874d0fc2 0x18a42cb878f0f96 0x10b40f983809113)))) (q (q (q (w 0x222431386d3050a 0x14b4047861f0c2e 0x7ce31487cb0aa2 0xf2c1ab830b10f9) (w 0x112c30e862d0826 0xe54281853d0476 0x7cc1cb86190c42 0x1cc132808f0c3e)) (q (w 0x48c06543578a76 0xa14216872b0836 0x17f444e83570c4e 0x125427c86170c5a) (w 0x18a43e587650aa2 0x186431083950a06 0x23c30f81f3072e 0x23e29d807304ca))) (q (q (w 0xcfa0f9c3c5106d 0x10041924357849a 0xf54216845b07fe 0xc9631584690c4e) (w 0x144c1c983990a35 0xc9444c861f05f6 0x23c30e82bb008a 0x18b431584690c52)) (q (w 0x146e44b8840864b 0xb2229dc35506da 0xe2c427827f066a 0xf1422882f305ee) (w 0x111c1fb842d0862 0x9bc36686c70c4a 0x188416b82ef04f2 0x15ac30e85fd0c32)))))) (q (q (q (q (q (w 0x1e3c38985190e9a 0xbde31684690b2e 0x3042f086c70f01 0x14aa19ac0a7017a) (w 0xbdc1e1452b86b6 0x14ac2e183350a76 0x123a17bc62d0c3a 0xbdc1c983a50f0a)) (q (w 0x11a431487cb0eca 0xbde192862d0c56 0xf0c21682ef0f21 0x86c1c986270a82) (w 0xbdc30f82fb0a26 0x14ec29585c3066a 0x18ac23483250472 0x15ac047861d0c5a))) (q (q (w 0x1e3c3e587650e9a 0x1b9210dc6290b2e 0x15c217bc5e10f0a 0xc962d185e1015a) (w 0xc9619282f7110d 0x126c2c084bb04a5 0x12443138215050a 0x11b4312819f0e6e)) (q (w 0x1bb4200840b08de 0xdb42e181e50906 0x17f430c862106aa 0x14b43a686d50c5a) (w 0x112c31487cb0eca 0x189a19ac07304ca 0x1c9c1fb452b885a 0x100413f86250db6)))) (q (q (q (w 0x79419e8483071e 0xdb4138827b0b86 0xcf6039862906aa 0x189422386db0a55) (w 0x9e413786cd0d8e 0x14ae03982d705de 0x140c111816d0195 0xe54244840b08de)) (q (w 0xcd424186ed072e 0xcf42e1861f03ca 0x18841e1835506da 0x13e431685fd0c32) (w 0x18a43a686d5092a 0x88a19ac07304ca 0x11b40cf81e302e2 0xcf6248848f08de))) (q (q (w 0xa142ca81f31019 0x189a0f9c7cb0aa2 0xe9430f81f31126 0xe4c19e82050f0a) (w 0x17f430c86210c46 0x1d9424a84f90c5a 0x8ec04786290f96 0x23e10d807304ca)) (q (w 0xcd4192c5370649 0x18b410d852b011e 0x165c3c7849509f2 0xbec289408f8c52) (w 0xe14441421b88d2 0xf0a001c6230006 0xf0a19ac27b04f2 0xf141b384230562))))) (q (q (q (q (w 0xbcc2a684510b86 0x11a414787e9071e 0x1142244c74d0ad6 0x189417983f7078a) (w 0xbbc13786cd069a 0x1fc419a83c305ae 0x1e3c1928489008a 0x1d342cb84f90ad6)) (q (w 0x23c3118629092a 0xcd6316862b08d2 0xd361aa83670a35 0x13fc1c7827f04a9) (w 0xb5c30b80cb0106 0x84c200840b0812 0xf0c1068785042a 0x10b4192848d08b6))) (q (q (w 0x1d9428c834d0c52 0x12543e5871309f2 0x17f431083350c4e 0x18ac234808f0662) (w 0xe9414442558c5a 0x18ac23482550726 0xdd404a42558c5a 0x114401382f906f6)) (q (w 0x11241e282c90812 0x168c3638423048e 0xbb415882a91036 0x18ac2fe8621047e) (w 0x206a013c2d70c3e 0x189a04ac23b04de 0x14d401386250506 0xf0c16b8095008a)))) (q (q (q (w 0x14b428c878f064a 0x165c1a684f90ad6 0x12543a687cb0e26 0x18ac234808f0c52) (w 0x9e12a861f0c5a 0xa0e11d825b1035 0x11414183d3113d 0x189c3c2842b0752)) (q (w 0x1d943ca848f0916 0xe4c31487cb069a 0x18ac2348255004e 0x14aa013c08f0c5a) (w 0x14e419242558e0a 0x18a412a82898786 0x9c03983650c5a 0x96c43d4255811e))) (q (q (w 0xc243628881048e 0xd9411d862d0c46 0x224c30b42c980e6 0x189c19e8205041a) (w 0x1f2c0f984f90eca 0x18643108623092a 0xeac1c982650bfa 0xb2430f82390476)) (q (w 0x954039862d0c52 0x1daa013c08f004e 0xf24228408f8322 0x9560c881c683e7) (w 0x92a164c11d03e9 0x92e2118429056a 0xcd625a84c70251 0x2821bac0871089))))))) (q (q (q (q (q (q (w 0x3dc1fc437b8166 0x72c0d281968913 0x83411244ff839a 0x146610682268a27) (w 0x49e24d84c3024d 0x146e3a6856b08a1 0x112295c12903f1 0x26a29ac23b047e)) (q (w 0xbec1ab409b814e 0x21e412943578b32 0xabe15782448a77 0x13ea2a0c19103fd) (w 0x21e41e5454d8856 0x1606185845e8ae3 0x16561e584bb0935 0x100a127c27f049d))) (q (q (w 0x93c1be44038422 0x1b1e3ae8741067e 0x62366c25d07ed 0x95c40d46e580e2) (w 0xe241c747058476 0x123a1c4c2950df2 0x12dc284472788d2 0x5b40b884a28a13)) (q (w 0x101c07083ec8e6f 0x1b1e17d86c6880f 0x11ca3c8c19b0311 0x2da2b6c5030ada) (w 0xa1c40640b780ae 0x206e0458860850f 0xcaa41bc28b0599 0xcae3118245060a)))) (q (q (q (w 0xb54422c01d0141 0x21e63ff80a0909f 0x1fca231c46708c5 0x7c430b42ab8556) (w 0x5e423041f18436 0x185e0c287c28437 0x1fce1fb827b0dfd 0xd0243dc2b10489)) (q (w 0xc9c1c1434185f6 0xb44169827f04ba 0xddc19f861c864f 0xb4c193824704ba) (w 0x2082193c53110ea 0x29c2c3436386c6 0x208617d833e86ef 0xa2c2c187950c4d))) (q (q (w 0x9c430e80450d8e 0x1d3c38f82d104ba 0xd5431486230a6a 0x18b423488910c5a) (w 0x14d43a783c306aa 0x9c30d80bf0c46 0x1cc138871e8d8f 0x1d3c1e186c70c56)) (q (w 0x186c05f86230a6a 0x1c4a363c61f004e 0x18ac2348891064e 0x1d3c38f827100e6) (w 0x188c013861b0a6a 0x1d52193c3550c5a 0xc9c363487d88d2 0x14d43a783c30c3e))))) (q (q (q (q (w 0x9c30d80bf0c46 0xb9c1388044864f 0x1d3c1e183270e3e 0x186c05f86230a6a) (w 0xf3444842e7804e 0xcf41be8431090e 0x160c2988449088a 0x1c4c0af84ef0ab6)) (q (w 0x189401a84010dc2 0xb4412c827504fe 0x17f430c86210e3e 0x9c30d85350e9e) (w 0x18b4314802b0c46 0xe94022861f04ca 0x2fc17383930752 0x2fe1a6862c8057))) (q (q (w 0x1bfc166828b07a9 0x166441042758472 0x9d62258275048e 0x170c05781e50ddd) (w 0x2fc30e827505fa 0x14d43a783551122 0x11a431180270c36 0x1d3c16942758c5a)) (q (w 0x188c013861b0a6a 0x18b423481f08517 0x114382861d05f6 0x9d41e183930752) (w 0x186c29a874f0896 0x1f542d18623004e 0xc2c44041f18c3e 0x91c12c875f078a)))) (q (q (q (w 0x18ac03987770516 0x186c29a874f03e2 0x18b40158623004e 0x9d629c853683e3) (w 0x7c6316862903e2 0xd5418b87170c39 0xa8c1cf80bf07ee 0x111c3ca86250786)) (q (w 0xffc20084090a6e 0x13bc2ad858310ea 0xf54370871308b6 0x1864310844b08d2) (w 0x9c30d85350e9e 0x10b4316808d0c46 0x2252046c6290c4e 0x170c37080af03ca))) (q (q (w 0xf0a05fc62d06da 0x18ac03980bf04ea 0xdbc1d28389011a 0x18a43ea862d03e2) (w 0x14d43a7802b0b46 0xae31180270c36 0x178430f83990501 0x18b4234802b0f0a)) (q (w 0x2fe28a8628811b 0x92c022825907a5 0xe2414a83a3059a 0x1e14234808d017e) (w 0x14d43a7844b0c5a 0xac31180270c36 0xf1441c875e808b 0xbda001c003094a)))))) (q (q (q (q (q (w 0xac1b685c30a72 0x18b4022862b00e6 0x1d3c1d58288811b 0x188c013861b0a6a) (w 0x11431580730472 0x234015862d0c52 0x7c612b86c4817f 0x14d43a780030711)) (q (w 0x187431682390c46 0x1cc04680bf03e2 0x9c30d80450c56 0x13e419283c28007) (w 0xc36984950726 0x186c29a874f011a 0x18b43148623004e 0x71a001c02b0f0a))) (q (q (w 0x11b40cf402782f2 0x1d41bf402b88de 0x2361e786fe808b 0x2fe23a80d30875) (w 0x1f240d3810b01b1 0x804101815d02b2 0x5a40ac861483e3 0x4cc213425782be)) (q (w 0x10b4213863c84b3 0x79432142758856 0xa261e784288503 0x171402c87510f95) (w 0x1d9427c85190156 0xe6413a84910b1a 0x178c31b820d0c7e 0x6c00e80870c5e)))) (q (q (q (w 0x95a145c08500f2 0x124212bc63f0036 0x95c14542cd8422 0xa2e08e815884af) (w 0x95c39042e783f2 0x102c0cf42578b4a 0x21cc28c42f78812 0x6c00e862f04ea)) (q (w 0x95c31f8173010a 0x85c04386370732 0x178a13ac0790bc6 0x95c13a8079015a) (w 0xe74218849084af 0xc9609a820284eb 0x5e4250817f0c5e 0x10403281a3001a))) (q (q (w 0x111c224847705ee 0x441af835d0a0e 0x18c43ef863d04ea 0x1d9402586390bfe) (w 0x1e3c27984af09e2 0x190c0f2822b09ea 0x18fc0b980b90b8a 0x85c05380bb0b4a)) (q (w 0x29405080b50bc6 0x15ec31b406584ae 0xb441a482970c7a 0x5cc03282dd0c66) (w 0x2d431f85a50bc6 0x28405380bb0782 0x12a43ef406584ae 0x77c10982248457))))) (q (q (q (q (w 0x5840b1849a84af 0xea41d3824484eb 0xd3631d80d8864f 0xf3c194831f08bd) (w 0x1ecc07d815c8653 0x6221b6c13301f7 0x2d4050437d8076 0x212a1cfc07b0713)) (q (w 0xe9e0188033022a 0x5a40d7c401035d 0x20b41e7844e8753 0x113e0c28452879b) (w 0x2032254c7a30885 0x75c3e145158aaa 0x5240d3821c8a6f 0x69e10585368293))) (q (q (w 0x1d5a10ec20d0f39 0x1d64114459983ae 0xe3c19082ae8b47 0xb54168826f0722) (w 0x117c0d48192855f 0x21c05245fd88ca 0x185600d80fa8bff 0x89230dc01b02b9)) (q (w 0x9c4130461f8eb2 0x1192130c353069e 0x6a6184845f0352 0xc240d4819308c9) (w 0x5cc11585188353 0x18de0af815886a7 0x3d40e546398452 0x187e24c861e8d8f)))) (q (q (q (w 0x81410681ff0c91 0x97400f80fa8da7 0x168a377c2d305a2 0x44407b470583ae) (w 0x54a07bc3f707fa 0x2b41134717824a 0x2bc36c471f8416 0x1d6615a843a8eaf)) (q (w 0x3da3afc25d07f9 0x10a434b478584ba 0x4340cb81c88f47 0x1f0e27f80f9019e) (w 0x169a3e4c3c708a1 0x61422a483982d6 0x221e21584269097 0x3ae116850901d5))) (q (q (w 0x1e22284c7b708a9 0x133c0a9478982d6 0x22260c281b88f6f 0xf841f186cd0d41) (w 0x132e26581529123 0x1ed611983d90f69 0x860a3814f0041 0x21ba0a6c14d0875)) (q (w 0xb5c223486f86aa 0xc34190838e912f 0xcca442c8851133 0x36c013489b830a) (w 0x133c255815303ea 0x15d62ba848c804f 0x7d2453c0570149 0x1a6a107c17b041e)))))))) (q (q (q (q (q (q (q (w 0x6140d348a988d2 0x22ae1e087fe834f 0x111c19c84350935 0xb7c0068041007a) (w 0x10d6008806900ce 0x1482456c42d0919 0x10d411a803d001a 0x79c008806700d2)) (q (w 0x1a441f487ff0ace 0xd6c1d6865f0c12 0x135c200882e801b 0x2d42f68369001a) (w 0x1f5c27a878f095e 0x29c11484f30daa 0x79405d85af02ce 0x2e441483ad0d3a))) (q (q (w 0xd6c34e400d8782 0x1b6201ec3ad0023 0xf421a84b109ee 0x124c32f86090d22) (w 0x5ac05483ad001a 0x159427c86d880cf 0x1a72033c0a900ce 0xeb403381e783ca)) (q (w 0x12bc01e806880cf 0x124c38f81e109e6 0x2a40508085104a 0x20bc033800f02d6) (w 0xe9c167403d801a 0x5c01e85af05d6 0xeb403080a1003a 0xb4201ec00d06d2)))) (q (q (q (w 0x21141b4806785d6 0x1a5c1e6869a80d3 0x20940ec83530e06 0x1c404280ad0ea2) (w 0x284383869d00ae 0x20bc16b82e50146 0x211403485af06d2 0xf42e7884505a2)) (q (w 0xf60068369075a 0x3401e85870bd9 0xd4c3d1400d875a 0x17b441283f5015a) (w 0x1e4042826302ba 0x16bc427801b003a 0xb5c17582e9105e 0x209c1d680a106d2))) (q (q (w 0xda405087ff001a 0x1d54231869a807b 0x1a7410b835b10fa 0xc2c1d681e7075a) (w 0x17c0e1877f0476 0x7400f80a502ba 0xda4006882705a2 0xeb405a85ed014e)) (q (w 0x3601e80b91052 0x17e0f2835b035d 0x3601e83c10019 0xf621282ad0851) (w 0x1a633d80290b71 0x1f92054c2dd0891 0x534100416b851e 0x12520a6c03d084a))))) (q (q (q (q (w 0x78610681af8f9e 0xc3a0f3c6ab01b1 0x1f6a11ac3870642 0x85c05683990b26) (w 0xa3e2ba847e84c7 0x6b623083230359 0xfe2156c3cf07f9 0x4340ab42cf879e)) (q (w 0xc8418541578226 0xff60148646874f 0x128c21ac53f04a5 0x12be042820288c7) (w 0x802258c0850e45 0x1e6422a44d78112 0x16bc01486708a43 0x15d6234867c8acf))) (q (q (w 0x16ea2c9c4690d75 0x119c2b0470388d2 0x8e411d83aa8ac3 0xbb417782448757) (w 0x1d463e381fc85db 0x4140ce82a30a4d 0x12342458443027e 0x1004222413f888a)) (q (w 0xe023d1c1690a4f 0x20c1c647c7850a 0x14a621685288f9f 0x1b6a3ebc1250831) (w 0x1222138c27b04e2 0x6b40e4427b8822 0x20960e581928fcb 0x165a268c4d10935)))) (q (q (q (w 0x171a379c3c70de6 0x1042413c65906b6 0x8fc178482984f2 0x1cec246482f8476) (w 0x65e0cb81c68e77 0xb420aac11d02a9 0x4cc0ac48af8e9e 0x36198800c9163)) (q (w 0x1fb2207c3e3081d 0xeb41a047ed876e 0x13b61f084ec8683 0x1ed204ac2770129) (w 0x1e2c44047b58192 0x15b61ef856c9103 0x69a1abc3af06ad 0x6cc41541a78156))) (q (q (w 0x67e1ee819e9057 0xaa17bc3db05ed 0xeb4410402b87ba 0x98e0b98262875b) (w 0x1182410c20b0da1 0x19a23ac32308ea 0x97c36d48b3852a 0x22de1e383ec916b)) (q (w 0x56a45cc00b01d1 0x222c20848bb81b6 0x15c04f48bd87f2 0x109401e843a917f) (w 0x1ad420086c29183 0x231635780d89187 0x1a32463c2990e0d 0x6440d648c988d2)))))) (q (q (q (q (q (w 0x233617d84509197 0x1aaa467c35d01d5 0x364468c6af08d2 0x23561f080d891a7) (w 0x235e2dd82dd0cf9 0x1a7246cc4690d7d 0x49a46dc5fb0732 0x100423f48dd8276)) (q (w 0x2386184845e91bf 0x572471c2170fb5 0xd6c1a040ef81de 0x23040a5842491cb) (w 0x23a608b88bc91cf 0x1c9a475c01f05a1 0x1584247486390c6 0x1b84298858306fe))) (q (q (w 0xd6423e437f8e26 0x6ea1acc19f05ee 0x1cec2294561830a 0x215239dc20d030a) (w 0x5cc28b41b18362 0x36228bc0ad042e 0x19d406c48ed8d46 0xff61fe85a691df)) (q (w 0x23c62dd80290cf9 0x106a479c6a101b1 0x1edc24a48f584fe 0x190c07286b68f6f) (w 0x9bc13b86c491ef 0x1b1608e815284ef 0x6fa47cc169044d 0x4a40fa41838306)))) (q (q (q (w 0xade15b843a8253 0x1ca2425c2fb1095 0x10b43eb487390e6 0x1dce0ec87728faf) (w 0xb5c01680330b59 0x1e8c34548fb814e 0xb1c383866e91fb 0xb1e1f4827f0dc2)) (q (w 0x107e0d6841f08e9 0xb1e163855b11f9 0x107e3248191083d 0x165247fc0a709f9) (w 0x1efa2cac46908de 0x84c4214901814e 0x4c4473878c9087 0x9ac21885709207))) (q (q (w 0x1124222846908da 0x13d436a878f08fe 0x67a2b8c22309e6 0x1234224831904d6) (w 0x13d43b2878f091e 0x23fc113490589e2 0x77c2e68905120f 0x78c3b081e508f6)) (q (w 0x181c341865d0ae2 0x1b5c111447b8d1e 0x10cc2ca46d78906 0x1b543c786df088a) (w 0x241c20084f309ea 0x78c3b081e50b9a 0x181c341847b0dae 0x11ee345868f0802))))) (q (q (q (q (w 0x1922482c8e702b1 0x8a2483c20d1206 0x17ac106864910b6 0x224c2f5485b842e) (w 0x83410b86491127 0x11ee344847b040a 0x11fa2b8c5710dad 0x240411245778aee)) (q (w 0x165423f857d09f2 0x1b5e34786070d06 0x7942e680c10f7d 0x5cc2d686d70183) (w 0x5b40b881690c3a 0x1a2c347840102be 0x1a241e2890708f6 0x1a2c23d81690c3a))) (q (q (w 0x119c42a88c888f7 0x216e42d82228daf 0x5e40fb80710e71 0x1234053846708c2) (w 0x1c3a480c20d0a32 0x2404484c64900ae 0x7643b081e50b9a 0x12ac3b2885b039e)) (q (w 0x11142b2855d09f2 0x12ac164490b8d1e 0x1f6c2c682c982b2 0xb242be490d8546) (w 0x2434281826b0f76 0x11b423080cb02f2 0x1a0c32e846708de 0x1924106828f0c0e)))) (q (q (q (w 0xb263c6842d0802 0x2436106828b03e9 0x1b5c31a88bb0e49 0x11840bc890d0c92) (w 0x12ac36a847f08ce 0x110c2b2855f012e 0x30421684010592 0x5cc0b681710b5a)) (q (w 0x1a3c200890b02be 0x49420f42c9885a 0x153c42d841b0ec2 0xb1c2b2855b09f2) (w 0xb2430e81690f46 0xf1c34683e9078a 0xb1e23d842d0d1e 0x564168811d11e9))) (q (q (w 0xb1e163868a883f 0x111223dc12b02a5 0x47446047a3909a 0x23d609481f5026e) (w 0x11b420482a30a05 0x12342488445088e 0x1d943c7889f0856 0x1ce2487c4f109ea)) (q (w 0x173409b88c10036 0x7940ef80a70946 0x1ca428c889d03b2 0x1974324820d121e) (w 0x1a241e286070d06 0xb1c1e4853f0a7a 0x227a488c68f0d16 0x210c2464913878a))))))) (q (q (q (q (q (w 0x1a0c489842b02ca 0xb1c1e4853f0c0e 0x240c30e868f0d16 0x1d941e286891222) (w 0x244e27a878f09e2 0xfe410a83ff0ae1 0x6e406e80db0b2a 0x118431a876102f2)) (q (w 0x197423388c90dae 0xb1c34386070d06 0x2444481861d0d1e 0x15c634583c50d12) (w 0x244e27787531226 0x128c09b81351181 0x181c34181e303be 0xf2429f8689078a))) (q (q (w 0x11fa48ac68f058e 0x133436a84db0ae2 0x102c45e80db08f6 0x84c10a84a301fa) (w 0x187448989150446 0x1a0c48881ed1206 0x1a2434383c50c0e 0xb1c1e4853f0992)) (q (w 0x1cd223dc68f0d16 0x21540c88475026a 0x1cd603c87388ae3 0x64c08e80d31181) (w 0x34e230817903ea 0x89c10282171125 0x77c452872a8e73 0x5b40b887370b2a)))) (q (q (q (w 0x181c341868b0d1e 0x11ec16383c90a7e 0x13cc36a84f10eca 0x240c0b4861c9127) (w 0x1a2423d88a58d16 0x224e4498649078a 0xfe40bc87190c69 0x12ac07888f5041e)) (q (w 0x474096857d093a 0x10ac21f842508fe 0x13243448687078a 0x187416383c90a7e) (w 0x18d2078c1990d16 0x12ac29988f502f6 0x1cac147858d07fe 0x1cdc2ca81df01e2))) (q (q (w 0x1a0c345889d02da 0x1a2434383c50c0e 0x224c347820d0992 0xb1c1e4853f08f6) (w 0x5a434540f18c3a 0x1922078c47b01e2 0x1a241e280f1114a 0x112c0cb40f188f6)) (q (w 0x11ee39a85ea8333 0xa8c18e84690a75 0x1f6c246844504da 0x10d2264c42d0fbe) (w 0x1cac246873708d2 0x834345842d0992 0xb1c30386830cba 0x13d43c784f10eca))))) (q (q (w 0x1a2a21ac0f10d1e 0xb1c341865d0992 0x13d43c784f10eca 0x118a29dc0f10d1e) (w 0x12342cac46908de 0x1c66216816d02e2 0x181c341853b0d16 0x1a3c2788765058e)) (q (w 0x15fc22a453b81e2 0x141c1ca83170e8a 0x94c3ca84690546 0x102420584a30a7e) (w 0x115621687df088a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170374),(1,11677712430),(6,14630510679),(8,981834202763419673),(12,1261601),(16,130305685299354),(18,66498742421617752537251992),(19,1072111691360620170398830813226),(21,299616854756740847033538379810),(30,129207784546474),(33,2028404386284037923462673126932486),(34,104575551798932480008347677),(35,66498742218954119836795020),(47,36574175471421784489984025),(50,1490998),(51,13893189777),(52,113259362254895),(57,133604085973038),(63,103366643761309),(64,4280068013498871275549),(70,8966176092744169619654),(71,133603280773303),(72,202867680837692),(73,14698537121),(74,1089990971021205705),(75,3547447),(77,2214813719),(78,10738647067),(84,13577312602188029493265),(91,12282175633),(95,134706080940236),(96,64684025391506264112676921),(97,10847144907794660253702),(101,14905419600110310195234),(105,6369280803736710307912736110510139),(116,10846928735012546469894),(117,247614002861602096447494873094),(118,10847144912192706764806),(119,100617059385513),(120,117654858522710),(123,1040455772025569454),(125,126456052441258),(132,127243279689435022388150280),(147,247605539200129040543652315170),(148,777516413555760094553181634604),(149,1342130966965354539),(159,4237642502641024136902981601790237691821367330),(164,103915862761628),(166,1058470169796755610),(170,96768768655403),(171,101716571013289),(178,13577348635934796931113),(181,129207314784410),(193,11437247068317056942099),(195,11289668611578937106450),(196,282280554095039643588122443794),(197,2312442300355490579888528234397714),(202,133053592027315),(203,8929061902373466046630),(204,6863017558368784269427),(207,279807395206457740615961870370),(209,126034796609696959604080660),(211,4243016879569727856662),(212,8966135553749580988598),(214,133605830893746),(215,423371354281492522),(216,73450582312183786861117594),(226,828762947891413043),(240,51681006338090),(243,1089970077414260850),(248,1026923531123114138),(249,111838699131638170830815314),(263,1414162722278776874),(269,134156727894067),(270,522468138269736992),(277,1445717609974202416),(282,133055739748507),(283,14794739153262386675778),(292,4464630029825859624977),(293,129207784677578),(295,114363101438023),(297,194621209362531),(298,1094477526137757862),(299,175929981050912),(300,129758144315567),(304,1035946125889749142),(305,4169446095850024706065),(312,1094503917571219657),(314,14315123789751940145186),(315,1094495120404390089),(317,8523413685532976595112),(320,100059383775257),(321,8929264583050610270409),(323,896368328992179625634476703820),(324,1094503917571096746),(325,11812593707),(327,4464634542775094181944),(328,1094495670428688589),(329,1657386792460812368),(341,1026942225236975816),(342,1094503917571063974),(343,1026941125456904346),(347,15906209933),(355,117654657196118),(356,601707171297497695761411661910),(357,1761433),(358,1711427238203187229),(359,1094503917638443174),(371,11585348008035310067738),(374,125358554357905),(378,423369154989801494),(379,299615645683329272013247643682),(382,125358889861273),(383,4464634531775145811993),(384,12470404365078758055954),(397,279806791112572900514021892156),(401,133605831123122),(402,129205167079578),(403,125359158263965),(404,1094503917571219669),(405,73450914479689449346547758),(407,1228833),(409,36574249222369282846285874),(410,262473513392659557448776220706),(412,1751936541212688390),(414,63144820470472317848695823777978089506),(416,12618090910408166268950),(420,15772287183),(422,819754099772031030),(425,4169446089802912104465),(427,4243215057748501389391),(428,511804786775567017320404041085301027045410),(433,1026938926232289433),(436,119861130412127),(437,1794255),(438,129208052793519),(442,15772385499),(443,1286177),(445,10537353361),(446,282280555164959807612756787240),(447,73448811005867911578877978),(452,1286298),(463,1532061),(467,121510666354899),(468,36574175471422334782791712),(469,121510666248348),(470,12618090910408166268998),(473,1765463286772056142),(484,194620672491619),(485,194621209395299),(486,1094503917571113162),(488,15705358563),(489,16242229475),(490,16242262243),(504,13208332681418425950255),(509,127000640020519),(510,927843787483856943),(513,940939013525358918276846411805),(514,423371354281492506),(515,13208413748962376736809),(518,13282160193960348811304),(519,128108541313191),(520,15638003880),(527,109415461453000495118254187),(538,1445773134774583355),(539,8486331036855090659496),(540,15906717868),(541,15906472108),(551,13651113095330338922551),(554,1280749694342147687375056967212056957630197774808371612798991835955234),(556,1058466323251216591),(557,4464634545524142047326),(561,282281160255261575416230772770),(569,13724918087124272185396),(570,133605830852786),(573,7895927123606478700572),(578,51681006321696),(580,8560329705972183711912),(585,1310743),(586,3539038),(587,1666398390298755122),(588,10201014327),(589,14315123789751604543522),(590,963869287847886934),(591,1823994135250616326),(592,1842008533760098310),(593,15089887040847405711394),(594,1058470171944542412),(595,1896072624640409638),(596,1670897591410032720),(597,3547451),(598,4908912629092225638790574159167510),(599,12550815914),(600,14429937847),(601,14499591230488700059682),(602,14647165183078376472610),(603,14499591248083033849922),(604,14315123807345938333762),(605,3187043),(606,120960977592474),(607,3186983),(609,3186987),(610,3219795),(612,517290344662083939427742856557565349167152),(613,1445681871819456550),(615,3547439),(616,11326751249810657181730),(617,133606032556210),(618,14647165200672710262850),(619,120409141239978),(620,120960977617083),(621,3449143),(623,423388948615282714),(624,3383611),(625,423371354281426970),(629,1040450275608510671),(630,133056746512539),(636,3547457),(637,133606502392039),(638,12282232985),(639,1089973376687325334),(640,3318097),(641,14942313105852063088706),(642,1310747),(643,15052993570294320398402),(644,1878064824006098994),(645,122408203798455938494070850),(646,247615211787421711076870914114),(648,238048294404128),(649,175925820325920),(650,1914091971220881482),(651,508963937866457105),(652,175925820260384),(653,522480785271013458),(654,1441184320109936669),(655,3187027),(656,1860050425496617010),(658,13208413754460270772294),(659,13577348635934797389872),(660,508965588745044048),(661,777516413555760094552913182746),(662,3416411),(664,3514715),(665,1044962122311065775),(666,14295613486),(667,2213857014314589954070),(668,2629726),(669,1445773134774583356),(672,1094478076094898330),(673,1228827),(674,508965588073840688),(675,36574249303445074409619530),(678,133606435250285),(679,3383659),(680,3416427),(682,3481963),(684,120960977576090),(688,11437499272096421175318),(689,4169432579003828797472),(691,981897978128842799),(692,101167352135833),(693,3449203),(694,297140974714950986839901093940),(696,1094503917235429559),(698,1089984367642452046),(699,36574286196933771651383344),(700,133605831188693),(701,4169446095849487859741),(704,9003105606939157643476),(706,145657470096019569166547312004427082432546),(707,1310877),(711,20106865608529699711243525526577840162),(712,1914091971287842864),(713,1089999760805240938),(714,299616854350871959857212489762),(715,3473502),(716,2029367054479845957654),(717,118761685926041),(721,2066283060625804623894),(766,1094498968359354550),(767,1794198),(778,126456052441243),(779,34758831188952601950683158),(781,11745411227),(783,5608080444624466083862),(795,11745443889),(796,1441248099434954784),(834,125908444364895),(866,1360181098931675174),(867,1040432681274695830),(868,196819561537571),(869,13893189833),(870,1044962122311327951),(871,3383655),(872,51681073430560),(873,963868187127627837),(874,3449209),(875,68312204856963839812345942),(876,1441214006923886609),(877,1094503917638443206),(878,3383599),(879,13872496542763753201752),(880,3383390),(881,15772434587),(882,270363),(883,36574286196931022469922886),(884,2028448957264014187371642338213922),(885,544992735825428536),(886,544999332895195192),(887,968388282986971311),(888,3481959),(889,4243233078744483151910),(890,4464634545523806421080),(891,1855549574715605048),(892,1058466873409683663),(893,8486475169637500305608),(894,100615380738099),(895,1040456873416392902),(896,1094495670428688586),(897,1089950282781990928),(898,2029358041783033077782),(899,126458200187082),(900,129205167055014),(901,11142297321521979711530),(902,103366643630123),(903,1094477526137757846),(904,1441214006924009504),(905,3506270),(906,85769423659067),(907,11142315338119512449062),(908,63140784251152337222808971867685527586),(909,1040440377856114857),(910,8043712770668483002454),(911,1441184319573041169),(912,1228945),(913,14429905050),(914,1396182408629731366),(915,1711434386572542012),(916,175925820325936),(917,1711434386102509621),(918,3023207),(919,1044962122311065769),(920,36574175493949131160223792),(921,2213875028714173235226),(923,15089945614031377539106),(924,96722736502758107831992352),(925,4280162598437968633911),(926,3121473),(927,1094504467595583531),(928,3383643),(929,3416379),(930,86322065391674),(931,3121499),(932,1026942225773895887),(933,1040449725382910154),(934,3440734),(935,125358554357967),(936,842270998598623402),(937,3383607),(938,4464634531777025081376),(939,1441214006923829265),(940,15906611372),(941,3449175),(942,3383639),(943,1040455773166624934),(944,117659958689849),(945,1040432131183337622),(946,3416445),(947,1532064),(948,16309330098),(949,12617998514),(950,14429905056),(951,1094504467595583658),(952,127005875372207),(953,544987235649716256),(954,127008023118031),(955,118211460325577),(956,1712315),(957,113652604392412726822567977),(958,127005875364010),(959,7896143326083057901743),(960,51680267993117),(961,1035930179346415677),(962,8523413693780991590574),(963,13208413754460270542886),(964,299615645461936815731579936785),(965,16309330130),(966,12550799535),(967,3481969),(968,282280554205729115229634494482),(969,15906513068),(970,14020070494803673833564),(971,1441182670238515217),(972,3383667),(973,209460992081952),(974,522468138336845856),(975,522468138068213789),(976,3121515),(977,13577862108415060148272),(978,8412701704141611303112),(979,103366643761203),(980,103366642786347),(981,102816753819802),(982,4464634542775094444088),(983,14698373280),(984,129205167063215),(985,11745444009),(986,3652689537967054798854),(987,423364756406353958),(988,1441218404903419936),(989,13872496541113814548536),(990,13651108582383788974135),(991,11812593824),(992,1058471270986408136),(993,8929260061856581927062),(994,32644945174212514352021530),(995,104576031423286146071388186),(996,13651113095330943262802),(997,3407966),(998,11585073225236054728730),(999,990912328639144093),(1000,503637179181652529255754080857739783372866),(1001,2028463815567242959403672777801746),(1002,11678122033),(1003,13355951674954057474095),(1004,9664077871),(1005,1711429987989159996),(1006,8412683686994054316182),(1007,1657386792460615728),(1008,3449191),(1009,127008023109834),(1010,1094498966547349654),(1011,1026942225773920456),(1012,129207314825421),(1013,11812593819),(1014,1810639),(1015,99517681959056),(1016,125358889951436),(1017,1040456873416532166),(1018,125359158419656),(1019,13872496542762007986201),(1020,1810651),(1021,7969961829225159319755),(1022,1712282),(1023,13960339611),(1024,14027448518),(1025,15772016806),(1026,1914089222441615402),(1027,126456253759655),(1028,1035928531555958934),(1029,125908712800351),(1030,1630365194696540234),(1031,119860592836703),(1032,1794208),(1033,981897980679020598),(1034,981897978665754648),(1035,1094477526070509718),(1036,1094477526070542490),(1037,1094503916765667511),(1038,1053959974374162527),(1039,963883579619401744),(1040,423370803787333661),(1041,117661569515615),(1042,6863017556719449718934),(1043,837753099548024890),(1044,15638077608),(1045,93700237306117569171046422),(1046,1094504467595583690),(1047,117112015798416),(1048,1261713),(1049,1094495120471548054),(1050,972895730301067417),(1051,1058460275534569670),(1052,6862837375892594237487),(1053,11409686577),(1054,1094498968359362743),(1055,133056142303399),(1056,544998783139381304),(1057,1842027227269890082),(1058,1663136),(1059,14765744338),(1060,175925618802717),(1061,111829918476942290041921591),(1062,15772434541),(1063,13893157024),(1064,126458200187035),(1065,126458200187040),(1066,1099011914909311159),(1067,14698545359),(1068,916177787583101432530488442964),(1069,1441269534274551856),(1070,14429659281),(1071,102815746965565),(1072,1094503914618151066),(1073,544998783139414076),(1074,63778922938460),(1075,1022640630961644136171813126228),(1076,226507180834876),(1077,118761685926071),(1078,133605428519127),(1079,118207567044679),(1080,117659959304343),(1081,3984911084076289949744),(1082,3514711),(1083,1630361895557636173),(1084,13960339616),(1085,1067478470241165512),(1086,4464630028177397710880),(1087,118211594469465),(1088,133605831114962),(1089,8966176092744169717970),(1090,8929210537655118815386),(1091,129206173646957),(1092,11437499272096421175334),(1093,127008761258150),(1094,8486475169637231820950),(1095,1058470172011749578),(1096,125908511481958),(1098,226503153811488),(1099,1657439569421631536),(1100,8929210537655722918042),(1101,36574249222369283047620663),(1102,1441218408795824169),(1103,15839617250),(1104,1253526),(1105,1499289),(1107,12282183833),(1108,1089990964712218714),(1109,13892853915),(1110,1711431637659377724),(1111,125358554341578),(1112,15772025007),(1113,129207314800785),(1114,73450914556265487358607560),(1115,13208386729564038815782),(1116,10847005300604660940839),(1117,11812593703),(1118,127008760987814),(1119,100616052621465),(1120,129207784276138),(1121,1089997561312190569),(1122,98967590600824),(1123,129208053055695),(1124,1089988765688963158),(1125,1094498966815842487),(1126,13651113095330339184727),(1127,20106601897586539520666268628722851846),(1128,16242221173),(1129,1089970077414260853),(1130,124806650757288),(1131,8929151952371149840465),(1132,133049028092016),(1133,119857237393501),(1134,247606446115881703097323814946),(1135,13872496542763753201720),(1136,1099011914909573335),(1137,1711429987989159965),(1138,103367622207080622914215958),(1139,129207784317098),(1140,1049465721938387110),(1141,13960339627),(1142,1053941280395296874),(1143,927840490828922958),(1144,1089984369185931311),(1145,1035926881885814886),(1147,1035927977906790439),(1148,1441214007192444960),(1149,7895999174053691269153),(1150,111229071156004367213707311),(1151,12282175521),(1152,517282373208936183814916761860882982944816),(1153,129207784399023),(1154,129207784300714),(1155,8670987645818763919421),(1156,73450139576815217069965370),(1157,601707171297218469835534155824),(1158,1414227051762114610),(1159,67298678521994265489519302820929962032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518804,get4 s2518804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8418c84090a0d 0x11a420d848108fe 0x564129811d0f2a 0x5a439b861d0a7e) (w 0x10b422a815f043e 0x85c10a85eb0d16 0x192429d82050426 0x1b543c7868f086a)) (q (w 0x13d42a787990eca 0x197427784f109e6 0x3c416386070d06 0x15942558900886b) (w 0x197424684c91192 0x83416383c50d06 0x7942e681d9085a 0x10d439480f10d1e))) (q (q (w 0x36c38b861c88ab 0x11141ff83f90a66 0x16342c584cf0f1e 0xf14394876108aa) (w 0x10b421a82c70d0e 0x1cdc29f445581e2 0x2224392825302f6 0x36c07a86350ec2)) (q (w 0x1c642c6809702b6 0x57c0b4861d0d1e 0x181c341868b08aa 0x83407882c70d0e) (w 0x21e433744558c92 0x1e3c3ef82d7058a 0x12342c1858b0dc2 0x88c05387610dae)))) (q (q (q (w 0x115434783c5044e 0xb16078842d086a 0x10d60de804b0e41 0xa3c1ff83f901b6) (w 0x25c3b886350ec2 0x18742d685950b1a 0x5cc0b8816d0e32 0x10b4162815f02d2)) (q (w 0xf1430386830d16 0x3c434782c70d0e 0x14cc07a88e881e3 0xe7c2f542c58ee2) (w 0x115407882c7842e 0x54c00280ec81e3 0x2600480c2800b 0x22061c0db0e11))) (q (q (w 0x2639281bb097e 0x3b60ed81d30945 0x74e1fc83ff0f45 0x2420edc12f0ea1) (w 0x10ac48584451192 0x1a1c2008907113e 0x1a02048c68f058a 0xde413f83930716)) (q (w 0x1f24406879505e6 0x116c2a787990eca 0x1a34464855b0aba 0x1a2421682c9088a) (w 0x1a1c20080f10122 0x2322048c68f058a 0x34e324846701a6 0x67c212811d041d))))) (q (q (q (q (w 0x1024205842b0632 0x11fc246848f0902 0x13843b286d501a6 0x88c27784f109e6) (w 0x197448189070c92 0xb2634786350c0e 0x1114091846d0b1d 0x106443b848d0e56)) (q (w 0x13d42a787650f1e 0x1ca443984ef09e2 0x14321bcc42d041a 0xa8423682bf0812) (w 0x12343ef844506e6 0x1d943c7880d0fb6 0x13c427a854f0dc2 0xa86216822309de))) (q (q (w 0x153c20c811d00fd 0x10b4093841880ff 0x6e40bc876a824f 0x36c0938557012e) (w 0x1004205868707f2 0x1fc2ad844507fe 0x84c10b82150bd6 0xde432482a1040a)) (q (w 0x19741648689085a 0x54407886070d06 0x2443b0868f0c6a 0x1cac48780ca8123) (w 0x1e3c0b284f10eca 0x740a6412789ea 0x230409b81270c92 0x36c0a9811d0852)))) (q (q (q (w 0x1e3c47e868703a6 0x181c341865d09ea 0x111a093c68f0c3a 0x2404464414d91f6) (w 0x88c0f285cd091a 0x23040a7814c83a7 0x1e3c08e88e7084a 0x74c2c6858b004e)) (q (w 0x2134270868f0366 0x9e11181cf044e 0x1a3422981790ad1 0x9c32486d70ae2) (w 0x88c0e781e50b9a 0x1b743cc884d024e 0x9e347861d01e2 0x1114093c4790919))) (q (q (w 0x88c44f842b029b 0x9c277855b0b06 0xb1c32440278d1e 0x9c164c20d03a7) (w 0x1b1446040278122 0x12241fc80cd01b6 0x1124135802a88ab 0x11541ff847f0906)) (q (w 0x54c07280dd0d0e 0x19742158425023a 0x1b5431a861d0c0e 0x11e627a878f09e6) (w 0x111434383ff08a9 0x13d43c7847911fa 0x115636e885b0c3a 0x11e623f84870889)))))) (q (q (q (q (q (w 0x1d8422a84ef10b5 0x24434480270d1e 0x102401682e2804f 0x1f7c222829f057e) (w 0x13e43c78501044e 0x78c2c6858b0196 0x1974150848d03be 0x10b407886070d06)) (q (w 0x85c03f85ea857f 0x1b5c15f807f840a 0x1f5c20c86490242 0x3c42a786e1101a) (w 0xa82090c42d0d1e 0xc32093c42d024e 0x1d1436987cf0322 0x140c18983950d02))) (q (q (w 0x1b5c24583930546 0x85406586490bd6 0x49c109820d042e 0x1f7c22281650812) (w 0x1a3c090855b0b06 0x3c430386830cba 0x9c21680910c3a 0xde40e982a08123)) (q (w 0x1a0c32e868f0ec2 0x24401380f10c0e 0x42c0878034804f 0x12fc00240918912) (w 0x3941f640058936 0xbda090c6870802 0x74e246847f062e 0x13cc3b286d50e4e)))) (q (q (q (w 0x71c0e7822309e2 0x114422981790302 0xf3c07a868d1192 0x83407886070cba) (w 0xb0c169866e857f 0x1732171c24705ae 0x7940e5845580ae 0x13e4243c223039e)) (q (w 0x36c17184490aca 0x1a1c200852507da 0x3c410686e1057e 0xafe34787990d9e) (w 0xfb2264c0f50e11 0x132434384010186 0x192434786cf01e2 0x30e30e8689057e))) (q (q (w 0xafe34688c9089d 0x100429282e30891 0x1e3c15f83cf0d0e 0x1a3c3b0872909ea) (w 0x1b3c01380f10dc2 0x123a227c6350f32 0x13cc3b286d503a6 0x7f4102822309e2)) (q (w 0x1144229817902fa 0x181c32e868d1192 0xb1c11141d381e2 0x11242b284f903fb) (w 0x1a1c200852505c6 0x3c437081d3079e 0x1a3c09887990d9e 0x9c22786490ec2))))) (q (q (q (q (w 0x9c30e80c30c6a 0xb6c11b40c38d12 0x1be429184490cde 0xc5c340830105ee) (w 0x123c218839306e2 0x13d43b2878f091a 0x181c341865d09e2 0x11540e441d385e6)) (q (w 0x88c11bc1cf03ca 0xec0bc818103a6 0x1a34464845108a6 0x1b84347879901e2) (w 0xc642474301841a 0xb0c01580eb08fa 0x23f4224843104ce 0x13d43b286d50f1e))) (q (q (w 0x1a0c32e84f109e6 0x3ae34784010c0e 0x2c06d80df090e 0x1a1c200852507da) (w 0x3c41068301079e 0x99e370868f0d9e 0xb0e1b883170fa5 0x1c9c10984d1030d)) (q (w 0x102421884330586 0xec22484470ef6 0x13cc36a84f10eca 0x67a0c3c4f50f1e) (w 0xc5413581df03c6 0xc0623e847f088a 0x10f424582a30585 0x1e3c0c383010812)))) (q (q (q (w 0x13cc27a87650daa 0x1a3a0c3c03b09e2 0x5e40c38223046e 0x1a34464845108a6) (w 0x3c430386830cba 0x1924163868f0366 0x3ac0e78222830f 0x2c06d80df04aa)) (q (w 0x1a1c200852507da 0x19241638187079e 0x3c4370868f04ce 0x88a06fc7990d9e) (w 0xec0be82c703a6 0xafc22884530c92 0x1a3c078868d1192 0xec1e781208077))) (q (q (w 0x3c4370868f0ec2 0x37c31a87990d9e 0xee34480c3004e 0x64411382050ed5) (w 0xa8403f86488187 0x181c341865d06f2 0x1fe347842d01e2 0x1df430e87d71211)) (q (w 0x73c3b081e50b9a 0x1064347811d00fe 0xf542a780f1085a 0x9c01d841307a2) (w 0x1fe1cd847a8077 0x141c224826b08f9 0x10cc251807f05ee 0x2324393848d054e))))))) (q (q (q (q (q (q (w 0x1a0c32e83cf0d1a 0xc6436f407f8c0e 0xb6c19e802b033e 0x111416b83490cde) (w 0x1fc34384010892 0x22740f281df0b9a 0x1a0c32e868f03b2 0x15cc2ad80270c0e)) (q (w 0x1464053820d0b06 0x37e01d84ef0e52 0x77c053822100fd 0x6cc0f285cd03c6) (w 0x1a3c0fe87610e72 0x15cc2ad84ef004e 0x37c324803b0b06 0x1154387407f8d12))) (q (q (w 0x88c0e7876103ca 0x9c27783d30d1e 0x88423c40eb8076 0x1a3c200857301d6) (w 0x3ae343803b0ab6 0x3ac11480c30ec1 0x37c324807f07a6 0x1a2401d84ef004e)) (q (w 0x11141648126804f 0x3c4341865d085a 0x1a3c01d85830ab6 0x10fc37b4027804e) (w 0x1d8415f873b0f32 0x232434680f10c6a 0x2134147403b8d1e 0x100403fc0c10d1e)))) (q (q (q (w 0x232401d82c50d0e 0x16b40b4861d02be 0x834347802702e6 0x126c0bc80088187) (w 0x11fc233846f08c2 0x1cfa004c6d509b6 0x1b9424681f90856 0x13942c4822501a6)) (q (w 0x181c341800909e6 0x18d41f48649041a 0x5e426d87248013 0x119c069846109ca) (w 0x34e31a8649041a 0x12342c680970869 0x10fc1fc80db01a6 0x18d43b0800907fe))) (q (q (w 0x18740b8816d058a 0x9c0b985ad02d2 0x1924061820d0d1e 0x149445c83ec8013) (w 0x4a427386f101bf 0x126c0bc84c7097e 0x119c2378461096a 0x100406f40eb8802)) (q (w 0x6cc075807e81bf 0x57c07886070d06 0x5a430e817102da 0x83401381730b5a) (w 0x1a3c20086890186 0x34e45d80d280ff 0x47411286e503f1 0x15f421284f90956))))) (q (q (q (q (w 0x34c147847f0856 0x1a1c200807f0ec2 0x18740af80c30012 0x1a3c344802702d2) (w 0x14aa004c649041a 0x12ac48681890072 0x131c25f80df0a92 0x18740af84b50936)) (q (w 0x5a40b8868f041a 0x181c078802702da 0x5540fc407f8d06 0x8941f686e501b6) (w 0x15cc27c84ab0d9e 0x1fc237847f0afa 0x5a430e815f01e2 0x1a3c200820d004e))) (q (q (w 0x1a1c1e9844b0182 0x18740af81b30ee2 0x9c0b985ad02d2 0x1fe00486490d1e) (w 0xcf428382a30885 0x11b413487370056 0x149423f848308de 0x1bc427c87650daa)) (q (w 0x12543e5874d0f1e 0x100410681710b2e 0x9a401584428183 0x1e3c29287bb05c6) (w 0x13cc27a86cf0daa 0x3c4303865d09de 0x22ec1f640c38802 0xb9a069c40101e2)))) (q (q (q (w 0x57c06985490956 0x5c406182250dca 0x3c434780c1041a 0x187432e86830c0e) (w 0xf3c343802702d2 0x1d8400486890076 0x306013864900fe 0x11fc2b986cf01a5)) (q (w 0xf3c34384010182 0x2403f87610076 0x5a430e815f0c92 0x1ec43478689004e) (w 0x9c0b4861d02be 0x1c441840098d12 0x56408e87c50077 0x57c078842d041a))) (q (q (w 0x5cc2d681690c3a 0x1e32004c009004e 0x9c0b4861d02be 0x1062004c0090c92) (w 0x1e643e840278aaa 0x26004868a80ff 0x2a2060c12f0405 0xc8c18540a982e6)) (q (w 0x10541c040c388ca 0x2d405140d38922 0x3ae0b4872881bf 0xf22078c125035d) (w 0x13bc11141218976 0xf242358452824f 0x54a0aac53d0196 0x6c157411f823e)))))) (q (q (q (q (q (w 0x52c21341878852 0xe43c841898286 0x1cba01cc1f903ea 0x5a424241af8232) (w 0x7f623485f883a7 0x1ee211bc1d90bc5 0x8c41a2416782ce 0x5bc1144267845a)) (q (w 0x5d60ba815882df 0x9a624c82810b89 0x109a135c1690da1 0x85c2fb42818536) (w 0xabe0bc84048543 0x1b20cbc0f3032d 0x9b42b640498092 0xb1e0b48772857f))) (q (q (w 0x1c92164c1850809 0x10b433d42e38f52 0x8dc2fd42e78cf2 0xd340ec88c4846f) (w 0x61417d84568603 0x182432f86e8862f 0x43c07c434d8d22 0xde603b849e81f3)) (q (w 0x362087c10f00dd 0x237c32c41438286 0x1ae21c0c6510caa 0x195220ac655024a) (w 0xf9444f44359072 0x10fe35380d8887b 0x362227c24d0d65 0x51c41644538b66)))) (q (q (q (w 0x70445e44558512 0x119617384908383 0x11ee22482f7088d 0x1afa243c793084d) (w 0xa5c3a5449f9082 0x1fcc37f88290506 0xfa412e88910d9a 0x65e06781968947)) (q (w 0x1b021fbc3e307ed 0x9741a8449f893e 0x12fe20086ea896b 0x149a0d6c1c10359) (w 0x10b42c941c1885a 0x1ac423488ac898f 0x362264c6b30d6a 0x7422a44d18be2))) (q (q (w 0x227c1f2872301b2 0x7240e5818f01e6 0x6b222ac3cf00ba 0x53c15b41ad879e) (w 0x2ce0598586829f 0x23720c6c18d0361 0x3242ca41b1818a 0xb0e11882c2856f)) (q (w 0x117a021c0c70085 0xebc3e344e1879e 0xade1ef82b689cb 0x191a0a3c14701b1) (w 0x1922273c5a705ba 0xe642f24501904e 0x42c21b450d8c96 0x93434a410b838e))))) (q (q (q (q (w 0x197221bc3430682 0xd6c2eb426784ce 0xd6c2ec45238d12 0x1bac42088c28a57) (w 0x1a1c1ad85d48a77 0x132610884c88aaf 0x127a09fc13f08fd 0xb84281449f8a76)) (q (w 0x4040ce81b08a77 0xfb420c848d08fe 0x1b3c2a787650daa 0x11142ad855d0abe) (w 0x100421683c708d2 0x18b4312862b0c4e 0x23ca0d8c6290c42 0x10fc469847f0802))) (q (q (w 0x194426485f2887f 0x14ee16f853a8993 0x1b343af81110945 0x15761cc86708947) (w 0xd22020c0410345 0x54a243c299090e 0x63423a456982d2 0x2140c8886107a2)) (q (w 0xb440a587928adb 0x4cc14c8159084e 0x15c603d88be8297 0x15fe3068667033d) (w 0x162e112820d0cad 0x5da265c4cb044d 0x2c445f41898312 0x164e126867c8b1f)))) (q (q (q (w 0x223229cc5390f2d 0xc7e187823b063e 0x31e06380c908ad 0xd041a185930d69) (w 0xc7e18f82608193 0x24120b7c1e302dd 0x17418f44578266 0x89437e81f68b27)) (q (w 0x1c8a274c4f709d2 0x85c2f244f78112 0x16b610687328b2b 0x1b541f588cf0905) (w 0xb8427784f30d9e 0x5cc2b186d905be 0x221f5c1e50802 0xebc33b45eb801a))) (q (q (w 0xebc33d46078d2a 0xebc2d7460d8d32 0x15d41d788a88c3b 0x10f61f0843c8c43) (w 0x19fa312c79f0bc9 0xec433b85cb00be 0x207c0b980090c4f 0x21c0508831014e)) (q (w 0x17fc1b5882300ae 0xe2c1d088808c93 0x98233bc309052e 0xc2433b868180ba) (w 0x87610e86248cef 0xf443f487f110d5 0x1924184878b0cee 0x15cc23c82228c4b)))))))) (q (q (q (q (q (q (q (w 0x152436784f90ab6 0x10040f285628cef 0x189402e85ea8d13 0x1d3c18287dc8d17) (w 0x1ffc391468d85ca 0x28c1e086250bd6 0x139c34446c58d16 0x29c40a883b0b5a)) (q (w 0x228439080710036 0x203c30687230146 0x181c3f2856d02f2 0x1894362868b0bd6) (w 0x15b6371872289cf 0x3bc0ac801d0311 0x202439080a50266 0x98427383d108ba))) (q (q (w 0x1894362868b0bd6 0x156c2c1813e81df 0xd742a9854f0daa 0x10b42008547101a) (w 0x22c442413f878e 0x62644c83908117 0x11f412382f310fd 0x1e6436a85250f92)) (q (w 0xf1c2c185890d9e 0x1fec1c542618802 0xe4613087948717 0x234435782610915) (w 0xe42130c42d0d56 0x79410e439188d2 0x151c12786e6843b 0x1aac35188d1078e)))) (q (q (q (w 0x10b425487c8849f 0x12a604384bc88bb 0x19fa25ec3b10b95 0x151e34784e78762) (w 0x19242a9c05d0bfd 0x28a2d6c5eb0b13 0x16b402e87231156 0xfbc43787ba8b5b)) (q (w 0x1b5427786cf0802 0x164c1b443ef89e6 0x3be07785890b5a 0x1d522acc0870ab1) (w 0x11a417f4589842e 0x19f433f85cb0bd2 0x2e405a80090762 0xd6c27342ff814e))) (q (q (w 0x2425e82ff0012 0xebc32542ff8172 0xe6416644bd8c8e 0x139e33885e90c8e) (w 0x17aa1fbc3f70fe5 0x94c143459386d6 0x14ec26a853d0a1e 0x1e3c23287df073a)) (q (w 0x1024236854f0eca 0x1d5427784f109ea 0x5cc36c887d0e62 0x207c0f2835b042e) (w 0x2d405d85cb0bd2 0xda41b780a70172 0x207432d86731046 0xda2129c3b105ce))))) (q (q (q (q (w 0xdd412942879022 0xda407783e9050e 0x241d8867f0ff2 0x3ba143c59306d2) (w 0x1bfa232c2870eea 0xa1a26ac34707aa 0xb742d7450f8aa6 0x18742d54593875e)) (q (w 0x139e17384e68b5b 0xb7434b83530c95 0x17a2273c4e7075e 0x159c47880290492) (w 0xf54162830f0a6a 0x1741df834f016a 0x2ec2d6817301de 0x143c143880f0c1a))) (q (q (w 0x20fc2b6424988ca 0xd4412484b109fe 0x1db4143805d077e 0x139c3064249850e) (w 0x11540d781ac861f 0x1cf418741ad879e 0x20542d681e50db2 0x29c05a80b90176)) (q (w 0x92425881ad0eda 0x183414380ef101e 0x17b2077c4650a1e 0x13aa0d6c5e9075e) (w 0x9263a787f1060a 0x17405183c101dd 0x65e0d7819681df 0x1232077c0ef050d)))) (q (q (q (w 0xbcc29041af8f36 0x1fc424087e90ae6 0xbcc24b428786aa 0x12c277834f0f32) (w 0xf0c0538617044a 0x11a40c2820d050e 0x3942d1428783b2 0xa5c045430f83b2)) (q (w 0x2204155824a8117 0x19dc1f642978af2 0x76420080e502d2 0x18bc16e835288ab) (w 0x18fc319863d0b4a 0x2364150875488cb 0x1622273c0b5014e 0xe641a6450f8c42))) (q (q (w 0x10ac21c8491026e 0x12442c9855c8873 0x10b42bf4521888e 0x85c236846f0a42) (w 0x164229ac5ad02e6 0x1c0c27a82dd02e6 0x15763aa82250aea 0x143a2b3c0ad0b39)) (q (w 0x2cc0d6456d8156 0x6b403c80248af3 0x102c2048535004b 0x1b543c784830902) (w 0x13c427984f50eca 0xd841aa85ad0eae 0x18341b38815077e 0xae229ac80b0fe2)))))) (q (q (q (q (q (w 0x102421c88450046 0x1d9436a84830816 0x11b423784f109e6 0x85c0558755044a) (w 0xa741b3881506aa 0x14d4306880b0fe2 0x203c29a8579077e 0x1941df84991022)) (q (w 0x1fc221cc36701de 0x14d621c8559087a 0x143c44183470db5 0x774405836106aa) (w 0x3bc4098367102a 0x1eec1ff8607101e 0x212427986d50906 0x20540ee83550156))) (q (q (w 0x203c077881306ce 0x1fc41df860d004a 0xd9c21c85351016 0xebc34b402586c2) (w 0x1834173842d0873 0x10e621c86788a6b 0x192012c3b50049 0x15722bfc0ef03b2)) (q (w 0x29c10b8755098e 0x139e27385898176 0x21c0bc80c10ca9 0x40c31487251112) (w 0x21641e3840d0052 0x12e4281851f0a96 0x1c9c23f81af054e 0x1a9435c85b911b2)))) (q (q (q (w 0xcc435f867b0cd2 0x216435d40c186de 0x12ec28f842d0792 0x11dc20084b9035e) (w 0x235c22142a787b6 0xf6e23f84c708d2 0x10c4153c667054d 0xf6c23b81af085a)) (q (w 0x1d9436a878f0182 0x13cc27a87530f32 0x212410b84ef09e2 0xd741af836f0662) (w 0x30605d80a709ce 0x10b410b8469035d 0x3042eb85d90bb6 0x8aa060c0b9014e))) (q (q (w 0x5cc3ab84b985ba 0x17a42cf85bf0bea 0x2641c644c78bee 0x30418488330a3f) (w 0x2d405c80bb098e 0x15fc07783c300ca 0xe1c04f40c1804a 0x2ac2e980590b36)) (q (w 0x85c468879d014e 0xf841f385f111c2 0xe8c1d083a5048a 0x942bf80c10726) (w 0xf0c19687e68183 0x9a402c80b900da 0x1b635780ef039e 0x16f442481730971))))) (q (q (q (q (w 0x2d405d86c10bf6 0x1b43fa83c3014e 0x30433f86af0d7a 0x1e941c6406d804a) (w 0xa1c32a808902d6 0x1c0a060c6a70d7e 0x6bc23b85750152 0xcb605d80a70aba)) (q (w 0x227a1c3c51f069d 0x10ac2ac824507c2 0x212427a878f065a 0xc0c053857f042e) (w 0x19406083c3070e 0x306012806d01de 0xa1c0b580890bc9 0x3042f885f9048a))) (q (q (w 0xc0c05a80ef00ca 0x9403683c3070e 0x941e183870612 0xe8421e82448183) (w 0x1b603680c10746 0xc0c060c5590489 0x1fd435783c3070e 0x1b6012806d0d5e)) (q (w 0x1a6c0cf817d0081 0xe64205865f0c12 0x123c23f835d06be 0x1d9410b86210a1e) (w 0x212427986d509e2 0x106077881303b2 0x181a0bec3cf0435 0x42420380db059e)))) (q (q (q (w 0x3f400783cb0822 0xd7c29d819f0a7a 0x181417b84830a2e 0x3bc40981d90cb6) (w 0x10b41ee86d502e6 0x11b422585350c1a 0xbda07ec80f08de 0xebc054865f0c12)) (q (w 0x203c236846f01fa 0x13ec30340fd8c1a 0x10407e847f0802 0x1e3c290842b0a6a) (w 0x13d436787650daa 0x5cc27784f109e6 0x20542d682171092 0x2e405d860d035a))) (q (q (w 0x7641e180a7016a 0x9440780ef1026 0x21742d6404180da 0x212405580ad102a) (w 0x85c3ed858d09f2 0x76421c860d01fb 0xe4c40780ef1026 0x202c0208327035a)) (q (w 0xad412c419f80da 0xaac22a824500e6 0xf3c37d8607060a 0x204c14b860d078a) (w 0x104012880f01de 0x67e0cf806d1016 0x1642cd8235013d 0x1e7405380ab102a))))))) (q (q (q (q (q (q (w 0x6b410b819f0c42 0x7640208393064e 0x1b4409880b101e 0x211a012c0ef004a) (w 0x5cc02f4041860e 0x2ec12985cb103e 0xec441180a70172 0x1a143fa80c080bf)) (q (w 0x1fd4020802506d2 0x10601283690d0a 0x14dc313846702f9 0x1441ad81730eaa) (w 0x17a42e5881f042e 0x29c05a80b90176 0x172a036c1d90762 0x2e43aa80c186b6))) (q (q (w 0x7fc10280a1014e 0xccc32381790112 0x76433e85751136 0x10400480650762) (w 0x3bc01283690a8e 0x10613185b4804b 0x1acc38e85f30d62 0x1c9402580e506a2)) (q (w 0x167a0bec3310376 0xfba0cfc0ab015e 0x21220ffc30f0096 0x3bc05380b904d2) (w 0x1aec131869a8437 0x7f4234870311b2 0x10b420087ac846b 0x85c15085f50be6)))) (q (q (q (w 0x1c12129c2350f3a 0x5cc1f580e7009e 0x2e405d85d30b66 0x3bc31d83d7014e) (w 0x5f4377862881cf 0x119c3a9846102f2 0x86c1cc879d09de 0x29c2fb82a10d32)) (q (w 0x2e424c80bb016a 0x1dd41e880ef00ca 0x1042f9417d877e 0x1bbc03940418d2a) (w 0x7fc388407381de 0x3bc03280e50fb2 0x7fc02086b083ff 0x2ec05a80a702fa))) (q (q (w 0x3bc03280b90932 0x15ec360417d8eea 0x5f434e86bd0bf6 0x2d405380730fb2) (w 0x94a039c0250176 0x17dc34c817d8732 0x13e436c859e83ff 0x11fc147857d042e)) (q (w 0x104200842d046a 0x5f434b404183fe 0x1b02020c0410bea 0x1af42fd85bd04c6) (w 0x1dd403980410d3a 0x2d405c80bb0932 0x3bc0328025014e 0x16e405681fe8083))))) (q (q (q (q (w 0x10443c40738bee 0x159c2df4041804a 0x1c0c3cf859e82fb 0x941a4804083ff) (w 0x8d63fa84a88083 0x219a143c0250082 0x23442b98319078e 0x10fc130824f0d56)) (q (w 0xc0447088ed0d9a 0x1abc44886a7094a 0xf9c06a824107c6 0x3bc06b83e101a2) (w 0xaec1b783b3098a 0x9402082870662 0x3c07081088083 0x3442b8024801f))) (q (q (w 0x1a6a012c0410012 0xeaa020c67d075e 0x14d2070c3bb0b0e 0x36c290888b079e) (w 0x13d430f87650f1e 0x212410b817309e2 0x2d405d81ad0b5a 0x12c07083c3014e)) (q (w 0xa0c12d836306a2 0x3bc409823d0472 0xda41b2880f0afe 0xaa084c60d004a) (w 0x181423f8521001e 0x1d9436a878f0cb6 0x13c427984f50b26 0x212410b851702e6)))) (q (q (q (w 0x2ec0d688150b5a 0x204c05380b50172 0xf0a007c40101de 0x424303800f01c2) (w 0x203c2bf82650c1a 0x3e012836906ca 0x3401287770011 0x23dc2d1400f801e)) (q (w 0xae07786430c5a 0x38615088d9091d 0x1a22084c1ff0b79 0xc3c26441ff82e6) (w 0x12b40bc81b10406 0x222c0ae882b0056 0x13c406d87530eca 0x20ec11485a309de))) (q (q (w 0x12c04c838f003e 0x9a405d80b5014e 0xeec07780650172 0xe1c18485ff07aa) (w 0xeec1ba83650776 0xf0a015c025001e 0x941b2802b0ff2 0x17c0044025801e)) (q (w 0x19403688228057 0xac2a380ef0012 0x9417f80250a8e 0xae408800e804b) (w 0x189c3434025804a 0x94049800e80bf 0x9610b81ae801f 0x18ca007c00f0055)))))) (q (q (q (q (q (w 0xae07786350762 0x1b62e583b10b99 0x7fa049c0a90b6d 0x3a04cc00f05ae) (w 0x8ac3ab41b1876e 0x10241a641ff82e6 0x1f7c221817102da 0xe741cd846f0f1e)) (q (w 0x3f40d784f50732 0xb5c05582171092 0x204c0ee8369001e 0xb5c0ff40fd81de) (w 0x3f42bc41af801e 0x204c0ee81af0b5a 0x183429a880f01de 0xb2c40a40fd8872))) (q (q (w 0x9207ec36901fa 0x26435840258156 0xbac03986c083ff 0x1af2039c00f01fa) (w 0x1cc08481af04a6 0xbac0778269033e 0x426030800f01fa 0xb941f488910491)) (q (w 0x7fc35e4229801e 0x3bc0308269035e 0x8ae1e0800e83ff 0x3bc05080850bf9) (w 0x1d3c182822b0493 0x3f411483d1001e 0x16cc0ee81ae849f 0x1abc31d86a30d4e)))) (q (q (q (w 0x3f417580ef049e 0x29c2b1424f801e 0x9a420081730492 0x17742ea859d0bb2) (w 0x1d3c346830500b2 0x3c17582d701de 0x4c03742498452 0x7ac1b380590172)) (q (w 0x92406b80d10ba6 0x3c17482eb01de 0x3f411483d1049e 0x16bc1cc859e8493) (w 0x2d4039810903fe 0x3c07e82eb014e 0x426077806104d2 0x7fa039c58700e5))) (q (q (w 0xdcc09f41ff815e 0x16ec38185b50722 0x16a42db85af0b62 0xbac0ff85bd0b42) (w 0x3f412483d50946 0x9a40848073001e 0x9241ea84a301de 0x98a030c06101fa)) (q (w 0x17142ce85d90932 0x2e42df85cf0bae 0x3f417580ef016a 0x7640394109801e) (w 0xdc422e40738d82 0x176c20084690722 0x17742ea85cf0bae 0x3c1ea84a305ae))))) (q (q (q (q (w 0xb2c07e824900c2 0x1941ea84a300e6 0x3f412480610212 0x164037406181de) (w 0x18400440138026 0xb5c3c44061801a 0x85c2df4073801e 0x13e436c822703ae)) (q (w 0x3c16b87df0aca 0xee443640fd82e6 0x1282084c061001e 0x40c30f804d009e) (w 0x140c283854b081a 0xd7c1ae847f073a 0x1b5427388d901c2 0x86c27884f30eca))) (q (q (w 0x1a942fb82a10bb2 0x18fc360860f0cd2 0x2e413480b5014e 0x13e08483e901de) (w 0x1e7c277839d00fd 0x86c1e3835f06ba 0x1afc35984e711b2 0x19a435285f70bb2)) (q (w 0x1841b7804f0d82 0x9a405a80a70662 0x1ae408480ef0172 0xc243fa8846809f) (w 0x1fe030800f04ee 0x13c070c81100c1 0x1aec1a98656809f 0xe6c15341038b76)))) (q (q (q (w 0x1c9c2048431085a 0xdbc1ed8589065a 0x131c10b80a700c2 0x42605d80b9016a) (w 0x42435e80fd0b79 0x3c16b84650206 0x1d942778799014e 0x1e3c27986d509e2)) (q (w 0x9a4263821b09ea 0x2ec05c80b501de 0x135c0ca820281fb 0x3f4044838f003e) (w 0x18400780ef0772 0x1fc070804f0662 0x1fe05d8810809f 0x13c11e824105e2))) (q (q (w 0x3a027c061001e 0xc0c1c540fd8e92 0xba417282450fe2 0x13c03080fd001e) (w 0x40e30a80a081fb 0xf1c07380730c46 0x23840f386cd0d42 0x18ec35186a70b66)) (q (w 0xf9c06a83e30d5e 0x3f406b83e101a2 0x3bc02782bb05d6 0x13e1988061001e) (w 0x1b424c81af103d 0x38401580b90176 0x12a40278823103a 0x1482015c1b100c2))))))))) (q (q (q (q (q (q (q (q (w 0x2640b986070a9a 0x13c43b2802b0b5a 0x77442484f50f1e 0x2ac0778813101e) (w 0xf3c2fe404f8c1a 0xbb417783050df6 0x3bc0d683bd009e 0x834015880b001e)) (q (w 0x111a027c4bd06d2 0x181c3c783cf109a 0x1b6404c817309ea 0x77400782d7015e) (w 0x203c01580ef1026 0x18405985ac80c3 0x125a027c04f0c1a 0xf741ce87990586))) (q (q (w 0x874277804d06be 0x21240d3856d004a 0x77400681ad0156 0x204c02081850c42) (w 0x11a012c4bd01de 0x5cc159873300e2 0x16b441782f1015e 0x2d43068815001e)) (q (w 0x83401280950166 0x6144078369001e 0x6c440a804f0082 0x9625e80ef1026) (w 0x106015829b0e01 0x2042023c07d0711 0x94026c00f0782 0x13e0428830804b)))) (q (q (q (w 0x205430680610b5a 0xee43d74061804a 0x26402f4073801e 0x9bc05781730db6) (w 0x914411881f04f2 0x1b42a3830705da 0x1cc020838d0d0a 0x3c030808902d6)) (q (w 0x109a020c02b004a 0x91415482b1026a 0xda404a880b0056 0x13c417405f801e) (w 0x104012800f00be 0x19940214025809a 0x38c06e869f0ca2 0x67c2cc870501ca))) (q (q (w 0x175422a85d88083 0x121c09b80410bba 0x1b8c00d804b078a 0x28c2c3832b0faa) (w 0x1941e0814b0142 0xba417582e501de 0x94114802b001e 0x1f0418384588083)) (q (w 0x2400684a507c2 0xba4172802b0082 0x1b8a020c00f004a 0xa6405087e307a6) (w 0x2400783c10056 0x1060208025001a 0x10425283e10469 0x9417482e50056))))) (q (q (q (q (w 0x961158767001e 0x10601282cb06d1 0x102012c2cb0049 0x940044041809a) (w 0xf843a484a8804b 0xb94012800d094a 0x36015800f0082 0x1792007c19f02f9)) (q (w 0x17b2012c5c70156 0xdfa015c5cf0156 0x1212020c00d055e 0x3418d404d801a) (w 0x17e05d876c809f 0x10610880750081 0x1863ed874709c9 0x2032036c0a70ed9))) (q (q (w 0x10040544073850a 0x2260b4822280fb 0x153c44083c500e5 0x2663d087da812b) (w 0x19fa070c00d09bd 0x3419f40e78aea 0x3f6006834281df 0xe0a084c00d0689)) (q (w 0x343c04137801a 0x5f60068840827f 0x1b820cac00d05e9 0x34040419f801a) (w 0x69e00686ec8103 0x12520d6c00d08b5 0x343a641af801a 0x75e00687ca8363)))) (q (q (q (w 0x165a0f3c00d0e25 0x3420141ff801a 0xe00680028437 0x1120f0c00d03c1) (w 0x342944045801a 0x8a600686f2843b 0x2082115c00d0a35 0x3437a4235801a)) (q (w 0x92600688648483 0x1012127c00d10c5 0x343b94253801a 0x34e00680d284c3) (w 0x1512078c00d01e1 0x340e94263801a 0x9be00686d083a7 0x138a13bc00d0f6d))) (q (q (w 0x341634279801a 0x9ae006826a8507 0x127a143c00d0591 0x3425f428f801a) (w 0xa860068436852f 0x99a153c00d0dd5 0x3429c4267801a 0x3600680c88553)) (q (w 0xa064c071026d 0x21d407e42ab82b2 0xac60ad8002855f 0x23e40af87710005) (w 0x4040a942b3844e 0x2141924005800a 0x13e42c1833c8203 0xad610681af033e)))))) (q (q (q (q (q (w 0x65435d81790201 0x12c32081d904c6 0x195c03d809f0b1e 0x184433586a9056a) (w 0x1afc0b982650726 0x1aac05685f9064e 0x1b0c3f688d7014e 0xb3203dc5bb0d7e)) (q (w 0x1aec0cf8583110e 0x21434d80610cae 0x204442280710036 0x17e410b83931062) (w 0x186053807b0166 0x1afc03087ed0cf9 0x1ee0cf84ee80c3 0xbf415c80a71089))) (q (q (w 0x1aac03080a70786 0x1841e182fd0046 0x75a011c6ab014e 0x1ac051409f8eca) (w 0xf0c011814f0062 0x156a011c061014e 0x1afc2158447033e 0x10a413186ba80c3)) (q (w 0x20c400e84ed0036 0x1afc01182d700c2 0x5a43f580028047 0x284011815f0d7e) (w 0x67c0934023814e 0x2b41bb85f880c3 0x17e2011c0230b76 0x2bc2dd80ab0166)))) (q (q (q (w 0x1fda011c0230bb6 0x5240ac406b88d2 0x38617d80e08203 0x422093c19f1129) (w 0x2bc154414985f6 0x9962b581b0829f 0x102154c1310c71 0x4b40ba40418732)) (q (w 0x5d628481d6825b 0x7fa15ac511035d 0x15540ff42b9900a 0x10b40cf88688587) (w 0x84c01b818a858f 0x25c11281b9037a 0x6bc0b8816d09f2 0xa1415c4037824e))) (q (q (w 0x62e04f849082e3 0xae616d82d90a0d 0x202164c0ad0469 0xabc0f3408188d2) (w 0x5cc02642af849a 0x62e106818a8597 0x55a166c4690491 0x21d40f34157825e)) (q (w 0xb6e161841c85b3 0x11ca176c1d90cb1 0x8340c5848d063a 0x10a2177c19f0b06) (w 0x61a178c2990266 0x5a41584187852a 0x9340a4429582be 0xbd63ea826e8293))))) (q (q (q (q (w 0x109204fc09f0fb5 0x1eac06c41318262 0x14407e42fd821a 0xc0e3ff80a485ff) (w 0xc1e00d877d10a1 0x7fa187c3f3081d 0x18dc001431b8de2 0xc9e0c884ae864b)) (q (w 0xc0b480190995 0xc9c08e81fb025e 0x1dac06d867b040a 0xd6c07e432b8322) (w 0x1d74123805d0cde 0x23e41e884ef0e36 0x4d400c80031196 0x7a42e5867f02ae))) (q (q (w 0xc9c0fd814511de 0x12c3b582050356 0x19ec195881704aa 0x81415a41578322) (w 0x6412a808f039e 0x644257808f03f6 0xf441a5883c83d3 0x3620fdc2d50e0e)) (q (w 0xfd4230818d07ce 0x7c16a81fb01e6 0x21440c8861028a 0x366047819103d2) (w 0x51417e88d509a5 0x6ac08681911032 0x23540ed8806828b 0x7416a88cb07ea)))) (q (q (q (w 0x72408681ab028a 0x64404780d9039a 0x5142a040d982ae 0x5160c881c9039a) (w 0xcd20a3c3e5028d 0x21ec16840c5818a 0x9cc18741578d96 0x171c0f28658831b)) (q (w 0x736176862e8357 0x76e31f81d90d81 0x9ba0f4c1d90a25 0x8342ca41fb82e6) (w 0x3be12680ee84ab 0x51e21181470851 0x1492139c44f0cf5 0x312176c5270e5a))) (q (q (w 0xb4a062c1f50272 0xf1c29242e985d2 0x82c2f442fd849a 0xc9e0928278861f) (w 0x9e2195c169088d 0x16fa196c0750416 0x47c24d433183ca 0x47e0e881d504ea)) (q (w 0x105a029c0530305 0x1ca20c1c29f054a 0x3c413b84ef036a 0x3c61068125033e) (w 0x6d632983c70ca1 0x3b4153833b0379 0x1bc41f683cb0a7e 0x3b60d7809703fe))))))) (q (q (q (q (q (q (w 0x91213ac2eb0fb1 0x1a0a138c32904e2 0xf6434886a9119a 0x70435d427787be) (w 0x49a0e0c6b50d86 0x5cc164429f8faa 0x96614c8258854b 0xa9e246889d06b1)) (q (w 0x564194c15f0099 0xcd60b481268667 0x42219dc2630be9 0x5a4155433d85b2) (w 0x23fc11b433f82be 0x17ec11182270662 0xa1a2c07b0687 0x88c0af81690f7e))) (q (q (w 0x6bc15a84f9014e 0xaf420d4237846e 0x1e1c08e842d0886 0x17cc19f85f50802) (w 0x56c06d80f51162 0x67c2ad85fb02be 0x7fc37881d70aa2 0x8dc0d784f90686)) (q (w 0x88c45f8330857b 0x6bc0e984f9014e 0x17ec15e800302d2 0xcfc1a242bd846e) (w 0xaf615e801b0687 0x88c1988085117d 0x6bc13584f9014e 0x179411b85fb02d2)))) (q (q (q (w 0x4bc1a14237857a 0xaf42f282370006 0xaf606787ee846f 0x7c6097808503e1) (w 0x67c215855b0655 0x4d4100801d084e 0x81412a82630bea 0x1c32195c169046e)) (q (w 0x5f436f8005010a 0x15cc0d784cf0366 0x78c23c4343833e 0xc5415c88430816) (w 0x67c2ad85730686 0x23c2fc81fd02ea 0x17ec2f385df0bde 0x5e4109821502d2))) (q (q (w 0x81419582550ed6 0x29c3b341fd846e 0x7f42f185fb04c2 0x7f611b816904aa) (w 0x7f42f081f104a9 0x17ca0fec5f1046e 0x10ac1fa83c505da 0x96440182f1067e)) (q (w 0x7f42f485fb0266 0x84c1114237848e 0x9d4189847b03be 0x67c277855b0e9e) (w 0x17ec2f385df0be2 0xcea109c2d105ae 0xbac2cf823702e6 0x84c2f082d105ae))))) (q (q (q (q (w 0x7f60fe85e905aa 0x134137885f0bc9 0x7c00e833f0032 0x23c12a401d83fa) (w 0x742fb408f840a 0xfe408c88bc803b 0x9f408d84108233 0x69c18c848a8237)) (q (w 0x88c421850708da 0x10240cf858309de 0x69e0cf855b088a 0x17f20aac19b02a9) (w 0x16da0cdc0f70696 0x2d42c341fd82e6 0x11342b782ee8427 0x83c20c81e10e6e))) (q (q (w 0x12ac0ff8555085a 0x8de10682c7035e 0x8dc22682bf0889 0x1e3c107841903c2) (w 0x6bc25581ff0aaa 0xa8c10682c7063a 0x1612107c42d0316 0x754151820f04da)) (q (w 0x1e3c3948263088a 0xc740d784f903fe 0x10b40c5820d058e 0x8dc145800283ab) (w 0x184c0ea815f02d2 0x196435e86ad0cda 0x6ec04d825283ab 0x7540e8817b0a26)))) (q (q (q (w 0x8340d7809709f2 0x144c01b409b8cb2 0xfe432080db03b2 0xffc461862b0a66) (w 0x1844131821d02d2 0x1b0c20983d50d52 0x19f201bc1af09f2 0x6b420f846d0572)) (q (w 0x5a422087370c56 0x1aa4335861102be 0x1afa0bdc2d7085a 0x756011862b066a) (w 0x176c0ea81e50d85 0x18ac0b486be841f 0x17e405e8570846f 0x9bc28c82170cae))) (q (q (w 0x1b0c0ec8641046e 0x7540cf84ef041e 0x2c42c340bd8046 0x1aac0f880bc8163) (w 0x474160841a83ab 0x155401180bd0666 0x10b40ea865703fe 0x7640de420f8cfa)) (q (w 0x56c29980db0c82 0xa4c0af83ff1186 0x1e3c36180bd0fbe 0x8de35d83d503fe) (w 0x6bc04b804b041e 0x102c231420f8d76 0x5640af84450a4e 0x106c406811d0246)))))) (q (q (q (q (q (w 0x1aa430882d104fe 0x1cac0ff85550f1e 0x2f40cf8583085a 0x56416b823682b3) (w 0x1b0c02586bb041e 0x75432b81af012e 0x83e0ee81bc82b3 0x75432b80230099)) (q (w 0x8dc0af88b0846f 0x19020acc159017a 0xad40af81d90ee2 0x195c10680bd009a) (w 0x9661ad82fe846f 0x162a0d2c1a50ec5 0x76401180bd0552 0x9d6172883684db))) (q (q (w 0x8c0ea82370d85 0x1f3c0b584d483ab 0x1afa041c3650106 0x5ea0b5c023006e) (w 0x76413088df08de 0x1b0c2b98555006e 0x8c35f819f03fe 0xde35d81d50d6a)) (q (w 0xdc0cf84ef04d9 0x5ec0b540378d86 0x130c0bc812902d7 0x5b40e7849b0392) (w 0x8340268513113a 0x2f40a886a90c22 0x7fc2aa81af0956 0x8c361825702b2)))) (q (q (q (w 0x190435f819f09de 0x5ac0e04037806e 0xdc32b89030d76 0x8c05e86c304ae) (w 0x67c2ad84ef07a6 0x75435f81ff0aaa 0x1fc414685ca8047 0x22bc2e540378ba6)) (q (w 0xde01b83610ba6 0xefc14b876d04d1 0x2f62ee85d506aa 0x12ec0f941298bb2) (w 0x50417b849b05f2 0x210c283415988d2 0x6740ac82cd072a 0x15ac2e885c90b82))) (q (q (w 0x56620481070362 0x10cc17b850302a9 0x564247848d072a 0x11a42e885c90b82) (w 0x6c42b5819f0b06 0xfda083c409020e 0xbcc1a38451078a 0x11f408385cf0fd2)) (q (w 0x67c0d885730ad6 0xd54011846902fa 0x104c2e987f1053a 0x17642ee812907d2) (w 0x2341a38882820f 0xd841b285d3020e 0xadc03941078252 0x13e42aa8123113a))))) (q (q (q (q (w 0x6bc0ff8171058e 0xfa42ee85c7041a 0x8a039c5d7085a 0xb342c182f3012a) (w 0xe6410b88e3009e 0xe7c2df404f885a 0x17741b08073009e 0x41c2eb85d9006e)) (q (w 0x1f3c1848082806f 0x1ce23482c6809f 0x171c10682910046 0x17742e987f1009e) (w 0x41c2eb85d9076a 0x105a027c0370b9e 0x9fc44083c50586 0x1cc01187010612))) (q (q (w 0x173c027801d042e 0xed42ec842d006e 0x41c2eb85dd06c2 0x7c201bc5d9017a) (w 0x9842ee404f8ba6 0x12c42ec81690b8a 0x13c2e18767014e 0x167415285be809f)) (q (w 0x171c2ec88310712 0x5cc11a4083809e 0xa1c0208022812b 0x1e42e785bf0416) (w 0x17140418071010e 0x112020c04f0b8e 0x1c7c27787410732 0xbcc2e785bf02e6)))) (q (q (q (w 0xd3c04380790b3a 0x10402e872300be 0xdc2ec804f0b8e 0x1061568022806f) (w 0x173a022c42b0315 0x3f408482fb0022 0x13e234822a8023 0x10c4124405f85f6)) (q (w 0x7440624083872e 0x8a05ec105030a 0xc2401140c58ede 0x41e0c7802281fb) (w 0x8a094c4610045 0xf3c011415588be 0x5ae22583d482b3 0xc320b6c3050045))) (q (q (w 0x112c18841718896 0x62e0c8802282f7 0x8a0c7c8830045 0xc8c01141918db6) (w 0x7064168022833b 0x8a0e4c5810045 0x6a4011408d811a 0x74622587c28353)) (q (w 0x8a0eac44b09fd 0x11d401141f1879a 0x8ae45a802283e7 0x234a11bc44b11b1) (w 0x215401142498896 0x9b62fe802284d3 0x8a061c0c30045 0x1f94011427d8512)))))))) (q (q (q (q (q (q (w 0xa2e225828e8513 0x32146c4e10045 0x1a34011400d8896 0xa46225831e851f) (w 0x22a0cbc44b032d 0x112c073408b8896 0xa4e40c802281cf 0x8a14bc2cf0045)) (q (w 0x51401140d981b2 0xa763b48022828b 0x8a0c4c44b0311 0x9c4011408f811e) (w 0x9de225827684e3 0x8a0cdc19b0045 0x1c5432a40239036 0x1a5c09285688547))) (q (q (w 0x5da152c64b0d32 0x864059878d0f66 0x40409780850402 0x21409782010406) (w 0x84406981f88203 0x72069c0750732 0x161c02c80370156 0xde05380a3014e)) (q (w 0x9a097c1850329 0x22da013c1ff078e 0xa9400141778802 0x5520fcc0db01ea) (w 0x83415a415585e6 0x80e48184888403 0x1a72108c1591205 0x17c210cc5fb00ea)))) (q (q (q (w 0x1342152c5d30156 0x17ea154c453015a 0x5d2156c5bd015a 0x40400142b785f6) (w 0x9a15fc64f0573 0x8140394027885a 0x5e421e86a30ed6 0x1abc12486a702ea)) (q (w 0x9a4349849d05f6 0x35406883e107ce 0xe7c00e407381ae 0x1b413742c1842e) (w 0x1cc35381690582 0xcba036c1010006 0xf840e440738096 0xa9a0e4c24307ce))) (q (q (w 0x1d9427783950302 0x67c12781750daa 0x198c30581b103ae 0x72412486a705f6) (w 0x834349849d0d5e 0x35c068806d0c9e 0x37c2f8417581aa 0x1c842d981730592)) (q (w 0x60632786a700ba 0x1a9a036c06d02ea 0x35c180417582d2 0x1d9a124c0d501a2) (w 0x92403585d30172 0x1b435781b10daa 0x35c06a849d0392 0x4e43da406b81a2))))) (q (q (q (q (w 0x3fc0fa805508d6 0x212c18b806100ee 0xa1c44481850ac2 0x724035864f041a) (w 0x3441248693093a 0x12ac04b80d501ae 0x1abc0d8856b035e 0x4a035c06d0c76)) (q (w 0x4e068823d06ce 0x2bc09381730d4d 0x2cc2d980130ba6 0x3440f58249016a) (w 0x4e035806d01ae 0xaa40b3851d057d 0x35406b80d10b66 0x92442440778be2))) (q (q (w 0x17c403681af09f2 0x16402440b58026 0x2ec05a82a506ce 0x13e4035801300ee) (w 0x7ac1248243035e 0x18ec35780d701a2 0x804327401380da 0x982024c6af03b2)) (q (w 0x124080800302ea 0x13dc00940498d5e 0x1ae024863b0302 0x1f3a036c24302e1) (w 0x1b426c4077874a 0x2d61f083e704d2 0x1dc2f88175027d 0xf841f3826900da)))) (q (q (q (w 0x4c03580490c76 0x1a8c04f86a681ff 0xe4c07f80030262 0x1dc2f88217016a) (w 0xf9c1f0826900da 0x18ec035801307ca 0x22cc33a406d8092 0x5dc3c386a3049a)) (q (w 0x36c0b984530d5e 0x73c3f081990d4e 0x23cc15a81b104de 0x4c1f183e10a66) (w 0x193c10680490c76 0x35c06a806b093a 0x1a9a024c06d01a2 0x834024800304d6))) (q (q (w 0x193a024c06d0c9e 0x94a035c06d009a 0x1a9c0b984530076 0x12414e817900d6) (w 0x344036864f041a 0x4a024c0d501ae 0x4e02480a71022 0xaec06c808b02f5)) (q (w 0x1ae19a86548093 0x2002036c1090011 0x12a40bd40778696 0x1d3c19080770117) (w 0xfd40f940778026 0x214415e815d0326 0x21442787bf0036 0x5b417583c10142)))))) (q (q (q (q (w 0x1de009874f00ee 0x12c40082470679 0x1d3c0b6800905e6 0x53c2e340b58026) (w 0x34624c85610b4e 0x25c06880590115 0x194001804b035e 0x2d417580770ef2)) (q (w 0x166009874f0642 0xb4c050834b10e1 0xbd202cc0590ffe 0x8ec05382550efe) (w 0xc2c05088310712 0x17442b80490ffe 0x3c17a404980b2 0x161c12a80a1060e))) (q (q (w 0x12417583c10ece 0x12602c805700ba 0x1b202cc385074d 0xbcc02582470696) (w 0x1de0bc80c280db 0x1fc2045c0130489 0x4c37f40b58026 0x346009818e8187)) (q (w 0xa3a046c0130119 0x4c0a140d58026 0x366009815681af 0x61a07fc01304e1) (w 0x14410740138026 0xc09282da8203 0x4263228233045e 0x12627580490969)))) (q (q (q (w 0x4c611882330f79 0x13e1188233009d 0x8c41178543026d 0x8cc11683f08273) (w 0x53e3d387248287 0x8bc0abc51503fd 0x19b20b3c6690466 0x814171404f809e)) (q (w 0x133c04b80890e16 0x394292854909f2 0x19a40b48233045a 0x6842bb417183b2) (w 0x37414b849b07fe 0x19a4301866101b6 0x16a4048829681bb 0x111416b802d07fe))) (q (w 0x53c26e878f088e 0x56433481690366 0x1994062842b014e 0x130c06e861902e2) (w 0x4ec062812b0856 0x19a40b481ed023a 0x199c0b8866503b2 0x48c2050c32)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722170374),(1,1425454),(2,411078048925822023393198867443441444667426),(4,1753174),(6,846820507706404471567714803734),(7,85772108693537),(8,103371201042077302919839766),(9,129207784661199),(12,1261601),(14,1277980),(16,130305685299354),(17,1058466321506164850),(18,837755302798901281),(19,517976086736068650),(21,981870490875019297),(27,1761313),(28,52174511276858908223245567086349860904),(29,1187867),(30,129207784546474),(32,1058472919313989746),(33,247607957310063223078939590662),(34,15905554491),(35,1794205),(36,127008090284239),(38,3959816224),(39,942147),(41,11437373171306787553299),(44,121510397894859),(47,544998783407841367),(48,4026990640),(50,1490998),(51,13893189777),(52,113259362254895),(53,837701420286599200),(54,188030649950359),(57,270359),(59,1017933376915390515),(61,321),(62,13577348635934461648913),(63,1794193),(64,4464630029828141572125),(65,63779258458189),(68,1441214007192518703),(69,14228750536),(70,1058472919448469618),(71,100615783858237),(72,31074233840359391723712818653098762273),(73,111229809129352856005836879),(74,508939195633606673),(75,3547447),(76,1634868794323861564),(77,1053944575440068663),(78,10738647067),(79,62129588371516),(84,1657386792259280913),(88,1286297),(89,1286289),(90,14564384972),(91,12282175633),(94,52174531574135881641439197620817240110),(95,134706080940236),(96,7600743172038122463310),(97,127008761249990),(98,1062978720179241074),(99,203417369329699),(100,1558330689328922698),(101,14905419600110310195234),(104,1058472920253874290),(105,114860719424477891580616733),(106,968388832742522994),(107,98967926169768),(108,130306356666570),(111,1286294),(112,517964540790104090),(115,113257550340174),(116,10846928735012546469894),(117,1441214007125409839),(118,1349350270884799217797039792347705817379946530),(119,12618036865563303231567),(120,481917599413043247),(123,1040455772025569454),(124,126455515504777),(125,126456052441258),(126,120410953375858),(127,1058472920589369458),(128,11437526309087280939033),(129,126456052441248),(131,100617462112370),(132,102266259202115),(133,8486331036855090684078),(135,65288783422209257534333078),(140,127008761127078),(141,1908873),(143,7870322672225898957079418149060642),(144,213862125977699),(147,3758489632),(148,134155586650226),(150,129204361732241),(151,517946396499173398),(152,1666395088542457911),(155,1558295504352788506),(156,190225578680387),(159,3221487645),(161,1612345295944212527),(162,842273745968218226),(163,1058470170803470504),(164,103367400792108542871592982),(165,15772278959),(166,940945655496914586780666634288),(170,134155586125907),(171,62129588420682),(172,129208120270962),(178,13577348635934796931113),(179,876611),(181,15705333875),(182,118211795902578),(183,1441218403963764753),(184,6899627275751629709359),(187,108203325485551235583762470),(190,66528171720760),(193,1630361895557537869),(196,986405979695562867),(197,102816619585650),(198,15637995687),(200,1058473471284658290),(202,30790016974870),(203,8523413677836462268531),(205,571996610391591634844800704626),(206,124259109585010),(207,413),(209,126034796609696959604080660),(210,8523229028602338467990),(211,20106865615957339651762860502519447586),(212,8338914727845095194738),(213,102264782405689),(214,544999334170427496),(215,432),(216,420),(218,8634112156672665083962),(224,1062978720179503218),(226,828762947891413043),(230,102266795671609),(232,8486340044054076768371),(233,62126366777376),(234,837770147146154099),(235,416),(237,12214730809),(240,3959832618),(243,428),(244,1441218405171912736),(248,1058472919716937842),(249,124256894992498),(252,747786514412194790885234630746),(253,62126433763345),(254,1053921485226065969),(255,424),(257,71032952232065436533309608),(264,1058472918575865970),(265,157),(268,981870488727281691),(269,114860719424482289627127837),(270,62129588469840),(276,517972787932479526),(277,71032952232058840738758770),(282,32438814507037),(283,66528306159728),(288,544999334170386520),(293,129207784677578),(295,66528171753532),(297,32989308665882),(298,12483526717),(299,175929981050912),(300,12618117929805699014681),(304,66524144861216),(305,62129588273200),(306,371),(307,188030850195478),(309,62126433886240),(310,1017928976990388338),(311,4026925088),(313,1035941171509780551),(314,129206509478086),(315,1666451723256750181),(316,32989308600346),(317,8523413685532976595112),(318,1058472919582457970),(320,129758144454826),(321,544997681010171936),(323,517946946456313882),(324,1017914133046280306),(325,1035894442466934840),(326,1099007517198532722),(328,8486484176836486152307),(329,842273747041992818),(330,11140997169),(331,1058473471284396146),(335,95667175751712),(336,846820508149126327687409426454),(337,102265051283517),(341,11812552750),(342,85771571626017),(343,463919145969901590),(344,11812519982),(345,11806956639300933353504),(346,4026990624),(347,522480784801194034),(348,1531950),(354,127008761110703),(356,32438814482449),(357,62126366654481),(364,343),(365,58830449360938),(371,128656685768782),(372,13893181638),(382,886401642377635721902182555727),(385,13960339606),(391,927827290380279867),(395,111829881506892948957519927),(397,359),(402,11408908334),(403,481918149437284378),(404,11878752288),(406,50031738830877),(408,702645112874147868),(410,62126165450784),(412,1751936541212688390),(414,47834259308566),(415,11409432625),(416,12618090910408166268950),(420,15772287183),(427,4243215057748501389391),(437,1794255),(438,129208052793519),(442,15772385499),(444,122407096840672632358789126),(445,10537353361),(446,282280555164959807612756787240),(448,13872987473606244515896),(452,1286298),(468,36574175471422334782791712),(470,12618090910408166268998),(484,194620672491619),(485,194621209395299),(488,15705358563),(504,13208332681418425950255),(507,127008761389254),(509,127000640020519),(510,927843787483856943),(520,15638003880),(522,1053944574902657067),(538,837748699420827695),(541,15906472108),(555,15772434607),(572,931042135182631542382517485616),(580,8560329705972183711912),(585,1310743),(587,1666398390298755122),(589,14315123789751604543522),(595,1896072624640409638),(597,3547451),(601,14499591230488700059682),(603,14499591248083033849922),(605,3187043),(615,3547439),(621,3449143),(628,129361814882669232803545114),(636,3547457),(638,12282232985),(640,963872585039945786),(642,1310747),(645,122408203798455938494070850),(646,981886983817895994),(649,175925820325920),(654,1441184320109936669),(657,8634040080387332194393),(658,13208413754460270772294),(659,13577348635934797389872),(661,684613671330717783),(662,3416411),(664,3514715),(680,3416427),(681,14698602679),(682,3481963),(683,8486466127797655748697),(688,11437499272096421175318),(693,3449203),(707,1310877),(781,11745411227),(832,1035946125889749175),(867,1040432681274695830),(868,196819561537571),(874,3449209),(878,3383599),(879,13872496542763753201752),(881,15772434587),(888,3481959),(899,126458200187082),(901,11142297321521979711530),(912,1228945),(913,14429905050),(916,175925820325936),(929,3416379),(938,4464634531777025081376),(940,15906611372),(941,3449175),(946,3416445),(950,14429905056),(961,1035930179346415677),(962,8523413693780991590574),(963,13208413754460270542886),(967,3481969),(969,15906513068),(998,11585073225236054728730),(1004,9664077871),(1008,3449191),(1022,1712282),(1025,15772016806),(1030,1630365194696540234),(1042,6863017556719449718934),(1043,837753099548024890),(1048,1261713),(1050,972895730301067417),(1058,1663136),(1065,126458200187040),(1082,3514711),(1095,1058470172011749578),(1099,1657439569421631536),(1104,1253526),(1105,1499289),(1107,12282183833),(1112,15772025007),(1118,127008760987814),(1123,129208053055695),(1133,119857237393501),(1138,103367622207080622914215958),(1141,13960339627),(1147,1035927977906790439),(1151,12282175521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12242e4810d021d 0xffc1aa8063052e 0x4a4233847f0902 0x6f40dc804b02f2) (w 0x1b5405381590366 0xffc23c40dd89b6 0x156c06e80db052e 0x19a426686dd0daa)) (q (w 0x6ec03185c8821b 0x4a4036817900de 0x120c2338355051a 0x1b5426d875b08fe) (w 0x16a2031c0a702b2 0x112416b802d006a 0x46c08b80630abe 0xa5c45e811907fe))) (q (q (w 0x4340a980db0082 0x76433481690122 0x19b40b8866502b2 0xb605386670c32) (w 0x4641ff811b00c5 0x37406d8041052e 0x5a4016822309e6 0x19940ac81d90cd2)) (q (w 0x199c30c866d02e2 0x19b430c86690506 0x199418d8142805b 0x59c027802c806b) (w 0x1c441885a8805b 0x79c29881370052 0x18e118822f0cbe 0x18c0d481590069)))) (q (q (q (w 0x42433386190366 0x9940984063805a 0xb4322806300db 0xb4036864480c7) (w 0xa439085a880db 0x8c4116833d0096 0xa6031865d0c32 0x1e12031c1590025)) (q (w 0x18640d9803502b2 0x199c03680290cb6 0x4da01ac02d0212 0x564009865f013a) (w 0x1bc429881430cca 0x172405c81ff03ce 0x1974133804b00a2 0x1b416c8667006a))) (q (q (w 0x1864118822f0212 0x4e014865b005a 0x47416d836d0ccd 0x6cc119822f01f6) (w 0x12c09c40298026 0x8b40f3833d0a62 0x199a016c65f0462 0x9d405a403582ae)) (q (w 0x1d41c485e680db 0x8c4117813700e2 0x14445085c880df 0x6a432e82670096) (w 0x14c443a806f0cbe 0x844322815903ce 0x6cc0098029009e 0x19a4119822f006a))))) (q (q (q (q (w 0x56414d888e8027 0x191402281c08053 0xa41c980230536 0x2032011c0130c62) (w 0xe9404786690132 0x18c4119822f0726 0x422014c6670026 0x21c1c7801f0526)) (q (w 0x199c00986310052 0x56401a40238046 0x8bc0118669058a 0x8e00986310466) (w 0x19a4336831b0a49 0x8c3328233045a 0xa607e86808047 0x12c29680c90289))) (q (q (w 0x8bc116833d03ae 0x197c00986310462 0x56433340358046 0x1554292880d0cca) (w 0x1c409b852f0de2 0x8bc11681450512 0x62c33482310466 0x197c33680130c62)) (q (w 0xd432e805d0046 0xb201ac0130c62 0x13a2016c65d0046 0x29c29885e70416) (w 0x28c09c80df00e2 0xd4322805d0e46 0x18c401680230cbe 0x3da009c04f0026)))) (q (q (q (w 0x342011c15908ae 0x232016c08d0476 0x2fc09440358476 0xd418583510386) (w 0x31401e80ff005a 0x8e011804102b2 0x1044016c23903e1 0x6440888023003e)) (q (w 0xc2c06840238082 0x56401e808b04b6 0xa6411540358046 0x10621d80cd0822) (w 0xf413e80c502da 0x1160ac80350476 0x10440e1820304d9 0x104066834f117a))) (q (q (w 0x3fc13e80c50876 0xd40ce823b007a 0x70201ac04502b2 0x7c201ec035003e) (w 0xd401e8421047e 0x33c08384888083 0x3cc0c9404582b2 0x56414b8045028e)) (q (w 0x4640678824808b 0x564022818d0822 0xa24067827a808b 0x115c09a804503e6) (w 0x564068825f0696 0xd401e84210046 0x108401640238082 0x8a016c035007a)))))) (q (q (q (q (q (w 0x1084020802d01b2 0x1472011c035007a 0x7a432a402d8156 0x29201ac63f0d82) (w 0xfda01ec1590dc6 0xa8c15a404184ba 0x8940828038808b 0xe627c84ab044e)) (q (w 0x12da027c0130a15 0x4c19c40518026 0x6009800080df 0xde2021c0130085) (w 0x4c0d3408b8026 0x23605685f68027 0x9ba047c3310bf5 0x1e412a409182be))) (q (q (w 0x78c24d4099810a 0x95c1378127042a 0x55204ec19f09de 0x29636f80ef08ce) (w 0x11c401f817f0345 0x144259820703be 0x607484c10002 0x1d6201fc1330501)) (q (w 0xfc14d80870042 0x694363402186ea 0x1460968002807f 0x56c0ae811301ad) (w 0xcc08a8014816b 0x88409740158062 0x129c0d84031850e 0x824002403381da)))) (q (q (q (w 0x2e606d81bc800b 0x2d205fc8b10005 0xfe07a86c7007e 0x134289821f0179) (w 0x75c3a1819f09de 0xbec04040b583a6 0xe60b080388103 0x1f32016c1e50059)) (q (w 0x1b205ec643041a 0xa036c04904ba 0x104024403f807e 0x190c05a86c08083) (w 0x73c09340498d5a 0x92c02c80d0816b 0xcfa02cc1590742 0x83401c401b8036))) (q (q (w 0x19543528415009a 0x76404d4039835e 0x2d40e5409b83b6 0x60c2178442816b) (w 0x125c06d81c4818b 0xd3c12382f30f0e 0x13c004805b106a 0x78c21884330196)) (q (w 0x95c0e781cd0356 0x1f842b5847f035a 0x10041aa84ef0ae6 0x1954120819f0362) (w 0x11a432686010ca2 0x17640f2804480b7 0x32e06a83488193 0x33635b81490d39))))) (q (q (q (q (w 0x19fa03dc07b0565 0x77424140c18182 0x1c2c09e8032819f 0xa6c0c440338a4e) (w 0x33c32c40d1810e 0x34c2d740cf8b8e 0x100401940d38b3e 0x180432a8659086a)) (q (w 0x156c0d784cf0c9a 0x1a72019c0e5033e 0x87206bc6590436 0x36632385a705ba) (w 0x13c0be81b70681 0x20c15b83c90a7a 0x1964325846900be 0x13e0f388750caa))) (q (q (w 0xa041c1330005 0x3d400140dd82ba 0x3b6401800281d3 0x42a077c15103a1) (w 0x52c00140f382a2 0x3de22b800281eb 0xa7a07cc15101f1 0x5440cd40fb82a2)) (q (w 0x3fe1b6800281fb 0xa083c61b0005 0x40c00140218042 0x40e01b80088007) (w 0x402084c505064d 0x209c067825907f6 0xc92067c6590b8e 0x6cc07f4101823a)))) (q (q (q (w 0x42e05985a681ff 0xad40b982550a26 0x6cc01a81d904c2 0xe0201ac19f09de) (w 0xcdc24b410d88d2 0xa2c08681850ac2 0x6bc04b819f0ae6 0x54a086c1b10ad6)) (q (w 0x1f64019806103de 0x25c07281b9099e 0x6f40258721035e 0x4340d7809701ca) (w 0x40c07f841303b2 0x3ac3594033806a 0x13bc0ec80330ca2 0xf2a019c0ff033e))) (q (q (w 0x1c0df83f1030a 0x14c25d806f00aa 0x74c0448103023e 0x1f8410680ff11ee) (w 0x6c427784cf012e 0x104c0d9819f035e 0x1adc35686130cb2 0xa52003c0330d82)) (q (w 0xce39481bd01b6 0x95201ac173024d 0x98415a81730216 0x6cc32c81cd0caa) (w 0xad40ec804880a7 0x14c10982550366 0x11c02740498826 0x193408183e90826))))))) (q (q (q (q (q (q (w 0x13a037c0070092 0x2b42d38831010e 0x104c326806f0bca 0x1c024810307d2) (w 0x7642498194809f 0x22a037c0a7030a 0xc40df833d0016 0xc5c1e4853d00e6)) (q (w 0x1bc309869d05f6 0x40c1f48413008e 0x6c42b581af012e 0xec05e400b830a) (w 0x12ac005806f055a 0x12400381b3035e 0x74c360400b809e 0x56407e803c8063))) (q (q (w 0xf60ac80f68077 0xec011805906e9 0x2c0d98007007a 0x2e16585b4800f) (w 0x14c05381b30005 0x264286809e8007 0x194c05080b1010e 0x12c05c81068077)) (q (w 0x33a01ec7211062 0x21d400180070076 0x6bc0f38573012e 0x40c0538655033e) (w 0xdec2d3400380a6 0x4c12a807905be 0x19640e6816500c2 0x67c21682630ab6)))) (q (q (q (w 0x194c32a800302d2 0x1c0d986010c9a 0x13bc04d85128007 0xc00381b3033e) (w 0xee07181bc8027 0xf60d780970079 0x26c05384930065 0x67c27780030366)) (q (w 0x1c00981af012e 0x12642280668067 0x29c2dc85870119 0x26c019803d009f) (w 0xce00980070366 0x67c27780eb0005 0x15401d403d8066 0x7840b081630086))) (q (q (w 0x1a9435c841501e2 0xc0d9809b007a 0x4c08181af012e 0x175a001c033000e) (w 0x192003c5b7015e 0x57c44b40138006 0x47413f82ab05a2 0x6d42168027101a)) (q (w 0x156c32986550ca2 0x9e0eb8551033e 0x9e2019c1fd0099 0x1c412a826f0202) (w 0xee02e872301be 0x1c1c00f83290555 0x4c07a80270076 0xdc0538852804f))))) (q (q (q (q (w 0x169c0d580348077 0x35418140358caa 0x244155403d80ba 0x95401e8707003e) (w 0xec00980270426 0x41c3fe88ea803f 0x7c00980e901ba 0x9e02e80ee803f)) (q (w 0xee00f8013118e 0x4c463805d0195 0x74c31f403b8076 0x3ec11a8330807b) (w 0x228405d80350fb2 0x1aa01ac0a301be 0x23942ec40438356 0xdac02181d30d32))) (q (q (w 0x21d401a804b00ae 0x4c013800903ce 0xc432c4027803e 0x6aa013c01f004e) (w 0x196419a803500ae 0x74c01c40358caa 0xec01cc0350006 0x9e009801f004e)) (q (w 0x29c27e8049000d 0xee03c8024800f 0x13f42c38049001d 0x9e0098027014e) (w 0xcd426782070009 0x160b481af04d6 0x5a402f81210139 0x180432686550c96)))) (q (q (q (w 0x12645185d88087 0x8340f2835b0ea9 0x10c0e982370092 0x7c036836b0012) (w 0x4c013841307d2 0x173c04085be8087 0x10c031802280a7 0x140244043804e)) (q (w 0x16291835b024a 0x12024c2e90185 0x12412383ad1146 0x9dc17d80c7006a) (w 0x21d4267856b03f2 0x79c0d781b10012 0xc1b58041117a 0x5ac0cb83e9003e))) (q (q (w 0x1600980270086 0x140218039003d 0xc400f40058026 0x93a002c0050cb2) (w 0x14a018c2550a1a 0x40c01880ab09fa 0x161c1b58023003a 0xc0028065014e)) (q (w 0x236c0704035804e 0xd432c869d0432 0x8c08180a70b0e 0x9e013800506d6) (w 0x5a4044842d0299 0x1a01ac6530caa 0x160c12a80350212 0x7c0cf84ef0ab6)))))) (q (q (q (q (q (w 0xc0328587004e 0x1772003c005014e 0x1c2fd80ab09fa 0x1403280a70b0e) (w 0xf431740058006 0x154c14840078006 0x1402e81d501d2 0x9e0af80be803f)) (q (w 0x196201ac00500d1 0x7c068403980b6 0xb9c0d6403d8026 0x1bc420082fd01ce) (w 0xb2c2de404183fe 0xf400580330082 0x7c00480050072 0xa42005c07f0026))) (q (q (w 0x14005801300ba 0x194403e85a68073 0xf600286590c8e 0x9343c380db01d9) (w 0x1bc402681730b56 0x944000404183fe 0x1494062814105c2 0x5dc293826f0892)) (q (w 0x19e40b9816f078e 0x75c00280030b56 0x6bc27c85550f1e 0x7fc37884010d92) (w 0x417e80928003 0x1e3c00284010082 0x17ea000c1ff0de2 0x16f40b982c901be)))) (q (q (q (w 0x1752000c7210002 0x9bc0f287830162 0x1adc2da8173024e 0x1e3c390803d0002) (w 0x304006400183fe 0x155c150400d8ce2 0x44006824d019a 0x9dc000804b00ae)) (q (w 0x21d42b580390012 0x1400581e70362 0x57c05a40018026 0x14ac157400b8562) (w 0x36c005804b00ae 0x9cc06886b90452 0x19ec009801f0012 0x436086b3000a))) (q (q (w 0xd6c45085d88017 0x240a483570096 0x21d40058699003e 0x19ec35986c103ce) (w 0x600280130002 0x2e0b9878304dd 0x142d5830f03f5 0xc0148064801b)) (q (w 0x100406c4011800a 0x1fc00286590ca6 0x2542fd401f8042 0x228c2ce40298b7a) (w 0x100405280a906b6 0x1e3c2b988750052 0x7fc0cf81e7001a 0x1fc004801f07a2))))) (q (q (q (q (w 0x440098021008e 0x2c2da40098002 0x2603f80470012 0x7942ec8087114d) (w 0x18fc3608047008a 0x9ba004c0030012 0x2e1098255004e 0x17428081ab0905)) (q (w 0xf42008721016e 0x34a006c6590ca2 0x954019822702e6 0x160c0d784ab09f2) (w 0x460f38531033e 0x44113801b1061 0x7fc3c7800d04aa 0x67c2b981af09f2))) (q (q (w 0x4c10980090016 0x94c091837c8023 0x1d419681df026e 0x1ae41138105050a) (w 0x195433d86990d82 0xa8c2fb80450d4a 0x13e400182130022 0x2c0f38531035e)) (q (w 0x60008009000a 0x141fe4009800e 0x14041d4400b8002 0x4632c86510356) (w 0x9ac19a820b011d 0x32436040118022 0x1db405984fd0022 0x2600080090176)))) (q (q (q (w 0x1a400081d30015 0x600080050012 0x4109825500f5 0x15c06440058026) (w 0x84c00286c1007e 0x1c000c0010026 0x13f401685d8800f 0xd405d80b30bee)) (q (w 0x1b0432a819f09de 0x60038001000a 0x10ec3c982390029 0x21140418017084e) (w 0x1605b883100a2 0x3400e821b0055 0x14c436a87430eca 0x79c0d881d70f1e))) (q (q (w 0x1fc10980b703fe 0x1e001800100ca 0x1d0c12a807703ed 0x1fc00381d70076) (w 0x1c400283d10426 0x29c01b8831016e 0x16001800100ca 0x3cc0e380f9005d)) (q (w 0x22412981cf02f2 0xec0cf84ef0132 0x20c400b84fd00e2 0xc0008065014e) (w 0x7943944005800a 0x3a003c6bd0bae 0x1447f80098426 0x16001800100ca)))))))) (q (q (q (w 0x2e41880e9020d 0x35c01888a300a5 0x1d0c3b2801d0156 0x8c0f381d70a62) (w 0x1403f80b30206 0x36001800100ca 0x1c00e81250659 0x5a445180250056)) (q (w 0x2c059819f09de 0x194002807f001a 0x192002c0030002 0x1e001800111fe) (w 0x1c00280090001 0x13f405585d8800b 0x13c05380b30bee 0xc0008065000a))) (q (w 0x2001c0850003 0xe2400e40018572 0x441887d9027e 0x30032) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518804 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1497 u95 95) u125 125),Z2652,Z3985⟩,⟨(R u69 Z653 69),Z1854,(R (R Z3094 u59 59) u64 64),Z4114⟩,⟨(R u18 Z972 18),Z2086,Z3635,(R u18 Z972 18)⟩,⟨Z1242,(R Z2300 u61 61),Z3868,Z1242⟩⟩,⟨⟨(R (R u69 Z244 69) u71 71),(R u32 Z1618 32),Z2736,Z4026⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R u34 Z1910 34),Z3327,Z4142⟩,⟨Z1027,(R u98 Z2148 98),Z3699,Z1027⟩,⟨(R u18 Z1306 18),(R u112 Z2356 112),Z3898,(R u18 Z1306 18)⟩⟩,⟨⟨Z471,(R u98 Z1740 98),Z2878,Z4047⟩,⟨(R u112 Z821 112),(R u7 Z1962 7),Z3500,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u18 Z1094 18),(R Z2193 u59 59),Z3784,(R u18 Z1094 18)⟩,⟨Z1369,(R u128 (R u112 Z2481 112) 128),Z3920,Z1369⟩⟩,⟨⟨Z565,(R (R Z1795 u67 67) u97 97),(R (R Z2960 u123 123) u125 125),Z4087⟩,⟨Z926,Z2030,Z3589,Z926⟩,⟨(R u32 Z1184 32),(R u112 Z2250 112),Z3829,(R u32 Z1184 32)⟩,⟨(R u32 Z1411 32),(R u98 (R u82 Z2577 82) 98),Z3943,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1502 32),Z2664,Z3997⟩,⟨(R u79 Z660 79),Z1880,(R u62 Z3196 62),Z4119⟩,⟨Z995,Z2102,Z3644,Z995⟩,⟨Z1259,Z2320,Z3876,Z1259⟩⟩,⟨⟨(R u7 Z310 7),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2752 u119 119) u125 125),(R Z4030 u120 120)⟩,⟨Z788,(R u98 Z1932 98),Z3335,Z4147⟩,⟨(R Z1046 u5 5),(R u98 Z2157 98),Z3722,(R Z1046 u5 5)⟩,⟨(R u82 Z1323 82),(R u112 Z2370 112),Z3904,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1751,(R (R Z2884 u55 55) u64 64),Z4054⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3525,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),Z2200,Z3792,(R u82 Z1113 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2511,Z3926,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z590,(R u34 Z1801 34),(R u62 Z2966 62),(R Z4095 u120 120)⟩,⟨Z938,(R u112 Z2042 112),Z3595,Z938⟩,⟨(R u32 Z1191 32),Z2258,Z3835,(R u32 Z1191 32)⟩,⟨Z1428,Z2594,Z3949,Z1428⟩⟩⟩,⟨⟨⟨Z159,(R u62 Z1510 62),(R (R Z2699 u120 120) u124 124),Z4011⟩,⟨Z719,(R u69 Z1887 69),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4125⟩,⟨(R u82 Z1000 82),(R (R Z2116 u73 73) u97 97),Z3670,(R u82 Z1000 82)⟩,⟨Z1274,(R (R Z2328 u111 111) u125 125),Z3881,Z1274⟩⟩,⟨⟨(R Z401 u71 71),(R u34 (R u1 Z1668 1) 34),(R u62 Z2767 62),Z4036⟩,⟨(R u79 Z804 79),(R u98 Z1943 98),Z3437,Z4153⟩,⟨Z1064,Z2170,Z3739,Z1064⟩,⟨(R u82 Z1332 82),(R u63 Z2399 63),Z3910,(R u82 Z1332 82)⟩⟩,⟨⟨Z522,Z1766,(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨(R u82 Z909 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3553,(R u82 Z909 82)⟩,⟨Z1129,(R (R Z2221 u111 111) u123 123),Z3803,Z1129⟩,⟨(R u32 Z1395 32),(R (R Z2537 u81 81) u97 97),Z3932,(R u32 Z1395 32)⟩⟩,⟨⟨Z618,(R u98 Z1827 98),Z2981,Z4104⟩,⟨Z950,(R Z2060 u120 120),Z3615,Z950⟩,⟨(R u32 Z1200 32),Z2277,Z3854,(R u32 Z1200 32)⟩,⟨Z1453,(R (R Z2620 u55 55) u59 59),Z3954,Z1453⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1534,(R (R Z2722 u55 55) u61 61),Z4020⟩,⟨(R u79 Z751 79),(R u69 Z1894 69),Z3318,(R Z4129 u120 120)⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3686,(R u82 Z1011 82)⟩,⟨Z1288,(R u62 Z2339 62),Z3885,Z1288⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1735 98),(R (R Z2801 u120 120) u126 126),Z4042⟩,⟨(R u112 (R u79 Z810 79) 112),Z1955,Z3493,(R Z4158 u120 120)⟩,⟨(R u18 Z1077 18),Z2177,Z3763,(R u18 Z1077 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u112 Z2476 112),(R Z3914 u120 120),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z545 79),Z1778,Z2947,(R Z4063 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2014,Z3574,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2231,Z3823,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u32 Z1401 32),(R u34 (R u18 Z2551 18) 34),(R Z3936 u120 120),(R u32 Z1401 32)⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1837 98),Z3086,Z4109⟩,⟨(R (R Z966 u67 67) u81 81),Z2070,Z3619,(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,Z2287,Z3861,Z1235⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3958,(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1499 u95 95) u125 125),Z2654,Z3989⟩,⟨Z654,Z1860,(R (R Z3096 u59 59) u64 64),Z4116⟩,⟨(R u18 Z974 18),Z2091,Z3637,(R u18 Z974 18)⟩,⟨Z1247,(R Z2302 u61 61),Z3873,Z1247⟩⟩,⟨⟨(R u69 Z277 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z4027⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R u34 Z1916 34),Z3328,Z4144⟩,⟨Z1032,(R u98 Z2151 98),Z3703,Z1032⟩,⟨Z1311,(R u112 Z2357 112),Z3900,Z1311⟩⟩,⟨⟨Z472,(R u98 Z1742 98),(R (R Z2880 u55 55) u64 64),(R Z4048 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1963,Z3510,(R Z4165 u124 124)⟩,⟨(R u82 Z1103 82),(R Z2195 u59 59),Z3787,(R u82 Z1103 82)⟩,⟨Z1381,(R u112 (R Z2483 u111 111) 112),Z3922,Z1381⟩⟩,⟨⟨Z572,(R (R Z1796 u67 67) u97 97),(R (R Z2961 u123 123) u125 125),Z4088⟩,⟨Z934,(R Z2033 u48 48),Z3591,Z934⟩,⟨(R u32 Z1187 32),Z2253,Z3830,(R u32 Z1187 32)⟩,⟨(R u32 Z1412 32),(R u98 (R u82 Z2583 82) 98),Z3944,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1503 32),Z2665,Z4002⟩,⟨(R u69 Z664 69),Z1881,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4120 u120 120)⟩,⟨(R u82 Z997 82),(R (R Z2112 u73 73) u97 97),Z3649,(R u82 Z997 82)⟩,⟨Z1260,(R (R Z2323 u111 111) u125 125),Z3877,Z1260⟩⟩,⟨⟨Z353,(R (R u32 Z1632 32) u64 64),Z2753,Z4031⟩,⟨(R u32 Z789 32),(R u98 Z1936 98),Z3339,Z4148⟩,⟨(R Z1048 u5 5),(R u98 Z2160 98),Z3733,(R Z1048 u5 5)⟩,⟨(R u82 Z1325 82),(R Z2380 u126 126),Z3906,(R u82 Z1325 82)⟩⟩,⟨⟨Z512,Z1752,Z2912,Z4055⟩,⟨(R u18 (R Z900 u2 2) 18),Z1985,Z3536,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),Z2211,Z3799,(R u82 Z1115 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2512,Z3928,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z600,(R u34 Z1810 34),Z2969,Z4097⟩,⟨Z940,(R u112 Z2046 112),Z3596,Z940⟩,⟨Z1192,(R u112 Z2262 112),Z3837,Z1192⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z2615 u55 55) u59 59),Z3950,(R (R Z1442 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u62 (R u32 Z1513 32) 62),Z2700,(R Z4013 u124 124)⟩,⟨Z720,(R u69 Z1888 69),(R (R u62 Z3203 62) u64 64),Z4126⟩,⟨(R u82 Z1007 82),Z2117,Z3680,(R u82 Z1007 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2329,Z3882,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R Z403 u71 71),(R u34 (R u1 Z1669 1) 34),(R u62 Z2768 62),Z4038⟩,⟨(R u79 Z805 79),(R u98 Z1944 98),Z3488,(R Z4154 u120 120)⟩,⟨(R u69 Z1065 69),Z2171,Z3745,(R u69 Z1065 69)⟩,⟨Z1341,(R (R Z2404 u15 15) u48 48),Z3911,Z1341⟩⟩,⟨⟨Z528,Z1768,(R (R Z2934 u59 59) u61 61),Z4060⟩,⟨(R u82 Z910 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3559,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3805,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1398,(R (R Z2538 u81 81) u97 97),Z3933,Z1398⟩⟩,⟨⟨Z625,(R u98 Z1828 98),Z2989,Z4106⟩,⟨Z952,Z2064,Z3616,Z952⟩,⟨(R u32 Z1202 32),Z2278,Z3858,(R u32 Z1202 32)⟩,⟨Z1455,Z2630,Z3955,Z1455⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1548 u96 96) u126 126),(R (R Z2724 u55 55) u61 61),Z4022⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R u69 Z1898 69),Z3319,Z4130⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3691,(R u82 Z1012 82)⟩,⟨(R u18 Z1290 18),(R u62 Z2348 62),Z3886,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1736 98),(R (R Z2805 u120 120) u126 126),Z4043⟩,⟨(R u112 (R u79 Z812 79) 112),Z1958,Z3495,Z4159⟩,⟨(R u18 Z1081 18),Z2179,Z3765,(R u18 Z1081 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u128 (R u112 Z2477 112) 128),Z3915,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z548,Z1780,Z2948,Z4079⟩,⟨Z917,Z2017,Z3575,Z917⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2233,Z3826,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1403,(R u34 (R u18 Z2557 18) 34),Z3937,Z1403⟩⟩,⟨⟨(R u79 Z647 79),(R u98 Z1839 98),Z3087,(R Z4110 u120 120)⟩,⟨(R (R Z967 u67 67) u81 81),Z2076,Z3620,(R (R Z967 u67 67) u81 81)⟩,⟨Z1236,Z2294,Z3862,Z1236⟩,⟨Z1481,(R (R Z2645 u119 119) u123 123),(R Z3959 u124 124),Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1500,Z2655,Z3993⟩,⟨(R u79 (R u69 Z658 69) 79),Z1866,(R u62 Z3194 62),Z4117⟩,⟨(R u18 Z981 18),Z2093,Z3639,(R u18 Z981 18)⟩,⟨Z1248,Z2307,Z3874,Z1248⟩⟩,⟨⟨(R u69 Z282 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z4028⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 Z1917 34),Z3331,(R Z4145 u120 120)⟩,⟨Z1038,(R u98 Z2152 98),Z3716,Z1038⟩,⟨(R u82 Z1316 82),(R u112 Z2359 112),Z3901,(R u82 Z1316 82)⟩⟩,⟨⟨Z498,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2881 u55 55) u64 64),Z4051⟩,⟨(R u18 (R u1 Z836 1) 18),(R u7 Z1967 7),Z3517,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),(R Z2196 u59 59),Z3789,(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),Z2488,Z3923,(R Z1388 u95 95)⟩⟩,⟨⟨Z586,Z1799,(R (R Z2964 u123 123) u125 125),Z4091⟩,⟨Z935,(R u112 Z2039 112),Z3593,Z935⟩,⟨Z1189,(R u112 Z2254 112),Z3832,Z1189⟩,⟨(R u32 Z1413 32),(R u98 (R u82 Z2586 82) 98),Z3945,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨Z146,(R u62 (R u32 Z1504 32) 62),Z2670,Z4007⟩,⟨Z671,(R u69 Z1882 69),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4121⟩,⟨(R u82 Z998 82),(R (R Z2114 u73 73) u97 97),Z3661,(R u82 Z998 82)⟩,⟨Z1262,(R (R Z2325 u111 111) u125 125),Z3879,Z1262⟩⟩,⟨⟨(R u7 Z362 7),(R u34 (R u1 Z1663 1) 34),(R u62 Z2755 62),(R Z4032 u124 124)⟩,⟨(R u32 Z791 32),(R u98 Z1937 98),Z3341,(R Z4149 u124 124)⟩,⟨Z1053,(R u98 Z2161 98),Z3735,Z1053⟩,⟨(R u82 Z1329 82),(R u63 Z2394 63),Z3907,(R u82 Z1329 82)⟩⟩,⟨⟨Z515,Z1763,Z2921,Z4057⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),Z3539,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3800,(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2513,Z3929,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z614,(R u34 Z1811 34),(R u62 Z2977 62),(R Z4099 u124 124)⟩,⟨Z941,(R u112 Z2052 112),Z3613,Z941⟩,⟨(R u32 Z1197 32),(R u112 Z2267 112),Z3848,(R u32 Z1197 32)⟩,⟨Z1447,(R (R Z2616 u55 55) u59 59),Z3951,Z1447⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u62 (R u32 Z1515 32) 62),Z2710,Z4017⟩,⟨Z721,Z1892,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4127⟩,⟨(R u82 Z1008 82),(R u34 Z2119 34),Z3682,(R u82 Z1008 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u62 Z2335 62),Z3883,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R Z404 u71 71),(R u34 Z1719 34),Z2769,Z4039⟩,⟨(R u112 (R u79 Z807 79) 112),(R u98 Z1948 98),Z3489,Z4155⟩,⟨(R u69 Z1069 69),Z2172,Z3752,(R u69 Z1069 69)⟩,⟨Z1343,(R u128 (R u112 Z2473 112) 128),Z3912,Z1343⟩⟩,⟨⟨Z532,Z1770,(R (R Z2935 u59 59) u61 61),(R Z4061 u120 120)⟩,⟨(R u82 Z912 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3564,(R u82 Z912 82)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2223,Z3806,(R (R Z1176 u71 71) u95 95)⟩,⟨(R u32 Z1399 32),(R (R Z2539 u81 81) u97 97),Z3934,(R u32 Z1399 32)⟩⟩,⟨⟨Z628,(R u98 Z1829 98),(R (R Z3017 u124 124) u126 126),Z4107⟩,⟨Z961,Z2065,Z3617,Z961⟩,⟨Z1211,Z2281,Z3859,Z1211⟩,⟨(R (R Z1469 u31 31) u61 61),Z2636,Z3956,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1552 u96 96) u126 126),(R (R Z2726 u55 55) u61 61),Z4023⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),Z1905,Z3324,(R Z4131 u124 124)⟩,⟨Z1023,(R u34 Z2134 34),Z3694,Z1023⟩,⟨(R u18 Z1299 18),(R u62 Z2349 62),Z3895,(R u18 Z1299 18)⟩⟩,⟨⟨Z460,(R u98 Z1737 98),Z2871,Z4045⟩,⟨(R u112 Z816 112),Z1959,Z3496,(R Z4160 u124 124)⟩,⟨(R u18 Z1083 18),Z2183,Z3773,(R u18 Z1083 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u128 (R u112 Z2478 112) 128),(R Z3916 u124 124),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z557 79),Z1789,Z2958,Z4081⟩,⟨Z922,Z2021,Z3577,Z922⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2239,Z3827,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1404,(R u34 (R u18 Z2560 18) 34),(R Z3938 u124 124),Z1404⟩⟩,⟨⟨(R u79 Z648 79),(R u98 Z1841 98),(R (R Z3092 u59 59) u64 64),Z4111⟩,⟨Z970,Z2077,Z3632,Z970⟩,⟨Z1239,(R Z2297 u61 61),Z3864,Z1239⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3981,(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1501 32),Z2656,Z3995⟩,⟨(R u79 (R u69 Z659 69) 79),(R Z1874 u5 5),(R u62 Z3195 62),Z4118⟩,⟨(R u18 Z985 18),Z2096,Z3641,(R u18 Z985 18)⟩,⟨Z1256,Z2309,Z3875,Z1256⟩⟩,⟨⟨(R u7 Z307 7),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z4029⟩,⟨Z777,(R u34 Z1922 34),Z3333,(R Z4146 u120 120)⟩,⟨(R Z1044 u5 5),(R u98 Z2154 98),Z3719,(R Z1044 u5 5)⟩,⟨(R u82 Z1319 82),(R u112 Z2368 112),Z3902,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1746,(R (R Z2883 u55 55) u64 64),Z4053⟩,⟨(R u18 (R u1 Z838 1) 18),(R u7 Z1973 7),Z3521,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),Z2198,Z3791,(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2499,Z3924,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z588,(R u34 Z1800 34),Z2965,Z4093⟩,⟨Z937,Z2041,Z3594,Z937⟩,⟨(R u32 Z1190 32),(R u112 Z2256 112),Z3833,(R u32 Z1190 32)⟩,⟨Z1414,(R u98 (R u82 Z2587 82) 98),Z3947,Z1414⟩⟩⟩,⟨⟨⟨Z158,(R u62 Z1507 62),(R Z2696 u120 120),(R Z4009 u120 120)⟩,⟨Z675,Z1886,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4122 u124 124)⟩,⟨(R u82 Z999 82),(R (R Z2115 u73 73) u97 97),Z3665,(R u82 Z999 82)⟩,⟨Z1265,(R (R Z2326 u111 111) u125 125),Z3880,Z1265⟩⟩,⟨⟨(R Z400 u71 71),(R u34 (R u1 Z1666 1) 34),Z2756,Z4034⟩,⟨(R u32 Z794 32),(R u98 Z1942 98),Z3434,(R Z4150 u124 124)⟩,⟨(R u69 Z1063 69),(R u98 Z2163 98),Z3738,(R u69 Z1063 69)⟩,⟨(R u82 Z1331 82),(R u63 Z2396 63),Z3908,(R u82 Z1331 82)⟩⟩,⟨⟨Z520,Z1765,Z2922,Z4058⟩,⟨(R u82 Z907 82),(R (R Z2006 u71 71) u111 111),Z3543,(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),Z3801,(R u82 Z1121 82)⟩,⟨Z1394,Z2525,Z3930,Z1394⟩⟩,⟨⟨Z616,(R u98 Z1826 98),(R u62 Z2978 62),Z4103⟩,⟨Z948,(R u112 Z2055 112),Z3614,Z948⟩,⟨(R u32 Z1199 32),Z2276,Z3849,(R u32 Z1199 32)⟩,⟨Z1452,(R (R Z2619 u55 55) u59 59),Z3953,Z1452⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u62 (R u32 Z1516 32) 62),(R (R Z2721 u55 55) u61 61),Z4018⟩,⟨Z722,(R u69 Z1893 69),Z3317,Z4128⟩,⟨(R u82 Z1009 82),(R u34 Z2122 34),Z3684,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u62 Z2337 62),Z3884,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2789,Z4040⟩,⟨(R u79 Z808 79),(R u98 Z1950 98),Z3491,(R Z4156 u124 124)⟩,⟨Z1076,Z2174,Z3756,Z1076⟩,⟨Z1344,(R u128 (R u112 Z2475 112) 128),Z3913,Z1344⟩⟩,⟨⟨(R u79 Z544 79),Z1777,(R (R Z2938 u59 59) u61 61),Z4062⟩,⟨(R u82 Z914 82),Z2011,Z3572,(R u82 Z914 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2226,Z3809,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1400 32),Z2541,Z3935,(R u32 Z1400 32)⟩⟩,⟨⟨Z637,(R u98 Z1836 98),Z3085,Z4108⟩,⟨(R (R Z964 u67 67) u81 81),Z2067,Z3618,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2283,Z3860,(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),(R Z3957 u120 120),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u32 Z1617 32),Z2732,Z4024⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1906 34),Z3325,Z4141⟩,⟨Z1025,(R u98 Z2145 98),Z3697,Z1025⟩,⟨(R u18 Z1303 18),(R Z2351 u48 48),Z3896,(R u18 Z1303 18)⟩⟩,⟨⟨Z469,(R u98 Z1739 98),Z2872,(R Z4046 u120 120)⟩,⟨(R u112 Z818 112),Z1960,Z3498,(R Z4162 u120 120)⟩,⟨(R u18 Z1087 18),(R Z2191 u59 59),Z3774,(R u18 Z1087 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u128 (R u112 Z2480 112) 128),Z3918,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z1794 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),Z4083⟩,⟨Z924,Z2027,Z3579,Z924⟩,⟨Z1182,Z2243,Z3828,Z1182⟩,⟨(R u32 Z1407 32),(R u34 (R u18 Z2561 18) 34),Z3941,(R u32 Z1407 32)⟩⟩,⟨⟨(R u69 Z652 69),Z1852,(R (R Z3093 u59 59) u64 64),(R Z4112 u124 124)⟩,⟨(R u18 Z971 18),Z2083,Z3633,(R u18 Z971 18)⟩,⟨Z1241,(R Z2299 u61 61),Z3866,Z1241⟩,⟨(R (R Z1496 u95 95) u125 125),Z2647,Z3983,(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
