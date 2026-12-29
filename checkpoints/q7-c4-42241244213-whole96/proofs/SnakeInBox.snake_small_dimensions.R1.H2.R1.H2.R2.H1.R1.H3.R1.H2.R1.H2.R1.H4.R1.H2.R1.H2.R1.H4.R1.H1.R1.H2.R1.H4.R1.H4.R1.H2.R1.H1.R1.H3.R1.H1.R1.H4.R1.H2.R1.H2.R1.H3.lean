import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 6376087631) (lf 13825671246)) (node (lf 117108525703317) (lf 3825655861) (lf 130307430383788) (lf 16241680498)) (node (lf 8117414157133615939732) (lf 1745091) (lf 3490079) (lf 15436791910)) (node (lf 819750800968704162) (lf 7583965263) (lf 3359079) (lf 819750800968704162))) (node (node (lf 221195) (lf 63225610002451) (lf 1876069) (lf 13087506460)) (node (lf 118209782210711) (lf 11584834533905444192282) (lf 1666395090623021106) (lf 13087719478)) (node (lf 1318945) (lf 1035945575462789314) (lf 3457327) (lf 16241279077)) (node (lf 15637815465) (lf 133605361377491) (lf 3359091) (lf 15637815465))) (node (node (lf 5301854215) (lf 8929061901273685835922) (lf 127558852821158) (lf 13087522846)) (node (lf 50029859676187) (lf 11658617006051033448476) (lf 860217) (lf 15369453626)) (node (lf 417827) (lf 129207314800843) (lf 3244349) (lf 417827)) (node (lf 1053937981860438178) (lf 118211594469526) (lf 3383707) (lf 1053937981860438178))) (node (node (lf 5570256915) (lf 16443154581) (lf 130307900334283) (lf 1597603)) (node (lf 102814874558611) (lf 1548465) (lf 3285391) (lf 15705071722)) (node (lf 1026919682631073954) (lf 15906513101) (lf 3277139) (lf 1026919682631073954)) (node (lf 15906218125) (lf 761947) (lf 119856431841296) (lf 15906218125)))) (node (node (node (lf 73735) (lf 11879702701) (lf 761889) (lf 1876120)) (node (lf 30238650327059) (lf 12416639129) (lf 62129454063665) (lf 13087653934)) (node (lf 1302559) (lf 1876173) (lf 3227941) (lf 14630559834)) (node (lf 1384489) (lf 7583965201) (lf 3359083) (lf 1384489))) (node (node (lf 5033385995) (lf 100617462112403) (lf 958565) (lf 10469810204)) (node (lf 84122774184073) (lf 103366643826842) (lf 133605831098546) (lf 12214640694)) (node (lf 88521357631641) (lf 15638077641) (lf 3244337) (lf 133056342933606)) (node (lf 32438747504683) (lf 8043744303020015894674) (lf 3375481) (lf 32438747504683))) (node (node (lf 97316510998665) (lf 3557187605) (lf 7584161895) (lf 10604027934)) (node (lf 32437673615379) (lf 103916399665309) (lf 7315628093) (lf 133053390143546)) (node (lf 1466531) (lf 1679437) (lf 3178821) (lf 1466531)) (node (lf 7315234859) (lf 12765570287955625000986) (lf 3506559) (lf 7315234859))) (node (node (lf 12013707411) (lf 31339772698647) (lf 129758144512170) (lf 1753251)) (node (lf 120407194820755) (lf 1450145) (lf 3449251) (lf 16241942642)) (node (lf 56628540153895) (lf 5436465227) (lf 3490139) (lf 56628540153895)) (node (lf 3288719399) (lf 761933) (lf 128652524994576) (lf 3288719399)))) (node (node (node (lf 2617434119) (lf 11879653521) (lf 63229100089443) (lf 16241590386)) (node (lf 100615582834835) (lf 1531963) (lf 1657386792259289136) (lf 11677769774)) (node (lf 2080595991) (lf 56630151012359) (lf 3162407) (lf 14630649946)) (node (lf 3825606697) (lf 63228026183699) (lf 3539307) (lf 3825606697))) (node (node (lf 112161729937549) (lf 133602810945683) (lf 2007269) (lf 10469900316)) (node (lf 6789122479188201341064) (lf 1548349) (lf 958517) (lf 12214730806)) (node (lf 10805829785) (lf 58829174317131) (lf 3424567) (lf 10805829785)) (node (lf 90067113590792198824411146) (lf 16443416787) (lf 3187075) (lf 90067113590792198824411146))) (node (node (lf 936845490254913676) (lf 12416622771) (lf 128108407095464) (lf 10604118046)) (node (lf 50031738740763) (lf 4228341815) (lf 208914457788476) (lf 1753283)) (node (lf 1417379) (lf 7315529805) (lf 3162439) (lf 1417379)) (node (lf 11879686315) (lf 121510733373595) (lf 86871082516496) (lf 11879686315))) (node (node (lf 14161207443) (lf 11437260579666835849238) (lf 7584194667) (lf 1876131)) (node (lf 981886983952621714) (lf 680003) (lf 3383707) (lf 15369617486)) (node (lf 56628540137479) (lf 114363102478534) (lf 3408225) (lf 56628540137479)) (node (lf 96768768688294) (lf 121510733389981) (lf 10604445726) (lf 96768768688294)))) (node (node (node (lf 110511187435657) (lf 63225610018867) (lf 133606435250403) (lf 95667980976156)) (node (lf 118209782161559) (lf 11584834534455804051498) (lf 63228563054643) (lf 11677859886)) (node (lf 87971601793174) (lf 127008023060679) (lf 3162411) (lf 15704342629)) (node (lf 12416524455) (lf 133605092925651) (lf 3441009) (lf 12416524455))) (node (node (lf 5301985297) (lf 133603213598867) (lf 1612345848116068390) (lf 95668115193886)) (node (lf 828750302635278472) (lf 4094124077) (lf 134705476960436) (lf 113262180548666)) (node (lf 10805813393) (lf 99739700883462732043010058) (lf 3391803) (lf 10805813393)) (node (lf 129204361732267) (lf 118211661586583) (lf 3416479) (lf 129204361732267))) (node (node (lf 1812127763) (lf 12685090997) (lf 1630362445917470794) (lf 12214255651)) (node (lf 85232590957988797898440714) (lf 4228309023) (lf 3187075) (lf 1876163)) (node (lf 1876137) (lf 14832738507) (lf 3359055) (lf 1876137)) (node (lf 12685025453) (lf 120960977551514) (lf 102264245534736) (lf 12685025453))) (node (node (lf 7748434236364146507923) (lf 101167352135830) (lf 7584194637) (lf 15704809578)) (node (lf 85837127663781805736280076) (lf 1728707) (lf 3244315) (lf 133054732320846)) (node (lf 100617059377319) (lf 13893189830) (lf 3539297) (lf 100617059377319)) (node (lf 11745444006) (lf 121510263619740) (lf 12215058486) (lf 11745444006))))) (node (node (node (node (lf 1335443) (lf 62125695672337) (lf 6376087583) (lf 1753240)) (node (lf 954862087250813074) (lf 3825655849) (lf 62129722695761) (lf 100067235512366)) (node (lf 8117414157133615939724) (lf 1679561) (lf 3522847) (lf 15705227370)) (node (lf 1035923583082487970) (lf 5436465169) (lf 3408231) (lf 1035923583082487970))) (node (node (lf 352267) (lf 92487031301390908245950482) (lf 827491) (lf 113260167282716)) (node (lf 819742003801809042) (lf 103916399648923) (lf 134156727894226) (lf 113261912113206)) (node (lf 2214846493) (lf 14027399367) (lf 3522863) (lf 16242221170)) (node (lf 15637881001) (lf 120410953375891) (lf 3391859) (lf 15637881001))) (node (node (lf 5301985311) (lf 1482805) (lf 127558852591782) (lf 113260301500446)) (node (lf 32437539397651) (lf 12685107381) (lf 206715971502136) (lf 126456320278586)) (node (lf 811043) (lf 981897982156300482) (lf 3309885) (lf 811043)) (node (lf 1053944578930204834) (lf 1794139) (lf 3408255) (lf 1053944578930204834))) (node (node (lf 5570453523) (lf 9002857885867424759956) (lf 130307900137643) (lf 13825064995)) (node (lf 120407060603027) (lf 1548449) (lf 3293443) (lf 917571)) (node (lf 1368103) (lf 14027432077) (lf 3359067) (lf 1368103)) (node (lf 1433647) (lf 6241869853) (lf 9664503824) (lf 1433647)))) (node (node (node (lf 188423) (lf 11879702697) (lf 663585) (lf 15436284006)) (node (lf 30238650327047) (lf 12416622745) (lf 1657386792527921232) (lf 113261375242286)) (node (lf 2214846491) (lf 1876181) (lf 3260709) (lf 15369715802)) (node (lf 3288670247) (lf 114912858316945) (lf 3391851) (lf 3288670247))) (node (node (lf 5033517067) (lf 133602945179827) (lf 1876195) (lf 15369207836)) (node (lf 101715094462613) (lf 103366643761306) (lf 2007157) (lf 15369420854)) (node (lf 88521357631633) (lf 15638012041) (lf 3162419) (lf 15704391786)) (node (lf 32438747488267) (lf 8929188018558074372242) (lf 3424633) (lf 32438747488267))) (node (node (lf 114910844559501) (lf 7852171315) (lf 7047274537) (lf 15369224222)) (node (lf 50029859659795) (lf 12685058205) (lf 208914994790492) (lf 13825065027)) (node (lf 1859747) (lf 5436448843) (lf 3195205) (lf 1859747)) (node (lf 4094042157) (lf 12765570287955624935450) (lf 3539327) (lf 4094042157))) (node (node (lf 14161191059) (lf 30239992635415) (lf 129758144315562) (lf 14630469667)) (node (lf 120409073901723) (lf 103366442483872) (lf 3482023) (lf 14362984526)) (node (lf 30239724199943) (lf 5302214727) (lf 3539291) (lf 30239724199943)) (node (lf 3154468903) (lf 6241755165) (lf 9664593936) (lf 3154468903)))) (node (node (node (lf 4765048839) (lf 797232803100295312) (lf 106993846205060452603936802) (lf 86871887822876)) (node (lf 118207768879251) (lf 33539064487963) (lf 13577312604388730732592) (lf 15369355310)) (node (lf 86441664369572614550798358) (lf 1468216364241534982) (lf 3211559) (lf 133055537627226)) (node (lf 7046832169) (lf 1522266157645053970) (lf 3309933) (lf 7046832169))) (node (node (lf 112161730035853) (lf 102816619585683) (lf 1892455) (lf 133051376877596)) (node (lf 720660063086346376) (lf 33539064504349) (lf 134706483601589) (lf 133053121708086)) (node (lf 10805829777) (lf 58829979623499) (lf 3473719) (lf 10805829777)) (node (lf 90068884478223274941366282) (lf 14295916693) (lf 3219847) (lf 90068884478223274941366282))) (node (node (lf 936845490254913672) (lf 12685058227) (lf 1925227) (lf 133051511095326)) (node (lf 50031738707987) (lf 4228341807) (lf 778303) (lf 14630469699)) (node (lf 1482915) (lf 5436448781) (lf 3211591) (lf 1482915)) (node (lf 12684992683) (lf 120410684874907) (lf 10939924496) (lf 12684992683))) (node (node (lf 12013756563) (lf 11437260579116744491030) (lf 62129722712109) (lf 15435874339)) (node (lf 1286173) (lf 811075) (lf 3211529) (lf 126457662455886)) (node (lf 88858040197222780681601030) (lf 114363102478534) (lf 3473761) (lf 88858040197222780681601030)) (node (lf 96768768688294) (lf 121510666338508) (lf 1245219) (lf 96768768688294)))) (node (node (node (lf 109962438246537) (lf 63225878454323) (lf 8634112179769926238370) (lf 100066027552796)) (node (lf 100615985488019) (lf 11584834534455804051482) (lf 1666395641519816786) (lf 133052584837166)) (node (lf 10738720922) (lf 127008023109831) (lf 3244331) (lf 15705350250)) (node (lf 11342766217) (lf 133605361361107) (lf 3457393) (lf 11342766217))) (node (node (lf 3154370571) (lf 6863008549520194945170) (lf 1612345298024710182) (lf 100066161770526)) (node (lf 828750302635262088) (lf 4094124061) (lf 958569) (lf 14362820666)) (node (lf 10805780625) (lf 99740291179273090748661770) (lf 3473723) (lf 10805780625)) (node (lf 129205167038635) (lf 14430126278) (lf 3473789) (lf 129205167038635))) (node (node (lf 3422740499) (lf 12416622741) (lf 1630362445917470762) (lf 12215148598)) (node (lf 87421711769747) (lf 4228243487) (lf 3195139) (lf 15435874371)) (node (lf 1482925) (lf 15906480331) (lf 3457359) (lf 1482925)) (node (lf 11879686285) (lf 120410617757850) (lf 13087408144) (lf 11879686285))) (node (node (lf 86321931657363) (lf 101167352037526) (lf 7584194605) (lf 917539)) (node (lf 103914386186389) (lf 1859779) (lf 3490077) (lf 14631485530)) (node (lf 127005338443943) (lf 1712209) (lf 3162467) (lf 127005338443943)) (node (lf 1450033) (lf 778331) (lf 12483493946) (lf 1450033))))) (node (node (node (node (lf 1597587) (lf 62125695639569) (lf 778321) (lf 14630977626)) (node (lf 954862087519248530) (lf 12416639157) (lf 62129722695729) (lf 102266258800686)) (node (lf 8117414155484147122316) (lf 1745097) (lf 3178789) (lf 1753200)) (node (lf 1035927981128999074) (lf 62127843434513) (lf 3424615) (lf 1035927981128999074))) (node (node (lf 614411) (lf 92487031319405306755432466) (lf 860261) (lf 14362574876)) (node (lf 963870386419859607) (lf 103916399583387) (lf 134156727894194) (lf 14362787894)) (node (lf 2214846481) (lf 15638012103) (lf 3178801) (lf 128658296356966)) (node (lf 8560118009301034123400) (lf 133605092909203) (lf 3424627) (lf 8560118009301034123400))) (node (node (lf 9961593105863934033926) (lf 3825639475) (lf 127008761233574) (lf 14362591262)) (node (lf 32437539397643) (lf 12685107373) (lf 7852630109) (lf 128655343566906)) (node (lf 1368227) (lf 1053955576194228418) (lf 3350935) (lf 1368227)) (node (lf 1417261) (lf 51133398212635) (lf 3441023) (lf 1417261))) (node (node (lf 10134659219) (lf 1499191) (lf 129207851638955) (lf 13825761358)) (node (lf 120409073885339) (lf 1515697) (lf 3326211) (lf 1597552)) (node (lf 30239724216359) (lf 15906611405) (lf 3391835) (lf 30239724216359)) (node (lf 26941189349415) (lf 6241869901) (lf 15369109520) (lf 26941189349415)))) (node (node (node (lf 319495) (lf 11879702673) (lf 1585318752055590944) (lf 15704719466)) (node (lf 1252030384766599174) (lf 12416524441) (lf 1657386792527921200) (lf 14362722350)) (node (lf 34636831121435) (lf 1026937276964864194) (lf 3309861) (lf 126458467762266)) (node (lf 3825541159) (lf 114912858284177) (lf 3457387) (lf 3825541159))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 1908965) (lf 126454307012636)) (node (lf 101715094462601) (lf 846779546229620890) (lf 958579) (lf 126456051843126)) (node (lf 10805829789) (lf 1663051) (lf 3277107) (lf 133056611369066)) (node (lf 58827831894059) (lf 8929206032956583854226) (lf 3449251) (lf 58827831894059))) (node (node (lf 792721505079361672) (lf 4094107701) (lf 7584161833) (lf 126454441230366)) (node (lf 32437673615371) (lf 12684992669) (lf 208914994790460) (lf 13826023502)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 3293509) (lf 10773348927599370633250)) (node (lf 7315267629) (lf 12765570287405265141786) (lf 10201726992) (lf 7315267629))) (node (node (lf 10403111059) (lf 11437260579666835947558) (lf 129207784521898) (lf 14631067738)) (node (lf 120409073868947) (lf 581699) (lf 3514795) (lf 119860592590926)) (node (lf 56628540203047) (lf 12322848423588720623686) (lf 3318163) (lf 56628540203047)) (node (lf 11142112670088899674150) (lf 761885) (lf 133050571571216) (lf 11142112670088899674150)))) (node (node (node (lf 145136608681990) (lf 1466419) (lf 106994141352965631956762658) (lf 10469269532)) (node (lf 100615985504407) (lf 33539064422427) (lf 1990771) (lf 126455514972206)) (node (lf 88521357615255) (lf 1468229558381068294) (lf 3326247) (lf 15435874405)) (node (lf 89464347826477860678582280) (lf 1522279351784587282) (lf 3285391) (lf 89464347826477860678582280))) (node (node (lf 3154370577) (lf 133603213631667) (lf 1612345848116297798) (lf 10603487262)) (node (lf 828750302635278484) (lf 4094124085) (lf 134706416615636) (lf 12482797626)) (node (lf 88521223381137) (lf 58829979639883) (lf 3522871) (lf 88521223381137)) (node (lf 90068884532266470469812234) (lf 16443482325) (lf 3375485) (lf 90068884532266470469812234))) (node (node (lf 7674638256168252833928) (lf 12148170901) (lf 59930565173323) (lf 11677319203)) (node (lf 50031738707979) (lf 4228341791) (lf 25636356158) (lf 14631329882)) (node (lf 1417385) (lf 7315628109) (lf 3162443) (lf 1417385)) (node (lf 11611234445) (lf 120960977617098) (lf 95667175669776) (lf 11611234445))) (node (node (lf 14161240211) (lf 101717107957927) (lf 7315742797) (lf 15436374118)) (node (lf 51131384569883) (lf 1630403) (lf 3244303) (lf 128656685744206)) (node (lf 88859811084653856798556166) (lf 13960339658) (lf 3490145) (lf 88859811084653856798556166)) (node (lf 11812593834) (lf 121510666338460) (lf 1335448) (lf 11812593834)))) (node (node (node (lf 109962438312073) (lf 32439284424723) (lf 8929260084949279064226) (lf 102265050841116)) (node (lf 118208171532435) (lf 11584834534455803985946) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 10738720918) (lf 963883583378350274) (lf 3309867) (lf 917605)) (node (lf 15637749927) (lf 120410819158163) (lf 3482023) (lf 15637749927))) (node (node (lf 5301854219) (lf 8929043885775664726162) (lf 127008828350631) (lf 102265185058846)) (node (lf 1269787) (lf 4094074909) (lf 7852597305) (lf 119859250413626)) (node (lf 319523) (lf 120410416455883) (lf 3506491) (lf 319523)) (node (lf 129205167055019) (lf 14430126230) (lf 3506557) (lf 129205167055019))) (node (node (lf 5570224147) (lf 16443187381) (lf 1630362445917274154) (lf 12482723875)) (node (lf 102815008792731) (lf 1548473) (lf 3227907) (lf 15436636262)) (node (lf 1876141) (lf 13758980237) (lf 3490127) (lf 1876141)) (node (lf 15906250925) (lf 1810525) (lf 113259361976336) (lf 15906250925))) (node (node (lf 99516339626131) (lf 100617260679318) (lf 110016382146554406048989228) (lf 1335408)) (node (lf 103914386137229) (lf 178127595208770) (lf 3522845) (lf 1753189)) (node (lf 127005875314855) (lf 5436465229) (lf 3309923) (lf 127005875314855)) (node (lf 62125695688749) (lf 778319) (lf 1245251) (lf 62125695688749))))) (node (node (node (node (lf 13020446866) (lf 11215841098488869093392) (lf 761937) (lf 1245285)) (node (lf 1237015) (lf 12416639145) (lf 62129722499121) (lf 11677491246)) (node (lf 8117414157133615890572) (lf 1745101) (lf 3195173) (lf 16242098290)) (node (lf 1035927981531652258) (lf 7583965261) (lf 3457383) (lf 1035927981531652258))) (node (node (lf 2885902347) (lf 102816619602099) (lf 893029) (lf 119857237147676)) (node (lf 963870386419851410) (lf 103366643826858) (lf 134156727763122) (lf 119858981978166)) (node (lf 2214830097) (lf 13490512009) (lf 3211569) (lf 15435956326)) (node (lf 1400875) (lf 133605361344659) (lf 3252619) (lf 1400875))) (node (node (lf 1187857) (lf 4094074931) (lf 1908841) (lf 119857371365406)) (node (lf 50031738724379) (lf 12685107357) (lf 7852630077) (lf 12483166266)) (node (lf 1400995) (lf 1053962173263995074) (lf 3547567) (lf 1400995)) (node (lf 4094009387) (lf 12765570287955625001034) (lf 3473791) (lf 4094009387))) (node (node (lf 10403094675) (lf 31339772796967) (lf 129758144512202) (lf 1753123)) (node (lf 102815008776339) (lf 1515681) (lf 3350935) (lf 16241279043)) (node (lf 56628003282983) (lf 1695823) (lf 3473755) (lf 56628003282983)) (node (lf 3288719403) (lf 6241869853) (lf 126453501706256) (lf 3288719403)))) (node (node (node (lf 581639) (lf 11879686289) (lf 1859683) (lf 1245296)) (node (lf 87421443301523) (lf 833265998702641304) (lf 1657386792527724592) (lf 119858445107246)) (node (lf 2214846487) (lf 1630279) (lf 3326245) (lf 128657491050586)) (node (lf 7046766631) (lf 1728595) (lf 3506539) (lf 7046766631))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 1941733) (lf 128653330300956)) (node (lf 101715094446217) (lf 102816283967642) (lf 7852679221) (lf 128655075131446)) (node (lf 88521357598865) (lf 50033081294923) (lf 3309875) (lf 16241279088)) (node (lf 58827831861259) (lf 14832804051) (lf 3473785) (lf 58827831861259))) (node (node (lf 936845489248239752) (lf 7852236853) (lf 128108541542600) (lf 128653464518686)) (node (lf 50029859659787) (lf 851282596235411612) (lf 208914994659388) (lf 1753155)) (node (lf 1384611) (lf 6241787981) (lf 3342661) (lf 1384611)) (node (lf 7315365933) (lf 121510733439131) (lf 85771570872336) (lf 7315365933))) (node (node (lf 12013723795) (lf 11437260579666835947542) (lf 1941613) (lf 1876003)) (node (lf 981871590655615122) (lf 614467) (lf 3547567) (lf 13825253454)) (node (lf 56628003266567) (lf 114912858300615) (lf 3375457) (lf 56628003266567)) (node (lf 97318524510375) (lf 121510733455517) (lf 10470227996) (lf 97318524510375)))) (node (node (node (lf 92919001391241) (lf 32439284441139) (lf 106994141370980030466244642) (lf 10940022812)) (node (lf 118208171548823) (lf 32439015923739) (lf 64329148424243) (lf 128654538260526)) (node (lf 87971601793174) (lf 118211393167559) (lf 3424553) (lf 15436914790)) (node (lf 11879653543) (lf 120410953392339) (lf 3375473) (lf 11879653543))) (node (node (lf 5301854225) (lf 133602945163411) (lf 1612345848116297766) (lf 10940039198)) (node (lf 828746454143238280) (lf 33539064438813) (lf 134706416615604) (lf 13087752250)) (node (lf 10805813401) (lf 50033081278475) (lf 3359035) (lf 10805813401)) (node (lf 102816082665643) (lf 14832803989) (lf 3391869) (lf 102816082665643))) (node (node (lf 1543675923) (lf 16443154611) (lf 59930564976683) (lf 11678277678)) (node (lf 85231410240267290920763402) (lf 4228309039) (lf 3162371) (lf 1876035)) (node (lf 1482921) (lf 14027432139) (lf 3342667) (lf 1482921)) (node (lf 15906218155) (lf 120960977617050) (lf 100065222246416) (lf 15906218155))) (node (node (lf 14161436819) (lf 101167352135846) (lf 7315742765) (lf 15704342563)) (node (lf 85837127663781805736280084) (lf 1663171) (lf 3211543) (lf 13825343566)) (node (lf 88859811120682653817520134) (lf 13960339654) (lf 3514795) (lf 88859811120682653817520134)) (node (lf 11812593830) (lf 121510666272924) (lf 11678187566) (lf 11812593830)))) (node (node (node (lf 106507) (lf 63225878470707) (lf 8929278099347788546210) (lf 10469531676)) (node (lf 118209782145171) (lf 11584825526706189451290) (lf 1666395641519685682) (lf 12214362166)) (node (lf 10671571094) (lf 1035941177416278210) (lf 3326251) (lf 1876080)) (node (lf 12416589993) (lf 133604958691475) (lf 3506545) (lf 12416589993))) (node (node (lf 3154370567) (lf 8929061900174174208146) (lf 127558852821190) (lf 10603749406)) (node (lf 32437673631771) (lf 4094009373) (lf 958521) (lf 12483076154)) (node (lf 352291) (lf 129206509478091) (lf 3522875) (lf 352291)) (node (lf 837765199746654370) (lf 14430027926) (lf 3359103) (lf 837765199746654370))) (node (node (lf 3422773267) (lf 16443220149) (lf 1630361895557480490) (lf 12483584058)) (node (lf 120407194837147) (lf 12685025441) (lf 3260675) (lf 15704342595)) (node (lf 1876149) (lf 14832771277) (lf 3162451) (lf 1876149)) (node (lf 15906349229) (lf 6241869901) (lf 14362476560) (lf 15906349229))) (node (node (lf 99516339658901) (lf 1515577) (lf 130307900154029) (lf 16241279011)) (node (lf 6936696433977169445004) (lf 1679555) (lf 3408159) (lf 1876182)) (node (lf 127005875364007) (lf 62127843434573) (lf 3342691) (lf 127005875364007)) (node (lf 62125695688745) (lf 778271) (lf 1597592) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb2398c3a10775 0x1cd61c0873387fa 0x1cde17682f30869 0x1ce609e8143086d) (w 0xdd239dc37b06e9 0x179a39ec3790646 0x1124305473f806a 0x1d0e1c583748e83)) (q (w 0x10fa2d5c5ad0b55 0x34436147458832 0x16fc26a47478e1a 0x17042df474989e2) (w 0x1d3626a874b8ade 0x174229bc5c10a6d 0x14323a7c6510712 0xbf40a6854d0ada))) (q (q (w 0x1d4e3a485a88ea3 0x10ec3aac4eb0b0d 0x1d4e3a984c28eaf 0x11423acc3b906f1) (w 0xe841ea475b833a 0x1d7e1ab83768ebb 0x16fc3b0c5c10b2d 0x112426a84910b7f)) (q (w 0xe2c1c6830c8ec7 0x24411b82788ecb 0x140e27785028ecf 0x7b23b4c1bd03f1) (w 0x8d413c476b82da 0x1dbe1bd83768edb 0x13523b8c235054d 0x140427685c98b92)))) (q (q (q (w 0x1dd618783768ee7 0x4743bbc06d0235 0x8e407382a88ef3 0x1df604382788ef7) (w 0x191a3bfc3fb0df5 0x1a3c0c3fb07fe 0x14aa3c1c1490472 0x53411185050b62)) (q (w 0x14ae050811e8447 0x13323c2c25d0971 0x12323c3c4b1056a 0xefa3c4c1ff089a) (w 0x1d842c0478b8646 0x94411d478d8916 0x1e46173811c8f1f 0x5823c9c17f0881))) (q (q (w 0x25c08e47958516 0x1a3404b81188f2f 0x19a400347998c72 0x13c42da479b8da2) (w 0x1e7e2bb85748f3b 0x15722adc59d0ab5 0x13a4298455d8aee 0x14c6168863c89d3)) (q (w 0x158a3d0c0e3000d 0x1e962b787a38b82 0x14e23d3c4ed0a79 0x1e9c2b447a98b72) (w 0x197c3d086bc8f4f 0x19b400347a18d6e 0x394070866d8daa 0x197c00347a18f42))))) (q (q (q (q (w 0xc6c1b8465f8d6e 0x17162e284d48f57 0x14823cac28d0f29 0x19c400347ad89d6) (w 0x1a3d7c30d0ce3 0x85414d47b181d2 0x1a8432d80068f67 0x1ed62ce85c68cb7)) (q (w 0x148a290c4d50a42 0x16e42db452389de 0x13b627685008f6f 0x142c11284e10a59) (w 0x1bfc334816089c3 0x142e2a482fc8a03 0x139e0a684e70a1d 0x39c287c08f0231))) (q (q (w 0x10ac21884a48a5b 0x1ee61fd866c8cd3 0x9f23ddc0eb023d 0x19b23dec1450292) (w 0xf023dfc0eb01ce 0x11aa3e0c2f505f2 0x1cc00347c3837a 0x1f1e050811c8f8b)) (q (w 0x4623e4c41908d1 0x5fc0fb47cb81d2 0x1f3e2e085588f9b 0xdda2b2c5b90ac9) (w 0xc5c1bb47d18636 0x1f5617a83208fa7 0x1f5e17a82fb0889 0x1a3ecc4490871)))) (q (q (q (w 0x1a3edc6570d12 0x1a3dec7c10f7a 0x1912332c6cd0cca 0xffc32647dd87fe) (w 0x1f86208864e8fbf 0x1f961ff87e38ca6 0x192a042c2550109 0xffc31b47e787fe)) (q (w 0x10ac21884a28fd3 0x60e0a281828fd7 0x1fb61618227054d 0x1fbe048823304f1) (w 0x16223f8c4eb0b35 0x6b414e47f38b82 0x56c14747f58576 0x7ec0fb47f782aa))) (q (q (w 0x16962d685a48ff3 0x16823fdc7610b11 0x4a408c47fd8b82 0x5b438647ff812e) (w 0x1fcc2da48018d4e 0x1ff42cb480388b2 0x16863ce85a08ffb 0x1e7624787fb08b9)) (q (w 0x1fee12882590551 0x135a402c1b703e9 0x428288078b62 0x16e42d14809829a) (w 0x136426b80008b47 0x1366096811a89af 0x13c6278858908b5 0x70a2c4c4ad093d)))))) (q (q (q (q (q (w 0xebc1fc41c383a2 0xfec1fe86ec9017 0x13be277853e901b 0x47a29fc34108cd) (w 0x21c08f480f813a 0x204e0b6843a9023 0x10760a5842b0839 0x132a29bc5370b69)) (q (w 0x13ac299481587da 0x14ce1a0837889d7 0x190a2acc7610ab1 0xd043b0c3fd07fe) (w 0x6f40fa48178f02 0x206e1c484909033 0x1baa3d8c7b107b5 0xe8c1ed481d87fa))) (q (q (w 0xffc320481f81da 0x14123f4c7e9000e 0x20860a6855f0b62 0xf5a411c3ff0c71) (w 0xffc327482581da 0x16362ce858c904f 0x7660e981d903e9 0x161a0cbc19703e9)) (q (w 0x87c14d44eb89d6 0x162e2dc858a9053 0x180a415c3fd0cc9 0x844026482d8262) (w 0x20c62778298905f 0x20ce17b82f907b5 0x157e2a485b10abd 0xf6a2aac5b10aa9)))) (q (q (q (w 0x11c426848358682 0x20e61d083da906f 0x161241dc471091d 0xc6c1bc45858b5a) (w 0x20fe074811e907b 0x1242420c3af0619 0x200c26847f98ff2 0x210e2c6845c9007)) (q (w 0xde2422c1810881 0x17d4003484785ea 0xbdc42345f58bfe 0x44038548908f) (w 0x874404480785fa 0x97c25c4849842e 0x53e0a7800684bf 0x46a425c23504f9))) (q (q (w 0x12c43a8484d81d2 0x1bec0638624909f 0x106e215841a90a3 0xfda429c3fd0d15) (w 0x167a1fac3f5060e 0xe841de43f78aee 0x21561da84a28b3f 0x175a42bc39b07ae)) (q (w 0x53242cc683006a 0xd641eb44e189c2 0x8d4254485b87b6 0x8a6114827890bb) (w 0xf1c42fc5650b85 0xfec1f0886189aa 0xcbc19b880690c7 0xca4191844290cb))))) (q (q (q (q (w 0x21a6238845890cf 0x44a00ec3270039 0x44a435c0d105aa 0xf2a436c2d5017e) (w 0x65c0fc486f87c2 0x21c62e184d4832f 0x472439c32d06e9 0xfdc2ba412f825e)) (q (w 0x15d611a84a487ef 0x46a43ac0dd0235 0x25c097487781be 0x97412884a6825f) (w 0x21ee1c0848a90f3 0x21aa08bc131022d 0x16e42e147738ee6 0x21fe26a887d8b6e))) (q (q (w 0x12ac1f088818996 0x153e2a782fc9107 0x1a0a442c5b50999 0x2642fb488785b2) (w 0x1ed42c34889877a 0x1a64224843509aa 0x1ed611b80068b0f 0x25c31c82d91105)) (q (w 0x1a0c23783fb0bee 0x171c26a4883877a 0x161e2c386949117 0x17042cb873b0915) (w 0x1a6422484350b02 0xeec187869508de 0x222444184a3081e 0x1e3421a45818d1e)))) (q (q (q (w 0x160419083788f1b 0xe043c643218d12 0x21f426845818892 0xeec346488389aa) (w 0xc861908689063e 0x135415084ef0b95 0x195c34487c48543 0xf6c1ea83b5094e)) (q (w 0x1bc00343218642 0x12a434687c5877a 0xc8423086890cae 0x11862a385348643) (w 0x14d626a826f0b96 0x2226187837b06e1 0x21f626a887d0999 0x122a446c1330239))) (q (q (w 0x15661c087350ab2 0x114422087b50301 0x9ca3dac41902aa 0x1ed4240488f88c2) (w 0x195c34983070d12 0xc8619084190952 0x12e23dac31f0775 0x224625184a904ae)) (q (w 0xc3c1dd48938d26 0x1a641ba868b0b02 0x224c207868d0d2a 0xc341b0835b08de) (w 0x160634986890642 0x2242449c18304ed 0x1a4c19085810832 0x16063d2840c8643))))))) (q (q (q (q (q (q (w 0x1e623d2c36106e9 0x103416c80bd0242 0x159c2b984d50792 0x166c2ce85f70b8e) (w 0x1e9434583810916 0xfec190838f08de 0x159e1f086950892 0x17dc04c831f077d)) (q (w 0x159c34183750d1a 0xc7e34c868906c2 0x159e18683990d19 0xc843448693063e) (w 0x1a241ad8566863f 0xc7e18f83210d26 0x159e34783a10d19 0x135218fc321063e))) (q (q (w 0x16c42a4459b8b7e 0xf222a4c2fd0af6 0x158c26a840d021a 0x16e42e085c30ae2) (w 0x10d2086c5b70b6a 0xa1c13b45638892 0x16fe09080b48b3b 0x10fc2b883b9081a)) (q (w 0x55c2db84510b72 0x1e1425c82610996 0x8ac0c045b78956 0x170622881610882) (w 0x5f42e1c7830475 0x171e0ab84190882 0x11141dc827b0b85 0x55c3ca85c7033a)))) (q (q (q (w 0xe042db84a50b82 0xe943d585f70d16 0xd8423f83e10d1a 0x1a4c32b830d06b6) (w 0x1064190846f0d12 0xc7e1fd8699063e 0xd86223831d087d 0xc8418f839f000d)) (q (w 0x111218fc6570d12 0x159a1cfc43f0eb6 0x21c218fc321063e 0xa74190c5390b72) (w 0x159e1bd88728a73 0x195c00380930bed 0xcfc1ba45b78d12 0x170606883ca8b73))) (q (q (w 0x13522a6c54d05f9 0x157c17e45c38806 0x15a62bb85688abf 0x119a2e3c2d10d09) (w 0x25408e475b8686 0xc86190829a812b 0x2643cac8870c71 0x103c2c385f7012e)) (q (w 0xef41dd84a9061e 0x1a3434486570f8a 0x1a3c1a087b08f33 0x1a2432b882307f6) (w 0x10323ccc79910a6 0x170e1f085c30e96 0x1d2e26a885f0791 0x21123d2c2c70551))))) (q (q (q (q (w 0x6fc11b815508a2 0x1a4c32b8783000e 0xc6c1dd46578d12 0x12a432b87c88f63) (w 0x195e3cc831f0832 0x21220ec2fb0839 0x52c20d408580d2 0x8fe0a4823e8837)) (q (w 0x61a0c0c1450301 0x10c425a4187828a 0xea617c83a8896b 0xc7220fc14b083d) (w 0x52411e431d85ea 0xeb617c83ac847b 0x7020dfc147037d 0xbdc1a141c1828e))) (q (q (w 0xeae17c83aa8687 0x9020c2c1450309 0x10c425b42418292 0x8ee0a4823a896f) (w 0x12e23c2c4310f09 0xbdc1a344b98862 0xd1617b8344868f 0x1142227c42d089d)) (q (w 0x10bc2404451885a 0x1e3e0a4878e8903 0x97a0e1c1470385 0x4fc0d9425f876a) (w 0xc5617683148367 0xce219dc2ef0675 0x4fc0da433985de 0x8960a08224836b)))) (q (q (q (w 0x11f20b9c13d02e5 0xbc41c9447d884e 0xe5617883948727 0x5da0d8c13f0361) (w 0x4f40ba4177827a 0xc4e176831282eb 0x104a20ac1430829 0x50c20b44138286)) (q (w 0x1e66201886a882f 0x88a3e2c3fb10dd 0xbbc43242238282 0x170e1ff85c28f93) (w 0x2271c4e30001 0x136c00044e589ca 0x137626e800089b7 0x532000c4df0001))) (q (q (w 0x141c0a644df8a0a 0x141e284814c8a0b 0x6520a6c50d0299 0x152c17e41958a2e) (w 0x13562e584d485fb 0x13ea0cac5ad0329 0x151c27e44fb8aee 0x14262d8857a89fb)) (q (w 0x1442286c5b10aa1 0x16c428c45118b62 0x136e2d984da8a2f 0xbf2282c5b30a09) (w 0x169c26e42fd8b66 0x141e2d3850689bb 0x138a000c5950001 0x15b42a644e38ada)))))) (q (q (q (q (q (w 0x14562a285148a33 0x139228fc5450a3d 0x51400344e58a8a 0x54e0a98006828b) (w 0x1a0a5c14b000d 0x5240034147828e 0x5460a880068293 0x1a2a2c637000d)) (q (w 0x1a0400345478cea 0x153633e80068a97 0x1a2a8c617000d 0x174c003456d8cf2) (w 0xe0018160800f 0x10520b0c66102c1 0xbcc209441585e6 0x105e17984168827))) (q (q (w 0x104a20ac4230829 0x108c20b44138846 0x15de36c8670882f 0x107a2bdc2fb0835) (w 0x10c412f441f8856 0x52e17d814a84bf 0x15120b0c6d902c1 0x1b742a345458c82)) (q (w 0x152e374854a8a8f 0x15422a6c6e50a99 0x1b842b645518c42 0x1e2ed80068adb) (w 0xdc22cac2d30fe9 0x74c0e04371861e 0x1d42d3c2af0552 0x16c62cd848e8b5b)))) (q (q (q (w 0x46a297c4e30a5d 0xebc42a45b3817a 0x12941d884a88b97 0x174e1ac83748763) (w 0x1a2a2edc0770751 0xe3c25346178fa2 0x1a6423888828c43 0x11c42d846378d2e)) (q (w 0x172427681128b63 0x19c63db84ce8cc3 0x12022c1c7b70b05 0x19e6236867583ae) (w 0x21c08e467d88ce 0x1b6610a877c8d03 0x11f623e85190b25 0x11bc29f4593839e))) (q (q (w 0x1fd61a083d88efb 0xef41eb806d0fb5 0x2116238887c9047 0x214e23d84790ea1) (w 0x122a42ac0e90fb5 0x11c4245459b8b36 0x19f61a0867c90bf 0xe52432c38f0779)) (q (w 0xcd443043958abe 0xc5600783148abf 0x111c430c1630881 0x21be04b83bc90d7) (w 0x1034437810b0c71 0x15943cf838f0796 0xcd443885c90abe 0x119c19683c690e7))))) (q (q (q (q (w 0x21f632b8419071e 0xc7c34d84ad1101 0x644261431f88de 0x104a441c44d0922) (w 0x93424e84c30892 0x15f4441814d048e 0x133c23d84790a32 0x16ac3db87f10996)) (q (w 0x1714438888b0b4a 0x9ba443c381095a 0x53402c805f0502 0xc440c581730f92) (w 0x12442c3843708f6 0x15f422484170916 0xbf428c86950a26 0x1fc4197887d0792))) (q (q (w 0x218c23085850aca 0x13542e288711116 0x195c1c7831f0702 0xf8434c88870d36) (w 0x1a5c34886870caa 0xc7e23884ca80b3 0x1edc1f084ad110e 0x1a44343865510e2)) (q (w 0x2256207849c90fb 0x10fa43ec87d0d31 0x112434a84190632 0x1fc434b848b088e) (w 0x225e1c0888b10e6 0x53425882810985 0x10dc248818b02e6 0x1a542c384490622)))) (q (q (q (w 0x16ac2c286550d22 0x1a6444587f10b8a 0x146420784190a26 0x11ec23c875b05fa) (w 0x164181889708de 0x1a4434488730d2e 0xe041e183670d0e 0x21f434d868d0d32)) (q (w 0xc541b640598bee 0xc5620c846682e7 0x6c202cc3e100b1 0x15f420945878f0e) (w 0x208c1d187da8d13 0x1162411c68f07ba 0x1a321a6c355069a 0x221a1aac0591046))) (q (q (w 0x1954343869108a6 0x21ce34d869906aa 0x1a5c18fc4ad063d 0x21c43db869b10e6) (w 0xef21aac69906aa 0x1a341aa83a10b6e 0x69202cc0590d1e 0x21405b41a5802e)) (q (w 0x21ce25584a486ab 0x21f622283250881 0x1d6a443c3050971 0x225e20c831506b2) (w 0xabc15582530479 0x226e091840c9133 0x22761ec80750755 0x1eca44fc87f099d)))))))) (q (q (q (q (q (q (q (w 0x22861eb84a7017a 0x12022d6c0770b59 0x228e23684670376 0xdfc452c4790915) (w 0x229e043886486ff 0x9da454c34507b1 0x103c43948ab846a 0x22b61f6840c90e7)) (q (w 0xfc61f883ef0619 0x119c23683650ce9 0x1d363a6840c8ceb 0x1102457c12b0235) (w 0x94411f48b18302 0x6fa13ec27d04f6 0x11fe233846d08fe 0xf5a44ec89d07a9))) (q (q (w 0x1cc11e48b381c6 0x6c245ac2a70556 0x126a45bc4df0a2e 0x10fa45cc5c50b4a) (w 0x6ec15348bb888e 0xe9c25448bd846a 0x23062a48414917f 0xc322c7c79f0b1d)) (q (w 0xe0442f48c386be 0x15262a4841690bf 0x176e25185db0949 0x137a462c2351125) (w 0xdc2463c4170a12 0xc1c44e4371865a 0xdd244ec67d0cea 0xc6c21f48c98682)))) (q (q (q (w 0x141628285269197 0xcee28585550675 0x22722aac02d01fd 0x16430b489d8682) (w 0x16de2db83be8c2f 0x233602c868b0636 0xc3c429818d0871 0x130c26585b7049a)) (q (w 0x1a1c34884ad099e 0x1a6434a84490caa 0x16143a485b50b52 0x1a34466869b0b8a) (w 0x233625684ce8b6f 0x154a194c329073d 0x5a421b48cf85fa 0xc5c32b41698896))) (q (q (w 0x1d1419486168897 0x1a2c18d86930832 0x15a41e5461780b2 0x27c1de46578b92) (w 0x112c1dd48d1874a 0x112c1d287da8897 0x16dc02c868b0d1a 0x165c25d848a8897)) (q (w 0x11c408687490996 0xe3c34c86170d2e 0x1a3c3e8837b0f62 0xefc04b86390e62) (w 0x17dc02c868b0636 0x3c189410d8d1a 0x5342a9818b0872 0x72c258851905fa))))) (q (q (q (q (w 0x122c24684cb070e 0x18dc2cb85b50b0a 0x1a5c23887490b8a 0x195434386910896) (w 0x43434a844900b2 0x1d0a02cc6990b6e 0xe941de410d867e 0x112e129823a867f)) (q (w 0x21022dbc239055d 0xf84411461786b2 0x22ca02cc68d00b2 0x1c43d84637874e) (w 0x124232ac31b077e 0x1e0c154468b8892 0x1a563d3829c8d23 0xc234bc4b110a5))) (q (q (w 0x10641cf403186ba 0x12e40ad848086bb 0x1d0e03881448d33 0x1ac23d3c0db0cb5) (w 0x9340a648238402 0x234e04b85f89083 0x1a9a46ac1bd055d 0x1a9246bc61b01be)) (q (w 0x8340fb48d391a6 0x236e036865a91b3 0x223246ec3d306f1 0x235a46fc5d711b6) (w 0x214a46bc3ed07c2 0x3a432d48e1889a 0x92424b822291c7 0xa7c07b84cf00c6)))) (q (q (q (w 0x39c32d42238576 0x7d40d382230d3a 0x208c10182050d06 0x13bc27e86a903f6) (w 0xf242b887b70af2 0x1e8c05e88e30d4e 0x1ac41c4840d0ade 0x2382101c8d711be)) (q (w 0x124434b84cf057a 0x1aa432c869f091e 0x1fc41018491089a 0x10342b887b70ae6) (w 0x235c46f86b10712 0x80c3d3861a8407 0xfec47186a68407 0x49c30d42038406))) (q (q (w 0x80e46f82030f4e 0x80e10188d3023d 0x1392111c0430d45 0xf6a124c0c9019a) (w 0x94c157429f81d6 0xdc2eb44978556 0x1aac001865a89fb 0x1a0e07282aa8af3)) (q (w 0x7e23d3c40f1175 0x18ea411c197030a 0x234e09288bb8406 0x70e0fb81c303f1) (w 0x235e1ec807507a9 0xd1a46fc17b0881 0x8bc153435786ae 0x11a41ad834291c7)))))) (q (q (q (q (q (w 0x8e415448e588da 0xb34165857891cf 0x40c033810691d3 0xc5420c867880cf) (w 0x196c3c188be862b 0x12ec26546798d42 0x23ae0bd81f2917f 0x23b616282c30af1)) (q (w 0x23be1558073054d 0x23c6145828d0af1 0x184a479c3750ec1 0x1b43f448f5824e) (w 0xe5c47bc3bd07b6 0x1f743c08641061a 0xdbc1dd48f98fce 0xc341cb876111f2))) (q (q (w 0x1e043ee86410fce 0xdbe3b0838b071a 0x112420884050f19 0x10161b788f28717) (w 0x12a41c5c38b0ca5 0x1e361d1847100e6 0xc343c688570715 0xc5c3ef841b0fd2)) (q (w 0x1f743f3830f0636 0x1d843c0833d0c82 0x205c413865108e2 0xddc3b0438b880a) (w 0x18f21b7c36f0716 0xeec3ee438b8552 0x1f7447b8780880b 0xac415d838a8fbf)))) (q (q (q (w 0x1bc32884711006 0x172c30983bd0fca 0x209c1ee83d107e2 0xc3419684330836) (w 0x19043f38317067a 0x10143c087df0fd2 0x194218bc7610fba 0x209c18b83d70f1a)) (q (w 0x190418784330836 0x1f7420287810fd2 0xcf610f849c862f 0x112424d87fd0915) (w 0x19441c48471095a 0xe3c1d086530fca 0x1e043ee8827062e 0x1fa218bc36f0ba2))) (q (q (w 0x23dc3c087dd0746 0x1e043ee8317102e 0xc5c41e864c862f 0x1d0c1df436f8ec2) (w 0x190420f84450776 0x1f7418b864d0636 0x1e043988761102e 0x1d8418b864d0636)) (q (w 0xffc3ee836f0fba 0xdbe04e883e862f 0x5221c5c2e903e9 0xebc46143d180de) (w 0xdd419183db07b2 0x95c11d440586f2 0xdda24dc4a90946 0x13321abc37906ae))))) (q (q (q (q (w 0xdbc415476188ee 0x20743c0c80d062e 0x1f2e04e87ca8f1b 0x12a23eec3a30779) (w 0x95c25447df8742 0x12a212bc3a10946 0x1f961d082570476 0x1f9e050809b0f35)) (q (w 0x47c3cd808f0c05 0x5140fc47e9862e 0x1fa41b787fd828e 0x1fa618b878d108e) (w 0x211c3f480e90ff9 0xef23c6c3170f1a 0x47c33687e980ea 0xfec3c686fb062e))) (q (q (w 0x203604e866c9007 0xfec3c686fb1006 0x203408e478d862e 0x6023bfc77f062e) (w 0x200e21f8445033a 0x4723bfc3fb0efd 0x27408c4817813a 0x180c04e85f4903b)) (q (w 0x20ae18d8444904f 0xc5a41fc30f0875 0x25c41348c3823a 0x23ce18c830c904f) (w 0xc5c46188270f35 0x1dfe3bf8317109a 0x11b2426c31b1005 0x10ec208856d0682)))) (q (q (q (w 0xaec14d853b0eaa 0x5b410f814b09a6 0x230e46e83c08a77 0xc3c18d853b0a8d) (w 0x196c3f2854b1186 0x52c32f81470f7a 0x37c07488550aa2 0x14ee3e080bd01d6)) (q (w 0x55c0cc823f04f1 0x1ee213ec27d0306 0x1e343bf81150a76 0xc5c08a87e9062e) (w 0x233c18941158efe 0x209c08f453b85da 0x127a08ac317022a 0x148c0f6478d8b46))) (q (q (w 0x215610f826c8f73 0x10ac21688cb0e2d 0x233e18d83be9187 0x202617984231011) (w 0xefa221c31b0885 0x5b420948dd864a 0x45608a878091ef 0x12023c0c5a30b11)) (q (w 0x12b426148f983be 0x113e46e844e91f7 0x1f4a46ec3890e5d 0x20b43bf48fd8f16) (w 0x19f208ac317022a 0xf4413b431788fe 0x7b23bfc27b08ff 0xad414c482d82c6))))))) (q (q (q (q (q (q (w 0x127247fc2d1042e 0xd6c23649018822 0xe42f5435b88d2 0x10c2e849038dee) (w 0xd42ee49058072 0x18ea482c9050c86 0x1912483c2db05ae 0x2fc31149098236)) (q (w 0x18c2485c6b90c86 0x24363638651017e 0xd6c23488f90555 0x20c641884d491f3) (w 0x134c1f185810795 0x6c4271851c8b03 0x243e10685ec8363 0x18ea488c0eb055d))) (q (q (w 0x3a428745318a62 0x171e16b85c69227 0x24560a3814503e5 0xa940fa491782c2) (w 0xb6416a869c9233 0x2476001865e9237 0x245a3cac9070f29 0x14b43ed81f5036e)) (q (w 0x247c3bc865e923f 0x247e10182d705a2 0x245a48dc91b0a61 0x192c40289178006) (w 0xb6440288f09243 0x247c3ca891b1242 0xa2c14682e505ce 0xef432248058512)))) (q (q (q (w 0xf3c1d783ac923f 0x192c0018544875b 0x12941d887849247 0x12742d088cc924b) (w 0x67c0cc81f6924f 0x24a6073811e833f 0x160619a83830b01 0x11020ecc1d90555)) (q (w 0x964153492b8832 0x24b603a84a684b3 0x9620ecc1b703b1 0xe2437b425984a2) (w 0x160435e492f8706 0x1b1435c85d90c3a 0x24c605e80e701d2 0x154432f85810f7d))) (q (q (w 0x24c4003856d0cca 0x2843c84581817a 0x197c16885788f23 0x15e416886c09263) (w 0xb4410149338006 0x15fc20a47918f22 0xcd41b6493589ce 0x24de06d881c86db)) (q (w 0x1e463c888050bf5 0x24e608e809d0cbd 0xbd617c82f50775 0x39c40e43bb828e) (w 0xf6c42d8344903b 0x20cc1b781469277 0x2843de436f81d6 0xb9c40e83ba927b))))) (q (q (q (q (w 0xb940fa43bb8f22 0xb5c32d43bb8776 0xfb4313493f8fb6 0x12b437c494187c2) (w 0xeec49e893e9287 0x1e463c882e7103a 0x207635282d70d19 0xca49ec4110d59)) (q (w 0xce026805306c6 0x175a1b1c11b0f29 0x24fa2eac5d505ae 0xd8e3ca836301ce) (w 0x1fc424888e1091d 0x24fe1c4840d0ae6 0x1ac48f49458486 0x191248fc805016a))) (q (q (w 0x7cc0a3891f0126 0x1f8c278491f8c82 0x11c441b84a90b6a 0x23540d3864f0836) (w 0x1b4038806f055e 0x19040a7864d0c82 0x66c05c865107da 0xb0c491891f02f6)) (q (w 0xd8c17582b1058a 0x24fa20dc8050c26 0x248c12183ed024e 0x83410486510ba2) (w 0x17c420d81fb0416 0x18d431f86490c26 0x15e220dc36309a6 0x83410485d7128a)))) (q (q (q (w 0x1a7c26981fb0416 0xd8a3f1c6a90cb2 0x5c029491f9032 0x10341bd83890bae) (w 0x1abc41b85bd0f3e 0xbac15888ed123e 0x1ac409183ed0fc6 0xb6430d85f9100a)) (q (w 0x106e1b184d30836 0x211c09388a30b01 0x1c3fe82f705fe 0x46c0a58291041a) (w 0x49c48c82ea824f 0x14b42a883630236 0x1de420d85f5100a 0x21d42f841278836))) (q (q (w 0x106e09385f905b2 0x14b632d82d90a89 0x160649182d90af1 0x82c2c0822d0a59) (w 0x201416382eb0412 0xd8e093841b06c6 0xd8c15480e10a59 0x49c43a8127058e)) (q (w 0xd8e0de88e4824f 0x188220dc1bd08d9 0xe143ce46218956 0x11bc3e1479d866a) (w 0x1ac416c86508fc7 0x239649688e690eb 0x193a3f1c7e30c9d 0x206435748ed88e2)))))) (q (q (q (q (q (w 0x247e05183bc9233 0x1f8e41d87e3091d 0x7740aa815b1241 0x9341a78750925b) (w 0x132c24581cb0322 0x18e249fc48d099a 0xe042064639920a 0x163e434858f128b)) (q (w 0x2ca4a3c4490919 0x12824a4c13b0032 0x162c22d494b8b4a 0xcd4323494d90e2) (w 0x254619a83ca929f 0x116a2cdc4710b35 0xf843234953835a 0x6e422888b092ab))) (q (q (w 0xc6c322495782aa 0x256e1de831c92b3 0x248c0df817b10fa 0x255a4aec9590832) (w 0x5540dc88b1064a 0x8c411b806f12ba 0x1e0c2a2841900ee 0xe942a243258c82)) (q (w 0x25761d3854492af 0x255c18e83030eb6 0x190423183250952 0xd0a192c9590832) (w 0x192c182889112ba 0x1064192835b12b2 0x1514037895a88c7 0xc341d889590736)))) (q (q (q (w 0x192c192835b08c6 0xd6c1a184190c82 0xc964ac8419064a 0x255c44883070629) (w 0xc7419284190c96 0xc64322431d92b2 0x1dc2a2431d863a 0xd0e25184a5064b)) (q (w 0x22442a283a50c89 0x106432583430966 0x12941d884b88687 0x10641a1832508c7) (w 0x151411b8802864b 0x12cc19284a88967 0x6741a189230372 0xc743a28419088a))) (q (q (w 0x5fc496823a864b 0xc74259434382b6 0x12e425283430832 0x11140ce8451060a) (w 0x12040ad831d0e8a 0x1064192846906b6 0x2244182835c8687 0x106418e864b00ee)) (q (w 0xec434c431d8686 0x11a41ad831d094a 0x222a18ec419064a 0x7d2192c4110eae) (w 0x31c32b43438412 0x80c48d435d85a6 0x1e6a222c2d10522 0x168426644b38f7a))))) (q (q (q (q (w 0x160e2c184368b43 0x8fa1ddc3bb0c05 0x192e13d827700de 0xef413d80750289) (w 0x180c05087c10a56 0xb542f883bb0143 0xb4e16985f7088a 0x80c04ac1310129)) (q (w 0x7d2168c2d105a6 0xe2445643bb8372 0x4ec09b85d10c26 0x1dc0a444458242) (w 0x191404c83bd04f2 0x201416885310c82 0xb4614882d505a6 0xb4e16682cb1245))) (q (q (w 0x1ff216ac31d0ca5 0xd1c39e452b813a 0x5ec48b43478606 0xaa2298c42b0af6) (w 0xf5c4a0465787a2 0xc9c00d469987ba 0x1a8a3a2c3bf0172 0x15e23abc6b10702)) (q (w 0x2ea2bcc20f0422 0xec272475b80fe 0xbec20f47bd8a9e 0x1d0e17c8742883f) (w 0x23c21d6c0750759 0xbe430b48038512 0x100e20185c08c2f 0x24c22e0c0030291)))) (q (q (q (w 0x50c40448ad9266 0x22463f588909013 0xcea1cac2f10729 0x4fc0d8433b85de) (w 0x214e21388528363 0x1a5a470c42511c1 0x5842e04697884e 0x23c61fe89448b83)) (q (w 0x157a472c23911c9 0xff42c7455f8802 0x1116098844487fb 0x296099813b0149) (w 0x163e26e84f50089 0xf5a48ec6c11239 0x104421b492d87ba 0x10161a084049263))) (q (q (w 0x24ce1438285122d 0x20da4a2c16303ed 0xd1c3ea49578f6e 0x21f4228434786ae) (w 0x4b443b44518882 0x21f60df84688fab 0x1cf24acc1450efd 0xd6c240473d8682)) (q (w 0x1124394435b88d2 0x2576224872492b7 0x257e0b080030ff9 0x151a4b0c2090416) (w 0x1a5c26849638006 0x12b43834965899e 0x25a6256854a92cf 0x117a4b5c16112b1))))))))) (q (q (q (q (q (q (q (q (w 0xb0c48b496d866a 0x1b4154496f858a 0x56c0e087ec92e3 0x25d604c827892e7) (w 0x15ea4bbc2351249 0x22ac4bcc46302fa 0x160c266497b846a 0x24ca2c1c4710822)) (q (w 0x12b4391497d8856 0x25fc001896892ff 0x10ac001814a92d3 0x260e11385c09303) (w 0x1cba4c2c0030289 0x71c45b4987895a 0x141c2a082c0916f 0x184c16c861a8a83))) (q (q (w 0x49c09b85f09313 0xb642fc498b9236 0xafc4c481371316 0x15024c5c91b024e) (w 0x20ec2658205049e 0x17e2102c2d108e2 0x49c127c989026e 0xcb41e5498d9236)) (q (w 0x2f407287e30c8e 0x6f440c82ab03f6 0x1fc43db82050c9e 0x15bc2b985710f46) (w 0x4843ca84d3081a 0x192431a898b0562 0x263416c85d10712 0x246c09389890272)))) (q (q (q (w 0x1a40a3420590ea 0xf6417b8031020a 0x39415582a9036e 0x8141ee83e10c8e) (w 0x262409c898d05b2 0xac448d81270f2a 0x1aca102c3ed020b 0x12b432947e3895a)) (q (w 0xaaa3f1c7e305b2 0x190a077c8ef01de 0x13f24c6c6a305b2 0x112426144fd85b2) (w 0x64c2828206931f 0x14161c0887b091e 0x83428284711231 0x196435484fd008e))) (q (q (w 0x262c483879505b2 0x15cc3f88105057a 0x246c093812111e2 0x522023c875040a) (w 0x1f0c15388ef05ee 0x11bc238864f037a 0x21d448d82b10f2a 0xcc428c44fd808e)) (q (w 0x12b420a864f07fa 0x139c2bf84491032 0x132c0fd8193029a 0x192427e887b091e) (w 0x1edc023863f0c6a 0x23c42b985710fe2 0x49c09087950702 0xaf44c588751236))))) (q (q (q (q (w 0x14b2023c205020a 0x12ac3f1891b11ca 0x11142f843318562 0xcc426585bd0f3e) (w 0x21d448d812709a6 0xcc426543fd840a 0xcc610285710f6e 0xe242eb813b0bf1)) (q (w 0xff416c8331081a 0x246c093812109a6 0x1aba102c20510ea 0x3ba198c64f05b2) (w 0xcc40de87c30682 0x2634102846f08e2 0xac408280f3008e 0x11e43a87951236))) (q (q (w 0x6f409382df03e9 0x14b2082c7951236 0xcc40de810511de 0x21d448d879508e2) (w 0x246c1748126820b 0xbdc17f88a2840b 0x7d43ca42df85f6 0xe842514205840a)) (q (w 0xcb439d898c85d3 0x1e7c22e88f1081a 0x20dc2da85bd0fe6 0x21d4093812109a6) (w 0xcc40d38105008e 0x1e5448d8205037a 0x4141f6824e820b 0xf62082c91b024e)))) (q (q (q (w 0x134c222424f81ca 0xb6443a891b024e 0xfb44ab42ff820a 0x4dc17f89890ae2) (w 0xcc408282d90be2 0x21d40238205037a 0x11e48d8795024e 0x2014082c7ef0a89)) (q (w 0xb4431e80470be2 0x83c1088982840b 0x12b4224858285ff 0xd6c0ee84688663) (w 0x13f610085d087fb 0x9e2282c1a108a1 0xe3c496452d813e 0x9ec0be89828b07))) (q (q (w 0xe0432845bd84f2 0x1f8e43f88cc8e77 0x18861e48621099d 0x17243a485690b6a) (w 0x21d608a87e2900b 0x133a43fc20b11d5 0x16d44b248a38d2e 0x62431a863f0e92)) (q (w 0x194416282c31246 0xac4163861307da 0x228c43d463f840a 0x228e3a485970b6a) (w 0x193a31fc1150c7d 0x21fa472c653063a 0x87c1374907837a 0x16862d0849c9233)))))) (q (q (q (q (q (w 0x17ea23fc47f0b79 0xc3248dc2d1024e 0xc2fa47d38fa6 0xc2b6492d8c12) (w 0xc0a349578e36 0x262e4c0846292cb 0x5b4351498d850e 0xb4434249918de6)) (q (w 0x1044386468580b2 0xb4416b869c9327 0x1a740d686ae932b 0x15441f1866c932f) (w 0x215616888549333 0x258a4cdc0c10c39 0xc2a549638e2e 0x267e196845c933b))) (q (q (w 0x222a3dcc7b909a9 0xb4419049a185a2 0x268e1e883bc8643 0x7d24d2c1bd032d) (w 0x269e0de82a705c2 0x13324d4c3fd03e9 0x15fc25584e708f6 0x26ae2078417094a)) (q (w 0xa6414d80270365 0x24c0a349ad85a2 0x26c64b88144935f 0x40407f802f07e5) (w 0x26d616d82049367 0x7ca4dbc47112a5 0x22424dcc2a704ea 0x26ee17d82f90602)))) (q (q (q (w 0x26f616881270d71 0x1dc4dfc06f0779 0x1a5634a83ca9383 0x23124e1c16308a1) (w 0x1aec4bb897312f6 0x25ee0f182d1103a 0x1baa4e2c1150e91 0x21ec1bd89c786ea)) (q (w 0x165c38284490916 0xcb4229897b138a 0x10443838433081e 0x115423387029393) (w 0x1156196840f08de 0x271e1bd8381138d 0xe0437585b90cf9 0x22022dcc70506f6))) (q (q (w 0x12c446349cb88de 0x133c26881cd095a 0x27361a086fa918f 0xe524d4c1bd1351) (w 0x7b434649cf8fc6 0x214c175818d041a 0x9fc12686030276 0x273c15884c70986)) (q (w 0x218c3e281a700c2 0x1bec2ef846907c2 0x16e41c4846f08aa 0x1b3c248848d070e) (w 0x1c0c20786670dfa 0x222c3d687f10892 0x17142d585c90ad2 0x22920c6c705022a))))) (q (q (q (q (w 0x12b42a44455870e 0xa6435d44c78986 0x214c1758245058e 0x11a40d38603026e) (w 0x18942dc848b08de 0x231c1f083ed0df6 0x13bc381840f0cce 0x7ec43887b709aa)) (q (w 0x1154263819104fe 0x17142d5888b0fe2 0x1bf43828449022a 0x1d422a4c18d0d9e) (w 0x6442a4824d0396 0x16ac0c68455098e 0x1b3c44585c50fe2 0x1c1422486670dfa))) (q (q (w 0x8c0da418d822a 0x4cc3f3811c836b 0x12ac2ba89668a93 0x26d404a86028aeb) (w 0x2076346881d0b73 0x63416886bb1352 0x1a920c6c40f0e06 0xa240c588a584da)) (q (w 0x72c10a82eb029a 0x146441b84a50562 0x101c25584b10276 0x1bf436784c30c06) (w 0xe242ef83870cce 0x273e0fd81150b36 0xdd44cfc1a7133d 0x1dd421c49d183ea)))) (q (q (q (w 0x1a344e4845d03ca 0x1bac24681fb13a2 0xe043f887550b1a 0x4542cd888b06f6) (w 0x796224818d08e2 0x1c1221cc9d10dd5 0x4c409341e583ca 0x15d43bac603008e)) (q (w 0x272616886bb0986 0x112424685990b56 0x1db22ccc70508e2 0x217642e88ab0e86) (w 0xb4435d827f0eea 0x21ec1bd843893a7 0x16bc3f987f10916 0x16640fd89c90b52))) (q (q (w 0x11c4346844913a6 0x1c1c0f2897b0e0a 0x103c0c684530822 0x6d40f6418d8866) (w 0x7963e289cc836b 0xd6a2ccc3e90a9d 0xa642d7c1c5034e 0x25dc42e497b935a)) (q (w 0x27261f086fa90bb 0xd6a4e6c3e90a31 0xa6411d81a702b6 0x1294251821500ee) (w 0x6343e6870093a7 0x275e2be841493ab 0x13341a784ad1181 0x2306238883b106e))))))) (q (q (q (q (q (q (w 0x276625684b11269 0x1f343c9817f0a09 0x7b400681768a0b 0x38411682a882ef) (w 0xf644cf82aa8f27 0x440ba499f81ca 0x21ae43581ec93b7 0x5fc228820b13a9)) (q (w 0x27560c68701081e 0x124e26383870925 0x124e2498479098d 0x139a4eec9cd117d) (w 0x85c38389ab0572 0x58c1368855042a 0x15fc223844d0882 0x103c33384130926))) (q (q (w 0x16d426a84610e02 0x1c144e285970b52 0x45436786fd031a 0x274610689d093bf) (w 0x27861c486eb0bbe 0x11c441d837b0702 0x16344ea86a513be 0x1c144e285971342)) (q (w 0x27644e549e3822a 0x5dc0d381a908d2 0x15fc22689cd0a2a 0x104c24989df0afa) (w 0x1eb420786670e06 0x27142cb85a91342 0x1c1436786fd031a 0x272e4f1868d022a)))) (q (q (q (w 0x11c40d6886b0919 0x1eb44f1868d1396 0x634380840f1342 0x27142cb8705022a) (w 0x11ec4e684d090d7 0xa0427349cb8572 0x1e2427349df8506 0x69c234846f0f0e)) (q (w 0x1a343bf816303da 0x1a944d087ad0a0a 0x15f42bf89cb13be 0x1bf436787030826) (w 0x1c0420786d10cce 0x165c3828115031a 0x21ac13f89c50b6a 0x272e4e688808f5b))) (q (q (w 0xae422684bd029a 0x11c44608787091a 0x165c2da886b0f5a 0x199c37e86cf138a) (w 0x1eb63828115031a 0x15d444084790a31 0x15d636786fd139a 0x5541ad81a70f71)) (q (w 0x11040b185751162 0x165c2d48493088e 0x26a42be868d138a 0x1bf436787030826) (w 0x4540c68701081e 0x124e3d686bb0e0a 0x7b40d388ef0f35 0x11040b189d10d1a))))) (q (q (q (q (w 0xac422386eb0bbe 0x12341bd83810712 0x148c2c6883b1182 0x135444585970b6a) (w 0x1bf436784710e92 0x4540c68701081e 0x15d63d686bb0e0a 0x1a94246847b13bd)) (q (w 0x1bf4220877f088e 0x1c0420786d10cce 0x21ae13f8705031a 0x14840f685af0369) (w 0x27142cb886b02c6 0x26a42bf868d0a3e 0x15d438184130926 0x63420787ad0d76))) (q (q (w 0x68c3bf4493822a 0x132a290c44108a2 0x11542634575939a 0x273425d8880898f) (w 0x104c2be84c7090a 0x4540c686fd0d9e 0x16a42cb84930e0a 0x12ac4e544c7938a)) (q (w 0x105410a857d094a 0x58c42a826d0e0e 0x1bf436786bb03ee 0x124c0fd818d081e) (w 0x1354230870508e2 0x27543528115098e 0x273c4b384c28b5f 0x226c322477f8e0a)))) (q (q (q (w 0x24a407686251282 0x6dc3cd85010f26 0x85404381f50552 0x5ec136827112de) (w 0x1bfc4ea86a50b5e 0x1c14244856f03f6 0x1dfc223844102c6 0x131c08a84d508c2)) (q (w 0x124c4e285a90b6a 0x12260c68701081e 0xbac12382891149 0x2734158813b029a) (w 0x177c44084cd0c06 0x1a340fe820113b2 0x113422081630912 0x1354230877f088e))) (q (q (w 0x1bf436784c708e2 0x634380840f0cce 0x124c0fd8705022a 0x12264e285b50b52) (w 0x85410f89ab12cd 0x72c23d897b099a 0x1a94277828113be 0x26a428286bb09aa)) (q (w 0x103c33386fd03c6 0x16d438281150e02 0x124c2448191138a 0x104c2bf851f0e06) (w 0x273446344c7831a 0x1a340fe84e7049a 0x104c2be857f098e 0x63433386fd0d9e)))))) (q (q (q (q (q (w 0x6444e285b50e0a 0x2782263c4930912 0x11c42cd885f06f6 0x454445858d0e0a) (w 0x27340e588408b5f 0x64425e8881099a 0x27642038880897b 0x166c2d7868d03fa)) (q (w 0x1b3c2638471097a 0x4540c686670dfa 0x27142da85970e0a 0x64624984890322) (w 0x122616887750d75 0x1414249c5b90d19 0x634380840f0912 0x274c4b341918322))) (q (q (w 0x1fd225ec6bb0956 0x36c28744c781ca 0x137c288817681b7 0x1bec26386248a1f) (w 0x131e1ee83e107da 0xcf638389670679 0x792288c0e50c49 0xcb423282ab017a)) (q (w 0x10f41bb41e586ea 0x16ac25e84c288cb 0x12f626a85c509de 0x222c3aa8945086d) (w 0x16e63e686a48b5f 0xfb437d86370c49 0x1e6c3bac3dd07c2 0x1eb61f1874c8eff)))) (q (q (q (w 0xbaa278c4f10b51 0x168c43847f58562 0x210608a8191067a 0x214406888af0c89) (w 0xcb437d8695017a 0x7d418a867d034e 0xc563bf8115021a 0x21c425e84bb0ce1)) (q (w 0x21043bf8291022a 0x140225ec5050d4a 0x94403980690aaa 0x189409c82eb124a) (w 0x228a2aac2b10576 0x12f437582830982 0x1dfc3cd8555062a 0x5ec08a86670d9e))) (q (q (w 0x7dc28286a51082 0xe044e886ea862b 0x1fc42c6883b06f6 0xc5438184711342) (w 0x163422d44bd822a 0x11c40d3894c8aab 0x26a4338c70303ea 0x4540c884bd0d76)) (q (w 0xc3c3b786ea897b 0x1d5424885630702 0x222c22481910fe2 0x1de43224695822a) (w 0x10323b7c121024a 0x1dbc206477f87c2 0x1e7c19e879b0eea 0x1dbe43885c90b46))))) (q (q (q (q (w 0x141435281150322 0x1c0425e85df0712 0x1c0c4d486bb0d2a 0x12f42ef83890b62) (w 0x12f634a8701022a 0xe241fe85b10e05 0x83422885df03de 0x1a5438084bd0416)) (q (w 0xcf42dc41ef822a 0x64408a88710b46 0x206435d81ef0832 0xe042c6843883df) (w 0x11c42d8888b06f6 0x7be08a81ef0e06 0x10e624888e1091d 0x199c367888b0fe2))) (q (q (w 0x8342ef8389022a 0x82c10485010486 0x1a5438041ef83de 0xe243b741ef83de) (w 0x141418a86a50bbe 0x206435d81150322 0x24ca18ac1ef03f6 0x5fc13b81f30372)) (q (w 0xcf424e86a5042a 0x1c1c4b388710b46 0x206435d83150832 0x7ec08a81910dfe) (w 0x4540c8867103de 0x16ba0dcc1ef03f6 0x1c040c88449022a 0x6e60f781fb0372)))) (q (q (q (w 0x1a5c261828110a5 0x1a942238189091a 0x1b3c290844108a2 0x720f7c6d10cce) (w 0x10fc02780510276 0xdec1c484470bbe 0x5540f0848f091a 0x69c234835b08de)) (q (w 0x148c0f7816303da 0x16ac44587f109aa 0x4540dc868d0b8a 0x13e1448602803b) (w 0x220c42941e184ee 0x79218ac48f03db 0x133c18a82b106f6 0x1fc433386cf098e))) (q (q (w 0x16ac3db85651116 0x259c24e82190b8a 0x168c19e86bb0e0e 0x7960c8811510e2) (w 0x79437583810629 0x1fc433386cf0432 0x12742e285ab1116 0x45443885a30e0e)) (q (w 0xc520f2c19112ce 0x1bec1f084cf048e 0x1b3c232853306f6 0x1edc44587f10cce) (w 0x79435281e1087a 0x168c383849d042a 0x10644b3819110e2 0xc5608a85c50b56)))))))) (q (q (q (q (q (q (q (w 0x10c2ef85490c89 0x1a9418a86eb0072 0x1a3400e841903ca 0x42c484401d8372) (w 0x1f143a680bd0242 0xcb41a086fb07c2 0x454438856508ce 0x22744e48880867b)) (q (w 0x1e1c273446592ce 0x22fc26385990d76 0x1b3c19e846f0916 0x222c3f886670dfa) (w 0xcf608a88710f6e 0x1e6c3ba884f0995 0xcf4243838708ca 0x1edc33386fd0d9e))) (q (q (w 0x7f40ff811510e2 0x14a19ec1b90d1a 0xe7c09983290656 0x10c1878645087e) (w 0xd82194c6ff0e6a 0x11bc240848b0606 0xcb4236846703ae 0xcf437583810652)) (q (w 0x222c2ad87f10da2 0x7410085df022a 0x214a0ebc1b90d1a 0xca624284c3048a) (w 0xf8412388210725 0x18c1948881099a 0x1c1c4b388b9093a 0x7fc0fe81d70832)))) (q (q (q (w 0x168c3db85ab003a 0x1bf436788710b8a 0x1a3408a81910cce 0x115429d401d8372) (w 0x1a340b786fd0892 0x7a4248416f8372 0x158c21b816f0702 0x64444587f10eaa)) (q (w 0x11240dc868d022a 0x75e4ef854e82df 0x740b7c16f0e01 0x20dc1f68624803b) (w 0x1bea194c2b1058e 0xcae1f083ed0a22 0xaac4e3859b117e 0x1aec19681a70652))) (q (q (w 0x1edc4db886908b6 0x11c444588710b1a 0x6e434681150322 0xbfc4b88278867b) (w 0x7bc0df879b0302 0xc54107821107fa 0xe041c486eb0bbe 0xb9417081fb0dfe)) (q (w 0x1fc419e8703003a 0x6e42e285ab1116 0x69c4164181822a 0x740fd83fd03de) (w 0x1354291833d0e06 0x17142d5888b0fe2 0x7be08a81b90d1a 0x9e402187e70c89))))) (q (q (q (q (w 0x1bac24e86a5042a 0x106418a870703ca 0x123c226869703de 0x199c36781810922) (w 0x7417281fb0322 0x222c3f8833d0e06 0x6e434688710b46 0x146200ec16f022a)) (q (w 0x16d44ee859708aa 0x5bc3c3814c82df 0x11c44db87f30b6a 0x74382416f83fa) (w 0x60611a89a6803b 0x206448382091301 0x49c3f68181083a 0x6060de89a90716))) (q (q (w 0x20720dcc0dd09b1 0x7416886bb0302 0xb1429881f283cb 0x1fb43b8846305c2) (w 0xcac15441ef846a 0x1fcc2da832909a2 0x8d40f781a708b6 0x11c416886bb0322)) (q (w 0x1c140f287030912 0x58c0f041ef803a 0x168438082150662 0x1c1c20f89670a0a) (w 0x1224238819103de 0x7438281e50e06 0x64600e84890926 0x24ca0f0c4890039)))) (q (q (q (w 0x1b43cd41e585ca 0xaa40db81e504f2 0xb4435d86ff054e 0x7840c882b1003a) (w 0x79611981488323 0xb4435d86d10322 0x78424981e1003a 0x33426b4191803a)) (q (w 0x11c42aa89a083c3 0x134422b83ca83df 0x1edc2b2862083e7 0xc564e6814c84f3) (w 0x1dfa194c16303e1 0xfb43a6432b8712 0x135a198c1150712 0x2c403433d8116))) (q (q (w 0x10341a9801f00ae 0x1e7c07c80f70226 0xa6c29e84fb09da 0xb4415d80bf07da) (w 0x4a443b401f87fe 0x3de168882880af 0x1eb207cc2b709bd 0x59413642b785a2)) (q (w 0x44413943538506 0x254c43984cc86c3 0x137c06481e08717 0xd8415c816b02ca) (w 0x1184150829911fe 0x78616884d509de 0x20c214cc0890679 0x1a5a19ec2d1035a)))))) (q (q (q (q (q (w 0x1424209439f83fe 0x12bc24e43ff89be 0x115e2be814d0826 0x119601f803b09c5) (w 0x53211dc0770475 0x34413c448788ca 0xb4406887b307c2 0x122619a840284f3)) (q (w 0x7760e881dd08d5 0x1d22235c6d90cc1 0x12b4319449385a2 0x8962978224897b) (w 0x36626e84f901b1 0x58c0f481f700b1 0x17c11241e983f6 0xf84267405f8282))) (q (q (w 0x131e01a85ea844b 0x24bc2ee83810bd5 0x14461f0889e89f7 0x18ea290c0430be1) (w 0x10c300452f8446 0x14f602186528a63 0x1ef22a4c16112c9 0xf2c1c8834b007e)) (q (w 0x21c43a685650792 0x1c8a1c8c0c107c6 0x1c8c4ce45a18fd6 0x16e602186508b5f) (w 0x188647883f710f5 0x153a322c3e10bc1 0x157c36f43eb87d6 0x18f2178c2f10da6)))) (q (q (q (w 0xc82333c6b90086 0x5f43254671842a 0x133c1a885928d2b 0xd2c1e545938996) (w 0xf7c438874d0aca 0x1bee068869c8dd7 0x23237ec19b04f5 0x10f42bd408d89ee)) (q (w 0xc8610f832089ef 0x35e26e84f901ad 0x13e637a84710ded 0x153237fc0030aa1) (w 0x1b8c3a847018006 0x1c3a3a8c67b0e3a 0x1bf405c476f87c2 0x1dc60e885488dfb))) (q (q (w 0x1b1a3bac1230c39 0x173a3bfc6c3131e 0x1bda3d6c123024a 0x13f432845b98b72) (w 0x1ece09285d889fb 0xd5604c835512e9 0x1ef60ab815b0425 0x1eb63d688f50ba1)) (q (w 0x4c409389950d09 0x10bc2a447958f2a 0x48c43647e786b6 0x131e26386508fd7) (w 0x19b23f6c0350b99 0x83c496481d8006 0x17ba410c1250b9a 0x20b62f888298246))))) (q (q (q (q (w 0x2072380c71f0e01 0xe0c2e6481d8e16 0x188a1c1c40d0c02 0xfb4318483187da) (w 0xe0e1f083829083 0x183a2f2c0350bc9 0x213e20686010702 0x21462e681250be1)) (q (w 0x1342435c27508a1 0x83c175487389f2 0x16ba44dc13910ef 0xb2c40e489d8596) (w 0xb1445e489f859a 0x229617f88929147 0x22be296814504ed 0x181211bc2370291))) (q (q (w 0x17044c643838706 0xb3444d48b9850a 0x178406885d89137 0x1672460c113006a) (w 0x26322cec15712f2 0x14b40a548c7850a 0x228c463801d10ba 0x27c0a5485d846a)) (q (w 0xf041d284b2813f 0x15ec04f884b087a 0x21744b9801d08c6 0xe04420409f846a) (w 0x11443a187b08783 0xc5e1a08316887b 0xd6a259c1570d29 0x60c13d4695837e)))) (q (q (q (w 0xb1c09c82ea9083 0x5860b089849097 0x402451c1fb0921 0x84445248f58272) (w 0x21ae4358924914b 0x145427381fd02ed 0x10543c487870afe 0x7bc29185970b6a)) (q (w 0x11c40d684d50e92 0x99424a831d0c9e 0x19443248635136a 0x15ec4bb41778866) (w 0x17942e0431d917a 0x270a2f2c98108c6 0x6b40f787b9081e 0x162c10a838a917b))) (q (q (w 0x1d24438833d0b6a 0xbaa1c5c2eb0562 0x1f9c43e48ff859e 0x1f9e16582cd1302) (w 0x115a048c0910451 0x1ea42ca421b8436 0x23442fa422989fe 0x19542fa44ff8c06)) (q (w 0x1954205884e8cab 0xbac0fd8439080e 0x4e449682430596 0x165c01a85cd1136) (w 0x12cc30187490ade 0x17f42f989b509fe 0x11ac00f44078c1e 0x101c41485ef017e))))))) (q (q (q (q (q (q (w 0x181c2f985fd0bf6 0x26ec4ac4407936a 0x8fa235c7670873 0x25d405a89c100fe) (w 0x2444ac46558132 0x11ac32a81908123 0x11ac2034655826e 0x6c12a80b69213)) (q (w 0xefc4e08319047e 0x101c00e809912ea 0x8fe48484b3136a 0xef405a83b30109) (w 0x644042c09912ea 0x101c32a823f0276 0xc6600b882e847f 0x1242203c1fb05d5))) (q (q (w 0x80622483890402 0x25d41de807704f9 0x264420427d8132 0x53c0f181910cab) (w 0x26ec11f87ed0ece 0x210632a801c905f 0xbac10981d107f9 0x9f40c841d18fce)) (q (w 0x1fb40f1882f04fb 0x8ac49647e7847e 0x1b643f549099126 0x181c41485ef003e) (w 0x21f236cc5fd0be6 0x12b4261893f08de 0x183c20e86110892 0x13b436c889b09fe)))) (q (q (q (w 0x17242cb85a90b6a 0x17f42fd860b0e92 0x26d40f186070be6 0x11ac27fc7e7047e) (w 0x55410888fe8fd7 0x60c32548ff82ae 0x107444d86948307 0xbac0df83fc8d2b)) (q (w 0x224c0c1815b04a6 0x1fac20e869511fe 0x8fc0f184ff0276 0x8441c541838fce) (w 0x4e4307890908e2 0x26d40f187ed1136 0x8fc0c1860d0bf6 0x1b6405f8228837f))) (q (q (w 0x7bc30740bf8bde 0x2fc0df86110822 0x17ec306860b035a 0x251a05fc23f0306) (w 0x17a42f581bf88e2 0x165c129c0350453 0xbac0fd873f0e92 0x224c11585e5059a)) (q (w 0x17a21c5c13703c6 0xff601a85d9067a 0x1d242cb81fb04a5 0xbac15883fc89ff) (w 0x1cfc2ce821509fe 0x251a1c5c1370716 0xcf42cb82b1080e 0x247438b84710e92))))) (q (q (q (q (w 0x8ac2e0870112ae 0x53c0f18893042a 0xe2c44d87671376 0x60c11f89b5026e) (w 0x78c4204183817e 0x2fc417813b11fe 0x60e11f89b50306 0x1cbc39589871201)) (q (w 0x9f60f1827c8457 0x2fe0c180bf047e 0x18f20c1c2530e7d 0x1f120bbc0bf02ee) (w 0xd043dc8647052e 0x77424e8163065a 0x84c31c840f0c96 0x12b40f181d10f7a))) (q (q (w 0x21c42d185c90ad2 0x194432988bd0c9e 0x4dc17581fb0c7a 0x5dc2f884b305a6) (w 0x248a0e8c0bf136a 0x17c40e8889b0122 0x5dc25980bf0c82 0xfb415d87e28123)) (q (w 0x5dc32980910c26 0x24605f863d136a 0x5de05f846b0be1 0x2440bb827d0be1) (w 0x5bc2874091817e 0x165c2da87890f0e 0x26dc2c887f30a46 0x106430681ad08e2)))) (q (q (q (w 0x994219886b081e 0x17f42f98607136a 0xa1c142892d038a 0x244144860f0bf6) (w 0x6540048014817f 0x13cc0a6816703fe 0x130c17e85190962 0x165c2d4820108aa)) (q (w 0x182c22487490b8a 0x9fc4da860f017e 0x7142fe85f30c0e 0xa241438285125a) (w 0x86c42940098122 0x12b43f184cd139a 0x21c42d187490b6a 0x5344298574802b))) (q (q (w 0x1e1c2388014817f 0x112422680bf056a 0x1d242d485b50986 0x2430884ad0c1e) (w 0x17cc303827f136a 0xa1449681c50bfa 0x24414485fb050e 0x21b43cc86268013)) (q (w 0x2462388880802b 0x17d20b3c8a51095 0x5be11a82a901c2 0x16f4496897102a5) (w 0x1734425889b05fe 0xb1c30485ff006a 0x5540be847e82ef 0x2430485ff02ee)))))) (q (q (q (q (q (w 0x26d40f1809e82ab 0xd043d5409f8012 0xdec301860d109e 0x1d3404886050ade) (w 0x184425683910e92 0x5542f783ed013e 0x17cc30389b50c1e 0x59c2e641558bfa)) (q (w 0x78c3a485970402 0x182c3048009136a 0x21742ce41678c1e 0x213a0bbc235118a) (w 0x15bc237860d0a7e 0x1d2444080910c0a 0x184420e84ad0722 0x59c2f783ed02ee))) (q (q (w 0x26d40f181550c1e 0x17f42f986070012 0x6ec47785f482ab 0x9d43d082a882ef) (w 0x107c048845107c2 0x183c14881770c1a 0xfb415e87e282ef 0x113405f81770bde)) (q (w 0x1d242d485b50986 0x26d404f8611095a 0x9fc2fe85f30c0e 0xa1c49682c5038a) (w 0x183c0048155050a 0x18442568752813f 0x182c22480bf863a 0x24b4162860f013e)))) (q (q (q (w 0x55413f8285050e 0x5ba04fc009136a 0x9da0aac829058e 0xbfc2de816f9362) (w 0x65616382eb1136 0xa1414381771259 0x55430884ad032a 0x4942e686090bfe)) (q (w 0x55641482c70242 0xa1414380bf1259 0x182c224816704fe 0x20a4163860f02aa) (w 0x27e00489b5013e 0x2fe45589bb0289 0x11020aac2df12b1 0x1a0b3c17d0342))) (q (q (w 0x25cc4b5889b006a 0x55420f816703c6 0x1fbc163813705d6 0x1fbc0aa41678512) (w 0x27c0bbc28902ab 0xfb4315417d8012 0x15b41f6831e832b 0x16d42a6854b0aa2)) (q (w 0x2fc0b3817d0e92 0x2404f82890fde 0x65418f40bf936a 0x16bc38089570b82) (w 0x60e0fd818282fb 0x18920cac62b0dfd 0x7462ef87050662 0x77614487ef0871))))) (q (w 0x84e163813705d5 0x84a10dc65503a1 0xa2410d82890306 0x2fc0bb87490b2e) (w 0x78c4da8009013e 0x307 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073939),(3,9799073808),(4,837770146608824367),(10,708167594684214036332414230550),(14,1753150),(15,247607957310040695734148522013),(24,111611974123661),(25,6494028621053070286984),(35,12215107647),(39,14362812599),(43,120407194837145),(44,95663820357678),(47,282270278373146871828672757766),(51,8117414157133615882380),(66,7932928714642596003993),(70,1765440742286835718),(72,4280153590688689913918),(74,12282224793),(79,6752219983288012759071),(80,101167351980184),(82,963870386621178001),(95,8523220007653348859935),(107,1338782645162543749576811622776838),(108,1825580289944514897476308764278790),(109,720663362091032723),(119,8043627195683057156252),(123,11585073225236054728730),(124,960671695881713977011655163933),(130,6899911046514726871070),(134,129206509478033),(138,95),(139,87421510426774),(147,102816552321087),(151,118208171548817),(162,13020487826),(163,13020520594),(164,13020586130),(165,1859730),(166,14905419600110310195234),(167,13020504210),(168,13020536978),(169,13020602514),(170,1058448729118793881),(176,1026919682631073959),(179,599232801380113326507127332895),(180,1612345298024587305),(183,58639839069355527435075735),(185,100957333674376439123271754),(186,10847144907794660253702),(187,129205167120537),(190,940907578502862666835235766428),(192,129205167054911),(193,453136835092692692357177671711),(194,126456052383911),(195,126456052433063),(198,14362140771),(200,214),(202,810742502202245148),(203,11745444009),(207,12416573609),(210,70124486732194071539032209),(216,163425616307353245215308726278),(217,10994736874783114616842),(218,6126025544605040431963892701560870),(220,12550660253),(223,1657386792460804144),(224,128654538801323),(225,128655344132262),(232,963856091828437024),(235,30225949692733848398692386),(236,102816082665626),(238,133603213631641),(240,16617256657240110539194005292897812511),(242,106665178751155),(244,51681207656487),(246,7627097169904960343207740942221346),(247,4169446099700865785898),(249,7708172336237054321208571025776666),(256,1657386792191909905),(257,12215115830),(258,10603716638),(265,842274297200484505),(273,927841582420713503),(274,208914994651196),(276,13577857559734784491536),(277,13651680614305269342258),(283,133603683393715),(285,950361788171845811),(286,1089971177462849682),(288,1089973376620322962),(292,123615100291544634567647238),(295,990912328102273181),(299,1094498968963571893),(300,102816753819818),(303,16443482301),(316,1032536902406387905875705028639),(332,117570471175457090184601610),(335,986403780672577695),(336,3468267141473241481242),(347,3468397757407911215133),(360,516155),(361,851272699154243614),(362,1058472916629209118),(372,1099011914909573335),(376,8634058061797673951294),(378,1761475),(382,216060746367042),(383,8412557571359201697937),(393,179225630400518),(394,30226576882029605006147618),(395,8670987648569691291822),(396,761196308224680076),(398,73450729890642175456633005),(399,1711431087903563868),(400,4243174508307478405146),(402,34760565381074805980643366),(404,96768768688167),(405,12987016786332570877969),(412,12175256455500821782538),(413,3911160146475216363530),(414,3948026603128125538351),(415,133605092409491),(417,11745468586),(418,128656686547147),(419,1053968771273375951),(422,1630361895557636173),(425,11437260579116744564777),(426,64987585052536518210691208),(427,128657491878086),(429,129207784276138),(430,28413151371721600143843357),(432,93694038664124370870591515),(433,8670987648019868377263),(438,100949253964441708053258310),(439,986406528444883103),(440,114363101438023),(447,1657386792259280973),(449,106393515834328600525127712),(457,185823505571858),(458,513465338672283666),(463,35365249678817208274640930),(468,981902380739747986),(469,1089988771796639890),(470,133055739748507),(472,133605831123122),(477,129204428857517),(480,85768148754511),(488,13020586135),(501,1837523629790216221),(504,8412710713539151020189),(506,14832844956),(507,3023201),(511,262474119626695491017844785186),(513,12765561280205473407007),(514,8670996655768946098330),(521,194620672491619),(522,194621209362531),(523,194621209395299),(525,1058470170803527855),(526,16242229475),(527,16242262243),(542,8523413693780991475863),(545,1044962121573064870),(546,12987232991551754584094),(549,851282596369686674),(551,128108541436054),(552,127008760987814),(554,202317723664461),(555,67133518563449852033142546417290903586),(560,3547447),(561,133605830852786),(562,14942159963120948469778),(574,33853944816854226757500972),(576,15906472108),(579,2028404384168122559704495900844050),(580,104576031414278396255363103),(585,27716730939),(587,102816485294234),(589,8966135548799832473746),(602,16443654356),(603,16443654324),(604,16443408564),(606,133051376902172),(611,86871083188271),(618,28991799358),(619,14351864145614343323654),(620,10671595674),(621,14499438098204019736582),(622,14647012050793696149510),(623,14315123789751604543522),(624,2312442300355490579888528234397714),(625,14942159955973048975366),(626,15089733908562725388294),(627,15089887040847405711394),(628,3449143),(629,2941239),(630,3514655),(631,3547451),(632,1697916440328028202),(635,128658095792295),(636,128656685768782),(637,13825605713),(638,711647909250457630),(639,579409438666202131664948551711),(640,117659825176744),(641,3547423),(642,127008761110703),(643,14647165183078376472610),(644,3187043),(645,213311967297602),(646,3187015),(648,522469239928897596),(650,3350823),(651,3186987),(652,222657816133698),(655,3350827),(656,86871619788847),(657,3547439),(661,968380584257904791),(662,968375087236792467),(663,927841589400092719),(664,113259898593311),(665,129207314800838),(666,3468267139824309649430),(667,3121467),(668,3468267142023601274906),(669,450402848791388166),(670,1089957978893312047),(671,1062978719844098255),(672,247606446115881701997610811420),(674,10604396574),(675,15436234854),(676,1026919682631098536),(677,16241541234),(678,1196144),(679,224307083575362),(680,10470178844),(682,1914089222441812010),(684,4169450606598021529670),(685,3481935),(686,3514703),(687,3948017612972844769342),(689,1612350795918622790),(690,3416411),(691,13892198475),(692,3514715),(694,15704670314),(699,1876114),(700,819754100107386934),(701,15705358563),(704,6715425585332479049791),(705,120406858768467),(706,3449191),(707,940924498815185734790084386826),(708,203417369329714),(709,3416427),(710,3481963),(711,193138595101796551330933850118),(713,940869492838205942222597791810),(714,11585037195888474431514),(716,224307083714626),(717,4169446102999400841278),(719,133605361377430),(720,15369650290),(721,3416435),(722,3449203),(723,1053945129088696474),(725,3449209),(726,1053958323832209555),(727,1089970077414260850),(728,4169446097500903030832),(729,10738720795),(731,1094477525197996179),(732,113260301778991),(735,828746454143238177),(736,1026919683100868776),(737,409871550716837919),(738,28186492990),(739,102266258841655),(740,28723363902),(741,133605831188693),(745,121509995208909),(746,819750799357239312),(749,9003105606939157643476),(762,1245330),(779,1026942225236975816),(784,4169450606598893985824),(795,1094495670428213395),(799,103916399476766),(802,119856431865872),(811,873801694353506455),(813,12215009334),(815,12483444794),(816,3468267126628559306774),(818,13825622094),(819,927843788423381039),(820,16309330098),(822,14630928474),(824,806196014372839450),(826,129207784677578),(828,8966135553747701907510),(830,1058470171944542412),(832,10738720791),(833,986391685037899933),(834,102266259095598),(836,222108463186019),(837,1657386792192180272),(840,1094481374696923290),(843,4317047079933741170722),(844,115459191160925),(885,3468397755758845100058),(893,6863008500583537827867),(894,6789226070776395014294),(896,98967590600816),(920,133605361377478),(921,1504246261309063238),(922,1504264403250921542),(923,196819561537603),(924,196819561537571),(925,86866855059486),(926,129207314800841),(927,1035907085977903135),(928,126454038667369),(929,14161338519),(930,64986551962798151852802192),(931,8486484160886587252763),(932,27716730942),(933,3468402267056396288026),(934,423388947876921376),(935,86871082934302),(936,504444943197372456),(938,3481959),(939,113261912137782),(940,968389932254576791),(941,6789217058629136621704),(942,1094495670428688586),(943,113813212455110),(944,1711431637256339501),(945,4169428083102393548848),(946,8412670175645416308881),(948,129205167055014),(949,91277699689437103546294314),(950,1094477526137757846),(951,128657491050589),(952,1026919682966642856),(953,28413114347620815381717014),(954,837755296490463263),(955,87971601768595),(956,10738720915),(957,1094478076094701715),(958,1058470171944542317),(959,13872987473606244515896),(960,229255892582450),(961,133603683426483),(962,16443408569),(963,208914457518133),(964,1657386792527454249),(965,118211527385238),(966,1878064824006098994),(967,837771247731761298),(968,118209916428351),(969,846779546430840979),(970,819750799961473087),(971,118208238706841),(972,10551947470165694996502),(973,1753234),(974,279807093823638639888784769041),(975,3514721),(977,3383643),(978,102816283861146),(979,127006881423459),(980,3416379),(982,86871888756769),(983,954875284611940498),(984,127008023134415),(985,837748699420696607),(986,8486470663288825381058),(987,3416445),(988,3468267135425726201894),(989,120409073901718),(991,102815008776282),(992,14430003350),(993,1062978718233223343),(994,190221619118106),(995,118209782218911),(996,30226503153612749036208134),(997,986406526632845459),(998,127005875372207),(999,3383631),(1000,127008023118031),(1001,68916704772863042170486978),(1002,14698143901),(1003,15503745190),(1004,1612350795918393382),(1005,11678138414),(1006,120410952876179),(1007,1094498968963571890),(1008,8633787858466026315806),(1010,73450582456316567458594962),(1012,118207903088787),(1015,842274297670213779),(1016,3481969),(1017,3383659),(1018,101166882226237),(1019,101717040799896),(1020,13577591859452069085264),(1021,102816753819802),(1022,13020553362),(1023,968361341596418201),(1024,8486484158686758821927),(1025,101716369547318),(1026,601692659760069931654302892058),(1027,30225949692721201531666438),(1028,29922832695026112912244742),(1029,121510196510876),(1030,981902926938300506),(1031,118208171557011),(1032,10671570967),(1033,13208332681418425950255),(1034,208914994790429),(1035,118208238706835),(1036,129205167063215),(1037,1657386792259026961),(1038,981883686357368922),(1039,986406529451647123),(1040,6641625096038660710431),(1041,126456052441258),(1042,990912328639144083),(1043,14429708439),(1045,1040455773166624934),(1046,86871888822305),(1048,113260167405646),(1049,14698438810),(1050,1058466323049865370),(1051,1711429987989159996),(1052,1094495120404332698),(1053,1657386792460615728),(1054,127008023109834),(1055,1612398074918617126),(1057,1914089222441615402),(1058,4280153590688689668156),(1059,1695939),(1060,16616688732438838669006218255830958086),(1061,842274297200484497),(1062,8523413693780991590574),(1063,12987435652983955357728),(1064,86871620321313),(1065,4169455089305115754530),(1066,11437499272096421175334),(1067,1094498968963555482),(1068,819750799357165599),(1069,120410617782426),(1071,1657386792460812367),(1072,127558852821031),(1073,50033282596926),(1074,14429634643),(1075,127007620407462),(1076,1630365194696540234),(1079,118211594150041),(1080,27918057534),(1081,14020579451587936239676),(1082,63228093120572),(1083,846777896626552977),(1084,133604757151925),(1085,1657386792527921231),(1086,8707921672960638042284),(1087,127005338452137),(1088,522476936711864382),(1089,13873608931871713525801),(1090,226507180834876),(1091,16443318452),(1092,113813010128967),(1093,28454928446),(1094,10671538321),(1095,15975159621249294188566),(1096,133605831114962),(1097,8486331036855090659496),(1098,1666456664482406450),(1099,601710194387062244390360170690),(1100,8929066404872709161106),(1101,101166680875153),(1102,8929075406574271570034),(1103,981888633891168346),(1104,6369280803736156874078513518837819),(1105,1657421977235554384),(1107,14429085719),(1108,8634067138824441004186),(1109,1094477526137757862),(1110,6863008549519725232191),(1111,968380584862081202),(1112,8560329705972183711912),(1113,990912328638898323),(1114,8929070911221921120426),(1115,2028392006581302911773276692037642),(1116,8966144542254990459048),(1117,12214255646),(1119,208914457895004),(1120,47524322875161557932398246693529968662),(1121,125908511481958),(1123,1094476426558980268),(1124,129207314809039),(1125,1044962122311327951),(1126,208914927550524),(1127,127008023109782),(1128,133605092679827),(1129,100059182276625),(1130,1058448728716075162),(1131,120960977551507),(1132,11745411217),(1133,100065961238582),(1134,133048558034961),(1135,1044962122311000233),(1136,4169455110746532118562),(1137,1094478076094881962),(1138,1040418382992457758),(1139,1094478076094660755),(1140,851280396406726710),(1141,1040428282691272873),(1142,1053929181807484958),(1143,103366643761299),(1144,1585329197416046624),(1145,69823878766432928203858114),(1146,8117414155484147122321),(1147,13060772240176380764199),(1148,1058470169796755610),(1149,206715904393272),(1150,118211393167510),(1152,13651113095330943262770),(1153,113259362254895),(1154,113260302041135),(1155,1058472918575866025),(1157,7600896314770914394139),(1158,837756402579406875),(1159,1089968428347703312),(1160,986391134678106271),(1161,986376289995923603),(1162,106664440488082),(1163,8412526042313250930856),(1164,93695994050526330485137430),(1165,100066296791103),(1166,837768498281513018),(1167,7933045807683017572498),(1168,56523923687580202316316702),(1169,810742502202261534),(1170,133605830893746),(1171,4280162592940007850034),(1173,1094503917638443174),(1174,98967590600856),(1176,13208386729564038815782),(1178,282281160255261575416230772770),(1179,968361891486474387),(1180,968376185204760634),(1181,1053962723422486682),(1182,8486321992267675230262),(1183,63145794013753893031224334265092612130),(1184,14631010397),(1185,133054732345422),(1186,11812593703),(1187,1657386792527913008),(1188,905307647808536721),(1189,1896078671618916402),(1191,8043492043707663343646),(1192,104576031423286146071388186),(1193,13355929156955920621615),(1194,119857371389982),(1195,1053941280395296874),(1196,106664977424530),(1197,1089997561312190569),(1198,1053968764226060393),(1199,1026919682832433320),(1200,125356406612143),(1201,1035926881885814886),(1204,1089970077414260853),(1206,13355924648408021327914),(1207,8412566580757278351528),(1208,846779546229465235),(1210,968375087236792473),(1214,8375655076012326510764),(1215,16242221173),(1216,124806650757288),(1217,8412557571359201657000),(1219,16241303664),(1220,819742004069523484),(1221,1094473677444317352),(1223,1693417239149862968),(1224,8486430115490425069607),(1225,8486484121854260568154),(1226,102266795712559),(1227,8633913996085943459883),(1228,119857237606493),(1229,6862891406993494630427),(1231,896335087443214807461178212459),(1232,28454928443),(1233,118211594436787),(1234,129205167055017),(1236,129207784399023),(1238,777516413555760094553181634604),(1239,968380583989420183),(1241,539805937133561809179447034001),(1242,10603716655),(1243,13355951674954057474095),(1244,56826413437437686773571754),(1245,1990851),(1246,927841589534507071),(1247,118211594313875),(1248,14429872275),(1250,3383358),(1254,222657816272962),(1256,109415461452999943349174379),(1259,222109000056931),(1261,10847144907794660253719),(1263,15089887043596923011106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc10984ff0a8d 0x2405f81770512 0x2da10dc09f136a 0xef40cd83550766) (w 0x86c0e8809904f6 0x26d404f82890306 0x1274042818c8307 0xbfc2a589690e2e)) (q (w 0x4ec14487ef041e 0x1c5a0c6c227042a 0x152c4b489571202 0x854425889b05fe) (w 0xb14175419b844e 0x5dc0cd817d031a 0xa243f78893044e 0x21400e41778276))) (q (q (w 0x4ec0bb82110426 0x21c42da85a30306 0x27c0ee82890e92 0x2fc0f189b50012) (w 0x5de1628876803b 0x59c2f381550451 0x84c0fd87490b2e 0x49414489b50f5a)) (q (w 0x2404f801d03ba 0x212c2cb88a282cf 0x18ac20587490892 0x89c4c187010e2e) (w 0x4840bb89b51126 0x21120bbc1e30012 0x18bc25e86310562 0x8440aa821305d6)))) (q (q (q (w 0x7740b380bf02ee 0xa2400e81210246 0x7600489b5013e 0x242f882890209) (w 0xe243184009803a 0x20dc388401d8b9e 0x2fe16885fa813f 0x2404a80a10011)) (q (w 0x252050c2e7012b 0x28400487c7009e 0x26ec0a888b88013 0x1e4a04ac577050e) (w 0x4a406d40a18592 0x416168829a81b7 0xdb2094c2d10539 0x1bc4b841558802))) (q (q (w 0x5de1fd832a82cf 0x11f20bec13f116d 0xb441504183884e 0x7e091801e831b) (w 0x14e20cdc1411091 0xb4445041d185a2 0x86e16d836083bb 0x1e5a113c3fb04f1)) (q (w 0x134c3ca423f8262 0x9d6168891884a7 0x254213cc2d706a5 0xfec288427b8802) (w 0x26e04d814684fb 0x22a2115c22b0e4d 0x24ec1d583af060e 0x178410087108537))))) (q (q (q (q (w 0xb0c2d742018e1a 0xb2c175429d858a 0x1e1c21189348543 0xb2623889b70f12) (w 0x13c216fc1df06b5 0x2332183c4710822 0x112440d432b8562 0x4c29d42298452)) (q (w 0xdc37b4013886e 0x130c22489628663 0x122a1a9c70112d2 0x1ce42618491073e) (w 0xeea1aac4490e6e 0x67421e43618412 0x676465882b119e 0x70a1b6c0370ca5))) (q (q (w 0x24346438b82c6 0x8ce119852c8723 0xb9c1c880090fb6 0x1bf417f874485cf) (w 0xa2404289750426 0x2434985f70132 0xbaa042c19105ce 0xc3c2b140998422)) (q (w 0x214004868485cf 0x258c1838352810b 0x6dc2d7870112ae 0xb7440c89b9034e) (w 0x9fc14282e5050e 0xb0c162898a850b 0x1db4455817902de 0x231a0b7c9bb046a)))) (q (q (q (w 0x8d40b782dd063a 0xbd4119895882df 0x5bc14241798322 0x9da0b7c08502f2) (w 0x26e20bcc17f03ca 0xb9416e897d036e 0x5fc3eb850502f2 0x25620b7c08502de)) (q (w 0x5e60c882f51382 0x22ba0bfc30f077d 0x5e60bc819105ea 0x112447d404f809e) (w 0x182c30785a90c22 0x51c1ad41e58e92 0x5bc05f81e48467 0x2fe0bc828904fe))) (q (q (w 0x234405f809502f1 0x2143e6804f017e 0x214a027c17905ca 0x214a042c6770dbe) (w 0x19d446b4095849a 0xe040aa40bf8682 0x5e642387fc82df 0x79607380dd0aa1)) (q (w 0x8d603d81350161 0x3fa13bc3bd0321 0x1741ca4135826a 0x1cc03a84a8850b) (w 0xa262e583f2850f 0x19d2172c38f0b11 0xbfe2e588910c2e 0xcfa042c4710109)))))) (q (q (q (q (q (w 0x5441194307813a 0x5140a784508467 0x8ca1a9c14b063b 0xbd447942338296) (w 0x39c2a643918e62 0x1ed420c849a873f 0xece3e582328757 0x1c3a035c06b0105)) (q (w 0x3441e44083813e 0xa5441b409f822a 0x15a42da845d04f6 0x26842e487490b1a) (w 0xfee08a847105a2 0xff638884890ca1 0x45416886711009 0xc0c18283f28803))) (q (q (w 0xc1618383aa8607 0x225c20c83650511 0x2241ca809e8513 0x21c43b986eb0aca) (w 0xeae08a80d105a2 0x10021fdc33507f5 0x1992200c2bb018e 0x27043c74407860e)) (q (w 0x4942ee820d05d6 0xa4435183ab0242 0x254c34282370dde 0xe3c25184a7081e) (w 0x12ac2038643013e 0x1bd443988810562 0x1594148849509f2 0xb4443887b70b16)))) (q (q (q (w 0x21bc3074237822a 0xb441fd855f071e 0xeac11f860c8757 0xfee1fd83fc8757) (w 0x147c0c680430365 0xae41ca854f00c6 0x27c1138337065e 0x1c6432780d10806)) (q (w 0x8dc17883ab07f6 0x135443884ef0aca 0xf7408a82d1092a 0x24425d859a80c7) (w 0x1c3c11bc1150702 0xf7403186ed0e22 0x5c43ec406385a2 0xf2405e84d885e3))) (q (q (w 0x21c42b287b5071e 0xbc2197c11505a2 0x18d431d87c90622 0x1944324864d0c86) (w 0xf241e380d3065e 0x13c3da838f013e 0x159418183f507ba 0xa242e2858510e2)) (q (w 0xbc608a82d100c6 0x214c267824d0985 0x105c21b818b0d2e 0x21ec248850b0a12) (w 0x16a42c2837f0702 0x1d242e287b70b2e 0xb4424a83dd10e2 0x19ac38486d308a6))))) (q (q (q (q (w 0xa2438684490dda 0x454178871100c6 0x217c18787a680c7 0x1fcc3f8815508b2) (w 0xe042da85bb0f9e 0x62e19a883708e2 0x1942113c7a9044d 0x1de43fe42f191da)) (q (w 0x56421688b0865f 0x1bc25443378856 0x190a1cac3bd0936 0x26ec03143ab8e76) (w 0x179c0b685d680c7 0xfee4df891e8793 0x217a1fec1150e99 0x1fcc2cb85b5117e))) (q (q (w 0x3840a5440388e2 0x3840a382a6880f 0x197a213c6910f06 0x103c2e58891074a) (w 0x1b1c19a840310d2 0x100e1ee86b90d8a 0x100c213c2c7084d 0x1af2201c3f500c6)) (q (w 0xfd40318403084e 0x10e614682128807 0xcba21ec0430d1d 0x149c1034451825a) (w 0x12440b482fd08f6 0x165c2c2837f0916 0x170c3a485c5024a 0x1a74228863d008e)))) (q (q (q (w 0xe040f186b50d7e 0x13c08a86c70892 0xa2417f86c3081e 0x1b0420183f50606) (w 0xbfe08a80630d72 0x1a141d783050ccd 0x7f40eb4305822a 0xe043b1835506ff)) (q (w 0xc141f983490d8e 0x17142cb85a90b0a 0x2434e89950e92 0x1a1418182890d86) (w 0x1ae435f86b505fe 0x45420180630cba 0xd941ac87c28013 0xc161d787b485ff))) (q (q (w 0x261fa84270011 0xd66393816d0d61 0xc141f982ff0879 0x6e418182890c8e) (w 0x1af4376840307ea 0x1d2a004c00900c6 0x253c3274063822a 0x264dd80088513)) (q (w 0x41608285371199 0xf2a089c1150225 0x4541e342ff822a 0xd9608a840c860b) (w 0x14d21e3c1150799 0x45426a43cb822a 0xfce08a85c4879b 0x17221fac11510e1))))))) (q (q (q (q (q (q (w 0x4544454403822a 0x5ce08a8172881b 0x19820c6c1150319 0x4542494427822a) (w 0x16608a8058887b 0x166a1aec11506b9 0x4541924451822a 0x111608a8444864b)) (q (w 0x2682235c1151101 0x4540f7447d822a 0x7ce08a81f283df 0x16c219ec1150679) (w 0x4540f0447f822a 0xade08a82b683c3 0x7a2244c1150f71 0x45437541e9822a))) (q (q (w 0x74608a81d08927 0xc82259c115109d 0x4540484321822a 0x5608a80148123) (w 0xe0a269c1151181 0x4540274383822a 0x135608a8762809f 0x100a08ac1150ee5)) (q (w 0x10c02c44f18ad2 0x1b34021864089e7 0x44c3cc899a89ff 0xcc619885ea8a0b) (w 0x132287c1bd01dd 0xf7c1b24511815e 0x23c2a5451f86fa 0x4843bb854a811f)))) (q (q (q (w 0x226c10885ae8a4f 0x2a4055807f009a 0xa3414585ae8a5b 0x14de036854a8a6b) (w 0x3f42d780170175 0xb429a82eb0596 0x1243ad85ae8a73 0xb429a85390422)) (q (w 0xc642d745398c66 0x14b407f82cd0596 0x17b429b86330a72 0x194c09281230c22) (w 0x1c1a18cc1210a4e 0x1541af830d0f16 0x40c07f83b7015e 0x83c01682cd1136))) (q (q (w 0x2e202ac6e90e46 0x14d403f85af002e 0x5c44e40b980aa 0x14d405c80b101fe) (w 0x2642d740b980aa 0x14d403f80fd0133 0x12415085ae8a4f 0x2e429380b1002e)) (q (w 0x17b431980550a6a 0x46432981250246 0x2d202ac3190242 0x1fc04c40b18a6a) (w 0x26629a80b101f6 0x41c1d683bd0e0d 0xb4166889b0a22 0x17b43198099041e))))) (q (q (q (q (w 0xc6409081250246 0x474329405580aa 0x184418c812100aa 0x23e047811c80ab) (w 0x63204cc7b707e9 0x96445a40b1835a 0x3ee10f82728173 0x1a12cc2f50da1)) (q (w 0x141435e42a1800a 0xf9c2004015802a 0x10063c683f48633 0x141609f814308bd) (w 0xaaa288c8430819 0x6dc1a14527858e 0x14b62c6840c8687 0x14d623889c51109))) (q (q (w 0x8f229bc3e111e1 0xe241b2453980ee 0x15d62ae84028abf 0xa9a288c3350a21) (w 0x1d41d445778382 0xff21d4c3af079e 0x49c34e43af87c2 0xd2c19c43cf85a2)) (q (w 0xd2e1f683fc8673 0x117a2c8c4ad08d5 0x344363452d8a5a 0xb8c093459b8e22) (w 0x16c6154859d809e 0x6322ddc88f0799 0x116436f45bd843e 0x1c1a2e2c2ef05e6)))) (q (q (q (w 0x8122e4c087119e 0xdb437c42d985b2 0x173e07080fe86db 0x17761ec880b07b5) (w 0x19422efc38108fd 0x1786327864310be 0x20da2f2c95507f9 0x6f423440998132)) (q (w 0x185e19688688c13 0xcba31cc0e90cbd 0x14ac08f432f908e 0x192e09885fa8a57) (w 0x195610282d1065e 0x211c3fe809d0321 0x39c3fe4661840a 0x8144238661023e))) (q (q (w 0x4c430046558caa 0x81432a8265137a 0x99412985f68cab 0x80a32ac65505ae) (w 0x81632a8205009e 0x42432ac04f008d 0x1d7c1bc4205840a 0x1d941bb4661861a)) (q (w 0x84414682ea8ce3 0xb5c3b546858276 0x1a3e17a87b48d1b 0x134a348c79d0409) (w 0xb4408a42db85b6 0x62e1f0818a822b 0x1d82269c25f094d 0x12644b646958572)))))) (q (q (q (q (q (w 0x4ec00d4499878e 0x23aa05bc0b7016a 0x12a20d0c8df0342 0x179211cc3a50472) (w 0x1d042614047808e 0x19322f2c3f30b56 0x1e7c20146d1931e 0x24c11a46d38966)) (q (w 0x3c60788100846b 0x1244246838109f1 0x25604a8224891b 0x12a236cc3810d8d) (w 0xf5c1e8806d0296 0x1a1236fc3a1077a 0x1bae2f886e98c7e 0xa3a37ec2c71059))) (q (q (w 0x151402782eb0142 0x83437e86eb0242 0xa2c49046eb905a 0xb1449146fd85d6) (w 0x83437486fd0586 0x173a374c1210dd6 0x1bc12045cf80f6 0x13c6278827a8dd7)) (q (w 0x1a9a37ec1ad03a1 0x4c21a46fb8df6 0x1bfe1cc83bc8027 0xe6418089a30761) (w 0x1b1420886c28603 0x1c0649e86ae8763 0x238a391c78311a9 0x11e40eb47378586)))) (q (q (q (w 0x21d42c884c3039e 0x75e4e285a9095a 0xe761ce83f11165 0x1cb2368c4ad0da1) (w 0x107a0dfc729037e 0x1b441a473b8a66 0x42c17f474180e2 0x1d2e15888748e93)) (q (w 0x22423a6c3770c45 0xa1e14383a710ae 0x18923a9c3a50c49 0x8c425184b90602) (w 0x1d32118c7530952 0x1542180c37b0702 0x235c4a042318462 0x274400e44a387ba))) (q (q (w 0x22fc228401d86f6 0x18740d68619003a 0x128c41b82b111de 0x16344e285b508e2) (w 0xcb42a881a7081a 0x10342c6886908b6 0x1fe200ec40f08e2 0x186418089c50b2e)) (q (w 0x10dc187816302da 0x103c1f985850ac6 0x18b4224804f0c36 0x188c00e862f0832) (w 0x277c4c7401d8462 0x5a42a7869708f6 0x16a42c284550916 0x11244e283f30b2e))))) (q (q (q (q (w 0x185431484190c5a 0x186c118840f0c3e 0xc0600e8381009e 0x21a4196875d0c49) (w 0x8dc2c683dd1282 0x74180862f081a 0x262200ec231081e 0x187402781270262)) (q (w 0x1dec2a8423185a2 0x1874027859d1312 0x76318801d05a2 0x11aa180c0930aa1) (w 0x184c2e181d70906 0x45c30d84bd1282 0x189c318804f0462 0x18a42a883a300ea))) (q (q (w 0x74319861f0c2a 0x64418082770602 0xe3c20041d78bde 0x16a412381ec8947) (w 0x21d42c884010b2e 0xc041de838f138a 0x18c420584090322 0x187c30a85ef097a)) (q (w 0x760eb801d0c66 0x7600e82310bdd 0x275a0ebc2df08d1 0x7b60d6868d08ca) (w 0x7b40fe81ff090d 0x114432841ed936e 0x91e22584d28463 0x45e05e8097022d)))) (q (q (q (w 0xb7e18d88c30cc1 0xc0616582cd0005 0xf3e09385c7079d 0x81409980390ba9) (w 0x17dc02783cf0caa 0x60401cc04f04a6 0x192c11f891a8303 0xb44129c655009e)) (q (w 0xefa0c0c1910302 0x156435d830f104e 0x11c410283350caa 0xf3e16881810d8a) (w 0x192c1754465888e 0x1124361818b0562 0x1b141028655079e 0x6120c5c2d10302))) (q (q (w 0x82c02781f9087e 0x1ccc434830f081e 0x69c2cb87cf0fe6 0x17641c286911076) (w 0x11940c581fb041a 0x1b1419a803908e2 0x1b1c10282d10302 0x1e440c8418b85a2)) (q (w 0x5f20c5c18b0caa 0x18406b8193057a 0x123c268800f0046 0xc1428285c508ba) (w 0x1fc43db815504f6 0x15c43e787a30fe6 0x424168856f0ae6 0x25040c0803903c6)))))))) (q (q (q (q (q (q (q (w 0x4cc27d83c3025a 0x13c0c5812706ce 0x81419a84250caa 0x11c431040d788e2) (w 0xf0c09689410242 0x13c0c58127040a 0x18341b280d70caa 0x250409881210302)) (q (w 0x4cc27d83c3025a 0x62c093820506ce 0x183a06bc655009e 0x13c0c581270262) (w 0x46a0bec0d70caa 0x161c28341818266 0x116c22c813f0056 0x14a42848517082a))) (q (q (w 0x109422482070a4a 0x16343db81cb0326 0x10341fa847f08a2 0x24dc2a5402b88e2) (w 0xa74477814a8317 0x26a420e81bd120e 0xb442d886c8840f 0x22641b7829a84f7)) (q (w 0x1a6c103893b00ee 0x1c4c02786b305ae 0xd9c13d865501ae 0x35e16886c9040a) (w 0xb64075817d0e25 0x1b2406b804f0d66 0xf2a06bc72f05a2 0x1dc13b427b84fe)))) (q (q (q (w 0x152c182c06f0537 0x140c06b83cc870b 0xb7417081a4879f 0x1d413b41a5853a) (w 0x61c0d282a90a96 0x21c37c88cf089e 0x15408980430e0e 0x1a6c06b80350bda)) (q (w 0x1d61e78385009e 0xd42f680170065 0xb1414e82e305c2 0x1d405e87a50552) (w 0x23a03ac3850d36 0x184403a86530262 0x23e07287a480eb 0x5b4397853b0fb1))) (q (q (w 0x161400585c90e52 0x1541f984270926 0x13c35980d70e42 0x194c34d80d10df2) (w 0x61e38980750d92 0x61c383823f0c21 0x62e096818a830f 0xf8c1ae8369056d)) (q (w 0x1c1c02a818b0c66 0x1a6c02181868317 0xa761c0872e834b 0x61c0d2818b0ca5) (w 0x1d4364869b0e26 0xfb402b8632830f 0x1541fe8611030e 0x1a6c29e829d01ae))))) (q (q (q (q (w 0x62e489854a80af 0x194c38380df0ffd 0xe241a580350c66 0xc6c39d40df81ae) (w 0x66a0d2c707033a 0x7fc0f0803b007e 0x1cb40df81ad03fa 0x194c0d2841d062e)) (q (w 0x37c2f6813b0316 0x1acc39086e70cfe 0x15c37c8055009e 0x1b2423e87f1030e) (w 0x184403a869b0e5e 0x109c02e83c680af 0x17620185690196 0xd2a03ac0db0a95))) (q (q (w 0x237448740db8702 0xdb401540df80ae 0x184429a88cb00ea 0x111c4ad84bb0e0e) (w 0x1cb41a584510c66 0x35c02b81e3083e 0xad4364402b80aa 0x13340e58819029a)) (q (w 0x1c8433f8193090a 0x85c470407580ae 0x81c35986c9135a 0x123c264847b009e) (w 0x15c0f186e70cfe 0xfd43d489c50b2e 0x1d20c3c45301ae 0x27142da81870976)))) (q (q (q (w 0x1b9c4e6851d0056 0x1c8402a80d707fa 0x1b2410b89ac80eb 0x78c02782070d66) (w 0xfd43d4845300ae 0x220c273418781ae 0x13240e684c5030e 0x147403a848b0922)) (q (w 0x1b9c33f89cd0b32 0x165c1f985ab0e42 0x15406b83fd138a 0x2382015c72f0056) (w 0x16bc248848f0486 0x19fc104820b0e5e 0x165c0fd80570dce 0xae06b802b138a))) (q (q (w 0x156015829d0df1 0x1f64394831b0e0d 0xddc0b1830f0e5e 0xfcc2c2805703ee) (w 0xac06f837b01ae 0xe840ee402b80aa 0x15e15d887480ab 0x55203ac4ad0a69)) (q (w 0xf7c28540d78aea 0x55649b85f481bf 0x7820c3c7650fa5 0x20d4298418b835a) (w 0x6961d085f501c6 0x87c10b821d03d9 0x10340c585230b1a 0x1f7c01541bf879a)))))) (q (q (q (q (q (w 0x208414782ea839b 0x17d20eec04f0242 0x7b613088f501c6 0x12dc1d08637123d) (w 0x55402781ed040f 0xb2c10341ed8242 0x4840aa804f03da 0x2440d2860c83db)) (q (w 0x12d4175820d0bee 0xfbc12f860f0f0a 0x246c25581ed07ba 0x4840aa85f1009e) (w 0x129c03780a2834b 0x13c051c3a1077a 0x1bac3ee824083db 0x98c043827a840f))) (q (q (w 0x1f61d1807d077a 0x81c03e84a3123d 0x17e401585fb043e 0x85425183fa80fb) (w 0x12b403e80e50552 0x55448d81ed0056 0x238445f407d809e 0x16a425684c30812)) (q (w 0x1f20f6c9c50b6a 0x110203ec121034a 0x17942d28219112a 0xac25683f303da) (w 0x9fc0cc81a30146 0x1f40ee821105d6 0x17e42fe85f30c1e 0x5542f8804f1236)))) (q (q (q (w 0x91a03ec1a50242 0xe8402a84a7137e 0x2f42c140558562 0x87c1908875093e) (w 0x169402a802b095a 0x17ec1e683f309de 0x69403e82b1058e 0x484027891b0bf2)) (q (w 0x1543ea885080ab 0x20b43e585f480ab 0x17d202ac12100aa 0x1f6090882d102e) (w 0x5b41bc830f0fb1 0xbfc196883d0c16 0xfcc20185850ad2 0x484027891b0bf2))) (q (q (w 0x180402a860501a2 0x55430785f10a42 0xaa051c12100fa 0x34419081a5844e) (w 0x67e0cf85f683bb 0xac0cf88791259 0xbac13f87f703da 0xe3c0ee82b1056a)) (q (w 0x83430783e100c6 0x3442fe85f30bee 0x18141fa81550be2 0x246c2fc807d00aa) (w 0x28a0cfc121009e 0x154302819f07c2 0xbec17b841a8147 0x776254802a833f))))) (q (q (q (q (w 0x1de49d80771221 0xaa103c5b70055 0xcd43a44209867e 0x8764ae872a842f) (w 0x89e1f2847908d5 0x16f410f81eb0b75 0x125445a424185ae 0x97e1d0802a848f)) (q (w 0xaa117c22f0055 0x129c0154261894a 0x9ee20c802a84c7 0x107a14ec7830055) (w 0x125411e42b7892a 0xcfe1cc802a847b 0xaa1aec39b0055 0xe94015436d874e))) (q (q (w 0xe6641c802a870b 0xaa1cdc4950839 0x172c01543a19122 0xe9e398802a874b) (w 0xaa1e3c5db0055 0x95c01543cf8fca 0xf8e24a889884af 0xeb21f2c6790055)) (q (w 0x239c01543ad892a 0x1066492802a8813 0xaa20ec4630055 0x12544bf42e985d2) (w 0x110624a8986883f 0xaa223c49512d1 0x126c015444f9376 0x118e2cf802a88a3)))) (q (q (q (w 0xaa115c4950455 0xe5401540098012 0xe461c8802a872b 0xaa183c3070055) (w 0x12544a143198632 0x2e624a80b888cb 0xaa23cc92b0055 0x1b7c015447d8cd2)) (q (w 0x8e611c802a890b 0xaa243c7370055 0x1bfc01544918e46 0x125624a85388937) (w 0x1262015c2870055 0x52c4d44287866a 0xe6c248449981ce 0x67c1a18981120e))) (q (q (w 0x26a40de8499092e 0x10240a382aa833f 0x14aa155c44f05c6 0x1dc1f142e3908e) (w 0x1de0cf804f06de 0x1b4c08f817d1019 0x48417180771282 0x46c1558131025a)) (q (w 0x5f41f384f080ef 0x1efc0f280bd0557 0x5e4332819f0ada 0x4a203bc07701ce) (w 0x31c1f382bb03e6 0x4a610f83ca818f 0x67e20684110aa9 0x7ce10286f30dea))))))) (q (q (q (q (q (q (w 0x1634288899308b5 0xc9436142e3881a 0x1124498436f8d8a 0x18bc091864e87cf) (w 0x113e10f80b08813 0x18ea02bc3ed00ad 0x80e30d82030246 0x15e222dc1210175)) (q (w 0x14c22dc45b00fe 0xbaa248c2030242 0x2ec101812101fa 0x132025c04b0242) (w 0x484248804b08b6 0xb4401404b8406 0x13205dc04b0406 0x12c090828b0af2))) (q (q (w 0x23a4101404b8176 0x3fa05dc04b002e 0x2a4175804911b6 0x80c05d8121015a) (w 0xef435240a98096 0x80c07f80a9075a 0x1e3a056c1210176 0xe94131840700e6)) (q (w 0x1441af830d076a 0x1a843558803041e 0xea405b82030242 0x146090820301fe) (w 0x126c18687650ba5 0x5c05680510012 0x1aac10183f10176 0x2a4350804b0032)))) (q (q (q (w 0xb440180b48033 0x2a410181210032 0x2bc2bc82ea8033 0x146101812100fe) (w 0xb4024880305d5 0x2ec0288019020e 0x6610181210096 0x17e400c88d30bad)) (q (w 0x12613d89a88033 0xc82025c4c507f9 0x92c2704051817a 0x1ce136827100b6) (w 0x2a613789db04d9 0x902056c125000d 0x23dc24e40b78216 0x2de08780b68177))) (q (q (w 0xf3c0e6806f08c5 0x118a07ec3e500df 0x24c2fc410780da 0x64423180fd0296) (w 0x954034823c81fb 0xbaa085c2a90202 0x67a05cc04f0172 0x10ac29f410f88e2)) (q (w 0x8ec2d041cd885e 0x5ba101c15f08fa 0x230c21f86f1061e 0x5be216842b0e2e) (w 0x8ee2a789df06a9 0x72c28c85430581 0x248c4a383330182 0x1dc0b7886300c6))))) (q (q (q (q (w 0x12c42d083c7071e 0xf840488099063e 0xc2c218842b0e16 0x165c14886d70842) (w 0x10342ad89c50b6a 0x57c0ae815908e2 0xc7c17485008183 0x5740ac84310856)) (q (w 0x5be4e285b502be 0xfb431582c7133d 0xfd42c5816f07ba 0xdfc136416f88e2) (w 0x5b44a3821508aa 0xc7c4b1847d0892 0x3041f080591162 0x10ac238816f0e16))) (q (q (w 0x1b5c337842d0842 0x5740ac804f0d56 0x27142da859702be 0x201a060c3cd08c2) (w 0x218c3e280610042 0x1b5c33784210e16 0x1bc41c0823a80c3 0x1f640078061039a)) (q (w 0x11240b681fd08aa 0x69c19689630d1a 0x11a42338059066e 0x1594060871b0c12) (w 0x165c2d485230b0a 0x27141e683f307ea 0x19bc21784210856 0x56402786ab0dae)))) (q (q (q (w 0x18638f815f02ba 0x182407583450bb9 0xd9c349870b025a 0x160416b817d024e) (w 0x10bc184842b040a 0x5740ac804f0d56 0x1272030c06102be 0x87c4618411088e)) (q (w 0x169436086ab0406 0x57403088ad07e6 0x3060ac815f009e 0x5640af815d0a01) (w 0x1e1c34a8314824f 0x19bc210841f046e 0x177c0c985b50dae 0x304378887b115a))) (q (q (w 0x1b0421e8597024e 0x11c402780610406 0x1c7c0af815d02b2 0x130c14180948183) (w 0x11242c885a90b6a 0x1b5c33788c3087a 0x22b4360871f0d56 0x13c0308203083e)) (q (w 0x1c6c33e870b07c2 0x56421583090182 0x574280815f02ba 0x21ea04ac15902be) (w 0x19bc14084c110a6 0x16a444186ab0dae 0x107c360843d0b2e 0xe0402780610406)))))) (q (q (q (q (q (w 0x25638f80950de2 0x263c42a88610e2d 0xf342d48461012a 0x22b4101841f087a) (w 0x57c38f80610d82 0x10b40ae81590856 0x8c2030c04f0d56 0x193c2e886510712)) (q (w 0x13c03880a6812b 0x3060568544814f 0x49e03882f90465 0x17a20acc759014d) (w 0xfcc2c2803507ce 0x131c39f885902da 0x51c0fc415d80b2 0x1c41b3820502ba))) (q (q (w 0xadc3a1882b05f2 0x29c12f804f024e 0xbe41cb83b90ce2 0x18f20aec061014e) (w 0x117c10f81a707c6 0x1f842d2858b0942 0x193c32683f307ea 0x1d0c415815d0c76)) (q (w 0xadc0ac832d07a6 0xe3c1b3820504be 0x49c053804f00e2 0x5764aa809082b3) (w 0xb7a0afc3b906ad 0xddc219874310ce 0x252a0b7c2f90772 0x197c20883f3043e)))) (q (q (q (w 0x57a0bec56d0a8e 0x29e0538159024e 0x49e41d83f702ed 0x5e432d85a702f9) (w 0xe5c1e9816f07a2 0xbe41b3820504be 0x1c60278071071e 0x8140acc8631019)) (q (w 0x1c4196838f06ce 0x562038c191014e 0x8140c880710682 0xcb4053838f06ce) (w 0xee40c8407186f2 0xe24093407180e2 0x15b40b68324814f 0x1eca093c65b0a8e))) (q (q (w 0x640b68273043e 0x100c276873f05b6 0x3ea0acc3f309d2 0x193431d863d02da) (w 0x3ee1f984e902b2 0xa0acc0610619 0x1841f8400380c2 0x5be03085c082bf)) (q (w 0x25820bcc061122d 0x1844b7417d80c2 0x72e03085488327 0x257a0e6c0610721) (w 0x1843b8420380c2 0x8ee03087648463 0x10120b0c06102c1 0x184180424180c2))))) (q (q (q (q (w 0x956030839c8497 0x3e2030c061030d 0x30c19e84d70566 0x5ac227821f018a) (w 0x1c446740c382ca 0x38c08040c58f62 0x1dc36740f982be 0xbb4409416585b2)) (q (w 0x31436d416b85e6 0xb5c1f9858502d6 0x1cd20b5c6870d9e 0xb5c17782ed0aea) (w 0x1a1c0b586cb0dc6 0x61e13d884c82d7 0xbb41f985850ac5 0x1b8c36d826f85e6))) (q (q (w 0x9ba102c367040a 0x1ad437186db05a2 0x120c3b485c484df 0x10d421d873302c6) (w 0x10342c2855b0b1a 0xbcc17782ed07e6 0x1b2c37186db02d6 0x5aa102c26f040a)) (q (w 0x9bc102816582ca 0xb440b286b482d7 0x31436741658806 0x1cd4365416b82d6) (w 0x1b8c17782ed02d6 0x1ba0b2c1650aba 0x1a7a024c27b0092 0x13ca0b2c165009e)))) (q (q (q (w 0x5ae33285450ffa 0x1952102c3410731 0xb44129803900ee 0x1dc0c840398322) (w 0x94e037819080ef 0x37a137c4ab04c1 0xe443140df82ca 0xe448180588567)) (q (w 0x1c7433d801e8583 0x1b1c10f86310ca2 0x59407480ed01c6 0x1c1200fc04f0d62) (w 0x194200fc01f020e 0x183a083c6310246 0x1c1423182d18126 0xb6602786b085af))) (q (q (w 0x1c1216dc9c10e09 0x62c32842df8746 0x594363871d0cf6 0xbb600f84d885d3) (w 0x18c4061881104e5 0x1ac410f82e905da 0x1641f984e9009e 0x1cac16b871d0cf6)) (q (w 0x1b1c00f82df106a 0x16ea061c1650072 0x47c04381c302c6 0x30c00f82df106a) (w 0xe416b86c7043e 0x1e403d860e823f 0x70e16d82df003e 0xc2174c0390e95))))))))) (q (q (q (q (q (q (q (q (w 0x3fc17581db041a 0xf6c1eb83dd05d2 0xb5c13f860f026e 0x19400f82df0186) (w 0x70c04381290386 0xc601c86c705ae 0x634032c1a71045 0x4a40ce87048253)) (q (w 0x87c1328835056e 0x47c018890d0d8e 0x30c16b801f05be 0xb6c047403185b2) (w 0x216c1fc40c38062 0x7c16f88250186 0xb4438240c38062 0xb6c06183b700f2))) (q (q (w 0xc400f82df104a 0x46a03cc5b90063 0x2740f182c1014a 0x1e448887bb0136) (w 0x1e600f8031000a 0x1e402c88d51275 0x7e01c801f0062 0x7a018c03909e5)) (q (w 0x1caa00fc2db05be 0x24c1de40798822 0x1c141c2860f0137 0x29601c8112813b) (w 0x9b2061c03904e1 0xe413941138072 0x4a601c83ca823f 0xf320e1c0391389)))) (q (q (q (w 0xe41f941db8072 0x9b601c83f484cb 0x1032138c0390805 0x59426e42738072) (w 0x60b280008583 0x1392168c16509c5 0x59428c42d782ca 0xb6e0b2850a85b3)) (q (w 0xbf216fc1650a9d 0x59426b42e982ca 0xbbe0b284da85db 0x214a179c039084d) (w 0xe402c42fd82ca 0xc060b288e080b3 0x6c2124c1650491 0xe419241b182ca))) (q (q (w 0xc2e0b2893e8613 0x6d2186c03907f9 0x5940c141b58072 0xc560b289cc8307) (w 0x21d2192c03908d5 0x5942cc43338072 0xcf601c847e866f 0xa620f0c16503c1)) (q (w 0x5940cd429982ca 0xd1601c84888337 0xfaa13ec03904f9 0x59406c435582ca) (w 0xd7e0b2859281b3 0x124a0f4c03903d1 0x59402f43778072 0x24601c809080bf))))) (q (q (q (q (w 0x18a1bcc03909a9 0xe411b40638072 0x5601c8014846f 0x14b21bfc0390b21) (w 0xe41a543918072 0xe5e0b2858e8697 0x1b4a1ccc0390801 0xe402e439d8072)) (q (w 0x36e01c80da80bb 0x6fe0b28039037d 0x35a113c039044d 0xe40f640d78072) (w 0xe403a41ed82ca 0x5960b2818a80eb 0x252093c039024d 0xe407d40958072))) (q (q (w 0x15e01c805681f7 0x572087c039021d 0xe41d7415d8072 0x26601c80988317) (w 0xb8a0cfc039033d 0xe41b742e38072 0x1ce01c807286df 0x12a054c0390151)) (q (w 0xe40b5404b8072 0x27604e854c8073 0x184a0b5c37b0679 0xf416b433d8696) (w 0xea612f83d6874b 0x30a1d6c23900dd 0xc3c04387d909d6 0x6c21d3c3a708c6)))) (q (q (q (w 0x17fc48a41b18392 0x7b413d84188393 0xb2c175827f04a2 0x1de40fb882d030a) (w 0x90c0ab804f0be6 0x55e0e481210c1e 0x4962f581250ca1 0x1e6a0c2c46103b5)) (q (w 0x18a0e4c14705ea 0xbb406f427b817a 0x32c1e28733001e 0xf841bf42f5807a) (w 0xf414c82da875f 0xede3ba863c876b 0xee649b83e10cd9 0xf1602780b70031))) (q (q (w 0xf1e02787f71135 0x17ec15881a504d9 0x1814108884b05d6 0xde62058378834b) (w 0x61c306816b0fa1 0x182c298860f009e 0x83402c81fb06f2 0x24b4165860f05d6)) (q (w 0x48402a85f1034a 0x61e4168851078e 0x98a0d2c38f00c5 0x17ea1e5c25d04a2) (w 0xf3642880a38146 0xde44c781fd00e5 0x664221860b02da 0x17cc30381890346)))))) (q (q (q (q (q (w 0xe3c13d437984fe 0xa3c1e587fb04f7 0xf34148809d06f2 0x70c0ed85a908c2) (w 0x61c027801900b2 0xde602a860507c2 0x55c13084f706ad 0x664147825d04a2)) (q (w 0x13c1bc820d03ee 0x55e0c3885100aa 0x96c1e5827b0201 0x18c05e89b284a3) (w 0x1ae1c7833f00d6 0xfec347888704c5 0x68c0cc847900d6 0x85c3068251125a))) (q (q (w 0x180400482710ad2 0x13c2f8812102ae 0x61c428882d078e 0x2602a860507c2) (w 0x20b400482c70145 0xf84082400990a2 0xb1c2fd80d1043e 0xb6422b406b8562)) (q (w 0x169423d8219131e 0xebc0f682270b52 0x12b404881c304ca 0x181c13f860f07c2) (w 0x15430280090be6 0x24b40c4804f0032 0xbac428882d078e 0xf1c090892d0422)))) (q (q (q (w 0x17c4004806b10a2 0x6402a8605105a 0x11ec2a040a3809e 0x7b419983af0506) (w 0x3cc2f9860707c2 0x13c00c882d0c1e 0xbac1068059078a 0x17c403588510242)) (q (w 0x1ae0278019105a 0x1ac13f85f303d9 0x15430280090486 0x1f2004c60f0146) (w 0x26090800902aa 0x1274176842909bd 0x4fc10f81a90356 0xbbc2a940559012))) (q (q (w 0xa3411a814e80d7 0x1f60048259002e 0x14c017878b0f5d 0x20405780ab009a) (w 0xb403382eb01e2 0x227c175828b103a 0x484004825907c2 0x162026c3dd00fa)) (q (w 0x58403781f1078a 0x248c4c0891d0396 0x544004828b009e 0x13403e825901c6) (w 0x14a033c12105d6 0x2ac0ac83bf0646 0x23d40178081015e 0x96417580670206))))) (q (q (q (q (w 0xbe1ee81210012 0xe3c10f84470731 0x14c02883d680a7 0xb344c0891d00de) (w 0x13401782b10596 0x1f4027801907ba 0x2604199806e805f 0x13c15882cb059a)) (q (w 0xe62026c02f00fa 0x87c2568129114e 0x644c0806f123a 0xa2c13f807d009e) (w 0x24090804d05d6 0x3e2028c25902a2 0x144049807b1292 0x4840048259009a))) (q (q (w 0xb43f48134809b 0x146049807b0006 0x1641e281a50729 0x15140a5817901a2) (w 0x14433681510cbe 0x2412c82eb0516 0xbc03e8121009e 0x87c0824051809a)) (q (w 0x24744c0841d01a2 0x3dc137822480a7 0x15ac3d184ef0b6a 0x24740688981013e) (w 0x227c225805280cf 0xb2c16682d30496 0xbc02680510562 0xbe03e804f0032)))) (q (q (q (w 0x72c0b780b90831 0x173c0a8404d9302 0xb1c145804d005a 0x2412c802f0426) (w 0xa9a016c07d0242 0x54c107823102de 0xbe016807d04b2 0x1f401780a10005)) (q (w 0x2d2017c02d041e 0xa2c0a9807f0126 0x6405b806e809b 0x1464c0891d009e) (w 0xf140b789810839 0xbc026891d1246 0x1f4090800904b2 0xb41068059041e))) (q (q (w 0x19c1c781dc805f 0x14440e83e1078a 0x92c225891d1302 0xac416382cb05a6) (w 0x8341078059005e 0x13c00c807d005a 0x6540918922805b 0x48c016801c805f)) (q (w 0x2641dd864e809b 0xfb449083b70576 0xe9c32340518c26 0x61408940538632) (w 0x18f40dd82a7042a 0xb54326816d00a6 0x1f615e833280cf 0x20f203fc3ed03da))))))) (q (q (q (q (q (q (w 0x5b420a864d0c2e 0x1e2427380730afe 0x190c15d84610b1a 0x76c13984b10b2e) (w 0x2440e182370132 0x1fc033840905e2 0x19441f6805100b2 0x18d4324827f038a)) (q (w 0xbac02780190c26 0xbc090804d041e 0xbe01680090d0a 0x2394326816d00a5) (w 0xfb403f82bb0132 0x12b4493404d8c6a 0x103c234864e80a3 0x87c32880510132))) (q (q (w 0x112c049846280a3 0x133c12f84ab04c6 0x70c18c85b50c8e 0xfb402880538562) (w 0xb140e981df076e 0xac4004804f0032 0x1460168613005e 0xb4028863f059d)) (q (w 0x48c00e402f805e 0xdfa017c02d005e 0xa0c17e405187da 0x70c2da84d1009a) (w 0x1641f682bb0c6a 0x15c02982eb041a 0x64090863d07da 0xbc1458243009e)))) (q (q (q (w 0xb400e81070012 0x136016801d0246 0x69c16a868d0c99 0x56c11784870aee) (w 0x2ea029c0590586 0x15fc28b81b504ce 0xafc14189df09be 0x12b419981ed063e)) (q (w 0x16d429185a500a6 0xfb40e181db04ca 0x13c00c86490c6a 0x740fd82910486) (w 0xb0c175820d00b2 0xa2c02681070242 0x660168009005e 0xbe13c83ff0939))) (q (q (w 0xb400e81230031 0x1405686408033 0x2404980c0805b 0x16fc004404d8032) (w 0x1fa40604053809a 0x13402982dd0202 0x14e00c87ad0242 0xefa02bc28d0169)) (q (w 0x57c02680b3064e 0xb43d680090242 0x6a016c0530032 0x24090830300ae) (w 0x13401680530032 0x24090804d0166 0x6c03d80c08037 0x6600c87ad0012))))) (q (q (q (q (w 0x6e0a581490839 0x48400487970031 0x6611d83748013 0xb631e86fd0c9d) (w 0x822026c32900b1 0x54c00d40538126 0x4ac11f815480af 0x1ce004819080cf)) (q (w 0x1c0a03dc0710239 0x277c261407f847e 0x122c025833708f6 0x1cc38c8677043a) (w 0x229c031404b8e56 0x24c2b6408185e6 0xb9404cc3bd0123 0x1b1410f826d0b46))) (q (q (w 0x9b204fc04f0d5e 0xcea050c38f0f02 0x73c0c1802911e2 0x132c159808106a2) (w 0x1dbc256818b04fa 0x28410a808f0e1e 0x1cc38c8099071e 0x16d42b7807f0c9e)) (q (w 0x130a04cc09f0386 0x214180809f8506 0xd2c40a83ed06be 0x1cc38c8677095a) (w 0x1f40e185b50b52 0x1abc04c862f07da 0x12c478407d809e 0x142420b80130702)))) (q (q (q (w 0x1cc38c845505b6 0x15bc10e872b0d5e 0x16140e185a90b2e 0x1f4027872504ca) (w 0x1f404884628097 0xbd41da82f280fb 0x9c4186855d07be 0x1c6433b86f50702)) (q (w 0x314042c72b00e6 0x1abc025807d0e1e 0x1c0c03f864f009e 0x1f602082488097) (w 0x76c230838b023d 0x12e025860c80ff 0xbca048c1f700b1 0x3c18440998196))) (q (q (w 0xa41c840a1801a 0x269402c4027804e 0x28e1a180588053 0x162055c1b700b1) (w 0xdac43440ad83b2 0x2ce20d8058815f 0x5d4289803d05dd 0x87c13a811f0506)) (q (w 0x157a05ac1db08c2 0x2de176839701be 0x105c05dc2d70afd 0x32e0fa80588183) (w 0x38e186836905fd 0x147c35f83b50d39 0x38a078c2710f3e 0x3140c840e387c2)))))) (q (q (q (q (q (w 0x3e60a2882a81ef 0x4061be83e906c9 0x40e0d982d10a39 0x104c2be804105a1) (w 0xf741eb838f0942 0x40416f410588a6 0x21540c780a8820f 0x41c28a89df0986)) (q (w 0x87c256869502ca 0x4ae23181908153 0xb5a03ec07d05e5 0x4d603e808b0112) (w 0x7ca0aac3a90321 0x7ec026415785c6 0x15a406880e2809b 0xb941eb40e384e2))) (q (q (w 0xdfc26683dd0526 0x23c20afc0bd095a 0x4aa0b0c38105ea 0x126c030412b810e) (w 0x21c3e085e7021a 0x23c41ee848480c3 0x2061f0808082f3 0x4541bb828500c5)) (q (w 0x103c1d0406387c2 0x60e36c86b8822b 0xc4402e803d05d9 0x35c186833501be) (w 0x1b0c35c81830d8a 0xf6206bc6bf0cba 0x7bc33b41838cea 0x188a0c2c13f0286)))) (q (q (q (w 0x4d2063c6f5018e 0x19ac3848107007a 0x61e0e1856f01c6 0x197435e80f10d71) (w 0x1a8c071869c8313 0x34404040e38d4e 0x63c0c386ec831f 0xbb416d418f8322)) (q (w 0x10401e80f10132 0x197435e86b90a3e 0x70c2b7818f0d7e 0x13c07140f1809e) (w 0x178c05440e381e2 0x7d428d820d0366 0x69c0e380230582 0x2242de8321027e))) (q (q (w 0x16d42d4856f0116 0x16413284e9087a 0x10c01b84330222 0x1afc1d281068153) (w 0x2240e1856f0cba 0x2d2054c0a90116 0x104064811f027a 0x994179804309d2)) (q (w 0x41a05ac433043e 0x47c078c22105ae 0x176410681f702c6 0xf401b804100b2) (w 0x994021856f09d2 0x2d432e86bf0386 0x21942c4403d8152 0x9942d286b9043e))))) (q (q (q (q (w 0x104c0d580ba8153 0x11940b281e1093a 0x169410f86630dde 0x2a40c840b584ca) (w 0x5d2054c03d010e 0x341778513016a 0x47c01080c90506 0x13a405482f30252)) (q (w 0x1ae4331821f04ca 0x4ac006c433007a 0x12449d403d81c6 0x2f40c8804f04be) (w 0x3401880e305e6 0xfbc0e64031807a 0x64412f83a910b6 0x42417980bd1216))) (q (q (w 0x38c006803d0062 0xef41d1865a801b 0x38c3528087009e 0x41a018c00d009e) (w 0x70c2b7803100fa 0x196434e86a90d46 0x3e2006c04f001a 0x3dc00640318296)) (q (w 0xef41d18664801b 0xf440ee403d810e 0x1ea4063404980e2 0x3203ec7b70aca) (w 0x52c228400d80e6 0x2d613f87f48153 0x1abc358899703dd 0x1c540b240bb8e02)))) (q (q (q (w 0x113c10d813d02da 0x99427480bb043e 0x2ee025804f001a 0x31e10d80431321) (w 0x196a071c8010435 0x6fa07cc3db06da 0x7f40cd413d8e2a 0x13c129416583fe)) (q (w 0x63e00681758af6 0x64205dc0590176 0x65637d86a70102 0x6fa0ccc04f0176) (w 0x3442cd866b0e12 0x109421184368337 0x9942c2813d02ca 0x4f60d683450282))) (q (q (w 0x4f40a0c0810e21 0x644045826b0076 0x6640cd82f30162 0x2ec02c804b001a) (w 0x19408740b180e6 0x1ac435680b10096 0x15ec129800d009e 0x13c0ca800d009e)) (q (w 0x16d4238815e80cb 0x2ee13285a50386 0x8aa09ec3930941 0x9942d2821f0176) (w 0x15ec0278253001a 0x2ee00680650096 0x23c414a833908b9 0x155c19b8083061a)))))))) (q (q (q (q (q (q (q (w 0x162c0e185b50ade 0x20e238870904da 0x3e0b8800f0fb1 0x166c33580830492) (w 0x34406680bb0e8e 0x19413285850096 0x113404f4083801a 0x1c5415a84df095a)) (q (w 0x158409e84110e4e 0x4fc0d782ed0002 0xc8410f85bd038e 0x16a402783c300de) (w 0x64413285a50386 0x27e040870c8003 0xcdc478855f0089 0x11616082d709ea))) (q (q (w 0x114012802308b9 0x15bc23880810e12 0x96136858b0386 0x2240f1804b030a) (w 0x40a082f30116 0xbcc0c880890116 0x2c4025857b0106 0x6039800d00ca)) (q (w 0xd04379810511e1 0x2f41cd821f0306 0x1c9c33980c9019a 0x9942d281c30ade) (w 0x8140bc86f280cb 0x70c2b781910dba 0x1c9c05e8065001a 0x343a3804f0d5a)))) (q (q (q (w 0x13ec34540658002 0x47c0b181e911b2 0x13a421e85970222 0xd04032821f04ca) (w 0x341cd80bd0306 0x4d408340838002 0x20c33d871d0dee 0x2f400081830682)) (q (w 0x10f42b7839b019a 0xe3c13b4083801a 0x18142c489af0163 0xe6c000836106b6) (w 0x87c00682650b4a 0x64406880830daa 0x1a8c02080448107 0x1ac437d81830682))) (q (q (w 0x15bc04186a90cb2 0x34027839b087a 0x33405e800103c6 0x14c01c40458192) (w 0x8141d483dd073a 0x20e0c888330212 0x9242bf84170025 0x19ac1328585030e)) (q (w 0x112422a80d10e12 0x3a05dc1c30b2e 0x2ec007c2650b0a 0x2f422980830b36) (w 0x196000804500ca 0x11403280fd0df5 0x71c0814045809e 0x16f4044813f0046))))) (q (q (q (q (w 0x232011c00b0642 0x1aa4224845505d2 0x69c0c6805b009e 0x165c1cd836106b6) (w 0x1ac4356800b087a 0x11400682f30046 0x13c000845303c6 0x8e09582f28017)) (q (w 0x10d202dc0450016 0x19b41878385022a 0x21c24d8449077e 0xbcc13285850102) (w 0x18c3884065813e 0x16c0c880650e3a 0x2e022800d0016 0x1160218991023d))) (q (q (w 0x41cd8317018d 0x16413284e9043e 0x16e027800d0016 0x2154126827909bd) (w 0x264401d81a90532 0xc842de86630dde 0xc5c022805b0086 0x13a402c8001009e)) (q (w 0x341cd800b04ca 0x344071405b843e 0x9942748059009e 0x152031c21f001a) (w 0x7ac42a824d04f2 0x224045803b0352 0x18c17983210b7a 0x13a402c821f00b6)))) (q (q (q (w 0x15600582650b4a 0x16e14b81650d19 0x11437986ef0dee 0x4ac021803f0482) (w 0x13a405e80cd1066 0x8c0ed852304ca 0x47c01f805a8047 0x166c40087090222)) (q (w 0x13c06880cd0e8e 0x76c291826509d2 0x50c0604045801a 0x2644224843680b7) (w 0x9942c286f30dee 0x5b441f40638086 0x16c0318061077e 0x224045803b0322))) (q (q (w 0x11401a82f3010e 0x114c02780550046 0x9942c280590002 0x14ba011c00d0016) (w 0x16408486fb062e 0xcec02e82d6808b 0xc5c353837705be 0x10c351803f0076)) (q (w 0x164229839b008a 0x13c32c86a9001a 0x88c1a080f8808b 0x3f202ac0bd0df6) (w 0x204353405b809e 0x16402a805b009e 0x8c000800b008a 0x60398191009e)))))) (q (q (q (q (q (w 0x58c0e880b50185 0x13a40fa81f7034e 0x251408f400b84ca 0x6c2011c26509d2) (w 0x12841c884590442 0xf5c1ec838f065a 0x35c47886bd07ba 0x70c2b7869d0d72)) (q (w 0x9b42c582650b4a 0x13c05083b10d8e 0x3400086c30d8a 0x3641aa855e808b) (w 0x1fc110839705ae 0x15bc32e86bf0786 0xec401381e30386 0xd9c36186c50142))) (q (q (w 0x2640bb839680ab 0x1141b380550d7a 0xec401381110142 0x1b1434e86c30cba) (w 0x3402781c30ade 0x2f40f180010d8e 0x435f82de804f 0x62447e81590692)) (q (w 0x1af424d80cf05ae 0x22c09580890322 0x1a7432e86b7010e 0x1160138001009e) (w 0x5841ee81550d79 0x197435f86b911e2 0x9c42ae81c30ade 0xe5a02ac0bd0d8e)))) (q (q (q (w 0x15bc02dc177001e 0x63c35e80990386 0x114010805506ce 0x1a74361865d004e) (w 0x4363800d009e 0x5fc1b7402783c6 0x64417980870716 0x1160068001004e)) (q (w 0x644022806f0049 0x9c179808b0112 0x15ec34e865d03c6 0x1b1c006804f0d8a) (w 0x1ac18940278002 0x1b12022c08b0112 0x5b4132858507ce 0x34361804f0d3a))) (q (q (w 0x186088808080bb 0x15ec0c8806f0d7a 0x16402e804f001a 0x18e00086c7004e) (w 0xec02fc24500bd 0xbcc08f80c3007e 0x1640b6805d00c6 0x13a434e86c3004e)) (q (w 0x1b1c006804f04ca 0x30a013c0730002 0x33c35e405d80be 0xb7c23182d700ca) (w 0x2240c8844908aa 0x197435f80870116 0x165c363869d0d86 0x3402780010386))))) (q (q (q (q (w 0xfc02e811e80bf 0x2da02ec02102da 0x1af404c805d001e 0x15401083670482) (w 0x13a402f82f3017a 0x1b1c0e182650ade 0x1b0c32e86bf0d6e 0x4027869d001a)) (q (w 0x1f62007c073004e 0x161436386c302fe 0x40c8808704ca 0x12b43bf4055801a) (w 0x340e185a9001e 0x434e805504d2 0x197402d4055809e 0x2640f1856f0d86))) (q (q (w 0x2f435b82410d7a 0xbcc0108367004e 0x1a7400686c70386 0x16e02a804f0002) (w 0x9fc44d848110f9 0x5b407d80c3021a 0x90400a805b00b2 0x1a7436186b70212)) (q (w 0x13b4007839b004e 0x2f413284e904e2 0x13c000805505e6 0x3c4011400d801a) (w 0x10402c85d9041a 0x3435c8667006e 0x42402a82f30042 0x3c34e865d0d7e)))) (q (q (q (w 0x13c00081c30ade 0x174052400180e6 0x1bb2006c50308c2 0x46c31e400f80fa) (w 0x24c05840158002 0x64419d85450566 0x17c406a818b070e 0xd9c22982410c8e)) (q (w 0x1512010c649017a 0x57c07b857b0056 0x9942d281c30b6a 0x4a400882d68047) (w 0xe1c14982df0226 0x3540c58837097e 0x191c4aa815d01a6 0x8432782f10046))) (q (q (w 0x46c32486350ca2 0x118400080bd002a 0x460e185b503b6 0x204c326831b0321) (w 0x161402c8317081e 0x56187800104ca 0x5141bd82550679 0x7dc464873d0032)) (q (w 0x42998015041a 0x1d0411940158682 0x62a00ac015111a 0x6632387c50ace) (w 0x4413885690002 0x8fc2fd4015802a 0x83400540218d76 0x223403682328017))))))) (w 0xac0150236 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523743),(1,98967590600851),(3,9799073808),(4,1761313),(5,52896408219297998702854166),(6,8782565639842110285384908540207126),(7,126039150752949566467326011),(8,62569069339515154409455643),(9,108202698242202386500796492),(10,581894387533468244363037827104),(12,104580127109413547408605210),(13,106664708685938),(14,1277980),(15,120409073803376),(16,12483551290),(18,296761949249622278039094225077594732249094),(20,129205167005742),(21,124259511984242),(22,70729023347852956301246490),(23,33800682136693030283989992985841264343405891518498),(24,1040449725315694738),(25,6494028621053070286984),(28,113262718075026),(30,986406529719189527),(34,23576673167860408946712586),(35,8043600158136333500446),(36,1017927328259563634),(37,1917034),(38,93461777072167),(39,183),(40,7718404125),(41,118207768846450),(43,13020315762),(44,1425454),(48,968323949811458071),(51,118208171581585),(55,8338914727845095194738),(56,14161666199),(57,33),(58,63229502775356),(59,12550791327),(60,1053905542240329827),(61,116012369576095),(64,968323949811458074),(66,8634004026299532107807),(71,120409074057373),(72,11812519982),(74,1053929183887818782),(77,118211594100883),(78,934000),(79,69521278376587312035520538),(81,12550774830),(82,1288047087694594070),(83,4169446095849487859729),(84,945858188544196722),(85,102815948431406),(86,102815948292142),(87,13355951674954057637959),(89,1058470170803527726),(92,6936818041613542752371),(95,1058470171944542355),(98,15503909071),(101,11812552750),(109,62127708831773),(111,213311967436891),(119,8043627195683057156252),(123,1892559),(128,193519348719648),(133,544750443698991235197847158899),(135,517976086736068650),(139,118208171548699),(143,1396146124410372118),(146,86871083188257),(147,70730646769465117362405423),(148,30790016974870),(151,118208171548817),(163,13020520594),(164,13020586130),(165,1859730),(166,14905419600110310195234),(167,13020504210),(168,13020536978),(169,13020602514),(171,579425459663894030720105799722),(174,8043492048657747632158),(179,103366643605651),(180,1612345298024587305),(181,114906549280816),(183,98968060395688),(185,12323893270796965634122),(186,1053968771340255346),(187,1585329197348552721),(188,871575984278505327178862420000),(190,12081045679),(192,10671571089),(197,6107562016),(200,214),(201,851283145722814632),(203,11745444009),(206,127008761372879),(207,517973337956999210),(208,1040455770481967273),(220,12550660253),(224,128654538801323),(225,413),(228,1400978),(229,98967590625448),(235,129207784415402),(237,432),(238,124258908258418),(242,102815008776220),(247,508965588342104106),(249,70730646877534465519370282),(256,13577839586020957044783),(257,98967791960232),(259,842266599142613106),(274,208914994651196),(276,13577857559735456030768),(277,13651644583309428523058),(281,15772172434),(284,1017931725836279922),(285,954878033860771985),(286,819754100241612915),(291,6936818044912748806259),(295,990912328102273181),(298,8080633280969596706963),(299,1017933926738862194),(303,120410953375858),(306,420),(310,416),(312,428),(313,424),(323,7343088965789655503642497999257626),(324,8634058098081557733406),(333,12013715603),(334,106665178718322),(335,986403780672577695),(336,13087408144),(341,481935193209544730),(347,15705333875),(356,517290349550147131601447205337291311906850),(363,1841990940500246534),(364,27179909196),(367,27381235788),(369,69521277926230652866912298),(371,1612398075589746786),(376,128653464543262),(377,17594266632214),(382,508966684766568482),(383,1558296054712582170),(386,1466515),(387,118208171499634),(388,517972787932479526),(389,7708226808319567020413126741270562),(390,6174670880),(394,27179909213),(398,127008761200786),(399,1711431087903563868),(402,7785513052),(405,208919893794908),(407,113811198836895),(408,113259362254879),(411,27381235805),(414,711654508400476190),(418,26391433527334),(419,1053968771273375951),(421,5368971293),(422,1630361895557636173),(425,15503736978),(427,128657491878086),(428,1035927977369919527),(429,129207784276138),(430,120410819158130),(433,8670987648019868377263),(434,193520221159456),(438,120410684416114),(440,114363101438023),(443,50032946708506),(447,7718404188),(449,12987489725870190493728),(458,8338896710697806643314),(461,15436898419),(462,113259898961952),(463,102815008776304),(469,113260301525022),(470,8338914727844826472562),(471,7718404187),(473,8670956121172403814559),(476,8043748778028850978909),(480,85768148754511),(484,8486322008206566809616),(497,6899902032168378056819),(499,13208386732862775025702),(521,194620672491619),(526,124256894992498),(540,842269898684211353),(542,3383355),(544,7852679280),(546,1585355589789032478),(547,810742502201925747),(551,4243233054552609906714),(552,8338874179505261527154),(560,3547447),(562,113257550340174),(579,102816485294194),(582,13577857593820316500016),(586,950359589014364275),(587,102816485294234),(601,1585380328733376544),(611,86871083188271),(627,15089887040847405711394),(628,3449143),(630,3514655),(631,3547451),(636,128656685768782),(637,13825605713),(638,711647909250457630),(639,113262785183791),(646,3187015),(647,71032435529555147406688412),(659,102815746990234),(663,927841589400092719),(667,1585329197348937760),(669,450402848791388166),(674,10604396574),(675,15436234854),(678,1196144),(686,3514703),(692,3514715),(701,15705358563),(706,3449191),(709,3416427),(710,3481963),(714,11585037195888474431514),(722,3449203),(723,1053945129088696474),(726,1053958323832209555),(729,10738720795),(732,113260301778991),(734,517946396431958042),(752,13577857593823336398878),(796,986390583647100986),(799,103916399476766),(802,119856431865872),(811,873801694353506455),(818,13825622094),(822,14630928474),(832,10738720791),(833,986391685037899933),(834,103365435662481),(836,222108463186019),(842,1711431637256331309),(844,115459191160925),(872,113647513257681019443019806),(884,6899870500373311791134),(896,8634112154473641828406),(924,196819561537571),(928,1058466322848080019),(930,64986551962798151852802192),(935,86871082934302),(936,504444943197372456),(938,3481959),(939,113261912137782),(956,10738720915),(958,1058470171944542317),(963,208914457518133),(971,118208238706841),(975,3514721),(978,102816283861146),(982,86871888756769),(991,102815008776282),(994,190221619118106),(997,986406526632845459),(1002,14698143901),(1004,1612350795918393382),(1008,8633787858466026315806),(1012,118207903088787),(1031,118208171557011),(1033,13208332681418425950255),(1034,208914994790429),(1039,986406529451647123),(1042,990912328639144083),(1048,113260167405646),(1051,1711429987989159996),(1059,1695939),(1062,8523413693780991590574),(1071,1657386792460812367),(1076,1630365194696540234),(1085,1657386792527921231),(1087,127005338452137),(1092,113813010128967),(1094,10671538321),(1117,12214255646),(1126,208914927550524),(1144,1585329197416046624),(1148,1058470169796755610),(1152,13651113095330943262770),(1154,113260302041135),(1180,968376185204760634),(1184,14631010397),(1216,124806650757288),(1228,119857237606493),(1236,129207784399023),(1256,109415461452999943349174379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9541ae840f08a1 0x8ec2de81ef067a 0x27440d3837b071a 0x162c027820d03ea) (w 0x4328863d04da 0xb2421981748047 0x164016844f0572 0x18f432882f10046)) (q (w 0x16d42cb80010c6a 0x44136858b0386 0x162011c0150096 0x7431c800b0b2a) (w 0x223408d80870faa 0x440ed84ef0046 0x62011c0150096 0x2a200cc2710ad2))) (q (q (w 0x840058059089e 0x223404380710ef2 0x5402580230032 0x2e000804f0022) (w 0x4607487410231 0x46a00ac5b3089d 0x1a0408f40198c72 0xf240bb83588043)) (q (w 0x17640bb86c68047 0x103c3be40278d7a 0x112400980950916 0xfa40c880c50c9a) (w 0x19243a78651061a 0x16140e1859706ce 0x44119401384ca 0x12c00a80188023)))) (q (q (q (w 0xac03d84508033 0x164027857b0032 0x2c0098011065e 0x1f2c01840118002) (w 0x400980110322 0x5dc32840118016 0x82009c6470ba2 0xcbc02c82010046)) (q (w 0x165c0ed8461009e 0x9c43cf80130386 0x1e7c013821f0002 0x8ca00cc0f704e2) (w 0x4c00c8021860e 0x6600082710f3e 0x3142bd807b0729 0x12c1978059002a))) (q (q (w 0x9c00981910032 0x9c43cf8001009e 0x13c45d80110016 0xbf443d400b8002) (w 0x1b4422482810506 0x194421e85970b52 0x18d431e86430c9a 0x4bc27d40118002)) (q (w 0x642009c39d061a 0x2c00880158766 0x13c1d580468023 0x2502011c0010033) (w 0x8c009c0130772 0x460c8800b0022 0x12b418a86890939 0x87c132830d0b4a))))) (q (q (q (q (w 0x4324863d0756 0x4422980150866 0xf8425940118016 0x8e08e80970c0a) (w 0x400580130031 0x26a008c1910022 0xb642be40278746 0x1924256849d0826)) (q (w 0x1e7c08082650b4a 0x11cc273402b84e2 0x127443d82df095e 0x23c42248169069a) (w 0x1934328821f0fc2 0x192431a863d0c86 0x70c2cb82710f3e 0x162c13285a50b0a))) (q (q (w 0x12b4480402d84da 0x112442f40318de6 0xc40e185970a8e 0x8ac13285a5043e) (w 0x16943e58939043e 0x4025802d04ca 0x8c0c840418322 0x12c000802d0082)) (q (w 0x4400582710f3e 0x37c2868172805b 0x9c42ae86470512 0x9c2a240418c92) (w 0xeac47885f10082 0x9c43cf86430ca2 0x1f2c18e40278866 0xadc00080270046)))) (q (q (q (w 0x44138802d0f3e 0x191a008c1910016 0x1e7c1f0819102f2 0x19443218271061a) (w 0x4400580010756 0x64200ac0150047 0x2c01180150026 0x1bc3e5814a8027)) (q (w 0x1e1c34a814c802b 0x11c422684bb062a 0x190c32885e111e2 0x1e7c32486350c7a) (w 0x70c2da859704e2 0x8c00a81908047 0x2c0258001009e 0x13ea008c0110026))) (q (q (w 0x1bb4007818b00ce 0xe0a007c26d0d72 0x23c44a080670f2e 0x1f1200ac2710f3e) (w 0x1c4419a860f022e 0x15a40c8800f002a 0x12c00082710046 0x22ec009800b0022)) (q (w 0x11b2005c001009e 0x140e482f705f6 0x62c1ea86d4801f 0xf741c082f705f2) (w 0x1e7c42386cd11e2 0x2e00586e504e2 0x9c43cf84450be1 0x600580010ca2)))))) (q (q (q (q (q (w 0x1732008c0c50c15 0x183c2f7834b0712 0x40988133025a 0x4430140018016) (w 0x4610680588017 0x702009c1bd00b1 0x7e402c401583c6 0x9e10580588047)) (q (w 0x162016c17b00b1 0x78c2d64041832e 0x1560f1884c808f 0x16202dc36300b1) (w 0x64c02c405d82fa 0x18e0f185a680bf 0x162032c20300b1 0x1ba402c40678a1e))) (q (q (w 0x1be0d0805880d7 0x162038c9a900b1 0x21fc02c407780ee 0x1ee4cc82fe80b3) (w 0x8a000c0730001 0x108c24e402382c6 0xdb40ee407d8852 0x1e603c872680ff)) (q (w 0x1d42041c37b06e1 0xa44000408d88ee 0x41cd80708127 0x121c0208980812b) (w 0x403880130146 0x8c1f34097812a 0xf74196824e8047 0x8ac238837f08ba)))) (q (q (q (w 0x9cc2c6808f042a 0x26600082650b4a 0x232028c47100a1 0x67c0b4821908ea) (w 0x1ac439380790456 0x12c04c801d00a2 0x9942d282730eaa 0x48c0354051834e)) (q (w 0x26e06d86f280d7 0x72035c06b0f59 0x1d440a82b10d06 0x1d60008471095a) (w 0x16d403a801f0a99 0x123200fc0010386 0x165c22483e7009a 0x26c13987550386))) (q (q (w 0x1ae0358000809b 0x5a410c808d1029 0x1e411584410202 0x13435886f70e4e) (w 0x1d540e185b50ade 0x13613285a504e6 0x25c028801f0095 0x14602e80ca803f)) (q (w 0x203ac22d0001 0x6ec000408d8586 0x4e00980008137 0x2050c29d0001) (w 0x39400040a981da 0x2d607580008163 0x205bc2a30001 0x39c00040bb81ba))))) (q (q (q (q (w 0x30e16380008183 0x2063c0e10001 0xab400040c9854e 0x3461548000819b) (w 0x2069c2af0001 0xa9400040ab8156 0x35e3df800081ab 0x2023c0470001)) (q (w 0x81c00040d9904a 0x37e47c800081bb 0x202dc05b0001 0x195c00040ad815a) (w 0x38e0b3800081c3 0x2072c0ef0001 0x18fc000405f80be 0x3a60f2800081cf))) (q (q (w 0x2075c39f0001 0x6e400040ed8872 0x18e031800081df 0x2078c2470001) (w 0x149c000406780ce 0x3ee3d2800081f3 0x2014c0290001 0xa7c00040a38146)) (q (w 0x4061f1800081fb 0x2059c0b30001 0x121c00041038472 0x1c60388000820b) (w 0x2047c08f0001 0x2e40004107892e 0x42608580008173 0x203bc0770001)))) (q (q (q (w 0x24c0064001903e 0x2b40208064801b 0x28403f4041820e 0x7c04b857b028e) (w 0xeb412b801a80cb 0x146082805080ff 0x7200fc065003e 0x3cc035406580d6)) (q (w 0x7e027801e80d7 0xac406189411199 0xa6a049c1c30b6a 0x24c068814701c2) (w 0x191418f40ad803e 0x384053870c81c3 0x11c41d740a78452 0x43c35640f38e1a))) (q (q (w 0xc423882e28217 0xc613285a50456 0x43609b81390705 0x332011c02301e5) (w 0x8ac11282150562 0x12c01187110882 0x9942d2839b00e2 0x70c2da82730eaa)) (q (w 0x1a9a056c01f015a 0x51a066c7570316 0x2b4079c1910206 0x6a089c0130af6) (w 0x2b4089810701ba 0x104417383568037 0x2b61398755013e 0x64206ec4ad02b9))))))) (q (q (q (q (q (q (w 0x1c12056c0dd015a 0x2b432887110102 0x2f400f80130096 0x15ec07940ad8036) (w 0xd1a056c0ad0026 0x7c05680090026 0x10ec045853a8013 0x1e4179837704d6)) (q (w 0x194438886b10456 0x12c011871d0e4e 0x9cc3aa8367017a 0x2404a82650b4a) (w 0x32204ac01f0036 0x25402840a18142 0x8c09240518012 0x9cc05c87550022))) (q (q (w 0x1c400e804b0186 0x8e03581210736 0x28405b81050839 0x14401180970af6) (w 0x2600d801f0012 0x9ac14383e70e21 0x64427c8031013e 0x64066815705e6)) (q (w 0x15a400d80bd0096 0x9cc2c6875504e2 0x4c0d38009003e 0x4405383308027) (w 0x30c08680b903f6 0x165c2b7804d003a 0x12c00c81c30b6a 0x241cd805b0026)))) (q (q (q (w 0x1ce40124013803e 0x22413987550892 0x1c3a011c2f30116 0x64404f8023010a) (w 0x25c04e8019019a 0x6c05e801f0026 0x7ca004c0730012 0x13c004401389f2)) (q (w 0x43c327400980ee 0x42c358401b8c9a 0x6c328401f8d5e 0x8e05480388037) (w 0x242012c0a90a8d 0x9e0e5802d004e 0x34400480ab011a 0x1d4013402d81a6))) (q (q (w 0x2401680ab028e 0xd940868940804f 0x9c020402d89f6 0x164170805e804f) (w 0x1060ce81908063 0x1fa2026c2b70012 0x644013814700da 0x2a40a580b280a3)) (q (w 0x31c119405f8682 0x1ac018806680d7 0x144013800900be 0x17c011802680bf) (w 0x28c04689808047 0x17c014802300b6 0x8c028806b01ca 0xadc0204023804e))))) (q (q (q (q (w 0x9c00480a90072 0x8c02640298046 0xe0c14587448073 0x1e7c008805d005a) (w 0xd4a016c08704e2 0xb2020c009018e 0xbcc0c880cb00de 0x14401380bd0012)) (q (w 0x8c01c8029056e 0xaac0208612805b 0xb432786470c86 0x2f401180290072) (w 0x1040324023804e 0x322011c0270046 0x414051803102de 0x144011800900b2))) (q (q (w 0x384263400980ee 0x16d400d804b006a 0x8cc03140238386 0x24a013c009047a) (w 0x342014c39b017e 0xa6014802d860a 0xc7a018c2fd0615 0x70c2da80990d32)) (q (w 0x12c13285a50456 0xe609c80fe806b 0x12c01a8941063d 0x169411581c30b6a) (w 0x1254034803904ca 0x7540d38063042a 0xd200ac01503a6 0x8c0318047042a)))) (q (q (q (w 0x240138029002a 0xf044184015834e 0x4ec011c39d0696 0x39c091801d0066) (w 0x10c0094027803a 0x2411980138036 0x180a014c015034e 0x3ec0718495077a)) (q (w 0xc10880c301da 0x8a019c9050136 0x39c0138123002e 0x7400489050422) (w 0xa4019809b0006 0xa40168009002a 0x69c00480150026 0xc1cd80de8007))) (q (q (w 0x5641b804a8027 0x5200bc1c30b6a 0x70c2da80d907ba 0x169411582b1008e) (w 0x5a00ac00904ca 0x3c400a82b11282 0x169410a822b01f2 0x34c080801304ca)) (q (w 0xd3c16c40038006 0x104c247837f0afa 0xbc24e81fd08f6 0x13a40e18597095a) (w 0x4e13285a500fa 0x23406880750291 0x5b41a240038006 0x5e3f481c8802b)))))) (q (q (q (q (q (w 0x1f62011c15b06b6 0x8c0c84027808a 0x2f417980870736 0xa0c01840238006) (w 0x194425686d10892 0x18d4324864d0c76 0x165c2d485b50046 0x3c2011c2430386)) (q (w 0x3540eb4017802e 0x8c0c8839b002e 0xc05e82f3010e 0xa60eb80f0802f) (w 0x72c27e86850be1 0x69c06a809b002a 0x5c31d80290c9a 0xc1cd80090046))) (q (q (w 0x644012809e802b 0x1144094017817a 0x9cc3aa867b00f2 0x8c1f3804a8047) (w 0xbcc02182730eaa 0x5c0b680bd0076 0xe0048003002a 0xcb40f3816b06e5)) (q (w 0x1634328801b10d2 0xc2418787e104e6 0x19340b680150c9e 0x194200bc0090006) (w 0x163400b8643015e 0x193c18487e104e6 0xc326816d002a 0x222421d40038012)))) (q (q (q (w 0x7ac0f3848f065a 0x1ac400f847110d2 0x9942c281c30b2e 0x1ab4380826d0b16) (w 0x18ec02186a30d5e 0xe00480150006 0x23a00ac52f0011 0xeac015833d042a)) (q (w 0xcaa00bc6430032 0x6e07d80d11062 0x85409482810025 0x114c05280bd0036) (w 0x16d413884ed0cc6 0xf437640138386 0x10cc00981110102 0xc2dc81910086))) (q (q (w 0x10cc00b40138012 0x4e009800308a6 0x3d431181390211 0xf740048905017a) (w 0xb5c19b40178562 0xec00b82f30112 0x133433186ef007e 0xdfc0e185b508ca)) (q (w 0x24009804309f2 0x4e405881088027 0x6419e83dd0186 0x194432183ab11e2) (w 0x4c48282710f3e 0x5400180f70012 0x22001c00301ee 0x13c00140138086))))) (q (q (q (q (w 0x51c080400380e6 0x14dc2a64015901e 0x199200bc66d0cca 0x30407480eb01b6) (w 0x13ec1a5801c8033 0x64001818101de 0xd0400040198006 0xc02780148003)) (q (w 0x111c2378324802b 0x5444cc814b08d2 0x2ec0a3814f02a6 0x5400180b50182) (w 0xbfc041830c8037 0x2f406b8999024e 0x9c42b480c10176 0x6c15b8055016a))) (q (q (w 0x13c0018009002a 0xe03981910032 0x180200ac0610c09 0x2a009c5f10026) (w 0x8ca00cc0130866 0x5400640018002 0x2400081db0016 0x630180130006)) (q (w 0x15ec001807f0321 0x602780190002 0x20406780270139 0x3430186050be6) (w 0x1614000800b02da 0xc004826503b6 0x17e42f8801306ce 0x25042594001809e)))) (q (q (q (w 0xc01080008013 0x124446400b8c06 0x40c1868389000e 0x3bc4a0857b0006) (w 0x12ca003c003013a 0x2405a825f0d32 0x70c2b7800101de 0x3606280098006)) (q (w 0x15ec004807f000d 0x40278003001a 0x603986030016 0x4001805300ad) (w 0x1e7c00b40018322 0xbe4000400384e2 0x160028000800f 0x722004c2f70001))) (q (q (w 0x13fc000400b800a 0x32c00882a0801b 0x1b34320800d006e 0x2005c00b0002) (w 0x3f4001400d801e 0x2400380050016 0x2f405d807a8007 0xcd400181210236)) (q (w 0x1b54366800d0dc2 0x2c07e82710ad2 0x240038001000a 0xc42380008007) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h44 h48 h55 h59 h60 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,(R u63 Z2396 63),(R Z3928 u12 12)⟩,⟨Z498,(R u60 Z1398 60),(R (R Z2805 u120 120) u126 126),Z4012⟩,⟨Z720,(R u98 Z1732 98),Z3465,(R Z4118 u43 43)⟩,⟨(R Z964 u67 67),(R u48 Z2019 48),Z3784,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1251,Z2541,Z3948⟩,⟨Z557,(R Z1473 u61 61),(R (R Z2938 u59 59) u61 61),Z4037⟩,⟨Z777,(R Z1796 u67 67),Z3540,Z4147⟩,⟨(R u82 Z1009 82),Z2102,Z3833,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 Z318 7),Z1287,(R (R Z2642 u119 119) u123 123),Z3968⟩,⟨Z622,(R Z1521 u32 32),(R u60 (R u44 Z3091 44) 60),Z4058⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,Z3601,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1072 u69 69),(R (R Z2222 u111 111) u123 123),Z3881,(R Z1072 u69 69)⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1334 82),Z2732,Z3992⟩,⟨Z650,(R u128 (R u96 Z1647 96) 128),Z3324,Z4094⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3703,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1121 82),(R u62 (R u48 Z2332 48) 62),Z3908,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1210 96),(R u48 (R u44 Z2448 44) 48),(R Z3933 u12 12)⟩,⟨Z524,(R u96 Z1426 96),Z2878,Z4021⟩,⟨Z724,(R u98 Z1740 98),Z3491,Z4125⟩,⟨Z970,(R u48 Z2031 48),Z3801,Z970⟩⟩,⟨⟨(R u1 Z212 1),Z1264,(R u34 (R u18 Z2561 18) 34),Z3953⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4042⟩,⟨Z804,(R u98 Z1837 98),Z3547,Z4155⟩,⟨Z1025,Z2112,Z3858,Z1025⟩⟩,⟨⟨Z391,(R u18 Z1296 18),(R u60 Z2652 60),Z3973⟩,⟨Z630,Z1532,(R u62 Z3197 62),Z4062⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z3632,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1083 18),(R Z2299 u61 61),Z3885,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z440 65),Z1349,(R (R Z2748 u119 119) u125 125),(R Z3996 u43 43)⟩,⟨Z657,(R u128 (R u96 Z1652 96) 128),Z3333,Z4098⟩,⟨Z926,(R u7 Z1962 7),Z3739,Z926⟩,⟨(R u7 Z1135 7),(R u62 (R u48 Z2343 48) 62),Z3913,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1225 96),Z2499,(R Z3937 u12 12)⟩,⟨Z541,Z1447,(R (R Z2884 u55 55) u64 64),Z4026⟩,⟨(R u7 Z735 7),Z1765,Z3498,(R Z4129 u120 120)⟩,⟨(R u18 Z981 18),Z2083,Z3809,(R u18 Z981 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1271,(R u98 (R u82 Z2587 82) 98),(R Z3957 u120 120)⟩,⟨Z612,Z1500,(R u62 (R u60 Z2978 60) 62),(R Z4046 u120 120)⟩,⟨(R u96 Z809 96),Z1855,Z3575,(R u96 Z809 96)⟩,⟨Z1044,(R u98 Z2151 98),Z3866,Z1044⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1316 82),(R (R Z2699 u120 120) u124 124),(R Z3977 u120 120)⟩,⟨Z634,(R u63 Z1566 63),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4082 u43 43)⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),Z3642,(R u82 Z902 82)⟩,⟨(R u82 Z1103 82),Z2311,Z3897,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1366 u59 59),(R u62 Z2755 62),Z4004⟩,⟨(R Z670 u69 69),(R u34 (R u1 Z1668 1) 34),Z3341,Z4107⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),Z3759,Z937⟩,⟨(R (R Z1176 u71 71) u95 95),Z2364,(R Z3919 u12 12),(R (R Z1176 u71 71) u95 95)⟩⟩⟩,⟨⟨⟨Z185,Z1239,Z2525,Z3943⟩,⟨Z548,(R Z1469 u61 61),Z2932,(R Z4030 u120 120)⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,Z3517,Z4143⟩,⟨(R u82 Z998 82),Z2093,Z3828,(R u82 Z998 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1280,(R (R Z2619 u55 55) u59 59),Z3963⟩,⟨(R Z616 u108 108),(R u62 Z1509 62),(R (R Z3017 u124 124) u126 126),Z4053⟩,⟨(R u96 Z817 96),Z1874,Z3591,(R u96 Z817 96)⟩,⟨Z1053,Z2211,Z3875,Z1053⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1325 82),(R (R Z2721 u55 55) u61 61),Z3983⟩,⟨Z643,(R u63 Z1572 63),Z3318,Z4090⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z3680,(R u82 Z909 82)⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),Z3902,(R u82 Z1113 82)⟩⟩,⟨⟨Z455,(R (R Z1390 u95 95) u123 123),(R u62 Z2767 62),Z4008⟩,⟨Z695,(R u98 (R u65 Z1694 65) 98),Z3445,Z4111⟩,⟨Z948,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3764,Z948⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2381 u112 112) u126 126),(R Z3923 u12 12),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1198,(R u63 Z2398 63),(R (R Z3929 u12 12) u43 43)⟩,⟨(R Z509 u66 66),(R u60 Z1403 60),Z2871,Z4017⟩,⟨Z721,(R u98 Z1735 98),Z3467,(R Z4119 u43 43)⟩,⟨(R Z966 u67 67),(R u48 Z2020 48),Z3786,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1259,(R u34 (R u18 Z2551 18) 34),Z3949⟩,⟨(R Z559 u67 67),Z1479,(R (R Z2959 u123 123) u125 125),Z4038⟩,⟨(R u48 Z781 48),(R u98 Z1826 98),Z3543,Z4148⟩,⟨(R u82 Z1011 82),Z2103,Z3835,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 Z320 7),Z1288,(R (R Z2645 u119 119) u123 123),Z3969⟩,⟨Z624,(R u96 Z1527 96),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4059⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1900 u69 69),Z3603,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1074 u69 69),Z2276,Z3882,(R Z1074 u69 69)⟩⟩,⟨⟨(R u1 Z426 1),Z1337,Z2736,Z3993⟩,⟨Z651,(R u128 (R u96 Z1648 96) 128),Z3325,(R Z4095 u120 120)⟩,⟨Z917,(R u98 Z1944 98),Z3733,Z917⟩,⟨Z1129,(R u48 Z2333 48),Z3910,Z1129⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1213 96),(R u48 (R u44 Z2453 44) 48),(R Z3934 u12 12)⟩,⟨Z529,(R u96 Z1432 96),(R (R Z2880 u55 55) u64 64),Z4022⟩,⟨(R u7 Z726 7),(R u98 Z1742 98),Z3493,Z4126⟩,⟨(R u18 Z971 18),Z2041,Z3803,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1265,(R u98 (R u82 Z2577 82) 98),Z3954⟩,⟨Z594,(R (R Z1497 u95 95) u125 125),Z2965,Z4043⟩,⟨Z805,(R u98 Z1841 98),Z3553,(R Z4158 u120 120)⟩,⟨Z1037,Z2114,Z3860,Z1037⟩⟩,⟨⟨Z395,(R u18 Z1297 18),(R u60 Z2656 60),Z3974⟩,⟨Z631,(R u96 Z1538 96),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4079⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z3633,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1087 18),(R Z2300 u61 61),Z3886,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z441 65),Z1355,(R (R Z2750 u119 119) u125 125),Z3997⟩,⟨Z660,(R u96 (R Z1653 u95 95) 96),Z3335,(R Z4103 u43 43)⟩,⟨Z934,(R u7 Z1971 7),Z3741,Z934⟩,⟨(R u7 Z1141 7),(R u48 Z2344 48),(R Z3914 u120 120),(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1231 u120 120),Z2511,Z3940⟩,⟨Z542,Z1453,(R Z2885 u64 64),Z4027⟩,⟨Z747,(R (R Z1768 u36 36) u43 43),Z3500,Z4130⟩,⟨(R u18 Z983 18),(R (R Z2086 u42 42) u43 43),Z3816,(R u18 Z983 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1273,Z2594,Z3958⟩,⟨(R Z613 u108 108),Z1506,Z3001,Z4047⟩,⟨(R u96 Z811 96),Z1860,Z3577,(R u96 Z811 96)⟩,⟨Z1046,(R u98 Z2152 98),Z3868,Z1046⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1319 82),Z2700,Z3978⟩,⟨Z637,(R u63 Z1568 63),(R u63 Z3246 63),Z4083⟩,⟨(R u82 Z903 82),(R u34 Z1918 34),Z3644,(R u82 Z903 82)⟩,⟨(R u82 Z1107 82),Z2320,Z3899,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1367 u59 59),Z2757,Z4005⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z3352,Z4108⟩,⟨Z938,(R (R Z2006 u71 71) u111 111),Z3761,Z938⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2376 u112 112) u126 126),(R Z3920 u12 12),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1242,Z2537,Z3944⟩,⟨Z550,(R Z1470 u61 61),(R (R Z2933 u59 59) u61 61),Z4031⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1789,Z3521,Z4144⟩,⟨(R u82 Z999 82),Z2096,Z3829,(R u82 Z999 82)⟩⟩,⟨⟨(R u7 Z314 7),Z1282,(R (R Z2620 u55 55) u59 59),Z3964⟩,⟨(R Z617 u108 108),(R u62 Z1510 62),(R u60 (R u44 Z3085 44) 60),(R Z4054 u43 43)⟩,⟨(R u96 Z820 96),Z1875,Z3594,(R u96 Z820 96)⟩,⟨Z1058,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3877,Z1058⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1328 82),(R (R Z2722 u55 55) u61 61),Z3984⟩,⟨Z645,(R u63 Z1573 63),Z3319,Z4091⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3684,(R u82 Z910 82)⟩,⟨(R u82 Z1114 82),(R (R Z2328 u111 111) u125 125),Z3905,(R u82 Z1114 82)⟩⟩,⟨⟨Z486,(R (R Z1392 u95 95) u123 123),(R u62 Z2768 62),(R Z4009 u120 120)⟩,⟨Z703,(R u98 (R u65 Z1695 65) 98),Z3456,(R Z4114 u43 43)⟩,⟨Z950,Z2011,Z3765,Z950⟩,⟨Z1182,(R u63 (R u48 Z2385 48) 63),(R Z3924 u12 12),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1201,(R u48 (R u44 Z2440 44) 48),(R Z3930 u12 12)⟩,⟨(R Z510 u66 66),(R u96 Z1421 96),Z2872,Z4018⟩,⟨Z722,(R u98 Z1736 98),Z3488,(R (R Z4120 u43 43) u120 120)⟩,⟨(R Z967 u67 67),Z2021,Z3787,(R Z967 u67 67)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1260,(R u34 (R u18 Z2557 18) 34),(R Z3950 u43 43)⟩,⟨(R Z563 u67 67),Z1481,(R (R Z2960 u123 123) u125 125),(R Z4039 u43 43)⟩,⟨(R u48 Z786 48),(R u98 Z1828 98),Z3545,Z4153⟩,⟨Z1021,Z2106,Z3837,Z1021⟩⟩,⟨⟨(R u7 Z323 7),(R u18 Z1290 18),(R (R Z2646 u119 119) u123 123),(R Z3970 u43 43)⟩,⟨Z626,(R u96 Z1528 96),(R u62 Z3194 62),Z4060⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1901 u69 69),Z3613,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1076,Z2285,Z3883,Z1076⟩⟩,⟨⟨(R u65 Z434 65),Z1341,Z2745,Z3994⟩,⟨Z654,(R u128 (R u96 Z1650 96) 128),Z3327,(R Z4096 u120 120)⟩,⟨Z922,(R u98 Z1948 98),Z3735,Z922⟩,⟨Z1130,(R u62 Z2337 62),Z3911,Z1130⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1216 96),(R (R u48 Z2459 48) u64 64),(R Z3935 u12 12)⟩,⟨(R (R Z536 u12 12) u43 43),(R u96 Z1437 96),(R (R Z2881 u55 55) u64 64),(R Z4023 u43 43)⟩,⟨Z727,(R u98 (R Z1745 u66 66) 98),Z3495,Z4127⟩,⟨(R u18 Z972 18),Z2044,Z3806,(R u18 Z972 18)⟩⟩,⟨⟨Z287,Z1267,(R u98 (R u82 Z2583 82) 98),Z3955⟩,⟨Z599,(R Z1498 u125 125),(R u62 (R u60 Z2966 60) 62),Z4044⟩,⟨(R u96 Z806 96),Z1852,Z3559,Z4159⟩,⟨Z1038,Z2115,Z3861,Z1038⟩⟩,⟨⟨(R Z400 u71 71),(R u18 Z1299 18),(R u60 Z2665 60),Z3975⟩,⟨Z632,(R u96 Z1540 96),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4080⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1089 18),(R Z2302 u61 61),(R Z3895 u12 12),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1363 u59 59),(R (R Z2752 u119 119) u125 125),Z3998⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z3337,Z4104⟩,⟨Z935,(R Z1979 u55 55),Z3756,Z935⟩,⟨(R Z1151 u55 55),(R u62 (R u48 Z2345 48) 62),Z3915,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u12 12) u36 36),Z1235,Z2512,Z3941⟩,⟨Z544,Z1455,Z2912,Z4028⟩,⟨Z751,(R (R Z1770 u36 36) u43 43),Z3506,Z4141⟩,⟨Z995,(R (R Z2088 u42 42) u43 43),Z3823,Z995⟩⟩,⟨⟨(R u7 Z308 7),Z1274,(R (R Z2615 u55 55) u59 59),Z3961⟩,⟨(R Z614 u108 108),(R u62 Z1507 62),(R (R Z3012 u124 124) u126 126),Z4051⟩,⟨Z814,Z1866,Z3579,Z814⟩,⟨Z1048,(R u98 Z2160 98),Z3873,Z1048⟩⟩,⟨⟨Z405,(R u82 Z1322 82),Z2706,Z3981⟩,⟨Z638,(R u63 Z1569 63),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4084⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3661,(R u82 Z906 82)⟩,⟨(R u82 Z1108 82),(R (R Z2323 u111 111) u125 125),Z3900,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1369,(R u62 Z2761 62),Z4006⟩,⟨Z681,(R u98 (R u65 Z1689 65) 98),Z3385,Z4109⟩,⟨Z940,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3762,Z940⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2378 u112 112) u126 126),(R Z3921 u12 12),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1247,Z2538,Z3945⟩,⟨Z551,(R Z1471 u61 61),(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R Z1794 u67 67),Z3524,(R Z4145 u120 120)⟩,⟨(R u82 Z1000 82),Z2097,Z3830,(R u82 Z1000 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1285,Z2636,Z3965⟩,⟨Z618,(R u62 Z1519 62),(R u60 Z3086 60),Z4055⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,Z3595,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1064,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3878,Z1064⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),Z3985⟩,⟨Z647,(R u128 (R u96 Z1645 96) 128),Z3321,Z4092⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z3686,(R u82 Z912 82)⟩,⟨(R u82 Z1115 82),Z2329,Z3906,(R u82 Z1115 82)⟩⟩,⟨⟨Z491,(R (R Z1393 u95 95) u123 123),Z2776,(R Z4010 u120 120)⟩,⟨Z714,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u42 42),Z3458,(R Z4116 u43 43)⟩,⟨Z952,(R u48 Z2013 48),Z3773,Z952⟩,⟨Z1186,(R u63 (R u48 Z2390 48) 63),(R Z3926 u12 12),Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1203 u32 32),(R u48 (R u44 Z2446 44) 48),(R Z3932 u12 12)⟩,⟨Z512,(R u96 Z1425 96),Z2875,Z4020⟩,⟨Z723,(R u98 Z1739 98),Z3489,(R Z4121 u43 43)⟩,⟨(R Z969 u67 67),(R u48 Z2025 48),Z3789,(R Z969 u67 67)⟩⟩,⟨⟨(R u1 Z211 1),Z1262,(R u34 (R u18 Z2560 18) 34),Z3951⟩,⟨(R Z564 u67 67),(R (R Z1495 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4040⟩,⟨(R u48 Z792 48),(R u98 Z1829 98),Z3546,(R Z4154 u120 120)⟩,⟨Z1023,Z2109,Z3854,Z1023⟩⟩,⟨⟨Z353,(R u18 Z1293 18),Z2647,Z3971⟩,⟨Z628,(R u96 Z1529 96),(R u62 Z3195 62),(R Z4061 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1903 u69 69),Z3620,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1081 18),(R Z2297 u61 61),Z3884,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z437 65),Z1343,(R (R Z2747 u119 119) u125 125),(R Z3995 u43 43)⟩,⟨Z656,(R u128 (R u96 Z1651 96) 128),Z3328,Z4097⟩,⟨Z924,Z1958,Z3738,Z924⟩,⟨(R u7 Z1132 7),(R u62 Z2339 62),Z3912,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1222 96),Z2488,(R (R Z3936 u12 12) u120 120)⟩,⟨Z539,(R Z1444 u124 124),(R (R Z2883 u55 55) u64 64),Z4024⟩,⟨(R u7 Z729 7),Z1746,Z3496,Z4128⟩,⟨(R u18 Z974 18),Z2064,Z3808,(R u18 Z974 18)⟩⟩,⟨⟨Z288,Z1268,(R u98 (R u82 Z2586 82) 98),Z3956⟩,⟨Z605,(R (R Z1499 u95 95) u125 125),(R u60 Z2969 60),Z4045⟩,⟨Z808,Z1854,Z3560,(R Z4162 u120 120)⟩,⟨Z1043,(R u98 Z2148 98),Z3862,Z1043⟩⟩,⟨⟨(R Z402 u71 71),(R u18 Z1306 18),(R (R Z2694 u120 120) u124 124),Z3976⟩,⟨Z633,(R Z1551 u126 126),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4081 u43 43)⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),Z3641,(R u82 Z901 82)⟩,⟨(R u18 Z1094 18),Z2309,Z3896,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1364 u59 59),Z2753,Z4002⟩,⟨(R Z666 u69 69),(R u34 (R u1 Z1666 1) 34),Z3339,Z4106⟩,⟨Z936,Z1985,Z3758,Z936⟩,⟨Z1156,Z2362,(R Z3918 u12 12),Z1156⟩⟩⟩,⟨⟨⟨Z184,Z1236,Z2513,Z3942⟩,⟨Z545,Z1464,Z2922,Z4029⟩,⟨(R (R Z771 u71 71) u95 95),Z1777,Z3510,Z4142⟩,⟨(R u82 Z997 82),Z2091,Z3826,(R u82 Z997 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1277,(R (R Z2616 u55 55) u59 59),Z3962⟩,⟨(R Z615 u108 108),Z1508,(R (R Z3013 u124 124) u126 126),Z4052⟩,⟨(R u96 Z815 96),Z1867,Z3589,(R u96 Z815 96)⟩,⟨Z1051,(R u98 Z2161 98),Z3874,Z1051⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1323 82),Z2710,Z3982⟩,⟨Z639,(R u63 Z1571 63),Z3317,Z4088⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z3670,(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),Z3901,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1389 u95 95) u123 123),(R u62 Z2762 62),Z4007⟩,⟨Z694,(R u98 (R u65 Z1692 65) 98),Z3424,(R Z4110 u120 120)⟩,⟨Z941,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3763,Z941⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2379 u112 112) u126 126),(R Z3922 u12 12),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z1248,Z2539,Z3947⟩,⟨Z554,(R Z1472 u61 61),(R (R Z2935 u59 59) u61 61),Z4036⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z1795 u67 67),Z3525,(R Z4146 u120 120)⟩,⟨(R u82 Z1007 82),Z2100,Z3831,(R u82 Z1007 82)⟩⟩,⟨⟨(R u7 Z317 7),Z1286,(R (R Z2641 u119 119) u123 123),Z3967⟩,⟨Z621,(R u62 Z1520 62),(R u60 (R u44 Z3087 44) 60),Z4057⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,Z3596,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1070 u69 69),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3880,(R Z1070 u69 69)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),Z3986⟩,⟨Z648,(R u96 Z1646 96),Z3323,Z4093⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3697,(R u82 Z914 82)⟩,⟨(R u82 Z1120 82),(R u48 Z2331 48),(R Z3907 u43 43),(R u82 Z1120 82)⟩⟩,⟨⟨Z497,Z1394,Z2789,Z4011⟩,⟨Z718,(R u98 Z1731 98),Z3462,(R Z4117 u43 43)⟩,⟨Z961,Z2014,Z3774,Z961⟩,⟨Z1189,(R u63 (R u48 Z2392 48) 63),(R Z3927 u12 12),Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
