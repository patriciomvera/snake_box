import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2576232 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087473688) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 6107521035) (lf 132507057627309)) (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899384334) (lf 133605092909203) (lf 205616325509174)) (node (node (lf 1677910035) (lf 14630559834) (lf 1677910035) (lf 1677910035)) (lf 8929061900174174208146) (lf 122610245001371) (lf 3244331)) (node (lf 10478164998020038606860) (lf 35738222010417) (lf 827491) (lf 3309923))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 1044931881915957384) (lf 13758980237) (lf 13577312604388730732592)) (node (node (lf 96216999387275) (lf 138550679928886) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688745) (lf 14832803989) (lf 1958111)) (node (node (lf 819738705199775878) (lf 16242221170) (lf 819738705199775878) (lf 819738705199775878)) (lf 3825655847) (lf 53332555767837) (lf 3359035)) (node (lf 123705863938201) (lf 1728707) (lf 16040648871) (lf 3482023))) (node (node (node (lf 40133852209159) (lf 12483584058) (lf 40133852209159) (lf 40133852209159)) (lf 129205167038635) (lf 5436448785) (lf 64329148555315)) (node (node (lf 7674638247921714299016) (lf 119859653066816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 999917328870719638) (lf 3457291)) (node (lf 1269787) (lf 35737953443865) (lf 123709890928797) (lf 3293509)) (node (lf 811043) (lf 1876181) (lf 16175145129) (lf 3416479))) (node (node (node (lf 10403029131) (lf 16107044899) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 1080987069898653896) (lf 68727329415221)) (node (node (lf 12013723795) (lf 15705071722) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 1008923978503880856) (lf 3408159)) (node (lf 102814874558603) (lf 35738222026781) (lf 193520556802128) (lf 3359067)) (node (lf 1876141) (lf 7047094345) (lf 1071985919098699946) (lf 119856431841296)))) (node (node (node (node (lf 1138823) (lf 10201374744) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 120410282221707) (lf 8855504637150434525356)) (node (node (lf 918828891648401546) (lf 102266795671606) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524477583) (lf 8929206032956583854226) (lf 68726792364093)) (node (node (lf 3691175955) (lf 133055537627226) (lf 3691175955) (lf 3691175955)) (lf 7852171315) (lf 999920078253867162) (lf 3408175)) (node (lf 990879889489084564) (lf 175926222979120) (lf 1876195) (lf 3309929))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 15906611405) (lf 132507057856689)) (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 5839151127) (lf 3195139)) (node (node (lf 31337759301653) (lf 133056611369066) (lf 31337759301653) (lf 31337759301653)) (lf 3691307031) (lf 68725718556701) (lf 3522875)) (node (lf 106113677861009) (lf 827465) (lf 127558517047462) (lf 3309941))) (node (node (node (lf 92918464454791) (lf 1597475) (lf 92918464454791) (lf 92918464454791)) (lf 129204361715851) (lf 7584096337) (lf 7718199347)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 15101255881) (lf 3277077)) (node (lf 6107144219) (lf 33539064422427) (lf 139103053717661) (lf 3342663)) (node (lf 1859747) (lf 4899528711) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 11476787339) (lf 16912449571) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 1728595) (lf 16443662549)) (node (node (lf 14161436819) (lf 16241942642) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 50033349713947) (lf 3522847)) (node (lf 120409073868939) (lf 68723570860077) (lf 15101321437) (lf 3539291)) (node (lf 30239724216359) (lf 1646791) (lf 68726792478765) (lf 128652524994576)))) (node (node (node (node (lf 1204363) (lf 133051108442136) (lf 1204363) (lf 1204363)) (lf 3825541129) (lf 1053954476615417994) (lf 1974511)) (node (node (lf 3154255887) (lf 117659958689846) (lf 3154255887) (lf 3154255887)) (lf 1071953480082866318) (lf 1745107) (lf 1711436585126035516)) (node (node (lf 5838921751) (lf 128657893703776) (lf 5838921751) (lf 5838921751)) (lf 7852236853) (lf 1810525) (lf 3162419)) (node (lf 1812127759) (lf 12953452704) (lf 16040927459) (lf 3457387))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 5436432399) (lf 1085498367919587504)) (node (node (lf 88520417992845) (lf 15369453626) (lf 88520417992845) (lf 88520417992845)) (lf 62126769446929) (lf 14430134471) (lf 3326211)) (node (node (lf 1261038683667218440) (lf 138554706460786) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12282380454) (lf 139103322218715) (lf 3408193)) (node (lf 1008894837687255184) (lf 1646787) (lf 62129453998121) (lf 3252619))) (node (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (lf 8633913990596238000266) (lf 62128917192721) (lf 133605898215603)) (node (node (lf 5570224147) (lf 14362894422) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 1761433) (lf 3244315)) (node (lf 3959644179) (lf 1414162721943142426) (lf 9298167940976811344028) (lf 3408207)) (node (lf 827445) (lf 118210990497927) (lf 131407546245323) (lf 10939924496))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 63228026183699) (lf 16980549845)) (node (node (lf 10182981059645553156114) (lf 123159664394326) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213615283) (lf 1558295504352788506) (lf 3260709)) (node (lf 1286173) (lf 35738221912093) (lf 15101304993) (lf 3408225)) (node (lf 96218610196615) (lf 15638077641) (lf 139104396091627) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 95667980976156) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 7315496973) (lf 1958063)) (node (node (lf 122891) (lf 15369420854) (lf 122891) (lf 122891)) (lf 35737416622125) (lf 1810645) (lf 16980541660)) (node (node (lf 118207768879239) (lf 15705350250) (lf 118207768879239) (lf 118207768879239)) (lf 134152566751380) (lf 53332555816989) (lf 3424567)) (node (lf 19193315342) (lf 680003) (lf 15637995687) (lf 3285391))) (node (node (node (lf 11208417415) (lf 11678277678) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 183623408467982) (lf 1990771)) (node (node (lf 114909770817677) (lf 138550948364346) (lf 114909770817677) (lf 114909770817677)) (lf 106114751783081) (lf 14430036119) (lf 3514795)) (node (lf 10805780629) (lf 35737953558581) (lf 139103053766861) (lf 3547567)) (node (lf 1335331) (lf 1745097) (lf 16175145129) (lf 3187075))) (node (node (node (lf 5033287691) (lf 15033720928) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 132506252353737) (lf 1099011914909499570)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 1843401) (lf 3391773)) (node (lf 6107389979) (lf 12550750362) (lf 15101321431) (lf 3277139)) (node (lf 1482915) (lf 1646665) (lf 131407411765419) (lf 105562780467216))) (node (node (node (lf 86321394720907) (lf 119858445107246) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 133605361361107) (lf 9298262528114529304756)) (node (node (lf 117108525703317) (lf 131955757547606) (lf 117108525703317) (lf 117108525703317)) (lf 133602945163411) (lf 121510733439131) (lf 3211559)) (node (lf 51131384569883) (lf 68723570745373) (lf 13060808269526108487714) (lf 3514795)) (node (lf 100617059360903) (lf 1663051) (lf 139104127639725) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 1384489) (lf 7181262859) (lf 139104127393965)) (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 1360112928808026126) (lf 133605361344659) (lf 2007273)) (node (node (lf 1677910023) (lf 15369715802) (lf 1677910023) (lf 1677910023)) (lf 1482805) (lf 120410684874907) (lf 3309867)) (node (lf 121506840682651) (lf 1441187618913452080) (lf 860261) (lf 3342691))) (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 14832771277) (lf 1657386792527724592)) (node (node (lf 96216999387271) (lf 105565599039546) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 16443416725) (lf 1949918)) (node (node (lf 963853893275631750) (lf 16912449637) (lf 963853893275631750) (lf 963853893275631750)) (lf 3825655831) (lf 68725987057741) (lf 3391803)) (node (lf 106113677893777) (lf 1859779) (lf 130857454813382) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 12885426211) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 6510223433) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 15101255893) (lf 3195149)) (node (lf 1946378259) (lf 11511056563710617616424) (lf 139103322218701) (lf 3342661)) (node (lf 1368227) (lf 1026937276964864194) (lf 15638012073) (lf 3473789))) (node (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 1008921229187940496) (lf 68727329169461)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 1794139) (lf 3440927)) (node (lf 120407060603019) (lf 68723839311931) (lf 23623114844) (lf 3391835)) (node (lf 1876149) (lf 7047028745) (lf 1941613) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 15369175064) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 129206375243915) (lf 9298226494919463764140)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (lf 131403519221927) (lf 7852433491) (lf 1711436585663037532)) (node (node (lf 5838659603) (lf 138553095848026) (lf 5838659603) (lf 5838659603)) (lf 4094107701) (lf 999920078253801626) (lf 3457327)) (node (lf 990879889489084556) (lf 1581232) (lf 1908965) (lf 3342697))) (node (node (node (lf 9597689991) (lf 10469810204) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 14832738445) (lf 132507057660081)) (node (node (lf 44533509398541) (lf 119859250413626) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446957) (lf 5839052823) (lf 3227907)) (node (node (lf 31337759301641) (lf 138554169589866) (lf 31337759301641) (lf 31337759301641)) (lf 11437233557518980268054) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 123705863905425) (lf 827469) (lf 130857454583974) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 1335363) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 6510223377) (lf 134706483716307)) (node (node (lf 1812111379) (lf 133053792796736) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 1843415) (lf 3277079)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 139103053652125) (lf 3424585)) (node (lf 368681) (lf 5839052807) (lf 1630362445917470762) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 50033618231379) (lf 16443662517)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 100617462112403) (lf 1558296054712647754) (lf 3178789)) (node (lf 837755303000948874) (lf 68723570860061) (lf 15101321425) (lf 3244381)) (node (lf 30239724199943) (lf 15638012103) (lf 68727060930605) (lf 131951059927056)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 1053962173196812426) (lf 16175194287)) (node (node (lf 139279) (lf 119858981978166) (lf 139279) (lf 139279)) (lf 1071953480082833550) (lf 14832804051) (lf 139104664527069)) (node (node (lf 84023517546404981246148614) (lf 131956428636256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12148170901) (lf 53332555817045) (lf 3309875)) (node (lf 157231907782670) (lf 1597507) (lf 15638225095) (lf 3506539))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 183623811153990) (lf 1085498367919390896)) (node (node (lf 97317584773263) (lf 128655343566906) (lf 97317584773263) (lf 97317584773263)) (lf 106114751783085) (lf 14430134423) (lf 3350935)) (node (lf 1261038683667202056) (lf 12282380438) (lf 123709890977949) (lf 3473729)) (node (lf 1008911880453062808) (lf 1679555) (lf 1621353596925313064) (lf 3309943))) (node (node (node (lf 5033271307) (lf 14630469667) (lf 5033271307) (lf 5033271307)) (lf 8633913991695749628042) (lf 132506252353741) (lf 134156727894226)) (node (node (lf 3422773267) (lf 14630469699) (lf 3422773267) (lf 3422773267)) (lf 7084346957107568115856) (lf 1843413) (lf 3277083)) (node (lf 6107127827) (lf 102816351084699) (lf 9298167940976811278492) (lf 3457359)) (node (lf 10773348927599370633250) (lf 13490512007) (lf 131407546245291) (lf 95667175669776))) (node (node (node (lf 15944059559947) (lf 11677491246) (lf 15944059559947) (lf 15944059559947)) (lf 1062946280693907596) (lf 102158438002440724053245970) (lf 16980549813)) (node (node (lf 86321931657363) (lf 14362124374) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 122610379350227) (lf 3309861)) (node (lf 33537051025429) (lf 68723839311917) (lf 15101206689) (lf 3440993)) (node (lf 11745435815) (lf 14027399305) (lf 132507057873101) (lf 10200834072)))) (node (node (node (node (lf 873787397950750854) (lf 100066027552796) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653513) (lf 14027432139) (lf 1974385)) (node (node (lf 3154239495) (lf 128655075131446) (lf 3154239495) (lf 3154239495)) (lf 62125695688749) (lf 2007253) (lf 16980476124)) (node (node (lf 118209782161559) (lf 16107044965) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 68725718605909) (lf 3522871)) (node (lf 157231907782670) (lf 811075) (lf 16040878279) (lf 3375473))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 1712209) (lf 7852679267)) (node (node (lf 114910844690577) (lf 12885450816) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 122609976631495) (lf 3547567)) (node (lf 10268876937) (lf 35737953558569) (lf 121510733389981) (lf 3178821)) (node (lf 319523) (lf 1876169) (lf 1908937) (lf 3219847))) (node (node (node (lf 2885902347) (lf 1335397) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 123709085524113) (lf 133605831098546)) (node (node (lf 12013707411) (lf 1597541) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 15101141145) (lf 3490077)) (node (lf 85232590957988797898440714) (lf 102816283967642) (lf 14967070935) (lf 3359063)) (node (lf 1417385) (lf 5436416071) (lf 1071986469458690250) (lf 9664225296))) (node (node (node (lf 112709673787531) (lf 123156980039726) (lf 112709673787531) (lf 112709673787531)) (lf 11142049619144025096206) (lf 133604958691475) (lf 942167)) (node (node (lf 954862087250813074) (lf 133055269191766) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 121510733373595) (lf 3309863)) (node (lf 51131384569877) (lf 95509714816837451367415836) (lf 16309379299) (lf 3539297)) (node (lf 12282355879) (lf 6107537483) (lf 130307900154029) (lf 102264782405656))))) (node (node (node (node (node (lf 548871) (lf 119856968712216) (lf 548871) (lf 548871)) (lf 3288670247) (lf 99740291233316286277107722) (lf 9298240007368016167116)) (node (node (lf 112711552966797) (lf 133052584837166) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 8043744303020015894674) (lf 1999080)) (node (node (lf 3691192343) (lf 128657491050586) (lf 3691192343) (lf 3691192343)) (lf 3825639475) (lf 999920078253867210) (lf 3326251)) (node (lf 720662262378037388) (lf 175926223011896) (lf 893029) (lf 3178857))) (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 15906513101) (lf 1657386792259289136)) (node (node (lf 79174434898054) (lf 12482797626) (lf 79174434898054) (lf 79174434898054)) (lf 62126769446959) (lf 1761367) (lf 3162371)) (node (node (lf 963870385950048390) (lf 16913309820) (lf 963870385950048390) (lf 963870385950048390)) (lf 3691405351) (lf 53332555702301) (lf 3473723)) (node (lf 123705863938193) (lf 598083) (lf 130857454813350) (lf 3539313))) (node (node (node (lf 9740205152083120300038) (lf 12886237248) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082649227) (lf 7583965257) (lf 7718330451)) (node (node (lf 7674638256168252850312) (lf 15369502784) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 1761493) (lf 3490065)) (node (lf 1946378251) (lf 11511025036863824265240) (lf 123709890863261) (lf 3211591)) (node (lf 1400995) (lf 1630279) (lf 1925227) (lf 3506557))) (node (node (node (lf 13624254603) (lf 16241279011) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 1080987069898653840) (lf 13724904574675183108148)) (node (node (lf 12013756563) (lf 16107724912) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3473695)) (node (lf 120409073885339) (lf 33539064504349) (lf 193520556802128) (lf 3473755)) (node (lf 1026919682631073954) (lf 12101532530700077023240) (lf 68727060930667) (lf 9664503824)))) (node (node (node (node (lf 1335431) (lf 128653061865496) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 129207314768011) (lf 9298240007367613317292)) (node (node (lf 1140973579) (lf 12214362166) (lf 1140973579) (lf 1140973579)) (lf 1071953480082866342) (lf 7852499029) (lf 1711436585663037500)) (node (node (lf 3691175943) (lf 15033213024) (lf 3691175943) (lf 3691175943)) (lf 7852204085) (lf 990912328639266970) (lf 3506479)) (node (lf 990878240020267148) (lf 1581216) (lf 1941733) (lf 3359083))) (node (node (node (lf 10134560903) (lf 15369207836) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 15906480269) (lf 132506789224625)) (node (node (lf 10035389090457605750796) (lf 123157785346106) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35737416572945) (lf 1540278906820018198) (lf 3260675)) (node (node (lf 1261021641035644936) (lf 133057014022256) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 100617327796375) (lf 123709890978005) (lf 3350935)) (node (lf 123708011454617) (lf 827477) (lf 130857051930790) (lf 3162487))) (node (node (node (lf 900812294652502150) (lf 1597603) (lf 900812294652502150) (lf 900812294652502150)) (lf 6862972516324592599178) (lf 7583965201) (lf 134706483716275)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 1761481) (lf 3424537)) (node (lf 32437539397643) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3342667)) (node (lf 827433) (lf 12027664485213765386246) (lf 1630362445917274154) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 100067235512366) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 63228026200147) (lf 139104664576213)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 133602945179827) (lf 1558296054712647706) (lf 3195173)) (node (lf 981870491076804746) (lf 35738221977629) (lf 15101321377) (lf 3318163)) (node (lf 10846928731713944436742) (lf 13490512009) (lf 110016382146554406048989228) (lf 133050571571216)))) (node (node (node (node (lf 1597579) (lf 10469269532) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 1679437) (lf 1958123)) (node (node (lf 3154255887) (lf 123157516910646) (lf 3154255887) (lf 3154255887)) (lf 1071952929991475342) (lf 16443416787) (lf 139104597410012)) (node (node (lf 100615582834835) (lf 133055940280416) (lf 100615582834835) (lf 100615582834835)) (lf 16443154611) (lf 53332555817037) (lf 3326259)) (node (lf 19193348118) (lf 581699) (lf 15638225063) (lf 3539307))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 183623811153934) (lf 1085498367650955440)) (node (node (lf 114909770817679) (lf 131953878499386) (lf 114909770817679) (lf 114909770817679)) (lf 97318524526737) (lf 14967038151) (lf 3449251)) (node (lf 10268893333) (lf 12282282134) (lf 139103053766869) (lf 3506497)) (node (lf 1008911880453062800) (lf 1745091) (lf 1974505) (lf 3342711))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 123709085556881) (lf 134156727894194)) (node (node (lf 5570256915) (lf 14631329882) (lf 5570256915) (lf 5570256915)) (lf 8855234388183685070992) (lf 15101239449) (lf 3293467)) (node (lf 3959644171) (lf 12550815914) (lf 9298167940976408625308) (lf 3490127)) (node (lf 1384611) (lf 14430036103) (lf 130307900334251) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 13087653934) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 120410953392339) (lf 16443416757)) (node (node (lf 99516339626131) (lf 15369683030) (lf 99516339626131) (lf 99516339626131)) (lf 102816619585683) (lf 122610379350171) (lf 3326245)) (node (lf 33537051025421) (lf 68723839311901) (lf 1013431976714698912) (lf 3473761)) (node (lf 100616656707719) (lf 1908937) (lf 132507057873069) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 14832738507) (lf 1657386792527921232)) (node (node (lf 122887) (lf 131953610063926) (lf 122887) (lf 122887)) (lf 35737416622121) (lf 1745045) (lf 139104597410012)) (node (node (lf 118209782145171) (lf 16108003440) (lf 118209782145171) (lf 118209782145171)) (lf 3825655859) (lf 68725718605853) (lf 3178809)) (node (lf 88521223381137) (lf 1630403) (lf 16040878247) (lf 3408241))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 6510223437) (lf 7852679251)) (node (node (lf 6493974569610265067656) (lf 13087801408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 118211661586583) (lf 3383707)) (node (lf 10805780617) (lf 35737953558553) (lf 139103053766813) (lf 3195205)) (node (lf 352291) (lf 1745101) (lf 1908905) (lf 3375485))) (node (node (node (lf 5033385995) (lf 15704342563) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 132505178546321) (lf 2007157)) (node (node (lf 14161191059) (lf 1876163) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 1843353) (lf 3522845)) (node (lf 102814874558611) (lf 35738222026805) (lf 123160269373654) (lf 3424599)) (node (lf 1482921) (lf 7047028807) (lf 1071986469458690218) (lf 13087408144))) (node (node (node (lf 95118293049483) (lf 11677769774) (lf 95118293049483) (lf 95118293049483)) (lf 1360113478899417126) (lf 133605361377491) (lf 942135)) (node (node (lf 954862087519248530) (lf 138552827412566) (lf 954862087519248530) (lf 954862087519248530)) (lf 6863008549520194945170) (lf 122610245066955) (lf 3326247)) (node (lf 10478020865789331144716) (lf 95509714830349899516968988) (lf 8929278099347788546210) (lf 3162467)) (node (lf 11745419399) (lf 7181279307) (lf 139104396091597) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155503644696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 129207314784459) (lf 9298240007368016167084)) (node (node (lf 774704907479523466) (lf 138550143057966) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524510351) (lf 8929188018558074372242) (lf 2072701)) (node (node (lf 5838675991) (lf 131956025983066) (lf 5838675991) (lf 5838675991)) (lf 4094074931) (lf 8191345281055680184474) (lf 3359023)) (node (lf 8117288054694580748428) (lf 175926223011888) (lf 958565) (lf 3211625))) (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 14027432077) (lf 132507057856721)) (node (node (lf 95667109314694) (lf 13087752250) (lf 95667109314694) (lf 95667109314694)) (lf 62125695688721) (lf 5839151175) (lf 3187075)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 3691405335) (lf 68725987057693) (lf 3506491)) (node (lf 123708011454621) (lf 696393) (lf 1071984269831225510) (lf 3277173))) (node (node (node (lf 84122371432583) (lf 548899) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 5436416017) (lf 7718330419)) (node (node (lf 7674638256168252833928) (lf 128655746220096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 14430150809) (lf 3522833)) (node (lf 3959660571) (lf 1531963) (lf 139103322218653) (lf 3293511)) (node (lf 1466531) (lf 5839069255) (lf 59930564976683) (lf 3539325))) (node (node (node (lf 10403045515) (lf 16241680498) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 1080987069898621072) (lf 16980549875)) (node (node (lf 14161240211) (lf 16241279043) (lf 14161240211) (lf 14161240211)) (lf 92487031319405306755432466) (lf 51133398212635) (lf 3490079)) (node (lf 120409073868947) (lf 68723570860085) (lf 23623114832) (lf 3490139)) (node (lf 1368103) (lf 14027399367) (lf 62129722712109) (lf 15369109520)))) (node (node (node (node (lf 1597575) (lf 131951596797976) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 981896882577490058) (lf 16175194347)) (node (node (lf 1140973575) (lf 13087719478) (lf 1140973575) (lf 1140973575)) (lf 8781442908838841073806) (lf 7852433429) (lf 1711436585662906428)) (node (node (lf 5838659591) (lf 15369764960) (lf 5838659591) (lf 5838659591)) (lf 4094074901) (lf 999919527894007962) (lf 3522863)) (node (lf 990879889489035404) (lf 12953452704) (lf 2007269) (lf 3391851))) (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 8707854109071898132620) (lf 1085498367919587536)) (node (node (lf 10035389090457605750792) (lf 12483076154) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446953) (lf 14967038163) (lf 3293443)) (node (node (lf 1261038683667218452) (lf 138554572243056) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 100617260679318) (lf 123709890977997) (lf 3375425)) (node (lf 123708011454609) (lf 11953940565911115726914) (lf 1908841) (lf 3211639))) (node (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 62128917192777) (lf 134706483585203)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 14430052505) (lf 3522841)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3359055)) (node (lf 827437) (lf 14430052551) (lf 1630361895557480490) (lf 9663963152))) (node (node (node (lf 13624369291) (lf 102266258800686) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 63228026216531) (lf 139104664576181)) (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 102816485367955) (lf 1558296054712582170) (lf 3227941)) (node (lf 981886983751221386) (lf 68723839311925) (lf 15101305041) (lf 3375457)) (node (lf 100617059377319) (lf 1712329) (lf 110016824868412175078228012) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 6241787981) (lf 16040943791)) (node (node (lf 3154239499) (lf 12214640694) (lf 3154239499) (lf 3154239499)) (lf 1450033) (lf 14295916693) (lf 16980541676)) (node (node (lf 100615582834823) (lf 138553498501216) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 68725987057755) (lf 3359031)) (node (lf 19193348110) (lf 614467) (lf 16040927399) (lf 3244397))) (node (node (node (lf 13355835527) (lf 11677319203) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 183623811121166) (lf 1085497268139327664)) (node (node (lf 97317584773261) (lf 133053390143546) (lf 97317584773261) (lf 97317584773261)) (lf 132503030849709) (lf 14967038103) (lf 3482023)) (node (lf 10805780631) (lf 100617260679318) (lf 121510733455517) (lf 3522881)) (node (lf 1008911880453030032) (lf 1679561) (lf 16175145161) (lf 3449251))) (node (node (node (lf 2885804043) (lf 15033172003) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 132505178579089) (lf 134156727763122)) (node (node (lf 5570453523) (lf 15033172035) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320592) (lf 1745049) (lf 3375389)) (node (lf 6107127819) (lf 12550815898) (lf 15101321435) (lf 3539279)) (node (lf 1417379) (lf 963880284776317062) (lf 130307900137643) (lf 102264245534736))) (node (node (node (lf 9887797121271134789642) (lf 117659421818926) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189349415) (lf 133605092925651) (lf 139104664330421)) (node (node (lf 99516339658901) (lf 128657222615126) (lf 99516339658901) (lf 99516339658901)) (lf 133603213631667) (lf 121510733439179) (lf 3162407)) (node (lf 51129237069837) (lf 68723570810909) (lf 1859683) (lf 3490145)) (node (lf 12282306727) (lf 15638012041) (lf 139104127639757) (lf 95667712540696)))) (node (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 15906480331) (lf 1657386792527921200)) (node (node (lf 385039) (lf 133053121708086) (lf 385039) (lf 385039)) (lf 26941189333009) (lf 16443482325) (lf 139104597410012)) (node (node (lf 118209782145159) (lf 16241279077) (lf 118209782145159) (lf 118209782145159)) (lf 31339772698647) (lf 68725987057749) (lf 3211577)) (node (lf 106113677893785) (lf 1663171) (lf 15235342503) (lf 3457393))) (node (node (node (lf 13745036271623) (lf 12482723875) (lf 13745036271623) (lf 13745036271623)) (lf 102815948431499) (lf 7583965261) (lf 7852679219)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 122609976533143) (lf 3178761)) (node (lf 720660063086346376) (lf 35737953542169) (lf 139103322218709) (lf 3227973)) (node (lf 417827) (lf 1876173) (lf 16175145161) (lf 3391869))) (node (node (node (lf 80396297311661228071944203) (lf 15704809578) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3288702989) (lf 132506252353681) (lf 68727329415253)) (node (node (lf 10403111059) (lf 15704342595) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 1646745) (lf 3359007)) (node (lf 120407060603027) (lf 35738222026797) (lf 1843297) (lf 3539287)) (node (lf 1482925) (lf 4899528713) (lf 1071986469458493610) (lf 117657408552976))) (node (node (node (lf 112710479093899) (lf 15369355310) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417102) (lf 120410953375891) (lf 712759)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 122610245066907) (lf 3195179)) (node (lf 10478164998020038606868) (lf 1581121) (lf 1876069) (lf 3195235)) (node (lf 12282290311) (lf 7181393995) (lf 139104396091565) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ce3f182a710f5 0x21c22f7c5850bdd 0x1f6249ac2a70562 0x24d649a87d3054a) (w 0xf0a49bc4490865 0x24413f493987de 0x24f63e486de9277 0x1f24397493f8e5e)) (q (w 0x250e0ac81949283 0x1cd239bc6bb0e6d 0x251637383890d72 0x168a4a3c1591159) (w 0x133c1e149498af6 0x252e3e48706899f 0x6644a6c93d0edd 0x1c863e48720929f))) (q (q (w 0x14124a8c9410e0d 0x106c49c495388fa 0x255e3e4879a92ab 0x1b12374c6bb0dd1) (w 0x91c14a46c58ef2 0x256e111835892b3 0x1c1c0cb827f0282 0xcd2383c6bd0dbe)) (q (w 0x257e08b895d83f2 0xe224b0c94b0f35 0x14644184963854a 0x1e843724965920e) (w 0xd8441849678e16 0x25ae07f833292d3 0x25b61cf83a30bb5 0x22724b7c159032d)))) (q (q (q (w 0x8b413f497183ee 0x71c17d801a92e7 0x1c463dc871092eb 0x25de0e982e50dd6) (w 0x1324bcc3630705 0xadc318497b805e 0x178c2f289070c26 0xa4403585de92fb)) (q (w 0x26064b3819692ff 0x1cba4c1c1050331 0x14c446649858e42 0x18ba4c3c8c11186) (w 0x12444aa49898be2 0x155c28585090aea 0x1dac3d8873e9317 0x1692295c52b075e))) (q (q (w 0x199c32b476b83f6 0xe1c49f8198931b 0x1efc3e08770931f 0x2344428801a9323) (w 0x265635e87bc9327 0x1cd44cbc7790eed 0x1d4a4cdc5651333 0xb341c847538f42)) (q (w 0x1d563bc8754933b 0x1ad438c499f8e1a 0x1b7e4ca86de8d6b 0x1cc238cc94d0ac9) (w 0x6a4cac7bf0f82 0x1d824d0c15f02c6 0x26963b789a38f92 0x1c8a4d3c6b90e4d))))) (q (q (q (q (w 0x26ae37089a98f82 0x22aa4d3c9a70ecd 0x268645388411342 0x215646a88550035) (w 0x26840b2815d02c2 0x26b64d187bc9343 0x26be43588ed0035 0x211645e88450035)) (q (w 0x216642c88d90035 0x210645388410035 0x1bd41d786b30e85 0x150c29f83c29363) (w 0x131e26384ce8a7f 0xe1a267c1fb0519 0x1adc38549b39332 0x1ccc4dac2810e17))) (q (q (w 0x16342c78696936f 0x5400c816a9373 0xe7c1d085049377 0x1c5e3e48716937b) (w 0xb741a649bf8e5e 0x16342c786949383 0x1d763db875c9387 0x1e923adc7c90eb5)) (q (w 0x222a4e2c6250d76 0x272645f89c78cfe 0x20f6447883d0035 0x22824e5c6bb0e1d) (w 0x7ec19b49cd8cfe 0x274629c83c2939f 0x1efa3adc75b0edd 0x1ae437349d38f82)))) (q (q (q (w 0x1c7c3dd86ec93ab 0x1ae4386471f83a6 0x79235cc6e70502 0xeba373c8f510a2) (w 0x21ac0f248518e76 0x1acc37a486b924a 0x19c14a46b383a6 0xe2c13383548deb)) (q (w 0xd5c036835493af 0x276e4a5876e93b3 0x277e2b289dd8502 0x278643d824510b1) (w 0x13024f1c5fd0c5d 0x177a4f2c39d0742 0x19ec46549e7848e 0x19fc44a49e9917e))) (q (q (w 0x27b6160838a93d7 0x17724f7c6670ca9 0x26dc1c349f18af6 0x27d60fd829293e7) (w 0x1dbc4fbc7c90e9d 0x1d8a4fdc43713f3 0x15ec32d49fd8f82 0x28062da892e93ff)) (q (w 0x10dc501c7530dc9 0x281e2da88f8940b 0x28260fd86190b55 0x20d2505c1fb0529) (w 0x22da506c36306c2 0x221a507c83306c2 0x16b2508c81906ea 0x662509c39d0746)))))) (q (q (q (q (q (w 0x1c7c1a24a15928a 0x91437a83588e3f 0x21d400d46f58d42 0xc4c07e4a179072) (w 0x286629d818681fb 0x286e414814911fd 0x28762c4858f0ca5 0x66250fc2450521)) (q (w 0xd52510c28112ce 0x163c3424a2385d2 0xbd41994a258b16 0xfd431a4a27822a) (w 0x1adc3cf4a2987de 0x245c28e88fe9457 0x1f243c64a2d9052 0xdac116834e945f))) (q (q (w 0x28ce15183889463 0x28d603180690179 0xd5a51bc9410f19 0x16343054a3985ea) (w 0x28f64c2834c9477 0x1bac51fc7b90d49 0x8bc520c1d3000e 0x8b41414a43844e)) (q (w 0x9fc4a88386948b 0xcbe16e832e948f 0x1a9635386a5000d 0x1a9e35e878d0b95) (w 0x1a3235ec9d30f39 0x99c128478d8cba 0x1c8c3e087089493 0x292e4c2834e8e47)))) (q (q (q (w 0x1ef235dc6bb0e51 0x1bc2f047298e42 0xfc42314a4d80da 0x1782527c6310c66) (w 0x1d3a528c06900d6 0x1adc399474f92ae 0x255e24f854e8d6f 0x274235bc6b70f3d)) (q (w 0x2746282879f8a6a 0x1e42529c1670a11 0x295639287918f42 0xd3a52bc22d0b99) (w 0x1f043c74a5594aa 0x296624a84868f1f 0x9fa52dc5e30d35 0xe84287496192c2))) (q (q (w 0x19c434c4a5d873e 0x298614b862294bf 0x1faa531c6351191 0xa94532c8830546) (w 0x24d45324a6784ea 0x29a62f2869094cb 0x188a535c47d0a1d 0x14bc1e14a6d8bca)) (q (w 0x29c61b5881e94df 0x29ce01c803d0981 0xb6a53ac4990785 0x13641e14a7783be) (w 0x29ee11688a294f3 0xb5a537c52d14dd 0x1c3a16bc2d903b6 0x1fd400d42d9938a))))) (q (q (q (q (w 0x28fc39d470f9002 0xfc3fac3af000e 0x4c407780ed0086 0xb84520403f825e) (w 0x75400d404385be 0x75622c83c281db 0x1a1222cc2f7066d 0xbdc1ad49c58b5e)) (q (w 0x26c64d881d2947f 0x1a5253ec61511ed 0x53c4124a7f8936 0xfa41eb4a8191de) (w 0x26ce4d985629507 0x15462a883bd0aa5 0x1e8a2a9c4510acd 0xbdc1994a858ef2))) (q (q (w 0x2a2624f8652950f 0x1a62545c4790a12 0xfa42604a8d8a62 0x21b404887d4951f) (w 0x27c630a89f09523 0x158a549c2bf0521 0x2a5e0ca8a95929a 0x2a6628281410a22)) (q (w 0x2a6e287841d0a11 0x196a54ec1070329 0x1f043704a9f85ee 0x2a8e4d581969543) (w 0x15d2552c363069a 0x1fd2553c1af08aa 0x16aa1fdc3fb0802 0x194a554c3f107ce)))) (q (q (q (w 0x26ac1a74aab8af6 0x2abe0a38a9d155b 0x1424282806f0821 0x2ace1ba83849563) (w 0x1582305c4290c15 0x2ade21a8ab593f2 0x17942e44ab98892 0xc41f6804c9577)) (q (w 0x2af62da863487db 0x67c1c64abf8d42 0x1d8e55087629583 0x2a860ac84ef1286) (w 0x2b0e26d84d50785 0x75253cc4d314f1 0x52427741d588a6 0x9bc3054ac587fe))) (q (q (w 0xf0a305c6350c5e 0x2b1e51486310c02 0x159a564c31506a9 0x2b360cb8acb929a) (w 0x652567c0930896 0x11d42074ad1828e 0x132569c39f0786 0xae06380c30056)) (q (w 0x158a56ac51709dd 0x2b662768ad7934a 0x19523bbca850eed 0x11243114a8585ee) (w 0x2b76224856495b7 0x2b7e2b389f90865 0x2b8621a8a030331 0x1872571cacb0329))))))) (q (q (q (q (q (q (w 0x16e42d24ae58892 0x11244414ae783ee 0x2bae334865295d3 0xeba576c1f50669) (w 0xf42d247438e86 0x2bc62bd8aea95df 0x1a42579c64d0661 0x10ec2b24995932a)) (q (w 0x2bde4c8868a95eb 0x93257cc24b12e9 0x65257dc2fd0022 0x1cdc5594afd929a) (w 0x1ce438d4aff8ef6 0x2bfe57f85628e37 0x1582580c36b0699 0x2c1630e8b038eee))) (q (q (w 0xd544374b078892 0xe2a585c36b1613 0x25340cb4b0d859a 0x7dc57c8afa929b) (w 0x16f42d185a5007a 0x196c2f0831503ca 0x17ec2bd86150ca6 0x20e457883c3083e)) (q (w 0x159257cc87510fe 0xd8c5844afb934a 0x2c3e08881949613 0xebc3be87b90e75) (w 0x2c4630786a28e77 0x1a8a589c0e30665 0x9342f04b158c2a 0x107c2fd8011162f)))) (q (q (q (w 0x2c1a58cc3c3090a 0x12ec2d18b1b8b5e 0x2c640718a86963b 0x124430a857b090a) (w 0x2c6643b867f10da 0x20e42718517163a 0x2be42f1887510fe 0x169258ec6150af6)) (q (w 0x195258fc5bd03ee 0x794590c66b05da 0x19fc2fd886d163e 0x11f423c88770786) (w 0x2be443a887f1072 0xf0a591c6150af6 0x2c62592c5f70922 0x21d457c8b230ab2))) (q (q (w 0x21ea58cc83910fe 0x2c944438b19163a 0x21fc58a8b2310f2 0x2c664418af910ea) (w 0x1f2458ec76f15b9 0x1cfc1d747c98ec2 0x1f043b88adc8e7f 0x1af434547bf8f7e)) (q (w 0xf41eb46bd8c3a 0x2c5a591c5a30b4a 0x8042d64b17881e 0xbc458b800907ae) (w 0x2c8c2dc81e505da 0x125432a86150af6 0x17cc1e1847908ee 0x21fc41c8b190bea))))) (q (q (q (q (w 0x2be62bd8af910ea 0x177a58bc6670d29 0xd4258cc22307f2 0x11c05f4b2582b2) (w 0x101c2978504964f 0x15d40d287d29653 0x195a595c43b089a 0x13ba596c66b05da)) (q (w 0x1d041d74b2f82b2 0x112c0498ab68e83 0x2cce4fd85669663 0x143a3b3c7790ecd) (w 0x25043b04b3582d2 0x14d434a4761870a 0x176c038840e9283 0x1a544434b378bba))) (q (q (w 0x2c8a59cc5110a2e 0x194c43a84cb0d06 0x1a3a59dc57b0c2a 0xd8c1a58b3d8e52) (w 0x9041c5886f10e2 0x20e42de81e504ce 0xb7432e822310fe 0x12d45914839862a)) (q (w 0x221c28b88390b46 0x27c432d86530d36 0x21e420e8b3b10f6 0x21d457883c3080e) (w 0x2be42bd85db10fe 0x20e630a86a30c2a 0x65a578c5b50c5d 0xcf41c44b3b8126)))) (q (q (q (w 0xccc01c8330967f 0x24c50281969683 0x2d0e04987d2940b 0x3f24bdc21712f5) (w 0x71c18040fd81b6 0x8060e182008603 0x19e2242c3a10909 0x7242be46798b1e)) (q (w 0xf5e1ce83d68afb 0x122217fc1c705fd 0x71412644898742 0x9460e28250849b) (w 0x103a127c1c5049d 0xe84243440f873e 0xbf60e382fc890f 0x1822129c1c504a5))) (q (q (w 0xe7c20846098b1a 0x104e1cf84128823 0x18324aac39f12a9 0x1634302460d8b1a) (w 0x181e2c686068c0b 0x2992535c55b14d5 0xe8452c4a6586fe 0x29260e28a4894b3)) (q (w 0x8d2541c39d1505 0xe541e64235837a 0x10161cb8404879b 0x16ca11bc1bd046d) (w 0x161c33245b38b06 0xb9e0df82e68ccb 0x17b2172c1bf05c9 0xe6423945ed8b0a)))))) (q (q (q (q (q (w 0x8ce0de823288e7 0x15e20f6c1bb03d9 0x45c57641c18382 0x25de0df89768af3) (w 0xfea521c1bd1485 0x1abc00343fb872e 0x1ac635880068d5f 0x1a354c6a9000d)) (q (w 0x1ab400346ab8d56 0x17e360805e800f 0x74a356c6eb03a5 0x1bbc0e946c18dda) (w 0x1bb637881d28dd7 0xeba0e9c6f303a5 0x1d2c1f243af8e7a 0x1bbe3d7868087cb))) (q (q (w 0x1a02378c7b30d01 0x1eb434046f38f6a 0x1b663e086d88d03 0xf92366c7b70d99) (w 0x1e8402f43e58f6e 0x1b6e3bc86da80bf 0x1b3a363c7390d8d 0x1ce436e46cf8e72)) (q (w 0x1ce63dc877c8dbb 0x1a0237bc7b90ded 0x1eec3bf46818f72 0x1b0e3dd86c28e7b) (w 0x1aa237fc7bb0dfd 0x1eec36046a98f76 0xebe3dd83ae8d83 0x1baa355c7b10d55)))) (q (q (q (w 0x1ec439f46eb8f62 0x1e3cc80068e7f 0x1b52376c7990dd9 0x1db43a346d58eda) (w 0x1abe3b686ae8e8f 0x1bf23a0c76d0e81 0x1cb438246fd8e5a 0x1c5639687148e0b)) (q (w 0x6a358c72d0d61 0x76400d41c38386 0x7260e4801a83b3 0x6a0dcc1b90035) (w 0x71c00d41c5838a 0x75e0eb801a838f 0x6a396c84b0035 0x219c00d474b90b6))) (q (q (w 0x1de6431801a8edb 0x6a3bec8170035 0x1f4400d477f90be 0x3600681e48037) (w 0x792009c01303c9 0x21340f24017802e 0x16041cd81c083cb 0x15f62c4857c8383)) (q (w 0x6e20e4c3a30391 0xe4c39641b99092 0x1d2e46d874a8e5b 0x1db20f2c8dd03c9) (w 0x23943bc476d91d2 0x1df6411877c8ef3 0x6a3bfc8e10efd 0xccc100401b8fba))))) (q (q (q (q (w 0x3a41eb85ad0432 0xef4242800b01c6 0x15642ab8b23081e 0x18542ed8071162a) (w 0x2be441c857b13e2 0x27f43a8479990ea 0x1eb64d4834c8f43 0x250a3d7c14f1601)) (q (w 0x1ece3d287b18dd2 0x1ed61a687290d19 0x1ede009800d038d 0xe123dcc3ff09e1) (w 0xffc55047bb86c2 0x1f46036824e8f83 0x173240bc0e706ad 0x1adc311484b8692))) (q (q (w 0x1d8c0cb484d870e 0x1c4e357871290b7 0x2b4440c81a51685 0x1b8242fc1070332) (w 0x124c54447ad8f5a 0x195424a865a90c7 0x219e5018196892b 0x184435148dd8872)) (q (w 0x28ea576c8831513 0x2c06317863504de 0x1ac25a1c76309e1 0x2d160cc810f0216) (w 0x13ba5a3c3730d65 0x14740a78691135a 0xf1c3fa4b4986d6 0x1adc1c34b4b8796)))) (q (q (q (w 0x14745624b4d86c6 0x21fc43a8a78969f 0x2d4e515862296a3 0x26541c34b55889a) (w 0x21b417b8b0a932b 0x173433f86910446 0x2d243c887bd10de 0x147456287651346)) (q (w 0x38c2424b0b87fe 0x182e2da860a9693 0x21dc58585e315e1 0x2d5e2bb8aba9617) (w 0xcd25acc0e90909 0x1ac43c14b5b83fe 0x2640808b5d8382 0x65c0ca8abb013a))) (q (q (w 0x1da43b286e90f22 0xffc28e8149158a 0x11540d2857496bf 0x24c5704b618a8a) (w 0x15145958b610fa6 0x21dc0838b5f1032 0x21cc26e84cb0fee 0xffc4418639106e)) (q (w 0x2b863cc8b511102 0xe32595c1410315 0xe1a5afcae10ada 0x5041ab4b63852e) (w 0x19525b2c6e9153a 0x2aec2bb8b230d06 0x21d417b8b650f2a 0x82c4bb4b6590ee)))))))) (q (q (q (q (q (q (q (w 0xe1406b83090452 0xd3c278868d070e 0x27f44e9872f069a 0x250c370893d1352) (w 0x2d94437815906c6 0x2d7c438867f10da 0xffc26e87f7020e 0x2b84350855910ee)) (q (w 0x18e443e88830bca 0xd3a06bc7991102 0x2a2406b4aa39546 0x5c0068a1695c3) (w 0x11a432b4b5f8026 0x2d9e374819896cb 0x2a725b4c2231591 0x17243ca86e91656))) (q (q (w 0x1fdc2f1842d0aee 0x16d426e862f1646 0x21dc1ff8b0b1032 0x2b842ac856d0ad2) (w 0x21d406b861108a6 0x35e3cc888116a2 0x1a62570c44d0c45 0x2cae2a18b0b8cce)) (q (w 0x35e5a880d7110e 0xd5c1aa86030fa1 0x219c21a4b6b8d36 0x219a5b6c09310cf) (w 0x2a725b7c093089a 0x16541984b718292 0xb741994b738d0a 0x178c14b899496eb)))) (q (q (q (w 0x26562da862f0c6a 0x5a419881ff142d 0x47c50b4b7785ee 0x5944374b79823a) (w 0x2acc1c2881906c6 0x15ce2b9838c96f7 0x188c5bec2970715 0x220c2268b7f8bca)) (q (w 0x1b9451586a30c22 0x1fdc08380930332 0x1f4c2b98575035a 0x22042978557154e) (w 0x2e060a08a9c8ae7 0x1ba45c084dd0fed 0x29942f286230f4a 0x106c229850b1106))) (q (q (w 0x155c440843b08aa 0x26c25c0c8870a5e 0x1a443468229091a 0x21bc1e38363069e) (w 0x20dc439887d16ee 0x2dec19f83410282 0x274c3ae872f095a 0x1b84371893d1352)) (q (w 0x120c0a08107153a 0x2dde282850b08d2 0x15dc346865d0ca5 0x274c0d28abb1422) (w 0x2dbc37087d30f1e 0x155c54d8141153a 0xd5a508c8870bca 0x12344284a9d85ee))))) (q (q (q (q (w 0xd8c348868d0e72 0x2aec25681c1078e 0x1b8c3c789d30eba 0x21cc43e885f0dc2) (w 0xf1e08385e5082a 0x140c1e38a9d10dd 0x2ddc1fc8a1108d2 0x220c2f2867f10da)) (q (w 0x221c20a88810c72 0x2a242ab852f0aea 0x21c45c084dd0fee 0x2c2c44385570ae6) (w 0x21e429784cb10ee 0x35e5a8879901ae 0x1a3a1e3c3d50981 0x11c41fd450393a6))) (q (q (w 0x15ce1e2843287f7 0x29823ccc67b10ed 0x9ac306485f8bc6 0x1872530c5e11423) (w 0x70a5a8c6950bc6 0xb744b54b77806a 0x2e060a38b3a96f7 0x1eba5c1c5e50c39)) (q (w 0x1474324863d167a 0x2cf60a081948f5f 0x2e161fc81410a15 0x18925c3c3f90a09) (w 0x13b25c4c3890d6e 0xe3a5c5c1490a3a 0x36407d4b8d852e 0x13025c7c18f0316)))) (q (q (q (w 0x21fc5af4b91806e 0x2e4e01283cc96bf 0x2e562248435126e 0x1d223fac09d0fe9) (w 0x11c402a80250d62 0x13bc49b8435172a 0xf0a5cac44909d6 0x1a6c5cbc5490a96)) (q (w 0x21fc43a81491032 0x13aa5cdc4ef1733 0x185423485db07f2 0x10ca5cec8390af6) (w 0xcd25c9c4351726 0x126453f4b9f83ee 0x1dbc4d18b9a94ff 0x17943454b9b8ac2))) (q (q (w 0x17b63cb85ec9743 0x18445d1c5b70b45 0x11a42764ba5879e 0x2ea61e785a2974f) (w 0x2eae1f583e70c5d 0x2eb631983f10c61 0x2ebe1ea81ff0b59 0x18d24a4c6151291)) (q (w 0x3545ae4bb185a2 0x13ac2e48055004a 0x28bc219843509de 0x15843b789f71346) (w 0xe9c5c94b5d87fe 0x1aa43ac874508e6 0x15401280d5000e 0x10cc21a84ef09d6)))))) (q (q (q (q (q (w 0x15843b789f71346 0x2e4e2bd85da81ab 0x843584bb38c2a 0x8621b843300b2) (w 0xe3a5dac41f0821 0x101c2ed4bb78346 0x58c50b4bb98be6 0x156c282850b08fe)) (q (w 0x2ef616883909777 0x26225dfc421017d 0x47c1e349898c1e 0x2f0e359878a9783) (w 0x2f1634789910ac5 0x1a925e3c55b1511 0x10342864bc9809e 0xfe421a4bcb82d2))) (q (q (w 0x16b41f585a4979b 0x3fc3748194979f 0x2f4e1b089b297a3 0x15ec5c9841d166d) (w 0x2f5638c8194966f 0x2f5e1f783f51311 0x92c5ecc16106b1 0x142c073848697b7)) (q (w 0x14bc2038b2917bb 0x15d2297c557077a 0xf142d14bdf83aa 0x5044e04be18b5e) (w 0x205a5f1c5090cae 0x904306481781d2 0xd625f2c5e10bb6 0x130c5ef4be78482)))) (q (q (q (w 0x16dc58044c38ab2 0x2e2a5f4c3b70c22 0x10442854beb93fa 0x2fbe17b833097db) (w 0x1eaa5f8ca030869 0x14dc1e14bf38d66 0x10a45084bf58a76 0x1a12508c5db0bc2)) (q (w 0x274c3478bf78cba 0x265421d85650ee2 0x1bac3808234932b 0x26562da899497f3) (w 0x2fee21a874f0c45 0xdac2b289910d21 0xf41004bfd8a4e 0x30062fe869497ff))) (q (q (w 0x168a601c44915d9 0x182a5ffc5a517fe 0x3016441860b8c22 0x301e43f843b0892) (w 0xf645fe8bf51031 0x1c0420185b30466 0x1bac55d85cb0f16 0x974330863b0d66)) (q (w 0x188c3458691041e 0x21fc43a85e50c3a 0x1dbc517883710fa 0x1dc44e987751456) (w 0xf0a604c5110aca 0x13141e145bf8b7e 0x16ec5d44c0b899a 0x168c1f48b229753))))) (q (q (q (q (w 0x137c26b83c2981b 0x2c542ad8798981f 0x1fd2608c879110a 0x108c49c47f58132) (w 0x17cc31749398932 0x2f765ee85049827 0xe1260ac5f90d35 0x57c2844c1786c6)) (q (w 0x102450b847f1833 0xe1a5ddc55b1776 0x2f1c6064c1b86c6 0x21d42be86110b6a) (w 0x12c45c38ade978f 0x1a2a5c3c55b078a 0x2eec40c852717ee 0x16bc5c385a903fe))) (q (q (w 0x21dc436861d1816 0x19ec33e8a2b13a6 0x21d42b387750ee2 0x1794224888710fe) (w 0x15f44428bc71106 0x21e4443888110ea 0x18ba5ddcc1110f6 0x131428285fd12aa)) (q (w 0x3034258855b1816 0x2f1e30885b50b46 0x2d4260ec4490acd 0x1a125a8c5af0d06) (w 0x180c34d4c1f8ce6 0x7dc60f8b5f1843 0x302c5c38b510b52 0x19ec33e887710da)))) (q (q (q (w 0x112460e87751456 0x21fc43a8bc71106 0x21ec43c88851776 0x2eee60888750afa) (w 0x22046038c091809 0x21d443f8939110e 0x302c43b4bc7910a 0x2eec5e385390cf6)) (q (w 0x221443f88751822 0x1a625ddc87b10f2 0x39417f4bc78ce6 0x301e1aa8c0586b2) (w 0x1e62604c5af0b45 0x22145dd87998996 0x304651c8a169777 0x1892611c2e906ad))) (q (q (w 0x156458a4b4d969a 0x18ec5178aba984b 0x179430e86bd0f36 0x16bc2da88830892) (w 0x145c44083ff110a 0x56411946bd9776 0x168c21d8572984f 0xfea2b9c6110c5e)) (q (w 0xc2c07843fb88da 0x3fc0a48131025a 0x6441c0813081e3 0xf7c347838b10e2) (w 0x13ac2198b950c7a 0x20dc4398ab915aa 0x27dc3bd86cf0cf6 0x1dc44e9876f1346))))))) (q (q (q (q (q (q (w 0xa5c28b84490ac2 0x30ae2ca83349853 0xfe458a84b70bb6 0x178c51586251852) (w 0x11242b08b050eea 0x1af42da86151106 0x21b45dd85170b5e 0x21dc26887f70cfa)) (q (w 0x3c235ec8850cf6 0x1a3c364885107be 0x11c400386a50982 0x154234863d08da) (w 0x2b5427583c5004a 0x268c4e98433086a 0x1dbc3b886cf13ee 0x21cc43e85610ef6))) (q (q (w 0x19ec43b8517106e 0x12e4174833281e3 0x26cc1b185a310de 0xa5c1678b5f0afa) (w 0x18bc31a82c90be6 0x21c443a887f1816 0x1f4c364c6111762 0x10ec224844b1106)) (q (w 0x21bc5ed8c109853 0x5240ac81411032 0x16ac56a857d03fe 0x3c435084b50b46) (w 0x21b433d887710ea 0x1dbc4d188850cfa 0xf92078c5170ac2 0x1bac02083c90b62)))) (q (q (q (w 0x8d438086ab0e7e 0x1a3c1a885eb06ce 0x11c432484e90d16 0x21cc43e863d08da) (w 0x10620083ff106e 0x22021e4c3631365 0x2d7a1f2c3ff162a 0xcd419981f705d2)) (q (w 0x1006125824116f2 0x1a2c43785e30bbe 0x19ec43b863d0082 0x18541fc867d10da) (w 0xd62020c3ff1102 0x5040ac886f0802 0x220c22b86c88803 0x13b459d80410fa6))) (q (q (w 0x3c41ff88810802 0x1ba435d89a313a6 0x1dec3b787710ee6 0x1fdc35e8c290ac2) (w 0x21b460584d1082a 0x145c33d867d10ee 0x22145dd887f10ea 0x173c3818c268083)) (q (w 0x15423886450d5e 0x10cc27784eb004a 0x1dbc4fb89a3145e 0x2ae458285610bce) (w 0x3c6224883710e6 0x3c4200c5110d31 0x16d44418b151102 0x221c5dd85af0d06))))) (q (q (q (q (w 0x11b6442887b0082 0x268c21983dd1729 0x1584078876f13ee 0x3c633d883710e6) (w 0x7dc2d484b90669 0x144434d860316be 0x307c43a887f1816 0x27dc2fe857289d3)) (q (w 0x1584078876f1106 0x302c33e886d09d2 0x21d443f867b10ee 0x220c30889e281e3) (w 0x15f4078843b0892 0x2eec2368b151102 0x302c43d8041110e 0x21fc442867b10ee))) (q (q (w 0x10a45cd40f190ea 0x1dd45158b510a22 0x16d444184490ace 0x133443a887f1816) (w 0x13a62888c1488db 0x158c2b9c9a509dd 0x17dc5af8b9909d2 0x168c2d5857d03ee)) (q (w 0x1a8425a846d183e 0x1044438bbb01e2 0x302c33e886d10f6 0x21dc266887510fe) (w 0xf94078c8850cf6 0x29c06043e59776 0x99c12182691272 0x7dc0ff8b5f182a)))) (q (q (q (w 0x30ac60f85ab12f6 0x12dc5cc8acf0fa6 0x176c2ef83e5096a 0xffc44086150bee) (w 0x133426880f107f2 0x19f443b886d1816 0x221443f88750cf6 0x21ec02088871776)) (q (w 0x3c601d8a828083 0x102121c1d51825 0x220a020c8850f32 0x2be42da8b9d0f92) (w 0x11b61fa851707cb 0x11b443c84071765 0x20e457c84910786 0x11b643f887507ea))) (q (q (w 0xfa460684b11071 0x21d44a4857b0c2a 0x11b6020846d09d3 0xd522d8c43b0c65) (w 0x196a2f3c2f70482 0x11b444346458906 0x2ce41f2446d90f6 0x199c27483f515f2)) (q (w 0x1e7c58b43e590f6 0x21fc43a8af909d3 0xfa41fa89488d7b 0xf9443c86bd0d93) (w 0x2ba21f2c04108da 0x20dc43980d50b6a 0x11242f28b0488db 0x1af42da88828d7b)))))) (q (q (q (q (q (w 0x145c440873f8b5e 0x1e6633586848ee7 0x18d416482cf16be 0x112c44187d30c22) (w 0x21cc06a843b0892 0x3560208639106e 0x3523b0c3630ec1 0x145c44083ff094a)) (q (w 0x17945ae40d58ee6 0x26523b9c5170892 0xfbc5f447c986c6 0x138c2ae8a888fef) (w 0x18e444087731106 0x3540208873106e 0x35643d83e5110e 0x1294342840108d9))) (q (q (w 0x199c44083ff0c72 0x129c275446d8082 0x1dbc4fb89a3126e 0x220c20084490ac2) (w 0x11b443b86850b6a 0x21ec02080d50cce 0x3561f2888107fe 0x16ca200c5e30d2d)) (q (w 0x1e9c3c38665074e 0xc4412e86ed0d82 0x188c3458691041e 0x1dd43b88a2b13a6) (w 0x11242f286bd0ac2 0x4140ca43118c72 0x10a420f8504874f 0x21f41888aec88db)))) (q (q (q (w 0x1042ad8881106e 0x1dce29c8b168d7b 0x302c23686bd110e 0x21fc43a847d0ab6) (w 0x2c244d946bd8082 0xa5c163826710e2 0xcc40fb8b5f158e 0x1a14334866b0c9a)) (q (w 0xc444418611181a 0x20dc43e887f10ea 0x1cfc33f886d0082 0x21e435e8877110e) (w 0x21ec1f2888101aa 0x11242f18b048623 0x16d43cf8883162e 0x21fc43a85af07ea))) (q (q (w 0x21ec18886670d0a 0xc4602080d510f2 0x2e1c57180ff0981 0x300c2ad85090282) (w 0x70235ec47d0ab6 0x45c5ad473b8e76 0x159a41bca170e7f 0x21be3d18839932e)) (q (w 0x11242d7887d8c3a 0x22042f2887b13c7 0x20dc2704ae987ca 0x14241db816302be) (w 0x20de33488751562 0x440af84110a19 0x2bb62708123076e 0x285c0428163030d))))) (q (q (q (q (w 0x45409a81370786 0x7fc5af8aed09be 0x1934199833103ee 0x19a441b86a1181a) (w 0x21fc43a8b2d0d0a 0x1af443b867f10da 0xc4428885271032 0x1041f280d510f2)) (q (w 0x48a41bcae910f6 0x142c20483c309be 0xcc40ff8a1702c6 0x193c60686a10666) (w 0x124424186850c96 0x21b443f8875106e 0x206435e88770cfe 0x21e418885110a4e))) (q (q (w 0x2ba443d804101aa 0x4dc136818e906f 0x2d7c5768ac7026a 0xccc19881f703fe) (w 0x2cb434286690c9a 0x303433f886d10fe 0x20dc44185b50c22 0x149c40c86bd10ee)) (q (w 0x35443c83110a22 0x21d4020887b07ca 0x192c34243e5910e 0x16d43088c0d07ca) (w 0x221c35e88371106 0x21e443d804110ea 0x356188851101aa 0x11f42ad846d1815)))) (q (q (q (w 0x11244378b5087cb 0x199c34285b51106 0x21ec188851101aa 0x11245c140d58082) (w 0x19ac17886568623 0x302c1f287728d7b 0x1dce2ff869687cb 0x20663298b590ca9)) (q (w 0x10406a84d901ad 0x35600481208083 0x303a06bc5f30785 0x9ac12648378bfa) (w 0x21fe52f83c290eb 0x220e0cb81451689 0x142a443c7770c45 0x3fc0cc4ae997ea))) (q (q (w 0xaac15786b295db 0x2c16088819895f3 0x187a584c30512ed 0x1a141c585af052e) (w 0x2d460d1838c9673 0x1ea63a087a90cc9 0x19925acc41d14e9 0x59c2874b5d97e6)) (q (w 0x107c3174b5f8906 0x2f5c53f83c296f3 0x2de45804a7f8be2 0x2e0e2418c1896f3) (w 0x29025c3c4910911 0x8541004b958462 0x2e6e2de86849733 0x154c5cec7770c49))))))))) (q (q (q (q (q (q (q (q (w 0x25d41ab4bbb88a2 0x269e4d3834e97e7 0xcc2601c1070331 0x4145504c1185ba) (w 0x304e49c86949543 0x15d460cc4d90a7d 0x30a63378698984f 0x18ba615c85b169d)) (q (w 0x1a5a616c3c30852 0x126c33c4c2f84de 0x154a619c6851863 0x159a443c451110e) (w 0x11243124b9d973a 0x70a61bc5af186b 0xa4a61cc03901c6 0x145c1e44c3b83fa))) (q (q (w 0x30f612283588793 0x159a61fc22304fd 0x149c57f4c418ef6 0xdd429389b295ff) (w 0x1cbc4fb84369887 0x266c60d4c45878a 0x15ec2f04c478a2e 0x312e11182909893)) (q (w 0x29b2626c3ff09dd 0x254413f4c4f8d6e 0x5440aa86b092a3 0x314e1b7838498a3) (w 0xdbc1c2830d0d1d 0xa6414e86ac98ab 0xd8c5258c1a98af 0x54c0ab86ae98b3)))) (q (q (q (w 0x15142a083c298b7 0xd7419f838498bb 0xa6414e81d298bf 0x5c009883c98c3) (w 0x112c3ea4c639132 0x319e0b2835898cb 0xa2601a82891731 0x318a5ccc51915b1)) (q (w 0x15dc6044c63801a 0x126c24886529813 0x31ae051829298d3 0xd62636c2c30521) (w 0x15ec6344c6f848e 0x1654316829298e3 0x31d615b829098e7 0x18ba63bc4910909))) (q (q (w 0x292414a45938b26 0x39c2824c798526 0x90c53c4c7b8a16 0xb0c149424389a6) (w 0x159c4c8868c98fb 0x31fe28885629323 0x173a5a4c4911691 0x26942754c8187fe)) (q (w 0xd52642c5631907 0x107c2074c8785e2 0x10d2644c5e10bba 0x226463149f993f2) (w 0x322e165839098c7 0x622646c2fb06ad 0x86c1f64c8f82ba 0x323a10dc0bf0186))))) (q (q (q (q (w 0x3640c740f581ea 0xfdc01540d98316 0x298210fc0c7043e 0xf0a1f6cb930af6) (w 0x31c460683f787ea 0x1912530c57b0c2a 0x2e4e447883d12ea 0x3246178866b0ca9)) (q (w 0xd52649c1f30519 0x65a64ac35901ca 0x13444034c978292 0x1ca45344c99867a) (w 0x1422394c36b1462 0x79c1404c9b8f3e 0x173a64fc9cb193b 0xb641404a5594aa))) (q (q (w 0x29b4116896085b3 0xf0c24c850892c3 0x292e52583869943 0xbf2651c0e1038d) (w 0x329632d8653062a 0x196a653c47d0cb5 0x32a623e8653062a 0x196a655c2591481)) (q (w 0x32b623e8ca905fa 0x306a650ca9b1941 0xcd2627c2b1189e 0xd5c4544caf83f6) (w 0x70c14a4cb186c6 0x9ac3184cb3838a 0x16b410c8200996b 0xd841c34cb78b46)))) (q (q (q (w 0x326664c88949973 0x176a65dc7230695 0x16aa43ac5e110ea 0x2c0c5364cbd87ea) (w 0x3306214854e997f 0x1f5a661c6990d2e 0xa9459f4cc5854e 0x331e04a8280967f)) (q (w 0x16b265dccbb0505 0x3282664c035006e 0x32864f284c1079e 0x142a665ca290785) (w 0x333659a84870926 0xd2c608c1e71821 0x16d42d24ccf84fa 0xb7c1b3834a99a3))) (q (q (w 0x35e51480d685bf 0x1ce03980751481 0x78c03ac3f70d09 0x17dc34b4cd385fa) (w 0x33541d0807499ab 0x289463486670ca6 0x177420f85e080eb 0x335e2268a0499ab)) (q (w 0x21f266cc44d0c49 0x11343f1487d8892 0x27e64fc856699b7 0x51c4184cdd8892) (w 0x19fc4784cdf916a 0x338e293856299c3 0x338443e867f140d 0x21f444a4ce58b5e)))))) (q (q (q (q (q (w 0x16bc672889d19cf 0x155c5d98c0d0bc6 0x1854257881909fa 0x31a432983a1162a) (w 0x33a60828a1499cb 0x1edc1e185c30d09 0x178464882410b1a 0x2ee427e8cd30bb6)) (q (w 0x2c4430784af1032 0x3a41d08c6919ca 0x23ba2e1c6550ca6 0x10d2669c8930cfe) (w 0x1abc3814ce58892 0xafc4654ceb8466 0x343b64ced8fda 0x32677c9210026))) (q (q (w 0x1eda678c2b90566 0x2102679c2b90566 0x33d64588013001a 0x10d267bc6190521) (w 0x70c14647a18f42 0x794009800d038a 0xa340338b7699f3 0x5c67a4b778522)) (q (w 0x33ee64a8b7699eb 0xd6267cc01719f1 0x33f611c8cfb99f6 0x13e627c84930911) (w 0xffc536874f0869 0x4c00b88448e9f 0xcda67fc8c5001a 0x28ea680c1f9022e)))) (q (q (q (w 0x18c431a8d03884a 0x341e5e783d69a0b 0x1692684c57b0b59 0x124c2424d0b8af6) (w 0x143c54d84109a1b 0xa5411e8c789a1f 0x145c28c88349a23 0x2c0e58186249a27)) (q (w 0x18d268ac3bd08c5 0x18445144d1783aa 0x22b428c881c9a33 0x34764fb84349a37) (w 0x10d268fc3ff0865 0xad43db4d2187fe 0xcda48cc9190fd2 0x112c2b34d2383f2))) (q (q (w 0x349e30b8c889a4b 0x242a694c6150b55 0x34ae68988270a4e 0x1822696c6670d2d) (w 0x91c6934d2f8852 0x256630b89589a4f 0x2d92698c2470bc1 0x34ac5164b658cba)) (q (w 0x32340738656945b 0x1a5c69786989a57 0x155c2ac84849a5f 0x30ee6648c3a9a67) (w 0xf0a69ac1f118d5 0x118222ac45508b6 0xfc621283f10c4e 0x118601980390525))))) (q (q (q (q (w 0xcd41988ca30d42 0x34de3cf854e8c4f 0x127c5cb84230a7e 0x10340b1850a9a73) (w 0x34561dc8d149a77 0x119623283b708cd 0xc54564806d06ad 0x9ac137828c88cf)) (q (w 0x1a41284d3d8d42 0x7545f44d3f8526 0x1a6a5f4c3b90762 0x34e434d4d418be2) (w 0x18443184d398d2e 0x1bc0b54d438b6a 0x351e33986969a8b 0xcd26a4c6110c69))) (q (q (w 0x11741e14d4b896e 0x353e0b285089a9b 0x1c8413f8055069d 0x172a6a8c22d1296) (w 0x16f42d24d53845a 0x355e2ad8ca09aab 0x35661eb800b0909 0x1a6a6adc5f30b7d)) (q (w 0x1bc0b74d5d8a22 0x193c07483009abf 0x28ac66c4d61862a 0x35961ff892a9ac7) (w 0x282a6b3c3150661 0xacc1c54d698c32 0x1a6034828c9ad7 0xcd419880e10601)))) (q (q (q (w 0x35be30b86a29adb 0xa4a4bfc24912fd 0xedc561406980d2 0x1a1424d80d69587) (w 0x86414940d79a0a 0x17046824d71843a 0x16240f98cf89ae7 0xeec1e084e09aeb)) (q (w 0x35e630c86a29aef 0x1bdc1d7800503d9 0x8242d987850f0e 0xb1c63140058b06) (w 0x112444e4785859a 0x35f63cd8c349af7 0x318a6bfc09f0335 0x262a6c0c2c50596))) (q (q (w 0x27c0cc4d838a66 0x361e04f81969b0b 0x3ac16e865d0631 0x274c0bf834d0d1e) (w 0xc661b586d91352 0x29ba33bc6770785 0xef427044c98992 0x15f26c5c3b71b13)) (q (w 0xe8461c457d8746 0x2d262598b489873 0x2ee227cc0e709f1 0x185c4f34bb98c1e) (w 0x2bc63088af093cf 0x25025acc39f16b1 0x5c3db466d8cda 0x250630c8c928f6f))))))) (q (q (q (q (q (q (w 0x356a649c11f1a45 0x185c4bf4d238b1a 0x2ac64de8ab092ff 0x90a3d4c5870f51) (w 0x184463942438c1e 0x33ae0de8cea98e7 0x303a6adc1db1ae5 0x7845634d8d83c6)) (q (w 0x24664708918958f 0x103a4cac6111329 0x363e2ed85dd00e2 0x1eda594c5571651) (w 0xbec69547b783ca 0xfb630a83ec9a57 0x2cda3d7c36b0f5d 0x9ac3044b378c2a))) (q (q (w 0x33d64588cf49b23 0x1ab25c8c0331721 0x364e35283710682 0x25242bd8aef07ad) (w 0x3656212846295df 0x1fba6cbc9970ac5 0x112c3e64d998896 0x367601980a49b37)) (q (w 0x118a6cfc41b081d 0x16346c74d899b12 0x368e2c48da1877e 0x20944788bfd11f9) (w 0x162c2c686309b4b 0x36a601983349b4f 0x36ae3b889d314d1 0x36b600981e50385)))) (q (q (q (w 0x33926d7c06d16ed 0x3bc4d84db187f2 0x2f0e5e185b29b67 0x168a6dac4a301f5) (w 0x8546b64db78afa 0x36ee2a386989b73 0x36f634283150665 0xcc26dfc2ed0661)) (q (w 0x370e1768dc183f6 0x18362ee8cd50c19 0x4c6e2c0171965 0xacc15c81e519e2) (w 0x341e68385ac9b8f 0x37262be86510a1d 0x372e48a867b11e1 0x2c026e6c3d71411))) (q (q (w 0x5b2317c62f085a 0x1a46ce4dcf81be 0xffc5f84d9d8526 0x142a0c9c19317e3) (w 0x644204dd18aae 0x3756163838a9ba7 0xd5a6ebc0df06ad 0x77c51187d18fa2)) (q (w 0x376608d83329447 0x2fba6edc5ff0d35 0x156c3514ddd83ee 0x378613583549bbf) (w 0x7226f1c44d14d9 0x16240068013002e 0x379e17487b69bcb 0x1fb26f4c0170385))))) (q (q (q (q (w 0x1bb43954deb889a 0x37be1fc84ee9bdb 0x5b26f8c2b90715 0x37ce64a835900de) (w 0xe8c1cf83b317c9 0x37d623e865297cb 0x1ac26d5cdab15b9 0x5942854df78206)) (q (w 0x37ee6f38a229bf3 0x29b2636c61318d9 0x28c14a4dfd9456 0x380630a85de9bff) (w 0x380e16282cb1bcd 0xcca702c2f706a9 0x381e17b8bef0072 0xe40fa8de70665))) (q (q (w 0x38264f3857c83eb 0x13044f283e914e9 0x378e5158de294eb 0x382e30c83d50b55) (w 0x36a2706c9971839 0x13740914da9806a 0x19e2708c4cb1c1f 0xa52709c2f705d2)) (q (w 0x185c2f04e1583f2 0x183413785dc9c2f 0x386e08e83329c33 0xccc19a81f71bcd) (w 0x387e3cd8a6c9c3b 0xcd409b84b70245 0xe2c1c68de7042a 0x2d943474e2186ae)))) (q (q (q (w 0x1d9c3de8b6589da 0x38962e08c329c47 0x30ca713c11f0669 0x59c5bb4e298b7a) (w 0x38b60d683909c57 0xf5a717c55b07ad 0x1c45354e318ab2 0x5c3874e3380da)) (q (w 0x202c006880b0026 0x38d625581988e1f 0xcd261dc6a11875 0x8e464a4e3783de) (w 0x5c00681c49c73 0x1a5c31486849c77 0x38f617583308c53 0x38fe19a81170361))) (q (q (w 0x25bc720c147104d 0x18a41c54e43832e 0x391619887848c53 0x3912723c5b517fd) (w 0xb1c0f281c30cfa 0x5c009800d19de 0x163c33386730f6e 0xe2c1638b0d0c52)) (q (w 0x2c362d78bf68c53 0x23fa5fbc6670d09 0x5647204e4587fe 0x15be2b786949c83) (w 0x15bc2c7867103a9 0x19f441e456f8c6e 0x16d43088bfe8c6f 0x392e111828c9c93)))))) (q (q (q (q (q (w 0x393647d867d1121 0x393e08881051005 0x3946444822d1135 0x2162729c67d1129) (w 0x39560098017001a 0x2401a82510521 0x395e0a4881c806b 0x39663fd81071151)) (q (w 0x393c3fc81071121 0x396e690889a9c9f 0x397613f896712dd 0x9fa72ac90f1ca9) (w 0x5c67749db93b6 0x9fc4cf843499df 0x397e1fc85cc933f 0x1692730c0911cb9))) (q (q (w 0x11f46504e638c22 0x27c4a74ca18ab6 0x10e2733cadd1ccb 0x15c6554e69813e) (w 0xe9a02bc28104fa 0xa941c34e6b828e 0x39be19e83849cdb 0x16ca738c1f50669)) (q (w 0x375c0e14e738412 0xcc4199803908ce 0x19ac48a4039862a 0x12dc478867b08cf) (w 0x288273ac3150666 0x19f42334e77813e 0x30fe3858c3e88cf 0x119e73a84671129)))) (q (q (q (w 0x39d615180911429 0xb9433287150f55 0x14f434c47158612 0x39e647e88ef104a) (w 0x39ee33e867f11f5 0x24d653389351191 0xe3a533c5e51aa5 0x8fc7024e7d857e)) (q (w 0x3a0617b86569cff 0x13ba741c2c5071d 0x36ec41249a7934e 0x36ee1b1836111fa) (w 0x30a742c1fb1a79 0xa4a743c27104de 0x8b473041f183e2 0x3a2628f87409cc3))) (q (q (w 0x1eaa5a3c36f168d 0xaec37347ab95f2 0x11245364e8b856a 0x147c18687a89d1b) (w 0x29a434683850a46 0x147c3a14e8f8bca 0x1eac3324e918a46 0x1594346851f061a)) (q (w 0x1e8c3ce899713a6 0x10342f0430d8c3a 0x1eae2918e888f3b 0x1e0a744c6391ad9) (w 0x84c5e14e9395f2 0x168c1f38b229d2b 0x9fc01181ec9d2f 0x113c39d4e9984fa))))) (q (q (q (q (w 0x29b4291851f0c76 0x274c5158a690d1a 0x18ee1c387310e66 0x3a32227c44f0acd) (w 0x18ea39dc7331456 0x1eac345463b8bca 0x3a760f786e69d37 0x341a6d8c08b1b61)) (q (w 0xd5274fc5ad0076 0x1cec1c34ea1848a 0x3a8e0ae89928e77 0x3a6635686f71d31) (w 0x39ea752c0ff0329 0x120c5294ea78af6 0x15940a0894c9d53 0x287e0508a1e9d57))) (q (q (w 0xf32756c5170ac9 0x3ac63588eaf8e92 0x23ba759c5271049 0x2e142e74eb582b2) (w 0x2e163908a2f069e 0x23dc4488ea70ca9 0x3ae60aa86a49d6f 0x21f275dc5b50d09)) (q (w 0x14cc6e84ebd8bca 0x35560f98d549d7f 0x1b9c760c6170af6 0x8f475b866b1d87) (w 0x1bac2f64eb791ee 0x224475b8e7a8bdb 0x3b160a388249d6f 0x3b1e6a1826b1a09)))) (q (q (q (w 0x23e2764c8f9140e 0x113c7474ecb9d76 0x28bc39b89970f7a 0x17942e587950f26) (w 0x3a3e11188cf1d96 0x242d58e310d45 0x3b245f48a49050a 0x2fa647a88f9140e)) (q (w 0x23bc41281a11315 0x5040ac81470a22 0x39bc1a78a691006 0x28bc39b86bb0f7a) (w 0x2fa42f285cb0f2a 0x18642bb8e8f11e2 0x224446888f50caa 0x88c45f83630d0e))) (q (q (w 0x18e44548eb70b8a 0xaf415b86e697d3 0x186447c8ec91c63 0x70474989789d1f) (w 0xd2c16f85cb063a 0x1ef439b86bb145e 0x3a3c2f2868d0f8e 0x23cc5f4865d0cd6)) (q (w 0xd8c3438891109e 0x3adc2e28223117e 0x224473d86391152 0x3a3e36483c297d3) (w 0x23d47538cd5092a 0x23dc30b889111a2 0xaf43734e939c9a 0x34943ef4eb78c02)))))))) (q (q (q (q (q (q (q (w 0x186431a8ec98586 0x10ec2b34ecb8b6a 0x307447c4ecb9d96 0x265c765cecb1d9b) (w 0x23c41c28ecf8e6a 0xd3419389429da3 0x3b4e0ac893d0e42 0x3b4c76ac72f0709)) (q (w 0x13747274ed386c6 0x1cbc049893d0332 0xa5c16189790fbe 0x23d42da84d31a2e) (w 0x6524bcc61911a2 0x37440a084dd1c9e 0x2aec53483f90a22 0x1cc449e8a2f13a6))) (q (q (w 0x3b4c47783850e5e 0x19542bb83631122 0x3b5e26e88029da7 0x1a343e387371cde) (w 0x23e42f28ed30cba 0xd8c4488ed112f2 0x2bc475b863492f3 0x143275bc5b50c32)) (q (w 0x10ec4aa8ae30282 0x23bc606864b1d6e 0x145c334866b181e 0x16d44ca8ebb0a22) (w 0x3ade30c88d111ea 0x2b92768c9e30d09 0xe1c22782ab1786 0x1f1439b8a2b132e)))) (q (q (q (w 0x197434687c70f86 0x3adc47c85e51da2 0x213c47988f10646 0x200c19c833b06c6) (w 0xcf440184dd067a 0x3a4c45f889112f2 0x22a44488be91cf6 0x2fa61588cd892f3)) (q (w 0x121632d84950909 0x12564a18ac11c9d 0x158a549c2231525 0x145c54a4e938ede) (w 0x1c9c3908e229d6f 0x3adc4a18327069a 0x2712711c1590a2e 0x1f7c3738cd90cd6))) (q (q (w 0xae415f82b311f2 0x7524e2c2970582 0x27f45b24ed189a6 0x69c1c84b6593a6) (w 0x27145b2851d104a 0x3b4e37086e51456 0x393c3ef82bf1c59 0x38b60ac89431676)) (q (w 0x23c471681591da5 0x158a711c8911c46 0x27141c74e2d8a2e 0x28ac71688f1034e) (w 0x125449e876f0dca 0x23bc711836b104a 0xd3c0458c4a871f 0x22c1494495832e))))) (q (q (q (q (w 0x14cc0d3898a9897 0x23d40a08147104a 0x184c351498b91a2 0x1b9451589c49c47) (w 0x24c56088031306 0x271644882bf0fbe 0x2502769cbb70fbd 0x27141c54ed99a7e)) (q (w 0x22a40a38edb904a 0x24f458e4edd92f2 0x1f7c4128b3b0a4e 0xb0415f89c511f2) (w 0x1f7c0d48390938b 0x27141c54b1d9c9e 0x35e42ab88f11dba 0x39ec4548979071e))) (q (q (w 0x26ac0cd438f9122 0x23ba4bcc34f0337 0x3ab24c5c1591316 0xaa452049c588a2) (w 0xe1c084833b0672 0x27543978195070a 0x1c9c390808f011a 0x2361b1834d154a)) (q (w 0x23c2047cea71c31 0xe1c39a89971d96 0x3aec16d4aa5852e 0xbf46b081dd03be) (w 0x14cc0d28b830a12 0x23bc4128aa50aae 0xd340a08159028e 0xa5c1c3872f0e42)))) (q (q (q (w 0x22fc1b1838f05ba 0x10946074aa59152 0x2522756cabf1a86 0x23dc1c385af188a) (w 0x23e462782b1169a 0x1a8c049844b1d5a 0x23c41b188d111ea 0x313c47b4c458fbe)) (q (w 0x184c30b88f90896 0x67447887df188a 0xa3a756c8a90342 0xd2c04581e70446) (w 0x1c8430c81990656 0x39bc397893d0e2e 0x22444018e4f067a 0x2343ef428f86c6))) (q (q (w 0x265c67188f10356 0x20940a3834d0e4e 0x233c552828f1d5a 0xb74448884f11e6) (w 0x22a445f8363071e 0x1c5e7678386811b 0x2a964548363052e 0x20945528d8311e1)) (q (w 0x5040ac814711de 0xe1c3978721069a 0xb7446888f5052e 0x2a964548363071e) (w 0x2afc756c457181d 0x1c5e1b187169dbb 0x3b2e49e876f1d95 0x5440aa809d0d49)))))) (q (q (q (q (q (w 0x1ab476581950332 0x3b3c1c283390646 0x23e438b82ab055e 0x233c62286a31dba) (w 0x234442788f511e6 0x18642af83631122 0x22fc454808d154a 0x1c5c26e88f08e2f)) (q (w 0x1c5c552828e8e2f 0xe3c16e88a9011a 0x2364488e7b117e 0xa3e1a68d970e4d) (w 0x1c5e1b581470a4e 0xe3c16e808d1db6 0xafc5db4aa59152 0x56428b8bd4988b))) (q (q (w 0x22445528e7a9d97 0x262c3d68194954b 0x3b3e0d3838c9317 0x3b6e55288f1011a) (w 0x262c72781ad0719 0xdac55288f1011a 0xb744548edb104a 0x178c6ae408d871e)) (q (w 0x28ac4cb86230aca 0x303a1c7c7330e6a 0x199c69686990852 0x23447e88d111ea) (w 0x2a9658588fc9317 0x158a5d3cba70cad 0x27f45d34d5d8ef6 0x383439a4ba78dc2)))) (q (q (q (w 0x3b7e3b18ac49db7 0xe1c397893d1675 0x16d45fb4ee18562 0x3b9627986569dc7) (w 0x23bc0ac8ba71285 0x199c34c85110a7a 0x393c04688fd1152 0x1cbc7374ba79316)) (q (w 0x51c773c3a7127a 0x200c5d3882506c2 0x22fc44888a91316 0x278e4f18bf69317) (w 0x350a5d3c6730dcd 0x51c1a64ee98be2 0x3bb62de8bf69dd7 0x23447e8b0b1c99))) (q (q (w 0xb8c4c588fa9c9b 0xb8e44888a905ba 0x23bc4788159051d 0xa3e288853d0a8e) (w 0x1a924c5c1471479 0x65c084810d00a2 0x97c356814715a2 0x1c9c36d89d50302)) (q (w 0xe1419d8339069a 0x213c47988cf070e 0x51c28888bf1122 0x14614788251316) (w 0xd8441284df172d 0x22fc46888f500a2 0x97e54a894280a3 0x14f42a388ef11e2))))) (q (q (q (q (w 0x1eb4735428f8a22 0xa3c4128361028e 0x393402888031c9e 0x23f444888a905c6) (w 0x2f7a028c8bf011a 0x135422a428f89a6 0x8a45ca42e38aea 0xe1418e834c8453)) (q (w 0x393c4a188ee8db7 0x20924c5cac10a7a 0x1dec374898b1702 0x1ba459d498b8aca) (w 0x262a51ec5650ef6 0x144415f87df08a2 0x262e478862911f2 0xe2a5cac44917a9))) (q (q (w 0x393402888a91316 0x3062028c08d11fa 0x23f402888f511a2 0x299a028ce4d011a) (w 0x23615283630c76 0x159c2f1843b15e1 0x23e475d865d0d1a 0x9f4192834a8c77)) (q (w 0x3a9c70c82231317 0x186c04688f70c2a 0x28bc4e989970c76 0x1cc439a894b0e42) (w 0x233c14b8c1b0e5e 0xd8c43b889111e6 0x2b1a60cc8bf11fa 0x184406b8e4d8936)))) (q (q (q (w 0x23e45038d431d76 0x291a735c8d111ea 0x178c4f88223013e 0x3a9c2e1865d0d1a) (w 0x28bc4e9808d11ee 0x306c39787311cf6 0x23c460c8e6b054a 0x21dc44888f3119e)) (q (w 0x23647e88bf06c6 0x178c346865d1d75 0x23e426981d515e2 0x30661b188d111ea) (w 0x8b447b8615011d 0x306430d898b0446 0x1cc44a5872113a6 0x21dc4488c1b0e5e))) (q (q (w 0x22fc14b88fd06c6 0x23e02888a9011a 0x281c26986111a2d 0x306646888f511f2) (w 0x27c42e185e30f19 0x88c11688f71d4e 0x252c39089d31316 0xa9460d872f0e62)) (q (w 0xd8c4488e7b1832 0x21dc47e88bf011e 0x23602888a9011a 0x23e4a587211315) (w 0x18cc51484290785 0x262e0e08d528f1b 0x66260cc31f0331 0x26a44ea834b064e))))))) (q (q (q (q (q (q (w 0x62a777c7090e1a 0x1f7c0408bf50346 0xa9c37388ef104a 0x16f40a08159028e) (w 0x2f3c2d28979140e 0x9fc14181e70652 0x3a9c46888f51dde 0x170c335809f0c2a)) (q (w 0x14443b88a91d4e 0x39aa778c891011a 0x1e0c3c881c114ce 0x25e41a58c510e4a) (w 0xa5c0f58329064a 0x233c777827f0506 0x27c31c88fd109e 0x14443b8ef111ee))) (q (q (w 0x3ae24bcc8911152 0x66c1a84eb982a2 0xc940f486ad1d72 0x187a777c1eb0652) (w 0x2b044014ef18bca 0xa0c38689d51306 0x213c47988cf1dde 0xd9c1b4889110ee)) (q (w 0x25e404f836b104a 0x22a447e805110ee 0x3354747408d811a 0x3a9c2e186150cd2) (w 0x234111822d11ee 0x224445488d111ea 0x1ab2046c05110ee 0x23473d43679d72)))) (q (q (q (w 0x7a4021408d9122 0x8ae112822b03d6 0x29e24bcc5170d1d 0x15d62ba85458a8a) (w 0x23e2777c32506a1 0x178c14b82a51a86 0x23dc11685cb04fa 0xe0a2e5c5770af6)) (q (w 0xf0a047c08f0e5e 0x350c51484910bfa 0xa5c15288f90c22 0x3a9c47b822d011e) (w 0xb7418e89ef0cae 0x23e33388d111ea 0xc764488ea700e9 0x23e450386111819))) (q (q (w 0x1e4413e85cb054a 0x8b41a587250e16 0x2344047831d11ee 0x1c8476a43839122) (w 0xc8447b822d0696 0x22a41c1808f063a 0x23402888771122 0x1d2047c8911cf6)) (q (w 0x23c45f43838af6 0x354c6cb8792811f 0x15dc2bd88f70b97 0x14442a4853d1032) (w 0x199c6968b0b0bc6 0x209473d854991e2 0x22a445f808f06c2 0x23402888771122))))) (q (q (q (q (w 0x365e14b8280811f 0x34b428885e30b95 0x199c4f785770d32 0x178c69645cb91ee) (w 0x21fa76ac5771aa6 0x3bce1dc83bd10c6 0x16ec77ac79f0d31 0x3b54779881917ee)) (q (w 0xb741a587250f22 0x8b433388d111ea 0x22a4046838311ee 0xe0c2e5805110ee) (w 0x14443b808d11e2 0x3bce4488e7b1152 0x74c04d80970d5d 0xa0c13e829b0542))) (q (q (w 0x23e442788f3119e 0x3a417e40978c52 0x27bc32981df0537 0x23dc2148ed50c12) (w 0xe0c3338d2d1616 0x18a402888771152 0x2c7276ac08f011a 0x64413f8297054e)) (q (w 0x187c1f085b2963b 0x3bde12e82630c46 0x3be673d82dd0b95 0xbf418580c9012d) (w 0x77c38d85cb0656 0x34b458584290c12 0x23c477c8351163a 0xc7447b822d0d76)))) (q (q (q (w 0x39ec76a87951396 0x23431488f91122 0x14443b808f1de6 0x52c35740979152) (w 0x1bb4395837d029a 0x56473c437d83a6 0x7ac0f4837d06ca 0x95477c8351012e)) (q (w 0x1e5411686090d76 0x2c2c76a88f70852 0x39ec18e86671a5a 0x213c47988cf0c52) (w 0x14443b88911152 0xdfc478808d0d0e 0x1e32028cef3011e 0x151c412408f8932))) (q (q (w 0x29e204bc3611616 0x23446888f51656 0x15f42d4408d80a2 0x23473d431d9a52) (w 0x259c13f408d9122 0x145c0ac8b6486fb 0x66404e8c508b97 0x15ec683472b832a)) (q (w 0x5644e085ca8f1b 0x1cbc39887210b97 0x20e641c87349383 0x178c3ef82c30c65) (w 0x1a4447c843b0896 0x1cc44e98add0aca 0x1ea258ec735132e 0x170434686e70606)))))) (q (q (q (q (q (w 0x110c31986350bc6 0x177a595c8cf0876 0x23e25b2c2911b62 0x6744014db19db6) (w 0x1cac628818b0206 0x2cac74887df0102 0x23cc46784430896 0x147c2918511109e)) (q (w 0x159c0a08527104a 0x24f431c8ec9092a 0x1cc44e9872f0e42 0x22a458e8735132e) (w 0xd8c1c284959b62 0x1a8447888a911fa 0x1a8424a472b9af2 0x2c7630d8e6a892b))) (q (q (w 0x35e424a8c1b052e 0x22a447888fd06c6 0x36c64788ecd1657 0x2d94313823d1d39) (w 0x25fe35088d112fe 0x2b94586cb0d0d19 0x28ac4e9897f0bc6 0x1dbc3ba877113ee)) (q (w 0x125460d82971b62 0x23c447e83631af2 0x2cac6e188f91152 0x19744c8497f811a) (w 0x179418685af0d0a 0x23e4224897f11ee 0x1cac24a8c1b1656 0xd8c42788f31af2)))) (q (q (q (w 0x23c431c88a911fa 0x99c13785de861b 0xd8c152873a892b 0x18d430085be8e57) (w 0x115c6a645bf8c66 0x1bca39dc5bf0c03 0x65c140802718a2 0x263c397893d1296)) (q (w 0x213c4678297070e 0x18e41868877013e 0x23418d88fd06c6 0x327419a497f9152) (w 0x1cbc07f894b1323 0x2c72595c387131e 0x3b6c1c3497f92fe 0x25fc47c8b1d854a))) (q (q (w 0xd8c478830d10ee 0xd2a186c8a911fa 0x34c584497f845a 0x18ea5b2c34f0696) (w 0x1cc439a89d3132e 0xd8c4788297070e 0x35a231dc8a911fa 0xd2c628c08b0446)) (q (w 0xcc407f82dd131e 0x1cbc39081fb195e 0x22a447e8363070e 0x11844c94d4d811a) (w 0x32bc6b680691c7a 0xc346a6829703f6 0x328a186c08d10ee 0x32bc198806908c2))))) (q (q (q (q (w 0x18ec45f446183f6 0x17d62fa8d428c77 0x2b7231dc63b1cd5 0x27c5954d4d8a2e) (w 0x22a447e83631b63 0xc3431d82a5011a 0xa5c735430d917e 0x39e630888f88c77)) (q (w 0x21dc73c872b14f9 0x23c4454830d0c32 0xd3a186c8bf11fa 0x5644b78c5198a2) (w 0x250c5bd834c9d93 0xe1c397893d0e42 0x1a43134b7b82b2 0x3a7674e8d6c8c4f))) (q (q (w 0x307a5d6cbad1a71 0x3b3647c8e31140e 0x3b3446884610119 0x17e46964ecd861a) (w 0x3bce224838e9dab 0x2fdc58583f5172d 0x370c76a8ec29df3 0x12645cb8d369d87)) (q (w 0x16ec34b86990bee 0x3b0c6b68c1f0ce6 0x23446888f503f6 0x16bc5dd87de9a6f) (w 0xa5c6e18bf71d16 0x3b0e01d83d69d17 0x1184745857d1d3d 0x3b3469b81fb195e)))) (q (q (q (w 0x23c404688d110ee 0x2c642774d37861a 0x1cbc39089a3069e 0x2a044128361070e) (w 0x23d43cf8b9711de 0x882540c51111a2 0x16ac55483d70092 0x1262dc81f70c6a)) (q (w 0x16de2db845d0c69 0x17c44c483ef1a71 0x2aa62da88d111ea 0x1ac42be86390de5) (w 0x79c01180d30b4a 0x354413e834f0696 0x291c397894b0e42 0x1b9a011c22d070e))) (q (q (w 0x350c3ef85ff0092 0x233c01182970546 0x307c18d88a9109e 0x12647b808d0b6a) (w 0x1b9c2ff8bab1645 0x15242be8b1f0b46 0x2aa40248361104a 0x22a446885b5183e)) (q (w 0x3bcc4784049811a 0x2c661f485aa9553 0x2a0437385bb03ee 0x23434b869b0ce6) (w 0x2c642704d519152 0x1b9c3388c0f03ee 0x234447a8c1f0d0a 0xf0c5cb8a5e9633)))))))))) (q (q (q (w 0x35442fb8b190b76 0x2aa41c38361104a 0x23445488d111ea 0xa94779838694bf) (w 0xd246f785de9553 0x272c4d1827d0446 0x16ac3bd876f03ce 0x14f447783e90ac6)) (q (w 0x16ec5548361104a 0x17e434d85111502 0xa9447888a914be 0x22fc186804911f2) (w 0x30dc01143499a6e 0x8e1c387331456 0x1cbc4a58721199d 0x297e11682a5070e))) (q (w 0x2a0604688a911ee 0x2e5c34f85e310f9 0x307c33985af0b76 0x15242be8b1f0dce) (w 0x23d45408361104a 0x23402488f911a2 0x34fc8a911e2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3874194599633979097127),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(16,1012735900393173226457181380626),(17,178114119240178231144463216571035712748053999332483106),(21,515043509127709532471063355532),(26,589330187723269991831885373575),(28,1103488573884522677),(31,381132867843024945416319464148066944294922),(32,1425454),(33,16616688732438838669006218255830958086),(36,5132046388762159542839194337943599),(40,1008923976758902870),(43,3367548648892260790728930442054176270729756678),(47,128451098641342737766514699),(52,1071953480082833547),(57,16616688715103144019930474951534026758),(58,139104530292962),(70,117660227911766),(71,72846562308902718558191792),(75,626471110423942658594238341179),(106,819738705199775883),(107,5111763979158987568849053820518572),(108,990879889489027212),(118,873791246241448070),(120,14362927255),(122,8117409665079062012051),(126,116560246309013),(201,3948013103322144882702),(205,173174826385422),(220,80273610948643),(224,23757471843),(225,873790146729820294),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(233,14905419600110310195234),(234,8892357587952331268290),(235,873793445264703622),(236,873797843311214726),(242,107214464712872),(246,1324087979945549830),(248,8781442908838773768327),(250,8412557571358731853959),(256,819750800968704134),(269,62871485144761566481203340),(271,70427603630808318149271692),(276,17780452848009533727295386665674227718),(277,2028404386284037923464322595741730),(281,10994520702001000833034),(282,10994736874783114616842),(283,10994736881380184383498),(289,8892389116999087431874),(294,837765199746654346),(295,1053937981860438154),(296,1053944578930204810),(297,1053944579064422538),(303,436899747497205782),(324,100067437764751),(327,72846193360510996046168224),(333,950361788171845811),(363,1080969475564880016),(364,34155991687194967395319822),(367,11585118260682304167978),(369,564568668182831995553506861201),(370,11289920813158069854226),(371,11289920815357093109778),(382,837769598330101906),(383,1089971177462849682),(384,1089973376486105234),(390,9298167937126775603286),(392,13577366650333239771233),(396,126037194979180309236654106),(398,133056477839526),(407,100616455241779),(420,71939757245709056545865814),(435,2028404386283927211470834052063238),(446,1292559484488859662),(449,16980533483),(455,11843949168156174057520),(467,157233853972505),(471,14499591248083033849922),(483,999917328870326407),(484,4612122917623384465456),(486,1468220762355195910),(491,117661167575174),(498,9335147001365508317378),(502,9298253519816232632522),(504,130307766091985),(507,1049464071731642562),(509,284756435538809090376894529542),(512,16980541549),(514,12175328519691929477130),(519,119860459298954),(520,128656552321162),(521,128657491845258),(551,193521630584905),(554,8412728724089973784721),(556,1094477526070509718),(560,1071963376224436399),(562,131956429430928),(563,1103505068974841952),(566,1067475172176052429),(569,12470512451469814947858),(578,8966135553199758000274),(579,1089988771796639890),(580,1089990970819895442),(586,1071985917487882413),(609,72846193360509896198996128),(611,1026938926232256665),(612,8412728729038447370434),(615,1071957328440713386),(628,76473524271219989225734338),(636,133055739748507),(641,1878069771875614780),(661,2028478672963555933725056765018140),(663,8929282601297611768013),(671,9335079445721964413122),(674,1026944424931246237),(676,626471110387049209480891293743),(680,1135030266232520860),(681,193521630584849),(695,76473450484245893813387440),(697,1589821252104175642),(698,68917073752780511762448541),(700,100616656593031),(702,16242262243),(713,8892402629996925550791),(728,1085498367919128657),(729,197919140020264),(731,1085498365570318481),(735,596759038434490538032060825773),(737,1099011915513610422),(741,1032536902406527520764768780347),(755,1094503914618151085),(758,2271899778577775211286597128749090),(759,13429788191944845393964),(762,132506923172013),(768,8892357580805304238225),(770,1135039063399416012),(771,1135039063399415980),(772,1080994218401956012),(773,9298244509317973385424),(774,76171182144862937689718954),(787,71939314388726255191449766),(788,16980517057),(791,76171219038350535755956365),(795,819735405792378995),(797,1135024761358434353),(802,1094498968963268755),(818,1675403390463148084),(822,1139544312226996437),(827,76473598022154291630325941),(828,1135041812513849524),(832,213862662717494),(847,42041663159607279705644413255896539183),(850,14351864145614343323654),(851,1860046026913366058),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,3449143),(859,3023169),(860,1292559484488826894),(861,3547451),(862,133604757168309),(864,14499591230488700059682),(865,3219725),(866,3514641),(867,3547409),(868,16309379273),(870,3449113),(871,3547417),(874,3318043),(876,3416349),(877,96725650417215588662698010),(878,3547421),(879,3121439),(883,963869287847886934),(884,3547423),(885,14647165183078376472610),(886,14794739135668052885538),(887,215511930159158),(888,222108999925814),(889,224308023181366),(890,1004405532986228875),(891,3186983),(894,3350823),(895,3219755),(898,3350827),(899,1860089453662822414),(901,3481903),(903,810742502202212376),(904,3186995),(905,11326598117525976858630),(906,4317051569788667977746),(907,563003283695091741),(908,157786428899408),(909,3547447),(911,247605237042488134778759692312),(912,3383611),(913,2580783),(916,309519165923766777377276010522),(917,37783101309056310873382959),(918,80273610948675),(923,3547457),(924,3187043),(925,596759038434490530334271447185),(926,3219811),(927,12282175623),(928,14942313105852063088706),(929,15052993570294320398402),(931,3318087),(933,80273610948709),(935,37783101309053013345042446),(937,3481935),(938,3514703),(941,2892119),(942,3449175),(944,1562817794536857656),(945,2842911),(947,3514715),(949,1071984269831102639),(950,1089951383434608754),(953,139104597450925),(955,3023201),(956,1080944184179867760),(958,702641815480746012),(959,1053922586415644778),(962,8892199938323725557814),(966,8966189605741135184006),(967,3416427),(968,3481963),(972,16309354677),(974,8781708649257690808459),(975,9335079443522806939842),(976,190770636734478),(980,35365286459720864111280180),(981,122408351372412926619615298),(982,1292566082363998234),(983,4612203982417885093917),(984,238050374803478),(985,202866002714646),(986,37783211994004011390222362),(987,1026919683100868776),(988,1558304301049856026),(989,1441187618846343197),(991,209464549187676),(992,481935743770910742),(996,72846561844963779432423483),(1000,8633918497494601662635),(1018,247613398103517356855681761295),(1019,138554640253129),(1035,14161502355),(1036,9003105606939157643476),(1051,9335137999114659709081),(1052,21542740048),(1054,819735405792378934),(1056,837749804301860922),(1058,864771402066083904),(1061,109411771653769707727052827),(1062,4169450593402942357552),(1064,14315123807345938333762),(1066,981864992377716826),(1068,1008886590141939808),(1069,23286988814),(1071,1657454966879428688),(1073,133605831188693),(1075,43985431379982),(1077,1135006073687965820),(1079,24763965520),(1082,71939757254709658328088714),(1086,62129655578721),(1087,9335079442972044492994),(1089,123623216985055448724119566),(1091,508966138030718993),(1134,40686628061198),(1164,4746529559774594979481672800354320),(1177,8264925050529462878257),(1178,8855301942176215605295),(1179,1504264404458881094),(1180,125359158337730),(1181,1360113478899417105),(1182,3383583),(1183,2629919),(1184,96768768688297),(1185,157236270161942),(1186,157784281120816),(1187,1008908577555570715),(1188,133606435258566),(1189,3383599),(1190,23689641998),(1191,23689609230),(1192,1445681871819456526),(1193,8966117539901095993546),(1194,125358554357963),(1195,9039913523944877555868),(1196,1058448728514674830),(1197,12550619179),(1198,100617059221639),(1199,100617059246215),(1200,309519165923712734181814820878),(1201,1441214007528063023),(1202,8855419025868775497821),(1203,2482463),(1204,8855139778499468304443),(1205,12282380311),(1206,130857723322563),(1207,157236270161934),(1208,1080956830509563958),(1209,11142315338119512449038),(1210,8965991420966902775942),(1211,282280554095039643588122443794),(1212,14020088509750865256508),(1213,109962371203209),(1214,574470071142725062103885766746),(1215,11585037196439035723823),(1216,20334198798),(1217,157233853964302),(1218,2629947),(1219,8154325639884241059904),(1220,1139543212648366288),(1221,109420847483397865002721327),(1222,139104530088114),(1223,292766964349321230),(1224,11142657661718971670542),(1225,963850593868234838),(1226,8891893646813913686076),(1227,3514721),(1228,2892097),(1229,176478126571600),(1230,132504104542368),(1231,2951812344557387202574),(1232,707150362641645626),(1233,3383643),(1234,2892123),(1235,27808651491857247890653210),(1236,3416379),(1237,2580767),(1238,3121499),(1239,1134987379708313724),(1240,2028448957264014187371642338213922),(1241,436899745752383536),(1242,1914056233065955342),(1243,1445681871819423758),(1244,2072805),(1245,107214867234971),(1246,122060556427459),(1247,2629943),(1248,97025262704697099954913339),(1249,16980418780),(1250,12987070839973862924305),(1251,105565330792512),(1252,117660630564928),(1253,3547439),(1254,138550679928919),(1255,100617260753046),(1256,626466576841461225469628711106),(1257,3416445),(1258,3514655),(1259,106115422896301),(1260,12550815883),(1261,1589797059895312398),(1262,1589797059895279630),(1263,29319845686878681667256334),(1264,67706745750898610778406958),(1265,1139544303971696737),(1266,122060220686486),(1267,1062978718233223343),(1268,133055269830720),(1269,123157516910679),(1270,16174817455),(1271,139104530219186),(1272,133606502391978),(1273,2398346971951317434382),(1274,1071957328440713358),(1275,3383631),(1276,53331683262478),(1277,194069171585038),(1278,3416411),(1279,133606435078322),(1280,138554102481008),(1281,2744607),(1282,43985162944529),(1283,128107466850390),(1284,127556637876399),(1285,1071957328373563534),(1286,1134992872366907451),(1287,8929061886975671803965),(1288,76171182144862937690120394),(1289,15973507238),(1290,292764765326065678),(1291,783706608773414958),(1292,66196252509633430609363084),(1293,1008926173768187931),(1294,16309330130),(1295,8781492448984833335435),(1296,216198623187353614),(1297,8633918500243850543278),(1298,229),(1299,102816619372691),(1300,132507124703408),(1301,3481969),(1302,1135030266030686301),(1303,3383659),(1304,94905289007684416478355482),(1305,1441187618644942865),(1306,6494024117452704669832),(1307,2974017),(1308,102816619380883),(1309,1135037413930401964),(1310,436899746758737937),(1311,1094477526070542490),(1312,2028404384168011861222355525255174),(1313,2170465435547780508135207559380998),(1314,11142315338119445266446),(1315,2398346971951317467150),(1316,1053944579265749130),(1317,2398346977998698528794),(1318,1071985919098314891),(1319,72846562344933164576014480),(1320,1071985919098216587),(1321,8191345281055680061587),(1322,32342381569829139229523994),(1323,13355929156954310008879),(1324,1103514963975757970),(1325,16980344941),(1326,122060489121946),(1327,55312525693450841385033775),(1328,8966176091093962686658),(1329,71939646493174924548374592),(1330,1080959577744744497),(1331,109412398870107956040917039),(1332,14020088508102268911676),(1333,1094495120404332698),(1334,13577366650333239574576),(1335,8412728729038447247554),(1336,7084252354570109820987),(1337,999917328870465671),(1338,68916963067816319242567830),(1339,8855301946026721869968),(1340,125359426732226),(1341,7084387452663326171179),(1342,131406001684566),(1343,9335137998015148163266),(1345,14362927238),(1346,1099011914909311159),(1347,133603213631638),(1348,1974494),(1349,8966135555399117086874),(1350,139104597319899),(1351,999917328870744214),(1352,819750799357165583),(1353,8781519470030828453931),(1354,19261038684),(1355,53332488175638),(1356,67103463608383186804678678),(1357,999919527894032538),(1358,133603213631642),(1359,1094498968359362743),(1360,3394610777814538313753),(1361,270248416054034446),(1362,1094495670092398678),(1363,8302034753246612430993),(1365,134156727967954),(1366,1292566082363932698),(1367,3210003717241516040217),(1368,8634076146574324023500),(1369,1441220604597829661),(1370,184174707966032),(1371,436899746759131150),(1372,508960090381434894),(1373,13356005721448725102666),(1374,132507124760752),(1375,132506118127792),(1376,12953297049),(1377,1026944423589068953),(1378,1558304301117038621),(1379,72846562326912168325677229),(1380,134702725243050),(1381,19261038672),(1382,53331682869262),(1383,6509772817),(1384,157234122432534),(1385,68916704768357243251392650),(1386,12765709902292852490266),(1387,23287570524),(1388,436899747497394202),(1389,1657386792527863856),(1390,193521630584924),(1391,53331683262534),(1392,1657386792527462417),(1393,53331682869270),(1394,1657386792527921249),(1395,1085498367248097449),(1396,564567761377705758646892470426),(1397,133605831123154),(1398,19194372110),(1399,8966189605742343536840),(1400,16175169744),(1401,1103515514603757734),(1402,193528073035868),(1403,1589839395724034140),(1404,123616834470152191827386402),(1405,190771777732688),(1406,23689642006),(1407,563003284097794077),(1408,76171219038350535755956428),(1409,4169432588352093814832),(1410,157236001693710),(1411,508966138500882524),(1412,282280554205729115229634494482),(1413,16980533468),(1414,1711436585126142012),(1415,157236001693722),(1416,16175161566),(1417,116010759110803),(1418,1925342),(1419,139104530301148),(1421,1049400842832846940),(1422,508960088569380911),(1423,130857051807913),(1424,133605830877365),(1425,8781695138458473398466),(1426,1414180314733232170),(1427,62870046267194771252543623),(1428,1058469622188753101),(1429,6751801097942045417486),(1430,133604757135541),(1431,1558296054712582203),(1432,53332488568849),(1433,53331683229710),(1434,8191340772507713495179),(1435,8966180598542350631106),(1436,1657458816243867756),(1437,19193348113),(1438,19194404886),(1439,11806425149669825175577),(1440,12282380423),(1441,1292583126337929242),(1442,123623216985055448723996682),(1443,123617277192009961460531234),(1444,14631461015),(1445,2028456387322249135360833805762570),(1446,37783101295536166142435376),(1447,1558314197728321565),(1448,12953297041),(1449,1914091971287842864),(1450,1914091971287580689),(1451,13356465095208189386826),(1452,125359158288584),(1453,12282151047),(1454,289712427268365146958739079202),(1455,8966117539350199099539),(1456,1013431975707648145),(1457,175933739245628),(1458,52174511276858908223245567086349860904),(1459,29058318350),(1460,134702725242923),(1461,76473192157756421884493998),(1462,43985431379985),(1463,62127373238289),(1464,1288079527045734425),(1465,134155653800114),(1466,12282150963),(1467,71938244396500788295458962),(1468,76171219038350535755956427),(1469,6751918194281941524528),(1470,1581105),(1471,13577672901705373409360),(1472,157234122432529),(1473,8966117539901095518355),(1474,8377184878184582828580199610146858),(1475,133055538421906),(1476,4169432579004432842800),(1477,1558314196654506013),(1478,12953321521),(1479,66498742309027761852973196),(1480,999917328870269063),(1481,601707171482019217629267410998),(1482,508960090381041686),(1483,9335079443521531822237),(1484,436899197137166362),(1485,1999017),(1486,508963939007725616),(1487,12282306710),(1488,14020088509751939129436),(1489,1085498367248244934),(1490,132506319511753),(1491,9335156000865027162198),(1492,130857052070089),(1493,1085498367919333575),(1494,626470506440747354462891819184),(1495,1071980970558021767),(1496,8892402627796627103889),(1497,133606502392010),(1498,130307833028746),(1499,106114684526737),(1500,1085496717980950733),(1501,508963939007463441),(1502,132504104468625),(1503,62871706699349633019265160),(1504,999917328870596743),(1505,31737992437986521172475938),(1506,563013731606036540),(1507,16980345013),(1508,14352192925980401221638),(1509,8670960626972128403595),(1510,183632065593358),(1511,130857051955366),(1512,29059375130),(1513,3579082717203458818077),(1514,436899746758737942),(1515,139104396075209),(1516,102815746990219),(1517,129205166907531),(1518,73148203431966121018425546),(1519,596756016009306079611418329248),(1520,130857051168839),(1521,6369280803736230665563365718851643),(1522,9298240007917838819515),(1523,129205167038618),(1524,1657386792259166225),(1525,1878069770197811229),(1526,70730351792736861997449354),(1527,133603213631654),(1528,1292591923034980366),(1529,8965991420965225054342),(1530,8412710713539151020189),(1531,16980533480),(1532,2150183021712667094620374800023562),(1533,4169450593403546238990),(1534,4612172460518827057181),(1535,8781695138456325701800),(1536,1139544862318362829),(1537,157236001447950),(1538,8929066404873380454570),(1539,1089973926376145066),(1540,130855172120675),(1541,125358755643586),(1542,1071984269831356610),(1543,125358017364121),(1544,12281339943),(1545,9335151509363786129602),(1546,139103993299117),(1547,1441220604597854264),(1548,1288060833200660494),(1549,1441220604597854256),(1550,23623245921),(1551,16980443317),(1552,139102986543277),(1553,102816619602074),(1554,15772426455),(1555,76472970819354882764980384),(1556,139104530170037),(1557,4612167953617241980942),(1558,4888650044064862661540323073261762),(1559,139104596926637),(1560,138554908754100),(1561,138554707345588),(1562,1657386792259428400),(1564,116009685147786),(1565,1017936123144822919),(1566,102816082509963),(1567,1914123853098246158),(1568,28991823952),(1569,563003284097728541),(1570,106114617417873),(1571,37782510941179012280967216),(1572,1094505567106973866),(1573,1071953480082833423),(1574,1558304301117038618),(1575,37783101309046965024546833),(1576,94907429136242292008632335),(1577,1441220604597829685),(1578,14020966716625669070901),(1579,117269494144196338226946082),(1580,4611978784841981575194),(1581,14942272563556993163270),(1582,8412728729037172129949),(1583,1441187618846318617),(1584,122105197422654854925770786),(1585,819754099772031030),(1586,819734303528853558),(1587,120409073991837),(1588,16309305557),(1589,8781442908838572466311),(1590,1085463728873414798),(1591,129205167055002),(1592,16309379285),(1593,8892380107049778143374),(1594,8892402596458196713614),(1595,119861130453138),(1596,71939720181062681064751242),(1597,999920078253801619),(1598,8892402596457726746766),(1599,23624130657),(1600,1630361895557619754),(1601,1589821252104241226),(1602,436899747497394250),(1603,133603213615274),(1604,8781708649257623699594),(1605,106114214789265),(1606,133603213394067),(1607,8117409653533988520083),(1608,133605830910133),(1609,968374537145409671),(1610,12550750355),(1611,157236269916174),(1612,8265109719003764891705),(1613,626466576841461225469494444186),(1614,1360178899908419598),(1615,1950150451093954574),(1616,8966144560948835467414),(1617,873796744135131270),(1618,8966135548799832473746),(1619,1094498968963571890),(1620,1094498968963571893),(1621,16616688737389691836617105506075492358),(1622,73450582456316567458594962),(1623,12282355862),(1624,64684099083895969310842941),(1625,71938244391981243870298246),(1626,8892402627794479456427),(1627,8781668101465398689926),(1628,1441187618846277661),(1629,18136064235225958058344462),(1630,130855374209190),(1631,37783101309056312685494320),(1632,8744765618765524795548),(1633,9335151502766045298844),(1634,6862837375892594237487),(1635,1360113478899384337),(1636,130857051480199),(1637,72846562308897770487431344),(1638,4908892835657731691631724427624587),(1640,132507124908198),(1641,119861130215514),(1642,1071985919098724522),(1643,62127104802833),(1644,1657386792259026961),(1645,1008885488952279121),(1646,62128917135374),(1647,1080966175620202523),(1648,123159664394295),(1649,193522435891229),(1650,1504264404458881038),(1651,8264961062283716132918),(1652,2398328961401165651982),(1653,163425616307353245215308726278),(1654,8929021365024385925136),(1655,8929251051358054056050),(1656,8412584591307564245127),(1657,564559297937638673671957897362),(1658,837768498281513018),(1659,96768768688270),(1660,71939498793112749145948328),(1661,8781523980229606236330),(1662,8781523980229606236333),(1663,864790096045736000),(1664,824256600088977543),(1665,1135037413930442924),(1666,76171219038350535755694252),(1667,1071980970490773638),(1668,1094505567106941094),(1669,1094505567107219622),(1670,995415378779332754),(1671,8634076146023963771018),(1672,71937949244090909535092874),(1673,1134992874514653275),(1674,123159598211216),(1675,596759038582136557562832109744),(1676,16174882992),(1677,8264979100320718872634),(1678,227054520451086),(1679,1504261105521393734),(1680,1504261105521393678),(1681,8892398125847945052354),(1682,23623114769),(1683,8670987648018593210506),(1684,129208187142310),(1685,134156727574675),(1686,16980533484),(1687,1139544862251368620),(1688,8781708649256550097071),(1689,1013432525933666450),(1690,8781442908838773792903),(1691,71939351372291343630647342),(1692,9335115476167445512386),(1693,8670969634721742692491),(1694,1067475718978773158),(1695,589330187723269991831885406374),(1696,139104396075228),(1697,16175169712),(1698,914332989407846546),(1699,16980476085),(1700,132506722107568),(1701,122609976402086),(1702,1585335795895246939),(1703,8191345281055680061597),(1705,13355929156955920621615),(1706,130857051742377),(1707,8412701704141543784598),(1708,8043744303020015943879),(1709,9298244511517398925481),(1710,28991823964),(1711,981896331680506002),(1712,134704335896755),(1713,1914091971019145233),(1714,1135035757280059467),(1715,134702456807590),(1716,100617059385486),(1717,12953444525),(1718,1089973376687440038),(1719,15772401839),(1720,1071984816164249742),(1721,76171219038350531997565097),(1722,71939461899624601726845095),(1723,125909115519128),(1724,1818799),(1725,1080963972637270070),(1726,1855545175863730224),(1727,157233317101590),(1728,7121262966551994310710),(1729,68917073739262014017216666),(1730,19193520150),(1731,19193520154),(1732,8265105230254524530832),(1733,123159665287320),(1734,112163206635673),(1735,8781713157805590659276),(1736,1080994218401956011),(1737,1115127105272613118710286232465629873531076614),(1738,1067476271016509584),(1739,1360184397399375886),(1740,1134986279256858705),(1741,702640713217220636),(1742,8781442908838572515472),(1743,119860794843274),(1744,1071985919300223194),(1745,130857656164570),(1746,623989487541639162251899961403),(1747,132507124932784),(1748,12282093703),(1749,4612194984015663169596),(1750,68915413320611904489668742),(1751,71938244396500787288752267),(1752,824194469963628591),(1753,136125575894832257351907518491613175422997),(1754,1103480874954039442),(1755,1090001967412740294),(1756,8929061901823508881577),(1757,73752776995143152575160379),(1758,127555631227030),(1759,133602945179814),(1760,12282380463),(1761,133602945179823),(1762,39549157744366023161490262293113553030),(1763,71939498851661743459262606),(1764,70730536269184798213693594),(1765,133055941099616),(1766,8560253130484934369414),(1767,981870491076845706),(1768,1013430877135913114),(1769,878304191180750906),(1770,16174817453),(1771,102816283811987),(1772,118209782366361),(1773,139104395952301),(1774,133603213631657),(1775,15973703895),(1776,130304678707373),(1777,15680295474736128196625),(1778,124806650757288),(1779,8412557571359201657000),(1780,564559297457987292910505246854),(1781,1089950282312196177),(1782,11695686131284848214050),(1784,12953444521),(1785,981896331747737756),(1786,1099011914909573335),(1787,123615100178949695544115210),(1788,8191345281055143190685),(1789,579424854057182544332410159272),(1790,15680295474736128458800),(1791,8781438402490166026375),(1792,129758144315562),(1793,68915893003520062491336849),(1794,133603213631658),(1795,133603213631623),(1796,8929287105995609694383),(1797,1044953322795352199),(1798,28790628449),(1799,1013427574037168262),(1800,123705192759430),(1801,9298262511619103187123),(1802,8781474434036232470663),(1803,1058470170803429546),(1804,76171182144862937689759914),(1805,118209782366355),(1806,1026923531660001430),(1807,15200680128819680116784),(1808,4624941569227672839205303499243654),(1809,16175055023),(1810,1135040163179036841),(1811,118209782268039),(1812,138554706919593),(1813,589325654546643882297691291803),(1814,193522435891291),(1815,1004423126850265222),(1816,8892294512816187367510),(1817,1094495120404078731),(1818,157236001824782),(1819,100617059377302),(1820,102816082665619),(1821,68915929865476964667949194),(1822,100617462005907),(1823,67706598154436270779138183),(1824,119857236893723),(1825,1288149350664855566),(1826,1008926170479853643),(1827,8892402624496347234472),(1828,1085491767225467048),(1829,1071953480082833451),(1830,74055598854023832638193837),(1831,117659959230487),(1832,8633913996085943459883),(1833,123157517066336),(1834,1008905284121591904),(1835,837755298705260571),(1836,963872585039691799),(1837,100953939833753197487767566),(1838,3357573160184586780686),(1839,1630414672786972714),(1840,3948013091778749390865),(1841,132506722255014),(1842,23689814038),(1843,508960090381213718),(1844,183623408468015),(1845,1135024765653614678),(1846,1441214007528095791),(1847,1441187618913443865),(1848,8412557571358731714695),(1849,197919140020263),(1850,292764765258956817),(1851,26391433494550),(1852,131406001733718),(1853,16242098231),(1854,106114617442449),(1855,1094477526070567051),(1856,1099011913835569335),(1857,106114483224721),(1858,1067475719515660461),(1859,8744693534779314937998),(1860,837770148085809267),(1862,13577366650333239713840),(1863,8966176091093828468930),(1864,123315045737123898500644930),(1865,27649646684),(1866,31737992437989270488449058),(1867,8781695138458473472194),(1868,50180385215554181418736295569766285346),(1869,8215316761691995404733564278341698),(1870,599227663408486488831576866902),(1872,102816284008587),(1873,64684431138816591129526358),(1874,19194372122),(1875,129207851728951),(1876,8966117539901095764115),(1877,698111274731044878),(1878,8892357579155029827729),(1879,1837515931799576582),(1880,212947450041573385342862573574),(1881,7895909093815544946774),(1882,981902372282785819),(1883,157788307988571),(1884,14351864159359312551942),(1885,1999089),(1886,563012083009781857),(1887,1013430326238879898),(1888,133606434791593),(1889,117661167575191),(1890,963856087936098331),(1891,76171219038350535755694251),(1892,94911229201613497261588539),(1893,4612122917624391098390),(1895,15101075613),(1896,1085492869623062722),(1897,7896075755043330637840),(1899,123709420126232),(1900,589330187723269991831885389990),(1901,21542871137),(1902,72846193351488400675512465),(1903,1292591923102179357),(1904,508942496047513617),(1905,16980533489),(1906,9003105605290091569330),(1907,292766964819116057),(1908,139104396075184),(1909,1414163272303001629),(1910,16980533417),(1911,11584821020907001929754),(1912,13577366650333239771184),(1914,9335151504965135564994),(1915,13578424996242584346664),(1916,1139544311689920669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576232,get4 s2576232 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576232 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3032011c2a50045 0x252c6be4a8191a2 0x16bc6b681e704fa 0xa9404688f11502) (w 0x15240ef804911f2 0x113c74a4a819152 0x1cbc3cd83890c3e 0x2aa6386894b132e)) (q (w 0x2c6613e81e71ad9 0x15f45404aa99552 0x8c1b088250a92 0xd2447b822d0d3e) (w 0x233c69b804911f2 0x23418d88a9109e 0x8e18688bf11e2 0x8a024c61910ed))) (q (q (w 0x19cc55443498c32 0xa9434d86990bc6 0x307c4e58b188a93 0x2e5c56e85bb0ef6) (w 0x209477c85490a22 0xe1c1af836106ba 0x23e41528449071e 0xd2443b822d0c22)) (q (w 0x23d4479861511ee 0x23445488d1109e 0x8c18688bf11e2 0xd2614b84608047) (w 0x3b2447745499836 0x1a7e04688a90aae 0x2c52540c5571d69 0x1cbc49e87210d3e)))) (q (q (q (w 0xd8c01188d10a92 0x23445f88a911fa 0x2aa604f896e8d3f 0x16d41214b198dd2) (w 0x8c61bc8d111ea 0x1a8c5408d86999f 0xa9460d872f127a 0x22fc4548ccf11f2)) (q (w 0x1a7c43b88fd0046 0x1c9c4ea8aa88d3f 0x34de0ac834f199f 0x24f43908c51032d) (w 0x1522628c08d1152 0x2344688c510e5e 0x2a8a2a4c8a906c6 0x152443b822d013e))) (q (q (w 0xd8c01186a31502 0x23dc45f88a911fa 0x24f455445498d3e 0x2a8e04f8e5c8d3f) (w 0x19c42f18e5f17b9 0x35462988a8d0d36 0x29e21a4c349070d 0x35f646888f50bfa)) (q (w 0xd2252bc3ff14ad 0x2344688c510e5e 0x8c3518a81117e 0x7bc6b643499152) (w 0x3a1474e808c98a3 0x209433985470d36 0xd241b080971b76 0x152445f808d1152))))) (q (q (q (q (w 0x1a521a4c0230d46 0x7545784def8ad2 0x234447a8def0ce2 0x79c3398d6c9bdf) (w 0xe1c14080971b76 0x2346f788f9054a 0x1cbc372870b117e 0x2a0404f8197127a)) (q (w 0x21dc2a488a90046 0x29e26ddc6a30692 0x178c52b88f70bee 0x65c370878f1b76) (w 0x23bc1a48877013e 0x23d435185571502 0x152401188a911a2 0x15260ac8c588693))) (q (q (w 0x21dc47b822d1a6d 0x183e1b186130c1e 0xa942a4822d14f9 0x183c47c861910ee) (w 0x22a447e834911de 0x3fc19a4549917e 0xd22307c19903ce 0x18fc38a4a7d8c22)) (q (w 0x51c568834d019e 0x123420b83e10a56 0x29a43468a6d0c3e 0x24f439089d31456) (w 0x306c39787310e66 0x23418d88f3119e 0x179427183630abe 0xd242a4861511ee)))) (q (q (q (w 0x23f445488bf0046 0x122067ca7d11f2 0x33c1a48049854a 0x33e53e88f9117e) (w 0x2a8a20bc45b0a7d 0x21dc30a88f7045a 0x23bc1a488a90c32 0x152630c834888b7)) (q (w 0x152443b82a51cf1 0x116e22d8349117e 0x2f720d5c1ab05c5 0xd22171c6710ba2) (w 0x1e3c6a84a7d8c2a 0x25cc5238709012e 0x29f447b822d013e 0x22fc454854910ee))) (q (q (w 0x33c1a486a10046 0x1a0c34a409788b6 0x15264688d7d0ade 0xa5c2a4804911f1) (w 0x22fc22d8531012e 0x8e06783490046 0x1262a081d50ae9 0x8b44b98723069d)) (q (w 0x33e06b8630812f 0x24ea06bc38d0045 0x1c4c17343498546 0x116e252855c85cf) (w 0x9ea2a4c94f0acd 0xd6419a822303ce 0x65c0cc814101fe 0x189a13dc9cb0dd2)))))) (q (q (q (q (q (w 0x2f620fcc00f03f2 0xf142d5456f848a 0x632389c4370aeb 0x56a391c35904d2) (w 0xa0a355c6ab0da2 0x88c368c19912ce 0xccc1ad81e701fe 0x9ac1ac494f8662)) (q (w 0x29f6125835892cf 0x28824a7c09f129d 0x24fc0cb4a818122 0x45c4a789e09547) (w 0x2786513835b0666 0x2f6663185c11139 0x79c13c82930081 0xb9a13cc2970116))) (q (q (w 0x1fa2069c1bf01a6 0x27c02082470126 0x158c2548afc85cf 0x38d421b4d3795b2) (w 0x1dec3b786e913ee 0x24c6bec5671aa3 0x319633f87d518ca 0x37b41bd4dbb833a)) (q (w 0x37b6657804086f7 0x6540488def81fe 0x1db272fc141032e 0xbdc73cc67b0e7e) (w 0x2a7c73c4e8b944e 0x45c61c8e958392 0x58474583330662 0x1c8c6f34e8b944e)))) (q (q (q (w 0x4dc09c83350432 0xba46188a250d0a 0x4dc199472385ee 0x36ec74587231d3b) (w 0x3a2e048898e9b77 0x227a74fc57b19a9 0xbc475ac67f0cf6 0x22745ec80ce9d93)) (q (w 0x33a5ecc297054a 0x3b561678ecd8b82 0x1aae04c809d0d55 0x1c7a6ffc2471bfd) (w 0xe1c62a820b0556 0x1dc439b89d31566 0x265444e8add0ef6 0xdd4293883b112e))) (q (q (w 0x19442e14ef39036 0x19fc779464f8c9e 0x27346dd8efb824e 0x3bfe17b8e9c9dfb) (w 0x20ca780c9951259 0x3c161ba8f038cf6 0x282e05082451415 0x2b74020809f1aa1)) (q (w 0x39e47808a0b0892 0x3c0a6a8ca270cf6 0x6d46a88f018a4e 0x24c26a8ceff1e0a) (w 0x3a7417b8eff8cf6 0x36ee6dd8efd1aa2 0xbdc4f449c7938e 0x3c162528e9d1dfb))))) (q (q (q (q (w 0x2a0a4e3cdbb138e 0xa8c7454dbb806e 0x3c1e4e389ea9d17 0x3c2617b867b1229) (w 0x3c1c4e38f0b9d3a 0x3c1e0d48c64938f 0x3c3675d864d0b49 0x1faa787c5b51139)) (q (w 0xd62788c44b0892 0x2c1458782e70282 0x3c4e133835885cf 0x15e47104f158716) (w 0x28945138f151bce 0x27c67880409e2f 0x5a40cb838b0036 0x1ba478b81411cbe))) (q (q (w 0x289c0d485630ef6 0x67c78082e9144a 0x3a7417b8eff05ee 0x271e4e38f0708b6) (w 0x3c3254bc149152d 0x271c4f54cf18b6a 0x16aa4e3c9c71e16 0x26c62d4e5f8b7a)) (q (w 0x19fc779888a8137 0x2734632819d024e 0x3c2e0c183569e03 0x39e224fc49f1c25) (w 0xcd410c8de7047e 0xbdc5128685026e 0xd64780849f05ea 0x3c1224fc9c70306)))) (q (q (q (w 0xbdc77f8f011aa2 0x3c0474e849f1e02 0x354609b8e1c893f 0x154427a8f15144a) (w 0x127c78389c7033e 0x19fc7848894893f 0x27844f54f01893e 0x3c04785855109ea)) (q (w 0x3ea24fc9c7093e 0x63406d89c7893a 0x30324f0c1df04d2 0x19fc44e4f018762) (w 0x3c1e33f87f89e0b 0x1a1424c83f509c1 0x3c3624f81b69e17 0x3c5e2e082cf0c69))) (q (q (w 0x3c6611c82b50521 0x30c427083b112e9 0x35c40f886850936 0x3c6451287b70576) (w 0x35c60fe829483e3 0x6342be80b71875 0x7646b88353048e 0x3c2c1fa84e1076a)) (q (w 0xc4c18a82ef0d0a 0xbbe2b781f105e2 0x2e4c00783f717fd 0x14dc33c864d0cfe) (w 0x8fc4f08f0b0a76 0x5941ac8a2503b6 0x3c021fbc4a50aba 0x126c61884e10c9a))))))) (q (q (q (q (q (q (w 0x16f424f84a50d0a 0x289424f83f70f6e 0x3c2c0c643f79d92 0x33e229bc313062a) (w 0x2cc11c85370b7a 0x127c17783590162 0x12942ae8165144a 0xbbc05181c68163)) (q (w 0x138417d83b10ade 0x1a1418a849b1862 0x127c25283f70162 0x79c2ba40b19e1a) (w 0x2c424f81b28167 0xba450581f08163 0x3aec24d8e1283e3 0x28c0918cae85df))) (q (q (w 0x74a0f8c2f503e2 0xbbc49643f78682 0xbdc3b785670892 0x15d60838d848a6f) (w 0x19ec0208537127a 0x14dc0f881b68a6f 0x2c417b867b1022 0xa4a058c4a5093e)) (q (w 0x38ea0f8c2bb03de 0x34b229bc1e50026 0x5b233ccb0b1982 0x14da4f0c0170026) (w 0xd642be823f163e 0x1a8473c816117b6 0xba417b8a27144a 0x2f6e2fe869a9417)))) (q (q (q (w 0x1eda61dcb970786 0x9ea67cc2c9059e 0x15e40064d718546 0x2a5e28c8a969c77) (w 0xd624f1c5e313c5 0x3b26135869909ea 0x1a142e089e31e09 0x199c1788ec90f6e)) (q (w 0x9ac60249e38b1a 0x93c64a4c0583be 0x34bc33982ff0022 0xe7465b4c05980a) (w 0x17f46078f01801e 0x127c4f1857d180a 0x3ad24f1c58d0d42 0x17dc60783a300ea))) (q (q (w 0x12942ae858d13c6 0x303a4f1c6a1093e 0x2874602c6530746 0x199c58b84f30a72) (w 0x12942ae89e31d6a 0xd5a4f1c6a1093e 0x199c32b8f0589fe 0x1f463e883549e1b)) (q (w 0x12942ae8f0d1d69 0x278e4f186a1093e 0x3c3634d84f506ad 0x3b963338ee5162d) (w 0x1a842e082cf0c61 0x33be4908cee9e37 0x15924f1c9e313d5 0xd64288822313b6))))) (q (q (q (q (w 0x2545234f1d8d36 0x2eb42df4f1f8546 0xd643b982670ce2 0x3c6a2dfc6a112ce) (w 0x13d46ed4773906e 0x1e7a78dc5bf175b 0x1b92790cbc709be 0xe3c4b14b5396a6)) (q (w 0x2ed2791c2a50892 0x296428680710bae 0x59434c8b0b0d36 0x2b6a5dacc670a7a) (w 0x38ec3bc4adb854a 0x2f1c3728a2b15b6 0x50427a8169032e 0x38ee04f8a27144a))) (q (q (w 0xa9456d827b0f49 0x29642864f25813e 0x1c43048d2f0a72 0x15e479287790496) (w 0xd5c17b82e90f6e 0x289c5128e3b06b2 0x381473c4e3b8bc6 0x289c4b3826b02d2)) (q (w 0x38ee2528e3b1e4f 0xba43db857d15cd 0x17c42ff87d105ee 0x10451286a11c76) (w 0x3cae5128c0e9e53 0x14e479580151cf1 0x3cb6513869b1a5a 0x3cbe350840d0bbd)))) (q (q (q (w 0xcc2798c67b1259 0x340098f338386 0x3ca67948f2c9e6b 0x39c651281171ce1) (w 0x276279bc4491191 0x3c9c73888451dfa 0x3ca47968a27094a 0x28943018c0e9dfb)) (q (w 0x3c244ec4f2791b2 0x39c65138e7110b2 0x1a6c784c5391e55 0x3bf446c8e711e4e) (w 0x127c252855d13c6 0x20dc31849e38d42 0xf042a789c2906f 0x13442ae43c1877e))) (q (q (w 0x2b6c3bb8adc8a9f 0x2c0e2248b028eef 0x1782738c3ff15a9 0x2a540cb4efd8c9a) (w 0x1fbc28b87e09e4f 0x252c19482809e53 0xdd44974f398e5e 0x5244834f3b9062)) (q (w 0x26644b14f3d9062 0x14dc1ad4f3f95ba 0x30641404f418f6e 0x1cdc4e586e91466) (w 0x1f7c2258c410546 0x156c45f8c199122 0x10404f89e30a9e 0x3d1626888f09e87)))))) (q (q (q (q (q (w 0x39aa7a1c9e31e86 0x23f46218297054a 0x156c735c8bf104a 0x6747a28f478a9e) (w 0x3d2602089e31e86 0x1b9a383c7070e5d 0x234479087731e36 0x272c02b4f1b91ea)) (q (w 0x1dec084810d063e 0x15e22485651cce 0x1a6c0cb85e316a5 0xe1c02b851102f2) (w 0x3c8c1c783390676 0x23e41528449013e 0x22442ae88251e36 0x233c479884f117e))) (q (q (w 0x42676f8c9680af 0xc7e29b89e106b5 0x3d140ce84d100ad 0x1c1e3838388871f) (w 0x149629285210e85 0x1047a4838f1e85 0x14442b2438f93c6 0x253c391877b13c3)) (q (w 0x112c2ae81651ae2 0x1f7c0da809511e2 0xe3c4f184d1117e 0x2ed42ae47238082) (w 0x277e0f389de96a7 0x13445138b530369 0x39aa391c38f0e46 0x3c725a9c041033a)))) (q (q (q (w 0xa942f1869b09ea 0x3c6c47c84491e4a 0x22fc2ae809f16a6 0xe3c4f1804111e2) (w 0xcd21c7c4d10e46 0x278e3bd8723993e 0x3a2a5a9c6e9192d 0x1f8c45683630222)) (q (w 0x34da64fc917112a 0xdd44ca4e6b82b2 0x3b7e45c881d116a 0x327e0118c65193d) (w 0x27aa78dc67f1111 0xe3c0118f2198ca 0x19fc77988a09e47 0x238476e89269de7))) (q (q (w 0xe0c774892c9e87 0xd3c33d822d1e86 0x1cbc1c38297054a 0x65c370893d1352) (w 0x206c04f8361028e 0x3bcc78d867f1132 0x27ac0ce8041024e 0x27241c780231e46)) (q (w 0x4dc4f185669e47 0xa8c225809513c7 0xe3c79180410fae 0x158c22185249e8b) (w 0x27544cb88830ace 0xdc4103871e9107 0xe1c1c4828106da 0x3b7a1b8c70d0e6a))))) (q (q (q (q (w 0x22e42938375163a 0xa9445a4edf903a 0x199c4418ebb06e2 0x27c33d88b71dbe) (w 0x22bc7a2819d103a 0x104093883f114a 0x3c8c18d838f0046 0xd8c6cc89e29dbf)) (q (w 0x350a4f1c09f1656 0x299426f8abf1b2a 0x36c24f1c9e3052e 0x149c7934d95941a) (w 0x20c44978cdf1e8b 0x8b457788e09e93 0x2d9426f85b51dba 0xc6c350882b1066))) (q (q (w 0x10ec6be4f4b944a 0xa5c7a48abf1e9b 0x36566ca82a5013e 0x278e02089e3033a) (w 0x1fb47a7c44b1af9 0x14f404f867b1616 0x278c020855d036a 0xe3c0118f231dbe)) (q (w 0x13cc29c8c049ea3 0x19ec5078b0b0cce 0x3016512809f1656 0x24b4493857b13dd) (w 0xd3433d822d05ba 0x65c37089a9069e 0x3d4e4188cdf06c2 0x3d0a507cee3141d)))) (q (q (q (w 0x51c1a7822d1dd2 0x26a439783851e96 0x3d0e51286e1127a 0x65c0a38ee31065) (w 0x3d4c33d8a0f1e86 0xa6414e809f0082 0x283e6028297054a 0x15744f18f51033a)) (q (w 0x3c8c1c780230082 0x16bc5dd49e39dbe 0xe14182871e9dbf 0x24f44d4872f069a) (w 0x20a40a381970dc2 0xa8c14e87e3033a 0x49c1b18b2b0532 0x3b8e42b890d0636))) (q (q (w 0x6d433d8ef91229 0x3d0a0dac8d9144a 0xa6414e89130cf6 0x2cac0cb8297054a) (w 0x6744148361028e 0x27c7718917036a 0x22b479180230082 0x35b20dac38f13c6)) (q (w 0x3d3c3ec49e383ee 0x4dc19a4ee39186 0x1c2c14081e71e87 0x3d2e0a381970dca) (w 0x35f42248edd1191 0x3d2c14b88bd118a 0x27c771819d103e 0x230c79180230082)))))))) (q (q (q (q (q (q (q (w 0x6d61c781b51146 0xe3e4d483630b95 0x2afa0dac4d10369 0x1c2c4c84ee3852e) (w 0x225c38f49918dca 0x2441518b2a8e3f 0xd546f085369e47 0xe8c1ce85a29e97)) (q (w 0x3d4617887d09e9f 0x6240c2842b181d 0x20c05f4f5381ee 0x19e626b86789eab) (w 0x3d5e26f8aef1861 0x242441981491a6d 0x3d6611f83589a6f 0x62a751c1611d45))) (q (q (w 0x2c0b64f5b8102 0x258c79d4f5d8012 0x9042ee4f5f870a 0x3f27b0c6a112ce) (w 0xd5a07ec13f093a 0x1edc18f4f639bce 0x20413380bc863f 0x15e46d4800d06b2)) (q (w 0x30627b2cc23008e 0x9a40c24c19813e 0x319460c4f6786b2 0xfbc0634c198082) (w 0xd640c5826717ea 0x3c023800d0102 0x20f27b4ca2502ca 0x3d640798f6b8cfe)))) (q (q (q (w 0x5947b48f411ece 0x647b54f6d944a 0x28947a9800f002a 0x79c2de82209edf) (w 0x28943508bd89ee3 0xc2c1b9871e97b3 0xd641118707148e 0x3c5ec871f9076)) (q (w 0x6441e4f739142 0x1c7c14b8bd9146a 0x19fc7b988a106b2 0x3db40ed82030096) (w 0x59404f81271ede 0x3d6407981d68e3f 0x3d4c3738f691ece 0x2f66512816511a2))) (q (q (w 0x1c344ea83230331 0x3d4e04f870704fe 0xa5c1528ecd11f1 0x76c4688a250d42) (w 0xd641118f529d9b 0x22445ec8ecd0082 0x1c7e0b280410e3e 0x14f45da80f3191d)) (q (w 0x15740da8c190e3e 0x1f3c5e4801a8e3f 0x3494066810f0fb6 0x1c744ea81970332) (w 0x1dec18583450e1a 0x9ec3838a4704fe 0x253a13dc31b013e 0xd1602081651416))))) (q (q (q (q (w 0x1f7c2258d711881 0xd16020809f068a 0x99c053813b0179 0x379c0408f671eb2) (w 0x1c1e5128f6506b2 0x1f3e0cc80ff1c39 0x27c13f870d13aa 0x38943bc4a0b944a)) (q (w 0x282c14b82a5146a 0xbdc51383590446 0x1c1c02581db129e 0x253c5da83451eca) (w 0x308c0208a25144e 0x15740da871f02ca 0x1c1e4c68eb4868b 0x22845fb84491e1d))) (q (q (w 0x1c7e33f8eb51afa 0xd14020809f1df6 0x282c02b8f469417 0x15e1a280411832) (w 0xdc2505c3150f6d 0x6c0dc874b0546 0xbc07e4bb58efa 0x3f608b8b41066a)) (q (w 0x5a40cb89d51769 0xdd47914bc98282 0x30663be801b17b3 0x9ec14b8d5b14c9) (w 0x8fc53e8f410406 0x253c1748a250d42 0xc6c5e483590446 0x29f6020809f0aba)))) (q (q (q (w 0x10453e8c19135d 0x170400a883694fb 0xa5c1518a650036 0x49c350820304f6) (w 0x9ee5128a270082 0x20de5138f591cf1 0x379c1ac822304f5 0x1044a782f7106e)) (q (w 0x49c5e48a7d144a 0xc6c2ae8041013e 0xd1402b80fd144e 0x5a474a427b836a) (w 0x143241bca2709fe 0xed41cf83b30aaa 0x8746194a7d8742 0x4c0258a351793))) (q (q (w 0x71c1ac8a25047e 0xba417b8a2714fa 0x157407e8837129e 0x93c00a87728097) (w 0x38ec4b385f11bce 0x253c51283591e5a 0x9ec41b804b0082 0x157402081b501fa)) (q (w 0x18ea025c057068a 0x23f41ba8db1163a 0x2b40bb819684f7 0x1dec36289d50aca) (w 0xa8c2258d7106e2 0x3c720bbc31b013e 0x112479282a50bc6 0x5dc3ef877311f2)))))) (q (q (q (q (q (w 0xba413d8f590dce 0x3f44c98169129e 0x23cc04f8127144e 0x2094468884f11ea) (w 0x15741a280570096 0x5ba025c041036a 0x391a02bc0090016 0x36320b7c6a11bca)) (q (w 0x5de0ec80471eaa 0x1a6213dc1591111 0xd163398d8d0a96 0x31c137842f181d) (w 0x75c04f8f4d008e 0x3c7b5463b8102 0x20de0418c0e8ee7 0x8c33f8d7b1af9))) (q (q (w 0x253e0258041013e 0x2fc167800d014d 0x28d60c7813b018e 0x7640238033027d) (w 0x3ab451a80f702ee 0x1dcc31d8837129e 0x58c0af84f50a02 0x12c0118c9f0aba)) (q (w 0x22620bbc1b50082 0x14ec607463b8cfe 0x1a841d18f008ee7 0x1dcc41b818a929f) (w 0x6d464f863b02ee 0x8c4a7855d0082 0xbf438341778096 0x253c1a2815f09fe)))) (q (q (q (w 0x379410e80c68c77 0x27bc77283f10276 0x20c50c8eb517ee 0x270c1a282fd181e) (w 0x4ee2ae853d1eb6 0x4ec0798837030d 0x18ec2ae853d1386 0x15744a781771e42)) (q (w 0x4ee0258023036a 0x2c7c198864d1ad9 0x2afc169821503ba 0x4fa0bbc6a11d76) (w 0x152c61042d381ee 0x18ee3db8f3487e3 0xcd4180821917ed 0x1fc0c381350666))) (q (q (w 0x289431d857901da 0x85c09f41358a96 0x3cc08a8017066a 0xfc47954135826a) (w 0x75c08b8990827f 0x5040b1815f032e 0x57c39f81d6830f 0x2140c5470782c6)) (q (w 0x1c1e79587070a76 0x21044d783631e45 0x3c00a80190036 0x2f2383c0410e0e) (w 0x75c14b80471b52 0x2040b1815f030e 0x3cac29d818a830f 0x204020809f030e))))) (q (q (q (q (w 0x10ec7718778830f 0xd8c6be872b1b62 0x21d442089af11c2 0x3c00a8019073e) (w 0x10404f86a10746 0x1dcc0c387068ee7 0x3401782d2830f 0xbe08b8579066a)) (q (w 0x3cca169c7731e55 0x58c0af8579838e 0x3cc076863a8e0f 0x62c03f818901ee) (w 0xbc38382d30a76 0x3b63b98a25030e 0x1c1c1a28a250269 0x289409f8f2b005e))) (q (q (w 0x39e416e89ee805f 0x65c37089a906a2 0x1dfc286822d0282 0x641cf88751082) (w 0xe8c00783a1002a 0x1574076853d005e 0x6d4350813b013e 0x3b602580230082)) (q (w 0x1c7a079cef30045 0x49c0798687013e 0x3b402580230082 0x1f5c5ec881c81e7) (w 0x51c7a241359172 0x283479187cd0fde 0x4d6020809f026a 0x289435084d70e75)))) (q (q (q (w 0x4ec2da80ce8277 0x2c746d888b5052e 0x1a8445c881d06ea 0x36543b98041144a) (w 0x39aa09ac041026a 0x5e42b2413b8a32 0x3c8c1b88997159e 0x1f5c40e82a30896)) (q (w 0x27c18d883f115e 0x3cac29c8bda82f3 0x5400c8bb4830f 0x51c0cb89d5030e) (w 0x30141518a650f9a 0x104093809f02f2 0x546e941798636 0xdc415288b5030e))) (q (q (w 0x22bc40e809f1106 0xc6c093883f114a 0x15740bc8a0f0082 0x3b407980fd026a) (w 0x12c0118041036a 0x3b628b8e6a8097 0x3ce19083231ced 0xe2407ecf391429)) (q (w 0x1344025413581e6 0x5e61ea8d288097 0x61e0de81bb0505 0x24f44d4872f0db5) (w 0xe5c46e42d38dc2 0x276442c4345872a 0x19ec48a873f05ee 0x12c33f8895144e))))))) (q (q (q (q (q (q (w 0x259a1b8c04b11e2 0x2d040e246db8282 0x1f8a38fc35513b2 0xa9415189131dba) (w 0x1dce46c890f052e 0xd8c414802f122d 0x23643b98b2b06c2 0x22b42ae89eb013e)) (q (w 0x10402588f106e2 0x3044141402f836a 0x1344017404b8696 0x6d64e688fc805f) (w 0x13b21b8c6a11911 0x23e21fdc4ef07f6 0x3c0c41247738cfe 0x220e29e869a906f))) (q (q (w 0x253e51286a11da9 0x4c00680170ef1 0x246c47189b092cf 0x145c482499190c2) (w 0x1e9431249b19256 0x283e3358eba939b 0x286628885e30eed 0x28d62da86a11819)) (q (w 0x16d42f88c131311 0x18cc16487d89313 0x29f6350843b0896 0x2722595c4e30a9d) (w 0xbc59588c10ab6 0xfe4288850c9657 0x28d62688a34976b 0x2c925ecc64d0d09)))) (q (q (q (w 0xa5c73b4b25845a 0xccc56380ff180b 0x19340f381f719fe 0x28d42d586690cd6) (w 0x21c435085b51d76 0x28d60178b2b117a 0x27c2ad8d7d117d 0x28d4464844910e2)) (q (w 0x153c2ad8e2f13d2 0x2cac39f84df1186 0x146440f402f805e 0x2cae2248d7c946b) (w 0x29f2608c5fd15e1 0x304e22488c90bfe 0x14da60cc5191589 0x19f43b64c8984ce))) (q (q (w 0x318c0068013002e 0x327e0a38196991f 0x3ad433e84d11121 0x36362688e7a9ae3) (w 0x1da26b8cd71113e 0x365660c8b5396a6 0x36c61ff814916dd 0x374e3db80170909)) (q (w 0x20bc71dc09f193d 0x27c7214e479166 0xb1c6f24e799156 0x3ab6314802e9d2b) (w 0x325a75ac38d005d 0x142766c5190e32 0x3ad40d484d118ca 0x1edc3e84051805e))))) (q (q (q (q (w 0x3d44632c2cd058e 0x3b564dc838b058e 0x34b433c8ec91a5d 0xe3476a819f0cce) (w 0x19e60178d7100a2 0x3b764dc8f4b1e19 0x5ba771c7b70909 0xe2c75d866b059a)) (q (w 0x5be0178d711baa 0x16aa779cc971cf1 0x3c0610a8efb896a 0x3c0e45a822d124d) (w 0x1faa786c6e9032d 0x1f5c3f487ef12c2 0x162c2318b009e3b 0x3032231c3bb077e))) (q (q (w 0x134434288d10c9a 0x1a8416a87d1043a 0x3c863d28a6c9603 0x6d447c88f71e1a) (w 0x2c0478a814109a2 0x3c4404f838b052e 0x5bc75a81a9093e 0xbc350867900a2)) (q (w 0x17a33ccd710082 0x7ac03980430806 0x9741b282e1053e 0xd3c1a8827f0506) (w 0x1b8437289a90e16 0x1f8c04f8147032e 0x24340cf81a91052 0x10e11688d710ae)))) (q (q (q (w 0x258202fc26f1a59 0x1ce3f18cdb012a 0xbc45680431d69 0x19e444a89110082) (w 0x23fc2ad8ce08087 0x35c476a89131b62 0x20a402188951222 0x6a433c87e3033e)) (q (w 0x2d3a14fc02f1d6a 0x156c47f82e196a6 0xa7c48b849f11e2 0x3ad40cf8829013e) (w 0x1a8433c89110086 0x9fa021c041005e 0x2fdc6b6429f813e 0x79400b863a86cb))) (q (q (w 0x7740ef82d48c77 0xb543338db88cf3 0x35b2580c6791a5e 0x1a6c696851113be) (w 0xa5c0208b0104de 0x3ab4788838b0cf2 0xbc1c681a9013e 0x1a6a4efc0410086)) (q (w 0x6a45de4b0193c2 0x391c2938a9496a7 0xba5dec92b105e 0x1a842314ce18716) (w 0x35c618a8eba88c7 0x118c31d838d1d3a 0x2d4c67082c7059a 0x36e64ef802f0086)))))) (q (q (q (q (q (w 0xe32723ce8d19bd 0x3a760178e8d8352 0x12a756c09f0a91 0x1c2c37089a9045a) (w 0x35f4454404b8dca 0x3fc08d81990096 0x32ee1168cba8097 0x32ec662ccc51169)) (q (w 0xccc19a82dd03ce 0x3b5604f8f110096 0x252c45c8e1f1169 0xb740f382811976) (w 0x3b540258333066a 0x22d2025c09f1e22 0x4dc1c64cbb99b2 0x5d441a4e1f805e))) (q (q (w 0x1e6c05681971c8e 0x1c344a586c513aa 0x387c19a81e70502 0x12c1c582971e3a) (w 0x3c44560809f177a 0x1044ef8db91d3a 0x1f42025c02f0086 0x5d61638c6505d2)) (q (w 0xe2a362c38b1372 0x2d4c362846302ea 0x5d6025802f0086 0x328c0b48f591c41) (w 0x289c38f89b9022e 0x118c6be88d088c7 0x27c788811b0aba 0x65a362c38d0352)))) (q (q (q (w 0x1c3478a89d50282 0x8541408de70e3f 0x1b14199833503ce 0xe2c4dc8297013e) (w 0x12c01780430082 0x149c73346c582ea 0x46c47c88fd104a 0x1c7c16a49df81fe)) (q (w 0xcd40f382150502 0xa5c1c6849f13be 0x1b14746809f0716 0x1a840258ac102ea) (w 0x12e01780430082 0x1b943858b7d12e5 0x67c5c0882882eb 0x2540ba838d0d8b))) (q (q (w 0x2d4e5a9871f8fc6 0xb1c1668dfb1ca9 0x1045a988ad0716 0x243e488890f005e) (w 0xbc4568e8d0e3d 0x1c7e02580411222 0x3c5413784f50d35 0x118c19a82151caa)) (q (w 0x156c4788eb5093e 0x1f8c33c8db111fe 0x2b044148ce11d1a 0x244448789130e3e) (w 0x1a84021804b11b2 0x3bcc40e4043805e 0x118e5be82808097 0xdac1a7834d0456))))) (q (q (q (q (w 0x215c4868629122e 0x20a4456889511ae 0x18862d786208457 0xf142ef85e31a52) (w 0x28141fc822303ce 0x336c5b7827f0502 0x1c2c11589131266 0x1b8437289a91456)) (q (w 0x20a43f186c5028e 0x6a404f8051115a 0x10c3508eb5033e 0x255a028c02f0082) (w 0xc7a0cfc697083a 0x8ae6f286a11b42 0x1a841b88da10a6d 0x14046f9431f9bca))) (q (q (w 0xb545f38241092a 0x2b041c6838b0352 0x14401780430d42 0x6a4645471f82de) (w 0x8747ab8684921f 0x8824abc1dd0d42 0x272c140813d03ce 0x1594581877b0b5e)) (q (w 0x23f43ef8527054e 0xe4424f88f9104a 0x3c4404f86a112ae 0x159a09ec90f1582) (w 0x2fdc603822313b6 0x1a62110c38b052e 0xd5427a85011dfa 0x13d63508359180e)))) (q (q (q (w 0x10404f8f110441 0x153c2ad81dd027a 0x1c7c487838b043a 0x10c020805102de) (w 0x30fc372413d805e 0x23c424f82e709ea 0x153c2ad813d112a 0x27c1c6838b052e)) (q (w 0x14438f81dd121e 0x171401786a10082 0x4540e140518086 0x4f619983311682) (w 0x5be19a8e3f1945 0x17c41e08a0b0d2d 0x15947798d9a8443 0x27c38689d5132e))) (q (q (w 0x390a173c09f0502 0x245c414836b0f5a 0x28b417388ad1436 0xb1c11042e7813e) (w 0x12540cf869a8443 0xb9c11082d504de 0x376419a82dd03ce 0x104350855d0236)) (q (w 0xe340d48ac10086 0xbc028838b052e 0x3fc0f38a20833f 0xe2c14b83330662) (w 0xbc0288041013e 0xb9e76288a88443 0x8845128d710f6d 0x886017838b058e))))))))) (q (q (q (q (q (q (q (q (w 0x6a404f8f110869 0x1b143f144f58eaa 0x1c344ea84f5115a 0x4f40b781e70502) (w 0x125479783f9073e 0x88416a826704de 0x6a414b809f033e 0x1041c68ac10716)) (q (w 0xbc02880430d42 0x9046f98494827b 0x15746ec82e90456 0x39dc50b416f8d42) (w 0x2d044ec80ff03ce 0x127a0cfc3330662 0x1a846f386e71372 0x140424a422185d2))) (q (q (w 0x377c0cf822117ce 0xe341c5829702de 0x1a8409e8a271582 0x10e01780510086) (w 0x3d0a09ec1f70661 0x10c1c6838b042a 0x34ba017c02f00a2 0x1a62021c1df0cde)) (q (w 0x3b8a028c6731e16 0x21520b7c0171bca 0x88600b8013001a 0x8ae0fb85bd06c9) (w 0xb2c16280510c75 0x157c1c5838d0362 0xd966e7833280a3 0x6c4701835713b2)))) (q (q (q (w 0x6c224fc38b071a 0x13d61c6838b05a2 0x2b2a280c91d12cd 0x1b162ba854f8892) (w 0x27c22481471599 0x1c7e3f8880f0ff6 0x15d2173c2e71b0d 0x375c0cf417582ea)) (q (w 0xe2c14b8e030666 0xbc6bb8050833f 0x2592028c55f04ea 0x131466047ad8892) (w 0x243e33986990d2e 0x6c416282cb0c76 0x156c1e0838d0716 0x157c13a802f00a2))) (q (q (w 0xf060d18e8280a3 0x293a110c9030441 0xfc41e085ff058e 0x60c34d49578d42) (w 0x1ba4307828092cf 0x3c44580460f9396 0x255e2af895704de 0x255c13a862905a9)) (q (w 0xe2c1c681a30ef6 0x2816788856692af 0x183c3bd8957059a 0xe2c0d18297013e) (w 0x231a028c051071a 0x25bc1ff88a317ce 0x22fc0a0855b1182 0x27dc2ba8197086a))))) (q (q (q (q (w 0x255e3bd876f0dd2 0x1a8421d844914c5 0x293e4b788a2944f 0x1ff460989570acd) (w 0x9d40178051013e 0x293c46049578abe 0x22fc0a0855b1846 0x2f1a527c575032e)) (q (w 0x24f43b785630a22 0x14404f87fd149e 0x298e2af8275005e 0x25bc141895b1145) (w 0x156c19a88c103ce 0x65c45f80ff0282 0x272c37485750332 0xb3c2dc8a269603))) (q (q (w 0x112422588c90fb2 0x33fc580877b0ace 0x27c3fe895714c6 0x157c13a802f00a2) (w 0x31241358bb280a3 0x12e04f804a92af 0xb9e73c855b05cd 0x28b42ad8eb311f9)) (q (w 0x15d43f84a278abe 0x158c28b8d9894c7 0x27c3074b018ace 0x1dec5c0c29716a7) (w 0x1f7a609cb01177b 0x30fe22587e10ab6 0x283c3f64c498ace 0xb1c31d844b0cf6)))) (q (q (q (w 0x312451285671e22 0xe340d18c13177a 0x149c4184c138716 0x1c7c3628c65925e) (w 0x9d40178c8b8ac6 0xc644184cc18abe 0x24bc66f88b50a02 0x289c1738add0dc2)) (q (w 0x158a173cbbd1982 0x2c643bd43199a26 0x1ba4271804b177b 0xb9c18c804b8ef6) (w 0x304c27a81b1058a 0x9d4017838d0716 0x2d4c3bd42e78abe 0xa5c16582cd140a))) (q (q (w 0x1f9a173c2e70716 0x594611863b0896 0x157c61f84a50aba 0x312218cc2c70ace) (w 0xb5478a816508b6 0x9d401781b10632 0x112448e43198abe 0xe2c1688567033e)) (q (w 0xe3417382750632 0x2b7448e419f8716 0x68c1688d13093e 0xbc0cf84e31602) (w 0xe34173855f04ea 0x2e041c5419f8716 0x30ca0cfc19f0ef6 0xe2c10a821d17de)))))) (q (q (q (q (q (w 0x67e173819f03ba 0x15d43f881470ff5 0x289431d42e79b0e 0x145c54a8aa88633) (w 0x127e1658bb688b7 0x325a27ac2f71c51 0x283c4f44a05813e 0x112446088c90ab6)) (q (w 0x1dbc2b185670a2e 0x1ff404f8a4f127a 0xbc028819f119a 0x2afa580c55f04ea) (w 0x35f453e843b04de 0xc3404f86c51192 0x9d401787fd0ab6 0x116c460430d8abe))) (q (q (w 0xc3645188cd061a 0x67c1868b0119fd 0x255c463430d80a2 0x308a22dc3f907fe) (w 0x149c460881f02ca 0x2a542ba4a7d8a2e 0xbc3fe855b117e 0x293a580c55f04ea)) (q (w 0x233453e809f152a 0xbc028819f0ffa 0x62a527c55f04ea 0xd5c1ac80b104d2) (w 0x207c2ad8165117e 0x144428b85271182 0x2c646686a10abe 0x9fc141820503d9)))) (q (q (q (w 0xd6437c822314fb 0x40c0a081570d52 0x1ba40cc8197019a 0xc6c2b1877b1396) (w 0x2c446088bb1086 0x9d42af802f0ffa 0x31325a9c051033e 0x304e0cb8b818ec6)) (q (w 0x2c4580809f16a5 0x1440cf8a4f19fe 0x128407d40b1861a 0x5da0c2c1850316) (w 0x35f4464843b129e 0x76c45e809f0d8a 0x1440cf87fd0162 0x5de2af8275005e))) (q (q (w 0x112c464894f0fb1 0x24f43b7856515ba 0x156c46085171552 0x22f44668177117e) (w 0x67c45180b103b6 0x2bcc5cd417780a2 0x27a40fb8b1f061b 0x67c05884a50d42)) (q (w 0x1ba43e744a180a2 0x145c46285630ef6 0x156c04f88cd1182 0x1440cf84a1117e) (w 0x1460bb80b103b6 0x18446458b511e21 0x48a058c5670d46 0x5de198833303fe))))) (q (q (q (q (w 0x15d2058c1270161 0x2c43bd819f8dd2 0x128651287b68163 0x1f3e1bf80511511) (w 0x253e04f8f110a91 0x2c2a362c6c51259 0x1b14527c6671e16 0x1294093855f0c52)) (q (w 0xdfc02880b10cf6 0x18a477686c48163 0x2c8400b4af38cf6 0x2fbc4eb81770b3a) (w 0x1b120bbca2505ee 0x14435181771512 0x19ec252812706fe 0x5dc35146c58162))) (q (q (w 0x37745798e2882ef 0x2c605886c503ba 0xb1413788830361 0x278a362c38d0716) (w 0x14458a488383ba 0x167432d49e386fe 0x16445ec4af38662 0xcd42d084c09603)) (q (w 0x2e6e25c85a896a7 0x2c046fa8683065a 0x2d4c61fc47d15e6 0xa5c1538ed29893) (w 0x23dc2f289611b4a 0x23e404f844913c6 0x2a242af88fd1152 0x322e1bf80510162)))) (q (q (q (w 0x14423e8c490d45 0x2582624cc8b06fe 0x322e0488451054e 0x2b7447b8b1111f1) (w 0x24f44fe876f189a 0x56428b8aa90dc2 0x330647788fd1152 0xcd2670cb490665)) (q (w 0x1a14689c4b30b2e 0x35de3518ce11ac2 0x2c0432986831735 0x35dc5a98af3065a) (w 0x1440588cc10d46 0x13025cdcc4906fe 0x3584342459f8b3e 0x97e28b825e9893))) (q (q (w 0x330645c81591215 0x2bca6b0c1590fad 0xbdc0bb8c3f19c2 0x7220bbca870d46) (w 0x5da6bbc11d023e 0x1445cd82f7027a 0xe2a09ec12706fe 0xb541c54177980a)) (q (w 0x79c0bb4b9b83be 0x27c3684c058662 0x36960a08ae29b43 0x1ca2602c0ff1809) (w 0x1df4394c527028e 0x21044d787790efe 0x68c2da8b9a9b73 0x23f44548717104a))))))) (q (q (q (q (q (q (w 0x102454c4df584ea 0x1ba473c4a999536 0x28b42b1877b0096 0x36e400a8c0b1532) (w 0x9d475d8b9b0346 0x28941bf80510abe 0x37d408f84b3071a 0xc541c6868513c6)) (q (w 0x301416e80e10602 0x12e07f813d0162 0x1fb25cdcdbd1865 0x165c3514c058896) (w 0x14419a8db99736 0x27c66e4df586fe 0x4f40258df49bf7 0x22e4116892a8097))) (q (q (w 0x387e20f850a9beb 0x12e09e88830095 0x152604f84490a91 0xba45114e2191f2) (w 0x38fe701838a9447 0x1a8c51185971865 0x38fc1988e47962a 0x14413a80ff129e)) (q (w 0xcd273cca2506fe 0x14413a8e791c8e 0x275c6d64e4786fe 0x118a6d6ce3f0662) (w 0x3c442b3877b1396 0x289471f4463813e 0xccc19a81e708c6 0x4f4723804a88c7)))) (q (q (q (w 0x774712404b8f9e 0x38960ee8e28827b 0x34763b7844b1a39 0x37a271fc24b0bc1) (w 0x37a600981e5001a 0xcd43298c3f1691 0x2fdc2cb8591149e 0xffc6fd4a4f8cce)) (q (w 0x2d2647c88f711de 0x144351855f149d 0x1bec53e4a4f86fe 0x100c3bd86af1396) (w 0x27c2248dfb0ace 0x23dc0808103045a 0x233c47c8e211152 0x49c52746fb909e))) (q (q (w 0x30bc6974a4f8096 0x326c54c816a94fb 0x26f426684b31816 0x1eb4512811d01fe) (w 0x1dbc2b185670a22 0x1445a88d85127a 0x388407f894f06fe 0x3fc3e7804b0162)) (q (w 0x2d4c2cb8c488f5b 0xc6c58a86fb0d46 0x1f3c058837f00a2 0x1bee3d683350666) (w 0x38723d6cd1b1155 0x38845a480ff0d8a 0x14458a89b90abe 0xb2c6d64a9986fe))))) (q (q (q (q (w 0x3fc08f811d129e 0xdfc0288b151446 0xbd4244494f84ea 0x38741998b530d8a) (w 0x29f43388a99129e 0x2c544dc855f0716 0x12261bf80510d46 0x1bec3e780b1024e)) (q (w 0x35ca025ca4f0096 0x2ce2058c1db059a 0x19c634581278cba 0x1fac1b58091012d) (w 0x22d44938cdf1062 0x25342a94097925e 0x20bc3f481470122 0x1ca43e646c59166))) (q (q (w 0x1bee2f288870fae 0x8b404889db0aa5 0x1b1437d88b90fde 0xe3414b81a9012e) (w 0x2a0a04bcac10716 0x16a4362c03b0972 0x253604f8b2a8df7 0x2442a982a713b9)) (q (w 0x276e13782d4929f 0x22aa4eec67b1a6d 0x1fc2527c81d0292 0x322c39487cb16a2) (w 0x1fec409880f101a 0x12c4f187cf012e 0x10dc5f08624812f 0x22a45be8e608e53)))) (q (q (q (w 0x278e47b87df11de 0x2a6637089a91461 0x29b2595c6790715 0x202c77c4b4988a2) (w 0x25c560804b1002 0x35b40f3894e9017 0x2d443e586791016 0x1f3c40782750716)) (q (w 0x1c7a33cc04b1582 0x1c7e3e786790096 0x20641d0879f1615 0x164426b84d10ca6) (w 0x1a8c5fb86670b76 0x1c7c512837f00a2 0xa9c5dd480b812e 0x19ec28c8908929f))) (q (q (w 0x6a406b49dd93ba 0x35e41b89dd13c6 0x253633d894d1259 0xe2c34d81a913b5) (w 0x234426f879f071a 0x14458a888301ae 0x2534268827506fe 0x209a06bc7cf144a)) (q (w 0x35a3e7cad11286 0x25c33c871f1016 0xa5c44387ca812f 0x17941c6838b0346) (w 0x2c544068a89101e 0x12c409837f00a2 0x399c07f846281af 0x14404b8a89101e)))))) (q (q (q (q (q (w 0x35c3f8852706fe 0x30e206bc04b1026 0x275c5118af30026 0xccc58a8a250d46) (w 0x118e5f781f705ee 0xe2c2d782971605 0x23e44ef85271736 0x2b0441b894d11fa)) (q (w 0x35c2318a8909a2 0x9d41bf8051012e 0x7dc10e85a481af 0x16964c0827e88c7) (w 0x99c34d818306b1 0xe2c31482d513b6 0x122233cc38d0362 0x204404b80d70cf6))) (q (q (w 0x8541668bef0096 0xe2c2af82750cf2 0x3aaa025c09701ae 0x99c34d83590a22) (w 0xb544ed8f11013e 0xdfc02882751512 0x122604b80d70716 0x76c1c689b91aa1)) (q (w 0x35c04b84890096 0x50404f85a48097 0x380c1aa83570446 0x26e41c582970096) (w 0x366a025c0d7012e 0x241a04bcd990a4e 0x17945fe40d794d2 0x18142128e868913)))) (q (q (q (w 0x11f45c846058c0e 0x30c1f9804c8cf3 0x9d449a404d817a 0x1c7e3088ae687e7) (w 0x255a405c1611eb1 0x18643b548838c2a 0x16de30885b68ed7 0x2bba0fcc6a103f1)) (q (w 0x3846eb49358c2a 0x255e1d88ac2929b 0x189a230c61908c1 0x18a409e46278d42) (w 0x26062c18bc2827b 0x17b24eec6191ae9 0x7842df45ed8b0a 0x278e3508cf08b7f))) (q (q (w 0x3bda561ca5d15d1 0x78439d41cb8396 0x33e6d380ce8e77 0x37fa1ddc3bb12ad) (w 0x77411549578c2e 0x23e6d3808e8457 0x1f2239dc2c90e75 0x112c21a47c98c22)) (q (w 0x2ba679888f895cf 0x121c24983bd17d9 0x14643e64aef9a1e 0x9ac29b4af38fc2) (w 0x2df60a78b9896a7 0x2e463f6867b0fbd 0x24425ccc267049d 0x1cc4884bbb8bca))))) (q (q (q (q (w 0x2f0e0838ad080e7 0x194a54cca99032d 0x378c3724be18742 0x3c0c15387e897db) (w 0x13545ef4bfd845a 0x2f7e0258dca89ab 0x25825e4c1dd1791 0x70c6834c2f889a)) (q (w 0x7940068013002e 0x186402041c39bca 0xbd40e34c398d46 0x91c5f28cfa987f) (w 0x2f0c4184be58c2e 0x284c2304c49901e 0x22d2645c1fb0c32 0x64a624c8f91892))) (q (q (w 0x2cec3f541938292 0x3142678c1af19be 0xa9c6174c5183ba 0x1ce03988ac985f) (w 0x335a68dc36b1dd5 0xae42304d37828e 0x35ce0348d769aa3 0x65c37087af17d5)) (q (w 0x1be400181ec8f5f 0xe0df86c112ee 0xc2c085851aa5 0xa0c12e8307040a) (w 0x8b44b98b25069e 0x1b944d4878f0e16 0xa320dfc1590dc2 0xafc1c542059a7e)))) (q (q (q (w 0x160666c87de860f 0x2fae56e89a51899 0x33c269fc14f0a32 0x6fc5544cf1834e) (w 0x386a6bac09f037f 0xa141aa4dad85ea 0x33ca6f1cde70662 0xcc423082f505d2)) (q (w 0x7143064dff83f6 0x386e04f82828c1b 0x3d8a710c4491a3d 0x712723c359047e) (w 0x39e61ac835705ea 0x195a3cec2490f39 0x28d44604e8388ee 0x3a1e29e8508946b))) (q (q (w 0x1ee646387b91181 0x103a322c2f90c89 0x446664e9d883a 0x30f473c4ccd80e2) (w 0x39e46668358987b 0x3a45894ccd94ba 0x3aae18a869881d3 0x196a759c361069d)) (q (w 0x153275ac0e501ce 0x4746504ec590c6 0x1c9c5ba834c9da7 0x9042fd8e0096eb) (w 0x3b56122835a8bf7 0x10ba771c4090a09 0x107c5ee4eed8c0e 0xa944db4bdd877a)))))))) (q (q (q (q (q (q (q (w 0x11fc52949b792c6 0x3b8e7718ab094a7 0x1412779c2a50c3d 0x141a77bcab1081a) (w 0x203277ecc7900da 0xa5c7254f0d820a 0x26d615389b49c97 0x30ba78ec0ff078d)) (q (w 0x11e45584c2f812a 0x75c3064f23877a 0x3c961168f1e8c1b 0x2fa2306c1c90c19) (w 0xac45704be99456 0x3cb61ba8a6895c3 0x222201fc6cd007d 0x3cbe44d881b1462))) (q (q (w 0x23f2798c5b51819 0x209447b88f91e5a 0x398c10a8d5a9e67 0xf0a79ace490b6a) (w 0x222248ec91d11ca 0x329279cc7d5189e 0x3d061d183a10032 0x242a7a1c0dd01f5)) (q (w 0x24127a2c92b189a 0x8b44cf40d781ae 0x82c3764f4787fe 0x315412b85870eb2) (w 0x1a3c24584731836 0x2aa44824473870a 0x3d2e04f80408eb3 0x2a827a6c15909d9)))) (q (q (q (w 0x225448888071c8a 0x3d4608287c09543 0xd8c59789ad14d1 0x244c47f89111c8a) (w 0x2a4c0204f539186 0x25bc55485cd0116 0x2dbc37487910fc6 0x2cbc0ac87690eca)) (q (w 0x23fc4888e450bca 0x268c6264a939226 0x53c1b589a69eab 0x23242248cbe934f) (w 0x17a45ae43c98792 0x82c430891b0916 0x305c53489790d22 0x212a245c36318aa))) (q (q (w 0x122c4648a690bca 0x31341ff84eb0792 0x28bc4d1877b0e6e 0x158c3b889d30ede) (w 0x23041b180d68793 0x17a648387bf0917 0xd8c1a780d108e5 0x231c0ac89431e9a)) (q (w 0x268c4e983c910ba 0x1dc439b86e90d76 0x17a42b1877b0ede 0xf2604a899e81a3) (w 0xa02239cb8d197d 0x24c4c140b38166 0x68c7888b7e8bd3 0x2a223dfc7751456))))) (q (q (q (q (w 0x3c943f0484b8ab2 0x25468e856490bb 0x10a47624b5d8896 0x1cba59bcb370af6) (w 0x305a34fc0410d3e 0x28f24c2c34d130a 0xf1468f4a3d8896 0x2e366128b3696ff)) (q (w 0x172418883c51811 0x27dc5178a2b1a3e 0x179422487bd0f86 0x31323e1c3ff14d2) (w 0x172a4d6ca69135a 0x97a2e5c6e11352 0x414733425f820a 0x28f462687e89813))) (q (q (w 0x15943b789a302b2 0x2a4e0d18a931e22 0x2a24068c0d11ea5 0x2cdc31c8511094a) (w 0x2eec4894cbf8996 0x347612685de9777 0x182c0208bbb14ad 0x1d943c889111af2)) (q (w 0x24441ff8511165e 0x153421183bf11fe 0xefc3054ec58932 0x295a7a9c4231e4b) (w 0x1b0c3c34a578bca 0x203c12f889c8d87 0x2034604889a84bf 0x15843b78a2f14ae)))) (q (q (q (w 0x35e4020825f0892 0x97c0258c3884bf 0x12642a685111ea6 0x11ca12fc4d11d8a) (w 0x241c22484738f7e 0x97c48285630c16 0xefc2a885111d8a 0x1264265854d0846)) (q (w 0x1124483425f997e 0x97e5c6825e8ac3 0x3423c3ca1d0c15 0xffc55d40d18c72) (w 0x1a84549838c8f7f 0x112423985629527 0x144447f8905120e 0x1e1c06885511526))) (q (q (w 0x14442578a1d1272 0x34612f8569094a 0x342239caa911fd 0x34612f8569166e) (w 0xffc2888ad7165d 0x245c59b890b1256 0x31f2068c0d10996 0x12ec2d1425f83f6)) (q (w 0x1a842c4858b143a 0x1e1e57289068b17 0x230c4898cdb1711 0x2a4e08286d0943b) (w 0x1024b4c9691191 0x12646614ad788c2 0x32fe33384cb166f 0x28945cb4ec581a2)))))) (q (q (q (q (q (w 0x13340688ec51ea7 0xed4265854c81a3 0xe8432986670766 0x34606883b58746) (w 0x3b1641a8ac51255 0x30ae4938f3d1855 0x2a4a7abc4cb0aa1 0x2a4e407889d1ee2)) (q (w 0x3c9624c8f250a99 0x3d6617882390f6d 0x2fca6adc6111ab5 0x3d641ab4f5b8ade) (w 0x7f46354f5986b2 0x65c5c087e898d7 0xbc5444b81947a 0x7fc08f84589ec7))) (q (q (w 0x1b40ae81c49ecb 0x3c927b3ce05153a 0x212c24c854d0846 0x3da62ac8d789e4b) (w 0x3d6c7b5c15d0391 0x11244934f6d8ade 0x1e4c4cb8adc9edf 0x16c7aa879a9ee3)) (q (w 0x1c1457c823314da 0x2aec2e681c10f06 0x11241b9836f1ee2 0x22b41ff87c30bca) (w 0x22bc45c88a3116a 0x186413a883f1166 0x230c64c8a1c8467 0xa5414b808b1702)))) (q (q (q (w 0x8e413982b50282 0x16bc2de8de51eb2 0x18647b681fd1c16 0x7cc72f47058b12) (w 0x38143824a1d8c32 0x1af450e8de50472 0x12bc25a84290856 0x8cc2c48d791816)) (q (w 0x1c1628886390996 0x18641ea81fd0b59 0x5740e283549703 0x15bc7ad8e0b92ea) (w 0x355630c8d549cbf 0x8cc3828b811cbd 0x3c9406886390a22 0x1efa119cf570996))) (q (q (w 0x22d445687059ee2 0x258a7aac8b31172 0x244c64c87bf146e 0x28de48b89111186) (w 0x226c4938b3f1019 0x28bc59fcc81118e 0x158c3bd876f0e6e 0x5841ac8223146e)) (q (w 0x32327adc5770392 0x3daa646cf5b02ba 0xffc7b74f5b82c2 0x1027b5c439086e) (w 0x132c2888f67191a 0x1ba46c24f6d89a2 0x28dc73285629edf 0x3d9426080ff0082))))) (q (q (q (q (w 0x15dc7aa8f6d07aa 0x3c947ab84cb0466 0x2032732c51101a2 0x3db644d89271812) (w 0x245a7b8c5631221 0x17242b18f739776 0x1e443b78f7107fe 0x50427687651346)) (q (w 0x3994234865106ae 0x3c9426585771eaa 0x32323c8c51101a2 0x31347b64c8d9ece) (w 0xd641118b3e9ccb 0x268c5178e650282 0x158c3bd876f0e6e 0x1046468f65146e))) (q (q (w 0x15dc7aa8791005e 0x3c947ab84cb0466 0x1dda3c8c51101a2 0x22d445680410bca) (w 0x28de45988b91146 0xf2259fcf651ecd 0x244c3f183ff19b6 0x58470543c99222)) (q (w 0x382e4058012991b 0x33a25f9cc8d17e5 0x326440382a5013e 0x3d5646188951226) (w 0x203c7b6c1051b09 0xc8474c4f71913a 0x39b42c1830b04c6 0xa945818f3f0eee)))) (q (q (q (w 0x2dfc46343218376 0x386c0f383210b52 0x1ba44fb8f710892 0x1dec3b787371396) (w 0x80c2de8f550ac6 0xd64111823f0a6e 0x1046488bf3191a 0x39925bfc4d11ece)) (q (w 0x5047aa8563134a 0x2fce1948e5a934b 0x3236224809f1cce 0x3dc4646895b1c35) (w 0x1dbc4e586e913ee 0x26947aa85630ef6 0x14445bf8f650082 0x28dc26883bf0996))) (q (q (w 0x8cc3c888630a9a 0x3d5c06885110996 0x2c6c2d542339e4a 0x186472f83d503fa) (w 0xefe48389050bca 0x23fc1df877710f1 0x241448385e50996 0x8cc48588ab1182)) (q (w 0x3c947ab80d10a22 0x311459887d68467 0x27c55c43bf87fe 0x22b41ff83bf0082) (w 0xe321dfc8b3116a 0x37c42c58f590306 0x24cc1e4454d9af2 0x2fcc6c243c99226))))))) (q (q (w 0x272c37489f70506 0x27c2b2877b0ede 0xd6411183c88b17 0xf261c681830346) (w 0xd6478882230b15 0xe3428881830346 0x153459f80410792 0x60e2658511077e)) (q (w 0x201443c8c091125 0x23fc560854d167e 0x132c0c188ab120e 0x3d5c06885110466) (w 0x10744f340d19e4a 0x1838852 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(16,1012735900393173226457181380626),(17,117660630597718),(21,515043509127709532471063355532),(23,123160269013145),(26,589330187723269991831885373575),(28,1103488573884522677),(31,573052122786434238809662742739584215556106),(32,1425454),(33,1139544312495554741),(36,596756016009306080159965905053),(37,106115153797167),(38,435805674616520401644369838214),(40,1004403328727646255),(43,119859250946183),(47,139104529817773),(52,1071953480082833547),(57,4746638500612454566952378854408239),(58,139104530292962),(70,117660227911766),(71,8892402621749313159344),(75,9297861653862831333457),(77,122407096840666035289022479),(88,9298244511517399064745),(89,91282681075957737871237134),(103,76171219038349433693929644),(104,76171292807305284319633602),(105,282270278373146871828672757766),(106,819738705199775883),(107,940906974040123966614305194044),(108,990879889489027212),(116,14161469587),(118,563003285842878523),(120,14362927255),(121,31339772772399),(122,8117409665079062012051),(126,97018695353035392436002830),(132,481935743770664974),(147,1657430773597085804),(154,292764215570456590),(157,436899197472956445),(158,133057081778345),(159,1139517369963749529),(183,73450656238788712510881960),(186,58334618791483237852192782),(187,106106026508310),(188,1058473470210654343),(193,1058467422225785007),(194,54407565547911714012545164),(195,166029410197518),(201,3948013103322346209294),(205,173174826385422),(207,238050106269721),(213,68917073752787108832157841),(218,138552827887740),(220,80273610948643),(223,34458333872108710631170062),(224,23757471843),(225,8781677117460612219048),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(229,1657522582549143597),(233,14905419600110310195234),(234,8892357587952331268290),(235,873793445264703622),(236,873797843311214726),(242,107214464712872),(246,1324087979945549830),(248,8781474434036165386382),(250,8412557571358731853959),(252,1004403334030155911),(256,819750800968704134),(258,71939720181063231424790694),(269,62871485144761566481203340),(271,70427603630808318149271692),(272,981883686357368922),(276,17780452848009533727295386665674227718),(277,139100704661673),(282,10994736874783114616842),(283,10994736881380184383498),(289,8892389116999087431874),(294,837765199746654346),(295,1053937981860438154),(296,1053944578930204810),(297,1053944579064422538),(303,8892402600856377237646),(316,130845172359183),(317,837769592356388891),(324,100067437764751),(327,72846193360510996046168224),(333,950361788171845811),(335,166029477404714),(361,10588723865274370416666),(363,1080969475564880016),(364,34155991687194967395319822),(367,11585118260682304167978),(368,563008783400542222),(369,42041805156286080216497951413611749590),(370,11289920813158069854226),(371,10552375365464662663215),(375,1135039609799368883),(382,837769598330101906),(383,1089971177462849682),(384,1089973376486105234),(387,12953444497),(390,1094499516303089830),(392,13577366650333239771233),(396,100617394946216),(398,133056477839526),(399,71032620132100024831377546),(400,53175245398900706444735580745469591591),(407,100616455241779),(418,4496506894),(420,1360122824748253201),(434,8043604672736178430090),(435,2028404386283927211470834052063238),(440,8670987650769452613770),(445,2515266397298923014271456770277404),(446,1292559484488859662),(449,16980533483),(455,126039482375448200147902523),(467,157233853972505),(471,14499591248083033849922),(474,1094496220117393603),(477,15101141145),(480,106114483200145),(483,999917328870326407),(486,1468220762355195910),(491,117661167575174),(498,9335147001365508317378),(502,9298253519816232632522),(504,139101979648157),(505,1080969473349263407),(507,1000285777286411091199117246489),(509,7017998479299053705291418459914246),(512,16980541549),(514,12175328519691929477130),(519,119860459298954),(520,128656552321162),(521,128657491845258),(523,76472970819354333076275345),(551,193521630584905),(554,8412728724089973784721),(556,1094477526070509718),(557,73451025056554050428428352),(560,106664910258351),(561,1071980968410489001),(562,131956429430928),(563,1103505068974841952),(566,1067475172176052429),(569,10552546536331604877359),(578,8966135553199758000274),(579,1089988771796639890),(580,37783101309056311880015901),(581,7707909931336695836263705259753531),(586,1071985917487882413),(591,106114214764689),(592,98968060395688),(609,72846193360509896198996128),(611,1026938926232256665),(612,8412728729038447370434),(615,1071957328440713386),(618,596756016009306079610210091161),(628,76473524271219989225734338),(634,9298001286897327300777),(636,133055739748507),(640,1080962878159519856),(641,1878069771875614780),(658,123314123386407213708361757),(661,2028478672963555933725056765018140),(663,8929282601297611768013),(667,1026919682631098536),(671,9335079445721964413122),(674,1026944424931246237),(676,62128916914198),(679,19261169761),(680,1135030266232520860),(681,193521630584849),(688,1080983763846643793),(695,102816082534539),(697,1589821252104175642),(698,157236001628185),(700,873798942822842502),(702,16242262243),(704,111229071259589907489407024),(713,8892402629996925550791),(719,8375821726793006899350),(722,216198623455821838),(728,1085498367919128657),(729,197919140020264),(731,132504641470609),(735,76473450425678205386334362),(737,1099011915513610422),(741,86749393237972751969910843),(755,1094503914618151085),(756,157233853964305),(758,277331515939561726010775109666),(759,13429788191944845393964),(762,132506923172013),(765,1058458625931436205),(768,8892357580805304238225),(770,76171182140358783877128334),(771,1135039063399415980),(772,1080994218401956012),(773,9298244509317973385424),(774,623994324130717167960246534278),(775,1950159247186976782),(784,13577853039093062697008),(787,8228121655819296432294),(788,16980517057),(791,76171219038350535755956365),(795,819735405792378995),(797,1026921332435419304),(802,1094498968963309715),(807,1094503916228755635),(818,1675403390463148084),(822,1139544312226996437),(824,114861530536291476970504284),(827,76473598022154291630325941),(828,8966117539351071154311),(832,213862662717494),(847,176483293945915),(850,14351864145614343323654),(851,1860046026913366058),(852,14499438098204019736582),(853,222849156487367541195838472207),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,3449143),(859,3023169),(860,1292559484488826894),(861,3547451),(862,133604757168309),(864,14499591230488700059682),(865,2957581),(866,1630359),(867,3547409),(868,16309379273),(870,3449113),(871,3547417),(872,211692274780913678),(874,3318043),(876,3416349),(877,130304678666267),(878,3547421),(879,3121439),(883,963869287847886934),(884,3547423),(885,14647165183078376472610),(886,14794739135668052885538),(887,215511930159158),(888,222108999925814),(889,224308023181366),(890,1004405532986228875),(891,3186983),(893,127558516785303),(894,3350823),(895,3219755),(898,37783101309056862776950875),(899,8080547703228344787078),(901,3481903),(903,810742502202212376),(904,3186995),(905,12323497025503784206350),(906,4317051569788667977746),(907,563003283695091741),(908,157786428899408),(909,3547447),(911,132506319249577),(912,3383611),(913,15975704609030874193934),(916,911224823001645758591151767566),(917,37783101309056310873382959),(918,80273610948675),(923,3547457),(924,3187043),(925,8892402616800571138193),(926,3219811),(927,12282175623),(928,14942313105852063088706),(929,15052993570294320398402),(931,3318087),(933,80273610948709),(935,37783101309053013345042446),(937,3481935),(938,3514703),(940,10552591572328549670959),(941,2892119),(942,3449175),(944,1562817794536857656),(945,2842911),(947,3514715),(949,127558516924591),(950,1089951383434608754),(953,131955757547575),(956,1080944184179867760),(958,702641815480746012),(959,1053922586415644778),(962,8892199938323725557814),(963,111230030823545364032528474),(966,8966189605741135184006),(967,3416427),(972,16309354677),(974,8781708649257690849419),(975,9335079443522806939842),(976,190770636734478),(980,35365286459720864111280180),(981,122408351372412926619615298),(982,8265123232005697019962),(983,37783175023954118536544270),(984,238050374803478),(985,202866002714646),(986,37783211994004011390222362),(987,1026919683100868776),(988,104580717454782197068726298),(989,1441187618846343197),(991,13356005721448725102683),(992,481935743770910742),(993,589297241801150067164668715068),(996,8891893646813913686075),(999,1288149350664855574),(1000,1053945129088696492),(1018,247613398103517356855681761295),(1019,138554640253129),(1029,102815948316811),(1035,14161502355),(1036,9003105606939157643476),(1051,133055269535772),(1052,21542740048),(1054,819735405792378934),(1056,837749804301860922),(1058,864771402066083904),(1061,16175079639),(1062,4169450593402942357552),(1064,14315123807345938333762),(1066,981864992377716826),(1068,1008886590141939808),(1069,23286988814),(1070,539785382405940517984769892399),(1071,1657454966879428688),(1073,133605831188693),(1075,43985431379982),(1077,1135006073687965820),(1079,24763965520),(1082,71939757254709658328088714),(1086,62129655578721),(1087,9335079442972044492994),(1089,133606435012781),(1091,508966138030718993),(1134,40686628061198),(1159,9335061427474761425052),(1164,4746529559774594979481672800354320),(1166,1080980472493310064),(1177,8264925050529462878257),(1178,1094503917638303944),(1179,1504264404458881094),(1180,125359158337730),(1181,1360113478899417105),(1182,3383583),(1183,2629919),(1184,96768768688297),(1185,157236270161942),(1186,157784281120816),(1187,1008908577555570715),(1188,133606435258566),(1189,3383599),(1190,12550594707),(1191,508963939007455249),(1192,1445681871819456526),(1193,8966117539901095993546),(1194,125358554357963),(1195,8670811983992216232071),(1196,1058448728514674830),(1198,100617059221639),(1199,100617059246215),(1200,309519165923712734181814820878),(1201,1441214007528063023),(1202,8855419025868775497821),(1203,1139540458902626459),(1204,8855301932278463569979),(1205,12282380311),(1206,130857723322563),(1207,157236270161934),(1208,1080956830509563958),(1209,11142315338119512449038),(1210,8965991420966902775942),(1211,282280554095039643588122443794),(1212,14020088509750865256508),(1213,109962371203209),(1214,574470071142725062103885766746),(1215,11585037196439035723823),(1216,3874140543242431954978),(1217,157233853964302),(1218,37781330209935160945033242),(1219,8154325639884241059904),(1220,9335151512113035116738),(1221,109420847483397865002721327),(1222,139104530088114),(1223,292766964349321230),(1224,594245071879327059109264850984),(1225,963850593868234838),(1226,8891893646813913686076),(1227,3514721),(1228,2892097),(1229,176478126571600),(1230,132504104542368),(1231,2951812344557387202574),(1232,707150362641645626),(1233,3383643),(1235,37782326473734976247775261),(1236,3416379),(1237,2580767),(1238,37783101309053563839152154),(1239,1134987379708313724),(1240,9298212975316300472413),(1241,436899745752383536),(1242,15680241395252085268494),(1243,4169256925423617753102),(1244,2072805),(1245,107214867234971),(1246,122060556427459),(1247,2629943),(1248,97025262704697099954913339),(1249,16980418780),(1250,12987070839973862924305),(1251,98966248267922),(1252,117660630564928),(1253,3547439),(1254,1945617168411000880),(1255,100617260753046),(1256,626466576841461225469628711106),(1257,3416445),(1258,3514655),(1259,106115422896301),(1260,12550815883),(1261,8855504605810728960144),(1262,8375632554165831827623),(1263,5111761486653190250020703652462639),(1264,193528878342224),(1265,1094507215568920742),(1266,122060220686486),(1267,1062978718233223343),(1268,133055269830720),(1269,123157516910679),(1270,16174817455),(1271,139104530219186),(1272,133606502391978),(1273,2398346971951317434382),(1274,1071957328440713358),(1275,3383631),(1276,53331683262478),(1277,194069171585038),(1278,3416411),(1279,133606435078322),(1280,138554102481008),(1281,2744607),(1282,157236270063645),(1283,128107466850390),(1284,127556637876399),(1285,1103507265045233832),(1286,1134992872366907451),(1287,16309428405),(1288,76171182144862937690120394),(1289,15973507238),(1290,292764765326065678),(1291,783706608773414958),(1292,8744752048584893407279),(1293,1008926173768187931),(1294,13288988841),(1295,8781492448984833335435),(1296,216198623187353614),(1297,1053945129424298158),(1298,229),(1299,9298163401634934923350),(1300,132507124703408),(1301,3481969),(1302,1135030266030686301),(1303,3383659),(1304,94905289007684416478355482),(1305,1441187618644942865),(1306,8043645193034236928064),(1308,102816619380883),(1309,1135037413930401964),(1310,53332488175633),(1311,1094477526070542490),(1312,2028404384168011861222355525255174),(1313,2170465435547780508135207559380998),(1314,11142315338119445266446),(1315,2398346971951317467150),(1316,1053944579265749130),(1317,2398346977998698528794),(1318,1071985919098314891),(1319,981886983817609243),(1320,1071985919098216587),(1321,8191345281056015605907),(1322,32342381569829139229523994),(1323,109412398870107955571154991),(1324,1103514963975757970),(1325,16980344941),(1326,122060489121946),(1327,55312525693450841385033775),(1328,8966176091093962686658),(1329,10552240255272455888924),(1330,1080959577744744497),(1331,109412398870107956040917039),(1332,14020088508102268911676),(1333,1094495120404332698),(1334,13577366650333239574576),(1335,8412728729038447247554),(1336,7084252354570109820987),(1337,999917328870465671),(1338,68916963067816319242567830),(1339,8855301946026721869968),(1340,125359426732226),(1341,7084387452663326171179),(1342,1139544862251368625),(1343,9335137998015148163266),(1344,216198623187353617),(1345,14362927238),(1346,1099011914909311159),(1347,133603213631638),(1348,1974494),(1349,8966135555399117086874),(1350,139104597319899),(1351,999917328870744214),(1352,819750799357165583),(1353,39880531707901317343886694588099149838),(1354,19261038684),(1355,53332421091350),(1356,37782879731927154038095886),(1357,999919527894032538),(1358,133603213631642),(1359,1094498968359362743),(1360,4746638510285263198006858000064571),(1361,21542158350),(1362,1094495670092398678),(1363,8302034753246612430993),(1364,157236270161967),(1365,134156727967954),(1366,1292566082363932698),(1367,3210003717241516040217),(1368,8634076146574324023500),(1369,1441220604597829661),(1370,184174707966032),(1371,436899746759131150),(1373,13356005721448725102666),(1374,132507124760752),(1375,132506118127792),(1377,68916963058801972490772634),(1378,1558304301117038621),(1379,72846562326912168325677229),(1380,134702725243050),(1381,19261038672),(1382,53331682869262),(1383,6509772817),(1384,157234122432534),(1385,68916704768357243251392650),(1386,12765709902292852490266),(1387,106664910258222),(1388,436899747497394202),(1389,13577312604388260847663),(1390,193521630584924),(1391,53331683262534),(1392,1657386792527601681),(1393,53331682869270),(1394,1657386792527921249),(1395,1504255606821888014),(1396,133057014841456),(1397,133605831123154),(1398,19194372110),(1399,599233709365912283561411625098),(1400,16175169744),(1401,8043483056850581823504),(1402,193528073035868),(1403,1589839395724034140),(1404,123616834470152191827386402),(1405,190771777732688),(1406,23689642006),(1407,563003284097794077),(1408,133606703653043),(1409,508963939007823920),(1410,157236001693710),(1411,508966138500882524),(1412,282280554205729115229634494482),(1413,16980533468),(1414,1711436585126142012),(1415,157236001693722),(1416,16175161566),(1417,116010759110803),(1418,1925342),(1419,139104530301148),(1420,238050374803503),(1422,508960088569380911),(1423,130857051807913),(1424,133605830877365),(1425,8781695138458473398466),(1426,11585037213481465954351),(1427,62870046267194771252543623),(1428,1058469622188753101),(1429,1080970025589129360),(1430,133604757135541),(1431,1558296054712582203),(1432,53332488568849),(1433,53331683229710),(1434,8191340772507713495179),(1435,9335151502766246674588),(1436,1657458816243867756),(1437,19193348113),(1438,19194404886),(1440,12282380423),(1441,1292583126337929242),(1442,123623216985055448723996682),(1443,123617277192009961460531234),(1444,111225787599529899735777297),(1445,2028456387322249135360833805762570),(1446,37783101295536166142435376),(1447,1558314197728321565),(1448,12953297041),(1449,1067478468093370536),(1450,1914091971287580689),(1451,13356465095208189386826),(1452,125359158288584),(1453,12282151047),(1454,436899746356256785),(1455,8966117539350199099539),(1456,1013431975707648145),(1457,175933739245628),(1458,52174511276858908223245567086349860904),(1459,29058318350),(1460,134702725242923),(1461,76473192157756421884493998),(1462,43985431379985),(1463,62127373238289),(1464,1288079527045734425),(1465,134155653800114),(1466,15791237168294584082458),(1467,71938244396500788295458962),(1468,76171219038350535755956427),(1469,6751918194281941524528),(1470,436899197137412125),(1472,124259243778183),(1473,8966117539901095518355),(1474,8377184878184582828580199610146858),(1475,133055538421906),(1476,4169432579004432842800),(1477,1558314196654506013),(1478,76171292811808883947004098),(1479,66498742309027761852973196),(1480,133055269437456),(1481,601707171482019217629267410998),(1482,508960090381041686),(1483,9335079443521531822237),(1484,1053939631262097546),(1485,1135040162575081622),(1486,508963939007725616),(1487,12282306710),(1488,14020088509751939129436),(1489,1085498367248244934),(1490,132506319511753),(1491,9335156000865027162198),(1492,130857052070089),(1493,1085498367919333575),(1494,9335137991417474162843),(1495,1071980970558021767),(1496,8892402627796627103889),(1497,133606502392010),(1498,986403777450582091),(1499,106114684526737),(1500,1085496717980950733),(1501,8855491120847081283680),(1502,194069909692463),(1503,62871706699349633019265160),(1504,999917328870596743),(1505,1288077326143430681),(1506,563013731606036540),(1507,16980345013),(1508,138554706895017),(1509,8670960626972128403595),(1510,183632065593358),(1511,130857051955366),(1512,29059375130),(1513,3579082717203458818077),(1514,436899746758737942),(1515,139104396075209),(1516,133606233890995),(1517,139104395952333),(1518,73148756843296081651089613),(1519,8929233055652651655215),(1520,134156727894211),(1521,6369280803736230665563365718851643),(1522,9298240006265349996719),(1523,129205167038618),(1524,1914091971019284497),(1525,4169446099150976016410),(1526,10588994110392291950609),(1527,133603213631654),(1528,1292591923034980366),(1530,8412710713539151020189),(1531,16980533480),(1532,2150183021712667094620374800023562),(1533,4169450593403546238990),(1534,594281947880267333963476230187),(1535,8781695138456325701800),(1536,1139544862318362829),(1537,157236001447950),(1538,1089950282312065105),(1539,1089973926376145066),(1540,4169401060403439853593),(1541,125358755643586),(1542,1071984269831356610),(1543,125358017364121),(1544,139104395854029),(1545,481935743770640398),(1546,139103993299117),(1547,1441220604597854264),(1548,1558304301452582941),(1549,1441220604597854256),(1550,23623245921),(1551,16980443317),(1552,139102986543277),(1553,102816619602074),(1554,15772426455),(1555,76472970819354882764980384),(1556,139104530170037),(1557,4868357726706999575875812679983118),(1558,4888650044064862661540323073261762),(1559,4612194984013112664081),(1560,138554908754100),(1561,138554707345588),(1562,1657386792259428400),(1563,1085496717913800790),(1564,1818670),(1565,76473450448206100000424093),(1566,7158178974346683564166),(1567,7158178974346951868550),(1568,28991823952),(1569,563003284097728541),(1570,106114617417873),(1571,37782510941179012280967216),(1572,86447051503473951885164656),(1573,1071953480082833423),(1574,1558304301117038618),(1575,37783101309046965024546833),(1576,1089973376687399081),(1577,1441220604597829685),(1578,14020966716625669070901),(1579,117269494144196338226946082),(1580,4611978784841981575194),(1581,14942272563556993163270),(1582,8412728729037172129949),(1583,1441187618846318617),(1584,122105197422654854925770786),(1585,819754099772031030),(1586,9298239962829606887517),(1587,120409073991837),(1588,16309305557),(1589,1071953480082661511),(1590,1085463728873414798),(1591,129205167055002),(1592,16309379285),(1593,8892380107049778143374),(1594,8892402596458196713614),(1595,119861130453138),(1596,71939720181062681064751242),(1597,999920078253801619),(1598,8892402596457726746766),(1599,23624130657),(1600,1630361895557619754),(1601,1589821252104241226),(1602,436899747497394250),(1603,133603213615274),(1604,1026919682966642856),(1605,12282364079),(1607,8929251052458102587560),(1608,133605830910133),(1609,968374537145409671),(1610,12550750355),(1611,157236269916174),(1612,8265109719003764891705),(1613,626466576841461225469494444186),(1614,1360178899908419598),(1615,157234122432526),(1616,8966144560948835467414),(1617,873796744135131270),(1618,8966135548799832473746),(1619,1094498968963571890),(1620,1094498968963571893),(1621,16616688737389691836617105506075492358),(1622,73450582456316567458594962),(1623,12282355862),(1624,64684099083895969310842941),(1625,71938244391981243870298246),(1626,8892402627794479456427),(1627,8781668101465398689926),(1628,1441187618846277661),(1629,111230030679427973846007825),(1630,130855374209190),(1631,9335146997517150511260),(1632,1135026965348057115),(1633,9335151502766045298844),(1634,8855274904080005603375),(1635,1360113478899384337),(1636,130857051480199),(1637,72846562308897770487431344),(1638,599230082477750442392032592006),(1639,173179188764719),(1640,132507124908198),(1641,119861130215514),(1642,1071985919098724522),(1643,62127104802833),(1644,1657386792259026961),(1645,1008885488952279121),(1646,62128917135374),(1647,1080966175620202523),(1648,119860928897202),(1649,193522435891229),(1650,1504264404458881038),(1651,8264961062283716132918),(1652,2398328961401165651982),(1653,163425616307353245215308726278),(1654,8929021365024385925136),(1655,1089970077414260850),(1656,86447051553017398090276976),(1657,564559297937638673671957897362),(1658,837768498281513018),(1659,96768768688270),(1660,8892357563211104788625),(1661,8781523980229606236330),(1662,8781523980229606236333),(1663,864790096045736000),(1664,824256600088977543),(1665,1135037413930442924),(1666,76171219038350535755694252),(1667,1071980970490773638),(1668,1094505567106941094),(1669,1094505567107219622),(1670,995415378779332754),(1671,8634076146023963771018),(1672,71937949244090909535092874),(1673,1076488418476318903),(1674,123159598211216),(1675,596759038582136557562832109744),(1676,16174882992),(1677,1414199006430904349),(1678,589330793994077818007768629386),(1679,1504261105521393734),(1680,1504261105521393678),(1681,8892398125847945052354),(1682,23623114769),(1683,8670987648018593210506),(1684,129208187142310),(1685,134156727574675),(1686,16980533484),(1687,1139544862251368620),(1688,8781708649256550097071),(1689,1013432525933666450),(1690,8781442908838773792903),(1691,508945244759498769),(1692,9335115476167445512386),(1693,8670969634721742692491),(1694,1067475718978773158),(1695,4169446099150908645405),(1696,139104396075228),(1697,16175169712),(1698,914332989407846546),(1699,16980476085),(1700,132506722107568),(1701,122609976402086),(1702,1585335795895246939),(1703,8191345281055680061597),(1704,873804442864312489),(1705,13355929156955920621615),(1706,15168037033),(1707,8412701704141543784598),(1708,8043744303020015943879),(1709,1135039612953428137),(1710,28991823964),(1711,981896331680506002),(1712,837748701635239952),(1713,1914091971019145233),(1714,1135035757280059467),(1715,134702456807590),(1716,100617059385486),(1717,12953444525),(1718,1089973376687440038),(1719,15772401839),(1720,16174719155),(1721,589328073173028348253332357271),(1722,4206339583997645340719),(1723,1022435325195247754),(1724,1818799),(1725,1080963972637270070),(1726,53332153073678),(1727,157233317101590),(1728,7121262966551994310710),(1729,68917073739262014017216666),(1730,19193520150),(1731,19193520154),(1732,8265105230254524530832),(1733,123159665287320),(1734,16241598519),(1735,8781713157805590659276),(1736,1080994218401956011),(1737,1115127105272613118710286232465629873531076614),(1738,481938492549734414),(1739,1360184397399375886),(1740,1134986279256858705),(1741,702640713217220636),(1742,8781442908838572515472),(1743,119860794843274),(1744,25841342136342),(1745,130857656164570),(1746,85218661367830),(1747,132507124932784),(1748,12282093703),(1749,4612194984015663169596),(1750,118210050842771),(1751,71938244396500787288752267),(1752,508965587872096273),(1753,136125575894832257351907518491613175422997),(1754,1103480874954039442),(1755,1090001967412740294),(1756,9298249006317510647958),(1757,14362927247),(1758,127555631227030),(1759,133602945179814),(1760,12282380463),(1761,133602945179823),(1762,39549157744366023161490262293113553030),(1763,71939498851661743459262606),(1764,70730536269184798213693594),(1765,133055941099616),(1766,8560253130484934369414),(1767,981870491076845706),(1768,1013430877135913114),(1769,601707776203323071159241900200),(1770,16174817453),(1771,102816283811987),(1772,118209782366361),(1773,139104395952301),(1774,133603213631657),(1775,15973703895),(1776,130304678707373),(1777,68915671624573480663875752),(1778,124806650757288),(1779,8412557571359201657000),(1780,1026919682631073959),(1781,1089950282312196177),(1782,12282150958),(1783,12281298967),(1784,12953444521),(1785,981896331747737756),(1786,9298212957725321977899),(1787,123615100178949695544115210),(1788,8191345281055143190685),(1789,62128917135407),(1790,15680295474736128458800),(1791,8412589102054688350383),(1792,129758144315562),(1793,68915893003520062491336849),(1794,133603213631658),(1795,133603213631623),(1796,8929287105995609694383),(1797,8412557569709195894923),(1798,28790628449),(1799,1013427574037168262),(1800,123705192759430),(1801,9298262511619103187123),(1802,8781474434036232470663),(1803,1058470170803429546),(1804,76171182144862937689759914),(1805,166029410254886),(1806,1026923531660001430),(1807,8744756611016581292186),(1808,12322934006826255736902),(1809,16175055023),(1810,16913416361),(1811,118209782268039),(1812,138554706919593),(1813,589325654546643882297691291803),(1814,193522435891291),(1815,1004423126850265222),(1816,8892294512816187367510),(1817,1094495120404078731),(1818,157236001824782),(1819,100617059377302),(1820,102816082665619),(1821,157234122579997),(1822,100617462005907),(1823,8781708649256550097035),(1824,119857236893723),(1825,1288149350664855566),(1826,1008926170479853643),(1827,8412557571358463312011),(1828,1085491767225467048),(1829,1071952929722081323),(1830,74055598854023832638193837),(1831,117659959230487),(1832,8633913996085943459883),(1833,123157517066336),(1834,1008905284121591904),(1835,837755298705260571),(1836,963872585039691799),(1837,100953939833753197487767566),(1838,3357573160184586780686),(1839,8965991420966634496134),(1840,3948013091778749390865),(1841,132506722255014),(1843,508960090381213718),(1844,183623408468015),(1845,436899747497435195),(1846,1441214007528095791),(1847,1441187618913443865),(1848,12765709907790813421594),(1849,197919140020263),(1850,292764765258956817),(1851,26391433494550),(1852,7158178974345274146950),(1853,16242098231),(1854,106114617442449),(1855,1094477526070567051),(1856,1099011913835569335),(1857,1099011914171326642),(1858,1067475719515660461),(1859,9335052420824926757018),(1860,837770148085809267),(1861,292766964282212369),(1862,12953264273),(1863,8966176091093828468930),(1864,123315045737123898500644930),(1865,27649646684),(1866,8892353066758370107560),(1867,8781695138458473472194),(1868,50180385215554181418736295569766285346),(1869,8215316761691995404733564278341698),(1870,121510666264714),(1871,1094505567106998442),(1872,102816284008587),(1873,7896048723000072126550),(1874,19194372122),(1875,129207851728951),(1876,8966117539901095764115),(1877,139102986346675),(1878,53331683041302),(1879,1837515931799576582),(1880,212947450041573385342862573574),(1881,11584848044703789326362),(1882,133605830647955),(1883,157788307988571),(1884,14351864159359312551942),(1885,1999089),(1886,563012083009781857),(1887,1013430326238879898),(1888,133606434791593),(1889,117661167575191),(1890,104581381609606656260014171),(1891,76171219038350535755694251),(1892,76473561169208987493032109),(1893,4612122917624391098390),(1894,436899197002948622),(1895,15101075613),(1896,1085492869623062722),(1897,73450656243292862095245459),(1898,842270998598467723),(1899,123709420126232),(1900,589330187723269991831885389990),(1901,21542871137),(1902,76472786324873304572575912),(1903,1049400842094247953),(1904,508942496047513617),(1905,8634076146574324023435),(1906,9335147005763823296690),(1907,292766964819116057),(1908,139104396075184),(1909,1414163272303001629),(1910,5111761502069355881076333819035788),(1911,11584821020907001929754),(1912,13577366650333239771184),(1913,13577312604388730609711),(1914,9335151504965135564994),(1915,8191345281055680200843),(1916,1139544311689920669),(1917,1071984269630038182),(1918,2654107219811121707669984299500325437902733454),(1919,138554706460759),(1920,8781695136809272877225),(1921,8855491099955487432747),(1922,1004423127588364466),(1923,100065759387672),(1924,1139532216458035353),(1925,1099001469213524120),(1926,1053925882802397207),(1927,128105319366710),(1928,131951059804241),(1929,102816216883354),(1930,106115422855322),(1931,1085498366040023185),(1932,8781492448434943303822),(1933,102266795909178),(1934,999917328870203415),(1935,292766964282376209),(1936,15938549891768062181424),(1937,8966171584196203208917),(1939,53332488175630),(1940,9298140877039728304144),(1941,13691797657),(1942,114852565058373786924490781),(1943,6369256027706776000641441565368346),(1944,1085498367248351426),(1945,7707939643711617809718839538794561),(1946,76171219038350535353090222),(1947,1080969470195408960),(1948,3772978839979452278384916831936566),(1949,9298239962829606625341),(1950,1080983767806246939),(1952,133603750527158),(1953,954879131560116373),(1954,104581381609640741120475162),(1955,32342123342433154566053902),(1956,76171181910632318706130958),(1957,1425423),(1958,1558296054712647739),(1959,15973810371),(1960,3948017612971301068825),(1961,1139532215182966941),(1964,8966144543353965183130),(1965,1022419930287661190),(1966,119857237680263),(1967,96723363809133160428929071),(1968,8670987650767372263578),(1969,132506184958105),(1970,1094492919501873287),(1971,8965991420967171367046),(1972,15101255855),(1973,100954161428872561898864654),(1974,157233854144537),(1975,29058523158),(1976,10552618574138192035887),(1977,9298240005718076661856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576232 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7a068cb8d01a1 0x9246bb4233854a 0xf2604f8c12877f 0x153640f8109118d) (w 0x162e04982b11429 0x1f523bbc6e90f29 0x3423c8c89d19ae 0x26e4605495b997e)) (q (w 0x3444ad89a58a96 0xffc3d084ea81a3 0x2a740368e048f43 0x28de2148d2c92b7) (w 0x34255cc6670ca5 0x117c3f640d1876a 0x324c08e81c4876b 0xcc14a445f866e))) (q (q (w 0x2b0617a832d038e 0x23ea019c0331c29 0xa44020484b9096 0x2cfe1d18be09637) (w 0x2c5c33385fd0786 0xbb42504b7f9386 0x19666708658971b 0x374a4d3c51d134d)) (q (w 0x20725f0c8190cd6 0x42645588b30212 0x395a5f9c9bb14b9 0x48a646c1951286) (w 0xccc19881f5129a 0x375409e8a251bce 0x32fe04887de827b 0x385a66bc0930331)))) (q (q (q (w 0x662670c2471be6 0x377c4844e158122 0x2f5430c81491c2f 0x41460484490082) (w 0x6a448a88331022 0x395e73d81af0346 0x24a2732c55b1af1 0x16bc0f385c71a52)) (q (w 0x258a792c27f0c46 0xa9407982a501fa 0x3dbc3d240fd813e 0xa9c16c86250652) (w 0xca604f87ed1bd6 0x1a3a70bc5191c2d 0x1ba466b4f3f86ea 0x3d5e7b48e7a9eab))) (q (q (w 0xa5c31a8e750769 0x24b450a86110b6a 0x3d5c44280fd013e 0x3634408833d020a) (w 0x18d42128c0a876b 0x16d414b8e759a86 0x27c4968a150c22 0x39ec474892101fa)) (q (w 0x3634408833d020a 0x16d41618e749eaf 0x186473d88e91242 0x20ca73acf570082) (w 0x4bc0758173031a 0x1dec39b86cf1cde 0x2b8c2b384270282 0x23a44908c0b1272))))) (q (q (q (q (w 0x204419e81051cf6 0x32c52040eb9b1a 0x4bc04c809d061e 0x1dec37486cf1306) (w 0x39bc0828ae30ace 0x247c15582af1db6 0x204419e886511ce 0xed448a84491b1a)) (q (w 0x5cc41c838882e7 0x11246c68811067a 0x39d449683b5122a 0x16d4075863482e7) (w 0x162c50a892d052e 0x5cc3f68c050126 0x24547ab80410c32 0x2044082833d076a))) (q (q (w 0x212c48a40eb9b1a 0x66449e876f1a4a 0x2044082867f0126 0x115c60541739b1a) (w 0x16d40b987ed1762 0x39ec47489210c22 0x104676839082e7 0x20ca1dac8cb013e)) (q (w 0xed40d18e571c2e 0x260c6c280410c32 0x11242b3877b0dd2 0x39ec3f684cb122a) (w 0x24b46c68811020a 0xed607588cb02e6 0x3da422685671229 0x66449e876f1cf6)))) (q (q (q (w 0x24c6c68811020a 0x232c0b9892d076a 0x3c9473b442781d6 0x109c44282a70652) (w 0x1d4c21b8435078a 0x6643728a2b0e16 0xed40548093089a 0x3ac4658173125a)) (q (w 0x3ae6c68811020a 0xdbc13c80d30655 0x39bc60b8389032a 0x41439b86e90e36) (w 0x18402640d3867a 0x15f47984173852e 0x23a449084cb0486 0x305a194c5b50c22))) (q (q (w 0x109e4b783b5927e 0x162e49e872f1835 0x2b5a38dc29715ad 0x1c6a425c297054e) (w 0x204238dc3871cda 0x11ac2024ad789ba 0x1d0c30f85c7095a 0x10e4222843f0b66)) (q (w 0x7b400083cb086e 0x1ab43a6878b0dee 0x1d4c13f82590d66 0xc2c3ae8a2b0e16) (w 0x285437186e5040e 0x41c2ba8e77131e 0x2b5c1e5c2a5013e 0x3ac43288e7123e)))))) (q (q (q (q (q (w 0x132c47d8329125a 0x1d7607f8cd688d7 0x2b5e2358f690081 0x1a5c0ac8c591261) (w 0x16b429785d51212 0xcc01d8a490446 0xc5409188b70012 0x137453c829705d2)) (q (w 0x38f465784610662 0x7ec30c88e91242 0x3ac44f846b0082 0x3b0c657452f95ae) (w 0x341a34bca1d09b2 0xcc560806b1c12 0x35b4133826f1ad2 0x186465784610662))) (q (q (w 0x14bc34b8cef03f6 0x3ac44f88e915ae 0x1b92235c46b0082 0x1a140cc85af1ac6) (w 0xa5c67683150126 0x11846b6833101fe 0x24846ff81fb195e 0x3ac44f88cb11d2)) (q (w 0x29260548b2a8a5f 0x1fb456bc1af0719 0x11ac465852f1492 0xcd2524c329125a) (w 0x1e940f386e90eba 0x1d7604f8cd905b2 0x24245eecbdd0d35 0x15b458a89290326)))) (q (q (q (w 0xe340d388330ae2 0x248453c8c33013e 0x16bc26588fb020e 0x37ac474884b0eba) (w 0x22145248ad70fda 0x2044194892d0a5e 0x227c23588cb09ba 0x15f42d6419381d6)) (q (w 0x51c5518cb88653 0x14be04f843688d7 0x35b418a8edf0d09 0x37fc198829719da) (w 0x23a449081fb08c2 0x64c48a804b0082 0x23ee075889f1196 0x24b4524c2c108c1))) (q (q (w 0x232c025804111f6 0x2454075889f11d2 0x4743b648cb8326 0x6646028aca91f7) (w 0x2454551c08b0142 0x19cc6974c598326 0x358e5018ce499db 0x3ac44f88e908c1)) (q (w 0x23ee08f88fa9b1b 0x14445a6869d1261 0xc5445b8b030892 0x346f3892d0baa) (w 0x99c2d785b50afa 0xcc5048a1d0b5a 0x7ec1988ca30076 0x227c47489210c32))))) (q (q (q (q (w 0x232c6c6829701d6 0x35a22eac193122a 0x341c2be82491546 0x3ac44f861903f6) (w 0x1a760048193122a 0x9242be84b90b59 0x18640fd8c591ad2 0x227c07f85d50d3a)) (q (w 0x30142b344b981d6 0x227c25c8cae8bab 0x184c63a44b981d6 0xdf61be81988d3b) (w 0x359c75d4aa38122 0x240088122980b 0x18d421d8eac98b3 0x12e44428193122a))) (q (q (w 0x10a40c74c7581fe 0x13841e18137085a 0x16ac0f38e769acf 0x18045788d6707d2) (w 0x19d418b8c431066 0x33bc60f8ebb1262 0x31d414b82c9059e 0x23a449086110b6a)) (q (w 0x22144658193122a 0x152233ac0ff0972 0x245425c888501fe 0x81c13e4c758326) (w 0x19d463a892c99df 0x12e404f88848ceb 0x19d425286f098eb 0x12cc74346f181d6)))) (q (q (q (w 0x242441981630ab6 0x1eac28985211262 0x10f42b186f10e82 0x239c48f85670886) (w 0x19d447d8193122a 0x24f43b780eb113e 0x19d607f8c750332 0x1dbc0c985d51229)) (q (w 0x1fb40488199127a 0x3fc25c88850cea 0x9c1038caa8bab 0xa0413f80cd00b6) (w 0x1ba44e58199032e 0xe1c04f86758616 0x2194473891f0712 0x1cdc25c88851196))) (q (q (w 0x64c48a85670ef6 0x4cc1ef80448de3 0x44c19f8385061e 0x1c35f8c570d96) (w 0x38d4014805d0d4a 0x14bc21a8197019a 0xa8c14e809f1b0a 0x1ba436789f70de2)) (q (w 0x159c3bd876f0e6e 0x3ac43288e7123e 0x22144658193122a 0x7b414140458972) (w 0x4ce3088abc8227 0xf7e14b80450876 0x1e0c292898b06f5 0x1a1c0c989150d66))))))) (q (q (q (q (q (q (w 0xe1c33a87950616 0x12e444288cb0712 0x1afe48f88e710ca 0x24841a08c0f1021) (w 0x22da365c8cb11d2 0x1b2c35f835f1c3a 0x227c4908389070e 0x27c2ea88cb01d6)) (q (w 0x56a075c4b9110a 0x1b4c3a185250a26 0x9c02d80070d62 0xa0413f8973019a) (w 0x24f44a58d85032e 0x17f449480eb0e5e 0x239c48f85f10bfe 0x27c0c9891510ca))) (q (q (w 0x1e2f184b9110a 0x334013805b0d61 0x36140cb828104fe 0x9e04f893d1296) (w 0x2d1c1a08f631021 0x9c3978389070e 0x247c00389311d22 0x2214465886511ce)) (q (w 0x11421e84430972 0x2bc41ef8193122a 0xe22003c0450876 0x26cc3bd87370cea) (w 0x27c1ef80070ac6 0x245443288e7123e 0x12e444288cb0326 0x2bc41378132800f)))) (q (q (q (w 0x8b460d85ee80b7 0xf7e109898081d7 0x11225cccef1d31 0x24b40c989150892) (w 0x19d41c34007800e 0x652022c7370712 0x32e080812f0196 0x3ea2eac0111b5d)) (q (w 0x62c24e83130272 0xd641ab8063031a 0x1aca031c1610022 0x27c46e425784ae) (w 0x17be2248b32893b 0x284233ac3751cd9 0xa9402246bf89ee 0x1b4e153893a8d97))) (q (q (w 0x3c62378c51709d5 0x37c1ad47418142 0x1fb617a833305ea 0x48a408c9fd09e1) (w 0x38c68748338066 0x47c42240e382ce 0x221630c85ac90cb 0x230a44fc1fb0b59)) (q (w 0x15bc670405180a2 0x10245bc5571a4e 0x346e248cb8502 0x32d434e48e78026) (w 0x3984488469d856e 0x18447a748fb8fc6 0x37c42249098b6a 0x247e7aa8756922b))))) (q (q (q (q (w 0x2372490cf4f1645 0x141464d83f90282 0x2d0c4b74929937a 0x22c63c493182b2) (w 0x1f3c64688aa9277 0x184c15b8cfc8f9f 0x262e0f786269303 0xa4a45bc57b116d)) (q (w 0x3a7a55ec6a11b8e 0x1cdc38d4b238d42 0x31d625481949687 0x29e2646ceff11f9) (w 0x180c43f4c9b8762 0x23a2301c69b03c2 0x156430188d10cf6 0x37c46f1838a91d3))) (q (q (w 0x335a655c1e31ad6 0x1f3465ac7f1020e 0x255a670c1af035a 0x3c419a495783fa) (w 0x18b42ca828c81e3 0x2cc61ff8b308c5b 0x16e46a44cef8a2e 0x28471c89929a93)) (q (w 0x1eb63d681089acf 0x363647b867f1135 0x854342864d1cc5 0x1b2636489349b5f) (w 0x178c2f28d2d11f9 0x4d604f81349b8b 0x32443734dc79122 0x23dc2bd8ec11ec2)))) (q (q (q (w 0x144428b8aa49bc7 0x5043268cb0954b 0x1a140ca81b5181a 0xe241c3832317ee) (w 0x1dec2d787370dd2 0x18644688add1606 0x224473d8dc70082 0x36bc0674cb191e2)) (q (w 0x2fdc4c08f5906ae 0xc8c59e4daf8c32 0x1cdc37483891b5e 0x23e450385630ef6) (w 0x23d4468808d1962 0x371c02088911cf6 0x2fdc5134b3d91e2 0x16d46bc8daf02ca))) (q (q (w 0x2a9447788f511a2 0x371c02088f1167a 0x32c64488e7b011a 0x289c53681651bc5) (w 0x188c2f18b17036a 0x2a9447784490a22 0x224473d808d1af2 0x32c447c844910de)) (q (w 0x371c02088f1167a 0x6540a08f58954b 0x1cdc37483890646 0x1e946e2861e967b) (w 0x16bc2de8a07167a 0x3032658ce7b11ea 0x23446e285c90aee 0x155c66983ff0c32)))))) (q (q (q (q (q (w 0x2a9445b8d8d1962 0x371c0208e7b1af2 0x36be3ca808d1122 0x1af43358d2b18ed) (w 0x134c68b8e311bc7 0x37ae30c88f511a2 0x32c46f58daf11f1 0x35e42ab88b71b1a)) (q (w 0x39ec6e38041154a 0x3b5a658c08d1122 0x1cdc6584daf867a 0x22445528daf0712) (w 0x8e41598cfa954b 0xde01b83d69963 0x7cc50e8dbb1579 0x35e430c8cb10dce))) (q (q (w 0x1f421ebc8f511a2 0x17144688c0d0c9a 0x2343cc83d70d42 0x1a144488e7b03b6) (w 0x15dc1e285a8957b 0x1e3c3a985c90872 0x39dc37086e503ce 0x23c426e8e4f1b0a)) (q (w 0x23e42f28dfb19f7 0x27c5fb81b51512 0x1e641eb8041157a 0x224473d8aa5117e) (w 0xfc3714daf811a 0x37e46c287df104a 0x29bc4018e4f154e 0x23cc53c84dd09b2)))) (q (q (q (w 0x23d446788d1109e 0x21bc311403f811a 0xfc4788dc78892 0xffc20183fd11de) (w 0x17940798daf07f2 0x6d455e8a8911f2 0x1e641eb804117ee 0x224473d8aa5117e)) (q (w 0x37146e3403f811a 0x393c36d8ae281e7 0xb1c017843b1a86 0x157c0468a8900b6) (w 0x6d45f687de87fb 0x393c5858aa71b0a 0x29e426e84d914de 0x2a2447c80f311e2))) (q (q (w 0x2a9445f88f511a2 0x23e236dc8911cf6 0x155c47883fd01e6 0x22fc4488e7b0db6) (w 0x1efa1fec041154a 0x36140da86db8eee 0x16c7278b0b11f2 0x15742b584dd0ad2)) (q (w 0x15dc66988911cf6 0xff402086a117fe 0x1e641eb803f0dce 0x224473d8aa5117e) (w 0x3cc67d4777811a 0x23e46e2809f07fe 0xff466987771512 0x1b9c04683d70082))))) (q (q (q (q (w 0x2a9445f8799007e 0x31da01fc8911cf6 0x3d6435e80e709fe 0x3ce47a8d7907ae) (w 0x5041ac8223053d 0x1ba407980411b0e 0x371430f87a51396 0xfc2d785bd140e)) (q (w 0x22fc04688911cf6 0x2c8c1e1403f954a 0x2ffc37385bb0482 0x185458a88f511a2) (w 0x2a9445f8c9107ae 0x15ec2e18669011a 0x224473d803f11ee 0xff601784e087af))) (q (q (w 0x18541eb85bd1819 0x234401f88f70af6 0x303201fc8911cf6 0x39ec468857b0c2a) (w 0x22fa1ebc5bd1122 0x345c1c888f901fa 0x16f447a88d10ada 0x2af445f47778d42)) (q (w 0xff468c88f9054a 0x36342de82970eee 0x224401f804107ae 0xf5c334868487af) (w 0xf5e2de88911cf6 0x6a44788e4f0a91 0x22fc3ef8391035e 0x2a2447c82a5054e)))) (q (q (q (w 0xfc14b804107ae 0x28746dd829287af 0xf5c30c8d5513ba 0xfc14b81dd03b6) (w 0x34ac4ec81d887af 0x3c623bbc66b05e2 0x31ac3bb86e71ace 0xa5c46882b10fbe)) (q (w 0x3cc45f8619007e 0x2344488e7b07ae 0x1af42488cca81e7 0x2afc21289810dce) (w 0x186447a88d11a86 0x1b9c07988f88dcf 0x224473d83d71af2 0x3ce01f8297011a))) (q (q (w 0x22fa373ca271ccd 0xfc14b82a50716 0xd523bbc0f30082 0x39246a18b5317b2) (w 0x23d43bb88f9140e 0xa5c04688911cf6 0xfe07983d7007e 0x3a9c17881df0fa1)) (q (w 0x39ec079803f1922 0xba01fc891011a 0x7cc149408d835a 0x258c04f895081e7) (w 0x22c38943d7854a 0x18644a08295043a 0x1464277471383e6 0x23f42938f3289df)))))))) (q (q (q (q (q (q (q (w 0x77c6764777904a 0x23d61588b489123 0xa4c2d383e7006d 0x184c2dc81f31a92) (w 0xf9e6188eba806f 0x33122d3c5c117ed 0x2506140828317fa 0x2902277c14f09dd)) (q (w 0x83400f825d061e 0x4c41c480cb025e 0x15ec1b8401f8332 0x14146a285088263) (w 0xddc1bc86ac841b 0x5740b0877884bb 0x7e00f8384861f 0x1a414a80a105b5))) (q (q (w 0xa540338ac086ef 0x7ec5f74379865a 0x47408f877892a3 0x290633d88f8944f) (w 0x25444968caf144e 0x2a9637a8d78925b 0x2072496c1fb125a 0x22d255ec827165e)) (q (w 0x9f255fc90702b2 0x26ac68d427d854a 0x346c0a3819a9583 0x26fe4df8c168337) (w 0xe5c1cd85c911bd 0x2f663bd8adc9693 0x343a5dfc41b177d 0x205e0088167102e)))) (q (q (q (w 0x2e661ac8b990715 0x1dea5f6c4970319 0xcf46744bfd808a 0x33a667289169997) (w 0x1eda047c939011d 0x185c6984ced856e 0x12dc70783fc99f7 0x21642a48a1687fb)) (q (w 0x284c26587790c32 0x3fc33d89931212 0x71c17b876d065a 0x118c644476d85ea) (w 0x25640fc80330afa 0x36a419682e905ee 0x7e651286a10eda 0xe344ed89670361))) (q (q (w 0x259e3148f150716 0xcb417b83f50639 0xc72695c76d0076 0x14fc47487b70b7a) (w 0xec007832d05d2 0xa7a698c2f7144a 0xba427a429f87e6 0x19ec2c08a0689eb)) (q (w 0x6643728a2b0326 0x64e2d783f3013e 0x2f46cf82711c01 0xf9c0c9856d018a) (w 0xb427a800d0482 0x34c461980411b52 0x155c17481f91a56 0x3fc3b6811f144a))))) (q (q (q (q (w 0x6945df40bd85ee 0x2f424a840f1be6 0x3412083e70326 0x36a407f804109ea) (w 0x2894350802d023e 0x34ac6988c330aae 0xba417b876d03f2 0x2f62de87b6805b)) (q (w 0xe340d3816d1e2a 0x155c51282f5005a 0x1db46958d311866 0x241a016c2e905ee) (w 0x64e41880c59856 0xcb417b802d0651 0xb6350876d0076 0x2f9c3cf8b9702d9))) (q (q (w 0x24f40ca44f5982a 0x2e5e08f855c8b03 0x1c33d86e7140d 0x13d45cb8c671b96) (w 0x15f46f282410082 0xb42d6831d0b7a 0x1a8451281f91a56 0x3fc17482f505ee)) (q (w 0xec08f800f065a 0x19ec3bb402d8eda 0x16043de800713d2 0x1854577814102ca) (w 0x13d6248848683f3 0x1a8c07f804b03f1 0x1db408f82f705ea 0x7e60168a89005a)))) (q (q (q (w 0x142c52c85d10d29 0x176428746e78a12 0x1b9c24c848706b2 0x1a4c27d8e00890f) (w 0xb8c34c44fb9e16 0x121c1a984fb0d36 0x1e7c5ee887e85c7 0xb8c2be85a90b76)) (q (w 0xbdc51286a303f2 0x45c007832d05ea 0x1db4016803b023e 0xb8e1528a6c83f3) (w 0x372a243c67b000d 0x1db408f82f703f2 0x1040168d7883f3 0x19ec45f41f983f2))) (q (q (w 0x1d4c1ff8ce489f7 0x121c3728a0711ee 0x23022ecc09f1b0a 0x201447789070796) (w 0x176448088d310a6 0xc6c544831d0c2a 0xb40fc81170d46 0xcb43b6811f0076)) (q (w 0x47c6e582f701fe 0xb461c876d05ee 0x1766679838a83f3 0x47c17b8bdf0081) (w 0x3c0fc8a250bb2 0x7e617a82e90eda 0x174c349c5710d35 0x174e35183591732)))))) (q (q (q (q (q (w 0x107c13785d10c11 0x2e422e8c69b0a0a 0x14141fc8ae916de 0x3c542dd814114de) (w 0x30cc27a8bc9001a 0x3c08b811f027a 0xbdc3b682f505d2 0xb41c58a251c06)) (q (w 0x29642e844f583f2 0x1a8c27a8a8d0a62 0x7e409e802d05ea 0x1db408b811f05ee) (w 0x3c54006413d8716 0x4f40b685d31792 0x17641c5838d034e 0x3c17482f505ee))) (q (q (w 0x7e4512802d0eda 0x13d65b08a78827b 0x20dc503867511f9 0x160439789e9090e) (w 0xb5c1ac814109ea 0x8746448d690082 0x47c6d4800f01fe 0x1db409e8a25005a)) (q (w 0xba40fc82f71866 0x179424388f685af 0x11846c288768b03 0x17463d286e9090e) (w 0x21da2c0c5810c3d 0x27a424382a508c2 0x2ba22c0c5d10b02 0x17463b6811f05ee)))) (q (q (q (w 0x3fc2e885811919 0x1db408f813d001e 0xba417b8c330b5e 0x308443f413d85ae) (w 0x16f42dd800d0a7e 0x308216bc00f063a 0xb5c09e45818a86 0xec19682e905ee)) (q (w 0x2c543b681f9144a 0x4f6177802d805a 0x136453c853f17b5 0x7e4016813d144a) (w 0x3342016c76d001e 0xbdc2be813d8c22 0x102c53f41f9865a 0x7e412585f11c02))) (q (q (w 0x7e6512802d002a 0xb5e6058c0f0245 0xbdc17481f907cd 0x244c7b98ef283f3) (w 0x3c418e43e79186 0xb41968aa48817 0x152c03145d18082 0x289400a800905ae)) (q (w 0x174e341831c80c7 0x17661de85391986 0x1b142ec85d30d31 0x174e00a800905ae) (w 0x17664938c13120d 0x2c0c4888c1311fd 0x174a373c09f0bb2 0xcb417a82f700c6))))) (q (q (q (q (w 0x2cd2031ca25005a 0x240b48ccd0966 0x87464483588967 0xba417b8c33144a) (w 0x9ca2e9c02d02c2 0x174c05e8273847e 0x10a41fe84b30aa2 0xfd424c841d0856)) (q (w 0x5400482f505ae 0x174413a8a25005a 0xbdc03182e91866 0x62c09c89c6817b) (w 0x4e617482f5031a 0xbdc03182e91c51 0x341c25f85ac85af 0x18141f943f58d42))) (q (q (w 0xa5c1c582730366 0x5a40308a2d0dce 0x46c1ac814100ce 0x277a030c23f0b5e) (w 0x1840918dcb090e 0x4e2030c0091866 0x1edc030816100fa 0xbd417b80bd05ae)) (q (w 0x28940fc802d05d2 0x1572030c0630ba2 0xd640b48b15096e 0x18601680610496) (w 0x18e4648f3b070d 0x1f649782a51199 0xb400482f51c21 0x280c734402d80c2)))) (q (q (q (w 0x336c48940619b0a 0xa9477840bd9e22 0x4e647e88f911ee 0x1a841258a4d06b1) (w 0x23bc65f8c9683f3 0x1bd2139c487106e 0xb419a42d783f6 0x12ce5128e1c87fb)) (q (w 0x156402845d1805a 0x11241f345d3917e 0xa9439182d90f4a 0x27c2ec43e7813e) (w 0x156c51683e71e7a 0x1adc33a43e78ab2 0x20dc50388fd0272 0x174c1f384870b5e))) (q (q (w 0xb402085af090e 0x4e617482f71866 0xa0438689d504e5 0x6c42ac8041013e) (w 0x23414b8e0302d2 0x4e41c6838b06b2 0x79c619859503f2 0x8fc0f082e905ee)) (q (w 0xbbc16b85d11016 0x2162046c02d066a 0xcd402081ff0096 0x35ac17a802d011a) (w 0xe2c70189668273 0x35ac01781e103b6 0x156c6e541398272 0x4e609c85d083f3))))))) (q (q (q (q (q (q (w 0x9ce65581ef0c75 0xb5e42c804b142d 0x2d0413989d9129a 0xcc451289d70666) (w 0x377c06841398272 0x13cc40c42738d42 0x942177c8630ca6 0x1a4146862712da)) (q (w 0x7be35082b903de 0x3c42128c2bf08c1 0x3202146c43b0c66 0x219a15cc6e10f1e) (w 0x13ce48883e787fe 0x1ac1fa8e010af9 0x88c14a80331946 0x7e447f815906a2))) (q (q (w 0x3fc66b86e11352 0x7ec6e08caf05ba 0xe2c15f87e31b86 0x35ac35081ef1caa) (w 0x7be09c88ad11b2 0x28220fcc8d91491 0x10dc1e2884b0c42 0x24c0fc891319b6)) (q (w 0x335c3728a2b0ea6 0x23640f785e30fc6 0x32bc46c825101fe 0x4de09b8cae83df) (w 0x28ac1a88cbb0fad 0x159c3bd87750d76 0x2240c68f110282 0x3c2c2dd84e1077a)))) (q (q (q (w 0xec1118a090b5e 0x4e40918c591066 0xa5c71e81ef1ad6 0xc4c18a82dd0582) (w 0x32bc09b81b11b82 0x1a845098461057e 0xe3465784b703f6 0x28946f8863a8113)) (q (w 0x118a044c0891ad6 0x2f2419886850c9a 0x1a841c58215043a 0x18ec1158a250c76) (w 0x20a209bca250272 0x1b4c55787e30782 0x2aa447f855b11e2 0x1c94393870b13aa))) (q (q (w 0xbc403822d12fe 0x12543a98bcc83df 0x336c66b838b0dca 0x27c48986a10fc6) (w 0x156c47881070082 0x7e6044802f100e 0x7e4128c2c50715 0x564667834c88c7)) (q (w 0x7bc488846311fe 0x2240208913115a 0x1a2459c41ef8272 0xcc46b689170c9a) (w 0xa0428881e70d36 0x27f4515870b165e 0x177437086e507f2 0x1a8447d8aa9092a))))) (q (q (q (q (w 0x244133826f052e 0x22402088ad1226 0xe2c16287e30272 0x5d44884463826e) (w 0x23fc2ad81f911e2 0xb143f1809108c6 0x22b409b80410716 0x22401788070272)) (q (w 0x1f8c4998a8082eb 0x224489804104a2 0xccc07f833103ce 0x4dc0ba81ef05ba) (w 0x10402581371baa 0x12c02041378112 0x119c75d41758112 0x231a0bac13702ea))) (q (q (w 0x187403e82a50bca 0x27c06241ef8c4a 0x2e2a062c92f1062 0x268c49e814918ea) (w 0xbdc036836483f3 0x2074036ca9d1c0a 0x20c41528c1b058b 0xb161b182c486cb)) (q (w 0xa5c75d8e4d019d 0x16d448482c5070e 0xb1634383650c22 0x20ea1b2c1f90e5d) (w 0x1bb442488610e36 0x19743328ebb0f4e 0x1a44132848f0b0e 0x6040bf8f3f18aa)))) (q (q (q (w 0x5240fc86d70f7a 0x82c28e867b0cfe 0x9965598375070e 0xfe454289a71145) (w 0x27c45d9857b0446 0x179475d88c888c7 0x178c32e8463118e 0x118e28e86910d1e)) (q (w 0x118c1b5806d1145 0x99444581f90f7a 0x121c33f817106ca 0x33bc461406d89c6) (w 0x231430081d50fb2 0x39ac45141f9917a 0x230c24885171d02 0x2bc40fc84d30cd2))) (q (q (w 0x7e62f185e51192 0x11ec2498d5f0319 0x15ec5558819092e 0x11a404f893084cb) (w 0x12a4278436587f2 0x2754231c767032a 0x196c16e83510e4e 0x104451815906ca)) (q (w 0x374c1b2c23d0482 0x88c1fc8b1f1642 0x18544f88bb30af6 0x12942f181f9118e) (w 0x19fc44584e3090e 0x88c1b241f9918a 0x12946e9888307f2 0x2c8430a8b1f118a)))))) (q (q (q (q (q (w 0x138c33f888b0af6 0x12740204365890e 0x25243b583c508cf 0x19a40ac83c30b76) (w 0x9c42f382651146 0xfe41b285dd19aa 0x2c7c5908dd31106 0x121c25286150af6)) (q (w 0x231433f888b09c6 0x1ba42314265917a 0xd962e687950f26 0x118e33f867b1ae9) (w 0x35a411183ff06c9 0xd9633f888b118e 0x1ee41ff84a70871 0x1b8437289fd0ea6))) (q (q (w 0x21c41b2808b032e 0x231c271815908c6 0x228c7038f6686cb 0x22f40fc826506ca) (w 0x121c33f881f1116 0x88c64041f980da 0x121470381c884cb 0x129454e895b02ba)) (q (w 0xd9624382f709c6 0x118e4e78ea11b9d 0x1cbc199893d1d49 0x5042318041058a) (w 0x1b4271836506ae 0xb1624382f703f2 0x1ba47ac8e150081 0x11445ea877b0282)))) (q (q (q (w 0x2ff21b2c517138a 0x10454885650546 0x227402d89810876 0x7840ed80a906ca) (w 0x223c44b883b111a 0x19a475d40a98a2e 0x2f621b2c6110e76 0x399c02044518a2e)) (q (w 0x1ba40ca81411eb2 0x1f541b2889d08a2 0x7840ed84870152 0x225428b81f9111e) (w 0x112054c67f058a 0x31543568041053a 0x1cdc4e986a51eb2 0x1dc402e81410322))) (q (q (w 0x158c6428ad90ef6 0x2a4085810f0952 0x121c0fc88950a2e 0x223412a81e103b6) (w 0x19fc16288971076 0x784768805a8153 0x2040a08790821f 0x150407c818f0312)) (q (w 0x115459340f98342 0x5740eb87910102 0x68444781e102c2 0x3d2a07cc08b01f2) (w 0x76c0cb80f91eb2 0x121c447810f03c2 0x129433f8e4f0956 0x3d64365804081f3))))) (q (q (q (q (w 0x1ba407c81410322 0x20ec44681e103b6 0x223c087889d112e 0x10da07cc67f090e) (w 0x220c6c6415d889a 0x129424383f907fe 0x13c40c8843888ab 0x3e43ab876908aa)) (q (w 0x3c6207cc4ab0952 0x24c02087d50c32 0xf7a23dc08b013e 0xb8c1f0c61f07c2) (w 0x7b400082370bca 0x1b0437586f90e02 0xdf4510836f040e 0x28ac15289631cda))) (q (q (w 0x66449e872f0dca 0x226c22a8b56840f 0xa546bc81311992 0x8e472f856f03fa) (w 0x1e3c10380410c32 0x3e423d81990dc2 0x223c054810f113a 0xb1441d881b112e)) (q (w 0x1b4271867f04aa 0x374a054c48703f2 0x10e207ccc911aaa 0x1e4c37487551c6a) (w 0x226c1ff87bf0f2a 0x19fc2438d79116e 0x1ba471a85ee858b 0x19fc162889508a2)))) (q (q (q (w 0x11566f18c62858b 0x22747878d05057a 0x3e42bb857b058a 0x1a1c27184870c32) (w 0x3e633f8899094a 0x139426e8e4f0959 0x2bc42f185c90d16 0x38b41e1889508a6)) (q (w 0x197433487f7078a 0x5bc10a8ebb0b56 0x1dec3ca87c7141e 0x341414b80450ebe) (w 0x1a1c27186110b6a 0x225c44c883b111a 0x15ec44d8577111e 0xb1633f84a5090e))) (q (q (w 0x114e02287950f7d 0x226c162889d054a 0x223424385770af6 0xb1633f88971076) (w 0x393c1038373131d 0x114228889509ba 0x129441d888d054a 0x3cd2228c67f112e)) (q (w 0x114444e86110d92 0xb14648816f0b7a 0x1a1c27180f90082 0x19fc44c84a5090e) (w 0xb1604987d481f3 0x18640f982930576 0x11547a5867f0116 0x138c33f84a501f2))))))))) (q (q (q (q (q (q (q (q (w 0x2c4c24240f9890e 0x121a228c2f7153e 0x15ec243445592a2 0x121c17b84550fa2) (w 0x3e4252848708a2 0x2a60fc84e30152 0x7dc2ca87991bc9 0x115636285aa81f3)) (q (w 0x22c46df830d02dd 0x27c10340f981f2 0x19fc198888882df 0x1e940458b66861b) (w 0xa5c133861f1ad2 0x5bc020447b88c2 0x19fc44485af08f6 0x954457883f114e))) (q (q (w 0x3aec45a80ff08aa 0x115604f804482df 0x11ee152861f0f4a 0x22d42f2816f0669) (w 0xc34580864d1d76 0x15ec459867f1112 0x222407c81f9090e 0x121c27180a90cfe)) (q (w 0x27c229416f894a 0xa9445788a5107e 0x121c2bd88b30aee 0x11543bd430d8082) (w 0x19a45638567052e 0x43c75d843b115a 0x10418688b500b6 0x5bc0fd85950b3a)))) (q (q (q (w 0x138c24384a501f2 0x229c33f888903f2 0x2a445788a5107e 0x18444538f3081f3) (w 0xbb4335865882df 0x13746a688ac861b 0xf2c02287fb0ef6 0x22bc452883f013e)) (q (w 0x22d43b58041054a 0x19fc44484a502de 0x229441f847a8797 0x33246884453915e) (w 0x7ec30c8d070012 0x39a41fc888288f7 0x17943ab84ab1166 0x27c2298045040e))) (q (q (w 0x95423d8041054a 0xf2c2d785bd19ea 0x3e40b788b5061a 0x222441f88a5115e) (w 0x121c33f84a50152 0x2392054c1f909c6 0x2fdc06740f99212 0x3e4230889d1e1e)) (q (w 0xaac14c80410c32 0x1802067c29704aa 0x246c75d81330cd2 0x10474582a50fca) (w 0x15fc46d889708c2 0xd0c1c080cf12ee 0x19ec17287110e3a 0xa5c083867f090e))))) (q (q (q (q (w 0x13820b7c3050416 0x4cc24d8a2903aa 0x7e63088da71d76 0xf7430e4207913a) (w 0x199c53e42e587b6 0xc365608ad0860b 0xd0e6fa8aa30fdd 0xe063eb8e591501)) (q (w 0x1fc441280911805 0x33141c043cb8f9a 0xb7407f830c8703 0xf2a1edc331066a) (w 0x1c344ea83cb993e 0xf2c72c44538502 0x190c4bc43cb8332 0x27f44e9834d1e9a))) (q (q (w 0x25bc0ac86e11352 0x68c59544618a2e 0x2c54511448f871a 0xff419844938272) (w 0xf401d845887fb 0x7241d08a9e807b 0x38144a68495838a 0x12764a68a86892f)) (q (w 0x301a01bc2bd006d 0x364430484a983be 0x18640fe8bce89cb 0x15fe30986348a83) (w 0x15fa2eec2c30c69 0x16345a9457f8b82 0x329c23e859e8b1b 0x155c6e0802e8b3f)))) (q (q (q (w 0x179e30b879c8b83 0x342a302c55b12a5 0x156c52946098c2a 0xbbe13982ee8c27) (w 0x31aa058c6110161 0x542ea461d8c32 0x43e484810e8bab 0x38a24bc95b092d)) (q (w 0x369c04740e38022 0x18867a78c0c811f 0x262231dc9b91a71 0x3d3c74b46439212) (w 0x7960f288e68cb3 0xde20dec1bd17f1 0x1844316437986a6 0xd9648483648c5b))) (q (q (w 0x23fa075c25b01d5 0xc8413e46659542 0x7dc37d833484fb 0x184479a43218b7a) (w 0x1ade4848f308d13 0x2a8a360c5170f85 0xd9468146c98546 0x35e2365cd430266)) (q (w 0x5a476a46d78aae 0xf0c51b86988dcf 0x662376c6670b76 0x41c40246fb9ac6) (w 0x237425388108e03 0x368c00947118dc2 0x3d2a18fc6a1063e 0x155c6dc471d9ad6)))))) (q (q (q (q (q (w 0xff407f8f3d150e 0x24c6788199032e 0x34b2392c1af0fd6 0x9446b6838b13b6) (w 0xff40ef81db1ad6 0x1b1430c83288ebf 0xca619a833105da 0x48c24380e913fd)) (q (w 0x3c0c612833311f2 0x10468d834f05ba 0x1b840ff81fb1352 0x24bc66f836b07b6) (w 0x137441888b519e2 0x1023b3c38d034e 0x79c0fd86e5136a 0x1db604983db193e))) (q (q (w 0x29b43bbc2971915 0x1b946178a2b0082 0x1db44128ce1105e 0x1023b6c44d034e) (w 0x36c41a1890b0dae 0x23f4495884b020e 0x1db447688351026 0xd0e0d381af09ba)) (q (w 0x121c41b83db11f9 0x1a5c64582b3171a 0x102a3b6c1fb1b82 0x114c2d781e70c12) (w 0x1db402082a70eba 0x137426580930686 0x11341c681a7035e 0x37f445943438ece)))) (q (q (q (w 0x15b41e58b150dca 0x6bc26e80410996 0x212c45c844d034e 0xe340498767114e) (w 0x121c26588a88797 0x354464582b3171a 0xd0c45383cb1b82 0x316409884868567)) (q (w 0x2c542ac85570fbe 0x250416e82230666 0x26a43858d1b069e 0x27c64f86e10dca) (w 0xf6c0f381fb0082 0x1f5c3f7814706d6 0x6bc26e82b30f9a 0x2c52159c38d034e))) (q (q (w 0xf2e1c683438ada 0x165c18c8e7f1865 0x205c3518a230036 0x1fa417087e10aae) (w 0xff40fd81ff03ee 0x1f4c04f83cb0fde 0xe340d381af0f9a 0x6e15983fd03f6)) (q (w 0x2cac70989d70631 0x7ec0fb86850936 0x336439243cb87fa 0x1c344a589d50f36) (w 0x6c0f381a70502 0x10404f83cb0b5e 0x6bc15983fd03f6 0x6e1c58297071a))))) (q (q (q (q (w 0x7ec0d789db0d25 0x6c1fe838d042a 0xe0404f84528567 0xa5c76784dd035e) (w 0xe3415980410996 0x2b5c16a438183ce 0xacc11583810ebe 0xd0c19442d58036)) (q (w 0x35ac0fd838d0632 0x6c159822b05aa 0x24cc663401b8716 0xca418c42b38fc6) (w 0x35ac0fd80891ade 0x2ce216ac22b0036 0x11cc3728a2b0802 0x19cc60f85bb1dea))) (q (q (w 0x22b446c8913144a 0x6c16a80410096 0x1a6c29c8c0a8653 0x3d1c47f848711e2) (w 0xc144888cdb0e3a 0xc6458a825104de 0x23644568329026e 0xb54020804b1226)) (q (w 0xa5c00d8a250456 0x38145ef42d58716 0x1a8c14584931912 0x854512801b0272) (w 0xc1616a838b07fa 0x1f4c4408b3110f1 0x9440b4830510f6 0x16842608b150a22)))) (q (q (q (w 0xc64137869b09f2 0xd540168e0506b2 0x1a8c14584931912 0x854512801b0272) (w 0xb5c16a838b07fa 0x124c6448c9503fe 0x6c09c86a30516 0xe2c1fe8215144a)) (q (w 0x2d443f1425185aa 0x4dc58a8911185e 0x27c0cd8829091e 0xcd416e88ad01fe) (w 0x245c489833107fa 0x94400d80410096 0x16642608dca8517 0xbe41758b9b026e))) (q (q (w 0x6c020804b065a 0x5da09bc0e904a2 0x216409b833301fe 0x12c14581e703fe) (w 0x35e209bc01b0082 0x4dc00d80898112 0x5de2248488826f 0x23fc722815916d9)) (q (w 0xb5e1ff88aa85ab 0x1f8c47f87b319b1 0xa2a182c913115a 0x30c2044c01b0112) (w 0x1a141e28b2b1292 0xb643aa85af086e 0x1cc15980950e1a 0x79c49987e319b6))))))) (q (q (q (q (q (q (w 0x10402589171226 0x6c128808903f6 0x27c35c8c9e80e7 0x22b40398b511052) (w 0x79c0fd80410096 0x2c52145c01b0112 0xb741998c59096e 0x327c37089a91a36)) (q (w 0xa5c1c881a9013e 0x20a445689170516 0x12c09b807316a2 0x94404481fb0082) (w 0x190438a428b8036 0x29a4346814b0a52 0x274c518897f14ce 0x52e1b589a90f1e))) (q (q (w 0x8b40a587091c35 0x20a41458bbb1222 0xc6c456807316a2 0x12c48b891303ce) (w 0x6c04481fb0082 0x3fc6dc404b84a2 0x10409c81e71cee 0xa5c00d825103f6)) (q (w 0x4dc044838b12b6 0x5d4588401b8096 0x1b146db404b8036 0xccc2da8611141e) (w 0x6c16382cd0632 0xc640258d7100e7 0xe2c00d82c7059a 0x1cc48482428097)))) (q (q (q (w 0x6c0258a250b6a 0xb1c16683191ae2 0x1f8a00dc38b0036 0x2174460404b85aa) (w 0x4740eb4073920a 0x28d42a64089823e 0x350a09bc8c11186 0xe1c34882970bc6)) (q (w 0x27f44e9872f1e8a 0x390472186e1127a 0x199209cc109141a 0x390c00d893d1d26) (w 0x4240a5ca2d026e 0x226a084ca2d0272 0x4e65628a971e1a 0x1f8402083071181))) (q (q (w 0x27c04c809d01a6 0x201444989830bd2 0x1dec374813911a6 0x34e2b1876f1346) (w 0x23041ba899501ad 0x35e2ad877113a6 0x2bfc094c12902fd 0x2a5c40688c706ea)) (q (w 0x6c06b8ac50292 0x156c350863901a6 0x1dbc4d1877b0dba 0x2c2c76240d38ac6) (w 0x1e1a06bc76f1346 0x2fdc60585af1802 0x240c4858b170bc6 0x2cfc139855b01ae))))) (q (q (q (q (w 0x158c06987751456 0x27c04e8cea81a7 0x32042e4898304b6 0x194c74085771036) (w 0x32140a9815708d2 0xffc6268abd165e 0x208441787f1104e 0x1dec374855b01a6)) (q (w 0x158c3b78a2f1346 0x35e75587b681a7 0x33dc691826f1c32 0x7cc1248a5113e2) (w 0x2e044a48885038e 0x120425d84770caa 0x368c1398aab0af6 0x4e659f86a10ab6))) (q (q (w 0x306a0bac85b09d9 0x25ba0bfc3631382 0x224a121c3630b96 0x3d12128c805020a) (w 0x35d445c425b9982 0x194a145c92b1216 0x1a842d184af0d06 0x3db440342b3896a)) (q (w 0xb366f0869a858f 0x1f643f78c470fc1 0x35d445a42d58fae 0x4c216cc907124e) (w 0x90c4644329847a 0xcb64978907116a 0x1a8421684210bb5 0x390c52781968687)))) (q (q (q (w 0x120417d865a8703 0xf6e10a83348797 0xa52200c32d1225 0x24c211dcc790476) (w 0x242c45c892b07fe 0x22cc12188c6852b 0x90c420440b920a 0x21644d78855108a)) (q (w 0x27ca229c08b0142 0x1a8434e4477854a 0x244402588ac891f 0x8ee350823a8097) (w 0x292249c06b0825 0x242a276c00b0022 0x24bc67484f99aca 0x1a6c42f838a8a9b))) (q (q (w 0x172e22488668b33 0x244a279c4f311fd 0x336c5b643d787ae 0x24441ff89130fc6) (w 0x2db4794464191fe 0x19942b985648ccb 0x2cf4790457387fe 0x242c44989071182)) (q (w 0x26c451e46658ae6 0xbdc17d86651232 0x16243208f11052e 0x26042bd8de5056a) (w 0x156c3508cfd1962 0x1a646f283a30ab2 0x50413982b30c9a 0x15ec159466586b2)))))) (q (q (q (q (q (w 0x241c28b85d88ce7 0x27c5668449125e 0x1b6c16345d98ab6 0x245c44a89111226) (w 0x156c2ec869391fe 0x1043398ebb0ab2 0xd640a08665005e 0x1a6417b85770ab2)) (q (w 0x176613982b30c9a 0x94456e85170a99 0x1d544cb8d851ee2 0x7ba332c09f13aa) (w 0x7be2d784491e2a 0x7bc4838c81124d 0x79c2d587930ab6 0x199438687a30506))) (q (q (w 0x156c2ac86a1013e 0x1041ea8d430d26 0x322411f81c5005e 0x90411c826b06a6) (w 0x15642ad85d90446 0x37942c485770746 0x193434c82f705f6 0x16920f7c2730566)) (q (w 0x13417dc09f07e6 0x29c11182691912 0x1040d989d906aa 0x15640a08589005e) (w 0x7bc1ab855b1eba 0xd52026c2b31bca 0x7bc02683538472 0x2b1a026c2b31bca)))) (q (q (q (w 0xd941aa8d151912 0x176635085b500b6 0x1dec0f389cb1c35 0x10ec34185670b56) (w 0x302c257842f0cae 0x8e413582690082 0x104c1aa83d50446 0x1764026880b1eb6)) (q (w 0x16241d185590d42 0x37940f7855b06ae 0x275c159867304e6 0x1361598de503de) (w 0x10ec3df805b1225 0x27c37084f30f1e 0x23fc0178041058e 0x5042bb83531222))) (q (q (w 0x245c2ad82b306ae 0x156444a8273059a 0x7bc1598de5009a 0xf24488404d8ce6) (w 0x16c062426991fe 0x1dbc2b28add0876 0x9a404f8197127a 0x3d6c2318041145a)) (q (w 0x5042ac804d1eca 0x7bc166855b06ae 0xacc33982731bca 0xacc6b58de4809b) (w 0x1fa47a887d6818b 0x22ca0f7c7d50f96 0x7bc51e8b3102b2 0x36646608b6c83df))))) (q (q (q (q (w 0x26c428b8f2907fe 0x112c565426983de 0x224c3f088050bd2 0x8b415c42c784d2) (w 0x23fc456891108e6 0xd4e1168c808573 0xd4e1a98b190f29 0x27c3d683c104d1)) (q (w 0xf040a543c98036 0xd4c4d8809f03de 0xae400d837f0792 0x52c1e082c686a7) (w 0xae41a988ab013e 0x15ec00d837f0aee 0x156c062802f0082 0x1341598de50ab2))) (q (q (w 0xb5a062c2731616 0x102c2f28bfb189e 0x3c4416a80930802 0x22b40ac86408297) (w 0x5642b942c791fe 0xb5645188c1118e 0x242c66085731255 0x3c4416a814b05af)) (q (w 0xa5c15b82b5058e 0x313c6a189068297 0x241445588c10fc2 0x2cc46b0857286a7) (w 0xf241c788b28793 0x145c2b2877105aa 0xa3614682d706a6 0xa3402585b1058d)))) (q (q (q (w 0x305c19c8af88097 0x146c39b87431836 0x111421f89ad0f2a 0x18cc7b989130b92) (w 0x215c46b890d0876 0x245c1b1891107fe 0xa441118a54851b 0x56414684f30116)) (q (w 0x244446183ff06c6 0x23fc48b8895115a 0xb1e1918c16851b 0x27f44e9869104b5) (w 0xe043d68a0d0dc2 0x336a09bca2d026e 0x52a12dc43519ca 0x61216acde50af6))) (q (q (w 0x22c276813716ee 0x178c2c682710522 0xb5416bc57b0096 0x6dc6f283a30d42) (w 0x201466588c085ab 0x15dc15c82691126 0xb54020857b013e 0x134402682b30ab6)) (q (w 0x3a0a16ac559018a 0x36407d84a305fa 0x4240258271031e 0x3794139855b0d42) (w 0x13440db804d0566 0xfcc04f82970ab2 0xacc2bd80c505aa 0x12c16b80408097)))))))) (q (q (q (q (q (w 0x1a840db82d5052e 0x37941d185590ab6 0x1344062804d0566 0x274c74d87888097) (w 0x160c10783dd0b66 0x17bc3b8839709f2 0x83e60e8cdd10fa 0x22b44618c99084d)) (q (w 0x15642ad88ff122e 0x83e32b865d041e 0x1564200848101b6 0x39410740db8ab6) (w 0x18d420080db031a 0x9cc09b80d9016a 0x34f42ca82710bc6 0x163414884530902))) (q (q (w 0x187402680c50d42 0xacc6f282b50af6 0x36e2ad85590096 0x1ba41ff82510331) (w 0x188c27c87a50816 0x201a107c44917f6 0x225446182d59996 0x2d431a8401041e)) (q (w 0x114c09b80db01b2 0x9c469e82910b2a 0x156435085e30b1a 0x1344062804d04e6) (w 0xad42ad857b0c3a 0x36e02582b31bca 0x1a40e280b501b1 0x2042ca862d18e6)))) (q (q (q (w 0xe8c08486310c66 0x172a05ac2b50c3a 0xed206cccc109f2 0x20144608199067a) (w 0x42644988ab04a2 0x42409bc5170e09 0xa34107c0d90816 0x1a8406d80b50802)) (q (w 0x1342bb82730ab2 0xad42bd84d1018a 0x156c159804b1bca 0x36e1b18ee6816b) (w 0x1cbc482897d0d4d 0xcf408283851d96 0x1b04402427186c6 0x1b0444d42d7901a))) (q (q (w 0xd8c16b82711126 0x4dc45942718892 0x41476541379156 0x9c444588c10ffa) (w 0x1e52138c449026e 0x204c64081050f62 0x242c45088b91256 0x41428b87c085af)) (q (w 0x22744078907124e 0xa3416b8271116a 0x1654111826b091e 0x2d404582930522) (w 0x3142bb85590d42 0xad42bd804d09a2 0xacc2ad804b1bca 0x15dc2bd82b8816b))))) (q (q (q (q (w 0x83c1b2840084e3 0x9c42bb857b013e 0x156c02580b50082 0x134402682b31bca) (w 0x9cc5858559018a 0x2d61398b0a8097 0x22c04f89f50081 0x5fc121829704e3)) (q (w 0x241c5a187c682ff 0xd8c3e4817f0916 0x312c609417f8d42 0x1040ac81fb0296) (w 0x5fc2e988c1118e 0x52c313417f8d42 0xa362ac855b03f6 0xb64148c4c50e75))) (q (q (w 0xa34020872b00e6 0x26c428b88c106c6 0x1a8431c84a502fe 0x1ce18d85590ab6) (w 0x33bc45a82910fad 0x1cc45588b3026e 0x15dc1d1855b0d42 0x36449740738af6)) (q (w 0x52c1498d430116 0xa2c0208e8503f6 0x156c350863900e6 0x1ce2bd831b0ab2) (w 0xa942248961026d 0x4de04f840b0802 0x32bc0fd814b1ae5 0x15ec03982b90082)))) (q (q (q (w 0x15642ad86a1016a 0x32bc01740738aee 0x12a08dc11b0ab2 0x379402680c500e6) (w 0x1a8469a404b8566 0xb5444a404d8576 0x230c48982a500e7 0x52e07f8a86818b)) (q (w 0xae431c81370515 0x5fe5cf804a826f 0x19340288699026d 0x1a41988bef0082) (w 0x35dc2d585b9043a 0xc6c0fb817f097e 0x9cc2ac855b0d42 0xacc339804b0aee))) (w 0x26f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,1982578),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,1581239),(15,435608955238972840955574955966514650595338),(16,1012735900393173226457181380626),(17,117660630597718),(19,15238852613418789494818),(21,515043509127709532471063355532),(22,102816619585687),(23,123160269013145),(25,8781474434036232544391),(26,589330187723269991831885373575),(27,1085491769372958889),(28,1103488573884522677),(30,1094484123408851079),(31,14362787926),(32,1425454),(33,1139544312495554741),(34,1072086299601892661888882589710),(36,596756016009306080159965905053),(37,1094497319427408040),(38,1004398935513636999),(40,8265145753304180457519),(43,119859250946183),(45,16174940333),(47,139104529817773),(48,40686628233238),(49,96723363809152957745594416),(52,1071953480082833547),(54,864759854039490589),(57,67706561197861988341252110),(58,139104530292962),(62,9298239982621621100591),(68,7932973750639742083210),(70,9298163418683137220747),(71,1085498366912643248),(75,9297861653862831333457),(77,122407096840666035289022479),(84,864759854039490618),(88,1135039612953567401),(89,91282681075957737871237134),(90,139104530194647),(94,131956428898385),(98,594278925787250414191338971150),(101,1288183428814151699),(103,1094410447203213357),(104,133605495619799),(105,4949509652880488941929103461458012),(106,819738705199775883),(107,9335079442970366541992),(108,623992510003897268201239355406),(109,4611978784842451206169),(113,8634076146022420242579),(116,14161469587),(117,7383589410300383460056998363914283),(118,563003285842878523),(120,117661100335270),(121,1071953480082858126),(122,8117409665079062012051),(124,1597552),(126,62126769496111),(132,539799892430775836179811745806),(135,16175079597),(137,747804641768571413518958575622),(141,122609976402073),(147,1657430773597085804),(148,703177749821813142582290751511),(152,8966176088345451774090),(153,16174940336),(154,35737819283503),(155,8966122040750132093108),(156,9003105611887295520943),(157,436899197472956445),(158,16175087782),(159,1139517369963749529),(165,133603213631511),(174,1504264402646474766),(183,3209990202045057146898),(185,3407841001077535926276414782881841),(186,414381199000289294),(187,4612194984015662899229),(188,1058473470210654343),(193,1058467422225785007),(194,54407565547911714012545164),(195,166029410197518),(201,72544183234974735615787022),(205,4611951758295139794958),(207,238050106269721),(213,68917073752787108832157841),(218,138552827887740),(220,80273610948643),(222,262473513392659557448776220682),(223,34458333872108710631170062),(224,23757471843),(225,8781677117460612219048),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(229,1657522582549143597),(233,14905419600110310195234),(234,8892357587952331268290),(235,873793445264703622),(236,873797843311214726),(242,71939498793112199188775054),(246,1324087979945549830),(247,579412160151469518054398591067),(248,8781474434036165386382),(250,8412557571358731853959),(252,1085485170961023128),(256,819750800968704134),(258,71939720181063231424790694),(259,64684689505835159558946870),(262,67103500542408130997485714),(263,2810224688359846585447569100558452162944573454),(269,62871485144761566481203340),(271,70427603630808318149271692),(272,981883686357368922),(276,17780452848009533727295386665674227718),(277,139100704661673),(281,1360149214235320362),(282,10994736874783114616842),(283,10994736881380184383498),(285,70730388533078430749868174),(289,73446855664506345747865614),(294,837765199746654346),(295,1053937981860438154),(296,981884784526180375),(297,1053944579064422538),(299,123616354638624696568184866),(301,12323433926726932578318),(302,117270416639030957860732957),(303,8892402600856377237646),(306,1630397080533745755),(308,5111746641951926682334774818512987),(312,130854166069263),(313,133605629862103),(316,130845172359183),(317,837769592356388891),(318,6491118823107996392179636321468456),(324,100067437764751),(327,72846193360510996046168224),(330,76170960693835115746967566),(333,950361788171845811),(335,11142914389993918423082),(345,133605831205079),(348,70730425570687808525041711),(354,100065222246415),(355,11806479192865622122519),(358,1139531664554606765),(361,10588723865274370416666),(367,11585118260682304167978),(368,563008783400542222),(369,111225787599529898595065903),(370,1657386792527667271),(371,10552375365464662663215),(375,1099011914909606109),(381,8855301925677031571482),(383,1089971177462849682),(384,1089973376486105234),(386,4868332967907320758478732479823894),(387,12953444497),(390,562982392370012182),(391,8855279414832968810608),(392,13577366650333239771233),(396,100617394946216),(398,133056477839526),(399,8670974137219241312424),(400,15168102569),(404,73450914515725941269176458),(406,5111768931522906463735586698829838),(407,100616455241779),(417,1058470172212961421),(418,4496506894),(420,1360122824748253201),(435,2028404386283927211470834052063238),(440,8670987650769452613770),(443,4868367622369997219398796692471947),(444,589318098501998861084173492375),(445,2515266397298923014271456770277404),(446,216198623455789070),(448,1288149352678916110),(449,16980533483),(467,157233853972505),(471,14499591248083033849922),(477,15101141145),(479,71032767692543465094471831),(480,106114483200145),(483,999917328870326407),(485,1094498968694907027),(486,1468220762355195910),(491,72543813750604074475446314),(493,100617193595030),(495,3874140545991747928098),(496,7464206541236678970823413623783458),(498,9335147001365508317378),(499,481935193276629006),(502,9298253519816232632522),(504,139101979648157),(505,1080969473349263407),(506,1017936122473537670),(507,1000285777286411091199117246489),(509,7017998479299053705291418459914246),(510,12550856870),(512,5111768931523127941761365026144270),(514,12175328519691929477130),(517,4929204955519283027447686623928334),(519,119860459298954),(520,128656552321162),(521,128657491845258),(523,76472970819354333076275345),(531,4612095881731566403598),(551,193521630584905),(552,8966135553199758074039),(554,130869909619371662828232738),(556,1094477526070509718),(557,73451025056554050428428352),(559,532372856547274895651708911754),(560,37783175050993310567456782),(562,131956429430928),(563,95662478245914),(565,292766414593564686),(566,1067475172176052429),(569,10552546536331604877359),(571,4169256927622641008654),(573,8338892193903838355629),(578,8966135553199758000274),(579,1982551),(580,37783101309056311880015901),(583,8892375601248845799566),(585,128657491845263),(586,73449143448125039587704966),(587,1094477526070386822),(590,133603213631635),(591,106114214764689),(592,98968060395688),(596,1089973926376087722),(601,102816619528342),(604,50180385222982426264936842372453842978),(609,72846193360509896198996128),(611,1026938926232256665),(612,8412728729038447370434),(615,1071957328440713386),(618,596756016009306079610210091161),(626,73148867591322213893497014),(628,76473524271219989225734338),(630,9866182799),(631,12765583798203610259485),(633,70730425570638329293258766),(634,8412728729586524987537),(636,1135035763588563019),(637,117660630016064),(640,1080962878159519856),(641,1878069771875614780),(658,123314123386407213708361757),(661,2028478672963555933725056765018140),(663,183623811121199),(667,1026919682631098536),(671,9335079445721964413122),(672,124258304254087),(674,1026944424931246237),(676,62128916914198),(678,827020117424760866123944001550),(679,19261169761),(680,1135030266232520860),(681,193521630584849),(688,1080983763846643793),(695,102816082534539),(698,157236001628185),(700,873798942822842502),(702,16242262243),(703,1085481871218172073),(704,139103322087597),(709,1292601816894627888),(710,130304208887976),(713,8892402629996925550791),(716,13577943169915186716752),(719,73450434882363977245188246),(722,216198623455821838),(723,139104530342057),(729,197919140020264),(731,132504641470609),(735,76473450425678205386334362),(736,1004423125709242521),(737,1099011915513610422),(744,102816619585708),(746,1071953480082743435),(750,8892402627796626956433),(755,1058470171944280203),(758,277331515939561726010775109666),(759,62128917102606),(762,132506923172013),(765,1058458625931436205),(768,8892357580805304238225),(769,1139531665427153069),(770,1094495670428688586),(771,1135039063399415980),(772,133606435258534),(773,9298244509317973385424),(774,623994324130717167960246534278),(775,1950159247186976782),(777,990912328974688403),(782,96768768483463),(784,130857454813398),(787,8228121655819296432294),(788,16980517057),(791,76171219038350535755956365),(795,819735405792378995),(797,1139540462124204226),(801,1139544862318485732),(802,1094498968963309715),(807,1094503916228755635),(812,1071984269831356625),(822,1139544312226996437),(824,114861530536291476970504284),(825,133606435184855),(826,11806479219254303776797),(827,76473598022154291630325941),(828,8966117539351071154311),(832,213862662717494),(836,9298244509317838848174),(843,1013427576184889513),(847,176483293945915),(850,14351864145614343323654),(852,14499438098204019736582),(853,222849156487367541195838472207),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,3449143),(859,132507124908246),(861,3547451),(862,133604757168309),(863,623994324130717185557466407123),(865,2957581),(866,1630359),(867,3547409),(868,292759817121087505),(869,9298253520365921108113),(870,3449113),(871,3547417),(872,211692274780913678),(873,1360149213027319825),(874,3318043),(875,15101288623),(876,3416349),(878,3547421),(879,3121439),(883,986391134678147211),(884,3547423),(885,14647165183078376472610),(886,9335147004114891342018),(887,215511930159158),(888,12765709902292852555850),(889,224308023181366),(890,1004405532986228875),(891,3186983),(893,508960089173049358),(894,3350823),(895,3219755),(896,981868287690989591),(899,8080547703228344787078),(901,3481903),(903,810742502202212376),(904,10588840973709095419918),(905,1504298494219067472),(907,563003283695091741),(908,157786428899408),(909,11806790006114720686140),(911,132506319249577),(912,3383611),(913,15975704609030874193934),(916,911224823001645758591151767566),(917,37783101309056310873382959),(918,80273610948675),(923,3547457),(924,3187043),(926,3219811),(927,12282175623),(928,8781492448434943303819),(931,3318087),(933,80273610948709),(935,37783101309053013345042446),(937,3481935),(938,3514703),(940,10552591572328549670959),(941,2892119),(944,1562817794536857656),(945,2842911),(949,127558516924591),(953,131955757547575),(955,12282355761),(956,1080944184179867760),(958,702641815480746012),(959,1053922586415644778),(962,8892199938323725557814),(966,8966189605741135184006),(967,3416427),(972,16309354677),(975,9335079443522806939842),(976,3948017612972844777486),(980,35365286459720864111280180),(981,122408351372412926619615298),(983,37783175023954118536544270),(986,37783211994004011390222362),(987,1026919683100868776),(989,1441187618846343197),(991,13356005721448725102683),(999,1288149352678916118),(1000,1053945129088696492),(1014,102816619511955),(1018,247613398103517356855681761295),(1019,138554640253129),(1035,1053964373293752467),(1036,9003105606939157643476),(1052,21542740048),(1054,819735405792378934),(1058,864771402066083904),(1061,873798940607520785),(1062,4169450593402942357552),(1064,14315123807345938333762),(1068,1008886590141939808),(1073,133605831188693),(1074,64986847178252377344000064),(1075,43985431379982),(1077,1135006073687965820),(1079,24763965520),(1082,71939757254709658328088714),(1086,62129655578721),(1087,9335079442972044492994),(1089,133606435012781),(1091,508966138030718993),(1096,139104328958133),(1103,1071980969417171119),(1115,8966176089445299085487),(1125,1360182748199043086),(1134,40686628061198),(1140,76473487328189497193595053),(1146,111225787599529899735916561),(1156,1974467),(1159,9335061427474761425052),(1162,7084247865269100265536),(1166,1080980472493310064),(1167,22481649681),(1168,1071984269831356616),(1172,5132014197485287293072140512313358),(1174,1080966727188471920),(1176,409872651033993230),(1178,1094503917638303944),(1179,1504264404458881094),(1180,125359158337730),(1181,71939720181062681064718351),(1182,3383583),(1183,2629919),(1185,157236270161942),(1186,157784281120816),(1187,1008908577555570715),(1188,133606435258566),(1189,3383599),(1191,508963939007455249),(1192,133603213631663),(1194,125358554357963),(1195,1058448728514502791),(1196,1058448728514674830),(1197,133603213631627),(1198,100617059221639),(1199,100617059246215),(1201,1441214007528063023),(1202,8855419025868775497821),(1204,8855301932278463569979),(1205,12282380311),(1207,157236270161934),(1208,1080956830509563958),(1209,11142315338119512449038),(1210,8965991420966902775942),(1212,14020088509750865256508),(1213,109962371203209),(1215,11585037196439035723823),(1218,37781330209935160945033242),(1219,8154325639884241059904),(1221,8228121655819296432297),(1222,139104530088114),(1223,292766964349321230),(1224,594245071879327059109264850984),(1225,963850593868234838),(1226,8891893646813913686076),(1227,3514721),(1228,2892097),(1229,176478126571600),(1230,132504104542368),(1231,2951812344557387202574),(1232,707150362641645626),(1233,3383643),(1234,1139532216189599901),(1236,3416379),(1237,2580767),(1238,37783101309053563839152154),(1239,1134987379708313724),(1241,436899745752383536),(1243,4169256925423617753102),(1245,107214867234971),(1246,122060556427459),(1247,1400688207951519800),(1249,16980418780),(1252,117660630564928),(1253,3547439),(1254,1945617168411000880),(1255,100617260753046),(1256,626466576841461225469628711106),(1257,3416445),(1258,3514655),(1262,8375632554165831827623),(1264,193528878342224),(1265,1094507215568920742),(1266,122060220686486),(1267,1062978718233223343),(1268,133055269830720),(1269,123157516910679),(1270,16174817455),(1271,139104530219186),(1272,133606502391978),(1273,2398346971951317434382),(1275,3383631),(1276,53331683262478),(1277,194069171585038),(1278,3416411),(1280,138554102481008),(1281,2744607),(1282,157236270063645),(1284,127556637876399),(1285,1103507265045233832),(1286,1134992872366907451),(1287,16309428405),(1288,76171182144862937690120394),(1289,15973507238),(1290,292764765326065678),(1292,8744752048584893407279),(1293,1008926173768187931),(1294,13288988841),(1295,8781492448984833335435),(1298,229),(1299,8855405529915917942896),(1301,3481969),(1302,1135030266030686301),(1303,3383659),(1305,1441187618644942865),(1308,102816619380883),(1309,1135037413930401964),(1310,53332488175633),(1311,1094477526070542490),(1312,131955757572208),(1313,2170465435547780508135207559380998),(1314,11142315338119445266446),(1315,2398346971951317467150),(1317,2398346977998698528794),(1318,1071985919098314891),(1319,981886983817609243),(1323,109412398870107955571154991),(1325,16980344941),(1326,122060489121946),(1327,55312525693450841385033775),(1328,8966176091093962686658),(1329,10552240255272455888924),(1330,1080959577744744497),(1332,14020088508102268911676),(1333,1094495120404332698),(1334,13577366650333239574576),(1335,8412728729038447247554),(1336,7084252354570109820987),(1337,999917328870465671),(1338,68916963067816319242567830),(1339,8855301946026721869968),(1340,125359426732226),(1341,7084387452663326171179),(1345,14362927238),(1347,133603213631638),(1348,1974494),(1349,8966135555399117086874),(1351,999917328870744214),(1353,39880531707901317343886694588099149838),(1354,19261038684),(1355,53332421091350),(1356,37782879731927154038095886),(1357,999919527894032538),(1358,133603213631642),(1359,1094498968359362743),(1361,216198623455789073),(1363,8302034753246612430993),(1364,157236270161967),(1365,134156727967954),(1366,1292566082363932698),(1367,3210003717241516040217),(1368,8634076146574324023500),(1369,1441220604597829661),(1370,184174707966032),(1371,436899746759131150),(1372,139104530219218),(1373,13356005721448725102666),(1375,1080983769819512859),(1377,68916963058801972490772634),(1378,1558304301117038621),(1380,134702725243050),(1381,19261038672),(1382,53331682869262),(1383,6509772817),(1384,157234122432534),(1385,68916704768357243251392650),(1386,12765709902292852490266),(1389,13577312604388260847663),(1390,193521630584924),(1391,53331683262534),(1392,1657386792527601681),(1393,53331682869270),(1394,1657386792527921249),(1395,1504255606821888014),(1397,133605831123154),(1398,19194372110),(1400,16175169744),(1401,8043483056850581823504),(1402,193528073035868),(1403,1589839395724034140),(1404,123616834470152191827386402),(1405,190771777732688),(1406,23689642006),(1407,563003284097794077),(1409,508963939007823920),(1410,157236001693710),(1411,508966138500882524),(1412,282280554205729115229634494482),(1413,16980533468),(1414,1711436585126142012),(1415,157236001693722),(1416,16175161566),(1418,1925342),(1419,139104530301148),(1421,1071953479747092526),(1422,508960088569380911),(1424,133605830877365),(1425,1094503917034250410),(1426,11585037213481465954351),(1428,1058469622188753101),(1430,133604757135541),(1433,53331683229710),(1434,8191340772507713495179),(1435,9335151502766246674588),(1437,19193348113),(1439,16376553667),(1440,12282380423),(1442,123623216985055448723996682),(1443,123617277192009961460531234),(1444,199027308986435),(1445,2028456387322249135360833805762570),(1446,37783101295536166142435376),(1447,1558314197728321565),(1448,12953297041),(1450,1914091971287580689),(1452,125359158288584),(1453,12282151047),(1454,436899746356256785),(1455,8966117539350199099539),(1457,175933739245628),(1458,52174511276858908223245567086349860904),(1460,134702725242923),(1461,76473192157756421884493998),(1464,1288079527045734425),(1465,134155653800114),(1466,15791237168294584082458),(1468,76171219038350535755956427),(1469,6751918194281941524528),(1470,436899197137412125),(1471,9335147008512400982216),(1472,124259243778183),(1473,8966117539901095518355),(1474,8377184878184582828580199610146858),(1475,133055538421906),(1476,4169432579004432842800),(1477,1558314196654506013),(1479,66498742309027761852973196),(1481,601707171482019217629267410998),(1482,508960090381041686),(1486,508963939007725616),(1488,14020088509751939129436),(1489,1085498367248244934),(1490,132506319511753),(1491,9335156000865027162198),(1492,130857052070089),(1493,1085498367919333575),(1494,9335137991417474162843),(1495,1071980970558021767),(1496,8892402627796627103889),(1497,133606502392010),(1498,986403777450582091),(1499,106114684526737),(1500,1085496717980950733),(1501,8855491120847081283680),(1502,194069909692463),(1504,999917328870596743),(1505,1288077326143430681),(1506,563013731606036540),(1507,16980345013),(1509,8670960626972128403595),(1511,130857051955366),(1512,29059375130),(1513,3579082717203458818077),(1514,436899746758737942),(1515,139104396075209),(1520,601707776203323071161389383848),(1521,6369280803736230665563365718851643),(1522,9298240006265349996719),(1523,129205167038618),(1524,1914091971019284497),(1525,4169446099150976016410),(1526,8117526775161846710412),(1527,133603213631654),(1528,1292591923034980366),(1529,999919526887243932),(1530,8412710713539151020189),(1531,16980533480),(1533,4169450593403546238990),(1535,8781695138456325701800),(1536,1139544862318362829),(1538,132503433552038),(1539,1089973926376145066),(1540,4169401060403439853593),(1541,125358755643586),(1543,125358017364121),(1544,139104395854029),(1545,481935743770640398),(1546,139103993299117),(1547,1441220604597854264),(1548,1558304301452582941),(1549,1441220604597854256),(1550,23623245921),(1551,16980443317),(1552,139102986543277),(1553,102816619602074),(1555,76472970819354882764980384),(1556,139104530170037),(1558,4888650044064862661540323073261762),(1559,4612194984013112664081),(1561,138554707345588),(1562,1657386792259428400),(1563,1085496717913800790),(1564,1818670),(1565,76473450448206100000424093),(1566,7158178974346683564166),(1567,7158178974346951868550),(1568,28991823952),(1569,563003284097728541),(1570,106114617417873),(1572,86447051503473951885164656),(1574,1558304301117038618),(1575,37783101309046965024546833),(1576,1089973376687399081),(1577,1441220604597829685),(1578,14020966716625669070901),(1579,117269494144196338226946082),(1581,14942272563556993163270),(1582,8412728729037172129949),(1583,1441187618846318617),(1584,122105197422654854925770786),(1585,819754099772031030),(1586,9298239962829606887517),(1587,120409073991837),(1588,16309305557),(1590,1085463728873414798),(1591,129205167055002),(1592,16309379285),(1595,119861130453138),(1596,71939720181062681064751242),(1597,999920078253801619),(1598,8892402596457726746766),(1599,23624130657),(1600,1630361895557619754),(1601,1589821252104241226),(1602,436899747497394250),(1603,133603213615274),(1604,1026919682966642856),(1605,12282364079),(1607,8929251052458102587560),(1608,133605830910133),(1609,968374537145409671),(1611,157236269916174),(1613,125359426732233),(1614,1360178899908419598),(1615,157234122432526),(1616,8966144560948835467414),(1617,873796744135131270),(1618,8966135548799832473746),(1619,1094498968963571890),(1620,1094498968963571893),(1622,73450582456316567458594962),(1623,12282355862),(1624,8781523983528879317165),(1625,71938244391981243870298246),(1626,10552240255272455733265),(1627,8781668101465398689926),(1628,1441187618846277661),(1630,130855374209190),(1632,1135026965348057115),(1637,292764215570276366),(1641,119861130215514),(1642,1071985919098724522),(1643,19193315345),(1646,62128917135374),(1647,1080966175620202523),(1649,193522435891229),(1651,8264961062283716132918),(1654,72846193157825370428661928),(1655,563008783803703313),(1660,8892357563211104788625),(1661,1058470170803527855),(1662,8781523980229606236333),(1663,864790096045736000),(1664,824256600088977543),(1667,1071980970490773638),(1668,1094505567106941094),(1670,995415378779332754),(1671,8634076146023963771018),(1672,71937949244090909535092874),(1673,1076488418476318903),(1674,123159598211216),(1675,596759038582136557562832109744),(1676,16174882992),(1677,1414199006430904349),(1678,589330793994077818007768629386),(1679,1504261105521393734),(1680,1504261105521393678),(1682,23623114769),(1683,8670987648018593210506),(1684,129208187142310),(1686,16980533484),(1687,1139544862251368620),(1689,1013432525933666450),(1691,508945244759498769),(1693,8670969634721742692491),(1695,4169446099150908645405),(1696,139104396075228),(1697,16175169712),(1699,16980476085),(1700,132505111232681),(1701,122609976402086),(1703,8191345281055680061597),(1705,13355929156955920621615),(1706,15168037033),(1707,8412701704141543784598),(1708,8043744303020015943879),(1709,1135039612953428137),(1710,28991823964),(1711,981896331680506002),(1716,100617059385486),(1722,4206339583997645340719),(1723,1022435325195247754),(1724,1818799),(1725,1080963972637270070),(1726,53332153073678),(1727,157233317101590),(1728,7121262966551994310710),(1729,68917073739262014017216666),(1730,19193520150),(1732,8265105230254524530832),(1733,123159665287320),(1734,128657223237738),(1735,8781713157805590659276),(1737,1115127105272613118710286232465629873531076614),(1738,481938492549734414),(1739,1360184397399375886),(1740,1134986279256858705),(1741,702640713217220636),(1742,8781442908838572515472),(1744,25841342136342),(1745,130857656164570),(1746,85218661367830),(1747,132507124932784),(1748,12282093703),(1749,4612194984015663169596),(1750,118210050842771),(1753,136125575894832257351907518491613175422997),(1754,1103480874954039442),(1758,127555631227030),(1759,133602945179814),(1760,12282380463),(1761,133602945179823),(1764,70730536269184798213693594),(1766,8560253130484934369414),(1768,1013430877135913114),(1771,102816283811987),(1772,118209782366361),(1773,139104395952301),(1774,133603213631657),(1778,124806650757288),(1779,8412557571359201657000),(1780,1026919682631073959),(1782,12282150958),(1783,12281298967),(1784,12953444521),(1787,123615100178949695544115210),(1788,8191345281055143190685),(1789,62128917135407),(1792,129758144315562),(1794,133603213631658),(1795,133603213631623),(1797,8412557569709195894923),(1798,28790628449),(1804,76171182144862937689759914),(1807,8744756611016581292186),(1808,12322934006826255736902),(1809,16175055023),(1810,16913416361),(1811,118209782268039),(1813,589325654546643882297691291803),(1814,193522435891291),(1815,1004423126850265222),(1817,1094495120404078731),(1818,157236001824782),(1819,100617059377302),(1821,157234122579997),(1823,8781708649256550097035),(1824,119857236893723),(1826,1008926170479853643),(1827,8412557571358463312011),(1828,1085491767225467048),(1829,1071952929722081323),(1831,117659959230487),(1832,8633913996085943459883),(1833,123157517066336),(1834,1008905284121591904),(1836,963872585039691799),(1837,100953939833753197487767566),(1838,3357573160184586780686),(1842,14698602671),(1843,508960090381213718),(1844,183623408468015),(1845,436899747497435195),(1846,1441214007528095791),(1848,12765709907790813421594),(1849,197919140020263),(1851,26391433494550),(1852,7158178974345274146950),(1854,106114617442449),(1860,837770148085809267),(1861,292766964282212369),(1862,12953264273),(1863,8966176091093828468930),(1864,123315045737123898500644930),(1866,8892353066758370107560),(1870,121510666264714),(1873,7896048723000072126550),(1876,8966117539901095764115),(1879,1837515931799576582),(1880,212947450041573385342862573574),(1881,11584848044703789326362),(1882,133605830647955),(1883,157788307988571),(1884,14351864159359312551942),(1885,1999089),(1886,563012083009781857),(1887,1013430326238879898),(1891,76171219038350535755694251),(1892,76473561169208987493032109),(1893,4612122917624391098390),(1894,436899197002948622),(1895,15101075613),(1897,73450656243292862095245459),(1900,589330187723269991831885389990),(1902,76472786324873304572575912),(1904,508942496047513617),(1905,8634076146574324023435),(1906,9335147005763823296690),(1907,292766964819116057),(1908,139104396075184),(1909,1414163272303001629),(1910,5111761502069355881076333819035788),(1911,11584821020907001929754),(1913,13577312604388730609711),(1915,8191345281055680200843),(1916,1139544311689920669),(1917,1071984269630038182),(1918,2654107219811121707669984299500325437902733454),(1920,8781695136809272877225),(1921,8855491099955487432747),(1922,1004423127588364466),(1923,100065759387672),(1924,1139532216458035353),(1925,1099001469213524120),(1927,128105319366710),(1929,102816216883354),(1931,1085498366040023185),(1932,8781492448434943303822),(1933,102266795909178),(1934,999917328870203415),(1935,292766964282376209),(1937,8966171584196203208917),(1939,53332488175630),(1940,9298140877039728304144),(1941,13691797657),(1942,114852565058373786924490781),(1943,6369256027706776000641441565368346),(1947,1080969470195408960),(1948,3772978839979452278384916831936566),(1949,9298239962829606625341),(1952,133603750527158),(1953,954879131560116373),(1956,76171181910632318706130958),(1957,1425423),(1958,1558296054712647739),(1959,15973810371),(1961,1139532215182966941),(1965,1022419930287661190),(1967,96723363809133160428929071),(1970,1094492919501873287),(1971,8965991420967171367046),(1973,100954161428872561898864654),(1974,157233854144537),(1976,10552618574138192035887),(1977,9298240005718076661856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576232 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c44d8d751111 0x1a842de8efa82ff 0x27c549428b8096 0x85410b80fd1e06) (w 0x4dc0bf804b0516 0x85e31c855b0ce6 0x1ff408283ff0df5 0x231c04f828b9192)) (q (w 0xae40bf82171182 0x19cc2bb855b0c72 0x85e2ac81370566 0x104146c4b51439) (w 0xba10bc04b042e 0x12c2ac8217051a 0xa46146804a842f 0x241c7b88a031ed5))) (q (q (w 0xa2c46342b98bde 0x1d5a145c88b1182 0x20ec44b8e5b008a 0x112415280fd1126) (w 0x156c2ac80c50516 0xcac16e87d085ab 0x1e3c35a8c8104ee 0x332c19e86e10dc6)) (q (w 0x203c44e8f71020a 0xa2c16a8907124e 0x15dc2ad82b9072a 0xacc339804b03b6) (w 0xbc02080c5042e 0x27c2ac81370522 0x356a062c2910082 0x4de2dc86a11e02)))) (q (q (q (w 0x4dc02585a70189 0x3160258673018a 0x76c35089dd1db1 0x16ac10a838a826f) (w 0x12c35085bd096a 0x12bc32b404b818a 0x85e025866b018b 0xc1206dc0db1185)) (q (w 0x201c08285af0b6a 0xc3441481a3112a 0x36c1c5838d052e 0x1a140ac8807020a) (w 0xbb4456889509a2 0x245c10b82dd05e2 0x156c47f866b016a 0x20d210bc04b0ab2))) (q (q (w 0x2b3c54b87ef0346 0x204c1c68cc1020a 0x228425784d10d7a 0x12c2ad80b51216) (w 0x19ac0254277842e 0x34c0d181ee8523 0xe3435e85171556 0x85c13b8291095e)) (q (w 0x3af448241ef8096 0x7bc75d8aab120e 0xa4425787990b5e 0x12c2ad821704ee) (w 0x12bc55541ef89a2 0x19ac268821701a6 0x156c05a8a2d0096 0xdd445c40b58ab2))))) (q (q (q (q (w 0x16b2069ca0d103a 0x15ec55582778976 0x9dc32942918d42 0x3aec20042778d42) (w 0x9dc2bb820f0567 0xbc04f83150522 0xbc410b81ef04ea 0x1564139804b1852)) (q (w 0x3f419642778ab6 0x5fc51d86330516 0x6dc05b80830172 0x9340c4818d0262) (w 0x9dc100800900ae 0x18e413a809f005e 0x7742ac855b0d42 0x30a40f7821703be))) (q (q (w 0xc4c1788273016a 0x11a43d040b78096 0x42420585170ca6 0x83c06c84490aee) (w 0x366084890a8173 0x302a05cc0b90565 0xb0c05d8607085e 0x63c0c685d51abe)) (q (w 0x156c350826900f2 0x30a410b81e303be 0xc4c1788273016a 0x12c18a8b3f05e6) (w 0xcaa03cc0b70082 0x242c455833d137e 0x224c460880504a2 0x7640fe8c78816b)))) (q (q (q (w 0x2e404580b500f2 0x85c2ac855b0d42 0xbc416e82731852 0x10409c8b3f05e6) (w 0x12c18a81ef016e 0x1e449d40b589a2 0x15642ad86a10172 0xbc41398c29042e)) (q (w 0x10409c80b503ce 0x12c18a81ef016e 0x15845c4407989a2 0xcf413c89e3120e) (w 0x1a1440280d90b5e 0x1e444988c109a2 0x156c35080b503ce 0x9cc61481ef042e))) (q (q (w 0x31402582f1062a 0x2cb203cc04b0cd6 0x12e0258079095e 0x178203cc2bd19d9) (w 0x1a6a05ac5db0b1a 0x2e629c80b78bee 0x2ee24c89391859 0x8e011801b007d)) (q (w 0x194a062c2a50081 0x112445a40d98d7e 0x4c615e857e8213 0x4e63358b210b85) (w 0x9241bb417f816a 0x159c2218e9083b3 0x98435641ef8ac6 0xe14105869118aa)))))) (q (q (q (q (q (w 0x5946c141fd870e 0x16d430880ba841f 0x85e3b18b708177 0x3a72134c487007d) (w 0x3904527427380d6 0x325c531882484ef 0x19ec0114279813e 0x15a458584868517)) (q (w 0x2c6a148c5590046 0xace350808b013e 0x224a15cc3610e35 0x14dc1aa427b84f6) (w 0x2fda06bc9c301ae 0x270c3338b3f0dda 0x7dc1fe42d58ad2 0x1564243803f05af))) (q (q (w 0x35c26982d50522 0x35e1488569178e 0x35c16682f711d1 0x1392166c5690522) (w 0x30546ed85811616 0xa4406b85690d36 0xb5464d82cc85ab 0x15a44e180d70b02)) (q (w 0x121c4688a7881af 0x7862c081e10996 0x5b2132c26506b1 0x9ac34d85470a62) (w 0x38144ad8a9d093a 0xff401141e183c2 0x29ac06842cd890e 0xb660258a8885ab)))) (q (q (q (w 0xd843f78ef90f99 0x1f643ee87e706c6 0x2a43ef42f38036 0x5947b387e11eca) (w 0x34b43f783750f9a 0x377454e8e050b1a 0x1f643ee82f30fae 0x109409942f38036)) (q (w 0x11ac45642fd9a86 0x3ad2182c8291186 0x266438d430d8af6 0xcae02586a2862b) (w 0x3422058c0b11d29 0x156c33c432d8c2a 0xd9626d8a6e86a7 0x4f46a182151c91))) (q (q (w 0x303c53c8f0a86ef 0x11c4758438f8cce 0x13ac012805508de 0x268c6908433189a) (w 0x3a3a012c3ff13ee 0x564278405598e2 0xa8c0488044876b 0xf261528b9c8123)) (q (w 0x29da200c67f1035 0xb6401f440b83ba 0xc6c33e80070cfe 0xcae195800685b3) (w 0xa9c3128e730501 0x10ce0258d78884b 0x18446d382fd1815 0x379409e44539212))))) (q (q (q (q (w 0xd8c16944639bd2 0xc9c191898485a7 0xc9e1b182d31286 0x2112237c10515c5) (w 0x26bc3bc877f0e56 0x10ce219800688e3 0x120633f803f0cfa 0x1212243c619113d)) (q (w 0x317c1b3448b85da 0x185c70c8be486cf 0x155c0174499848e 0x128e5538a78893b) (w 0x155c1dd8a6f09a9 0x23e14b808e8777 0x14241fc8511156d 0x278428244af8a1e))) (q (q (w 0x219c49e83f90ede 0x12be2578141032e 0x3b1a25dc2471591 0x85469444bf8b6a) (w 0x196409944d5843a 0x18746e644db8b6a 0x13ae0fd83fc89cb 0x292278c0671229)) (q (w 0x6c4f440a5856a 0x33fc13789f08a0b 0xbb4645821d1912 0x7ec00d88c50c12) (w 0x30140ec426f9b82 0x1edc19a8da91946 0x18640fd88c5117a 0xc0228dc01b1b82)))) (q (q (q (w 0x146c0ef82b509da 0x9bc6288dc11ad2 0x219419a430189d6 0xc041248c8905d6) (w 0x7ec00d88c518a2 0x322c1378dc109d6 0x6c438826f0a0a 0x15f4362848684df)) (q (w 0xcd400d887104de 0xbae00d887103f6 0x370464582ed00f1 0xbac43888c500f3) (w 0x247c38943018036 0x3fc18088c9089a 0x1f646458287195e 0x35e2143c01b10e2))) (q (q (w 0x3afc46042918522 0x66c5fd881f08b6 0x186414888cd0bca 0x66e45188c9118e) (w 0x335c49e876f0aa5 0xa1c67f819b1186 0xbb407f84f100d6 0x36a42bc884b05ba)) (q (w 0x11346e08caf17de 0x22f427683011192 0xbac137887103f6 0x28220cdc01b0fb2) (w 0xb6c1ed821d0d8a 0x66c1498d6904ce 0x6c438861903f6 0xaf45078cfe84df))))))) (q (q (q (q (q (q (w 0x35a4149826704de 0x21c430c81fb0336 0x1f620cdc01b05d6 0x66e00d819b0126) (w 0xad415d8dc319fd 0x66c175801b10e2 0x66e00d88711916 0x3702137c6150f19)) (q (w 0x2ee4530428785ba 0xcb400342918af6 0x144c28a885085b7 0x1d603a800685d7) (w 0x1a180c53b1815 0xe7c67d432d994e 0x6c134445b8746 0x9a402f838a84d3))) (q (q (w 0x199c1c18d2e80bf 0x17e134862900be 0x19fc6c6822d1111 0x163c5054269807e) (w 0xe462b6839089db 0x16d434487990af9 0x196c00344f18036 0x145606b86a28a0b)) (q (w 0x128a28dc2a71545 0x35c0d78c27082e 0x105e4c68006835f 0x2c5a2a9c55b1621) (w 0x12d426a457381a2 0x8c420185ce89ab 0x100e33f803e8463 0x35c460806d1199)))) (q (q (q (w 0x15fe02588bf0aae 0x2724028c0510335 0x12c40f857f0b03 0x10412f87de8aff) (w 0x22c04f809311f2 0xfc47b8c13135a 0x52403683750a3a 0xa4c6df8c8884bf)) (q (w 0x10434b81fb1ad2 0x12c350808b013e 0x16243888c968b13 0x24940da84f911fa) (w 0x12c350814904be 0x7e212fc0d70aae 0x1c6c14b819309ba 0x6620c9c375070e))) (q (q (w 0x1cbc49e83810296 0x235448585890326 0x15fc12f890319a6 0x52e025855701ae) (w 0x162449884a711b9 0x2a41ff881b1c82 0x209c41a882f0cfe 0x12c0a5882d104a)) (q (w 0x65a0a5c0d70aae 0x1b441841938b12 0x39b426d807d120e 0xe1c14b8c8b0082) (w 0x368c0c9893d0e5e 0x15fc06980230d42 0x15ec228827701ae 0x1f62ab804b0296))))) (q (q (q (q (w 0x6d4669806d1035 0x35c03e803f0cfe 0x792036c04b0aae 0x1f635082bb056a) (w 0x2fc20a5c6a1099d 0x70a0c9ccd70126 0xfa0e1c5590d42 0x97e00d81e58cf6)) (q (w 0xd32136c26d171d 0xd3a1c0c15906c6 0x1c6466b44cf86c6 0x27c400344db8896) (w 0x4e62bd81388b1f 0x1a23ec47d000d 0xbc400342ed85da 0x169e335800685e3))) (q (q (w 0x1a2d8c66f000d 0x194c00345b98caa 0x174e32b80068b97 0x1a2bdc57b000d) (w 0x18e42be45d592ea 0x176632880068afb 0xbfa2f0c64b000d 0x199c00342ff8c72)) (q (w 0x11e623c80068bd3 0x1a241c483000d 0x19a400342f785ee 0xbe617c80068c5b) (w 0x1a318ca6b000d 0x2a2c0034635953e 0x192e58b80068c83 0x1a22cc459000d)))) (q (q (q (w 0x2524003464d965a 0x194e43180068ca3 0x1a32ac66d000d 0xf9400346579766) (w 0x19665f1800687cb 0x1a32dc819000d 0x31a4003466596be 0x19a663880068ccf)) (q (w 0x1a335cb83000d 0x32a4003466d995a 0x170e2e180068cdf 0x1a1f6c3ed000d) (w 0x2e4c00346739922 0x1a4e4f780068cf3 0x1a34bc935000d 0x3814003469d9c0e))) (q (q (w 0x1ad65f780068d4f 0x1a35ccddd000d 0x18e471246bf9a5a 0x1b6e5fb80068d83) (w 0x1a35ec6bd000d 0x38cc00346fb994a 0x13a627480068e0b 0x1a384cca1000d)) (q (w 0x3be400347119616 0x1c5659080068e27 0x1a242c485000d 0x3aa400343838706) (w 0x1c9677280068e3b 0x1a395c639191d 0x10c003473b9106 0x1d0e55580068087)))))) (q (q (q (q (q (w 0x1a322c645000d 0x3ad4003475d9da6 0x34606880068ebf 0x1a3b1cf65000d) (w 0x181400347679e46 0x1db64ad80068c0b 0x1a3bfcf67000d 0x193c00347879e82)) (q (w 0xc7631c831c8c9f 0x31423c6ca3f000d 0x18e460347918c72 0x1e865f080068f3b) (w 0x1a3d1cab9000d 0x2dfc00347a7967e 0x1ec645b80068f5b 0x1a3d9c951000d))) (q (q (w 0x1e6400346098c12 0x1ede59180068f33 0x1a3dcca0f000d 0xbbc00346cb8d96) (w 0x1f0631c8c3285df 0x1a376c6ed000d 0x2a1c0034495892a 0x125e24b80068f87)) (q (w 0x2e1a067c0cf000d 0x167c00347c98c72 0xf601e80068b3f 0x1a254c6390951) (w 0x18e416647d395d6 0xca61948006859b 0x1a16ac2d5000d 0xbcc00346399852)))) (q (q (q (w 0x12e025800685e7 0x1a1e5c3cb000d 0x90c00340d981b2 0x5fe0bf80068487) (w 0x1a1c7c38f000d 0x122c00347df990e 0xc3618680068917 0x1a02ac055000d)) (q (w 0xd4c003445188a2 0x1e603c800686a7 0x1a137c26f000d 0x15cc00342918522) (w 0x15fe2bf80068ae7 0x1a2c4c589000d 0x4e4003406d80da 0x4e61b281aa800f))) (q (q (w 0x347a0d5c9691169 0x2c1c4fb802507ba 0x22842b285e50ede 0x2254449889d1136) (w 0x9633e888d1076 0x341a1b2c47d1a1d 0x19da124c2490afa 0x78c34d86990bfa)) (q (w 0x19de3de868c83c7 0x188a34ccce71e1d 0x112456f43e187c2 0x226c710889c8f7b) (w 0x2e84093888a8fcb 0x2c5444d85e51e5a 0x22842ad8af1113a 0x302c21489390aa2))))) (q (q (q (q (w 0x1dd45158899111e 0x206c2b1877113a6 0x154626588950a22 0x1dbc4d18ac51135) (w 0x13541c547e78ac6 0x80c13e888b0d46 0x3804020872b0446 0x1f9c0c185fb0c2a)) (q (w 0x351c4498af1113a 0x1cdc4e585510a72 0x107444a85630ef6 0x144460584cb0852) (w 0x206c44c888f1272 0x318c11c84a88307 0x2f1c35184b5143a 0x184c449427d8c32))) (q (q (w 0x287c30e8b8b107a 0x1dbc3ea863d1346 0x338c14b82b1178a 0x22841ba8c430a4e) (w 0x60c40d861904fa 0x26521c5c4cb112a 0x2282254c3750a4e 0xe2c44e84a904fa)) (q (w 0x132c44a81831036 0x37c42c6879c8717 0x6c226ac69b178e 0xe2c445838d060e) (w 0x2daa0d8c4cb09a2 0x2c545e3861305fe 0x156c44c888f1816 0xc1e17e889c85ff)))) (q (q (q (w 0x146434d85f70fcd 0x6c40c182ff1126 0x225444c888f1816 0x1020c1c81b0996) (w 0x49c5d042ff940a 0x156c58a889b0bca 0x19d444582ff1126 0x2da434241278082)) (q (w 0xa5c04f878504fe 0x3c3c25482fd1116 0x302c0d88041113a 0x1dec4e58899111e) (w 0x22540c188a119c6 0x274c093881b0996 0x1dc439b86e91456 0x149c671877b0eea))) (q (q (w 0x132c44a81831142 0xdda093c1b11036 0x22842be81838bfa 0x6c458e889c8363) (w 0x49c444881b06c2 0x132c44a41b18082 0xc1a0d8c1b105ff 0x14444d98297054a)) (q (w 0x6c42658895016e 0x222440d83610082 0x224a0d8c8a1024e 0xc1e40d85191cca) (w 0xe140a3812915a1 0x1dec39b86e90dba 0x13443fc83070ac6 0x49c444881b06c2)))))))) (q (q (q (q (q (q (q (w 0x302a094c1b105fe 0x6f20d8c88f1132 0xa941558a69029a 0x1aec4e9834b069a) (w 0x1dc4330863f113a 0x2f1410584a90ef6 0x149c57f8c4319c6 0x222440d8361112e)) (q (w 0xbfc0d88129024e 0x28bc52d8d528253 0x50470f869a829b 0x1aec0a6864706a2) (w 0x394460e877b0ede 0x22643cf8d790082 0x156c44d8889111e 0x5340bb88a0829b))) (q (q (w 0x132c44a81271112 0x22644478c0b1036 0x1a220a6c89b099a 0x6c631482fd0582) (w 0x22740a68d3f1125 0x222444d857d0362 0x206c2658895024e 0x222c44c888f1816)) (q (w 0xfe470041298252 0xd44277814d8446 0x1dec3b786bb1346 0x2df428c86490ac6) (w 0x2e4449414f829e 0x49c44485f7029e 0x302c40d84cb112a 0x2e60948899111e)))) (q (q (q (w 0x2f1435d863f1a35 0xdac67185270ef6 0x222440d80b91142 0x7942658895024e) (w 0x49e26581e48173 0x37407d831306ad 0x124405c81650312 0x79418080b91a9e)) (q (w 0x134405c888f1132 0x307444e40fb83ca 0x53e26881e48253 0x1a6c5e3842d171d) (w 0x6c660584c50a96 0xfc05c888f1132 0x2e0441e42c18cf6 0x12ec0c7857d00fe))) (q (q (w 0x226a03fc0f5062e 0x227420588f517ca 0x244020807f1d76 0x223441d88970faa) (w 0x1fe1c6888b1142 0x5840ca8f1d1079 0x1fc041818b0282 0x1ba405c80f50f92)) (q (w 0x38b43ba8a2b0ef6 0x3ec44988a11816 0x22644478127112a 0x2143608c6280ff) (w 0x302c05c807f171e 0xb042628899111e 0xc7203fc67b007e 0xa5c3ea81e7043e))))) (q (q (q (q (w 0x9fc3698283078a 0x104111809f0a5e 0x112401289e71c02 0x107421580bb113a) (w 0x133403f89390852 0x1dbc4e589f71816 0x228428b8e2d0ef6 0x53c33d803f0582)) (q (w 0x223c44c80fb1126 0x15d2012c127112a 0xb742e9407f9596 0x2462bd82ee810b) (w 0x1e5439b8c1b0151 0x1c2bb889b0f7e 0x222c63187a1113a 0xafc15d82b50586))) (q (q (w 0x224c01f8899052e 0x18745418a1c8177 0x134c04180bb0056 0x226426e84d914f2) (w 0x15642b581a5111e 0x2ee06b88a10aae 0x352434b84931dd9 0xac10f80c303b6)) (q (w 0x136453c85690106 0x15ac06b81a509ba 0x226444785590aae 0x2a43ef8d808057) (w 0x1edc44d82691aea 0x29e4727837d0446 0x27c015829709ba 0x223c44c80bb10da)))) (q (q (q (w 0x155c4498559007e 0xfc33d80d71142 0x226444784f50ab2 0x2ee2a387108057) (w 0x10d429983f91ba1 0x5040ac89f71126 0xd8c60d8ee10e5e 0x228207ac2b1089a)) (q (w 0x1f5409380f50176 0x3b3c44540bb8056 0x227401582c50176 0x1ee463140bb9112) (w 0x43c2d58d17042a 0xf14787861109a6 0x3d630d888f1132 0xd8c17e872f16c5))) (q (q (w 0x1eb466b88a1127a 0x29e42698e4f18ba 0x223c44c84dd09b2 0x222c093802b0faa) (w 0x1e1207dc0bb1112 0x134c2da8d170f32 0x223c44c80fb0c22 0x130a05dc0bb024e)) (q (w 0x2ea024c5590092 0x16f40bf40bb8996 0xfe432886150af6 0x226c0ae8435078a) (w 0x113437281930ea6 0x132c7278cd70126 0x224c01587d5113a 0x2ec44c888f041e)))))) (q (q (q (q (q (w 0x2a207dc4dd024e 0xa3c06b88a1071a 0xfc1a3888f1132 0x83c44980490a8a) (w 0x3ec05d8899111e 0xdec05488928093 0xcfc1fc82591bf2 0x1b247348e8b0682)) (q (w 0x225c711886d1466 0x2ec1a381711076 0x1cbc3fc81a71116 0x335c3728753127a) (w 0x1240d08e4f0faa 0x49c26580f5007e 0x1242b685710056 0x10d4727891e81eb))) (q (q (w 0x37e46a783f908fa 0x49c38840fb8aae 0x58405488a082c3 0xd1c09380fb1126) (w 0x113416281a70176 0xac3ea80f5113a 0x1240d084cb007e 0x1262015c0490ae2)) (q (w 0xa9422a40498af6 0x3ee06b8d7881eb 0x32f20b0cbab1745 0x374282419387d2) (w 0x1d7c070870881bb 0x3020d3c66d065a 0x112c44e87d519f2 0x1e8a107c8990892)))) (q (q (q (w 0x2bf4671426988fa 0x206c0a082691142 0x130407f8d4f0a12 0x132c44a847d0096) (w 0x302a134c899034e 0x12c447828f9536 0x6ca15fc89908fa 0xb1405f80c11b02)) (q (w 0x3fc04584c10062 0x1dbc49e8195032e 0x108c21584d10ac6 0x5940b485550cf2) (w 0x11f402582bf0282 0x157c44c81a70cde 0x29d2060c6530a22 0x158c29c877b17a2))) (q (q (w 0x12c26588950182 0x504288889908fa 0x83c56f40c1857e 0x25541e188950842) (w 0xf4401886670996 0x5a41e2867906a6 0x1814284826907f2 0xcb433781a70182)) (q (w 0x11f40258899111e 0x22742938b948063 0xbfc3258af11142 0x106c1ea84c101fe) (w 0x14240a0860508da 0x11f40258d4f1036 0x83e2bd8ab08183 0x30423e804b0062))))) (q (q (q (q (w 0x11f402583c68183 0x11b4578812884d3 0x1dbc571843b041e 0x654015893d112a) (w 0x30413480ff041a 0x14240a080310016 0x21b2060c04b08fa 0x166c045809f18f2)) (q (w 0xf0c203859f11ba 0x174c1e283e90936 0x1c7406f80e50982 0x50403780c1107a) (w 0x223c302850907f2 0xc423e804b1132 0xd3432e808480df 0x2284444836b178a))) (q (q (w 0x72478e8bd4810b 0x504042866502d2 0x1e7c5ac881b05aa 0xc423e804b17ea) (w 0x1dec35d84490a22 0x1bc2648895183a 0x2274266888f1132 0x14e4042881a8183)) (q (w 0x65407f8a750a76 0x1ba423e804b0282 0x22542b1877b0d76 0x144444788990992) (w 0x11f4025828f00de 0x302a042c88f1132 0x1bc4478899083a 0x27c63e886c8253)))) (q (q (q (w 0x65c1a98a730faa 0x2cd40a081c9147a 0x21409482d50cca 0x11f402580c10c22) (w 0x158c3bd86e90062 0x223c44c84c9112a 0x1f52018c06f0a22 0xac09c881b1a6e)) (q (w 0xfb2037c899111e 0x1d34202841500ea 0x10dc01083f900b2 0x138c446883b126e) (w 0x15ec224861b0b8a 0x27dc3b78c1c8043 0x5841e140218042 0x15ec5dc85f10caa))) (q (q (w 0x2264447829080b3 0x2f5c27440758062 0x1d444e40858be2 0xc401f810b0042) (w 0x22845848d1a8043 0x26a439787bb00b2 0x1b8449e82a9055a 0xb144458b3b08d6)) (q (w 0xeec09c81ad0faa 0x185444c888f112e 0xc401f810b1c9e 0xac40d81470aae) (w 0x1bc44e40599112 0x8444a855700b2 0x860188e4f1112 0x8401884ab007d))))))) (q (q (q (q (q (q (w 0x227434386888043 0x302c01f40598afa 0x1be44c888f0cf6 0xdea03ac6110d6d) (w 0xf2413182130616 0x112456d89631cda 0x1dd4515877b0e6e 0x185468e40c1983a)) (q (w 0x101c2fb8d3b182a 0x50456641298a96 0x58644c8ac3013e 0x6b62a5841f0d35) (w 0x58422481831139 0x2e4094857d035a 0x1bc1db8127112a 0x7942ad88a110da))) (q (q (w 0x1124608889c8253 0x1bc093889502c3 0x159a0c1c8a10876 0x4a44498183177a) (w 0x21b409388951112 0x222c51585988253 0x112460e80c10eea 0x22841a3883b112e)) (q (w 0x21b4093889502e2 0xef461d889d0a96 0x223c05c88a10252 0x4a644c806f076e) (w 0x272c4fb80b3086d 0x1f543bd876f012a 0x2bc421d84570ace 0x184417e85f3052e)))) (q (q (q (w 0x225444e8f0f00b2 0x4a4436806f024e 0x79c04f828080b3 0xa5c5ce85af0b56) (w 0x272c224861510da 0x222a059cc1d0ef6 0x60e2d783c916a2 0xa041528bb71115)) (q (w 0x2cc04f85ab03ce 0x1dec4e5861510da 0xf1429740b3983a 0x2e423281830166) (w 0x27dc224861b10da 0x49c44a8c1d0ede 0x25ec2d540b380b2 0x31a05fc21b017e))) (q (q (w 0xf142d5828912f6 0x2fe05f808b0bde 0x2fc0d180f51115 0x20ec44b80830306) (w 0x1dec22483b7111a 0x1b0c21240bf983a 0xf8c2f5805300ee 0x25405680af15ce)) (q (w 0x1f544a782a7110e 0x27dc51580b3017e 0x1dbc3ba89cb0d8e 0x5c42248c1d0ef6) (w 0x105409388950172 0x1344094886d00de 0x185402c867b007e 0x222c5db87d480a7))))) (q (q (q (q (w 0x29b41718297054e 0x14c3ba889b1456 0x2e402c8449183a 0x4a44368127112a) (w 0x1662a584d480a7 0x33bc0a08c6f1135 0x156c4498077959e 0x1f5402c88a11af2)) (q (w 0x3d6a02cc8950346 0x2b66938c6f12ae 0x168c2d783111e1d 0x28ac056889b0afa) (w 0x1a8471687750ade 0x152c13e40ad9126 0x156c25a80ad1142 0x1bc09388950172))) (q (q (w 0xb0c17e40ad80a6 0x6dc0568d788167 0x49c05c84e100b2 0x14c03783bd076e) (w 0x1dc3ea4059829e 0x156c05688a11126 0x223c0f284d10362 0x49c44a80b91132)) (q (w 0x9602c802500a6 0x1660af81631079 0x28ac3de8a5b05c9 0x226a03bcc1d0eea) (w 0x228403b83ff016e 0x225c288851705d6 0x96411a4077911a 0x3134324834d06a2)))) (q (q (q (w 0x1abc38180771e9a 0x40435d89a30d4a 0x3074571877b0ede 0x264059889d0892) (w 0x223441d82c5013a 0x79426887f902b2 0x1bc13a80251112 0x1de0298127112a)) (q (w 0x1dbc71681611141 0x25bc566893d0876 0x49c44a815900ee 0x96012888900de) (w 0x28ac18885e51619 0x1be3b889d30eea 0x224c0298e6503c9 0xb0c0994025804a))) (q (q (w 0x1de33d880280a7 0x366450085dd125d 0x92465940ad8876 0xbf41e140b79426) (w 0x4cc05e40b99212 0x345405c40bf8876 0x1a6a05ccd190266 0xb240fc40f584e6)) (q (w 0x29c446641299212 0x47c4ae414f81a6 0x26ec29989bc82c3 0x6b664185648307) (w 0x34e0a780d31145 0x232445184891199 0x53e40f88c3118e 0x6c62b3875b0959)))))) (q (q (q (q (q (w 0x492107c4f71a19 0x6c004812109a2 0x84e5128c0a824b 0x14fa10dca250785) (w 0x28942634235944a 0x966512879e8493 0x752131ca2515a5 0x289453c41d5944a)) (q (w 0x9f6512860a84e7 0x4a00bca25002d 0x28940064013944a 0xa26512887e801b) (w 0x24e2147ca2507c9 0x28945fa42bf944a 0xb2651289d08583 0x345a16aca251aad))) (q (q (w 0x28946f342fd944a 0x7d651281f485ff 0x13a2183ca2514e9 0x28943844317944a) (w 0xcb65128712863b 0x190a1a5ca250a6d 0x28945614353944a 0xdee5128e4686ef)) (q (w 0x382a1c5ca250eb9 0x2894537438d944a 0xf0e5128c5c8777 0x24a21e8ca250c01) (w 0x289464443e3944a 0xfa65128de887cb 0x13d2202ca250dd9 0x28941c7441d944a)))) (q (q (q (w 0x1565128054871f 0x128a20fca2508c5 0x28940d74421944a 0x4e65128138835f) (w 0x70a180ca250601 0x289403e41c3944a 0x108e512858880fb 0xa4203cca2500f1)) (q (w 0x28940d34291944a 0x2165128084834f 0x225205cca250171 0x96a212c01b0902) (w 0xe3a12dc7e30126 0x1afc21488d90426 0x2d1c1c2442b8e22 0x11560fa83fc885b))) (q (q (w 0xe5438687551cd1 0x5041a24457872e 0x88c4b988a506b2 0x2c213fc45704fe) (w 0x2c63448d4309e2 0x19f4025867f119d 0xed222bca89068b 0x1521dac399072e)) (q (w 0x1bc2231c57b1772 0x1a8a232c399072e 0xe547344345868a 0xa3c2b94481872e) (w 0x1d443c785c90bc6 0xe6c1c983970902 0x24dc26588d68903 0x23ac55d87930eaa))))) (q (q (q (q (w 0x233c30a88df0902 0xe541a2867d0cfe 0x238c439839b072e 0x112455a445788ae) (w 0x144429888d7126e 0x122240c397072a 0x18641a240498706 0x18b410d434588ae)) (q (w 0x3bdc39681ff179e 0x155c1c987431652 0x22342bd86450c2a 0x101c43a4457868a) (w 0xb6c5e7803d0436 0x18541c9872d03fe 0xd14446857b0c8a 0x10345268dd0807b))) (q (q (w 0x185422b8479007a 0x1c5405a44578af6 0x2f3c01e81f7081a 0x15ec22b83bb0a5a) (w 0xd1444683930c2a 0x237c04f827e807b 0x223400d88bb054a 0x1a1222bc873068a)) (q (w 0x107c236871f0bc2 0x7542da87b915e2 0x134c22b88e3021e 0x22341c9803d04e6) (w 0x155c6bc8557068a 0x115e29a8288807b 0x23ac2f184810c95 0x1e3c1cd8abb0b92)))) (q (q (q (w 0xf446b89370ea2 0x1f4a240c395072e 0x7fc5e7821b08f2 0x2d4203840d0e5a) (w 0x15ec32283210e2a 0xe4c24088df0c2a 0x12064718345111a 0x27c248cc6d10e5)) (q (w 0x19c51e87db11ba 0x12041cb83950282 0x1242249c03d11ae 0x1ac26d87db00c2) (w 0x124c18e863101fe 0xf446b8397072a 0x832248c7050902 0x14447718d3b1796))) (q (q (w 0x11f402580110922 0x12041c984628923 0xd145e0888c88c7 0x164a249c04b08fa) (w 0x1044260846d0836 0x1cb408e86450c22 0x223430284630926 0x11f40258481068a)) (q (w 0x23c5e9411d8922 0x57c30888a51042 0x22ec1c9838b02ce 0x235c1a2888d0036) (w 0xf62888481007a 0x1164183853b02d5 0x1cb4539811f063a 0x11f40258345111a))))))))) (q (q (q (q (q (q (q (q (w 0x47401e811d0922 0x23e5448480807b 0x12743ff810700c1 0x1e41cb839510e6) (w 0x120401e88cf011e 0x6b201ec345111a 0x1cb203cc399072e 0x376c00b800d0026)) (q (w 0x144428b88eb0c72 0xe4c0ea88d700f2 0x2bc421d803d11a6 0x154334871f0be6) (w 0xd1444683930af6 0x1974517867680f3 0x3aec43983631aa6 0x107c35c8131114a))) (q (q (w 0x1ee4578805b0bc6 0x223400d88bb0736 0x1e446f88eb068a 0x119428b8afa80f3) (w 0x235c26981d4811f 0x23ac03c843b011e 0x1e601e88d30726 0x1e4047c5b50db5)) (q (w 0x17a4600821280f3 0x1ef446b411d81a2 0x238c1cb83950996 0x167435a413180f2) (w 0x223401e813108a2 0x75635181ad868a 0x24dc21c842311ad 0x237c55d87930eaa)))) (q (q (q (w 0xe6c1cb83950af6 0x1e44718345111a 0x23ac28a855c860f 0x4c422881ad060e) (w 0x75401e8345111a 0x23ac11184ce8263 0x6c45d80fb1ad2 0x235c3b486bb02b2)) (q (w 0x21cc03c88e3126e 0xed43b287531cd2 0x4c4452803d11a6 0xd144468397072a) (w 0x1d444fe83b480f3 0x229403c808b0872 0xe5401e88d30262 0x19ec467403d872e))) (q (q (w 0x3ee1b08eea80f3 0x4c620382630a11 0x233c152855311c5 0x27c33d87570e46) (w 0xf41cb83951cd2 0xd14446801b1176 0x238c77488ea835b 0x27f414b82a508ca)) (q (w 0x27c3ab87510e46 0x22ec1cb83951cd2 0xd1444688d70036 0x1820d6c1ad11a6) (w 0x6b407f8397072a 0x22ec152827e80c3 0x6b61a2888d0036 0x178c0f38d971a85))))) (q (q (q (q (w 0x1e3c4718b49027a 0x1d5c3a881ad1396 0x237c2be8e69013e 0xf41cb839500c2) (w 0x173c725862480c3 0x1d444fb878f0f36 0x4f447189370892 0x235c1cd8397072a)) (q (w 0x1dac2d7861903f6 0x223401e85c50afa 0x4f60308873068a 0x22c4718c7d0fb5) (w 0x6b621c89370126 0x235c1cb83950eae 0x18641a2888d03f6 0x6b20eac06110e6))) (q (q (w 0x30d20d6c397072a 0xe2418188e307be 0xf9463e838706be 0x1f6c4528791052e) (w 0x24c6b489590526 0x22ec1d288470116 0x75439b813d11be 0x18640d689f70f36)) (q (w 0x235c030887303f6 0xf41a2888d0036 0x6b607f8cae827b 0xd14446813d0332) (w 0x754374806110e6 0xf601e80790996 0x15ec030c6830b85 0x1e616d81ff0ca2)))) (q (q (q (w 0x32da09ec0d71629 0x1e430a857b1af2 0x1212131c04b03ab 0x9fe2bd86fb0c9e) (w 0x441948007063d 0x98c0ea87b104fe 0x8642bd8615196e 0x75603c82db0ca2)) (q (w 0xbe43af80dd0319 0x103c74e81c50686 0x114443a8371073e 0x83c5f640dd8096) (w 0x6846da420f9a66 0xf0a0d0c18b031a 0x83c2e581a10b76 0x293424580b500ca))) (q (q (w 0x1b406e80150022 0x8642bd86150096 0x7ec00d80790ca2 0x19658a82db03aa) (w 0x15ec30a8cd504e5 0x356203cc065073a 0x1a0c34b40dd8962 0x15ec06e85cb0996)) (q (w 0x363c1db80dd80ca 0x363a0d0c57b0c2a 0x15ec30a81a1077a 0x37633480dc8343) (w 0x121422880110499 0x85414284ed17fe 0xf3c1f682fd0cb6 0x18541db8bcf07d6)))))) (q (q (q (q (q (w 0x4f4032839d0af6 0x1e40d0826b0bae 0x1602032c0dd0cd2 0x222a03cc67d0096) (w 0x65a03cc07900a2 0x37da06ec09902ae 0x18ca09ec03d0202 0x16f43e0415787a2)) (q (w 0x5643d7881e8343 0x17475841d59146 0x2b34066802907ba 0x27c6fd85490bde) (w 0x157202ec03d0892 0x25140cb420f8096 0x9fe49688b484c7 0xcc419a837906b1))) (q (q (w 0x185c0fd8a13048e 0x9040fa81c4848f 0x11d410d41f58496 0x142c63d816a850b) (w 0x7d4513833482d7 0x6520facdad0496 0x16f430442fd955a 0xc7e2bd8620860f)) (q (w 0x16aa194c4dd041d 0x16f435081f701e2 0xd0e33f802a81e3 0x12c03680f1007e) (w 0xd0c04343458722 0x1b2043c1db0596 0x104c21780870686 0x9cc01f8a830012)))) (q (q (q (w 0x181c7a780f10b56 0x1a842b580d703b6 0x8742b482150096 0x2e3c0364087868a) (w 0x134c043899d0c5e 0xd1410e856d0ad2 0x35c19481dd0d42 0x21e10780650ad6)) (q (w 0x85628b8af71c59 0x194416d81ff00c1 0x2c52030c57b07aa 0x2a4497421d8096) (w 0x15ec127826b0d7e 0x22743b684510d4e 0x23e41bf867b0cfe 0x652165c8b509c6))) (q (q (w 0x26e01e81990136 0x11aa16dc4d1101d 0x7ec0cd8627052e 0xbc13a867f112a) (w 0x24c2ad802311b2 0x155c3f18829115a 0x155c05e85668653 0xd1604b85668687)) (q (w 0x17a43d38c011e55 0xd0c28883450cf6 0x158c2ad80230652 0xb7407d43298652) (w 0xb1400d83330fb2 0x2b4464f8b0f01fe 0x3ee3eb87cd028e 0x327c07f8caf1111))))) (q (q (q (q (w 0xbc0498cd7160a 0x1dec37486bb01f6 0x156c01185570652 0x3fc657881a8687) (w 0xd0c0498cd7160a 0x1dec37486bb01f6 0x156c011802f0652 0x327c72c40fb8aae)) (q (w 0x8c65a809319ae 0x27aa194c0fb0ab6 0x7e448943438036 0x230c18282970562) (w 0x24c2b388d90686 0x36cc0be43058046 0x317c05582a9055a 0x1b8436c83611972))) (q (q (w 0x2ae01e893d0e5e 0x51c05583431185 0x110442b890d115a 0x8c182844b088e) (w 0x201a055c93d0ede 0x24f43b780ab1a4a 0x155c2ad80fb0652 0x20a46cd85668157)) (q (w 0xca449e876f0156 0x2d8c05f40ab8aae 0x25c31487d906c2 0x2f4397876f0ac6) (w 0x41c5e18ae3127a 0x1f2c3eb87cd028e 0x155c07d80ab0fc6 0x107a04bc55b0046)))) (q (q (q (w 0x4cc2da82cf183e 0xd0412b40ab80b6 0x1eec62f8aaf070e 0x34c1c388cc817f) (w 0x28040998bb1052e 0x2fa0bec6a10156 0x227400d80510356 0x5f4430891b0a4a)) (q (w 0x112421d80970aae 0x338c2b1872f0886 0x8c33f893d0ede 0x22e205fc03d0ab6) (w 0x338c05f88b50156 0x10ec04b893d0ede 0x14c02040bf8892 0x3124029c0230aea))) (q (q (w 0x10ec04b855b017e 0x21406940bf8892 0x8b44c7867b105e 0x207c020809f06fa) (w 0x4cc14b82d10586 0x20744118831020e 0x25c2ad8023017e 0x2032042c4490876)) (q (w 0x8b440985111a82 0xd846218bd31496 0xb4416187fd0082 0x51c09980bf852e) (w 0x2143fd87f1101e 0x21604b843b0892 0x6c1118eb30ff9 0x327c05f8e4f0566))))))) (q (q (q (q (q (q (w 0x1fec3f8814715a2 0x2f0a05fc0970ab6 0x5f62b3877b0dd2 0x16d416184e51e35) (w 0x14c03f845d0082 0x2fc04b855b0046 0x159c3bd86e90d76 0x7ec2004053810a)) (q (w 0x664020808b18fa 0x14c0be810700fe 0x156c01186a1017e 0x1dec35d86e9012e) (w 0xfda029c0850ace 0x7c1af809d0d5e 0x6640a8815518be 0x2b8c03f819b0e36))) (q (q (w 0x2054411881b020e 0x156c011882b103a 0x1dec36786e90e6e 0x14205fc03d0ace) (w 0x364a0bec01b0572 0x51404e801f06da 0x6c028871b0286 0x39644448ae30332)) (q (w 0x2f0c457883f114e 0x1b3c39b8557017e 0x1ba42ad80230cfe 0x2fe01e85670ef6) (w 0x1fec3f8817d0ff1 0x312433f80bf1002 0x1dec39b86e900a6 0x8c2ab80850ace)))) (q (q (q (w 0x6a473e40538ab6 0x3c640f8834a810b 0x22c04f804106b2 0xf45a540bf8d42) (w 0x51606887108287 0x1a8c30c8f710081 0x244a0bec7630096 0x24f43b784cb1c5a)) (q (w 0x4640a2892f02fa 0x145c642417d920e 0x7c6388892e8353 0x5f426084690352) (w 0x241c1ff83d50096 0x1860688061124e 0x1840bec4cb1225 0x514716892e80c3))) (q (q (w 0x241c7b8893d0ede 0x7d20d4c04109a2 0x19f402541f591ca 0xaa60ff83fc84af) (w 0xab6025867d113a 0x3cec0cb86df0d21 0x23461f42b9925e 0x2f9c2e8835a811b)) (q (w 0x65c4b28a94859f 0x7d41678141061e 0x95c04f8913113a 0x1042ad8559055a) (w 0x315420c85ec83eb 0x3cec43082b90302 0x82c37089d30db2 0x18c418892f1566))))) (q (q (q (q (w 0xdfc0cb893d0e5e 0x59c0b487788303 0xae4130818084af 0x65c49e872f00c6) (w 0x18fc2e9406386fe 0x1c5c1b58bc50cba 0x5ac1648511125e 0x156c5478213080e)) (q (w 0x39406f80110032 0x244c0b388b501ce 0xc320b5c15f1062 0x5ae0b588f90cf6) (w 0x317c1a7820b0451 0x1cdc35d87bb070e 0x273c2334181807a 0x158c63282c907f2))) (q (q (w 0x23240d581810ef6 0x414081889d0036 0x246c43080c90032 0x39c07280df0282) (w 0x57c4188167116a 0x14843fa83e28303 0x1dbc2b1851118ca 0x2b8c49e8443087a)) (q (w 0x2a3c1e28181032a 0x218406489270982 0x39c06f81411236 0xf40af88310ab6) (w 0x39e0be855f02d6 0x5ae46481ab1dcd 0xd3c39389d51c75 0x22d40a0830d1e06)))) (q (q (q (w 0x57c0b381ab1062 0x39c16d417d8082 0x5f433d80e791f2 0x4e62ab813882fb) (w 0x6c44e867f01cd 0x19fc26888f881cf 0x273c44e816b101e 0x37c0a080e702fa)) (q (w 0x37e0af816701ca 0x1046b480a50295 0x4400582231e06 0x2944b582fc814b) (w 0x15ec280892f06c6 0xbe4322864d082e 0x23e433d80f10906 0x6c46488b50ab6))) (q (q (w 0x39e2bd841081cb 0x120c3228a9b0a1e 0xb520afc0df0022 0x5ae47c847f144e) (w 0x2274072815f0cf6 0x39a072c0df0022 0x156c0d386311536 0x19fc33e88f90906)) (q (w 0x37c00880e50636 0xe141058b6481cb 0x39e39b86bb070e 0x1f1c2e78bb50d1d) (w 0x95405280e70f2a 0xd8c0af80f10a02 0x17a42d38927125e 0x174c2bb857b0cba)))))) (q (q (q (q (q (w 0xbe41c586451192 0x37c48d831b0036 0x19aa052c483116a 0x19fc47c855b0602) (w 0x29600c80a5113a 0x19f433d816b1139 0x39466f80a502bf 0x57a052c0df0022)) (q (w 0xd92072c0df0022 0x17541ab415f8ab6 0x6400580e502d7 0x29605280df0022) (w 0x249a06fccdf00c5 0x25942b140e59a42 0x145c4cd8c1682fb 0x8a626588f88303))) (q (q (w 0x19ec11442618cfe 0x6c130889c8453 0x65406e813c84c3 0x38b428881f0855b) (w 0x65449e876f0ac6 0x290a0f8c2db020a 0xf435742b9807a 0xb3e01e86b08593)) (q (w 0xeba168c03d1689 0xf435242d5807a 0xc3e01e86a8860b 0x14aa194c03d0f51) (w 0xf462d4343807a 0xd3e01e87aa868b 0x3ae21adc03d1d21 0xf43554365807a)))) (q (q (q (w 0x11601e804486db 0x7a013c03d004d 0xf40f7401f807a 0xd9e01e836683df) (w 0x2cda01ec03d05d5 0xcb438885e90abe 0xbae27188e5125e 0x227400d82cb1191)) (q (w 0xb2e1a388f90cfe 0x318434083230135 0xe1c0fe8c55070a 0x129402088611236) (w 0xdc62c886848137 0x9920d4c01b0351 0x26c79d8f5b145e 0x15ec49381a91192))) (q (q (w 0x145c34384e300c2 0x195c493409b8aee 0x23220d4c3f907fe 0x9745a3883116a2) (w 0x70410187830e72 0x88c11f85cf0696 0x249c1ac88611236 0x92c2c74203945e)) (q (w 0x6a45ae87eb0406 0x6a602085170bc6 0xffc49386151c7d 0x5040d4420387f2) (w 0x1974345897915aa 0x80c64284690b96 0x19cc1e580610ef2 0x1cdc28b84e30136))))) (q (q (q (q (w 0x1dbc4d1877b0dd2 0xbac716877113a6 0xcac47c409b8596 0x24b444e86190cfe) (w 0x17546eb409b8136 0x4920d4c8e50ef2 0xc72008c1a90022 0x984489412584ae)) (q (w 0x4409289070136 0x24ba0d4c2690023 0x132c4898ce3051e 0x3fc0ca893d0ede) (w 0x2394418816d0352 0x504008800b0012 0x5b40b2806082db 0x184008416d8022))) (q (q (w 0x18654d82128023 0x23940b6801108fa 0x239403040118096 0x158a030c47d0096) (w 0x1b343b7812f02f6 0x3b9c1d386e3127a 0xcda0b6c33d020a 0xf1a08fc2f7023e)) (q (w 0x20c40b6880f0232 0x2324030814102ca 0x47c44e89130022 0x46025847d14e6) (w 0x1c143c682490241 0x95c09287791536 0x11f402588e50022 0x241a008c4cb014a)))) (q (q (q (w 0x132c48980110136 0x12e75180228023 0x4da028c01b00a1 0x77c136406183ba) (w 0x46630884be8137 0x76201ac0350409 0x313c3ea411f8c2e 0x6d479c889c824b)) (q (w 0xfc33f89c91b1a 0x222409288a0826f 0x49644e889b1116 0x206c45084891129) (w 0x1ee20b6c89b1112 0x3c402d841f0cf6 0x8c21d8449125e 0xe1c33d80ce82f7))) (q (q (w 0x2741a0836706be 0x1ba43678199003e 0x2b8c3bd81550e6e 0x204c083817b0ace) (w 0x8c43489230636 0x7e00d88cd068e 0x4541f280b705d9 0x1cfc6578c8b0b82)) (q (w 0x1a846b481fb01e2 0x2bb205bc49d0ab6 0x127405b8caf0116 0x16bc61a8a00819f) (w 0xa5c3728a091456 0x137c64580cf1c5e 0x12742ab891712be 0x5ee2ad81b4819f)))))))) (q (q (q (q (q (q (w 0x16c43580391d75 0x152421d892f01e2 0x22e4275804100fe 0x33c409801f020e) (w 0x156c47e88ed02f6 0x142200fc557122e 0x134440940cf88fa 0x13e466088dc82f7)) (q (w 0x19340748c768353 0x7660fd8c0481d3 0xbdc34e84970665 0x2040d281848407) (w 0x6962ba87fa830b 0x2d042b483130311 0x6262ab80570ada 0x1b941798be91e05))) (q (q (w 0x29946c2898f06fa 0x16ac032810f0b5e 0x3fc01d8185013e 0x1cfc2ab80570016) (w 0x1564011867b00da 0x344402081df0036 0xcd43508da90012 0x240c481c28013)) (q (w 0x19ec036808703fe 0x156401185570036 0x6240ea806c8013 0x3c40cd81c3013e) (w 0x155c46080d7119a 0x2e00d80090ab2 0x295c33d8065118d 0x23246bf86e10f1e)))) (q (q (q (w 0x41c005805b0336 0x228c46087fd02b2 0x8c39f8009119a 0x15ac2ab80d70036) (w 0x156416640098ab2 0x7fc166400b83fe 0x7fc00586b48077 0x156c69d40098012)) (q (w 0xf404c83048017 0x15e53d88c6807b 0x1bea0c2c3050d59 0x1e1c0e241898af6) (w 0x94c30a887483ab 0x72433e888f090e 0x9260e2839f073a 0x121c129873b0499))) (q (q (w 0xe740e4824903aa 0x3020eac1c5073e 0x132c07c88591c5a 0x6e4141870d132e) (w 0x27c1fe81e70e96 0x21141a3867b1326 0xe7424380410036 0x264a060c1710392)) (q (w 0x26841bb855b0cf6 0xe7c1d880c111aa 0x156c46a40c1868e 0x3fc4ea89e5192e) (w 0x27c14186d10e1a 0x19ec4c983fd03ce 0x125411180c10efa 0xe74243804103aa))))) (q (q (q (q (w 0xfa2060c1c9038a 0x3d3c2d682390432 0x12ba0b8c39d196e 0xbc428241b98892) (w 0x75433e83a102e2 0x30441e81c9038a 0x18dc34185ca82e3 0x93c0ed82010b52)) (q (w 0x3040b886150c32 0x7141ce83a10392 0x145c38c896e8183 0x155c0c18a5c82e3) (w 0x26f429e8bf28307 0x324c00c80c0838b 0x12dc6de40c188be 0x2f1a0eac5b50f82))) (q (q (w 0x2ea41444201934a 0xfd465742198afa 0x47c6bb424983f6 0x91417f80c0823f) (w 0x3060a581fb0472 0x47a0a5cf5303c5 0x15f400d8caf051a 0x15642ad820f03f6)) (q (w 0x3a2437a8088823f 0x15642ad820f066a 0x1a8478b408983be 0x52c2be8ba483c7) (w 0x15642ad820f1a82 0x78c6de841e8297 0x78e2da805b096e 0x1a8460a83f10431)))) (q (q (q (w 0x8662ac855b041e 0x1402115c2d70455 0x24bc10c822b0402 0x5f62ad88e502fa) (w 0x376c115814b083d 0x78c3ee8af31e52 0x158c716851102fa 0xf6c20f414b8ab6)) (q (w 0x16d402d84b71b7a 0xf41fd417d8266 0x65c0ca809d0202 0x40c09e8eae807b) (w 0x2fc0fa81991ed6 0x56455f827f1846 0x218406e84a50282 0x110c01e41e38ab6))) (q (q (w 0x5f443087eb03c6 0x1dbc37489f71346 0x10ec221814b0ef6 0xf62ac855b041e) (w 0x308c05f81f501c9 0x5040ac8abf04fe 0x27c6f740e58ab6 0x1ba40a5cacd032a)) (q (w 0x3940f1c5670ef6 0x159c3b789f70fd6 0x242426283d081cb 0x8ac0d041f582fa) (w 0x16fc12081188343 0x68420f83591e26 0x7d43ee87d71846 0x156c107814102b2)))))) (q (q (q (q (w 0x123c20f41198ab2 0x10471b85b503b2 0x654045809f01fe 0x1dec3748119159a) (w 0xf601e80e50ace 0x396224814903c5 0x2fc1208d21105d 0xd6417481a10696)) (q (w 0x78c0a0827706ae 0x1dbc4fb84490f9a 0x7fc73c40bf983a 0xc842d68c23071a) (w 0x1a842be88e11166 0x5265f384b28233 0x176c2ef823d023d 0xb9411985e30082))) (q (q (w 0x1c0c1e681cb046e 0xd1438d87490f16 0x52441f88a7027a 0x40c1fc83c50232) (w 0x337421b8d2101fe 0x83c35084a50332 0x156400d80790ab6 0x272c39b84490c36)) (q (w 0x1dd4515876f13ee 0x30743bd86e901ba 0x92208cc1590282 0xa4c15a811f02c2) (w 0x22c04f804103f6 0x186c35081e30232 0xf94060411f8892 0x308c1ac80410342)))) (q (q (q (w 0x56408c87d7013e 0x39405f811f0282 0x52c2ac855b041e 0x30743bd86e90892) (w 0x4ac057403d807a 0x16d450440af8712 0xa8c158804104fe 0x136c21b83c5015e)) (q (w 0x139c39b86c713ee 0x27e40ac877b0ede 0x112c0498acf0ace 0x156400d8079007a) (w 0x2be08082c8807b 0x83c33e803d0049 0x307201ec5590ab6 0xa9402280bf8ef6))) (q (q (w 0x3d470040e5813e 0x394020823d1ad2 0x7ec04440e58bf2 0x1d5c3d287288113) (w 0x10404f82a5008a 0x1a84072857d0112 0x224c028885311aa 0x1564107867d007a)) (w 0x72c4490ab6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,15772065906),(4,123710024900743),(5,8670960626972463702155),(6,98967590600839),(8,1080982120619196528),(9,98967590600843),(11,98967590600851),(13,1581239),(15,138553432170620),(16,71032472414033342697488407),(17,14362820694),(18,12214755382),(19,1860211499453505570),(21,123707273224246),(22,102816619585687),(23,123160269013145),(24,986406528108871734),(25,8781474434036232544391),(26,71939720181063231424790663),(27,1085491769372958889),(28,1103488573884522677),(29,117660026200179),(30,8228216185776436371481),(31,14362787926),(32,1425454),(33,1139542662825025650),(34,130869909614858717284810766),(36,1080993115735974002),(37,963856642323038294),(38,1004398935513636999),(40,123160269086784),(41,8228234247457905770593),(42,129206308061298),(43,8633941019883402027051),(44,8080493645739030790198),(45,16174940333),(46,4169437091951318261794),(47,16980295873),(48,70730536273670254154342569),(49,5111761478491317442441850055245838),(50,129207717544050),(52,1071953480082833547),(54,1013432524591038578),(55,13023964328121953165372),(57,67706561197861988341252110),(58,16175087830),(59,117657945661464),(60,123160269160512),(62,8228058602125911007374),(63,436896997979840537),(66,106114617385105),(67,122610177613938),(68,8228216237459254927533),(70,76170554757379656795971718),(71,16980516978),(72,1099007516661751922),(75,1004423125910388880),(77,66498742295524109997809816),(82,131956093378672),(84,864759854039490618),(85,139104395853969),(86,76171108074098835780804689),(87,14942015835837506338822),(88,76171219029343333883756718),(89,132504909897873),(90,8781708649256550039720),(91,1004423125709037710),(92,132506184974480),(93,1013412182954844214),(94,131956428898385),(95,28991955041),(96,67405547385741019041882280),(98,95665095450673),(101,1288183428814151699),(103,8191345281056015335538),(104,121510666362994),(105,1135012671697158205),(106,819738705199775883),(107,16980386015),(108,5111771407403723097935866404495474),(109,554655170651310261786093240345),(110,19193880587),(111,5111761487559884430059351463960590),(113,8634076146022420242579),(114,626465065425725071235207667737),(115,8782565638935674197615565276020778),(116,981902378793345138),(117,7383589410300383460056998363914283),(118,563003285842878523),(120,122609909293225),(121,1071953480082858126),(124,1597552),(125,8228234247457905778832),(126,62126769496111),(132,1080966171660525626),(135,16175079597),(137,747804641768571413518958575622),(141,122609976402073),(142,9335137988668426829938),(146,5111761502068322764316366005207094),(147,15100985459),(148,1085485169551540369),(152,4766915968734585979564082393727114),(153,16174940336),(154,35737819283503),(155,5111761502069134448079408563617872),(156,1013430325701976209),(157,436899197472956445),(158,1841990940970115082),(159,1139517369963749529),(161,247614305093047990154204168202),(162,139102852407410),(166,129758143275051),(167,5111761502069503382960881009295424),(171,72846562344926566835159185),(174,1504264402646474766),(175,8634062633022300176498),(176,118209782341767),(181,7158178958401281769586),(182,5111746643765315411758915523313718),(183,3209990202045057146898),(184,4612122917624391098382),(185,3407841001077535926276414782881841),(186,414381199000289294),(187,4612194984015662899229),(188,1058473470210654343),(189,138552894521368),(190,1085490120172896439),(191,8781708649256549941362),(192,37782510941179012280967224),(193,123709756563642),(194,247603725516224686323537100806),(195,166029410197518),(196,8670915572832033456242),(201,15973556390),(205,12281446446),(207,238050106269721),(208,100617394921587),(210,10552375363261277093935),(211,8338914727845095194738),(212,76170960693835115746869262),(213,8855301948774091194429),(214,12282355735),(215,1139534413803561105),(216,3579060208552580268054),(218,138552827887740),(220,8191340772501740068878),(222,262473513392659557448776220682),(223,34458333872108710631170062),(224,23757471843),(225,1013432523785863336),(226,1139532766213857466),(227,873796743799586950),(228,124804368777350),(229,1657522582549143597),(233,14905419600110310195234),(234,9298244503269786706035),(235,873793445264703622),(240,1139534413333717165),(242,14362787955),(246,1324087979945549830),(247,1837662170403078241),(248,594276202826148923566184652826),(250,1085490120172691601),(252,1085485170961023128),(254,7870515857365382719099762832277538),(256,1139528916245323933),(257,12550856818),(258,71939720181063231424790694),(259,64684689505835159558946870),(262,67103500542408130997485714),(263,123160269373554),(265,14430077122),(266,563013732344275035),(267,1562799104315334681),(268,76472786329392298302218397),(269,116561924391106),(270,15772344434),(271,70427603630808318149271692),(272,981883686357368922),(276,131956495769712),(277,16980041897),(280,1630361895557357579),(281,1360149214235320362),(282,1139534415615557826),(283,10994736881380184383498),(285,70730388533078430749868174),(289,37783138157505163483897870),(291,129205167120559),(296,981884784526180375),(300,1139532216458084546),(301,12323433926726932758602),(303,14362878067),(305,292764765326098446),(311,1058463571317407858),(312,130854166069263),(313,15101165762),(316,10552501466254229069871),(317,981886985562406939),(318,1135039612953796816),(322,8080642294216836841666),(323,12282355763),(324,1139531665695637698),(325,14362820723),(327,1139531116677972082),(328,8892389109851322073202),(330,76170960693835115746967566),(333,950361788171845811),(335,11142914389993918423082),(340,12550856839),(342,15090724731817902161945),(345,122607359049743),(348,264949393471234821048244518918),(351,14832771266),(352,995415927595483293),(354,100065222246415),(355,11806479192865622122519),(356,1823976541990764550),(358,117660026454131),(359,1841990940500246534),(360,15090724729618878808074),(361,10588994084000791715866),(362,1769969634775760968),(364,1974327),(365,131955824656408),(367,11585118260682304167978),(368,563008783400542222),(369,111225787599529898595065903),(370,1657386792527667271),(371,10552375365464662663215),(374,100617462112370),(375,1099002568859426930),(376,102816485367922),(379,102816619585650),(380,100617327632498),(381,8855301925677031571482),(382,270248416054034454),(383,842273747646120104),(384,995415928602116253),(386,1751918947952836614),(387,129203959021682),(390,129203019341938),(391,1769933346462318598),(392,13577366650333239771233),(394,13024275114979551092796),(395,9335115471219039158386),(396,100617394946216),(398,986406526230118514),(399,1071985919501451378),(400,15168102569),(403,4612095881731566395418),(404,4317051569790144544820),(406,139101241319538),(407,100616455241779),(417,247617025508246573941046968348),(418,1824007879146037254),(420,1360122824748253201),(423,14942425704640249831496),(425,139104597450987),(429,15053106169082507141192),(434,1751932692922064902),(438,27202970916779489044348943),(440,16376520931),(443,8191340768109532520602),(445,842273746907775115),(446,216198623455789070),(448,11585118278275161350194),(449,16980467826),(454,842272097640358027),(455,9335047914476117966962),(477,1013431426891710658),(479,71032767692543465094471831),(480,106114483200145),(484,4169432588351288385583),(486,1468220762355195910),(488,1085484072456175761),(491,72543813750604074475446314),(496,911158025053197449290488053794),(499,481935193276629006),(500,98967590600871),(502,9298240006266491060338),(504,139101979648157),(505,1080969473349263407),(510,12550856870),(512,100066027823132),(513,14362787895),(514,1139538813058039922),(517,1080969475833340048),(523,139102315233394),(526,1013431974969450641),(528,8302034753245874233489),(529,1013432523986714639),(530,123158255755360),(531,4612095881731566403598),(533,139103254233184),(534,1012731670813146649329471389730),(537,14429839474),(551,193521630584905),(552,8338910223695779127410),(553,16174997680),(554,102816619528327),(555,9335038906727107461314),(557,129205704024239),(560,37783175050993310567456782),(566,1067475172176052429),(567,436893148011249689),(568,41875550224943698609341980537870835759),(569,10552546536331604877359),(571,4169256927622641008654),(572,120410819158130),(573,8338892193903838355629),(574,120410953375858),(577,120410684416114),(578,8338910223695174844530),(579,124258102993071),(586,56524034345510701504708722),(591,106114214764689),(592,98968060395688),(599,8191340772500666187790),(601,102816619528342),(604,50180385222982426264936842372453842978),(621,53332488142865),(633,70730425570638329293258766),(637,117660630016064),(640,1080962878159519856),(641,1878069771875614780),(642,124258908258418),(653,508932599234871313),(672,124258304254087),(676,62128916914198),(678,827020117424760866123944001550),(679,19261169761),(688,1080983763846643793),(698,157236001628185),(700,873798942822842502),(701,15772442738),(702,15705333875),(703,1004408280489803840),(709,1292601816894627888),(711,129758144053362),(722,216198623455821838),(723,16443154546),(728,139104664068210),(729,197919140020264),(731,132504641470609),(732,134155586650226),(735,76473450425678205386334362),(736,1004423125709242521),(737,1099007516862759026),(741,134155586912370),(748,124808731189362),(755,1058470171944280203),(756,16980549746),(759,62128917102606),(762,132506923172013),(769,1139531665427153069),(770,990912328974811250),(774,623994324130717167960246534278),(775,1950159247186976782),(782,96768768483463),(787,8228121655819296432294),(788,16980517057),(790,16443416690),(794,1017928977057505394),(796,139102986346610),(797,1139540462124204226),(800,8338928240844812271730),(805,139104060407922),(810,1139540462795399282),(812,6369280797389296321101713841291323),(824,114861530536291476970504284),(825,124257364779122),(826,11806479219254303776797),(841,139103388975218),(844,8597191644727988781110),(846,102816619225202),(847,176483293945915),(854,14315123789751604543522),(857,15089887040847405711394),(859,132507124908246),(862,115461271756914),(863,16980476018),(866,1630359),(869,9298244509314483101810),(870,3449113),(871,3547417),(872,211692274780913678),(874,3318043),(875,15101288623),(877,16980443250),(883,986391134678147211),(884,3547423),(885,14647165183078376472610),(887,215511930159158),(889,224308023181366),(891,3186983),(893,8338874179505261527154),(894,3350823),(895,3219755),(896,981868287690989591),(899,8080547703228344787078),(901,3481903),(903,810742502202212376),(904,16980344946),(906,124257096343666),(909,11806790006114720686140),(912,3383611),(914,9335115473419337351282),(923,3547457),(925,129206173671538),(926,3219811),(927,12282175623),(928,8781492448434943303819),(931,3318087),(933,80273610948709),(935,37783101309053013345042446),(937,3481935),(940,10552591572328549670959),(944,1562817794536857656),(947,8634076146574324047986),(949,127558516924591),(953,131955757547575),(955,12282355761),(956,1080944184179867760),(959,7158178974345475440754),(963,107214867447922),(966,842273747041992818),(967,3416427),(972,15570739314),(977,139103389237362),(979,16376160370),(985,102816619552882),(986,37783211994004011390222362),(988,16174719090),(991,13356005721448725102683),(992,138554035830899),(993,102816619348082),(996,119860928594035),(999,1288149352678916118),(1000,1053945129088696492),(1010,827016490425706836343770366006),(1014,102816619511955),(1019,138554640253129),(1035,1053964373293752467),(1052,21542740048),(1058,864771402066083904),(1062,4169450593402942357552),(1068,1008886590141939808),(1075,43985431379982),(1079,24763965520),(1086,62129655578721),(1096,139104328958133),(1125,1360182748199043086),(1134,40686628061198),(1156,1974467),(1159,9335061427474761425052),(1166,1080980472493310064),(1168,1071984269831356616),(1176,409872651033993230),(1182,3383583),(1183,2629919),(1185,157236270161942),(1187,1008908577555570715),(1189,3383599),(1201,1441214007528063023),(1207,157236270161934),(1208,1080956830509563958),(1212,14020088509750865256508),(1215,11585037196439035723823),(1219,8154325639884241059904),(1221,8228121655819296432297),(1223,292766964349321230),(1224,594245071879327059109264850984),(1227,3514721),(1231,2951812344557387202574),(1233,3383643),(1236,3416379),(1237,2580767),(1238,37783101309053563839152154),(1241,436899745752383536),(1243,4169256925423617753102),(1246,122060556427459),(1252,117660630564928),(1253,3547439),(1254,1945617168411000880),(1257,3416445),(1258,3514655),(1266,122060220686486),(1269,123157516910679),(1270,16174817455),(1273,2398346971951317434382),(1275,3383631),(1277,194069171585038),(1280,138554102481008),(1284,127556637876399),(1288,76171182144862937690120394),(1289,15973507238),(1290,292764765326065678),(1292,8744752048584893407279),(1293,1008926173768187931),(1299,8855405529915917942896),(1301,3481969),(1303,3383659),(1308,102816619380883),(1312,131955757572208),(1314,11142315338119445266446),(1315,2398346971951317467150),(1317,2398346977998698528794),(1318,1071985919098314891),(1323,109412398870107955571154991),(1327,55312525693450841385033775),(1332,14020088508102268911676),(1334,13577366650333239574576),(1348,1974494),(1354,19261038684),(1355,53332421091350),(1356,37782879731927154038095886),(1357,999919527894032538),(1364,157236270161967),(1367,3210003717241516040217),(1368,8634076146574324023500),(1369,1441220604597829661),(1373,13356005721448725102666),(1375,1080983769819512859),(1381,19261038672),(1382,53331682869262),(1384,157234122432534),(1386,12765709902292852490266),(1390,193521630584924),(1392,1657386792527601681),(1393,53331682869270),(1394,1657386792527921249),(1402,193528073035868),(1404,123616834470152191827386402),(1405,190771777732688),(1407,563003284097794077),(1409,508963939007823920),(1411,508966138500882524),(1418,1925342),(1426,11585037213481465954351),(1433,53331683229710),(1443,123617277192009961460531234),(1446,37783101295536166142435376),(1447,1558314197728321565),(1450,1914091971287580689),(1453,12282151047),(1458,52174511276858908223245567086349860904),(1465,134155653800114),(1466,15791237168294584082458),(1468,76171219038350535755956427),(1469,6751918194281941524528),(1474,8377184878184582828580199610146858),(1488,14020088509751939129436),(1491,9335156000865027162198),(1494,9335137991417474162843),(1495,1071980970558021767),(1496,8892402627796627103889),(1501,8855491120847081283680),(1504,999917328870596743),(1514,436899746758737942),(1525,4169446099150976016410),(1540,4169401060403439853593),(1547,1441220604597854264),(1548,1558304301452582941),(1549,1441220604597854256),(1550,23623245921),(1551,16980443317),(1552,139102986543277),(1553,102816619602074),(1559,4612194984013112664081),(1563,1085496717913800790),(1564,1818670),(1566,7158178974346683564166),(1567,7158178974346951868550),(1568,28991823952),(1569,563003284097728541),(1570,106114617417873),(1574,1558304301117038618),(1577,1441220604597829685),(1578,14020966716625669070901),(1579,117269494144196338226946082),(1583,1441187618846318617),(1584,122105197422654854925770786),(1585,819754099772031030),(1586,9298239962829606887517),(1587,120409073991837),(1591,129205167055002),(1596,71939720181062681064751242),(1599,23624130657),(1605,12282364079),(1614,1360178899908419598),(1615,157234122432526),(1623,12282355862),(1624,8781523983528879317165),(1641,119861130215514),(1643,19193315345),(1647,1080966175620202523),(1649,193522435891229),(1655,563008783803703313),(1662,8781523980229606236333),(1664,824256600088977543),(1667,1071980970490773638),(1673,1076488418476318903),(1674,123159598211216),(1677,1414199006430904349),(1684,129208187142310),(1693,8670969634721742692491),(1701,122609976402086),(1703,8191345281055680061597),(1705,13355929156955920621615),(1706,15168037033),(1710,28991823964),(1716,100617059385486),(1722,4206339583997645340719),(1724,1818799),(1725,1080963972637270070),(1726,53332153073678),(1730,19193520150),(1732,8265105230254524530832),(1733,123159665287320),(1734,128657223237738),(1738,481938492549734414),(1742,8781442908838572515472),(1744,25841342136342),(1746,85218661367830),(1749,4612194984015663169596),(1750,118210050842771),(1758,127555631227030),(1760,12282380463),(1764,70730536269184798213693594),(1772,118209782366361),(1778,124806650757288),(1782,12282150958),(1798,28790628449),(1809,16175055023),(1811,118209782268039),(1813,589325654546643882297691291803),(1814,193522435891291),(1818,157236001824782),(1824,119857236893723),(1826,1008926170479853643),(1831,117659959230487),(1832,8633913996085943459883),(1833,123157517066336),(1834,1008905284121591904),(1838,3357573160184586780686),(1843,508960090381213718),(1844,183623408468015),(1845,436899747497435195),(1846,1441214007528095791),(1848,12765709907790813421594),(1849,197919140020263),(1851,26391433494550),(1854,106114617442449),(1860,837770148085809267),(1862,12953264273),(1883,157788307988571),(1885,1999089),(1892,76473561169208987493032109),(1893,4612122917624391098390),(1894,436899197002948622),(1902,76472786324873304572575912),(1905,8634076146574324023435),(1907,292766964819116057),(1911,11584821020907001929754),(1913,13577312604388730609711),(1918,2654107219811121707669984299500325437902733454),(1921,8855491099955487432747),(1922,1004423127588364466),(1923,100065759387672),(1924,1139532216458035353),(1925,1099001469213524120),(1927,128105319366710),(1929,102816216883354),(1932,8781492448434943303822),(1935,292766964282376209),(1939,53332488175630),(1941,13691797657),(1943,6369256027706776000641441565368346),(1947,1080969470195408960),(1953,954879131560116373),(1956,76171181910632318706130958),(1957,1425423),(1961,1139532215182966941),(1967,96723363809133160428929071),(1973,100954161428872561898864654),(1974,157233854144537),(1977,9298240005718076661856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576232 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc65783c90081 0x3941108c1f096e 0x224c11580510892 0x1564107803d0cfa) (w 0xafc34d40e58ab6 0x16d46de82210bfe 0x394483817d096e 0xf444988d50456)) (q (w 0x156c2ac820f0cfa 0x15643e0820e81cb 0x3d60ef855b01ca 0x158415280451399) (w 0x3d42d785b5120e 0x1444298041013e 0x83c33e803d1126 0x2354044855b0ab2))) (q (q (w 0x1564107867d1126 0x32ba044c03d0ab6 0x11dc48340f5896e 0x36f445585b506c6) (w 0x352c0f384b70966 0x10404f855900a2 0x88208cc55b01ea 0x242c04481190342)) (q (w 0x19f401e889301ca 0xf62ac855b041e 0x5c009800d0e95 0x80448740138342) (w 0x236c2c382151246 0x156c01e89010b0a 0x10ec76640178ab2 0xfc44c8882b02fa)))) (q (q (q (w 0x236c2c1821310fa 0x7340e783ab0b0a 0x24041d683a903a2 0x19f444b80170026) (w 0x15642ad820f007a 0x225c07a8041013e 0x156c107803d0cfa 0x2bd40be40138ab2)) (q (w 0x2c1c3e28991132e 0x4c49185170d16 0xea41d688971202 0xeac0e781cd03a2) (w 0xf42c385830b0a 0x15642ad820f0cfa 0x156c0ea820e8027 0x1143bd40178ab2))) (q (q (w 0x5c40782a515ba 0x156402886870a2e 0x1fcc404855b100a 0x10404f80130236) (w 0x144410c401781ea 0x1dec10085650e1e 0xa9476680450fe2 0x20242ad88050892)) (q (w 0x27c00988010fe6 0xfbc315863a807b 0xf4407817d08a6 0x10400b88130456) (w 0x20042ac805101ea 0x10da009c0130236 0x228a00bcf6b0ac2 0x9201ec8c102b2))))) (q (q (q (q (w 0x83c00980518cfa 0x2252009c5590ab6 0x156c107867d01ea 0x352a044c0130ab2) (w 0x19f444a828103ce 0x11cc372870b013e 0x83c45680890082 0x3962ac80130ab6)) (q (w 0xa5c15284531225 0x230c044804101ca 0x83c33e88950036 0x2262ac855b0026) (w 0x5f42fa843b09e5 0x395402082a51226 0x230c04481a10182 0x15642ad820f0036))) (q (q (w 0x31448940e58026 0x3940ee84530182 0x4c00d88c30112 0x7d43f140c18ab2) (w 0x230c15282a31226 0x3162ac80130036 0x1044c58cfd1ca9 0x308c46c86a1018a)) (q (w 0x3040a080130ab2 0x15f45d740c18112 0xd641c6824110b2 0xd5c17a81a11caa) (w 0x286c611820f0d42 0x5042ad80130ab2 0x79c46540c58112 0x1b9438583fd1916)))) (q (q (q (w 0x22406080c5032e 0x83c72986a104e2 0x30600985590ab6 0x1b943858c9d07f9) (w 0x19f444a80c5032e 0x4c1078041013e 0xa5c04485590ab6 0x4c72980f50182)) (q (w 0x4e2ac855b041e 0xdda044c4cb100d 0x4c26040c18812 0x3962fb864a818b) (w 0x363207ac09f09e5 0x13446c641198036 0x10cc6c6411b8036 0x47e00d889b0cfa))) (q (q (w 0x47c095c5490081 0x203400d889b020a 0x4c54489270236 0x4c2ae41198232) (w 0x1de00980768237 0x16fa08fc01b1e0d 0x5a41bd4149975a 0x59c0b481d68297)) (q (w 0xaa40bec08d06ae 0x5f634e817c8343 0x1020e6c1fb0475 0x1cbc123893d04f2) (w 0x23e44d6871b11ee 0x1474468802300b6 0x6c45f882506ea 0xd5c0a0804b0026)))))) (q (q (q (q (q (w 0x243bf806c8097 0x8c468801b039f 0x1020e8c013007e 0x7ba0cfc77b033e) (w 0x1dbc62f81d58d66 0xa6414e81d98e5e 0x27c2ba898f127a 0x1020eec363020e)) (q (w 0x189a0f1c14118de 0x2dec020829703f6 0x30da0fac3631aea 0xa9473b42018026) (w 0xff46e081e70082 0x234100821591f2 0x234406b803f0012 0x852100c0130046))) (q (q (w 0x234100857d0d6e 0x1a842ae80d70012 0x4c4688023007e 0x85633d84e30403) (w 0x8c0a48ba706a5 0x4c01f80f111a2 0x15240f18ae28293 0x8c0a488f90892)) (q (w 0x526009855711e2 0x30f203ac01300e9 0x2b8c02081410076 0x1d447c84490a92) (w 0x234401181490afa 0x23bc2ab88f1007e 0x1d6009867b042a 0xfc75d80390f81)))) (q (q (q (w 0x16d433d88d10046 0x4ac47c40398026 0xfc1fe803903f6 0x1d4009867b0046) (w 0x854477855711e2 0xfa01cc0130cf6 0x157203ac0230966 0x30fa0a4c01301ae)) (q (w 0x5240a58edd0076 0x2344011803f0456 0xe407f807503be 0x12a01dc0130cf6) (w 0x15742b58009011a 0x23f44688023007e 0xec0d0801311de 0x234401c80ff00ea))) (q (q (w 0x19ec27d803f0046 0x7442ae40398026 0x1154091403b8026 0x1c942418ec90f86) (w 0x8c17b85e9082e 0x102025c013007e 0x1fb411187b31b42 0xff419981e70246)) (q (w 0xfc01182f708aa 0xec025817d0026 0x4c01f802311a2 0xec07f87c28077) (w 0xe4009803f0046 0x4c07481c28077 0x129c0d4404b810e 0x3240914075852a))))) (q (q (q (q (w 0x306c1b1816f16ea 0x2a421381590702 0x1b844d489d50026 0x41c0cc893d0e5e) (w 0x241c1b1871a810f 0x1cbc04388d51156 0x21e0838199127a 0x66c4518a571191)) (q (w 0x1d404388c1118e 0x108c0cc86e10f1e 0x24032804b021e 0x41c01c811b01ae) (w 0x73c08d404b8076 0x4c02584510746 0x4c078404b8072 0x17a47858710810f))) (q (q (w 0x155c074c0130193 0x1c541768b72821f 0x1520a4c3190b4e 0x5be39d814b880e) (w 0x6dc68a82bf0135 0x4a402d81f9012e 0x77204bc5570026 0x152445a88611236)) (q (w 0x99c019409b820e 0x322c6e080e10246 0xce00986a1195e 0x25c019809b0081) (w 0x32c41f836c8067 0x1ba43678c170332 0x159c571877b0e6e 0xea065caff020e)))) (q (q (q (w 0x11c402040338066 0x242423d80b501c3 0x5400c839f114e 0x1a8401983a3001e) (w 0xce0ef801f0026 0x15d404581cd0081 0x1c6c397893d0332 0x5bc1b180971226)) (q (w 0xe401988d9115a 0x7c2ab803b020e 0x155c03c80870292 0xce0258039021e) (w 0x5a4282869d0391 0xbdc1ab816709fe 0xce01c804b0066 0x6d2025c0ed0151))) (q (q (w 0x4c44a804b0192 0x1b2025c67f1126 0xcc074806d8056 0x1e601c803b0cfe) (w 0x2274043c06f1839 0x272444483631d76 0x12c03c801f112a 0x169c01d867f00da)) (q (w 0x4c01c80071b1a 0xbc478240c98066 0x1b402580c90d7a 0xe401d80330cfe) (w 0x22740f9812a8193 0x138402a87f70326 0x1a84342862d1b16 0x16f444a888f0026))))))) (q (q (q (q (q (q (w 0x48e33f810700ab 0x5541a0833f0379 0x1bc57180cb01ce 0x227460e84490ef6) (w 0x222404b836303ba 0x225444788971076 0x48c631825509c6 0x41c0258079003e)) (q (w 0xe400989c900da 0xcc01d867f0192 0x4a41f78d888097 0xaca02dc01300b6) (w 0x50411c81991e26 0x1dec57180410dd2 0x227460e84490a92 0x48c631804b00b6))) (q (q (w 0x1b444a80790192 0x41c01c867f0066 0x16f418f40338076 0x52a01cc0130d42) (w 0xe42bd80b5073e 0x4c0f240398d42 0x1a6201dc0330036 0x16bc78781190bca)) (q (w 0x12e00d8799000e 0x206c658819f19c5 0x4c01f86a100a6 0x14e019801b111e) (w 0x1b62258acb19ad 0x14a02ac01b00a9 0x1f5402a8c630782 0xfc33f804b00da)))) (q (q (q (w 0xcc00d80131c9e 0x46c01d80e9003e 0x6c009803f13d6 0x85c5a7404b8066) (w 0x6d46c6802b1036 0x19401f8cd30cfe 0xcc00d801301ae 0xce02585570076)) (q (w 0x1da01dc1191221 0x14e107804b8066 0x4c078805b0291 0x33f43fd40558096) (w 0xb8c1b182970082 0x1cdc515871b14da 0x112460e877b0eea 0x43c4098055101e))) (q (q (w 0x3c40a4816f101a 0x201c40080130d42 0xcc029804b0ffa 0xcc00988031e0e) (w 0x4c0198803023e 0x2a40fa87f880a7 0x4c40188010cfe 0x203406b8813100a)) (q (w 0x12c029855700ca 0x200c08f80330ffa 0xb32019c0130066 0xcc017801303f6) (w 0x23fa025c01303ca 0x2943bc4053928e 0x3fc046833280ab 0x13ec100802311a2))))) (q (q (q (q (w 0x35c2ab80130cf6 0x4c0f2804b0012 0x341f48d068013 0x22006c0130d42) (w 0xcc2004c01304be 0x12e00481fb05da 0x2254444813b1035 0x16e011867f19a6)) (q (w 0x10a037c0090f71 0x2431c85b10122 0x1de09f80328087 0x4c15e8061006d) (w 0x18605e8136806f 0x1e635082c302ad 0x2362d7867f0d31 0x2272048cc430801))) (q (q (w 0x10bc21d867f02da 0x13f424181c700f6 0x16542e585b905de 0x24414b8205006a) (w 0x2342f18317003e 0x1bc26f8f2b0d0a 0x12c3c380070b4e 0x8c01786a103be)) (q (w 0x15fc01980fb0026 0x1e201ac11b0012 0xbc00485ff0caa 0x3203cc11b0066) (w 0x1e4365400d9bca 0xcc01782b50012 0x236784871080f3 0x2272048c0090066)))) (q (q (q (w 0x222440d889b02ee 0x1e4048801f0cfe 0xad401c8c8b0f0e 0x8c0178035001a) (w 0x2401980fb0026 0x9bc10240358236 0x76c0f982bb009a 0xbc00480130d42)) (q (w 0x12c4f5404d8066 0xd40098023005e 0x46c01980fb009a 0xad464589ea80f3) (w 0x13401a80791caa 0x46c019802f01f6 0x63a01ac0130046 0xb04030819d0106))) (q (q (w 0x1bc26f8f2b0086 0x3dc08d8013000e 0xbc0258787006a 0x1432003c0090066) (w 0x71c2ec870700d6 0x170450982c105f2 0x7ec26f847b016e 0x2400986a10e7e)) (q (w 0x10e08d8033005e 0xcc01782b70171 0x1dc01c801300c2 0xd400480430f0e) (w 0xe608d8007001a 0x62c019853b1e55 0xcc0ce867f00b2 0xad430e811b0102)))))) (q (q (q (q (q (w 0xbc00980230072 0x2402187870066 0x1e003800d006a 0x1b6c05e867f0249) (w 0xc1c07885bd006e 0x2400381f3009a 0x4c0118033005e 0x360888020800f)) (q (w 0x125431a84ff0f19 0x1f0a010c0090392 0x1b9c6808021022a 0xcc017800905ee) (w 0xa4402440218236 0xbc004801308b6 0x1f5201ac11b0066 0xfc01bc67f00da))) (q (q (w 0xe600380130042 0xad40518e2b02d5 0x1a8411c87411e32 0x46c019802f0012) (w 0x2417883568087 0x318c03e80f28093 0x66404580490097 0x2b8c3bd81410dd2)) (q (w 0x2cc44e8449183a 0x19fc44780431e56 0xfc019802f0d42 0x1c01c80130042) (w 0x1262558b328073 0x4443ea82c50896 0x1014188801e809b 0x242d386850b5e)))) (q (q (q (w 0x1dd40458a2b0096 0x22742248c1d0092 0x10c26b8f2b0166 0x444447889b009a) (w 0xcc01786a10072 0x4c010803f0236 0xfc4f58007006a 0x1e00980070042)) (q (w 0x19fc1628049006d 0x27b405e84250013 0xfc019802f010a 0x1e00980070036) (w 0x1e00384dd0065 0x1c54440139c46 0x8610e8022803f 0xbe4568e711165))) (q (q (w 0x1b844d482870701 0x82019c1ad1286 0xefc6b440218222 0x1c6bc4035995e) (w 0x2b8a021c0410073 0x136224804b82b2 0x16618d8d751bd9 0x163a030c0071629)) (q (w 0xf84111806b8bc6 0x258c1af835d0972 0x28ac385872f0e36 0xa9418d86e5127a) (w 0x160c2c2861e80db 0x1de19f81d480df 0xcfc0f68c6113e5 0x265c0f740798682))))) (q (q (q (q (w 0x1be403c8c170e6a 0x40c09e830f0592 0x4c41bb407986c6 0x1a8a03ec0071a76) (w 0xc340c44091800e 0x1c2bd864108f2 0x28e2438040812f 0x58c28480c10509)) (q (w 0x12f419a40b3800e 0x35a40388c78816f 0x160c2c28ae480e3 0x2a5407f8ad08173) (w 0x652064c527195e 0xa9402240cb85a6 0x2a6206bc041013e 0x51c0098041013e))) (q (q (w 0x144454a40e99052 0x294418820d193e 0x1c04f84af0892 0x3ce086819881e3) (w 0x5641b289010d59 0x504285803c81ef 0x40c05740fb800e 0x43600381b8815f)) (q (w 0x112087c93f1cd9 0x3a2208cc9cb030e 0x7ec6578d9d0816 0x15f43b5411b8c2a) (w 0x3d4c34d411b8236 0x144c0ba411f8356 0xd3410586491322 0x317c08f8385070e)))) (q (q (q (w 0x1b8449e89a90e5e 0x110c55482550bf2 0x1404407809f087a 0x48e2b08abf116a) (w 0x24c44d486491649 0x27c55483ff0dc2 0x3aa092c8b5124e 0x1a52075c6eb0f2e)) (q (w 0x24f42fb876f18fe 0x2afc48e8197024a 0x16ec2b08449013e 0xe402084c50d06) (w 0xcfc07583e08253 0x28ac39782250682 0x1b9449e85a504c6 0x2244b7843f054a))) (q (q (w 0x243447f80531226 0x3ae04f88ad10ae 0x7c01c80410252 0x492094c28b09a2) (w 0xd32091c5610246 0x26a4362812b865e 0x17dc3708d29023e 0x48c0928aa912e2)) (q (w 0x3e455f88b5123a 0x11242b08c1f0636 0x7c01c804101d6 0x134426684c50252) (w 0x2b32075c28b00a2 0x46207ccabf013e 0xa941e48583013e 0x3e62b3877b01f2)))))))) (q (q (q (q (q (q (q (w 0xa9472e85f70299 0x27c10980f510ce 0x236447f80531226 0xe402080f9115a) (w 0x3ae00f80eb0516 0xd8c0198f4b08c1 0x1584224892f116a 0xcc34f871a81eb)) (q (w 0x23fc48b891306c6 0x189208fc8ad11b2 0xabc1c441238eee 0x48e2d78122824b) (w 0xf1401a808b0bdd 0x48c3b58a090afa 0x1dec3ba8a2b01ae 0x22e445a85170aca))) (q (q (w 0x35e457883f1156 0x48e0b880331e95 0x2b8a094c907125e 0x4de0ac8131835a) (w 0x4dc020854f1551 0xd8c41c871a826f 0x4dc46a890b0277 0x3d414580d70252)) (q (w 0xce407b40d7823e 0x3ac06b805081eb 0x39449340d7803e 0x35e402082131aea) (w 0xc6c2f487a701a2 0x144438840e5800e 0x112407280231cd6 0x2442072c5610212)))) (q (q (q (w 0x244c5548d7500da 0x22b442b890d11fe 0x39407c406d8636 0x1e9c01c804100da) (w 0x7c43b9406d8bd2 0x3ae33f802281cb 0x4240ac844901c9 0x3aa072cd7b0ac2)) (q (w 0x1f9207cc889028a 0x19fc3b784ab13ee 0x514011856715c6 0x334a07cc0f902b2) (w 0x10ac07280f9028a 0x90a036c06d0706 0x24bc0198041013e 0x158408484490067))) (q (q (w 0x1042d7876a81cb 0x2be4119857b1606 0x31541b982371166 0x274c38d80dd0f7e) (w 0x1cdc4e586e9145e 0x1dec3b787710382 0x1bcc2b2873d0dfe 0x22d428b80a90dde)) (q (w 0x229c457883f1172 0x3fc57140f98636 0x48c495412982b2 0x166094821d00b2) (w 0x8c02481311e95 0xcc0ac8059009a 0x4ec483403381f2 0xcc45588d51216))))) (q (q (q (q (w 0x35c036811f01ca 0x1d8456a4033803e 0x25bc4a184310646 0x564224892f05a6) (w 0x1366bd85610212 0x7f202cc33b0249 0xc143c481d30396 0x3960a98c55068a)) (q (w 0x2f52079c09d01e5 0x3cc072802f0042 0x28ac4e980dd00b2 0x1dc439b86e91346) (w 0x15943bd876f0eea 0x22e445a88890a2e 0x226a017c8af107e 0x145c4d68023043a))) (q (q (w 0x228444e836301da 0xc8c765405982b2 0x4140bd40dd8302 0x3740da80dd0096) (w 0x1b4026802f00b2 0x305c07980f4805f 0x159c3bd87370dd2 0x213415782ab0196)) (q (w 0x214c10e89050bca 0x12e4558363120e 0x224c02584d104a1 0x134017890b19a6) (w 0xcc00f80d700da 0x245c1938894805f 0xbc45688ff00a6 0x7c06b806d0066)))) (q (q (q (w 0xce0ff8178805f 0x27c15280451881 0x20fc4578d790082 0x7c08488b5000e) (w 0xa5c0d9821e808b 0x289c1be80b300f6 0x2442cb833501fe 0x10ec05e84491e06)) (q (w 0x35e4020809f09a2 0x7142dd82590512 0x344c048404b800e 0x10404f804b095e) (w 0x7c030802f1af2 0x337c793404b800e 0x11243018500809b 0x1662d080b680a7))) (q (q (w 0x1642d48c2107d1 0xa2402984af0122 0x12c60f84cd04b2 0x27c030857d0642) (w 0xbc0e28d790082 0x37a025c007003e 0x18a029c5110582 0x4aa02cccdf18ca)) (q (w 0x5040cb86e11352 0x164059807d144e 0xd8c2dd85c500a6 0xd402040539402) (w 0x1654029808b013e 0x2934508850a80a7 0x14c5d7860d081a 0x14e0038615014a)))))) (q (q (q (q (q (w 0xb0456e80d30629 0x4643d240638a22 0xa945a686251246 0x1124021806d813e) (w 0xd2029c5af00a6 0x5843b587790142 0x164180800a80f7 0x1ec005c041013e)) (q (w 0x2f422480a50ef2 0x46a02cc0330b8a 0x2943bc800b00f6 0x12ba005c0330b8a) (w 0x282401a80b70116 0xce00381fb0ed6 0x1b42c181191881 0x10404f8035854a))) (q (q (w 0x14c02c800b0066 0xbc025801f008a 0xe7c50889bc8017 0xbc30a800b0746) (w 0x2e003804b003e 0x263c283808b00e1 0x20c414b81630582 0xd8c064806901fe)) (q (w 0x2945008779066a 0x1c0fd86190b76 0x35a40388efc8067 0xcc03185ef0116) (w 0x58424383c5016e 0x16ec2be861903f6 0xb040264033800e 0x289c5ad404d8a22)))) (q (q (q (w 0x40403c405380aa 0x3d24059805280b3 0x10404f85bb009a 0x7c025800b0066) (w 0x1b203cc02f008a 0xcc02080790892 0x7c022802f0b5e 0x762019c00b0096)) (q (w 0xa7414c8d85127a 0xd8c0278a4700b2 0x3c0c4978053101e 0x27c18d88611236) (w 0x16608c80be80a7 0x14c01ac4490069 0x1dac02084d1013e 0x121c07040538afa))) (q (q (w 0xe7400a801900db 0x15f40298033001e 0x114017804b0016 0xa3a005c28b003e) (w 0x102019c007038a 0x20c4078892f0192 0xcc23e830100c6 0x18640fd80708097)) (q (w 0x434045809f0082 0x12c3028ee300aa 0x87423e8bc1003e 0x1b2025c007099a) (w 0xe7400a80191212 0x874019804b0746 0x12e003847d1782 0xc8438a814b0169))))) (q (q (q (q (w 0x1c42029c6150af6 0x16ec36d406d84b2 0x18c026406d80da 0x1c0b180c0809b) (w 0x31c0618047014e 0x10ec04d880f033a 0x20c073877b0ace 0x291c3f582970532)) (q (w 0x3c0c7a483631e3e 0x10404f891b125e 0x1343b3821b006a 0xc6c01c8041013e) (w 0x7c03680530046 0xbc022800b0096 0xa5c4d94039800e 0x24bc02a836300d2))) (q (q (w 0x11244fd8adc808f 0x37246e04047808e 0x22c0388c7902c6 0x18642888555008e) (w 0x3702023c00703f6 0xf4c0238ab10bb2 0xedc3b58a09078a 0x11e00385bb0772)) (q (w 0x291c14c80e71ab9 0x246c4978f0306c6 0x124733404d813e 0x12604f804d0892) (w 0xe1416889ab16c9 0x2e143ca872f0462 0xa7414c81c101ce 0xd8c1a78a470f02)))) (q (q (q (w 0x249c4978f0306b6 0x144404f88611236 0x27c01a80070092 0xe41ec80470082) (w 0xc6c029801f00da 0x114005804b0046 0xfb40704035805e 0xecc48481c5090e)) (q (w 0xe7400a8019073e 0xd400383a3001e 0x2e01780450016 0xb7432e81410f69) (w 0x1c28285cb0a12 0x6440a181b0806b 0x61201cc09902a2 0xd7c0aa81510206))) (q (q (w 0x16941be833f0682 0x244411683d7148e 0x27c152880700c2 0x215c6bc804109a2) (w 0x22b40038913121a 0x116145800b003e 0x16dc1e882c10ecd 0x3c7c14b87e30266)) (q (w 0x3a404f822d148e 0x4c48b804106c6 0x23640298911011e 0x23640364013800e) (w 0xd0c1848d1a808f 0x1234222843f0652 0x187403488588093 0x102025c61903f6))))))) (q (q (q (q (q (q (w 0x29b414b804b05c6 0x1f8c32c84830092 0x1a3457085110cba 0x1c844e98a2b14d2) (w 0x1c6c39787310e66 0x11c48b8f7306c6 0x14c48880131226 0x243446c88ad09c6)) (q (w 0xbc0058045000e 0x279426881208017 0x4e003800f0032 0x3692022c00b00a1) (w 0x1fec023ca9b020a 0x1e1c08484d10426 0x126003803108fa 0x203c54d81411dcd))) (q (q (w 0x24bc1b184d10426 0x12e003803308fa 0x134410980471025 0x11e003803308fa) (w 0x50439b82c715c5 0x84c60e8a9b0ef6 0x11f40258449008e 0xc400f8049000e)) (q (w 0x114005802f0f0e 0x1c4429c838e808f 0x197428187708097 0x13628880d915ba) (w 0x1c37d830d0a11 0x86c203817e80c7 0x18c241860d0a82 0x1e1c2f38097009a)))) (q (q (q (w 0x22244508363113a 0x2482026cd550c32 0x21f41ad85af07b2 0xe4571810b059e) (w 0x147c291803508d2 0x36342f28dab0a22 0xd8c41d8897009a 0x1e1c44e804b1142)) (q (w 0x186404c809d1112 0x8c6be809f0082 0x21c6c640359af6 0x22841b180350af6) (w 0x22243c3889d0096 0x11c011801f0cfe 0xd6022800b005e 0x222444d8d751871))) (q (q (w 0x6c09340399126 0x12e2658022808f 0x11c03280390cfe 0x1a3201cc0070036) (w 0xbf432e822300d6 0xdac2bd800d0b86 0x274c4d481471e5e 0x206c04f8c9f0dc2)) (q (w 0x393c28d400d9112 0x13743ea889d1ca2 0x22840d786290706 0x8c33f80bb001a) (w 0x1b5c0c180410996 0x6c09380390036 0xb7c1b480f6801b 0x7a42a6835112fe))))) (q (q (q (q (w 0x1d4c0dd832503d6 0x1b8437286d11352 0xb646c2809f045a 0x159c71685608073) (w 0x1d4c3b7854d008f 0x1360cc86e5127a 0x250c3e78c450fc1 0x307402380ac80c7)) (q (w 0x18c49e876f0ace 0x1864212804d0126 0x3401d80390082 0x2faa01cc21d05b2) (w 0x204c40781590a2e 0x6c2688251100e 0xe401081050076 0x344388800d05b2))) (q (q (w 0x361473e80408073 0x20743bd81a30dd2 0x136c3eb8a971c5a 0x1c4445c88ab0a2e) (w 0x11e00688ad01a2 0x11c08284d10ff5 0x1fe201cc0eb0072 0x10415687d5010a)) (q (w 0x22846ba8eb719de 0x87437987111136 0x9ec44984a501a2 0x11e00d883b1112) (w 0x16c076832d1141 0x223c44a80470046 0xe400d88891126 0x11e33e8039801a)))) (q (q (q (w 0x18442da8bb10fa9 0x6c21d8d7b0896 0xe40238024809b 0x17bc40740398036) (w 0x13441e280b1100e 0xcc10984c108da 0x444082802308fa 0x1e1c00680ff0042)) (q (w 0x35e4020809f0036 0x86003867d0072 0x22b448b8bbb1aa5 0x3c0c7778a44808f) (w 0x2c4023810d0092 0x2a6c236803b0282 0xcc10985770af6 0x1e3c385847d034e))) (q (q (w 0x1b8437280231352 0x27c01081990cfe 0x10400d8787001a 0x1c33e80391af2) (w 0x8400d80248043 0x10404f8d7c804b 0xc4011804d1af2 0xe40108895004a)) (q (w 0x36003801b001a 0x1c21084d90775 0x962f483708043 0xce349829b0f45) (w 0x2a6a01cc0070a15 0x1c5e04041800e 0x1260038d4e808f 0x205a026c00701c5)))))) (q (q (q (q (q (w 0x1c20e405b800e 0x1e00380ce80c7 0x3132034c2750fa1 0x19fc468406b95f6) (w 0x228c01a88ac80db 0x3f44894071801a 0x1ee1dc845680f3 0x1f62f2837307c1)) (q (w 0x18418d88910065 0x132c20140338cfa 0x1c4042c31b0107 0x1c4450c86be80e3) (w 0x11342e38434810f 0x22e1a48ae1012a 0x242047c00d0069 0x96019867d004a))) (q (q (w 0x13440a0846f0ff9 0x3445e8301000e 0xf428b806a800f 0x3cdc0a780071182) (w 0x231c33e831b1392 0x230c01288cd00c2 0xce0478007801a 0x201c020814101b5)) (q (w 0xbc23e84d10426 0x236448b89eb007e 0x19f418d800d0066 0x214003802500e2) (w 0x24ac04587ee800f 0xbe147811c804b 0x1ea003c2d9000d 0x25bc3804033877a)))) (q (q (q (w 0x3402b40418332 0x1ae185807c80af 0x1c00680451115 0x222c01a8894808b) (w 0x43201ac007001a 0x19c0b9407188fa 0x3ec01c85a505f6 0x211405984090366)) (q (w 0x2324086847f00ae 0x86c12c88c3013e 0x3445e80610066 0x19e0ff8e268067) (w 0x133426883210066 0x34022819b09f6 0x2302019c0610afa 0xf6006803d07ce))) (q (q (w 0x179402ec05d10f9 0xf401988cd00f7 0x3cdc0cd809f1afa 0x210c46488c3118e) (w 0x2c0308045001a 0x8a019c00d008a 0x27c6be803d00e2 0x232446188c71e6e)) (q (w 0xd4030800d0016 0x327a005c0430066 0x27c40d8361021e 0x3444588890056) (w 0x24f43ac4033800e 0x39b4525872f045a 0x19ec0254035854a 0x132c005403d8016))))) (q (q (q (q (w 0x12e0298064808b 0x1ff402b8aaf103d 0x34a029c00d1146 0xb9a032c00d0e22) (w 0x14c736872f127a 0x4e426c83bb00ca 0x12c022802300c6 0xf400580430066)) (q (w 0x261c1fc803880a7 0xbec617899f0282 0x1f6402b88c7089a 0x138c005855f1146) (w 0xe604f800d07e6 0x1d5c3d2870b0115 0x1f5c45981190dca 0x15e04f88af034a))) (q (q (w 0x1f2c08c875702b9 0x1c671a85751012 0x1cbc60d87110049 0x24f4515870b0ea6) (w 0x27c02b80710dca 0x136426e83bb004b 0x3402983f30072 0xf402580450046)) (q (w 0xe600580430066 0x27c46081bf118d 0x14e003800d1146 0x34069823500c9) (w 0x694720803480cb 0x194736872f127a 0x8c03184dd09b2 0x12c01c8053008a)))) (q (q (q (w 0x10c01e800b0066 0x15c2c58040806b 0x1d2020c09f054a 0x13740128041046a) (w 0xa9401a809f09b2 0x8c025803900a6 0x10c019803d008a 0x6ac4bf40258016)) (q (w 0xa6414e80630006 0xdf4368829f18be 0x249c4d4870b0e5e 0x1b84372893d1e06) (w 0x19ec08385750096 0x132c26e8023101e 0x246c003889d0016 0x27c45a800d1192))) (q (q (w 0x23b2001c0250086 0x19ec52f87a306c6 0x132c011806111c2 0x22f445388e50146) (w 0xe8c1d0839d111e 0x1c006800b0006 0x1e1a38003803e 0xa005c1690005)) (q (w 0xd54001400d82ca 0x961ac80028047 0xa019c00702b5 0x8fc001403585ee) (w 0xf631a80028073 0xa020c6730005 0xbfc00140458092 0x12e1bd80028093))))))))) (q (q (q (q (q (q (w 0xa029cdad0005 0x13400140578f1a 0x18e6338002809b 0xa032ca390005) (w 0x16c001406980d2 0x1e00380a880b7 0xa038c3fd0005 0x784001402d805a)) (q (w 0x1f6101800280eb 0xe1a001c0110005 0xac40d88a106ea 0x132c72740119116) (w 0x6d40038cd28117 0x19fc0048894800f 0xfa004c0bd007e 0xf042504007800e))) (q (q (w 0x72c0e9408f893e 0xae414140938f12 0x25e0fb8070812b 0x19402580671089) (w 0x2fc37481970282 0x230c27d80970036 0x84a025c01b013e 0x19e12c80659842)) (q (w 0x8a04cc8911caa 0x3140eb802d0072 0x39a41e287c9008e 0x224472a80991c8a) (w 0x1d5c3bd8c1d1222 0x14c2be84cd0642 0xa9404f860f0086 0x10c028804b0086)))) (q (q (q (w 0x23cc02c402d80c2 0xa9404f867b11e2 0x144025802d0073 0x19c280402d8086) (w 0x3d4c03240479122 0x249c3b48c191062 0x9ac012404b920e 0x65c7a981410d36)) (q (w 0x12c6ca86e91062 0x249c2668047120e 0x15f419088910a02 0x27c03080511482) (w 0x9601689130086 0x210c463807b1185 0xb6252801b119a 0x79c1408e0d0e19))) (q (q (w 0x11e152809f00e2 0xa944f9806b136d 0x12c0f380708097 0x244448b81190f4a) (w 0xa940238857121a 0x13ea016c09f005a 0x14400d802d0072 0xb601280610086)) (q (w 0xe6489891b03dd 0x1540c6873f1e85 0x114059808108ea 0x1404347851118ca) (w 0xe435983030cc2 0x24f40cb8141099a 0x218448d83850e5e 0xa7414c83f3012e))))) (q (q (q (q (w 0x1f1c021801b1192 0x11649789130ef6 0x1143308979120d 0x1f1c01c8b470d66) (w 0x24bc430891b0ef6 0x232414e82991226 0x44a022c0430036 0x18c01982230002)) (q (w 0xd12000c31b09c6 0x448380170052 0x1b5437b876f13ee 0x3346308c570072) (w 0x6640cb836f168e 0x1ba455983851ebe 0x246c02287371396 0xa74489892f10c2))) (q (q (w 0x6021801b1192 0x1dec37480af0331 0x203c19f807718c2 0x7fc3bc804f09a2) (w 0xa74000807100a6 0x218448d80430532 0x244c00d88c9125e 0x2d1c1a082da8003)) (q (w 0x9c39783870712 0x408c877b0072 0x24bc430891b0086 0x27c520801b1192) (w 0x10c0288025005a 0x124034400180c2 0x132c27d401780ea 0x9602880010036)))) (q (q (q (w 0x1e2c32f8b470d19 0x10fc7398209000a 0xb8c0258ef3088a 0x23dc47e884f0bca) (w 0x1e943e3806f0996 0x94152867b0c1e 0x25c00b831b013e 0x10c02880610002)) (q (w 0x600f80010452 0xa6414e80770859 0x16397876f03de 0x4f40f6822f0505) (w 0x25200bc1030dfa 0xa7462b86f703da 0x9419f8c52804b 0x5c0f7877b0e6e))) (q (q (w 0x36140668103053a 0x27c002893d032e 0x1fa002c0051296 0x5e46187fd1e6e) (w 0x40178f370acd 0x222c7b6893d0ede 0x5a012c0430ffa 0x230c012803f003e)) (q (w 0x181446040178086 0x16d413e8b791c5a 0x159c21d8f370c22 0x400b88cd1392) (w 0x24f43b780611186 0x10c3fe888b1eda 0xa940438072802f 0x27c000802f0006)))))) (q (q (q (q (q (w 0x414740258086 0x10ec0558d7a804f 0x27c44a80371afa 0x9401f8e4f0cfe) (w 0x224a012c0170086 0x22540188d7b0e9e 0xa9407e889b1142 0x10c04f80010006)) (q (w 0x224c3bd8e2c8053 0x228444a80310232 0x114c14b8135112e 0xa4021809f0002) (w 0x57c02680d48053 0x184014402d863a 0x1da014c025002e 0xdf43b78341044e))) (q (q (w 0x664002893d142a 0x225c04f87f9112a 0x6d46c6867f1076 0x94014803f1c9e) (w 0x1600b804300c2 0x150c38840178996 0x81a012c00104e6 0x6d40088675052e)) (q (w 0x206c49e872f004a 0x19fc04f802b0332 0x5c01f8e4f1392 0x1f2002c0050086) (w 0xb8a002c0050002 0x27c086401190de 0x1c4401380d0802f 0x96002805f0002)))) (q (q (q (w 0xfe430285110ce1 0x10c04f800111ba 0x198c1088092804f 0x2e84534812d025e) (w 0x1d1c16a852901de 0x9c17283cd0e8a 0x243448b8f73003a 0x4344148859082a)) (q (w 0x504006800b0426 0x6c016805b08fa 0x1b8c36686e113a6 0x1b9438581871456) (w 0xc252803b1b0a 0x10c04f80910c22 0x4002802500c2 0x1e2415085b2801b))) (q (q (w 0xc44227834f0c46 0x28ac60480b90892 0x361449e876f0dca 0x8a00ec5e5020a) (w 0x88c4148041011e 0x2aec2e682e10aee 0x7472288ff04b6 0xc006854d0bca)) (q (w 0x40488611004a 0x1d4c370878f013e 0x4140218d850dca 0x100c00280610076) (w 0x6c04180050036 0x129402e400d800a 0x6c20180430fe6 0x224201401d800a))))) (q (q (q (q (w 0x203440785e5003a 0x9400d800d1026 0x14048861100c2 0x112403f805c801b) (w 0x2d5200ec83b0086 0x36143ea86e5054e 0xb84449808b0042 0x7444a802b1036)) (q (w 0x228444d889d0bca 0x1844006809f0ff2 0x10c03080250036 0x232002c0050122) (w 0x12006c0050002 0x864e4801d89a2 0x11f400180170085 0x10c03c84030002))) (q (q (w 0x42001c021003e 0x227400688a11af6 0x222c00f80431136 0xe0308003112a) (w 0x1c4435f84291e55 0x1a006c001000a 0xe0068003003a 0x15e4111800b00ad)) (q (w 0x3fc08b81e70da2 0xd4002833300e2 0x16c0008043013e 0x12142ce8090800f) (w 0xccc0388dd9022a 0x40038035000a 0x12000c0610006 0x3a34000c00109ba)))) (q (q (q (w 0x6c0044003800a 0x7c001801d0002 0xe8c000c00509ba 0x1600780008007) (w 0x2003c3a10001 0x540004009873a 0x3600c80008017 0xc00080a30025)) (q (w 0x28c447806d0012 0x19fc00988d0801f 0x22f2008c0010636 0x44447801b008e) (w 0x34000877911b2 0x2342002c0050016 0xf433d80010996 0x40028085111e))) (w 0x400780070006 0xf80030012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h39 h59 h79 h92 h94 h95 h108 h115 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576232 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3927,(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,(R u39 Z1867 39),Z2795⟩,⟨⟨Z287,Z4029,Z287,Z287⟩,(R (R Z1154 u31 31) u55 55),Z2106,(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨⟨(R u15 Z513 15),Z4125,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1286,Z2317,Z3521⟩,⟨(R Z695 u16 16),Z1617,(R u34 (R u18 Z2551 18) 34),Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1021 u92 92),(R u98 Z1938 98),(R Z2882 u55 55)⟩,⟨⟨Z329,Z4049,Z329,Z329⟩,Z1189,(R u98 Z2161 98),(R u127 Z3260 127)⟩,⟨⟨(R Z559 u79 79),Z4148,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u59 Z1350 59),Z2342,Z3589⟩,⟨Z816,(R u98 (R u65 Z1694 65) 98),(R u115 Z2639 115),Z3830⟩⟩,⟨⟨⟨Z150,Z3986,Z150,Z150⟩,Z1058,(R u39 Z2015 39),Z2921⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,Z1217,(R Z2222 u123 123),Z3366⟩,⟨Z618,Z1411,Z2368,Z3639⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R u124 Z2691 124),Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4009,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),(R Z2058 u103 103),Z2972⟩,⟨⟨(R u65 Z446 65),Z4094,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,(R u108 Z2271 108),Z3462⟩,⟨Z652,Z1503,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3733⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),(R Z2752 u125 125),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3932,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),Z1887,Z2802⟩,⟨⟨(R Z296 u66 66),Z4034,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1161,Z2115,Z3197⟩,⟨⟨(R u15 Z524 15),Z4130,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u18 Z1297 18),(R Z2325 u125 125),Z3538⟩,⟨(R Z720 u94 94),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u98 Z1948 98),Z2898⟩,⟨⟨Z353,Z4054,Z353,Z353⟩,Z1196,(R u59 Z2186 59),Z3319⟩,⟨⟨Z568,Z4159,Z568,Z568⟩,(R u59 Z1361 59),Z2348,Z3596⟩,⟨Z820,(R u34 Z1721 34),(R (R u115 Z2644 115) u123 123),Z3848⟩⟩,⟨⟨⟨Z173,Z3990,Z173,Z173⟩,Z1065,(R u39 Z2019 39),(R u59 Z2928 59)⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,Z1224,(R u108 Z2254 108),Z3417⟩,⟨(R u15 Z622 15),Z1455,Z2374,Z3651⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1753 39),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4015,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),Z2064,(R u124 Z2994 124)⟩,⟨⟨(R u65 Z452 65),Z4098,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,Z2294,Z3467⟩,⟨Z664,Z1509,(R u108 Z2462 108),Z3741⟩,⟨Z922,(R u108 (R u98 Z1827 98) 108),Z2762,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3937,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z984 18),(R Z1901 u103 103),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R u15 Z308 15),Z4039,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1179 u95 95),(R u108 (R u98 Z2145 98) 108),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u15 Z531 15),Z4136,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u18 Z1306 18),Z2329,Z3553⟩,⟨(R u15 Z735 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u115 Z2621 115),Z3806⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R u39 Z1962 39),(R Z2907 u128 128)⟩,⟨⟨Z381,Z4058,Z381,Z381⟩,Z1202,(R u108 Z2198 108),Z3327⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4166,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2358,Z3615⟩,⟨(R Z825 u79 79),(R u98 Z1730 98),Z2666,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3996,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1074,Z2031,Z2958⟩,⟨⟨(R u1 Z421 1),Z4082,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,(R u124 (R u108 Z2259 108) 124),Z3445⟩,⟨(R u15 Z630 15),(R (R Z1473 u31 31) u61 61),Z2378,Z3682⟩,⟨(R u18 Z898 18),Z1781,Z2729,Z3899⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2083,(R u124 Z3003 124)⟩,⟨⟨(R Z484 u2 2),Z4115,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1268,(R (R Z2302 u47 47) u61 61),Z3493⟩,⟨Z671,Z1514,(R u108 Z2474 108),Z3759⟩,⟨Z949,(R u98 Z1837 98),Z2781,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),(R u34 Z1924 34),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4043,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1184,(R u108 (R u98 Z2154 98) 108),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z547,Z4144,Z547,Z547⟩,(R (R Z1337 u92 92) u94 94),Z2333,Z3575⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u115 Z2630 115),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2912⟩,⟨⟨Z394,Z4064,Z394,Z394⟩,Z1213,(R u108 Z2205 108),Z3337⟩,⟨(R u108 Z604 108),Z1395,Z2363,Z3620⟩,⟨Z830,(R u98 Z1736 98),(R u115 Z2680 115),Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4000,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),Z2054,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4086,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1233,(R u124 (R u108 Z2266 108) 124),Z3452⟩,⟨(R u15 Z634 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u127 Z2414 127),Z3703⟩,⟨(R u82 Z903 82),Z1799,Z2742,Z3903⟩⟩,⟨⟨⟨Z275,Z4024,Z275,Z275⟩,Z1135,Z2096,Z3016⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,Z1277,Z2309,Z3500⟩,⟨Z681,Z1520,(R Z2512 u51 51),Z3763⟩,⟨Z960,Z1852,Z2788,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3929,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u39 Z1868 39),Z2799⟩,⟨⟨Z288,Z4030,Z288,Z288⟩,(R (R Z1155 u31 31) u55 55),Z2109,(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨(R u15 Z517 15),Z4126,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1288,Z2320,Z3524⟩,⟨Z701,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3948,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u98 Z1942 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z332,Z4050,Z332,Z332⟩,Z1190,(R u98 Z2163 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4151,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u59 Z1351 59),Z2343,Z3591⟩,⟨Z817,(R u98 (R u65 Z1695 65) 98),(R (R u115 Z2641 115) u123 123),Z3831⟩⟩,⟨⟨⟨Z159,Z3987,Z159,Z159⟩,Z1059,(R u39 Z2016 39),Z2922⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,Z1218,(R u108 Z2250 108),Z3373⟩,⟨(R u15 Z619 15),(R Z1416 u60 60),Z2369,Z3641⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),(R u124 Z2693 124),Z3877⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4010,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),(R Z2059 u103 103),Z2984⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,Z2276,Z3463⟩,⟨Z653,Z1504,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3735⟩,⟨(R u82 Z914 82),(R u34 Z1815 34),Z2753,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),Z1888,Z2804⟩,⟨⟨Z300,Z4035,Z300,Z300⟩,Z1162,(R u34 Z2125 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u15 Z525 15),Z4132,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u18 Z1299 18),(R Z2326 u125 125),Z3540⟩,⟨(R Z721 u94 94),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u98 Z1949 98),Z2901⟩,⟨⟨Z369,Z4055,Z369,Z369⟩,Z1197,(R u59 Z2190 59),Z3321⟩,⟨⟨Z573,Z4161,Z573,Z573⟩,(R Z1362 u31 31),Z2351,Z3602⟩,⟨Z821,(R u34 Z1724 34),(R (R u115 Z2645 115) u123 123),Z3849⟩⟩,⟨⟨⟨Z184,Z3991,Z184,Z184⟩,Z1069,(R u39 Z2020 39),Z2946⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,(R u124 (R u108 Z2255 108) 124),Z3427⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),Z2375,Z3654⟩,⟨(R u18 Z890 18),(R u39 Z1764 39),(R (R Z2722 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2065,(R u124 Z2995 124)⟩,⟨⟨Z459,Z4101,Z459,Z459⟩,Z1264,(R (R Z2297 u47 47) u61 61),Z3488⟩,⟨(R Z665 u79 79),Z1510,(R u108 Z2466 108),Z3745⟩,⟨Z934,(R u98 Z1828 98),Z2768,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R Z1904 u103 103),(R u127 Z2841 127)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4040,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R Z1180 u95 95),(R u98 Z2148 98),Z3220⟩,⟨⟨Z536,Z4137,Z536,Z536⟩,(R u82 Z1322 82),Z2330,Z3560⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1659,(R u115 Z2623 115),Z3808⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2909 u128 128)⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,Z1210,(R u108 Z2200 108),Z3328⟩,⟨(R (R Z591 u16 16) u44 44),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2359,Z3617⟩,⟨(R Z826 u79 79),(R u98 Z1731 98),(R (R Z2671 u51 51) u60 60),Z3856⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3997,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1075,Z2051,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4083,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1229,(R u124 (R u108 Z2261 108) 124),Z3446⟩,⟨(R u15 Z631 15),Z1490,Z2379,Z3684⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 Z1782 115),Z2730,Z3900⟩⟩,⟨⟨⟨Z249,Z4020,Z249,Z249⟩,(R Z1126 u94 94),Z2088,(R u124 Z3004 124)⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,Z1271,Z2303,Z3495⟩,⟨Z677,Z1515,(R u108 Z2479 108),Z3760⟩,⟨(R u115 Z950 115),(R u98 Z1838 98),Z2782,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3944,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1008 82),(R u98 Z1932 98),Z2859⟩,⟨⟨(R u15 Z317 15),Z4045,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1186,(R u108 (R u98 Z2157 98) 108),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,Z1341,Z2335,Z3579⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u115 Z2632 115),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,Z2011,(R u59 Z2914 59)⟩,⟨⟨Z399,Z4065,Z399,Z399⟩,Z1214,Z2207,Z3339⟩,⟨(R u108 Z606 108),Z1399,Z2364,Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R u124 (R u115 Z2681 115) 124),Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4003,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2055,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4089,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1234,(R u108 Z2267 108),Z3456⟩,⟨Z643,(R (R Z1499 u95 95) u125 125),(R u127 Z2420 127),Z3716⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R Z2747 u125 125),Z3904⟩⟩,⟨⟨⟨Z277,Z4025,Z277,Z277⟩,(R Z1150 u31 31),Z2100,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z509 u66 66),Z4121,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,Z2311,Z3505⟩,⟨Z690,Z1525,(R u115 Z2525 115),Z3764⟩,⟨(R u115 Z961 115),(R u39 Z1854 39),Z2789,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3930,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z971 18),Z1877,Z2800⟩,⟨⟨Z293,Z4031,Z293,Z293⟩,Z1156,Z2112,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4128,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1290 18),(R Z2323 u125 125),Z3525⟩,⟨(R Z718 u94 94),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u98 Z1943 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4051,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1191,Z2170,Z3317⟩,⟨⟨(R Z564 u79 79),Z4152,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u59 Z1356 59),Z2344,Z3594⟩,⟨Z818,(R u34 Z1714 34),(R (R u115 Z2642 115) u123 123),Z3832⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3988,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1063,(R u39 Z2017 39),(R u59 Z2926 59)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,Z1222,(R u124 (R u108 Z2252 108) 124),Z3397⟩,⟨(R u15 Z620 15),(R Z1418 u60 60),Z2370,Z3644⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2700,Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),(R Z2061 u103 103),(R Z2989 u60 60)⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,Z2281,Z3464⟩,⟨Z654,Z1506,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3738⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1824 u44 44),Z2755,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),Z1898,Z2805⟩,⟨⟨(R u15 Z302 15),Z4036,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1177 u95 95),(R u34 Z2134 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u15 Z529 15),Z4133,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u18 Z1303 18),(R Z2327 u125 125),Z3542⟩,⟨(R Z722 u94 94),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3801⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u98 Z1950 98),Z2904⟩,⟨⟨(R Z377 u16 16),Z4056,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1199,(R (R Z2192 u44 44) u47 47),Z3323⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4162,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1381,Z2356,Z3613⟩,⟨Z822,(R u34 Z1726 34),(R (R u115 Z2646 115) u123 123),Z3850⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3992,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1070,(R u39 Z2021 39),Z2947⟩,⟨⟨(R u1 Z417 1),Z4078,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,(R u124 (R u108 Z2257 108) 124),Z3434⟩,⟨Z626,(R (R Z1470 u31 31) u61 61),Z2376,Z3670⟩,⟨(R u18 Z893 18),(R Z1770 u51 51),(R (R Z2724 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4017,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2070,Z2997⟩,⟨⟨Z460,Z4102,Z460,Z460⟩,Z1265,(R (R Z2299 u47 47) u61 61),Z3489⟩,⟨(R Z666 u79 79),Z1512,(R u108 Z2468 108),Z3756⟩,⟨(R Z941 u51 51),(R u98 Z1829 98),Z2776,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3941,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),Z1905,(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R u39 Z310 39),Z4041,(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1181 u95 95),(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,(R u82 Z1323 82),Z2331,Z3561⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u115 Z2624 115),Z3809⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2910 u128 128)⟩,⟨⟨Z388,Z4061,Z388,Z388⟩,Z1211,(R u108 Z2201 108),Z3333⟩,⟨(R u108 Z595 108),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2361,Z3618⟩,⟨(R Z827 u79 79),(R u98 Z1732 98),(R u124 (R u115 Z2678 115) 124),Z3857⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z2052,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4084,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1231,(R u108 Z2262 108),Z3447⟩,⟨(R u15 Z632 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2381,Z3686⟩,⟨(R u82 Z901 82),(R u115 Z1792 115),Z2733,Z3901⟩⟩,⟨⟨⟨Z261,Z4021,Z261,Z261⟩,Z1129,Z2091,(R u124 Z3007 124)⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,Z1273,Z2306,Z3496⟩,⟨Z679,Z1516,(R Z2485 u128 128),Z3761⟩,⟨Z951,(R u108 (R u98 Z1839 98) 108),Z2783,Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4046,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1187,(R u108 (R u98 Z2158 98) 108),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,(R u59 Z1345 59),Z2339,Z3581⟩,⟨Z814,(R u98 (R u65 Z1689 65) 98),(R u115 Z2633 115),Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u39 Z2013 39),(R u59 Z2915 59)⟩,⟨⟨Z400,Z4066,Z400,Z400⟩,Z1215,Z2211,Z3341⟩,⟨(R u108 Z609 108),Z1400,Z2365,Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u124 (R u115 Z2682 115) 124),Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4007,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),Z2056,Z2965⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,(R u124 (R u108 Z2268 108) 124),Z3458⟩,⟨Z650,Z1501,(R (R Z2430 u79 79) u103 103),Z3719⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R Z2748 u125 125),Z3905⟩⟩,⟨⟨⟨Z281,Z4026,Z281,Z281⟩,(R (R Z1151 u31 31) u55 55),Z2102,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z510 u66 66),Z4123,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1282,Z2313,Z3506⟩,⟨(R Z692 u16 16),Z1526,Z2539,Z3765⟩,⟨(R u115 Z962 115),(R u39 Z1855 39),Z2793,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3931,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),Z1886,Z2801⟩,⟨⟨(R Z294 u66 66),Z4033,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1158,Z2114,Z3177⟩,⟨⟨(R u15 Z519 15),Z4129,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u18 Z1293 18),Z2324,Z3536⟩,⟨Z719,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u98 Z1944 98),Z2897⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4052,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1192,(R u59 Z2184 59),Z3318⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R u59 Z1357 59),Z2345,Z3595⟩,⟨Z819,(R u34 Z1720 34),(R u115 Z2643 115),Z3847⟩⟩,⟨⟨⟨Z172,Z3989,Z172,Z172⟩,Z1064,(R u39 Z2018 39),(R u59 Z2927 59)⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,Z1223,(R u108 Z2253 108),Z3399⟩,⟨(R u15 Z621 15),Z1447,Z2371,Z3649⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1751 39),Z2710,Z3879⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),(R Z2062 u103 103),(R u124 Z2992 124)⟩,⟨⟨(R u65 Z450 65),Z4097,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1260,Z2285,Z3465⟩,⟨Z663,Z1507,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3739⟩,⟨Z917,(R u98 Z1826 98),Z2757,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3936,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),(R Z1900 u103 103),(R u127 Z2834 127)⟩,⟨⟨(R u15 Z305 15),Z4037,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1178,(R u34 Z2137 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u15 Z530 15),Z4134,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u18 Z1305 18),(R Z2328 u125 125),Z3543⟩,⟨(R Z723 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,Z1955,(R Z2906 u128 128)⟩,⟨⟨(R Z378 u16 16),Z4057,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1200,(R u108 Z2197 108),Z3325⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4164,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R (R Z1388 u92 92) u95 95),Z2357,Z3614⟩,⟨Z823,(R u34 (R Z1729 u2 2) 34),Z2647,Z3852⟩⟩,⟨⟨⟨Z194,Z3995,Z194,Z194⟩,Z1072,Z2028,Z2948⟩,⟨⟨(R u1 Z420 1),Z4081,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,(R u108 Z2258 108),Z3439⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2377,Z3680⟩,⟨(R u18 Z896 18),(R u115 Z1780 115),(R (R Z2726 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4018,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2076,Z2998⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,Z1267,(R (R Z2300 u47 47) u61 61),Z3491⟩,⟨(R Z670 u79 79),Z1513,(R u108 Z2472 108),Z3758⟩,⟨Z948,(R u108 (R u98 Z1836 98) 108),Z2778,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),(R u34 Z1916 34),(R u127 Z2847 127)⟩,⟨⟨(R u15 Z314 15),Z4042,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1182,(R u98 Z2152 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,(R u82 Z1334 82),Z2332,Z3572⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u115 Z2627 115),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3981,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨Z393,Z4062,Z393,Z393⟩,Z1212,(R u108 Z2203 108),Z3335⟩,⟨(R u108 Z598 108),(R (R Z1393 u95 95) u123 123),Z2362,Z3619⟩,⟨(R Z828 u79 79),(R u98 Z1735 98),(R u115 Z2679 115),Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3999,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),Z2053,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4085,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1232,(R u124 (R u108 Z2265 108) 124),Z3451⟩,⟨(R u15 Z633 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u127 Z2411 127),Z3688⟩,⟨(R u82 Z902 82),(R Z1794 u103 103),Z2736,Z3902⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4023,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1130,Z2093,Z3010⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,Z1274,Z2307,Z3498⟩,⟨Z680,Z1519,Z2488,Z3762⟩,⟨(R u115 Z952 115),(R u98 Z1841 98),Z2787,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3946,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),(R u98 Z1937 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4047,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1188,(R u98 Z2160 98),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,Z1349,Z2341,Z3582⟩,⟨Z815,(R u98 (R u65 Z1692 65) 98),(R u115 Z2636 115),Z3829⟩⟩,⟨⟨⟨Z146,Z3985,Z146,Z146⟩,Z1057,(R u39 Z2014 39),(R u59 Z2916 59)⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,Z1216,Z2214,Z3351⟩,⟨(R Z612 u92 92),Z1406,Z2367,Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R u124 Z2690 124),Z3874⟩⟩,⟨⟨⟨Z218,Z4008,Z218,Z218⟩,(R u18 Z1088 18),Z2057,Z2971⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,(R u124 (R u108 Z2269 108) 124),Z3460⟩,⟨Z651,Z1502,Z2435,Z3724⟩,⟨(R u82 Z910 82),(R u34 Z1803 34),(R Z2750 u125 125),Z3907⟩⟩,⟨⟨⟨Z282,Z4027,Z282,Z282⟩,(R (R Z1153 u31 31) u55 55),Z2103,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,Z1285,Z2315,Z3519⟩,⟨(R Z694 u16 16),Z1606,Z2541,Z3767⟩,⟨(R u115 Z963 115),(R u39 Z1866 39),Z2794,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
