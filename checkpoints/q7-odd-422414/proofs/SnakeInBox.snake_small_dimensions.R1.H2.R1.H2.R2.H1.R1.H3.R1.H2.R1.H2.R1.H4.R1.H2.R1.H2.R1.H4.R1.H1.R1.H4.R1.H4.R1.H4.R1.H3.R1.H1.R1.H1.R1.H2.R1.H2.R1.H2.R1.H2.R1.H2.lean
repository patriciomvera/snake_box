import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (lf 12416589993) (lf 12322848423038629232654) (lf 132507057873069)) (node (node (lf 43432789794827) (lf 136350046027806) (lf 43432789794827) (lf 43432789794827)) (lf 1466419) (lf 7852433491) (lf 136905574121688)) (node (node (lf 118207768879251) (lf 133054732320846) (lf 118207768879251) (lf 118207768879251)) (lf 1414162721943142426) (lf 136903761928345) (lf 3408175)) (node (lf 1288081172555055118) (lf 963883583378350214) (lf 1892455) (lf 3490139))) (node (node (node (lf 4765048839) (lf 133050571571216) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 53331750395921) (lf 132507057660081)) (node (node (lf 10035389090457605750792) (lf 15436374118) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133602945163411) (lf 52232775720983) (lf 8657969249)) (node (node (lf 48929945329673) (lf 136354072559706) (lf 48929945329673) (lf 48929945329673)) (lf 4094009373) (lf 15101288653) (lf 3391803)) (node (lf 86871888822416) (lf 14027399305) (lf 66528037642343) (lf 3506535))) (node (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 15906218155) (lf 132505178579089) (lf 134706483716275)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 972895731106496662) (lf 3383707)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 175930450870320) (lf 6510338135) (lf 3227973)) (node (lf 1417379) (lf 129206509478091) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 13624369291) (lf 133051376877596) (lf 13624369291) (lf 13624369291)) (lf 401453) (lf 120410953392339) (lf 136905641320629)) (node (node (lf 47830433718291) (lf 13825065027) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297257) (lf 66526963769369) (lf 3440927)) (node (lf 102815008776331) (lf 56630687948871) (lf 1843417) (lf 3162451)) (node (lf 127005875314855) (lf 1679563) (lf 130307900334251) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 114363102478534) (lf 16175177901)) (node (node (lf 5301723143) (lf 12483584058) (lf 5301723143) (lf 5301723143)) (lf 63225475784723) (lf 1745107) (lf 136904768684216)) (node (node (lf 118207768879239) (lf 14362124374) (lf 118207768879239) (lf 118207768879239)) (lf 103916399583387) (lf 52232909905947) (lf 3522863)) (node (lf 1302671) (lf 5436416071) (lf 1612345848116297766) (lf 3440993))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (lf 1053944578930204834) (lf 62128917192721) (lf 1085497268139327664)) (node (node (lf 11879456909) (lf 16107462768) (lf 11879456909) (lf 11879456909)) (lf 8929061900174174208146) (lf 12617996333166656897094) (lf 3187075)) (node (node (lf 1261056275853246472) (lf 131956428636256) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 12685107357) (lf 1794253) (lf 3522875)) (node (lf 123155772539024) (lf 8560262142083443769480) (lf 66527500754985) (lf 3309929))) (node (node (node (lf 1812062219) (lf 10469269532) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 8265082710607389065360) (lf 134156727894194)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 170427993604118) (lf 53332287348821) (lf 3490065)) (node (node (lf 50029859659787) (lf 136355548954736) (lf 50029859659787) (lf 50029859659787)) (lf 680003) (lf 6376087631) (lf 3211591)) (node (lf 1482925) (lf 120410416439435) (lf 1117024664621465768) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 100066161770526) (lf 42333143965709) (lf 42333143965709)) (lf 401425) (lf 120410819158163) (lf 16712114357)) (node (node (lf 30238247673863) (lf 15435874371) (lf 30238247673863) (lf 30238247673863)) (lf 833265998702641304) (lf 119311441764505) (lf 3178789)) (node (lf 120409073868939) (lf 98531217785703672605851654) (lf 63229100089443) (lf 3391829)) (node (lf 1035927981128999074) (lf 1941709) (lf 129758144512170) (lf 3506553)))) (node (node (node (node (lf 89070240874630) (lf 113259361976336) (lf 89070240874630) (lf 89070240874630)) (lf 3959791659) (lf 113813011087502) (lf 62129722695729)) (node (node (lf 113809185431687) (lf 14362001443) (lf 113809185431687) (lf 113809185431687)) (lf 63225878437907) (lf 16443449557) (lf 2007229)) (node (node (lf 118209782145171) (lf 133055269191766) (lf 118209782145171) (lf 118209782145171)) (lf 846779546229620890) (lf 1558297154224275482) (lf 3391797)) (node (lf 15100797085) (lf 7047159881) (lf 128108608413863) (lf 3539297))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 114912858316945) (lf 1990771)) (node (node (lf 1812127763) (lf 16644333688) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 12617996332616565440534) (lf 3285391)) (node (node (lf 1269787) (lf 15704342629) (lf 1269787) (lf 1269787)) (lf 1532087) (lf 15101239453) (lf 3408193)) (node (lf 417827) (lf 58829979639883) (lf 108807456308923179341512744) (lf 3441003))) (node (node (node (lf 5033385995) (lf 113260167282716) (lf 5033385995) (lf 5033385995)) (lf 3288686607) (lf 63227623530515) (lf 66528306159701)) (node (node (lf 29139004497941) (lf 119859250413626) (lf 29139004497941) (lf 29139004497941)) (lf 12416639143) (lf 53332287348761) (lf 3424537)) (node (lf 85231410240267290920763402) (lf 827477) (lf 6375989279) (lf 3293515)) (node (lf 6912548903) (lf 1053955576194228362) (lf 1925227) (lf 3391859))) (node (node (node (lf 17043571204107) (lf 117658348077086) (lf 17043571204107) (lf 17043571204107)) (lf 3288670225) (lf 133605092909203) (lf 66528306077785)) (node (node (lf 47830836371475) (lf 16643981379) (lf 47830836371475) (lf 47830836371475)) (lf 1531963) (lf 136903762043081) (lf 3309861)) (node (lf 1279055281468424212) (lf 113812943986823) (lf 133606435250403) (lf 3473751)) (node (lf 7046766631) (lf 44535523139655) (lf 1941613) (lf 3416479)))) (node (node (node (node (lf 2617368583) (lf 9664503824) (lf 2617368583) (lf 2617368583)) (lf 7181131819) (lf 62128917192783) (lf 13577380161132188794928)) (node (node (lf 711647915559436422) (lf 15033172003) (lf 711647915559436422) (lf 711647915559436422)) (lf 133602945179827) (lf 1761367) (lf 25636634718)) (node (node (lf 6715326495144419672198) (lf 126458467762266) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094124061) (lf 14698569883) (lf 3473719)) (node (lf 10537345169) (lf 15638012103) (lf 1044962122311188646) (lf 3359079))) (node (node (node (lf 13745036271623) (lf 123155503644696) (lf 13745036271623) (lf 13745036271623)) (lf 90673421238059478307651596) (lf 132506252353743) (lf 1666395641519816754)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 118211661586583) (lf 3449251)) (node (node (lf 50029859676187) (lf 128658296356966) (lf 50029859676187) (lf 50029859676187)) (lf 8657543217) (lf 1745053) (lf 3522881)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 10403045515) (lf 10469810204) (lf 10403045515) (lf 10403045515)) (lf 166029477363726) (lf 63228026183699) (lf 13724904574675183108148)) (node (node (lf 954862087519248530) (lf 128655343566906) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282388631) (lf 53332287332377) (lf 3391773)) (node (lf 102814874558603) (lf 1745101) (lf 1585337444088922192) (lf 3457359)) (node (lf 6912532487) (lf 7315497035) (lf 13355929156955920744490) (lf 3539315))) (node (node (node (lf 2080514063) (lf 126454441230366) (lf 2080514063) (lf 2080514063)) (lf 132503030800529) (lf 1089988771796639890) (lf 1693423836756508760)) (node (node (lf 47832447049751) (lf 13825253454) (lf 47832447049751) (lf 47832447049751)) (lf 32439015923739) (lf 136903762026649) (lf 3195179)) (node (lf 1286285) (lf 127008023109831) (lf 827491) (lf 3359067)) (node (lf 10920940892388331929608) (lf 52232104501263) (lf 62129722466349) (lf 3441023))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85771570872336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 114912858300615) (lf 15906726093)) (node (node (lf 5301723147) (lf 12214255651) (lf 5301723147) (lf 5301723147)) (lf 32439284441139) (lf 7852466261) (lf 136905574121656)) (node (node (lf 100615985504407) (lf 136353267253326) (lf 100615985504407) (lf 100615985504407)) (lf 12685107379) (lf 8265118743802991411352) (lf 3440943)) (node (lf 1288081172555022350) (lf 1035941177416278150) (lf 57731273482279) (lf 3539291))) (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (lf 129204227498123) (lf 62127843418129) (lf 132506789224625)) (node (node (lf 10035389090457605734408) (lf 15704342563) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 133603213598867) (lf 48934106488855) (lf 1056881)) (node (node (lf 1261021641035644936) (lf 15033213024) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11658617006051033448476) (lf 1843419) (lf 3440955)) (node (lf 123155906789528) (lf 15638143177) (lf 62129454243913) (lf 3539303))) (node (node (node (lf 756688309946753158) (lf 133051108442136) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 132506252353737) (lf 134706483585203)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 118761685827734) (lf 3178765)) (node (node (lf 32437673615379) (lf 133056611369066) (lf 32437673615379) (lf 32437673615379)) (lf 21475885104) (lf 6510338127) (lf 3293509)) (node (lf 1482915) (lf 113813212455051) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 13624500363) (lf 136349911810076) (lf 13624500363) (lf 13624500363)) (lf 7583703085) (lf 133605092925651) (lf 16443662549)) (node (node (lf 17044108140551) (lf 14362001475) (lf 17044108140551) (lf 17044108140551)) (lf 136901614297241) (lf 103972048106303450790821912) (lf 3473695)) (node (lf 120407194820747) (lf 47834057990151) (lf 1843409) (lf 3277139)) (node (lf 127004935774343) (lf 15906480331) (lf 130307900137643) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 100065222246416) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 936862535504150670) (lf 132507057627309)) (node (node (lf 5301854223) (lf 1335363) (lf 5301854223) (lf 5301854223)) (lf 32439284424723) (lf 16443416787) (lf 1121530463204868280)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 12550824107) (lf 52232909840411) (lf 3162419)) (node (lf 10671546511) (lf 7047028807) (lf 1612345848116068390) (lf 3473761))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (lf 1053936882281627786) (lf 101553901350691461164236816) (lf 132506990543024)) (node (node (lf 7674638247921714299016) (lf 16241279011) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 12617996333166656897046) (lf 3195139)) (node (node (lf 12416393367) (lf 133055940280416) (lf 12416393367) (lf 12416393367)) (lf 12685058205) (lf 14698520733) (lf 3277117)) (node (lf 1335331) (lf 1663051) (lf 57731273269289) (lf 3342697))) (node (node (node (lf 2885804043) (lf 100066027552796) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 1728595) (lf 134156727763122)) (node (node (lf 14161436819) (lf 12482797626) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 48934106603545) (lf 3162391)) (node (node (lf 50031738740763) (lf 136355683172466) (lf 50031738740763) (lf 50031738740763)) (lf 811075) (lf 6376087583) (lf 3342663)) (node (lf 98967590600866) (lf 129206509461643) (lf 1080992019110232232) (lf 3506545))) (node (node (node (lf 9887797121270329483274) (lf 102265185058846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 925745) (lf 133604958691475) (lf 16443416757)) (node (node (lf 47830433718279) (lf 15704342595) (lf 47830433718279) (lf 47830433718279)) (lf 1116994424628740248) (lf 123709622509769) (lf 3195173)) (node (lf 6862900449933387776138) (lf 98531217821732469624815622) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 1035920284480454790) (lf 1679501) (lf 129758144315562) (lf 3539321)))) (node (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (lf 7181017131) (lf 1712209) (lf 62129454063665)) (node (node (lf 113810124972175) (lf 14362632278) (lf 113810124972175) (lf 113810124972175)) (lf 92484965266054652776169490) (lf 14564368533) (lf 1941693)) (node (node (lf 118208171532423) (lf 136353804124246) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 1558297154224209946) (lf 3359031)) (node (lf 10671562897) (lf 7047028745) (lf 127558852821190) (lf 3162467))) (node (node (node (lf 13355901063) (lf 113259898847256) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 123709085573321) (lf 64329148555315)) (node (node (lf 3422740499) (lf 102266795671606) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 119311441748167) (lf 3293443)) (node (node (lf 17044376608787) (lf 16107044965) (lf 17044376608787) (lf 17044376608787)) (lf 1532063) (lf 1843405) (lf 3440961)) (node (lf 811043) (lf 50033081278475) (lf 108807751456828358694338600) (lf 3457387))) (node (node (node (lf 9597722763) (lf 117658213859356) (lf 9597722763) (lf 9597722763)) (lf 3288653839) (lf 63228026216531) (lf 66528306159669)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 12416639127) (lf 48934106505241) (lf 3490073)) (node (lf 120407194837147) (lf 11953940565911115726914) (lf 1843297) (lf 3342667)) (node (lf 56628540153895) (lf 1053962173263995018) (lf 58830516477995) (lf 3424627))) (node (node (node (lf 1140973579) (lf 119857371365406) (lf 1140973579) (lf 1140973579)) (lf 7583703081) (lf 133605361344659) (lf 13872528070710125199448)) (node (node (lf 47832446984211) (lf 117661569302606) (lf 47832446984211) (lf 47832446984211)) (lf 33539064487979) (lf 119311441666201) (lf 3326245)) (node (lf 1279055281468424204) (lf 127008023060679) (lf 128658297348258) (lf 3490135)) (node (lf 3288670217) (lf 44535523139599) (lf 62129722712141) (lf 3359103)))) (node (node (node (node (lf 4764852231) (lf 126453501706256) (lf 4764852231) (lf 4764852231)) (lf 7181000715) (lf 53331750412305) (lf 13577380161131920359472)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (lf 102816485367955) (lf 52232775721043) (lf 8658034801)) (node (node (lf 7895918115861830975622) (lf 128657491050586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33539064504349) (lf 14698504347) (lf 3506487)) (node (lf 15100780697) (lf 13490512009) (lf 127558852591782) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 10201374744) (lf 22541666230281) (lf 22541666230281)) (lf 11879686315) (lf 123709085573265) (lf 1666395641519685682)) (node (node (lf 5570453523) (lf 119858981978166) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 118761685926086) (lf 3482023)) (node (node (lf 32437539397651) (lf 131956831289446) (lf 32437539397651) (lf 32437539397651)) (lf 21475328048) (lf 1679517) (lf 3547567)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 11476787339) (lf 126454307012636) (lf 11476787339) (lf 11476787339)) (lf 166029477330958) (lf 102157552558725185994768402) (lf 13724918087123332661300)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 66526426865689) (lf 3490077)) (node (lf 120407060603019) (lf 14228750536) (lf 12987084341976450662480) (lf 3490127)) (node (lf 56628540137479) (lf 7315529805) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 43432789811215) (lf 128653464518686) (lf 43432789811215) (lf 43432789811215)) (lf 97318323159184) (lf 1089990970819895442) (lf 136905641238745)) (node (node (lf 84023517438318590189256710) (lf 126457662455886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1414163272303001642) (lf 136904298930377) (lf 3309867)) (node (lf 1302559) (lf 118211393151111) (lf 860261) (lf 3391835)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 13429734148748914294828) (lf 3473791))))) (node (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 114912858300559) (lf 15906726061)) (node (node (lf 2080497671) (lf 12215148598) (lf 2080497671) (lf 2080497671)) (lf 63225610018867) (lf 12544308436063486623764) (lf 136905573990584)) (node (node (lf 118208171548823) (lf 119861129461846) (lf 118208171548823) (lf 118208171548823)) (lf 12685107371) (lf 9150593986187708924056) (lf 3457327)) (node (lf 1302683) (lf 1035945575462789254) (lf 57731273252903) (lf 3318163))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 129205167022219) (lf 62128917192777) (lf 132506990739664)) (node (node (lf 9731956873) (lf 15704809578) (lf 9731956873) (lf 9731956873)) (lf 6863008549520194945170) (lf 52232641470487) (lf 1056865)) (node (node (lf 1261056275853262868) (lf 126458870415456) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 12685107381) (lf 1794261) (lf 3473723)) (node (lf 123155906789520) (lf 14564270217) (lf 62129454243881) (lf 3178857))) (node (node (node (lf 900812294652502150) (lf 136349643374616) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 132505178546321) (lf 133605898215603)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 170427993702438) (lf 118211594469526) (lf 3211535)) (node (node (lf 50029859659795) (lf 136355146301546) (lf 50029859659795) (lf 50029859659795)) (lf 581699) (lf 6510338079) (lf 3342661)) (node (lf 1417385) (lf 129207314784459) (lf 132506789159081) (lf 3441009))) (node (node (node (lf 7453250302387237781643) (lf 10603487262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 401449) (lf 118211795902611) (lf 16443662517)) (node (node (lf 30238650343447) (lf 14630469699) (lf 30238650343447) (lf 30238650343447)) (lf 136901614280857) (lf 123709622509781) (lf 3490079)) (node (lf 120409073901723) (lf 56630151012359) (lf 15101272273) (lf 3293523)) (node (lf 127005875298439) (lf 1712333) (lf 129207851638955) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 102264245534736) (lf 1335435) (lf 1335435)) (lf 8560118009301034123400) (lf 114363102478478) (lf 1080994218401956012)) (node (node (lf 81605370651179753903570950) (lf 13825064995) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 63225878470707) (lf 14295916693) (lf 2007277)) (node (node (lf 100615985488019) (lf 128657222615126) (lf 100615985488019) (lf 100615985488019)) (lf 12550824091) (lf 50033349713947) (lf 3277107)) (node (lf 10671595673) (lf 5973352521) (lf 1612345298024710182) (lf 3490145))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 123709085573325) (lf 132506722107568)) (node (node (lf 1204243) (lf 16241680498) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 12617969311018801217558) (lf 3227907)) (node (node (lf 12416393353) (lf 136354475212896) (lf 12416393353) (lf 12416393353)) (lf 12684992669) (lf 1794205) (lf 3350935)) (node (lf 319523) (lf 50033081294923) (lf 66528037642281) (lf 3359083))) (node (node (node (lf 5033287691) (lf 102265050841116) (lf 5033287691) (lf 5033287691)) (lf 8707709976289488486540) (lf 50033618231379) (lf 133605831098546)) (node (node (lf 7748434236364146507923) (lf 113262180548666) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 53332287348809) (lf 3211543)) (node (lf 50031738707987) (lf 630857) (lf 6376054863) (lf 3162443)) (node (lf 1368103) (lf 129207314768011) (lf 1117020816129196200) (lf 3539313))) (node (node (node (lf 918828892453707914) (lf 10603749406) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703057) (lf 133605361377491) (lf 1117027414004367540)) (node (node (lf 47832447000599) (lf 16107044931) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424628641944) (lf 136904298930391) (lf 3227941)) (node (lf 8043492070650799079562) (lf 118211393167559) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 1384489) (lf 15906480269) (lf 1062978719843958954) (lf 3187075)))) (node (node (node (node (lf 1006706695) (lf 119856431841296) (lf 1006706695) (lf 1006706695)) (lf 58827831877675) (lf 53331750412365) (lf 13577380161132188991568)) (node (node (lf 113810124955787) (lf 14630469667) (lf 113810124955787) (lf 113810124955787)) (lf 92487031301390908245950482) (lf 2007253) (lf 16376496316)) (node (node (lf 118209782210711) (lf 123159932829786) (lf 118209782210711) (lf 118209782210711)) (lf 4094124085) (lf 12765570287405265141786) (lf 3408183)) (node (lf 15100797081) (lf 14027399367) (lf 127558852821158) (lf 3309923))) (node (node (node (lf 13356032135) (lf 117657945423896) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 132505178595529) (lf 64329148424243)) (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (lf 11363716799950764785684) (lf 119311441748119) (lf 3326211)) (node (node (lf 17044376608779) (lf 16241279077) (lf 17044376608779) (lf 17044376608779)) (lf 1499295) (lf 15101173917) (lf 3473729)) (node (lf 1368227) (lf 58829174300683) (lf 108807751488355205353373736) (lf 3506539))) (node (node (node (lf 11476770955) (lf 119857237147676) (lf 11476770955) (lf 11476770955)) (lf 2886000655) (lf 50033618214931) (lf 64329148440629)) (node (node (lf 46732801187861) (lf 12483076154) (lf 46732801187861) (lf 46732801187861)) (lf 101717107859607) (lf 66526426882073) (lf 3522841)) (node (lf 102814874558611) (lf 1679561) (lf 12987084341976450662480) (lf 3359055)) (node (lf 3691307015) (lf 1679437) (lf 1630362445917470794) (lf 3473779))) (node (node (node (lf 17043571204103) (lf 123155906297886) (lf 17043571204103) (lf 17043571204103)) (lf 7583703057) (lf 1089990970954121427) (lf 1693423836756607080)) (node (node (lf 30238650327047) (lf 119860592590926) (lf 30238650327047) (lf 30238650327047)) (lf 33539064487963) (lf 136903762043033) (lf 3211559)) (node (lf 1279055281468375052) (lf 118210990497927) (lf 133056343859362) (lf 3539287)) (node (lf 7046832169) (lf 44535523106831) (lf 62129722712109) (lf 3383707)))) (node (node (node (node (lf 2617434119) (lf 128652524994576) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 62127843434513) (lf 132507057856721)) (node (node (lf 44531361898509) (lf 1335397) (lf 44531361898509) (lf 44531361898509)) (lf 133603213615283) (lf 48934106587159) (lf 8658034785)) (node (node (lf 7896026205551422750854) (lf 131956025983066) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064438813) (lf 120410617757850) (lf 3522871)) (node (lf 15100780689) (lf 14564335817) (lf 127008761233574) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 12684992683) (lf 132505178595473) (lf 1666395090623021106)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 972895731106496662) (lf 3514795)) (node (node (lf 50029725442067) (lf 133056342933606) (lf 50029725442067) (lf 50029725442067)) (lf 175930450870320) (lf 1008926177527169180) (lf 3178821)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 13624270987) (lf 128653330300956) (lf 13624270987) (lf 13624270987)) (lf 166029074677774) (lf 102158438002440724053245970) (lf 16712114419)) (node (node (lf 17044108140563) (lf 133053390143546) (lf 17044108140563) (lf 17044108140563)) (lf 828762948696850582) (lf 66526963769417) (lf 3359007)) (node (lf 102815008776339) (lf 1630279) (lf 1585337444088873040) (lf 3539279)) (node (lf 88859811120682653817520134) (lf 5436448781) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 5301739535) (lf 131951999451166) (lf 5301739535) (lf 5301739535)) (lf 131953275011216) (lf 1744981) (lf 136905641238713)) (node (node (lf 84023517546404981246148614) (lf 128656685744206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1414163272303001626) (lf 123709622395033) (lf 3391789)) (node (lf 17044242358287) (lf 127007486173319) (lf 893029) (lf 3440987)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 16175177963) (lf 3506559))))) (node (node (node (node (node (lf 1204359) (lf 9663963152) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 113813078204559) (lf 16175177933)) (node (node (lf 43432789794823) (lf 12482723875) (lf 43432789794823) (lf 43432789794823)) (lf 63225878454323) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 103916399648939) (lf 1794139) (lf 3506479)) (node (lf 1302679) (lf 1646665) (lf 1612345848116297798) (lf 3375457))) (node (node (node (lf 11208302727) (lf 86871619387416) (lf 11208302727) (lf 11208302727)) (lf 837764100167843978) (lf 53331750363153) (lf 132506990739632)) (node (node (lf 11879456911) (lf 16107044899) (lf 11879456911) (lf 11879456911)) (lf 8929043885775664726162) (lf 52232641372183) (lf 3162371)) (node (node (lf 1261056275853262856) (lf 128657893703776) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 12685107373) (lf 14698586269) (lf 3506491)) (node (lf 123155906756752) (lf 15638012041) (lf 66527500755017) (lf 3211625))) (node (node (node (lf 1138699) (lf 86871887822876) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 132506252353681) (lf 134156727894226)) (node (node (lf 12013756563) (lf 133053121708086) (lf 12013756563) (lf 12013756563)) (lf 170427993702422) (lf 1777753) (lf 3457297)) (node (node (lf 32437673615371) (lf 133057014022256) (lf 32437673615371) (lf 32437673615371)) (lf 614467) (lf 6376087639) (lf 3162439)) (node (lf 1482921) (lf 129207314800843) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 10940039198) (lf 24740957921293) (lf 24740957921293)) (lf 7583703081) (lf 133605361361107) (lf 16712114389)) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 136903762043093) (lf 3522847)) (node (lf 120409073868947) (lf 98530627489893313900199942) (lf 1859683) (lf 3342675)) (node (lf 819747502366670982) (lf 15906513101) (lf 129758144512202) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 9664225296) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 114363102445710) (lf 1974385)) (node (node (lf 113809185431691) (lf 13825761358) (lf 113809185431691) (lf 113809185431691)) (lf 63225610002451) (lf 1777877) (lf 16443613373)) (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (lf 12550758555) (lf 1558297154224275530) (lf 3309875)) (node (lf 10671595665) (lf 7047094345) (lf 128108608643271) (lf 3514795))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 132505178595533) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 16643981347) (lf 1812111379) (lf 1812111379)) (lf 7852171315) (lf 12617996333166656798742) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 15435874405) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 851282596235411612) (lf 1843413) (lf 3375425)) (node (lf 352291) (lf 58829174317131) (lf 62129453998121) (lf 3391851))) (node (node (node (lf 2885902347) (lf 10469531676) (lf 2885902347) (lf 2885902347)) (lf 3288686631) (lf 63228026200147) (lf 2007157)) (node (node (lf 15944596496403) (lf 117660227125306) (lf 15944596496403) (lf 15944596496403)) (lf 101717107957911) (lf 66526963769431) (lf 3293463)) (node (lf 50031738707979) (lf 827469) (lf 6376054815) (lf 3244363)) (node (lf 3691323431) (lf 981897982156300426) (lf 1117024664621220008) (lf 3359091))) (node (node (node (lf 1171471) (lf 113260301500446) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 120410953375891) (lf 2039929)) (node (node (lf 30238650327059) (lf 16241279043) (lf 30238650327059) (lf 30238650327059)) (lf 1116994424494424216) (lf 123709622509721) (lf 3260709)) (node (lf 1286173) (lf 127007486189767) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 3288670247) (lf 1695823) (lf 129207784521898) (lf 3219847)))) (node (node (node (node (lf 1543626759) (lf 123154966773776) (lf 1543626759) (lf 1543626759)) (lf 3959775243) (lf 53331750412361) (lf 13577380161132188991536)) (node (node (lf 113810124955783) (lf 14631067738) (lf 113810124955783) (lf 113810124955783)) (lf 92487031319405306755432466) (lf 16443416725) (lf 1056863)) (node (node (lf 118209782145159) (lf 14630559834) (lf 118209782145159) (lf 118209782145159)) (lf 4094124077) (lf 14698569931) (lf 3424567)) (node (lf 15100797073) (lf 14564270279) (lf 1044962122311188646) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 119856968712216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 114912858284177) (lf 1666395641519816786)) (node (node (lf 3422773267) (lf 113261912113206) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 119311441649815) (lf 3350935)) (node (node (lf 32437673631771) (lf 16643981413) (lf 32437673631771) (lf 32437673631771)) (lf 12483739806) (lf 1843357) (lf 3506497)) (node (lf 1400995) (lf 58829979607051) (lf 136905372803303) (lf 3539307))) (node (node (node (lf 13624254603) (lf 123155772080156) (lf 13624254603) (lf 13624254603)) (lf 166029477363750) (lf 63227757748243) (lf 66528305913909)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 12282388647) (lf 66526963769429) (lf 3244315)) (node (lf 120407060603027) (lf 1745097) (lf 1585337444088922200) (lf 3440975)) (node (lf 6912663591) (lf 5436448843) (lf 1630362445917470762) (lf 3506547))) (node (node (node (lf 1140973575) (lf 10604027934) (lf 1140973575) (lf 1140973575)) (lf 132503030833297) (lf 981902380739747986) (lf 1693423836756607064)) (node (node (lf 47830836371463) (lf 123159127523406) (lf 47830836371463) (lf 47830836371463)) (lf 33539064422427) (lf 136904298930389) (lf 3457321)) (node (lf 1286299) (lf 127007083520135) (lf 133056612294818) (lf 3211609)) (node (lf 7046766601) (lf 52232104534031) (lf 59930564993069) (lf 3408255)))) (node (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 90068884532266470469812234) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 44531361882121) (lf 15435874339) (lf 44531361882121) (lf 44531361882121)) (lf 133603213631667) (lf 52232775721031) (lf 1056889)) (node (node (lf 1253401) (lf 133055537627226) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 15101288661) (lf 3359035)) (node (lf 15100747921) (lf 15638077641) (lf 1908841) (lf 3457383))) (node (node (node (lf 110511187370119) (lf 128653061865496) (lf 110511187370119) (lf 110511187370119)) (lf 11611234445) (lf 132506252353741) (lf 134706483716307)) (node (node (lf 14161191059) (lf 12214640694) (lf 14161191059) (lf 14161191059)) (lf 12685090997) (lf 118761685926038) (lf 3547567)) (node (node (lf 32437539397643) (lf 136354877866086) (lf 32437539397643) (lf 32437539397643)) (lf 21475885116) (lf 6510338139) (lf 3195205)) (node (lf 1384611) (lf 120410416455883) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 11476885643) (lf 131951865233436) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 102158438020455122562727954) (lf 136905641320661)) (node (node (lf 30238247673875) (lf 136351925076026) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297269) (lf 53332287234073) (lf 3408159)) (node (lf 120407194820755) (lf 56630151028807) (lf 15101272273) (lf 3244369)) (node (lf 100616656707719) (lf 14027432139) (lf 130307900334283) (lf 3342709))) (node (node (node (lf 2080497675) (lf 133051511095326) (lf 2080497675) (lf 2080497675)) (lf 131953274978448) (lf 5973385299) (lf 136904835801273)) (node (node (lf 100615582834835) (lf 131955220676686) (lf 100615582834835) (lf 100615582834835)) (lf 1414163272302936090) (lf 136904298930329) (lf 3359023)) (node (lf 1288081172555055126) (lf 127008023044231) (lf 958565) (lf 3473755)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 132507057873101) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205a4a6c46d0975 0xd2c2c3494f84da 0x6cc2c44951868a 0xe741ad4953835a) (w 0x10441ca840c92ab 0x2566135861a92af 0x1b724adc7f50f31 0x257639786dd8fea)) (q (w 0x1f9c381495f82fe 0x24b24b1c79d12c3 0x20f24b2c9250b42 0x1fd4397496789c2) (w 0x25ae4ae834092d3 0x252449484e11081 0x25be0a5817e92db 0x248444088df0a7e))) (q (q (w 0x25ce02d809892e3 0x1ce24bac4310819 0x25e61a189778d7e 0x259e49f89671249) (w 0x1b941a186bd0e6d 0x25f63f387e492f7 0xd0c33a897f8e66 0x260e0a588d29303)) (q (w 0xd6a4c2c5710b25 0x1fd437f498789e6 0x1f943f387889313 0x19dc4c5c55b0fcb) (w 0x263e2a2855a931b 0x1e1a339c5a10ce5 0x264e0c189918dba 0x1af44cac7fd0d31)))) (q (q (q (w 0x60c4ccc6e5132f 0x1b043f986989337 0x1f8a4cec7e30d83 0x26444c7499f8fea) (w 0x1e1c3fa87f29343 0x268e2ad87f38d32 0x201238fc7f50e3d 0x1bc24d2c87d0852)) (q (w 0xd4c0de87430f0a 0x26a64ce8676934f 0x16344d5c6bb0f3d 0x26864d0817e935b) (w 0x1bfa4d7c99d0ce5 0x25a61a186ff92d2 0x173a4cfc99f0e25 0xac20749b183fe))) (q (q (w 0x26d61ef89549367 0x1fd43e149b7881e 0x10c421b835a9373 0x26f60cc883e9377) (w 0x1b9a4dfc3c306b5 0x1e3c36446e78d7e 0x27060eb82568d93 0xd0a4e1c9890f85)) (q (w 0x1f2437149c584d6 0x25a412b49c78e0a 0x272618c885e92d3 0x21524e5c35d081d) (w 0x130a4e6c33f0632 0x150448249cf8212 0x151c48a49d18a7e 0x6024e8c9d1120e))))) (q (q (q (q (w 0x9fc12649d38296 0x14e02d808f00a6 0x72a126c9b70821 0x2562029c00d00a6) (w 0x151443949598b42 0x152c43a49b78a7e 0x9624dbc9b7122a 0x275e43589d58432)) (q (w 0x234c46f84cf1345 0x1cbc1a149d9919e 0x6e4151801093b7 0x24141bc891893bb) (w 0x1ba43f6870a93bf 0x185a385c1bd052a 0x130a133c2670b5a 0x1e624f0c395073a))) (q (q (w 0x10bc1ad47999372 0x60a4f1c3950706 0xadc15249e581ca 0x8f4120869493cf) (w 0x27ae38f872e93d3 0x18924f6c33f05f6 0x1c1412d49ef8bfa 0x27ce37189f18d76)) (q (w 0x121c4da49f58306 0x27e627a868893ef 0x179a4fdc65d0c95 0x25740c149fd8bfa) (w 0x170434049ff8682 0x280e44980109403 0x1cdc502c78f0f19 0xd04504c559140f)))) (q (q (q (w 0x1d663e487589417 0x20e2506c6a510e9 0x1e3c3ad4a0f8d4a 0x1c5a508c7070eb7) (w 0x26442ac46b98d72 0x28562a388729427 0x1c9a3bcc7f50ef1 0x1fc43904a178d7a)) (q (w 0x285e50b87809433 0x245250dc6a511a5 0x225c0084a1d8d4a 0x287e44d8010912f) (w 0x1d12444c8890021 0x288637983530d6e 0x1022511c43306b5 0x14845114a2586f2))) (q (q (w 0x1fe63fc8698944f 0x28a6299852f06b5 0xd024c3c4e9130d 0x15344824a2b940e) (w 0x1aec3824a2d8a92 0x27c64f88734945f 0x28c62a1854d120d 0x23ca216c42d06b5)) (q (w 0x21c2519c86f0a9e 0x28ce51985510a9a 0x28d645c85471175 0xb22389c7f50e25) (w 0x1c4c3974a37933e 0x1c6a51dc2c91473 0x28f637282c90d7a 0x1b843b7c7e70edd)))))) (q (q (q (q (q (w 0x1daa520c4af147f 0x290e3f1876b8fea 0x1f32522c6b90dc1 0x1ce639c861b0d7e) (w 0xd04523c6c10e5d 0x221644280109493 0x1a6438287c90ff5 0x1c22525c25b0e0b)) (q (w 0x14a41ad47098d7e 0x22e426788c8949b 0x1dac3c34a4f917a 0x1b92528c559095e) (w 0x1e342ac4a538d7a 0x1ac438646bd8d7a 0x72a358c6ef052e 0x1cf41a948939126))) (q (q (w 0x6f435b86f294ab 0x1bce32e86848d6f 0x295e2a7854110e9 0x1e1a52cc7f30ab1) (w 0x233a52dc25b1312 0x189252ec8d30a82 0x286438a4a5f8c0e 0x298e32e864894c3)) (q (w 0xd02532c5710bd1 0x1fd43aa4a6793e2 0x28a2535c78714d3 0x1fc43bd4a6d8886) (w 0x21f23b6c76d14df 0x1a7c4404a7194da 0x29d62e08a2894e7 0x1a7c4894a778d12)))) (q (q (q (w 0x29ee32e868094f3 0x242a53ec7590dc5 0x24b253fc90f0b6e 0x18aa540c69b0d42) (w 0x1a7c4964a838c0e 0x258438b4a858d4a 0x102402e80988e2f 0x29040c14961881e)) (q (w 0x285650a8870950f 0x28542a7854b1209 0x235c18c885a942b 0x218418c88dc9513) (w 0x2a364bd81829517 0x423ccc7990c35 0x1514438488f911e 0x21e252bca57120e))) (q (q (w 0x21ea547c9250a8a 0x249a548c87f0ad2 0x15144958a938ad2 0xaec06c4a959522) (w 0x226c2a28866952f 0x215c09c89149137 0x13a423284be9533 0x7ae0da81ea88cb)) (q (w 0x2a6e0fd81ff0c59 0x18ac313839f0b99 0x21e409b885a953b 0x1e3c3fe4a9f91ae) (w 0x2522372c6e50ffb 0x2a0654089290d3a 0x2a861ce83a30c59 0x17aa551c6bb0f8d))))) (q (q (q (q (w 0x1eb2552c23d0492 0xdf420747ad8fea 0xbb40e382ea954f 0xbb6134834285d7) (w 0x1a5c13489f10685 0x2aae3f387d29553 0x1fd43e747238e46 0x1fd61048a9c8f9f)) (q (w 0x7a2556c20104f5 0x75c48c41e983fa 0x75c5544aaf9176 0x1f443f887149553) (w 0x2ace209840e9563 0x245255ac72f067d 0x1a9a55bc8f70a92 0xc3748ab98fda))) (q (q (w 0x84c10d8abb837a 0x2afe2cf8674957b 0x972560c7f10fa1 0x1bfc1a04ac38432) (w 0x1a9c0014ac584b2 0xe541c246a78d52 0x2b1e019840e8d53 0x2b26164899f0cf1)) (q (w 0x1aa620886a90819 0xbfa565c7f10e01 0x2b3619f89eb93d6 0x2402567c21911bd) (w 0x22da568c92b0a86 0x23d2569c8bd0a86 0x2ade55b853f0a86 0xd6a56ac1d70591)))) (q (q (q (w 0x75c12e4ad7886a 0x1afe35f872895b3 0x15d2394c1d70b19 0x1aec38c45758376) (w 0x17c03085ee95b7 0x2b7e1e3841095bb 0x2b8602d805d0bdd 0x2b8e47b854111e5)) (q (w 0x2b9651889d1078e 0x2b9e214826d0c35 0x168433c4ae98d2e 0x2bb62fe85e895d7) (w 0x1cd23aac9b90ea9 0x151443746bb8d76 0x154443a49b98a86 0xf1c4dcc9b911ee))) (q (q (w 0x1aec3e34aef936e 0x151443446bb8686 0xa3431e47c7917a 0x2bce2928a4c95e3) (w 0x42518ca3115c5 0x28e4163489b9136 0x1f4257ac33f15c7 0xdb457947d19596)) (q (w 0x249c2a2887a95ef 0x298653082fa95f3 0x1e7a57dc7c90f65 0xa3417e479f95b6) (w 0x2bf610c85da95b7 0x1c5457fc7f10f5d 0x287c2a1888e9603 0x2c1621a840e9607))))))) (q (q (q (q (q (q (w 0x1772583c6210c19 0x1f9c3d84b098ad2 0x1f4e31b85d50fa6 0x1892585c6bf05f5) (w 0x2a8c5744b0d8b72 0x270e4e18258961f 0x1eba2cbc1cd0b2d 0x14fc46947af9596)) (q (w 0x17c43124acb91a2 0x2c4e12f862c9623 0x2c56492853f1231 0x2c5e493853f1235) (w 0x2c66492854311f5 0x1d8639e87ed0ec1 0x1d3258dc59f0b0d 0x147c513474d8fda))) (q (q (w 0x2c761e3851c944f 0x207a58fc59f0cf1 0x135433c4b2184d2 0x2c861358b209647) (w 0x1a02592c69715d5 0xdb42614b278b3e 0xd6a595c4eb1653 0x11b428e4b2d8912)) (q (w 0x1e763f3879c965f 0x258e12b89630b15 0xd6a598c3790821 0x16420645218a42) (w 0x2cd651b86749667 0x2cde01880350989 0x12fc59cc48f06b5 0x148259dc3e513c2)))) (q (q (q (w 0xdb42044b3d8a3e 0x2d061cb84be967f 0x17324fbc9f70985 0x1736312862b040a) (w 0x2d0e27284eb06b5 0x2ce25a2c37b0989 0x2d1e26284bf072e 0xd6a5a4c4fb06b5)) (q (w 0x6242064b4b872e 0x9fc0e2827c969b 0xf945968b3a84fb 0x804174427f86da) (w 0x162c3cf82c8969f 0x2d4e327868096a3 0x172a5aac2b705d1 0x2d5e34086850412))) (q (q (w 0x10b25accafb0bb5 0x270c30c4b5b8866 0x2d7651782589387 0x425afc4390811) (w 0x1c5c164482b9056 0xc55c873c8e2f 0xf401c873d86a6 0x49409380d3019e)) (q (w 0xa0c1458aba807b 0x75c3cc85889573 0x423ccc6970b42 0x110c1ad41bf837e) (w 0x22ec2a488b696c3 0x2d962b3864896c7 0x28b447a854711e5 0x233c2a388d0945b))))) (q (q (q (q (w 0x24140a0885296cf 0x242c2a3891896d3 0x20d42a3883696d7 0x243c2a3891c96db) (w 0x23f42a1892696df 0x1a94515855696e3 0x1f2e3c787ca9457 0x273a5b9c46d097d)) (q (w 0x125432349cf930e 0x10225bbc46716eb 0x13c43404b79878e 0x8243424b7b8b8e) (w 0x2d042624b7d8d02 0xb1c51c83429683 0x2e0603c880a96ff 0x2aa358c6b10379))) (q (q (w 0x14721f5c3e507d6 0x39c0bf4b8387c2 0xa7c3264b858a9e 0x2e263f886de970f) (w 0x1a7c49484ed1291 0x1fcc2ab4b8b8d4a 0x2e3e53787f6971b 0x49a5c8c6990a1e)) (q (w 0xecc39e4b938076 0xe542cd4b95875a 0x15c43234b97873e 0xb1c52281829733) (w 0x177417c863c9737 0xa41cd8044973b 0x18b25d0c207173f 0x2e243bd4ba38b6e)))) (q (q (q (w 0x52c289896f0ef7 0x1154226873c9713 0x1fee3fd869888ab 0x97c5d2c59f0c59) (w 0x2d225d3c3430cf2 0x10fc5b04b4989ee 0xec409c851296c3 0x265e4cb87809753)) (q (w 0x143c3d987c90efd 0x2eae1d887b38bba 0x19e25d6c13702fd 0x262e2d084e11316) (w 0x2e1407384d11481 0x2ebe1bc84c49483 0x2ec6207802d12c1 0x602599c0611665))) (q (q (w 0x1b9604586990dca 0x1e0431b878f0fad 0x1ad439687529767 0x179a1ddc0030776) (w 0x2ede1e08bb58c06 0x28823c6c7cb0f19 0x192a3e5c1bd0906 0x192510c64f0502)) (q (w 0x26640bf40a98152 0x291652282c69333 0x165230ac4190c29 0x156a5dcc1e10b76) (w 0x13842ab4bbb882e 0x2efe0a58998977b 0x1ff634c87fd0ee5 0xd4a3fbc7f70d31)))))) (q (q (q (q (q (w 0xb6425f47458e8a 0x2f0e2638b8c9783 0x60a5e2c61d0d01 0x1e3c3b94bc781f2) (w 0xc0435f87fe8ee7 0x1fc43fb4bc98d32 0x1c7639d871c9797 0x2f3634c82c70ffe)) (q (w 0x12fa5e7c19f0131 0x1a1a5e8c4bb0066 0xbc204468785c6 0x104c4d14bd3881a) (w 0x2f5e171868497ab 0x12ea5ecc43917a5 0x131c5edcbd10706 0x2f7e20c855897bb))) (q (q (w 0x2f862048bd30709 0x2d5a5f1c4190c31 0x180c1ad4be589da 0x2fa607c817e97cf) (w 0x161a5f5c3e906b5 0x1dbc2554bed8b42 0x7f43444bef8f12 0x19225f8c5bf0b2a)) (q (w 0x7842ca4bf3859a 0x19225fbc5bf17eb 0xd4a5fcc6610532 0x10644d147418e82) (w 0x165401a838097f7 0xdf42ce4bfd8b26 0x164c4d8859c97ff 0x1c865e587209363)))) (q (q (q (w 0x16dc3404bcb85fe 0x300e016840e9803 0x301610783ab0bd5 0x1302180c14b0601) (w 0xf045f04c0786ba 0x302e0ff85ca9813 0x303633082990c95 0x144a607c2e30a05)) (q (w 0x1d0c1a94c118296 0x26764ce86788e87 0x161c2c681f10b69 0x305621785cc9827) (w 0x1ec1fe8a6b0ab1 0x1d841a94c178836 0x1e063c787808ec3 0xb1a60cc1690a39))) (q (q (w 0x1c8417e4c1b81f2 0x179c03183ce8e43 0x104c30d4c1d8bd2 0x1a645c78510983f) (w 0x12ea610c141171f 0x16dc3124c2386f2 0x309e03d8180984b 0x15ca05ec0bd152d)) (q (w 0x6e415445738376 0x79e0da81e68553 0xa9a2bbc1bb0aed 0x6dc11342a78372) (w 0x8a60db8228844f 0xa92115c1b70455 0x6e44f342a58372 0x7a60da81e893cf))))) (q (q (q (q (w 0x19ca54bc6a31715 0x15ec2d846738d36 0x19662bf86588b63 0xdaa4c7c6a5131d) (w 0xd1c1de436b868a 0xee61a383b8877b 0x16ca10fc1af043d 0x15ec2da45b38af6)) (q (w 0x196e2bf865a8b6b 0xa5214bc1b1052d 0x6c414942958362 0x17ee2be85fa8527) (w 0x116a22fc34908bd 0xd2422e445b8692 0x7760d681dc88bb 0xd9a1b4c34506d1))) (q (q (w 0x6cc2b64367868a 0x15ae0d9856a8adb 0x27922b7c1b30add 0x40423249e58a8a) (w 0x25be2a5896e88cb 0x274a133c69b04cd 0x6c43854b8b8a8a 0xeee1a383ba8e17)) (q (w 0x294255ec1af1579 0xd1c5ca4a518a82 0x29062a28a40972b 0x268222ac34908a9) (w 0x1a744c549a18a8a 0x30a634f89da9317 0xa359c6b30005 0x1aac00146b58d6a)))) (q (q (q (w 0x1ab635680028d57 0x6f2001c6af0005 0x1bac0de46af8dd2 0x1bae37681bc8dd3) (w 0x6f2376c6ef0379 0x1bdc0fc41bd8de2 0x8e637e823883f3 0xd4a15ac7110569)) (q (w 0x1da424243538e7e 0x1a663ff8698890b 0x8e236cc7f10db1 0x1fc415a42398fe2) (w 0x12163f88484856b 0x1b1a368c7e70da1 0x1f240fc46c78f92 0x1b4e3c786d283f3))) (q (q (w 0x1b5236dc78f0db5 0x1fb43c946d58e76 0x1bc63f687468ddf 0x1be2365c7ed0d95) (w 0x1fbc35546f78fde 0x1ba63f786e88d57 0x1ab21a9c7ef06a5 0x1f8437546ad8fc2)) (q (w 0x1be63f087408dd7 0x1bb2001c7c10005 0x1e1436746ed8f82 0x1bf63c287508d9f) (w 0x1aca388c7850ec9 0x1e143a146b38f0a 0x1ad639686b48e77 0x420dac1b50021)))))))) (q (q (q (q (q (q (q (w 0x6ec00841c38386 0x6ae0d580108377 0x420dbc1b70021 0x70400841b98372) (w 0x1cb644580108383 0x4239fc89d0021 0x2284008474190ce 0x1d1e45680108e87)) (q (w 0x423a8c8a90021 0x229400847659162 0x4640480108ed3 0x72a004c0090395) (w 0x3c0e5400d801a 0x72e1a5856c801f 0x15ba2b5c34b0ad5 0x15e40e5456d8696))) (q (q (w 0x15ae2bc856a8397 0x2c1a2b6c5790ad9 0x153c5f4456f87ce 0x1e3e2a58b888f0b) (w 0x27623c9c69b12b1 0x79415247c194ba 0x89c2ce81c90f93 0x6e4185847706fe)) (q (w 0xf8459647e18196 0x1fb616789e68fcf 0x1fbe00680090371 0xcfa3f8c3e10819) (w 0xec45c847ff8632 0x11dc06586489013 0x222e30385cc90cf 0x22762d385a9134d)))) (q (q (q (w 0x12aa450c6b30e1d 0xbf2452c6771486 0x2f82454c319026e 0x197432348ad877e) (w 0x256609c87849163 0x19324ecc48916e9 0x602583c6490916 0xf4a5bac40114fa)) (q (w 0x103c2048b8980ba 0x104c135861897d3 0x30b632f8c009857 0x166a617caa30c31) (w 0x291c1a14c319762 0x30d64cb8ba89867 0x193261bc2471559 0x1ad43cb4c398ace))) (q (q (w 0x30f602d822a9877 0x30fe1a1897f0cf1 0x18ac312825f0b3e 0x310e35a87669883) (w 0x3116140844b0c95 0x30e6140844b1871 0x2d92623c1391709 0x13dc6164b658502)) (q (w 0x312e2db8a5e9893 0x2e52626caab0ead 0x25dc19f4b9588b2 0x229607688a4989f) (w 0x161c28787810f41 0xcfa628c3b106c2 0x1d642004c53948e 0x315e1c2840e98ab))))) (q (q (q (q (w 0xf4c62cc05d000a 0x257419f4c5b97c2 0x317e1898a4898bb 0x1ea2630c0db0985) (w 0x1ad43d54c638e76 0x16c2633c5b118cb 0x1dc2634c6e90f4e 0x15a425485d515f6)) (q (w 0x31ae22983b106c2 0x314a4e5c06f1395 0x61c2614c6d8632 0x30de61b862498df) (w 0xda635a874b06d1 0x12fa638c2d30d09 0x1ce41a14c738896 0x31d61b085868e73))) (q (q (w 0x143a63bcaab0ef9 0xbc2624bb39766 0x31ee2cf862498f3 0x31f62ea82330bf5) (w 0x12fa22ec76108b9 0x14ec1ad4761820a 0x1adc3df4c7f8a72 0x320e22584ba9903)) (q (w 0x106452c4c8586ba 0x12ec062847a990f 0x16e42c94c898986 0x12fa646c3731917) (w 0xdcc2c94c8f830e 0x324e2b88c8c9923 0x32561cc83950c49 0x325e315839f0c4d)))) (q (q (q (w 0xd0a64cc1050985 0x28142ab4c9b84be 0x15c42f34c9d8f6a 0x198c2318646993f) (w 0x328e1b9859a9943 0x164a652c6650c91 0x2ec22d4ca78ace 0x179a05dc6390c6e)) (q (w 0x156a654c5ff078a 0xdcc25d4cab8832 0xcfc5038556995b 0x32c66278790995f) (w 0x16e45a082db0b35 0x56c5974cb386e6 0x16741cc8594996b 0x2fbe5f78556996f))) (q (q (w 0x28aa63dcc7b0b0d 0x20439e4cb98632 0x32f634686469977 0x327c65fc3e11839) (w 0xdfc2614cc18ae2 0x331664a84ba9987 0x27ba663ca1302fd 0xb1a664c39d0746)) (q (w 0x33246624ccb8502 0xa743244cc58bfa 0x18fc34a4ccd8cca 0x2c23b4ccf983a) (w 0xd842544cd1879e 0xd5c1ca8c8899a7 0xd5c1b98c8899ab 0x336606d8c7299af)))))) (q (q (q (q (q (w 0x27bc60e85b90ae9 0x149c1ad4cdb8bfa 0x44c6614cdd8a56 0x33861ba84c299bf) (w 0x16542c9803503cd 0xdcc27884c299c7 0x1a241688ce299cb 0x12c2673c59517e2)) (q (w 0x179a22bc45701e2 0x17041ad4ce98bfe 0x32ee20a8cba99d7 0x33b627884e706b5) (w 0x3242677c5bd0b25 0xe5c5fe4c918b7a 0x13e41ad4cf18b26 0x39c4d04cf38a02))) (q (q (w 0x123c1f2895499eb 0x33de5968bda92ab 0x339a67cc5ff0c49 0xb7c3414cfb8b6e) (w 0xf145da4cfd8cd2 0x1fe45558636976b 0x340616f868499ff 0x16fc681c2e10d11)) (q (w 0x341e10086889a0b 0x34262fe85c30c4e 0x17f465fccbf0bcd 0x343611d827a9a17) (w 0x28a2687c3ab0bd9 0x2d844f74d118732 0x1af620986bc9a27 0x334a5cac44f1729)))) (q (q (q (w 0x2d8467c4cd388a6 0x1ff63fe8cd299f3 0x18aa68acaab0ff1 0x19846804d178826) (w 0x34665f88ce29a03 0x18ba68dc4730c99 0xc341524d1d84ee 0xc3615b80c7059a)) (q (w 0xd6a68fc0e502fd 0xa743254d2187ca 0x14a46764d238cc2 0x1a54194853c9a4b) (w 0x182434a4d278cba 0x219e43386469a53 0x3242695c0b10d65 0x15c46734d2d8ae2))) (q (q (w 0x34c61bc85929a5f 0x34ce204839717c1 0x89a69ac3c106b5 0x15a42c34d378482) (w 0x7bc4d34d3986ba 0xdec4d984c29a77 0x34f63338b569367 0xd5c69e4d3f86b6)) (q (w 0x35062098a589a7b 0x2bca6a1c66706b5 0xb8c68c4d4586de 0x16f45794d478d12) (w 0x352e34686809a93 0x32226a6c4d11719 0x10326a7c35706da 0xf2c2f78d5180b6))))) (q (q (q (q (w 0x355657b84089aa7 0x155a674c3c119d1 0xd5c29e4d578fca 0x9bc13986b69ab3) (w 0x16a40e985889ab7 0x357e1d5840c9abb 0x166a6b0c3e11671 0xe642044d638b3e)) (q (w 0x359e1e5840c9acb 0x35a62388111097d 0x14726b5c65f0c8d 0x25d26b6c47302ce) (w 0xf8c31249758782 0x35be21785b7144a 0x2b5a6b8c3c10811 0x10d459f4ad7885e))) (q (q (w 0x35ce23884be967f 0x30226bac5b71a5d 0x332459c4c0986aa 0x35e64bc87909aef) (w 0x1a526bdc2010c59 0x103a6bec62b0486 0x2e261bc8a251712 0x19e26bfc36d17d1)) (q (w 0x16f43404d819aae 0x361610e85dc9b07 0x166a5ffc1e517fd 0x11ea6c3c1e506fa) (w 0x3146114d89890e 0x2eba6c5c3790986 0x26c26c6c0c90182 0x1a226c7c5930746)))) (q (q (q (w 0x33ba6c8c5bf05ce 0xc6417f4cef86de 0x36560fd81e69b27 0xd6a6cbc2e3066d) (w 0xb843414d9987ce 0x184c1a14d9b8b7e 0x25f4397855b0cf2 0x26543fc86c1140a)) (q (w 0x367e3c6861a9b3b 0x12aa6d0c371081d 0x261c64c4da388a6 0xdb423884ba9933) (w 0x143c3b684b09b4b 0x369e50b82fe8edb 0x36a6236836d0975 0x2fa26d5c4fb1451))) (q (q (w 0x36b61aa83971992 0x17046d7cd4b0c49 0x1a126d9ca291b63 0xfa434a4db58cd2) (w 0x1a5424a835a9b6f 0x25543404db987ca 0x36ce2b08db29b77 0xb226dec6650d29)) (q (w 0x297c1ad4dbf8e3a 0x37063cf858694bf 0x2bca6e1c4331451 0x367c2ad4dc5886a) (w 0x37260a085109b8f 0x6d26e5c5711361 0x130a6e6c031018a 0xc646584dcf86f6))))))) (q (q (q (q (q (q (w 0x374627784c29963 0x29226e9c6c11851 0x4144164dd58632 0x376618c83409baf) (w 0x232452784e11bad 0x15c42f74dd78aa6 0x130c243824c9bb7 0x377e5a2837b1bbb)) (q (w 0x22ea6f0c4e11719 0x13846574de38762 0x50c0a386b4995f 0x98413286ae9bcb) (w 0x14d4298835a9bcf 0x14d61ed85fa8a63 0x2a0a6f4c315067d 0x9940de4deb8882))) (q (q (w 0x82c3444ded84c2 0x14725cfcb9f1742 0x344424ba182ca 0xb46ca4def801e) (w 0x37be0048dee9b2b 0x37c624884870c8d 0x121c23b4df38ae2 0xd6c1f385ea9beb)) (q (w 0x37e602683ba9bef 0x2a1a290c48f0a41 0x33e45a44a8781ce 0x17c468b4dfb89ee) (w 0x37f61ef83d29a2f 0x30fa6ffc6a51329 0x221261fc26b0b42 0xd6a700c091011e)))) (q (q (q (w 0x277468d4e038746 0x19843244e05910a 0x90c3154e07853a 0x30459988849c13) (w 0x4e42a581809c17 0x383e1b7835a9c1b 0x27846cc4e118a52 0x1f1a709cb790bce)) (q (w 0x385e0eb8e158662 0xdec261895517a5 0x103270cc9b914ae 0x2bcc4db4e1b8132) (w 0x387e4aa84ba9c3b 0x38864dc84371c39 0x102a711c0c11135 0x38961bd8b450056))) (q (q (w 0x102c0478e230a39 0x389470e836d098a 0x38844db89b914ae 0x26e4047840c9c3b) (w 0x2442054e239c42 0x26ac63d4e2586f6 0x26dc2378e1c98f7 0x388c44d4e1d94ae)) (q (w 0x26e452b8e251c3a 0x2442074e1d9c42 0x2bdc2074e2386f6 0x26dc52b89b91c42) (w 0x8ac34983109c4b 0xe8c13b8625066e 0x30c0888af31542 0x101c25d84c50182))))) (q (q (q (q (w 0x388c44d846f1c4a 0xf245778e2114ae 0x38964dc89b71c3a 0x26242cd81cd04b5) (w 0xd0c61f872f10f2 0x1a5c207806f04d6 0x131c712887d1c42 0x295c25d8ced1102)) (q (w 0x26dc4dc8e1d077e 0x44408b889a9c4b 0xe8c7124e2794ae 0x295c4dc836d0976) (w 0xea467688809c4b 0x226a714c59f0b42 0x295c712846f1c46 0x26e44db83c91c42))) (q (q (w 0x38764db8af31c3a 0xf24710c9550811 0x38ae14686389c4b 0x3862716c4350811) (w 0xf9c6a94e198056 0xdec1b6889b06b6 0x2bbc4dc85e714ae 0x387e70f8b789c5f)) (q (w 0x16c44d4e3195ee 0x38bc70984110056 0x11b423085750bde 0x295c5778e3108de) (w 0x275a709c9b71372 0x220438487991c2a 0x1a3430c86810f9a 0x384c57c86970be2)))) (q (q (q (w 0x3874402826d0b02 0xd0418986948f33 0x385634b87cd12ee 0x38543c98dbb1101) (w 0xaf415347938826 0x1a4418883311c2b 0x7dc3e547938f26 0x2ba42f985f5055e)) (q (w 0x18dc31e80a10aba 0x1b2450287c30bae 0x1c1c4c48aff1582 0x21ac4eb82190e02) (w 0x21f413687990f26 0x25541c38435073e 0x16c02c852906b6 0x104c0378e191136))) (q (q (w 0x26e434b84090822 0x21d443b886d10ca 0x112c57c8e1d100a 0x2a5443f846108de) (w 0x384c52b89b708da 0x1bac3a740a18b02 0x17cc2fa83b9055e 0x177431b863d03a2)) (q (w 0x1eb43e782570bae 0x1b263e687c30e12 0xb22375c5f10c31 0x1a0432786371562) (w 0x26e457b80a08e03 0x26dc28b89b714ae 0x103c01589608143 0x2bcc1b684351682)))))) (q (q (q (q (q (w 0x26dc70e89b914ae 0x2c3c3c547938142 0x25541d2855d1c52 0x14a41b684bb098e) (w 0x1e4c43e842915e6 0x26dc4dc8a570d2e 0x28470e880510ea 0x25541d18c308143)) (q (w 0xde470e8c2315e6 0x295c4dc80a110f2 0x32346c7455d936e 0xefc2bb8ced06b6) (w 0x28443c837915de 0x295c230846d1372 0x25545124793936e 0x26e452b87930f33))) (q (q (w 0x1e4e2ae80a110f2 0x26242f587c30dd5 0x9b412d85770dd7 0xe7c0e6887d1a62) (w 0xd6c02d8b97167e 0x104c03785291136 0x1a5c51284111c32 0x21e41bc8e1d100a)) (q (w 0x11b423789b90142 0x26dc52b855d08c2 0xd6c6e68cb68f97 0x2bbc1df83c90aee) (w 0x11843c984c30f96 0xde44db855d08da 0x295c4dc80a110f2 0x12ec6e684c28143)))) (q (q (q (w 0x1bae375825a8abb 0x16742cf81cd1591 0x1f8c58f47938b26 0xb1c59b87130b36) (w 0x192c14080c30372 0x139c49687930aee 0x36c70f86970922 0x389471387c7098e)) (q (w 0x2842a283791846 0x26e452b8baf136e 0x19dc0e68a368f27 0x33b41d1892d0b36) (w 0x192c1df864f06b6 0x131c06d8697165e 0x30c6c68e270f8e 0x1e4c126802b1136))) (q (q (w 0x15141bc8c231c4a 0x295c5d789b70142 0xefc3cc47cb9372 0x15dc2c983a306b6) (w 0x308c70f87930f96 0x26dc4dc8a5706f2 0x295c71084ba8f27 0x1c7456a47cb9372)) (q (w 0x167c33c87eb146f 0x24b42638a8f0d2e 0x12ea3f5c0a10a8a 0x24a2558ca57091e) (w 0x175459285f10c4a 0x1c643898afb0fc6 0x1fac55889b515aa 0x2be43c98a8f152a))))) (q (q (q (q (w 0xeac06d84c71c3e 0x389c3e38ced125a 0x1f2c1df84c51c4a 0x295c25d89b71372) (w 0x6e23e5c0a10a8a 0x193412680c30056 0x15cc71287cb1be2 0x295c70f84bb098a)) (q (w 0x2bdc3c989b71372 0x1e4e4db8a571372 0xb243cfc79f0b19 0x1fae38482588f97) (w 0x389c346869100a5 0x1a24261868105c2 0x167c4b28ced19fa 0x26dc579836d0a52))) (q (q (w 0x15144948a571372 0x35544dc40538142 0x295c4db87930a2e 0x15dc0e686ea936b) (w 0xe7c2098593172e 0x96c70b88d28dd7 0x1f3436487090432 0x2264491850707de)) (q (w 0x226c023892b0896 0x384c54a8af908de 0xac4b986eb151e 0x253c40b807913c2) (w 0xdb421a8929086e 0x11841f2835b1372 0x1e4c2368517136a 0x2842a28a57136e)))) (q (q (q (w 0x75c38046c98d2e 0x186c4b280530f8e 0x2a3c7098a950d92 0x1a5c01589730dd6) (w 0x145c236892b0896 0xe7c1b689550826 0x24a44a789e101b6 0x10dc40b8079086a)) (q (w 0x1e4c23083e506b6 0x26e44da89b714ae 0x145c20880a10a8a 0x11841f2835b06da) (w 0x26d44db8a570f26 0x2e0c59c40539372 0x1b264f583408143 0x1bae18c869715e9))) (q (q (w 0x130a3c9ca3b0685 0x30c0dc47c79b12 0x14742448d208f9b 0xa924dac3951137) (w 0x193432389b7857a 0x27ae6fe840e9373 0xe0a51dc9f7081d 0x295e26284bf072e)) (q (w 0x1932547c46d0c99 0x2a562368647057a 0x1932558c2311575 0x2ba62368a95054a) (w 0x79a577c69716fd 0x2bd62c9859d03fe 0x9a448e843d1029 0x37742624af784d6))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c16480db15f3 0x103c57b83430e5e 0x24c554881495ef 0x75c34b8af700de) (w 0x15b257bc3351176 0x5c059828d1876 0xb142c68219042e 0x256c12b825b0592)) (q (w 0xd0c39789890e26 0x130a587c1d70d2e 0x2c7e1bd8b45090e 0x205a592c269161d) (w 0x9a44948b7f887a 0x159c2ee4c3184d6 0xd7458789249877 0xf1c2f784110ae2))) (q (q (w 0x86414689271256 0x1c7c12b82fd041e 0x1a5c1a0872f1312 0x2bc2690c89911ce) (w 0x17bc568844b0ace 0x35565188b2f0a3a 0x2dc66aa821916e1 0x179a6aac37315e9)) (q (w 0x176a69bc5ef1a6e 0xe8c2cd4d8d8f5e 0x12fc5a080a09bbb 0x384e1348aee9bfb) (w 0x103270bc3790b39 0xd6a4dac411136a 0x7345cb4e1986e6 0x387e1bc8af49c3b)))) (q (q (q (w 0x2aea710c3c70bdd 0x14f2712c1d903a2 0x18da713c69507d2 0xaf43414e298ad2) (w 0x9b44064e2f8552 0x38ce146863a9c63 0x17aa71ac18500a5 0x61c0294e378be2)) (q (w 0x38ee1ae8b0e9c73 0x9fe206827f0821 0x9ac3c94e3d8792 0x11bc1e488849c7f) (w 0xcd46fe8ddf04fe 0x22f429f88bb030e 0x39060298e35066a 0x95a31dcac10c75))) (q (q (w 0x14fc40a4e438e12 0x14fc41b4e45902e 0x11bc4444e479072 0x37f2724cddf1bfa) (w 0x11b43a34e4b88de 0xa347258ddf1bfa 0xd0c3978713058a 0xa341624e499c92)) (q (w 0xccc71e8e489c9b 0x234471d8af69c7b 0x95c0d7833311ca 0x1a5c1a1872f1312) (w 0x7e257bc1d700a6 0x1abc04685a50076 0x1a9c10882830d8a 0x239c49188d30d56))))) (q (q (q (q (w 0x6bc0258af70a7e 0x1c4c12b825b058a 0x3a439787351312 0x1a5c71f834301be) (w 0x75c19983ef02f6 0xb2201dc05304d6 0xa2c35586cd01f6 0x96c17e821700ee)) (q (w 0x2624389871f04ae 0xc646ec81410e5e 0x239c44c88d310ae 0x14c0bd86970a7e) (w 0x6340c98e4515ee 0x9ac71e803b1c8e 0x390424c869703ae 0x14c71a8e390666))) (q (q (w 0x1d0c0da8cb68077 0xefc1e4857706b6 0x11b4230846f078e 0x61c6ef8dfd04fe) (w 0x23601d80531c6a 0x7e645e853f1175 0x103c71c89f7175d 0x23458a83791662)) (q (w 0x28ec5d7403b8076 0x932046c3791662 0x2472362c4870966 0x95a4fbc9290a7e) (w 0x97c4b446ff8dfe 0xf8c58b862b0432 0xd6c4f1840d0782 0x377c01d89f70d2e)))) (q (q (q (w 0x2c540eb83331596 0x131419a81f9011a 0x123c02986c51682 0x97c2cf89629477) (w 0x2c5c31586250432 0x278c20683c107c6 0xd741b6848906b6 0x75c51d84bf0986)) (q (w 0x377c565808d162a 0x14c19a81f90666 0x2aea01dc03b13ee 0x166a0fcc34b0af2) (w 0x61c01d496386f2 0x2ca41ad403b80a6 0x37f423086c513ef 0x1b141df827e8d8b))) (q (q (w 0xee71a803b1c72 0x2ada13fc9e11135 0xe8c26146c595e6 0x130a51dc625192a) (w 0x6a2565c3a30732 0x332429682290152 0xd5419984c31932 0x28ec565862d048e)) (q (w 0x14c0c2827f0d8a 0x2c62054c03b156e 0x2a41ae8373161e 0x1b14565862d04be) (w 0x61413f833515a6 0x233444688e1156e 0xec02983330a86 0x1cbc38982c48153)))))) (q (q (q (q (q (w 0xdc1a181cd1477 0x130c31683a504be 0x2c0c57983751596 0x233447f828d0152) (w 0x2b4c19986970a86 0x9fc5978ad1066a 0xec55b8053030a 0x95c1078b708153)) (q (w 0x61455b89890f9e 0xe96029833515a6 0x75c2b385951631 0xe9457bc63d039a) (w 0x97c1a1872f0f9e 0xa343628acb0c5a 0x9fc054892911a6 0x2cbc28e8ad10896))) (q (q (w 0x6141998ab70d2e 0x14c01d833515a6 0x1f3c57b82c48153 0x1a5c1a1872f0e26) (w 0x2b4c19988d3051a 0x37f213fc053066a 0x14c55b81850a2e 0x2bca054c03b0152)) (q (w 0x7340eb8b19196e 0x1f3c31e8567058a 0xa344e2872f0e26 0xccc34b8543119a) (w 0x2b44225833515a6 0x2adc0c28dfd08da 0xe9601d80530152 0x9fc362cacb15e5)))) (q (q (q (w 0x2b44054826b074a 0x6146fe844b08da 0x2a601d8ab700a6 0x392a13fc07d04b5) (w 0x2adc02980a902be 0xee02981870076 0x1a145be82bf05d1 0x14c0c4803a8153)) (q (w 0xb4017859c8077 0x12fc1b980a0874b 0xdcc26140a1898a 0xd544f08d7e956f) (w 0x2b4e71b861895a3 0xc6457bc52d10a5 0x243410c8ac51607 0x2432587c697078e))) (q (q (w 0x83c10c8aa315a6 0xc646ec8ac50e6a 0x2974587852d10a6 0xec4e88a310d2e) (w 0xccc214826d0a82 0x104c30c4ad380a6 0x17ac2068b0f8be2 0x864551890d15ca)) (q (w 0xd045628735041e 0xec51886970632 0xccc4674b1584d6 0x24c0c78853162a) (w 0x28c40298ad31026 0x14a569c5410076 0x2c3c5e94b158666 0x8644868ae50bd6))))) (q (q (q (q (w 0x1c7c55182ff041e 0xc641a0872f0e6a 0x58c0af88531406 0x28c434b813102a6) (w 0x9ac58a8a5d13a2 0x2c3e01d80530a82 0x27445188ae51369 0x17d40fc4ae58076)) (q (w 0x2c5e02480b70506 0x176c2ee8019039e 0x1eb412b82ff05f6 0xd0439789890e3e) (w 0xeac19a88b91606 0x27445188697136a 0x2b9448682191122 0x2974569806f161e))) (q (q (w 0x14c2a0826b162a 0x135433b40198076 0x2c3e296885695a7 0xec00c89d10632) (w 0x2b940988d20962b 0x96c10c806f124e 0xec4e88a3104ae 0x9ac1a0872f1312)) (q (w 0x2c6634b8b150032 0xbfc2ee8b170bb5 0x1c7c3d6825905f6 0x7540e782191312) (w 0x2c641d589270e5e 0x6144da8ae50682 0x14c34b88bd0312 0x226401d89d11462)))) (q (q (q (w 0xcd458a801904d6 0x344094401980a6 0x11e62448478962b 0x14c00c833314b9) (w 0x150449440198076 0x6600c803b121e 0x27b258bc1d71249 0x2c664888b03051a)) (q (w 0x2c12594c697067d 0xd6c5018b0586e2 0x159c3268b7708e6 0x1eb417d85dd0502) (w 0x2c64594872f0e3e 0xf24572890d0432 0x6244da83ab077e 0xccc52e83351172))) (q (q (w 0x274400c8a31030a 0x2c0c34b80530076 0x2744029833314ba 0x15cc65e4b038076) (w 0x287c7088c9508e6 0xd5c21a8b05081e 0x26d41e48ae515e6 0x62400c8b030a82)) (q (w 0x28c44e88053030a 0x30c43154b198076 0x176c1a085f104be 0x1c9438f8afb0e5e) (w 0x26d41d5869705f6 0x249c10c8a310032 0x27440c2818915ca 0x297458c892b051a))))))) (q (q (q (q (q (q (w 0x150445e803b0666 0x6602983351606 0x20e440b80ed1c25 0xc6442b818d031e) (w 0x2c64495828d0032 0x29745818541117a 0xec02983350666 0xee2db85948033)) (q (w 0x2e92029c1cd04ad 0x270453f49d18826 0x28c6315862504be 0x9a434b80ed0f25) (w 0x65c0ca881516da 0x29762a38a150032 0x1a2253fc097154d 0x192c48f4ae58ac2))) (q (q (w 0xd74256844b0c6a 0x19e4327859f0b36 0x151c34b84d50cee 0x16f451444ad8502) (w 0x12b44908ae50c6b 0x1dac0768aef0a8e 0xd0c399897d0e5e 0x6434b819516da)) (q (w 0x65c40a8269142a 0x29740e681d716d6 0x12b62a38a150032 0x12b4572c3351175) (w 0x175a256c547142a 0x28a2577c2190ad2 0xa343754b0386de 0x2d9c32f80ed123e)))) (q (q (q (w 0xcd41998681146a 0x2db42a3819110aa 0x167c00c8a15032a 0x2a8c21c8b6f0c36) (w 0x9a420983430e6a 0x1a5c50a8197102a 0x28b400c854716b6 0xd6c2b889d88dd7)) (q (w 0xdbc48f83d3146b 0x1034207828d07c2 0x2dac199818916ce 0x297407681d7058e) (w 0x1c4c0ca8b6d145a 0x205413483430e5e 0x285434b8547032e 0x151c57280190dd6))) (q (q (w 0xf045a646eb942a 0x2d242b286310aee 0x262412d81cd0b2a 0x9a434b83430e5e) (w 0x642a38197102a 0x1bac33f8a2d142a 0xcc445d4a5d895a 0x86401e8b6701da)) (q (w 0x247c2b8891b0436 0x225448b859514ba 0x2db40c8885511ca 0x131c39986d1032a) (w 0x1bac5a483d50cfe 0x262412d81cd04b2 0x12b434b83430e5e 0x151c0cb881504d2))))) (q (q (q (q (w 0x2b9252eca150032 0x96c52e8b6b03ae 0x9a41a1872f1312 0x285434b8197102a) (w 0x2b9252ec5470032 0x1cc01e8ae581da 0x239444a891714ba 0x6545b6819110aa)) (q (w 0x9a41a187330da2 0x285434b8197102a 0x1bac5a483d5098e 0x18b2039c5470032) (w 0xbaa375c439186e 0x6540398a5d866a 0x1ce50a8019095a 0x186435385f90d5d))) (q (q (w 0x108c01c80d1019e 0x1a5c01e8127024a 0x640ca8a5c895b 0x2c540de4a5d942a) (w 0x342d9822d0726 0x1acc16f82e10f56 0x38407588bb0d6a 0x225448b84ad01da)) (q (w 0x19bc023854711ca 0x1a421180a281c3 0x3ac116c6b50e8a 0x4a409380d3019e) (w 0x245c07081f70b5e 0x11c2a388e5112a 0x33c03b822c81c3 0x7dc0f8812304b6)))) (q (q (q (w 0x1ba418f817480ef 0x186405185f90242 0x1e9c1a980690846 0x134c25080770b66) (w 0x297433780e10996 0x239444a89170b02 0x64442a8073008e 0x1cbc4c4819516da)) (q (w 0x1ccc36887310db2 0xd0c39a86c71546 0x65c40a82690d2e 0x1a650a80190a8e) (w 0x103420884330709 0x141e580778032 0x19c2fa82388147 0x19e13483210426))) (q (q (w 0x13ec1e183850815 0x25400280191692 0x48a070ca2d142a 0x27c35a825b003a) (w 0x5d40b880b7013a 0x1adc068831f056a 0x1cc436c872f1312 0x1a5c1a187330da2)) (q (w 0x1294256409d84d2 0x1d1406984cb090a 0x384340864f013a 0x245c30c8c2b0846) (w 0x2db402388e5112a 0x2a8c39986d1032a 0x28c48d80670e6a 0x1cc45168073012a)))))) (q (q (q (q (q (w 0x205413486970686 0x28540c88855032e 0xf2033c5470032 0x219a04ec4a50936) (w 0x38204fc65d0a5e 0x38a432786810aca 0x17cc04e809f123e 0x28c48d857300ce)) (q (w 0x16842d285a31242 0x225448b806916d6 0x1cc04a804711ca 0x6545b6819110aa) (w 0x1ccc368872f0f9e 0x205413486970686 0x65c3758b6f0a8e 0x19e00c8a2d142a))) (q (q (w 0x1a6253849f0079 0x161c05185691235 0x28b450a80950b02 0x64581840e813b) (w 0x3865168a15012a 0x247c04f8b231241 0x2dac051809d0ae6 0x104c211806901c2)) (q (w 0x1bac5b780670c36 0x11c4728895122e 0x21545168073012a 0x256c0ca8b6d0322) (w 0x1ccc368897d0e5e 0x1a5c1a187351546 0x151c0cb881504d2 0x247a033ca150032)))) (q (q (q (w 0x17cc034809d013e 0x183c30b85c900d3 0x11c4728895122e 0x6545b6819110aa) (w 0x1ccc368872f12b6 0x1a5c1a187351546 0x640cb881504d2 0x246c03382090b3e)) (q (w 0x25405185730a8e 0x16045168073142a 0x103c1cc8c58813b 0x2745b7843900ee) (w 0x25400280190b02 0x19c5168a1500e6 0x3ae34b8b22813b 0x16dc5b78c1f01c1))) (q (q (w 0x2dac075892101c3 0x2a8c033859f013a 0xd0c399873512fa 0x6545b680730d2e) (w 0x151c0cb881504d2 0x382033ca150032 0x185a04ec59f0d2e 0x245c00c869700d2)) (q (w 0x11c2a388e5112a 0x10e42e08c5680d3 0x246c2b9806916de 0x248404e8b6b0146) (w 0x25f43688aa301d6 0x1cbc399873512b6 0x25400286970686 0x64442a8a2d00e6))))) (q (q (q (q (w 0x2054134819516da 0x285400c8547032e 0xe641c240698b3e 0x2d6c2b28d3c813b) (w 0x2d241e1840c81c3 0x25400c86890aca 0x19c5168a1500e6 0xe4633406780d2)) (q (w 0x49c256834d019e 0x2b945c9803d024a 0x239444a89170b02 0xf626a80470a8e) (w 0x176c2ea821303f1 0x34406780391622 0xeac5728125024e 0x16a448d8b6f00ee))) (q (q (w 0xf45b580a30b42 0x2540238005112a 0x64442a8a2d00e6 0x1cbc3d684d500d2) (w 0x3ac39a8aa30da2 0x1a5c1a1873312fa 0x24840cb881504d2 0x6545b6854700ce)) (q (w 0x642b18a150032 0xf61cb83848073 0x19e09e80cf02e1 0x1892034c5690c71) (w 0x18143f740738b82 0x279c15b830b0bd2 0x219a03bc68516fa 0xc2c2f7851719da)))) (q (q (q (w 0x28e32e86470c92 0x28c4f38e030d05 0x192432380cb00ee 0xc1c15240778cba) (w 0x1a541f082b90bda 0xc9c34a40a38c06 0x279c15b87ef0c0a 0x1da067c68516fa)) (q (w 0x32c05180cf1be2 0x1de32e86490c8e 0x28e2f483e30bdd 0x33e03e808b1009) (w 0x33c43780791021 0x3ae1b083fe81a3 0x972090c41d0c35 0x22c4cd41238e0a))) (q (q (w 0x4f60eb8a4a8253 0x2a320f8cb171179 0x1a8465541f784d6 0x21bc09b8850845b) (w 0x4dc42f4239919a 0x215a15ac8db10fa 0x3e45cd4307826e 0x108e20c83fc8727)) (q (w 0x1852242c26b0c2d 0x2c2c34c449b8d42 0x340048746893f 0x3400488888943) (w 0x122423d44a5801e 0x1d02256c519094f 0x132e0078009001a 0x1a54269c4950cd9)))))))) (q (q (q (q (q (q (q (w 0x168e6ab86768acb 0x16722d2ccb70701 0x15c42ca45af8ae2 0xc9c30285648b67) (w 0x17ce24484768bdb 0x23fa2fcc6050bd1 0x209230ac41b0852 0x20da336c86309c2)) (q (w 0x18b234bc92109c2 0x10a44c546c796c2 0x1bae53483fc8da3 0xfea3d3c5fd0c4d) (w 0x11c452b4a4b8762 0x14745c183d094bb 0x2b965be82e887a3 0x143c1ae8c550efd))) (q (q (w 0x2c4632e86949617 0x115258ac5691181 0x183258bc3b3075a 0x462306c69507d2) (w 0xcf258cc4bf17a2 0x29b443a4a3b9476 0xd642244b238d4a 0x2d9e10086269653)) (q (w 0x2dae04780910e81 0x16542c983951535 0x19042ba4b6d8b8a 0x2dc62db862696df) (w 0x21d400c8a0d14b1 0x11225c9c4430826 0x2e4c5144ba587ca 0x2e4c6dc832d034a)))) (q (q (q (w 0x32c42ac4c1f8c12 0x111c00c88750d4a 0xcb44358847183e 0x104c5c98db9064e) (w 0xc9434a4b938c12 0xf5c69d4c1f8cd2 0x15642c485d5046a 0x26ac57d8343067e)) (q (w 0x1fec26f89770f0e 0x1a945c686990d82 0x1a1454882e5104e 0x21dc43688651c0e) (w 0x21ec2a980190556 0x21e42b986810b3e 0x14f423e848f1802 0x30ae0b785530a0e))) (q (q (w 0x211c6158a2910e9 0x17045798c7f10e6 0x17c41f486690c5a 0x36ea615cc1f0bfa) (w 0x1a945c64c378c3a 0x315e2a9801918ab 0x131c3528d790aad 0x19a42a980190d02)) (q (w 0x28a427d868098cf 0x97c30f8c6710ea 0x19a460f8c371856 0x1a34100868a9857) (w 0x30de2e186250c5a 0x183c5148a7109f6 0x18bc5918d4094e3 0x2df4344868d0402))))) (q (q (q (q (w 0x29c443a80190b86 0x319e2e18d7a9647 0x1a343124cab92aa 0x2c8c4aa8cab0d06) (w 0x1a946294b238b86 0x2a4468a86389957 0x2c8e59184ca9523 0xa345484c2b9856)) (q (w 0xb842ca886910f2 0x3424344857703fa 0x197443f864f0b86 0x643528c2b10d6) (w 0x2df2548cb7d0aa6 0x29c443a4cb18cce 0x19a43404a719522 0xe34268845c9523))) (q (q (w 0x155c14683dd01a6 0x19c0b981710ab2 0x1b6450282fd1b92 0x1cc439b871f0ef2) (w 0xc640a0833f0e5e 0x2bcc63f8873108e 0x28a400c88750d4a 0xb9416f882710d2)) (q (w 0x19e2e0887710da 0x1a12069c5fd0d29 0x132c3348a9100ce 0x19e615886b14e2) (w 0x5c600c8c5510e9 0x19c26385c11452 0xf76349862482e7 0x131c3038b4902e1)))) (q (q (q (w 0x255433483dd0d2a 0x19e0b980671646 0x144a0b9c3b110e5 0x11141ad43dd8762) (w 0x322400383828db3 0x33b46fa473188f6 0x15c45f9807694e3 0x8241d185ce9523)) (q (w 0x12417f467f8cfe 0x8644c4871f04b2 0x2fce10c85d69647 0x30ae1d183971309) (w 0x28d41e08603193d 0x18c1134a3586de 0xe040508cc09a2b 0x34540e28ce30732))) (q (q (w 0x32c15080c70186 0x178c51a8571000e 0x28d42f18cc08143 0x34ee5bb835a9a43) (w 0xddc6908d41878a 0x18c2b880a10e82 0x33042b88d408143 0x28d405089dd06ee)) (q (w 0x11da050c0630bc6 0x1d02690c381000e 0x34826a0c37f08e2 0x1d02690c35b078a) (w 0xd541bb8c1d08e6 0x19345838d411a42 0x15c42f180630142 0xf343a040a1946a)))))) (q (q (q (q (q (w 0xddc65e8cd108e6 0x17a451a835706e6 0x178e2b880a10146 0x15c405080a31a76) (w 0x14650838099a3 0x178c1ad8cd1079e 0x28d42b880a10146 0x2f9c2b88ca08143)) (q (w 0x19e22f1c0a1193e 0x1354254876b0fc6 0x112c246812f104e 0x173c323869b0412) (w 0x37cc2fe866310fa 0x167c014803317ce 0x178c4388bfd0702 0xd742b888730a92))) (q (q (w 0x327c4408a3510de 0x2ddc5f345e38142 0x178c2b880a1193e 0x34412f80aa8bc7) (w 0x21f25f3c25d04ae 0x33c1ff841d0c5a 0x3292067c0ab100a 0x132c6718cd18532)) (q (w 0x1c1c3ad80cf03f6 0xd74570805517ce 0x83c64f824110de 0xe641ca80a10bde) (w 0xdcc51a8a330736 0x15c42f18cb7039a 0x33e2398cbc80ab 0x4bc41384d51149)))) (q (q (q (w 0x19342258dcd017e 0x7844348d370546 0x21f4265869b03fa 0x327c12085fd0cca) (w 0x219c32785710bde 0x28cc02a8741019e 0xddc1cd8cb710e2 0x178c1ab839706e6)) (q (w 0x15c444080a1193e 0xa6403b4055946a 0x27a453240a18c92 0xa645fb84cb0c0a) (w 0x15c432e80770c92 0xd6a02ac055019f 0x132a1bbc5ff0b72 0x141118af519a2))) (q (q (w 0x26142b8859d03fe 0xa74113422380aa 0x132c2f1c6650c92 0x15c42ce81ff0482) (w 0x22961118055130a 0x88c2b881c90bc5 0x1f263e487408bc7 0x1f2400382a115e9)) (q (w 0x1a6c5c847c98b3a 0x229464f83ab10fa 0x11c450a88810896 0x11cc43986490cba) (w 0x88411187c90c9a 0x16740ff85e30996 0x28ce02a89850ae2 0x19d251acb930c55))))) (q (q (q (q (w 0x9b412b870312fa 0x1d041d280ab100a 0x28cc34d839f074e 0x220451a887d0b9e) (w 0x1f24324864f0cba 0x132c11d823f0442 0x83c11188a50bc6 0x16740ff81cd0b3e)) (q (w 0x88e02a89850ae2 0x136c11fc7df0cb1 0x19e433a82630d6e 0x2a8c3f1861704ce) (w 0x209c16287190e26 0x219457a8031025e 0x1a6c2ce81cd10ee 0xa6415b82bb10d2))) (q (q (w 0xaac33286490502 0x173c6c784cb074e 0x17f4302888110fa 0x7fc2cf8631019e) (w 0x17c402a89850b3a 0x1562b882230bd2 0x1032067c2db0985 0x1a946194223878e)) (q (w 0x15a44d687fa84c7 0xaee229876c84cf 0xb6e46484d51059 0x20e226dc39f0b9d) (w 0x24b22f1c4cf09aa 0x1db62f1884509a2 0x1f2648384e11069 0xaa2452c4e1104d)))) (q (q (q (w 0x190e15e86430196 0x244a4d6c44b0c99 0x23ca3b6c76d0f92 0x2f6a519c83309a2) (w 0x372251ac4bb0732 0x3425c8c44b0f02 0x26da5f3c439088e 0x12fc32380c305b2)) (q (w 0x26de5838df108c6 0x255a02ac05510fd 0x21aa65ec35507a6 0x22da690c331066a) (w 0x22da69dc8c50832 0x1fc35a4d418116 0xc645054d578e8a 0x148627585209417))) (q (q (w 0x35fe1aa83590a05 0x15ba01cc4990071 0x324256456f848e 0x178e2f187c8895b) (w 0x30423e4c09316d5 0x3c3f74b6b8a96 0x304621a80728fdf 0x2ea26d1c5471b45)) (q (w 0x15446134ba98a92 0x33561ce8cd4984f 0x334a4e9c54b13a5 0x153c22b4cd38a92) (w 0x36b61ce8dac88af 0x37fa5e3c54f178d 0x6cc0fc4dff8a8a 0x2f7e3508bde83f3))))))) (q (q (q (q (q (q (w 0xcfa2f6c1c90bd9 0xd2422e4e038d4a 0x1ff62a487fc88bb 0x2eaa4d7c69b135d) (w 0xd544564bab8a92 0x2fee3508bfa915b 0x1212657c69d195d 0x6b471244858d42)) (q (w 0x22762bd889c9c27 0x1f02543c54f150d 0x153462847c19502 0x310634f8c4098a3) (w 0x2e9a116c5430459 0x13c46a74ba78d3e 0x108e2a184229c4b 0x32e25efc54317bd))) (q (q (w 0x1a8c4e24e298a7e 0x2fee2a18bfa9c6b 0x336a404c5491011 0x151c15d4cdb86aa) (w 0x31ae2a68c6a8577 0xffa61fc6a3187d 0x15041b0841b00fa 0x18428d83d28a83)) (q (w 0x31e60158c7880c3 0x26d271bc5690b11 0x1e5c2b64e39878e 0x38ee1c184c28f2f) (w 0x38f62ca8cb70b9d 0x17a468acd150bcd 0x18c11d82269c7f 0x23da720ca65193e)))) (q (q (q (w 0x1d92722c817083a 0x391e004800d001e 0x1aa22d2c5a50b39 0x26d2724c0050796) (w 0xec42ee4e4f8792 0x394e060816c9ca3 0x1b2022c3a70089 0x114c31b406d87da)) (q (w 0x39562698d2887db 0x24006800f0375 0x396600781b49caf 0x3592395c6ed0e55) (w 0x19d26b2c5cb073e 0x11b43234e5b8b42 0x397e2368bd09cbb 0x4ce09a81330d69))) (q (q (w 0x3062730c0e30d69 0x1ac0ba4c19879a 0x5d66ad874480d7 0x398e1cf839d0d11) (w 0x2012732c10b104d 0x3b45644e6784da 0xa341634ac989aa 0xb7c1708e569cd3)) (q (w 0x26543ad84009cd7 0x39be0c4840e9cdb 0x62738c5230031 0x3c4154e738ac6) (w 0x1da273ac009001a 0x39de007800d0012 0x39e60078009036d 0x3c0068009111d))))) (q (q (q (q (w 0x23ec0eb88b69cf7 0x39fe6dc862a9cfb 0x4dc42a4e818c0e 0x3a160c089d31d07) (w 0x3a1e12b87af17e5 0x363610c8d8d13a9 0x95a744c5b719c5 0x1a0a3e8c6390fa2)) (q (w 0x15a448c4e8b8cba 0x23dc1d889149d1b 0x3a0e0a58e829d1f 0x1a522afc55f0d01) (w 0x2c041624e918cfa 0xa342b481d717e6 0xf642408c629603 0x18e41c581f50b6a))) (q (q (w 0x16242c685dd0c7a 0x15a410c8b0104ae 0x1c6457d89ab145e 0xa3416287151582) (w 0x19f4694471583ae 0x318e03e89009603 0x3a4e07c80e51069 0x230a5a8c1d716a1)) (q (w 0x12fa74ac8b30432 0x1a7452c4e9781b6 0x378634e8de09d33 0x3a6e00c88d3105e) (w 0x644958de11085 0x3c0048a1e9d3b 0x1a744d14e9f801a 0x5040a588469d43)))) (q (q (q (w 0x15242a5886e9d47 0x3a9e09c884c9d4b 0x20bc43580e7119d 0x20b407388b89d53) (w 0x39441e4eab9d26 0x271c4e94ead83ae 0x1a742aa49c784b2 0x243a1455589c2)) (q (w 0x1282757c00d001e 0x75c4fa44a1801e 0x235c43580e500f2 0xff2758c82f101a) (w 0x3832508c2591422 0x1e44e349f393e6 0x390e72186989d67 0x3ad646481d7127d))) (q (q (w 0x3aca75bc07913a5 0x10f43164eb98432 0x3af62368dfc9d77 0x3afe1cc83a31299) (w 0x3b061ca839d1299 0x30c0dc83c91469 0x397c4a6864b0b1e 0xd6c6b0849513b2)) (q (w 0x2e0c75e8b2f1d7e 0x22c4c94ebf88da 0x15445ba499397be 0xd84045840096eb) (w 0x3b1607c82c89d87 0x96c12b804b1561 0x1bfe37f833c9563 0xb142c4864f16c9)))))) (q (q (q (q (q (w 0x25f435c879d0cea 0x1aee35d812096cb 0x95a2fcc2210bf1 0x9ac1a04ec7841e) (w 0x18a621e86289d93 0x462165c28b0595 0x2c00282e505be 0x3b363348a849d97)) (q (w 0x27d2767c08b11ed 0x22c0c14ed18116 0x9a403c8a8c9da7 0x38ce2298e329dab) (w 0x24e257bcaf71209 0xffc1fe83610762 0x230c0eb89389daf 0x252276cc25b13aa))) (q (q (w 0x39ea76dc6a30d3e 0x192a76ec2e505ce 0x30c25f429f853e 0x369e6d385129dbf) (w 0x282c770cc7f10a5 0x1e40c04a0b8d4a 0x1e44384ee38296 0x380e4bb8e029dcb)) (q (w 0x214a773c97f0679 0x356c3ef4ee9833a 0x2eee26e8bba9ab7 0x224a775c19d1025) (w 0x103a776c327064a 0x2445534eef80de 0x357e0378d5e9de3 0x2f4a779cafb0bad)))) (q (q (q (w 0xf246e64ef58826 0x3be61e38bd29def 0x3bee04783c90819 0x1a0a77ec1470d4d) (w 0x13fc3424eff8b6e 0x3c0e2a28c529e03 0x17fc782c3c10bd5 0x17fc1e285ea9e0f)) (q (w 0x48613a8120878b 0x11da784c1971025 0x214a785c64d160e 0x1db47504f0d8322) (w 0x3a8648380191226 0x224a787c0f50d4d 0x1442788c32b065a 0x16ec3d34f1388ba))) (q (q (w 0x182464b8c7e9e2b 0x2afe3278abe9e2f 0x2ea20bac41f02e9 0x325c5794f198ef6) (w 0x6465589069e37 0x1206240865a9957 0x196e00c85231429 0x3c7629785c10d8d)) (q (w 0x1c8278fc14f1791 0x97c6194f21851a 0x3c9620c8e989e47 0x396a18ec31d0d5d) (w 0x22c5624f278d36 0x163410c856c9e53 0x3ec00b801f04ba 0xa2c6f386ef0d96))))) (q (q (q (q (w 0xb141648e4d0506 0xe2c2da4f2b83ae 0x1a222dac5890b1a 0x9a47844f2d8b7a) (w 0x18ac5508bea9e13 0xd9e1fc836697d7 0x24442b3864f1c55 0x37ec6978d190d02)) (q (w 0xb121fcc8b90b6e 0x73c1624a6194c2 0x34be10c890c9a33 0x1abc6fdc1431df9) (w 0x3bf60778f0e9c57 0x85c0ea81cf1571 0x86424f4f0f8422 0x1ad43cb8d5c893f))) (q (q (w 0xb223cbc28b1572 0x75c13f4f2f81b6 0x3c0e3528f0284ff 0x243a798c7a7121d) (w 0x17c412f826b16e2 0x243410c85d704ae 0xd6a799c5670ae2 0x120431e4f358c0e)) (q (w 0x1f7c2b584818c72 0x3cde35786b70dde 0x3caa79cc57100ed 0x99455c807f1bc2) (w 0xbcc12e8257002e 0x1c743ce82c50592 0x75c34c87f90e12 0x2e9a6f0c3170d4a)))) (q (q (q (w 0x3ec47984e1087a 0x204c365807f0106 0x9946f38ab9121e 0x95c00b826b04d2) (w 0xb2414582f304ba 0x224448488e3058a 0x1652795c315062e 0x2afe2b88649157e)) (q (w 0x1342fd826b13a9 0x24342ee85d707b2 0xa041798ab9157e 0x242435b87bf11c6) (w 0x3cee18a8891062e 0x214c2b88cb718fd 0x3cf64678cab0632 0x17745e480511a55))) (q (q (w 0x2f3479e890d0432 0x1abc37781cb1e76 0x7340ea81cf037a 0x1c2438e897d1e56) (w 0x1a643fc8aff12ee 0xc5c35286310fee 0x244c6f0890b062a 0x22e400c89071956)) (q (w 0x238c4848891119e 0x1acc10b8f1e9a57 0x18f432880b508b6 0x1c443fb8ac10c72) (w 0x38d429a85da8e23 0x1acc08f80511d42 0x2f246fd80b101f6 0x1efc388856b0432)))))))))) (q (q (q (q (w 0x1abc35b86cf0dde 0x393468c81d5037a 0x2f3457f89770e3a 0x244414687f70d32) (w 0x24244718de11a56 0x1a9400c88b91122 0x32ac18a8317120e 0x98a08fc913119e)) (q (w 0x15cc2fe890f04d6 0x2c4429c852d10ce 0x160448380190cba 0x1b3c72689108d9f) (w 0x640eb86990e3a 0x214c18989070d4a 0x32745f946cf8632 0x159c2b884c7121a))) (q (q (w 0x14b42de88670d02 0x2c442f8853918fe 0x241c35280190cba 0x14b448247119216) (w 0x53457b4c9d829e 0x8645e48c9d0d66 0x1bbc3ef84810ad6 0x73c0de86af0d6e)) (q (w 0x2b0438e8e4d03aa 0x244414687f70d32 0x242447186cf0e22 0x241c35280191122) (w 0x214c18a83170626 0x32ac08f866f0632 0x3cc208fc8b9119e 0x162c12f859f0b42)))) (q (q (w 0x1b3e00b801f04b6 0x243a377cb971619 0x2bb42f8859f0c2e 0x2bde2b88a650b2a) (w 0x6f42b586530c71 0x5c55c4c9d8f2a 0x21403f86b29957 0x34ae06582a49a33)) (w 0x111c6f0c5fd0c55 0x9ac134890f1026 0xea184be 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,1835103),(28,14630510679),(29,1121528813870399654),(30,1035947225669755014),(34,1049431082355728518),(41,166037463367722),(42,1058472916629209118),(48,128656552321179),(51,1121528809910419486),(52,13651113095330943262770),(53,5760867886269935744369492626636810),(54,1067447680156934282),(57,1121528814205796553),(59,1121529913650462902),(70,1040449725315334286),(78,1049465171377447046),(79,9187573047676722954454),(80,9187577560622870315189),(81,129207784546474),(84,9187577545776375971992),(93,916177787583101432530488442964),(94,116560246309013),(103,972895730301067431),(104,113260302041103),(105,134156593750204),(112,9187559539076864024783),(117,100949106390486919353589774),(143,1008923976758902870),(144,13577380161131920351249),(145,576512432168812558),(148,576512434651783190),(153,123615100178952994481725446),(158,4722830405312002261006),(184,123155906232350),(185,8043492043707663343646),(186,18777373921608059924081185396179214370),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(229,194621209362531),(238,10847144912192706764806),(243,100066833784966),(244,126456253825191),(245,126455112851590),(248,1035951071812124711),(251,4722875441306665140238),(252,29922832695026112912244742),(271,10994736881380184383498),(273,1058466322915647630),(275,102266125508746),(276,128655344107691),(277,128654404575370),(278,1585329197751664719),(284,7600896314770914394139),(287,1837532977048485940),(294,977397681265098894),(305,6510329904),(307,38689869460746878073749542),(318,16107577488),(319,11142297334716589015057),(329,11289668611578937106450),(330,11289920813158069854226),(331,11289920815357093109778),(335,1099011913835569335),(338,837769598330101906),(339,1089971177462849682),(340,1089973376486105234),(346,8855274911783164182555),(349,4243161012353010024470),(357,11437247068317056942099),(365,9150404799260976144438),(373,136351858475160),(374,21475885073),(384,11584965138294637936671),(387,8264843959344266731547),(390,12416606363),(398,960671695881713977011655163933),(425,14499591248083033849922),(435,98530959567315437690675206),(436,2068998919981883390543564107759622),(437,12027736550504451858438),(443,8892398125847945208020),(457,3468379729264902397966),(466,127008760782983),(476,12175256455500821782538),(477,262466865186225991416331452422),(478,12175328519691929477130),(482,1085496717511073962),(488,8634062630277010899082),(494,12765628835850292420634),(501,923334690366144648),(502,13651113095330339184727),(508,61481845721801800238601480998857916475),(529,12322934001327489499150),(534,1013426478418354376),(554,2028466291749516060052333485178886),(555,12618090908207934595091),(557,12470404365078758055954),(558,282280555275775397087943393298),(559,12470512453668838203410),(562,118211795427475),(572,133055269986450),(576,112443752355270242096021554),(578,1657386792527921249),(589,13577312604388730871887),(591,4722848419710847377458),(592,1089970077414260850),(594,837768498281513018),(595,133055538421906),(598,16242073755),(613,810742502202261534),(617,136355885498548),(621,1117024664621293736),(656,123709756743895),(664,15101132957),(666,1639371844329545772),(672,12322888965331752706065),(682,12987052816779059003417),(686,972895730300936330),(687,1121530463204942033),(690,1117025764334076084),(693,194620672491619),(694,194621209395299),(695,130307833077937),(697,15705358563),(698,16242229475),(699,16242262243),(715,1044962122311188519),(721,4722911482202741784664),(722,8523413693231168536710),(727,1094503917571063974),(728,13282160193960348811304),(729,1094503917638443174),(730,891425031574052344718489354278),(742,9150670557827942711496),(753,1008923974476701785),(758,1117025764266959021),(761,119861130453138),(764,129207784399021),(765,1639371844329504812),(774,1099010266178748588),(778,1080977166776803345),(788,8892393620597305114769),(794,136904835916001),(797,1878064824006098994),(801,134704335896755),(812,1675403390463148084),(813,14362591327),(822,9150287705671201398812),(825,13872496542763753201752),(831,131957033476281),(835,9187577554574280941721),(843,9150566928848098377817),(844,28992077918),(851,14351864145614343323654),(852,8486466158039661658246),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,4722875446807444717585),(862,1932159147697774686),(863,3547451),(864,27717009502),(866,128107803238550),(867,1085495068646342832),(868,4722636731286102032410),(869,3186967),(871,59489078680971788576967493761749934087),(872,36574175471427285135073297),(873,3514649),(874,3547417),(876,1085484072456257681),(877,3514653),(878,3383583),(882,576512434651783194),(883,3547423),(884,14499591230488700059682),(885,15237433987234829778958),(886,14794739135668052885538),(887,1085497268072161446),(888,3187015),(889,136905506881720),(891,3219755),(892,14647165200672710262850),(894,3318091),(895,576493740873826342),(896,5050894460773731803735194545209366),(898,20335034462),(900,3547439),(901,282280554095039643588122443794),(904,5050921697876100582022296470470715),(905,3383607),(906,2434173912501107104704029318930487),(907,166579702906902),(910,3547447),(911,3383611),(912,4722789854223926706202),(913,3039547),(916,1612345298024710199),(917,11695686131284848214050),(918,80273610948675),(920,4908912642396202648349303235002568),(924,576522881690370096),(925,14942313105852063088706),(926,2028448957264014187361744988487686),(927,80273610948709),(928,711649014735487006),(929,1035908187906162790),(930,15052993570294320398402),(931,1089951383434608754),(934,3187019),(936,1080944184179867760),(938,3023183),(940,3481935),(941,3514703),(944,972895731106177177),(946,1116972981198831736),(948,1053922586415644778),(949,3383639),(950,1117015867252736089),(951,3449175),(953,3514711),(956,3383643),(957,2842911),(960,3514715),(962,1288077325875011610),(966,3023201),(967,409868251980619798),(969,576490992094724118),(971,267898457993624269404040377557231543195676208783245318),(972,1040450825364299978),(974,3449191),(975,1400676115538296870),(979,132506923630768),(982,3383659),(983,2973999),(985,32342381659918175750930474),(992,74962256262186366174625850),(995,73148055835491134084399250),(996,932325396946477086),(997,3800470670434248212502),(998,98416425255046),(999,3383667),(1000,35063091961341453757923366),(1001,35063092006408789468790858),(1008,571996610502389208820623958154),(1010,3088737),(1011,14161633480),(1013,238047488983054),(1014,837771247530205330),(1015,98968060395688),(1016,114363102503054),(1017,23690477662),(1018,74962293209728157436289200),(1019,27918336094),(1020,28186771550),(1021,28455207006),(1022,38689869442725882091987023),(1023,175930450862109),(1028,576519582283087951),(1045,684627416971264024),(1075,9003105606939157643476),(1090,819735405792378934),(1092,837749804301860922),(1093,9150670554527931408584),(1095,927821796849270862),(1097,963869287847886934),(1099,981864992377716826),(1101,986403230916870298),(1102,2454431560583041301546289728946210),(1104,11326598117525976858630),(1106,5829855740962542395422),(1108,1414162721943052317),(1110,8486488679886492393677),(1112,136905506963666),(1190,1094495120471548102),(1191,1008885488952279089),(1192,196819561537603),(1193,196819561537571),(1194,1777873),(1195,113813011112078),(1196,10551947485560401289245),(1197,3383655),(1198,2629919),(1199,1445707159513022486),(1200,7674777888648294695046),(1201,1044962121573064870),(1202,9150621011627119288416),(1203,9150621011629736509529),(1204,70371965747238),(1205,157788509012016),(1206,9150666047626010296409),(1207,1288079525166702614),(1208,708176663915671796788658708502),(1209,770202407363797126),(1210,1058459725644046478),(1211,3547457),(1212,29059186736),(1213,19261292592),(1214,3449209),(1215,3088705),(1216,576527280542384176),(1217,8264979067335235330075),(1218,1094503917638443206),(1219,119311441690777),(1220,3383599),(1221,36574175471427285135523865),(1222,38690090862204860699967568),(1223,1585320401054597151),(1224,2892063),(1225,4169401061504561963030),(1226,28723642462),(1227,23287824478),(1228,576512431430516758),(1229,576512431430483982),(1230,576527279736995928),(1231,3088695),(1232,38689205292379182997913622),(1233,576514084926324816),(1234,8855148803293056737310),(1235,2028448957264014187371642338213922),(1236,576527280542302296),(1237,3481959),(1238,133605830836307),(1239,4464634545523806421080),(1240,9150666051479267770566),(1241,972895730972352647),(1242,986402131404865678),(1243,1094498968695120058),(1244,8966135548799832473746),(1245,116562259992721),(1246,1053928634199130136),(1247,954876934080757899),(1248,1360143716006101034),(1249,38689795678261535391957006),(1250,21475885169),(1251,3357573160184251146254),(1252,1080949679992578107),(1253,114363101405199),(1254,11806898077663377440827),(1255,968386083359498375),(1256,132502963167313),(1257,1288079525166702606),(1258,1360145915297792014),(1259,91280762281327490861613070),(1260,16309305557),(1261,27649900592),(1262,1094477525801844870),(1263,8043712770668483002454),(1264,118211527385238),(1265,8892366588004559020166),(1266,10551974489564368805902),(1267,837771247731761298),(1268,16375980203),(1269,70730204160228680669446282),(1270,576493741612089386),(1271,132506923630800),(1272,176474837794830),(1273,3357523615090053718030),(1274,3468204079532310970382),(1275,7969961830324536705174),(1276,1121523864993988761),(1277,136905506832562),(1278,132506923581642),(1279,38689094485796358988152846),(1280,1121530463808848073),(1281,963850593868234838),(1282,3514721),(1283,2892097),(1284,1445725855640436816),(1285,529898786684215225064555503664),(1286,123155906568222),(1287,123155503915032),(1288,28412708595820634847920142),(1289,1292603468309839952),(1290,119861130018911),(1291,2842939),(1292,3416379),(1293,123157785616442),(1294,123159933100122),(1295,1008886590141939808),(1296,133604756594739),(1297,1013426478418354380),(1298,1040449725382910154),(1299,123709756678351),(1300,1843400),(1301,436900846807515184),(1302,119861130412127),(1303,3481903),(1304,50183407757630316923108108862442889258),(1305,7896134288640320413774),(1306,8597218685024632193230),(1307,238051180077078),(1308,2629943),(1309,4722636729087213043750),(1310,157783609884694),(1311,2810143),(1312,3579060201952221806617),(1313,3088727),(1314,157783609982998),(1315,21542994014),(1316,70375052902448),(1317,100949253964441708053258310),(1318,14698578120),(1319,9150593984536427307062),(1320,38689205292383034577305622),(1321,3514655),(1322,14315123807345938333762),(1323,8486470663288824971398),(1324,70375254507600),(1325,194067023839246),(1326,73450730012249808406995078),(1327,1085495067773894856),(1328,2213875031463086604326),(1329,136905506963634),(1330,1094504467595583658),(1331,576493740873793550),(1332,3383631),(1333,2892111),(1334,16175079633),(1335,3416411),(1336,9187460452737296728210),(1337,136350046101534),(1338,136905372803297),(1339,1121528813467664568),(1340,136353804197974),(1341,136905507012824),(1342,2744607),(1343,1040445877024710791),(1344,136355549806721),(1345,132505111470256),(1346,16644833409),(1347,3247018808625449869326),(1348,1035930179346415677),(1349,1089973374874959933),(1350,4722789847624977661966),(1351,1094498968963571890),(1352,9187577560622870356153),(1353,8634085096041432768608),(1354,1094498968963571893),(1355,131955959718017),(1356,8265123215508995563547),(1357,132505111175335),(1358,9150670557827942449320),(1359,8486340030308973068315),(1360,132505715417264),(1361,3481969),(1362,129206173802669),(1363,1040445877024571527),(1364,463922992112607246),(1365,3449203),(1366,101716705247376),(1367,1035947773277192231),(1368,411077715929231053555777610326019267510278),(1369,113812742193233),(1370,27649900604),(1371,1040450275608436886),(1372,16616688732438838669006218255830958086),(1373,2028404384168011861222355525255174),(1374,264949393987766173110248816646),(1375,931004360457157699471592652921),(1376,3416435),(1377,1360145915297710094),(1378,576493740873826318),(1379,936862532081139847),(1380,38690090808156164995727385),(1381,128107534688406),(1382,576493741612023834),(1383,1116994970223206443),(1384,8634058129426230091926),(1385,13872528070710125060121),(1386,170431214968854),(1387,132505379938511),(1388,1360143716006051854),(1389,11585073225236054728730),(1390,129207784136843),(1391,1058466322848465038),(1392,129207784038539),(1393,176475307655190),(1394,75264635254997872939532440),(1395,13577380161131920498705),(1396,73450582456316567458594962),(1397,13872528070709923864664),(1398,132506923581610),(1399,13355960682703672369211),(1400,13651108582383788974135),(1401,1794248),(1402,1040455772025569414),(1403,61149417013541459335671784744782839856),(1404,968387732626915470),(1405,3481963),(1406,1630362445917274171),(1407,3416427),(1408,9187564044323275612333),(1409,127008694198471),(1410,1085481323139809415),(1411,133605831123122),(1412,13355960682153647882282),(1413,60147527923586310206996494),(1414,1085497268072218825),(1415,123159999938588),(1416,136905507045564),(1417,132506722107441),(1418,8486321992267675230262),(1419,2028466291749516073564784185065478),(1420,65289927304997658451706002),(1421,1612416766616289350),(1422,1058466323049865370),(1423,968391031765778567),(1424,16107307057),(1425,15237492523033526927371),(1426,255044362663845624406146826257),(1427,136905573990505),(1428,8265100726655300206736),(1429,1013428127551529110),(1430,14161641672),(1431,1094495120404332698),(1432,1040449725315760270),(1433,114363102093451),(1434,38690090862208706373009430),(1435,118211594215559),(1436,14564294856),(1437,118211594559638),(1438,15101288648),(1439,1085485721589465289),(1440,118211594494102),(1441,123709622509772),(1442,968389382498336903),(1443,118211594518678),(1444,136904298930380),(1445,119311240364231),(1446,114363102478495),(1447,833265998702715032),(1448,468430990793433110),(1449,136904768684149),(1450,833265998635532440),(1451,9187577558973267247304),(1452,1914089222441615402),(1453,123709286916303),(1454,233649442471950),(1455,1085491219147604166),(1456,132506252378321),(1457,981897980679020598),(1458,1042418960044743255793500348454),(1459,1085497268139139241),(1460,8043744272225300602907),(1461,1558295503815794719),(1462,1085494518957547689),(1463,134705611301043),(1464,1121528814205984944),(1465,1094495120471548054),(1466,2914918868503522131982),(1467,133605831172309),(1468,1058466322915647686),(1469,1121530462063894697),(1470,136905573990569),(1471,8892339564757392293904),(1472,819734300642762767),(1473,120410617782426),(1474,1288077324264357913),(1475,1094498968359362743),(1476,70730683825120790760251596),(1477,10551974509357457203214),(1478,70375254507608),(1479,576512435457507354),(1480,15828256726447324356637),(1481,1085482420772519966),(1482,2332724719933924086383570313297926),(1483,127007620407462),(1484,1099011915513651410),(1485,3468235611326772330510),(1486,7505387856700126030729720984199195),(1487,1121515067826962569),(1488,986403780672577695),(1489,1121528813870252208),(1490,1008921229322158224),(1491,13873392827815452155992),(1492,12765628834200219279389),(1493,3948044634570608992298),(1494,10551960980964509982742),(1495,1040449725517127830),(1496,7674777888648898789520),(1497,35063091961365645899743306),(1498,129207784661197),(1499,129207784562893),(1500,1085494518957400233),(1501,106390195037559124554014793),(1502,12987084355170791571481),(1503,4722789871266356781078),(1504,972895731106373811),(1505,119305602343006),(1506,9187577559523492823249),(1507,1288077325875011598),(1508,4722789853673566847002),(1509,4722789854223926640666),(1510,576512433041326102),(1511,8301746486032659988614),(1512,118761685926023),(1513,114363102478471),(1514,941322697374941272),(1515,1121530462130856089),(1516,1085491219147604103),(1517,8486475169637500305608),(1518,8486470663288825380953),(1519,193521630584911),(1520,8486466158589753508040),(1521,111225898279994891749154864),(1522,75264635363109005894017224),(1523,1085491219281461263),(1524,8634058125577939419334),(1525,1085486821436686512),(1526,13208413754460270772294),(1527,38689205319405182567202838),(1528,1121523315976634537),(1529,1630362445917470779),(1530,1044962122311065769),(1531,1121523315976364201),(1532,1121529913046130869),(1533,62128917250127),(1534,8560329705974331457736),(1535,1040455772629557383),(1536,1121530463808970968),(1537,936862535235461255),(1538,129758143275051),(1539,972895731106103367),(1540,8671005660219488985293),(1541,1080992019110232231),(1542,1121529911972389045),(1543,616561847416868611005405929655),(1544,1121528814205788361),(1545,7302553858654636807934968194465862),(1546,74962293209726506625507528),(1547,38689205319400233892044817),(1548,1058466323049701515),(1549,1396163716932059167),(1550,8707921672962785788108),(1551,136905036882101),(1552,4722789871267900514333),(1553,1040450275608510671),(1554,1121528814205984976),(1555,1288072926217846801),(1556,27649843248),(1557,1094503917571219657),(1558,9187573055923462799573),(1559,15680308985535077679152),(1560,1008921229388415025),(1561,8590704688),(1562,38689574254288305488388125),(1563,1121528812863619241),(1564,133597307232307),(1565,1630427866859126826),(1566,128654404575375),(1567,66528037625944),(1568,1085497266528002136),(1569,12507189738243388162054),(1570,134156726722611),(1571,10551947485558790660121),(1572,9187573055923462873301),(1573,1121528813870252237),(1574,3039567),(1575,29059186748),(1576,264950604278852041168223092815),(1577,8590704700),(1578,6510329944),(1579,794712),(1580,69521130771167260804972683),(1581,579425459663930110651060027592),(1582,19261292604),(1583,103912439529520),(1584,118761685827607),(1585,1089984367171870735),(1586,13318846477486608433158),(1587,1121528812326559913),(1588,2271889873848535090615370251567138),(1589,284758853980834210783664201807),(1590,70375052894237),(1591,118761685827743),(1592,1121530462130856087),(1593,118761685434451),(1594,13208337187768711700559),(1595,3039579),(1596,118211594018951),(1597,128457260727661745998151750),(1598,901329760518984575619112189995),(1599,1638557),(1600,13466573562360965169186),(1601,118761685827667),(1602,118761684885575),(1603,576522881220722767),(1604,8929206035155875692742),(1605,1085494518957547718),(1606,1085494518957662409),(1607,118761685926047),(1608,1121523315976626377),(1609,8966203116541158547657),(1610,132506990485703),(1611,132506990485680),(1612,968386083359547545),(1613,21476286592),(1614,549957784193497929607120731413282958934050),(1615,1094504467595583690),(1616,133605831139541),(1617,1044962121573015718),(1618,133605830860978),(1619,127558852591715),(1620,1085496717980950733),(1621,136123914096138966376498939951768081129482),(1622,1040450275608510665),(1623,544988887534501913),(1624,136903694917801),(1625,8892371093253520957623),(1626,8966104026352293486731),(1627,127008761258150),(1628,3579091737047097278493),(1629,1115169303443433507736411460740919381498912774),(1630,8634058125027780444298),(1631,1062978719844090062),(1632,8966180598543021719758),(1633,1040450275608019079),(1634,1085496717242679497),(1635,38689205319400780762136598),(1636,132506923507913),(1637,170436315242518),(1638,133605830910133),(1639,601710194387003692096840892604),(1640,133605830877365),(1641,103367400792108542938767439),(1642,1089990971021205705),(1643,8929264583050610270409),(1644,118761684885527),(1645,73148904475794366233428169),(1646,14698479773),(1647,1040450275608092807),(1648,972895730502123655),(1649,1044962122311057576),(1650,1121523315238314134),(1651,1121523866068074712),(1652,1085496717980852429),(1653,1121528814004502732),(1654,136903762043084),(1655,1121523315976560841),(1656,8560329705974532849870),(1657,136903761952921),(1658,316941969755201819254670442521),(1659,8486475169637231853768),(1660,8892389116998885998797),(1661,1121528813870399704),(1662,136904768413877),(1663,4722888963654916227154),(1664,1121529912375042229),(1665,1121523865061089449),(1666,1121523315305275561),(1667,1121523865061040297),(1668,1121528814138753193),(1669,1085496717980942542),(1670,97318256050320),(1671,1062978719843696715),(1672,15638208711),(1673,1085496718383653076),(1674,8707921672960638025899),(1675,132502963200081),(1676,14942159955973921456143),(1677,1094498968963268755),(1678,8892393620597372199057),(1679,10551960978765486702617),(1680,12281397278),(1681,1121529911972421813),(1682,136903896277207),(1683,616567590515533094590562795707),(1684,134156593365165),(1685,950361788171845811),(1686,9187573052624927908041),(1687,1053959966320713771),(1688,1044962122311327951),(1689,8486479672687237652682),(1690,1058462474557808840),(1691,1058470170803519626),(1692,13208765036330985783399),(1693,8855364996965891448886),(1694,1121528264047395029),(1695,9187559539076260004040),(1696,927841582420582415),(1697,136905641001160),(1698,127008291545287),(1699,9187523510829668040857),(1700,136904835915995),(1701,136905104359640),(1702,576514084926316569),(1703,8929206035155875651785),(1704,936862535503929483),(1705,1058470171206344843),(1706,8523413693780588937350),(1707,16617053857906804222867422093053648902),(1708,1008926176990273692),(1709,13761780040724289822754),(1710,13208413748962376736809),(1711,114363101437967),(1712,14564286664),(1713,127006881923177),(1714,8855486620551492485288),(1715,1058460275534053515),(1716,1094493471136735379),(1717,1121529913046376658),(1718,1094495119531794579),(1719,9187564043225576104141),(1720,1058460275534569670),(1721,1094493471136465043),(1722,9187573055923731357912),(1723,132506923507916),(1724,23690477616),(1725,1085495067505270953),(1726,1099010816068944045),(1727,1008925627905581208),(1728,4722911475605672018008),(1729,1121530463137759433),(1730,13355924648406880313355),(1731,1044962121035997319),(1732,1089990971155439762),(1733,1040450275608486035),(1734,3984978645767281836046),(1735,9150666051479267909830),(1736,1121523315305160857),(1737,1414162721406165018),(1738,100067437764751),(1739,1121498574213071001),(1740,130306356682952),(1741,1121530463137489065),(1742,4722911480553474343000),(1743,13023977838920633810992),(1744,936862535436583047),(1745,12618090910408166268950),(1746,8966090515553747280019),(1747,28413114401664562478006298),(1748,8966104026902922125513),(1749,16711950553),(1750,1085487371528036553),(1751,1121528813937426640),(1752,1121528812863619273),(1753,136905372737744),(1754,136903694680245),(1755,16376242364),(1756,129756399468732),(1757,136905574121681),(1758,133606502006965),(1759,238047958712342),(1760,1400676665629884486),(1761,15101206735),(1762,132505849700559),(1763,316946806048821131826755665968),(1764,12765570287405265018909),(1765,74962367014719950362837190),(1766,116009685147786),(1767,972895730904776839),(1768,1013428126947156118),(1769,70376865120304),(1770,576512433309745181),(1771,74960116147105199498666038),(1772,1441222253462552605),(1773,1094503917571096746),(1774,1040450824424702118),(1775,968387729405624455),(1776,132506923434160),(1777,8043600130098720235574),(1778,123615100291544634567647238),(1779,1747451634491203618),(1780,175930450862133),(1781,132504909906065),(1782,1819509228529131554),(1783,819754099772031030),(1784,133605831155925),(1785,1094503917571219669),(1786,981904030141407378),(1787,8670924592677014536362),(1788,262466865186225991416331493382),(1789,117570471193471488694116358),(1790,986406529988247702),(1791,28723388447),(1792,7637771781922016583734),(1793,29058932796),(1794,601707171482019217629267410998),(1795,1121529913046163637),(1796,1085497266528559277),(1797,62871780391747587306209334),(1798,1288079523287638030),(1799,1040448076048335047),(1800,1040451924674601159),(1801,255045873673483131460744527882),(1802,1103514961828012178),(1803,1040455773166624934),(1804,1040449725651321031),(1805,62871780481821228651331718),(1806,127007620407335),(1807,8523413693780991590534),(1808,1058470171944542378),(1809,968388282986668167),(1810,9187568539678377894089),(1811,9003020034147788226716),(1812,3579078226248215167005),(1813,16616688732437931716369072554770653190),(1814,1085481323207401670),(1815,75264561540079722029277330),(1816,837748703111888945),(1817,111829918476942290041921591),(1818,2621553),(1819,13208386729564038815782),(1820,1058466322848104590),(1821,69521204589668203077222534),(1822,9150666051479267508390),(1823,1062978719843827884),(1824,8966180598543021457585),(1825,576512432571498534),(1826,8265069165717538734161),(1827,1116991675178483832),(1828,8671005660219421343883),(1829,986406526230118547),(1830,1396179110363324454),(1831,986402128183541899),(1832,13355924648408021327914),(1833,8043492070650799120522),(1834,9150675064173530349741),(1835,124806650757288),(1836,6641602578041531351174),(1837,13872528070710125273191),(1838,1099011914909573335),(1839,1094495120471548039),(1840,1012654900665982928595003260938),(1841,136903225057464),(1842,7932924197298468274200),(1843,711647913545441310),(1844,1396179110363324438),(1845,1121521114201645228),(1846,4722789864670293966862),(1847,114363102445727),(1848,1794143),(1849,1712223),(1850,810742502202212376),(1851,1053941280395296874),(1852,810742502403670154),(1853,927840490828922958),(1854,1035941176207327271),(1855,1085497265991680176),(1856,1085480223561449648),(1857,981870484633411611),(1858,86446239585475346231975950),(1859,32644945174211963858010150),(1860,9187564043226314096808),(1861,136905507012792),(1862,8486484121854260568154),(1863,8265123242997524987979),(1864,1121526065225236665),(1865,963853886832238615),(1866,1053944579600334891),(1867,118761685925911),(1868,66526963810384),(1869,1008908581313912890),(1870,1089994265327509618),(1871,1008905284121591904),(1872,1058469621852192817),(1873,711654509138894875),(1874,113260301639771),(1875,6862891406993494630427),(1876,7896044219949998620695),(1877,963870386016215063),(1878,8486186851288941322263),(1879,1035926881885814886),(1880,4665414770292676692516417655201840),(1881,3357573160184251146257),(1882,1117019163639873575),(1883,1288079525166702609),(1884,3948013091778749259793),(1885,1085495067438088337),(1886,1094495120403939478),(1887,1094502817254269082),(1888,1094495120404390089),(1889,100949106390486919286439967),(1890,1396163716931960863),(1891,166037731803174),(1892,175930451304508),(1893,9187311814154826997899),(1894,134705208270977),(1895,1008919572671356943),(1896,3468343696618787430422),(1897,1288081175776321558),(1898,576512431430483985),(1899,6774904233074746505169469876854798),(1900,91282533493058972573630478),(1901,16644964481),(1902,9187406391946964574286),(1903,972895731106341011),(1904,117661166649372),(1905,10551960998558575091729),(1906,963857187447382031),(1907,207266532261936),(1908,1013427573634023452),(1909,1013427574439329808),(1910,963874236656844886),(1911,114363102445583),(1912,1040445877024596103),(1913,1914089222441812010),(1914,113813010571345),(1915,8080624277619236724887),(1916,1058466322915647623),(1917,986402681496150155),(1918,117570471175457090184601610),(1919,1121530463808970936),(1920,1121530462734844057),(1921,6510051359),(1922,1062978718568915114),(1923,1085496716705767594),(1924,1013427574573547569),(1925,8966135553199758000274),(1926,1013427574573547548),(1927,247607957310063223078872473634),(1928,963874235381686358),(1929,470969739345992489083287644380229103992850),(1930,1085496718316142761),(1931,132502963724445),(1932,10588913033502492188701),(1933,132506990633136),(1934,1121528813467541680),(1936,38689869402176441069002778),(1937,11879317598),(1938,544997683829129295),(1939,1693419988130340967),(1940,4722722300228777885727),(1942,1121523315305423032),(1943,170434436194342),(1945,60153692713535336384444463992443199526),(1946,132507057684680),(1947,503637843795665278203456558679590902759458),(1948,1121529913650503862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c3cb86cf0591 0x85c10889890e26 0x3a8419e86ff0e5e 0x224448488e3121a) (w 0x21c2367c1d70d3e 0x22444718d19032e 0x2b644c48ab48f2f 0x9a46f688130f2e)) (q (w 0xa2c36782190dfe 0x1a7c44889090506 0x3a84697428383ae 0xa0a367ca3b14c2) (w 0x75c34f86cf051a 0xc6429b88528507 0x32aa141c2830f2f 0x19d4164890f0b5a))) (q (q (w 0x193c389897d15da 0x1ccc10782170422 0x299c37f86490e5e 0x238c7508571067a) (w 0xa0434f88911212 0xcda2d6c28d1222 0x1bfc1348813032e 0x1a7c2d6890d0432)) (q (w 0x47c48982831216 0x2afa2d6c8cf1172 0x298634f8ea11dce 0x17dc28583f70771) (w 0x1d4c0e58bf30bba 0x2ae435986b50f2a 0x1eb459186c105fe 0xcf4562872f0e3e)))) (q (q (q (w 0x28a20e5c28b051a 0x204c223862d0b72 0x97c1358269121e 0x3c3c530890d0396) (w 0x16b40e681d5039e 0x238c140828d1222 0x242c34f88911212 0x22e408f89130506)) (q (w 0x2bdc48843f7919e 0x85c10886b3193a 0xbf417d80b1041e 0x1c7c3e78aa3058e) (w 0xcf439787350e26 0x2424471890d1d42 0x734141890b1122 0x1a7c36781cf03aa))) (q (q (w 0x142e10c89ec8507 0x244c34f83f70506 0x1e5c46788b9023e 0x21c2141c11f119e) (w 0x29b46f043f79d56 0x1adc241823e8b5b 0x17de2478bea847f 0x2432367c4390c59)) (q (w 0x242c0e587539e72 0x1bfc0eb81d5039e 0x22e4448890911c6 0x16ac3a583668397) (w 0x2ae435a85890b1a 0xb2479980e91216 0x85c1088f0f14ce 0xa2c53185670396))))) (q (q (q (q (w 0x224448488e30502 0x256c38989891172 0xcf439786c10f5a 0x8643a9890a8397) (w 0x28ec17d828b83ae 0x1cbc38f88b90396 0x157c31241cb867a 0x15cc2c485fd0b3e)) (q (w 0x159c32e8f331216 0x2d243038a3086cf 0x242c6248c0116c2 0x298c1b381d71e1e) (w 0x224448488e30502 0xb121b3c90f0cba 0x1eb41b382fb0516 0x2624389871f12b6))) (q (q (w 0x72c351833b0e5e 0x233c3cb8195106a 0x47c19b8f091172 0x142422d41cb8506) (w 0x15ac31c863d0caa 0x1ad479b87950ece 0x86410b82110d66 0x39a456d82fb0162)) (q (w 0x1c4c38f87cf0d82 0x1cbc0eb81d5039e 0x846146833d1476 0x243210bc3191e19) (w 0x75c10c890b07f2 0x1c7c3e78e4d05f6 0x243c19d872f0e26 0x242447182110d46)))) (q (q (q (w 0xa34784866f1122 0x72c48882171172 0xa0c08f88cf066e 0x72e1d88da6823f) (w 0x26d2108c5710b49 0x17e2f78ae100be 0xa0e16f82e11125 0xa2e1a9877709c5)) (q (w 0xd4e11d82470bd5 0x18ac316860b19d5 0xfe622086d886cf 0x86417d436786ce) (w 0x9e413b889288b7 0xb0415f869489c7 0x1db45ea8ba68a13 0x1b043f1872f1226))) (q (q (w 0x157e00c89070d4a 0x31fa2b5c0ff1405 0x16963798e8b0746 0x19a42e583a30d09) (w 0x1a9479145ab99fa 0x182c3fa87a68c17 0x90c72a460b8bfa 0x80472086559126)) (q (w 0xcfa36cc5fd0a12 0x104c6dc83131412 0x1b6437fcde1192e 0x182e35285fd0c16) (w 0x271236cc20917e9 0x182c487874b948e 0x182e48386a50032 0x1a943328c5f0d29)))))) (q (q (q (q (q (w 0x15d468a8aec8ea7 0x72454e825f0ea6 0x17f44838019038e 0x1a9400c8c5e8ea7) (w 0x104c74c4767920e 0x224c10289ef0eef 0xb723fac9070032 0x1c2406d825b039a)) (q (w 0x21c403c86991336 0x34a44098641066a 0x8ec121827715da 0x1a9400c825f0fea) (w 0xcba3fac11f120e 0x7146dc8a0398fe 0x1fd46f08a9d192e 0x1d4c2fe860b1226))) (q (q (w 0x89c11e8e548c17 0x15d457685e700c6 0x182e2fe87530c16 0x144a3a9c57119a1) (w 0x1c7c3bc82ff180a 0x214c18c83410e5e 0x2bcc63f890516d2 0x28262228b0c8feb)) (q (w 0x17f412f827b0fea 0x1fd43bb8de08feb 0x6446781c70392 0x36e23fac9070d4a) (w 0x3c5464b8893047a 0x17f47208a651bc2 0x104c5cb8a0a9463 0x233c2dd81fb13de)))) (q (q (q (w 0x195412f89070032 0x1b9447946559462 0x1d9c1348813087a 0x214c19a8871026e) (w 0x3c5464b8db91e22 0x182c3fa86551bc2 0x6408f88cf0bfa 0x182e48989070d4a)) (q (w 0x195618c819910a5 0x374a372c3191dc1 0x182c487876784d6 0x244c48386a50032) (w 0x19e424186588c17 0x32042fd44838cea 0x282e1ec85fa8feb 0x2bfc518cbf30bba))) (q (q (w 0x1a9400c8c329477 0x4ec3854a47920e 0x28c217dc2fb05fe 0x1efc17d872515f6) (w 0xcac35b856710a6 0x224448482ab19a2 0x233c10c811f0586 0x313c3db42fb8c62)) (q (w 0x16542f8856717e6 0x1ede2dd81e10c4e 0x28c62dc84450c59 0x192c34a86071659) (w 0x224c14c866505f6 0x183c08f88cf0f6e 0x2da40e542999462 0x23cc1ad8525120a))))) (q (q (q (q (w 0x36e421e8441065a 0x1b9414c86090c56 0xa6651888cf0432 0x4dc17dc19310e1) (w 0xbfc0cc88cf10a6 0x1afc32a88cf0432 0x9a440986990abe 0x241c3528019148e)) (q (w 0x2922220c8cf121a 0x1a946e9455f84d6 0x182c220890f04d6 0x110648380191226) (w 0xa0c20982431bc1 0x131c50286f30ab2 0xc4c1a08a2b0e6e 0x17f4352811f1622))) (q (q (w 0x214c11d8f168c17 0x29240318319044e 0x182c2ba8aed0bce 0x182e2fe86a5119e) (w 0x17f4305825f0dfd 0x34a4141460b8d4a 0x1fd232ac65d0b4a 0x177412b83d903a2)) (q (w 0x1fec57f8a2f17e6 0x195448885690fee 0xc5c18c831510a6 0x22444848a490626) (w 0x233c10c860f023e 0x298c14089ec83a3 0x1efc2fd46e5919e 0x2fcc2ee86b707b2)))) (q (q (q (w 0x127c57f82870dff 0x1b9448885690fee 0x86430788911212 0x7441308265119e) (w 0x15a451d87f68dcb 0x1adc32a87bf1222 0xc4c18c831510a6 0x74413282610dca)) (q (w 0x182c48685730432 0x233c44889091216 0x74630786a5023e 0x104c12f8d790ab1) (w 0x16dc35289ef0f4e 0x1edc449460b83a2 0x292412f8b710c12 0x47c2db8cfd119e))) (q (q (w 0x325463f4655921a 0x2fdc2c988930c12 0xc6442987110aee 0x33f430586550626) (w 0x233c0e885810b6e 0x47c48386a50032 0x182e19a887083a3 0x744487826b148d)) (q (w 0x19a430641d18882 0x18365048c7e8883 0x15a43fb8aff0bb9 0x266c00e8dfa8cab) (w 0x294c045825d0302 0x1b963fd8a2f132a 0x1c4635b87ab0b69 0x274a3dbc3351429))))))) (q (q (q (q (q (q (w 0x1a7c1a149ed8116 0x7447508dd29477 0x1b02523c9130d3e 0x34646f64a618d3e) (w 0xa444e98a3b14cf 0x26545e48a53050e 0x1a7c448890911c6 0x3ba255fc14b0432)) (q (w 0x3acc1a088130632 0x17141ad4ad98d3e 0x33444ec889315ef 0x37ac14c86090ae6) (w 0x204c223862b0c5a 0x9a41328261121e 0x244456c825f04d6 0x1a7c0e8811f157e))) (q (q (w 0x298439788cf0432 0xa664898a47121a 0xa644388f091475 0x244c0e88a610e5e) (w 0x28ee1508d1a8533 0x74414c85231209 0x10341d58b6a8533 0x1e447988130876)) (q (w 0x21c44e9806f0116 0x1b7408f88cf066a 0x148c0e889050ef2 0x1e5c19d4a4783a2) (w 0x29860e888cf1d42 0x7444678797067d 0x34e23cbca470e5e 0x1894207890b0b3e)))) (q (q (q (w 0x22c5f388f3184a 0x26ac52989d300de 0x52c17f87250e4e 0x29da392c21902f6) (w 0x181c3048b490506 0x15cc2218b0c8507 0x182a04fc09f1452 0x241448688cf0e4a)) (q (w 0x47c141809f1222 0x74453086a3121e 0x21c47598eea813f 0xc6419c821710a6) (w 0x241410c8797013e 0x298448681d1119e 0x148c14c8a470e5e 0xec457e409f83a2))) (q (q (w 0x27c3db811e842f 0x176a04fc1d10a46 0x228414b41d19abe 0xa5e2dd8eba8507) (w 0x231214cc6b31bd9 0x12c219ccdef0b86 0x37fa305c3450692 0x2dc141472594a6)) (q (w 0x1fac34c42838362 0x9c613883428f2f 0x1fae07c8a450f09 0xc8a450c4c71455) (w 0x1cae15683238e56 0x1da394c3610e51 0x171c3444a458c8a 0x9241218b70948f))))) (q (q (q (q (w 0x29860378bc68493 0x18544088419103d 0x2afe12f8a488c2b 0x2b66360872f05d9) (w 0x1a0c24783a30a05 0x9e43164afd8d0a 0x21a2591c43d0b86 0x3b44134b699a82)) (q (w 0x3b4a5eac4991d56 0x3473c4be781ce 0x19a4172868497d7 0x317e32e886697eb) (w 0x1442640c6031e09 0x179a655c781093a 0x9ac5154ceb9a6a 0x346e0fd8ce29a2b))) (q (q (w 0x11fc1eb80851aad 0x14442898e0d08b2 0x2e34537838d0dce 0x4e43fb8a590d32) (w 0x9dc13c87ee9a5f 0x265465589989a73 0x1f45624cab971a 0x30bc3714d4184d2)) (q (w 0x2f8e1358be2985f 0x2f8e5f1878d17bd 0x126e5ef878d0935 0x1e3620c8d9f17bd) (w 0x355e42f81391239 0x27165ef8a071389 0x38326afc6a70f71 0xc7c19f4d799e32)))) (q (q (q (w 0x239440488ea9ba7 0xc7c35b4e798692 0x2952750c33f0e8a 0x1a944834eb389ae) (w 0x3b9e0a58caa9dc3 0x1c8e56d87231c65 0x3ba609482391331 0x2142775c2810e41)) (q (w 0x1e5a782c8f50282 0x1e5e392818105ee 0x962392c72513d9 0x16dc3444f0985ee) (w 0x241407c88ba9e1b 0x3c465298e0c9e1f 0x1a941a18a391d89 0x29bc1eb85129473))) (q (q (w 0x5b278bc7f714b2 0x2afa0b6c005000e 0x52c4594abf8626 0x3ae61348eb89e33) (w 0x251278fc2691015 0x1a943cb4acf959e 0x24cc47682988f2f 0xab4162429984d6)) (q (w 0x3f2795c3231e47 0xc644014f318d9a 0x18141968b109e67 0x60417b86e49e6f) (w 0x37fc3cb8a531bce 0x1b9618a808b0d4a 0x326a3cbc69f0e95 0x9e414b4f3b8e5e)))))) (q (q (q (q (q (w 0x157e351855e852f 0x27fa215c75f0855 0x1b5c0a8475f81b6 0x3fc3a041518d5a) (w 0x144c5ca851081ff 0xb9433086848daf 0x1a94267867893ff 0x3cf61b0858c972b)) (q (w 0x3cfe17385bf0d05 0x3d06196832b0949 0x34004800f0ea1 0xa34229863c9e87) (w 0x3d1e3528dd49e8b 0x245c44a88e5134d 0x24cc47689a69e93 0x32c4f34f4b914e))) (q (q (w 0x1aca7a6c6470c92 0x33aa7a7c14d029e 0x1fba675c35b0c06 0x8641804f51864e) (w 0x5241db85148603 0x3d5611d8bea9ea7 0x3d5e46c8ba91099 0x38327acc1d71c6d)) (q (w 0x3b8c40e4f5b8116 0x20427aec8d910f6 0x237a771c86f1dc6 0x3d7e46b88db1cb6) (w 0x21f27b0ca131c19 0x1fbc7854e679cce 0x236c10c89409ec7 0x2334045886a9ecb)))) (q (q (q (w 0x38c671888da9ecf 0x270e10785f11385 0x216a7aecf5d1235 0x27b44134aef95de) (w 0x3da64198837105e 0x3d8e0078e571ec5 0x3c0068009112d 0x20cc27089029ed7)) (q (w 0x236c4f6891c9edb 0x3dc627088de9edf 0x327a7b9c2df1b69 0x20ba6edcddb0482) (w 0x8e45c24f719ee2 0x10644b64f759066 0x154c2ab85591eda 0xf723f9c7f31eef))) (q (q (w 0x34da7bcc1810ef6 0x1fbc5314f7b878e 0x37c42e385029efb 0x38fa7bfce8b0de6) (w 0x2b847244f818bfa 0x3dc45d6866c9c93 0x3e166c784c29f07 0x1e440a814b1019)) (q (w 0x14127c3c18302fe 0x45c0dd4f8986b2 0x3b8c47a4f8b8222 0x274c48e4ee3919a) (w 0xde47c24f8d91b6 0x335c77b8a249f0b 0x363c4d884db1846 0x26c671e83791a62))))) (q (q (q (q (w 0x1bae3c3841b0dd5 0x17ba71ec3790985 0x2472c4ef7844a 0x52c47a4e59801a) (w 0x60c0bf808b1ece 0x13141cb85049f1f 0x16844ce4505897e 0x3e4e1bc824c9f23)) (q (w 0xd6a7cac2bd0551 0xf8c5f44f978752 0x3e661bc8a250c56 0x23427cdc06f0499) (w 0x2b9a7cec84d0272 0xd40f54ae78b42 0x237c24f89449f3f 0x3e8668c870e893f))) (q (q (w 0x2152721ce131c85 0x4ba7d1cbad12de 0x1344487448d891a 0x85c4284fa59082) (w 0x3af210bc85510ba 0x1f44814fa782c6 0x318c4104fa99046 0x1861f0806098c7)) (q (w 0x1b2022c20b0089 0xb0c5ea406d8496 0x2f561948f408497 0x292a075c54d01d5) (w 0x1a8c0904a4b8a92 0x3d0629f8dc88243 0x3b0a7a9c54b1ea5 0x15447684ec38a9a)))) (q (q (q (w 0x2eee2a18bba9da3 0x3952573c69b15cd 0x153c1c94e558392 0x15362a68be68727) (w 0x26322a7c57d0fe9 0x151466347f58d3a 0x151e2a38ed68a8b 0x2ae22a1c5431325)) (q (w 0x1a944e2498d8362 0x4a62a881289327 0x39b24e2c53f1ec1 0x14fc6974ab98a92) (w 0x2eee34e8bba8a7f 0x1e321eec54907b9 0x1a7c176478d8d42 0x30ce34f8c3297cf))) (q (q (w 0x2f8a1b3c27706cd 0x152436b4be38d46 0x331e20d83fc8daf 0xf42594c3571651) (w 0xbc3e34d2f88f2 0x9045f547c798f2 0x2184577885c8483 0x186c3aa80ea95df)) (q (w 0x208c26a880081d7 0x39b603c8e0c8eab 0x12bc6d183611231 0x182e30588e29daf) (w 0x233e46784cf11a5 0x360646f8d8111a5 0x215a630c35d18c1 0x31146e4466d8cda)))))))) (q (q (q (q (q (q (q (w 0x311638f877905fa 0x385c7c281ff1361 0x32b41ad49b19a62 0x3d862638c72995b) (w 0x23444268e6d1019 0x1bd400081dc9cdb 0x60d886e90e16 0x42bc857d17e5)) (q (w 0x97411a82ad03de 0x8644ea830105fe 0x1b8c50c8aff145e 0x21ea000c14b0dbe) (w 0x133c74f41dd93ae 0x21ba374c8931c8e 0x133c49446f59eea 0x237a385c949121e))) (q (q (w 0x3a0c43949d7919e 0x5041ee4e479d46 0x39b6736886a9eeb 0x44432584910a09) (w 0x3eae2388d690542 0x18527d6c26b04ad 0xdb45264faf8326 0x15ae085856a949b)) (q (w 0x2e3207fc10301fd 0x112c5f74103899e 0x40c04f4bef8a3a 0x359e0478d668207) (w 0x131c26784bf013d 0xc5c14c8e429f63 0xc0417f82ad0166 0x23b445389411eca)))) (q (q (q (w 0x52c34c86bf1266 0x1ddc6b3429991b6 0x23fc042881f0532 0x3dbc5df8b8b1d6e) (w 0x294c02388db123a 0x9445e54777932a 0x217c0c083191e8e 0x21f43bb852d056a)) (q (w 0x236c4ca8a53066a 0x1dde3b3893b0662 0x2f2e0c782ed103d 0x3d045c6844b1f61) (w 0x236c0868bcb10be 0x26543c086c10e5e 0xeec5b5410d923a 0x1fc78b82990ba2))) (q (q (w 0x2efc5c5814b010a 0x2474086887d1ede 0x294c05688db114e 0x3ec2086c9950f02) (w 0x25b4385856b08de 0x154c0868b8d099e 0x24ec19887770ea2 0x3e0c413410d8ece)) (q (w 0x1a5a14cc0db0216 0x42c4138f7112de 0x356c24143bb81b6 0x2f2e231864a8eef) (w 0xcfa6adc199103d 0xc647814e438626 0x4343a589489edf 0x3e0e2968862821b))))) (q (q (q (q (w 0x14427d9c1991045 0x26543c08b8d1ec2 0x3ed64cc80db1ec3 0xa52655ccab1225) (w 0xe5c5794fb7862a 0x38ea7dcc4bf098a 0x38ee23d8357090e 0x3eee0d881b30c79)) (q (w 0x20726a8c0631aa1 0xcc408149bd937a 0x3efe08a83ba9f7b 0x13847df84a71f61) (w 0x26545298fbd171a 0x295a253c3310016 0x3d9c2004e3b9c76 0x222c1ad4fc18762))) (q (q (w 0x2b447e088cc9f87 0x1d6c46c89e31f86 0x3f0a7e0c35d132a 0x52c4378fc595a2) (w 0x29647b088090826 0x20fc0cc8f5c9f8f 0x3f047a08fc710ba 0x3efc7d884c30896)) (q (w 0x26dc5c684c709c2 0x26545298781066a 0xcc425381030ae6 0x278c6a84fc7821a) (w 0x32541c183cb0bd6 0x3efc7d884c308c6 0x131c26784e1013e 0x17f44ca8b8d14a6)))) (q (q (q (w 0xcc42538fc7021a 0x32544f18fc2894f 0x11947e084c29f8f 0x13844eb8f710776) (w 0x222419a8b8d098e 0x2654529810d0aa6 0x209c2328fc28777 0x3d84209814b0e82)) (q (w 0x6645564f6194b2 0x18b405f8aef025e 0x11ec7b485f10c12 0x353c64a8acb0736) (w 0x3d84261835719aa 0x3ec42258f41066a 0x133c270809f1f7e 0x2bfc1dd8b8d098e))) (q (q (w 0x26543fb8a530f02 0xeee19884a7021a 0x2bbe3a089ed111d 0x22245778ad71f89) (w 0x27c7df8d69136e 0x131c26784e1066a 0x4344ca8a53171a 0xeec1988573094e)) (q (w 0x2bb411e8e548777 0x2bbe2ba89b79f02 0x3d8608683bb0662 0x3da60dd81b715d9) (w 0x261c27985ff1829 0x35a40888fab14ae 0x3d847b48fbd08e2 0x129c08685530776)))))) (q (q (q (q (q (w 0xd541f185cc8777 0x3f0a253cbe90812 0xee260ac359085e 0x295471d874d07de) (w 0x138426b84dd1f7e 0x294c44b8047171a 0x17742eb83d9132a 0x8642b487f715fe)) (q (w 0x246448f89b71236 0x4342ba88e5122e 0x11947e3474d91a2 0x2e3426386970986) (w 0x175c2f8874d0222 0x26dc48d82190ad2 0x246408687f715fe 0x3ef448f857511a2))) (q (q (w 0x20523a6c3310776 0x22c4ea4f618332 0x18b447a891b04be 0x21cc565836d13de) (w 0x118c4f183351f86 0x13847df8fb10986 0x294c3848b8d098e 0x40c46889950d32)) (q (w 0xcc41dd874d021a 0x2bb411e8f808207 0xeee3498f1a847b 0x104c64d86c50c59) (w 0xcd42968a590532 0x2e3426784e1013e 0x1b044ca872f14a6 0x40e0818331021a)))) (q (q (q (w 0x27a14ccad70811 0x133c2708fb11f7e 0x31c064864c8d8b 0x21ec1ee886e818f) (w 0x278e21e8d668e9b 0x326e7e18acb13dd 0x2b3a6b3c5691ca1 0x3c6e1348259136e)) (q (w 0x251456783ab1611 0x240c4db843d081a 0x3adc4f6806f1046 0x2bfc19888df1716) (w 0x24844ca87f714a6 0x24fc19a8881021a 0x2c26081894b0aea 0x3c6a77dc43d1df5))) (q (q (w 0xa1c7094f1b80f2 0x23c4567849f04ba 0x237c34c8709126e 0x29240a18261136e) (w 0x240c04586e50302 0x237c78d88231df6 0x1a6452987090662 0x23c4457810d132a)) (q (w 0x11c19a8881126e 0x252c2ba893f0eca 0x26b224fcb090206 0xc0428a89ad8502) (w 0x10342b989450756 0x208c481843d13c6 0x2e2c75b89ed00de 0x1afc19888df0296))))) (q (q (q (q (w 0x265434c8a530f02 0x127c19a8881021a 0x127e08187651242 0x9a40c08f091491) (w 0x3bec4da882300de 0x1c244ca8a530792 0x1b9478149e38d32 0x22bc4f186e59206)) (q (w 0xcc446f893711e2 0xcd4440810d093e 0xf4a24fc1030eca 0x32f421e840d182a) (w 0x208c0378903136e 0x237c78d8b8b13da 0x1a6452987090662 0x22040868921132a))) (q (q (w 0x15d424f800b066a 0x97c31447658206 0x1024037809d04b2 0x2fcc1d585f10d52) (w 0x251456785690caa 0x10f446f894b127e 0x18a40888e4a8c53 0x1c242ba800b1ef6)) (q (w 0x1b943fb8aff0d32 0xcc446f8f1b1046 0x22bc08686990e12 0xcd4440893711e2) (w 0x1d940818575093e 0x24840a58caa8c53 0x124c56b8fc28cab 0x4446b480cd1682)))) (q (q (q (w 0xa84086865508e2 0x127c314833111be 0x43608183351102 0x237c08687251205) (w 0xcd444089210662 0x1d6c761410d8206 0x124e49f8913132a 0x124c32ac1111d79)) (q (w 0x15cc1d583c71206 0x434239864d0a3a 0xcd444086290542 0x2d22086c49f0206) (w 0xcd432d4493877e 0xf1c44d8b78893f 0x21cc2a888f48c53 0x1aa619a85519d4a))) (q (q (w 0x2b7c69b837d0ae9 0x250a372c005078e 0xd4c11347658432 0x2c2631589e38bd6) (w 0x2e2e00c8b2b1451 0x127c08b8e710aa2 0x24642a488fa893f 0x2c7c23d8b449957)) (q (w 0x1c3e34b1f800e 0x127e19a849e8f8f 0x2052752c3551451 0x19fc16e45498a92) (w 0x19fe70b86450b36 0x152e3a0854b112d 0x2f2a75bcb5b0811 0x1742074bcb8cc6))))))) (q (q (q (q (q (q (w 0x28a41b684091e37 0x6416c8bcb16b6 0x127c088854b0aa2 0xb6673887b7022a) (w 0x6423184b91d6d 0x118c5ad84b91e36 0x28a400c449f8032 0x1edc16c8b8a9d6f)) (q (w 0x3ccc40642d99ce2 0x39c416c86a88f6f 0x1aa62758d4e85b3 0x3cce2a88b8b9452) (w 0x6416c865b1ce2 0x196e3db833e85b3 0x152a16cc33505b1 0x3da224fc4bb093e))) (q (q (w 0x9ac4f8454b8796 0x6ec70b47b79c6a 0x362e1bc8d8b0aba 0x166a2a4c5491021) (w 0x16e41b98fab819e 0x3ef62318c229f63 0x211a7dfc20f0bd5 0x92c1fb4fc1833a)) (q (w 0x2a6c01381e68497 0xfde2dc859b0752 0x3f1651283e11711 0x39c400c8f331429) (w 0x3f1e1b68a289e67 0x369459589b3093d 0x6475b84eb06da 0x39c42a88a151e66)))) (q (q (q (w 0x1bca24fc0190ac6 0x75c16245518256 0x3cce14282c4942b 0x24ea7e4c4d51065) (w 0x35ca50ac8c5142a 0xccc08f4d73821e 0x3f3600283d29f97 0x3f2e24f82d91f95)) (q (w 0x13ac24f837318dd 0x2c944664c6f8032 0xd7403e88e1111a 0xccc0c384c31552) (w 0x152451682d916c6 0x32ac00c849f032e 0x3adc51684eb18de 0x3c1417f40198032))) (q (q (w 0xc6410c8d4105b3 0x641b68e6e8a93 0xe47e58eb7093e 0xe60c38aca8033) (w 0x253200cce710031 0x2d54324449f9c32 0x2312516c68516fa 0x48645b880b0242)) (q (w 0x62554c5b719e1 0x5843a840199ce6 0x308c5f2415d82ba 0x5862768489092a) (w 0x2b7a592c3950975 0x17f460e4b5586fa 0x2f9600c8c5296c7 0x314e017802b0985))))) (q (q (q (q (w 0x21cc437880910f5 0x640a5851098df 0x35064b7877b1957 0x2e32737c0db0896) (w 0x39c600c88f71eda 0x2814739c0191329 0x3f2e643891c9d6f 0x218a7e7c18f102d)) (q (w 0x2e327e8c019133a 0x63c4064fd38032 0x274c3bd8b6a9fab 0xcfc072895e9faf) (w 0x30e4287495f8032 0xec410c845b0bba 0x643d687790e3e 0x1f437585588e3f))) (q (q (w 0x3002375c0190836 0x112c4044c398cc2 0x97c10c8f289fb3 0x640eb81229e53) (w 0x170c30084ca8247 0x309a265c62d0c56 0x284e00c841b1426 0x3f6e13c82771ed5)) (q (w 0x3ed2541c3e51505 0x222a7eec14b0032 0xd4c5414fdf87ca 0x170c6814fe187c2) (w 0x3f8e6558c6e9a07 0x28d27f2c0c30fd9 0x20ca737cacb1cde 0x163c3234fe78332)))) (q (q (q (w 0x6452c4fe98d02 0x3fa67f484ba9fd7 0x24727f6cb8d1229 0x21d27f7c8f50832) (w 0x3f4a7f8c91513da 0x8645664ff3898e 0x214447e83191feb 0xdcc5144f059e0a)) (q (w 0x21727fbc1870986 0x3fe600c88091b92 0x35cc25f81151371 0x1fdc5378ff89ff7) (w 0x152440a4ff98032 0x3fe450c88551236 0x15cc7fd844b0fee 0xbc478281971fee))) (q (q (w 0xfda2a4c0190a6e 0x16e41b9859b019e 0x3fde63688509433 0x36c7d14ffd8032) (w 0xf74225887b097e 0x1fdc5378ea31ff2 0x3ffe00c899514a6 0x6434c8977139a)) (q (w 0x152629b85491ffa 0x72a800c69f1205 0x251456781410632 0x64178869f10c6) (w 0x400e34f89208397 0x400a1bac375139d 0x152480089cf8396 0x2a1478245498a6e)))))) (q (q (q (q (q (w 0x401600c86c09e0b 0xcf418c866d1fa1 0x30cc490433d950a 0x1d8422580191ff2) (w 0x189412f859f067a 0x1cbc1f283e91506 0x155219eca85200a 0x218c41288570826)) (q (w 0xcfc12f83190c5a 0x1d842c780190686 0x14f424489d90976 0x40143978787067a) (w 0x3fe44e6433d950a 0x3fec22590050e5e 0x2a14782833d0ae6 0x3264738433d85e2))) (q (q (w 0x155629d8c7f06e6 0x249c4a28bbd107d 0x644ca8809140a 0x245434b8b8c8cdb) (w 0x2a1433689cd8032 0x31fc1b98c990cdb 0x2a14656844b0aaa 0x152419e85390a76)) (q (w 0x2ef67b68c548aab 0x315600c88f7031a 0x3154336c18d0cd9 0x15542b98ffb0896) (w 0xcf62a482f1067a 0x155600c8a851fed 0x3ddc4938f7510ad 0x1fdc4ca8a6f140a)))) (q (q (q (w 0x369a62aca850032 0x3a3c10c81410632 0x39c600c892710ae 0x31543b0844b1ff1) (w 0x247262ac555150a 0x3c1649089151e4a 0x155600c855518aa 0x155262acbdf1239)) (q (w 0x2ef22aac33d0a92 0x23dc63f83731932 0x25025dec0190a76 0x2024502892717be) (w 0x112c5428019132a 0x2ef429d8539195a 0xdcc64c89cc977b 0x15245428bbd18fe))) (q (q (w 0x2ef62aa853b067a 0x64792c18d1eed 0x2a1447b8995140a 0xcf42a4866d0032) (w 0x15cc7fd844b0aaa 0x21ba19ec2f1177a 0x3a8c54288f71f6a 0x15565428fff0032)) (q (w 0x37ac29e8eeb1795 0x3a0c50988151e52 0x245448d88730632 0x2a142aa88f510aa) (w 0x19b619e85490032 0x155447a8fcb1229 0xcf42a48a850cda 0x2dac43a45558032))))) (q (q (q (q (w 0x31fa336c9271d1e 0x30c3264bbd9432 0x25c26f5c4bf1372 0x12fc6f580db0d8a) (w 0x2ef42b98fe30896 0x19b452c8b8d0826 0x1fdc4ca8a6f14a6 0xcf42a48a8505e2)) (q (w 0x3d82362c0190aaa 0x2e3452c86970836 0x23d448a89718032 0x15542a48a850d8a) (w 0x42c2b98dea8d8b 0x3f8c22584bf195a 0x29bc502866d1eee 0x6417887f7132a))) (q (q (w 0x152454285390a76 0xcf63628555067a 0x1b1419e8f0511e9 0x5fa19ec0190a92) (w 0x19b22a4c019147a 0x35522aac019132e 0xfa4650835b066a 0x19b6660857119be)) (q (w 0xcfa01cc0391a25 0x1a644bb8e351392 0x14bc1ad80390032 0x215a362c33d0a66) (w 0x1b1600c86c518da 0x3b6c29780391451 0x1b1619e86c5150a 0x36c5df8c6d108d)))) (q (q (q (w 0x29bc288844b097e 0x265e00c8ea30fee 0x16e47374d558d8a 0x29cc2978d131452) (w 0x1b146aa8a851db6 0x17f464b46c5867a 0x39be3ef84829aab 0x355449489650eed)) (q (w 0xcfc1a1831504be 0x1f8c49688991246 0x19b434c86c112ee 0xd6c542833d0c62) (w 0x6429d85370a72 0x36c6398caa8cdb 0x52c3fb899914de 0x14dc542866d10ea))) (q (q (w 0x14f2336c0190d8a 0x33042b883e91942 0x215400c8c6c8d8b 0x19b448a90030a6e) (w 0x2f7c7e1885e8cdb 0x29bc5028ffd1b92 0x14f41f287f7132a 0x2a145ed844b0912)) (q (w 0x35623bbc0190aa6 0x326c62a4c6d86aa 0x20dc39b8105140a 0x215418c8caf067e) (w 0x2a143bb88f51242 0x2f6c244853d07ca 0x154c19e86c518da 0x21ca3bbc0190cda))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc4cb88551ede 0x1dde3368553150a 0x33146aa8abf199d 0x3c944cbc0190bfa) (w 0x154c5428995140a 0xcf463f80190a76 0x21f255fc7770cda 0x3f7462ac86f0832)) (q (w 0x265e00c8a59132e 0x31fc4cb897111e9 0x2afc29d8553150a 0x19b619e866d0eee) (w 0x215a3bbc11719c1 0x28b24b8c0191842 0x15cc2a88649059e 0x1bcc51485bd1596))) (q (q (w 0xba255fc65d0d02 0x389c26182bf020a 0x279c5318bcb0b1e 0x2df434086f3066a) (w 0x1922082cd730cba 0x4142b9833513ce 0x416379865d1ae6 0x298c2c7812b0985)) (q (w 0x11c40d182e313ce 0x197434086f31fd2 0xbc43368abf020a 0x279c17181a29843) (w 0x15cc5ed864908e2 0x41432e86f31842 0xbc43368abf18da 0x192423887ec820b)))) (q (q (q (w 0x16f45658573146a 0x1bcc178810518fe 0x416336865d0d02 0x313a3f6c65d1521) (w 0x21f43c183190d46 0x3a8c6a08511108e 0x31745d64a918032 0x247443983190d46)) (q (w 0x36c0c38a9110aa 0x1a0451485c11596 0xcba548c0190cba 0x389c3f382bf154a) (w 0x19741788a9118da 0x2a46244844b0de6 0x308648a8d4110e9 0x24724cbc6a5132d))) (q (q (w 0x265c47a8c4f9326 0x2b2c0c380db1842 0x14dc29d8c7f0b82 0x1fb451a844b1522) (w 0x197434086f3020a 0x2d8450c41058cda 0x37ac65685728cdb 0x130c0188af48fdb)) (q (w 0x265e2b88373196e 0x17f46678cc506b5 0x30866dc85cc9523 0x2f0a275c4eb1451) (w 0x13ac7388bc3950a 0x3f7a639c019020a 0x3fb264dcc6d0d8a 0x2a1429e8c9b18e6))))) (q (q (q (q (w 0x41424784c709d6 0x86461d4cab8032 0x2bfc225864f0c8e 0x23dc3fb88091352) (w 0x24b400c89271d1e 0x14dc5428105098e 0x14dc5e14c3b9956 0x32ac0828c3b0032)) (q (w 0x27364c389cc9787 0x14ec5428d771786 0x2f0e0828cab0a6e 0x21744a0826b1c51) (w 0x26bc51087209877 0x24940a083190896 0x24b442b892912e2 0x1b147e980191db6))) (q (q (w 0x2f0c76d84c718e6 0x32e24b8c10509d6 0x245442a891d04d6 0x41426384eb12e2) (w 0x22f24b8c0191786 0x36c08a8281179a 0x112c3278b470c96 0x23dc2aa88091352)) (q (w 0x15564968019124e 0x15546158f911249 0x131c496892918fe 0x14dc5e18edb020a) (w 0x155600c89710a76 0x2f0c76d8ff30209 0x14dc29d89cd0aaa 0x4145e18edb12e2)))) (q (q (q (w 0x35dc29d8c9a8aab 0x50410c8da692e3 0x13b449388571d1e 0x90c2fb49af8032) (w 0x15cc53182b9065e 0x197471382f1184a 0x123c29e83e907ca 0x2736082855509da)) (q (w 0x1e1c35f871f05b1 0x155a16cc2190f22 0x30ea38fc0190d4a 0x131c4e6871f05b2) (w 0x123c7138313135e 0x4142aa84ed0cba 0x26be0a08c4485b3 0x17da4e6c0190aad))) (q (q (w 0x28ac12f853d07ca 0x389c1898915098e 0x1554276865d091e 0x2472510c019020a) (w 0x131c5158a2104d6 0x123c7138a218626 0x13b416c89150cba 0x31fc00c81050aaa)) (q (w 0xb66082855509e2 0xbfc3258b910e4d 0x2a9474f820f0572 0x19744f785c30bd6) (w 0x1c9e00c81410626 0x1cbc3938a97067d 0x13b442b8141188a 0x1c9e00c83130cba)))))) (q (q (q (q (q (w 0x131c6f0825f1455 0x26ba54bc0190626 0x345442f49af8032 0x2a5c38f8787135e) (w 0xc4c32e84c70e4e 0x288448a47278032 0xf941f483e10e4e 0x19742478e270a7a)) (q (w 0x4142aa84ed05b2 0x15542788c7f0032 0x645244105820a 0x2144404885c85b3) (w 0x1fdc53785110272 0x33da2aac01918de 0x157a510cfdf1686 0x4e468f455f8032))) (q (q (w 0x211443188811192 0x75c4054a498032 0x3b7c58c4a979036 0x2f0e7b68c569723) (w 0x643824c3b91ee 0x305e00c8c168e0b 0x1292622c0191ef1 0x301a639c27704f2)) (q (w 0x20242008c078896 0x1172655c0190762 0x1bc41b54caf89ae 0x10046f380e3082e) (w 0x29a41a18ed307fa 0x1e443c389770dce 0x22c41684e10aae 0x333e00c88bf1106)))) (q (q (q (w 0x12fc261844b1615 0x20244934b0b8032 0x5560aa81ba99c3 0xc4267bc4191281) (w 0x5640aa4d158456 0xffc1d88cf682ab 0x1e3267bc0190802 0x167c24d4d5984d6)) (q (w 0x202c07288009ae7 0x202464284009b4f 0x2f6a642c0190762 0x38a6404844b1fe6) (w 0x39c6244848f17b5 0x3b7e5b287331c69 0x21e2775c25f1865 0xb14782c1d71d5a))) (q (q (w 0x643fc86b9179a 0x23145ef88bc9e4b 0x1d2e00c874a9e53 0x2312763c25f1d8d) (w 0x9ac7b0c93b03ae 0x1e4e07287929edf 0x2afc46f869f1011 0x1fb422588d911a2)) (q (w 0x1fb627585330a5e 0x25f40e986b71cdd 0x1b842a48321063e 0x1a7c68f80e512be) (w 0xe419b495f8032 0x3dd62d08ede9cdf 0x235c0eb8e6f11b6 0x22cc46f869f132e))))) (q (q (q (q (w 0x2ac36e8f3a9cdf 0x314c09c8d1f00da 0x6844358b111d96 0x61c05482e90232) (w 0x11c43518551105e 0xe9c1cf8a3511b6 0x2dec34085c11596 0x39bc32e8d2d0de6)) (q (w 0x28a429788b311a2 0x1fb429b884d09d6 0x1fb600c8105119a 0x15642ab8415195d) (w 0x1e045dd83dd0172 0x202436089950f0e 0x234c46a849911be 0x6450d88cd11b2))) (q (q (w 0x15cc7ec8646932b 0x3d9c6bc4d1f91b2 0x380a696c8cd10d6 0x155c71387910626) (w 0x6446984c7091e 0x39be4c988da9c07 0x286c4698e031802 0x33b46c14f3b8cba)) (q (w 0x347c79d853b18fe 0x18c450d89950cba 0x4143f688cd11a2 0x13744bb8ea0932b) (w 0x1e44137827309ae 0x16845ef878d1b02 0x221c1ea8c9b11b6 0x1a7446588d5119a)))) (q (q (q (w 0x235c469884d11be 0x347e00c81050d8a 0x1b1468f8e710a79 0x347e4ca87ed18da) (w 0x17c44c28d7311b5 0x233466083731926 0x28aa649c10518fe 0xc4c12f8c991ee2)) (q (w 0x17f45488d55192a 0x41463f85390a76 0x2d943e24c998032 0x10642d0826b0c36) (w 0x23340eb8c9911b6 0x324c46b88df0d3a 0x347c4598337020a 0x4143f688d3132a))) (q (q (w 0x1f1661589968c37 0x37824cbc0191d31 0xcfc12187370d7a 0x2c442848313065e) (w 0x380c3798b570bfa 0x286c32e88d318da 0x126c46d46bd8032 0x14242cf85c10be2)) (q (w 0x2dec72b86f30d02 0x14ec63f8f3719da 0x1dc32e88d30d7a 0x1fb44ca861b1e72) (w 0x21ba24dc105119a 0x65c164883301ca 0x1a64408871d033e 0x2d8450c8e7d15b2))))))) (q (q (q (q (q (q (w 0x1e5a30dc019116e 0x186c47f86bd8032 0x240c8008a2909d6 0x13ac336461b8a5e) (w 0x206a336c52f1452 0x1fe23f6c01915b2 0x27c45f347f98032 0x26b4792499584d2)) (q (w 0x32522aac5730aaa 0x36c3248dd10d1a 0x1ae416282c90502 0x67c3f687f903ae) (w 0x3b4a2aac5730aaa 0x20523f6c019147a 0x39441b819f132a 0x246404581d70fda))) (q (q (w 0x31122aac55510e6 0x22044cac1390116 0x15544908863128a 0x19b4514861b0666) (w 0x36c38b45558936 0xec41348b0b04b6 0x251475a88231f52 0x251238bc1970d3e)) (q (w 0x22c34f88631af2 0x400c38b8a73135b 0x19b4275861b0aaa 0x21a40cb880a8aab) (w 0x29bc6428ba900fa 0x1a7c3fd87f70eb2 0x22ec464884b1186 0x6430d84eb0aaa)))) (q (q (q (w 0x640fb89408aab 0x20240fb891c8e2f 0xccc637808b0e2e 0xdcc26180db1db6) (w 0x13ac656844b0032 0x186c29785331452 0x332a0fbc49b0aaa 0x2d1c326871d01b6)) (q (w 0x64404844b0d32 0x27c613a86ba8e2f 0x257c41f819f103a 0x24e44a081390b42) (w 0x228c498885d10f6 0x28f62b986310e2e 0x218c4a28c351101 0x3b6c51e8c6f8032))) (q (q (w 0x321600c8c32947b 0x25dc0438dd30505 0x4d434c899b179a 0x20dc072895f0032) (w 0x24842d08895122e 0x67c4f888148507 0x246448e85a10506 0x28f442a892110e6)) (q (w 0x126c08286310666 0x155476d8e790a66 0x21a2141c1f70c36 0x29bc0908ba9032e) (w 0x16843fd87f71546 0x212c46188c1118a 0x186c14188bb1192 0x640fb85551db6))))) (q (q (q (q (w 0x29bc0778f128243 0x266478b838d09ae 0x6474c8b8d0fee 0x2144437813903ef) (w 0x23dc47c88f51206 0x2a1431884990507 0x1556090849b0666 0x186e00c8eeb1505)) (q (w 0x36c16282531955 0x30cc5e6871d0eb2 0x257e00c86990ff6 0x156407a80ef1975) (w 0x28140bf8e0d1776 0x4e439787370dba 0x22c4e249f18032 0x39dc2dd862d0826))) (q (q (w 0x27c419f83131a52 0x4e4509881d1a72 0x228c498887b124e 0x123c140829d12be) (w 0x14f423e84951796 0x186e73c83330c36 0x51420a8417195d 0x20240fb8e99171a)) (q (w 0x216442e884710ae 0xccc31884990c36 0x2a141998c6f0032 0x7de2aa81210936) (w 0xaac20d8fdb1029 0x25f450284830ab2 0x1cec39987370fba 0x167c26e84d70686)))) (q (q (q (w 0x2a0c3128c4104be 0x23941ea83e507d2 0xb1a30dc019122e 0xa0439787131d2e) (w 0x25f42d884828fbb 0x15643fa878909ba 0x1eac3ef84130cb2 0x7b42dd86b70c5a)) (q (w 0xc8418f8d291ed6 0xd0c19f825f0626 0x2f2c247829d0fba 0x14f423e8489092a) (w 0x215449089150c36 0x15540fb8917112a 0x2a1424d86310c1e 0x7de00c85810242))) (q (q (w 0x240c61d8faf1d31 0x126a190c01911ee 0x30d443a45558666 0x186e00c8857124e) (w 0x106462a8ba910bd 0x643fb8a5914de 0x9cc18f86ae8cb3 0x3bf41a1833f04de)) (q (w 0x27143c8808112ee 0x4e420c8bdf0a8a 0x24c442e887b1282 0x39e430d86591146) (w 0x264c48a461b950a 0x1554141861b123a 0x2a14318849903ee 0x265443441f78242)))))) (q (q (q (q (q (w 0x230c45d884b0666 0x7de24d81f7116e 0x20c05984d70e79 0xb242d385570112) (w 0x2d94502825b058a 0x1ccc39b89890e26 0x640eb83430e5e 0xf946368fc28b4f)) (q (w 0x7dc2b98ca10a7a 0xc8414146598242 0xa0e5428499116e 0x33842258bdd1f21) (w 0x2a1449689251252 0x64c40e43218032 0x1e344c58275107e 0x24e44a085a10832))) (q (q (w 0x186c1908e29128a 0x3d22190c019150a 0x19e418f84dd09ae 0x9cc4bb897d067e) (w 0x1e343c8878904de 0x247448a85a117be 0xc8442a89211232 0x14f41ea8c6d150a)) (q (w 0x196414185731942 0x7de318812103ee 0x7dc45e8c871189 0x2a1431886590506) (w 0xd6a090c0190242 0x1b1465085330f8a 0x171472b41f78ae2 0x307419283271a26)))) (q (q (q (w 0x14cc2fe8a211522 0x39f476f42838a5e 0x23fc47d85a1116e 0x186e76d83219206) (w 0x9fe49d827f103d 0xdac10f86f70e91 0x96411981d50766 0x186412d83fd07fe)) (q (w 0x6440d841d00fa 0x10762d08b648767 0x75c20e8fa904b5 0x29a4551827f0766) (w 0x1cbc39987351312 0x12640cb8b210686 0x9fa1d9c3871db6 0x2104517819f1642))) (q (q (w 0x1fb470680e50dc6 0x24ec43e81d70116 0x3d6c43c465990be 0x75c20e46f790b6) (w 0x1cbc39986dd0dee 0x22c4f9441d9c6a 0x107443188811d6a 0x3b6c1d9865904d6)) (q (w 0x24740eb8f748767 0x28a41d989211232 0x186c76d85d1020a 0x4840fb849b0506) (w 0x65c35d880a8767 0x22c4bd8e0c883b 0x1684135841d10d2 0x232442588c1118a))))) (q (q (q (q (w 0x186c76d83b31176 0x4840fb849b0506 0xc7c26b8f4a8507 0x1e2419f85571776) (w 0xfaa1d9c0190e66 0x130c1c1802918a6 0x1ae416480db1fe6 0x2c8413282610766)) (q (w 0x24a40eb85a704be 0x229c476885f1276 0xc841ea89491266 0x75c5b24029950a) (w 0x38d449289650e66 0x264c49643839326 0xc8463680290706 0x16846ac4029950a))) (q (q (w 0x22f446088c50767 0xc8401488c907d7 0x7dc738853d1936 0xa0c6368a850242) (w 0x104c50c88fe8053 0x30ec74c879709e6 0x48600c88f71206 0x2cc43981510e99)) (q (w 0x6bc025808b0112 0x95c12d82c50592 0x1cbc4c487130ef2 0x1fb2025ce790686) (w 0x2a8440284c301b6 0x12c12f82691462 0xdcc2dc859b039a 0x48454281050666)))) (q (q (q (w 0x24b43cb892882a3 0x3fcc64142838032 0x264c48e89411012 0x5bc09081510506) (w 0x31fc1b98537150a 0x333a090c49b0052 0x37bc5de82ab09e6 0x9e422288690c12)) (q (w 0x12641998a091462 0x202c464858118fe 0x54629b88bd0dd6 0xec40a887671189) (w 0x22ec45b88c91186 0x126c29b8a850242 0xcfa090c0190052 0x984397871d1e56))) (q (q (w 0x30cc360869904ca 0x23e444689031cfa 0x3944de41518032 0x75c02587ed04d2) (w 0x10760b7887b1272 0x39440a8199106d 0x75c02587ed04d2 0x107438b891910e6)) (q (w 0x14ec0b781050666 0x5442b98537150a 0x14dc542816f020a 0x12e24d81210052) (w 0xf7422e814510d1 0x29bc20a84d71bae 0x1fdc74c8b8d168e 0x22f446188090896)))))))) (q (q (q (q (q (q (q (w 0x22ec45b88c9117e 0x14ec31884990096 0x31fc1c38537150a 0x2852025c0190052) (w 0x1e54140856d0f3e 0x8940ac86b30622 0x130c3a8835d008e 0x210423884f306ea)) (q (w 0x39407a80ef168e 0x21f40eb87ed01b6 0xe0c45388ed1276 0x296a090c5d10c62) (w 0x22041358bdf0116 0x5464a4892d1d6a 0xccc0a8812107d5 0x12c54887c50642))) (q (q (w 0x14dc54285390a76 0xa424d832918fe 0x12e00c87f28053 0x21ea090c019171d) (w 0x17f4610415182e6 0xc862768abe82e7 0xc841c1c5550345 0x3d4471343eb8052)) (q (w 0x126c2b98e7114c6 0x107663680290cba 0xc9c2aace571ef9 0x10747f484891c4e) (w 0x13d43798b7d05ca 0x197424d832107d6 0x5b418843218052 0x61c58881190bc2)))) (q (q (q (w 0x11c452285510152 0x28a43408a351596 0x7dc32e849b09da 0x2a6014832100ee) (w 0x395c5be84f50705 0x39c47138325064e 0x197424d80a918da 0xa4190807703ee)) (q (w 0x28b40958aca8153 0x1a042de85a50ae6 0xc420fbc65d19da 0x178472b829d02ee) (w 0x2dec0fb80770c0a 0xca463f865d0a76 0x14ec29c85371a4e 0xa624d80290152))) (q (q (w 0xa442683351a59 0x2a608288d911a2 0x643bb8fb10205 0x5dc2798e9a82ef) (w 0x39bc46988df0d3e 0x2a429b8c7f11a6 0x5de0148105119a 0x5de0bb83310051)) (q (w 0x2b2c7b383130ebd 0xe4548825f1a42 0xe600c8d551a26 0x3d9c09c897b0301) (w 0x236c135833510d6 0x14cc2978a290072 0x213446f869f11a2 0x64082802902ee))))) (q (q (q (q (w 0x326c1d988da8073 0x1b1446b8e710a7a 0x5dc01c88d318da 0xe608288df119a) (w 0x25c446d85a11b01 0x40c46b8777098e 0x14dc63f88d31926 0x1a7c0bb80290072)) (q (w 0xcc400c810511be 0xb3c53140398052 0x1a042de8acb0ae6 0x14ec63f8ced0de6) (w 0xe432e80290152 0x21ac7b38a8c8153 0x36c08a86a304d6 0x1a042e08acb11b6))) (q (q (w 0x6432e84eb1452 0x3d9c1078ac482ef 0x2a0c19a85eb04be 0x9ac45041f787c2) (w 0x1a4c0fb88db16ae 0x39c4713853d0626 0x234c50d8c6d0d8a 0x2a4082865d02ee)) (q (w 0x5de00c80390052 0x33b45bd8d010949 0x197429d8f3718fe 0xa408280a902ee) (w 0xa601483310072 0xa45ed8e710e61 0x2a600c85a28073 0x60a0bbc01902fd)))) (q (q (q (w 0x64254417f8032 0x7de00c855a8307 0x144a0c0c0190301 0x6428842cf8032) (w 0xe0e00c850e8643 0x12ba1d9c0190ab1 0x6425843eb8032 0x126e00c84aa883b)) (q (w 0xff2254c0190a29 0x641ff43fd8032 0xfee00c83fa87ff 0x266a200c0190801) (w 0x644fa44ab8032 0x12c600c8a8c895f 0x28aa287c0191735 0x645d645118032))) (q (q (w 0x145600c8bcc8a27 0x1a622a8c0191351 0x643fb45578032 0x156e00c87fa8ab3) (w 0x2f222b6c0191765 0x644cc45a38032 0x169e00c87b28b4b 0x372230dc0191345)) (q (w 0x6413346598032 0x1a6600c8cfe84cf 0x98a35dc0190da1 0x646ea42638032) (w 0x1b1600c8cb88d83 0x3a12368c0191421 0x6475846eb8032 0x1c5e00c87208def)))))) (q (q (q (q (q (w 0x4f2390c0191dcd 0x6478b413d8032 0x1d7e00c8ed48e93 0x35323b3c0191e8d) (w 0x6479047798032 0x1e5600c8f5c8f1b 0x3b5a3cbc0191dc5 0x64663479f8032)) (q (w 0x1f1600c8fa28f67 0x26723eec0191f0d 0x6477447f38032 0x1fde00c8f8e8feb) (w 0x371a305c0190c15 0x6408147fb8032 0x202600c8ad88207 0x2efa450c0191b39))) (q (q (w 0x64769495f8032 0x25ee00c8bee92e3 0x39ca00cc0190219 0x1e04739410d9e22) (w 0x265610084a09317 0x2d424ccca6d1b65 0x1dcc1f5499b81da 0x3aac1258868933b)) (q (w 0x10e42498d328497 0xccc0d0449389da 0x26a616689e69347 0x3d8a37bc6f71165) (w 0x1a0434486610402 0x3c7403985c1048e 0x18041a9862a937b 0x279e5a7862e938b)))) (q (q (q (w 0xea24f8ca3f0839 0x26f2017c02f0046 0x148c5b08a291692 0x1a024dec52f0a66) (w 0x19744de84ed14ea 0x22dc1c9886e937b 0x36fc3ba439391e6 0x2c624f9c41d03ae)) (q (w 0x187460e49f58016 0x285c32c4a11887e 0x29bc19042ff85fe 0x151c4864a138dbe) (w 0x27d41e945478762 0xe16207840d070a 0x27d60bb896f1d4d 0x204a50bc3ab0705))) (q (q (w 0x1ec0bf4a199dca 0x28ae6768d8a9443 0x2cc45128431011e 0x28f64c889e48863) (w 0x25c23e3c02b0f8d 0x31841ff4a458dce 0x296e66c84a894b3 0x2a0e26c84df0e89)) (q (w 0x312a546c2c105d1 0x25740c04a91887e 0x103a55fc1371bb2 0x6644304ac5811e) (w 0x1e1c1d94ad98272 0x2dee08b8dce969f 0x190a5c6c08b07fd 0x2e3e34282dd0662))))) (q (q (q (q (w 0xffa5cdc4150765 0x2b2c2e54bad94fa 0x2ef609b81809767 0x26525dfc0dd0d69) (w 0x2c08d49958476 0x1e1c0fb4bc9800a 0x11bc5d74bcd8dba 0x2fbe3048e0897bb)) (q (w 0xeca610c6671801 0x91c5d14c3394d6 0x2bc0bb4c35984a 0x2e3a057c0dd024a) (w 0x12fc34483991816 0x302e27a82e30986 0x30ee34e84cf0c35 0x155a62ac6e70aad))) (q (q (w 0x8642d14c6192ee 0x7dc53583fe98df 0x1ae47624a6b8832 0xe5c5bc4c838dc2) (w 0x321e59c839d873a 0x10423e7c7cf0c79 0x31dc25449eb93d6 0x1f3c3c34c778c7a)) (q (w 0x324e2b38baa8f9f 0x48264cc4391869 0x29143ba4c9b88a6 0x1fae09b87ea948b) (w 0x10fc67c85bb1f85 0x344a655c35506b2 0x114c2544af795ee 0x32be2848684995b)))) (q (q (q (w 0x12a265cc0671101 0x15a46284cbb8ef6 0x331e0cf881e98a3 0x311e6238c271082) (w 0xf3a665cd5f0bf5 0x1b9c0c04ccf87c2 0x2eb45104cd98eba 0x15c0364bad80f6)) (q (w 0x682036c40d0156 0x692670c2e3066a 0x2d3629d83e1169a 0xd6a67cc6a51d3d) (w 0x1a2456b85c1169a 0x152c5f44b4d94ee 0x1aa46d28b3f06da 0x26cc29185331452))) (q (q (w 0x2e2a2a5ca850872 0x33e2354c523137a 0x2e2e30486811d9a 0x215a67fcc110b82) (w 0x347e352833b0632 0xd6c303850919f1 0x2d34354820119fe 0x189433e8d7d0a96)) (q (w 0x80467f835b0c0e 0x152c5a68ad70d52 0x34861218cf8969b 0x18b431585c11e69) (w 0x2d362a58ad7169a 0x102402e86a30ea1 0x130c06289b3081e 0x1a8c4944d278976))))))) (w 0x2d6c6934d2d8d4a 0x34b47e38d279a5a 0xb4d969a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,74961887142624318423302241),(20,133605294268622),(23,8560262142083443318919),(28,8486484177386846404808),(29,1121528813870399654),(30,1035947225669755014),(34,128103306305670),(37,9150666037730405777505),(41,166037463367722),(42,1058472916629209118),(47,8670987648569691422859),(48,15705137307),(51,1121528809910419486),(52,13651113095330943262770),(53,5760867886269935744369492626636810),(54,586846450401634976841080094856),(57,1121528814205796553),(59,1121529913650462902),(70,1040449725315334286),(78,1049465171377447046),(79,14362820694),(80,9187577560622870315189),(81,129207784546474),(84,576527280542326872),(87,10552798666438119464979),(93,916177787583101432530488442964),(94,116560246309013),(99,133605830647955),(103,972895730301067431),(104,113260302041103),(105,134156593750204),(112,9187559539076864024783),(117,2596428235152164041324071425015822),(127,6752197464743073595422),(129,74961887142613322904313953),(130,1094494570648551483),(134,576510782163099662),(143,117660227911766),(144,70374851756058),(145,576517380843585550),(148,70374046031894),(153,123615100178952994481725446),(158,576517380843634702),(168,8634058098081557733406),(170,1022419930287661190),(174,8855279415932480438384),(176,75264487721594174664466632),(182,981871590655615111),(184,123155906232350),(185,9150670557278186832060),(186,18777373921608059924081185396179214370),(187,157232243359766),(191,157232243326990),(192,157232243359758),(193,1540279456911474758),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(229,74962034594965971379281979),(232,109415461452963107158966287),(238,91282533294887394091450382),(243,100066833784966),(244,126456253825191),(245,126455112851590),(248,1035951071812124711),(251,1585337444088873040),(252,29922832695026112912244742),(264,73450914551752541345202310),(267,896339318646771018263444283420),(271,10994736881380184383498),(273,1058466322915647630),(275,102266125508746),(276,128655344107691),(277,128654404575370),(278,1585329197751664719),(284,7600896314770914394139),(286,1085496717980704954),(287,289712427268387664956875931682),(288,130304208887976),(292,1121528813870096557),(293,963870386419859479),(294,977397681265098894),(305,794672),(307,4722884455657577693222),(312,175930450714641),(318,16107577488),(319,747788327763697417620241702960),(321,136355549806688),(325,2434136767347830231678982132613144),(329,11289668611578937106450),(330,11289920813158069854226),(331,1085494517682217105),(332,1085484072322023622),(335,1099011913835569335),(338,837769598330101906),(339,1089971177462849682),(340,1089973376486105234),(346,8855274911783164182555),(349,4243161012353010024470),(357,11437247068317056942099),(359,190221619118106),(364,8590426160),(365,9150404799260976144438),(373,136351858475160),(374,21475885073),(381,963854442628300830),(383,27506087932509318145089562),(384,11585037213481465954335),(387,8264843959344266731547),(390,12416606363),(398,960671695881713977011655163933),(400,190221619183642),(401,247606446115881701997610811420),(412,75264229273503114548084790),(414,614091710363148335048851832891),(425,129206173704365),(435,1121528812594897041),(436,2068998919981883390543564107759622),(437,12027736550504451858438),(442,968386083560824967),(443,8892398125847945208020),(449,190221619183690),(450,175120599682452714054908006787808451605105716422099078),(457,64685132227683028016971790),(462,1058466323519627465),(466,127008760782983),(473,193522637217872),(476,12175256455500821782538),(477,132505849536688),(478,12175328519691929477130),(482,1085496717511073962),(488,8634062630277010899082),(494,1558304301049831450),(501,1540279456911376406),(502,13651113095330339184727),(507,72846304000435343800713398),(508,132505379938449),(509,1504246261309063238),(510,1504246261309063182),(511,1504246261309030414),(512,1504245711217672206),(526,1540278906820018198),(529,12322934001327489499150),(533,119687788644910898784829456),(534,1013426478418354376),(536,75264155635160452833616006),(544,9187559541273404022956),(554,2028466291749516060052333485178886),(555,12618090908207934595091),(557,1414189110893436978),(558,282280555275775397087943393298),(559,12470512453668838203410),(562,118211795427475),(572,133055269986450),(576,112443752355270242096021554),(577,113652751997893262736949300),(578,1657386792527921249),(582,65289853522526062416937096),(585,75264524637605818181296335),(589,1540279456911474710),(591,73450766923757856256327884),(592,1089970077414260850),(594,837768498281513018),(595,614091105900292572028834799814),(596,1558295504352788506),(597,70370824732686),(598,16242073755),(599,216193674915266574),(600,576487142663045134),(613,616566986015657720641381187614),(617,136355885498548),(621,1117024664621293736),(625,8892294512816187121750),(629,15101272279),(642,74961665925842512922214550),(644,15839207605),(645,576519580202524722),(647,247725469376626702),(648,53332220018736),(649,1288061931101593622),(650,70372435574806),(656,123709756743895),(664,15101132957),(666,1639371844329545772),(671,2596433185703174020308356240236573),(672,12322888965331752706065),(673,508960089508667414),(674,4722803376016045850646),(675,6774904233079173723743311811403790),(676,247718872306892822),(677,9150670546831819792513),(678,1288077327485624345),(679,33853944681719847509622818),(680,70376865300568),(682,1121529909959033000),(683,3539072),(684,3408000),(685,3473536),(686,972895730300936330),(687,925756),(690,1117025764334076084),(693,6752197464743073595478),(694,4280162592939940921418),(695,130307833077937),(697,15705358563),(698,16242229475),(699,16242262243),(715,1044962122311188519),(721,576493191252230170),(722,70370824765462),(723,3948044634570608951338),(725,75264487744095128357609640),(726,132506923573424),(727,1094503917571063974),(728,13282160193960348811304),(729,1094503917638443174),(730,891425031574052344718489354278),(742,9150670557827942711496),(753,1008923974476701785),(758,1117025764266959021),(761,119861130453138),(763,132505715474608),(764,129207784399021),(765,1639371844329504812),(773,188030850195478),(774,1085497268071800977),(778,1080977169931051089),(781,70375254458448),(788,8670956116774760267930),(794,136904835916001),(797,1878064824006098994),(801,134704335896755),(810,8966104026351018393747),(812,1558295504352665629),(813,11806753962476375638032),(822,132506655138007),(825,13872496542763753201752),(831,330794342172799683370721218246018749218966),(835,9187577554574280941721),(843,9150566928848098377817),(844,576524531696156754),(851,14351864145614343323654),(852,1121528813467656399),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,4464621029226962952209),(862,991345),(863,3547451),(864,70372703993885),(866,436897546326376477),(867,1085495068646342832),(868,4722636731286102032410),(869,3186967),(871,1085495068646301872),(872,2951834876849242325006),(873,3514649),(874,3547417),(875,7017998479299016757760075512365062),(876,1040455771153162409),(877,3514653),(878,3383583),(882,73148683042801838890008711),(883,3547423),(884,74961665921321318558793817),(885,10552519480646496935950),(886,14794739135668052885538),(887,1085497268072161446),(888,3187015),(889,136905506881720),(890,708163969013848120577982390350),(891,569508639837213501854170169392),(892,14647165200672710262850),(894,3318091),(895,492747478663925329136632426847865212829730),(896,5050894460773731803735194545209366),(898,2482304),(900,3547439),(901,9150666047630171045977),(904,487304290122605574901487157182466651111458),(905,3383607),(906,2434173912501107104704029318930487),(907,576493741612089370),(910,3547447),(911,23623114840),(912,4722803382067118170143),(913,287236849089221411937397956634),(914,436899196936085535),(915,2776773570894702512550524205689771895099711547),(916,13208332681419566997559),(917,247606446115877198397983440924),(918,80273610948675),(920,4908912642396202648349303235002568),(924,576522881690370096),(925,14942313105852063088706),(926,2028448957264014187361744988487686),(927,80273610948709),(928,711649014735487006),(929,1035908187906162790),(930,15052993570294320398402),(931,1089951383434608754),(932,576514084724908058),(933,1048689),(934,104580717400720310446309402),(936,1080944184179867760),(937,1094503917570941109),(938,9150269686874108518416),(940,3481935),(941,3514703),(943,70370824732689),(944,972895731106177177),(946,1089999760335003691),(947,53330273763357),(948,1053922586415644778),(949,3383639),(950,1117015867252736089),(951,3449175),(953,3514711),(955,972895730502393991),(956,70375254450201),(957,2842911),(960,3514715),(962,1288077325875011610),(966,4722884429816101527578),(967,409868251980619798),(969,4722614207239980048409),(970,86446830160559466014179434),(971,86446239810705911780081742),(972,1040450825364299978),(974,3449191),(975,846820508149126327687409426454),(979,132506923630768),(982,3383659),(983,2973999),(985,12322861933837510909966),(987,7583612942),(992,74962256262186366174625850),(994,10552519480646496935958),(995,1089990971020664967),(996,932325396946477086),(997,3800470670434248212502),(998,98416425255046),(999,1589833896957722674),(1000,35063091961341453757923366),(1001,35063092006408789468790858),(1006,10552519497144875606038),(1008,571996610502389208820623958154),(1010,3088737),(1011,14161633480),(1013,3209999211443402301469),(1014,355814609682423830),(1015,98968060395688),(1016,114363102503054),(1017,70376865202264),(1018,62266542610603334072262678),(1019,86446239810705911779155990),(1020,3440768),(1021,38689795660256485415977008),(1022,38689869442725882091987023),(1023,175930450862109),(1028,1048593),(1045,684627416971264024),(1075,9003105606939157643476),(1090,819735405792378934),(1092,837749804301860922),(1093,9150670554527931408584),(1095,927821796849270862),(1097,963869287847886934),(1099,981864992377716826),(1101,986403230916870298),(1102,2454431560583041301546289728946210),(1104,576527280341000280),(1106,5829855740962542395422),(1108,1414162721943052317),(1110,8486488679886492393677),(1112,136905506963666),(1127,8265105217604838694970),(1190,1094495120471548102),(1191,1008885488952279089),(1192,196819561537603),(1193,196819561537571),(1194,1777873),(1195,113813011112078),(1196,10551947485560401289245),(1197,3383655),(1198,2629919),(1199,576510784042164246),(1200,7674777888648294695046),(1201,1044962121573064870),(1202,9150621011627119288416),(1203,9150621011629736509529),(1204,70371965747238),(1205,157788509012016),(1206,9150666047626010296409),(1207,1288079525166702614),(1208,157235464626198),(1209,770202407363797126),(1210,1058459725644046478),(1211,3547457),(1212,29059186736),(1213,542278793643060787966204633110),(1214,3449209),(1215,3088705),(1216,576527280542384176),(1217,8264979067335235330075),(1218,1094503917638443206),(1219,119311441690777),(1220,3383599),(1221,2842752),(1222,2028404386284037923462673126735878),(1223,1585320401054597151),(1224,2892063),(1225,7584096335),(1226,8929057396574412693618),(1227,8120967248),(1228,16712081633),(1229,3837386685926659776537),(1230,1932092624492609558),(1231,3088695),(1232,38689205292379182997913622),(1233,102814807425168),(1234,8855148803293056737310),(1235,2028448957264014187371642338213922),(1236,102266997989522),(1237,3481959),(1238,74962034594965971379281951),(1239,124830593980743173806710813),(1240,74962330121229603585056975),(1241,972895730972352647),(1242,986402131404865678),(1243,9150675064176684843194),(1244,8966135548799832473746),(1245,116562259992721),(1246,136905507086561),(1247,954876934080757899),(1248,1360143716006101034),(1249,71635164175162867347488782),(1250,1085496716772851885),(1251,3357573160184251146254),(1252,1080949679992578107),(1253,114363101405199),(1254,193522637217880),(1255,74962034874203994233364539),(1256,132502963167313),(1257,1288079525166702606),(1258,1360145915297792014),(1259,9150593984536695742522),(1260,16309305557),(1261,27649900592),(1262,1094477525801844870),(1263,8043712770668483002454),(1264,118211527385238),(1265,8707921659766498533514),(1266,10551974489564368805902),(1267,596758434119136656263451410584),(1268,16375980203),(1269,8634058125027579117706),(1270,1288079526509109279),(1271,132506923630800),(1272,1292580927314640918),(1273,3800421137436423675926),(1274,10552375365460568563734),(1275,7969961830324536705174),(1276,1121523864993988761),(1277,136905506832562),(1278,132506923581642),(1279,1121529912375025817),(1280,1121530463808848073),(1281,900823841806647468),(1282,3514721),(1283,2892097),(1284,1085497268072161425),(1285,1639371844329496620),(1286,123155906568222),(1287,123155503915032),(1288,596758131924656327539518218446),(1289,157786026164250),(1290,11438062316066542846002),(1291,190229135450194),(1292,963857191340261391),(1293,123157785616442),(1294,123159933100122),(1295,1008886590141939808),(1296,1288072926217814033),(1297,1013426478418354380),(1298,1040449725382910154),(1299,123709756678351),(1300,1843400),(1301,75264155635160452967776390),(1302,75264635376617605148623000),(1303,3481903),(1304,1085494517279621265),(1305,7896134288640320413774),(1306,8597218685024632193230),(1307,238051180077078),(1308,3579060193707025547295),(1309,1094498968963309715),(1310,13023838195441448722446),(1311,2810143),(1312,3579060201952221806617),(1313,3088727),(1314,188571546017814),(1315,1121515067961442473),(1316,708176662587380121594640662619),(1317,12322906976431257542726),(1318,986406530122899655),(1319,9150593984536427307062),(1320,38689205292383034577305622),(1321,3514655),(1322,14315123807345938333762),(1323,8486470663288824971398),(1324,100953275899579284265820174),(1325,104580053358429218768371735),(1326,73450730012249808406995078),(1327,1085495067773894856),(1328,1288108114348269599),(1329,136905506963634),(1330,1094504467595583658),(1331,247607957051781775102520213519),(1332,3383631),(1333,38689795628726339617996814),(1334,16175079633),(1335,3416411),(1336,9187460452737296728210),(1337,136350046101534),(1338,136905372803297),(1339,1121528813467664568),(1340,136353804197974),(1341,136905507012824),(1342,2744607),(1343,1040445877024710791),(1344,136355549806721),(1345,123314123386405014953541657),(1346,16644833409),(1347,3247018808625449869326),(1348,1035930179346415677),(1349,1089973374874959933),(1350,1103483625746530456),(1351,1094498968963571890),(1352,1121528813870391501),(1353,8634085096041432768608),(1354,1094498968963571893),(1355,1035927979517337616),(1356,8265123215508995563547),(1357,132505111175335),(1358,9150670557827942449320),(1359,8486340030308973068315),(1360,132505715417264),(1361,3481969),(1362,129206173802669),(1363,1040445877024571527),(1364,75264524642109967430238414),(1365,3449203),(1366,101716705247376),(1367,1035947773277192231),(1368,411077715929231053555777610326019267510278),(1369,113812742193233),(1370,27649900604),(1371,1040450275608436886),(1372,4722776353871411855374),(1373,2028404384168011861222355525255174),(1374,264949393987766173110248816646),(1375,4722632221638019751950),(1376,3416435),(1377,1360145915297710094),(1378,936862535235281035),(1379,936862532081139847),(1380,38690090808156164995727385),(1381,128107534688406),(1382,576493741612023834),(1383,1117021362931564587),(1384,8634058129426230091926),(1385,13872528070710125060121),(1386,170431214968854),(1387,132505379938511),(1388,73145657443456244431183899),(1389,11585073225236054728730),(1390,129207784136843),(1391,1058466322848465038),(1392,129207784038539),(1393,176475307655190),(1394,75264635254997872939532440),(1395,13577348635934461796369),(1396,73450582456316567458594962),(1397,13872528070709923864664),(1398,132506923581610),(1399,9150675064176684875962),(1400,13651108582383788974135),(1401,1794248),(1402,1040455772025569414),(1403,8892389113149722820777),(1404,968387732626915470),(1405,3481963),(1406,9187577550176100221080),(1407,3416427),(1408,9187564044323275612333),(1409,127008694198471),(1410,1085481323139809415),(1411,133605831123122),(1412,72846488553444473883279498),(1413,65289927034731647728173070),(1414,1085497268072218825),(1415,123159999938588),(1416,136905507045564),(1417,132506722107441),(1418,8486321992267675230262),(1419,2028466291749516073564784185065478),(1420,65289927304997658451706002),(1421,1612416766616289350),(1422,1058466323049865370),(1423,8929206034605582499975),(1424,16107307057),(1425,1121528812259319953),(1426,972895731106586825),(1427,136905573990505),(1428,1008923428546789520),(1429,1013428127551529110),(1430,14161641672),(1431,1094495120404332698),(1432,1040449725315760270),(1433,114363102093451),(1434,38690090862208706373009430),(1435,118211594215559),(1436,14564294856),(1437,118211594559638),(1438,15101288648),(1439,1085485721589465289),(1440,118211594494102),(1441,123709622509772),(1442,968389382498336903),(1443,118211594518678),(1444,136904298930380),(1445,119311240364231),(1446,7969961830324536213633),(1447,226507986051152),(1448,468430990793433110),(1449,136904768684149),(1450,8671010166567827783815),(1451,9187577558973267247304),(1452,1914089222441615402),(1453,123709286916303),(1454,233649442471950),(1455,1085491219147604166),(1456,132506252378321),(1457,8892389113699881304268),(1458,1042418960044743255793500348454),(1459,1085497268139139241),(1460,927841589400092687),(1461,1558295503815794719),(1462,1085494518957547689),(1463,134705611301043),(1464,1121528814205984944),(1465,1094495120471548054),(1466,2914918868503522131982),(1467,133605831172309),(1468,1058466322915647686),(1469,972895730905047175),(1470,136905573990569),(1471,8892339564757392293904),(1472,819734300642762767),(1473,120410617782426),(1474,1288077324264357913),(1475,1094498968359362743),(1476,70730683825120790760251596),(1477,616566986089552807519216533633),(1478,1504246261309030431),(1479,75263602214811197378969750),(1480,65289927304997659861041304),(1481,1085482420772519966),(1482,1693419987324903511),(1483,127007620407462),(1484,1099011915513651410),(1485,1585337444088799309),(1486,7505387856700126030729720984199195),(1487,1121515067826962569),(1488,986403780672577695),(1489,1121528813870252208),(1490,1008921229322158224),(1491,13873392827815452155992),(1492,12765628834200219279389),(1493,3948044634570608992298),(1494,2951834874649078054929),(1495,1040449725517127830),(1496,7674777888648898789520),(1497,8855486620552029077654),(1498,129207784661197),(1499,129207784562893),(1500,1085494518957400233),(1501,1585333595798102089),(1502,1288061931101593614),(1503,1012654900665982928595003195398),(1504,972895731106373811),(1505,1117005967486885966),(1506,9187577559523492823249),(1507,1288077325875011598),(1508,963857191877664907),(1509,133605092925618),(1510,1292603468309790800),(1511,8301746486032659988614),(1512,118761685926023),(1513,114363102478471),(1514,103915124400186),(1515,1121530462130856089),(1516,1085491219147604103),(1517,8486475169637500305608),(1518,8523382168583599734931),(1519,193521630584911),(1520,8486466158589753508040),(1521,62129655521359),(1522,1048636),(1523,21475827729),(1524,8634058125577939419334),(1525,98967590625448),(1526,13208413754460270772294),(1527,132505111339181),(1528,1121523315976634537),(1529,1630362445917470779),(1530,136903694655641),(1531,1121523315976364201),(1532,1121529913046130869),(1533,62128917250127),(1534,8560329705974331457736),(1535,1040455772629557383),(1536,1121530463808970968),(1537,936862535235461255),(1538,129758143275051),(1539,972895727079022663),(1540,8671005660219488985293),(1541,75264487744112170787610774),(1542,1121529911972389045),(1543,616561847416868611005405929655),(1544,1121528814205788361),(1545,7302553858654636807934968194465862),(1546,9150670554527864299720),(1547,4722803375469175758865),(1548,1058466323049701515),(1549,1396163716932059167),(1550,8707921672962785788108),(1551,136905036882101),(1552,1121528813870317781),(1553,1040450275608510671),(1554,1121528814205984976),(1555,1288072926217846801),(1556,27649843248),(1557,1094503917571219657),(1558,9187573055923462799573),(1559,10589007621191241433136),(1560,1008921229388415025),(1561,184176788381776),(1562,1121528813870252205),(1563,1121528812863619241),(1564,9187573055923462799541),(1565,66526963753040),(1566,128654404575375),(1567,66528037625944),(1568,1085497266528002136),(1569,12507189738243388162054),(1570,3948013102772724645902),(1571,47524769184722489816282461082338172954),(1572,9187573055923462873301),(1573,1121528813870252237),(1574,3039567),(1575,1080983763846643791),(1576,284758551638698842684046065743),(1577,118761685377159),(1578,2351232),(1579,794712),(1580,69521130771167260804972683),(1581,579425459663930110651060027592),(1582,19261292604),(1583,9187573047676253159636),(1584,2629760),(1585,1089984369185931279),(1586,13318846477486608433158),(1587,1121528812326559913),(1588,2271889873848535090615370251567138),(1589,284758853980834210783664201807),(1590,123159933690012),(1591,576519580135342106),(1592,1121530462130856087),(1593,8892168412026620747834),(1594,13208337187768711700559),(1595,34760233285631686878838810),(1596,118211594018951),(1597,128457260727661745998151750),(1598,901329760518984575619112189995),(1599,1638557),(1600,129206509478058),(1601,1292580925502439455),(1602,991280),(1603,1058466323519627468),(1604,8929206035155875692742),(1605,1085494518957547718),(1606,1085494518957662409),(1607,118761685926047),(1608,1121523315976626377),(1609,8375303744657547714602),(1610,132506990485703),(1611,132506990485680),(1612,9187564043226247192749),(1613,576523980329639962),(1614,549957784193497929607120731413282958934050),(1615,1094504467595583690),(1616,133605831139541),(1617,1044962121573015718),(1618,133605830860978),(1619,127558852591715),(1620,1085496717980950733),(1621,9150670557277851328681),(1622,12765664862997775466522),(1623,1121530463473303733),(1624,136903694917801),(1625,8892371093253520957623),(1626,8966104026352293486731),(1627,127008761258150),(1628,1085462078800461854),(1629,1292583126337929242),(1630,8634058125027780444298),(1631,1062978719844090062),(1632,8966180598543021719758),(1633,1040450275608019079),(1634,1085496717242679497),(1635,1080987615895617552),(1636,132506923507913),(1637,2271899769509577041454780643360774),(1638,133605830910133),(1639,119860593516682),(1640,133605830877365),(1641,103367400792108542938767439),(1642,1089990971021205705),(1643,8929264583050610270409),(1644,184170278240270),(1645,73148904475794366233428169),(1646,14698479773),(1647,1040450275608092807),(1648,1121498024323022992),(1649,1044962122311057576),(1650,1121523315238314134),(1651,1121523866068074712),(1652,1085496717980852429),(1653,1058470171474780360),(1654,136903762043084),(1655,1121523315976560841),(1656,8560329705974532849870),(1657,136903761952921),(1658,316941969755201819254670442521),(1659,827016490425324027076103684110),(1660,1008905284121591937),(1661,1121528813870399704),(1662,136904768413877),(1663,616566985609865394661874794625),(1664,1121529912375042229),(1665,1121528812863414441),(1666,1121523315305275561),(1667,1121523865061040297),(1668,1121528814138753193),(1669,1085496717980942542),(1670,97318256050320),(1671,1062978719843696715),(1672,15638208711),(1673,1085496718383653076),(1674,70729097265498519908860042),(1675,132502963200081),(1676,14942159955973921456143),(1677,8560329705972183736487),(1678,8892393620597372199057),(1679,11806925099261208518704),(1680,8264992624319378292865),(1681,1121529911972421813),(1682,136903896277207),(1683,72543519138708075019026561),(1684,134156593365165),(1685,950361788171845811),(1686,16107962497),(1687,599233709255209296722970951818),(1688,1044962122311327951),(1689,8486479672687237652682),(1690,1058462474557808840),(1691,1058470170803519626),(1692,1085466478256726161),(1693,8855364996965891448886),(1694,1121528264047395029),(1695,9187559539076260004040),(1696,409872650027130902),(1697,136905641001160),(1698,127008291545287),(1699,9187523510829668040857),(1700,136904835915995),(1701,136905104359640),(1703,8929206035155875651785),(1704,114363102224523),(1705,1058470171206344843),(1706,132506923376816),(1707,8855419025868774957083),(1709,1080950232500273168),(1710,13208413748962376736809),(1712,14564286664),(1713,127006881923177),(1714,8855486620551492485288),(1715,109412029908202684592807978),(1716,1094493471136735379),(1717,1121529913046376658),(1718,1094495119531794579),(1719,9187564043225576104141),(1720,1058460275534569670),(1722,9187573055923731357912),(1723,132506923507916),(1725,1085495067505270953),(1727,1008925627905581208),(1730,13355924648406880313355),(1731,1044962121035997319),(1732,1089990971155439762),(1733,8523368657784717525126),(1734,3984978645767281836046),(1735,9150666051479267909830),(1736,1121523315305160857),(1737,1414162721406165018),(1738,100067437764751),(1739,1121498574213071001),(1740,130306356682952),(1741,1121530463137489065),(1743,13023977838920633810992),(1744,936862535436583047),(1745,12618090910408166268950),(1746,8966090515553747280019),(1747,6715299469140554866704),(1748,8966104026902922125513),(1749,16711950553),(1750,1085487371528036553),(1751,1121528813937426640),(1752,1121528812863619273),(1754,136903694680245),(1755,16376242364),(1756,129756399468732),(1757,136905574121681),(1758,133606502006965),(1759,238047958712342),(1760,1400676665629884486),(1761,15101206735),(1762,132505849700559),(1765,74962367014719950362837190),(1766,116009685147786),(1768,1013428126947156118),(1773,1094503917571096749),(1774,1040450824424702118),(1775,968387729405624455),(1776,132506923434160),(1777,8043600130098720235574),(1778,123615100291544634567647238),(1779,1747451634491203618),(1780,175930450862133),(1781,73450582442805770187129014),(1782,1819509228529131554),(1783,819754099772031030),(1784,133605831155925),(1785,1094503917571219669),(1786,981904030141407378),(1787,8670924592677014536362),(1788,262466865186225991416331493382),(1789,117570471193471488694116358),(1790,986406529988247702),(1791,28723388447),(1792,7637771781922016583734),(1794,601707171482019217629267410998),(1795,1121529913046163637),(1797,62871780391747587306209334),(1798,1288079523287638030),(1799,1040448076048335047),(1800,1040451924674601159),(1801,255045873673483131460744527882),(1802,1103514961828012178),(1803,1040455773166624934),(1804,1040449725651321031),(1805,62871780481821228651331718),(1806,127007620407335),(1807,8523413693780991590534),(1808,1058470171944542378),(1809,968388282986668167),(1810,9187568539678377894089),(1811,9003020034147788226716),(1813,16616688732437931716369072554770653190),(1814,1085481323207401670),(1815,75264561540079722029277330),(1816,1080966174814453809),(1817,111829918476942290041921591),(1818,2621553),(1819,13208386729564038815782),(1820,1058466322848104590),(1821,599232500292500697545736077446),(1822,1040450275608486038),(1823,1062978719843827884),(1824,8966180598543021457585),(1825,21476384896),(1826,8265069165717538734161),(1827,981871590654828571),(1828,8671005666816961405067),(1829,986406526230118547),(1830,1396179110363324454),(1831,986402128183541899),(1832,13355924648408021327914),(1833,8043492070650799120522),(1834,1117025764669620397),(1835,124806650757288),(1836,98967590600871),(1837,13872528070710125273191),(1838,1099011914909573335),(1839,1094495120471548039),(1840,1012654900665982928595003260938),(1841,136903225057464),(1842,7932924197298468274200),(1843,1080950781651591198),(1844,1396179110363324438),(1845,1121521114201645228),(1846,86446239720618525935665210),(1848,1035946126091075784),(1849,3506304),(1850,810742502202212376),(1851,1053941280395296874),(1853,927840490828922958),(1854,1035941176207327271),(1855,1085497265991680176),(1856,1085480223561449648),(1857,981870484633411611),(1859,32644945174211963858010150),(1860,9187564043226314096808),(1861,136905507012792),(1862,8486484121854260568154),(1863,8265123242997524987979),(1864,1121526065225236665),(1865,963853886832238615),(1866,1053944579600334891),(1870,1089994265327509618),(1871,1008905284121591904),(1873,711654509138894875),(1874,1843405),(1876,7896044219949998620695),(1877,963870386016215063),(1878,8486186851288941322263),(1879,1035926881885814886),(1881,960678044181284148693388820546),(1882,1117019163639873575),(1883,2891904),(1884,481935191867383825),(1885,1085495067438088337),(1886,1094495120403939478),(1887,1094502817254269082),(1888,1094495120404390089),(1889,12322888959833657655327),(1890,1396163716931960863),(1891,166038135463974),(1892,175930451304508),(1893,9187311814154826997899),(1894,134705208270977),(1895,1008919572671356943),(1896,355810761391726614),(1900,91282533493058972573630478),(1901,16644964481),(1902,9187406391946964574286),(1904,123159664664662),(1910,963874236656844886),(1911,114363102445583),(1912,1040445877024596103),(1913,1914089222441812010),(1914,113813010571345),(1915,1058470170803527819),(1916,1058466322915647623),(1917,1085487920612253835),(1918,117570471175457090184601610),(1919,1121530463808970936),(1920,1121530462734844057),(1921,6510051359),(1922,8486213926214093299735),(1923,1085496716705767594),(1924,11142108172536653242382),(1925,8966135553199758000274),(1926,1121528813870317752),(1927,8043744286519219970071),(1930,1085496718316142761),(1932,6863008500583537827867),(1933,936862535571259531),(1935,100065222246449),(1937,1396149423280922662),(1939,1693419988130340967),(1940,12987588814959610028086),(1942,1121523315305423032),(1943,170434436194342),(1944,118477903405421912725274630),(1945,1396179110094872614),(1947,1121529913650028701),(1948,1121529913650503862),(1950,13208332681419566997542),(1951,1121530463137374361),(1952,12765583798204147130397),(1953,1080962878159519856),(1954,111829881506892948957519927),(1958,9003105606937009922230),(1959,122407096840672632358789126),(1961,12765628834200420605963),(1962,98967926169768),(1963,856725236208822013031818412063),(1964,13208386729564038815799),(1967,931005871798895159291025457210),(1968,1080990366620844071),(1969,8966099522201434030248),(1970,1080992565912535083),(1971,927843788423381007),(1972,1085496712611577990),(1974,9150512885652569923662),(1975,1080990366620327975),(1976,9150422813660022513722),(1977,136903694672053),(1981,8670987648569691291786),(1983,616567590146598210915469172888),(1984,1085496717980680364),(1985,136354139668508),(1986,74962256293718162583183510),(1988,9150593986187239162008),(1989,1022435325195247754),(1990,86447051521488347440865294),(1993,8523373161384681005198),(1994,1103514962096447634),(1995,70125667485965818562920584),(1996,596757829619378413292138127536),(1997,977397681265098767),(1998,8043618171433854951451),(1999,126457193234599),(2000,11326598117526849339407),(2002,8855401009271242760281),(2003,8966104026349407748235),(2004,1117005966950203407),(2005,8560329700476840362167),(2006,166033839439910),(2007,8855364984325265956945),(2009,1116979029519302672),(2011,92487031332919954129707026),(2012,120410953367702),(2013,203417369329699),(2014,8966158070098450620623),(2015,129758144315435),(2016,1013396787307986972),(2017,9150670554528199868616),(2018,8634116677871190278351),(2020,7600743172038122463310),(2022,1053962173263995015),(2023,1008893738242277392),(2025,8590729304),(2026,837756952401887248),(2027,409868251980619790),(2030,7932676465779831955487),(2032,132506923409581),(2034,102266997989527),(2035,927827844632526872),(2037,8590729296),(2039,8855419053355559501905),(2040,86446461225662594499076155),(2041,14563672161),(2042,576519580202524698),(2048,136353267327054),(2049,136354072633434),(2050,3383424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c76d81611a59 0x2fbc2018aa482c3 0x122434a8cf90976 0x2df435485fd0a12) (w 0x5842a586670d0a 0xba43b083369a9b 0xc9c24484bf05a6 0x2df434282bf19f2)) (q (w 0x5842a586a90cce 0x1c5445e4d59969a 0x239c49289271256 0x39a238ac6a51246) (w 0x24ac45e85691b82 0x357e3528925124e 0x3b2c5fa80990709 0x18741998af319f2))) (q (q (w 0x357c50d86951a52 0x1a14340859f16fa 0x2f441ae82d301b6 0x356424484bf0976) (w 0x1a146a685731942 0x152c35486671842 0x2d341ab835902c2 0x33b429d81a882c3)) (q (w 0x6a60b084ed09ea 0x307c34a832719f1 0x6a42758a848a97 0x1a7c46f416182c2) (w 0x2dbc1888fd70353 0x5b45768bef0d2a 0x29cc04c8d0d04f6 0xeac037805d0312)))) (q (q (q (w 0x2d7c20784a70b8a 0x32545868c970c4a 0x400c21c8a290a6e 0x5b65428edb0a46) (w 0xcea354c69f1295 0xc6432c878312ee 0x400c29b869f10c6 0x2fa41cc86cf04be)) (q (w 0x10e451485330a46 0x252a5a6cedb150a 0x2d34229869f10ce 0x400c29782f1013e) (w 0x148c5f4836f0ae6 0x2a1421c8a290a66 0x3e42574b4d9db6 0x29cc46480791d6a))) (q (q (w 0x244c41183330662 0x2d340d4869f02c2 0x97c1b7868d02c2 0x17f45f483990d9e) (w 0x28a4299852302da 0x5b676d8a850872 0x2d7e11d8d510455 0x288e29785331446)) (q (w 0x1a2c100850917d5 0x188c3108ad70cce 0x5b45af827d0476 0x2d7e6e18d2c8c43) (w 0x114c18c814105fd 0xbfe352892b10ae 0x152a5e8c66713d1 0x35663138d4d8b86))))) (q (q (q (q (w 0x199c5e88229178a 0x2d7c310843915ae 0x1a94492422982da 0x17041e98be096bf) (w 0x18ac3168d510c0e 0x1a8c4a34bd19746 0x35ce340816c9abf 0x1a8c48784531239)) (q (w 0x107400e8c649af3 0x26ac3b9858d1826 0x169c3ea87d7076e 0x250449d85690c6e) (w 0x229c4768933123a 0x193c6bc86a3121e 0x2b453d8d5f1ae6 0x2f8404e81b7070e))) (q (q (w 0x2fa41e9835d17a6 0x14cc107866f1aa2 0x18841148bd11a5a 0x2faa2d3c16102da) (w 0x2fa23eac685057e 0x14cc2d387d79606 0x18841148bd11a5a 0x27a2114c16d02c2)) (q (w 0x171c5f5812f0cfa 0xac0118bf501b2 0x25840d08007005e 0xbe0b6840f0312) (w 0xba206ccd970341 0x88406c8195066a 0xb9c4d140d9838a 0x19a406c8beb044e)))) (q (q (q (w 0xbc1cc86810d12 0x14dc6a8816d1452 0xb945f5402f8a5e 0xbc11440d985ce) (w 0x2df43ea402f9a5a 0x34b46e1802e8b4f 0x27a42d38694805f 0xd6c6128c088b8f)) (q (w 0x171a310cc1115ae 0x5840b686210cce 0xbe114802f0bfa 0x8042848d211b71) (w 0x8a62b786230d16 0xbfa2b7c6a5124d 0x31fc4ec856f0432 0x15cc50e81611dc2))) (q (q (w 0x30843338d591436 0x10bc1ad86670452 0x2f1421c816d086a 0x10d4217835b0cce) (w 0x18746dc422982da 0x26bc39742ff8d16 0x1a946188d1f10ae 0x3424189854b1436)) (q (w 0x17f42ba8db918fe 0x199c610822915da 0x10d42178a1d06b6 0x8a6017816d0872) (w 0x18b430385c118b5 0x152e6f0862b1746 0x171e5f782bf19f1 0x1f562a5861f1d21)))))) (q (q (q (q (q (w 0x171c3ea8b8b0c49 0x5b41148c6702c2 0x2e2e2e08d4a9347 0x268c5148bd19822) (w 0x1a9445e49a382da 0x316e30f86889813 0x2bb4632c3e107a5 0x30945f0857518b2)) (q (w 0x268c3798c5b1822 0x5b40b082290a96 0x34445f44229805e 0x34b4299816d0d12) (w 0x3cb42ba49a38452 0x268c30285e91452 0x1bcc1148d2d005e 0x1a8c7a1402f82da))) (q (q (w 0x50418c87229347 0x268c5238a2898b7 0x8a4696816d005e 0x96a017c16d1b6a) (w 0xb2438c8a2f1dde 0xe6449d8b2103ae 0x231407686810b7a 0x19a417282df1082)) (q (w 0x584487802f02da 0x1a8c297853306b6 0x27ca4d1c2291a5a 0xdbc6af893b1af2) (w 0xea453d80ed06ba 0x81c10488c51082 0x268c7a182e105ce 0x584351890f06b6)))) (q (q (q (w 0x34b4299852f02da 0x357a104c02f0452 0xeac6b249a393f6 0x256436f8a6f059e) (w 0xba40ca887d1aae 0x217c48e8d2d118a 0x5b434085bd19c2 0x7140e4802f0a6e)) (q (w 0xd6c0b0890f0412 0x34b429785330d46 0x284c4ac49f38452 0xba40ca887d1aae) (w 0x256642f891d118a 0x19746af8d7919c2 0x714351890f13e6 0x14dc01782090392))) (q (q (w 0x8a4696816d02c2 0xbe1148d2d1b86 0x34b2104cbd115e5 0x24aa114c2090a46) (w 0x8a401749f38d4a 0x13ec696402f82da 0x1a7c4a242299db6 0x14040c481a69427)) (q (w 0xe5c1ab824d150a 0x8a46d6802f0a46 0x1a7c4224a47805e 0x30943038b3897a3) (w 0xbc523816d17c2 0x28fc24d416d82c2 0xbc4aa816c947f 0x10b62168d2c82db))))) (q (q (q (q (w 0x1bc543818910f9 0x2104204840d06ba 0x13fc21686a3121e 0x5b476d8d2d09ee) (w 0x291c01784c702c2 0xbe523802f1ac2 0x6440b0c69f10c5 0x5b60a0814b14e6)) (q (w 0x217a0c4c6a311b5 0x1a8c48e442d8d46 0x291e351887c89ef 0x243a543c6a31081) (w 0x10ec6964b398d46 0x2a12670c02f087a 0x1a02688cd2d0412 0x9dc67c8ecd0c3e))) (q (q (w 0x2c8c6708d110a96 0x347e5428d2d005e 0x15d41e9822715d9 0x2f843798c5907c2) (w 0x347c6088509183e 0x9dc67c8ecd1802 0x2c8c6708d110a96 0x3446542802f1a5a)) (q (w 0x9dc67c8ecd195d 0x34b45918ce10c56 0xcda657ca85005e 0x30f47298d1f8622) (w 0x1b425f808f0126 0x122430f82df056e 0x1a043428bf5173e 0x1a3467c8be906b6)))) (q (q (q (w 0x182430385fd0d26 0x33fc1048c7f195e 0x34b45918ce11a22 0xc425cfca85005e) (w 0x70c6c68a1b0536 0x146c0378091187a 0xa641268ac50756 0xd6c2b783971b5a)) (q (w 0x17c430385fd0d26 0x123c1b38cf904be 0x2e7c2fb8a851646 0xa6e696802f19c2) (w 0x24c657c2dd066d 0x102420684b71f3e 0x1a546b082b91a66 0x30446128509183e))) (q (q (w 0xd9c67c8ecd0536 0x34b45918b9f091e 0x24e670802f150a 0x18ac64a80a7081d) (w 0x1a345a681a88537 0x17f42998be906da 0x148c0178a290536 0x24c4cc8ce10126)) (q (w 0x1aa415d8a78896f 0xa7412586812006 0x3425b83110662 0x103465e83ab00c2) (w 0x1b3c5118279014e 0x2fa41ae836d0732 0x18242fe86930d1a 0x36b40cf81970536))))))) (q (q (q (q (q (q (w 0x14cc291802f1452 0x2b92030cce10126 0x19743798d23053e 0xc842258d791abe) (w 0x2ce45c286df14de 0xa7e54384f71db6 0xd6c114836d1a4d 0x184049852f0a66)) (q (w 0x2df42de8d648577 0xeac6af865d14f6 0x6246a0878f1af2 0xaec59c829f01ce) (w 0x65c5438a470272 0x10b427b8229033e 0x14dc0308edb06b6 0x24c291852f0a66))) (q (q (w 0x3f34699402f805e 0x1865f48ced007a 0x24e01786a511ed 0x334c2f88c7b0ee1) (w 0x8a62b4836118d6 0x1e6c57f82191ca1 0xa7e2b480930b0e 0x1a9c7a784590951)) (q (w 0x8542fd87b90f7a 0x2bfc72881af043a 0xec43d0879b0f02 0x11641488c768577) (w 0x1dc63dc85fa896f 0x85610e82151995 0x39443da878107b9 0x1e3e1d884b7042a)))) (q (q (q (w 0x85452a844f1755 0x1e3c0a7814d0d4e 0xd7c1b282bb12a6 0x183c2be829f068a) (w 0xa7e2b480931a5a 0xf7215dc6a51245 0x53425b414f829e 0x1d142278382829b)) (q (w 0xd7c0a7814d0d6a 0x254c2c485870042 0x1ed43ce878112a2 0x167c14f85d50f62) (w 0x33b41ea86070c4a 0x131c2b482291dc2 0xec415d8a851a5a 0x41443340218126))) (q (q (w 0x844f9865d1be2 0x86542802f143a 0x32c4d483a30d05 0x1974531864715e6) (w 0x33e467e8714820b 0x18b434186090402 0x414307866f0c4a 0x15cc5af856f0042)) (q (w 0x1a345428d2d05e2 0x8457983a300e6 0x34b4542856f0ae6 0x1c9c6fa402196be) (w 0x89c2ba864b0016 0x17ac2f38a1d0572 0x2bcc7f08695065e 0x27bc33d853b07c2))))) (q (q (q (q (w 0x846648d770bfa 0x866968a8505e2 0x2a14312867b1a99 0x29141f541059a5a) (w 0xcc41998a0d0496 0x3b841b08ee10126 0x4143038cf319da 0x131c5af80211436)) (q (w 0x860498d2d150a 0xc4450d82191d0d 0x1c1158df50a32 0x166c0e681e7000a) (w 0x123c325835b072e 0x39ac2e38cf9056e 0x15dc32e8e8b0402 0x15bc6768cf10ace))) (q (q (w 0x27bc12f85f10c0e 0x16dc5d18c25186a 0x34b4542802f0042 0x75c14687d08043) (w 0x5363528816820b 0x820a7c09300fa 0x3b4464402192aa 0x2322114c69f108a)) (q (w 0x1a7c49f429f8d3e 0x862b080208577 0x24ea197c3330311 0xcd4462435f8d46) (w 0x231419881888747 0xbc35188fe896f 0xcd40fe81e68ac3 0xe7c1ca859b1cc6)))) (q (q (q (w 0x1c560738bac8afb 0x268a393c07d07fd 0x1074140844b1af2 0x1d5c38e876f058e) (w 0x2a1c07687270eba 0x2ce42918edb032a 0x1a8c6968197103e 0xea410389588e4f)) (q (w 0x35e42b18d2d0042 0x1a043448d5f0cd2 0xd841af85bd14f6 0x3b6c462872706ba) (w 0x2ce429185371452 0xcd435180211a5a 0x9fc18c84b68e4f 0x1e8c4bb87090676))) (q (q (w 0x159c1af85871642 0x29ec62f859f0b7a 0x14bc2918a291db6 0x10b43518021032e) (w 0x231213fcd2d0a6e 0x1a8c2cf83351336 0x148c60e433b86be 0x15d40178d2d0a66)) (q (w 0x9fc19d86810d1a 0x2ce46968195150e 0x15b225bc0211db6 0x25043abc3b10ad2) (w 0xcec340864f096e 0x13dc76d802106be 0x1a8c0ca8a871672 0x148c13f8d5f1af2)))))) (q (q (q (q (q (w 0x316c462433b9a5a 0x193c19983350312 0x357c19d85bd0d02 0x148c27b8edb04fe) (w 0x8459c8537085a 0x62669686a31452 0x166c10380270085 0xd7c2de86890752)) (q (w 0x6540c4835d06c2 0x840cb87270826 0x2ce46968a291db6 0xd7c2b38c128313) (w 0x19745cc86470f52 0xeb46af873b06c6 0x112c6bc844d162e 0x2ea419082cf1282))) (q (q (w 0x1b7c3708a6f0f3a 0x6245238d57188e 0x229c76d866f1672 0x28a41c3893311da) (w 0x10b429184f70d46 0xffa0c4cd2d0a6e 0xeb404386f90856 0x29bc3ac82cf0dae)) (q (w 0x68436f86e30136 0x2d1c06d812b02ee 0x229c352844b089e 0xe1c299893311da) (w 0x1a241ae8d5f09ee 0x842978c890732 0x624514802f0052 0x148c5238d571db6)))) (q (q (q (w 0x4ae69685370d46 0x18dc2b48c1d1281 0x4ac190877d1556 0x13dc2998a471aae) (w 0x15d41af8d5f0a6e 0x1a04346864f19ae 0xbc0148c890732 0x34b4514852f0a46)) (q (w 0x8476d81890d46 0x10041078d0e8257 0x2504590807d04b2 0x1d6455586370ad2) (w 0x1e0c3bf877d0e12 0x19641974207903e 0x14dc21684f7040e 0x335c2ba835f1abe))) (q (q (w 0x1a04346864f06ba 0xbc0148c890732 0x624514852f0a46 0x1a8c09581971db6) (w 0x2d1a103c0211a5a 0x4ac103844b030e 0x4ae69685330312 0x27a0c4c68d13cd)) (q (w 0x1f2a103c021191e 0x15bc5af856903ae 0xccc103427f9812 0x1a02103c4530896) (w 0xcee600832f946a 0x29dc5b0867d0311 0x62633386690042 0x1a445ed8db91849))))) (q (q (q (q (w 0x335c13f435f8676 0xd74318835f198a 0xcec0c480db0976 0x12fc08a8761005e) (w 0x2c1e7427f8042 0xccc4d48fe10bd6 0xadc3f785fd13d2 0x170c2db864b0ae6)) (q (w 0x1bcc53d865d0c8e 0x84017899913e6 0xa7c1148b5086bf 0x65468983350b3e) (w 0x1a7c7d44363950a 0xb1c38c87590802 0x6a45c3829f0452 0x19341d882810396))) (q (q (w 0x6441b185731426 0xaec1b08195032e 0x29e45b08a29161a 0x2a14095852f0052) (w 0xd7c354802f0a0e 0x4ac2258507040e 0xd8e19981a8858f 0x2a140c885fd0396)) (q (w 0x141c103835f058e 0x29e20e5c12b0896 0x148c8014207991e 0xcd40c442c7950a) (w 0x65451485c10d02 0x4ac0e582c70042 0x3b34284868a8857 0x84683442d8042)))) (q (q (q (w 0x412226c12b0b82 0x33ec10c8b5f0ad2 0x27cc01085770ade 0x18e462683fc820b) (w 0x17ac2b383ab089f 0x53c327810515da 0x33e4121823b0d2a 0x111412f828d089a)) (q (w 0x1cc64b8c090826 0x29ec4f98a1b066a 0x2bcc2e0842d0042 0x72c163842b143a) (w 0x17046a583330256 0xb1c2158a1d15e6 0x72e09580210396 0xb1e54280211715))) (q (q (w 0x90c34a864f0209 0x302412f844d19f2 0xb1c2168335192e 0x4ac57985c114f6) (w 0x59450d8a850042 0x17f44f18d54858f 0x14740b28163058e 0x113a163c12b15e6)) (q (w 0x193c146814f0ace 0x8ec34a8a1b15da 0x113467c82430666 0xcd420984451812) (w 0x17f44f78d55085a 0x2bcc2e08a7b13e6 0xeac54280210256 0x53c368442b858e)))))))) (q (q (q (q (q (q (q (w 0x325c209844504be 0x2bcc50d821900e6 0xb1c1d5812b150a 0x352c199842b0ade) (w 0x4ac0108af30b82 0x84340414f950a 0x10ae3468a85058f 0x10ac226c5c115e5)) (q (w 0x2a12215ca850256 0x1a44340444d889a 0x97c1a98104889f 0x193c19a8c971812) (w 0x2bcc28b844f0d2a 0x286c542802114f6 0x2bcc6838c96820b 0x10b4010810519f2))) (q (q (w 0x53c215844d150a 0x36e2082c3330256 0x1a440a7c625192a 0x122423a86811912) (w 0x4ac542802114f6 0x1cc423a442b820a 0x1bcc2e38b10885b 0x12241ad83e5085a)) (q (w 0x10ac2e085c30b6e 0x2a140958021005e 0x1704596442b820a 0x1f4a216ca850256) (w 0x27cc1d8856916a6 0x1136542802114f6 0x164c1ad837308e9 0x15dc2268b5f1842)))) (q (q (q (w 0x17f42b7842d14f6 0x8421585f10c0e 0x287454281cb0256 0x15dc67d442b820a) (w 0xcd4671442d8bfa 0x16dc34482010aee 0xd7c318842d16e2 0x8454281050856)) (q (w 0x142be444f8256 0x113c2f58db9199e 0x80467c823b0486 0x1a242168c2516e2) (w 0xbc60085b70cd2 0x10ac1af86310042 0x113e0958105150a 0xbc2f383e116c5))) (q (q (w 0x193c5938c5088eb 0x15a413f856d1dc2 0x8423a856f0762 0x15d45af8a1d0396) (w 0x10ac1af8631089e 0x9fe0958105150a 0x161c1b0833b1dc1 0x167c32787b10f3a)) (q (w 0x15a422687d30baa 0x17c42fe856f0762 0xd7c2278b5f04fe 0x2a140828a1d0856) (w 0x72c0958021005e 0x4ac53a8d4a820b 0x189213fc1050042 0x9fc297835f96c2))))) (q (q (q (q (w 0x309213fc12b020a 0x29d413f442b96c2 0x9ea13fc12b020a 0x189464b8bef0b8a) (w 0x15a42ea85f10d2a 0x2bec08281970256 0x72c1d883830efe 0xb241ae8596889b)) (q (w 0xcd414f8229083a 0xaec2dc8cd714f2 0x1df438e876f089a 0x15dc1d883830f06) (w 0x28a42b18cdb1426 0x4ac0ca81cb005e 0x400c31881050042 0x12645fe444d84fe))) (q (q (w 0x1d5c509444f805e 0xbc2c0857516c6 0x41431885330396 0x193c13f90030256) (w 0x5b41b144b7889a 0xd8a0b6c27f020a 0x36e4189816d0e46 0x400c19a829f0c9e)) (q (w 0x41413f812b0886 0x1874227416d889a 0x15dc25b82bb02da 0x414221827f0c62) (w 0x2d8424582070256 0x1134082812b0042 0x2c34514416d84fe 0xd8a221c68d040f)))) (q (q (q (w 0x323c53c82291cd2 0x159c31b87d90e3a 0x2d840b6848b16c6 0xaec19a829f0886) (w 0x6540e5802f096e 0x41413f85330042 0x148c226864f0256 0x324c433416d820a)) (q (w 0x110c291852f2006 0x6a410c81050396 0x4ac0b686a90666 0x4140958a6d04fe) (w 0x17f472085ac853f 0xa7c75e833c86c7 0x6140d483631426 0x4140178333030e))) (q (q (w 0x5b435480210256 0x148c4e7418584fe 0x6a4082827f0322 0x8a20d4c33304fe) (w 0x1e843b9841d066a 0x159c53c83610b0e 0x14cc2cf8b630052 0x6a42978d130a46)) (q (w 0x5b435481850576 0x9fc0ca81cb005e 0x336a082c1050256 0x5b62918a290ac6) (w 0x400c0148cdb1359 0x148c29b8a290ac6 0x2a140828a73005e 0x33641fe41858256)))))) (q (q (q (q (q (w 0x2f440cd81608353 0x2a140bf8e0d01ce 0x159c63a82ba8397 0x344c5b18cc10b3e) (w 0x14bc01785fd02da 0x72c370879d0a66 0x61453c85232006 0x414539812b150a)) (q (w 0x284c5d4816082db 0x72c36f8a6f02da 0x29cc29185372006 0x61453c8a85020a) (w 0x5860828a730116 0x28320b6c12b1332 0x5b6082816d0116 0x1704340868d06bd))) (q (q (w 0x2f120c2c52f1452 0x170431641cb8cce 0x9fe57983f90453 0x14a42928db106b5) (w 0xa7e0b080210256 0x36c07c89e11dc1 0x41450681d70fda 0xcf61b087148577)) (q (w 0x58409585c10c4d 0x12b470a8d1e86bf 0x130c25d80c505a6 0x3b421b1c6910042) (w 0xaec07c8b5f1c3a 0x2d7a15dc105141a 0xb44507859b067a 0x3b8415d8c0905c6)))) (q (q (q (w 0x97c1008d0d06c6 0x398c340868d06be 0x104c2228395029a 0xd6c2e08a7b053e) (w 0x148c2948525141a 0x584082812b0042 0x2fc46848576829b 0x35ea14fc5c314f6)) (q (w 0x29ec01c868919aa 0x287215dc29f0b86 0x1d641fe85470312 0x92c209817f0dc6) (w 0x1a3410082e70c5e 0x5b46848b7d0d12 0x7140338d030b86 0x53415d829f020a))) (q (q (w 0xbc010812b02c2 0xaee3528a988313 0xcf62298c891dc1 0x169a163c2c702c1) (w 0x1a541d585eb154a 0x15bc53785fd059e 0xaec0c08c450dbe 0x8416385c118fe)) (q (w 0x28340b681610256 0xb1e0a68a1d020a 0xaec7f08c450add 0x5b40958c7f06b6) (w 0x53450e8105141a 0xb1c3348cf90cce 0x15b2082c18902c2 0xd4c2b383ab067a))))) (q (q (q (q (w 0x843d38475192a 0x199c327814d143a 0x6243348cf90d1a 0x1704163865d13e6) (w 0x5b60958161020a 0x114c770814f1911 0x33ec5af85690ada 0x1a34333864f0042)) (q (w 0x4142e089f30d22 0xb1c32e85770256 0x5b42b783b102c2 0x10aa082c14d143a) (w 0x2664082414d9842 0x612082c12b02c2 0xbc80080930042 0xeca010c1050ac2))) (q (q (w 0xbb4017c737140a 0x534209881111ee 0x39ec3048c3506ce 0x19a414f8c210042) (w 0x33bc1ad40939802 0x30d46128e570c0e 0xa7c334809315ae 0x276a049cc011842)) (q (w 0x4ae0108105a00a 0x93c1a1416184be 0x1e7457f85890bae 0x40143fc85590e5e) (w 0x3abc53184a10ad2 0x17f472b87ef1cee 0x167c01085f10c12 0x27520b6cdaf0b86)))) (q (q (q (w 0xcc420784a500de 0x161c0eb835d0672 0x1fe4384879d0b12 0x15a42cf80210aae) (w 0x395c3f78a630942 0x395c57680090ed2 0x170c006800f17d6 0x36bc2e18eaf0c1e)) (q (w 0x360b6862b04be 0x1a1417484890ec1 0xf0c19a835b0cce 0x3e04a840d18b2) (w 0x28bc73689d50f29 0x39cc2ad831114a6 0xf0c294806500de 0xd6c63f8b33030b))) (q (q (w 0xa9c58086850cce 0x91413b825f0042 0x8ec588857515da 0x345f7800f0c56) (w 0x36bc2e085c302da 0xcc415481848313 0x199c1ad8c7f1666 0x6020c2cb110042)) (q (w 0x2c0434242bb80f2 0x9dc12f8189030a 0x2c442ba8aed048a 0x704007862b0476) (w 0x170c0b6800d17de 0x386a007cdaf0b82 0xd6c19a818587c2 0x2c2e086950cce))))))) (q (q (q (q (q (q (w 0x235c09e88b28313 0x1fc41ad42459db2 0x91403786950cce 0x1704010855b145e) (w 0x9dc007818904be 0x2c442ba8aed1b5e 0x18ac006823b17de 0x6141ad418982da)) (q (w 0x62434a86670666 0x36bc2e0800f0016 0x345f7862b04ee 0xf845e9400f82da) (w 0x1a54333835b030b 0x2fbc0078daf0b82 0x12aa006c16d001a 0x394c68a400f80de))) (q (q (w 0x152c5a383331d96 0x17f430f8e270912 0x82463f8a290c0e 0x7246d785c1183e) (w 0x19a434282bf056e 0x3c1c2416d801a 0x196a007c02100ce 0x1b4802872f05da)) (q (w 0x2d1c06d800f0316 0x82463f84890a96 0x1a1416f81c90042 0x181c1ad861f0cd2) (w 0x1140b685fd0b82 0x14246d7800d17ea 0xafc57987d51366 0x170400686690d0a)))) (q (q (q (w 0x84255400d9b5e 0x32036c06f001f 0x845f2400d8126 0x3a7a0c4c31302db) (w 0x104c7f5418b9fd6 0x234c3ff88568413 0x18246dc42458042 0x72c56b42c7886a)) (q (w 0xb1c0c541cb9b72 0xb1e21c84130042 0xb1a19ec43518fd 0x2b5a163c00d0312) (w 0xb1e00682c71962 0x23421a9ca990b49 0xcac0d2435f93ea 0xd7a195c43d0872))) (q (q (w 0x2f1460f435f8f8a 0x1e44373866906be 0x92a1afc4130766 0xd4a1b1c0db1676) (w 0xb9416f836306be 0xcf457982ff0912 0x19a40338ad70656 0x10d401082c70392)) (q (w 0x1a2a163c00d0872 0x62a17fc5c316ce 0xafc342418b8042 0xbfc20984390316) (w 0x24aa0c5c6930d22 0x26bc55a42bf8f1a 0x2bcc48a8141057e 0x8445e885711a6))))) (q (q (q (q (w 0x62c19683271fd6 0x10d401083130d22 0x5062098439066a 0x5060a084350395) (w 0xb1a0c5c5fd1b71 0x2f92006c00d0282 0x3dcc73d8d290626 0x202440841419a06)) (q (w 0x39ec0a0866706ce 0x340108d031ee6 0x72e58981048283 0x170447b8feb0826) (w 0x340108af30a46 0xd7479784c0857f 0x23ec4798e7d04ce 0x1a6422587f90d72))) (q (q (w 0x22dc04980210c9e 0xbfe00689010282 0x148c039820911ed 0xbfc22988f515e6) (w 0x2404010864f0d32 0x1622104c68d001a 0x824340859f1cfa 0x5043fc879d11f6)) (q (w 0x826010800d0126 0x32c69483270549 0x191c3248bf51dba 0x504379865d145a) (w 0x15a410442a5801a 0x17442b982a51202 0x826049800d11f6 0x179c03182bf199d)))) (q (q (q (w 0x82447e8aed0bfa 0x390c58842a5801a 0x23f42fe82a50aea 0x34802872f0412) (w 0x164a049c0210126 0x1072104cbfd072a 0x294c0c042a58ee6 0xbfe04582bf9ce6)) (q (w 0xb62195c63b0ab1 0x1d642ad432d8042 0xd4e21e862a867b 0x18b21afcb590ab5) (w 0x163c34043638b76 0x20d451e81f686cf 0x241c61684f9098e 0x204c209844707f2))) (q (q (w 0xe1612f82691746 0x10ae3408a8d0d11 0xb22221cafb0ab5 0x26ac2ad444d84a6) (w 0x11d609c85a4889f 0x2bca250ccf30de5 0x12de1e384ad92ae 0x103420783bf1c1d)) (q (w 0x9ac09544c19376 0x21c412584b089ef 0x32e06582a689f3 0xb2415680b30d61) (w 0x25dc38e833f058a 0x4142ab827304de 0x151e15686b0854f 0x1fca220c1c90881)))))) (q (q (q (q (q (w 0x241c2f1861b13a2 0x14bc2dc86c68ac3 0x7d4634456f9452 0x28a42018b288afb) (w 0x138c5cb859b06b6 0x16ec78a81fb13de 0xf8419283271126 0x4ba2cbc5fd0d2a)) (q (w 0x13e424b83810066 0x28641ad84031aee 0x138c5cb859b07be 0x80c10089ef04be) (w 0x71c2dd8f1503f6 0x47c27b890f0b2e 0x241c60b88128407 0x36e4049814d1412))) (q (q (w 0x17f42ba83270bda 0x35521c0c0210aee 0x100e6dc83f904f6 0xe0444983250cd6) (w 0x15dc2fe83df1aee 0x167c4c043818756 0x189448984e384be 0x80c1c08c250c56)) (q (w 0x21c401085970c9e 0x47c2ba85eb0666 0x13dc48785770bfa 0x18ac27186248407) (w 0x19a448984030703 0x125432780211126 0x13dc48785fd0d2a 0x7ec0a7859a8807)))) (q (q (q (w 0xc1420185bb1e2a 0x88427b890f0bfa 0x15d42bb8203023e 0x158c7f58906829f) (w 0x97c08242038826 0x138e6ca840e8807 0x80c27b81cb121d 0x193c77686948b2f)) (q (w 0x14fc17d45a78702 0x31fc483856110a6 0x202448288130ade 0x238c448890915e6) (w 0x169c30f89131222 0x16e42dd8203023e 0x243c2cb85b71226 0x113c7ac42fb89ee))) (q (q (w 0x2bb2227c911121a 0x155c3848de11d8e 0x75c2cb859f089e 0x80c17d890b1172) (w 0x8427b890f029e 0x80e1d8835e829f 0x204c483802f17cd 0xe0420983f916c2)) (q (w 0x97c1fc862c805f 0xbee5f383431026 0xd6c2e2835f98c2 0x198c0178912889f) (w 0x18246948b110c9e 0x53c27b890f064e 0x113a2b0c11f0042 0x224c489802f0c0e))))) (q (q (q (q (w 0x193c332865d0cc6 0x840a784f7121e 0x32423b402f8ac2 0x3aca227c4890a32) (w 0x17644e68efd075e 0x1b743d68a0512e2 0x242417d872f0e6e 0x13e217dc8e31122)) (q (w 0x22e474580d9070a 0x840a784f7121e 0x158408f833310e2 0x36417d891281b3) (w 0x148c47989070116 0x11c0318477136a 0x83c61e822b0016 0xe1c2dc844f0622))) (q (q (w 0x159c2b9848906b6 0x8445c86490c96 0xfa42b0833310e2 0x17f448685f1029e) (w 0x243c08f802f0d2a 0xd5c1af404789ee 0x36627b890f0042 0x48426e80ef08b9)) (q (w 0x4e43a48fd30a2a 0x11f4482890710a6 0xd6c5798a2918fe 0x171406c422b9212) (w 0x8431888b90456 0x1a541f4833310e2 0xa0427b890f005e 0x47c023829d1126)))) (q (q (q (w 0x17da017c561029e 0x29ec10080d992aa 0xbc48985c31d16 0x243c023829d1126) (w 0x158408f814f09ee 0xccc125402f8312 0x47e1d884a8808f 0x21a20a7c3e10811)) (q (w 0x13439e420182fe 0x19645b580b508fe 0x60400b87810e92 0x4dc2d28e7314a6) (w 0x8ae7f58fd3071a 0xbee26484cd0e89 0x232434d8aeb1181 0x1cbc3f18ba686bf))) (q (q (w 0xebe3508a6a870b 0x39ca22ec3190659 0x2aea27cc361133a 0x7cc00a82350562) (w 0x49c1a180af024a 0x11540c1401582fe 0x10842138a54815f 0x103c1cb8d60824b)) (q (w 0x15a449d4127881a 0x8c096804283e7 0x166c20781fd014a 0x16f41b786890752) (w 0xc9c7a1402389f6 0x5419f4043864a 0x44408b8750802b 0x4b60108558814b))))))))) (q (q (q (q (q (q (q (q (w 0x2132158c4430bb9 0x1086423885516d6 0x109e48e814b11b5 0x24a221c28d0b45) (w 0x175447544559aee 0x296a2b0c3470696 0xcda2b7c96f0296 0x3aec05580450326)) (q (w 0x165e0108968808b 0x231c0eb804504be 0x15be247856e808b 0x4b42ab8a6f0dce) (w 0x11419a887f0042 0xf0c02b891f06b6 0xdec20683ab1df6 0xde449e88dd06da))) (q (q (w 0x100c3154045881e 0x100e10c85db0be2 0x33a448f856f06b5 0x1b9c20189431ef6) (w 0x4b42ab8a6f15fe 0xeac19a887f0042 0x23742ba836d081a 0x72a201c40f06f2)) (q (w 0x1fe43ce858b0b3e 0x100c46381d70042 0x103c1bc893d06ba 0x354c3b280448397) (w 0x103c1bc85750396 0x31fc545404591ba 0xdb402289470abe 0xb1c4a54045881e)))) (q (q (q (w 0x100e2ff86208397 0xeca2b7c6bd128d 0x120c2cf862d0826 0xcfc18a86ed0fb6) (w 0x40144bb897d0f0e 0x1fe412f826104ca 0x22ac49a8c850aae 0x15bc010833311ba)) (q (w 0x9a422e88608adf 0x23740cb88210322 0x15bc495858b8666 0x169e0108ff28adf) (w 0xb122d6c58b1256 0x9940418089131a 0x25a4091871d04c2 0x23bc4a182190aae))) (q (q (w 0x17160eb88dd126a 0x3f841e78d5515e5 0x3e042f380630476 0x24f42e285fd15da) (w 0xcd446383330aea 0x16b404983ef0042 0x1eca2e2c56f1296 0x318c39783ab14d2)) (q (w 0xfe41a185eb1042 0xb042bb825f132a 0x300421686270c4a 0x30842db8f0d19f6) (w 0x16b404983ef0b8a 0x252c010858b1256 0x13dc4a3442d8ade 0x1c84488442d885a))))) (q (q (q (q (w 0x247c216887f1fba 0x2a2c29b852d1256 0x8416c802111ba 0x162e77e88c68adf) (w 0x247a2d6c3150379 0x21fc098814b1c72 0x9ac2b745c5885a 0xa547d089d28adf)) (q (w 0x168c37380f1062a 0x8642ab895f159a 0x17322e3c14b0042 0x325422a89b70b1e) (w 0x250c2fe897513de 0x11420789110b8e 0x10f41f788ab11de 0x15bc4a383370586))) (q (q (w 0x116216887f11ba 0x1bc2e3cc5513a5 0x2374216887f008a 0x163c4f740458042) (w 0x10f47bd8b790aea 0x37a46f345d99df6 0x9740c0801d1bf6 0x1cbc10c89d50956)) (q (w 0x155c3738709200a 0x337443045e38042 0xd4c64a825f0d82 0x103c1d585db0be2) (w 0x2bfc2f1806f081a 0x17644a182190ab2 0x23bc21e8045123e 0x10b443f88ab126a)))) (q (q (q (w 0x15bc4a3802111ba 0x176603c85e2808b 0x3bf417e83150d5d 0x1afc4c6851502fa) (w 0x250a17ec0210aae 0x22ac49a88ef0bb2 0x208446e842d10fe 0x1e443f45d9808a)) (q (w 0x21fc2e282bf085a 0x20842ec8021085a 0x2bba15fc8dd008a 0x31fc21a8c11161a) (w 0x9a455f88610bfa 0x8446e842d10fe 0x20842ec82bf00de 0x1162b78947008a))) (q (q (w 0x4dc4308d5519b9 0x27b40c0825f123e 0x22c2ab86e712f2 0x251c010842d10fe) (w 0x22c2f142bf9202 0x11448082bf1286 0x22ac49a88ef0ade 0x11646e842d10fe)) (q (w 0x60215fc19f1041 0x15be03c8429185e 0x257a02fc3c700bd 0xfc09745c581ca) (w 0x378410289ee8bb3 0x2fe05f812e840b 0x15aa2f1c3c712ad 0x2d2c344456b820e)))))) (q (q (q (q (q (w 0x10022fbc6830cce 0x1e4257461d8116 0x3e44f88bc68c3f 0x150e2a1888e8c43) (w 0x1ce123807304f9 0x46a123ca931249 0x246a312cced19e6 0x84739406980d2)) (q (w 0x19667d289288c77 0x23d232dc99d0c75 0x9ac47f46658f3e 0x25c453e861c8cfb) (w 0x185472289288d17 0x2cc41e585768c2b 0x9dc0d046939c2e 0x2a634e80a88d33))) (q (q (w 0x6a234dc99102fd 0x1aa647b89270762 0x60a580010301 0x1b0616f86611dfd) (w 0x1a2234dc06f0d35 0x140a363c2e309fe 0x2e8c2488aa116c2 0xfaa248ceff1e1a)) (q (w 0xf7c20746d181da 0x12bc43a43df8822 0x300a36fc929129e 0x28620f5c1eb1f3e) (w 0x251a376c0790eaa 0xd5c57947158e96 0x1c8e26789cc8e33 0x1c9e1ad8ced0eed)))) (q (q (q (w 0x361f78ced0019 0x46a398c0911609 0x258239ec47308da 0x41c07f4755958a) (w 0x8e219802281ff 0x40a3abc6a31d91 0xd541ba41038d3a 0x9c634f827086eb)) (q (w 0x1fea3b0c17b0fed 0xd5c73847658d42 0x15f62bd857c8f07 0x1d52376c17b0dd9) (w 0x1a8c39c4755800a 0xa6e21e829a8d47 0x2eba352c6a51141 0x6bc10a467f8cfe))) (q (q (w 0x15be136856e842b 0xe023c7c69f16c9 0x841a043818d3e 0x40e33781028683) (w 0x284216fc2df0b55 0xde433f45ab8872 0x1a7e0858c0a8cff 0x14fa2b7c6a10add)) (q (w 0x25ac0c0453f8d3a 0x8b2350c07904d2 0x16fc2b9422d940a 0xc9c1928e568f37) (w 0x1e861f48b108f3f 0x1e8e014895718fd 0x15723d4c9bb1c45 0xe941bc80051f26))))) (q (q (q (q (w 0x10323d6ce1f1c2e 0x226a3d8c9571b32 0x23da3d9c05900ba 0x3f9432547b59fe2) (w 0x1f2e529863a8f8b 0xc86190877b0301 0x1dee41b80e51175 0x21bc47a814b1199)) (q (w 0x47e0a5811e8fa3 0x1bae3758f9d0301 0x1f4e23882a30c99 0x4123eac41b1fd5) (w 0x396c44047d984ea 0x1aec40247db90f2 0x21e4440882710fa 0x1aa448a46bb90ea))) (q (q (w 0xe5422446a990ea 0x189c316860707f2 0x1fc664289488893 0x6023fbcbfb1291) (w 0x3b3c43a47fb979a 0x240c7b68c3e9027 0x23fa41ac8fb11fe 0x3ada429c87d0116)) (q (w 0x404066488f8042 0x11cc151864a819b 0x224e13488149123 0x2fa23cc4790a39) (w 0xf1c1e584771b9a 0x179c12085ee817f 0x230407c88788483 0x123c4aa8a5e9143)))) (q (q (q (w 0x241e1e68cb49173 0x1b12485c41911b5 0x198405046c584be 0x45473240a18482) (w 0x2b5c78d8b3e9227 0x397c04f494f86da 0x13e24a8c4c7099e 0x209c438824b09aa)) (q (w 0x2d6c78d8a2492a7 0x255e1bc8c230912 0x130c25f8591171d 0x17322c8c10b05c6) (w 0xb8c78049598be2 0x3ae2d080ea92d7 0x21321eec98b07b9 0x3a0c46881391d46))) (q (q (w 0x260632e8b7c92eb 0x202a4c5c31910a1 0x3e452988b7184e 0xe124c6c5a51ce6) (w 0x67440a499589aa 0x26762978af69337 0x268e41185a11035 0x15524d4cf191175)) (q (w 0x2c844bc49ad9302 0x2b4c41b49af8042 0x241601089051242 0x209a4e7c021067d) (w 0x362a4edc88109aa 0x26cc512840f00ba 0x279e1b68d3493c7 0x1fde48187f71259))))))) (q (q (q (q (q (q (w 0x29724f8c31918b9 0x63c41149f3800e 0x3cc16549f590c6 0xf5c1ed85d481e7) (w 0xf5e1ac84028597 0x8a61ad8ad70451 0x123c325830d0d09 0x2b5c44d865f08ce)) (q (w 0x12fa186c3c7086a 0x32da1edc46309d2 0x15c41b98c2b0aba 0xf8451280288807) (w 0x2e24014489b8a52 0x2cdc65981e6941b 0x166c54d8a0d08da 0xd6c6bb83730b72))) (q (q (w 0x1a1244dc9551136 0x15a446b4a0d9e9a 0x2c544614a0f91b2 0x284e01085569423) (w 0x223e44784e10e3d 0x48a50cc42f1ae1 0x8419e41238042 0x286e37d821e867b)) (q (w 0x188250ec46d18f1 0x7ec744462180de 0x2bf20fdc03b16e2 0x197425086f31692) (w 0x179c4e185ee9447 0x37cc615835a8bcf 0x28b60c589ee9387 0x186a51ecec11749)))) (q (q (q (w 0x52c2544a458836 0x25e252dc453148f 0xfb44844a5d84d2 0x15fc2bc8917126a) (w 0x207c03c887c87db 0x297e59081049213 0xaf415c8db719e5 0x25540c24a6b97ea)) (q (w 0x29ac15484a10de6 0xf0469b42a9800e 0x6161f2818494d7 0x41c19882a905b9) (w 0x125c1ad42a985c6 0x4be0978e630d0a 0x41c0f583df19e6 0x77c0f2802d05c6))) (q (q (w 0xaa61548027006a 0x379c43e8dfb1709 0x236c4e48de9031e 0x21044768933114e) (w 0x414529897704d6 0x18ec2ab8a5f17ca 0x210224bc0130042 0x29b643e8427170a)) (q (w 0x9846f48e2b1709 0x24cc453887d04ca 0x157c16c884111da 0x27a539c55712ee) (w 0x125e19882a9092e 0x210253ac5b71b0d 0x29e643e892919ea 0x16f40c2852506b5))))) (q (q (q (q (w 0x19fc58f4a7d9b0e 0x7940028f8b1986 0x109c53c467f97fe 0x1a8a53cc87d0cb2) (w 0x9ac6c38a858b3e 0x16bc632840a950f 0x2a1c209837d03ca 0x3aa2545ca7d000a)) (q (w 0x7740bf87950432 0x2a2c037809104b2 0x38d439786dd1312 0x9ac543841314fe) (w 0xdf40f285af0662 0x29d453e867f0552 0x24a43bc88408f2b 0x27c01082a90f2a))) (q (q (w 0x29d453e867f0662 0x6160c28be88f2b 0x1e540c2843b14bd 0xdf40f280210b5e) (w 0x217a0c2ca7514fa 0x21f44848abf0a72 0x167c590873911b6 0x361c010843b16b6)) (q (w 0x104c53a8331066a 0x29e653c809e8f2b 0xaa453c826b0e71 0x167c01084130f2a) (w 0x19fc19883351b0e 0x28fa39cca7514fa 0x2104536845301ce 0x19644a3891d10fa)))) (q (q (q (w 0x61419a82a909ee 0x29f433f8331013e 0x25ac0d0467f94ea 0x3bc41ad8531092a) (w 0xcd439c867f1ae2 0x2ffc2de81850aee 0x4ba0c2c37d1b0e 0xd401381eb07be)) (q (w 0x61416e802d03be 0x9e17184ff020e 0x2dbc32188b11f29 0x1c1718f01004e) (w 0x6743ee4027830a 0x18ec2d28a5312ea 0x13ec6b0402d8042 0xd61f78bd9058e))) (q (q (w 0x2f4c1d585370841 0xd453980e10632 0x4c31d8a530f02 0x9c04f81850042) (w 0x3aa4016886a806b 0x2dea013c027006a 0xcd4013402d89da 0x9d422e4027805a)) (q (w 0xcc42918026805b 0xb747bf8e2e804f 0x2ec4015827b155a 0x1704582873100e6) (w 0x1c1ad822906e2 0x22b401382a90662 0x6145e983c70ae6 0xac56340358e32)))))) (q (q (q (q (q (w 0xd619a803480e7 0x140c1ac845500c1 0xcd41f782c71b5a 0x9c0c282a9006a) (w 0x13d404b81a6806b 0x2dec08b8ddf1c46 0x50201ac027006a 0x215a030c3ef098e)) (q (w 0x234c618845d18fe 0xcc4030861b086a 0x9c01080350826 0x2d1427887e6806b) (w 0x104c5e98b7b022e 0x8430d8035092e 0xd424b8b7b098e 0x25e08b8dde80c3))) (q (q (w 0x202440b412f8122 0x9c0308021025e 0x129a013c035092e 0x9ac3b2403595ae) (w 0x4be08b8b4480c3 0x6161e58d510bd5 0x77e06280c11639 0x173a0f5c35d0c41)) (q (w 0xea105c3a70416 0x138a114ce591cae 0xde46988e170c46 0xb761ef835a8553) (w 0x278c7e28c2b1ac1 0xd6601483790812 0xd6456b89551f79 0x1f1434243598052)))) (q (q (q (w 0xe9e231865f097e 0x3c1c1e089c5044d 0x118c5ed4227885e 0x2f6a210c35709ce) (w 0x29a41fd4497964a 0xde416e44e38f0e 0x13ee7a0885c85bb 0xe0a1b3c3670975)) (q (w 0x2b2449645038f02 0x23da298c8bd1072 0xeca1eec92707ba 0x1d46fd46219b3e) (w 0x38aa03ac17f02ee 0x17c7bd46439bd2 0x12ac57d81d08cff 0x154c74e41d18ab6))) (q (q (w 0x1d96216887e8e73 0x11646383310089 0x24f435b81d71e45 0x9841328ba30e8a) (w 0x1ae4209841504be 0x2f944a584d909be 0x3f4c3fc8feb04c6 0x24d447788ab0e72)) (q (w 0x84421874b128e 0x252c26380928e73 0x251c2a98e9d1fa6 0x11439c80210e96) (w 0x2e6c5418fd28e73 0x4123cace73140a 0x8440447c584ca 0x3782456c8211013))))) (q (q (q (q (w 0x24ac223812b04be 0x8438a88ad0e72 0x379c18f8be48e2b 0x67443081350d4e) (w 0x25e40c080dd01c6 0x2084373808b0252 0x24d4216887f14ba 0x842ab88ab11de)) (q (w 0x231e42187391256 0x252e255825103a1 0x17c44a580e50089 0x4144a3825f06a6) (w 0x231c480843b0e96 0x10b443f8a5d1042 0x24ac38a89430aae 0x41601088430e72))) (q (q (w 0xafe0828269057d 0xafc216c02112f1 0x41215fc0210aae 0x2d425447158332) (w 0x39cc3c081450b4a 0x1d1c232835a8953 0x28144e6892a88cb 0x1ce615f80211ce6)) (q (w 0x4141bd836d08c9 0x244426781ca88cb 0x24ac77d83bf08ca 0xafc207840d07de) (w 0xb3a0e5c4c7087a 0x1ce40e5891f15b2 0x5ec082840d0756 0x10f40108e730f02)))) (q (q (q (w 0x379a0e5c4f7128e 0x22ac18f83310b16 0x2374781893511de 0x6644308135177a) (w 0x155c4bc81051256 0x72c03781810956 0x847398a53057e 0x35418f806a820b)) (q (w 0x1a9c3a28ded0d86 0x7c20a81330d66 0x22c30e83fd0712 0x1ae09a80b104c2) (w 0x35612e85d30b19 0x24f406a81d70089 0x2bcc6aa8a311286 0x247c0358feb07e2))) (q (q (w 0x97c38a88610272 0x22c09489790302 0x1e7451781051202 0x155c36d8a530eb6) (w 0x22ac73987f90ab6 0x24ac010893511de 0x13dc4a3809b057e 0xeac61983fc808b)) (q (w 0x1b745a7406b8a3a 0x1ae03581310302 0x1163b280451159 0x1b4204dc4e10d49) (w 0x35540c540d589aa 0x4ce64b8e7e820b 0x2fec20c84a307fd 0x30d42db82088397)))))))) (q (q (q (q (q (q (w 0xe265df8a82857f 0x269a1dfc38f0af9 0x8d41c684d70566 0x25f419f87f30cea) (w 0xcfe802872f0ff2 0x38b21f8c1051bc1 0xbd428a446586de 0x12ae01085a517ca)) (q (w 0x196a2c5c3551115 0x114431e44d589aa 0x1eec35386f90512 0x18442fd854f0f72) (w 0x13400d823703ea 0x38dc12e89690716 0x156c4d585570e12 0xac41ec85591582))) (q (q (w 0x67440042898ad2 0x253c415438b84d2 0xd5c4a744519b4a 0x15661bc89e28aaf) (w 0x11422e9c52306b1 0x14bc2b180291366 0x11462758a290a46 0x61c413802108e9)) (q (w 0x14dc412883701b6 0x194444e44758a46 0x21141658233055e 0x292c2c385d50c7a) (w 0x26ac57d8aab0d02 0x1dfc3be864f0eb2 0x112c1c1856d1756 0x15a41d88475097e)))) (q (q (q (w 0xe644198cdb107e 0x20a46448d4f06ba 0x2d8441e80451062 0x13ac29188371452) (w 0x28a2119c52f08a2 0x148c11984eb19ae 0xb4412423388a2 0x21040cb81911002)) (q (w 0xb6199882f0466 0x127a157c63514f5 0xe0e4ab80290a3e 0x2102228c5371049) (w 0x1142119c2330abe 0x8ce41782330632 0x169400b87810dad 0x353c419810d1ce6))) (q (q (w 0x8441d8829008a 0x4e4514838709d6 0xb44138523106e 0x36821c3c537104a) (w 0x2cac198811918a6 0xe1c01484331b4a 0xb42758a290a46 0x2964510402d8466)) (q (w 0x16bc022407b80f6 0xe1e3d080448467 0xe9e67683a706b5 0x11203bc0770089) (w 0x16842984451951e 0x24b40f889251252 0x3b446244759502 0x1a740fb451f9082))))) (q (q (q (q (w 0x14c629187d683ef 0x92c016c0e50059 0x1bc20780d08ac7 0x16be1aa8e808adb) (w 0x112308c1390a91 0x18c42b2464d8c9a 0x21cc751874c8acb 0x1b0e68d85948d3b)) (q (w 0x112368ce310ded 0x32ac4ce46db9982 0x1be64fd80448def 0x36d2016c02d1d25) (w 0x2834022471599da 0x103c31184da8e73 0x66c01646238b26 0x1d2e4f980448e8f))) (q (q (w 0x4aa3a6c0f9001d 0x14cc29847659cce 0x236c4e482d88a63 0x30e411442d98042) (w 0x8417f477d986a 0x1dfe532804485ff 0x1123d0c8a51101 0xa74022446d88da)) (q (w 0x19863308044853b 0x112324c6490089 0x192c02246478c8e 0x15c62b880448c97) (w 0x15da3ddc9dd0089 0x190402245778c62 0x191632280448c83 0xd0a31fc63f0089)))) (q (q (q (w 0x18c423d43438042 0x197632e804488f7 0x19da331c6630089 0x8433c46778042) (w 0x19d601086748cf3 0x112231c4630089 0x11ac022446788ce 0x11ce239804488d7)) (q (w 0x1862238c4710089 0x8430b46198042 0xece01083b28c2f 0x11232fc65f0089) (w 0xa8402242a38546 0x12c601084b08543 0x15d23ebcb2f0089 0x8452845758c62))) (q (q (w 0x20a65bb80449043 0x268228ac0210a29 0x3034022482b8042 0x210e3188c889063) (w 0x112430cc2d0089 0x3284022487f9892 0x22764c280449117 0x1542452c0212009)) (q (w 0x843fc45518042 0x156e010855a8ff3 0x1122d1c0210b45 0x2c1c02248ab93b2) (w 0x169601085a4915b 0x112463cd750089 0x18c466b48dd993e 0x24064a6804491df)))))) (q (q (q (q (q (w 0x112433c8670089 0x340402249119ad2 0x24ae6b68044923f 0x1123fec0210ff9) (w 0x37c402249359b96 0x250e6d28044927b 0x38924a3cda90089 0x37cc022494b8c62)) (q (w 0x253e0108de8929b 0x1124abcae90089 0x8430d4969952a 0x25e670380448c37) (w 0x134a4c2ce050089 0x8413344d38c62 0x17b631885ec84cf 0x1124ceca630089))) (q (q (w 0x397402249a19cbe 0x27360108fea934f 0x39522a2c0210a89 0x2c4402249d98c62) (w 0x27ce652804493bb 0x1124fdce8b0089 0x26e40224a0d9a46 0x1c5e01087169373)) (q (w 0x112510cebf0089 0x3af40224a3f9d82 0x294666680449497 0x142a52cc0211571) (w 0x1bcc022450b8042 0x298e72080448de7 0x1123a9c7530089 0x2fe40224a6599a2)))) (q (q (q (w 0x29ce785804494db 0x120a53acf390089 0x8439044838042 0xbb601082ec8e43) (w 0x4a209ec0210279 0x843a441298042 0x29e60108acc8e93 0x1de23afc0210ebd)) (q (w 0x847af47798042 0x29fe6ed804494fb 0x26c23c6c0210f19 0x2e6402249b18c62) (w 0x2a1e7bf80449503 0x1fd23f9c0210fe5 0x3e9c02247f58042 0x28ee51d80449517))) (q (q (w 0x26da546cbcb0089 0x844af49b78c62 0x25ee010897a92bf 0x2c7a3e3c6310f8d) (w 0x18c471d4a8f8c62 0x1b9631886e49527 0x11200cc0210031 0x31c02246558caa)) (q (w 0xa60148044818f 0x11254acdeb0089 0x127c0224a999e6e 0x1e3e3c78044893f) (w 0x482550c021182d 0x845cd41218042 0x2ae60108c9a956b 0x11255dc6311a5d))))) (q (q (q (q (w 0x843c94abf9ec6 0x22c645880448f27 0x11253dca7b0089 0x843ff49bd937a) (w 0x128625080448fff 0x110a382c0210e09 0x8415344438042 0x171601085c4854f)) (q (w 0x11200ac0210029 0x8427c45b38b66 0x436010810c89f3 0xac2563c0211669) (w 0x8410142b18042 0x8ae010822a8407 0x112391c0210e45 0x18c46c446c18d82))) (q (q (w 0xcae010832a9593 0x1a4a39ec73d0089 0x8435046938c62 0x1e8e3d180448d43) (w 0x11e2566cd6b0089 0x843fd44798c62 0x2636010898c8ff7 0x112025c0210095)) (q (w 0x26b402245558aaa 0x1f6601087d8935b 0x3aa4a9c02112a5 0x8463740eb8042) (w 0x1f6e01087da95a7 0x1122e3c0210b8d 0x254402249819302 0x241e483804492a3)))) (q (w 0x112186c30d0089 0x224402247d38fa6 0x27c601089f09123 0x112050c0a10089) (w 0x226c022435986b2 0x1f1601087c49137 0x201c4030089 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287045049480110094),(1,14794586003383372562438),(4,98967590600839),(6,1121528812796502220),(7,2080555022),(8,657604719695413264),(10,435608955238972847604703758254281460989962),(12,9150620989089882620001),(16,129),(17,1121523315909451977),(19,136903090692231),(20,119861197521010),(22,1013393482733314071),(23,14362787926),(26,614091105900292572029103235270),(28,8486484177386846404808),(29,1121528813870399654),(30,1035947225669755014),(33,1080967826968477808),(34,1982578),(35,963873136809541655),(37,1117024662808887393),(41,166037463367722),(42,1058472916629209118),(47,1058470171944542347),(48,508963939007791184),(51,1121528809910419486),(52,916146359274931756155043266610),(53,542281210535329704456755601422),(54,9596821526),(57,114363102060679),(58,963203791195364248658964037649),(59,1121525514999611506),(61,827030392408698227366784393233),(70,1040449725315334286),(73,136905372663886),(75,968387731620216967),(77,66528037576729),(78,1049465171377447046),(79,14362820694),(80,9187537018878160076914),(81,129207784546474),(82,8855405529915917942896),(84,66528238903384),(87,465522895143708307142464802077541291606022),(93,916177787583101432530488442964),(94,116560246309013),(95,319901318402528953920729856787854046470280),(99,124255217016946),(101,1089987120515678387),(102,64987511238522682488291475),(103,972895730301067431),(104,113260302041103),(105,134156593750204),(106,12618117929805699014681),(108,16175014064),(112,9187559539076864024783),(117,299615645461887276137289482254),(121,11437373171306787553299),(127,824242854582894622),(129,1035928528602734689),(130,1085496716839846064),(134,50029859676174),(143,104576031409769848825667615),(144,6107578394),(145,56628540162062),(146,117269494288329120636485649),(147,119310971953294),(148,5301854230),(149,48),(150,416),(151,968389382498607239),(153,132506990379184),(158,56628540211214),(160,1121528812863414350),(166,9187564045975429062872),(167,114363102503110),(168,8634058098081557733406),(170,1022419930287661190),(174,8855279415932480438384),(176,177),(182,60),(184,123155906232350),(185,9150670557278186832060),(186,18777373921608059924081185396179214370),(187,157232243359766),(191,157232243326990),(192,157232243359758),(193,1540279456911474758),(194,1062978718636040331),(196,189),(197,1085496716839944380),(212,2951834876848101343246),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(229,100949475338879192359165966),(232,515045622976736181873918861334),(238,91282533294887394091450382),(239,1058466322848080019),(243,100066833784966),(244,126456253825191),(245,7342448203917374709791),(248,1035951071812124711),(249,8855473046524315656291),(251,1585333595798175824),(252,29922832695026112912244742),(253,9187564045975429071030),(256,10552357352159087607822),(257,486447589735653418),(258,132506923434153),(259,1085497268072358096),(260,8560329705974331482318),(261,136355549880457),(264,73450914551752541345202310),(266,2271899778879121177442568313651206),(267,896339318646771018263444283420),(271,10994736881380184383498),(273,1058466322915647630),(275,8892389103253648261258),(276,9187564043223227007144),(277,247617327665806401165731291165),(278,1932106369059192911),(281,1058472919313989746),(284,7600896314770914394139),(286,1085496717980704954),(287,289712427268387664956875931682),(288,1058470170803470504),(290,1441275038544396384),(291,8634112177563386011744),(292,1121528813870096557),(293,963870386419859479),(294,977397681265098894),(305,794672),(307,517972787932479526),(312,175929980952593),(318,16107577488),(319,9187564036628304756881),(321,136355549806688),(324,174243681727007498558889462503939061891106),(325,2434136767347830231678982132613144),(329,11289668611578937106450),(330,11289920813158069854226),(331,1085494517682217105),(332,1085484072322023622),(333,1085497266461548689),(334,102816485367922),(335,1121528813870317737),(336,100617327632498),(337,102816350888050),(338,1932092074401251350),(339,34458555273569442103345186),(340,72846304045475188767637681),(343,1121529913382019288),(344,58830449360938),(346,8855274911783164182555),(349,157232243359761),(351,75264524642109967228846253),(355,9187564034978701623374),(357,1630361895557537869),(359,190221619118106),(364,1080966175620202544),(365,9150404799260976144438),(366,8523364152535823220878),(367,9187559539074045223080),(373,136351858475160),(374,2621457),(381,123314123386405015691821122),(382,136123914096138964260731154650329780404230),(383,5301854234),(384,11585037213481465954335),(387,8264843959344266731547),(390,75264524660120517112094834),(398,960671695881713977011655163933),(400,409872648148041742),(401,247606446115881701997610811420),(405,63779392602162),(406,491568),(407,75264635318065312367788238),(412,75264229273503114548084790),(413,75264635367604908268863694),(414,335),(415,174244678546574956252896109736903309590562),(416,21475328048),(417,2621488),(425,1085497266461343889),(428,1085494518420791410),(431,113648177664763679797346358),(433,1085494517749383337),(435,75264635322574959376261330),(436,2068998919981883390543564107759622),(437,12027736550504451858438),(442,118210990121095),(443,8892398125847945208020),(448,1085497266528002164),(449,73450766950779454020485259),(450,1855615551587426392),(451,136902956515442),(452,136129065463146919049809389030130734678022),(453,1013396238022090776),(457,64685132227683028016971790),(462,1058466323519627465),(465,131952066560054),(466,127008760782983),(467,9187573041627999568058),(471,4169401058206027399182),(473,23623114832),(476,12175256455500821782538),(477,132505849536688),(478,12175328519691929477130),(479,277330306866190676790396420130),(482,1085496717511073962),(488,8634062630277010899082),(491,9187564045424532250829),(493,1094492921246458006),(494,70730425516612727025131546),(495,113813212414094),(501,1540279456911376406),(502,1666464917665529957),(504,132506923270320),(507,72846304000435343800713398),(508,132505379938449),(509,1504246261309063238),(510,1504246261309063182),(511,1504246261309030414),(512,1504245711217672206),(513,8671010164368401842290),(526,1540278906820018198),(528,9187573049875075080398),(529,12322934001327489499150),(531,8855419042361449373723),(533,9187523502580377649304),(534,3547184),(536,75264155635160452833616006),(544,1121528264315601077),(545,517946396431958042),(548,72846340929954487597588656),(550,1396146124343132175),(551,14363025563),(552,1017933926738837618),(554,1121528814138654798),(555,12618090908207934595091),(557,1414189110893436978),(558,3959816221),(559,12470512453668838203410),(561,118211795902578),(562,1085494517682487497),(563,120410819158130),(565,117112149532786),(566,120410953375858),(568,118211661160562),(569,120410684416114),(570,614090803521236674389132181591),(572,8080637785666051260531),(573,981901281160478835),(576,112443752355270242096021554),(577,13873626949019069382708),(578,1657386792527921249),(582,65289853522526062416937096),(584,75264524642103368145567896),(585,75264524637605818181296335),(587,8486475169637500330190),(589,1540279456911474710),(591,69823546729544850863652978),(592,1121508469750571122),(594,837768498281513018),(595,614091105900292572028834799814),(596,576510785048797203),(597,32439284260886),(598,120410416431246),(599,216193674915266574),(600,26390359621646),(603,129207314800782),(608,8523382166934332252302),(613,616566986015657720641381187614),(617,136355884990579),(618,544983388365463574),(621,1117024664621293736),(625,1589814654229102662),(629,15101272279),(635,113),(636,463919145969901590),(637,856725235101792191927217176635),(641,235851351736394),(642,74961665925842512922214550),(644,15839207605),(645,58827899101234),(647,247725469376626702),(648,53332220018736),(649,1288061931101593622),(650,3691397142),(655,8855256894083166822423),(656,123709756743895),(664,1053969321498902735),(666,1639371844329545772),(671,2454456318477612327340725481234461),(672,12322888965331752706065),(673,510075427069897516046136631318),(674,436893146400636950),(675,2312442301262406305528384630046738),(676,247718872306892822),(677,75264524583556574600618160),(678,1288077327485624345),(679,33853944681719847509622818),(680,8121122904),(682,1121495274805854322),(683,1085485721589457035),(684,1040450275608494287),(685,424),(686,972895730300936330),(687,925756),(688,199027308986435),(689,68008792679818029053501463),(690,1117022462577901683),(693,824242854582894678),(694,936857584748593167),(695,4169450602746509213713),(696,129208120270962),(697,15705358563),(698,15436898419),(699,15705333875),(702,277330306866150144393750085666),(709,1117025214175772877),(712,75264229494199290384801945),(715,3221569574),(721,32438948806682),(722,2080587798),(723,1777761),(725,72846451650959024357851345),(726,122105197404644304371384354),(727,132504910004400),(728,13282160193960348811304),(729,1058473471284396146),(730,891425031574052344718489354278),(738,409860005374976025),(739,50031738740750),(742,9150670557827942711496),(745,1094507216106168535),(748,65289410679054060817121415),(753,1058466322848489614),(755,581900130225998084409697632270),(758,1117021912754921587),(761,119861130453138),(763,1121523864255914168),(764,129207784399021),(765,1639371844329504812),(773,188030850195478),(774,1085497268071800977),(776,3357555140287445311510),(778,1080987069696835665),(779,1657386792527921200),(780,1657386792527724592),(781,6510280784),(782,1504245711217672223),(783,216193674915266577),(784,4722875446808652939312),(785,614088083290492036487918715022),(786,75263639076759851607670918),(788,8670956116774760267930),(794,136904835916001),(797,428),(799,134705409843314),(800,134705409581170),(801,435582699335138178170718003973585249722374),(802,124808731189362),(803,134155586912370),(804,134155586650226),(805,134154512908402),(806,124258908258418),(810,8080642278820318175346),(812,8855446079355061403737),(813,48384350666774),(814,16712114290),(815,136905641074802),(816,136905640812658),(817,16443416690),(818,6937153602761000305435512970862614),(822,132506655138007),(825,13872496542763753201752),(826,206716307144808),(827,206716307144792),(828,206716307046488),(830,131955220398129),(831,1058470171944542394),(835,9187577554574280941721),(837,355825057190371350),(841,69823399115032921807872115),(843,9150566928848098377817),(844,8892127875780408737944),(845,194073399123990),(846,856725237389638850569405161502),(847,9187559539076192723097),(848,32987429421073),(849,62129386946608),(850,66528037576792),(851,14351864145614343323654),(852,4746638510286148668743993016926222),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,614090803521236661194993041438),(862,991345),(863,3547451),(864,9187564043223428407410),(865,1044962122311057585),(866,797190466264588317),(867,1121523865665069209),(868,4722636731286102032410),(869,3186967),(871,1085495068646301872),(872,594280738954618910552880185402),(873,3514649),(874,3547417),(875,7017998479299016757760075512365062),(876,1040455771153162409),(877,8707921675711564857458),(878,3383583),(879,594278924532700649603031285774),(882,71032472508611135775236211),(883,3547423),(884,74961665921321318558793817),(885,10552519497145680912398),(886,74961296707196870690332687),(887,1085497268072161446),(888,3187015),(889,136903694680178),(890,708163969013848120577982390350),(891,1117025214511456425),(892,136903291977842),(894,3318091),(895,492747478663925329136632426847865212829730),(896,5050894460773731803735194545209366),(898,303),(900,3547439),(901,9150666047630171045977),(904,487304290122605574901487157182466651111458),(905,3383607),(906,1121514518406955189),(907,32989308665882),(908,1794261),(910,3547447),(911,23623114840),(912,436899197472956447),(913,193522167455831),(914,436899196936085535),(915,9187446939189165613191),(916,13208332681419566997559),(917,247606446115877198397983440924),(918,80273610948675),(920,1085481323139833991),(924,75264635300050911911919730),(925,14942313105852063088706),(926,66196473861552366888730738),(927,80273610948709),(928,711649014735487006),(929,1035908187906162790),(930,15052993570294320398402),(931,1013396231512383511),(932,53332421484570),(933,8486470661086043594866),(934,47832447049742),(936,1080944184179867760),(937,1058472918307479666),(938,936862535235387531),(939,21475762236),(940,3481935),(941,3514703),(943,2080555025),(944,10552519508142810456086),(946,131951999713310),(947,53330273763357),(948,1053922586415644778),(949,3383639),(950,1117015867252736089),(951,3449175),(952,1747458235386396716),(953,3514711),(955,972895730502393991),(956,6510272537),(957,8043600154838469697559),(958,75264598474125007254061224),(959,1062978720179241074),(960,3514715),(961,126458267345102),(962,1288077325875011610),(966,517946946456313882),(967,127243907139973097386860582),(969,247724370334834713),(970,123315156417588339818381337),(971,86446239810705911780081742),(972,1040450825364299978),(973,1121524965713928361),(974,3449191),(975,124807254859944),(976,9150296712870456139806),(977,8043748801118460821618),(979,132506923630768),(980,968390482009923719),(982,8523413693781327339702),(983,2973999),(984,1067469673812541582),(985,986403230782185611),(986,86446461225688986939031611),(987,7583612942),(989,842271545871089778),(992,74962256262186366174625850),(994,41),(995,981902925864427635),(996,932325396946477086),(997,287),(998,98416425255046),(999,1589833896957722674),(1000,8043708259925788049435),(1001,1017931725836279922),(1002,70375254384657),(1003,986406529451376754),(1004,925713),(1005,113648177664750485859344414),(1006,10552519497144875606038),(1008,571996610502389208820623958154),(1010,3088737),(1011,14161633480),(1013,3209999211443402301469),(1014,355814609682423830),(1015,98968060395688),(1016,136355548889136),(1017,8121024600),(1018,7600896314770914009110),(1019,9150666047629634240600),(1020,420),(1021,3579064711049407315982),(1022,4243215057748501389391),(1023,21475319837),(1028,17),(1033,1008919576832638991),(1040,3579064714900986707990),(1044,124259512524914),(1045,3579064711049407315990),(1048,1121511768218574962),(1050,74962256289203563610775630),(1057,8043753311868605218931),(1065,1080977170870697999),(1072,9187564043225643262066),(1075,9003029041347177382002),(1087,9187564043226247241842),(1090,819735405792378934),(1092,837749804301860922),(1093,124259244089458),(1095,8120967193),(1096,1098998718152204402),(1097,119856431841329),(1099,981864992377716826),(1101,8892371094353368219762),(1102,1058473471284658290),(1104,8486322015906839584791),(1106,413),(1108,1414162721943052317),(1109,15168348274),(1110,124259109585010),(1112,136904365981810),(1116,132506722181320),(1123,9187564045425673175154),(1127,8265105217604838694970),(1134,1062978720179503218),(1143,8523377665534265466995),(1152,986407080079966322),(1154,113648177610738079072419930),(1155,8670956121169920614514),(1156,1080950781652107279),(1157,8855274878243026100282),(1160,972895729294139506),(1161,968374535332282392),(1167,1121515066753458290),(1173,986399381619105906),(1178,74962256311735308865028210),(1182,124259378307186),(1185,7969961827575354515570),(1187,8080646800015688802418),(1189,9187460451637516640371),(1190,1058472920589443186),(1191,21475319861),(1192,66195551420748845068066905),(1193,529893348768790964247219265566),(1194,1777873),(1195,68312389450507019835555954),(1196,9150670554527931367533),(1197,3383655),(1198,2629919),(1199,50031738740758),(1200,7674777888648294695046),(1201,1044962121573064870),(1202,9150621011627119288416),(1203,9150621011629736509529),(1204,1017933926738862194),(1205,1121530462734835865),(1206,9150666047626010296409),(1207,1288079525166702614),(1208,157235464626198),(1209,770202407363797126),(1210,8043618172539943247899),(1211,3547457),(1212,1121520564580032626),(1213,66196141802114400809312278),(1214,3449209),(1215,3088705),(1216,136903694557298),(1217,8264979067335235330075),(1218,559615093345517799776568885302),(1219,119311441690777),(1220,3383599),(1221,927827290380279867),(1222,7600878292671192621082),(1223,1585320401054597151),(1224,2892063),(1225,7584096335),(1226,15201202598604196995097),(1227,8120967248),(1228,16712081633),(1229,1013429773462618128),(1230,136904365719666),(1231,3088695),(1232,986407080079450226),(1233,9150620967646654177296),(1234,8855148803293056737310),(1235,1099002568590942322),(1236,8043618185727237677083),(1237,3481959),(1238,1121515066552057970),(1239,29060104336),(1240,74962256293718162583183475),(1241,972895730972352647),(1242,986402131404865678),(1243,9150670557277918281843),(1244,8338874179505261527154),(1245,116562259992721),(1246,136905372737650),(1247,954876934080757899),(1248,1360143716006101034),(1249,1094503917571219660),(1250,1085496716772851885),(1251,3357573160184251146254),(1252,1080949679992578107),(1253,114363101405199),(1254,794704),(1255,2621500),(1256,132502963167313),(1257,1288079525166702606),(1258,1360145915297792014),(1259,9150593984536695742522),(1260,1117025211356913779),(1261,9150296712869919252510),(1262,136905036890226),(1263,8043712770668483002454),(1264,118211527385238),(1265,8523368657784785199302),(1266,10551974489564368805902),(1267,8670938105125499658439),(1268,16375980203),(1269,8634058125027579117706),(1270,1288079526509109279),(1271,132506923630800),(1272,19260727325),(1273,124256962101362),(1274,1116980126815584272),(1275,7969961830324536705174),(1276,1121523864993988761),(1277,136904768422002),(1278,132506923581642),(1279,1121529912375025817),(1280,1121530463808848073),(1281,900823841806647468),(1282,3514721),(1283,2892097),(1284,1085497268072161425),(1285,1639371844329496620),(1286,1121511768487010418),(1287,8634112156672665083962),(1288,8634112154473641828406),(1289,432),(1290,11438062316066542846002),(1291,190229135450194),(1292,1085496716705767622),(1293,14905446625006609326090),(1294,1094495120403849351),(1295,1008886590141939808),(1296,1049459124130234482),(1297,1121529912240996536),(1298,1040449725382910154),(1299,123709756678351),(1300,1843400),(1301,75264155635160452967776390),(1302,1085496718383448252),(1303,3481903),(1304,1085494517279621265),(1305,7896134288640320413774),(1306,8597218685024632193230),(1307,238051180077078),(1308,3579060193707025547295),(1309,1017933924591100018),(1310,73450508669340274164088976),(1311,986406529921523826),(1312,3579060201952221806617),(1313,3088727),(1314,576514084523597841),(1315,12765556771658043711519),(1316,708176662587380121594640662619),(1317,986406526230118514),(1318,986406530122899655),(1319,9150593984536427307062),(1320,124257364779122),(1321,3514655),(1322,14315123807345938333762),(1323,8486470663288824971398),(1324,409871001766641678),(1325,104576326557677776622018591),(1326,29059186705),(1327,16107307136),(1328,1288108114348269599),(1329,8707921675709417136242),(1330,124257096343666),(1331,247607957051781775102520213519),(1332,3383631),(1333,8670987641972487307402),(1334,1121520564311597170),(1335,3416411),(1336,9187460452737296728210),(1337,8338910223695174844530),(1338,1121525515335155826),(1339,1121528813467664568),(1340,32989308600346),(1341,136904768684146),(1342,113648177709826069249294394),(1343,1058472919582482546),(1344,1099007517198532722),(1345,123314123386405014953541657),(1346,128100688592944),(1347,616562452138032819956683571314),(1348,1035930179346415677),(1349,8080642265625910141042),(1350,118211795632242),(1351,8043748803866770071667),(1352,1121528813870391501),(1353,569518312461471699435135221875),(1354,68312278770055771986509938),(1355,1035927979517337616),(1356,1121525511442636914),(1357,132505111175335),(1358,9150670557827942449320),(1359,8486340030308973068315),(1360,436892599530545169),(1361,3481969),(1362,129206173802669),(1363,1040445877024571527),(1364,75264524642109967430238414),(1365,3449203),(1366,101716705247376),(1367,1035947773277192231),(1368,411077715929231053555777610326019267510278),(1369,113812742193233),(1370,193520556695629),(1371,1040450275608436886),(1372,63228026216474),(1373,579422134970316159343226077299),(1374,264949393987766173110248816646),(1375,8043744285425212391538),(1376,3416435),(1377,1360145915297710094),(1378,936862535235281035),(1379,4464634540572782411798),(1380,981904029939548275),(1381,128107534688406),(1382,1121520566325100658),(1383,1117021362931564587),(1384,8634058129426230091926),(1385,58827831918618),(1386,170431214968854),(1387,132505379938511),(1389,11585073225236054728730),(1390,129207784136843),(1391,1058466322848465038),(1392,129207784038539),(1393,176475307655190),(1395,13577348635934461796369),(1398,132506923581610),(1400,13651108582383788974135),(1401,1794248),(1402,1040455772025569414),(1404,968387732626915470),(1405,3481963),(1406,9187577550176100221080),(1407,3416427),(1409,127008694198471),(1410,1085481323139809415),(1412,72846488553444473883279498),(1413,65289927034731647728173070),(1414,1085497268072218825),(1415,123159999938588),(1420,65289927304997658451706002),(1421,1612416766616289350),(1422,1058466323049865370),(1424,16107307057),(1425,1121528812259319953),(1429,1013428127551529110),(1430,14161641672),(1432,1040449725315760270),(1433,114363102093451),(1435,118211594215559),(1437,118211594559638),(1438,15101288648),(1439,1085485721589465289),(1440,118211594494102),(1441,123709622509772),(1442,968389382498336903),(1443,118211594518678),(1444,136904298930380),(1450,8671010166567827783815),(1451,9187577558973267247304),(1453,123709286916303),(1454,233649442471950),(1460,927841589400092687),(1461,1558295503815794719),(1462,1085494518957547689),(1464,1121528814205984944),(1465,1094495120471548054),(1466,2914918868503522131982),(1468,1058466322915647686),(1469,972895730905047175),(1470,136905573990569),(1471,8892339564757392293904),(1472,819734300642762767),(1473,120410617782426),(1474,1288077324264357913),(1476,70730683825120790760251596),(1478,1504246261309030431),(1480,65289927304997659861041304),(1481,1085482420772519966),(1482,1693419987324903511),(1483,127007620407462),(1486,7505387856700126030729720984199195),(1488,986403780672577695),(1489,1121528813870252208),(1495,1040449725517127830),(1497,8855486620552029077654),(1498,129207784661197),(1499,129207784562893),(1500,1085494518957400233),(1501,1585333595798102089),(1502,1288061931101593614),(1504,972895731106373811),(1505,1117005967486885966),(1507,1288077325875011598),(1508,963857191877664907),(1511,8301746486032659988614),(1513,114363102478471),(1514,103915124400186),(1515,1121530462130856089),(1518,8523382168583599734931),(1519,193521630584911),(1520,8486466158589753508040),(1521,62129655521359),(1523,21475827729),(1524,8634058125577939419334),(1525,98967590625448),(1526,13208413754460270772294),(1528,1121523315976634537),(1529,1630362445917470779),(1530,136903694655641),(1531,1121523315976364201),(1533,62128917250127),(1535,1040455772629557383),(1536,1121530463808970968),(1538,129758143275051),(1539,972895727079022663),(1543,616561847416868611005405929655),(1545,7302553858654636807934968194465862),(1546,9150670554527864299720),(1548,1058466323049701515),(1549,1396163716932059167),(1551,136905036882101),(1552,1121528813870317781),(1553,1040450275608510671),(1554,1121528814205984976),(1556,27649843248),(1562,1121528813870252205),(1563,1121528812863619241),(1565,66526963753040),(1567,66528037625944),(1568,1085497266528002136),(1569,12507189738243388162054),(1573,1121528813870252237),(1575,1080983763846643791),(1579,794712),(1587,1121528812326559913),(1590,123159933690012),(1592,1121530462130856087),(1593,8892168412026620747834),(1596,118211594018951),(1598,901329760518984575619112189995),(1599,1638557),(1600,129206509478058),(1601,1292580925502439455),(1602,991280),(1603,1058466323519627468),(1605,1085494518957547718),(1606,1085494518957662409),(1608,1121523315976626377),(1610,132506990485703),(1612,9187564043226247192749),(1614,549957784193497929607120731413282958934050),(1617,1044962121573015718),(1619,127558852591715),(1620,1085496717980950733),(1622,12765664862997775466522),(1623,6863017555619065610390),(1624,136903694917801),(1625,8892371093253520957623),(1627,127008761258150),(1628,1085462078800461854),(1629,1292583126337929242),(1631,1062978719844090062),(1633,1040450275608019079),(1634,1085496717242679497),(1635,1080987615895617552),(1636,132506923507913),(1639,119860593516682),(1646,14698479773),(1647,1040450275608092807),(1649,1044962122311057576),(1650,1121523315238314134),(1651,1121523866068074712),(1652,1085496717980852429),(1653,1058470171474780360),(1654,136903762043084),(1655,1121523315976560841),(1656,8560329705974532849870),(1657,136903761952921),(1659,827016490425324027076103684110),(1662,136904768413877),(1665,1121528812863414441),(1666,1121523315305275561),(1668,1121528814138753193),(1669,1085496717980942542),(1670,97318256050320),(1675,132502963200081),(1676,14942159955973921456143),(1678,8892393620597372199057),(1682,136903896277207),(1685,950361788171845811),(1688,1044962122311327951),(1689,8486479672687237652682),(1690,1058462474557808840),(1691,1058470170803519626),(1692,1085466478256726161),(1693,8855364996965891448886),(1694,1121528264047395029),(1695,9187559539076260004040),(1697,136905641001160),(1698,127008291545287),(1699,9187523510829668040857),(1700,136904835915995),(1705,1058470171206344843),(1706,132506923376816),(1707,8855419025868774957083),(1709,1080950232500273168),(1710,13208413748962376736809),(1712,14564286664),(1713,127006881923177),(1715,109412029908202684592807978),(1719,9187564043225576104141),(1720,1058460275534569670),(1723,132506923507916),(1727,1008925627905581208),(1730,13355924648406880313355),(1731,1044962121035997319),(1735,9150666051479267909830),(1736,1121523315305160857),(1737,1414162721406165018),(1741,1121530463137489065),(1744,936862535436583047),(1745,12618090910408166268950),(1747,6715299469140554866704),(1749,16711950553),(1750,1085487371528036553),(1754,136903694680245),(1757,136905574121681),(1758,133606502006965),(1759,238047958712342),(1761,15101206735),(1762,132505849700559),(1766,116009685147786),(1768,1013428126947156118),(1774,1040450824424702118),(1775,968387729405624455),(1776,132506923434160),(1777,8043600130098720235574),(1778,123615100291544634567647238),(1779,1747451634491203618),(1782,1819509228529131554),(1783,819754099772031030),(1786,981904030141407378),(1787,8670924592677014536362),(1788,262466865186225991416331493382),(1789,117570471193471488694116358),(1790,986406529988247702),(1791,28723388447),(1792,7637771781922016583734),(1797,62871780391747587306209334),(1800,1040451924674601159),(1801,255045873673483131460744527882),(1803,1040455773166624934),(1804,1040449725651321031),(1807,8523413693780991590534),(1808,1058470171944542378),(1809,968388282986668167),(1811,9003020034147788226716),(1817,111829918476942290041921591),(1818,2621553),(1819,13208386729564038815782),(1820,1058466322848104590),(1822,1040450275608486038),(1823,1062978719843827884),(1827,981871590654828571),(1828,8671005666816961405067),(1829,986406526230118547),(1830,1396179110363324454),(1831,986402128183541899),(1832,13355924648408021327914),(1835,124806650757288),(1836,98967590600871),(1840,1012654900665982928595003260938),(1843,1080950781651591198),(1844,1396179110363324438),(1850,810742502202212376),(1851,1053941280395296874),(1854,1035941176207327271),(1860,9187564043226314096808),(1862,8486484121854260568154),(1863,8265123242997524987979),(1866,1053944579600334891),(1871,1008905284121591904),(1874,1843405),(1876,7896044219949998620695),(1877,963870386016215063),(1878,8486186851288941322263),(1879,1035926881885814886),(1882,1117019163639873575),(1884,481935191867383825),(1889,12322888959833657655327),(1890,1396163716931960863),(1911,114363102445583),(1912,1040445877024596103),(1913,1914089222441812010),(1914,113813010571345),(1915,1058470170803527819),(1916,1058466322915647623),(1918,117570471175457090184601610),(1921,6510051359),(1922,8486213926214093299735),(1923,1085496716705767594),(1924,11142108172536653242382),(1926,1121528813870317752),(1927,8043744286519219970071),(1930,1085496718316142761),(1935,100065222246449),(1939,1693419988130340967),(1940,12987588814959610028086),(1944,118477903405421912725274630),(1945,1396179110094872614),(1950,13208332681419566997542),(1951,1121530463137374361),(1953,1080962878159519856),(1954,111829881506892948957519927),(1959,122407096840672632358789126),(1961,12765628834200420605963),(1962,98967926169768),(1963,856725236208822013031818412063),(1964,13208386729564038815799),(1968,1080990366620844071),(1970,1080992565912535083),(1971,927843788423381007),(1972,1085496712611577990),(1975,1080990366620327975),(1976,9150422813660022513722),(1977,136903694672053),(1981,8670987648569691291786),(1984,1085496717980680364),(1985,136354139668508),(1986,74962256293718162583183510),(1988,9150593986187239162008),(1989,1022435325195247754),(1990,86447051521488347440865294),(1993,8523373161384681005198),(1995,70125667485965818562920584),(1996,596757829619378413292138127536),(1997,977397681265098767),(2002,8855401009271242760281),(2005,8560329700476840362167),(2006,166033839439910),(2007,8855364984325265956945),(2009,1116979029519302672),(2011,92487031332919954129707026),(2012,120410953367702),(2013,203417369329699),(2015,129758144315435),(2016,1013396787307986972),(2017,9150670554528199868616),(2020,7600743172038122463310),(2023,1008893738242277392),(2026,837756952401887248),(2035,927827844632526872),(2039,8855419053355559501905),(2040,86446461225662594499076155),(2042,576519580202524698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fd2511ca230089 0x270c0224ad98042 0xf7601083dc9387 0x188252fc02114bd) (w 0x843ea46218042 0xfb631883ec8fab 0x1123cac0210f29 0xf6c0224ae596e6)) (q (w 0x179e01085e687b7 0x11252ec02114b9 0x843214a3d947a 0x32e31880ca8c87) (w 0x112318c0211489 0x840e844218842 0x287650e804483a3 0x12a2035c02100d5))) (q (q (w 0x8436444a98042 0xcfe010833e8d93 0xa22108c2110089 0x174c02240218042) (w 0xe0e1c180448513 0x112157c2af0089 0x36f402243a7874e 0x1df63be80448ba7)) (q (w 0x236a022c9ff0089 0x16444fc49c99392 0xb8c34f84f50b23 0x291618c816c93ff) (w 0x28ae00580071455 0x1452574ca6f0259 0x80c45b4aeb851a 0x156c2b48ef295df)))) (q (q (q (w 0x2c0647d88fd15ef 0x2bec1018e8d0bad 0x133c4904b078ab6 0x80c4684b11922a) (w 0x25dc4e74203919a 0x2bbe57788c29627 0x2c5646c826711ad 0x21f443a89a50c31)) (q (w 0x116c159832a962f 0xcae50986bf050e 0x2aca16fc1c705bd 0x10940ba445b80de) (w 0x109662b88d282eb 0x2b4a559caeb1189 0x169c45e4b1f851a 0x3e22593c4eb164b))) (q (q (w 0x2fec4624b2986aa 0x22f427e8a28965f 0x1dcc6d180470b4e 0xbc26388bb0c76) (w 0x1ffc4594047964e 0x212c452872f008e 0x11e2d388bd0a46 0x11a27ec1310b49)) (q (w 0x1dbc3fc40478a6e 0x32b259acda3164f 0xa043254b39809a 0x36c71e824a9697) (w 0x277412183ba969b 0x229439742438c12 0x2d3e2678c568777 0x34725a8c9ab0ab5))))) (q (q (q (q (w 0x5845b84b53888a 0x2d4e2e08b5296b3 0x322a5afc60918fe 0x2d442c44b61992a) (w 0x237c467842496c7 0x214452288cc96cb 0x5b4189813296cf 0x1c425b7c60902c2)) (q (w 0x25fc4e7471184ca 0x1e1c1d9497f8cea 0x2dde09c82fe96e7 0x22cc45d85c710d1) (w 0x2e2e0848a1e970f 0x2e3e0028e1915e9 0x185a1cbc3971bb9 0x269a5ccc7351546))) (q (q (w 0x2fb433985670c9e 0x240424f835d1182 0x19cc4e1835e8ce7 0x14a42368cc5118a) (w 0x1e1c4ad8af30a4a 0x232438f878912fa 0x31c0618a4a86bf 0x22f2063c95708a2)) (q (w 0x33b45a188c90152 0x15cc4d3864f098e 0x2aa339c46d1706 0x106c462880b1a72) (w 0x138c1d940ab8832 0x148c45e40ab8156 0x17402b80ab09c7 0x22141ae839b116e)))) (q (q (q (w 0x19cc4d08901128e 0x2e0c1ad83ab147e 0x25a423688290fae 0x15cc06384510546) (w 0x127c4428c1900af 0x11b45c18ced1342 0x17606384510546 0x2d1c37380db02ed)) (q (w 0x22f438f85290f22 0x21a44d084c70a42 0x11b40b48165130a 0xd7c02b40ab818e) (w 0x2cdc01984c70b32 0x22f45258a211342 0x11b4455805d0a46 0x30645c7805680bb))) (q (q (w 0x11b45c1805d110a 0x22ac06384510546 0x15c09880aa80af 0x1763278b4a80af) (w 0x13c4290804b1179 0x362025caf309e6 0x36c7dc40ab8d8a 0xd7e296884a82cb)) (q (w 0x25dc06c825f0685 0x148445e871f0f22 0x802025c04b098e 0x292c0dd80db021e) (w 0x1b9c02b851b0792 0x148445e871f0f22 0x2874037804b098e 0x6ec0af886881b3)))))) (q (q (q (q (q (w 0x1f5c0988b330302 0x49c0378a1d01b2 0x1e44373895500ae 0x131c29088bd0e3e) (w 0x1514434404b8096 0x221470581630826 0x22f458e81df0262 0x251c6118b3d0ae6)) (q (w 0x36c4d0805708da 0x3ca206cc04b15ca 0x1b743c3852313de 0x22cc434884b0a26) (w 0x221460c8163120e 0x2b9406d89a10182 0x15c424b8a35116e 0x11b402580d900ae))) (q (q (w 0x20435a8a828183 0x100438f8415010e 0x1b743ac878707f6 0x220c45f89710dc6) (w 0x22dc06d835d116a 0x2b41d580d91202 0x43c4348101105a 0x1f5c1e680570376)) (q (w 0x12c4d08ae50182 0xdcc57940c189c6 0x240402b857301b3 0x202a025c0c10096) (w 0x2d841ad4057833e 0x15c465485fd0a4a 0x19746648a008183 0x2c4c3c8416395e6)))) (q (q (q (w 0x77e31584130766 0x22f2023c0471649 0x1fe2100c8b7165e 0x38cc45e439b9556) (w 0x28cc47b43cd922a 0x138e4048816892f 0x144e28a84f70a3d 0x18ea2ccc29f0855)) (q (w 0xb2446442a5854a 0x19ce4be86b90cea 0x2a3a0bac1751399 0x9d430c46c5822e) (w 0x202440247898852 0x11740cd88469053 0x1f2408d880504d2 0x276a22ec0c50056))) (q (q (w 0x241e3a080ff004e 0x10741ae8dc3081d 0x112c43887f90ede 0x34f44dd495781b6) (w 0x131c1ae8ac5087a 0x1fe43b7849b083a 0x220441488710896 0x41c06d88750206)) (q (w 0x11744ab495b81fe 0x1176198886b12b6 0x241c4abcb270935 0x112c06d845d1792) (w 0x255a22ec871018a 0x2f5c4388881099e 0x36c6fa84770916 0x255e43a80c50896))))) (q (q (q (q (w 0x167c24d8a430cf1 0x241c0138d871102 0x112c06d8bc90236 0x117622e8871018a) (w 0x1d5421c843b0ec9 0x1fe43b7841d06ba 0x112c438845d01fe 0x1f24414490781b6)) (q (w 0x1dbc20e835d0822 0x241c4ab83c90ff2 0x21c4062844b01b6 0x391a07fc45d01fe) (w 0x21ac43981210a6e 0x42c22583310e7a 0x107607f84b516f6 0x12e420e85231085))) (q (q (w 0x107624480ff096a 0x2d5c34282d50d25 0x26c44042d5811e 0x26c16a88288137) (w 0x122c43a891310fa 0x1d0420e835708c6 0x3fc25a80c516f6 0x42c20e81a68137)) (q (w 0x10f4562410b81fe 0x2dec3a084b90216 0x26c06280ff096a 0x155c4df82988137) (w 0x69e27b887c8217 0x2dec3a0809b0216 0x3fc25c80c5096a 0x23c4dd840a8137)))) (q (q (q (w 0xb56209861881ff 0x1bc04d80db001d 0x52c65d441d8822 0x205440687dd08bb) (w 0xeac00883c90662 0x2dec20e844b0ebe 0x36c062809b096a 0x117622e896e8d27)) (q (w 0x26ea39ec4f711b5 0x1a4c047840f0912 0x26ec777800e920f 0x222422e889708c2) (w 0xeac34989070662 0x36c25a8b7b083a 0x117604d80c50896 0x126c376843b0ed9))) (q (q (w 0x27c00787f90ede 0x46c013833100e6 0x26c062844b01b6 0x172c343411b88ba) (w 0x10f421b86e90916 0x103c24d843b1376 0x2024037876f0022 0x6fc225800f0ff2)) (q (w 0x3e6a21dc1c30382 0x15ac21d800f090e 0x31406d811b020e 0xd6a04dc45d0136) (w 0xf7c2bb8b9708ce 0xac2ce8adf00e6 0x26c2ce81bb0be6 0x26e6e6845d018a))))))) (q (q (q (q (q (q (w 0x41e062845d0be5 0x107208dc7cb0fb9 0x26e04d81070792 0x27c1ae844b0549) (w 0x26c25c80db0662 0xcc28b84108137 0x26c062811d0056 0x41e484800e8067)) (q (w 0x17ca08ec26d0c3d 0x1722019c0c50066 0x1041d48aed0aaa 0x6ec0e081c306b6) (w 0x35c408c81b7037e 0x26ec3d48559158a 0x12e425a809b018a 0x3e5a020c03308c6))) (q (q (w 0x17bc05185c9080a 0x6dc0df81bb1ed2 0x96c30c8f60837f 0x7040078e668383) (w 0x229450987c30e12 0x4720e0c5eb0be2 0x21cc40a891d155e 0x102420981c0823b)) (q (w 0x6fc1e5810b00b6 0x2bd20dfc06f08c6 0xe846fb41c18ae2 0x2644b089730796) (w 0x118c06280db037e 0x12e408481c10082 0x6fe04d8033096a 0xf9c1ad839f14f5)))) (q (q (q (w 0x25844b983cb0bd6 0x12d40df84630132 0xcc08480410972 0xc44098856e837f) (w 0x1a3c2f8895f1112 0x443a885e90c92 0x6ec3e68a1f112e 0xf2c56b8741036e)) (q (w 0x4240df8411081e 0x118c25c80c501b6 0x472008c0410066 0x47635d86d112be) (w 0xbac10685f90011 0x1dc08e8a5104fa 0x8343cf8694837f 0x18fc2ef827d05d6))) (q (q (w 0x36c53d81bf023a 0xc411980250082 0xd6c1cf8ad70822 0x118c25c802b07be) (w 0x26c00881191366 0x4601984b5018a 0x44012c4891085 0x4601984b50972)) (q (w 0x2a8c0bf8e67162d 0xecc3c8878b0dce 0x2e5c2f881cd0dbe 0x16c3d985750bd6) (w 0x2b7c03783c700be 0x17ba020cb790826 0x26ec02081b70376 0xf1c5bc802b0532))))) (q (q (q (q (w 0x44236846115be 0xcc25c80c501b6 0xac0bf87408023 0x104406280db00de) (w 0xcc25c863b14a6 0x22042cf87008083 0x2b9c351856903ae 0x21f44d28e6710f2)) (q (w 0x21a443d880510ea 0x17e51b8a1280b7 0x3a08ec75f1035 0x47608e805f1702) (w 0x387c45287c300b6 0xa64020800501fe 0x12d404d844b01b6 0x11b42bb84610972))) (q (q (w 0x10628b80110066 0x21cc2258a170821 0x10425c863b0f02 0x399c09e405b8066) (w 0x31402d806f0f92 0x16e04d886910f2 0x42c56b89b30e81 0x31402d802508c6)) (q (w 0x10401984b9096a 0xeac281863a80b7 0x42e439844b1662 0x6fe0e6870504b5) (w 0x399c0df8a850b35 0x26ec43e810b00de 0x104c020846315ae 0x16c25c84b513c6)))) (q (q (q (w 0x12e425a80250066 0x9202dc0410066 0xcc02084b9096a 0x18c3228310804b) (w 0xca408e8b31171e 0x564231840f07ca 0x2d5a036c19900da 0x156408e410b8cba)) (q (w 0x14f41e183e501fe 0x10425a80db00da 0x12e4012846300b6 0x26c00281190066) (w 0x66408d4025818a 0x36c01285a512ea 0x1408c805b0082 0x27aa012c0c50136))) (q (q (w 0x12e406d800f00de 0x9402d80110082 0x2f3c08c40118066 0x314008802b0136) (w 0x104421987e6804b 0xcc25c8025081e 0x370c3aa40258022 0xcc00880250972)) (q (w 0x8640914011830e 0xae23d8028804b 0x1c241ff8e7d04b5 0xce31d8a130eb6) (w 0xc72020c5c313f1 0x4ec28586a70636 0x75458f828d027e 0x3b4164405b839e)))))) (q (q (q (q (q (w 0x2e4621845e80db 0xd8427c82a508fe 0x3c2d28049010e 0x167c2cd88788137) (w 0x1fcc0e6835d0b0a 0x1c74413806d01aa 0x2e631d87731426 0x2e2062c72310e9)) (q (w 0x2e6337887113b6 0x22d207fc4b30079 0xcf430e411b8662 0x238c07c860a823b) (w 0x4fe10c82b08277 0x566465834b068e 0x61e61180111c79 0x2bfc1fd8d170ac1))) (q (q (w 0xd1431d812d0eb6 0x23c20dfc5d1068e 0x104c2f88c85184a 0x1d6c57f83fb0ac2) (w 0xd1c1a2863b025a 0x23840df825f0ba2 0x8360b08626837f 0x35bc136cced030d)) (q (w 0x15842f88b5884fb 0xbae2e8812d15fe 0x1fcc26381870275 0xbac478820d0b3e) (w 0x17c431d877310da 0x6fc0968aff0ac2 0x4ee0ac83330ba2 0x15120dfc0f90549)))) (q (q (q (w 0xc4c1f8420d81b6 0xd0c175c9cf04be 0xd241a58af08637 0x15c467489c2863b) (w 0xd241a38a468743 0xc761cd831c8753 0x4761a383450239 0x6fe1a48345037d)) (q (w 0xde40c38a191aed 0x23ac0df88e30787 0x47447041bf8276 0x21b20dfc1bf07cf) (w 0x38fa1fdc1bf0666 0x23ac1fd857116de 0x4ec47585fd0276 0xccc465413b863a))) (q (q (w 0x4ee0df886d0276 0x60e2678b270305 0x2cea0dfc33d0801 0x2d442c6420d841a) (w 0xd1409d88e903ae 0x33cc174413b8696 0xcf627b88ec863b 0x78c119413b8276)) (q (w 0xd241a2818287f7 0x10162b8867e8307 0x15c40c3893d0f59 0x2bcc1ce8946883b) (w 0x10ce57483a8873b 0x18f221dc52d109d 0xcc40ac439b8736 0x1176475813b116a))))) (q (q (q (q (w 0x46a22fc3311195 0x1d9c21d411b8276 0x232c29188e704d6 0x1014475443b8236) (w 0x10ec476447b82b2 0x21b4209820c8877 0x1f5c09883351666 0x239c09d88b50792)) (q (w 0x2dd2106c46d0a46 0xd1c1a281310116 0x36c345447f90da 0xd14436847f1496) (w 0x83610688e1068e 0x22d410681151515 0x2ac427420d8276 0x59c0ab84c71196))) (q (q (w 0x4ec45a89110caa 0x2ae21d852311ce 0xcc45a3852b02d5 0x22d439681171496) (w 0x2ac106846d0276 0x2ae09d88b5066a 0x5ae09d83351169 0x239c055818311c5)) (q (w 0x247c72b41838a46 0x34cc33f89c51a06 0x238418683c708f6 0x2ac0ac811d11d6) (w 0xcc421d816b10da 0x60c478813b116a 0x2bb47aa8de08157 0x60e2b88bb90ea6)))) (q (q (q (w 0x232c1d4833510d9 0x4ec45a80ab11ca 0x22d431d87810662 0x10cc43640ab8276) (w 0x83609d88b5066a 0x2ac1a4834b0735 0x5b418c845e861b 0x23921a2c13b116a)) (q (w 0xea447588e10cfe 0xcc44658159023a 0x2ac2ba812d14de 0x4ec45a816b10da) (w 0x203c21e833c8157 0x21b403780790446 0xa64476411d82d6 0x33743ab852706de))) (q (q (w 0x2ef40c0884f05ea 0x284c5298977023a 0x5ac4368dff061a 0x23941e380ab11ce) (w 0x21b41f388cb041a 0x1e640c340ab82d6 0x117408d80aa823b 0x213c0ce880e8157)) (q (w 0x2ae05583451012 0x2a9c5ad865f09b5 0x1dfc0518601079e 0xaf418587ef0482) (w 0x7fc323864d1372 0xe940038005113a 0x46e11981e50ae2 0x1dea09dc5711155)))))))) (q (q (q (q (q (q (q (w 0x19cc52986771492 0x95c381870712fa 0xccc0ce864f00aa 0x97c531827b0c92) (w 0x18ac10787e10476 0x131c051843f06ee 0x100c661835b126a 0x46c09d84771ba2)) (q (w 0x22740ff859f039a 0x1400380310ae2 0x15c403b823303ca 0x70408dc23303ca) (w 0x5662358acc8277 0x103c5ad85ab09b6 0x5ae0ff81b5079e 0x8cc2b882d70c99))) (q (q (w 0x15c416b88ac8383 0x11da0f2c13b0466 0x270c0e081e5019e 0x4ec11985710146) (w 0x299412040a38016 0x7fc2b880a300c6 0x18e09d8233113a 0x1b84190897d1209)) (q (w 0x15405f86eb12ea 0x112c19a82d10a6e 0xf3c0b5864d00de 0x6d469b864f0542) (w 0x15741aa833110ce 0x15c46c785cf0416 0x4ec08d889d03fe 0x1932051c0630466)))) (q (q (q (w 0x16f405082d70fce 0x60a050c1ff0ae2 0x15c405080a30b56 0x28609d889d0466) (w 0x28445682a10369 0x8cc08d813b00c6 0xa443340638ae2 0x15c458188ab0d1a)) (q (w 0xdbc69a40a180c6 0x28429788dd0db6 0x5240c0406380c6 0x37473040a18102) (w 0xfe431540a38156 0x21d407285a4817f 0x2e1447940cf9072 0x301c31e411b9066))) (q (q (w 0x25741a1413b8b0e 0x1bbc579416b8302 0x15f20e0c25b039a 0x79633c86770ca6) (w 0x315a106c43d1c45 0x123c28242238f42 0x1c747624299897e 0x2a1c3cd89fa857b)) (q (w 0x13dc28988c485af 0x5d60558174861b 0x387c190c11117b9 0x9942a7433d800e) (w 0x2ada11bc23704d6 0xaa1a2c35b1386 0x25347c984c508da 0x1c661837f074a))))) (q (q (q (q (w 0xf8446e402b8ae2 0x15c444583450c06 0xd1e23184be868b 0x1a9a1a4c4f711fd) (w 0x20e05580890106 0x2ac17f804f1df9 0xd2e199887c8113 0x97417988db0112)) (q (w 0x2cc1568de70106 0x252416482c5190a 0x24cc45388c51ec2 0x1fe435c834909ee) (w 0x2260b6855b145e 0x297c0c783331391 0x13c0c0437782da 0x69c77e8d1904ba))) (q (q (w 0xab46f38ded06ee 0x294c50a82c90166 0x5b464286b9145e 0x3d843fc855b0c76) (w 0x252446288a71266 0x15dc238439b8156 0x2444dd87511ae2 0xde42438987011e)) (q (w 0x3e144208e3d011a 0x36c072802f175e 0x294c462800f178e 0xab435743a98c76) (w 0x1fc16482c51dfa 0x2c8413283a904a6 0x5b464286b904c2 0x231445389330ff2)))) (q (q (q (w 0xea6055839b1292 0xf3e01780db0119 0x284c09582530579 0xda21f3c0f9001e) (w 0x133402481450036 0x2cd400785a5054a 0x203200dc0ab08a6 0x8945764369832e)) (q (w 0x100e1ea835a844b 0x6b40d98f3d113d 0x7de26781f68367 0x8ca219cacb1945) (w 0xae015803106fe 0xa2018cd630fe5 0x169c494437f87de 0x59c0b487508877))) (q (q (w 0x11764e4816c887f 0x29e452982511779 0x236c43e863b05b2 0x4c416cc9c910be) (w 0x55e0ab815f02ce 0x57e48780f90b49 0x14844a480a91251 0x21f2054c4c709e2)) (q (w 0x12ec47f835d0d16 0x12541ad80a91286 0x43c061864b0c9e 0xeac5c18a4b01b6) (w 0x2a623981570a3a 0x43e0548fa518ad 0x3d9415885671161 0x27347d78b1d1282)))))) (q (q (q (q (q (w 0x24a4087851d0756 0x49222fc47302ae 0xad46ad80ab00ea 0x315c2d28a530992) (w 0x24cc453863b139a 0x21f407c887d11b6 0x243c494810f08be 0x1d629188c50152)) (q (w 0x243a087c52d1391 0x4964948949169e 0x1d629180750152 0x195437c85230249) (w 0x11cc03a82a102ae 0x1794348831080eb 0x1c3dd864d1122 0x55c239851d00ea))) (q (q (w 0x1bc26040a98016 0x21f42b98107001e 0x2314515890f01f2 0x2e0c32584950662) (w 0x1934054857307a2 0x2c03a87bb08e6 0xea443e8157000e 0x55c05483d10662)) (q (w 0x21f4239800b00ea 0x145203ac0750666 0xfd430d40a981f2 0x39c00786590cb6) (w 0x41e494890f1082 0x236c4e482b50e2d 0x24a432c871e824b 0xfd63e68dfc87a3)))) (q (q (q (w 0x1d32087c10f0a15 0x26d222fc87d10a6 0x294c0ab887d14c2 0x289c530840e88d7) (w 0x116c5e3447790fa 0x294c23b89290766 0x1c2a22dc87d140a 0x2bcc677836f08ee)) (q (w 0x3e43b98a5307d6 0x15dc48788c510fa 0x116a23bc075078e 0x2314487847706ba) (w 0x11ae462890f08d6 0x104c5ad83b31251 0x11ae199846a88ef 0x2bcc1b7847716f1))) (q (q (w 0x14b442f447788d2 0x156c5178ac300b6 0x26d403784771282 0x55c49988a70a2e) (w 0x16e055807511b6 0x2c742bb800715e9 0x55c28e840700ea 0x2b0c19888da88f7)) (q (w 0x101c23d859d039a 0x15dc4a0851d00de 0x55c58e855b145e 0x2c84029440780ea) (w 0x14941ad84c1196e 0x101c7b2855b145e 0xcc403a85771706 0xac2029c157163a))))) (q (q (q (q (w 0x250449d85691eca 0x14c03a8157163a 0x55c28e83ab0662 0x2d6c61d892880a7) (w 0x33bc20789490826 0x101c579835706de 0x1e1c02d833d121e 0x16e03a8577114a)) (q (w 0x112c23b85670f9d 0x2c02d8b1d1ef6 0x1d446d828d02ae 0x38e40f58b7880b7) (w 0x3c4e582a483d7 0xccc43e844b01f2 0x11bc48784691376 0xcf652f8331118a))) (q (q (w 0x3d847bd8f650b2d 0x2314590805b0aea 0x1d419e800b066a 0x275223bc909080f) (w 0x26223dc9410e0a 0x2c8423d8e39080e 0x236c0ab800b000e 0x37ea203c477067a)) (q (w 0x21f40bf818101ee 0x18ec52988db114e 0x299c2cb44778156 0x2ac2ad8a2f1586) (w 0x94c23b8de688f7 0xcd443e847b0256 0x243c49988a7015a 0x25041958f6508de)))) (q (q (q (w 0x1d419e88db0896 0x16c0f9863c8657 0x2b0419588c5051a 0x236c2258941025a) (w 0x15d202dc075067a 0x16c7bd8b791c22 0x11a419e84071376 0x14c02dc0750016)) (q (w 0x7ce29682b480a7 0x14c462828d021d 0x16c58e894100ea 0x116a029c8db02ae) (w 0x3d84133835d0666 0x2504487846b1276 0x18ec0298331118a 0x1d40ab805b163a))) (q (q (w 0xcae18989ce821f 0x83c0c483f50621 0x387c49d85690562 0xcc428e83ab021e) (w 0x2c744a0857700a6 0x55c005800700b6 0x231422f805380ea 0x16e48783330662)) (q (w 0x11bc6fe80db0251 0x55c199887d00b6 0x49202dc05311fe 0x43e02d82810a5a) (w 0x23fc42080e70251 0x66c22e4125921e 0x21f402981248313 0x23fa092c05b0312))))))) (q (q (q (q (q (q (w 0x2732083c87d020e 0x6644d74189882a 0x4940838a1308ba 0x37f2083c05b00a6) (w 0x11bc0ab800b014a 0x39455940a5820e 0x496462887d1082 0x49406680d708b9)) (q (w 0x16c46d8157014a 0x41c237810f00ea 0x24a430a83b2814b 0x1e1c0298193032a) (w 0x292029c0a5114a 0x392c48740a5866a 0x29455980db0a3e 0x16c46d815700a6))) (q (q (w 0x27cc177405380ea 0x24240b5405b933a 0x169203ac87d1642 0xddc43e85371aae) (w 0x242408640a580a6 0x14dc42f891d10fa 0xb40cf837700a6 0x2961bb887d014a)) (q (w 0x294462833108b9 0x31f472840a58a6e 0x94419640cd8762 0x236c48e85c714f2) (w 0xddc43e80530662 0xddc0cc807481af 0x1d419889c880eb 0xa8437c407581ae)))) (q (q (q (w 0x2a3428240d788e2 0xa84238811101ae 0x1c7a06bc075014a 0x2e14083c6dd0f0e) (w 0x210406b890f0cb2 0x24a41bb887d00ea 0x57c4624075814a 0x35e1bb887d00ea)) (q (w 0x24a2083c10702ed 0x12fa087c0a518ae 0x131c4b681258202 0x35c23880a5021e) (w 0x12fc06186f8821f 0x43c06b8471098e 0x41e07281068187 0x41c42084f50249))) (q (q (w 0x35c238810f0186 0xddc43e8075118a 0x2af203ac0a51252 0x2ac35640c38156) (w 0xe055800281af 0x1ad2087c0ab0d65 0x2ac39d41258156 0x57e0558a5482af)) (q (w 0x1a9a0cac0ab0e89 0x2ac35542ef8156 0xfd60558de4867b 0x2ac2203c0ab1c25) (w 0x2ac68c445b8156 0x11a60558efc88bf 0x14fa235c0ab1bf5 0x2ac7a7446f8156))))) (q (q (q (q (w 0x856055821488ef 0x5217ec0ab05f9 0x2ac14540158156 0xbee05582fa8517) (w 0x1e52115c0ab0455 0x2ac321447b8156 0xcfe055833e88ff 0xe22010c0ab0041)) (q (w 0x2ac04d43898156 0x2ae6df8a128137 0x222245c8c51ec2 0xa042b386490cba) (w 0xd747b082c50b1a 0x24ec24580db0986 0x1e74509871d118a 0x10fc525449b8ff2))) (q (q (w 0x27940248176896b 0x25dc37386d5002a 0x2314420871f0f22 0x292c06d81170212) (w 0x268426388a71266 0x130629489868973 0x12e409881071082 0x23144d084c71252)) (q (w 0x1a2a083c34b0662 0x4644c384bb06ba 0xcc447f833310fa 0x2e0c06d83ab0792) (w 0x10fc25a87510a3a 0x41e029846d020e 0x251c1ae868b11fd 0xeac2908b3d0976)))) (q (q (q (w 0x13f423681070a3a 0xe0c24d434b81b6 0x1d445c185210792 0x454089815d1742) (w 0x14c236834b10fa 0x14845724115820e 0xa4083c107022a 0xcc4085839a822b)) (q (w 0x4540c38b2b02bb 0xdb40ae434b89d6 0x41c2618029030e 0x41c1a5843a820f) (w 0x41c06d848a820f 0x19ec4a4415d8662 0x73432789630aa2 0x1ae414082c90c96))) (q (q (w 0x61c26387f90a2a 0x2314083801101b6 0x1452083c15d0662 0x45202ec55100ba) (w 0x5ec4ba4107820e 0x5760bd8562822b 0x1fd2070c43901c1 0x2024401434b82f6)) (q (w 0xd0678483408707 0x294c4bb87090302 0x7721cdc63b1426 0x29e20eec80504d2) (w 0xf24256443b826e 0x23c29681a48793 0x23e2918e4f012a 0x2f1c20986dd16e5)))))) (q (q (q (q (q (w 0x1641e4409583d6 0x8d42be4059811e 0x3c0c09584170566 0x23e61d85510fe6) (w 0x38da0f5c2ef02bd 0x61411343c996a2 0x3420c2c42f0bfe 0x15344174227833a)) (q (w 0x201221fc8cd10d6 0xad416c449b833a 0xed61da8d8485b3 0x2bdc2eb85830905) (w 0xc5435b82370fbe 0x2fca241c55b15f6 0x195c33a85830bf6 0xbbc20387b902be))) (q (q (w 0x2bec2858ad9016e 0x26045d944ad8ab6 0xbbc35744b594f6 0x131672b82408973) (w 0x2bda264c41900d5 0x11ec07e40218042 0x6fe1b081be81fb 0x321a152c50d0549)) (q (w 0x492266c1871652 0x5c22c8195076e 0x16940908749059e 0x18ec3c08139021a) (w 0x21c0a28124821b 0x11ec051800f0b4a 0x294c0508883117e 0x9e41b140a38c76)))) (q (q (q (w 0x60404386d68243 0xeb4378815e84f3 0x29a41ff83fd06d6 0x5fc07183b30f0e) (w 0x106426f84d90dce 0xeb63c883b286d7 0x273a1b5c41906d6 0xeb2149c293055a)) (q (w 0xece13583ad885a 0xff667b8fef07fd 0x3cc222cc0510249 0x135c62b44d9867a) (w 0x294c050846902be 0x105c13c44db8c76 0x9e631d878114a6 0x2e2a20bc0e50251))) (q (q (w 0x117c0de44df8202 0x13c62b88ce289d7 0x2fd227cc0d91201 0xfa44c3450389ea) (w 0xe1c676450595ca 0x14365a0835a8a17 0xdb4289c0110975 0x4043a545219656)) (q (w 0x149e17185908203 0x101a29fc8130d51 0x1cbc2cb83410092 0x1265098709114a) (w 0x136a2a2c1091689 0x22943c3895f156a 0x186c4e887f28a9f 0x184c31689408ab3))))) (q (q (q (q (w 0x104c12f86750b3e 0x32345968b468abb 0x162434a89390c0e 0xb14164863301b6) (w 0x1e74509871d0aee 0x193c267890d0ff2 0x61c49c45618ce2 0xcfc20a88fd03ae)) (q (w 0x5d44a0856103de 0x27342ae86710ca6 0xd0c486816d0626 0x24c445184cf09ae) (w 0x131c45287e30e5e 0xd361a683b8867f 0x105602780510561 0x2c6a2aecd4914f5))) (q (q (w 0x26c48c45618ace 0x1ff44604563912a 0x31022b7c8b71176 0x15c4685457d8826) (w 0x2cd462b89148b07 0x16462338acc8b0b 0x1b4c529872f0029 0x104c12f8ba2802b)) (q (w 0x1dbc59a86648b57 0x3b62b787f901da 0x18dc146845311a1 0x260c48a456f8c72) (w 0x32b46fc81808b87 0x18ec3c08a530e92 0x172e09887fa8b93 0x167c33c899f1c99)))) (q (q (q (w 0x237c4678c568b9f 0x180602987508bdf 0xbec07880f70249 0x182e62b801b0e92) (w 0x18ec30587811ea5 0x2c4439088808c27 0x185604f84cf13ae 0x203230cc2ef0f49)) (q (w 0x6b412e46278332 0x2ce42e34633835e 0x22f445989a90c16 0x2b047dd863b0f02) (w 0x170a31bc453025a 0x18dc07c87850036 0x294c56083ed1f76 0xbc229863b025a))) (q (q (w 0x80652782008c6f 0x2f1a31fc50115e5 0xfcc16746439906 0x71c13d43f3939a) (w 0xfc4069860d09a6 0x7aa269c5fd13b2 0x156400784d7010e 0x4ac5dd825f09b6)) (q (w 0x2ad446a888711be 0x170c0a581451352 0x18ec52980a1140a 0x22cc5dd84da83d7) (w 0x281455a88d511be 0xfcc0c0460d8c76 0x1ea1f9c63b14a6 0x7c52c407b898e))))))))) (q (q (q (q (q (q (q (q (w 0x80c1d882ab0186 0x17c430488d9094a 0xfbc3158de106c6 0x994209820391aa) (w 0x237c216899704be 0x1d844e985c3028a 0x18ec52983ef05fe 0x25fa1b1ca130116)) (q (w 0x379c2d88651062a 0x49417787ab032a 0x18720cac265003a 0x1bf408783bd003e) (w 0xbe612e82f9193a 0x99413081951586 0x1d841a081470286 0x24845dd818905fe))) (q (q (w 0xd8c48b891511a2 0x25dc384808b0c66 0x2b04529875b140a 0x1604096863b1426) (w 0x234a1dec3ef0c1e 0x28c463f44a58c1a 0x2c44047460d84be 0x183c2c0837f013e)) (q (w 0xd8c48a8921112a 0x111c1014363877a 0x9940a2880d04be 0xbfc0948809085a) (w 0x80e1b18a130116 0x80c1bfc14b05fd 0x20244cd86ea8407 0x80c31d8a530116)))) (q (q (q (w 0x31fc428420386c6 0x240c44688f908de 0xd8c51488f686c7 0x23342e380d11412) (w 0x2f521b1c5fd02f6 0x2024269880d052e 0x221c46f846f109a 0x27a14bc8d311aa)) (q (w 0x36c037808d1572 0xef60a5895f0b8e 0x10e41034297852e 0x80c2fe8363052e) (w 0x117c6f6812a840f 0x1afc1808291050e 0x233447e8a130b8e 0xa1e10188f9111a))) (q (q (w 0xde47cc80a70c45 0x202440685ef087a 0x15dc1438bb911a6 0x2dfc2064291840e) (w 0x32b47dd83ab0c16 0x23404f83ed08a6 0x36c037807f00f2 0x257c2e38a6f1582)) (q (w 0xa440a58581025a 0xa4610382870406 0xa4414bc4390a61 0xbf2143c207050e) (w 0x3d418b81ef043a 0x1e3464284431c9a 0x23f445b895f0b8e 0x223446687d11206))))) (q (q (q (q (w 0x284c38e817b11f2 0x170c4c380ce8523 0x3e64209842f0c36 0x61c15484c7008e) (w 0x15dc2c0817b0c6e 0xa1c1038291052e 0xc5c2d640cf8406 0x81e08789cf04e2)) (q (w 0x9c62318bc11519 0x1c3a143c0cf0051 0xab414ac29508be 0x171c5698ad901e2) (w 0xb0c143809f12be 0x5ec3e888cd111a 0x80c067858311fa 0x27841b983f6850f))) (q (q (w 0x14e463f809f1136 0x2d9c25580db01f2 0x23340678287116e 0x33c1ac42878406) (w 0x20bc0cf8b64852f 0x2024406843d132a 0xaa604f88df114a 0xaa20c5c23d0315)) (q (w 0x62a14bc287052e 0x60e0c18571086a 0x2b620a7c14f17d1 0x1c8449388570632) (w 0xdbc0c5cc7f0296 0xd6404f8531029e 0x33c1438183052e 0x10d40c5809e8553)))) (q (q (q (w 0xa5c1ac82a90872 0x33e06782870306 0x257c15680b30529 0x62e0bd83368307) (w 0x97c7cc40cf819e 0x1c2440a8257087a 0x73450988090432 0xf0c2bb891b1c2e)) (q (w 0x7340378ac284af 0x315a143c59d081e 0x67c48a82978c2a 0x205421e8995106e) (w 0x95c04f88a51012 0x23d449088d102f6 0x315a12bc203019e 0x20dc0cf89151622))) (q (q (w 0x229440a843d132a 0x95c1ac809f1012 0x80c06788f51242 0x131c0e685ce819f) (w 0x80e0c38e171a62 0x2e540fb838f03c9 0x248444a89151622 0x95e1bf834883cb)) (q (w 0x2472154c2ff11ed 0x1cf412b836389ee 0x1aba1c7c0cf04af 0x137462b43c388d2) (w 0x33c39e442f8a9e 0x114e13a8c28888f 0x1fc046860b013d 0x275a237c0db00de)))))) (q (q (q (q (q (w 0x3e2a269c4c7030e 0x153e0468b310796 0x16042e3846f12bd 0x26c2237c14b07de) (w 0x61c04f454f8a9e 0xe3a2cec4c7099e 0xd8a1dec447077a 0x24221dec3bd019e)) (q (w 0x171c223c2d9033a 0x202440a45ad82f6 0x1a9446945cf833a 0x188e269860b91be) (w 0x18de21382ff11fd 0x2102016ccc70059 0x2a0410580db091a 0x198c2d9882b1482))) (q (q (w 0x27c385835d129a 0x10443d881e10db2 0x237426284131662 0xf2c6a98ae114fe) (w 0x15c43a98bff0ea2 0x203ac92900ea 0x25045698ad90306 0x236c453842700ea)) (q (w 0x315a000c2c30b02 0x203ac8d309a6 0xe3c1de80cf09ee 0x13dc2d688da8003) (w 0x33c1b180cf0002 0x60e31188da8003 0x41c780cf0751 0x2914425400189ee)))) (q (q (q (w 0x2032105c537019f 0xe3e46688d30faa 0x51c0a1819505f1 0x18cc007863b0eb6) (w 0x9841328a130e12 0x20645dd818905fe 0x9a440b88111046 0x2b041c780d10736)) (q (w 0x5ec452812d0f0e 0x42e885070b02 0x282457941958c1e 0x65600081950bfa) (w 0x186c373875b00f5 0x2f7a03dca130c76 0xbe63ab8737140a 0x7ca1c7c4f71291))) (q (q (w 0x65400082ff02f6 0x14b44c541f389ee 0x6540f98348877b 0x7ce27b8928832b) (w 0x654060c0c10001 0xeac3ae8422891b 0x108e13585e7085a 0x284c3848633011d)) (q (w 0x108a262c4cf0116 0x108e04589490832 0x131224fc88b093d 0x27c262c4cf17f6) (w 0x16045da89c3093e 0x15c421180010ae2 0xbf2211c48d032a 0x9bc1398081010e))))) (q (q (q (q (w 0x7ca24fc12b001e 0xd22211c423091a 0x3060ca84230182 0xf1c2fe8dc51611) (w 0x304000819580b2 0x1bc20985ca8847 0x131c2798629091b 0x61c1bc854f144a)) (q (w 0xe3a266c3c7099a 0x123437244f38846 0x14c30084791df2 0x133c27b8059078e) (w 0x108c27984cd013e 0x108c0f980010182 0x1bc225809480a7 0x11e65a7809e812b))) (q (q (w 0x2c3a246c3c7023a 0xa3408e809f0fd6 0xe3c24688d3117a 0x3041e380530846) (w 0x406084050002 0x306291800080a7 0x3e4255405380a6 0xdbc21b8408823b)) (q (w 0x2bcc64689d68813 0x108e2bb88d318ae 0xe6c196808b1315 0x16e4104862d04be) (w 0x108c2bb8af3191a 0x215a211c0530002 0xbfc09b82b517be 0x262c78142b582f6)))) (q (q (q (w 0x22943c382b511ee 0x429684230e7a 0x218c14688a8856b 0x1ea211c8df1192) (w 0x3e4575407b8836 0x10f46a28286886f 0x237c52e8823050f 0x15dc5098709128a)) (q (w 0x6d2246c0530002 0x2ffc02c8e170642 0x27c5a7848c836b 0x14c2bb82b5036a) (w 0xa1c40b43218002 0xc84493870914ba 0x284c000857700ea 0xefa03ac053056a))) (q (q (w 0x15443f982350ca6 0x134c30d8c85139e 0xa1e2c0888711a6 0x80e0c38203008d) (w 0x22f2190c57708f2 0x80c04f8321086e 0x284c4bb8075050e 0x14c2bb860f091a)) (q (w 0x13dc3004075856a 0x1d4000805917fe 0x80e0298577056a 0x284c35f852d0845) (w 0x22f41468c1a850f 0x80c0c18287169e 0x26c404f87f90d72 0x14c2bb800100ea))))))) (q (q (q (q (q (q (w 0x32cc5794075856a 0x4dc7c1418388da 0x6d47c58bae8407 0x2b0a0dac05908da) (w 0x7342ee806f0f5e 0x10d42cd83ab081e 0xa1e1b785b908ca 0x415aca451f05)) (q (w 0x169c0c3432191be 0x40c185ee877f 0x1aa21bc8d300ea 0x23340bd846d1ece) (w 0x10dc46d84190f82 0x403a88cd11a6 0x1d40c18000886f 0x11964c58ad88307))) (q (q (w 0x1312246c8fd0472 0x14c0bd848d0b02 0x10dc0c1809f0a5a 0x2c3a0c1c0010642) (w 0x133617f848d826e 0x10dc000818311ee 0x217c4f88bbc8307 0x22c035841909a7)) (q (w 0x86413586c889e7 0x23f411c898b11fe 0x11b4296817b09e6 0x27c26283488a9f) (w 0x14c00085810a9e 0x60c21b832100ea 0x2bca0c1c18303e6 0x1ec12f880d1462)))) (q (q (q (w 0xfda03dc8cd190a 0xfde1b98a3f1136 0x1ec04f89d7011d 0xc842c08887119a) (w 0x209203dc60f0002 0xc4c29681330a0a 0x291412f80db01ca 0x12c64284ab1e06)) (q (w 0xc840c1807b08f2 0x2c3a03dc00100ea 0x403d88d3148a 0x182c26384f880f7) (w 0x233446d84190f82 0x23e03d80750002 0x131c352852d08b9 0x12c25580db15ca))) (q (q (w 0x27c08e8200886f 0x1d4000808f086e 0x23e03d81830642 0x31c08785670769) (w 0x27c57f8315037a 0x9bc13980f501de 0x127c08e812d02da 0x23dc45e89290256)) (q (w 0x249c46988991246 0x14c000807b011e 0x11e203dc18300ea 0x364a047c001036a) (w 0x14b442b8219026e 0x249c0008a130d7e 0x1ec04788d300a6 0x229a047c0750642))))) (q (q (q (q (w 0x11e20c1c1ad1f5a 0x1ec19081b5877e 0x2ebc06d805c8403 0x61c025846d098e) (w 0x17408e809e80bb 0x1ec10088d3117a 0x403a8321011e 0x89c1a540018182)) (q (w 0x18ec529817b02fe 0x18cc2358de680eb 0x233203dc1810682 0x2452047c8d11eae) (w 0x13ec49340c187ba 0xbfc232411d9236 0x24547478cac8403 0x4c17787b88643))) (q (q (w 0x28408180cd0952 0x22cc5078ab50762 0x233446f88d311b2 0x22943c388d1110e) (w 0x23f21a5c63b14a6 0x18ec529891b13da 0x640648a92877f 0x3243bb80388193)) (q (w 0x47c47b4039897e 0x12fc2258039122a 0x295a01cc63b0f02 0x2c1c58040c98192) (w 0x2d0410c85cd0be2 0x104c06480071592 0x302064c4c70c36 0x36c01c80c90b86)))) (q (q (q (w 0x18ec52983bf0ec2 0xa5a01cc5751a16 0x170c19040c182f6 0x18ec3c083bf0182) (w 0x42ba8d0b013e 0xfca01cc0010072 0x22ec45e88b71352 0x1e0457f834b0072)) (q (w 0x15d4685863b025a 0x10ea01cc60f0002 0x15d44db40c18632 0x223c26c40c98002) (w 0x4a417f84150162 0x40c2f780130932 0x234c46c88b3141e 0x47e44388cd11be))) (q (q (w 0x2eec24181d90959 0x98413282191586 0xe6c42e886310b2 0x4dc0a381890c66) (w 0x5ec17f808b153e 0x22943f187870002 0x80214bca130e12 0x8060bd88fd0472)) (q (w 0x80417f8297060d 0x4064811f0c1e 0xc6a01cc0390a5a 0x2164217411f8776) (w 0x29144c581af10aa 0x9142118adb0886 0x1cbc1618115011e 0x1afc31d8781114a)))))) (q (q (q (q (q (w 0x8bc395408f9426 0x273c6b38d5d0a2a 0x235c50784a5190a 0x221c46688df11b2) (w 0x1cbc16188d111aa 0x2bfc3fc879d114a 0x23c0b78001025a 0xa4614888f4811f)) (q (w 0x246448d808b0049 0x23c1488ff10e4a 0x5ec31d8a530586 0x2ad40ab40258002) (w 0x18e2047c31f037a 0xa461918653055a 0x357411a84d7011e 0x32144e78bbb18ae))) (q (q (w 0x237c46988d7141e 0x1cbc46a8887119a 0x2aac3ce88a50f0e 0x3bc25c42978ff2) (w 0xc5c0e981db076a 0xb142b484ab062a 0x21744248859139e 0x1ae4452872f10b6)) (q (w 0x2144522828d0ff2 0x9414b8a450a5a 0xe4064812d15fe 0x162c1e940258002) (w 0x10f4106873117c2 0x40c0028809101a 0x434426403991be 0x2344469888711aa)))) (q (q (q (w 0x4340b78290821b 0x8d42ac84d709ba 0x32146ae89cf04be 0x235401280391166) (w 0x235c46c88d3110e 0x237c5098977141e 0x3243fc8aab0f3a 0x2cfc579410d8002)) (q (w 0x17c42ea83ab03b7 0x97c18989d70266 0x43464289cf18ae 0x284c096897715fe) (w 0x237c46988d9141e 0x43606480250002 0xac42ea84a90429 0x8564af85c7002e))) (q (q (w 0xe241c884990515 0x186c23e85870c2a 0x10442098ad706ba 0x8541d583b7081a) (w 0x1bc00b879d15fe 0x15a43fc812d0e92 0x25140a585c712be 0x24dc4578921127e)) (q (w 0xa2e307800102f6 0x104c1bd8c3b013d 0x30541e9840d0822 0xe6a148c005160a) (w 0x1bc04889d31126 0x40c31d8a530522 0x32401280010516 0x3ae440b4297821a))))) (q (q (q (q (w 0x2dac1d5840d087a 0x18ec2e3878100de 0x265a183c915124e 0x8541d5840d0826) (w 0x1bc096874915fe 0x26a44618a11170e 0xc1c14582971176 0x94307800102f6)) (q (w 0xc0210ac10d0192 0xa5e50986bf051a 0x1a42b486710275 0x131c19f82971232) (w 0x36c07c8559013e 0x12ac3ce8aab04be 0xa2c14687f9190a 0x85406480250002))) (q (q (w 0x2c7c4934069821a 0x32410a80690b86 0x2b3c1584069821a 0xd34609413b928a) (w 0x10443d2874f06ba 0x1bc02682ef01ae 0x16940c080f701e2 0xeac0ed809f0406)) (q (w 0x24dc28383ef0c1e 0x1e7431d8a53115e 0x25142b4813b0ff2 0x2bca09dc001127e) (w 0x40c404881d0e62 0x131c1c242159186 0x2e72145c10316f6 0x11c50884bd0896)))) (q (q (q (w 0x1bc0bf80db0516 0x1c6456b8a4d081e 0x2aac31d8a53114a 0x25c081428b8ff2) (w 0x25c3ff835e812f 0x1cbc145818100de 0xa2e31d8a53114a 0xa2c14bc723013d)) (q (w 0x85610a88a50f0e 0x8541d581db052d 0x7e210ac8a50f0e 0xeac2ea85db043a) (w 0x3bc04f85f103b6 0x740f78133067e 0xc5c62b84ab1836 0xb1412f8313062a))) (q (q (w 0x8541468c85139e 0x4b439786b915fe 0x4ec00088a50ff2 0x94064810d00d2) (w 0x76c1d5813e8277 0xf643de85fa827f 0x2fcc22f82b1062e 0x27c078821915b2)) (q (w 0x2264493860f027e 0x6042d2812d15fe 0x91c246863b14a6 0x32408680690276) (w 0x1cf4012c001004a 0x43617f834880d3 0xa5a09dc02504ad 0x22943c381030d8a)))))))) (q (q (q (q (q (q (w 0x76e27b88c4827f 0x52c23589170d5d 0x8541298180842b 0xc5c0d6801d03de) (w 0x273c16284ab062a 0x4fc0ed828d190a 0x294c452872f071e 0x43fc86b90c76)) (q (w 0x1a4012813b0506 0x13dc29682d880d3 0x13dc1d4413b82f6 0x1a4012813a827f) (w 0x175c50582b0804b 0x1efc3ef848105e6 0x2aac18a83170d6e 0x7bc1e440698ff2))) (q (q (w 0x5b4095806903ea 0x4b457f813b8ad2 0x136026810e83df 0x5ec7b385230dd5) (w 0xf241278af683eb 0x1b3c1a9859f0be2 0x6740fa421d84be 0x4ac404880d043a)) (q (w 0x235c46c863b14a6 0x7d600080c9004a 0x8762b482190dfd 0x217442d884910b2) (w 0x201c40c821c848f 0x91c0ce881d1036 0xc5c095826904ca 0x183c0128319062a)))) (q (q (q (w 0x40968aff0192 0x2722064c16d03ea 0x229439785371c6a 0x32401281f582da) (w 0x135c0ab87bc804b 0x315c165838d0a6a 0x189c7b840c9939a 0x47c2138c5708a6)) (q (w 0x87645288df022a 0x87412bc53711a5 0x1b3407e421d822a 0xcf409287611d86) (w 0x294c16181030026 0xec40f5863b0eb6 0x237c44388d5119a 0x23440a2814911ae))) (q (q (w 0x2b4207ec5530002 0x14e454a835b0022 0xc4c26389d70b5e 0x32144e78c5704be) (w 0x9408a80fd0072 0x15cc452872f11be 0xe62a988d90002 0x273c53e82b302e9)) (q (w 0x109c62b84d7190a 0x237c44388d50072 0x87445287e30e5e 0xe608a82570002) (w 0x3d410a81d30589 0x12ac11a831505ea 0x52c44a8c85139e 0x1fe435c88a50e5e))))) (q (q (q (q (w 0xf6c1ba840281fb 0x1a5c04f856b02be 0x315c26784d709ba 0x40c002801308d6) (w 0x3f44d48917112a 0x4e0a589211232 0x52c00985cf0b85 0x9400081150072)) (q (w 0x40c4a8871e8027 0x275a01cc8a50f0e 0xc6c62b8573018e 0x237c01285530072) (w 0x3f600088a50e5e 0x3f408ac52311a5 0x29345ef88cc81fb 0x131c4eb89010e32))) (q (q (w 0x236c08a855318ae 0x94452878701fa 0x45656b840e81fb 0x516063831b0ae5) (w 0x1e1c3978039052e 0x148c587415f914a 0x94000815f02eb 0x4c07e8203026e)) (q (w 0x131c4a3885082bf 0x2bcc42f8c5717be 0xa5c45287870a5a 0x80c4528787026e) (w 0x57c012801301fa 0x4c07e813702ea 0xebc0be88208027 0xb3a0afc4cf0832)))) (q (q (q (w 0x203421e840d0756 0x1e040bd82bb1ece 0x18ec529818100de 0x9bc159823e82eb) (w 0x5b461f8a7d04e6 0x1f8c0ba88db190a 0x23540098025114a 0x446b88df110e)) (q (w 0x9d4351417591a2 0xbfc48141d38852 0x3da456b8b3283d7 0x24445bd82710032) (w 0x3f0a00cc1851aee 0x2b5c01a820386da 0x28a201ac5731116 0x35dc49682158a42))) (q (q (w 0x7ac01a81850032 0x8ac0cc88628033 0x208c422819f125a 0x27c2d2880901ce) (w 0x248445789370032 0xfcc4814019871e 0x24b4490863b0f02 0x232452288630e8e)) (q (w 0x80a0f5c0190b4a 0x1bc0f5811515ae 0x291443185390b8e 0x169407c809f1242) (w 0xbf20f5c0191192 0x4ac040827304de 0x25243ec8fb28407 0x1714431884503d6)))))) (q (q (q (q (w 0x248400c88c9148a 0x5d400980250002 0x67c39088f68033 0x294c47a87970236) (w 0xa404f863b05fe 0x155c1ad41eb82f6 0x24445bd82711ed2 0x87601a81851aee)) (q (w 0x7dc58284130b99 0x67c40d422b8206 0x15b211fc925107a 0x14bc4f78fc30732) (w 0x173212bc8170872 0x27bc20782718732 0x17f41158257087a 0xa44081422b80de))) (q (q (w 0x864060838284af 0x205c40e88010336 0x29cc69c862c8183 0xf4c002800b013a) (w 0x10f4253858b081a 0x15cc53282570182 0x60415d806f0456 0x16943c38a5301ce)) (q (w 0x87404f88a50c76 0x112204ec17b03d6 0x16bc261835b1596 0x97c62b8313098e) (w 0x22943978c85139e 0x2eec05741eb8aa6 0x20445e8a4f0e92 0x220c45b819f06c2)))) (q (q (q (w 0x1e144c688a1117e 0xa404f8f0f0496 0x1dcc452878702f6 0x18ec5298181002e) (w 0x4012809d0b4a 0x35dc1a3835a815f 0xd457c818506da 0x1c60388206843b)) (q (w 0x81e2fe827113dd 0x67c115c7231179 0x220c038880b04af 0x92c3c280f1117e) (w 0x5c057821d013e 0x294c06d818100de 0x18ec2d2872f0f0e 0x40bd809d114a))) (w 0x9d804a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(4,98967590600839),(6,1121528812796502220),(7,2080555022),(8,14161666199),(9,136351924346907),(10,8702173812785330035682021367529482),(12,1117012566838542367),(13,2332729673507765141262236760924182),(16,284758551601791832739608313890),(17,1121523315909451977),(18,136351925035039),(19,136903090692231),(20,119861197521010),(21,1058472920454586482),(22,72543850716144316696420368),(23,14362787926),(24,1040440376714797144),(25,69520835506098663225425934),(26,614091105900292572029304561778),(28,69521315139515606455173217),(29,1121528813870399654),(30,1035947225669755014),(32,9187564034427402395801),(33,1080967826968477808),(34,1121515066619011186),(35,119309226369078),(36,2089335795017553646617967015976978),(37,986406528108871734),(38,14942200488369695350790),(41,1117021915707818015),(42,1058472916629209118),(43,1013409981984587792),(44,14698537099),(45,8338761585115591278706),(46,69823546725036851175825522),(47,6912663574),(48,508963939007791184),(49,1058472921126355058),(51,1121528809910419486),(52,492748808054210104164257477494990757494818),(53,66196436693305054948745230),(54,1396163716931960857),(56,53171574250564517535707169286214770694),(57,114363102060679),(58,1013423178338525206),(59,1121525514999611506),(61,6491118875394148622350854782042118),(65,1751943688038268943),(68,1117024664419942582),(70,1040449725315334286),(71,479134189942230397364596263140559159574557),(73,136905372663886),(74,39050514746358367654208952692396974111),(75,69521167660138610362884193),(77,282281462117727569246540783638),(78,614091105309798549950210236442),(79,14362820694),(80,1288079526508879883),(81,55009703870686927526289433),(82,131956496031856),(84,47832447205407),(85,3691298838),(92,7895918115859816964126),(93,916177787583101432530488442964),(94,116560246309013),(95,1085497266796888209),(96,70727473542127036972335120),(97,32342455257716895141478406),(98,12987516721077594808350),(99,8338914727845095194738),(100,7342531891865356576853258415120428),(101,950359589014364275),(102,901329760518984575620118863948),(103,100066027593782),(104,113260302041103),(105,134156593750204),(106,12618117929805699014681),(107,1787947744971800582),(108,127008291610823),(112,1121522766153654479),(117,299615645461887276137289482254),(118,569518312129322200471960215577),(121,11437373171306787553299),(126,1117013116593848351),(127,1035947225468428422),(128,8486470661086244921458),(129,1035928528602734689),(130,1085496716839846064),(131,1080982120619196528),(133,9187559539076259971186),(134,131955220013082),(135,1823976541990764550),(138,1085484072321990798),(141,86446092236734625036361754),(142,856725237611053821546581344315),(143,1974507),(144,1085494517749325969),(145,56628540162062),(146,1841990940500246534),(147,119310971953294),(148,5301854230),(149,48),(150,416),(151,968389382498607239),(153,132506990379184),(157,7342529416892083051269772156559394),(158,56628540211214),(159,1117024662876241951),(160,1121528812863414350),(162,792354471409763837777987158130),(166,9187564045975429062872),(167,1053962173532463302),(168,8634058098081557733406),(170,1022419930287661190),(171,1824012830304206920),(172,1121520566324584562),(174,8301854571868054609943),(175,299615645240526346702414929947),(176,177),(177,1121528814138777714),(178,120410953367575),(181,26390359654414),(182,60),(184,123155906232350),(185,9150670557278186832060),(186,1117012566838034463),(187,157232243359766),(191,157232243326990),(192,157232243359758),(193,166042362265635),(194,1085496716705767610),(195,127008090284239),(196,6510207053),(197,12483739679),(202,1085496717511090362),(211,16107421726),(212,2951834876848101343246),(213,80273610948643),(217,1612415116274950179),(218,1040445325859299425),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,463918595677175822),(224,91282791774524551043874830),(225,99515601338502),(229,100949475338879192359165966),(232,62871780058454819286016022),(233,62129387085841),(237,16107618358),(238,91282533294887400533901326),(239,1085497264380321852),(242,4193019256106993500825499379167948547329237036),(243,100066833784966),(244,126456253825191),(245,72845713686609483650768993),(247,297140370178357800867191021602),(248,1035951071812124711),(249,16107962464),(250,16107970746),(251,1585333595798167632),(252,29922832695026112912244742),(253,9187564045975429071030),(256,70729761343769472888430623),(257,2292159897098957734867316431249414),(258,132506923434153),(259,9150670557278186897607),(260,8560329705974331482318),(261,123707272421430),(262,1085485721588998279),(264,71032915262005098922950770),(266,123709555400911),(267,896339318646771018263444283420),(271,10994736881380184383498),(273,1116979579207819294),(274,1085496717980688523),(275,1013423176460509199),(276,9187564043223227007144),(277,12987516734271734341686),(278,1932106369059192911),(281,1058472919313989746),(283,490934144315301922),(284,7600896314770914394139),(286,1085496717980704954),(287,1035883995830878224),(288,1058470170803470504),(289,1121528813064659058),(290,1441275038544396384),(291,492767751885736084777139754405417875472412),(292,1121528813870096557),(293,963870386419859479),(294,977397681265098894),(299,106392187430060663352516662),(305,794672),(307,517972787932479526),(310,1121523315238363340),(316,2332724721747607972720089156018202),(318,1121528813870309583),(319,9187564036628304756881),(323,596756922039493366207522234410),(324,1085494518890553458),(329,11807294340549549907986),(330,282266651374322586111426314255),(332,9150593985088062685334),(333,1085497266461548689),(334,102816485367922),(335,1121528813870317737),(336,100617327632498),(337,102816350888050),(338,3357699275819103510550),(339,34458555273569442103345186),(340,1008919572671356954),(343,1121523315909525618),(344,58830449360938),(346,136354139668539),(349,157232243359761),(350,1950106471098531871),(351,75264524642109967228846253),(355,9187564034978701623374),(359,190221619118106),(362,1657439569421631536),(363,616564869989672049215032983666),(364,1080966175754780784),(365,9150404799260976144438),(366,8523364152535823220878),(367,1121528264047124661),(373,175938035605553),(374,2621457),(375,1751918947952836614),(380,62128917176380),(381,15052993577442018517068),(383,5301854234),(390,1080963976328306738),(397,21476810987),(398,75263639076774697095299240),(401,247606446115881701997610811420),(405,2621629),(406,491568),(407,75264635318065312367788238),(412,75264229273503114548084790),(413,75264635367604908268863694),(415,70726625077493882205970487),(416,11807276326700393390094),(417,2621488),(418,1058472920454709362),(420,16107814990),(425,1085497266461343889),(428,1085494518420791410),(433,16107913306),(435,75264635322574959376261330),(436,1013412181410529296),(437,153824579533691591401959556298168133165070),(443,16107430000),(447,50033081147423),(448,1085497266528002164),(451,136902956515442),(452,16617317561419300461217300369379508230),(453,1013396238022090776),(455,16644964472),(457,64685132227683028016971790),(459,127008157278374),(461,32438814498830),(462,1058466323385409650),(464,8892389116448593272946),(465,131952066560054),(466,127008760782983),(467,9187446934790850691186),(468,9150666038282174726175),(470,6510215216),(473,7584096336),(476,12175256455500821782538),(478,986401573326790715),(481,2028377149487147582856308617043978),(482,1085496717511073962),(484,517972787999858726),(486,7505046216381890213544543218491451),(487,8523328107241766830103),(488,12987588814961758109808),(491,9187564045424532250829),(495,113813212414094),(499,5838921759),(501,1540279456911376406),(502,1666451723256750181),(504,132506923270320),(506,15089702383366206349318),(507,596756922482278332102608339058),(508,132505379938449),(509,8671010155020405497970),(510,6774919089568719059797132448415758),(511,1504246261309030414),(512,1504245711217672206),(514,8671010166567828144242),(515,31133529438102815655477258),(516,1040445326933696657),(522,58830448975883),(523,43434400538649),(526,8671010164368804855922),(528,9187514494833447780466),(530,123157785280570),(531,8855419042361449373723),(533,9187523502580377649304),(534,3547184),(536,75264155635160452833616006),(537,1040449724912812182),(543,86445796998760756637524026),(544,1121528264315601077),(545,517946396431958042),(547,8855450567561928638479),(550,1396146124343132175),(551,14363025563),(552,1017933926738837618),(554,1121528814138654798),(555,12618090908207934595091),(556,15089774440959975768070),(557,50180385232885341968700090921890496518),(558,131953878859888),(559,1823976542863245327),(561,118211795902578),(563,120410819158130),(564,14351814606019314769930),(566,120410953375858),(567,38385657297625856647136282735362195487),(568,118211661160562),(569,120410684416114),(570,614090803521236674389132181591),(571,14942272559708702466054),(572,117660227412065),(573,1837523630058758169),(575,6490618679009670944675045876916230),(578,1657386792527921249),(581,1080990366620844054),(584,75264524642103368145567896),(585,75264524637605818181296335),(587,8265105228602035347534),(589,1013396788113293328),(591,279804674938837614119545462806),(592,1121508469750571122),(595,614091105900292572028834799814),(596,50032745373715),(599,216193674915266574),(600,26390359621646),(602,75264487744112722690883698),(603,129207314800782),(608,120411087626393),(612,66196436765371994835509262),(613,616566986015657720641381187614),(614,8265127686122133479455),(617,8855139778499065405454),(618,544983388365463574),(620,212942008510136900825406062598),(621,164713282907300588285135744695686408691735),(623,8265109703064537874528),(625,15033565280),(629,247603725516224686324409581583),(632,8671014676762847412338),(633,594277415293941558730392297503),(635,113),(638,10402127894),(641,136903627546777),(644,15839207605),(645,1121515618656813170),(646,968390482211733654),(647,247725469376626702),(648,53332220018736),(649,972895730905170071),(650,3691397142),(655,8855256894083166822423),(656,1013428677844263113),(659,9187518998982964994201),(664,1053969321498902735),(671,579423646275164632415038210074),(672,12322888965331752706065),(673,510075427069897516046136631318),(674,968389382498361479),(675,2312442301262406305528384630046738),(676,247718872306892822),(677,75264524583556574600618160),(678,1288077327485624345),(682,1121495274805854322),(684,1085464275340501080),(685,424),(686,1121523315506872434),(687,925756),(688,1612416774937829446),(689,569518308734706944349917405206),(690,1117022462577901683),(695,916141522391061676920597569591),(696,129208120270962),(697,15705358563),(698,15436898419),(699,15705333875),(702,1085497260689260625),(705,8892389116448660373618),(706,8265123192968470781974),(709,1117025214175772877),(712,1121520566727778418),(715,3221569574),(716,75264524646616315769307288),(718,8523328109439380889689),(721,32438948806682),(722,2080587798),(723,1777761),(725,1121528813869211697),(727,132504910004400),(728,13282160193960348811304),(729,1058473471284396146),(730,891425031574052344718489354278),(737,8265123232001669980187),(738,409860005374976025),(739,50031738740750),(740,156547503022194906266844687028191852904454),(742,9150670557827942711496),(745,129754990026866),(748,65289410679054060817121415),(753,1058466322848489614),(758,1117021912754921587),(761,119861130453138),(763,1121523864255914168),(764,129207784399021),(768,1080984316354281584),(774,1085494514326577201),(776,3357555140287445311510),(777,1282438506718238419706582565438009349387837466),(779,1657386792527921200),(780,1625818158386462726),(781,6510280784),(782,1504245711217672223),(783,216193674915266577),(784,508963939007725616),(786,75263639076759851607670918),(792,53332220174353),(793,20267163662),(794,136904835916001),(795,8855419053361532370975),(797,428),(799,136903896277145),(800,134705409581170),(801,391843406701387790),(802,124808731189362),(803,134155586912370),(804,134155586650226),(806,124258908258418),(814,16712114290),(816,136905640812658),(817,16443416690),(822,132506655138007),(826,206716307144808),(827,206716307144792),(828,206716307046488),(830,131955220398129),(831,1058470171944542394),(837,355825057190371350),(844,8892127875780408737944),(845,194073399123990),(846,856725237389638850569405161502),(847,9187559539076192723097),(848,32987429421073),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(860,3449143),(861,614090803521236661194993041438),(862,991345),(864,9187564043223428407410),(865,1044962122311057585),(867,1121523865665069209),(869,3186967),(878,3383583),(883,3547423),(885,10552519497145680912398),(889,136903694680178),(890,708163969013848120577982390350),(891,1117025214511456425),(892,136903291977842),(896,5050894460773731803735194545209366),(900,3547439),(904,487304290122605574901487157185215698616354),(905,3383607),(906,1121514518406955189),(908,1794261),(910,3547447),(911,23623114840),(912,436899197472956447),(913,193522167455831),(915,9187446939189165613191),(916,13208332681419566997559),(924,75264635300050911911919730),(926,16107651130),(927,80273610948709),(928,711649014735487006),(929,1035908187906162790),(933,8486470661086043594866),(934,47832447049742),(936,1080944184179867760),(938,936862535235387531),(939,21475762236),(940,3481935),(941,3514703),(943,2080555025),(944,10552519508142810456086),(946,131951999713310),(948,1053922586415644778),(949,3383639),(950,1117015867252736089),(952,1747458235386396716),(953,3514711),(956,6510272537),(957,8043600154838469697559),(958,75264524642104469267742834),(960,3514715),(961,126458267345102),(962,1288077325875011610),(964,1657386792527863825),(967,127243907139973097386860582),(969,247724370334834713),(974,3449191),(975,124807254859944),(976,9150296712870456139806),(977,8043748801118460821618),(979,132506923630768),(980,968390482009923719),(984,1067469673812541582),(986,86446461225688986939031611),(987,7583612942),(989,842271545871089778),(994,41),(995,981902925864427635),(1000,8043708259925788049435),(1001,1017931725836279922),(1005,113648177664750485859344414),(1010,3088737),(1014,355814609682423830),(1015,98968060395688),(1016,136355548889136),(1017,8121024600),(1019,9150666047629634240600),(1020,420),(1021,3579064711049407315982),(1023,21475319837),(1028,17),(1033,1008919576832638991),(1044,10604380190),(1048,1121511768218574962),(1050,74962256289203563610775630),(1057,8043753311868605218931),(1065,1080977170870697999),(1072,9187564043225643262066),(1087,9187564043226247241842),(1090,819735405792378934),(1092,837749804301860922),(1093,124259244089458),(1102,1058473471284658290),(1106,413),(1109,15168348274),(1110,124259109585010),(1112,136904365981810),(1116,132506722181320),(1123,9187564045425673175154),(1143,8523377665534265466995),(1152,986407080079966322),(1156,1080950781652107279),(1157,8855274878243026100282),(1173,986399381619105906),(1182,124259378307186),(1189,9187460451637516640371),(1191,21475319861),(1193,529893348768790964247219265566),(1194,1777873),(1196,9150670554527931367533),(1199,50031738740758),(1200,7674777888648294695046),(1202,9150621011627119288416),(1203,9150621011629736509529),(1205,1121530462734835865),(1207,1288079525166702614),(1208,157235464626198),(1209,770202407363797126),(1211,3547457),(1212,1121520564580032626),(1213,66196141802114400809312278),(1214,3449209),(1216,136903694557298),(1218,559615093345517799776568885302),(1219,119311441690777),(1220,3383599),(1221,927827290380279867),(1223,1585320401054597151),(1224,2892063),(1225,7584096335),(1227,8120967248),(1228,16712081633),(1230,136904365719666),(1232,986407080079450226),(1233,9150620967646654177296),(1235,1099002568590942322),(1237,3481959),(1238,1121515066552057970),(1240,74962256293718162583183475),(1246,136905372737650),(1248,1360143716006101034),(1251,3357573160184251146254),(1254,794704),(1255,2621500),(1261,9150296712869919252510),(1262,136905036890226),(1263,8043712770668483002454),(1266,10551974489564368805902),(1267,8670938105125499658439),(1268,16375980203),(1270,1288079526509109279),(1271,132506923630800),(1273,124256962101362),(1274,1116980126815584272),(1275,7969961830324536705174),(1277,136904768422002),(1278,132506923581642),(1279,1121528263040491673),(1281,900823841806647468),(1282,3514721),(1283,2892097),(1286,1121511768487010418),(1287,8634112156672665083962),(1288,8634112154473641828406),(1289,432),(1293,14905446625006609326090),(1295,1008886590141939808),(1297,1121513968651141234),(1300,1843400),(1302,1085496718383448252),(1303,3481903),(1304,1085494517279621265),(1307,238051180077078),(1308,3579060193707025547295),(1309,1017933924591100018),(1310,67707926540712351242518642),(1311,986406529921523826),(1314,483357),(1316,708176662587380121594640662619),(1317,986406526230118514),(1319,9150593984536427307062),(1320,124257364779122),(1321,3514655),(1325,104576326557677776622018591),(1326,3547153),(1327,1966224),(1333,8670987641972487307402),(1334,1121520564311597170),(1335,3416411),(1336,9187460452737296728210),(1337,8338910223695174844530),(1338,1121525515335155826),(1339,1121528813467664568),(1341,136904768684146),(1348,1035930179346415677),(1350,118211795632242),(1352,1121528813870391501),(1354,68312278770055771986509938),(1355,1035927979517337616),(1356,1121525511442636914),(1357,132505111175335),(1358,9150670557827942449320),(1360,436892599530545169),(1361,3481969),(1362,129206173802669),(1364,75264524642109967430238414),(1365,3449203),(1366,101716705247376),(1370,193520556695629),(1373,579422134970316159343226077299),(1375,8043744285425212391538),(1376,3416435),(1377,1360145915297710094),(1379,4464634540572782411798),(1381,128107534688406),(1385,58827831918618),(1386,170431214968854),(1387,132505379938511),(1388,58827899101210),(1390,129207784136843),(1393,176475307655190),(1394,986407080079573106),(1398,132506923581610),(1399,70729761325728686972256298),(1401,1794248),(1402,1040455772025569414),(1403,517973337956999210),(1404,968387732626915470),(1405,3481963),(1406,9187577550176100221080),(1407,3416427),(1410,1085481323139809415),(1413,65289927034731647728173070),(1414,1085497268072218825),(1418,70730646787462470421659686),(1420,65289927304997658451706002),(1422,1058466323049865370),(1423,517972784979566618),(1424,16107307057),(1425,1121528812259319953),(1428,1117015867454496920),(1430,14161641672),(1433,114363102093451),(1441,123709622509772),(1444,136904298930380),(1446,69823436008529866393845783),(1447,8120967255),(1449,9187564045973415370897),(1450,8671010166567827783815),(1453,123709286916303),(1454,233649442471950),(1455,1121528809977520273),(1457,57181517660198),(1459,113262181187662),(1460,927841589400092687),(1462,1085494518957547689),(1463,1974445),(1464,1121528814205984944),(1467,50033080918045),(1468,1058466322915647686),(1470,136905573990569),(1472,819734300642762767),(1473,120410617782426),(1476,70730683825120790760251596),(1478,1504246261309030431),(1480,65289927304997659861041304),(1481,1085482420772519966),(1483,127007620407462),(1484,1445717610041507888),(1489,1121528813870252208),(1495,1040449725517127830),(1499,129207784562893),(1500,1085494518957400233),(1501,1585333595798102089),(1502,1288061931101593614),(1505,1117005967486885966),(1508,963857191877664907),(1513,114363102478471),(1521,62129655521359),(1523,21475827729),(1525,98967590625448),(1528,1121523315976634537),(1529,1630362445917470779),(1530,136903694655641),(1531,1121523315976364201),(1533,62128917250127),(1536,1121530463808970968),(1538,129758143275051),(1543,616561847416868611005405929655),(1548,1058466323049701515),(1551,136905036882101),(1552,1121528813870317781),(1554,1121528814205984976),(1562,1121528813870252205),(1563,1121528812863619241),(1565,66526963753040),(1567,66528037625944),(1568,1085497266528002136),(1573,1121528813870252237),(1575,1080983763846643791),(1579,794712),(1587,1121528812326559913),(1590,123159933690012),(1592,1121530462130856087),(1593,8892168412026620747834),(1596,118211594018951),(1599,1638557),(1600,129206509478058),(1602,991280),(1606,1085494518957662409),(1608,1121523315976626377),(1610,132506990485703),(1612,9187564043226247192749),(1619,127558852591715),(1620,1085496717980950733),(1622,12765664862997775466522),(1623,6863017555619065610390),(1624,136903694917801),(1627,127008761258150),(1628,1085462078800461854),(1631,1062978719844090062),(1634,1085496717242679497),(1639,119860593516682),(1647,1040450275608092807),(1649,1044962122311057576),(1650,1121523315238314134),(1651,1121523866068074712),(1653,1058470171474780360),(1654,136903762043084),(1655,1121523315976560841),(1656,8560329705974532849870),(1657,136903761952921),(1662,136904768413877),(1666,1121523315305275561),(1668,1121528814138753193),(1669,1085496717980942542),(1670,97318256050320),(1682,136903896277207),(1685,950361788171845811),(1691,1058470170803519626),(1693,8855364996965891448886),(1695,9187559539076260004040),(1697,136905641001160),(1699,9187523510829668040857),(1700,136904835915995),(1706,132506923376816),(1707,8855419025868774957083),(1712,14564286664),(1720,1058460275534569670),(1723,132506923507916),(1727,1008925627905581208),(1736,1121523315305160857),(1741,1121530463137489065),(1744,936862535436583047),(1747,6715299469140554866704),(1749,16711950553),(1750,1085487371528036553),(1754,136903694680245),(1757,136905574121681),(1761,15101206735),(1762,132505849700559),(1775,968387729405624455),(1776,132506923434160),(1777,8043600130098720235574),(1779,1747451634491203618),(1782,1819509228529131554),(1783,819754099772031030),(1786,981904030141407378),(1792,7637771781922016583734),(1804,1040449725651321031),(1807,8523413693780991590534),(1808,1058470171944542378),(1811,9003020034147788226716),(1818,2621553),(1820,1058466322848104590),(1823,1062978719843827884),(1828,8671005666816961405067),(1830,1396179110363324454),(1835,124806650757288),(1836,98967590600871),(1844,1396179110363324438),(1850,810742502202212376),(1851,1053941280395296874),(1854,1035941176207327271),(1860,9187564043226314096808),(1866,1053944579600334891),(1871,1008905284121591904),(1874,1843405),(1876,7896044219949998620695),(1877,963870386016215063),(1878,8486186851288941322263),(1879,1035926881885814886),(1882,1117019163639873575),(1884,481935191867383825),(1889,12322888959833657655327),(1890,1396163716931960863),(1912,1040445877024596103),(1914,113813010571345),(1915,1058470170803527819),(1922,8486213926214093299735),(1923,1085496716705767594),(1926,1121528813870317752),(1930,1085496718316142761),(1935,100065222246449),(1939,1693419988130340967),(1945,1396179110094872614),(1951,1121530463137374361),(1953,1080962878159519856),(1954,111829881506892948957519927),(1962,98967926169768),(1964,13208386729564038815799),(1968,1080990366620844071),(1970,1080992565912535083),(1971,927843788423381007),(1972,1085496712611577990),(1975,1080990366620327975),(1976,9150422813660022513722),(1977,136903694672053),(1984,1085496717980680364),(1990,86447051521488347440865294),(1993,8523373161384681005198),(2005,8560329700476840362167),(2006,166033839439910),(2011,92487031332919954129707026),(2012,120410953367702),(2013,203417369329699),(2015,129758144315435),(2016,1013396787307986972),(2017,9150670554528199868616),(2020,7600743172038122463310),(2023,1008893738242277392),(2026,837756952401887248),(2035,927827844632526872),(2039,8855419053355559501905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc0bd8e3510a5 0x27408640af914a 0x87600981750032 0xb6462802d1251) (w 0x294c0c0806f012d 0x6410e84790c76 0x24a2138c0130002 0x60413884f7088e)) (q (w 0x2740bd863b14a6 0x9c600981750032 0x5d400c809d027d 0x660098271043a) (w 0x276685856113dd 0x5d63318da11f85 0x173207ec0fd0031 0x3ee210ec5fd198a))) (q (q (w 0x1c8c47b427188da 0x9c404f811b033e 0x36c481818101a2 0x169417f878714a6) (w 0x46e0bd88a50c76 0x11b409781b908a1 0x3eda097ca3b00b2 0x117c5698ad90e1e)) (q (w 0xe445789450507 0x3c431d8a530302 0x15cc097809f0b4a 0x6e201cc2c3032a) (w 0x5d6326864702ea 0x3f0c1b88523143d 0x10f4207817508ce 0xaec03780390182)))) (q (q (q (w 0x169452980e70302 0x28ec097809f0c76 0x46c02c81950ae6 0x169406d82708073) (w 0x43601c810c8183 0x250208dc06f096d 0x46c27b88a70506 0x30404f80f1021a)) (q (w 0x18ec2d28a530302 0x407e82c30072 0xe600c8013004a 0x2b9446d84c7187d) (w 0x22cc07c809f028a 0x9400088df11ae 0x15c45e400181b6 0x22fc4418b4f00e2))) (q (q (w 0x27c125878501e2 0x5ec00082b504e2 0x229439780250032 0x294c0c0801701b6) (w 0x4c01c85a50c76 0x11b451e821c8003 0x664c389f68027 0x960bb813112f5)) (q (w 0x1e9a01cc4ef0429 0x42db807182c2 0x36ec33383f88183 0x30841ad40fd93de) (w 0xf94625410d99da 0x4360008c91021a 0x2aa45d18aad1e19 0x46e2db8209057e))))) (q (q (q (q (w 0x30d45d18a9b04f5 0x15dc086811a825f 0x3a22086c0010182 0x30d4090822919fa) (w 0x139c61041218b6e 0x16dc09083f90412 0x3042bb810d0243 0xe5c45c40c18002)) (q (w 0x16dc53d812f021b 0x4be2db865d1b76 0x1a0a0cacc370ef9 0x32ba104c66105ca) (w 0x30409742158c82 0x5845d1412f8002 0x123c43042718002 0x304097827107f2))) (q (q (w 0x4be52f80c18002 0x23fc453893304f1 0x2142138cfef084e 0x233452285c51fce) (w 0x9c67f782710832 0x16f40bd8c7f0345 0x9c469d85270002 0x9e600080c1025e)) (q (w 0x204c13dc26b02d5 0xa0e49485c302f6 0x127c2e380170405 0x9e41414203917a) (w 0x1c8439e42798182 0xa4604f8fef0517 0x234c47b89ed1229 0x9e431d8a530522)))) (q (q (q (w 0x9ec49442798182 0x7ca13dc8130b86 0x30413c84c718ae 0x25bc1c4871e84f3) (w 0x1fc04286dd140a 0x20cc0b5872f0e6e 0x23e4466888d0fa2 0x5ec20c826b1c6a)) (q (w 0x149c7f78637052f 0x3040bd827b0002 0x199c477835b07aa 0xad600082790d02) (w 0x24a2138c2711a75 0x248c47b89150406 0x9c4101c8d31132 0x4be09780c1056a))) (q (q (w 0x3fbc31b841f052d 0x13d4060817b04f6 0x20e2097c001025e 0x39c344829105c6) (w 0x27c31d8a530ec2 0x131c62b87b484e3 0x294c0bd873d04e2 0xf3446942718c76)) (q (w 0x2aac34082910c9e 0x9ee138809f0ff2 0x131c02380f90b09 0x4bc04f827104f6) (w 0x4be060800104f2 0x236c417836b17f5 0x31c2138c08b11aa 0xd7442184c30cce)))))) (q (q (q (q (q (w 0x27b4371875907fe 0x149c24c858104e2 0x1882138cc4f0116 0x9c613888ff04d6) (w 0x25dc3738e351f19 0x9e60458b8d0eba 0x28143b08389131d 0x1cdc03f80850dba)) (q (w 0x9ac71a816b0e5e 0x23fc44687d11066 0xd6c1ae83d504f2 0x167c34086671086) (w 0x23bc0bd82710af6 0x3efc4e342718a4e 0x6a413586050756 0x170c4948e9f0a7e))) (q (q (w 0x204c46988f7122a 0x5ec6828f7304e2 0x109c42987fa84e3 0x1e444bb8e3502f6) (w 0x301213cc4c7131e 0x6a413589c70c06 0x24a44098ced0a7e 0x234c47b89150b86)) (q (w 0x6a60bd827104f2 0x23d43e886130b91 0x128c24e8b8d1f76 0xfb43ad817b0c36) (w 0x3c407b87f91556 0x27c31d8a530ec2 0x3c62c081a903e6 0x4bc07889cd0405)))) (q (q (q (w 0xd0a078c0c10002 0x242c466412f84e6 0xa4390809e8353 0x6a67f781a90407) (w 0x2472138c3b311b5 0x6a413884f70406 0x30606080f10506 0xbbc078c3650c39)) (q (w 0x2ad405080cd0f72 0x1e1c529875b15fe 0x18ec1d8812d0952 0x233450788d9114a) (w 0x23f2050c88711ae 0x23ec47c888d03de 0xbfc0d4c0010cde 0x183c68580a10296))) (q (q (w 0x27446c40a18aea 0x1fe420983b10f3a 0x3d9c1b089cd037e 0x1c840bd88d7119a) (w 0x3040508029013e 0x342c09d891a813b 0x2254468860f0cde 0x2bfc48c8575122e)) (q (w 0x2740608001025a 0xb8c29d84a08143 0x22c41b8a530dd6 0x27c2b180e70c76) (w 0xe9a0a5c8f50052 0x18ac31685ff0b82 0x51c0a18406837f 0x446088874a8287))))) (q (q (q (q (w 0x30404e80a10295 0xdfc39e409d8002 0x1f1418b84ea8143 0x20cc3ab894f01ba) (w 0x257c2e3872f13fe 0x23e447f888d114a 0x274000873d0142 0x284145809e8143)) (q (w 0x27604e8363013a 0x62c04e85c30551 0x97c20983ac813b 0x42db87a713de) (w 0x3066488af28143 0x48408d40dd8aee 0x42bb80dd0237 0x366c11440a18142))) (q (q (w 0x51e360865d0486 0x27439e80010142 0xd742638faa8143 0x1d743c88b8d131e) (w 0x52c38481c08297 0x1e9c4f7825f0826 0x16dc06e808b0bfa 0x1c42bb811a81bb)) (q (w 0x27406e811b8b6e 0x349404940dd8002 0x404e80dd0236 0xb4c2198af281bb) (w 0x274692868905a2 0x404e8d490002 0x52e29684d28237 0x2c84420819905b1)))) (q (q (q (w 0x4a41a0854d0396 0x2294397817b0116 0x1c2431d875b14a6 0x374050809f1426) (w 0x1d5a08dc11b05fe 0x23fc452872f077a 0x27406e811b0383 0x264c0a540dd8142)) (q (w 0x37400081470116 0x144208dc09d0142 0x131c135852d1316 0x46c0a388ff0aba) (w 0x27400080a101ba 0x3763c1827e8143 0x3b0c07b845905f5 0x97c06e809f18ae))) (q (q (w 0x10b40c480b1101a 0x235417f81291012 0x18ec3ad8a13110e 0xfc206ec00111ae) (w 0x8f45768f810476 0x98418a82468237 0x5b43ff8aff04ca 0x2294397812d0736)) (q (w 0x15d408d860f0a5a 0xbea06ec08b01ba 0x52e2968c5710b2 0x2720f7c2fb18ad) (w 0x24ea06ec0a101ba 0x38c23f420389ee 0x99413089331082 0x4a4319839b04d6))))))) (q (q (q (q (q (q (w 0x1c2434f808b05fe 0x44528a130e5e 0x38e05080dd0e7a 0x18ec3ad81cb001d) (w 0xfd449981ee8397 0x3c0c081cb01ee 0x72e31d8a530312 0x264c499818903dd)) (q (w 0x72c0438081024a 0x18ec3b9836108ae 0x1fe43ce81b30406 0x37439e80e3013e) (w 0x3f9c11c40818142 0x5ec007818101ce 0x2024408863b14a6 0x15d408d81a8810f))) (q (q (w 0x23340e0860f119a 0x206050809d0102 0x31cc0df85731161 0x236c209841b101a) (w 0x11b441884c900d6 0xb8c29484a080d7 0x1ac04f809b1d52 0x141c0bd888711ae)) (q (w 0x349419d406b8116 0x240204dc46d0cba 0x45c312868b06ba 0x292c5c183ab01b6) (w 0x376236817b0a3a 0x56c300852b0e4d 0x132406e809b09e6 0x22c23681110842)))) (q (q (q (w 0x6240a540dd80d6 0x4dc07b81b307ea 0x1fe417f81290f3a 0x403580dd013e) (w 0x1ae04e80810142 0x11b432e8d25065d 0xb5a071c00101bb 0x2bcc2aa850105c2)) (q (w 0x15cc1008a6d16be 0x446681630126 0x20407188091022 0xd24050806b013a) (w 0x1334469406b80d6 0x1ae035809d11ee 0x16dc07e85770241 0x276035818a8103))) (q (q (w 0x36c0e6844b0e01 0xdcc672859b0976 0x130426140a18b7a 0x118470c40e381b2) (w 0x3962073c4bf0986 0x264401240f783c6 0x61c27382dc804b 0x1c7c34d8f928223)) (q (w 0x36c0c384c7091e 0xc208bc46d175e 0x133c0124031839a 0x240a012c3c70e46) (w 0x2db427841219f92 0x261c073414b8b72 0x52e2b8814a81cf 0x6020adc41f1399))))) (q (q (q (q (w 0x294c05982ad052a 0x18ec5698ad90b4a 0x5ee2ba811a82c7 0x13c117810f1435) (w 0x3d40be8123027a 0x144c00c404f81de 0x661ad836d130e 0x2bcc2fe8c9516f1)) (q (w 0x104c0ca418b9b8a 0x315c4e684c7149e 0x28fc58641a9917a 0x15cc5f985f115e6) (w 0x4b457f80c70ace 0x131c0c389668367 0x4464a58110837f 0x7064ce8d2b1161))) (q (q (w 0xa20e5c67911bd 0x350c34241ef818e 0x3d142b842018b7a 0x370c29842038ace) (w 0xc61ae8030845f 0x55c13782b30379 0x4bc33a89cf02b6 0x1f8c26b84dd0686)) (q (w 0x21944528c3f0e5e 0x21e443e85a110ee 0x55e00088751102 0x168433c822d0fd1) (w 0x55e08f815682b7 0x3dc40e587e50e3d 0x74c40688d30326 0x235c46f85a111a6)))) (q (q (q (w 0x11720c9c8db02ae 0x74e52f81cb831e 0x27d2116c1570d7a 0x1cbc09587ff04ea) (w 0x25240c98157114a 0x15f40fb4157845a 0xfe410e4193899e 0x55a009c01308da)) (q (w 0x14940094157823e 0x1ca401780138052 0x240c16187f90f3a 0x81e103840e83ef) (w 0x5b43b283191f81 0x44358157023e 0x8e60cb8802845b 0xc6c0c886bd08b9))) (q (q (w 0x8b40ab88a50e5e 0x1ffc0c88862845b 0x237c0ab88a50e5e 0x55e11680011102) (w 0xcda06ec0dd0051 0x33b469f422d8586 0x13dc1bb423b9296 0x15e431c423d845a)) (q (w 0x75c5b142438afe 0x38e404a8b1c848f 0x9be05982c8812b 0x9c61f78bb708a9) (w 0x6161f7818508a9 0x77a0bdc17b0479 0x91c196892504be 0x27742b3859f0626)))))) (q (q (q (q (q (w 0x8f42fe811b00e2 0x26f20efc17b02ae 0x77c11e815702f6 0xc6c503819282af) (w 0x77e502819282f7 0x69c0e58b210fe1 0xe3c35e815700a6 0x72e3ff886280a7)) (q (w 0x18a029c11f00a5 0x33cc5fa42478a46 0x9d66a4842a84e7 0x2bca13ccbb704d9) (w 0x55c0298ced0142 0x23bc59683668143 0xd9a13dc66919da 0x23bc1ad86670912))) (q (q (w 0x32c41ad427f99da 0x804344428399da 0x159c050420199e6 0x2860ab80530182) (w 0x3062df8cf117e1 0x19fc0608d4919c5 0x3060ab80530586 0x395c13985a704e9)) (q (w 0x14a405080c10586 0xc3213ac05302ae 0x18e43278b7d19e6 0x1fe4555873d051a) (w 0x1a0a145c0530586 0x16f43278681063a 0x7241468af30c72 0xa2c55582750e7a)))) (q (q (q (w 0xbc06085670ff2 0x55c16185290142 0x12140e940a180a6 0x180c6768ce70b3e) (w 0x32fc45287c30be2 0x9ac30b40c184f2 0x9cc28f851484eb 0x338c2cf82751e86)) (q (w 0x9ce45287c30586 0x16542c981fd0bed 0xa3439e42798b7e 0x180c13c85f104e6) (w 0xbc0ab80531c7e 0x350c4f442738586 0x338c2f483e10b7a 0x7240e286050482))) (q (q (w 0x8b416180c104e6 0x306050805302ae 0x8b628485a71b69 0xa0a139c27b0c06) (w 0x1a5213dcced11de 0xa3431c864f1406 0x9ec1aa86030e7a 0x1fe455582731cae)) (q (w 0x9ce2b3815700a6 0xd9c34a8d611549 0x18f431c844b0c9e 0x9fc39e8355051a) (w 0x1fe41398aab0c0a 0x9ce2b3805302ae 0xbc39e820306c5 0x284060815704e6))))) (q (q (q (q (w 0x7cc3fc8aab0586 0x131c30d84e28143 0x3f42098aad1e1a 0x16dc5b787a713de) (w 0x2860ab80530142 0x3063fc8aab0add 0x3f672c8cb71451 0x3f433486350d01)) (q (w 0x3f62998b4904f2 0x3f40e2863519c5 0x71629180a081fb 0x16f4340864f0181) (w 0x2d2413f802f1452 0x14c05080fd0ace 0x14cc0e282c302ae 0xb9411440a18142))) (q (q (w 0x3066798f0d1b22 0xb0c0ab8a7500a5 0x29ac1ad40538142 0x60a005c00b02b2) (w 0x38d44a040a1835e 0x55e27b894081fb 0x5661bc83df04d9 0xc4c4ee85f117c5)) (q (w 0x74c43e418385f2 0x21ba0e2c00109ee 0x74e43a887d0306 0x3ea018c03101a9) (w 0x1abc2ac86cb099e 0x5b4642831704be 0x1c74162801d0002 0x8f414685151426)))) (q (q (q (w 0x176c1798514803b 0x14b40f5815101b6 0x17c429c801910de 0x4cc2d78847005e) (w 0xc6426787a104be 0x315c0958aff0626 0x2204161812d02da 0x14c435887510f6)) (q (w 0x201200cc23d0002 0x645f387ff1f82 0x21ac44088a50e5e 0x75c79940198002) (w 0x221c46a88d70646 0x39340c78a9681ab 0x202400c82c301aa 0x984509871d02da))) (q (q (w 0x3560b78c8504ca 0x3ee017852d03c9 0x11dc07d8c8d18fd 0x75412781bd0886) (w 0xa347268243035a 0x3542c08fd5062a 0x202400c860f0586 0x22943f1863b140a)) (q (w 0x1fe45558a130e3a 0x5b4642826504c2 0x3560298577047a 0x7c06180c915ed) (w 0x283c58a80b3050a 0xb2416288d511b2 0x14c54481d71c9a 0x1c740b6823d0c1e)))))))) (q (q (q (q (q (q (q (w 0x9840968aff1426 0x2132064cc8504ca 0x23e44388d5011e 0x216442480b10039) (w 0xc6418a8e69163e 0x13742ce8b67011e 0x156419f84e109ae 0x14c06a82450192)) (q (w 0x1cbc31d8a0502da 0x8f4509871d114a 0x3214132826104be 0xbc0638034803b) (w 0x8f41618c57099e 0x3f3c063c0530ae6 0x32600e88090032 0x20a06ac2c303dd))) (q (q (w 0x23dc6f38ac301e6 0x2264491892703e2 0x32406a802f169e 0x321402982c30ae6) (w 0xc54509871d0e12 0x64404801d1faa 0x329c5f940c982da 0x28c4316881d072a)) (q (w 0x4cc63f85f10b72 0x640298fd50192 0x97c0968aff1012 0x8f40b68313190a) (w 0x379c0418ac28193 0x47405981b1055a 0xb24162857b011e 0x75c3c78b670896)))) (q (q (q (w 0x2a240638145152a 0x5b43fc80530ae6 0x1c2431d8a050f02 0x9941308a130e3a) (w 0x137426b84c7190a 0x9145a7802f18ae 0x8f4452872f0192 0x85a041c01d0586)) (q (w 0x23c18c885d0366 0x16740998b670be2 0x135c26e802f0106 0x3241228c57169e) (w 0x9841328313003a 0x28143978aff04be 0x22940968c8502da 0x8f402982c30c76))) (q (q (w 0x6440489f4803b 0x1cbc0e5816f003a 0x7600e88df114a 0x20e00e83690031) (w 0x20c3ff81910471 0x229439788090032 0x169c1634019803a 0x20e1428322803b)) (q (w 0x23e16384c70849 0xae41c387151445 0x31e4ce81c1056e 0xb1411a82650105) (w 0x284c38e816d0256 0x84c13089c08107 0x20c18f87108193 0x183c507816d0256))))) (q (q (q (q (w 0x2354443866f047a 0x3243fc879d03ae 0x235c00c8a130e12 0x1ce206ac05311b2) (w 0x15cc06a865d0b4e 0x3ce00c80530586 0x7f41008ced0921 0x3a243618607053e)) (q (w 0x3ee2db859503f6 0x47630d85ab0255 0x9f404dc09b0051 0x29ec263811c828b) (w 0x3cc2db80fb0aee 0x8f402982c311a6 0x63c03340f38032 0x216c18a825300f6))) (q (q (w 0x4ac0eb81d51036 0x393440487ff02da 0x1c24452872f16de 0x90c509871d0dce) (w 0x8f43fc8aab051a 0x15cc063801901e6 0x1ee00c80530586 0x4ac122860d102d)) (q (w 0x29ec2638809023a 0x1ec2db80fb0aee 0x14c16188a50e5e 0x432029c019047a) (w 0x16dc53d8ec5039a 0x1ee1618145005e 0x5b440d819d1511 0x14c72682ed03ae)))) (q (q (q (w 0x284c38e88a50e5e 0x6411e89bd01aa 0x3042cc40d580a6 0x3542db8a911692) (w 0x8f45b782c300a6 0xd5445c40198032 0x1c74018806c80a7 0xc631d87731426)) (q (w 0x2bca036c0110969 0x28a2060c57719de 0x8c51440d59296 0x6410588b28047) (w 0x4361eb845481e7 0x126a0d9cbbd1049 0x211a0dec0011012 0x1cbc43581bd0ffe))) (q (q (w 0x81a0dec001114a 0x25c04f8c3b0826 0x21d400c88691102 0x72e00081c5037a) (w 0x40c0e580911051 0x21a444081bd10ea 0x176a0e5c0010032 0x104c5e983ab12b2)) (q (w 0x25c582809f1876 0x21d4081812d15fe 0x21a444081c5037a 0x72c43d82190032) (w 0x77204bc00110d6 0x72c04b806f0122 0x1c240de88750206 0x6443488811426)))))) (q (q (q (q (q (w 0x202440540918002 0x40e00c818f012f 0x40c0e2c7ff1095 0x229439780191166) (w 0x24604883350122 0x40e0008881036a 0x408181bd10e9 0x23240da88bc8207)) (q (w 0x40a048c0910032 0xcd40798091066a 0x296c1b140918206 0xc5c17b80488207) (w 0x157c65680ad062a 0x21e4439874104d6 0xeac1f6810310fa 0x4b469b8a6f1582))) (q (q (w 0x2edc11d809f1c92 0x19fc0488337004e 0x26b2024c73d0aea 0x24a416c8a990b4e) (w 0xcdc16f804909ee 0x102404c40ad8122 0x1641e38af30bc6 0x320421889728207)) (q (w 0x40c13681110782 0x6d6237891c8223 0x229c499887d1252 0x9c081873d09ee) (w 0x6f60568091066e 0xf2c13681b914e5 0x29b400582410782 0x15c42028bf719de)))) (q (q (q (w 0xcdc01380ad037a 0x157c052400b8122 0x1d544ee81bb0626 0xe64166805b0c0a) (w 0x1bcc0858981135a 0x25ac7528b4914f6 0x9c16f865d01c2 0x124048800b066e)) (q (w 0x2e00580910046 0x24cc49d813b1281 0x2bfc38480a109ee 0x244337812d1426) (w 0x50a011c73d0016 0x58c2cb8315062e 0x1cfc135855f0432 0x1da444487430356))) (q (q (w 0x6402c8a3b0c02 0x1262b98091004e 0x13dc7b284270b45 0x1cf42b9899d0502) (w 0x2c19b80910092 0x242011c1a70046 0x24cc0da40498182 0x1cf40f9804909ee)) (q (w 0x12650987090142 0x58c21380590c01 0x12439e84f71282 0x6450987090142) (w 0x2c0118091004e 0x11cc37c4023866e 0x6e432440498542 0x9c02c80490376))))) (q (q (q (q (w 0x25540a740498cba 0xb3437989fb0b1e 0x16e02488b10df2 0xb62011c023034d) (w 0x247475c881f033a 0x2944a0875100b2 0x24419b802711b6 0x69c27b80230016)) (q (w 0x2442ba82710017 0x244047800a8047 0x315c493408f87de 0x7400540a5898e) (w 0x249200ec3ef0122 0x7449188990276 0x19bc0968aff014a 0x2c16380230c1e))) (q (q (w 0x7604783ef0122 0xec2c982d10bed 0x16dc0c585290aee 0xee1f7810c8047) (w 0x8c047cdad1171 0x8e2db83ef058e 0x2c19b8091003a 0x2440c2800a803b)) (q (w 0x3fc56b814e814b 0x2942b988b1127a 0x9c1f782c70092 0x1260058091066e) (w 0xe8446340a5803a 0x36b42438c0e815b 0xfbc163805b13f6 0xcdc0a3827d0b6e)))) (q (q (q (w 0x24400580a5015a 0x124c0a0401d803a 0x258202dc02307de 0x2d2401e83df014e) (w 0xfbc16380d50a96 0x2c00e805b0872 0x8c0488337004e 0x8e0058091066e)) (q (w 0x2f2410a403d8092 0xb840f08d9b0132 0x1ec411480a71772 0x1b043638b4907c6) (w 0x6546128ba310fe 0xf42db827d1932 0x24419b80270046 0x2e005801d0872))) (q (q (w 0x13dc1d1401d866a 0x2e00580238032 0x22e2013c1850121 0x159c2b982870b6e) (w 0xfbc0498047018e 0x230c74a88b30122 0x7400580270032 0xcb40cb8f1e8017)) (q (w 0x21a200ec84b0632 0x9e0058019013a 0x9c005806b034d 0x6ca011c1f50046) (w 0x1562013c54d0116 0x97c0ce88750f42 0x8c0cc88810256 0x4414403d8002))))))) (q (q (q (q (q (q (w 0x67c43a403d807a 0xf452288468093 0x272000c00110d6 0x1a8402b403d8016) (w 0x22cc4258319026e 0x29da02bc19b0032 0xf427f805705c6 0x8a02bc0230002)) (q (w 0x1dea02dc4ed0282 0x6445988b713da 0x14dc375406b8016 0x15c035805b0116) (w 0x2c03a863b14a6 0xf42918001007a 0x1bd4113808680b7 0x1ae31d8a530016))) (q (q (w 0x9c2a6838b0735 0x1ac31d8a530116 0x15c31d8a53087e 0x16c04f803d0016) (w 0x46c09d887a804f 0x21ac33780230c1e 0x2bfc43c887710ca 0x26c01ec575025a)) (q (w 0x8c00080270016 0x9c01e800080af 0x132c579869c807b 0x2e4c5af827716a6) (w 0x2c03381c90c12 0x201443580010046 0x27c43c886f0a82 0x156c3ac812d14de)))) (q (q (q (w 0x15e005802700ae 0x15c43a803d1379 0xf60008023004e 0x30d202bc5370341) (w 0xf401180671726 0x30d2000c0270002 0x16dc0338a7b12aa 0x1cbc0c781c4804f)) (q (w 0x400c88b3114a 0x265a01ec001066a 0x22dc464880b0836 0xcd40058019117a) (w 0x3ca01ec001007a 0xf6000803d066a 0xcb202dc18d0001 0x1a42ee83d9046e))) (q (q (w 0x28444618e9517e6 0x2bec3e2894f0236 0x15d4452855b0e5e 0x220c459866f0c1e) (w 0x64011803d117e 0x9245cb8a2c80d3 0x8a40f38577186a 0xb042db8d911a8e)) (q (w 0x640238f0d1802 0x1a42db85990046 0x640238023007a 0x9a420d803280d3) (w 0x130c405835d00fa 0x27c0c78cdf0226 0x2c45b8047117a 0x54c55d40338032))))) (q (q (q (q (w 0x2d7c2ba80ed1f02 0x1344318880b0102 0x16c41680330932 0x22dc0348005000e) (w 0x6440058019117a 0xcd401e80010046 0x6445980cf0002 0x315a002c001066a)) (q (w 0x16e0258033949e 0x212c00c8a451165 0x2a6419c807080d3 0x6430785fd045a) (w 0x8e01e80050046 0x26744ee82b90381 0x2bbc15885f10ace 0x230c1d88005007a))) (q (q (w 0x3a5400c800b116e 0x22f429688bb0046 0x1600c80690032 0x400281910039) (w 0x419a80191166 0x162f988b08003 0x2005c2f10001 0xc940004019853a)) (q (w 0x8e1108000803b 0x201ec7bb0001 0x59c000406982d2 0x1c6188800080d7) (w 0x87a03ac3290001 0xcc4000407d8016 0x2461998000810f 0x204cc30b0001)))) (q (q (q (w 0xc0c000409d861e 0x2961828000813f 0x2053c2a30001 0xc2400040ad864e) (w 0x31e49580008183 0x2067c9790001 0x17b400040d5930a 0x3b660f800081c3)) (q (w 0x2079cc190001 0x294400040ff941a 0x4360aa80008217 0xa9a089cef70001) (w 0x1e7c000411b8016 0x4ee2fc8000826f 0x20a0c00b0d61 0x89400041438fa6))) (q (q (w 0x10e0218000828f 0xa4a000c1070001 0x2c02741078016 0x54e0058546809f) (w 0x18f2005c00b0105 0x3bc05980b51422 0x2204267815a8107 0x2ce43e886f10f2)) (q (w 0x28e07280a3116d 0x220205acb4f1205 0x14644584155990a 0x60400b85a482b7) (w 0x1d0a0b1c63b14a6 0x70a0b3c06b00d2 0x2482034c06b00d2 0x3c1428a41699492)))))) (q (q (q (q (q (w 0x6163fc86b9058a 0x69c27b83a90111 0x3c0278180831b 0x63e1408070809f) (w 0x38e411d8ec5005d 0x13c0378853176e 0x18ec3fc8a530d72 0x21f4453818d0aea)) (q (w 0x13dc7b0893b118a 0xc7c061418d8ba2 0x5b4132808301ea 0x84005812b0916) (w 0x250409682671582 0x231449d8f61031a 0x13dc453893310fa 0x17f405285648017))) (q (q (w 0x636005857515da 0x1e9432985b10ce9 0x315c23481f909ba 0x175c2ed823f00a2) (w 0x6042f8808301ca 0x94c1278565001e 0x321449c831304c2 0x7540e78be7139e)) (q (w 0x294c0d68eb503ae 0x22943f1872f0c76 0x1fe4555855b15f6 0xb14147845e8323) (w 0x228c4988ded032b 0x84208888c832f 0xac41ae857b0756 0x65c2b482670792)))) (q (q (q (w 0x48c4e0806f0116 0x1ae4799855b145e 0x15ec06141978ff2 0x20c07a82650792) (w 0x294c007813d009e 0x1ae47998aab0c76 0x4aa027c1af0ff2 0x13e027813d84a2)) (q (w 0x117c12e4197832e 0xa3c6f680f50186 0xb1464281ed0592 0x24bc49f89391d5e) (w 0x6447998197113e 0x156c517860f16de 0x15920c8c7f90d72 0x1cbc57b85f10656))) (q (q (w 0x93c21641a1914a 0x1c3408386388357 0x7c06180030ca6 0x1cbc128800f0106) (w 0x220c3fc8aab114a 0x16a42c688c30436 0x284c45f81ab0b12 0x23042ad89ab1422)) (q (w 0x232446181a1085a 0x41e50981911182 0xb14189820f031d 0x21ec0b681d70342) (w 0x1ae4083887910d2 0x636005818d0ff2 0x2bcc095825f1aa9 0x23f20c7c2711a16))))) (q (q (q (q (w 0x64640e8e771646 0x17c44468353100d 0x99c57b857b0042 0x1e412f81911eb2) (w 0x75c09189c10116 0x26ac51781d7009e 0xb9c020404f8ab6 0x105c07c883d005e)) (q (w 0x206c59188fb0252 0x2dbc0278eaf14ba 0xbbc3b840419426 0x2bdc15881d907b2) (w 0x13e2ad8a2f04ba 0x99c2da83650c31 0x994130804f049e 0x22c09580b1082a))) (q (q (w 0x230c04982ff0252 0x220c46080471422 0x26ac337860f0082 0x2dbc65c40418ab6) (w 0x634337818f0082 0x1c2020c00b0aea 0x13e5f587ef0656 0x32146f384690591)) (q (w 0x1ae447c888d1e66 0x63603f808b0ff2 0x63e050893708b5 0x165a0c8ce351275) (w 0x2d742ad41a183ae 0x1042fe80ec835b 0x11141c041af8016 0x34c0b98d0d0c9e)))) (q (q (q (w 0x7457685fd07e2 0x71c2ba81af127e 0x6820d7c00b0082 0x2bb41f8820f04be) (w 0x1042ba81af003a 0x325408a41af8016 0x9640b9806f16d2 0x83c076825f0cd6)) (q (w 0x2bb42fe83f101a6 0x6bc2ad8a2f003a 0x34e00580410aea 0x84c10d81cf0785) (w 0x28bc0d6825b001e 0x66442d41af8ab6 0x394234883d026a 0x18ec529800f0302))) (q (q (w 0x94c0ca4135913e 0x37b46f3881b026a 0x49c04941359012 0x24c642893e8127) (w 0x1e447d881b087a 0xaac0d7806f0116 0x24e409a892f113e 0xaac44f892f10f2)) (q (w 0x1fe435c800b0082 0xa04162407981a6 0x1ae40d0820f00e2 0x24e00e81d70ff2) (w 0x84147801f0185 0x21ec13382c50592 0x9940cb886510ee 0xaac03c81d70126))))))))) (q (q (q (q (q (q (q (q (w 0x34c3fc86b90082 0x84c041840680f3 0x6b412d800f0436 0x1fe4555855b145e) (w 0x17740d582668127 0x103420783ab06ba 0x1bc5b48b81087a 0x2bec50982ab0126)) (q (w 0x21a446088bf0ab6 0x1632049c8c31422 0x10540878407003e 0x294c00781810106) (w 0x2aac2ad89ab0c76 0x842c640838ff2 0x37b4041825304a2 0x2844461809304c2))) (q (q (w 0x220c45f88c110d2 0x34c2ad89ab00f2 0x2e02082ab0016 0x3254207806f0359) (w 0x125412f835b15ae 0xfc428d83e1199e 0x27f410780c10d2a 0x15d457685fd028e)) (q (w 0x38846ef81b68083 0x2b745db823b00d6 0x4bc0c7406b8aea 0x5b479986bd04d6) (w 0x6440eb806b0752 0x28bc452872f02c6 0x36c3fc86b90ab6 0x169407c802f01de)))) (q (q (q (w 0x18ec529818100de 0x1ae00581310082 0x3eb43ab823100f9 0x214c446845f0df6) (w 0x60403f806b1cfa 0x294c3978a2f01de 0x18ec452855b0b4a 0x2c09882ff0082)) (q (w 0xc6c43e406b8ba2 0x1ac452872f1c6a 0x2c02081da80d7 0xb3c4ef404180d6) (w 0x103420781670756 0x206c0c8843d041a 0x99a035c13111f6 0x75c0cb40218042))) (q (q (w 0x604017806f00d6 0x4c43c282bb05fe 0x284c37388a50e5e 0x82035c63b0f02) (w 0x43a03cc1d7027a 0xb14164828f003e 0x3ccc03c825b1bda 0x86c509871d0e12)) (q (w 0x21ec0eb82670042 0x1ac43c886510ee 0x1a2010c0410016 0x10341e98af306e2) (w 0x41c599858b081e 0x13dc46282c7087a 0x22dc15d880b008e 0x4c40c0806f05fe))))) (q (q (q (q (w 0x10450986e70016 0x23fa005c02110d2 0x36c017808d1c6a 0x22c03785a50f0a) (w 0x284c37388a50e5e 0x1060ac89b08043 0x10441dc835d0549 0xac42eb83ab07b2)) (q (w 0x742034c12d15fe 0x1ae45287c305aa 0x1a40fc82850a29 0x1fc03780d70e9e) (w 0x9540be808b010a 0x2dc28a4069839e 0x95403585f500d2 0x1c2405080ab04a6))) (q (q (w 0x24a2034c17d1426 0x6e6ab801b033a 0xea46778af3123a 0x10401780691212) (w 0x22c03785770b02 0x5f450987090142 0x2bc07e800b0042 0xf3a010c8a50e5e)) (q (w 0x284c37385a50f0a 0x6341298c8480d3 0xd0a035c08b1206 0x1ac034817d089a) (w 0x1cbc38e802101f6 0x15dc00588a51426 0xe9470f402180de 0x37b2020c04100f3)))) (q (q (q (w 0x43c1358f331266 0x1c7412e825b0436 0x18cc00780f501de 0xff203eca130e12) (w 0x1fda041c35d01b2 0x167c26384f50fe6 0x154c041859b0986 0x38d433e802d1082)) (q (w 0x1f40e68809085a 0x18ec3ad88a50e5e 0x10450980e501b6 0x15dc00780f9005e) (w 0xaac027404182ae 0x175c2ed805103f2 0x16ec18981330be2 0x7341278595139e))) (q (q (w 0x98412f813116de 0x33405d404f84ca 0xd4447c87b90ec6 0xc0fc857f069e) (w 0x3ccc10d80c308d2 0x984132804f04ba 0x15dc020860f0256 0x2aac38e88a50e5e)) (q (w 0x3bc0968aff0ff2 0x604384863301ea 0x3c07c8a130dce 0x249c19f85588007) (w 0x202412f881d033e 0x1cbc41f8343128a 0x1e4046404f914a 0x3e4017804f0006)))))) (q (q (q (q (q (w 0x3ec00780db01ca 0x2c01080410aee 0x542010c1a70007 0x21ec12785db15e6) (w 0x10612f81330be2 0x100441380e702a1 0xa3c061801f01d2 0xc7c020825d058a)) (q (w 0x1c2443b8c7f108e 0x18ec3ad8a130e3a 0x99443d812d15fe 0x36c189825f0b5e) (w 0x92c5a78048803f 0x28c40b6801f10e2 0x15dc07d815504be 0x2dbc65c8be7100a))) (q (q (w 0x2c00188a50e5e 0x104164401f8042 0x2bfc509871d003e 0x28c40b68313025a) (w 0x15dc07d815504be 0x2dbc65c8be7100a 0x2c00188a50e5e 0x314438401f8042)) (q (w 0x10f47788e1f0a5e 0x16bc1ad801f10de 0xc4c12f88051462 0x32e40b6815517ce) (w 0x2c0108b6f01f6 0x22943c3872f0aee 0x1342ed401f8006 0x17c400b8ded051e)))) (q (q (q (w 0x4cc1648f33058a 0xc4c12f825304a2 0x2c07d816d02aa 0x1c7443b88650aee) (w 0x21ec0968aff1426 0xc0d3801f0006 0x3646f1861c8007 0x22f200bc4c306ba)) (q (w 0xbc755819f169e 0x3c06d8047002e 0xba00bc8091016 0x22dc0c38b4d04ae) (w 0x1d6c502880b002e 0x232431d800f1012 0x11c2bb800b01f6 0x76c00188c310d2))) (q (q (w 0x14c411540178006 0x15dc07d843d1192 0x22943c388691702 0x5c5b48187005e) (w 0x76c00180470016 0x5e08f80038006 0x2d54081401f834e 0x10617584b08043)) (q (w 0x2eec26d80e31239 0x2524420802d0312 0xbc13582691266 0x39407c812b0c66) (w 0xd243c3870901b6 0x2c4528a13001e 0xba016c017003e 0x1ac01640498e9a))))) (q (q (q (q (w 0x8c038402d803e 0x12fc06580431e86 0x210427a85031b22 0x4ac0c0826b0262) (w 0x3c37380db01ca 0x5c00f80031426 0x7c024802d0016 0x8c27b88528047)) (q (w 0x14a43e34017802e 0x8e0ac826d0222 0xfbc2c0801b00d1 0x242448e88a701f2) (w 0x124037802109ee 0xc011802f0076 0x6e00b801f0016 0x6c00b813f003d))) (q (q (w 0x2a8200bc003023e 0x202c45e85eb0756 0x53468480ed1eaa 0x23142fe8b710102) (w 0x11c00188b709ee 0x6e005801710d2 0x6c1f782c703b5 0x37ba00dc017008e)) (q (w 0x3c546f08105003a 0xc0ed80e102c2 0xe00b801b0016 0x1362005c4c71615) (w 0x2c40a4812508f6 0x6e18f89ce802f 0x44a00ec01d0881 0x21c001401f8796)))) (q (q (q (w 0x39f416440038122 0x22f40c188c48043 0x194037850f0726 0x17840388281007a) (w 0x1d434a81790bbe 0x1dc0e9865d0346 0xc53a80dd0496 0x1e1c71a83d08047)) (q (w 0x4c40bb86dd0e5e 0x37412581d30046 0x1c2011c00314ea 0x177c2f0851d0c8a) (w 0x68a016c65d0d2a 0xb6001802d00ea 0x1be4140830d005d 0xc53a80dd0006))) (q (q (w 0x17cc27e802c8087 0x92c01180070086 0x74c53a807701ba 0x113c03840078006) (w 0x1a5400c80ff0bc2 0x1bcc4c0813705d2 0x35da00cc0770cba 0x37400c80071afe)) (q (w 0x36ac001808714ea 0x21c53a80dd0032 0x50c08c40078006 0x22400cc571068a) (w 0x222011c003000e 0xc00380230056 0xaf45b4817e8047 0xd741f587750dce))))))) (q (q (q (q (q (q (w 0x1541088af5039a 0xb601780030ae2 0x214c4628f610c85 0x20d45fd887d0087) (w 0x19e4481404788ea 0x1dac37387e312e2 0x167c1ae83eb0eea 0x240f185b30466)) (q (w 0x154016810b0276 0x92c3b680470ae2 0x1c0018023005e 0x4e00180128013) (w 0xc009802b0031 0x1b7439780408033 0x23da011c9710116 0x5c401188330ef2))) (q (q (w 0x64017824b0eda 0x91a004c0070012 0x148c01440198006 0x12c2016c0090006) (w 0xb6c04587ed1ede 0x82020c9db0242 0x12c43898b690116 0x11e71a826b0e5e)) (q (w 0x30fc44040438086 0x104021887d10f2 0x14dc34c8e568083 0x342c09b8a9d0ba6) (w 0x10429185fd0dee 0x64016802f0496 0x1e00380030012 0x2643a87a117f5)))) (q (q (q (w 0xd22003c087000d 0x6600180550252 0x22dc47d80e500bd 0x2741e2402d9066) (w 0x1062368a4b0a1a 0x10e4258b771175 0x10a024c5370096 0x13dc00040438a6e)) (q (w 0xd62027c003009b 0x4a409880db1496 0x146001804f05fe 0x13dc47f809b1785) (w 0x146001805111ee 0x22da032c65d15f9 0xbc125812907ce 0x1eda028c05100d3))) (q (q (w 0x30a023c0471d5a 0x5b40918185055a 0x20f441f8e7503da 0x3bc07280f51076) (w 0x11c0008b6f0252 0x1c02885730216 0x3a003c08b0006 0x22f402588bb0146)) (q (w 0xc0458007105a 0x4a2003c051005a 0x1fc00a402d8496 0x84321871b0e26) (w 0x20cc45b8e7d092e 0x92c01688f9111a 0x1e0288007005e 0x5600180270445))))) (q (q (q (q (w 0x540e980090001 0x1c43a886f0006 0x61413081528013 0x37c3e2816d04c6) (w 0x2443c81d70156 0x21d443b88650006 0x26003882710d2 0x2401784d102e1)) (q (w 0x1e003882710ea 0xc024815d0251 0x19b402f88fa8013 0x22dc0ae84f70002) (w 0x1a400380030012 0x54c06f82c88013 0x19b443c818503ae 0x5b438e887d04c2))) (q (q (w 0x284c3e284f70256 0x209c43b88650006 0xc4440401590d2 0x254c43c4021937a) (w 0x26f444089db0042 0x5401784f710fa 0x21a4413886f0006 0x24404380070012)) (q (w 0x24b44b2878e800f 0xc45e81f1124a 0x13dc28f848a8013 0x12cc6b88a70802b) (w 0x4423884b512aa 0xc1ce8087083a 0x27c2858b908043 0xc04380210df2)))) (q (q (q (w 0x19dc79381be8043 0x294640853c805b 0x5a4016864f1c4e 0xc5468087073a) (w 0x96403787a28063 0x1d4038820f0bca 0x11e001839d0062 0x1bc42289e51191)) (q (w 0x4457c87db005a 0x1924326836d0c9e 0x2a34043841d19d6 0x369c0bb402d8006) (w 0x4343d486bb0576 0xb401880470262 0x21c20e8001151a 0x1ca016c0210006))) (q (q (w 0xa6458c811912aa 0xc05380870c8a 0x1e244d182748063 0x17a401e85f10f52) (w 0x264018888b003e 0x1cbc4c486dd005a 0x1074399800912fa 0x841a187351546)) (q (w 0xc000826b010e 0x279c2074009800e 0x14841ad4021881a 0x9641078c811686) (w 0x865ad802100de 0x118c54684e51721 0x38d439789890042 0x21c000800904d6)))))) (q (q (q (q (q (w 0x2bd2004c003000e 0x33ac1b78cb701ee 0x15c44f988ad0276 0xba010c003010e) (w 0xdf41fd4015802a 0x7c09d803d0fde 0xc2b880210216 0x7c0438014803f)) (q (w 0x3c1a004c009000e 0x17f400689dd014a 0x44565400d8006 0x17f42e689ef043a) (w 0x5cc04f8a8c802b 0x3400a843515ae 0x1e4a006c01f0006 0x310412f88c91d6a))) (q (q (w 0x220200ac5fd1bc2 0x862fe887502f6 0x5421e8779102d 0x200421e8c40802b) (w 0x843af8015108a 0x92c01785fd0eda 0x173414d8056802b 0x3401d80150872)) (q (w 0x21c00f80090bfa 0x1744964009800e 0xc13e8087022e 0x2e240c384c702e2) (w 0x255413e80091652 0x14c4003804f030e 0x1c004818712aa 0x3494259814e802b)))) (q (q (q (w 0x2b5c1f782c71162 0xf2016c0031116 0x11b4228817518f2 0x2b5c016803500b2) (w 0x542b9888b0286 0x240038003009e 0x76c1f381a6802b 0xc60438015005e)) (q (w 0x1bc1ae85250499 0x294c3b9817f07d6 0x22f201dc4c70e36 0x21c01d807b023a) (w 0x21c4cc802f098e 0x9c0478003000e 0x5412582c70b6e 0xc400183ef010e))) (q (q (w 0x1de445e4027800e 0xee04383e7105a 0xec43480b91101 0x54013803b805e) (w 0x1c004822f010e 0xba456b8c66804f 0x2664067893d00ca 0x1c1f78087058e)) (q (w 0x15cc01880150006 0xea023c009004e 0xee0438047002a 0x135446440498a46) (w 0x13544404051905a 0xd7402883e7104e 0xec6e18049094e 0x92c0188027008e))))) (q (q (q (q (w 0x21c0048015005e 0x23ea003c091000e 0x265098129146e 0x143a00ac043116d) (w 0xa0428b840b00de 0x3ad401281f0804f 0xc0438a74804b 0xac079803c8063)) (q (w 0xc2b8846d08a2 0x34ec0af87fa8057 0x293c4628b69116e 0x6407c88bd1192) (w 0x39640ff889d06ba 0x4ec0858af3196e 0xc2b88055003e 0xd6a00cc02b005e))) (q (q (w 0x15c42928ca90296 0x21c01880190006 0x4dc30289dc8033 0xc0228981135a) (w 0x1dc31f802b800e 0x1d02018c0070006 0xee06d84df0a86 0x204c494826b095d)) (q (w 0x39f2021c87503e2 0x11651c84b10116 0x23fc7b080f90fd9 0x21c018404790fa) (w 0x2b944d0803a8063 0xc23680f3000e 0xc00081010982 0x11201dc019000e)))) (q (q (q (w 0xbc07c804304d6 0x10c05988748087 0x6401d802f008e 0x3ac017403b8062) (w 0x23045b4826b1a76 0x12c46488c5116e 0x64001803b117a 0xc1ce403b8062)) (q (w 0x25409885488087 0x46c494404581f2 0x9402289231132 0x10c017800301f2) (w 0x22042678c3e804b 0x11643a887910fa 0x22142d08ef500c1 0x232452788c51182))) (q (q (w 0xbc0228025117a 0xf1c02c80c70086 0xc400c80030076 0x4242748040804b) (w 0x4040798f691342 0xee003800308da 0x10601780f90011 0x8400c80250076)) (q (w 0xc4012803b005e 0x2fc40540198032 0x1494095825f04d2 0x62c01280190bfa) (w 0x29744054019804a 0x660438018804b 0xba018c05f1249 0x4462803b87ce)))))))) (q (q (q (q (q (w 0x21c27b800310fa 0x4dc4aa82048003 0xc03b89dd0056 0x7c2c140438bfa) (w 0x7dc49f401f8006 0x342c2b380031192 0x23da022c01f0086 0xc6c011873703be)) (q (w 0x22f2011c5fd01f2 0xbc02280230066 0x8e021801f0026 0x97c13483531045) (w 0x1bc21e8206808b 0x11430f84af1046 0x17f44648eb501f2 0x3b140c981f0808b))) (q (q (w 0x1cbc39b8713140a 0x3102023c5fd0636 0x17f4425853915ae 0xc4c63681728093) (w 0x7c024816f0a22 0x10c0068a4f117a 0x9a41a9880a8093 0x114023804904be)) (q (w 0x17f4011800d005e 0x40218019003e 0xbc00680128047 0x10c00f80230042) (w 0x54a000c0010032 0x1e3c162857b0362 0x21c000400d83ae 0xc01580768003)))) (q (q (q (w 0x2009c00709fe 0xc01440198a46 0xc00c80630082 0x400c80150002) (w 0x7e01c8006802b 0x205454b86111005 0xbc07c875f0043 0x1c0cf819b003e)) (q (w 0x6400a800300c6 0x9a40b540158002 0x1c0cf880b1702 0x22ec29b884b0272) (w 0x560008019002a 0x2014134801302a9 0x540008007033e 0x18fc2ae4001810e))) (q (q (w 0x33ca009c0070006 0xe7c013401580a6 0x292c017401994f6 0xd0a00fc0db01f2) (w 0xdc400c402395c6 0x164579803d0a02 0x7c0048003000e 0xc4ce88b102b6)) (q (w 0x6600080130ae6 0x7a401b8e010349 0x14042ec8371007e 0x164579801101aa) (w 0x60c05380bd116e 0x22f4003899d1162 0xc00085730b22 0x29ea008c52d118a))))) (q (q (q (w 0xc57985010b82 0x640098011000e 0xbc14080a88023 0x22ac24483670df2) (w 0x33cc53d85bd06b6 0x155405689dd07d2 0x1c00e865d1e7e 0x2afa009c0010006)) (q (w 0x19740a28b6f1e7e 0x1c00185b70412 0xa2009c0110026 0x29c00284f500da) (w 0x1c001899d1162 0x4400985730033 0x13d46fa401f8002 0x267445889ad014e))) (q (q (w 0xc067800716de 0x4c0008573003e 0x2e6471a40138022 0x17c46798a7b0b3e) (w 0x155405689dd070e 0x1c00e865d1e7e 0x4462826b0006 0xc00a8a7a803b)) (w 0x5600e85b7000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1925278),(1,115),(2,9187496482084272357490),(3,152),(4,1035941167684116502),(5,64985297237384930666299406),(6,69956911124774277522619342653179101202),(7,2080555022),(8,9187487475432626044959),(9,9187487455090049474591),(10,1121523313023369270),(11,136129065503736500987645234508114105131014),(12,1121528264047476954),(13,21475270685),(16,4665494005708893448472933634850832),(17,30239925600278),(18,238056482406454),(20,119861197521010),(22,75264524655620766178074782),(23,14362787926),(24,1035951066040426518),(25,9150593984536427372598),(26,614091105900292572029304561778),(29,117659958435871),(30,98415552807026),(37,986406528108871734),(38,16107888754),(39,1966295),(44,14698537099),(45,74961665943840412314378294),(47,6912663574),(51,1121528809910419486),(67,183),(68,1117024664419942582),(72,159),(75,12214992950),(83,12013690994),(90,1117005963795816526),(100,1360145918250639405),(104,113260302041103),(120,12322888955435275247623),(133,15168086130),(138,1085484072321990798),(148,5301854230),(160,282280554021248159845097685010),(169,282280554353289553171869614098),(170,136350045437982),(178,120410953367575),(182,60),(192,157232243359758),(211,16107421726),(212,72846304036467438078804022),(237,16107618358),(245,72845713686609483650768993),(248,1035951071812124711),(311,1396146124477480979),(324,1085494518890553458),(343,1121523315909525618),(428,1085494518420791410),(507,596756922482278332102608339058),(508,132505379938449),(552,1017933926738837618),(566,120410953375858),(647,247725469376626702),(674,968389382498361479),(685,424),(697,15705358563),(797,428),(860,3449143),(908,1794261),(940,3481935),(1020,420),(1028,17),(1093,124259244089458),(1106,413),(1228,16712081633),(1230,136904365719666),(1235,1099002568590942322),(1255,2621500),(1289,432),(1303,3481903),(1321,3514655),(1327,1966224),(1355,1035927979517337616),(1379,4464634540572782411798),(1386,170431214968854),(1394,986407080079573106),(1401,1794248),(1447,8120967255),(1460,927841589400092687),(1463,1974445),(1579,794712),(1602,991280),(1854,1035941176207327271),(1871,1008905284121591904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568061 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x29c002802d0051 0x640008003133a 0x4400980150ae6 0x2dbc03340058002) (w 0xea002c005034e 0xc02d4011809e 0x440ed4013917a 0x1c641fb8af28023)) (q (w 0x2d447b40158006 0xd5c1b78114803b 0x3c037801d15e6 0x5401780f90252) (w 0x441ac8011000a 0xc1ac401d8006 0x7600e803a803f 0x44001804b0351))) (q (q (w 0x7c0d44027803a 0x44001801d004e 0x76045850e8023 0x167c1fc868d0c5d) (w 0x8c56380d104be 0x7473e89030a1e 0xa044d3864f1116 0x42b9800308a2)) (q (w 0x224001846d02ca 0xf200ec011000a 0x114400e80590a8a 0x15cc003800308da) (w 0x24fa00ec0010022 0xc407c8b4f00be 0x4400e802f01f2 0x4e0028013000a)))) (q (q (q (w 0x22c1d8800b18ad 0x36c4a289211206 0x36c001888b03d6 0x273c0f681528017) (w 0x7c474f80c9058a 0x248c44c8927124a 0x2240778b6f0016 0x1ae4452872f0012)) (q (w 0x42c2ad8a2f0ff2 0x132004c5730006 0xec0018009006a 0x4c00280110002) (w 0xec407880168013 0x2da445b8181001e 0x156c3ac88bf1106 0x2c01a81da8017))) (q (q (w 0x22ec46180030932 0x18ec52980331182 0x440008009117a 0x32004c013000a) (w 0x2b52005c6b90006 0x54572887901b6 0x2d3c62b802f098e 0xc0d387f90d72)) (q (w 0xb12006c88110d2 0x21e40eb800b04de 0x1ae45a7802f003e 0x5b43fc826104ca) (w 0x220400681a7190a 0x14004886910ea 0x13fc1574005810e 0x1a004c0070006))))) (q (q (q (w 0xa2452f400b8336 0x14003819f0006 0x1c0cf80970076 0x148c00c400d800a) (w 0x9940a0400f9332 0x6c06480ef058a 0x206440e8803190a 0x206c0108a97100e)) (q (w 0x229439780031046 0x156c51787f90d72 0x284c29180251012 0x40068573001e) (w 0x140058007033e 0x242b9800e8007 0xc402826902aa 0x140008007033e))) (w 0x91010e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h80 h95 h96 h97 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),(R Z1984 u55 55),Z2783⟩,⟨⟨Z315,Z3979,Z315,Z315⟩,Z1235,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z542,Z4111,Z542,Z542⟩,(R (R Z1473 u31 31) u61 61),Z2269,Z3538⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1794 u97 97),Z2594,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,Z2026,Z2901⟩,⟨⟨(R Z378 u16 16),Z4006,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1277,Z2177,(R u63 Z3272 63)⟩,⟨⟨Z580,Z4131,Z580,Z580⟩,(R u32 Z1514 32),(R u110 Z2357 110),Z3591⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1838 98),Z2652,Z3791⟩⟩,⟨⟨⟨Z185,Z3936,Z185,Z185⟩,(R u82 Z1109 82),Z2053,Z2947⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R Z2220 u123 123),Z3341⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u63 Z2388 63),Z3635⟩,⟨(R u82 Z902 82),Z1881,Z2690,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3958,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 (R u23 Z1184 23) 32),Z2091,Z2995⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,Z1429,Z2242,Z3463⟩,⟨Z658,Z1763,(R u110 (R u80 Z2474 80) 110),Z3697⟩,⟨Z952,(R u110 (R u98 Z1936 98) 110),Z2733,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),(R u126 Z2794 126)⟩,⟨⟨(R u23 Z319 23),Z3986,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1245,(R u110 (R u98 Z2148 98) 110),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,Z1481,Z2289,Z3543⟩,⟨(R u95 (R u80 Z758 80) 95),(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3920,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1071 u87 87),Z2031,(R Z2908 u119 119)⟩,⟨⟨(R u80 Z393 80),Z4010,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1286,(R Z2191 u59 59),Z3318⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4137,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R u126 Z1536 126),(R u126 (R u110 Z2363 110) 126),Z3596⟩,⟨(R (R u80 Z829 80) u96 96),Z1850,Z2656,Z3799⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3941,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),Z2059,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2224,Z3397⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2396 63),Z3644⟩,⟨(R u82 Z910 82),Z1893,(R Z2695 u114 114),Z3830⟩⟩,⟨⟨⟨Z262,Z3964,Z262,Z262⟩,(R u32 (R u23 Z1190 23) 32),Z2097,(R u126 Z3004 126)⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,(R Z1441 u96 96),Z2253,Z3488⟩,⟨Z664,Z1769,Z2499,Z3708⟩,⟨(R Z965 u87 87),(R u110 (R u98 Z1948 98) 110),(R (R Z2748 u119 119) u125 125),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3906,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z1025 23),(R (R Z2010 u111 111) u119 119),Z2872⟩,⟨⟨Z333,Z3995,Z333,Z333⟩,Z1254,(R u98 Z2157 98),(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨Z554,Z4121,Z554,Z554⟩,(R Z1498 u125 125),(R (R Z2299 u46 46) u61 61),Z3564⟩,⟨(R u80 Z807 80),(R u34 Z1813 34),Z2630,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2041,Z2912⟩,⟨⟨(R u1 Z417 1),Z4014,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),(R Z2196 u59 59),Z3324⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,(R u127 (R u95 Z1592 95) 127),(R u110 Z2368 110),Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2670,Z3805⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3949,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1132 23),Z2074,Z2968⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,(R u95 Z1372 95),Z2230,Z3434⟩,⟨Z639,(R u34 Z1726 34),(R u63 Z2402 63),Z3668⟩,⟨(R u23 Z924 23),(R Z1901 u97 97),Z2700,Z3835⟩⟩,⟨⟨⟨Z302,Z3970,Z302,Z302⟩,(R u32 Z1199 32),Z2106,Z3085⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,Z1447,Z2257,Z3495⟩,⟨(R (R Z694 u16 16) u46 46),Z1779,Z2525,Z3721⟩,⟨(R u18 Z974 18),Z1959,Z2753,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3910,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z1038 23),Z2019,(R Z2883 u55 55)⟩,⟨⟨(R Z347 u87 87),Z3999,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1265,Z2170,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z559,Z4127,Z559,Z559⟩,(R u32 Z1503 32),(R u110 Z2309 110),Z3577⟩,⟨(R u80 Z814 80),(R u98 Z1828 98),(R Z2644 u123 123),Z3784⟩⟩,⟨⟨⟨Z146,Z3931,Z146,Z146⟩,Z1100,Z2045,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4039,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),Z2211,Z3333⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,(R u32 Z1621 32),(R u126 (R u110 Z2374 110) 126),Z3619⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,Z2679,Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3953,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2083,(R Z2990 u62 62)⟩,⟨⟨(R Z510 u66 66),Z4060,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u95 Z1379 95),Z2236,Z3452⟩,⟨Z652,(R u98 Z1739 98),(R (R Z2459 u16 16) u46 46),Z3684⟩,⟨(R u23 Z936 23),(R u34 Z1911 34),(R Z2723 u55 55),Z3841⟩⟩,⟨⟨⟨(R u23 Z308 23),Z3975,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1227,(R Z2114 u97 97),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z531,Z4106,Z531,Z531⟩,Z1464,Z2265,Z3519⟩,⟨(R u110 (R u80 Z712 80) 110),Z1789,(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R Z995 u28 28),Z1976,Z2769,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3896,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),Z1985,(R u126 Z2787 126)⟩,⟨⟨(R u23 Z316 23),Z3983,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1236,(R u34 Z2131 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z544,Z4112,Z544,Z544⟩,(R u95 Z1474 95),Z2271,Z3539⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1795 u97 97),Z2598,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1059,Z2027,Z2904⟩,⟨⟨(R Z379 u16 16),Z4007,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1280,Z2179,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4133,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1525 u62 62),(R u126 (R u110 Z2358 110) 126),Z3593⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1839 98),Z2653,Z3792⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3937,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1113 82),Z2054,Z2948⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3372⟩,⟨⟨Z630,Z4159,Z630,Z630⟩,(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),(R u63 Z2390 63),Z3639⟩,⟨(R u82 Z903 82),Z1882,Z2691,Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3959,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1186 23),Z2093,(R u126 Z2997 126)⟩,⟨⟨Z517,Z4081,Z517,Z517⟩,Z1430,Z2247,Z3464⟩,⟨Z659,Z1764,(R u110 (R u80 Z2476 80) 110),Z3703⟩,⟨Z953,(R u98 Z1937 98),Z2736,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3901,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R Z2006 u111 111),Z2795⟩,⟨⟨(R u23 Z320 23),Z3991,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1247,(R u98 Z2151 98),(R Z3123 u128 128)⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,(R u95 Z1484 95),Z2291,Z3553⟩,⟨(R u95 Z767 95),(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3921,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u87 87),Z2037,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,Z1288,(R Z2193 u59 59),Z3319⟩,⟨⟨(R u80 Z597 80),Z4138,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u126 Z1545 126),(R u110 Z2364 110),Z3602⟩,⟨Z830,Z1852,Z2657,Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3944,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),Z2064,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4051,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),Z2227,Z3422⟩,⟨⟨Z634,Z4165,Z634,Z634⟩,(R u34 (R u1 Z1669 1) 34),(R u63 Z2398 63),Z3651⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1894,(R Z2696 u114 114),Z3831⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3965,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u32 (R u23 Z1191 23) 32),Z2100,(R u126 Z3010 126)⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,(R Z1443 u96 96),Z2254,Z3489⟩,⟨Z665,Z1770,Z2511,Z3716⟩,⟨(R Z966 u87 87),(R u110 (R u98 Z1949 98) 110),(R (R Z2750 u119 119) u125 125),Z3864⟩⟩⟩,⟨⟨⟨⟨Z88,Z3907,Z88,Z88⟩,(R u23 Z1027 23),Z2011,Z2878⟩,⟨⟨Z335,Z3996,Z335,Z335⟩,Z1256,(R u98 Z2158 98),(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,Z1500,(R (R Z2300 u46 46) u61 61),Z3572⟩,⟨(R u80 Z808 80),(R u34 Z1815 34),(R (R Z2641 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),Z2042,Z2921⟩,⟨⟨(R u1 Z420 1),Z4034,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),Z2198,Z3325⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,(R u127 (R u95 Z1595 95) 127),(R u126 (R u110 Z2369 110) 126),Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2671,Z3806⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3950,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1135 23),Z2076,Z2969⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,(R u95 Z1373 95),Z2232,Z3437⟩,⟨Z648,(R u34 (R Z1729 u2 2) 34),Z2435,Z3670⟩,⟨Z926,(R Z1903 u97 97),Z2719,Z3837⟩⟩,⟨⟨⟨(R u23 Z303 23),Z3971,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u32 Z1200 32),Z2109,(R Z3092 u59 59)⟩,⟨⟨Z528,Z4103,Z528,Z528⟩,Z1452,Z2258,Z3496⟩,⟨(R (R Z695 u16 16) u46 46),Z1780,(R (R Z2537 u97 97) u114 114),Z3722⟩,⟨(R u18 Z982 18),Z1962,Z2756,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3912,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1039 23),Z2020,(R Z2884 u55 55)⟩,⟨⟨Z353,Z4000,Z353,Z353⟩,Z1267,Z2171,(R u63 Z3269 63)⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,Z1506,(R u110 Z2311 110),Z3578⟩,⟨(R u80 Z816 80),(R u98 Z1829 98),(R (R Z2645 u119 119) u123 123),Z3786⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,(R u82 Z1103 82),Z2046,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4040,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨⟨Z624,Z4154,Z624,Z624⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u126 (R u110 Z2375 110) 126),Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z2680,Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3955,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2086,(R Z2991 u62 62)⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,(R u95 Z1384 95),Z2239,Z3456⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2460 u16 16),Z3686⟩,⟨Z937,(R u34 Z1917 34),(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z309,Z3976,Z309,Z309⟩,(R (R Z1229 u87 87) u96 96),(R Z2115 u97 97),Z3111⟩,⟨⟨Z534,Z4108,Z534,Z534⟩,(R (R Z1469 u31 31) u61 61),Z2266,Z3524⟩,⟨Z724,Z1790,(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R Z2779 u62 62),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3897,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1988,(R u126 Z2788 126)⟩,⟨⟨(R u23 Z317 23),Z3984,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1239,(R Z2140 u46 46),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z545,Z4114,Z545,Z545⟩,(R u95 Z1475 95),Z2275,Z3540⟩,⟨(R u95 (R u80 Z753 80) 95),(R Z1796 u97 97),Z2604,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1069,Z2028,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u80 Z384 80),Z4008,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1282,Z2183,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4135,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u126 Z1533 126),(R u126 (R u110 Z2361 110) 126),Z3594⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1840 98),Z2654,Z3793⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3938,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),Z2056,Z2958⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3384⟩,⟨⟨Z631,Z4160,Z631,Z631⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2392 63),Z3641⟩,⟨(R u82 Z906 82),Z1886,Z2692,Z3828⟩⟩,⟨⟨⟨Z244,Z3961,Z244,Z244⟩,(R u32 (R u23 Z1187 23) 32),Z2094,(R u126 Z2998 126)⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,Z1436,Z2250,Z3465⟩,⟨Z660,Z1765,(R u80 Z2479 80),Z3704⟩,⟨Z963,(R u110 (R u98 Z1942 98) 110),Z2745,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3902,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1021,(R (R Z2008 u111 111) u119 119),(R Z2802 u114 114)⟩,⟨⟨Z322,Z3993,Z322,Z322⟩,Z1248,(R u98 Z2152 98),(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨Z550,Z4119,Z550,Z550⟩,(R u95 Z1485 95),Z2294,Z3559⟩,⟨(R u80 Z804 80),(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2039,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,(R u18 Z1293 18),(R Z2194 u59 59),Z3321⟩,⟨⟨(R u80 Z608 80),Z4139,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u126 Z1546 126),(R u126 (R u110 Z2365 110) 126),Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z2665,Z3801⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3945,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1126,Z2065,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z455,Z4053,Z455,Z455⟩,(R u95 Z1368 95),Z2228,Z3424⟩,⟨Z637,(R u34 Z1719 34),(R u63 Z2399 63),Z3661⟩,⟨Z917,Z1898,(R Z2697 u114 114),Z3832⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3967,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u23 Z1192 23),Z2102,(R Z3015 u114 114)⟩,⟨⟨Z522,Z4095,Z522,Z522⟩,(R Z1445 u96 96),Z2255,Z3491⟩,⟨Z666,Z1777,Z2512,Z3718⟩,⟨Z970,(R u98 Z1950 98),(R Z2751 u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3908,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,Z2013,(R Z2880 u55 55)⟩,⟨⟨Z341,Z3997,Z341,Z341⟩,Z1259,(R u110 (R u98 Z2160 98) 110),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z557,Z4124,Z557,Z557⟩,(R u32 Z1501 32),(R Z2302 u61 61),Z3574⟩,⟨(R u80 Z810 80),(R u98 Z1826 98),(R (R Z2642 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3929,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z2043,Z2922⟩,⟨⟨(R u1 Z421 1),Z4036,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1311 u28 28),Z2200,Z3327⟩,⟨⟨Z620,Z4147,Z620,Z620⟩,(R u127 (R u95 Z1598 95) 127),(R u110 Z2370 110),Z3617⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,Z2673,Z3808⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3951,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1141 23),Z2077,Z2975⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,Z1375,Z2233,Z3439⟩,⟨Z650,(R u98 Z1735 98),(R Z2456 u46 46),Z3680⟩,⟨(R u23 Z934 23),Z1905,(R (R Z2721 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨Z305,Z3972,Z305,Z305⟩,(R u32 Z1202 32),(R Z2111 u97 97),(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z529,Z4104,Z529,Z529⟩,Z1453,Z2259,Z3500⟩,⟨(R (R Z697 u16 16) u46 46),Z1781,(R (R Z2538 u97 97) u114 114),Z3724⟩,⟨(R u18 Z983 18),Z1965,Z2757,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3913,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,Z2021,Z2897⟩,⟨⟨Z357,Z4003,Z357,Z357⟩,Z1268,Z2174,(R u63 Z3270 63)⟩,⟨⟨Z564,Z4129,Z564,Z564⟩,Z1508,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R u80 Z818 80),(R u98 Z1836 98),(R (R Z2646 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨Z159,Z3934,Z159,Z159⟩,(R u82 Z1107 82),Z2047,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),(R Z2218 u111 111),Z3337⟩,⟨⟨Z625,Z4155,Z625,Z625⟩,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u110 Z2377 110),Z3632⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,Z2681,Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3956,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2088,(R u126 Z2992 126)⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,(R Z1391 u123 123),Z2240,Z3460⟩,⟨Z656,Z1746,(R (R Z2461 u16 16) u46 46),Z3688⟩,⟨Z941,(R u34 Z1918 34),(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u23 Z310 23),Z3977,(R u23 Z310 23),(R u23 Z310 23)⟩,(R (R Z1232 u87 87) u96 96),Z2117,Z3112⟩,⟨⟨Z536,Z4109,Z536,Z536⟩,(R (R Z1470 u31 31) u61 61),Z2267,Z3528⟩,⟨Z735,Z1791,(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),(R u126 Z2781 126),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z1997,(R u126 Z2793 126)⟩,⟨⟨Z318,Z3985,Z318,Z318⟩,Z1242,(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨⟨Z546,Z4115,Z546,Z546⟩,Z1478,Z2276,Z3542⟩,⟨(R u95 (R u80 Z756 80) 95),Z1799,(R (R Z2615 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3919,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1070 u87 87),Z2029,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u80 Z387 80),Z4009,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1285,Z2188,Z3317⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4136,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u126 Z1535 126),(R u110 Z2362 110),Z3595⟩,⟨(R (R u80 Z828 80) u96 96),(R u98 Z1841 98),Z2655,Z3794⟩⟩,⟨⟨⟨Z194,Z3940,Z194,Z194⟩,(R u82 Z1115 82),Z2057,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2223,Z3395⟩,⟨⟨Z632,Z4162,Z632,Z632⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2394 63),Z3642⟩,⟨(R u82 Z907 82),Z1892,Z2693,Z3829⟩⟩,⟨⟨⟨Z261,Z3962,Z261,Z261⟩,(R u23 Z1189 23),Z2096,(R u126 Z3003 126)⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,Z1440,Z2252,Z3467⟩,⟨Z663,Z1768,Z2488,Z3706⟩,⟨(R Z964 u87 87),(R u98 Z1943 98),(R (R Z2747 u119 119) u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R (R Z2009 u111 111) u119 119),Z2859⟩,⟨⟨Z330,Z3994,Z330,Z330⟩,Z1251,(R u110 (R u98 Z2154 98) 110),(R u126 Z3221 126)⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,(R u95 Z1487 95),(R (R Z2297 u46 46) u61 61),Z3560⟩,⟨(R u80 Z805 80),(R u34 Z1811 34),Z2623,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z2040,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4013,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3323⟩,⟨⟨Z615,Z4141,Z615,Z615⟩,(R Z1547 u96 96),(R u126 (R u110 Z2367 110) 126),Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,Z2666,Z3803⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3947,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1130 23),Z2070,Z2965⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,Z1370,Z2229,Z3428⟩,⟨Z638,(R u34 Z1724 34),(R u63 Z2401 63),Z3665⟩,⟨(R u23 Z922 23),(R Z1900 u97 97),(R Z2699 u114 114),Z3833⟩⟩,⟨⟨⟨Z300,Z3969,Z300,Z300⟩,(R u32 Z1197 32),Z2103,Z3071⟩,⟨⟨Z524,Z4097,Z524,Z524⟩,(R Z1446 u96 96),Z2256,Z3493⟩,⟨Z671,Z1778,Z2513,Z3719⟩,⟨(R u18 Z971 18),Z1958,(R (R Z2752 u119 119) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3909,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z1037 23),Z2016,(R Z2881 u55 55)⟩,⟨⟨Z344,Z3998,Z344,Z344⟩,Z1260,(R u98 Z2163 98),(R u63 Z3235 63)⟩,⟨⟨Z558,Z4125,Z558,Z558⟩,(R u32 Z1502 32),(R u110 Z2307 110),Z3575⟩,⟨(R u80 Z812 80),(R u98 Z1827 98),(R Z2643 u119 119),Z3774⟩⟩,⟨⟨⟨Z139,Z3930,Z139,Z139⟩,(R u18 Z1089 18),Z2044,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4038,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),Z2205,Z3328⟩,⟨⟨Z621,Z4149,Z621,Z621⟩,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u126 (R u110 Z2371 110) 126),Z3618⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2678,Z3809⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3952,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2080,Z2981⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,(R u95 Z1378 95),Z2235,Z3445⟩,⟨Z651,(R u98 Z1736 98),(R (R Z2458 u16 16) u46 46),Z3683⟩,⟨(R u23 Z935 23),(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u23 Z306 23),Z3973,(R u23 Z306 23),(R u23 Z306 23)⟩,Z1224,(R Z2112 u97 97),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z530,Z4105,Z530,Z530⟩,Z1455,Z2261,Z3512⟩,⟨(R u110 (R u80 Z701 80) 110),Z1782,(R (R Z2539 u97 97) u114 114),Z3726⟩,⟨(R u18 Z986 18),Z1973,Z2763,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1048,Z2025,Z2898⟩,⟨⟨Z366,Z4005,Z366,Z366⟩,Z1274,Z2175,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u32 Z1512 32),(R u110 Z2356 110),Z3589⟩,⟨(R u80 Z821 80),(R u98 Z1837 98),Z2647,Z3789⟩⟩,⟨⟨⟨Z176,Z3935,Z176,Z176⟩,(R u82 Z1108 82),Z2051,Z2946⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),(R u63 Z2385 63),Z3633⟩,⟨(R u82 Z901 82),Z1880,Z2682,Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3957,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,Z2089,Z2994⟩,⟨⟨Z515,Z4063,Z515,Z515⟩,Z1424,Z2241,Z3462⟩,⟨Z657,Z1752,(R u110 Z2472 110),Z3691⟩,⟨Z951,(R u98 Z1932 98),Z2732,Z3849⟩⟩,⟨⟨⟨(R u23 Z314 23),Z3978,(R u23 Z314 23),(R u23 Z314 23)⟩,(R (R Z1233 u87 87) u96 96),(R u34 Z2119 34),Z3117⟩,⟨⟨Z541,Z4110,Z541,Z541⟩,(R (R Z1471 u31 31) u61 61),Z2268,Z3536⟩,⟨(R (R Z747 u16 16) u31 31),Z1792,(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),Z2782,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
