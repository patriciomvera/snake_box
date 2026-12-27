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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128653464518686) (lf 155655) (lf 155655)) (lf 58827831861259) (lf 123709085573321) (lf 16712114419)) (node (node (lf 2080497671) (lf 126457662455886) (lf 2080497671) (lf 2080497671)) (lf 133603213615283) (lf 118761685926086) (lf 3490079)) (node (lf 100615582834823) (lf 12685107373) (lf 6510338127) (lf 3473751)) (node (lf 15100797081) (lf 8560262142083443769480) (lf 1117020816129196200) (lf 3473791))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 63228026200147) (lf 16712106216)) (node (node (lf 11879456911) (lf 128657491050586) (lf 11879456911) (lf 11879456911)) (lf 16443154611) (lf 53332287234073) (lf 3457327)) (node (lf 5972893717) (lf 630857) (lf 1859683) (lf 3539297)) (node (lf 1368227) (lf 129206509461643) (lf 129207784521898) (lf 126453501706256))) (node (node (node (lf 900812294115631238) (lf 119858981978166) (lf 900812294115631238) (lf 900812294115631238)) (lf 166029477330958) (lf 120410953375891) (lf 1056881)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 991285) (lf 136904298930329) (lf 3277117)) (node (lf 50031738707979) (lf 118211393167559) (lf 1612345848116297798) (lf 3457387)) (node (lf 3691307015) (lf 1695823) (lf 62129722695729) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 131953878499386) (lf 13624369291) (lf 13624369291)) (lf 131953275011216) (lf 1777877) (lf 3178765)) (node (lf 17044108140551) (lf 12685107371) (lf 1843419) (lf 3342663)) (node (lf 1279055281468424212) (lf 7047028807) (lf 66527500755017) (lf 3506547)) (node (lf 335881) (lf 1712209) (lf 1666395641519816754) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 123709085573265) (lf 16443662517)) (node (node (lf 81605370651179753903570950) (lf 136353267253326) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3227941)) (node (lf 118208171532435) (lf 851282596235411612) (lf 6376087583) (lf 3359067)) (node (lf 15100780689) (lf 58829979639883) (lf 58830516477995) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 15704342563) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 63227757748243) (lf 136905574121688)) (node (node (lf 5570207763) (lf 15033213024) (lf 5570207763) (lf 5570207763)) (lf 3691307031) (lf 136903762043093) (lf 3277107)) (node (lf 17044376608779) (lf 1679561) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 368681) (lf 1053962173263995018) (lf 13429720636300764741676) (lf 136349106503696))) (node (node (node (lf 2885787659) (lf 128655075131446) (lf 2885787659) (lf 2885787659)) (lf 401449) (lf 981902380739747986) (lf 3195139)) (node (node (lf 29139004497941) (lf 133056611369066) (lf 29139004497941) (lf 29139004497941)) (lf 11511308763640348606488) (lf 9150593986187708924056) (lf 3473729)) (node (lf 120407060603019) (lf 118210990497927) (lf 128108608643271) (lf 3309933)) (node (lf 100616656707719) (lf 12322848423588720623686) (lf 13577380161131920359472) (lf 133051108442136))) (node (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 63225610018867) (lf 16443416725) (lf 3490065)) (node (lf 30238650327059) (lf 12550758555) (lf 14698520733) (lf 3293515)) (node (lf 17044242358287) (lf 5973286921) (lf 108807751488355205353373736) (lf 3342709)) (node (lf 15637749927) (lf 62127843434569) (lf 134706483716275) (lf 136349911810076)))) (node (node (node (node (lf 89070240874630) (lf 1335363) (lf 89070240874630) (lf 89070240874630)) (lf 1417261) (lf 132506252353737) (lf 1117027414004367540)) (node (node (lf 113810124955787) (lf 126458199326806) (lf 113810124955787) (lf 113810124955787)) (lf 4094074931) (lf 53332287348809) (lf 3162407)) (node (lf 118209782145159) (lf 12483739806) (lf 1843297) (lf 3490139)) (node (lf 123155906789520) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 16241279011) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 102158438020455122562727954) (lf 1941693)) (node (node (lf 3422773267) (lf 133055940280416) (lf 3422773267) (lf 3422773267)) (lf 12282290327) (lf 123709622509721) (lf 3522871)) (node (lf 32437539397643) (lf 1630279) (lf 133056612294818) (lf 3506535)) (node (lf 1482915) (lf 7315529805) (lf 132507057873069) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 3288702993) (lf 5973385299) (lf 3326211)) (node (node (lf 86321931657363) (lf 136355683172466) (lf 86321931657363) (lf 86321931657363)) (lf 33539064422427) (lf 1558297154224275482) (lf 3178821)) (node (lf 120409073868947) (lf 127007486173319) (lf 127558852821190) (lf 3457393)) (node (lf 819747502366670982) (lf 114912858300615) (lf 132506990739664) (lf 100066027552796))) (node (node (node (lf 17043571204103) (lf 15704342595) (lf 17043571204103) (lf 17043571204103)) (lf 63225878470707) (lf 12617996333166656897094) (lf 3375389)) (node (lf 47830836371463) (lf 4094124077) (lf 1843405) (lf 3490127)) (node (lf 1302683) (lf 15638012103) (lf 136904835915977) (lf 3449251)) (node (lf 1044931881915957384) (lf 62128917192781) (lf 134156727894194) (lf 102265185058846)))) (node (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 8855446076609772716176) (lf 8121032793)) (node (node (lf 10035244958226898321416) (lf 136353804124246) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 958517) (lf 66526426882073) (lf 3309867)) (node (lf 1253401) (lf 581699) (lf 1585337444088873040) (lf 3440993)) (node (lf 319523) (lf 113813212455051) (lf 129758144512202) (lf 117657408552976))) (node (node (node (lf 9740205152083657170950) (lf 102266795671606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288653839) (lf 133605361361107) (lf 8658034801)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 450585) (lf 136904298930389) (lf 3391803)) (node (lf 32437673615371) (lf 56630151012359) (lf 958565) (lf 3342697)) (node (lf 98967590600866) (lf 15906480331) (lf 16175177901) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 123157785346106) (lf 10403045515) (lf 10403045515)) (lf 7583703057) (lf 14564368595) (lf 3514795)) (node (lf 954862087519273109) (lf 1414163272303001626) (lf 14698504347) (lf 3342661)) (node (lf 8043618172539944263826) (lf 1035945575462789254) (lf 1908841) (lf 3359091)) (node (lf 335911) (lf 936862535504150670) (lf 132506722107568) (lf 117658213859356))) (node (node (node (lf 5301739535) (lf 117661569302606) (lf 5301739535) (lf 5301739535)) (lf 92487031301390908245950482) (lf 119311441748167) (lf 3359007)) (node (lf 100615582834835) (lf 4094074909) (lf 1679517) (lf 3342675)) (node (lf 10671595673) (lf 14027399305) (lf 132506789159081) (lf 3359103)) (node (lf 58827831877675) (lf 62128917192721) (lf 66528306159701) (lf 119857371365406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951999451166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884532266470469812234) (lf 132505178595529) (lf 136905641320661)) (node (node (lf 43432789794823) (lf 128656685744206) (lf 43432789794823) (lf 43432789794823)) (lf 133602945163411) (lf 972895731106496662) (lf 3522847)) (node (lf 118207768879239) (lf 12685107357) (lf 6510338079) (lf 3490135)) (node (lf 15100797073) (lf 1663051) (lf 1117024664621220008) (lf 3506559))) (node (node (node (lf 4765048839) (lf 1335397) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 63227623530515) (lf 16712106200)) (node (node (lf 11879456909) (lf 131956025983066) (lf 11879456909) (lf 11879456909)) (lf 1499191) (lf 66526963769369) (lf 3506479)) (node (lf 972861642219094152) (lf 827469) (lf 63229100089443) (lf 3162467)) (node (lf 1400995) (lf 129207314768011) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 900812294652502150) (lf 123157516910646) (lf 900812294652502150) (lf 900812294652502150)) (lf 166029074677774) (lf 133605092909203) (lf 1056865)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 335897) (lf 136903761928345) (lf 3309885)) (node (lf 120407194837147) (lf 127007486189767) (lf 1612345848116297766) (lf 3506539)) (node (lf 6912663591) (lf 44535523139655) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 13624500363) (lf 133053390143546) (lf 13624500363) (lf 13624500363)) (lf 131953274978448) (lf 16443449557) (lf 3162383)) (node (lf 30238650343447) (lf 103916399648939) (lf 1794261) (lf 3375433)) (node (lf 1279055281468424204) (lf 5973352521) (lf 66527500754985) (lf 3228021)) (node (lf 860201) (lf 53331750412365) (lf 1666395641519685682) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (lf 837764100167843978) (lf 132505178595473) (lf 16712114389)) (node (node (lf 113809185431691) (lf 119861129461846) (lf 113809185431691) (lf 113809185431691)) (lf 8929061900174174208146) (lf 1777753) (lf 3260709)) (node (lf 118209782145171) (lf 1532087) (lf 6376054863) (lf 3391835)) (node (lf 15100747921) (lf 50033081278475) (lf 1630362445917470794) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 15704809578) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 63228026183699) (lf 2007277)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 1396146124410372118) (lf 119311441764505) (lf 3309875)) (node (lf 32437673631771) (lf 1745097) (lf 133606435250403) (lf 3408231)) (node (lf 10773348927599370633250) (lf 1679437) (lf 13429734148748914294828) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 131953610063926) (lf 1812062219) (lf 1812062219)) (lf 401425) (lf 1089988771796639890) (lf 3227907)) (node (node (lf 46731190542357) (lf 136355146301546) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 1794139) (lf 3506497)) (node (lf 120407194820755) (lf 127007083520135) (lf 128108608643239) (lf 3342701)) (node (lf 127005875314855) (lf 12322848423588720623630) (lf 132507057856721) (lf 136349643374616))) (node (node (node (lf 9887797121270329483274) (lf 14630469699) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225878454323) (lf 1761367) (lf 3277077)) (node (lf 47830836371475) (lf 846779546229620890) (lf 1794205) (lf 3342667)) (node (lf 1288081172555055126) (lf 99135754527527676485877768) (lf 136905372803303) (lf 3252619)) (node (lf 11879653513) (lf 62128917192783) (lf 134706483585203) (lf 10603487262)))) (node (node (node (node (lf 1105927) (lf 13825064995) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 132505178546321) (lf 2039929)) (node (node (lf 113810124955783) (lf 128657222615126) (lf 113810124955783) (lf 113810124955783)) (lf 7852171315) (lf 66526963769431) (lf 3211559)) (node (lf 6715326495144419672198) (lf 499761) (lf 1585337444088922200) (lf 3539291)) (node (lf 123155906756752) (lf 99740291233316286277107722) (lf 130307900334283) (lf 102264245534736))) (node (node (node (lf 11208417415) (lf 16241680498) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 120410953392339) (lf 16376496316)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (lf 100617260679318) (lf 136903762043081) (lf 3211577)) (node (lf 50031738724379) (lf 56630151028807) (lf 827491) (lf 3539303)) (node (lf 1417385) (lf 5436448781) (lf 15906726093) (lf 100065759117336))) (node (node (node (lf 5033385995) (lf 113262180548666) (lf 5033385995) (lf 5033385995)) (lf 7583703085) (lf 7852433491) (lf 3350935)) (node (lf 99516071190675) (lf 32439015923739) (lf 1558297154224209946) (lf 3195205)) (node (lf 120409073868939) (lf 127008023044231) (lf 127558852821158) (lf 3482023)) (node (lf 1035920284480454790) (lf 114912858300559) (lf 132506990739632) (lf 102265050841116))) (node (node (node (lf 1140973575) (lf 16107044931) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 12617996333166656897046) (lf 3391773)) (node (lf 47832447049751) (lf 4094124061) (lf 15101173917) (lf 3539279)) (node (lf 1302679) (lf 13490512009) (lf 136904835915945) (lf 3187075)) (node (lf 1400875) (lf 53331750395921) (lf 134156727763122) (lf 10603749406)))) (node (node (node (node (lf 2617368583) (lf 14630469667) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 1728595) (lf 13872528070710125199448)) (node (node (lf 10035389090457605750796) (lf 123159932829786) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7852236853) (lf 66526963769429) (lf 3359023)) (node (lf 1677910037) (lf 614467) (lf 1843417) (lf 3473761)) (node (lf 352291) (lf 129207314784459) (lf 129758144512170) (lf 119856431841296))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 2886000655) (lf 120410819158163) (lf 8658034785)) (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 991287) (lf 136903762026649) (lf 3473723)) (node (lf 50029859659787) (lf 98530627489893313900199942) (lf 1892455) (lf 3359083)) (node (lf 1368103) (lf 1712333) (lf 132507057627309) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 12483076154) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 1745107) (lf 3547567)) (node (lf 1237015) (lf 1414163272302936090) (lf 120410617757850) (lf 3162439)) (node (lf 8043618172539944263818) (lf 1646665) (lf 66528037642343) (lf 3391859)) (node (lf 7046766631) (lf 114363102478478) (lf 1085497268139327664) (lf 119857237147676))) (node (node (node (lf 2080497675) (lf 119860592590926) (lf 2080497675) (lf 2080497675)) (lf 92487031319405306755432466) (lf 119311441748119) (lf 3408159)) (node (lf 118207768879251) (lf 4094009373) (lf 1008926177527169180) (lf 3359063)) (node (lf 10671595665) (lf 15638143177) (lf 136904835670185) (lf 3383707)) (node (lf 3959775243) (lf 123709085573325) (lf 66528306159669) (lf 123155906297886))))) (node (node (node (node (node (lf 1138823) (lf 133051511095326) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 114912858284177) (lf 136905641320629)) (node (node (lf 5301723143) (lf 131955220676686) (lf 5301723143) (lf 5301723143)) (lf 133603213598867) (lf 118761685926038) (lf 3178789)) (node (lf 118209782161559) (lf 12685058205) (lf 6376087639) (lf 3539287)) (node (lf 10537345169) (lf 50033081294923) (lf 1925227) (lf 3539327))) (node (node (node (lf 9597689991) (lf 15435874339) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 63228026216531) (lf 136905574121688)) (node (node (lf 7674638247921714299016) (lf 133055537627226) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405351) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 1269787) (lf 827477) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 1466531) (lf 981897982156300426) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 1138699) (lf 12214640694) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 133605361344659) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 991273) (lf 9150593986187843240136) (lf 3350935)) (node (lf 120407060603027) (lf 113812943986823) (lf 1612345848116068390) (lf 3178861)) (node (lf 6912532487) (lf 44535523139599) (lf 13577380161132188991536) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 136351925076026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 14564368533) (lf 3375377)) (node (lf 47830836387863) (lf 103916399583387) (lf 14698586269) (lf 3162443)) (node (lf 1279055281468375052) (lf 7047094345) (lf 66528037642281) (lf 3277173)) (node (lf 7046766601) (lf 62127843434573) (lf 1666395090623021106) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 12482723875) (lf 1335435) (lf 1335435)) (lf 1053944578930204834) (lf 132506252353741) (lf 16712114357)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 53332287348821) (lf 3309861)) (node (lf 118208171532423) (lf 1532063) (lf 6376054815) (lf 3440987)) (node (lf 86871888822416) (lf 58829979607051) (lf 1630362445917470762) (lf 9663963152))) (node (node (node (lf 10134610055) (lf 16107044899) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 102157552558725185994768402) (lf 16443613373)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 12282388647) (lf 123709622509769) (lf 3424567)) (node (lf 50029859676187) (lf 1745101) (lf 128658297348258) (lf 3424615)) (node (lf 1384611) (lf 5436448843) (lf 16175177963) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 133053121708086) (lf 2885804043) (lf 2885804043)) (lf 925745) (lf 1089990970819895442) (lf 3260675)) (node (node (lf 46732801187861) (lf 133057014022256) (lf 46732801187861) (lf 46732801187861)) (lf 33539064487979) (lf 50033349713947) (lf 3522881)) (node (lf 120407194820747) (lf 127008023109831) (lf 128108608413863) (lf 3285391)) (node (lf 127004935774343) (lf 12322848423588720590862) (lf 132507057856689) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 63225475784723) (lf 48934106587159) (lf 3211543)) (node (lf 47832446984211) (lf 1548349) (lf 1843413) (lf 3359055)) (node (lf 1288081172555055118) (lf 14027399367) (lf 132506789404873) (lf 3375481)) (node (lf 15637815465) (lf 53331750412305) (lf 133605898215603) (lf 10940039198)))) (node (node (node (node (lf 1543577607) (lf 13825761358) (lf 1543577607) (lf 1543577607)) (lf 4094009387) (lf 132506252353681) (lf 8121131113)) (node (node (lf 711647915559436422) (lf 131955757547606) (lf 711647915559436422) (lf 711647915559436422)) (lf 499765) (lf 53332287348761) (lf 3162411)) (node (lf 7895918115861830975622) (lf 8657543217) (lf 1585337444088922192) (lf 3318163)) (node (lf 123155772539024) (lf 120410416455883) (lf 130307900137643) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 3288686631) (lf 133605092925651) (lf 1056863)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 450613) (lf 119311441666201) (lf 3309881)) (node (lf 32437673615379) (lf 56630687948871) (lf 860261) (lf 3178857)) (node (lf 1482921) (lf 14027432139) (lf 15906726061) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 117660227125306) (lf 11476770955) (lf 11476770955)) (lf 3288670225) (lf 7852466261) (lf 3449251)) (node (lf 117108257235091) (lf 11584825526706189451290) (lf 12765570287405265141786) (lf 3227973)) (node (lf 6862900449933387776138) (lf 963883583378350214) (lf 127558852591782) (lf 3506545)) (node (lf 1384489) (lf 113813078204559) (lf 1085497268139327664) (lf 10469531676))) (node (node (node (lf 2080514063) (lf 16241279043) (lf 2080514063) (lf 2080514063)) (lf 63225878437907) (lf 12617996333166656798742) (lf 3490077)) (node (lf 47832446984199) (lf 33539064504349) (lf 1843357) (lf 3162451)) (node (lf 1302671) (lf 14564335817) (lf 136905372803273) (lf 3219847)) (node (lf 3959791659) (lf 62128917192777) (lf 133605831098546) (lf 113260301500446)))) (node (node (node (node (lf 4764852231) (lf 14631067738) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 50033618231379) (lf 136905641238745)) (node (node (lf 10035389090457605750792) (lf 14630559834) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12685058227) (lf 53332287332377) (lf 3408175)) (node (lf 5972893719) (lf 680003) (lf 1843409) (lf 3490145)) (node (lf 417827) (lf 129207314800843) (lf 129758144315562) (lf 123154966773776))) (node (node (node (lf 110511187435657) (lf 113261912113206) (lf 110511187435657) (lf 110511187435657)) (lf 166029477363750) (lf 133604958691475) (lf 1056889)) (node (node (lf 14161207443) (lf 16643981413) (lf 14161207443) (lf 14161207443)) (lf 8120623129) (lf 136904298930377) (lf 3506491)) (node (lf 50031738740763) (lf 98531217785703672605851654) (lf 57731273482279) (lf 3391851)) (node (lf 3691323431) (lf 15906513101) (lf 1080994218401956012) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 16443416787) (lf 3383707)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 15101288661) (lf 3211591)) (node (lf 1286173) (lf 5436416071) (lf 62129454243913) (lf 3424627)) (node (lf 401449) (lf 114363102445710) (lf 1990771) (lf 123155772080156))) (node (node (node (lf 43432789794827) (lf 123159127523406) (lf 43432789794827) (lf 43432789794827)) (lf 133602945179827) (lf 119311441649815) (lf 3440927)) (node (lf 100615985504407) (lf 11658617006051033448476) (lf 6510338139) (lf 3408215)) (node (lf 15100797085) (lf 14564270217) (lf 1117024664621465768) (lf 3408255)) (node (lf 7181131819) (lf 132505178595533) (lf 13724904574675183108148) (lf 10604027934))))) (node (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 132506252353743) (lf 16443662549)) (node (node (lf 5301854223) (lf 133054732320846) (lf 5301854223) (lf 5301854223)) (lf 6863008549520194945170) (lf 118761685827734) (lf 3195173)) (node (lf 100615985488019) (lf 12684992669) (lf 6376087631) (lf 3211609)) (node (lf 15100780697) (lf 58829174317131) (lf 59930564976683) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 15436374118) (lf 10134560903) (lf 10134560903)) (lf 12684992683) (lf 50033618214931) (lf 16712007896)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 3691405335) (lf 123709622509781) (lf 3162419)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 1859747) (lf 1053955576194228362) (lf 62129722712109) (lf 133050571571216))) (node (node (node (lf 1812045835) (lf 126456051843126) (lf 1812045835) (lf 1812045835)) (lf 401453) (lf 1089990970954121427) (lf 3187075)) (node (node (lf 1220629) (lf 131957099724906) (lf 1220629) (lf 1220629)) (lf 991257) (lf 8265118743802991411352) (lf 3375425)) (node (lf 102814874558603) (lf 127008023060679) (lf 1612345298024710182) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 44535523106831) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 15944059559947) (lf 13825065027) (lf 15944059559947) (lf 15944059559947)) (lf 32439284441139) (lf 2007253) (lf 3457297)) (node (lf 47832447000599) (lf 12550824107) (lf 1794253) (lf 3244363)) (node (lf 1302559) (lf 7047159881) (lf 108807751456828358694338600) (lf 3309941)) (node (lf 11879653543) (lf 53331750412361) (lf 134706483716307) (lf 133051376877596)))) (node (node (node (node (lf 1335443) (lf 12483584058) (lf 1335443) (lf 1335443)) (lf 1053936882281627786) (lf 132505178579089) (lf 16443416757)) (node (node (lf 113810124972175) (lf 14362124374) (lf 113810124972175) (lf 113810124972175)) (lf 434227) (lf 66526426882133) (lf 3326245)) (node (lf 118209782210711) (lf 1499295) (lf 6375989279) (lf 3473755)) (node (lf 123155906789528) (lf 99739700883462732043010058) (lf 1630362445917274154) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 102158438002440724053245970) (lf 2007229)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 12282388631) (lf 136904298930391) (lf 3506487)) (node (lf 32437539397651) (lf 14228750536) (lf 133056343859362) (lf 3457383)) (node (lf 1417379) (lf 7315497035) (lf 132507057873101) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 7583703057) (lf 1744981) (lf 3293443)) (node (node (lf 10182981059645284720658) (lf 136355548954736) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 33539064487963) (lf 1558297154224275530) (lf 3547567)) (node (lf 120409073901723) (lf 118211393151111) (lf 127008828350631) (lf 3375473)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 132506789224625) (lf 10469269532))) (node (node (node (lf 17043571204107) (lf 15435874371) (lf 17043571204107) (lf 17043571204107)) (lf 32439284424723) (lf 48934106488855) (lf 3277079)) (node (lf 30238650327047) (lf 4094124085) (lf 15101239453) (lf 3457359)) (node (lf 1288081172555022350) (lf 14564270279) (lf 132506789404841) (lf 3424633)) (node (lf 15637749897) (lf 62127843434513) (lf 134156727894226) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 8265082710607389065360) (lf 8121131097)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 434197) (lf 66526426882121) (lf 3244331)) (node (lf 7896026205551422750854) (lf 175930450870320) (lf 12987084341976450662480) (lf 3375457)) (node (lf 1335331) (lf 129206509478091) (lf 129207851638955) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 3288686607) (lf 118211795902611) (lf 25636634718)) (node (node (lf 14161191059) (lf 15704342629) (lf 14161191059) (lf 14161191059)) (lf 450601) (lf 136903762043033) (lf 3359035)) (node (lf 50029859659795) (lf 47834057990151) (lf 893029) (lf 3309929)) (node (lf 1482925) (lf 1679563) (lf 16175177933) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 119859250413626) (lf 13624254603) (lf 13624254603)) (lf 7583703081) (lf 5973385237) (lf 3482023)) (node (lf 954862087519248530) (lf 1414163272303001642) (lf 14698569931) (lf 3293509)) (node (lf 8043492070650799079562) (lf 1035941177416278150) (lf 127008761233574) (lf 3539313)) (node (lf 3288670247) (lf 114363102478534) (lf 132506990543024) (lf 113260167282716))) (node (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (lf 92484965266054652776169490) (lf 12617996332616565440534) (lf 3522845)) (node (lf 84023517546404981246148614) (lf 33539064438813) (lf 1745053) (lf 3277139)) (node (lf 10671546511) (lf 15638077641) (lf 136905372803241) (lf 3416479)) (node (lf 7181017131) (lf 53331750363153) (lf 2007157) (lf 117658348077086)))) (node (node (node (node (lf 2617434119) (lf 15033172003) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 63227757764691) (lf 136905574121688)) (node (node (lf 9731956873) (lf 126458467762266) (lf 9731956873) (lf 9731956873)) (lf 12148170901) (lf 66526963769417) (lf 3440943)) (node (lf 1677893641) (lf 811075) (lf 15101272273) (lf 3514795)) (node (lf 811043) (lf 120410416439435) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 166029477363726) (lf 133605361377491) (lf 8657969249)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 434201) (lf 123709622395033) (lf 3522875)) (node (lf 50031738707987) (lf 98531217821732469624815622) (lf 57731273252903) (lf 3441003)) (node (lf 6912548903) (lf 1941709) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 128655343566906) (lf 11476885643) (lf 11476885643)) (lf 97318323159184) (lf 14295916693) (lf 3293449)) (node (lf 47830433718291) (lf 12685107379) (lf 15101288653) (lf 3293511)) (node (lf 10478020865789331144716) (lf 5973286983) (lf 62129454243881) (lf 3473779)) (node (lf 7046832169) (lf 113813011087502) (lf 1666395641519816786) (lf 10469810204))) (node (node (node (lf 5301723147) (lf 13825253454) (lf 5301723147) (lf 5301723147)) (lf 102816485367955) (lf 118211661586583) (lf 3473695)) (node (lf 118208171548823) (lf 12685107381) (lf 6510338135) (lf 3424599)) (node (lf 10671562897) (lf 15638012041) (lf 1080992019110232232) (lf 3441023)) (node (lf 7181000715) (lf 114912858316945) (lf 13724918087123332661300) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e72469c43f0901 0x14dc2d448d5849e 0xfac28083c891af 0xc6418f854091b3) (w 0x6640cf854291b7 0x237e1ba832e91bb 0xf6a470c3e107b5 0x1722471c3df06da)) (q (w 0x1dec33c48e5849a 0x1a7a473c6c70cf3 0x22ca474c72d0ee2 0x1f0a475c8ab0ab6) (w 0x1dec36348ed8946 0x23c6473831691df 0x233c45784a30f8d 0x23d609e816a91e7))) (q (q (w 0x229c403886509fa 0x23e602d809491ef 0x1b3247dc3ff07b5 0x1dc433e46cd8cb6) (w 0x23b445548fd8e5a 0x4f442c48ed918a 0x2406295855091ff 0x1a6a481c4b5065d)) (q (w 0x1dc438c49058ef6 0x140c28b476f8ede 0x24262ad861a920f 0x5bc485c6790e2d) (w 0x243e3c18636921b 0x5bc488c6810cb2 0x19743bc86369227 0x241a48ac76d0cbb)))) (q (q (q (w 0x1dec3bc49179216 0x145c48cc6370e2e 0x1ade3bd86b69237 0x247646083f90f41) (w 0x247e40183f90f15 0x6ac36b87150d19 0x1cba491c3271243 0x24962a3872f8cae)) (q (w 0x242248bc91702d5 0x23bc34d4915922a 0x23be0bc87f68d37 0xf72493c1e90b05) (w 0xed446f4929805a 0x1d3a496c3dd1257 0x17243bc892f8ef6 0xcba3bcc55b0c6e))) (q (q (w 0xcba498c3ff080a 0x196c34149338732 0x1a243b587468d07 0x19a22d4c1ab0b52) (w 0x70c11e46698e3e 0x24de482874e926b 0x24e635087530cfd 0xf7249dc2f30fc9)) (q (w 0xfe428b493d8662 0x25060818486927f 0x250e27e84ff1115 0x250c44685051135) (w 0x251609e816c9287 0x2392496c92d07bd 0x140c3fc48e58ab6 0x14243fd494789fa))))) (q (q (q (q (w 0x8fa4a3c9471136 0x252e3f8894983fa 0x216443284931235 0x18642e4494d90aa) (w 0x1c5c3a785170c33 0x6941428010929f 0x222c1a6889e92a3 0x1a143b986a692a7)) (q (w 0x121a353c1ab04f2 0x1ca24aac36d06ea 0xff41974729925e 0x5b24abc36d06ae) (w 0x38c0b749599272 0x89c115863292b7 0x257e35b86c692bb 0x9024b0c5ad0ba1))) (q (q (w 0x19fc4b1c6570d42 0x24aa4b3c16f12cb 0x12dc313496988b2 0x25b630085f292d7) (w 0x5ba4b7c5ad0b31 0x187a4b8c31711ce 0x206400849738aea 0x25de38f871c92eb)) (q (w 0x25ee28a89798d96 0x1d4c377497d862e 0x25fe32187fa8ddf 0x1ab2378c71f0de1) (w 0x242c28a46558caa 0x260628287f88d5b 0x1c5c384c77b0e11 0x261632c86bc9307)))) (q (q (q (w 0x1c424c3c7770d71 0x190c42c4985930a 0x262e321889a9313 0x4240ec81d0021) (w 0x203c008498d9042 0x19ac3a6868a901f 0x1b62067c0cf0356 0x19ae34783270ca6)) (q (w 0xf5a4c7c401065d 0x137c4c74991869a 0x1dfe3bf86369327 0x265627884ed065d) (w 0xc5a481c4ab1205 0x195c350497992f2 0x258e4b186c8932f 0x2666280850b1119))) (q (q (w 0x5660ad800b02b1 0x21e20adc3fb065d 0x1fda4cdc7f50a1a 0x266e4cd850f0a16) (w 0x1bfa357c6590d5d 0x267633e86ff8ee2 0x1dec37d499f88ea 0x172432d87568df7)) (q (w 0x1a0435782aa9343 0xc5c32e86c68d5f 0x202e40580109347 0x18dc35087530f01) (w 0x1a924d2c2410d43 0xaec44c49a78cb6 0xcba4d5c83f1353 0x124c42749ad89ce)))))) (q (q (q (q (q (w 0x1c5a4d7c843107e 0x26c628a84750df6 0x188a32cc6590d01 0xaec45949b3896e) (w 0x1a1a4dbc843136b 0x1ace0d586b30eea 0xc9a40cc8190371 0x194c34749b98da2)) (q (w 0xa5c49046538356 0x1804311468f864e 0x143427f87fa9243 0x26f648c85149377) (w 0x26fe12089050e2d 0x270642c84ff10a9 0x17424e1c4410909 0x18042f849c58b6e))) (q (q (w 0x2726295859a938f 0x1bb24b1c963062d 0x273638b89cb8ef6 0x1bf44e7c7770e15) (w 0x274631e88068dfb 0x189c4e9c5751329 0x275e1a083dc93ab 0x187a4ecc63d1131)) (q (w 0x1bbc33f49db8c02 0x22542b5889093bb 0x18e431f88b293bf 0x278e2db85d693c3) (w 0x2796321863d1165 0xf741eb805d0129 0x27a64cf816e93cf 0x222a4c0c9810fed)))) (q (q (q (w 0x26064c0850d0a12 0x1f824f5c425113d 0x218a4f6c85d05e6 0x15124f7c7e705e6) (w 0x1ca42e449f18ab6 0x1ace35982c893e7 0x205400849f5917a 0x223428187f6902b)) (q (w 0x140c3ff49bb9376 0x148c40049f79156 0x22b24fdc80513f3 0x140c45889fd8a46) (w 0x140c3f649fb93f6 0x4b444d48219042 0x10dc24249ff8fba 0x6840e944378956))) (q (q (w 0x79c0f485d883a7 0x174c1bb85809403 0x4ac3f04a038bae 0x1e0a502c85d0ffe) (w 0x1a0634087838e3e 0x2784457863b119d 0xdd41bd85d893c3 0xdd41da8418940f)) (q (w 0x1d42504c3dd07be 0x8cc2ce46578cae 0x1dec39d4a0b844e 0x28361a883dc8e77) (w 0x1d62507c7710eb9 0x70c44f47598ef6 0xf841ee477b9082 0x21f4283889a9423))))) (q (q (q (q (w 0x28563b986449427 0x285e0d580030d0a 0x1d6a50cc1f703fe 0x7f4121475b8eee) (w 0x287615d88ca9437 0x1a6e11f869b062d 0x191632386450005 0xf72323c36d06b1)) (q (w 0x52c4c64a1f806a 0xf7c32383da9443 0x288e3bb869c8c8f 0xaec3e54a258d72) (w 0x257c16d4a278572 0x28a60fe886492bf 0x28ae4588501110d 0x28b642185011079))) (q (q (w 0x28be45985011111 0x284c27e850110f5 0x28c6201832e9427 0x1eea32dc65b0d7d) (w 0x70c2a346bf8572 0x14be0d3852e9467 0x28d602f80610b41 0x168251bc39d07bd)) (q (w 0x21e251cc05b00ba 0xe7451dc87d09fe 0x172251ec9991286 0x18d451fc3f9049e) (w 0x290e2d6859a9483 0x1fd2376c92f0dd9 0x1fea497c5010a06 0x24be497887d0a1e)))) (q (q (q (w 0x1efa522c947073a 0x1fba523c7ad0a06 0x1792524c8430a06 0x138c4d64a4b84e2) (w 0x26664cc8a3a949b 0x120a410c8210021 0x293251dc90301f6 0x140c4004a4f8682)) (q (w 0x1d4c3a04a51915a 0x295613882d894a7 0x205252bc7770e79 0xf7252cc98d0a02) (w 0x148c2c84a5b8806 0x297e0bf879894bb 0x162c3ae87710e7d 0x196c16b475d8bbe))) (q (q (w 0x298e2b685d094c3 0x8fa532c6571481 0x288c39e4937926e 0x288e2d1858a8e7b) (w 0x299e42b84fd10b1 0x29a645584fd113d 0x29ae45684fd1141 0x1bd2517c2bb145d)) (q (w 0x150237ac6d10ee6 0x1dcc3724a6d8ab2 0x264e26e89928dcb 0x1e92537c39d09b5) (w 0x187a538c24d0496 0xd0c1ee4a738ab2 0xd04253832e94eb 0x121a53bc489090a))))))) (q (q (q (q (q (q (w 0x29ee2568a798682 0x29dc53ec45b065d 0x10fc26d4a7f94f6 0x1cb63b8872c9503) (w 0x1dc611e88e90a89 0xcba474c34d07bd 0x1641ed44df89be 0xcc01b84889507)) (q (w 0x2a1e230832e950b 0x2a261dd8955090a 0xf5a26ec4dd09bd 0xdbc2424a8b8682) (w 0x25a64b48486951b 0x17442eb81ed0b01 0x129c256832e8b03 0x2a461a78488951f))) (q (q (w 0x1224242836f150d 0x2a5625e832e9527 0x29fa54bc36f065d 0x5d41ed4a7f876e) (w 0x98c0d982609533 0xeec53e8a8884c3 0x17dc30f42638682 0x2a762ac86269537)) (q (w 0x18d42e487290a89 0x2a7e529858e8e53 0x171a550c40102b5 0x265c11f4937926e) (w 0x2a9620383d69547 0x42352c9a10d49 0x285436847b18f62 0x285a368c3270006)))) (q (q (q (w 0x150a4d0c26704de 0x18d42ad81c313e6 0x6b60d6801093e7 0x20f250ac411065d) (w 0x1ef2553c8410a0e 0x1f62554c7b90a0e 0x1ef2555c88b0266 0xcba556c7bb0a0a)) (q (w 0x1404456403f807e 0x25e42894aaf9106 0x1c7c3aa49798c86 0x2ac621f84848eab) (w 0x17ba4a0c9031281 0x2ad621c8ab388ce 0x187a55bc39d07ad 0x122255cc57b0966))) (q (q (w 0x1d43c84a8d951a 0x2af61db84da9577 0x2afe28680e502d5 0x19ea2a7c54f0a5d) (w 0x12bc4674ac18eee 0x2b0e321863d115e 0x1df2562c9190a25 0x18dc2678ac7939e)) (q (w 0xe141c586d09593 0xddc1b685549597 0x2b3e29585ee959b 0x2b462c882d30bc9) (w 0x1c2a569c56b0bb1 0x1074368470b9582 0x1e0431b4427884e 0x2a52560c7530f03))))) (q (q (q (q (w 0x103450a4a958972 0xe2409684d2942b 0x1d043a9870e95ab 0xe243a0c591099e) (w 0x2b66095816a95af 0x2afc0728495133d 0x2b6e1a68488933f 0x2b761ee802f13cd)) (q (w 0x144a541c0611505 0x5b24c1c4d11306 0x1a0604386370d02 0x1c442ef871f0ec1) (w 0x194436286ea95bf 0x1662375c0030722 0x2b8e1cb8ae18b66 0x19aa38ec7550e39))) (q (q (w 0x17ca335c1ab08aa 0x1923aac5f704ca 0x24440b540a38146 0x2b9e1f585c295cb) (w 0x2ba60e5856f0aa5 0x144a575c3e70a2d 0x4f45724aed8946 0x18dc3c1870295df)) (q (w 0x1df431b478388ea 0x1b6636c83268efb 0x2b12578c2af0909 0x172c30f4af38916) (w 0x2bde079816e95eb 0x1c0a3a8cac10ea1 0x3cc3c147038e3e 0xb7432d87848f07)))) (q (q (q (w 0x1ddc3be4ac18c6e 0x1ac636786b095f3 0x121257dc18b0129 0xf5a57ec481006a) (w 0x101c57fc3db0062 0x2bf41ab84809603 0x2c161f585149607 0x2c1e1eb8aff06b1)) (q (w 0x188a584c3eb0b8d 0x16cc1974b0b895e 0x2c3e079816a961b 0x1502588c3bf065d) (w 0x1bfc2394b138ab6 0x15cc31347198e32 0x15cc0e58552962b 0x181413e85f0962f))) (q (q (w 0x1b5636a83269633 0xd5258dc3eb1235 0x2c762a88553006e 0x155a58fc3510aad) (w 0x1ae2493c551124e 0x2be616d86b995f2 0xf72590c56b0c3d 0xe0c2ce4b23805e)) (q (w 0x4f416e4b2583e6 0x2ca61cb8b06964f 0x17ca595c1e90afd 0x134a596c60504fa) (w 0x1b5c1934b2f827a 0x1dbe3b7861a8daf 0x15042a381db0ad1 0x2cc61fe858083b7)))))) (q (q (q (q (q (w 0x1dc1e589cd0a29 0x1bd41934b3387da 0x2cd625d86228deb 0x136a388c71f0e21) (w 0x1ae416c4b3782a6 0x166403183a48d73 0x2b1c2684b398b36 0x2cee0998ac78c6e)) (q (w 0x236259ec3350791 0xd342404b3f866a 0x2d0e2b585d09683 0x14b25a2c07702d9) (w 0x694145452d834e 0x7460d081d08517 0xa22298c1a70a61 0x68c1054289834a))) (q (q (w 0x8360d1820c8417 0xa1a107c1a3041d 0x19045614287834a 0x242631c89089587) (w 0x241a2fec5390bf9 0xc6419f49078c86 0xe4e18d8392867f 0xe3a1c8c31b0721)) (q (w 0x66c101438f8636 0x159e29a85668407 0x17fa2b4c5350ad1 0x67413d45ff8a72) (w 0x9e60ce827884f7 0x16aa13bc19d04ed 0xc7421845ab8a6e 0x10b618e842c8863)))) (q (q (q (w 0x71a217c31d085d 0xc6419e41c78332 0xcee18c833a867b 0x1492293c19f0a4d) (w 0x67c2944525833e 0x256e281895a8a53 0x23d221bc0fb086d 0x18fc49f48f58a12)) (q (w 0x2d1e2818944927f 0x27d2353c19d0d4d 0xc6c37549f5906a 0x28660cd8a188dd7) (w 0x2b2a4d8c4ff1361 0x140c4cf4acb8636 0x109e18e8426933f 0x260a48bc503122d))) (q (q (w 0x18f44a7498389fa 0x193e3278002929f 0xa328c6510005 0x192c00146498c92) (w 0xe32680028c97 0x6aa326c6850355 0x1a240d546858d0e 0x1a2634581aa8d0f)) (q (w 0xc9a0d5c68d0355 0x1b8c1b543278da6 0x18de3c2863686d7 0x199a339c7770ce5) (w 0x1c7c33a46678ea6 0x19de36786768ceb 0x1b6a345c7730e45 0x1dcc331468d8ee6))))) (q (q (q (q (w 0x1a463b986908cc7 0x192234ac7730d29 0x1dd434246498eea 0xc9e3ba83268d0b) (w 0x192a367c76b0ec5 0x1dac343464b8ed6 0x1b4e3b586d48d0f 0x1a22001c74d0005)) (q (w 0x1c5432f46898e9a 0x1b5638a86de8cbf 0x193a36dc7150dd1 0x1c5436b464f8e2a) (w 0x194636286508daf 0x420d0c1a10021 0x69c00841b18362 0x65e0cb8010834f))) (q (q (w 0x420d1c1a30021 0x6bc00841a5834a 0x1b164088010835f 0x4236fc8230021) (w 0x209c00846e38fda 0x1c5641980108dd3 0x4238fc82f0021 0x20ac0084723906e)) (q (w 0x463c780108e9b 0x6e2004c0090371 0x3c0dc400d801a 0x6e618f8526801f) (w 0x14a2292c31f0a49 0x14cc0dc4527863e 0x149629985248373 0x2c3a293c5330a4d)))) (q (q (q (w 0x18e447245298a1a 0x1d8e28687828ea7 0xa1a3b5c9c11299 0xedc53e4773839e) (w 0x1dde1c48b3c8eeb 0x1e0e00680090349 0x2b223c2c3b707b5 0x30c2f8478f8712)) (q (w 0x16dc2c047ed8892 0x15842b189229023 0x208e32786aa8ac3 0x209e179812b05b1) (w 0x17ba415c395160d 0x4b4294482f8c02 0x20de22d8ab29067 0x23962f8845d0be9))) (q (q (w 0x25361e789dd02d9 0xf5c559c05d0751 0x9342e34b0f87ba 0x2d260758650967b) (w 0x2c825a5c16f01e2 0x195c2e34b4d8c06 0x2d4656e8554969f 0x83a5a9c5210be9)) (q (w 0x194437c4b5580b6 0x99420d85f28df3 0x2d6616286a696af 0x2d4e132841b16a5) (w 0x2d325adc12d157d 0x15ac4e24b5d8972 0x2b2e2158aca96bf 0x150426787110e61)))))))) (q (q (q (q (q (q (q (w 0xf3a5b0c389066a 0xd641ee4b638dde 0xea45b2c05d000a 0x9942f14b67960e) (w 0x2dae17689a296d3 0x1c025b6c6510e71 0x148c238858b14a6 0x2dbe2128389066a)) (q (w 0xcf25b8c06d1279 0x12125b9c6510dc2 0xcd42a04b758836 0x2de6507870c96ef) (w 0x122256fcadf099d 0x15642e84b7b8062 0x162c10c85aa96fb 0x10be37a842e96ff))) (q (q (w 0xcba37ac0ff0909 0x1d2a5c0c4f709f2 0x106c2404b838ca6 0x2e1646c84cf0662) (w 0x11325c3c3eb1379 0x2e262438481017a 0xd1c5c5c56d0aa1 0x2e3e29085e0971b)) (q (w 0x15425c8c1730909 0x14ac5c64b93868e 0xdc41b685d0972b 0x175c1bb85d2972f) (w 0x2e6e07f84869733 0x2e763a189770a25 0x17f25cfc52b0b31 0x10d42f745fd8532)))) (q (q (q (w 0x17f430d4ba18c0e 0x2e8e30485f08bfb 0x10b25d2c2a704ed 0x2d62f085df016a) (w 0x10b62d7839b0b31 0x1ce25d3c3eb0a2d 0xd1c2404ba98ca6 0x2a3415885549757)) (q (w 0x82a5d6c3470ada 0x5245404baf844e 0x155c1b885529763 0x1c6638c85129767) (w 0x25e25becb7d0a81 0x18ac2f74bb585e6 0x2ee61db8b38976f 0x121a5ddc52b173e))) (q (q (w 0x2e5c2404bbd86a6 0x2f06356816a977f 0x2f0e1ba837b12c1 0x17c25dfc5ad177e) (w 0x18ca5e2c6090502 0x11225e3cb390bce 0x11c25e4c3a50016 0xd1c5c44bcb866a)) (q (w 0x36c5ba4bcd8656 0x2f4620d85e2979f 0x258459c856d0a5d 0x13941974bd38b5a) (w 0x17dc3104bd589d2 0x4360868bbc97af 0x178a5ecc349090d 0xdc0e84bdb84ea))))) (q (q (q (q (w 0x188a5eec5530aa2 0x3ac23b4bdf8916 0x16bc2cc4be18852 0x2f962ba832e97c7) (w 0x2f9e25984a9065d 0x2e4a5f4c5710aa1 0xdbc58e4b938ae2 0x12ec1974beb8aa2)) (q (w 0x39448b44bb8986 0x11841dd88de97db 0x2fbe53e8b0291bf 0xaca5f8c56b0c4d) (w 0x18343104bf384ca 0x2b861cd8ae097eb 0x2fde3bf8a0f0bbd 0x189a5fcc41b0de9))) (q (q (w 0x2ee42cc4bfb8aee 0x97a5fec5ad1773 0xdc44ca4bff844a 0x300e50a89609803) (w 0x2f2a565c4211595 0x18143114bcb884a 0x301e22285f4980b 0x2e12604c25b0bb5)) (q (w 0x145438b89cb0e12 0x302e2d18632970b 0x2f9a606c3bb065d 0x16e43194c0f89ce) (w 0x1fb63f685ee9823 0x1542609c68b0c99 0xdbc5834c15869a 0xe5c1974c1787ae)))) (q (q (q (w 0x1b84190833c9833 0x14c05586510dd6 0x11c426784d10042 0x8ac10546e188e6) (w 0xcc429185409837 0xd3c4948486983b 0x307e30586229253 0x182c1974c21865e)) (q (w 0x30961a18a4c9847 0x187a613c5711499 0x12545624c298c56 0x1b8621286e09857) (w 0x30b619583411711 0x1684617c05b07b5 0x293c1eb4c318742 0x2f8e1cb8be29867))) (q (q (w 0x194a61ac32b09f5 0x1a9a61bc25304ae 0xe0c1ed4c39851e 0x30f61db8a869877) (w 0xf6a61fcb7509a1 0x42c2424c418742 0x180c2f74c438886 0x11140a884da988b)) (q (w 0x23ee1cb88fa988f 0x15ac4c883b90ba1 0xe5c1eb4c4987fa 0x28c61fe8a309897) (w 0x1212545c4031515 0xca45944c4d8886 0x313e5e18a869653 0xd344c88ab307b9)))))) (q (q (q (q (q (w 0xca419684c49567 0x314e1a08b0e98a3 0x1c5c37d87090dc1 0x1aa413b46e18a26) (w 0x315e36b876698ab 0x2c7a62cc56b1829 0xd442aa4b1f839e 0x11642264c5b839e)) (q (w 0x121c05e8b4098bb 0x79c2aa4c5f869a 0x15441bd892698c3 0x1dbe3b7851698c7) (w 0xb6a5f4c34317d1 0x79c0e84c6585e6 0x31a61de832e98cf 0x16f2635c5730c41))) (q (q (w 0x1c742e44c6d865a 0x31c61fc893f18df 0x11ca639c34507b9 0x240c5cd4c75884a) (w 0x31de21284709737 0x31e61a084430901 0x31ee26786fd08ed 0x12024c2c98505b5)) (q (w 0x265263ec43f0682 0x2f0c5874c7f897a 0x1742640c32906de 0x18343114c839852) (w 0x321e1df8632990b 0xeec3198467065d 0x322e46f861e9913 0x26524e2c9c5065d)))) (q (q (q (w 0x100c5264c8d8802 0x32466378516991f 0x682649c13309a1 0x121a64ac033017a) (w 0x1a541014c97869e 0x5ec3c84c998c9a 0xa5c05480ce9937 0x77410e812108ae)) (q (w 0xc5c0b1816109a2 0x1c5c36686770e12 0x1342067c2f30e42 0x115c347412197f2) (w 0x5840ee821d0766 0x12c4243416382c6 0xece32e894e843b 0x210a22bc2f31345))) (q (q (w 0xb1c427468f8306 0x327607f87b297f3 0x327264fc2f3062d 0x144442789af0946) (w 0x328629585a0993b 0x328e24384591259 0x2b12652ca91069e 0xe244204ca78946)) (q (w 0x4d409c86509953 0x91c124864c9957 0x4dc09d864e995b 0x13cc277832e995f) (w 0x13ce20789e289df 0x32c612382490355 0x32ce007800d1015 0x319a65ac2c50ca5))))) (q (q (q (q (w 0x246594c67805e 0x118c22c85ee9967 0x112265cc52b196f 0xef42ce4cbb88b2) (w 0x1baa65fc32f197b 0x17742a74cc1809e 0x137e23084de8a9f 0xea24f4c0e513d1)) (q (w 0x1bf42384cc3876a 0x315c2fe46fd89aa 0x315e321890e8bfb 0x3316046808b1015) (w 0x301a663c37b065d 0x175a664c80b12a2 0x2a0c4054ccb845a 0x14240b64ccd8172))) (q (q (w 0xd0c1974ccf825a 0x1efa669c4e719a3 0x335615c89b7096e 0x2adc2cc895518d1) (w 0x33661858a4899af 0x237c57f4cdb8386 0x24bc4dd834f090e 0x337e04a83da99bb)) (q (w 0x1202670ca4d128d 0x10146704ce391be 0x2e44104ce5925e 0x2a4401683d899cf) (w 0x339c26d4ce9869e 0xd0424483d90116 0x24bc4dd8ce919c2 0xf6a670cce5128e)))) (q (q (q (w 0x339e672892f0116 0x33a61a7808d07b1 0x33825bec72f16f9 0x33864dd89470882) (w 0x33a46708ce71041 0x3386672892f1376 0x339e1a7808d07b9 0x12045f382bd100d)) (q (w 0x24bc67083951376 0x4444104ce9928e 0x2922675c9bb0216 0x12d45238ceb19d2) (w 0x33841cf84810912 0x26ec4978341128e 0xe045f3880699d3 0x2082676c5590ab6))) (q (q (w 0x26ec674844119ce 0x24bc4a3839f19ca 0x33864a38a4d19c2 0xe7c672c8df07ad) (w 0x33be20183d699d3 0x30c266ec02d19b9 0xd04410832f077a 0x24bc2cc89bb069e)) (q (w 0x338c55b4cf1948a 0x16c4104ce3949e 0x33c466b83df005a 0x10fc219852f0b42) (w 0x26ec5228ce30882 0x252a66bc947125e 0x201c4d389f319b2 0x18ac2e3861f0eae))))))) (q (q (q (q (q (q (w 0x335c52886350b46 0x33843c5824f0a76 0xc5c176863293e7 0x336631a87570d9a) (w 0x33643a98c8b100d 0xa84144475387c2 0x1d4c31782eb0616 0xa4c0f2866a8ea7)) (q (w 0x146452085a50b4e 0x16342ef85e5013a 0x1d6c33489770e9e 0x1a74351890514ae) (w 0x1d4c3f8894b03fa 0xddc401824f13e6 0xcbc46f835b0806 0x208402d805909ce))) (q (q (w 0xf7c1f0806d19ba 0x1fac497863507ae 0x1e2c3fd87fd0fe6 0x110420d8a5119c2) (w 0x10fc4fd88050866 0x14ec66b89bb128e 0x19ae34386e683cb 0x16942d3838f0526)) (q (w 0x16442ef85e5037e 0x1cec3ac823d0b1a 0x1a763ab874f134e 0x7923a9c5a30b8d) (w 0x251c4dd892f149e 0x279a0f2c94709ae 0x100c54683dd005a 0x24bc4dd8a4d0682)))) (q (q (q (w 0x27ce0f2894719c2 0x14646768a650e35 0x120424588df06fa 0xfe452684e70682) (w 0x26ec31a89f31006 0x1e2c3fd8947125e 0x2d420f2c1e519c2 0x2d0452688df06f6)) (q (w 0x7943ff834d19c2 0xdf64a389bb125e 0x2f9c1978b8d18c5 0xd3452283950a62) (w 0x10fc49781e50ffe 0x14664a389bb0866 0x14644f9c8df1321 0x7943ff892f1376))) (q (q (w 0x1d3c3a9451986fa 0x14c43a9c9050b3a 0x200c60a824f0482 0x2b3454583770376) (w 0x139c410832f00b6 0xf7c66e83e100da 0x33843c586351322 0x24bc0f287ff069a)) (q (w 0xdf4219843f0882 0x2eca520c9471376 0xe7c298832f192a 0x121c5208a45072a) (w 0xdf421f84330a32 0x7943ff834d128e 0x121a0f2c9bb125e 0x9021bec481192a))))) (q (q (q (q (w 0xaf445945198ea6 0x3394240475397ce 0x2922520c92f1376 0x12246748ceb0ea6) (w 0x29041ca8903148e 0x26ec2408947125e 0x24bc52781e50a06 0x8fa3a9c9471376)) (q (w 0x1a941204a41934e 0x135c619892e8d4b 0x29164dd89470ea6 0x2b3429881bb0a31) (w 0x14661bb83e10aa2 0x7f41208cdb10b1 0xf043ab869d134e 0x106c40f88a90996))) (q (q (w 0x110441080451162 0x27dc66b89fb14a2 0x255401688f90a32 0x101446a879d00ea) (w 0x24bc1a08403115e 0x291421983bb065e 0x251c3a9843f09ae 0x18d40f285031376)) (q (w 0x172431388ea8d3b 0xb447c85190d3a 0xf8426b843f0c6a 0x25541bb834111be) (w 0x1d420188af11aa 0xeec19784050f3a 0x251c4dd87530866 0x794281892f148a)))) (q (q (q (w 0xcbc1a084d707be 0x26ec3a984330776 0x7964978a45128e 0xc5a28ccabd150d) (w 0x3174243469d92be 0x208605d81a48ea7 0x24be26d845b1819 0xa84143494786da)) (q (w 0x26ee2fa85ef12bf 0xf724fbccc307b9 0xdbc1ab49fb92d2 0x1104522c489090a) (w 0x292621f85f4948f 0x10fc2f782a10be9 0x294610a8a16949f 0x10fc52782870be9))) (q (q (w 0x155c0f481d094cb 0x328c2444b518aa2 0x2e6c15c87bc981b 0x30ce1ef83dd076a) (w 0xae445384b70f79 0x30cc0bb84870576 0xf6a0bbc30f1082 0x30ce4ab85810772)) (q (w 0x12dc651c2bb114d 0x335e0fe823c9987 0x210a512ca2505b5 0x11642434cd599aa) (w 0x1e7266cc34f1522 0x92c4578cdb8816 0x5345104cdd849a 0x193c15b81aa9443)))))) (q (q (q (q (q (w 0x7ec670c26f04ce 0x1adc11e82d903ea 0x18d418b86c7120a 0x338e40f88a910da) (w 0x1662672c34716a1 0x163a60dc5a11836 0xdec2aa4ce98e7a 0x1214546851899d7)) (q (w 0x33c61a6855699db 0x251e1ef894707b5 0x2d42679c347065d 0xe742d04cf5869a) (w 0x7140df8a1699ef 0x18cc1df84fa99f3 0xa2c150862099f7 0x33fe127879299fb))) (q (q (w 0x1672680c17103c9 0x5cc0f24d038b46 0xf6c13183de9a0b 0x32943d8839f04c7) (w 0x341e3de8ced0882 0xe5419783411735 0x3426676843304c6 0x202a685c6950c99)) (q (w 0x32941318441073e 0x21040b9830f19da 0x3404187884309fa 0x1d6c2f14d0d83ca) (w 0x34464d3823c9a1f 0x344e3ce84fd0f35 0x34563df84fd0f79 0x341a68bc44119d9)))) (q (q (q (w 0x341e2658d090572 0x7d40fd807319c1 0x1adc11e824105b2 0x327c09986c7120a) (w 0x207c42c87dd05e6 0x18d427e886d1152 0x229c54e872880e7 0xfe415d83311986)) (q (w 0x344c039889b02ee 0xae468a817902fe 0x34340e1824d1a0e 0x7946808d05061a) (w 0x1ba40d08bb280e7 0xe541cf8531065e 0x10fc2198441073a 0x5cc6528ced04c6))) (q (q (w 0x5de03981e51a02 0x1ca642184fd1081 0xf74682896915b5 0x5dc534834d11d2) (w 0x27ec56d407380e6 0x24b20bbc34d11d2 0x228a4b4c45908f2 0x34524fdc8af09fa)) (q (w 0xcbc61984b70572 0x5dc652807313f6 0x2a34244830f0e52 0x30ce23081e512d2) (w 0x7f412285590ee1 0xee453585d70ba2 0xcbc4ab83db072e 0x121c198834108b6))))) (q (q (q (q (w 0x29a40e18c33090a 0xc346528a6702ee 0x27ec0f2830f0e52 0x14cc50b407380e6) (w 0x5cc0394729863e 0x29e4197407383ca 0x33b421989690ee3 0x25a41ca826292d3)) (q (w 0x1ce68080731a0a 0x284a131c955125d 0xdec2434969949a 0x121a4fdc5d1172e) (w 0x652533c37b06e2 0x2f0c275820d0146 0xca418684871736 0x27ec53385d90462))) (q (q (w 0x7940b8826312d2 0x28ba051c0731426 0x299c051836f0c4e 0x7941878a2d12d2) (w 0xae43dc40a380e6 0xca41a4894104c7 0x22140518a59149a 0x7941878a2d0a02)) (q (w 0x189a051c0731426 0xc3c5168a2f19aa 0x25a453389fb83ca 0x33b2051c0730146) (w 0x794509817109ae 0x1ee40bc87d692d3 0x25a40514a2f85e6 0x28bc18b40a380e6)))) (q (q (q (w 0x2aba4b4c24d0572 0x7cc0fe85a30b36 0xbcc1fc82d70b8e 0x5e40bf87d70f2e) (w 0x140412681e50c6a 0x195c2f2852104c6 0x1b1c36486b70eb2 0x1404429827112d2)) (q (w 0xc3c516830d0c6a 0x33b421f8a2b0836 0x7940518a1302e2 0x299c52640a380e6) (w 0x284c05189fb04c7 0x52c68b40a380e6 0x1cc50981e50146 0x7940ba81e502e6))) (q (q (w 0xbc018855680e7 0x12141a385188147 0xd1c24345198912 0xca44aa8c5292d3) (w 0x27ee68185c692ab 0xbcc509c4eb0fb1 0x224c0fe869b1457 0x224a516c635073a)) (q (w 0x7cc0fe865713f6 0xbcc64f869b0d92 0x270451684eb0fb2 0x1cc4a189990c6a) (w 0xc341fc824f09fe 0xf842e349fb83ca 0x16741ed8a2d8b46 0x7f432b8893147a))))))))) (q (q (q (q (q (q (q (q (w 0xc5c34d86c903e6 0x1cc4cc863505e6 0xc3442a4a2f849a 0x23c0bd87d9145e) (w 0x26640f289fb0f32 0x7924fdc4ff00e6 0x28b457f4a2f861a 0x7f44498a3d0b3a)) (q (w 0x1adc32b82db03e6 0xbcc18b86c70d92 0x5340a587d912ea 0x266431a81250286) (w 0x93451789c11286 0x28b603981e509fe 0x250c4cc8a3d128d 0x169c3944a3d80e6))) (q (q (w 0x99e02580b104ce 0x163c2c8801b037a 0x1cec11e82db05ae 0xc5c36389050d6e) (w 0xe0c187883f1456 0x250c4cc8635128e 0x28f444981fd102e 0x27044fd806d145a)) (q (w 0x79427f824d145e 0xc3c42149fb80e6 0x28be27587dc945b 0x1cc4fd894305e6) (w 0x28840098ce294b3 0x1b44568a3d024a 0x79411e824103fa 0x1b1c48280731286)))) (q (q (q (w 0x29644fd824d062e 0x99c2c74a218c6a 0x8fc16b82db0b22 0x7f448286b70e76) (w 0x22b436381c1037a 0x28f418b8a210706 0x210c0ba8171128e 0x250c4cc81e50c6a)) (q (w 0x27ec126881f00e6 0x99e0f2830f14b2 0x2702225c45b0895 0x1cc0f28267061a) (w 0x225427f88ae84cf 0x22aa482c26700e6 0x277c2e949fb8386 0x148c2d182451352))) (q (q (w 0x1b1c2c8858f062e 0xb5c35d86b714a6 0x26a644b8a2b04e2 0xc5c1258a5f0d7d) (w 0x794187883f0c6a 0xd1452d4a2180e6 0x1114197897514b3 0x99429085f5156a)) (q (w 0x1adc39d82d70b22 0x7f44d48a210d8e 0xe541cf8a3d1126 0x20fc0ba89470706) (w 0x5c418689c1061e 0x250c13389051332 0x28ac31a81e500e6 0x250c0f2830d1382))))) (q (q (q (q (w 0x14b45db426780e6 0x26346698b97088a 0xcac2018a5907ba 0x251c1cf8a3d149a) (w 0x5d4482826709fe 0x26644a181e502e2 0x33742eb49a980e6 0x163c18b85a3048a)) (q (w 0x1aec35b8a530d8e 0x251c1c1863505ae 0x22b40fe8999120a 0x250c0b88175147a) (w 0x27044d488b104e2 0x13fc4218073061a 0x5c60f2830f04ce 0x5e431ac2b90f7d))) (q (q (w 0x210c0b882f30fba 0xc344e0826709fe 0x1ce03981e5061e 0x8f20b8c56b0aa5) (w 0xae455641e58376 0x99e4c080730302 0x2652482c34319d5 0xc3c42049438ae2)) (q (w 0x99e282898104ce 0x20da4ccc3431329 0x1fb24d4c32f0a56 0x22824e0c60109da) (w 0xdc41ac4a218a46 0x2a8428f8c1e9457 0x192434981c68a3f 0xd661b78358947b)))) (q (q (q (w 0x19e0338069142d 0x1742034c5230bc1 0x331c3104a5b8aea 0x29a63008a5f8c46) (w 0xa742cf82e3050d 0xb8e2d98633076e 0xb8c3118cb714d1 0x18042f885ef0186)) (q (w 0x166c1dc85a085c7 0x1e4043878a8b3f 0x1fd403a879694d3 0xcd41e64a6b94d2) (w 0x2abe1f785c894f3 0x244a619c6a10485 0x70c4d24c53810e 0x27ee4fd8842934b))) (q (q (w 0x2e9a661c0f308e5 0x4ac3eb4ba78c7e 0x1f92663c8530fea 0x338643088030256) (w 0xf2a671c5b10b35 0x18fc5734d0187d6 0x2986530863695cf 0x340e00680090e29)) (q (w 0x3c0068009101d 0x341e22d844c9a0b 0x3c004800d0dc5 0x343623386109a13) (w 0x14ac2ab4d138c66 0x346629585529a2b 0x346e18085b51a25 0x166a68ec45b0891)))))) (q (q (q (q (q (w 0xfe44424d1f8b6a 0x128c3d54d2187da 0x128c3de4d238fd2 0x272c1e54d25914e) (w 0x34a62d685d29a4f 0xf2a695c3890791 0x110c5224d2d8712 0x136c55e83a69a5f)) (q (w 0xcc45b1870e874f 0x18043194b63899e 0x34ce29188469a63 0xe2e1c58385084d) (w 0x16f631983bf0b79 0x34d62428afd0225 0x1884311837b1655 0xda400b80389a6f))) (q (q (w 0x5c32f81aa802f 0x5e04d809d042e 0x1b8a10bc32d082d 0x17121b4c08b011a) (w 0x34ee1268d398ab6 0x154c2a8836d1401 0x17a42974d3d8af2 0xa3c0568ba49a7f)) (q (w 0x3506346864c974b 0x26f26a1c56b0ba5 0xf843fd807312fe 0xeec20b4d458822) (w 0x6446a28994882f 0x16e46a28c89060e 0x14540678ac49a8f 0x190c3fe87eb0266)))) (q (q (q (w 0x33c27187f8819f 0x103c03987fb065e 0x1fc43e68d47082a 0x35146448301060e) (w 0x18ca067c5b907c2 0x188a6a2c60d05fe 0x190c5624d4788c2 0x352e28880731a93)) (q (w 0x17426a6c5771905 0x2fec46f86210c56 0x18ca6a7cd090aee 0x32146844d518b5a) (w 0x35243fd4d5397f6 0x15d44ca8d5580e6 0x17426abcd530916 0x2a546aa4d598c62))) (q (q (w 0x3564319848b0b6e 0x354c6a788df0c1a 0xe242694d4f9aae 0x355e209832e9aa7) (w 0x11345c4800706ad 0x356e5f38cba9ab3 0x24026aec1fd0b19 0x2e7a6afc37b06de)) (q (w 0xd0c4d483970b66 0x3586031820a9353 0xdc41aa85191775 0x2ec6b081b317ba) (w 0x1c0618283017e 0x14662ca89a90a56 0x358e4d485951775 0xe6c6b2cab5065d))))) (q (q (q (q (w 0x1b8c1a58d631acf 0x1466031852b0a32 0xd2c5dd852b1acd 0x16544d4851912a2) (w 0x1c224451980c6 0x110c3714d6386aa 0xe6c6b14d6786a6 0x11143714d63865e)) (q (w 0x358c194834b1672 0x14642fa88e51ace 0x26a4295859500c6 0x11141d186e28a33) (w 0xd1c1a58bb71792 0x167c2cd89a90656 0x35942cac52b0a32 0x2f2629585190b3e))) (q (q (w 0xe940028ba106a9 0x167c2ca832f1792 0x14664d4852b0a32 0x2e7c586852b1741) (w 0xf942fe45958a32 0x195c3b685c307d2 0x126423887010df6 0x106c22f81230f5a)) (q (w 0x181c40185ef0c72 0x2c342278cb90b5a 0xd542ac802b006a 0x141c2ca87f7163a) (w 0x17743fe87f30ff2 0x26a43fa83310a56 0x14645cf85a3100e 0x2e7c55a8b0c8057)))) (q (q (q (w 0xae015852b0a32 0x8f453582450149 0x176440145958486 0x1e2c53483cd07de) (w 0x9f45d145fd814a 0x79c6848bdd0df7 0x165435186f10bfa 0x1fd41988a3900aa)) (q (w 0x16840f98b9f0456 0xdcc1b8836d0a32 0x6ec1a389a91336 0x156295802b1766) (w 0x1eb22cac445176d 0x266e09185fd857a 0xa142fa8c95016e 0x34240e587ef1836))) (q (q (w 0x16845cf822b0c12 0x1b8c2ca87ed0a56 0xd2c1b98bb300aa 0xac195836f068e) (w 0x14ac4038519173e 0x17c413e82e28057 0x16d44ae89c880ab 0x17c413e8b171a12)) (q (w 0xd2e295860105c6 0x1bec684402b8056 0x7a4002820716a2 0xac480852b0aae) (w 0x17c4140820a840f 0x8ac68485198c12 0x2404295855703d2 0x14622cac2070056))))))) (q (q (q (q (q (q (w 0x1466103852b036e 0x2d423b9c7730dc5 0x155c3b980070506 0x200c31c8ac88ee7) (w 0x106c2ca8b9f0706 0x18042218981100e 0x17d422287f90be2 0x342410282070ee6)) (q (w 0x14ac2ab81e90a32 0x175a4d4c02b1202 0xaec3f74a69819e 0x29a44d486e3039e) (w 0x1dcc2f88601100e 0x14646848225040a 0x155c0f482070b2a 0x81e01589010a56))) (q (q (w 0x155c5a880331335 0x17c413e829f0fde 0x318c684837f0c12 0x16b42da88070b06) (w 0x24042ab81e90696 0x14ac103859b0056 0x81e15884868057 0x1e0214fc39d07b5)) (q (w 0x31ea158c523124a 0xddc2c1434b884a 0x124c24c87be8a33 0x1f2c24a88b28b2b) (w 0x128c3dd45958b2a 0x30c1454773911a 0x17d2492c2a10bd6 0x1dcc44c499b8836)))) (q (q (q (w 0xdfc05245958b2a 0x12041b88b028ee7 0x106c3888c929353 0x2b2608287f694d3) (w 0x2c36203841514d5 0x17bc05d82af12bd 0x239465b8435090a 0x2ede015880492bf)) (q (w 0x2f2619483a911c5 0x1fc263dc53f0481 0x20f26b1c30b061e 0x20f26b2c84b07d6) (w 0x1ec3284d67810e 0xbcc4be4d698db2 0x137e25684de92fb 0xda2133c46b04cd))) (q (q (w 0x14245974369811e 0x1e0e0078782965f 0x330a6b5c40314b5 0x141463a4cc38a1a) (w 0x2b562838ad498eb 0x2d123bbc5070eed 0x14244a24b458a1e 0x2f2e2838bca928b)) (q (w 0x2f826b6c4b31799 0xdd46404be18a1a 0x2bde2868af69903 0x1ca262bc50318ad) (w 0x18fc5824729833e 0x346e0db8d1a960b 0x10ba69dc6391a75 0x18e448a442f863a))))) (q (q (q (q (w 0x2b5e2838ad6922b 0x2c6a415c3291055 0x141437e4b1b8c7e 0x33e60cc8cf88dfb) (w 0x27a22b0c5350ac1 0x18ec3b749e98a1a 0x14362868b4a8edf 0x2d823b5c9e10ed5)) (q (w 0x14045d349e18a16 0x1b8627e86e09697 0x30b25b0c50518ed 0x14046804ba78966) (w 0x2c162808b0498ef 0x2c6a680c4fd1769 0x141c3c74b1b8a02 0x2f4e1948bd28f1f))) (q (q (w 0x2dba1a5c5050695 0x1e41e645058a16 0x13fe27f833507da 0x18603084d90751) (w 0x248a5b7c02d16f5 0x148c2a14b7b8446 0x35c61ce89469adf 0xe926b9c3350a89)) (q (w 0xd5c2434d75876a 0xcc41c186fc9aef 0x2ecc2c146fd87b6 0x35842cc4d798aa6) (w 0x82a6bdc59b1ac3 0x27245cf8063044a 0x35fe5d485669afb 0x36063ce83ef10f9)))) (q (q (q (w 0x24006800f0e45 0x141d086469b07 0x361e1cf89469b0b 0x22c444d8c751119) (w 0x362e1c485909b13 0x1eb2021c37f0085 0x10942ef4ac99592 0x363e6868c109b1b)) (q (w 0x24006800f034d 0x364e00781a09b23 0x134a360c6890d81 0x10fc2f74d958706) (w 0x2bf621f8afc9b2f 0x366609481270ca1 0x2cda6cdc0e10ca1 0x1ac0b24b378746))) (q (q (w 0x59661b86d880d7 0x16f46898c6d0c21 0x31b63058d468c23 0x36761bb83750c4d) (w 0x1e2a6cfc1050f59 0xe0c26d4da1849e 0x201401588009b47 0x243c37883ce8057)) (q (w 0x369e27080729b4b 0x5d40b98a7f07b5 0x14243d68aad00e6 0x1cc28e8da70f7a) (w 0x2ab628e807294ff 0x1cc53f84e11551 0x34004874c94ff 0x240d14aa9801e)))))) (q (q (q (q (q (w 0x2440a4da9801e 0x20f26d5c00f001a 0x175a6d6c8810386 0x4ac3ed4daf9912) (w 0x36ce0b689451b63 0x33a60fe8ce91291 0x18826dac56b17b9 0x148c44f4db78c02)) (q (w 0x21f41c4889a9b73 0x36c609e8db09b77 0x36f607980e30f75 0x36fe41c81fd1091) (w 0x329a6e0c63b1379 0x1cc42c87b50c76 0x3c004898c994f 0x18ec48d4dc3801a))) (q (q (w 0x4cc09e87cc9b8b 0x141c28487f49b8f 0x1fc407288549b93 0x39441f4dcb8f6a) (w 0x20f26e6cdbd0f66 0x2512696c8491a5a 0x1ba26e7c23f1272 0x3746006800f0012)) (q (w 0x259a681c00f1a05 0x1fc407180750386 0x374e3da879310ba 0x373a4b2c965199d) (w 0x344431b4dd580ea 0x213c0e188c49a23 0x376603a89449baf 0x17626edc1fd1ba9)))) (q (q (q (w 0x10fc6764ddd8816 0xdb41ba88d29bbf 0x2c14043890c9bc3 0x2536287894c921b) (w 0x378e19a8087079d 0x90411e804d14a1 0x379e46b85c49bcb 0x8f268fc2051a3d)) (q (w 0x93418b4de983e6 0x175620585d49bd7 0x2ac6f6c26f0555 0x76414c81aa9bdf) (w 0x18344f24df18a72 0x37d6043887c9be7 0x5ba6fbc08712cd 0x284c4454df9810e))) (q (q (w 0x21240e188be9427 0x233a6fdc2411292 0x12126fec6410c7a 0x26142694dff8176) (w 0x38065c087d8930b 0x5b24bec64312fa 0x1fda701c13d00ea 0x61c3dd4e0580ea)) (q (w 0x38260c487d89c0f 0x80a705c18b0f75 0x383611e8241009a 0x1e62575c49f15d5) (w 0x6c0e34e0f830a 0x1e62708c23d047e 0xbbc65a4e138312 0x32d6126831705e2))))) (q (q (q (q (w 0x384270ac06d053d 0xf72348c64d0d22 0x2345064e1180da 0x30ee0368c3a9c2f) (w 0x2bfa70cca530b19 0xe7c64a4e1b87c2 0x387e1ce8afe9c3b 0x3886045839f07b5)) (q (w 0x1912711c1871119 0x15ac3104e258272 0x38a626086229c4f 0x16bc715c3970b39) (w 0x16bc1cd859c9c5b 0x38be12c8aae8737 0x38c62fa88e50891 0x1912719c17d0fb1))) (q (q (w 0xc1c40c4e3581de 0x15bc6944e37860a 0x16e45cc8b809c73 0x38f624d86d89c77) (w 0x293271fc70b15a9 0x106c5634e419732 0x391632189a29c87 0x2f42229c4530bfd)) (q (w 0x13844c04bd18bee 0x9c435c4e4780e6 0x392e1f58dc09c93 0x1a6a17bc2f70c99) (w 0xd842b44e4d810e 0x1ae2727c5430a8e 0x18dc358826f1bde 0x37be2b8862684df)))) (q (q (q (w 0x2c462eb8a071621 0xae4728c1810f75 0x90c0b482aa9ca7 0x389609a8e249cab) (w 0x3a471a4e578c9a 0x29860fe8a609c6b 0xb8c4e3889304ca 0x15642a185211cb3)) (q (w 0x1cb40e186010c42 0x225272dc83f0efe 0x91412685591a52 0x6401082410a8a) (w 0x7ec0fa81ab0c9e 0x298416b82ab1126 0xad472d889704e2 0x269c358872d056e))) (q (q (w 0x18dc3bf826f130e 0x205c44788690efa 0x70c446864300e6 0x9be42a89ab107e) (w 0x9141268d431129 0x7f42c6823d0b46 0x3964290852b1126 0x1df431b8a57134e)) (q (w 0x16cc4e44e599122 0x29840f984bb1126 0xa9416b89210f76 0x20fc3be89870572) (w 0x223432188911cb2 0x28c272cc85500e6 0x114c2f24e5b8c16 0x1da429284538bc2)))))))) (q (q (q (q (q (q (q (w 0x397632686530d16 0x7d472fc2b7056a 0x1df44c3875b05ae 0x396444b827114c2) (w 0x20fc42a8817111e 0x184c446864300e6 0x398629582e29cb3 0x9be1378e591355)) (q (w 0x156430f84bb0d7d 0x13ac3f685210a86 0x70c30084f709f2 0x284c22a89829cb3) (w 0x193c05785e30bfe 0x1da40fd82d10032 0x6ac329823d0482 0x9c415582b70626))) (q (q (w 0x1ac43968e59112e 0x18dc3bf875b134e 0x223c43481c30efa 0x22343218073102e) (w 0xbcc3ec82ef05e2 0x2e746ae45ff8c26 0x1484295848b1126 0x13ac2b887ed0c3e)) (q (w 0x34c42d184f71702 0x223432180730c02 0x335c72f49839122 0x2e7613882f10626) (w 0x335e0a084eb1115 0x335c327813f1425 0x114c29281fd1582 0x1934329868b0ed2)))) (q (q (q (w 0x2e740e081bd0356 0x1df431b875b134e 0x17fc4c1889704e2 0x1cc40b888f10d2) (w 0xbc4176888d0c86 0x184c17987d905de 0x20fc42a826f1356 0x17fe5668a6284df)) (q (w 0x6ac29285fb0bc1 0x1ec327468b8e4a 0x7d411e4a138102 0xa1e061828683eb) (w 0x171c2e283650acd 0x175a2b3c21b0446 0x1e6420a8b9d8b5a 0x914126824b112a))) (q (q (w 0xbcc27a87d899af 0x398e6e687f69cb3 0x1762588c4611621 0xbcc7194e65880e) (w 0x20fc72983109c67 0xe244c2426f84de 0x28e402f89469ccf 0x1c1c252405f8b42)) (q (w 0x8c42ce4327864e 0x16ec5f244a5844a 0x355a2ddc5d70bb2 0x16ee2dd8707881e) (w 0x20625f2c1fd05ad 0x1e646abc25d04b6 0x39a6122869b00f2 0xb6c16b80b11871))))) (q (q (q (q (w 0x226416387ba9873 0x281c52684489cd7 0x24842f78cb70506 0x25d2736c6010be2) (w 0xb142d4497581f2 0x36dc1bd8b809cdf 0x8b46c74e719242 0x2dac3194e739032)) (q (w 0x290a73ac6430c12 0x91473a852f1ac2 0x1cc0da81b71406 0x2daa6b0c5ad111a) (w 0x39d6446864300e6 0x258473bc3e11b81 0x2234039881903da 0x39ee0dd82b29cf3))) (q (q (w 0x244c4d380db0482 0xc3c3fb80750c6e 0x290c60887990bd2 0x39e4112822d04b6) (w 0x22343218073048a 0x2e041844e7984de 0x2e640d98c891cfb 0x226473c8b9d1406)) (q (w 0x363a73ccd610b5a 0x1664031820b044e 0x358473c852f1486 0x14ac37d4d618b5a) (w 0xb6c59284d29cf3 0xc5c36386b70e12 0x222c55587d905e6 0x298a73fca4d1702)))) (q (q (q (w 0x97c73f8e818826 0x2e72741c5ad048a 0x6d40db8e831cee 0x2234321807310aa) (w 0x20641138c889d07 0x27245ce8e391732 0x25f26bec5ad1afa 0x79c4b083e1159a)) (q (w 0x223403988550ade 0x25f66be8e73048a 0x1e64205868110f1 0x1fdc0958e750496) (w 0x322471b87d9061e 0x25f45ce8e391732 0x21542d68d611d06 0x2234321807304de))) (q (q (w 0x6143ec46819132 0xbcc700497d85e6 0xfc41fa8e3c9ac3 0x1c5c4a78513196a) (w 0x93432e86c7196b 0x223c4348681112a 0x190c0398855102e 0x23ba340c899111a)) (q (w 0x1f6470788ef80ea 0x18dc4d384571292 0x30e26bec8550c86 0x35f4700c2470626) (w 0xa8c447881903aa 0x18dc32d81fd04de 0x35f62ee88550c86 0x25243cc88ef0fb1)))))) (q (q (q (q (q (w 0x280c122825b08ae 0x18dc4d381b30b72 0x1bec6be48ef90aa 0x2e0c2d54a0384de) (w 0xbc417782c51707 0xccc3694d7d9346 0x1d1c2a08879089e 0x1564205840f065e)) (q (w 0x175c5cc87990b56 0x91412582470ba6 0x16442d183af1afa 0x280c44b85231aba) (w 0x21a42df8e6b11de 0x7f444c8817111e 0x1cb43be8a571122 0x190c42a80730efe))) (q (q (w 0x93465a48ef911a 0x197436388ef112a 0x205c44788690a5a 0x2264446864300e6) (w 0x16aa477c89310aa 0x35742c88a03875e 0x1a426beca57196b 0x38de17882ef058a)) (q (w 0x223c31b89a3134e 0x1cc13782a3102e 0x7f444c888d0c86 0x1a9a71ec53b10aa) (w 0x39ce16b82db025e 0x39cc35d8a531969 0x194c29087d90e96 0x223c14686fb060a)))) (q (q (q (w 0x7f413782a3102e 0x7c265ac5dd10aa 0x155456683550076 0x15bc0e585d91bba) (w 0x15b420985d88077 0x18cc2db8a7c9ce7 0x9f43048cb50be6 0x16fc137803b1032)) (q (w 0x2aac733427d9ce6 0x21e419784e31116 0x3224205840f060e 0x358413e85b90bae) (w 0x9f6739885503fa 0x1f64095817f0fed 0x7f416d818510aa 0x39ac32d897d10aa))) (q (q (w 0x38f412587990c6e 0x224c446864300e6 0x268a477c8ef10aa 0xe0c1ec497d849a) (w 0x1a0634088ee9557 0xbb44bc848b1241 0x38ea477c5ad1a62 0xbcc10587d9044a)) (q (w 0x290c2cc89a300c6 0x190c42a88ef0a5e 0x313c61048ef8b5a 0x2e745cc8799081e) (w 0x16b447782450496 0xebc0df8b82881f 0x265c6ae8591047a 0x148c3be878114ae))))) (q (q (q (q (w 0xbbc3ec8e71112e 0x223c4d182f105e6 0x21540fe85bf102e 0x32d6736826e91df) (w 0x194c1d7874b0b55 0x9ac6b0cd5d0b22 0x148c3be8a6114ae 0x205c4478cb5112e)) (q (w 0x91442a81fd0b7e 0x32d647782470492 0x225c2918d7d0ef9 0x1f643298e710e96) (w 0x91c65a82f305de 0x14b40fe88ef0492 0x223c448840f1126 0x16fc3218855102e))) (q (q (w 0x189c495859c881f 0x21e41768e6903e6 0x367464448ef9462 0x34a4645860b11de) (w 0x2fd432185ad12c2 0x2062477c40f0ad6 0x350c3cc85b90076 0x2fd44d182450496)) (q (w 0x2e0201dc26f0ad6 0x154440c85b9172e 0x1f644c18531162e 0x23bc01d82ed05e6) (w 0x103c29d856b17ea 0x2234321807310aa 0xc3c3fb440f84de 0x22541268e7491df)))) (q (q (q (w 0x189a6bec681081e 0x168c2e2855915e6 0x14bc32e874f1af6 0x391417987d91ce2) (w 0x2234321807310aa 0x1b43b986269c77 0xfe4245823f0f32 0x894114899707c2)) (q (w 0x1e044de8ac503e6 0x34c42978e7f0b36 0x1cc42a8e3b0b6a 0x2254126888d0c86) (w 0x122c58a4773881e 0x18cc30688190a26 0x72c48284c69c77 0x189c40c860b0976))) (q (q (w 0x17142ac8bf50c42 0x21e471d85a30b66 0x25ec32b897707d6 0x223403986c90d96) (w 0x24161b785548d93 0x20642b881cb162a 0x9bc319860d1cfe 0x2414263497b90aa)) (q (w 0x206430584bb0396 0x24165fa86210c4e 0x241471dc5711701 0xbcc3ec897b0b66) (w 0x9bc42a86c9062e 0x1b26446864300e6 0x9344bc848b0c4d 0x36542ce49058ae2))))))) (q (q (q (q (q (q (w 0x1c2411e81f305a2 0x1c8438b81bb134e 0x122c1b785130aaa 0x1f64275888b0c4e) (w 0x39fc2b8890505e6 0x35f43b986c90b6a 0x2234321807310aa 0x1a042078895049a)) (q (w 0x9343218b6a8d93 0x9d43b484528ee7 0x13c67c8653120b 0x16444a4823d03b2) (w 0x1e0452b875b132e 0x21a444b85230efa 0x25ee0fe8817111e 0x180441b84eb0fd9))) (q (q (w 0xbcc17787d912f6 0x224429689a305e2 0x224c44a824d0c26 0x2dae1268e4492f7) (w 0x383a2dec60d0b79 0x122c1b784c7127e 0x25dc31086270c16 0x15440dd823d0d46)) (q (w 0x93444680730aa6 0x14c471d840f112a 0x2dac17987d91306 0x7f43b9897b0a76) (w 0x103c44a86c91126 0x190c03988550d02 0x3a045c0440f911a 0x1df452b85908d03)))) (q (q (q (w 0x7c71246c98a46 0x21c121816d1226 0x1e044cb890f0cb2 0x25ee39c8e4e8ee7) (w 0x25124c1c30f1301 0x380c7094b6b810e 0xb1c70387d89afb 0x381e31e8d9588ae)) (q (w 0x18f42078cd71b29 0x19726cac8551132 0x284c6584e0f8c7a 0x9d44a28e071c7b) (w 0x243c560865904d6 0x18f440b888f10d2 0x3822703c13d03fa 0x375418b879905e6))) (q (q (w 0x15e41974e098c7a 0x14b437d88371032 0x1764279827d0b72 0x22543cc84150bae) (w 0x9341258249048e 0x381c44b8e09048a 0x21540fe840f04de 0x36544498e0f0d8e)) (q (w 0xb1c728427d9132 0x226413e87f7081e 0x301e1418c0684fb 0x103c13e84e11115) (w 0xf6c1c18b2e84fb 0x21e43cc84091b2b 0x2514036808700ea 0x9bc42a830f0fee))))) (q (q (q (q (w 0x103c44587090cf2 0xc5a703c40f09c2 0x31fc4ea4e099cb2 0x382432088951c1f) (w 0x335e207885519ae 0x225465a803b1121 0xee4498317049a 0x1f643fb89111af9)) (q (w 0x14c401d82f31c66 0x335c42a888b081e 0x244613e8e070d8e 0x9342968e271129) (w 0x180472c83170076 0x335c20788551222 0xee13e8e070d8e 0xf7444885591839))) (q (q (w 0x2c3443c8b430ba2 0x19644a2806d010e 0xb6c35d86bd0e5e 0x1aee0fe8167027a) (w 0x24462db8a9513a9 0x2654296841114c5 0x1aec47749c19382 0x225c445889310aa)) (q (w 0x225413789111382 0x1aee2078cd70c82 0x1f643fb8dd51c25 0x1aec17983151c66) (w 0x215444581fd0076 0x1b1c66b8893081e 0x103c270827d1c0e 0xec4c1826e8077)))) (q (q (q (w 0x163a01dc40f09c2 0x28944a4427d9876 0x1e411f431583fa 0x1aee15d87d0881f) (w 0x377213dc82304f5 0x24e412148238ade 0x193c65848ef82de 0x32cc2bb884a9223)) (q (w 0xc6418e84769383 0x2c3632c8c56944b 0x9ee0ce80b104f5 0x25e2520ca410c6d) (w 0x1b0417e4c1d8916 0x30ee19a8a328d83 0x189a65ac2b50c99 0x8b46a14cd78af6))) (q (q (w 0x1b457b42338466 0x1e5c1f587a49afb 0x11bc1e64d219a42 0x243c48d89130de2) (w 0x381e0408cae9bab 0x131a704c2451345 0x188c310846106f6 0x15dc12e85d89c27)) (q (w 0x359c3f74e338816 0x289c5fc87b29acf 0x373407387ac97f3 0x8146714e4588d6) (w 0x39460728df899c7 0x38aa6d4c00d1b51 0x11b42684e2b8b66 0x30642cc4e598e22)))))) (q (q (q (q (q (w 0x39ae12689789cd3 0x35a2736c1e717b9 0x10ac22883ad0102 0x1a0c26884d3199e) (w 0x18dc56289cf06c6 0x35a6096877d137a 0x39d612d825d0f05 0x2b144878e5915c9)) (q (w 0x92c03c869a9cb3 0x1ea415d87909cff 0x3a1618b824b1d07 0x2c225a7cb4f0cfd) (w 0x1c745824b09849a 0x1c745734e879612 0x31bc582471d960a 0x4b44514ae787d6))) (q (q (w 0x19143a24e898fca 0x38fe71f8cce9d17 0x201a746c2f90ca5 0x3a463f78e8f8576) (w 0x3962749c6431119 0x331c5724e95827a 0x99435c4e9798a6 0x21ec09987d69d33)) (q (w 0x5b41688a409d37 0x14d430d4a41961a 0x79c2e9461b8a72 0x2c365868b6a9d3b) (w 0xb6a74fc2d1047d 0x1b2c35e8317046e 0x222c07988409d43 0x3a9632c8cce9d47)))) (q (q (q (w 0x78632281e10c99 0x134a753c35f0679 0x1df44de89cf075a 0x1400381569d53) (w 0x38261768e0882af 0x376a755c13d1071 0x92c3c84ddb8496 0x3abe51488ca9d5b)) (q (w 0x2442520c6431481 0x244612688b910e6 0x34c2758c66d01ed 0x1dca759c5b5060e) (w 0x1964656816d05a2 0x21c3218c571482 0x974411477385de 0x25f6320897c9047))) (q (q (w 0x151a4b8c0db12e1 0x3e43714a418a42 0x134c56584d09d6b 0x35ce0e18d729597) (w 0x193a75bc3350a8d 0x1aec3f44eb9809a 0x3aee15d88888d77 0xaec6c14ebd907a)) (q (w 0xc146824ebf9966 0xf9c48d4ec1860e 0x3c38f4ec38922 0x1792762c00d0012) (w 0x115a763c271084a 0x21ac4914ec98c86 0x193a491c89d1036 0x39a2765c13f0282))))) (q (q (q (q (w 0x2c9a734c32f0b66 0xe3426a4b2783fa 0x8946d44ecd8276 0x35ba768c1ed1d9f) (w 0x380c3d14ed38386 0x1e5a76ac85f1002 0x333a701c7f51c06 0x36844014ed78d5a)) (q (w 0x21840fe88c69b43 0x214c04387f09db3 0x33fe67f88609db7 0x24da76ec3eb1dad) (w 0x228249bc1f30b46 0x2dac3d64ed59daa 0x3b7e3dc87bd0f6a 0x2222770c3351181))) (q (q (w 0x3b72771c7b90946 0x66451e4edd810e 0x93c2e482410aca 0x21845b588a28acb) (w 0x3b962518864947b 0x3286650822b173d 0x2afa772cee50f69 0x23ca773c7b9198e)) (q (w 0x144c28a8ee307d6 0x246648c8ee98a22 0x3bae0b6870b1aa5 0x271a776c39d1835) (w 0x15ec2634eef8f06 0x15ee6db8921196e 0x3612778c5ad1af5 0x2b646914ef39472)))) (q (q (q (w 0x318c2434d239dca 0x1e6c09e87929deb 0x3bde0b7816b00ea 0x69a77cc32d0991) (w 0x21ea77dc10b0222 0x3bd2701c8531c06 0x38744c84ef5869a 0x249c28c8b41179a)) (q (w 0x35e41a68c1518c6 0x1c5c1f68d26924f 0x2d0422e8b889a4f 0xd342434e1d869a) (w 0x3bfe10485a09dfb 0x364e00680091b25 0x21c76d813d10f5 0x1fa2780c16f02d6))) (q (q (w 0x222446788a71dba 0x12241b784c89dbb 0x180469b44c9890a 0x3c0e1a6892c9a6f) (w 0xcba782c2a10515 0xee45874f078702 0x3c261a689910bae 0x215a785c06d1259)) (q (w 0x1c8a786c7d3025a 0x7c2b24f0f828a 0x93c3a88aae8acb 0x28fe2ad8a3e8ea3) (w 0x232a788c03703a5 0x1592789c86514c2 0x5b41208139026a 0x1d412783f91226)))))))))) (q (q (q (q (q (w 0x269c51f890f0cb2 0x159632e86370e9e 0x344278aca130d55 0x93c6384f1799f2) (w 0x2b6447a87da98e3 0x25664ac823e9e33 0x225222fc45f0245 0x348278dc7c7092a)) (q (w 0x215278ec3e107ba 0x377a78fc7b5092a 0x1e44444f21829a 0xedc0304f238f52) (w 0x10e0f7804280c3 0x39126f8c1991be1 0xc0c7604e458546 0x29e62858a789d83))) (q (q (w 0x38ba695c5071a55 0x13f46494e2f8c82 0x3b362848ecc9e4b 0x37da6f1c50b1bc5) (w 0x14045754df78a1e 0x34e631c8d3895d7 0x35fa51fc639147d 0x6dc6c74d7f8a6a)) (q (w 0x142e2858e509b1f 0x2f025c1c5371705 0x140448645038a06 0x6a60d485668a03) (w 0x314a2b3c19d1341 0x13f476b490d8a1e 0x2f062838da49343 0x35a200bc19b002d)))) (q (q (q (w 0x18ec57544fd89fa 0x314e2838d5295d7 0x2c22573c63f15cd 0x96c2dd4b098c82) (w 0x354e3208e868b77 0x85a283c5071595 0xc43a942178656 0x8ac6d4475396de)) (q (w 0x35a6112820e9597 0x1bb62e486ed14f1 0x12663d484990f0d 0x21a253cc075199d) (w 0x4cc44f4a25944a 0x124c42c4da58fc2 0xc62a485590aa 0x128c1fc878698ab))) (q (q (w 0xb645ab8c929ca3 0x249a5abc6b70e12 0x30546788ef503d2 0x2eae5d5832e924f) (w 0x1e4a743c48b16e9 0x29e642b87d314f2 0x1a9c3498001038d 0x3572000c19d0d0a)) (q (w 0x75c00085330a6e 0xb6c121821b0522 0x265c0fe8949164e 0x19ec33f898714ae) (w 0x252c40041d7827a 0x1a166058d388437 0x20646c184931b85 0x302e77387f49297))))) (q (q (q (q (w 0x233c44a8493115d 0x3b9e42a88649daf 0x3bd66e38db10ff1 0x2daa53cca790fe1) (w 0x1322793c08703ae 0xa0c08585f308c6 0x8f2794c4431886 0x5fc6904f2b849a)) (q (w 0x293420283d89e5b 0x22c1cf84db08fe 0x31c416387869e5f 0xb1c3e14c718ab6) (w 0x19e40b74c7198e2 0xfac043894f1e63 0x1d47984f33849a 0x9347288787129e))) (q (q (w 0xd044d64e518946 0x25d60828974935b 0x25f207ec0fd1d69 0x16545624eb593da) (w 0x1eb2798c511021e 0x128c7728d2515de 0x3ccc3dc4f35958a 0x31c416387ad1e5e)) (q (w 0x3cbc7714c7181b6 0x128c3d68e511e66 0x45479a8c7101b6 0x36c005830b1e62) (w 0x39462498ac498e3 0x3cbe4298aef10f5 0x1c6626d841b0e31 0x414728ce510075)))) (q (q (q (w 0x390a638c30b18e2 0x34943d68485027a 0x122c2518ee50b2a 0x3102721c511158a) (w 0x14dc5bd4f318116 0x236c46e82c50582 0x253c3968d3b07e2 0x19743bf897d0e9e)) (q (w 0x126c24f855b049a 0x6143d04b7b958a 0x24722b2c86f0aca 0x15943f04f33830a) (w 0xc522b2c24d1a02 0x27b445f87111d42 0x24747998f3109a2 0xeca18ac85d07c2))) (q (w 0xc544404ea1849a 0x121420d8ea107d6 0x159424584930076 0x21743ff889f027a) (w 0xa8c1268e4316f6 0xc561858c71061e 0x93427589ed12f1 0xacb))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,3033037474736217297269997036726999103628779534),(21,1040418382992457758),(29,14362820694),(31,954875282531164297),(33,128103306305670),(42,9187577560622870315189),(47,8670987648569691422859),(48,15705137307),(51,16616688715103144019930474951534026758),(52,13651113095330943262770),(53,5760867886269935744369492626636810),(57,1835103),(81,127008760782983),(90,916177787583101432530488442964),(103,1085482420772519966),(126,6752197464743073595422),(134,1040450275608092807),(144,856719797112558448360435703834),(171,981871590655615111),(172,981886983952629915),(173,1013426478418354376),(177,386577385977468428717267744490553979674650),(178,2292159898610742275262896285294626),(184,1121528813870399654),(187,1040449725315334286),(203,80273610948643),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,911232676960712175905661231149),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,194621209362531),(227,10847144912192706764806),(232,100066833784966),(233,126455112851590),(235,5821333838919515698717910599196686),(237,7302553858654636807934968194465862),(240,2028404384168011834191961131130886),(242,166037463367722),(250,1360119526280503334),(257,10994736881380184383498),(259,972895730301067431),(261,102266125508746),(262,128655344107691),(263,128654404575370),(267,1008923428546789520),(269,91282533294887394091450382),(270,1013428126947156118),(281,1121528813870096557),(304,16107577488),(305,128107803238550),(307,14630510679),(311,117660227911766),(315,11289668611578937106450),(316,11289920813158069854226),(317,282270278373146871828672757766),(318,109415461452963107158966287),(323,950361788171845811),(324,1089971177462849682),(325,1089973376486105234),(335,1058466322915647630),(344,38689869460746878073749542),(369,1121529913650462902),(379,960671695881713977011655163933),(394,22655951781148821649144909552608492442081303470174),(403,2434136767347830231678982132613144),(413,12027664488512367419398),(414,12027736546106405347334),(415,12027736550504451858438),(421,4243161012353010024470),(428,1035947225669755014),(436,932325396946477086),(437,124523196739434889154707464),(446,972895730300936330),(453,2028466291749516073564784185065478),(455,12175256455500821782538),(456,12175328513094859710474),(457,12175328519691929477130),(461,1085496717511073962),(467,8634062630277010899082),(473,38690090848694061817790512),(519,1360130521396756497),(523,1008921229322158224),(531,2028466291749516060052333485178886),(534,1085496717980950733),(535,282280555275775397087943393298),(536,12470512453668838203410),(539,118211795427475),(549,133055269986450),(553,112443752355270242096021554),(555,576512433309745181),(559,7969952822571901829256),(588,9150269686874108518416),(594,129206173704365),(605,136903761952921),(612,74961665925842512922214550),(622,15101288648),(623,123709756743895),(631,15101132957),(633,132504909906065),(638,2596433185703174020308356240236573),(639,12322888965331752706065),(640,508960089508667414),(641,4722803376016045850646),(642,284758853980834210783664201807),(643,7017998479299016757760075512365062),(645,1288077327485624345),(646,1012721393541574235948121702410),(652,1117024664621293736),(655,136904298864847),(658,194620672491619),(659,194621209395299),(660,1288077325875011610),(662,15705358563),(663,16242229475),(664,16242262243),(679,124807925784691),(688,2454431560583041301546289728946210),(690,569518613622596585660361719896),(691,2028404386284037923462673126735878),(692,13282196226605859799080),(701,75264598406567164418269336),(704,9150670557827942711496),(714,1117015867252736089),(719,129207784546474),(724,269902968788123804504984715298),(725,1639371844329504812),(733,1121528812594897041),(734,9187559541273404022956),(746,8892393620597305114769),(766,711652312128872478),(767,1085497268072161446),(776,74962330121231250302075052),(780,111225898316026437010325552),(781,1693423836756484184),(794,123155503644727),(795,28992077918),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,14647012050793696149510),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,3449143),(811,3481969),(812,3514655),(813,3547451),(814,27717009502),(815,3318025),(817,3186959),(819,3481873),(820,3514641),(821,12212194965348715659298),(825,3416349),(826,3514653),(827,3547421),(828,3383583),(832,1085497268071800977),(833,3547423),(834,111230178262397112317435952),(835,14647165183078376472610),(836,14794739135668052885538),(837,549957784193497929607120731413282958934050),(838,3187015),(839,819742553087410230),(840,50180425894264476946820392258879422498),(842,3186987),(845,576493740873826318),(846,4722636731286102032410),(848,20335034462),(850,38689795660247136882442254),(851,282280554095039643588122443794),(854,1292603468309839952),(855,1292563332980850710),(856,3547447),(857,297135834566464203038352752664),(859,3383611),(860,4722789854223926706202),(861,136351656935452),(863,117657945423927),(864,247606446115881701997610811420),(866,80273610948675),(868,38689869460746878073782314),(870,3547457),(871,3252597),(872,2028448957264014187361744988487686),(873,14647165200672710262850),(874,3318087),(875,14942313105852063088706),(876,15052993570294320398402),(877,3318091),(879,80273610948709),(880,174243681666147888533820903186818736341026),(881,711649014735487006),(882,3187019),(884,1035908187906162790),(885,262466865186225991416331452422),(886,2596428235152164041324071425015822),(887,3481935),(888,3514703),(890,972895731106177177),(892,12507189738243388162054),(893,133605830877365),(894,4219253764885110406635521900691482),(895,3449175),(897,3514711),(899,132505379938449),(900,3383643),(901,2842911),(904,3514715),(906,1089951383434608754),(908,4442347877523953975022446956961814),(910,508966138500882511),(911,1080944184179867760),(913,1116972981198831736),(916,29922832695026112912244742),(918,3449191),(919,3481959),(925,3383659),(926,2973999),(928,32342381659918175750930474),(934,1053922586415644778),(936,4722875446808451604497),(937,73148055835457595490033799),(938,133604756594739),(940,3383667),(941,3416435),(942,35063092006408789468790858),(945,4722762847470307696671),(949,74962256262186366174625850),(951,36574286156395327020269648),(952,7969961830324536705174),(953,2028481149145460049946601744252959),(954,14161633480),(955,100949254004974105169363023),(956,38690090848697360352673840),(957,1035947773277192231),(958,27918336094),(959,28186771550),(960,28455207006),(961,98968060395688),(962,114363102503054),(967,576519582283087951),(984,684627416971264024),(1014,9003105606939157643476),(1029,819735405792378934),(1031,837749804301860922),(1032,9150670554527931408584),(1034,927821796849270862),(1036,963869287847886934),(1038,981864992377716826),(1040,98416425255046),(1041,1085494517682217105),(1043,1414162721943052317),(1045,8486488679886492393677),(1047,136905506963666),(1049,10551947485560401289245),(1051,16309305557),(1066,8265105217604838694970),(1129,1094495120471548102),(1130,1008885488952279089),(1131,1639370194860736556),(1132,12322934001327489499206),(1133,196819561537603),(1134,196819561537571),(1135,1777873),(1136,113813010628689),(1137,113813011112078),(1138,133605831123122),(1139,2629919),(1140,1040449725315760270),(1141,9150621011627119288416),(1142,9150621011629736509529),(1143,3468177057934546747406),(1144,157788509012016),(1145,9150666047626010296409),(1146,1288079525166702614),(1147,708176663915671796788658708502),(1148,770202407363797126),(1149,1058459725644046478),(1150,2941215),(1151,8264979067335235330075),(1152,1094503917638443206),(1153,119311441690777),(1154,1010270902122921203043815292947),(1155,1585320401054597151),(1156,13872496542763753201752),(1157,2892063),(1158,70374046031894),(1159,28723642462),(1160,72537467858956490922606598),(1161,576512431430483982),(1162,4464634545523806421080),(1163,38689205292379182997913622),(1164,74962256181087484129321054),(1165,576514084926324816),(1166,8855473062466563088465),(1167,8855148803293056737310),(1168,16712098008),(1169,539769061058762446553242501160),(1170,134704335896755),(1171,74962330121229603585056975),(1172,972895730972352647),(1173,119311240405195),(1174,977397681265098894),(1175,986403230916870298),(1176,116562259992721),(1177,954876934080757899),(1178,1360143716006101034),(1179,71635164175162867347488782),(1180,2482463),(1181,1080949679992578107),(1182,114363101986887),(1183,12987016787982040104977),(1184,968386083359498375),(1185,136904835916001),(1186,1288079525166702606),(1187,986402131404865678),(1188,1360145915297792014),(1189,74961665921321318558793817),(1190,2914918868503522131982),(1191,124523824041332733221929008),(1192,1094477525801844870),(1193,8043712770668483002454),(1194,8634058129426230091926),(1195,8892366588004559020166),(1196,3468204081731334258702),(1197,10551974489564368805902),(1198,16375980203),(1199,1094498968695120058),(1200,132506923630800),(1201,576493740873793550),(1202,3357523615090053718030),(1203,3468204079532310970382),(1204,1040450275608436886),(1205,136904768675993),(1206,136905506832562),(1207,132506923581642),(1208,45641672480306474533511182),(1209,1121530463808848073),(1210,6752197464743073595478),(1211,3514721),(1212,436900846807515184),(1213,1010267275345448851108805279782),(1214,7584071740),(1215,123155906568222),(1216,119861130018911),(1217,119861130223711),(1218,28413114401664562478006298),(1219,3416379),(1220,123157785616442),(1221,123159933100122),(1222,1008886590141939808),(1223,1013426478418354380),(1224,1040449725382910154),(1225,123709756678351),(1226,1843400),(1227,3481903),(1228,127008694198471),(1229,133605830836307),(1230,2810143),(1231,3579060201952221806617),(1232,38689205305889981880049678),(1233,70375052902448),(1234,4722830405312002261006),(1235,3547439),(1236,8597218685024632193230),(1237,136353804632150),(1238,986406530122899655),(1239,9150593984536427307062),(1240,38689205292383034577305622),(1241,136905573982361),(1242,136354475016247),(1243,136354475720800),(1244,14315123807345938333762),(1245,8966135548799832473746),(1246,70375254507600),(1247,194067023839246),(1248,75264229273503114548084790),(1249,986407080079573139),(1250,1085495067773894856),(1251,136905506963634),(1252,1094504467595583658),(1253,3383631),(1254,2892111),(1255,3416411),(1256,136350046101534),(1257,136905372803297),(1258,136905372737752),(1259,968388282987126926),(1260,136353804197974),(1261,136905507012824),(1262,2744607),(1263,9187528005075795230806),(1264,264950604278852041168223092815),(1265,132505111470256),(1266,16644833409),(1267,7674777888648294695046),(1268,3247018808625449869326),(1269,8486484121853924925523),(1270,1035930179346415677),(1271,1089973374874959933),(1272,13208413754460270542886),(1273,1040450825364299978),(1274,74957828277907669257617432),(1275,70730204160228680669446282),(1276,8633787858466026315806),(1277,1035951071812124711),(1278,8634085096041432768608),(1279,8265123215508995563547),(1280,132505111175335),(1281,1639371844329496620),(1282,8486340030308973068315),(1283,132505715417264),(1284,72543814295617704243101838),(1285,129206173802669),(1286,1040445877024571527),(1287,3449203),(1288,113812742193233),(1289,14942159955973921456143),(1290,132506252378321),(1291,2028404384168011861222355525255174),(1292,264949393987766173110248816646),(1293,1360145915297710094),(1294,136355146186807),(1295,936862532081139847),(1296,8634058074443668545626),(1297,1630433364417462346),(1298,1540348726613663766),(1299,16644243511),(1300,1116994970223206443),(1301,1049465171377447046),(1302,123155973406774),(1303,123159999938588),(1304,132505379938511),(1305,1612345298024710199),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,7933045819780329840787),(1310,86447051521488347441258527),(1311,13577348635934461796369),(1312,1612413468081176614),(1313,132506923581610),(1314,8486470663288824971398),(1315,69521315270132641979064454),(1316,1094498968963571890),(1317,13651108582383788974135),(1318,1794248),(1319,1094498968963571893),(1320,16616688737389691836617105506075492358),(1321,3481963),(1322,11585073225236054728730),(1323,3416427),(1324,1085481323139809415),(1325,1121528814205796553),(1326,13355960682153647882282),(1327,136905573957836),(1328,4722848419710847377458),(1329,1085497268072218825),(1330,73450582456316567458594962),(1331,128107534688406),(1332,15828256726447324356637),(1333,113260302041103),(1334,1612416766616289350),(1335,1058466323049865370),(1336,16107307057),(1337,136905573990505),(1338,1040445877025054862),(1339,8302003222551797006486),(1340,86446239720618525935665210),(1341,1013428127551529110),(1342,14161641672),(1343,10201325592),(1344,1094495120404332698),(1345,114363102093451),(1346,118211594215559),(1347,14564294856),(1348,118211594559638),(1349,1085485721589465289),(1350,118211594494102),(1351,123709622509772),(1352,968389382498336903),(1353,118211594518678),(1354,136904298930380),(1355,119311240364231),(1356,114363102478495),(1357,136904768684149),(1358,16711876713),(1359,1914089222441615402),(1360,123709286916303),(1361,233649442471950),(1362,1085491219147604166),(1363,981897980679020598),(1364,1053941280395296874),(1365,936862535235256395),(1366,1712223),(1367,111225898279992691517685777),(1368,1094495120471548054),(1369,70730683825120790760251596),(1370,133605831172309),(1371,1058466322915647686),(1372,1121530462063894697),(1373,819734300642762767),(1374,120410617782426),(1375,1288077324264357913),(1376,4722789853673566847002),(1377,131955959718017),(1378,70375254507608),(1379,576512435457507354),(1380,6752219982737719935000),(1381,130304208887976),(1382,127007620407462),(1383,1099011915513651410),(1384,7505387856700126030729720984199195),(1385,1121528813870252208),(1386,12765628834200219279389),(1387,3948044634570608992298),(1388,10551960980964509982742),(1389,1040449725517127830),(1390,7674777888648898789520),(1391,35063091961365645899743306),(1392,129207784661197),(1393,129207784562893),(1394,576512431430516758),(1395,508963939007717424),(1396,1085494518957400233),(1397,1585333595798102089),(1398,12987084355170791571481),(1399,4722789871266356781078),(1400,972895731106373811),(1401,119305602343006),(1402,9187577559523492823249),(1403,1288077325875011598),(1404,4722789854223926640666),(1405,8301746486032659988614),(1406,1094495120471548039),(1407,114363102478471),(1408,1085491219147604103),(1409,8486475169637500305608),(1410,193521630584911),(1411,8486466158589753508040),(1412,1657386792527863887),(1413,136905574064343),(1414,436899196936085535),(1415,8634058125577939419334),(1416,132505715474608),(1417,13208413754460270772294),(1418,136904701575337),(1419,1121523315976364201),(1420,1121529913046130869),(1421,62128917250127),(1422,8560329705974331457736),(1423,1040455772629557383),(1424,1121530463808970968),(1425,936862535235461255),(1426,129758143275051),(1427,11585037213481465954335),(1428,8671005660219488985293),(1429,1080992019110232231),(1430,1121529911972389045),(1431,1558295503815794719),(1432,74962293209726506625507528),(1433,38689205319400233892044817),(1434,136905573965977),(1435,1058466323049701515),(1436,8707921672962785788108),(1437,4722789871267900514333),(1438,1657395039200706640),(1439,100949475365906288218857546),(1440,1040450275608510671),(1441,1121528814205984976),(1442,1288072926217846801),(1443,10551974509357457203214),(1444,1012661248707141040212998701062),(1445,1585329197751664719),(1446,9187573055923462799573),(1447,10589007621191241433136),(1448,1040455772025569414),(1449,133597307232307),(1450,128654404575375),(1451,8377239354493023089999500712058906),(1452,299615947582513081169580752914),(1453,10551947485558790660121),(1454,9187573055923462873301),(1455,1121528813870252237),(1456,12618090910408166268998),(1457,60147527923586310206996494),(1458,69521130771167260804972683),(1459,579425459663930110651060027592),(1460,1666430276203339858),(1461,1288079526509109279),(1462,13318846477486608433158),(1463,118211594018951),(1464,114363101405199),(1465,2068998919981883390543564107759622),(1466,118761685434451),(1467,13208337187768711700559),(1468,3039579),(1469,4722911480553877020766),(1470,128457260727661745998151750),(1471,901329760518984575619112189995),(1472,1638557),(1473,33853944681719847509622818),(1474,35893516921204319468097141632731308106),(1475,576522881220722767),(1476,8929206035155875692742),(1477,1085494518957547718),(1478,1085494518957662409),(1479,1666456664482406450),(1480,118761685926047),(1481,1121523315976626377),(1482,8966203116541158547657),(1483,132506990485703),(1484,132506990485680),(1485,968386083359547545),(1486,132506923434160),(1487,1094504467595583690),(1488,133605831139541),(1489,133605830860978),(1490,168229171781655),(1491,9187568539678377894089),(1492,13318999609771288756258),(1493,8523368657785053659340),(1494,8892371093253520957623),(1495,103916332474506),(1496,8966104026352293486731),(1497,127008761258150),(1498,3579091737047097278493),(1499,1058472916629209118),(1500,1062978719844090062),(1501,8966180598543021719758),(1502,1040450275608019079),(1503,1085496717242679497),(1504,4722776353871411855374),(1505,132506923507913),(1506,133605830910133),(1507,601710194387003692096840892604),(1508,8634058125027780444298),(1509,103367400792108542938767439),(1510,8929264583050610270409),(1511,118761684885527),(1512,1666466566462398514),(1513,73148904475794366233428169),(1514,14698479773),(1515,16712007797),(1516,972895730502123655),(1517,13651113095329265180691),(1518,1044962122311057576),(1519,16712106073),(1520,12618090908207934595091),(1521,1085496717980852429),(1522,1414189110893436978),(1523,136903762043084),(1524,1121523315976560841),(1525,8560329705974532849870),(1526,316941969755201819254670442521),(1527,8486475169637231853768),(1528,136905372786904),(1529,100616455241779),(1530,16712007861),(1531,4722888963654916227154),(1532,16644489368),(1533,136905372663977),(1534,1085496717980942542),(1535,97318256050320),(1536,15638208711),(1537,1085496718383653076),(1538,136905506881717),(1539,1094498968963309715),(1540,8892393620597372199057),(1541,708163969013848120577982390350),(1542,968387732626915470),(1543,136903896277207),(1544,134156593365165),(1545,13097638680886774136866),(1546,1044962122311327951),(1547,8486479672687237652682),(1548,1058462474557808840),(1549,1058470170803519626),(1550,977334451762069552),(1551,16711876821),(1552,136903694844104),(1553,136905641001160),(1554,127008291545287),(1555,136904835915995),(1556,136905104359640),(1557,576514084926316569),(1558,8929206035155875651785),(1559,936862535503929483),(1560,1058470171206344843),(1561,576512432168812558),(1562,1008926176990273692),(1563,15089945614031377539106),(1564,6368958896100940945218756199923752),(1565,13208332681419566997559),(1566,14564286664),(1567,104580053358461655704100890),(1568,1058460275534053515),(1569,1094493471136735379),(1570,1121529913046376658),(1571,1094495119531794579),(1572,9187564043225576104141),(1573,1058460275534569670),(1574,1094493471136465043),(1575,132506923507916),(1576,1117015867454570701),(1577,1558304301049831450),(1578,1338782651207984607975840436797446),(1579,28723388447),(1580,9187564043226314367183),(1581,1044962121035997319),(1582,1089990971155439762),(1583,1040450275608486035),(1584,1044962120431968425),(1585,9150666051479267909830),(1586,1414162721406165018),(1587,100067437764751),(1588,130306356682952),(1589,136905574113449),(1590,2040021),(1591,13023977838920633810992),(1592,2765605494804578801495635301087498851964428382),(1593,936862535436583047),(1594,12618090910408166268950),(1595,12322934001327489499150),(1596,8966090515553747280019),(1597,11142306355111057031182),(1598,8966104026902922125513),(1599,16711950553),(1600,1085487371528036553),(1601,1121528813937426640),(1602,16711876789),(1603,16376242364),(1604,129756399468732),(1605,136905574121681),(1606,15101206735),(1607,132505849700559),(1608,316946806048821131826755665968),(1609,12765570287405265018909),(1610,116009685147786),(1611,972895730904776839),(1612,2150183023526277184971203076702218),(1613,819742553892372496),(1614,74960116147105199498666038),(1615,1441222253462552605),(1616,1094503917571096749),(1617,136354072313911),(1618,968387729405624455),(1619,1008908581313912890),(1620,8043600130098720235574),(1621,123615100291544634567647238),(1622,1747451634491203618),(1623,122407096840658888262115334),(1624,1819509228529131554),(1625,819754099772031030),(1626,14315123791400871985186),(1627,133605831155925),(1628,1094503917571219669),(1629,981904030141407378),(1630,1058460825156141226),(1631,8670924592677014536362),(1632,262466865186225991416331493382),(1633,12617969311018801094687),(1634,7637771781922016583734),(1635,7600896314770914394139),(1636,601707171482019217629267410998),(1637,1085497266528559277),(1638,62871780391747587306209334),(1639,1288079523287638030),(1640,1040448076048335047),(1641,1040451924674601159),(1642,1008925627972501600),(1643,136903694819497),(1644,968391031765778567),(1645,8892339564757392293904),(1646,1008921229388415025),(1647,62871780481821228651331718),(1648,8855274911783164182555),(1649,1085496717980688557),(1650,8523413693780588937350),(1651,968388282986668167),(1652,3984978645767281836046),(1653,1040450824424702118),(1654,986406529988247702),(1655,1085481323207401670),(1656,1040455773166624934),(1657,1040449725651321031),(1658,8523413693780991590534),(1659,1058470171944542378),(1660,255045873673483131460744527882),(1661,9003020034147788226716),(1662,9187568547373012902034),(1663,1080966174814453809),(1664,3579078226248215167005),(1665,1089970077414260850),(1666,837768498281513018),(1667,133055538421906),(1668,810742502202261534),(1669,11031603344631304355874),(1670,136355885498548),(1671,1878064824006098994),(1672,576512432571498534),(1673,1117025764334076084),(1674,1094503917571063974),(1675,986406526230118547),(1676,1094503917638443174),(1677,1117025764266959021),(1678,119861130453138),(1679,129207784399021),(1680,1080977169931051089),(1681,47524931347453296399949773378207080470),(1682,9150566928848098377817),(1683,106691282672723124969152526),(1684,132506923630768),(1685,12322906976431257542726),(1686,6774904225824438227951665614864398),(1687,73450730012249808406995078),(1688,136905507045564),(1689,8486321992267675230262),(1690,65289927304997658451706002),(1691,1121529913986039975),(1692,13577348635934797389872),(1693,1657391190910009447),(1694,1085494518957547689),(1695,134705611301043),(1696,12064621012759039246370),(1697,1121528814205984944),(1698,136905036882101),(1699,16712106197),(1700,6510329944),(1701,794712),(1702,1121528812863619241),(1703,1121528809910419486),(1704,134156593750204),(1705,62129655521359),(1706,123155906232350),(1707,8892294512816187121750),(1708,4908912642396202648349303235002568),(1709,9187460452737296728210),(1710,1630362445917470779),(1711,1094503917571219657),(1712,492747478663925329136632426847865212829730),(1713,12281397278),(1714,8855364996965891448886),(1715,927841589400092687),(1716,128654740119690),(1717,1121528814205788361),(1718,9187568546825404866761),(1719,13208386729564038815782),(1720,1058466322848104590),(1721,13208337187767973437495),(1722,981899631557959818),(1723,69521204589668203077222534),(1724,9150666051479267508390),(1725,1062978719843827884),(1726,1288108114348269599),(1727,297137347494716228791800496162),(1728,8265069165717538734161),(1729,1116991675178483832),(1730,8671005660219421343883),(1731,986402128183541899),(1732,846824135148410040490903928854),(1733,13355924648408021327914),(1734,13651113095330339184727),(1735,1117025764669620397),(1736,124806650757288),(1737,98967590600871),(1738,104579758174523281084211231),(1739,1099011914909573335),(1740,123615100178952994481725446),(1741,1012654900665982928595003260938),(1742,16711819465),(1743,7932924197298468274200),(1744,1080950781651591198),(1745,120410617364555),(1746,8486484144393913065499),(1747,1794143),(1748,98967590625448),(1749,927840490828922958),(1750,1035941176207327271),(1751,1085497265991680176),(1752,981870484633411611),(1753,86446239585475346231975950),(1754,9187564043226314096808),(1755,16712098024),(1756,8486484121854260568154),(1757,8265123242997524987979),(1758,963853886832238615),(1759,1053944579600334891),(1760,66526963810384),(1761,1008905284121591904),(1762,544988887534731344),(1763,711654509138894875),(1764,113260301639771),(1765,7896044219949998620695),(1766,963870386016215063),(1767,3357573160184251146254),(1768,1035926881885814886),(1769,4665414770292676692516417655201840),(1770,316941969976562748142406328334),(1771,1117019163639873575),(1772,1288079525166702609),(1773,481935191867383825),(1774,1085495067438088337),(1775,1094495120403939478),(1776,1094495120404390089),(1777,12322888959833657655327),(1778,411077715929231053555777610326019267510278),(1779,7464827993182210142120247191535660),(1780,166037731803174),(1781,175930451304508),(1782,11437247068317056942099),(1783,136904701575369),(1784,222109200908327),(1785,134705208270977),(1786,1008919572671356943),(1787,355810761391726614),(1788,1288081175776321558),(1789,91282533493058972573630478),(1790,16644964481),(1791,972895731106341011),(1792,777460802746692386378156949544),(1793,708167596529302829302429761614),(1794,963857187447382031),(1795,122407096840658888262115343),(1796,103915728142430),(1797,1013427573634023448),(1798,91284894117785883143143462),(1799,16712081633),(1800,114363102445583),(1801,1121530462667980952),(1802,1058466322915647503),(1803,1040445877024596103),(1804,1914089222441812010),(1805,113813010571345),(1806,74055635715979087561023695),(1807,1058466322915647623),(1808,986402681496150155),(1809,963856642188509270),(1810,117570471193471488694116358),(1811,136905574195431),(1812,136905574064281),(1813,129206509478058),(1814,1085496716705767594),(1815,1657386792259280913),(1816,8966135553199758000274),(1817,1121528812259319953),(1818,117570471175457090184601610),(1819,50180811265012609464716475012393287714),(1820,1085496718316142761),(1821,136904835915933),(1822,247607957051781775102520213519),(1823,3948013102772724670478),(1824,132506990633136),(1826,711652309847171095),(1827,14362591327),(1828,38689869402176441069002778),(1829,544997683829129295),(1830,4722722300228777885727),(1831,891425031574052344718489354278),(1832,7896044203455244148830),(1833,1013427574573547575),(1834,767614100285683726121861111835),(1835,16616688732437931716369072554770653190),(1836,38689205319406831834226714),(1837,1121531013564604623),(1838,503637843795665278203456558679590902759458),(1839,61479228978963046655695382347459690530),(1840,1121529913650503862),(1841,7896026205551489368087),(1842,1085495068646301872),(1843,264947581521495561389027442714),(1844,1058470171474780360),(1845,508960090515767356),(1846,8560329705972183736487),(1847,299614436646806670544692674594),(1848,16712097949),(1849,1085494517279621265),(1850,1085466478256726161),(1851,114907086069854),(1852,1094503917570941109),(1853,100617260548135),(1854,900823841806647468),(1855,576504187039596561),(1856,1085497268072161425),(1857,136351656837136),(1858,11807033199946923769916),(1859,118207567044691),(1860,8855419025868774957083),(1861,13466420430076284846086),(1862,123616354679154344234074141),(1863,136350045495326),(1864,136351656951838),(1865,123159664664662),(1866,38689205319406831834456095),(1867,510087517066062512724203790358),(1868,6604510890821396422682),(1869,8043708243427744768027),(1870,1085497268139008167),(1871,11142108172536653242382),(1872,4722911480553474342992),(1873,8043744286519219970071),(1874,1932094270001618958),(1875,12027736552154121953286),(1876,4722803383716654194714),(1877,6863008500583537827867),(1878,100065222246449),(1879,1117021362931564587),(1880,118477903405421912725274630),(1881,1121529913650028701),(1882,8486340029206575759454),(1883,13208332681419566997542),(1884,122406174399872410482499590),(1885,136353266909239),(1886,136353267761230),(1887,1116992775227015336),(1888,103915124400186),(1889,4722803383716385775689),(1890,1080962878159519856),(1891,111829881506892948957519927),(1892,436900844861259805),(1893,122407096840672632358789126),(1894,12765628834200420605963),(1895,98967926169768),(1896,128105185681579),(1897,13208386729564038815799),(1898,708172432675303145588157923422),(1899,9150666047630171045977),(1900,1080992565912535083),(1901,927843788423381007),(1902,41210936187441391025016397194406379551),(1903,86446239810705911780147224),(1904,8855473044873370263623),(1905,9150512885652569923662),(1906,9150422813660022513722),(1907,9150593984536695742522),(1908,871584749913088801013112774750),(1909,32342234072448186699694094),(1910,8670987648569691291786),(1911,9187573047673702678696),(1912,1085496717980680364),(1913,8671005666816961405067),(1914,981871590654828571),(1915,86446239720610825192595478),(1916,9150593986187239162008),(1917,1022435325195247754),(1918,1040450275608486038),(1919,1058470170803527819),(1920,708167596529302829299073802262),(1921,8523373161384681005198),(1922,1103514962096447634),(1923,70125667485965818562920584),(1924,596757829619378413292138127536),(1925,977397681265098767),(1926,8043618171433854951451),(1927,74961481197161656525832312),(1928,126457193234599),(1929,614088988508761394305948942386),(1930,11326598117526849339407),(1931,174241687702439937126858830629393961992202),(1932,86446239585475346231975958),(1933,8855401009271242760281),(1934,8855328947281171587153),(1935,7896044216647773003834),(1936,8966104026349407748235),(1937,1117005966950203407),(1938,12765583798204147130397),(1939,282282671486287056044932120607),(1940,74962366942651357987012755),(1941,166033839439910),(1942,8855364984325265956945),(1943,539804123670901261113053405206),(1944,1058460275534078091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2204721c3eb1d41 0x12142438433135a 0x159424584930076 0xc2c638831516f6) (w 0x19bc74a80f6862b 0x20403d8aed0006 0x243c38b8659128a 0x270a2b2caef0cba)) (q (w 0x24741d9466f820a 0x1ffa1d9c24d02f6 0x209415183b30aca 0x227c053885d10de) (w 0x6143e143b39d6a 0x37144f6891d058e 0x19bc01d456592fa 0x1594245849311da))) (q (q (w 0x2dec37485110766 0xc5618a83b38616 0x122c24984850075 0xfac54188808acb) (w 0xc545bd8ea107c2 0x244478b43158766 0xb6c14880ad05e2 0x20b44638ed9164e)) (q (w 0x18dc32d88b910e6 0x3cc21d9c861027a 0x2043d283b31cee 0x2bbc5a38dd9110a) (w 0x11443088a3147a 0x2be2337c90f0cb2 0x5b41798ec9046e 0x19bc2758ce10fca)))) (q (q (q (w 0x243c32c830f1006 0xc54460830b10c2 0x5e416387c68cdf 0x2b1420d856491db) (w 0x41c47687e51e4a 0x228c487871110c2 0x16143758b2e820f 0x20403d8ea90766)) (q (w 0x28f45778b47027a 0x20b445181071006 0x1c4432c80a710c2 0x11042b24107921e) (w 0x124c4798ed712ea 0x1c7c2888107158a 0xc54460830b0cde 0x41469187ac820f))) (q (q (w 0x23d4692431581b6 0x36c08287ad1dca 0x19be27583148767 0x1bae06d8ae51591) (w 0x1e92476c4350be5 0x2b43224911830a 0x6ac00c8eb8923b 0xb14109816d1387)) (q (w 0x3b2457c86590582 0x28f6179890f15ca 0x3792564c3f91379 0x1f2c06e82c319f2) (w 0x23dc4a28081030a 0x22f443b8835100e 0xbc402288cf049a 0x5ec453886505de))))) (q (q (q (q (w 0x243c32c8ac90f52 0x1fa44be8637134e 0x233c12688651d92 0x93476487e909d6) (w 0xc2c4628865119e 0x28a46f34b7b820e 0x1d240d5823d0abe 0x3aa403d8a1319f2)) (q (w 0x5ec403813d128a 0x21dc41a8ac90f52 0x19743a780a7117a 0x18dc4d3890f0cb2) (w 0x1fa44be82ef05e2 0x2b2612688651d92 0x1fa456484eb114d 0x1c8c432824d1d92))) (q (q (w 0x2314467830b16f6 0xa3c0b24ac9820e 0x3aa435c83f508a2 0x4cc4de8f25158a) (w 0x243c38882f31d92 0x2dee27587e882cb 0x1342638c1850f51 0x243c3888ac51d0e)) (q (w 0x379e57280db1a47 0x9e272cce591131 0xdbc5264e7785de 0x35da743c4850912) (w 0x35de226832b08b2 0x3a860ce819f0bc9 0x3942617c063185d 0x43c1d94eb58616)))) (q (q (q (w 0x3ae468385649d73 0x196475a8ac50946 0x341e185800b121e 0xf3a6bbcd771489) (w 0xcba78bc3891db6 0x3c5c4294f339022 0x217c4ab8f3312aa 0x3c5e198890f0de2)) (q (w 0x1fd44aac9551e65 0x348c3c783e1027a 0x61476a4f35937a 0x3c9479a87e30f8a) (w 0x1594243841b1e2e 0x2b1424584a31d72 0x1964388830f12be 0x341c728852d121e))) (q (q (w 0x30ba79acac90616 0xd5c1d0859d12ae 0x15942438435172e 0x124c251803b1d72) (w 0x243c56286590916 0x341c79a8ac90b5a 0x255c79943578616 0x3c5c2434d07972e)) (q (w 0x3b9c77283b3086e 0xc3c562848b0946 0x19645648511101e 0x5e43e443b3921e) (w 0x1eb421b8f329e2f 0x348c1f0813d0dc6 0x2dc0914d23937a 0xdcc2268edf1e6b)))))) (q (q (q (q (q (w 0x348c243832b185a 0xec75c8565061e 0x2b1424584930946 0x2b2448786590766) (w 0x20521d9c30b06ae 0x2552691c6e316d6 0x257c4078d231462 0xc3c01d8eb91886)) (q (w 0x2b1424584930946 0xd5c564890f0cb2 0xece1d9830b0a5a 0x3bc452182271b1d) (w 0xc2c4afc52f12ab 0x290a691cac90766 0x2cc276fc1a70346 0x291448184b50b5e))) (q (q (w 0x110c621810b1e52 0xecc6918edf1d6a 0xd5e1ab8ac90a22 0xf5c19483b90b01) (w 0xff479943b3961e 0xf041c74b31865a 0x3ae44dc8d770dca 0x2b14251849b093e)) (q (w 0x243c32c881d008a 0x295c2c8858d075e 0x22840fe85230efa 0x227444f88a512aa) (w 0x215c564852f10d6 0x121c21b8d069a47 0x42c562848b1a4a 0x148c2c685a31a46)))) (q (q (q (w 0x295c4aa88a103fa 0x215c44f8ac90efa 0xd5c75a88a50a5e 0x6143cd4d078616) (w 0x91404389489a47 0x25842ec887b1142 0x3ccc3fc8a670682 0x121c21a8957061e)) (q (w 0x122c2518eb90aca 0x18dc32c89a7158a 0x2b247288857121e 0xd5e18583571a0e) (w 0x255e52182271de1 0x74a683c6311c81 0x19bc2b24e419402 0x19be249803b0946))) (q (q (w 0x2da630b8b690565 0x27ba131c2630bb1 0x98c122831716d2 0x26f418a83e11c82) (w 0xc3c337841b09d6 0x2b1424984a30076 0x1dfc3638659141e 0xc2c564865d121e)) (q (w 0x43c337426386ae 0x124c01d843f090a 0x243c56286590916 0x98e1ab82630616) (w 0xfe2bc803f0701 0xea18aca3107ad 0x124c25185651d72 0x2fc06085f486af))))) (q (q (q (q (w 0x200462987f4817f 0x19be2058f308acb 0x3aba5b4c5231b15 0x3906125823f12aa) (w 0x232c757838314b9 0x22244aa840b07b6 0x37645b5806d0f52 0x295c1858865168e)) (q (w 0x229c487877d0cb2 0x231418788071592 0x297613188d10a5e 0x3902710c40b1c41) (w 0x107c2f14e4180ea 0xeb436c829904d6 0x3754761850d13ea 0x21dc41a80e51bc6))) (q (q (w 0x1dfc50786f1117a 0x243c32c8df9010e 0x90c1358cf88533 0x22f443b8eaf1e26) (w 0x25544328637134e 0x5b44d18135048e 0x388444480870ee6 0xc2c4328e410f52)) (q (w 0x243c31b8659134e 0x22f443b88351592 0x1c8c022830f100e 0x98c468852f118a) (w 0x9944cd441f94ba 0x232c1c18b2709aa 0x102c33783db0a5a 0x2dac03687a91112)))) (q (q (q (w 0x219409e8b471bb2 0x1964388865b0616 0x201c564890f0c6e 0x1c8c453841f061e) (w 0x3a7c4d145e384c6 0x1ea4036824b02da 0x19641cf8e21128e 0x19be31b89a7121e)) (q (w 0xcd41d18a410b41 0x22640f98eaf046a 0x7741238ddf1872 0x1dcc6fc89a301b6) (w 0x1cb432d866f1112 0x243c3bf86370cb2 0x177445e8877106a 0x107c2f1830b10ca))) (q (q (w 0x201c4628ac90546 0x107e1318723061e 0x102c1ed8b310751 0x1b444489551792) (w 0x39045a38b6b0f52 0x19644d3830b10ca 0x2b24453890f0c6e 0x107c005830f100e)) (q (w 0x17522f1c2630a5e 0x28ac11f85d5848a 0x168c32383d700da 0x148c3648d5d0706) (w 0x234446288cb1d5e 0x345a337c40b10ca 0x2c776866f0216 0x295c31b89a70a5e))))))) (q (q (q (q (q (q (w 0x291c01d466f8efa 0x4e40ee82470532 0x24340b689a301b6 0x19bc44480870ee6) (w 0xc2c4328e410f52 0x243c31b8659134e 0x21dc41a8ac90546 0x107c1878807117a)) (q (w 0x98c468852f118a 0x4f472c42998bc6 0x28c479945e3914e 0x310c0628a8d08ca) (w 0x2b242f184430216 0xa6418588650506 0x98c1878807083e 0x1194586888888cb))) (q (q (w 0x201c453830b10ca 0x378a232c263061e 0x231444c890f0de2 0x19be0858dde8bc7) (w 0xe0c1ce88890bc6 0x11142fa84db0a5a 0x201c14c828308ca 0xa6620f8263061e)) (q (w 0x391a20fc3951529 0x24bc55b4465861e 0x143c43d45e3873a 0xc3c287cdc90ff2) (w 0x306c1a8852e8ee7 0x266e002839d146e 0x82a4fac1fd1191 0x29062eb859d094a)))) (q (q (q (w 0x1cc523ca7b1329 0x4446d3850f14bb 0x1134548446588ca 0x1d4a5a3c00719b2) (w 0xc3c2324753800e 0x3366194899488cb 0x345e67885ed0565 0x142637185091039)) (q (w 0x23b26e4caa107ad 0x1741ee48ed8c0e 0x26541a083d71bab 0x1cc15788ed1542) (w 0x119408585090a1e 0xabe6d38983021e 0x1cc21a847f1b91 0x10d4550847f1baa))) (q (q (w 0x2654039446580e6 0x260c1578a5c9b93 0x10d453b42af9b4e 0x1dca1fdc3fb1542) (w 0x30b2157cda7055e 0x143c4ca8773895a 0xabc7238da71307 0x1422157c30f00e6)) (q (w 0x3b7a232c48108ca 0x69c67845098742 0x29761a68c5f06fa 0xd1c53bc2070aa9) (w 0xddc53b4c5f8ada 0x390621a8b409bb3 0x398a723c1f30b39 0xa40e84e459c8a))))) (q (q (q (q (w 0x15b42aa83811402 0x26441db8ab29ca3 0x1cc4c189809cb3 0xd044ca49839b4e) (w 0x29ec49484649cc7 0x3724256834118f2 0x143c4c0898300e6 0x1196039851d1b4e)) (q (w 0x1cc287c18117f1 0x31324c0c465055e 0x2e4423249838212 0x369e186826e989b) (w 0x35e26e4c0050751 0xb6a6bcc1a1035a 0x7f473f8eb59d36 0x5cc5334eb985e6))) (q (q (w 0x3c4e67988d29d87 0x1804039851b0c45 0xae45534f299302 0x11940c08a7f055e) (w 0x38bc4304a7f80e6 0x212a553c79310a6 0x3cde41e87911c5e 0x29fe03984e114fd)) (q (w 0x2a6279cc56b17d5 0x29fc5d38c4d0eea 0x146c794898108ca 0x11941578da700e6) (w 0x2ab403984e104ce 0x99e2338b0a80e7 0x28da157c36d0901 0x16b459c446586a2)))) (q (q (q (w 0xc401684869303 0x244c03b879a8063 0x200253fc07315de 0x2ab63fc87f50f1e) (w 0x29fe0398a7f1e5d 0x3136039813d09a1 0x36c20d88f50e16 0x21f47718ac49e53)) (q (w 0x1cc4874f2f80e6 0x1a9a79ec9771e77 0x2e1c4514f3f815a 0x3d0e0398ac49e83) (w 0x3d164a2870b165d 0x39fe3cd81fd1cfd 0x2f942c88b53099d 0x1c2435b838903fa))) (q (q (w 0x1452384c0730e76 0x1cc1f680791a4e 0x2d4e3028b208e77 0x349e12281fd1c99) (w 0x30ce03981c31865 0x175c2bb85b11a11 0x1ab45a24d098bb2 0x278a356c07307da)) (q (w 0x1cc6f349e38776 0xeec4084e4d827a 0xedc25289e29e8f 0x2ab66268aac9e93) (w 0x11441f183e7085d 0x299c79489a89e97 0x3d360c287b89e53 0x226a7a7c0731379)))))) (q (q (q (q (q (w 0xfac4514f51958a 0x2dac3fd4f5390f6 0x122c7a14f559136 0x222416387b89eaf) (w 0x121c1a389949eb3 0x324c3f14f5b82e6 0x26ea7aec0730f1e 0x260e4c18485021e)) (q (w 0x1cc3be89cf1eb9 0x228475c879a9ebb 0x1df47ae89870fb6 0x3d6c29689830836) (w 0x13d41658f590306 0x394275cc18100e6 0x15b41a38555040e 0x36c4e78c3e9eb7))) (q (q (w 0x3a6c3fa8a7f0efa 0x29fe03982cb10f6 0x200424280db1e31 0x371c7ae8c530836) (w 0x243c32c877d139e 0xb1c3de4c3f80e6 0x30fc7afc8a71e33 0x36c45a24f619eb2)) (q (w 0x30fc32c87f90f36 0x62c53f8073121e 0x29fe27a8eb91ec2 0x399a75cc63d1111) (w 0x232c757813305e6 0x1cc165863d0fd2 0x3d8631e88a69ccf 0x3d821a4c3491281)))) (q (q (q (w 0x13d453f8eb91cce 0x1af43888f249283 0x7f437a82db0836 0x1f5c4418f5905e6) (w 0x29fe43e887b1d36 0x210232ec0730cb9 0x3c964538e678576 0x2fe437a841b1eba)) (q (w 0x29fe53f830f13ca 0x2e041a38b9b1e5d 0x2bb43e24f2f89f2 0x1e3c4bb88ad1196) (w 0x2b12576c073121e 0x2bb4039889b1a4a 0xd1c5cd8aed93ca 0x2eac20d8f2f1702))) (q (q (w 0x29fc27b84f913ca 0x3b8c6a44b9b9282 0x3526039887d02f2 0x106c6a4817915d9) (w 0x29fc5cd852d1306 0x22124c1c9410596 0x26120b2c7d702ca 0x36ec0fe813305e6)) (q (w 0x29fe03988ad0fba 0x229c44d8e4b1145 0x2e6e0bc8ee895db 0x279443e8de70fe9) (w 0x279461f80731b8e 0x13ec74c88ec9a93 0x1ab43cd8d2709e6 0x22843fc82f31b62))))) (q (q (q (q (w 0x352443d87db1136 0x260c4a0807313ca 0x219c40981648d5b 0x1cc4f2887d10fe) (w 0x5944f28c3e82cb 0x21ec7a0889a82cb 0x25044f286ad02ca 0x1fea0b2c0731306)) (q (w 0x1ab64568dbb165e 0x17d261fcf5b1701 0x349e24289bb0176 0x349c06d835711ed) (w 0x14b4556841b090a 0x26f456283e1187e 0x243c4e786590d5a 0x25044f282cb0efa))) (q (q (w 0xd5e03981651306 0x26f469283ed1a45 0x226c691c073158a 0x25044f2835710f6) (w 0x14b4693435782ca 0x106c2428bab020a 0x25dc3568ee9155a 0xb2c3be890f139e)) (q (w 0x279427b84f900e6 0xd5c0b289831282 0x594576887a82cb 0x596039894106ae) (w 0x28f457280ad0d71 0xd5e6d8807305e6 0x1cc74d81211eb1 0x1ab67618c028243)))) (q (q (q (w 0x25060c0830f17f1 0x2a44c1c2bb16b1 0x84c0b08c93052e 0x2be44d18673139e) (w 0x4cc179877d0d72 0x250445488b30fba 0x2652054c0730bba 0x27946fe84ed0d5a)) (q (w 0x1baa054c1650152 0x2bbc4038e91058e 0x134420d848501b6 0x371c235877d139e) (w 0x28f605486eb80e6 0x300c4ca856d1e51 0x27946fe89d109da 0x2a60b280a9147a))) (q (q (w 0x1efa51ec5ad1731 0x13d445982c702f2 0x36c5ba8c4c955b 0x4f43be8ae5139e) (w 0x13d44f28aad0ff6 0x13ea054c0730152 0x2eec29583bf1742 0x58414b8982955b)) (q (w 0x268c33980ad0426 0x1df457286b915f2 0x228a14bc07305e6 0x13b44ca86ad12fa) (w 0x1cc27a87db05e6 0x1fe46d882969307 0x3d8427a87db1306 0x2a444e88a71136)))))))) (q (q (q (q (q (q (q (w 0x1f92054c1650bba 0x4846498b051e66 0x1df448789cf12ee 0x106c22d84fb0776) (w 0x1cc28889e51606 0xa5e1948c348243 0xa5c18781211e49 0x2a42888165155a)) (q (w 0x1f6c1ab87f88243 0x21ac44e881b114e 0x14444f281210dd6 0x38245e341218152) (w 0x1cc2d68bbf147a 0x243c4bb8b9b06af 0x1cc27c851113ca 0x48405481651702))) (q (q (w 0x1fd41f588028dd7 0x26f41ab8e4d121f 0xb04326435780e6 0xd5c691887a9307) (w 0x13e428889e51702 0x59405481210dd6 0x4860888bd88153 0x5960398b3b0fb9)) (q (w 0x2d42054c9210151 0xd1c5d984870066 0x2efc19743578a56 0x1602375c5ad178e) (w 0x12b44ca4aed9912 0x2bce4f28af2895b 0x1cc05484ad14fe 0xa5c5568f4694ff)))) (q (q (q (w 0x2cec53f8f509677 0x122c25689e509f6 0x2d6603980a908c2 0x22cc48182c70f7d) (w 0x2dd627a84f90152 0x13d45794b9b96b2 0x2d640548b9b00e6 0x231c1268d0095e7)) (q (w 0x1d5435c4b598fc6 0x4cc179841b122a 0x1f7445781651156 0x3d0c0398dfd1166) (w 0x37f42458a7f155a 0x59605484ad15e6 0x1f6c451824d1769 0x122c25681651136))) (q (q (w 0x2dd40398af30152 0x37f47ab80a882cb 0x26120b2c16515e6 0x1f746dd813303fa) (w 0x1d5603984af115a 0xa74184822d1621 0xb2c5a1852d138e 0xefc1dd860119f6)) (q (w 0x594257846109f6 0x1c2475a49158152 0x7f439087170cb6 0x1cc32185128e13) (w 0x29fc3848b5894ff 0xbb43aa848b122a 0x12bc300846119f6 0x2d5a384c0a902ca))))) (q (q (q (q (w 0x1cc28947558266 0x13ec1dd8b10922b 0x226c2458979048a 0x18042308cfb05da) (w 0x1cc0548165095e 0x2bcc12688a295e7 0x2bce176848b12f2 0x226c300846119f6)) (q (w 0x2a40b284af0e12 0x5942598b8100e6 0x29a435e47098152 0x7cc14e82db0be6) (w 0x15dc2ce8a0b1b86 0x4cc176860112c2 0x15741b546bd80e6 0x47c36c83e90666))) (q (q (w 0x22bc5618317186e 0x58406480cb0d7a 0x4cc5ab86c70ce2 0x21f43df87dd1156) (w 0x122c454886d103e 0xbb425b8601095e 0x9144bc40c980e6 0x1cc176848b173a)) (q (w 0x47e03987548197 0x1c5c08f8e6b0fc9 0x122c06480cb14fe 0x32603982ed0c02) (w 0xedc0648af31135 0x13ec1d583bb077e 0x2ab4300846119f6 0x2a40b284af0e12)))) (q (q (q (w 0x5942598b8100e6 0x1cc4d140a98152 0x3d1c5478bee8197 0x596039897c823f) (w 0xdae3d081c30f21 0x1a8235ecdff1a69 0x1cc59946a180e6 0x1d560398eea8e13)) (q (w 0x25f612d825d1a09 0x133c1e58f4b0a25 0x19e44e786ef0e2e 0x144e039867b0cfe) (w 0x1214243841b16c5 0x93457349a380e6 0x1c762ac871c94d3 0x2a3e22d84611605))) (q (q (w 0x2b0e4258b051085 0x212a573c2451bd1 0x2192579c8c10386 0x2d5e41c8b338576) (w 0x214c3f88edb1c7d 0x2d8e15c87b496b3 0x2dd641c8921096e 0x2d5a5cdc2bb1071)) (q (w 0x1c744304bab8152 0xd1c5ca85a31202 0x2a45c088531776 0xd5e6af83568e3b) (w 0x24825cac0731b81 0x2eaa5e3c4f917ce 0x1dfa5bac0a916ea 0x21c3aa477f80e6)))))) (q (q (q (q (q (w 0x232c4038bab825a 0xc3415d88a70fd2 0x289a5eccb751d7a 0x38fc4654bef8302) (w 0x30d6043863d0fd2 0x2dd261bc1830f21 0x2eac3f74c4d861a 0x212442087d1061a)) (q (w 0x2eae5ba8bd9107a 0x2e842788357065d 0x36425ecc52b155a 0xbfc1808c030af2) (w 0x16b408f86eb1672 0x233a08fc4ed09e2 0x21c4b24d018576 0xaec3f488071bae))) (q (q (w 0x328c5f78d01049a 0x2f645ba811f1d7a 0x62c5fc49659756 0x19fc32b8f371947) (w 0x143c3f78087199e 0x1f44423884b0ab6 0x3af44b28841109e 0x2eac5ec8b75023e)) (q (w 0x5fc76e8806823f 0x1c844d382411e46 0x22cc6eb8b05144e 0x3af4680824d0576) (w 0x29a24b2c07313ca 0x211c4258a698ab6 0x25944278d239086 0x2a3c27d8b3b1d7a)))) (q (q (q (w 0x47c14b8bab17b2 0x256c1a487ca823f 0x39cc12e851303a2 0x1cec3aa87a9026e) (w 0x232c4038389010e 0x26dc15d88bd114e 0x11ac186856d0aaa 0x3aec1a389e50bba)) (q (w 0xaec5c388ce8a27 0x3aec289895b936a 0x2e0427a89e509f2 0x144e0398b75023e) (w 0x104c61f84b517f1 0x210c39d87911702 0x390c425496589ea 0x210c424838912ca))) (q (q (w 0x144c420883d109e 0x1cc08f84f513ca 0x18ac73a85da8a27 0x1ea42f785f51352) (w 0x1cec20d83e10916 0xe243c789bd158a 0xaec45388cb1166 0x47c27a89e51d7a)) (q (w 0x2dd4289852d178a 0x256c75e451380e6 0x47c27a89e50a26 0x4dc3f7451380e6) (w 0x126c64e8c53085e 0x2b1454989cf07c6 0x1e3c20d877d1b82 0x213c42288431092))))) (q (q (q (q (w 0x11ac2898841107a 0x13d44f284f90bba 0x1cc08f8b8106b6 0x2c1404389be885f) (w 0x22cc6eb8807049a 0xaec6914513919e 0xd5c75e830d0a26 0x13dc27c842f0dd6)) (q (w 0x2dd41818b8109ea 0x1cc48c411f823e 0x10be0398ac686af 0x2482289c5ad15d9) (w 0x31340c745db895e 0x3bba48cc11f0bb6 0x12dc490495b9b22 0x47c738811f1232))) (q (q (w 0x1f4c1878b58823f 0x2a442f8857023e 0x48462f82629233 0x12d4653496580e6) (w 0x2164432863d12ca 0x219431e8b8492cb 0x1ed24dec07307d6 0x26f425a89bf858e)) (q (w 0x2164432896510c2 0x13d45c0885f0712 0x2a442b88531232 0xc2c08f4965823e) (w 0x81c2ab496592ca 0x25c24dec3470a56 0x358c5338edb05da 0x300c35686eb048a)))) (q (q (q (w 0x26fa356c073147a 0x19fc32b8aa70316 0x1fc476d812d02da 0x1ab4430855b061e) (w 0x12b44ca89bd10ba 0x18f442b84f109da 0x47c4b287d310ca 0x2182356c0730152)) (q (w 0x2a3c27d8b3b14d2 0x216414b8aad10ba 0x219442989650d5a 0xd244df46ad8152) (w 0x2e0442c871d04c6 0x47c35684f909ea 0x2a4432863d12ca 0x1ab608f830b00e6))) (q (q (w 0x1bae3568bc71231 0x91476d81f30d35 0xedc4f1830f0b3a 0x188c1268c1c8d37) (w 0xbb4318869b10c2 0x2ab45478cfb09f6 0x176c42c8989052e 0x47c37580a90c02)) (q (w 0x34122edc0730d5a 0x2e045f38ab9180a 0x176c30084f91d66 0xc2c35680a90dd6) (w 0x2a3c6ac411f823e 0x5aa2edc11f1606 0x1cc0b7416b80e6 0x11c6039847082df))))))) (q (q (q (q (q (q (w 0x5b228bc0730a2d 0x1cc49f416d80e6 0x134e03984d28d37 0x133a268c07309a1) (w 0x1cc28a44cf80e6 0x11d603984748a2b 0x11ca23bc07308ed 0x1cc26a447380e6)) (q (w 0x1ab6039894e89ab 0xf321e5c0730795 0x1cc1e443cd80e6 0xf3e03983ce8793) (w 0x259a375c0731225 0x1cc4bc471d80e6 0x24660398ad89227 0x1df231bc0730c6d))) (q (q (w 0x1cc3c0477d80e6 0x24fe0398ade8f03 0x2b924a7c0731581 0x1cc3a0496580e6) (w 0x246e039891a8e83 0xac24b3c0731925 0x1cc5fb42b180e6 0x1dbe039876e92e3)) (q (w 0x2ed222bc07308ad 0x1cc696497980e6 0x26fe0398db2937b 0x1ae2534c0731ba5) (w 0x1cc4c246b980e6 0x2a9e0398dc4930b 0x1b22530c07314c1 0x1cc68846c980e6)))) (q (q (q (w 0x2ae60398e94955b 0x3aa24d2c0731349 0x1cc57c4ac180e6 0x2b1e0398ec8958b) (w 0x392256cc0731855 0x1cc76a4adf80e6 0x2566039895895cb 0x1d42576c0731c05)) (q (w 0x1cc477475180e6 0x2be60398ef691df 0x3c0259dc0731d2d 0x1cc5124b5980e6) (w 0x2dd60398c90944b 0x2b22131c07304c5 0x1cc0834ac980e6 0x1de60398778820f))) (q (q (w 0x37e2577c07315dd 0x1cc38c4b8580e6 0x1ce03982988e33 0x3cea14ccea51e75) (w 0x70c38e4b878e22 0x2ed638184749757 0x2f1e6e68e450fdd 0x12bc203841f182d)) (q (w 0x29a65348838883f 0x175a5ecc5750c4d 0x11da5fbc5b1094a 0x172c59c4c1d933a) (w 0xe0c267440d881a 0x20fc5d588908b97 0x38143cc4bab8fee 0x30fe03a816e9857))))) (q (q (q (q (w 0x22c626cbe714b9 0xffe474899107fe 0x2e123a9c02d0ea5 0x2f3c26a4c5f8d06) (w 0x127425086d89923 0x327c473816c9927 0x22c1ee48e78256 0x327e0c287e6993b)) (q (w 0x1c5c28a4ca7825a 0x325a691c3f11a23 0x21c1e64c978222 0xacc18589249a4f) (w 0xf8c28a4d2d8c46 0x3526095816c9a6b 0x4526d9c0dd0ca1 0x145a6e0c0050016))) (q (q (w 0x8f26e2c6790e2e 0x540f04dd383b2 0x5b405580470442 0x1d40b7809b013a) (w 0x7645284015852a 0x8fc0558051003e 0x269c0b7816d0482 0x2b6a023c2950d06)) (q (w 0x16e4665409b8882 0x7863058b20813b 0x2b4a110c9cd0a29 0x235a528cb430462) (w 0x78c6bf4ccb83fa 0x379e6e986909aff 0xc5a6f4c2c30d0d 0x34b2023c6cd008e)))) (q (q (q (w 0x121431383711656 0x246a595c4b7090e 0x18da6fcc63b0926 0x7f44a74dff8d06) (w 0x145c4e683cc9c07 0x18fc56c49cd87d6 0xdd41b78ab695b3 0x1792704ca871c0b)) (q (w 0x27dc1ef47598eb2 0x17945bc84d493ef 0x1d663ac871696f3 0x10ba71fc40714a1) (w 0x317c3824e43884a 0x317e21284d48e0b 0x232a722cd4f100d 0x1c2c26a4e498a46))) (q (q (w 0x278629189e09c97 0x1f1c735c18b0f49 0x16aa5adcb5b168a 0xedc1d24e8b9d16) (w 0x1bcc341816c9d2b 0xedc54c81909d2f 0x190c6e14a9989f2 0x15d454c832e9d33)) (q (w 0x2a664ea86271462 0x2a2c1a08509161d 0x13c44ca877318f2 0x2794203892909c2) (w 0x1c7a3b9ca990a13 0xf741eb805d0c82 0x120424380bd1252 0x190c32088ae9533)))))) (q (q (q (q (q (w 0x3a6c5508a989d37 0x1dcc74d8e631533 0x37f41338e9a8ee7 0x99c60f850884cf) (w 0x13e40ca42678ee6 0x99c25784b717ce 0x18cc1808e98832b 0x12b44f245099a8a)) (q (w 0x21920cac267032a 0xbac7a282678c7a 0x290c04e86331a7e 0x2545ff825f02ae) (w 0x1b402e817513a2 0xf741d985790706 0x298c5cc85d1154a 0x101c4ca84f5172e))) (q (q (w 0x27946fe84e11ec2 0x15e631e88d082af 0x46c06d81230f95 0x1bfc0b08477018e) (w 0x259c389870d0cee 0x18f43f482f30266 0xdcc1988f6109ea 0x265427884e1161e)) (q (w 0xec6fe89e5080e 0x1fb446840c78596 0xec06384250c7a 0x14b47b084ed0596) (w 0x13c42708b0f0686 0x37f44f28407132a 0x375c079871c818f 0xc2c4e8884f00ea)))) (q (q (q (w 0x65444c87a9061a 0x65406382670c7a 0x399412283430c56 0x55c2d68b0f06e2) (w 0x101c4ca84f109c2 0x83a0abcdfd13ca 0x263c0b0c225185e 0x18a233bc4ed09e2)) (q (w 0x9842e78a310c16 0x3a6a0b0c15702c2 0x182c4ae4713991a 0x14262bb85088ee7) (w 0x1dcc1068af50ba6 0x5842038a310c16 0x22aa106c1570e26 0xea458347138c86))) (q (q (w 0x176461785b70aea 0x23323b9cad30bae 0x187c0ab498f8c82 0x225421288a2954b) (w 0x7c5b64af58c82 0x1c0c2a381db08ee 0x1d7c3b0838d0e5e 0x230429185df0e82)) (q (w 0x21cc45c88a3118e 0x2bd43208895105a 0x276c4c78aa50bee 0x28ac0d1835b014e) (w 0xea41988aff160e 0x7cc3098c2f161e 0x8343b98e9b09e2 0x1d060ca815702c2))))) (q (q (q (q (w 0x1d043afc999161d 0x8343b98e9b09e2 0x5860ab819502c2 0x9464280d70245) (w 0x279c0c68007005a 0x960ab83dd02ea 0x9406bc3710c4d 0x13b427a8157132a)) (q (w 0x6043e340259d36 0x3234012420d8572 0x2d0c59440259d36 0x1d066b58a31065e) (w 0x16b40ca8157183e 0x22b2012c161004a 0x31b419741618c86 0x1d860ab840307fa))) (q (q (w 0x17642db857516cd 0x1dce5ce85d715a6 0x2a966b585751851 0x189a5b3c6431085) (w 0xedc1d44b6d8b9a 0x2c1c2978b651486 0x24845b68d6b1686 0x55c0ca87610ee6)) (q (w 0x30045874761804a 0x3a6c27881570c4e 0x37bc2974b658ec2 0x2d942da859b132a) (w 0x24843b08e9b004a 0x1904762402582ae 0x2d9466b899496cb 0x1d8474d8157004a)))) (q (q (q (w 0x2182012c157190a 0x32340124b6584e2 0x2932012c7611d36 0x138474d4761954a) (w 0x190c45847618ec2 0x55c3b08024954b 0x37f425e8e9a804b 0x1d8631e88ca82af)) (q (w 0x279426181750325 0x13841b7832b125a 0x940ab8c81004a 0x2ffe31e87ca96db) (w 0x30064f28b6d1329 0x2c1c5a185b7150d 0x6540128b6d1802 0x26764ce8472950f))) (q (q (w 0x2a1e01288df150d 0x200a0adc15b1d35 0xcc403689e902ea 0x22543e383d707b6) (w 0x12e4260815b0c82 0x6545438dfd1d36 0x30f45b680250916 0x1fa2012cb6d004a)) (q (w 0x19043f2415b8c7a 0x65632088a282eb 0x1f1a25cc6411005 0x190444a49e98c82) (w 0x102c2048e9a950f 0x37cc3114b6d804a 0x2db42eb825b1d32 0x27940128e9b1c66))))))))) (q (q (q (q (q (q (q (q (w 0x300431586229803 0x9fc1754c0193ca 0x2d540d88ce91312 0xe0c26c806d011a) (w 0x320418a892d193a 0x18c4197816106de 0x9142d185b70b5a 0x38cc23085bb1d32)) (q (w 0x2db46008b1113ca 0xc4213fce9b004a 0x3c440478b558566 0x305c1eb83db08fa) (w 0x35143198c3d053a 0x37cc13f8d6b1686 0x300423085bb1d32 0x944f28e9b1c66))) (q (q (w 0x2841ee408f96da 0x99a13fc5d7172e 0x2c3c1a0862b018e 0x320413f85ad09e2) (w 0x23c2708025132a 0x31e0478e0f16da 0x3d842bc834b13b1 0xc2c1408bc70c3e)) (q (w 0x18400680c705d6 0x2841ed8bc90706 0xdc4732867704ba 0x18ac58783310682) (w 0x9fc2dc85ad0c62 0x2654640818b0306 0x23c27884e1004a 0x24844c7406196da)))) (q (q (q (w 0x19ec4e784d115ea 0x6546fe8a87157e 0xd0454c40c793d2 0x13b4278832f02ae) (w 0x4b40638061011e 0x55c0c581830972 0x1841978175032a 0x138427684f109ea)) (q (w 0x305a012c025011e 0x2c3c5f383591b92 0x94321887c80c3 0x168c5be8700811f) (w 0x148c19a85051796 0x295c0fe8d8a818f 0x148c04785410e56 0x3b2c21584d482af))) (q (q (w 0x16ac3a287490c8a 0x362c0cd820103f2 0x1cc4395871114ae 0x9d45bc42678712) (w 0x1d142d5427f8856 0x8040fc8e8a8697 0x1d0c3888c528a0b 0xe2413f85051b16)) (q (w 0x26e42108ad68af3 0x50409f86450a0a 0xce413388dd0af2 0x14dc0ab83190666) (w 0x148c0478e9b0b7e 0x99e32188a882af 0x9fa0a0c14118a5 0x1084267427f827e))))) (q (q (q (q (w 0x50413f86510db2 0x150c2a080230666 0x1cb438888db11ba 0x55c2c5873f0e86) (w 0xeac2db85d10ab2 0x148c0638e9317ce 0x99c4f28e9b0916 0x1fb2063c08f0712)) (q (w 0x2a943008cb70152 0x2794012898b018e 0x18ac31089e48153 0x2a4526837b14b6) (w 0x3a6c4f281610a5a 0x32465d40a98e26 0x82c29785f30016 0x16742cc898b053a))) (q (q (w 0x29347a486330612 0xeac30e84f9076e 0x2f0c62785ad12c2 0x279401282cb0152) (w 0x187428440a99d36 0x31e74d89e50ba2 0x25fc5e3870508e9 0x3a4c047830b061a)) (q (w 0x12ec5f38e93066a 0x2a44c480c70b6e 0x3a6c4f2848b0e26 0x36dc29840a9811e) (w 0x16dc5f38beb018f 0x2a42b58b4312c2 0x237c74d89e5004a 0x32631e88c48153)))) (q (q (q (w 0x2302054c51b0151 0xc3c42541418c82 0x94320888482af 0x9fe13882aa84cf) (w 0x3a6c0c082b913d1 0xc2618786411096 0xc3c199c2b91095 0x50429081da8843)) (q (w 0x180456785ef0e6e 0xe144c786d7066e 0x106c57a841d0716 0x2b5426884d3118e) (w 0x19ec33e89cf0e5a 0xc2425c8e8916b6 0x20b46fe8613150e 0x26541ad88b910e6))) (q (q (w 0x5d427081950c82 0x2e220a0ce9b09ea 0x47c05484ed01ae 0x37f40a08995004a) (w 0xea06bce9b09c2 0x2d9a0a0c0a91722 0x5d632187bf0572 0x109420d830d0281)) (q (w 0x6564d4861e8283 0x2a44ea43099642 0x43c37a8175066f 0x2a920bac0a9090a) (w 0xe2e0548e0f1242 0x5041c5894113c9 0x13847b0414181ae 0x50419b841d93ca)))))) (q (q (q (q (q (w 0x2a431344b981ae 0x142652680d70aea 0x50420e84b91316 0x107628489e48283) (w 0x322225cc5751499 0x18bc28dc5d1172e 0x116c223861f1712 0x35c4f280a913b6)) (q (w 0x35642234579883a 0x15d42b5845b1242 0x35c05480250af2 0x29f22bcc41d13ca) (w 0x18c64f280d70aea 0xe242918a9b0eb9 0x279405489db154a 0xcbc1a384468c7b))) (q (q (w 0x18f438981e10aa2 0x58431889db0a62 0x15e42d185b70b5a 0x27940a080d70152) (w 0x2fc2223c41d1316 0x15e606b89e50152 0x942cc83b71301 0x17dc53989e08c63)) (q (w 0x148c0ba893f1d26 0x2a431881610712 0x14bc389898b0282 0x111c1c585dd0af2) (w 0x5d606b841d13ca 0x150419a83091d25 0x15642fb873f0e5a 0x148c31e875d0b16)))) (q (q (q (w 0x168c2d681610712 0xe2c2bc871302ea 0x279420e898b088e 0x50406b80a9004a) (w 0x35c4e98c288283 0x17420bac1410152 0x5040ba84ed142a 0x28545a1417581ae)) (q (w 0x5044e981748717 0x25040a0417581ae 0x298c4ca414182ea 0x2f4a20ec62b02eb) (w 0x111e27089950a3a 0x30d22bcc12d0fd1 0x14747b0811f17a6 0x9427084f5132a))) (q (q (w 0x35c4f2814113a2 0x19de74b83ca8c7b 0x3945ff818702b5 0x1c064f2816f199e) (w 0x15642908b770191 0x111c60189811776 0x13c427680250b5a 0x3d84380867d0e5a)) (q (w 0x279431e89d909c2 0x3260a089d101ae 0x3243b08ad502b5 0x3d84380867b139e) (w 0x5044e884e109ea 0x21c31e89d913ca 0x383c064c14113a2 0x16e452d415b81ae))))) (q (q (q (q (w 0x56c043897e888f 0x15d42ec415b8282 0x19f652687070c7b 0x322284c5090191) (w 0x1c0605480d717f6 0x3a4a321c64313fd 0x188a382c4251712 0x582395c0c90152)) (q (w 0xcbc3218f490eaa 0x25fc0ad80d71702 0x182c284898b0282 0x324395860d1d32) (w 0x1c1449f41418e02 0x2e5c25285210706 0x262c0548d290c62 0x18ac30585f70a12))) (q (q (w 0x2a94380860d1d32 0x5042ba872b0c02 0x2e220adc0d70192 0x24fc2128e930a36) (w 0x2a45f887130a46 0x18bc315860b0bee 0x35c0a08575154a 0xe24064872b0c02)) (q (w 0x14244c5815b02c2 0x5060f0838a8153 0x35c0648e0f0151 0x3ae419b808e8153) (w 0x960548267004a 0x320c2ba85b71841 0x34140368948811f 0xcc44e0830b07ba)))) (q (q (q (w 0x1cb42a185410386 0x9431b877f134e 0x271c68185230ab2 0x243a68d910f06) (w 0x3c6d48d911486 0x37442df8577001a 0x175c1228c830aee 0xe64610400d811e)) (q (w 0x2b92007c09107b6 0x19644cb8a791292 0x1b479d878105d6 0x1961cc84e700ca) (w 0x182c1978b811506 0x91401282890c46 0x14bc521822f04b6 0x3c2eb82251a62))) (q (q (w 0x15d4047800d013a 0xa2c03240a99906 0xcbc5c08a830616 0x19669880250c16) (w 0x188a064c07502d9 0x96c12280a900ca 0x34c42978a43045e 0x6bc00785d7044a)) (q (w 0x15d4047800d013a 0xedc66f400f9906 0x182c197830f00cb 0x2a600585750c66) (w 0x37ec42e89a51071 0x182c3c2832e81af 0x265c06b806d0c66 0x9142ba80250f02))))))) (q (q (q (q (q (q (w 0x320c12d800f0152 0x274698852f1486 0x23c2eb800d044a 0xc34032832e8153) (w 0x2c05486330c16 0x96c6418575001e 0x23c006809d0bae 0x1961db8afe801f)) (q (w 0x15d4319860b065e 0x3404e800f1906 0x1094268400d811e 0x36642800c801f) (w 0x1b4047c0250dd5 0x365f8800c8153 0x28c206bc3e11e9d 0x32220adc00d183e))) (q (q (w 0xed459c41618b5a 0x6fc556422f8b32 0x16441d78b830492 0x1df452b81fd1aba) (w 0x1dfc50785e104d6 0x221c291881310a6 0xcbc7a488830616 0x22042df86270aea)) (q (w 0x2fec6428dab0422 0x188c300860b0bee 0x99e0ad802517e2 0x150a19bc9731499) (w 0x1cb44408dad153a 0x99c5f880250efe 0x35c43e438b82b6 0xe2a06bc4e114b6)))) (q (q (q (w 0x220449088870a46 0x3a521c5cbf102b6 0x16b42cc8063066e 0x56c1c588831486) (w 0x3a5406b832e866f 0xcdc3058025076e 0x16b4521859900c6 0x35e0ad838b1106)) (q (w 0x2fc406b89210a5d 0x1ec71a816a81af 0x2c741b68550866f 0xe2e32b878086db) (w 0x1862284c2590b8d 0x11da30cc7810cae 0x19640b646318e06 0x1c0604386439e76))) (q (q (w 0x1642382cd0f0ef9 0x32a389c19b033e 0x1bbc3c0472b804a 0x1d0e20585d68e7f) (w 0x1d563fb8c2b02d9 0x19323aeca9f0f01 0x18da3b0ce35056e 0x15bc2ec4785808e)) (q (w 0x26262a4861e92ff 0x1e024c5ca530f01 0x27462a1898f8e5e 0x1d824e9c12d12c9) (w 0x5944b282fb05f2 0x276625d89208ec3 0x6143ec812d0ec1 0x205c44782b90f76))))) (q (q (q (q (w 0x18fc4f0c83f10d2 0x369c3fb807b1856 0x27a64718a4c93cb 0x49c50c49ff873a) (w 0x27fc4498aad0ec2 0x9344348817111e 0x1f6415b82b50386 0x20fc15c87bb030a)) (q (w 0x1ec615863f00da 0x1fdc04388790102 0x1d864f2888b1b4e 0x382a4f2ce531855) (w 0x1d8444689e50572 0x4a471a4761907e 0x205c3fb8bab02da 0x19340bf883f10d2))) (q (q (w 0x19640c287d905f6 0xadc15a86a30f76 0x93412089630572 0x14ec40b888f004a) (w 0x27963b0883f0386 0xadc17d82b50355 0x205c447802512c6 0x205c094864f049e)) (q (w 0x19643aa80ab10d2 0x3bc0e182410d46 0x1e6412787611756 0x1fdc41f853b13ca) (w 0x541fc8e228eab 0x1d543ec802512c6 0x223c3fb8bab178e 0x19a429d8869102e)))) (q (q (q (w 0x93c12086a30cb2 0x20fc0e189e50f32 0xfe428a40158ec2 0x90435189770c7e) (w 0x394c4464669849e 0x27943cc80150cd2 0x5641f81c30ec2 0xf6c1ee839519a1)) (q (w 0x27843fb46699262 0x19a23aac0251b4e 0x21e43aa888b09c6 0x2244036808700f6) (w 0x566d387f7002a 0x1e1235fc6bf107d 0x21a440b888f002a 0x9340128da70fee))) (q (q (w 0x1d560618288802b 0x93400a8c2b0f09 0x223c6d387f7004a 0x16f200ac869102e) (w 0x12ec31445bd836e 0x1e161528e4e8ec3 0xcbc4ca83d1042d 0x25846ab8acd0aaa)) (q (w 0x20642b78e3903ce 0x18cc1db82ff0602 0xd409142178b5a 0x313c35f846906aa) (w 0x15541da832f07a2 0x79c0f58961159a 0x225410b856f1c72 0x1e620f5c26f002a)))))) (q (q (q (q (q (w 0x504740888d0e12 0xc0468d8c8901ae 0x9429885ad0a5e 0x1c1c12f8a3c87a3) (w 0x206417f860f1912 0x16b41da8c4f07a2 0x26aa1e8c3830a62 0x85c0f583d11686)) (q (w 0x14bc2ce830d0fee 0x225429885ad04de 0x18344d541eb802a 0x22542d686331032) (w 0x146c2aa4217802a 0x85c2b78e3903ce 0x5444a85ad05c2 0x2c521e8c26f040a))) (q (q (w 0x6d42d68d1311be 0x14c4297856f12c2 0x206417f82168a37 0xf440f5421784de) (w 0x22320f5c52f0a62 0xf461f0851d1e9e 0x258410281ed042d 0x22541378a43173a)) (q (w 0x85e1e881eb002a 0x35141df85cd0ec1 0x277c2a945cd8c1a 0x9044d281bb1122) (w 0x17346ab879900f2 0xaec44c82b90f76 0x18dc4d38895048a 0x3b4c4ef89aa8b9b)))) (q (q (q (w 0x9bc2e685d90ab2 0x225c00a8895107e 0x1cbc44983d103d6 0x85e43c82170f02) (w 0x1eea2e6cc6707b9 0x226415c800d0976 0x85c41f85b70576 0xf4400a88950ba2)) (q (w 0x342b589aa801b 0x3b4a10bc015112a 0x1afe44b8893131e 0x269c5ce8ae71485) (w 0x342ac86bf0c6e 0x85c448883f0386 0x5444a81eb07a2 0xe243ae400d804a))) (q (q (w 0x26ac2bb8db683d7 0x85e0068015112a 0xc042dc8d311355 0x9bc0068015112a) (w 0x3430089aa87a3 0x26ac6db800c8d7f 0x14b422d832f0ada 0x341df85f10be6)) (q (w 0x225435f86330b5a 0x85c40c4015802a 0x9bc00a8281042f 0x2c42006c3d1001a) (w 0xbfc10b401591be 0x3600683d104de 0x135210bc30d178d 0xedc1eb426f8712))))) (q (q (q (q (w 0xf460b787ee8503 0x2bc228804f0da1 0x1c445608967165e 0x3cec32c816d0032) (w 0x3d0c1b1812b12ca 0x7e450b46bf9e9e 0x5b416d804d0032 0x261c79d865912ca)) (q (w 0x124436c46d18efa 0xf9436c475d891a 0x18fc4e643e987d2 0x4cc1798ac48ec3) (w 0x1eee12c80ca8f33 0x3cea3ecc2f30e55 0x260a40bc335176a 0x94618b825104aa))) (q (q (w 0x26e212ac42708e1 0x30f21f9c3f307ee 0xfde1ed83dd06de 0x37ba40cc5231181) (w 0xc04762483f897a 0x44438f488b85fe 0x943be488d8216 0x224e4c585909123)) (q (w 0x1f343ed8b2f0fa5 0x228c09e88609133 0x259e138894e92c7 0x21c24c5cc4f01ad) (w 0x263e18d831f0b16 0x26ae47a813d1921 0x294021817f0621 0x9455640439bba)))) (q (q (q (w 0x70c0218245139b 0x11844d54043909a 0x18dc4e786831357 0xc3c40280251122) (w 0x15c452832f0086 0xf6c1c18e210732 0x230c4318341069e 0x1ca2021c3dd069a)) (q (w 0x6fc03d829505e2 0x151411f80cb038a 0x17442eb8559048a 0x7f4449858f0b46) (w 0x1e044cb877f0e5a 0x22944d5832e93bf 0x277c4648eed17c6 0x18dc4e78a570d06))) (q (q (w 0xc3c40280251122 0xd0419883db0706 0xd3446188630a5e 0xf741a78715014e) (w 0x340c5fa88d09357 0x176412e825b0576 0x1dfc39685450ab2 0x26ac42681c3004a)) (q (w 0xf741a688c30662 0x30c44fa80429357 0xf741a6852f1356 0x2e044f7404390c6) (w 0xd0402188cd02ca 0x56c468404387ba 0x1d062d787409357 0x277e18782bb1099)))))))) (q (q (q (q (q (q (q (w 0x5f412587d90fcd 0xc3443181830f4e 0x27960128f5693c3 0x29824f0c9e11162) (w 0x1fc04285670626 0x2ab461982470492 0x22ec43a88c903fa 0x2932042c1c310c6)) (q (w 0x8947a483a5147a 0x290c778859900c6 0x14bc46180850b5a 0x94187884d061a) (w 0x23444f080d70782 0x23444f08bf113be 0xae478b408593be 0xc3c42684570fce))) (q (q (w 0x214466824d004a 0x2ab2042c30d10c6 0x234643188c903fa 0x20147268ab9112d) (w 0x13ac45888a5010a 0x9443189ef09ea 0x6aa4efc0250196 0x35c445249e185de)) (q (w 0x2144028125027a 0x277e12689de93df 0xbbc13c8f151289 0x2b144a7868301d6) (w 0x940fe863715de 0x15242c049f5827a 0x25845cb898b12aa 0x27d446485ad11f6)))) (q (q (q (w 0x21d402183dd112e 0xa8c20583c11062 0x218c4ef88cd0622 0x2512021c085100a) (w 0x10c03689f59bfe 0x944318085100a 0x14bc2a489608087 0x38842058eed156e)) (q (w 0x32b41778c38942f 0x91c124801f1c4a 0x2524375824302da 0x196c34189a703fa) (w 0x1f9a539c0250c6e 0x2e5c122845717aa 0xe0c2c785a30e86 0x29cc03683db07ba))) (q (q (w 0x23240fe877d14ae 0xa8c02188a5142e 0x22ec43a840b0622 0x218c04288051062) (w 0x10e4ef88cd004a 0x1d422bc2a314e5 0x395c0b64a178622 0x3bc15a82b705e2)) (q (w 0x18dc37580cb0d06 0xbbc3264a73804a 0x29e60b48e3505b2 0x29e44b28e251969) (w 0x9431b865b0ace 0x21d450b88c88acf 0x21440288311176 0x285e02187a710c6))))) (q (q (q (q (w 0x190c04280751009 0x94042880513de 0x218c02187a7142e 0x35ac531895e8c87) (w 0x1f9c2d68b810806 0x214402824b11ce 0x190c036802510c6 0x233402187a7142e)) (q (w 0x28f45ea404393be 0x914452812b0fce 0x1a0c0238b6b02da 0x22ec43a80870c6e) (w 0x9404288051062 0xc42321c887119a 0x159a22bc08708ae 0xbc415b807d0106))) (q (q (w 0x1974363831714e6 0x115c464495f804a 0x277c02188870c86 0x201441888bb10ea) (w 0x1e9a021c863010a 0x2d3c0b644578316 0x17a321c07507f2 0x38c577405f873a)) (q (w 0x2e740f6896093bf 0x285e1ce88e293df 0x48a4bac10112e9 0x91471c409f813e) (w 0x182c54b862694e7 0x24c453a4a798c42 0x29f604383ce94eb 0x2bda543c0750e39)))) (q (q (q (w 0x205254bc0f3183a 0x296c13045018a02 0x2abc3c542318462 0x27f445548159006) (w 0x2a6622c862293fb 0x83e0528229041d 0x1722114c3b51979 0x12ec08a438b8716)) (q (w 0x1a43f14a9f97ce 0x2a960128f3a80d3 0x2a92557cf1b115d 0x29c40654ae7976a) (w 0x2c4622e844c95eb 0x188a58ec24d1109 0x29f2588cc5d1622 0x1ffa4eecb8513ba))) (q (q (w 0x36044574b21810e 0x242c0b74b399a42 0x22b41c48676969f 0x75c0b64b5b90fa) (w 0xfbc1e641d7827a 0xd961b28d7e96cf 0x2d3a5b6c6051c4d 0x13043134b4f80da)) (q (w 0x2de61088d0496ef 0x118c5038a15098d 0x118e7138bf115a6 0xed61ef83b507b9) (w 0x22bc46a871d0ff5 0x74c7888b2291ab 0x1d424c8c2a83a7 0x110c08584888933)))))) (q (q (q (q (q (w 0xcac5264a07869a 0x2df624989149647 0x2e461978be70241 0x29625d5cbe702b5) (w 0x10fc08a4bb5811a 0x32744f34bc9888a 0x2fae1268ed89797 0x37aa07ec10101f9)) (q (w 0x18ec13146418c82 0xd26194834884c7 0x2d625ffc63f1a45 0x18fc5ba4b5982ce) (w 0x2a3e1958a8e96eb 0x126253ac32b14e9 0x145e5449982ce 0x18e631c87789797))) (q (q (w 0x41a01fc32b007d 0x345c56d41078c7e 0x14160cd85048ef3 0x190a600c2191995) (w 0x9418b4643849e 0x5bc33c86c71807 0x98e3098262983b 0x103201fc413007d)) (q (w 0x184c083440d880e 0x2cae0828b2a820f 0x13f231fc63f0c85 0x23c40b644fd8c76) (w 0x5b2321c0750496 0x15cc2964337866e 0xc0417f8d9091e3 0x30ae1df8d309853)))) (q (q (q (w 0x318a61ac5350a85 0x339a086c10d06a6 0x3c0c1be4c679262 0x33c4051834d000a) (w 0x31a41ed4c8399ea 0x27f44e848e391c6 0x24ba4e8c8ab1162 0x21f2497c05900ba)) (q (w 0x39fc43d4c699eaa 0x2a92644c0251142 0x1c2c0b64c918cb2 0x3b442e844d189a2) (w 0x167c2d7822f0bae 0x1ef40718840845f 0x1ed416388648e17 0x15bc74e8552996b))) (q (q (w 0x21ec09e88528adf 0x4f41374cbd8fea 0x26fc786816c84df 0x110c14285f4937f) (w 0x33461f68f4e9997 0x335e155828f04f5 0x186266fc1050325 0x34044254ce984b2)) (q (w 0x1fbc2fe88069a07 0x1fec5ad889a8bfb 0x343e58d88ce96b7 0x1fea68bcdc502d9) (w 0x21c4424d219bea 0x9479e4d239006 0x356607d80c49aaf 0x360622282850be5))))) (q (q (q (q (w 0x1e6a6d3c33508e1 0x112c26d4da98496 0x112464a8f348897 0x16826d5c39d0742) (w 0x2212565c5991596 0x3cc3ff4dc59dc2 0x2ebc2ce4dc9908e 0x118446f89c4975f)) (q (w 0x2ec61d18bb0938b 0x25e26f5c3eb10c1 0x181402a4979848a 0xb1c40340559596) (w 0x43c6cf4def8f5a 0x58e1b181629b3f 0xd045188dd51515 0x124c57e803a86c7))) (q (q (w 0x15346964dd58916 0x15360828487090a 0x1bb2696c5a30b01 0x287442446ed8ab6) (w 0x2e1e5c38c529be7 0x215c0968dc70fa5 0xbcc3eb4c539b62 0x20f45a287909bf7)) (q (w 0x259479d80f30cb2 0x37fe0fe8ac49bfb 0x1e6a705c2f302c9 0x3aac4204e238312) (w 0x9453880469c4f 0x393641688b910e6 0x1422729c6411a05 0x17452e450987de)))) (q (q (q (w 0x2976494899107ba 0x343e4448d0f1165 0xc5c28a81631229 0x19e433986c70e2e) (w 0x47a18bc2f30cf6 0x1c69746739502 0x34be16387aa8cf7 0xadc65681f50c99)) (q (w 0x1fc61941f5856a 0x3b46f6407f83f6 0xeb41d8858a83f7 0x78c0ec8542875b) (w 0x1d0619687409bdb 0x18f61978a310c79 0x351e51886031a8d 0x398e21a84ab0909))) (q (q (w 0x139c1db8991023d 0x39fe559811e9ccb 0x10fc5428bad03a1 0x15b42aa8a011cfe) (w 0x39941978c4f068e 0x10b41174a8591be 0x217c291885c845f 0x34ce69988489ccb)) (q (w 0x18da73fc1fd1269 0x128c53f4e8b804a 0xff462544a39aae 0x30ce0128c329aaf) (w 0x97a749c0250e7d 0x80a74bcb9d13de 0x10fc5b74e998d32 0x3a760368a969d37))))))) (w 0x5c46a181e71b69 0x10242038a7083cf 0x1d4b 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,14362787926),(7,1558308699096408090),(8,657604719695413264),(10,16175014064),(11,3033037474736217297269997036726999103628779534),(18,129),(21,1040418382992457758),(24,118761685377159),(29,14362820694),(31,72845750544066088493457553),(33,16241868914),(35,1072094763337013064904109973518),(42,9187573052624592257192),(47,1058470171944542347),(48,616564870211051010642616639692),(50,114363102503047),(51,16616688715103144019930474951534026758),(52,916146356987535491015058538524),(53,5760867886269935744369492626636810),(57,74961887142624318423302241),(63,4722830397065933545483),(66,16241647730),(71,2080555022),(77,8523382168583599734931),(78,132505111339181),(79,7969682573058819367055),(81,127008760782983),(84,9596821526),(90,916177787583101432530488442964),(95,133605830647955),(99,136904903033059),(100,157232243359761),(101,8590426160),(103,1085482420772519966),(107,136905372663886),(126,824242854582894622),(131,72544035503384064085074017),(134,74962256293718162582790279),(143,133605294268622),(144,972895730502393991),(160,9187564045975429062872),(171,131952066560054),(172,981886983952629915),(173,136905372664015),(176,1085496716839944380),(177,47189622311702688831012891185532608538),(178,925756),(181,157232243359766),(182,157232243359758),(183,157232243326990),(184,1121528813870399654),(186,1085497268072358096),(187,1040449725315334286),(202,75264635318065312367788238),(203,80273610948643),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,911232676960712175905661231149),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,194621209362531),(227,10847144912192706764806),(232,100066833784966),(233,1035942277397414055),(235,282282671486287045049480110094),(237,7302553858654636807934968194465862),(240,1121528813870317781),(242,166037463367722),(243,9187564045975429071030),(245,4722852930459380867114),(250,117276946786431952537042978),(253,11437373171306787553299),(257,10994736881380184383498),(259,972895730301067431),(261,102266125508746),(262,1080987616298270775),(263,579418809022202038576040984712),(267,963873136809541655),(269,91282533294887394091450382),(270,1013428126947156118),(272,184176788381776),(276,129206643695786),(279,8892389113699075989684),(280,9187415407942648045712),(281,1121528813870096557),(296,960738189273935737059862134801),(298,465522895143708307142464802077541291606022),(304,16107577488),(305,1035928528602734689),(307,1121528812863414350),(311,104576031409769848825667615),(315,11289668611578937106450),(316,11289920813158069854226),(317,282270278373146871828672757766),(318,109415461452963107158966287),(319,11437499272096353927190),(320,114363102503110),(323,950361788171845811),(324,1089971177462849682),(325,1089973376486105234),(331,123159933690012),(332,576510782163099662),(335,1058466322915647630),(343,972895731106586825),(344,4722884455657577693222),(369,1121529913650462902),(379,960671695881713977011655163933),(388,75264635367604908268863694),(394,1085484072322023622),(395,5821368499124810925009277596966938),(403,2434136767347830231678982132613144),(409,131953610063897),(411,117578587792400663361871898),(413,12027664488512367419398),(414,12027736546106405347334),(415,12027736550504451858438),(420,118210990121095),(421,1747458235386396716),(427,9150666037730405777505),(428,1035947225669755014),(433,8892299034010014261387),(434,36271648864106049949761570),(436,932325396946477086),(437,1035927979517337616),(438,8560329705974331482318),(446,972895730300936330),(453,576522881690370096),(455,12175256455500821782538),(456,12175328513094859710474),(457,12175328519691929477130),(461,1085496717511073962),(467,8634062630277010899082),(470,1630361895557537869),(473,614091105900292572028834799814),(474,113813212414094),(484,1504246261309063238),(485,1504246261309063182),(486,1504246261309030414),(487,1504245711217672206),(488,10552357352159087607822),(500,123314603015258981840576578),(505,117269494288329120636485649),(507,119310971953294),(509,8966131047950527881366),(511,75264155635160452833616006),(518,72846451650959024357851345),(519,1360130521396756497),(523,1008921229322158224),(526,1103514415360909520),(527,75264524637605818181296335),(528,131952066560025),(531,2028466291749516060052333485178886),(534,1085496717980950733),(535,70374851756058),(536,12470512453668838203410),(539,118211795427475),(547,1121528812326690989),(549,8929210537655118545042),(553,112443752355270242096021554),(555,1089994815150374928),(559,7969952822571901829256),(561,9187564043225508741272),(562,8671010166567827783815),(568,1540279456911474758),(569,1540279456911474710),(570,1540279456911376406),(571,1540278906820018198),(588,74961296707196870690332687),(593,8120967193),(594,129206173704365),(598,15101272279),(604,136905372803291),(605,136903761952921),(612,74961665925842512922214550),(615,190221619183690),(616,409872648148041742),(617,190221619118106),(618,1558295504352788506),(622,15101288648),(623,123709756743895),(631,15101132957),(633,132504909906065),(638,2454456318477612327340725481234461),(639,12322888965331752706065),(640,510075427069897516046136631318),(641,4722803376016045850646),(642,2271899778879121177442568313651206),(643,7017998479299016757760075512365062),(644,13577380161132188786705),(645,1288077327485624345),(646,1012721393541574235948121702410),(647,136354542829727),(649,9150670557278186832060),(650,193522637217872),(651,1585337444088873040),(652,1117024664621293736),(653,1090003616210059433),(655,136904298864847),(658,194620672491619),(659,194621209395299),(660,1288077325875011610),(662,15705358563),(663,16242229475),(664,16242262243),(678,75264229494199290384801945),(679,124807925784691),(688,2454431560583041301546289728946210),(690,104580717400720310446309402),(691,136123914096138964260731154650329780404230),(692,13282196226605859799080),(695,1085497268072366249),(700,9150287688078612226075),(701,75264598406567164418269336),(704,9150670557827942711496),(714,1117015867252736089),(719,129207784546474),(724,269902968788123804504984715298),(725,1639371844329504812),(733,1121528812594897041),(734,1121528264315601077),(741,190229135450194),(742,7674777888649905578151),(746,8892393620597304860721),(749,8486484177386846404808),(753,8670956116774760267930),(766,1116992773750456350),(767,1085497268072161446),(776,74962330121231250302075052),(780,4722911480552937357360),(781,1693423836756484184),(792,1932092074401251350),(794,123155503644727),(795,3539072),(796,544997684231667760),(798,9187564032779678744752),(799,4169450602746509213713),(800,21475762236),(801,576493739732844561),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,14647012050793696149510),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,3449143),(811,3481969),(812,3514655),(813,3547451),(814,3383424),(815,3318025),(817,3186959),(819,3481873),(820,8523382166934332252302),(821,12212194965348715659298),(823,8966104026351018393747),(825,1094492920777097370),(826,3514653),(827,2951834876848101343246),(828,3383583),(829,8966153565948462940307),(830,9187564036628304756881),(832,1085497268071800977),(833,3547423),(834,111230178262397112317435952),(835,14647165183078376472610),(836,14794739135668052885538),(837,549957784193497929607120731413282958934050),(838,3187015),(839,819742553087410230),(840,50180425894264476946820392258879422498),(842,3186987),(845,1585329197751664657),(846,4722636731286102032410),(848,2482304),(850,38689795660247136882442254),(851,282280554095039643588122443794),(854,15200662114420499546160),(855,1292563332980850710),(856,3547447),(857,297135834566464203038352752664),(859,3383611),(860,576493741612089370),(861,136351656935452),(862,65289927304997659861041304),(863,2596396046595079620666413895901213),(864,247606446115881701997610811420),(866,80273610948675),(868,4722884455657577725994),(870,3547457),(871,3252597),(872,1427393350175690777636576004053539818154704914),(873,14647165200672710262850),(874,3318087),(875,14942313105852063088706),(876,15052993570294320398402),(877,3318091),(879,80273610948709),(880,174243681666147888533820903186818736341026),(881,711649014735487006),(882,3187019),(884,1035908187906162790),(885,70370824732686),(886,2596448044912875701541385454092302),(887,3481935),(888,3514703),(890,972895731106177177),(892,12507189738243388162054),(893,133605830877365),(894,4219253764885110406635521900691482),(895,3449175),(896,70374046031898),(897,3514711),(898,576524531696025650),(899,132505379938449),(900,4722803375469175758865),(901,8043600154838469697559),(904,3514715),(905,199018785882147),(906,1089951383434608754),(908,542278793643060787966204633110),(910,216193674915266574),(911,1080944184179867760),(913,1116972981198831736),(916,29922832695026112912244742),(917,491568),(918,3449191),(919,3481959),(925,576514083919577105),(926,2973999),(927,2744448),(928,9187564045424532250829),(929,1085497266461343889),(934,1053922586415644778),(936,576522881690361873),(937,1089990971020664967),(938,1089987120515678387),(940,1589833896957722674),(941,3416435),(942,123314123386405015691821122),(943,70730683856647637419286732),(944,4169401058206027399182),(945,4722762847470307696671),(949,74962256262186366174625850),(951,4464634540575601393744),(952,7969961830324536705174),(953,75264524583556574600618160),(954,14161633480),(955,100949254004974105169363023),(956,73450766905738507796660374),(957,1035947773277192231),(958,3408000),(959,3440768),(960,3473536),(961,98968060395688),(962,7302553858654636807933865796984872),(967,576519582283087951),(972,576510784042254365),(984,684627416971264024),(989,70376327970833),(1004,3959816221),(1014,9003105606939157643476),(1029,819735405792378934),(1031,837749804301860922),(1032,9150670554527931408584),(1034,7464520993120554812133553014702110),(1035,4722830402015615115286),(1036,8855473046524315656291),(1038,981864992377716826),(1040,98416425255046),(1041,1085494517682217105),(1043,1414162721943052317),(1045,8486488679886492393677),(1047,136905506963666),(1049,10551947485560401289245),(1051,16309305557),(1055,136904701649097),(1066,8265105217604838694970),(1093,1080967826968477808),(1094,8855405529915917942896),(1096,416),(1097,576519582752784426),(1100,104580127014837963555684380),(1128,73148646000651468225773606),(1129,1094495120471548102),(1130,594278924532700649603031285774),(1131,1639370194860736556),(1132,12322934001327489499206),(1133,196819561537603),(1134,196819561537571),(1135,1777873),(1136,113813010628689),(1137,1067469673812541582),(1138,133605831123122),(1139,4722632221638019751950),(1140,1040449725315760270),(1141,9150621011627119288416),(1142,133605092925618),(1143,189172077151043598),(1144,1121524965713928361),(1145,9150666047626010296409),(1146,1288079525166702614),(1147,708176663915671796788658708502),(1148,770202407363797126),(1149,1058459725644046478),(1150,2941215),(1151,8264979067335235330075),(1152,1094503917638443206),(1153,119311441690777),(1154,1010270902122921203043815292947),(1155,1585320401054597151),(1156,13872496542763753201752),(1157,2892063),(1158,70374046031894),(1159,8855364983771751915550),(1160,1080950232500273168),(1161,53332220018736),(1162,193522637217880),(1163,38689205292379182997913622),(1164,1288061931101593622),(1165,70375254458448),(1166,117570471157442691138142214),(1167,8855148803293056737310),(1168,16712098008),(1169,539769061058762446553242501160),(1170,134704335896755),(1171,74962330121229603585056975),(1172,972895730972352647),(1173,119311240405195),(1174,977397681265098894),(1175,986403230782185611),(1176,116562259992721),(1177,954876934080757899),(1178,1360143716006101034),(1179,71635164175162867347488782),(1180,2482463),(1181,1080949679992578107),(1182,114363101986887),(1183,4280162592939940921418),(1184,16644841631),(1185,136904835916001),(1186,1288079525166702606),(1187,986402131404865678),(1188,1360145915297792014),(1189,74961665921321318558793817),(1190,2914918868503522131982),(1191,576493191252230170),(1192,1094477525801844870),(1193,8043712770668483002454),(1194,9150675064176684843194),(1195,1085496717980704954),(1196,216195873938554894),(1197,1121529909959033000),(1198,16375980203),(1199,247611886577249404253492232223),(1200,132506923630800),(1201,8855419042361449373723),(1202,70370824765462),(1203,4722884429266077171738),(1204,1040450275608436886),(1205,136904768675993),(1206,136905506832562),(1207,132506923581642),(1208,576524531696156754),(1209,1121530463808848073),(1210,824242854582894678),(1211,3514721),(1212,797190466264588317),(1213,1010267275345448851108805279782),(1214,8892168412026620747834),(1215,1085494517749383337),(1216,8892389113699881304268),(1217,14315218391732058390562),(1218,3357640720776872411162),(1219,3416379),(1220,9187577554025263595719),(1221,1121528814138654798),(1222,1008886590141939808),(1223,199027308986435),(1224,1040449725382910154),(1225,123709756678351),(1226,1843400),(1227,3481903),(1228,127008694198471),(1229,73148683042801838890008711),(1230,1292581477406097430),(1231,3579060201952221806617),(1232,38689205305889981880049678),(1233,65289927034731647728173070),(1234,576517380843634702),(1235,3547439),(1236,8597218685024632193230),(1237,8929309617946767589490),(1238,986406530122899655),(1239,9150593984536427307062),(1240,38689205292383034577305622),(1241,136905573982361),(1242,136354475016247),(1243,136354475720800),(1244,14315123807345938333762),(1245,8966135548799832473746),(1246,827014676003959742973000204302),(1247,10552519497145680912398),(1248,75264229273503114548084790),(1249,16616688715104353277841031299877453839),(1250,132506722181320),(1251,136905506963634),(1252,1094504467595583658),(1253,3383631),(1254,3221569574),(1255,3416411),(1256,599233709661082659456545456166),(1257,576510782163099670),(1258,136905372737752),(1259,968388282987126926),(1260,136905506783385),(1261,136905507012824),(1262,355825057190371350),(1263,4722776342875020189721),(1264,122105197404644304371384354),(1265,16174915760),(1266,1777761),(1267,7674777888648294695046),(1268,120410416431246),(1269,8486484121853924925523),(1270,1035930179346415677),(1271,132506923434153),(1272,13208413754460270542886),(1273,1040450825364299978),(1274,576510784042164238),(1275,8634058125027579117706),(1276,8633787858466026315806),(1277,1035951071812124711),(1278,8634112177563386011744),(1279,129207314800782),(1280,132505111175335),(1281,1639371844329496620),(1282,8486340030308973068315),(1283,8966158069548157690003),(1284,72543814295617704243101838),(1285,129206173802669),(1286,1040445877024571527),(1287,3449203),(1288,113812742193233),(1289,14942159955973921456143),(1290,132506252378321),(1291,1058466322848489614),(1292,264949393987766173110248816646),(1293,1360145915297710094),(1294,136355146186807),(1295,936862532081139847),(1296,8634058074443668545626),(1297,1630433364417462346),(1298,188030850195478),(1299,16644243511),(1300,1116994970223206443),(1301,1049465171377447046),(1302,123155973406774),(1303,123159999938588),(1304,132505379938511),(1305,1612345298024710199),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,7933045819780329840787),(1310,132506923376816),(1311,13577348635934461796369),(1312,72846488553444473883279498),(1313,132506923581610),(1314,8486470663288824971398),(1315,123709488226454),(1316,1094498968963571890),(1317,13651108582383788974135),(1318,1794248),(1319,1094498968963571893),(1320,1121528813870252205),(1321,3481963),(1322,11585073225236054728730),(1323,3416427),(1324,1085481323139809415),(1325,1121528814205796553),(1326,8523368657784785199302),(1327,136905573957836),(1328,576519580202524722),(1329,1085497268072218825),(1330,73450582456316567458594962),(1331,128107534688406),(1332,569508639837213501854170169392),(1333,113260302041103),(1334,1612416766616289350),(1335,1058466323049865370),(1336,16107307057),(1337,1085496718316085297),(1338,1040445326866129038),(1339,8560329700476840362167),(1340,136904768585927),(1341,1013428127551529110),(1342,1504245711217672223),(1343,23623114840),(1344,1094495120404332698),(1345,114363102093451),(1346,8966203114341195768020),(1347,216193674915266577),(1348,118211594559638),(1349,1085485721589465289),(1350,118211594494102),(1351,126458267345102),(1352,968389382498336903),(1353,118211594518678),(1354,136904298930380),(1355,3210102802481504575502),(1356,136905573966035),(1357,136904768684149),(1358,16711876713),(1359,75263639076759851607670918),(1360,123709286916303),(1361,233649442471950),(1362,428),(1363,66526963761232),(1364,1053941280395296874),(1365,936862535235256395),(1366,70371965747238),(1367,8855446079355061403737),(1368,1094495120471548054),(1369,70730683825120790760251596),(1370,133605831172309),(1371,1058466322915647686),(1372,4722803382067118170143),(1373,819734300642762767),(1374,120410617782426),(1375,1288077324264357913),(1376,576514084724908058),(1377,12987588814959610028086),(1378,576493741612023834),(1379,53330273763357),(1380,74962256289190918019350625),(1381,1058470170803470504),(1382,127007620407462),(1383,1099011915513651410),(1384,7505387856700126030729720984199195),(1385,1121528813870252208),(1386,12765628834200219279389),(1387,3948044634570608992298),(1388,62128917241881),(1389,1040449725517127830),(1390,7674777888648898789520),(1391,4722884429816101527578),(1392,129207784661197),(1393,129207784562893),(1394,86446830160559466014179434),(1395,48384350666774),(1396,1085494518957400233),(1397,1585333595798102089),(1398,86446239810705911780081742),(1399,576510784042164246),(1400,972895731106373811),(1401,1080990366620844071),(1402,131951060058172),(1403,1288077325875011598),(1404,10552519497144875606038),(1405,8301746486032659988614),(1406,1094495120471548039),(1407,114363102478471),(1408,1085491219147604103),(1409,8486475169637500305608),(1410,193521630584911),(1411,8486466158589753508040),(1412,1657386792527863887),(1413,136905574064343),(1414,436899196936085535),(1415,8634058125577939419334),(1416,1121529362753675410),(1417,13208413754460270772294),(1418,136904701575337),(1419,1121523315976364201),(1420,1121529913046130869),(1421,62128917250127),(1422,131955220398129),(1423,1040455772629557383),(1424,1035914782559559695),(1425,1794261),(1426,129758143275051),(1427,11585037213481465954335),(1428,8671005660219488985293),(1429,9187559539076192723097),(1430,1121529911972389045),(1431,1558295503815794719),(1432,9150670554527864299720),(1433,136351924568119),(1434,136905573965977),(1435,1058466323049701515),(1436,1080987069696835665),(1437,62266542610603334072262678),(1438,1657395039200706640),(1439,100949475365906288218857546),(1440,1040450275608510671),(1441,1121528814205984976),(1442,1288072926217846801),(1443,8929206034605582499975),(1444,1012661248707141040212998701062),(1445,1585329197751664719),(1446,9187573055923462799573),(1447,194073399123990),(1448,1040455772025569414),(1449,9187573055923462799541),(1450,837767398367150230),(1451,136351925583930),(1452,10552519508142810456086),(1453,4746638510286148668743993016926222),(1454,9187573055923462873301),(1455,1121528813870252237),(1456,12618090910408166268998),(1457,102264782405687),(1458,8855274888140710928435),(1459,12322933991431280402446),(1460,109412029908202684592807978),(1461,1288079526509109279),(1462,1121529914053157045),(1463,118211594018951),(1464,114363101405199),(1465,2068998919981883390543564107759622),(1466,4169432588351825379376),(1467,136904768757913),(1468,837768498012176429),(1469,136354139668508),(1470,1585337445699559511),(1471,901329760518984575619112189995),(1472,1638557),(1473,33853944681719847509622818),(1474,157235464626198),(1475,576519582283063322),(1476,8929206035155875692742),(1477,1085494518957547718),(1478,1085494518957662409),(1479,1666456664482406450),(1480,9187446939189165613191),(1481,1121523315976626377),(1482,8120967248),(1483,132506990485703),(1484,132506990485680),(1485,102266796187706),(1486,132506923434160),(1487,1094504467595583690),(1488,133605831139541),(1489,133605830860978),(1490,168229171781655),(1491,9187568539678377894089),(1492,13318999609771288756258),(1493,1121528812796502220),(1494,8892371093253520957623),(1495,8707921659766699933834),(1496,8966176086146227085451),(1497,127008761258150),(1498,1085481323139833991),(1499,1058472916629209118),(1500,1062978719844090062),(1501,8966180598543021719758),(1502,1040450275608019079),(1503,1085496717242679497),(1504,4722776353871411855374),(1505,132506923507913),(1506,133605830910133),(1507,963870386419859479),(1508,73450324165839400142561414),(1509,936862535235387531),(1510,8929264583050610270409),(1511,118761684885527),(1512,1666466566462398514),(1513,73148904475794366233428169),(1514,14698479773),(1515,16712007797),(1516,136905372664009),(1517,13651113095329265180691),(1518,1044962122311057576),(1519,16712106073),(1520,12618090908207934595091),(1521,1085496717980852429),(1522,1414189110893436978),(1523,136903762043084),(1524,1121523315976560841),(1525,1080992565912018987),(1526,316941969755201819254670442521),(1527,136354542641207),(1528,136905372786904),(1529,100616455241779),(1530,16712007861),(1531,1085496716772851885),(1532,16644489368),(1533,136905372663977),(1534,1085496717980942542),(1535,226506979418189),(1536,1639370192847331371),(1537,21475328048),(1538,136905506881717),(1539,1094498968963309715),(1540,8892393620597372199057),(1541,708163969013848120577982390350),(1542,968387732626915470),(1543,136903896277207),(1544,134156593365165),(1545,13097638680886774136866),(1546,1044962122311327951),(1547,8486479672687237652682),(1548,1058462474557808840),(1549,1058470170803519626),(1550,270242368001851406),(1551,16711876821),(1552,136903694844104),(1553,136905641001160),(1554,127008291545287),(1555,136904835915995),(1556,124807254859944),(1557,136905506791612),(1558,8929206035155875651785),(1559,114363102224523),(1560,1058470171206344843),(1561,56628540162062),(1562,1612345298226266150),(1563,1013409982387240976),(1564,6368958896100940945218756199923752),(1565,13208332681419566997559),(1566,14564286664),(1567,157232243326993),(1568,1058460275534053515),(1569,1094493471136735379),(1570,1121529913046376658),(1571,1094495119531794579),(1572,9187564043225576104141),(1573,1058460275534569670),(1574,75264155635160452967776390),(1575,132506923507916),(1576,1117015867454570701),(1577,8043618172539943247899),(1578,1338782651207984607975840436797446),(1579,28723388447),(1580,9187564043226314367183),(1581,1044962121035997319),(1582,1089990971155439762),(1583,12765664862997775466522),(1584,1044962120431968425),(1585,9150666051479267909830),(1586,1414162721406165018),(1587,968390482009923719),(1588,86446461225688986939031611),(1589,136905574113449),(1590,2040021),(1591,13023977838920633810992),(1592,1116979029519302672),(1593,936862535436583047),(1594,12618090910408166268950),(1595,12322934001327489499150),(1596,8966090515553747280019),(1597,11142306355111057031182),(1598,8966104026902922125513),(1599,16711950553),(1600,1085487371528036553),(1601,8523413693781327339702),(1602,16711876789),(1603,16376242364),(1604,70730204155692638200627259),(1605,136905574121681),(1606,15101206735),(1607,132505849700559),(1608,287),(1609,123314123386405014953541657),(1610,116009685147786),(1611,972895730905047175),(1612,2150183023526277184971203076702218),(1613,819742553892372496),(1614,936862535235281035),(1615,1089955232194904092),(1616,1094503917571096749),(1617,136354542829713),(1618,968387729405624455),(1619,73145657443456244431183899),(1620,8043600130098720235574),(1621,123615100291544634567647238),(1622,1747451634491203618),(1623,122407096840658888262115334),(1624,1819509228529131554),(1625,819754099772031030),(1626,136351925338170),(1627,133605831155925),(1628,1094503917571219669),(1629,981904030141407378),(1630,8043708259925788049435),(1631,8670924592677014536362),(1632,262466865186225991416331493382),(1633,12617969311018801094687),(1634,7637771781922016583734),(1635,7600896314770914394139),(1636,601707171482019217629267410998),(1637,1094498968694907027),(1638,62871780391747587306209334),(1639,1288079523287638030),(1640,70375254384657),(1641,1040451924674601159),(1642,1008925627972501600),(1643,51509897194785923004818461721001803782),(1644,1843405),(1645,8892339564757392293904),(1646,1008921229388415025),(1647,8265109719557682159760),(1648,8855274911783164182555),(1649,1085496717980688557),(1650,8523413693780588937350),(1651,968388282986668167),(1652,4722911480552937357329),(1653,1040450824424702118),(1654,986406529988247702),(1655,1085481323207401670),(1656,1040455773166624934),(1657,1040449725651321031),(1658,8523413693780991590534),(1659,1058470171944542378),(1660,255045873673483131460744527882),(1661,9003020034147788226716),(1662,9187568547373012902034),(1663,1080966174814453809),(1664,136355548889143),(1665,136355549462640),(1666,837768498281513018),(1667,132505849536688),(1668,616566986015657720641381187614),(1669,11031603344631304355874),(1670,136355885498548),(1671,9150666047629634240600),(1672,226507986051152),(1673,1117025764334076084),(1674,1094503917571063974),(1675,38689205292379182997913614),(1676,1094503917638443174),(1677,1117025764266959021),(1678,119861130453138),(1679,129207784399021),(1680,1008919576832638991),(1681,1080977170870697999),(1682,9150566928848098377817),(1683,1504246261309030431),(1684,132506923630768),(1685,12322906976431257542726),(1686,9150670554527931367533),(1687,85772108505116),(1688,136905507045564),(1689,8634112154473641828406),(1690,1585337444088799309),(1691,1121529913986039975),(1692,13577348635934797389872),(1693,1657391190910009447),(1694,1085494518957547689),(1695,134705611301043),(1696,12064621012759039246370),(1697,1121528814205984944),(1698,136905036882101),(1699,1121529914052976847),(1700,1288061931101593614),(1701,794712),(1702,1121528812863619241),(1703,1121528809910419486),(1704,134156593750204),(1705,62129655521359),(1706,123155906232350),(1707,1085496716705767622),(1708,64987511238522682488291475),(1709,9187460452737296728210),(1710,1630362445917470779),(1711,1094503917571219657),(1712,492747478663925329136632426847865212829730),(1713,12281397278),(1714,8855364996965891448886),(1715,927841589400092687),(1716,128654740119690),(1717,1121528814205788361),(1718,9187568546825404866761),(1719,13208386729564038815782),(1720,1058466322848104590),(1721,13208337187767973437495),(1722,981899631557959818),(1723,599232500292500697545736077446),(1724,74962256293718157952106630),(1725,1062978719843827884),(1726,1288108114348269599),(1727,36271648864101102147436578),(1728,1099011914439549075),(1729,1116991675178483832),(1730,8671005660219421343883),(1731,986402128183541899),(1732,846824135148410040490903928854),(1733,13355924648408021327914),(1734,13651113095330339184727),(1735,1117025764669620397),(1736,124806650757288),(1737,98967590600871),(1738,104579758174523281084211231),(1739,1099011914909573335),(1740,123615100178952994481725446),(1741,1012654900665982928595003260938),(1742,16711819465),(1743,968374535332282392),(1744,1080950781651591198),(1745,120410617364555),(1746,8486484144393913065499),(1747,12618036865563303231567),(1748,119856431841329),(1749,39050453906558710195401593845032624264),(1750,1035941176207327271),(1751,1085497265991680176),(1752,981870484633411611),(1753,1012654900665982928595003195398),(1754,9187564043226314096808),(1755,16712098024),(1756,8486484121854260568154),(1757,8265123242997524987979),(1758,963853886832238615),(1759,1053944579600334891),(1760,963857191877664907),(1761,1008905284121591904),(1762,8855473096552094556231),(1763,711654509138894875),(1764,8486322015906839584791),(1765,7896044219949998620695),(1766,963870386016215063),(1767,3357573160184251146254),(1768,1035926881885814886),(1769,166029477363753),(1770,73450324053236762993762393),(1771,1117019163639873575),(1772,69823436044573509705842871),(1773,481935191867383825),(1774,1085495067438088337),(1775,1094495120403939478),(1776,1094495120404390089),(1777,12322888959833657655327),(1778,411077715929231053555777610326019267510278),(1779,6125540270295956658547411164413986),(1780,14647165183078376423449),(1781,8855274878243026100282),(1782,196819494387753),(1783,136350046289950),(1784,222109200908327),(1785,136355146809450),(1786,1008919572671356943),(1787,355810761391726614),(1788,66526963753040),(1789,927827290380279867),(1790,62266394973584953698410522),(1791,576519580202524698),(1792,777460802746692386378156949544),(1793,576519580135342106),(1794,1058466323519627465),(1795,122407096840658888262115343),(1796,1058466323519627468),(1797,7583784989),(1798,91284894117785883143143462),(1799,16712081633),(1800,114363102445583),(1801,1121530462667980952),(1802,1058466322915647503),(1803,1040445877024596103),(1804,1914089222441812010),(1805,113813010571345),(1806,74055635715979087561023695),(1807,1058466322915647623),(1808,1085487920612253835),(1809,1013429773462618128),(1810,117570471193471488694116358),(1811,8043618185727237677083),(1812,136905574064281),(1813,129206509478058),(1814,1085496716705767594),(1815,1657386792259280913),(1816,8966135553199758000274),(1817,1121528812259319953),(1818,117570471175457090184601610),(1819,50180811265012609464716475012393287714),(1820,1085496718316142761),(1821,136904835915933),(1822,247607957051781775102520213519),(1823,9187564043226247192749),(1824,8966158070098450620623),(1825,576523980329639962),(1826,1085462078800461854),(1827,129758144315435),(1828,9150638968851158327395),(1829,1292583126337929242),(1830,15975961310915394265102),(1831,891425031574052344718489354278),(1832,72846304000435343800713398),(1833,1441288236308021308),(1834,767614100285683726121861111835),(1835,16616688732437931716369072554770653190),(1836,8634116677871190278351),(1837,1121531013564604623),(1838,503637843795665278203456558679590902759458),(1839,61479228978963046655695382347459690530),(1840,1121529913650503862),(1841,1094492921246458006),(1842,8634112156672665083962),(1843,119858982232154),(1844,1058470171474780360),(1845,1080987615895617552),(1846,8560329705972183736487),(1847,299614436646806670544692674594),(1848,16712097949),(1849,1085494517279621265),(1850,1085466478256726161),(1851,92487031332919954129707026),(1852,1094503917570941109),(1853,100617260548135),(1854,900823841806647468),(1855,11142315362309506523184),(1856,1085497268072161425),(1857,136351656837136),(1858,11807033199946923769916),(1859,120410953367702),(1860,8855419025868774957083),(1861,432),(1862,123616354679154344234074141),(1863,136350045495326),(1864,136351656951838),(1865,335),(1866,119860593516682),(1867,1085496716772606096),(1868,14905446625006609326090),(1869,1094495120403849351),(1870,5276160663333187805215),(1871,11142108172536653242382),(1872,203417369329699),(1873,8043744286519219970071),(1874,123709085573169),(1875,12027736552154121953286),(1878,100065222246449),(1879,1117021362931564587),(1880,118477903405421912725274630),(1881,1121529913650028701),(1883,13208332681419566997542),(1886,136353267761230),(1887,1116992775227015336),(1888,103915124400186),(1890,1080962878159519856),(1891,111829881506892948957519927),(1893,122407096840672632358789126),(1894,12765628834200420605963),(1895,98967926169768),(1897,13208386729564038815799),(1899,9150666047630171045977),(1900,1080992565912535083),(1901,927843788423381007),(1903,1085496712611577990),(1906,9150422813660022513722),(1907,9150593984536695742522),(1910,8670987648569691291786),(1912,1085496717980680364),(1913,8671005666816961405067),(1914,981871590654828571),(1916,9150593986187239162008),(1917,1022435325195247754),(1918,1040450275608486038),(1919,1058470170803527819),(1921,8523373161384681005198),(1922,1103514962096447634),(1923,70125667485965818562920584),(1924,596757829619378413292138127536),(1925,977397681265098767),(1927,74961481197161656525832312),(1929,73450766923757856256327884),(1932,119856968966234),(1933,8855401009271242760281),(1934,8855328947281171587153),(1935,7896044216647773003834),(1936,8966104026349407748235),(1938,136354073067610),(1939,282282671486287056044932120607),(1941,166033839439910),(1942,8855364984325265956945),(1944,1058460275534078091),(1945,9150670554528199868616),(1947,111230030769542853118722102),(1948,75264524642109967430238414),(1949,3506304),(1951,282280554095039643588122443799),(1953,8590729304),(1956,132506923409581),(1958,927827844632526872),(1959,8590729296),(1961,8855419053355559501905),(1962,86446461225662594499076155),(1967,136354072821850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x384a511c3831445 0x18044ec8921152a 0x166449b85a09d53 0x32e46af832e8b33) (w 0x3aae0b08960926f 0x261220bcde1082d 0x4f426a49858712 0xe3a75cc4251d6b)) (q (w 0x14dc1d782230cd6 0x3aee03a80468cd7 0x3b0e43a88050f4e 0x3aea5a4c07b1691) (w 0x2afc3e44ebb8496 0x83a764c805112e 0x3634447420f9ad2 0x14e4299889d1176))) (q (q (w 0x35a62498470911f 0x36363d280751005 0xa8414e8c870975 0x237c0324c87990a) (w 0x321c14589d91242 0xe5c60d428b800e 0x3b4675d8636990f 0xaca032c3bb00c9)) (q (w 0xa2e080830b0516 0x36743118469065d 0xed425d84698246 0x73c017810103a6) (w 0xa2c01480370392 0x3b567128abe8517 0xcc423a80e51ac5 0x1e4c0468edd87ba)))) (q (q (q (w 0x3c7c48d869b07c2 0x9443087b510b2 0x25dc381828b0076 0x1f1a34dc30b154a) (w 0x3b864018963157e 0x193476a830f0ff5 0xafc161816505e2 0x22a440f87bf115e)) (q (w 0x11a76ac01310da 0x1eb436c89651692 0x2ffc3e087af0f6e 0x12342488aaf092a) (w 0x1d725a4c65d0c6e 0x1ebc3db87ad1956 0x12545a48bff0f82 0xc4c7a1865d155e))) (q (q (w 0xc2c01d8013004a 0x2afa5a4c30f0516 0x92412382bf1cae 0x21cc45c882d1006) (w 0x3b8e0b280cb0f8e 0x1a6c76a830f1692 0x1964145803b0026 0x1a6e1858025154a)) (q (w 0x3b725a4c56b18b5 0x246c62b83e10e06 0x1fc40b7806d004a 0x1ed442c8f1f1b96) (w 0x3b56145830b0076 0x200c4578bed0f8d 0x194271832e97db 0x2d1a76ecc5b0ae2))))) (q (q (q (q (w 0x73c0028efb0ef2 0x2341ef4779963e 0xcb41d48b0f0832 0xd44002828b098e) (w 0x3b743bc8c5b0ae2 0x19454a44199692 0xd440e78d150832 0x2abc4b18bec80cb)) (q (w 0x19449044199006 0x2fb6301862280cb 0x363447384f70fc9 0x29c41c588611006) (w 0x942048aa10ab2 0x2d24185830f18b6 0x106401d48e787c2 0x1064126838a8833))) (q (q (w 0xf84473828b0833 0xc3c62d8559004a 0x2d2476e87790616 0x114c06d8bf291cf) (w 0x2fce3098ec902d6 0x2fce5f98b811b61 0x2fcc3d687eb1bd1 0xec446b87470d9e)) (q (w 0x3b542e2888f05e2 0xa5432c874f0eb6 0x594552865d0efa 0x16142908571049a) (w 0xa2c20c8b1f0a62 0xc2c0e78065061e 0x316c2ac8edd0ef2 0x267220cc0251692)))) (q (q (q (w 0x1f1c770842501ca 0x2abc46688a31006 0x194187828b0832 0x3b743bc830b0076) (w 0x38a40c644199692 0x385c19784ef08ce 0xc3c47384191896 0x2c7c2b880650a62)) (q (w 0x11a2032c35118b6 0xdc01481d3076a 0x194159802f0392 0x3c12014c4c10202) (w 0xa469f8925105e 0xa603280071c52 0x1964629818915f1 0xde0128aa512ca))) (q (q (w 0x2c040ad84bd1879 0xe0c27a8898831b 0x3b8c28f82f315fe 0x2a9432c8711031a) (w 0xa401d80250026 0x372c01b87f0831b 0x325a014c029031a 0xc3c0144037895e)) (q (w 0x9643ec4029806e 0xc2c2708028806f 0xacc2bd8cfc8053 0x8c456e802d04be) (w 0xd142ba8a59176a 0xc2c003832f0c7a 0x14b441580290516 0x2c8c0328aff073a)))))) (q (q (q (q (q (w 0x7260168a1e831b 0x1820c6c30f0319 0x3204263832d1316 0xa2c0c683c102b6) (w 0x64a030c02900ca 0x329467384b70126 0xa40308c970222 0xf04245826680c3)) (q (w 0x1f645c087dc80cb 0x246c201885919ba 0x1841f0830b00ca 0x1dd2030c029004a) (w 0x325c0888a910966 0xa434d83e115fe 0x122c012891b00c2 0x184014869b192e))) (q (q (w 0x6360888ca480cb 0x18450441d3811a 0x74c0148c97069e 0x24c76887fa8463) (w 0x940e9879d0462 0x19440f88a910da 0x184014869b0052 0x18651883b28053)) (q (w 0x2a42032c24d16e9 0x30bc2ce41d38222 0x2e453742318742 0xdd46ec428b817a) (w 0xd344c880590bc6 0x2a9a1bac39d11d2 0x3a7220cc24d0c32 0x7bc2c144698662)))) (q (q (q (w 0x62c3c441ef86fe 0x232c757898486ff 0x36440b844bd90ca 0x173c2e641719b26) (w 0x13be1a68c1519e2 0x30f228fc3b5065d 0xf5c52e8e591abe 0x39022e6c11f069a)) (q (w 0x47c2e68a3111be 0x186625b86f48b9b 0x38b41cb8bf70415 0x10d4581420b87fa) (w 0x2c0a31ec32b0952 0x272c1e442af855e 0x42456d469b8e2e 0x24c04881a70886))) (q (q (w 0xd3428f40939e06 0x1b3e4c484808a3f 0x21f237ac711099d 0x14523bcc8ad170e) (w 0x1c4712482b98de 0x395a038c16f02d6 0x17c77648e7857e 0x1bac529827c924b)) (q (w 0x214402427d8f02 0x2016185884c810b 0x10e426830b0085 0x1f2602182b90f91) (w 0x25dc69a8c931e85 0x92c22b49859e76 0x60476144578f92 0x9445d88310316))))) (q (q (q (q (w 0x9431b84570f92 0xe601c809888af 0x191204cc1850f91 0xadc3268337024e) (w 0x26265918930866f 0x1f9c17d83371009 0x3cec32c87c9030a 0x20403d8165052a)) (q (w 0x93443a8637008e 0xcde01288bb1062 0x38944b2891d1c05 0x232446881d90c9a) (w 0x218c1788989053e 0x1b40b28295066e 0x21c443808100f6 0x93443a8637008e))) (q (q (w 0xa7e01288bb1062 0x3cec3888d9510c5 0x11c043888700da 0x20c412688750c6e) (w 0x383219bc0251176 0x201634c81ab03b2 0x13564b280af09a9 0xe0c4028caf0c9e)) (q (w 0x3cec388858507b6 0x2b22402c781132e 0x225c5a381771656 0x36c07480eb109a) (w 0x22c4012813712ca 0x213645287c908ae 0x8f42e2858709a5 0xbf40ec81e3025a)))) (q (q (q (w 0x1c4440288c90356 0x1e044cb86571e76 0x1ec0368165052a 0x11c04388870102) (w 0x20c412688750c6e 0xb2c36180251176 0xbec64f42fd866e 0x229417e81650f92)) (q (w 0x221c14f884d1426 0x11c2df806d010e 0x22ec12688750c6e 0x26e217ec831004a) (w 0xe2c48d844f06ce 0x191417e83e11262 0x204443829f109a 0x11c036808700f6))) (q (q (w 0x93432e863717fe 0x22ec43a88310b7e 0xa7e22b88b1004a 0x3cec388813709a9) (w 0x1c5421b832e85fb 0x25dc48a88b0866f 0x10de22b80251e76 0x1f241a78341066d)) (q (w 0x225c24989aa866f 0x22c47108395066e 0x102c22b83dd07b6 0x329c26943378916) (w 0xe0c21b8337114a 0x3cec38887c907b6 0xa7c466840b004a 0x1f246678c9e866f))))))) (q (q (q (q (q (q (w 0xcdc0368f3b0cb2 0x363c75f4437804a 0xfc1858d0701ae 0x136c55e83d5065e) (w 0x27c06a80b701a6 0x6143f38d4910c6 0xf043e48437114a 0x23438a829f119a)) (q (w 0x21d402382450116 0x36c45d88310c6e 0x1b40b681250dd6 0x9479d8659066e) (w 0x22c42458914807f 0x25dc01f8457004a 0x1aa01fc0251e76 0x32c433080cd05f2))) (q (q (w 0x366432786450db2 0xf2c1ae802107c6 0x2ac123808714fa 0x16242a3406b8252) (w 0x70c021409f8486 0x39cc46488c3013e 0x3d3c1e18a4d147a 0x1f9c09688a500d6)) (q (w 0x11c0b682450132 0xfc4438087121a 0x1964378872d132e 0x1dfc3c086370cea) (w 0x22ec43a88311e76 0x25c22b88b1004a 0xf2a01fc29f119a 0x10e26d83830442)))) (q (q (q (w 0x4940b686791a21 0x20c476840438086 0x1e9c01288bb10ea 0x2746c7403f807e) (w 0xfc042406b9d2e 0x2161d885a8807f 0x36ba04bca3d02c1 0x11bc1e640999732)) (q (w 0x324a04fcb1b07d6 0x25c5ce40b79b66 0x34e1a18cee819b 0x204206ac1ed18c1) (w 0x108c2f241ed8652 0x1d1c32286d304da 0x17042d58b830e8a 0x13c00e821f03be))) (q (q (w 0x35bc1218aad06c2 0x1e043978637134e 0x224c1d7877d0eb6 0x6243c342218a46) (w 0x9b214fc7ab04db 0xd8c3d8426d8496 0xcac1b1433798f2 0xf0e1a68a5c86c7)) (q (w 0x1732211c73f1a55 0x24a419b443789c2 0x1384276851d023e 0x274a19bc4ad132a) (w 0x36c0b987ad004a 0x138427a87ab0f7a 0xa4c2fc856088af 0x17943e583ad0432))))) (q (q (q (q (w 0x187c69585410b16 0x1bbc3978a53141e 0x2b5c387870d0bee 0x121420d84cf127e) (w 0x1f14291838908ae 0xcc41b887b917a6 0x1edc3d78b89185a 0x265450a87c3007e)) (q (w 0xcdc25684e10f7a 0x2f344ca421989da 0xcdc2708219095a 0x1e1c01b87aa8433) (w 0x8643e3818302fa 0x276a01bc30d0f6a 0x13d43d542939286 0xbb41898684866f))) (q (q (w 0x8640b287c6875b 0x86417983368433 0x1c4428342198f6a 0xa6479d89650032) (w 0x1ebc01f8c2d0f72 0xd6c25680250f82 0x13843de812d132a 0x13d43d580370f5a)) (q (w 0x44c0188c72866f 0x100463c8a7b0616 0x26542708337023e 0xc610c8037095a) (w 0xfa01bcd15007d 0x2fb419742199856 0xb8c01f433797ce 0x115e524803e85c7)))) (q (q (q (w 0x133e3d480771111 0x13564038aa70ff5 0x14763e380e71095 0x1d7a28bc63b0a2d) (w 0x39c6c4456189c2 0x77412045898f7e 0x170633f8997037a 0x2f1c31bc0e30061)) (q (w 0x1b41ee8a6a8c77 0x17d62fa803e8cc3 0x1592342c5dd1a25 0x154a2b2c7f91b8e) (w 0x24e406445539cda 0x1b4e5078e5c8d87 0xfa375ccff14d1 0x25b401f470d9776))) (q (q (w 0x18de31b8dbc8e1f 0x146238acbe71909 0x173e2a883dd0b9e 0xfa39fc1890fd1) (w 0x3cc047467b8cf6 0x158627885608ebf 0x94430893b0195 0x29445a981708197)) (q (w 0x1c0601287008efb 0xfa1c5c0250715 0x10fc01f47a79392 0x1816302803e887f) (w 0xfa304c609007d 0x17bc01f45f18be2 0x17ce2f9803e8bdf 0xfa295c52b007d)))))) (q (q (q (q (q (w 0x177429847af92a2 0x17a62f4803e8a63 0xfa2f6c5ed007d 0x177414445e78bce) (w 0x11362ee844c8513 0xfa300c601007d 0x10d401f46078c0e 0x10e621c803e886b)) (q (w 0xfa21ec43d007d 0x110c01f4445888a 0x17ae2f5803e8887 0x170a2e3c0250b8d) (w 0x942e245c3804a 0x145601285148b8b 0xfa301c603007d 0xa0c01f4285850a))) (q (q (w 0x172601285c88507 0x14ba3d8ca81007d 0x944d8452f8bba 0x1f2655a803e8f83) (w 0xfa3f3c025122d 0x943b14805965a 0x20462ee8b888ec7 0xfa418cb4d007d)) (q (w 0x2e8401f484d96ba 0x21d6480803e90c7 0x1dfa32ec0250cb9 0x943c0477f804a) (w 0x1e3e012878e8f03 0xfa443c025129d 0x239401f4837906e 0x22960128964912f)))) (q (q (q (w 0x2f32458cb9f007d 0x234c01f48bb8bba 0x1fb63f6803e9187 0xfa464cc43007d) (w 0x311c01f48cd980a 0x234e2ee8d6c91a3 0xfa472ccb7007d 0x31f401f490198f2)) (q (w 0x245e2ee8ba6922b 0x1b8248eccb9007d 0x299401f46e1804a 0x24fe527803e9273) (w 0xfa48dc0251235 0x1774686494f9992 0xac601282b092a3 0x25c24b2c5dd1a35))) (q (q (w 0x357c01f496d804a 0x26264e3803e92e3 0xfa4d5cafd007d 0x947a749b19b2e) (w 0x140e0128502938f 0xfa4e4c5dd1b1d 0x2e8c01f49d39a62 0x18462ee8610943f)) (q (w 0xfa524cdb7007d 0x9435c49bb9376 0x293e6f0803e8d73 0xfa532cddf007d) (w 0x945e04a69978a 0x29860128a609503 0xfa490c921007d 0x39e401f4aad9ce2))))) (q (q (q (q (w 0x1bee37d803e956b 0xfa56bcb19007d 0x398401f4add9c62 0x6a601281a895fb) (w 0x2ae2364c0250d91 0x9430d4ab9804a 0x269601289a48c37 0x2b02486c0251219)) (q (w 0x945624ac1804a 0x268601289a0958b 0x2b7a580cca1007d 0x17744934adf804a) (w 0x1d460128750924f 0x3872567cacf007d 0x15ec01f4b038bba 0x2c6669b803e8af7))) (q (q (w 0xfa596c0251675 0x945644b3b9e42 0x2d26603803e9593 0x2552476c8ed007d) (w 0x9457749558bba 0x1c66012871895df 0x2d1a3a9c5dd0ea5 0xfec01f4b478bba)) (q (w 0x2d362ee8d7687f7 0x1ca4cdc5dd1335 0x19bc01f4073804a 0x2fe05f803e8cdf) (w 0xfa39dc0250e75 0x3acc01f411f823e 0x2d76789803e96a7 0x10ba384c0250e11)))) (q (q (q (w 0x94352442f804a 0x2dd60128d348d4b 0x390a023c025008d 0x20bc01f4b87804a) (w 0x276e4ed803e905f 0x1a824ecc9d9007d 0x944b346a1804a 0x1b4601286d092cf)) (q (w 0x3a124efc02513bd 0x346401f4b89804a 0x9460128250973f 0xa6240bc025102d) (w 0x944494299804a 0x7ae01281ea9127 0x146a35fc0250d7d 0x945be451b8bba))) (q (q (w 0x2db65b6803e96fb 0x2052588c5dd1621 0x177462e4815804a 0x942ee89d09743) (w 0x1c16012870493a3 0x190a5d1cbc9007d 0x281c01f4643804a 0x2e9e622803e940f)) (q (w 0x345a225c5dd0895 0x946fe4bbb804a 0xd5e01283569783 0xfa4adc95b007d) (w 0x9457a46738ce6 0x1e66012879895eb 0x33a23ddc0250f75 0x943764bc5804a)))))))) (q (q (q (q (q (q (q (w 0x142601285088ddb 0x27d25e4c0251c05 0x375401f49f5804a 0x2ec65d8803e979b) (w 0xfa5e9cd47007d 0x360401f4bf39996 0xc5e0128316980b 0x1fa02ac055007d)) (q (w 0x173401f407f804a 0x2a16542803e8b9b 0xfa603c0251da1 0x946ff4c2b9d52) (w 0x24de49b803e985b 0x1de2049c093007d 0x944154779804a 0x30be0128cd09057))) (q (q (w 0x1062035c5dd00d5 0x17744474419804a 0x26160128984911f 0xfa5f6cbed007d) (w 0x398c01f4ab19562 0x166601285989887 0xfa622c0251d75 0x9459e4417882e)) (q (w 0x1d562ee8754967b 0x9f231ec63d007d 0x3a6c01f427d804a 0x10e0128042988f) (w 0x1a7217ec02505f9 0x94110469d804a 0x9601284228443 0xfa211c437007d)))) (q (q (q (w 0xcdc01f42938526 0x10de2ee8588866f 0x90201fc77d007d 0x84c6014589849a) (w 0xa9c32682f105aa 0x196c36682b7056a 0x177649d886085ab 0x12dc2a6c54d12d5)) (q (w 0x1c626477d9656 0x273c448493b8016 0x316e0f5883c989b 0x31763c085231c31) (w 0x1632630c8811106 0x1e0452981eb1b72 0x226c24988a698df 0x214c0f5885698f3))) (q (q (w 0x316e62d884883d7 0x200c3fd891f0b8d 0x20044fc8d5c98fb 0xa6c3824c9f8ffe) (w 0x3a2c32d826b17ca 0x32862ad8d6e8537 0xd962e383650b89 0x20e2508c06d1421)) (q (w 0x329e42f885d1da6 0x114a65bcd4b10b1 0xccc3e34cb98eca 0x33261388bc88667) (w 0x12b4665c9e51085 0x33761948ef899a3 0x2652674cb1b1095 0x12fe4f28843097e))))) (q (q (q (q (w 0x2a943818c75042e 0x3344006848b1082 0x46c033815e842f 0xbcc09982bf0586) (w 0x202442282171072 0x8432e86711076 0x1ecc06f87d116c2 0x2a943818c75097e)) (q (w 0x3344006848b1082 0x31d425f8bc7186e 0x342458aa50e06 0x33444f288431082) (w 0x19e4f2884309c2 0x19a06fc1251149 0x1bfc3bf406789ea 0x317a0afcc750237))) (q (q (w 0x106c2f74217809e 0x36c77e8bc6897f 0x2d864ca89b68ce3 0x18042b78bdd0ada) (w 0x300c15b8e8c8adf 0x22f441a87e90eba 0x352c363849310ee 0x2e041d58c378cba)) (q (w 0x341228a63065e 0x181c2e680991462 0x15bc300862f0422 0x31d61168d068adf) (w 0x33be2dc8cd193a6 0x1dbc75e83ed1d05 0x17442ac89b70926 0x33f64e388b28edf)))) (q (q (q (w 0x201a67fc4931a95 0x1f64432830d180e 0x22f441a87e90f52 0x91412d82bb10ee) (w 0x1cbc3c04d0789d6 0x16e46838b989a1b 0x33462dc8cd1149a 0x296a683cc751821)) (q (w 0x269252dc9c707c2 0x264688c24500f2 0x22ac22387070f3a 0x18bc27180d714b6) (w 0x16e42708d07149a 0x12ec53f863494b7 0x13842738a5b0916 0x302231ac65d0e2e))) (q (q (w 0x237c31344138826 0x29342ba86351686 0x31d44e446358b72 0x272231accd10c6a) (w 0xc043424a5b860e 0x15d42094c09836e 0x33462dc8b8118eb 0x2e02683c1b31b69)) (q (w 0x20440064447888e 0x22ac01287770662 0x271c377889b115a 0x274c2978bfd0f02) (w 0xf0427b83070b72 0x146ba402581ae 0x14c42ff84a503a2 0x946a18d071702)))))) (q (q (q (q (q (w 0x35c1e0844707c2 0x274c31a81b30546 0x9627a83070b72 0x1dfc6a586ff086d) (w 0x122c5f384bb001a 0x274c27a84f9004a 0xc1c31a85b90546 0x7465cb8b8a804b)) (q (w 0x10de4328e7f1189 0x2692223c02514b5 0x35cc006477780ea 0x104c444811f0ab2) (w 0x104e151825b0e86 0xadc15a8e7f0d81 0x104c5c487a90496 0x1dfc36689a70e5a))) (q (q (w 0x232c4628b811d16 0xa8c15d88bd106a 0x940ae86350422 0x33f2209c5b9088e) (w 0x13d45c08a6307c2 0x9420982bb0b72 0x156468685428827 0x1cec4448a310ba2)) (q (w 0x231445987a91bae 0x290c3d385210576 0x129412d8ecf0706 0x6dc1518413019a) (w 0x13d427b80250366 0x962dc8307088e 0x104e4328855196d 0x1d9439c878508a5)))) (q (q (q (w 0xad415b86890ca6 0x16fc42d880d088f 0x1dfc507872d0422 0x111c1528c34894b) (w 0x18cc2fb85e1033a 0x8442df84a50602 0x1dfc507872d0b72 0x26041e0898a894b)) (q (w 0x35ac4e2473b9e92 0x35c441861d8c3a 0x34443d147658b72 0x1d942dc80990b76) (w 0x399418086330c16 0x184c2dc84a50a46 0x26631a852f0e76 0x12962dc8c0916ad))) (q (q (w 0x27ac3ff86190019 0x227c3c78ad50836 0x35c30e88808b77 0x18cc15c87c30b76) (w 0x217445f87e10602 0x273c252873b0132 0x942dc82a31122 0x2b7a04cc52f0c6a)) (q (w 0x12966d287e105e6 0x22745218a21088d 0xaec099819b03e6 0x16fc1798a5505ae) (w 0x196c138852f0422 0x1dfc507872d1d16 0x18d40128099094a 0x186629187e28b77))))) (q (q (q (q (w 0x27242fb873b00d1 0x111a034c5b90c66 0x89c52182bb0c32 0x16ec3e787df00d2) (w 0x1dfc3968a0f094a 0x16fc297809904e2 0x1a631a80250422 0x27242fb8b8f1a0d)) (q (w 0x2d8204cc5b90c66 0x89e1f082a3138e 0x8cc116809d1732 0x16e415182710132) (w 0x2663bf8a0f00d2 0x14c47558411052d 0x341c2b58b430466 0x4cc45342338b72))) (q (q (w 0x302404c8b568823 0x16e415180690466 0x1fa2034c0250c6a 0x271a04cc2bb0822) (w 0x8ce2dc85d707c2 0x2744e94411936a 0x237c311409d8b72 0x104404ec601013a)) (q (w 0x1dbc25e441180d2 0x12961658ebd1912 0x12942b785490629 0x17441db8f4904b6) (w 0xeec2c085cd001a 0x13ec034829713a6 0x8b431a863308ce 0xa8c01285b90822)))) (q (q (q (w 0x18d403489d30132 0x16e4208822d004a 0x278c122872a8133 0xc04319846709f6) (w 0x9431a85b91666 0x30dc00644118132 0x216225ec5cd094b 0x274c180822d0466)) (q (w 0x1a42dc80990822 0x8b411385d68133 0x16e40128635052e 0x26604c85f71822) (w 0x262113c7170a29 0x3a4204cc069013a 0x62c0c08e83180e 0x21dc45e82a3144e))) (q (q (w 0x26470782bb106a 0x90409686c28133 0xc4c35d88a71bae 0x3a4403a82a30576) (w 0x289c0c581811d06 0xa8c4ca8a1514c6 0x1a44e980250c6a 0x264176863308ce)) (q (w 0x47c252409d8b72 0x9141d582111662 0xeec2eb82a3136e 0xa5c319846709f6) (w 0x274c0128635013a 0x1a42dc809905da 0x84415189b7097a 0xeec2eb82450756))))))) (q (q (q (q (q (q (w 0x274319846709f6 0xbb44e980250c6a 0x9603485b90132 0x1fba034c12d0e01) (w 0x26641c884113ea 0x2d4204ec1031319 0x33aa116c00519e6 0x26740b7423386de)) (q (w 0x2fc05d8a648823 0x2fe205fc93908ae 0x2af4252c90317ce 0x2922b7c43f097b) (w 0xfb442587911cea 0x1a6c28a40a587d6 0x138442140a5814a 0x17402b80a50b77))) (q (q (w 0x202c1988373107a 0x15bc4d588c3122a 0x2af41978383149e 0x24fc21f87c90f62) (w 0x15e05f8457050a 0x2a4c34180db02d5 0x210c53f84e70e42 0x1fbc4d5848b09be)) (q (w 0x10fc0a9814f129e 0x15e02b8125017e 0x12cc26f83571085 0x52052ca4d096a) (w 0x50c3e880bf92f2 0x50e26f88430916 0x5ac0a7c0db1d0d 0x10fc09281430fde)))) (q (q (q (w 0x210c53f87210d06 0x50e41c848b09be 0x12f21abc4eb0fa1 0x296052843f0286) (w 0x5b20a1c3b70949 0x50c33981251ace 0x1a0c052830d0fde 0x137c4218a7f0e42)) (q (w 0x4241e840a58916 0xe7c53281a701b6 0x1c84341805709b2 0x122c26f884314fe) (w 0x50e623806d014a 0x5b40d3814b0fdd 0x50c3d881251506 0x15c1fb806d188e))) (q (q (w 0x29fc390868311be 0x29424584df1086 0xf8428187ee814b 0x4944058ccd029a) (w 0x14b44218a6f0516 0x10fc48a8b4109ba 0x2ac406d89ab00ae 0x25845614143814a)) (q (w 0x246433c871709c2 0x2ec441c87ef0fa2 0x2e44058b37029a 0x20f455880db1356) (w 0x15c29582af1352 0x2e621f80a50286 0x20c03e86511925 0xf241e78a7f07c6))))) (q (q (q (q (w 0x19fc33c86ef0e2e 0x20ec4048845170a 0x230c41e80db0662 0x1ecc05383830286) (w 0x69c08487ef01f6 0x2e43d883a300ae 0x16ec05289ab1562 0x50e1a38a4c8173)) (q (w 0x29446180570a5a 0x62c3c840578172 0x2e61f589c6814b 0x16b427181d1065d) (w 0x25ca0a6c52b085a 0x74652686011786 0x332a145c0150c45 0xa54360406780ce))) (q (q (w 0x1904032822303c6 0x1c8436683eb1612 0xabe5a5871b0cae 0xdce41e8ce91085) (w 0x39721d1ca0f0efd 0xae442143d185e2 0x18c455244a58f7e 0x13760888b46897b)) (q (w 0x137e1fc82590b8d 0x2a8a2b7c24f0eed 0xda43c587810496 0x144466f45bb80da) (w 0x9040df86b28c33 0x1cac10a8997052a 0x4542dd81190f02 0x1b43ff82630c32)))) (q (q (q (w 0xb43f587fd0546 0x16ee3c580bd0496 0xcf410a81d91a81 0x8fc12084910046) (w 0x265c14a847308ee 0x1dfc3c0872b0dfe 0x1fac3fe841b0496 0x36c3fb853b0f16)) (q (w 0x2c0c311402380da 0x367c163880706ea 0xb4011847b0dc6 0xcf605e85bb0782) (w 0x6ec40185590d49 0xdd66788c59182a 0x201c1ba833d0a61 0x26441f08d9f058e))) (q (q (w 0xb401186e300ba 0x2f43c5824b0b76 0x201c490806d0782 0x8c23d8d9f058e) (w 0x11ca011c3c10b76 0x201c249833d8236 0x112422e86230fee 0x2f420d80db1976)) (q (w 0xa46f743758ff6 0x200a2ddc0bd022a 0xf842038ea50716 0x2f1440346199796) (w 0x10245bb88030f16 0x2f2c2ac83e1080e 0x11cc23b83310c32 0x16ec07e877f0dfe)))))) (q (q (q (q (q (w 0x186606d841b0fee 0xcc41ef83690045 0xe7c3bf86ff08ee 0x36c30c87fb06ea) (w 0x3f43fb80bd0836 0x13d477a40238b76 0x2e8c3f887f9085e 0x325c082841b0616)) (q (w 0x204207ec02308f6 0x11ec23f80fd09c2 0x37ba07ec45b0046 0x11ec22e81050c46) (w 0x3f40c943758046 0xc52082c023020a 0x32720c9c3631266 0x248456445bb9262))) (q (q (w 0x276c20c88068c33 0x247c30c83c306ee 0xe7c197844d0b76 0x200c07e87fb0732) (w 0x325c37183750326 0x8c23f80bd08f6 0x22c49883d881fb 0xdd407e810507b3)) (q (w 0x11ec64b847f0dc6 0x171a011c0bd0046 0x36c04740fd87c2 0x23a082c06d0046) (w 0x4141ef437580ea 0x16ee09e8e4a820b 0xc2c3cd879315f2 0xdd41c18011073e)))) (q (q (q (w 0x11ec64b81050836 0x186606d80bd0046 0x24c22ddc5bb11e9 0x186404583dd08b6) (w 0x24c4708808e8c3b 0x203c2dd881d0866 0xe0c30c861d0616 0x36c23d8c97020a)) (q (w 0x16ee01180bd0836 0x11cc24c84090b29 0xec047877f0dfe 0x454014830b0392) (w 0x8c05e841b01b6 0x15fc31241158b76 0x102c202894b08ba 0xf7423984091262))) (q (q (w 0x301c03686ff0022 0x6b420d808f0efe 0x6bc36281970dbe 0x1164785445d8362) (w 0x4044ba845d011e 0x8c05e80db022a 0x10e419740238b76 0x7241da8531159a)) (q (w 0x34740168557146e 0x2f40118557034e 0x3472011cc950b76 0x2be2080c0bd0b76) (w 0xe7c08241159922 0x12f2011c0230202 0xc2c01d83310836 0x8e011847f01b6))))) (q (q (q (q (w 0x3a0a080ca711805 0x726204810580ea 0x1e443d08ed30f45 0xd426b83de88bb) (w 0x8c05e8117005a 0x45e6c6808e806b 0x3472127c24f150d 0x15f201ac0bd006a)) (q (w 0xf41c08a4312b6 0x69c0d781b1065e 0x312c08981a3035a 0x24c463383c3193a) (w 0x11fc23d8023017a 0x3c1a0d7c035086a 0x16842cf857d07a6 0x68c0d681a71dbe))) (q (q (w 0x9042e38af2835b 0xe040478da08703 0x1974745874f134e 0x93a1c0c59d0b46) (w 0x1fe43cd88a30ef6 0xf5c1f08380849f 0x6b41d0819300b6 0x2d420d6c06d086a)) (q (w 0xde465f43818a56 0x2544f388f90742 0x10d405e80db035a 0x11fc0818381035e) (w 0x6b6011803508f6 0xef4197837713b5 0x279c47c83a10b3a 0x11ec0d68435012a)))) (q (q (q (w 0xd408181af08fe 0xbac092863e835b 0x18b42d18aef101e 0x4438f859b0be2) (w 0x69c410898d103a 0xe8451886e30346 0x40c0d683df07ba 0x10d423f80bd01b6)) (q (w 0x93a0d6c1af006a 0x93e2fe86eb15de 0x9840f88d1f0011 0x26171824f14d2) (w 0x9840f88c290c65 0x2412785e70b26 0x9c0d780db13b6 0x28c41ef8033006e))) (q (q (w 0xb41da832f06ee 0x44c494843508fe 0x11ec05e8023035a 0x116c4084009806a) (w 0x11ec23f8009004f 0x368463e4009806a 0x1c6c341865702de 0x6ec46a85150e42)) (q (w 0x14bc2ce8acd0b46 0xe7402f805b125e 0x2adc1f08a3700da 0x68c0d385a080b7) (w 0xb418a893100b6 0x10cc51b839d156e 0x2f406d8009087e 0x1b8a004c03508fe))))))))) (q (q (q (q (q (q (q (q (w 0x36c036802d02de 0x2a9432c83df017a 0x201a02dc03508fe 0x28fc1c5805f953a) (w 0x200c48f8da10ffe 0x1ea20d6c78b0ff6 0x32842ac896d1536 0x15bc3d1845d0a46)) (q (w 0x6be0e1877f0e5a 0x1e820f8cd8d02dd 0x2aec047424f86ea 0x6b40f8824f035e) (w 0x1974552874f0cb2 0x16c00283d919ea 0x8c20d80db062a 0x14c4219847f08f6))) (q (q (w 0x135c0048035087e 0x106c2e583de80b7 0x11fc55287110ff2 0x26920d6c03500b6) (w 0x6b403683691b42 0x8c3f787ff017a 0x28c449486e2835b 0x6b401384350326)) (q (w 0xd423f847b017a 0x1bd4552419380b6 0x106c4748383035b 0x1a8412041af8ff2) (w 0x15641c541f18376 0x1b46d081f10aaa 0x28c44988803035e 0x29741f0805b086a)))) (q (q (q (w 0xd40c9847f08f6 0xd423f847b004e 0x11ec013419380b6 0x9e01a805b08fe) (w 0x2043ca836b19ad 0xb2c0228abb00ea 0x3a2c452808f0d62 0x18c2f682ea835f)) (q (w 0xc0c0d788e9045a 0x51c21a83dd0776 0x6ba054c1850152 0xe641dd83d90786) (w 0x11ec06d80a909f6 0x9c21a819300b6 0x14089803508fe 0x452013c0bd0046))) (q (q (w 0x9c4528c53030a 0x44c0c9805b01b6 0x9e05e8023000a 0x36c047806d13ed) (w 0x64c004805b08fe 0x44a004c035004e 0x24016802315f6 0x10043ba4027817a)) (q (w 0x11fc01383dd07be 0x23a013c009006a 0x36c5e58e910392 0x24011802708fe) (w 0x11fc5e54023806a 0x10d2013c035004e 0x9c55084331622 0x2f400480350046))))) (q (q (q (q (w 0x22011c1730013 0x7f46194009861e 0x11f4255892c804f 0x16e226811e806b) (w 0x8ba054c57712d5 0xbd417b411397c6 0x4c40978a610c8a 0x6f40e08cc904e2)) (q (w 0x2cc37c8430822b 0xcd440b84bd08a2 0x23c452804b0106 0x4c623c8358825f) (w 0xaa40a3c30b1075 0x25244288241011e 0x29f20b9c24d0d42 0x12dc5f841939d26))) (q (q (w 0xaec15c88770f6e 0xc7418c8a9710d2 0x5cc43989a510de 0x21a40798a2482e7) (w 0x7260fe8892835f 0x7c6428831f0636 0x8b65a080231df9 0x168c15d8b4310ed)) (q (w 0x295c1e4898f07c2 0xc6455288910de2 0x8be43385850636 0x9143ca807502e5) (w 0x1fcc2e885d30816 0x93e5f3822c82e7 0x15ac0b942619892 0x224452b898f0b46)))) (q (q (q (w 0x21da0b9c585045e 0xc340b9822f8576 0x3cc25e417383e2 0xbde06d850285eb) (w 0xc0e18e831f1495 0xda618e831b1d69 0x64a181c3a30605 0xbd20c9c31b0632)) (q (w 0x313a17ac31d0632 0xdae1a6822d1aae 0x5cc43882f510d2 0xdd60c9886685eb) (w 0xc343f942f585ea 0x946bd437785ea 0x5cc43883770a56 0xc0c0b988710b5a))) (q (q (w 0x5cc186885082e7 0x11c20b9c2f50fe6 0x12f217ac4930236 0xf3a1bbc31d0632) (w 0xbdc54443799d26 0xc0e181885085ef 0xe660e18d0d0a8d 0xef6437831f0632)) (q (w 0xc640b9839910dd 0xc645194173863e 0x15cc5244399863e 0xf0e18082ff12b6) (w 0x8b425b82b90f6d 0x219c0d7839910de 0x1dfc0c986ff0e5a 0x8be117830d0fe6)))))) (q (q (q (q (q (w 0xda1e4c2151931 0x60c43643d3839a 0xf3c46c80790f2a 0x1e040c986ef0fe6) (w 0xc7418c82f4879f 0xc6c18c83ce85eb 0xc0a1e7c17310e6 0x14ac4924303845e)) (q (w 0x8b42538c8287b3 0x219c15183bd0a56 0x7c44388303079e 0x6043db4401845e) (w 0x10044348a2501ce 0x2bf443740e78236 0xa8c3bf872d0732 0x8bc0f888710606))) (q (q (w 0xc7418c8d688803 0x14ac0868cf48863 0x21dc2188869077a 0xc0c08d88710802) (w 0x8bc0b982a303e2 0x39c43683cf10ce 0x8b44728c8281cf 0x381448a410d8a56)) (q (w 0xda44358173949a 0x21bc1cc87310e22 0x46c43881af021a 0x39c3f981f10606) (w 0x8bc42883cf10ce 0x31341b440e78546 0x46e27587d4821b 0x7c20d7c3a30bc9)))) (q (q (q (w 0x21c4073883b0616 0x51e0738146845f 0x21b41268ac70235 0x46e0a3885109c2) (w 0xc0e0f883d910e1 0xbda08dc11b10e5 0xc3c54187f307c2 0x20ec1cf87b1024a)) (q (w 0x10fc270886d01ce 0x494043894c85ef 0xe663f9831b0632 0xe6453280db13b9) (w 0x219c18d83190fe6 0x43c59d42f785ee 0x43e073883b05ee 0x122c42880bf0fa9))) (q (q (w 0x23243378151028a 0x138443680e71076 0x13a40aa40bf8236 0x444532830b1526) (w 0x10fc073883b0d8a 0x20ec18780bf021e 0xc3c41d40bf81ce 0xbd4434410f81ce)) (q (w 0x556270886d017e 0x2fdc5fd88cd1b21 0xe741818c17124a 0x64c438886717a6) (w 0x43c3f980bf03e2 0x39c41d830b0236 0x2e7205fc15510ee 0x2ba455a8a431d9e))))) (q (q (q (q (w 0xc3c3f9411b8a56 0x2fc435885106d2 0x1c4418580e71076 0x2fe073883b154a) (w 0x20ec187810d0fe5 0xc7c0d7410d81ce 0x21aa0aac0bf063a 0xda44388867124a)) (q (w 0xc2c42881f10326 0x2fc2978891139e 0x39c41d810f0fe6 0x28dc2a782b2835f) (w 0x39c41d80bf00da 0xd0c18a887283e3 0xb3c5ea864109ca 0x7c46a4816d0faa))) (q (q (w 0x3a2c32c82650d9a 0x43c3f98c5702aa 0x21ac1ce81af10da 0x37c5374155821a) (w 0x1fcc0aa80db0012 0x21ac073883b021e 0x4344358925021a 0x43c3f9837510a2)) (q (w 0x43c0c987f28013 0x39e4f9822c81bf 0x2611781470011 0xd3411684a71259) (w 0x21dc71487b6821b 0x17dc2388617023a 0xddc552896d0e06 0x2fc18e831f0632)))) (q (q (q (w 0xb1c3db410f8012 0x8b425784b110ee 0x37c433810f10d2 0x25844c7411d8012) (w 0x2420385d10b46 0x21dc257861e828f 0x15640a388731626 0x295c2fb872d11b6)) (q (w 0xc64448896d0efe 0x2fc004831d063e 0x219a004c11d10de 0x21a2004c00901be) (w 0x1462004c009021e 0xe945068aa10c06 0x2b2c3d3859f0b62 0x26ec15082e70f06))) (q (q (w 0x21d40f485ef0bea 0x14ac0518007000a 0x20da05fc037039e 0x8745fc40df8a56) (w 0xcc05f80df0892 0xb8c01b81cf000e 0x2fe01b81cf0a56 0x10f45d340df8702)) (q (w 0x2a842068519021f 0x7a40d083a507ba 0x14ac15685f4823b 0xab444b4147806e) (w 0x55606f80370a56 0x51c0aa82070891 0xdc295859f126e 0x2b2a0a3c00b01be))))))) (q (q (q (q (q (q (w 0x14ac0a380630df6 0x37c01b887503d2 0x314c2688f5e80c7 0xc3c27a8bb71b56) (w 0x4742fa806d0836 0x68460d8283074a 0x7bc1be83290616 0x7a42958c630b06)) (q (w 0xdc06f80bf10ea 0x1dd42fa411d80c6 0x14ac2b88055055a 0x103408d405583d2) (w 0xdc2958055023a 0x68202ac0df10ea 0x18c02a88970506 0x14ac01b80bf01be))) (q (q (w 0x18ac08f87ec80ab 0x1542958999106e 0x2fe1a18c1880c7 0x18c27688b10e1a) (w 0x4ec0b6405580aa 0x366a06fc07d00c7 0x2f7a08ec00901ba 0x51e382815f0bee)) (q (w 0x22920aac7070bad 0x64e3df87fb01c6 0x6be3dc8abf10f1 0x9040dd85ff1499) (w 0x7c65908dac839f 0x339a103c863065d 0x23c4524421d8816 0x1d8c006422f8af6)))) (q (q (q (w 0x26a156c331069a 0x1c67a809b8216 0x9341248b8285cf 0x24dc4b442f5843e) (w 0x10fc02d42f7865e 0x28c48e8f030912 0x14ac0038bbd06a6 0x16cc1db88b080b7)) (q (w 0xbde295886305ee 0x394a181c4350909 0x11a18ac65d0d8e 0x9040cc82a9108a) (w 0x265c745890d010e 0x27ea18cc0090f02 0x156c1f58f370316 0x375c15d88470c72))) (q (q (w 0x1e044cb86570482 0xc6e5fc8ebd049a 0x3a0c6518b05136d 0x2a944bb831b00f2) (w 0x177218dcd031d7a 0x36c0bb431d861a 0x381c0b5431f801a 0x2dca1b4c00902de)) (q (w 0x12440258137003a 0x57c04788a5097a 0x290a0afc009084a 0xeac19743758412) (w 0x67c75b882486ef 0x124c28b437d8332 0xcc1a980368703 0x5ec3d2403380b6))))) (q (q (q (q (w 0x16e4f288ae806f 0x19641a9c2371a91 0x200c55280cb158a 0xe662ee87e510c2) (w 0x5140a58151024a 0x7744e18d488297 0x32c32c826b0426 0x2a9445286b9158a)) (q (w 0x218440188b9105a 0x32e00485dd0fca 0x22541d1c0f31149 0x300c0ee8c38877b) (w 0x233a1e7c6cd0cb6 0x200a15ec4b3057a 0x1204442833113ba 0x119c19782bd1202))) (q (q (w 0x3ec05d87c70be6 0x2af453280db0212 0x11140a584db0706 0x42478d8d4a8213) (w 0x148441742bd9096 0x29bc4638ed91126 0x136c1c189c71e5a 0x11140a588af057a)) (q (w 0x2403883f28803 0x19642468ce11222 0x2a944e38d4b114a 0x200c43088b9105a) (w 0xaf4200880301e6 0x212c0848895115e 0x13ac2ee407189c2 0x233c67f8894857b)))) (q (q (q (w 0x212c08483f3915e 0x352a038c4e100e2 0x13841f941099dae 0xa0c0a5866f0e1e) (w 0xbaa038c44500e2 0x17d460285970c5e 0x136c03880070f5e 0xfce005814b088a)) (q (w 0x45c047806d0cd1 0x225407988030a5a 0x119c185884b1276 0x14b41d38abd0be6) (w 0x1ebc22285f507e6 0x52c003800b00e2 0x1c41858d031006 0x246a038c071061a))) (q (q (w 0x2abc08bcae7078e 0x22543e380e5011e 0x338435c43a7915e 0x200a1e3c8610bba) (w 0xaf453043f3861e 0x200c691875e857b 0x200c6be89468803 0xf72206c6590296)) (q (w 0x10c640189931afa 0x22bc28a8a1115ed 0x200c4bb86590862 0xd0c2188ed6887b) (w 0x196423a8a4d17d2 0x212c40180f30e06 0x1c41ce8531112a 0x10c4198843c8863)))))) (q (q (q (q (q (w 0x2254206884b112a 0x1454457440d9096 0x1032218c3e11542 0x10c455b440d861a) (w 0x10c621d8a4d0686 0x286c08a84eb0fc9 0x10c44638781132e 0x20b426b894700da)) (q (w 0x1c4430814b1172 0x1c5a841158012 0xf540388a6f0a62 0x2182224c14b09b6) (w 0x155c0dd8a1b0616 0x136c03683d50892 0x1e044cb8531118e 0xf56038814b14de))) (q (q (w 0x19a45d98a7103c9 0x1e044cb84e3065e 0x14c455e83d51db2 0x52c537830b00e2) (w 0x32e67080ca83cb 0x23042918ed91125 0x1c40a58a6f118e 0x136c1c1830b03ca)) (q (w 0x37e445741e58296 0xf7446783e11542 0x2934195834317d2 0x454173889507aa) (w 0x1c4298865d0e2e 0x10c42908758822b 0x4545378eed0836 0x2184138814b0016)))) (q (q (q (w 0x3934745411580e2 0xb9e18688031b1a 0xf566b88469156d 0x3cc0478b710979) (w 0x24c418688030836 0x212c22088950876 0x2732173c2e70616 0x14bc5798eed1db2)) (q (w 0xc3c4258a71022a 0x10c603882e70016 0x1a844a444499b1a 0x10c404a444d918e) (w 0x1c538844d1ae2 0xb9c430814b0016 0x38f44e644318892 0x243c089971436))) (q (q (w 0xc3c4018e7b0893 0x2f445c882d014e 0x231c14d8ed90186 0x1c417388610836) (w 0x45440c85e4817b 0x1d6c05e884b04e2 0x218420d88c71122 0x14ba05ec07105ce)) (q (w 0x2f47768ab719a6 0x10ec17384311262 0x79405ec0710016 0x4562758ce08187) (w 0x30c42582710579 0x2f453788c700e2 0x10f2061c8610296 0x2bcc1588331061a))))) (q (q (q (q (w 0x231c44a840d1182 0x2a94061830b1096 0x1c40a580bd14de 0xcc451d833283cb) (w 0x33d44608af30562 0x1c429880070616 0x30c55e8a6f118e 0x2f60f280bd0296)) (q (w 0xc34185884b0802 0x36c48640c3912a 0x200c061844119da 0x2f4442814b061a) (w 0x99427583c68187 0x148c46341e58186 0x1f1c072890c857b 0x32a173c895110a))) (q (q (w 0x2f417343c7830e 0x30c05383c71006 0xe9c44242e780e2 0xf8c4e343a79006) (w 0x348c0c28e4c878f 0xb9c1d38e8b0196 0x1c406180bd014e 0x223467642e79006)) (q (w 0xb9c220814b0016 0x356406880ca874f 0x52c05383a70666 0x11040f280710186) (w 0x2ce428a407185ce 0x2f40bf8181115e 0x2f6038865d0e2e 0x2f4199830f00e1)))) (q (q (q (w 0x5e418e810080e3 0x2f632e86c702fe 0x2f605e84210f8d 0x2292061c009180d) (w 0x2f440184f51d12 0x363414c410180e2 0x13d43f288a31006 0x52e0c580bd00e2)) (q (w 0x2f440181010c6e 0x2f405380ca8203 0x13d4080884b0616 0x212c31b88a48197) (w 0xe245bf8d8a8203 0x3a24185839883cb 0x2f427a80711006 0x200c744814b0202))) (q (q (w 0x40605e84f500e2 0x27d456282370e55 0x1c418588611146 0x231a0a5c0bd1006) (w 0x281c17b88851e4e 0x200c15180711146 0x292214cc53b017a 0xacc58c89890a96)) (q (w 0x2c3a173c0f90506 0x314446f836f12e2 0xd0c78e431d898a 0x363404a80411776) (w 0x221418e8123030a 0x72c14c8ed70e02 0x2c15984f71592 0x22bc05e88030506)))))))) (q (q (q (q (q (q (q (w 0x218406880f90202 0x1c417380070616 0x10418585dc8083 0xa0c38740418296) (w 0x23b426440d18886 0xa0c221810b01a2 0x29fa068c0410202 0x2afc07cc6790e2e)) (q (w 0x1f1c0688895155e 0x22bc05e88030082 0xef442540418202 0x34605e88030082) (w 0x22ba07cc0f902d5 0x1212091c1011a96 0x122c479814b81f6 0x34422181010246))) (q (q (w 0x121405d870e8247 0x48c06884430916 0xa6607180f88177 0xa643e384b70295) (w 0x34422181230176 0x2f440180411096 0x286205dc101115e 0x2432540d18012)) (q (w 0xe00480028203 0x1942091c0090c9d 0x24286414b8012 0xb9e00486d68533) (w 0x1b6218ec0091371 0x2432243338012 0xe9e004864886df 0x1b821dec009195d)))) (q (q (q (w 0x2465544018012 0x10860048cf8881b 0x284a218c0091bc9 0x2471a443b8012) (w 0x11060048e24887b 0x9ea226c00909f9 0x24765427b8012 0x11e004804688a3)) (q (w 0x1b4222ec0090a09 0x242b344698012 0x11d6004895e88e3 0x1d72193c009064d) (w 0x241f4447b8012 0x11f600486be87d3 0xc5a0b1c00902c5 0x244c243178012))) (q (q (w 0x12260048c4488ff 0x315224cc00911cd 0x2411044a78012 0x2de00480b68443) (w 0x240a004c009025d 0x2484681412f89ce 0x16c25684c58616 0x59c629405b898a)) (q (w 0x13160b3863a895b 0x2cb2083c5bf020d 0x9d45e444c982ce 0x1f7c3e780c289a3) (w 0x203406144d78f12 0x300a272c79310b6 0x269c0b684fb9d3e 0x2a9474586590d9a))))) (q (q (q (q (w 0x140e69787e889fb 0x86e3c5824b0435 0x27a2282c12b1589 0x964741439f873e) (w 0x13ac0c8450d8e56 0x13846c380910116 0xf8433c82268117 0xe7a0c8c3d515ee)) (q (w 0xaaa02cc08b00b2 0x92c207408b84e6 0xe7e6868d6e844f 0xff42d782310415) (w 0x8c60238e8a8417 0x27343a7853d0b89 0x62453543d58cba 0x1fc428587b4881f))) (q (q (w 0x33841cc451790a6 0x369c2fb84be8733 0xb0421044bf9212 0x14665308c2d0162) (w 0xb6229ec1790f8d 0x229216bc2d700a2 0xea16cc6b9054e 0xdbc326454b82ee)) (q (w 0x159e1a18e508a9f 0x10a2b7cd911595 0x88462e457787d6 0x3de23f80f68443) (w 0x12f21bcc33506f1 0x337470444bd899a 0x2d94425457b845a 0x1ab4245805e8afb)))) (q (q (q (w 0x17e32e8b1b0716 0x2d2c14a83671afd 0x15fe36387171806 0x58a2c1c90f00bd) (w 0x352c4e3872b0cea 0x9744bf459598ae 0x5b4041850684bb 0xe14346831c8a0f)) (q (w 0x272c1e683cb067e 0x5bc07085150e2e 0xfac250849d0d06 0x171c111857e867f) (w 0x1c8428a43858b92 0xcfe1f5833f093b 0x127213bc2bf04ed 0x21c12684a1808e))) (q (q (w 0x14c0a5451587d6 0x16c61d38eb08b2f 0x10f418e849b1a95 0x16ee552865901be) (w 0x1c4432c83e70a0d 0x38c48643e7954a 0x27607d809c8a0f 0x1efa2e3c4a917d9)) (q (w 0x10ec0d540318062 0x17462958bdc8b97 0x32122e9c3a70db9 0xd411645e7896e) (w 0x8645f3403582ee 0x17f649883da8bdb 0x12022ffca8d065d 0x8c2404617886a)))))) (q (q (q (q (q (w 0x186653d83410903 0x19ea30ec6530665 0xa24175462581f6 0x1ee458d87c68513) (w 0x189c4b5848b19aa 0x18b66908b5a8c57 0x273427d804b0841 0x3a2c4d3865d0d8e)) (q (w 0x8c612682308c5f 0x10be4528bcf085d 0x16ea318c1031521 0x197438b8aef16ea) (w 0x3e609e80f88b77 0xac231ac1371149 0xe3a00dc01b003a 0x14c449401d8642))) (q (q (w 0x7746e9405380a2 0xc8661389da83bb 0x227a31bc52114d9 0x23a31dc81b0012) (w 0xbc46f34117822e 0x19161788c028c7f 0x21f2324c52b17f9 0x3aaa325c8171a96)) (q (w 0x109442b464f9786 0x177e2f085df04e2 0x5b2328c8ff1135 0x19645608c5f1982) (w 0x2eea334caa50e22 0x21546a5466f824a 0x3cc13f467390ca 0x1a365828ed684ff)))) (q (q (q (w 0x352a34dc0710e3d 0x3c40a5468d8d1a 0x57c560847b01d6 0x1c4476646a19a96) (w 0x57a352caa50d42 0x1ffc412889f1b92 0x1afe1738df08d67 0x3b9c63c8ab9100d)) (q (w 0x246a361c03b0926 0xdbc39a46c587ea 0x1b5e0c287928da3 0x1b660cd81990485) (w 0x389c350821713e9 0x2a9438888431072 0x1094448875b1d42 0x14a40af8650842f))) (q (q (w 0x223c750821701e6 0x2a9444886590eb6 0x354210bc00d084a 0x1fa2370c609060a) (w 0x224c6f946eb9066 0x1be62618a4c8deb 0x9021e7c247079d 0x22f2386c24317d6)) (q (w 0x11f4420461b8c36 0x211440488390fa2 0x271c1e284d28e63 0x1cc63988842878b) (w 0x1a044a881b504bd 0x16b44e480cd1aa2 0x300c5398d82836b 0x6d41768305060e))))) (q (q (q (q (w 0xc1e09e8b56860b 0x2a9432c83c502d9 0x3440108a80878b 0x34140f58389051a) (w 0x25fc2d185b910be 0x216c1e085d7173a 0x1a0624d833283d7 0x91412483e103d5)) (q (w 0x216c4328047172a 0x2d644a28651026e 0x2a9432c83c10e02 0x3a2c4d380870db2) (w 0x1a4c15d81c68e77 0x7e124801f074e 0x48c1c9802114f9 0x90c169868b0db6))) (q (q (w 0x91c00f8a1b038f 0x13ec09c81350492 0x229c1e3870116b2 0x1cec44e889b10ae) (w 0x1b344d380870db2 0x3a2c3ad86590de2 0xf0429d8891154a 0x11c1248e0085a7)) (q (w 0x399c151808703fa 0x22844488e8b130e 0x227440d83c10c92 0xb4c39d88a710ae) (w 0x91420a81ea85a7 0x11c12481370f26 0x21c380890d0186 0xb4c745880d10b6)))) (q (q (q (w 0xe4e09e870083d7 0x388c4df41eb83d6 0x227440d80870186 0xb4c0f58aa50cb2) (w 0x3cc17b803a83d7 0x2e043eb42d381b6 0x2224409887f089a 0x10544ca887c882b)) (q (w 0x214c4fa8a6b1d02 0x3b0220ac5ad02ce 0x30c0da87931046 0x2034432844d0fa6) (w 0xea226c85910b6 0x36c0368177170e 0x1a2e09e8aef13ea 0x101c0ba444d889a))) (q (q (w 0x7ac2d68415089a 0x10ec16281aa82eb 0x30b413a826b05e2 0x3a2c4fa865b164e) (w 0x214c65e88891106 0x7ac0b3887f1026 0x3c2405085ce882b 0x1e4c339840b069a)) (q (w 0x216c40688590186 0x5d4298841515d2 0x1a8466d83da889b 0x109462f8ea10706) (w 0x1d40bb803b111e 0x1d6c06d806d00f6 0x224457789f5139e 0x7ac226813d0a76))))))) (q (q (q (q (w 0x1582226c175082a 0x105422685cf880e 0x240c0c9441582ea 0xf841fe891b0ca2) (w 0x13bc24580671e12 0x14ec0b38217045a 0x5d475e85cf0a62 0xf720bac1eb082a)) (q (w 0xbc44f041938dfa 0xdbc0918251058a 0x10d457888ec842f 0xff60ba811e84a3) (w 0x9e613c843b0d55 0x2f2461680eb0522 0xff401d8aef13ea 0x32f442988130546))) (q (q (w 0x5d4324888302ce 0xff60f58ebd03d6 0x104a20ac1750b99 0x1e4c16387b50316) (w 0x2194406885b0186 0x5864ab8160889b 0x2e045188c810acd 0x105422644ef89ee)) (q (w 0x11360d08cf0882b 0x46c295840302c1 0x5861408b0e8237 0x22b43ee82f31859) (w 0xa065c0813d1572 0xec2b081610686 0xff408d84150b9a 0xa0401d456782ea)))) (q (q (w 0x17342b384070806 0x5d41fe811b082a 0xa4405682788237 0x59c188417595de) (w 0x3c2208dc11b0503 0x1e6c11e840b048a 0x3a2c06181fd134e 0x14c44508cf10376)) (q (w 0xff644e881b06d6 0xf740dd806d1435 0x1b0c6a544158aae 0x1ef40c5889b0aaf) (w 0xff4061879b058e 0x215c44e881b02ce 0x7ac08d887b114e 0x3d7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,282281462117727569246540783638),(6,14362787926),(7,1558308699096408090),(8,657604719695413264),(10,16175014064),(11,3033037474736217297269997036726999103628779534),(13,517972787932028935),(14,12175256455500754657290),(15,299612318923418777871787900938),(17,14161666199),(18,16174653495),(19,481941788937347086),(20,136903090692231),(21,1040418382992457758),(24,118207701319704),(25,1058472920454586482),(26,1040449725315358862),(27,1080951332280336400),(28,45199106591100377962499118894051065862),(29,14362820694),(31,75264524642104469267742834),(32,8855261394934149546010),(33,66196436693305054948745230),(35,15975330754185769771022),(41,58830448975883),(42,1058472921126355058),(43,986406528108871734),(44,14698537099),(45,1080982120619196528),(47,47756739275831660381601822),(48,614091105900292572029103235270),(49,1288079523287515147),(50,508963939007791184),(51,119309226369078),(52,50033080918045),(53,9150670557276709978227),(56,131956093378672),(57,9150620989089882620001),(63,463914196288331787),(66,269902968788146322503121567778),(69,11437499269896189689875),(71,2080555022),(73,571996912696964135681015406706),(75,1085496716839846064),(76,8043618185734217187342),(77,8523382168583600005267),(78,8265109703064537874528),(79,100949475338879192359165966),(81,127008760782983),(82,1013409981984587792),(84,1121528812796190873),(90,916177787583101432530488442964),(91,16617317561419300461217300369379508230),(92,7584096335),(93,1080944732324888602),(94,16107430000),(95,8671010162719537586375),(97,54977863344145),(99,136904903033059),(100,157232243359761),(101,1080987615492989040),(102,132506923270320),(103,1085482420772519966),(104,32342455257716895141478406),(105,1085494517682487497),(106,127006882013353),(107,136905372663886),(111,1288079526508879883),(115,127008023109834),(123,67796266542517852163869521884429303814),(124,3579078226248215027734),(126,1657439569421631536),(128,1787947744971800582),(130,1116992772809941007),(131,8486326506313602703457),(132,9150666047630171045985),(134,1040455223410811022),(135,1121520566324584562),(137,1085496717980836020),(138,8855423545964164415515),(139,3579064714900919279638),(141,74962293187201910008668191),(142,15089589791725851959306),(143,119861197521010),(144,972895730502393991),(145,1823976541990764550),(151,120411087626393),(152,1035947225468428422),(160,9187564045975429062872),(161,127008291610823),(163,75259875432023019672190998),(165,1841990940500246534),(166,1085496718316494962),(167,120410953367575),(170,1085497266796888209),(171,131952066560054),(172,981886983952629915),(173,136905372664015),(175,2332729673507765141262236760924182),(176,1053962173532463302),(177,5760451942346519605664357233696794),(178,925756),(181,157232243359766),(182,157232243359758),(183,157232243326990),(184,9187564043223227007144),(185,1058466323385409650),(186,2312420018341736075686230635044879),(187,1040449725315334286),(198,968387731620216967),(200,39050514736438826969634982426132602894),(201,515045623493168444301780860954),(202,75264635318065312367788238),(203,80273610948643),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,111234457600773039487164461),(213,14905419600110310195234),(214,6107578442),(215,86446092236734625036361754),(216,99515601338502),(218,74962293205223455478489203),(220,194621209362531),(227,5616146127817463282272828748788228031794142815631115018207052873777248490771376619530),(228,58830449360955),(231,91282791774524551043874830),(232,1121528814138777714),(233,968389382498607239),(235,282282671486287045049480110094),(237,7302553858654636807934968194465862),(238,20267221033),(240,1121528813870317781),(242,901329760518984575620118863948),(243,9187564045975429071030),(245,74962293187201910008864799),(246,1117025214175772877),(247,136355549880457),(248,69520835506141546326319119),(250,117276946786431952537042978),(253,11437373171306787553299),(257,10994736881380184383498),(259,1017931726977564786),(261,1085496716705767610),(262,1080987616298270775),(263,70729835063185730297741448),(267,6490670684883363956988357170511878),(268,136902956515442),(269,91282533294887400533901326),(270,1085485721588998279),(272,284758551601791832739608313890),(275,166031557738513),(276,129206643695786),(278,127008090284239),(279,75264266356161137813422194),(280,508961735756210190),(281,127008157278374),(295,1121523315238363340),(296,972895731307700338),(298,465522895143708307142464802077541291606022),(302,1085494517749325969),(304,1121528813870309583),(305,1035928528602734689),(307,1121528812863414350),(310,1013396238022090776),(311,104576031409769848825667615),(315,11289668611578869784594),(316,282266651374322586111426314255),(317,34456525915544701768908806),(318,62871780058454819286016022),(319,93695994163116321102151711),(320,12483739679),(321,100617327632498),(322,102816350888050),(323,950361788171845811),(324,465521978768795551508016021619),(325,136905574195376),(329,1121523315909525618),(331,123159933690012),(332,123623216985037856336625674),(333,517972786523103285),(335,1013393480921317392),(342,69823103931107737904537631),(343,279804675603051018358033235996),(344,517972787932479526),(350,8855491060922825105507),(361,71032915135853724371771415),(362,1072173343515256494451364937751),(363,1414163272303001611),(364,270248416926490650),(369,1121525514999611506),(371,1824012830304206920),(378,490934144315301922),(379,1058472920454709362),(382,50032745373715),(385,972895731307430002),(386,792356587435848599388837314675),(387,9150422830152293802011),(388,75264635367604908268863694),(394,136355549462588),(395,86744117343045986925387802),(396,100060860121119),(397,1117024664419942582),(398,1747451636638908488),(399,8523328107241766830103),(400,1121523315506872434),(403,297135835857889432578000748568),(409,1837523629186318408),(411,1121514518407086194),(413,12027664488512367419398),(414,48384350765078),(415,153824579533691591401959556298168133165070),(420,118210990121095),(421,1747458235386396716),(425,10551803349480799199261),(427,120408737497116),(428,1035947225669755014),(433,1085485721589457035),(434,7464223873909382567507512227364898),(436,14943150779228225789974),(437,1085496718316462287),(438,8560329705974331482318),(439,1751918947952836614),(441,8855446074959027961910),(442,1085496717980688523),(443,14228717645),(444,463918595677175822),(446,1612415116274950179),(447,1013395688333213712),(448,1585333595798167632),(450,560846487607681651636061303842872865718306),(453,62129386946608),(455,12175256455500821782538),(456,12175328513094859710474),(457,50033081147423),(460,1080966175754780784),(461,1085496717511073962),(463,517972787999858726),(465,47832447049754),(467,1769933346462318598),(470,13577902583087346016317),(473,614091105900292572028834799814),(474,113813212414094),(478,14942272545964605792262),(481,1121523313493368946),(482,12765583798203945574426),(483,6510207053),(484,2150183024433192946639856491315210),(485,1504246261309063182),(486,1504246261309030414),(487,1072090532096617398152890556458),(488,4125801216374089959042716460785138797541392418),(489,8671010155020405497970),(490,4169450606049607680042),(492,8671010166567828144242),(499,2332724721747607972720089156018202),(500,15053052125886106181711),(505,131953677172766),(507,119310971953294),(509,8302003222002040750194),(511,75264155635160452833616006),(512,2332739578539458077771506561695778),(518,15089702383366206349318),(519,1013423176460509199),(520,3247018815222519611406),(521,1117015867253014586),(522,747785607533317614725862613051),(523,67707926540712351242518642),(524,66528037576784),(526,1103514415360909520),(527,75264524637605818181296335),(528,31133529438102815655477258),(529,1085494518890553458),(531,2028466291749516060052333485178886),(534,1085496717980950733),(535,972895723119173658),(536,50180385232885341968700090921890496518),(538,118211795902578),(539,747790745615525802462866235440),(540,120410819158130),(541,1823976542863245327),(542,14351814606019314769930),(543,120410953375858),(544,14351832620417824284678),(545,118211661160562),(546,120410684416114),(547,503677388429974213412066381604505008832546),(548,2170465433432160301288859185176594),(549,8080637785666051260531),(550,69823804979453880693768326),(552,14942272559708702466054),(553,112443752355270242096021554),(555,1017933926738837618),(558,277331515976455218006417620998),(559,7969952822571901829256),(561,9187564043225508741272),(562,8671010166567827783815),(564,17780452833154253255857309269266481170),(568,16616546745664767841152857628687286278),(569,1540279456911474710),(570,30226060341671993282936863),(571,1540278906820018198),(573,15052993577442018517068),(574,30226724568576032986357789),(575,1837523630058758169),(576,972895730905170071),(580,1950113616514768913),(588,2028387050589462625693412484128774),(590,28991823952),(592,30226724519030389771329550),(593,8120967193),(594,123157517369440),(595,143617366974359995321851920390),(598,981886983817388059),(604,136905372803291),(605,136903761952921),(606,3357699275819103510550),(607,62480652945560966867165760774480781391),(610,8301854571868054609943),(612,927843788288942102),(615,9150512881256066441231),(616,517972784979329043),(617,190221619118106),(618,9150593953743793422366),(619,85771570896924),(622,8043748803868984664179),(623,1657386792527863825),(626,102264245534751),(631,8892371094902586917021),(633,132504909906065),(637,11807276326700393390094),(638,32438814498830),(639,12322888965331752706065),(640,510075427069897516046136631318),(641,136349912072220),(642,270248416054075421),(643,43434400538649),(644,1657386792527716369),(645,1288077327485624345),(646,1116992772810612796),(647,136354542829727),(649,9150670557278186832060),(650,4169414573952711540767),(651,86445796998760756637524026),(652,2454436512343788666816305165557770),(653,1085492317383893107),(654,8855256894083166822423),(655,8523364152535823220878),(658,194620672491619),(659,194621209395299),(660,1288077325875011610),(661,129208120270962),(662,15705358563),(663,15436898419),(664,15705333875),(670,1080951332280336408),(677,8523328109441327415382),(678,9187518998982964994201),(679,247603725516224686323537100806),(681,1044962122311057585),(683,74961665939354409705390177),(688,1053969321498902735),(690,856725237389638850569405161502),(692,13282196226605859799080),(695,1058456975187476648),(699,66196436765371994835509262),(700,9150287688078612226075),(701,614089292400855664595276783768),(702,8855274924974552252467),(703,68457675951881792599830447052164530210),(704,9150670557827942711496),(705,594273484366372772735804112926),(708,166033839407118),(714,30226724428950700441182234),(715,15089774440959975768070),(716,71032730740470033236230158),(719,129207784546474),(724,269902968788123804504984715298),(725,1639371844329504812),(728,212942008510136900825406062598),(733,20106601917395091343382337914587594783),(734,1121528264315601077),(736,157783609909262),(737,1657386792527921232),(738,1657386792527921200),(739,136903627808882),(740,1657386792259289136),(741,247603725516224686324409581583),(742,1085494518420791410),(744,8671014676762847412338),(745,1472695771055865862),(746,8892393620597304860721),(749,8486484177386846404808),(750,1080966175620202557),(751,916141522391061676920597569591),(753,8670956116774760267930),(755,136903627546777),(756,134705409581170),(757,134704335839346),(758,1121515618656813170),(759,134155586912370),(760,134155586650226),(761,134154512908402),(762,124258908258418),(766,954876934013198478),(767,968390482211733654),(768,16712114290),(769,136905641074802),(770,136905640812658),(771,16443416690),(772,16443154546),(776,74962256307208068395270259),(779,972895731307823218),(780,1013428677844263113),(781,206724829847640),(782,247613398103517349159771635746),(786,8486470661086244921458),(789,616566683673594429379335077912),(790,579423646275164632415038210074),(791,2089335795017553646617967015976978),(792,968389382498361479),(794,50029859618835),(795,1612416774937829446),(796,544997684231667760),(797,569518308734706944349917405206),(798,9187514494833447780466),(799,50180425894266592825286160888082284578),(800,21475762236),(801,32987429421073),(802,175925820260397),(803,8486466158039661658246),(804,8892389116448660373618),(805,8265069143175872569366),(806,14315123789751604543522),(807,1085496718383587516),(808,8265123232001669980187),(809,15089887040847405711394),(810,3449143),(811,3481969),(812,3514655),(813,3547451),(814,413),(815,3318025),(816,936857584748593167),(817,3186959),(819,3481873),(820,156547503022194906266844687028191852904454),(821,2211005499581924213504224828604426),(823,5718927560397696524302),(824,69823436008529866393845783),(825,9150593984536695808058),(826,3514653),(827,2951834876848101343246),(828,3383583),(829,8486470661086043594866),(830,9187564036628304756881),(832,123314898163171308555829320),(833,3547423),(834,1117022462577901683),(835,14647165183078376472610),(836,14794739135668052885538),(837,69823103872524109310550047),(838,106394622792134997545066575),(839,819742553087410230),(840,50180425894264476946820392258879422498),(842,3186987),(845,1080984316354281584),(846,270248416456818714),(848,156546838469059099109592730127791410069514),(850,1282438506718238419706582565438009349387837466),(851,282280554095039643588122443794),(854,15200662114420499546160),(855,1292563332980850710),(856,3547447),(857,4665494005708967104870682232283214),(859,3383611),(860,32989308665882),(861,136351656935452),(862,65289927304997659861041304),(863,35364769950886800243654695),(864,247606446115881701997610811420),(865,614085967375191324306556330073),(866,62128917250121),(868,517972787932512298),(870,3547457),(871,75264635322574959376261330),(872,1625818158386462726),(873,573055446647536724749984978595671617896482),(874,3318087),(875,837755852621824016),(876,20267163662),(877,3318091),(879,80273610948709),(880,1085496714960543858),(881,711649014735487006),(882,3187019),(884,1035908187906162790),(885,708176661627978257237413388319),(886,299615645461887276137289482254),(887,3481935),(888,3514703),(890,9150639002934877700138),(892,136903896277145),(893,124257096343666),(895,3449175),(896,5301854234),(897,3514711),(898,63779392602162),(899,132505379938449),(900,436892599530545169),(901,8043600154838469697559),(902,11142914413086481104910),(903,136903291977842),(904,3514715),(905,199018785882147),(906,136903627735221),(908,66196141802114400809312278),(910,216193674915266574),(911,1080944184179867760),(913,1116972981198831736),(916,29922832695026112912244742),(917,491568),(918,3449191),(919,3481959),(920,67707889516604967866515487),(926,2973999),(927,1117016412377776156),(928,9187564045424532250829),(929,1085497266461343889),(934,1053922586415644778),(936,62129386938385),(937,981902925864427635),(938,950359589014364275),(941,3416435),(943,47832447049742),(944,4169401058206027399182),(949,74962256262186366174625850),(952,7969961830324536705174),(953,75264524583556574600618160),(956,8634085146068742004762),(957,1035947773277192231),(958,1121528263040491673),(959,420),(960,424),(961,98968060395688),(972,50031738830877),(979,1062978720179241074),(983,842271545871089778),(989,7583793169),(992,3579064714900986707990),(1004,3959816221),(1011,3579064711049407315990),(1014,9003029041347177382002),(1026,1121511768218574962),(1029,819735405792378934),(1031,837749804301860922),(1032,8043753311868605218931),(1034,911196410293036462894704099358),(1038,981864992377716826),(1043,1414162721943052317),(1045,508963939007725616),(1047,136904365981810),(1048,9187564043225643262066),(1055,136904701649097),(1062,9187564043226247241842),(1073,124259244089458),(1082,1058473471284658290),(1091,32438948806682),(1093,1080967826968477808),(1095,1666451723256750181),(1096,416),(1097,58830449360938),(1099,124259109585010),(1100,104580127014837963555684380),(1106,2080587798),(1112,1062978720179503218),(1117,8523377665534265466995),(1121,986407080079966322),(1124,972895729294139506),(1128,986399381619105906),(1129,9187519000082476769395),(1131,1639370194860736556),(1134,196819561537571),(1135,1777873),(1136,113813010628689),(1137,1067469673812541582),(1138,124259378307186),(1140,1040449725315760270),(1141,9150621011627119288416),(1142,118211795632242),(1143,189172077151043598),(1147,708176663915671796788658708502),(1148,770202407363797126),(1149,1058459725644046478),(1150,2941215),(1153,119311441690777),(1154,1010270902122921203043815292947),(1155,1585320401054597151),(1157,2892063),(1158,5301854230),(1161,53332220018736),(1163,9187460451637516640371),(1165,6510280784),(1166,1058472920589443186),(1167,8855148803293056737310),(1168,16711876722),(1169,539769061058762446553242501160),(1170,1058470171944542394),(1171,74962256293718162583183475),(1173,119311240405195),(1176,116562259992721),(1178,1360143716006101034),(1179,1058472920589369458),(1182,114363101986887),(1184,16644841631),(1185,136904835916001),(1186,1288079525166702606),(1187,986402131404865678),(1188,1360145915297792014),(1192,136355884990579),(1193,8043712770668483002454),(1194,9150670557277918281843),(1195,1085496717980704954),(1196,216195873938554894),(1197,1121495274805854322),(1198,16375980203),(1200,132506923630800),(1201,8855419042361449373723),(1202,1117021912754921587),(1203,517946396431958042),(1205,136904768675993),(1206,63779392733266),(1207,132506923581642),(1210,824242854582894678),(1211,3514721),(1213,1010267275345448851108805279782),(1214,8892168412026620747834),(1217,14315218391732058390562),(1219,3416379),(1220,136904365719666),(1221,1121528814138654798),(1222,1008886590141939808),(1224,1040449725382910154),(1226,1843400),(1227,3481903),(1229,71032472508611135775236211),(1231,3579060201952221806617),(1232,3579078221848289452046),(1233,65289927034731647728173070),(1234,56628540211214),(1235,3547439),(1236,8597218685024632193230),(1237,986407080079450226),(1238,986406530122899655),(1239,9150593984536427307062),(1240,1099002568590942322),(1241,136905573982361),(1242,136354475016247),(1243,136354475720800),(1245,8338874179505261527154),(1246,827014676003959742973000204302),(1247,10552519497145680912398),(1248,75264229273503114548084790),(1250,132506722181320),(1251,794704),(1254,3221569574),(1255,3416411),(1256,70730646958599258543751206),(1257,136905036890226),(1258,136905372737752),(1259,968388282987126926),(1260,136902889119858),(1261,136904768684146),(1262,355825057190371350),(1263,409860005374976025),(1266,1777761),(1267,7674777888648294695046),(1270,1035930179346415677),(1271,132506923434153),(1272,13208413754460270542886),(1274,50031738740750),(1276,8633787858466026315806),(1277,1035951071812124711),(1278,8634112177563386011744),(1279,129207314800782),(1280,132505111175335),(1281,1639371844329496620),(1282,8486340030308973068315),(1284,72543814295617704243101838),(1285,129206173802669),(1287,3449203),(1288,113812741693455),(1291,1058466322848489614),(1293,1360145915297710094),(1294,136355146186807),(1295,124256962101362),(1297,1630433370859987042),(1299,16644243511),(1300,1116994970223206443),(1301,1049465171377447046),(1302,123155973406774),(1303,123159999938588),(1304,132505379938511),(1305,1612345298024710199),(1306,129207784136843),(1308,129207784038539),(1310,132506923376816),(1312,72846488553444473883279498),(1313,132506923581610),(1314,8486470663288824971398),(1315,123709488226454),(1316,16712007794),(1318,1794248),(1319,986406529921523826),(1320,1121528813870252205),(1321,3481963),(1323,3416427),(1324,1085481323139809415),(1327,136905573957836),(1328,58827899101234),(1330,986406526230118514),(1331,128107534688406),(1332,124257364779122),(1333,113260302041103),(1335,1058466323049865370),(1336,16107307057),(1338,1040445326866129038),(1339,8560329700476840362167),(1340,136904768585927),(1342,1504245711217672223),(1343,23623114840),(1345,114363102093451),(1346,8892371094353368219762),(1347,216193674915266577),(1349,1085485721589465289),(1350,118211594494102),(1351,126458267345102),(1354,136904298930380),(1356,136905573966035),(1357,136904768684149),(1358,16711876713),(1359,75263639076759851607670918),(1361,233649442471950),(1362,428),(1363,66526963761232),(1364,1053941280395296874),(1365,936862535235256395),(1366,16711393394),(1368,986407080079573106),(1369,70730683825120790760251596),(1370,1058472918307479666),(1371,1058466322915647686),(1372,436899197472956447),(1373,819734300642762767),(1374,120410617782426),(1376,53332421484570),(1378,32989308600346),(1379,53330273763357),(1380,9150666050926625734753),(1381,1058470170803470504),(1383,1099007517198532722),(1384,7505387856700126030729720984199195),(1385,1121528813870252208),(1387,1121520564311597170),(1388,62128917241881),(1389,1040449725517127830),(1390,8338910223695174844530),(1392,129207784661197),(1393,129207784562893),(1394,86446830160559466014179434),(1396,1085494518957400233),(1397,1585333595798102089),(1398,86446239810705911780081742),(1399,50031738740758),(1401,1080990366620844071),(1402,16107307068),(1403,1288077325875011598),(1406,1121525515335155826),(1407,114363102478471),(1408,1058472919582482546),(1410,193521630584911),(1411,8486466158589753508040),(1413,136905574064343),(1414,436899196936085535),(1417,13208413754460270772294),(1418,136904701575337),(1419,1121523315976364201),(1422,131955220398129),(1423,1040455772629557383),(1425,1794261),(1426,129758143275051),(1427,11585037213481465954335),(1428,8671005660219488985293),(1429,9187559539076192723097),(1431,1558295503815794719),(1432,9150670554527864299720),(1433,136351924568119),(1434,136905573965977),(1435,1058466323049701515),(1436,1080987069696835665),(1438,202317723697232),(1439,100949475365906288218857546),(1441,1121528814205984976),(1442,1288072926217846801),(1444,1017933924591100018),(1446,569518312461471699435135221875),(1447,194073399123990),(1448,1040455772025569414),(1449,1121525511442636914),(1450,837767398367150230),(1451,136351925583930),(1452,10552519508142810456086),(1454,69823546729544850863652978),(1455,1121528813870252237),(1457,102264782405687),(1459,12322933991431280402446),(1460,109412029908202684592807978),(1461,1288079526509109279),(1462,1121528813870030962),(1463,118211594018951),(1466,193520556695629),(1467,136904768757913),(1468,837768498012176429),(1469,136354139668508),(1470,193522167455831),(1472,1638557),(1473,33853944681719847509622818),(1474,157235464626198),(1475,63228026216474),(1476,1441288232415395900),(1478,1085494518957662409),(1480,9187446939189165613191),(1481,1121523315976626377),(1482,8120967248),(1483,132506990485703),(1485,102266796187706),(1486,132506923434160),(1487,1058473471284396146),(1488,981904029939548275),(1490,168229171781655),(1492,13318999609771288756258),(1493,1121528812796502220),(1494,8892371093253520957623),(1495,8707921659766699933834),(1497,127008761258150),(1498,1085481323139833991),(1499,1058472916629209118),(1500,1062978719844090062),(1501,3579064711049407315982),(1503,1085496717242679497),(1504,7600878292671192621082),(1507,963870386419859479),(1508,58827831918618),(1510,66195551420748845068066905),(1512,1666466566462398514),(1515,16712007797),(1516,136905372664009),(1517,13651113095329265180691),(1518,1044962122311057576),(1520,12618090908207934595091),(1522,1414189110893436978),(1523,136903762043084),(1524,1121523315976560841),(1527,136354542641207),(1528,136905372786904),(1529,1017931725836279922),(1530,16712007861),(1532,16644489368),(1533,136905372663977),(1534,1085496717980942542),(1535,226506979418189),(1536,1639370192847331371),(1537,21475328048),(1541,708163969013848120577982390350),(1542,968387732626915470),(1543,136903896277207),(1545,13097638680886774136866),(1547,8486479672687237652682),(1549,1058470170803519626),(1550,270242368001851406),(1551,16711876821),(1552,136903694844104),(1553,136905641001160),(1554,127008291545287),(1555,136904835915995),(1556,124807254859944),(1557,136903560626290),(1558,58827899101210),(1559,6510206993),(1560,1058470171206344843),(1561,56628540162062),(1565,13208332681419566997559),(1566,14564286664),(1567,157232243326993),(1568,1058460275534053515),(1569,968391028141899890),(1573,1058460275534569670),(1575,132506923507916),(1581,70729761325728686972256298),(1582,517973337956999210),(1583,12765664862997775466522),(1584,70730646877534465519370282),(1586,1414162721406165018),(1587,968390482009923719),(1588,86446461225688986939031611),(1589,136905574113449),(1590,2040021),(1591,69521277926230652866912298),(1592,1116979029519302672),(1593,936862535436583047),(1594,9187564045973415370897),(1595,12322934001327489499150),(1596,9150593986729276547159),(1597,11142306355111057031182),(1599,16711950553),(1600,1085487371528036553),(1601,8523413693781327339702),(1602,16711876789),(1603,8670987641972487307402),(1605,136905574121681),(1606,15101206735),(1607,132505849700559),(1608,287),(1611,972895730905047175),(1613,819742553892372496),(1615,896339319089276680710371368990),(1616,108203325485551235583762470),(1617,136354542829713),(1618,968387729405624455),(1619,886435798775119776134854410298),(1620,8043600130098720235574),(1622,1747451634491203618),(1624,1819509228529131554),(1625,819754099772031030),(1626,136351925338170),(1627,123157785280570),(1628,120906233092572646318964786),(1630,8043708259925788049435),(1633,12617969311018801094687),(1634,7637771781922016583734),(1635,7600896314770914394139),(1636,517972784979566618),(1639,1288079523287638030),(1640,1121528809977520273),(1644,1843405),(1646,1117015867454496920),(1648,8855274911783164182555),(1649,1085496717980688557),(1650,8523413693780588937350),(1651,968388282986668167),(1655,1121528813064659058),(1656,1040455773166624934),(1657,1040449725651321031),(1658,8523413693780991590534),(1659,1058470171944542378),(1661,9003020034147788226716),(1663,8120967255),(1664,136355548889143),(1665,136355549462640),(1668,616566986015657720641381187614),(1669,11031603344631304355874),(1671,9150666047629634240600),(1678,119861130453138),(1679,129207784399021),(1680,1008919576832638991),(1681,1080977170870697999),(1682,9150566928848098377817),(1683,1504246261309030431),(1684,132506923630768),(1686,9150670554527931367533),(1687,85772108505116),(1689,8634112154473641828406),(1692,13577348635934797389872),(1693,1657391190910009447),(1694,1085494518957547689),(1697,1121528814205984944),(1698,136905036882101),(1700,1288061931101593614),(1701,794712),(1702,1121528812863619241),(1703,1121528809910419486),(1704,134156593750204),(1705,62129655521359),(1706,123155906232350),(1709,9187460452737296728210),(1710,1630362445917470779),(1712,492747478663925329136632426847865212829730),(1713,12281397278),(1714,8855364996965891448886),(1715,927841589400092687),(1720,1058466322848104590),(1721,13208337187767973437495),(1724,74962256293718157952106630),(1725,1062978719843827884),(1730,8671005660219421343883),(1733,13355924648408021327914),(1734,1080950781652107279),(1736,124806650757288),(1737,98967590600871),(1742,16711819465),(1745,120410617364555),(1748,119856431841329),(1750,1035941176207327271),(1754,9187564043226314096808),(1757,8265123242997524987979),(1759,1053944579600334891),(1760,963857191877664907),(1761,1008905284121591904),(1762,8855473096552094556231),(1764,8486322015906839584791),(1765,7896044219949998620695),(1766,963870386016215063),(1767,3357573160184251146254),(1768,1035926881885814886),(1771,1117019163639873575),(1773,481935191867383825),(1774,1085495067438088337),(1777,12322888959833657655327),(1779,6125540270295956658547411164413986),(1781,8855274878243026100282),(1782,196819494387753),(1783,136350046289950),(1785,136355146809450),(1786,1008919572671356943),(1787,355810761391726614),(1788,66526963753040),(1789,927827290380279867),(1797,7583784989),(1798,91284894117785883143143462),(1799,16712081633),(1801,1121530462667980952),(1802,1058466322915647503),(1805,113813010571345),(1807,1058466322915647623),(1811,8043618185727237677083),(1813,129206509478058),(1814,1085496716705767594),(1815,1657386792259280913),(1817,1121528812259319953),(1819,50180811265012609464716475012393287714),(1820,1085496718316142761),(1821,136904835915933),(1823,9187564043226247192749),(1826,1085462078800461854),(1827,129758144315435),(1828,9150638968851158327395),(1830,15975961310915394265102),(1831,891425031574052344718489354278),(1832,72846304000435343800713398),(1834,767614100285683726121861111835),(1837,1121531013564604623),(1838,503637843795665278203456558679590902759458),(1839,61479228978963046655695382347459690530),(1842,8634112156672665083962),(1844,1058470171474780360),(1845,1080987615895617552),(1847,299614436646806670544692674594),(1849,1085494517279621265),(1850,1085466478256726161),(1851,92487031332919954129707026),(1854,900823841806647468),(1855,11142315362309506523184),(1856,1085497268072161425),(1857,136351656837136),(1859,120410953367702),(1860,8855419025868774957083),(1861,432),(1863,136350045495326),(1864,136351656951838),(1866,119860593516682),(1868,14905446625006609326090),(1872,203417369329699),(1873,8043744286519219970071),(1875,12027736552154121953286),(1877,1085496718383448252),(1878,100065222246449),(1879,1117021362931564587),(1884,104576326557677776622018591),(1886,136353267761230),(1887,1116992775227015336),(1890,1080962878159519856),(1891,111829881506892948957519927),(1895,98967926169768),(1897,13208386729564038815799),(1899,9150666047630171045977),(1900,1080992565912535083),(1901,927843788423381007),(1903,1085496712611577990),(1904,708174246064032567532456902743),(1906,9150422813660022513722),(1907,9150593984536695742522),(1912,1085496717980680364),(1913,8671005666816961405067),(1914,981871590654828571),(1917,1022435325195247754),(1919,1058470170803527819),(1921,8523373161384681005198),(1927,74961481197161656525832312),(1932,119856968966234),(1938,136354073067610),(1939,282282671486287056044932120607),(1941,166033839439910),(1944,1058460275534078091),(1945,9150670554528199868616),(1948,75264524642109967430238414),(1951,282280554095039643588122443799),(1958,927827844632526872),(1961,8855419053355559501905),(1962,86446461225662594499076155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c44d8c791a95 0x30c3cd82c70f7a 0x206c0f585cd0076 0x46e08d88a7113a) (w 0x21840f5c3eb0831 0x214c43283fd90b2 0x7f41c882fc8acf 0x379c2d886e50723)) (q (w 0xbc44d386a10c9a 0x20416382c1058a 0x2bbc7458ac100f6 0x2224126823102ca) (w 0xe4c442887f1026 0x173e09e82a30a76 0x173c349c70110f9 0x7ac44d45cf827a))) (q (q (w 0x173c43d88a71146 0x19322e7c11b0ace 0x13412b86e5887a 0x27d457782f105de) (w 0x9c435c888708ea 0x22f441a884f119e 0x127c6a546fd827a 0x212c41688b90b76)) (q (w 0x3af405c811b0dfa 0x173c4db85cf16ae 0x8c22ddc5cf1e4a 0x1c0448685cf82d2) (w 0x203442988610dfb 0x1d6608d873b90b6 0x1b34320840f1bf5 0x22140b38e8b13ea)))) (q (q (q (w 0x1d6608d87590726 0x13d4256475d8b76 0x1d743b1c87b0e02 0xfe435645bb8b76) (w 0xd465a46ad84b2 0x23c0af806d0076 0x173c40683c10a76 0xea2e7c80d10b6)) (q (w 0x1b403d81770d42 0x22940b6875d81b6 0x14ec55286590b9e 0x173e406885b0782) (w 0x1d96245822d1dcd 0x173e43085cf10b1 0x32d23b7c0c30f25 0x173c272c4e50316))) (q (q (w 0x173e2dd811b10ae 0x28241fc806d1775 0x1dd624588b30f52 0x5dc47483a11df5) (w 0x27d43ae8aee8eef 0x1d7609e83c10a76 0x16ea3bbc777124d 0x2fa345c5cf0d16)) (q (w 0x248c45080bf889e 0xfd40fe83dd07b6 0xb146f38bff07c2 0x8c4126841900da) (w 0x269c32082f105de 0x14ec745865d0d9a 0x206c2e782a30b76 0x46c45188a7113a))))) (q (q (q (q (w 0x36322ddc68b1136 0x27d43c2c3990312 0x1cfc3d4478f82ce 0x61c78c473f85e6) (w 0x1b3432082f30fb6 0x1e5645188a71d16 0x46c2e785bb0d16 0x173e03689f48b77)) (q (w 0x16ee2dd868b1e49 0x1a2e4fa806d0069 0x46c4b187011109 0xfac2bf85c88f63) (w 0x22241c988648aff 0xe4c05c88588f6f 0x1b6c1c8843a8f7f 0xb1417881ab0d22))) (q (q (w 0x594126807b0582 0x27d47458ac1134e 0x204c4298cbd10fa 0x59c3db87bf10fe) (w 0x229a1c8c2a30a76 0xe4444d8f530832 0xe4405c89b68723 0xe4475e811b0f62)) (q (w 0x1d641c8c11b0f62 0x1e9a1c8c3910ec6 0x379c1b281f30b46 0x1b1c32082f105de) (w 0x19fc33c8657132e 0x19e612682a30a76 0x1fa40c48ddb0f51 0x3abc16d46db85e6)))) (q (q (q (w 0x1ade32086c70d6e 0x1b6e09e88cb0db6 0x7bc06d845f0f8d 0x2e7c3f3899f159e) (w 0x3b5c198891d0c0e 0xf7c47181cb0076 0x22c42b783e111d2 0xe846188a391602)) (q (w 0x14ac55a8b1f0e3e 0x75a0f7c8af0176 0x231c5e48c2d02ea 0x2184416896303de) (w 0x352a0bac2a30a76 0x30020ebc8590eca 0x379c1b78ac10e8a 0x22f441a88b306ca))) (q (q (w 0x5941788295049a 0x19743a78e8b134e 0x109c0cd82dc83df 0xfd430d81930d4e) (w 0x2b041c0849307c2 0x1db438b8e8b0cb6 0x22a42a741938cba 0xb140c9c193103e)) (q (w 0xbdc01d80eb03de 0x1b4040807b01b6 0x27d4577829505e2 0x14ec0eb813d02ca) (w 0xbbc00041ef8546 0x9344e681dd05e2 0x196c7578641164e 0x232c74586cd134e)))))) (q (q (q (q (q (w 0x6151853b117a 0x5dc01d80eb0325 0xb14178806d01b6 0x20403d8aef0582) (w 0x40b2824d09fa 0x5d40f781d7027a 0xe4415185bb0236 0x5d63c788608003)) (q (w 0x172a0c9c4e50001 0x7be3538bc91052 0x109e29a85370b89 0x43401d80eb03de) (w 0xb14178806d0e9e 0x13f432e8aef0582 0x4f436d8165049a 0x402a81750326))) (q (q (w 0xe4415185bb0236 0xf6c05f89228003 0xf841f883f507ba 0xb0416282f100da) (w 0x59412684fd0832 0x379a05fc8a3114e 0xbbc126817583fa 0x1b344d3864105e2)) (q (w 0x117e45081939d16 0xe44151853b017e 0x228c42b889d1036 0x226a05fc11b0002) (w 0x442b80bf0f2a 0x2fe5ab80018236 0x8c07c82f71dad 0x22bc42589bb05a6)))) (q (q (q (w 0x41c8811b0176 0x4f42dd852b00aa 0xb4c57740bb817e 0x2fc2dd8001109e) (w 0x46e0c28e8281f3 0xaec32e87310d5a 0x402a89b717f2 0x2ee2dd80f90176)) (q (w 0x1b406d80f30a95 0x3e642789f515de 0x26da169c68b17f1 0xb4c01d82f79572) (w 0xb4e05f80010722 0x11a2086c5cf0219 0x1f4457782f301d6 0x211440484f51092))) (q (q (w 0x4f415d82c1058a 0xb4c07c810d0076 0x41c880bb017e 0x1e4a000c0011e4a) (w 0x2ee4298859185e 0x4e409a801f038d 0x1b640478aa50de2 0x91c1248e8b134e)) (q (w 0x1ea43cf83c70e02 0x13f4125879d0f2e 0x22443ad80bb14d6 0x1614265853b02ce) (w 0x3a04526401f8002 0x7e000801f0b5a 0x13f205dc2450631 0x7c2b340bf94d6))))) (q (q (q (q (w 0x4363a7857e81f3 0x20d429d82f10cba 0x25dc58241c7919e 0x71c169c6410d96) (w 0x71e467824d119e 0x438081670229 0x7c0e381eb003e 0x17e45ed411581f2)) (q (w 0xdbc19988a5015e 0x1d6c32686530882 0xfd4040807b05e2 0x224416082c507e2) (w 0x71e20c823102ca 0x37ea1c8c4eb0fad 0x71c444454b89d6 0x454442887f1026))) (q (q (w 0x1bf207cc0f9003e 0x45645788a9103e 0x21f22a7c2bb1085 0x7c07c856f822a) (w 0x3e60a68000803f 0x1bcc63b414d803e 0x9342cc80470706 0x216c0b38edb0aff)) (q (w 0x53443083eb101a 0x166600f852b10b2 0x186c36c84411305 0x924123876d134e) (w 0x13f432e8e8b01e2 0x124c04381170e02 0x233c1f5857e822f 0x15fe04388bd106a)))) (q (q (q (w 0xea2ddc86316b9 0x2b8449b85bb022e 0x14ac2bf80010a56 0x15fe0a68599003e) (w 0x95c03e808308e1 0x166623a808f04a6 0x16ee36386450219 0x4562bf814d0229)) (q (w 0x1cac1638f4d1bf5 0x21f444484191672 0x3e44298885049a 0x290200fc01f022a) (w 0x1641ce85ad191e 0x45600f800101f3 0x53603683e10cdd 0x264424584b50bc6))) (q (q (w 0x15ec116834d0eee 0x266c78744b5873a 0x2b1c03687e9128e 0x1641ce824d0462) (w 0x233c4328835117a 0x7c000857b9166 0x1b4470457f822a 0x203443082310832)) (q (w 0x5344cd45cf90b6 0x1c434d844b1c3e 0x3852038c059073a 0x93420c84fd07c2) (w 0xec24985cf00e2 0x4542bf839d096a 0x2632038c001003e 0x251c4cd87dd028a))))))) (q (q (q (q (q (q (w 0x8c40b2806d05e6 0x216440f88a9115e 0x1641ce811500e2 0x642038c001003e) (w 0xea0a2c06d0836 0xe74073814d99fe 0x1c408a857b136e 0x7c1ec8001003e)) (q (w 0x1384000401f8002 0xf5a00fc01f00e3 0x3b9a073c343080a 0x21646a58a4d171a) (w 0x21c6fd41158a62 0x176412284fd0e56 0x29345c6856d06da 0x7c00081150a62))) (q (q (w 0x338458287dc822b 0x6460b387010256 0x1f5c6638dfb0b29 0x64443f881310fa) (w 0x159c0b3865d0e2e 0x45600084eb022a 0x213c3f48271104d 0xbcc35b419190ca)) (q (w 0x214a202c8650256 0x71c44243fd87fa 0x8c2225c87f1026 0x309420a44b59a42) (w 0x12243d484158816 0x232c4328835117a 0x42988e8b134e 0x26c0d0457b803e)))) (q (q (q (w 0x26e58f805919e2 0x26c01d8cff0af5 0x400f8531022a 0x122420a879c8343) (w 0x22b4454881f134e 0x429881d70342 0x68600f81151d16 0x53411682bb00cd)) (q (w 0x4542bd81a1136e 0x2194757863e8343 0x75e14a88bd106a 0x68408a89270825) (w 0x5d220ac01f0a62 0x33fc456881f1152 0xa540eb841505e2 0x2c7c34d824d02ca))) (q (q (w 0x402c853b0546 0x249c74589a70076 0x7c29881150342 0x196c275819083af) (w 0x33fc4db41919d16 0x249c01d81d70322 0x7c29880010342 0x2eb45264115822a)) (q (w 0x4ac5bd41a1887e 0x2224432870103af 0x3bec56d44158002 0x26e02c843f0136) (w 0x1644036873d1435 0x15541c183dd0376 0xd0c2b680d30806 0x15242ea84fc81a7))))) (q (q (q (q (w 0x35741eb806d0b46 0xe0c52b840b07b6 0x30c44988910f52 0x20d445e85211d5e) (w 0xf5e00f88cb10ca 0x1645a48b1f0e45 0x233c2028b7a8aab 0x420a855507ae)) (q (w 0xb621ebc01f022a 0x2dec16cc12b05e6 0xf5c42788650002 0x10164f2822c87af) (w 0x10565bd82d9109d 0x45400081a10ce5 0x3b6c021455590b2 0x1dac4298167087e))) (q (q (w 0x21642aa886107d6 0x1556000811510a6 0x68608a81a10001 0x331c2bdcdfb1859) (w 0x7c0b381171106 0x15540d0803b09d6 0x28ba0d0c00107ae 0x1656380857f8256)) (q (w 0x155400081a110fa 0x338418b8d488343 0xfac41688b90fca 0xc5e0b380870086) (w 0x22140fe824d0d39 0xc5c4418cc71bf6 0x173e21f84eb02ce 0x7f41268e3702c9)))) (q (q (q (w 0x204c4418885134e 0xec08b8e8b10fe 0x7c000853b0b9e 0x15541eb81150546) (w 0x59c25a41178342 0x15ba25ac8a9103e 0x293208bc1a1022e 0x2a1472841a19ce6)) (q (w 0x15a1a3c347149e 0x45c0a685558576 0x173e000811507ae 0x216442182d9145d) (w 0x45e08b80010b9e 0x26e000809b0299 0x1f740fe812b18c9 0x4745865b09d6))) (q (q (w 0x26c42c801f115a 0x608a83d7022e 0x26e0cc8f2b1059 0xf5c08ac4050299) (w 0xf5c000854f022e 0x1bf4467400180e2 0x1c645e88351112 0x59c0b7840f0991)) (q (w 0x32b208bcaa50cb2 0x5b427d86d90882 0x13260c487e287af 0x15ea2e7c7791135) (w 0x36ec62f457b8e02 0x11f43f145d59136 0x178e45088ad1052 0xbf4009836f0e89)))))) (q (q (q (q (q (w 0xe2406f826303ca 0x217c41c8e6516ea 0x2034429886510b2 0x196432e871710ae) (w 0x2dac44145f9954a 0x186e55286591142 0x30603980c11699 0x121406081210bb5)) (q (w 0x226c137887c8243 0x1c44242841b0242 0x3045224121954a 0x168c6378c608183) (w 0x2e8454681fd0b02 0x246c1f080c1000e 0x19442e740c18916 0x2d6406d81210182))) (q (q (w 0x2ff455286590c36 0x59c2ab40c18a5e 0x48432885d48243 0xec55287110c36) (w 0x304000852f17fa 0x389c1e240c18002 0x3044208843107a 0x22443888a570bf2)) (q (w 0x42978bfd154a 0xbcc28240c18b7e 0x429789548243 0x2ac25185b084df) (w 0x11ac486870100a6 0x399413186730026 0x219442c885f1072 0x14621e2c80d10a6)))) (q (q (q (w 0x1f7c1238a1b0626 0x4e427e87e30fd2 0x1c040438a050256 0x3a2c4d3800102ce) (w 0x220c663857a8947 0xf14251850582ce 0x304275800104de 0x228404380268183)) (q (w 0x3af47aa8b0d113e 0x2a9432c82a31666 0x1aea013c00102ce 0x2ccc27582d90546) (w 0x9e060826f004e 0x30642b84ad09a5 0x2ed458381ed0751 0x30c3c9840b043a))) (q (q (w 0x203442d8263000a 0x288c2c043c590ca 0x102c10e8bb5160e 0x216c13180c30f26) (w 0x128e42f8865101a 0x2e6a28cca8b1499 0x39944488a570946 0x9c000886510b2)) (q (w 0xbf422e44a384de 0x27d400c88930b16 0x11ac193445d95de 0x150436180b706ce) (w 0x28c4198891b089e 0xe341ed83df07c2 0x1cb452b845d0706 0x2244560806d0032))))) (q (q (q (q (w 0x27d457785230efe 0x229c46288cb027a 0x40b388bd106a 0x37e401d40b78b7e) (w 0xf6c1ef83e1069e 0x1452c8b310752 0x25146d484fc864f 0x1964193806d011a)) (q (w 0x405b8263154a 0xd9e251826f004e 0xf6c2058ddb0f39 0x1c440368b2f0706) (w 0x226c4568aa513ea 0xf6c1f08b94889f 0x2b0452b845d0706 0x34cc04c806d1122))) (q (q (w 0xd9c4208e271092 0x40b3844f016e 0x128c13780270b7e 0x196c1388b2686cf) (w 0xaec05b444f9d16 0x128c1b3826f004e 0x194466488ac816f 0x128c1378367016e)) (q (w 0x232c7578892816f 0xcc400e81da86cf 0x4041ef87350dce 0x3ac036804f06de) (w 0x75c452816d01e2 0x16fc1c185190076 0x20d445e84cb0782 0x1dfc3968aa50cb2)))) (q (q (q (w 0x2314465852306ce 0x2ed4526401d8002 0x20a413180c30f46 0x16c20edc849116e) (w 0x11ac1318013058e 0x120c20d8ad086cf 0x36c1b380671a66 0x26b41ee806d02de)) (q (w 0x4e409a8b231462 0x1dfc5078aa50cb2 0x63413143678e26 0xb1c13a85b088bb) (w 0x8041ab88270907 0x1b422e8d331126 0xd9c452816d0032 0x196c552865908d6))) (q (q (w 0xea100c7131d16 0x1c5c100835796fa 0xd5a0edc1db0cba 0x1c5c0ed83830a32) (w 0x224452b82bb0cba 0x128c05b801d0002 0x72200ec02704de 0x16aa0e4c5190706)) (q (w 0x224c17883af0e92 0x7f46168d5d0876 0x16fc0e4803b01d6 0x224452b881f115a) (w 0x2a9432c816d114a 0x2dc00e89fd0afe 0x4013826f0946 0x41c046845c803b)))))))) (q (q (q (q (q (q (q (w 0x1e4c2b3841316ae 0x2164430865d0d5a 0x9e00e800110ca 0x59c65e81eb12c5) (w 0x2dc380844a816f 0x41e00e8071016f 0x31a20e4c2a30635 0x2a9432c8167020e)) (q (w 0x76e0758668820f 0xb520f5c18d1591 0x259c074804d06de 0x76c01d81eb109e) (w 0x4f44fa801900da 0x22f441a88a711ee 0x2a9432c8e8b02ce 0x13741ab41eb8782))) (q (q (w 0x80632e871704c6 0x34ec17782f11cdd 0x389c4258ac1062a 0x211c42288091082) (w 0xaec000865d0e9e 0x7ae00081eb0402 0xeb44a882a10565 0xcc44f881650376)) (q (w 0x1cb432e874f181a 0xec2a7806d0efe 0x27d457780db170e 0x194445988ab115e) (w 0x408381eb1136 0x9e0138585003a 0x41e297892500e1 0x14bc492801d0acd)))) (q (q (q (w 0x16c20f5c001004e 0xf5c09c8135057e 0x4c4868d230e02 0x1b1c0b382a304c6) (w 0x269c55286590cba 0x22e441688851d16 0x1a3418d820188d6 0x432e8717110a)) (q (w 0x21fc40981c68543 0xa840e3c41907d6 0x7ac00e8027020e 0x9c29789250002) (w 0x742b741078002 0x48451741eb820e 0x7ac1ce85a103e6 0x4297810710b2))) (q (q (w 0x2dc1fe4027804e 0x155a05bc01d00e2 0x740b38ac909ba 0x213a05bc0b70002) (w 0x41e45388cb089e 0x2c9c03d82f70905 0x210404c8aef0036 0x59c42488471012)) (q (w 0x2d5c0838e8b0cb6 0xaec0008027016e 0x9c05b8b57020e 0xbbc13a84208133) (w 0x594593807b0b4e 0x22bc4fa8ca11a76 0x216445488b31156 0x1d3c04c889b115a))))) (q (q (q (q (w 0x196c3bf872d0cba 0x400e80271d16 0x159c10081088133 0x159c03881c700e2) (w 0x7418d801d0002 0x19ac44940b78002 0xb04162807b0476 0x8c469d8ca102ca)) (q (w 0x217c430885d1cca 0x1d3c42d880d10ca 0x43bf872d0cba 0xbbc6f6866a820f) (w 0x594449858d00f6 0x233c75782310a46 0x22f441a88c51196 0xe62084c77f0e5a))) (q (q (w 0x20940ba41c789d6 0x221a0bac8bf116a 0x11041b78c0104ea 0x14dc329864d0e96) (w 0x5d42ad8d3b11ba 0x13f45ff82c500f6 0x59412682ef05e2 0x4c0838109038e)) (q (w 0x19743a782a31592 0x3a2c4d3877f0e5a 0x40b3889114ae 0x211a083c3c10996) (w 0x1ec33541098576 0x71e0df889305de 0x36fc18a82311a76 0x21244228d331942)))) (q (q (q (w 0x237432e83c10e9e 0x1dfc39681090ab6 0x64468182bb0002 0x9c05b810716ae) (w 0x2de04c84cb003a 0x34ec0fe81c702c9 0x12d41e0865d0e9e 0x22bc2bf8ca102da)) (q (w 0x216440f88b31156 0x132c05b89fd115a 0x1dfc32c872d0132 0x400e8027154a) (w 0x9e2108448803b 0x298409c813504d6 0x20d445e8eaf185a 0x13d43f440999196))) (q (q (w 0x290c0f98121016f 0x280c44941078a5e 0x1da422982cd0b1a 0xbbc17886530e96) (w 0x1632084c77f141e 0x2640c8c1f9043e 0x22f46f681090e56 0x232c29185bf106a)) (q (w 0x41c3bf872d118a 0x744488a5710ca 0xbcc05b40998002 0x48a05bc16510ca) (w 0x5b44498019009e 0x9d416782cd114a 0x194c0d5876908a6 0x2a9432c82ef05e2)))))) (q (q (q (q (q (w 0x233a027c77f141e 0x26600e8099016e 0x61c03b84e1137d 0x3c1a0803a80ef) (w 0x26540b08857095a 0x1dc429840709c2 0x19640c3818b0f26 0x3e65a8aa50e22)) (q (w 0x7203bc18b0edd 0xdfa007c26f001e 0x13f403a829f030e 0xbcc00e82c70626) (w 0x148c0fe8d60816f 0x1f8c3f087cf0fbe 0x3c05b8098820f 0x71e1a98120816f))) (q (q (w 0x19642df8247020e 0xb14160872b154a 0x41c27a801c820f 0x224452b800f016e) (w 0x3e13780990002 0x34e42e482230109 0x156c16082c50626 0x2de272801c810b)) (q (w 0x17743e787df0109 0xb1c12687c6820f 0x1f9412c837e83d7 0x2a9432c81c683f3) (w 0x71c0c381f8838f 0x34ba0e3c72b03d6 0x30c3c441eb89ea 0x7ac3e787df0316)))) (q (q (q (w 0x71c17981eb030e 0x3c04c801d016e 0x762d285c2801f 0x1ae4056826b08d1) (w 0xe945d74099914a 0x25f427980cd0e86 0x98c00280c30f26 0x16b415d86e11072)) (q (w 0x3b9205bc80d10b6 0x258c6a586ad0dae 0x197443284ad016e 0x71e27a8858816f) (w 0x3da05bc4ad016e 0x52c5ac8de30cda 0xa8c1318013074e 0xc1c55286f10cb2))) (q (q (w 0x203442d88530712 0x4dc09d885d10ca 0x2e6a07bc00110ae 0x443280f7078a) (w 0x325c13140f790be 0x2c144298b57026f 0x258c6a5848b1dce 0x1c5c432851101ee)) (q (w 0x400780b70cba 0xdda05bc4ad038e 0x25d418e8c430692 0x126c24f8d250076) (w 0x4c2208d4b0926 0x227440d8263000a 0x4f445382bb1c4e 0x624061879a8027))))) (q (q (q (q (w 0x1614042816481ef 0x19420e3c65d0e9e 0x206c44e801301ee 0x425680b7027a) (w 0x2f3453f4013801e 0x2de32e871704c6 0x4432800f1736 0x3dc270885881ef)) (q (w 0x7ae51883dc81ef 0xd5a0fccbcd1a95 0x197438b80b70aaa 0x8042708a2e8403) (w 0x75c095800f0002 0x1f02009c01301ee 0x124c1f5876102d2 0x352c245813683af))) (q (q (w 0x4dc5238858826f 0x219445280db023e 0x33fc03b8858826f 0x59c09b803b1b96) (w 0x2194452880d10b6 0x4009800f16ae 0x24c44eb832e80ef 0x8063808888826f)) (q (w 0x1cc76f8a311505 0x313c4648c9704a2 0xd0479940738416 0x14b44318a3100c2) (w 0x87e30c899480c3 0x82c0398c4f1166 0x1fa2039c20100c2 0x62c459847d030a)))) (q (q (q (w 0x30c07287a90f96 0x22f4039803b114a 0x1dd2039c8a7106a 0x10d41a788cf18ce) (w 0x144456481d3192e 0x17cc30480d88403 0x110c08588ed018a 0x3cc40ac87230506)) (q (w 0x62c204818919ce 0x22f40b380c30f52 0x1c410088b3106a 0x1cfc34e40c580e6) (w 0x3144658eaf1bb6 0x1c410088b3049a 0x31603988cf114e 0x108421885271bd9))) (q (q (w 0x10ec17782f10e4a 0x1614126816500f6 0x1dfc3968835117a 0x221a06cce8b134e) (w 0x232c56e8a2904ca 0x231400380d90a5a 0x3ac45389f50032 0x1ea2003c03b114a)) (q (w 0x2b24459818b0186 0x229407287cb000e 0x1cc46780c50076 0x11c2003c835117a) (w 0x11d403e825704a6 0x1bc21e82d480e7 0x1f2c63888a51d16 0x27d416c89df0fd2))))))) (q (q (q (q (q (q (w 0x20d44538007109e 0x4c0078001117a 0x2b4013400780ee 0x2f2403d82ef05e2) (w 0x204c0b681fd185a 0x1964440888310fe 0x31655288a50e02 0x6bc0c58ab910f9)) (q (w 0x1c0432c887b15da 0x59c08f803b154a 0x3b7c1b1832e81b3 0x313c4648c9704a2) (w 0x16020acc0610416 0x98c1c08a5907c2 0x1f0c0c587a08403 0xdc433042519156))) (q (q (w 0x101c27689611e66 0xdc42c042538f3a 0x102c4b083dd04af 0x1b42d6820104a6) (w 0x94e19382628403 0x61c0fe812109ad 0x4863ce87a30f0e 0x28ac56e8e750bb1)) (q (w 0xf6c1d480050016 0x48420583b303da 0x80429686fb04a6 0x3940b680c900da) (w 0x2a9445287170cb2 0x3640ac803b0cba 0x2bac12a40d982ce 0x1f442189af1582)))) (q (q (q (w 0x202441e818b066a 0x14a45e08dc9108a 0x47c01d8ea3178e 0x1c0c32e871702ce) (w 0x2a9432c816d0032 0x400780d9114a 0x313c181832e82b3 0x184606820b0682)) (q (w 0x1be03782168403 0x85e2d6825712c1 0x94e0c58b7d1085 0x2114404806f0f22) (w 0xec5e3852901d6 0x1b400c81590402 0x1c5c32c80db02da 0x197455288a50d8e))) (q (q (w 0x3c000816701b2 0x21fc409808481b3 0x348c38086411102 0x19743a786c702ce) (w 0x1614648816d02b3 0x1c06c8001018a 0x1172062c01300ee 0x2a9432c816d00da)) (q (w 0x400380c5029a 0xfec62042018026 0x63402088af0e3e 0x207c45481c68083) (w 0x1044ca818d9156 0x1060368c0d0682 0x3cfa0e3c785115d 0xbbc1788257858a))))) (q (q (q (q (w 0x22b445481651792 0x1040e38a470546 0x1bc735404181b6 0x20b445c88af1dc2) (w 0x13d408341c782ce 0x3240b2825105e6 0x1b1c2c281c7031a 0x39400c865d0e9e)) (q (w 0x5b4020803b01d6 0x22940b38aa50cb2 0x7bc29b8d3a820f 0xbbc17882c502ea) (w 0x71c0c6c165049a 0x10401d80eb020e 0x269c0b680190402 0x2294363874f0cb2))) (q (q (w 0xa8c32e8aa51d16 0x364007800102ce 0x3140098077000e 0x1f0c62181368083) (w 0x211c3d080e311f6 0x2b8c103410781b6 0x1ab40838b130a42 0x303419883411a06)) (q (w 0x1b43bf872d0cba 0x36c552865902da 0x95c4434107914a 0x36fc42282ef05e2) (w 0x3c08382bb062a 0x31403b800701b2 0x4c0008041114a 0x210a03bc007029a)))) (q (q (q (w 0x5b415d8abb1946 0x10403b8aa50cb2 0x2582003c0070026 0x3cca020cbfd0c6e) (w 0x1a03bc60718e6 0x2efc2c040c581ee 0x10fc74340d98b5a 0x62c5be887c81ef)) (q (w 0x29ac07b803b035e 0x196406d888902da 0x2a9445287010e2e 0x115a083c1670cba) (w 0x16421f81d3034a 0x1aac73b41379692 0x6be21d8bc9185a 0x2dc0e3c8351196))) (q (q (w 0x3ac552865902da 0x14b409b803b114a 0x69205bc2a301f2 0x1de2fa85ef00ee) (w 0x3ccc1a284e11319 0x102c1ee80770872 0x32403680b70242 0x229432c80e502da)) (q (w 0x2d2409b803b154a 0x41c02c80f90a5a 0x16140ac8070816f 0x1c6552865902da) (w 0x3e645280db01ed 0x343c23d8387167d 0x1f40c5814b1166 0x232c46784cf0f96)))))) (q (q (q (q (q (w 0x22f441a88c51112 0xfa400e8332820f 0x12fc0a58497091e 0x23ac40f88ad008a) (w 0x22a443e88af1156 0x2b24270852d131a 0x37d200ec52d1692 0x41c00e81f909c2)) (q (w 0x19743b6874f00e2 0x5b400c87030de2 0x3ac0728aa50cb2 0x229405b80f90076) (w 0x11603689fe803b 0x231a038c2a3038d 0x1c40c6882d035e 0xec075801d008a))) (q (q (w 0x19644d3816d01f2 0x2a9474588a50e9e 0x31415180b70cba 0x1c009800f0002) (w 0x1bc05288428003 0x3ac422880919fe 0x3dc01d8bc70a52 0x1c0b38b57082a)) (q (w 0x36c32e86c7001e 0x2a9432c816d0032 0x60098001114a 0xea003c41701b1) (w 0x10fc003400f8746 0x4e4818770800f 0x760b581250e31 0x3aaa022c4b1043d)))) (q (q (q (w 0x91439582ed1b3a 0x15ac037c9611a52 0x182c38340718002 0xcba052c9611916) (w 0x2d7a05bcbe703c2 0x45c980b70776 0x31679c8bf0816f 0x29445698a0104bd)) (q (w 0x14c405b80c481ef 0x5c2038c00100e2 0x15ac528825d17ea 0xdb425481e0816f) (w 0x2de2b580b70e0e 0x276c07b82331389 0x15ac3008c8b0ad6 0xfe6a6803e81ef))) (q (q (w 0x2d5207cc6050c41 0x1c407b41078bd2 0x3e40b840f78002 0x1c42b58a5104ba) (w 0x20c207cc0f70002 0x3dc07c870708c2 0x3932038c00100e2 0x3a2c5388a6b0716)) (q (w 0x1c459c81670ab2 0x11a07bc0010c4e 0x1e7207cc9a70db2 0x196443e8651168a) (w 0x3dc2458aa51236 0xf9a07bc0711672 0x258c442882d1172 0x3d343eb41219ea6))))) (q (q (q (q (w 0xfac42982d913be 0x63a090cf530242 0x42b881671702 0x3dc0908d650a9a) (w 0x300207bc00100e2 0xafc2e286870e8e 0x256402387570586 0xc41088d21049a)) (q (w 0x59c642854d1b86 0x207c42c85730ab2 0xc645786511152 0x16644fa801900e5) (w 0xf9401880739086 0x22a443e889b115e 0x407b8859103e 0x2ae439d403180e2))) (q (q (w 0x48601d8f5301ef 0x216443e8b6b1135 0xc455286590242 0x352c2b7403180e2) (w 0xc603880310916 0x21f444d8073115d 0x1ce42c881f1152 0x189c2458d4b18d1)) (q (w 0x2a9432c81670e76 0xc603880010062 0x21843da833f055d 0x486043885b101a) (w 0xf341988c1f1021 0x4845b5867f0dde 0x1534235853b1342 0x14544514121810e)))) (q (q (q (w 0x486090881b113a 0x484442824d1055 0x391c6e74121953a 0x19dc12685b50706) (w 0x19444578dc30c5a 0x348442c887d1136 0x59c58a8c850242 0x258c6918bba8243)) (q (w 0x1d2c600413782ce 0x204c3dc811d1bce 0x3e476d808700f6 0x2cf429a82950446) (w 0x4dc12680650c82 0x195c5ac8be70756 0x1c6c36689a70d06 0x122c0b389070e42))) (q (q (w 0x16cc592411d896e 0x18b433b824d1b9e 0x19444578d2117ce 0x47442c887d1136) (w 0xa8c29d81670242 0x32f43528668823b 0x11b46938ea110f6 0x1bc40b3891b08de)) (q (w 0x3c43bf8a0f111e 0x2a9432c8b5901d6 0x14ec08e856f0076 0x4744e38072823b) (w 0xc603880010062 0xea039cdeb10a5 0x1cc08ec11f1572 0x19e445641219ea6))))))))) (q (q (q (q (q (q (q (q (w 0x226c4578b6b1e4e 0x216440f88a910fa 0x127209bc2a30a76 0x218476d824d01f2) (w 0x228a0acc16710b6 0x19742dd411d823a 0xec55c881b10f6 0x56408e824d023e)) (q (w 0x14ec30981370242 0x3e08f800e823b 0x35947a98073027a 0x194400788428243) (w 0x3c09089c6801f 0x40388031023a 0xc619c8a7c801f 0x37c0f2874506de))) (q (q (w 0x19643788a5716ea 0xe2444882fd0e2e 0x399442f865d154a 0x1c6406885d10a6) (w 0x295c6f681090131 0x1dfc44885230e5a 0x220443f88131106 0x1c0404cc0010c26)) (q (w 0x16fc5fe8071027a 0x10442f40718a5e 0x1dfc1f083890e5a 0x3b6c19a89c706f2) (w 0x2ae40b3885d10a6 0x3c038811f0076 0x9ac1e38b828083 0x3a2c32d8be51aba)))) (q (q (q (w 0x37b4084872b0322 0x184c5fe88a10a46 0x227440d88570b7e 0x1dfc396852f10f6) (w 0x44488a57113e 0x2762038c041001e 0x1ef432c89bf09f2 0x18ec0728aa5010e)) (q (w 0x37e43d811f0076 0x17642d78575066d 0x4d4210411d8bae 0x42c33d41218272) (w 0x10403880de8217 0x1cea007c001001e 0xbc42e540418726 0x190415f80dd0586))) (q (q (w 0x27d4363877d0f72 0x2214409865d15de 0x439d804110fe 0x3dc01d4041801e) (w 0x228a020c00f0082 0x206c44e887b0dfa 0x1a4a007c00f0082 0x3e140800f0ca2)) (q (w 0x258412283e10941 0x15ac406885b1a52 0x1060b38edb0002 0x1c62988b931499) (w 0x1040008531018a 0x33bc63581708083 0x40208b6d0c02 0x29da020c00f0e76))))) (q (q (q (q (w 0x349c48383310916 0x73a06fc6f30e42 0x9141f080df134e 0x21c2d68d2912c2) (w 0x312038c56b00e2 0x3162b5806f0a62 0x1c6000800f00e2 0x31406fcc0f01ad)) (q (w 0x1c6000800f00e2 0x40078c0f0c4d 0x316000800f184e 0x29c43e381850731) (w 0x243427d850b013e 0x19743638167010e 0x269c55286f10cb2 0x1c4020803b1d16))) (q (q (w 0x1902062c0c50e02 0x221432e86c70a96 0x3c03880c501ef 0x15c452440418082) (w 0x3c0208001149a 0x1c6547867c8083 0x378c078859708f5 0x914038803b1a96)) (q (w 0x11c1e380ab0f26 0x3b6c380890d0186 0x3a2c406885b02ce 0x442e8aa50de2) (w 0x3bc411280cc80e3 0x2f62062c9571486 0x4de0008a4d0966 0x13ac6a587df08f5)))) (q (q (q (w 0x4e41be8299027b 0xf1c32c872d0256 0xec552877f0e02 0x1c60388087026e) (w 0x3a09bc47b1a95 0x2302038c04100e2 0x38424c41598dfa 0x92412388b90f8e)) (q (w 0x243436c84fd049a 0x269c59580870e02 0x1c439d80011d16 0x27c04740e18082) (w 0x4da04fcaa50de2 0x27c078840d1172 0x19641e3808f02da 0xf1c09b409f954a))) (q (q (w 0x1f40a580b91172 0xcd45f0809f0106 0x56203ecaa50e06 0x1cb41be807d116a) (w 0x1cec070803b0efe 0x2038c04100e2 0x3d34663407d81be 0x59c047816d01ca)) (q (w 0x30c3cb8aa50cb2 0x192a041c81310fe 0x314245809902d2 0x2204297800101ae) (w 0xec04185bf10a6 0x214c07b800f00fa 0x1c6020800f00e2 0x25f408e852d105d)))))) (q (q (q (q (q (w 0x21841f083ed0f26 0x10fc40285770086 0x372c27389d88087 0x2174021803b0012) (w 0x21c2658167101a 0x180460783088013 0xcc44614043887e 0x36c0888a9f13ba)) (q (w 0x136c5328abd0706 0x2e4203ec43f02ce 0xc5c0a4869b09d2 0x18f42bb807d0086) (w 0x24043843f0216 0x10341e3813c80fb 0x1cb409580f106fa 0xec3bf8701121a))) (q (q (w 0x104000800900fa 0x652004c00f00e2 0x1f621f8601181e 0x130c11740998002) (w 0x2b5c6688a4d12b6 0x74406b852d0a0a 0x30c3cb800110a6 0x1c404c881310fe)) (q (w 0x1060208009001e 0x2660b28aad1bf5 0x10444288530002 0x2162004c0710012) (w 0x24007887d0b2a 0x29429880b68013 0x24140400f8ad6 0x1d3c1c2872a8083)))) (q (q (q (w 0x156431540718cba 0x67c41285430572 0x27e3bf872d0332 0x1214243843319e5) (w 0x2e60e68d92816f 0x246a06fc1a70899 0x386156808f1422 0x147a00ec90b0039)) (q (w 0x2cd2078c22d0952 0x2d3c78140f78c06 0x8b4245846114fe 0x42e21f8adb01b6) (w 0xe745be84930039 0x15b469e85d0803b 0x3ec08180de8223 0x3ee2fb870481bf))) (q (q (w 0x1b12088c52b0221 0x9e40b6411d893e 0x229432c80ad0522 0x4ae5528bc9185a) (w 0xcea09ec52f0189 0x3cc07780e90ba6 0x9cc13480d08293 0x195404782ab0102)) (q (w 0xa3c13d41598efe 0x12c0e180810556 0x84c0918e98831b 0x5a461989a500a2) (w 0x4a028c0e901de 0xcbc1a089030902 0x63e57188630027 0x1ac40b5818d02dd))))) (q (q (q (q (w 0x2e5c55b416b8d06 0x5be6478a4d0b5a 0x9ac14d84cd05b9 0x13420c8ce8b0cb6) (w 0x6440d5842108a2 0x31742c885a7071a 0x295c40488451a66 0x211c0e281bf1122)) (q (w 0x26bc1f0803e832b 0x210c6a589c70916 0x3c648b80f0833f 0x6be4c48287105d) (w 0x179420d8da31125 0x28ca0e3c77f141e 0x69c6bc41cd9b8a 0x2460488d84839f))) (q (q (w 0x30820a3c425028d 0x3b1c29541d38ae2 0x8b400641e18a42 0x3a3a0f7c48b092a) (w 0x5e451341f98002 0x2242d184de8403 0x1340f986630b36 0x24d415581f50032)) (q (w 0xf0412681c3134a 0x269c32e874f04e2 0x233c4628e8b0d62 0x21944598835117a) (w 0x72429780010576 0x1432044c52f12aa 0x5e43f482f302fe 0x2ccc0fc82a3144e)))) (q (q (q (w 0x3620e4c2bb119e 0x138c003843f0e0e 0x1cac1768512800f 0x34a44b082450806) (w 0x1dfc39685430ab2 0x1c08f4207918a 0x1cb461d800d000f 0x87e44482a30efe)) (q (w 0xaec4628dd7040e 0x31429080890546 0x85c1ee40898392 0x85e6218012840f) (w 0x44038bef0111 0x307c00940898576 0x2f444d4422597ce 0x47a117c6270c46))) (q (q (w 0xeec594407d80fa 0x95e04084308467 0x7ec0cd80f50861 0x9660e189350556) (w 0x96212ec6b31155 0xa8c1884269859a 0x9be5f38c2084d7 0x1341e44279922e)) (q (w 0x203442e89a5126a 0x9644128e5c84f7 0xa5413d827105e2 0x269c1268165056e) (w 0x1dfc5078e8b0d62 0x3444780bd04b3 0x14bc4928ae304f2 0x283c30985850546))))))) (q (q (q (q (q (q (w 0x33ea140c0890efe 0x18040b282ed155a 0x5cc2e380bd050f 0x2f41198c2a817b) (w 0x2f6044826b0502 0xa4629c85330bc1 0x235c3a3809f0d0d 0x171429b82230762)) (q (w 0xa8c31585590716 0xa54126865d0e9e 0x22d46b9887e813f 0x27c00682590a6a) (w 0xa8c15c8165056e 0x27e3bf872d0c26 0xdba14cc4b7045d 0xa6400681fb01ea))) (q (q (w 0x7d403f82b90f8e 0x2bcc442857d0556 0x20b445c88c110c2 0x1ac44d382a3013e) (w 0x1fe3bf8a0f1d16 0x30ac17685b313a5 0x734460409f82ca 0x148403e800d013e)) (q (w 0xa8c05e807f05c6 0x2243bf872d0b0a 0xadc15a827a80fb 0x216c430824d02ca) (w 0x8ba03fce8b134e 0xa8c12c800d095e 0x1dfc50782910c26 0xa0403f8271041a)))) (q (q (q (w 0x22403e858504d6 0x336454a892080ff 0x22403e807f017b 0x1c142ac8a9a80fb) (w 0x1214198841b0a8a 0x1ac415580db090e 0x12dc3bf872d1d16 0x29ba0e6c00d00ff)) (q (w 0x14a40928d71028a 0xf04571898a828b 0xf04105898a841b 0xa5415b82688417) (w 0x1ac44d3872b126a 0x10940d6422f9d16 0x4f403e41ad90ae 0x1cac122828a827b))) (q (q (w 0x16b430089d305da 0x1f609e808900fa 0xadc15a82f10da5 0x233c044c1650efe) (w 0x161415d8835117a 0x2ccc138807d0a76 0xad41238e5c827b 0xc143f48ac7056e)) (q (w 0x1974363853b0b0a 0x9c43bf8a0f0522 0x2ccc15d88b3106a 0x2e22134c13d00fa) (w 0xc143f482f30306 0x197436382bb100e 0x7c15182691666 0xd9200fc13d00fa))))) (q (q (q (q (w 0x1d3c5ff82f10b52 0x22f441a865d062a 0xadc15a88cf049a 0x161415d88651166) (w 0x7c29580c50a76 0x15209ec2a300fa 0x7c03e813d09c2 0x182c2a48810803f)) (q (w 0x4f625b89b312d6 0x189a134c4bb1909 0x2b8c127427b984e 0x182c22d86ce8503) (w 0xa2e5f388bb065e 0x74e25d81d30c4d 0x7c03e89e504f5 0xae40e987b484f7))) (q (q (w 0x178214cc07d003e 0x9ba14dc27117ae 0x234c1408bb90b66 0xa7e12685c48503) (w 0x228c134851d028d 0x2f742ac829f1d8a 0x9a632e874f0546 0x15cc150ca790aa1)) (q (w 0x9a41388298855b 0x35ec2d982ad0b46 0xa8c006807d003e 0x15c4611895c84d3) (w 0x2b2c5ee859b076e 0x9a40db81b30b6a 0x7c03e82a30502 0x2794642426984f6)))) (q (q (q (w 0x2f9c45d826e8503 0xae409e87b484df 0x18ca159c01f00fa 0x9c42f085f71cfa) (w 0x9bc19485b30566 0x7c3bf8a0f0502 0x282a137c52100fa 0x17dc3678633187a)) (q (w 0x9c42f285e10836 0x16d414582b30652 0x1f43bf826f141e 0x25b2137c521003e) (w 0xa6c42b842517ae 0x283c1408d910ae6 0x9bc00685210efe 0x9ec134801f00fa))) (q (q (w 0x206c72f429b8546 0x14ec2c2827103c2 0xad4329813683c3 0x203414c82b70756) (w 0x1dfc507888f03c2 0x3400f861300fa 0x9bc14d82110546 0x22209bc27b04d2)) (q (w 0x207c45488af04e2 0x14ec2c2813710b2 0x22600f807d0c26 0xd5409e891b0949) (w 0x193c5d784e7000a 0x354495848b189e 0x182c72d8bf11b3a 0x2941f08c8b04be)))))) (q (q (q (q (q (w 0x942d68d2912c2 0xa8c044856b018a 0x177a002c07d003e 0x2652044c77f141e) (w 0x187a052cd931766 0xab4052860d1286 0x2f72052c4f1152a 0x29605281b31286)) (q (w 0x22206ac4e10009 0x26542b8861f0bee 0x148454a828b001a 0x1f400f8005014a) (w 0x1427880d50546 0x1cc1268070800b 0x1ce406886110a6 0x59415b82b507a1))) (q (q (w 0x1f457e801e8113 0xcba002c0050546 0x2e005810f190e 0x32e200fc2bd1181) (w 0x1f6068868904e6 0x1c3479582150036 0x156c2af8641056a 0x329c42f88610386)) (q (w 0x203442d885d1cca 0x269c32e86c70546 0x1dfc507872d1d16 0x70c0e640a5800a) (w 0x231c45f87c504b2 0x283c13882910546 0x184c002877f014a 0x1415d82b91196)))) (q (q (q (w 0x29841898e7e81ab 0x13ac3bd410f84e2 0x3cac0d581c108a2 0x43c46089ed056e) (w 0x298404d82ef05e2 0xa4406a81fd1992 0x269c15180a504e2 0x2963bf8a0f1d16)) (q (w 0x194a04dc19b0135 0x11ec6428b1516f2 0x320c0068d4b0916 0x216c406853b00e6) (w 0x2d5c0e983ab065a 0x1cc0c0885880e7 0xaec15c82b50f6a 0x29429882a3056e))) (q (q (w 0x1aea039c26b000a 0xc541798bf902f2 0x22446340d58546 0x1dfc50782710522) (w 0x22674589a70136 0xdbc05980fb0c65 0xd940e0804b0b46 0xadc79589490c9a)) (q (w 0xa4432e874f049a 0x269c04d877f141e 0xbb466481fd1d16 0x9c453082f105de) (w 0x352c0f7853c8097 0x2214113803681f7 0x12c45787e501f6 0x2240fe8a6105e6))))) (q (q (q (q (w 0x14ec15180d50c26 0xde1388e8b134e 0x3404025c2bb0095 0x1f9206ac2a31be6) (w 0x298402582f302fa 0xdc06a86130112 0x9ac00280a50a76 0x16f201bc07304e2)) (q (w 0x12e4c481af053a 0x1ce01b80050546 0x14b414984c116c5 0x1401b8b3300e6) (w 0xd341da824e8113 0x3dc2738cfa814b 0xbb43da8aad13b2 0x35630081650572))) (q (q (w 0xbb44e985a31aa5 0x35459940f785a6 0x320a06ac861006e 0x93c116832d0126) (w 0x22604480d48127 0x1e41f785870795 0x289a06ac2270a12 0x93421b40fb82fe)) (q (w 0x3a2c4d382bb143a 0x19aa09bcd01000a 0x2f2437a805308a2 0x1c9c0e082a50372) (w 0x16ec79583650356 0x3abc15a82f10ca6 0x37cc15b88bd1166 0x26c12682bb02ca)))) (q (q (q (w 0x1974745874f134e 0x22401b80050546 0xa8c68181370a76 0x5941768218826f) (w 0xad417a413d9856 0xebc4e982ed0e56 0x3b646ae85910b46 0x295c04d813d118e)) (q (w 0x24c7458891134e 0xdc15180890622 0x4dc039852d0a42 0x3dc3fa4093800a) (w 0x1f720d9c7fb1006 0x26417980f7155a 0x2794190409982ca 0x3b644428d8b1146))) (q (q (w 0x295c04c88c7115e 0xdc04480931122 0x4dc039852d0a42 0x31fc1494089800a) (w 0xcf2039c0730a5a 0x1ca049c70f0836 0x140e48089006e 0x1ce27584ee806f)) (q (w 0x10dc12580fb0f51 0x3a2c4d388cb03f2 0x7e2044c0050576 0x68445340998402) (w 0xbcc3cc82451712 0x22404c87e9158e 0x22cc757865d0d8e 0x1415182bb10ca)))))))) (q (q (q (q (q (w 0x61c5134089806e 0x2e240c58a268133 0x1b1c04c87e905e6 0x22415d88650cba) (w 0x27940ad40898546 0x56c2458cb68133 0x86438a8c2a81f7 0x4de4c481af053a)) (q (w 0x24d20d0cba90ad1 0x111a0dcc1f7048e 0x184c01b85bf1cca 0x283c396885b101a) (w 0x3a2c4d381b90efe 0x1442f885d0112 0x18044f286228393 0x72604481c903c3))) (q (q (w 0x2c540e98be708c5 0x79c6da85530b6e 0x10c08f41e78ad6 0x15ac06381e68087) (w 0xa8c42c81c9018f 0x7260448037000a 0x43c13f81cd0f89 0x1ac44d382a30386)) (q (w 0x4220e6c2711d16 0xbc40e088250e52 0x298409a81391caa 0x73445f81fd1792) (w 0x3a2c35889a70c26 0x9c4148889114ae 0xb5a09cc77f141e 0x7ec117836f0626)))) (q (q (q (w 0x7d403f800d01ea 0x43c15588290f8a 0x1ac44d382a30386 0x9c41488e8b0cb6) (w 0x1fe15c877f141e 0x1f0c530817913d9 0x4e46a7807f117e 0x9c415a82b9056e)) (q (w 0x72401285bf000a 0x14b409b8089006e 0x31c04480050546 0x22401b80050546) (w 0x2247078036800b 0x2fa45264005800a 0x245c4ca40378a62 0x22641f899480ff))) (q (q (w 0x1eaa063c7411315 0x1d3c04240f59a92 0x326a087c3150cba 0x1f440c088430d5a) (w 0xc5432e82f317f2 0x20e4425884f0fde 0x247a09cc001000a 0x1f340c387fb030a)) (q (w 0x93431c87d91bde 0x200c40387f10ffe 0x4e609c830f0002 0x40c3c1871bdd) (w 0x92c0c5878a8383 0xbcc1638c030f5a 0x1fc440381c10f9a 0x706000865d0d8e))))) (q (q (q (w 0xec6fc83e1040d 0x143f7880708ba 0x409c81c10ff6 0x14bc08386328393) (w 0x1cac06285ad05da 0x234017878b0496 0x1fec13181c9005a 0x1fbc40381390382)) (q (w 0x163a016c001000a 0xf8457f83831a5a 0x117452c803b1bf2 0x1fec131889114ae) (w 0x1fbc40381390382 0xb440081fd000a 0x86a017c0010fe2 0xb4017806d011a))) (w 0x269c0e087fb04c6 0x143f788071d16 0x2d8002 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(2,1523767),(3,614091105937186063475258540146),(4,1008919578712399903),(5,616565172294882412767007105138),(6,14362787926),(7,9187564043224971616371),(8,657604719695413264),(9,968390482010407065),(10,16175014064),(11,3033037474736217297269997036726999103628779534),(13,517972787932028935),(14,581898014790249665552722419734),(15,8855491124144945102947),(17,14161666199),(18,16174653495),(19,145657968880994446161649843402404968677386),(20,136903090692231),(21,1040418382992457758),(22,1117019165318135966),(24,12322888955435275247623),(25,1058472920454586482),(26,1040449725315358862),(27,9187532518028452946035),(28,45199106591100377962499118894051065862),(29,14362820694),(31,9187564043225643221106),(32,123159128260639),(33,1121528812796493938),(34,123709488226457),(35,15975330754185769771022),(37,75264487762132616812609650),(39,19940752678827553204054194858502668319),(40,262474420308425724203454652439),(41,58830448975883),(42,1058472921126355058),(43,986406528108871734),(44,14698537099),(45,1080982120619196528),(47,47756739275831660381601822),(48,614091105900292572029304561778),(49,1288079523287515147),(50,508963939007791184),(51,119309226369078),(52,50033080918045),(53,9150670557276709978227),(55,136905372819688),(56,297139765346468063436345835554),(57,1085494517682323613),(59,337600155644457797560260334780218801733746),(62,33798563564536711057407633580128467764726517219334),(63,9187491978484712595571),(65,7600896275733016731662),(66,911160443089524823708710445090),(68,16711999713),(69,11437499269896189689875),(71,2080555022),(72,8671005660219421483147),(73,9187280252119097729046),(75,1085496716839846064),(76,136905372590177),(77,20268843043),(78,8265109703064537874528),(79,1121525514193748081),(81,127008760782983),(82,1121523315238363278),(84,1121528812796190873),(90,916177787583101432530488442964),(91,8523382169133892862102),(92,1040430481513177223),(93,100067437043743),(94,16711950450),(95,7600770206278256820255),(96,104580127014836858540998687),(97,54977863344145),(98,132506923581626),(99,9187564045424532250702),(100,157232243359761),(101,1080987615492989040),(102,132506923270320),(103,1085482420772519966),(104,32342455257716895141478406),(105,596756922039493366207522234410),(106,111233499189736339107602449),(107,136905372663886),(108,74962293205222907535048912),(111,8523364149783419871370),(112,571990866776062484439521026070),(115,1040445326933696657),(120,75264155648675650097758323),(122,86443952171176564405501966),(123,1121458986962133071),(124,1950113617454293006),(125,9187564039376748363834),(126,1657439569421631536),(128,1787947744971800582),(130,1116992772809941007),(131,74055082110966301847634034),(132,492748808054210104164257477494990757494818),(133,69823546725036846612226079),(134,8356649896469834682729152039452706),(135,5030631847935060661167373981351970),(136,8892389116447519326322),(137,1085496717980836020),(138,1040445325859299425),(139,1013423178338525206),(141,1116992773683355664),(142,66528037576777),(143,119861197521010),(144,255045873415228714428810911771),(145,1823976541990764550),(149,34458333727990772433936410),(151,120411087626393),(152,1035947225468428422),(155,1121520564512931954),(158,136903559889009),(160,9187564045975429062872),(161,127008291610823),(162,708172734943746079446115213343),(163,9186996512698122256406),(164,193140409412957761349448032266),(165,1841990940500246534),(166,117660227412065),(167,120410953367575),(170,1085497266796888209),(171,131952066560054),(172,2332742053813523996023376488685590),(173,136905372664015),(175,2332729673507765141262236760924182),(176,1053962173532463302),(177,5760451942346519605664357233696794),(178,925756),(181,130870426294835065087320086),(182,157232243359758),(183,132506923524303),(184,9187564043223227007144),(185,1058466323385409650),(186,6125867125758188055375005291511852),(187,1040449725315334286),(195,1117016413250494494),(198,6287829258592954823230600203386895),(199,8670987646370667765874),(200,34760565327021164353462314),(201,34156102466767189562540066),(202,318542514434560526362806688835797975908391),(203,80273610948643),(207,72846304036467438078804022),(208,2434166482744992814041768730624034),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,111234457600773039487164461),(213,14905419600110310195234),(214,8043618148895813091386),(215,9187496464489939107954),(216,99515601338502),(217,75264487717085623543021598),(218,74962293205223455478489203),(220,1360145918250639405),(224,136354542862494),(227,66194370739048437453832234),(231,9150666051473898553478),(232,1121528814138777714),(233,136904701477017),(235,299615645240526346702414929947),(237,156547503022194906266844687028191852945414),(238,20267221033),(240,16711041121),(242,901329760518984575620118863948),(243,1121528813870399670),(245,1085484072321990798),(246,1117025214175772877),(248,69520835506141546326319119),(257,10994736881380184383498),(259,74962293205222907065262222),(261,1121528814138679482),(262,1121528814138835151),(263,70729835063185730297741448),(267,7933032308978427805810),(268,136902956515442),(270,1085485721588998279),(271,337600155745879753329999159786299139571767),(272,284758551601791832739608313890),(274,1121514518608445593),(275,166031557738513),(276,129206643695786),(278,127008090284239),(280,508961735756210190),(281,1058472370632253645),(295,1121523315238363340),(296,1035883995830878224),(297,106392187430060663352516662),(298,465522895143708307142464802077541291606022),(299,411077715827796721407591144832127819989007),(302,4665508871870656543343112790663246),(304,1121528813870309583),(307,1121528812863414350),(310,1013396238022090776),(315,11289668611578869784594),(316,9187460451637516664947),(318,62871780058454819286016022),(320,16711589985),(321,100617327632498),(322,102816350888050),(323,9187487474884883136625),(324,465521978768795551508016021619),(328,203417369485362),(329,1121523315909525618),(331,123159933690012),(335,202317723697256),(336,1121523866068074700),(343,279804675603051018358033235996),(344,517972787932479526),(369,1121525514999611506),(371,1824012830304206920),(378,490934144315301922),(386,792356587435848599388837314675),(394,136355549462588),(396,100060860121119),(397,1117024664419942582),(399,8523328107241766830103),(400,1121523315506872434),(413,12027664488512367419398),(419,596756922482278332102608339058),(421,1747458235386396716),(428,1035947225669755014),(434,7464223873909382567507512227364898),(436,14943150779228225789974),(437,1085496718316462287),(439,1751918947952836614),(441,8855446074959027961910),(442,1085496717980688523),(453,62129386946608),(455,12175256455500821782538),(456,120410348306460),(460,1080966175754780784),(461,1085496717511073962),(463,517972787999858726),(467,1769933346462318598),(474,113813212414094),(478,14942272545964605792262),(481,1121523313493368946),(483,6510207053),(487,1072090532096617398152890556458),(489,8671010155020405497970),(490,4169450606049607680042),(492,8671010166567828144242),(505,131953677172766),(507,119310971953294),(511,75264155635160452833616006),(512,2332739578539458077771506561695778),(514,127008023109729),(519,1013423176460509199),(520,3247018815222519611406),(524,66528037576784),(526,1103514415360909520),(527,75264524637605818181296335),(528,31133529438102815655477258),(529,1085494518890553458),(531,202317723639856),(534,1085496717980950733),(535,972895723119173658),(536,50180385232885341968700090921890496518),(541,1823976542863245327),(542,14351814606019314769930),(543,120410953375858),(545,118211661160562),(546,120410684416114),(547,503677388429974213412066381604505008832546),(553,112443752355270242096021554),(555,1017933926738837618),(559,4746623623267537295317268473233442),(562,8671010166567827783815),(569,1540279456911474710),(571,1540278906820018198),(575,1837523630058758169),(580,1950113616514768913),(594,123157517369440),(595,143617366974359995321851920390),(604,136905372803291),(605,136903761952921),(606,3357699275819103510550),(610,8301854571868054609943),(612,1053966017594474524),(617,190221619118106),(618,9150593953743793422366),(638,32438814498830),(639,12322888965331752706065),(640,510075427069897516046136631318),(641,136349912072220),(643,43434400538649),(645,1288077327485624345),(647,136354542829727),(649,9150670557278186832060),(651,86445796998760756637524026),(653,1085492317383893107),(658,194620672491619),(659,194621209395299),(660,1288077325875011610),(661,129208120270962),(662,15705358563),(663,15436898419),(664,15705333875),(682,986406528108929138),(688,1053969321498902735),(690,856725237389638850569405161502),(700,9150287688078612226075),(703,8265127686120791072795),(704,9150670557827942711496),(705,594273484366372772735804112926),(708,166033839407118),(719,129207784546474),(728,212942008510136900825406062598),(734,1121528264315601077),(736,157783609909262),(738,1657386792527921200),(739,136903627808882),(742,1085494518420791410),(750,1080966175620202557),(753,579423646274939423846635626527),(755,136903627546777),(757,134704335839346),(758,1121515618656813170),(760,134155586650226),(766,954876934013198478),(767,968390482211733654),(768,16712114290),(776,74962256307208068395270259),(779,972895731307823218),(782,247613398103517349159771635746),(786,8486470661086244921458),(791,2089335795017553646617967015976978),(792,968389382498361479),(794,50029859618835),(796,544997684231667760),(799,50180425894266592825286160888082284578),(800,21475762236),(801,32987429421073),(803,8486466158039661658246),(804,8892389116448660373618),(806,14315123789751604543522),(808,8265123232001669980187),(809,15089887040847405711394),(810,3449143),(811,3481969),(812,3514655),(814,413),(815,3318025),(819,3481873),(820,156547503022194906266844687028191852904454),(824,69823436008529866393845783),(826,3514653),(832,123314898163171308555829320),(833,3547423),(834,1117022462577901683),(839,819742553087410230),(840,50180425894264476946820392258879422498),(842,3186987),(845,1080984316354281584),(848,156546838469059099109592730127791410069514),(855,1292563332980850710),(856,3547447),(857,4665494005708967104870682232283214),(861,136351656935452),(862,65289927304997659861041304),(863,35364769950886800243654695),(864,247606446115881701997610811420),(868,517972787932512298),(870,3547457),(872,1625818158386462726),(874,3318087),(876,20267163662),(879,80273610948709),(880,1085496714960543858),(881,711649014735487006),(882,2028377149487147582856308617043978),(884,1035908187906162790),(885,708176661627978257237413388319),(886,299615645461887276137289482254),(887,3481935),(888,3514703),(892,136903896277145),(895,3449175),(896,5301854234),(897,3514711),(898,63779392602162),(900,436892599530545169),(901,8043600154838469697559),(903,136903291977842),(904,3514715),(910,216193674915266574),(911,1080944184179867760),(916,29922832695026112912244742),(917,491568),(918,3449191),(919,3481959),(925,1080977172749303839),(929,1085497266461343889),(934,1053922586415644778),(936,62129386938385),(937,981902925864427635),(938,950359589014364275),(941,3416435),(942,38385657297625856647136282735362195487),(943,47832447049742),(953,75264524583556574600618160),(959,420),(960,424),(961,98968060395688),(983,842271545871089778),(989,7583793169),(1004,3959816221),(1014,9003029041347177382002),(1029,819735405792378934),(1031,837749804301860922),(1034,911196410293036462894704099358),(1038,981864992377716826),(1047,136904365981810),(1062,9187564043226247241842),(1073,124259244089458),(1082,1058473471284658290),(1091,32438948806682),(1093,1080967826968477808),(1095,1666451723256750181),(1096,416),(1097,58830449360938),(1099,124259109585010),(1100,104580127014837963555684380),(1106,2080587798),(1128,986399381619105906),(1131,1639370194860736556),(1135,1777873),(1137,1067469673812541582),(1138,124259378307186),(1142,118211795632242),(1143,189172077151043598),(1148,770202407363797126),(1149,1058459725644046478),(1150,2941215),(1153,119311441690777),(1154,1010270902122921203043815292947),(1158,5301854230),(1161,53332220018736),(1168,16711876722),(1170,1058470171944542394),(1171,74962256293718162583183475),(1176,116562259992721),(1178,1360143716006101034),(1182,114363101986887),(1184,16644841631),(1193,8043712770668483002454),(1194,9150670557277918281843),(1196,216195873938554894),(1197,1121495274805854322),(1200,132506923630800),(1201,8855419042361449373723),(1202,1117021912754921587),(1205,136904768675993),(1207,132506923581642),(1211,3514721),(1213,1010267275345448851108805279782),(1219,3416379),(1220,136904365719666),(1221,1121528814138654798),(1224,1040449725382910154),(1227,3481903),(1232,3579078221848289452046),(1233,65289927034731647728173070),(1234,56628540211214),(1235,3547439),(1237,986407080079450226),(1239,9150593984536427307062),(1240,1099002568590942322),(1241,136905573982361),(1242,136354475016247),(1243,136354475720800),(1246,827014676003959742973000204302),(1247,10552519497145680912398),(1248,75264229273503114548084790),(1250,132506722181320),(1251,794704),(1254,3221569574),(1255,3416411),(1256,70730646958599258543751206),(1257,136905036890226),(1258,136905372737752),(1267,7674777888648294695046),(1270,1035930179346415677),(1271,132506923434153),(1276,8633787858466026315806),(1277,1035951071812124711),(1287,3449203),(1291,1058466322848489614),(1294,136355146186807),(1295,124256962101362),(1299,16644243511),(1302,123155973406774),(1304,132505379938511),(1305,1612345298024710199),(1306,129207784136843),(1310,132506923376816),(1313,132506923581610),(1316,16712007794),(1318,1794248),(1320,1121528813870252205),(1321,3481963),(1323,3416427),(1327,136905573957836),(1328,58827899101234),(1330,986406526230118514),(1331,128107534688406),(1332,124257364779122),(1333,113260302041103),(1336,16107307057),(1338,1040445326866129038),(1340,136904768585927),(1342,1504245711217672223),(1343,23623114840),(1345,114363102093451),(1347,216193674915266577),(1354,136904298930380),(1356,136905573966035),(1358,16711876713),(1361,233649442471950),(1362,428),(1363,66526963761232),(1364,1053941280395296874),(1365,936862535235256395),(1368,986407080079573106),(1369,70730683825120790760251596),(1373,819734300642762767),(1378,32989308600346),(1379,53330273763357),(1381,1058470170803470504),(1385,1121528813870252208),(1387,1121520564311597170),(1388,62128917241881),(1389,1040449725517127830),(1390,8338910223695174844530),(1393,129207784562893),(1394,86446830160559466014179434),(1396,1085494518957400233),(1397,1585333595798102089),(1401,1080990366620844071),(1402,16107307068),(1403,1288077325875011598),(1406,1121525515335155826),(1413,136905574064343),(1417,13208413754460270772294),(1418,136904701575337),(1419,1121523315976364201),(1422,131955220398129),(1425,1794261),(1429,9187559539076192723097),(1435,1058466323049701515),(1441,1121528814205984976),(1444,1017933924591100018),(1448,1040455772025569414),(1449,1121525511442636914),(1459,12322933991431280402446),(1460,109412029908202684592807978),(1461,1288079526509109279),(1462,1121528813870030962),(1463,118211594018951),(1467,136904768757913),(1472,1638557),(1473,33853944681719847509622818),(1474,157235464626198),(1476,1441288232415395900),(1482,8120967248),(1483,132506990485703),(1486,132506923434160),(1490,168229171781655),(1493,1121528812796502220),(1497,127008761258150),(1499,1058472916629209118),(1501,3579064711049407315982),(1507,963870386419859479),(1508,58827831918618),(1520,12618090908207934595091),(1524,1121523315976560841),(1528,136905372786904),(1529,1017931725836279922),(1532,16644489368),(1533,136905372663977),(1534,1085496717980942542),(1535,226506979418189),(1536,1639370192847331371),(1537,21475328048),(1541,708163969013848120577982390350),(1543,136903896277207),(1545,13097638680886774136866),(1547,8486479672687237652682),(1549,1058470170803519626),(1550,270242368001851406),(1551,16711876821),(1552,136903694844104),(1556,124807254859944),(1557,136903560626290),(1558,58827899101210),(1561,56628540162062),(1567,157232243326993),(1573,1058460275534569670),(1581,70729761325728686972256298),(1582,517973337956999210),(1583,12765664862997775466522),(1589,136905574113449),(1590,2040021),(1594,9187564045973415370897),(1597,11142306355111057031182),(1600,1085487371528036553),(1605,136905574121681),(1606,15101206735),(1615,896339319089276680710371368990),(1616,108203325485551235583762470),(1618,968387729405624455),(1620,8043600130098720235574),(1622,1747451634491203618),(1624,1819509228529131554),(1625,819754099772031030),(1626,136351925338170),(1633,12617969311018801094687),(1634,7637771781922016583734),(1639,1288079523287638030),(1640,1121528809977520273),(1646,1117015867454496920),(1649,1085496717980688557),(1650,8523413693780588937350),(1656,1040455773166624934),(1658,8523413693780991590534),(1659,1058470171944542378),(1663,8120967255),(1665,136355549462640),(1668,616566986015657720641381187614),(1669,11031603344631304355874),(1678,119861130453138),(1679,129207784399021),(1680,1008919576832638991),(1681,1080977170870697999),(1689,8634112154473641828406),(1693,1657391190910009447),(1697,1121528814205984944),(1698,136905036882101),(1701,794712),(1703,1121528809910419486),(1704,134156593750204),(1706,123155906232350),(1709,9187460452737296728210),(1710,1630362445917470779),(1713,12281397278),(1714,8855364996965891448886),(1715,927841589400092687),(1720,1058466322848104590),(1734,1080950781652107279),(1737,98967590600871),(1742,16711819465),(1750,1035941176207327271),(1759,1053944579600334891),(1760,963857191877664907),(1762,8855473096552094556231),(1766,963870386016215063),(1768,1035926881885814886),(1771,1117019163639873575),(1773,481935191867383825),(1774,1085495067438088337),(1782,196819494387753),(1783,136350046289950),(1785,136355146809450),(1787,355810761391726614),(1789,927827290380279867),(1797,7583784989),(1798,91284894117785883143143462),(1799,16712081633),(1801,1121530462667980952),(1805,113813010571345),(1813,129206509478058),(1814,1085496716705767594),(1815,1657386792259280913),(1817,1121528812259319953),(1820,1085496718316142761),(1821,136904835915933),(1823,9187564043226247192749),(1826,1085462078800461854),(1828,9150638968851158327395),(1830,15975961310915394265102),(1831,891425031574052344718489354278),(1834,767614100285683726121861111835),(1838,503637843795665278203456558679590902759458),(1842,8634112156672665083962),(1844,1058470171474780360),(1857,136351656837136),(1860,8855419025868774957083),(1861,432),(1864,136351656951838),(1866,119860593516682),(1875,12027736552154121953286),(1878,100065222246449),(1884,104576326557677776622018591),(1886,136353267761230),(1887,1116992775227015336),(1890,1080962878159519856),(1895,98967926169768),(1897,13208386729564038815799),(1900,1080992565912535083),(1903,1085496712611577990),(1913,8671005666816961405067),(1914,981871590654828571),(1919,1058470170803527819),(1941,166033839439910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fa017c17917f1 0x2b1c09989c702c6 0x2a944bb867505e6 0x2e240bf87b2811b) (w 0xbc3e882f3058e 0x1b1c002884f1072 0xb4187802d0cba 0xe2c1d88c00805b)) (q (w 0x14942f08615053e 0x194c16687270e96 0x1d3c4d38a0f0d22 0x1dfc17782f1058a) (w 0x9340b2865d1d16 0x269c177863e805f 0x4ce1268e8b02ca 0x440381150059))) (q (q (w 0x4e40e087fa8273 0x45442141398002 0xb60168005109e 0xb6016830f0271) (w 0x207c4568193115d 0x4e208ac0051152 0x4e4187802d0a1e 0x4e629d8132805b)) (q (w 0x58e27a8e0b0fa1 0xe0c3da81850181 0x9e401d864715b2 0x273c3c9806d11f6) (w 0x216444880c30462 0x203442d88610fe2 0x249401683110052 0x235c14f40c18a5e)))) (q (q (q (w 0xdbc32687450abe 0xbbc178808100f6 0x59411880a717fe 0x3ae444f88a3103a) (w 0x269c04d865d0e9e 0xb44317417f9d16 0x317c05382ef05e2 0x1fe4371824d02ca)) (q (w 0x226a0e0c8030ffe 0x223c0e08eb902fe 0x306c4e7875b0706 0x9e401d8ef31122) (w 0xb4188802915c6 0x30429789250b0a 0x5cc2e382868183 0x305a04fc02d013e))) (q (q (w 0x784457417f8b26 0x30601680c1013e 0x293450b80e70129 0x23e2073c059073a) (w 0x3c41cb8e2b07fe 0x76a078c0e7049e 0x8c40af808102d2 0x21843f8885910ae)) (q (w 0x7061e0880d10b6 0xe0c3d68eb90f79 0x39742ce81d30586 0x7cc16685a31c56) (w 0x223c04d813306ca 0x273c3ad874f134e 0x197474582ef05e2 0x140b2824d1122))))) (q (q (q (q (w 0x39c29d85850c26 0xc4401480f10076 0x1d7445141c9805a 0x22e440188af039b) (w 0xec0e081c9105a 0xc4401480e701e2 0x30429d8585005a 0x93c0d28adc8383)) (q (w 0x2c56583970742 0xf6458b8be915ae 0xa406081c10a56 0x2262005c02d0622) (w 0x13d40d683991c16 0x224460d89cf0706 0x2c03f803b1de6 0x3062978925005a))) (q (q (w 0x30401680bd0015 0x2e005802d0112 0x10ec253876708a5 0xa54060c08100f6) (w 0x22440b282310eb6 0x216c732880f014e 0x2c3098005101a 0xc4401680290d36)) (q (w 0xdc453c41ad80b2 0x17f41ee8395065e 0x29c01341c19262 0x1e8c008879f03fa) (w 0x1ec04d81750382 0xbbc178806d00ea 0x3a2c0b284fd134e 0xa434d824d000a)))) (q (q (q (w 0x2c271831100b2 0x1f32008c1ad005a 0x443f882f309d6 0xb4014869b02ca) (w 0x1792008c0590622 0x30431a842b015a 0x594118875b052a 0x1fc473288571122)) (q (w 0x14406885b10c2 0x9e005802d0c26 0x2284334835d0675 0xb444e885450716) (w 0x6ac4e6855f03fa 0x1b743bf872d0842 0x1ec040843b074e 0x6b632e874f084e))) (q (q (w 0x37401d8b2b0f89 0x4d45e488a501d6 0x5d206ec02d04ea 0x13f414a82f1035a) (w 0xf04002824d02ca 0xb6a09ace8b134e 0x7c4b181dd009e 0x4d445c8ed9118e)) (q (w 0x261c4d3809b01ba 0xb430988911d16 0x44013800b0622 0x194c482842081bb) (w 0xbc40df875b071a 0x27344488893052a 0x200412681fd0e56 0x200c3ff89f90ff2)))))) (q (q (q (q (q (w 0x9c06e87eb0ffa 0x44005802d0c26 0xbbc178812081bb 0x5940fe812b139a) (w 0x1ba40cb86df049a 0x2d2434d874d101e 0xb4014800500b2 0x2a6414341218a5a)) (q (w 0xb44308601105e 0x239460f41358a5a 0x3b644b18886832f 0x26241328197050e) (w 0xb409081350a5a 0x48606e800b0622 0xa0c0d28059050d 0x4844018989032e))) (q (q (w 0xc44014852d01ba 0x57a06ec00b005a 0x293442b86a102d2 0x1b403d80a50076) (w 0x216c43088590462 0x269c04d853b0782 0xb42988be91d16 0xde01b802c8243)) (q (w 0x934213875d08bd 0x19743a7853b000a 0x4d445c81cc826b 0x14ec0908115006e) (w 0xde74589a70136 0x45603680a50279 0x26c42d88610462 0x4860168e8b134e)))) (q (q (q (w 0xb4126811509f9 0x258c02c869a822b 0x48408a88c70256 0x3a2c4d3809b006e) (w 0x3740168029000a 0x1c3a01bc3110016 0x17c208ac283088a 0x16408a81a7034a)) (q (w 0x200208ac6010052 0x1fac3fe88030326 0x37429d80370fe2 0x2b9201bc00b000a) (w 0x37601b800b0992 0x7f429181dd009d 0x374027ce8b134e 0xbc4447809b02ea))) (q (q (w 0x19644d382f305de 0x2a9474581650eb6 0x4403f80271122 0x2c0168613000a) (w 0xb4044824d006e 0x6241cc4027806e 0x1644518ddb0f4a 0x218406588c70e3e)) (q (w 0x2c01683110052 0x1fb2013c027006e 0x1804276852d1616 0x45464685610197) (w 0xc44016802701bb 0x42013c0370016 0x1fac00281330a76 0x20040fe88030ffa))))) (q (q (q (q (w 0x4601387f10016 0x1d6c21082750bc9 0x169c1c68191084a 0x1b2401d8891139a) (w 0x1ffc03f89f918ba 0x9343fe8037005a 0x2c40081fd1006 0x9c00887f90fe2)) (q (w 0x1ff43f581388023 0x7f440180050022 0x9c3f8800b1002 0xc44016803701ba) (w 0x14bc106800b8016 0x3ec0054011805a 0x352c4564027805a 0x26400540378916))) (q (q (w 0x13c5624099805a 0x22a440f88ab0afe 0x184c01b81fd0132 0xb4005815b0022) (w 0x2e042f14037804e 0xdc6408027116e 0x44016800b02b6 0x19440278c2c8023)) (q (w 0x264454881f1156 0x9c01686130022 0x14c41504011806e 0x9e2b5816f09ce) (w 0x271201bc3c1018d 0x15ac0ad80271902 0x13e03680f8804f 0x2c01680270021)))) (q (q (q (w 0xb4105800a8023 0x4c45188160818f 0x31c296882f11ca 0xc44014815b022a) (w 0x44063c00b005a 0x3ee2b58a4881bb 0x44016800b01ba 0x4404c87fa8023)) (q (w 0xf0420f82668023 0x2844f34099804e 0x1dcc54a8359076a 0x264203815b00fe) (w 0xc44014800b0022 0x2c0168027005a 0x41a03fc0c7004f 0x72c63580951b82))) (q (q (w 0x238c0b880a115d2 0x2db45bb8a950772 0xfc5a18ad3109a 0x1fc2b582611c7e) (w 0xb41888029004e 0x2e0058011080e 0x20e400581671ac5 0x4fc3174011800a)) (q (w 0x306c1c18c5f05a2 0xbc413c803b0122 0x1cac571871105de 0x211c420824d154a) (w 0xb400288451096 0x14bc492800b0022 0x2102013c00b061e 0x27343e8819509d6))))))) (q (q (q (q (q (q (w 0x36fc424824d0fb2 0x2a014c0051096 0x9c014803f861e 0x27c0ab40118022) (w 0x9e008800b000a 0x14b4008804b0059 0x189a008c03f004e 0x19c56387d11c76)) (q (w 0x212c1268839005a 0x144218afd000a 0x2c1878011005a 0x212c6df8132804f) (w 0x1441c8809108a 0xc3c01380110a76 0x82c01640118016 0x34c2b589c4804f))) (q (q (w 0x19c09b85210a5a 0x20e401683c101ae 0x9c00288491b7e 0x212a008c03f0022) (w 0x9e002883902c6 0xbcc39581831d59 0x1441c80298fa2 0xfc008800b02fa)) (q (w 0x1402087ee8017 0x93402f40118016 0x200c3fd87f507d6 0x26008800b0012) (w 0x19c1268a9d0715 0x2c6b28419109e 0x1c2008c0051096 0xfac1268419106a)))) (q (q (q (w 0x241878010805b 0xfe18780088023 0x2400280111459 0x359420c884e8023) (w 0x12e01f800b000a 0x2c00280f71079 0x24187804b0022 0x4401f884a8023)) (q (w 0x140048a2d000a 0x460c587aa8013 0x2c3cb8dfb0f75 0x9e0138008807f) (w 0x1fc2025c4e10011 0x2fa02fc00b0e76 0x1c602f800b14e2 0xe643808dfb02c9))) (q (q (w 0x2403881891dea 0x12e025800b00be 0x20542c4853f16cd 0x1f340c48a6b0f16) (w 0x200c126816505e6 0x17c02587ff0fea 0x1e0432b89970dde 0x60c025c00b0012)) (q (w 0x5f42ee40718012 0x594179850280ff 0x14fc3a8409182fa 0x1e463d8b66812b) (w 0x214c42e87931c5e 0x2544f640998016 0xfc03c8b670482 0x264179817d0f12))))) (q (q (q (q (w 0x29c432b804b0012 0x1e044cb86ef15ea 0x1c457a807f00e2 0xaa01fc04b0012) (w 0x14ec09981fd005e 0x201c3f887fd0fd6 0x32d2015c001000a 0xac00481810122)) (q (w 0x9c00083f3007e 0x29ac0c480108057 0x2c16181d90482 0x461268781132e) (w 0x168c0088e5d13a5 0xbc40fe82cd06ca 0x4cc17682ef05e6 0x17c04d8165084e))) (q (q (w 0x14ec0048005049a 0x265c32b8613007e 0xac3bf8a0f0f02 0x3932008c027061e) (w 0x200c69183990312 0x44187800b1d16 0x3d2004c009004e 0x37ba008c50b010e)) (q (w 0x1872013c001030a 0xb14178849f0936 0xf1c39584d50582 0x92c3fe87eb100e) (w 0x1e2c3fa87fb07da 0x61c00087f10016 0x1a02013c001004e 0x2bac5ca8d4b07c6)))) (q (q (q (w 0x1e2c329818b0ff6 0xb04162824b048e 0x201c552872b12ee 0x1fc417987fd0fd6) (w 0x37bc00580010fea 0x600080270f9a 0x2752013c00b0081 0x2400080270982)) (q (w 0x12bc13380088057 0x20f45b5870a805f 0xfe00580051072 0xbc04384f5137d) (w 0x2a9432c802b007e 0x4013800b022e 0x20a017c02709c2 0x19640058c0b081e))) (q (q (w 0x9b427e403f954a 0x196404380110a16 0x196428b803f154a 0x9c005802b154a) (w 0x2e0a008c02f0076 0x4241c38a61051e 0x327c0fe8ded0b22 0x314108880113f2)) (q (w 0x184c00485bf1a9e 0x1fd43fe87eb0fe2 0x1cbc4488a570ffe 0x10c297800b0f02) (w 0x2400080110016 0x34245268564804f 0x33c668825b18ea 0x2c6a781b70b72)))))) (q (q (q (q (q (w 0x1e2c3f880010012 0xec3ff87f509fe 0x1e043778891139e 0x9e0058011004e) (w 0x440138e0f0ff5 0x2942013c0010012 0x9c0048d4f019e 0xbd2000c0110002)) (q (w 0x1f4456380118582 0x2da41d7884109d6 0x21246df8d5d0b22 0x1e0452989551a66) (w 0x210c41e8847109e 0x2400288391012 0x4187800b0a5e 0xae07f80b6804f))) (q (q (w 0x14427814d1085 0xbc0158bf8805f 0x4002806709ce 0xae000830f004e) (w 0xfb417681b51379 0x5ec3c88b8900f2 0x23436386ef0fa2 0x20f4420865d0f02)) (q (w 0x20e440488451086 0x9c000800b000a 0x4187802b0012 0x2013c0011282) (w 0xbd4395402b82f2 0x35740848591075e 0x31469988491b7e 0xac3d982c3057e)))) (q (q (q (w 0x16fc297878114a6 0x211440488390c26 0x2fc40028009004e 0x140338009004e) (w 0x189a015c001061e 0x2404688410972 0x1f4403388451012 0x1401388390056)) (q (w 0x1cac12587910d1e 0x1441c87d105e6 0x4187802b0002 0xb1c00b8aa6804f) (w 0xfb411382ef0482 0x2e2403c824b058a 0x1b1c42788450f22 0x3a2c4d3865d0cca))) (q (q (w 0x2c41e883902f6 0x5e00080051086 0x15c015c9af1a95 0x9c0028843005f) (w 0x20e404688408077 0xfe00288451012 0x210c00b87d10076 0x143c0004017800a)) (q (w 0xc3c0004017802e 0x9c0e88017802e 0x2704037403b8012 0x142df828116a6) (w 0x2600b80270012 0x26244e9829d035d 0x316c44985a30a42 0x21241c48027002e))))) (q (q (q (q (w 0x36fc002800b107a 0x210c27588410012 0xf3c5634009800a 0xec6df82f31d16) (w 0x210c4228839004e 0x2e00280090fa2 0x1f44005803f1085 0xa2004c0050012)) (q (w 0x20e4000800902fa 0x6000830f000a 0x2002cd1d105d 0xbfc00040098596) (w 0x5e10280008017 0x2013c2090001 0x54c00040298f5e 0xfe0a880008077))) (q (q (w 0x80a020c2eb0001 0xc2c000404b8012 0x1be186800080bf 0x2038c2e90001) (w 0xb84000407985be 0x20e142800080ff 0x2046c3010001 0x2344000409185ca)) (q (w 0x2664b28000812b 0x204fc0091749 0x2cdc00040a19a8a 0x2fe0048e0c816f) (w 0x1b02062ca690001 0x3bfc00040c78012 0x34e6148000819f 0x206ecd1f0001)))) (q (q (q (w 0x2fcc00040f599c6 0x41e00482ae81ff 0x2084c3c30001 0x222c000411586ea) (w 0x16e02d8000822f 0x9da000c2890001 0x240c641218012 0x14600480508257)) (q (w 0x302098c00902d5 0x34cc2f240098012 0x2b607480ad015e 0x2222060ce491189) (w 0x64452413399fe 0x4d6552865902da 0x4de01f803b0dd1 0xee01f803b0361))) (q (q (w 0x13a09cc2ed0629 0x1d3c1268d71084e 0x19747458e910636 0xaec0878846809f) (w 0x3cac04d84271bae 0x265c32e874f049a 0x16140f9813d8f02 0x8ac308413f9a06)) (q (w 0x4e609f81390d0a 0x3cac11f893503e1 0x18d4394413f849a 0x13e0278d02829b) (w 0x340a028c05102d9 0x5462c2813d827a 0x95a028c051011d 0x93411882950476)))))))) (q (q (q (q (q (q (q (w 0x29c0ea8d030522 0x406e82650f06 0x66c18a82ed0082 0x3a443ad899702a2) (w 0x4e429788910f02 0x6ac0f1829e82a3 0x184434282110b46 0x20403d80a70246)) (q (w 0xa5421382310002 0xc54126809b05da 0x1e044cb865d0e9e 0x4e40a88e911a06) (w 0x894359800c8273 0x1f0c1288ae31ae2 0x9342978935027e 0x4053843082a3))) (q (q (w 0x55e0f9823b02a7 0x4e415c82b702a2 0xc640b2829505da 0x11c040806d0186) (w 0x1e044cb809b1d16 0x19743a7824d084e 0x14fc5f0800882a3 0x19743a7829f07aa)) (q (w 0x1e044cb8f2b049a 0x1084075836882c7 0x3cac0b182230356 0x59414a8781132e) (w 0x109c745804700f6 0x55c32e874f049a 0x2104659800d03aa 0x2b8c6b880dd04f2)))) (q (q (q (w 0x2040a88847107a 0x14bc18c804700da 0x196474581390c26 0x22443ad8aa50e06) (w 0xbb43c089970136 0x9342138165052a 0x2fa0a8c65d0e9e 0xadc05fc2151a16)) (q (w 0x1ffc3f781c3126a 0x265c04d858502a2 0x109c0b282950f02 0x54632e874f049a) (w 0x227c2f085a70299 0x156427385f7053e 0xa544b582251366 0x11c03d808102ca))) (q (q (w 0x1e044cb809b1d16 0x19743a7824d084e 0x24c401e820e829b 0x9742718059149a) (w 0xa94288814d001a 0x1f0c12887a10552 0x24d4795813f117e 0x1b4061831903e6)) (q (w 0x265c04d8e8b008e 0x1d3c12684270f02 0xf632e82b70572 0x1cdc0d581c30351) (w 0x405381230862 0x4e430982b7007a 0xa5417688910eb6 0x1ec040815102ca))))) (q (q (q (q (w 0x265c04d8e8b008e 0x1d3c12684270f02 0x2c40e3403d8cba 0x4452884103e6) (w 0x2405380ad0c6a 0x11c01e8d331092 0x1d6c74581390c26 0x1e044cb809b1122)) (q (w 0x109c0b2829505da 0x54432e874f049a 0x7cc00d81528003 0x70c49a89a5056e) (w 0x43ff87ef1002 0xbb414a842702a2 0x265c0b2824d0136 0x632e87810e9e))) (q (q (w 0xad465884310e55 0x75407983690c6a 0x228c13c8ec5001a 0x2045718d7101ba) (w 0x265c028806d1a46 0x14bc55287810cb2 0x200c45c882d0272 0x457988c11096)) (q (w 0x6e422340098b0a 0x1e043ad89970e5e 0x2400f88c71122 0x20b445c884b1182) (w 0x609c86130002 0x290c2d6807f0d09 0x375a004c0010a5e 0xf7c409403d8576)))) (q (q (q (w 0xcc429a83830442 0x148c158839f1126 0x30cc0368087143a 0xe7c29a80d0814f) (w 0x14405680ef0492 0x2a9432c808f134a 0x66c3bf82b5141e 0x22f406084468273)) (q (w 0x8dc39582bb042a 0x16fc053819b0272 0x1dfc50787810e5e 0x30615d88c4814f) (w 0x1caa09fc03d014e 0xebc34282ed0022 0x4662e88930b46 0x3e611d823501f1))) (q (q (w 0x17ec35481210bc1 0xcd406880030b62 0x23c41e80ad0042 0x283c12282371bba) (w 0x202424487910efe 0x15642a3884903fe 0x211407c85430ac6 0x1e043978d331d16)) (q (w 0x102c1ee4121908e 0xc64023883d00da 0x3e42a383310242 0x212424487910022) (w 0x21144238d33109e 0x1cbc745813f1012 0x2474880118f02 0x91451e40098002)))))) (q (q (q (q (q (w 0x353c4c58a4d0632 0x83407a811317fa 0x2aa47198882808f 0x1d0c3c641138f46) (w 0x14d411085a31026 0x44c76982b118ba 0x24d40438075048a 0x111a090c1c31866)) (q (w 0x148c76981b90a6a 0x4e404380750226 0x16fc0e181210336 0x1e0439789970c26) (w 0x32089c77f141e 0x141c07987c30152 0x1e847198881121a 0x209445a8dd10912))) (q (q (w 0x2a674580250226 0x7141d7836f0695 0x265c1218c5d1126 0xce436841138f02) (w 0x44c11a82b11c9e 0x2ac0298249048e 0x1c0448680870632 0x19c699884901ae)) (q (w 0x16fc0548809108e 0x2a63c0872f0c26 0x2a43f780251c89 0x14bc0048613008e) (w 0x1b6402840018002 0x1e044cb8aa50cb2 0x11e0438ebc8013 0x77c0ff814b12f5)))) (q (q (q (w 0x269461980ad01de 0x150c3bf8a0f011e 0x1463c0872f0386 0x70c2a181e31c9d) (w 0x2429180508153 0x1463c089970db2 0x30cc0ef81f70341 0x8dc09e4113934a)) (q (w 0xef421741218b0a 0xadc45389030356 0x2fe42cf8215084e 0x13c18a8d030576) (w 0x4844e6819b03e6 0x19743a7828d0a5e 0x2404081c30002 0x22f4218404f8b0a))) (q (q (w 0xc5412681218136 0xaec15b82ab0162 0x3468180f30a52 0x240e18081009e) (w 0x2a9432c8001051a 0x1dfc32a8781132e 0x297a004c0c10b0a 0x2842d9860d18da)) (q (w 0x3caa004c0010012 0x9340b282b7017e 0x1ffc40181c3009f 0xa3400487eb0ffa) (w 0x16143c089970002 0x18a42ac85c48013 0x213c050860d0b46 0x2fe4228809010a))))) (q (q (q (q (w 0x19c425824d02ca 0x42c28009108e 0x522004c65d0e9e 0xac40ff813986c2) (w 0xf0421381591da6 0xadc6f98f2b0626 0xc5418d8d030136 0x19743a7800b0b7a)) (q (w 0x70c3c0872f132e 0xbb42de88c4827b 0x4f446081650576 0xaac05785e4827b) (w 0x269400d80d104e6 0x3b4c2af824d1e56 0x200c40089f90386 0xa3409e87fd0ffe))) (q (q (w 0x19543c0872f132e 0x224a057c77f141e 0x8ec19883e11556 0x1cbc6508b130c72) (w 0x213a09ec06d0f02 0xbb46b3813d0b7a 0x21240b28231049a 0x211c3f7884b1a66)) (q (w 0x240578809108a 0x70c4e640098002 0x4fe5518780815f 0x2400085ad0141) (w 0x3a4045414d8182 0x7cc12280ae8117 0x5340058a43019a 0x53600480010a5e)))) (q (q (q (w 0x1b46b38b9703d5 0x914307823f0a26 0x3346a881f30142 0x265c0058a430b5a) (w 0x4297814d0f02 0x6f4372414d8012 0x90404781f703fe 0x5463c08997027e)) (q (w 0x1f0c09481850fc1 0x23c0b680e3087a 0x4a64128aa50cb2 0x4a411c808b0875) (w 0x30c6588cad0f42 0x54e1fb80d68253 0x22043d0840b0182 0x544036808700ea))) (q (q (w 0x4a445a8825051a 0x209445a87ff117e 0x19540048001051a 0x300a094c14d0efe) (w 0x2a4291804b042a 0x4040a586970e72 0x70c2df808b0102 0x353c026819b0c26)) (q (w 0x29c748404d836e 0x2bc4d2804d0153 0x1e04397865d0d8e 0x1360e1877f0caa) (w 0x144043801501ad 0x16fc0db86131a9e 0x70c02680a9048a 0x53400480010252))))))) (q (q (q (q (q (q (w 0x7dc0568420802b 0x4fc120808f03fe 0x1dfc5078781132e 0x164407c82b0809b) (w 0xf6c1ee83830662 0x1b46b38abb0816 0x294c745828d009a 0x1fbc42388450f02)) (q (w 0x151a026c8491a66 0x14c09184210042 0x1964047816d015a 0x283c3c0872f154a) (w 0x8842a340218efe 0x32c40108239046e 0x34cc424804d048e 0x202442288470fde))) (q (q (w 0x5343c0872f002a 0x6000828d0012 0x2e5c1ee806d027d 0x119c122832f1462) (w 0x33426c83b71d2a 0x25bc0f980910c66 0x14bc52185ad022a 0xad415484308013)) (q (w 0x19041268015856e 0x8641288b51182 0xfc67b8ca50345 0x14bc51a8ae304f2) (w 0x93415b8120807f 0x340c18a82b50576 0x4d401081c3007e 0x1e044cb865d0d8e)))) (q (q (q (w 0x3cc00680e901b6 0x19640b6806d114a 0x40928009154a 0x190410a804a809b) (w 0x204c21d86991e56 0x1ec0268dad1a46 0x1b1c4cb80e902da 0x19743c088a50cb2)) (q (w 0x4943808009154a 0x3912026c5850002 0x200c07a80518576 0x1e044cb82b5009e) (w 0x70c3fe87eb0b0a 0x136297804d0ffe 0x39409186b50591 0xfc0ea800d01d6))) (q (q (w 0x21405f884f1966 0x1ec1268165052a 0x36c0b680dd00da 0x4d441e86590e9e) (w 0x1c04552865d114a 0x20242c281250a5e 0x211c03387ef108a 0x13400080091096)) (q (w 0xac42ae81488013 0x4e42a1403f9da6 0x1cbc416801f1466 0xac200fc1c30f02) (w 0x220c4098ed30272 0xe0c2698952809b 0x8741ed83dd026e 0x22043d080210816))))) (q (q (q (q (w 0x8841584021824a 0x102c0a980a680a7 0x1e32048c1c30f46 0xd841ee81490816) (w 0x24476982b10662 0x2460e187810e5e 0xfa026c1c30099 0xad4027403f8386)) (q (w 0x26c01f88b7014f 0x70c0268091003e 0x2b4036807b0042 0x1c0409a816d001a) (w 0x49429488a50192 0x1a0c4d3865d0d8e 0x1cb455287111d16 0x1f200fc77f141e))) (q (q (w 0x283c00d82bb03c6 0x7dc3bf872d1da6 0x6e0e182b500a6 0x90412682bb0225) (w 0x3a2c4d382b50036 0x1dfc3968ed306c2 0x20044fc81c30562 0x7c3ff87eb0ffa)) (q (w 0x114a00dc0090002 0x93404f8295027a 0x7e3bf8a0f02ca 0xea452683450075) (w 0x2a0c0f683dd07b6 0x212c0ad840b0022 0x211c0338d33003e 0x20f406487911092)))) (q (q (q (w 0x1d9c355806d0e02 0x283c45280ad0876 0x4092816d0efe 0x20240048e8b0d06) (w 0x592000c01b0fde 0x21fc4428b1d002a 0x36c074800d02ee 0x20403688a50a52)) (q (w 0x269c04d8683010e 0x109c21840099d16 0x1d3c0b282b7049a 0x4674589a70cba) (w 0x4200ac0a5124d 0x20404582ab051e 0x3a2c4d3809b0d62 0xe3c19884bc8037))) (q (q (w 0x16341c183af07be 0x7e4488a571126 0x19743a780fd04f9 0x7c15a87288043) (w 0x1ec03681010dce 0x8ec0b480870102 0xd7c35f401f837a 0x2f84239870508aa)) (q (w 0x169400f80b10166 0x8ec21380210b4e 0x19743a7801b0472 0x269c04d8aa50e06) (w 0x22ba00dc1691d16 0x86744815f0312 0x340c5f48a4d1146 0x54006801b1b1a)))))) (q (q (q (q (q (w 0x21c03685310a76 0x5a474589a70136 0x6aa00dc0010012 0x21ea01dc7370352) (w 0x10ec1b481270722 0x59415b82b50076 0x21c43f88850576 0x26c341865d0e9e)) (q (w 0xfe0b48e8b134e 0xad445083bd0075 0x59415b8be9149a 0x231c45b8df30576) (w 0x26c004803f0036 0x20429880010a76 0x3a2c4d3865d0e9e 0x344658823c8037))) (q (q (w 0xad415d82b7117a 0x102c111827c807f 0x1cac00687a9003e 0x8e411d8cf10576) (w 0x20421d803f0376 0x79c74589a700ea 0x289a00fc1690a62 0x7c09386bb0236)) (q (w 0x7e29881e700ea 0x1a0c4528529063d 0x66472a403f9d16 0xfc00f819b033a) (w 0x3a2c35889a700da 0x6c0f380471be6 0x33d200dc5310002 0x5600a801f8146)))) (q (q (q (w 0x93415a88b91961 0x90c12081ff0246 0x1b6404780ef01d2 0x23c1548e8b134e) (w 0x231c45b8230808f 0x3a2c4d386d9008e 0x1361548240808f 0x1d1437b81e50169)) (q (w 0x14e4191832510fe 0x34421e80030e52 0xaa412182b503fe 0x16fc02682470492) (w 0x295c3bf8a0f008e 0x1b6407780e91122 0x23c0798e8b134e 0xc00f81768007))) (q (q (w 0x36c079800d1be6 0x11c29881e7011e 0x1fea001c0010036 0x1e2c0fb818b021a) (w 0xaec06a87ad047e 0x1d3c3f582b9049a 0x269c32e80010a76 0x200455286f11d16)) (q (w 0x51a00dc0031006 0x1343fc801f854a 0x9345f48a4d0482 0x1fd400a87f71d22) (w 0x14c400088030036 0x6e0018e8b134e 0xc29881e71d21 0x6e00d80478002))))) (q (q (q (q (w 0x1eb40c585831a41 0x29ac40182b9049a 0x11c00d80538fea 0x3b4008407d8006) (w 0xcc423b80190552 0x1fe40e98425076a 0x2fa452687ad056a 0x543fb8e910572)) (q (w 0x1b4023880300fa 0x1fac55287030036 0xe29880010006 0xcc40a18ca914f9) (w 0x33fc4214011890e 0x440068dcd0316 0x1e4404780db00ce 0x4642288090186))) (q (q (w 0x8b433882530019 0x25dc3c88011107a 0x2a9404780c30de2 0x14c400081e7109e) (w 0x211440487ef00ce 0x8c2008c0031092 0x212c00ac8451012 0xc3f780110033)) (q (w 0x213c1298bf88023 0xcbc1db85fc8037 0x6c5f486230c16 0x8b4006865d0e2e) (w 0x440368d671576 0x14c400180670fde 0x9402840038002 0x13c1528e5c8023)))) (q (q (q (w 0xad44d38a0f042a 0x5943bf813f056e 0x14ec12682bb1d16 0xc3fe87eb0b0a) (w 0x11e00888030002 0x146023801100a5 0x7a029c46501cd 0x29402787f70552)) (q (w 0x3a2c74882b5134e 0x1b402880530ff2 0x1ff40088803008e 0x400185850fd6) (w 0x7e4868ebc8023 0x283c41a88bd1cb9 0x92415d82b5054e 0x161418c877f048e))) (q (q (w 0x400f853b1d7a 0x8a2023c0030022 0x146c6ce832f00fe 0x3c645825f0c16) (w 0x79c6a18b430ad6 0xc01285ad008e 0x1d7c00640258002 0x3b1400b8040809f)) (q (w 0x2c542428755022e 0x4943e384b70bce 0x38c026816d049a 0x23c4d3868301b6) (w 0x9400880031d16 0x4402780470002 0x74c273887a802f 0xad401d87b906d2))))))))) (q (q (q (q (q (q (q (w 0x1a0c0b482b70572 0x3a2c00481650e9e 0x21fc309853b0cba 0x5c69180871026) (w 0x440008025008e 0x3c427387528013 0x330a00bc0a5049e 0x10ec2148be11d4e)) (q (w 0x26c213803b0daa 0xad438189a70e9e 0x2a94745865d056e 0x96040824d02ca) (w 0xf0429d8021007d 0x3634451882d01e6 0x13c0368053004a 0x184c00b800d006e))) (q (q (w 0x4400080030a76 0x13200bc0090782 0x9340478e8b134e 0xd451340219a06) (w 0xc1b5802100da 0x5c00480110002 0x101c0c5806a8043 0x44010804e806f)) (q (w 0x340c15d8024807f 0x44000853b007e 0x3400b80090782 0xc142bc40258042) (w 0x229436682bb114e 0x3cc012816f1d16 0x2400b8021001a 0x2600080030022)))) (q (q (q (w 0x210c2ce83830e11 0x2fec0508ecf0f22 0x16b46a1800f0282 0x20f46b380151096) (w 0x243f780670006 0x29d4610400f8002 0x8c40368abb11f6 0x19c007815b1096)) (q (w 0x2442288090fde 0x32ca007c0010006 0x38e45ce80970016 0x6404c80bb0023) (w 0xc3f7883d1ace 0x56004800f0002 0x211440482310fdd 0x101c20e40178012))) (q (q (w 0x104417689af1aa2 0x66116800d183a 0x202442189af0801 0x643388037001a) (w 0x21040088425048a 0x5c425816f0132 0x1fbc00185850a76 0x8b400683c1001e)) (q (w 0x240338001002a 0x2a944bb801a8007 0x8b400680031576 0x19c3f7800f002a) (w 0x268a000c0010012 0x30c3c840038916 0x52c23f85b08013 0x16f2007c0ab0276))))) (q (q (q (q (w 0xa7c45c400b8016 0x33a008c5350a6e 0x17c00040158742 0xb44db400180de) (w 0x5e18d853b1d7a 0x3af474180d51a05 0x269c55286f11be6 0x6632e874f1d16)) (q (w 0x6e000852b19c9 0x20f2003c001000d 0x2eda010c7b90572 0x3a2a012c001003e) (w 0x2204071802d8262 0xe6a01bc7b9107a 0x10fc53285ff00e2 0x1f440348840807f))) (q (q (w 0x11e27a80570083 0x1292020c4f50081 0x4021805b01ee 0x400b805a8087) (w 0x36c53285cc809f 0x13c380890d024a 0x13e01080010086 0x82028c6011c25)) (q (w 0x13c029cbc7121a 0xdc0218bf8809f 0xde029804f0002 0x10e3d682b90fdd) (w 0x13144864037806e 0xdc0108001008e 0x1bc02f804300a6 0xde00080bc8043)))) (q (q (q (w 0x237c23c8c4b1ab5 0x40b984431242 0x1e42f686bc8087 0x402f80430e1e) (w 0x10e010805f17f2 0x1164263837b1491 0x237c0bf40478002 0x11c387807913a6)) (q (w 0x17c57e82e31242 0x10e02180210002 0xd0c5d980b916a1 0x287c44b80dd1cd2) (w 0x11e000805f0a56 0xa43c1835107a5 0x11c062801501ba 0x2fe200ac0010a56))) (q (q (w 0x2fe2021c05f0086 0x10e02f8043006e 0x2eac4e9807f1c59 0x299a023c0010b5a) (w 0x16044b080d90046 0x1e447640238b5a 0x8c2018a310a26 0x8e00a8001008e)) (q (w 0x412781090431 0x11c02f8bf8808f 0x1e410c40478042 0x26c40658286809f) (w 0x14b4431805b0c02 0x2fe40008043008e 0x1554459404780be 0x4130805f0216)))))) (q (q (q (q (q (w 0x2acc116848b1aaa 0x237c130804319ba 0x15840108047045a 0x84021822d11be) (w 0x303c23c816080a7 0x218c518815b105e 0x2dbc01440678002 0x16421f845700ee)) (q (w 0x3fc518806700c2 0x11c029852d10c6 0x8602180210002 0x24a023c00100a1) (w 0xa4c54a848b009e 0x845e3800d008e 0x17c5fc800100be 0x34742738c2a808f))) (q (q (w 0x14b44c4882f0106 0x8400080470086 0x3ea010c05f17f2 0x1bc01040438002) (w 0x243409888808043 0x20f2023c0011d16 0x17ac31140418082 0x375c00e89fa809f)) (q (w 0xb6000802c80a3 0x14e000805f15f9 0x115c01980b70051 0x19e000852b087e) (w 0x20f46b281d71775 0x213c4d7884b1ace 0xcc401280f31086 0x2ecc6c981e910ea)))) (q (q (q (w 0x5406e80c5149a 0x34000852b176e 0x444197406780ce 0x429584e3085a) (w 0x14e02f805300ce 0x1be4033c0011241 0x140437140698042 0x1c72035c0db013a)) (q (w 0x27ec69088af049a 0x23f451940718ff6 0x348c6e288c115ee 0xad460940779006) (w 0x23bc6fb85270426 0x1dc0798af70b82 0x20b44428af31172 0x1de00088031a46))) (q (q (w 0x8455889ab00d5 0x4bc000843f016e 0x84000805b0c4a 0x375c6fb406b80a6) (w 0x1e61268ebd0576 0x1dc748800d01e6 0x14c2c2806b001a 0x1bb4006406b80d2)) (q (w 0x211c6b3824d1aca 0x15c427884b107a 0x14c000806b1086 0x40b9406b80d2) (w 0x19fc4cb80a680fb 0x51445e8835119e 0x26dc0798585003a 0x1f400680f300a2))))) (q (q (q (q (w 0x156c70d8064803b 0x26bc42588471016 0x3a4400e8843109e 0xe7402c809500fa) (w 0x1a4029800100d6 0x40c255803e803b 0x189405b8edf1356 0xfe0108001087e)) (q (w 0x14600680f3008d 0x3a44029801d007e 0x5543c8403f80d2 0x138c18c82450496) (w 0xfc3f7883d0b5a 0x7600e816f003a 0x7201fc4890f21 0x4ac294401d80be))) (q (q (w 0x19601688aa80a7 0x1c2034c00115f9 0x1dc079824d1226 0x274c1768373001a) (w 0x12ec11985b30366 0x4033848b096e 0x1a603485850042 0x4404d82e70075)) (q (w 0x2ffc4cb8491091a 0x38415b82b50e9e 0x14ec0b2865d0f02 0x1964029403b81e6) (w 0x434f86a30caa 0x9c2cf405381e6 0x218c00d81cf065e 0x4295803301fe)))) (q (q (q (w 0x9607980248037 0x3400a8001176e 0x268408340278036 0x21046b389af1aca) (w 0x20244228843107a 0x45db801d004e 0x9e034801b002a 0x3401380251095)) (q (w 0x2edc03480150036 0x185c009401b8002 0x151c47d83311206 0x1c7439987a900da) (w 0x23146eb8131150e 0x148415d80010042 0x9340108079031e 0x1b403140258002))) (q (q (w 0xcc42ae83b50292 0x1cb432c85470a86 0x229c49a869f0d46 0xf0446288351bae) (w 0x148471581f30576 0x36c00b818f042e 0x740108001004a 0x96126801b00d2)) (q (w 0x375c38e8053014d 0x93445e88c5106a 0x9400682bb01e6 0x96034801b0b0a) (w 0x2114423810f109d 0x6c2c280251012 0x340c0348e9100d2 0x27ba00dc05f00d2))))))) (q (q (q (q (q (q (w 0x274c03380d311be 0x962d6800105c6 0x5600080150c91 0x4427821f1189) (w 0x540128bfd0a42 0xaec0158842804f 0x9400a8007004e 0x92c3a187a8800f)) (q (w 0x102c1034027848a 0x2a1c38e87a900da 0x213c6eb80f3004e 0x84406340278b5a) (w 0x244c16282c11d7e 0x1b8427b8a3113de 0x202401280010fa2 0xa5c2894033908a))) (q (q (w 0xcc0ae891305da 0x8c4d78843002a 0x1d0c3c84033804a 0xaec01982450496) (w 0x1c011800d004e 0x9400e80150b5a 0x6c0128e910036 0x5601b800780be)) (q (w 0x47a00dc4e1000d 0x6c02a80510002 0x6c02080070002 0x114010401d800e) (w 0x92c01e871c8047 0x340798e8300ea 0x154010818b0046 0x5400d801d0002)))) (q (q (q (w 0x12401c401d800e 0x144c0e2804b06b6 0x212c120865f0d2a 0x199c4cb81ab0c9a) (w 0xbec17c82c5010a 0x25643ab867f05da 0x92c2448ccf0c86 0x4640c587911576)) (q (w 0x211440485850042 0x1f440968847109e 0x15400e884109ea 0x1c00080150036) (w 0x1c01b8e90802b 0xc82003c05f002a 0x5601080010df2 0x8452684c3009d))) (q (q (w 0x44c4882f0002 0x5600380150a5a 0x2344e983bf03a5 0x2c3008c6b12b6) (w 0x2e00380010042 0x20c00284b71241 0x1601080011312 0x10c005401b8a5a)) (q (w 0x2e00380150036 0x402d8405002d 0x340c01d8ebc802b 0x340798cff121a) (w 0x5600589b5002a 0x5e4218001005d 0x2b6a00dc0150016 0x17466280df0886))))) (q (q (q (q (w 0x840008991006a 0x1ec49e8254803b 0x8c437f806d0102 0x7400689af0efe) (w 0xfe41fa83f10f22 0x210420c83e11aca 0x210c427884b0036 0x2c00a8809108a)) (q (w 0x2c8c1a38a4c802b 0x4cc43e401b8002 0xcac1a181ea803b 0x23c036801d149a) (w 0x6c00680f3121a 0x173400dc0150016 0x173200ec001002a 0x1cc37540238002))) (q (q (w 0x2a9432c82bb114e 0x7400680f3003e 0x6e00a800b0036 0x540008057033d) (w 0x8c0cf401d8036 0x54000801b003a 0xf43578b84802b 0x422b82651d7a)) (q (w 0x10fc0a780070a5a 0x6e00a800b0002 0x6c02c86310051 0x84000843f08ae) (w 0x6e00380150a5a 0x3cc67f802d1189 0x6c00680f300ca 0x2c00b800b002a)))) (q (q (q (w 0xe240018d4a802f 0x232c4538889010e 0x11c4da82bb01b6 0xb40dc86e48007) (w 0xadc46282b500f6 0x4404d82bb0462 0xc030805b1be6 0x265c32e874f0002)) (q (w 0x4c406040038f02 0x3a2c001800d01e6 0x2c00a80070002 0xc40074003802e) (w 0x20f40b6808f0712 0x1bbc42288091ace 0x169c30e400f8f02 0x4746a58d3b0936))) (q (q (w 0x16c1d582c50582 0x218c00780610026 0x14b4010800108d6 0x213c42488451012) (w 0x19743a788471082 0x210c55286590056 0x2c00a80070006 0x17c0058e91002e)) (q (w 0x202442280088007 0x8b421180188013 0x62c00380010962 0x600180890042) (w 0x340798105011d 0x224010818b0002 0x840c580090006 0x138400240018006)))))) (q (q (w 0x2024422803e800b 0x92c0268c3e8013 0x1e044cb8e8300ea 0x3a2c0048aa50cb2) (w 0x1c000852d000a 0x600180210316 0x3a44044852d0009 0x17c00180070002)) (w 0xde 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u92 := (R u28 Z1394 28)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3976,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1043,Z2042,(R u126 Z2992 126)⟩,⟨⟨(R u23 Z317 23),Z4108,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1268,(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨Z546,(R u126 Z1535 126),(R u63 Z2390 63),Z3721⟩,⟨(R u80 Z810 80),Z1850,(R Z2697 u114 114),Z3884⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4000,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1093 18),Z2070,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u80 Z387 80),Z4128,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u82 Z1323 82),Z2241,Z3540⟩,⟨(R u28 Z581 28),(R u34 Z1719 34),Z2488,Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,(R (R Z2752 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4040,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2103,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u28 Z1407 28) 32),Z2268,Z3602⟩,⟨Z638,Z1777,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u23 Z934 23),Z1958,Z2872,Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4061,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1232 u87 87) u96 96),(R u110 (R u98 Z2154 98) 110),Z3372⟩,⟨Z517,(R u95 Z1475 95),(R u126 (R u110 Z2358 110) 126),Z3651⟩,⟨(R (R Z694 u16 16) u46 46),(R u34 Z1802 34),Z2655,Z3840⟩,⟨(R u28 (R u18 Z984 18) 28),Z2011,(R (R Z2934 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,Z2046,(R u126 Z2998 126)⟩,⟨⟨Z322,Z4112,Z322,Z322⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z551,(R Z1547 u96 96),(R u63 Z2398 63),Z3733⟩,⟨(R u80 Z818 80),Z1866,Z2719,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),Z2080,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4133,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u28 Z1349 28),Z2252,Z3559⟩,⟨Z620,(R u98 Z1735 98),Z2513,Z3784⟩,⟨(R u18 Z890 18),(R Z1903 u97 97),(R Z2778 u62 62),Z3916⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4045,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u32 (R u23 Z1187 23) 32),(R Z2112 u97 97),Z3319⟩,⟨⟨Z471,Z4159,Z471,Z471⟩,(R u28 Z1418 28),Z2275,Z3617⟩,⟨Z653,Z1781,Z2623,Z3816⟩,⟨Z951,(R Z1979 u55 55),(R Z2884 u55 55),Z3937⟩⟩,⟨⟨⟨Z261,Z4081,Z261,Z261⟩,Z1239,(R u98 Z2163 98),Z3397⟩,⟨Z524,(R u95 Z1487 95),(R u110 Z2364 110),Z3668⟩,⟨Z735,(R u34 Z1814 34),Z2673,Z3849⟩,⟨(R u82 Z1000 82),Z2017,Z2947,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3991,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1076,Z2054,(R Z3015 u114 114)⟩,⟨⟨Z341,Z4118,Z341,Z341⟩,(R u18 Z1293 18),Z2228,Z3498⟩,⟨Z558,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2435,Z3739⟩,⟨(R (R u80 Z827 80) u96 96),Z1875,(R (R Z2726 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z2089,(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨(R u1 Z423 1),Z4138,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1384 95),Z2256,Z3579⟩,⟨Z626,Z1746,(R (R Z2539 u97 97) u114 114),Z3791⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z2783,Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1196 32),(R u34 Z2119 34),Z3327⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,Z1455,(R (R Z2299 u46 46) u61 61),Z3632⟩,⟨Z663,Z1791,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R Z964 u87 87),Z1985,(R (R Z2906 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨Z305,Z4093,Z305,Z305⟩,Z1248,(R Z2191 u59 59),Z3451⟩,⟨Z530,(R u32 Z1502 32),(R u126 (R u110 Z2369 110) 126),Z3686⟩,⟨(R u95 (R u80 Z753 80) 95),(R u98 Z1828 98),Z2681,Z3861⟩,⟨(R Z1021 u92 92),Z2025,(R (R Z2960 u123 123) u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3996,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2063,(R u28 Z3091 28)⟩,⟨⟨(R Z374 u16 16),Z4122,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u28 (R u18 Z1303 18) 28),Z2233,Z3524⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R (R Z2461 u16 16) u46 46),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),Z1882,(R (R Z2747 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4034,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u23 Z1135 23),Z2096,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 (R u28 Z1400 28) 32),Z2261,Z3591⟩,⟨Z632,Z1765,(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),(R u126 Z2794 126),Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1202 32),(R u98 Z2145 98),Z3337⟩,⟨(R Z511 u66 66),(R (R Z1470 u31 31) u61 61),(R u110 Z2311 110),Z3641⟩,⟨Z667,(R Z1796 u97 97),Z2647,Z3833⟩,⟨(R u28 (R u18 Z972 18) 28),(R Z2006 u111 111),(R (R Z2910 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4103,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1259,Z2198,Z3460⟩,⟨Z541,(R u32 Z1512 32),(R u126 (R u110 Z2375 110) 126),Z3706⟩,⟨(R u80 Z804 80),(R u98 Z1838 98),Z2692,Z3880⟩,⟨Z1032,Z2031,Z2968,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3977,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1048,Z2043,Z2994⟩,⟨⟨Z318,Z4109,Z318,Z318⟩,Z1277,(R Z2218 u111 111),Z3467⟩,⟨Z547,(R u126 Z1536 126),(R u63 Z2392 63),Z3722⟩,⟨(R u80 Z812 80),Z1852,(R Z2699 u114 114),Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),Z2074,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u80 Z393 80),Z4129,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1341,Z2242,Z3542⟩,⟨(R Z615 u92 92),(R u34 Z1724 34),Z2499,Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,Z2753,Z3913⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4041,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2106,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 (R u28 Z1411 28) 32),Z2269,Z3603⟩,⟨Z648,Z1778,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R u23 Z935 23),Z1959,(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1233 u87 87) u96 96),(R u98 Z2157 98),Z3382⟩,⟨Z518,Z1478,(R u126 (R u110 Z2361 110) 126),Z3652⟩,⟨(R (R Z695 u16 16) u46 46),(R u34 Z1810 34),Z2656,Z3845⟩,⟨(R u28 (R u18 Z985 18) 28),Z2013,(R (R Z2935 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1070 u87 87),Z2047,(R u126 Z3003 126)⟩,⟨⟨Z330,Z4114,Z330,Z330⟩,Z1286,Z2223,Z3493⟩,⟨Z554,(R u127 (R u95 Z1592 95) 127),(R u63 Z2399 63),Z3735⟩,⟨(R u80 Z821 80),Z1867,(R (R Z2721 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),Z2083,(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3560⟩,⟨Z621,(R u98 Z1736 98),Z2525,Z3786⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R Z2779 u62 62),Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4046,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 (R u23 Z1190 23) 32),(R Z2114 u97 97),Z3321⟩,⟨⟨Z472,Z4160,Z472,Z472⟩,Z1447,Z2276,Z3618⟩,⟨Z657,Z1782,Z2624,Z3817⟩,⟨Z952,(R Z1982 u55 55),Z2897,Z3938⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4083,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1242,Z2170,Z3417⟩,⟨Z525,(R Z1498 u125 125),(R u126 (R u110 Z2365 110) 126),Z3670⟩,⟨(R (R Z747 u16 16) u31 31),Z1824,Z2678,Z3854⟩,⟨(R u82 Z1008 82),Z2019,Z2948,Z3961⟩⟩⟩,⟨⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R u18 Z1077 18),Z2056,Z3071⟩,⟨⟨Z344,Z4119,Z344,Z344⟩,(R u18 Z1297 18),Z2229,Z3500⟩,⟨Z559,(R u32 (R u28 Z1617 28) 32),(R (R Z2458 u16 16) u46 46),Z3741⟩,⟨(R (R u80 Z828 80) u96 96),Z1877,Z2732,Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2091,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4139,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1391 u92 92) u123 123),Z2257,Z3582⟩,⟨Z628,Z1752,(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),(R u126 Z2787 126),Z3923⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4053,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1197 32),(R u34 Z2125 34),Z3328⟩,⟨Z488,Z1464,(R (R Z2300 u46 46) u61 61),Z3633⟩,⟨Z664,Z1792,(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨(R Z966 u87 87),Z1988,(R (R Z2907 u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4095,(R u23 Z306 23),(R u23 Z306 23)⟩,Z1251,(R Z2193 u59 59),Z3452⟩,⟨Z531,(R u32 Z1503 32),(R u110 Z2370 110),Z3688⟩,⟨(R u95 (R u80 Z756 80) 95),(R u98 Z1829 98),Z2682,Z3866⟩,⟨Z1023,Z2026,(R (R Z2961 u123 123) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2064,(R Z3092 u59 59)⟩,⟨⟨(R Z377 u16 16),Z4124,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1306 18),Z2235,Z3536⟩,⟨(R u28 Z568 28),(R u34 (R u1 Z1666 1) 34),(R u110 (R u80 Z2474 80) 110),Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R (R Z2748 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,(R u23 Z1141 23),Z2097,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R u28 Z1401 28) 32),Z2265,Z3594⟩,⟨Z633,Z1768,Z2594,Z3801⟩,⟨Z917,(R u110 (R u98 Z1942 98) 110),Z2795,Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4057,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,(R u110 (R u98 Z2148 98) 110),Z3339⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨Z668,Z1799,Z2652,Z3835⟩,⟨(R u18 Z974 18),(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128),Z3951⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4104,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1260,Z2200,Z3462⟩,⟨Z542,(R u32 Z1514 32),(R u110 Z2377 110),Z3716⟩,⟨(R u80 Z805 80),(R u98 Z1839 98),Z2693,Z3881⟩,⟨(R u23 Z1037 23),Z2039,Z2969,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3978,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,Z2044,Z2995⟩,⟨⟨(R u23 Z319 23),Z4110,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1280,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z548,(R u126 Z1545 126),(R u63 Z2394 63),Z3724⟩,⟨(R u80 Z814 80),Z1854,Z2700,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4005,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),Z2076,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,(R u28 Z1343 28),Z2247,Z3543⟩,⟨Z618,(R u34 Z1726 34),Z2511,Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1900 u97 97),Z2756,Z3914⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,Z1182,Z2109,Z3317⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u32 (R u28 Z1412 28) 32),Z2270,Z3613⟩,⟨Z651,Z1779,(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨(R u23 Z936 23),Z1962,(R Z2881 u55 55),Z3935⟩⟩,⟨⟨⟨Z244,Z4063,Z244,Z244⟩,Z1235,(R u98 Z2158 98),Z3392⟩,⟨Z519,Z1481,(R u110 Z2362 110),Z3661⟩,⟨(R (R Z697 u16 16) u46 46),(R u34 Z1811 34),Z2665,Z3847⟩,⟨(R u18 Z986 18),Z2014,(R (R Z2938 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3985,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1071 u87 87),Z2051,(R u126 Z3004 126)⟩,⟨⟨Z333,Z4115,Z333,Z333⟩,Z1288,Z2224,Z3495⟩,⟨Z556,(R u127 (R u95 Z1595 95) 127),(R u63 Z2401 63),Z3737⟩,⟨(R (R u80 Z824 80) u96 96),Z1872,(R (R Z2722 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4009,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),Z2086,(R u126 Z3221 126)⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1378 95),Z2254,Z3575⟩,⟨Z622,(R u98 Z1739 98),(R (R Z2537 u97 97) u114 114),Z3787⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),(R u126 Z2781 126),Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4047,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 (R u23 Z1191 23) 32),(R Z2115 u97 97),Z3323⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,Z1452,Z2294,Z3619⟩,⟨Z659,Z1789,Z2630,Z3823⟩,⟨Z953,(R Z1983 u55 55),Z2898,Z3940⟩⟩,⟨⟨⟨Z300,Z4085,Z300,Z300⟩,Z1245,Z2174,Z3424⟩,⟨Z528,Z1500,(R u126 (R u110 Z2367 110) 126),Z3680⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1826 98),Z2679,Z3858⟩,⟨(R u82 Z1009 82),Z2020,Z2958,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3994,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1081 18),Z2057,(R u28 Z3086 28)⟩,⟨⟨(R Z347 u87 87),Z4120,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u28 (R u18 Z1299 18) 28),Z2230,Z3517⟩,⟨Z560,(R u32 Z1621 32),(R (R Z2459 u16 16) u46 46),Z3756⟩,⟨(R (R u80 Z829 80) u96 96),Z1880,Z2736,Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 Z1130 23),Z2093,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 (R u28 Z1395 28) 32),Z2258,Z3586⟩,⟨Z630,Z1763,(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u126 Z2788 126),Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4054,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1199 32),(R u34 Z2131 34),Z3333⟩,⟨Z489,(R Z1468 u31 31),(R Z2302 u61 61),Z3635⟩,⟨Z665,(R Z1794 u97 97),(R (R Z2645 u119 119) u123 123),Z3831⟩,⟨Z970,Z1997,(R Z2908 u119 119),Z3947⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4097,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1254,(R Z2195 u59 59),Z3456⟩,⟨Z532,Z1506,(R u126 (R u110 Z2371 110) 126),Z3697⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1836 98),Z2690,Z3868⟩,⟨(R u23 Z1025 23),Z2028,(R (R Z2964 u123 123) u125 125),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),Z2065,Z3111⟩,⟨⟨(R Z378 u16 16),Z4125,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1319 82),Z2236,Z3538⟩,⟨(R u28 Z575 28),(R u34 (R u1 Z1668 1) 34),(R u110 (R u80 Z2476 80) 110),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R (R Z2750 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨Z185,Z4038,Z185,Z185⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2100,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z447 65),Z4149,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u28 Z1404 28),Z2266,Z3595⟩,⟨Z634,Z1769,Z2598,Z3803⟩,⟨(R u23 Z922 23),(R u98 Z1943 98),(R Z2802 u114 114),Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,(R u98 Z2151 98),Z3341⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R u110 Z2356 110),Z3644⟩,⟨Z671,(R u34 Z1800 34),Z2653,Z3837⟩,⟨(R u28 (R u18 Z981 18) 28),(R (R Z2009 u111 111) u119 119),Z2912,Z3952⟩⟩,⟨⟨⟨Z315,Z4105,Z315,Z315⟩,Z1265,Z2205,Z3463⟩,⟨Z544,(R Z1525 u62 62),(R u63 Z2385 63),Z3718⟩,⟨(R u80 Z807 80),(R u98 Z1840 98),(R Z2695 u114 114),Z3882⟩,⟨(R u23 Z1038 23),Z2040,(R Z2990 u62 62),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,Z2045,(R u126 Z2997 126)⟩,⟨⟨(R u23 Z320 23),Z4111,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1282,(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z550,(R u126 Z1546 126),(R u63 Z2396 63),Z3726⟩,⟨(R u80 Z816 80),Z1855,Z2710,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1107 82),Z2077,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,(R u28 Z1344 28),Z2250,Z3553⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),Z2512,Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1901 u97 97),Z2757,Z3915⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4044,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 (R u23 Z1184 23) 32),(R Z2111 u97 97),Z3318⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,(R u32 (R u28 Z1413 28) 32),Z2271,Z3614⟩,⟨Z652,Z1780,(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨Z941,Z1965,(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨Z249,Z4079,Z249,Z249⟩,Z1236,(R u110 (R u98 Z2160 98) 110),Z3395⟩,⟨Z522,(R u95 Z1484 95),(R u126 (R u110 Z2363 110) 126),Z3665⟩,⟨Z724,(R u34 Z1813 34),Z2671,Z3848⟩,⟨(R u82 Z997 82),Z2016,Z2946,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1072 u87 87),Z2053,(R u126 Z3010 126)⟩,⟨⟨Z335,Z4116,Z335,Z335⟩,(R u28 (R u18 Z1290 18) 28),Z2226,Z3496⟩,⟨Z557,(R u127 (R u95 Z1598 95) 127),(R u63 Z2402 63),Z3738⟩,⟨(R (R u80 Z826 80) u96 96),Z1874,(R (R Z2724 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1114 82),Z2088,(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1379 95),Z2255,Z3578⟩,⟨Z624,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2538 u97 97) u114 114),Z3789⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z2782,Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1192 23),Z2117,Z3325⟩,⟨⟨(R Z483 u2 2),Z4163,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1453,(R (R Z2297 u46 46) u61 61),Z3620⟩,⟨Z660,Z1790,Z2636,Z3826⟩,⟨Z963,(R Z1984 u55 55),Z2904,Z3941⟩⟩,⟨⟨⟨Z302,Z4091,Z302,Z302⟩,Z1247,Z2179,Z3427⟩,⟨Z529,(R u32 Z1501 32),(R u110 Z2368 110),Z3684⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1827 98),Z2680,Z3860⟩,⟨(R u82 Z1012 82),Z2021,(R (R Z2959 u123 123) u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3995,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),Z2059,(R u28 Z3087 28)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R u28 (R u18 Z1302 18) 28),Z2231,Z3521⟩,⟨Z564,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R Z2460 u16 16),Z3758⟩,⟨Z830,Z1881,Z2745,Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1132 23),Z2094,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 (R u28 Z1399 28) 32),Z2259,Z3589⟩,⟨Z631,Z1764,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u82 Z910 82),(R u110 (R u98 Z1936 98) 110),(R u126 Z2793 126),Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4055,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1200 32),(R u34 Z2132 34),Z3335⟩,⟨(R Z510 u66 66),(R (R Z1469 u31 31) u61 61),(R u110 Z2307 110),Z3639⟩,⟨Z666,(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨Z309,Z4099,Z309,Z309⟩,Z1256,(R Z2196 u59 59),Z3458⟩,⟨Z536,Z1508,(R u126 (R u110 Z2374 110) 126),Z3703⟩,⟨(R u95 Z767 95),(R u98 Z1837 98),Z2691,Z3875⟩,⟨(R u23 Z1027 23),Z2029,Z2965,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3999,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2067,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u80 Z384 80),Z4127,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u82 Z1322 82),Z2240,Z3539⟩,⟨(R u28 Z579 28),(R u34 (R u1 Z1669 1) 34),(R u80 Z2479 80),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨Z186,Z4039,Z186,Z186⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2102,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 (R u28 Z1406 28) 32),Z2267,Z3596⟩,⟨Z637,Z1770,Z2604,Z3805⟩,⟨(R u23 Z924 23),(R u110 (R u98 Z1948 98) 110),Z2859,Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4060,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2152 98),Z3357⟩,⟨Z516,(R u95 Z1474 95),(R u110 Z2357 110),Z3649⟩,⟨(R Z692 u16 16),(R u34 Z1801 34),Z2654,Z3839⟩,⟨(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4106,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1267,Z2211,Z3464⟩,⟨Z545,(R u126 Z1533 126),(R u63 Z2388 63),Z3719⟩,⟨(R u80 Z808 80),(R u98 Z1841 98),(R Z2696 u114 114),Z3883⟩,⟨(R u23 Z1039 23),Z2041,(R Z2991 u62 62),Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
