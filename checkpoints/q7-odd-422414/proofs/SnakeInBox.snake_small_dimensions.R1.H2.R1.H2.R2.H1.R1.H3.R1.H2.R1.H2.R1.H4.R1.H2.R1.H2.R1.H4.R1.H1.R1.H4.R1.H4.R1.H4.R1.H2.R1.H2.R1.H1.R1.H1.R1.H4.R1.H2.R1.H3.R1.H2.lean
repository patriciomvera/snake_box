import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7046832169) (lf 5973401685) (lf 3178821)) (node (lf 5301723143) (lf 133603213615283) (lf 13060808272824643371042) (lf 3457393)) (node (lf 118207768879251) (lf 851282596235411612) (lf 16980484269) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 5302214727) (lf 139104060407996) (lf 14630469699))) (node (node (lf 10134560903) (lf 129205167022219) (lf 1794139) (lf 3178833)) (node (lf 88520417992841) (lf 7852236853) (lf 127008761233574) (lf 3416479)) (node (lf 5972893719) (lf 1630279) (lf 1666395090623021106) (lf 136350046027806)) (node (lf 270367) (lf 925769) (lf 3178765) (lf 128657222615126))) (node (node (lf 1812062219) (lf 11879686285) (lf 6241869909) (lf 3539291)) (node (lf 10403094675) (lf 450585) (lf 136355549880488) (lf 117657408552976)) (node (lf 10404098780955983101962) (lf 598087) (lf 13724936101522781667380) (lf 15704809578)) (node (lf 811043) (lf 120410953375891) (lf 3260709) (lf 131957099724906))) (node (node (lf 86321394720907) (lf 401425) (lf 778271) (lf 3539303)) (node (lf 1237015) (lf 846779546229620890) (lf 68727060930667) (lf 119856968712216)) (node (lf 6862900449933387776138) (lf 15772377291) (lf 16712106200) (lf 131953610063926)) (node (lf 6912548903) (lf 48934106587159) (lf 3309875) (lf 6912548903)))) (node (node (node (lf 1204363) (lf 15637749927) (lf 5973401625) (lf 3293509)) (node (lf 113809185431691) (lf 133603213598867) (lf 133056612294818) (lf 3424627)) (node (lf 100615582834823) (lf 1499295) (lf 62129722695729) (lf 10603487262)) (node (lf 10551960966121102983190) (lf 12322848423038629232654) (lf 3187075) (lf 16643981379))) (node (node (lf 11208351879) (lf 3288703019) (lf 12765570287955625001034) (lf 3277139)) (node (lf 720655664502898824) (lf 16443220149) (lf 62129454243881) (lf 3408255)) (node (lf 720660063086346376) (lf 56630151012359) (lf 133605898215603) (lf 1523747)) (node (lf 2214797329) (lf 1728595) (lf 3326235) (lf 138552827412566))) (node (node (lf 5033385995) (lf 8707709976289488486540) (lf 8389369941) (lf 3408225)) (node (lf 14161207443) (lf 335897) (lf 58830516477995) (lf 133050571571216)) (node (lf 102815008792731) (lf 860233) (lf 139104664576181) (lf 16241680498)) (node (lf 1859747) (lf 119861130453138) (lf 3309863) (lf 133057014022256))) (node (node (lf 95118293082253) (lf 7583703081) (lf 6376054863) (lf 3342697)) (node (lf 30238650343447) (lf 4094009373) (lf 1639371844329750572) (lf 133051108442136)) (node (lf 85837127663781805736280076) (lf 120410416439435) (lf 68727329366077) (lf 1523779)) (node (lf 88859811120682653817520134) (lf 12617996333166656798742) (lf 3473719) (lf 88859811120682653817520134)))) (node (node (node (lf 1105927) (lf 1044931881915957384) (lf 8120901705) (lf 3293511)) (node (lf 113810124955787) (lf 8929061900174174208146) (lf 1612345848116297766) (lf 3252619)) (node (lf 118209782145171) (lf 401441) (lf 16175169712) (lf 10603749406)) (node (lf 10805829775) (lf 113813011087502) (lf 3293443) (lf 126457662455886))) (node (node (lf 13356032135) (lf 3288702989) (lf 121510733439131) (lf 3424599)) (node (lf 792721505079361672) (lf 3691405351) (lf 13282196222757367775272) (lf 3539327)) (node (lf 972865490711134344) (lf 127008023109831) (lf 133605831098546) (lf 13825761358)) (node (lf 88521357598865) (lf 63228026216531) (lf 3408159) (lf 133055537627226))) (node (node (lf 10403045515) (lf 2886000655) (lf 16980353243) (lf 3539297)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 1630361895557480490) (lf 86871619387416)) (node (lf 102814874558603) (lf 50033081278475) (lf 138555110105268) (lf 16912769148)) (node (lf 1417379) (lf 6241820755) (lf 3326251) (lf 138554706460786))) (node (node (lf 2080514063) (lf 131953275011240) (lf 6241853473) (lf 3539307)) (node (lf 47830836371475) (lf 11658900734476825231388) (lf 16175177963) (lf 10940022812)) (node (lf 121506572230805) (lf 1810635) (lf 1711436585662906428) (lf 15436562534)) (node (lf 127005875298439) (lf 119311441649815) (lf 3309885) (lf 127005875298439)))) (node (node (node (lf 2617434119) (lf 10994736873683535806474) (lf 136903762043033) (lf 3342667)) (node (lf 927828394254614662) (lf 7852171315) (lf 127558852821190) (lf 3187075)) (node (lf 6715326495144419672198) (lf 680003) (lf 63228563054643) (lf 126454441230366)) (node (lf 2214846493) (lf 647241) (lf 3482023) (lf 136353267253326))) (node (node (lf 92919001391241) (lf 11879686315) (lf 120960977617050) (lf 3359067)) (node (lf 5570224147) (lf 1396146124410372118) (lf 136904835915945) (lf 10939924496)) (node (lf 17044376608779) (lf 126458200178887) (lf 68727329415221) (lf 14631067738)) (node (lf 1335331) (lf 102157552558725185994768402) (lf 3522847) (lf 131956831289446))) (node (node (lf 13624369291) (lf 166029074677774) (lf 138553297944732) (lf 3359079)) (node (lf 99516339626131) (lf 103916399648923) (lf 129758144315562) (lf 12483493912)) (node (lf 120407194820747) (lf 12175328513094792527882) (lf 1693419988130267224) (lf 117659958689846)) (node (lf 1482925) (lf 7852499029) (lf 3506479) (lf 1482925))) (node (node (lf 43432789794827) (lf 63225610002451) (lf 1859683) (lf 3342701)) (node (lf 47832447049751) (lf 139100906021037) (lf 15906726061) (lf 117658213859356)) (node (lf 8117288054694580748428) (lf 1810573) (lf 139104127525053) (lf 16644522104)) (node (lf 1384489) (lf 118761685926038) (lf 3473729) (lf 1384489))))) (node (node (node (node (lf 1138823) (lf 860201) (lf 66526426882133) (lf 3195205)) (node (lf 5301854223) (lf 133602810945683) (lf 133606435250403) (lf 3482023)) (node (lf 87421443301511) (lf 1135011022429913260) (lf 1135039063399415980) (lf 133051376877596)) (node (lf 1302559) (lf 5302214671) (lf 1139544861982818492) (lf 15435874371))) (node (node (lf 11208302727) (lf 837764100167843978) (lf 51133398278219) (lf 3244369)) (node (lf 97316511015049) (lf 12685058227) (lf 1908841) (lf 3539325)) (node (lf 119307817394327) (lf 56630687899719) (lf 134706483716307) (lf 138549069316126)) (node (lf 2214830105) (lf 598033) (lf 3211535) (lf 131955757547606))) (node (node (lf 2885804043) (lf 15906250925) (lf 8389369947) (lf 3244381)) (node (lf 14161191059) (lf 991287) (lf 1925227) (lf 126453501706256)) (node (lf 10404368996933625331722) (lf 5973286983) (lf 13724936103172250435636) (lf 16107044899)) (node (lf 1368227) (lf 133605092909203) (lf 3309861) (lf 133056611369066))) (node (node (lf 9731940491) (lf 925745) (lf 6376087639) (lf 3178857)) (node (lf 17044108140563) (lf 1548349) (lf 62129722712109) (lf 126454038577176)) (node (lf 8043618172539877081226) (lf 14698504331) (lf 16712007896) (lf 133053121708086)) (node (lf 3691307015) (lf 47834326425623) (lf 3326259) (lf 3691307015)))) (node (node (node (lf 1335435) (lf 11879653513) (lf 66526426882121) (lf 3342661)) (node (lf 87420906365063) (lf 6863008549520194945170) (lf 1892455) (lf 3277173)) (node (lf 118207768879239) (lf 12483739806) (lf 1657386792527921200) (lf 10940039198)) (node (lf 10551960966121102983182) (lf 113813078204559) (lf 3195139) (lf 16912449603))) (node (node (lf 13355835527) (lf 4094009387) (lf 12765570287955625000986) (lf 3293523)) (node (lf 792713258540826760) (lf 16443154581) (lf 66527500755017) (lf 3441023)) (node (lf 7969714099905612644488) (lf 56630687883271) (lf 134156727894226) (lf 1523875)) (node (lf 270361) (lf 50033618231379) (lf 3375389) (lf 126458467762266))) (node (node (lf 5033517067) (lf 3288686631) (lf 6241820701) (lf 3440993)) (node (lf 12013756563) (lf 991273) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 120407194837147) (lf 7047159881) (lf 139104933028021) (lf 16643981347)) (node (lf 368681) (lf 133055269986450) (lf 3162411) (lf 136355548954736))) (node (node (lf 10537279629) (lf 132503030833297) (lf 6376054815) (lf 3359083)) (node (lf 47830836387863) (lf 8389107757) (lf 1639378441399517228) (lf 136349643374616)) (node (lf 85837127663781805736230924) (lf 129206509461643) (lf 68726792364093) (lf 13825949774)) (node (lf 100616656707719) (lf 12617996332616565440534) (lf 3506487) (lf 100616656707719)))) (node (node (node (lf 1543626759) (lf 1400875) (lf 5973286937) (lf 3342663)) (node (lf 113810124955783) (lf 1482805) (lf 1612345848116068390) (lf 3375481)) (node (lf 118208171532423) (lf 175925887369248) (lf 16175136944) (lf 113260301500446)) (node (lf 10671546511) (lf 13893189774) (lf 3326211) (lf 128656685744206))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 120410684874907) (lf 3490135)) (node (lf 1204243) (lf 3691405335) (lf 13282196226605859799080) (lf 83572547584016)) (node (lf 972865490711117960) (lf 118211393151111) (lf 2007157) (lf 14362001443)) (node (lf 88521223381137) (lf 50033618214931) (lf 3440927) (lf 136354072559706))) (node (node (lf 11476787339) (lf 166029477363750) (lf 14832853149) (lf 3162467)) (node (lf 46732801187861) (lf 12685107371) (lf 130307900137643) (lf 10200834072)) (node (lf 120407060603019) (lf 58829174300683) (lf 2039929) (lf 12483739702)) (node (lf 1482915) (lf 7852433491) (lf 3359023) (lf 138555109113976))) (node (node (lf 43432789811215) (lf 1466419) (lf 761889) (lf 3178861)) (node (lf 47832446984211) (lf 103916399665309) (lf 132507057873069) (lf 100066027552796)) (node (lf 121506572230797) (lf 1941707) (lf 1711436585126035516) (lf 15704997994)) (node (lf 819747502366670982) (lf 118211661586583) (lf 3350935) (lf 819747502366670982)))) (node (node (node (lf 4764917767) (lf 102815948431499) (lf 16644776150) (lf 3359055)) (node (lf 1187857) (lf 499765) (lf 127558852821158) (lf 3219847)) (node (lf 7895918115861830975622) (lf 811075) (lf 1666395641519816786) (lf 128653464518686)) (node (lf 2214846493) (lf 925775) (lf 3514795) (lf 138552290541646))) (node (node (lf 92368641532038) (lf 12684992683) (lf 120960977551514) (lf 3391835)) (node (lf 3422773267) (lf 100617260679318) (lf 136905372803241) (lf 100065222246416)) (node (lf 50029859676187) (lf 117661570228358) (lf 68727597867093) (lf 15435874339)) (node (lf 319523) (lf 102158438002440724053245970) (lf 3178789) (lf 133056342933606))) (node (node (lf 13624500363) (lf 1450033) (lf 778331) (lf 3424615)) (node (lf 99516339658901) (lf 12550824107) (lf 1062978719843958954) (lf 10201096216)) (node (lf 120409073901723) (lf 14698537163) (lf 136905641238745) (lf 119858981978166)) (node (lf 98967590600866) (lf 7852433429) (lf 3522863) (lf 98967590600866))) (node (node (lf 5301723147) (lf 11289650596080848748562) (lf 63229100089443) (lf 3285391)) (node (lf 47832446984199) (lf 139100906021021) (lf 16980517101) (lf 119857237147676)) (node (lf 8117414157133615939732) (lf 1941645) (lf 139104597410012) (lf 16912957564)) (node (lf 335911) (lf 118761685827734) (lf 3506497) (lf 335911))))) (node (node (node (node (lf 1204359) (lf 11879653543) (lf 5973401673) (lf 3227973)) (node (lf 81605370651179753903570950) (lf 133603213631667) (lf 128658297348258) (lf 3506545)) (node (lf 100615985504407) (lf 1532087) (lf 1974385) (lf 136349911810076)) (node (lf 18144022454287) (lf 5302181903) (lf 3129438) (lf 15704342595))) (node (node (lf 13355786375) (lf 1053936882281627786) (lf 51133398278171) (lf 3260753)) (node (lf 97317584773263) (lf 16443154611) (lf 66528037642343) (lf 3359103)) (node (lf 119307817394325) (lf 56630687948871) (lf 134706483716275) (lf 12214255651)) (node (lf 2214830097) (lf 925713) (lf 3277077) (lf 133055269191766))) (node (node (lf 5033287691) (lf 12684992653) (lf 6241869853) (lf 3318163)) (node (lf 10403111059) (lf 434201) (lf 59930565173323) (lf 128652524994576)) (node (lf 87421711769747) (lf 7047028807) (lf 139104933028083) (lf 16107462768)) (node (lf 1400995) (lf 133605361344659) (lf 3326245) (lf 136355146301546))) (node (node (lf 10537246859) (lf 3288702993) (lf 6376087631) (lf 3211625)) (node (lf 30238247673875) (lf 4094074909) (lf 68726792478765) (lf 128653061865496)) (node (lf 1286173) (lf 15772246155) (lf 2072701) (lf 136351656640566)) (node (lf 6912663591) (lf 12617996333166656897094) (lf 3408183) (lf 6912663591)))) (node (node (node (lf 1335443) (lf 15637815465) (lf 8120901717) (lf 3162439)) (node (lf 113809185431687) (lf 8929061901273753084066) (lf 56631493189671) (lf 3309941)) (node (lf 118209782161559) (lf 499761) (lf 16175169768) (lf 100066161770526)) (node (lf 10551960966121102950414) (lf 13893189830) (lf 3227907) (lf 117661569302606))) (node (node (lf 11208417415) (lf 7315234859) (lf 12765570287955624935450) (lf 3342675)) (node (lf 792721505079378060) (lf 1098981675319574676) (lf 66528037642281) (lf 3473791)) (node (lf 972865490711134356) (lf 98530627489893313900199942) (lf 134156727894194) (lf 1335363)) (node (lf 270353) (lf 63227757764691) (lf 3490077) (lf 128657491050586))) (node (node (lf 9597722763) (lf 3288686607) (lf 8389369885) (lf 3490145)) (node (lf 14161240211) (lf 991257) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 102814874558611) (lf 1663051) (lf 136355885498548) (lf 16644333688)) (node (lf 1315079681447624738) (lf 133055538421906) (lf 3244331) (lf 138554572243056))) (node (node (lf 11611119757) (lf 132503030800529) (lf 6375989279) (lf 3391851)) (node (lf 47832447000599) (lf 8389107741) (lf 1639378441600868396) (lf 138548666662936)) (node (lf 121506840682651) (lf 129207314768011) (lf 1711436585663037532) (lf 14362820694)) (node (lf 127005875314855) (lf 119311441748167) (lf 3522871) (lf 127005875314855)))) (node (node (node (lf 2617368583) (lf 7181017131) (lf 8120901657) (lf 3162443)) (node (lf 711647915559436422) (lf 434227) (lf 1612345298024710182) (lf 3424633)) (node (lf 118209782210711) (lf 581699) (lf 132506990739632) (lf 117658348077086)) (node (lf 720663361889681550) (lf 13893157006) (lf 3350935) (lf 131955220676686))) (node (node (lf 84122371432583) (lf 7315365933) (lf 120960977617098) (lf 3539287)) (node (lf 1812127763) (lf 3691307031) (lf 136905372803303) (lf 85771570872336)) (node (lf 1269787) (lf 127007486173319) (lf 68727597867123) (lf 14362632278)) (node (lf 88521290514584) (lf 63227757748243) (lf 3473695) (lf 138553095848026))) (node (node (lf 13624270987) (lf 166029477363726) (lf 139103053766813) (lf 3309923)) (node (lf 10182981059645284720658) (lf 12685107355) (lf 129758144512202) (lf 10939990040)) (node (lf 120409073885339) (lf 58829979607051) (lf 8121131097) (lf 12214362166)) (node (lf 1417385) (lf 7852466261) (lf 3440943) (lf 1417385))) (node (node (lf 5301739535) (lf 63225610018867) (lf 729121) (lf 3244397)) (node (lf 30238650327047) (lf 139100906021045) (lf 16980484331) (lf 12483526684)) (node (lf 121508719730837) (lf 1663117) (lf 139104664527037) (lf 16107651184)) (node (lf 1035927981128999074) (lf 118761685926086) (lf 3375425) (lf 1035927981128999074)))) (node (node (node (lf 4765048839) (lf 129205167038635) (lf 14564376728) (lf 3457359)) (node (lf 79724190736521) (lf 434197) (lf 1044962122311188646) (lf 3375485)) (node (lf 7896026205551422750854) (lf 696393) (lf 1666395641519816754) (lf 131951999451166)) (node (lf 2214846489) (lf 647185) (lf 3547567) (lf 119861129461846))) (node (node (lf 92369178402950) (lf 15906218155) (lf 120410617757850) (lf 3473755)) (node (lf 5570256915) (lf 450613) (lf 131957033582760) (lf 12483428368)) (node (lf 50029859659795) (lf 126457663250566) (lf 68727597867061) (lf 15436374118)) (node (lf 352291) (lf 102158438020455122562727954) (lf 3195173) (lf 136354877866086))) (node (node (lf 7453250302387237781643) (lf 401453) (lf 778327) (lf 3457383)) (node (lf 98966248267922) (lf 12550824091) (lf 129207784521898) (lf 113259898847256)) (node (lf 120409073868947) (lf 15772278987) (lf 136905574121688) (lf 126456051843126)) (node (lf 1368103) (lf 1761367) (lf 3162419) (lf 1368103))) (node (node (lf 2080497671) (lf 11289920812058490978322) (lf 13060772241828601151522) (lf 3375473)) (node (lf 87421443301523) (lf 139100905971869) (lf 139104396091565) (lf 126454307012636)) (node (lf 8117414157133615939724) (lf 129757137682572) (lf 139104597409980) (lf 13825065027)) (node (lf 7046766631) (lf 118211594469526) (lf 3522881) (lf 7046766631))))) (node (node (node (node (lf 1335431) (lf 11342766217) (lf 8120901719) (lf 3260741)) (node (lf 87420906365067) (lf 133602945163411) (lf 133056343859362) (lf 3391859)) (node (lf 118208171548823) (lf 1532063) (lf 7584194665) (lf 138548935098396)) (node (lf 17044242358287) (lf 43435743043599) (lf 3162371) (lf 16241279043))) (node (node (lf 10134610055) (lf 1417261) (lf 50033349713947) (lf 3162451)) (node (lf 6493974569610265067656) (lf 12685058197) (lf 62129454243913) (lf 3383707)) (node (lf 119307280490633) (lf 47834057990151) (lf 134706483585203) (lf 12215148598)) (node (lf 270365) (lf 1513271052682723344) (lf 3244315) (lf 136353804124246))) (node (node (lf 2885902347) (lf 15906349229) (lf 68725718605853) (lf 3375457)) (node (lf 12013723795) (lf 991285) (lf 59930564976683) (lf 131951059927056)) (node (lf 87421711769739) (lf 729161) (lf 136905641320629) (lf 16241279011)) (node (lf 1466531) (lf 133055538446547) (lf 3162407) (lf 138554169589866))) (node (node (lf 11610988683) (lf 7583703085) (lf 6376087583) (lf 3309929)) (node (lf 17044108140551) (lf 8389107765) (lf 68727060930605) (lf 131951596797976)) (node (lf 85837127663781805736280084) (lf 129207314800843) (lf 68727329366109) (lf 138550679928886)) (node (lf 6912532487) (lf 12617996333166656897046) (lf 3424567) (lf 6912532487)))) (node (node (node (lf 89070240874630) (lf 15637749897) (lf 5973385241) (lf 3211591)) (node (lf 113810124972175) (lf 8929043885775664726162) (lf 1612345848116297798) (lf 3342709)) (node (lf 118208171532435) (lf 499745) (lf 132506990739632) (lf 12483543070)) (node (lf 10551960965571011592206) (lf 113813011087502) (lf 3260675) (lf 119860592590926))) (node (node (lf 13355901063) (lf 4094042157) (lf 12765570287405265141786) (lf 3359063)) (node (lf 792721505079378056) (lf 1499191) (lf 13282160193960348811304) (lf 3506559)) (node (lf 972861642219094152) (lf 98531217785703672605851654) (lf 134156727763122) (lf 13825064995)) (node (lf 88521357631633) (lf 63227623530515) (lf 3359007) (lf 131956025983066))) (node (node (lf 11476770955) (lf 3288653839) (lf 12839492372788973043740) (lf 3514795)) (node (lf 14161436819) (lf 11511308763640348606488) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 120407060603027) (lf 58829979639883) (lf 138554908754100) (lf 16912449571)) (node (lf 1384611) (lf 5973385299) (lf 3309867) (lf 136355683172466))) (node (node (lf 1171471) (lf 97318323159184) (lf 761945) (lf 3457387)) (node (lf 30238650327059) (lf 68723570745373) (lf 139104396091627) (lf 86871887822876)) (node (lf 86322065875085) (lf 1053962173398212746) (lf 1711436585663037500) (lf 14631256154)) (node (lf 127004935774343) (lf 119311441748119) (lf 3211577) (lf 127004935774343)))) (node (node (node (lf 4764852231) (lf 7181000715) (lf 103972048106303450790821912) (lf 3244363)) (node (lf 927820697673220230) (lf 4094074931) (lf 128108608643271) (lf 3449251)) (node (lf 118209782145159) (lf 614467) (lf 1990771) (lf 119857371365406)) (node (lf 1318945) (lf 113813011087502) (lf 3449251) (lf 133054732320846))) (node (node (lf 92919001325703) (lf 7315234829) (lf 990912328639266970) (lf 3211609)) (node (lf 3422740499) (lf 30239992635415) (lf 132506789404841) (lf 86871082516496)) (node (lf 17044376608787) (lf 127008023044231) (lf 68727329415253) (lf 14630469667)) (node (lf 88521290481808) (lf 63228026183699) (lf 3490079) (lf 128658296356966))) (node (node (lf 11476885643) (lf 166029477330958) (lf 16980353181) (lf 3342691)) (node (lf 86321931657363) (lf 103916399648939) (lf 129758144512170) (lf 100065759117336)) (node (lf 120407194820755) (lf 12175256455500754599946) (lf 8121032793) (lf 113261912113206)) (node (lf 1482921) (lf 5973385237) (lf 3457327) (lf 1482921))) (node (node (lf 2080497675) (lf 63225475784723) (lf 1585318752055656480) (lf 3309933)) (node (lf 47830836371463) (lf 103916399599773) (lf 139104127639725) (lf 113260167282716)) (node (lf 6936696433977169445004) (lf 1941725) (lf 139104664395965) (lf 16241868914)) (node (lf 1035920284480454790) (lf 972895731106496662) (lf 3408193) (lf 1035920284480454790)))) (node (node (node (lf 9597689991) (lf 129204227498123) (lf 16644776088) (lf 3490127)) (node (lf 97316511015053) (lf 958517) (lf 127558852591782) (lf 3391869)) (node (lf 1253401) (lf 178126521434178) (lf 1666395641519685682) (lf 133051511095326)) (node (lf 2214846481) (lf 7583948817) (lf 3383707) (lf 126458199326806))) (node (node (lf 1138699) (lf 12685025453) (lf 1810525) (lf 3490139)) (node (lf 5570453523) (lf 450601) (lf 136355080093864) (lf 113259361976336)) (node (lf 50029859659787) (lf 126458200121478) (lf 13724918087124272185396) (lf 15704342563)) (node (lf 417827) (lf 133605361377491) (lf 3227941) (lf 138553901154406))) (node (node (lf 1206988890464952330) (lf 401449) (lf 778319) (lf 3506535)) (node (lf 98966516703378) (lf 12550758555) (lf 1941613) (lf 117657945423896)) (node (lf 120409073868939) (lf 13893197963) (lf 16712106216) (lf 128655075131446)) (node (lf 3691323431) (lf 48934106587207) (lf 3277107) (lf 3691323431))) (node (node (lf 43432789794823) (lf 133602945179827) (lf 13060808270625620115490) (lf 3408241)) (node (lf 100615582834835) (lf 139100905906333) (lf 16175177901) (lf 128653330300956)) (node (lf 8117414155484147122316) (lf 1695823) (lf 139104597278908) (lf 14362001475)) (node (lf 401449) (lf 1777753) (lf 3547567) (lf 401449))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e623eac3bf07e9 0x1f663e587d78736 0x1f6e18a831b091d 0x1f760dd81c10921) (w 0x16ba32cc6a70cb1 0x1f7e2fa85af8d4e 0xe4a3f0c6970ba9 0x1a9c2fa47e380a6)) (q (w 0x17f62ce85fc8fcb 0x1f9e32d86970b65 0xe5234ac6970d29 0x120c24c47e9804e) (w 0x1fb625285588fd7 0x16123f7c5af0c8d 0xe4a2cfc59f0d4a 0x1a9c35247f180de))) (q (q (w 0x1fd62c286470fe7 0x1fde38e83a50d6d 0x73430486450b85 0x19723fdc31f0ff3) (w 0x1ff624a865d8b32 0x1fb42c287f30d25 0x174e3f285d28fdb 0xe323f9c3f30719)) (q (w 0xcc41c647ff8642 0x200e10484c09003 0x10ec402c0510725 0xd741c9480786d2) (w 0x202e2ce85b89013 0x19d2406c08d0729 0x13ae27585bf0d22 0xe52407c1e504a5)))) (q (q (q (w 0x111438048118052 0x1abc2c248138f5e 0x16142ce86b0902b 0x1a0c2da45b98b72) (w 0xc841ca48178bae 0x206e04783949033 0x1e7240ec06f1031 0x1c5a40fc45b08ba)) (q (w 0x3a410c45b08c2 0x1eaa411c1c70512 0x1772412c79d0662 0x13bc28645dd8d32) (w 0x20a620c8562904f 0x632415c5450a5d 0x19223efc3130fbe 0x3a416c69f0d42))) (q (q (w 0x193c326482f8e6a 0x18722fdc5fb0c9b 0x193c30f461d8d06 0x179a418c5d90c3f) (w 0x1a842fb45978b2e 0x118c38b45f78d3e 0x53c0a9800e9067 0x18e63538638906b)) (q (w 0x20d43b748378c8e 0x1ce400748358e56 0x5540a681510e73 0x1d440074835906a) (w 0x1cae395800e9073 0x161241dc145028e 0xd6c21d46ab8d56 0x2443c7483d88a2))))) (q (q (q (q (w 0x16642eb483f8e72 0x17e62fc82571083 0x1cd43c68091001d 0x17aa421c45f08ba) (w 0x1a5c31845eb8b36 0xfa4422c5b30c63 0x18be353862e908f 0x17ae2db85eb0571)) (q (w 0x1ab2393c727001d 0x175e2c285d70d06 0x16742ed484984ae 0x1d6416187a68b3b) (w 0x1d6420387648bb7 0x2136350869e9097 0x15822cdc59b0b6d 0x1a6c2de45b78832))) (q (q (w 0x76a2f7c1cd0bde 0x180418f47358e6a 0x1d463a881da909f 0x16560e685950b89) (w 0xa7618f829d0ff1 0x1d4a2e2c5450ac1 0x17ec18947f9860e 0x214622e876c8bf7)) (q (w 0x732429c3c107f1 0x151429644eb89d6 0x215e24184d690ab 0x186a2fcc5f90625) (w 0x2166323861b8d4e 0xe5242dc6a10c75 0x18742da485d8662 0x1e8c25a879e90bf)))) (q (q (q (w 0x179e3f085e690c3 0x1c523f0c8470319 0x119c3ce48339066 0x1eaa419c83308d6) (w 0x1f9435248478762 0xbb4352c5850626 0xb3e2f782ce8fcb 0x1c522f7c731001d)) (q (w 0x1c6a398c45d08c2 0x118438f886388f6 0x219e230870a90cb 0x632434c45302f1) (w 0x7da435c257102e 0x82428941f78386 0x193c357486d840a 0x21be2dc818c8d5f))) (q (q (w 0x19aa2ccc5990d01 0xcd41ca466b8d4e 0x1a9e25185128d03 0x1442344c6970d11) (w 0xccc1ca487189be 0x1d6c0f287aa90e7 0x21de1d287a290eb 0x96243cc02f0729)) (q (w 0x1a642c345e78bce 0x73400085bb10f7 0x21fe10a821710fb 0x1dac387808f0d79) (w 0x220e29a87209103 0x1442343c6a10d0d 0xb0c3e2488584b6 0x220e4418722910f)))))) (q (q (q (q (q (w 0xc4a444c34d0995 0x22e9c2550ba6 0xe4a2c3c5890b0e 0x14d428f458986d2) (w 0xb0416186ea9117 0x7d60e181f48dd7 0x1e62446c45f0ead 0x117c3c7488f88be)) (q (w 0xc841fb489188b6 0x224e16086de87ef 0x121a44ac1e50929 0x16426e44878392) (w 0xd9c1cb489780ae 0x226e1b383929133 0x2276029805509b9 0x1e5244fc45d0f19))) (q (q (w 0x13bc26b48a1874a 0x117c23087129147 0x229e4108367114b 0x15ea454c5330af5) (w 0xe9438e48ab89de 0x22be230870c915b 0x227a458c4510869 0xf0421e489f88be)) (q (w 0x219c00748b382ba 0x146c26f88a890cf 0x22d60ae84389153 0x15ea45bc6830cdd) (w 0x19b245cc5810552 0x116c41f466d8d42 0x20fe448837f0126 0x1dba45dc4df0995)))) (q (q (q (w 0x96c28948bd88b6 0x189e34c8626917f 0x1a6430a48c18c02 0x230e1b3843c8c2b) (w 0x231613182610d8d 0x10f2463c4e10ae5 0x1a5c32d48c9877e 0x144410684be8cb7)) (q (w 0xccc1fe44bf8a1a 0x232e1b884388d2f 0x132a466c35b071d 0x128c2b148a99152) (w 0x234645b84ce919f 0x952469c027071d 0x1b5400748d59082 0x443d86008dab))) (q (q (w 0x73c0074601863e 0x145612d8514839f 0xfe22fdc5fb08ed 0xd8421d487b877e) (w 0xd9c1c648d788a2 0x236e03886ba91b3 0x1fea46ec3790155 0xb1c16583db046e)) (q (w 0x59c0b485710ae6 0x11da11bc5ab0d3a 0x10f21edc1890fde 0x1a842d845ab9196) (w 0x1fd63fa84769197 0x10a446fc85b0d51 0x116c22188e18b0a 0x23961a8860091c7))))) (q (q (q (q (w 0x664176813b046d 0x239e241852a846f 0x23a615285270a99 0x144a475c4e10995) (w 0x232c31d48ed896a 0xecc1d586008c77 0x232e12d86a68757 0x23be1a7813b0859)) (q (w 0x18f2478c3770a19 0x1344214866f0d06 0x7c01e466f869e 0xff200fc0b1015a) (w 0x110c21646838662 0x201602c880491e7 0x23d6215883708ed 0xd642c985f30c31))) (q (q (w 0x13d426a48f78002 0xe4a47dc35d11f3 0x1bc1c848fd86b6 0x7b425b849a8723) (w 0x182c1cc831e91ff 0x161435786329203 0x1612481c3e90d5f 0x11343fa49058d52)) (q (w 0x242622187f4920f 0x161434f86a10d51 0xc7a350c56d0d3f 0xd4094460b8c16) (w 0x242e34e856e8d53 0xe4a486c5f70ae5 0x193c319490f8112 0x240e07c89028c67)))) (q (q (q (w 0x1612488c2211045 0x17fc2f646ad8d5a 0xfd401783f88bdb 0xe4c015838c8bff) (w 0x1a5c19988d29227 0x17fc19e83f491a7 0xe34489833e922b 0x246607c8188922f)) (q (w 0x123a48dc6af07c9 0x18c41f3491d894a 0x12e42b1491f8c96 0x12e40f6849a9243) (w 0x151c13f852c9247 0x1816302831e924b 0x249e24d80310675 0xcd425049298932))) (q (q (w 0x126440184a09257 0x157625a855c9007 0x1362496c5450af5 0xd7448b492f8fc6) (w 0x151c13f852e9263 0xff4086841e9267 0x182418f493587ea 0x14c415285508c13)) (q (w 0x7f425949378a56 0x14420fec48f092a 0x230418f49398472 0x18fe327863e9183) (w 0x136249dc15f0879 0x128c24749399272 0x24be1b5892e927b 0x237e2c288df0855))))))) (q (q (q (q (q (q (w 0x24fe12d84a30a1d 0x14324a0c33107e9 0x7242424943896a 0xa460e38290890b) (w 0x12220f9c1c303e5 0x71c14744898392 0x88e0e28222851f 0xa32112c1c50449)) (q (w 0x71c145428d838e 0x20fe41f88208517 0xd5a1acc31706b1 0x6f410c4357862e) (w 0x9f60df827c8433 0xef213dc1bf04f5 0xc641dc43bd8632 0xeee18c83ba8773))) (q (q (w 0xcba0f4c1bb03d1 0xc54196432f862a 0x11fe0e0847e865b 0x120223ec1c108f9) (w 0x210c39844818382 0x23ce22d88f29087 0x21fa47bc31711ed 0xc5c472487f837a)) (q (w 0x242622d890891cb 0x23d21d5c3190755 0x164400048f588b6 0x164e2c980008b23) (w 0x22c5c58b0001 0x163c000458d8b1a 0x163e2dd81cc8003 0x7322ddc5bd0399)))) (q (q (q (w 0x17040e645bd8b7e 0x7362e181cc8b7f 0xc7a2e0c603063d 0x1ac42c2431f8c0e) (w 0x16b632785ac8b0b 0x18322e1c6990ca5 0x1a642e346038d32 0x172e34c85ca8b8f)) (q (w 0x16ea2c5c69b0b15 0x1a6c2e045bb8d36 0x1636348858c8b83 0x18122dec6910b79) (w 0x19ec31246058d22 0x633d80008c0f 0xc7a2dfc67b0b7d 0x1914308431f8cf6))) (q (q (w 0x1846322862a8c1b 0x18222c8c6450b21 0x17cc2d446098c8a 0x17462f985d08b53) (w 0x164a2f1c5f30bc5 0x70c00745938be6 0x74e0e9800e8387 0x3a0e4c1c9001d)) (q (w 0x71400741b98372 0x71e0e3800e838b 0x3a0e8c1d1001d 0x1c2c00745f38e5a) (w 0x18ae39e800e8c4b 0x3a322c749001d 0x1bc4007464f8e8a 0x19ee3a6800e8ca7))))) (q (q (q (q (w 0x3a348c741001d 0x1c0ed400f8d72 0x2e00581da800f 0x11fa006c00d03b5) (w 0xc6c23e41db8636 0x11fe18d848088fb 0x240a240c46b1231 0x61c1c4469988d6)) (q (w 0x18c430e842f07d6 0x241435586ad10b6 0x1ac60f8828a8d37 0x33c0e383370791) (w 0x2c00381c68d73 0x1c2e1b883928de3 0x1cb61e480cf0a59 0x1fea39ec3770a21))) (q (q (w 0x13ec25f4741868e 0x1d262c885e08e8b 0x12023a6c35b122d 0x217c0c549038276) (w 0xbac2ca49198712 0x251e1a68392928b 0xc4a4a4c4790995 0x3241e4490d921a)) (q (w 0x16e62dc81889297 0x23c24a6c5930c59 0x96c486494f896a 0x12d4286851309be) (w 0x25461b98580921b 0x160425b823f04dd 0x254e27d850d0a22 0x15c24aac33707f9)))) (q (q (q (w 0x13142b649578d3e 0x256642684290a36 0x147a4adc61d0711 0xbec2bf495d84e6) (w 0x13a4304867692bf 0x19942574677846a 0x139c3fd45bb8b76 0x164c309832e8ccb)) (q (w 0x258e1d483f892c3 0x259609d84470855 0x15324b3c2a90b01 0x30406e49698552) (w 0xff24b5c18102fa 0x25a42c0496d8056 0xdc426a49698af6 0x132c11684ec92df))) (q (q (w 0xeee46083ba92e3 0x12ba460c34f11c1 0x41c1fc48e18406 0x25d622b858092e7) (w 0x25de288823f0b01 0x15b233cc5950cf1 0x3241e6497989c2 0x13a24bdc3fb07ea)) (q (w 0xbac0e644e98cea 0x25fe241893692fb 0xc9c1f480130711 0x260624184d4864f) (w 0x127a2a0c29f0a81 0x15042ac498383da 0x26162a4852c8a83 0xf941f480b90779)))))) (q (q (q (q (q (w 0x26261b6843a930f 0x15624c5c14b0871 0xacc13d48e191c2 0x1814321844e8567) (w 0x146c05f83b8889f 0xd8426a46438a3a 0xdd4054498d89e2 0x255608b8954931f)) (q (w 0x11da4c8c5950cd1 0x88a4c9c571105a 0x57c4c449958476 0x266616a8580932f) (w 0x89248fc91f08ed 0xaa42a8499b80b6 0x267e1b88980933b 0x3424d0c33707f5))) (q (q (w 0x3341e549a381ae 0xc941f249a58876 0x26a62aa8570934f 0x258a11bc447046d) (w 0xea428f49ab81c2 0x26be27d8968935b 0x250a4d8c37709a9 0x159c26549b389de)) (q (w 0x26d601881f28acf 0x10ec1d4834d1151 0x26d424c48a98872 0xffc2b049b58936) (w 0x26e6278850c936f 0x26ee1da80f107d5 0x26824dec4f109a9 0x12d42b149bf822e)))) (q (q (q (w 0x26964d284349383 0x190a4e1c14f0871 0x7f419283810ace 0x27162a5855e8acf) (w 0x15fa47cc36111f1 0x26624e3c54b05ea 0x146a4e4c8d709ea 0x25ca4e5c6ab0d12)) (q (w 0x128c24949cd8752 0x274617f8580939f 0x4c24e9c4bb0ac5 0x8e413749d58072) (w 0x276623c84d693af 0x1abe35783b1134d 0x14c24d3c5470ac1 0x114449649db878a))) (q (q (w 0x277e123857e93bb 0x10d24f0c4df0af9 0xefc4f1c37706e6 0x151c140852e93cb) (w 0x27964f289dc93cf 0x24b24f4c4fd0af9 0x27b622889eb89f6 0x163a396c72d0a55)) (q (w 0xd741c649ef8b86 0x1ffe1a687fe93e3 0x157a4f9c20d0979 0xd6c40049f58a66) (w 0x27e61ad89a493ef 0x6c02480b511ed 0xf9c1f284290856 0x27ee11e822291ef))))) (q (q (q (q (w 0x1fa619987e907f5 0x1856427861506b1 0x13cc4fec26b0a21 0x28061b4838c93ff) (w 0x1852134c2690b29 0x114c21d4a038092 0x14e413a851c940b 0xf9400d832e940f)) (q (w 0xec447b4a0987ce 0x282e3f184dc91ef 0xd9c4004a0d86d6 0x26f61ae89bc941f) (w 0x9a2508c5350ae1 0x3e40c6426784ce 0x284e190848e84d3 0x2856304868d0a7d))) (q (q (w 0x238a50bc06f0729 0xf5450a4a198752 0xdac1c942a18542 0x15cc150856c86d7) (w 0xf140ae843c8543 0x28761b9850c9437 0xfe250fc4b51002 0xdcc25f4a218786)) (q (w 0x28961a683969447 0x23da513c4ef0a21 0x11dc323862f0c72 0x28a62ef827a91ef) (w 0x10da515c6090d19 0x24aa516c3fd0716 0xf144e1492b83e2 0x7c419a849e9387)))) (q (q (q (w 0xfec0648940945f 0x81424f4a318662 0x28d615d830a9467 0x157a51bc20503e5) (w 0xec41f34a398972 0x28f60a281949477 0x158251fc3b107c9 0xddc2be4a418a96)) (q (w 0x14342ad857a9487 0x156c2864a4589f6 0x292610684c0948f 0x14ee29e853b0cc9) (w 0x70a401c4831005 0xfea525c02d0192 0x172c10c4a4d8666 0x1bca528c58f149f))) (q (q (w 0x110c222876705f6 0x29561d286ba94a7 0xa7252bc39b0ead 0x59c0ff823107ae) (w 0x514393416782d2 0xa761cd876082d3 0xf5e176844d0bf5 0x10f252cc39d0d75)) (q (w 0xe2e1e083fd0716 0x137252dc2cd0ec9 0x10cc1cb4a5d8906 0x1d8252fc6970666) (w 0x51c0b44a6194ae 0x295652a876082d3 0x298e173829f0ae1 0x299612e825f0b1d)))))))) (q (q (q (q (q (q (q (w 0x299e09e813f0b21 0x29a612e825f0399 0x29ae006800b0e4d 0xe4251bc029146d) (w 0x1c5354a6d869a 0x10ec066843494d7 0x29c617e857e94df 0x10a23f0c0eb0fc1)) (q (w 0x1502539c477106e 0x20143934a2b9456 0x3640a6817a94eb 0x5f4060818094ef) (w 0x2c4107801e8183 0x2340448726803f 0x1c9c41189da94f3 0xa042a3852c94f7))) (q (q (w 0x29d60628a748503 0x29f609d84670315 0x29fe410835b1149 0x2a0645288010e61) (w 0x1c3a04ac0950725 0x2a164108a8382ba 0x2a14433815f0e1d 0x234c410843d1042)) (q (w 0x2292542c731114a 0x2341c74a87921e 0xf045424a898666 0x219a545c7311042) (w 0x1cc45448a8b150e 0xccc4064a87914a 0x2a2e2288438901b 0x2a1a546c65b0921)))) (q (q (q (w 0x2a1e41088a506b6 0x2084452835b0719 0x20841ad8a84951f 0x7944574a85914a) (w 0x16743878257060a 0x128c12d848f0cc2 0x1bc1bb88f10a22 0xd7c40283930876)) (q (w 0xf04190833310ce 0x208454283bf10ca 0x22b454788a50e62 0x219a330ca870d6e) (w 0x22943988333141a 0xf041df848711b2 0x219641088a50e62 0x10f44028a8310cd))) (q (q (w 0x1984453886511a6 0x122c41088a50e62 0x1cc6182870e8cc3 0x20861fa8a4b07f5) (w 0x198438c8a7f1501 0x31c0e3466188c2 0x14ac152828a90cb 0xcf41fe48678a62)) (q (w 0x229e1df8530914b 0xefc29582a50a61 0x22be115887c915b 0xefc456828b0a61) (w 0x128410481f2915b 0x106437044998932 0x292e16182c10f66 0x1d6c1ca819307f6))))) (q (q (q (q (w 0xdcc1c94a7f8612 0x2a0e16187b29503 0x292e1848a4b0eb5 0x1ce406f81470329) (w 0x4b406182ab107e 0x1584370810712e6 0xccc184875b0582 0x224440f8a4b14fe)) (q (w 0x1d6c16187b30cc2 0x207e22d86610612 0x135241fc0930d01 0x1daa448c4dd13f6) (w 0x27ee22f8661060e 0x292e36f810f0da9 0x198253fc3310941 0xec0984a858326))) (q (q (w 0x23c161867b0832 0x2440498843039e 0x24c04887270cc2 0xc24542866113f6) (w 0x27ec04980910daa 0xe2c428403b8cc2 0x207c01d8157060e 0xee542866113f6)) (q (w 0xe2c421c8930eb1 0x117440f81570612 0x47c542866113f6 0xb04393438b8076) (w 0x24c048830910a3 0x27ec01d838b0cc2 0x106406f812c8077 0xb0416186d50cf6)))) (q (q (q (w 0x4c206fc72703a6 0x223c20c83fb004a 0x223416082c30dba 0xc2422f80df14be) (w 0x207c0ca81590296 0x1d3206fc6610076 0x20bc44f8395066a 0x117440f819502b2)) (q (w 0x37e01d80df0cc2 0x20bc44f803b10f1 0x117440f889f0b12 0x21421c5c0df0076) (w 0x11740838a4b0b12 0x21460898589022a 0x117c447c2c10db9 0xec428888d020e))) (q (q (w 0x19841c58115103e 0x3f442140df81be 0x55c1848195021e 0x207c330803b01be) (w 0xcc424c403b88ba 0xe2e1b384dc81bf 0x11760f381e110f9 0x146a22fca430afd)) (q (w 0x172c2c7481f88f6 0x147e343851e9087 0x22f2428c59d04a5 0x21f2446c661060e) (w 0x23f4446487d8636 0xac250488d93f6 0x64444648938052 0x126a01dc03b0cc2)))))) (q (q (q (q (q (w 0xc143ad4191896a 0x136c16b828a8cc3 0x15ec2be83710546 0x14b429580cf09ea) (w 0xdcc26e44db8a8a 0xfb419d488d89ae 0x227e0018a0d0932 0xb6c14581d90445)) (q (w 0x13c425e889f019e 0x223416d828b03ae 0xd94111489f819e 0x157c44f88bd89aa) (w 0x223416d828b03b2 0x227e296852b019e 0x27ee03a80830d6d 0x27ec38980710d7d))) (q (q (w 0x297e041886e93f7 0x2c2542c0f907cd 0xe6c3894a8780d6 0x2a462268476951f) (w 0x1c72549c4f309ad 0x227c2b04a95951e 0x2a5e131850a913f 0x15c4d8843b0e59)) (q (w 0x1c3224a9980b6 0x1c3954a9b8016 0xe6c3274a9d8016 0x2a760068a9c953f) (w 0x34003800b0c49 0x2a8e19a80329543 0x126a552c4830941 0x277c2bd4aa78906)))) (q (q (q (w 0x1daa4efc8e90862 0x2282554c6bd073a 0x111438348a1873a 0xe9435e4aab8886) (w 0x1e3c1cd87ae955b 0x2ac622286f4955f 0x2292559c4ef0a1d 0xe6c3634ab58786)) (q (w 0xc844ad863c956f 0xe6c36e463d8852 0x1bec22687b492b7 0x15142be46fb9556) (w 0x2ae619287569557 0x1afa55dc47b0eb9 0x1c6a450c8a1156e 0x8f45504ab789c2))) (q (q (w 0x7fc14d8740957b 0x15be285856f045e 0x15f23a0c1530875 0x2343124abf85fe) (w 0x12942854ac18112 0x2a82562c2631587 0xaca563c26b04da 0x163a159c295016e)) (q (w 0x259c4554ac98c06 0x12d4287496789de 0x152c17a857c8a1f 0x2b2c1bb89c69597) (w 0x2b3e1ce86b6959b 0x1432568c2c10da1 0x2b3455084bb09f6 0xd3c2164ad38e1e))))) (q (q (q (q (w 0x2b5e0aa843895ab 0xf344bd80050679 0x2b6e221871695b3 0x7b414580091121) (w 0x14c42a389111542 0x189256ec4830a56 0x2a6606785271532 0x2b741d4803b1235)) (q (w 0x1c54241888d07fe 0x246e1ae898109f2 0x2a662958a990a59 0x2a642ad891b0935) (w 0xcd419883210906 0x151c4908aa09237 0x18942418a0c9533 0x246c54c852d019e))) (q (q (w 0x260248dc3350906 0x223448d823d06ba 0x12e424d491b8906 0x260427c8add1542) (w 0x14ac2a3888d06ba 0x246e19a84831236 0x10ac201840b1405 0x18bc31c83e50852)) (q (w 0x1bbc223856d0d3a 0x33438b883302fe 0xea438a8711078a 0x111e50686248817) (w 0x14cc2a882a90815 0x111c1e280c30e5a 0xdec27a8723126e 0xd744c084df06ee)))) (q (q (q (w 0x1c841bf84830986 0x75426089b48553 0xcd448d82a88817 0x24da154c3210662) (w 0xd844cf86b90b02 0x134c241870f05ae 0x141e442d780b6 0xf0c31244478676)) (q (w 0xd84223462f866e 0xb5c298862f0d73 0x2234154848300b6 0xe6c38e42d78906) (w 0xaa438984f11237 0x1c7216bc2d71302 0x2ac35b839f0a26 0x260425c8abc873f))) (q (q (w 0x18bc35c8929111a 0xb5c2a382a90906 0x126c0188adc9407 0x260411e8aa10972) (w 0x2a5254cc2d70906 0x223454c83731286 0x120c16b85470552 0x9fc44f4a039406)) (q (w 0x1ae44484a998a5a 0x227a35cc4830a56 0x14b431786b9050a 0xaa42418a030a56) (w 0x87c446428585ae 0xa1413f89231542 0x2232317c48305ae 0x120c2a3828b1222))))))) (q (q (q (q (q (q (w 0xb5c14280090006 0x120c317889f0c5e 0x81c1cf462f85ae 0x8f40278aa1040a) (w 0x120c446439f8e26 0x2274154839e8d73 0x12e424d805b1302 0xa1435c821f1542)) (q (w 0xb5c317852d0a8e 0x13c426042858906 0x9fc29685470553 0x87c4c084991542) (w 0x1284104800300b6 0xb5e14287eb0906 0xaa41cfc2810445 0x1284104823d1542))) (q (q (w 0xb5c14287eb0906 0x18be18282228553 0x1c3435cc2c30e41 0x7641cf862f1223) (w 0x12621cfc48305ae 0xa141e480050e62 0x1ac4312462f8906 0x18ba398c0cf0d63)) (q (w 0x15442ad83611042 0x260416b87310a5a 0x2a842b2821d0552 0x120c2508209073e) (w 0x1262317c2850fd6 0x12843588005050e 0x10a421f85808d63 0x26041a688150c7e)))) (q (q (q (w 0x20cc1d4823b0552 0x1c5c31787230786 0xb5c3588531078a 0x8241cf8aa1043a) (w 0xa143f584830942 0x1cc6161870c8553 0x1c84154862503e2 0x14c431787230a8a)) (q (w 0x2a8410e86b10a5a 0x128410482d7073e 0x223414287eb0906 0x158c39042858906) (w 0x1ab2154c3ff080e 0xa4216bc47b0ffa 0xe7e1528527019e 0x1b92317c34f0f8d))) (q (q (w 0x43438a46b18812 0x20ce142871e8ffb 0x1c3a491c4bb0a25 0x2af61828a038612) (w 0x2b760d081ad0d6d 0x164a56fc0830ead 0x1c9a570c60b00ee 0x252a571c0fd0206)) (q (w 0x23c560494b87de 0x2b8e0828ae29583 0x1bc253bc2f314ed 0x11ac54246f1801a) (w 0x28ee2318a3a950b 0x2592477c46511dd 0x11ac4dd446788ce 0x9a6235826892cb))))) (q (q (q (q (w 0x21f2230c4611029 0xc641dd487d8382 0x185618b86148777 0xf5a357c4650d5d) (w 0x119433743d7834e 0xc9e23483268cdf 0x1f8222ec1bb08b9 0x11b434d446b88d6)) (q (w 0x1f8622d88f68d37 0x2302231c463147d 0x11444e448c188ca 0x15462a8852c91ef) (w 0x10e24b6c02712d9 0x120c49349bb887e 0x8d43fd49278fd6 0x28fe25287609393))) (q (q (w 0x124a572c47b0921 0x130424d4ae7864a 0x1efc25287d295d3 0x22f645e84d695d7) (w 0x15fa576c9910961 0x3433d43018602 0x1342577c0070016 0xdec2864af1869e)) (q (w 0x2bd61b3891295e7 0x1b4257bc4fd0a21 0x15344f447fd8ffa 0x2c00681c893d3) (w 0x340e14af9800e 0x2bf629a876495f7 0x17fa57fc3bf0a55 0x4dc2c94b01877e)))) (q (q (q (w 0x39c2c94b038272 0x2c160aa843a81cf 0x2c1e05780391541 0x14ea584c36d1275) (w 0x17c0b5453b8742 0x2c2e2a6857c80bf 0x10f22a6c54d08bd 0xea44dd4b0d869a)) (q (w 0x1a7e34f8a109377 0x1c4a508c4b70a25 0xa1438d4b0f864a 0x187c1c442858e3e) (w 0x16c4644b11902a 0x44c5254b1380ae 0x1c3484a4b87ba 0x71258ac00d0016))) (q (q (w 0x17ba58bc00d000e 0x2c66006800b000e 0x2c6e3c881e50ead 0x157a58ec4b51369) (w 0x3a436f4b1f8a8a 0x10543fa4b2181f2 0x1aca591c03b0db2 0x1db20d2c1a50346)) (q (w 0x2c9636c870f01d6 0x2c8436b80eb0eb1 0x79407486e29643 0x2ca642d88ee964f) (w 0x2c00680070c55 0x2a6e0068a9a9657 0x1ef2428c8510b09 0x16aa596c76503ca)))))) (q (q (q (q (q (w 0x11b448c4b2f877e 0x94c02188ae9233 0x84c1294b3184ae 0x2cd613183129667) (w 0x2cde0fd829f0399 0x119a59cc08310d5 0x1ac0bb44678c76 0x2cf627889429677)) (q (w 0xa2a4dbc533136d 0x82c1384b3f8012 0x1c52138c0ad0152 0x11243044b4180e2) (w 0x251617389449687 0x862133c2670d1d 0x11243054b458086 0xa7c133853e968f))) (q (q (w 0x94c5a2825684cf 0x2d161a48558853f 0x142c1d0820315d9 0x95400a81e895db) (w 0x5344174b4984a6 0x2d3605e83ba9697 0x2d262c785c71691 0x22d2487c369121d)) (q (w 0x2343404b4f878a 0x2d4e037894696a3 0x29ba5aac8b70999 0x8144da4b5786ce) (w 0x1a744d487f496b3 0x12d42af49a98b3e 0x13a62de84e896b7 0x134e28884d30725)))) (q (q (q (w 0x122c3d188610a25 0x2d761ae84d88b7b 0xd8426c4b5f89e2 0xec2c24b6189e2) (w 0x2d9618985fd16c7 0x10aa5b3c0f50b0d 0x12dc5594b698776 0x150e1e985429567)) (q (w 0x2dae15182a50afd 0x15fa4d6c5331359 0xffc2ae4b6d8a8a 0x282c4484b6f8a66) (w 0xc844e74a0b86ce 0x12541a284b296e3 0x1a9c2494b738922 0x9640c382b896eb))) (q (q (w 0x2d9e0778b6696ef 0x150e28e85430a41 0x16542e1868f08fa 0x120c26d4b798b1e) (w 0x1f403b859096f7 0x2dfe067828a96fb 0x8d428583490961 0x2c8438a422f845e)) (q (w 0x2e0640b82548963 0x105e2e08637082d 0x170611c824309b1 0x1cd231bc4ff0a21) (w 0x14825c1c26d04d6 0x3fc4174b8588f6 0x27ce4f98b1e970f 0x209a5c4c45716d9))))) (q (q (q (q (w 0x9fc4c24b8b841a 0x19e633c84ec930b 0x1a925c6c1b302f9 0x96c5134b8f84c6) (w 0x2e4e27e89429723 0x2bb25cac54b08bd 0x19a45b94b978cfa 0x276a5cdc5951733)) (q (w 0x2d4c26749db850e 0x2e7616186f296a7 0x1eca13ec74904f9 0x50a3a4c7d30886) (w 0x29a25cfc58d0b4e 0x9625d0c2bd0c12 0x1d825d1c18d102e 0x18b25d2ca6b0976))) (q (q (w 0x2f41de81430b52 0xc5418c83ea8c5b 0x6fc05d827c974f 0x2ea6190838e84fb) (w 0x5fa5d5c3ff0bf5 0x110c2b8417f809e 0x1f7e03887de975b 0x1bda27cc4f909b1)) (q (w 0xe6c3e04baf85da 0x2ece19288949763 0x227a5dac26d1245 0x143a5dbc5270a52) (w 0x13e2287c247047e 0x9843ef44f9843a 0xf6e09d83da8fbf 0x255a5dcc07d14cd)))) (q (q (q (w 0xe6c3cd49578886 0x2b7e56f870c9777 0x296e3758a5b0dad 0x1b425dec737173d) (w 0x3b61ee8b2101da 0x632549c21d1525 0x2c58b4bbf8106 0x1cb62a2872c962f)) (q (w 0x13525aec4f516b9 0x9ac57b4bc186ba 0x21260f288489787 0xedc1e7807d15c1) (w 0xd1c405842b14fa 0x24142c287f510b6 0x1bc2570c13b088a 0x118a5e2c26b04da))) (q (q (w 0xba42ca4bc78642 0xf6e22283da9793 0x16e4319842507cd 0xb5a5e5c8150fea) (w 0x14325e6c1e5064a 0xb0c35d4bcf8976 0xd3c4794bd18d96 0x2b6e56d872297a7)) (q (w 0x2f5638082ed0f99 0x182a5ebc0470431 0x23043c24bd98896 0x16523c2c3190f02) (w 0x202c53e4bdb85ca 0x2f7e165894497bb 0x2f863ce80f90eb5 0x19de2b686770ae1))))))))) (q (q (q (q (q (q (q (q (w 0xcba5f1c06b0151 0x1a40544be58686 0x2340f88aa297cf 0x2d2a551c0350212) (w 0x1a40be4b4b82a2 0x18404480a897d3 0x2fb601c80a897d7 0x2d1a5f7c0530151)) (q (w 0x140b14bf1928a 0x24243b34bf38006 0x2fa617f8be897eb 0x4a25fbc25b0161) (w 0xbf40bd4bf981b6 0x2d9c5324bfb81b6 0x2ffe06d812c97fb 0x2842600c399168d))) (q (q (w 0x179c15c4c0384da 0x87427982488bcf 0x169c0a04c0580d2 0x6b435a41418b1a) (w 0xe6c3ba45a7834e 0x302623c8494980f 0x2b9a605c0ff0c49 0x13843ca4ae783ca)) (q (w 0xbcc39a4c0d8f26 0x2e765ce8704981f 0x30463ab82c30f31 0x29ac609c2c315dd) (w 0x305e603876a982b 0x306617f82fd1539 0x2c003800d0c9d 0xc0c12281789837)))) (q (q (q (w 0x307e11f8af6983b 0x29a610c39b0bdd 0x111447740a78486 0x309611c8b169847) (w 0x7945724c27841a 0x66c5ee86409853 0x7cc57446419846 0x1dac041870e97bb)) (q (w 0x30ae03a86c09847 0x30b60d081ab0da1 0x2f2e20480eb1795 0x3400580070e71) (w 0x30c619287b8985f 0x1de2619c39b1835 0x6a435a4c35882a 0x1b620d2c1a50d9e))) (q (q (w 0x11343cd41a9986a 0x10243d446b58dee 0xe6c58c46cf8dda 0x30343cd4c359836) (w 0x1e6c6068572986f 0x30ee06e81769873 0x171261ec6f110a9 0xc942354c3f883a)) (q (w 0x31061ec8a2a88d7 0x11aa621c4ef1179 0xdc402e446b8106 0x84625d8210988b) (w 0x2004623c3730a21 0x312e04483949893 0x313608881170391 0x167412c80470315))))) (q (q (q (q (w 0x1dc40a85850b36 0x314611084dc989f 0x2bee005800715f5 0xfe2629cc230319) (w 0x2ac43b74c55883e 0x24d619089349563 0x1fb434983a11881 0x3106252859f0fea)) (q (w 0xbe01783f10675 0xfc637a813b0edd 0x22a2018c03103ed 0x138435048a988f6) (w 0x7b4106849a98af 0x316e0e284dc98b3 0x317637384090f45 0x317e36c84090ed9))) (q (q (w 0x1de2630c5350fd9 0x41c5254b239646 0x2cde0dd8b369497 0x3062076c2af01d9) (w 0x11b459c4c1985f6 0x30161358c049673 0x2ef24f4c1d913d1 0x67c3ef4bbd8f02)) (q (w 0x72e0e5822e8fbf 0x297a117c45b07b5 0x11a45e643db88da 0x11b62328b1088d3) (w 0x301252fc45b15c1 0x119456a4ae185ee 0x2b56135863688cb 0x8ba22dc45b12ad)))) (q (q (q (w 0x66c52f422f8336 0x297e1e6896c92af 0x89211ec23d162d 0x1a1c4ac4b118472) (w 0x2c3c38c495990b6 0x2f3625a88be961f 0x1db25d3cba70efd 0x45144c05880e)) (q (w 0x1dec48386f49453 0x319620387a898c7 0x15ba633cc410f7d 0xefc21a456f8cca) (w 0x258e1ff896298d3 0x1bd435e807114f9 0xefc49b4c6b8ede 0x19e033837c98db))) (q (q (w 0x1de24f0c9e11585 0x31ac3874c6f980a 0x1dc4630877698d7 0x2232630c77b0eea) (w 0x1a40584c71838a 0x214e088885298e7 0x30b263ac26304a5 0x6ac36c4c778612)) (q (w 0x319e3c58c6698f3 0x1fea5c6c0611719 0x29a4352478b8f16 0x1fd45a38b43128a) (w 0x1e2e3a7878a8ff7 0x1992630c30518c1 0x8d43c587690e52 0x155c16582c70a16)))))) (q (q (q (q (q (w 0x10342cf867d171e 0x1e2e23a82630822 0x31861828c610eea 0x319c2b58ac50ee1) (w 0x167c5c787f50cfa 0x14ec5614c678a2e 0x12943ed87dd0fda 0x1aac32d859f0cfa)) (q (w 0x31ee18487188a77 0xb2c29d83090e45 0x98c63381a118f6 0x319e044836a8a77) (w 0x14ee182853b18c1 0x1dd2630c1531409 0xc143c583050a76 0x1e2e2aa845a8a77))) (q (q (w 0x14ee182853b0ee9 0x10fc56284df0b05 0x1fb43fa867d0a66 0x2e1a2c1c2e30b3e) (w 0x4146054b87821a 0x160e2c18b8e820b 0x10ec1d4843f123d 0xb1c4e4491f887a)) (q (w 0x2b143ed87dd0596 0x1aac5c7867d0cb6 0x103420884a50b3e 0x14ec18287710b06) (w 0x35c0d981288a77 0x101c1fc876c8b07 0x2e1c36a47db87fe 0x68450147dd818a)))) (q (q (q (w 0x1db229dc3050a76 0xc143ba49c987ce 0x4340d4453b8a76 0x3842dc87fc8353) (w 0x280e0d981768ffb 0x2e1e0d381a10ddd 0x10e2605c1a10e25 0x68438c4c7b88aa)) (q (w 0x31fe0d0862498fb 0x1de2640cb87029a 0x10aa641c53b060a 0x205431f87f512c6) (w 0x14824b1c5b901c2 0x2b2642c1bf0382 0x16c3f14c878366 0x2e161d88b848fc7))) (q (q (w 0x156416584ab0ff5 0x1aac34a8535058e 0x3226484877a8ff7 0x322e3fa843f135d) (w 0x1a92646c3cd1149 0x182c3048a6917be 0x1d143bd46a5858e 0x32466418909191f)) (q (w 0x1da439486a5191d 0xc14648840d0822 0x13bc25f46a59906 0x110c2aa8676991f) (w 0x1044206859f0d3a 0x228c11d89e89923 0x228c2a84c939886 0x7240e281d3038e))))) (q (q (q (q (w 0xc14352876e992b 0x228c11d8c428d4b 0x17cc3fd8644992f 0x264a0dcc62b0372) (w 0xd8c35245f38a6a 0x222c0df87fa9933 0xc543b887770ef6 0x2054319876d07ca)) (q (w 0x20e264dc6ab0d12 0x326464d83c10372 0x10fc21c843b0752 0x6e635283050fea) (w 0x1dc43bb881f0ee5 0x207e35586890aaa 0xea464cc1a90fb5 0x2634203876d103e))) (q (q (w 0x1a9418284870372 0x22a437241b99906 0x2722454c6e30dd2 0x7da4e4c0e1021a) (w 0x2dac1484c9b90da 0x272464d82bb019e 0x10e41d482cd1152 0x18cc35287f5087e)) (q (w 0x19b43558689102a 0x6e42438c93120a 0x1db20dcc3051906 0xaea454c4071932) (w 0x326c3bb855512ba 0x1db445483a90352 0x1aac34481b9080e 0x1dc20dcc3051906)))) (q (q (q (w 0x1caa4aec76d064a 0xf944ae876b06d2 0x1db420388150c66 0xea41e283bf060a) (w 0x1a940dc84390876 0xefc0d483f892bb 0x1fd41ff84070eda 0x10fc35281b9060a)) (q (w 0x71c15d41a992ba 0x1fec3da41b98386 0x32243c087ab0f62 0x22a406683cc8ff7) (w 0x6a418287290ff6 0xbb4226869e8ff7 0x57c32986451072 0x318a41cc15502ba))) (q (q (w 0x53c63148a982a6 0x257641c88a90e56 0x1ff43ed83a9103d 0x5642038415026a) (w 0x207c3ee81b8903f 0x101c20a876d10a6 0x1fec41c895d07fe 0x225c0d441b98352)) (q (w 0xaea0dcc1b9090e 0x31406587dd9936 0x6e43958c830ff7 0x322c0dcc1a9060a) (w 0x10c44d7481f9906 0x1db418487fd07f2 0x207c1ff8407082a 0xc1464181a9026a))))))) (q (q (q (q (q (q (w 0x14c20dcc1b90d4a 0x1caa066c0cb019a 0xc0220ac4071152 0x38415d88e913be) (w 0x54c21a83a907ce 0x10fc64d872b00b2 0x101c35587f50c62 0x1db420a8485130a)) (q (w 0x6a40dc86a5060a 0x114463643019906 0x229c0e38059086a 0x1a940668301077e) (w 0xc060d481b9090a 0x136220acc890edd 0x325402c805709e2 0x6e41808c830352))) (q (q (w 0x6a60d48c830ff6 0x6ae0d681ab0d65 0x6e638d84650e25 0x1c3a180c71715b6) (w 0x1ace18286a58342 0x32020d4c1a90612 0x1fee3528b8702a2 0x31fa329c1a70ca5)) (q (w 0x297a0a9c153029e 0xf0c29847fd800a 0xd8c21a481f850e 0x225e1b989a49073) (w 0x22a61b1815f0875 0x29fa1b5c09106d5 0xcc451888210392 0x25761e088b491d3)))) (q (q (q (w 0x21741b98a370a21 0x12c24c2c80114fe 0x38434140ed81da 0x27261b888008963) (w 0x95a4efc3711361 0x2440ca4a3184c6 0x318e161876094bf 0x1db2510c10f1441)) (q (w 0x73c5744c6d860e 0x7246384c818386 0x26260ac898898e3 0x12d424d82051245) (w 0x30c06e4c89963a 0xcd619a88989917 0x2266015802707f5 0x1c5c38988c10e35))) (q (q (w 0x1edc04188489933 0x326e01d871b0ebe 0x246a64ec1ad0d7d 0x68438b4c9f8342) (w 0x328e0d0871a9943 0x11da652c03b0fe9 0x6b45e8485990b2 0x15762a3855c994f)) (q (w 0x2454654c3a91181 0x18ec2324cab8f36 0x26a601d89a88c77 0xec0f285d704b1) (w 0x267e1bb899e8baf 0xf541cc8a631429 0x241422d8909109a 0x13cc5504a158076))))) (q (q (q (q (w 0x32b628985110976 0xddc25f4caf958e 0xdc42e0873c9963 0xf3c1cc83ba9967) (w 0x2ade55b871c996b 0x32de3e282c30ebd 0x136265cc2c30eb5 0x30b43fa4cbb8446)) (q (w 0x1b9c0ce871c997b 0x32fe01d87f50736 0x1d9a660c34f11d5 0x32a449b4cc38586) (w 0x219a654c7c7090a 0xea451083f9022a 0x167e01d859e822b 0x14c2510ccb90f65))) (q (q (w 0x32e61fc8867018e 0x32c2631cc630f95 0x2ca44824cb1933e 0x2ebe5d7879a9653) (w 0x31aa655ccab0f8d 0x1dec37a870f08ce 0xb043b044678ede 0x17dc59a4cc58dce)) (q (w 0x3326606856c998f 0x332e36181e50d75 0x1192666c10b1341 0x104431f83bb027a) (w 0x242423088c1081a 0xc042068b4c999f 0x1b12180c7211932 0xec1ce818b0c76)))) (q (q (q (w 0x23041ff89cc969b 0x1dac3b98b230fea 0x18ec0c549cd8076 0x9b454e463b8076) (w 0x333c3874b2384d6 0x10fc1ee8779139a 0x1dec3b587730a2e 0x216c18049cd929e)) (q (w 0xec1cc87f5120a 0xe241d483f68603 0xfde01d834f1182 0x3841fb8c910f89) (w 0xf6c3c283ff0c3a 0xec04187f50d5a 0x10a465a8476999f 0x16c42d7885b0c8e))) (q (q (w 0xea431e45b18076 0x18f601d83f907f6 0xf746088ccf0601 0x273418385050a2e) (w 0xffc31e4cb5887e 0x2e420883ba8c7b 0x23043fa83db079e 0x1e6c3e387230fa6)) (q (w 0x145c21f83dd196a 0xc1401d89cd060e 0x28821ddc94f139a 0xeec4a7876f060a) (w 0xc2416187528777 0x27363bc81a10e1e 0x244265ac3071815 0x27341838cd18342)))))) (q (q (q (q (q (w 0xeec4e683050776 0x23043b943bb929e 0x32a2669c76b139b 0xea464c8c11199e) (w 0xc141838485126e 0x333e0d08c989953 0xea46698ca9060e 0x1214282843f126e)) (q (w 0xffc08a4ca98776 0x121401d87f511c6 0x4563b58773069e 0x31e420c8a1912e5) (w 0x1dcc1a7843f022a 0x299208ac77b0ed6 0x21245b38a1505ce 0x4fc3bd87690e52))) (q (q (w 0x10fc0d087730c76 0x2c8c39e4a158076 0x2efc50a8753124a 0x18ec554813d0b62) (w 0x4543878c230342 0x1dac3b98771069e 0x121428b843f07ba 0xec65485530776)) (q (w 0x9f22d8c307022b 0x12542eb8b77002e 0xea447184c5098e 0xd1c1508a63122a) (w 0x165c32d884107fe 0x1ab44b187f5109a 0x2c6c62789050d56 0x1e4c3c887130eae)))) (q (q (q (w 0x258e01d877d0f36 0x1d7c64d804917f9 0x238c21583db0e7e 0x298c1d48c991182) (w 0x21341ff8cab122a 0x24143fa878510b6 0x154c28b89630076 0x1e1644787568e7f)) (q (w 0xeec654843f0e7d 0xea4667473f8b62 0x1cfc6168419122a 0x16c41dd8ca9087e) (w 0x2e7a08ac115060a 0xf6c0c580ef01ea 0x1c5c6508083189e 0x79440a859b060e))) (q (q (w 0x1dbc39b878102ca 0x1dbc3d586610076 0x11641dd81150f1e 0xeee0a681c8822b) (w 0x145c1ee83db0601 0xe6c1fb87c08b63 0x1ab407080830c3a 0x304466885b10602)) (q (w 0x145c21f83dd060e 0xc0601d8115182e 0xffc1838cd10fe9 0x45460b843f0602) (w 0x45460b83050076 0xfde1a78bb08603 0x2b3a2d8c66f1761 0x17fc4114661969a))))) (q (q (q (q (w 0x125c2b1466f8a62 0xeea39fc30107ea 0xfdc1c443bb82a2 0x20c48d43f78076) (w 0x11dc323861b07ee 0x30ec1fe81970642 0xec1ff87850232 0xfdc41882548c37)) (q (w 0x237419088c513f6 0x7540f9803d093e 0x156c10982250472 0xa2404c852f05c2) (w 0xc1c1dd861b0012 0x279c21f83050f0a 0x198204cc3790832 0x5b40548add13f6))) (q (q (w 0x1c720b6c43f026a 0x2efc391871b1982 0x1944323880b0cd6 0x5b461d819708ee) (w 0x38408980210f0a 0xcdc182896d07fa 0x10641bc8099000a 0x305c4f3873f07fe)) (q (w 0x45422c830108f2 0x11da010c03b087e 0x10ac31c8647185a 0x26601d81350292) (w 0x26417082130b61 0x15841ff84190f0a 0xea42948523060a 0xc0423c8c170042)))) (q (q (q (w 0x8621f811508b2 0x2cd204cc4651761 0x30e435185fd196a 0x2cd43e6416d8f2a) (w 0x8944fa8992844b 0x30b423b86510bfa 0xffc25c82e3060e 0x2be4490803b0832)) (q (w 0x305c01082f705e6 0xc0421f811508b2 0x21342998cc88043 0x128c54b867f0ac2) (w 0x8963ca8c0d0ac6 0x1e6a1ddccc7118d 0x2a7a112c43f044a 0xb82232c151029a))) (q (q (w 0x19bc41183c3038a 0xfdc30e86ac8b63 0x2c10d805d00de 0x248419084650b62) (w 0x89414083790932 0x1282232c03b182e 0x119400183371042 0x30ca232cc17060a)) (q (w 0x119417b82811242 0x2efa112cc17044a 0x1d8438e86e701d2 0x202c1cd84658076) (w 0xfda250c4770ca2 0x1740cb806f10b2 0xb7416d88231876 0xc841f685310512)))))))) (q (q (q (q (q (q (q (w 0xa0418287850932 0x16c601d841907fe 0x30b423b88370131 0xffc3c281350292) (w 0xc1c25040998076 0x1e1404c8c3b032e 0x10fc2d88005060a 0x10641ff828106f2)) (q (w 0x2cd423240998076 0x11dc32885fd1016 0x10641ff8307185a 0xb8c182803b02da) (w 0x8460b82250132 0xdc422c843f0602 0x8608a8aaf022a 0x26664d82630f81))) (q (q (w 0x20c13188490eb5 0x1ebc1838717060a 0x1e3c3b7803b0f56 0x8408a83010293) (w 0xa8465a87f482db 0x1e54482884d0742 0xec3be879b181a 0xffc20c8cbe844b)) (q (w 0x23041d489150603 0x10fc11283070132 0x5b460b85530a2e 0x305c18281150042) (w 0x4540108149022a 0x26616187788043 0x32443fa41158ea6 0x1da4184870f0342)))) (q (q (q (w 0xec3bc843f0ef6 0x842618505022a 0x820a4c76b180e 0xb0c3ec416d9962) (w 0xc140b6822594c2 0x96c59941498292 0xdc41bb873d09b2 0x1dac0f28c0702db)) (q (w 0x1d4c2c2859d0ee2 0x116601d8021133e 0x15841ff84191979 0x12ec58b85470076) (w 0x143427c84d9060e 0x12861b88377087e 0x1e5458d826310a1 0x7943b045858076))) (q (q (w 0x148c2b045b18f72 0x84c2c28301122a 0x10fc18384d509b2 0xdc41bb81490942) (w 0xc06010899f08b2 0x269c001894b0fb9 0x2a74111827f1266 0x143426c85c10976)) (q (w 0x5241bb83710e7a 0x305c0108301133e 0x2a320a4c301060a 0x14342ea84790946) (w 0xdc41bb816d09aa 0x1eac0f2839b0f5e 0x1d6c3c78021133e 0x5243b783050292))))) (q (q (q (q (w 0x1c3c61186408043 0xb0436c41498ed6 0x32c4603416d8832 0x1d4c0b685c48603) (w 0x1aaa0b6c021022a 0x2ca439044598076 0x128601d87050f8a 0x103442d80ef16d1)) (q (w 0x1fd448285b9068e 0x1bdc389813b0076 0x145c1ee878f0f32 0x5b41838b87087e) (w 0x10fc16184a08b0b 0x2a0c2c2816d060e 0x1616183816c8943 0xc1c38680830c81))) (q (q (w 0x1d5c3af875b0de6 0x1f2a250c16d0942 0x32c411245c18586 0x128601084570942) (w 0x1c3230dc1a10e41 0xec46f46618342 0x19be25d8b1e8cd7 0x250c24288550de2)) (q (w 0x1aae25c8b1e8d47 0x1cfe17c82f51869 0x1aac24282d110a9 0xbd417c86a30e7e) (w 0x15140b6845f0af2 0x30f2351c0210942 0x6942fd46ab95f2 0x7c01d83ff118a)))) (q (q (q (w 0x6d45e789f3163e 0x2be42b084190b0a 0x15e417a82f906f2 0x5b421f845f05c6) (w 0x1a8c26d899f0a8a 0x2e2200fc0210942 0x5b4250801f05f6 0xc240a4401f8042)) (q (w 0x1dcc3b7801f0dea 0x7a0a4c02108ae 0x1dac1808149060a 0x174a0b6c01f060a) (w 0x136412d8c230426 0x6961b8873d0612 0x1dd42b082631755 0x117c1718579034a))) (q (q (w 0x151421f86f5034e 0x840b6801f0292 0xc1401084570076 0xec0c4401f803e) (w 0x52601d818c8043 0x11da0b6c03b07c9 0xec0c541898076 0x63601d818e8317)) (q (w 0x10aa0c7c03b0859 0xec21441a58076 0xf9601d83e88603 0xf9a1f4c03b07d5) (w 0xec21743e78076 0xe2601d838887d7 0x21aa214c03b10dd 0xec3f2442b8076)))))) (q (q (q (q (q (w 0x10be01d85fa885b 0x205223bc03b1209 0xec35644a18076 0x161601d89868af3) (w 0x28222dcc03b0b71 0xec1eb45d38076 0xb5e01d82d687af 0x1fb22fdc03b1395)) (q (w 0xec35046a38076 0x1a7e01d869e8d43 0x2122356c03b10a1 0xec3ef473f8076) (w 0x1f6601d8bca8f03 0x31023eec03b171d 0xec62b47df8076 0x1fb601d8ba28fcb))) (q (q (w 0x314a3fac03b1521 0xec48348158076 0x20c601d8ba69043 0x17ca41bc03b12b1) (w 0xec0d445f38076 0x212601d8c828353 0x2efa29dc03b0a75 0xec48f48518076)) (q (w 0xee01d8a7290b3 0x1c32435c63307c9 0x24e2076cb2101da 0x21141f4486f89e6) (w 0x23765a086c0911f 0x182a46fc0710291 0x2932207c40f0826 0xc143b14413822e)))) (q (q (q (w 0x19e27f8066920b 0x158415d8305073d 0x241e5c08148873f 0x48c1bd83770301) (w 0x2f43004123883a 0x7ec12943d187a2 0x640fd88ae883b 0x95c12a80b5008e)) (q (w 0x202c2ce81490316 0xf0434140198536 0x22be27e8a9a8c03 0x247e4a1824311d9) (w 0x2d2249cc26b1535 0x82425e441d883a 0x8261fc8563073e 0x662fe80190625))) (q (q (w 0x160a104c4190411 0xe7e06b8179013a 0x1c7e38f83070eed 0x166c250494b8342) (w 0x258e426847692b3 0x1ac0bc81270161 0x13060eb84c0930f 0x16aa122c2450161)) (q (w 0x19aa4c9c15d0192 0x18cc231499f8762 0x279e1d883ea9397 0x1c82122c23f0489) (w 0x11ec3e249f395a6 0x28564a189309413 0x652526c67309d9 0x2b641e34097812e))))) (q (q (q (q (w 0x29ce09d8704878f 0x2462541c4b51251 0x10d4545834d026a 0x246627e89d0886b) (w 0x132a4e8c4fb1285 0x196c336848f0ffe 0x2a6c23d845908ee 0x1bc458a8b2b10aa)) (q (w 0x137c27e84ef15f2 0x1ffe2b184bb0946 0x7945d283051539 0x128c22c865b0922) (w 0x1bc442a8a9b08f6 0x2cac451869115f2 0x340058007162e 0x158c25d850515f2))) (q (q (w 0x2441af83928d23 0xb842cd8c6a951b 0x2014548c83d0942 0xd7c1be845715ba) (w 0x2aac120826b051e 0x307c54685110472 0x2a4254fc7ff0d22 0x2b7440283050522)) (q (w 0x2aac1af837d08ae 0x2b3e038818a9523 0x9041358a91153d 0x74454685110472) (w 0x9063ff8691183e 0xc2404ac3710129 0x1d4a546c0090b02 0x1602548c7710e7e)))) (q (q (q (w 0x96c548806f0e16 0x307c1358241151a 0x2a363ff85110d22 0x2a342c083070129) (w 0x144413582410012 0x2563ff8691183e 0x1604120c3711225 0x1ffc3488c1f012a)) (q (w 0x1a461d881a4812b 0xfa204aca410129 0x274404a47ff8762 0x32cc11d8580812b) (w 0x1daa546c4fd1146 0x124254fc095060a 0x196c3c88b1b119e 0x25454f89d108b2))) (q (q (w 0x1e442e2879708f6 0x22aa467c9d1012a 0x1e4c27784d506e2 0x2c62455c095119e) (w 0xdc42c0823b179e 0x228c26a88ab0a96 0x254467879309de 0x22ac2e284869157)) (q (w 0x2d9c01048ab93a2 0xfa2467c19900ee 0x147c23b49d18c66 0x6f40e084d08a3f) (w 0x2a7e041818c8383 0xfac0c6838707d1 0x1db4183871495b3 0x15e2594c1a11643))))))) (q (q (q (q (q (q (w 0x9c05448d191a2 0x2d0622181889667 0x1c5459480e10b71 0x1e8a5a4c13518da) (w 0xffc5a04b4d8a26 0x4c45b4c6471652 0xdc0aa879d0b5e 0x2e065a4876d1696)) (q (w 0xbac18982330ae5 0x21342c88a63039a 0x194432480450bfa 0x18e45a0844311e6) (w 0x3bc09883ff16d2 0x1ccc5c0818b0042 0x31b438a8b290efe 0x7e43ac8011026a))) (q (q (w 0x1e745a48b4b006e 0x2c25c0c76d02aa 0x2e3e1cd87a31706 0x21da5d1c08d0f1a) (w 0x2e8c43bc6c109f6 0x5c42c0816f03ae 0x2d2c01b8b490252 0x1db416a8b810f52)) (q (w 0x5c443b8580974f 0x2d2c01b8b490252 0x1db45c087a905aa 0x4a40b78ba70152) (w 0x1db45a580371692 0x5bc0538734806f 0x90c05840a781b6 0x21de06d816f0e6a)))) (q (q (q (w 0xd443b81230251 0x1db401b82d51696 0x5bc013812a8247 0x2be01a80b1015e) (w 0x4c40998027014d 0x2d2c01a80370246 0x2ccc09840a78eda 0x4cc5a5803502de)) (q (w 0x1602091cb4b006a 0x2da405487a902e6 0x38401380210b5e 0x1e7409a87151652) (w 0xd463682d502aa 0x5ce053876d1696 0x21de5b382bf0b1d 0x62c01088f3008a))) (q (q (w 0x10bc2d7863905ce 0x89c3d4844316d2 0x36c0b887350b02 0x48c1ff81730252) (w 0x1c54594877f0e66 0xb540aa879d026a 0xd401b875918da 0xde053876d1696)) (q (w 0x2d2c01a816f0161 0x5cc09440a784b6 0xdc0538b4b006a 0xdc12d80af0eda) (w 0x2d8a01bc76d1696 0xbdc60740a78032 0x48e0d98036815f 0x4cc06b811d0261))))) (q (q (q (q (w 0x4c2099c1b30072 0xe40d98133004e 0x1e8c5c189868267 0x19440c4839b087e) (w 0x2ca43bf87330032 0xffc09181d70366 0x1e8c108841a82e3 0x1e340b8825b04c6)) (q (w 0x1bc01c808d0052 0xe40d98a8682e7 0xb5606b81788423 0x6245f5843f039e) (w 0x640b886510f1a 0x5cc108825b013e 0x1ccc037813307fe 0xe40d98b290efe))) (q (q (w 0x2f8a099c7150246 0x31b409980390366 0x20bc10d8c448267 0x1a40bb817d01ae) (w 0xdc3b68133015e 0xde40bb41718366 0x1cd406d817382f6 0x1db409980af02e2)) (q (w 0x5ca0b8c1b3006e 0xdc3b68133015e 0x2f9c39a40378366 0x6cc099803701b6) (w 0x5ca01bc171006a 0x9c5a5811d01ae 0x4cc0578c6d0366 0x32920b8c0370eda)))) (q (q (q (w 0x274095817387fe 0x2ca40bd8177087e 0x1db409980af0366 0x2e8a04ec171006e) (w 0x28c39e412b806a 0x1e341cd8b8f0f46 0x5f4095882f0112 0x35c06d873500d2)) (q (w 0x2bc01b8123013a 0xde3b681b30266 0x22dc2bc409d8dbe 0x48e2cf890a815f) (w 0xb9443b412b89c2 0x4ec3ee85b905d2 0xb0436f80370df2 0x1d64594877f0e66))) (q (q (w 0x4ce44d8484806f 0x2720b8c30711b9 0x10b404ec6f90582 0x1c52108c7591652) (w 0x1e7201bcc6d006e 0x1dc3c6803711fa 0x31b438a806f0106 0x2ca43bf8733014e)) (q (w 0xde1318c6d0e2a 0x29a067c0cf051d 0x31b438a803711ba 0x2ca413187330efe) (w 0x29e10085ba806f 0x2dca2ddc5530bb5 0x250c2ed46398562 0x1e8c24484ef090e)))))) (q (q (q (q (q (w 0x152c2ed4877806e 0x1e8c277857d0e6a 0x1db439a82f5006e 0x1e9c2a78b5a91bb) (w 0x121c01b87a30b76 0xdc2de48f390ee 0x7640eb826f090e 0x2722dec5db11e6)) (q (w 0x1d64594831305da 0x21dc10887a8813b 0x176c25a88bf0b7a 0x16f601b87a3090e) (w 0x209c10e820d11b9 0x1e8c3b688a3144e 0x95243bc5bd006e 0xd401948dd9856))) (q (q (w 0xae416080e10dbe 0x21f40598279105e 0x1d412f825d0d82 0x1244037807b0102) (w 0xce40fa829304a6 0x12d439a81e50bae 0x16ec3d384bb10c2 0xdc3d187590946)) (q (w 0x2d8c2f6859d0f4a 0xce3c685790cba 0x144c12d821111b9 0x84c110821d0066) (w 0x1ea401b87a30eda 0x1e345b1859d10ee 0x1d400c8b208067 0x144c12d82110d82)))) (q (q (q (w 0x16f4019888c83eb 0x1e7c430849a8067 0x1d412b873f03ba 0x1e9c5668b830d82) (w 0x16743d1825b0586 0x21842ed433996c6 0x144c36fc4a31852 0x1e8c3ac876d0672)) (q (w 0x1e842de87a5006e 0x1e3401985790cba 0xdc36f87588673 0x7d42bc865d0f4a) (w 0x1e845b183390f52 0x1dfc399878d0066 0xce01b87a31652 0x75c2a78b5b122d))) (q (q (w 0xb0c10887a704de 0x143412180330eb2 0xdc3d1851304b6 0xdc3d18a1d0f52) (w 0xdc3d1850d09f6 0x7d425a85da83eb 0x1162108c0370f46 0x1e8461483398cb6)) (q (w 0x285c39f45bd8f4a 0x2f5c0c546df8eb2 0x3bc010478d8bae 0x1e3403e8b7d14ce) (w 0x29942e5881b0e2a 0x13cc39a829314d2 0x98412e85110d82 0x1e9c25d86df04b6))))) (q (q (q (q (w 0x2ca43bf87330b76 0x23643ce880b0986 0x15e432e84930642 0x128c2de8b630066) (w 0x1e7c3ac81e503ea 0xce01b87a30422 0x176a0fac34f11a1 0xcc01b87a30cde)) (q (w 0x13f455585da8423 0xcc01b87a305f2 0xb7421c45bb8eda 0x266c21d45278a4e) (w 0x15142ed45bd85c2 0x1cd2337c45f0066 0x16ec33782f50422 0xffc41042118eda))) (q (q (w 0x15841ff87f48b77 0x8443d48b290bb6 0x50e05d81428cdf 0x1cf436fc3611609) (w 0x1e8c3b6866f0df2 0x197c3ce864d006e 0xffc23c84911212 0x7945948561113e)) (q (w 0x1ea425185db10c2 0x1d6401b80330422 0x151c31b87348cbf 0x1e8c25d80330cbe) (w 0x1b0231bc0370bb6 0x1cfa32fc26115aa 0x197c04e817182e2 0x1ea425d87350eb2)))) (q (q (q (w 0x21843b687a30422 0x167c14085f5006e 0x1db40198637090a 0xdc2ed87a3096a) (w 0x11e419c84908c6f 0x2e0c0b8465f8502 0x1d6443081e50cbe 0x96c251876d0066)) (q (w 0x176c01b87a30c6e 0x32941d18b428067 0xbac2b181cd07fe 0x1b043d382bf057a) (w 0x1ccc04e82c316ca 0xcc3ac8b290efe 0x1ea42cf85f504b6 0xdc5a6409d8422))) (q (q (w 0xe32019c09d0066 0x1014305403786e2 0xefc147409d8802 0x21ac25041718782) (w 0x1a822edc3250423 0xeac0b646378a6a 0xbd417c8c1a8757 0x2be05784d08cbf)) (q (w 0x118c1f28be10e2d 0x1b062788a148cdf 0x228c6218239144d 0x160411d84d68473) (w 0x135e4ac818a8477 0x4b237ccb8b144d 0x2aca050c12f0142 0x5340bb412f84b6)))))))))) (q (q (q (q (q (q (w 0x1cd604183888e67 0x9a20cfc19f11bd 0x2eb23acc0f9111e 0xf9a2fbc3130bee) (w 0x11643188ca51376 0x1e7619287fe8f1b 0xc4a3cfc46f0fc9 0x98c3e647a797aa)) (q (w 0x1ffe13187948f53 0x1cd2417c36509b1 0x17da42fc85110be 0x1c8c38b85f784c6) (w 0x17dc3c748618e3a 0x21822fbc7950f36 0x2186377872305da 0x2d6a435c0830e31))) (q (q (w 0x89c54e48778a8e 0x234606581c4911f 0x204246ec63108b1 0xff2018c1f70062) (w 0x7de19883c30222 0x26ba408c45113f1 0x101c0c448df88a2 0x95c131877491e7)) (q (w 0x266e63d8b869217 0x25da422c84507c9 0x42408249bb89fa 0x28562a2852a820b) (w 0x205244bc377112d 0x6743ec48158306 0x2ace27d85808fb3 0x261a18cc31907a1)))) (q (q (q (w 0xf7433743d18366 0x16bc2fa83128cdf 0x154c0d449878292 0x82608682088353) (w 0x62a430cb8710c1 0x106458048cf919e 0xe5419083e8959b 0xbe417a8af89643)) (q (w 0x15fc1bb8aaa9667 0x15d44cc84389693 0x97405345758aee 0x15de599857e814f) (w 0x21725a5c9130e4d 0x21725a6c0df1126 0x309c2864b6980de 0x2e0644684f10a22))) (q (q (w 0x2e0e37080e90eb5 0x1de25c5cc1d02f5 0x88a5c7c6d9059a 0xfc40c54b3f967e) (w 0xf0c14485309747 0x18be31787b4974f 0x1bc25d5c29504f9 0x21545b6892d048e)) (q (w 0x65c0be8b868de3 0x2ae05588a0975b 0x1e6a5d8c1010b05 0x20c3ca4bbf8886) (w 0x4040684bcb8e3a 0x1bd4176877a97ab 0x2fae2a48a7097c3 0x7325dfcbbf0f1d))))) (q (q (q (q (w 0x2ff620b86090592 0xe4c109806f0bad 0x1372606c35d09ba 0x318211ec4d5047a) (w 0xc2456e4c0f86d2 0x309e6188794983b 0x30ae3ae80f90e31 0x2a6226cc99509b1)) (q (w 0x67423549958a8e 0x3140e4853088d7 0xdb41fc843910ca 0x219663483bf0bfe) (w 0x30aa54cc9950479 0xf9c0b68a851572 0x62255cc16d161e 0x8cc2c74c019802))) (q (q (w 0xc4c0ff857314c6 0x59e1a381669863 0x165406a823102d5 0x35618f860b0b4a) (w 0x1cca0b5c4571565 0x18742bc423181ae 0xe5402a88e88b4b 0x7a399c7e91002)) (q (w 0x6b436548e99192 0x2ad60028ab49567 0x30ce10181fb0921 0x7a11dc4f70475) (w 0x114461ac3711002 0x1dc261cc4fb0b02 0x1d7a61dc77308f6 0x19a42594abb9576)))) (q (q (q (w 0x310630f8388987b 0x1164264865b1765 0xc942d283890bae 0x310e2e782188713) (w 0x25ba627c3bf12d9 0xd3445d496f89de 0x314e0d3842e9177 0x40e04581030329)) (q (w 0x62509c4a31425 0x1bf262bc26100e2 0x1c72630c7bf05da 0x21e2363c6c700e2) (w 0x290c5b54879804e 0x2d22521c2a50546 0xdcc4894b498a8a 0xa442a282410af6))) (q (q (w 0xc0a521c0051486 0x2b745d68035048a 0xdd45f98415032e 0x290c184891306b6) (w 0x42415d827f060a 0xd74448424587fe 0x31b65d6841498d7 0x320e25e81d50606)) (q (w 0x14445e28add0829 0x315c5b144159906 0x1da439486bd1907 0x2f1456e8c918e1e) (w 0x1e7c3b94c9b8a22 0x105464d87750ef6 0xd6c1b9837517e6 0x24ac63589130a66)))))) (q (q (q (w 0x9142b185610a4a 0x290c001830904fe 0x91618281090576 0x2fcc489837518d9) (w 0xa8c2b083ff060a 0x91414889f9054a 0xaec5218309000a 0x1dd2122c3050212)) (q (w 0x9041224291955a 0x7ac0f880308483 0x3ac55e40318482 0x3ae1ca832107ca) (w 0x3aa0f5c4b5145d 0x52403784610c66 0x1b6462f8b250e1e 0x3ae01883050eda))) (q (q (w 0x1a0404683050521 0x166c07541eb83d6 0xc240188c2d0942 0x3740bc84668063) (w 0x24b4182892517e6 0xdd463b83cd090a 0x6dc1ad89f106e6 0x10641d483710126)) (w 0x1a5c439880d1226 0xc420981170666 0x18c1eb000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,130868655159692813781950478),(15,1094496220117393614),(16,1288047087694594070),(23,119310837670039),(24,136903090692231),(25,14362787926),(27,14832754886),(29,3394610785512663367712),(47,47193029763937394875020568141133643786),(51,1085488470032752779),(74,1139547611097399503),(75,510079659085119510680716787846),(76,16644522039),(78,224306345467970),(80,7969682573058819367055),(83,33853797224871843798065186),(85,8855364993670376947848),(87,58830449360938),(96,8117414157133615882380),(102,133605830647955),(103,1089987120515678387),(106,212522434652155894849248516127724973832003150833451026),(111,8523413693780991590534),(115,1012654900665982928595003260938),(118,963870386419859479),(129,5903674260600472608903),(130,824242854582894622),(138,16644522166),(145,68727262249020),(149,563013732679901244),(151,9335137998015349202993),(153,1035952723563503758),(160,163418362162067680691423887366),(161,10404369009578076233738),(164,1288047087694561294),(169,8080385559347973898273),(179,47189460052421325924415468021230051354),(180,6715331001493094449206),(181,139104395690141),(182,1540279456911474758),(184,8080642294215360282803),(185,14563377184),(191,66497856824778177679360139),(196,193520221224992),(197,1288047087694594062),(198,1288046537603203086),(199,1558296054712582170),(200,1121528813870399654),(207,157232243326993),(210,1558296054712647706),(212,126456119214201),(213,10201727009),(220,856725236946700783730016108570),(224,199018785882147),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(229,111234457600773039487164461),(230,1819482839713120290),(231,92918531571846),(232,95117554827398),(233,99515601338502),(237,194621209362531),(244,10847144912192706764806),(249,100066833784966),(250,486447589735653418),(251,8966158069548157690003),(254,891425031574052344718489616454),(260,9187559539076192723097),(264,48384350666774),(268,1342130966025822218),(273,102266125508746),(274,136355549659318),(279,409875946682949654),(280,56826413324833400894414988),(283,8356662278287673234794399320498205),(284,1139543212648317114),(285,1139539913509404845),(286,1058470170803470504),(307,36272091640024608841015330),(308,10551929453568162258958),(312,8855211862487154671756),(317,1378131176279400466),(318,34456821063449881121734662),(320,1121529913046163637),(322,1040418382992457758),(325,837769598330101906),(326,1089973376620331187),(327,1089971177462849682),(334,131953609793590),(335,11143175551486863441958),(336,7707625170669437038695704552865858),(340,1044921980941951006),(345,20535730199),(359,36269767071010208436469784),(362,66496823744058005826723980),(363,517972787932479526),(384,1558296054712647754),(396,28110587789834230777856006),(399,220457719103554),(403,103375480398456633684475911),(406,12027664488512367419398),(407,12027736546106405347334),(410,8671010166567827783815),(412,359),(427,1486237360290619402),(428,1486246156383641610),(437,129206509101195),(452,3948067150369521065998),(453,1058470171944542378),(456,113813011087375),(463,4462526301071959521138476877750415),(469,6936809416135599313488317245374470),(476,12470404365078758055954),(477,4612194984015327363104),(478,12470512453668838203410),(483,8929260079450982867150),(488,66498926758452450970247313),(491,68725382709277),(493,43432857034774),(498,1540279456911376406),(499,1540279456911474710),(500,1540278906820018198),(501,1558295504352788506),(504,981886983817388059),(507,100954161428869262558674958),(517,9150666051479267623085),(519,224306345295897),(521,972895730905047175),(523,36271058496239747815981080),(526,747746613329252432615513079842),(532,17594266599438),(533,1771058585456223633422),(534,68722698223645),(535,414379548256632864),(538,5131994389537594796814371133841422),(547,981902380672598215),(551,37480131907821365176582172),(556,420),(557,68727262109756),(558,31132275059505803405967370),(559,16980541628),(560,3506207),(561,12618090910408166268998),(562,708174244735740890134583304224),(564,4243233078744013463607),(565,3800425643785433899033),(566,409871001766641678),(571,416),(574,194620672491619),(575,194621209395299),(576,10551929453568162258970),(578,15705358563),(579,16242229475),(580,16242262243),(588,1040455772025569414),(592,428),(600,1040449725517127703),(607,136355617013990),(608,136355549880501),(617,8892389103251701981326),(619,17594266632206),(620,8707921659766699933834),(621,9335174031210683580598),(628,33853944816827836330737698),(629,37480722275671723854856226),(636,129206173786285),(647,1121528813870096557),(650,132506990739505),(655,63779392602162),(659,9039999091788108751027),(669,131956831871097),(672,931043344219167655751412547668),(673,921139219441970303187357696050),(678,1139547061408465076),(680,9298276039463032750258),(686,9187573055923462799541),(691,152227352245898735853438927594917670208271500682146261843334258760),(695,34714767393885933500573474003527278662164968439842),(698,9335156003616356540603),(699,9335151504415446753448),(700,424),(705,5792966772361025167496),(706,846853145309220565352855535686),(707,14351864145614343323654),(708,120410415939723),(709,14499438098204019736582),(710,14647012050793696149510),(711,1747425245675192354),(712,14942159955973048975366),(713,15089733908562725388294),(714,1842000837849972770),(715,3449143),(716,3481969),(717,3514655),(718,3547439),(719,413),(722,335),(723,10470162465),(724,3350811),(725,14698561690),(726,3514653),(727,3383583),(728,1080990366620844071),(731,136905573982361),(732,17594266632214),(733,119305400483869),(734,579422437386157457088412221594),(735,1805972040831008802),(736,136355548889143),(737,3187043),(738,139104933011672),(739,3186983),(741,3186987),(744,3350827),(745,846849518089030855946956030024),(747,56628540162062),(749,463919145969901590),(750,3186995),(753,3350835),(755,2029367051181713702926),(757,1292563332980850710),(758,3547447),(759,927821796849270862),(761,37783396492987540009615392),(763,623994323392716757737153200160),(764,270242368471695374),(765,63779392733266),(766,3547457),(767,118761685926023),(768,8523382168583599734931),(769,3187015),(770,218258695848002),(771,3285329),(772,222656742359106),(773,224306009800770),(774,3318087),(776,3318099),(778,3911088088881111302154),(781,136350046027809),(782,3481935),(783,3514703),(786,711649014735487006),(787,3187027),(789,1035908187906162790),(790,34457706651298199509360650),(791,9298212975317508284491),(792,3449175),(793,3514711),(795,563016481593196636),(796,7302553858654636807933865796984872),(797,264946977058585738679398121486),(798,532359555005559852862892752910),(799,3514715),(800,3948013102772724670478),(801,916177787583101432530488442964),(802,1089951383434608754),(806,3514721),(807,1080944184179867760),(809,702641815480746017),(812,3383655),(813,3449191),(814,3481959),(815,9335133469124001595504),(816,100066161770529),(818,2535581007851665260734022372622370),(821,50583642456090),(822,3416427),(823,846816880043695580120248672326),(827,7707625169460437423097580949667906),(828,37480832969646964994277410),(829,1116972981198831736),(833,1040449725517127830),(835,3416435),(836,3449203),(840,12765664863547799822362),(842,3449209),(843,968389382498336903),(844,396364600662482975),(845,27506272499040244306853919),(847,563016481593065532),(848,68727262249052),(849,544999334170386520),(850,12483543073),(851,16174678121),(852,5903647236803349586055),(853,9335174031206992150696),(854,3221569574),(855,4243215057748501389391),(856,1053925882802675799),(857,12282216481),(858,1135020366264770638),(860,136350045495326),(864,1121528814138736847),(867,1080950781652107279),(871,1135024764043100249),(874,684627416971264024),(879,1058466873409495197),(885,16644243511),(888,76473745663672971687264424),(892,139104396075177),(893,138553096110173),(901,14832754830),(911,16241279006),(915,819735405792378934),(917,102264380407942),(918,9335174031210079535318),(920,100066162319390),(921,1040450275608486086),(922,1504245711217672223),(924,981864992377716826),(926,16175046832),(927,56628540211214),(928,990912328102027403),(930,139104865886438),(932,1135043460169924701),(934,126458535788751),(936,1135006073687965820),(940,26297162157928485549760526),(960,32987429388305),(962,113261912719438),(965,563016479982428220),(966,8080367507011749019670),(974,103367400792108542871592982),(979,96723363809133163582980128),(980,138554572242993),(1002,1094495120471548102),(1003,136353267253361),(1004,50033617788953),(1005,945858186396508249),(1006,7583793184),(1007,307045703955184262901943255072),(1008,2332739575516922154294699868045344),(1009,13892935819),(1010,563013732679901276),(1011,2941215),(1012,118761685901447),(1013,1094503917638443206),(1014,1549697656571709014030),(1015,2892063),(1016,13893189647),(1017,968389932254576791),(1018,1585335794216992797),(1019,131951999713310),(1020,12215115830),(1021,86871821565985),(1022,1089990971020664967),(1023,131955220398129),(1024,127008023109834),(1025,9150679567226556440774),(1026,13892804747),(1027,120960977592459),(1028,15772278926),(1029,3547423),(1030,118211392708743),(1031,1360143716006101034),(1032,1139543761330290895),(1033,1080983767806247005),(1034,10552465453941830967318),(1035,2482463),(1036,13892698183),(1037,113812742332561),(1038,13892116495),(1039,1094498968694874259),(1040,68725382578205),(1041,1094477525801844870),(1042,8043712770668483002454),(1043,139104396075240),(1044,136904768675993),(1045,1139547611231568050),(1046,3121505),(1047,129758144053387),(1048,188030850195478),(1049,1058472916629209118),(1050,86322065752154),(1051,1032479775976032704315389599826),(1052,120960977617035),(1053,837756952402681990),(1054,139102919450778),(1055,127007485845639),(1056,3481903),(1057,1346604878839218210),(1058,1292581477405999126),(1059,8486484121853924925523),(1060,136355549855927),(1061,1117010367546597430),(1062,3416445),(1063,213310893523010),(1064,1288072926284996630),(1065,986407080079843475),(1066,1139547611231699122),(1067,1094504467595583658),(1068,66196141802109452939427862),(1069,3416411),(1070,127008023109774),(1071,2914918868503589281814),(1072,76171182054748609246560286),(1073,8633787858466026315806),(1074,8966176086696251818199),(1075,8966135548799832473746),(1076,8080394566547161645196),(1077,1035914782559559695),(1078,16174620839),(1079,132506923385005),(1080,16174678125),(1081,118211392684167),(1082,1035947773277192231),(1083,1121529914053157045),(1084,13892771975),(1085,1094495120471548054),(1086,29922832695026112912244742),(1087,32341200879119882891968518),(1088,837748151007035408),(1089,9298275992726473170974),(1090,16175169585),(1091,136355146186807),(1092,1630414672786972770),(1093,13651153631026661179442),(1094,15772434602),(1095,102266662354989),(1096,1058470170803519626),(1097,127008760782983),(1098,1612345298024710199),(1099,133056813555926),(1100,118761685377159),(1101,129207314800782),(1102,129207784038539),(1103,9187577560622870315190),(1104,16107815056),(1105,1139543212648317098),(1106,8486470663288824971398),(1107,1094498968963571890),(1108,120960977428619),(1109,1139547611097399374),(1110,73450582456316567458594962),(1111,76473487400254785128300658),(1112,139102919475402),(1113,986406529451647123),(1114,990912328639144083),(1115,3481963),(1116,139104060407989),(1117,1630433370859987042),(1118,1062978719843827884),(1119,16175136817),(1120,481935743771099215),(1121,1058466323049865370),(1122,16107307057),(1123,14020088508102268911676),(1124,1094495120404332698),(1125,16174096433),(1126,120410416398478),(1127,7890565457472276351062194079899674),(1128,806238351946498182),(1129,968389382498762887),(1130,233649442471950),(1131,139103993290906),(1132,129207314800838),(1133,819734300642762767),(1134,343),(1135,1139547061408899291),(1136,931039717331005828323848421448),(1137,68725584314442),(1138,225330477507074490447171829766),(1139,1099011915513651410),(1140,8966113033551817031834),(1141,13356005721448725102666),(1142,136905372786864),(1143,104576031414278396255133725),(1144,16175136989),(1145,1585333595462623264),(1146,3394610785512663023642),(1147,139103993290939),(1148,139103993348315),(1149,139103993348303),(1150,14698537102),(1151,1085494518957400233),(1152,224306009858114),(1153,86441553801710807428620317),(1154,133053457252406),(1155,1771076599854733115406),(1156,68725584363552),(1157,1360219041343782926),(1158,75264524642054433703165984),(1159,120410415964299),(1160,136351656951838),(1161,13893189767),(1162,1035946675981140174),(1163,126458200187082),(1164,1139543211641249949),(1165,131951999180830),(1166,13208413754460270772294),(1167,136905372786861),(1168,136904701575337),(1169,136905372336297),(1170,1121529913046130869),(1171,8966176093294126874830),(1172,1044962122311319758),(1173,1040455772629557383),(1174,1139547611231781084),(1175,129758144356491),(1176,129208053055695),(1177,1121529911972389045),(1178,1117010919182229575),(1179,1135043461848514770),(1180,73148904228073844054827122),(1181,986403780672577675),(1182,1612416766616289350),(1183,132506989699121),(1184,1040450275608510671),(1185,136905372827879),(1186,1842040971165237282),(1187,13892698187),(1188,1630427866926506058),(1189,16241279009),(1190,12507189738243388162054),(1191,136905372786909),(1192,139102986526908),(1193,1139543212379832464),(1194,1040449725516931207),(1195,4243161000805453258781),(1196,287),(1197,113259899133976),(1198,990912328974688403),(1199,1139544860908806301),(1200,2068998919981883390543564107759622),(1201,381),(1202,12618090908207934595091),(1203,1139543212648267957),(1204,1139547061408858332),(1205,66497856865312223794495628),(1206,118211594018951),(1207,1139543212648317149),(1208,901329760961728956335557001259),(1209,972895731106177177),(1210,139104060145821),(1211,1139543212715376813),(1212,14020088509751939129436),(1213,1089990971088363718),(1214,14905532195049333653538),(1215,9298276039463637147858),(1216,1094504467595583690),(1217,1044962120432017577),(1218,8892371099301170503862),(1219,2213825479221526577166),(1220,1058466873409265803),(1221,990912328638914717),(1222,132506923581659),(1223,914318695018381448),(1224,1625828055736188962),(1225,120409073836179),(1226,1121529913650462901),(1227,1058466873409495179),(1228,1139540462862295195),(1229,9335038905074752634913),(1230,138555110105277),(1231,517964540790104090),(1232,1040450275608019079),(1233,63475173277808086433841299),(1234,1089992070801309898),(1235,136905506881717),(1236,563016480049299488),(1237,118761684885527),(1238,1666466566462398514),(1239,1139547061408899292),(1240,129207784677578),(1241,1139547611097555175),(1242,1044962122311057576),(1243,16711065689),(1244,16175161576),(1245,139104395952301),(1246,132506923581647),(1247,1040450275608289415),(1248,136905372786904),(1249,1094495670428213395),(1250,139104932921525),(1251,1139547609687875765),(1252,127008425828559),(1253,15827824379233628250182),(1254,8633913946610403524687),(1255,1612416766616059942),(1256,1932092074401251350),(1257,136905372663977),(1258,7969754636150751019153),(1259,97318256050320),(1260,129758144053347),(1261,1094498968963309715),(1262,1139547611231781083),(1263,15772434653),(1264,911200342474988358849300062256),(1265,15906595026),(1266,1139547611231641815),(1267,12765664862997775466522),(1268,9335169527061702738093),(1269,1139547611231822044),(1270,1139547611231822043),(1271,1598806457971965986),(1272,15772278982),(1273,9335137963375833579550),(1274,16712007797),(1275,127008291610831),(1276,1089992070801309903),(1277,113260302041103),(1278,132506990256273),(1279,132506923147409),(1280,120410416398475),(1281,56825306493165181198278796),(1282,120410080518298),(1283,13651153627726985224245),(1284,9150638968851158327395),(1285,1058470171944542394),(1286,129207784562827),(1287,1058472920723677391),(1288,132506654736553),(1289,1612416773058781282),(1290,1139547611231699154),(1291,13893156879),(1292,116006866083914),(1293,1094495119531794579),(1294,16175136971),(1295,1121528813870309583),(1296,136354073067610),(1297,136355616964811),(1298,113812742193227),(1299,139104396075184),(1300,163424407602926079720237907974),(1301,7626493056676983223126425174868034),(1302,544759813907237043329574289551),(1304,166033839407118),(1305,1044962120431968425),(1306,837767398367150230),(1307,100067437764751),(1308,136905574113449),(1309,12618090910408166268950),(1310,5903674262249538740366),(1311,8855256877040266960950),(1312,139104932790453),(1314,1139547611097432281),(1315,1121531013564825817),(1316,136355549880497),(1317,968361341193633816),(1318,1747464832657760300),(1319,1751958532116537354),(1320,32038452879353364712013834),(1321,6973711533054328791094),(1322,131953610326070),(1323,113261912399926),(1324,100065222451254),(1325,16644489368),(1326,1094503917571096746),(1327,7637672709877644050571),(1328,131955221250102),(1329,208915598639157),(1330,213308745850914),(1331,122407096840658888262115334),(1332,222104838873122),(1333,819754099772031030),(1334,113812741644303),(1335,120960977551507),(1336,1139544860908757149),(1337,9150287688078612226075),(1338,7637771786870221488182),(1339,8117409665079062012051),(1340,7637771781922016583734),(1341,601707171482019217629267410998),(1342,10551947455322220896270),(1343,1040455773166624934),(1344,15906496654),(1345,9187564043226314358990),(1346,12617969311018801094687),(1347,792721505884709000),(1348,968387732895309959),(1349,139102919475354),(1350,1139543212648317101),(1351,113260301787166),(1352,1035930181090803726),(1353,1085496717980688557),(1354,131955221053470),(1355,202317723697256),(1356,9187573052624592257192),(1357,1089970077414260850),(1358,102266662387880),(1359,1288072926217846806),(1360,810742502202261534),(1361,8523328107792261324935),(1362,1094503917571063974),(1363,1094503917638443174),(1364,13825949840),(1365,1139547611231781052),(1367,131956026753114),(1368,119859250954333),(1369,136349106503713),(1370,8966153565948462940307),(1371,8855491084563197567006),(1372,846820507706706249576388157522),(1373,8634112154473641828406),(1374,1499166),(1375,1139544861982433437),(1376,932325396946477086),(1377,13577348635934797389872),(1378,1657391190910009447),(1379,8892141388778314014750),(1380,1472705668405592098),(1381,1139547610761617589),(1382,9187573043827760636039),(1383,1288047087694594065),(1384,86871619592222),(1385,9335174030106943537182),(1386,16174653585),(1387,990912328639144093),(1388,57496048109911269118111202800784588822),(1389,1135026963468754974),(1390,10604380193),(1391,927841589400092687),(1392,8892389092256384262289),(1393,716156463526002742),(1394,13208386729564038815782),(1395,13208337187767973437495),(1396,9150666051479267508390),(1397,9298276032309361516649),(1398,7464223873909382567507512227364898),(1399,1116991675178483832),(1400,13355924648408021327914),(1401,16175136909),(1402,129207314800775),(1403,139104395591853),(1404,124806650757288),(1405,98967590600871),(1406,9150404784419448447030),(1407,1099011914909573335),(1408,1094495120471548039),(1409,123615100178952994481725446),(1410,990912328102273181),(1411,3651269535540843043352774788104222),(1412,1058466323049701515),(1413,9335169527061367193780),(1414,120410617364555),(1415,8486430102296889712670),(1416,128654740119690),(1417,1094495120404078731),(1418,1053941280395296874),(1419,98967590625448),(1420,927840490828922958),(1421,1035941176207327271),(1422,9187564043226314096808),(1423,139104933011688),(1424,12618505269611363713046),(1425,1085469776858718353),(1427,8486186851288941322263),(1428,14362001441),(1429,1035926881885814886),(1430,1117019163639873575),(1431,133605361377434),(1432,50179695630958817811905676715346771974),(1433,1139535512979595432),(1434,175929444237344),(1435,222109200908327),(1436,2914801757321091604502),(1437,6936696433977169445009),(1438,136905372819687),(1439,6863008549520195027115),(1440,1585335794418778144),(1441,1824026574803501122),(1442,1693419988130136137),(1443,1837537373685612610),(1444,139104933011644),(1445,7637861873705840361526),(1446,1040455773166624950),(1447,1094495670428459155),(1448,127007485730951),(1449,13356375013869389955087),(1450,1914089222441812010),(1451,1058466873409659027),(1452,8560329705972183736487),(1453,136905574195431),(1454,139103993192618),(1455,132506923425962),(1456,132506923524266),(1457,432),(1458,4026925088),(1459,117570471175457090184601610),(1460,127008023109647),(1461,139102986346675),(1462,1139547611231649980),(1463,1121528813869506649),(1464,1612416773058781222),(1465,891425031574052344718489354278),(1466,13208954221050171277350),(1467,767614100285683726121861111835),(1468,503638508511097502809358106138729496510498),(1469,9335174031210683621558),(1470,14942159955973921456143),(1471,950361788171845811),(1472,132506923581620),(1473,8043600154838469697559),(1474,111829881547431942942285874),(1475,10604478497),(1476,1139547611231387805),(1477,623988277582909994478114914452),(1478,66497856761726133561598091),(1479,16644522136),(1480,139104396075057),(1481,1139547611097522349),(1482,139104932561077),(1483,8356649896470056066161191283949602),(1484,1010267275345448851108805279782),(1485,59485386977857125768472547715988111394),(1486,136351656935452),(1487,222849155601896803509655912454),(1488,3099377299843950452770),(1489,86446239720617418101612558),(1490,75264229273503114548084790),(1491,1094498968694907027),(1492,113813010628679),(1493,4206154914420542750726),(1494,8117414156033902870561),(1495,1135020366264647741),(1496,7932807100959110078600),(1497,13208332681419566997559),(1498,136905372278929),(1499,9187573052623585460403),(1500,122407096840658888262115343),(1501,138552290541681),(1502,65889777709046191922167814),(1503,1135026966689980494),(1504,129758144512207),(1505,139104395567249),(1506,1085466478256726161),(1507,12618469225971206258775),(1508,15089711400461669777437),(1509,1080977170870697999),(1510,136905372786737),(1511,136905372827817),(1512,136351656837136),(1513,12765709907790410670106),(1514,64987511238522682488291475),(1515,1342130966025822235),(1516,1837519780090232861),(1517,15089711396063623266333),(1518,74962256293718160368271494),(1519,1842040975191941154),(1520,138550948626493),(1521,720662261774008456),(1522,12027736552154121953286),(1523,6383294111765278867592),(1524,76472675437228434505547921),(1525,1139544311152943261),(1526,6235720156976579199116),(1527,6309507128873035325576),(1528,37782363281650332834529314),(1530,9297978718315480530976),(1531,720655664368648241),(1532,6678442016945168629896),(1533,76472675473257231524511897),(1534,2434109531760197747576973203701794),(1535,7969808679346547925142),(1536,123323420671518404579442720),(1537,132506654679185),(1538,117660227412057),(1539,16107651151),(1540,1612413468081176614),(1541,113260301500449),(1542,1058470171138383927),(1543,120410416062603),(1544,136353267761230),(1545,1116991675178483767),(1546,1116992775227015336),(1547,16107815098),(1548,139100905865373),(1549,1080962878159519856),(1550,12282101793),(1551,139104395698349),(1552,927821796849270897),(1553,113262181203983),(1554,98967926169768),(1555,8855473096552094556231),(1556,13208386729564038815799),(1557,8486322015906839584791),(1558,10604445729),(1559,981883686357368922),(1560,960756330244797690802413518880),(1561,196819494387753),(1562,1094501717876883671),(1563,9298240005716868702286),(1564,9335147008513139204284),(1565,1053968769125081187),(1566,15053083657681976754216),(1567,1139547611231600792),(1568,1932087675817869326),(1569,1819512526527094794),(1570,8154226577188200743051),(1571,16174899376),(1572,1085494518219399344),(1573,113812742217867),(1574,1022435325195247754),(1575,1094495120403849351),(1576,1058470170803527819),(1577,414379548256632861),(1578,1117010919181975702),(1579,15975177624101723562001),(1580,1040455771018895529),(1581,8670987639219748421766),(1582,1080981568514555993),(1584,1135033560404377661),(1585,136355549462640),(1586,1135024762164027481),(1587,129206508986507),(1588,1094495670428688586),(1589,1058470171139063946),(1591,136353804664921),(1592,129202415288454),(1593,6494033124652764766344),(1594,166033839439910),(1595,12282167329),(1596,12483493921),(1597,1139531116342124698),(1598,126454441230369),(1599,711649014735487009),(1600,74962256293718157952106630),(1601,297256269251862545),(1602,203417369329699),(1603,6493961063209630810252),(1604,1121528813870399670),(1605,116010557571221),(1606,599232500292500697545736077446),(1607,1139547061341741286),(1608,102265185763360),(1609,76473708765689471985008826),(1610,74962367019223544285446278),(1611,9335137998015013822650),(1612,70730204155700334916419614),(1614,113259361976353),(1615,131951999180833),(1616,119857371365409),(1617,128653464518689),(1618,6174736416),(1619,136351656837153),(1622,75264524660099074420359198),(1623,75264524660099073212293150),(1627,136355146809450),(1628,73450582442805770187129014),(1629,8707921659766498492554),(1633,138550679928953),(1634,131953610391664),(1637,1035927979517337616),(1638,1040450275608043655),(1640,136351656951841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4046898f1511 0x106c4ea4093832e 0x2e1c5fc8be7000e 0x23401a80930612) (w 0x4240188197183a 0x9241bb817c8127 0x45c34b406d80da 0x24e0498c7681bb)) (q (w 0xd7c03187e300b9 0x3292031c089100a 0x155c2b740eb8f16 0x652084c2c70596) (w 0x219a08bc147010e 0x6420f5c49907e6 0x126a120cafb15f2 0x2174019424596b2))) (q (q (w 0xa4620c89728493 0x2d7c1ae886f0445 0x9ac0348c868447 0x45e0d78116854b) (w 0xaee1fa84971971 0x14bc24b80c707f9 0x125c5d344158a56 0x10542ad83f50576)) (q (w 0x10a445b8b528577 0xb043b144158af2 0x2c12233c6e9060a 0x119c3bb452b88aa) (w 0x2ed4457851088cf 0x24022abcbb51272 0x103e2078ca50882 0x36c2de8305051d)))) (q (q (q (w 0x5f40bd806901ae 0x226c22981b302aa 0x233c09b85868adf 0xba448282bf0b1e) (w 0x166c233856f0e06 0x1f7414d82e30942 0x1e5c03e807700de 0x1e1c5b180190106)) (q (w 0x1ddc3a3894b04c6 0x7340fd829e8adf 0x2e41f545bd8b9e 0x299c2c886818b72) (w 0x130c1c9834d0b7a 0x15e442084a10c7e 0x217410488488b7b 0x3bc07887630f4a))) (q (q (w 0x119c4a5813d0b72 0x131c0c742098f62 0x111409d82530a16 0x73417881fb0406) (w 0x128431f85bd0f86 0xa6c2bc88410b32 0x1f403b806f0fba 0x2d8c00c80830f2e)) (q (w 0x1d1c4a582630f0e 0x1ac13842f18be2 0x89c17487030366 0x252c3ee850508ce) (w 0x2ff41ea897884e3 0x110c14f8347013a 0xbc40fd82cb1682 0x12843268271039a))))) (q (q (q (q (w 0x11dc42685791082 0x164c3d887dd0536 0x2df42e7807d00ee 0x20c3cb856f0412) (w 0x2d8c00c850500de 0x1d1c4a582630f0e 0x18fc09e86808413 0xd6c3d842718942)) (q (w 0x252c1c9834d04e2 0xdfc1a383a685d3 0x155c4e3877685e3 0x110c3e885410f9e) (w 0x18cc10487c90b0a 0x62421f84590d2a 0x131e4a584a10c9a 0x117423f8235099d))) (q (q (w 0x1eec249848f04a2 0xd2426387a50662 0x18a417883a7063a 0x432a868d0c42) (w 0x196c04d8b7d0b0e 0xdfc2bc88b708b2 0xe541908393069a 0x1dc5b2829b0412)) (q (w 0x2d8c3c3801900fa 0xba617487471296 0x1f44178c4fb0a21 0x1ac056431d8886) (w 0x4ec38181b3098f 0x23f43d8831d031e 0xe4c1a682e904b6 0x1f24250863f08ce)))) (q (q (q (w 0x35c05042e98412 0x166c2338a7d0e06 0x22404686450942 0xba4037842901c2) (w 0x30c2d5431d9296 0x119c18e87b10142 0x384044808d0c8a 0x1bc0c581350852)) (q (w 0x12842cd894b05d2 0x1ec441e87d08143 0xffc0c484450fea 0x6cc1cf431d9296) (w 0x62421f831d0e06 0x38409a80a107fe 0x224214818b0c8a 0x119c174806f011a))) (q (q (w 0x1284326859b1296 0x6412d83d08143 0x4d43a38b630f0e 0x119c2cd80830316) (w 0x62421f80a10f2e 0xba64a584a10c9a 0xc760d98035150d 0xe454d84ff06f9)) (q (w 0x18405680b100aa 0x35c06d831d0c8a 0x62421f82e9025a 0x38432682090f92) (w 0x1e1c00c825b07b6 0x1e5c041874716c6 0x6cc250894b0142 0x5d403342e988ce)))))) (q (q (q (q (q (w 0x15401c8a9b00da 0x18405680b100a6 0x35c06d831d0c8a 0xba41ff812d0366) (w 0x8243e484670366 0x6412d83db01c2 0x4d43a38b630f0e 0x2843cb80830316)) (q (w 0x1b6250859b1296 0x168406982e500bd 0x161c3058bd914d2 0xd0400d8b030b22) (w 0x4e405a825d0e6a 0x15c41ea80d480bf 0x1f42069ca6305da 0x32941cc80d308a2))) (q (q (w 0x17c1a6843b087e 0x1b4381813b0f62 0x62c12f8135016a 0x1e5c04183db0032) (w 0x166c30f884d0142 0x128423b8b630b5a 0x252c08f87870e8e 0x1b2202fc09b08ce)) (q (w 0x1e1c4a5805f1906 0x2b6202fc71f0e8e 0x3292036c3b301e2 0x7345a18609081a) (w 0xb1c16582650746 0x2861068a328137 0x1482069c50f0605 0x161c3028277075e)))) (q (q (q (w 0x13b433c86730cea 0x5c11982010a12 0x9643568345008a 0x19745b1859d15ca) (w 0x2bc23b86870af2 0x14d409540d588f6 0x5d61988732825b 0x826171830d13c1)) (q (w 0x17a106c4831319 0x11d42ed4265954a 0x11c41f081a484ef 0xb96220884e834b) (w 0xba6616830718f1 0x17a18ecb4900bd 0x229c02f439f89b6 0x1aec03987568747))) (q (q (w 0x77c0ff825680e7 0x28920ffc5b51082 0x288c1c943af8642 0x119e298805e87a3) (w 0x136e1d484790a32 0x17a276c3af0929 0x7c49644ff9056 0x143e55a805e8a13)) (q (w 0x146648f855d0481 0x3a26bc08309ad 0x6ec2f3400f835a 0x1b2298c1bd037e) (w 0x215c02f406d827a 0x155e24189948a83 0x17a1dfc3bf00bd 0xa0c02f427f84fe))))) (q (q (q (q (w 0x151e2a3805e8507 0x17a2a4c54900bd 0x14bc02f452d8a5a 0x120e241805e8a5f) (w 0x17a2a7c5170a9d 0x145c244455d9046 0x1496292805e8913 0x17a294c52900bd)) (q (w 0x145c14745238a46 0xf3628b83cc851f 0xf2a2a2c54500bd 0xf1402f43cb8a2e) (w 0xf0e1e1805e878b 0x17a146c5170519 0xa1c02f42898512 0x15be464805e850f))) (q (q (w 0x17a243c517090d 0x24b402f45a1926e 0x179e499805e8b7b 0x25ea2f8c97f00bd) (w 0x1fac02f46218a2e 0x19d64c0805e8c8b 0x17a340c7d500bd 0x145c4d246c993ca)) (q (w 0x1c0e4f6805e8dd3 0x17a38fc9a700bd 0x145c4b447339436 0x1d8e28b89ae8e8f) (w 0x17a3bbc80300bd 0x22b402f47879386 0x1e5e44f805e8f17 0x17a140c28100bd)))) (q (q (q (w 0x215402f479f94f6 0x15462a8805e8f4b 0x17a3d8c92700bd 0x2bfc02f47bb9602) (w 0x1f2628b89e88f87 0x2c2a3e7caab00bd 0x145c2a647d18a2e 0x1f5658f805e8a9b)) (q (w 0x17a3f1c86700bd 0x277402f47eb9626 0x208e597805e9007 0x17a415cb6d00bd) (w 0x2e2402f45c58b8a 0x2156492805e9093 0x17a42bcb7b00bd 0x2d3c02f486794ba))) (q (q (w 0x229e473805e913f 0x17a456cc3f00bd 0x276c02f481f903e 0x232628b8c92915f) (w 0x237a44bc517112d 0x145c3fe48cf8a2e 0x237e64a805e8ffb 0x17a473c5171919)) (q (w 0x7c02f40cd819a 0x2406634805e803f 0xf1a482cbb700bd 0x1cb402f43c78a2e) (w 0x249650a805e8e5b 0x17a493c9eb00bd 0x149c02f492d954e 0x24ce28b89f88a4f))))))) (q (q (q (q (q (q (w 0x204243bc87700bd 0x2b3402f48118a2e 0x7de0fb805e926f 0x17a355c6ab00bd) (w 0x23a402f486590ca 0x24e65f5805e91d3 0x17a4a5c99500bd 0x2e9c02f46f18de2)) (q (w 0x25ce54c805e92d3 0x17a4bccc3500bd 0x7ac02f497b9872 0x21ee43d805e83d7) (w 0x17a067c517019d 0x313c02f42bb8576 0x836106805e8a2f 0x17a284c50900bd))) (q (q (w 0x155c02f45198a32 0x155e0d9886880bf 0x2d520bfc05702fd 0x1eca434c57908f6) (w 0x7d43b7497f880e 0x121442a41f58ed6 0xb5c3b8485590ee 0x58c0be49818ee6)) (q (w 0x129457241638182 0x1dc46148752932b 0x2ac465249a58ee6 0x26be3458542934f) (w 0x1bfe37f819b0e35 0x32924e1c8210ecd 0x276e1ff89d5887e 0x66e0cd83070e19)))) (q (q (q (w 0x1bca4eec6f313b6 0xe3452b45bb8b76 0xdcc4f1876107da 0x1d824f0c58109f6) (w 0x279617184fb0fba 0x1f745b285150ec1 0xb8c4f2857b0ab6 0x1114652451593c2)) (q (w 0x27741ff85150eb6 0x1bcc20c86d70346 0x106436b81a31386 0xe520d1c3ff0de6) (w 0x1d5c35d833114f2 0x1d822bdc39b074a 0x1d6c4ae857b119e 0x5cc22684450ece))) (q (q (w 0x66c0d189dd0de6 0x14cc104419b8de6 0x167c35187dd0cfa 0x16ec3b387630ec2) (w 0x1d940cd875d034e 0x1bcc1ff89dd0346 0x69c410419b8ea6 0x106a0d1c6f307fe)) (q (w 0x10fc3b08a450336 0xe6c49987568413 0x1d6c21f819b0412 0x32920cdc6f3088a) (w 0xffc0cd86f3034e 0x66c0d187668337 0x68e46e8a3a8337 0x66c0aa837502f9))))) (q (q (q (q (w 0x322c1ba81788413 0x2c1456b820905e6 0x6744ea819b02aa 0x1d82104c3ff0dae) (w 0x6845b28559127e 0xbec3b38afd025a 0x1d7c0be869305c6 0xd841b983750b3e)) (q (w 0x10642298a050eca 0x8240cd815507fe 0xf2c1ba82d48af7 0x15ec2d58453140a) (w 0x8260cd81550412 0x4fc0c5804513cd 0x32941a082e50b0e 0x166c0d180f101ee))) (q (q (w 0x6842bdc4a10c7e 0xcc25086330cde 0x1c341ff87550e4a 0x49c05445bb8eb6) (w 0x1ac060818114f2 0xe6c1d287570d76 0x10fc52987630ec2 0x6844848ca50ece)) (q (w 0x66c1ff85bb0832 0x25aa060c75b0e1a 0x115c2c089c706f6 0x2fd40cd841f05f6) (w 0x1d6c06086d7033a 0x1d4c38683ff0412 0x2a40308ae28183 0x1fe43304127832a)))) (q (q (q (w 0x5bc57181288303 0x49e054812700c2 0x22c57185830e4d 0x29aa093c127010e) (w 0xe40b48be917f6 0x2f6a093c127006a 0x1c1404e8313057e 0x17d420387890e96)) (q (w 0x4a62d3859f194a 0x25da0b4c39d17a1 0x1cfa0b7c4fd08a2 0x14720cec25b00ea) (w 0x307c3e442098562 0x76417c87d08cc3 0x1f26037873e8ec7 0x24623fccbc30b4d))) (q (q (w 0x69c37a48dd88ae 0x1fe646e87f89267 0x24fe3bc8c05134d 0x1a2c33486390a85) (w 0xaf415f85bf0b2a 0x159428287290c73 0x1164344865b044e 0x79412f8b9a8d17)) (q (w 0x14740df863892bb 0x1a2c17c857d0a66 0x13f411385650a0a 0x1a2e22c86890cb6) (w 0x25de455855b11e1 0x144456a819d0d89 0x16042be897709fa 0x1a2c23d8c3b05f2)))))) (q (q (q (q (q (w 0x121c546855309fa 0x13f43b18114833b 0x1c6414880328d17 0x230447783a9108e) (w 0xb0437189770f56 0xbe42c0857d087e 0x6743b887b70dfa 0x11dc42d868b151a)) (q (w 0x5bc46e84fd055e 0x2e4c330419d890e 0x4a4019419d833a 0x1fe45b2412992f2) (w 0x1d12148caf704b6 0x13f414882e30f9e 0x89c1578129033a 0x1444135825b087e))) (q (q (w 0x1f3c46e858102de 0x67427e829105c6 0x66409d84d68253 0x6661358c7282df) (w 0x3363c580cd1045 0x3341d185270f85 0x1cc0da80a8833b 0x1bc1fe8697004a)) (q (w 0x604010818b01c2 0x191c0ad85af0e1a 0x1eec49b83ff0312 0x5540af879f06f2) (w 0x6042d08823026a 0x114421f80cd077e 0xd842424073833a 0x1cc1df83fd066e)))) (q (q (q (w 0x16e4386415b9202 0x56c07081810226 0x56e1df8439026a 0xcf424b850d0539) (w 0xff44f1835b0eae 0x1640ad8727018a 0x1cc1df89010872 0x62a0adc37100b3)) (q (w 0x56c474813515be 0x202c3a983070e1a 0xffc0c081890ca2 0x1c320cec059087e) (w 0x20140c581c902ae 0x145c0ad856f026a 0x202c039870b00de 0xffc0c081890ca2))) (q (q (w 0x1660ce8059087e 0x25042428a751185 0x21ec3dd8073077e 0xd3442f407380b2) (w 0x264c38687271276 0xefc0c08753060e 0x38434083210f76 0x1cc3ab805910f6)) (q (w 0x303c537872680b3 0xd6c0cd84531226 0x56e33388e080e7 0x1a542ac83490c12) (w 0x2bf465284590892 0x1d542458c890eca 0x12243b083ff0302 0x12d42448244833b))))) (q (q (q (q (w 0x2fc409641b591da 0x80c304866711c2 0x112457e85590692 0x1d941ff87550e4a) (w 0x9ae1d885d2848b 0x1d545a18afd02b5 0xc1c2dd415b8eca 0x115c17d8581112e)) (q (w 0xa463b387530336 0x115c0d981270181 0x1222060c41f0336 0x108c265412793e2) (w 0x329423b866d0bf6 0x14cc0c085150eb6 0x200455d875f09be 0x1d844af839b0eae))) (q (q (w 0xdcc14883ff02d6 0x1d4c17d858109ea 0xa463b3819b08ae 0xa441d280c10d75) (w 0x1d4c17d816b0ec2 0x912060c19b0ece 0xc7c314864308f6 0x1d9434a85590692)) (q (w 0x112422c86890eaa 0xffc4848afd194a 0x91620d83dd0302 0x1d7c23e898d147d) (w 0x18a43218479048a 0xd245a1831f0caa 0x112434a86890ab2 0x242465284590eb6)))) (q (q (q (w 0x1d9420d8afd07ba 0x3040c0875507fe 0x1d6c0398a56848b 0xffc0c080c11212) (w 0x26340ce8aba8523 0x304484875b08f2 0xa443b0818107fe 0x6742b3875c853b)) (q (w 0x196c12285530ebe 0x11dc33684590d12 0x18a45a18667053a 0x1cc3ab8399063e) (w 0x1124484875b0522 0x3040c083ff194a 0x13c41be419d8eaa 0x1aec035819d06c2))) (q (q (w 0x1d840398757073a 0x32943ad843f0522 0x66c0c083ff1212 0xa8c14640738182) (w 0x66e01a81308183 0x231a0cec3b10a3d 0x1384434424592c6 0xa461168218851b)) (q (w 0x1adc2bc826111a9 0x31fa14ec06f1582 0x1fca18fcadd0112 0x9c064862500aa) (w 0x95c0f082ce8837 0x2d9411588410536 0x46c14e811f0af2 0x1bc38c81a90836)))))))) (q (q (q (q (q (q (q (w 0x9840138709055e 0xa7635b81ad0192 0xcbc11581fb1591 0x95412b8405003a) (w 0x210414d83e707d2 0x11642bc8b650c62 0x1c241d481ad04c2 0x38438a848b0d6e)) (q (w 0x15414e880100de 0x324013837f0c4a 0x11643188b20803b 0xfa41908c4a83f7) (w 0x1c541d484590c62 0xa7400e81fa853b 0x41438a83a901c2 0x41443c811a820b))) (q (q (w 0x741ca41058192 0xfcc625810507e6 0x4141f784130c4a 0xd7c1c6401d8192) (w 0x38450b8428820b 0x740d0801d0237 0x7ee4e884a0803b 0x7ea14ec3050ed9)) (q (w 0xa741d482cf8642 0x7600e83f301c2 0x7406488790239 0x47663287d2803b) (w 0xe5214ec63f07d5 0x18921f5c01d07e6 0xfbc06481050fd2 0x46a082c01d07e6)))) (q (q (q (w 0x7600e810507e6 0x3241f58027063d 0x326184801d803a 0xc841f983e90065) (w 0x128431983a901c2 0x740648193072a 0x3261e6801e803b 0x1960328c4502f9)) (q (w 0x322082c4bb1051 0x24243ad411b88a6 0xd8437441938ece 0xfbe50e839287d7) (w 0xef220dc06f13f6 0x7ec1e780bd129a 0x10403f83250bb6 0x99a1dec4290b72))) (q (q (w 0x4ac1228b6507b2 0x99e1f6833e8257 0xf663bf80f91061 0x1cd220fc2c30f11) (w 0xc5e18b83150b4a 0x1d1a211c0f903f5 0x225228ac4ef143e 0x1f5218ac31b062a)) (q (w 0xbe417a86ab0972 0x106416086da85f3 0xf6418a878302ea 0xc5c318865b0efa) (w 0x107c183871108b2 0x120c5a643158ed2 0x1d541828768862f 0x2bd40d44315862a))))) (q (q (q (q (w 0xf6625a87d48637 0x26d220fc3ed088d 0x111e24181d704fe 0x111c11e81ed0515) (w 0x62a0f6c483125a 0x1e603c8447827e 0x38e18a80e301cd 0x39e28f89b70345)) (q (w 0x1652293c01f124d 0x16aa2b3c25d04be 0x29bc0b0456f8782 0x21ac58d41618876) (w 0x169618c83e68afb 0x9a415c80411755 0xc5440585ed0902 0x174e25c892c8b77))) (q (q (w 0x110c5a0882d0ad9 0xcc434c80328bb7 0x44430046298642 0x98c12f86788c03) (w 0x120c47c42338466 0x110c66187488c87 0x144201dca210076 0xec0cb898f13ae)) (q (w 0x1ddc2788675069a 0x1e5a01dc483111a 0xb4c64b46618ab6 0x1ddc01d84ef0b02) (w 0xea41df80c90cc2 0x22340f8802303de 0x2174322826507fa 0x268419b889307fe)))) (q (q (q (w 0x102a011c483000a 0x25a440f88bd151a 0xd741b28509038a 0x190c44684f50cea) (w 0x17c201dc0230906 0x13040f640c98786 0x75c5ee41ef8516 0x120c1b981ef0aa2)) (q (w 0xdcc62880230192 0x32424184f118e2 0x83c05541ef8046 0x154400581ed18b2) (w 0x2e8a0f6c483113a 0x17dc0418259102e 0xaac5d6817f17c2 0x14b40ee8533133a))) (q (q (w 0x7b40eb827f15d2 0x13c40f783091066 0x19d4506804f11d2 0x15c02d821f0442) (w 0x84c01180c9038a 0x2aa02bc483111a 0x2c2e98205040e 0x13c44a58483113a)) (q (w 0xd9410f885d09aa 0x120c446889d009e 0x2cfa027c03b00ae 0x24b414181f303aa) (w 0x25a440f82bb08ce 0x15c02781c50786 0xec241888d0046 0x208c46883a28077)))))) (q (q (q (q (q (w 0x8c446803b0fd6 0x2cd4631403b8906 0x62027c59f0bea 0x2d8c04182570376) (w 0x15e18a85791082 0x161a02dc39b1821 0x2ae18a808100f6 0x1dd2064c3070e39)) (q (w 0x6bc51e417f860e 0x5245dc802083af 0x5c4b041ed862a 0x7ec2028041027a) (w 0xec40d184290b72 0xd0c2ac41ef862a 0x259a0f8c4ab091e 0x11bc18041f392de))) (q (q (w 0x17c42a488a6840f 0x1e45b382e4843f 0x1284652859b0732 0x7cc5c0427f862a) (w 0xb419b826483e7 0x30b423240238046 0xe544ac8795060a 0xcdc013810b0226)) (q (w 0xb616086e6804f 0x9c4d08c630832 0x193a013c3050ec2 0x1dd2132c15d02be) (w 0x4cc287428382ba 0x31606580c50746 0x322065c1a10e39 0x1ac50140c98342)))) (q (q (q (w 0xa2e1c282108267 0x2f2c155c0f90851 0x20740fd42bb8e3a 0x32c1d480f90852) (w 0xf043d183070e3a 0x102e3ba83050ec2 0x102e20582830b55 0x1d8420580cb0575)) (q (w 0x15bc3d18307060a 0x1f02141c7750506 0x23c0ca42bb88f6 0x106463141b18362) (w 0x1196087803a8817 0x1d0c237c3151905 0x25c4578448f8e3a 0x4041fc44ab869e))) (q (q (w 0x13561e18bd48983 0x8da284c31510fd 0xc542c64237862a 0x618a80008a5b) (w 0x164a2a8c3150b21 0xc54227458d862a 0x164618a8604889f 0x213a2c9c3150c11)) (q (w 0xc5430545d3862a 0x161e18a85868be3 0xa822c5c3150b15 0xc5433242a1862a) (w 0x181618a8a668bef 0x1172304c3151455 0xc545a1445d862a 0x190e18a8b308c17))))) (q (q (q (q (w 0x2df2322c315168d 0xc545b34661862a 0x19d618a8bd88ccb 0x2e7a340c3151741) (w 0xc5433b468b862a 0x1a6618a89568cef 0x50213ec31504f9 0xc543ef4141862a)) (q (w 0x6618a80188d57 0x27220bc315082d 0xc540b3409d862a 0x1b6e18a8c0082cf) (w 0x103a084c3150211 0xc5462b440f862a 0x1c4618a8a288dd3 0x26a06ac31501a9))) (q (q (w 0xc545f8409b862a 0xb9618a82e48e8f 0xef22bdc3150af5 0x9744ae4315862a) (w 0x1b9c20c872d08f2 0x1ee43b082c1057a 0x19642af84b9060a 0x158462981890c8e)) (q (w 0xbec32f87011026 0x15142a9874305c6 0xef44ea882a877b 0xef648484210f9a) (w 0x318a132c2651045 0x1d8416086e7126e 0xa82132c265060a 0x1f3422188e3098a)))) (q (q (q (w 0x154c1de85c50696 0x11e460687c118c6 0x196c2d884950926 0x1d8423b8459109a) (w 0x1ebc0ba83050f72 0x196619080c904ca 0x187c1fb83071795 0x1ebc19e803b0942)) (q (w 0x19643ca832104ca 0x1c061fc83fb0752 0x1cfc532866507b5 0x298c1c183070e3a) (w 0x81c3e683510886 0x1ebc3a183bd0b8a 0x18fc3dc87950192 0x99423b884d0942))) (q (q (w 0x9c1828761044a 0xfe41d486590e02 0xc14631402787f6 0x1ebc01383ff077a) (w 0x3022013c0c904ca 0x9cc1fa84670642 0x196c37382b90832 0x11641608c630b2e)) (q (w 0x7407087b90b62 0x761828761004e 0x740ba83050815 0x761828761005a) (w 0xf6c37381070e39 0x9c07080c90582 0xc1400e87950ec2 0x9e282853a803b))))))) (q (q (q (q (q (q (w 0x1622016c40908d5 0xc14648405180a2 0xc4878393063e 0x81e1b483090012) (w 0x123a132c46f0d75 0x2418f43bd874a 0xfd62c480910006 0xef43d38ccb1461)) (q (w 0x2d8c2ce85fd118a 0x1624048808900de 0x1cf21dec20707ea 0xb82205ca9104b6) (w 0x9bc0ec823f02e2 0x102c25f873d13a6 0x99c6078377077a 0x10ec4008a01107a))) (q (q (w 0x22403782070006 0x10f41b4858900a6 0x99e3a6817186d2 0x3294425894314a9) (w 0xe34190875906ee 0x1624044806f04ce 0x5c4103803307ea 0x10f421d843f0752)) (q (w 0x253c19f426786d2 0x101c3fb8721071a 0x2240018267194a 0xcc1fa85890122) (w 0x10ec21f8171040e 0xae2028c05106d2 0x2d5c62d408984f2 0x29bc02881c900a2)))) (q (q (q (w 0x5c61df84388123 0x1c8a103c5870ba5 0x2b5436642678342 0xce619c8ae4867f) (w 0x88e278892f0445 0x163a145c28b0851 0xb1c5b282eb0596 0xef642e876c86d3)) (q (w 0x2421fac5870b1d 0x1f8a205caf506ce 0x2d44327443d8906 0x3f607e81d688d7) (w 0x21a2247caf90479 0x11c44cf40d581aa 0x162620088e48a77 0xec4036869b080a))) (q (q (w 0x18cc2cd83250d5e 0x1282036c4a10c7e 0x7ea32cc3251882 0x20a43684427884e) (w 0x2d942d681668d37 0x16320b3c461194a 0x10a42dc807f027a 0x1e4392840f01c6)) (q (w 0x194203fc4a10b36 0xfdc55740e38032 0x103e221863687ef 0x199413f840d0ba5) (w 0x9fe250859b00f2 0x1aa22d6c58b0c1d 0x10642e2460f8216 0x1b3620c8a408d53))))) (q (q (q (q (w 0x2262380c3631409 0xc2465347558832 0xff23aac08b0eaa 0x10640b443cd879a) (w 0x4c22ffcc9d0bfe 0x65c01285ff083e 0x107e0b48c9c8263 0x107a2ffc1ad0d85)) (q (w 0x52c09883fb0832 0x21cc0ca83090b4e 0x66c0cb81130eaa 0x452098c1970226) (w 0xc1c18481310832 0x114c5c3413185d2 0x2fe4003441f8262 0x42c1cd80cb04da))) (q (q (w 0x25b4219837d0486 0x107c054808d1816 0x65c5c3806b0162 0x4c456e8c2d006a) (w 0x1c1368c9e8867 0x155c0be80db047e 0x2c40468c0b0866 0x107c0cb806b0152)) (q (w 0x30b456e8035170e 0x4c4616423f8262 0x42c0cd8adc883f 0x66e0988197083e) (w 0x9b400380db0c1d 0x65c01a80b10332 0x4c456e8b8700d6 0x140c4af86a4800f)))) (q (q (q (w 0xdbc291837d0486 0x1f2463e803b093a 0x1c52486b30302 0xc4b687fd0236) (w 0x1064085823f000a 0x2c412d802b0052 0x65c01a80a9011a 0x66c56e8b8700d6)) (q (w 0x1e0988c2d0262 0xa61e0814f086d 0x1c014874118fd 0xa65c38453170e) (w 0xf040a7899b04cd 0xd8c63f402b970e 0xae01480070056 0x114c0bd82a31715))) (q (q (w 0x31fc06b83c117aa 0x30b4003819706c6 0xac0a98565170e 0xa60038b870052) (w 0x1caa015c1570add 0x236014802b000e 0x41c0ca80551409 0xa404682e9032e)) (q (w 0x6540438652811b 0x23417485a7020e 0xa40cb802b000e 0x5640a58652811b) (w 0x1c014802b011a 0x16745fb82568053 0xffc0ba408d96c6 0x4c608382e88237)))))) (q (q (q (q (q (w 0x1c0cb883b0329 0xf20a9c131011e 0xf605480ad0416 0x1cac056c14505a9) (w 0x1ac08b8007032e 0x1dac4e6876e82af 0x3045ea83a909b2 0x1cac0a280d71406)) (q (w 0x10fc1b8801f06ee 0xc2400382e902ae 0xa40a98131022e 0x31e2098c93300d6) (w 0x54e0cb872b015a 0xf0a0abc14714bd 0x1a0c06f8331024e 0x1c157873f0bfe))) (q (q (w 0x96c39e88c4824f 0x5140ca806f024e 0x55c1848181001e 0x6ac0838007032e) (w 0x65c0a28096824f 0x41c003800f000e 0x250c0b440978356 0xc2447383771142)) (q (w 0x7c64e80970012 0x6ac0838007024e 0x128430f83f6824f 0x2aca0b4c3cd0642) (w 0x13ec0b486a90586 0x24123830309ea 0x1bc1848181193a 0x1340bc817d054e)))) (q (q (q (w 0x49c0d58107032a 0x4c404b81470052 0x1541be8933032e 0x6ac0838195009a) (w 0x25c0a38029024e 0x13649981970262 0x25e12d85111189 0x17fc04b87c90725)) (q (w 0x2b41ba837b1002 0x55c1848181001e 0x6ac0838127009a 0x1c0cb89330262) (w 0xf0c1fc400f8052 0x1362ca85f08053 0x1a92014c1010051 0x554411400f801e))) (q (q (w 0x5f204bc00f170e 0x5446338061003e 0x1352056c00f032e 0x31fc2ae814d01ae) (w 0x2e1c616800f000e 0x31f40f2808c824f 0x65c02e886700de 0x23656e8b8700c2)) (q (w 0xe404680550151 0x2b417b82f30016 0x18404b8c2d032e 0xc140c0822115ba) (w 0x3c5c3812702a2 0xc7c00f837c811b 0x25c004800700ba 0x2e1c093806102a2))))) (q (q (q (q (w 0x2342818add001e 0x7c5d682fb05ee 0x24003805d063e 0x49c0308151012e) (w 0x2365c3800f15ba 0xe4046826d0161 0x2eb417b82f30016 0x65c02e831f003e)) (q (w 0x2404b8c2d000e 0x49c030800f02a2 0x5da02ecadd170e 0x2a046c0db05e6) (w 0x23410d805317da 0x49c0a88add00c2 0x65c0078c2d170e 0x2c17b806480a7))) (q (q (w 0x14c02e805517da 0x49c0a88061011a 0x2e1c616800f032e 0xa3c170405395ba) (w 0x86c032c30500bb 0xbdc1188c7f02a2 0x1c0cb81d900d2 0x2b745c38c2d001e)) (q (w 0x234032406980a6 0x2a1a032c197001e 0x137c207409784da 0x328c380882f1942) (w 0x186c04b80c9025a 0x54402981970832 0x30b4034800b0072 0xbec13382e315ba)))) (q (q (q (w 0x48a056cb87001e 0x4b4651882f09be 0x158430d40b18a6a 0x25c06480530162) (w 0x1a40058c2d0072 0x3c0cb8b8715ba 0x2b402982670a9e 0x14c03282e305f6)) (q (w 0x2e1c0a8808d0012 0x2fbc0cb800f185a 0x544046800b0072 0x2e1c616800f032e) (w 0x2ec2029c06915ba 0x534046800d0072 0x1c0cb805318fe 0x2b745c38c2d001e))) (q (q (w 0x2e1c56e806b00d2 0x292a003c00f060e 0xcf41fd400d8582 0x193c60a8b1d0832) (w 0x1c9c16086d50736 0x73c0e985ef0392 0xc24393800d03a2 0x20a45b883fa801f)) (q (w 0xb0460a86d50832 0x116432d800d0e4e 0x74c0e781d103ca 0x72400780df0c56) (w 0x16f2006c3090e4e 0xd3c14e400f89ea 0x8c1d487730942 0x44c19b83cd07fa))))))))) (q (q (q (q (q (q (q (q (w 0x249c3a240538ede 0x24243bd839b0eea 0x19600383fb07fe 0x9404581af17c5) (w 0x14c3b7801f00ca 0x4d40a588730ed6 0x22c0d78113032a 0x26044c7889080cb)) (q (w 0xf342438321004a 0x14c3b881e500ca 0x4d40a587530ed6 0x22c0898873032a) (w 0xc1c18481af001a 0x1ac1bb8178801b 0x98c0bf40258a22 0x30c548825b004a))) (q (q (w 0x6bc0028309114a 0x75c047806f028a 0xb8c59d4053821e 0x6bc003817f0fba) (w 0x296a032c0c3028a 0x27c0bc894f1762 0x30c03280250146 0x75c0a281af0612)) (q (w 0xc1c0068053021e 0x2f14151817680cb 0x902012c02500d6 0x31544768ad504da) (w 0x342034c0d701b2 0x5140d78069004a 0x30400f4025821e 0x344035817902ee)))) (q (q (q (w 0x2984160895a80d3 0x940bf806901ae 0xc1c184805300ca 0x23c0a281af0056) (w 0x36006810f03ae 0x21c00181af0079 0x3408b810700c2 0x98c00c8b628007)) (q (w 0x328c1838772801b 0x16e44d5866a804b 0xf608586968057 0x191404e834107c9) (w 0x174c301832e80a7 0x19609a878c80c3 0x12ba034c13f0c29 0x16e2045c5930cce))) (q (q (w 0x5c16b408d827a 0x1240574015802a 0x11e449e4097808e 0x28e2c98654813f) (w 0x2ecc15c827309b5 0x120c0f940ad83ca 0xe6405385588163 0x11842bd89ca814f)) (q (w 0x5c02085a48183 0x10a465286330682 0x1cdc25082110b72 0x163402940c38346) (w 0x32943bd84250e6e 0x16e41f380bd0082 0x128431983e5002e 0x180c17240538852))))) (q (q (q (q (w 0x18cc231834104d6 0x1c5a064c4a1194a 0x1c5438c87130d5e 0x161431385d281a3) (w 0x329431884490732 0xec43b740d988b2 0xa0c32740df8a36 0x2d043a780c0820f)) (q (w 0x3dc2c6410f880e 0x3240f7809d01e2 0x1eac61581ee8227 0x2cda08bc7190e76) (w 0x161c33141238b26 0x6f40dd8258824f 0x4c62518558825b 0x32143a980f903dd))) (q (q (w 0xcc1d884770d0e 0x1d743558764828b 0x5464818704828f 0xa1c07f814f1345) (w 0x13d440140ff878a 0x55e06c8756829f 0x2bba0b4c4ef12e9 0xbf417f8313025e)) (q (w 0x11b2097c16905c6 0xd3c14985090036 0x13f43b98a9d03ea 0x14445138a1109be) (w 0x10342f8417786fe 0x110c48480eb128a 0x96c12f81770ef6 0x4f43bc83990032)))) (q (q (q (w 0x166c1bf84d7102a 0x1674041812d0942 0x1dbc0c186a516c6 0x5de5e9877281d7) (w 0x29a20bcc2710b0d 0x1db20bfc2c70c16 0x65607080f90076 0x30620ccc1831941)) (q (w 0x11bc0b486bd1806 0x5a639486990dea 0x58a0cdc0eb0ed5 0xe54625806b014a) (w 0x2961988c491392 0x2943b68c6f0181 0x11bc37a86bd1832 0x23fc0c187290d32))) (q (q (w 0x2960b484890336 0x5120b1c9c90a29 0x3044244848b130a 0x29607580a502d2) (w 0x110c652811b0ed9 0x19343bc877b021e 0x296052819b0942 0xef2075cbc70719)) (q (w 0x12dc4c1410f80de 0x246449c8a9c8237 0x8bc1d484b082d3 0xfc455886f511ea) (w 0x25e4198811b02d2 0x60c185817507fe 0x5a208dc19b014a 0x300c49f88f3087e)))))) (q (q (q (q (q (w 0x1284237864d0d7a 0x46c3b687790e52 0x70c53f411b814a 0x6be0c1830a8357) (w 0x7464068c4b0e55 0x1af437486511681 0xcc40fb83ff03a2 0x66c3bd872902ea)) (q (w 0x2d02052c0a50236 0x167c323819b98de 0x6bc08d877b014a 0x60c60540a58ede) (w 0x2960d080a48237 0x305a0e8c35904e1 0x19942c741d7814a 0x7de0c3800c83eb))) (q (q (w 0x43a105c4d707b6 0xdfc245842903de 0x43e39481f70e52 0x1dc42e81130ed9) (w 0x166c087818b00de 0x1ca41bf848b0942 0xffc0ba8c6e821f 0x43e087877483ef)) (q (w 0x1dba108c46f0d79 0x6840eb80a5021e 0x5c2018060821f 0x7ec0d1818d0686) (w 0xec45b1880b153e 0xb9430a8178802f 0x1f403b83a10882 0x1ca40fb800d194a)))) (q (q (q (w 0x1332030c4c306fe 0x165428381db0456 0x17c43048b350b86 0x17f4349866d0ba6) (w 0xb1c16583a10882 0x2d8c2cf84771212 0x1de40fb8773194a 0x1dd4030848b0e52)) (q (w 0x1dbc0eb810f014a 0x18a450b40618342 0x2f84226869e814b 0x18da087c77b0dea) (w 0xb1c53484e90c16 0x97c12e8a270ef6 0xe64611801904b6 0x60c394876b0ef2))) (q (q (w 0x5e65b185050986 0x6361ff885318dd 0x620d1c179182d 0x2d8c652839902fe) (w 0x68c106806082ff 0x102a0d1c76b180e 0x27540b041d788a6 0x283c3b6840703ae)) (q (w 0x1de41b380510306 0x102a0b0c1a300c2 0x10fc20541a388a2 0x5860d081608437) (w 0x1843bc8451021d 0x8c64798778845f 0x8be0308453045d 0x1843bc88cf021d))))) (q (q (q (q (w 0x26fc5c6872a821f 0xffc0c686bd05c6 0x4d4652839d0d3e 0x222a11fc77909ae) (w 0x1cac1d4803f0286 0xffc0c687db137e 0x182c2d4866711c2 0x122c086823f0c8a)) (q (w 0x135c29a81650842 0x1164344859f0d26 0x4c4494403f8ef2 0xe645c7803f18de) (w 0x1dec29a859f0d26 0x233c282876b0ef2 0x584117810f0912 0x68460b811500c2))) (q (q (w 0x17c420686da807f 0x3dc214410d8732 0x29a426786610a12 0x17240f4410f8466) (w 0x6403e86610c86 0xb2c163810f16ca 0x122c2b28a6f069a 0x43e05982af0b3a)) (q (w 0x156416583490115 0x43c3bd85350892 0x3294300843f0eda 0x1ca43b981f70e56) (w 0x2d8c28280510916 0x1224495859f0d26 0x29fc30081c28117 0x22a098c92b00a2)))) (q (q (q (w 0xfc3bc84770cda 0x56a045c06102c2 0x22c08a4143968a 0x56e03788fc8117) (w 0x24ac0838729001a 0x22c01f806100a2 0x5b201fc1610912 0xe542278321075a)) (q (w 0x191c47984070742 0x22e25086330b3e 0xfe0d0803f0229 0x114404189350869) (w 0x3134341418d877e 0x4c602883bf0262 0x16e421f813502e1 0xffc34180e1194a))) (q (q (w 0x26a20fbc175077e 0x1bd43bd8be1089a 0xe642258206845f 0x329409b813901ee) (w 0x1db463784d707b6 0x18437a822f031a 0x1dac3948779007e 0x255441a8822831b)) (q (w 0x2aa211fc421077e 0x5a425b85131646 0x5fa0b4c4551272 0x1dec26b828b030e) (w 0x8fc3b68c6f02d2 0x1de4030803f031a 0x1dac603876b0e52 0x71c0e483a282d3))))))) (q (q (q (q (q (q (w 0x6bc0d0816882ff 0x11bc5a886bc82d3 0x1ca4028810f0e56 0x2a8c108410f96c6) (w 0xb343c386d90e56 0x19b421f810f045e 0x101c0288477194a 0x1dcc39481310eda)) (q (w 0x19603285b8821f 0x5a40308161021d 0x1d0a087c03f0ef2 0x31fa098c1bb18ea) (w 0x30b45c3809301fe 0x14401f8183021e 0x305201fc06102d2 0x16042bf84fd0a92))) (q (q (w 0xfe01f81ae80c3 0x19ea07fc40700c9 0x294214410f96a2 0x442c38672814b) (w 0x1e40d484ab04e2 0x1dcc3a98c3b069e 0x1dbc394876b0ef2 0x11dc33684a10b36)) (q (w 0x159401f848703e6 0x121c46441618a0a 0x233c0b04169807e 0x22ec25f41618132) (w 0x11bc35e880d122e 0x1dcc3bc87290352 0x30ec23b866d022a 0x5860b48161007e)))) (q (q (q (w 0x1de43ba80270229 0x19da013c161007e 0x110c484840d0822 0x4520b0c59f0d3a) (w 0x14d40b0876f0636 0xfc3bc84c30ef6 0x5a60bc8505004e 0x1a7420684110211)) (q (w 0x14d42cf86a30cfa 0x1de43ba877b0ee2 0x9c01f81098e52 0x26c1d3416982d2) (w 0x1774303810d06d2 0x9ea04dc5df0bc6 0x147405f809b0586 0x196c34482c703e2))) (q (q (w 0x1164282864d0d26 0x14d425085fb0b3e 0x1dec3b88c3b0212 0x9c01f87290ef2) (w 0x8d4275402782d2 0xb1c165830d1586 0x42601f87448137 0x4540b4c4130351)) (q (w 0xffc637839b0ed6 0x1dec08487750d56 0xfc01387710ef2 0x5e61ca87988213) (w 0x63632c81870629 0x27e0f9809f104d 0xefc06280dd0e55 0x20e40e340c580a2))))) (q (q (q (q (w 0x86c47940dd88ce 0x434008858c838f 0x4fc09e86470352 0x846394876f0b3e) (w 0x1dbc0b483ff1211 0x135c10881698ed6 0x5a401f81090ef2 0x4543bc8109007e)) (q (w 0x8461758b6482d3 0x167c323819b0edd 0xaa0b4c10902d2 0x66e221890907fe) (w 0xc8c3058a690031 0x10e410dc3a902da 0x8c43c6843f030e 0x2d8c3b8872918de))) (q (q (w 0xb1c25086330c8e 0x1db409a87790b3e 0x10fc1768c30845f 0x3dc21d85870d16) (w 0xc541a68049016a 0x1a742fa8421031a 0x8ba0c6c1350b3e 0x5a408481351046)) (q (w 0x308a117c03f004e 0x3160378823018a 0x19842c38a6906d1 0x3c4118c2c700ee) (w 0x62c00980c50eda 0x12842cd822f0b72 0x60c0b480270212 0x45401f87790e52)))) (q (q (q (w 0x8409a8858804f 0x9e0d08026807f 0x21b413740c5967a 0x12240c8891f11da) (w 0x902062c027018a 0x12d448f8c03138a 0x1bec5f0842e8213 0x1dec2ed876e82d3)) (q (w 0x158c1ff8b5b0a66 0x42425a894309be 0x1462062c027018a 0x151c2af410993a6) (w 0x34c4b581688323 0x2bcc4a781b70322 0x12d41ec88ed04b6 0x28d2069c10907fe))) (q (q (w 0x2d6c0178a830a4a 0x64412080a1040a 0x23b408480d30832 0x9c25a8183123e) (w 0x21dc120402f818a 0x9c062891f1806 0x4b400c402f805e 0xbc60b40a18b3a)) (q (w 0x161c1948734805f 0x19b403c84ab0ce6 0x11dc138859b0c3e 0x30ec3b984a1069e) (w 0x7cc39487710ed6 0x1e624385050aca 0x1db41c18a191229 0x1284319879d0852)))))) (q (q (q (q (q (w 0x2452062c90907fe 0x3dc03640d3878e 0xffc06280d30eda 0x1dc43bd876b1212) (w 0x1dca036c0790e52 0x11641a7865b013e 0x1dac61183250cb2 0x149c3b681830ee2)) (q (w 0x137c591851080f3 0xffc15086bd0e3e 0x24241ce869d0732 0x1dec3b584430b3e) (w 0xbc03680790aa6 0x13c4288406d804e 0x27e088850e80f3 0x1b660b806d0edd))) (q (q (w 0x316354819b0f35 0x282088c0f914c1 0x308c0138b63179a 0x10ea0b4cc170306) (w 0x278c4a141b79362 0x132c14c867883e7 0xea41a6851b0a42 0x30ec22884390876)) (q (w 0x1ca42828a270ee6 0x9742b284590d12 0x6409a825b04be 0x1ca40c18c2309ae) (w 0x121c4c6420596c6 0x14e41948710845f 0xd3428d85210e6a 0x25c21c843b0752)))) (q (q (q (w 0x1cf411787731876 0x6409a80b504b6 0x60c61184d707b6 0x187c5b18729055e) (w 0x1dec22c86890942 0x11dc33682050ee2 0x1dac60b816900da 0x6241ff8914840b)) (q (w 0x1eec1b98a46847f 0x8fc21f890101ba 0x4d40c585af0c8e 0x1e424287c31046) (w 0x1dd41ce86bd1646 0xefc04f85e70736 0x10ec228877a813f 0x135c1a68135031a))) (q (q (w 0x1dc404f876d0cb2 0x5a401380830e52 0x6bc3b5806d040a 0x27e1df81f280db) (w 0xfa0b4c1c90355 0x106436c403f8fde 0x3e4074876d02ea 0xcc41ca806f0852)) (q (w 0x71c203803e8357 0x42c0b4403f86ce 0x311c1c641018202 0x5a619889f08217) (w 0xfaa0d7ca0f0d81 0xf4c1dc41f391e2 0x1efa102c5210a3a 0xae211fc7ab0336))))) (q (q (q (q (w 0x1b72121c3db1636 0x2022062c78f018a 0xc845ba424780de 0x3bc2d6832c84d7) (w 0x352137c0f901ea 0x9d42844287851a 0xae403e828b84f2 0xa3e22c85970852)) (q (w 0x142213ec29504f9 0x9e413a82870656 0x269415c89810952 0x1d4c3b8872903ca) (w 0x116432d85970ee6 0x1f413e82b884eb 0x310a13ec04103ca 0x11e02382290aa2))) (q (q (w 0x3d40c385d70e7e 0x9f40a4428781de 0x9f640585ed0042 0x1dc43b7879d0ed5) (w 0x2142c585a2853b 0xa9e29a8160810b 0x2422166c3b111c5 0x42442542d5880e)) (q (w 0x1622172cca507fe 0x242447180fb01e6 0x1dac3bd829d0732 0xec464284a10c66) (w 0x1302174c4590d12 0x242406c42fd8782 0xbfe228809081b3 0xc0e3d28b7f1249)))) (q (q (q (w 0x14841d48b0d015d 0x320218ac4590d12 0x1c594431b8392 0x39e1d880e6863f) (w 0xca191c33b0931 0xcb61ff840902ea 0xcde2b089ad1229 0x7e00786c9003d)) (q (w 0xc2a19dc457001d 0xb8c22f433d855e 0xcda1a0c5450fba 0x2ecc3b543378832) (w 0x2bd44d880908693 0x202460b409186ce 0x1dd4131873f00de 0xd8e11183598ee2))) (q (q (w 0x1dba1b4c2c10dd9 0xe4a166c77b059a 0xb340d6834d1102 0xdbe0c1831f06fe) (w 0x8bc1ac43758d4a 0xcc1ff80d2845f 0x1dbc3bd82e91212 0x8e41b1822f055e)) (q (w 0x267a069c359090e 0xd4407d80f30282 0x1dec166829d0886 0x8bc394876b0ede) (w 0x128431981a70342 0x121c11c80d3063e 0xc4a069c35906c6 0x1af412d800317c2)))))))) (q (q (q (q (q (q (w 0x17d43b5839d00f2 0xabc00f830b0b3e 0x2641b180d306b2 0xd2c20080a2803f) (w 0x2ecc57380d908fe 0x1dc43b5877b064a 0xd8c26184590cb6 0xabc00f803301a6)) (q (w 0xb8c4428b64803f 0xd6400f84ef0f9e 0x1dc200fc0d30132 0x2c8c28940a38692) (w 0x11e435e84a31296 0x1dac05181ad15ce 0x116432d83590ee2 0x34c00f831f0132))) (q (q (w 0x11940f5401f86c6 0x28e24180230076 0x34e2fa86810625 0x106441484970c41) (w 0x7c0d5802e83d7 0x115c538402f8132 0x16044c484d88357 0x8be27a845106c2)) (q (w 0xcf211cc4b91251 0x13d445e422f845e 0x8ec1b8823c853b 0xa740eac1d903aa) (w 0x10fc0b98a4083b3 0xb040f586d882e7 0x22e20f5c099003e 0x27d42fd417382e6)))) (q (q (q (w 0x2be425c876f0762 0xcc23c84f502e6 0x76404c801f03d6 0x3220b9c2af045e) (w 0xe6c15e8595013a 0x1ca43ba876f057e 0xabc019801f0916 0x7640f58173044e)) (q (w 0x7c04c89b3045e 0x6ae2a581aa82e7 0x37e22c868901bd 0x28e457c84f7157d) (w 0x24cc0d580df0a66 0x2640ec8479045e 0x37e0b9831f003e 0x305c02883671975))) (q (q (w 0x225c4fb8c1682e7 0x26459e801f02e6 0xbc0a24173803e 0x122c157876f0e1e) (w 0x1caa017c37f003e 0x20fc35e888101fa 0x2f841d286d906d6 0x7c3ba87dd0582)) (q (w 0xbc0c1837f01be 0x305c017c0df06ea 0x10644e0414582e6 0x6ae1ff89c082e7) (w 0x26400f8b3d0289 0xa7c2b48208828b 0x167434485cb15da 0x2d8c22c858f0cfa))))) (q (q (q (q (w 0x1f7415e82bf0b3e 0x1ca43ba877b04c6 0x154c00f848b0986 0x282c23c80df0132) (w 0x247c0a28227005e 0x305c0a2801f0132 0x51400f8099123e 0x684440889a81bf)) (q (w 0x37e06f837f035a 0x305a0ecc4df15d9 0x7c04c891f01be 0x247c01740df828a) (w 0x37c0a2801f0132 0x2640a2891f182e 0x25142f8402f803e 0x1f742008405057e))) (q (q (w 0x1dec18b803300a6 0x2440ca87290eea 0x26401788570906 0x25ca029c2af003e) (w 0x14c14240df86ba 0x1b400f802f0986 0x7c01784c3050a 0x10042fb8aec80a7)) (q (w 0xbac15f83a10cfa 0x1f742cf890905ce 0x1dd43bd876f04c6 0x215c2a9848b0e52) (w 0xabc00f8099005e 0x120c04880a30066 0x14c01782af003e 0x246354053982e)))) (q (q (q (w 0x28e1e4843c8013 0x2624180910012 0x5161b68159036d 0x120c0a283611121) (w 0x28c0028322828b 0x51418540058906 0x14c0038009000a 0x1601782af003e)) (q (w 0x120c002805f1701 0x1600f8099005e 0x1ee2004c41905f9 0x9e44d7401f8576) (w 0x54017c5090b7e 0xaf44858c750456 0x79425284a9166a 0x30ec4d287730eea))) (q (q (w 0x17d415787290ee2 0x196c5b1859d0b3e 0x159400284590d12 0x148414c85fa80a7) (w 0x3cc63a83e30a12 0x79444a84a901f6 0x26943b9877504ea 0x167415787711876)) (q (w 0x1164344865b16c6 0x14e029831f000a 0xe1c037838f0ed5 0x23ac4858321069a) (w 0x1dd43bd81e5112a 0x16743b88c3b0ee6 0x19b422c865b16c6 0x14e029800508ee)))))) (q (q (q (q (q (w 0x165202fc1bd0261 0x2745208921111e 0x20443b780c907fe 0x305c1bf8b4d0066) (w 0x28e08a87290916 0x32627082eb15d9 0xb0c15e80a30ef6 0x1dd413182bf0fba)) (q (w 0x122415787290ee6 0x167c33e80530916 0x35c1e540a3800a 0x45622a8c7b02f6) (w 0x54c54e808717d9 0x115c0358bfb17d2 0x1a9463c81031266 0xd3c3b54087832e))) (q (q (w 0x52c3b789e716a2 0x21c3b981351076 0x1a9449981ad0d7a 0x1418f84a10c7e) (w 0x70a043c0a300a6 0xdbc24d80fd00a2 0x305c35e808f107e 0x1a9463c8933035a)) (q (w 0x128c05180530912 0x1dec27082630a16 0x167c33e8773010e 0x2e52029c775000a) (w 0xabc3d283030546 0xf5429f408780a6 0x262051c7e5194a 0x3f63ba80530682)))) (q (q (q (w 0x2e5a081c0ef0c85 0x1f742cf82bd05d6 0x3292098c2c304c6 0xafc34e87470542) (w 0xb0c3ee859f0742 0x3f43bd814589c2 0x143b9872900a6 0xc3c12240538eea)) (q (w 0x21c3bd80fd88e6 0x1dcc3ba84850132 0x2122043c053000a 0x54e2a28a391832) (w 0x20ec1f280e10361 0x11d440d883f0642 0x12843198087182e 0x31e449981ad0d7a))) (q (q (w 0x14e029831f0d4a 0xda4043c41902e9 0x300c49c8aee82b3 0x2644259417b88ae) (w 0x85412e880e832b 0x141461d86388363 0x1ca42a9856500a6 0x6c422c86890cb6)) (q (w 0x1dc404c8b630b3a 0x2daa0e1c0050ee6 0x1e94181856113b6 0xabc24281c30a8a) (w 0x1f520f5c099000a 0x7ac25a8c890912 0x2640298005055e 0x1415781b483d7))))) (q (q (q (w 0x18e2104c0530132 0x1144396422f8362 0x70c3d2830316d6 0x26400282af090a) (w 0x8240e1c1eb000e 0x2640e184b50faa 0xafc5cd41c380a6 0x7940d882bd03d7)) (q (w 0x1ca43b98c3b0ee2 0x2d8c2ce80530a0a 0x154c00284590cb6 0x2b5454e42098132) (w 0x1b6420c871f0477 0x3e40748bb50066 0x9c374827d0d7a 0x2d8c1048053055e))) (q (q (w 0x2a0211ec7710e52 0x1dba122c511011e 0xcc29980cd08b6 0x1b6c1ff809d0ac2) (w 0x98435e82450ed6 0x12141578b6504b6 0xaf415f85950c8e 0x1dcc5b1859d0362)) (w 0x824394877b0ee2 0x8f4387809900a6 0x33600281c30b3e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,118208171581585),(2,15772106807),(3,1761313),(4,1121516718168154259),(5,98967590600843),(6,508925451738275854),(7,1139547610694778994),(10,517972787932028935),(11,299616249887921613548036505622),(12,15975096559308430893070),(14,1080982120619196528),(15,8855491124144945102947),(16,1288047087694594070),(17,1058472920454586482),(18,15704342561),(19,16644522015),(20,972895727280873586),(21,65289926773522866186215450),(22,463918595676823577),(23,33798608172834084827045338062267101984775932755974),(24,136903090692231),(25,14362787926),(27,14832754886),(29,1058472920454709362),(30,968389382498361479),(31,581898014790249660051473293334),(35,32038342194380374152462342),(38,3099377292146630787106),(39,1117024661197520928),(40,14698537099),(41,16107651127),(43,43433930784799),(44,986406528108871734),(45,136353267761265),(46,465521978768795551508016021619),(47,20268843043),(48,626472622171540064920122228850),(49,13892722827),(50,8080070268882895757334),(51,1085488470032752779),(52,262470794490301177482996604955),(54,113262180171807),(57,119309226369078),(60,16175161520),(63,55009482455701102111481881),(66,193128923104871765245213884422),(67,1121523315238363289),(68,11437499269896189689875),(69,34396654800144120740663952096905920540),(70,409845160357314579),(72,129207784661199),(73,113811735502881),(74,1139547611097399503),(75,58830448975883),(76,16644522039),(77,911161350079068966706804662306),(78,27381145687),(79,9187564043225844605042),(80,1950085029078229006),(81,7545365893840223697830371217801248),(82,571990866776021933899389329430),(83,62476170260689030679289814082226888738),(85,1751943688038268943),(86,886458763679773548575596142614),(87,58830449360938),(88,1139543212648358002),(96,34759975017706602157572127),(97,65890700316498841330507798),(98,41376643466475583386916034032106160152),(100,61147023404446352143336129903712403490),(101,131951999451169),(102,1035930172903579680),(103,950359589014364275),(104,569518312424578215683681878046),(105,124522458797603350410182688),(106,307043890308155370334700486690),(108,37783138116970568753922080),(110,68312426362022757487657074),(111,9187537018878495621234),(113,13023617507514902634510),(115,9186996512698122256406),(117,103370795438887662946811991),(118,963870386419859479),(126,68727060914209),(127,8080218887670598983702),(128,8523364149783419871370),(129,411071235719622812320800716229025445634054),(130,1121528812796190873),(131,1080984316354281584),(132,1121528813870317682),(133,132505044304048),(134,15054128499943426088992),(135,74961924144194459591065720),(136,8855364996965219950615),(137,2332729671694228797331117286088714),(138,5131991912145547659635698408038515),(139,4665494005708967104870681561120800),(141,113254932422687),(142,1135043459901522009),(145,526967340722913319),(147,1625818158386462726),(148,139104395567159),(149,309521281802300121991591772192),(150,20267163662),(151,6490997545790706143305672766193696),(152,37783101313562658608529440),(153,6936682921528952782993),(160,10276976397484404739489798),(161,4192877687674215226488315869319515269430444086),(162,37783138229571552943554592),(163,5030607089134385638533765167235104),(164,1288047087694561294),(167,1139547610694770802),(168,5801383212056397883288890477117471),(169,1139547610425827442),(171,34231312599528915859304573726594875424),(172,76171514154720070678315063),(173,14698536975),(176,37783396497502135961477152),(177,76473450479741743759220851),(179,27807507613565297761689626),(180,129208120172751),(181,139104395690141),(182,1540279456911474758),(183,50033080918045),(184,990912328974418034),(185,1121528813870309529),(186,127008090284239),(187,104580717310630175957442586),(188,1117001568769474638),(189,5132063720829661968123923432145010),(191,8080642258478279213170),(192,12214255649),(196,193520221224992),(197,1288047087694594062),(198,36390151968093990486555762949703852059),(199,1558296054712582170),(200,136904768397426),(201,9298140897929844932640),(202,297139463225581018835113541666),(204,119852807495711),(205,7932662951678455308314),(206,522480784801194034),(207,157232243326993),(209,139103993290959),(210,104575441104955036557066263),(212,126456119214201),(213,136905372786777),(215,9187564045425673199823),(216,1360145918250639405),(218,9187564044875917082739),(219,1058470171944501402),(220,856725236946700783730016108570),(224,199018785882147),(225,16980066359),(226,94018043199622),(227,106394143082204136831901728),(228,124804368777350),(229,111234457600773039487164461),(230,1819482839713120290),(231,92918531571846),(232,817072465820229488886891569162),(233,99515601338502),(234,139103993348269),(235,129207314800797),(236,7464513553994379998258176773685282),(237,194621209362531),(244,10847144912192706764806),(245,59485386977857125768486062913185169442),(246,122414291183437625738649622),(247,2332729671694228797331117286088726),(248,113652235457531251960594505),(249,8892389116998483361907),(250,136189121980540461583488442378),(251,69823546725036846611693599),(253,47834259308566),(254,891425031574052344718489616454),(255,157783609909262),(258,916177787546131378791088799762),(259,3099377282249281060870),(261,508950190884126751),(262,1085496718316494962),(264,68722698330144),(268,1342130966025822218),(269,39555701774915597918469098489818456341225341706254),(271,9150643533480057020530),(273,132506923425978),(274,136355549659318),(279,4126125196258468221875584620486876022484426786),(280,309521581081911140501279596550),(281,558506280667717666),(283,1020100375767538236667090690077),(284,9187519004480456212649),(285,1085469776858644625),(286,1035930172567846943),(287,623991301078208245861194129434),(288,9187564043223227007144),(289,6288116491816483679071803713773590),(291,15772278799),(292,1040445325591035990),(306,6715263390865714053151),(307,138549069316129),(308,10551929453568162258958),(309,13208954233699454214182),(311,193140409412957761349448032266),(312,409868250168680467),(315,463918595676839958),(317,1378131176279400466),(318,130870426294833414276374550),(319,2454396891007943576759862772883479),(320,1121520564580032626),(321,131956093378672),(323,32040334496783530580992023),(324,102816350888050),(325,34760565164878382554742790),(326,4612203994514123972650),(327,2332742040212665789989130447609878),(328,1342132619454013450),(335,11143175551486863441958),(336,940872213216484013512659247176),(338,8892109852585470599310),(339,37783396492998536334106656),(340,1044921980941951006),(341,391843406298734606),(345,20535730199),(359,109407246106646),(362,563016479982411808),(363,517972787932479526),(370,596756922297662218694423920672),(376,16980517040),(380,9335174024610526486642),(383,9335110967619881615494),(384,1558296054712647754),(394,66194370739048437453832234),(395,8671010164368804855922),(396,28110587789834230777856006),(397,9150666051473898553478),(398,139104932561010),(399,704545),(403,103375480398456633684475911),(406,1040445325590601753),(407,12027736546106405347334),(410,8671010166567827783815),(411,916150893189923075177722044466),(412,517972787999858726),(413,1139547610694262898),(415,1135039608859361296),(416,1139547602573729824),(427,1486237360290619402),(452,3948067150369521065998),(453,1058470171944542378),(456,113813011087375),(463,9335174026812032729202),(465,1017933926738837618),(469,6936809416135599313488317245374470),(471,113808983547975),(477,4612194984015327363104),(479,120410953375858),(481,118211661160562),(482,120410684416114),(488,1117025214175764622),(491,68725382709277),(493,43432857034774),(499,1540279456911474710),(500,1540278906820018198),(503,132506722099342),(506,15717659148631343712256006),(522,62565896143685233074757654),(523,4427619445341766090776),(525,1085495064149491727),(526,747746613329252432615513079842),(529,391858252256043039),(531,3357699275819103510550),(532,17594266599438),(533,1771058585456223633422),(534,68722698223645),(535,414379548256632864),(547,10551947455322220773387),(556,420),(558,3800263490556664102922),(563,124258908258418),(564,4243233078744013463607),(565,72544072504965201241653360),(567,18693845409809),(571,416),(574,194620672491619),(575,194621209395299),(576,10551929453568162258970),(577,129208120270962),(578,15705358563),(579,15436898419),(580,15705333875),(583,1058456975187476648),(588,1040455772025569414),(592,428),(611,792721505884709006),(617,8892389103251701981326),(619,43432857034778),(628,33853944816827836330737698),(630,108206498447123605403295782),(636,129206173786285),(639,1139547609016713330),(644,3947837442596651810822),(651,986406525491798130),(655,63779392602162),(657,134705409843314),(660,124808731189362),(661,1139531115805499549),(662,1787947744971800582),(663,134154512908402),(664,30238918754318),(669,4243161013453393764378),(672,1062978720179241074),(673,921139219441970303187357696050),(674,139104933027954),(678,1139547057784520819),(679,138554908246131),(680,1823976541990764550),(686,842271545871089778),(691,224853617942562),(698,9335156003616356540603),(699,9335151504415446753448),(700,424),(702,69520835506141546326319119),(705,5792966772361025167496),(707,1751918947952836614),(710,1841990940500246534),(711,1747425245675192354),(712,26642907208),(713,27179778120),(714,1842000837849972770),(715,3449143),(716,3481969),(717,3514655),(718,3547439),(719,413),(720,1135043460707532914),(725,14698561690),(726,1472695771055865862),(727,3383583),(728,1080990366620844071),(731,136905573982361),(732,17594266632214),(733,8782565635006296249892509514383366),(736,136355548889143),(737,3187043),(738,139104932790386),(739,3186983),(741,3186987),(744,3350827),(747,56628540162062),(750,3186995),(757,1292563332980850710),(758,3547447),(760,27381104712),(761,37783396492987540009615392),(764,270242368471695374),(766,3547457),(770,14942272545964605792262),(773,222659493994568),(774,3318087),(776,3318099),(782,3481935),(783,3514703),(786,711649014735487006),(789,1035908187906162790),(790,34457706651298199509360650),(791,9298212975317508284491),(792,3449175),(793,3514711),(796,503677388511116232134092336718140540289058),(797,264946977058585738679398121486),(798,532359555005559852862892752910),(799,3514715),(800,3948013102772724670478),(801,6125438744705404007011741067264006),(806,3514721),(807,1080944184179867760),(813,3449191),(814,3481959),(815,9335133469124001595504),(816,1823976542863245327),(818,14351814606019314769930),(822,3416427),(823,846816880043695580120248672326),(826,224306613780509),(829,1116972981198831736),(833,1040449725517127830),(835,3416435),(836,3449203),(837,27202085446041802861789190),(840,12765664863547799822362),(842,3449209),(845,9187523502029010092056),(847,563016481593065532),(848,68727262249052),(850,12483543073),(851,16174678121),(852,1139547609352052850),(853,37481165033591828967522336),(854,3221569574),(856,1053925882802675799),(858,1135020366264770638),(860,136350045495326),(864,1121528814138736847),(867,1080950781652107279),(870,1139547609352282265),(871,1135024764043100249),(877,15054128499941211496480),(879,1058466873409495197),(884,1950077332496834577),(885,16644243511),(888,76473745587108476802629746),(892,139104396075177),(893,138553096110173),(895,1053929184693141537),(897,1139547611097423986),(901,14832754830),(904,16322417255883433553510406),(911,136903694655602),(915,819735405792378934),(917,102264380407942),(918,9335174021863693795442),(920,100066162319390),(921,986399381619105906),(922,1504245711217672223),(924,981864992377716826),(927,56628540211214),(930,139104865886438),(931,4612104892779245928482),(932,1135043460169924701),(934,126458535788751),(936,1135006073687965820),(940,26297162157928485549760526),(960,32987429388305),(962,113261912719438),(966,8080367507011749019670),(974,103367400792108542871592982),(975,559615093345517799776568885302),(978,1139547610090455154),(979,96723363809133163582980128),(980,138554572242993),(984,8671014676764995207282),(999,1139547610761625714),(1000,9335169523759611019379),(1003,136353267253361),(1004,50033617788953),(1006,7583793184),(1008,2332739575516922154294699868045344),(1010,563013732679901276),(1011,2941215),(1012,118761685901447),(1014,1549697656571709014030),(1016,13893189647),(1018,1585335794216992797),(1019,131951999713310),(1021,86871821565985),(1023,131955220398129),(1024,127008023109834),(1026,13892804747),(1027,120960977592459),(1028,15772278926),(1029,3547423),(1030,118211392708743),(1031,1360143716006101034),(1032,1139531116610969715),(1036,13892698183),(1040,68725382578205),(1041,120410952908914),(1042,8043712770668483002454),(1044,136904768675993),(1045,1139547609687883890),(1047,129758144053387),(1049,1058472916629209118),(1051,1032479775976032704315389599826),(1054,139102919450778),(1056,3481903),(1057,1346604878839218210),(1058,1292581477405999126),(1061,1117010367546597430),(1062,3416445),(1064,1288072926284996630),(1065,986407080079843475),(1066,9187564044872695849074),(1067,9335174026812368273522),(1069,3416411),(1070,127008023109774),(1072,76171182054748609246560286),(1073,8633787858466026315806),(1074,8670960626972531286130),(1076,517973337956999210),(1079,132506923385005),(1080,16174678125),(1082,1035947773277192231),(1085,986407080079573106),(1086,29922832695026112912244742),(1089,9298275992726473170974),(1091,136355146186807),(1092,1630414672786972770),(1094,15772434602),(1098,1612345298024710199),(1101,129207314800782),(1103,990912327095312498),(1105,1139543212648317098),(1107,1099007517198532722),(1108,120960977428619),(1109,1139547611097399374),(1110,1139547609284935794),(1111,1017933924591100018),(1112,139102919475402),(1113,986406529451647123),(1114,990912328639144083),(1115,3481963),(1119,16175136817),(1120,481935743771099215),(1121,1058466323049865370),(1125,16174096433),(1126,120410416398478),(1129,968389382498762887),(1130,233649442471950),(1131,139103993290906),(1132,129207314800838),(1133,819734300642762767),(1134,139104395567261),(1135,74962293205176722878677106),(1137,68725584314442),(1141,13356005721448725102666),(1142,136905372786864),(1144,16175136989),(1145,1585333595462623264),(1147,139103993290939),(1149,139103993348303),(1150,14698537102),(1154,9187537010630480781426),(1155,1771076599854733115406),(1156,68725584363552),(1158,75264524642054433703165984),(1160,136351656951838),(1161,13893189767),(1163,126458200187082),(1165,131951999180830),(1166,13208413754460270772294),(1167,136905372786861),(1168,136904701575337),(1169,136905372336297),(1170,1139547610090717298),(1171,1139547611097432178),(1174,1058473471284396146),(1176,129208053055695),(1177,12483526689),(1179,9187464955233519591538),(1181,986403780672577675),(1185,136905372827879),(1186,1842040971165237282),(1187,13892698187),(1188,1630427866926506058),(1192,139102986526908),(1193,1139543212379832464),(1202,12618090908207934595091),(1204,1017931725836279922),(1209,9187537018878160076914),(1212,1040453024588947570),(1213,9335137995815252361330),(1214,14905532195049333653538),(1215,1117012560395837527),(1219,2213825479221526577166),(1221,990912328638914717),(1222,132506923581659),(1226,108203325485551235583762470),(1227,1058466873409495179),(1228,1139540462862295195),(1231,517964540790104090),(1232,1040450275608019079),(1236,563016480049299488),(1241,1139547611097555175),(1244,16175161576),(1245,139104395952301),(1246,132506923581647),(1248,136905372786904),(1251,1139547609687875765),(1255,1612416766616059942),(1257,136905372663977),(1259,97318256050320),(1260,129758144053347),(1261,14832836640),(1263,15772434653),(1267,12765664862997775466522),(1271,1598806457971965986),(1272,15772278982),(1273,9335137963375833579550),(1275,127008291610831),(1277,113260302041103),(1278,132506990256273),(1279,132506923147409),(1282,120410080518298),(1283,13651153627726985224245),(1284,9150638968851158327395),(1287,1058472920723677391),(1289,1612416773058781282),(1291,13893156879),(1294,16175136971),(1295,1121528813870309583),(1298,113812742193227),(1302,544759813907237043329574289551),(1307,100067437764751),(1308,136905574113449),(1309,12618090910408166268950),(1314,1139547611097432281),(1318,1747464832657760300),(1319,1751958532116537354),(1320,32038452879353364712013834),(1321,6973711533054328791094),(1324,100065222451254),(1325,16644489368),(1328,131955221250102),(1329,208915598639157),(1330,213308745850914),(1332,222104838873122),(1333,819754099772031030),(1334,113812741644303),(1337,9150287688078612226075),(1339,8117409665079062012051),(1340,7637771781922016583734),(1342,10551947455322220896270),(1343,1040455773166624934),(1345,9187564043226314358990),(1346,12617969311018801094687),(1349,139102919475354),(1351,113260301787166),(1352,1035930181090803726),(1353,1085496717980688557),(1354,131955221053470),(1355,202317723697256),(1360,810742502202261534),(1371,8855491084563197567006),(1372,846820507706706249576388157522),(1373,8634112154473641828406),(1374,1499166),(1376,932325396946477086),(1378,1657391190910009447),(1379,8892141388778314014750),(1381,1139547610761617589),(1383,1288047087694594065),(1384,86871619592222),(1385,9335174030106943537182),(1386,16174653585),(1387,990912328639144093),(1389,1135026963468754974),(1390,10604380193),(1391,927841589400092687),(1392,8892389092256384262289),(1395,13208337187767973437495),(1397,9298276032309361516649),(1398,7464223873909382567507512227364898),(1399,1116991675178483832),(1402,129207314800775),(1404,124806650757288),(1406,9150404784419448447030),(1411,3651269535540843043352774788104222),(1412,1058466323049701515),(1415,8486430102296889712670),(1416,128654740119690),(1418,1053941280395296874),(1419,98967590625448),(1420,927840490828922958),(1421,1035941176207327271),(1425,1085469776858718353),(1427,8486186851288941322263),(1429,1035926881885814886),(1430,1117019163639873575),(1433,1139535512979595432),(1434,175929444237344),(1436,2914801757321091604502),(1438,136905372819687),(1440,1585335794418778144),(1445,7637861873705840361526),(1446,1040455773166624950),(1448,127007485730951),(1453,136905574195431),(1454,139103993192618),(1456,132506923524266),(1457,432),(1458,4026925088),(1460,127008023109647),(1463,1121528813869506649),(1464,1612416773058781222),(1465,891425031574052344718489354278),(1467,767614100285683726121861111835),(1468,503638508511097502809358106138729496510498),(1472,132506923581620),(1473,8043600154838469697559),(1474,111829881547431942942285874),(1475,10604478497),(1480,139104396075057),(1482,139104932561077),(1484,1010267275345448851108805279782),(1485,59485386977857125768472547715988111394),(1486,136351656935452),(1490,75264229273503114548084790),(1492,113813010628679),(1495,1135020366264647741),(1496,7932807100959110078600),(1498,136905372278929),(1501,138552290541681),(1502,65889777709046191922167814),(1503,1135026966689980494),(1504,129758144512207),(1508,15089711400461669777437),(1509,1080977170870697999),(1510,136905372786737),(1511,136905372827817),(1512,136351656837136),(1515,1342130966025822235),(1519,1842040975191941154),(1520,138550948626493),(1522,12027736552154121953286),(1530,9297978718315480530976),(1535,7969808679346547925142),(1537,132506654679185),(1541,113260301500449),(1544,136353267761230),(1545,1116991675178483767),(1549,1080962878159519856),(1552,927821796849270897),(1554,98967926169768),(1555,8855473096552094556231),(1556,13208386729564038815799),(1557,8486322015906839584791),(1558,10604445729),(1559,981883686357368922),(1561,196819494387753),(1563,9298240005716868702286),(1565,1053968769125081187),(1566,15053083657681976754216),(1572,1085494518219399344),(1576,1058470170803527819),(1582,1080981568514555993),(1584,1135033560404377661),(1585,136355549462640),(1587,129206508986507),(1592,129202415288454),(1594,166033839439910),(1598,126454441230369),(1602,203417369329699),(1604,1121528813870399670),(1607,1139547061341741286),(1612,70730204155700334916419614),(1616,119857371365409),(1617,128653464518689),(1618,6174736416),(1622,75264524660099074420359198),(1623,75264524660099073212293150),(1627,136355146809450),(1634,131953610391664),(1638,1040450275608043655),(1640,136351656951841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c19089cf1439 0xc0194209872a 0x1b6c03a809d0d7a 0x2a4403782090ed6) (w 0x1c3c0668be1061a 0x191c02982af047a 0x165422c865b0b3e 0x1dec0f282bd057e)) (q (w 0x70c5b1859d0362 0x1ca400287730ee2 0x1d616187d28007 0x116432d808f0411) (w 0x10ea047c77100a6 0x3360a588f1143a 0x5dc46080b90281 0x3343b7844304ee))) (q (q (w 0x2b9c03d80810946 0x1af4047876b0712 0x7940d081ad034e 0x1dc43bd86a51266) (w 0x128431f80530e52 0xc7c0e184590cb6 0xe0018005004a 0x1bd43b7898b0615)) (q (w 0x23c429188211212 0x1dec4e08b5b07fe 0x14c6448489096a 0x26415780030386) (w 0x2c8c476408f800a 0x12d40d681910d7a 0xc0298c890912 0x23c0028099055e)))) (q (q (q (w 0x287451b83928007 0x28b2002c4b511da 0x14e1e0885313b6 0x110c48483a10541) (w 0x1dd43bd876f09c2 0x23e2cf869d0ee6 0x26a049c0930351 0x2662cf804f0cfa)) (q (w 0x1c3a04dc0030ea5 0x9e04d8309004e 0x1c3c066c2470019 0xbfa0a5c7290eea) (w 0x1a940a5417786ce 0x1c4434685428297 0x6a603e80770cc2 0x1f7400686870536))) (q (q (w 0x30ec39580b308ee 0x52c2a980030e52 0xc2c0138031020e 0x70e387856500a2) (w 0xa34059807d0a11 0x1dec395800d1866 0x196c3b987711876 0x17c3ee829b08b2)) (q (w 0x70c3878b630b3a 0x9c01881070296 0x1482083c0510616 0x6a404683b7016e) (w 0x1f7400686870536 0x1c3c61d876f08ee 0x154c00187290eea 0x70e083814b004e))))) (q (q (q (q (w 0xe840e685370b25 0x30cc22182150d42 0xa3427087dd0536 0x1dd43b88c3b0ede) (w 0x167432d805f0ee6 0x52c5b184590386 0x22bc3954107820e 0x1214013803100a2)) (q (w 0x1dd41a0808e8387 0x23e0e180270aa6 0x21340c4c2a10311 0x1a1433f83a10c9a) (w 0x1a740c441c38a16 0x23c18541898c8e 0x322047c1070296 0x44c3b740c98536))) (q (q (w 0x1db4064877b1022 0x34037807710ba 0x1dcc3ba8b3504c6 0x17d4245855306fe) (w 0x167402f859f0cfa 0x1dea083c02716c6 0x2cd413180c90682 0x122c2a987730eea)) (q (w 0x17c2cf867d0bea 0x41c0138b630b3a 0x684387814b011e 0x121c4de408f8e1e) (w 0x2912089c08f020f 0x2541ff8ca5087e 0x245a0a5c027011e 0x144402984df1112)))) (q (q (q (w 0x62c070825b026a 0x23f403784290142 0xc43b98c3b0e56 0x2d8c028808f0616) (w 0x12842cd84770cda 0x20da018c113004e 0x188c2c883cf0a6e 0x24242218347074e)) (q (w 0x1dcc3bd876f08de 0x141423b837f0e52 0x52c0898031011e 0x14e03780a08063) (w 0x144c50e825b0726 0x9c25a811396c6 0x23a018c08f0062 0x8ec35e414b8446))) (q (q (w 0x2154089846f0976 0x9c185808f0e52 0x1a94387814b0062 0x9c0c18abc804f) (w 0x26a001c0030ea6 0xc03640278612 0xc648f8ad28007 0xe35280030e1d)) (q (w 0x8ca036c8dd15a5 0x9c001408f858e 0x1bdc410879a8007 0x26e4258bf4804f) (w 0x1f4a089c3c91249 0x52e3e587bd051a 0xa0c1c2f50005 0x874001422385e6)))))) (q (q (q (q (q (w 0x8861108002843b 0xa119c55d0005 0x574001415f82be 0x5560aa800282bb) (w 0xa11dc2d90005 0xb84001414d829a 0x91617d8002847b 0xa13ac3050005)) (q (w 0xb6c0014277860e 0xa6616e8002850b 0xa14ec2df0005 0xb4c00142a385a2) (w 0xa261448002855f 0xa15dc2f70005 0x23dc00142cd932e 0xb4e399800285a3))) (q (q (w 0xa16cc9c70005 0x294c00142db9332 0xb7e45a800285bb 0xa170ca770005) (w 0xa0400142e99276 0xbce3cf80028503 0xa17acacb0005 0x2c2400142f795ae)) (q (w 0xbf644f800285f7 0xa17fc4f90005 0x22a4001430395c2 0xc1e6288002860b) (w 0xa184c5750005 0x2a4c001430b9666 0xc8e2bb8002861b 0xa19ec9690005)))) (q (q (q (w 0xbe400143498dbe 0xd2e459800285f3 0xa1a8c52b0005 0x7400143598cbe) (w 0xe02e8002803b 0x9141a8845512a1 0x2e455d852080bb 0x168205bc0ef016e)) (q (w 0x25444584351877e 0x10c4415435d88a2 0x2bf428d43638476 0x1ef21b4cabb0ece) (w 0xa343b3436b9412 0x4ec0b3428d8eba 0xb8c1228705088a 0x198c0fe41678e96))) (q (q (w 0x3020fec66504de 0x284c1ca40c1880e 0xdbe23d836d87de 0xa363af828d0ec1) (w 0xd8e3d283631249 0x18aa107c20f0979 0x108a0aec15d02be 0x19bc4bf884b0762)) (q (w 0x57e25086330066 0x1bcc425844d0be5 0x30a21bac7650ece 0x1d9c3df87c715d6) (w 0x98c029889a86f7 0x14e5b18911044a 0x2cb416180990eb9 0x15e44208c7500be))))) (q (q (q (q (w 0xe0e157854c86fb 0x31d412a880f0af9 0x244112438f84c6 0x23443e43a7890e) (w 0x18640e88660875b 0x21d42ca81cd00ee 0x31d417582e704aa 0x13c02f837d04c6)) (q (w 0xdfc63185791082 0x5a0e8c911044a 0x21d438c8c2b030a 0x31d412a880f165a) (w 0xc7c2bc884104c6 0xe9c0e88c630302 0x130c10e8b1703f2 0xb0c14640178426))) (q (q (w 0x5c0a5ccb70296 0x318a00bc3830426 0xa1c0c5405380a6 0xdf61be8c6283a3) (w 0x2a5a0e8c1d10851 0xb8c2a643838406 0x14221d3ccd1009e 0x52c1bd84e10706)) (q (w 0x1f4059888d196e 0xb8c14d80190006 0x1974027826300be 0x2d8c488867d1082) (w 0x5c243859f0af2 0x5e6688c63074e 0xdee24388fb071d 0xe0e00180b30c85)))) (q (q (q (w 0xdec1d3c21304a2 0x1f7414d82e3057e 0x17c5b1801900fa 0xdee13185791082) (w 0x15c1bd88fb0ead 0xa7a1bdc263090e 0xafc1dbc22b1086 0x1c6438681e5101e)) (q (w 0x210402f84c306f6 0x98c3ee829b0af2 0x147427183ac86f7 0x20f42998a970f56) (w 0xa6c41485b70946 0x6403b807d0fba 0x15e4420805f16c6 0xeb62cf867d04c6))) (q (q (w 0xeb4019883d022d 0x1edc37182b50562 0x84c4078c75071e 0x98c2bc884100ae) (w 0x72a08bc2bf0582 0x190c33381cd03ca 0x45c00180b30aa2 0x1a1c00b8553057e)) (q (w 0x1f7414d82e308ee 0x6403b807d06f6 0x15e4420805f16c6 0x45e2cf867d04c6) (w 0x1d6c10980bb0629 0x2dc04680030b72 0x2aec3af81a90166 0x5c2a98019022e))))))) (q (q (q (q (q (q (w 0x11dc3438b630aca 0xb8c2bc884100be 0xdec13187dd0536 0x84c00a8382822f) (w 0x794407873f057e 0x45c38c870d0e36 0x17c171829b06f6 0x15e442087dd04c6)) (q (w 0x6a60ea8aa0822f 0x75611688430521 0x166c0e888fb1795 0x1c743a184870942) (w 0x130c08b87b90ec2 0x210432e822e845b 0x1f0423b85790d0e 0x1d843dc822d003e))) (q (q (w 0x154c2b281170e86 0x18140e64117802e 0x16e4175822d8f56 0xe3c15a87bf0122) (w 0xafc3ee86ad101e 0x98c006807d057a 0xc562bc884100be 0xaf4006807d074e)) (q (w 0x1f7402f82bf05c6 0x15e4420848704c6 0x1bc4048ade86f7 0xdec3928383801a) (w 0x163c0218a4e86f7 0x31d412b82eb05ce 0x79413187dd057e 0x1c2438c870d0e46)))) (q (q (q (w 0x130c2bc884106f6 0x1edc06487be86f7 0x84c0598002871f 0xe3c0f2880f0c86) (w 0x6417182bd00fa 0x98c3ee805f057e 0x21042cf867d16c6 0xebc56f43a78af2)) (q (w 0x23ac12882d700de 0x2aec146875f001a 0xe9c392875d0ece 0x1c4a1d3c4770cda) (w 0x95c1a683918722 0x98c47583210702 0x1c8c0f2886305ae 0xe9c38c870d0e36))) (q (q (w 0x11dc2bc866d1082 0x2f2a1bdc55306f6 0x130c0e8806f1012 0x7aa1c0c71d0e86) (w 0x7ae00f87c10362 0x210432e82bd0702 0x16c425085790b36 0xdec3a187610f72)) (q (w 0x5e00b8553022e 0x3e43ce88fb1815 0x1284319831f090e 0x91408a8ca118fa) (w 0x65c6168007170e 0xe40638582822f 0x84c0d4823d0006 0x32c243811718ea))))) (q (q (q (q (w 0x30b456e85791082 0x31f40f28b87048a 0x12a414540038302 0xce45c280d50656) (w 0x3214001802505ae 0x4540f28ca10762 0x2e1c6168c7d048a 0xc7c00381970aca)) (q (w 0x11dc34380cb0302 0x75423985728007 0x95c18782bf0086 0x79413182bd18ea) (w 0x68438487190e46 0x213406581810986 0x962bc884108ee 0x95c1908a6d161d))) (q (q (w 0x79416b826311d6 0x1c6438d872310c6 0x210400180250342 0xc7c23b85790cda) (w 0xe00b80cb0302 0xc3445186f9162d 0x2cb200bc003090e 0xe5c39740258586)) (q (w 0x2bc190834d01aa 0x20c443847b05ae 0x142201cc5d700de 0x74405b80f504be) (w 0x12842cd84290e7e 0x6f422c82bd0d12 0x8ac1b58638818f 0x31c1268b650586)))) (q (q (q (w 0x19742828039037a 0xe622c86890af2 0xe408bc2c30f79 0x2d920d4c565004a) (w 0x137c3e882e3011e 0x282047c56510d2 0x1242145c2510496 0x2aec5b1828b1196)) (q (w 0xcae3ae85790cba 0x15c00c8a170ead 0xa2c24a83210656 0x2aec3b2875f011e) (w 0x2d8c0d487250eba 0x5c48885790cba 0x2e4402b40178006 0x1b145da8b14811f))) (q (q (w 0x6a443888688353 0x175c407807104b6 0x6a423d822e8657 0xcac0de80c700e2) (w 0x197442085530a0a 0x6a622c86890af2 0x1ba4117cbb50d85 0x4a40d4873b1656)) (q (w 0x29320d4cb630aca 0x96443481e70b0e 0x49a195c5791082 0x92c16b8b730652) (w 0x25c12f825d0656 0xf6c0418057016a 0x2aec3af88ab09ae 0x6a4392875d00e6)))))) (q (q (q (q (q (w 0x19742a985650a0a 0x4a44f941278af2 0x154c5c081270e1a 0x5e0018487002e) (w 0x12842cd812d03a1 0x30420d4c5791082 0x29a410841d18106 0x9c424a866110fa)) (q (w 0xe4c1ca834d0642 0xaf40fc889b0f66 0xb0c3a58aef0f32 0x1bc03e808300ee) (w 0x5c0f280750352 0xc243830d0986 0x244408b85790cba 0x1cd44618c1083f3))) (q (q (w 0x123430280490eb6 0x84639281e708ba 0x844194cbd704b1 0x9ec28f851d0752) (w 0x29a453285cb0bba 0x62c05080b504ba 0x2d8c39284c30852 0x2104250861f0b36)) (q (w 0x2d622c86890af2 0x1d6c1c9834d04e1 0x1f456f82311136 0x2bf416380b500de) (w 0x1d7438687670eca 0x2d600b81f90e4a 0x7e62bc865d0411 0x80410b858d1731)))) (q (q (q (w 0x1cfc2eb80b701ea 0x124422c86890852 0x8462bc865d03ca 0xc84037808302f1) (w 0xdac3e288950422 0x197428282c30e96 0x9ee08b81798af2 0x54272804507e9)) (q (w 0x1162eb8869015e 0x1a7a13dc27b0d71 0x2fc38882970632 0x79c00d82d6817f) (w 0x10a40c58097017e 0x1a2428e84a10b36 0x15e432e81f108b2 0x2b7a05fc59f0d26))) (q (q (w 0x1d7c05f806f07a2 0x1d9c55d876515fa 0x1c943ae870d06d2 0x2d422c868904f6) (w 0x2dca05ac0170006 0x7c60f284910406 0xa117c071045d 0x32b214bc4871702)) (q (w 0x32bc4fd431984b6 0x6a423d82108657 0x8462bc8841025a 0xdae03781e503f1) (w 0xa5461985090089 0x7f42dc82b90176 0x11ec61482d7068a 0xdac3c9879b0e5e))))) (q (q (q (q (w 0x84403e808300ee 0x19742a9850503ca 0x11622c85970af2 0x1b8c20c854f0ac1) (w 0x10a413480e90066 0x7f602284a10b36 0x8bc3618ad51655 0x1140fe8071045f)) (q (w 0x80410a819483fb 0x1c620cac73f0bae 0x1c4a0fcc06f03f2 0x281c0ca81f9070a) (w 0x7946148895068a 0x1c6438d872310c6 0x197434481fd0e12 0x141414b857908b2))) (q (q (w 0xc05a8553002e 0x2d8c45f80a083fb 0x11bc5da86ba852f 0x1c34392830d14d6) (w 0x14e4159851c86f7 0x1164344822708ba 0x1c940f380010bbe 0x248c12d80188003)) (q (w 0x30f21c2c72514d6 0x6c1a282010b1a 0x80616b833904ae 0x25c10080010709) (w 0x1414214818b016e 0x2d8c3b387250aa6 0x15e442084a10b36 0x2aec3ae84590d12)))) (q (q (q (w 0xdbc56f40018ebe 0x1d7c000833980de 0x1c342bc865d06f6 0x5c05a81fd0eba) (w 0x1cfa000c003090e 0x121c5c040178622 0x20c1b5811a816b 0xc63e8181002e)) (q (w 0x285c0ca40178002 0x1c4c1908731057a 0x30a423482d7068a 0x15e432e80b50e36) (w 0x5c384871903ca 0x1414000831f0302 0x9341be40018006 0x2232001c5650986))) (q (q (w 0xc35680178426 0x130c0d481e5090e 0x13d417a4003822e 0xc52001c0010006) (w 0x166c1c040b5890e 0x84c05a87b90942 0xe2438003111a 0x1f7415f83b718e9)) (q (w 0x1c740f280b584c6 0xa4c00187090e32 0x130c2bc88410002 0x1c341c187608007) (w 0x9ba001c0030e4a 0xb5c10b81fd868a 0x31d41bf828f1852 0x318c02f82bf196e)))))))) (q (q (q (q (q (q (q (w 0x21040c18b95044a 0x8960f285790cba 0x12a4105826f051d 0x30a41a28217037a) (w 0x79416b85790cba 0x32dc0a585c10417 0x82c03b8a508297 0xafc63a80c70456)) (q (w 0x15e442087dd00be 0x1d0c0f540c783ca 0x8940a58553018e 0x1974420829303ca) (w 0x2e543de414b8af2 0x1f7416182e3071e 0x52c39d87b904c6 0x14820a5c59f0cfa))) (q (q (w 0x142413c82b90172 0x98c63a873f002a 0x218c0f28c290952 0x52c38c871d0e36) (w 0x15e432e88410526 0x2e622c86890b2e 0x9441908a25015d 0x15e432e8995123a)) (q (w 0x2ea416b414b80de 0xa34475828b069a 0x52c3b28b950ece 0x34171806f15be) (w 0x1d8455d875f0fba 0x2e4392875d0e1a 0x15e45b188b70006 0x79435640038002)))) (q (q (q (w 0x7ae46a85788173 0x1e44010889b0459 0x77c15a806f05d6 0x2d9402b859b03c6) (w 0xa4c25086ad03d6 0x1efc38c873b0002 0xadc30282048043 0x10a4134818b01de)) (q (w 0x166c30881e3049e 0x78e22c86890942 0x1dc33086650111 0x21042cb81e304b2) (w 0x170c23e857908b2 0xa4c0108a6914ca 0x1c6439d84c30002 0xbd2010c487002e))) (q (q (w 0xc000802109de 0x5c05c4021822e 0x285a0f1c487002f 0xa102c51316e2) (w 0x9e41214107820e 0x29a453286610cca 0xa4c0f181070e5e 0x20c22c85970002)) (q (w 0x130c01081a900ee 0x2260778088820f 0x1b420f1c4871119 0x3cc0728033066e) (w 0x1c4c05582790572 0x84c2eb806f09a6 0x5c12d8a6503c6 0xc0008293090e))))) (q (q (q (q (w 0x1164344859703ca 0x244408387090042 0x173c14f4021820e 0x63c138860508ba) (w 0x1d6c1c98443069a 0x1dc56f82eb1136 0x2845b2806f00fa 0x1c3439284c30526)) (q (w 0x2104250863f16c6 0x1d6a055c7670af2 0x121c0f38605131a 0x62c194875d0e4a) (w 0x2104250859b0986 0x93c10240e58af2 0x9742e580e515be 0x2ac12d8a6914ca))) (q (q (w 0x1c9400180010526 0x1d742bc865d0e1a 0xbd464740218042 0xc000802109de) (w 0x85c0ef81f48043 0x7ac12b8429042a 0x4ca055c5791082 0x1bf417186e301b6)) (q (w 0x1b0c2168b650582 0x1cec14980ab00e2 0x6cc5ff40db8f7e 0x1b8c09c84190dfa) (w 0x38407486650066 0x166c21482690316 0x1982072c73b0942 0x394083c24f0112)))) (q (q (q (w 0x11bc5348a650d86 0x4149827b01b6 0x1cec22c85970006 0x36e01087b70e32) (w 0x45c09cc70b05b1 0x2ac03780830f22 0x45a055c73b0526 0x2994361810701ca)) (q (w 0x36c055846f14d2 0xa4c39d87190f6e 0x8422c85970002 0x86411583128157) (w 0x173433481f108f6 0x22403e852d0b1a 0x6f42a981e50a0a 0xb0434d40db8086))) (q (q (w 0x7e4587803301cb 0x1c6c61482d70946 0x17d405c873f01b6 0x165c2bc865d0b3e) (w 0x9ec05581e508b2 0x124206dc0030042 0x97c12e887d0d4e 0x224108807d00ee)) (q (w 0x15e432e85050526 0x96c0f284590b2e 0x97c12e8b9a820f 0x36c083870910c6) (w 0x4149827b0aa6 0x15e432e80030a0a 0x2ae05581e50042 0x85c10a80b708b9)))))) (q (q (q (q (q (w 0x21040f582570852 0x36e22c86890af2 0x1d7c2bc865d0671 0x80412e845c820f) (w 0x1c9428282930aa6 0xda457e80be83cf 0x2dc04b81e70eca 0x41c214818b01b6)) (q (w 0x12842cd82930ece 0x116434485791082 0x2aec386875d0e4a 0xa2c16b40bf8ebe) (w 0xe541a6832109a2 0x36c0378adf0726 0x15e445b8b630526 0x1d7c55d870d0eba))) (q (q (w 0x117400d849481b7 0x62c05b80970aa2 0x1974250859b0852 0x6e22c86890af2) (w 0x93c12680d50929 0x36c12e8a690036 0x2aec3af80bf0aca 0x2ac392875d0e1a)) (q (w 0xc01085790cba 0x2b7a001c0010526 0x66200dc06f1136 0x46c1a6889b13ce) (w 0x614041863f09ba 0x1cfc250821300de 0xc7c2438c7d0172 0x8400b87188043)))) (q (q (q (w 0x5e0018181090e 0x8f4111836f0dfd 0x1bc04182730236 0x2e439f82b90426) (w 0xc7c07c8c7d03ca 0x11642cb85790cba 0x1bc40c87128043 0x79439f846905ae)) (q (w 0xc7c01087190e36 0x40018181002e 0x5c1888002802f 0x2e413180ca802f) (w 0x5c0c081e30426 0xa010c00318fa 0x684001409798fa 0x23ac4a387128157))) (q (q (w 0x1c6c431872308d2 0x15e445b80cb0156 0x1cfc037831f002e 0xc0c08021012e) (w 0x3342010c0030622 0xc0108183172a 0xa7444640018002 0x63a001c4870002)) (q (w 0xe2c1a6871715b6 0x121c000813509ba 0x96c03784d28043 0x8410980b90bae) (w 0x2b41f440218e32 0x163404e86da812f 0x190a055c70901e6 0x2fe13180ad857e))))) (q (q (q (q (w 0xafc15e82b50c85 0x41e16189f281b7 0x30a416b84a704dd 0x22540fe84908237) (w 0x15e432e8743003e 0x7f416b401f83ca 0x6163c9872f1852 0x1b0c406815d047d)) (q (w 0x166c56784d70f22 0x5e20ccc1350942 0x12040198199008a 0xc09a84a10b36) (w 0xaf406340458002 0xcc0cc8045003e 0x16e40c5848100ee 0x166c000813509ae))) (q (q (w 0x652022c0030942 0x1a2450387090e62 0x79416b834508b2 0x31e2bc865d1852) (w 0x2c3c01980e51221 0x1414063806f072a 0x30a4251872310c6 0xb5c19085790cba)) (q (w 0x31e38c81e50e36 0x1cfc1a683870721 0x31c38e826311d6 0x1c8c0f282d70642) (w 0x11438c871b10c6 0x1160018579116e 0x63c222814d0df9 0x5741a688250c56)))) (q (q (q (w 0x20341c98395100a 0x31e09a87910d86 0x49a06ac0d505ad 0x7942b280390272) (w 0x3960f281848073 0x2d208dc1e50235 0x17c08d8127857a 0x7940728039003e)) (q (w 0xcc0378077018e 0x16e456784d70316 0x202c2ce81350902 0x196c250863f16c6) (w 0x80c017401f88b2 0x30a434480150586 0x35410a84590cb6 0x65200ac1e5057a))) (q (q (w 0x5412b82630586 0xd145b1859d057a 0xb5c22c865b1852 0x1c2438d886303ca) (w 0x1142b2801f0e32 0x150a00ac0030002 0x1f74159829b0296 0x1d1200fc4590d12)) (q (w 0x2aec00f8761012a 0x1d5c3af875d00e6 0x198434685e109ae 0x116434485b9016e) (w 0x202c00081350316 0x1c34392800316c6 0x13b200fc565002a 0x1d8414688eb04a2))))))) (q (q (q (q (q (q (w 0x11dc33684590cb6 0x1bc3af875d1576 0x1bc00f836d0ece 0x1d7426b818b0eae) (w 0x196c00a8abb0e1a 0x4d45b184591016 0x1f72001c0010006 0x21743ca87ff01b6)) (q (w 0x16e424080ef0066 0x202c041807d00de 0x565b1859d00be 0x2d8c2ce80bf0fb9) (w 0x22415c8295003f 0x167402f85ed00fa 0xc84213402f96c6 0x2bc1a6839706ae))) (q (q (w 0xe415e887c8073 0x1dc037852d0c2e 0x9440c3808300fa 0xd0c091403983be) (w 0x25941f3851f07aa 0x138c01c80bb017a 0x18cc0178251082a 0x2d8c2ce805f0942)) (q (w 0x7bc3d7402f830e 0xcc0178811008b 0x20c037848b10ba 0x61c5b1859d00be) (w 0x732017c003002a 0x1bda057c6670396 0x7b409b878f00ba 0xafc15e80af0cc2)))) (q (q (q (w 0x20c3ca82c30fba 0x17c405859f0cfa 0x1760c38b630b3a 0x1eb405bc605015d) (w 0x1f7415f8811057a 0x217401787c10586 0x122c02f801500ba 0x19f403e806f0006)) (q (w 0xbe5b1859d0b3e 0xafc2848a6904a5 0x8d420a405d857a 0x29fc5b280330072) (w 0x1740ee824f04a2 0x2d8c2ce807d0cc2 0x1eca01cc1870912 0x9140d98a7f022a))) (q (q (w 0x77416186eb17a2 0x4f409b8089173a 0x17b403881350072 0xe62448c8916c6) (w 0x2d8c40584810491 0x6fc0dd8b768113 0x1bc0448039037a 0x32dc5b185ed0b3a)) (q (w 0xc0178c8903a2 0xaf4534402f8912 0x96412b82170aa2 0x4b421480f501de) (w 0x10a415a8b630b3a 0xe400687c08073 0xe65b1859d025a 0x304a05dc2b504ad))))) (q (q (q (q (w 0x133c024887d0526 0x12dc28884df099a 0x4a40ee824b0936 0x2fe12f825d04b6) (w 0x2fc12c82bd0a11 0xe464480bb04be 0x3bc23b866d0912 0x202c0c5859d01ea)) (q (w 0x322465b842916c6 0xc01780390912 0x39a01cc91b005f 0x2ec38b80bf8562) (w 0x2444131881104ae 0xe43898b4d0e2a 0x167424480030e3a 0x244201cc02f16c6))) (q (q (w 0xbc24480c79912 0xe601c80d58006 0x36e01780d51529 0x4c15a80f3003d) (w 0xec41ca832107d2 0x1c5440882bd0e2e 0x35438e80db169a 0x1284319803900de)) (q (w 0x1224001802f0e12 0x28412d82f08027 0x7e009870d16c6 0x1d84017c7250019) (w 0x4c386801f0073 0xea416f8726803f 0x19bc0b6843f100e 0xe54425832111e6)))) (q (q (q (w 0x1224644876516a2 0x191c38688db00de 0xcc25086330b3e 0xc00f8adf02ea) (w 0x19d206ac01300e6 0xe84060808b1792 0x15943b282cb11e6 0x22e3ee829b0e4a)) (q (w 0xe4c28083710b01 0x22c4908b9514d6 0x3543b087dd05c6 0x5d4019859f0c8e) (w 0x1c3400f806f15be 0x4e001801300e6 0x2de200fc129020d 0x1a2411580b50562))) (q (q (w 0x7ac15f82bd0b3a 0xb0c5b187dd08b2 0x130c2b2848b04c6 0x1c7400180130e12) (w 0x7c54a40c1803e 0x36e19a817681ab 0x2d438a82b5017d 0x244415e859d10ba)) (q (w 0x35406d871716c6 0x7c38e80c100de 0xc00984c30e12 0x2fe1ed8c10803f) (w 0x4c00f808f1821 0xc00984ef1286 0x9fc46b87ae8183 0x98c09a87cb0732)))))) (q (q (q (q (q (w 0x167405d84d7025a 0x4c5b184291822 0xca06ac0c1003e 0x74406a40e58556) (w 0x87411e40d5803e 0xfe406783591836 0x1b9c20c86cd1242 0x2ec0c58263026a)) (q (w 0x167440580e101d2 0x7c0098b630852 0x39406a80030182 0xb443c740cf803e) (w 0xafc15e80af03da 0x1f7433e880b030e 0x122c2cf8b63002a 0x2f2c041872f0aa6))) (q (q (w 0x4c06080d5019e 0x2a12060c01f0006 0x19841da896517ca 0x19f402f80af0c1a) (w 0xafc15e86330b3a 0x1f742508b630b3e 0x122c0f740cf80fa 0x1ebc3a180f906fe)) (q (w 0x39403780db019e 0x154c0b480330d82 0x7c00180130916 0x2ea06ac0c106fe) (w 0x98c2148b630b3a 0x4c0b18b6918c6 0x354060801f0006 0x41e00f80e501cf)))) (q (q (q (w 0x318c067c2c3019d 0x7c001848b020e 0xcc06a80c106fe 0x4bc539410781ce) (w 0x16e42fe82c30f66 0x3e408381a316c6 0x30406a80e70066 0x7e0018013003e)) (q (w 0x2b7c01789b30ec1 0xc00f870d0026 0x2540668760805f 0x1c943868073005e) (w 0xe2017c013003e 0x1c343ab8adf011e 0x1c32060c01f0026 0x33600f8725001a))) (q (q (w 0x1f8421f82dd0b01 0x35601987251096 0x1d8427781a30eb6 0xbc00984c3019a) (w 0xc060817506fe 0x22a066c01f00e6 0x352045c4a10c9a 0x1d6c045876109de)) (q (w 0xcc066806f01b6 0xbc060837f02ea 0x130c00f80730e1a 0x20ba009c0030026) (w 0xb341bb801f8442 0x1b9c20c8ccd0c9e 0x3a405d82630506 0xbe5b184290b3a))))) (q (q (q (q (w 0x1954534847d140d 0x98c3d7808b8c0a 0x17c05d818b0f52 0x1674405868901ea) (w 0xbc5b184590852 0x130c24582ab0066 0x15c13185c0805f 0xc01780c19822)) (q (w 0x276428e402f8026 0x7ac12b82b10426 0x98c3ee84df0ad2 0x1a245b1859d0262) (w 0x1c8c38e80cd88b2 0x4c245802f0e12 0x2f3405d402f8006 0x2d8c214859d01ab))) (q (q (w 0x28ec5b7851a81b7 0x11c12c40e78762 0xadc290404784ae 0x11e410983a904b2) (w 0x16744c68b610b56 0x41e22c868916c6 0x1d4161808b0f65 0x2ec0968135020e)) (q (w 0x166c2ce86890316 0x12845b1845901ea 0x36c261848b0852 0x1d601780130006) (w 0x22e001817315a1 0x1c5a06dc4b503e5 0x128431980db01ce 0x11e438a84590d12)))) (q (q (q (w 0x22c54180d501b7 0xc5b1859d005e 0xbe03a891100ea 0x198415880bd0a3d) (w 0xaf42b481cd016a 0x1f742ce84e7057e 0x2f2c5b180150262 0x1d6041872f0916)) (q (w 0x1e6c03a8b3d0005 0x130c01780130106 0x1d601781d10006 0x1c5454180ab01b5) (w 0x1934040807b0116 0x4c39187130942 0xbc03a8a950006 0x2992017c0751222))) (q (q (w 0xd4c3328075857a 0x10641fd83210e6a 0x2ec13187c10dce 0x187c07480e1025a) (w 0x12842cd82690066 0xbc5b1859d0852 0x20400687948103 0x2065b1859d025a)) (q (w 0x1cbc3cd8c370261 0x122c04080831796 0x30401780130006 0x22e28482588103) (w 0x1f14055c2bd056a 0x2ec12f80f501de 0xb0c5b1859d0852 0xd3c31e8ca48177))))))))) (q (q (q (q (q (q (q (q (w 0x2ea05ec7b30e92 0x32240e884891912 0xbc24480030102 0x1c7455b81308103) (w 0x2ee38480030916 0x2040098723005e 0xbc2448003018e 0xadc023402f8102)) (q (w 0x1a0c23c83a90a42 0x62c02f8033169a 0x38407780f901ea 0x10a42cd859d0d12) (w 0x130c2508b6308b2 0x12245a680e4808f 0x21740174047808e 0x33a040c06f0006))) (q (q (w 0xcc02280c186fe 0x61c02f889b0102 0x122c5b180150b3a 0xbc023806f06fe) (w 0xa0c23540458006 0xec416740cf80a2 0x33c5a887af0932 0xcc0c380c10d8e)) (q (w 0x1142448b4d002a 0xc017848b008e 0x73407a8604808b 0xcbc64285ac808f) (w 0x25fc1a183df011a 0x116434480c302be 0x5a401940c18066 0x34a061c42901f2)))) (q (q (q (w 0x30c01740cf8802 0x1d421640c38006 0x1cdc3da8bbd0b0e 0xcc4b283e90762) (w 0x285c44d80810642 0x12840448633030e 0x1bc0018013005e 0x1d6061807d00ee)) (q (w 0x19ea040c10f0d95 0xfe028803f15ea 0xcc07c811d0149 0x35607f87c48187) (w 0x1a2c02e824f0859 0x108404080b30aa2 0x3540e080ff00a2 0x16743368393069a))) (q (q (w 0x1bc5b184770112 0x10a4038807d00ee 0x12245a6803301f2 0x12246448b4d0186) (w 0x3e41bf80c080bb 0x17403e80770066 0x114644848b0852 0x2d3401980f90026)) (q (w 0xc01780750912 0x242446c8716808b 0x176198817507fe 0x1c2424587f10199) (w 0x11400180130e46 0x11438e802f06ce 0x2d4158819c80eb 0x4c459a82e70ad2))))) (q (q (q (q (w 0x1c5c5b1859d0bfa 0x1c7402e871500ea 0x1c8c384802f0916 0x130c02280030026) (w 0xbbc10184e880bb 0x17cc2b685590536 0x192c226884d0d2a 0x101c0e386ef0c92)) (q (w 0x1c54441872103ae 0x1c240178a0f035e 0x11400180130e46 0x1d602e85050986) (w 0xbc0018a1f1221 0x1c82040c05d008a 0x2b6c16a87e10356 0x1c8c384802f06fe))) (q (q (w 0x17426180030026 0x1d438b80810e2a 0x1c8c05d802f808a 0x12240638013008a) (w 0xbe0018045005e 0xf04278801f0e4d 0x7e03983f91342 0x2bf442582c7014d)) (q (w 0x1a4c00f89c10eca 0xf6c2cf805701c2 0x1d9c39280730916 0x1d9200fc5050eae) (w 0x141426182a7167a 0xe400f875b0ece 0x15c1638566803f 0x1d94392810d008b)))) (q (q (q (w 0x3224250864d0e1a 0xe43b387570912 0x1c340018adf003e 0x3200fc013005e) (w 0x6e392870d0036 0x267c20080690601 0x110c48483b1068e 0xdfc386801b0eb6)) (q (w 0x5d401984a10c7e 0x1d9c0398003003e 0x6e2618013005e 0x324256874711e5) (w 0x98c3ee8a970742 0x167c33e84a10c9a 0x1d84392848b09c2 0x1d9c03981750066))) (q (q (w 0x4c3b0801b0ebe 0x6e0178003003e 0x75c37982ed06e9 0x1cc0ba8767035e) (w 0xb544e087648073 0xcc3b380390eb6 0x23ca01cc07302ea 0x1d94019884b0286)) (q (w 0x167c323869315fa 0x6c2828039036a 0x1cc3b3801f02ea 0xc2458013005e) (w 0x1f7433e80c88007 0x60c5ca40138b3e 0x171c0f4808a8037 0x96200fc25f14ca)))))) (q (q (q (q (q (w 0x1f4118402f8432 0x11742e5802e8073 0x4b400c825d14ca 0x174404e402f8b3a) (w 0x10742b58291194a 0x32417587a115da 0x154c3ee82630536 0x167c33e8b630b3a)) (q (w 0xe13a800280bb 0x4ec38340698342 0x26e424440738f6a 0x281203ac4b51506) (w 0x9d4000408182aa 0x87415d823c8113 0xddc17081d28117 0x250c48f824100c6))) (q (q (w 0x2a52031cb51176a 0x14ec06840a780d2 0x1c09a81550e2e 0xd6c04040b3863e) (w 0x4ca05ac003170e 0x2d443fd862501ae 0x2e1c56e824518ce 0x2ee0348003185a)) (q (w 0x238c1a6847501d5 0x128431980bb0e46 0x1a405a87170762 0xc0205dc003063e) (w 0x11c40d2814106aa 0xfa433780f301f6 0x1c6c5a884990642 0x1c240c080bb0912)))) (q (q (q (w 0x18fc31981a715ba 0x2d438b83b10942 0x9d4001831f00d2 0x3cc51d40b5814e) (w 0x44348808508e2 0x5543fd80430e2e 0x439f80b9026a 0x6b45c387090302)) (q (w 0x128431f863304c6 0x1c64001831f0e3a 0x29c1bf8069016a 0x9d4398400184ea) (w 0x4600380750e42 0x2e1c00880631221 0xc0cb800115ba 0x222008c27500d2))) (q (q (w 0x1a40088b870166 0x2b041b740638006 0x5c010814d0e36 0x2e1c13a806d0302) (w 0x116432d84a10c7e 0x18c03480110e32 0x60018add0002 0x439080931221)) (q (w 0x1a4001801100c6 0x113417683ba8003 0x4619280968007 0x200bc3670695) (w 0xcf408c400184ee 0x8601184830076 0xa6c2cc81d90a81 0x16d40dd82130456))))) (q (q (q (q (w 0x214459c8907130e 0x98c24580010106 0x3b44198785198a 0x2a0c61680010042) (w 0x401084830aa6 0xd844b9402194b6 0x2fc41940638472 0x98c02b40698002)) (q (w 0x1b63c28001003a 0x1d636882c10e19 0x1b8a036cc2d00da 0x96c03c40858352) (w 0x24e13e8b628113 0x25e411829d16c1 0x1b5a042c2c10109 0x25c5c1808500fe))) (q (q (w 0x20c00084c307b6 0x30b4036878500ea 0x44371406d8042 0x196c31885970582) (w 0x1b5c016875c810b 0x1d442885b3010a 0x1b401980ed0f0a 0x8613a8021185a)) (q (w 0x1bc2016c05b0039 0xf6c3c2406d8646 0x97c055408581da 0x1b945b180570b3a) (w 0xf6c07780e901ea 0x1fc3ad40a78106 0x405386d700b2 0x21461680210f0a)))) (q (q (q (w 0x9dc13a8075185a 0x2c5c25c87b08043 0x1fe2418281043a 0x27c2042c6f90615) (w 0x29e00085c507da 0x29c27f82a30639 0x8413a8a5b0002 0x2ce00088ac814f)) (q (w 0x120c47d40a7814e 0x29c52d40b58002 0xbe418e40a784ea 0xd0400e40b98002) (w 0x2ee13a8a5b0002 0x2ec13a8a1f14b5 0xfb401b40c18042 0x404a8927124a))) (q (q (w 0x2ec06084850e8a 0x296c05980a70042 0xb6c41e403784ea 0x1d6a04ac45109f6) (w 0xda053c6d70fb2 0x2845b14037985a 0x2ee0718b408167 0x56416086d30dc2)) (q (w 0xffc42e806f13ee 0x2ec3b340c182ea 0x9d406087250eb6 0xffc42e806f13ee) (w 0x74131807502ea 0xdc000802104ea 0x30624180908177 0xcb436786d30025))))))) (q (q (q (q (q (q (w 0x122c3588c5d04c6 0x9d401980650066 0x1d42a980010182 0xdc13a80bb01da) (w 0x138409840c78042 0x1b4c37686e50dce 0x1dc10340cd8582 0x2341a3840100fa)) (q (w 0x1bb437089090852 0x20cc05382c10da6 0x2ec06380ed0066 0x31e0008275006e) (w 0x1dc3b0805d0ecd 0x17c03a8429019a 0x3b40638b630b3a 0x122c01b82750176))) (q (q (w 0xc84422814880bb 0xfbc24f83ff00de 0xcc25a80050212 0x1d40008275143e) (w 0x9d402e8a1f01da 0xefc46940058042 0xb4c57a8c7080bb 0x84028800106ce)) (q (w 0xccc28b88cc8177 0x14400083a30466 0x404980cc818f 0x129c30580a2819b) (w 0x251454b81cd0d1e 0x1f7433e82c505d6 0x1d9c270859f0592 0x1b5c3b0875d0ebe)))) (q (q (q (w 0x3b403a80cd0e4a 0x9d405d8485018e 0x154c01b80010042 0x73c24740a3800a) (w 0x21bc1698af503a6 0x2ee000805106ce 0x2ec24280c70e99 0x28e00280210146)) (q (w 0x416080930dc5 0xbac22e8642818f 0x167403e8077058a 0x10a416487dd011a) (w 0x1d743ad876716c6 0x98c06387250dae 0x346143819a819b 0x3a436986ed0dc6))) (q (q (w 0x3314066807481ab 0x3bc05640d781da 0x2fd2056c29b164e 0x17c05686d70242) (w 0x2cc5c1859d00fa 0x9d40668b630fba 0x35c00e807504c6 0x1401b800104ea)) (q (w 0x3545c140ad8146 0x33613a84c3018e 0x10a413e819f045d 0x35e5b1880b0002) (w 0x82403782bf0155 0x3bc07a80d50dc6 0x35c5c180e9164e 0x2d8c22c859d0cb6))))) (q (q (q (q (w 0x9d406684850502 0x2b5453540ab8002 0x62066c0010502 0x33424282470112) (w 0x2d8c23786bb176a 0xdc13a80ab0e4a 0x8400280ad0146 0x2b4200cc27500ea)) (q (w 0x8613a80ed018e 0xcc01080a70e19 0x9d400280a30032 0x6602e88de800b) (w 0x30b413a800514b5 0x9f43c8400584ee 0x860008b6307b6 0x31c201bc0830351))) (q (q (w 0x1441b3801700ba 0xb4c01f40178002 0x24a01fc00106ce 0x277c432405d8002) (w 0x424180050832 0x1d4060806280eb 0x8ca031c0010906 0xefc1d1802305f6)) (q (w 0x1a203ac0010906 0x441980b50222 0xf5a044c0750066 0x1d9c425876104c6) (w 0x30403480f90de6 0xcc00088330112 0x4106407580ea 0x5541b081b68113)))) (q (q (q (w 0x120c031808900ea 0x1712031c00104ea 0x40a740758002 0x5c17d8c208113) (w 0x24dc1df8009003a 0x225200bc001000a 0x309c3dc82690fce 0x2a52049c71d1796)) (q (w 0x18c01040a381f2 0x5c01980a3151e 0x8a415e89ee8147 0x7fc3f68b3908fe) (w 0x16c404980f904d2 0x1c745e587430f2a 0x114c1a440938002 0x130c0518092814f))) (q (q (w 0x298403180170066 0xb4c48981c8802f 0x5c048836700a2 0xbec0bf40178002) (w 0x1449b83bf0012 0x33c3fa40918002 0x443df86fd18c2 0x165c318865b0c8e)) (q (w 0x214429885b30b5e 0x28e07c80830732 0x1e41368c2516c1 0x28c5d787810d7e) (w 0x24401980f90176 0xc642fc4079814e 0x438f82ed0656 0x28c05386ee8147)))))) (q (q (q (q (q (w 0x1e4391871903ca 0x2ec04480010e3e 0x1e60318275002e 0x2a42ce806f04a9) (w 0xab455c81250c6a 0x156c1d48379006a 0x10ec57c825b13ae 0x2f3c288850d0b56)) (q (w 0xa1414e82af038a 0xbfc16982130442 0x2634278836116c2 0x2ec000800507fe) (w 0xd613a80910066 0x22656a89d314d5 0x1d5c000871f14b2 0x5c05d803500f2))) (q (q (w 0x49a00bc06304ea 0x5c02940359082 0x1e6000809680a7 0xcc048c0f90041) (w 0x18c0298079012f 0x1d9a051c0171222 0x1d74192808f02ae 0x28c386884b0eae)) (q (w 0x108400080790066 0x18e029801700c6 0xd9c16980510031 0x3e401f40198002) (w 0x18c48880190066 0x1aea00bc01700a6 0x5c5a540198dd2 0x18c1b3805105a6)))) (q (q (q (w 0x298200bc2750002 0xd944b9403f812e 0x8c19e892118e2 0x424180050832) (w 0x14c03f888c80a7 0x64a031c0010906 0xc8423383a90eb2 0xe3414283ff00de)) (q (w 0xdcc44689210726 0xcc0318bc101be 0x20cc241885700a6 0x10ba029c001002e) (w 0x2984019809304c6 0x13d421f87cf05c6 0xffc20c8931001e 0x130c002800100ea))) (q (q (w 0xa1c062400f80a6 0xe6c39787910042 0x740028001023e 0xfc54a8a610002) (w 0x14c00b84c3152a 0x98c12380b2807f 0x18e01f8001003a 0x1fdc5d88ac11011)) (q (w 0x20a4107806310c2 0x1420c85610a66 0xfc0078053002e 0x18140578b34807f) (w 0x1cec3d587b900fa 0x17d433e82bf057a 0x167c02e84290b72 0xcc2a9806381f2))))) (q (q (q (q (w 0x21040f0829e80eb 0x15e42e8894505d6 0x2424131809d16ca 0x1d6c3b087670eba) (w 0xcc26180750e4a 0x15e40f2803480eb 0x1c2438687190e3a 0x14c007803f00ea)) (q (w 0x2ba007c0170986 0x1014200805f0b26 0xafc15e867d1082 0x1f742cf8579014a) (w 0x34a01ac0f90916 0x1014200866112fa 0x10a404682bf057a 0xfe07c859f014a))) (q (q (w 0xcf418d82211119 0x14e00084830046 0x441980f900d1 0x29840298033016a) (w 0xb2029c00f016a 0x16a016c001062e 0xb0c01a4069801e 0x20cc016803300d2)) (q (w 0x1d6a034c00f0002 0xb403480758136 0x318c00b800f00a6 0x2ce43cc402d801e) (w 0x14e13182c3165a 0xb0c59682470855 0x1f5a029c26300a6 0x1bc22340698586)))) (q (q (q (w 0xc84253839504de 0x196c2cd84950922 0x1ecc40785d50bb2 0xdfc3de874b165a) (w 0x11e45ae82130586 0x5c029806911f6 0x14e131802d001e 0x1c943ae80990ec9)) (q (w 0x3c01684c300a6 0x14e00789110aca 0x1ecc3e980d100b9 0x1a616187bd0e96) (w 0x1a401982c300c5 0x1f745ef85f080c7 0x1d944848411081a 0x18c392875b0ece))) (q (q (w 0xb463180531222 0x9d400b84c3001e 0xe7c04287ce801f 0x2c2016c4ef0002) (w 0xb464740538002 0x1eaa016c00f00a6 0x1bf201bc78f006e 0x29f459581990116)) (q (w 0x12842cd84c30352 0x20c56a8b1880a7 0x241401b805313f6 0x1c7c06b80e107f2) (w 0x40028419020a 0x5c016800f167a 0x3c59e80970986 0x1bcc1818ba4806f)))))))) (q (q (q (q (w 0x5bc14b871f0d76 0x1d9c48483ff08de 0x1c943ad875715be 0x3c2828001006e) (w 0x1b0a01bc017005a 0x2cac23784f313fa 0x91c0d440538e76 0x41459e84c300a6)) (q (w 0x400284190e3e 0x3c01b86c1001e 0x274c4ff8a6a806f 0x11bc1ff86bb0e3e) (w 0x1c943ad87671212 0xb4000800f006e 0x13a41504037802e 0x1c7c4e98aa1044e))) (q (q (w 0xffc1a38a63057e 0x1c8c23b8ca5109a 0xdc384870d15b6 0x5c26180010aa6) (w 0xde016800f0a0a 0x1cd43cd8bbf0ad9 0x17a42f2861d109a 0x12dc49681dd0572)) (q (w 0x14cc005827309be 0x87c2338541069a 0xfcc1108307114e 0x38424c88df0642) (w 0xc3401d8023067a 0x1e62005c0010906 0xf6c3c7879b05aa 0x5c005803301f2)))) (q (q (q (w 0x2e01b802d001e 0x1d9c0b085551211 0x130c005875b0eca 0xb40078505002e) (w 0x424189bd006e 0x130c034400b801e 0x114326810c8047 0x1d943ab87670942)) (q (w 0xe4017403b8e4a 0x2d8c29e813f027a 0x1d943b381610336 0x8c392875b0eba) (w 0x3c28280170986 0x3e01b800b005a 0x1ef43d582d50f7d 0x1d4011c0f900ba))) (q (w 0x5c005800f0066 0xdc4888037005a 0xa4002400b84ea 0x419d400f8002) (w 0xa60d0800a802f 0x2c5c380171222 0x2f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,563012083009191965),(2,152),(3,1761313),(4,1121516718168154259),(5,15771877408),(6,508925451738275854),(7,14497276051),(8,886468442723354571917809344534),(9,309521281765379609496824070176),(10,594281041037927835190467706895),(11,139103992987806),(12,130872935236674473875996703),(13,16980582581),(14,131955824672880),(15,50180527311264255362318531195190755334),(16,8486430045668349566998),(17,623996741687131872015597961247),(18,1117019163639341095),(19,9298086840440665522208),(20,15771877407),(21,65289926773522866186215450),(24,9335174030110902960158),(25,14362787926),(26,39881525622728106539649575339776278559),(28,37783396128162981018222607),(29,76171477148623780364681247),(30,968389382498361479),(31,38385657287725358315315827993173295135),(35,1845835463054282549040783355502615),(38,3099377292146630787106),(39,1117024661197520928),(40,14698537099),(43,43433930784799),(44,986406528108871734),(45,136353267761265),(46,463901000336662550),(47,20268843043),(48,626472622171540064920122228850),(50,8080070268882895757334),(51,1085488470032752779),(54,76473745668173270095298674),(57,9298140883638609502235),(64,14698496157),(67,1121523315238363289),(68,75264524574531781280276534),(72,8486430063262079123487),(74,139104395944143),(78,27381145687),(79,9187564043225844605042),(80,1950085029078229006),(82,571990866776021933899389329430),(83,15772377245),(87,8195004640016132903157249461256226),(89,26390426804238),(91,4103500470843171180070068944458262583154270214),(92,16980582631),(94,41875712444613398036528860388632297486),(95,9150512902140881788950),(97,41875712476799538929701900802739929119),(98,41376643466475583386916034032106160152),(100,7464236255425580095622086169853986),(101,131951999451169),(107,616566985831064110385577844758),(108,37783138116970568753922080),(110,68312426362022757487657074),(126,68727060914209),(127,8080218887670598983702),(128,8523364149783419871370),(129,411071235719622812320800716229025445634054),(130,1121528812796190873),(132,1121528813870317682),(133,132505044304048),(137,76473745587107379572523122),(139,136354877718583),(148,139104395567159),(149,309521281802300121991591772192),(150,20267163662),(160,10276976397484404739489798),(162,37783138229571552943554592),(163,5030607089134385638533765167235104),(168,5801383212056397883288890477117471),(169,1139547610425827442),(170,14698127515),(173,14698536975),(179,76473708526932161615626271),(181,139104395690141),(184,990912328974418034),(186,127008090284239),(189,5132063720829661968123923432145010),(192,12214255649),(193,16980091061),(196,1020100375730748351106203058208),(198,36390151968093990486555762949703852059),(200,136904768397426),(205,7932662951678455308314),(213,136905372786777),(216,1360145918250639405),(220,856725236946700783730016108570),(225,2535598340524442603882912573423648),(230,1819482839713120290),(234,32947139528453094243581962),(237,194621209362531),(246,122414291183437625738649622),(250,136189121980540461583488442378),(251,69823546725036846611693599),(253,47834259308566),(269,39555701774915597918469098489818456341225341706254),(281,98415552807026),(283,1020100375767538236667090690077),(285,12685041819),(286,103366039781530),(290,16980091037),(306,6715263390865714053151),(307,138549069316129),(309,13208954233699454214182),(314,183),(315,159),(318,130870426294833414276374550),(320,136904365744242),(324,12013690994),(332,1466523),(336,940872213216484013512659247176),(338,8892109852585470599310),(340,1044921980941951006),(366,851280391373021238),(370,596756922297662218694423920672),(372,120410617757835),(377,68312389301861840631775286),(379,120960977617053),(382,120960977100914),(386,14765744267),(388,1139545410597699773),(389,139103456174248),(399,704545),(403,103375480398456633684475911),(407,12027736546106405347334),(415,1135039608859361296),(416,1139547602573729824),(424,9298276030116714438770),(427,1486237360290619402),(430,139102919475388),(433,9335174021863760420978),(452,3948067150369521065998),(455,61149599552751706422435309837927972898),(465,1017933926738837618),(469,6936809416135599313488317245374470),(477,4612194984015327363104),(479,120410953375858),(481,118211661160562),(482,120410684416114),(493,43432857034774),(523,4427619445341766090776),(525,1085495064149491727),(532,17594266599438),(556,420),(567,18693845409809),(571,416),(578,15705358563),(592,428),(611,792721505884709006),(619,43432857034778),(644,3947837442596651810822),(660,124808731189362),(663,134154512908402),(674,139104933027954),(700,424),(713,27179778120),(714,1842000837849972770),(715,3449143),(717,3514655),(719,413),(725,14698561690),(732,17594266632214),(733,8782565635006296249892509514383366),(747,56628540162062),(757,1292563332980850710),(774,3318087),(782,3481935),(786,711649014735487006),(790,34457706651298199509360650),(791,9298212975317508284491),(792,3449175),(793,3514711),(797,264946977058585738679398121486),(800,3948013102772724670478),(813,3449191),(818,14351814606019314769930),(822,3416427),(833,1040449725517127830),(852,1139547609352052850),(853,37481165033591828967522336),(858,1135020366264770638),(864,1121528814138736847),(893,138553096110173),(897,1139547611097423986),(915,819735405792378934),(918,9335174021863693795442),(922,1504245711217672223),(924,981864992377716826),(927,56628540211214),(930,139104865886438),(931,4612104892779245928482),(932,1135043460169924701),(934,126458535788751),(936,1135006073687965820),(966,8080367507011749019670),(978,1139547610090455154),(979,96723363809133163582980128),(1006,7583793184),(1010,563013732679901276),(1012,118761685901447),(1024,127008023109834),(1036,13892698183),(1040,68725382578205),(1041,120410952908914),(1045,1139547609687883890),(1049,1058472916629209118),(1054,139102919450778),(1056,3481903),(1061,1117010367546597430),(1062,3416445),(1064,1288072926284996630),(1069,3416411),(1070,127008023109774),(1085,986407080079573106),(1137,68725584314442),(1141,13356005721448725102666),(1142,136905372786864),(1144,16175136989),(1150,14698537102),(1156,68725584363552),(1158,75264524642054433703165984),(1160,136351656951838),(1179,9187464955233519591538),(1186,1842040971165237282),(1188,1630427866926506058),(1193,1139543212379832464),(1212,1040453024588947570),(1213,9335137995815252361330),(1215,1117012560395837527),(1236,563016480049299488),(1244,16175161576),(1245,139104395952301),(1275,127008291610831),(1308,136905574113449),(1328,131955221250102),(1329,208915598639157),(1330,213308745850914),(1333,819754099772031030),(1340,7637771781922016583734),(1349,139102919475354),(1354,131955221053470),(1355,202317723697256),(1378,1657391190910009447),(1379,8892141388778314014750),(1385,9335174030106943537182),(1386,16174653585),(1389,1135026963468754974),(1390,10604380193),(1391,927841589400092687),(1395,13208337187767973437495),(1404,124806650757288),(1411,3651269535540843043352774788104222),(1415,8486430102296889712670),(1416,128654740119690),(1421,1035941176207327271),(1440,1585335794418778144),(1446,1040455773166624950),(1448,127007485730951),(1457,432),(1458,4026925088),(1465,891425031574052344718489354278),(1475,10604478497),(1495,1135020366264647741),(1501,138552290541681),(1502,65889777709046191922167814),(1503,1135026966689980494),(1512,136351656837136),(1537,132506654679185),(1541,113260301500449),(1544,136353267761230),(1559,981883686357368922),(1572,1085494518219399344),(1584,1135033560404377661),(1585,136355549462640),(1594,166033839439910),(1598,126454441230369),(1604,1121528813870399670),(1612,70730204155700334916419614),(1616,119857371365409),(1617,128653464518689),(1618,6174736416),(1627,136355146809450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xb600580a7170d 0xaf418781d50ae5 0x31d439f8043057e 0x26e2017c1e504c6) (w 0x20cc38c8ae70946 0x1b0438940378002 0x2104017871d006e 0x11642bc884d0cb6)) (q (w 0x130c0168adb08ee 0x99c18f8181000e 0x1c64384800b002e 0x244400080291066) (w 0x1b2005c2750052 0x6c2a28a3908a2 0x404f40178002 0x422981708037))) (q (q (w 0x4381402982aa 0x3e44118032805b 0x1ad41dd879a805f 0x741cd8793175e) (w 0x5c0028001010e 0x1e9c01a8bae806f 0x1f42dd824f16ca 0x167c5b184290bea)) (q (w 0xdc01980f907b6 0xde00b85530002 0x429482990b55 0x3e40d580648087) (w 0xdc00d8033008b 0x251405787cc8037 0x93c309860d16ca 0x7ec02f85bb065e)))) (q (q (q (w 0x18b433e884100fa 0x100415f82bd0082 0x15e45b18429080a 0xf6c3c685b90b3e) (w 0x122c21085530002 0xbc00b815502ca 0xa4019800102aa 0xa401980450036)) (q (w 0xdc4174401b8036 0x241d1823301ba 0x40028937077e 0x1d340484009890a) (w 0x2c00d80090066 0xbcc33889488037 0x2045a880a1069a 0x298435d805102b6))) (q (q (w 0x138400186f3074a 0x1d8400b82630ece 0x243200bc0010ebe 0x2be2014c44d05da) (w 0x32244768ad504da 0xde00084b50322 0x1c9400b804184ca 0xe6c41e8756802f)) (q (w 0x1bcc001876706c6 0x400584850ebe 0x115441540038ec2 0x12a43a34045848a) (w 0x19f41d08a970312 0x1d9c270812b0b3e 0x154c3b08003008a 0x1d74005875f0e4a))))) (q (q (q (q (w 0x63426b40038002 0xb43b3874d0eae 0xcc00b875d0006 0x400d872500b2) (w 0x1cbc06440038016 0xe6c3ee867d0f26 0x745dd82630b3e 0x42a98005010e)) (q (w 0xd43cd40178916 0x6e07c83db0f9a 0x1eb43d7835711d5 0x195c30c81ed03b6) (w 0x6c1758945039a 0x17c2dd824f16ca 0x21042cd807d00ee 0x10a415f82bd0cda))) (q (q (w 0x15e42508b6307b6 0x5c01980f908ee 0x2e424585530002 0x42200bc0030016) (w 0x6e00080050832 0x3e401b841b0851 0x5c25a801b0066 0xa243548112802f)) (q (w 0x6e00280010f4a 0xe3c0f2810300b9 0x19f4420807d00be 0x15e405982bf057a) (w 0xb613187dd0b3e 0x121400d8001003a 0x1743dc40538aa6 0x14c01980f9005a)))) (q (q (q (w 0x5c24285530036 0xaa016c00b0006 0x124a015c7b500e6 0x15c42518c61056a) (w 0x105c26f83d50a1a 0x3841fd83210542 0x47c652834701ae 0x196c1ee82810aa6)) (q (w 0x1420c802b08b2 0x1bec00084850036 0x1cd2015c4850036 0x175a029c79b0c5e) (w 0x1cd43d58bbd0096 0x2efc221808309ae 0x299402486648097 0x135c02b8735025a))) (q (q (w 0x15e430e88410106 0x61c26482588093 0x31458d849511c6 0x1243c8878f0f26) (w 0xea4029804b14c6 0x3d41fd83f90642 0x47c01080e101de 0x196c00284190002)) (q (w 0x15e430e884108b2 0x1d44237833e8043 0xd7c03340498e9e 0x10fc2218c2f0e72) (w 0x6f428481d48097 0xad412982bf00ee 0x137c288825b0142 0x329453183470542)))))) (q (q (q (q (q (w 0x3bc07a80490096 0x154c01087e901ae 0x1064007801b0502 0x2d8c0008005020a) (w 0x59424285791082 0xb423b884d0056 0x8600180170016 0x8401980f901ad)) (q (w 0x5c2428281005a 0x1d9a00bc0010016 0x1d8413180b90026 0x2c3af87250aa6) (w 0x4e39280410916 0x70c253859f0311 0x98c3b3844309c2 0x154c00087610036))) (q (q (w 0x222010c75d0eb6 0x11bc48486bb07fe 0x4140875b0e4a 0x1d9c3af84850042) (w 0x5c00984850036 0xd02001c00b0006 0x4e001871d0002 0x4c00bc1450e45)) (q (w 0x1c3400087090e3a 0x4e00580030e36 0x23b458888f10609 0x10c5b282e3047a) (w 0x8625a8c8902aa 0x21c01982a91211 0x8438b839d0e26 0x1bbc01b86b704c2)))) (q (q (q (w 0x12d401887230052 0x2c00180050026 0x6c1b1883c8027 0x40058485152a) (w 0x4384871d002e 0x2b4a00bc00b0e36 0x364389401b8252 0xcc3a6809d161e)) (q (w 0x6c39180010012 0xf3c47140098e1a 0xd1c1508593098a 0x2438b8adb1212) (w 0x7342ca866916e6 0x210415f82bd0362 0x11642bc884d0cb6 0x141400d872308ee))) (q (q (w 0x4c38c81e5002e 0xc384870d0e36 0xe00580010aa6 0x400e81f700b5) (w 0x318c01a8c108013 0xcc07c80ff07b6 0x2dc00a40098012 0xafc3d982bd00fa)) (q (w 0x13c24582c3001a 0x210402f859f0cfa 0xc0048c630af2 0x2d4417e87268013) (w 0x11bc6528bd1087e 0x1644258a6100a2 0x2400187250002 0x4041e186828027))))) (q (q (q (q (w 0x200442e805514f2 0xeaa00ac0050002 0x1bc03e80771032 0x212c22c800d0c62) (w 0xe8435d80150066 0x4c3ad8a61074a 0xc00487250ec2 0xefc14c8a8a8013)) (q (w 0x11442c040138002 0x4c297830909f6 0x3042009c001077e 0xcc07c83db012a) (w 0x4e00480030026 0xb0c3d9816712f5 0x2400980030002 0xc2c1368952802f))) (q (q (w 0x25e45a6897b1892 0x5ec0a8401b8002 0x166c1618bd10f66 0x1c409480010942) (w 0x5c01980f90852 0x4e00480030026 0x300c535818300c1 0x11bc21f8bd11376)) (q (w 0x24000805905ca 0x5e00980030e4a 0x1904379824502d5 0x1d7c00d8adf0eae) (w 0x18200dc75b0016 0x10fc16e8bd11806 0x1d6c00d82e508de 0x40098725002e)))) (q (q (q (w 0x9a009c0090006 0x4d40aa83ff09ae 0x2fc070802f10f6 0x27dc00980030002) (w 0x1bc47e80be802f 0x5c01980f90852 0x7c05040178006 0x3dc07882c70072)) (q (w 0x15e45b180ff1082 0x1d943b380590066 0x400b87250ebe 0x4c24580030016) (w 0x1e6404180bc802f 0x2fc07082c30f8a 0x2c00980170006 0x329416187488037))) (q (q (w 0xc00d817507fe 0xfa00dc013002e 0x2942dd897f0376 0x1f407c800116c6) (w 0x2fc06180f90852 0xc00d803301f2 0x5f200dc013002e 0x1aec09a81b300d6)) (q (w 0x2b7c3ab839d0c76 0x194200fc443000a 0xffc5a080150032 0x44bc801f02ea) (w 0x1bcc172875b0e4a 0x110c4d482e305da 0x1d7c3b287670eb6 0x2400980170036))))))) (q (q (q (q (q (w 0x26001800b0002 0xd72009c5eb10a1 0x4a00ac02f0476 0xe8c1398c11004a) (w 0x5400584850002 0x121400083a3077e 0x4e00480030016 0x4c028803d0465)) (q (w 0x1400083bf0746 0x4e0058009090a 0x3e407f805d0f79 0xc00480130066) (w 0x1aac3a287608027 0x1643ae80159096 0x42b280130eca 0x45a009c0030012))) (q (q (w 0xbda00bc0f900ba 0x1bcc16380390436 0x208431980f1087e 0x128407f8b63194a) (w 0x1d943b3875d1096 0xd4401980170e4a 0x2c24280010026 0x7d2009c0030012)) (q (w 0xaf403b805d0362 0xb0c00682bf0f7a 0x1d1400e8cb700be 0x362bc88410002) (w 0xcc07c827d022d 0x2c0008b63001a 0x132006c0030012 0x51c562840d09c6)))) (q (q (q (w 0x7416582c70742 0x1c942b280010e8a 0x19f43ae87650ebe 0x1d943ae80150b3e) (w 0x2c0008565001a 0x11a006c0030012 0x6c40cd8a63057e 0x1f4c3d9874900ba)) (q (w 0x21043de874b0f8a 0xb0c01180330af2 0x4c0068477109a 0x2600180090016) (w 0xe4050825b098d 0x66c379813d0366 0x1044007823714f2 0x242435d83ff1096))) (q (q (w 0x1d9c3ad803b08de 0x2d8c00487250eca 0x14009800d0b3e 0x9d400189110006) (w 0x54c242872c8007 0x6840014009808a 0x2e1c0038008801b 0x2600580030002)) (q (w 0x8cc29983c50a5d 0x1445a887e50c4a 0xdc0658a9508e6 0x24133800115ba) (w 0xc0058ca3001a 0x1bc1528b06801f 0x1d345638c0b0712 0x31f414080fd0e3a))))) (q (q (q (w 0x65c002800f090a 0x328c0008b87000e 0x34004826715ba 0x2c001831f0302) (w 0xdc07e80ca800b 0x2c651826715ba 0x328a003c0030012 0x3e005800301fa)) (q (w 0xf84193807b0281 0xd3c00883890766 0x328c6058c990372 0x216c3848b8702ca) (w 0x196c318859708ee 0xc7c2bc861d08b2 0x2b6c0018ca10016 0x9ac08540118012))) (q (w 0x3c38e8ac70022 0x121463e828103ca 0x116432d8005000e 0x4006800904ce) (w 0xc0c0800b15ba 0x400689108003 0x27704ea 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h29 h32 h40 h48 h50 h55 h59 h61 h95 h97 h102 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u114 := (R u102 (R u98 Z1740 98) 102)
  have u38 := (R u102 Z1905 102)
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z983 18),(R u48 Z2224 48),Z3632⟩,⟨(R u23 Z319 23),Z1268,(R Z2513 u50 50),Z3829⟩,⟨Z542,(R Z1547 u96 96),(R u102 Z2799 102),Z3957⟩,⟨Z723,(R u40 Z1959 40),(R (R Z3227 u125 125) u128 128),Z4083⟩⟩,⟨⟨(R u65 Z116 65),Z1069,Z2276,Z3689⟩,⟨Z384,(R u18 Z1306 18),(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨(R u28 Z575 28),Z1746,(R (R Z2938 u59 59) u61 61),Z3979⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 (R u40 Z2028 40) 48),Z3372,Z4119⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1114 82),(R u48 Z2330 48),Z3741⟩,⟨(R u65 Z437 65),(R u32 (R u28 Z1400 28) 32),(R (R Z2699 u100 100) u114 114),Z3907⟩,⟨(R Z639 u29 29),(R u40 (R u34 Z1800 34) 40),(R Z2990 u50 50),Z4008⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,Z3493,Z4158⟩⟩,⟨⟨Z275,(R u32 (R u23 Z1190 23) 32),(R u63 (R u48 Z2392 48) 63),Z3792⟩,⟨Z512,(R Z1498 u125 125),Z2755,Z3930⟩,⟨Z665,(R u102 Z1886 102),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4046⟩,⟨(R u23 Z924 23),Z2174,Z3560,(R u23 Z924 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1000 82),(R u48 Z2230 48),Z3639⟩,⟨Z330,Z1280,(R (R Z2539 u97 97) u114 114),Z3837⟩,⟨Z546,(R u127 (R u95 Z1598 95) 127),Z2872,Z3961⟩,⟨(R Z747 u31 31),(R Z1984 u55 55),Z3318,Z4099⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1077 18),(R Z2297 u61 61),Z3703⟩,⟨(R Z401 u104 104),(R u82 Z1332 82),Z2654,Z3882⟩,⟨(R Z612 u92 92),Z1765,Z2958,(R Z3985 u29 29)⟩,⟨(R u48 Z795 48),Z2064,Z3449,Z4123⟩⟩,⟨⟨(R u1 Z212 1),Z1126,(R u48 Z2341 48),Z3759⟩,⟨(R u65 Z447 65),(R u32 (R u28 Z1411 28) 32),Z2719,Z3915⟩,⟨Z647,(R u40 (R u34 Z1811 34) 40),Z2998,Z4012⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2112 u97 97) u106 106),Z3505,Z4162⟩⟩,⟨⟨Z287,(R u32 Z1200 32),(R u63 Z2399 63),Z3800⟩,⟨Z518,(R u32 Z1514 32),(R (R Z2776 u38 38) u50 50),Z3937⟩,⟨Z695,Z1893,Z3195,(R Z4051 u29 29)⟩,⟨Z941,(R Z2195 u59 59),Z3577,Z941⟩⟩⟩,⟨⟨⟨Z88,(R Z1021 u92 92),(R u48 Z2240 48),Z3649⟩,⟨Z341,Z1286,(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z554,(R u32 (R u28 Z1623 28) 32),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3967⟩,⟨(R u95 Z758 95),(R (R Z2007 u104 104) u119 119),Z3325,Z4108⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1088 18),Z2309,Z3719⟩,⟨(R Z405 u104 104),(R u28 Z1343 28),(R Z2671 u50 50),Z3886⟩,⟨(R Z616 u92 92),Z1789,(R (R Z2964 u123 123) u125 125),Z3994⟩,⟨Z808,Z2076,Z3462,Z4130⟩⟩,⟨⟨(R u65 Z231 65),(R u23 Z1141 23),(R u102 Z2363 102),Z3764⟩,⟨Z455,(R u95 Z1474 95),(R (R Z2726 u55 55) u61 61),Z3919⟩,⟨Z652,Z1867,(R (R Z3017 u106 106) u114 114),Z4016⟩,⟨(R u82 Z902 82),(R u34 Z2122 34),Z3525,Z4166⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z1230 u87 87) u96 96),(R u48 Z2448 48),Z3809⟩,⟨Z525,(R Z1525 u29 29),(R u102 Z2782 102),Z3942⟩,⟨Z704,(R u102 (R u98 Z1936 98) 102),(R (R Z3200 u61 61) u64 64),(R Z4059 u29 29)⟩,⟨Z963,Z2205,Z3603,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1048 u29 29),Z2259,Z3670⟩,⟨(R Z352 u87 87),(R u18 Z1297 18),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z559,(R u34 (R u1 Z1668 1) 34),Z2932,Z3975⟩,⟨(R u32 Z780 32),(R u48 (R u40 Z2016 40) 48),Z3335,Z4112⟩⟩,⟨⟨Z184,(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2682,Z3899⟩,⟨Z620,(R (R Z1793 u97 97) u100 100),Z2972,Z3998⟩,⟨Z830,Z2086,Z3467,Z4154⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2378 u106 106) u112 112),Z3784⟩,⟨Z491,Z1479,(R (R Z2750 u119 119) u125 125),(R Z3924 u29 29)⟩,⟨Z659,(R Z1875 u38 38),(R (R Z3092 u59 59) u64 64),Z4039⟩,⟨(R u82 Z910 82),(R u34 Z2134 34),Z3542,(R u82 Z910 82)⟩⟩,⟨⟨Z315,Z1251,Z2488,Z3817⟩,⟨Z531,Z1535,(R u102 Z2789 102),Z3950⟩,⟨Z719,(R u102 (R u98 Z1949 98) 102),Z3223,(R Z4063 u29 29)⟩,⟨Z970,(R (R Z2219 u111 111) u123 123),Z3617,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u28 (R u18 Z985 18) 28),Z2226,Z3633⟩,⟨(R u23 Z320 23),Z1271,Z2525,Z3830⟩,⟨Z543,(R Z1548 u96 96),(R Z2801 u114 114),Z3958⟩,⟨Z724,(R u40 Z1962 40),(R Z3228 u125 125),Z4091⟩⟩,⟨⟨(R u65 Z117 65),(R Z1070 u87 87),Z2281,Z3691⟩,⟨Z385,(R u82 Z1319 82),Z2647,Z3879⟩,⟨Z598,Z1754,Z2946,Z3980⟩,⟨(R u48 Z790 48),(R u48 (R u40 Z2029 40) 48),Z3384,Z4120⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1115 82),(R u48 Z2332 48),Z3745⟩,⟨(R u65 Z441 65),(R u32 (R u28 Z1401 28) 32),Z2700,Z3912⟩,⟨(R Z643 u29 29),(R u34 Z1801 34),(R Z2991 u50 50),Z4009⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3495,Z4159⟩⟩,⟨⟨(R u102 Z277 102),(R u32 (R u23 Z1191 23) 32),(R u63 Z2394 63),Z3793⟩,⟨Z513,Z1500,Z2757,Z3934⟩,⟨Z670,(R u102 Z1887 102),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4047⟩,⟨(R u23 Z934 23),Z2185,Z3561,(R u23 Z934 23)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1008 82),Z2231,Z3641⟩,⟨Z331,Z1282,Z2594,Z3847⟩,⟨Z547,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2881 u55 55) u64 64),Z3962⟩,⟨(R Z748 u31 31),Z1997,Z3319,Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1081 18),(R Z2299 u61 61),Z3704⟩,⟨(R Z402 u104 104),(R u82 Z1334 82),Z2655,Z3883⟩,⟨Z613,Z1766,(R (R Z2959 u123 123) u125 125),(R Z3986 u29 29)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2065,Z3451,Z4127⟩⟩,⟨⟨(R u1 Z213 1),(R u23 Z1130 23),(R u48 Z2342 48),Z3760⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1412 28) 32),(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z648,(R u34 Z1813 34),Z3004,Z4013⟩,⟨(R u18 Z890 18),(R (R Z2114 u97 97) u106 106),Z3517,Z4163⟩⟩,⟨⟨(R u102 Z288 102),Z1224,(R u63 Z2401 63),Z3801⟩,⟨Z519,(R u32 Z1515 32),(R (R Z2778 u38 38) u50 50),Z3938⟩,⟨Z697,Z1894,Z3197,(R Z4053 u29 29)⟩,⟨Z951,(R Z2196 u59 59),Z3578,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1023,(R u48 Z2241 48),Z3651⟩,⟨Z344,Z1288,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z556,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3969⟩,⟨(R u95 Z767 95),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3327,Z4109⟩⟩,⟨⟨Z139,(R u18 Z1089 18),Z2320,Z3722⟩,⟨Z406,(R u28 Z1344 28),(R Z2673 u50 50),Z3895⟩,⟨(R Z617 u92 92),Z1790,Z2965,Z3995⟩,⟨Z814,Z2077,Z3463,Z4131⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u23 Z1151 23) u31 31) u55 55),(R u102 Z2364 102),Z3765⟩,⟨Z478,(R u95 Z1475 95),Z2736,Z3920⟩,⟨Z653,Z1868,Z3071,(R Z4034 u29 29)⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3536,Z4167⟩⟩,⟨⟨Z309,Z1235,(R u48 (R u40 Z2450 40) 48),Z3810⟩,⟨Z528,Z1532,Z2783,Z3944⟩,⟨Z706,(R u102 (R u98 Z1937 98) 102),(R (R Z3201 u61 61) u64 64),(R Z4060 u29 29)⟩,⟨(R Z964 u87 87),Z2211,Z3613,(R Z964 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1057,(R (R (R Z2270 u100 100) u106 106) u112 112),Z3680⟩,⟨Z353,(R u28 (R u18 Z1299 18) 28),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨Z560,(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u61 61),Z3976⟩,⟨(R u48 Z781 48),(R u48 (R u40 Z2019 40) 48),Z3337,Z4113⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨(R u1 Z423 1),(R (R Z1391 u92 92) u123 123),Z2691,Z3901⟩,⟨Z622,(R (R Z1794 u97 97) u100 100),Z2977,Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z2088,Z3488,Z4155⟩⟩,⟨⟨(R u65 Z239 65),Z1182,(R u63 (R u48 Z2385 48) 63),Z3787⟩,⟨Z497,(R u95 Z1484 95),(R Z2751 u125 125),Z3926⟩,⟨Z660,(R u102 Z1880 102),Z3111,Z4040⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2137 34),Z3543,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u23 Z316 23),(R Z1256 u29 29),Z2499,Z3823⟩,⟨Z532,Z1536,(R u102 Z2793 102),Z3951⟩,⟨Z720,(R u102 (R u98 Z1950 98) 102),(R (R Z3224 u125 125) u128 128),(R Z4064 u29 29)⟩,⟨(R u28 (R u18 Z972 18) 28),(R (R Z2221 u111 111) u123 123),Z3618,(R u28 (R u18 Z972 18) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z997 82),(R u48 Z2228 48),Z3635⟩,⟨Z322,Z1274,(R (R Z2537 u97 97) u114 114),Z3831⟩,⟨Z544,(R u127 (R u95 Z1592 95) 127),Z2859,Z3959⟩,⟨Z726,(R u40 Z1965 40),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z118 65),(R Z1072 u87 87),Z2283,Z3692⟩,⟨Z387,(R u82 Z1323 82),Z2652,Z3880⟩,⟨Z604,Z1763,Z2947,Z3983⟩,⟨(R u48 Z792 48),(R u48 (R u40 Z2031 40) 48),Z3417,Z4121⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1119 82),(R u48 Z2333 48),Z3756⟩,⟨(R u65 Z443 65),(R u32 (R u28 Z1406 28) 32),Z2706,Z3913⟩,⟨Z645,(R u34 Z1802 34),Z2992,Z4010⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,Z3496,Z4160⟩⟩,⟨⟨(R u102 Z282 102),(R u32 Z1196 32),(R u63 Z2396 63),Z3794⟩,⟨Z515,(R u32 Z1512 32),Z2762,Z3935⟩,⟨Z671,(R u102 Z1888 102),Z3177,Z4048⟩,⟨(R u23 Z935 23),(R Z2191 u59 59),Z3574,(R u23 Z935 23)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1009 82),(R u48 Z2235 48),Z3642⟩,⟨Z333,Z1283,Z2610,Z3848⟩,⟨Z548,(R u32 (R u28 Z1617 28) 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3964⟩,⟨(R Z749 u31 31),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3321,Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),(R Z2300 u61 61),Z3706⟩,⟨(R Z403 u104 104),(R Z1337 u92 92),Z2665,Z3884⟩,⟨(R Z614 u92 92),Z1768,(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u48 (R u32 Z797 32) 48),Z2067,Z3456,Z4128⟩⟩,⟨⟨(R u65 Z221 65),(R u23 Z1132 23),(R u48 Z2345 48),Z3762⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1413 28) 32),(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨Z650,Z1852,(R (R Z3015 u106 106) u114 114),Z4014⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),(R (R Z2115 u97 97) u106 106),Z3521,Z4164⟩⟩,⟨⟨(R u102 Z293 102),Z1227,(R u63 Z2402 63),Z3803⟩,⟨Z522,(R u32 Z1516 32),(R (R Z2779 u38 38) u50 50),Z3939⟩,⟨Z701,Z1898,(R (R Z3198 u61 61) u64 64),(R Z4054 u29 29)⟩,⟨Z952,Z2198,Z3579,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u23 Z1027 23),(R u48 Z2242 48),Z3661⟩,⟨(R Z347 u87 87),(R u28 (R u18 Z1290 18) 28),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨Z557,(R u34 (R u1 Z1663 1) 34),(R (R Z2911 u104 104) u128 128),Z3970⟩,⟨(R Z772 u111 111),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3328,Z4110⟩⟩,⟨⟨Z172,(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3724⟩,⟨(R u1 Z417 1),(R u28 Z1349 28),Z2678,Z3896⟩,⟨Z618,Z1791,Z2966,Z3996⟩,⟨(R (R Z826 u96 96) u112 112),Z2080,Z3464,Z4132⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2365,Z3773⟩,⟨(R Z483 u2 2),(R u95 Z1476 95),(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨Z654,Z1872,(R u28 Z3087 28),Z4036⟩,⟨(R u82 Z906 82),(R u34 Z2131 34),Z3539,(R u82 Z906 82)⟩⟩,⟨⟨(R u23 Z310 23),Z1239,(R u48 (R u40 Z2453 40) 48),Z3813⟩,⟨Z529,Z1533,(R u102 Z2787 102),(R Z3945 u29 29)⟩,⟨Z716,(R u102 (R u98 Z1938 98) 102),Z3221,(R Z4061 u29 29)⟩,⟨(R Z965 u87 87),(R (R Z2217 u111 111) u123 123),Z3614,(R Z965 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1058,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3684⟩,⟨Z380,(R u28 (R u18 Z1302 18) 28),(R Z2644 u123 123),Z3873⟩,⟨Z564,(R u34 Z1720 34),(R (R Z2934 u59 59) u61 61),Z3977⟩,⟨(R u48 Z784 48),(R u48 (R u40 Z2020 40) 48),Z3339,Z4114⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3738⟩,⟨(R u1 Z424 1),(R u32 (R u28 Z1395 28) 32),(R (R Z2696 u100 100) u114 114),(R Z3902 u29 29)⟩,⟨Z631,(R (R Z1795 u97 97) u100 100),Z2978,Z4006⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,Z3489,Z4156⟩⟩,⟨⟨Z244,(R u32 (R u23 Z1184 23) 32),(R u63 (R u48 Z2388 48) 63),Z3789⟩,⟨(R (R Z509 u66 66) u106 106),(R u95 Z1485 95),(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨Z663,(R u102 Z1881 102),(R (R Z3118 u123 123) u128 128),Z4044⟩,⟨Z917,Z2170,Z3553,Z917⟩⟩,⟨⟨(R u23 Z317 23),(R Z1260 u29 29),(R Z2511 u50 50),Z3826⟩,⟨Z539,Z1545,Z2794,Z3955⟩,⟨Z721,(R (R u102 Z1955 102) u104 104),(R (R Z3225 u125 125) u128 128),Z4079⟩,⟨(R u18 Z974 18),(R (R Z2222 u111 111) u123 123),Z3619,(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z999 82),(R u48 Z2229 48),Z3637⟩,⟨Z328,Z1277,(R (R Z2538 u97 97) u114 114),Z3835⟩,⟨Z545,(R u127 (R u95 Z1595 95) 127),(R u40 Z2871 40),Z3960⟩,⟨Z735,Z1971,Z3317,Z4097⟩⟩,⟨⟨(R u65 Z125 65),Z1076,Z2294,Z3697⟩,⟨Z400,(R u82 Z1331 82),Z2653,Z3881⟩,⟨Z606,Z1764,Z2948,Z3984⟩,⟨(R u48 (R u32 Z793 32) 48),(R u40 (R Z2034 u38 38) 40),Z3445,Z4122⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1120 82),Z2339,Z3758⟩,⟨(R u65 Z446 65),(R u32 (R u28 Z1407 28) 32),Z2710,Z3914⟩,⟨Z646,(R u40 (R u34 Z1810 34) 40),Z2995,Z4011⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2111 u97 97) u106 106),Z3498,Z4161⟩⟩,⟨⟨(R u102 Z283 102),(R u32 Z1197 32),(R u63 Z2398 63),Z3799⟩,⟨Z517,(R u32 Z1513 32),Z2768,Z3936⟩,⟨Z694,Z1892,Z3194,Z4049⟩,⟨(R u23 Z936 23),(R Z2193 u59 59),Z3575,(R u23 Z936 23)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1012 82),(R u48 Z2236 48),Z3644⟩,⟨Z335,Z1285,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z551,(R u32 (R u28 Z1618 28) 32),(R (R Z2907 u119 119) u128 128),(R Z3965 u29 29)⟩,⟨(R Z750 u31 31),(R (R Z2006 u104 104) u111 111),Z3323,Z4104⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1087 18),(R Z2302 u61 61),Z3716⟩,⟨(R Z404 u104 104),Z1341,(R Z2670 u50 50),Z3885⟩,⟨(R Z615 u92 92),Z1769,(R (R Z2961 u123 123) u125 125),Z3993⟩,⟨Z805,Z2074,Z3460,Z4129⟩⟩,⟨⟨(R u65 Z226 65),(R u23 Z1135 23),(R Z2354 u38 38),Z3763⟩,⟨(R u65 Z452 65),(R u28 Z1418 28),(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨Z651,Z1866,(R (R Z3016 u106 106) u114 114),Z4015⟩,⟨(R u82 Z901 82),(R u34 Z2119 34),Z3524,Z4165⟩⟩,⟨⟨Z300,(R (R Z1229 u87 87) u96 96),(R u48 (R u40 Z2446 40) 48),Z3806⟩,⟨Z524,Z1520,Z2781,Z3940⟩,⟨Z702,(R Z1904 u97 97),(R (R Z3199 u61 61) u64 64),(R Z4055 u29 29)⟩,⟨Z953,Z2200,Z3582,Z953⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u23 Z1039 23),Z2247,Z3665⟩,⟨(R Z349 u87 87),(R u18 Z1293 18),Z2623,Z3861⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),Z2912,Z3971⟩,⟨Z777,(R (R Z2010 u111 111) u119 119),Z3333,Z4111⟩⟩,⟨⟨Z175,(R u18 Z1095 18),(R Z2324 u111 111),Z3726⟩,⟨(R u1 Z420 1),Z1355,Z2680,Z3897⟩,⟨Z619,Z1792,Z2971,Z3997⟩,⟨(R (R Z828 u96 96) u112 112),Z2083,Z3465,Z4153⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u23 Z1154 23) u31 31) u55 55),(R u102 Z2375 102),Z3774⟩,⟨Z486,Z1478,(R (R Z2748 u119 119) u125 125),Z3923⟩,⟨Z657,(R Z1874 u38 38),(R u28 Z3091 28),Z4038⟩,⟨(R u82 Z907 82),(R u34 Z2132 34),Z3540,(R u82 Z907 82)⟩⟩,⟨⟨(R u23 Z314 23),Z1245,(R (R u48 Z2458 48) u64 64),Z3816⟩,⟨Z530,Z1534,Z2788,Z3949⟩,⟨Z718,(R u102 (R u98 Z1948 98) 102),Z3222,(R Z4062 u29 29)⟩,⟨(R Z966 u87 87),(R Z2218 u111 111),Z3615,(R Z966 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1059,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3686⟩,⟨Z382,(R u28 (R u18 Z1303 18) 28),(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨Z565,(R (R (R u34 (R Z1729 u2 2) 34) u38 38) u50 50),(R (R Z2935 u59 59) u61 61),Z3978⟩,⟨(R u32 Z785 32),(R u40 Z2021 40),Z3341,Z4118⟩⟩,⟨⟨Z194,(R u82 Z1113 82),Z2329,Z3739⟩,⟨(R u1 Z426 1),(R u32 (R u28 Z1399 28) 32),(R (R Z2697 u100 100) u114 114),Z3906⟩,⟨Z633,(R (R Z1796 u97 97) u100 100),(R Z2989 u50 50),Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),Z2102,Z3491,Z4157⟩⟩,⟨⟨(R (R Z270 u2 2) u38 38),(R u32 (R u23 Z1187 23) 32),(R u63 (R u48 Z2390 48) 63),Z3791⟩,⟨(R (R Z510 u66 66) u106 106),(R u95 Z1487 95),Z2753,Z3929⟩,⟨Z664,(R u102 Z1882 102),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4045⟩,⟨(R u23 Z922 23),Z2172,Z3559,(R u23 Z922 23)⟩⟩,⟨⟨Z318,Z1265,(R Z2512 u50 50),Z3827⟩,⟨Z541,Z1546,(R u102 Z2795 102),Z3956⟩,⟨Z722,Z1958,(R (R Z3226 u125 125) u128 128),Z4081⟩,⟨(R u28 (R u18 Z981 18) 28),Z2223,Z3620,(R u28 (R u18 Z981 18) 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
