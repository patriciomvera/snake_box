import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2565332 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 4094074931) (lf 194621209362531) (lf 17314168838)) (node (lf 30238650343447) (lf 47834057990151) (lf 16443662549) (lf 30238650343447)) (node (lf 18144022454287) (lf 114363102478534) (lf 3522871) (lf 18144022454287)) (node (lf 32438747488267) (lf 1777753) (lf 3219847) (lf 32438747488267))) (node (node (lf 1171471) (lf 1396146674501730326) (lf 127008761233574) (lf 1171471)) (node (lf 14429905047) (lf 14027399367) (lf 3162371) (lf 14429905047)) (node (lf 2214846489) (lf 114912858316945) (lf 3457359) (lf 2214846489)) (node (lf 7315234859) (lf 51133398278171) (lf 86871619387416) (lf 7315234859))) (node (node (lf 95668115996815) (lf 1414163272303001642) (lf 129207784521898) (lf 95668115996815)) (node (lf 32437539397643) (lf 120410416455883) (lf 3490065) (lf 32437539397643)) (node (lf 12081004712) (lf 14698602707) (lf 3514795) (lf 12081004712)) (node (lf 1360113478899384334) (lf 6241869901) (lf 117658348077086) (lf 1360113478899384334))) (node (node (lf 1269909) (lf 103916399599773) (lf 64329148555315) (lf 1269909)) (node (lf 981886983952629915) (lf 15906480331) (lf 3326245) (lf 981886983952629915)) (node (lf 1384489) (lf 9003002018649834406036) (lf 3482023) (lf 1384489)) (node (lf 1466419) (lf 778271) (lf 1785946) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 12685058227) (lf 16242229475) (lf 2617434119)) (node (lf 47830836371463) (lf 118211393167559) (lf 206715971502136) (lf 47830836371463)) (node (lf 10551960966121102983182) (lf 113813011087502) (lf 3547567) (lf 10551960966121102983182)) (node (lf 10994520702001000833034) (lf 729175) (lf 3408255) (lf 10994520702001000833034))) (node (node (lf 43432789794827) (lf 101167352135830) (lf 860233) (lf 43432789794827)) (node (lf 84628054252200188107210760) (lf 14564335817) (lf 3260675) (lf 84628054252200188107210760)) (node (lf 2214797329) (lf 1728595) (lf 3359063) (lf 2214797329)) (node (lf 12684992683) (lf 12765570287955625000986) (lf 117657945423896) (lf 12684992683))) (node (node (lf 1187857) (lf 103916399583387) (lf 1639370194860736556) (lf 1187857)) (node (lf 50031738740763) (lf 119860593524939) (lf 3359007) (lf 50031738740763)) (node (lf 30239724199943) (lf 5973385299) (lf 3342691) (lf 30239724199943)) (node (lf 96768768688294) (lf 12839352759550854397980) (lf 133051511095326) (lf 96768768688294))) (node (node (lf 1466519) (lf 12684992669) (lf 1666395641519685682) (lf 1466519)) (node (lf 51129237069837) (lf 14027432077) (lf 3326251) (lf 51129237069837)) (node (lf 11879653543) (lf 12617996333166656897094) (lf 3424627) (lf 11879653543)) (node (lf 63225878470707) (lf 6376054863) (lf 117661569302606) (lf 63225878470707)))) (node (node (node (lf 110511187435657) (lf 16443187381) (lf 1612345848116297766) (lf 110511187435657)) (node (lf 10671562903) (lf 117661570236615) (lf 2007261) (lf 10671562903)) (node (lf 87971601793174) (lf 5436465225) (lf 3293509) (lf 87971601793174)) (node (lf 129204361732267) (lf 729173) (lf 3539327) (lf 129204361732267))) (node (node (lf 43433863536647) (lf 3825655861) (lf 1630362445917470762) (lf 43433863536647)) (node (lf 7969714099905612644488) (lf 1663051) (lf 3350935) (lf 7969714099905612644488)) (node (lf 88521357598865) (lf 63228026216531) (lf 3539287) (lf 88521357598865)) (node (lf 15906250925) (lf 120960977617098) (lf 113260167282716) (lf 15906250925))) (node (node (lf 114908697059465) (lf 103366643761306) (lf 7315726417) (lf 114908697059465)) (node (lf 120407194837147) (lf 1679437) (lf 3490079) (lf 120407194837147)) (node (lf 10847144912192706764806) (lf 6241820693) (lf 3506535) (lf 10847144912192706764806)) (node (lf 1450033) (lf 121510733389981) (lf 113261912113206) (lf 1450033))) (node (node (lf 1728691) (lf 1745097) (lf 134156727894226) (lf 1728691)) (node (lf 6936696433977169445004) (lf 44535523106831) (lf 3506479) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 119311441748167) (lf 3342709) (lf 12416589993)) (node (lf 133602945179827) (lf 6241787937) (lf 128658296356966) (lf 133602945179827)))) (node (node (node (lf 5033385995) (lf 31339772796951) (lf 127008828350631) (lf 5033385995)) (node (lf 118208171548823) (lf 5973286983) (lf 1810621) (lf 118208171548823)) (node (lf 1318945) (lf 5436465169) (lf 3342663) (lf 1318945)) (node (lf 128654538801323) (lf 119311441666201) (lf 102264245534736) (lf 128654538801323))) (node (node (lf 96217938927759) (lf 101717107875993) (lf 129207851638955) (lf 96217938927759)) (node (lf 1269787) (lf 50033081278475) (lf 3547567) (lf 1269787)) (node (lf 160532187676712) (lf 14430150867) (lf 3318163) (lf 160532187676712)) (node (lf 26941189316623) (lf 990912328639266970) (lf 128653330300956) (lf 26941189316623))) (node (node (lf 7674638256168252850316) (lf 33539064504349) (lf 202317388120112) (lf 7674638256168252850316)) (node (lf 12550660251) (lf 7315529805) (lf 3178789) (lf 12550660251)) (node (lf 127005875364007) (lf 14832836821) (lf 3244397) (lf 127005875364007)) (node (lf 97318524526737) (lf 995415378645057692) (lf 128655075131446) (lf 97318524526737))) (node (node (lf 99516339658901) (lf 47834058006599) (lf 2007157) (lf 99516339658901)) (node (lf 8117414155484147122316) (lf 12322848423588720590862) (lf 3309875) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 118761685926038) (lf 3449251) (lf 15637749897)) (node (lf 133603213631667) (lf 1585318751787155488) (lf 133603213631667) (lf 133603213631667))))) (node (node (node (node (lf 1543626759) (lf 7852204085) (lf 194621209395299) (lf 1543626759)) (node (lf 47830836387863) (lf 56630687883271) (lf 16443662517) (lf 47830836387863)) (node (lf 18144022421519) (lf 936862535504150670) (lf 3391803) (lf 18144022421519)) (node (lf 58827831894059) (lf 5973401685) (lf 3416479) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 1396146124410372118) (lf 1908841) (lf 25840603766799)) (node (lf 118209782210711) (lf 14564270279) (lf 3187075) (lf 118209782210711)) (node (lf 2214846481) (lf 114912858284177) (lf 3490127) (lf 2214846481)) (node (lf 4094042157) (lf 51133398212635) (lf 100065759117336) (lf 4094042157))) (node (node (lf 113260302041231) (lf 1414163272303001626) (lf 1941613) (lf 113260302041231)) (node (lf 50031738724379) (lf 129206509478091) (lf 3162391) (lf 50031738724379)) (node (lf 1368103) (lf 16309215443) (lf 3539297) (lf 1368103)) (node (lf 1360112928808026126) (lf 6241869853) (lf 119857371365406) (lf 1360112928808026126))) (node (node (lf 1466517) (lf 12685107373) (lf 64329148424243) (lf 1466517)) (node (lf 1286173) (lf 13758980237) (lf 3162407) (lf 1286173)) (node (lf 3288670247) (lf 1761367) (lf 3506545) (lf 3288670247)) (node (lf 32439284441139) (lf 6376087639) (lf 1884262) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 16242262243) (lf 4764917767)) (node (lf 47832447049751) (lf 127007486189767) (lf 206715971371064) (lf 47832447049751)) (node (lf 10551960966121102950414) (lf 1712209) (lf 3178821) (lf 10551960966121102950414)) (node (lf 10994736874783114616842) (lf 5973401625) (lf 3441023) (lf 10994736874783114616842))) (node (node (lf 43433863536651) (lf 101167352037526) (lf 15638003880) (lf 43433863536651)) (node (lf 101715631349909) (lf 15638077641) (lf 3285391) (lf 101715631349909)) (node (lf 10625473221738958618640) (lf 50033618231379) (lf 3408215) (lf 10625473221738958618640)) (node (lf 11611234445) (lf 12765570287955624935450) (lf 126454038577176) (lf 11611234445))) (node (node (lf 82209907429036952849072140) (lf 102816351084699) (lf 15906726093) (lf 82209907429036952849072140)) (node (lf 50031738707979) (lf 128656686547147) (lf 3408159) (lf 50031738707979)) (node (lf 56628540203047) (lf 6241820755) (lf 3359079) (lf 56628540203047)) (node (lf 96768768688270) (lf 14832853205) (lf 1425454) (lf 96768768688270))) (node (node (lf 1728663) (lf 630857) (lf 1666395090623021106) (lf 1728663)) (node (lf 51131384569883) (lf 15906611405) (lf 3359023) (lf 51131384569883)) (node (lf 12416524455) (lf 12617996333166656897046) (lf 3506547) (lf 12416524455)) (node (lf 1378164161762459699) (lf 6376054815) (lf 119860592590926) (lf 1378164161762459699)))) (node (node (node (lf 1812062219) (lf 12685058197) (lf 1612345848116068390) (lf 1812062219)) (node (lf 12282175639) (lf 126457663258823) (lf 2007229) (lf 12282175639)) (node (lf 87971601793166) (lf 5436465225) (lf 3342661) (lf 87971601793166)) (node (lf 129205167038635) (lf 729161) (lf 83572547584016) (lf 129205167038635))) (node (node (lf 43433863667727) (lf 3825655849) (lf 1630362445917274154) (lf 43433863667727)) (node (lf 7969822186296669536392) (lf 50033081294923) (lf 3449251) (lf 7969822186296669536392)) (node (lf 88521223381137) (lf 1522279351986061395) (lf 3391835) (lf 88521223381137)) (node (lf 15906349229) (lf 990912328639266970) (lf 117658213859356) (lf 15906349229))) (node (node (lf 97317584773263) (lf 846779546229620890) (lf 7315726385) (lf 97317584773263)) (node (lf 12550643867) (lf 5436448843) (lf 3522847) (lf 12550643867)) (node (lf 100617059377319) (lf 14564368595) (lf 3539303) (lf 100617059377319)) (node (lf 3288719405) (lf 14832853149) (lf 117659958689846) (lf 3288719405))) (node (node (lf 945853788618670228) (lf 1745101) (lf 134156727894194) (lf 945853788618670228)) (node (lf 8117288054694580748428) (lf 43435743043599) (lf 3522863) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 119311441649815) (lf 3252619) (lf 11879653513)) (node (lf 12550840499) (lf 1585318752055656528) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 5033517067) (lf 30239992635415) (lf 127558852821190) (lf 5033517067)) (node (lf 118209782161559) (lf 5973352521) (lf 15906611389) (lf 118209782161559)) (node (lf 18144022470681) (lf 663629) (lf 3342667) (lf 18144022470681)) (node (lf 128655344107691) (lf 119311374647496) (lf 1179664) (lf 128655344107691))) (node (node (lf 113810124972175) (lf 101716906541208) (lf 129758144512202) (lf 113810124972175)) (node (lf 17044376608779) (lf 58829174300683) (lf 3383707) (lf 17044376608779)) (node (lf 1417385) (lf 14698586323) (lf 3375457) (lf 1417385)) (node (lf 25841409253391) (lf 120410617757850) (lf 100066161770526) (lf 25841409253391))) (node (node (lf 7674638256168252850312) (lf 33539064438813) (lf 202317387923504) (lf 7674638256168252850312)) (node (lf 14698143899) (lf 7315628109) (lf 3227941) (lf 14698143899)) (node (lf 100067236446375) (lf 16443449557) (lf 3285391) (lf 100067236446375)) (node (lf 97318524493969) (lf 778331) (lf 1523770) (lf 97318524493969))) (node (node (lf 117108525703317) (lf 56630151028807) (lf 7852679253) (lf 117108525703317)) (node (lf 8117414157133615890572) (lf 12322848423038629232654) (lf 3359031) (lf 8117414157133615890572)) (node (lf 1400875) (lf 972895731106496662) (lf 3506553) (lf 1400875)) (node (lf 16308953267) (lf 1859683) (lf 16308953267) (lf 16308953267))))) (node (node (node (node (lf 2617368583) (lf 7852236853) (lf 133606435250403) (lf 2617368583)) (node (lf 47832447000599) (lf 12027664488512367419398) (lf 134706416484532) (lf 47832447000599)) (node (lf 17044242358287) (lf 114363102478478) (lf 3522875) (lf 17044242358287)) (node (lf 58827026554891) (lf 5973401685) (lf 3359103) (lf 58827026554891))) (node (node (lf 43433863553039) (lf 828762948696850582) (lf 860263) (lf 43433863553039)) (node (lf 1253401) (lf 15638012103) (lf 3195139) (lf 1253401)) (node (lf 2214830105) (lf 114912791199944) (lf 3539279) (lf 2214830105)) (node (lf 7315267629) (lf 50033349713947) (lf 1245208) (lf 7315267629))) (node (node (lf 113261375783055) (lf 1414163272302936090) (lf 7315742797) (lf 113261375783055)) (node (lf 32437673615371) (lf 129207314784459) (lf 3277079) (lf 32437673615371)) (node (lf 30239724216359) (lf 16309248211) (lf 3162467) (lf 30239724216359)) (node (lf 97318524477583) (lf 6241820701) (lf 126454441230366) (lf 97318524477583))) (node (node (lf 1728661) (lf 12685107357) (lf 63228563054643) (lf 1728661)) (node (lf 33537319477275) (lf 14832771277) (lf 3211559) (lf 33537319477275)) (node (lf 3825541159) (lf 48934106587159) (lf 3539313) (lf 3825541159)) (node (lf 63225610018867) (lf 6376087631) (lf 1917034) (lf 63225610018867)))) (node (node (node (lf 4765048839) (lf 12685090997) (lf 1892455) (lf 4765048839)) (node (lf 47832446984199) (lf 127008023060679) (lf 206715166064696) (lf 47832446984199)) (node (lf 10551960965571011592206) (lf 5436465229) (lf 3195205) (lf 10551960965571011592206)) (node (lf 10994736881380184383498) (lf 5973401673) (lf 3473791) (lf 10994736881380184383498))) (node (node (lf 25840603750407) (lf 100617260679318) (lf 1925227) (lf 25840603750407)) (node (lf 119307817394325) (lf 15638143177) (lf 3293443) (lf 119307817394325)) (node (lf 88521357631641) (lf 63227757764691) (lf 3424599) (lf 88521357631641)) (node (lf 15906218155) (lf 12765570287405265141786) (lf 86871887822876) (lf 15906218155))) (node (node (lf 97316511015053) (lf 103366643826858) (lf 15906726061) (lf 97316511015053)) (node (lf 10671595675) (lf 128657491853515) (lf 3440927) (lf 10671595675)) (node (lf 56628540137479) (lf 7852433491) (lf 3424615) (lf 56628540137479)) (node (lf 96768768655502) (lf 121510733455517) (lf 102266795671606) (lf 96768768655502))) (node (node (lf 1466523) (lf 178126521466952) (lf 134706483716307) (lf 1466523)) (node (lf 51131384602653) (lf 8707854109071898132620) (lf 3440943) (lf 51131384602653)) (node (lf 11342766217) (lf 12617996333166656798742) (lf 3539315) (lf 11342766217)) (node (lf 1378164162030895155) (lf 6375989279) (lf 128656685744206) (lf 1378164162030895155)))) (node (node (node (lf 5033287691) (lf 1499191) (lf 1612345298024710182) (lf 5033287691)) (node (lf 14429659287) (lf 126458200129735) (lf 1941725) (lf 14429659287)) (node (lf 87971601760398) (lf 663631) (lf 3162439) (lf 87971601760398)) (node (lf 129205167055019) (lf 729113) (lf 86871082516496) (lf 129205167055019))) (node (node (lf 81605370651179753903570950) (lf 3825655833) (lf 1630361895557480490) (lf 81605370651179753903570950)) (node (lf 7969822190145161576584) (lf 58829174317131) (lf 3482023) (lf 7969822190145161576584)) (node (lf 88521290514576) (lf 120410953392339) (lf 3490139) (lf 88521290514576)) (node (lf 1433647) (lf 120960977617050) (lf 119857237147676) (lf 1433647))) (node (node (lf 114908697043081) (lf 102816283967642) (lf 7047094321) (lf 114908697043081)) (node (lf 14698127515) (lf 6241755211) (lf 3178785) (lf 14698127515)) (node (lf 127005338443943) (lf 14832804051) (lf 3391851) (lf 127005338443943)) (node (lf 3288719401) (lf 14832803997) (lf 119858981978166) (lf 3288719401))) (node (node (lf 10537345173) (lf 14228750536) (lf 134156727763122) (lf 10537345173)) (node (lf 8117414157133615939732) (lf 12322848423588720623686) (lf 3162419) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 118761685926086) (lf 3375481) (lf 15637815465)) (node (lf 16308936883) (lf 1585318752055656480) (lf 16308936883) (lf 16308936883)))) (node (node (node (lf 95118293082253) (lf 1396146674501828646) (lf 127558852821158) (lf 95118293082253)) (node (lf 12282224791) (lf 7047094345) (lf 134156258083004) (lf 12282224791)) (node (lf 2214846493) (lf 663625) (lf 3359055) (lf 2214846493)) (node (lf 3288703019) (lf 119311240331416) (lf 126453501706256) (lf 3288703019))) (node (node (lf 113811198713999) (lf 1531963) (lf 129758144512170) (lf 113811198713999)) (node (lf 32437673631771) (lf 58829979607051) (lf 3211535) (lf 32437673631771)) (node (lf 1482921) (lf 16309199059) (lf 3440993) (lf 1482921)) (node (lf 1360113478899417126) (lf 1810525) (lf 1294366) (lf 1360113478899417126))) (node (node (lf 7674638256168252833928) (lf 103916399665309) (lf 202317119488048) (lf 7674638256168252833928)) (node (lf 120409073901723) (lf 14027432139) (lf 3260709) (lf 120409073901723)) (node (lf 126455515512999) (lf 14564368533) (lf 3375473) (lf 126455515512999)) (node (lf 97318457409704) (lf 778327) (lf 1687630) (lf 97318457409704))) (node (node (lf 954862087519273109) (lf 56630687899719) (lf 7852679221) (lf 954862087519273109)) (node (lf 1302559) (lf 114912858300615) (lf 3424567) (lf 1302559)) (node (lf 32438747504683) (lf 118761685827734) (lf 3539321) (lf 32438747504683)) (node (lf 16308986035) (lf 63229100089443) (lf 16308986035) (lf 16308986035))))) (node (node (node (node (lf 4764852231) (lf 12416622771) (lf 15705358563) (lf 4764852231)) (node (lf 30238650327047) (lf 12027736546106405347334) (lf 206715971502168) (lf 30238650327047)) (node (lf 10551960966121102983190) (lf 114363102445710) (lf 3350935) (lf 10551960966121102983190)) (node (lf 58827831861259) (lf 5973401673) (lf 3383707) (lf 58827831861259))) (node (node (lf 25840603750411) (lf 101167352135846) (lf 7047274537) (lf 25840603750411)) (node (lf 84628054252200188107210772) (lf 13490512009) (lf 3227907) (lf 84628054252200188107210772)) (node (lf 2214830097) (lf 114912656949392) (lf 3293523) (lf 2214830097)) (node (lf 11879686315) (lf 12765570287955625001034) (lf 113259898847256) (lf 11879686315))) (node (node (lf 113261375897743) (lf 1414162721943142426) (lf 7315742765) (lf 113261375897743)) (node (lf 50029859659787) (lf 129207314800843) (lf 3522841) (lf 50029859659787)) (node (lf 56628540153895) (lf 1744981) (lf 3309923) (lf 56628540153895)) (node (lf 96218744414351) (lf 6241755165) (lf 128653464518686) (lf 96218744414351))) (node (node (lf 1269911) (lf 12685058205) (lf 1666395641519816754) (lf 1269911)) (node (lf 51129505521691) (lf 15906513101) (lf 3309867) (lf 51129505521691)) (node (lf 3825606697) (lf 48934106488855) (lf 3391859) (lf 3825606697)) (node (lf 63225878454323) (lf 6376087583) (lf 1982578) (lf 63225878454323)))) (node (node (node (lf 92919001391241) (lf 12416622741) (lf 1612345848116297798) (lf 92919001391241)) (node (lf 10256777044238889312262) (lf 127008023109831) (lf 2007277) (lf 10256777044238889312262)) (node (lf 720663361889681550) (lf 5436465229) (lf 3227973) (lf 720663361889681550)) (node (lf 102816082665643) (lf 5973401625) (lf 3506559) (lf 102816082665643))) (node (node (lf 43432789794823) (lf 1515577) (lf 1630362445917470794) (lf 43432789794823)) (node (lf 6789122479188201341064) (lf 15638012041) (lf 3326211) (lf 6789122479188201341064)) (node (lf 88521357631633) (lf 63228026200147) (lf 3490135) (lf 88521357631633)) (node (lf 12685025453) (lf 121510733439179) (lf 1277980) (lf 12685025453))) (node (node (lf 114908697059469) (lf 103366643826842) (lf 130307833036972) (lf 114908697059469)) (node (lf 102815008792731) (lf 128657491869899) (lf 3473695) (lf 102815008792731)) (node (lf 10847144907794660253702) (lf 7852499029) (lf 3457383) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 14832853197) (lf 1490998) (lf 96218677297294))) (node (node (lf 1728667) (lf 1679561) (lf 134706483585203) (lf 1728667)) (node (lf 103914654638229) (lf 1695823) (lf 3457327) (lf 103914654638229)) (node (lf 15637749927) (lf 12617996332616565440534) (lf 3309941) (lf 15637749927)) (node (lf 12282405043) (lf 6241853473) (lf 119861129461846) (lf 12282405043)))) (node (node (node (lf 2885902347) (lf 31339772796967) (lf 128108608643271) (lf 2885902347)) (node (lf 100615985504407) (lf 5436416071) (lf 1941693) (lf 100615985504407)) (node (lf 87421510402190) (lf 5436465169) (lf 3211591) (lf 87421510402190)) (node (lf 102266259734699) (lf 119311441764505) (lf 100065222246416) (lf 102266259734699))) (node (node (lf 81605370723237347941498886) (lf 101717107974297) (lf 130307900137643) (lf 81605370723237347941498886)) (node (lf 7969822190145161560200) (lf 58829979639883) (lf 3514795) (lf 7969822190145161560200)) (node (lf 88521156264080) (lf 133605092925651) (lf 3244381) (lf 88521156264080)) (node (lf 26941189349391) (lf 120960977551514) (lf 126454307012636) (lf 26941189349391))) (node (node (lf 7674566190327676371080) (lf 1548349) (lf 202317388120144) (lf 7674566190327676371080)) (node (lf 120409073885339) (lf 6241787981) (lf 3244321) (lf 120409073885339)) (node (lf 127005875314855) (lf 16443416787) (lf 3457387) (lf 127005875314855)) (node (lf 3288719377) (lf 14832738461) (lf 126456051843126) (lf 3288719377))) (node (node (lf 14295441557) (lf 1630279) (lf 133605831098546) (lf 14295441557)) (node (lf 8117414157133615939724) (lf 12322848423588720623630) (lf 3277107) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 972895731106496662) (lf 3424633) (lf 15637881001)) (node (lf 12550856883) (lf 1585318752055590944) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 112710479126669) (lf 1396146674501828630) (lf 127558852591782) (lf 112710479126669)) (node (lf 14429708439) (lf 5436416009) (lf 3129438) (lf 14429708439)) (node (lf 18144022437905) (lf 663569) (lf 3440975) (lf 18144022437905)) (node (lf 4094009387) (lf 1794139) (lf 128652524994576) (lf 4094009387))) (node (node (lf 113811198828687) (lf 32439015923739) (lf 129758144315562) (lf 113811198828687)) (node (lf 50029859676187) (lf 12175328513094859710474) (lf 3244303) (lf 50029859676187)) (node (lf 1482925) (lf 133605361377491) (lf 3490145) (lf 1482925)) (node (lf 1360113478899417102) (lf 6241869909) (lf 113260301500446) (lf 1360113478899417102))) (node (node (lf 1237141) (lf 12685107381) (lf 1990771) (lf 1237141)) (node (lf 14698373275) (lf 14832738507) (lf 3309861) (lf 14698373275)) (node (lf 126456052383911) (lf 16443482325) (lf 3457393) (lf 126456052383911)) (node (lf 97318323159184) (lf 778319) (lf 1753174) (lf 97318323159184))) (node (node (lf 1237015) (lf 56630687948871) (lf 1675403390463148084) (lf 1237015)) (node (lf 18144022454295) (lf 113813078204559) (lf 3473719) (lf 18144022454295)) (node (lf 58827026571307) (lf 118211594469526) (lf 3187075) (lf 58827026571307)) (node (lf 3825639475) (lf 194620672491619) (lf 3825639475) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17ce2cd81d70b95 0xc542fac3df05e9 0x17e615482748bef 0x17ee18482a10609) (w 0xa242fec34306e9 0x6fa2ffc2c304ea 0x161c2a540238046 0x13262c384c88a97)) (q (w 0x16aa300c09506f1 0x3240834603872a 0x181e033824e8c0b 0x15da304c3210609) (w 0x101420d460b8af2 0x17f615685fc8c1b 0x9d2307c09506fd 0xb0c2ff86118732))) (q (q (w 0x123c307846d0876 0x15e429e45ff8902 0x122c1fc85778aee 0x184e21284868c1f) (w 0x14ea30ac06908ed 0x163c24f46178992 0x186e26884b70c33 0x187e1f0861d8216)) (q (w 0x188625d8585093d 0x161c2ba46238aea 0x189e2c3853a8c4b 0x127c29d85870b09) (w 0x122a315c3f90c53 0x12d42a7462d8c46 0x184a318c4150c5f 0x189427d46238c46)))) (q (q (q (w 0x18ce16383b08c4b 0x10aa31ac22f0451 0xd0c23b463782de 0x18ee16e85f88c73) (w 0x161c2ae463d860e 0x109424f845d0b0a 0xc8419182748c7f 0xc242fd82948c83)) (q (w 0x134e25c84d28c87 0x112428785730ab1 0x1504260444984da 0x15660ca81ce8983) (w 0x10ea322c14b0379 0x123c16383b108da 0x7e412646478922 0x192e23c86228c93))) (q (q (w 0x193608a80670225 0x193e0fe80d9049d 0x57a328c323060d 0xfc0e581cf02d2) (w 0x11e431185e28ca7 0x179432385e107b6 0x13ac0e146558712 0x64401084bb0b96)) (q (w 0x121c0a083070aea 0x108c0b782ab0286 0x1954145841b0842 0x5ec24184790712) (w 0x10ec1618275087a 0xaae24085e5091e 0x16942f183950c45 0xa242fe85ff0836))))) (q (q (q (q (w 0xb0c13a82ab0bbe 0x120424784790876 0x179432385e107b6 0x12ee1ed864a8557) (w 0xe542ef86010b49 0x178c25d83810712 0x1784155840508da 0xed2155c5e50c8e)) (q (w 0x324084446d81b6 0x13ae31e83088977 0x13d22fec183037d 0x4e40f584d90afe) (w 0xa84154837c89eb 0x484040810a8bff 0x18ee1a9863a8c7b 0x176a323c1590839))) (q (q (w 0x994127464b84ca 0x195e01f81128cab 0x148232cc5410a7d 0x150429145218ac2) (w 0x13f625984fc8a47 0xc02281c5830a05 0x162c24f465b851e 0xf3c16083b68b17)) (q (w 0x18461cb86108cbb 0x177a32fc4b509dd 0xfac2f4466187ba 0xfa42e045e98b7e) (w 0x13ea2f4c5e907da 0x15e429644fb8b0e 0x198e1b684cd0a5b 0x15d4294c5870a51)))) (q (q (q (w 0x133627e84cc8ccb 0x159622e84b90ac9 0x127c27785610b19 0x13ca333c1c109df) (w 0x14b428f46698972 0x19b60ac822c8cd7 0x174a337c3cf04e9 0x14a429d46718712)) (q (w 0x134625b84d08ce7 0x12de25b853f07ed 0x13da33ac03f0395 0x12ae26e81ed0956) (w 0x138226ec50b04d9 0x932258c1390962 0x63c270c25100da 0x19de048811089ef))) (q (q (w 0xd041bc467981b2 0x19f60ca843e8cf7 0x10f233fc03f022d 0x36c0884681880a) (w 0x14762c3851c8d07 0x160c29945878a76 0x11da295c52b0d0b 0x15342094687880a)) (q (w 0x1a2e29084ce8d13 0x42a259c4b30d11 0x15e428f46898cc6 0x1a360ac841e8a3f) (w 0x104a347c159039d 0xce41bc4691884a 0x15042c74693872e 0x24c0fb82288b1f)))))) (q (q (q (q (q (w 0x157e25a855e8d2b 0x4422b4c5790ad1 0xb2a34bc099025a 0x1a661da83bb05be) (w 0x7dc127469b807e 0x1a7e2ba848c8d3b 0x93a350c30b060d 0x1282351c207041a)) (q (w 0x426c86a58afe 0x5fc0c286a78272 0x6162c1856682ff 0x22b3c1830385) (w 0x1232250c4a30942 0x66a251c2210c4a 0x12e42824625834e 0x14160a584148973))) (q (q (w 0xc2225ac4b509fd 0x75c22e44ff858e 0x126c21d46a9863e 0xf2e1e5866e8d57) (w 0x442337c0db0775 0x37c1da46ad80d6 0x1ac614483ca8d5f 0x72a2abc5610aad)) (q (w 0x72a0d7c1a9035e 0x12d42a7456182d2 0x153e0c18432896b 0x10d22aac5830aa9) (w 0x12e412046b387fa 0x1ade16383ba8d6b 0xec435cc06f076d 0x1af6144837c8d77)))) (q (q (q (w 0xeea35fc3df0bb9 0x15e42a646c1867e 0x1b0e14783088af3 0x16f2362c3db0bc1) (w 0xd6413a46c787c2 0xb942ff83790d93 0x1b2e06d81168bff 0x1b1a31dc63b06f9)) (q (w 0x16f2362c6c501b6 0x1b1636283e1022e 0x1b1e1ed83410bc1 0xbfc366c66106fe) (w 0x4ec11d46c58d8a 0x1afe36286be8d9f 0x17741ed86b10bc1 0xecc33086cd07be))) (q (q (w 0x17842de80db0d8e 0x1afc33083db07c2 0xf8404f85bc8d63 0xff42f246b18d62) (w 0x1ac433046bf8bc6 0x13ce2b284f28cc3 0x8a42b2c16b02b9 0x142a362c22d0d63)) (q (w 0x142e13680010d4a 0x8b20f1c1e30d4d 0x7e412a46a583f2 0x1b3618f83f88d8f) (w 0xde22b1c5410ac5 0xb141db46d1867e 0xb1c18043cf879e 0x12ae25581388da7))))) (q (q (q (q (w 0x1b561dd82df0769 0x132a36bc1ef0451 0x18a41fa45838b06 0x1b6634285888c53) (w 0x142a36dc49f074e 0xec236ec2b30572 0x11bc24246df8596 0x8fc23544858416)) (q (w 0x161c1f9423f886a 0xfe2370c31505ee 0x14ca339c36d0ce6 0xcac28545338b06) (w 0xadc05f83aa8b07 0x1b9630b83f88dc7 0xdfa373c0bd020d 0xaac23a46e9851e))) (q (q (w 0x15862b081ce8dd7 0xb0c376c44b0875 0x1bc601d83068ddf 0x14fa379c1310229) (w 0x1b94083453f8ac6 0x1bd618a84568ac7 0x198e0458663020d 0x11c237bc425081d)) (q (w 0xc441fc46f98902 0x127c2c7852e8df7 0x181237ec36d0b1f 0x162424f461b8c36) (w 0x144e289826c8b13 0x16162c2862707e5 0x1bf2297c5410a5d 0x12e42c846278116)))) (q (q (q (w 0x1bfe24f82470dfb 0x1402380c06906f1 0x87c2c885018a12 0x21411a8703893e) (w 0x9dc18583008e0b 0x1c2614983748e0f 0x41a385c44b04e9 0x5c4115470d8116)) (q (w 0x14f4296836a8e1f 0x1c460ab841c8a7b 0x1082287c50f04d9 0x91a31bc41b0c6e) (w 0x3241d547138192 0x1446288826c8e2b 0x11222c6c58d093d 0x15dc2434449834a))) (q (q (w 0x16162c2849e8e2f 0x127a29ac5410a69 0x1ec1b045418dfa 0x1bf6164843a86c3) (w 0x15322a0c5410485 0xb1c337451f8a3e 0x127c36c83a88a9b 0x1b6613f82f48cdf)) (q (w 0xdd238cc27f0bed 0xf8431e471b851e 0x1a4e04a86928c7b 0x19ca302c3e70c09) (w 0xf842b143dd87ba 0x12b6256800087c3 0x2257c4af0001 0x129c00044a5894a))))))) (q (q (q (q (q (q (w 0x62548000894f 0x4e2254c4d90271 0x137c09c44d989b6 0x9b6286826c8273) (w 0x131a24fc591093d 0x15fc2a244c78a12 0x137e2bf851489b7 0x138a261c57f0985)) (q (w 0x160425244e38afe 0x9b62c0826c894b 0x1362253c573094d 0x15cc28744d98ae6) (w 0x62ad80008a13 0x12b2286c5390a4d 0x14e428844ad8a72 0x13a628384e88a1f))) (q (q (w 0x1212257c507095d 0xfac386448586ae 0x14461ef86e08a0f 0x1b6228ac3eb0c4d) (w 0x6a40cc4527856e 0x1bc29cc255049e 0x156e25684f88a8b 0x158e245866506d5)) (q (w 0x11da2b9c0bf0a0d 0x4222bfc47306ae 0x142a2c0c2fb0d16 0x15222c8c28104f2) (w 0x2741144627895e 0x1344083466583f6 0x14ac1b546738c32 0xcc41c780830752)))) (q (q (q (w 0x8d404285628a57 0xa0413c86dc8ac7 0x189e31383fe8d17 0x1b661bc80670769) (w 0x14662578519050d 0x1b6a370c32906f1 0xc542c246db856e 0xf541eb82748b0b)) (q (w 0x120419b83608e1b 0x1c76035837486c3 0x1004199850d0a8d 0x1436202843a8667) (w 0x80e246820308fd 0x1206240833708e1 0xdf2101c203090d 0x120c239471f8136))) (q (q (w 0xb5c16a82f48e43 0xb2e17082ca8e47 0xf22392c0d50769 0x11221e4c5090a6e) (w 0x109422b845d05b6 0x14de13b837c8a13 0x1c9e16d82d5085d 0xdd236cc33f0db1)) (q (w 0x7f423b4375851a 0x1084152841c8e53 0x14f629e83f48e57 0x11ca396c0d7049d) (w 0xb7c37e472f80e2 0x1aba398c4050a1a 0x1b411447338682 0x1cde13f83688e6b))))) (q (q (q (q (w 0x1b822a2c0710a89 0x7e4113473980fe 0xf441e682748e77 0xf4625b8618879b) (w 0x56c20e44b7862a 0xd6417285f88e7b 0xb1616286ec8bf3 0x8b2376c4230835)) (q (w 0xcc439b473f83ee 0xd1423b458f8b1e 0x1d0617282748e6f 0x11c23a1c1f9049d) (w 0x4bc089472f8e5e 0xa3c20d47458076 0x1d261a986328e8f 0x18ca3a5c1ad032d))) (q (q (w 0xa1a1abc35f06ae 0x2e1b583690016 0x1c6c147806b06f9 0x1c6e1ac874886bf) (w 0x18ca3a4c4850939 0x125435cc2c70d72 0x1ca3a6c2c70876 0xab431b407780ee)) (q (w 0xa3c3a3835f0e9f 0x15de2bb83f48e8f 0x9b400685170509 0x9b428b47518822) (w 0x9c613883d884db 0x51e21381470821 0x42a213c463043d 0xac418245178116)))) (q (q (q (w 0x1d5616f86c88ea7 0x18223abc423083d 0xb0c18046098586 0x1d6e1a183788eb3) (w 0xe6e13782730735 0x9523aec2b10611 0x143c2b7475f83fa 0x15be13b86a08a1f)) (q (w 0x1ba23b0c3450e49 0xd7a3b1c06f00ce 0xe4c28447658702 0x1d3e3a7841a8ecf) (w 0x117238bc71707f1 0x14fe18f86cd0a7e 0xda23b4c33106d5 0x7f4127476b8662))) (q (q (w 0x1dbe04e81108edb 0x4523b8c4b90489 0xec08a4773812e 0x1dde06183a88eeb) (w 0x4b433bc0cd0ced 0xdfc17f83ba8ef3 0x65412a477b8682 0x1dfe20284408efb)) (q (w 0x12b23c0c3150c55 0x3741dd4783818e 0x94410482548f0b 0x1e2606b82508f0f) (w 0xd6e1ad835308e1 0xd6a3c5c19504a1 0x24408b435b880a 0x18940e7478d81b6)))))) (q (q (q (q (q (w 0x20c3444625839a 0x1e3e0aa841c8d13 0xb323c8c03f060d 0xb84164479385ba) (w 0x80a3cac441087a 0x34c07a450f8a1e 0x18407d479784ca 0x5540e4479981ee)) (q (w 0x2fc1f381088f37 0x1e7e14582748f3b 0x10423d0c3cb0769 0x50c25147a38af2) (w 0x1e9620d84210846 0x7023d3c3590769 0x1e9c13a44f389e6 0xde415187a08f4f))) (q (q (w 0x27c36547a986fe 0x1eae034824e8d97 0xd543a047ad822e 0xa843a0c3bb076e) (w 0x1e4e3c983068f5f 0x1a0a31dc63b060d 0xa8c1494683813e 0x11da3d8c37f06f2)) (q (w 0x1b543d347b3867e 0x1ed60ac822a8f4f 0x56a3dbc09d022d 0x56e20d842102de) (w 0x10ea20dc09f0221 0xc123a5c4410e96 0x9d23d7c3090f5e 0xa3c0ad47b9851a)))) (q (q (q (w 0x1ef6194846a8f77 0x11a22ccc1d70b31 0x9b414247bf83d2 0xa16172832684db) (w 0x6f2193c18508d1 0x7a410e44698cd2 0x1b0c31d86e88f83 0xdc4275463b851e)) (q (w 0xe0429b435386a6 0xde414687a68a6f 0xa341be46c386fe 0x1f0e1a086c28f4f) (w 0x1f1606883d3076d 0x89a3e3c30b08b5 0x1f2e11587c980d2 0x11023e6c06b08e9))) (q (q (w 0x1872170c43d05c2 0x22c1b547cf8066 0x16f4091859a8fa3 0x1f5618a82f68fa7) (w 0x16f235ac6b5093d 0x5023ebc5dd0066 0x63c0a047d989ee 0x24406c81168fb7)) (q (w 0x122e2bb848a8123 0xa422bbc0710775 0x9fc2ef47dd8e56 0x101420e47df8bc6) (w 0x1f8e106824c8fc3 0x1f960b8816b0391 0x8b23f3c26309c1 0x64431247e980da))))) (q (q (q (q (w 0x113421e47eb839e 0x6bc12847ed8322 0x81c3f141af831e 0x1fbe15b82f48fc7) (w 0x1ec23f8c0cd0835 0x36420d47f38686 0xd0434d86ca8837 0x95234dc19501ba)) (q (w 0x11408b47f580e2 0xae415985828fef 0x1e560ca87948567 0x1a623fcc0d90ca9) (w 0xc541fb46ad8d5a 0x4ec0cd87e48ff7 0x1ffe21284588ffb 0xbd2400c0110161))) (q (q (w 0x1e2217ac3690cd6 0xadc1d5466b84ca 0x5dc156842a8f13 0x10c60c184309007) (w 0xab615682a30c19 0xf942c685210bed 0xb1428685c30562 0x14322fbc4050896)) (q (w 0x1cf2402c2c30896 0x201e09d81910856 0x201413a833d0df1 0xb2219ec4050516) (w 0x16fc13b839f0bee 0x1b0c2e145f7867a 0x55439582910bee 0xcf42028141032e)))) (q (q (q (w 0x1cf415288068bef 0x1a42fb813b0322 0x1c40fa81fb00da 0x1bf209dc1fd080a) (w 0xd0c148826f068a 0x101421b813b08ee 0xd14164413b867a 0xa942478470854b)) (q (w 0x4ec170843d067a 0x1014240413b880a 0xa4409d850d0e16 0xe3c2b142a5867a) (w 0x1ac03280b30b42 0x1d2c0fe84770652 0x5ac0ab81550b76 0x14340d684830282))) (q (q (w 0x1cbc23c84050882 0xa9c39585c10bd2 0x4ec15282a3051a 0x1cba032c33d080a) (w 0x6b40a0813b8906 0x1834202842102de 0x101409d428d80ca 0xa960fd815a8277)) (q (w 0x10ac13782ab0df9 0xd14239828d085a 0x5040c882a508ee 0x1014210816f0276) (w 0x56a09dc0650c1a 0x11340a0415b836a 0x10840b781f5051b 0x4ec21e80650c1a)))))))) (q (q (q (q (q (q (q (w 0x120c14642a5880a 0x4ec21e82a508e6 0x194306842102de 0xb1c1824065880a) (w 0xff4318858c8277 0xb261ca85a8854b 0x177a19ec3950b41 0x1fa43b7444d8716)) (q (w 0xe24164448f813a 0x19603285c88593 0x5be0ba816f0399 0xb3613782cd0bf5) (w 0x93a2b1c1c704a9 0x13a428d45e983e6 0x144c01384ae8a37 0x18361f387148bef))) (q (q (w 0x1da2318c3eb0fa1 0xf9437146f987c6 0xd861cb83608dc7 0x12ea293c3e50a4d) (w 0xfac28b44bb87ce 0x14ae1f1852a8a2f 0x1ab22c7c3e50b1d 0xfac34446ad81b6)) (q (w 0xbd61f482f48d13 0x1daa1b0c3d506c1 0xf7c3ea470b87c6 0x1da61ef87fa8e2b) (w 0x1b6a2c2c3df0b09 0xfa431046db87ca 0x6b60d6844e8ed7 0xde25384bf006d)))) (q (q (q (w 0x1042253c3bd0769 0xb1c3d744bf87fa 0x1f562a484028fa3 0x1dba3f4c29306f9) (w 0x7ec11647fb819a 0xb3414a4805813a 0xb3609285ae852b 0x202620e872b0855)) (q (w 0x202e21182770d19 0x1cd604e87350edd 0x10f2406c0970221 0x9f42c14197832e) (w 0x1f763ee8420901f 0x1382408c2b70869 0x5741124813832a 0x1094244415d80ce))) (q (q (w 0x37c2bb824e844b 0x15de19f84708913 0xeda05dc0bb095d 0x19c351481581ae) (w 0xdfc15186c8902f 0x26c2d046c986f2 0x206e0d8843c9033 0x89a40ec0a10451)) (q (w 0xca4253481f82b2 0xe3c04284a2894f 0x7a410f4821846a 0x1f8c3f281409047) (w 0x209612f824e8fc7 0x209e30c852305f5 0x16a2414c1ef044d 0x16b22d4c08b0102))))) (q (q (q (q (w 0x174a2d6c0c30192 0x168e2d485a30106 0x16a60a580810b55 0x127a2d5c6850dc5) (w 0xcfc3d4446988d2 0x16061f685808ba7 0x10423d4c1930c91 0x1f3411444b5896a)) (q (w 0x1a43e6482b83f6 0x1efe19887be8f9b 0x16402b817303b9 0x20b60fc847483bb) (w 0xbe2380c0710e01 0x4fc367482f84fe 0x20c61de80f68d9f 0x442419c6610c41))) (q (q (w 0xe4c37d47ab8f56 0x17a606985e88df7 0x5dc3e4c7c90f69 0x191e32381591012) (w 0x5be20e816f1011 0x20d611982310961 0x193241bc0d3049d 0x19c3be48398042)) (q (w 0x50241dc1f70e7e 0x56441d483d8472 0x20fe1e586329077 0x1d4a420c3450d5d) (w 0xe408947538042 0x21161e987609087 0x9b2423c3c307a1 0x127a424c3910726)))) (q (q (q (w 0x21c25047718ee2 0x1b8e29986e29097 0x12a2426c3c30eed 0x19842c444e389c6) (w 0x2146330849e909f 0x1502087c07f021d 0x96c25448538cc2 0x17ec142830490ab)) (q (w 0x8cc0a2821c850b 0x2166201841090af 0x1ad242dc39307e5 0x8408746b58306) (w 0x21762238430821f 0x4e41ff847d08cd 0x9c256485f8a8e 0x5f40de4861805a))) (q (q (w 0x21962d185c090c7 0x219e0d381b1087d 0x1f22120c1830481 0xff423547c982b2) (w 0x1c460bb871090d3 0x10d2181c2b10605 0x21ae1fe85890aaa 0x826104820d044d)) (q (w 0x153a106c1fb0e6d 0x54c3e54227856e 0x1cde3a984328a9f 0x172a0f6c55b03d9) (w 0x50c0dc855b839a 0x14123a9c1d10042 0x50c2ac450584fe 0x172c3eb861c90db)))))) (q (q (q (q (q (w 0x8d42d2461d8b7a 0x168c04285a090df 0xcc085487186c6 0x73243ac08310e7) (w 0xea243bc1db02a6 0x199a1b2c53506ca 0xb42fb46678296 0xeac3ce834905a6)) (q (w 0x1a1414d84d30752 0x16241e8849f0c52 0x19ca14dc0bf0786 0xd26314861906ca) (w 0x19cc29783a106d5 0xb2a1b2c6190c52 0x942cd42cb886e 0x1b8c3ce44378bba))) (q (q (w 0xf1c1e28512893f 0xc401584a0878b 0xd2606483488063 0x17521e3c1570f95) (w 0xeaa2fbc5ef0116 0x16241e8868505a6 0x7407b46e38782 0x21e606485cc81ef)) (q (w 0x2ba07bc26901ed 0x136c42c487b80f2 0x13be27781c290b3 0x150241bc1f7106d) (w 0xc4442d454183d2 0x98412e814090b7 0x7a4198846a90fb 0x744010805890ff)))) (q (q (q (w 0x220e1df85129103 0x1bb613b86ed0de9 0x142a325c64b0b5d 0x203c1b6432d865a) (w 0x4742d7480f86d6 0x1c4e0c18712910b 0xeb2443c3c30b5d 0x502444c0c7057a)) (q (w 0x52c25f488b834e 0xe961d2846a911b 0xd92447c1210b49 0x5021b2c38b0106) (w 0xc54372426784ce 0xe542d346e590ea 0x169e1fa83f7062a 0x168609181290b41))) (q (q (w 0x16842ca81210b25 0xe2c09086e48b27 0x182c1a7850e8243 0x1094311831d05ae) (w 0x165631586290b16 0xe722d0c74f06f9 0xbf41d9427384e6 0xe7614785a085fb)) (q (w 0x10941d9c6210d3d 0x1a7e0e981388b43 0xc541fc876b0a75 0x1b5e04986d68dcb) (w 0x14fa354c4250d51 0x18142da453f83ae 0x60c35945b58dce 0x1123a7c2b10d67))))) (q (q (q (q (w 0x36c3b7476b8ec6 0x4443b5811490eb 0x6d42f9476b8146 0x17a612e85e88be7) (w 0x20ba438c21510e1 0xf943f743e987d2 0x20be1ed884c8fdf 0x181a1f3c3e71111)) (q (w 0xf7c37d460780d2 0x576036815c8df7 0x1f3a1f5c3eb0cc5 0xf9441343ed87da) (w 0xf8e1f1880e8cc7 0x11c214dc3db0535 0xf7c42d43db880a 0xf961f2878887bf))) (q (q (w 0xbda14dc11d0535 0x75c2cf4471862e 0xdd413a459f8306 0x1b861c086e086eb) (w 0x68c100816309e9 0x17f438982450386 0x140c32f82458306 0x132e06484cb099e)) (q (w 0x133e13b81430d21 0x2072012c0250bf9 0x48c366450383ee 0x1c4e18a83e88247) (w 0x166a3c4c88f0b79 0x1f5c0e147cf8252 0x7e435886a4901f 0x2076097876e8d63)))) (q (q (q (w 0x1b160fb80a10d89 0x24c34a85650e7d 0x1a5609886788acb 0x8b2379c0390de5) (w 0x20943ed482780e2 0x99441b484d84aa 0x216e01c8136906f 0xd942ee86b70bc1)) (q (w 0x1ac29c85df0242 0x16f40fb80a100ce 0x4862e585a5013a 0x222606c803b022d) (w 0x93c16386ab0d75 0xd942f080df0a72 0x1b942ee88890b7a 0x10240fb86c50bbe))) (q (q (w 0x14fc2cd81210d62 0xe542f184250b96 0x9943d541218b4a 0x1e242d7836581b2) (w 0x16940908119024a 0xef429e41218aca 0x4961dd83b70652 0x12bc29ec31d1105)) (q (w 0x15961ca83f907ea 0x1692355c70d01ed 0x221c2d346c58f9e 0x166c098881d0076) (w 0x188429d855d0d52 0x169e04e81170ede 0x14fc1c4877b0bbd 0x14fe04e803b0b36))))))) (q (q (q (q (q (q (w 0x4c42d283950f01 0x178429f80450bba 0x1dbc04e81170b4e 0xfe229fc4250b96) (w 0x23c1c483490a7a 0x15942578001098a 0x134425d802d004e 0x188430c86e30a76)) (q (w 0x1792000c0c90c36 0xedc15882c70d66 0x14ec1fa8595077a 0x13162c485550c42) (w 0x177c2d2809b0cf5 0x14f61c08389072a 0x14f426287810bb9 0x14fc2de80010bc2))) (q (q (w 0x13162ed85cb042a 0x1c3407b826701e9 0x3c229ec00f0022 0x8e40a0801d04d2) (w 0x1d429e80af046e 0x16f4049811d0b5e 0x4643b787890fa6 0x131609085e3098a)) (q (w 0x14fe03a8133015d 0x14f22b2c2c70e95 0x3342d745a780ea 0x600083c30b7a) (w 0x18cc35d874f0bc9 0xef42ee80010bc2 0x1bc31485950f02 0x177a000c5890aaa)))) (q (q (q (w 0x1ace1c0838906f2 0x854033806f0002 0x62f185db0b96 0x38429f800f02b9) (w 0x19c08c87350f12 0x57644285bc81c3 0x1cd606d86e581aa 0x8bc35480e10b35)) (q (w 0x1cd431083b30aba 0x4033806f0d66 0x13142e585e3084a 0x28439f40018242) (w 0x4861c485df01c3 0x17742cd803d10ed 0x54c09087810d9a 0x188429d81f7109a))) (q (q (w 0x1fac41481408243 0xc1c13b86910286 0x17742cd803d10ee 0x1e04366822f0616) (w 0x188429d85a10c56 0x209a262c58b0af2 0x284359837d099e 0x13141c083890bbe)) (q (w 0x13162f1858b0af2 0x952090c0010242 0x221c2f044cf83ee 0x23a3a7c6290e6b) (w 0x19cc26e80030986 0x16cc2e086e30f3a 0xde430c84d10bde 0xe241ca83910726))))) (q (q (q (q (w 0x36410a874f0702 0x19c05c80df01a6 0x4262812100de 0x4861e983b4811f) (w 0xdf41cc86ab0281 0x50c0a9841304ee 0x26c0ae87d30232 0x14f429f41538f12)) (q (w 0x177c1c485a1045e 0x54c11544c380ea 0x1dbc3c480930dae 0x209c359422b8232) (w 0x8bc11b85a102a6 0x162c2bc84c30456 0x24c0ae87d3084a 0x178c08c876f0f12))) (q (q (w 0x572000c08f0002 0x18d42d0408f81a6 0x19c03786b30bc6 0xea2000c00100da) (w 0x186429a86290dc2 0x14e20a9c67300fe 0xcc4434422b83ee 0xa8c15380b28987)) (q (w 0xa9e3ef85dc8167 0x1316036806f08ed 0x14f62d781270b35 0x1b4a2d9c0a10ba5) (w 0x1f6a2f7c2c70e82 0x18d60e681cf02e2 0xf1a31cc1fb0c71 0x21c443243c78e22)))) (q (q (q (w 0x1b5e04f875a8d57 0x173a370c34508d9 0x1b6c2e3474190de 0xea23a7c5c30b7e) (w 0x54a1d4c6610192 0x46c2de41538192 0x1e9208dc5af0b4a 0x52c277475b846a)) (q (w 0xea43a744ef8cc2 0x1eae18a85ea8f4b 0x198436d87770b71 0x16e633085890d0a) (w 0x171c1bc807f0b69 0x16b42dc83e50652 0x186426885890d0a 0x1c0c2e745ad8cc2))) (q (q (w 0x16c22dac6610e82 0x16b22d8c5eb105e 0x17aa2d6c5dd02ba 0xef40ae85ad096e) (w 0xde22d6c6610dae 0xdd420385b98c2a 0x162434287a50652 0xf541eb83bd0cc2)) (q (w 0xdd62f085ad0dae 0x16b603a80950161 0x1014175848107b1 0x9bc13846158e62) (w 0x1b6e18a85dc84e3 0x54a000c6610001 0xc542df41538cc2 0x19841e881530e63)))))) (q (q (q (q (q (w 0x19841de84b682a7 0x1b5c1de81530bd6 0x1bd4224845c82a7 0xc542c284250722) (w 0x1ddc2d885b707be 0x186429d855d0a6a 0xb442f086610c42 0x1c24194835507b2)) (q (w 0x10b41de861504e2 0x442d6437586ea 0x1b5c3e987890023 0x54c1ba870d0232) (w 0xdd62c285dc82a7 0x54e0a98381077a 0x16bc2de85ab0b11 0xf7e33085dd0bca))) (q (q (w 0x11262ce814b0b2d 0x1f5c2f184ef0b9d 0x14e60fe8538896f 0x1db22c4c0d30e85) (w 0xc5417c459781a6 0xb7c33e459d8cc2 0xd6438442eb85d6 0x16a42e2435586aa)) (q (w 0x54c2ed43598296 0x16bc24f85e482a7 0x54c24c864e893f 0x16a41ef85e08b53) (w 0x27c3f443df877a 0x196440783f30702 0x10442a985510cd2 0x173c0a58425062a)))) (q (q (q (w 0x5ec1fd85dd0bc6 0xbac21f843b0b96 0x12541aa83d905be 0xf7c30a8153077a) (w 0x165a138c66104e2 0x9c40a982eb84ca 0x461cc801084e3 0x45a1aac6610cdd)) (q (w 0x20b21ecc11110b6 0x9c40a984910686 0x9c6330848a82a7 0x41a1efc0a10459) (w 0x198408541078cc2 0xda633083688217 0xfd21fcc66107f1 0x198408443f58cc2))) (q (q (w 0x436330810c8213 0xe9a1d5c6610755 0x19841fb43a78cc2 0xfce33083f287ef) (w 0xdba1b6c66106d9 0x19841b5436f8cc2 0xeb633083ac86d7 0xbe217bc66105ed)) (q (w 0x198417d42f98cc2 0x122e330862885f7 0x1b9a24ac6610d99 0x198438145518cc2) (w 0x16a633087048aa7 0x162a2d5c6610c59 0x198430c458b8cc2 0x1636330858c8b63))))) (q (q (q (q (w 0x19ca2dbc6610dfd 0x198439145c58cc2 0x2e330800a8bd7 0xa9230ac6610c55) (w 0x198438b42a58cc2 0x183e330860e8c33 0x188a1e8c66107a1 0x198435a46218cc2)) (q (w 0x18a633088468c47 0x11a2315c66110d5 0x19841a444698cc2 0x18b633086668693) (w 0x1b8a30ec6610c39 0x19843b846678cc2 0x150633085408cdf 0x16822cac6610b29))) (q (q (w 0x198423845a18cc2 0xece33083b288e3 0x18fa339c6610f01 0x198430d463f8cc2) (w 0x19f633088728c37 0x48a092c6610249 0x14bc1b641238cc2 0x168c35585ba8cc3)) (q (w 0x16ee13b82f88b47 0x1aae24781590ed5 0xfda35ac03305f1 0x422366c30d0782) (w 0x5c42a746e3817a 0x132429d83f88a9f 0x1bfe33e83150dcf 0x6f2381c34b0a15)))) (q (q (q (w 0xd44285416582ca 0x1c161a086e886a3 0x442384c58707ed 0xfca38bc0cf025e) (w 0x1c8e1c485b10cb2 0x1dae07985f9016d 0x17605885f900b9 0x4343b8c4d310a1)) (q (w 0x10fe173843e8eef 0xbe23c0c1830b6d 0x1e9618a83f90b0e 0xaa615482a30da5) (w 0x1782011c1d70045 0x1e4c18447cf8df2 0x1f6e212845c8f27 0xc5c1fb858708e1))) (q (q (w 0x161e1de82b108e3 0xd523efc6a30475 0x8dc11447e98662 0x32405f864a8fd7) (w 0x192e19883ac817f 0x422299c5330759 0x173a292c52509a6 0xbda407c5a5010a)) (q (w 0x14cc25d45258a4a 0xcc41b745338192 0x10ec16e86fc9053 0x21361de83f6908f) (w 0x5022afc55f0b19 0x9f4207485b8322 0xafc28d818a90cb 0xeb40cf801b05aa))))))))) (q (q (q (q (q (q (q (q (w 0x14d412382430752 0x11ac2b6856b0972 0x14bc1b7401b8192 0x67e193884e8317) (w 0x3ca121c0330219 0x155c2c6424780ea 0xc9e2dd841e857f 0x1e7a1b7c03b0275)) (q (w 0x190418283070582 0xea618f83f68583 0xeb228dc31507f1 0x148c2d8446588ca) (w 0x42c04380ba8ad7 0xadc1d640bb8212 0x17442ec856d8662 0x15b42e445bb8baa))) (q (q (w 0x15b62df85c30b8e 0x7040e1859f0b31 0x167e37b85e28b33 0x16fe1c183870a25) (w 0x144a293c56b0a4d 0x16c2187c313061e 0x174613f83138cc2 0x1d522ecc1950ebd)) (q (w 0xa8e18283070546 0x170a15fc2bf0869 0x10d6385836d0bee 0x16da330c66910a1) (w 0xf4c40a475583d2 0x20561e986ba8f3f 0x17ea400c1331001 0x5a42ac45fb858e)))) (q (q (q (w 0x9420e5c1950396 0x3c2434c265019e 0x1a408b486b81a6 0x1e8e3d1858a90df) (w 0x14b424584a706d5 0x9fc41444a78b16 0x1f3e3e785de9053 0xb7421f48718bce)) (q (w 0x10fe0ca843c85bb 0x12ea30bc6170215 0x19c33648738ee2 0x220e18c82f890ef) (w 0x22160b586a30281 0x221e1c5808506d9 0xfc32b80670229 0x2246296858a9113))) (q (q (w 0x1f3441588850459 0x1d0c36381a903f2 0x2212415c82d00de 0x11ca0d4c6c70352) (w 0x20aa363c1f90926 0x4242de48938926 0x70c27884d102ba 0x1ac420c87930042)) (q (w 0x2e406f817b0b96 0x162427b864f0f52 0x50444987430c92 0x5ac0a1882b0422) (w 0x13c60fc822d0452 0x13c436384c50e85 0x13c4449860689e3 0x6a43a144f18bba))))) (q (q (q (q (w 0x6a60fc8229045a 0x177c2f384c30bc1 0x184a0fcc5e50bc6 0x1f9c22744c38712) (w 0x37c115444f835a 0xe241fa4589836a 0x1ac61c483f88c9f 0x572363c3d302b9)) (q (w 0x20ae05c87a98242 0x224e29884d30219 0x223a396c2650e59 0x33440e488f814a) (w 0x10d61b18434903b 0x502122c0c90489 0x225e131889584be 0x226604f80db0ba5))) (q (q (w 0x20c244dc4790b55 0x20c61d683a70172 0x17842ee8735093d 0x46407a811a893f) (w 0x227e419853a913b 0x1e6a450c2350b55 0x1ca23c7c78f02ea 0x5a438747298686)) (q (w 0x228e26881088e1f 0x14fa373c6e70211 0x18442d648a5812a 0x22a61ca85a4914f) (w 0x1892455c27f06d1 0xe2c25344ff89fe 0x1fc08c85a50bbe 0x19fc32b878d0d96)))) (q (q (q (w 0x1fea3c6c03f01b6 0x49c2d787d30232 0x28c40c48ad8b36 0x8cc04686a69033) (w 0x7640ed8140915f 0xcc401e874e9163 0x18442e1805b0b82 0xef41e983d70bf2)) (q (w 0xbac3cb80b10b92 0x99440980750c0e 0x1e2400788b102ba 0x21aa02dc13d0232) (w 0x17a43ec40b180ea 0x16e02d815d10fa 0x19ba09ec7db0bc5 0x18c07943d78306))) (q (q (w 0x21e42ea45c980da 0x103e3a8840e8bd3 0x8ea0a9c6c102a5 0x1dbc03980ab041e) (w 0x199404e822d02d6 0x13ec213836a8157 0xb64217420f8a52 0x3a402542d385a6)) (q (w 0xc7c26086590752 0x3a60fd88768097 0xde2213c4050989 0x185219bc337072e) (w 0x60c32244c18712 0x1c6c154827489f7 0x8443685da8bf3 0x18f430282210c0f)))))) (q (q (q (q (q (w 0x1d0442884d30a02 0x16942e78081111e 0x88441186068ccb 0x20426985010c7a) (w 0xef435c86da8c0f 0x181c2a183f907ea 0x173c1ca86650bc2 0x181e2d2888f0e82)) (q (w 0x14013829f06a1 0x18f405480a70442 0x214426984c70a02 0xe541fc83f505ae) (w 0x172c44f8081111e 0x1d042e785a50c0e 0x179415b862a800b 0x172c33f87950bba))) (q (q (w 0x29e1cf85e309de 0xa9413b854506fd 0x173c2e5814b085a 0x1ec417f84408153) (w 0x179412a807106fe 0x10242f181170152 0x148c17d40a988be 0x1da214fc5b104ee)) (q (w 0x1c5c41987350a76 0x46408b85dd008a 0x1fd437442a58222 0x2a61cf80a9054a) (w 0x95438083810ce5 0x2a433f85dd0232 0xa7c21040a98222 0x179420582b7014e)))) (q (q (q (w 0x19fc0e381950bba 0x29e0bd802108be 0x10e432d830b0c29 0xd7c3dd83810816) (w 0x172c27785e3054a 0x173c054817b014e 0x45c010839f08be 0x2212053c1110232)) (q (w 0x71c11580a98326 0x45c053850301c2 0xa7e051873e81c3 0x140c0fb80a904a9) (w 0x1a6c11540a9853e 0x2a426780e10bc2 0x2a605181a90bce 0x3862ee83450a99))) (q (q (w 0x14ec115c6db07ed 0xa7e17787150a3a 0x1120a9c0db02a5 0x1dfc2028421038e) (w 0xbbc13b8153054e 0xfdc3e2853c82a7 0x54c17c851d0a76 0x166c18b83bd0042)) (q (w 0x11c41e9853c82a7 0x842cd81530562 0xe242884153877a 0xa9603485d30bbe) (w 0x177c38a851f0a09 0xbfc04f85d285ff 0x11dc1fd84050bc6 0xac415280ab0b9e))))) (q (q (q (q (w 0x36c2e583450776 0xef401081530072 0x16c429188828157 0xd1405583b482a7) (w 0x632055c0db01c2 0x1b6c1f440e189ce 0xbfe11b8140854b 0xef4158815d053d)) (q (w 0x1adc1da83bb0bba 0x21140558021068a 0xd461de864e853f 0x1324158853b0d76) (w 0x5742ed86e30b02 0x16f401085dd054e 0xfde2d7840d06c6 0x1b8c264853b06a1))) (q (q (w 0x176c1fb863302ba 0xa7c05c834501be 0x16f401088450b5e 0xa34340429f8156) (w 0x11c10581c702aa 0x1adc1ed84770fba 0x178c2028345084e 0x82e0558363053e)) (q (w 0x1ecc03484270ba5 0xa3610585df080a 0x1b443d882a9107d 0x82c2ef833f00ce) (w 0x1e24138428d851a 0x11d423c8741072a 0x25403485b30b4a 0xa342e983b5077a)))) (q (q (q (w 0x2ac10585df067e 0xecc1b382208157 0x10442018549106a 0x2144280858d0c5e) (w 0x9c6212888c8417 0xa361ad82ad04e9 0x4a618b81290c29 0x1d2a14fc55f08b9)) (q (w 0x14bc1b542a98586 0x8de11b887a855b 0x1ada18bc4950b35 0x1db21adc06b00ce) (w 0x5dc40443f78926 0x5e421543f9883a 0x27c37442af855e 0x714193441d8686))) (q (q (w 0x99432441c58042 0x187c2ab8736864f 0xe241b644718b1a 0x1c2417b449584fe) (w 0xeec1da82b1077a 0x14ec42683b0898f 0x42429284c90562 0x19ca1d8c4c70172)) (q (w 0x8d411044c78712 0xc541b382f8899f 0x81c33643678ce6 0x141615886ba8a07) (w 0x5a60ba8169083d 0x712054c0d90151 0xcc429941c58846 0x47c1ad85e70bc2))))))) (q (q (q (q (q (q (w 0xac42cd80430d02 0x8443381d90362 0x32444941b18b7a 0x187a1adc5e110e2) (w 0x13402980f10236 0xe3c1ad86b70086 0x504108820908ea 0x16f42ef85a50362)) (q (w 0x1ac050809300be 0x1f940108067013a 0x176c0ac868f0392 0x19b403f881f1076) (w 0x1e2430b864e809b 0x1f7421c83b9077a 0xf7c2ef807f0d6e 0x24c033806b02b2))) (q (q (w 0x19b4026809d0b7a 0x1134343835a80a7 0x1fc41d85db00a6 0x16f4035815907be) (w 0x19b404985a5013a 0x227430240538042 0x14c429584d3077a 0x16f42f088710192)) (q (w 0x179c2ef85a5071e 0xee41de85848237 0x1f442ee87dd0872 0x8241ed838f0236) (w 0x7340b881410422 0x24c02f85a500a6 0x2742ef806b00ce 0x564026819107be)))) (q (q (q (w 0x19b403f883b0bb6 0x223c344404d903e 0x734346802104ee 0x1f2c11d870f02ee) (w 0x1340ac81ef00d2 0x166a029c5df014a 0x8401c827702a6 0x5dc2ee81cd0d1a)) (q (w 0x1b411d867f0e1e 0x16f403487cb040e 0x294026815900a6 0x14840e2845c80a7) (w 0xc64419858d0aba 0xe2c029405f83a2 0xcc400d40538bbe 0xfc35b85bd0bc2))) (q (q (w 0xfec2cd805f0bba 0x5041fc868f03b2 0x1b403887cb1116 0x176c216815903de) (w 0x153c2f3804d03c2 0x6e2ef85cb1076 0x724103823910b5 0x14c2d2801b0f92)) (q (w 0x6e2e5804d02b2 0x502029c1fb0099 0x13440d805f83de 0x17c02640a58a9e) (w 0x105c401837a80bf 0x4641c087a48237 0x1a34355827706f2 0x1ba408d80430bba))))) (q (q (q (q (w 0x7643e5806900e2 0x1a3c01080a500be 0x17e2a7804d02b2 0x153c02f81ef1115) (w 0x6141d2405f809a 0x178442785b70cc6 0xfec34686c304ee 0x1b438881770bba)) (q (w 0x8441381410dd2 0x1a4103817b0322 0x17c3e481c9039a 0x78402985e70036) (w 0x56441d85db009a 0x102c323401b8b96 0x1b3a026c5cb0036 0x187a029c19b0126))) (q (q (w 0x1fc04985a5023e 0x16f402681fb0cda 0xdb202fc5cb007e 0x201402140a59016) (w 0x17c2e58159009a 0x9dc0a9405f8b36 0xc7c45684c08237 0x177414785df0b36)) (q (w 0x77c0ba868d0236 0x73434781a70b36 0x17e2e5815900be 0x1cec35288170c69) (w 0xbfa08dc0210c4a 0x46c026411f82e2 0x6c2e5805f02b2 0x7c4050866c80bf)))) (q (q (q (w 0x7640ed8141009a 0x29208dc05f0b96 0xe3c2d883b30a5e 0x47c2d2811b0bbe) (w 0x19b440f807f045e 0x7640ed814103e2 0x17e02f804d0b96 0x3a43e487df00a5)) (q (w 0x7ec33680930036 0x17c0ac81c9009a 0xe3c44d40538b96 0x169402987fd105a) (w 0xf7c03580930bbe 0x1f2411781fb0cda 0x172c0ac801b009a 0x1e0407286228037))) (q (q (w 0x17e06185ae80a7 0x1fba035c2b1047d 0xfc41d540a58ad6 0xf0426e40e58bea) (w 0xc341f9411b877e 0x3343a2411f8782 0x5d63d985e682a7 0x646276852d07c5)) (q (w 0x179a0cdc4770bcd 0x11e424e41a78906 0x22c2e241b18886 0x77e24d8732838b) (w 0x179a0f7c8a30b61 0x1fcc2f342078ebe 0x13141fb84728413 0x1acc1fa421183fa)))))) (q (q (q (q (q (w 0x10ac0bb80b68473 0xcc0f740b7855e 0x8ee34582f683df 0x179a11fc0330d6a) (w 0x7c42f342ff867e 0x7d60fa85e683e3 0x179a18cc4730bcd 0x10142f3433f88ea)) (q (w 0x7f60fe85e686b7 0x179a1bdc45f0815 0xd142f342ab8556 0xd0e1a185e6868b) (w 0x179a1d2c46f0bcd 0x117c20441fb83f6 0xf7e35285e68773 0x179a1f1c6eb0bcd))) (q (q (w 0xd842f343f58902 0xfde2bf85e686c3 0x179a1fcc50d0bcd 0x1d842f344058e5e) (w 0x102e3b685e68813 0x179a20bc5770bcd 0x174c2f3441f8e42 0x10e63e685e68857)) (q (w 0x179a226c8410bcd 0x18e42f343db87b6 0x83610685e688df 0x179a239c4c50bcd) (w 0x16e42f344758b2e 0x120636b85e688ef 0x179a241c5390bcd 0x1f842f3449b8dc2)))) (q (q (q (w 0x14363a185e6898b 0x179a288c45f0ad9 0x117c0fc44f189e2 0x6a60d485e683f3) (w 0x179a175c2eb0bcd 0x1ca42f3451d8db2 0xc9e19385e68a3f 0x179a213c4270bcd)) (q (w 0x10742f3428d851a 0x2ae05585e6883b 0x179a292c5d90bcd 0xcdc2f3452b8da2) (w 0x3a607485e6866f 0x132299c8990bcd 0x8442f3404d88be 0x117e01f863a8423))) (q (q (w 0x17842ee83fd1021 0x161c3c245398bc6 0x29c2cd85e10e66 0xe4010841b0232) (w 0x954038809f022e 0x19fc2ee80d9042a 0x4da2a2c09f01b2 0x1cc0778379015a)) (q (w 0x15140ca85e48a9b 0x102c1a1854c8a8b 0xe420d854503fa 0x151606c809f022e) (w 0xd74077821300f9 0x1ce1bc8073015a 0x93a03ec0a70bc1 0x1f41a140a780e6))))) (q (q (q (q (w 0x36404f82150682 0x36410a807c815b 0x1f40fe80a680fb 0x151421680ad0d32) (w 0x36404f841b0cfe 0x102c1a1807280fb 0x1ce04f841b03fa 0x173c0fb85630e7d)) (q (w 0x36403e809f022e 0x29e06d87c280fb 0x2b603f866d0bed 0x79c1208205033d) (w 0x12fa077c8510972 0x8435041e7884a 0x84e1de848a840b 0x178c2f2888d0b9d))) (q (q (w 0xd760f487808483 0x1fa225fc89b067d 0x9bc13940c38186 0x151644886f884e7) (w 0x7322a6c0150c95 0x153e0aa81db0072 0x17822b1c06d067d 0xc6c1f9405f80be)) (q (w 0x15de1c485a08adb 0x10aa166c2cd0b49 0x10ae0ba847300d2 0x2a14ec29d10c9) (w 0x15fe08d84df0662 0x1a5a2c0c4a10235 0x32c3aa4587819a 0x5bc01f87dc8b2f)))) (q (q (q (w 0xa443f180b28b67 0x18c44b816907b2 0x724434803f00d2 0x6542ac877d0f16) (w 0x172c06c85b306f6 0x3643c381408167 0x71c44a87ac82d3 0x2cc0aa80d902d2)) (q (w 0x6840c640b38b96 0x62e0c585b082d3 0x1e4a002c0050b79 0x78418c418d8042) (w 0xdcc1cb84ea838f 0xc6617f81208523 0x188c250825910a9 0x5241ae81e90182))) (q (q (w 0x21426740c1828a 0x8ee11d82f886e7 0xf661e680d501e9 0xbea267c0a10c75) (w 0x7ec1fb42fb8ad6 0xa4063810889d7 0x10b435f82be818f 0xebe1d786c88b73)) (q (w 0x57e2ac81cb02bd 0x1da2acc34306f1 0x14542ef40778672 0x1c1219cc277051e) (w 0x20743fb40a18142 0xa322e9c09d019a 0xb161ad852b058a 0x176613a828d0f4d)))))))) (q (q (q (q (q (q (q (w 0x201c0cb81550281 0x18541e187aa832f 0x9bc40345e78916 0x19641e182388bef) (w 0x121c30c857b0f56 0x46424980f90b5e 0x5040bc8177015e 0x65c26284230bee)) (q (w 0xf6c0fa806308f2 0xd0c28f846f0336 0x1564139838108e6 0xfe416182e305be) (w 0x176413782e10896 0x3e61ad83f5058a 0x5de1d5830b0605 0xe1c00980070a31))) (q (q (w 0x151430f85c50316 0x69c1ed41798662 0x4c2f5850a832f 0x1b7433183a7075a) (w 0x69e198838d070a 0xc44063884b0235 0x16c430a848b09a2 0x87c26681068473)) (q (w 0xb0e2b586b4843f 0xb1618982f10c29 0xb7e2d885230475 0x1fc207cc09f01f1) (w 0x52c1b942e38232 0xc0e400827485e3 0x2ca025c1270095 0x15042e7412780fa)))) (q (q (q (w 0xbfc1da43118bb6 0xe1e03780f28627 0x154c2d884630559 0x21611a80851142) (w 0x177a156c4a509c9 0x9a407d43a78c76 0xec2134c3d5003a 0xfbc3f443c3862a)) (q (w 0x40608181010df2 0x17e217dc27f05f5 0x29a139c35f04e6 0x20410f40a7813e) (w 0x140c3da421f846a 0x87e0f4821e87ab 0xf421fac31d0235 0x148c18682f705aa))) (q (q (w 0x3242ed430d8b62 0xa642c043f98bc2 0xe8c2fa82f7000e 0xe4426e444b818e) (w 0x1344063884b0472 0x2041f644638b62 0x7660ec87d288df 0x4e2266c07b04e9)) (q (w 0xa441af413990c2 0xd0c2b142918c76 0x142e31285ca8a07 0x7340e781711115) (w 0x146606a87a8839b 0x464341815d0682 0x9dc36d82f88ab3 0x2642d8852306fe))))) (q (q (q (q (w 0xec2ee802100de 0x46408a82cd0a7a 0x46408882cd0132 0x44617182cd0132) (w 0x91e17282e9048d 0xb8e2d6806f0b4d 0x1f4c0ae811906e2 0x292172c1110f12)) (q (w 0x17742ac85e10616 0x1724116437184ee 0xdc42f288470832 0x17fc30882e905ce) (w 0x46404d82e506f2 0x4442ac815d0f12 0x91a04dc2a10526 0x2e412342e580de))) (q (q (w 0xc9416e817b0eaa 0x176c08c884706b6 0x9dc2e780a50bca 0xa4c2f085dd0616) (w 0x4443c4815d0542 0xb9c19240a58ab2 0x26e150809b014a 0x57408c82e506fd)) (q (w 0x26c04a87890c22 0xdf2052c1110f12 0x1e2404d80a5012a 0xd840ae409b8222) (w 0x4443e987890c82 0x15445340a58136 0xc4412b870d01f6 0x16f41fc80a50002)))) (q (q (q (w 0x1ec19185590232 0x18441af815d0c82 0x26c3c487d30642 0xca430040558222) (w 0x1c340ae407b86aa 0x1504101409b8222 0x127425882570ae2 0x8c41198443034a)) (q (w 0x184c2d0845708f2 0xefc1f7813d084a 0x1ec2ae857507e2 0xfe400085cf1066) (w 0x15642f085db0b7a 0x1ee04d81110bc6 0x1ea04dc03d0b95 0x1f4c08c815d0022))) (q (q (w 0xfec17040118222 0x9dc277841502f6 0x15e430487590042 0x159a03dc14b0b16) (w 0x1ec2f284fb1102 0x19a400085cf0296 0x176c08c85cb10a2 0xe5c13a801f0bc6)) (q (w 0x57402a87d30732 0x1e6203dc1110022 0xa8c00781d904ce 0x1ec01e805700b2) (w 0xe5c13a801f0232 0x57402a87d30732 0x4443c481110022 0x15e08887888023)))))) (q (q (q (q (q (w 0x11f423d84b10a25 0x173c0f4814708ce 0x1bdc13b827b0e3e 0x15e41fe8445088e) (w 0xb8c1bb40598b16 0x1bf413780950526 0x1ee3e9815d0232 0xff415b8059085d)) (q (w 0x1ec22186f480b3 0xee421280590bca 0x1554419855d0bc2 0x17742f1884f030a) (w 0x44400880570bb6 0xe1c3d840598ab2 0x1c3400f809500ea 0x1f4c02c83990c22))) (q (q (w 0x44088811902ba 0x254104405980ae 0x46008805700b2 0xcca02bc3991001) (w 0xeac1d6842f0696 0x16c442785350aaa 0xb3c15b82ed0886 0x2e420684270bca)) (q (w 0x77202cc5dd0bc2 0x15042e7866d008e 0x11e12b81190366 0x16c4291853501c9) (w 0x16402382ed0562 0x17841bf85dd04ee 0x1bc03687630bb6 0x7c07980fb0172)))) (q (q (q (w 0xd8c02b82750e1a 0x15408885590232 0x1d40088693012a 0x4440ae81110fa6) (w 0x3c2008c1110f12 0x2c2023c07904ba 0x4408c801d04c2 0x763e9815d0f12)) (q (w 0x3c452817100b9 0x1d402380f30282 0x4408c80d3012a 0x743e9815d0f12) (w 0x5040f98076808f 0x1d4400800f04ea 0x184445380d3012a 0x1f4c00e8047003e))) (q (q (w 0x4408c878902ba 0x3c08c841a801f 0x4bc3f8400f8022 0x7601884a88023) (w 0x1b6c339853705f1 0x16c4291800f0bba 0xdf41a9837e808f 0x82c259858a80ab)) (q (w 0x14fc033876a80af 0x22242e5405980ea 0x171439c835480bb 0x186c366846280db) (w 0x171203bc8330a76 0x137c143407988c6 0x27c1bc407b89ba 0x7a411140a58682))))) (q (q (q (q (w 0x3960b381648163 0x172a079c18f0b95 0x72c2e540fb835e 0xfe43f485e08223) (w 0x596162861e828f 0xa720b3c30b07c1 0x5c615984af0faa 0x14bc38582970afd)) (q (w 0x6162d8848b0c2a 0x129401480c50eed 0x88c119814f09ca 0x214428081e91046) (w 0x63e05c86e6829f 0x2c20d7c52d0f9d 0x22425740b18116 0x6140bc86670b7e))) (q (q (w 0x72e18e86148367 0x17a40d9854d10e5 0x7662d885350b9a 0x177c0ec808b02f1) (w 0x76628385ba82f3 0x1ed20eec3890b29 0x16542eb41cd839a 0x82618a85268407)) (q (w 0x7360ac83d50399 0x1714084807f0042 0x118a105c5b109a2 0x1d942ef42478df6) (w 0x7ac43084f884bb 0x132c25d41eb8402 0x50c010856684c3 0x172a133c421060e)))) (q (q (q (w 0x8e2137c1ef0416 0x177a03bc0770726 0x84013863b0366 0x1b9a0d9c5cb00fe) (w 0x82c0d942398042 0xbbc20688730c36 0xd7c2ef40c98192 0x1ea0d9c3810712)) (q (w 0x43414c8007070a 0x134c121818b0a8a 0x14d41d682d510a2 0x1ee3f483310b62) (w 0x186c13780770b9d 0x176c1fc85e10bba 0x21cc010829080ef 0x5e6177840d02f2))) (q (q (w 0xd7c14883810471 0x87c0bc85a48317 0xfe42f080c90b9e 0x8ea064c0770bb6) (w 0x177c18a8101077e 0x16c4291852f001e 0x3c2ef85dd028e 0x162080c0c90bc2)) (q (w 0x1d41348237107a 0xc043208051009e 0xe2438582770612 0x3c2ef81190fa6) (w 0x20c32585a50562 0x1ec297853500fe 0xfe4206804d0b62 0x3c2ef80fd02ba))))))) (q (q (q (q (q (q (w 0x13e08085e10192 0x177c028c3890a89 0x13c2e7808b001e 0x1784064800f0bbe) (w 0x1660e685ca809f 0xe9a03dc35b0c8d 0x186c010807f0116 0x1fc0b3408390e6)) (q (w 0x984010863b060e 0x1d1c1c0835b0bca 0x6c10a835f051e 0x13041fa83488193) (w 0x21cc01680270942 0x13c00d80c90bbe 0x1dc2ed83f90bc2 0x32404185ce8193))) (q (q (w 0x1de2f085db00ee 0x131439584cd016d 0xdb2041c28d06b6 0xb7c08180290b22) (w 0xe2408f83f3077e 0x14bc419853b062a 0x177400785df0b62 0xc0a05bc0770bc2)) (q (w 0xa34275809300ea 0xd6c0ae807b0552 0x18da03dc7d30f12 0x1ddc19c80210ca2) (w 0xe2403d85cf0116 0x13c07e835b0fa6 0x1dc00785df07f2 0x7ac1eb407b816e)))) (q (q (q (w 0x85400d82450f02 0x32642884b90cd2 0x22c3bb83390319 0x17841c480c90b9e) (w 0x32600785df0bca 0x322080c8870b49 0xfe42ed80b700f6 0x63a027c04f00ee)) (q (w 0xe642f780210616 0xa3c267865b0702 0x1de163827306be 0x177c2d280950cf5) (w 0x19cc2608381072a 0x1ee2ee86db009e 0x177c1c482130d71 0x1de027807b00ee))) (q (q (w 0x17bc18580b90315 0xd7c147865b0732 0x1c1c1f54095858e 0x22c09280b907c2) (w 0x1404a85df0712 0xb1c07e80770b9e 0x1eba03bc04f00f6 0xb1c03b80ab084e)) (q (w 0xc0203bc04f00f6 0x1aea03dc28b0646 0x256163807b079a 0x13c05bc6c70811) (w 0x32603b80fd02ba 0x3f43eb850505ed 0x4962ee85b10a46 0x22c28a8281029d))))) (q (q (q (q (w 0x1b6c092804d0b9e 0x13c20685dd07a6 0x177c1c4815d0bb6 0x25403b80fd001e) (w 0x1dc3e9815d009e 0x193a03bc0c901fa 0x54204ac8330a76 0x58c00480c9855a)) (q (w 0xb6c37685ea8013 0x17f40048566824b 0x9bc3eb83ed018a 0x103407e8215009a) (w 0x2642886690bba 0x1b8c2a880291095 0x4940a3c3c909ba 0x173c33987690722))) (q (q (w 0x13c1cf86fb0012 0x17742f285db06f6 0x1344419855d0a76 0x2603b85b10a46) (w 0xa040a7882b06b9 0x22c31885150652 0x177c2d8852f01fa 0x3bc2714125801e)) (q (w 0x9e4140832d02a2 0x7540e982b50576 0x17f438a85670586 0x173c02687d70db6) (w 0x3c2ef8389024a 0x214429186690012 0x176c2f285dd0b62 0x1dc027840d01fa)))) (q (q (q (w 0xb041a383c88013 0x3fc12b83d681df 0x9dc145836d07b2 0x16c4334852f04ce) (w 0x4641bd804d10a2 0x422092c00f0bbe 0x2241968027018a 0x99c13b836d06d2)) (q (w 0x1304185831d0636 0x1342d8852f0712 0xf3419d82fc829f 0x49419186410c6e) (w 0x1e240ae807501aa 0x19a41bd80fd029e 0x48c2cd885109a6 0x1794419853b0712))) (q (q (w 0x2c40a18420824b 0x140409285cf0672 0x1d1c2ef88510712 0x13c1bd80090bb6) (w 0x2e4189400980ee 0x49624585c5077a 0x129a05bc0b702b9 0xe240a7c5c50172)) (q (w 0xbfc2ef41518116 0x2436d84c10762 0x3f43eb85dd009e 0xa0406441678036) (w 0x316121836d018a 0x1e040d1820109e9 0x58c06280ff07ae 0x14bc33481bf0386)))))) (q (q (q (q (q (w 0xe242d8885109a2 0x1f5c0b3800f0bbe 0x2420680fd0bba 0x176c00d8183042a) (w 0x193a062c0770bca 0xeec1de80d502ba 0xafc32c82b10d76 0xd1410683fb0b62)) (q (w 0x60c06280a10bbe 0x3f402780090036 0x28603b85e50bb6 0x1da41c88727028d) (w 0xe7c21583fb0ce6 0x13442e785e50bb6 0x1bec42785550b62 0x316419853b0bba))) (q (q (w 0x177c1c4808b02c9 0x3162ee85cf018a 0xd2c36f82d10791 0xca413c8585077a) (w 0x4741c486310a2a 0x14bc062800f0bbe 0x241cf85dd0b62 0x2842e78077009e)) (q (w 0xdfc03f8124818b 0xd7c14782ff0702 0x3560a885de8193 0x2842e780090192) (w 0xafa004c04f018a 0x146402740c587f6 0x16c429786310652 0x173c00785df0712)))) (q (q (q (w 0x3f4050800902ba 0x13e194806a8013 0x1ae2ae83910ecd 0x1da437d83910a11) (w 0x632050c3150ce6 0x111422b40ff84ee 0xedc1fc411d85a6 0x21cc2f041258172)) (q (w 0x58e18386d30042 0x185422b82db1091 0x58c18584c107a2 0x167c2088277001a) (w 0x20cc2ae85e3084a 0x5962ee858b0af2 0xfe43e8803d0ac9 0x11942db41678172))) (q (q (w 0xb1c0bd85e107f2 0x176c21d843d0562 0x4220bcc5b10a6a 0x9dc0b386910ea6) (w 0xc2c18f81630b36 0x5e422187ff08ae 0xee405085dd02ca 0x14ec2f184250bb6)) (q (w 0x16c426888330aba 0x10b4004858b0af2 0x484027812482c7 0xfe405e85af07a6) (w 0x162c2b485db0172 0x173a027c84f0aaa 0x1bec23181258002 0x59e419853b0bba))))) (q (q (q (q (w 0x46c01b83930245 0x18340c181870942 0x14d4419853b0b72 0x59c177875d0b62) (w 0x15542f2811d0bb6 0x9dc419855d109e 0x109435f8411001a 0x842c585790bc6)) (q (w 0xe440a385ce801b 0x19cc3b486fb0002 0x16e20a3c5db0bba 0x142a0b3c0210eba) (w 0x340a381670306 0x155408e853b0bb6 0x9dc419855d109e 0x109420881430b3e))) (q (q (w 0x17142c585790bc6 0x179402781090042 0x58c2d884d10d7e 0x112c3b4400d8012) (w 0x4141ee404f862a 0x51e1c483150f4a 0x80a0b1c1f10fd5 0xef428e41678712)) (q (w 0x5e628d87690702 0x9d20c3c3510d71 0x1f420c5c6110d7a 0x136c08d418d8042) (w 0xe041c9840300da 0x7742ca81650bbe 0x178c2ed800d0142 0x14ec21683f90bc2)))) (q (q (q (w 0x1b600488330aba 0x173c19483e71095 0xe44000847709ba 0x16542ef83810726) (w 0x178c006866703ba 0x186c2f2840707f2 0x16c429a85db0bc2 0x51a036c00900da)) (q (w 0xc642ee85df054e 0x176c05c80bd0b5e 0x19cc03583d0817b 0x9dc2cf406b9066) (w 0x1fc215837f07f6 0x14ec269854b020e 0x2f417f81790a86 0x242ee800d00da))) (q (q (w 0x2f636d84c10bbe 0xb1c1ab85030c85 0x1ae20a3c0ab0fa2 0x4ec0a38641050a) (w 0x3405e80ab058e 0x173a05ec06d0012 0xe240a7808b041a 0x34036842b0bbe)) (q (w 0x3605e8009080e 0x9fc4148089034d 0x14d429785230b1e 0xe342c1406d8b62) (w 0x40c01780290ba2 0x3c2ef83ad05f6 0xf9415b85eb005f 0x2f600785df04fe)))))))))) (q (q (q (q (w 0x51e13582d70a11 0x53e22282d708ad 0x40c044817107d1 0x148c05e85d10572) (w 0x162c2bc85b10a6a 0x22ac017800f0bbe 0x177c1c4806d023e 0x14bc419853b001e)) (q (w 0x1c8a017c5b10a6a 0x1094287406d82ee 0x9f4195806d0782 0x1454318802104ee) (w 0x173c04581af0eee 0x14d401785dd0002 0x16c42c585750a5e 0x178c2f083f91066))) (q (q (w 0x3c2ef83890012 0x40c152402f801a 0x178c2d885d10a46 0x3c2ee85df0712) (w 0x13fa036c00d0012 0x50c0a585cb007a 0x1f4c2f185db0162 0x173c00785df01fa)) (q (w 0x9dc004800d0002 0x15b40a785e4807b 0xd341e9850f0c66 0xca401e84250c42) (w 0x14bc27e827d0c62 0x145429d855d0aea 0x57441985b10b16 0x177c1c480fd0bc6)))) (q (q (w 0x42e7802f001e 0x36004800d00da 0x16c429183670c3d 0xdf419a87b8805f) (w 0x81430a403d86f2 0x22619c806d8c3e 0x2c60a187570765 0xf2005c3290015)) (q (w 0xe6c146403d8c22 0x18c416a8702817b 0x14542c282790502 0xe0c00c85b10a5e) (w 0x1ddc2918715047e 0x7ec08b0b62 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1884343),(2,1058445978594639987),(4,15503671327),(5,846849522110484114960512827464),(6,1523743),(7,1761313),(8,118208171581585),(13,15503646766),(14,2914819776668208791567),(17,1360112928807968785),(18,91277847339953085911261201),(23,391856600438267918),(24,213860313587727),(27,2877899249878648832006),(30,8523382168583398432918),(35,118211325640718),(37,15827522603969639751694),(38,127005874872366),(39,7140235210873184433984265890553883),(40,63228026216470),(41,3947868971642803986461),(42,968387732626915470),(43,282282369328673176275783090214),(44,1040432129304018990),(45,6899870500373311791134),(46,113810192195630),(47,119857236893723),(50,1058472916629209118),(53,477438190719459360),(54,7637843807622633086998),(57,968376734893424754),(59,129208119935007),(60,225328966239105987573581078554),(61,1040445326933696657),(62,118210050777247),(65,581901641457230741620535795826),(66,517962341498150937),(68,69823103431138356519755798),(71,102814941667361),(72,102815008759950),(74,6174728224),(77,113809185431598),(80,13578388963600093536288),(82,120411020517535),(83,127008291610783),(84,118210050842783),(85,129207314276466),(86,571994192503022884788084400151),(88,1040440371479773223),(89,69823362131476081516896302),(91,120407127375905),(93,123623216840921568749264910),(94,1058472920589451378),(95,103909955985435),(96,34760565182894980355907613),(97,4243165518152532975645),(98,124801751007274),(99,10551947481160811274251),(100,69823546725036846611693599),(106,986405969829560351),(112,14905446625006609326090),(114,1360118426701742121),(116,1040432130981847154),(119,38385900738543650610322938611429343260),(121,102815948431406),(123,8117346603139205382289),(124,1058472920454783090),(125,842268248410013742),(126,225331384238350694620005130254),(127,1053962173464240143),(128,1540314641283465271),(131,1288047087694594070),(132,1288047087694594062),(133,1288047087694561294),(134,1288046537603203086),(135,720663361888641039),(136,1058448728111824942),(141,213311497658440),(142,13578434000146190319693),(144,120410617389210),(145,193519952322577),(146,1884214),(147,69822365953252905672663086),(148,48383813427217),(156,1918673077040220200975),(157,1058466322915647630),(158,202325575204912),(163,13577281076441821904973),(168,986336150841196575),(169,113810125070481),(173,1040455772025569327),(174,10604478497),(175,8671005645374336917646),(177,824258247879999602),(179,8486321991716576870432),(180,10994750418568285085706),(183,1040455770481934478),(186,1017933926738837618),(191,3947837444795876573190),(194,34760380859587575962779680),(195,12987566294214371893280),(197,7933054828629254676630),(198,1058466322848104463),(200,6145825153060858341837383464468486),(203,1058472920119418994),(205,124258908258418),(207,63779392602162),(212,842273745968218226),(214,130307833036971),(215,15533140412437671641110),(216,120958896480365),(217,15503843417),(226,391843406298734618),(227,134155586125875),(229,5906178080),(236,470998320466051795553780915749505871372314),(238,62679075708960),(239,1067473522640003259),(241,17833685210871661313736710),(243,1612351895698726950),(246,4206118886174890213382),(247,355810211233259546),(250,12148170866),(252,111834272426527470155358258),(253,12282388594),(254,12550824050),(257,8486321991716643979296),(259,102815746965618),(260,481941791085092943),(263,1022573837773095336522956595222),(264,15168135282),(274,206715971493944),(275,109411771653779054783848495),(277,193527871668256),(288,108207494967663784778072111),(291,871537293634231813799214833687),(302,127007485272150),(310,25995004526041467670028294),(311,8523219964218478682138),(312,13208386729563971313711),(328,1040449725315358862),(330,70730646931632093518160014),(333,50030933434397),(335,6979977264),(339,126458200178759),(341,134704066871402),(343,1908873),(351,58830449360938),(352,8523382166934332252302),(353,360331405596942367),(356,14362542169),(357,130305953980587),(358,10470228001),(373,12550643826),(376,11437445244293988343833),(378,26599578134329822517215302),(381,463918595677175822),(390,43435876941838),(391,224306009874511),(393,990912328974418034),(395,193523710885920),(403,842273747042017394),(411,968391028141899890),(414,86871619870750),(415,134154512908402),(417,14430134386),(428,69519064483545852848431127),(429,129208120270962),(430,4243233054552609906714),(431,127008090284239),(434,102815075917981),(436,1540279456911474758),(437,1540279456911474710),(438,1540279456911376406),(439,8670956117324985524369),(441,1396163716931960857),(442,13825179736),(445,15705333875),(462,1040455773166624918),(466,134704335839346),(468,193520220766225),(469,1558296054712582170),(471,8154447287109207810198),(473,6980042808),(476,15436898419),(481,8080619703639388446734),(482,224306613780509),(483,127008761110697),(484,3431499767861029175324),(485,14832853192),(487,129207314784410),(488,6174670880),(493,1099007517198532722),(495,842273746773524594),(497,945869733147590762),(500,12322888959833724805134),(502,355810211233259542),(507,124259109585010),(514,16376414322),(517,103366643630194),(519,7261360160768925175141195976376392),(523,1099002568590942322),(526,1040449725315407986),(527,124256962101362),(531,129208119681138),(533,124259512541298),(536,13355929156955920621615),(538,846816880043695580120248672326),(539,113259361722383),(540,16375799922),(543,1062978719843836079),(548,8486322008206566809616),(549,55501069823451235724832934148880719899),(550,120960977428594),(551,130307833036987),(559,8523364149784896331926),(564,26391433527334),(566,120960977617055),(567,2914833287466285522969),(568,515045622238861879591110434838),(569,15167873138),(570,103366643654770),(571,1017932277471658098),(576,118761685508210),(577,1053945128820097138),(578,16443400371),(580,120410080772283),(581,6174736416),(583,100616455323807),(586,1540287703248658454),(589,120960977199218),(591,70730204155699231377842190),(592,26105430022),(593,3837319114888812216342),(594,26373865478),(595,8080367507011749019670),(596,213308745809960),(597,4206118886174890491944),(598,27179171846),(599,27447607302),(602,1400676665629884454),(603,8486430115495793778730),(607,945853785933807672),(608,5839126560),(609,206715971493975),(610,1058473471284396146),(611,5839118368),(612,3383583),(615,1040449725315604622),(616,3514655),(617,3547423),(620,218256548134952),(621,3187043),(622,213310893555784),(623,3187015),(624,12617998506),(628,3350827),(631,463901001343385614),(632,102816619053134),(633,3837283081693209870350),(635,103366643802285),(637,91277847448039477437923375),(638,3449143),(640,3547447),(643,10551929453568162258970),(646,846779546565034098),(647,113643233369846693596069960),(648,7018293144695921463842028973703194),(649,224306009833544),(650,396364600662482975),(651,10551929453568162258958),(653,193519952715808),(655,124259243876466),(656,3481935),(657,3514703),(658,1058448728514576498),(660,3383639),(661,986407080079573106),(662,3449175),(663,3514711),(665,120410952949874),(666,3514715),(667,118207567044679),(668,109416273159295822887477290),(670,10470162465),(674,517963990832963606),(679,1040427732532715665),(681,30790016974870),(682,3416427),(683,3481963),(685,96768164479022),(687,369),(688,96218677321870),(690,8670987648569691291822),(691,11142315338119445266446),(692,3449203),(694,193520221225037),(695,113808983597127),(697,86441553801710807428620317),(699,6912925752),(700,3449191),(706,6174736463),(707,118208171581593),(708,1053962721878794287),(709,420),(710,424),(711,4243215057748501389391),(713,86871620321313),(714,62679075717152),(715,4243160996958571937803),(716,91282533294879697443012622),(718,183623744012302),(719,196828017213510),(721,963870386419859479),(724,47832447205401),(725,7785349176),(728,428),(729,8523413693229088161951),(730,100065759084566),(732,1035891143395065898),(738,17594266632214),(745,927842140230508701),(755,981897974370271261),(761,9664077871),(765,1058466322848489614),(766,11142315338119512449038),(769,126454038577241),(773,3449209),(775,522465940655767584),(776,119311441690777),(778,5906235424),(782,927837191353401366),(783,17594266599438),(785,481918149437308975),(787,477437642238148614),(788,50033148035101),(790,463901001410535438),(791,3481959),(792,12617969311018801094687),(797,1040449725315334286),(799,6912868400),(802,11142297321521979711530),(806,10738720910),(807,193520221216800),(809,8486434619096563007647),(810,102816283861146),(811,932341340871843994),(812,3514721),(814,120410416455834),(815,3481903),(816,303),(820,3547439),(821,120409073991837),(824,117659958714422),(825,5906227232),(826,932341891634380959),(827,87971601817753),(828,102815075917977),(830,10551893420373096783894),(831,932341340804694166),(834,3416411),(840,196819494158374),(842,102815008759953),(844,1053962723422486682),(846,103366643867802),(847,1819482840048721960),(849,102816753819802),(851,234211372563513350),(852,202317052108817),(854,1053962723153674399),(855,120960977617083),(856,193519885615136),(861,14765744330),(863,128658296430691),(866,10201727009),(867,121510733004833),(869,120410952949902),(870,1585317101915709472),(874,120410617782426),(877,1687633),(882,120407127711777),(884,1040449725517127830),(887,129207784562893),(888,936862535235395729),(889,788217356233130129),(890,202317388120143),(893,193519348686880),(895,3246982767184114343958),(896,14497276083),(901,12618090910408166268998),(905,1504258906229694478),(906,183623744045070),(908,1504258906229694538),(910,118761685827735),(911,972895730301067417),(913,6174728272),(914,120960977617053),(917,127008761258150),(918,120409074057373),(920,113260301525022),(922,14631010397),(926,8560329705972183711912),(927,102816619479190),(928,12215058489),(931,127008761372879),(932,1062970472500002995),(934,129207784661199),(938,517946396431958042),(940,1058460275534569670),(941,69823804902827259978784790),(945,127008023109787),(948,193520221151264),(952,287),(953,824246703410585742),(954,932333094467453073),(956,10671595673),(957,8080642292014457733263),(958,1058448728716075162),(960,481917599077490714),(961,1824007878944710662),(963,102816485294234),(964,10604445729),(965,1058449279075868826),(966,120410416210079),(967,1040455770481967273),(968,936862535235526815),(969,1053962173465280654),(970,8670987648019868377263),(973,1040428282691272873),(974,10551947455322220896270),(975,120410080764061),(976,120410617741466),(977,57181517660198),(982,846779544954421390),(984,1035946125889749142),(987,100615985512590),(990,1666447868322136114),(991,111829918476942290041921591),(992,11437499272096421175334),(994,120410080534685),(995,202324166148144),(999,12618554848791562485782),(1000,1058466322848104590),(1001,10604380193),(1003,113260301246479),(1010,101716571013289),(1011,12550774954),(1012,517964540790104090),(1014,129207784300717),(1015,12322906976431257542726),(1020,102816283877533),(1021,100616052662429),(1023,202317388111920),(1028,127008760987814),(1030,824246703410593945),(1031,100065759387671),(1033,129205234262191),(1034,14698496157),(1036,968374535332282392),(1038,100615985537169),(1040,468422193693638681),(1041,11437499272096421175318),(1042,102816485359770),(1047,1558295504352665629),(1048,856711332602670283501880361034),(1049,413),(1050,224853953536044),(1051,12550856861),(1052,10738720783),(1057,788217906391629969),(1061,1751930493697449994),(1063,416),(1064,432),(1065,32989308665882),(1067,1396146124410445865),(1068,117581244339748101895807014),(1070,13355924648405873582125),(1071,1000367381624130189909299658792),(1072,222654258995215),(1073,11142099159290017587238),(1079,98416962257038),(1082,120408805474463),(1087,111829881506892948957519927),(1091,1540278906014588953),(1099,12685107368),(1108,1245273),(1111,26296239753169157199421450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565332,get4 s2565332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x40e0ea81d303c5 0x1a4208fc391081d 0x21c0a6861f000e 0xf42003c58b0af2) (w 0x80a0a3c31b028e 0xe4c0e5414d8ce2 0xb40f2817e829f 0x162c27e861f0446)) (q (w 0x8840ff81ec82cb 0x4c0a5802d0446 0x67425680e082e3 0x414277862d002e) (w 0x15740a34017810e 0x6438a40e19066 0x62a00cc0290212 0x9d414486110e3a))) (q (q (w 0x41c0b8810a8053 0x12f2083c4d30a02 0xd60018035094a 0x42e046862710fd) (w 0xb0400a80c507ed 0x86c2b38021006a 0x124428866905de 0x972024c1e10306)) (q (w 0x16c432c848b0c9e 0x67c0d88432818b 0x15541de83a10746 0xef424d4147909e) (w 0x96c00e856682e3 0x7a431180c104b2 0x137200ec8510cd2 0x53c2ca839101c2)))) (q (q (q (w 0x14c428082f08183 0xe041af860281c3 0xe3c04241778592 0x5e62128820810b) (w 0x1120bfc1950b95 0x6d40204045836a 0x62e0e485ca8083 0x172a0c7c1b50331)) (q (w 0x5642e54195839e 0xe601c85ca82b3 0x172a01fc03f0b95 0x76c2e5415582aa) (w 0x6762b085ca8333 0x172a0cfc1b50e79 0x1f942e541a38f36 0x6c63ca85ca834f))) (q (q (w 0x172a0e1c67f0b95 0x13dc2e541c98f22 0x7360da861c8397 0x120a0e7c1b50ac9) (w 0x210c2e541db836a 0x7ae40985ca83c7 0x172a0f6c78b0b95 0x1fb42e541f18efa)) (q (w 0x81633a85ca8403 0x172a105c6570b95 0x1bcc2e5420d887e 0x16e02d85ca8427) (w 0x172a10fc78d0b95 0x194c2e542378f1e 0x8ee29285ca8473 0x172a074c0e90b95))))) (q (q (q (q (w 0x2b42e5423f8b66 0x5be0b785ca815b 0x172a121c45f0b95 0x1f42e542458a9e) (w 0x49e09385ca80fb 0x174a0afc15f0b95 0x3c2ef41b5836a 0x46441c83e884b3)) (q (w 0x39c429425b84b2 0x9dc05840e781da 0x3b600685bc8163 0x9762bb825900d5) (w 0x1a42130c3b90e99 0x1bc40a5826784ee 0xc7c0e8859b040a 0x110c22b84590616))) (q (q (w 0x16d2102c425087a 0x1740e1812d00fe 0x13bc01a822284d3 0x17c134814b0d52) (w 0x5ec3aa80b90196 0x15742808579040a 0x7a441988510b16 0x8542ed85e30bc2)) (q (w 0xbbc1dc80ed001a 0x54457403584c2 0x69438c84950e26 0x14bc37a82590462) (w 0xa7c12e855d0a46 0x20cc2d8842500d6 0x10b42f186db0bba 0xe042404035806a)))) (q (q (q (w 0x4640ee85950bbe 0x216202fc5e300ba 0x10942c580c10af2 0x6f2102c42d0183) (w 0x15c334817d03a6 0x9640a5842510a2 0x178c02f814b040a 0x176c0768035085a)) (q (w 0x1b6c03585dc806b 0x15e01a842d0bc6 0x17742d8852304b5 0xd402b85e30db6) (w 0xcdc014403581da 0x15e33b853c8053 0x17e10e8479038d 0x20cc2ba82250f82))) (q (q (w 0x10441fd88510a02 0x162c2bc84250296 0x5f6153810080d7 0x1f420c0c1810b2d) (w 0x87c2de41c781b6 0x16f401f81c6840b 0x16f404f8242838f 0x17841c48184844b)) (q (w 0xbbc01a840d0487 0xd403b81c70bbe 0x71e01a8077044a 0x96e01a80770b79) (w 0xe542d787790b49 0x17742f086730c52 0x96c053825d8db6 0x1772130c035038e)))))) (q (q (q (q (q (w 0x177c0e38269898e 0x1de42d741c784c2 0x16a439185a501ce 0x96408c805d0db6) (w 0x71c12d85db03d2 0x169404c8046838f 0xc5c0d98395086e 0x61c12140118022)) (q (w 0x61e1c482690ce6 0x1cd431480c50db5 0x29c12dc5af0bc2 0xd4419853b0022) (w 0x20cc29d81870bbe 0x1dc0e385bd081a 0x43c38a40a7806a 0xb1c19485dd06d6))) (q (q (w 0x1f141e983b50562 0x60408540d181a2 0x96400785e10f9e 0xdd4185836e8217) (w 0x16bc29e80e70e46 0x42c06882590712 0x7a412c842d0712 0x15a42d8852f0a46)) (q (w 0x10342ed81190b16 0xd403b81c70b7a 0x52411140a7814e 0x1c420f40d1811a) (w 0x8fc0aa8141032e 0x19407c835b0402 0x42e053803500ee 0x11e426f800b07b5)))) (q (q (q (w 0x122c2d5811b0a5e 0x73c2f085b1029e 0xe241ad840d05de 0x42c07c85df04d2) (w 0xd4053807700ca 0x115443188348017 0x20c28785130286 0xf042ba8669025a)) (q (w 0x53c12d848b077e 0x1784260883310a2 0xe241ad81cf0dde 0x19408580f90bbe) (w 0x1d0401a80a700ee 0x9dc0ad4083842a 0x9a2087c07f06da 0x3e42ef800b0106))) (q (q (w 0x29c01a807700ca 0x140402f400b8bb6 0x131202fc8510b56 0xecc03bc1430846) (w 0x67a02fc35b00be 0xd6c15784c502da 0x1d0408780b48107 0x16c402f852f045e)) (q (w 0x20c12c81190712 0x3c05e810b06b6 0x29c10a80350016 0xd60b581408017) (w 0x208c14a80990e81 0x1d5405c81c300fe 0x87c11c817b0f26 0x21442808215007e))))) (q (q (q (q (w 0xca4236405f8016 0x1afc1e8846b077a 0x20e2c585690db6 0x14ec2f680a10be1) (w 0x20a04cc8330aba 0x3b42ed81e900be 0x3b402f825d0016 0x464356405f8bb6)) (q (w 0x162c2b481f88107 0x17404181e9001e 0x3b402f81190bb6 0x114c218405d8016) (w 0x179435f824109f6 0x19a42ed82150bc6 0x15542c5857910a2 0x17602e800b109e))) (q (q (w 0x1d1c02fc2430bbd 0x28620682ef040a 0x146c2ef83810149 0x2842ee826904ba) (w 0x242de88330a76 0x286005805d06f6 0x30c2f082050105 0x16943bc85af01ce)) (q (w 0x2c00485bd0b52 0x28412c85db03d2 0x15c362408380ba 0x16f201cc0390232) (w 0x3ba004c05d0012 0xb5c07582430076 0x177c30a8317030a 0xbbc3a381b3018a)))) (q (q (q (w 0x53c419853b081a 0x177c00885ae80af 0x15c2ee8269003a 0x14ec02e837b10ae) (w 0x2442885011066 0x2c2f2862306ba 0x2604185db03d2 0x761e9807501e9)) (q (w 0x128423d829709b9 0x1efc38587230ada 0x742f080cb028e 0x14ec1c485a90b4a) (w 0x15a42d8852f1066 0x16bc05c81e90b16 0x188c02980d104ae 0x17940f4818306ba))) (q (q (w 0x20c42885010bb6 0x2412c81190016 0x1de441785ae8013 0x11dc2d285e10652) (w 0x177c1c083950856 0x16f42f181dd0b2a 0x14d420380090bb6 0x15e005800d0b62)) (q (w 0x16f408c80390c99 0x17602b800d0073 0x11fc10c834d06d5 0x20d400985710f02) (w 0x8c40e982830d4e 0x13bc1c486910466 0x52c03584c309f6 0x19a441985750bc6))))))) (q (q (q (q (q (q (w 0x15e42d8852f10a2 0x96400481830b16 0x15c2f285db00ba 0x14cc12e40138016) (w 0x340048013044a 0x9dc3bc810080af 0xc2c10281c904b6 0x15c2ef84c104d2)) (q (w 0x4c00685b10a5e 0x14cc12d405781da 0x3b400980090022 0x4602b85b10cb2) (w 0xda4228834b0a1d 0xc1c15882770866 0xc2c18d803b060a 0x1304134864f062e))) (q (q (w 0x53c00885df0712 0x176c00485e50306 0x16c432c852f01da 0x213c2aa88330aea) (w 0xe4008c00b00ae 0x1de43624039801a 0x100442e405782a6 0x135426b84db09b2)) (q (w 0x960eb802480bb 0x89c21982b50791 0xc42fe406b8306 0x1ac222845309ba) (w 0xecc2d58429069e 0x213c2aa88510cd2 0x8c402e812a8063 0x9401880e5046a)))) (q (q (q (w 0x38c02b85dd0b0a 0x213c2aa88510cd2 0x10342f285bd0306 0x1782012c2590712) (w 0x14bc417836b0092 0x121a018c5b10a6a 0x11e4234843108a6 0x66c19f821707f6)) (q (w 0x15544198575097e 0x1260f08183109e 0x159c234802b0205 0xc4046821b0bba) (w 0x14c024832906d6 0xe24012853d0b5e 0x14bc428866904b2 0xe42f281830b62))) (q (q (w 0x24009800d0bb6 0x221a004c00b0022 0x140411a83730162 0x2e2d8852f10a2) (w 0x173a006c0090249 0x27402c40118012 0x34076803f0022 0x9614a87928027)) (q (w 0x2074185813b0e69 0x196418b86150076 0x3406285b10366 0x1012015c01101da) (w 0xc6216835b0556 0x19a4010803b0b31 0x21440a180db0f6e 0xdec1e380131012))))) (q (q (q (q (w 0x44015800d01da 0x177c0c285e08027 0xdec20682ef0e8e 0x340d980130056) (w 0x4c0b880c48027 0x96a009c00d01da 0x16c432c8317103a 0x6cc00980ed0022)) (q (w 0x25c3ba4013801a 0x1fec08c853d059a 0x3b400985cf0232 0x1ec02040138012) (w 0xb1c35d83cb0bf6 0x9dc3f785c28057 0xcf440c871f0a56 0x19cc2918381072a))) (q (q (w 0x201cc3150b62 0x6e00485cf0036 0x1692024c0970425 0x10dc1ca81150262) (w 0x177402386730042 0x3b405180130036 0x4c13440118022 0x14f2008c0110bbe)) (q (w 0x442e781190ff6 0x334166401b8012 0x12608c804903c6 0x21d42f087350fd1) (w 0x46440680b9036a 0x96400980090b9e 0x19842b340138022 0x50c00984270bca)))) (q (q (q (w 0x20343b98021091e 0x20742ed8049059a 0x173c076800d0232 0x502004c0090022) (w 0x6c076400d82ae 0x4611e80098012 0x5fc22082c70bb9 0x77c27040138012)) (q (w 0x57c01082fb0bbe 0xee422082b1041a 0xee4009800902fe 0x2ac0af40138bc6) (w 0x4e00080130012 0xc2c260811f0c29 0xac413b811d0602 0x16e42cf814f084a))) (q (q (w 0x15742f285e30d7e 0x16342ab862f1066 0x113c24e401b85de 0xf4c090865d090a) (w 0x2406b82650e5a 0x5ec009801a8093 0xbcc05d83c480a7 0x16bc2cf86fb0ed2)) (q (w 0x16f435f85b90bba 0x134c419853b0b9e 0x15e2c6862f10a2 0x16e402b82b10f3d) (w 0x1d2202cc0090132 0x1cb41e981210596 0x2406b82650f3e 0x4c029805880bb)))))) (q (q (q (q (q (w 0x12402e405382f6 0x126009805302ba 0x744084804b0b35 0x6540c580210136) (w 0x16f42f181e70286 0x18bc2d885af0bca 0x2144269815d0b1a 0x69427481888097)) (q (w 0x1da409e8457078a 0x16bc00c814f084a 0x178c2ee86db00ae 0x20cc2ae853b0b7a) (w 0x1634290885109a6 0x6604c801102ba 0x124335815d0096 0x22024c0090026))) (q (q (w 0x97c004405383e6 0x1660c9800880af 0x22035c17f0011 0x37c004407583fa) (w 0x20e06b800880f7 0x22046c0dd0011 0x33c00440978496 0x28e06c80088143)) (q (w 0x22052c0d30011 0x94400440a7849a 0x2d612980088163 0x2205dc24f0011) (w 0x95400440bd84ca 0x31607980088187 0x22065c1f70011 0x92400440cd84c6)))) (q (q (q (w 0x34633c8008819f 0x22069c3df0011 0x81c00440d78d5e 0x36e270800881b3) (w 0x22048c0910011 0x3ec00440dd8362 0x38e335800881bf 0x22072c73f0011)) (q (w 0x122400440e78d46 0x3b6412800881d7 0x22077c1cb0011 0x1a5400440f3889a) (w 0x23e047800881eb 0x2207cc69d0011 0x76c00440fb88ea 0x40e0f580088203))) (q (q (w 0x22085c1ed0011 0x834004410f83e2 0x46e2868008822b 0x22088c1110011) (w 0x1cb4004411d89e2 0x49644b8008823f 0x22095c7ad0011 0x44255412d8352)) (q (w 0x4ee3fc80088263 0x2209ec5890011 0x16c00441438fce 0x51e28f800880b7) (w 0x220a4c23b0011 0x84400440a98152 0x56e3c3800882a7 0x220b5c3650011))))) (q (q (q (q (w 0x440b4417185d6 0x5fe205800882d3 0x22039c0730011 0x49c004407d80fa) (w 0x2ce0598008824f 0x220c0c3270011 0x20dc004415f82be 0x2632a80088307)) (q (w 0x41a00bc011002d 0x6740a040118022 0x37e0ad80df020f 0x141c28b80b90042) (w 0x6b41d2849c8313 0x47c1e9865d0242 0xc4a090c083017a 0x5320c9c4170922))) (q (q (w 0x5460c985df02a2 0x5d42ef85070299 0x101c0a880b9012e 0x1242de885109a6) (w 0x6240b3414d8026 0x177c42884d30b7a 0x12400984070856 0x484071414d829a)) (q (w 0x534024801302ba 0x53402e815c8027 0x38c0ae40138026 0x4e000814d0026) (w 0x572024c0ed0281 0xef404a405d823e 0x45204ac07101ae 0xee4071c10b092e)))) (q (q (q (w 0x47e0bd801a822b 0x26c0124121822a 0x454090800f0fa6 0x2f402541218026) (w 0x12e08a81210162 0x179204cc5390131 0x155c0bd81158a72 0xee402580dd0b1a)) (q (w 0x57400c41218026 0x37409080b1017a 0x661dc80130096 0x1e741d58015006d) (w 0x16bc00380bf0752 0x17842de85e30e6a 0x14ec42884d30b9e 0x2f42d885351066))) (q (q (w 0x56177817f000f 0x52025c17102b9 0x5600c804b0026 0x2f400387350ed1) (w 0x1e2003c8330a76 0x178c2ca804f0d9a 0x173c2ee85e10b7a 0x20cc29d885109a6)) (q (w 0x1e60a785b10a46 0x64009800702fd 0x178c10485e08243 0x48412c85e50bba) (w 0x36403580150026 0x1ac08f40158032 0xe2404582028033 0x101c2e281470bbe)))))))) (q (q (q (q (q (q (q (w 0x5405c85bd00d6 0x3fc08640198032 0xe24035808b0a2a 0x6412c85cf0b7a) (w 0x2e4009885109a6 0x1c06d4015802a 0x6600a8013000f 0x1512053c075014d)) (q (w 0x9642f085bd0116 0x3fe12c83890b9e 0x3fc05380bd02b9 0x5600980150032) (w 0x155c0bd806b0131 0x1c00a80130b1a 0x4c03c40078026 0x8aa003c007002a))) (q (q (w 0x145402d40138e6a 0x17743e9838904fe 0x1c2e782590bc6 0x22c2e74007802a) (w 0xee406e40158c3e 0x16e05e87348033 0x3ba003c001000d 0x38a03cc141019a)) (q (w 0xe242534099811a 0x2342ef81c300fe 0x177c134800700fa 0x1ab206ec00700fa) (w 0x26406e81190416 0x26600383b9011a 0x6600c803f02bd 0x177a012c03f0049)))) (q (q (q (w 0x1f4012403f84d2 0x17841c4858e804b 0x942ef85e30bba 0x1c04c807d0032) (w 0x1c05181488033 0x640a940078032 0x1e0008007080e 0x6603583410d31)) (q (w 0x3b200ac0150b79 0x8400a402583ea 0x5cc0b6818a802b 0x37625a82228133) (w 0x134408480030b89 0xc7c26040038b62 0x5542ad81990b36 0x177c06280150092))) (q (q (w 0x43c1bd80070e8e 0xe2421a404980ba 0x543c9827700bb 0x1d1c2ef85b10a5e) (w 0x1742ef40e386f6 0x38a02ec5b10a5e 0x9dc3c940e3821e 0x38c3e9809b00ba)) (q (w 0xdec00387470092 0x15cc2f04049821e 0x16f42d884d10b9e 0xcfc07983430bbe) (w 0x2424984990b5e 0x126024804b0176 0x640b78021093d 0x240a08155007e))))) (q (q (q (q (w 0xdec062800701da 0x6608780490b7a 0x64004c00902b9 0xcfc1a1803e8033) (w 0x6402480bb0926 0x172004c0c30012 0x108439582770f42 0x1c4035837b0e8e)) (q (w 0x24029814102aa 0x177200cc007018a 0x108401082770b3a 0x14c0a0815502de) (w 0x148c1bd80c5000e 0x2400c806b0b62 0xfe05785928033 0x66004801900e9))) (q (q (w 0x12609a80af0009 0x68c0d380990332 0x42c00380bd00f2 0x64034806302b6) (w 0x5406f40538012 0x6400387470bbe 0x50200ac05306f6 0x14e00c814302b6)) (q (w 0x68c0ca81990085 0x1c00a805302aa 0x1a401f40158032 0x69c04c819900c6) (w 0x5408c80530346 0x36400c8009000e 0x19c40c240098032 0x10342ef81c50baa)))) (q (q (q (w 0x16f41bd874705de 0x24035807b0172 0x1ec0044015800e 0xde41c085e68033) (w 0x29401fc06f0b5e 0x6400a800900ce 0x177c0ec851080a7 0x134429a801900a6)) (q (w 0x2405c80150b62 0x56004808f00d6 0x4243388123006d 0x196404580ad057a) (w 0xc2e282bf09a2 0xbbc1f185bd0b62 0x11cc03783fb0bbe 0x5ec05c807b0ec6))) (q (q (w 0x1c00a8009012e 0x3ec033803e8007 0x540018009019e 0x7142de40038032) (w 0x2e400185df0b9e 0x3ec0ae40038012 0x540018009019e 0x26403080488007)) (q (w 0x41c0a0809b034e 0x19c0a180a500ae 0x5608180030012 0x68c0cc80430221) (w 0x6409281028033 0x560038003002a 0x8dc0a0805701b5 0xc0a1800706f6)))))) (q (q (q (q (q (w 0x124c19f4015802a 0xc03a80a700de 0x134001c009002a 0x124c21c4009800e) (w 0x3a40ac80d30236 0xe00380030012 0xc062812702e1 0x70c1344009800e)) (q (w 0x2429e84930872 0x49c0a0824502fe 0x1f42ef8007018a 0x50c05940098006) (w 0xc003800900fa 0x92004c00901b2 0x1c004813f024e 0xe00180a30006))) (q (q (w 0x13f410e83590aa5 0x63427740078b16 0xc2f185cf096e 0xa6c2d7400982f6) (w 0xc05e85bd0bc2 0x18443a08006802b 0x1c043d885cf0dde 0x1a40f083b90006)) (q (w 0xe2404581ae800f 0x1c400385df0b9e 0x542de858b0176 0x3340c740078012) (w 0xebc04a85de8013 0x1a407580d70daa 0x2600480bb00e2 0x1b1c0c780f702b9)))) (q (q (q (w 0x452004c0090232 0x3c40ae40198036 0x63c0d580190232 0x2400a80bb00c6) (w 0xc003884f0aaa 0x8c2de400782f6 0x1634234865f0892 0x5ec00380030be6)) (q (w 0x2600b8108800f 0x84209856f08ad 0x173c27784250296 0x18bc419855d0bc6) (w 0x12dc21e84430b1a 0x26004861e802b 0x6dc21e84430ffd 0x10b42f185cf0012))) (q (q (w 0x15742d884d10b7a 0xc1dc80151066 0x9c42f24007800e 0x163431785e30b9e) (w 0x130a003c003000e 0x109411187a308c2 0x16f42f1808b0296 0x162c27e88330aea)) (q (w 0x1c2e782590006 0x1e2405e801c800f 0x11a2004c11902ba 0x6fa00ac14503aa) (w 0x15200bc58d0cbe 0x18bc2f1814b04ce 0x22c2ef807f0b1a 0x134408480210b8a))))) (q (q (q (q (w 0x1c05c80030b62 0x16c426881090fae 0x16f400380b90006 0x18ec2ee40078b9e) (w 0x1714283807f0bbe 0x214426980330042 0x2d40b081248033 0x88c0f0817b02ca)) (q (w 0x6f200dc8510a02 0x7fc00d80150d3e 0x1404111822110c2 0x11c200ac8510cd2) (w 0x6e419855d0f8e 0x1a9c0f282310aa5 0x514082802d004e 0x6ec00d84470006))) (q (q (w 0x2e400180150372 0xc0038019020a 0x6601985dc802b 0xc00c80150bc9) (w 0xef41db85e0802b 0x1da4339804f0562 0x20cc29d85dd0e2a 0x42405c85b10a46)) (q (w 0x177c3a3885109a6 0x541bd861f0116 0x562e785bd000e 0x6e2e087310d61) (w 0x12a200ec3cf0079 0x7540e9885f03ca 0x11ac197830e8047 0x7040b4821b08b6)))) (q (q (q (w 0x139c1ff8023002e 0x1e0c42584af0a8e 0x169400e85e1018e 0x1fc04385690172) (w 0x11bc2ae866909a6 0x214430f858b03de 0x10b420680031066 0x1c00a85dd0b7a)) (q (w 0x14ec36d86b0803b 0x742ef85170992 0xc2de80190b7a 0x1d6419080408033) (w 0xc00282910c22 0x1c1af828f002a 0xac12140058032 0x54177840d0006))) (q (q (w 0x142ef8019000e 0xd041e140058b9e 0x177400180330bbe 0x112c2f0400784d2) (w 0x19cc1e884d10a46 0x177418a85b104de 0x14da003c007000a 0xfb433982c300fe)) (q (w 0x1640a04015862a 0x8b406180e702ae 0x1c2de40198452 0x1f5c01785de800f) (w 0x4002401d8bba 0x4f40014007800e 0xfec0f087bc8047 0x661ce80190dd2))))))) (q (q (q (q (q (q (w 0x177c2d88659030d 0x42405c8019004b 0x187c268856900fe 0x1420685b10b16) (w 0x133c0124019800e 0x1420680190042 0xbbc02f4019800e 0x10341bd87470046)) (q (w 0x400280070032 0x22002c5bd000a 0x1782003c0050dca 0x9642e7808b00a2) (w 0x240c1815c8013 0x162de8007000a 0x5aa003c0450225 0x1144374009825e))) (q (q (w 0x8400b40198006 0x5e058812b02f6 0x11409d8091026d 0xc00280070032) (w 0x14f407a82cc800f 0x66002811902d6 0x4c33985871151 0x83c30740138bba)) (q (w 0x1c07a880f0e82 0x1b6c35883890a76 0x11a003c0050b9e 0x177c04f81170042) (w 0x1b2a003c005000e 0x8e002809f0ef6 0x166c00b805b0751 0x27c08b803b0be6)))) (q (q (q (w 0xc01185b10cb2 0xc5a003c007000a 0x21432c85a501ea 0xe242e780050b62) (w 0x1405180070bbe 0x3b4066800c800f 0x32c07c809d01ca 0x28c0038001000a)) (q (w 0x54a002c019000a 0x4b2003c00506b6 0x19f4084807f0172 0xcc002811d0006) (w 0x36002811d0006 0xa000c0070001 0x3840be401787da 0x5a00cc5a50bc6))) (q (q (w 0x17742e785bd0102 0x214200bc7890b4a 0x342de40238022 0x5c3c485b109a2) (w 0x3c33985dc802f 0x402012c5a5072a 0x1400182cd0142 0x88403b848c8057)) (q (w 0x14c429485010aea 0xd6c3ad8277110e 0xac134402f8716 0x203c3a08019005e) (w 0x5c00280250bbe 0x662e785a50006 0x166c40e82cd04d1 0xe5405485df0252))))) (q (q (q (q (w 0x642d285dd002e 0x660028030802f 0x173c2f1814b02f1 0x20403640258b4a) (w 0x4742de85a50b9e 0xd7c1c0828f05de 0x1232015c005002e 0x4421283950afa)) (q (w 0x16942e785e30102 0x4743a080030b7a 0xac002801705de 0x16f404485ce8023) (w 0x168c16482ef023a 0x5c177811d0022 0x177c0018025000a 0x5c177811d0022))) (q (q (w 0x1074008c789000a 0x177a015c017000a 0x10340bb802b0016 0x5c177811d0b9e) (w 0x1ca005c5a5000a 0xc01285df0146 0x14177811d0022 0x402005c0170016)) (q (w 0xc341234011811a 0x140118002802f 0x9600a80028047 0x177c04583890dfd) (w 0x19400185dd004a 0x9600c85cf000a 0x173c2f1814b0181 0x94001842d000a)))) (q (q (q (w 0x1405b80018002 0x9407e85e0804b 0x642ee86db0fae 0x6600082590006) (w 0x177436d82a705e9 0x20543e883290562 0x2ac04183d30e4a 0x57412c8389001e)) (q (w 0x372007c001000a 0x20d42a484030262 0x18c2012c2310466 0x14b4261850f069a) (w 0xc7418d84ed0c16 0x940e984f30382 0x52c21284a3000a 0x9604583890006))) (q (q (w 0x128c11882330271 0xae04580030296 0x68416c81910c89 0x74c2af87ff08ba) (w 0x9401680270056 0xc1c4808b084a 0x642f1800f0bc2 0x173c0008259085a)) (q (w 0x24c005400f8b7a 0x8a40b180348033 0x60402c801901a6 0x3c005800503f6) (w 0x1772000c00102ba 0x1400180c9002a 0x4cc418400f81aa 0xe841d1801f017e)))))) (q (q (q (q (w 0x122c18b81090e6a 0xa441c086110042 0x2c00a85dd06be 0x1344419853b0bc2) (w 0x22200ac0030b62 0x177c00e808b0712 0xc4278685002a 0x732007c5cf001e)) (q (w 0x14ec3eb85dd002e 0x140a340159066 0x3540078001080e 0xe4413640178b9e) (w 0xb442ca814f0d22 0x22c04385df0052 0x8c177857900fe 0x17840a580150b16))) (q (q (w 0xc00580050bc6 0x16f42e78017001e 0x3c3b8800c801f 0x1401c811c801b) (w 0xbbc419853b0036 0x342e38005023a 0x140258001001e 0x1400880028003)) (q (w 0x4a003c0070002 0x14ec0008005083a 0x2439a40059066 0x177c1c4864f062e) (w 0x4419853b000a 0x4640684005800e 0x16000800b000a 0x600080f50015)))) (w 0x178c2cd831f0c7d 0x1400180010be6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h31 h32 h48 h55 h59 h60 h61 h67 h73 h95 h97 h112 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have good : Claims4 f s2565332 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u18 Z1293 18),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z518,Z1764,(R u126 Z2997 126),Z518⟩,⟨Z726,(R (R Z2005 u111 111) u119 119),Z3579,Z726⟩,⟨Z1037,Z2223,Z3868,Z1037⟩⟩,⟨⟨Z300,(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z300⟩,⟨(R u73 Z554 73),(R u98 Z1826 98),Z3317,(R u73 Z554 73)⟩,⟨(R u48 Z784 48),Z2041,Z3684,(R u48 Z784 48)⟩,⟨(R u18 Z1083 18),Z2283,Z3919,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1469 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),(R (R Z347 u67 67) u69 69)⟩,⟨Z626,Z1880,Z3397,Z626⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u73 Z2103 73),Z3763,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2331 48),Z3970,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1534,Z2921,(R u73 (R u65 Z437 65) 73)⟩,⟨(R Z668 u69 69),(R u98 Z1937 98),Z3496,(R Z668 u69 69)⟩,⟨Z970,Z2166,Z3830,Z970⟩,⟨Z1235,(R u63 (R u48 Z2392 48) 63),(R (R Z4069 u32 32) u96 96),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1319 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u1 Z102 1)⟩,⟨Z530,Z1777,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z530⟩,⟨(R Z748 u31 31),(R (R Z2010 u111 111) u119 119),Z3620,(R Z748 u31 31)⟩,⟨(R Z1044 u17 17),(R u60 (R u48 Z2229 48) 60),Z3882,(R Z1044 u17 17)⟩⟩,⟨⟨Z315,(R (R Z1390 u95 95) u123 123),(R u60 (R u56 Z2664 56) 60),Z315⟩,⟨Z590,(R u98 Z1836 98),Z3323,Z590⟩,⟨(R u48 Z795 48),Z2064,Z3716,(R u48 Z795 48)⟩,⟨(R u82 Z1107 82),(R Z2299 u61 61),Z3929,(R u82 Z1107 82)⟩⟩,⟨⟨Z353,Z1481,(R (R Z2778 u50 50) u62 62),Z353⟩,⟨Z634,(R (R Z1900 u69 69) u97 97),Z3460,Z634⟩,⟨Z934,(R u34 Z2119 34),Z3774,Z934⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2354 u62 62),Z3978,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u126 Z1546 126),(R (R Z2935 u59 59) u61 61),(R u73 (R u65 Z446 65) 73)⟩,⟨Z680,(R u98 Z1944 98),Z3525,Z680⟩,⟨(R u82 Z997 82),(R Z2191 u59 59),Z3837,(R u82 Z997 82)⟩,⟨Z1248,(R u63 Z2399 63),Z4103,Z1248⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z185⟩,⟨(R u73 Z539 73),(R (R Z1794 u67 67) u97 97),(R u128 (R u126 Z3215 126) 128),(R u73 Z539 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R u48 Z2016 48),Z3639,(R (R Z773 u95 95) u111 111)⟩,⟨Z1053,(R u60 (R u48 Z2235 48) 60),Z3886,Z1053⟩⟩,⟨⟨Z319,(R u60 Z1398 60),(R (R Z2722 u55 55) u61 61),Z319⟩,⟨Z613,Z1852,Z3328,Z613⟩,⟨Z808,Z2076,Z3724,Z808⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3949,(R u82 Z1115 82)⟩⟩,⟨⟨Z386,(R (R Z1497 u95 95) u125 125),(R u56 Z2871 56),Z386⟩,⟨Z648,Z1905,Z3465,Z648⟩,⟨(R Z941 u17 17),(R u34 Z2135 34),Z3791,(R Z941 u17 17)⟩,⟨Z1182,Z2364,Z4038,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),(R u73 (R u65 Z452 65) 73)⟩,⟨Z718,Z1965,Z3542,Z718⟩,⟨(R u82 Z1007 82),Z2198,Z3849,(R u82 Z1007 82)⟩,⟨Z1265,(R u48 Z2450 48),Z4153,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1344,Z2636,(R u1 Z212 1)⟩,⟨Z545,(R u34 Z1801 34),(R u128 (R u126 Z3219 126) 128),Z545⟩,⟨Z777,(R u56 Z2021 56),Z3651,Z777⟩,⟨(R (R Z1072 u69 69) u81 81),Z2258,Z3902,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z334,Z1428,Z2745,Z334⟩,⟨Z618,Z1867,Z3339,Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u73 Z2094 73),Z3756,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1135,(R Z2327 u125 125),Z3956,Z1135⟩⟩,⟨⟨Z403,Z1506,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z403⟩,⟨(R u73 Z656 73),(R u34 Z1917 34),Z3488,(R u73 Z656 73)⟩,⟨Z961,(R u98 Z2154 98),Z3813,Z961⟩,⟨Z1211,(R Z2377 u112 112),Z4045,Z1211⟩⟩,⟨⟨Z497,Z1751,Z2965,Z497⟩,⟨Z722,(R Z1983 u55 55),Z3560,Z722⟩,⟨(R u82 Z1012 82),(R (R Z2219 u111 111) u123 123),Z3861,(R u82 Z1012 82)⟩,⟨Z1274,(R (R u48 Z2460 48) u64 64),Z1274,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1303 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u1 Z99 1)⟩,⟨Z519,Z1766,(R u126 Z2998 126),Z519⟩,⟨Z729,(R Z2006 u111 111),Z3591,Z729⟩,⟨Z1038,(R u48 Z2224 48),Z3875,Z1038⟩⟩,⟨⟨Z308,(R (R Z1367 u31 31) u59 59),Z2647,Z308⟩,⟨Z557,(R u98 Z1827 98),Z3318,Z557⟩,⟨(R u48 Z786 48),Z2044,Z3686,(R u48 Z786 48)⟩,⟨(R u18 Z1087 18),Z2285,Z3923,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1470 u31 31) u61 61),Z2753,(R (R Z348 u67 67) u69 69)⟩,⟨Z628,Z1881,Z3422,Z628⟩,⟨Z917,(R u73 Z2106 73),Z3764,Z917⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2333 48),Z3971,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u126 Z1535 126),Z2922,(R u73 (R u65 Z440 65) 73)⟩,⟨Z671,(R u98 Z1938 98),Z3498,Z671⟩,⟨(R u18 Z971 18),Z2170,Z3831,(R u18 Z971 18)⟩,⟨Z1236,(R u63 Z2394 63),(R (R Z4073 u32 32) u96 96),Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u1 Z103 1)⟩,⟨Z531,Z1778,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z531⟩,⟨(R Z749 u31 31),Z2011,Z3632,(R Z749 u31 31)⟩,⟨(R Z1046 u17 17),(R u48 Z2230 48),Z3883,(R Z1046 u17 17)⟩⟩,⟨⟨Z316,(R (R Z1392 u95 95) u123 123),(R (R (R Z2699 u114 114) u120 120) u124 124),Z316⟩,⟨Z603,(R u98 Z1837 98),Z3324,Z603⟩,⟨(R Z798 u32 32),Z2065,Z3718,(R Z798 u32 32)⟩,⟨(R u82 Z1108 82),(R Z2300 u61 61),Z3934,(R u82 Z1108 82)⟩⟩,⟨⟨Z377,Z1490,(R u126 Z2787 126),Z377⟩,⟨Z638,(R (R Z1901 u69 69) u97 97),Z3462,Z638⟩,⟨Z935,(R u34 Z2122 34),Z3784,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2361 126),(R (R Z4019 u32 32) u96 96),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u34 Z1719 34),(R (R Z2938 u59 59) u61 61),(R u73 (R u65 Z447 65) 73)⟩,⟨Z681,(R u98 Z1948 98),Z3536,Z681⟩,⟨(R u82 Z998 82),(R Z2193 u59 59),Z3840,(R u82 Z998 82)⟩,⟨(R (R Z1259 u9 9) u17 17),(R u63 Z2401 63),Z4104,(R (R Z1259 u9 9) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),(R u1 Z205 1)⟩,⟨(R u73 Z541 73),(R (R Z1795 u67 67) u97 97),(R u128 (R u126 Z3216 126) 128),(R u73 Z541 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R u56 Z2017 56),Z3641,(R (R Z774 u95 95) u111 111)⟩,⟨Z1058,(R u60 (R u48 Z2240 48) 60),Z3895,Z1058⟩⟩,⟨⟨Z320,(R u60 Z1403 60),(R (R Z2724 u55 55) u61 61),Z320⟩,⟨Z615,Z1854,Z3333,Z615⟩,⟨Z814,(R (R Z2088 u9 9) u33 33),Z3735,Z814⟩,⟨(R u82 Z1120 82),(R Z2324 u111 111),Z3950,(R u82 Z1120 82)⟩⟩,⟨⟨Z387,(R Z1498 u125 125),(R u56 Z2872 56),Z387⟩,⟨(R u73 Z650 73),(R u34 Z1906 34),Z3467,(R u73 Z650 73)⟩,⟨Z948,(R u98 Z2145 98),Z3792,Z948⟩,⟨(R u56 Z1186 56),(R u126 Z2365 126),Z4039,(R u56 Z1186 56)⟩⟩,⟨⟨(R u73 Z455 73),(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),(R u73 Z455 73)⟩,⟨Z719,Z1971,Z3543,Z719⟩,⟨(R u82 Z1008 82),Z2205,Z3854,(R u82 Z1008 82)⟩,⟨(R u73 Z1267 73),(R (R u48 Z2456 48) u64 64),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1355,(R (R Z2641 u119 119) u123 123),(R u1 Z213 1)⟩,⟨Z548,(R u34 Z1810 34),(R u126 Z3223 126),Z548⟩,⟨Z778,(R u56 (R u48 Z2025 48) 56),Z3670,Z778⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2270 u112 112) u124 124),(R (R Z3903 u32 32) u96 96),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z335,(R (R Z1446 u96 96) u124 124),(R (R Z2747 u119 119) u125 125),Z335⟩,⟨Z620,Z1868,Z3341,Z620⟩,⟨(R u82 Z906 82),(R u73 Z2097 73),Z3758,(R u82 Z906 82)⟩,⟨Z1141,(R (R Z2328 u111 111) u125 125),Z3964,Z1141⟩⟩,⟨⟨Z404,Z1508,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z404⟩,⟨(R u73 Z657 73),(R u34 Z1922 34),Z3491,(R u73 Z657 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2157 98),Z3823,(R (R Z964 u67 67) u81 81)⟩,⟨Z1214,(R u63 (R u48 Z2385 48) 63),(R (R Z4050 u32 32) u96 96),Z1214⟩⟩,⟨⟨Z498,Z1752,(R u60 Z2968 60),Z498⟩,⟨Z723,(R Z1984 u55 55),Z3572,Z723⟩,⟨Z1023,(R Z2220 u123 123),Z3863,Z1023⟩,⟨(R u73 Z1277 73),Z2488,(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),Z2525,(R u1 Z100 1)⟩,⟨Z522,(R Z1768 u33 33),(R (R Z3015 u114 114) u124 124),Z522⟩,⟨Z735,(R (R Z2008 u111 111) u119 119),Z3596,Z735⟩,⟨Z1039,(R u60 Z2226 60),Z3880,Z1039⟩⟩,⟨⟨Z310,(R Z1388 u95 95),(R u60 (R u56 Z2652 56) 60),Z310⟩,⟨Z565,(R u98 Z1828 98),Z3319,Z565⟩,⟨(R u48 Z790 48),(R (R Z2058 u112 112) u120 120),Z3688,(R u48 Z790 48)⟩,⟨(R u18 Z1089 18),Z2294,(R (R Z3925 u32 32) u96 96),(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1471 u31 31) u61 61),(R u56 Z2756 56),(R (R Z349 u67 67) u69 69)⟩,⟨Z632,Z1886,Z3427,Z632⟩,⟨Z922,(R u73 Z2109 73),Z3765,Z922⟩,⟨Z1161,(R u48 Z2342 48),Z3975,Z1161⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u126 Z1536 126),Z2932,(R u73 (R u65 Z441 65) 73)⟩,⟨Z674,(R u98 Z1942 98),Z3500,Z674⟩,⟨(R u18 Z972 18),Z2174,Z3832,(R u18 Z972 18)⟩,⟨Z1239,(R u63 Z2396 63),(R (R Z4074 u32 32) u96 96),Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1325 82),Z2594,(R u1 Z104 1)⟩,⟨Z532,Z1780,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z532⟩,⟨(R Z750 u31 31),(R u48 Z2013 48),Z3633,(R Z750 u31 31)⟩,⟨(R Z1048 u17 17),(R u60 Z2231 60),Z3884,(R Z1048 u17 17)⟩⟩,⟨⟨Z317,(R (R Z1393 u95 95) u123 123),Z2700,Z317⟩,⟨Z604,(R u98 Z1839 98),Z3325,Z604⟩,⟨Z804,Z2067,Z3719,Z804⟩,⟨(R u82 Z1109 82),(R Z2302 u61 61),Z3940,(R u82 Z1109 82)⟩⟩,⟨⟨Z382,(R (R Z1495 u95 95) u125 125),(R u126 Z2788 126),Z382⟩,⟨(R u73 Z645 73),(R (R Z1903 u69 69) u97 97),Z3463,(R u73 Z645 73)⟩,⟨Z937,(R u34 Z2125 34),Z3787,Z937⟩,⟨(R (R Z1180 u95 95) u119 119),Z2362,Z4034,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2946,(R u73 (R u65 Z449 65) 73)⟩,⟨Z687,Z1955,Z3539,Z687⟩,⟨(R u82 Z999 82),(R Z2195 u59 59),Z3841,(R u82 Z999 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R u63 Z2402 63),Z4109,(R (R Z1260 u9 9) u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1341,(R (R Z2620 u55 55) u59 59),(R u1 Z207 1)⟩,⟨(R u73 Z542 73),(R (R Z1796 u67 67) u97 97),(R u128 (R u126 Z3217 126) 128),(R u73 Z542 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R u56 (R u48 Z2019 48) 56),Z3642,(R (R Z775 u95 95) u111 111)⟩,⟨Z1064,(R u60 (R u48 Z2242 48) 60),Z3897,Z1064⟩⟩,⟨⟨Z322,(R u60 Z1404 60),(R (R Z2726 u55 55) u61 61),Z322⟩,⟨Z616,Z1855,Z3335,Z616⟩,⟨(R (R Z827 u96 96) u112 112),Z2091,Z3739,(R (R Z827 u96 96) u112 112)⟩,⟨Z1129,(R (R Z2325 u111 111) u125 125),Z3951,Z1129⟩⟩,⟨⟨Z392,(R (R Z1499 u95 95) u125 125),(R u56 Z2878 56),Z392⟩,⟨(R u73 Z651 73),(R u34 Z1910 34),Z3469,(R u73 Z651 73)⟩,⟨Z950,(R u98 Z2148 98),Z3803,Z950⟩,⟨(R u56 Z1189 56),(R u126 Z2374 126),Z4040,(R u56 Z1189 56)⟩⟩,⟨⟨(R u73 Z486 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2961 u123 123) u125 125),(R u73 Z486 73)⟩,⟨Z720,(R Z1979 u55 55),Z3553,Z720⟩,⟨(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),Z3858,(R u82 Z1009 82)⟩,⟨(R u73 Z1271 73),(R (R u48 Z2458 48) u64 64),(R u73 Z1271 73),(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1363 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z287⟩,⟨(R u73 Z550 73),(R u34 Z1811 34),(R u126 (R Z3228 u125 125) 126),(R u73 Z550 73)⟩,⟨(R u48 Z781 48),(R u56 (R u48 Z2028 48) 56),Z3680,(R u48 Z781 48)⟩,⟨(R u18 Z1077 18),(R (R Z2275 u112 112) u124 124),Z3912,(R u18 Z1077 18)⟩⟩,⟨⟨Z336,Z1447,(R (R Z2748 u119 119) u125 125),Z336⟩,⟨Z621,Z1872,Z3384,Z621⟩,⟨(R u82 Z907 82),(R u73 Z2100 73),Z3760,(R u82 Z907 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2329,(R (R Z3966 u32 32) u96 96),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z405,Z1532,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z405⟩,⟨Z660,(R u98 Z1932 98),Z3493,Z660⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2158 98),Z3826,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u63 (R u48 Z2388 48) 63),(R (R Z4067 u32 32) u96 96),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R Z511 u66 66),Z1754,(R u60 Z2969 60),(R Z511 u66 66)⟩,⟨Z724,Z1985,Z3575,Z724⟩,⟨Z1025,(R (R Z2221 u111 111) u123 123),Z3864,Z1025⟩,⟨(R u73 Z1280 73),Z2499,(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u82 Z1316 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u1 Z101 1)⟩,⟨Z529,(R Z1769 u33 33),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z529⟩,⟨(R Z747 u31 31),(R (R Z2009 u111 111) u119 119),Z3613,(R Z747 u31 31)⟩,⟨Z1043,(R u48 Z2228 48),Z3881,Z1043⟩⟩,⟨⟨Z314,(R (R Z1389 u95 95) u123 123),(R u60 Z2656 60),Z314⟩,⟨Z588,(R u98 Z1829 98),Z3321,Z588⟩,⟨(R u48 Z792 48),(R (R Z2063 u112 112) u120 120),Z3704,(R u48 Z792 48)⟩,⟨(R u82 Z1103 82),(R Z2297 u61 61),Z3928,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1473 u31 31) u61 61),(R u56 Z2757 56),(R (R Z352 u67 67) u69 69)⟩,⟨Z633,Z1892,Z3439,Z633⟩,⟨Z926,Z2117,Z3773,Z926⟩,⟨Z1167,(R u48 Z2344 48),Z3976,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u126 Z1545 126),(R (R Z2934 u59 59) u61 61),(R u73 (R u65 Z443 65) 73)⟩,⟨Z675,(R u98 Z1943 98),Z3524,Z675⟩,⟨(R u18 Z981 18),Z2179,Z3835,(R u18 Z981 18)⟩,⟨Z1242,(R u63 Z2398 63),(R (R Z4076 u32 32) u96 96),Z1242⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1328 82),(R (R Z2615 u55 55) u59 59),Z184⟩,⟨(R Z536 u9 9),Z1789,(R u128 (R u126 Z3214 126) 128),(R Z536 u9 9)⟩,⟨(R Z771 u95 95),(R u56 Z2014 56),Z3635,(R Z771 u95 95)⟩,⟨Z1051,(R u60 Z2233 60),Z3885,Z1051⟩⟩,⟨⟨Z318,Z1394,(R (R Z2721 u55 55) u61 61),Z318⟩,⟨Z612,(R u98 Z1841 98),Z3327,Z612⟩,⟨Z805,Z2070,Z3722,Z805⟩,⟨(R u82 Z1113 82),Z2307,(R (R Z3946 u32 32) u96 96),(R u82 Z1113 82)⟩⟩,⟨⟨Z383,(R (R Z1496 u95 95) u125 125),(R (R Z2802 u114 114) u120 120),Z383⟩,⟨Z647,(R (R Z1904 u69 69) u97 97),Z3464,Z647⟩,⟨(R Z940 u17 17),(R u34 Z2134 34),Z3789,(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2363 126),(R (R Z4035 u32 32) u96 96),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1735 98),Z2948,(R u73 (R u65 Z450 65) 73)⟩,⟨Z709,Z1958,Z3540,Z709⟩,⟨(R u82 Z1000 82),(R Z2196 u59 59),Z3848,(R u82 Z1000 82)⟩,⟨(R u73 Z1264 73),(R u48 Z2448 48),Z4114,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1343,Z2623,(R u1 Z211 1)⟩,⟨Z544,(R u34 Z1800 34),(R u128 (R u126 Z3218 126) 128),Z544⟩,⟨(R (R Z776 u95 95) u111 111),(R u48 Z2020 48),Z3644,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2253,Z3901,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z323,Z1423,Z2736,Z323⟩,⟨Z617,Z1866,Z3337,Z617⟩,⟨(R (R Z829 u96 96) u112 112),Z2093,Z3745,(R (R Z829 u96 96) u112 112)⟩,⟨Z1132,(R (R Z2326 u111 111) u125 125),Z3955,Z1132⟩⟩,⟨⟨Z401,Z1500,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z401⟩,⟨Z654,(R u34 Z1916 34),Z3471,Z654⟩,⟨Z952,(R u98 Z2151 98),Z3806,Z952⟩,⟨(R u56 Z1192 56),(R u126 Z2375 126),Z4044,(R u56 Z1192 56)⟩⟩,⟨⟨(R u73 Z489 73),Z1746,(R (R Z2964 u123 123) u125 125),(R u73 Z489 73)⟩,⟨Z721,(R Z1982 u55 55),Z3559,Z721⟩,⟨(R u82 Z1011 82),(R Z2218 u111 111),Z3860,(R u82 Z1011 82)⟩,⟨(R u73 Z1273 73),(R (R u48 Z2459 48) u64 64),(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨Z288,(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z288⟩,⟨(R u73 Z551 73),(R u34 Z1812 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u73 Z551 73)⟩,⟨Z782,(R u56 (R u48 Z2031 48) 56),Z3683,Z782⟩,⟨(R u18 Z1081 18),Z2276,Z3913,(R u18 Z1081 18)⟩⟩,⟨⟨Z346,Z1464,(R (R Z2750 u119 119) u125 125),Z346⟩,⟨Z622,(R Z1875 u33 33),Z3385,Z622⟩,⟨(R u82 Z910 82),Z2102,Z3762,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2330 48),Z3969,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u126 Z1533 126),Z2912,(R u73 (R u65 Z434 65) 73)⟩,⟨(R u73 Z663 73),(R u98 Z1936 98),Z3495,(R u73 Z663 73)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2160 98),Z3829,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u63 (R u48 Z2390 48) 63),(R (R Z4068 u32 32) u96 96),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z512,Z1763,(R (R Z2990 u50 50) u62 62),Z512⟩,⟨Z725,Z1997,Z3577,Z725⟩,⟨Z1027,(R (R Z2222 u111 111) u123 123),Z3866,Z1027⟩,⟨(R u18 Z1290 18),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
