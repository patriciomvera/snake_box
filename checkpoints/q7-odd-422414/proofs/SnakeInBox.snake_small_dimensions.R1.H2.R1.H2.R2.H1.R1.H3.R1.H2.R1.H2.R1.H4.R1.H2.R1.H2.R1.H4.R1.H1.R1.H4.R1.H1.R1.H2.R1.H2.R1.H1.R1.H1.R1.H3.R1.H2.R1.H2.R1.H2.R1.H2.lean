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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825064995) (lf 90119) (lf 90119)) (lf 58827831894059) (lf 1695823) (lf 1693417238545760312)) (node (node (lf 7674638247921714299016) (lf 133055269191766) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610018867) (lf 16443482325) (lf 3408175)) (node (lf 32437539397643) (lf 33539064487979) (lf 121510733389981) (lf 3490139)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 128108407095464) (lf 86871082516496))) (node (node (node (lf 2885787659) (lf 126455514972206) (lf 2885787659) (lf 2885787659)) (lf 7315234859) (lf 1712209) (lf 3260675)) (node (node (lf 14295441557) (lf 15435956326) (lf 14295441557) (lf 14295441557)) (lf 4094074931) (lf 118761685926038) (lf 3391803)) (node (lf 981886983952629915) (lf 102816283967642) (lf 6241853473) (lf 3424615)) (node (lf 1482921) (lf 7047159881) (lf 1941613) (lf 86871619387416))) (node (node (node (lf 25839664226315) (lf 113262180548666) (lf 25839664226315) (lf 25839664226315)) (lf 26941189316623) (lf 1728595) (lf 3522833)) (node (lf 10256777044238889312262) (lf 31339772698647) (lf 119311441764505) (lf 3260741)) (node (lf 18144022454287) (lf 12684992669) (lf 133056612303075) (lf 3457393)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 1990771) (lf 10469269532))) (node (node (node (lf 113811198713999) (lf 917571) (lf 113811198713999) (lf 113811198713999)) (lf 3288719401) (lf 16309215443) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 3825655861) (lf 120410684874907) (lf 3539279)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3449251)) (node (lf 7046766601) (lf 5436448843) (lf 133605831098546) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 90068884478223274941366282) (lf 12322848423588720623686) (lf 1941725)) (node (node (lf 1269909) (lf 128657491050586) (lf 1269909) (lf 1269909)) (lf 11289920815357093109794) (lf 48934106587159) (lf 3522863)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 995415378645057692) (lf 3318163)) (node (lf 88521357631633) (lf 127007486189767) (lf 59930564976683) (lf 102264245534736))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 7583965263) (lf 3350935)) (node (node (lf 954862087519273109) (lf 16241279088) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852204085) (lf 1777753) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 1585318752055656480) (lf 3211625)) (node (lf 1876149) (lf 15638012103) (lf 13429734148748914294828) (lf 102264782405656))) (node (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899384334) (lf 63228026216531) (lf 3277079)) (node (lf 100615985504407) (lf 1396146674501730326) (lf 119311374549144) (lf 3211591)) (node (lf 10551960966121102983182) (lf 3825606689) (lf 893029) (lf 3359091)) (node (lf 127005875364007) (lf 99739700883462732043010058) (lf 63228563054643) (lf 10469531676))) (node (node (node (lf 113261375783055) (lf 13825253454) (lf 113261375783055) (lf 113261375783055)) (lf 62125695688721) (lf 6241820755) (lf 3260709)) (node (lf 119309428072601) (lf 3825655849) (lf 120960977551514) (lf 3293523)) (node (lf 2214846493) (lf 1745101) (lf 1044962122311188646) (lf 3187075)) (node (lf 15637749927) (lf 7315529805) (lf 13724904574675183108148) (lf 117658348077086)))) (node (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 129205167038635) (lf 114912858300615) (lf 16443482301)) (node (node (lf 1466519) (lf 15436914790) (lf 1466519) (lf 1466519)) (lf 12550840499) (lf 12617996333166656897046) (lf 3309875)) (node (lf 120407194837147) (lf 103916399648939) (lf 778271) (lf 3490145)) (node (lf 88521290514576) (lf 126457663258823) (lf 1630361895557480490) (lf 119856431841296))) (node (node (node (lf 1155085) (lf 119858981978166) (lf 1155085) (lf 1155085)) (lf 11611234445) (lf 7583965257) (lf 3547567)) (node (lf 47830836387863) (lf 12416622771) (lf 5973401625) (lf 3440961)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 1859683) (lf 3457387)) (node (lf 56628003282983) (lf 14027399305) (lf 62129722695761) (lf 119856968712216))) (node (node (node (lf 25840603750407) (lf 133053390143546) (lf 25840603750407) (lf 25840603750407)) (lf 96218744414351) (lf 120410953392339) (lf 3391773)) (node (lf 14429708439) (lf 828762948696850582) (lf 51133398212635) (lf 3162443)) (node (lf 88521357615247) (lf 175925618933792) (lf 1941733) (lf 3539315)) (node (lf 126456052433063) (lf 129206509478091) (lf 1666395090623021106) (lf 10469810204))) (node (node (node (lf 44533509398543) (lf 13825343566) (lf 44533509398543) (lf 44533509398543)) (lf 7583703081) (lf 5973385237) (lf 3211559)) (node (lf 7969822190145161576596) (lf 3825541145) (lf 6241869901) (lf 3424599)) (node (lf 2214846481) (lf 1630279) (lf 1908841) (lf 3383707)) (node (lf 12416524425) (lf 14832738507) (lf 7852597337) (lf 126454441230366)))) (node (node (node (node (lf 92919001391241) (lf 117659421818926) (lf 92919001391241) (lf 92919001391241)) (lf 128655344107691) (lf 936862535504150670) (lf 3162371)) (node (node (lf 1728691) (lf 1876080) (lf 1728691) (lf 1728691)) (lf 16308953267) (lf 119311441649815) (lf 3473719)) (node (lf 12550660251) (lf 103366643826858) (lf 6376054863) (lf 3309923)) (node (lf 417827) (lf 5973286983) (lf 129758144512202) (lf 128652524994576))) (node (node (node (lf 112161729937549) (lf 128655075131446) (lf 112161729937549) (lf 112161729937549)) (lf 12684992653) (lf 114912858316945) (lf 3244303)) (node (lf 47832447049751) (lf 16443187381) (lf 5973385241) (lf 3547567)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 128653061865496))) (node (node (node (lf 81605370651179753903570950) (lf 827459) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 96768768655502) (lf 14698586323) (lf 3408159)) (node (lf 31338296188951) (lf 101167352037526) (lf 12765570287955624935450) (lf 3408207)) (node (lf 720663361889681550) (lf 811075) (lf 57731273482279) (lf 3342709)) (node (lf 3825606697) (lf 128656686547147) (lf 133605898215603) (lf 10469900316))) (node (node (node (lf 114908697059465) (lf 15369683030) (lf 114908697059465) (lf 114908697059465)) (lf 97318524493969) (lf 16443416787) (lf 3195179)) (node (lf 1269787) (lf 101717107875993) (lf 12839352759550854397980) (lf 3359067)) (node (lf 2214830097) (lf 56630687948871) (lf 7047274537) (lf 3506559)) (node (lf 32438747504683) (lf 15906513101) (lf 206715971502168) (lf 11677319203))))) (node (node (node (node (node (lf 548875) (lf 14362001443) (lf 548875) (lf 548875)) (lf 58827026554891) (lf 44535523139599) (lf 2007277)) (node (node (lf 7674638256168252850316) (lf 14630559834) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 9003002018649834406036) (lf 3440943)) (node (lf 50031738724379) (lf 33539064487963) (lf 14832853149) (lf 3244381)) (node (lf 270361) (lf 98531217785703672605851654) (lf 1925227) (lf 9663963152))) (node (node (node (lf 5033271307) (lf 128654538260526) (lf 5033271307) (lf 5033271307)) (lf 4094042157) (lf 5436465229) (lf 3285391)) (node (node (lf 14295474325) (lf 133056342933606) (lf 14295474325) (lf 14295474325)) (lf 7852171315) (lf 972895731106496662) (lf 3473723)) (node (lf 1286173) (lf 1548349) (lf 6241787937) (lf 3457383)) (node (lf 1876137) (lf 7047028745) (lf 62129722712141) (lf 10200834072))) (node (node (node (lf 25839664226311) (lf 117660227125306) (lf 25839664226311) (lf 25839664226311)) (lf 25841409253391) (lf 50033618231379) (lf 3277077)) (node (lf 10671562903) (lf 30239992635415) (lf 119311441666201) (lf 3293509)) (node (lf 18144022421519) (lf 4094107697) (lf 1876069) (lf 3482023)) (node (lf 100617059377319) (lf 50033081278475) (lf 64329148555347) (lf 95667980976156))) (node (node (node (lf 113811198828687) (lf 16241279043) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 16309248211) (lf 3178789)) (node (lf 119307817394327) (lf 3825655849) (lf 120960977617098) (lf 3178833)) (node (lf 1318945) (lf 1679561) (lf 127008828350631) (lf 3473785)) (node (lf 11879653543) (lf 6241755211) (lf 2007157) (lf 102265185058846)))) (node (node (node (node (lf 1543626759) (lf 15704342563) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 12322848423588720623630) (lf 1941693)) (node (node (lf 1466517) (lf 14630649946) (lf 1466517) (lf 1466517)) (lf 102816619602099) (lf 48934106488855) (lf 3211569)) (node (lf 50031738707979) (lf 1414163272303001626) (lf 778331) (lf 3375457)) (node (lf 88521357598865) (lf 127008023060679) (lf 1630362445917470794) (lf 9664225296))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 5436465169) (lf 3449251)) (node (lf 1237015) (lf 4094074901) (lf 5973401685) (lf 3309885)) (node (lf 103914386186389) (lf 33539064504349) (lf 1585318752055590944) (lf 3342697)) (node (lf 125356406571176) (lf 13490512009) (lf 15906726093) (lf 10201096216))) (node (node (node (lf 25840603750411) (lf 126456320278586) (lf 25840603750411) (lf 25840603750411)) (lf 1360112928808026126) (lf 12470404365078758056002) (lf 3424537)) (node (lf 118208171548823) (lf 1396146124410372118) (lf 119311240331416) (lf 3260743)) (node (lf 10551960966121102950414) (lf 175925887434800) (lf 958565) (lf 3391859)) (node (lf 100067236446375) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 113260167282716))) (node (node (node (lf 113261375897743) (lf 15369617486) (lf 113261375897743) (lf 113261375897743)) (lf 3288702993) (lf 7852433491) (lf 3309861)) (node (lf 119309428007049) (lf 3825655833) (lf 120410617757850) (lf 3342675)) (node (lf 2214846489) (lf 1876173) (lf 1044962122311188646) (lf 3219847)) (node (lf 12416589993) (lf 5436448781) (lf 16443662549) (lf 119857371365406)))) (node (node (node (node (lf 4764917767) (lf 102266258800686) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 114912858300559) (lf 15906611389)) (node (node (lf 1728663) (lf 15704342629) (lf 1728663) (lf 1728663)) (lf 16308936883) (lf 12617996333166656798742) (lf 3359031)) (node (lf 12550643867) (lf 103916399583387) (lf 6376087639) (lf 3514795)) (node (lf 88521156264080) (lf 126458200129735) (lf 130307900334283) (lf 9664503824))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 5436416017) (lf 3383707)) (node (lf 47832447000599) (lf 12685058227) (lf 5973401673) (lf 3473729)) (node (lf 8117288054694580748428) (lf 11658617006051033448476) (lf 63229100089443) (lf 3178861)) (node (lf 56628540153895) (lf 15638143177) (lf 62129722695729) (lf 10201374744))) (node (node (node (lf 43432789794823) (lf 13825065027) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 133605092925651) (lf 3490077)) (node (lf 14429905047) (lf 101167352135846) (lf 50033349713947) (lf 3244363)) (node (lf 88521357582479) (lf 581699) (lf 2007269) (lf 3178869)) (node (lf 1384489) (lf 129207314784459) (lf 134706483716307) (lf 15369207836))) (node (node (node (lf 82209907429036952849072140) (lf 133054732320846) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7583703057) (lf 7852499029) (lf 3309863)) (node (lf 7969822186296669536392) (lf 466985) (lf 6241869853) (lf 3473751)) (node (lf 270367) (lf 47834058006599) (lf 7584161895) (lf 3408255)) (node (lf 15637881001) (lf 15906480331) (lf 7852597305) (lf 128653464518686)))) (node (node (node (node (lf 110511187435657) (lf 119858445107246) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 114363102478478) (lf 3187075)) (node (node (lf 945853788618670228) (lf 16241279077) (lf 945853788618670228) (lf 945853788618670228)) (lf 16308986035) (lf 118211661586583) (lf 3506487)) (node (lf 14698143899) (lf 103366643826842) (lf 6376054815) (lf 3342691)) (node (lf 811043) (lf 7047028807) (lf 129758144512170) (lf 9664593936))) (node (node (node (lf 112161730035853) (lf 12214730806) (lf 112161730035853) (lf 112161730035853)) (lf 15906349229) (lf 114912858284177) (lf 3293455)) (node (lf 47832446984199) (lf 12685058197) (lf 729161) (lf 3178821)) (node (lf 8117414157133615890572) (lf 12685107373) (lf 133606435250403) (lf 3285391)) (node (lf 56628540137479) (lf 1663051) (lf 1657386792527921200) (lf 10201464856))) (node (node (node (lf 81605370723237347941498886) (lf 1876035) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96218677297294) (lf 16309199059) (lf 3440927)) (node (lf 48930482233367) (lf 100617260679318) (lf 12765570287405265141786) (lf 3440975)) (node (lf 87971601793174) (lf 630857) (lf 1612345848116297798) (lf 3252619)) (node (lf 3288670217) (lf 128657491853515) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 114909770817679) (lf 126458199326806) (lf 114909770817679) (lf 114909770817679)) (lf 97318457409704) (lf 14832836821) (lf 3244331)) (node (lf 17044376608779) (lf 101717040857256) (lf 14832853205) (lf 3391835)) (node (lf 2214830097) (lf 47834057990151) (lf 7584161865) (lf 3539327)) (node (lf 58827026571307) (lf 14027432077) (lf 206715971502136) (lf 12214255651))))) (node (node (node (node (node (lf 1161964990027087878) (lf 14630469667) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 58827831861259) (lf 44535523106831) (lf 2007261)) (node (node (lf 7674638256168252850312) (lf 15369715802) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878470707) (lf 1761367) (lf 3457327)) (node (lf 32437673615371) (lf 33539064422427) (lf 14832803997) (lf 3293533)) (node (lf 270353) (lf 98531217821732469624815622) (lf 59930565173323) (lf 95667175669776))) (node (node (node (lf 1812062219) (lf 11677859886) (lf 1812062219) (lf 1812062219)) (lf 3288702989) (lf 5436465225) (lf 3293443)) (node (node (lf 99516339658901) (lf 15704391786) (lf 99516339658901) (lf 99516339658901)) (lf 4094107701) (lf 118761685827734) (lf 3506491)) (node (lf 51131384569883) (lf 4094124085) (lf 5973352481) (lf 3506535)) (node (lf 1482925) (lf 14027399367) (lf 62129722712109) (lf 95667712540696))) (node (node (node (lf 25840603766799) (lf 119859250413626) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417126) (lf 63227757764691) (lf 3162391)) (node (lf 12282175639) (lf 1396146674501828646) (lf 119311374647496) (lf 3342661)) (node (lf 17044242358287) (lf 4094107681) (lf 827491) (lf 3506545)) (node (lf 127005338443943) (lf 58829174300683) (lf 64329148555315) (lf 100066027552796))) (node (node (node (lf 95668115996815) (lf 117661569302606) (lf 95668115996815) (lf 95668115996815)) (lf 3288719377) (lf 1744981) (lf 3195173)) (node (lf 119307817394325) (lf 3825655833) (lf 990912328639266970) (lf 3244369)) (node (lf 18144022470681) (lf 1745097) (lf 127558852821190) (lf 3506553)) (node (lf 12416524455) (lf 7315497035) (lf 7852679253) (lf 10603749406)))) (node (node (node (node (lf 2617368583) (lf 917539) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 12322848423588720590862) (lf 1810621)) (node (node (lf 1728661) (lf 133055537627226) (lf 1728661) (lf 1728661)) (lf 12282405043) (lf 47834326425623) (lf 3162419)) (node (lf 10671595675) (lf 1414163272302936090) (lf 778327) (lf 3440993)) (node (lf 88521223381137) (lf 127008023109831) (lf 1630362445917470762) (lf 113259361976336))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 7583965261) (lf 3482023)) (node (lf 17044108140551) (lf 7852236853) (lf 5973401673) (lf 3350935)) (node (lf 103914654638229) (lf 33539064438813) (lf 1585318751787155488) (lf 3359083)) (node (lf 1368103) (lf 14564335817) (lf 15906726061) (lf 113259898847256))) (node (node (node (lf 43432789794827) (lf 128655343566906) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510375) (lf 12470512451469814947906) (lf 3490073)) (node (lf 118209782161559) (lf 101717107957911) (lf 1794139) (lf 3293511)) (node (lf 10551960965571011592206) (lf 175925887434784) (lf 1876195) (lf 3424627)) (node (lf 126455515512999) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 117658213859356))) (node (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 6241853525) (lf 3326245)) (node (lf 6789122479188201341064) (lf 3825639449) (lf 1810525) (lf 3359063)) (node (lf 2214846489) (lf 1876181) (lf 127558852591782) (lf 3416479)) (node (lf 11879653513) (lf 7315628109) (lf 16443662517) (lf 10604027934)))) (node (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 102266259734699) (lf 113813078204559) (lf 134156258083004)) (node (node (lf 1466523) (lf 15705350250) (lf 1466523) (lf 1466523)) (lf 12550856883) (lf 12617996332616565440534) (lf 3408183)) (node (lf 14698127515) (lf 102816351084699) (lf 6376087631) (lf 3539297)) (node (lf 319523) (lf 1646665) (lf 130307900137643) (lf 15369109520))) (node (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 7583965201) (lf 3162383)) (node (lf 30238650327047) (lf 16443154611) (lf 5973401625) (lf 3506497)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 30239724199943) (lf 14564270217) (lf 62129722499121) (lf 15369175064))) (node (node (node (lf 43433863536647) (lf 14362001475) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688294) (lf 14430150867) (lf 3522845)) (node (lf 118209782210711) (lf 101167352135830) (lf 12765570287955625001034) (lf 3342667)) (node (lf 87421577519247) (lf 614467) (lf 1892455) (lf 3277173)) (node (lf 3288670247) (lf 129207314800843) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 82209907429036952849072136) (lf 119861129461846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91882494582086001678942224) (lf 14564368595) (lf 3326247)) (node (lf 7969822190145161576584) (lf 466969) (lf 6241820701) (lf 3490135)) (node (lf 2214830105) (lf 56630151028807) (lf 62129454243881) (lf 3441023)) (node (lf 15637749897) (lf 13758980237) (lf 7852466233) (lf 10604118046)))) (node (node (node (node (lf 109962438246537) (lf 11677769774) (lf 109962438246537) (lf 109962438246537)) (lf 3288703019) (lf 114363102445710) (lf 3195139)) (node (node (lf 1243039680132481045) (lf 16242221170) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1089973376620331187) (lf 118761685926086) (lf 3522871)) (node (lf 120409073901723) (lf 103366643761306) (lf 6375989279) (lf 3359079)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 129758144315562) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 114912791199944) (lf 3326223)) (node (lf 10256632915856673923078) (lf 1499191) (lf 5973286937) (lf 3195205)) (node (lf 1302559) (lf 12685107357) (lf 128658297356515) (lf 3375473)) (node (lf 88858040197222780681601030) (lf 50033081294923) (lf 1657386792527724592) (lf 133051108442136))) (node (node (node (lf 96217938927759) (lf 15435874371) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 133605361377491) (lf 3473695)) (node (lf 48932092846101) (lf 1515577) (lf 121510733439179) (lf 3457359)) (node (lf 87971601793166) (lf 696393) (lf 1612345848116297766) (lf 3375481)) (node (lf 7046832169) (lf 128657491869899) (lf 134156727894194) (lf 10603487262))) (node (node (node (lf 6493974569610265067656) (lf 128657222615126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 16443449557) (lf 3309867)) (node (lf 32437673631771) (lf 101716906541208) (lf 121510733455517) (lf 3440987)) (node (lf 270365) (lf 56630151012359) (lf 7584161833) (lf 83572547584016)) (node (lf 58827831877675) (lf 15906480269) (lf 206715971371064) (lf 12482723875))))) (node (node (node (node (node (lf 1006706695) (lf 1876003) (lf 1006706695) (lf 1006706695)) (lf 90067113590792198824411146) (lf 43435743043599) (lf 2007229)) (node (node (lf 7674638256168252833928) (lf 126458467762266) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11289920813158069854242) (lf 48934106587207) (lf 3506479)) (node (lf 50029859659787) (lf 32439015923739) (lf 14832738461) (lf 3342685)) (node (lf 88521357631641) (lf 118211393167559) (lf 59930565173291) (lf 100065222246416))) (node (node (node (lf 2885804043) (lf 133052584837166) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 62127843434569) (lf 3326211)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 3825639445) (lf 118211594469526) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 1585318752055656528) (lf 3539303)) (node (lf 1876141) (lf 14564270279) (lf 13429720636300764741676) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 12483076154) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417102) (lf 63228026200147) (lf 3211543)) (node (lf 14429659287) (lf 1396146674501828630) (lf 119311374647448) (lf 3162439)) (node (lf 10551960966121102983190) (lf 4094042145) (lf 860261) (lf 3539313)) (node (lf 127005875314855) (lf 58829979607051) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 113260302041231) (lf 119860592590926) (lf 113260302041231) (lf 113260302041231)) (lf 7583703087) (lf 5973385299) (lf 3227941)) (node (lf 119307280490633) (lf 466999) (lf 120960977617050) (lf 3162451)) (node (lf 2214846493) (lf 1876169) (lf 127558852821158) (lf 3539321)) (node (lf 11342766217) (lf 6241787981) (lf 7852679221) (lf 113260301500446)))) (node (node (node (node (lf 4764852231) (lf 16241279011) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 12322848423038629232654) (lf 16443613373)) (node (node (lf 1269911) (lf 15435874405) (lf 1269911) (lf 1269911)) (lf 133602945179827) (lf 12617996333166656897094) (lf 3277107)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 778319) (lf 3473761)) (node (lf 88521290514584) (lf 117661570236615) (lf 1630362445917274154) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 5436448785) (lf 3514795)) (node (lf 30238650343447) (lf 7852171285) (lf 729175) (lf 3375425)) (node (lf 121506572181645) (lf 4094074909) (lf 1585317652275527712) (lf 3391851)) (node (lf 30239724216359) (lf 15638077641) (lf 1067481769849749676) (lf 117657945423896))) (node (node (node (lf 43433863536651) (lf 12483166266) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510351) (lf 12470512453668838203458) (lf 3375389)) (node (lf 12282224791) (lf 101717107859607) (lf 51133398278219) (lf 3342663)) (node (lf 88521357615255) (lf 175925887369248) (lf 1908965) (lf 3473779)) (node (lf 126456052383911) (lf 120410416455883) (lf 1666395641519685682) (lf 119857237147676))) (node (node (node (lf 44532435656719) (lf 128656685744206) (lf 44532435656719) (lf 44532435656719)) (lf 3288670225) (lf 7852466261) (lf 3162407)) (node (lf 7969714099905612644488) (lf 466997) (lf 6241869909) (lf 3408215)) (node (lf 2214846481) (lf 125358554317000) (lf 127008761233574) (lf 3359103)) (node (lf 15637815465) (lf 14027432139) (lf 1103514964915290292) (lf 15369224222)))) (node (node (node (node (lf 1122313) (lf 113261375242286) (lf 1122313) (lf 1122313)) (lf 128654538801323) (lf 114363102478534) (lf 3129438)) (node (node (lf 1728667) (lf 917605) (lf 1728667) (lf 1728667)) (lf 133603213631667) (lf 119311441748167) (lf 3424567)) (node (lf 120409073885339) (lf 846779546229620890) (lf 6376087583) (lf 3162467)) (node (lf 352291) (lf 5436416071) (lf 129207851638955) (lf 126453501706256))) (node (node (node (lf 112711552868493) (lf 126456051843126) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 101553901283135817486237712) (lf 3211535)) (node (lf 47830836371463) (lf 12685090997) (lf 729173) (lf 3522881)) (node (lf 8117414157133615939724) (lf 12685107381) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 56628540203047) (lf 15638012041) (lf 62129454063665) (lf 126454038577176))) (node (node (node (lf 43433863667727) (lf 14630469699) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688270) (lf 133605361361107) (lf 3359007)) (node (lf 1253401) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3359055)) (node (lf 720663361889681550) (lf 680003) (lf 57731273482311) (lf 3309941)) (node (lf 3825541159) (lf 119860593524939) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 114908697059469) (lf 14362124374) (lf 114908697059469) (lf 114908697059469)) (lf 97318524526737) (lf 14832804051) (lf 3162411)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 6241755165) (lf 3539287)) (node (lf 2214830105) (lf 56630687899719) (lf 7047274569) (lf 3473791)) (node (lf 1400875) (lf 14832771277) (lf 7047159865) (lf 133051511095326)))) (node (node (node (node (lf 109962438312073) (lf 15369355310) (lf 109962438312073) (lf 109962438312073)) (lf 4094009387) (lf 113813011087502) (lf 3227907)) (node (node (lf 10537345173) (lf 128658296356966) (lf 10537345173) (lf 10537345173)) (lf 3825639475) (lf 972895731106496662) (lf 3359035)) (node (lf 14698373275) (lf 846779546229620890) (lf 6241853521) (lf 3408231)) (node (lf 1417385) (lf 7047094345) (lf 129207784521898) (lf 85772107743256))) (node (node (node (lf 17043571204107) (lf 12482797626) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349391) (lf 114912656949392) (lf 3490065)) (node (lf 10256777031044749778950) (lf 31339772796951) (lf 729113) (lf 3227973)) (node (lf 18144022454295) (lf 12685058205) (lf 133056343867619) (lf 3441009)) (node (lf 88859811084653856798556166) (lf 58829174317131) (lf 1657386792259289136) (lf 86871887822876))) (node (node (node (lf 113810124972175) (lf 15704342595) (lf 113810124972175) (lf 113810124972175)) (lf 3288719405) (lf 14698602707) (lf 3490079)) (node (lf 84628054252200188107210772) (lf 3825655861) (lf 121510733373595) (lf 3490127)) (node (lf 87971601760398) (lf 696397) (lf 1612345848116068390) (lf 3424633)) (node (lf 7046897705) (lf 1679437) (lf 134156727763122) (lf 95668115193886))) (node (node (node (lf 7674566190327676371080) (lf 14362214486) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 14564368533) (lf 3359023)) (node (lf 50029859676187) (lf 1531963) (lf 14832853197) (lf 3473755)) (node (lf 2214797329) (lf 56630687883271) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 32438747488267) (lf 8707854109071898132620) (lf 206715166064696) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a455c45d0939 0x99c3c248ad8a92 0x143c20448af84e6 0x156a459c4291163) (w 0x157245ac35306b2 0xdba45bc1950336 0x10741e888b9875a 0x108420d48bb883e)) (q (w 0x107c1d2841a917b 0x2306230849c917f 0x230e1e8836f070e 0x91a462c8af0b7d) (w 0x20843cb88c7808a 0x19fc38e855b0fe2 0x22bc2df873d0c66 0x232e3b8871c9193))) (q (q (w 0x9941a885610d5e 0x1e6c2fb8173036e 0x228441d87f5104a 0x233e3b88656919b) (w 0x234e0a388d18d5e 0x142c0b9810906a2 0x15cc44387f11096 0x233646688af0bee)) (q (w 0x174c46ac0c70941 0xe1c1b783d10b32 0x12a430185530bd6 0xffc21c88cc91af) (w 0x23c18d82150462 0x1eda466c0ab01a2 0x1dc435748d9897e 0x237625f87ba91b7)))) (q (q (q (w 0x14c42ce80d31199 0x51a466c3d10b32 0x108446448df8212 0x23740fb80650836) (w 0x2386047831a9193 0x10e41ff8037042a 0x166429888cd1192 0x23261e8859d01a2)) (q (w 0x184466c4390835 0x17ec316876291c7 0x18c435b48e58e46 0x1c9c473c3510d6f) (w 0x156c0b982e704e6 0x1edc3d087a70efa 0x1d8432d48e9897e 0x18bc35a48eb8e42))) (q (q (w 0x23a2476c65f06a2 0x34c47188d90ae6 0x235c46e80d11192 0x174c2ea84a109c6) (w 0xdbc1e885990a62 0x154c1b8838d070e 0x17ac30386050c06 0x3e418d48c98952)) (q (w 0x23a63b0875e91af 0x1d8439f48ef8d62 0x232446048f18ebe 0x9cc1a848c18952) (w 0x12741d684ca9193 0x180c2cc84170ba6 0x18c43b348f38bd6 0x23de29d856491eb))))) (q (q (q (q (w 0xdba47cc0c7094d 0xf4446188fb8986 0x154c47c85d30b32 0x19fa461c5eb0c06) (w 0x233c3ae48fd8ee2 0x1d7c3b0870c91ff 0x14b2481c52d1203 0x1802482c1730a22)) (q (w 0x1fc43d0857305ea 0x24262b985f8920f 0x118425380910bc1 0x2436467870a9217) (w 0x185a487c9050296 0x197c31789118ef2 0x144448ac14b1227 0x185a48cc173122f))) (q (q (w 0x1d7448dc6330ede 0x1fd4483850b123b 0x1d72483c9190fd6 0x34448349198ee2) (w 0x129c45d80ab007a 0x242c29d85d3093a 0x154c46188f307aa 0x22ee46085eb0bc6)) (q (w 0x1dba461c7710e15 0x23ce30b870b0ee2 0x232c3ae49078a5a 0x15cc484855b1217) (w 0x1a7e3b8869e923f 0x248645084350f2d 0x67436187090cd5 0x17f2492c3611247)))) (q (q (q (w 0x24a61738927923a 0x222c41d892b8a16 0x20da48fc5e3123e 0x178c48f88871256) (w 0x1664298838d06e2 0xf4430284e30c06 0x247e2a9838706de 0x1584495c62d0e45)) (q (w 0x6ac10781cc925b 0x24be16d82d503ca 0x16741c6891f01a6 0xe1c1b783d10c06) (w 0x16642e985d50aa6 0x22ec1c3836f07a2 0x17ac30185531182 0x247448448bb8bda))) (q (q (w 0x83c14c81ca9183 0x15bc2b281e90356 0x230443d891f8712 0x166c43f85ed0bc6) (w 0x22ec1ea88750a16 0x180c2cc83d106de 0x1802498c5530bd6 0x92c16e868911ea)) (q (w 0xf440c81cb05aa 0xebc0d5841d041e 0x15940d681e90ae2 0x178c2a983890ade) (w 0x230443d460183ee 0x24c42f080930c02 0x166c43f85ed0bc6 0x154c2f583d106de)))))) (q (q (q (q (q (w 0x16641ea88750a16 0x17ea300c6031176 0x1dbc17386330eba 0x24bc47ac617105e) (w 0x178c2a985550ae6 0x19fe46d867e9263 0x2064133824b06a2 0x83c01e816305ba)) (q (w 0x6ac20e80ef01e6 0x6b40f483af076e 0x21ec1c4856f0aca 0x175c04680931262) (w 0x166c0fb887f0bda 0x154c2f583d106de 0x16641ea88750a16 0x23d2498c6031176))) (q (q (w 0x246434948f58532 0x21ec2b988f49233 0x1ebc49885e1123e 0x142c30084a9097e) (w 0xf541e8887506de 0x178c2a985990b36 0x22ec43f85ed0bd6 0xf5427146018c06)) (q (w 0xb9c48e85fa91eb 0x17ec47f81469263 0x60c17a88430212 0x33c3d7831b0fd2) (w 0x142c05580c5011e 0xb74472855c91ff 0x23fc16d82d5035a 0x21d42858931105e)))) (q (q (q (w 0x175443d857311ea 0x1804298853b0ba6 0x18142f188bb10fe 0xb7416a46018c0e) (w 0x23960f485809177 0x20e247fc4610bc1 0xb9c25087b9019a 0x24242fd84a9097e)) (q (w 0x117427149318ae6 0x24d604a84e69267 0x107449bc3ef1171 0x24ee04884a69273) (w 0xe3444f891d1261 0x24d4444850b1276 0x229430285e30bc2 0x1cf2498c60110fa))) (q (q (w 0x16fc3b7893b8ee2 0x24c249ec5730c2e 0x24c6300887d08c2 0x132c273836307b5) (w 0x129c24e80c7011e 0x1fcc0c2890e927f 0x132c21c80cb0f32 0x10841d6850b06de)) (q (w 0x107c20b8889007a 0x12a4055893f09c6 0x174c1c6849d094e 0x180443e89310a7a) (w 0x18062f586050aa6 0x243e21c843b06dd 0x24c6062829905a9 0xbd417387b91072))))) (q (q (q (q (w 0x158c16d493f85ba 0x17824a0c2990bc2 0x24fc4934943812a 0x180428684af0bc6) (w 0x107c45f8392927f 0x19863188660928b 0x199c4a3c75b0e69 0x1afa4a4c19d0b4e)) (q (w 0x169e1b085a7128e 0x96a31fc7130c7d 0x6dc12249478426 0x253614b82d49297) (w 0xf5427185d30b31 0xc624a7c6050c06 0x99c3e14951852e 0x5241a8834d024a))) (q (q (w 0x1b8c3248437017a 0x1b1c365861b0c46 0xd4c009838307ce 0x14b424784910a52) (w 0xd42092c50d095e 0x13cc3ec46cb84ce 0x14a421a89539116 0x1434257852d024a)) (q (w 0x195c37686b10e1a 0x1d743af86330c56 0x35c07781630bf6 0xaf416a82dd05fa) (w 0x8c401e81cb0272 0x25c0d5841d041e 0xecc2208093011a 0x15c40f483af076e)))) (q (q (q (w 0x247c2b2856f0bc2 0xf441b783950712 0x154c2aa853b0b32 0x181c30284010bc6) (w 0x180c4a785ed0bd6 0x31414c892e824b 0xb9c3db8837123f 0x1434257892705ea)) (q (w 0x4942f685e30aa6 0x25562f188c0925f 0x255441d891f0f75 0x154c25782f505ce) (w 0x143449781250bda 0x1a143a1865c824b 0x5cc05c88de923f 0xca43ec492f8a1a))) (q (q (w 0x255e286861692ab 0x5724acc3710839 0x1f3a4adc15f011e 0x255a4aec34d0652) (w 0x17f43ae86330ede 0x4962f18125095e 0x255e14d81190635 0x1edc41b80c305a9)) (q (w 0x249c16e82f505ce 0x257e28684af1182 0x95c12d81e3039d 0x257a4b1c06312c3) (w 0x1ac41a8495f8bc6 0x974315816312cb 0x18c12b875f12b6 0x79416e81cd0bfa))))))) (q (q (q (q (q (q (w 0x259e06782db05aa 0x12bc4b389291075 0x24a62f1850d12be 0x20dc4afc0c505a9) (w 0xb7417a82e70f6e 0x12bc48e89090bfa 0x9744b249678a1a 0x7343af82570c56)) (q (w 0xb5416e81e50bfa 0x20ec055803d05b6 0x143449781470292 0x1d7e0848173095e) (w 0xb9c3dd895f1075 0x1d742fe82dd05ea 0x12bc3af86570c66 0x18ce4b3888b0fea))) (q (q (w 0x15cc257891d0bf1 0x18cc425884f0a1a 0x14ec2ea83191252 0x181c2f181250b36) (w 0x24fc4a786030c02 0x17560318258824b 0x1806285850d10e9 0x522319c11b09cd)) (q (w 0x1d7e0b986578212 0xb4a494c939083d 0x24be0e3856d03e6 0x1faa462c5731189) (w 0x91a49cc50b0a22 0x1f7c3f1893f8402 0x210c2578906929f 0x25962fb85be92bf)))) (q (q (q (w 0x1c2c39e83510a5a 0xe3444349678d5e 0x1da4346496990ea 0xa1e0ce82870cc6) (w 0xb12346c0d502c1 0x15f42dd496b85ce 0xeb4252426384c6 0x24ec38e496d874a)) (q (w 0x235a4b8c5b912df 0x2bc0a548d78646 0x1a7c357497382da 0x24de23a893692eb) (w 0x52a4bbc1c90acd 0xc6a4bcc34f11a2 0x32c0ad497b867a 0x5724bec7df1032))) (q (q (w 0x18c416497f80c6 0x1c4c38849819022 0x1b724c2c6b51307 0x1c4c36f46dd8e86) (w 0x1a5a4c3c6870dbf 0x2434295462b8c56 0x1be63b886f88d2f 0x1db435049898e16)) (q (w 0x44c08a88448d43 0x190c39d86689317 0x105a04ec09d033a 0x1dd430b4643871a) (w 0x13fc1e784e8931b 0x23ee26088fa931f 0x264640d806310cd 0x9244c9c62d0d09))))) (q (q (q (q (w 0x18c40c49958d66 0x20624cbc50d10ca 0x146c43249998a1a 0x14643f4499b8fce) (w 0x22124cdc99b0a3a 0x1dc4349499d8a16 0x268647785fc933f 0x1a6a4d1c99f0d5d)) (q (w 0x1a6e32f82c90c5e 0x196c378c7610de1 0x1bb24d3c493134b 0x26a63ae86ed8ee2) (w 0x1d1a4d5c62b0cb5 0x1dda4d6c5bf0c62 0x185c34289af8e86 0x1a224d8c2490d0b))) (q (q (w 0x1bc436d49b38c62 0x26de173882e936b 0xdba4dcc1c905b5 0x12bc41749bb89fe) (w 0x26fe376870a937b 0x14aa4e0c62f0cbd 0x1a3a317c62f0e22 0x188e33482890c46)) (q (w 0xd82347c8790355 0x18a433649c38d76 0xa9c4914629833a 0x25418c466d86c2) (w 0x27161068923863a 0x4644e3c0c302b5 0x272e2a985dc9393 0x26141a749cd8a9a)))) (q (q (q (w 0x274608e8160939f 0x12824e9c50d1085 0x18c0b049d588be 0x276629d859a93af) (w 0x1b5a4edc11b02b5 0x277e38589dd8ee2 0x278e29589e1881a 0x1bbc4f2c76d0df5)) (q (w 0x279e29d85e08ddf 0x19724f4c3870839 0x1d8436d49eb8dba 0x27b60e4825a8db7) (w 0x27be4518449110d 0x185c1a788db0edd 0x212c19487d491b7 0x1f6c194885093e3))) (q (q (w 0x27d62b9855e93e7 0x1fa24fbc8ed0295 0x1fca4fcc50d0a22 0x14443fb89fb8a66) (w 0x27fe28887ee93fb 0x176a500c5010265 0x52a501c54d0aa6 0x1282502c249123e)) (q (w 0x1de2503c4c108aa 0xdb426247798e26 0xa5416a436786ce 0x1d02505c0c51413) (w 0x12bc40c4a0d8c5a 0x8bc11d859c941f 0xd941b4843e9423 0x1cb63b8872c9427)))))) (q (q (q (q (q (w 0x28562dc88f10bfd 0xd4250bc26506a1 0x13aa50cc265132a 0x1d3250dc3bb0882) (w 0x1dc43a4474d8ec2 0x28760c3815a8e93 0xfc41ec4a1f8196 0x18c510c4e709d6)) (q (w 0x289614a831a9447 0x17c0db8a190f21 0x143c28588671322 0x6dc4434991807a) (w 0x6dc50c4a279062 0x1d2c3b686949453 0x28b613e83189457 0x4340ad4a2f83ee))) (q (q (w 0x28ce3ae85fe9463 0xc6a51ac69f0eb9 0xc2a51bc2b1056e 0x210a51cc34d12ea) (w 0x1da430c4a3b8642 0x6740028663147b 0x29060fd8203147f 0x1e22521c5e50bf9)) (q (w 0x291642087e300be 0x92a3a5c76d0e95 0xed400e4a478402 0x91c33f834e803b) (w 0x6b413e82d0876b 0x186c30c80049493 0x186e350871e8c33 0x1c7e16489190bfd)))) (q (q (q (w 0xc3248cc22d0431 0xb9c4084a4b92ea 0x293e287882c949b 0x2946285850f10cd) (w 0x92a529c285061d 0x18c43534a55836e 0x1a9e17287ae8c63 0x158252bc0ab02c1)) (q (w 0x153429f4a59836e 0x296e31686988a7f 0x219252ec3d5083d 0x18041ea8a5f8a1a) (w 0xb9c1a84a618a1e 0x10d413485be94c7 0x299e2b985fe94cb 0x24ee2df893b0dad))) (q (q (w 0x1f9a316c62d0d65 0xf54534c50f0a22 0xca451c4a6b9272 0x29b610982569473) (w 0x28e2316c62d0e81 0x14443d04a39850a 0x29c628887e094df 0x1742309c6130b31)) (q (w 0x13ec4dd4a73850a 0x13aa53ac4e31377 0x143c52f4a778236 0x47c22f84ea94bf) (w 0x29ee049815a94f3 0x1f7a53ec47d0bdd 0x47c2734a7f8a22 0x2a0e28887f29503))))) (q (q (q (q (w 0x95a398c7430e61 0x95a542c22f046a 0x296c3914a8783c6 0x294a52dc561058a) (w 0xc2a30dc5610c36 0x8042c74a89850a 0x1cbe3b6872e9517 0xc22546c27904b1)) (q (w 0x4741904a8f8c62 0x2a4e28588449523 0x221a54ac11b0232 0x142c4444a978a16) (w 0x1b9e3b486e69533 0x1da43684a9b8d76 0x2a761ea84ea8da3 0x2a7e41282650f35))) (q (q (w 0x2a7a550c23d04ce 0x25c2744a9f915e 0x1292552c4e31547 0x11742754aa7870e) (w 0x2aae3b087209553 0xdba556c38d083d 0x25b42508aaf88f6 0x18c20d4ab187ee)) (q (w 0x2ad608d81609567 0xb6a49bc9370949 0x12d42fe4ab784fa 0x2aee13e83209573) (w 0x25be2df896f0abd 0x107a55ec7310b1d 0x26b43444abf80c6 0x7360f281cc8d13)))) (q (q (q (w 0x2b0616d89ad85aa 0x2b160ad8ac3812a 0x28f435d4ac7819e 0x28fa35dc361000a) (w 0x14c42ee4a3d84fe 0x2b2e14b82da9593 0x299a566c2970641 0x144c40d4a35946a)) (q (w 0x153429e4acf9032 0x2b4628788168a7b 0x14b24e7c9cf0a51 0x1c4c3a24ad3886a) (w 0x2b5622e84a08e8b 0x2b5e27f83d309d1 0x128256cc3d5082d 0xd4256dc4a7074e))) (q (q (w 0x67256ec2c71346 0x8ac49246238c46 0x51c48685288457 0x13ac1f884e695bf) (w 0x146c058814695c3 0x2b9614b85e095c7 0xb52573c5630a7d 0x1db432c428d851a)) (q (w 0x2bae479852895d3 0x1354576c9e50ee5 0xf0c35d4aef8c2e 0xf642714af1877a) (w 0xad42eb85ee95e7 0x26864d0834c95eb 0x174257bc11d0635 0x120a57cc591060e)))))))) (q (q (q (q (q (q (q (w 0x7a57dc49b0932 0x14b200fc1f10756 0x1bea57ec493137e 0x110c35d46fb95d2) (w 0xf0407f84d895d3 0x2c06486852c95ff 0x17fa581c0fd028d 0x240e2b984bf1206)) (q (w 0x269a582c18912b5 0x2c1e57180b10962 0x2c261b7845107ad 0x177a585c38d094d) (w 0x2a1c12d4b0d824a 0x135c4c48528950f 0x189c35686d4961f 0x204a588c0050796))) (q (q (w 0x16ac2cc4b13852e 0x107258bc3d1162b 0x62c0af4b1980be 0x1c4258ec05f1637) (w 0x2b4c46287118e8a 0x1d163c28435030a 0x1772462c0c31639 0x277c2044b1f852e)) (q (w 0x13cc3e14b218a5a 0x2c9618d88129647 0x2092593c3230639 0x26ac1634b298ae6) (w 0x2c0658081469657 0x51a596c4290b71 0x156a4d3c0b9134e 0x2cbe3928b299652)))) (q (q (q (w 0x14ec598c5eb0bb5 0x2cd6212852c9667 0x2cc259bc16d0f49 0x1de437a4b398b26) (w 0x2cee24987798c2e 0x185a59ec91311bd 0x2cf440947738ee6 0xcf43e14b3f8fbe)) (q (w 0xd825a1c4f31683 0x5b459f46c58d8a 0x1c8a59fc7df0a2e 0x156c4d7c617135e) (w 0x1e925a2c8250ae6 0xa642ef4b47819a 0x242c2ff4b498bd6 0x208441285730ab6))) (q (q (w 0x1a4e46186929697 0xbac25383711695 0x12a426087a50122 0x176c29885df1022) (w 0x29345a54b4d8bd6 0x52a5a7c49d06e2 0x1084292841b007a 0x197c3b8873d0b72)) (q (w 0x2cbc2ad87130e3a 0x20842d088250ae6 0x1e9406587df0a16 0xdc40558b4f097e) (w 0x14c45a6849d0942 0x206c5a485eb0bb6 0x25c64b8855a8cbf 0xb743a18699058d))))) (q (q (q (q (w 0x1f7c07687410172 0x17c03d80790b72 0x2084412843f0ae6 0x1e9413e85a10842) (w 0x2e414d808b167e 0x17c21f40798fbe 0x2064408809100f2 0x17ac1b485df0532)) (q (w 0x197c1c98417083e 0x10a450a40799036 0x204417588250ae6 0x2cfa03dc7a50b42) (w 0x1e9403d829701aa 0x12a423e84c10bbe 0x2084253849d0156 0x197e0b1815a80f7))) (q (q (w 0x1d063b788c30a4d 0x230e2b9842912e1 0x209237ac7130de9 0x17ac2ed85311186) (w 0x2cea461c5a106f2 0x230c40c49718172 0x2856318877a9187 0x230a597c617061e)) (q (w 0x1e440b839100f6 0x138a03cc8211036 0x128203cc07909f6 0x2ce403c407b8122) (w 0x230e0ad87de80f3 0x1dec34ec6b90d39 0xbac59cc617058e 0x2ccc03c4b3b8166)))) (q (q (q (w 0x2cfe1c8849c80f3 0x2d263c2805f0fbd 0x16f25a6c393082d 0x16ac1b74b4f8852) (w 0x1e640f807916a3 0x51a5a9c1730fbd 0x1c243ab4b558172 0x2d5e1b085e90d86)) (q (w 0x159a5acc5730ab5 0x1afc1b04b5b838e 0x2d7640f8b508d7f 0x2d725afc38f0ac9) (w 0x15ba03cc07908b6 0x1f7a472c56511ca 0x2cde06880c7166e 0xc3a5aec3d314e9))) (q (q (w 0x42426c4b618212 0x129c06684ca96c7 0x1b0c1b04b65893a 0x178c29885da8d87) (w 0x1d7439089090ab6 0x1dbc3ba87710ec2 0xb64408476f8ae6 0x1dde3bb86168eeb)) (q (w 0x132c21c80cb00c9 0x12742538417083e 0x14c44d7855b06e2 0xdbc03c83d10b32) (w 0x185a4d7c50b103e 0x209428588210ede 0x1dbc1b888f88edf 0x26bc59f84a90996)))))) (q (q (q (q (q (w 0x23e641088250ae6 0xf445a684390e89 0xde43b749af9042 0x283c4d788170edf) (w 0x206440d88251042 0x23e440f8b5d159e 0x207c1b78b5d1036 0x26be11385a691f3)) (q (w 0x2d22567c9010bf1 0x1e925a4c173030a 0x12fc2508b5d818e 0x1d0430b4b678952) (w 0x1f7c08687c28e83 0x58c0b9817d12fa 0x2d044094b69890a 0xd825a0c10901fe))) (q (q (w 0x27842964a9b9536 0x1c06389870093c3 0xb1a50aca150c2d 0x23044124b6b8172) (w 0x2d165a2882096db 0x120a5b6cb6d1041 0x142c40d4b6f814e 0x1e1458e87a496e3)) (q (w 0x124c21a80d90156 0x1c2c37985270a52 0x1c7439187710e86 0x20942b98b4b0ab6) (w 0x1dbc41040d99042 0x1c760b98aea8de7 0x108417a81831205 0x23141b8841d0f4a)))) (q (q (q (w 0x1c743ef80d900be 0x208441287451032 0x13b4045848281b3 0x283c379881701b2) (w 0x23e42ed85df0a62 0xf5c2cc471d9032 0x23e42f5871c8e47 0x1d0e50a830a8e3b)) (q (w 0x2d0c3ef88131682 0x1bcc40b80d9118a 0x209426483230e8a 0x177c298827d0c2a) (w 0x12a423e847b0bb6 0x23e403c88190e3a 0x2ca441040d99042 0x293417a8b468de7))) (q (q (w 0x12741b88b448e3b 0x17ac2ed853101b2 0x23bc1a6474591f2 0xbd40c185ff0edf) (w 0x23ec30a87a50646 0x15cc3a284a908f6 0x207c06c85eb104a 0x208447c836900f2)) (q (w 0x1f0c0be8b2081b3 0x205c09583790852 0x139c47a86150776 0x209427d848309c6) (w 0x2064507882100f2 0x17ac47c80d91036 0x1b6c390412b91f2 0x209437986db9166))))) (q (q (q (q (w 0x14c41dd881706f2 0x11ec2ed84e311ea 0x208440c812b08fa 0x4ae06c881b11f2) (w 0x24d2379c8f5167d 0x206c0958b3f08f6 0x1c862ef88f901b2 0x23e439084fb11e9)) (q (w 0x1bca390c0d91036 0x4ac390847d0902 0x36647c80d91036 0x142c40d83d514ed) (w 0x36606c8ad114fe 0x4ae30b8aed09ad 0x1bce188822f0429 0x283c390c5710bf1))) (q (q (w 0x1084296474596be 0x23e61c6849c918b 0x2c8a50acb3301b1 0x25404585270272) (w 0x1c2c3ae874516ce 0xdc445986d70ee2 0x2094214881f11ca 0x1bcc2ed85e3102e)) (q (w 0xfd440d8ad10bc2 0xdbc1e983f107a2 0x16641dd881f142a 0x1e406c89d90a76) (w 0x1b5e023814881b3 0xd42379c3710819 0x154c2f7474585ca 0x16be2a885ae8bdf)))) (q (q (q (w 0x29f22c0c54f0b01 0x154c57a47718aa6 0x8260cb8208942b 0x17a22bfc5470afd) (w 0xd4c1c245e98a96 0xf361aa83cc870b 0xf221e5c3550795 0x65c10543c986aa)) (q (w 0xa260cc82888417 0x16a20dec1950379 0xd5c22745a98a92 0x112e1ab844a889f) (w 0x81a226c3570899 0x6540e04207832e 0x6fe0ca81be8383 0xe021c1c3530705))) (q (q (w 0x66c29b438186a6 0x14d60cd85348a6f 0x25ca29cc19b0a71 0x265c4fc49738a22) (w 0x281e0638a06932f 0x1d7a46fc51711bd 0x664143475f8a22 0x29de1aa8b10850f)) (q (w 0x29024c8c9911271 0x143457e4a41832e 0x2b461aa8af094fb 0x2c1a576c50f1641) (w 0xd5c5744af18a22 0x2bd62888b0095d3 0x1257ec50b161d 0x189c00246258c4a))))))) (q (q (q (q (q (q (w 0x187630e80048c4f 0x1230fc61f0009 0x198c0ce40058c42 0x198e332819c8c43) (w 0x672332c6670339 0x19ac0ce46678cd2 0x19a635e8360833b 0x185a1b0c6c106c1)) (q (w 0x1db432846178ef6 0x192e3b0864a8ca3 0x194a326c7130c99 0x1ae432046538e26) (w 0x195635c86548c83 0x1b1a335c7690e2d 0x1da431a46b98ed2 0x19163b486448c6b))) (q (q (w 0x19da337c7690cdd 0x1dac33c46778ed2 0x18763b5861c8cf3 0x19a2331c76b0cc5) (w 0x1d6c30f46698ed6 0x19963ad86648c3f 0x1235ec75b0d7d 0x1cec33340058e76)) (q (w 0xd8639d83608ccf 0x1b3231dc7090c75 0x1c2437446bf8e12 0x1b1e38487048d83) (w 0x1b0a312c7090c49 0x1ab431e46c38e12 0x19d635686748c7b 0x14da313c6ad0c4d)))) (q (q (q (w 0xd6429a453786b2 0x14e61ac85388a6b 0x14d229bc5450a6d 0x151429c45358a8a) (w 0x15062a685408a73 0x265a356c4791429 0x146c5aa46cd8a1e 0x1c160b68af08dd3)) (q (w 0x257a384c51b12e1 0xdc420b471393a6 0x1cee194834c8e2f 0x1d6e2bb85791249) (w 0x85a3b0c0931581 0xc8418d8769845e 0x1aba3b6c0970ed7 0x1894348477b9236))) (q (q (w 0x17f44d484908d23 0x103c4f5814892bf 0x265e0a487de92e3 0x1aea4d4c3db082d) (w 0x9c1bd837307da 0x10242c5859109aa 0x1b7439887010816 0x205440e87771222)) (q (w 0x189a4f5c3c10ff2 0x1aea50ac14b016e 0x1c6a578c37b06e6 0x7743144b018c4e) (w 0x2c3e3bd8350960f 0x23be1a888ef0bfd 0x2c462b881ad0ad9 0x22ea564c27d1591))))) (q (q (q (q (w 0x11042734b2184fa 0x27040a34b2381f2 0xdc42044b299222 0x2cfe35b834c9667) (w 0x1c924afc0b312bd 0x1dec1a647258e02 0x2d2e468834c968f 0x12725aac1470fbd)) (q (w 0x2cce22084cf1666 0x257a5afc0b30921 0x1ca42bf495f85d6 0x23c25047298cc6) (w 0x128404784e696cf 0x189c367838296e7 0x2dde22084a096eb 0x18b61a8862d0b7d))) (q (q (w 0x2ba23b0c0990ec1 0x22cc205837b004e 0x20741e089eb0b22 0x1dcc39784290ff2) (w 0x16a24f5c9110dbe 0x6aa5bcc58b0442 0x5f44e74b7b903e 0x2a6e54d844c96fb)) (q (w 0xe12577c3c115dd 0x102c4598b7f801e 0x10a43a04b818852 0x2e1606584a09707) (w 0x1416282850706dd 0x16e25c3c5310ba1 0x162c5c088b30aae 0x246c39786df0e7a)))) (q (q (q (w 0x208c1e087731222 0x12bc25d85a100f2 0x2e06314873880f3 0x102c20486c916fd) (w 0x2e2625d851f0cd2 0x1e925c5c1830699 0x283c25f8b8d96d2 0x10a45c1852b171f)) (q (w 0x12440558a309723 0x1e945b488190892 0x14b448281830fbe 0x173c150834c9727) (w 0x9c40ce85e705de 0x2ccc361896704da 0x12a450784bb0a42 0x13bc27987c31726))) (q (q (w 0x246c2148b9109e2 0x24444c186f50dbe 0x26343a686170d6e 0x2cce40e88150ff2) (w 0x1e940c688af12cd 0x14b427984bf0f86 0x260c59981630a56 0x2cce214891b1222)) (q (w 0x12725c8c1d50339 0x2e562528b938126 0x20925c6c1831719 0x2da42954b339666) (w 0x283c412842911e6 0x1c625b4c4bf0f4a 0x2e5e29b844d0d82 0x2dfe2058b7f0811)))))) (q (q (q (q (q (w 0x103a5b4cb691705 0x2e661bd84930016 0x208a5b4cb691049 0xe2c1e08b9b91ee) (w 0x15c42b988211712 0x1ddc36f8a0d0b72 0x147c25780791222 0x207425d86690d92)) (q (w 0x168427784f1102a 0x14ec2cc4079904a 0xeec1e08823173b 0x205440e88211712) (w 0x2e7e25784ef09e2 0x2e8640a881d1535 0x2e8426d80250c4d 0xf04459840b06fa))) (q (q (w 0x16e42df8227115a 0x1b7c5068b9f0ae6 0x1dcc488877713ca 0x1b1428f84af0ff2) (w 0x207425d86bd0e6a 0x1e427784f1102a 0x2ccc5078825104e 0xaa42f4407996d2)) (q (w 0x2e3429642a98bfe 0x10a44888983173f 0x176a5d0c079104a 0x17e25d1c5eb08a6) (w 0x133c45942a98552 0x27ac5cd4ba5891e 0x1c6441388210a6e 0xde440a881d0d86)))) (q (q (q (w 0xd843aa82a90ae2 0x1b7c5d2837106e6 0x263448886f111d2 0x13bc2788815103a) (w 0x2da45d08819104a 0x129203cc0791666 0xe2c2b64361819a 0x2cce2f685dc93d7)) (q (w 0x71c16c4b69851e 0xd345bd82dd0e3a 0x2e6e1918341067e 0x10225d0c5d316c9) (w 0x189a5d2c3e707c6 0x103420480290016 0x2ea6179819c974f 0x1af41b98ba70925))) (q (q (w 0x1c1e27c87030e0e 0x50c3ef811102b1 0x2eb61f983d89757 0x2ac0b1803d1755) (w 0x2ebe53d84e69757 0x205440e817d0e0d 0x45427347078ff2 0x12445d9c4411763)) (q (w 0xf8c3e1840b1756 0x206c38384ed09ee 0x14b436f898d0de2 0x209421489111306) (w 0x1c1e03c8819141e 0x1c0e35e870309f1 0x24143ef811b09d1 0x12445d5840b0776))))) (q (q (q (q (w 0x1c1c27a84690f86 0x1bc436f89830a5a 0x2094214898d1222 0x1e440d8819141e) (w 0x112c2e5470789da 0xf4c47d8b669757 0x2ed640f84e309ce 0x103420480290799)) (q (w 0x2ee61fa807e976f 0x1c1c4128429173d 0x2ed25cfc9111306 0x206c25f87a508be) (w 0x117c2714bb589da 0x205440e8b890776 0x1b7c25b848509da 0xa0c1034b899222))) (q (q (w 0x8742e78679033a 0x15f436486bf004e 0x2dfc2c784410be2 0x2bcc2dc85bd0816) (w 0x2e241ef83ed07c6 0x20744128bb51046 0x12ec24284010ff2 0x1cbc4c6874d0a3e)) (q (w 0x283448886df0ee6 0x13b43838b9f0eee 0x26ba33cc0791036 0x15cc2dc85bf07da) (w 0x20742c18825135f 0xdc42524af3902a 0xfb41f1858a9713 0x16fc2d28b90976b)))) (q (q (q (w 0x17c42ae88250b72 0x270c3738bab0bce 0x208c2998bb50d86 0x1cbc506867915e6) (w 0x1dcc3bb8aab0e9a 0x1fe440a881d131a 0x12ec03c8707090a 0x19e65cf851f096e)) (q (w 0x209a373c45d16e5 0x2e7c25486e70cf2 0x1e440d84ed0e0e 0x1e45c1882480f3) (w 0xd344c285288cf3 0x23dc1d9849c8e0f 0x26ea06cc0d90716 0x2e3c33c4af38716))) (q (q (w 0x1e448889830a56 0x13aa03cc8250852 0xad42f74679823e 0x2dce14d85e0856b) (w 0x159a5c7c9350bc1 0xc6a5c8c56f0752 0x183418d46118c22 0x2eee08b831a973f)) (q (w 0x17725bec32916f9 0x1a5c0a34bbd8132 0x2f0630285de977f 0xb525e1c09f0135) (w 0xde42474bc5812a 0x1db604c876c978f 0x2dda5e4c38b1729 0xeec2744b778156))))))))) (q (q (q (q (q (q (q (q (w 0x2f3614b82d29797 0x140628084fd06dd 0x826332867b0411 0x19ee5db86d11385) (w 0x2eba317c62f1221 0x159a5d7c1110312 0xf43794bb78396 0x22e2379c161094a)) (q (w 0x2c5245cc47b07ee 0xec0404b1587a6 0x188433b8206979f 0x26343a685ca97a3) (w 0x2f562b8856497a7 0x2dea5ebc29505b5 0x2d525bdc33f0682 0x2f1a5aac0ab01aa))) (q (q (w 0x17823bcc7790892 0xfdc1b74bc788c6 0x2f6e14b831a97b3 0x1f25eec11d0639) (w 0x2ef42ed407d8066 0x2f7e3358620977b 0x57238bc3bb0e2d 0x13525f0c05f0312)) (q (w 0x1bb437c848f0e2e 0x2f8e1c685648e2f 0x1e1402f8b3702bd 0x58c0b681810fbe) (w 0x2f9e23a88f497cb 0x2ac07c813f1185 0x1c040b1849109ae 0x4fe4888aeb0dea)))) (q (q (q (w 0x4fa461c3cf1549 0xd6c1c1413f8892 0xb43138a770d9e 0x123c26a84d70026) (w 0x46c4cb46cf8922 0x8cc10a499781f2 0x2fae503836e97d3 0x1a2a5f6c0d10fbd)) (q (w 0xf2a13ac2750cc6 0x4c21e5c9c30da2 0x2d7a345c18d0066 0x2cdc25246d18962) (w 0x2cde40c855b06e2 0x1f0c3ef8b050f09 0x2d240be8173030a 0x52407d8a1496bf))) (q (q (w 0x285638885bc81f7 0x2fb25f7c50109d1 0x110425380ab0296 0x1c2c33086f909aa) (w 0x1e945f285290e2a 0xeec1e8803d11f6 0x207c1c68643083a 0x2fb62548079102e)) (q (w 0x124424780130705 0xe3404984a48707 0x11243674bf191f2 0x2fce1c38b948d9f) (w 0x2fc25f3c47b17cd 0x2fb603c881717da 0x1f7c58580ab0295 0x10e402f836f08aa))))) (q (q (q (q (w 0x18525fac03d103e 0x2d742524bf78d5a 0x1d045aec4a9097e 0x205c1c68bed0842) (w 0x1e923a0c81b00f2 0x12a425f8bf317d6 0x207c58b8b8d0a52 0x260c29f8079102e)) (q (w 0x23d23a0c7411222 0x24c47c4b8d88be 0x2e344dd88b912da 0x205c1ea8643103e) (w 0x8525f5c74100f2 0x16642cf823314f2 0x1d045f5853f07aa 0x14a23a0c079102e))) (q (q (w 0x112438b870b16be 0x23d238bc079102e 0x26ec53cc3d51546 0x206c1ea84170712) (w 0x205c413881f0e2e 0x1e9238bc81900f2 0x293417a88131416 0x22bc1a88b7d05ba)) (q (w 0x26ec281843b0f86 0x1adc40f8b5f14f2 0x1be4367881b0e2a 0x1084293870b0dda) (w 0x20543fc85830aaa 0x1c5c4128079102e 0x29e2367c819104e 0x18261ea85990c12)))) (q (q (q (w 0x1b3c29f813f1036 0x205c3a08819141e 0x2c2a09fc82700f2 0xdbc0e5845101a6) (w 0x2fc432183b3079e 0x26a367c1e9103e 0xecc47247178142 0x207c551cbf10e83)) (q (w 0x2baa5f5c38d17c6 0x2d7e03c881716be 0x2d7a5f6c9010a51 0x1e440b8beb141e) (w 0xe025f5c13f0a82 0x157433480150d92 0x15cc218842d0bca 0x20744128b4516da))) (q (q (w 0x2aac4108079102a 0x10b43344bf9931a 0x8742c64bfb8d92 0x75c0ce85a50b76) (w 0x179c2ff855d0d86 0x15cc218842d0bca 0x205440e882516da 0x1d7439e85330ff2)) (q (w 0x1cbc4c68aab1236 0x149a5fec8210ee6 0x2ffe48d870b17f2 0xe02600c6690d91) (w 0x2cdc00a852b17f6 0x20945a285730aba 0x208403c8815103a 0x2634555891b0e16)))))) (q (q (q (q (q (w 0x2ffc25b84bb0952 0x2ff42934b37890a 0x246c3858b37141e 0x208c5f588210a66) (w 0x18a209fc827027e 0x157259bc26d04e2 0x5222bcc5790366 0xb1a5f5c7df01f2)) (q (w 0x2e40a54bfb8b8e 0x300e1dd841a97ff 0x362602c3f1155d 0x2c4c2ef40d988c2) (w 0x1f7c2f58be511be 0x33406a8b650f4a 0x23e458583ad0156 0x4945de4b13871a))) (q (q (w 0x15b25f2c5830a76 0x2c442ff4c078ae2 0x115c49a85de9623 0x118406984a0926b) (w 0x19e623186789813 0x2352466c3d11199 0x283c25f87a508c2 0x4fe09f8b5f0952)) (q (w 0x2f8a5afc3d1082d 0x12822e9c8f90ba6 0xf445a64c0b88c2 0x239c38a4b4d86c6) (w 0x30361ed864291cf 0x20441758b110591 0x2ac46f87df01aa 0x1312588c38d1616)))) (q (q (q (w 0x237a262c36306d2 0xe1c4d44c0f8172 0x304e14d83209823 0x2c9260ac6c30ead) (w 0x2c9607c8b410212 0x139260bc7110a59 0x29e260cc4a7082a 0x205c09f8c1b89da)) (q (w 0x11642734c1d80f2 0x30861028590983f 0x22ba5d8c4631761 0x2d0c4094c238876) (w 0x11f42c98b110c2a 0xeb449488e508ea 0x1a7433084ed103e 0x107c38688e90e2a))) (q (q (w 0xa545924b11871a 0x195c4b988131022 0xc8c1a749738292 0x178c30a88af1687) (w 0x2f8c29885930b96 0x110423a836f0766 0x1f7c02f80d11616 0x23ec01e87a512e6)) (q (w 0x190c5f8841d07a2 0x209c09f84ed103e 0x164e03c8817071a 0x207c58888fb0f49) (w 0x22be1c6841f07a2 0x4f4265818712f9 0x22bc5fa80651426 0x1d242c98bf1075a))))) (q (q (q (q (w 0x1c5438586b70cc2 0x4fc27987c3104a 0x206c03c88171032 0x1e9448989728b27) (w 0xf4401e87df11f6 0x190c5f8841d00be 0x14b456984210f0a 0xe34412881f0b26)) (q (w 0x206c03c88171032 0x150455185648b27 0x205c1c6881f0b26 0x2c2a2c9c81900f2) (w 0x164c457c097011e 0x164e03c88171032 0x2d0404f818d0269 0x1f7c4b981490f4a))) (q (q (w 0x1dd24b9c03d00be 0xb7447d87a505d6 0x17fc2418afb035a 0x2db42b985e30abe) (w 0xe1c1b784550146 0x106c20e83d106e2 0x1f0c276881f12e6 0x1e440b813f09e6)) (q (w 0x24444e0875d1042 0x14b4210898d1556 0x246c3858ad30f0a 0x17245fc40a3904a) (w 0xeec01384db061e 0xf4005841b0c4e 0x204c3ef814911be 0x28c089810d01f2)))) (q (q (q (w 0x10c43628bfd1046 0x1c04350852d0842 0x24443b9870b1382 0x205440e88251236) (w 0x1f0c27784f10ff2 0x205c40c813f09e6 0x206c413859300f2 0x120e2548bf08147)) (q (w 0x1cf428f84bb135d 0x120c41088251236 0x13bc40a881d0b06 0x1e440b813f1036) (w 0x1dd65e488e48b27 0x25f6254881f071a 0x284e41085331689 0xe0400a85730ab9))) (q (q (w 0x284c1cc89c30d72 0x13c440a881d104a 0x14cc03c813f09de 0x25f4410898d1556) (w 0x28c2c988230a82 0x209c03c88171032 0x1d042b240a39036 0x1d06567852c8b27)) (q (w 0xf402f8beb12e5 0x270c35c838292e7 0xdc44b9841c92fb 0x2b4c24784210f0a) (w 0x1c2c4e086f50a5a 0x205c412891b1222 0x13cc3e184ed00f2 0x209c0518449027e))))))) (q (q (q (q (q (q (w 0x10c44be49739036 0x244438586f50a5a 0x205440e88251236 0x283c4b9497d80f2) (w 0x2e32051c0a3090a 0x1e440b813f09da 0x3e45aa81ca92e7 0x284e22f84e71616)) (q (w 0x233c38584830a59 0x1b3c0f484211426 0x25cc2a08be30ade 0x28c09f84ed071a) (w 0x28a367c079102e 0xca41864973983a 0xf44cb4a13840a 0x204c509805a932f))) (q (q (w 0x1f7c08f8149016e 0xdc431e84930236 0x10c420e86c50e06 0x2b4c4cb842107ce) (w 0x270437a86a10a5a 0x246c48887730e16 0x111427380f9104a 0x13b440a881d0882)) (q (w 0x205c05184cd027e 0x208c367881900f2 0x1c8231ec82712e6 0xdc44be85650bca) (w 0x1bd4296848f07ce 0x246c488870b0eba 0x20642aa813f0c7a 0x209c4b985410d9e)))) (q (q (q (w 0x241a31ec6cf141e 0x205c53c882317fa 0x28c09f84ed00f2 0x205a367c8270c7a) (w 0x2d72390c0791836 0x208c2998b4506e2 0x28c4138a0f0e42 0x4fc367863d1042)) (q (w 0x18f617786288147 0x18541fc83f30c85 0x2d942ec892f16f6 0x207c1b1836911ca) (w 0x308c2de46cf871a 0x185422985a106de 0x19845068b9b1626 0x14b438a870f0d6e))) (q (q (w 0x207c3678c0d0842 0x206c27987c309da 0x28c06c8825027e 0x2392367c079102e) (w 0xebc2e947219742 0x1c841b18c0d075a 0xe3440f86cf0bd6 0x1e440b80a301b2)) (q (w 0x17fc2db835081b3 0x260c47486af0a5a 0x174e488898d1236 0x36641280d9149a) (w 0x2ca459c827d1649 0x1c7406687df1022 0x12943d280ab0196 0xe3406c84a9097e))))) (q (q (q (q (w 0x36640d8079102e 0x14dc15485b10b15 0x270c361866b0eae 0x23a4397852d0862) (w 0x26343b984cf1306 0x2f94411897d1222 0x155406c8819141e 0x1e440b8815103a)) (q (w 0x13bc27880a30b82 0x366412813f1036 0x1b0c3ab891d0551 0x1b3e479852d0862) (w 0xd3438ec2ad0bf5 0x9b4138862905de 0x246c47486af12ce 0x147c25d86c5131a))) (q (q (w 0x1b3c2b984ef09e2 0x209406c88210ae6 0x207440d84f109de 0x170409f87f9102a) (w 0x14f44a140d98146 0x117427388f5115e 0x364051813f09da 0x265a367c079102e)) (q (w 0x107423184e71226 0x207c461836f0712 0x364051813f09da 0x24d4390c079102e) (w 0x364051813f09da 0x204e21089068ff3 0x204c39047f98ff2 0x283c05187f90bd6)))) (q (q (q (w 0x1c442df46cf8d9e 0x2e3a388c43515a6 0x13b460e853d08c6 0x1b3c06c80a3027e) (w 0x36622484908147 0x1e12367c10d02b1 0x11242474721830a 0x5cc58287de8f0b)) (q (w 0x4fc27987c31692 0x1c8403c88170146 0x2d4a03cc81b0146 0x1e40be87c3175e) (w 0x1c8409f84ed0146 0xa6c18d40798146 0x4fe067815a8147 0x239420b83d10a81))) (q (q (w 0xe1c24e472186c6 0x18c418647df88ba 0x10d450a8ad28ff3 0x205e064815e9027) (w 0x163240ec05f02bd 0x40c26b481f83ee 0x1f8406187a69043 0x1242411c1730306)) (q (w 0x20c41de83c315d2 0xdcc1bd83bb09d6 0x2774376840d0816 0x20cc3fd852d0e16) (w 0x2476214883a9227 0x20bc3d384b11226 0x293c04980d10186 0xf40aa805f105a)))))) (q (q (q (q (q (w 0x20a2489c8230156 0xcf43e2492f863a 0xbd41a6493589e6 0x11c4153809c92e7) (w 0x49c0ec822501ba 0x19541a6834f0252 0x27619487150d6e 0x26f206ec91d1059)) (q (w 0x1be426b8441170a 0x11c433642a78952 0x49c0ec822507d6 0xd341a781278252) (w 0x40c15386af0c9e 0xe7441987fb1056 0x1f844118a308253 0x58c0be81730f8a))) (q (q (w 0xa9e08689c6844b 0x7dc12343eb830e 0x1956134883a88e3 0x10d4336c91b12cd) (w 0x89428686551076 0x247619488da9047 0x185c35b817d069d 0x20ea4bec3290a32)) (q (w 0x1f14414897d04ce 0x24ba4bec10d0232 0x91c191832903ee 0x1c5435b89b3069e) (w 0x1e9c3e284b10a5a 0x10a40ad818b0312 0x99c28c82251226 0x17c416897d1076)))) (q (q (q (w 0x208e4118787007a 0xbcc1148023147d 0xd3c039837b05de 0x1904206840b06a2) (w 0x259c38a89dd0d6e 0x9cc112852d1026 0x1fec415883b086a 0xf44de85191066)) (q (w 0x1743c38981090a 0x1f12011c8231022 0x58c0bd815b021a 0x129c20a84ea9047) (w 0xa940ce491388be 0x16f4312822905e6 0xbc00a834f06a2 0x103420586b7141a))) (q (q (w 0x1c5438782470492 0x259c29688fd13ba 0x20ac4168a4f0852 0xbe13388330ff6) (w 0xa940108009147d 0xd44039807505e6 0x1adc3208221069e 0x23f438a82470492)) (q (w 0x99c4b3881315a6 0xe9c4dd4009886a 0x117c60c84a1094e 0x2428588310236) (w 0x894017805f0f0e 0x1fec41588351076 0x20bc068803d1066 0x290441c40098046))))) (q (q (q (q (w 0xa940eb81b9162e 0xd3c1a882470492 0x246c30b86af1366 0xe1c41b853f06de) (w 0x1e1c034865517e2 0xf4419882b106a 0x58c22a84a5047a 0x118422f88310a16)) (q (w 0x12a4250809702b6 0x24011882f01a2 0x62c25f87a68043 0x128404b815b0042) (w 0x20bc06880090952 0x32c3d340098046 0x13cc1b889e28043 0x25c3e28831094e))) (q (q (w 0x143c01e810d0236 0x34441189810856 0x1743c38023105e 0x2782017c0091022) (w 0x128425384a906e2 0x84c19046418a1e 0x40c41c88291027 0x1be420584d70782)) (q (w 0x13cc295870b13ba 0x143c479492f8a1e 0x14b2479c0091302 0xfac3d388f3097e) (w 0x117c418892f0f8a 0xbc32084410132 0xf4287842b1046 0x34402e87871302)))) (q (q (q (w 0x8c41780091022 0x26f425f80208013 0xc340fb82568043 0x1adc4b940239022) (w 0xca40c587a702c6 0x57c0c487c51052 0xbe3c38009011e 0xbc38a84bf0a51)) (q (w 0x20c428584f30232 0x62c3d381630236 0x23c0af81890f8a 0x20c2017c7870012) (w 0x8a411c50b0236 0x1c5412e86550c62 0x8e194852916fa 0x8c094809d0a55))) (q (q (w 0x20c441484f30652 0x46c08c87c50326 0x2441987fb021a 0x208c017806d01f2) (w 0x27621a883a8047 0x8e004802312b5 0x8c086817b0f89 0x3444174023805e)) (q (w 0x18cc418402f8a1a 0x14a43e284ed09e6 0x1bb43c3870b0312 0x20ec53e8493086a) (w 0x1e9c417850d0962 0x2ac061809301a2 0x8c0ae816302c2 0x4a6004841d06e2)))))))) (q (q (q (q (q (q (q (w 0x24011802f02c1 0x11241ea8830805f 0x177c2b2883d0a82 0x15c42f18837083e) (w 0x17fc2fe890306e2 0x23a417a8a7d0922 0x1c343d3882f0dda 0x24c04880d10e16)) (q (w 0x8441d852d0186 0x58405581290842 0x24011815d02c6 0x10a44834129805e) (w 0x5740b1883b0cab 0x84094882d005e 0x86004802302c2 0x8e25f82f50e0d))) (q (q (w 0x1882017c1050c4d 0xd32094c25f04c2 0x672383c32505da 0x238a411c25f04c2) (w 0xacc19048f387a2 0x20d40d54903863a 0x25ce1798628925f 0x176a4bec1170639)) (q (w 0xc724c0c47d08ea 0x14ec4c049978426 0x46c06181609303 0x278e0148a7693c3) (w 0x96a507c5c115cd 0x159a48cc2591232 0x18c20e4a13838a 0x29361f783da942b)))) (q (q (q (w 0x2626294898909a9 0x1bbe26d86ef091d 0x167c2cd83f307ad 0x131c1b284c8949f) (w 0x132660a82a8898f 0x29f619e81130269 0x23ba551c06104b1 0x157a477c2670ae6)) (q (w 0x15cc485c5ff1216 0x22409d4acf85ea 0x71412a4ae7826e 0x4d411c803895f7) (w 0x104c1dc40398266 0x13fc27583d9082a 0x52211cc4e71376 0xdba1dcc0ff0a2e))) (q (q (w 0x2c164c784138712 0x6b40db891914fd 0x129c1b8841514b6 0x138453489f9011e) (w 0x29ac54185331272 0x29bc175828505fe 0x24e453483cf11f6 0x1f8a52dc9ff13f2)) (q (w 0x138426f8a5b1502 0x1fda52dc5111272 0x155429e8a5b1286 0x144449c84e114d6) (w 0x138445787f089c3 0x13862888a6913f2 0x29d24a1c17b0f7d 0x13aa52dc93913fe))))) (q (q (q (q (w 0x296c1c384a7011e 0x117c49c8a6913f2 0x139a52dc9f91272 0x6b41244a839376) (w 0x1abc3f888fd0ada 0x2c46133835111de 0x2c42589c0d313f1 0xf40308a7f0306)) (q (w 0x2c4c53882eb1252 0x12a426183b314de 0x1fd44ff849d094e 0x27e4534838706ca) (w 0x2c465898a7094ff 0x24e44fc845f14fd 0x129c2708b1094ff 0x299a588c9f9093a))) (q (q (w 0x156c465875d1176 0x14f45d189fd0ae6 0x114425084a90aaa 0x1fc24fec93913f2) (w 0x138453889fd071a 0xdc404780950942 0x26ec22884e71622 0x27e44ff8a7f06de)) (q (w 0x24e452d83cf14d6 0x12724fec7f514d2 0x296e47a8ad91172 0x27e2332c6650da5) (w 0x2d9a535c93908be 0x27e427184e709c2 0xdc44b744e19272 0x33416c84a7035a)))) (q (q (q (w 0xbd41738a6f14e2 0x1d1c35b88c905ba 0x15cc0c282730b7e 0x1e044fc87f5086a) (w 0x2f023a3ca6b13fa 0xecc5f185410122 0x2c4c53884e11376 0x27fc58588f914b6)) (q (w 0x29a43a387f1071a 0x27e422f893913f2 0x6b438f44e19272 0x1d1e2b2856f0ae2) (w 0x1382464c0910bbd 0x2e7c54044e18a22 0x11ee23d84e69273 0x9224b7c9b3048d))) (q (q (w 0x11ec1b746898d12 0x12841d38a8288f7 0x34455a49f9894e 0x27fe525834e93fb) (w 0x96c12e81f70652 0x2a0a525c16304b2 0x18142734a5b88a2 0x1382535c5df14d3)) (q (w 0xb9456e4a6f81a2 0x29fe048831a94e3 0x11dc5ec4ab582c2 0x11de1d284eb09d2) (w 0x73c56ec19f0431 0x1072588c91912c2 0x24dc20e4a4d949a 0x2c4e4fe84e0926f)))))) (q (q (q (q (q (w 0x1384592c0d113b5 0xe425a0ca5f14a2 0x2d1625384a1074e 0x11742f04b4988be) (w 0x2d5610f8a3e96a7 0x14342878b1310c9 0x117c4fc4b1394a2 0x1384589815102a6)) (q (w 0x1434287886510d6 0x1382589cb4114a2 0x11ea5aeca510236 0x72416c447b95c2) (w 0x2db6067816096cf 0x13845898b7b80c6 0x12fc1c4874696fb 0xf5418d85411622))) (q (q (w 0x2a0c27584e70c1a 0x2df441780ab0d4e 0x1ebc049809110f2 0x2c4c03181610186) (w 0x24c535850d09c2 0x2c4c03181610122 0x2c4c03189fd09c2 0x1a9e270811b09c2)) (q (w 0x1ec43a3cacf1115 0x2544b082d501d2 0x129c1b888af152e 0x6b404b84a10952) (w 0x464422815f1496 0x143443a810d0f9e 0x58407c850b0d4e 0x29ae2708b1300c6)))) (q (q (q (w 0x64c1b481a5179d 0x3a400f84cb05fa 0x294a00fc2d50386 0x223444582eb146a) (w 0x165c47d85e10f62 0x7c4188b1107a2 0x292c53581f7049a 0x46442280f902be)) (q (w 0x1f3c4578a97012a 0x129c1c38411021a 0x221404b84a10952 0x1384589806302c2) (w 0x143428586a710ea 0x25a41b88746803f 0x1284254801f157e 0x2c4c0318161012e))) (q (q (w 0x1ec4286887509c2 0x16e2126c6a70a16 0x283444587478ae6 0x294c2cc86a30b42) (w 0x211407c888d0a7e 0x160c58684210232 0x46403188311622 0x25455f838d1566)) (q (w 0x3a412646a3812e 0x6b40fb86a305aa 0x1f3c2508a4b14d6 0x57c0868095012e) (w 0x58408c884501f2 0x2afc4b4887500c6 0x1a9c28684e1003e 0x223200fcb130a16))))) (q (q (q (q (w 0x34400f424d8bc2 0x143428586a710ea 0x22bc0ad401f89c2 0x180452884e101a2) (w 0x15bc0f481ca8d47 0x2c0429c41cb8aca 0x8040ff800b050a 0x92416482c50ac2)) (q (w 0x23f44cf88cb048a 0x1a9e0db83510d5e 0x32c5c2809702b1 0x60c3c887b100be) (w 0x3440af4969830a 0x126440e49919322 0x26440c289690f22 0x26440c187b092d3))) (q (q (w 0x25c25349918196 0xb9c4b4899102b6 0x2a5c3008a5109c2 0x35456249698d46) (w 0x1a8c300801f09c2 0x1a8c4b488308d47 0x5e41a746a38a16 0x5fc35349698652)) (q (w 0x56a353c2e504ca 0x2fa42cc499181a2 0x3443d74a358b3e 0x13840aa813e9497) (w 0x7dc1008a3a94a7 0x21f435788fd048e 0x13ac13283d506a2 0x34404986cd0f1e)))) (q (q (q (w 0xf4286818305ca 0x1a8c0aa809100be 0x13845a08a530042 0x5540618a4a82ab) (w 0x1f320aac4e10a1a 0x8041da83290a06 0x13ac27383d510fa 0x276c35146cd84ca)) (q (w 0x106a0aac15509c2 0xdba23bc41f08ee 0x46c0ae49db8716 0x55635184e102aa) (w 0x186a351c38d0395 0x174230dc2010a66 0x6dc30d4a3b8882 0x6e40d88a3e8c37))) (q (q (w 0x22341738a389497 0x55407c8163161a 0x14f41264a398a16 0x20c451c85830c36) (w 0xdc4285881b0f9e 0x25c54b8ac1094e 0x22bc54a810d012a 0x53c07c801f0236)) (q (w 0x1e220a7c15509c2 0x16842ce424d84d2 0x206e0fb8aba8c37 0xe0251cc6770c41) (w 0x173a529c3531802 0x26cc1224a6b8e96 0x2ace2858790952b 0xb1255dc50b0f61))))))) (q (q (q (q (q (w 0x29bc0b04abf850a 0x22420a7c14f09c2 0x29be2a6854f17c6 0x20c23a2c2670e89) (w 0x7c5b84ac58a16 0x2ab449b8b0a959f 0x125c4944937871a 0x142c4454aad88ea)) (q (w 0x19fe33f82449603 0x28fa588c50b1119 0x15b2589c3590a8a 0x143c4354b41871a) (w 0xecc1d484a496e3 0x13845ae816096fb 0x53e27080d1029e 0x1d2c2c88a1b0ba1))) (q (q (w 0x14cc52a86810e5e 0x29562548b889437 0x55427081531691 0x286a5aeca51029e) (w 0xbd44774a1b8402 0x12841c5847a9713 0xe2c252447b894e 0x2e3e22f847a971b)) (q (w 0x5445288b7116ba 0x554270814f02a6 0x7dc19183b494a3 0xfdc2ce861516bb) (w 0x1c841e885ab0ee2 0x117c1b781a1159e 0x11d429d8b7d0b02 0x29bc252856f0ada)))) (q (q (q (w 0x58c2aa838d1616 0x17c54f8153007a 0x5540a78a51003e 0x2b644ce472189c2) (w 0x294402f836f087e 0x54c25284a708ea 0x10fe0aa84e1029e 0x294458b84610a7d)) (q (w 0x2c045c48a9696e3 0x130c56c8abb159e 0x12a45b8843f12da 0x54c0b184a7094a) (w 0x13840aa814f14a2 0x2aec2548b88887f 0x58c22a8a070942 0x2b3c270815502a6))) (q (q (w 0x25bc3934abb829e 0x14c42ce855b03ee 0x2aec1b78b170b56 0x2b3c5808a970ae6) (w 0x17c54f803d133a 0x10541c38371003e 0x29442708721087e 0x54c0a88913029e)) (q (w 0x13840a78a5102aa 0x1c862308540887f 0x23961c68b0b11ca 0xf40b182e71451) (w 0x17c5598acf02aa 0x25be270814f14a2 0xb7425084a911dd 0x2456082d90132))))) (q (q (q (q (w 0x2c044728a9712de 0x7c489899d159e 0x5540a9815102c6 0x10fc270814f14a2) (w 0xe1c48989a88013 0x10fc004836312da 0x13840a7815302a2 0x286a004ca5102aa)) (q (w 0x9a4580443f850a 0x25b460848e5959e 0x2394559496d86c6 0x2944270814f00be) (w 0xc845ae831a92df 0x17441428a93133b 0x7c15e81cb0a62 0x11041c6815102c6))) (q (q (w 0x2c2c2308b110132 0x554270815314a2 0x25bc12486810e96 0xf45678009035a) (w 0xb7450c496f829e 0x2644b78ac505aa 0x6b401e81631616 0x2b3c0aa81530012)) (q (w 0x53c528805f1566 0x28d454c496f89c2 0x2a5c0d685610a66 0xa64588853f052a) (w 0x264253841506e2 0x7c4b781d11582 0x55427081530012 0x9220e8c14f14a2)))) (q (w 0x74439389b311ca 0x17c01e8acf1566 0x53c5288009035a 0x54c528891309c2) (w 0x554270814f02a2 0x2400f89988013 0x7461508924829f 0x239608d809302c1)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741068806),(4,1761375),(14,119308287082633),(15,1433695),(16,12215115830),(17,423388946534498329),(23,123615100291544634567647238),(28,66498447071048940483936400),(60,11677712430),(61,118761685926067),(62,53199119357155448965939336),(78,100060994387985),(81,133603280773274),(108,103367400751576146292432918),(110,113261912137782),(125,67962582286409492337299852447543697422),(146,134706483552362),(147,212523165492200682788326650029407069528578917757329434),(148,14315123789751940145186),(149,423388948615282714),(159,100616052662426),(167,778286),(170,1310815),(206,14905419600110310195234),(222,10846928735012546469894),(223,10847144907794660253702),(224,10847144912192706764806),(229,1040455772025569454),(230,126456253759655),(232,16617053857906804222989030279853965346),(259,10994520702001000833034),(260,2150183021712667094620374800023562),(261,10994736881380184383498),(274,12214255649),(277,18112759891526742782501742838389424141),(284,4746658320349571660482336305307784),(294,6862837375892594237487),(305,1657386792527454249),(314,2271877479334687806636249575604240),(323,34458075451054643992690728),(324,1378164162030895155),(326,101167352160406),(339,87971601817753),(340,13873626945170107465812),(346,134706416484531),(432,972895730301067417),(435,15369707734),(448,12027664488512367419398),(449,6937391252185562137352696987500616),(450,12027736550504451858438),(474,2213825487468602064910),(476,10551947455322220896270),(484,12175256455500821782538),(485,2150183031385254387290908018622474),(486,12175328519691929477130),(501,10671595673),(521,8523422699330979070151),(543,4442229023492381101024680482299918),(549,1522266157846528083),(550,1522279351986061395),(551,1522279352254496851),(568,1360181098931675150),(571,8412701699742960402574),(573,69823878784448976383066262),(577,127008023109721),(610,14564376781),(611,14564376728),(612,7626468292737746201264895734382658),(624,1294431),(640,1026942225773822109),(642,125359158263965),(666,194620672491619),(667,194621209362531),(668,194621209395299),(670,15705358563),(671,16242229475),(672,16242262243),(700,1612345298024587305),(703,13282160193960348811304),(704,15638003880),(713,1040456873416532166),(723,269902968788159846498022473772),(724,1639371844329504812),(727,130307833036972),(745,508958440845410336),(746,932341891634348191),(756,1675403390463148084),(759,134706416484532),(768,14631485535),(772,129207784661199),(776,1103503417291456666),(777,1058470172078719165),(779,3539038),(780,1751936541212622854),(781,129206173646957),(782,1769950939722104838),(783,1787965338231586822),(784,14315123789751604543522),(785,282280554242613596177798856738),(786,1823994135250550790),(787,1842008533760032774),(788,15089887040847405711394),(789,3449143),(790,4169432579003828797472),(791,51683221176352),(792,3547451),(793,120960977617055),(794,3186959),(797,3318031),(798,15089887043596184780834),(799,3514641),(800,64987511112381206024683534),(801,1040449725382910154),(802,3186967),(805,3449113),(806,3514649),(808,3416349),(809,3514653),(810,508958440845598752),(811,86441664500191847218667534),(815,87421510402081),(816,3547423),(817,14499591230488700059682),(818,12212194965348715659298),(819,14794739135668052885538),(820,14499591248083033849922),(821,3187043),(822,508958440308473888),(823,3186983),(826,3350823),(827,3186987),(828,133605361270971),(829,3724368744495445259213762556098501381221564482),(831,1445681871819456550),(834,2482270),(836,34155991687194967395319822),(837,56825896802486888877424785),(838,968374535870169230),(839,963869287847886934),(840,1382641371768242182),(841,2892087),(843,1292584776276508704),(845,1292563883072208918),(846,3547447),(847,3383611),(848,3416379),(849,8523413693780991590574),(851,2089261520731074994070952180129809),(854,16443400371),(859,3547457),(860,3187015),(861,247613398103517356855681695750),(862,14647165200672710262850),(863,3318087),(864,3318099),(865,14942313105852063088706),(866,15052993570294320398402),(867,3318109),(869,1441214006924009504),(870,298122914531447910983448430293942414745614),(871,720663362091008142),(872,12617996332616565317657),(875,86441664446133808216096785),(877,1616854393935183942),(878,3481935),(879,3514703),(883,1094495670428696791),(884,10551929453568162258970),(886,3383639),(887,232760233695066539720165605402),(888,3449175),(889,6774859662702258768415708425093199),(890,3514711),(892,3383643),(893,2842911),(896,3514715),(897,247616118703174372530829410332),(898,391851652568793113),(899,1441184319908610073),(900,396364600662482975),(904,34155991750267352478122001),(905,963872580207853600),(907,7859258829188887683222),(910,1693410638590050357),(911,3837319114888812216342),(912,128658095923411),(913,8707921672962785788108),(914,2941275),(916,2271889873848535090615370251567138),(918,3383659),(919,3416427),(920,3481963),(925,1441184320109936669),(928,4280113051144815247392),(929,423371354281492506),(930,11806425144171730042905),(931,1657386792527913040),(932,3383667),(933,3416435),(934,3449203),(941,2129908054257763068531062230843426),(943,1288079525166702606),(944,126457998663854),(948,128655545450667),(949,1053945129088696474),(950,128657021952174),(951,207261968826400),(952,134706416525492),(953,3407966),(954,8523422707028164534470),(955,3473502),(956,34760417766588171598618703),(957,2629726),(962,103367400751576146292432966),(1007,8966104026902922125513),(1020,1950091627960025114),(1033,1058448728716075162),(1035,824246703410585742),(1037,102814672379947),(1038,932333094467453073),(1039,1630397080600928354),(1040,104575551798932480008347677),(1041,14905419600110645796898),(1109,1094495120471548102),(1110,1639370194860736556),(1111,127008023109787),(1112,1504246261309063238),(1113,1504264403250921542),(1114,196819561537603),(1115,196819561537571),(1116,125359158403281),(1117,100617260548153),(1118,113813010628689),(1119,113813011112078),(1120,522479686094930008),(1121,120960977592525),(1122,1585381974108471328),(1123,11142049619144025038865),(1124,134156727763095),(1125,3383655),(1126,1058459725644046478),(1127,3383583),(1128,2629919),(1129,11843233051280771596310),(1130,118761685926041),(1131,102816283074587),(1132,126454038577241),(1133,51681073430560),(1134,10201464921),(1135,10551947470165694996502),(1136,103366643826839),(1137,932357836364963985),(1138,120410684514446),(1139,194067560792096),(1140,3449209),(1141,2941215),(1142,157783677075488),(1143,4169428079802247929888),(1144,3088753),(1145,1058459725644292241),(1146,1058466873409683663),(1147,1094503917638443206),(1148,1040450275608510671),(1149,1026940026482163865),(1150,3383599),(1151,133605831139506),(1152,3088737),(1153,102816485294234),(1154,193519952723999),(1155,51682952740896),(1156,1693417239149863000),(1157,3837386686476415598630),(1158,2892063),(1159,1026937277300465809),(1160,3506270),(1162,423355959239426062),(1163,17594266599438),(1164,1053944579131490446),(1165,3383390),(1166,423370803787333661),(1167,2482463),(1168,126453501706321),(1169,12617998506),(1170,2028448957264014187371642338213922),(1171,63777983365176),(1172,8412692695292820635790),(1173,3481959),(1174,1914086473058533414),(1175,819754099772031030),(1176,133603012305049),(1177,1094495670428688586),(1178,6973711533054328791094),(1179,8523422700980246069390),(1180,986403779665871002),(1181,1508768004556062768),(1182,508963389050585136),(1183,11142315338119512449038),(1184,8966158066798841749654),(1185,711654505246343185),(1186,1035945575932575886),(1187,1058448728514674830),(1188,269902968788123804504984715298),(1189,11142297321521979711530),(1190,1094477526137757846),(1191,747772005199160331514836926478),(1192,1094478076094898346),(1193,119857237327965),(1194,85769423659067),(1195,133603280773279),(1196,114363101986887),(1197,10738720910),(1198,96722109052197495193927712),(1199,35062317153074704929972249),(1200,1035927981598785678),(1201,8486434619096563007647),(1202,13577312593941759467568),(1203,15200626075176979005472),(1204,1441184319573041169),(1205,170427993702438),(1206,8634058129426230091926),(1208,232756606401022273084432007182),(1209,15089887043596721684514),(1210,2629947),(1211,1044962122311065775),(1212,28411970586423007132172302),(1213,102816283861146),(1214,986391685037899933),(1215,932341340871843994),(1216,1094503917571219669),(1217,3514721),(1218,2892097),(1219,2744623),(1220,28413151371729298268962848),(1221,86322065391674),(1222,3440734),(1223,120410416455834),(1224,118208238706842),(1225,3481903),(1226,1445681871819423758),(1227,1058449279075868826),(1229,117661569892447),(1230,56523849801454888566390798),(1231,3383607),(1232,522465939313590304),(1233,2629943),(1234,2810143),(1235,232759326963731764560974307354),(1237,2547999),(1238,8486326530506415726742),(1239,61146779980865764650456421484267634754),(1240,423364756406321166),(1241,3547439),(1242,2810191),(1243,117659958689849),(1244,1040432131183337622),(1245,125359158419656),(1246,117659958714422),(1247,2892119),(1248,3514655),(1249,14315123807345938333762),(1250,103366643802285),(1251,87971601793177),(1252,102815075917977),(1253,133606032556210),(1254,16309330098),(1255,3468402265405652336672),(1256,986391133402873998),(1257,117660227199034),(1258,120411020517526),(1259,932341340804694166),(1260,1094504467595583658),(1261,8523422700980582056135),(1262,3383631),(1263,2892111),(1264,120407194804366),(1265,32039412254177977467789318),(1266,3416411),(1267,1094503917571162290),(1268,968388282987126926),(1269,1044962121573015718),(1270,1040432130981970062),(1271,8929260079443331440723),(1272,1035930179346415677),(1273,1089973374874959933),(1274,1612350795918393382),(1275,28411823012470417455759374),(1276,8412701704141543784598),(1277,8633787858466026315806),(1278,120410952949902),(1279,2213875027614258954266),(1280,66196252509633430609363084),(1281,16309330130),(1282,232747236229651964539936358414),(1283,14430150809),(1284,102816686727318),(1285,102816686727321),(1286,3481969),(1287,124807925784691),(1288,129206173802669),(1289,1044962122311000233),(1290,936862535235526815),(1291,1441182670238515217),(1292,2066247026330824744974),(1294,716158662750707862),(1295,968361341596418201),(1296,1053962723422486682),(1297,70730241067212231190724751),(1298,103366643867802),(1299,8486484158686758821927),(1301,3039543),(1302,103366643761203),(1303,103366642786347),(1304,87971601817750),(1305,226506375364664),(1306,1058470170803519662),(1307,102816753819802),(1308,11031603344631304355874),(1309,1666447868322136114),(1310,16616688732438838669006218255830958086),(1311,247607957051759260403119505414),(1312,264949393987766175309473579014),(1313,1693416687716180024),(1314,6862832853051513225232),(1315,11142315338119445266446),(1316,828762946816860199),(1317,2089335797133173826439968243073034),(1318,8634058125027915120782),(1319,1058470171877425322),(1321,247614002861602096447494873094),(1322,118207567044679),(1323,87421510336535),(1324,13208332681418425950255),(1325,8412701704141745488026),(1326,1058466322848465038),(1327,14362984543),(1328,129206979223647),(1329,175925551824928),(1330,1657386792259018769),(1331,1693415589211209784),(1332,134704872964250),(1333,1878064824006098994),(1334,1058448728581857422),(1335,125908511481958),(1336,2029367054479845957654),(1337,13651108582383788974135),(1338,1026941125658230984),(1339,32039412254177977467748358),(1340,129207382008015),(1341,116009215451290),(1342,990894733097410708),(1343,103366643630231),(1344,120960977617083),(1345,1026941125658214554),(1346,103915594293390),(1347,96218677321870),(1348,11585073225236054728730),(1349,13355929156954310008879),(1350,788222854663643278),(1351,1950091627960090666),(1352,986391134678106271),(1354,1950085030084952102),(1357,282280555275775397087943393346),(1358,1058466323049865370),(1359,11678122033),(1360,9664077871),(1361,932341891634348177),(1362,14765744330),(1363,972895730905194646),(1364,1094495120404332698),(1365,3449191),(1366,8412692696942356586638),(1367,1026942225639637192),(1368,8412710711340798976150),(1370,846779544954421390),(1371,100616455241779),(1372,1693417237404647449),(1374,1914089222441615402),(1375,11437499272096421175334),(1376,1035928531555958934),(1377,1035928531287367830),(1379,1035928531287408799),(1380,134156726853683),(1381,1094477526070509718),(1382,1094477526070542490),(1384,247615514018881117783834509318),(1385,12987016786332369551377),(1386,1094495120471548054),(1387,129207314784410),(1388,1058466322915647686),(1389,118211594494102),(1390,128655344099497),(1391,28413151358187709638328342),(1392,120410617782426),(1393,10551929440923711389721),(1394,1094498968359362743),(1395,990895282853224588),(1396,2028466291749516060052333485178886),(1397,51683221241888),(1398,3246987288378746650656),(1399,3948026620722459328591),(1400,2028456387322359838346025126608906),(1401,8523422704279586791623),(1402,3246987262537337356310),(1403,986391685037965471),(1404,7505387856700126030729720984199195),(1405,1040428282691272873),(1406,3394610785512663023642),(1407,856686849419560108616812060701),(1409,86441664356061815668711446),(1410,69823878784447326914666650),(1411,123616539322239865447612450),(1412,68916704768358342830153928),(1413,1040449725517127830),(1414,1094490172064940138),(1415,51680804995104),(1417,29922832695026113985986566),(1418,129207784661197),(1419,129207784562893),(1420,936862535235395729),(1421,716156463458951310),(1422,932332544308986001),(1423,1099011914909311159),(1424,100615380738099),(1425,120960976576539),(1426,120410952958111),(1427,102815746965565),(1428,423355959239458838),(1429,1292563883072307222),(1430,1657386792527921231),(1431,423370803921633306),(1432,133605831123154),(1433,133605830860978),(1434,12986931214640310984736),(1435,15089945614031377539106),(1436,423369154989801494),(1437,423386197420032025),(1438,3468397745861227175958),(1439,238048294404128),(1440,1044962121573064870),(1441,175934544412704),(1442,1035946125889749142),(1443,51681073496096),(1444,1035948325248549014),(1445,157783945576480),(1446,8671005660219488985293),(1447,1657386792527716400),(1448,1067482319605629128),(1449,1094498968963571890),(1450,2028404386888390116774549011906566),(1451,289712427268365160154757873716),(1452,1612350795918622790),(1453,1044962122311065769),(1455,1058460275534569670),(1456,11584965138294637936671),(1457,104575551798932479471476767),(1458,7933054830278254051511),(1459,1040432681274695830),(1460,133605830877365),(1461,11437373169657520209951),(1462,100615985512590),(1463,73752592536779443454320793),(1465,133605831098555),(1466,252563344724350999822212349958),(1467,118761684885527),(1468,901329760518984575619112189995),(1469,932345739924988058),(1470,128107534688406),(1471,6775131975356348764950071230414920),(1472,13466573562360965169186),(1473,508958441114107983),(1474,972895731106177177),(1475,1666456664415027250),(1477,175925887434777),(1478,1040450275608436886),(1479,8523422703179806228630),(1480,127008761258150),(1481,118761685827735),(1482,14497276102),(1483,4206317070399367184467),(1484,846851935645522180025751257095),(1486,1094504467595583690),(1487,121508585685146),(1489,133605831139541),(1490,12322848430735546228806),(1491,8296332500252484433236495423520791),(1492,14905419602859626168354),(1493,916177787583101432530488442964),(1494,130307833053387),(1496,133605428519069),(1497,120960977182803),(1498,1630361895557636173),(1499,8560329705972183711912),(1500,62871706699349633019265160),(1501,986391685037965469),(1502,16376553698),(1503,28413151322158912619364374),(1505,7748434238013682426006),(1506,101167351947414),(1507,133605831172274),(1508,127008090284233),(1509,120960977158219),(1510,1094477526137757862),(1512,2028384577127457100133599765872650),(1513,522480785271013458),(1514,127008761233513),(1515,102816619479190),(1517,1094478076094898330),(1518,986391685037899935),(1519,13097638680886774136866),(1520,932332544577454225),(1521,1044962122311327951),(1523,1058466323519676623),(1526,1697908742739918880),(1527,8412701696994047139994),(1528,127008090284239),(1529,118761685901513),(1531,1062970472500002995),(1533,93696068076206599713513494),(1535,86441664482175249685929998),(1537,114363101986891),(1538,1026942225639629000),(1539,127006881923177),(1540,133605160050871),(1541,133605160050838),(1543,86441553801713007995387935),(1545,133603213525146),(1547,1661879945452453920),(1548,544759813907237043329574289551),(1551,120960977641626),(1552,13355924648406880313355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4366808d0271 0x1f3403981110a06 0x1a1c19183290c7e 0x21f41008247076a) (w 0x13a2018c16307aa 0x16f2489c1110a06 0x804506887d0c36 0x25a41da86b303ee)) (q (w 0xc448987cd0652 0x5540b184e113a6 0x1434004860114be 0x244e21a814f04d2) (w 0x267c123881b058d 0x26dc1a886af11fa 0x5540b180cf105e 0x584055814f04d2))) (q (q (w 0x2430084e1023a 0x286240dc50d1226 0xb5416d82dd035a 0x244e0b184eb0132) (w 0x80416d82951085 0x25be1248247035a 0xd3c42183231449 0x25bc47e86af0062)) (q (w 0x58c48983d510fa 0xc60a9815104d2 0x8e427684a90a5d 0x15c43b5809909ce) (w 0x1cf403a8a65002e 0x1a1c47e863f1306 0x143421a826910f2 0x13ac20a856e802f)))) (q (q (q (w 0xc8460980990a82 0x6b40db81f710f6 0x143400b8249048e 0x2644ce401784d2) (w 0x58c00b8a6109d6 0x9a4018882f02a2 0x18040a784351036 0x138400f815514be)) (q (w 0x186a00bc0090a1a 0x283412385bd03ee 0x17443a8874f1366 0x11042318881050a) (w 0x298451a84eb0a62 0x274c0a78601003e 0x2c140e541538012 0x22042a0843f10f6))) (q (q (w 0x20bc43c845908c6 0x274c0a986cd10fa 0x544018882f002e 0x138413484351036) (w 0x297c0aa8163003e 0x14340a780090c02 0xc621085bc802f 0x29842ce841b0b42)) (q (w 0x7dc1008a0d10fa 0xca41a783b50d66 0x2452f815502c6 0x11da0a8c14f04ce) (w 0x21e40a9ca5f14c2 0x2430084e1023a 0x23f423883208473 0x1d1453886af04fa))))) (q (q (q (q (w 0x33c417443f84ce 0x4740b080ab087e 0x1ebc3e681511086 0x1e3c02f818b0312) (w 0x5540b184e1002e 0x53c004860114be 0x1da453f40178a1a 0xc820a8c11d02c2)) (q (w 0x4740b081510122 0xf42868239003e 0x2430084e1002e 0x138408d8600803f) (w 0x54c30041518012 0x15ac43d41538012 0x6b429885590ae2 0x283412285910b7e))) (q (q (w 0x1abc35988fd0e5a 0x61c17a87ae8473 0xd3c1a883290f9a 0x58c21084110472) (w 0x5440a9887d0402 0x274c43c8017007a 0x53c2868267003e 0x297c1dd84e102aa)) (q (w 0x116458242398012 0x1e3c27386a710f6 0x61c0c485030f5e 0x200c43c83290f9a) (w 0x2db4417837110aa 0x9fc2d28b128823 0x164400681af004a 0x91418683090b1e)))) (q (q (q (w 0x1abc47e869f0e5a 0x2db44178411069e 0x11dc1dd8239083a 0x200c3008a5f02c6) (w 0x5440a9887d0402 0x274c43c8017007a 0x53c2868267003e 0x5e00484e102aa)) (q (w 0xb6400fc09105a5 0x24c04c82d4829f 0x24286887e82a3 0x24c2ef4009802e) (w 0x54e0d68244802f 0x17320aac1ad156d 0xfcc2cf42398a66 0x15c48a44118b36))) (q (q (w 0x11c605c8490887f 0x21043f380fd0f95 0x1fd407e87d889c3 0x10a4205452f909e) (w 0x180654786168ad7 0x81e10386250cf9 0x6aa30dc11b138d 0x6aa353c7ef138a)) (q (w 0xcec4e246cd8fde 0x1d1610681aa8e5b 0x1d3e061811902c1 0x13aa3a8cbed0bf9) (w 0x2e441c747698132 0x244e29d856e9037 0xc6248ac53b0acd 0x79412a496f856e)))))) (q (q (q (q (q (w 0xcec491499983d6 0x26a604a82da933b 0x271e10785ad0b35 0x274e1068a850639) (w 0x21c24b7c2b112dd 0x1e7a50cc42b086a 0x12fc3d84a1b897e 0x294627987c69453)) (q (w 0x102252fc71b0a6d 0x4344c84a618782 0x29c62308b4494cb 0x27f24c8c1191321) (w 0x84c08e845f1446 0x288e034816093fb 0x14cc41b4a858122 0xf0c1de8ae8951f))) (q (q (w 0x293e1098a4e877b 0x2882549c11912f5 0xcec18c4a7b94f6 0x2a66214852a952f) (w 0x99c559c5730b75 0x2aee00d80ee956f 0x102624789b50811 0x18824bec33d12f9)) (q (w 0xf043f549b58d72 0x2b3e08b84e6958b 0x23da580c2010b19 0x22ca588c3b3074e) (w 0x14543bb8b5d8dba 0x2c545ce87eb0776 0x2e725b8c53b0b56 0x2eda5c4c3d10b56)))) (q (q (q (w 0x2e6e0cf820f0b02 0x2e241b7845b1661 0x116e29d87ef0712 0xdc42668b7107ad) (w 0x1faa598c45b0fce 0xe3c3fa8b3108f6 0x1b3410a81c51722 0x2cc622d853b0fde)) (q (w 0x83c5db83a91735 0x2540488b31033e 0x14ec04c82930532 0x118c3914b318536) (w 0x1784230838f06c6 0x116c29d85951662 0xf5e23183d69663 0x116c1eb86030bb5))) (q (q (w 0x14ec59884110b36 0x2d4429d8ba287af 0xe3c1eb8b9d0fde 0x12d44af4b3188b6) (w 0x24c04680f30f42 0x28d414d85e10882 0x7940e381c50fc2 0x2e7411985ed0d9a)) (q (w 0x2ef42f1853b0b3e 0xeac5c887e91336 0xf5c59883a70716 0x2ef21ebc45b0a76) (w 0x8cc366845b8bda 0x23dc29d856f03d2 0x14ec22d495f87ae 0x266e14c81ca88b7))))) (q (q (q (q (w 0x16041b181250e45 0x118c2ee895f0b06 0x1b34107899b0bc2 0x14ec2b781e908b6) (w 0x72a22dc3d711ee 0x16b4366495f847a 0x15bc0f482931337 0x116c2cd83d711ee)) (q (w 0x17b44cd4b318a76 0x116c2cd8b310bba 0xf5c47b856f03d2 0xf5420d43d78a76) (w 0x60c1728b0e88b7 0x14cc49687769337 0x2cc625f87ae925b 0x4fa5a8c4bf0f41))) (q (q (w 0x2cc24d4c0cf1352 0x25c2504b31895e 0x2e2625887bc96e3 0x1fda5d0c53d0bc1) (w 0x7a412c43d787ae 0xf6c45f41e983de 0x94419043db86c6 0x2f06148831a975f)) (q (w 0x2f3e0b981850f01 0x1f125ecc0571059 0x12c3134be58a06 0x145c5b14be98d8a) (w 0x11c628d847096c7 0x2bfa06cc51301b1 0x147436b4aff8a2a 0x195e28b86568daf)))) (q (q (q (w 0x24425f5c51b17fd 0x66c5894bed8a22 0x2a6e1ab8a9a9627 0x1de21e5c3550795) (w 0x65c10347798a2a 0x29ee08d8a7a840f 0x1bba5ccc5191731 0x65452546ef8a26)) (q (w 0x1d6e2a3875a9497 0x1b42204c5190811 0x144c3c2450d8a1a 0x15ae287856a8da3) (w 0x2e0a3c2c50f1531 0x14545774a998a1e 0x8e0c1802295df 0x16a119c2330b5d))) (q (q (w 0x295a5c1c61f0c72 0x13b42734a57807a 0x2fe6114892497eb 0x11da5fec5330ab9) (w 0x540de4bff87aa 0x30361bc855e9803 0x304601e81ad04b1 0x4fa159c2b305a9)) (q (w 0xa6416d4c15821a 0xf6c1c94c1b819e 0xdc41dd86ee8727 0x2e442c04c1d8836) (w 0x170c2ad4c238ace 0x33c5e2813e984b 0x30a6064815a984f 0x228a10ac2150b35))))))) (q (q (q (q (q (q (w 0x206c2b74c2b8ae6 0x2f160678bc49037 0x3ca616c3c10b21 0x286050809b08ea) (w 0x1282617c2131245 0x184040447988f2 0x30ce0e182d09863 0x177a61ac0cd05a9)) (q (w 0x172a61bc2970eda 0x15340d54c398892 0xa2e14581aa9877 0x17ea354c6670d51) (w 0x1da418d4c3d8ae6 0x11742ed4769823e 0x31060568626987f 0x1b12621c11709d1))) (q (q (w 0x23c51b4c45966e 0x129c1d38aae988f 0x3343d04aaf8942 0x312e1dd84ea9893) (w 0xb4a626c0d305a9 0x11045fa42d38392 0xb640e3828a97eb 0xa14163428b85aa)) (q (w 0x25bc4cc8c3a989f 0x7cc00f828a92df 0xc6a145c1c70ace 0x1b7c2074c51866e) (w 0x21ac0d54c539222 0x21b40db882c98ab 0x316607e87ce98af 0x316262dc533110d)))) (q (q (q (w 0x2bc3d74c598212 0x80441c4c5d8172 0x12fc5754c5f9052 0x1df2630c0090f7a) (w 0x1efa0bdc17b02ee 0x20ba631c1030212 0x317662e87a70162 0x31960db80af0f6d)) (q (w 0x163a633c8910355 0x2a5430b4c698776 0x27e622e89f8952b 0xea61d483b31155) (w 0xea41b784811191 0x11742738ae113f2 0xece28e89708753 0x12061bc8057081d))) (q (q (w 0x2d52464c0b90591 0x25c61248245004e 0x25ac2ae85e31591 0x23a43158aab0bf6) (w 0xc842cb8ae49593 0x31ae08f867908c6 0xd3a636c21112a1 0x5ac1a64c6f84ce)) (q (w 0x5c16a4c7185ca 0x24400b4c738532 0x281602b8a04802f 0x227a63ac5030269) (w 0x103420583790782 0x31e60f5827a98ef 0x20c03f81ed04f5 0x2c3e1738b0e84f7))))) (q (q (q (q (w 0x1ea63dc2970bbd 0xde4206407b8132 0x16142cc887c98fb 0x31fe1dd85310b42) (w 0x3206064806302bd 0x1fa2641c2f51715 0x5cc3d788651902 0x320c21489b702c6)) (q (w 0x1adc2df834b069e 0x32063bb8617141a 0x3216004887f0ae6 0x13bc26a84470a71) (w 0x1cd443a866b0d7a 0x166445683d50e66 0x168463f822910ca 0x16ec218842d0852))) (q (q (w 0x244450687010b7e 0x14c443b88550eee 0x256a223c00910fa 0x1fa43c7873580ba) (w 0x31fe0b18173030a 0x16fc2dd842d17f1 0x15cc2238c84990f 0x2448d4c8590fe)) (q (w 0x1fa2645c6af1913 0x32360b18173158e 0x322c1a5834f136e 0x56a642cc850aaa) (w 0x32460878c8f94fe 0x21fc2b984471909 0x185c63f8b3e990b 0x26bc2954b3f8012)))) (q (q (q (w 0x12dc25d86c5085a 0x10c421686c49927 0x324c48489070bca 0x2634506898311d2) (w 0x14e400487771222 0xbbc1a48b370e36 0x200c43b8855167e 0x21fc64282671032)) (q (w 0x324c1568628967f 0x260c47485ff0bf6 0x1ddc488898d141a 0x2cfc1a383430012) (w 0x15cc401887710aa 0x21fc642827104da 0x166c3058922967f 0x12ec3614c858426))) (q (q (w 0x321440c4c93896e 0x106c0fb8c68990b 0x2baa634c06104ae 0x321c25b890908e6) (w 0x32041a882a505e6 0x200c43b885518fe 0x263447486170d6e 0x28342b985bf0862)) (q (w 0x14942ff4c818eee 0x53a64bc351192b 0x20bc64b8c9985ba 0x206412281ad036e) (w 0x16ec2df85871902 0x1ddc4c98a0d0ae6 0x263447486170d6e 0x1d622c3cb3f0012)))))) (q (q (q (q (q (w 0xab42f48c9b966e 0x17fc2fd8c9d896e 0x168c6494c9f869a 0x1ddc50685b9120e) (w 0x10a463488649927 0x67464984210b6a 0x1e3c63f8c9f05de 0x9cc13682711032)) (q (w 0x23a42c3825d04ce 0x185c4c687310d6e 0x200c43b88550eee 0x242b98b3f0a66) (w 0x1fa464887cc8b0f 0xc8c0b1817302fa 0x2b9259fc34b06a2 0xb744db894d0126))) (q (q (w 0x32864e487e89923 0xd343d7816302e6 0x161c43f4ca39906 0x3296013820a8b0f) (w 0x31a2646cc7f1919 0x922634c8650842 0x2cd2652c245194a 0x30544174b358976)) (q (w 0x5cc65087ae994f 0x1f32650c1630306 0x952653c7e9194e 0x26da56ecc2315ba) (w 0x31fc1a682dd05a6 0x308c0cf828a9953 0x31a4295428b8392 0x340e04c698f0a)))) (q (q (q (w 0x2f02655c245048e 0x7c5b34bc18226 0x72461181f3003f 0x21ec2988cad92ee) (w 0x322c1a84caf8b0e 0x31fc65789b71963 0x32d600881be9967 0x267c65bc96b058e)) (q (w 0xc9413f834d0d5e 0x19d46598271166e 0x200c43b85350e36 0x31fc11e887f0b0e) (w 0x9fe65789b7105e 0x6b459b8abf14bd 0x9741a68add064a 0x246c587862b0d5e))) (q (q (w 0x26dc13f8583131a 0x21dc63f8caf105e 0x161c43d85311006 0x9fe421887f0012) (w 0x5cc0be82e7194d 0x1abc1a7834b02c6 0x9fc40c82671912 0x15f4223467590fe)) (q (w 0x19d419383250c52 0x200c43b85350e36 0x206413388430b0e 0x26da223c87f04fe) (w 0x7cc2df8c97029e 0x6b42b38c230ae2 0x1cf43ae89b3048a 0x80448d86170d5e))))) (q (q (q (q (w 0x9fc40c8267088e 0x161c43d85311086 0x1eba13fc87f0012 0xb744db82f51416) (w 0x32243578447967e 0x99c642467584fe 0x21fc298887d0cea 0x17942fc4a5f84fe)) (q (w 0x32d256ecc87096e 0x18844b582c70cde 0x17ec15685c5190b 0x9c4133826d193e) (w 0x12dc0e8896a8b8b 0x163c48381ad07c6 0x16cc2db856718d2 0x1cc42e285710af6))) (q (q (w 0x215430b87770d3a 0x3284004880310ee 0x20bc138826d14be 0x248c0fb875d0e16) (w 0x32243578ca30646 0x161c43d828b136e 0x9cc3c788790a62 0x99c40c827f04ba)) (q (w 0x329a0e8c87f0cea 0x9fe0b1817302fa 0xa2e193832512e5 0x161e133834f0d96) (w 0x7a62b381e91845 0x2f822e2c4b70d85 0x138c43a4675821e 0x21ec0048c8092e7)))) (q (q (q (w 0x245874a5f995a 0x297c4178c7f1903 0x321e089831a94bf 0x2baa653c03d08b5) (w 0x1b1443a84b709de 0x210c51a858707aa 0x2064401887710aa 0xbd443287af1416)) (q (w 0x10b4218842905ba 0xaf413f896706a2 0x1eba657c6af0012 0x60c3f487cd054e) (w 0x1b2c0b1817302fa 0x32243578caf136e 0x32be43e8a5f1032 0x32ce310866f1955))) (q (q (w 0x2bac65584731211 0x18844d984b70cde 0x161c19386170d8a 0xbcc177834f0402) (w 0xeec4b945878d96 0x162c2768441099e 0x1cc43a58aeb0b96 0x1dcc2fb85f30b62)) (q (w 0x32444408add0eee 0x21dc42a85871086 0xd3c00481d11006 0x9fc36582f305de) (w 0x9fc4b38431085a 0x1d7439e86af0012 0x24fc01e895a8b97 0x1fa430b89b312e7)))))))) (q (q (q (q (q (q (q (w 0x2cfc0b181731086 0x1abc2e582e706a2 0x20640048caf1912 0x23c40945cb94be) (w 0x27b42cb841a94bf 0x108421a878f00c2 0x3246254890493db 0x2192655c06108b5)) (q (w 0x1a3a4f6c42913da 0x32be17b82f90e5a 0x2cc42fe85e3002d 0xd4435888e9195e) (w 0x7245658bcd05ba 0x32842e5853d0a82 0x32be2318a809943 0x72465ac0611231))) (q (q (w 0x1e3c21488651973 0xf46014cbb886a 0x32f6047876a9807 0x6bc05f86450c41) (w 0x173415683270022 0xa141a58c4f157e 0x60c13f881905ce 0x200c43b8c7f02e6)) (q (w 0x11a457540bf83a2 0x17cc2fb86c317a6 0xc9c1798add033a 0xd442168431054a) (w 0x1d2c05f8967069e 0x215430b87730d3a 0x1abc0e8880310ee 0x252205fc75d0e7a)))) (q (q (q (w 0xbcc646834f064e 0x10b464b89b705de 0x21ec2b985bf0b76 0x21dc05f88810a76) (w 0x1cf435785cb1006 0x21f40048c890eba 0x2fc2238842817f 0x1fa205fcc890d5e)) (q (w 0x31fc0b9881912e6 0x32ec40c427f82c6 0x10b421889b70b0e 0x9fc4b38351161e) (w 0x215442186171366 0x1d74357880310ee 0x172c2c1853d1912 0x32f213fc009017e))) (q (q (w 0x26dc4a68ca1052e 0x1abc13f8b3f05ba 0x2fc2c185411912 0x1740ae40bf8b96) (w 0x2d64600855c84ff 0x2a8c43244478ae6 0x2d642ae8375035a 0x6fa2c3c57303a2)) (q (w 0x442e5c6210cde 0x1a741a68abf064a 0xa1430b8b390d6e 0x17740928864929b) (w 0x25ac362827d174a 0x18bc1b881ad096e 0x2cdc2b28567120e 0xc942b885b70af6))))) (q (q (q (q (w 0x1b74474834d193e 0x1ddc4c686b70d3a 0x253444088550c2e 0x1554656882f136e) (w 0x9c4004881918fe 0x200c05f826d04ce 0xfb42d3497390ee 0x241c551c4b70b4f)) (q (w 0x21942148b2d0f0a 0x161c0d6825900c2 0x1c2c39e892b0aba 0x21dc42a891b0eee) (w 0x1e3c136825d03a2 0x206463f800904e6 0x2b762b980bf04ce 0x17fc2dc8aa30a55))) (q (q (w 0x23a450689830b0e 0x1ac435986b51196 0x15cc43b88550d5e 0x2a8e56e887a8d67) (w 0xf8c2b5497392e6 0x12dc25d88650d8a 0x241c317803d00c2 0x7244f68b3704b2)) (q (w 0x25341a6882f064a 0x974401887710aa 0x9cc3c7827104da 0x2fc133881918fe) (w 0x1b7430b86b70aaa 0x27b629d88810eee 0xbd45b380c50f5d 0x20644f682dd136e)))) (q (q (q (w 0xe024f6c0bf04ce 0x27b45514add8852 0x25ce43e800912e6 0x21ec4db86b31945) (w 0x21940e281c30852 0xcec19b80610d1e 0x248c12a82570646 0x31fc4b988430426)) (q (w 0x2064136825d0012 0x2fc139878f04ce 0x1841c746b390fa 0x25ce12c8b910ade) (w 0x19cc35f8add1925 0x161c223855d002a 0x1ddc63f892b16b2 0x74443b88550012))) (q (q (w 0x9cc3c7827104ba 0x21ec2b982bd0d66 0x2fc1338819195a 0xc042d9858c888f) (w 0x25341a6896b193e 0x1adc34e873111d2 0x185c3bb898d18fe 0x21ec4b981ad0012)) (q (w 0x9740e8880310ee 0x99c40c827104da 0x20bc05f82730f1e 0x1afe3598447136e) (w 0x674362842d1925 0xc944a6c5e5166e 0xd342c38c9f0bf6 0x31fc35b892b11d2)))))) (q (q (q (q (q (w 0x2430b8777131a 0x21dc42a86bf0ae6 0x9c4136825d1006 0x9cc3c782671032) (w 0x111c4db86b3017e 0x27b6279862e8d7f 0x16343e688750b6a 0xc6c0fb8113023e)) (q (w 0x25ac191827d1246 0x1adc34e87311946 0x1acc0e886170eee 0x210c22389b7105e) (w 0x1e3c4b981ad0d7e 0x31fc004825d04e6 0x1afe05f82671032 0x327c2fd85e71299))) (q (q (w 0x1adc49588e90b0e 0x215430b8777131a 0x9b412e880310ee 0x1acc139878f04e2) (w 0x21ec2b98447136e 0x206463f80090d7e 0x1712223c0bf04ce 0x6746348907176a)) (q (w 0xc942d985b70af6 0x21dc42a834d193e 0x9b412e81d11006 0x1704139878f04e2) (w 0x31fc2c184470a82 0x1adc05f82671032 0x23a43bb87310c2e 0x244888983131a)))) (q (q (q (w 0xa6465445878d66 0x1adc2c38343136e 0x99c40c80090c2e 0x111c29e8541017e) (w 0x248a2c3c6b30b06 0x327c19185b3103e 0x74440188771946 0x160c22385410b82)) (q (w 0x206463f85871086 0x185c35b80bf04ce 0x263447487770e62 0x2f320e8c0090d66) (w 0x74416e89b70392 0x150429e85871086 0x2fc1338819088e 0x163205fc6b30b06))) (q (q (w 0x2fc43f41d18e62 0x111e0828618817f 0x2d1a2c3c7f90c2d 0x275a2e2c51102e6) (w 0x30c36746b381f2 0x1b3e01e82588d7f 0x18623c7c0b50c31 0x31123fcc10500a6)) (q (w 0x13cc4104803885a 0x207e00487729033 0x1d0a417c0090c2d 0x322c1a6494d8012) (w 0x26de196862092e7 0x2a8e17481af0589 0x180256ec4470c41 0x1b0422546018402))))) (q (q (q (q (w 0x14d42f385cc8897 0x189238cc719033a 0x91259fc0510096 0x31743f44c0183f2) (w 0x31fe29d881a98d3 0x8de11682370b39 0x7a645c2010611 0x14cc2e8401f8392)) (q (w 0x324e1798948991b 0x2da25adc1f316b5 0x11bc2f44b698a76 0x16a264bc5fb0bfe) (w 0xeec20c4b819702 0x1dcc39785908833 0x15c32b4c9f8a66 0x328e59f88229943))) (q (q (w 0x2a2a5e3c299178d 0x300c2c74a8b8782 0xec61d880ee9807 0xa22654c2e70f89) (w 0x247c12542898d22 0x189441146918296 0xd4c1ab8494923f 0x90412c80789977)) (q (w 0x32f612e803d035a 0xd42144c1990511 0x32fe171826f84de 0x2cae05c8b2b0dd1) (w 0xa84354c6a90665 0x330e1bc8a589983 0x1e6a662c2df0c41 0x286650c878d0852)))) (q (q (q (w 0x95a56fc0ff15bd 0x2f643f04cc784ee 0xb9c17a87a697b3 0x317405987a09993) (w 0x15c0a54ccb890a 0x962667c0b1199b 0x236a668c2790386 0x122426b4cd384ce)) (q (w 0xf8c53b4cd58e02 0x26c60db89b099af 0x119c1f0805117d1 0x198426b84d90772) (w 0x185c57589e5073a 0x3fc27987730c5e 0x336613387d897d3 0x2ca266dc3310c51))) (q (q (w 0x3356575891119aa 0x227256fc4f315bd 0x22740d54a039406 0x337e173878699bb) (w 0x2d3a2cac5951759 0x3fc4454b4f84ce 0x18643994bad8fb2 0x338e441870299c3)) (q (w 0x222c406889717d1 0x33963ec88610fea 0x339e27b84f50d89 0x1862674c32f0699) (w 0x3352675c055009e 0x71c0a74cd58212 0x152c2a385f8829f 0xbcc193819c99db))))))) (q (q (q (q (q (q (w 0xd32677c6c305de 0xb6231ecce70c7a 0x9241a881ad05ba 0x1f841738b4699e3) (w 0x21d405c8830968f 0x33d64e083b899e7 0x5cc1a889a31191 0x27941f084d89347)) (q (w 0xf8627887730c5e 0x29f267bc033026d 0x4244144cf9813e 0x33f601a813299f7) (w 0x247a67bc34119ed 0x247e133889710c2 0x30267fc2ad0d51 0x1a1412546478c8e))) (q (q (w 0x2c3e1338b0e8d0b 0x702643c295190d 0x1d0a680c1290cde 0x6143bf4743850a) (w 0x28bc4b54d0382fa 0x30360db8c0c945f 0x341617384af0bfd 0x1b32683c0270c49)) (q (w 0x4ca684c339066a 0xb9c4164d0b9172 0x24be173892e9a1b 0x343e2568425120d) (w 0x2472688c17d0f95 0x215c492491d82fa 0x2492689c883100a 0x3456406889710c2)))) (q (q (q (w 0x345e12e803d0105 0x2cb268cc4ef0d89 0x3d25eac37117aa 0x111435d4d1b83ce) (w 0x189c1f086c49a3b 0x12c0288143028a 0x2d861008b608287 0x136a57fc4f315fd)) (q (w 0x6aa68fc107078e 0x2bfc3e3422d845a 0x6dc5fe4aff909a 0x212c61e884e9a43) (w 0x13cc34b83b89a47 0x5a40b8877e8d2f 0x213c10088a49a4b 0x34944a187809a4f))) (q (q (w 0x210402b87e29287 0x936126884e9a4b 0x1eea694c1691605 0x60c3d04d2b8306) (w 0x2c443d4d2d82e6 0x34c644c81aa9a5f 0x1eb2699c3791141 0x32844454d35897e)) (q (w 0x12fc3be4d37909e 0x34ee3ca81aa9a73 0x5ec3cf81810efd 0x34f625f87a882f7) (w 0x14ac69a842911b9 0x6043d04d3f8a52 0x5b43be4d4182e2 0x1f2a6a0cd410f02))))) (q (q (q (q (w 0x1f626a1c7ad02ee 0x13226a2c7bb02ee 0x10c41f388e908e6 0x2bac4c685731182) (w 0x15c2704d47920e 0x129a6a4c14b028e 0x164c2524d4b8ac6 0xe3453785d91a9b)) (q (w 0x132a6a7c5551616 0x29bc6a6436986d2 0x164c3ba4d4d871a 0x1dd62aa838d14de) (w 0x15926a6c5551a99 0xe342524d518a9e 0x28ce48d8a329aa7 0x10a44338adf0f95))) (q (q (w 0x2b7c4434d5592a6 0xe9c2654d578faa 0x28ca265c4a1094e 0x29444224d598ae6) (w 0x1dc423c85ee94a3 0xa36062828c88f3 0x1c422f7ca4b1529 0x7bc2b3471184d2)) (q (w 0x1f4c0d54771838e 0x1eec258887e9ab7 0x1dfc21a87d89abb 0x351454c8d429abf) (w 0x46c09f4d4395d6 0xea62a783a89ac3 0x332a5e0c3351781 0x146463e4ccb857a)))) (q (q (q (w 0x298628a8a6098fb 0x1afa40cc50b1031 0x144469446bf830e 0x145e28b8d1e9a53) (w 0x1202470c09111c1 0x147450244818a32 0x143e2878b34940b 0xaca59ac29b18d5)) (q (w 0x65c5e842b3856e 0x169e2a485a697a3 0x269a28cc519199d 0x215c67149a78a36) (w 0x2e062a48b8098d7 0x31da288c511177d 0x66451e45138a26 0x2b7e2858ade947b))) (q (q (w 0x1a5a21fc51d087d 0x1454629451d8a16 0x3ee28d80fa8a2b 0x30da264cced0991) (w 0x142c5f4451b98da 0x1a5e29d85da8a17 0x147256fc16915bd 0x5a4285451d82d2)) (q (w 0x2efe559888a8a17 0x2fa63c884f30efd 0x1e6261bc6310615 0x1e661008d2704d2) (w 0x221a0b2c1651605 0x32ec42a4c5386f2 0x210e257884298ef 0x15762ae801514a5)))))) (q (q (q (q (q (w 0x2c0265dc0fd0615 0x75414385450a92 0xc3412582230542 0x264c100893f16c2) (w 0x196432e86a10e5e 0x2efc4434ccf8212 0x1fd446087f0977f 0x253e4a787f299c7)) (q (w 0x21fa68fc4af0d1d 0x6b44fa4d63895e 0x5542b04d6586e2 0x129422083710ba2) (w 0x333c65041558942 0xa546264ca180ae 0x359e0b88ad2999f 0x1b2a6b4c2670489))) (q (q (w 0x35ae29687150d6e 0x26b614b89ad1595 0x10726b6c189027d 0x2b026b7c0610726) (w 0x2f5a6b8c29501a6 0x7360628a0b039a 0x30a26b9c18b1391 0x5cc3ec87f5021e)) (q (w 0x17458d4d7582fa 0x35de04c82da9637 0x5cc49e8ac70fe1 0x35e613381630a4a) (w 0x64a643c33d190d 0xcf4647419380ba 0xbd43be4d7b8232 0x1c462b988ef0e22)))) (q (q (q (w 0x1edc49082f51ad5 0x168430a47118e22 0x2d346aa87e69ad7 0x63c540827b0076) (w 0x13b405580cf0126 0x7c40424b4d8842 0xb440c78c7905fa 0x10842148b4d02c2)) (q (w 0x260c122852d035a 0x1abc35a803d11fa 0x1c441a789cf076a 0x8440fb8323067a) (w 0x1dac1908c510636 0x1e413382951ae2 0x1e7c56f87b0831f 0x355c3f841f18f42))) (q (q (w 0x7c60f882f511de 0x1e843cf850b0f61 0xbf63d987a30f56 0xbd44778d2f0fe1) (w 0x44c08c81f105fa 0x1e40c78d71023e 0xe1c4c7836e831f 0x63c6b88b3083e3)) (q (w 0x34b46bd879e831f 0x63c0b1817d0306 0x1d84273418f839a 0x8e01184ed12a6) (w 0x1eea17ec67f069d 0xc8c19e8023039a 0x3392011c18f144a 0x8c08f81130232))))) (q (q (q (q (w 0x34aa011c18f00f2 0x63c01181631aea 0x1fc459e88868047 0x10c468c418f9096) (w 0x14b42948627039b 0x305c2df43b5897e 0xbbc2a48bf88cff 0x10b445a88b705e6)) (q (w 0x259c55586cb156e 0x263466986af0e7a 0x1c462b982671236 0x273a3b0c50519ed) (w 0x2d36276850313e2 0x12bc66a81cd0a59 0x189c00286490182 0x195c028804b076a))) (q (q (w 0x24441f0870b1382 0x7360848b3d1236 0x23021dac0cd13a9 0x152425b8d470bca) (w 0x10c455b88b50e22 0x263449e873d1556 0x1c462b982671236 0x2fe604f818d01d9)) (q (w 0x1e260bc3d51469 0x24843364c798e22 0x1fc2336c2671ada 0x202415e866d039a) (w 0x221c425888f10ba 0x19b64f88cd2839b 0x6343db41cd839a 0x2484365813505ea)))) (q (q (q (w 0x241c357832313e2 0x139c046891b19a6 0x2fa5a6c267169a 0x12a425788d9076a) (w 0x8c63c81cd169a 0xcfc0d541cd80f2 0xed62828cf7026a 0x2d3604f80190036)) (q (w 0x1fbc3df80c517f2 0xb7409f8d2d179e 0x14942b981631466 0x5cc09f87f1127a) (w 0x99c0e6816302fa 0x128405f41cd80f2 0x1b2a63cc4a9095e 0x13bc21886c31752))) (q (q (w 0xf843578327064a 0x246c6698aeb120e 0x212c447885d1012 0x19b25d4c0790e22) (w 0x31e45d48887022a 0x3e4388808f012e 0x19b603c8023039a 0x1c46047809718f1)) (q (w 0xc2a5d4cd7900f1 0x18c452282491492 0xb741a284291366 0x99c6ac893d0c2e) (w 0x292601e8173030a 0x57c524810d0fa9 0x23c0be816301f2 0x135c23583ca9493))))))))) (q (q (q (q (q (q (q (q (w 0x4543f544d789b2 0x7fc10084d70f7e 0x10b421887010b0e 0x24441a285230852) (w 0x1fb46718d59127a 0x2ea452487f10fc6 0x5f403c826701f2 0x8c0e6866d02e6)) (q (w 0xc9c48f85ee839b 0x349c5b0830d0542 0x225c430880d114a 0x213c08486170c62) (w 0x1eec17a8a1689af 0x4fc6b681870f36 0x2bac2208c788bdf 0x17bc3ec89531032))) (q (q (w 0x246c357884f019e 0x19b644589110e02 0x17e415483971849 0x50c63c8577120e) (w 0x2d8c26d84ef0882 0x135c3ab858314ee 0x1440258b3f07c2 0x2cf43af81090156)) (q (w 0x222c33687f51a6e 0x213c44b8861101a 0x1c044e0891b0eba 0x50e4c68aab1222) (w 0x320c550818b0f75 0x17bc3ec8329123a 0x135e48d86af027e 0x2b644528d27193d)))) (q (q (q (w 0x123c240837110e2 0x117c23180bf1152 0x13a427383bb0882 0x241c575842109da) (w 0x120648886f50dbe 0x358c062845f18f1 0x135c3fa848111ba 0x254a0a1c84f0286)) (q (w 0x302240c11b021a 0x156c17a85c3091e 0xe5c51985f90552 0x192421b835d0aee) (w 0x186400287570dc6 0x15c028804b167e 0x1fd45948149008a 0x1bd455583e70902))) (q (q (w 0x241c575875d1382 0x203448d8911131a 0x25c63c80f910c2 0x1e415e8143011e) (w 0x8e0e688a10046 0x5cc3ec8c150fe9 0x8c0a1c16302fa 0x18d44e14023839a)) (q (w 0x2b4c02d843109de 0x1c2c32a890715d6 0x8a455941cd9236 0x1b1459b862911b6) (w 0x230417982ef08e6 0x15cc45a88b71ab2 0x33b44c68aab0e7a 0x63a154c91b0eba))))) (q (q (q (q (w 0x221c32b81cd0016 0xaa442e884b0fe2 0x2bac676842d0862 0x270448d875d120e) (w 0x326c64b41cd9222 0x10b421882a886bb 0x177a154c90715d6 0x34c5eb44d788a6)) (q (w 0x6ac16e8c328b87 0x3144191833b069a 0x21e414a8a25018a 0xb7466745ef8f5e) (w 0x17bc5128323069a 0x1abc15484af097e 0x10c431e45ef9236 0x241c57586af04da))) (q (q (w 0x30d231ac91b11b6 0x12bc46c887b05f2 0x6ac3ea81d30c6a 0x3144191833d0676) (w 0x223c4488295144a 0x17be2f7880910ba 0x31e42528d651aed 0x12a425780bf01a6)) (q (w 0x18f64c68aab0552 0xc3413e8bc313e1 0x189c0a48027165e 0x2c405b87b7088e) (w 0x275c4e186c50fe2 0x123c055844108d2 0x18420e83710926 0x10b4218892110da)))) (q (q (q (w 0x270437a86310842 0x185c4838aeb0caa 0x217440480bf1222 0x249a30bc84b111e) (w 0x2cbc06085c705ea 0x270c0138a9b0c8a 0x42c277875f09b6 0x734443818f0002)) (q (w 0x2bac425888f10ba 0x10b448887011382 0x63f889070862 0xe1c000845f1505) (w 0x275c20d841d0776 0x1084490886d00c2 0x224411e89070caa 0xaf430b80d3090a))) (q (q (w 0xc8c34587968003 0xd3463387d504e6 0xb7417b881906a2 0x313444386af0e02) (w 0x117c48d89110386 0x35dc220808d0132 0x236405f80cd18f2 0x18f44258001095e)) (q (w 0xc82000c0230bde 0x736109818f852a 0x1be420e870b1189 0xeec37784db06e2) (w 0x191406045ef928a 0xee459489c30016 0x21dc3e687e907c2 0x128448889c110ea)))))) (q (q (q (q (q (w 0x12bc25f84b70976 0x2aac45a82a90952 0x30615e8573131a 0xaa643d84af15d5) (w 0xaa425084a915d5 0x30444387d509e6 0x3e408f81130232 0x3060008097011e)) (q (w 0x27bc154c5831619 0x21b403085ef1ade 0x241c32a84211242 0x31e404a80f9110e) (w 0x21ec0008097011e 0x18d21dcc0230c7a 0x1f544f8891d04e2 0x23c63c83b9022a))) (q (q (w 0x21744048001012e 0x30431e884b111e 0x313416e85d28183 0x23c04b8c790182) (w 0x1efa000c001012a 0x1f9a060c17d02e6 0x140c27343b982e6 0x1fbc3b086cc8bdf)) (q (w 0xdc425284c302e6 0x58c0d681c30abe 0x34b406680c1179e 0x185e0b987f08abf) (w 0x6400d83670769 0x356416e8bf901e2 0xd9e04f80bf095e 0x314146855f05b1)))) (q (q (q (w 0xed60b1813f1a5a 0x157c31acd7718f1 0xed416e82f71ab2 0x15cc4c68aab06ce) (w 0x34b406280c1179e 0x4fc30b8163027e 0xd9e00081630046 0x76078801d01d9)) (q (w 0x57c0e1805d02f6 0x23c0448c1505a2 0x12bc6ac82dd012a 0x8c000836702c6) (w 0x25c0318b4482f7 0xed605f80cf02be 0x5ec0be8c150fa9 0x41b38163076a))) (q (q (w 0x44c060417b8046 0x185c45d8d58876b 0x254047809718f2 0x5ee000836702f6) (w 0x1b7c25486f31ac5 0x21c450c8911120e 0x33c0b089d700ba 0x2baa1b3c17b0046)) (q (w 0x23c04b848118f2 0x16a1b3c17b06ce 0x1b1431c8d0f0866 0x16e00586270c3e) (w 0x1c1c51983270eb5 0x246c35782f51906 0x236c67783508abf 0x246c35780710866))))) (q (q (q (q (w 0x1eec06282d080e3 0x34c416e82f50386 0xc8c19b833b0b8a 0x1fd40118a25052a) (w 0x645fc41c382f6 0xcfc2e28d3105ba 0x63467b81350646 0x1c43dd879b013e)) (q (w 0x1d7c27780ab0abe 0x20344458953167a 0x24444e0889710c2 0x2bac48383e709da) (w 0x14cc57c814885a3 0xf5420e88a5007a 0x123c1b8837910e2 0x117c231887f1152))) (q (q (w 0x2a9427383bb0882 0x241c276842105a2 0x244437a89c115d6 0xb463b9874b0e5e) (w 0x2c56880290795 0x4243af83e109b6 0x117c299888b167a 0x22a463c81550882)) (q (w 0x23746b18c09018a 0xb4425484b70976 0x2704380874b1556 0x20344888773131a) (w 0xdba0aac84f112e 0xb4650388fb17e6 0x1fd445081c302a9 0x358a0aac17b06ce)))) (q (q (q (w 0x2baa0e1c4a90942 0xf2e089811f12a6 0x11246b782a91151 0x134014887109b6) (w 0x203411e887f00b6 0xf84594889710c2 0x52421087011116 0x2ee202dc9111382)) (q (w 0x128420d82d101d6 0x63402d8c35168a 0xf403887bb0f36 0x13bc21081490abe) (w 0xf8457589071382 0x203444581211222 0x1fd444c889710c2 0x213c04a80f906ce))) (q (q (w 0x23c04b81c30796 0x5ec01188a102aa 0x6740058d068047 0xbcc10e814900b7) (w 0x17142c389c105de 0xca44888b29123a 0x213c01181150fb2 0x23c04b81c30796)) (q (w 0x1fd444b8861101a 0x55407c817b06ce 0x18a2011c17b0286 0xf544a24071864e) (w 0x50e0478ac28243 0x285a0aac1871851 0x66c2e8417b8ef6 0xa543b541c38332))))))) (q (q (q (q (q (q (w 0xb462248c8c8553 0x3ca137c2f304dd 0x1782079c3a70756 0x1df21b3c095012e) (w 0x1fba1d5c1850306 0x34c4fc43cb82e6 0xd34590830a8abf 0x1eb231cc6b50d4a)) (q (w 0x7ac3a2463d82d6 0x135a322c25904b6 0xa6447f44d78bd6 0x19b608d8c1e8bd7) (w 0x2652345c0d31691 0x164a352c6cb04ce 0x2d6c0a745939aa2 0x1d166658c688dc7))) (q (q (w 0x25aa3abc5a51249 0x32c58d475f836e 0x20ec3af88a08ec3 0x1dce0688c0a8ebf) (w 0x1dee3cd817f0f75 0x2092319c4630c65 0x276c455475f8ebe 0x1f9c57787f28f9b)) (q (w 0x6143c648258fd6 0x22d60c2879090f7 0x1fca45dc1730fd5 0x59c3e748c582e6) (w 0x60c3dc48ff8fd6 0x31c405788d29237 0x6dc34248d38012 0xb945c546858012)))) (q (q (q (w 0x219c214888a923f 0x2434d81469243 0x27c06380ee924b 0x8e0048022928b) (w 0x26563f384290fe9 0x1f3a4edc2ef0c41 0x99c1a549ef82fa 0x292600d894493e3)) (q (w 0x2a6453bc17d0fb1 0x2b0e0048aeb1a22 0x34aa577ccc906a1 0x6dc3c34b498852) (w 0xa6c3b54b5b8f2e 0x2ee601982169753 0x287a5f9c11317b5 0x7dc18f4c0b821e))) (q (q (w 0x307e21488a4863f 0x307a612c1130145 0x24207840d0782 0x28d62988a34983f) (w 0x30a61a683231245 0x1fc2564c2e71591 0x1b5a619c1b718ca 0x6dc41d4c6582de)) (q (w 0x1a6c6664c699142 0x192c358469b8012 0x31c60be87d68c97 0x2922646c33d1849) (w 0x240954a498986 0x2b1656287f28257 0x64e0ad819302c1 0x51a3a8c0090ea1))))) (q (q (q (q (w 0x240a541478012 0x123e004848e8297 0x14a2296c0090a59 0x240a445298012) (w 0x536004814c8293 0x135226cc00909b1 0x2429544d58012 0x149e00485268a57)) (q (w 0x1252249c0090925 0x2424844958012 0x136e00484da8923 0x102a4b3c00912cd) (w 0x24206440b8012 0x103e004840e881b 0x27da4bcc00912f1 0x2457549f78012))) (q (q (w 0x273e00489ce95d7 0x2c0a569c00915a5 0x2459c4b038012 0x2cee0048b3a9673) (w 0x2632493c009124d 0x24488498d8012 0x1dde00487769223 0x2e9a5bfc00916fd)) (q (w 0x245974ba78012 0x2ca60048b28965f 0x1bca5d2c0091749 0x2433d46f38012) (w 0x1e600480788cf7 0x241a1c1c0090705 0x2441049078012 0x24b6004892c9043)))) (q (q (q (w 0x1d025e9c00917a5 0x244cd47418012 0x18be004862e9337 0x1802460c0091181) (w 0x2446d46018012 0x27b600489ec91b7 0x2a5264dc009193d 0x245a34a958012)) (q (w 0x327e0048cd4968f 0x32f24d8c0091361 0x241f04cbd8012 0x161e004858687c3) (w 0x2472665c0091a7d 0x24587491d8012 0x334e0048cd2961f 0x351a3a1c0090e85))) (q (q (w 0x246ac4cd58012 0x1a46004869099c7 0x28ca0b2c00902c9 0x246a44a338012) (w 0x33be0048d4299cb 0x19fa63bc00918ed 0x240bd467f8012 0x6004800082f7)) (q (w 0x174a32ac0090ca9 0x2449e45d38012 0x2cf60048b3c927b 0x359a666c0091999) (w 0x244c44d078012 0x262607c84da8013 0x1e267accf51221 0x1bd42494d0f84ae)))))) (q (q (q (q (q (w 0x31743a287e09a33 0x317612c80788e8b 0x21f24d2c9a50929 0x52a289c3c10a26) (w 0x12f43624d2f808e 0x26142964d378972 0x350e00f80789a7f 0x31bc1a68d4785ba)) (q (w 0x206c10785409a93 0x16f26a8c27704aa 0x1c2c39e852b07da 0x13c42954d55885a) (w 0x10d403a4d578846 0x3566276861480eb 0x1aea6b2c0fd0291 0x75c1224d6788d2))) (q (q (w 0x1b2c32580de9adf 0x440eb8b548c97 0x52412482470056 0xa9433089b30296) (w 0x35c622f8b0a96ab 0x56a6bac9df0a55 0x22b26bcc10f0312 0x35bc6594d7d8402)) (q (w 0xd445aa834e9adf 0x26cc6784b558d6e 0xc941a54cf18d6e 0x7fc312819d05be) (w 0x91c0d781b503f2 0x35fe35b89b30492 0x1fdc0be8a310fb5 0x1ef4061816302e6)))) (q (q (q (w 0x36060b981830fee 0x12bc48889830a4d 0x3bc45c80869b07 0x361e330882e9b0b) (w 0xfe42ce4d89829a 0x362e173883c8b3b 0xd409980e7010d 0x337617b8cdc81cf)) (q (w 0x34fa15ac2b50c29 0x8045974d3f8852 0xabc2168b569b1b 0x14b4294857b08e6) (w 0x23a44c185ff0bfa 0x1b2c32586b10d6a 0x277c20642af85ea 0x35aa325c4290a5a))) (q (q (w 0x6243ed49df8646 0x12bc5f888809b1f 0xe9c56c4d918952 0x9a446343ad875a) (w 0x1d263a485d0918f 0x364e14a808f0641 0x2882526ca4d083d 0x8a6cac11f0126)) (q (w 0x7240114d9796ce 0x1d263a4870a9b33 0x15ba6cdc1c717ad 0x11240954d9d8392) (w 0x367e17b82d48257 0x136a6d0c6f50da1 0x1bec26d4da38892 0x1b8433081488df7))))) (q (q (q (q (w 0x3696142884e8dc3 0x102a135c26b0c51 0x1bec32b46e18dc2 0x26ec3364da78212) (w 0xfbc391466d86de 0x1d344c64da98b32 0x36b6276852a9b57 0x1dda469c16b11a5)) (q (w 0xddc2ad4daf941a 0x32c4506896486ef 0x83c66349658eee 0x2b8e0b58ae2998f) (w 0x36c60d685310acd 0x102a6d9c6f50929 0x29ac40f45138a26 0x36d61b8856c94d7))) (q (q (w 0x51a55ecabd0eed 0x23b40a44db791a2 0x1de03b8d0a91db 0x4ca5dccbb90639) (w 0x1cc43bb4d0b813e 0xe8c236822a9b73 0x16f4295807303c2 0x355403a8ad30d12)) (q (w 0x1a1c4c1863f086a 0x9a412488fd0e7a 0x10741e7841280e7 0x14aa03ac90f0836) (w 0xa8431141e1886a 0x1a741a682c50457 0x20bc138826d0d6e 0x84c61442699962)))) (q (q (q (w 0x104e214852c8747 0x2442311c1dd0e51 0xf0455e463f8dbe 0x1ca61e084da8d13) (w 0x20b441c8abd8892 0x2af43fb4dbb9062 0x2af63f387eb0fe6 0x9326dec14b0fc1)) (q (w 0x936124824b0f32 0x2d8c23380290d75 0x2c38083e11042 0x2ca448889c10292) (w 0x18bc575839d01fa 0x2c0fe8a3e88cf 0x2ca40a4830d004e 0x207c35089111382))) (q (q (w 0x12ac25686c4861b 0x1e6653388368d77 0x14b2410c0911025 0xca446d4a678962) (w 0x3464488417982f2 0x304a6dfc3791a33 0xaac51f4dc18426 0x37c0ed80070446)) (q (w 0x1e0a580e106a2 0x270a06fcae9091d 0x3012070c42f0866 0x76e20d841d074e) (w 0xaae29c81b90ac1 0x1cea217c5331141 0xcec698443382ce 0xbe46984c05866e)))))))) (q (q (q (q (q (q (q (w 0x36645eb4dc385ee 0x1e003834c9b8b 0x9432689c10d5e 0x245c4888c891652) (w 0x203443087f502d6 0x33c6e24dc7912e 0x2d2e1918b4a9b93 0x191401e88e10296)) (q (w 0x5ac16e80ab1132 0xb3c3dd8dc90fea 0x37146238dc31b8a 0x311e6db834c8c8b) (w 0xb34322820d152d 0x14f457242cd9b8a 0x84c5e681c90126 0x12d417a8dc68c8b))) (q (q (w 0x31466787bb10fe 0x371416680cf0156 0x2a5e6dc8590859b 0x1b442498cf30fd5) (w 0x211447f895c95cb 0x25764d9882e91ff 0x36de4458109109d 0x2a526dcc285165d)) (q (w 0x371642888a70402 0xb8c1938add0291 0x236c33080b505be 0x2b7641789171962) (w 0x1e3c18583250c41 0x111c6624dc7828a 0x28f46e38b291672 0x14c662c82f0c62)))) (q (q (q (w 0x2b7419382e3009a 0x3224357834f06a2 0xb14180834c95bb 0x310a6e3c1d503b2) (w 0x63455d4c438a06 0x22fe1ea88be9577 0x84c12b81e3128d 0xcf4087831c9b93)) (q (w 0x372e61585be821f 0x103a6e6c1130261 0x99c62e4dcf80ae 0x154430a4dd184ba) (w 0x26945f54dd38aa6 0xb4443249a58172 0x219c439886f10da 0x2bac5fa84909bab))) (q (q (w 0x16725fac98d0de2 0x8e444443ef87de 0x167613388708473 0x195a6ebc2130b35) (w 0x23c4dc46579b0e 0x79451b81aa9bb3 0x245c3fc8b289bb7 0x12c405984928ff3)) (q (w 0x25fc047815e9bbb 0x2544dc4ddf80c6 0x1bc44c64de18046 0x3796030841c9bc7) (w 0x129a6f3c441091d 0x37a61c6846101a6 0x5c6398ddb05b5 0x2f6c566822f052e))))) (q (q (q (q (w 0x1db2639cc7b012e 0x26e458f8c7b0a76 0x32c258fc2cf052e 0x4643e587e702ce) (w 0x1e41338ba90226 0x2ea643882971372 0x844636823b13b1 0x2c7c15c81ab1752)) (q (w 0xb7416781e50046 0x18f43f342cf90d6 0x99c17e80cf1262 0x364c0fb864500f2) (w 0xb540d688710646 0xb544708297059e 0x2682167c297059e 0x178c432816b096a))) (q (q (w 0x33c63980d30fce 0x1eb4470832310d6 0x364c1178c5505f2 0x2f3416e88e1056e) (w 0x272a167c2cf1596 0x2b341178ddb1876 0xbf615b81e5052e 0x12d614b86070bb9)) (q (w 0x18f62a6860718e5 0x3040a486a50fe9 0xf412586871382 0x26b42b18a4d05ba) (w 0x3e408f81f700f2 0x2fcc4e2895718da 0x30ec31e8bdb12a2 0x6b42a68c730572)))) (q (q (q (w 0xa5c16d82d503ca 0x12d41b38bda8c8b 0x18f425a46458c8a 0xb3e167864511c2) (w 0xb5416d82fd17b5 0x183c18c4297852e 0x8cc4ce85ae85fb 0x16be08f82a8896b)) (q (w 0x12bc294460f847a 0x1916257852c8c7b 0x56a1b2c36514b5 0x352c29e46a58316) (w 0x302432cb5308ba 0x99c69349318a06 0x26862f780c092af 0xa324d6c33d1775))) (q (q (w 0x4346b6428d85ee 0xd961b683649397 0x82252dc13d19c9 0x151c3114209832e) (w 0x2b361ab8d668c47 0x2b92073c18d01cd 0xd5c68e4ae5890a 0x8861108d7c963f)) (q (w 0x2872157c4bf055d 0xcdc61d4ba98222 0xb9c3f04bbb8676 0x30ee4c2863c979b) (w 0xcbc012800d0511 0x2fac37488c916d6 0x1adc330869d069a 0x31b665e88c898ab)))))) (q (q (q (q (q (w 0x249a367c25d0d9d 0x314c43a4c738bc6 0x1e6a289c513081a 0x322438540498092) (w 0x1ea2629cccb10eb 0xbac4934c7b85ea 0x284c0f78afa9997 0x219c084884099cb)) (q (w 0x4243944d1d8fce 0x2dce2308b729a97 0x359e0b8842b0c5d 0x2592144c29f0511) (w 0xb9c4144d6d84e6 0x364e173883a9afb 0x522233c4f308cd 0x9cc3c04deb9382))) (q (q (w 0x31c5fc47818fea 0x37be0c689449bdb 0x21c26f8c8fb1289 0x123a6f9c7f500ae) (w 0x3145b34df586f2 0x37e601e86849bef 0x1fc2699cd3310e1 0x149a6fdc8370172)) (q (w 0x213a5a4c5291692 0xd5433d4dfd8852 0x236a33dc8b107c6 0xbd43d04dff953e) (w 0xb5461a80d51c03 0x3546244e0385ba 0x49e1ce81269893 0xe7613b82790d99)))) (q (q (q (w 0x1fa422480611049 0x22e447d87eb010a 0x1fdc27685030a0e 0x23846468a7d01de) (w 0xcf461787ef013e 0x34b400c839d0182 0x37321cec1a102c6 0x2ac59c4507813e)) (q (w 0x34245e086a68fdf 0x2e821cec39d0182 0x1a9e14c84611bd2 0x20962b9893b18f9) (w 0x102a49dca631071 0x318c3e34a638782 0x31644228a7d81fe 0x2f0619487ca9743))) (q (q (w 0x161a62cc20110dd 0x22c0994c638402 0x33ec4184d09812a 0x1e6c0b78b5499f7) (w 0x203444b88611542 0x1fd40b387d89b9b 0x381e13385bc9c0b 0x14a22aec55d0ab5)) (q (w 0xd3c1a6852b024e 0x233c32886af0e16 0x1e7a328c3290cb2 0xe643624e0985ea) (w 0x4a460086209c17 0x1a12600c2df05c6 0x1ca706c1ff009e 0x1f643e487d10f82))))) (q (q (q (q (w 0x376614c8dd880e7 0x1282707c53b06cd 0x1e7a229c4530982 0x14cc425479f82fa) (w 0x2a3c41c4e11909a 0x384e2578906951f 0xdba70ac2011295 0x241a5f3cbe7075a)) (q (w 0x19f41054e178842 0x386e276863c9c33 0x273a70ec5731a41 0x5bc3fa49cf82fa) (w 0x2c441b74e1f8f36 0x60448349819302 0x42426d41818856 0x38866d585d09623))) (q (q (w 0xf226d7cdaf0b7d 0x15241f282290cca 0x9940228b548ccb 0x38965938cd29c47) (w 0x220c44d8c3910ed 0x123a43bc54b0a8a 0x1143fa4c39895e 0x2a7c65840458f36)) (q (w 0x38a617a85d29c4f 0x20ba715c1730fe9 0x9cc0bc4e239c46 0x19fe133867e82f3) (w 0x14fa0c7c11f031d 0x26e40114d9b9b36 0x38be376848e9c5b 0x38c6049808f1539)))) (q (q (q (w 0x58c0c189c90f3d 0x9741338d0e9c67 0x38d61338cb09a1f 0x241a71bc023039d) (w 0x269271cc26712ca 0x176a4d2c371007a 0x176e1b3846314d2 0x29a616e81511951)) (q (w 0x38ee0b1815b0181 0x28a71ec5d30fb1 0x7cc6114e3f8c0e 0x7d42c04e418ace) (w 0x79c71b43b7876e 0xb7416c8ca88b03 0xd446368bea85b3 0x31b635b86610d3a))) (q (q (w 0x340c6af8d6d0ba5 0x256c0604e378efe 0x25042534e4382c6 0x1d8471b494188c2) (w 0xc941f08c449c6f 0xc8c18d87c714fa 0x38dc3df89731962 0x1f445348e350f86)) (q (w 0x1f3c04b87c90f82 0x31e403d87d908be 0x12dc25d80bf018e 0x29a625484af1436) (w 0x31c25080971c75 0x29a425484af017e 0x34fc3654a699436 0x31160678de094fb))))))) (q (q (q (q (q (w 0x1f2c0b186550fb1 0x29a462289d702b6 0x38d43ec4c45819e 0x6b4039877e9a7f) (w 0x382417782d90316 0x56c01e81631a7e 0x2f12039c0cf02c2 0x31143e1807305ba)) (q (w 0x26cc66c824880e7 0xf44d481ad105e 0x1cc69f816302be 0x1ce0678c450f86) (w 0x38cc3e38d7f105d 0x99c71a8e43007a 0x1f243e087d10fb2 0xb660398ca90f8a))) (q (q (w 0x1f0c0b187351a05 0x32a45348e3d05b2 0x29a42e9407380e6 0x3146cb42d98fb2) (w 0xb6416e8e091952 0x1dfe678882e85b3 0x67459f87d904ce 0x8c0a78d5b0436)) (q (w 0x1f043e8828d018a 0xb7403987bf0f92 0x32a417982ef1c12 0x1f0c69f82d90f86) (w 0x1ce03980c105b2 0x202a0a7c0af11bd 0xb660cb819b185a 0x16323e0c33d12a1)))) (q (q (q (w 0x300a3e1c1970336 0x25463bb89170e62 0xbd40c18e35104d 0x1b12534c7bd1152) (w 0x2bac48384ef084a 0x24444c18d571a6e 0x9841788cb09807 0x45c5dc813685e3)) (q (w 0x4bc07b4137831a 0x243c00d84a900fe 0x13b427e850115d6 0x45c0c68bff026e) (w 0x4de1718a3e825f 0x38e227ec45b0b5d 0x20f427e85af8842 0x4bc3ed8331026e))) (q (q (w 0xc8c16e8a69113a 0xf471a8cd3054a 0x15c43980510096 0x99c431882f16aa) (w 0x209c44d880f1b02 0x209c6c085ae825f 0x37140eb8a3e89fb 0x214419384fd08b6)) (q (w 0x38d466982a5025e 0x21cc028804b007a 0x218c4178b5500ae 0x226c4078d8104ce) (w 0xb04143412f904e 0x229c6e28b6103ae 0x214459e88271136 0x10c470344fd9b02))))) (q (q (q (q (w 0x186439b89c3115a 0xeec5b184ef167e 0xc9c27e85830836 0x2834488870110a2) (w 0x355440f86a10eee 0x38d466982a51912 0x21cc028804b007a 0x218c4178b5500ae)) (q (w 0x226c4078d8104ce 0x75c65244fd904e 0x160c312867d033a 0x13622d7c7771326) (w 0x3fc12285bb0b12 0xccc0eb81df09e6 0x1c042d788a7033a 0x1ddc4c98a0d1222))) (q (q (w 0x12c71a8cd3054a 0x218c4178b5500a2 0x226c4078d8104ce 0x13f417f86ab104e) (w 0x12a404f80f68667 0x13bc1b78aeb0036 0x9ec362803508ca 0x1f6c703818d0862)) (q (w 0x218c10d83310452 0x334c534889d1136 0x32246aa8777141a 0x209c71a82dd04ce) (w 0x189c44683331b02 0x4bc59f80510096 0x218c4178b55007a 0x209c44d8d8104ce)))) (q (q (q (w 0xe844e140f7901e 0x243c6d7890708ca 0x21cc30c80f70842 0x2d5402b804b00a2) (w 0x99c644882f1aaa 0x227444d8863101e 0x25ca07bcd81104e 0x3c409a82dd0646)) (q (w 0x13b46ba840a825f 0xcce27584e70776 0xeec3858dad09c5 0x3e40a486e1119e) (w 0x3dc45444e38666 0x218c4078e2281ef 0x1e746c088271136 0x334c45440f781ee))) (q (q (w 0xe840ef875689fb 0x1ddc5068daf1c0e 0x29a40c582a68743 0x209a2c4c0f70fee) (w 0x169a27ecd8109fa 0x13f443182290976 0x11b41d045af88da 0x10d46aa81e115a6)) (q (w 0x3224385817b04ca 0x229c0bd82a51152 0x16244e489f28743 0x3dc3fb8a690316) (w 0x203c1d040f789fa 0x3604413889b10c6 0xe8607b879d09fa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126456119042080),(2,1805979736741068806),(3,29233222134314316329596796922178171858345584148490),(4,3394610785512663367712),(11,16376553623),(14,55616786528941771532173456),(15,127005942538415),(16,12215115830),(17,1884343),(23,123615100291544634567647238),(24,1657439569421631536),(28,66498447071048940483936400),(34,711647913478316047),(36,648579924294492175),(45,2028404384168011874736454016098319),(56,123616354679162591376637986),(57,1277980),(58,69823878784447326914224270),(59,4624926718781908451817054773846159),(60,1425454),(61,14497276083),(62,53199119357155448965939336),(78,100060994387985),(80,64382089098023535004270728),(81,133603280773274),(95,1753174),(96,10604478497),(108,12618090910408166268950),(110,113261912137782),(111,465522895143708307142464802077541291606022),(112,14315123807346273828881),(115,4462667441652123926058495919726737),(121,7416487435122425118868),(123,133052585091186),(125,8296213655892576140887563882962958),(135,102815747006621),(144,8671005662968670707854),(146,134706483552362),(147,25942769225122153660669548427196984680334556897306),(148,14315123789751940145186),(149,517964540790104090),(151,4462664951263164533409928814166048),(155,2028404385679575018158957764100102),(159,100616052662426),(161,126456119541915),(163,1288047087694594070),(164,1288047087694594062),(165,1288047087694561294),(166,1288046537603203086),(167,86441553675610017862246425),(168,14161477815),(169,1360178899908419626),(170,824246153520562329),(178,10551803339584254976022),(188,62126366629905),(189,30789479956497),(192,48383813427217),(199,120409074098346),(201,6457076583911337951382),(206,14905419600110310195234),(222,10846928735012546469894),(223,10847144907794660253702),(224,10847144912192706764806),(225,203417369329699),(229,1040455772025569454),(230,1058448729051619482),(232,1914089222441812010),(237,8412710712440176369806),(240,1585329197415661585),(244,1040455770481934478),(248,68916852360328629752225946),(259,19949416053143706691256326),(260,262473513392659557448776220682),(261,10994736881380184383498),(266,8707921672960638042284),(272,13429720619805338624043),(274,12214255649),(277,282280554353321082217820389410),(278,1026919682966642856),(281,130307833036971),(283,129206173704365),(284,916146359274931756155043266610),(294,91282533294879697443012622),(305,1657386792527454249),(308,2312474499490454489182211777249312),(309,123616354638624696366809105),(311,175924612169745),(314,2271877479334687806636249575604240),(317,62870562861605474578579596),(319,788217906391629969),(323,34458075451054643992690728),(324,34456821090474779031453702),(325,15089887045796214808610),(326,12282405017),(331,1094477526070411414),(339,87971601817753),(340,1053945129424240794),(341,886472062269703258505560317959),(343,282284484801116894109173489686),(345,103916131229846),(346,8929287102147990094003),(358,102816619552880),(359,133603213631566),(360,111829881547431942942285874),(361,1040432681274720431),(364,1630431714076123171),(376,25841274978329),(382,1103512213384478890),(390,145657469730896578290034604044681839108122),(399,846779546229489707),(409,66196436950010233708871694),(430,7626468295457976923378201808740386),(432,972895730301067417),(434,120410953392282),(435,16309305499),(436,119310770569368),(443,13208337187768711700553),(448,12027664488512367419398),(449,846849518089030855946956030024),(450,12027736550504451858438),(457,70730646931632093518160014),(462,6899870500373311791134),(464,133056611860594),(465,11806974655902626807840),(468,1094502817254269082),(469,10201727009),(470,1058466323519627465),(472,65289705903524282327285908),(473,23879015370781403396653070),(474,102814941667361),(475,1908873),(476,113260301500449),(478,2028466291749516073564784185065478),(484,12175256455500821782538),(485,15369224225),(486,12175328519691929477130),(491,1058472916629209118),(493,1053962173465305230),(496,50032946708506),(501,10671595673),(503,129206643695786),(516,26599578134329822517215302),(517,1504246261309063182),(518,1504246261309030414),(519,1504245711217672206),(520,129207784546474),(521,1585329197147611168),(524,936862535235256395),(535,1035891143730880611),(537,1441184320109928477),(543,355810211233259542),(547,117570471193471488694116358),(549,1824007332880351315),(550,1522279351986061395),(551,1522279352254496851),(553,1094492921246458006),(557,1058466322915647630),(563,247615513354708236595070492701),(568,12617969311018801094687),(571,8412701699742960402574),(572,1103514964042612886),(573,69823878784448976383066262),(576,87421577199709),(577,127008023109721),(583,1540279456911474758),(584,1540279456911474710),(585,1540279456911376406),(586,1540278906820018198),(602,130307833036987),(610,14564376781),(611,14564376728),(612,930965367765784113939005112386),(613,968390482211307670),(618,1558296054712647754),(619,133605092925618),(620,1558296054712582170),(621,1558295504352788506),(624,7600896314770914394139),(625,66196436616743308373516302),(640,1026942225773822109),(642,125359158263965),(643,6936818032816577257612),(645,30226503095050560717709341),(646,1540278906819895321),(647,193519348686880),(648,3394561215127013769238),(649,827014676889565655717609332750),(650,409871001766641678),(651,12765628834200420605963),(652,86441406191725022686732313),(653,73753440960891749064360109),(654,409871548636438542),(659,193520221225040),(660,193520221224992),(661,193520221159456),(662,193519952724000),(663,837756402579406875),(666,194620672491619),(667,194621209362531),(668,194621209395299),(670,15705358563),(671,16242229475),(672,16242262243),(686,59485062437019639940397353020015870024),(687,8966144560948835704986),(693,1504264403250921486),(700,1612345298024587305),(703,13282160193960348811304),(704,15436406921),(707,32989308600346),(713,127008761389254),(714,130305953980587),(718,113254932553775),(723,32947139713123221101887532),(724,1639371844329504812),(727,73146432067093004011937881),(737,118210050842790),(738,4026990623),(741,2069053383298060412922936460328966),(745,62128313008160),(746,932341891634348191),(749,16309305563),(756,1675403390463148084),(757,133605831139511),(759,120410617389210),(768,481918149437308975),(772,129207784661199),(775,1053962721878794287),(776,1103503417291456666),(777,1058470172078719165),(779,126454441230369),(780,1751936541212622854),(781,120407261962393),(782,1769950939722104838),(783,1787965338231586822),(784,14315123789751604543522),(785,277330306866150144393750085666),(786,1823994135250550790),(787,1842008533760032774),(788,15089887040847405711394),(789,3449143),(790,4169432579003828797472),(791,6174670880),(792,3547451),(793,133605428519071),(794,100616455241817),(796,129361814882669232803545114),(797,3318031),(798,193520221216800),(799,335),(800,64987511112381206024683534),(801,1040449725382910154),(802,193519885615136),(803,14462634693044667080710),(805,4169360520860974448654),(806,3514649),(808,5821299172063615574813113483239450),(809,3514653),(810,62128313196576),(811,409860003831472142),(815,87421510402081),(816,3547423),(817,14499591230488700059682),(818,2211005499581924213504224828604426),(819,14794739135668052885538),(820,14499591248083033849922),(821,3187043),(822,1026941125255561375),(823,3186983),(826,932347937874485393),(827,3186987),(828,133605361270971),(829,55497419007054343473973257905663180870),(831,4169432583403485913120),(834,463901001343385614),(836,486447589735653418),(837,1035948325248549047),(838,968374535870169230),(839,963869287847886934),(840,14206428078128464511811598),(841,2892087),(843,1099011915513651410),(845,195611453197918226425913270294),(846,3547447),(847,3383611),(848,3416379),(849,8523413693780991590574),(850,716157013416132753),(851,1094503366741582007),(852,247606446115881701997610811420),(854,16443400371),(857,932341340804661275),(859,3547457),(860,3187015),(861,15052993573043837698114),(862,14647165200672710262850),(863,87421711753358),(864,3318099),(865,14942313105852063088706),(866,15052993570294320398402),(867,3318109),(869,1441214006924009504),(870,810742502202261534),(871,96218407903247),(872,12618090910408166268998),(875,10551893412126692425745),(877,1616854393935183942),(878,3481935),(879,3514703),(881,127008761110697),(883,1094495670428696791),(884,10551929453568162258970),(886,3383639),(887,27506309415048039130251290),(888,3449175),(889,827009236169709322316370542671),(890,3514711),(892,3383643),(893,1292583126337929242),(896,3514715),(897,247616118703174372530829410332),(898,391851652568793113),(899,1441184319908610073),(900,396364600662482975),(904,1269849),(905,963872580207853600),(907,7859258829188887683222),(908,67133518563449852033142546417290903586),(910,1693410638590050357),(911,3837319114888812216342),(912,128658095923411),(913,8707921672962785788108),(914,2941275),(916,12765628834200420999194),(918,12550791341),(919,3416427),(920,3481963),(922,96218006151313),(925,1441184320109936669),(928,522474737285857312),(929,517946946456313882),(930,963870386419859479),(931,1657386792527913040),(932,1589833896957722674),(933,3416435),(934,3449203),(935,102815008759950),(936,522468140215894048),(941,259998541189180248672323338274),(943,11438017253681453203506),(944,968370137823649937),(948,120410080772283),(949,1053945129088696474),(950,128657021952174),(951,207261968826400),(952,1040455771018895529),(953,133605160050847),(954,127008761372879),(955,424),(956,4243215057748501389391),(957,83572548304929),(959,6752183897313234911246),(960,86871082672158),(962,1585329197416046624),(967,117570471175457090184601610),(972,113647513365766309310562358),(975,85772107784216),(992,1094477526070542493),(993,199018853261347),(998,601708682971479263127449272524),(1007,8966104026902922125513),(1015,83016886444082),(1020,963141229284199191599240175638),(1025,2292159898610926742703633380810786),(1033,1058448728716075162),(1035,824246703410585742),(1036,1558295504352665629),(1037,1040455773099507878),(1038,932333094467453073),(1039,416),(1040,1058448728514576535),(1041,14905419600110645796898),(1042,34155954825249611701420046),(1047,432),(1057,117660227149882),(1074,73450877604221746274427030),(1082,353),(1083,1666464917665529957),(1085,113259361976353),(1109,1094495120471548102),(1111,127008023109787),(1112,1504246261309063238),(1113,1504264403250921542),(1114,119856431841313),(1115,196819561537571),(1116,125359158403281),(1117,119857371365409),(1118,113813010628689),(1119,1058466322848489614),(1120,63779258556504),(1121,120960977592525),(1122,128653464518689),(1123,11142342353119804121105),(1124,11437373169657520111647),(1125,3383655),(1126,1058459725644046478),(1127,3383583),(1128,2629919),(1129,270246216292581401),(1130,118761685926041),(1131,102816283074587),(1132,126454038577241),(1133,4026925088),(1134,10201464921),(1135,10551947470165694996502),(1136,12617998487),(1137,932357836364963985),(1138,120410684514446),(1139,194067560792096),(1140,3449209),(1141,2941215),(1142,2066251526631850197006),(1143,4169428079802247929888),(1144,3088753),(1145,1058459725644292241),(1146,1058466873409683663),(1147,1094503917638443206),(1148,1040450275608510671),(1149,1026940026482163865),(1150,3383599),(1151,96722109187342873920225336),(1152,3088737),(1153,102816485294234),(1154,193519952723999),(1155,5906235424),(1156,1693417239149863000),(1157,3837386686476415598630),(1158,2892063),(1159,1026937277300465809),(1160,428),(1161,1094503917571063974),(1162,1094503917638443174),(1163,17594266599438),(1164,1053944579131490446),(1165,128653061865505),(1166,3959816221),(1167,175925887426585),(1168,119860592590929),(1169,12617998506),(1170,16926990787607296603275286),(1171,7785349176),(1172,8412692695292820635790),(1173,3481959),(1174,517972787932479526),(1175,819754099772031033),(1176,121510733004833),(1177,1094495670428688586),(1178,6973711533054328791094),(1179,8523422700980246069390),(1180,986403779665871002),(1181,11806970149549589790752),(1182,62129319837744),(1183,11142315338119512449038),(1184,1094501717473943702),(1185,86871888756769),(1186,7969961801733878521992),(1187,1058448728514674830),(1188,269902968788123804504984715298),(1189,11142297321521979711530),(1190,32989308665882),(1191,747786512751789650465547075598),(1192,515045622238861879591110434838),(1193,119857237327965),(1194,85769423659067),(1195,1053944570674798635),(1196,114363101986887),(1197,10738720910),(1198,303),(1199,1040455772025569327),(1200,1035927981598785678),(1201,8486434619096563007647),(1202,508955691529404448),(1203,1855545174252716064),(1204,1441184319573041169),(1205,170427993702438),(1206,8634058129426230091926),(1207,8375664084311025746090),(1208,411077715929231053555777641852316439298054),(1209,4026990624),(1210,2629947),(1211,1044962122311065775),(1212,2213825479221526577166),(1213,102816283861146),(1214,120409073991837),(1215,932341340871843994),(1216,8966176092744169758924),(1217,3514721),(1218,2892097),(1219,2744623),(1220,1558330689328922698),(1221,86322065391674),(1222,420),(1223,120410416455834),(1224,118210050654367),(1225,3481903),(1226,113260301525022),(1227,1058449279075868826),(1228,101716571013289),(1229,3691380761),(1230,12550774954),(1231,3383607),(1232,986403777719517217),(1233,3209985700644386029599),(1234,60149335686491133622616095),(1235,26599578080272879938953242),(1236,100616455323807),(1237,2547999),(1238,120409074057373),(1239,61146779980865764650456421484267634754),(1240,463901001410535438),(1241,3547439),(1242,12064621012759039246370),(1243,960671695881713977011655163933),(1244,1040432131183337622),(1245,125359158419656),(1246,117659958714422),(1247,2892119),(1248,3514655),(1249,14315123807345938333762),(1250,103366643802285),(1251,129207784300717),(1252,102815075917977),(1253,100615985537169),(1254,16309330098),(1255,414379548256632861),(1256,986391133402873998),(1257,842269349196808334),(1258,120411020517526),(1259,932341340804694166),(1260,1094504467595583658),(1261,14315123792500383612962),(1262,3383631),(1263,134155183431741),(1264,120407194804366),(1265,32039412254177977467789318),(1266,3416411),(1267,1094503917571162290),(1268,968388282987126926),(1269,1044962121573015718),(1270,50033148035101),(1271,119857237147681),(1272,1441214007192518703),(1273,1089973374874959933),(1274,1612350795918393382),(1275,2066251526631850164238),(1276,8966144560948835467414),(1277,8633787858466026315806),(1278,8080642281020750913695),(1279,2213875027614258954266),(1280,66196252509633430609363084),(1281,15369650290),(1282,23878056036510077672480790),(1283,14430150809),(1284,102816686727318),(1285,102816686727321),(1286,3481969),(1287,124807925784691),(1288,129206173802669),(1289,1044962122311000233),(1290,936862535235526815),(1291,1441182670238515217),(1292,13825605713),(1293,85772108242972),(1294,716158662750707862),(1295,968361341596418201),(1296,1053962723422486682),(1297,7600842272125008134288),(1298,103366643867802),(1299,8486484158686758821927),(1300,119856968712281),(1301,3039543),(1302,103366643761203),(1303,11437828105237896192038),(1304,87971601817750),(1305,6980042808),(1306,1058456975590146147),(1307,102816753819802),(1308,11031603344631304355874),(1309,1666447868322136114),(1310,2028404386284037923462673126735878),(1312,264949393987766175309473579014),(1313,1693416687716180024),(1314,6862832853051513225232),(1315,11142315338119445266446),(1316,7933005263191676231825),(1317,255045873673483133110347685898),(1318,1053962173465280654),(1319,8670987648019868377263),(1320,981886983817895994),(1321,247614002861602096447494873094),(1322,118207567044679),(1323,87421509361679),(1324,13208332681418425950255),(1325,708163969013839053447290413078),(1326,1058466322848465038),(1327,1058448728716075159),(1328,12322906976431257542726),(1329,12322906976431257542670),(1330,118208238706845),(1331,1585314902959194137),(1333,63779392602162),(1334,1058448728581857422),(1335,125908511481958),(1336,1094501167718318230),(1337,13651108582383788974135),(1338,1026941125658230984),(1339,10469900321),(1340,129207382008015),(1341,1053962723153674399),(1342,4169360520860035047456),(1343,103366643630231),(1344,120960977617083),(1345,1026941125658214554),(1346,7600864798369817772176),(1347,96218677321870),(1348,11585073225236054728730),(1349,109411771653779054783848495),(1350,788222854663643278),(1351,8634112154473641828406),(1352,986391134678106271),(1353,102816283877533),(1354,26391433527334),(1355,58830449360938),(1356,62128581705807),(1357,34458075595187426402336840),(1358,1058466323049865370),(1359,11678122033),(1360,9664077871),(1361,1396146124410445865),(1362,14765744330),(1363,972895730905194646),(1364,1094495120404332698),(1365,3449191),(1366,8412692696942356586638),(1367,8412710711340798935190),(1368,8412710711340798976150),(1369,1657386792527913008),(1370,846779544954421390),(1371,1657386792527913007),(1372,1693417237404647449),(1373,65289410557456870878118033),(1374,7018312956572696246439134701535258),(1375,11437499272096421175334),(1376,1035928531555958934),(1377,113260167397464),(1378,8634058098081557733406),(1379,1035928531287408799),(1380,15533252941954410799142),(1381,1094477526070509718),(1382,247616118444883924500302872582),(1383,990912328639144093),(1384,247615514018881117783834509318),(1385,1585329197147226129),(1386,1094495120471548054),(1387,129207314784410),(1388,1058466322915647686),(1389,118211594494102),(1390,2028436574840827119644608366379039),(1391,409875946682949654),(1392,120410617782426),(1393,1288077324264357913),(1394,846816880043695580120248672326),(1395,990895282853224588),(1396,2028466291749516060052333485178886),(1397,6174736416),(1398,3246987288378746650656),(1399,1441251946517626912),(1400,2028456387322359838346025126608906),(1401,8523422704279586791623),(1402,3246987262537337356310),(1403,986391685037965471),(1404,7505387856700126030729720984199195),(1405,1040428282691272873),(1406,3394610785512663023642),(1407,856725236208822013031818412063),(1408,13355929156955920621615),(1409,10551803340134145040406),(1410,69823878784447326914666650),(1411,123616539322239865447612450),(1412,68916704768358342830153928),(1413,1040449725517127830),(1414,1094490172064940138),(1415,62126098341920),(1416,12765556771658043711519),(1417,3652689537967054733318),(1418,129207784661197),(1419,129207784562893),(1420,936862535235395729),(1421,788217356233130129),(1422,932332544308986001),(1423,2332724718724998253256490438705158),(1424,100615380738099),(1425,120960976576539),(1426,120410952958111),(1427,102815746965565),(1428,17594266632214),(1429,26296202859679909463449626),(1430,1657386792527921231),(1431,32438948806682),(1432,14362542169),(1433,133605830860978),(1434,1094503916765667511),(1435,15089945614031377539106),(1436,30790016974870),(1437,47832447205401),(1438,409860003831472150),(1439,14942159963120948469775),(1440,1044962121573064870),(1441,175934544412704),(1442,1035946125889749142),(1443,819741997626818590),(1444,1585350637892862031),(1445,157792602619936),(1446,68914675383287264176119945),(1447,1657386792527716399),(1448,86871619870750),(1449,1094498968963571890),(1450,8782530966338077492384473463119886),(1451,289712427268365160154757873716),(1452,1612350795918622790),(1453,8486322008206566809616),(1454,1914091969341636678),(1455,1058460275534569670),(1457,12765561280205473407007),(1458,7933054830278254051511),(1459,1040432681274695830),(1460,1094503917570941109),(1461,11437373169657520209951),(1462,100615985512590),(1463,73752592536779443454320793),(1464,118761685475478),(1465,133605831139515),(1466,252563344724350999822212349958),(1467,118761684885527),(1468,901329760518984575619112189995),(1469,932345739924988058),(1470,128107534688406),(1471,827042477460455760500823244872),(1472,33853944681719847509622818),(1473,193138595101796550231355113478),(1474,972895731106177177),(1475,1666456664415027250),(1476,1089954680358510679),(1477,175925887434777),(1478,1040450275608436886),(1479,8523422703179806228630),(1480,127008761258150),(1481,118761685827735),(1482,14497276102),(1483,4206317070399367184467),(1484,103375480398456633684475911),(1485,71032915316044996990574763),(1486,1094504467595583690),(1487,121508585685146),(1488,8043618172539943247899),(1489,133605831139541),(1490,1504253408134668358),(1491,1012735900393213761054998544407),(1492,986375740105891990),(1493,916177787583101432530488442964),(1494,981870488190181403),(1495,6899884020519520125071),(1496,133605428519069),(1497,120960977182803),(1498,1630361895557636173),(1499,8560329705972183711912),(1501,124807254859944),(1502,16376553698),(1503,13577839586018541125680),(1504,927827290380279867),(1505,7748434238013682426006),(1506,101167351980187),(1507,133605831172279),(1508,127008090284233),(1509,120960977158219),(1510,100066161795102),(1511,10604380193),(1512,247605539200129040543652315146),(1513,63779392733266),(1514,111229698818183583326920775),(1515,102816619479190),(1516,7600878300365559554063),(1517,1094478076094898330),(1518,986391685037899935),(1519,13097638680886774136866),(1520,932332544577454225),(1521,1044962122311327951),(1522,995415926386376732),(1523,8670996655769617293516),(1524,981870490338172944),(1525,10551929453568162258958),(1526,3506207),(1527,8412701696994047139994),(1528,127008090284239),(1529,1094478076094898333),(1530,8080367507011749019670),(1531,1062970472500002995),(1532,6789108968389319205000),(1533,93696068076206599713513494),(1534,13208386729564038815782),(1535,8670996655768945770638),(1536,7870322672225898957079418149060642),(1537,123314123359377918959812633),(1538,103916399558768),(1539,127006881923177),(1540,133605160050871),(1541,968376734893449369),(1542,108202698242195238399959087),(1543,86441553801713007995387935),(1544,96768767614991),(1545,133603213525146),(1546,100616052662429),(1547,8670987648569691291822),(1548,544759813907237043329574289551),(1549,133602945056927),(1550,4219253764885110406635521900691482),(1551,12323478933583866413070),(1552,13355924648406880313355),(1553,127008760987814),(1554,133603280773277),(1555,101167351988383),(1556,1441254696504721440),(1557,1089997561312190569),(1558,13355924648408021327914),(1559,129205234262191),(1560,62871780364736984255660168),(1561,69519064483545852848431127),(1562,968375087236792473),(1563,1950091627960090650),(1564,188022327492678),(1565,176477790986272),(1566,1693417239149862968),(1567,1099011914909573335),(1568,123615100178952994213257226),(1569,120410080764061),(1571,2213861508018545573910),(1572,968374535332282392),(1573,120410617364555),(1574,118209849516210),(1575,11437499272096421175318),(1576,102816485359770),(1577,113259898961952),(1578,71946777681974904163101240706308759581),(1579,8486430115490425069607),(1580,8634004010904221769771),(1581,8486484121854260568154),(1582,96768164479022),(1583,8633913996085943459883),(1584,1089954680358535200),(1585,481918149437284378),(1586,1288072926217846801),(1587,1035926881885814886),(1588,1035927977369919527),(1589,65889888668765151050661916),(1590,15975272211790069760031),(1591,1441214007192444960),(1592,128653330300961),(1593,16442392632),(1594,8080520668986196836500),(1595,188030850195478),(1596,14094090329),(1597,102264782405689),(1598,12322888959833724805134),(1599,8966176092743230144678),(1600,3691380768),(1601,21475328025),(1602,421967084667289578646179748031015021772834),(1603,12550856861),(1604,413),(1605,11585037196439035723823),(1606,16308986013),(1607,846779545021571226),(1608,193528609767455),(1609,269902968788123807254300688418),(1610,1693410639932227617),(1611,13873626945170107203636),(1612,12282282041),(1613,517972787932512298),(1614,289712427748052570811331387426),(1615,3394610784961363705887),(1616,2312459641490674747247342876098591),(1617,247607957051781782249547227151),(1618,747805852612901954708832616486),(1619,1058466322915647503),(1620,100066027577372),(1621,8670956117324985655441),(1622,127008761110703),(1623,133605428519099),(1624,3758489632),(1625,411078048925814595148352666896638757109794),(1626,8634008573885262643345),(1627,767611684168065468537604784168),(1628,70730683775565250262589585),(1629,11584825526706189361181),(1630,3288653839),(1631,1441182120080048145),(1632,247606446115877198397983440924),(1633,108202661326189092844003375),(1634,1115127104275570395223909618900013957127421958),(1635,1058442131310518414),(1636,12215058489),(1637,63777580441625),(1638,10551893420373096783894),(1639,118210050850999),(1640,824254950418817166),(1641,62126433886240),(1642,34458555287103332944461856),(1643,32039965665507388009037830),(1645,123616354679158742280585245),(1646,73146838206245638688153714),(1647,100065222270992),(1648,1643850150155730950),(1649,62129319903288),(1650,1040455770481967273),(1651,15052993575241854238749),(1652,1441182670641168413),(1653,14351922710003631538191),(1654,25233760344),(1655,927827295346589784),(1656,130872972157180921396854798),(1657,8043744286519219970071),(1658,409845160357371918),(1659,8117346603139205382289),(1660,990894733097410713),(1661,8043618185727237677083),(1662,66498483964537087903039633),(1663,289708194589033360018655952924),(1664,16949685320931284633034605010952142854),(1665,10470162465),(1666,206715166056503),(1667,1585329197147217937),(1668,990890335050899596),(1669,8117288054694580789388),(1670,113261912113209),(1671,93468018745393),(1672,113260167282721),(1673,539769061058762446553242501160),(1674,33853022344527157685223464),(1675,7674566190327541407759),(1676,48384350666774),(1677,65288783422209257534333078),(1678,8043708259925788049435),(1679,963869287847886937),(1680,108203104088588605979025455),(1681,13872987473606244515896),(1682,7600896314764337471503),(1683,1053944574902657067),(1684,1288061931101593622),(1685,10201464865),(1686,10604445729),(1687,10551893412126692392977),(1688,98967590600816),(1689,1035941171509780551),(1690,113259898937422),(1691,15052993573043099418649),(1692,83572548116496),(1693,810742502202146832),(1694,102264782659642),(1696,86871620321313),(1697,127005942538286),(1698,85772108431393),(1699,127005874397230),(1700,11806956639300933353504),(1701,104576031409769848825667615),(1702,1040455773166624918),(1703,8966158069548157657238),(1704,599232802376341099175820443793),(1705,1040450275608486038),(1706,1855545174051389472),(1707,1585317101915709472),(1708,134156257820765),(1710,117657945636953),(1711,85771571306524),(1712,120408805474463),(1713,14362214489),(1714,10551803340134145040398),(1715,50582836731921),(1716,1360149213027319846),(1717,134155184078957),(1718,508955691529273361),(1719,411078048925822023393198867443441444667426),(1720,1040451924875927702),(1721,102815008759953),(1722,184174372323360),(1723,116010759012502),(1724,842260552030011537),(1725,102815075917981),(1726,102266795671609),(1727,8782530966338483356790589680271374),(1728,16241279009),(1729,6174728272),(1730,37887480728195765903539943364824760456),(1731,287),(1732,17044175241230),(1733,133053121708089),(1734,481917599077490714),(1735,8928949298636335759388),(1736,1089998117309136985),(1737,12214730809),(1738,1053962723153895575),(1739,101167352111254),(1740,12282355879),(1741,8929246551607455588502),(1742,1040455772025577647),(1743,824258249557745814),(1744,15827824379233628250182),(1745,12765664862997775466522),(1746,837732760126152755),(1747,27506087995559712257204238),(1748,8707921672962785812686),(1749,371),(1751,62129386946608),(1752,127558851780647),(1753,1932092074401251350),(1754,127558852329543),(1755,981886980864598043),(1756,517946396431958042),(1757,7018293144695921571928420030791706),(1758,86444911428887246354432014),(1759,463919145969901590),(1760,1094503914618085530),(1761,833266547921461360),(1763,792375319070627035314632597536),(1764,1058448728514699406),(1765,111230104664568153537904688),(1766,15975528947754618576910),(1767,12322780866295170981919),(1768,91268995489841),(1769,15369732284),(1770,7505090787060779112545627602010162),(1771,1062978719843836079),(1772,1094501715326394523),(1773,8412557572458243481754),(1774,1540278906014588953),(1775,113811198836895),(1777,343),(1778,936862535235526801),(1779,1540347076943732806),(1780,1094501717474140343),(1781,1932061834408574990),(1782,7932928700348474990728),(1783,7969961800084342579336),(1784,68916704736807853516595336),(1785,927828392173494287),(1786,12618036865563303231567),(1787,1040432681274695833),(1788,644071375254183978),(1789,8486322015906839584791),(1790,102260017848378),(1791,95667175784480),(1792,86871619608606),(1793,968374537144442910),(1794,86871888494625),(1795,1657386792527724591),(1797,123314123350373469155549250),(1798,3800385095994014294027),(1799,133606435250331),(1800,8634112156672665083962),(1801,5839126560),(1802,91277847448039477437923375),(1803,14026473504),(1804,14905446625006609326090),(1805,193528878260256),(1806,108203104115611853010690095),(1807,86871083188257),(1808,63228495937586),(1809,30225580672271335360290833),(1810,6899847980174004314144),(1811,95667175751712),(1812,62128312811545),(1813,10604118049),(1814,100617260753046),(1815,1860035030454779974),(1816,129207314800791),(1818,62126165450784),(1820,62127776063520),(1823,134706483388570),(1824,127008761127078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c39e85af1c0d 0x22a421a8c890c5e 0x3dc3ce83a10b06 0x241a07bc8271b02) (w 0x36041d0c4351ada 0x162645484fd8f3a 0x3dc2c480c31635 0x16be39a80f68b13)) (q (w 0x20f4355c2e51961 0x1e744548273019e 0x1b866c089f31462 0x3dc39ac119132d) (w 0x1ef42d783230dc2 0x62427e45898b12 0x1cd42c488a913e6 0x38a22c4c32301ee))) (q (q (w 0x360448345af897e 0x10741b887088dc3 0x108421a879d00c2 0x1b8607b8d910dc2) (w 0x21cc39ac4af0ca9 0x174a370cd810dc2 0x20f42578df705ba 0x1fdc6c088a90dc2)) (q (w 0x1e722c4c0f70b12 0x2fc447d88f30742 0x22046c088a9113a 0x4ba370c0f70b12) (w 0x63404f80c716e2 0x12a42768c2f13e6 0xe8432a862f0f3a 0x220437088730852)))) (q (q (q (w 0x3dc6c083230b12 0x36042d7412f9152 0x4be454812f0f7a 0x15cc173835d1901) (w 0x32243ae889b101e 0x203c1a1835c8743 0xfa44a4435d9136 0x16ec2df82f30b13)) (q (w 0xc9c192835d06a2 0x21422d7c89b101e 0x3dc2b985af185e 0x1cf43ae83230b06) (w 0x22a46c08c890d5e 0x204a2d7c12f1146 0x1b8607b80910232 0x346421083711429))) (q (q (w 0x2ac6c080f7120e 0x30c06888811712 0x13cc6c7827e8eaf 0x2bac0c0888d0f3a) (w 0x2e243ab88731b2a 0x1ef408c80d11102 0x360407b80c30dc2 0x1d5e07c8b288dc3)) (q (w 0x9740488b43062d 0x1abc07c803d04ae 0x3dc6448b29122e 0x16d42c743178156) (w 0x13b41dd88a90c5e 0x3fc4468a8109d6 0xc8c19e88db0fb6 0x1ddc594873114fe))))) (q (q (q (q (w 0x229c055808f0126 0x1b843fb831703ee 0x24452f43179b02 0xb2218bc0f7062e) (w 0x52c3fb46e185d6 0x325a3cec0ab0186 0x88c192862103ba 0x2634640897311d2)) (q (w 0x1d4e3a9889b101e 0xd7414382f31961 0xc944748c2b0742 0x161c4c68b2f064e) (w 0xe8645488a31136 0x3372267c4cf1161 0xac44dc482785f2 0x22b60be89ec913b))) (q (q (w 0x6245c48a651101 0x14c31348f387d6 0x1ddc36e8a63009a 0x1ddc36e8a611c16) (w 0xe344fa88a29293 0x21cc4c68aab1102 0x18bc23684f11292 0x218c44d8d81120e)) (q (w 0x29342578371101e 0x21cc2668259035a 0x23cc3fb88a71292 0x11b427884f30fb6) (w 0x226c6c089070c5e 0x18407b880f10c6 0x203c453894910e6 0x11b407b889b10c6)))) (q (q (q (w 0x1f6c47987f709e2 0x3604483862f09e6 0x161c09783a09293 0x29b40fb88510212) (w 0x3dc6c0806104ae 0x4242d785868743 0x3dc0fb821310a2 0x524268856a8b5f)) (q (w 0x21cc2d78257007a 0x23cc3fb89490742 0x27043bb86dd01ee 0x13cc3ed89071222) (w 0xe8627e8d810c5e 0x2cb2129c1f704a5 0x168c5d28bb50aae 0x101c3ce84a489fb))) (q (q (w 0x36042c2855b06e2 0x21443fc87f6880f 0x129405583170196 0x270c20388b306e2) (w 0x228c61584fd165a 0x2aac44d8863101e 0x1b74644873d131a 0x24444e087770e62)) (q (w 0x12ec317846d0952 0x12fc3de84af1102 0x9a2203cd81120e 0x15ac35c8cbd0ea6) (w 0x1b7444d880f16fe 0x241c25d84af0eee 0xb9c6448d8112ce 0x13f61dd8aa484d3)))))) (q (q (q (q (q (w 0x1554656883d04d2 0x18bc27680f7080e 0xe8444688a70a82 0xbbc67442699b02) (w 0x168c3618703033a 0x30ac2dc826d04e2 0x9a443987751b96 0x203c25784bb1102)) (q (w 0x1cf4357889b10c6 0x241c317846d1912 0x229c2a083a11b02 0x25cc6a48d8a84d3) (w 0x218c4d788a3025e 0x1cf43578d811136 0x9a425d85831912 0x3604483862f08da))) (q (q (w 0x3346cb412f9152 0x3204658883d05ba 0x2204097825d01ee 0x241c25f87bd095e) (w 0x282441e412f9b02 0x360465882dd1902 0x7c0114269862e 0x13e42348490803f)) (q (w 0x2ac0668b3d1102 0x1b1c3fb802316ce 0x20f43de819d07d6 0xc9c64082f505e6) (w 0x9a442889f30652 0x226c4078aeb07ce 0x4bc4c686f101ee 0x32c416e88db054a)))) (q (q (q (w 0x33444042699b02 0x147c6c08c61095e 0x365c1348317825e 0x360465882dd01ee) (w 0x9a4640883c84d3 0x174c45442699b02 0x209c3de84bf0743 0x3dc00f82dd0e5a)) (q (w 0xe7c31143eb9b02 0x31e42ff84078ba6 0x8c2aa81c91aee 0x13e418b83a089f3) (w 0x203c1a68223064a 0x26344748d8101ee 0x9a40978c890d5e 0xb7400f431790a2))) (q (q (w 0x7e07b83eb062e 0x16dc38e85b706b9 0x20f4173834d1152 0x26344748d81003e) (w 0x9a40978c890d5e 0x7bc0f1856c803f 0x4be11a896e81ef 0x2ca44b983031671)) (q (w 0x9a62f98972846b 0x954169812f0631 0x724720412f8392 0x13a41dd8af8862f) (w 0x3e42f785030882 0x16cc67085a886bb 0x2a54014800f044e 0x20bc4d98bfd0496))))) (q (q (q (q (w 0x2a5c1f287771256 0x18fc53043a18a66 0x13e6489801e87d7 0x12b429283bd1161) (w 0x1b7c1bc8dbf092a 0x13622abc9110dea 0x10322c2c8b10a46 0x1354568805506f6)) (q (w 0x12b429284ab0a42 0x16be6008abe8a43 0x1b1e27784f11385 0x155a38ec5211be9) (w 0x14942448c7d00aa 0x1b7c37a87010e3a 0x133c29344899222 0xf0415583bc899f))) (q (q (w 0x270c3358ceb081e 0x24ac26784250846 0x112448887771306 0x9fa155c3790886) (w 0x34b43cf8557821a 0xaaa38ec1630756 0x1c743d289110dbe 0xaae3d987ab0f46)) (q (w 0xaac396ca650f5d 0xaae0b18d2d0f3e 0x1c743d284890e59 0x1e7c3d987a30556) (w 0x1e7a155c1631a5a 0x12260b18d2d14ca 0x149e27884230a4d 0x1c76027856b0f75)))) (q (q (q (w 0x2ba438e85570f49 0xdec24383bd0a4e 0x58c3d987a306e6 0x9426c437b9a5a) (w 0xf0c458840f0a46 0x14945cc80de877b 0xf0e45884250846 0x1ee45ce86030d2d)) (q (w 0xef41e183bb0782 0x1b7c37a870106f6 0x1e8c64489110e16 0x11041d5879f0f66) (w 0x112400f82ab0f6e 0x1242155c4890f5e 0x1b7c37a87010a42 0x56c3d780ab1222))) (q (q (w 0x1e943d987a314ca 0x434696816304fe 0xeac3cf82ab1a5a 0x1eb40868be08557) (w 0xeac696879f0556 0x56c04985ee8557 0x1e7c696811102c6 0x7a1bdc2ab0f62)) (q (w 0x2c8c53543bd96a6 0x2a121e1c2851b72 0x2cc41d4487953a 0x2fa429444898f76) (w 0x764124452195a6 0x196c31581af1192 0x7a2abc65d1326 0x17b400f45e18bc2))))))) (q (q (q (q (q (q (w 0x180e50c8c7c8bdb 0x58238ec0b91651 0x37ac488472d80ba 0x1e76609801e8ea7) (w 0x17723cfca71003d 0x1e8e14d83671c7e 0x14a20b8c171122d 0x1e0465847a598f2)) (q (w 0x236a3d7cbcd0f03 0x1ec642789551c0a 0x109c2df83491465 0xd26644873d0af6) (w 0xdea213c0570ea5 0x2d6442547b38166 0x12443847b9909e 0x1ef64ec801e8093))) (q (q (w 0x7a22ec45d003d 0xa4c00f428f851e 0x17762ee801e8527 0x7a2efc5df003d) (w 0xa6c00f453b8a76 0x15062e085408537 0x7a2ecc5d9003d 0x115c00f4125824a)) (q (w 0x118e231801e88af 0x7a230c461003d 0x170414e45d78bae 0xa6614c801e853b) (w 0x14fa3edcaa9003d 0x2b2c00f453f8b82 0x1fe6586801e8fef 0x7a407cba3003d)))) (q (q (q (w 0x2e7400f482791ee 0x2146455801e907b 0x7a431cbbd003d 0x19e400f48739812) (w 0x1f7e3ef801e8cf3 0x7a440cbb1003d 0x30fc00f40a38146 0x146e28d801e911b)) (q (w 0x7a44dcb33003d 0x27e400f43a98752 0x229e59a801e9147 0x7a00bc017003d) (w 0x32bc00f48a996d2 0x11e62e084789157 0x7a479cd4f003d 0x17ac00f46978d2e))) (q (q (w 0x23de5e3801e8bd7 0x7a26bc4d7003d 0xd9c00f455f8abe 0x244e612801e86cf) (w 0x7a499c933003d 0x1f3400f494997e6 0x2766564801e8f9b 0x7a3b9c773003d)) (q (w 0x17046a846338c66 0xad62e082b493e7 0x7a48ac915003d 0x170455e49f997b6) (w 0xb3e167801e9413 0x7a50ac5c11ba9 0x219400f4297852e 0x27364e6801e90cb))))) (q (q (q (q (w 0x7a518cde9003d 0x1b9c00f4a3f991a 0x1a9e353801e8dcf 0x7a52fcb73003d) (w 0x383c00f47c18f82 0x25064a0801e94c7 0x21da4c0c981003d 0x17046cd48778b82)) (q (w 0x29a66e0801e8b83 0x7a536cad5003d 0x376400f445388a6 0x176e2ed801e94e3) (w 0x7a542cc1b003d 0x279c00f4aa998fe 0x7e3d1801e93cf 0x28023d1c955109d))) (q (q (w 0x8046b44955831a 0x2806422888b1112 0x24da55ec10d1a05 0x14cc6164ac980c6) (w 0x2b5622e8a209597 0x58c57cc2e712e5 0x2c3649183231322 0x307a57cc32315f1)) (q (w 0x21bc01e84a706e2 0x5844eb89110dbe 0x27f4444811901a2 0xc6a4fecb0d0426) (w 0x27f457cc09915f2 0x27f608c899102c6 0x11fc09682bb0151 0x2a6250809b01ca)))) (q (q (q (w 0xc6a072c2e512e5 0x1abc61440a98152 0x9444b582e7133e 0xa6c2a08567035a) (w 0x2be45a280a904fa 0x160c4c8816313ae 0x464068816113fa 0x26440b18af88153)) (q (w 0xb9c519412d8232 0x4b42b884a10952 0x2f5a054c0d10152 0x5840108295175e) (w 0x2a608c80a901a2 0x32c2096c11b171d 0x14cc0e842bb9992 0x21b443781d18eee))) (q (q (w 0x1a2462d858c88ff 0x33ca344c7770e62 0x1b424fec0ab1372 0x13cc257863d137e) (w 0x2134496884a937f 0x322c1568a6a95f3 0x2c3641786310506 0x1e2591c57317f9)) (q (w 0x28060d681c91402 0x21344258d211051 0x200e21888029667 0x13b45754b3589de) (w 0xaae0c182aa9687 0x241c57583251669 0x210259accb112e6 0x2ce25a9c84f0caa)))))) (q (q (q (q (q (w 0x1eec41d82e5050a 0x2da61428d8c96c3 0x33245b8c5d31075 0xda61b1836896e7) (w 0x236a5c4c6551075 0xbbc40186290662 0x10c467385d305e6 0x1fec419852d1076)) (q (w 0x1f1427a84a91056 0x186c3d34b8f90ea 0x58c0b481770fc2 0x1f142798831171e) (w 0x1f140be8aea82ef 0x1f820bbc4a902ee 0x378c06c4b8f8042 0x45c04681349733))) (q (q (w 0x5dc567833d02ee 0x12a43d3816d1686 0x2bac2768cf8959f 0x5cc5a1c1770952) (w 0xa46d14acf959e 0x18640838149173b 0x241c57583970d8e 0x1c044e08b99016e)) (q (w 0x2b940b98ba39222 0x20cc05f89110dea 0x1f84254882b0ff6 0xd45734baf9062) (w 0x24d441d8d070f0e 0x260c0b98aeb09da 0x20d45d788fb1222 0x20c43f081770952)))) (q (q (q (w 0x5b42548b72975f 0x1f845678baf0f4e 0x14c43ba80be959f 0x1b142348bd30706) (w 0xc9c33186290d92 0x16dc41b882d069e 0x20cc41d88c10826 0x1abc414882b0ff6)) (q (w 0x244437a8c890e16 0xe7c2548aeb07ce 0x23062f982f305de 0x200c3628071069d) (w 0x17e42f2883b0862 0x2dc417782f31182 0x20a441587fb1066 0xf9c644875d0d5e))) (q (q (w 0x32c25b8c4a915d6 0x17cc3628327160e 0x9a62f285e704d2 0x1c2c0b98b711209) (w 0x2b3c3f084a91912 0x9e402e8258920b 0xadc17d4b07838a 0xbee2f185fa856f)) (q (w 0x1f8a5b8c17d0f8d 0x17ea5b9c8c9157e 0x109a3b7c2e70ede 0x1f820b3c16701fe) (w 0x2ebe41488310cae 0xdea5d8c4af19c5 0x6d45204bb98306 0x2f1e0be87d4977b))))) (q (q (q (q (w 0x242429885e31119 0x1f341b8883716b2 0x1e623e6c83510a2 0x1f344c088fb1992) (w 0x20d427d84ff1076 0x1c34474870b1196 0x13fe11284ed0a52 0xef41b380911145)) (q (w 0x20423e6c8350f33 0xecc01e8bd91232 0xf3c1e9882d10ca 0xdc41d3847d06de) (w 0x1f842538a6d0bbe 0x22ac08d808f012a 0x24cc27383bb01f2 0xe9e22e8835044a))) (q (q (w 0x36521d9c8351376 0xd8c55784a909fe 0x20d422e83a70766 0x1f140b28b8e88fb) (w 0x104c38a86610a06 0x1e9c11284a9105a 0xd8c55780ab0986 0x20d422e83a70766)) (q (w 0x59641d847d1052 0x36f21d9cb0317c9 0x137c45180ab01a2 0x20d429487150cc2) (w 0xe9c27684a9044a 0x46c3f0447d807a 0x11f43ed80f90292 0x198445c81db007a)))) (q (q (q (w 0x89441a85290e2a 0x5941d384ed0952 0x23e4718853c82cb 0x59453687cd08ba) (w 0x5940478a6c88fb 0x1343138d3689bf 0x103c294842300a6 0x233c36e870b1162)) (q (w 0xecc41444ff8cba 0x13fc666881114d2 0x89441587fb1066 0x2ac1b883a709da) (w 0xeec23e8851105a 0x3443f080c70f4e 0x59453684df0fb6 0xecc579853c8767))) (q (q (w 0x21441d387cd106a 0x26f4717416582ca 0xf8c22787850e16 0x1b5437583cd06be) (w 0x22cc2068ba70052 0x1334112882b0ff6 0x10a42c18165017e 0x1c2c4de841286bf)) (q (w 0x594112835f13ba 0x118c34b435f9076 0x20ec21487410bc6 0x209c2b8848b044a) (w 0x59405f8379106e 0x385a1afc35f06e2 0x2f4a1d3c4a9044a 0xdda1d9c44508e6)))))))) (q (q (q (q (q (q (q (w 0x2a3c1d98703073e 0x48c4158833106e 0x241c57583e702ee 0x263455584a9044a) (w 0xf36224838286ef 0x2d0c23988c10bf1 0x48c41588330e06 0x10c41f3898d11d2)) (q (w 0x1e1c263818d0ba6 0x2bac0bb8907086a 0x113e25482251076 0x1b1c23ec6b90799) (w 0x20ac41980bf089e 0x10c44c686f115d6 0x20ec2548225120e 0x41c30c86c6889f))) (q (q (w 0x245c0a48831015a 0x150401e87e117ce 0x1dd420e8b190f4e 0x1e1c227838d11f6) (w 0xe9c4e084350862 0x12a45758911120e 0x20ac3fd88330aaa 0x20ec4168835044a)) (q (w 0xe9e5d18ae4815b 0x88c1cf826919fd 0x320c519892703ba 0x23ec3d38cc915de) (w 0x843f083a7017e 0x241c27886f10d5e 0x20c4575898d1912 0x20ac3fd88330952)))) (q (q (q (w 0x5dc0918835044a 0x28cc1cf870284d3 0x20ac4198cc91486 0x263447481770246) (w 0x12a4575890707ce 0x2f9c1bb43a7844a 0x133441a8401015a 0x2e2441640ad84d2)) (q (w 0x23ec05f80ad06ef 0xe9c11284a9106a 0x1aa2056c269099a 0x19fc11481df054a) (w 0x10a45a786cb18de 0x1c3c50687150d6e 0x8448241df8826 0x2b41b48177031a))) (q (q (w 0xe9e1b480ac84d3 0x894254809d120d 0x5dc1d3818d0f0e 0x8945c4409d959e) (w 0x2a5c41c43a78952 0xc3c26d88cd0b92 0x9c0148787105a 0x1a84084803f009a)) (q (w 0x195c01e881f13ca 0x125c60c444f844a 0xf3c20b841b022a 0xe9c482882d01c6) (w 0x2b41b484c502ee 0x241c2108aeb09da 0x382071c4a9044a 0x2c13487870c32))))) (q (q (q (q (w 0x195c59e844f09de 0x2bac48380e31062 0x12a43f0809d1052 0x89441587fb1066) (w 0x43450f409d815a 0x274262836901c3 0x4d2056c177015a 0xdda071c31b0116)) (q (w 0x4640e64177844a 0x206a134ccad0a82 0x3ca1bbc1e900c6 0x3dc0c9838f12de) (w 0x18c048808b1776 0x204c4cb8255021e 0xddc2a08213128e 0x174a079c0790232))) (q (q (w 0x347c4978d3102fa 0x464087890300e6 0x58c2e98d3081ef 0x5745988cc9066e) (w 0x3dc128874f156a 0x9a407981c50232 0xb9c1a640f380f2 0x20bc35b834a81ef)) (q (w 0x64e61d80f6821f 0x15342a789770045 0x273404c8a0284a3 0x20d40aa87b484d3) (w 0xa1407c81830796 0x180463188db0fa6 0x2ec21c7c079123a 0x25dc6338d991932)))) (q (q (q (w 0x69c0d1854d0352 0x174a1d3c8990a9e 0x9fa227c2e7095e 0xf2c3e98d3b0222) (w 0x68c0b1817d030a 0x1f4a245c1a70352 0xc8c19486150a06 0x122c128892f12e6)) (q (w 0x6a40d185510aa6 0x18ba245c849034e 0x13b464084c79006 0x12dc19183250c2a) (w 0x150c2a985d312e6 0x226442d88070aa2 0xaf40d181a9125e 0x1d8469d44df834e))) (q (q (w 0x68c0c283cb0556 0x20d227fc1a70352 0x21e427f84df04a2 0x94624588851092) (w 0x1afa26fc44f1131 0xaac3e98d3b00ba 0x137c0be81850796 0x6a40d183a7106a)) (q (w 0x9442458885034e 0xb44181812a84a3 0x13b42818c67110a 0x1d340d686150ace) (w 0x263454a87d30646 0x154c2a6891d071e 0x68c13385510a9e 0x80444c81a70352)))))) (q (q (q (q (q (w 0x8c41a42d180f2 0x99c2aa8a95036e 0xe9e03c82011132 0x10a46b4898714c1) (w 0x159443581ad06e2 0xe9c4488a6f0ace 0x22642a7854d110a 0xb4443c80790402)) (q (w 0xc8c281861485a3 0xb4448e838f0fa6 0x1e410a8267112a 0x15442a9854d04a2) (w 0x9a44248899034e 0x1ed460587d284a3 0x9440c1817d0796 0x20d46e88c8084d3))) (q (q (w 0x2f8c0308001039e 0x1e140f0886b1a76 0x1b345f689830a9e 0x69c0d481a30152) (w 0x9a444c82510a9a 0xe3e4bb800085a3 0x374c1918973125e 0x9a42a782d109da)) (q (w 0x15340d381a90346 0x449742d19132 0x15343c2886b17c6 0x6a40d18e350a9e) (w 0x32243858269034e 0x356444c82d100f2 0xb4403c8cd30646 0x22642a8855304d2)))) (q (q (q (w 0x20d41c7807884d3 0x1f4c0be844f19a6 0x153430a8323067a 0x22642a8854f0aa6) (w 0x69c134868f04a2 0x13b4168c1a30352 0x68c0d48d1e871f 0x2bac0d1c269034e)) (q (w 0x1ed20d4c38f034f 0x58c1e581830c36 0x68c54c41a98352 0x68e1c7889910d6) (w 0xdb41b5850905a1 0xf2c0d341a98352 0x10d431741a7871e 0x69c33a8795030a))) (q (q (w 0x9441c781a30352 0x42437d41a39132 0x38d442741a791be 0x94616e8e348353) (w 0xd3a134cdb31221 0xe44a142d1953e 0xf4526403982c6 0x1fd45e68e3486d7)) (q (w 0xe3e13e85dc86db 0xdc424d8495017d 0x1a121d3c4410156 0x130449443cb8402) (w 0xdba245c1a30932 0x68c47d436f8346 0x126e0d18ab08933 0x2c2226fc1a31375))))) (q (q (q (q (w 0x68c0d544ff8346 0x14260d188b88357 0x1412280c1a30a01 0x68c49b45058346) (w 0x11de0d184768a87 0x2a0a2a6c1a314e9 0x68c23d454f8346 0x15460d18aac88f7)) (q (w 0x2aba2a9c1a31609 0x68c451465d8346 0x19fe0d18bee8ceb 0x7c22afc1a30abd) (w 0x68c6c241f18346 0x19b60d1866c8d1f 0x8b20edc1a303b5 0x68c487422d8346))) (q (q (w 0x1de0d180768d7f 0x1d2366c1a31bb5 0x68c5ff40758346 0x1bee0d189808dab) (w 0x2b22387c1a317cd 0x68c09647958346 0x1ed60d18b4c825b 0x1e623e6c1a31be1)) (q (w 0xcac4db41a38346 0xa1408086010c32 0x4060d781b516d2 0x32c2370c0b30dc1) (w 0x2c9c63747998582 0x16440fb8201107e 0x2704357814901f2 0x1a0434388fd0e5e)))) (q (q (q (w 0x1d4a2c8c35906aa 0x24fc41f8e2501f2 0x16462c8824703ee 0x1a0642a80b918ed) (w 0xd5403c8201152d 0x2152343c83f06b2 0xd6453947d39872 0x18fc6e747db86ae)) (q (w 0xd5c1aa8b10900f 0xd541a988069023 0x1442413c853100f 0x1f92288c49b0156) (w 0xd5440884db0d66 0x15c417d46b386ae 0x20d60b987e485f7 0x22cc42988f30fa5))) (q (q (w 0x21841ab835506a6 0x277437682c70156 0x29623e9c27d133e 0x25aa424c35906a6) (w 0x262442b485b945a 0xd5c1aa8bdd191e 0x58c0878323106a 0x1c040fb8b0f05ce)) (q (w 0xd641aa8911152e 0xc6241ac86104ce 0x4643f248658646 0x174413e831b02e6) (w 0xd644c68b0f0e9a 0x43a435c86106ae 0x99c173886b0646 0x28ba435c81510c2))))))) (q (q (q (q (q (q (w 0x1a744f8894b0646 0x2d6439386b71366 0x99c1ac8353036e 0x17ea393c2e710c2) (w 0x15c415685bb11e2 0x6b40d789150c42 0x21e643087ff10b2 0x2edc0f181e70109)) (q (w 0x1bc2b8878b122a 0x28342de85bb0842 0x216c1248699007a 0x14ec4308267057a) (w 0x21743de85a102c6 0x8aa0f1c8150e4e 0x18ac39e82c504c6 0x21e40f1868311fa))) (q (q (w 0x1ef410585a10cee 0x1ffc42c81f7043e 0x218413382ff0006 0x217c393885d05ce) (w 0x346a001c323102a 0x24545db87ab03ca 0x17f42b884a901b6 0x9f42ee85e30bf6)) (q (w 0xaf416482c50156 0x18ac47481630a76 0x15c464a85be83c7 0x1cf40f181ad122a) (w 0x218434188fd11d2 0xb1c06d87aa8457 0x17741d3827d01ea 0x17fc2f184a90d2e)))) (q (q (q (w 0x23a431586f10bf6 0x1e2a06dc1630a76 0x16fc210806f010a 0xedc0f780db0e7e) (w 0x24546118e410ae2 0x91c0d6803d09f2 0x99c001822b048a 0x217429d82e710c2)) (q (w 0x58c42f88150e4e 0x15c41db80da8007 0x6b427c89151c82 0xc1a586b103c6) (w 0x14ec173886104ce 0x217c40a872710ba 0x178c3e985dc8007 0x1772037c53b0bf6))) (q (q (w 0x7dc13e87bd05fa 0x24540d68d69058a 0x267c474806f0ae2 0xd4435786b111fa) (w 0x1c9c42e853b0006 0x217c430826705ce 0xe4358815106a 0xd541a98b5d0eed)) (q (w 0x36ac3ed406f90c2 0x30e206dc003107e 0x21540f1c35706a6 0x91629d8c168457) (w 0x1dda131c53b0d45 0x217442482fd9256 0x217c0f1885504c6 0xaf434380db1bc6))))) (q (q (q (q (w 0x1bc4298003102a 0x15341d687de8007 0x2d62037c45d07aa 0xd641a9898d1556) (w 0x2d6206dc85d10c2 0x5f46ba42638db6 0x140c3e488b30852 0xd2e1aa835309da)) (q (w 0xe9e53184631539 0x12a42fe85e3002d 0x22cc4298bf11616 0xb9c430835506a6) (w 0x23a4115845d01b6 0x24444c686df0dea 0x46c26d885689f3 0x1f9405589d701f2))) (q (q (w 0xd5c1aa868118ee 0x244438086f50006 0x1f940b6814e8cef 0x3443d58857107e) (w 0x150c2458a5d1042 0x2fc448889c10006 0x36c33b88af071a 0x1f94683878a829f)) (q (w 0x21840a7806300c2 0x12a448889830006 0x53e06d867717e2 0xe340a785410b25) (w 0x164e06d867717e2 0x164c33bc8b310a5 0x1b7c430835506a6 0x53c33b45939222)))) (q (q (q (w 0x1b7c430835506a6 0xb9c3f7414f9222 0x28fc41f83070d66 0x22cc27988530f92) (w 0x13e442b84db09aa 0x164c0a7885f152e 0xd4c48886df0e02 0x21841ab835906aa)) (q (w 0x12bc20440038006 0xd5c1aa83530852 0x1bc40f1414f90aa 0x102642a81e3931a) (w 0x46c3f28c9110e5 0x1c2c214834b09ce 0xd4c1aa88b313ba 0x1174001882b10c2))) (q (q (w 0x14ec47b434b8812 0x13b4210851089ab 0x12a4385852889f3 0xf40a48873119e) (w 0x1f940b984f908b6 0x2a7427680f90236 0x1174001882b11ea 0x1a9c1a588530812)) (q (w 0x20ac204834b10a6 0x12c4576434b8006 0xd541a984290556 0x1eac430834b10ae) (w 0xc069882a8557 0x1446430814f09f3 0x144400182cf1055 0x1446001882b1282)))))) (q (q (q (q (q (w 0xd4c288826310b9 0x53c430835906aa 0xc41582cf10c2 0xd540b98da6829f) (w 0x20fc1a5885706ae 0x28c45604263829e 0x1f9406a80630532 0xc415803d04c6)) (q (w 0x2d62131c40910a6 0x3e442e84db0e4a 0xd4c06a868d0a86 0x20ac1ab835906aa) (w 0xd2c42b88610006 0x1446131840910a6 0x21742c9c0d30a85 0x204437f892b16b2))) (q (q (w 0x102413185110fca 0x20ac1ac835310a6 0x21841a588570006 0x1bfa131c14f107e) (w 0xd541a9881116ba 0x53c41f834b10ae 0x55a288c86104c6 0x215415581870192)) (q (w 0x206407c87c90d1a 0x22cc36c89e509b6 0x20fc1ab835506a6 0x98c1a58857029e) (w 0x20ac28887e510c2 0x18fc207414f8006 0xd4c131814f007a 0x12fc576414f86aa)))) (q (q (q (w 0x1eac1aa83530856 0x6243c58163143e 0x20ac06a810d02b6 0x9943bf41578006) (w 0x55c4298063102a 0x1e2c0b1868d007a 0x354086815b0312 0x20aa0abc0031056)) (q (w 0x123a131c003182a 0x24443d586f50962 0xd5c1a98263030e 0x38820abc15710aa) (w 0x98e0a7835706b2 0xbf42b0426584fa 0x2182155c35906a6 0x21744dc88151c6a))) (q (q (w 0xb6c16e81ad0556 0x215406a826505aa 0x55c3e4817d03c6 0x32ea0abc0031056) (w 0x150c11541e38652 0x2ac37e803d0de2 0xd540d388111b4e 0x55c3f2817306ae)) (q (w 0x94416b41a781b6 0xf452e8a0f10c2 0x55c3f28173029e 0x2182128c0031056) (w 0x9440a483031a92 0x20bc4e0827d0d6e 0x1f940b98bed04c6 0x36c001882b02ae))))) (q (q (q (q (w 0x2a72128c1a710ae 0x94405580930eae 0x215c0ab87e502e6 0x69c42b8c17034e) (w 0x139a0d3c83f047a 0x209a128c3d309fe 0x69e0ab87e5034e 0x98e0ab88070fc9)) (q (w 0xaae5f885090c85 0x2f5c0a88a110d99 0xc4158a9d144a 0x98c429811f07aa) (w 0xd040d54263834e 0x28940e38a370f92 0xa5462688af09e6 0x2fc4254800917ae))) (q (q (w 0x1f940b9835706aa 0xc41580db02ae 0x15c28a400990ae 0x55c3f2835506a6) (w 0x289217ec26310ae 0x1f24377833d01f2 0xd541a989bf095e 0x55c3f2817306ae)) (q (w 0x2154001882b10ae 0x98c17e88530012 0x2152004c14f034e 0xd5c1a984f904d2) (w 0x26004814f8156 0x1f940b982670b21 0x150c01e886102ae 0x53c20480db10be)))) (q (q (q (w 0x55c3f288270012 0xd44367814a8013 0x8aa0a7c6b70cc2 0xb740a786f701a6) (w 0x9944dc82d30156 0x7240ab87e502e6 0x2440a80031056 0x47c0e6400381b6)) (q (w 0x36e1e8836e8013 0x41c0a4414f8712 0xc6204157809a 0x9cc0b78cb0834f) (w 0xdc422084a2839b 0x213a115c55b0ba2 0x108c2954263859a 0xb4e26e865c84cb))) (q (q (w 0xbf64a38dc9039d 0x37244e989030355 0x203c1b743418426 0xd4e055879e8697) (w 0x1c5a1aac4610941 0x2b34248435788aa 0x2324012828886b3 0x1a743748beb0596)) (q (w 0x3202144c0030cc2 0xf4e41d879b030a 0x7860c288e703c1 0x10260018347098d) (w 0x9b413886a909e6 0x13c42778b568857 0x34c6b844558006 0x2a5a258c6a30947))))))))) (q (q (q (q (q (q (q (q (w 0x288a263c53309fa 0x13e6067810d1396 0xbc412f82a10c51 0x266c6018b3912e6) (w 0x13fe001818305ca 0x285a0bac1750e75 0xbec2ee417f82fe 0x29b458a86fa85f7)) (q (w 0x1bec5c645098a76 0x7140d5451186de 0x248210acb9b042a 0x1456575890709e6) (w 0x1e922c8c3631735 0x1d94490898309e6 0x4e403985f90e82 0x7cc07681630c0e))) (q (q (w 0x15c42c881ab03ea 0x22c2f18215122a 0x17ac2f086970526 0x12a41b3846114be) (w 0xfd41f8835506d2 0x10442d5883d07a2 0x203c284851106c6 0x364c4b941f38a76)) (q (w 0x7d664486af18de 0x8564388d0d1c69 0x99c41b84291279 0x33aa1b4c215161e) (w 0x219442743d18006 0x92c279c1f70602 0x9f4150812907a2 0x31a46c982c51902)))) (q (q (q (w 0xda444b880d1076 0x264c4c6862b042a 0x13ca1b4c1f50eee 0x254c26c44f384fa) (w 0x14263d189d11116 0x94284818902bd 0x1a1400586190052 0x389c450805f09e6)) (q (w 0xb24055881f13ca 0xa840948c691b26 0x7d44c6862b0ebe 0x20ec11e8c81112e) (w 0x522279c003101a 0x1e3c59f824b0056 0x4a441184f306da 0x27043af82c90542))) (q (q (w 0x7d4640862b1326 0x31a44c687771222 0x20ec4068897047a 0x1c82279c0031b26) (w 0x11d424c86bf16be 0x35343dd8d53071a 0x2ac05780bf1616 0x270441d891717d6)) (q (w 0xa84310438d9222 0x12c16482c50f1e 0x2a84130838d0482 0x7d4640862b04be) (w 0x20ec4068897131a 0xe3600184f31b26 0x2fc23ac0ab0a85 0x14412082888a13))))) (q (q (q (q (w 0x2e448b882f1962 0x940078b748513 0x245c5948269095a 0x144600184491732) (w 0x15dc2ad83990bf1 0x1646067815e8aef 0x1b1a2d5c5ed0d2d 0x270421281570f1e)) (q (w 0xc488890715d6 0x1b1c1cc83ea8bc3 0x2bc22f5c0030a3e 0x3e41a045ed8006) (w 0x17e65f586e9007a 0x51a301c60310e1 0x370a31fc2c71356 0x47c0a883210422))) (q (q (w 0x2df44f54151852a 0xcf45d688d28c87 0x135c26546778646 0x1a063d1897289af) (w 0x161c4e0823f1ac9 0x213c3fa89110f62 0x3e470287a30fb2 0x1e408a811b023e)) (q (w 0xf546328870847f 0x95c66382370f36 0x1abc4678d65007a 0x7940d58433041e) (w 0xb5416d82dd0572 0x23dc29e85df0286 0x25c04a808f01f2 0x1f6408f884f0fea)))) (q (q (q (w 0x50e08a811b1c0a 0x8740ec805b1ac9 0x1a043d889c10506 0x2444594894d0b0e) (w 0x213c3fa8897101a 0xc70287a30fb2 0x46c07c814300b7 0x2afa0a1c115023e)) (q (w 0x186431081b305d2 0x2ca46b280b5004e 0x18ac196832b1c0a 0x26344a68db91382) (w 0x225c40682851222 0x213c08d87f501f2 0x228408a87d9023e 0x76600181431076))) (q (q (w 0x1c3c47a83f708b5 0xef4536879f0a7a 0x83e04b8095011e 0xf4107871d10fd) (w 0x20ec08d87f501f2 0x3e43a981d90286 0x46c702811b0fea 0xafc4a64143822a)) (q (w 0x1e8c4278b290d02 0x8fc4dc883b03b3 0x47c04a808f01f2 0x45470281430fea) (w 0xb343b541438236 0x13b446e8750846f 0x1fd211fc7bb05d6 0x177c2f1823f02da)))))) (q (q (q (q (q (w 0x34406380910f76 0x118c0a184e70cea 0x8fe2f7852e82db 0xa0e23181430bdd) (w 0x3814581890d0c79 0x139c27682830fb2 0x2e442784630286 0xa0e0b6887f0fea)) (q (w 0x64c15cc5ef0f45 0x139c195c4ed1076 0x21fc2318143065b 0x35120b6c83b02da) (w 0x118c0a1861b0bde 0xaf40b681630506 0x358c575416d9076 0x50c2af84e709da))) (q (q (w 0x38aa141c46302da 0x5b414181631ac2 0xa6c30885de82db 0x118c0a184e702da) (w 0x3464202890682db 0x2c448b8d5d0507 0x10160b9887f0f76 0x213c3d1852f1299)) (q (w 0x26413e81430bde 0x78c2f787d88abf 0x165e2cb82548c23 0x62c01e8a190665) (w 0x157c6b0816102c6 0x21c404c80910286 0x740b1832c8667 0x3814195432d8286)))) (q (q (q (w 0xcb458d85ef09ce 0x264048808b0286 0x5b414e82b10342 0x38143da80ec8657) (w 0x1fd405c8ccd02c6 0x1a94048808b0286 0xcb643880910286 0x61c55089690fb1)) (q (w 0x740b18beb0fea 0x2704196879b0092 0x1e464489110d5e 0xa740d082b10656) (w 0x24404583331076 0x7643f816d109e 0x13b4024cd5d1691 0x50c644870b09ce))) (q (q (w 0x7600e88710132 0x264048847b0d15 0x11ec5a241a18286 0x264048801d0286) (w 0x2b8432e84e6803b 0xa7604c81430122 0x1e44eb86110fe9 0x326c40f8d270d42)) (q (w 0x213c048827d1142 0xeec0b68a9d114a 0xac60a1809909d6 0x180218bc31716cd) (w 0xc5c03c832b8572 0xcb654e88a5109e 0xcae452832b109d 0x26842978d93188d))))) (q (q (q (q (w 0x1fd405c85ef0572 0x20ec195807913ae 0x24413e82b1065a 0x50c00e8a9d0a82) (w 0xa7443f816d0132 0x386c6368714803b 0x268456d8d9310fe 0x2a043fa883b0a9e)) (q (w 0x2440a189d7052a 0x236a158c099003a 0x163c16f81370452 0x14402582430482) (w 0x2e45b58beb0596 0x263431587770e62 0xb7c5de41378006 0x5ec65f82470492))) (q (q (w 0xf402f879b1542 0x203409b87f513a2 0x1abc48889c1112e 0xc3bb89931912) (w 0x58c0ad8e2a826f 0x21fc6b884f282f7 0xac403c817b026e 0x24413e8a9d114a)) (q (w 0x13ac1dd82951076 0x4de0a18099003a 0x1fd46f980b9122d 0x56c0c58d5c82f7) (w 0x1e40bd8ac3090e 0x20ec54084ed0122 0x50c04c8a21052a 0xac63ec817d10fe)))) (q (q (q (w 0x17bc158860d132d 0x26409b8a211502 0x7614e801d0286 0x11c214ec1431271) (w 0xac643f84411ac6 0x192195c4210a55 0x2b6421d832b0cbe 0x13b426f81430712)) (q (w 0x50c26e84770126 0x40428187d8865b 0x22943bb8993148e 0x137423b803d065a) (w 0x213c0a18897101a 0x11c6001807902da 0x5b454e85410395 0x72e0a184eb082a))) (q (q (w 0x213c23dc295046d 0x72c2b781ad148e 0x13ac03c803d082a 0x1ddc4c98541114a) (w 0x72e0b68143153a 0x1d45c88a9f02a5 0x1ddc4c984fb06de 0x2b8403c81cb1a4e)) (q (w 0x11ec0b6854109ce 0x16a0a9c143153a 0x121e2f7805b8a5e 0x2a5c693807916f6) (w 0x2a7445288a10a66 0x246227dc16d0286 0x10566ce81c9082a 0xeec23d84fb02a6))))))) (q (q (q (q (q (q (w 0x50c54e854109d6 0x10846c1415382da 0x72c2a78389083a 0x21fc0a184e709da) (w 0x35ac2c741cb8962 0x29ac27485e30776 0x1cc40e5844108e2 0x32243bb83230e16)) (q (w 0x22942a08d270c02 0x5b442782850286 0x14c43a441cb80f2 0x2a7460b8441065a) (w 0xa140a181cb14f2 0x22820e5c16d109e 0x137423b432d8ad2 0x6b41d7832c88e3))) (q (q (w 0x1744165841d0a66 0x9a43a5862b06e2 0x110405c881f131a 0x275c3fa845f10fe) (w 0x1b542a088a50126 0x3882196c16d0286 0x20ec18b88a10a66 0x22940498441065a)) (q (w 0x5b40a186d50a82 0xcb622c83cf06de 0x9745c1816f11b5 0xc044968257001e) (w 0x326c0d681f7040a 0xc5c13188a11232 0x8f4200880d08f6 0x229404989d70fea)))) (q (q (q (w 0x5b40a186d50a82 0xc01e832d0776 0xe46b1852c82df 0x107437684210e16) (w 0x228403a83890562 0x213c19081f71936 0xcb40b7883b050a 0x117c1dd83cf06de)) (q (w 0x1fd404c808d08b2 0x2294238809313ae 0x5b40a1803d0daa 0x50c01e847109d2) (w 0x11c419684e882df 0xe45f543178286 0x1d415886f70cc2 0xeec0fb8c9b1142))) (q (q (w 0x213c27488c30642 0x2640468459050a 0x275c3fa845f10fe 0x2294238816f0126) (w 0xc5c0b681430daa 0x387c35f841c8073 0x2704496814906e2 0x131c48881ad060e)) (q (w 0xb3413188a11232 0xc5c01c883b1372 0x5b436a8471114a 0x275c3fa809908b2) (w 0xe60b780930286 0x1cc43a5835d0291 0x1ddc40f805b1382 0x22843fa85331222))))) (q (q (q (q (w 0x14bc3288d648563 0x29e427685030fb2 0x98c70f82b1114a 0x225c40689b9059a) (w 0x275c3fa809902da 0x1840b780930286 0x5c2158c0030072 0xe4030879b02de)) (q (w 0x1fd4158883b0172 0x21fc049814313ae 0x1b543b6403988be 0x5be01c814300ca) (w 0x2bdc19180391bfd 0x2b620b8c09902de 0x11043b686d5134a 0xc5e02f89d08563))) (q (q (w 0x8bc69885c10c25 0xacc1ea818f14f2 0x5b40a18237144a 0xac20c7c0990126) (w 0x1afc18b87f51c56 0x21fc22c80930286 0x63c41d803908be 0x5bc32f8170831f)) (q (w 0x5be0498143031e 0x22820b8c1430cbd 0xe403c81cb1362 0x2394022418f82de) (w 0x8de01c8079007a 0x1e4452895d127d 0x285c4c2832a8563 0xb542b182dd15b2)))) (q (q (q (w 0x13b441d817105b6 0x29e40c780650a7e 0x2a8415886d5182e 0x1e404c80930286) (w 0x5b40b7884f0072 0x111a0b8c2370f36 0x5cc0a58149016e 0x2704427880d0fea)) (q (w 0x23920a5c0031222 0x328c54a418f80be 0xc3bb8993148e 0x9040a58128846f) (w 0x6b416b82dd1962 0x63c3fa8173046e 0x2640498897101a 0x349c0b8845f10fe))) (q (q (w 0x1e422088a5161a 0x5b40b78039109e 0x72c21785d08297 0x1d2c0a5883b050a) (w 0xe422088a5103e 0x52e0b6816f109e 0x305c56c85530a7d 0x5bc0b886bf0296)) (q (w 0x5b40a184590072 0x17ba0a5c1530073 0xb2a0a9c1430072 0x1f640808a4714ae) (w 0xa145b4823f02a6 0x264c315814b1076 0x203403c8777131a 0x2a74452816d112e)))))) (q (q (q (q (q (w 0xc42781430072 0x5be12e834e8203 0x58c18481f704ae 0x267c35086af0572) (w 0x24640d682cb0d2a 0x25fc4eb80630156 0x4040a18039153a 0x4060b6884f050a)) (q (w 0x5b4080815300b5 0x4040a5883a8203 0x377c2f78e048203 0x25cc01c814302c6) (w 0x11ec18d83231b26 0x4040a18039153a 0x743b54137826e 0xe454e81370202))) (q (q (w 0x7418d40398286 0x97404341018286 0x5443dd40878842 0x38140bd85191076) (w 0x24444e0887f067a 0x204c03c87f510e2 0xe414e845f0202 0x301408041378286)) (q (w 0x1e6c0e28a8c8297 0x245c6978079007a 0x24444e0887102f6 0x38120a8c7f50172) (w 0x34cc0a58151067a 0x11ec41d80b9092a 0x110408087f5026e 0x1bd414e845f10fe)))) (q (q (q (w 0x4de0a180391222 0x1e6c3dd8d5d0301 0x5466bc8ba90297 0x8f407986031141) (w 0x117c43f816d00d2 0xf401c89110dbe 0x2a44117829d11ca 0x34520a9c101026e)) (q (w 0x97c176839705e2 0x299c211848f09ea 0x357402482471716 0x1cb46b980790f76) (w 0x58c0a887d902a6 0x2a440ad803d03ee 0x1bd44c9813711ca 0x24443bb86af0e16))) (q (q (w 0x24c22f887f1912 0x21c40a1829d0882 0x7408083230072 0x4de29988a48203) (w 0x5463fa840510e1 0x108c1bc8ba50c5d 0x189c33986bb037e 0x41402982830c4a)) (q (w 0x1b7c21f8b29122e 0x75c0b980031222 0x263459c862b0596 0xe44388897101a) (w 0x5b4080884f050a 0x54e3fa887f0172 0x2fe412e807d1b85 0x37345aa818d0036))))) (q (q (q (q (w 0x203403c806b1be6 0xc06287f5112e 0x373401a89548037 0x1e400d836f1be6) (w 0x27c04d8e2d08b2 0x3140b9882f00b6 0x50c0a881531076 0x1fd40b681010072)) (q (w 0x50c243401b803a 0x4040b6801b08be 0x27c0c38c748037 0x4044b986810646) (w 0x197c6c981430036 0x50c00d80c3057a 0x1a41998e2c803b 0x20ec6b0818b13c2))) (q (q (w 0x40401c80c3003a 0x13e4340401d8036 0x1a2c62689b905ba 0x33c08080390342) (w 0x16e00d8d6102c6 0x13dc12f84251a29 0x12448e8a6709ea 0x1e427c82f10fb2)) (q (w 0x1c1c385803910e2 0x1abc00d8d6102c6 0x1eec080884f1912 0x12602d887f003a) (w 0x1243968a1914cd 0x35840b1805b10fe 0x6c01c8143019e 0x743dd8c890e16)))) (q (q (q (w 0x1e6c46e81808093 0x16e3dd88710312 0x2c9203ecaa10d55 0x5d443f87d900b6) (w 0x20ec5b082e50912 0x1abc00e87bb0092 0x40442780391912 0x18f200dc01b02da)) (q (w 0x6c3ec895302fa 0x36fc2fb82c8803b 0x21c44508c69181a 0x263431587771256) (w 0x287400e40399076 0x7643f80c310ea 0x1260c5805f02b1 0xb44034874f0f45))) (q (q (w 0x16e0b1818b030e 0x58c3ec8a1913d9 0x275c58d815b143e 0x74061801b1116) (w 0x145409388ac8137 0x1e8c34089530206 0x222c44b880d0fb2 0x37ba080c003109e)) (q (w 0x13b407341438f6a 0x12a424c807715d6 0x6c080809f0286 0x20bc6bf865f04ba) (w 0x564427803d00d2 0x1abc327805b1392 0x30c44b880d1912 0x26c03c801d1076)))))))) (q (q (q (q (q (w 0x16bc427405b8006 0x104021874f0c32 0x26c44c9862b007a 0x22846348777131a) (w 0x225c40687731aa6 0xc41d80790186 0x14a450f89528083 0x61450b86b51306)) (q (w 0x2a7c02084a91b26 0x1e402d80490f36 0x30c00d801d0136 0x273c66787a2803b) (w 0x254c3ec84a901d2 0x354c01140418036 0x28943d140418082 0x1f646b189cf0646))) (q (q (w 0x2a7c020801b12a6 0x4fc0c580c313ae 0x30da020c01d02aa 0x1c543d1810304fa) (w 0x14ac16682631c5a 0x254c0208a1900d2 0x58c0c581610fb2 0x222c00e813f02aa)) (q (w 0x18e200ec0c30036 0x5f463c85291306 0x1e8c3ec884f12a6 0x46404b80f90186) (w 0x10600e810d0036 0x1dca021c4810039 0x20ec42784a90e86 0x3e457587a310fe)))) (q (q (q (w 0x43453b80430232 0x64a024c041003a 0x12441d81190f46 0x104021810d14ee) (w 0x724542401d803a 0x10e06881f28083 0x1264a98d450a51 0x5fa02dc18904fd)) (q (w 0x11045c3407785ca 0x39e0b18a648137 0x40c0ba8b211299 0x1abc17f87d90f46) (w 0xf467840e99912 0x5840b18a9f00f2 0x43460a89cb13ae 0x743dd882f01d2))) (q (q (w 0x5d2074c01b1116 0x1abc3ec810185ca 0x1eec074883b1912 0x58c03e4103803a) (w 0x275c03c8be102b6 0x3a441d8103021a 0x1752074c01d0f76 0x1dc1a8807904ba)) (q (w 0x6b45f0879b0ef6 0xb9408082c90fb2 0x1abc417869d0f76 0x23c067883b1912) (w 0x1de00e80e90156 0x16a2074cd5d0091 0x2a2c39b85870452 0x229469386c30216))))) (q (q (q (q (w 0x279c22183730bda 0x14346ee80d90a4e 0x225c4068d5d0072 0x1c2c43882ff0f76) (w 0x1cc448886f51912 0xaf443f84890eee 0x24c04880790006 0x43403b815b04fe)) (q (w 0x74532801b1116 0x21c400e8a650296 0x9ac601403980ee 0x1e6c4cd8cbf0e0e) (w 0x1abc01c81630312 0x1eec44b880d1912 0x21c400d888b003a 0x34aa01cc00300ee))) (q (q (w 0x272c0a540d9803a 0x20ec03b8871003a 0x12a437941018072 0x4044e58a19120e) (w 0x33c48886df01b2 0x21c408680391076 0x2374677403980ee 0x6c03b803912a6)) (q (w 0xcc468a4039803a 0x12e425e8423065e 0x33bc31782f101ca 0x1a46bc87d912a6) (w 0x6c00e87bb10e2 0x1e4068811902c2 0x213c4c881630152 0x17c03e40698072)))) (q (q (w 0x58400e87bb00d2 0x2a403c80d10232 0xe4427899102c6 0xc8c18f824a80d3) (w 0x6b441789731366 0xa5466785c305ba 0x58c01e80691076 0x2a44c8816100f2)) (q (w 0xe4427811901a2 0x2bac549895280d3 0x213c00d82951a56 0x740348d5d0072) (w 0xef 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126456119042080),(1,67),(2,1805979736741068806),(3,29233222134314316329596796922178171858345584148490),(4,1058466321506164911),(11,16375799922),(13,1794160),(14,10671562864),(15,15168135282),(16,12215115830),(17,1884343),(23,123615100291544634567647238),(24,1657439569421631536),(28,10671226939),(32,1040432130981879922),(33,1058472920454783090),(34,711647913478316047),(36,12987489698382399537240),(45,788217356501598353),(52,14429708400),(55,1058466323385409650),(56,123616354679162591376637986),(57,1277980),(58,8523382166934332252302),(59,12282224752),(60,1425454),(61,14497276083),(67,5903611202507966652465),(77,1666456670857748530),(78,977381185301667894),(80,64382089098023535004270728),(81,103366643630194),(84,118210050777247),(86,119309226369078),(95,1753174),(96,10604478497),(109,1058462474557808840),(110,113261912137782),(111,465522895143708307142464802077541291606022),(112,118208171581593),(113,8117414171977224265882),(115,118208171581473),(116,12987489730268505505904),(121,69823362131476081516896302),(123,175925887426592),(125,8296213655892576140887563882962958),(135,4026990640),(144,8671005662968670707854),(146,134704066871402),(147,25942769225122153660669548427196984680334556897306),(148,14315123789751940145186),(149,517964540790104090),(150,1040451924875534486),(151,69823841746828046554751146),(155,1053905542240329827),(163,1288047087694594070),(164,1288047087694594062),(166,1288046537603203086),(167,8671010162719537586375),(171,10551947481160811274251),(178,986406528108871734),(179,409870999954382877),(183,175933739204640),(187,113261912195126),(188,62126366629905),(206,14905419600110310195234),(209,124259512541298),(211,15089589791725851959306),(212,837701420286599200),(213,12081004712),(222,10846928735012546469894),(223,10847144907794660253702),(224,10847144912192706764806),(225,203417369329699),(230,62126165319697),(232,517973337956999210),(236,56220806500664650986938394),(237,995414828620832910),(239,2292159899819778712281126365560860),(240,508957339186233361),(241,1414162721943052317),(244,1040455770481934478),(248,8080642294766793973914),(249,1058472920454709362),(250,100059585044512),(259,19949416053143706691256326),(260,262473513392659557448776220682),(261,10994736881380184383498),(263,8486488680432690905202),(266,927841584031326240),(272,13429720619805338624043),(274,12214255649),(277,61484056442545548688442607980019204146),(278,98967926169768),(281,130307833036971),(282,2176968032515577339926),(283,2170465433432160323809056613744671),(284,916146359274931756155043266610),(290,71032915284523648158122098),(294,91282533294879697443012622),(296,581898317464849825275187888282),(297,792729752825872427),(306,1585317651671523360),(308,47834259308566),(311,175924612169745),(314,2271877479334687806636249575604240),(317,62870562861605474578579596),(321,3247018813573319278607),(323,34458075451054643992690728),(324,282276625233717865230715060255),(325,15089887045796214808610),(326,12282405017),(327,100617462112370),(329,12148170866),(331,842273745968218226),(332,12282388594),(333,12550824050),(339,87971601817753),(340,1053945129424240794),(341,1040453024387555530),(343,282284484801116894109173489686),(346,8707854111269780349043),(347,103916265455784),(349,100065759068192),(358,102816619552880),(359,102816619053134),(361,8154447287109207810198),(364,1630431714076123171),(381,13873001006399520391224),(382,8671005645374336917646),(390,145657469730896578290034604044681839108122),(416,1058448728514576526),(420,508955141706686497),(421,1017931726977564786),(425,1035946125620559895),(426,118761685434482),(427,7933059316282608001174),(428,465522895184273126349768142905643779571718),(431,71032472395981558443851799),(432,972895730301067417),(434,120410953392282),(435,15167873138),(436,1035941176207073312),(437,1053962173465280527),(438,819741996754403358),(439,14228750536),(443,8523413693229088161951),(445,10200817688),(448,12027664488512367419398),(449,846849518089030855946956030024),(450,12027736550504451858438),(454,7637771763223741333535),(455,134155586125875),(457,70730646931632093518160014),(462,6899870500373311791134),(464,19109863487005264571729814155086315554),(465,11806974655902626807840),(467,1058472920723611762),(468,1049459124130234482),(469,10201727009),(470,1058466323519627465),(472,65289705903524282327285908),(473,517967839459205205),(474,102814941667361),(475,1908873),(476,113260301500449),(478,1017933926738837618),(481,66499000275189672045895722),(484,12175256455500821782538),(485,3948067134974747598862),(486,6937391256114866212516770131591240),(488,1751943688910815247),(489,100065222721584),(491,1058472916629209118),(493,1053962173465305230),(496,50032946708506),(501,481935193277063238),(503,129206643695786),(515,17448186468358523030589385285925355552),(516,279804675418565553326421057570),(517,1504246261309063182),(518,1504246261309030414),(519,1504245711217672206),(520,129207784546474),(521,1585329197147611168),(522,579425762190501391540126408879),(524,936862535235256395),(531,355810211233259546),(533,2292159900726657557949682746269730),(537,1441184320109928477),(543,355810211233259542),(547,117570471193471488694116358),(549,1824007332880351315),(550,1522279351986061395),(551,62128245891104),(553,968391028141899890),(554,35365286531787805273161780),(555,120410819158130),(557,1058466322915647630),(558,120410953375858),(560,14430134386),(561,14698569842),(563,247615513354708236595070492701),(570,1040449725315268631),(572,1103500118286581875),(574,7890704121567751854611087714009160),(575,70730646877534465519370282),(577,127008023109721),(580,819738702582046743),(581,8006855315719552426126),(583,1540279456911474758),(584,1540279456911474710),(585,1540279456911376406),(588,119311441690777),(589,995413729243439254),(593,1040451924875927735),(602,130307833036987),(610,14564376781),(612,930965367765784113939005112386),(613,968390482211307670),(615,871610736320549318882520326214),(618,1058472920723415154),(619,7933045805483591647346),(620,1558296054712582170),(621,1558295504352788506),(623,14832853192),(624,7600896314770914394139),(625,66196436616743308373516302),(633,8486434619092334141472),(638,14765744203),(639,247615513834305575259969101846),(640,121510733349021),(642,14832697501),(643,6936818032816577257612),(644,1040445322906222615),(645,30226503095050560717709341),(647,193519348686880),(648,2332729671694228797331117286088726),(649,827014676889565655717609332750),(650,981897974370271261),(651,12765628834200420605963),(653,73751411814537841759068274),(654,409871548636438542),(656,106393515609144219029667872),(660,193520221224992),(662,193519952724000),(663,837756402579406875),(666,194620672491619),(667,194621209362531),(668,194621209395299),(669,129208120270962),(670,15705358563),(671,15436898419),(672,15705333875),(673,1040449725315334286),(678,120410617757896),(679,120410617741466),(680,977399330801049742),(683,86743637538542289527496718),(686,59485062437019639940397353020015870024),(693,1504264403250921486),(699,13873563895874768879689),(700,1612345298024587305),(703,13282160193960348811304),(704,15436406921),(706,856755455849084218238610710554),(707,32989308600346),(708,269902968788146322503121567778),(712,100616052662414),(713,1040449725315604622),(714,130305953980587),(715,8670992143371145175206),(718,113254932553775),(723,32947139713123221101887532),(725,1058472920119418994),(738,4026990623),(741,2069053383298060412922936460328966),(745,62128313008160),(747,134704335839346),(748,124808731189362),(749,15168397426),(750,134155586650226),(751,134154512908402),(752,2028466292051599846406918072688663),(756,1675403390463148084),(757,117269752556261899925921871),(759,120410617389210),(764,708172733763010338040922243103),(768,481918149437308975),(772,129207784661199),(775,1053962721878794287),(779,126454441230369),(780,1751936541212622854),(781,120407261962393),(782,1769950939722104838),(783,1787965338231586822),(784,14315123789751604543522),(785,277330306866150144393750085666),(786,1823994135250550790),(787,1842008533760032774),(788,15089887040847405711394),(789,3449143),(790,4169432579003828797472),(791,6174670880),(792,3547451),(793,120960977199218),(794,100616455241817),(797,3318031),(798,193520221216800),(799,16926990841650492131721238),(800,64987511112381206024683534),(801,1040449724912812182),(802,193519885615136),(803,14462634693044667080710),(805,4169360520860974448654),(806,3514649),(809,3514653),(810,62128313196576),(811,409860003831472142),(815,87421510402081),(816,3547423),(817,14499591230488700059682),(818,2211005499581924213504224828604426),(819,14794739135668052885538),(820,14499591248083033849922),(821,3187043),(822,120410215088287),(823,3186983),(826,986406526230118514),(827,65893430880491858892677145),(828,120410080764018),(829,55497419007054343473973257905663180870),(831,986399382491603098),(832,837755300114530336),(834,463901001343385614),(836,69521277926230652866912298),(838,968374535870169230),(839,4482848325663525781442146834940040),(840,14206428078128464511811598),(841,2892087),(843,1099007517198532722),(845,195611453197918226425913270294),(846,3547447),(847,3383611),(848,3416379),(852,247606446115881701997610811420),(854,16443400371),(859,3547457),(860,3187015),(861,15052993573043837698114),(862,14647165200672710262850),(863,116562259992721),(864,3318099),(865,14942313105852063088706),(866,15052993570294320398402),(867,14315123812294747291714),(869,1441214006924009504),(872,12618090910408166268998),(874,1058466322848104590),(875,10551893412126692425745),(878,3481935),(879,3514703),(880,1396163716931960857),(881,127008761110697),(883,990912329042026610),(884,10551929453568162258970),(888,3449175),(890,3514711),(892,3383643),(893,1058472920589369458),(896,3514715),(897,247616118703174372530829410332),(898,391851652568793113),(899,1441184319908610073),(900,396364600662482975),(904,1269849),(905,963872580207853600),(908,67133518563449852033142546417290903586),(910,391843406298734618),(911,3837319114888812216342),(913,8707921672962785788108),(916,12765628834200420999194),(919,3416427),(920,3481963),(922,62128246087712),(925,1441184320109936669),(929,517946946456313882),(930,963870386419859479),(931,1657386792527913040),(933,3416435),(934,3449203),(941,259998541189180248672323338274),(944,968370137823649937),(948,120410080772283),(949,1053945129088696474),(951,522474735406604320),(952,1040455771018895529),(953,118761685508210),(954,127008761372879),(955,424),(956,4243215057748501389391),(960,711647909720096798),(962,1585329197416046624),(967,117570471175457090184601610),(970,8523364149784896331926),(972,247724370401951767),(974,102815746965618),(975,1035946125620854898),(977,102265051283517),(983,819742003263963166),(985,684594975807381527),(986,5903665253401217867913),(988,13208904686951492796474),(990,1062978720179241074),(992,842273747042017394),(993,199018853261347),(998,7933018773990558343304),(1007,8080646800015688802418),(1019,842273746773524594),(1020,945869733147590762),(1025,279804675123404140096965189666),(1031,124259244089458),(1033,1058448728716075162),(1035,824246703410585742),(1037,1040455773099507878),(1038,932333094467453073),(1039,416),(1041,14905419600110645796898),(1042,34155954825249611701420046),(1047,432),(1057,117660227149882),(1064,986407080079966322),(1073,16376414322),(1081,118761685704818),(1082,353),(1083,1666451723256750181),(1085,113259361976353),(1088,120960977182834),(1094,1099002568590942322),(1101,124256962101362),(1102,8523229028602338467990),(1107,1058466321506164850),(1108,1058472918307479666),(1109,120960977428594),(1111,127008023109787),(1112,1504246261309063238),(1113,1504264403250921542),(1114,119856431841313),(1115,196819561537571),(1117,119857371365409),(1118,113813010628689),(1119,1058466322848489614),(1122,128653464518689),(1123,11142342353119804121105),(1124,11437373169657520111647),(1125,3383655),(1126,1058459725644046478),(1127,3383583),(1128,2629919),(1130,118761685926041),(1131,102816283074587),(1132,126454038577241),(1133,4026925088),(1134,10201464921),(1136,12617998487),(1137,932357836364963985),(1140,3449209),(1141,2941215),(1142,2066251526631850197006),(1143,4169428079802247929888),(1146,1058466873409683663),(1147,124259512279154),(1151,96722109187342873920225336),(1152,3088737),(1153,102816485294234),(1155,5906235424),(1157,3837386686476415598630),(1160,428),(1161,103366643654770),(1162,1058473471284396146),(1163,17594266599438),(1164,1053944579131490446),(1165,128653061865505),(1166,3959816221),(1167,175925887426585),(1168,119860592590929),(1169,12617998506),(1170,16926990787607296603275286),(1171,7785349176),(1173,3481959),(1174,517972787932479526),(1176,121510733004833),(1178,6973711533054328791094),(1181,11806970149549589790752),(1182,62129319837744),(1183,11142315338119512449038),(1184,1040449723704721522),(1186,7969961801733878521992),(1188,846779546565058674),(1189,11142297321521979711530),(1190,32989308665882),(1191,747786512751789650465547075598),(1192,515045622238861879591110434838),(1193,119857237327965),(1195,1053944570674798635),(1196,114363101986887),(1197,10738720910),(1198,303),(1199,1040455772025569327),(1200,1035927981598785678),(1201,8486434619096563007647),(1202,508955691529404448),(1203,1855545174252716064),(1205,170427993702438),(1206,8634058129426230091926),(1208,411077715929231053555777641852316439298054),(1209,4026990624),(1210,2629947),(1212,2213825479221526577166),(1213,102816283861146),(1214,120409073991837),(1215,932341340871843994),(1217,3514721),(1221,86322065391674),(1222,420),(1223,120410416455834),(1224,118210050654367),(1225,3481903),(1226,113260301525022),(1227,1058449279075868826),(1228,101716571013289),(1230,12550774954),(1231,3383607),(1232,986403777719517217),(1233,3209985700644386029599),(1235,26599578080272879938953242),(1236,100616455323807),(1238,120409074057373),(1239,61146779980865764650456421484267634754),(1240,463901001410535438),(1241,3547439),(1242,12064621012759039246370),(1244,1040432131183337622),(1246,117659958714422),(1248,3514655),(1249,14315123807345938333762),(1250,103366643802285),(1251,129207784300717),(1252,102815075917977),(1257,842269349196808334),(1258,120411020517526),(1259,932341340804694166),(1260,15532671977602480005158),(1261,14315123792500383612962),(1263,134155183431741),(1265,32039412254177977467789318),(1268,968388282987126926),(1271,119857237147681),(1272,1441214007192518703),(1273,571992983282041853086264336499),(1274,1612350795918393382),(1275,2066251526631850164238),(1276,846779546565034098),(1277,8633787858466026315806),(1278,571994192503022884788084400151),(1279,2213875027614258954266),(1280,747786514412194790885234630746),(1282,23878056036510077672480790),(1283,14430150809),(1284,7018293144695921463842028973703194),(1285,102816686727321),(1286,3481969),(1289,1044962122311000233),(1290,7505070978810781986970028349177906),(1292,13825605713),(1293,85772108242972),(1296,1053962723422486682),(1298,103366643867802),(1299,8486484158686758821927),(1300,119856968712281),(1301,3039543),(1304,1040449725315604594),(1305,6980042808),(1306,1058456975590146147),(1307,102816753819802),(1308,11031603344631304355874),(1309,1666447868322136114),(1310,2028404386284037923462673126735878),(1311,12550643826),(1312,264949393987766175309473579014),(1313,1693416687716180024),(1314,6862832853051513225232),(1315,11142315338119445266446),(1316,7933005263191676231825),(1317,255045873673483133110347685898),(1318,1053962173465280654),(1319,8670987648019868377263),(1320,981886983817895994),(1321,247614002861602096447494873094),(1322,118207567044679),(1324,13208332681418425950255),(1325,708163969013839053447290413078),(1327,124259243876466),(1328,12322906976431257542726),(1329,129208119681138),(1330,118208238706845),(1331,1585314902959194137),(1332,1058448728514576498),(1334,986407080079573106),(1336,1040432130981847154),(1339,10469900321),(1340,129207382008015),(1341,1053962723153674399),(1342,4169360520860035047456),(1343,103366643630231),(1344,120960977617083),(1347,96218677321870),(1348,11585073225236054728730),(1349,109411771653779054783848495),(1351,8634112154473641828406),(1353,102816283877533),(1354,26391433527334),(1355,58830449360938),(1356,62128581705807),(1357,34458075595187426402336840),(1358,1058466323049865370),(1359,11678122033),(1360,9664077871),(1361,1396146124410445865),(1362,14765744330),(1363,972895730905194646),(1364,8671010163818981802098),(1365,3449191),(1369,1657386792527913008),(1370,846779544954421390),(1371,1657386792527913007),(1372,1693417237404647449),(1373,65289410557456870878118033),(1374,87421577461793),(1375,11437499272096421175334),(1378,8634058098081557733406),(1379,1035928531287408799),(1381,109412029908202684592807978),(1384,247615514018881117783834509318),(1385,1585329197147226129),(1386,8634062633025789968498),(1387,129207314784410),(1388,1058466322915647686),(1390,2028436574840827119644608366379039),(1391,409875946682949654),(1392,120410617782426),(1393,1288077324264357913),(1394,846816880043695580120248672326),(1395,990895282853224588),(1396,2028466291749516060052333485178886),(1397,6174736416),(1399,1441251946517626912),(1402,3246987262537337356310),(1404,70730646787462470421659686),(1405,1040428282691272873),(1406,3394610785512663023642),(1407,856725236208822013031818412063),(1408,13355929156955920621615),(1409,10551803340134145040406),(1411,1040427732532715665),(1413,1040449725517127830),(1415,62126098341920),(1417,3652689537967054733318),(1418,129207784661197),(1419,129207784562893),(1421,788217356233130129),(1422,932332544308986001),(1423,2332724718724998253256490438705158),(1425,13208386732862775025702),(1426,120410952958111),(1428,17594266632214),(1429,26296202859679909463449626),(1430,1657386792527921231),(1431,32438948806682),(1432,14362542169),(1433,7261682063565781206096727329161263),(1434,2292159900726805154420820583661600),(1435,15089945614031377539106),(1436,30790016974870),(1437,47832447205401),(1438,409860003831472150),(1439,14942159963120948469775),(1440,1044962121573064870),(1442,1035946125889749142),(1443,819741997626818590),(1445,157792602619936),(1447,1657386792527716399),(1448,86871619870750),(1449,927843783725760544),(1450,8782530966338077492384473463119886),(1452,1612350795918622790),(1453,8486322008206566809616),(1455,1058460275534569670),(1457,12765561280205473407007),(1458,7933054830278254051511),(1459,1040432681274695830),(1460,4243233054552609906714),(1462,100615985512590),(1463,73752592536779443454320793),(1464,102265050841121),(1465,767579045237236939775961128998),(1467,118761684885527),(1468,901329760518984575619112189995),(1471,827042477460455760500823244872),(1472,33853944681719847509622818),(1473,193138595101796550231355113478),(1474,972895731106177177),(1480,127008761258150),(1481,118761685827735),(1482,14497276102),(1483,4206317070399367184467),(1484,517963990832963606),(1486,104576326557677773400432651),(1487,121508585685146),(1488,8043618172539943247899),(1489,19109680905700217568058613775313666079),(1490,1504253408134668358),(1493,916177787583101432530488442964),(1494,981870488190181403),(1495,65893320177534707198853134),(1496,62129319895096),(1497,120960977182803),(1498,1630361895557636173),(1499,8560329705972183711912),(1500,1245217),(1501,124807254859944),(1503,13577839586018541125680),(1504,927827290380279867),(1505,7748434238013682426006),(1506,101167351980187),(1507,126454307012641),(1508,127008090284233),(1509,120960977158219),(1510,100066161795102),(1511,10604380193),(1512,247605539200129040543652315146),(1513,63779392733266),(1514,111229698818183583326920775),(1515,102816619479190),(1516,7600878300365559554063),(1519,13097638680886774136866),(1524,981870490338172944),(1525,10551929453568162258958),(1526,3506207),(1528,127008090284239),(1530,8080367507011749019670),(1531,1062970472500002995),(1532,6789108968389319205000),(1533,93696068076206599713513494),(1537,123314123359377918959812633),(1539,127006881923177),(1541,968376734893449369),(1543,86441553801713007995387935),(1544,96768767614991),(1546,100616052662429),(1547,8670987648569691291822),(1550,4219253764885110406635521900691482),(1551,12323478933583866413070),(1552,13355924648406880313355),(1553,127008760987814),(1555,101167351988383),(1556,1441254696504721440),(1558,13355924648408021327914),(1559,129205234262191),(1560,62871780364736984255660168),(1561,69519064483545852848431127),(1562,968375087236792473),(1566,1693417239149862968),(1569,120410080764061),(1572,968374535332282392),(1573,120410617364555),(1575,11437499272096421175318),(1576,102816485359770),(1577,113259898961952),(1578,71946777681974904163101240706308759581),(1579,8486430115490425069607),(1580,8634004010904221769771),(1582,96768164479022),(1583,8633913996085943459883),(1585,481918149437284378),(1588,1035927977369919527),(1589,65889888668765151050661916),(1591,1441214007192444960),(1592,128653330300961),(1593,16442392632),(1596,14094090329),(1597,102264782405689),(1600,3691380768),(1602,421967084667289578646179748031015021772834),(1603,12550856861),(1604,413),(1607,846779545021571226),(1609,269902968788123807254300688418),(1611,13873626945170107203636),(1612,12282282041),(1613,517972787932512298),(1614,289712427748052570811331387426),(1615,3394610784961363705887),(1616,2312459641490674747247342876098591),(1618,747805852612901954708832616486),(1619,1058466322915647503),(1620,100066027577372),(1621,8670956117324985655441),(1622,127008761110703),(1624,3758489632),(1625,411078048925814595148352666896638757109794),(1626,8634008573885262643345),(1627,767611684168065468537604784168),(1628,70730683775565250262589585),(1632,247606446115877198397983440924),(1633,108202661326189092844003375),(1634,1115127104275570395223909618900013957127421958),(1635,1058442131310518414),(1636,12215058489),(1637,63777580441625),(1638,10551893420373096783894),(1640,824254950418817166),(1641,62126433886240),(1642,34458555287103332944461856),(1643,32039965665507388009037830),(1645,123616354679158742280585245),(1647,100065222270992),(1649,62129319903288),(1650,1040455770481967273),(1651,15052993575241854238749),(1654,25233760344),(1656,130872972157180921396854798),(1657,8043744286519219970071),(1658,409845160357371918),(1659,8117346603139205382289),(1661,8043618185727237677083),(1662,66498483964537087903039633),(1664,16949685320931284633034605010952142854),(1665,10470162465),(1666,206715166056503),(1667,1585329197147217937),(1668,990890335050899596),(1669,8117288054694580789388),(1670,113261912113209),(1671,93468018745393),(1672,113260167282721),(1673,539769061058762446553242501160),(1674,33853022344527157685223464),(1675,7674566190327541407759),(1676,48384350666774),(1678,8043708259925788049435),(1680,108203104088588605979025455),(1681,13872987473606244515896),(1682,7600896314764337471503),(1683,1053944574902657067),(1684,1288061931101593622),(1685,10201464865),(1686,10604445729),(1689,1035941171509780551),(1690,113259898937422),(1692,83572548116496),(1694,102264782659642),(1696,86871620321313),(1697,127005942538286),(1699,127005874397230),(1700,11806956639300933353504),(1701,104576031409769848825667615),(1702,1040455773166624918),(1706,1855545174051389472),(1707,1585317101915709472),(1708,134156257820765),(1710,117657945636953),(1711,85771571306524),(1713,14362214489),(1714,10551803340134145040398),(1715,50582836731921),(1716,1360149213027319846),(1718,508955691529273361),(1719,411078048925822023393198867443441444667426),(1721,102815008759953),(1723,116010759012502),(1725,102815075917981),(1726,102266795671609),(1727,8782530966338483356790589680271374),(1729,6174728272),(1731,287),(1732,17044175241230),(1734,481917599077490714),(1737,12214730809),(1739,101167352111254),(1740,12282355879),(1742,1040455772025577647),(1743,824258249557745814),(1744,15827824379233628250182),(1745,12765664862997775466522),(1746,837732760126152755),(1748,8707921672962785812686),(1751,62129386946608),(1752,127558851780647),(1754,127558852329543),(1755,981886980864598043),(1756,517946396431958042),(1757,7018293144695921571928420030791706),(1761,833266547921461360),(1763,792375319070627035314632597536),(1764,1058448728514699406),(1767,12322780866295170981919),(1768,91268995489841),(1771,1062978719843836079),(1774,1540278906014588953),(1775,113811198836895),(1778,936862535235526801),(1779,1540347076943732806),(1782,7932928700348474990728),(1785,927828392173494287),(1786,12618036865563303231567),(1787,1040432681274695833),(1788,644071375254183978),(1789,8486322015906839584791),(1790,102260017848378),(1792,86871619608606),(1793,968374537144442910),(1795,1657386792527724591),(1798,3800385095994014294027),(1800,8634112156672665083962),(1801,5839126560),(1802,91277847448039477437923375),(1804,14905446625006609326090),(1805,193528878260256),(1806,108203104115611853010690095),(1809,30225580672271335360290833),(1811,95667175751712),(1813,10604118049),(1814,100617260753046),(1816,129207314800791),(1818,62126165450784),(1820,62127776063520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a438a86b7123d 0xa6c05183231526 0x1dc41d84891732 0x222c034887f1aba) (w 0x46400e87bb0036 0x23b200ec039109e 0x1fd403c8a9f008a 0x36dc142863e8073)) (q (w 0x2de46164045909e 0xb742e240698782 0x743fa829905aa 0x32844524077818a) (w 0x222c51881f310e2 0x1fd40b982bd0036 0xa6416a407d803a 0x13b464f40d9818a))) (q (q (w 0xe40c6803315ce 0x1fd40b9801b1116 0xc8c4a4884f003a 0x3646e182dd00ee) (w 0x31414c887f1c5a 0x8c03e80788073 0x252442780391c5a 0x1dc19180c50532)) (q (w 0x146c63c8c728073 0xb3416e8dc3012e 0xe43d18a0b052e 0xe606280770646) (w 0x21fc6ae80b115bd 0x119426540778f76 0xa40d386eb089a 0x198437c814909b2)))) (q (q (q (w 0x2b7c57e87150e16 0x34c43984a90092 0x254c03b848508c2 0x6c445880d0fb2) (w 0x1eec00e87f502e6 0x34c26b40498072 0x1de01c829908c2 0x1c142ff839b08a9)) (q (w 0x23a444b82f51572 0x233c38585290cb6 0x1c1c0b9887f15c6 0x233c3578c87109e) (w 0x1dc43f8d5d15c6 0x5cc01c87bb0092 0x743fa801b1116 0x14a415184548073))) (q (q (w 0xe5c474870b0bfa 0x2bd4595865b119e 0x5cc05c86e9134e 0x358c41d88971b26) (w 0x1fd400d888b10fe 0x1152024c039003a 0x17fc29482a3073e 0x233c474870b0bfa)) (q (w 0x51c57a863f0cb6 0xab4185884e80ef 0x177c22a827d0536 0x17fc29685e3073e) (w 0x1a84474870b0bfa 0x225c32c865b119e 0x6c445804908c2 0x55c01f843680fb))))) (q (q (q (q (w 0x1b1c35e878f0dca 0x28ca058c00309de 0x14b405880d9873e 0xf7c4458897101a) (w 0x126403e814910ea 0x1eec23080ab0942 0x6c4458077015e 0x20ec00e87f5112e)) (q (w 0x2bac6c980490072 0x7471540398072 0x235446e40398072 0x12423080390952) (w 0x1260018a408073 0x1203bc0030c3d 0xc31240058006 0x2c6001862680fb))) (q (q (w 0x1c0a072c003135d 0xc36140e98006 0x40e00189c28203 0x19a2085c0030d89) (w 0xc30c413f8006 0x52e001861c8287 0x81a017c003005d 0xc26441518006)) (q (w 0x5560018a4a82a7 0x25c20b0c0030eb5 0xc59f416d8006 0x5d6001878e82e3) (w 0x111a0bdc0031479 0xc2d3417f8006 0x63e0018ce68303 0x3ea0c9c0030a15)))) (q (q (q (w 0xc66a40fb8006 0x69e0018b548343 0xaba0e5c0031afd 0xc18642078006) (w 0x8fe0018cc4845f 0x2b72003c003000d 0xc35d42578006 0x9ae001846684c7)) (q (w 0x315213fc0031705 0xc401429d8006 0x49e0018126855f 0x300a158c0031c45) (w 0xc1d042b38006 0xb4600186c68573 0x2cd216bc0031745 0x1a7416440038006))) (q (q (w 0x20ec03c8c69105e 0x23845a58ccc85db 0x233c0a442f18156 0xd3414b86af01f2) (w 0x302c3fa42f185e2 0xc3653b8d2b02e6 0xc5e03c825d04b1 0x6c28a8a3f0fb1)) (q (w 0xc7e1aa84a9061a 0x2eb2195c4611615 0x2a43fa8039147e 0xb3c19584f300f2) (w 0xc3400d831f0802 0x297c534853c863f 0xbb2196c31f011e 0xc7c055832d1b26)))))) (q (q (q (q (q (w 0xe32196c401059e 0xc7c06587f5061a 0x332a199c401059e 0x2ce413e85df0bc6) (w 0x1eec1728bf10952 0x24c05580790666 0x1004167883b063e 0x19dc470432d865a)) (q (w 0x31c3fa883b0f76 0x1004167832d0152 0x25ca196c31f0036 0x9f4186814711ae) (w 0x364c4888b391382 0x1fd441d831f0156 0x32c3fa43338152 0xc3427f843f0f76))) (q (q (w 0x6c445880d112e 0x1e441d831f0156 0xc3619688710666 0xc8c0b582f505e1) (w 0x1e43dd87f51be6 0xb3406680d511c2 0xc7c1968871061a 0xb3609e8ba082d7)) (q (w 0x9aa178c0d31281 0x2a4079416982d2 0xc16182824684d7 0x26cc0a4830d869e) (w 0x244441789c10d6e 0xcb607e8586863f 0x337a0cfc19f039d 0x73e46d834d04e6)))) (q (q (q (w 0x1532199c82f0d6e 0x88c311435d88ae 0x17146588425055a 0x5cc70989271466) (w 0xe7e22e84e686e7 0x4ca1d0c1430205 0x29544fa43af812e 0x2fec2fe43cf99c6)) (q (w 0xf14610440585ce 0x6f40a58670878b 0x10960a18620837b 0x225c427842f864a) (w 0xac1854437901a 0xafc594402b8612 0x2cac28442bf929a 0x36dc4278285008a))) (q (q (w 0x8146e3823e8887 0x36e432b86af0d3a 0x225c6408c89105e 0x25ca223c8a5101a) (w 0x2d44458447064e 0x111e4278db7008a 0xc22226c1730fc5 0x18ac3188c4f068a)) (q (w 0xc26142898d105e 0x74222ac42909c5 0x67c48c42b98572 0x134c134419f8432) (w 0x4b6068812c8433 0x18fa134cda51075 0x2d9a22bc2eb015e 0xa1422b4459913a))))) (q (q (q (q (w 0x2a244ba80f688af 0x11c60ba82d088cf 0x171446d8653024d 0x49e5f68aeb0c5e) (w 0xf8c31740ff81fe 0x244436f84230816 0x307c490840c87c7 0x11de0a182d08847)) (q (w 0x22c4205800f0732 0x191a1ccc15709a2 0x12dc081440b8296 0x27040ab81750bc2) (w 0x75413a447b9222 0x32044b58325064e 0x109c03c427581ee 0x121e0d3882e8903))) (q (q (w 0x5ea13bc277179d 0xc2c2c381f903fe 0x6720bdc82f0c62 0x52c364430b82e2) (w 0xf3c05582c8892b 0x31c53643cf836e 0x150c2458bf08963 0x12e61c5836e8917)) (q (w 0x1e225ec1850f2d 0x7ac11644c79232 0x268212cc25904b6 0x2c94060845f022a) (w 0x6d44b544c982c6 0x2a8c2aa871900fa 0x1d742548ced168a 0x1d34417869d1912)))) (q (q (q (w 0x7e40ff8079131a 0x36e41428b69032e 0x1e404b80f90196 0x103404382488997) (w 0x244441786df1366 0x3ac1b881ab006e 0x2b1c5b281ad038e 0x89414689a9184e)) (q (w 0x1e45b881630996 0x344401e80cb1636 0x2e1426184990982 0x2ee4681809700be) (w 0x103c1e08c70806f 0x129c1b889110dbe 0x344401b879f14c6 0x32c681803d00be))) (q (q (w 0x13244f780971772 0x2ee4065816302be 0x2ee4065816302b6 0x21e35f841a806f) (w 0xada01bc0e7006d 0x39e07880ef0032 0x3ae1fb83fb1a15 0x3be4a280970f69)) (q (w 0x2f3c0608163092e 0xfaa078c0371a5a 0xee426488bb0842 0xb6a0adc03706e2) (w 0x23146d485631a12 0x12641fd83f902b6 0x33407884a10936 0x13240608d2d02c6))))))) (q (q (q (q (q (q (w 0x3c61d28391006e 0x3aa0adc09701d5 0xfbc0fb8db901f2 0x58c6d4853b087a) (w 0x8941f588c5089a 0x22ec1dc842106e2 0x34b406083a50722 0x10f2075c4c9006e)) (q (w 0xe9407880eb07f2 0x58c0ad84a681d7 0x31c69684990182 0x3c601b8d2d01d6) (w 0x3ac07880c70949 0x39a075c0371a5a 0x141430a8b6f0126 0x16e461e85a10bc6))) (q (q (w 0x15cc644873d0eba 0x2f3c0b18023179a 0x5cc0608d2d014e 0x2fc4053c6171c56) (w 0x10e421d86bf0932 0x108401b8d2d179e 0x18403c40e781d6 0x106c06d819e81d7)) (q (w 0x14940308961014e 0x38ac1e78ce300f2 0x5cc0118225179a 0x20bc4c6869d1556) (w 0xdc30b80e7179e 0x2f3c0b180c11492 0x14c420840a7806e 0xdc4342856103ee)))) (q (q (q (w 0x2aac4668b5f007a 0x291a06dc1b7131a 0x36c4628e151a2e 0x26cc0118225036e) (w 0x11340b18079105e 0x13041b780350c2e 0x3040738bcf0986 0x6aa06dc037014e)) (q (w 0x6413b8ae7067e 0x18403f808303b6 0xdbc01a816301b6 0x39c5e784c30982) (w 0x34b401b80a70182 0xdc696407f806e 0x29e314810a8107 0x15e42e685e70bca))) (q (q (w 0xdd41b08225050a 0x168c2d28b5906e2 0x2aac2b988b70a66 0x127a06dc549131a) (w 0xd8c063839101de 0x2f3c06081630e46 0xf0406d858a81df 0x168459640db8a66)) (q (w 0x15cc06d88c501de 0x322439e88bb0a7e 0x185c40f874b0e5e 0x1fc041844d0772) (w 0xdc71584c9006e 0x27c1d78b4481b7 0x12642828035018e 0x3045e780db0986))))) (q (q (q (q (w 0x20c03f803702c6 0x3be063879e81b7 0x1fe03f808301b6 0x12841b7809719f9) (w 0x20e063809f140e 0x2e5a06dc4c31575 0x136426d858b08d2 0x244440f87010e5e)) (q (w 0xf741e083ff0b42 0x3e42aa8a63118a 0x9ea078c3b91176 0x1d0c11289b900d6) (w 0x1ae19181630476 0x244436f87010b09 0x3c403583ff0776 0x22ec25383b906e2))) (q (q (w 0x25c04a88af089a 0xd4099813b01f2 0x121406d836f0a0a 0x39c01b84c902c6) (w 0x27c03f8a07018e 0xdc0608037179e 0x4c201bc0371a5a 0x141a035c0a5066a)) (q (w 0xdc0b180330672 0xce5e780c11a5a 0x646f681eb0d1d 0x27c03581330356) (w 0xdc0b18113018e 0xcc5e780c11a5a 0x6ac148835680d7 0x27c55d801906de)))) (q (q (q (w 0x12643e68113018e 0x2f3c019806b006a 0xdc0b18d2d0182 0xcc0b189908067) (w 0x6245324033806e 0xde1338486806b 0x1ae2528551094d 0x246c0be82a70fad)) (q (w 0x1e203fc163118a 0x12ec07240a59bbe 0x2cf46ab847a81b7 0x2ca2073cc890e16) (w 0x1b7c278839908f6 0x244425d862f1382 0x202c43786550852 0x3c6452807f1126))) (q (q (w 0x602017c053005d 0x16e4452413383f2 0x322439e85f10302 0x4ee28f84b70976) (w 0x2eac55f85590a69 0x1c6c0c784f10d52 0x67431486c10202 0xb1c5bb85ce82b7)) (q (w 0x17ec0ee815b0502 0x1d74449880b0276 0x1a7440f874b1912 0x12dc25d84a9105e) (w 0x4ee11184af10fa 0x76e2fd85b71149 0x76c2f384091149 0x24ec4b9813b0c5e)))))) (q (q (q (q (q (w 0xaf4449880b096e 0x4ee644875d0d5e 0x76e006800f1259 0x1e20eec20d00f1) (w 0x372403c41eb93a6 0x8ee1418916841b 0x17e213bc3271add 0x9ee03c83a311a2)) (q (w 0x1242141c34100f1 0x23a431586f1080a 0x2fb416b8da0851b 0x941f38358856f) (w 0x2bac37a8397001e 0x244468c8b29122e 0x2e644028883120e 0xb5e1d18078801f))) (q (q (w 0xe5c1e686b905a1 0x2bac48386f50da2 0x278c0a443359222 0x1c044e083e11b46) (w 0x4146c443399222 0x6fc338814b009a 0xa1462782cb05d2 0x222a174c82f0d3a)) (q (w 0x174c3fa433f889e 0x2dc0584341979a 0xcd428883e104c6 0x21b432a88a084c7) (w 0xd66218890686af 0xd8e0cb81950495 0x33ec1318b9d0cad 0x70c48887011052)))) (q (q (q (w 0xdd6224881f0e96 0x70c1ba80b90a21 0x112440f874b10ee 0x26f40bb4375817e) (w 0xe8e4218b528723 0x6821d2c6e91b75 0x9645b343af895e 0x20dc41981a0879f)) (q (w 0x37d41bc84ce87bb 0x241c25e887b116a 0x1b7c644870b1432 0x2f0a1f7c9110dea) (w 0x118c14c80c5022a 0x2e41af882c87ef 0x14e4058871a86bf 0x92c4ab824887f3))) (q (q (w 0x72422c83ce87f7 0x1f140b48830879f 0x5a641987fb1052 0xffe317840309b1) (w 0x524055803d079d 0x100e48889c11652 0x211c414850f08f5 0x101648889831aae)) (q (w 0x1ccc2a280691125 0xc943b781c080d3 0x4a4338857f0bca 0x50c0a5872b0216) (w 0x50e13080110162 0x27040ab88330741 0x5d403443a19222 0x13bc28783a101ce))))) (q (q (q (q (w 0xb644c18d5707fe 0x5240298b2902ae 0x18d2034c9111382 0x7cc05f4157819a) (w 0x11d21ffc0ab0172 0x70c66b440f807a 0x2fc224812b1b46 0xf402580510a86)) (q (w 0x195c380874b0156 0x424488881f167a 0x754102823e8823 0x36e455f80b5064e) (w 0x2cf432b84671902 0x3474437882d1a1a 0x4f443488011082 0x2fa21cc82f0d3a))) (q (q (w 0x103c32b443d8906 0x55c69a440f967a 0x112660e841c82af 0x1b7c03c83990805) (w 0x244471c862f1382 0x213c1ccc4290caa 0x211442387fd1082 0x11a6084840288c7)) (q (w 0x26e223ac1090902 0x100c03c44818156 0x121e06983ce8907 0xf40698d770c81) (w 0x102a069c1c9090e 0x12c02882f504c6 0x1e401b8e35167a 0x21c4434880108d2)))) (q (q (q (w 0x42415e855508ea 0x9de177827688d3 0x18d2241c4270905 0x1e405f80cd0392) (w 0x195471c8e131452 0x11a4433888b0852 0xa0421540cd88c6 0x320420289731672)) (q (w 0x20a46be884f096e 0x211c3fe8b531082 0x39c25d85e088c7 0x6345e4808281cf) (w 0x364c07380448107 0x11641d880d112e 0x604596854715a1 0x11041f588b30386))) (q (q (w 0x9b425284a106e2 0x1d2c02980ab017e 0x12dc4b286df0e7a 0x18bc70984a90976) (w 0x322440f8657167a 0x11421486551222 0x78401f8470808b 0x20c3c6827311da)) (q (w 0x12a425d8bc90a0a 0x18fc3d68bc1017e 0x115c233844f0ba6 0x20044168d0d050a) (w 0x424022887110d2 0x20a01fc0cd08c6 0x2fc3c8804589da 0x18bc2548a2911fe)))))))) (q (q (q (q (q (q (q (w 0xb9c22786b704e6 0x20bc64084290caa 0xfc433888b1062 0x259a01fc13d019a) (w 0x1a041c273086a 0x122c3d48c7b1a7a 0x245c288803d017e 0x1ff442384010aaa)) (q (w 0x1adc48889c10c9a 0x1841e74007905e 0x2ac0a2803700f2 0x1ff44238107000e) (w 0x1e64480830f12 0x12c2a18263017d 0x33603c80ab007a 0x1c2018b290292))) (q (q (w 0x10042aa89111382 0x210a003c7fd108e 0x213a0f0c4a917e2 0x351c0e64007800e) (w 0x1ff442387890562 0x1c42242b1909e 0x100c0664007807e 0x10042aa8657167a)) (q (w 0x33640688970212 0x363410081991add 0x1044177832710ee 0x1b2c637854304ce) (w 0x1d2c01e80ab00f2 0x2cf420186b71366 0x1554417881f0cae 0x66608482bd0802)))) (q (q (q (w 0x12a42578bf1017d 0x332208c5d307d7 0x336003803f0332 0x2fc65885f5001d) (w 0x121c6e885cd0156 0x1842988303079e 0x3e0e48cad0806 0x22240a7c465029d)) (q (w 0x80420e841b1a26 0x35bc6aa84210862 0x99c71c803d05e6 0x3c03c80371c6a) (w 0x35243c88327064a 0x1adc4d980830e96 0x15544178c89103e 0x201400382bd007e))) (q (q (w 0x1e066888b1106 0x364c221803d0cad 0x1c01f883b109e 0x3366be85d2801f) (w 0xdd45f884a9081e 0x1c01f84010aaa 0x784066400f801e 0xb9c21e85d28333)) (q (w 0x3c4458831089e 0x1e0b98007007e 0xa143a183451671 0x195c01e848a801f) (w 0xd162578b98807f 0x20ec073c0e71679 0x203442788710906 0xdd66db888b112e))))) (q (q (q (q (w 0x402207c3cf00f1 0x32b2221c19d09de 0x1ff41cc44578a76 0xc2a1ccc475108e) (w 0x334c17782f3064e 0x100c03c8e3508c7 0x20044208d1d0cae 0xe6609e839910d2)) (q (w 0x384c2548873017d 0xe6449088670caa 0x12dc150842a8733 0x101464089731672) (w 0x20a43fe88470caa 0x352c07844679afa 0x128416c84410742 0x143c70980bf03e6))) (q (q (w 0xf843c284a908da 0x14c08484290caa 0x1c2c59e80ab0cae 0x1cbc48887011912) (w 0xdd41cc8467103e 0x145c13f40f1800e 0xffc54d870110de 0xf8448881cd0016)) (q (w 0x20044348657167a 0x174c25d84b71082 0x20b410a8d0d089e 0xe6409e80f11a3a) (w 0x2e92078c00706ea 0xca42528c6b06e2 0x12ec25b80bf0156 0x8d44b986df0952)))) (q (q (q (w 0x244432a844f0c5e 0x20c449082e7108a 0x1c1cc80f110ce 0x36dc01c40f186ea) (w 0x12c218847685b3 0xdc71c8aeb00a2 0x1ff40f0845700f2 0x65c1874375908e)) (q (w 0x33b4224828715d2 0x191425784210862 0x1c2c417863107c2 0xbcc143cc890eba) (w 0x12c05581f3017e 0xa94193803d00a2 0x38d46698657167a 0xdd4084845700f2))) (q (q (w 0x87c2c641f3857a 0x19ac31485b10a6e 0x40c08581531a92 0x13bc35b875d0e5e) (w 0xbbc179842d0862 0x2bac4178c89103e 0x78442685d3120e 0x54e2aa88470ffa)) (q (w 0x2ac2a18287017d 0xbbc1798327007a 0xc7c028804b167a 0x1e471a8cd304ce) (w 0x7cc0a981090806 0x3c415e800705b2 0x151c2a485ba82a7 0x106c0a78d1283e7)))))) (q (q (q (q (q (w 0x10842168431083a 0xbbc1798327007a 0x334c133831f1c72 0x222c22b80791c6a) (w 0x99c1008d6e829f 0xc9465a80791c6a 0x35245008791064e 0x322435b89b30106)) (q (w 0x15540a78889105e 0x201407882bd000e 0x54c44588451106 0x54e0cc884e829f) (w 0xe20ccc14f01e2 0xa1e0cc8109000e 0x337c5fc818d0f69 0x2cf40b480830156))) (q (q (w 0x332417382dd1912 0xa1c0cc814f14c6 0x26f42e94169800e 0x245447482fa85b3) (w 0x2cac0d6865b04fa 0xb641ff8925181e 0x5a405f81090a76 0x14ec0cc82870eea)) (q (w 0x1e0a780f1000e 0x12a42e9803f1991 0x1c4117403f97e2 0xf8427784310216) (w 0x1fec41c8c9f1c26 0xb9c17782f31066 0x2e459e40718212 0xfc05f807105b2)))) (q (q (q (w 0x1c0a780f1050e 0x113c05f40078332 0x1e440308542807f 0x73403c80ab19e6) (w 0x20c41738b0f046a 0x53c00388451116 0x72448c400781e2 0x1e0b9800680e3)) (q (w 0x6ac0fb85ad0f79 0x22a40d681c71ad2 0x53e03383ce81e3 0x19cc38c8a2b196d) (w 0x666128867e82d3 0x210c069c0d300f1 0x210421486551c72 0x112c0b441cd909e))) (q (q (w 0x17c40ad82a10b9e 0x9b41388181165a 0x12dc39e869d0e96 0x384c64089730976) (w 0x3224417881f0c5e 0x1ff44238b0f019a 0x7346be88290852 0x160c00384cd0aaa)) (q (w 0x1a0adc84f1082 0x165c27441698036 0x3e412e8cad0392 0x120c4b2807909da) (w 0x10a432a8e390c5e 0x198a0e6c00702d2 0x82436483c30ff6 0x2e940268053070a))))) (q (q (q (q (w 0x10cc19280e907c6 0x151c2fb85f112e6 0x9b41388181165a 0x13b4357873d0dbe) (w 0x384c25d84b712ca 0x38e43178c891222 0x7340b484290caa 0x1c2c184cd0aaa)) (q (w 0x55c05f416982b6 0x32642e94157895e 0x55e43881c902ae 0x73671a8463006d) (w 0x190c28181150331 0x78c0d680ab0f96 0x267c34f8abf189e 0x2ecc2e84199850a))) (q (q (w 0x14d465b86950e96 0x1884281866b0cde 0x9b413883251782 0x664357835101ee) (w 0x3434142844f017e 0x73403c8157105a 0x5a443888691002 0x56c00385830aaa)) (q (w 0x5a62148e3882b7 0x32120ccccad00f1 0x78e193832504e2 0xd8c1b9817f13b5) (w 0x97c3ae89b319da 0x322441780b704c2 0x15c11d8427063e 0x8262578655095e)))) (q (q (q (w 0x8be0ad84d5000d 0x9c40268053047d 0x8fe12b891704da 0x8ea128c5031101) (w 0x14ec0d180bf095e 0x68c05f835f000e 0x56c29d8007045e 0x20b40d1803e8477)) (q (w 0x14ec11d8871045e 0x2a720adc00702b6 0x7244dc8d77012a 0xf445e40959c62) (w 0x1ff442780371c72 0x1084653422f908e 0x6c1338e39063e 0x25403c83d5045e))) (q (q (w 0xa3204ac00702b6 0xf445f422f8172 0x140c3e28d6509be 0x1c34330822f1052) (w 0x2fc257863d0e2a 0x29e41ea84ed0556 0xe9c003815b012a 0x275204ac00702b6)) (q (w 0xb9c11a415b818e 0x14e02982e88477 0x105a04ac1730129 0x2a9212bc3890876) (w 0x24c444042878a02 0x213c214862e8543 0x1e1429742ab9082 0x49a174c13d0906))))))) (q (q (q (q (q (q (w 0x20043e584e11782 0x322438582e910d2 0x49e27682ab027a 0xba6644870b0c79) (w 0x14c3e242fb817e 0x245c52d81c30f96 0x127405584411a52 0x1d3448889c1094a)) (q (w 0xe2c26f4053931a 0x1c2c29484a900a6 0x49c1558c8905f6 0x140c27680070aaa) (w 0x1c09e8931000e 0x21040b4884e824f 0x22940a18a4685f7 0xf8c0828267112e))) (q (q (w 0x10fc287831f06c6 0x26cc2aa80570906 0x50e644870b105e 0x21a440081cd10e1) (w 0x32b403c82fb0286 0x2cda0a1c0950a82 0x13a217dc18f065e 0x3a44c583df07b2)) (q (w 0x3dc23682fb0f8e 0x2d4c155850f1902 0x1ff4420884f1052 0x1c2c35784cd108e) (w 0x109c65b430f9912 0x754310866f02fe 0x2afc1938325016a 0x9a464080f7046a)))) (q (q (q (w 0x203444b883b1b26 0x18ac64486af10e2 0x13f4459435f931a 0x1b7c2aa805306e2) (w 0x14e32a84a91222 0xdce1f68bd51749 0xdd62a385491659 0x1334029812301d1)) (q (w 0x1954385878508da 0xdcc644873d06ea 0x1e1432a84af017e 0x1c2c2a080070a1e) (w 0x244436f8c890e7a 0x14e2aa809506be 0x17141a8828503c5 0x2004686882d042a))) (q (q (w 0x3224357805310d2 0x15541af898d0c56 0x78e0f180f680a7 0x1c0a18053061d) (w 0x14e0b98127012a 0x3594581804d02e9 0xc2a093c0e90206 0x50e46d81a70662)) (q (w 0x5c40b686730381 0x70618f88db00a2 0xdc407c8de709c9 0x1bd46ce8403082a) (w 0x340411b430b9222 0x80417982ef0382 0x1d423280e8861f 0x3554218803d0286))))) (q (q (q (q (w 0xac4389863d006e 0x2fc26688470ffa 0xbcc1528c890e16 0x38d4417826719a6) (w 0x14c3ba80070036 0x2542a08cad00f2 0xdc4222848e8563 0x10c4676841d01d2)) (q (w 0x18f42578d550842 0x32243ae870b1c26 0xf41afc9110dea 0x334c158831f0652) (w 0x32b400d807904ce 0x1dd405f8007099a 0xac604a854100a6 0x1194157891d06bd))) (q (q (w 0x12bc67684cd00ea 0xc7e7098c890eba 0xf4030803700f1 0x20c1778787063e) (w 0x8bc3fd883b05b2 0x1d744c684af19da 0x2fc15881531912 0x2542a080070eea)) (q (w 0x10ca029c17300a6 0x1abc07e8329057e 0x1c403c422f9912 0x138c01e8d2500e3) (w 0x1c4c420813d08ba 0x254420884f0852 0x1202158c00700a6 0x3e42738bf50bb2)))) (q (q (q (w 0xafe575840309da 0x32b417880bf095e 0x138c214801a85e3 0x99c4ff431f80ae) (w 0x13845e088710402 0x94409e831f10de 0x9dc71a431f88ba 0x26cc100826719a6)) (q (w 0x21a4400886f10e2 0xc7c05f8209105e 0x1c2aa82f100f2 0xac402982bd012a) (w 0xa8615080c08413 0x1c029813d0412 0xac63118a328413 0x34f211dc0b90475))) (q (q (w 0x1c4c06684a90962 0x1c420884f0852 0x762178c20900a6 0x12a407c85d304a2) (w 0x8d40558a6d0cea 0xe420ecc16505ce 0xbc40ec80bf0476 0x5cc1048053000e)) (q (w 0x2ca407c8bf483b3 0x50c44087c68413 0xbbc1a18b6700f2 0x174c6a482dd05e6) (w 0x1abc41787fd109e 0x2ac57584ed1912 0x128c05f84af0412 0x13b415f830a8287)))))) (q (q (q (q (q (w 0xbbc0e0423b95d6 0x202c2e9826705e6 0x70641789b3114a 0xc3c65884071465) (w 0xc94193882f1366 0x6546b4880c84a3 0xc3c12885c4857f 0x1e40e08201057e)) (q (w 0x2dc67681430476 0x20bc104875d1366 0x2fc2578e131912 0x1c04a85550946) (w 0x50e02981d9057a 0x50c69683f70181 0x50e0038053027a 0x6b429486930591))) (q (q (w 0xea41cf8b4109da 0xb9c58580ab115e 0x2fc40b2845d0952 0x1194157891c8383) (w 0x18444080750f8a 0x2dc3c3830f00f2 0x20c17789b309da 0x20bc4838aeb0412)) (q (w 0x20e441d8c8905b2 0x155441488330ff6 0x70405f84af012a 0x1c02981d90286) (w 0x2e4257820880eb 0x70405f80750413 0x1c029814303b2 0x4f400380530542)))) (q (q (q (w 0x245c0178b28800f 0x14e10480be805f 0xc341b1817f0251 0x2bfc42040758292) (w 0x1a2423f4143908a 0x766194832c8383 0x65c3e787d101cd 0x2a246dc822f1782)) (q (w 0x244438082cd0286 0x3302073c82f0c62 0x2b2c2bc8b39043a 0x38442028c8101ee) (w 0x21044268d7d1096 0xaf442288470ffa 0x26345558c890d5e 0x48c003881f0e5e))) (q (q (w 0x42403440e781ce 0x49a034c9110e02 0x17940238d6707c6 0x221c11c82750a1e) (w 0xaf403488051106 0x2704644870b0d5e 0x26343a6862b1222 0x10e44334047850a)) (q (w 0x222402b83ca8247 0xaf40348047110e 0x1cbc15e80e70246 0x992023c007103e) (w 0x6743148101031e 0x94c03c4069865e 0x12dc2f3842a824f 0x33464080f71a46))))) (q (q (q (q (w 0x40a1c8291afa 0x211464486af0eba 0x1c42387fd109e 0x12dc21480e48003) (w 0x5dc41d87850a1e 0x8c41b882d1066 0x1c644873d0e16 0x5fc1ba86208473)) (q (w 0x8ee09e8d1d1b6e 0x5246dc803d04a5 0x65400881d50476 0x8d41928327035a) (w 0xb9c07b896b04ba 0xa141b480791902 0x1cf43578239057a 0x18ac48889c11912))) (q (q (w 0x157211cc007131a 0x13bc2e485c70aee 0x9c5b184db165e 0x1c04644875d0052) (w 0x8ee4c68aab1222 0x2adc19283271925 0x8ec13f81f51c6a 0xf84041800b0672)) (q (w 0x20ec2b98657167a 0x20cc3fd883119f6 0x1c644873d106e 0x5fc44186208477) (w 0x904093417f8212 0x5fc0a48db9007a 0x6b40ca801103aa 0x97411a8325064e)))) (q (q (q (w 0x320417380f712d6 0x1abc011823b050a 0x18ac48889c11912 0x8e42008007131a) (w 0x36a000c0010b06 0x1954008c73d096e 0x10a44238c890556 0x212c2c1884f1082)) (q (w 0x108465540db800e 0x1cf404185b90f12 0xf542cc85a11912 0x212c2b980db182e) (w 0x1c000853f109e 0x1b5c082843681b7 0x9d419380b50366 0x9a407b8235157e))) (q (q (w 0x8c1b4883b1b26 0x21c440688971142 0x24444e08c890d5e 0x416003898d0c56) (w 0x10a443488010399 0xc942e541279c72 0x25ac1368271016a 0xa14640823f01ee)) (q (w 0x21b44478809106e 0x26343158c890d5e 0x143c25b80e4839b 0xdd421486550f0a) (w 0x102415780e48477 0x174c19284b70976 0x20b46868c8101ee 0x15cc45b823b10d2))))))))) (q (q (q (q (q (q (q (q (w 0x4140938023039a 0x1cf438586af0b06 0x36c4c68aab1912 0x3e436a4105800e) (w 0x20dc3cb8db900c2 0x1842818d5e824f 0x16e4210845b14f2 0x20c01181270ae6)) (q (w 0x16840fb81d90036 0x305c1ea85990b3e 0x36c644873d020a 0x600380010a7e) (w 0x20a206dc0070045 0x20ea073c00101ce 0xba023c001008e 0x40c08581bd02ea))) (q (q (w 0xf142ad8bb506fa 0x15cc299819504e2 0x7345918965096e 0xdd421486550f0a) (w 0x143c0738239008e 0x1c2c06d83690246 0x26345558c890e7a 0x1c000881f0e5e)) (q (w 0x213c0a18844805f 0x1d7435788470ffa 0x111c41d40479912 0xdc41b540e79b26) (w 0x2ebc091cb59020b 0x2aac09e8837151e 0xbc06d80e7131a 0x9fa093c0070002)))) (q (q (q (w 0x5fc6dc8149040a 0xc940ca80b50276 0xb1c13682710ba6 0xb9c58780f712d6) (w 0x20c09382851902 0x100406d804701ce 0x270464486af005e 0x44c6862b1222)) (q (w 0x1a4074402f800e 0x3dc2bc84b704da 0x2d4c2878bb51902 0x384442082ab1052) (w 0x1ff4426884f1096 0x322438586af108e 0x10da034c98d1556 0x15e41e280b5064e))) (q (q (w 0x20ec299823512e6 0x21c445088a51b26 0x207c397898d1556 0x540de40e7800e) (w 0x36bc5ac83c504e2 0x20b45478b230852 0x15cc45b872f1072 0x8aa093c98d1556)) (q (w 0x2ac254813b0a66 0xb1c09dc5d3017e 0x49c14282e7089e 0x1a407381cd0ae6) (w 0x2aac31580db06d2 0x207c397898d0e9a 0xbc26680070002 0xab44da838080d3))))) (q (q (q (q (w 0x348c25d801504da 0x15e464080f7089e 0x35f406687b91646 0x213c4258e111052) (w 0x1abc42387fd109a 0x26345558c890eba 0xb9c58781e281cf 0x202441b82851902)) (q (w 0x322435788a1111e 0x294a093c98d0c56 0x18bc23284bb176a 0x108435f89071c26) (w 0x12c33241438802 0x2adc0d88a97064a 0x1e462f81f5006e 0xdc400a81431bca))) (q (q (w 0x1e1c5478b2316b2 0x1cbc39e88391066 0x32240418401103e 0x2aac0938573116e) (w 0x8d200ac007131a 0xa14173844f0276 0x49c00d8573002a 0x1a420080db01ce)) (q (w 0x44c6874d1556 0x601784cd000e 0x163200ac155046d 0x1622017c1fd044e) (w 0xd0c55985bf0452 0x1a62b982ef05e6 0x3dc69182ad0855 0x8c4148d7d1902)))) (q (q (q (w 0x211c6db81a1096e 0x1abc422884b0ffa 0x1c0008c890eba 0x5fc0d9896a81cf) (w 0x88c1928303016a 0x320417380f7046a 0x32243578109100a 0x33ea09dc98d0c56)) (q (w 0x424443813b0046 0x2102073c00701ce 0xd9427681f10f0a 0x12a4421839f10a2) (w 0x1c2c42788470342 0x4003884b1912 0x12a43ef87ca8213 0x13b43ec8aeb0f0a))) (q (q (w 0x11741cf85ef0a9e 0x364a09dcc890e16 0x1d403c8d9707ba 0x11cc49382dd05de) (w 0x1104247839701d2 0x51405c80b709ce 0x2fd427683e70156 0x12bc709863d19da)) (q (w 0x3f4266813b017e 0x32243ae870b0d5e 0x26cc48886f51382 0x39c07c8109105e) (w 0x348a03ac0070002 0x32044b98ce3193a 0x213c01188291afa 0x211c0008c890eba)))))) (q (q (q (q (q (w 0x2de003884b0ffa 0x39e21a82730c59 0x3f635f89e906dd 0x42636589d90d61) (w 0x4ee3148759192d 0x12c19283270029 0x20040a4820118c6 0x2704436886f10d2)) (q (w 0x20b200ac911084e 0x50e41888390e52 0x21b4434880100d1 0x37cc2138c6f0d96) (w 0x322439e86af027a 0x361c1a9814682ab 0x365c6cc8258828f 0x5fc14782da82ff))) (q (q (w 0x5540bfc0791b32 0xf459480ab0b06 0x55648889c10292 0xf40aa801502fd) (w 0x2ca44e080ab0292 0x2dc00080071222 0x1ba41c8401580ea 0x24444e08147017e)) (q (w 0x1d40008007002a 0x51e1478d9e802b 0x5fe6638cd10355 0x23343db845301f9) (w 0x2ac41b8797015e 0x14c458b834a8367 0xe404181b316b2 0x32240358371070e)))) (q (q (q (w 0x52401e898d1556 0x2ca405589111382 0xfc40c68ae68367 0x1f543db832307ea) (w 0x8bc05780f7010e 0x322435788370f2e 0x6842548354831b 0xdc40c68b590a8a)) (q (w 0x2aac4b6806b06de 0x20c055803d131a 0x14f440780391912 0x5405b80010366) (w 0x24444e081491652 0x5603a800701b6 0x1ae25783dd1075 0x400a80bf0dd2))) (q (q (w 0x36c48889c100ea 0x83c33a4015800e 0xf459480ab016f 0x36e48889c10292) (w 0x5540c6c53d11ed 0x63401e812082ab 0x27040a480db02aa 0x1d400080071222)) (q (w 0xebc41d40db802a 0x2fc3748dfb1066 0x400a813d016e 0x27040a4803d0156) (w 0x1c06d8b291222 0x13b4373400180ea 0x5620987850952 0xdba03ace1b14f1))))) (q (q (q (q (w 0x18ba05bc499154e 0x4664486550022 0x36e1ad83e701c9 0xdc45ac80611469) (w 0xd22030c4170836 0x48601980bf0966 0x69a000c1730001 0xd420aac9b306c6)) (q (w 0x37f4420418d84e2 0x636171818c834f 0x2f2a0d9c37d1b9d 0xdc41c58dcf09be) (w 0x129422884b8837b 0x301c51941cd8942 0x12640e641d9835a 0x78e26286fa839b))) (q (q (w 0xec20fec93f00fd 0x2a7456c8d41011a 0x4541c483ad04ae 0x38c41ea81630a02) (w 0x4560a08304811b 0x36e21680db0c5d 0xfe20a0c9bd07b9 0x12ec1ac419b8336)) (q (w 0x1afc21d835c840b 0x1d438588cb00c2 0x3044165406187aa 0x83e4c6862b122e) (w 0x2e405a84950701 0x1441408048844f 0x263431589170596 0xae41bf8048845f)))) (q (q (q (w 0xb2c57c85750502 0x1ff442381b71666 0x18ac42688291096 0x386211ac98d1556) (w 0x1cf406d423780fa 0xb42b540db9912 0x2da016c04d0292 0xdbc1c384991726)) (q (w 0x2de17585fe809b 0x8e602c814b0c6d 0x946012823f8016 0x260c575863d0879) (w 0x13b431942539222 0x18bc3b08a1884b3 0xdd433d426598a6 0x12ac214878506f2))) (q (q (w 0x34f45a94269895a 0xa3e4ca8e1284eb 0x13c427782050ab9 0x219c43885330ae6) (w 0x2634555886d10d2 0x17ac35c8b7e8543 0x244436f87eb158a 0x9a405f42ab8fda)) (q (w 0x56c05f4015802a 0x195470984a916a2 0x12a45f888d882b7 0x2de05b87a884d3) (w 0x17442208c4b152d 0x2cc2157c98d0e9a 0x2ac115426984d2 0x1a744fd8285189e))))))) (q (q (q (q (q (q (w 0x26343a68aab105e 0x66e05d819a8457 0x192109c21300f1 0x95403c4065847a) (w 0x85e11e821684ab 0x1e212dc25b00f1 0x17403c41c98392 0x18e031807880bb)) (q (w 0x1e2127c24f00f1 0x9e403c41c5838a 0xae6471807884f3 0x2eda163ca8700f1) (w 0x8f43b542cd847a 0xbc657d807885b3 0x1e2181c99900f1 0x275c03c4305949e))) (q (q (w 0xc3661880788617 0x253a187c9c500f1 0x8f460b431f847a 0xce66178078865b) (w 0x1e21a4c99700f1 0x271c03c434b9026 0xd564f9807886a7 0x1e2154c23d0551)) (q (w 0x375c03c435992fe 0xd763b0807886b7 0x1e21b5ca1300f1 0xe7403c436f9636) (w 0xdf66fb807886e7 0x389a1bfcce500f1 0x258c03c4381847a 0xe1e5348078870b)))) (q (q (q (w 0x1e21c4ca7100f1 0xddc03c412f825e 0xe2e4fe807886ef 0x1e20f4c1e900f1) (w 0x2c1c03c43978f2a 0x2a605480788733 0x1e2135c26b00f1 0xbf403c40098012)) (q (w 0x106020807885fb 0xbb202dc05b00f1 0x67c03c42ed847a 0xe7622c8078833f) (w 0x1e211ec23d0489 0x53c03c424584ca 0x83e1078078829f 0x1e20bfc17f00f1))) (q (q (w 0x32e403c415782ae 0x99601980be80f3 0x66e6618e0d0335 0x26e196809b11e9) (w 0x26c1ea82570a01 0x8fe014823e8137 0x6720ecc37103b1 0x36c080826d055a)) (q (w 0xd440c685fb01ee 0x1d7413284b70976 0x32245d88ce30d5e 0x1fd42b987ed0fba) (w 0x43f882bd179a 0x99400840db8b06 0x1d405f41019762 0xcb629f860880eb))))) (q (q (q (q (w 0x6b40db806318b9 0x49c34e825d12d6 0xa1415e882f1902 0x11e06d82bd008e) (w 0xe864258bb1109d 0x16841dd8da3177d 0x7dc1a3859b0b3e 0x197c07c8db91512)) (q (w 0x1cf438086310156 0x3224488882f1672 0xa1413282e70a7e 0x11c13283a1074f) (w 0x11e06d832d05ce 0x2afc65881ad062d 0xb9c196c82f0d3a 0x21021d6c0630753))) (q (q (w 0x212c42781a70202 0x1022080c2e7108e 0xe54237854b01ca 0x6c3368ce3187a) (w 0x2c54196805d1432 0x320407b8127064a 0x14fc2c182bd06d2 0x1d7439e86af05ce)) (q (w 0x1a744b581951912 0x186a072c285105e 0x39413287b302c6 0x39614282e71672) (w 0x9cc2a580110f19 0x17450c801d187a 0xda46408127065a 0x1d741738583057a)))) (q (q (q (w 0x40407283a71912 0x4602380db0b06 0x2c3c023c35d0f11 0x99405f80831a7a) (w 0x212c1d08c8919c6 0x39615e8d7d109e 0x1860378061017d 0x34f405b89010a51)) (q (w 0x2de01a835d14a2 0x31740c485810109 0x191412e8a510842 0x1adc4c183510a52) (w 0x210c68287670eca 0x1e2403080b7017e 0xaf46be801101ce 0x36c031884b0ae6))) (q (q (w 0x2de0b180a480c3 0x422030c0db00c2 0x6dc2b982bd1afa 0x107421085be81cf) (w 0x242c3b18371141a 0x6144218d05148a 0x99c073803304ca 0x35f42b98061036e)) (q (w 0x415e884b109e 0x2fa030c4010022 0x174c22784a90ee6 0x57a073c01d05ce) (w 0x4407341018156 0xc9409d40e781b6 0x25cc3ae827104da 0x4261738c891902)))))) (q (q (q (q (q (w 0x2de06d80b701cd 0xbb402f81890201 0xaf458783810d02 0x11ac1c1410185ce) (w 0x198c3aa86c90bd2 0xc9c192813b8cce 0x15f44f888090313 0x151c2578bb10af6)) (q (w 0x1bd4357801d04e3 0x24446448a33124e 0xb9c13284af0802 0x4406d80b701ce) (w 0xca4039406180c2 0x186c1b783ee816f 0x60c257837b0186 0x2af2061c26502c6))) (q (q (w 0x30c073418386de 0x602061c0db00c2 0xc9c5a78a9908e6 0x12bc2bd89f104e2) (w 0x21c40cd82ec8303 0x1cf455581811142 0x28cc49386f50d5e 0x3944888c89131a)) (q (w 0x36c25782e7057a 0x18406180e704ca 0x562008c5830022 0x5ec07c83071bf2) (w 0x25ac16480ab0176 0x984417869d036e 0x340a030c2e7021e 0x6b412d40c3854e)))) (q (q (q (w 0xb142f1838e81b7 0x2cc1b787a881cf 0x1e240d682c90156 0x32c412e827318ba) (w 0x1732059c82f0d3a 0x8da0acc54b0a8a 0x9c0058197043e 0x26c44a58abf0592)) (q (w 0x5ee13389f1036e 0x2cc139805d0f11 0xf5414340b39962 0x1e24086805a8303) (w 0x197a02dcb71030a 0x6dc165410d8156 0x8de25783408337 0x12a41a080d1072d))) (q (q (w 0xeb411b40d197e2 0x4404a8153017e 0x25415e80d1057a 0x35b402340d18022) (w 0x213c06682750746 0x2543f18153834e 0x2d4402287be834f 0x1e04194862f0952)) (q (w 0x2f345a389950682 0x1160088095057a 0xaec46e82731a71 0xd415e890701c2) (w 0x1ca130c0351432 0x18bc4a98be902f2 0x332419641799432 0x9840bc805d06ba))))) (q (q (q (q (w 0xaf40d38045025a 0x384a022c01101a2 0xea2096c0d11432 0x69c11b812d00ba) (w 0x4404a80d1057a 0x3212022c045017e 0xc9c19281d5032a 0x1a744b98cb1157e)) (q (w 0x26343a68159105e 0xc9c01540d1850a 0x6fc338814b0cc6 0x2ec2be85e716e6) (w 0x28cc49386a10d3a 0xa1440f882f1672 0x2360468a788057 0x1554015c4af0055))) (q (q (w 0xaf45e6804504ca 0x1fb43ee87e30fea 0x432096c011012a 0x2ce41bd80ab0306) (w 0xa1413282e71676 0x114096805b0297 0x1f40128db8808b 0x2a8c0e5819d0486)) (q (w 0x2ec1938325157e 0x2ce4132810f0d3a 0x38d41338285105e 0x1fd43f187dd0fda) (w 0x213a096c2bd179a 0x2a841e94179961e 0x4b4587801c8307 0x69e0088095008a)))) (q (q (q (w 0x94404d812b1089 0x381c12388410a46 0x8a410f82c3169e 0x15f405d86a902da) (w 0x26cc3a6828d055a 0x1e244938a330e7a 0x3224417898d021e 0x2dc4133818502fa)) (q (w 0x1ff4423884f1086 0xcc0228011012a 0x26e17381a704ca 0x36e41a382430395) (w 0x65432f80f9129a 0x1d340558abf02b2 0x20bc4c68b390d3a 0x114096809b050a))) (q (q (w 0xb9c0d38011012a 0x2ec0da82ca808b 0x25402183d68137 0x226a095c011008a) (w 0x7140d585ab0132 0x10c29d835306ee 0x114008809507ae 0x1a5c04c85dc825b)) (q (w 0x210c47485fd0bc6 0x213c365812b0d62 0x14ec09682bd1afa 0x257a095c011008a) (w 0x69e055849306e2 0x358c12f83250561 0x38d46408973101a 0x36470941b585ce)))))))) (q (q (q (q (q (w 0x2fc71a81b51ac6 0x10c2aa80d985ce 0x11404a83d7025a 0x39a021c12b0022) (w 0x25641789270d3a 0x28cc0d685711229 0xb32073c53b012a 0x14ec1db891503ce)) (q (w 0x33240d380f48257 0x244407386f505ba 0x4ac1328163095e 0xcc0f1812d0a76) (w 0x11415e80110086 0x10e0f281aa8023 0x1132022c2670b75 0x6b46da405b80b6))) (q (q (w 0x12a42b9822a81cf 0x8dc1a087f5017e 0x43f887e3179a 0x1fd207ac011057a) (w 0x185c0008bcd1762 0x3d615e80f504ca 0x2dc3a1412b81ca 0xc2c05bc0f90222)) (q (w 0x131c0d682cb0156 0xa14008882f0d3a 0x32c664411180c6 0xc2c0558c4f0726) (w 0x7dc5268db901f2 0xaf40318111070a 0x32e008882f0d3a 0x2294437823b113d)))) (q (q (q (w 0x446644873d0e16 0x2fa05bc0b709cd 0x2da096c2450c7a 0x26343a685d10882) (w 0x13b409640b7850a 0x4440938533016e 0x32c644870b057a 0x2de00880f50256)) (q (w 0x6540dd826d085d 0x1a7455f8cb112e6 0x1d341428159105e 0x3224357818d131a) (w 0xa8420983c50bea 0x1d342e68c890e16 0x207c3978285131a 0x113c15e81270a66))) (q (q (w 0x143c0178d14832b 0x320443885790bce 0x1c2c0968bb5032a 0x207c3978aab1912) (w 0x14cc2e685d108d6 0x26343a682bd024e 0x32c05b8111050a 0xbe09580f50022)) (q (w 0x3a05bc16314f5 0x57c0ae80ab01f2 0x2864289400f82c6 0x2854007803d00ba) (w 0x26343a689110dbe 0x29405b82850066 0x3d4017816300b6 0x4dc450400f8022))))) (q (q (q (q (w 0x29613988da805f 0xfec6b481db0091 0x6a40db857505be 0x212c599884d109e) (w 0x20bc4d982bd108e 0x3c008898d1556 0x3c58788a4816f 0xd0c55f40cb8022)) (q (w 0xa1430081b71c2a 0x2dc065812701eb 0x20bc34e89b3057a 0xa8c5e940b7801e) (w 0x35a424680490ba2 0x6dc52c85750176 0x2ccc426884f046a 0xaf4423884b1c22))) (q (q (w 0x1d34555882f1366 0x32e0078011131a 0x229444f82e702f5 0x1a744d98c890d5e) (w 0x49e0078011105e 0xc2407c810d1bf5 0x49c1008b6901ea 0xaf405b82650196)) (q (w 0x3c417869d1366 0x2fc3ba8152801f 0x1c6be87e30166 0x3c0088541057a) (w 0xb9c06840b3909e 0x2ce00780b30aaa 0x2f343ee802b0fe9 0x3c2aa82bd000e)))) (q (q (q (w 0x16c142815904ca 0xae4c6874d0166 0x1740b180c30755 0x16c0a5802a80bb) (w 0x1c1b6402b8166 0x1e15e800f0056 0xaa059c197057d 0x99c49d40b782f2)) (q (w 0x61c0ae40c3914a 0x24fc5778ca9007a 0x322435782670d96 0x7d4194882f1366) (w 0xd455040cb857a 0x32c3ec8c8101b2 0xca40618b6901f2 0x1abc2aa82bd03ea))) (w 0x44015800f1912 0x3c0b7000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,279804675381690078478268121120),(2,220454363152390),(3,102262299353120),(4,1058466321506164782),(8,15772106807),(10,4103816289601970293407051025815831484704612384),(11,16375799922),(13,1794160),(14,1302640),(15,15168135282),(16,12215115830),(17,1884343),(21,102262299353134),(22,100955857984381888701390859),(23,1053968764360327267),(24,1657439569421631536),(25,1761313),(26,118208171581585),(27,34155843964615892427595790),(28,7651328026),(31,117655327924256),(32,1040432129907769390),(33,101716906573991),(34,1657386792527921199),(35,64986625709238195377782800),(36,32342455257719094366240774),(38,968390482010407065),(41,986405969829560351),(45,102258474074145),(46,87420771352609),(48,3245579232650289614496578176213039),(49,113810124955694),(50,86871083442223),(52,911158024979617664967660478498),(53,8486321991716576870432),(55,1058466323385409650),(56,8634116660276856209454),(57,1277980),(58,12987566294214842638368),(59,218255339896838),(60,70730683775565250262343726),(61,14497276083),(62,222653386407942),(63,15704342561),(65,226506978885649),(67,954876934013198478),(70,71032915284523646278934561),(74,8338441780056507736102),(77,11437373169107428827143),(78,977381185301667894),(80,64382089098023535004270728),(81,103366643630194),(82,62126433763345),(83,247613398103517349159771635746),(84,118210050646062),(86,119309226369078),(88,224852409663494),(89,20267261987),(95,1753174),(96,10604478497),(97,11806970149549589782560),(102,6863008512680447655968),(105,69823399006899247522365472),(109,93468018196519),(110,113261912137782),(111,465522895143708307142464802077541291606022),(112,118208171581593),(113,8117414171977224265882),(114,1035930179547381815),(115,127558851551271),(116,30226576990133590396829724),(117,113809185431598),(119,1035946125620879474),(120,747786816643492058105578922031),(121,69823362131476081516896302),(123,175925887426592),(125,1012721393541430119660534341646),(126,7933054828629254611086),(127,247615816508504847537469120541),(128,69520872417644638856667168),(129,1747451636638908488),(130,1053962173464240143),(132,282284484948843975684793843744),(133,1837523629186318408),(134,87421509443607),(135,4026990640),(136,1053968770467184672),(138,747734222024050808454564274203),(144,62127709167649),(145,886435798332492456024043438095),(146,134704066871402),(148,14315123789751940145186),(151,69823841746828046554710062),(153,269902968529905427266192924715),(157,31240902246727872919410604264603706307752577269794),(159,1769969634775760968),(160,69521130654022537161654304),(161,856725237389638863758578597914),(163,824258247879999602),(164,1288047087694594062),(166,1288046537603203086),(167,69823066965548806469451822),(168,2140029502325308604422),(170,130869909538296972857040910),(171,8523323604187599978528),(172,203417369485362),(173,66194518303978983193313310),(176,31738103172507353634668578),(178,986406528108871734),(179,409870999954382877),(180,62127708954656),(181,118210050277488),(182,50180385232885341968731617219062284294),(183,175933739204640),(184,1823983689890258959),(186,14351814606019314769930),(187,113261912195126),(189,53175408126124311449108911534423597103),(191,8670793972341076508718),(192,1058466322848481437),(193,100065222721583),(196,31240902246727872919410604264603706312701386227746),(198,1441214006856851488),(199,1837523629790265373),(201,3689758668148806246429),(204,127008761110574),(205,11437445226701466755094),(206,14905419600110310195234),(207,70730646787499310839873582),(208,4206366612195231072288),(209,124259512541298),(213,12081004712),(217,100949106322925775902466055),(222,6774896802114429387439021291331615),(224,579425459663894030720105799722),(225,203417369329699),(226,127004935774254),(228,127005875298350),(230,8523382168583398432918),(231,11806735941478715457568),(232,517973337956999210),(236,1040379897199394855),(238,102815948431406),(239,2292159899819778712281126365560860),(240,1040445325859037242),(244,1040455769877757998),(245,842268248410013742),(248,8080642294766793973914),(249,202317723639856),(250,100059585044512),(254,91282532722869768208785422),(258,7583899680),(259,34458555273563393245782038),(260,986336150841196575),(261,10994736881380184383498),(262,1058448728111824942),(263,53194765430097064021450774),(265,129205167022126),(266,927841584031326240),(267,128654404575279),(268,3357699275819103510550),(272,13429720619805338624043),(274,12214255649),(275,193140409412957761349448032266),(278,98967926169768),(279,156547669236452464418905822690118446866454),(281,130307833036971),(283,819741999438757918),(284,23575307996199067077132294),(285,111234162421338814519304224),(286,71032915284523648157630511),(287,23576820647235206888161295),(290,7933027780635694317600),(294,91282533294879697443012622),(295,97318255845422),(297,127007485296672),(298,96768433111086),(299,1040445326933696657),(300,120407194484829),(301,93469629595694),(305,156546838469044242619863246397053558013962),(306,704545),(308,113809654857817),(309,8523238029752802369582),(311,175924612169745),(312,3813863028596073561460284521223364774979895343),(315,411078048925831928424854919466811922923554),(316,97318121644078),(317,581888338956181413760757661727),(319,23575750736071234615853062),(321,1058448727105191982),(324,282276625233717865230715060255),(325,15089887045796214808610),(326,15532676472404940611606),(327,927828390495649822),(329,12148170866),(331,842273745968218226),(332,12282388594),(333,12550824050),(334,8782565635006407011434389515264029),(340,1053945129424076847),(341,2609483940706461353047377142574505476259119134),(343,66194370739048437453832234),(345,15052993574142812094489),(346,8707854111269780349043),(347,284756435538831614969550995487),(348,932357836364718126),(355,93469830922286),(359,102816619053134),(360,1747451637243011144),(361,8154447287109207810198),(363,11806974655894640771104),(364,1053945129088532527),(372,6174728224),(374,8486321990614984810518),(376,1040428282355720238),(381,279804675455404998278110265373),(382,8671005645374336647214),(385,101716235460654),(386,8670987648019868377134),(388,4243016879570600337430),(389,932332544376094766),(390,62871780364720491245666350),(391,103366643785774),(395,91268994965550),(399,747786512751717532398302511118),(405,1040449725315334258),(409,819734304602423328),(410,284757040333796326963105349664),(412,129205234262062),(415,981834202628939808),(416,819741999505866782),(418,63228026216470),(420,1058449279075696686),(421,1058448728715903022),(426,571992983282032842037309366318),(427,1035941170838700064),(428,932333094467485742),(429,1062978719843835950),(430,968361341327908910),(431,4198810397687839509208197939593244),(432,972895730301067417),(433,166029410197518),(434,120410953392282),(435,15167873138),(436,1035941176207073312),(437,1044962122310950958),(438,819741996754403358),(439,716156463458951214),(441,6899793932026177134622),(442,202317723639887),(446,1040432681274515502),(447,1040455770146414638),(450,8486434619096227373102),(451,1058448727104962606),(452,1040432129639333934),(453,571994192503022838055887429655),(454,7637771763223741333535),(456,117661570089014),(457,70730646931632093518160014),(460,1040424433326628910),(462,1040432131384459310),(463,990912328974418034),(466,470998320466051795553780915749505871372314),(471,4206366612195231064096),(473,517967839459205205),(474,102814941667361),(476,113260301500449),(478,1017933926738837618),(484,12175256455500821782538),(486,6937391256114866212516770131591240),(488,1751943688910815247),(491,1058472916629209118),(493,1053962173465305230),(494,69519949756156493655621664),(496,50032946708506),(497,43435876941838),(501,15503843417),(516,279804675418565553326421057570),(517,25993897523210070901473286),(518,1504246261309030414),(519,1040432129304018990),(520,1040445320959819808),(524,936862535235256395),(529,100953939995946005924724750),(530,30225064149929771279663110),(531,355810211233259546),(543,355810211233259542),(545,2028471244718340748745637368234018),(550,102265185058849),(551,62128245891104),(554,66196436765362096076742670),(560,14430134386),(572,1103500118286581875),(573,16617195842202879167547792129278599191),(574,7890704121567751854611087714009160),(577,8523219964218478682138),(580,819738702582046743),(583,1540279456911474758),(588,119311441690777),(602,130307833036987),(611,1053944578527313966),(623,14832853192),(639,247615513834305575259969101846),(642,14832697501),(647,193519348686880),(648,2332729671694228797331117286088726),(650,981897974370271261),(654,409871548636438542),(656,106393515609144219029667872),(666,194620672491619),(668,194621209395299),(669,129208120270962),(670,15705358563),(671,15436898419),(672,15705333875),(673,1040449725315334286),(679,120410617741466),(683,86743637538542289527496718),(693,1504264403250921486),(700,1612345298024587305),(712,100616052662414),(713,1040449725315604622),(714,130305953980587),(718,113254932553775),(745,62128313008160),(747,134704335839346),(749,15168397426),(751,134154512908402),(759,120410617389210),(768,481918149437308975),(775,1053962721878794287),(779,126454441230369),(788,15089887040847405711394),(789,3449143),(791,6174670880),(797,3318031),(798,193520221216800),(802,193519885615136),(805,4169360520860974448654),(810,62128313196576),(816,3547423),(828,120410080764018),(832,837755300114530336),(838,968374535870169230),(840,14206428078128464511811598),(845,195611453197918226425913270294),(846,3547447),(852,247606446115881701997610811420),(854,16443400371),(859,3547457),(863,116562259992721),(869,1441214006924009504),(872,12618090910408166268998),(878,3481935),(879,3514703),(880,1396163716931960857),(881,127008761110697),(884,10551929453568162258970),(888,3449175),(890,3514711),(896,3514715),(900,396364600662482975),(904,1269849),(910,391843406298734618),(911,3837319114888812216342),(919,3416427),(920,3481963),(922,62128246087712),(925,1441184320109936669),(930,963870386419859479),(931,1657386792527913040),(933,3416435),(934,3449203),(948,120410080772283),(952,1040455771018895529),(954,127008761372879),(955,424),(956,4243215057748501389391),(962,1585329197416046624),(972,247724370401951767),(974,102815746965618),(983,819742003263963166),(992,842273747042017394),(993,199018853261347),(1019,842273746773524594),(1020,945869733147590762),(1031,124259244089458),(1035,824246703410585742),(1037,1040455773099507878),(1038,932333094467453073),(1039,416),(1041,14905419600110645796898),(1042,34155954825249611701420046),(1047,432),(1057,117660227149882),(1073,16376414322),(1083,1666451723256750181),(1088,120960977182834),(1094,1099002568590942322),(1107,1058466321506164850),(1109,120960977428594),(1111,127008023109787),(1117,119857371365409),(1119,1058466322848489614),(1122,128653464518689),(1123,11142342353119804121105),(1124,11437373169657520111647),(1133,4026925088),(1136,12617998487),(1141,2941215),(1143,4169428079802247929888),(1153,102816485294234),(1155,5906235424),(1157,3837386686476415598630),(1160,428),(1161,103366643654770),(1163,17594266599438),(1169,12617998506),(1171,7785349176),(1173,3481959),(1174,517972787932479526),(1176,121510733004833),(1178,6973711533054328791094),(1182,62129319837744),(1183,11142315338119512449038),(1189,11142297321521979711530),(1192,515045622238861879591110434838),(1196,114363101986887),(1197,10738720910),(1198,303),(1203,1855545174252716064),(1209,4026990624),(1212,2213825479221526577166),(1213,102816283861146),(1214,120409073991837),(1217,3514721),(1222,420),(1223,120410416455834),(1225,3481903),(1226,113260301525022),(1230,12550774954),(1232,986403777719517217),(1233,3209985700644386029599),(1236,100616455323807),(1238,120409074057373),(1241,3547439),(1246,117659958714422),(1248,3514655),(1252,102815075917977),(1263,134155183431741),(1271,119857237147681),(1272,1441214007192518703),(1275,2066251526631850164238),(1276,846779546565034098),(1280,747786514412194790885234630746),(1282,23878056036510077672480790),(1284,7018293144695921463842028973703194),(1286,3481969),(1293,85772108242972),(1296,1053962723422486682),(1298,103366643867802),(1299,8486484158686758821927),(1305,6980042808),(1307,102816753819802),(1308,11031603344631304355874),(1309,1666447868322136114),(1311,12550643826),(1313,1693416687716180024),(1318,1053962173465280654),(1324,13208332681418425950255),(1327,124259243876466),(1328,12322906976431257542726),(1331,1585314902959194137),(1334,986407080079573106),(1341,1053962723153674399),(1342,4169360520860035047456),(1343,103366643630231),(1344,120960977617083),(1349,109411771653779054783848495),(1351,8634112154473641828406),(1354,26391433527334),(1355,58830449360938),(1356,62128581705807),(1357,34458075595187426402336840),(1358,1058466323049865370),(1360,9664077871),(1362,14765744330),(1364,8671010163818981802098),(1370,846779544954421390),(1371,1657386792527913007),(1378,8634058098081557733406),(1381,109412029908202684592807978),(1385,1585329197147226129),(1386,8634062633025789968498),(1387,129207314784410),(1392,120410617782426),(1394,846816880043695580120248672326),(1397,6174736416),(1408,13355929156955920621615),(1413,1040449725517127830),(1415,62126098341920),(1417,3652689537967054733318),(1419,129207784562893),(1422,932332544308986001),(1423,2332724718724998253256490438705158),(1425,13208386732862775025702),(1428,17594266632214),(1430,1657386792527921231),(1432,14362542169),(1435,15089945614031377539106),(1436,30790016974870),(1440,1044962121573064870),(1442,1035946125889749142),(1443,819741997626818590),(1447,1657386792527716399),(1448,86871619870750),(1452,1612350795918622790),(1453,8486322008206566809616),(1460,4243233054552609906714),(1462,100615985512590),(1472,33853944681719847509622818),(1480,127008761258150),(1482,14497276102),(1484,517963990832963606),(1487,121508585685146),(1496,62129319895096),(1500,1245217),(1501,124807254859944),(1506,101167351980187),(1507,126454307012641),(1510,100066161795102),(1511,10604380193),(1512,247605539200129040543652315146),(1515,102816619479190),(1516,7600878300365559554063),(1519,13097638680886774136866),(1525,10551929453568162258958),(1528,127008090284239),(1530,8080367507011749019670),(1531,1062970472500002995),(1546,100616052662429),(1553,127008760987814),(1556,1441254696504721440),(1561,69519064483545852848431127),(1562,968375087236792473),(1569,120410080764061),(1572,968374535332282392),(1576,102816485359770),(1579,8486430115490425069607),(1580,8634004010904221769771),(1582,96768164479022),(1583,8633913996085943459883),(1588,1035927977369919527),(1591,1441214007192444960),(1597,102264782405689),(1600,3691380768),(1603,12550856861),(1604,413),(1607,846779545021571226),(1613,517972787932512298),(1618,747805852612901954708832616486),(1620,100066027577372),(1624,3758489632),(1625,411078048925814595148352666896638757109794),(1636,12215058489),(1638,10551893420373096783894),(1641,62126433886240),(1645,123616354679158742280585245),(1647,100065222270992),(1654,25233760344),(1656,130872972157180921396854798),(1658,409845160357371918),(1659,8117346603139205382289),(1665,10470162465),(1666,206715166056503),(1667,1585329197147217937),(1670,113261912113209),(1671,93468018745393),(1672,113260167282721),(1674,33853022344527157685223464),(1680,108203104088588605979025455),(1683,1053944574902657067),(1686,10604445729),(1689,1035941171509780551),(1694,102264782659642),(1696,86871620321313),(1697,127005942538286),(1702,1040455773166624918),(1708,134156257820765),(1713,14362214489),(1716,1360149213027319846),(1721,102815008759953),(1723,116010759012502),(1725,102815075917981),(1726,102266795671609),(1729,6174728272),(1731,287),(1737,12214730809),(1751,62129386946608),(1752,127558851780647),(1768,91268995489841),(1774,1540278906014588953),(1785,927828392173494287),(1792,86871619608606),(1793,968374537144442910),(1795,1657386792527724591),(1802,91277847448039477437923375),(1805,193528878260256),(1806,108203104115611853010690095),(1813,10604118049),(1818,62126165450784),(1820,62127776063520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e281809f0269 0x91c2c78b4f047d 0x2ec35480490b4a 0x17f4146857d0bce) (w 0x35f44218d0513e2 0x1cf4357898d057a 0x20bc4d98c890eba 0x2134423881f0e5e)) (q (w 0x5f40c282670022 0x994019844d027a 0x26cc0598007109e 0x1092024c02b105e) (w 0x35a41928327035e 0x8045b48601004a 0x5644d9807f03fa 0xa1404d898d0e9a))) (q (q (w 0x994008882f0d3a 0x4343fa402584ce 0xc2407c8347022a 0x22946938b690c02) (w 0x2cc0248285004a 0x44015882f1366 0x11c69e4007800e 0x3343f180831086)) (q (w 0xaf44278c890002 0x16c012c84f161e 0x94072844c8057 0x35a46d8858c808f) (w 0xab435481fb0b4a 0x43c49385710afa 0xaf46be88431a0a 0x99c01988470ffa)))) (q (q (q (w 0x1d740be884f0056 0x1cbc41789b31912 0x994008884d103e 0x422012c047004a) (w 0x1f743f6802b8ae6 0x67c1c240478fe2 0x12600882bd00c6 0x1e5c3c987830055)) (q (w 0x682015cc8104e6 0xd43ea8a1b0fa2 0xb9c39d802b06ba 0x11c05f8c890d5e) (w 0x113c00380250002 0x143c1378d148057 0x21c427884ef0f36 0x12412280351116))) (q (q (w 0x1c2c29e80070346 0xaf46c986810fea 0x3dc1928c810446 0x40088c890d5e) (w 0x582023c02b004a 0x341449383e708e6 0x2fc6b1863d0c8a 0x3dc1118325008e)) (q (w 0x20344508d931902 0x1abc01282bd0056 0xae644875d0e16 0xac1b6810106d1) (w 0x2ec2015c001057a 0x11e13287f1179a 0x58c024c05d12b5 0xac15e8001008e))))) (q (q (q (q (w 0x26e00e87f480b7 0x1fd202dc00100b6 0x16846ac409f808e 0x9c41918b4f1532) (w 0xb9c49389f10bc6 0x1abc0038d05095e 0x1bd4644875d0e7a 0x9402d82651222)) (q (w 0xd1c70a40b78056 0x2dc44b88a100c2 0x99403f805b013e 0x20bc4d9802b02c6) (w 0x440008025057a 0x10240ad82aa8057 0xc9465887e7132a 0x1fb410283eb096e))) (q (q (w 0xd045a38bcd0fba 0x9400882370fe6 0xaf401585550002 0x1df425f85d280b7) (w 0x1cc01f80e1006a 0xb9c640873b04e6 0x16c0128c890d5e 0xd4000809a806b)) (q (w 0x16342988094806b 0x343c6e881f7035a 0xfe40f872f0b66 0x3ac01f8189021d) (w 0x244437a85550802 0x16e493857d0af6 0xf42b588811589 0x43c4ef85bc80c3)))) (q (q (q (w 0x2a642768061007e 0x178c02d83b9132a 0x1fb468284af124e 0x3045e78bcd0fba) (w 0x1d7439e8265057a 0x1fc48886df1912 0x1c01580250092 0x4008803502c6)) (q (w 0x163c1df80e8807f 0x24fa024c2011516 0x168c2d9810307a2 0x249c2bd84730092) (w 0x1cbc41789b31466 0x15ec09d4049903e 0x12bc6828ced124e 0x244437a8c890eba))) (q (q (w 0x8046b481af05ce 0xc9c192882f1366 0x322435782e713e2 0xdd40248a9880b7) (w 0x16c644873d095e 0x2cc17389f10652 0x322435782650aaa 0xfc03f882f1366)) (q (w 0xd4003802b004a 0x1e000809b0022 0x3772008c4a91a0d 0x1a7417586e103b2) (w 0x9648886f5105e 0x400380230fc1 0xac01180208057 0x1c0104035800e)))))) (q (q (q (q (q (w 0xb741be8e00807f 0x1c3f087f50822 0x103a024c0350002 0x124031803f019e) (w 0x8c1124035806a 0x1642024c035000e 0xbdc1be405b80ba 0x2f3c69680eb02fe)) (q (w 0x2f3a02dc16300b6 0x1c112805b00f2 0x1e402e84c680f3 0x89402481c900b6) (w 0x293201ac007006a 0x15040cc40498726 0x322439e806880b7 0x17641b81f51c6a))) (q (q (w 0x1fec41982251076 0x8c2c18035000e 0xa464d83dc80f3 0x20c0858059096e) (w 0x24fc2d1863b040a 0x26cc0228629033a 0x6c419283270e7a 0x322441785730372)) (q (w 0x20e40fa8267152a 0x89441d8c5f106e 0x1c41487fb1066 0x1e401a80010802) (w 0xfa411040798046 0x17342f980451b5e 0xc0438d87390a6a 0x26cc3a68cb30c52)))) (q (q (q (w 0xc9419382f30e7a 0x38d4644882f131a 0x1fd4022c26719a6 0x1f743f6858307ae) (w 0x1f8c00380350aaa 0x9da04ac00100f2 0x20bc6698e351366 0x15543fa80b784ce)) (q (w 0x1fcc10087ed0fba 0x1c01a87e3012a 0x40a04ac00100f2 0xfb42bd87eb08fa) (w 0x360c6d7818108ca 0x108421d86bf1c0e 0x1bd413387ed0802 0x32e644873d1222))) (q (q (w 0x192412381ff0009 0x4c20e80bd007a 0x1fac5cc86d106e2 0x35c1f580cb011a) (w 0x155469680c1179e 0xf5c13287dd0fc6 0x244437a826700f2 0x25401a882f1366)) (q (w 0x43fa8001000e 0x2142108dae800b 0x159c3b880190ae2 0x15ec09f40139846) (w 0x108423286371b5e 0xf9420d808700b2 0x2a5c58083bb0052 0x2f3c03680130a62))))) (q (q (q (q (w 0x58c3f684011a5a 0x6b4133881f0e5e 0x1fd46b4800d007a 0xc7c41789b30402) (w 0x1f8c03c87f504ce 0x143f9882f1366 0x1c3f08095006a 0x11441440058002)) (q (w 0x3600388330ff6 0xc9417983e70885 0x81471c825303f2 0x20c405b8cd31c6a) (w 0x160c2aa800d047a 0x1c41987fb1052 0x1e4003883b006a 0x32458e8788801b))) (q (q (w 0x38d44838c7b086a 0x1e401a884f03c2 0x11400e4013800a 0x1d744d98ced0166) (w 0xfac2c18c89105e 0x1e42aa8035000e 0x360068013000a 0x160c29d812510c5)) (q (w 0x36006807900b3 0x93201fc03f0009 0x2db44d9803d00be 0x308c41781ad0236) (w 0x142a086e3006a 0x17e01f800d00f2 0x1d745008ced0669 0x20bc64480bf1366)))) (q (q (q (w 0x155420087751846 0xfc00685410dc6 0x17e03c83eb00be 0x1402f825904a5) (w 0xa2c085405f80f2 0x8140018cd309de 0x241c1f388a51112 0xe41789b30166)) (q (w 0xc10080b70039 0x1d744d98ced0166 0x4c644882f04a6 0x342aa8035000e) (w 0xfac02f8005007e 0x32440e400380f2 0x30540b18d031772 0x14001822502c6))) (q (q (w 0x95c0324003800e 0xf5455284df117e 0x98c0a28510800b 0x2fc0698022801b) (w 0x1f9c3fa828f0852 0xc00380010fc2 0xe741aa81aa8027 0xd60e48003029e)) (q (w 0xfe12480e70819 0x1fd402fc1690fcd 0x4e00180130002 0x29b41b88a610fd5) (w 0x12fc5a88c4906c2 0x244432a86df0952 0xd743d340658852 0x5dc04184bf0f0e))))))) (q (q (q (q (q (q (w 0x1c41d83911912 0x55a03cc0130006 0x7425483710c96 0x35dc01e84a1094e) (w 0x8c06a81c9081e 0x55c01140858006 0x2fc39a80790006 0x740098079010a)) (q (w 0x3241b740798026 0x23606e8e38810b 0x1c41d800300f2 0xf45e2868c812b) (w 0x38d441782dd19e2 0x99c009809501aa 0x316442040bd80f2 0x8c04a40cb8006))) (q (q (w 0x2dc1008044812b 0x1c420880110d2 0x2542aa81690006 0x74009404580f2) (w 0x1c0464045808a 0x14ec2ed408d8006 0x2360468078819b 0x210400380cb016d)) (q (w 0x2de00188691002 0xc554895d01e1 0x1162aa8045016e 0x2fa05bc42912cd) (w 0x2f404680450e6a 0x4c00e8079012a 0x350c17c80348027 0x1c1128033018a)))) (q (q (q (w 0xd61eb80131a5a 0x14c454a83b30265 0xdc42b68565035a 0x13c02a8b1f091e) (w 0x36bc1f68571007e 0x1bd401a8267169e 0x360c39e89930dba 0x32243bb89110242)) (q (w 0x1f743f1858307ae 0xc4ca87e70fda 0xd60098265095e 0x1f9c038805b00c1) (w 0x1ddc36e8007044a 0x44ca8d8309da 0x11600982650006 0x32cc1778325021d))) (q (q (w 0x8046d785a50afa 0x264c0228267169e 0xd44628777141a 0x4c00380c1132a) (w 0x1f9c3f687dd0fc6 0xac2aa80030002 0x58c60a8d028007 0xae0038013044a)) (q (w 0x92201ac0851771 0xf44d481ad04ce 0x1c1128163102e 0x2ee400987771326) (w 0x4c1128003006a 0x71c0d54007800e 0x1c01580028027 0xbfc000c0010136))))) (q (q (q (q (w 0x2cb42fb86548007 0x1cf416b8d931a1a 0xf540008c890d5e 0x3041ad85a10b3e) (w 0x4109853f12fa 0xae0378074800f 0xac68680150ca9 0x25f406082d71b26)) (q (w 0x1abc1098583099a 0x1b74644873d0e16 0xb5a00ac0010eee 0x54060883705ce) (w 0x1abc003821312fa 0x19e2003c0011912 0x21fa00ac00107aa 0x5ac3fa8d9304f6))) (q (q (w 0x1a015c0011076 0x2e02003c0010012 0xcc454b83e5065e 0xbc2bc81d101ee) (w 0x203445087d9114a 0x24ac64486af1076 0x12d430a40098eee 0x140c2f7898f0d5a)) (q (w 0x408b833d135a 0x2bac2548b94805f 0xc8c18d82b509da 0x7c40268cc912e6) (w 0xd6000898f06ca 0x24c05086bf0619 0x97416e8cc90032 0x25cc19981ab09ce)))) (q (q (q (w 0xcdc188860d11b6 0x11600081dd0646 0x404c8e1b1501 0x114000831b017e) (w 0x263c25a803b006a 0xbc0ee8c890e16 0x4003811f0002 0x7dc003802f0012)) (q (w 0x143c17d8784806b 0xee4368c8101ee 0x140c2f7859517ed 0x45c19e8c43135a) (w 0x2e7c27440458002 0x2a5c15783bb04fa 0x14cc01d404f8002 0x70c0278545151e))) (q (q (w 0x1c2c3578a210882 0x47c4c6874d1912 0x4022807303ee 0xd408880450012) (w 0x11201ac1f7000e 0x1c01a80c1005e 0x2c8c07580da805f 0x20c41b88390f0e)) (q (w 0x1abc6148d9305ce 0x3043bb892b1912 0x1fec59b40358002 0xb9c1778967031e) (w 0xdd42148c89040a 0x364c01dcd0d0f0a 0x30401a80731852 0x1c2c357802f12fa)))))) (q (q (q (q (q (w 0x40038c890e7a 0x13e1488000805f 0x202ac3370001 0x84c000405b8422) (w 0x1be14d800080c3 0x2038c11f0001 0x4740004075822e 0x21618a800080f3)) (q (w 0x2046c1190001 0xc6400040938226 0x26e18e8000812b 0x205ec31b0001) (w 0xc8400040cb867a 0x34e001820a81a3 0x206ac1dd0001 0xc4400040d7852a))) (q (q (w 0x36e19d800081b3 0x2070c3130001 0x1fdc00040e59392 0x3a649a800081cf) (w 0x2078ca810001 0x248c00040f58f3a 0x42616c80008203 0x2085c00302a1)) (q (w 0xc14000410d991e 0x44e0f58000821f 0x208ac97d0001 0x28dc000411797ae) (w 0x46e53f80008233 0x2f4208ec8e10001 0x1da4000411f8006 0x49e0018ca4824b)))) (q (q (q (w 0x2095cc510001 0x229c000412d861e 0x4d645580008267 0x209bc0030d51) (w 0xed4000413b9ae6 0x52e5128000827b 0x20a7c9130001 0xd2400041518672)) (q (w 0x55e1a5800082a7 0x20adc2a90001 0x27e4000415d86b6 0x586106800082bf) (w 0x20bcc2d70001 0xb3c000417f896a 0x6164d680008303 0xa720c3cbbb0001))) (q (q (w 0x2ad400041898006 0x65e14b8000832b 0x20cec60f0001 0xdcc000419f933a) (w 0x6a652f8000834f 0x20d8c3870001 0x4bc000401f803e 0x6d64818000825f)) (q (w 0x20dccd7b0001 0x38c00041bb947e 0x6fe00181de81c7 0x2051c0a30001) (w 0x9ac00040a98152 0x3ce07980008387 0x20e5c7c10001 0xa0c00041d185fa))))) (q (q (q (q (w 0xe001828883ab 0x20eccc870001 0x25ec000416b82d6 0x76e16381aa8003) (w 0x29641d80a50f0d 0x44e0da811303b5 0x1ba45f580f9007a 0x42e013810a83bb)) (q (w 0x17bc11985d70c29 0x32c0c28503131e 0x18141cf41df80ea 0x8240a041e1911a) (w 0x5020f0c1e1017e 0x2141de80bf0dd2 0x198429e81e101f2 0x62405f4141905e))) (q (q (w 0x20ec0b58d930fb2 0x50641781df0282 0x12dc19782fb0811 0x2d1c3df82051902) (w 0x1fd43ee87ed0682 0xbc0ef81410fc2 0x21456a4141800e 0x82411b4189877a)) (q (w 0x5040c480bf0722 0x506003853d005e 0x198411b81dd00d5 0x14f40d180bf105e) (w 0x1ae0a0802f000e 0x1c06081df0229 0x302003c06b005e 0x1e003806b008a)))) (q (q (q (w 0x1ac00381150181 0x4ac0d540078046 0x1ae0c280c0805f 0x26407884ed05d1) (w 0x61605c820e8283 0x5760a9860b02b9 0xfd404041898a7e 0x28404380fd0d7e)) (q (w 0x332407580c70032 0x6ac1a681cf05ba 0x409583230012 0x7dc41786b7017a) (w 0x1484004401981aa 0xfcc1fe82b90272 0x2bac276861502fe 0x11e42548c890e16))) (q (q (w 0x13c048808b00f6 0x6240fb801901b2 0x2b4c3c34019800e 0x3ac5f5883b137a) (w 0x2fc0248237007a 0x1984644870b0032 0x660038189105e 0xcc5e780eb0091)) (q (w 0x6600381890032 0x9e403d801119bd 0x1c2c024804f045a 0xc8c05e824f1912) (w 0xd4446d8d93179a 0x6412e882f0d6e 0x38a008c0070312 0x58c06080cb0a0a)))))))) (q (q (q (q (q (q (q (w 0x6412783db0022 0xd2008c0070312 0x624008809b0196 0x2401d8ca88023) (w 0x1adc19180cb069a 0x322439e870b105e 0xe440c282368033 0x46c04c8b45017e)) (q (w 0x7dc00c80bd04fa 0x1c008853f021e 0x364c05b8d0c806b 0x1adc01a825d06a2) (w 0xd6008882f1912 0xee430b8acb1175 0x1cc40fb803500fe 0x14fc008810f0eee))) (q (q (w 0xb408f4035800e 0x8746c98d0d05de 0x645a3834f069a 0x9f40e980c102b2) (w 0x67c0d583230196 0xd40da809b01a2 0x1adc33086df0e9a 0x43c4178911131a)) (q (w 0x4629f80070022 0x20c43e280e901fd 0x3dc5a387fb1066 0x20bc35b83230196) (w 0x302016c0a30033 0x1c01640358376 0x21a2008c011006a 0x1c442e9402d86ea)))) (q (q (q (w 0x48c0a4403b85ce 0x19843f08837151e 0xec3bb892b105e 0x2201dc06101f2) (w 0x1840fb803b0126 0xf72004c011000e 0x6a405f84af0172 0xee030853d1652)) (q (w 0x1fe11b81a9017d 0x20ec0b586e9017d 0x3e403f803b0103 0x4441786610a7a) (w 0x1fd2004c00900c2 0x4140a6403b8102 0x12bc03080b90e12 0x241328225013e))) (q (q (w 0x3e4003882f0cc2 0x6408040098022 0x206004800700ff 0x2e62043c06f0129) (w 0x99445d809f0172 0x25613284af044a 0x25404380cb0181 0x2600380090102)) (q (w 0x20dc4188acb1059 0x18bc2f18d588103 0x1d742d985b50bf6 0x21c204ac5a11912) (w 0x27e450888b1596 0x25664082e70129 0x4440e08081013e 0x440fb806101c2))))) (q (q (q (q (w 0x2400387770e62 0x20da03fc00700fe 0x5e468682e70476 0x1c2c41786b70b06) (w 0x240158c890e7a 0xefc081402b80fe 0xa425b817504fe 0xb9c3e1858f0ba6)) (q (w 0x8143bb8731012a 0xa60058c890106 0x3204014826d0215 0xf8454d40298016) (w 0x20c40a183af096e 0x524014883702ee 0x1c0441786611652 0x322439e802d1222))) (q (q (w 0x2543a34029840a 0xa43f087f1132a 0x322439e81110032 0x2441786610076) (w 0x4407c802b00fe 0x1c240d34007800e 0xee45e784af06f2 0x1c11282650c2e)) (q (w 0x2e405240078012 0x14fc0874009922e 0x1e01180068023 0x4b200cc4af056d) (w 0x572014c1ab01b6 0x12bc5fa402b80f2 0x1e405f830b0156 0x6a016c0070152)))) (q (q (q (w 0x2fc0168391089e 0x29ea016c0070152 0xac016816306b2 0xae003853f00f2) (w 0x46008806303a1 0x44016c0630091 0xee00380a90056 0xcfc1ab877910e1)) (q (w 0x2fc1c884af089e 0x1c015803b0152 0xb6054802c8077 0x34444f784af0ef1) (w 0x58c00381b9178e 0x4401d802d017e 0x46003802b0152 0x6c2015c4ed0269))) (q (q (w 0x1e0088007011a 0x1c29e8011003d 0x117c51040078046 0x243d7401180c2) (w 0xb607b88308013 0x2201dc2930255 0x952004c03d01d6 0x2ca2024c1ed03ce)) (q (w 0x24444e081490016 0x18e0b78c5c8017 0x1adc004802f038a 0x1dd405f80d5105e) (w 0xc8c0ab8541000e 0x2b92017c06b017a 0x29341b8806b895e 0x244437a83230012)))))) (q (q (q (q (q (w 0x1fe2a08775017e 0x244437a806b017d 0x55c03f80bc80d7 0x1ac1b88a4c80ff) (w 0xbc03f8bcf01d6 0x55c2a080070eea 0x2435b8062805f 0x177c23080bf105e)) (q (w 0xc8c0c38607038a 0x1c01a801f017a 0xf418b402f805e 0x270411b8beb11b6) (w 0x18e05f83911222 0x7a401e8cf50059 0x714031801100e6 0x1c09580010356))) (q (q (w 0x20bc35b854101aa 0x55c0178323168e 0x40604011817a 0x18a008c0110003) (w 0x181c2ef832308c2 0x4ac0d581c5017a 0x1c06a8011005e 0x1aa000c0d10002)) (q (w 0x15bc5c883710a9e 0x26403085410eea 0x402781ab038a 0x3432008c00701aa) (w 0xdc42548a330846 0x15bc03d8571007a 0x71440d836b03d2 0x2640278a210356)))) (q (q (q (w 0x1b7c2a080d5000e 0x400880611222 0xb60768d408023 0x46000801100dd) (w 0x644076874512f1 0x2c2c017c0bf046e 0x12412e827900ce 0x32c01482f10606)) (q (w 0xc8c0ea803d000e 0x22c0da809902a6 0xa600080110122 0x26c08983230011) (w 0x440038775017e 0x6aa004c0290a82 0xa6008819f036a 0xbc412d827900cd))) (q (q (w 0x1c0048029038a 0x24401640098022 0xc0c02482790116 0x240b1802905e2) (w 0x3d40088001000e 0x26f419a40018022 0x2fc38e88331062 0x15043ba84010aaa)) (q (w 0x1dd405f80f9046e 0x4030854100e2 0x1c40004009800e 0x128425485148023) (w 0x24c014c09700e6 0x440048001011e 0x2fc1d28a08805b 0x27043808011005a))))) (q (q (q (q (w 0x407c80091222 0x1d4060400980c2 0x409e8008805b 0x26f4683827e8013) (w 0xe2c1e381490ff6 0x2a5c4e089830172 0x8dc488800b1652 0x14c405f84010ff2)) (q (w 0x22bc1b380970072 0x2140fb80f900e2 0x2e00380090002 0x3840a7808f0051) (w 0x44004800b0002 0xe4438e82368053 0x407c8029017e 0x53c060400b8016))) (q (q (w 0x24005800101c2 0x974044802e8013 0x3ac17883030092 0x1540ed81ab007a) (w 0x23c0cf80930646 0x2d0400480070002 0x6ac0e282f103de 0x1c0a8819f00aa)) (q (w 0x19c0b0400b8012 0x542014c2f104f2 0xa4008810f030e 0x2e00380090016) (w 0xdfc0d580550201 0x240cf80070a82 0x2e000813d0016 0x21c04b86070bbd)))) (q (q (q (w 0x4005800900de 0x18406b812e8003 0x4004c1990a82 0x181c00b400b800e) (w 0xe240e480e702be 0x600380010016 0x406a81c30375 0x340c199400b800e)) (q (w 0x28c00e83230016 0x3540e181ab0732 0x3ca005c001000e 0x1c00580a9033e) (w 0x2e00580f50002 0x2c0d281c30075 0x40468001000e 0x10400380090017))) (q (q (w 0x600380010016 0x18ac1628c331671 0x7d40004007931a 0x2619180cb0182) (w 0x268454e83690001 0x2e00480bd0132 0x2c5c24c8cc9000d 0x403d8b45013a)) (q (w 0x1e048827d0a7e 0x35a40598019144d 0x2640ac8007017e 0x1d2c0fb80bd04fa) (w 0xdb43bb8993103e 0xb9c02e40078002 0x99c0598e3503e6 0x1ddc4c98c890e7a))))))) (q (q (q (q (q (q (w 0x2c00480068023 0x2e1c68368800f 0x1e000836d000e 0x185c13e80b90335) (w 0x263431580bd008e 0x89413280010012 0x364c4644017800e 0x5c014c7f518d2)) (q (w 0x18ac0038265044a 0x85a003c001131a 0x50405f401781b6 0x4940788ae105a6) (w 0x5c05e80990122 0x85c67b80c0802f 0x5e00b81631262 0x289c1528193026d))) (q (q (w 0x35a40598e3503ae 0x1ddc4c9836d19a6 0x58c09880c0805f 0xdb4017800a8073) (w 0x85c10d82310072 0x2f413e808b02b2 0x207c3a580170012 0x1e0fb8001000e)) (q (w 0x2d6c4638bcf06d9 0x1ddc54a899318d2 0x7dc00380011542 0x7d4191809a800f) (w 0x5ea003c0070002 0x18ac0b987f1179a 0x1ddc4c686af1326 0x2611280011912)))) (q (q (q (w 0x240b98e1d0fe1 0x2634495862b0052 0x1c13282250eee 0x28e409340078002) (w 0xb7c1624009843e 0x32c007400b8502 0x3e0b180c11a5a 0x320409481750591)) (q (w 0x343443488010016 0x12c02b898d0c56 0x80c1cd8226802f 0x7cc1178d21125a) (w 0x30c6b483430802 0xe3436580b305c6 0x1cf435781f506d2 0x1ddc49589931912))) (q (q (w 0xb9c3654029836e 0x322435780291142 0x1fd470e87f28053 0x1ddc49580290fe2) (w 0x108420c8a968053 0x2d6449e824306e2 0xf43bb892b1646 0x1ddc4c98246805f)) (q (w 0xb7c160816c8073 0x2c3c1c6403b831a 0x87c06940418002 0x5c433e8d6918de) (w 0x10462b8df31002 0x1abc4c981490096 0x244464487771382 0x1c07c8001084e))))) (q (q (q (q (w 0x2463740478b06 0x1fd4133818d1ad2 0x1abc4c9862b0016 0x160c6448777131a) (w 0x1fc40db87ed0fba 0x334a004c001008e 0x322439e8e3500d2 0x20dc41987fb0b06)) (q (w 0x26004883b0002 0xa600480290001 0x2a3c41d8267005d 0x109c4168839106e) (w 0x198400380f90292 0x1f840048001105e 0xec66940098052 0x21a4438859d0d96))) (q (q (w 0x1ba405580bf0a86 0x15c028803d1652 0x2cc3308c890d5e 0x5b2014c82f1366) (w 0x334c0c6826703e6 0x26cc644873d0d5e 0xb2c164829f105e 0x26cc059869d00a2)) (q (w 0xdc410c402f905e 0xeec1f2841f0792 0x207c3978a970b1a 0x1cf401889508077) (w 0xb8459c40319912 0x1b4c01d8b130502 0x144025803d00ee 0x6bc121814500ae)))) (q (q (q (w 0x90c01885a50002 0x26cc059802f0482 0xe340a28001105e 0xa42a08775017e) (w 0x852014c0010012 0xa4061402f80ae 0x32243578001005e 0x5c1208c808053)) (q (w 0x2c44b8822802f 0x924101807d04ce 0x245c05a869d0496 0x441789b306c6) (w 0xdc40de84228017 0x12a4519402f8002 0xbc2b684a50ae2 0xb040ac81550b3a))) (q (q (w 0x1b7c00581ad0586 0x2ac4c6874d1222 0x20bc330814901f2 0x245c05c80bf0eea) (w 0xda005c5410002 0xd8c00588a51126 0x2e000882f1366 0x2a017c7990491)) (q (w 0x41b680090052 0xa61b680008017 0x441987fb006d 0x2c3f080319076) (w 0xd7c66d818e8077 0x38e431e84310032 0x99c41987fb05e6 0x471a8cd3054a)))))) (q (q (q (q (q (w 0x11e644870b1076 0xf45ec8bf1017e 0x2c05687e10076 0x1912005c0090002) (w 0x73201dc7e9132a 0x143c23d888b15ae 0x3e444b87bb07c6 0x109c1b180bf04ce)) (q (w 0x2ac05780b9005e 0x245c10a870b1366 0x2c0008c89105e 0xa400b80290012) (w 0x104014400b8002 0xdc000400b8016 0x45ec8030802f 0x1f82017c00b0fc2))) (q (q (w 0x2c41987fb002e 0x11a00bc00b1076 0x2fc405f8017007a 0x2c05687e1005e) (w 0x117c22a40098012 0x11408a400b817e 0xc8c038814a802f 0x402b800a805f)) (q (w 0xbd461a87ac8017 0x40058e3505ba 0x2e06b801b017e 0x6e000802f19a5) (w 0x3ec31e850f031d 0x6c44b8df310e2 0x260c4d980b30016 0x4488882f1382)))) (q (q (q (w 0x2e004801700e6 0xc8c3e580930295 0x20044338cd30326 0x24000816910d2) (w 0x32c0a540178016 0x59c24187d901f2 0x400b88711116 0x222a005c00b0012)) (q (w 0x16c0d540178032 0xb6c0688119038e 0x17c000401985aa 0x102a005c00b0fea) (w 0x6e08380b10566 0x2e00580230011 0x2006c00d1115 0x9f451d402f833a))) (q (q (w 0x353400c8b0b0a62 0x1600280008033 0x26cc0598037002d 0x2fc0028877105e) (w 0x2ac0a480f90032 0x263448b89c10e9a 0x2c00480011222 0x35c08e82d4802f)) (q (w 0x38d466982dd0646 0x34018c0010033 0x26cc3a688770166 0x2fc417898d000a) (w 0x5c01e804b0b26 0x242aa84010002 0x56c00040058016 0x24444e0814901f2))))) (q (q (q (q (w 0x2fc00c800c802f 0x20bc4d980b30802 0x26343a688770096 0x1dd400b8001005e) (w 0x2c00285550a82 0x1600480230012 0x2400280310fe9 0x14016800e800b)) (q (w 0x2e41a288ba8013 0x302005c265044a 0x14005800d83b2 0xf4401f400b8012) (w 0x1b7c4d9857105a2 0x20bc6d781211b06 0x99400487eb1222 0x99c3f687dd000a))) (q (q (w 0x26543f380010fea 0x10b409f400f8016 0xf3411486c90b7a 0xab400488bb026e) (w 0x17f4521857d0af6 0x8945e68d0513e2 0x99c0be87ed0fba 0x20bc35b89110dea)) (q (w 0x4644875d0e7a 0x1413284af0802 0x1554007800d0016 0x2600587f5000a) (w 0x24002813d000d 0xe2002c0090046 0x26c0ca81f7007a 0x340c09d8bb8800f)))) (q (q (q (w 0x2600281630372 0x1a005c1690429 0x7d4191801d04ce 0x1404680050002) (w 0x4ac06d8012800f 0x35c0a580cf022e 0x2340038023000a 0x6a2002c009000a)) (q (w 0x14ec00f40078a76 0x2d4453e4009800a 0x2ac07c8196801b 0x6040008ccd0292) (w 0x6040008057000a 0x24011400f800a 0x1eb4172882c8013 0x5e21f80008027))) (q (q (w 0x141eb8001042a 0x4005816a8033 0x38d4438400b800a 0x2c3a280170026) (w 0x1fd2005cd2d0002 0x1f8417280139c6a 0x4696800b0f42 0x380c00687f48017)) (q (w 0x3c00281810532 0x34b400089111382 0x2654533400d8016 0x1e844c1800d0fd2) (w 0x34b448889c1001e 0xcc0b4400b8016 0x5ac0198001042a 0x1e45fa400d800a))))))))) (q (q (q (q (q (w 0x5c27f888a802f 0x1eec44b880d0912 0x2cc471a88711076 0x332400680bf1772) (w 0xbb2006c00b0002 0x20ea00bce350912 0x24006401d9c6a 0x40468108803f)) (q (w 0x1400682990016 0x1402c400b803e 0x332471a8000801b 0x1400584010302) (w 0xa00fc00502d6 0x20ea011c001000a 0x441987a7040e 0x8c009402d800a))) (q (q (w 0x43a280bf005a 0x10040c0801f1992 0x4e69680050016 0x140008e3502d5) (w 0x15541348024803f 0x84664801f017e 0x2c20081810026 0x174c3dd4013800a)) (q (w 0x33242aa82690026 0x2c00284010302 0x5c0b5887e8027 0x4c66480011c6a) (w 0x1400584010302 0x15c62b400b9772 0x2962009c9a313ee 0x34cc4508beb11d6)))) (q (q (q (w 0x2f7a00bc7f51be6 0x1a6c29c821d05be 0x2fac2ab8691140a 0x31a444b80170172) (w 0x1fd46f9880d10e2 0x3ba00bc001000a 0x4a00fc00b000a 0x405c826705ce)) (q (w 0x12bc4774013817e 0x8e5e687f10fea 0x5a012c0050199 0x2092009c0bf0026) (w 0x20dc5ec826701ba 0x8a00bc83b105a 0x7c05f80170026 0x542c18001004a))) (q (q (w 0x4e0028133000a 0x62003c005000d 0x141eb80158172 0x5e00380bf001a) (w 0x26f406e851d037d 0x20cc416883117b2 0x4c00080170ff6 0x1c006800507ae)) (q (w 0x4c00a883a8027 0xf5c0068007017e 0x160c0084007800a 0x2fa003c0070002) (w 0x20ec6c9800d8006 0x400287f502d6 0x5cc003c009000e 0x252c01382388013))))) (q (q (q (q (w 0x2ec1bc89b30492 0x341438f890b0ece 0x99c25781b70ae6 0x1f741eb87f1179a) (w 0x140008e2b0012 0x9941128bcf00da 0x3140054009800e 0xb540a380428023)) (q (w 0x72c02d801101ce 0x2400580050532 0x32003c0070182 0x45878d9302d6) (w 0xac5754009800a 0x240028165137a 0x14063832a801b 0x256406f40118016))) (q (q (w 0x1bc401e80510096 0x2fc4de898d006e 0x374218842d0022 0x344188e390842) (w 0x243fd88331076 0x140d440098002 0x14c00480070a7a 0x26f40d0883a801b)) (q (w 0x20cc0b288370023 0x360048005001a 0x40028b0f02d5 0x2fc17380028027) (w 0xe00080050026 0x245c1e081b30035 0x1fec5ec882d0292 0x4e3bb86dd1066)))) (q (q (q (w 0x2adc25b85a5014d 0xbcc177820507ba 0x13400e816b07be 0x14242880f0026) (w 0x20cc3fd853d0016 0x1cf441b88311072 0x270400880011912 0xc41988371222)) (q (w 0x340048007000a 0x361c00740038052 0x1943fa40098006 0x1c2c01d80050302) (w 0x140c084011912 0x1c00180090fe6 0x432001c005006a 0xc005818b011a))) (q (w 0x1c5878182800f 0xc0fa83230042 0x58c07240018002 0x6001800b0002) (w 0x4064808d032d 0x580050006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h31 h32 h48 h55 h59 h60 h61 h67 h73 h95 h97 h112 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3993,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1038,Z1958,(R (R u60 Z3097 60) u64 64)⟩,⟨⟨Z402,Z4121,Z402,Z402⟩,Z1239,(R u98 Z2160 98),Z3538⟩,⟨Z626,Z1452,Z2364,Z3739⟩,⟨(R u48 Z795 48),Z1768,(R (R Z2699 u120 120) u124 124),Z3897⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4028,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1083 18),Z2011,Z3323⟩,⟨⟨(R u73 Z489 73),(R Z4154 u120 120),(R u73 Z489 73),(R u73 Z489 73)⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨(R Z668 u69 69),(R (R Z1499 u95 95) u125 125),(R u48 Z2448 48),Z3787⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2753,Z3919⟩⟩,⟨⟨⟨Z303,Z4053,Z303,Z303⟩,Z1135,Z2064,Z3399⟩,⟨(R Z536 u9 9),Z1349,Z2253,Z3637⟩,⟨Z726,(R u126 Z1546 126),(R (R Z2539 u81 81) u97 97),Z3829⟩,⟨Z941,Z1866,Z2912,Z3941⟩⟩,⟨⟨⟨Z336,(R Z4095 u120 120),Z336,Z336⟩,(R u32 Z1187 32),(R u73 Z2106 73),Z3467⟩,⟨Z590,(R u60 Z1398 60),Z2320,Z3688⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R u18 Z986 18),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1046,(R Z1979 u55 55),(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z4128,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R Z1260 u9 9),Z2174,Z3543⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R Z2377 u112 112),Z3756⟩,⟨Z805,Z1778,Z2710,Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),(R u48 Z2019 48),Z3328⟩,⟨⟨(R Z511 u66 66),(R Z4162 u120 120),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1303 18),Z2223,Z3602⟩,⟨Z695,(R u32 Z1503 32),(R (R u48 Z2458 48) u64 64),Z3794⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R Z2779 u62 62),Z3924⟩⟩,⟨⟨⟨Z310,Z4058,Z310,Z310⟩,(R (R Z1154 u31 31) u55 55),Z2076,Z3427⟩,⟨Z544,(R (R Z1366 u31 31) u59 59),(R (R Z2274 u112 112) u124 124),Z3644⟩,⟨(R Z748 u31 31),(R u32 Z1623 32),(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨Z961,Z1874,Z2932,Z3947⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4106,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1192,(R u34 Z2122 34),Z3493⟩,⟨Z610,(R u60 Z1403 60),(R (R Z2326 u111 111) u125 125),Z3704⟩,⟨(R u48 Z781 48),(R u98 Z1739 98),(R Z2643 u119 119),Z3866⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R Z2990 u62 62),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1058,Z1985,(R u126 Z3222 126)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z4142,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u73 Z1267 73),(R Z2193 u59 59),Z3560⟩,⟨Z648,Z1478,(R u63 (R u48 Z2392 48) 63),Z3762⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z1795 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,(R u82 Z1108 82),(R u48 Z2028 48),Z3339⟩,⟨Z519,(R u82 Z1316 82),(R u48 Z2230 48),Z3616⟩,⟨Z718,(R u32 Z1514 32),Z2488,Z3806⟩,⟨Z924,(R u98 Z1838 98),Z2871,Z3930⟩⟩,⟨⟨⟨Z317,Z4062,Z317,Z317⟩,Z1167,Z2091,Z3452⟩,⟨(R u73 Z551 73),(R Z1388 u95 95),Z2285,Z3661⟩,⟨Z752,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3841⟩,⟨(R (R Z969 u67 67) u81 81),Z1881,(R (R Z2938 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z363,(R Z4110 u120 120),Z363,Z363⟩,(R u32 Z1200 32),(R u34 Z2132 34),Z3500⟩,⟨Z614,(R u32 Z1411 32),(R u48 Z2331 48),Z3719⟩,⟨(R u48 Z786 48),Z1746,Z2647,Z3881⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),(R u60 Z3085 60),Z3975⟩⟩⟩,⟨⟨⟨⟨Z184,Z4023,Z184,Z184⟩,(R (R Z1074 u69 69) u81 81),(R Z2006 u111 111),Z3317⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4146 u120 120),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u73 Z1277 73),Z2205,Z3577⟩,⟨(R u73 Z656 73),(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4045,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1119 82),Z2041,Z3385⟩,⟨Z531,(R u82 Z1329 82),(R u48 Z2236 48),Z3620⟩,⟨Z722,Z1534,Z2513,Z3817⟩,⟨Z936,Z1850,(R (R Z2880 u55 55) u64 64),Z3935⟩⟩,⟨⟨⟨Z322,Z4087,Z322,Z322⟩,(R (R Z1180 u95 95) u119 119),(R u73 Z2097 73),Z3462⟩,⟨Z571,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3682⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1669 1) 34),Z2598,Z3849⟩,⟨(R u18 Z981 18),(R (R Z1901 u69 69) u97 97),Z2958,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z386,Z4117,Z386,Z386⟩,Z1214,(R u98 Z2151 98),Z3519⟩,⟨Z618,Z1428,(R Z2354 u62 62),Z3733⟩,⟨(R u32 Z791 32),Z1763,(R u60 Z2656 60),Z3885⟩,⟨Z1025,(R u98 Z1943 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3995,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1039,Z1962,(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,Z1242,Z2166,Z3539⟩,⟨Z628,Z1453,(R u126 Z2365 126),Z3745⟩,⟨(R u48 (R u32 Z796 32) 48),Z1769,Z2700,Z3898⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4029,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1087 18),(R u48 Z2013 48),Z3324⟩,⟨⟨(R u73 Z492 73),Z4155,(R u73 Z492 73),(R u73 Z492 73)⟩,(R u18 Z1297 18),(R Z2220 u123 123),Z3594⟩,⟨Z671,Z1500,(R u48 Z2450 48),Z3789⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2756,Z3920⟩⟩,⟨⟨⟨Z306,Z4054,Z306,Z306⟩,Z1141,Z2065,Z3417⟩,⟨(R u73 Z539 73),Z1355,Z2258,Z3639⟩,⟨Z729,(R u32 Z1617 32),Z2541,Z3830⟩,⟨Z948,Z1867,Z2920,Z3943⟩⟩,⟨⟨⟨Z346,Z4097,Z346,Z346⟩,Z1189,(R u73 Z2109 73),Z3488⟩,⟨Z598,(R u32 Z1399 32),(R (R Z2323 u111 111) u125 125),Z3689⟩,⟨Z777,(R u98 Z1735 98),Z2636,Z3862⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2965,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4007,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,(R Z1982 u55 55),(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z4129 u120 120),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z1262,Z2179,Z3546⟩,⟨Z638,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3758⟩,⟨Z808,Z1780,(R (R Z2721 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),(R u48 Z2020 48),Z3333⟩,⟨Z512,(R u18 Z1305 18),(R u48 Z2224 48),Z3603⟩,⟨Z703,Z1506,(R (R u48 Z2459 48) u64 64),Z3800⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1829 98),(R u126 Z2787 126),Z3926⟩⟩,⟨⟨⟨Z314,Z4059,Z314,Z314⟩,(R (R Z1155 u31 31) u55 55),(R Z2086 u9 9),Z3434⟩,⟨Z545,(R (R Z1367 u31 31) u59 59),(R (R Z2275 u112 112) u124 124),Z3647⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R (R Z964 u67 67) u81 81),Z1875,(R (R Z2933 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4107,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u32 Z1196 32),(R u34 Z2125 34),Z3495⟩,⟨Z611,(R u60 Z1404 60),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨(R u32 Z783 32),(R u98 Z1740 98),(R Z2644 u123 123),Z3868⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),(R u126 Z2997 126),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,Z1988,(R u126 Z3223 126)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4143,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u73 Z1271 73),(R Z2195 u59 59),Z3572⟩,⟨(R u73 Z650 73),Z1481,(R u63 Z2394 63),Z3763⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z1796 u67 67) u97 97),Z2732,Z3910⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u82 Z1109 82),(R u48 Z2029 48),Z3341⟩,⟨Z522,(R u82 Z1319 82),(R u60 Z2231 60),Z3617⟩,⟨Z719,(R Z1525 u62 62),Z2499,Z3810⟩,⟨Z926,(R u98 Z1839 98),Z2872,Z3932⟩⟩,⟨⟨⟨Z318,Z4079,Z318,Z318⟩,(R Z1176 u95 95),Z2093,Z3456⟩,⟨(R u73 Z554 73),(R (R Z1389 u95 95) u123 123),Z2294,Z3665⟩,⟨Z755,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3842⟩,⟨Z970,Z1886,Z2946,Z3954⟩⟩,⟨⟨⟨Z377,Z4111,Z377,Z377⟩,(R u32 Z1202 32),(R u34 Z2134 34),Z3505⟩,⟨Z615,(R u60 (R u32 Z1412 32) 60),(R u48 Z2333 48),Z3721⟩,⟨(R u48 (R u32 Z787 32) 48),Z1751,(R u60 Z2652 60),Z3882⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),(R u60 Z3086 60),Z3976⟩⟩⟩,⟨⟨⟨⟨Z185,Z4024,Z185,Z185⟩,Z1076,(R (R Z2008 u111 111) u119 119),Z3318⟩,⟨⟨(R u73 Z455 73),Z4147,(R u73 Z455 73),(R u73 Z455 73)⟩,(R u73 Z1280 73),Z2211,Z3578⟩,⟨(R u73 Z657 73),(R (R Z1496 u95 95) u125 125),(R u63 Z2401 63),Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4046 u120 120),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1120 82),Z2044,Z3388⟩,⟨Z532,(R u82 Z1331 82),(R u60 (R u48 Z2240 48) 60),Z3632⟩,⟨Z723,(R u126 Z1535 126),Z2525,Z3823⟩,⟨Z937,Z1852,(R (R Z2881 u55 55) u64 64),(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z323,Z4088,Z323,Z323⟩,(R (R Z1181 u95 95) u119 119),(R u73 Z2100 73),Z3463⟩,⟨Z572,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3683⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R u18 Z982 18),(R (R Z1903 u69 69) u97 97),(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z388,Z4118,Z388,Z388⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2154 98),Z3521⟩,⟨Z620,(R (R Z1442 u96 96) u124 124),(R u126 Z2361 126),Z3735⟩,⟨(R u48 Z792 48),Z1764,(R u60 Z2664 60),Z3886⟩,⟨Z1027,(R u98 Z1944 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3997,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1043,Z1965,(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,Z1248,Z2170,Z3540⟩,⟨Z632,Z1455,(R u126 Z2374 126),Z3747⟩,⟨(R u48 (R u32 Z797 32) 48),Z1770,Z2706,Z3900⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4030 u120 120),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1088 18),(R u48 Z2016 48),Z3325⟩,⟨⟨Z497,(R Z4158 u120 120),Z497,Z497⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨Z681,(R u32 Z1501 32),(R u48 Z2453 48),Z3791⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2757,Z3922⟩⟩,⟨⟨⟨Z308,Z4055,Z308,Z308⟩,(R (R Z1151 u31 31) u55 55),Z2067,Z3422⟩,⟨(R u73 Z541 73),(R (R Z1363 u31 31) u59 59),(R (R Z2270 u112 112) u124 124),Z3641⟩,⟨Z735,(R u32 Z1618 32),(R u34 (R u18 Z2551 18) 34),Z3831⟩,⟨Z950,Z1868,Z2921,Z3944⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4103,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1190 32),Z2117,Z3489⟩,⟨Z604,(R u32 Z1400 32),(R Z2324 u111 111),Z3691⟩,⟨Z778,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),(R u60 Z2968 60),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4009 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,(R Z1983 u55 55),(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z4130,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u73 Z1264 73),Z2185,Z3553⟩,⟨(R u73 Z645 73),(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3760⟩,⟨Z814,Z1789,(R (R Z2722 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),(R u48 Z2025 48),Z3335⟩,⟨Z517,(R u18 Z1306 18),(R u48 Z2228 48),Z3613⟩,⟨Z709,Z1508,(R (R u48 Z2460 48) u64 64),Z3801⟩,⟨Z917,(R u98 Z1836 98),(R u126 Z2788 126),Z3928⟩⟩,⟨⟨⟨Z315,Z4060,Z315,Z315⟩,Z1156,(R Z2088 u9 9),Z3437⟩,⟨Z548,Z1370,Z2276,Z3649⟩,⟨(R Z750 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R (R Z966 u67 67) u81 81),Z1877,(R (R Z2934 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z353,Z4108,Z353,Z353⟩,(R u32 Z1197 32),(R u34 Z2128 34),Z3496⟩,⟨Z612,(R u32 Z1406 32),Z2329,Z3716⟩,⟨(R u48 Z784 48),(R u98 Z1742 98),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R u126 Z2998 126),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1070 u69 69) u81 81),Z1997,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4144,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u73 Z1273 73),(R Z2196 u59 59),Z3574⟩,⟨(R u73 Z651 73),Z1490,(R u63 Z2396 63),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2736,Z3911⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u82 Z1113 82),(R u48 Z2031 48),Z3382⟩,⟨Z529,(R u82 Z1323 82),(R u60 Z2233 60),Z3618⟩,⟨Z720,Z1532,Z2511,Z3813⟩,⟨Z934,(R u98 Z1840 98),Z2875,Z3933⟩⟩,⟨⟨⟨Z319,Z4081,Z319,Z319⟩,(R (R Z1177 u95 95) u119 119),(R u73 Z2094 73),Z3458⟩,⟨Z557,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3670⟩,⟨Z761,(R u34 (R u1 Z1666 1) 34),Z2594,Z3847⟩,⟨(R u18 Z971 18),Z1892,Z2947,Z3955⟩⟩,⟨⟨⟨Z378,Z4114,Z378,Z378⟩,Z1205,(R u98 Z2145 98),Z3506⟩,⟨Z616,(R u60 (R u32 Z1413 32) 60),(R u48 Z2342 48),Z3722⟩,⟨(R u32 Z789 32),Z1752,Z2654,Z3883⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),(R u60 Z3087 60),(R Z3977 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4026,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),Z3319⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4148,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R Z1283 u81 81),(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),(R u63 Z2402 63),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨Z300,Z4047,Z300,Z300⟩,Z1129,(R (R Z2058 u112 112) u120 120),Z3390⟩,⟨(R Z533 u9 9),Z1341,(R u48 Z2241 48),Z3633⟩,⟨Z724,(R u126 Z1536 126),(R (R Z2537 u81 81) u97 97),Z3826⟩,⟨Z938,Z1854,(R (R Z2883 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨Z334,Z4091,Z334,Z334⟩,Z1182,Z2102,Z3464⟩,⟨Z581,Z1394,Z2307,Z3684⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1720 34),(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R u18 Z983 18),(R (R Z1904 u69 69) u97 97),(R (R Z2960 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨Z400,Z4119,Z400,Z400⟩,Z1235,(R u98 Z2157 98),Z3524⟩,⟨Z621,(R (R Z1446 u96 96) u124 124),Z2362,Z3737⟩,⟨(R u48 (R u32 Z793 32) 48),Z1765,(R u60 Z2665 60),Z3895⟩,⟨Z1032,(R u98 Z1950 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4002,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1044,Z1971,(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,(R Z1259 u9 9),Z2172,Z3542⟩,⟨Z633,Z1464,(R u126 Z2375 126),Z3749⟩,⟨Z804,Z1777,Z2707,Z3901⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),Z2017,Z3327⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨Z694,(R u32 Z1502 32),(R (R u48 Z2456 48) u64 64),Z3792⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R Z2778 u62 62),Z3923⟩⟩,⟨⟨⟨Z309,Z4057,Z309,Z309⟩,(R (R Z1153 u31 31) u55 55),Z2070,Z3424⟩,⟨(R u73 Z542 73),(R (R Z1364 u31 31) u59 59),(R (R Z2272 u112 112) u124 124),Z3642⟩,⟨(R Z747 u31 31),(R u32 Z1620 32),(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨Z952,Z1872,Z2922,Z3945⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4104,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u32 Z1191 32),(R u34 Z2119 34),Z3491⟩,⟨Z606,(R u60 (R u32 Z1401 32) 60),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨(R u32 Z780 32),(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R u60 Z2969 60),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R Z1984 u55 55),(R u126 Z3221 126)⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z4141,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,Z1265,(R Z2191 u59 59),Z3559⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3761⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z1794 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R u48 Z2026 48),Z3337⟩,⟨Z518,(R u18 Z1308 18),(R u60 (R u48 Z2229 48) 60),Z3614⟩,⟨Z715,(R u32 Z1512 32),(R (R u48 Z2461 48) u64 64),Z3803⟩,⟨Z922,(R u98 Z1837 98),(R Z2802 u120 120),Z3929⟩⟩,⟨⟨⟨Z316,(R Z4061 u120 120),Z316,Z316⟩,Z1158,(R Z2089 u9 9),Z3451⟩,⟨(R u73 Z550 73),Z1375,Z2281,Z3651⟩,⟨Z751,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3839⟩,⟨(R (R Z967 u67 67) u81 81),Z1880,(R (R Z2935 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z362,Z4109,Z362,Z362⟩,(R u32 Z1199 32),(R u34 Z2131 34),Z3498⟩,⟨Z613,(R u60 (R u32 Z1407 32) 60),(R u48 Z2330 48),Z3718⟩,⟨(R u32 Z785 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),(R Z3015 u124 124),Z3974⟩⟩⟩,⟨⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R (R Z1072 u69 69) u81 81),(R (R Z2005 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z4145 u120 120),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,Z1274,Z2198,Z3575⟩,⟨Z654,(R Z1494 u95 95),(R u63 Z2398 63),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2745,Z3912⟩⟩,⟨⟨⟨Z289,Z4044,Z289,Z289⟩,(R u82 Z1115 82),Z2034,Z3384⟩,⟨Z530,(R u82 Z1325 82),(R u60 (R u48 Z2235 48) 60),Z3619⟩,⟨Z721,(R u126 Z1533 126),Z2512,Z3816⟩,⟨Z935,(R u98 Z1841 98),Z2878,Z3934⟩⟩,⟨⟨⟨Z320,Z4083,Z320,Z320⟩,(R (R Z1179 u95 95) u119 119),Z2096,Z3460⟩,⟨Z565,(R Z1391 u123 123),(R Z2299 u61 61),Z3680⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1668 1) 34),Z2597,Z3848⟩,⟨(R u18 Z972 18),(R (R Z1900 u69 69) u97 97),Z2948,Z3956⟩⟩,⟨⟨⟨Z383,Z4116,Z383,Z383⟩,Z1211,(R u98 Z2148 98),Z3517⟩,⟨Z617,Z1423,(R u48 Z2344 48),Z3724⟩,⟨(R u48 Z790 48),Z1754,(R u60 Z2655 60),Z3884⟩,⟨Z1023,(R u98 Z1942 98),(R u60 Z3091 60),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4027,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3321⟩,⟨⟨(R u73 Z486 73),Z4153,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u18 Z1290 18),(R Z2218 u111 111),Z3589⟩,⟨(R u73 Z663 73),(R Z1498 u125 125),(R u48 Z2446 48),Z3786⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨Z302,Z4051,Z302,Z302⟩,Z1132,(R (R Z2063 u112 112) u120 120),Z3397⟩,⟨(R Z534 u9 9),Z1344,(R u60 (R u48 Z2242 48) 60),Z3635⟩,⟨Z725,(R u126 Z1545 126),(R (R Z2538 u81 81) u97 97),Z3828⟩,⟨Z940,Z1855,(R (R Z2884 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨Z335,Z4093,Z335,Z335⟩,(R u32 Z1184 32),(R u73 Z2103 73),Z3465⟩,⟨Z588,(R u32 Z1395 32),Z2311,Z3686⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1723 34),(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R u18 Z985 18),Z1905,(R (R Z2961 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨Z401,(R Z4120 u120 120),Z401,Z401⟩,Z1236,(R u98 Z2158 98),Z3536⟩,⟨Z622,Z1447,(R u126 Z2363 126),Z3738⟩,⟨(R u32 Z794 32),Z1766,Z2670,Z3896⟩,⟨Z1037,Z1955,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
