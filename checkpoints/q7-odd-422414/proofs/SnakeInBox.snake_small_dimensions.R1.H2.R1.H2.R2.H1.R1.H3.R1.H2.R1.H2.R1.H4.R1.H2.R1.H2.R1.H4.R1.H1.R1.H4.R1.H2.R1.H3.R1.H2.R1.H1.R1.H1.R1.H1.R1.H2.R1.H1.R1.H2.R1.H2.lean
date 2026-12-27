import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136349911810076) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 13624729743) (lf 136905641320661)) (node (node (lf 1187983) (lf 12483117114) (lf 1187983) (lf 1187983)) (lf 7852204085) (lf 12617996333166656897094) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 16912449642) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399648923) (lf 53332555767837) (lf 3227973)) (node (lf 1466531) (lf 1745101) (lf 8121032807) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1876003) (lf 10134560903) (lf 10134560903)) (lf 25841409253391) (lf 123709085524113) (lf 13872528070710125068344)) (node (node (lf 936845489248256140) (lf 14630469699) (lf 936845489248256140) (lf 936845489248256140)) (lf 1396146124410372118) (lf 53332287348761) (lf 3375389)) (node (lf 12550627475) (lf 68723570860077) (lf 123709890928797) (lf 3211609)) (node (lf 56628003282983) (lf 7047028807) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 548910) (lf 1138699) (lf 1138699)) (lf 4362477609) (lf 133605361377491) (lf 14020102025498287898684)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 31339772715033) (lf 136904298930389) (lf 3408175)) (node (lf 121506572230797) (lf 106115557138589) (lf 106390194929471084095537232) (lf 3424615)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 7315529777) (lf 286744))) (node (node (node (lf 7453250302387237781643) (lf 123157516910646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816619602099) (lf 14832804051) (lf 8658034785)) (node (node (lf 47832446984211) (lf 835685) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184565) (lf 121510733373595) (lf 3391803)) (node (lf 53328528777241) (lf 11806492703664302850080) (lf 827491) (lf 3539313)) (node (lf 58827026571307) (lf 14027432139) (lf 134156727763122) (lf 16912449560)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 1712209) (lf 139104933028053)) (node (node (lf 44531361898509) (lf 12885450816) (lf 44531361898509) (lf 44531361898509)) (lf 16443154611) (lf 119311441748167) (lf 3211535)) (node (lf 50031738724379) (lf 103366643826842) (lf 68725718556701) (lf 3162439)) (node (lf 1384611) (lf 1630279) (lf 57731273269289) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1335398) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 63227757764691) (lf 136905574121656)) (node (node (lf 3422724115) (lf 868419) (lf 3422724115) (lf 3422724115)) (lf 828762948696850582) (lf 53332287332377) (lf 3178789)) (node (lf 14698373275) (lf 68723839311917) (lf 139103053717661) (lf 3244381)) (node (lf 56628003266567) (lf 7047159881) (lf 68726792478765) (lf 102264245534736))) (node (node (node (lf 5033287691) (lf 827438) (lf 5033287691) (lf 5033287691)) (lf 105564995944616) (lf 981902380739747986) (lf 139104597409980)) (node (node (lf 15944596496403) (lf 14630568026) (lf 15944596496403) (lf 15944596496403)) (lf 66524816023605) (lf 1117015867454554312) (lf 3162419)) (node (lf 990895282651873428) (lf 139101174472861) (lf 123709890961617) (lf 3359083)) (node (lf 11879653543) (lf 12175256454401242972170) (lf 1657395038864932912) (lf 12482723864))) (node (node (node (lf 95118293082253) (lf 12214681654) (lf 95118293082253) (lf 95118293082253)) (lf 133603213631667) (lf 16443449557) (lf 8657838145)) (node (node (lf 118209782145171) (lf 16241279077) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628740264) (lf 120960977551514) (lf 3522875)) (node (lf 35736342700049) (lf 106115490054320) (lf 1876195) (lf 3506547)) (node (lf 58827026554891) (lf 14832771277) (lf 68727597867123) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 5436416017) (lf 9298262528114529304756)) (node (node (lf 82209907429036952849072136) (lf 12885729344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685058197) (lf 118761685926086) (lf 3178773)) (node (lf 10537361547) (lf 1548349) (lf 123709890978005) (lf 3162451)) (node (lf 1482921) (lf 12027736542807803314182) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 3288719405) (lf 63227757748243) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 119861129461846) (lf 3422773267) (lf 3422773267)) (lf 100617260679318) (lf 66526963769369) (lf 3309861)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 9298167940976408625308) (lf 3490145)) (node (lf 100616656707719) (lf 14564270279) (lf 68726792233005) (lf 123154966773776))) (node (node (node (lf 10403029131) (lf 16241279022) (lf 10403029131) (lf 10403029131)) (lf 63225610018867) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 99516339626131) (lf 138553095848026) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023577) (lf 52232909905947) (lf 3359031)) (node (lf 10335993998) (lf 9298010295745849426076) (lf 15101264080) (lf 3244397)) (node (lf 11879653513) (lf 119860459298954) (lf 64329148424243) (lf 14630469656))) (node (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 8929061901273753084066) (lf 1761367) (lf 3260675)) (node (node (lf 118209782145159) (lf 16912449637) (lf 118209782145159) (lf 118209782145159)) (lf 33539064487979) (lf 53332555817037) (lf 3408193)) (node (lf 10625612834976674545680) (lf 581699) (lf 57731273482279) (lf 3342709)) (node (lf 102815948431499) (lf 14832738445) (lf 68727329415221) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 14630469667) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 15101206729) (lf 66528305946681)) (node (node (lf 114910844559503) (lf 133053792796736) (lf 114910844559503) (lf 114910844559503)) (lf 31339772796951) (lf 118211594469526) (lf 3375385)) (node (lf 120407060603027) (lf 68723839311931) (lf 139103053766869) (lf 3408215)) (node (lf 1876149) (lf 117661167575174) (lf 1630362445917470794) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (lf 4362477615) (lf 120410953392339) (lf 68726792364093)) (node (node (lf 10403094675) (lf 14362132566) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 136903762043093) (lf 3162411)) (node (lf 85835946946058649289785356) (lf 139101174472891) (lf 1843297) (lf 3309923)) (node (lf 1384489) (lf 15638077641) (lf 130307430383788) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (lf 63225610002451) (lf 6241853525) (lf 1056893)) (node (node (lf 47830433718291) (lf 15033253984) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3506487)) (node (lf 1228942) (lf 35738221944865) (lf 106994141352965631956762658) (lf 3441009)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 1666395090623021106) (lf 835608))) (node (node (node (lf 9731956875) (lf 123157785346106) (lf 9731956875) (lf 9731956875)) (lf 3825639475) (lf 48934106488855) (lf 3350935)) (node (node (lf 31337759301641) (lf 16643981414) (lf 31337759301641) (lf 31337759301641)) (lf 1414163272303001642) (lf 68725718605901) (lf 3522881)) (node (lf 417827) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3424633)) (node (lf 1417261) (lf 14027415695) (lf 112434528969722038816768052) (lf 15369207836))))) (node (node (node (node (node (lf 1138823) (lf 138548935098396) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 1663119) (lf 136905641320629)) (node (node (lf 1171595) (lf 133053390143546) (lf 1171595) (lf 1171595)) (lf 7852236853) (lf 12617996333166656897046) (lf 3547567)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 68725987057741) (lf 3260741)) (node (lf 1859747) (lf 1876173) (lf 7047274569) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1335397) (lf 11208302727) (lf 11208302727)) (lf 11142049619144025096206) (lf 1008921229187940496) (lf 13872528070709319761976)) (node (node (lf 936845489248256136) (lf 15033172035) (lf 936845489248256136) (lf 936845489248256136)) (lf 101717107957911) (lf 66526426882121) (lf 3522845)) (node (lf 14698111123) (lf 68723570860061) (lf 139103322218701) (lf 3359067)) (node (lf 56628540153895) (lf 5973352521) (lf 8389501035) (lf 10939924496))) (node (node (node (lf 2885787659) (lf 14362001454) (lf 2885787659) (lf 2885787659)) (lf 4362477585) (lf 120410953375891) (lf 139104664395965)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 66524279136297) (lf 136904298930377) (lf 3440943)) (node (lf 121508719730829) (lf 139101174472885) (lf 106390194929471084095537184) (lf 3457383)) (node (lf 7046832169) (lf 1663051) (lf 7047094321) (lf 1335320))) (node (node (node (lf 15944059559947) (lf 12214640694) (lf 15944059559947) (lf 15944059559947)) (lf 133602945179827) (lf 16443416787) (lf 8658034753)) (node (node (lf 47832446984199) (lf 1876070) (lf 47832446984199) (lf 47832446984199)) (lf 136902151184553) (lf 120410684874907) (lf 3440955)) (node (lf 35736342732817) (lf 96718788228420168508112928) (lf 860261) (lf 3359091)) (node (lf 58827831877675) (lf 14832738507) (lf 1099011914909499570) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 6510223437) (lf 139104933028021)) (node (node (lf 44532435656719) (lf 117660629778496) (lf 44532435656719) (lf 44532435656719)) (lf 12685090997) (lf 119311441748119) (lf 3375377)) (node (lf 50031738707987) (lf 103366643761306) (lf 68725718491165) (lf 3211591)) (node (lf 1417379) (lf 56630687899719) (lf 8121032777) (lf 3416479))) (node (node (node (lf 13355835527) (lf 868387) (lf 13355835527) (lf 13355835527)) (lf 1360112928808026126) (lf 63228026200147) (lf 136905573990584)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 101167352135846) (lf 66526426865689) (lf 3195173)) (node (lf 120409073868947) (lf 68723839311901) (lf 139103053652125) (lf 3318163)) (node (lf 56628540137479) (lf 5973286921) (lf 8389501005) (lf 105562780467216))) (node (node (node (lf 2885902347) (lf 1876014) (lf 2885902347) (lf 2885902347)) (lf 97318323159184) (lf 1089988771796639890) (lf 139104597278908)) (node (node (lf 29139004497941) (lf 14630600794) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 1794139) (lf 3277107)) (node (lf 990895282651873420) (lf 139100905971869) (lf 123709823844560) (lf 3391851)) (node (lf 12416524455) (lf 14698520779) (lf 1657395038596497456) (lf 12885426200))) (node (node (node (lf 112710479126669) (lf 133053121708086) (lf 112710479126669) (lf 112710479126669)) (lf 133602945163411) (lf 14564368533) (lf 3162371)) (node (node (lf 12282159239) (lf 16242221170) (lf 12282159239) (lf 12282159239)) (lf 1116998273120780456) (lf 120410617757850) (lf 3326269)) (node (lf 53328528744465) (lf 12953551032) (lf 1908965) (lf 3178869)) (node (lf 58827831861259) (lf 15906513101) (lf 66528306159701) (lf 102265050841116)))) (node (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 6510223377) (lf 9298276040562678857908)) (node (node (lf 82209907429036952849055752) (lf 15369502784) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16443220149) (lf 972895731106496662) (lf 3227925)) (node (lf 12550643867) (lf 35738222026805) (lf 123709890977997) (lf 3293523)) (node (lf 1876137) (lf 14430052551) (lf 128108407095464) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 63228026183699) (lf 2072701)) (node (node (lf 5570256915) (lf 123159664394326) (lf 5570256915) (lf 5570256915)) (lf 1515577) (lf 66526426767385) (lf 3326245)) (node (lf 51129505521691) (lf 106115557187765) (lf 6510338139) (lf 3514795)) (node (lf 100066833784994) (lf 15638012103) (lf 110016824868412175078228012) (lf 15369109520))) (node (node (node (lf 13624254603) (lf 16643981358) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 5973385299) (lf 1056863)) (node (node (lf 116560313360530) (lf 15033213024) (lf 116560313360530) (lf 116560313360530)) (lf 66524279021593) (lf 50033349713947) (lf 3408183)) (node (lf 10335993998) (lf 1581121) (lf 1859683) (lf 3285391)) (node (lf 15637815465) (lf 1679437) (lf 1666395641519816786) (lf 15033171992))) (node (node (node (lf 25839664226315) (lf 12482797626) (lf 25839664226315) (lf 25839664226315)) (lf 8929043885775664726162) (lf 52232775721043) (lf 3285391)) (node (node (lf 963870385950048390) (lf 16913309820) (lf 963870385950048390) (lf 963870385950048390)) (lf 33539064487963) (lf 68725987057755) (lf 3440961)) (node (lf 10625756967207516209168) (lf 614467) (lf 57731273252903) (lf 3252619)) (node (lf 102266125508770) (lf 15906480269) (lf 64329148440629) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 14027399313) (lf 66527500640313)) (node (node (lf 792713258540826760) (lf 136352327729216) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146674501828646) (lf 1777753) (lf 3424537)) (node (lf 102814874558603) (lf 33539064504349) (lf 139103053766861) (lf 3424599)) (node (lf 1026919682631073954) (lf 1646665) (lf 1630362445917470762) (lf 3506559))) (node (node (node (lf 9740205152083120300038) (lf 12214255662) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288719377) (lf 133605092925651) (lf 14020102025498824900700)) (node (node (lf 12013707411) (lf 14362165334) (lf 12013707411) (lf 12013707411)) (lf 35737953558569) (lf 123709622509769) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 53332555800657) (lf 3342691)) (node (lf 3288670247) (lf 14027399305) (lf 8657936489) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 7852466261) (lf 8658067553)) (node (node (lf 30238247673863) (lf 133055940280416) (lf 30238247673863) (lf 30238247673863)) (lf 106115288719529) (lf 12765570287405265141786) (lf 3522871)) (node (lf 10335993998) (lf 11806492703664571351088) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 1400875) (lf 6241787981) (lf 134706483585203) (lf 868376))) (node (node (node (lf 9731956875) (lf 12483076154) (lf 9731956875) (lf 9731956875)) (lf 4094074931) (lf 52232641470535) (lf 3416479)) (node (node (lf 48932092911641) (lf 16912449638) (lf 48932092911641) (lf 48932092911641)) (lf 1414163272303001626) (lf 51133398229021) (lf 3547567)) (node (lf 811043) (lf 1679561) (lf 1612345848116068390) (lf 3449251)) (node (lf 3288703019) (lf 1712327) (lf 112434676543674628493180980) (lf 10469818396))))) (node (node (node (node (node (lf 1204359) (lf 376867) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 1630351) (lf 139104664576213)) (node (node (lf 1171591) (lf 136351925076026) (lf 1171591) (lf 1171591)) (lf 12416622771) (lf 12617996333166656798742) (lf 3383707)) (node (node (lf 32437539397651) (lf 138554706460786) (lf 32437539397651) (lf 32437539397651)) (lf 846779546229620890) (lf 53332555702301) (lf 3293509)) (node (lf 368681) (lf 1876181) (lf 7047274537) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 1728595) (lf 136905641107641)) (node (node (lf 936845489248239752) (lf 1876035) (lf 936845489248239752) (lf 936845489248239752)) (lf 101717107859607) (lf 66526426882073) (lf 3244321)) (node (lf 12550627467) (lf 68723839311925) (lf 123709890863261) (lf 3391835)) (node (lf 30239724199943) (lf 7047094345) (lf 7315742797) (lf 9664053264))) (node (node (node (lf 1812062219) (lf 14630469678) (lf 1812062219) (lf 1812062219)) (lf 106114751766673) (lf 133605092909203) (lf 139104127525053)) (node (node (lf 14161240211) (lf 14630559834) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 1008925627905638600) (lf 3457327)) (node (lf 846763051944411276) (lf 106115557073053) (lf 106390194929471084095471648) (lf 3309929)) (node (lf 7046897705) (lf 58829979623499) (lf 1657395038865129552) (lf 376856))) (node (node (node (lf 24740957921293) (lf 15369420854) (lf 24740957921293) (lf 24740957921293)) (lf 133603213615283) (lf 14295916693) (lf 1056865)) (node (node (lf 12282159251) (lf 868453) (lf 12282159251) (lf 12282159251)) (lf 864792845495992488) (lf 120960977617098) (lf 3473723)) (node (lf 53328528777233) (lf 106115557171377) (lf 893029) (lf 3391859)) (node (lf 32438747488267) (lf 15906480331) (lf 133605831098546) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 5436448785) (lf 136905641074869)) (node (node (lf 82208726765350394861289480) (lf 119859653066816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12416622741) (lf 119311441649815) (lf 3490065)) (node (lf 50031738707979) (lf 846779546229620890) (lf 105180088500219139439820828) (lf 3342663)) (node (lf 1482915) (lf 56630687883271) (lf 8121032745) (lf 3473789))) (node (node (node (lf 11208417415) (lf 1335402) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 63228026216531) (lf 1121530463204868280)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 101167352135830) (lf 66526963769417) (lf 3227941)) (node (lf 120409073868939) (lf 68723570810909) (lf 8265136760400524181660) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 7047028745) (lf 8389500973) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 835630) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 1089990970819895442) (lf 139104060407996)) (node (node (lf 46731190542357) (lf 133055537627226) (lf 46731190542357) (lf 46731190542357)) (lf 35737953443865) (lf 51133398278219) (lf 3309875)) (node (lf 990895282651824268) (lf 139100905906333) (lf 15101296856) (lf 3457387)) (node (lf 15637749927) (lf 13758980235) (lf 1990771) (lf 548888))) (node (node (node (lf 918828891648401546) (lf 136351656640566) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213598867) (lf 16443482325) (lf 3187075)) (node (node (lf 14429642887) (lf 16643981413) (lf 14429642887) (lf 14429642887)) (lf 1116998273120764072) (lf 1810525) (lf 3350935)) (node (lf 53330676293657) (lf 12953551024) (lf 1941733) (lf 3277173)) (node (lf 90067113590792198824411146) (lf 14027432077) (lf 66528306159669) (lf 105563585773596)))) (node (node (node (node (lf 1543626759) (lf 14362001443) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 15101206733) (lf 2039929)) (node (node (lf 97316511015053) (lf 12885737536) (lf 97316511015053) (lf 97316511015053)) (lf 1499191) (lf 118761685926038) (lf 3277077)) (node (lf 14698127515) (lf 35738222026797) (lf 139103322218715) (lf 3342675)) (node (lf 1482925) (lf 13490512007) (lf 59930565173291) (lf 3408255))) (node (node (node (lf 13745036271623) (lf 16644333688) (lf 13745036271623) (lf 13745036271623)) (lf 3288719401) (lf 102157552558725185994768402) (lf 68727329366109)) (node (node (lf 5570453523) (lf 14362124374) (lf 5570453523) (lf 5570453523)) (lf 35737953558581) (lf 103972048106303450790821912) (lf 3162407)) (node (lf 51129237069845) (lf 106115557187757) (lf 6510338135) (lf 3539297)) (node (lf 92370185240710) (lf 13490512009) (lf 139104127393965) (lf 9664512016))) (node (node (node (lf 10403045515) (lf 16912449582) (lf 10403045515) (lf 10403045515)) (lf 32439284424723) (lf 6241820755) (lf 25636634718)) (node (node (lf 1237015) (lf 15369764960) (lf 1237015) (lf 1237015)) (lf 94300641436780481642561560) (lf 12765570287955625001034) (lf 3424567)) (node (lf 1261718) (lf 35738222010417) (lf 63229100089443) (lf 3375473)) (node (lf 12416524425) (lf 5436448843) (lf 1666395641519816754) (lf 827416))) (node (node (node (lf 25839664226311) (lf 117660227125306) (lf 25839664226311) (lf 25839664226311)) (lf 8929061900174174208146) (lf 52232775721031) (lf 3293443)) (node (node (lf 31337759301653) (lf 868454) (lf 31337759301653) (lf 31337759301653)) (lf 33539064422427) (lf 53332555816989) (lf 3473729)) (node (lf 319523) (lf 680003) (lf 56631493189671) (lf 3375481)) (node (lf 94569476931722) (lf 14027415751) (lf 68727597867093) (lf 123155772080156)))) (node (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 15101206673) (lf 13872528070710125199448)) (node (node (lf 936828446616682632) (lf 138551351017536) (lf 936828446616682632) (lf 936828446616682632)) (lf 1396146674501828630) (lf 66526426882133) (lf 3490073)) (node (lf 120407060603019) (lf 68723570860085) (lf 139103053766813) (lf 3490135)) (node (lf 1368103) (lf 5436416071) (lf 1630362445917274154) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 12482723886) (lf 110512261177481) (lf 110512261177481)) (lf 4362477613) (lf 118211795902611) (lf 14020102025498824900668)) (node (node (lf 10403111059) (lf 133055269191766) (lf 10403111059) (lf 10403111059)) (lf 35737953558553) (lf 136904298930391) (lf 3457325)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 53332555735073) (lf 3359079)) (node (lf 3825541159) (lf 15638143177) (lf 7315726417) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 92487031301390908245950482) (lf 7852499029) (lf 8658067521)) (node (node (lf 47830433718279) (lf 136354475212896) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184567) (lf 121510733439179) (lf 3277113)) (node (lf 18143888220177) (lf 11806492703664571351072) (lf 15302680738) (lf 3482023)) (node (lf 32438747504683) (lf 7315529805) (lf 134156727894226) (lf 16241279000))) (node (node (node (lf 9731956871) (lf 15369453626) (lf 9731956871) (lf 9731956871)) (lf 7852171315) (lf 52232641470487) (lf 3449251)) (node (node (lf 84628054252200188107210772) (lf 16241279082) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272302936090) (lf 68725718605853) (lf 3178821)) (node (lf 1368227) (lf 1745097) (lf 1612345298024710182) (lf 3473785)) (node (lf 4094009387) (lf 1712271) (lf 112434676557187076642734132) (lf 10469851164))))) (node (node (node (node (node (lf 1335431) (lf 1335342) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651596) (lf 114362766901390) (lf 139104664576181)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 12685058227) (lf 12617996332616565440534) (lf 3227913)) (node (node (lf 32437539397643) (lf 138555109113976) (lf 32437539397643) (lf 32437539397643)) (lf 103366643826858) (lf 68725987057693) (lf 3342661)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 66527500754985) (lf 3375485))) (node (node (node (lf 10134610055) (lf 835619) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417102) (lf 50033618231379) (lf 136905574121688)) (node (node (lf 1204243) (lf 835651) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 66526963769429) (lf 3293473)) (node (lf 14698111115) (lf 35738221912093) (lf 139103322218653) (lf 3490139)) (node (lf 56628540203047) (lf 5436416009) (lf 7315742765) (lf 100065222246416))) (node (node (node (lf 2885804043) (lf 15033172014) (lf 2885804043) (lf 2885804043)) (lf 106114751733905) (lf 133605361344659) (lf 139104597410012)) (node (node (lf 14161436819) (lf 15369715802) (lf 14161436819) (lf 14161436819)) (lf 35737953542169) (lf 1117012018962530504) (lf 3522863)) (node (lf 990878240020267148) (lf 139101174472877) (lf 106390194929471083827036192) (lf 3342697)) (node (lf 7046766601) (lf 58829979607051) (lf 1657395038865129520) (lf 12214255640))) (node (node (node (lf 86321394720907) (lf 12214648886) (lf 86321394720907) (lf 86321394720907)) (lf 102816619585683) (lf 14832836821) (lf 1056833)) (node (node (lf 14429642899) (lf 1876074) (lf 14429642899) (lf 14429642899)) (lf 1116998273120780468) (lf 120960977617050) (lf 3506491)) (node (lf 53330676293661) (lf 106115490054320) (lf 958565) (lf 3424627)) (node (lf 58827831894059) (lf 13758980237) (lf 2007157) (lf 10469359644)))) (node (node (node (node (lf 89070240874630) (lf 12483584058) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 6510223433) (lf 9150688575524852891828)) (node (node (lf 82209907429036952849072140) (lf 123158187999296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16443187381) (lf 118211661586583) (lf 3522833)) (node (lf 10537361555) (lf 102816283967642) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 1417385) (lf 12027664485213765386246) (lf 108807751456828358694338600) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 50033618214931) (lf 136904768684216)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 101167352037526) (lf 53332287234073) (lf 3260709)) (node (lf 8043618171440365453450) (lf 68723570745373) (lf 9298154428528259072156) (lf 3440993)) (node (lf 88859811120682653817520134) (lf 14027399367) (lf 7315497005) (lf 119856431841296))) (node (node (node (lf 9597722763) (lf 868398) (lf 9597722763) (lf 9597722763)) (lf 32439284441139) (lf 1089990970954113170) (lf 1139544861982818492)) (node (node (lf 10182981059645553156114) (lf 136354072559706) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524816023593) (lf 51133398212635) (lf 3326259)) (node (lf 10403111055) (lf 7084401006900703232156) (lf 15101296848) (lf 3178861)) (node (lf 12416589993) (lf 14698504331) (lf 64329148555315) (lf 14362001432))) (node (node (node (lf 918828892453707914) (lf 138550679928886) (lf 918828892453707914) (lf 918828892453707914)) (lf 6863008549520194945170) (lf 14832803989) (lf 3195139)) (node (node (lf 14429905047) (lf 16644874360) (lf 14429905047) (lf 14429905047)) (lf 1531963) (lf 53332555817045) (lf 3375425)) (node (lf 53330676293649) (lf 12953518256) (lf 2007269) (lf 3309941)) (node (lf 90068884532266470469812234) (lf 15906611405) (lf 68727329415253) (lf 10469531676)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 14027432081) (lf 66528306077753)) (node (node (lf 114908697059469) (lf 12885770304) (lf 114908697059469) (lf 114908697059469)) (lf 31339772796967) (lf 118761685827734) (lf 3293461)) (node (lf 102814874558611) (lf 35738222026781) (lf 123709890977949) (lf 3359063)) (node (lf 1876141) (lf 14430036103) (lf 59930564976683) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 16912449571) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 102158438002440724053245970) (lf 68727329235005)) (node (node (lf 10134659219) (lf 15369683030) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 123709622509781) (lf 3326247)) (node (lf 51131384569877) (lf 106115557187741) (lf 6376087639) (lf 3162467)) (node (lf 100066766635142) (lf 14564335817) (lf 138554371768524) (lf 9664544784))) (node (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (lf 63225878470707) (lf 7852433491) (lf 8658067577)) (node (node (lf 30238247673875) (lf 15033221216) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 12765570287955625000986) (lf 3473719)) (node (lf 1261710) (lf 35738222010401) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 15637881001) (lf 6241755211) (lf 1666395641519685682) (lf 1875992))) (node (node (node (lf 1215980696489771014) (lf 119859250413626) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1482805) (lf 52232775720983) (lf 3326211)) (node (node (lf 31338296188951) (lf 16241279078) (lf 31338296188951) (lf 31338296188951)) (lf 32439015923739) (lf 68725718605909) (lf 3506497)) (node (lf 352291) (lf 811075) (lf 1612345848116297798) (lf 3408249)) (node (lf 102266058326154) (lf 1712331) (lf 68727597867061) (lf 10469810204)))) (node (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 123709085556881) (lf 13872528070710125199416)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501730326) (lf 66526963769431) (lf 3522841)) (node (lf 120409073885339) (lf 33539064438813) (lf 139103322218709) (lf 3539287)) (node (lf 30239724216359) (lf 5973286983) (lf 1630361895557480490) (lf 9663873040))) (node (node (node (lf 109962438189190) (lf 12885426222) (lf 109962438189190) (lf 109962438189190)) (lf 3288702993) (lf 133605361361107) (lf 14020102025498824769596)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 66524816023607) (lf 136903762043081) (lf 3359023)) (node (lf 103914386186381) (lf 139100906021021) (lf 53332287299617) (lf 3408231)) (node (lf 7046766631) (lf 14564270217) (lf 7315726385) (lf 10469212184))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 92487031319405306755432466) (lf 14564368595) (lf 1056889)) (node (node (lf 47832447000599) (lf 138553498501216) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 121510733439131) (lf 3359035)) (node (lf 35736342732825) (lf 11806492703664571285536) (lf 1876069) (lf 3506545)) (node (lf 25841543503883) (lf 7315628109) (lf 134156727894194) (lf 16643981336))) (node (node (node (lf 9731956871) (lf 12483084346) (lf 9731956871) (lf 9731956871)) (lf 4094107701) (lf 47834326425623) (lf 3482023)) (node (node (lf 84628054252196339615170568) (lf 16643981418) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1414162721943142426) (lf 68725987057749) (lf 3195205)) (node (lf 1400995) (lf 1876169) (lf 1908841) (lf 3506553)) (node (lf 7315234859) (lf 1663175) (lf 139104933028083) (lf 133051376877596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a484c4410921 0x16ca485c7b10476 0x90c41f490d8aca 0x8e43d5490f8476) (w 0x15da487c90f0f4a 0x15e2488c37106ee 0xe1a489c17502f6 0x243c2e54915876e)) (q (w 0x24663c9873c922f 0x1d0448dc77b0d85 0x235c2c088dc923b 0x248625887d8923f) (w 0x1be2491c7930ddd 0x248446b46f98d06 0x1dec3bc492191f2 0x1d62493c6f3124b))) (q (q (w 0x172c494c7790ef6 0x24b612183609257 0x1cba497c7930d7d 0x24ce3bc89318ef6) (w 0x195249ac5810c39 0x1dd249bc6850f22 0x1e4c3c849398f26 0x24f632a872d1277)) (q (w 0x24643ba493f8a8e 0x250e3c986de9283 0x1d0a4a2c4130f69 0x25262be89478cfe) (w 0x1dd24a5c1cb0559 0x253632a893b9276 0x248c35f494f926a 0x24e649c86d092a3)))) (q (q (q (w 0x24524a9c4b10f9d 0x1e4c3aa495587c2 0x172c4acc79112af 0x106c1c3495b8caa) (w 0x1dcc3a8495d882e 0x61c2d986ad0ea3 0x16cc3a8870092bf 0x1ccc34645b386f2)) (q (w 0x8923a8c75f0d1b 0x12943e94961834e 0x2596134830692c7 0x19524b3c23906c1) (w 0x35415649698f36 0x104c0b5854692d7 0x14cc29a88b092db 0x22cc29b88c292df))) (q (q (w 0x160448b496f92de 0x25c60f38226922f 0xd842a3861b0b95 0x25ce377872d0eaa) (w 0x25d60c0826d001d 0x1aa4364c7830d91 0x56a4bbc18704ba 0xafc14d497981de)) (q (w 0x25f618c835a92f7 0x18f24bfc28f0c25 0x260632b85f7063a 0x260e11a858d0b8d) (w 0x26161d783b7092d 0x171a4abc9570e79 0x168c2c086231252 0xc1c43b49878cae))))) (q (q (q (q (w 0x9ba4c4c1db03ce 0x83c324498b850a 0x250c377498d8416 0x223c28a889c931f) (w 0x1dcc3494991911a 0x264e22f89548d27 0x13a4273854d0a9e 0x1ca43b98700932b)) (q (w 0x1782286c50d06f2 0x205c00749978bfe 0x266e34287869333 0x1bdc4cec7330e61) (w 0x268633e86d4933f 0x1bc63c4878b0de1 0x1e4c39149a386be 0x1b9a4d2c72d0e47))) (q (q (w 0x1e2c37046818d02 0x1a063408726934f 0x1e1a4d4c81b001d 0x14dc46047238e46) (w 0x20e400749ab91a2 0x26be409800e935b 0x3a40fc81f001d 0x43c08889b1901e)) (q (w 0x26d610883509367 0x1c1a4dbc36b06de 0x1acc1bc89b98cf2 0x26f620c83869377) (w 0x15444dfc5230a3e 0x144c4de49c18a9a 0x1e5e3cb8654937b 0x270e291851f070d)))) (q (q (q (w 0xd1c326821506d9 0x146c1e584e8938b 0x272604189a8938f 0x1b124e5c5151329) (w 0x1bd411489cd8cfe 0x2746041881e939f 0x14d440b8083001d 0xacc14f49d393a2)) (q (w 0x223c29a888a93ab 0x276620a838693af 0x14dc42f49db9126 0x14dc46349dd90ba) (w 0x209400749df916e 0x3a4f1c38713c3 0x1b424f2c123024e 0x249c31049e78f26))) (q (q (w 0x27ae4f386ee93d3 0x15bc32349ed853e 0x1dec38d49ef8ada 0x1c5e3c9871693e3) (w 0x1e624f9c80b001d 0x195436289f58eba 0x1b1a4fbc2290d8b 0x27e611486c78d06)) (q (w 0xafc45f49fb8e3e 0xe1a4fec88b10ba 0x127c43649ff8a36 0x1e22500c86110ba) (w 0xafc46e4a038f16 0x55a502c861111e 0x28260928a078106 0x1b2a505c80b001e)))))) (q (q (q (q (q (w 0x19ce357825f0ce6 0x283645b88170335 0x1922507c6fd06f1 0x66a508c56d0ade) (w 0x1aca41cc8f31072 0x13a233cc1870cf2 0x17fc31546b3879e 0xda410483069427)) (q (w 0x15bc2ef4a15866a 0xd7a50cc569142f 0x4a40ad499f933e 0x21e429a88749437) (w 0x287e2218494943b 0xac2510c083135d 0x26a2511c17d0302 0x289609481250242))) (q (q (w 0x289e0928121001d 0xab402a80c3001d 0x28a6077815902aa 0xbec515c9a70da5) (w 0x17fc2ef4a2d8542 0x28c64e7835e945f 0x394519c12302a9 0x28de3c58724946b)) (q (w 0x1d042bd47198e32 0x197c333889a9473 0x28e633e8a389477 0x28f632f866511b9) (w 0x153a48dc91b0da9 0x19643f04a3f87c6 0x290e1e784e49483 0x291647b842d1191)))) (q (q (q (w 0x291e18c83171005 0x19541af89230f21 0x1fea491c32b0f23 0x2152524c87f062e) (w 0x15ea525c7e70656 0x255c2e54a4d8b02 0x293e403800e92af 0x222c09185371119)) (q (w 0x288c0074a519442 0x29562aa88d894a7 0x295e2b4856f0bb9 0x1e6a52cc17d0369) (w 0x984183479b8e66 0x15bc3144a5b8666 0x19fc3ad4a5d8ad6 0x210c24f885294bf))) (q (q (w 0x237c27e88c294c3 0xe042114a638fea 0x1e4c3a4442386fa 0x1a1436f82fc94cb) (w 0xc8c0f382fc94cf 0xbac0c882e694d3 0x63c0ca82e885cf 0x29ae11b836085d7)) (q (w 0x194c11b89cf06c1 0x1d9e3bd876694db 0x1eba3c9c7930ec5 0x211404081a714da) (w 0x29be0388533111a 0xd72538c085001d 0x2322539c63f0de2 0x29b253ac85f034e))))) (q (q (q (q (w 0x29943c34a6d834e 0x1e2c3694a778b32 0x1d8a53dc76514f3 0x29f631f899b9336) (w 0x188a53fc28b06a1 0x39c0074a818eea 0xa2c1844a8381da 0x280c3bb4a85850a)) (q (w 0x2a2630f863b150f 0xa6a545c16d0f9d 0x79c1158a8d9236 0x11ec2be4a8f84ae) (w 0x82c0fa447b8bb2 0x19aa548c309061e 0x43548a938f06 0x7840f48a95830e))) (q (q (w 0x2a5e04087a883c3 0x274254cc4b10c41 0x1e2c3b24a9b810a 0x175453d829c953b) (w 0x188423b829c953f 0x1a1433d87750da6 0x11de32987630eca 0x11cc14e89390c41)) (q (w 0x194c23b85d708fa 0x11f60f3822a88ef 0x1d8e2ea8a7b0541 0x1cfe3b2878b0e7d) (w 0xd7a53dc2bd0f9d 0xaa2550c22712a2 0x2551c19d049a 0x55a335c66d0cd6)))) (q (q (q (w 0x8241b4466d822a 0x2a960fb81f5066a 0x175a553ca030ead 0x28ac1504aa98bd2) (w 0x2ab6091881e9557 0x24e614f89390c45 0x1b84557c78b0d81 0x2ace16887ce9563)) (q (w 0x2ad615e82bf0fbd 0x263e1ae898f05f9 0xda255bc6530632 0x79c4294ab986a2) (w 0x4a42734abb910a 0x2afe12b82fe957b 0x1ba2560c1a70455 0x17a431f46838d06))) (q (q (w 0x2b0e53d89d68dd3 0x15f254cc2c51531 0x250c3c34ac5834e 0x2b260428158958f) (w 0x11de12b85e908ed 0x172a540c5811501 0x188a565c4130476 0x19fc37a4acd8b02)) (q (w 0x2b462f38646959f 0xd843adcacf0eb5 0x179c188864a959f 0x2b56515829a95a7) (w 0x55a56bc2c50f9d 0x14644ff4ad980ae 0x2b6e4f284ea93ff 0x2b76095844309d5))))))) (q (q (q (q (q (q (w 0x48c27580c102a9 0x2b86234860e95bf 0x27ae1ae89eb0539 0x2b42571caaf0ec9) (w 0x2b962e98ad18b42 0x2b9e27685e70c95 0x27fa095c12b09cd 0x1d32574c4e50726)) (q (w 0x167c3728aeb8eba 0x236c43c81e7157e 0x1934149864695db 0x191c149860e95df) (w 0x95c17d4af18c9a 0x2bd63c5874a95e7 0x26a57bc4630895 0x15545764af9848e))) (q (q (w 0x2bee2aa859e95db 0x1d2a57ec68305f1 0x20c5384aaf955e 0x4a4187480b9016) (w 0x274429989c894e3 0x14cc43c4aff810a 0x2c06091812110ee 0x2c0e46b85331191)) (q (w 0x1bf4388c7830e21 0x1d943a0847a960b 0x1b04361867b0cfa 0x1e0c387447b8456) (w 0xde41e486fd0e1f 0x26f628889bc8ecb 0x293a583c54d0aa2 0x5fc5484b09810a)))) (q (q (q (w 0x24b2585c30f1523 0xce4325492d8ca6 0x2c3e3298acc961b 0x26ba588c5a30c81) (w 0x139427480c5024e 0x31c060894a9627 0x288427581b714b2 0xe1c20c840714a2)) (q (w 0x224c58985110a26 0x14dc44689d71026 0x15fc3134a519116 0x2c5e0168158962b) (w 0x29465288b19810a 0x184c2ef4b1b880a 0x644225862f163b 0x296406082a7054a))) (q (q (w 0x13ac58d815b036e 0x15741d883b30a2a 0x13a42888513070e 0x22344eb803113ca) (w 0x204c528888b0a6e 0xb1444d42a59126 0x56c07281b694a3 0x204c58b89e5001e)) (q (w 0x14dc44682a5079e 0xa9615284031116 0x2c5e042802d02b5 0x12541c984b7070d) (w 0xe4c24b4b1b8932 0xfd424b4b1f8976 0xe1c22f84610a96 0x153a1facb1f1636))))) (q (q (q (q (w 0x138c0ad495592aa 0x11042754b21911a 0x2c962d185c89647 0x56a593c77b0e81) (w 0xa940778499080a 0x252e4a58a589653 0x5640778a210186 0xa940778b191652)) (q (w 0x31451081589653 0xa940778b191652 0xab40e581b49657 0x2cac0ad8a21018e) (w 0xa9440980ef1652 0x10644ed4b299632 0x2cae289838693b7 0x1392596c3230fd9))) (q (q (w 0x204c0db4b2f8a22 0xc42494b319652 0x276c25b8b31005a 0xc424c4b33854a) (w 0x119c1c34b35805a 0x223459a8ada966f 0x204c599888f0a66 0xc42034adb854a)) (q (w 0x2b6c5988b338052 0x28860428a2095b7 0x6dc0168031092d 0x2ca41528813096e) (w 0x276c59981b68063 0xc60188b291026 0x79c1128ae30bb1 0x225c20b890f0aaa)))) (q (q (q (w 0x261441f8387112a 0x674449802d1666 0x216412b8439084a 0x223422088991652) (w 0x2b6c018888f0a66 0x4a458b4adb854a 0x14cc4468adb10e2 0x204c0db8031111e)) (q (w 0x2b6e1ff80319652 0x125a571c3e309cd 0xa944498b351326 0x2cc40168adb0062) (w 0xc42998b209327 0x2cc459a802d0052 0x16542e34b17854a 0x1d642cac2250af2))) (q (q (w 0x1a1433e86bf0e7a 0x243c58787750ef2 0x226c04f82c50b02 0xfd425e83e70f96) (w 0x126c0e48b17111e 0x125c44a81b3112e 0x224c3298993107e 0x2164152819d1026)) (q (w 0xa456d80311652 0x8e5988023005a 0xc623483bf070d 0xcc01883f70a95) (w 0xffc24c89d713ca 0x1b9417e83110c96 0x1d3427184e10cfe 0x16841f2859d07a2)))))) (q (q (q (q (q (w 0xf0c01188131126 0x6ce44b805d0206 0x2792152c4690a99 0x224c1e880310066) (w 0xce02e80231026 0x14dc06284991115 0x191a1fac88d025e 0x275c1fb854b0066)) (q (w 0x138c24c83cb09c2 0x6cc1ff805d07ea 0x12ec1c3403390e2 0x79c41f41b3896e) (w 0xce43888970066 0xacc16282af10b1 0xffe2a7888e87eb 0x19fc3a685a30b39))) (q (q (w 0x20fc0f382fd0dca 0x1fb4019889d0646 0x21c444b81030786 0x264e1cb84988067) (w 0x14cc1f183e107fd 0x4541ffc88d07a2 0x4a41ff4adb80ba 0x56c02e8adb0066)) (q (w 0xa7c48d82248067 0x246e261838687ff 0x1c92019c4030065 0x2a9c2e3472594f2) (w 0x110c5104a798c82 0x21c256dc533111a 0x2b245894b1783ce 0x6cc24b4b218066)))) (q (q (q (w 0x15e2594c407082a 0x160458789419282 0x1f2c44d82c5034e 0x126c25e88590aaa) (w 0x22542a582b1112e 0x10f422289db1132 0x20fc5108023018e 0x222c299888f1652)) (q (w 0x223444980330a6e 0x14dc44584991642 0xe1a21ecb21111a 0x12644c28b2188c2) (w 0x2cc621e889307d2 0xfd44c38081121d 0x148c3e5889b113a 0x2b6c44781b3097a))) (q (q (w 0x126424b88970936 0x224c5988407112a 0xfd621e80330046 0x16142f8838d03c1) (w 0x171c31d859b0afa 0x1d543c3874b0e82 0x1b0c342867b0cfa 0x69c11486bf0d82)) (q (w 0xac444c88590aaa 0x168c48780c7088e 0x48c44a889709d6 0x20fc5108081014e) (w 0x14444ed840700e2 0x14dc29a888d1322 0x13b41fa888b13ae 0x22244088653087a))))) (q (q (q (q (w 0x8e01980231122 0x189c317828f0c21 0x8942b8859a8067 0x1d54360874d0b8e) (w 0x1b94342867b0cfe 0x168c17e86df0dc2 0xfd60f386530646 0x1e0221ec5111655)) (q (w 0x101401146bf93f2 0x1b7e48783f48047 0x1882011c02302b1 0x1d362f4874b894a) (w 0x281a36fc6df107d 0x204c5418781824e 0x155444b49f98046 0x29f42eb4adb912a))) (q (q (w 0x29f632982570646 0x2a0a515ca2b0539 0x2b942cc4b319026 0x2cd609386b295cb) (w 0x165259cc9e70ea9 0x19fc3aa86c30e86 0x1b5436b86850cfa 0xb142c0829f0da2)) (q (w 0x223a2cac1a70ca6 0x27e444685330aa2 0x6cc1e684068cff 0x223c449867f091a) (w 0x28844098a830a66 0x8c4fc888d01ce 0x18ac0eb85928cff 0x165444d86d18c4e)))) (q (q (q (w 0x20fc11d8895112e 0x354449849108c6 0x8c3e580ef10b2 0x1eac4ed84b70832) (w 0x14cc447867f083a 0x18ba4fcc9f9111a 0x8ec2ca4b3b83a6 0x19fc1fd89f8967b)) (q (w 0x27e61fb854e8cff 0x14dc44689d709c2 0x55a59fc67f1116 0x190259fcb3f0806) (w 0x276a53bc65314ee 0x9c203854d08be 0x264458984e5005e 0x1b7c44b4991911a))) (q (q (w 0x21c43f6841d112a 0x40c0948115080e 0x2c4c274802f004e 0x14d459f8991111a) (w 0x19fc4eb888b0a6e 0x15c42e346df8046 0x101c1d885509323 0x8c0608a211627)) (q (w 0x276c4498513070e 0x14dc44686df0a22 0x2cfc33f888b13ae 0x53c01784069683) (w 0x2d042754b4393ca 0x1b7c28889db1686 0x22344eb80231026 0x2cfc33f888b0a6e)))))))) (q (q (q (q (q (q (q (w 0x19fe11d83f48047 0x23cc473887d1096 0xe1c47187b30ff2 0x4a45a18419083a) (w 0x145428984eb0206 0x278a36fc4e50a2e 0x53c28984070832 0x2762409c4eb09ca)) (q (w 0xec440949d78832 0x153c2a8851313c6 0x2c006882513ae 0x1b7e59786df000e) (w 0x14541a8824b06d9 0x6240c5818d09ca 0x20408a812913ca 0x1b7c0ac8155010a))) (q (q (w 0x107404084068dbf 0x69c35f8b0e9027 0x26a429b89988d7f 0x2cbe0e58a5893b3) (w 0x30c59fc94b0561 0x2d0e07281551683 0xdba3e1c7c3001d 0xba42ca8b45845a)) (q (w 0x6240c68829105a 0x11842484b478c2a 0x15442a683fb13ae 0x20945a38835097a) (w 0x293c3e189f3001e 0x2d1e07380ef01aa 0x15a42b7826f0bbd 0x11841c3844d0332)))) (q (q (q (w 0x101c2a68419082a 0x12425a4c48f0916 0x2d362a88b4b87f6 0x21944718b3d11dd) (w 0x1ecc3eb88e71096 0x12dc409840713ae 0x2d245a684bd091a 0x20c0ab805d144e)) (q (w 0x2c07380ef01aa 0x2afc12b8a2a9693 0xdbc145836c9457 0x6440ca824b169f) (w 0x2d4e3aa85c896a3 0x91c5aac03f0139 0x1bf25abc0790142 0x1bf61bc80011526))) (q (q (w 0x3340648039006a 0xe60ae80fd0202 0x262c137828706d5 0x93c12a8a94819b) (w 0x69c4ab85789527 0xa4c30949578b02 0x194c4ab4b598c86 0x2d1e5a48b4692af)) (q (w 0x3a5a4c4610a99 0x8ec35f41898312 0x20d43d18829058a 0x3c3e189f3149e) (w 0x2042028499018a 0x1c41fe85510936 0x2d1c0ac815500aa 0xb6c52c82b08d7f))))) (q (q (q (q (w 0x288c51480c316b7 0x5640aa805514a6 0x12f420284969447 0x2d1c0ac8a230d7e) (w 0x20944eb854e8d7f 0x288e21c89e509be 0x17a41878a7d101d 0x60441887e5106a)) (q (w 0x3c4f989ad02fe 0x28a60e782e8901f 0xdba53ec36d06d6 0x29f41a882eb0422) (w 0x15c5a88273061e 0x55c407800b00f2 0x189c2b78032901f 0x15ac1dc8386968f))) (q (q (w 0x1454289880f168e 0x15442a684ed0a2e 0x288c0aa80ef0916 0x109422084390886) (w 0x1e40ab480f8d7e 0x55c02c8a829447 0x20944f284eb02aa 0x203c2898b4d0366)) (q (w 0x12dc4f149e58d7e 0xf8402e8123076e 0x1394273854f0a9a 0x1afe35f880f13ca) (w 0x2b22407c2690561 0x1afe35f89e581da 0x2d762a883e90a99 0x2d7e1bd8381098e)))) (q (q (q (w 0x2d86041808513b1 0x191a589c4191625 0x2d8e1c384690b72 0x270c4e089c5082a) (w 0x1eb411d83f51356 0x2c4c1cc8813080e 0x17408888750fe2 0x40c4ef800f144e)) (q (w 0x22ec40b8b6102ae 0x205e35f88b91086 0x275c59e84c1117d 0x277c40984070f5a) (w 0xf441fb8a3e96cb 0x75c5898592947f 0x11b445f86270c56 0x1eb44eb854d167a))) (q (q (w 0x28fc409840716ca 0xbc07589dd0f9e 0x210c45c88170006 0x56406a89df1176) (w 0x262240bc6bf16c2 0x166c32082730622 0x28943a4878901d6 0x1d5c43b86850cf6)) (q (w 0x17241fa85550eaa 0x168c3f9823b119a 0x14845a887af0bba 0x13b4230846d1356) (w 0x270420489d7083a 0x56432985510a9a 0x21145b081570206 0x206c2ae88c91196)))))) (q (q (q (q (q (w 0x1afc4ef88170a6e 0x1d2615982aa8cf7 0x9d42bc8b0f033a 0x19f4513873d0ef2) (w 0x1d543ac80eb0d0a 0x23342e589dd0aaa 0x177411d8581167a 0x2d443d787d1119e)) (q (w 0x1074260845f08d2 0x55c329840913ae 0x21145b0815901aa 0x206c2ae88c91196) (w 0x1afc4ef88170a6e 0x101a33dc67b0936 0x17458986858732 0x28fc203473d9352))) (q (q (w 0x1cf4001802f0ef3 0x56440b85370cf6 0x19ee35f8b6102ae 0x23342aa825708f5) (w 0x21dc2f2807103ce 0x31409080c302b2 0x277c006855d017a 0x23240d388cb1162)) (q (w 0x145a189dd108a 0x18a223dc6bf0cf6 0xa7c2bc82b30afe 0x270c36a87410c22) (w 0x19f636184c30cfa 0x2cf42aa8229119e 0x2d443d788cd0476 0x1c404087d10bca)))) (q (q (q (w 0x55c06a80c1017e 0x23240d3847b02aa 0x342ae88451196 0x145a189dd13be) (w 0x153c23386bf0cf6 0x19f445f447b8aa2 0x8ec59e85550452 0x17945a887ad117a)) (q (w 0x2fc03880810f9e 0x5540ab80d50182 0x119c4ef800d0aba 0x69c45d85510a9e) (w 0x11ec29b88431172 0x19ec0028b4313ba 0x2ac455f467d8d7e 0x79c45e822b0dab))) (q (q (w 0x56443a85e500e2 0x2f406281210186 0x22e40d3867d0206 0x11ec29b88bb1086) (w 0x27744ef800d0aba 0x1afc33d80051686 0x55c05e815888f7 0x19ec23d83fd0cfb)) (q (w 0x30420184ea88f7 0x48c0aa81570cf7 0x9a4187473d88f6 0x205e16d836a8e83) (w 0x64416b81b50555 0x206e4dd8186836b 0x26261b7821106d5 0x26ee2a783b70a99))))) (q (q (q (q (w 0x191a513c3110c99 0x74c1254b0f88d2 0x130c58e4b139312 0x278c0c08183104a) (w 0x112c28a8513001e 0x1b7c2a7855108be 0xff4041808516a2 0x11ec35f80810806)) (q (w 0x137c36f46bf8e7a 0x19fc473473d89c2 0x212c3d9887d11c6 0x275c3fc89ef11e6) (w 0x10741fb86df08be 0x40c39e854f0a9a 0x1afc0ab81150252 0x17fc323447b88f6))) (q (q (w 0x21d429b88768cff 0x22c408487f08d7f 0x22e429b88c88dbf 0x210c29b88448e7b) (w 0x1f3c29b87d0904b 0xaf40d387d8963b 0x168c27e864096c3 0x15a42ae4b658ca6)) (q (w 0x64c01e83868abb 0x2d9e06080f2807b 0x150a5b4c4eb1646 0x104c2a3499f933e) (w 0x2db6041815896d7 0x17723afc7330ebd 0x10fc2738b6f88da 0x2dce28a864a96e3)))) (q (q (q (w 0x75e31381d70c55 0x61a5bac64b10a9 0x2b8c27546738ce6 0x2dde20f854e95c7) (w 0x24ee32a893b0c41 0x24f42a14b798bd2 0x2df651b879496f7 0x196c279865509aa)) (q (w 0xb4c0804b7f8a66 0x1c9414e4b81806e 0x1c96216825709ae 0xd725c1c4bd0929) (w 0xd725c2c65d0656 0xc224f4c66313d2 0xbdc2ec4b878252 0x168c2cc42f78b3e))) (q (q (w 0x941da803e9713 0x10bc21386fc876b 0x246e260891a9717 0x150a5c6c4f309b1) (w 0x1cc24d2c4d7134a 0x9a42ef47318ebe 0x160c20785c48ebf 0x1c6c4988542971f)) (q (w 0x58408887e68e37 0x2e46123836e9263 0x29620a8c07902a1 0x5ac3e24b938392) (w 0xd241b54b958f4a 0x19543cd871c972f 0x2e663ca86548f37 0x1f9a5cdc50716f5))))))) (q (q (q (q (q (q (w 0x13cc27a8855067e 0x2dd62798b75173b 0x2dd25cfc4f316f5 0x12c43e24b7589da) (w 0x1e243c587949743 0x18ec3cac6550f13 0x1c1e38383789747 0x20fc5d2c16d0f89)) (q (w 0x2ea625287c4974f 0x15dc32a89f50e85 0xb9431647438b02 0x2eae041815a93eb) (w 0x1c725d6c4a10f89 0x1e24320471d8e66 0x11b42a647898caa 0x1a0c3ce4baf88d2))) (q (q (w 0x1b6a5d8c65505fe 0xa743ce86db8df6 0x37c1628bb38caa 0x2ede19187e6976b) (w 0x2ee6248802f0929 0xbea5ddcbad1085 0x1cc42a04bbd8646 0xacc1b74bbf8b8a)) (q (w 0x1e663cc86549783 0x12425e1c6db0541 0xb7c3174bc58936 0x2f2625e86d0978f) (w 0xaac156802d14b1 0x25664ac86549797 0x1dba5a4c45f1691 0xde42fd87050e56)))) (q (q (q (w 0x2f3e2c08576979b 0x2f4639789f10905 0xab25e9c2db0555 0x1c041bc4bd58182) (w 0x1714553863a8e03 0x1b843c58b9897af 0xc223c5c2fd0dc3 0x74c1b74bd98526)) (q (w 0x201e4038a8297b7 0x562541c1cd0b25 0x10242a74bdd81aa 0x2f8624d854c97bf) (w 0x184a382c70506f1 0x2f8e2ee85e50512 0x1ade1bc89b90d6d 0x16ca4a6c94d0c45))) (q (q (w 0x2c141bc42038406 0x1c9e39987269373 0x2132582c12d09d5 0x253c42647438e86) (w 0x2f9e061815497cb 0x191a370c6e105f5 0x2fae3028be98a3e 0x135a5f6c93d0a89)) (q (w 0x15425bec65516fa 0xc225f7c54f08ce 0x2fce0898bf1866e 0x191a5fac0bf02a9) (w 0x40c0aa4bf79386 0x2fee076849697f3 0x214a3cdc79b0901 0xaf41b04bfd97ca))))) (q (q (q (q (w 0x300632f885297ff 0x1572601c2dd0c55 0x60413a455d8306 0x6de0be81b684eb) (w 0x1842307c56f0c1d 0x60413946118ade 0x7ce0bf81f284e7 0x9c20fac17f03e9)) (q (w 0x60413742718302 0x25fe2b7897e84df 0x7da309c56f0c25 0x15b42dc41f782fe) (w 0x164e2b585928b73 0x262a2dbc56d0b6d 0xd4c487498b8302 0x2c260418b08980b))) (q (q (w 0x2b82018c56f0061 0x11b45ac4ae18ade 0x24d632f893496b3 0xf222fdc5670bf5) (w 0x5dc0f743c986e6 0x163e2b1858e83df 0x17e22fec5670bf9 0x5e412f45f98ace)) (q (w 0x9760bc825c84bf 0x10da21ac3750869 0x5dc0f6443786ea 0x6be0ba81ae83db) (w 0xe420d6c1750359 0xdc41c7439186e2 0x15660bd8558871f 0x156a2abc17b0aad)))) (q (q (q (w 0x198454c455b82f6 0x2e362998b8c9533 0x260a4b6c66512d9 0x2b5c45f49838cbe) (w 0x2a960bf8aa4980f 0x2daa066c1810199 0x5e44bb4b6b8cca 0x6d60c681b492ef)) (q (w 0x267a0f0c17703c1 0x14cc5cf499f8cd2 0x2e2e1ba8b8a973f 0x26925dfc665177d) (w 0x197449149a58a66 0x25ce33189729813 0x233ac6750001 0x19bc00046778cee))) (q (q (w 0x633880008cdf 0x61a338c6a9030d 0x1ab40c346a98d56 0x1ab635781868d57) (w 0x81a0c3c6b1030d 0x1bfc1bc42078d7a 0xde638183788d5f 0x1a6a32ac79d0ca9)) (q (w 0x1d74103469b8ef6 0x1a76399869c840f 0x1a7a347c6fb0d1d 0x1bec351469f8df6) (w 0x1ac63c187368d47 0x1ad235ec7830e11 0x1e0c35c46b58f06 0x19be3c2866e8d73)))))) (q (q (q (q (q (w 0x1aba354c7850d51 0x1dcc34346af8f0a 0x1aae3b986aa8d0f 0x237dc7730e01) (w 0x1d4c35640018ea6 0xde63a983788d5b 0x1a9a34bc72b0d2d 0x1cac38946a78e56)) (q (w 0x19d639586748dff 0x1b3a380c72b0e09 0x1bb437546cf8dda 0x19de37686768dd7) (w 0x3a0bec17d001d 0x60c007418d831a 0x5fe0bf800e8307 0x3a0c0c181001d))) (q (q (w 0x208c007418b8316 0x1c0e414800e8ddb 0x3a382c831001d 0x20d400747098fca) (w 0x1cae416800e8e27 0x66a007c7a3001d 0x2c0cd4007800e 0x36006819a8017)) (q (w 0x155a0cdc3770ab1 0xddc2ad455786ee 0x66e2b0819a8ab3 0x15622abc5610aad) (w 0x15bc5ac45598ac2 0x1cce1f585b88ab7 0x245a39bc65d12f9 0x196c5cf47538cbe)))) (q (q (q (w 0x1c9629b87248ebb 0x1276251849d0e01 0x17723b9c3e30a95 0xe1c5a4855d175e) (w 0x4245de477b9096 0x1e16151898a8f07 0x18f23cec55d0bb9 0x31c2ef47a3958e)) (q (w 0x208e58481588fcb 0x1f942248b5d0916 0x1dec3ce83810aba 0x2c00381808f3b) (w 0x17743f284489053 0x20b649b8a808fcb 0x2db45848a3f1651 0xc5c1ae48319096))) (q (q (w 0x245e20a854e906b 0x269c3c187e70a4a 0x2d743bd497d9732 0xe8e1d1881a947f) (w 0x212c5f18523122d 0x2a063bd83810aba 0x3ca594ca871269 0x55c0aa8b59804e)) (q (w 0xf1c2d48598973f 0xe2c3808b8b030e 0x6f415b81ab0aea 0x2ecc1508485084e) (w 0x9a441d80df0906 0x20f457a871d0db6 0x25f45cc89690caa 0x12f442188250f8a))))) (q (q (q (q (w 0x17941268a3f0936 0x157440288411092 0x21143bd83d3109a 0x2a042ff8855109e) (w 0x3ac5c9497d8f3a 0x18fa540c2ad0556 0x2ebe2768525176e 0x6545dbc05b03e9)) (q (w 0x156c3098309060e 0x2cbc1584bbd9386 0x140608b3e965f 0x240628b0a9817) (w 0x303e49b86ee981b 0x101a5dec84b1779 0x25642e44c118712 0x176c1c08bbc9827))) (q (q (w 0x1e7420a897d0a9e 0x122c4184bbd8ef6 0x24dc41284450912 0x270c42a8baf0f0e) (w 0x2ef441e854f1096 0x25f42f3877b082a 0x20ea418ca3f0f3a 0x1c7424180df1816)) (q (w 0x209422487c512d2 0x126c41884bd1086 0x25f421285db147e 0x20c63ce877b0702) (w 0x30042ff865910a9 0x153a3cec79d1062 0x144c48b43e187c2 0x101a3bdc79d0ef6)))) (q (q (q (w 0x11845b7479d9612 0x177c23185e49063 0x28fe081815692fb 0x27145b14b6f80e2) (w 0x2e245758798975f 0x8642dc4bbd909e 0x2fa460bc64b182b 0x107448785c897d3)) (q (w 0xca433c4c198812 0x55c02781469837 0xd141b64c1d8222 0x30864ac85c4983f) (w 0x1122611cc0f06c1 0xa440694c258182 0x5540a3814b016e 0x309e2928b768523))) (q (q (w 0xcd4614c05703e9 0x30ae0ab8309061e 0x249e1b089270c45 0x2c0068007149d) (w 0x30be21285e0985b 0xc2418385b5176d 0x24ea619c64d1863 0x140974c35858a)) (q (w 0x30e6291854e986f 0x1e2261dc1e31035 0xab23c4c84f0b46 0x193261ec26b01ca) (w 0x168c6094c3f8672 0x310608a87e69827 0x2a461348a910e81 0x168c2e9899b0c75))))))))) (q (q (q (q (q (q (q (q (w 0x10b442785e90aaa 0x2d34421499b909a 0x118423384ed1336 0x1444422851f10aa) (w 0x1dec428884b070e 0x310e188836c9337 0x266c4294c45845a 0x1c8e39184d69337)) (q (w 0x9ca623c7950c7d 0x312618583070242 0xe1c23684670da1 0x2f024cdc99b1096) (w 0x1c8c31f4c4b845a 0x311a626c3230212 0x1be41b14c478646 0x266c2a643638f1e))) (q (q (w 0x313e15983688f1f 0x25aa628c0df0905 0x20ec2eb8483049a 0x30d454e871d0566) (w 0x17a45cc896916f2 0x25ac5d7885492d7 0x2de24b5c84b0936 0x30625d7c83f05a2)) (q (w 0x191c2d089370eaa 0x153c4b58baf10aa 0x1f14234849b1336 0xe1c25b8843085a) (w 0x214c3bd88511096 0x1f40ac496b8f1e 0xdbc1168090975f 0x293a60cc2b301f2)))) (q (q (q (w 0x30d624a8bb9017a 0x139c05e805d149d 0x314e24a8bb909ca 0x3ac41d82571769) (w 0x4a40ac8a4f107a 0x1742a783f90246 0x210c3e284e509ce 0x21143c784b708be)) (q (w 0x266c425838712d6 0xfe63bd885110a6 0x13924b5c0eb02b1 0x12dc22f882513f2) (w 0x212c1c383f90a9a 0x13f462643f99336 0x16b42d5881a9337 0xdbc11685ca93f3))) (q (q (w 0x92a626c2b30c2e 0x31561b7836b0422 0x1d543ba8c4d0c45 0x552626c7750c3a) (w 0x31660818c5781aa 0x1e3a62dc31106d5 0x212c1c383f90982 0x1e3e60b864687f3)) (q (w 0xc643c84c5d8c12 0xd843ad85ca98bf 0xcac4d18b648eb7 0x2d9616d824a9347) (w 0x183a605c0c71815 0xac24c4c618526 0x191c630864c98c7 0x3196212849098c3))))) (q (q (q (q (w 0x267a616c84b1859 0x26e421b499f82ce 0x13b45ce864c886f 0x2e7626685d29373) (w 0x319e294852b070d 0x2c3a634c3810991 0x31ae6308b0f88ce 0x18ea17bc2f709b5)) (q (w 0x3042264c6d8b46 0x17ea637c4970922 0x1772638c6230502 0x1872639c6050876) (w 0x181c2ef4c7198e2 0x31de167818698eb 0x31e6323846318c1 0x293a63dc11509cd))) (q (q (w 0x55402c807d0182 0x31f60ab84e709d2 0xd0c63fc2471859 0x320e0b087c49903) (w 0x143e37d87290a1d 0x1bee24184250bb9 0x17542e980b50869 0x13b42208c7a8e53)) (q (w 0x132263dc5070fce 0xf7c1014c858762 0x80e2c085c50b96 0x1662643c389092d) (w 0x314a644c3df07ae 0x19e43a34c538882 0x31b62f48c6c8e8f 0x7d2645cc830fcd)))) (q (q (q (w 0x150a646c30f067a 0xc5c4cf4bd197a2 0x323e1438272933f 0x31a2648c30f0616) (w 0x1bbc1b04c6986f6 0x13a4062844a9927 0x325e06182ac992b 0x2eda606c0c71819)) (q (w 0x213a64cc3090412 0x9041ad4c9b8b46 0x17dc2fa89f9059e 0x171264ec6410c7e) (w 0xebc6374c9f8b56 0x9a41554ca186fa 0x24ec569835c9947 0x329633c877095a7))) (q (q (w 0x1f1403c816b0f49 0x210c0aa8157100e 0x32a616e8368994f 0x55a63ec11518f9) (w 0xf0c5724cab80e2 0x2b9627384e9084a 0xac4157828504e9 0xacc24d862a995b)) (q (w 0x12fc25c8386995f 0x119c1f489148973 0x32c6308862a922b 0xd7264acc9509c9) (w 0x1d142c74cb38632 0x32d608c84e68e8b 0x18a265bc31906bd 0x192a65cc60b05b2)))))) (q (q (q (q (q (w 0x171265dc60b0676 0xee40194cbd8afe 0x1ae40f6403386fa 0x1d9c2e941ed8ce2) (w 0x255464a46b98f2e 0x32fe2bf857a92ab 0xfe2660c2930c21 0x30b2661c37d0702)) (q (w 0x19da1a5c34b069a 0x20f417b81eb0866 0x13c427789b90e0e 0x167c40288411092) (w 0x153217bc5990b42 0x111c2f249b99386 0x331e2d08648998b 0x1f9c1a38167107d))) (q (q (w 0x30b6145834b185a 0x33261f783e509c9 0x12e2665c51b0cfd 0xe1a664c4411992) (w 0x9a418443e987d2 0x12e46648cca999b 0xa8c5d9883a9993 0x331a665c24d01aa)) (q (w 0x1d542a285c5185a 0xcd41b44c2d8e5a 0x333e1348bca998f 0x33463bd84c30aa1) (w 0x55a669c6b10ce1 0x335e0818cd58102 0x135a66cc1d30b25 0x1c74393848318b2)))) (q (q (q (w 0x5846208ca699b7 0x33762f386289883 0x24c4040880702b1 0x24c60b58ca70f4a) (w 0x1f9c3d2811519a9 0x329e3e2816102d6 0x1343b24cdf96f6 0x18ec2cd85ef0ecb)) (q (w 0x211424d8cde99c3 0x24c6238893099c7 0x211c672c7c516f6 0x25a2674c49b19cf) (w 0x33ae2168cdb99b6 0x126c4288ce91086 0x33b61e58c9499d3 0x338e4238ce919c5))) (q (q (w 0x15da674c9310f89 0x206a677c3890aaa 0x17bc2f881bb8376 0x2e3c2e283d503fa) (w 0x15e42cd863b0b8e 0x1e242aa85a3177a 0x2c9c57a884f109a 0x1e5c5cc87550f0e)) (q (w 0x20144208849126e 0x18aa2f8c57f10a2 0x17c442a460d8c1a 0x1e1c64d863a8be3) (w 0x189c2f38855126e 0x182436845f18be2 0x6ac41d4c9b86fa 0xf1c16e86770357))))) (q (q (q (q (w 0x16f41b08599107e 0x12d449885450b86 0x1c1c357872119ca 0x174c159842b0866) (w 0x160c1e985e70c5e 0x15f41c386d10afe 0x31bc1c483930aee 0x213c42685551936)) (q (w 0x1cb4593876715ea 0x24dc3cb8b990dde 0x201442088491096 0x11c442884cb0c2a) (w 0x10ce4238ce30be2 0x1fe03f807b149d 0x174c2ec827d0bf9 0x21445d68cea8be3))) (q (q (w 0x10ce42384331086 0x337a498c4a118a1 0x31741c34c51975a 0x337e1c08cec98bb) (w 0x31062a28c410f89 0x21245de85a319c1 0x2bd449b87871082 0x201a670c84f1732)) (q (w 0x110c03f8407079e 0x15dc1c48491092e 0x201e3cb8b271086 0x174c2128ae90921) (w 0x189c2cc85e70786 0x2154403857f0b7a 0x103c20987a519c2 0x2bd462084090816)))) (q (q (q (w 0x1e5c5cc872d0ece 0x210c4278555126e 0x201e42888451096 0x201a574c3d51979) (w 0x10cc422884d18a2 0x1722219cce3108e 0x741c848078e62 0x31ba620c4830902)) (q (w 0x150a628c37d0726 0x2e8467249339266 0x171c0fd859a997b 0x1c040de81870b4e) (w 0x17ac2f686230af2 0x2f942c0840f0816 0x155440288411092 0x2c9c49b87750eaa))) (q (q (w 0x21345cc8af50f2e 0x338e357870a83f7 0xdbc1b582451901 0x20fc20982b30f4a) (w 0x14b2640c5410c46 0x90433c4ce586fa 0x68c2bc4cf1847a 0x32f442341a38b0e)) (q (w 0x21122c3c43310a6 0x33ac5bd8cbd994e 0x161c53088511086 0x25da219c8470866) (w 0xb741b5458784f2 0x1c043b785f894c3 0x1144653844899d7 0x17742ef8ceb018e))))))) (q (q (q (q (q (q (w 0x1e1c31d85e70506 0x33a42ae8789126e 0x150c2a0840b081e 0x215442785a3127a) (w 0x173442388411092 0xf8c59b4ca78866 0x137460b867e99d3 0x1e6a60bc5ff0796)) (q (w 0x211460b84070712 0x1094063807f19b6 0x1e942ae85dd0bbe 0x24f42a084090826) (w 0x329c2ff8ce71086 0x1e6e219884710a6 0x19e249ec5e70fc9 0x171c31182010382))) (q (q (w 0x1dd4205840f0e0e 0x2efc2fb85f50eaa 0x168c5f289370f12 0x21544268581109e) (w 0x211c40288411092 0x1dd46404bbf8f36 0x2dec49b8ba50e5a 0x1bea5d2c84d0b02)) (q (w 0x2f944b485e70e3a 0x1e6c5d28bbe8df7 0x116c675479b908e 0x18042ee4ba58506) (w 0x2e9431d4bbf8876 0x8043564ba58c82 0x17142e4876d0b0a 0x116c141840b0bf2)))) (q (q (q (w 0x1e1c5c7863b174a 0x168c49b87890eaa 0x212442a884d109e 0x173442388051082) (w 0x2112640c79b0866 0x101c1e18c1709aa 0x1c9c20987a500fe 0x17fc49b8969185a)) (q (w 0x17742ef80c7084a 0x1b442ae83b30772 0x18ac31381d70afe 0x212c4298c810bfe) (w 0x1e6c24d8433108e 0x15e400f838e80ff 0x1e6c5d0807e8867 0xa8c2f1407f908e))) (q (q (w 0x2e862ae87e48f37 0x9ba60bc05d02ad 0x1c043b74c2d850e 0x166c5c787649903) (w 0x1e645de8af514be 0x210442485551732 0x13fc426884f0b46 0x211c03f84f30a06)) (q (w 0x211463d885510a2 0x211c03f885509e6 0x31ee2238cb48ecb 0x1f9c5b58c7d0f49) (w 0x24dc39684ed0a0e 0x215403f84f3108a 0x1d944218bad108e 0x117c2264765908e))))) (q (q (q (q (w 0x15e400f85768f4b 0x13342cc82f70b7a 0x18cc2aa81fb0be2 0x2bd44b48727109a) (w 0x1e5c5938b99153a 0x212420787010ede 0x211c27884ef1082 0x1cb42a3884f00fe)) (q (w 0x21444238765126e 0x12b41014c7d908a 0x3bc0d542038a76 0x1094266849505ee) (w 0xea431385e70ba6 0x15dc2be88530afe 0x1d9403f88470e86 0x25a439385550936))) (q (q (w 0x2c9c5cc8a9d15ea 0x17c20d5c84d0f2e 0x7c2bc858118ca 0x1c0435e876f071e) (w 0x6ac1c4839f141e 0x1d9431988411092 0x211c03f84ef09e2 0x2a742aa849b1086)) (q (w 0x21343cb8b271732 0x21144288c7d109e 0x136c66b890e8357 0x25a4377872706be) (w 0x187217bc83f126e 0x1c743b4439f8eea 0x6ac5d68c7c899b 0x48c58441ab908e)))) (q (q (q (w 0x19dc0f5883c8ed3 0x1ca441f84310672 0xc442f3801f06be 0x193432385770af2) (w 0x16642d085c10b7a 0x283c1e187110b3e 0x109422a84e50e0e 0x13b440288411092)) (q (w 0x2eb62aa8c890996 0x174c22e8c810be1 0x32240fd840f175a 0x2bd454e8b270a8e) (w 0x2e643cb86ef0e5a 0x21244278555126e 0x18cc03f88471082 0x214442681ab0eca))) (q (q (w 0x2eb65218c3483f7 0x214a219c4330aed 0xe241c987430da2 0x138c2e984070bce) (w 0x1d0e4258bad084a 0x192c32383eb1829 0x10942e985e7182b 0x1da45dd8bad0e86)) (q (w 0x2e6457a8a9d15ca 0x7ec24d884f0aaa 0x211c42881ab109a 0x6ae3b2807f09da) (w 0x7ee2f385ff17f9 0x15643aa89190865 0x1604256849f0406 0x187c16486788407)))))) (q (q (q (q (q (w 0xd242f381b9107e 0x169c32686470696 0x24943aa85c50b42 0x16041018797126e) (w 0x173431984ed100a 0x13d43f387650356 0x1ac442687070a76 0x21042568a0f0d7a)) (q (w 0x211c27884ef1092 0x133c17d420380fe 0x9345cc82f7134e 0xc441a4883d084a) (w 0x192c5ba85dd0bbe 0x1f9c3b281ab09da 0x1574423807f09ea 0x7ec101885285ef))) (q (q (w 0x80e0d587650bfe 0xbda1a5c3810b71 0xd82101c8450406 0x1bbc2a386230b86) (w 0x1e5c49b899d124a 0x3b424c42f792d2 0x13240618393149e 0x139c2ae8c730bca)) (q (w 0x314c2208cc91486 0x6ac03f84ed1096 0x172a219c2030eca 0x13262098b6b0e62) (w 0x40c18086e11079 0x86412685b9138e 0x191c32585df0622 0x10cc5dd855d03f6)))) (q (q (q (w 0x211c3b281ab0406 0x32f20d5c07f09da 0x1fc0d5885509e6 0x10b42414203908e) (w 0x133e21684808867 0x31fa3a1c5810b95 0xdac1b6864b051e 0x1f9c5d38349138a)) (q (w 0x6ac1018b951906 0x1fe423807f09da 0x27a20d5c5e917c9 0x111424842038bd2) (w 0x3940aa47658726 0x1f9e2898cec8ed3 0x1bf241ec0df053d 0x741c585ef01b2))) (q (q (w 0x10b426785d30906 0x126c25e88430f8a 0x2b9640288411092 0x7f42f7839d0375) (w 0x15dc2bc85c70506 0x15fc3c4863b0b8a 0x2b942a58b4709da 0x297c1e383c50b36)) (q (w 0x2c9c3b38af51406 0x2e643cc8bbd0e3a 0x21442aa89690f2e 0x275c40288411092) (w 0x2134425807f1986 0x334442a884f0b46 0x212c03f8cc313ae 0x2e745de41bb908a))))) (q (q (q (q (w 0x21142aa85e918da 0x2e6450187970ece 0x213c42681bb10a6 0x24f45f245ef90aa) (w 0x1574661849b0976 0x21443bd81bb10a6 0x275c2a8807f0bde 0x6ee425807f1986)) (q (w 0x246c25e85131929 0x17bc0d588528bdf 0x1fc661884b0936 0x15545de83c30376) (w 0x2154427884d10a2 0x2d1c5748ce08357 0x31b41fc88530736 0x6ac2a584ed0a26))) (q (q (w 0x1e645de8a0314be 0x275c42885551732 0x2134425807f1986 0x132c42a884f0b46) (w 0x35441141ab8376 0x2f8c42184470df6 0x126c26184bb10a6 0x6ec2ae8cc31096)) (q (w 0x6ae03f81ab0ef6 0x6ee22083930921 0x330c4eb81ab0aa1 0x153a0d5c84b00fe) (w 0x17be26183f99386 0x6ac4258cc313ae 0xfe40d546fb80fe 0x1fc4258cc313ae)))) (q (q (q (w 0x201612682aa8f13 0x10b416285d91076 0x1e2425d88430f8a 0x15e4311819d0566) (w 0x1d9c49285550b02 0x1e5c427884d164e 0x214403f86fb10a6 0x275c2a8849b108a)) (q (w 0x1bee03f884b1986 0x12ec2ae81fb0fc9 0x1dec0d58cc30936 0x2c7a3c4c07f0df6) (w 0x1f942ef82b31996 0x6ac66185ff0c56 0x1e2403f86fb0ef6 0xf0c3ce48238aba))) (q (q (w 0x1d94248842509aa 0x2ea40fd43938726 0x1c9c1c988430fca 0x1574411885312d2) (w 0x275c3c4854b09da 0x6ac422884b1986 0x7ee03f86fb0ef6 0x7ec1c9c5150a9d)) (q (w 0x6ac4258cc313ae 0x17bc2a8407f80fe 0x7ee30386488357 0x1c9226ac65900fd) (w 0x199403f45ef81be 0x135626a88548df7 0x130c48d89c3122d 0x1bec423884b0e4b)))))))) (q (q (q (q (q (q (q (w 0x1fe03f8c0109aa 0x211c03f884b1381 0x246a03fc4d50df6 0xa3c1b544d5882a) (w 0x1d9610a86488df7 0x18ac1b5846d1981 0x1e7611683688f13 0x18a4411c4690c21)) (q (w 0x104c4038b6a922f 0xabc0728274900f 0x2040ac493d8556 0x17dc2fa89f895cb) (w 0x2dd608484d695d3 0x1f1a5cac397092d 0x27ca5cec86d0962 0x5a43e34ba7821e))) (q (q (w 0x21b425287c69753 0x126420084ea975b 0xb444364bbb8886 0x2f960b087c6977b) (w 0x19025fec15f0f8d 0x16344fc4c018646 0x4445d34c358b16 0x314e0588976974f)) (q (w 0x8be11782330ce1 0x31962928521070d 0xd724cfc4f5133d 0x13aa63ec313058e) (w 0x2c4f94c7f8252 0x1932641c865001a 0xb3c33c4ca78a3e 0x320e0038c82996b)))) (q (q (q (w 0xbf207fc0cf01fd 0x117c2ee4cbd8206 0x117c2244cc188d2 0x2cae2338b2a9987) (w 0x332e27480c509c9 0x139a668c11302ad 0xe6266dc46708be 0x3092670c3b1005e)) (q (w 0x26ec2634c2588be 0x33b6132830699cf 0x33ce092812113e5 0x320a638cc8118e1) (w 0x10742a74c8190ca 0x33d61228c1e9907 0xdaa67bc26d0611 0x7441da4cf98682))) (q (q (w 0x32021dac09d0142 0x249a67dc3450682 0x532493c2390b02 0x177a05cc14b0172) (w 0xc1a67ec2650c06 0x3ca67fc30b0186 0x85c0364d018012 0x21ba681c1470292)) (q (w 0x4245344d058eba 0x342618882fc9a0f 0xc8c5348ac71621 0x343612b85d49a17) (w 0x192239fc73f0ba5 0x9c0c04d0f8622 0x119c2734d11817e 0x29b615e8a6c9a27))))) (q (q (q (q (w 0xec45718d13070d 0x27aa689c499092a 0x27ae1268653057a 0x125a68ac9ed06c1) (w 0x3b440f4d178f4a 0x2c04092896f1a33 0x21e40ac81570252 0x347605f81809a37)) (q (w 0x13ac274846107d1 0x1774144826e87d3 0x16a431e4d1f8bca 0xaf44f6835c9a43) (w 0x28ca4f6c653062e 0x11042f24a3381ce 0x177414485e49a47 0x7f454a4d258882))) (q (q (w 0x349413785e49a4f 0x8fc0c34d298882 0x345615e8d14847f 0x34ae07680e71351) (w 0x1f42696c2bd0fa1 0x31457f4d2f82da 0x21dc4f687f29a63 0x34ac51287d10222)) (q (w 0x29bc0ac815701aa 0xe5c537cd2f06a6 0x29be0768a6e9a5f 0x5640aa8d310931) (w 0x69c6968d2f14de 0x2c0c42288c312de 0x2bfc0428b4094df 0x25bc077815902aa)))) (q (q (q (w 0x31420284989683 0x2bfc69581551a5b 0x232a697c96f0106 0x21dc5608d3183ce) (w 0xacc14f86d7139a 0x34ce0d3815901aa 0x8b410f8d0906d9 0x232c0f38224843f)) (q (w 0x27344d38d33043e 0xacc14f86d70da6 0x56406a8845034e 0x342643b81570206) (w 0x34ce1128ab105f9 0xc444658d3583ce 0x34241b7836b045a 0x3b40818a2510ee))) (q (q (w 0x8c697815902ae 0x2d0442f81a714de 0x21164b788451606 0x8b41888d3511b1) (w 0x346c423836f06d6 0x55c08188450a66 0x87e10f8ac094df 0x269c46c81e7044a)) (q (w 0xa7c36b86d3139a 0x346c0818a6f0566 0x3b407389d102ae 0x14cc42381a712de) (w 0x79c46c4a6f908a 0x5546968afe9583 0x25bc5378b4182b2 0x29bc06a8b4094df)))))) (q (q (q (q (q (w 0x3b40ac4a6f92de 0x30c5ad82ac9683 0x5640aa8aff010a 0x21825adc96f01de) (w 0x14cc5818b5b14de 0x57c4f64a6f908a 0x4440d387f513db 0x3bc40f87d310c2)) (q (w 0x55c68d80d501da 0x211c4b78aff02b2 0x29bc01188450a66 0xac44304aff9606) (w 0x24bc114819d034e 0x58c18b835f0dde 0x30c3d887f5046e 0x1c40408b01021e))) (q (q (w 0x2bfc073815902aa 0x211c4b786531606 0x29bc01188450a66 0xc5c0b1835e908b) (w 0x264c22f849692df 0x5a44964a6f872e 0x2ab60938aac95ff 0x2a6e3b48a9b02ad)) (q (w 0x2ab4580c08512d5 0x21e254dc8451536 0x76c1878ac19582 0xd84377892f044e) (w 0x2fc3e982bd02d2 0x2a6c430865302aa 0x8dc04289d100e2 0x55c42380810f62)))) (q (q (q (w 0x2d6e0d388d69607 0x342654d8861108e 0x56406a89ed0fa5 0x2ab443c87f5010a) (w 0x21844228129022a 0x27b65818d091536 0xbea581c1e50ce9 0xccc1394ad595aa)) (q (w 0xbe2684c30b061e 0x34b61138ab19562 0xdaa36ac6d5044d 0xdb41258d2f839e) (w 0x237451788de9a6b 0x108c59e83f5192a 0xfd642387b11216 0x1b4451582c511b9))) (q (q (w 0x25f422f846311b6 0xfd420d8417070e 0x79c08188d509be 0x2afa1fac8d7108e) (w 0x236c555c2571556 0x15740d383f50bca 0x218420380cd11ae 0x48c09481031536)) (q (w 0x346c0f3866d0fea 0xbc06a88d9108e 0x55c55687d301da 0x27b44478159108a) (w 0x179457688da87eb 0x211c06688d70aba 0x40c46c8a9b10c2 0x138c1e181230252))))) (q (q (q (q (w 0x27b4447815707ea 0x19ec0aa43f5908a 0x20c042881f155a 0x26c21fac84507ea) (w 0x30ac0d382b3151e 0x1c14395870318aa 0x2c2404081890302 0x55401380710106)) (q (w 0x274c59180ef1016 0x9c42284eb0182 0x1c1233dc40302aa 0x202c0f3823b0daa) (w 0x60c529872b1a52 0x21400789b113a6 0x48c0a78b090102 0x19ec0818129024e))) (q (q (w 0x2a8233dc071108a 0x26c438481e7062e 0x202a36ac129022a 0x55407787c314da) (w 0x1cac381816f0daa 0x194c584800f13a6 0x20c03883f5108a 0x301456f80850102)) (q (w 0x8c42280810806 0x39c0aa467b8cf6 0x1f3c07387c28dab 0x274e33d81589017) (w 0x28740f38317131d 0x263e32981030252 0xffc4e689a7043d 0xa7c0f386d70da6)))) (q (q (q (w 0x263c0d38a1d0046 0x22ec45c81030252 0x210c33d884502ae 0x87e1fa81610a6a) (w 0x22e40f381a71a65 0xc441168a1d1176 0xdac1b781030252 0x21141598ac302ae)) (q (w 0xfd429a88430cf6 0x87c33687f0931f 0x19ec42287cf131e 0x87e1fa853501aa) (w 0x21724c7c12702ad 0x263c4cc80eb043e 0x19ec1fa8535108a 0x2aac382421f93a6))) (q (q (w 0x69c4d88d2903ce 0x1cac38181030252 0x293c4f9818302ae 0x3b407780d5131e) (w 0x27b628e814a87eb 0x21144e983f5043d 0x48c0ab421f8cf6 0x87e422867b043e)) (q (w 0x72c1fac2750559 0x19ee6568a590322 0x21160d481a11529 0x192c32483ef0a59) (w 0x274e11d87a88a5b 0x179250ec3c3080d 0x29744774a6d8aba 0xdc4671838e951f))))))) (q (q (q (q (q (q (w 0x2aae11c8d149537 0x255a55fca9d0bad 0x1b1c11249578476 0x2b7e12b829a9587) (w 0x892576c23917fd 0x158454a495192a2 0x279c14d4b3d86ee 0xa46564bff8dde)) (q (w 0x2ac41154c2b8cf6 0x321e24d8c869563 0x17720fbc05703ed 0x14742744ce38bfe) (w 0x3944cc4d1b822a 0x76c0304d3381d6 0x34060018d0080c3 0x13a2646cc8d0611))) (q (q (w 0x2c16582844b08c2 0x201269bcd3302b5 0x1a0c11282f9033a 0x3ac68e4d398d8e) (w 0x2ae269dc2af0556 0x64455cc18f0392 0xab415580eb14b2 0x93c18e82f89a7b)) (q (w 0x194c06f8d149a7f 0x275a6a1c1691a83 0x1f426a2c5510a42 0x1afa6a3c5371a86) (w 0x57c3f98cd11a62 0x37c15e8d4107fe 0x351c3d78081163a 0x87a1ffc2390a6e)))) (q (q (q (w 0xffc4468d3188f6 0x69c39e43ff8a6e 0x153a1ffc3ff1a83 0x1a7401c4d4799d2) (w 0x3945f382ac9a93 0x16d62da864c9a97 0x34ec6a58b191351 0xffe29b83ff10be)) (q (w 0x2c660f385550b35 0x87c392c7251381 0x3ac07289d89a9b 0x30c59783fe9a9f) (w 0x21429b89c902aa 0x350a597cd4f02b2 0x277411b8b1d1a82 0x101a6a0c023165e))) (q (q (w 0x246c1f183f1076a 0x15442a782e71a87 0x35043d78081083a 0xffc29b89df043e) (w 0xb9e10f847b165e 0x15341ffc4d50a9d 0x19c26a0c21f165f 0x3242e4866b0b5e)) (q (w 0x3f420680350196 0xe632980390202 0x246c26183cd0d09 0x20c00189df043e) (w 0x172c2368b14879b 0x35042a8840913ae 0x194c24d84a5119e 0x16be29b89df043e))))) (q (q (q (q (w 0x24b423dc47b1119 0xe434e86f70d0b 0x2064462821f0b5e 0x20c5ee80411142) (w 0x8ec0ae853705ce 0x1354236862a8073 0x1d8437c86848def 0x57429b821f0072)) (q (w 0x1a1637b89d68073 0x1a1410f83cd0aa1 0xf364ef821f1a82 0xf3446782d108f5) (w 0x14dc10f80390566 0x16bc080403985ce 0x1bcc37a869b14be 0x2f74329896f059a))) (q (q (w 0xc0ab8a250d7e 0xe401b823b02ba 0xf3629b82e70106 0x163434e877f0c45) (w 0xb7446784a51702 0x315429b86530566 0x56468083cd111a 0x21c0ae80390372)) (q (w 0x14dc173808317ba 0x10741da88128073 0x17402880390f5e 0x20c29b821f02ae) (w 0xec41cc403985ce 0x14dc01c87d0879b 0x11ee08881568073 0xb9c04180390fe6)))) (q (q (q (w 0x2a5201cc8250a6e 0x1752031c06300ca 0x1b1411540658aaa 0x16be0d389f685cf) (w 0x2182342c75d1119 0x44c0aa46bf96b6 0x1bce28385428d8b 0x195237bc1290615)) (q (w 0x206618c877f95fa 0x23ac00580070e09 0x16842768c3e9143 0x2c00389b092df) (w 0x10b44d249f790fa 0x27de00689f6934b 0x58c27e83631621 0x11b430743638656))) (q (q (w 0x26ba57ec64d0c92 0x224c003800b001a 0x177c4be897e962b 0x24ce499862092ff) (w 0x2d6e0908125135d 0x31226a8c28b060d 0x11842244d53867a 0x19241f785b89aab)) (q (w 0x83c2dc4d578c96 0x356e06182b09ab3 0x200a6a8c2851aa1 0x207a6aec4f309ea) (w 0x357e43c81250242 0x35863e481610fd5 0x358e40084b10f7d 0x359646784b10fa1)))))) (q (q (q (q (q (w 0x359e43c84f50fd5 0x66a11fc701047d 0x1b526b4c6790e76 0xfb40a64d6b821e) (w 0x1b526b6c5250a9e 0x3bc52946d58242 0xb8417180069adf 0x35ce09281549ae3)) (q (w 0x3bc03c807d14a5 0x4940428a529aeb 0x35e607781589aef 0x23426bdc0ef02a9) (w 0x35f66ae87f30a0e 0x35fe3de85e90f71 0x4940ab80570615 0x15345ae852e9b03))) (q (q (w 0x55c68883089b07 0x36162ff86489a23 0x219a38dc71b0865 0xfb40374d878aaa) (w 0x92a6c4c09b0146 0x36046884d8b832a 0x36360ae87a69a23 0x55a6c7c33306d5)) (q (w 0x6041874d91824a 0x5241f8806c9b27 0x126c2a84d95828a 0xccc6a8836a9b2f) (w 0x30be2f38c2e9b33 0x366e1bd837d0a5d 0x26ea531cd7d14c5 0xb8c1b74d9b9b36)))) (q (q (q (w 0x365e2048d969b3b 0x201e258816b100d 0xe1a5ffcbff06b5 0x2a0a6cfc41f0842) (w 0x3686314862b077a 0x11a41be8a830c5d 0xe8a308cda10c22 0x8040e0827f07b6)) (q (w 0x171c31e863b0b8a 0x10242a841c18cb2 0x368e2c085c68747 0xce41b44da58472) (w 0x36a63b385d89b4f 0x15da6d5c11f09cd 0x168c610473f8e7e 0x270c62e4c218cb2))) (q (q (w 0x89c02282fc9b5b 0x36be0f3892f1286 0x19426d8c1e70b35 0xaaa1a6cc67069a) (w 0xaf46114db385ba 0x1e626dac16d0cd2 0x1f224a4c5551292 0x1c4a6dbc885094a)) (q (w 0x18ba6dcc7c3094a 0x5f469d4dbb85ba 0x258e24f89629b7b 0x258c3ef84a111b9) (w 0x254e4a988b29b7f 0x1da26e0c2db06dd 0x9d26adc0e51ab6 0x370e14485db018e))))) (q (q (q (q (w 0x3716091812702f9 0x22fa6e3c4250bc9 0x1f6a6dfcdbf12a6 0x236a6e4c8d90942) (w 0x5f26e5c7dd0942 0x13342ec4dcd8016 0x294a266c42d0866 0x3bc4bc81250242)) (q (w 0x2c006872a9b9f 0xb8c17088e71ae2 0x12441d9862e9ba3 0x14e029806e8767) (w 0x374e12282471901 0x275a6eac5171329 0x15426ebc54f096e 0x367c1254dd98366))) (q (q (w 0x27b608a89ec9bb7 0x1cca01cc4710071 0x122c6124733842a 0x2a0e2b58a82984b) (w 0x254a699c0ef1a65 0x197465b495392c6 0x2c9632c8b2492c7 0x1ba2414c00d1051)) (q (w 0x196458846e98cae 0x10ce29b84329623 0x34da650c3b71941 0x5ec59e4cb792f2) (w 0x34de32f8da4967b 0x2f8a1d9c4bf0765 0xdd421b4be394ae 0x326e1c28c9a886f)))) (w 0x342a675c56719d5 0xd0b8cb2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(17,12885680192),(24,134704738697353),(25,76171514204266814009647305),(28,14630510679),(30,954875282531164297),(41,918845935957803149),(48,7453178238195995861035),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(63,770094),(92,990895282651816076),(102,869296994879168658),(127,381162111102365694651421744963710412275720),(149,990912328639144083),(168,84672462856331),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(198,99515601338502),(205,194621209362531),(209,13208413748962376736809),(213,1139547610225058000),(214,10847144907794660253702),(215,10847144912192706764806),(217,1026944424662982860),(218,869295345544609926),(219,12215181446),(221,1094495120471548105),(224,4237642504136466479389822913818292476390613026),(235,136905573990569),(240,2170465435547780508135207559380998),(246,2028384577127457100133599765872650),(247,10994736881380184383498),(249,12483657899),(250,11544125578),(251,12483649679),(253,1139544312226742453),(257,309521584070535900715876286496),(259,128452353101016640017219596),(271,1835103),(279,117269494144196338226946082),(287,16617053857906804222948496783427518481),(302,11289920813158069854226),(303,11289920815357093109778),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,1089973376486105234),(328,990908476791406732),(338,134705275699413),(371,4722789847075960176654),(373,136351858475181),(379,316949223642192429954210660384),(421,15906545836),(422,76473561164708135369547933),(433,2596457946619358434211483833573393),(444,14794739153262386675778),(455,1468220762355195910),(456,1468229558448218118),(457,139103322202320),(463,15200693644017212915800),(465,15101263953),(473,1121514518809747640),(474,936858133631975564),(484,1486237360156401674),(486,119311374540934),(496,123709823754443),(500,8412701700842472407194),(506,73146875104243433853862034),(508,1139536065151500488),(511,1121521666642116825),(529,123159598211216),(537,12618090910408166268950),(538,12470404365078758055954),(539,282280555275775397087943393298),(542,1026944424931451080),(571,309521584070567438007828676663),(573,10537255051),(574,11142315338119445266446),(590,122408203798455938494070850),(604,1121521666105204940),(612,316944085707459067779077111825),(614,284755831186615783449415794710),(615,103367400751576146292432966),(618,1121521666642092241),(646,2028478672963555933725056765018140),(647,2515266406971510306941989988876316),(662,76473561110659443088392348),(683,194620672491619),(684,194621209395299),(685,136355885326525),(686,227),(707,282280554205729115229634494482),(711,13282196222757367775272),(713,15638003880),(714,2454436512343604176851522820448278),(727,38689426680315922522431502),(729,2515288693821595292415957181939756),(730,1139531665762648237),(731,16913375436),(732,15906472108),(759,2332704912893443004169322554933273),(760,921139219441970303187357958226),(764,13724918087124272185396),(765,13724936101522781667380),(766,13724936103172250435636),(774,1121515068766748853),(775,1117027414004367540),(776,76171514204266811861926055),(777,1135043461982617780),(810,28992077918),(821,14351864145614343323654),(822,14698127502),(823,14499438098204019736582),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,8929061901821495361670),(830,1204366),(831,1139547611231781084),(832,2842939),(833,3547451),(834,65893541281724880130670624),(835,3252489),(838,3514641),(839,3547409),(841,3252501),(843,3318037),(845,3449113),(846,3514649),(847,3547417),(849,3547421),(851,3318049),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187043),(857,120960977158283),(858,3186983),(859,10884029409635961733186),(860,4722888963654916227154),(862,3187015),(863,1008906378531954727),(866,12550643862),(867,3547439),(868,3186995),(871,3350835),(872,1121530462936432840),(874,14429937811),(877,3547447),(879,8043744272225300602907),(880,4722789854223926706202),(884,14020088512500852293692),(885,3350845),(886,80273610948709),(888,3121473),(889,871548477895258300936769241117),(891,120409141239978),(892,3547457),(893,134703127953589),(894,2028448957264014187361744988487686),(895,3318099),(896,14942313105852063088706),(897,80273610948710),(898,1089951383434608754),(899,15052993570294320398402),(900,702641815480746012),(903,3187019),(904,3187027),(905,1116972981198831736),(907,3383639),(908,2842967),(909,21269980649851854681295169527417667606),(910,3514711),(913,14056842373115293614106),(914,139104932888801),(915,3514715),(916,916177787583101432530488442964),(917,80273610948714),(920,3023201),(921,15906513073),(923,11806479192865622130736),(926,119861129560159),(927,35063091988392191936053318),(928,1094477526070542490),(929,13577380165529899761712),(930,14905509701243808317480),(931,13318999609771288756258),(932,100617260679225),(933,113643749955257344492765209),(934,930969599781064652067789275161),(936,3023121),(937,13577668408551643340880),(941,38689463510759173253365792),(942,563003285842886688),(943,1099011914909311159),(945,35063091961344202671177750),(946,1139544858761240749),(947,3449203),(948,12282183827),(953,1013428677374484683),(956,8302016732250563002506),(957,133605763907630),(959,4722789854223926706218),(960,1794187),(961,11585118278274758623261),(962,837771247530205330),(964,76171514204262965718819000),(965,4722789854223926640666),(967,139104597278924),(968,4722789856972772868128),(969,3383667),(970,25569525854),(971,28186771550),(972,28455207006),(973,73753441132041179422449815),(974,106115490054193),(977,11622025295916583190588),(978,1089990971155439762),(993,80273610948632),(1010,9003105606939157643476),(1011,8929237562002467619021),(1026,101167352037427),(1027,316949224048034313672096686097),(1029,680119419028553752),(1031,1094477526070509718),(1033,123708615737489),(1035,106115490046121),(1036,38690238337060664039063594),(1037,2028448957264014187371642338213922),(1039,1008886590141939808),(1041,1135041812513890484),(1042,119861129502766),(1044,1026919683100868776),(1046,4722911475055714828344),(1048,133605831188693),(1050,96718788228419618752167965),(1052,1135006073687965820),(1054,11437373169657520111641),(1058,17115838850114959986196219847254360074),(1104,8929034874177625145458),(1156,1094495120471548102),(1157,123154966773809),(1158,13429788191944845393964),(1159,12886081585),(1160,196819561537603),(1161,196819561537571),(1162,125359158403281),(1163,76171514204269013099806900),(1164,3383655),(1165,1121521666642092236),(1166,2941231),(1167,136354475090016),(1168,136354475065433),(1169,38690238337060663300718621),(1170,3449209),(1171,316949223863526324595973283872),(1172,3088753),(1173,1697927435242831920),(1174,11806344084876599492625),(1175,3383599),(1176,103366736668787293322403865),(1177,2596448045819348736855267885908000),(1178,1693419988130259032),(1179,27717009502),(1180,316949223900419807795522879510),(1181,4722911482202540408888),(1182,8929061902373466046630),(1183,4722803383716452892704),(1184,1697914241036337190),(1185,3383611),(1186,79171683098705),(1187,3481959),(1188,38689869460746878073749542),(1189,824256599552082054),(1190,4722911475605470642232),(1191,4722911482203144437848),(1192,1445681871819456550),(1193,123159664599129),(1194,599231896087867832412541731028),(1195,299612622962906827622665543697),(1196,24764219486),(1197,576517933216956464),(1198,125358554357905),(1199,2515288693821595256373964144181282),(1200,11142297321521979711530),(1201,11806479192865622065184),(1202,1094478076094898346),(1203,11806492703664302841888),(1204,28723642462),(1205,12282085511),(1206,12986944728738331566097),(1207,1139516821147066461),(1208,11142315338119512449038),(1209,1020099165956288421698866642976),(1210,1094477525801844870),(1211,282280554095039643588122443794),(1212,118209782169742),(1213,11437526296992653131814),(1214,133605831123122),(1215,9298276039463032791218),(1216,14020088512500382261301),(1217,1657391190573965353),(1218,118211527385238),(1219,37783396456964790304571440),(1220,12953518253),(1221,837771247731761298),(1222,139104596893867),(1223,14698004619),(1224,111225898257474144967196711),(1225,118211594076295),(1226,1026944424864342170),(1227,1139547611231568050),(1228,963850593868234838),(1229,316950433268988321034756644893),(1230,3514721),(1231,240188780735828491036470411293),(1232,3449143),(1233,2596457946619506125262611623968797),(1234,2596433184796295188168745448374298),(1235,3416379),(1236,981864992377716826),(1237,1135026967227105375),(1238,1134987379708313724),(1239,864771402066083904),(1240,837749804301860922),(1241,837755852756664378),(1242,9298010295745849467036),(1243,9298028310144627409052),(1244,1139536065151566024),(1245,15101296841),(1246,1026944424931451089),(1247,1139536065151606993),(1248,139103523578072),(1249,1139536065151606984),(1250,139102986444973),(1251,139102919434394),(1252,981864992713261146),(1253,1139536065151590554),(1254,3481903),(1255,1445681871819423758),(1256,1008886590477484128),(1257,837748699420827695),(1258,1396217593001721878),(1259,125359426797777),(1260,8043744266731232739423),(1261,1013426478418231360),(1262,981902378725531702),(1263,125908712865887),(1264,125903880405126),(1265,7822338331537795268742),(1266,1761415),(1267,3383607),(1268,36574286084320138514333728),(1269,443211248450728961655387136022),(1270,1139531114865729676),(1271,16980418780),(1272,3449175),(1273,819735405792378934),(1274,616567892599378002565496471720),(1275,8412553066109837049914),(1276,2535571101611267883558907536539682),(1277,1544761063621574670),(1278,9150548936445525671993),(1279,1139536064883155144),(1280,9150593984536427307062),(1281,3416445),(1282,9150593972441799458873),(1283,1261707),(1284,1532043),(1285,842273195675402294),(1286,963869287847886934),(1287,14315123807345938333762),(1288,16980418748),(1289,1139547611231617208),(1290,869297544769192109),(1291,133606032556210),(1292,16309330098),(1293,120409073827982),(1294,114362498007115),(1295,986407080079573139),(1296,105562915332160),(1297,10335953035),(1298,102814740168794),(1299,139104060407869),(1300,1116994424628740273),(1301,34758794281953105021190166),(1302,18136064257745605194104854),(1303,1139547611231699122),(1304,316932297315451575566598406158),(1305,14698602643),(1306,14698340499),(1307,3416411),(1308,1896072624640409638),(1309,16644571265),(1310,16644833409),(1311,1163291),(1312,16912490520),(1313,120960977617035),(1314,1089990963436904531),(1315,1134992872366907451),(1316,837755299443515453),(1317,1134992872366907438),(1318,1612355193964904486),(1319,80273610948654),(1320,9150449786876590481433),(1321,824241204979908742),(1322,1008869545362612320),(1323,16309330130),(1324,11275657350),(1325,869297544702107818),(1326,16711983288),(1327,3481969),(1328,136902151209143),(1329,1135030266030686301),(1330,3383659),(1331,1860019635412615194),(1332,94905289007684416478355482),(1333,96718788228417968880746513),(1334,16309174450),(1335,118211795402887),(1336,120409074057386),(1337,316950433268979299540374323232),(1338,981884780365078567),(1339,309517654766519300482801418300),(1340,38690238400132501513666608),(1341,963817603619823671),(1342,1116998823077920948),(1343,9298010295746184970396),(1344,101167352135857),(1345,15638003879),(1346,102816753819802),(1347,3121529),(1348,316950433453554850310979813432),(1349,963823652343128097),(1350,1364621477110235174),(1351,15369437304),(1352,1094477526070411402),(1353,16616688732438838669006218255830958086),(1354,2028404384168011861222355525255174),(1355,102264178425872),(1356,13872496542762679066649),(1357,30226318708690562383929350),(1358,3416435),(1359,35063091961344752762634262),(1360,316932297315451575566866841614),(1361,828762946816860199),(1362,106115221512330),(1363,3121521),(1364,13651153631026661179442),(1365,316932297130979626281670483990),(1366,1008926723457204320),(1367,2973999),(1368,18136064235225958058344462),(1369,963836846482661433),(1370,136343804387383),(1371,309513724207903388917081309210),(1372,623980117333645621125616820380),(1373,1116994970223206443),(1374,120960977617083),(1375,1878064824006098994),(1376,1008908577555210283),(1377,1950085030084952102),(1378,13208332681418425950255),(1379,3121467),(1380,1228935),(1381,13577380156183648002065),(1382,13872528070709252653112),(1383,13614273622887838908448),(1384,139102985822317),(1385,53174251825758666165099982740552876064),(1386,18136064262251954405949466),(1387,963836846482595895),(1388,11476877451),(1389,105560834596928),(1390,986406529451647123),(1391,11437499272096421175334),(1392,1117027414004408500),(1393,120410617782426),(1394,1228945),(1395,139100838338653),(1396,2535600817311067929355453626384418),(1397,3481963),(1398,96718788228417419124932633),(1399,139104060407989),(1400,76473708765686722736128212),(1401,11585073225236054728730),(1402,3416427),(1403,1103514963975757970),(1404,7121204400513036157064),(1405,13355960682153647882282),(1406,9335169527061367193780),(1407,11806344084876599435281),(1408,1499271),(1409,1002751381274109157571668623366),(1410,599229175598864247485581377675),(1411,125359426855128),(1412,9799065646),(1413,102816283836554),(1414,1139544860908855483),(1415,139104060383445),(1416,1711436585058926652),(1417,1049444828398887056),(1418,864790096045736000),(1419,7084387452663326171179),(1420,109412029912708484048576559),(1421,8412728725739308417174),(1422,119861129502744),(1423,123709488177302),(1424,1026942225236984008),(1425,1094495120404332698),(1426,1657393389530382384),(1427,3449191),(1428,1715937986267111512),(1429,8412728729038447386824),(1430,7084252354570109820987),(1431,136904500322524),(1432,968379483135492160),(1433,114362766647431),(1434,14765744267),(1435,1026942225639637192),(1436,3023159),(1437,1121515066820534441),(1438,29922832695026112912244742),(1439,100617260548230),(1440,14429569159),(1441,12282126470),(1442,12953518129),(1443,9298280542513307254996),(1444,15101239507),(1445,118761685926097),(1446,123709555400914),(1447,12953493680),(1448,12953493648),(1449,1855553422469234736),(1450,62871522074274662427230342),(1451,62871522186864652977266822),(1452,963870385950048399),(1453,864793943195304000),(1454,15101264077),(1455,136354543091917),(1456,292765315551846439),(1457,76472970796834135580672172),(1458,7121276479000144085136),(1459,963886330949066886),(1460,73450324125320197769977990),(1461,12986944728738331623441),(1462,1228939),(1463,221199),(1464,1094498968963555482),(1465,1139544861244612796),(1466,104575551798932480008347677),(1467,123709823754385),(1468,38690238458685344117882936),(1469,4722803383716721393696),(1470,4722789871818260496410),(1471,563003285842837578),(1472,693282995252667918627511648273),(1473,1121520016703504534),(1474,11806479192865420607517),(1475,120409141239986),(1476,1630371791766306890),(1477,2028466291749516060052333485178886),(1478,12765709902292852490266),(1479,13577380158383074320457),(1480,106115221495953),(1481,11879637126),(1482,118761685434503),(1483,139101174431901),(1484,27918336094),(1485,38690238350587407785787421),(1486,1116992769656299574),(1487,117659959246994),(1488,1099011914372661460),(1489,4722929496601989464156),(1490,4237315833064303522959802078134545244209348674),(1491,819741454247182390),(1492,819690869933482001),(1493,10335993995),(1494,1116992769119412278),(1495,10067517575),(1496,4722789853673566847002),(1497,4722789852024635015190),(1498,38690090763120168722120729),(1499,11544125595),(1500,118761685926023),(1501,8080642262877131137167),(1502,9150404751430072582169),(1503,1121529913046393045),(1504,12953452601),(1505,1950088878576943126),(1506,118211594469465),(1507,1121523865061089449),(1508,9187577552375861928136),(1509,101167352135848),(1510,2515308503280075497729613917339700),(1511,1612355193965133894),(1512,2596388618048186536256528225402902),(1513,869295345343209638),(1514,950360688727310483),(1515,38690238436163498361454672),(1516,1103484725191131290),(1517,128106058154153),(1518,1163287),(1519,15101296721),(1520,15101296729),(1521,9298276039463033012434),(1522,819708462119526429),(1523,12013715603),(1524,9335151503315935338700),(1525,1139544312227045589),(1526,4722803383716721328160),(1527,15101239504),(1528,869297544366366874),(1529,106115422896285),(1530,12013748371),(1531,9335151509363786260680),(1532,1228827),(1533,118761685827719),(1534,819690869933482013),(1535,316932297315487608762469318694),(1536,114852675792881974466011165),(1537,1121530462130938039),(1538,9664208945),(1539,1117010361103884343),(1540,4612109392529710120989),(1541,14161469587),(1542,14161502355),(1543,21542994014),(1544,114362766442567),(1545,4722929491653247500336),(1546,139104597278929),(1547,13624262795),(1548,5517293281229037977345683309600782),(1549,1012672734756945604285477224482),(1550,120956816359563),(1551,106114684657821),(1552,563008784273490000),(1553,4722789856972504432672),(1554,119861331779735),(1555,123708816728209),(1556,11544125583),(1557,8929061901821495361679),(1558,851282596369686674),(1559,133602609111123),(1560,9335119967121279770802),(1561,9335043405927614472370),(1562,2535600814893068716180202670424098),(1563,8043618171440365387911),(1564,139103322112205),(1565,145657470096019569166547312004427082432546),(1566,133603012305043),(1567,1139540462862344379),(1568,846849518089057878094811643976),(1569,12953452605),(1570,12952510513),(1571,38690238436155800974483485),(1572,8929070911221921120426),(1573,12952477745),(1574,124526480440046536618606672),(1575,106115489988665),(1576,1089990971088363721),(1577,282280554095039643588122443803),(1578,106115221487760),(1579,1261591),(1580,221207),(1581,12953518141),(1582,9335174022963339559112),(1583,38690238337060664039047200),(1584,9335169527061367455956),(1585,968389378673074311),(1586,1026944424931295389),(1587,1139536064882999453),(1588,136354476007629),(1589,9335169527061367455961),(1590,114852675792889122835488860),(1591,8929206035155875692742),(1592,4192714342501109059612010883309064809450373186),(1593,1139544311555875029),(1594,1139544311555596466),(1595,1000292125438272184708288053282),(1596,9335169527061367455955),(1597,1094495670428213395),(1598,96718788228419618550841369),(1599,120410617757883),(1600,819754099772031030),(1601,15101296785),(1602,1117015867454554311),(1603,118207567044679),(1604,1630361895557636173),(1605,85768416903201),(1606,1139513522008572042),(1607,1089975025887764626),(1608,8929066404872709161106),(1609,15200693613226860347424),(1610,8929215044004330766538),(1611,828762947153215635),(1612,846779546229678251),(1613,139104932790485),(1614,4237577170420660731495846063642204999273381922),(1615,13577380167728990126157),(1616,1089990971021205705),(1617,1094477526137757862),(1618,13761721467540317995042),(1619,1139540463198052540),(1620,1121502422705299632),(1621,1261583),(1622,8929061901822569136274),(1623,136905572950073),(1624,76171514204260216671240372),(1625,96718788498638895130804256),(1626,1012671525831125987457279295522),(1627,824243403734728790),(1628,1139547610493149365),(1629,1139547609687875765),(1630,1414215499172503594),(1631,1612416766616059942),(1632,133605831155925),(1633,981904030141407378),(1634,1094498968963268755),(1635,869297544769175725),(1636,76473745663674071132086487),(1637,120960977551507),(1638,1094478076094898330),(1639,1094477526137757864),(1640,12550643854),(1641,13097638680886774136866),(1642,1261713),(1643,1187867),(1644,15638003889),(1645,120411087610010),(1646,136904768422005),(1647,1089992070801309901),(1648,119311374540951),(1649,1139547611231699154),(1650,8265136760399987286172),(1651,9150598491436939395284),(1652,1026942225639629000),(1653,297140974714950986839901093940),(1654,1094478076094881962),(1655,13208765036330985783399),(1656,15089887047994768236578),(1657,842273196279382070),(1658,106114483200145),(1659,1094478076094660755),(1660,106115221594269),(1661,7121294492848293650486),(1662,1121529913046163637),(1663,103366643761299),(1664,117659959222411),(1665,66498447057536491931697290),(1666,76169041687463665823301664),(1667,94905289007702009469853725),(1668,73147133372170714242826386),(1669,37782879880552540019073050),(1670,13651113095330338922551),(1671,139104597409853),(1672,103366643630231),(1673,8412701704141543784598),(1674,316932297130984129881297854486),(1675,73148055835491134084399250),(1676,8265109701964690702432),(1677,139102919409821),(1678,98416425255046),(1679,8966135548799832473746),(1680,114852675792886373519163437),(1681,1094498968963571890),(1682,1094498968963571893),(1683,16616688737389691836617105506075492358),(1684,73450582456316567458594962),(1685,981902926401323098),(1686,18136064235226508149735438),(1687,106115489996969),(1688,1581151),(1689,100615448510550),(1690,106115489955984),(1691,13577348633185682464815),(1692,1072111691360620170398830813226),(1693,101167352037514),(1694,76169447916704787936460956),(1695,11585118260682304167978),(1696,136904500281439),(1697,616563056637867658760640667790),(1698,1026944424931426461),(1699,8412728726838685819080),(1700,4783645972654636619433760449874160146444328970),(1701,12349530259),(1702,139104932888671),(1703,8043744287073070301279),(1704,102816753819818),(1705,76473487157030168680571050),(1706,995415378779332754),(1707,139104597016748),(1708,15906472107),(1709,12282282131),(1710,1134992874514653275),(1711,1008891537675518010),(1712,837755299107913761),(1713,1116978476005138460),(1714,1117012560865607769),(1715,8264979100320718872634),(1716,282281160255261575416230772770),(1717,14429692051),(1718,1013422628717961364),(1719,968374534997622918),(1720,9187505475537685807239),(1721,12550586507),(1722,968374534997680271),(1723,6899906527521399783567),(1724,14429905038),(1725,14429905050),(1726,1135026963334570077),(1727,9298248963432396005392),(1728,12617998475),(1729,9298172442927037055132),(1730,1139547611231781052),(1731,819718361281486902),(1732,53199082445646305766228104),(1733,99517681959056),(1734,6715263390865646919705),(1735,106115422945461),(1736,12550520971),(1737,6899847980176219652230),(1738,56825859908998741122744458),(1739,15100223569),(1740,106115422920874),(1741,1135030815786868892),(1742,136902151110825),(1743,1026944424327389329),(1744,1121530462936170663),(1745,13577380165530235494448),(1747,1139516821147680944),(1748,1896078671618916402),(1749,990912328639144093),(1750,9335174022963675103432),(1751,124825538748690652589318155),(1752,13355929156955920621615),(1753,1121502422369714342),(1754,3579091724402445123609),(1755,1116994968142667834),(1756,9150242661980829327447),(1757,1121523865061171383),(1758,828762946549137542),(1759,136354475982937),(1760,106115154444457),(1761,134704335896755),(1762,120407731691654),(1763,133605830836307),(1764,123152416579671),(1765,1089994262777110615),(1766,68915413320611904489668742),(1767,968376736503939206),(1768,1121502422503882858),(1769,7121262966551994310710),(1770,1026944424796725402),(1771,1026944424864325847),(1772,1026944424528707788),(1773,68917073707745064103805096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd326d0ca5d1b41 0x197c4a7434d832e 0x2d5e0018b56929f 0x2f5a5bcc65716f1) (w 0x19644d14bd78cb2 0x29ce32e8a729347 0x30d24fcc56513f1 0x15945744c358ac6)) (q (w 0x21160ba884495d3 0x201a1b1c66706c5 0x3dc60c48078cc2 0x313632f8c4c9833) (w 0x24c25c7c665171d 0x14dc26745358a6a 0x12fe25f8c50899f 0x267a498c65f18d9))) (q (q (w 0x199c576499f8a66 0x314632e8c5e95db 0xd8a40cc65d1031 0x199c55543638486) (w 0x249e33389269557 0x331a62fc3170f21 0x13841e84c6d85d6 0x21f44fb4cc780ba)) (q (w 0x25f430985de93ef 0x318e0138c629b4b 0x36526eec32b14e5 0x241a080d1021e) (w 0x365627684e681a3 0x26926efc2051035 0x15e24d2c4f50212 0xc61b4de18aaa)))) (q (q (q (w 0x378e16b8368986f 0x1562601c91b1805 0x30c13a4de58e76 0x9d40028a589bcf) (w 0x37ae01382ae9bd3 0x379a6f6c10f0ed1 0x379e0ad82ad0512 0x5fa6f7c1610fd9)) (q (w 0x13b45ef4df181ca 0x23ec2c089069be7 0x37de27a87ae9beb 0x24a6fcc4fd1621) (w 0xacc62d409380c6 0x163e3a3858e9bf7 0x1d1e51180510139 0x2e2a6fec1c91279))) (q (q (w 0x3ac1fa438b8716 0x24f40e48a59000a 0x2e2e19186e887eb 0x37fe47b85811205) (w 0x380647a858111fd 0x1c005800d0e25 0x39464b4e0391de 0x3816072815a992f)) (q (w 0x381e46184331165 0x2ba43204e0991b6 0x22f42f488c09c17 0xfce1f9806e9c1b) (w 0xc22707c0bd0611 0x65452d8bb7976e 0x10b42e94a5b8666 0x104620889f89c23))))) (q (q (q (q (w 0x328a197c32f030d 0x23ca667cccf0392 0x384e47788eb0bd2 0x1c4c4d685e91141) (w 0x384c003800b001a 0x1d463a880909c2b 0x1c005800d0305 0x9844144e178ad2)) (q (w 0x386e006817c9c33 0x387640084fd119d 0x387e3ff84fd1199 0x21b20f6c1fd03d9) (w 0x2eb442e4e218bd2 0x388e2c0861e975b 0x4ec06480cb00c5 0x11042ee40c9827a))) (q (q (w 0x4f608f84e88197 0xaa2712c5e70195 0x2a9c59241b18362 0x297c5924aa79622) (w 0xcdc08b83049c4f 0x38a605e830e860b 0x1c1a715c20906d9 0xec459b4e2d99e2)) (q (w 0x10ca59bc4950932 0xd2c3074e2f894a 0x37aa1a5cd5715fa 0xedc317460f8052) (w 0x99c1834deb8772 0xd2c10a8afc9c63 0x36562128d949c67 0x188c2f680f90125)))) (q (q (q (w 0x1d6434789250c3a 0x1ba2049c5cb0ec2 0x18fa71ac6570f2a 0x1c9c3c384d7185e) (w 0x36ea617c969126e 0x128c30e4dbb922e 0x128e32b89f9186a 0xb1425280df1271)) (q (w 0x38de12b829c9273 0x1d7a71cc33b0611 0x17c5914bd997b2 0x8e453c4b2380b6) (w 0x1f2c2c085a30656 0x1f1469887db14f3 0x6cc29287bf0fb2 0x195c27687d7163a))) (q (q (w 0x34c453c87c49c77 0x1f6c27687d90cae 0x38f62a8821e94f3 0x38f448d8a790fbd) (w 0x144c3eb85170f7e 0x29e610f85150fc2 0x2c7471fc4bd0aa1 0x1542720c21f14f2)) (q (w 0x87c72087df1c76 0x12ec4e04e3b94f2 0x270c10f87d7163a 0x1f5c53c8e3b0fc2) (w 0x2d3458e4a79843e 0x275c4de891508c2 0x29e610f87d714f2 0x202e23880ed1015)))))) (q (q (q (q (q (w 0x38ee07280eb0f85 0x24dc50186ef1939 0x1f0a720c6571732 0x1c3eb800b001a) (w 0x30342f04e438fae 0x2c003872a9c8b 0x5fa723c8e7001a 0x3692724c00d000e)) (q (w 0x392e16e82db1c2e 0xc1a726c5ff0c51 0x2c845dc4e4f8672 0x215c0f388689ca3) (w 0x207c27a89a89ca7 0x1c40f4e558e12 0x1f4a72bc00b001a 0x1ec472cc7f502ba))) (q (q (w 0x1c240b2800e9cb7 0x2c00680071cbb 0x5940b0879e9cbf 0x524028806c9cc3) (w 0x198449f4e63829a 0x399e005800e9ccb 0x1c0a72bc8d51cad 0x39a6005800d000e)) (q (w 0xd0c1b54e6b91c6 0x228600688a09cdb 0x23e2737cac30ca9 0x344a738c86d034e) (w 0xedc4844d138882 0x19643cc43af875e 0x8940238d269213 0x2b3c69b4d278452)))) (q (q (q (w 0x25441ad4acf8472 0x39d60e78e569ce7 0xd7a73bc02702a9 0x9541504e798472) (w 0x1dc273ec0ab1cf7 0x9f412e85f90d9e 0x15bc2b586268d9f 0x3a060d388f49cff)) (q (w 0x3a0e114897110d2 0x3a164808737112d 0x36c2743c66706b5 0xafc6114e898b46) (w 0x3a2e122836c9847 0x275c04283950ef1 0x1a6e34d872e872b 0x306a3bcc4ff0e01))) (q (q (w 0x34440aa4c1b864a 0x327a746c1131a23 0x36fc3114c9f8816 0x3a4667887709d1f) (w 0x3a4e28184ff0e0d 0xa061408e910bf1 0x24f23bcc5030ef1 0x17dc6b44e918b9a)) (q (w 0x5c0d74e958bd2 0x6b20d7c225044e 0x7fc486401b8036 0x6b62e585c70816) (w 0x259c18a83131969 0x19e2486c23906be 0x335265ac2c30572 0x45c4cc4e978226))))) (q (q (q (q (w 0x171c30b863c822f 0x3a666da87ce8c2f 0x3a6e33886b5035d 0x3a762c081a70af1) (w 0x2dec0d7845d1269 0x19c436384a70d6a 0x243418a86550e0e 0xb3c164835f03ce)) (q (w 0x3834686490d92ce 0x2a2c4594d0d917a 0x16ce1ef85b29d3f 0x1512750caeb0b35) (w 0x4445114ea389e6 0x3a9e19b8e8c9d4b 0x3aa62d18ea11211 0x367a755c41d0aa1))) (q (q (w 0x1544756c54d0a42 0x3ac6031808e9d5f 0x3ace06a810302b5 0x1eb475ac1690f9d) (w 0x3ae60af87ce9d6f 0x25f42244ebb8fe2 0x165c26c4ebd8bca 0xd1450645978c82)) (q (w 0x1f9e1c087e69d7f 0x18aa75fc3411d7d 0x3a8a760c60305c2 0x33e2751c6590826) (w 0x31645d94ec385c2 0x367c2a84ec58dc2 0x9bc05f8be69d8f 0x102c7164ec9850e)))) (q (q (q (w 0x187c56885c69d97 0x275c2a54ad18b02 0x3b3e27a8b749d9b 0x19c22fec4570bf9) (w 0x339c2a646b58d6a 0x3b4620985c899cf 0x55c273802716cd 0x3b4e08186df02aa)) (q (w 0x1b8276ac5ff0c95 0xa3c3254ed784ae 0x3b6e32f8e229db3 0x283276ec4f517d9) (w 0x16443184edf868e 0xd1c3218a0d05c6 0x22dc4e184c30686 0x3b86170836a8c63))) (q (q (w 0x1b82771c23918a1 0x195436d82551cfa 0x25464a887369cfb 0x16a4772c19b1b61) (w 0x19ac33a86710e72 0xbe469f825704aa 0x67c4a18a651b5e 0x1cdc4a886ef034a)) (q (w 0x25426d7c1e70632 0x29ec6d7495194f6 0x79c11c8951034e 0x22d444f888b1176) (w 0x2304421885d102a 0x2a34111495190ea 0xb0c0cf829a8447 0x36be2d185c6951b))))))) (q (q (q (q (q (q (w 0x7940d2819f1525 0x69c45c4ee783ba 0x2a4a775c22b1dd3 0x6940cf8b8d0092) (w 0x8b433682251162 0xc8c190836d0fe2 0x2dbc17f82fd0622 0x22d444f8eeb00e2)) (q (w 0x269c4b48727102a 0x87c32a86c71732 0xa825c6c8b30cb6 0x22ea775c0d5034e) (w 0x3bb6421887503ce 0x2e32777cad7053d 0x21d4421885d1dda 0x18fa5c6c8c112a2))) (q (q (w 0x79c3bf4eed84fa 0x95c778c8bb0eff 0x312c14f4ef3917a 0x55403880d50452) (w 0xacc14e4ef582ae 0x3be603882289def 0x29fa77dc23515d1 0x37940d14efd85d6)) (q (w 0x68e12a8a930cee 0x5641b780d513a9 0x8ac1128071045a 0x55c03882229bcb) (w 0x88e08182f505e6 0x1540878ac91331 0x1952179c15502b2 0xa6c36d82f59a62)))) (q (q (q (w 0x2a4c024859e9dff 0x354358829d0336 0x6940cf81590ce2 0x25c41128071034e) (w 0x195457a86c70db6 0x2422780c1e71732 0x269c65e4f03939a 0x379403886d302ae)) (q (w 0x3c0a65ec1e70456 0x69c45d8cbd1a62 0x246c2a84f039172 0x148429289d71e0b) (w 0x3c0e78188c09e0f 0x22d444f8f011175 0x3c0632c85cd102a 0x3c02784cf071a81))) (q (q (w 0xdac11682b31a62 0xc44190831d06da 0x2c92780c8c11e06 0x102420f87ad0476) (w 0x13b42a6854f1236 0x250c52f87871622 0x3c0e42188b70dca 0x153c2a885251235)) (q (w 0x210c780885c9e17 0x3bd2780c95110ea 0x195437086db0206 0x3c3e69881a71e1b) (w 0x26845798c590541 0x3c4636086c3134e 0x22f412b81a71e1e 0x95c7864f0f90ba))))) (q (q (q (q (w 0x3c364608657117a 0x2cc22a86ff0869 0x175c374873909a2 0x1d8c54e8a030aae) (w 0x55477a80d50da6 0x8b477c44558206 0xacc06a836f02b2 0x32f422a8ad5145a)) (q (w 0x22f412b88c11e1a 0x3bdc1b744559c1a 0x34b4371822d1342 0x375445846ff85f2) (w 0x22dc082810b0fe2 0x155c54f47638206 0x19d433887390572 0x7940ee87630cd6))) (q (q (w 0x55403880d50dfe 0x22d444f810302ae 0x188237fc257102a 0x13b42a6849b15ae) (w 0x250c49287870dd2 0x1bfc57987638dc6 0xbe237fc657117a 0x195c12b81e70ec6)) (q (w 0x95c78884548ec7 0x67c37f4455917a 0x3c3c3b18455034a 0x230432b885d117a) (w 0x388a22ac8bf1c1a 0x69c56f89e70eea 0x1cec2c686788dff 0x343430f81e70aae)))) (q (q (q (w 0x269c54e877505fe 0x2b7c11186d313ce 0xc8412b8815116a 0xdb411686ff063a) (w 0x195c706831115ae 0x28aa111c8c1117a 0x27340f3897116de 0xa7454f86d70aae)) (q (w 0x19e439d82f301aa 0x8b437f8223033e 0xc7456b836d0fe2 0x115418883230642) (w 0x22d445f86571c1a 0x22f412b88c1102a 0x95c788422390ba 0x79c78182f885e7))) (q (q (w 0x22f412b88c11176 0x2e34780822310ba 0x115643a884312a2 0x196445d8d311825) (w 0x1fc41168f0b0812 0x1154188832306da 0x25445c68f010446 0x210c43a88b71182)) (q (w 0x115611c835a8447 0x28bc45d824d0efd 0x18a42bf85790aa6 0x1e5c59381a70bfe) (w 0x8e411246d790ba 0x17542fe85d88dff 0x1ac43b885570bfb 0x25ea358c6710cf2)))))) (q (q (q (q (q (w 0x1d8e0d38d371672 0x22cc10f82391d31 0x2546421885d1116 0x3bbc4bdc0711d65) (w 0x69c515c2fd0456 0x2a7e00e8a4c945b 0x1cec2ac85810af1 0x68c54f829f196a)) (q (w 0x227c51681e503ba 0x28b60d38815116a 0x2a52515c1e71455 0x7940ee82b9153e) (w 0xbe4546829b0542 0x69c40a88b5113e 0x2a3412b8a2c951b 0x1b1c36d8b271456))) (q (q (w 0x19543cb8e7d134e 0x3b7a515c1a71732 0x28ac45c4a2d8686 0x17b42ea4a2b8cc2) (w 0x17b639c81870aae 0x21d2546c2b3172d 0x87c421885d1456 0x28ba515c8b3117e)) (q (w 0xa6c1268a958aba 0x1b6c0d386d70566 0x2174779885d0caa 0x20c462e46d78cca) (w 0x22e259cc37d0702 0x210c10f88750dae 0x1b5e45982231456 0x804515c1dd0449)))) (q (q (q (w 0x22fc3308e8e96df 0x313c45f85811166 0xc441788225045a 0x8aa5c6c1a7124a) (w 0x79c4bdcbb112f6 0x1b6c5c682a11176 0x198432a87970d8e 0x69c459821f117e)) (q (w 0x3436063826e971b 0x16e451785dd032a 0x361476a83ef0aba 0x88c43a8b8d0bfe) (w 0x217436b831112a2 0x1b1c4bd4b8d9086 0x301c56f497b8caa 0x22fc33086550db6))) (q (q (w 0x1d3c35e838e980f 0x15ec2e581ad081e 0x35c16a41ad8cca 0x16143568d270dba) (w 0x69c1148015035a 0x25ec0f3879d04fe 0x2dbc56f82a10566 0x1b1c36d8b270eaa)) (q (w 0x199432a8797126e 0x22f412b8c070c2a 0x22d444f81a7171a 0x210c42e8875102a) (w 0x22cc10f82230c66 0x1b5c188895106a6 0x181432541ad9172 0x1af6116836c85ab))))) (q (q (q (q (w 0x24640d18a9f053d 0x1bbc0f281dd13ce 0x227c11c835b1ce6 0x69c3318815116a) (w 0xbf462c829e8347 0x1b0436189a71342 0x79c11c8e728daf 0x68e0d386630346)) (q (w 0x68a36ec23917fd 0x69c33186dd04ae 0x24943aa8ad08347 0x8e411286c3125e) (w 0x149c0d3866305e2 0x1b760d183170fe2 0x1b7432685a10ec5 0xc4418b87f10a4e))) (q (q (w 0x222c4fe88b90346 0x210c11181ad117e 0x19320d1c87510ba 0x1b5c65e46dd8a4e) (w 0x217445d8ee903ce 0x1b1c36d8de48daf 0xbc477482f510ba 0x22fc32f885d0dae)) (q (w 0x210c42e887515ae 0x1b7a17ac1a3117e 0xd2436bced30a2a 0x1c4114822d06da) (w 0x217236fc10302ae 0x34c4762474f9dfe 0x35c581476390ba 0x61c6988bb31762)))) (q (q (q (w 0x149c3f886d7063e 0x283413b828f0c96 0xdac1b682eb039e 0x67c3e787630622) (w 0x22d444f874f034a 0x1b5e421885d102a 0x217456a82f30dbd 0x22fc32f86d685e7)) (q (w 0x22fc0d182f515ae 0x6b4111885d10ea 0x3b5429387f08347 0x217217ac311062e) (w 0x39ca36bc88b14f6 0xe3a36fc85d1dd2 0x15e42be85890e1a 0x36c45c8a930cee))) (q (q (w 0x7940ee8ee7053e 0x95451785530dbe 0x205445a889f049a 0x1bbc48c89e710ba) (w 0x3ba45ff438f86b6 0x1f3c333885d071e 0x88c43a82f50dae 0x222c0d181ad0472)) (q (w 0x134421a42f59086 0x155c2ea85d90be6 0x19dc35887390e2a 0x79c0f281dd0cea) (w 0x38dc57982f90156 0x279c4a18793126e 0x1bbc0d381a5033e 0xe3e12b835b17fe)))))))) (q (q (q (q (q (q (q (w 0x2e4328860b01a5 0x13046b683ed07d6 0x149c785854d1236 0x22dc18883170fe2) (w 0x227c333838e8173 0x18543198815116a 0x2e442e88430472 0x222c17a88bd14f6)) (q (w 0x6b4111885d10ea 0x147c5d042f58346 0xb8c5168ed516e6 0x111c137438f8bfe) (w 0x157451787e50bba 0x13042918ed50686 0x17fc1c78a131236 0x68c0d68223116e))) (q (q (w 0x18942a6438f85ea 0x3ba417944d18c96 0xbce45e885d04ae 0xc441b589bf09a1) (w 0xbce45b81ab05e6 0xdac31884d50a99 0xe3c0d582f30566 0x21d445b81a305ea)) (q (w 0x68e0d682231086 0x6b635787210969 0x161a111c1e705f1 0xbce17e82f90162) (w 0x87c17acee31085 0x22cc54588751182 0x12d62aa8ea8871f 0x17621c7c38f1115)))) (q (q (q (w 0xef466c44d18aaa 0x319a2c3ca131c9a 0x284c7268ed5077a 0x164c1de862a8b13) (w 0x355a2f9ccb90c16 0x18c60ca860b050e 0x31d236bcc0f12cd 0x2acc56746df84c6)) (q (w 0x188c22d85fa8e1b 0x103c48647158c3e 0x1e42390c9730816 0x1dd4390474f8472) (w 0x8e433489370dde 0x96c3b885fc8e43 0x6f402488450cf2 0xd842cf8971044a))) (q (q (w 0x1bbc57a8a9d139a 0x155449b8b990f32 0x205445a889f117a 0x14743f2476383ce) (w 0x1d8c2ff8b391daa 0xc5418b83130fe2 0x22dc45c855d0f22 0x22ec11c86150c66)) (q (w 0x1e4e3058d568ec7 0x167a486c58112b5 0x24be2aa8b9915ea 0x205445a889f0e41) (w 0x21d445f81a3052a 0x87c45988bb1086 0x210c334874e8e43 0xc44445821f1166))))) (q (q (q (q (w 0x250c3b188749287 0x19a410f87211086 0x2a2c1c7888b1166 0xaaa1c7c88b1166) (w 0x24f2390c2870516 0xa9432847638c16 0xc5c3f8852719ce 0x28fc53349438622)) (q (w 0x2a841af80710dde 0x8e44a8c1e70ca6 0x3ab24adc8431176 0x25ee6138f0b1236) (w 0x26fe20f891b0a99 0x222c43a82f51181 0x26fe4df854e85eb 0x230417a831912b5))) (q (q (w 0x1b7217ac88b10ea 0x317c18887f10b42 0x198c45c870d0f22 0xe3c4458843117e) (w 0x270a36ec87505ea 0x256e0d589bf0842 0x1b7405c86670f21 0xbd41c7888b10ea)) (q (w 0x279e11c88428dbb 0x1c3236ec6dd1116 0x2e44a188bf0b42 0x210c45c88bb12a2) (w 0x21d444586dd0ca6 0x222c4f382f5071e 0xbd628b8eba8173 0x1b7645b89bf1d6d)))) (q (q (q (w 0x1bd2386ceb51115 0x10743d646f59c4e 0x250e2a787cf02d2 0x37b46998baf1331) (w 0x11ac3d687f1183a 0x1f3c263816902be 0x68c4dd854d0dba 0x1b7605c888b071e)) (q (w 0xe6c7858e41117d 0x23041c38d9f0632 0x1fc42938c270a42 0x1f3c0b4815f0f5a) (w 0x22d444f86dd09da 0xe3c43a8815116e 0x353a36ec0b91116 0x1fc45728cd50222))) (q (q (w 0x1f3c0b4815f0f5a 0x2e436e894305ea 0x2e60d1888b071e 0xb6c75f8e8b1419) (w 0xbd60d180b905ae 0xdac1b782471d7d 0x3a2a17ac0b905ea 0xb5c16d8a0d145a)) (q (w 0x28b21c7c1a30172 0xe3c1b5836f048e 0x17a4401438f8172 0x1a1444e46dd8ffe) (w 0xdc41ba84868d0b 0x119c1de84c49287 0x1f1a262c62b0c52 0x1f2a4a8cab5177a)))))) (q (q (q (q (q (w 0x39224f3cab514a2 0x17fc3f249fd8016 0x294652b88ea947f 0x2282533cbb7060d) (w 0xafc3d348a191d6 0xd7c1ae82370f76 0x1ef427987ae846f 0x141428087069517)) (q (w 0x2a8612686e0953f 0x2ace2b385630c39 0xd840ce82b3055d 0xf5426c4ab58452) (w 0x13c45cc8bed146e 0x2b460c18ebc959f 0x45a56ac4f50ffd 0x386471c41178236))) (q (q (w 0x306c749411b8016 0x1c0068e6695af 0x2ce6304862a9607 0x23fa5b7c4f11035) (w 0xe946754abb9576 0x198c11c8c22971b 0x2ef661a85ca976f 0x1d3a5ffc0670139)) (q (w 0x59c491474f8cce 0x127c31149238cd2 0xc22603c669057e 0x24540a34c7584ca) (w 0x320415f8e029973 0x1c0068708997b 0x14743264cd98016 0x19a40b38c5e99cf)))) (q (q (q (w 0x240427988ca9a5b 0x42c08686749a9f 0x10a621486fc8217 0xe2e241838b0909) (w 0x1fb25ebc5a317ad 0x8244fe4de589ea 0x389e0d38de09c1b 0x24ea720c3390695)) (q (w 0x388c4424e49893e 0xd0c70b4e6790fe 0x79c47f4e73868e 0xd0c7014e7d910a) (w 0xd0c6ab4e8f868e 0x341c4674e99832a 0x221447f89071002 0x3ad611d87bc9d67))) (q (q (w 0x2ac26c5c1911b15 0xcd47454ab183ce 0x1316262864a9d6f 0x26a275dc1131509) (w 0x3b16006800b000e 0x3b12769c413127d 0x27f47274ec5918e 0x38665088e191dbf)) (q (w 0x1e82581c7b31605 0x398673087bf02d6 0x3bbe721816119b1 0x34a779c3471d15) (w 0x160444a4ef58c12 0x1f8425889069def 0x1f8425088c09df3 0x3c061238d9c9dff))))) (q (q (q (q (w 0x7240e98ca31b75 0x1f62651c2db0322 0x2de44504f038942 0x3c3e089830a9e1b) (w 0x3bbc72181610ff1 0x1c86390893c9ddf 0x5140a5846f01a5 0x11be54788288297)) (q (w 0x391a788c24506cd 0x28ba60fc7fd183e 0x2f45484f139052 0x11746384a918012) (w 0x253c20783db124a 0x39945bd87970b02 0x3c566608be298e3 0x3c5e16b88291c95))) (q (q (w 0x2a2a78cc3451e21 0xd046e64a8b8826 0x392a6e6cf1906d6 0x3c347014e4b85ae) (w 0x79c4804f0d9072 0x2aec25a4f19910e 0x241c48188f911fe 0x1ea42d18b18896b)) (q (w 0x2c663db87b90f7a 0x32c252dc26114b5 0x36ec2c9837d077a 0x32c616e8bcb04c2) (w 0x1eec4a28d7f1269 0x3bc677888749e37 0x386e00580071c35 0x17723b2c7651aad)))) (q (q (q (w 0x3c762ff8a13184a 0x321624a8c850931 0x172278fc2150495 0xa4c6544bbd977a) (w 0x184449e4ca99b16 0xa1c5e5461194ba 0x2b2e2c08aca9e43 0x37a65e58de91279)) (q (w 0x3c8e3d4877f0f6d 0x1d54188879d1b45 0x238c2d189370efe 0x20a472389f71072) (w 0x2f2c126826308de 0x21fc3bf88f48f3b 0x22143bf88fe9797 0x3c9e2098b249e4b))) (q (q (w 0x3362794c23b0991 0x79c57d4f2b848e 0x168c5d14afb8786 0x1cac28389309e5b) (w 0x3cbe4d687050e12 0x3c6a66cc7f919b1 0x24dc3ba893f0826 0x3c4619a8f109e37)) (q (w 0xdbc19983351e55 0x1eea795c7f906d6 0xf3c6de4ed19da2 0x201e2d188069e63) (w 0x22ea799c4130f41 0x4445034dc99b92 0x31540e48d3b1e6b 0x128443a4d3b86de))))))) (q (q (q (q (q (q (w 0x2e6c7994f378f92 0x3b4c3de4f39927e 0x311c7994ed39e72 0x12843f84c478a76) (w 0x2fb42838f3b8f7e 0x3cdc31585e7188e 0x3984769849b1dfe 0x264c55c8a58988f)) (q (w 0x3bc1578da11b86 0x34ec69e8263188e 0x14e46df8ed29573 0x8ec7374c479cc2) (w 0x201a6e1c7bd1e32 0x1ea444088850476 0x1a043c148078f92 0x10942208d651d9e))) (q (q (w 0x3ce424d8d63092a 0xabc0ce8dc3100e 0x398455c8c4701de 0x1a0669d8d3d049a) (w 0x33e41b78dfd18a9 0xa1c1b448078d02 0x18463088d3d1b16 0x2ae66dd8ca90c51)) (q (w 0x2c62654cf290f79 0x248452f8aeb1596 0x184478d84b50f32 0x14e434088071cc2) (w 0x1a066fa8ca88c23 0x305a403c079131d 0x3ac5d74acb80f2 0x2c647528dbc9633)))) (q (q (q (w 0x17a44a74ca99bda 0x32a665486109a77 0x9141a882871a79 0x141c71a4d3d86de) (w 0x1c144d687090e26 0x32a469e836a9acb 0xc8c6b246118c22 0x32a64d889ad0e12)) (q (w 0x25fa69ecd751af1 0x26a24bfc1830546 0x25fc0aa81150eba 0x3c4d684b102d6) (w 0x184416e87c30e26 0xd14725497f9bda 0x55c151804f0296 0x37b416b811102aa))) (q (q (w 0x3594580897e9acb 0x29646ad497f8c22 0x11046314a59800a 0x56402a812f14a6) (w 0x296462380ef02aa 0x184416d82dd12fe 0xb6c0c58f1692ff 0x2c644038a3513c2)) (q (w 0x2841dd803e9ab7 0x20b438943bb8136 0x1d747624d658e06 0xeec12288391dde) (w 0x1e4752815700a2 0x296469e8dbf1aca 0x14e44bf8b191ab6 0xb6c16e82d70566))))) (q (q (q (q (w 0x2de44d6497f8c22 0x3c326e1c7050e26 0x55c027814b068a 0x370e6f68dc30222) (w 0x3bc52c8c2b02b1 0x311c5808dc29da7 0xacc29c8ed31b7e 0x184416d82dd05ae)) (q (w 0x34f46df4f1792fe 0x370e58c8ded1b86 0x3c6e78b80e515c9 0x1441dd82451e19) (w 0x3c6c654807902ae 0x3c5c6e18b191b7e 0x25fc29c82d705b6 0x3b4c30882b305ba))) (q (q (w 0x184630882db12fe 0x1c14699871b1351 0x331a4bfc0e501aa 0x86c1f94ca987c6) (w 0xfce2998ece8437 0x342663c0bf1c1d 0x9845ec40d1832a 0x259e333896684c3)) (q (w 0x368a5ecc659193d 0x14cc7514c9f8cbe 0x2fa628f8be89b47 0x163a019c37f0065) (w 0x5dc0f6458f8ac6 0x370e0bd8e9483db 0x16ca707c26d1c89 0x5e477345b38aca)))) (q (q (q (w 0x132633284c89c8b 0x1c6a549c1791525 0xb746dd45338a66 0xe561be83948e37) (w 0x2ef21c5c5370715 0x5740644bbd8cae 0x32763338c9c8193 0xca5f4c60517d1)) (q (w 0x159c6e14033876e 0x133629b84cc9b77 0x304a29bc6631845 0xc1ca4c138cb2) (w 0x24e32f8092872b 0x56202cc0591609 0x308e36a81551aee 0x6026bbc0eb1be1))) (q (q (w 0x164552830f010a 0x22ac267889e954b 0x8246144dc386e2 0xcdc0ab83670616) (w 0x1da455243678226 0x311a552c12902ae 0xdba623c61106ce 0x2ae66238ab91626)) (q (w 0x55403c8dbf12fd 0x2c4e58c853902ae 0x1c142d185e91745 0x484389872b135a) (w 0x311e58c8b13024a 0x1e471d81610e11 0x2c640ab81550ed2 0x3cbc21687229be3)))))) (q (q (q (q (q (w 0x289438989990e0a 0x37c408181250242 0xd9c5528a63188e 0x32c21b3cb190a72) (w 0x2ae41b3836f1946 0x20c4bf43678c22 0x55c0aa80271b7e 0x26b2391c53914c6)) (q (w 0x127c09081251e72 0x48409287131332 0x1646bb8d9292ff 0x55c0aa8769004e) (w 0x127c5bd40598252 0x49409087131332 0xdba552cb191626 0xd9e3088367199e))) (q (q (w 0x52c1b682130495 0xb6c08983371bda 0x5843e14ab985ae 0x2c044bf4b138e12) (w 0xb7455c8e610e46 0x1c8e308805906ce 0x3bbc09281210315 0x14e45318aa51be2)) (q (w 0xd9c16e82d705b6 0x1c8c58c861100b2 0x2fcc15181548e47 0xd9c30887230226) (w 0xcd471589648e47 0xd9c39182691c96 0xac68b43678c22 0x308c308472398c6)))) (q (q (q (w 0x39021b3c36701de 0x184652d8afd042a 0x104c6fb497f8672 0x2a965bd893f1e66) (w 0x25fa611c8291dbd 0xd9c19c836d14c2 0x311e6c58e3292ff 0x228466c89a513ed)) (q (w 0x37f24d2cec5141a 0x16042644cb19b16 0x21fc44287a90476 0x271c2dc8c788993) (w 0x2a945bd84ed09ce 0x9d40d88188938f 0x64455281270246 0x2a9412389a48363))) (q (q (w 0xd0c1b78b9712fe 0x36fc1b3836b068e 0x3ac0c442758a72 0x271c09381230362) (w 0xdbc5cb897f048e 0xd9c13a836b068e 0x55c081878a8363 0x27dc723808103ce)) (q (w 0xc444bf81b118aa 0xd9c1b583470686 0x2e5c1238e608363 0x36fc0d88eef06de) (w 0x2e5c1b58343068e 0x3a0d8c3670a72 0x3400580070826 0x13b413ac9c513de))))) (q (q (q (q (w 0xbfa4d2cb7b127e 0x2bd46d881030b9e 0x24fc2de81570d06 0x79c04086551732) (w 0x22847238e49129a 0xe3c77989f71c06 0x269629c8dbf134a 0x271e3d4816b0f91)) (q (w 0x39841a48c4706d9 0xd242f38d56954b 0x3bcc7018eef1c92 0xb5c4d28aa5071e) (w 0xd9c0d882b305b6 0x67415441b192fe 0x40c65589708553 0xd0c6c58de2934b))) (q (q (w 0xdbc1a183f4954b 0x25fc0d882dd14c2 0x2dac79141b186ce 0x311e79884e892ff) (w 0x360463cc20903e9 0x32ae19c896506da 0xc440e4880512fd 0x9d416d836b06de)) (q (w 0x24fc49b84ed0e5a 0x6c46558aa516f6 0x91c6e0427586ce 0x9346e38482900b) (w 0x79c4b48bb10e3a 0x35408189f71c8e 0x1b7c040815902ae 0x39b236fc38f0aba)))) (q (q (q (w 0x2e5c730497f85ae 0x35941518ac8954b 0x29640a581111d7a 0x84c4f682b30aba) (w 0x39841a4836d0496 0x36fc13a8aa505b6 0xd9c0d8897f0a72 0x380c24f86de84eb)) (q (w 0x9d47798805071e 0xd9c4bf81b11956 0xb742c3836e84eb 0x6c61b381b104ea) (w 0xdb410a8d7516c9 0xce457e86d506d6 0xb6c6a5427592fe 0x3bc0ac8ed31856))) (q (q (w 0x3bc0ac82750b0f 0x352c3078a5284eb 0x3bc0aa815900aa 0x192478f836c8dbf) (w 0xac409785db0692 0x294c63180290882 0x5540ac80551aea 0x296436f82db01de)) (q (w 0xb6c13a8cab13db 0x6c436f82dd0dbe 0x168c46c41b186ce 0x1df452f8c9f04eb) (w 0x237448f88d70c3a 0x237446f85e91216 0x17d4169841086cf 0x188c2e385cb0bee))))))))) (q (q (q (q (q (q (q (q (w 0xc4417942d38c3a 0x179c2d085a70c92 0x253c0d08c9f129a 0x1d5434188d7123e) (w 0x79c73789370caa 0x242c46c88d311ba 0x104608f8bf085e7 0x1eda552c5150a95)) (q (w 0x327a57ec1e70476 0xd9a4acc5a312b2 0x6c446d8dbf0362 0x1da403c881e86cf) (w 0x207a5b2cb1902ae 0x1fd46f68bf19d4a 0x2ab4461842d1336 0xd9c58c8b651abe))) (q (q (w 0x22cc46d88df0bd2 0x13321b3c1b111ba 0x36e4381872b0aaa 0x3ac0ab80831392) (w 0xabc126830101aa 0x23f2266cd4b0556 0x13f45f78409154e 0x13343ff88cd070e)) (q (w 0x366c116831116be 0x36404944cd80b2 0x1c5c2678433071a 0x12945f78409189a) (w 0x37d447d815d070e 0x24143de87e111a2 0x200c41b88f1120e 0x7246cd84cd115e)))) (q (q (q (w 0xcdc11681930372 0x1641b5836f18aa 0x1c4a049c36716be 0x1cac3818db9130e) (w 0x360418382a31592 0x8b412582090566 0x24c16d8a5906da 0x380c2528b78899b)) (q (w 0x133438bc3351c86 0x24c16b82db0566 0x188c204892a899b 0x8ec252892b97de) (w 0x1ef43f08df5070e 0x24aa4cdc8f3120e 0xe1c252823b1bfe 0x23ac3ee89030f72))) (q (q (w 0x2ae46cd899b099a 0x2d7c02c80930566 0x256445d409386ce 0x1eb445c823b099b) (w 0x24e04988c1117e 0x24ae2a88bef098d 0x266e38189590e55 0x131c2358c1d0311)) (q (w 0x22e24e4c54d1376 0x3152266c8c1099a 0x2a9e049836f1962 0x13b42a6849b16f1) (w 0x8b41b683111c6a 0x37d4252894c96cb 0xe8c5924c1d8fc2 0x297c24d84a50fb6))))) (q (q (q (q (w 0x30742f489091276 0x2d9475a43a3899a 0x21d21d1c4b50746 0xe8c1b344b59b6e) (w 0x24e55382b30126 0x240c2528dff1299 0xacc04987dd117a 0x13f471a4093954e)) (q (w 0x228441c8e031d8a 0xc4419b83331e56 0x266a1b3cf1106d6 0x261c471800b001a) (w 0x380c5068e47094a 0x3a2c11688391c86 0x1c5c50643a386da 0x22841d183351072))) (q (q (w 0x2c641b382b305ae 0x24c75b8059100a 0x37a414381b480b3 0xdac02c88051632) (w 0x13f43f540598126 0x297c5de41b590ee 0x2834252893a86cf 0xe8e7218e151c06)) (q (w 0xe8a266cdb91ac9 0x2041dd47179d16 0xd9458c83a3042e 0x16415982d70e2e) (w 0x56202cc093100a 0x37d2049c0eb0c1e 0x36ca1d1c94d16f2 0x1c005800d02fa)))) (q (q (q (w 0x18541998ca308de 0x1c5e10882dd14ba 0x1c6e0c881d30e35 0x24f4003800d1b99) (w 0x297462a8f2106a2 0x1c6c53087170422 0x16602c82dd06de 0xdbc0d88dfd1cad)) (q (w 0x25fc6fe836e8e37 0x266e02c836b0672 0x16843228bdf0b91 0x2a9e635854c8c8b) (w 0x13b45534b658a2a 0x2d94762842d16ea 0x2e643aa8a370c8a 0x27dc4508cd9126e))) (q (q (w 0x8b438d899b145a 0xdbc19c83470692 0x191602c897f06d6 0x1644bf8e3306d9) (w 0x1340bb86fc8e37 0x36406e878b09f6 0x4246e18b7509b6 0x27c4252842d1c5e)) (q (w 0x3765cc8a370f2e 0x37476285b916c9 0x24ec2b1858b0bd6 0x33645af84a5129a) (w 0x395c4508e4313ee 0xd1c1a48e8f145a 0xb6c38d83110672 0x25fc0d886450566)))))) (q (q (q (q (q (w 0x72470d40dd80b2 0xdbc19c8347127a 0x37416e8a5d14c2 0x392a02cc05912fe) (w 0x37613489650412 0x23746df891f1299 0xf541bb86b689f7 0x2c94744859d035e)) (q (w 0x391c0d7c5a303ce 0x16342c0858b0bea 0x297c4e68aeb0ac6 0x1294484894d1276) (w 0x380c5068e4313ee 0xb5c15982951072 0x162c206881a8c8b 0x304c2fb85f50b1a))) (q (q (w 0x1ea4440874b05a6 0x21ec439880d1b6e 0x21d43e48885110e 0x1ade49b87750eaa) (w 0x16042c585f5035d 0x24ec5598df50b1a 0x24dc3ba8755129a 0x1e644e68b9915ea)) (q (w 0x1f842048c128dfb 0x1bf424d84a50aa2 0x168c4c88e888e37 0x39bc38d890711f2) (w 0x2bd449b875503ce 0x1294416471b9732 0x1c6c47f87db11ea 0x206e2d18c9e8e37)))) (q (q (q (w 0x230445f88b91176 0x1c6e49b87550e36 0x260c4c085611ad1 0x1c6a4c8c5a31d12) (w 0x7e412286b7052a 0x37427d822d0c8a 0x205c1b6836b0566 0x21e206ec1b100b2)) (q (w 0x272227dc8d90efe 0x280c588809309da 0x22042d18c9f0eae 0xb4a049c311110e) (w 0x1f6c3aa8775094a 0x24dc480882b1152 0x2f2c2c080930efe 0x6441a8822d1de2))) (q (q (w 0x3c8c792826b0422 0x2f4c12684fb100a 0x1641b28ccf0392 0x1e740d880dd0622) (w 0x3741088365199e 0x250c44f409380b2 0x9a419a8e4a86a3 0xacc4c3887e8c8b)) (q (w 0x36dc4408887110a 0x24c1b7864510ea 0x2c4235bc05901ba 0x1ddc6ad8a03036a) (w 0x1e7644382b30c46 0x2c440c38c890e01 0x2bd42fb85f51b76 0x24dc5cc893b0f0e))))) (q (q (q (q (w 0x8d43ce85810b16 0x7e41a286b713a6 0x20344fb88811b6e 0x2214443887b10e6) (w 0xacc5a7831110ea 0x24c1b7864505b6 0x261a0fcc05901ba 0x235c46e88d912a6)) (q (w 0x356c75946b78e36 0x3c644d282fc8e37 0xa5435b479d9202 0x27343ce82b30362) (w 0x7e45cc89a70f32 0x24c1b780590c8a 0x25da35bc0dd0622 0x3a244c080b10ac2))) (q (q (w 0x168c3bf81e705fa 0x1c042858c008f3b 0x25340c3858b186a 0x1d2c25285f70bea) (w 0x22a44728c1f0fb6 0x1dd43ce88bb1056 0x2bd44d389370f0e 0xd1438d450b9732)) (q (w 0x191416d8e030f76 0xbf413e8c528e37 0x3c643f0874b0efe 0x142c47888c11202) (w 0x8ec11a82310e36 0x2d3c18885cd052a 0x24dc3ba82db0566 0xdbc3228b99134e)))) (q (q (q (w 0x7e435b805901ba 0x156c3f240938126 0x33041c389bb0a2a 0x64c2ae89c116be) (w 0x7245e9824d09f6 0xc4419c805906de 0x6c404982db06d6 0xdb41048e1881bb)) (q (w 0x7e64bf833912ca 0x395c4a9824505e5 0x2db2179c8dd10f2 0xe5475e818b0546) (w 0x271428a855d14b2 0x3426644fb870e 0x13ec50680070016 0x1d94302856f0566))) (q (q (w 0x7e41b682f316be 0x1642e6897f01ba 0x24c1b582950362 0x156c4ca8ec4801b) (w 0x177c08181090ade 0x1dfc0f3824d0f16 0x27dc72b8e4719b2 0xc441a383491ce6)) (q (w 0x6c406e81f9001a 0x3602c809312fe 0x1663fd81091191 0x24e64f89291269) (w 0x37fa06ec2670301 0x1712179c94d0746 0x297c1888b111be6 0x1ddc3be836d1406))))))) (q (q (q (q (q (q (w 0x168c4c38623045a 0x31c447d43a38b02 0x142e006807e89f7 0x237446f895911b1) (w 0x1b7c285464591ae 0x2d74728854c8d6f 0x126c0cb8d9b0316 0xbcc1258129024a)) (q (w 0x29640778d3d02aa 0x6c4322850b0566 0x62a322c2db045a 0x5640aa8125010a) (w 0x19147018a5901de 0x142c35b82d705b6 0x13413f81ec8c8b 0x166c31e861f037a))) (q (q (w 0x280c49285790b32 0x1d5c3ac891914ca 0x15542f485c70eaa 0x214442785810b46) (w 0x21244298855109a 0x29646ba8cd0809b 0xcdc1b582db1572 0x142c116804d0c8a)) (q (w 0x7c54d404d85de 0x1e5431e41ed8af2 0x20e47238e150b46 0xdbc188833505b6) (w 0x1360268b4f06da 0x9a42ae8a5b1b49 0x1c6e11d87b48c8b 0x39aa026c6450099)))) (q (q (q (w 0x191670a861f0b02 0xdac1fa81911e41 0x142a1fac04d06de 0xfd416d804d1da6) (w 0x18f471288c887eb 0x1d2e1918c0109fa 0x1d5e03f81e71a71 0x154413ac27511bd)) (q (w 0x327c2e5849b0812 0x24dc3aa8581105a 0x12ac0c281ae8eb3 0x1f6437e89910966) (w 0x238447d887f11ea 0x1e1c57a8759104e 0x24dc5cc86c70eaa 0xa5403f81b10caa))) (q (q (w 0xacc1fa85cd009a 0x12520c2c6b7045a 0x358c3fa41af8f36 0x14ec1a28e568dfb) (w 0x15441888b1114c6 0x187c2f380cb06da 0x1dd43c3849b0812 0x142c49b882d1842)) (q (w 0xb5c15983f50aba 0x16040c286b705b6 0x1e0c12685e28eb3 0xd1429787fd0876) (w 0x232c1b68b5d0a9a 0x187c46c85e70196 0x1a0c3ba849b0962 0x391c32a8937105a))))) (q (q (q (q (w 0x142c3ac88810fb6 0xacc1fa804d0aba 0x61435b82db05ae 0x10ec0d747598b02) (w 0x2d742a683450a5e 0x237c2f380cb06da 0x1dd424d8ef90c3e 0x1d6441c8937105a)) (q (w 0xfd42ae850b0b02 0x1adc16d82d70566 0xd1473441af830a 0x1e1c3a587fb06da) (w 0x21fc47a85a3126e 0x142c0d788fb11c6 0xb5c1fa804d0aba 0x6160c286b705b6))) (q (q (w 0x300431e8e251c39 0x1d5a0d7c8010646 0xdac1b78311045a 0x39ba3a5c8850caa) (w 0x1fc55d8e890ae2 0xd141b6822d0b8e 0x1d2c16b82db1c06 0x297c5758787035e)) (q (w 0x22142858909126e 0x23e448388ff0b46 0x1342ae83f5030a 0x172c77d85c4809b) (w 0x160448889130c3e 0x1e0a0c2c5510812 0x27e40e041af849a 0xb5e27e8b8a8383)))) (q (q (q (w 0x13419c861106d9 0x7d40c781f887eb 0x9a44b2830900b6 0x16e026833907ea) (w 0x16c03f85870019 0x1adc16d89ec87eb 0xfd402d807f001a 0x127c72b400d809a)) (q (w 0x1b7a026ca0d1c06 0xb6c0fc405b8566 0xce41b6836b1c66 0x1ccc32641f992fe) (w 0x149c1a4854f06da 0x23fc2d18ed087eb 0x3a450f450b920e 0x184616889268b0f))) (q (q (w 0x1ade38189af0f86 0x1d2e4d782d10f85 0x1d5e44e8d3b1131 0x298a3acc16b0f55) (w 0x13b429c8ea5166a 0x1d5c44a479596f6 0x1f6469d87dc8eaf 0xbcc3ab82d10fc2)) (q (w 0x259c77b86228eaf 0x1cd439786f9124a 0x343ab472f8a8e 0x1f2239ac5391b7e) (w 0x36923abc87102da 0x986134855d04c2 0x1e6e134894b101d 0x1adc3cec12504c1)))))) (q (q (q (q (q (w 0x3403f879b1522 0x203e39a85391b7e 0x314473284130f55 0x1fc340890f0992) (w 0x3b8c44644c98f2a 0x13ea340c75d10ee 0x1dd45598681115e 0x3426444fb926e)) (q (w 0x132629c8dbf101e 0x1adc135844714d9 0x173403f84fb0992 0x36fc39a880f001a) (w 0x1d2c26644c98a72 0x38ec0b689ae899b 0x13ee3cd80e50f3a 0x150424284091821))) (q (q (w 0x5646be805d01aa 0x1c74041847b02ae 0x36fc49b89690e5a 0x3405c87810a72) (w 0x1a045a184cc8d03 0x132439a84fb0172 0x3a459f44c9801a 0x2db452940e984ce)) (q (w 0x13245a180ef099b 0x13ee23685e08993 0x1ed45a18ea50e05 0x59c0b7890d0ff6) (w 0x379229fc2390a7e 0x222c35b85331d4a 0x1a0606a80ef01ca 0x13a235bc4b10f95)))) (q (q (q (w 0x17c3af8ebd0c86 0x1cd6184830f0aba 0x1d2e185833d0235 0x2c12299c4f50a65) (w 0x2264299888d079e 0x9a439a45339116 0x26bc75287ed0a66 0x3545ad80e501de)) (q (w 0x22542c08f290f56 0x14ce03f87cb0962 0x14cc5ad808102b5 0x160403f8f290f56) (w 0x14ce3e584b1112a 0x1fb45ad833f1a21 0x14ce3e5853302c2 0x46e3a581f10235))) (q (q (w 0x14ce264800d0a65 0x249c79482d10f3d 0xb4439747358b02 0x1cbe39a87d9128a) (w 0xc4469b85a10c9d 0x1e443aa85e709da 0x8e449b894f16f6 0x1f6416886d68c9f)) (q (w 0x132403f864f0daf 0x3bc6df47358a66 0x3a43e18d730a72 0x14e439a84b11b7e) (w 0x1d2e19f8e8c8e6b 0x1cd40b3816d0f7e 0x5fa299c5330992 0x1cd6185830904ce))))) (q (q (q (q (w 0x1c223cac2691d79 0x31c23cec1210226 0x1eac44888890d02 0x1fc44a85811e52) (w 0x2dec27686b28d03 0x1a063198681111a 0x193c407ca490e9d 0x36fc340872f1d4a)) (q (w 0x132429c800d01de 0x2f42327c53300fe 0x13ac274842509da 0xb242b28dde8d03) (w 0x102c4888913059e 0x25cc59389671a6e 0x1e5c3a786ef0eaa 0x1cbe2c08239126e))) (q (q (w 0x1e7a327c64f1755 0x205e0b7816d1446 0x288c424c7590f95 0x193e006864f102e) (w 0x193c0068769135d 0x31c42f5894e902f 0x24443978565094e 0x1d54593840f1a6e)) (q (w 0x8e449b8797121a 0x1fc31984a78b02 0x1fc40b84c90dae 0x5b43b487c28daf) (w 0x193e32788170dae 0x10242038cef112d 0x22444448e6518e2 0x1adc3cb8b270b02)))) (q (q (q (w 0x17402a88950c66 0x13d408787ec8d6f 0x332c57d88968daf 0x31c427686d7111a) (w 0x2244444863316f6 0x2e236bcb9915ea 0x1cbe24d849f092a 0x26bc05e80c50dae)) (q (w 0x2254438807f0d6e 0x1fb40b087ca8d6f 0xfca35bc6b70222 0x1fb444c80b9085a) (w 0x21c40878c3d0dbe 0x253439382b3111a 0x314397812312d2 0x160435b89af017a))) (q (q (w 0x31dc4b346b7912a 0xc4c277840f0e02 0x399456786ef062a 0x1b5e49b874f16f6) (w 0x23244cf81110ff5 0x1adc253887f0472 0x18cc03f800d0c9e 0x203a40bc5330992)) (q (w 0x1adc2538817023a 0x1fc00685330c9e 0x129c49084c90c66 0x1adc03f86330a72) (w 0x3426485330c9e 0x229c41386d6823b 0x1fc253887f11c2 0x46440746d78c66)))))))) (q (q (q (q (q (q (q (w 0x31439786d71192 0x18cc2538703017a 0x14cc32786b70206 0x47403f800d0992) (w 0x47605e87c28233 0x129e0918d3314a5 0x59c36bc1110f7d 0x14cc35b811902da)) (q (w 0x1cbe327800d0992 0xbea29fc53f00fd 0x1a0c54b82291546 0x195415983570d8e) (w 0x1c40b78239105a 0x1c0c08787fa901f 0x59c0818159101e 0x14fc397816d023a))) (q (q (w 0x193c35b811900fe 0x46600684c90a66 0xbb208ec43b0bc1 0x13266de8189031a) (w 0x182299cde51119 0x2e242cd807b0786 0x23fc03385a30aaa 0x1d5457a88010a16)) (q (w 0x240c49b8b991246 0x8e447c890704c2 0x17f42d38ca480c3 0x240c47f85550b36) (w 0x9fc126826903b6 0xc444b383090616 0x1d3c3778af5153a 0x23b441989371732)))) (q (q (q (w 0x184319811b0372 0x18642988f911de 0x1843a783110e69 0x3b8c483406190a6) (w 0x16142c18b6e84c3 0x2dac2e58bed08b2 0x24dc3aa872d0826 0x142c51187ba8a17)) (q (w 0x23b44568833119e 0x22143a78313062a 0x214c006889b0472 0x142c28e86b28a17) (w 0x214c11c8d2d1002 0x984442800d1136 0x184442885311f2 0x18608c800d1136))) (q (q (w 0x46403087690e25 0x114c13c8e2c80c3 0x2dec56786e1081e 0x42476e83f306ba) (w 0x1bbc18b84f51a5a 0x9864b48727126e 0x182229c26b1989 0x444400450b824a)) (q (w 0x22b441988cf04c2 0x142c093888511da 0x464006889b00c2 0x142c09087128a17) (w 0x200229fc0610232 0x22b44198261021e 0x226c467888511da 0x1842858713001a))))) (q (q (q (q (w 0x1c4c09181190a7e 0x18603081190a16 0x98609081250e25 0x37b4285cea50e25) (w 0x59c0b788010f76 0x3408c889b00c2 0x14fe6078a6a80c3 0x1792268c42d09a1)) (q (w 0x2b4a327c26b1816 0x3232359c9370dde 0x31c5ea46b78302 0x11c409384a68e5f) (w 0x30c06285e4894f 0x5bc0b6879e901f 0xaa615982a8902f 0x87a214c4310851))) (q (q (w 0x3ac0aa4431960e 0x213e1e5891a909b 0x11ce23984750e7d 0x80a23ac32b0405) (w 0x80e42888551496 0x14537844d1325 0x1c8e00287228e7f 0xec41e78083080d)) (q (w 0x189417684c70312 0x3945808431051e 0x87c4be89d71a62 0x281a43ac55d0bbe) (w 0x21d41558dbd1b8a 0x60243ac0e51602 0x39458088750f02 0x21d43c089e090eb)))) (q (q (q (w 0x2eaa43acb0101ca 0x2c045294889824e 0x157422988751112 0x2f8c1d9838690eb) (w 0x139428a85130a22 0x2c0410f82a31e62 0x11042f2845314ae 0x6042898a428547)) (q (w 0x2c0410f82a31636 0x11042f2845314ae 0x2e2151c8750aba 0x157407287951a62) (w 0x1e6c05c43b38072 0xe41d98b011a62 0x6cc6128a568767 0x476302811c88a7))) (q (q (w 0x12f425b8c2517c5 0x1604168875a8c0b 0xa8c07783b28f2b 0x1e56329879490eb) (w 0x10544eb843b1635 0x9ac22285e49227 0x65c1a78d569233 0x246426649239386)) (q (w 0xa8c1d988751602 0x99c64642a38aba 0x240968b048767 0x13a4288844a899b) (w 0x3b3243ac21f09d6 0x87c27284390916 0xe242128bc48873 0x13a4096867a9233)))))) (q (q (q (q (q (w 0x2458083cf0872 0x10e610f851513de 0x2dca494c4bd1cfd 0x31ac0ca821915c2) (w 0x145463585b90a2a 0x10c44a1c21f0fce 0x87c28a89ef0546 0x32dc5dd8a529297)) (q (w 0x11c407784a70872 0x252c21cc2a31602 0x152c1fb8c949297 0x1f9c4a5891b1936) (w 0x14544f782a30872 0xf9464a4439843e 0x2c0426447e78702 0x302c273494b9a62))) (q (q (w 0x252e59a894b0246 0x16042aa84731651 0x1c142f485a30c76 0x2664389872b0e06) (w 0x21d2239c653135a 0x11cc31dc127079e 0xa8c21c8b01146a 0x552239c94b09da)) (q (w 0x2c0423980ef094e 0x2c044f08d4088e7 0x26c2253cb3508e6 0x299443a8e890252) (w 0x2c4453b87870786 0x34c40118a4f0656 0x1c242aa872b0b46 0x26b439587030e0a)))) (q (q (q (w 0x18ec10f851709da 0x10e41518b01094e 0x161c5294439946a 0x10e407784bd1112) (w 0x10e62398b01043e 0x20c6988d910171 0x2d0a239c4390072 0x11cc58089991602)) (q (w 0x25e221cc4390072 0x126459f84050186 0x294c0778b011816 0x101621c80ef1602) (w 0x240418dcf0cf5 0x2c0421c80ef080a 0x8e44e742a38546 0x110c095440592ce))) (q (q (w 0x10e611c85c68257 0x12f40d983eb18d5 0x3541598e3687d7 0x12661e784cc88e7) (w 0x129e36884631695 0x18ee20a8be913ad 0x12f425d88ef070d 0xcac7388a3090eb)) (q (w 0x194c483880110a6 0x2a1c49848898546 0x23ac47788e70c8a 0x6640c9819711e6) (w 0x239c2c08bd68c8b 0x23cc4778e1311c6 0x25663298a889297 0x23dc3fd847511f5))))) (q (q (q (q (w 0x25960948d1088eb 0x2eba4b9c1630f3d 0x57c4f4497781da 0x23cc70987f90656) (w 0x145c28a849b1656 0x295c5954981843e 0x34c401149878882 0xb144c389811327)) (q (w 0x12dc289887514f2 0x57c3eb4981843e 0x266e552821e930f 0x267e0af81690f41) (w 0x2140c0818d1b49 0x11142448b6d080e 0x87c2ae860517c6 0xf442298baa8913))) (q (q (w 0x2fbc24483e31952 0x552244c21f0aa2 0x355c2a8830108a6 0x15bc0cb85df1246) (w 0x270c69881990ad2 0x87c24485230a4e 0x2332229c21f0a9e 0x17a46bf88fd06c6)) (q (w 0x16044ac43638dba 0xcac3fe87fb0b46 0xed21b1c36314e6 0xed610f88130102) (w 0xfc41da899f06c5 0x122653c84ed0a5e 0x23ec42a815f124d 0xa8c4a884891006)))) (q (q (q (w 0x33a4632899314f2 0x15445f7854f0936 0x1c4a244c453043e 0x268c4c946058106) (w 0x214c3dd815d0476 0x31941f88801076a 0x153c0d98ce914f2 0x233c48388ff0aa2)) (q (w 0x1912244c21f0912 0x153c2768a79058a 0x194c24488ef10ca 0x122622982a3043e) (w 0xfe624483f9043d 0xb140d389410c45 0x153c24d8a791096 0x238c2aa85810aa2))) (q (q (w 0x23bc43288e711d6 0x87c329845307f2 0x25cc3df43f98546 0x1ef46ee87a088a7) (w 0x184410144899afe 0x2cac2a7420388ea 0x11d671e83f9043e 0x11d443289810a9d)) (q (w 0xfe4151821f1c7a 0x15421fcc21f1256 0x11d61fc821f0976 0x5545b6812113b1) (w 0x8e42ca80d5072a 0x2c7439e88bb104a 0x11d44ee81a3117e 0x87c01c8d310046))))))) (q (q (q (w 0x16561fc837f0546 0x1e52244c4890f75 0x84c03746458486 0x1cf604e80a30dbb) (w 0x2da2409c9431335 0x13740ab8155010a 0x157428a8be309be 0xdf4151821f1376)) (q (w 0x101a412c59507f2 0x26ec2ca815709c2 0xfe410f85510762 0x267c101888889c3) (w 0x13840388081180a 0x126c28b8a7912a2 0x34c42a889bb0046 0x16541fc82a3043e))) (w 0x203904a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1116998822741934174),(7,657604719695413264),(13,10847144907794660253719),(17,12885680192),(24,134704738697353),(25,1135044011537080521),(28,14630510679),(30,954875282531164297),(38,74961665921321318558793817),(41,918845935957803149),(44,981870487519322139),(45,14429904953),(48,9150409292967616192606),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(63,770094),(73,4464634542775027302448),(92,117660630597718),(100,3166841946425577600608726120151796729356886022),(101,1099011914909573335),(102,869296994879168658),(104,869294244422115472),(110,842273747645841542),(116,968376736503980166),(127,381162111102365694651421744963710412275720),(133,122407096840672632358789126),(139,7896048723000072126550),(140,74960152927990713460465758),(141,76472970648196653763477643),(142,1139544310817661106),(149,990912328974688403),(158,990912328102273181),(165,6936786505969716838540),(168,84672462856331),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,4193041052455381660391527270713743107009478703),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(198,99515601338502),(205,194621209362531),(209,117660227911766),(213,1139547610225058000),(214,2434136767347830231678982132613144),(215,11585361491348481859613),(216,7121267441558950232111),(217,1026944424662982860),(218,8043618171438351753274),(219,12215181446),(221,1094495120471548105),(224,284383374490713565741235274140450503101979439223078946),(235,136905573990569),(240,2170465435547780508135207559380998),(246,59485062437019639940397353019881619527),(247,10994736881380184383498),(249,12483657899),(250,11544125578),(251,12483649679),(252,1139547058120122551),(253,1139544312226742453),(257,138555109802079),(259,128452353101016640017219596),(269,130302598029450),(271,1835103),(273,11585037196439035723823),(279,117269494144196338226946082),(283,6490985146439458115534816635379744),(287,16617053857906804222948496783427518481),(302,11289920813158069854226),(303,11289920815357093109778),(304,1116995522328051832),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,138553498378336),(320,2434178864865468816027776591470626),(328,990908476791406732),(337,1499231),(338,134705275699413),(340,824256598410469415),(361,4193041014238048305398968373240165719806779409),(362,1139544311153205436),(363,114852565094406981922807837),(371,4722789847075960176654),(373,136351858475181),(377,623996742129448424512479232056),(378,963872585375948886),(379,316949223642192429954210660384),(386,7121285483450149871763),(407,1000293334364073782189368819741),(421,9335169527058145902764),(422,9335151509361906786461),(424,1540348726613663766),(433,2810223324570665281867774956781000382088675360),(435,8620333603134886731917479880556578),(444,14794739153262386675778),(453,465523393786755840861655188370248951742470),(455,1139528365952344150),(456,1468229558448218118),(457,139103322202320),(458,1026944424729976967),(463,15200693644017212915800),(465,4564020044367028460855189276655672),(471,1094495120404390089),(473,9334894775043001311370),(474,936859782899400799),(477,6494010598407284031622),(484,1486237360156401674),(486,119311374540934),(496,123709823754443),(500,8412701700842472407194),(501,626470808303217832652583919825),(505,12765583798204147130397),(506,139103321989277),(511,1121521666642116825),(514,2398328957002448109582),(520,986394433817034909),(529,123159598211216),(532,19109680895795185690677187267669344262),(536,125359024177247),(537,12618090910408166268950),(538,12470404365078758055954),(539,282280555275775397087943393298),(540,13577380158383141167151),(542,1026944424931451080),(553,702640711069343768),(554,11806492703664571351087),(567,6789212565475876470904),(569,11437814574651831443511),(570,136353871954015),(571,309521584070567438007828676663),(573,10537255051),(574,11142315338119445266446),(580,41875712504016688044900745038094663696),(588,1089991520709730443),(590,122408203798455938494070850),(593,511805451490984385436834557390216818393122),(595,75264044959204008988909768),(602,1117010367815032890),(604,1121521666105204940),(607,1121529362753708233),(610,76473745668175471400419512),(612,9150449852303505703046),(614,8929210537655118815371),(615,12618090910408166268998),(616,111829881547431942942285874),(618,1121521666642092241),(637,1094496219781808306),(645,9150292205975515480184),(646,2028478672963555933725056765018140),(647,2515266406971510306941989988876316),(662,76473561110659443088392348),(665,8043645193034236928064),(666,12618009843415447429145),(667,4464535439940503601184),(671,38689094508318756245340177),(683,194620672491619),(684,194621209395299),(685,136355885326525),(686,227),(707,986407080079843475),(708,76473745663674069051441309),(711,297137347494716228791800496162),(713,15638003880),(714,136354073280607),(715,517286689427102108695301729244003095109658),(727,38689426680315922522431502),(729,307042076882487431396084695084),(730,1139531665762648237),(731,16913375436),(732,15906472108),(758,549957784193497929607120731413282958934050),(759,2332704912893443004169322554933273),(760,921139219441970303187357958226),(761,9335173998771600531624),(764,13724918087124272185396),(765,13724936101522781667380),(766,921139219441970303187357696050),(770,1116972981534376056),(774,1121515068766748853),(775,101167351849095),(776,36573806468974221193379865),(777,1135043461982617780),(779,7708226811946787259663774789345328),(792,139104932503731),(797,1139544311690174673),(802,299612622852158800938116784145),(807,133605830877331),(810,28992077918),(821,14351864145614343323654),(822,14698127502),(823,14499438098204019736582),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,8929061901821495361670),(830,1204366),(831,1139547611231781084),(832,36391713812676230963383885471431262230),(833,3547451),(834,76170370280882236046180384),(835,3252489),(838,3514641),(839,3547409),(841,3252501),(843,3318037),(845,2892057),(846,3514649),(847,3547417),(849,3547421),(851,3318049),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,4125806661722910743014263376384913609589063714),(857,5131994362031248947700329339093024),(858,10884029392041627942946),(859,9334894759099545763974),(860,4722888963654916227154),(862,12953550897),(863,1008906378531954727),(866,12550643862),(867,3547439),(868,3186995),(871,36272091640008663909163026),(872,1121530462936432840),(874,14429937811),(875,85221479514136),(877,3547447),(878,918831641232777354),(879,14429913271),(880,4722789854223926706202),(884,14020088512500852293692),(885,3350845),(886,80273610948709),(888,3121473),(889,871548477895258300936769241117),(890,1445724207043969072),(891,120409141239978),(892,3547457),(893,134703127953589),(894,1117015863359905820),(895,1360122824748253222),(896,14942313105852063088706),(897,80273610948710),(898,1089951383434608754),(899,15052993570294320398402),(900,702641815480746012),(902,963875879145185297),(903,3187019),(904,3187027),(905,1116972981198831736),(906,7627107077052457967525339045756980),(907,76171513983568989845381297),(908,2842967),(909,79171682705455),(910,3514711),(912,8929075414271926919334),(913,8929206034601757237383),(914,139104932888801),(915,3514715),(916,916177787583101432530488442964),(917,80273610948714),(919,116010826260627),(920,3023201),(921,15906513073),(922,6936818045460759527558),(923,11806479192865622130736),(926,62871669594184056575180936),(927,1089990971020722311),(928,1094477526070542490),(929,13577380165529899761712),(930,14905509701243808317480),(931,936828446616674440),(932,100617260679225),(933,16980074653),(934,930969599781064652067789275161),(935,423374103127646240),(936,111526358554691710335696904),(937,13577668408551643340880),(939,864793389546553377),(940,7084198295981418356761),(941,38689463510759173253365792),(942,563003285842886688),(943,1099011914909311159),(945,626472924550667999259517182118),(946,139104597016753),(947,3449203),(948,12282183827),(953,1013428677374484683),(956,122408351372412926619615298),(957,133605763907630),(959,38689574254271261716135983),(960,1794187),(961,11585118278274758623261),(962,837771247530205330),(964,76171514204262965718819000),(965,4722789854223926640666),(967,139104597278924),(968,4722789856972772868128),(969,1139547607540342956),(970,299612622852158800939190583321),(971,28186771550),(972,28455207006),(973,1094477526070378630),(974,842258351731556380),(977,11622025295916583190588),(978,1089990971155439762),(993,80273610948632),(1010,9003105606939157643476),(1011,8929291605748087439565),(1026,106115154387089),(1027,14698029195),(1029,118207634554904),(1031,133605830647955),(1033,76473708765677375947669599),(1035,79171347292193),(1036,4612109392530448465962),(1037,13577366654731286274096),(1039,1008886590141939808),(1041,1135041812513890484),(1042,136355751002207),(1044,1026919683100868776),(1046,4722911475055714828344),(1048,133605831188693),(1050,96718788228419618752167965),(1052,1135006073687965820),(1054,11437373169657520111641),(1058,2089335797133173826439968242941962),(1060,864770299802419233),(1062,12282183815),(1063,9187505493132153921739),(1082,8302012232500166361208),(1104,1089970077414260850),(1156,28455182430),(1157,123154966773809),(1158,4722911475055714762800),(1159,12886081585),(1160,196819561537603),(1161,8966144564247370801302),(1162,125359158403281),(1163,76171514204269013099806900),(1164,118203473354823),(1165,1121521666642092236),(1166,2941231),(1167,136354475090016),(1168,136354475065433),(1170,3449209),(1172,136904567431383),(1173,1117016417009008840),(1174,11806344084876599492625),(1175,38689869460746878073782314),(1176,14020088512500852416604),(1177,2596448045819348736855267885908000),(1178,1693419988130259032),(1179,27717009502),(1180,38690090808156164995727385),(1181,4722911482202540408888),(1182,8929061902373466046630),(1183,4722803383716452892704),(1186,79171683098705),(1187,3481959),(1188,38689869460746878073749542),(1189,9298276038913477541968),(1190,4722911475605470642232),(1191,544999333499224152),(1192,136351656190009),(1193,123159664599129),(1194,599231896087867832412541731028),(1195,299612622962906827622665543697),(1197,1139547610225057937),(1198,125358554357905),(1199,2515288693821595256373964144181282),(1200,11142297321521979711530),(1201,11806479192865622065184),(1202,14698381499),(1203,1441187618644942880),(1204,28723642462),(1205,12282085511),(1206,12986944728738331566097),(1207,1139516821147066461),(1208,11142315338119512449038),(1210,1094477525801844870),(1211,14429593735),(1212,118209782169742),(1213,1121521666641600657),(1214,133605831123122),(1215,139101174423733),(1217,1657391190573965353),(1218,118211527385238),(1219,125898443726877),(1220,12953518253),(1221,837771247731761298),(1222,139104596893867),(1223,14698004619),(1224,4237642543515028428393852107909265964690407458),(1225,778304),(1226,1026944424864342170),(1227,1139547611231568050),(1228,963850593868234838),(1230,3514721),(1231,702640711069343769),(1232,3449143),(1233,309517352092310997363459358749),(1235,3416379),(1236,981864992377716826),(1237,1135026967227105375),(1238,1134987379708313724),(1239,864771402066083904),(1240,837749804301860922),(1241,837755852756664378),(1242,9298010295745849467036),(1243,9298028310144627409052),(1244,1139536065151566024),(1245,15101296841),(1246,1026944424931451089),(1247,1121521666642116753),(1248,139103523578072),(1249,1139536065151606984),(1250,139102986444973),(1251,837748702038147105),(1253,1139536065151590554),(1254,3481903),(1256,1008886590477484128),(1257,837748699420827695),(1258,1396217593001721878),(1259,125359426797777),(1261,1013426478418231360),(1262,981902378725531702),(1263,125908712865887),(1264,125903880405126),(1265,7822338331537795268742),(1266,1761415),(1267,136352327213111),(1269,443211248450728961655387136022),(1271,16980418780),(1272,3449175),(1273,819735405792378934),(1274,616567892599378002565496471720),(1275,837768498281513018),(1276,309517956149306867213540851746),(1277,1544761063621574670),(1278,1026919682631098536),(1279,1139536064883155144),(1280,9150593984536427307062),(1281,3416445),(1282,9150593972441799458873),(1283,1261707),(1284,1532043),(1285,842273195675402294),(1286,963869287847886934),(1287,14315123807345938333762),(1288,16980418748),(1289,1139547611231617208),(1290,869297544769192109),(1291,133606032556210),(1292,16309330098),(1293,120409073827982),(1294,114362498007115),(1296,105562915332160),(1297,10335953035),(1298,102814740168794),(1299,139104060407869),(1300,1116994424628740273),(1301,11142099159290017587238),(1303,1139547611231699122),(1305,14698602643),(1306,14698340499),(1308,1896072624640409638),(1309,16644571265),(1310,16644833409),(1311,76473745663672971553325268),(1312,16912490520),(1313,120960977617035),(1314,1089990963436904531),(1315,1134992872366907451),(1316,837755299443515453),(1318,1612355193964904486),(1320,15369650290),(1321,824241204979908742),(1322,1008869545362612320),(1323,16309330130),(1326,16711983288),(1327,3481969),(1328,136902151209143),(1329,1135030266030686301),(1331,103366643826860),(1332,94905289007684416478355482),(1335,118211795402887),(1336,120409074057386),(1338,981884780365078567),(1340,14831837208),(1341,963817603619823671),(1342,1116998823077920948),(1343,9298010295746184970396),(1344,101167352135857),(1345,15638003879),(1346,102816753819802),(1349,9298140877039728304209),(1350,139101174210617),(1351,15369437304),(1353,2028404386284037923462673126735878),(1354,139104933011634),(1356,13872496542762679066649),(1357,30226318708690562383929350),(1358,3416435),(1359,123314123386407213708361757),(1360,6604510890821396422682),(1364,13651153631026661179442),(1365,19647073922275907494682646),(1366,1008926723457204320),(1367,2973999),(1368,32340979549720044529565710),(1369,1693423836756484184),(1370,53175245572228331539964286925090848782),(1371,309513724207903388917081309210),(1374,120960977617083),(1375,1878064824006098994),(1376,1008908577555210283),(1377,1950085030084952102),(1378,13208332681418425950255),(1379,3121467),(1380,1228935),(1381,13624287371),(1382,13872528070709252653112),(1383,38689205319406831163146266),(1384,73450287285873046319087750),(1386,8928926755895965884507),(1387,20771215915288153484462613428554760226),(1388,11476877451),(1389,105560834596928),(1390,986406529451647123),(1391,11437499272096421175334),(1392,1117027414004408500),(1393,120410617782426),(1394,1228945),(1395,139100838338653),(1396,309521584144417456451582492706),(1397,3481963),(1398,11806208971389616259097),(1399,139104060407989),(1400,76473708765686722736128212),(1401,11585073225236054728730),(1402,3416427),(1403,1103514963975757970),(1404,7121204400513036157064),(1406,648550785223090219),(1407,11806344084876599435281),(1408,1499271),(1409,810742502202146832),(1412,9799065646),(1413,102816283836554),(1414,1139544860908855483),(1415,139104060383445),(1416,1711436585058926652),(1417,5756041752418271895585),(1418,864790096045736000),(1419,7084387452663326171179),(1420,12282110087),(1422,119861129502744),(1423,123709488177302),(1424,1026942225236984008),(1425,1094495120404078731),(1426,1657393389530382384),(1427,3449191),(1430,7084252354570109820987),(1431,136904500322524),(1432,968379483135492160),(1433,114362766647431),(1435,8412710711340798935190),(1436,1139547609419653304),(1437,1121515066820534441),(1438,29922832695026112912244742),(1439,100617260548230),(1440,14429569159),(1442,12953518129),(1443,9298280542513307254996),(1444,15101239507),(1446,123709555400914),(1447,12953493680),(1448,12953493648),(1449,1855553422469234736),(1450,62871522074274662427230342),(1451,7674746360701251584139),(1452,963870385950048399),(1453,864793943195304000),(1454,15101264077),(1455,136354543091917),(1456,292765315551846439),(1457,76472970796834135580672172),(1459,963886330949066886),(1460,73450324125320197769977990),(1461,12986944728738331623441),(1462,1228939),(1464,1094498968963555482),(1466,104575551798932480008347677),(1467,123709823754385),(1468,4612231017210527285304),(1469,4722803383716721393696),(1470,4722789871818260496410),(1471,563003285842837578),(1472,693282995252667918627511648273),(1473,1121520016703504534),(1474,11806479192865420607517),(1475,120409141239986),(1476,1630371791766306890),(1478,2434178864865653283477311055216692),(1479,1657384043413250121),(1480,106115221495953),(1481,11879637126),(1482,118761685434503),(1483,139101174431901),(1484,27918336094),(1485,38690238350587407785787421),(1486,1116992769656299574),(1487,117659959246994),(1488,1099011914372661460),(1489,4722929496601989464156),(1490,4237315833064303522959802078134545244209348674),(1491,819741454247182390),(1492,819690869933482001),(1493,10335993995),(1494,1117010367546597430),(1496,4722789853673566847002),(1497,4722789852024635015190),(1498,38690090763120168722120729),(1499,4464535439940503592992),(1500,118761685926023),(1502,7464236255726741517752486557253666),(1503,1121529913046393045),(1504,12953452601),(1505,1950088878576943126),(1507,1121523865061089449),(1508,9187577552375861928136),(1510,2515308503280075497729613917339700),(1511,1612355193965133894),(1516,1657393389329195085),(1517,128106058154153),(1518,1163287),(1520,15101296729),(1521,9298276039463033012434),(1522,819708462119526429),(1523,12013715603),(1524,1139544311488749772),(1525,1139544312227045589),(1526,4722803383716721328160),(1527,15101239504),(1528,8264848490437457002592),(1529,106115422896285),(1530,12013748371),(1531,9335151509363786260680),(1532,1228827),(1533,118761685827719),(1534,819690869933482013),(1535,7674552679528794251400),(1536,114852675792881974466011165),(1537,75264635309063060177035447),(1538,9664208945),(1539,113643491624268673533354039),(1540,4612109392529710120989),(1542,14161502355),(1545,563008783602286640),(1546,139104597278929),(1547,13624262795),(1548,673497714993779046120530518030),(1549,123617277192009961460531234),(1552,563008784273490000),(1553,76472970675220451356410024),(1554,119861331779735),(1555,123708816728209),(1556,11544125583),(1558,851282596369686674),(1559,4929066279031579845472555744329754),(1560,9335119967121279770802),(1561,9335043405927614472370),(1562,309521583849251543470790049826),(1563,981886983818403975),(1564,139103322112205),(1565,145657470096019569166547312004427082432546),(1566,133603012305043),(1567,1139540462862344379),(1568,846849518089057878094811643976),(1569,12953452605),(1570,12952510513),(1571,66499000581471836478521478),(1572,8929070911221921120426),(1573,12952477745),(1575,106115489988665),(1576,4612109392530448449568),(1578,106115221487760),(1579,1261591),(1580,221207),(1581,12953518141),(1582,9335174022963339559112),(1583,38689094508320405579890717),(1584,9335169527061367455956),(1585,118211594018951),(1586,1026944424931295389),(1587,1139536064882999453),(1588,136354476007629),(1589,9335169527061367455961),(1590,9150454358104572559533),(1591,8929206035155875692742),(1592,174245177351909002993616636807084042108960),(1593,1139544311555875029),(1594,1094478076094881946),(1596,11879669898),(1597,1094495670428213395),(1598,96718788228419618550841369),(1599,120410617757883),(1600,819754099772031030),(1601,15101296785),(1602,9150593985088197378198),(1603,118207567044679),(1604,1630361895557636173),(1605,85768416903201),(1606,1139513522008572042),(1607,1089975025887764626),(1608,8929066404872709161106),(1609,15200693613226860347424),(1610,8929215044004330766538),(1611,101167351947411),(1612,846779546229678251),(1613,139104932790485),(1614,517282369375258673271751436169384236122146),(1615,1657391190574424112),(1616,1089990971021205705),(1619,1139540463198052540),(1620,14832722075),(1622,8929061901822569136274),(1623,136905572950073),(1625,96718788498638895130804256),(1626,123617129618052973334986786),(1628,68916778546300497022845068),(1629,1139547609687875765),(1630,74960116241692341310070841),(1631,1612416766616059942),(1632,133605831155925),(1633,981904030141407378),(1635,103366643605651),(1636,76473745663674071132086487),(1637,120960977551507),(1638,1094478076094898330),(1640,12550643854),(1641,13097638680886774136866),(1642,1261713),(1643,1187867),(1644,810742502202245148),(1645,120411087610010),(1646,136904768422005),(1647,1089992070801309901),(1648,119311374540951),(1649,1139547611231699154),(1650,8265136760399987286172),(1651,1139540462795194525),(1652,1026942225639629000),(1653,297140974714950986839901093940),(1654,1094478076094881962),(1656,15089887047994768236578),(1657,842273196279382070),(1658,106114483200145),(1659,1094478076094660755),(1660,106115221594269),(1661,7121294492848293650486),(1662,1121529913046163637),(1663,103366643761299),(1664,117659959222411),(1665,66498447057536491931697290),(1666,76169041687463665823301664),(1667,94905289007702009469853725),(1668,73147133372170714242826386),(1669,37782879880552540019073050),(1670,950361788171845811),(1671,139104597409853),(1672,12617998490),(1673,8966144560948835467414),(1674,316932297130984129881297854486),(1676,8265109701964690702432),(1677,139102919409821),(1678,98416425255046),(1679,8966135548799832473746),(1680,114852675792886373519163437),(1681,1094498968963571890),(1682,1094498968963571893),(1683,3367548648892260790728930442054176270729756678),(1684,73450582456316567458594962),(1685,981902926401323098),(1687,106115489996969),(1688,1581151),(1689,100615448510550),(1690,106115489955984),(1691,13577348633185682464815),(1694,118209782104209),(1695,11585118260682304167978),(1696,136904500281439),(1697,616563056637867658760640667790),(1698,1026944424931426461),(1699,8412728726838685819080),(1700,4783645972654636619433760449874160146444328970),(1701,12349530259),(1702,139104932888671),(1703,1135026959979126877),(1704,102816753819818),(1705,76473487157030168680571050),(1706,995415378779332754),(1707,139104597016748),(1708,15906472107),(1710,1134992874514653275),(1711,1008891537675518010),(1712,837755299107913761),(1714,614062390369869467383799414840),(1715,8264979100320718872634),(1717,14429692051),(1718,1013422628717961364),(1719,968374534997622918),(1720,9187505475537685807239),(1724,14429905038),(1725,14429905050),(1728,12617998475),(1729,9298172442927037055132),(1730,1139547611231781052),(1731,819718361281486902),(1732,53199082445646305766228104),(1733,12148154512),(1734,6715263390865646919705),(1735,106115422945461),(1738,120406858768467),(1739,15100223569),(1740,106115422920874),(1741,1135030815786868892),(1742,136902151110825),(1743,1026944424327389329),(1744,136905573728423),(1745,12987070831177366765585),(1746,9298276039463032750258),(1747,1139516821147680944),(1748,1896078671618916402),(1749,990912328639144093),(1750,9335174022963675103432),(1751,13577380167729191649328),(1752,13355929156955920621615),(1753,1121502422369714342),(1754,3579091724402445123609),(1755,1116994968142667834),(1757,37783396502000237560561704),(1758,828762946549137542),(1759,136354475982937),(1764,123159664476249),(1765,1089994262777110615),(1768,1121502422503882858),(1769,7121262966551994310710),(1770,1026944424796725402),(1771,1026944424864325847),(1772,1026944424528707788),(1773,68917073707745064103805096),(1776,13208386729564038815782),(1779,74055635513298410416554126),(1780,8929061902373466046632),(1781,136903225057464),(1782,12282208403),(1783,7084252339176946802713),(1785,15100256337),(1786,138555109113961),(1788,14020088504802660024349),(1789,12952510521),(1792,16643866729),(1793,1116991675178483832),(1794,100615649910926),(1795,846818694760842776950768074774),(1796,846824135148410040490903928854),(1797,517250467903359840428736478162111164645410),(1798,1026919682966642856),(1799,134156727574675),(1800,13651113095330339184727),(1802,76171477310752275358351477),(1803,124806650757288),(1807,8929206002164486258781),(1808,9150404784419448447030),(1809,13872528070710125191224),(1811,108203104088588605979025455),(1812,842270998262898835),(1815,103367622207080622914215958),(1816,846779546565165203),(1818,4612231017210527318076),(1819,11437499272096421175318),(1820,1139513522210095258),(1821,100615448510488),(1823,136904298914000),(1825,98967590600728),(1826,247607957310063223079140941863),(1827,98967590600810),(1830,1139547611231748280),(1831,1139516821147631786),(1833,837769589873303595),(1834,67707889381477186628796509),(1835,1008905284121591904),(1836,1008892084880678929),(1837,1008892088102420513),(1838,47153494062834282639663137),(1839,564555065922452715531917860897),(1840,85771571437601),(1841,66498447197157976588845200),(1842,4464548966684519170080),(1843,113648177466575609580175416),(1845,98967590600806),(1847,4722789847626051567654),(1848,1116992771199459367),(1850,8264974609920868843616),(1851,10335936647),(1852,11806492703664571277344),(1853,11437247068317056942099),(1854,1116994970222714923),(1855,16711983320),(1856,58277807644711),(1857,11142653108091565236238),(1858,96723363592932890121797680),(1859,1441187618913452080),(1860,13356005718149585920047),(1861,106115489964177),(1862,12617998493),(1863,9335169500120178032760),(1864,6863017558368784269427),(1865,123315045737123898500644930),(1867,12550643857),(1868,139104597057717),(1869,411078048925814595148352666896638757109794),(1870,13208413748962376736815),(1871,1008923970047057953),(1872,1914089222441812010),(1874,10537279627),(1875,12953542813),(1876,563008783870836778),(1877,15101264017),(1878,8412728726288996737169),(1879,1026944424595398801),(1880,203543699298603833271004418297796624095009789440016390),(1883,106115422855313),(1884,963817603619627037),(1885,102816753819805),(1886,8966135553199758000274),(1887,7896075762190894997590),(1888,1121529912375124149),(1889,136902151151773),(1890,981883686357368922),(1891,1026944424595849361),(1892,103916332564659),(1893,16617317549041412627748213487919570978),(1898,1139547611231649980),(1899,38689869402176441069002778),(1900,1139531664621772981),(1901,1693419988130259000),(1902,38689205319406831364472861),(1904,136902151209141),(1905,4612109392530448441376),(1906,896375582583995310105178890287),(1908,963817602948653095),(1909,11437661425872195174447),(1910,114852675792873176225456179),(1911,6641602578040792817697),(1913,139101174341777),(1914,9335174032306503590034),(1918,76171477072064794515128476),(1919,1135024762163830873),(1920,136902151053457),(1921,56081603305559),(1922,1121521666642018508),(1923,1121521666642124957),(1924,1121521666641600607),(1925,1121521666642018461),(1927,103366643761309),(1929,626472924476817994559859818664),(1930,9298276039463033053394),(1932,1135009369000632363),(1934,76473745663672971553079447),(1935,130304007536784),(1939,13577366647034033340433),(1942,4722929496601922355292),(1946,1286283),(1947,963872581348958266),(1949,963856088674541596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209423a88130b29 0xe5c5fd42038406 0x64c1728a5c87f3 0x29a442b42e58332) (w 0x8a23ac8690fd2 0x22c4698890f1346 0xed43d6815d0072 0x246c4d587f107e2)) (q (w 0x22ec6a68f0719d2 0x130c25e803913be 0x87c2a8854f14f2 0x34c417243b58406) (w 0x130c2a782a3087a 0xed4101821f0aa2 0x80c20486448407 0x90c37a8afe876b))) (q (q (w 0x275a1f8c2030812 0x1574101821f1062 0x23bc1da88e289c3 0x27aa270c16909c2) (w 0x1e8406a85e30656 0x244c230846d133e 0x1ecc3de89d718ca 0x106420e82a30f4e)) (q (w 0x23d22cac203043e 0x13842ca45e3876a 0x23fa270c9930aba 0x1d6c6fa83f106c6) (w 0x25444cf84890486 0x107420482a30ca6 0x31944c98203043e 0x106420484e11296)))) (q (q (q (w 0x29e4101821f09da 0x29e44cf879486c7 0x10246988023180a 0x10744e088e30a4e) (w 0x23bc101821f0a92 0x87c2a483631382 0x178c47f43638406 0x90c3ad8df507e2)) (q (w 0x254410184090ca6 0xed2244c1690546 0x238c3d987d702d2 0x153425b81b310ea) (w 0x87c101841d082a 0x2c721b1c99306c6 0x11a44e043b587e2 0xed4460851f0f1e))) (q (q (w 0xa8c4ee8415057e 0x275c20e87ad1176 0x80c01c821f13be 0xe41b188bf1326) (w 0x80c204895686c7 0x13860d989c0876b 0x12f473f846d1791 0xaf419587be8b2b)) (q (w 0x1d8437c892d06be 0x80c2048653164a 0x106425345e38486 0x12f473f84a793ae) (w 0x19161018363043e 0x268a37acf09043d 0x5623adc24302c6 0x264a3b0c67d01e6))))) (q (q (q (q (w 0x1eb445d88b10eb6 0x1fc4101821f083a 0xe41b189df0dea 0x36b446046f58c8a) (w 0xd8c32289df0dea 0x87c01c84150832 0x259443e40398406 0x1f72322c31106c7)) (q (w 0x1bd63dc88fd07e2 0x2c9418c82430f51 0x1df45018a5f0c7a 0x194c2f486210eee) (w 0x1d6e2d182030812 0x1d6c3dd83f10fbd 0xdb23adc2a312a2 0x10c23bbc36f1dfa))) (q (q (w 0x80c10f84150366 0xed442544318072 0x32c45088e30aaa 0x23bc43288e70f66) (w 0x15a40c9856f032e 0x87c20e84310332 0xed601c82030546 0x145421e83af0065)) (q (w 0x87c25e8e7f0406 0x87c1da84bd0a9a 0x300432240338072 0xed62d186531622) (w 0x297c592823b1095 0x23cc3fc83b50f1a 0x10744de88e70f66 0x87c27685150a2e)))) (q (q (q (w 0xed601c82030812 0x87c20c81e70ef5 0x11dc44044318406 0x87c20e86f50eb6) (w 0xa8c01981a30406 0x58c2f14645857e 0x2ada2f1c79f0f7e 0xfc44cf87a90862)) (q (w 0x139c08181150bc6 0x80c10f841d087e 0x1ecc1f887d68863 0x107420a8431070e) (w 0x10c6101821f0832 0x10c43db84890fb5 0x80c10f841d057e 0x1f1a218c3b50072))) (q (q (w 0x10c443487a707e2 0xa8c698802312a2 0x10c6101821f083a 0x34c401189e707e1) (w 0x23fc3dd85e38fbe 0x1074151843110da 0x1bd2218c203043e 0x19144a88db708ee)) (q (w 0x68c101821f083a 0x21a223bc2a30066 0x11dc37a8bad0eb6 0xa8c698802312a2) (w 0x80c10f841d0066 0x178c43640238862 0x8c3dd88ff0546 0x8e101821f083a)))))) (q (q (q (q (q (w 0x87c20e84890f79 0x1f844c980230406 0xfdc27440238046 0xed401c80230252) (w 0xa944eb40238406 0x105401189ef0f1e 0x8e101821f076a 0x27d2019c2bd07e1)) (q (w 0x6640c9856f0ad6 0xa8c2a4851113ae 0x87c1a980230072 0xcc3eb42a58406) (w 0x219447387b311e6 0xa8c20e82a51a82 0x264c10f80230406 0x105420c8c5c8067))) (q (q (w 0x145401189ef0406 0x8e0198039043e 0x56a019c1251445 0x80e0768039810a) (w 0x114a10fce7f11dd 0x57c3f542a3933e 0x8c49b42a58f92 0xfc64f38858876b)) (q (w 0x21bc4348d0b0fd1 0xac01384968863 0x114e6228b108057 0x11de3db816b0fb5) (w 0x1fca244c02318a1 0x1f6a2f1c7d102be 0x2dea322c89702da 0x2c92329c0230cca)))) (q (q (q (w 0x3b468e445388a6 0x8c5508c2e8deb 0x1f4c0b487b08eb7 0x69c173477b902e) (w 0x1e44f142e78046 0xc8c084875a8efb 0x1e3621085508eb7 0x1e123cac0790e55)) (q (w 0x39fc3684785817e 0xb8c59d8d9c8da3 0x205e32f89069027 0x34f2412c02317d9) (w 0x33d4735484b9bda 0x1f5a429cec31e02 0xdec672485585a2 0x1dec424888e9113))) (q (q (w 0x244e32f88fe9093 0x23e2491c65f119d 0x12ec4e149278cbe 0x24de4a88360925b) (w 0x250601186650a85 0x58c3e180330f3d 0x288c4cf403382be 0xcc3df8709024a)) (q (w 0x56403e82a28067 0xce36a803301da 0x39e240bc659102d 0x1bc473c49438656) (w 0x1ed40d387a68de3 0x13ee23084fa9297 0x21e24abc9751615 0x3a943e147578eae))))) (q (q (q (q (w 0x1bc63788b1092b3 0x25ce32c86671139 0xdb41b58b511451 0x264e57687e09303) (w 0x266e332865911bd 0x1e5a4d1c46d0da1 0x8c29b47978046 0x26960118bb68a6f)) (q (w 0x31b24c3c9870ff1 0x26ae19c8d570eca 0x2df24e4c3b50e59 0x385c78949cf8046) (w 0x32635180c893b3 0xb5e16b8ac70f05 0x1202351c0231265 0x8c2a344818046))) (q (q (w 0x150e01185428a8f 0x13623c1c02312d9 0x8c26b44d98046 0x1516011854489af) (w 0x12122a0c0230a81 0x8c24344858046 0x120e0118482890f 0x302226dc02309b5)) (q (w 0x8c5bd49338046 0x27760118b6a92db 0x2eca4efc02316f1 0x8c5da49e78046) (w 0x24ee011893a93d3 0x2e6232ac0230ca9 0x8c4b449eb8046 0x1e66011879892d3)))) (q (q (q (w 0x1fa4f6c0231761 0x8c620407f8046 0x24fe011893e93eb 0x2dd240cc0231031) (w 0x8c6104a1f8046 0x252601189489453 0x36d235cc0230d71 0x8c62f4a2d8046)) (q (w 0x253e011894e9463 0x38d251bc0231745 0x8c3704a4b8046 0x293e0118c2e8dc3) (w 0x242252cc0231cc9 0x8c75449098046 0x165e011859694b7 0x304a3bfc0230efd))) (q (q (w 0x8c7714a658046 0x1e46011879094d7 0x24ba536c0231db9 0x8c737492f8046) (w 0x16be01185ae94e7 0x1e2a53bc023159d 0x8c3a7478b8046 0x29e60118ed68e9f)) (q (w 0x6c2543c02318e1 0x8c17941b18046 0x20b6011882c85e7 0x3592544c0231e59) (w 0x8c3794a918046 0x2536011894c8de7 0xd4254bc0231735 0x8c00643518046))))))) (q (q (q (q (q (q (w 0x1860118060801b 0x46229fc0230a7d 0x8c17b41198046 0x2436011890c85ef) (w 0x1aca340c0230d01 0x3b0c45040238046 0x1836170860c8d67 0x11ba550c71d0909)) (q (w 0x27ec242426384c6 0x88a4fdc0df034e 0x225c3f688710646 0xc8c43f4aa3913a) (w 0x196441c4aa58ff6 0x2ade17182e1154f 0x1c8a55cc3351891 0x39c3824abb804e))) (q (q (w 0x2b1e23d815901da 0x2b3e20c859513ad 0x366c601841f16ad 0x15141ef85c8883f) (w 0xf7e205872d0eaa 0x1f72078c0f11729 0x6f41124ad382da 0x8960e2858e837b)) (q (w 0x2ad20dec1bd1d35 0x1c122c7c6f90d8e 0x150255ac07d00f2 0x2726330849f1392) (w 0x3a943dc816b0fb9 0xb1441688f695f7 0x1aca582c66515ff 0x2c144818f011d16)))) (q (q (q (w 0x22f46e5886b0fba 0x2282359c539158e 0xd141a0813f15f2 0x3ac01086b315f3) (w 0x226455a870502ae 0x1f740b587b915a6 0x2f466a46b395f6 0x1f740b587b90d66)) (q (w 0x1ffc0b087dc817b 0x91c45040bd817a 0x43c55a81588d67 0x1ee43ff8ad382aa) (w 0x2f43ee816b02c2 0x33e4359836e817b 0xd940a246b399ea 0x8c41134095812a))) (q (q (w 0x93c14f86ab1c8a 0x19544f389cd0db6 0xcdc44186591212 0xd2445089050372) (w 0x21ac04a836d169e 0x2ad442880b701ca 0x22ac4748071029e 0xacc06a8cf5105e)) (q (w 0x109c07f40b78d66 0x16342c584830076 0x253434e871d04aa 0x9dc32f896913ce) (w 0x2be44818a7d094a 0x3ac0108d7110d6 0x233438288830022 0x19b433e8cd1117a))))) (q (q (q (q (w 0xacc05b8157158e 0x1a4c56980d50d66 0x3a943528cf50d0e 0x2f41a988eb02e6) (w 0xee04381310fba 0xed449d87871c15 0xd1445080b78372 0x22ac67c836b0622)) (q (w 0x2dc17440ff905e 0x20bc45583110682 0x240c3ee886b058a 0x21ac16280ff1302) (w 0x197c632839b001a 0x3c2c4818527120a 0xec2a784ed11d6 0x126c05e88db0fba))) (q (q (w 0x53c3918704816f 0xa440878111022a 0x2b1c0d984b707da 0x2dc48a80bd11b6) (w 0x2c3c48240ff91d6 0x1d542e48bbd0b42 0x27a41da893b04fa 0x1144006886b058a)) (q (w 0x22ac48184c70cbe 0x102424d87dd105e 0x214411d80b7076e 0x3fc45e803b0f72) (w 0x2f426a88da8077 0xee01d88eb016e 0xec05bcd450a99 0xee05e88db11d6)))) (q (q (q (w 0x1964481895b1209 0x2f446d88eb0cbe 0x3457f886a81ff 0x350c24d87dd1206) (w 0x20420e8eab1906 0x2f446d88eb01fe 0xec3ff815d0f72 0x1ec5ff403b8fba)) (q (w 0x5ce50189ea81ff 0x2142343c6f90ca9 0x1a4e01d88990472 0x199c2d083b516a5) (w 0x1534204891b18d6 0x309c47585270a9e 0x5a43dc80bd11b6 0x22643ee815f0ffe))) (q (q (w 0x299447e46a58076 0x2f446d854f0812 0xc4474688828d57 0x240c168835b0e6e) (w 0x1aac2908d9f1e16 0x241432e83b50dde 0x57c3ff88eb0d4a 0x22643ee81690f72)) (q (w 0x1a4c05e88db0076 0x2f60f389ec8077 0x8a349c68706b5 0x10cc44640238cc6) (w 0x99e1338e288cc7 0x284a352cca9080d 0x273a355cf1d1992 0xa2c32546b3885a)))))) (q (q (q (q (q (w 0x2ad6114807e8e47 0x2b1e3328667111d 0x2b4e563866713b5 0x2b1a57ccd511891) (w 0x326c5694afb8aa2 0x2bee57d8a3b12e6 0x2bec51d84c3158d 0x199c449838695ff)) (q (w 0x2c141c181aa960b 0x28ec56384c115a6 0x25ce57f8afb12e6 0x13360fa805f0999) (w 0x28ee3e580df10b1 0x7fe10281ff05f9 0x153a1f8c95107e1 0x149c2a64ac79b3e))) (q (q (w 0x26e63c689b895a7 0x324a0f9c4cd03e5 0x49408d44cd876a 0x21fc2d788568237) (w 0x10b426b4afb9d06 0x1a1e343835c95ff 0x223a582cd011755 0x1d52583ce610ef6)) (q (w 0x2c6e2e58b0f876a 0x1d6a349c3110d25 0x1c74243475b89fa 0x2c760b9863c890f) (w 0x133219ec33d0b69 0x29840fc45b58472 0x2afe55f89ea83f3 0x2c42594c9730f21)))) (q (q (q (w 0x19641b6831102e6 0x2cac1168a649657 0x10844e188c11176 0x2cae45b84ed0812) (w 0x1f3a59ac15d0f9d 0x2cee17a87f102c2 0x288c0288807083d 0x352c4db89990526)) (q (w 0x3458c8a6105ba 0x230432c8b3b1166 0x22dc0d182f5071e 0x1024228836685eb) (w 0x366c49583870f32 0x197c45b889f102a 0xd9e4608b5f117e 0xefc4cc807d0139))) (q (q (w 0x24544e181210436 0x26e43258e391b02 0x9dc45b83670c92 0xa3c1428b4f045a) (w 0xccc4b2836b05c2 0x44c04a421b85ea 0xa345a7821b19a2 0x25617a833306d6)) (q (w 0x22cc0b08ebb0fe1 0xccc1b587cf012a 0x178445e409585ea 0x153424d846913be) (w 0x2940608d9f1656 0x1f468e806f1332 0x22dc0ab81551446 0x230445f81d50566))))) (q (q (q (q (w 0x22cc6ce8b5f0672 0xdb419b87f102c2 0x2834123836f0f9e 0x86e17a8eb7012a) (w 0x1bc4cc807d0135 0x2d7c10d81250242 0x1fc43e781611166 0xdb41b7833703aa)) (q (w 0x25450682471b3a 0x222a04ac2f51d6e 0x1a4a10dc0951d72 0x8e44cc8cc712a2) (w 0x210c03e8d331236 0x288c3628c271d5e 0x2e44b988b719a2 0x86c3f880951116))) (q (q (w 0x1fc404a80b90226 0x2544458e9f0436 0x44c73b8cd0812b 0x22fc32f800c8437) (w 0x222c10d81a314c2 0x1f3c0ae87f102d2 0x183a17ac0950f5a 0x56417a8ebf05b6)) (q (w 0x1fc410d81a31a66 0x1f3c0b4815d1116 0x86e04a87ad0006 0x1fc46f68f351331) (w 0x2543d687cf02ba 0x2cd43f842f58436 0x57478787f086cf 0x22dc17087cf1c1a)))) (q (q (q (w 0xbd40d180950f5a 0xe3e1b6836b039e 0xe3e1c782f514f9 0x45c0aa80d101e5) (w 0x1eb41c78b350fe2 0xbd40d1821b012a 0x45c19b8366822f 0x2543d682f50346)) (q (w 0x25604a87ad0e1a 0x32e208bc4f30a85 0xcd4506421b812e 0x2bac3cc42f58666) (w 0x168c32c8b1c86cf 0xa601481b6871f 0x6de5c882f506d5 0x2543e78bdd1a29))) (q (q (w 0x150e36d8654883f 0x196427e80c90ca9 0x183e19c88c08193 0x6e445887cf0192) (w 0x40c09487f10622 0x55c668836b18aa 0x22d40db87ad00ea 0x1c4421889f102a)) (q (w 0x222c11c841e8193 0x68c03880c912e6 0x326421885d034e 0x2544458a7b0809) (w 0x6dc421885d034e 0xdaa0dbc0c90346 0x16bc4b986590c1e 0x3240db87ad0476)))))))) (q (q (q (q (q (q (q (w 0x22e4421885d0346 0x6de20985448193 0xacc202c6670b69 0x25442180c9083f) (w 0x29f41478e988c1f 0x222c06481a30672 0x361457c46938c1e 0xdb4386c209042a)) (q (w 0x1a4c17182e1141a 0x68c307888b0672 0x150c14d460f8192 0x210c35e8a728a87) (w 0x1a4e30788c10cb2 0x1af64218ee910b9 0x9342a146938d26 0x324159885d060e))) (q (q (w 0x68c30788c10cb2 0x150e34981db0d7a 0x126c4a984b30309 0x1e5c5938925105a) (w 0x22e432c879914be 0x183c46082b31086 0xd9417a8d9d117e 0x3240d185430f9e)) (q (w 0x6142da888a830b 0xacc30788c10cb2 0x32604a88430192 0x17220c2c0ad0ce5) (w 0x68e20981b712de 0x3c9a17ac1950f25 0xb1449d45438486 0x1a4e1da87748c1f)))) (q (q (q (w 0x118426f80c50891 0x1e4e27988248d7b 0x274a3d6c1730c81 0x1f3e114822b15fa) (w 0x22521e4c3d50791 0x2b3443343d5979e 0x38323f8c86d0cbe 0x20561b6836b039e)) (q (w 0x210e32d85071049 0xd4c0b183171651 0x22c61f6814690bb 0x28da3d6c3190f59) (w 0x1a940ab48b78bd2 0x3384460c54f117f 0x23024a9c1590aa2 0x15440ac8953091a))) (q (q (w 0x254e4c489729183 0x9221b3c3670b3d 0x1952124c18b0312 0xba41b4496f9786) (w 0x262612b89ec86d3 0x28de3cf82c50f75 0xb74530871706dd 0x18f422e85f88e2f)) (q (w 0xed43c383190f5a 0xf41db809e94f7 0x79c53943b7870e 0x1ba566c88311fa) (w 0x1be05180a5009e 0xdac0e7828f1141 0x2a1440a4afd86da 0x44c19f830b172e))))) (q (q (q (q (w 0x147c6cf8d34867f 0x2ca615e829e963b 0x2cae0ab830106d5 0x1d3a52aca5511ad) (w 0x117c3154b358622 0x2d0e250879e9677 0x27c44b68d950905 0x8e45924b4b8f2e)) (q (w 0x14e1f3805296a7 0x27e04f820d03e9 0x8364eb84d51935 0xcf2331c6631115) (w 0x3ac06e433d8a46 0x233403288ca96af 0x2d5e5048b5680cb 0x10e25b2c97312d1))) (q (q (w 0x10e64b9888f04ea 0x192550caa116c9 0x2142032c5d7085a 0x2dae01d88990e9e) (w 0x18ac5b7c4630899 0x130459c47a58f4a 0xc0968c469673 0x1f8411c8dae825b)) (q (w 0x322c4234b738fb6 0x1a8e33086a2908f 0x3c2a5bace7f1d8d 0xe941124b7993ae) (w 0x72c54289fc844b 0xe741d085c493fb 0x128406f8484873b 0x298419c8716950b)))) (q (q (q (w 0x2dee48d862e8e2f 0xdba1e6c48d0799 0xb400682dd1726 0x29841318720805b) (w 0x18541b78247048a 0x2362131cdb305ba 0x123643c83110446 0x1d92131c2630019)) (q (w 0x9d43d14b7d8bfe 0x9340d8848d11be 0x6c600683111b66 0x5cc31f84ed07fd) (w 0x221c3bf890082e7 0x39342f381b102e6 0xc4439081d30c52 0x29841b78c551026))) (q (q (w 0xb46d9824d04c6 0x1fc00682dd14ba 0x5ce108846e805b 0xa1c30a836f0392) (w 0xb7415682af14c2 0x3152016c02d001a 0x5ca0d8c36f0392 0x29841b78805050e)) (q (w 0xdba0b9c2dd0c2a 0x380a0e4c2dd1502 0x25fc77982638cbe 0x722237c817100a) (w 0x5ce016846f02e6 0x39320e4c2db0362 0x6440e4893d17b6 0x13045bc41c985b6)))))) (q (q (q (q (q (w 0x266c40989b708df 0x64c0c8802d0392 0x2e8449e41c985b6 0x153c1c9892d0c86) (w 0x12361b589c113ae 0x16e42468beb1279 0x205c36f8b5f0362 0x64c16d81c9147a)) (q (w 0x5cc0168191031e 0x23041ca86048363 0x14544e18ae10c9e 0x27143b2855d0a92) (w 0x3a3c701836d1382 0x28f44bf865f11de 0xb60d8802d102e 0xb740d8817318a9))) (q (q (w 0x182c74c402d805a 0x6c632c890482e7 0x3440b833903f1 0x2d5c157400d805a) (w 0xb438b800c8393 0x5ac71d8ac8801b 0x331a016c0030f56 0x285a0fcc2670416)) (q (w 0x1d0410589fd1c2e 0xabe14581cb04d2 0x2413381f903e9 0xac41578ccc83f3) (w 0x1e6a133c269055a 0x3af20fcc00503f2 0xbb2157c2690252 0x7e415780f10c4a)))) (q (q (q (w 0xa3c15881cb04ce 0x72e13482ad0bbe 0x340e5812502f9 0x1574158826703f2) (w 0x2b643a041cb84d2 0x2b42133c74102fe 0x3bc13381250252 0x72c0fc826901d6)) (q (w 0x2264268888c8397 0x7e644b88951116 0x354a133cb571591 0x127c49a4269832a) (w 0x356413485b8855b 0x7260e482aa84d3 0x2552096c12d1b79 0x15341c9846907d6))) (q (q (w 0xabe663815a8557 0x1caa16dc1610fb5 0x12dc43a42dd900e 0xe56092879c85db) (w 0x1bca246c38117d1 0x1407446058cb6 0x182e36b8e3a81d3 0x39e236bc65d1965)) (q (w 0x2adc4b946df8cce 0x1c5e293854e8de7 0x45a0dbc665036d 0xfbc3f341178cb6) (w 0x16561be859487df 0x1d32333c6671285 0x19941ef47218cae 0xece00483b287bf))))) (q (q (q (q (w 0x182378c6590de1 0x844386474192e6 0x9a613485b68e1b 0x2a5a2dbc6591511) (w 0x197c486474d8cb6 0xede0c983b68f37 0x2de2214c3750851 0x199408c479d90ca)) (q (w 0xbde33482f68233 0xb4a179c65f05e5 0xf3475542d38cbe 0x2042038159005e) (w 0x25cc1af47a3883a 0xbc1e647e786a6 0x1bce3798816879b 0x22da402c65f1059))) (q (q (w 0x19743d6482d8cae 0xb6616c85f28cbb 0xfaa08cc6150231 0x185417943eb8a92) (w 0x17ce1758a1485e7 0x1fd23d6c3211a41 0x4a44ca48758212 0xce45088c22916f)) (q (w 0x52e027814a921b 0x221249ac65f1001 0x6740e4493d8cbe 0x255632c88029287) (w 0x24fc77f88431e75 0x265649f887892ff 0x2afc54e80651489 0x3bfc27987d080cb)))) (q (q (q (w 0x11c42a385450942 0x1f2416888848a8b 0x111413685e493fb 0x285e27985b6888b) (w 0x86676a82190cfd 0x221a33fc2bf0dad 0x291652387eb0656 0x61c67882cd06c1)) (q (w 0x291e0d687010e0e 0x26ba197c27f065d 0x29866f68a2108f6 0x10743d18d471d55) (w 0xe242bd4a819b36 0x69c03885c3080e 0x15ee20482e712c2 0x5943f6802d14c1))) (q (q (w 0x2412016c88f0f56 0x3406441659c3e 0x119c4d140b98172 0x1806300838688cf) (w 0x3ab24d1cc050f21 0x29866138dd90366 0x226a16bc25705ad 0x1d0e4b988950e86)) (q (w 0x270a544c1970e49 0x1fe44e14a979126 0x2a2453e4ab78a4e 0x2b460068195068e) (w 0xf6123803d00dd 0x1e2a037c5ff03ad 0xd2453e41d783ce 0xaf44464ad9801a))))))) (q (q (q (q (q (q (w 0xa3c56c4b798fa2 0x2e4611c85c89717 0x1fb20f6c1ed0aed 0xb1416887e9001a) (w 0x1c8e14787228aef 0x10b42198719143d 0x287e0af87de8e33 0x363a5c9c5770f7d)) (q (w 0x28ac3384b9985c2 0x8be15a82bb045e 0x172a515c0e11cf5 0xea61d483ab0ea2) (w 0x1bc73f828b13b1 0xb52037ced51426 0xa5c39b428b8a52 0xed43bf8a730dde))) (q (q (w 0x1f2a16ac31903ce 0xeae3df87d302ce 0x21fa3a8c15f0fe9 0x21a24ecc8810aaa) (w 0x79c4b04b9b9b0e 0x2e8e632854e9743 0xa7a037c21900dd 0x1cec65a894d08f2)) (q (w 0x1e644a385790ab2 0x389a10cc6550db6 0xccc63a44798b02 0x2ebe1998cec8ab3) (w 0x2ec63708e450f15 0x2ece08a8e770cd9 0x99e65682670561 0x2ed60068b19135d)))) (q (q (q (w 0x93405e81030071 0x2c925dbc0eb0562 0x6745db4bbb921e 0x20fc48781e714e6) (w 0x3444b887112e6 0x213241fc00d135e 0x2ed441f89af0252 0x2ccc1334bb7801a)) (q (w 0x223c44e878f082a 0x13b429984fd0786 0x44c35984db0fda 0x25cc075884d0206) (w 0x2264445888d085a 0x1ae42f3800d0396 0x15545db888d085a 0x22645b28727112a))) (q (q (w 0x20fc4d789730396 0x3444b888b176a 0x27e63c809e84cf 0x23144748e111169) (w 0x27aa26dc5670ac2 0x206c47e406580ca 0x206e47b8903120a 0x1f4a41fcc050999)) (q (w 0x29ac46f484d8c22 0x1c7424148b590f2 0x344b98654918b 0x2ed60b6860a9667) (w 0x2ede188830b1489 0x7025dccf151771 0x70616482cf0c36 0x2f1607280eb0e11))))) (q (q (q (q (w 0x1cb42a085bd1059 0x32d43f44bcb876a 0x291419087ed001a 0x18cc3f187f70fd6) (w 0x2f4e4ef880097a3 0x2aa414e80af0869 0x19e4006827b0fd2 0x299460d82010fda)) (q (w 0x1d9c3948557071e 0x163432a87970db6 0xed43ba861f1c46 0x1de450787390e22) (w 0x127c256853b1d26 0x13fc2818b9317a6 0x1fbc3f187f71aba 0x20042f486330cbe))) (q (q (w 0x9ec2f640af8fea 0x187c711858d186a 0x9ee2d685e90cbe 0x9fc5e882ef0661) (w 0x1c04375827b0382 0x1d9c2d685ab0e0e 0x292c41687550f0e 0x1f8c3fb83b50f2e)) (q (w 0x17a42db865f0fde 0xed45e5839e8383 0x197c3fa80af0dfa 0x1882057c8010bd2) (w 0x1a4c2f4865f1726 0x1efa13dc8010cbe 0x12ac3df43318966 0xed43ba83310382)))) (q (q (q (w 0x706400865f04f6 0x20045c98be113bd 0x2be0e084ed015e 0x1c4a0e0c22d1741) (w 0x54213dc0ed01ce 0x43c38941518222 0x5ac00743318222 0xe7e07380ed1016)) (q (w 0x10d64d68a6b135d 0x189a255cf0311ad 0x12b62a68d8308da 0x21843e9893911b9) (w 0x13fe32d87928967 0x173c281c77114f5 0x34fc2cd881919e2 0x1a0c4848aeb0b46))) (q (q (w 0x14ee18c838f0caa 0x171a281ccf10a05 0x206429d85cf171a 0x2bac52f8d3f0b36) (w 0x117432a86831212 0x19741ed8319071e 0xe9461d453b8b46 0x171c15d83db0a76)) (q (w 0x242452f873714ca 0xe3c22e86550df2 0x14ee2d1865d0632 0x14ec2abc23900fd) (w 0x196447688ad1066 0x1b822d5c88511fe 0xad4127829d18b2 0x196432a86db0b56)))))) (q (q (q (q (q (w 0x1c122d5c8850632 0x5640ab80ed024a 0x49455d87048b9f 0x1b542e781550252) (w 0x1c1402b8c908bdb 0x173c2f6814f004e 0x2ef202bc00d0daa 0x162c11f45ed961e)) (q (w 0x126c31185f714ca 0x153448187b90812 0x6e41718c830a9e 0x228427684f909ee) (w 0xc441a28b11071e 0x2d3c1b7836d0566 0x280c47488ab105e 0x6c43cb892513d6))) (q (q (w 0x3c2c40d423f920a 0x8fc11685c90812 0x1e6452f85a311d6 0x36ea11fc9050362) (w 0xf5c644859d03c6 0x240c2c0858b0a1a 0x220c450845d05c6 0xc4419b8345071e)) (q (w 0x70c5a7836f06da 0x29945148453045a 0x233428b854f0812 0x297c5758a03047e) (w 0x23a4455879913d6 0x168c0d885390262 0x35ac38241c3920a 0x1d7211fc9771d4a)))) (q (q (q (w 0xa141b543d79b96 0x3464782730a1b 0x187c0908bf48c3f 0x18860e989168c3f) (w 0x1b2c11381df0001 0x4c339825f0462 0x3f4080829f0152 0x1a7c36d827d0b1a)) (q (w 0x27a4307894d0d8e 0x15c45e84a50caa 0xbbc47488ab105e 0x21ac48182c510a2) (w 0x173a000c7dd001a 0x22f4054c0810daa 0x25b40db8dcb0f72 0x77e4b4899d0a72))) (q (q (w 0x2af44668bf315a9 0x2a445e8535084a 0x27c43ee800d10d6 0x2a60ef84ed0f2e) (w 0x172c38080370e89 0x11641ef80910b5e 0x1e0c11d8413095e 0xdc05487b8806f)) (q (w 0x1a3c4ce8a5f03be 0x19544b48799076a 0x3443588e91156 0x2a0201bc6150fba) (w 0x3aac48d85130a46 0x2a647589bf12f6 0x3443585af11ed 0x236c05487b90476))))) (q (q (q (q (w 0x214430f8001006e 0x37c02b88bc8003 0x1f74006886b0002 0xde77088148003) (w 0x240c4828e4f0672 0x23ac000865f0cb2 0x2c32000c03b0c3e 0x59419c89c515fa)) (q (w 0x31e41b640a989da 0x49430f8e4f0672 0x97c1968eec82cb 0xcbc2fc863e83bf) (w 0x279c4f482b70582 0x19d43b586cd03be 0x109c21780490cd6 0x1c9c50184d709b2))) (q (q (w 0x22ac417896913d6 0x59448281b111d2 0x22f446680110152 0x49438280d50ffe) (w 0x334402b81030252 0x21ac0ab867d02b2 0x1c43ee82ef001a 0xa340a240018002)) (q (w 0x236c39289048023 0x197c33286591206 0x1ce4772405791d6 0x954549867503fe) (w 0x1cc0ab810313da 0x89c0d2819f00e2 0x22ac4178a731742 0x79c006886b11d2)))) (q (q (q (w 0x2bac32a86830d8e 0xd240e140a98f32 0xc440eb81090ffe 0x2e8447b414586da) (w 0x344358145045a 0x19543638883119a 0x2ec46fd89e6828b 0x1b1c11382291c8a)) (q (w 0x2ec414f41658caa 0xdb41b783110566 0x1b6c0b2822d0363 0x1b6c0d841658caa) (w 0x51447e41b18caa 0x51602b800110a2 0x70e46d8dcb13b9 0xacc14f81a711ed))) (q (q (w 0x91c450834306d6 0x55c06a81030362 0x1ee40408ef302b2 0x19544ce86db0386) (w 0x214447488ab12d2 0x4441800d10d6 0x70e01d814500ae 0x70c48283d711b5)) (q (w 0x70e01d8145119a 0x29dc05e8255086d 0x1c9c474810907e6 0x3bd41a641df92d2) (w 0x85448284ed029a 0xdb46d181b70426 0x3b0c3dc88a1068a 0x77c3ff823f1ad6))))))))) (q (q (q (q (q (q (q (q (w 0x12a448184bf1026 0x21ac24d84b1095e 0x26743ee88bd001a 0x77e466803b12d2) (w 0x1ffc11f87830f71 0x23f40ef896d09ea 0x1f7401d8969133a 0x21440e188cd117a)) (q (w 0x236c02b80011106 0x4546ea4145828a 0x8ec02b80a88387 0x442888fd1106) (w 0x2bf474c88a08153 0xc441228247120a 0x269c17e81b114d2 0x27ac06a81030ffe))) (q (q (w 0x15c0ac81570cda 0x21ac47488ab0102 0x214447e81e7001a 0x1ee40a280011106) (w 0x16d442840018152 0xb440b6805792e6 0x2a63ee80011132 0x4f20a2c11f1a21)) (q (w 0x220c48283cf0a3a 0xc5419487050ffe 0x291c5808587064e 0x1bbc1ef886b117a) (w 0x126c2548dcb095e 0x25b41da8a2d058e 0x20bc11c85b50e9e 0x25cc42888e91156)))) (q (q (q (w 0x22643ee816d0a72 0x192a09ec0a90002 0xacc0ce89050ec6 0x2b344b1886b0622) (w 0x5b4516835f06c2 0x25cc32a86f91132 0x77e17788510002 0x2c040ed8e310259)) (q (w 0x13b40e4819d14e6 0x214418888990472 0x220a096c00112e6 0xacc435812d03be) (w 0x8e42da874f145a 0x1f740b6897310a2 0x2a448180011132 0x16d2054c13d09da))) (q (q (w 0x1f740b68851057a 0x4b600089731132 0x7f444189430dfd 0x1c1c33c813d862a) (w 0x13bc27889cd081e 0x24fc15982cd058e 0x16d43a7896d0f32 0x214447488ab105e)) (q (w 0x444c816d12e6 0x4f452341df919a 0xb1c4e686ef07be 0x1d3c3cc83b50566) (w 0x22ac41782390b6a 0x5b44b9885111d2 0x12bc25480011132 0x14e40ef8dcb0962))))) (q (q (q (q (w 0x4b443580a90fba 0x8cc16684cc8153 0x226401d8056825b 0x3cd43ff403b8002) (w 0x352c48287050656 0x2dac58088eb0e4a 0xaf4168886b1206 0x444c803b0566)) (q (w 0x605488db0fba 0xa7a01dc3dd12bd 0xdb44b94057858a 0x4f60b38a6c8153) (w 0x2a820efc00d05d1 0x52c0ab4215894a 0x8fe48789708297 0x251c6f085bf14e5))) (q (q (w 0x344d5425f8f32 0x88c3e587c9056f 0x9342e3807f0472 0x192c2ef85a10622) (w 0x179c3aa868317ee 0x126c4a783b50caa 0x12ec4e187db0aba 0x1f7c3eb85810cbe)) (q (w 0x1f2a196c7d9097a 0x8b403f823906de 0x168c40285c70566 0x195c1da87550b02) (w 0x1f6c24d832d0fc2 0xcb625e87df0fb2 0x270c1ce85a115e1 0x251c3f081ed179e)))) (q (q (q (w 0x1e642f485eb0eaa 0x197c2c0894f076a 0x12ec24d84710faa 0x12dc3eb81b307a6) (w 0x155400084bd0fbe 0x1f6c3ec832d0002 0xcb61918a4a83db 0x253a197c5e9071d)) (q (w 0x7b45ca43458bce 0xd3640581210f86 0x3a601580e914a5 0x8e44b985af0fb1) (w 0x1f1c03887cb0f8a 0x202c1a6815b01d2 0x10f2074ca0903da 0x1d6c3f0434d875e))) (q (q (w 0x1f5c42e879f1372 0x1f1411c87cb12e6 0x1efc18b8a790002 0x40c09381110fa2) (w 0x1f2c4b987c702ae 0x35e40f680e90f92 0x202c0aa40e98106 0x31424a435f81d2)) (q (w 0x202c0ac40c58f86 0xac06243af81d2 0x3a4405835f075e 0x16dc3ed402b83da) (w 0x3163f080010bd2 0x3a9c6c184611699 0x13b43eb80c5069a 0x7b43ef85510a9a)))))) (q (q (q (q (q (w 0x2b4458e40c58056 0x15342a880c50672 0x31601581ed0fae 0x7b43eb8acf0aa1) (w 0x3160f6854d018a 0x1f5c25381ed0aa1 0x6bc3df40e983da 0x1f4463284fb0fc2)) (q (w 0x26f420c89d71382 0x1f5c32a86830a9a 0x197c06287c903da 0x1efa0d7c0e90fbe) (w 0x31943f087d105ae 0x1f5c20c89c1137a 0x3143e4800d0f8e 0x6bc00080e90fbe))) (q (q (w 0x154401581ed0a9a 0xd6453940c583da 0x35ac3e140e98f16 0x25620d7c9771d4a) (w 0x2e820f6cb191bda 0x1f6c3e287d90472 0x1b1c66a81130eae 0x7b43e386690caa)) (q (w 0x1dec3e983530756 0x2b7c10e82f883db 0x348c000421d84ae 0x19b404187c285af) (w 0x1f0a1a6cbb31466 0x398440389771466 0x1f6a1a6c7d3069a 0x40c3e28665017a)))) (q (q (q (w 0x409287c904ae 0x1e40ab800d0f8e 0x3a743ef435f8fa6 0x3342a989970f8a) (w 0x2c9c3f084251a3e 0x1f1c3cb875b139e 0x40c00687d90f92 0xd7c3e18157024a)) (q (w 0x1f4c3e884f50cca 0xd7e4bb87c300f2 0xd7c1d5c0e715c9 0xd340f687cb0f7e) (w 0x1d5439681a2869b 0xd7e33288608347 0xdac1b6870d14f9 0xebe0ca8339001a))) (q (q (w 0xebc19c85ff1aad 0x284401b830687af 0x205462443dd8672 0x143419c8a11001a) (w 0xf5e1eb833907ba 0x355a1eec00d1301 0x341b58a7d051e 0xf5e1eb83af0672)) (q (w 0x1afc46b85810965 0x355a21bca3d11ba 0xa26533834b0512 0x38221a5c6610a8d) (w 0x2b02238c7d301be 0x239c39244a78cca 0x236432c89011226 0x79c49e44b38cca))))) (q (q (q (q (w 0x79c43e87250966 0xebc48644bf8966 0xdb457c8265039e 0x12fc19c8e4f06d6) (w 0x9960ed8973001a 0xebe13284bd102d 0xe2a25fcd9912e5 0x8a41c686c313e2)) (q (w 0x13660d380df13f6 0x23ec26c80711181 0x3443780c911e2 0xf4c46884d992e6) (w 0x19643f0891b087a 0x254c1168aa70326 0x12cc0f4817706de 0x130c2a489730936))) (q (q (w 0x143613283af102e 0x234448d83d309b1 0x5dc32c88f30fc2 0x152424d84b303d2) (w 0x8b413283af102e 0x1af452b843c89b3 0xd9426c8af90616 0x14342618973001a)) (q (w 0x76c13283af102e 0xdb419a86f289b3 0x9944b9850d09b2 0x9944b988171732) (w 0x1b646a4895489b3 0x934069829d029a 0x37c1e9830719fe 0x21bc3f087bd1236)))) (q (q (q (w 0x84c32c88f1115e 0x65c19a8eb706da 0x205c26082e3154e 0x12cc0f481770566) (w 0x32426c84bf0936 0x9944b9800d075e 0x64c1ff40d383b6 0x99426c84bf154e)) (q (w 0x205c069895303b6 0x2ae437940d384ca 0x25cc006878905c2 0x1964437414d902e) (w 0x1532109c973001a 0x12b20a6c1db029a 0x3a344b28d9b0b26 0x3b044098aa7066a))) (q (q (w 0x34c0a68973102e 0x196478c40d384ca 0x3122069c26501a6 0xce417a836d16fa) (w 0x34c253899b147a 0x34e0ed8973001a 0x25cc006865f10d9 0x99633288d8829b)) (q (w 0xebe4b0891d1c4d 0x343c28be71315 0x129e4eb88c087ff 0x6040cb808508ce) (w 0x366c18580c3024a 0xffc37b830b0226 0x25cc1b586f30412 0x65c597899b102e))))))) (q (q (q (q (q (q (w 0x266c4b9836b0de6 0x3453e4209902e 0xdac1eb83fe895b 0x826054820912e6) (w 0xe1a259c3891439 0x3c2c6f58c651162 0x130619c8ec8897f 0x23ea26cc973001a)) (q (w 0xcd41ff450d8cb2 0x25cc6ce836f154e 0x13041048817050e 0xffe1048973001a) (w 0x2dea260c4d90411 0x30c05d84bf0702 0x25cc0068c2d136e 0x2d6459540bb850e))) (q (q (w 0x9b440984bd02aa 0x12fe40b8973001a 0xc0425f8bf504e5 0x2a9c0c981d30176) (w 0xd9410884c1102e 0xa1c4b9800d07fe 0x157467140bb8412 0xce46168271018e)) (q (w 0x25cc0068a3d1336 0x2ee10480bb050e 0x26844b08c4b15bd 0xbe437286e3139a) (w 0x8260d3897304ae 0x2108c00d0eed 0xce453342718bca 0x8ac557859a850f)))) (q (q (q (w 0xda21ffc1a70aaa 0x55a1b4c973001a 0x326472744bf825e 0x136633288788983) (w 0x2cf22a4c6650fe9 0x2e5c2a48107063e 0x67c0d282b304fe 0x1b0c4d082a1053a)) (q (w 0xbfc4b9800d06be 0x89c36089a705f2 0x175c0598c5901a6 0x136412b82ff0baa) (w 0x28f41af8b7d0002 0x269c3b285e7001a 0x8b411386c1153a 0x2ec05484c101a6))) (q (q (w 0x77c4b940b392e6 0x2a246ed41df839e 0x77c30486250aa2 0x2cc1b581cf051e) (w 0x25cc50880a90eca 0x77e32c89008167 0x15442a6846d13ad 0x266c40b856f0c4a)) (q (w 0xc7e4b980b306d6 0x46f085bb07fd 0x157428685df034e 0x89c3618b27063e) (w 0x84c05d80d3045a 0x2ce05480b303be 0x77e10981a70a19 0x31545a885e50c41))))) (q (q (q (q (w 0x120c2128a810aba 0x32424d89f10176 0x8ac361800d097a 0x25cc785836f01a6) (w 0x130c2a78a5d087a 0x205c4cd81df0aa2 0x84c06f8a40863f 0xa7c159831e87ff)) (q (w 0x154425e80c907fe 0x84c40b8973001a 0x8ac36189a11336 0x205a18fc1df01a6) (w 0x1e22236c99b09aa 0x18ac2a68b5d0c02 0x37ac2368a5d12e6 0x205c14f82b314ba))) (q (q (w 0x2c82109c99b0426 0x26142a68b5d1cfe 0xffc06484bd1706 0x268418f821301aa) (w 0x340ef822b0d86 0x266c40b80d312e6 0x84e54a800083bf 0x89a18fc6651cad)) (q (w 0xbe437289cd168a 0xb8c54a800104ae 0x341af84d9063e 0xce418880bb01a6) (w 0x2cc0ef8343068e 0xaac42f43ff92e6 0x1fa44b9800d0212 0x3417e82f904ae)))) (q (q (q (w 0x2ac2236c00112e6 0x391c7358257034e 0x252a26cc9f71902 0x3411582270476) (w 0x389a286c0d312e6 0x276443f859b0b76 0x2c9c236888110ae 0x1b0436189a715ea)) (q (w 0x18a43218c830a1a 0x426c819305c6 0x34c006855d145e 0xd2419c83110176) (w 0x2cc0ef8343068e 0x2f6a1ffc3ff12e6 0x28bc00084d905c6 0xc4405d800d0aba))) (q (q (w 0x77c1a183470672 0xb8e1ff89730166 0x40c08489cb1245 0x69c49343ff947a) (w 0xbf437289cd0456 0x98c49a819307fe 0xd0c171814d127a 0x77c19c8349068e)) (q (w 0x34c4b980b30622 0x2d8c20a8a3c8167 0x26ec4e2854d0a9e 0x28f440b897313de) (w 0x1094104827083bf 0x1c9c26b855d124e 0x248c08482fd0dce 0x24f40ef84ed0a2a)))))) (q (q (q (q (q (w 0x24d40a680bb01a6 0x25cc40b8a3d07ea 0x6540c78368829b 0x25cc19c8a670982) (w 0x3c7c65384a683bf 0x6540c78369048a 0x2844059807112e6 0x28f40ef814d0622)) (q (w 0x98a0c7c8170176 0x25ca104c9730df6 0x355c10480a91a5e 0x77c0a68311031e) (w 0x2302054c0bb102e 0x2cc038881309aa 0x53605489730326 0x130c3b0843d186d))) (q (q (w 0xccc4df862b097a 0xdac62a8ec30526 0x343798aa714ba 0x6aa0c7c97302ae) (w 0x297459c8c551b3e 0x1b8c4d08e370566 0x28bc000825705fe 0x24344fb8c811c2e)) (q (w 0x40c06a818f02e6 0x340a6815702b2 0x1c405d80d312e6 0x15320a6c0a90166) (w 0x10644eb84d508ce 0x2a405980711182 0xc7a059c14d032e 0x5364b98245048e)))) (q (q (q (w 0x3bcc0a68d9d063d 0x166a0a6c99b12e6 0x29541d78af50b76 0x28bc4b080010d82) (w 0x1994485855d11ae 0xd7c13280bb01a6 0x266c0b9814d001a 0x2a605480b312e6)) (q (w 0x2059c6071d31 0x19f425f40bb89f6 0xc6c12982fa81a7 0x63e4cb8000829b) (w 0x279a054c0a900fd 0x14ba0efc0a901be 0x2a046418383070a 0x8ae05486548413))) (q (q (w 0x27e430b42638db6 0x2a41ad82c9059e 0x28ea132c70719e2 0x1f2a149c0df03da) (w 0x5ac3e142e383da 0xc7e05484548637 0x2c6a1a3c0a912d1 0x17a435c435b8152)) (q (w 0x279a1afc0a9085a 0x25ba1b4c0a901aa 0x2a44c482570442 0x12f43068b748443) (w 0xfd665f862e875f 0x12c43078ae712d9 0x110400043ff8152 0x115630180008883))))) (q (q (q (q (w 0x2233c6070001 0x1774000446d8bbe 0x12fe2f08000894f 0xd82260c9750001) (w 0x173413943618152 0x11362e6844c84e7 0x226cc0a90a8d 0x2a431144fb8bfe)) (q (w 0x151e054861c8a1b 0x221dc43b0001 0x1734225443f887e 0x113e2e6844e8897) (w 0x2223c4470001 0x2a42e445498bb6 0x164e05485c48b0f 0x171a2dac0a90c81))) (q (q (w 0x2a431e45bb8152 0x150605485408b8b 0x22e3c0a90c7d 0x9ac000426d84da) (w 0xd76054835c84d7 0x2bda2e4c0a90b95 0x173457045cb8b9a 0x175e5b480008b9f)) (q (w 0x22edc5cd168d 0x2f8c00045dd96e2 0x178605489e68bbf 0x3182246c48d0001) (w 0x173463745e58b9a 0x17fe63980008bd7 0x24ea1dac0a90769 0x2a43cb46018152)))) (q (q (q (w 0x181e05489ea8c07 0x2306c0a90f31 0x2a44f6461d987a 0x188641880008c3f) (w 0x2311c97d0001 0x2a45d2462b977e 0x18f62e68c948c5f 0x231fc5cd1941)) (q (w 0x173463546418fca 0x195e66080008cab 0x31f20ddc1bb0001 0x31ec00046598152) (w 0x197669480008cb7 0x232fc5cd0cf5 0x2a449f46619a4a 0x19a667e80008ccb))) (q (q (w 0x252233dc5cd1a11 0x33dc000467d8152 0x1a4e05486b88d1f 0x234fca2f0001) (w 0x2a451846b99b4a 0x32e06580008d7b 0x3852361c0a91049 0x1d7c00046cb8b9a)) (q (w 0x1b8e2e68de68d9b 0x2372c0a91271 0x2c8c00046e79a3e 0x1b8605486e08dd7) (w 0x1bce0548a4f0001 0x237bcd130001 0x173441146fb9c1e 0x165e05485968dfb)))))))) (q (q (q (q (q (q (q (w 0x1e42382c0a90efd 0x284c00047078152 0x16262c480008e1b 0x1c52388cebd0001) (w 0x2a449747138152 0x1ca60548a728e2b 0x16ba3a2c0a91565 0x2a453b45af8152)) (q (w 0x1d7e054878a8eb7 0x399a3b1c5cd1891 0x2a453c476b8152 0x1e160548a868eff) (w 0x37a2179c5cd05e5 0x2a454847898b9a 0xe8e05483a28f17 0x30023c8c0a91299))) (q (q (w 0x2a429f47938152 0x193e32780008a7f 0x2030c0a900c1 0x2a4340411d823a) (w 0xfbe2e683ee8d03 0x1cfa3cbc5cd1575 0x17341f5473f8b9a 0x12662e6849887d7)) (q (w 0xb9a3ccc80f0001 0x2a449b42e78152 0x1f1605489ce8f73 0x1aca3eec9570001) (w 0x17340f946b38152 0x133605484cc83e7 0x2bea2c7c0a90b1d 0x28fc00047e58152)))) (q (q (q (w 0x1fde67180008fdf 0x20d2355c6ab0001 0x2a411b47ff8152 0xd9e0548366846f) (w 0x2d2a407c5cd19bd 0x173413448178152 0x1516054854484d3 0x7e20e5c1cb0001)) (q (w 0x17343d241f98b9a 0xe76054839c8f4b 0x2dca40dc0a912fd 0x173464848238152) (w 0xaae2e682aa904b 0x2afa416c0a91329 0x2864000482f8152 0x20ce2e68b6e9063))) (q (q (w 0x15ea3d6c0a90f59 0x2a44d1457b8152 0x1a1e0548686906b 0x183a05ec0a90179) (w 0x1114000460f8152 0xea605483a8888b 0x4b2145c28b0001 0x1564000412d8152)) (q (w 0x21465d780008ab3 0x75a0d8c0a90361 0x2a441f41d78152 0x14ee054853a907f) (w 0x1922f6c0a90bd9 0x136a032c5cd0152 0x1bc00044db8b9a 0x21760548b9080df))))) (q (q (q (q (w 0x20b2c0a902c9 0x18ec000486b9772 0xb5605482d48c77 0x862281c0a90a05) (w 0x2a409e42198152 0x97e054825e827b 0x3a230bc0a90c2d 0x2a40d140e98152)) (q (w 0x68e2e682888153 0x2144c5cd08e1 0x2cc00041fb83f6 0x2ce4878ab48003) (w 0x1d62238c8b5111d 0x90c26645cd82da 0x2040878b068eb3 0x1e1a441c15902aa))) (q (q (w 0xaf43434899876a 0x22ae6b789f29143 0x13f4191859705f9 0xaf43e445978212) (w 0x22c612b85e0915f 0x22d630685551d41 0x16d245ec3b50ddd 0x19f443f48c19406)) (q (w 0xa0c41748cd9102 0x8ac34182530446 0x23741f9880091b7 0x161c11285ba87e7) (w 0xb660c882d8844b 0x220443f8e2710ad 0x23ae2078eca91d3 0x7b247bc4ed0ca5)))) (q (q (q (w 0x2c5472b81ed82da 0x240e4bb881e91fb 0x2162482c97717e1 0x1db42fe49139c4e) (w 0x225448988968bfb 0x245e12b80bc9227 0x1a9248ecbe50ca5 0x1aca491c14f079a)) (q (w 0x247443049278212 0x1d34437492f897a 0x1fa43e38161126b 0x24ba49bc8610936) (w 0x24be3f4849b09da 0x24b4430849b11ed 0x24b44308be510ca 0x5843a648f790ca))) (q (q (w 0xcac1b588589273 0x277c52582b30622 0x24bc43688f710de 0x23de3f4849b09da) (w 0x21b424d895113bd 0xce46188c3e925f 0x4ac1398c329277 0x2cd443284b91976)) (q (w 0x4ac139893b10b2 0x219425c8cbb00fe 0x217c27a86529277 0x58447b849b1276) (w 0x1fa43e384bd10c2 0x1f1c4308161126a 0x24d63f4849b097a 0x24ee0ae8b770f4d)))))) (q (q (q (q (q (w 0x21b403f849b0c21 0x31449d8867126a 0x1fa447b88650366 0xcf419c81a28c23) (w 0x24ee710894e8347 0x184442c81a310de 0x21b424d88650366 0x24ea0d1c867126a)) (q (w 0x24a308c86d0936 0x16841478da7045a 0x2c3461f85e70b9e 0x21b424d861110de) (w 0x126c1f880228127 0x24bc437885910da 0x2184049885902ce 0x23dc49a88670346))) (q (q (w 0xc5c3a740238fd2 0x14241658c348127 0xcb44ef85c50a8e 0x216c40483231c42) (w 0x1dd443687e90936 0x59e42b83b50f0e 0x153c0b383eb10dd 0x23dc01184bd018a)) (q (w 0x7ac1e441a390ca 0x219c5cd88b50b32 0x283c387860d15d6 0x126c332885b10c6) (w 0x1e3a0f5c8690736 0x31a40f5838708d2 0x141428086550b42 0x194c43784ed09ea)))) (q (q (q (w 0x215c24d88651272 0x68c43081610046 0x10942f840238fd2 0xf2c3b684e51736) (w 0x140442f840f06f2 0x19943b384ed09ea 0x218c30189390ca6 0x21840b0849b10b6)) (q (w 0xf4c30a87e90346 0x1f1c43280230972 0x76401483b68047 0x2bbc3128c811ba6) (w 0xc42dc80530bca 0x1e3c2348387077a 0x11a431e8ef310ca 0x27743d3880f0f1e))) (q (q (w 0x1fa427a885f09da 0x1c1a014c0230936 0x16842e0864d0622 0x18f45cd83c30b32) (w 0x203c4328c5d06fa 0xc63068aeb10d2 0x23ac33c83270e0d 0x21b417b82cf0592)) (q (w 0x21642078a9f0062 0x202443184d90052 0x13b4011849b10b6 0x1fa427a885f0a02) (w 0xa41da872c8053 0x2472014c7e917ca 0xa601487e90936 0x320c018cd8d0f8d))))) (q (q (q (q (w 0xf5c42b892709da 0x2ff442c40538192 0x1ee2029c0530347 0x7661da86ef0486) (w 0x124112871510d1 0x1d8c33a85a103b6 0x18c0c3808d0c9a 0xb1c07c8311064e)) (q (w 0x6e412184cd0e0e 0x148c19e8cbb1902 0x218c0ec86151236 0x1a2c432885b1012) (w 0x7402983b50eaa 0x1fa40148861099e 0x1c7421987c701b2 0x32424d885f068e))) (q (q (w 0x18c09c408d8046 0x1ffc32c82cd01ea 0x23442b83170212 0x1bbc42d880910c6) (w 0x7402983b50d42 0x1fa40148861099e 0x1c7421987c701b2 0x32424d885f068e)) (q (w 0x1f467940638046 0x24c42b815902aa 0x35403187a700fe 0xd1c38e843300a6) (w 0x218442f80c90936 0x18e3f480230052 0x1e4411d858d1d61 0x306441d872510da)))) (q (q (q (w 0x5642a780710812 0x202443187c701b2 0x1a2c24d886510b6 0x1e9c00e80d5076a) (w 0x13b40a680c91906 0xf5c42b89270212 0x133c029806310b2 0x8ac38e86830866)) (q (w 0x1fa424d885f068e 0xa443080230192 0x139422f863c803b 0xfbc155878e80a7) (w 0x7428a88650caa 0x213c011802910c2 0x218400e851500a6 0x7601188650052))) (q (q (w 0x246c28983e100a5 0x1c74219885f10ca 0x8c064849b068e 0x218449c87c68053) (w 0x21bc3f4849b0052 0x11d403f4029803a 0x21940aa88b70206 0x14e11586830a26)) (q (w 0x13f4031cbf90d65 0x24dc48d805310be 0x1fa4432802901aa 0x8c064801d10de) (w 0x171428484a28053 0xdac08183110276 0x3dc16580f502aa 0x216c40487c707e2))))))) (q (q (q (q (w 0x1fa406a82b310da 0x151c0e287870d42 0x32471083b50eea 0xa443689df0046) (w 0x14e24d801d10de 0xc44191896510ad 0x2af40b387c6811b 0x1fa404686e909da)) (q (w 0x21b4219885f0f0e 0x120c2128029076a 0x21bc1a3871d00a6 0x8c064849b003a) (w 0xe1c1f682908047 0x340410d8d028053 0xa41c084b708d6 0x26ec2a7815702aa))) (q (q (w 0x1b2014c1150a2e 0x54c10b804f012e 0x2e9a029c1470292 0x354029806d9592) (w 0xd1c216871d0906 0xe0425b846b0192 0x2194014885f0936 0x180a029c0230a9e)) (q (w 0x25e219808d93e2 0x21942a7805313ad 0xacc62d83f080a7 0x21bc43689df1496) (w 0x13b448a85271e16 0x8c24d886500a6 0x3c0467d836c80a7 0x218206cc16d10b2)))) (q (q (q (w 0x319c4e187e902c2 0x3a944f940f590ca 0x219a07bc9771ad6 0x21b425880f9900a) (w 0xdb41598dd31d86 0x1e9c3f48b970692 0x5b40b5816110b2 0xf40008c808273)) (q (w 0x3bcc3c68d9f003a 0x57c0ae88590f4e 0x4e443085270fd2 0x1f1c07a837b06fa) (w 0x320c430401d90ca 0x1f1c00e87e902c2 0xdb476c8dd281eb 0x123209cc349172e))) (w 0x21845698ac700a6 0x219409c885902da 0x3d607a87c7003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139101174407282),(3,1026919682631073927),(5,1026919682631073931),(6,1581239),(7,657604719695413264),(8,6936809037162194616460),(13,10847144907794660253719),(14,1139532213973860385),(17,977381185167450166),(20,8412728727938801254557),(21,123709488103448),(22,8265006136765312401441),(24,819734300642779165),(25,968376734691368993),(27,1121521664494370987),(28,10335993991),(29,2515288693821595278891962281033762),(30,524949448326762068645235622033),(38,74961665921321318558793817),(41,1013429225384730678),(43,11437526291493953937430),(44,981870487519322139),(45,14429904953),(48,136351723864161),(49,675603172198932567),(50,981848498159411250),(54,819741454247313462),(55,1139547609688113266),(63,46),(70,343),(73,292766414526480413),(74,14362001441),(75,517963990832963606),(79,7674615729923577430152),(84,1020139064050529410723919167505),(87,1116978477884399644),(89,1360192650246144014),(91,125359426830493),(92,14362820694),(93,121510330515570),(94,481917599077490714),(98,15101255704),(100,14362787926),(101,1099002568590942322),(102,869296994879168658),(104,869294244422115472),(105,981886983818297482),(108,5050770654682094807741033244532761),(110,842273747645841542),(116,19647221496230696597069850),(120,118761685704839),(122,1139510771014090785),(123,968373985980063798),(124,819721658540949558),(127,936835043887767688),(133,122407096840672632358789126),(139,12987070831177367224352),(140,100614307520609),(141,9335079424828693086347),(142,1139528917520367730),(149,990912328974688403),(150,292759817054060569),(158,436899197003243549),(162,120409141239965),(165,6936786505969716838539),(168,86321730297995),(178,3914752661462082455042698206429198),(185,139104932602037),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,2312442300355490579888528234397719),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(198,99515601338502),(199,1139547609016713330),(205,194621209362531),(209,864791187637411869),(213,1139547610225058000),(214,2434136767347830231678982132613144),(215,118208037265432),(216,3914940838624181572004660757348374),(217,1026944424662982860),(218,8043618171438351753274),(219,1585320401322639377),(221,986407080079990898),(222,411078048925822023393198867443441444667426),(224,91280430010248384808935471),(225,125359426855069),(228,102816686727334),(229,12550856818),(235,481918149437284378),(236,1116992767508348945),(239,391843957598208025),(240,2170465435547780508135207559380998),(246,123151812403233),(247,10994736881380184383498),(249,986405977682436211),(250,11544125578),(251,12483649679),(252,111833682058645217116422194),(253,1139540460714762354),(255,1414190210337841178),(257,14429667463),(259,128452353101016640017219596),(260,1135030815786500241),(262,1139547610225058001),(264,9298276011972557668508),(265,139104932479090),(266,7084094707692833284118),(268,1349350270884799217797039792347705817379946530),(270,6369444173129812637842476311650351),(271,15369699448),(272,34758794277445106273533967),(273,11585037196439035723823),(274,7464223872398003729398358012690466),(277,432),(279,64473683330876377718920003313610309666),(283,792356585258722879859044245536),(287,91280983579205981331382286),(292,864788445033218182),(302,11289920813158069854226),(303,34760639186070445586989094),(304,1116995522328051832),(305,311),(306,284383376665048475587789662885995701598624624050339874),(307,963870935370252352),(308,1067465274423689331),(309,100617327632498),(310,102816350888050),(311,837769598330101906),(312,124258908258418),(313,819754100241612915),(314,138553498378336),(317,1117010915222438008),(320,2434178864865468816027776591470626),(323,1139516821147631788),(324,6937138747480824028780692069081143),(325,1139527816330846322),(329,67706930267846502879862807),(337,85771571175457),(338,837755296960430113),(340,824256598410469415),(341,76473598022165837844799603),(342,13872496542763082063959),(343,846779544618819726),(347,1139547061542723771),(361,511845826872498368560353083923381675565073),(362,37782879758955350617096239),(363,1017933926738837618),(364,139104932520117),(365,58280626102301),(366,986368592474849386),(369,123158187483160),(370,136904567161014),(371,463901001343385614),(373,136351858475181),(374,1013429227600052344),(377,1134973634269085752),(378,139104932561077),(386,7121285483450149871763),(397,5387070839945555091473),(399,1441187618913452079),(406,4612231017210392829981),(407,563016481593188412),(408,1116979029653635192),(415,1139536063003844765),(418,134698295418968),(419,428),(421,12987052816778656350240),(422,8265109704713401802776),(424,188030850195478),(429,6979977264),(430,1441187618913452064),(431,4612231017210795745367),(432,1441187618644951072),(433,125908779761722),(435,58830449360938),(436,83016886444082),(444,14794739153262386675778),(453,465523393786755840861655188370248951742470),(455,68727262240828),(456,1468229558448218118),(457,139103322202320),(458,102814740168732),(462,202317387866183),(463,7932780074412939157537),(465,557131352961448542375370227768),(468,26901551294266455890206734),(469,14429610129),(471,9187491976833968545937),(473,1139513522344116371),(474,413),(477,6494010598407284031622),(486,14564253847),(490,13208733514431524814912),(491,16980123835),(494,136352395395216),(495,1855536377958367264),(500,8412701700842472407194),(504,136352328237113),(505,856729468851143229779579912251),(506,108208048306936699987476518),(508,14497276039),(511,76471494611385895008600089),(514,35737886384160),(520,986394433817034909),(527,101709188030496),(529,123159598211216),(532,2332724718724998253256490438705158),(536,623976791680422638778923212826),(537,12618090910408166268950),(538,623979813626244000692549574688),(539,9150593966938469883951),(540,111230473572470910314348591),(541,118211795902578),(542,1026944424931451080),(543,120410819158130),(544,120410953375858),(546,1017931725836279922),(547,120410684416114),(549,963886882650996851),(550,981901281160478835),(551,981902380672106611),(553,114861530536291476567720016),(554,136905640812658),(563,139104664068210),(566,134155586650226),(567,1121521666642092189),(568,76170591641860049364967456),(569,11437814574651831443511),(571,79171951534113),(572,108203325485547936780050479),(573,10537255051),(574,11142315338119445266446),(576,1540279456911474758),(577,1540279456911474710),(578,1540279456911376406),(579,1932092074401251350),(580,562985691509030944),(582,139103322153074),(588,986405978688807027),(590,122408203798455938494070850),(595,134155586912370),(597,123152148144215),(598,136352395395252),(601,114358739361863),(602,1117010367815032890),(604,1121521666105204940),(607,134154512908402),(608,842271545871089778),(610,76473745668175471400419512),(612,9150449852303505703046),(614,35737886392352),(616,111829881547431942942285874),(618,1121521666642092241),(619,1558296054712647706),(620,1585320401054597152),(621,1666451723256750181),(624,1139536065151557836),(637,139104933027954),(639,563003285842821152),(641,20771621605574722358410737808524582946),(645,9150292205975515480184),(646,1693419987324829752),(647,2515266406971510306941989988876316),(662,76473561110659443088392348),(665,8043645193034236928064),(666,12618009843415447429145),(667,544971292731113504),(669,170161124050871441018041038352705722384418),(671,292764765259038737),(672,1585320401323098192),(673,13577366647034033479697),(674,106394770266938567907999776),(675,1693419988130267224),(676,134704335839346),(683,532529),(684,869297544567668850),(685,136355885326525),(686,227),(699,702628066148712473),(701,886456349480661702404653572138),(707,202317387923504),(708,76473745596098084139671666),(711,1072111387911702669827462397966),(713,202317388120144),(714,1121520017106198741),(715,940939013525403961419945697309),(725,9150422798818158846007),(727,463901001410535438),(729,307042076882487431396084695084),(730,1711436585126035516),(731,68727262240860),(733,202317388120112),(738,1711436585663037500),(739,1711436585662906428),(740,202317119488048),(741,1103499570611110003),(742,864770299802165273),(747,66196141928246530685321330),(749,9298280537014675341427),(750,1017933926604423282),(751,9298276030116244635762),(752,30790016974870),(753,981870486714064929),(757,8043753311868605218931),(758,309521582926801739898083999778),(759,2332704912893443004169322554933273),(761,9150454358104572575917),(764,13724918087124272185396),(765,13724936101522781667380),(766,990463861641951598581708652594),(767,1139534964968824946),(768,66528238829624),(769,420),(770,12987070831177165439005),(771,416),(773,824243954093621272),(774,424),(775,544999332492271641),(777,1135043461982617780),(779,940945655644524568167362011184),(782,101167351881842),(783,32438948806682),(784,124259646742642),(785,124259109585010),(789,1121520566459342962),(791,517249969341432039186687935647780430217282),(792,139104932503731),(797,1139536065151508594),(799,981902930294153331),(800,9003029041347177382002),(802,105560230600737),(807,124257096065138),(809,53332488683552),(810,9335169523761758806131),(811,124259378307186),(813,990912325082046578),(814,68312389450507019835555954),(815,6863013036624933077107),(816,1017933926738862194),(817,846816881224440323224990384150),(818,53332220182560),(819,11806479192864816627741),(820,1121520564580032626),(821,14351864145614343323654),(822,14698127502),(823,14499438098204019736582),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,58337570698438026057629811),(830,517972787932479526),(831,96718677800160054364004384),(832,542278793642921171429886263318),(833,3547451),(834,76170370280882236046180384),(835,35738154893344),(838,3514641),(839,846779544618819698),(841,63779392733266),(843,3318037),(845,2892057),(846,3514649),(847,1139547610090455154),(849,36574286124867380446691360),(850,995409880146993294),(851,3318049),(852,14499591230488700059682),(853,626472923923406659102272839794),(854,14794739135668052885538),(855,14499591248083033849922),(856,4125806661722910743014263376384913609589063714),(857,517964540790104090),(858,10884029392041627942946),(859,9334894759099545763974),(860,9298276030114096889970),(862,292766414593589277),(863,1008906378531954727),(865,53332488618016),(866,12550643862),(867,3547439),(868,3186995),(869,76171477031524700146016371),(870,1099002566443196530),(871,36272091640008663909163026),(872,136905573990600),(874,14429937811),(875,11806479192865622130720),(877,3547447),(878,918831641232777354),(879,1441187618913378336),(880,32989308665882),(881,74053569468954403721560179),(882,4464580488031405129753),(883,8338874179505261527154),(885,986406527370879090),(886,80273610948709),(888,37782879880555839426519072),(889,53801811172330366824841242),(890,118209513709706),(891,8412701704137785655410),(892,3547457),(893,134152969150578),(894,1135041810835865715),(895,1360122824748253222),(896,14942313105852063088706),(897,80273610948710),(898,481918149437308975),(899,35738154827808),(900,702641815480746012),(902,1139547609419415666),(904,8338910223695174844530),(905,931043344219167655751412285492),(906,517972787932512298),(907,139103322112157),(908,284754017687192385712879280150),(909,79171682705455),(910,3514711),(912,113643639274792352479641625),(913,139102986379445),(914,139104932888801),(915,3514715),(916,26391433527334),(917,80273610948714),(919,116010826260627),(920,3023201),(921,15906513073),(922,6936818045460759527558),(923,11806479192865622130736),(926,62871669594184056575180936),(927,981902926334189683),(928,1116998272986169441),(929,13577920636516303372336),(930,206716307021912),(931,936828446616674440),(932,100617260679225),(933,16980074653),(934,563003285641101341),(935,35738154819616),(936,8264843959344669401113),(937,13577668408551643340880),(939,1008911882129981473),(940,35737886261265),(941,436899196801646618),(942,563003285842886688),(943,32989308600346),(944,117659959148678),(945,6936818044912748806259),(946,139104597016753),(947,3449203),(948,12282183827),(949,13873068538399537184824),(953,1013428677374484683),(955,76171477090079192823234716),(956,122408351372412926619615298),(957,123154966519841),(958,64080595611957619311370374),(959,517946946456313882),(960,1794187),(961,1585320401054146577),(962,2515318406800500533305395351404576),(964,6863017558368784285811),(965,9150242661980829319224),(966,123709555286161),(967,139104597278924),(968,66527433523256),(969,14020088505352482938909),(970,657605269786771562),(971,981902925864427635),(972,124255217016946),(973,66527366348848),(974,9187491975183962710070),(977,15101149329),(978,9187460449436949430387),(982,14020088509751536082989),(988,11807033199941621514272),(993,80273610948632),(994,50583642456090),(999,11142671169219251716110),(1006,842257801975742578),(1010,11142671190110039826446),(1011,1441187618913386528),(1015,76473745587107379573063794),(1016,13873068536198634864694),(1019,1139547610090717298),(1023,11806208973589243494429),(1026,66527366414392),(1027,14698029195),(1029,118207634554904),(1031,990912328907726963),(1033,136903694753961),(1034,1026926830530494635),(1035,66194370657973198062354454),(1036,562985691509047338),(1037,9298122869238288482336),(1039,1008886590141939808),(1041,13577938602535294459928),(1042,6899902032168378056819),(1044,1026919683100868776),(1046,8264979062936450842656),(1047,63779392602162),(1048,15369388146),(1049,1103501769634365555),(1050,79169199767584),(1052,1135006073687965820),(1054,11437373169657520111641),(1055,79169199734816),(1057,563003285104230429),(1058,2089335797133173826439968242941962),(1059,123155771670561),(1060,123158188392481),(1061,118209782194321),(1062,554633711406355378818611798048),(1063,9187505493132153921739),(1064,869297544567799922),(1065,1121502420624613478),(1066,125902202085433),(1070,1657384041869484079),(1077,76171477238713925323776114),(1082,8264843959346414444571),(1089,1008911879714791457),(1092,1008927827197239452),(1100,381),(1104,292766964819165209),(1109,968354193495605302),(1111,837705268711596087),(1112,517946396499173398),(1114,517973337956999210),(1118,321),(1119,121509995135118),(1120,1878069771338743868),(1122,1932092624492707862),(1126,837732757307605030),(1133,4243233067197262110767),(1140,108205723864023092169228335),(1150,8265006135117924859937),(1153,8265109699215844524128),(1154,8265109705263225643104),(1156,3473533),(1157,123154966773809),(1158,9334921798841533825192),(1159,12886081585),(1160,196819561537603),(1161,108205945224951976683896879),(1162,125359158403281),(1163,4243233054552609906714),(1164,118203473354823),(1167,136354475090016),(1168,136354475065433),(1169,995414828620406935),(1170,3449209),(1171,4243165518152532975645),(1172,136904567431383),(1173,1117016417009008840),(1174,9335079445721964552407),(1176,14020088512500852416604),(1177,562985690770702365),(1180,563003285641076761),(1184,1585320401323098144),(1186,79171683098705),(1187,3481959),(1189,819734300173066256),(1197,1139547610225057937),(1198,125358554357905),(1200,11142297321521979711530),(1203,1441187618644942880),(1205,12282085511),(1208,11142315338119512449038),(1211,14429593735),(1212,118209782169742),(1213,1121521666641600657),(1217,1657391190573965353),(1219,125904550895649),(1222,139104596893867),(1223,14698004619),(1224,4237642543515028428393852107909265964690407458),(1225,96723363286665575203725344),(1228,963850593868234838),(1230,3514721),(1231,702640711069343769),(1232,3449143),(1234,544971292731105312),(1235,3416379),(1236,981864992377716826),(1238,1134987379708313724),(1239,864771402066083904),(1240,837749804301860922),(1241,837755852756664378),(1242,9298010295745849467036),(1244,1139536065151565969),(1245,15101296841),(1246,1026944424931451089),(1247,1121521666642116753),(1248,139103523578072),(1249,1139536065151606984),(1251,837748702038147105),(1252,544988887400505424),(1254,3481903),(1256,1008886590477484128),(1257,837748699420827695),(1258,1396217593001721878),(1259,125359426797777),(1260,102262299713594),(1261,1013426478418231360),(1262,1585320401054203921),(1263,563016481593032760),(1264,125903880405126),(1265,7822338331537795268742),(1266,1761415),(1271,16980418780),(1272,3449175),(1273,819735405792378934),(1274,103375185313602399407587400),(1275,837768498281513018),(1278,1116994966531817529),(1279,1139536064883155144),(1280,9150593984536427307062),(1281,3416445),(1282,9150593972441799458873),(1283,1261707),(1284,1532043),(1285,842273195675402294),(1286,963869287847886934),(1287,14315123807345938333762),(1288,16980418748),(1290,869297544769192109),(1291,563013732277166171),(1293,120409073827982),(1294,114362498007115),(1295,1116958682647896093),(1296,105562915332160),(1297,10335953035),(1298,102814740168794),(1299,139104060407869),(1300,68726658236496),(1301,11437373171306787553299),(1302,436884901674221593),(1305,14698602643),(1306,14698340499),(1307,1116971876250738704),(1308,1896072624640409638),(1309,864791189852258327),(1313,120960977617035),(1314,1135009371148263485),(1316,837755299443515453),(1317,563016481593065532),(1318,1612355193964904486),(1320,15369650290),(1322,123153020641376),(1324,544988887132012576),(1325,68726658187306),(1326,16711983288),(1328,1026944424528289937),(1329,1135030266030686301),(1330,68726658039856),(1331,103366643826860),(1333,562985691509022752),(1335,118211795402887),(1336,120409074057386),(1338,981884780365078567),(1342,1116998823077920948),(1343,9298010295746184970396),(1345,15638003879),(1346,12618009843414642122777),(1349,9298140877039728304209),(1350,139101174210617),(1351,15369437304),(1353,2028404386284037923462673126735878),(1355,9335065932722649694272),(1356,13872496542762679066649),(1357,30226318708690562383929350),(1359,123314123386407213708361757),(1361,777502514082242013876017578031),(1362,837755300987322429),(1365,19647073922275907494682646),(1366,1008926723457204320),(1371,1139534415615557660),(1374,120960977617083),(1377,1950085030084952102),(1378,13208332681418425950255),(1379,1026944424864284817),(1380,1228935),(1381,13624287371),(1383,9187505493132288123089),(1385,139103322177693),(1387,20771215915288153484462613428554760226),(1388,1139547058120065181),(1389,105560834596928),(1390,986406529451647123),(1391,11437499272096421175334),(1393,120410617782426),(1394,1228945),(1396,309521584144417456451582492706),(1397,3481963),(1398,11806208971389616259097),(1401,11585073225236054728730),(1402,3416427),(1407,12765664863547799822362),(1408,1499271),(1409,810742502202146832),(1410,117659959246987),(1412,9799065646),(1413,102816283836554),(1414,1139544860908855483),(1416,1711436585058926652),(1417,5756041752418271895585),(1418,864790096045736000),(1419,7084387452663326171179),(1420,12282110087),(1423,123709488177302),(1426,1657393389530382384),(1427,3449191),(1428,11437274089914821189654),(1430,7084252354570109820987),(1432,968379483135492160),(1433,3539127),(1434,103908211286048),(1435,8412710711340798935190),(1437,1121530461929758904),(1438,29922832695026112912244742),(1439,100617260548230),(1440,14429569159),(1441,648571678628700176),(1442,12953518129),(1444,15101239507),(1447,12953493680),(1449,13577366647032892629039),(1450,62871522074274662427230342),(1451,102816619585687),(1453,864793943195304000),(1455,136354543091917),(1456,292765315551846439),(1458,3506368),(1459,963886330949066886),(1462,1228939),(1467,123709823754385),(1468,981890277923299383),(1471,563003285842837578),(1472,693282995252667918627511648273),(1474,11806479192865420607517),(1475,120409141239986),(1476,1630371791766306890),(1477,9335169528707748929693),(1479,1657384043413250121),(1481,85770027606044),(1483,139101174431901),(1484,136902151200949),(1485,100063276458038),(1486,1116992769656299574),(1487,117659959246994),(1488,91277847448039477437923375),(1489,1026944424058880157),(1492,819690869933482001),(1493,10335993995),(1494,1117010367546597430),(1497,14698127495),(1498,55314075418129009113047068),(1499,9297924710858509262909),(1501,13577668408551911809104),(1502,7464236255726741517752486557253666),(1504,12953452601),(1505,1950088878576943126),(1506,824244503850336284),(1507,1121523865061089449),(1508,9187577552375861928136),(1510,2515308503280075497729613917339700),(1511,1612355193965133894),(1516,1657393389329195085),(1522,819708462119526429),(1527,15101239504),(1539,113643491624268673533354039),(1542,14161502355),(1546,139104597278929),(1547,13624262795),(1549,123617277192009961460531234),(1554,119861331779735),(1555,123708816728209),(1556,11544125583),(1558,851282596369686674),(1562,309521583849251543470790049826),(1564,139103322112205),(1567,1139540462862344379),(1569,12953452605),(1570,12952510513),(1575,106115489988665),(1579,1261591),(1580,221207),(1585,118211594018951),(1586,1026944424931295389),(1596,11879669898),(1599,120410617757883),(1600,819754099772031030),(1601,15101296785),(1602,9150593985088197378198),(1603,118207567044679),(1606,1139513522008572042),(1611,101167351947411),(1613,139104932790485),(1614,517282369375258673271751436169384236122146),(1615,1657391190574424112),(1623,136905572950073),(1626,123617129618052973334986786),(1630,74960116241692341310070841),(1633,981904030141407378),(1637,120960977551507),(1640,12550643854),(1641,13097638680886774136866),(1642,1261713),(1643,1187867),(1644,810742502202245148),(1645,120411087610010),(1646,136904768422005),(1651,1139540462795194525),(1653,297140974714950986839901093940),(1657,842273196279382070),(1658,106114483200145),(1660,106115221594269),(1661,7121294492848293650486),(1664,117659959222411),(1665,66498447057536491931697290),(1666,76169041687463665823301664),(1667,94905289007702009469853725),(1670,950361788171845811),(1671,139104597409853),(1672,12617998490),(1676,8265109701964690702432),(1677,139102919409821),(1678,98416425255046),(1683,3367548648892260790728930442054176270729756678),(1685,981902926401323098),(1689,100615448510550),(1691,13577348633185682464815),(1695,11585118260682304167978),(1703,1135026959979126877),(1706,995415378779332754),(1711,1008891537675518010),(1712,837755299107913761),(1715,8264979100320718872634),(1717,14429692051),(1718,1013422628717961364),(1719,968374534997622918),(1720,9187505475537685807239),(1725,14429905050),(1732,53199082445646305766228104),(1733,12148154512),(1739,15100223569),(1742,136902151110825),(1743,1026944424327389329),(1744,136905573728423),(1745,12987070831177366765585),(1747,1139516821147680944),(1748,1896078671618916402),(1749,990912328639144093),(1752,13355929156955920621615),(1758,828762946549137542),(1759,136354475982937),(1764,123159664476249),(1768,1121502422503882858),(1769,7121262966551994310710),(1771,1026944424864325847),(1772,1026944424528707788),(1773,68917073707745064103805096),(1782,12282208403),(1783,7084252339176946802713),(1785,15100256337),(1786,138555109113961),(1788,14020088504802660024349),(1789,12952510521),(1792,16643866729),(1794,100615649910926),(1795,846818694760842776950768074774),(1811,108203104088588605979025455),(1815,103367622207080622914215958),(1819,11437499272096421175318),(1821,100615448510488),(1823,136904298914000),(1825,98967590600728),(1827,98967590600810),(1831,1139516821147631786),(1833,837769589873303595),(1834,67707889381477186628796509),(1835,1008905284121591904),(1836,1008892084880678929),(1837,1008892088102420513),(1838,47153494062834282639663137),(1839,564555065922452715531917860897),(1840,85771571437601),(1841,66498447197157976588845200),(1845,98967590600806),(1848,1116992771199459367),(1850,8264974609920868843616),(1854,1116994970222714923),(1855,16711983320),(1856,58277807644711),(1858,96723363592932890121797680),(1859,1441187618913452080),(1860,13356005718149585920047),(1862,12617998493),(1863,9335169500120178032760),(1864,6863017558368784269427),(1865,123315045737123898500644930),(1867,12550643857),(1874,10537279627),(1875,12953542813),(1877,15101264017),(1879,1026944424595398801),(1883,106115422855313),(1889,136902151151773),(1890,981883686357368922),(1901,1693419988130259000),(1909,11437661425872195174447),(1911,6641602578040792817697),(1913,139101174341777),(1919,1135024762163830873),(1920,136902151053457),(1922,1121521666642018508),(1925,1121521666642018461),(1932,1135009369000632363),(1946,1286283),(1947,963872581348958266),(1949,963856088674541596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153432586251715 0x1f1c0b588610692 0x2e5c07a87a7003a 0x745d48858803b) (w 0x1f1a00ec0f50f4e 0x1e9c00e87e902ba 0x2f94430401d81ea 0x1e1c61a85b481eb)) (q (w 0x18041da87910bee 0x2af4188885f09fa 0xdbc3bb836d0566 0x74437885b1012) (w 0x21b424d845f08a2 0x21944df854d158e 0x1fa43e3816110c2 0x374c13b85ec8273))) (q (q (w 0x10244368139045a 0x2b1c2a789bf08a2 0x20243e3816110c2 0x74437886510b6) (w 0x4e63f480310fd2 0x82207ac0f50fd1 0x3d409c801d0a26 0x219420e8f048277)) (q (w 0xf20a3c13b01ea 0x82421e85110842 0x2d3c0a382eb05d2 0x4e400e886506de) (w 0x17b20a3c13b01ea 0x14bc2288bef0812 0x74437885b1012 0x8b409d80f50272)))) (q (q (q (w 0x21b40a38dd304ee 0xefc040809c8293 0x201c3c684210dba 0x4e44328149087a) (w 0x5260a3813b01ea 0x1d8421e800301a5 0xebc5cc84210132 0x51c6e981491e0a)) (q (w 0x3d409c88650276 0x1fa40d187e90062 0x2664328ba28063 0x26207ac24d097d) (w 0x266018841d1376 0x3a1c42b83111d19 0xc400e886f0e6e 0x4e41ac8c9c8273))) (q (q (w 0x2024431885907e2 0x21b400e886f10b6 0x2940a18a7c8277 0x1bbc3c3813b1ba6) (w 0xe6c26183bf076a 0x2642768c65122a 0x1fc204cc03110ca 0x36741da849b0eea)) (q (w 0xdb41b78cfb0566 0x1f1c3d3816910b2 0x299443740a58062 0x2304360413b803a) (w 0x22c2a7897109da 0x21bc2d1813b0812 0x215c41d8869003a 0xc453e8311066e))))) (q (q (q (q (w 0x5a442c80a5045a 0x11bc3e380990f4e 0x2da045c03110ca 0x22e045803110ca) (w 0x21b407b8dbf01f1 0x3641b782b30133 0x21640b587a71ba6 0x1f1c045886102da)) (q (w 0x1094253408b8062 0x21840298eae814b 0x21940b4816d0f4e 0x277a06cc7c70062) (w 0x319428b863f175a 0x21bc432854d0aa2 0xb8443682b3003a 0x2164018834106d6))) (q (q (w 0x4ee029808b01b2 0x4ec43084b113bd 0xdac15982e110da 0x21bc06c88590682) (w 0x22c3e38031003a 0xacc761809881b3 0x1e9c018808b19f2 0x1f1c0b6885902d6)) (q (w 0x2eb407c409990c2 0xacc761886d01ee 0x3de018808b19f2 0x376c6ec8d55097d) (w 0x3dc0688e630a42 0xa14147828d1ada 0xc4432834119f2 0x36404581950322)))) (q (q (q (w 0x1bbc09c40d98132 0x1e9c4bd83f1076a 0x8b406c885902d2 0x2643e3803110ca) (w 0x99427c8c9c81b3 0x17d409c83590b16 0x180437787550f0e 0x21b41f88791076a)) (q (w 0x1e9c530897b175a 0x2024431885902d2 0x1f1c018886510b6 0x217c04c808b04ee) (w 0x3645a7801d10de 0xc443281c30116 0xf443d140318132 0x24ac28b83bf01fe))) (q (q (w 0x309c757841d0a9e 0x22e4328a6112f6 0xc4419b823710b1 0xed404b868f0dde) (w 0x2140aa8a0b01aa 0xc466881131076 0x21641f886d68133 0x43437040d98062)) (q (w 0x1a44364866b04ba 0x3f42fb8035019e 0x216c40486010202 0xd61da86990062) (w 0x2ef416985bd0c2d 0xacc165836f045a 0x4c442d8809006a 0xed43c387750eaa)))))) (q (q (q (q (q (w 0x1a5c06780fc806b 0xc841b581870566 0x10bc01a8311063a 0x25c5c08483084e) (w 0x4c4018880910c6 0xd1c38e83b50d32 0x3540368154806b 0x1f1c43680d9006a)) (q (w 0xed43778bad0192 0x7641a48858806b 0x1c5c02989d70516 0x215c01a886f15a6) (w 0x1e9c01888650132 0xd65d680c90116 0x145c43280290a99 0x1532014c03510be))) (q (q (w 0x10646ec40359bae 0xd601a8c650a4a 0x11bc014c8650052 0x14843ce405390ca) (w 0xa601480530a9a 0x14e78584d5016d 0x1dfa036c1c515ad 0x287c400408b8206)) (q (w 0x1c42d740999136 0x36655b8650816f 0x23e207bc16d05c5 0x183207cc8851742) (w 0x4362bc80ff928e 0x230a09cc3f3119d 0x9f4339413b90ea 0x50e14d829f015a)))) (q (q (q (w 0x1aa419085b10b69 0x7c1c8870b0d5e 0x150200fc1bf0742 0x6c14d41478816) (w 0x127c402401b853a 0x1acc62c85e08293 0xacc3e482570fa2 0xcfc0068b97003a)) (q (w 0x21da0a6c7d705c6 0x59e2f0809704ae 0x21e20c8c9c710f1 0x2a340b38e370942) (w 0x7406f822b0db6 0x2540a6800d07ae 0x68e27685270a3a 0x2de40dcc0fb012d))) (q (q (w 0x5b470341bf9c6e 0x98c0df41c58cc6 0x6fe04a82950526 0xd1c3938cd709ad) (w 0x230c447842d0ef6 0x147404a814d0942 0x76629381a309da 0x5340ec808d0389)) (q (w 0x68c276851d012a 0x5444d741c58a4e 0x5b42e68b011106 0x223c572877a83b3) (w 0xc40e280d503b2 0x2540a68757037e 0x149c0d184ed0a3a 0x25dc4d7414d8e96))))) (q (q (q (q (w 0x17340d1cd6b1d4a 0x53429382e3111e 0x178406a8b36837f 0x278419f89b104ae) (w 0x11342958ea512ee 0xacc28e85291ad6 0xe7c40f41c5972e 0x7ae5a0815903b3)) (q (w 0x7ac59b8c6303b1 0x35ac226852b0a4e 0x740e2851d0a52 0x1eca0ecc14d001a) (w 0x7ae46a87d702d6 0x11ec02780110295 0x7140f581d90222 0x5342938d6b172e))) (q (q (w 0x46006801d0692 0x3462027c36902a1 0x35ac481414b81ce 0x5b415e8257009e) (w 0x13c4258030809f 0x6fc3bd874b0eae 0x149c0a6801105c6 0x13e0b687508023)) (q (w 0xb8c0278def111d 0xec404088be809f 0x5743d5878d1b3e 0x224c3f687cb152e) (w 0x536008804f0a3e 0x274680805102a5 0xefc14a80810e7a 0x546151804f0aa2)))) (q (q (q (w 0x18a0a9c1030d65 0x1cf2031c079178a 0x54c3b441bf8e8e 0x1e4031815f0f86) (w 0x5440188b19037e 0x26e41df8d9f012a 0x6cc151804f130e 0x261c4e185e31372)) (q (w 0x1454291814d0546 0x44276804f0a3e 0x1acc62c809680c7 0x26e424d81b3012a) (w 0x1c620a6c52309da 0x42406f85ef01f6 0x95c68786e082a3 0x1fe448689f70212))) (q (q (w 0x6640c9856f0ada 0x3bcc006801d0022 0x59a0a6c14d00c6 0x2541eb82c501be) (w 0x256c24d81b3119e 0x53446387d11372 0x1454031800d003a 0x5743e8414d8a46)) (q (w 0x1ea20a9c7af0fe6 0x7404a83d702a2 0x1ecc270815d001a 0x148c03184ed02ba) (w 0x546008851502a6 0x443fc852309c1 0x6e42f0416782a2 0xf5c3f5825701be))))))) (q (q (q (q (q (q (w 0x740a88167012a 0x5340a98063001a 0x1f220a8c0110a2a 0x1efc04a83d7124e) (w 0x5340a98151018a 0x1454031801109da 0x54615985e0829b 0x740b3c34306d6)) (q (w 0x257401e41b9801a 0x1fac12b81b91dde 0x7404a83d701be 0xdec0b087f9001a) (w 0x28cc38441bf86fa 0x222440381bf12ee 0x18c008814d1de6 0x7541b741bf82c2))) (q (q (w 0x3bbc12381c58136 0x3543f582570372 0x55c0ac812500a2 0x25dc1d5870900f2) (w 0x584779800d003a 0x38dc1238bc083ab 0x1c7c0dc86db1dde 0x37c3f5843304ae)) (q (w 0x75404a83d71e76 0x1fe40df89ff0fe6 0x3bcc006801d02c2 0xdba0dcc0630022) (w 0x395a0a8c24702a2 0x21e412b815102ce 0x7404a83d701be 0x6e40318ef3001a)))) (q (q (q (w 0x28cc40f4151829a 0x2b920b3c977100e 0x8840b241bf8296 0x234c006801d108e) (w 0x357c06a81659146 0x1e40ab81590206 0x6e40a88977037e 0x5460318011029a)) (q (w 0x17840dcc0d515c9 0x27220eac36b0566 0x367401e87df0812 0x7541a18eef048e) (w 0x249c3e885190a36 0x2541eb87c904ae 0x5443e987bf069a 0x3400e84ed1de6))) (q (q (w 0x760318011029a 0x7401ece611cb5 0x3362008c011029a 0x7658a8b0302c6) (w 0xb5c3cc80bf0ded 0x1bac63c40bf8cba 0xacc1f88da70616 0x156c2ef88610d46)) (q (w 0x126c25c81b310da 0x2fc06585e70062 0x2b8c2ae85dd10ca 0x6ec22084e709da) (w 0x11042ee8ae3070e 0x2fa0a6c8650aba 0x5360a688650252 0x53207ac5e701e9))))) (q (q (q (q (w 0x3414430414d8aba 0x6ee3b3860282a3 0x3c40f816f135d 0x7565a187b082df) (w 0xd720ecc2bd0a7d 0x121c1a341eb857e 0x88645e8e868437 0x8de42f8b79053d)) (q (w 0x90e4378b290fc1 0x97609181271361 0x9965228b2d1139 0x2c42145c4fd15fd) (w 0x25c463428d9132 0xa4628a89ee851f 0x22d2149ce8d0ff1 0x5b43eb429d8b46))) (q (q (w 0x278a165cb15058f 0x201c4f142cd9d4a 0x2cfc06a828e85a7 0x23bc2ed8b010936) (w 0x1554268835f049a 0x20e42b583851cd6 0x28343018767118e 0x1b340c98199032e)) (q (w 0xb8647385690ade 0x176a02dc05b063d 0xe141c188ef05da 0x13f41958a4b0ad6) (w 0xb8407786c50ff2 0x6640c98b151072 0x15bc36688c7032e 0xb4454742e18ad2)))) (q (q (q (w 0x1f5c03186870566 0xb844f786490622 0x15b42b785690d9a 0x65c0cc8193162a) (w 0x2c0c03e877c80c7 0x261c0b481591bda 0xdfc147868701aa 0x64c58a83850706)) (q (w 0xa3e3eb81970332 0x5a46f682cd1605 0x64c1bf8199130e 0x1f5c1c28383032e) (w 0x65c1478a0c859b 0x39fc24d81930332 0x23ca147ca5d0566 0xc4418c831701b2))) (q (q (w 0x3662b6856f06fe 0x15bc2b4828f0c81 0x18c43e80d9070a 0x64c0cc8197162a) (w 0x15bc2b48640851f 0x149c1a742e1870a 0x15bc0cc864913de 0x20e2171c56d032e)) (q (w 0x2c5406c82e3065e 0x6640c9819705c2 0x18c43e828f11de 0x22f402d428f91ce) (w 0x64c58a80d900fe 0xa3c43e81970332 0x297465e405b80c6 0x65c0c981990566)))))) (q (q (q (q (q (w 0xc44008868680c7 0x38da008c9ef1422 0x18c06c877f18b2 0x65c0cc8193162a) (w 0x16c432822b0db6 0xb8e39087d6851f 0x18c171801111e5 0x23bc3018925162a)) (q (w 0x2834170805b05ca 0x460c98199032e 0x278a147c28f10f9 0x33445818a230f2e) (w 0x1f5c01981690226 0x1fc11c85370daa 0xe141c1837f051e 0x65c0cc8193162a))) (q (q (w 0x16c17288ef10ca 0x1bd441840338022 0x882147c6c51d4a 0xa3c43e80d90aae) (w 0x6640c98b1500c6 0xcc008805b032e 0x1f5c0b487588023 0x2c5403180110f66)) (q (w 0x16c0cc8193032e 0xc4450888f28023 0x2c540318687170a 0x1be40cb81990326) (w 0x443fc805b0456 0x65c58a8011130e 0x1a1a008c1990326 0x36449488ef10aa)))) (q (q (q (w 0x65c0c98b1510fa 0x155c38340338332 0x64c0cc8b1500b7 0x934417428f832e) (w 0x47c6d58309084a 0xc4419587f90a2e 0xa4441c86cb051e 0x6640c98b150066)) (q (w 0x15bc0658929032e 0x1a1a019c5690022 0xa54031887d01b2 0x65c0cc8193162a) (w 0x64c3438b14823f 0xa4a147c199032e 0x20e414783110656 0xa54031811f0522))) (q (q (w 0x6640cb8011162a 0x101403f411f8326 0x64c0cc8b15051f 0x1cbc2254293832e) (w 0x145c6d542e1870a 0x2c5411c893285c7 0x65c0c982911072 0xb8417187f90332)) (q (w 0x15bc36682930566 0xcc08f88650ad2 0x16a019c07f0022 0x2c54019887d01b2) (w 0xce0cb81990326 0x88418880d906c5 0x1fc11c801100c6 0x65c0cc8193162a))))) (q (q (q (q (w 0x28d458c82d280b7 0x64c1bf8199003a 0x441c28383032e 0x2ecc4f1401d8066) (w 0xe141c1837f146a 0x46008805b003a 0xcc58a80030599 0x440cc81970326)) (q (w 0x3434528401180b6 0x1c1a00ec1991062 0x6640c98b15058e 0x8e400888d5032e) (w 0x64c58a803380fe 0xc4402dc1970332 0x64c16540639422 0x4446a81970332))) (q (q (w 0x20e418c803281b3 0x6640c98b1500c6 0x462019c87d032e 0x18b44778cbd01e2) (w 0x15ac2b786530936 0x1014159801111aa 0x65c0cc8193162a 0x1b2031c07f01b2)) (q (w 0x18e442e85bb081e 0x235445288210abe 0x10143a782390022 0x65c0cc8193162a) (w 0x1fc1da875501b2 0x1944479406d80c6 0xc4403184ed00da 0x15bc06c807f0e9e)))) (q (q (q (w 0x6640c98b150ada 0xc440a24063832e 0x231c28387f900b6 0x23544f7883909e6) (w 0x64c01984ed0022 0x132019c199032e 0x64c0cc849b1cfe 0x194c0318011032e)) (q (w 0xb1c019801111aa 0x65c0cc8193162a 0x1fa008c01111aa 0x7412b88e70e0a) (w 0x21f4008800d10ca 0x444868a110622 0xce0c98199032e 0x64c0cc8ea71ddd))) (q (q (w 0x87a02dc011032e 0x16c329849b0962 0xcc41c84f30fae 0x18e0cc81970326) (w 0x186464f82310285 0x168c4988983034e 0x238c473807f0b6e 0x194c24d8e7f11de)) (q (w 0x3443288210abe 0x65c0c980331072 0x1d5400882ef0332 0x8ac36d83b50f0e) (w 0x1fe419b814480db 0x231c02d806d0a0e 0xcc41c801100c6 0x16e0cc81970326)))))))) (q (q (q (q (q (q (q (w 0x238c2aa8e8900fd 0x20e44848aeb003a 0x65c02d803310fa 0x64c0cc8011001a) (w 0x8b42d7401d91ce 0xacc41e87d680b7 0x327c1748b4480c7 0x20e42d1892911de)) (q (w 0x239c1da87550066 0x44006801d11aa 0x6640c981971cd6 0x154424d83a280db) (w 0x28a45a284090566 0x20e42d18581193e 0x239c1da87550066 0x39ac008801d11aa))) (q (q (w 0x760cc8193032e 0x283400e8063151d 0x1fc73581a700da 0x64c0cc822b0db6) (w 0x440068865032e 0x5b425086808023 0x22ac3e18d3304ce 0x1c406a82e713e6)) (q (w 0x39ac5848083004e 0xc3c4fb872b03ce 0x5fc0c5818d0312 0x20c58489d11a3a) (w 0x137400ec0c1004e 0x72c24c844e8067 0x1b6046848280c7 0x1ee03d895d080d)))) (q (q (q (w 0x1ea046c40510e1 0x654139407b8022 0x209458580d983ea 0x994522887081e3) (w 0xe042308d028233 0x39c424f86be823f 0x1b6c2418a010542 0xd1c115824d0e3a)) (q (w 0x1b4403f855d0c46 0x36a20a1c37d0192 0x26c42aa860304ae 0x27cc0a2c72b0e06) (w 0x101c3b983d08327 0x65e5a489d6832b 0x122c2a841998022 0x13740ca421f8332))) (q (q (w 0x1b20cac4070a96 0x21401781950936 0x87c0648b670006 0x6560cc842501aa) (w 0x341e7884f0991 0x1bc441c41998022 0xe4c5db899f09da 0x62c0c4818d0e56)) (q (w 0x7dc51084e91c76 0x101c3d1814f0106 0x70c1e6807f0332 0x330c22f844b0396) (w 0x3ac00680c10aa2 0x656008819501de 0x6663e582151135 0x30405c80631a65))))) (q (q (q (q (w 0x65c0ca41f781de 0x13c23841958022 0x1b443c78ea500c2 0xdf41c084630846) (w 0x263c61284491aaa 0x340ca80c100c6 0x65e03f80ef01d6 0x207c250816d0cc9)) (q (w 0x6540608e3b04ce 0x8560fb80ef01d6 0x102410a8083032d 0x85623186d0832f) (w 0x3094224821f86fa 0x3ac030898f0182 0xd9a110c0ef0106 0xe242ba84070786))) (q (q (w 0x79c46b821b0e52 0x223c46c88790472 0x35404180630442 0x340ca80c1084a) (w 0x65c03f81f701de 0x5b420f8dbc80c7 0x18c71d8267103e 0x3ac0ca80c100fe)) (q (w 0x13746aa406381de 0x223c15e828e82db 0x6543e9806310c2 0x1fc0d38aaa832f) (w 0x2cc440589f30e06 0x3b403180c101aa 0x3043d286aa83ef 0x90c44e42218022)))) (q (q (q (w 0xacc1f88b7f0442 0x109406a829f046e 0x1f645768894846f 0x21ba11bc237034e) (w 0x2dfc15983f10442 0x8dc42c885f080a 0x1bbc30189a1084a 0x18c2ae807f076a)) (q (w 0x2c943988da28443 0x7dc1e78220846f 0x1f2a0fbc1970786 0x205c3aa84a11046) (w 0x1bc1e0857f076a 0x44064844b070e 0x126c40b421f843e 0x205a10fc0c9043e))) (q (q (w 0xfdc03f821f1b7e 0x3240cb819501aa 0x3cc010802f02da 0x34041e884e30182) (w 0x11220b6c06303ee 0x5b40cbc3810796 0x55a0b6c0c103ee 0x2141e881f789c6)) (q (w 0x3040798d01032e 0x2c2c0a2421f80c6 0xf3c27186f513e6 0x18c06084250882) (w 0x2a64747422181da 0x26b4492864d00de 0xf942f38b7f0c06 0xf44695846d07c6)))))) (q (q (q (q (q (w 0x202c4f981890306 0x304212814b0dea 0x3b41e18063032a 0x2212121c2210916) (w 0x13d40db41398272 0x21843d3885f0fd2 0x99e0418c1684cb 0x122c24785eb0486)) (q (w 0x5b60b6821f0442 0x5b41c0826707a1 0x175a0b6c21f0442 0x30421289f3028a) (w 0x8ec5d0421f80c6 0x8863d888d710f2 0x1b0c363886111b2 0x10244ae82438456))) (q (q (w 0x65410f802f080e 0x13a423084ed00c6 0x87e008816d00fe 0x189c6df8681086d) (w 0x101c1f489150772 0x1f742a480c9005e 0x87c0788b0b0882 0x13a40ca80c101aa)) (q (w 0x44031816d00fe 0xc0318b66843f 0x97c2cd4267843e 0x236452a88d70d7e) (w 0x181c0ed86c315ea 0x110420388250812 0x6540608267091e 0x5b403f84e909da)))) (q (q (q (w 0x1024121426780c6 0x654247840700f6 0x18c23084ed02da 0x87c001826701e6) (w 0x13a403180c100fe 0x654274803302da 0x13ec4d6400382da 0x210c16b846d009a)) (q (w 0x63439589170cca 0x2ab4384818b0312 0x30468e89f304ba 0x1fc08a8103032a) (w 0x101c2048129024e 0xc0a7816d0aba 0x2c9446f403380c6 0x754037823b1036))) (q (q (w 0x120c24d8dbf1b92 0xd1c1da871d0eaa 0x1024212843f12ba 0xdf4368404d8022) (w 0x36fc026844b0b96 0xd1c38e84830936 0x1fc01980ed0192 0x30421280d5080e)) (q (w 0x53c0b68063032a 0xe001811509be 0xe24247821b0191 0x109406a80030067) (w 0x123c5b3400380c6 0x26b2026c063005e 0x9ec159870d142e 0x24944d08a99053e))))) (q (q (q (q (w 0x1cac40585e70c06 0x1c0c0d3871108da 0x34744f98183103e 0x65406080d51352) (w 0x1fc0018c2500c6 0x1b0c23d8a62824f 0x2754430421f8106 0x21742c3888f168a)) (q (w 0x1d5410f86bf04ea 0x1fc30183b51342 0x28145a2879a843f 0xacc126821311ba) (w 0x235c35f829f0542 0x180c4d0807f10c2 0x252c311895c8487 0x2f042f0829f049a))) (q (q (w 0x26842ae822d0476 0x75a133c0110c06 0x1e6c30d876b00b2 0x3e42f383110692) (w 0x3804323864d187e 0x99c2c3835b0b42 0x1d5430189250812 0x16611586c7076a)) (q (w 0x1d0c2d08a270e9d 0x3a9429942678b0e 0x1641338239121e 0x19941da875500fe) (w 0x2e7420486c309da 0x1b0c33284ed00de 0x102410f8c250486 0x5b40268083080e)))) (q (q (q (w 0x3540ca80630006 0x1124231814280b3 0x16409380ed0287 0x654060842501aa) (w 0x1660018c2500c6 0x52c69584ff1359 0x3b40ca80d5043e 0x20cc3c78063089e)) (q (w 0x16422684610702 0x64a093c0c10006 0x101c0a7808301e2 0x18c21281270812) (w 0x113c076816d009a 0xe060800300b2 0x397c2258465023d 0xc040814f073e))) (q (q (w 0x6240c58195103e 0x13600880c1031a 0x52c1cf818916a9 0xdec1f3819701da) (w 0x100c0ab805d07a2 0x16600181950182 0xbc1cc837d0891 0x1c4202ec0c1091e)) (q (w 0xc0268d1d073e 0x9c4e880810aba 0x101c04181950182 0x72026c05900ba) (w 0x101a00ec195029e 0x109406a801d0066 0x7da00ec063009a 0x76026801d0806))))))) (q (q (q (q (q (q (w 0x514311895d1cb9 0x6542128d1d103e 0x19b43c0855d0062 0x741fe81570252) (w 0x4406080630006 0x106c10a895c8067 0x39640ea404d8022 0x126c6df804d1cc2)) (q (w 0x3b421280c90906 0x19b41a3871d0066 0xff4031819501aa 0x6c2019c003003a) (w 0x236446b8d5f0382 0x1b1c08188a311a6 0x11843c740598456 0x4e4258857705e6))) (q (q (w 0x4bc03d84630876 0xe541a38727084a 0x105c026834d02c2 0x3b402780591cc2) (w 0xc40ca80c101aa 0xfec1fb807f00c6 0xc00e83fd02ae 0x50a02cc033184a)) (q (w 0x1ae202ec425089e 0x51402688fd15b2 0xe7c0c58189031a 0x44408986f50296) (w 0x309402e80ed00b2 0x741fe81570066 0x18c00180310aba 0x35421280c1032a)))) (q (q (q (w 0x7620982368007 0x1c0c39581a70cf9 0x44530403393e6 0x16600889c0809b) (w 0x6ca02ec01113ad 0x445e440638022 0x2e008800a80f7 0x6aa003c011000d)) (q (w 0x4426a40c18022 0x47e008882881e3 0x26f2093c0111b3d 0x446b8412f8022) (w 0x50e00886f68273 0x3c2a0a2c0110b11 0x44496414f8022 0x64e008843c82db))) (q (q (w 0x26e20cac01109c1 0x4408d41978022 0x6ae008833e8237 0x20520d8c0111bb1) (w 0x444ae41b38022 0x7de008820c8383 0x1c92106c0110555 0x444bd42158022)) (q (w 0x8de008863a843f 0x26fa01bc011006d 0x4456742438022 0xd6008803484cf) (w 0x14a0e1c0110385 0x4405f40538022 0x15e06f80568023 0xc4405fc10303ad))))) (q (q (q (q (w 0x8b4188861684f7 0xa46159836f06d6 0x1a1c383845d0501 0xd9a140c38f051a) (w 0xddc1b9807f03ce 0x12843e6429390e6 0xb1e07f857c8557 0x3fc1bb83711589)) (q (w 0x2f3a165c841114e 0xa4c45440ff81fe 0x6ee0dd85d88527 0x229c1bb837101fd) (w 0xb2c0e5885a81ff 0xaac24042938526 0xdd41b8860313e2 0xdd41bb81ba8557))) (q (q (w 0xb3612681bb8526 0x229c1bb8371058d 0x3bc16682b1033a 0xb2c42d82ab113e) (w 0x3fc45642ab9146 0x35425e835081ff 0x6742bf82b10c4e 0x179c593857d1222)) (q (w 0x1a4c301871d049a 0xdc445383470376 0xaac149837506ee 0x3fe165885b01fe) (w 0x178404b85e7195d 0x2b6c1b341bb905e 0x2c6475289ae8527 0x1f40ad42ab9bda)))) (q (q (q (w 0x35ac4bb850a858f 0xb3625886528597 0x1cb426c8a8b0ca5 0x104c0ea42d3876a) (w 0xed439682d30a8a 0x77e0ef87d283ab 0x3fc27884ef1799 0xb8e5bb806285c3)) (q (w 0x1012172c15f0ffd 0xbae1a982e987e2 0x1b8a176c4091439 0x179c23642f381ca) (w 0x12ac45c42f7849a 0xc9e25084d8863b 0x15a172c2bd05c9 0x148402e432f834e))) (q (q (w 0x6c219ec5510a9a 0x3fc0f041b19872 0xcfe07f849c83c3 0x19da1a0c0ff0ce9) (w 0x3fc287434981fe 0xd4607f8378869f 0x283a1a9c0ff0e01 0x3fc335435b81fe)) (q (w 0xd8e07f866e86bf 0x33aa1b4c0ff0c5d 0x3fc574437181fe 0xdd607f884486e7) (w 0x349a1bbc0ff0ef1 0x3fc749437981fe 0xdf607f8a9286f7 0x2a7a1bfc0ff0b65)))))) (q (q (q (q (q (w 0x3fc085438181fe 0xe0e07f87848217 0x6b21c2c0ff1779 0x3fc29d41ad81fe) (w 0xe4607f85ec870f 0x178200fc0ff003d 0x3d42f040ff849a 0x3406640f58c02)) (q (w 0xaae00682aa819b 0x13221d1c00d0cf5 0x342f943ab801a 0xa2614488b2875f) (w 0x1d3a1d8c25b0179 0x6dc3d343b78232 0x19fc47f43b990c2 0x240443488971102))) (q (q (w 0xf0622084e6877b 0x421adc35f06b5 0x321c52643c9888a 0x4bc2a843cb900a) (w 0x1744462412f8a9a 0x37c30785e1068e 0x15c42dd43cd858a 0xf3e1da87290eaa)) (q (w 0xbea052c5e70149 0x225a025c2f90096 0x5ac3ec42fb962e 0xc6c00743d38f6a) (w 0x38dc1ab82f88637 0x180c11589a10d06 0x35415043e184ae 0x97e12f88b487c7)))) (q (q (q (w 0xf965cb872315b1 0x1fec36d81a7053d 0xb1406a807f0456 0x584730880115ca) (w 0x3d21f4c00d0062 0xc25882c51162 0x2b9416589b101aa 0x3cd46b58e9712ee)) (q (w 0x3c1cf8ac88597 0x35ac79a82cb07d7 0xfa4006803102d6 0xfa622a84be8597) (w 0x168c38183cf14b5 0x2c723883903ce 0xfa403f8245045a 0x37ec2f0400b831e))) (q (q (w 0x29fa1f4c2570efe 0xdb41dd8217027e 0xfa40c7800b06de 0x39c08180cd1e02) (w 0x2b940ab80d50006 0x2e177808112ee 0x39846b58f3507d5 0xe544d987ea827f)) (q (w 0x2044bb800b02ae 0x5ac0068031027e 0xe7a005c2cb02c2 0x398209fc15908f6) (w 0xc6a0b5c539069a 0x6bc09f8f35010a 0x2e005816b1ad6 0x241209fc0c50fa5))))) (q (q (q (q (w 0x2b2440f416b9ad6 0x2c6b58f350296 0x357c511881e8297 0x6be4bb82ef0daa) (w 0xc8c27e877f0de5 0x21e409d88c30fea 0x474233852c842f 0xc410b88df02ca)) (q (w 0x2c43c813b001a 0x39d41b5411d819a 0x85c46f8ef306da 0x34018811d04de) (w 0x35400481af02ce 0x5743d8807902b2 0x2c09f814b0fea 0x85c1a188de823b))) (q (q (w 0x4ee12382451cae 0x30b409d81c50775 0x1e40ab8051023a 0x25dc00680310012) (w 0x5743d881af02ce 0x2c09f814b0fea 0x1fd40ae87b1037e 0x146005813f0296)) (q (w 0x1e60cb816d05c5 0x1caa08ec08101a5 0x9740c18011122e 0x4ee08180311466) (w 0x3409d804d0239 0x47666a897700a2 0x29c409dc6f502a9 0x4ec187414b8252)))) (q (q (q (w 0x4ee4bb86d502fe 0x5fc0a58e4f0411 0x25dc09d81130daa 0x91c142811e82cb) (w 0x594180836d06d6 0x14408e8eb70276 0x47e56587a2823b 0x1faa08ec051023a)) (q (w 0x2b0a09dc7a902ba 0x8ac0d381e70476 0x5963d087fb0ffa 0x12f43dd8a3701e9) (w 0xfa42a6849b0916 0x248c2a840f581aa 0x57407a80bb00ba 0x35409d83e902ca))) (q (q (w 0x40c088805502b2 0x2c09f800d0062 0x14400480cd023a 0x69c38d4055940e) (w 0x20143da40bb8f9e 0x126c25e87bb146e 0x1c402d40f58aa2 0x165406987b50422)) (q (w 0x12dc0ca854d025e 0x16e07a805d082a 0x4bc06980b70ff5 0x201205bc05d096e) (w 0x20043fd80d3858a 0x2dc2a8849b097a 0xc402d815d0476 0x144005813f001a))))))))) (q (q (q (q (q (q (q (q (w 0x26d202ac055023a 0x16e1ee82111b16 0x156028803500a9 0x2de3de815d1005) (w 0x8ec30785f70721 0x15343f187a10936 0x3d627684f709fa 0x1f8c3d0823b0709)) (q (w 0x4ec0ae87b68277 0xa342e385f70bea 0xed43c3875501ea 0x1e4207ac00d0062) (w 0x13b424d828d1c02 0x3d4204854f0aa2 0x3401882c502a6 0xcdc19c80b70622))) (q (q (w 0x15430a805107ba 0x2de005813f023a 0x4a4101817f0295 0x15405b86d50f02) (w 0x20040ae87ba80ab 0x15341338550816f 0x2c09f80b7097a 0xd402a8051023a)) (q (w 0x8aa005c07f00a2 0x200a028c6bf1786 0x35414f4055815e 0x1ca2057c1a70796) (w 0xddc0c340b78d7e 0x60c0c086b881eb 0x1eac0ae87ec823b 0x57c721413b8546)))) (q (q (q (w 0x4fe0c6818b0312 0x5ac0a5c00b009d 0x2c0f681a282a7 0xfa0a5c1530296) (w 0xfe04e80a103a2 0x52e005814b1091 0x316005813b0189 0x26bc00781690055)) (q (w 0x3cd46b589e50016 0xfa005c14b018a 0x279425d806307ce 0x107404087a30aa2) (w 0x241a005c00b0296 0x63408e403f8b56 0x86451c860280c7 0x14f410085b4818b))) (q (q (w 0xd4c2c985bb030e 0x52e2fa8bd906e6 0x103c4e486350b25 0xb0c15c85470296) (w 0x1e4450187550eea 0x52e24f8607076a 0xb720a9c2db0ff9 0x9c3ca415d9766)) (q (w 0x43e0878cd482bf 0x57e0aa815f02ad 0x391c2a081fb1a9d 0x9141b284090e66) (w 0x191404d809d039e 0x26c01081588137 0x57c088872b00fa 0x232c04b8347133a))))) (q (q (q (q (w 0x21a406f810f02ba 0x372404a8645001a 0x25e3ed85390016 0x2b9404e802101e5) (w 0x353c2a084090102 0x43c0ae8097172e 0xd1c4ce85391b92 0x25e0058645001a)) (q (w 0x353c2a08409080d 0x267429c8dc9172e 0xd1c38e8a850712 0x2c04a800d10d2) (w 0x1ac322815d07a2 0x25c033872b00fa 0x15cc00f40678fb6 0x1e444808d4f049e))) (q (q (w 0x44c47f83e51102 0x37442f0829f0282 0x109c03382b302be 0x2394415815d1196) (w 0x280c06f85391b92 0x2a1411586db0c0e 0x2541a3871d0a6a 0x191400688690016)) (q (w 0x43c04b80690fb6 0x19e2fb80f4803f 0x7e0a9801f08ed 0x1244159838907e9) (w 0x1a606a8003053e 0x125c22183970e55 0x2b92035c781092a 0x126c6e487b700d2)))) (q (q (q (w 0x7c29c875d1b46 0x21a403f88f5034e 0x8ac36d83b50e5a 0x1f60068603164e) (w 0x25e7798f011c8d 0x161c44081dd06fd 0x2a425484af0e52 0x104c3c181b70476)) (q (w 0x24040b980970f6e 0x69c3ed801f00fa 0x1cb4434807f11ea 0x1f600683b50eaa) (w 0x126c6e4806900d5 0x1edc0b9809680d3 0x1f4465806913ba 0x8ac36d8603164e))) (q (q (w 0x21a447a807f034e 0xed4396801f0a72 0x33e4723406b801a 0x1ff47808cf51ba2) (w 0x1edc03589011272 0x1f4465806913ba 0x180c39686db164e 0x7c29c83b50456)) (q (w 0x1fc47a81a70fb6 0x2402034c00d10d2 0x12c400f8ad90eba 0x1ff43ed806911fe) (w 0xf0432d80f280d7 0x250454c84ed0bd2 0x24041da872d0eea 0x4545d9815515b2)))))) (q (q (q (q (q (w 0x21a400f806b1196 0x1a447f84b1001a 0x1d7a035c7fd0fb6 0x77406785e10162) (w 0xd4403386370d2a 0xf6c22e81c7069e 0x250454c850d074e 0x1dd407e81010696)) (q (w 0x12c416286990e5a 0x239441584cb076a 0x1a447f807f003e 0x9dc00688690fb6) (w 0x22c4170406780d6 0x250454c850d075a 0x1cb43ba8101022e 0x19c46583b50d32))) (q (q (w 0x21a4162801f11ca 0x1a447f84b1001a 0x19e03582770fb6 0x353c2ac85e90d45) (w 0x7c0d581131202 0x12c40068869058a 0x1ff43ed806911fe 0x1042035c88100d6)) (q (w 0x19c440806b01fe 0x1f6c03488ff058a 0x19e3fe800d10d2 0x55408889e50e55) (w 0x35406f88bb1ad6 0x3443487fd00ce 0x79417e40678fb6 0xffc4408311020e)))) (q (q (q (w 0x24044d38349161a 0xe942f384ed0702 0x1e44329874d0c0e 0x23944158a590c1e) (w 0x12c4162807f003e 0x36c033806911fe 0x1f6c006886901ae 0x17ec13e85e080d7)) (q (w 0x40203ec3530ede 0xe941d684d90d36 0x12c4162879100fa 0x1f6c03488ff00d6) (w 0x239400f800d10d2 0x19c28385050a02 0x1a447f84b10c1e 0x194c00688690fb6))) (q (q (w 0x1f6c03488ff0962 0xb3447f407d803e 0x25e00f87db00d2 0x3f409a813715e5) (w 0x1b64369869d134e 0xce41ff409b9c6e 0x141c480809b1102 0x19c035807d012e)) (q (w 0x1a447f82c50962 0x7c00688690fb6 0x5c00c867c80cf 0x1ae18a81bc80d3) (w 0x22a03eca630ca5 0xe0c436408b8622 0xa0204bc86710c6 0x16040a5409b8632))))) (q (q (q (q (w 0x2a62818386813b 0x8a200dc6b50035 0x1d1447640b18472 0x36e2938c82819f) (w 0x3ce2b185650b75 0x6a07ac3410d75 0x7ac18a83130482 0x3f618881d68037)) (q (w 0x179c2cd855308d9 0x4060f187ad0b52 0xe4a087c1750dfd 0x44628a820d182a) (w 0xfa08ac2370725 0x269400d4117857e 0x219c12b8537057e 0xed437788e1104e))) (q (q (w 0xea00dc6031342 0xd5464f85c9040a 0xee2c082c9059e 0x1694328833f0689) (w 0x2e40c385270b42 0x1f043ec8b93193e 0xae3ed802b0faa 0xee3a7803b0809)) (q (w 0x13409389bb1255 0x1dc4389404d8a4e 0x9041b041358cf2 0x206447d41378576) (w 0x20ac52d88368283 0x64a0a5c17702f6 0x1f220a9c54d0f1a 0x9c202bc88500ae)))) (q (q (q (w 0x57e001815d9a3a 0x4bc0c980f10a9d 0x90c261819281e3 0x7c46c415382a6) (w 0x5965888886803f 0x21a47298a5b10dd 0x19c46c41679736 0x8b4627829e80cf)) (q (w 0xda20b5cba1034e 0x280404b416d8816 0x5d627683b882e7 0x276005809d0129) (w 0x5ee12c825103c1 0x94412f838d03c1 0xa84466858504b2 0x21fc43d81a711d2))) (q (q (w 0x2c9c4d0888110ae 0x69c02b418d8c06 0x1f24069888480af 0xd8c34440d390fe) (w 0x203c109407780ee 0x13b444388850e7a 0x194c3a6832f0812 0x3cdc3e480b9105a)) (q (w 0x21fc3f589770042 0x8ac36d887904ba 0x1b9a0c9c0810f02 0x342ae8193122e) (w 0x2b94001807f00ce 0x48c06680810cda 0x5920c9ccd719aa 0x27dc67c83431ace))))))) (q (q (q (q (q (q (w 0xdac12382450622 0x69c43f416586de 0x21dc0b282b3053e 0xed43c3822b0db6) (w 0x2b9406a807f00ce 0x66c0ff8cd2832b 0x1241b3859d0ac2 0x1ca400b8077033e)) (q (w 0xdb40b5822d12e2 0x5e412782550622 0x245c0f380bd03ae 0x1fc57280d5032a) (w 0x1a0c36d86c70326 0x21c3038af50456 0x27720b5c06719ae 0x97456480ed1e6e))) (q (q (w 0x205c05c41798f52 0x2144d88a331e6e 0x5e40aa815701aa 0x64e3c08347133a) (w 0xc440aa847306d5 0x95c48b82230206 0x6540c98878832b 0x19c11586830db6)) (q (w 0x2140ae419380fe 0x5e40aa81570006 0x5763c08347133a 0x1c440b82e70955) (w 0x5e60aa815701aa 0xc29a8ac90f85 0x48c0668271084a 0x1c740ae81e702f2)))) (q (q (q (w 0x1e0403f8067068e 0x342ae80110172 0x1fc110816b0326 0x5ac11586c700ce) (w 0x252c6d188fa82bb 0x22c0aa4179834e 0xa8415980d506d6 0x632045c25715be)) (q (w 0x13bc0ac8a9b01aa 0x6dc1ef807100d2 0x15cc1d089d30f9e 0x2764474887f158a) (w 0xd1c4ce83b5001a 0x21ec3018b270d8e 0x1fc0ca87a910ee 0x21e411586db0d06))) (q (q (w 0x1a0c03f8067032a 0x5740b5822b0db6 0x1e6400186e682bb 0x1f920c9c15702b2) (w 0x1fc0c980710176 0x8ac363800d0aba 0x33205dc15d02d6 0x31e34f87f7018e)) (q (w 0x57603f822100cd 0x343e780710325 0xdb20b5c07f0aba 0x1c4116815704f6) (w 0x8ac363847d0e52 0x22410341a383ce 0x332c66a81748113 0xc9a0bac00d0246))))) (q (q (q (q (w 0x1f1c20380b90812 0x2b24042802f01da 0x34430817513e6 0x31c0b9402f8f02) (w 0xf0c1b38b9b029a 0x15741a3899d005e 0x1fc729806710c2 0xba0b9c633001a)) (q (w 0x267457a859d0786 0x1fc72983470c0e 0x19c0b9886f0b46 0xbfa017c0bb001a) (w 0x1a0c12988db09a6 0x42c1d841738456 0xf1c0b9818706ea 0x2e6c45a859f0b4e))) (q (q (w 0x181c57a880910c6 0x5ce43381a90342 0x18cc0638b9d012d 0x31141e74097801a) (w 0x13cc2d18a5b051a 0x68c0b9809710de 0x19c2ae807f1ca6 0x217c430885710ce)) (q (w 0x4242184097801a 0x8ec00e41758fd2 0x2ec0178096803b 0x25e2ae80c6805f) (w 0x1fea05dc1a70345 0x1e4a063cd0710a6 0x251433241a18a0e 0x168c0d041ab863a)))) (q (q (q (w 0x1a7c68687f68343 0x1b6c59380ae837b 0xf320dfc22b0c06 0x160437241c5894a) (w 0x4460888114838f 0x1b6c0ca8e810115 0x16208ac22b0d06 0x1fc08a80d30936)) (q (w 0x6c43218640839f 0x411b84ad0a9e 0x157408881cf091a 0x22142c088e8839f) (w 0x2c9c006811510fe 0x12d406941158c06 0x17246cb879081a7 0xed43aa8581058a))) (q (q (w 0x78e08a807e83a3 0x68c47f81d10fb5 0x2fc0ab41d1834e 0x1c447a88fb154a) (w 0x84411687e503a2 0x440e1807f01a6 0x8ac363855d03c6 0x82402d4011801a)) (q (w 0x380411880c480b7 0x68c0e8882b11fe 0x2244b840bf834e 0x168c0f3899114ca) (w 0x23ec38d87b50622 0xf7441388f911ea 0x33c1e887a3017e 0x126c05c80d316be)))))) (q (q (q (q (q (w 0x16c19e80351e6a 0x1834008807f022a 0x1dd43aa822b0d8e 0x181c57a83b50f0e) (w 0x4bc26180f08023 0x2e241768452806b 0x27640da838900e2 0x23343e788871102)) (q (w 0x1b6c363816b0116 0xed43c387550456 0x16e03f860715ea 0x23d447d85970ff5) (w 0x16c0d38a7510fe 0x34029820900fe 0x8ac34183470e4e 0x16e01a83b50f0e))) (q (q (w 0x68c47f832f0fb5 0x8ac36d81a700ae 0x226005809480af 0x64a045c42d0375) (w 0x157408a8081001a 0x15c1e9409580fe 0x8ac363815d0112 0x15e03f802f012a)) (q (w 0x56457280710f9d 0x21fc0d3818d01aa 0x1b1c0068097032a 0x25611586830db6) (w 0x9c204bcd6110f1 0xc0668097032a 0x3354572866d0246 0x1a0c36d855d0102)))) (q (q (q (w 0xbc033807f0456 0x21dc1598164812f 0x1e1c0d380bb053e 0x1fc11586db076a) (w 0x232205fc09700ce 0x31643f88fb018e 0x25c06281b9017d 0x15c04a822b0d06)) (q (w 0xbc044806700fe 0x64405d83d280af 0x8ac363805702ba 0x15e033807f005e) (w 0xc84080824d0e09 0x2c5cf40959322 0x15c018802e812f 0x8540e7402f801a))) (q (q (w 0x16c0084057805e 0x22a008c057005e 0x164437405781be 0x8c2a684ed065a) (w 0x8e00680290fd2 0x217c256810901f9 0x21a401487e90222 0x8c000807f001a)) (q (w 0x44436802f10ae 0x37cc5884001801a 0x443783231452 0xa43f488570b02) (w 0x21a44368867005e 0x4400683b50f0e 0x410a802e8003 0x217c27e81748047))))) (q (q (q (q (w 0x8c437803500fe 0x4401487e910ae 0x6000802f001a 0x90411e83130269) (w 0xed429b86870eea 0x115c4fa4011857e 0x1aa43b6870b0bf6 0x209c18a83130d5a)) (q (w 0x5242c5858d063e 0x2272011c563093e 0x224444a888f013a 0xa6a017c0011022) (w 0x1dd476d8adf05ee 0x154c11586db076a 0x2c9c2c081a70af2 0x22e1f8805b8c06))) (q (q (w 0x44388295112a 0xacc0a2852c813b 0x13ec3a784050622 0x159c2b085d48177) (w 0x7bc05680f4817f 0x11c00a817703fa 0x258456f829b053e 0x1ac2023c1a70b5e)) (q (w 0xc5456f8313033e 0x11c43f882704ae 0xc7a056c239063e 0xd7a023c239008e) (w 0x16bc51582a1002a 0x7743588671034e 0xad402582f902ee 0x8e405683570576)))) (q (q (q (w 0x5612b80bf0112 0x1bbc056ca6b1325 0x12c1af40c5876a 0x8bc1508a2b01c6) (w 0x31e5b082a08097 0x2122066c2090545 0x28b43f040cf8102 0x87439b40f18912)) (q (w 0xc6437c86db0d06 0x3f611c85ba81eb 0x10b41598cdd0d25 0x1012080c877080a) (w 0x4260008871115e 0x443880530549 0x1f6c17287fc8223 0x1ab412c85fc822b))) (q (q (w 0x1bfc0fe806903c2 0x161436f82b50162 0x21c404681a70b02 0x21fc4ec88e91102) (w 0xa54000880d10f6 0x8ac36383b50dde 0x1fc3018767164e 0x2e842df8db080d3)) (q (w 0x225444b8adb1226 0x2bb43ed4123852a 0x1a409183b50dde 0x2c9c3038af500fe) (w 0x411586c70c06 0x2e841aa8ade825f 0x4d612b8705034e 0x16840858ce714e9)))))))) (q (q (q (q (q (w 0x1bfc1128187034a 0x292411c8405026e 0xc4c18a81350036 0x245c382810f0622) (w 0x2fc091812f03ce 0xa54000806904ae 0x1b1c1da87550dde 0x1d9c593822b0db6)) (q (w 0x1fc3038af50c06 0x48c438401b8c66 0x2c9c11586c70002 0x1fc3038af50c06) (w 0x176413e869280d3 0x38437f847f03c2 0x69c562858501c6 0x27644748881031a))) (q (q (w 0x1b1c14a887b10fe 0x180c3b38b270456 0x11a070c06900fe 0x1bbc47a8015057e) (w 0x1a0c36d86c7076a 0x1fc30187670456 0x224070863300d2 0x31641f040158036)) (q (w 0x38400a81e7122e 0x1a403f801b0112 0x10240388406802b 0x2d4c05883890786) (w 0x221c0d38ac51712 0x1d5443f89d91102 0x2c9c11586c7076a 0x1fc3038af50c06)))) (q (q (q (w 0x1fa00dc01500d2 0x6c00a8069018a 0x79c09a8140808f 0x12c04440c584ae) (w 0x11c07a8319034e 0x314415890111ea 0x5400d8257017e 0x1a0c3b3807f00d2)) (q (w 0x8ac30186c70db6 0x6e0bb810e802b 0x11e3d584131775 0x12e54286a702e1) (w 0x6f2034c14f0549 0xa5405fc69f0c62 0x3862ae80c5802a 0x16dc329845b0bf1))) (q (q (w 0x3d6084807e81c7 0x34a084c0010eae 0x157407a800b018a 0x34dc0348884818b) (w 0x168c53287550812 0x21fc0628887076a 0x1fc11c80f51102 0x1a6084800110e2)) (q (w 0x23fa062ccd50f51 0x23944158e010022 0x2254045889a81a7 0x8e407c408b852a) (w 0x5404589a501a6 0x8ac363863300d2 0x120a045c00100fe 0x2f42fd829908ae))))) (q (q (q (q (w 0x2cf465a80450ee2 0xb0c15c8231071a 0x127c5268a2b021a 0x16041568ba105ce) (w 0x223c44d81a700b6 0x18cc4088891112a 0x1b6c36383b50eea 0x2c9c1a3871d0456)) (q (w 0x1802022c1e70c06 0x301c24f82bf0046 0x11411c80b701f2 0x1bbc3198015052a) (w 0x8ac36383b50eea 0x22400083470e3a 0x7c034807f03ce 0x42011c0e10116))) (q (q (w 0xfc36b88f11bea 0x1bbc0a58015022e 0x15ea008c069076a 0x168c514859d0786) (w 0x225444e889b0b02 0x2c9c11586c70022 0x79c3038af50c06 0x41da86ef077a)) (q (w 0x1fc03482950046 0x4017889a8023 0x23ea017c0110046 0xfc0a4823905aa) (w 0x10e201fc11700d2 0x224017803f123e 0xed43aa8011003e 0x46000802300fe)))) (q (w 0x1ab41bb876d01c5 0x34fc11a8231030e 0x1d5434183cf171e 0x22541da822b14b6) (w 0x20440088615002a 0x22742d1888f1122 0x1a403f81e70046 0x17c001112e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,1728663),(3,98967590600839),(5,1761313),(6,1581239),(7,657604719695413264),(8,136354475753527),(10,12483190839),(13,166030618255395),(14,37782879903088130341994513),(15,15033253921),(17,139103254822967),(20,123707273224246),(21,275393405003074902071780690100717527635624499362365464),(22,8265006136765312401441),(23,1008908575407792160),(24,12214255649),(25,55011511863305574212485167),(26,16711950555),(27,136902151209131),(28,10335993991),(29,61147003124510512802469183314960072736),(30,123155772473377),(35,111228259602857261540319296),(37,67299104110882479277813044835885744144),(38,9335169517713907490961),(39,123158188490785),(40,67706560945637868213493782),(41,16711950493),(42,1135043456009134108),(43,75259875432023017860251673),(44,16980386008),(45,4464575969038682218543),(46,15101231313),(48,136351723864161),(49,9298275986130812846194),(50,981848498159411250),(51,15033966698),(52,12482723895),(53,27586980878749665626088987342541916282733447168034),(54,48384350765078),(55,1139547609688113266),(59,1254459670602641915910),(60,139103322169489),(61,1121530462735098056),(62,76170591758937147069628448),(63,46),(68,704545),(70,7084387425724754419744),(73,292766414526480413),(74,517290349550174368700421399891267817955362),(75,100065894088737),(76,1116998271174115361),(77,2535598340524221206903788348391456),(78,9150422796615377412143),(79,7674615729923577430152),(82,124252666609747),(84,170161124192868127677012247563640565563426),(86,96723363020949898653982752),(87,886458767811997354467439075375),(88,1360122824748220430),(89,1360192650246144014),(92,14362820694),(93,5132066191571326370296723015065632),(94,481917599077490714),(95,9335174021861546049650),(96,139104932864208),(98,102264916623376),(99,93694149353598761967149078),(100,14362787926),(101,1099002568590942322),(102,9298172442923009318945),(103,123158188384289),(104,869294244422115472),(108,6715421081181619306611),(109,139103321694353),(110,842273747645841542),(112,139104932544567),(116,19647221496230696597069850),(120,76165905596838352722984992),(121,24696889392),(123,1008911876157349921),(126,1657384043480096815),(127,98410049232918),(128,338959789487158314220746900897493969920032),(135,1360122824748253219),(136,1121520014756102177),(138,11806618826994461663287),(139,9298276008116145823799),(140,1135012671697158205),(141,1139513522344231051),(142,76171477031510404481728626),(143,15100682379),(147,123709286916241),(149,990912328974688403),(150,292759817054060569),(156,1121502422503882887),(157,864776900026048537),(158,436899197003243549),(159,5387070839943407607837),(161,986406526230118514),(163,1585320401323098189),(166,986406528108871734),(168,76170591596771825752129568),(169,136904298946705),(175,1017896538175750258),(179,9297996782743581016111),(182,517249969341432039186687958167428707000392),(183,67706930105748257946779681),(185,3691683306415762902476440077680679),(188,58491143432410117837177100178697805856),(189,2332742053813524032056022133964806),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,2312442300355490579888528234397719),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(199,1139547609016713330),(203,139103322177681),(204,9150449799521846689814),(205,194621209362531),(208,14020088504803062669341),(213,8265105194513819508768),(214,297135835857889432578000748568),(215,1008924526581522528),(216,139103322169552),(217,106115490021547),(219,1585320401322639377),(223,7932644943878626402351),(224,14228791441),(226,544998782669348889),(227,4464575984431777759257),(228,102816686727334),(229,12550856818),(234,76170591758930549999853600),(235,481918149437284378),(236,2398324453402418028561),(239,8264573738418621046834),(240,264949393471234821048244518918),(249,986405977682436211),(250,11544125578),(251,139104932864209),(252,111833682058645217116422194),(257,14429667463),(260,1135030815786500241),(266,16980582625),(269,47834259308566),(271,136904298438801),(277,432),(283,139103322120306),(287,91280983579205981331382286),(292,864788445033218182),(304,1116995522328051832),(305,311),(306,871577495546406289803884019744),(308,1067465274423689331),(309,100617327632498),(310,102816350888050),(313,819754100241612915),(314,138553498378336),(320,2535598340524221206903788415500320),(323,1139516821147631788),(324,846818694760842776950768074807),(325,104576695600647841765367834),(326,68726658138172),(327,4362534944),(328,114861530536291477507375161),(329,7084067697090454093866),(334,563013182521401386),(337,85771571175457),(338,837755296960430113),(340,824256598410469415),(341,100615851221056),(343,846779544618819726),(347,1139547061542723771),(355,84672462856327),(358,544988887400054809),(361,9298140877039728263200),(362,37782879758955350617096239),(363,1017933926738837618),(364,139104932520117),(371,463901001343385614),(372,9150449851748313325600),(373,1116992767508471840),(377,74053569468954403520233587),(378,139104932561077),(381,864793387331870763),(386,7121285483450149871763),(399,1441187618913452079),(408,1116979029653635192),(419,428),(429,247613398103517339262421909510),(430,1441187618913452064),(431,1751918947952836614),(435,58830449360938),(436,63140865398124028221031242144504447048),(440,36272091640008665385730100),(442,255045873156951779398740230154),(443,14942425704640249831496),(444,411077715827796721407849408258558233034758),(445,15053106169082507141192),(446,247605841542286926641138581510),(453,465523393786755840861655188370248951742470),(455,68727262240828),(458,102814740168732),(462,202317387866183),(465,7121285479051029528691),(468,26901551294266455890206734),(469,1116993322700849286),(471,1116998823010779309),(473,1139513522344116371),(474,413),(475,76169411023201239434649632),(476,106393737087166692446355488),(484,8338914727844826472562),(487,3984960645111929495594),(490,13208733514431524814912),(491,16980123835),(494,136352395395216),(495,1855536377958367264),(497,1396198901304148006),(504,136352328237113),(508,14497276039),(511,76471494611385895008600089),(514,35737886384160),(532,2332724718724998253256490438705158),(538,623979813626244000692549574688),(544,120410953375858),(546,1017931725836279922),(547,120410684416114),(566,134155586650226),(568,76170591641860049364967456),(572,108203325485547936780050479),(573,10537255051),(578,1540279456911376406),(582,139103322153074),(595,134155586912370),(601,114358739361863),(607,134154512908402),(608,842271545871089778),(610,76473745668175471400419512),(614,35737886392352),(621,1666451723256750181),(637,139104933027954),(639,563003285842821152),(662,76473561110659443088392348),(665,8043645193034236928064),(666,12618009843415447429145),(671,292764765259038737),(673,13577366647034033479697),(674,106394770266938567907999776),(676,134704335839346),(686,227),(701,886456349480661702404653572138),(711,1072111387911702669827462397966),(727,463901001410535438),(730,1711436585126035516),(731,68727262240860),(733,202317388120112),(738,1711436585663037500),(752,30790016974870),(767,1139534964968824946),(768,66528238829624),(769,420),(770,12987070831177165439005),(771,416),(773,824243954093621272),(774,424),(777,1135043461982617780),(782,101167351881842),(783,32438948806682),(784,124259646742642),(789,1121520566459342962),(800,9003029041347177382002),(807,124257096065138),(809,53332488683552),(810,9335169523761758806131),(811,124259378307186),(815,6863013036624933077107),(816,1017933926738862194),(817,846816881224440323224990384150),(819,11806479192864816627741),(820,1121520564580032626),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(828,15089887040847405711394),(830,517972787932479526),(833,3547451),(834,76170370280882236046180384),(838,3514641),(847,1139547610090455154),(850,995409880146993294),(851,3318049),(857,517964540790104090),(859,9334894759099545763974),(862,292766414593589277),(863,1008906378531954727),(865,53332488618016),(867,3547439),(871,36272091640008663909163026),(874,14429937811),(877,3547447),(886,80273610948709),(888,37782879880555839426519072),(892,3547457),(893,134152969150578),(894,1135041810835865715),(895,1360122824748253222),(898,481918149437308975),(899,35738154827808),(900,702641815480746012),(904,8338910223695174844530),(906,517972787932512298),(907,139103322112157),(909,79171682705455),(910,3514711),(915,3514715),(916,26391433527334),(917,80273610948714),(922,6936818045460759527558),(923,11806479192865622130736),(927,981902926334189683),(928,1116998272986169441),(932,100617260679225),(933,16980074653),(934,563003285641101341),(935,35738154819616),(937,13577668408551643340880),(940,35737886261265),(941,436899196801646618),(942,563003285842886688),(945,6936818044912748806259),(946,139104597016753),(947,3449203),(960,1794187),(964,6863017558368784285811),(965,9150242661980829319224),(973,66527366348848),(977,15101149329),(988,11807033199941621514272),(993,80273610948632),(994,50583642456090),(999,11142671169219251716110),(1006,842257801975742578),(1011,1441187618913386528),(1015,76473745587107379573063794),(1019,1139547610090717298),(1026,66527366414392),(1033,136903694753961),(1035,66194370657973198062354454),(1039,1008886590141939808),(1042,6899902032168378056819),(1050,79169199767584),(1052,1135006073687965820),(1055,79169199734816),(1060,123158188392481),(1062,554633711406355378818611798048),(1064,869297544567799922),(1077,76171477238713925323776114),(1089,1008911879714791457),(1104,292766964819165209),(1109,968354193495605302),(1114,517973337956999210),(1118,321),(1157,123154966773809),(1159,12886081585),(1161,108205945224951976683896879),(1164,118203473354823),(1168,136354475065433),(1169,995414828620406935),(1189,819734300173066256),(1203,1441187618644942880),(1205,12282085511),(1208,11142315338119512449038),(1212,118209782169742),(1222,139104596893867),(1228,963850593868234838),(1230,3514721),(1232,3449143),(1234,544971292731105312),(1238,1134987379708313724),(1239,864771402066083904),(1240,837749804301860922),(1241,837755852756664378),(1254,3481903),(1260,102262299713594),(1261,1013426478418231360),(1262,1585320401054203921),(1266,1761415),(1273,819735405792378934),(1278,1116994966531817529),(1284,1532043),(1285,842273195675402294),(1290,869297544769192109),(1293,120409073827982),(1296,105562915332160),(1298,102814740168794),(1301,11437373171306787553299),(1302,436884901674221593),(1306,14698340499),(1309,864791189852258327),(1313,120960977617035),(1322,123153020641376),(1325,68726658187306),(1329,1135030266030686301),(1331,103366643826860),(1333,562985691509022752),(1335,118211795402887),(1336,120409074057386),(1338,981884780365078567),(1345,15638003879),(1346,12618009843414642122777),(1361,777502514082242013876017578031),(1374,120960977617083),(1380,1228935),(1389,105560834596928),(1390,986406529451647123),(1393,120410617782426),(1394,1228945),(1402,3416427),(1408,1499271),(1410,117659959246987),(1413,102816283836554),(1417,5756041752418271895585),(1420,12282110087),(1423,123709488177302),(1427,3449191),(1433,3539127),(1434,103908211286048),(1437,1121530461929758904),(1438,29922832695026112912244742),(1439,100617260548230),(1449,13577366647032892629039),(1451,102816619585687),(1453,864793943195304000),(1455,136354543091917),(1458,3506368),(1462,1228939),(1475,120409141239986),(1479,1657384043413250121),(1484,136902151200949),(1485,100063276458038),(1488,91277847448039477437923375),(1493,10335993995),(1494,1117010367546597430),(1498,55314075418129009113047068),(1501,13577668408551911809104),(1506,824244503850336284),(1507,1121523865061089449),(1511,1612355193965133894),(1542,14161502355),(1549,123617277192009961460531234),(1556,11544125583),(1569,12953452605),(1579,1261591),(1599,120410617757883),(1600,819754099772031030),(1601,15101296785),(1602,9150593985088197378198),(1606,1139513522008572042),(1611,101167351947411),(1613,139104932790485),(1633,981904030141407378),(1642,1261713),(1644,810742502202245148),(1645,120411087610010),(1657,842273196279382070),(1664,117659959222411),(1672,12617998490),(1677,139102919409821),(1678,98416425255046),(1695,11585118260682304167978),(1706,995415378779332754),(1711,1008891537675518010),(1717,14429692051),(1719,968374534997622918),(1725,14429905050),(1732,53199082445646305766228104),(1744,136905573728423),(1745,12987070831177366765585),(1758,828762946549137542),(1759,136354475982937),(1782,12282208403),(1788,14020088504802660024349),(1794,100615649910926),(1795,846818694760842776950768074774),(1811,108203104088588605979025455),(1815,103367622207080622914215958),(1823,136904298914000),(1827,98967590600810),(1833,837769589873303595),(1834,67707889381477186628796509),(1854,1116994970222714923),(1858,96723363592932890121797680),(1862,12617998493),(1864,6863017558368784269427),(1874,10537279627),(1875,12953542813),(1877,15101264017),(1883,106115422855313),(1890,981883686357368922),(1909,11437661425872195174447),(1919,1135024762163830873),(1920,136902151053457),(1932,1135009369000632363),(1946,1286283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2cf40c3838d0095 0x28ac02482350462 0x2240d382e7079e 0xd1c38e822b0db6) (w 0x51c22b8370807f 0x2a141ce83770b6e 0x1a9c0b884a10a6a 0x21c01f819b0e72)) (q (w 0x11c0d08d3f0b3a 0x1e1c341871d15ea 0x181c52d872d0eaa 0x2241da822b068e) (w 0x168c03f81e7005e 0x224444b889d111e 0x1a400a80011022 0xbe00886150046))) (q (q (w 0x8e401180f100d1 0x1fc238807f005e 0x77a01fc0230002 0x237c05482b5049e) (w 0x3dc40e88d304ea 0x18540178089003e 0x400a80690022 0x226a008c03f0046)) (q (w 0x7e03f8001013a 0x1fc14a800105d2 0xfc402d80948047 0xfe0708022805f) (w 0x103403a810706b5 0x14244b885bb074a 0x1eac0eb85b504aa 0x2a8c3f6890f1776)))) (q (q (q (w 0x4402987a30232 0x1b1c1da87870eaa 0x2244408822b0d06 0x1a40f3859d0786) (w 0x225c01f889d0b46 0x8c3038af50002 0x29ac480402380fe 0x1bbc0568068808b)) (q (w 0x8c01f807f076a 0x1edc0b187fc8047 0x1ef40b487e0807f 0x7c4ed80c08097) (w 0x40088015091a 0xa54017889a803f 0xed43c387551022 0xa32017c60715ea))) (q (q (w 0x4643f681d70266 0x14c02dc001113a 0x225c00f889d005e 0x4403480150002) (w 0x28a00fc07f0046 0xc4403885e70eca 0xc7c1df89710c02 0x131c04c81150936)) (q (w 0x134093819707e2 0xed4377800b052a 0x123411c822b0d8e 0x8dc38b82a2805f) (w 0x400a8069005e 0x1fc00f80230022 0x2ac30f402f81c2 0x1241be835f0bc2))))) (q (q (q (q (w 0x19c439d819b06ce 0x1bfc00b819f0cf2 0x23c478c8ba112e2 0x1cdc7428313062a) (w 0x540008239063e 0x6c1da86ef00d2 0x1fc017822b0d8e 0xbc08b8015803e)) (q (w 0xb5408a4049803e 0x1f6a026c21f0fc2 0x1bbc026804b05aa 0x8e400a82bd076a) (w 0x8c017801100d2 0x46024801f00fe 0xa7c19282330309 0x1bbc1ae84cd0536))) (q (q (w 0x5611586db076a 0x7e3e584a10d09 0x8e3db81690fb5 0x1d74017cb8f02d9) (w 0x21dc2d184f309fe 0x220443f888710f2 0xed43c3875510f6 0x1ea44fe87588093)) (q (w 0xea025c00110e2 0x30c32f403b94d6 0x1360778979167e 0xba2034c0a706e9) (w 0x400888590062 0x1024259408780fe 0x1e6c5e781e70e2a 0x235c52a88d90472)))) (q (q (q (w 0x4447887911ba 0x22e03f8603164e 0x1e8c20384090ea5 0x1c541ea83c30712) (w 0x225444d8adb03ce 0x1d540008871112e 0x1fc3018b27076a 0x220401d88f4812b)) (q (w 0x6c1da875511ca 0x23201dc22b0d8e 0x1f8204cc00113fa 0xc5416782d10056) (w 0x29ac35e83110626 0x411c874f080a 0x264015c3b50eaa 0x21c030808b012a))) (q (q (w 0xcc40ab409d80fe 0x221411c86bd1002 0x1fc0458095013a 0xbea045c08700c2) (w 0x1a44d840958002 0x25c40f4887b10fe 0x20d401d827f03fa 0x89c73e8095107e)) (q (w 0x20404187cf121e 0x1b1c000808b00e2 0x1bfa034c07f0456 0x21a045c4050552) (w 0x2f2034c0691602 0x27659f8103049a 0x56a051c0ef12f2 0xf142ce409d813a)))))) (q (q (q (q (q (w 0x1294446838b0b4a 0x1f2c1c680410f02 0x3540728199135e 0x21c405180b9013a) (w 0x225444b88911022 0xd1c38e80951136 0x1fc000860715ea 0x20411f40a9810e)) (q (w 0x25ac05440ab80e2 0x225c11586c70156 0x21c03f800110e2 0xee01d88fe8153) (w 0xac46b8dbf1099 0xec03080990146 0xae043807f0152 0x1af411b87171001))) (q (q (w 0x26c46e8239120e 0x1a404c802b11da 0x1b1c00d80610076 0x2a403f80870456) (w 0x204055804a8057 0x411586c70056 0xae03f80a90076 0x79c05e824d0115)) (q (w 0xec11586c70132 0x3ac01c810301d6 0x21c03f80a90056 0x8c08f872a8057) (w 0x1caa011c15901ca 0x204041803f1bda 0xa92011c8d90046 0x3a943fa403b9366)))) (q (q (q (w 0x1e2a01fc849103e 0x55c198847b094a 0xa8c08f8bc48097 0xc5c305803f0096) (w 0x40c01d81d706ae 0x2240ac815701ca 0x1fc05480610046 0xee043802b0002)) (q (w 0x26c40b18ded0fd5 0x20404180ab0f52 0x1b1c03080230076 0x1fc043802b0456) (w 0x21c58080a90002 0x207c07288828057 0xc4c035403b9602 0x8ac3a784050d8e))) (q (q (w 0xaac027403f8472 0x24c3f4402d805a 0x2cec05d404b8052 0x101427d87f70566) (w 0xac30a807f0092 0x195c64d40498aba 0x330c6aa806e80d3 0x9ac223818e80d7)) (q (w 0x60c0c0846c80df 0x13ec580878100de 0xc58f807a80df 0x12342ae87f70c82) (w 0x21e037807b89f6 0x1a603780690fdd 0x17544ee80b500ed 0x126c0f480190ba6))))) (q (q (q (q (w 0x1bfc058857d0bce 0x6740e68da1178e 0x267416c8e910f12 0x2c9c11586c7068e) (w 0x1fc01586030ece 0x150c4d980c48033 0x276400c88870232 0xed438387551102)) (q (w 0x23458082390566 0x215c438887f10f2 0x1fc0088001101a 0xf0c68d885e8033) (w 0x1ca41b387e902e6 0x394c43482390d7a 0x442c8b9b02ce 0x198a037c07f0022))) (q (q (w 0x26bc3e587810942 0x27405c80d501ca 0x225c44780ab0146 0xd1c38e8b010002) (w 0x22e03f822b0d8e 0x79c03882f30e55 0x6746d086ff0162 0x1e0420282b31d22)) (q (w 0x1b1c03782d91602 0x24e015807f0456 0x1c4032804d0171 0x1bfc05885e705e2) (w 0xacc748819d1b42 0xb6458084050e9e 0x1fc11586c700de 0x22c049c0930056)))) (q (q (q (w 0xe2a04cc01900de 0x102c4688eff0352 0x1c7453586ff007e 0x26742a2822b0d8e) (w 0x1043c084db068e 0x2e406a80e5086a 0x2ac0f380a3013a 0x1b1c3b3801b008a)) (q (w 0x8ac30184710116 0x2c0403f80110002 0x6604c801900de 0x21ba01fc2ab0fd9) (w 0x216442b8a6b017e 0xac03f80110002 0x22aa045c55d0032 0x1a432780ef16da))) (q (q (w 0x1a60158b010022 0x22740d0803f008d 0xfe0008871112e 0x2c0402487811361) (w 0xed43aa8787007e 0x1a4000807f08e2 0x11e04580190aba 0x3a940518eff05a5)) (q (w 0x11453580830f02 0x4645808047086a 0x1d543c3803f0e9e 0x1a403f8471076a) (w 0x400c855d0116 0xfc20282b30c3a 0xed423887550f0e 0x22c034807f0002))))))) (q (q (q (q (q (q (w 0x381200cc0190aba 0x163c1598071192e 0x14cc359403f880a 0x39401f822a808b) (w 0x14c1db403f8472 0x1260158001008f 0x1cc10d839b0851 0xe6405c80d50352)) (q (w 0x27439489710712 0x243c3d58407009a 0x1b1c3d181f70156 0x2ccc1e183d9113a) (w 0x2c04149829d116a 0x216444b8095112a 0x443888111122 0x13603f802b0022))) (q (q (w 0x1a6008806f10ad 0x73407781010171 0x3a443c4865f0f02 0x2764159803f1b7a) (w 0x13403f8001011a 0xac0348b010032 0x64049804c80df 0xac03482d900de)) (q (w 0x134024807e80d3 0x215a024c0690032 0x4400088590096 0x1b3a025c01900fe) (w 0x75c382845d020a 0x1fb408c838f051a 0x21c444b889d00a6 0x185403f80110002)))) (q (q (q (w 0x1fc00080470056 0x12c0158019010e 0x2ed466a40198092 0x3cd40b7803b15ca) (w 0x13c01681311bda 0x14c066402d9602 0x14c10a805a8077 0xc40168111112e)) (q (w 0x401580190022 0x36c007404780fe 0x1dc02089ad0e12 0x25c4305801702d2) (w 0xd6418c831704b6 0x40c0eb80bd01d2 0x2ac0ac815701ca 0x11c011801b03ce))) (q (q (w 0x14e4580822b0d8e 0x44018802d0222 0x1fc000802b0032 0x6040af82b0802f) (w 0x1e0451a818302fa 0x21c0238b010076 0x44018802d002e 0x600c802b0002)) (q (w 0x46151813b0f95 0x1fda00bcc57102d 0xbbc000401980d6 0x235c13a88b48037) (w 0xae19980008047 0x2016c33b0001 0x4a4000403b8982 0x11e09280008083))))) (q (q (q (q (w 0x2024c3010001 0x484000404b8226 0x16e19b8000809b 0x2034c3070001) (w 0xc34000406b8616 0x1ce184800080df 0x203bc3390001 0x9b40004083866a)) (q (w 0x22e0f88000810f 0x2046c3030001 0x289400040939416 0x26650a8000812b) (w 0x204dcc0d0001 0x286c000409d99e6 0x2a633480008147 0x2055c3a30001))) (q (q (w 0x344400040ad991a 0x2de00d8d5e8163 0x205ccb5b0001 0xc1400040bd8daa) (w 0x30637d8000817f 0x2061ceb70001 0x1cd400040c58d6e 0x36e130800081a7)) (q (w 0x2070c3950001 0x3a3400040e3856e 0x3a6753800081cb 0x2078cb0b0001) (w 0x1d8c00040f58fba 0x3e655e800081ef 0x2080c3b30001 0x299c00041058236)))) (q (q (q (w 0x4261348000820f 0x2085c12b0001 0x72c000410d98fe 0x44e1d780008223) (w 0x208ac1c90001 0xabc000411796ae 0x46e41280008233 0x208fc01b0ce5)) (q (w 0x11140004121970e 0x49642880008247 0x2093c3d70001 0x1d2c00041299732) (w 0x4be53880008257 0x2098c2870001 0x37400041339412 0x4d656e800081bb))) (q (q (w 0x52000c1af0001 0x21ac08e40158036 0x6e22083c90cc2 0x6c30986211485) (w 0x6e33080cb0882 0x21a420585a306d1 0xcac3f3411d90c6 0x216401487e910de)) (q (w 0x1aa09bc8bd0053 0x223209dc31103b6 0xa820a0c89d0516 0x1afa0a2c8591476) (w 0x3fa0a3ca7502f2 0x37e466c40ff8566 0x52672388391d8a 0x225a0a5c6fd0c51)))))) (q (q (q (q (q (w 0x225444d885908f2 0xa841c6817a829f 0x69c14e867d0b0a 0x224444e88971226) (w 0x4ec394415d912a 0x5960d3872882c7 0x59e30689cd044d 0x43c408416980e2)) (q (w 0x38bc3f0410f82ee 0x2a0a0b5c8d1120e 0xb7c5e381150b22 0xb601682f482db) (w 0x5be2b1856501f9 0x3763c080dd01e1 0x5c60068741111d 0x46a045c08b03e5))) (q (q (w 0x4f4070417382fe 0x4f605b80950172 0x1ac08c81db02d1 0x1bc208cc31100d7) (w 0x36408d41698656 0x1d3a06cc00501e2 0x163a08cc2390232 0x3be03880ef0472)) (q (w 0xaf43f086670f7d 0x4cc0b9417592ce 0x5fc0c0806e82f3 0x4c021835a82f7) (w 0x24404783a908b2 0xf7c20981b713ba 0x2cc07986bf1296 0x2674363875502ee)))) (q (q (q (w 0x8ac1da81670d1a 0x1c4040890f068e 0x4e05380e702b6 0x13ac0358b3503f1) (w 0x1d9c0408403121e 0x93468e860302b6 0x2403f80ad0136 0x216451d815c8013)) (q (w 0x180c593822b0db6 0x4c06480090232 0x55a004c17900fe 0x6b2004c009010a) (w 0x1acc329842b145a 0x1f143ad8239081e 0x2e409e86ed1caa 0x40c05b809d012a))) (q (q (w 0x104026804b008e 0x10e076873e8027 0x11644780451119 0x193404f80250d49) (w 0x3dc304820f0382 0xc4415984c5020e 0x11c03f874f080a 0x9cc0208043010a)) (q (w 0xee2012c04d005a 0x1ca42768065052e 0x26340ed864d0bce 0xc4408380f7041e) (w 0x944878835107e 0x9cc1a3899d008a 0x1340258103005a 0x185400980430192))))) (q (q (q (q (w 0x96004804100fe 0x1d3c468832b0fe5 0x9453180450d66 0x12c08180430192) (w 0x185400480130082 0x1d3c331400980fe 0x5b4039849b0622 0x41438e80d5022e)) (q (w 0x37406283471756 0x35ec580807f0202 0x7c44740138012 0x76c037401f9116) (w 0x2eac0ce82a70dfe 0xc44159817b022a 0x1fc3a78405007e 0x7c11586c71602))) (q (q (w 0x4c58080dd1af6 0x1acc4cc40138012 0x13404a8e551ade 0x40c02380410096) (w 0x260048b010026 0x24009c0cf02ad 0x96025804e803f 0x53a004c009003e)) (q (w 0x2403f8603164e 0x24175807e803f 0x269405c401f803e 0x5c2016c0db013a) (w 0x25e201fc01f0012 0xc44069404581de 0x381a032c07f0e9e 0x2eac06a8dbf00c2)))) (q (q (q (w 0x8ac38e804500ca 0x374004807f068e 0x59a01fc01f007e 0x243c03888350276) (w 0x3ac0ad8a21058e 0x7c03f803f000a 0x13458083aa800b 0x2400f8005008e)) (q (w 0x260128012800b 0x34740784005800a 0x2c200fc7810027 0x22c0b9402580ee) (w 0x1201fc00d0156 0x336c2494025804a 0x4d457185310802 0x6040ad809b0216))) (q (q (w 0x1e0400f80e901e2 0x15ec38d40458406 0x51c01187290d86 0x298c132805f03b6) (w 0x267407481730236 0x2c9c11586c7068e 0x3403f80670c06 0x5ea011c00519aa)) (q (w 0x8a02fcf3500b6 0x141018025008a 0x1b0c2e18e268047 0x51c114890b0e36) (w 0x1b1c1a3899d04ca 0x298c3018b270456 0x35ac073815b00e2 0x940228cd50046)))))))) (q (q (q (q (q (q (q (w 0x14006807f00ce 0x1f1448c86528047 0x25405b8e550066 0x13402580470206) (w 0x8c02080430082 0x8e002800d00fe 0x1f0a012c00d1609 0x298c40f86530942)) (q (w 0x324093803f00be 0x140118025001a 0x56c201810c8067 0x7e019801f0136) (w 0xa243e980571b7d 0x9340ea88611186 0x1c7466a812701e2 0x9400680c9068e))) (q (q (w 0x36400f80050046 0x8c002800d004a 0x1f442508604803f 0x1cb446188d10fe6) (w 0x12c53183b50d66 0x32400f81030082 0x140068023024e 0x3440d980be803f)) (q (w 0x3404b803d00b6 0x9c0998cd51a3a 0x7c002815502ae 0x11c58980b68047) (w 0x1f42019c04d0096 0x22435987f302c2 0xfc35988c2807f 0x12c53181030112)))) (q (q (q (w 0x7c01181270082 0x13f40b44005800a 0x243c0ba8028803f 0x1f440e288ce8047) (w 0x9c009402990be 0x4e099815502ae 0x11c070813f0171 0x5043f6403f809a)) (q (w 0x13b4084865480af 0x2d7c06480290d66 0x3c3a4853e80b7 0x1fc05c818102fa) (w 0x12c008804d008e 0x15c445405f8026 0x30c780800680af 0xa2c0b540618252))) (q (q (w 0x27cc0ec800e80cb 0x13402380b90f86 0x1be10a800480d7 0x16a016c03f0059) (w 0x1040818eab00f2 0x53a01fc0050026 0xfc008890f0f72 0x8ac30186f9164e)) (q (w 0x4c037804b00fe 0x10744918ae4807f 0x17a02dceab1906 0xfc02d805f9602) (w 0xfe09380050026 0x8c02b84bd07f1 0x2d9411587270df2 0x824008810300d6))))) (q (q (q (q (w 0x26b202dc04b0082 0x38405c872b003e 0x1fc02d8b01012a 0x824008804d008e) (w 0x12c0028041007e 0x23401b401f8026 0x5241258c42806f 0x12c023818b0312)) (q (w 0x1041da8787009a 0x52c409405b8026 0x1c1b781d30252 0x16c07b80830272) (w 0x34020804b0412 0x4c00280370252 0x15a00fc03f003e 0x82400880230086))) (q (q (w 0x2d9411587270df2 0x1040258103005a 0xf441f380a08023 0x2c643d1841d0492) (w 0x10402380050102 0x4402f8013009a 0xfc009800500fe 0x1940144011803e)) (q (w 0x1c9c06a80ed0192 0x16c1a38ac90e3a 0x82402a83dd0056 0xfc00f8011001a) (w 0x1040258103000a 0xca400a40058026 0x9341f140119142 0x10416b81430027)))) (q (q (q (w 0x237c15e8010802b 0x234c3e988610d7e 0x46002807f103a 0x4841058c2902ad) (w 0x71a00fc041025e 0x225444d8023834e 0x14b2014c7cb10b2 0x12403d801914de)) (q (w 0x56c051804b0172 0x1fdc06080031442 0x157400284fb0d3e 0x32412681448057) (w 0x1043c0801501e2 0x56002811110b2 0x1a14279802f09fd 0x1e1c3aa8891000a))) (q (q (w 0x225c2d1888d076a 0x12f4661402d913a 0x179c31380c1094e 0x13f42dd85b70afe) (w 0x14c10487ed121e 0x18542d1802d111e 0x22741da87550aba 0x1444a88970056)) (q (w 0x98c00a402b911a 0x216444a802b034e 0x142ae807f0222 0x1e0401c80c4802b) (w 0x18ac05d402b8082 0xc015801900f6 0x1fc27d87f70182 0x21a200cc0050aba)))))) (q (q (q (q (q (w 0x1b6c063886f0b6e 0x179c276822b080a 0x35400184a701f2 0x3d40788039049a) (w 0x1fc08880410f02 0x5400c80050aba 0x243c0b188348057 0x12c66a8053028e)) (q (w 0x1bbc002811102ea 0x6401583b50e5a 0x472016c07f002a 0x440a8858306f6) (w 0x2d4c09b80fd1836 0x4b411c85a30502 0x219c42f886f10d2 0x5bc087802d0f8e))) (q (q (w 0x8ac3aa87870d8e 0x1fc30a8111076a 0x5400c802b000a 0xa40df80c88023) (w 0x14088885907e2 0x1fc44a80111136 0x441f8828e802b 0x4600a80050222)) (q (w 0x4ac02782150051 0x224002811100fe 0xde42e240158022 0x47c2f382310b5a) (w 0x109405a838d097e 0x3ec160806d090a 0x51414f824d04f2 0x1e1c36386db0e3a)))) (q (q (q (w 0x69c1da822b068e 0x28ec00a889d112a 0x1fc40888910f96 0x44400880310112) (w 0x248c0ac4015800a 0x20466a8c83083a 0x5409580590546 0x82200cc0110012)) (q (w 0x5402982a302a6 0xa600c80110012 0x10400f8087012d 0x4400fc0050222) (w 0x5407280cc8057 0xac00c80110012 0x24188831e8013 0xa41f883b50dde))) (q (q (w 0x1403f8111002a 0x23e41ff88d68013 0x44c09840118fb2 0x26408340158012) (w 0xa8414f824d0566 0x235c3ae88c88033 0x2ba014c8fb1242 0xae3e988dd058a)) (q (w 0x1f4c46b802311b9 0x3400b80c88047 0x8c03e80410012 0x13ec065852c802f) (w 0x112011c62b00ee 0x104c3de402d8082 0x129c2f386c30b6e 0x335407a8bab0006))))) (q (q (q (q (w 0x298c2ae80670406 0x2b92001c00501d2 0x126c1fc800f02be 0x48c36186530826) (w 0x15740018047000a 0x782001c0e914c6 0x6403a858501ae 0x26840b285af0b76)) (q (w 0x1ec43aa83110506 0xa342db86031216 0x235c13a8001076a 0x1f4c46988df0d7e) (w 0x8c0168a630006 0x1fc03380e9001a 0x62ae8009000a 0x14415081a70355))) (q (q (w 0x3c401c824d01aa 0x1043c08cd501ea 0x3400086031342 0x3e002800900fe) (w 0x3c40a380130071 0x1fc0128cd501ea 0x4e0068127000a 0x1f4c3e88da30f3d)) (q (w 0x51c15080df0fc2 0x1c44126803b00c2 0x3c0098047009a 0xed4301872d1342) (w 0x157400081270192 0x1fc004800d000a 0x15247758c848003 0x38c2ff8011049a)))) (q (q (q (w 0x180c4d08077002a 0x24000855d00fe 0xc015400f800a 0x1574007801b0052) (w 0x2c9c4d0800d000a 0x1fc00480010c06 0x3246df80168007 0x1fc0008003024e)) (q (w 0x600480e9001a 0x55c680802701e9 0x24006800502aa 0xdac07f80688007) (w 0x38fc315805c801f 0x3545644011800a 0x1c44024803b001e 0x11c020804d006e))) (q (q (w 0x142ae80110006 0x8dc0d8400f8012 0x27940314011800a 0x1405e81330022) (w 0x91c6c44011801e 0xf7402487108027 0x1040268209002b 0x44093855d0006)) (q (w 0x140748001001e 0x3c0464040018012 0x1e9a008c00d0186 0x8c4378011003a) (w 0x53442f807f0152 0x3400280e910c2 0x44166886c8023 0x217c27a80670aba))))))) (q (q (q (w 0x3a43f487c7029a 0x240068861000a 0x12843a640118002 0x4409380c910de) (w 0x43f487c710c2 0x46004800d01d2 0x3405e89e50125 0x1f1200bc0090002)) (q (w 0x40c27e85b7014a 0x21a42ae800310be 0x1407487e9006a 0x5c093886f0022) (w 0x46004800d0002 0x1e1c2d182911009 0x2eb443483b50eaa 0x49c437801110da))) (q (q (w 0x340008867002e 0x4600f80018012 0x49400380210025 0x20466a81f50066) (w 0x3a401e813315ca 0x30c0008009000a 0x400480e9007a 0x15740268014800f)) (w 0x1c00780030412 0xc409380e90022 0x2400680010016 0xa)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h76 h79 h80 h95 h97 h103 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3959,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),(R u103 Z1997 103),Z2994⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4060 u117 117),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3337⟩,⟨⟨Z590,(R Z4161 u117 117),Z590,Z590⟩,Z1479,Z2342,Z3635⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),(R u56 Z2652 56),Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1141,Z2055,(R Z3094 u59 59)⟩,⟨⟨(R Z403 u80 80),Z4083,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1367 u31 31) u59 59),Z2230,Z3451⟩,⟨(R u79 Z656 79),Z1509,Z2368,Z3726⟩,⟨Z924,(R u34 Z1802 34),Z2753,Z3896⟩⟩,⟨⟨⟨Z194,(R Z4020 u87 87),Z194,Z194⟩,(R u56 Z1200 56),Z2102,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4123,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1402,Z2261,Z3538⟩,⟨Z706,Z1538,Z2456,Z3787⟩,⟨(R u18 Z981 18),Z1850,(R u56 Z2875 56),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z244,Z4041,Z244,Z244⟩,Z1262,(R u98 Z2148 98),(R u63 Z3270 63)⟩,⟨⟨Z528,(R Z4141 u115 115),Z528,Z528⟩,Z1433,Z2311,Z3591⟩,⟨Z790,(R Z1631 u31 31),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z1027,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2011,Z3003⟩,⟨⟨Z357,Z4065,Z357,Z357⟩,(R u82 Z1323 82),Z2198,Z3384⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2348,Z3642⟩,⟨(R u82 Z901 82),Z1746,Z2657,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),Z2067,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4093 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1388 u95 95),Z2236,Z3488⟩,⟨(R u79 Z660 79),Z1515,Z2374,Z3745⟩,⟨Z936,(R u34 Z1813 34),Z2762,Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4026 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1230 u87 87) u120 120),(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z460,(R Z4127 u115 115),Z460,Z460⟩,Z1407,(R Z2275 u76 76),Z3553⟩,⟨(R Z720 u80 80),Z1542,Z2472,Z3801⟩,⟨(R u82 Z997 82),(R Z1874 u39 39),(R u56 (R Z2883 u55 55) 56),(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4045 u117 117),Z287,Z287⟩,Z1274,(R u98 Z2157 98),(R u63 Z3274 63)⟩,⟨⟨Z554,Z4147,Z554,Z554⟩,(R Z1444 u76 76),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z794,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3840⟩,⟨Z1039,(R u98 Z1942 98),Z2966,Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z3987,Z88,Z88⟩,(R u82 Z1113 82),(R u56 Z2030 56),Z3016⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3412⟩,⟨(R u79 Z646 79),Z1500,Z2356,Z3697⟩,⟨(R u82 Z907 82),(R Z1769 u39 39),Z2693,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1186 56),Z2080,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4114,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1393 u95 95) u123 123),Z2242,Z3495⟩,⟨Z671,Z1521,Z2381,Z3762⟩,⟨Z951,(R u98 Z1827 98),Z2773,Z3909⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4031 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1239,Z2117,(R Z3229 u128 128)⟩,⟨⟨Z491,Z4132,Z491,Z491⟩,Z1413,Z2289,Z3572⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1551,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3813⟩,⟨(R u82 Z1008 82),(R (R Z1903 u97 97) u117 117),Z2922,(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z300,Z4050,Z300,Z300⟩,Z1283,Z2170,Z3323⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,Z1452,Z2331,Z3615⟩,⟨(R Z798 u15 15),(R u34 (R u1 Z1663 1) 34),Z2598,Z3849⟩,⟨Z1057,(R u98 Z1949 98),Z2972,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),(R u103 Z2042 103),Z3087⟩,⟨⟨Z389,Z4076,Z389,Z389⟩,Z1344,(R (R Z2222 u111 111) u123 123),Z3432⟩,⟨Z651,Z1504,Z2361,Z3718⟩,⟨(R u82 Z914 82),(R (R Z1796 u97 97) u115 115),(R (R Z2721 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,(R u56 Z1191 56),Z2091,Z3197⟩,⟨⟨(R u65 Z437 65),(R Z4118 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,Z2252,Z3517⟩,⟨Z692,Z1530,Z2435,Z3773⟩,⟨Z970,(R u98 Z1837 98),(R (R Z2802 u117 117) u120 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4035,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1251,(R u34 Z2128 34),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z516,(R Z4136 u117 117),Z516,Z516⟩,Z1424,(R Z2300 u61 61),Z3578⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1620,Z2512,Z3828⟩,⟨Z1021,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),(R (R Z3934 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4056,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1290 18),Z2179,Z3328⟩,⟨⟨Z573,(R Z4156 u115 115),Z573,Z573⟩,(R (R Z1469 u31 31) u61 61),Z2337,Z3619⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3860⟩,⟨Z1076,(R u103 Z1988 103),Z2989,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3960,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),(R u119 (R u103 Z2000 103) 119),Z2995⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4062,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3339⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,Z1481,Z2343,Z3637⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),(R u56 Z2653 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1150 u31 31),(R Z2063 u120 120),(R Z3096 u59 59)⟩,⟨⟨(R Z404 u80 80),Z4085,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1370,Z2231,Z3458⟩,⟨(R u79 Z657 79),Z1510,Z2369,Z3733⟩,⟨Z926,(R u34 Z1810 34),(R u56 Z2755 56),Z3899⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4023 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u56 Z1202 56),Z2103,Z3222⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1403,Z2266,Z3539⟩,⟨Z717,Z1539,Z2458,Z3789⟩,⟨(R u18 Z983 18),Z1852,(R u56 Z2878 56),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z249,Z4042,Z249,Z249⟩,Z1265,(R u98 Z2151 98),(R u63 Z3271 63)⟩,⟨⟨Z532,(R Z4142 u115 115),Z532,Z532⟩,Z1438,Z2320,Z3593⟩,⟨Z791,Z1632,(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z1032,(R u98 Z1936 98),(R Z2962 u123 123),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),(R u56 Z2025 56),Z3004⟩,⟨⟨Z362,Z4068,Z362,Z362⟩,(R u82 Z1325 82),Z2200,Z3392⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),Z2349,Z3644⟩,⟨(R u82 Z902 82),Z1754,(R u56 Z2664 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4007 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1155 u31 31) u55 55),Z2070,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1389 u95 95) u123 123),Z2239,Z3489⟩,⟨Z663,Z1516,Z2375,Z3756⟩,⟨Z937,(R u34 Z1814 34),(R u56 Z2767 56),Z3903⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4027 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1231 u87 87) u120 120),(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z471,(R Z4128 u117 117),Z471,Z471⟩,Z1410,Z2276,Z3559⟩,⟨(R Z721 u80 80),Z1545,(R (R Z2482 u111 111) u128 128),Z3803⟩,⟨(R u82 Z998 82),(R u103 Z1880 103),(R u56 (R Z2884 u55 55) 56),(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z288,Z4047,Z288,Z288⟩,Z1277,(R u98 Z2158 98),Z3317⟩,⟨⟨(R u79 Z555 79),Z4148,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1445 u76 76),(R (R Z2328 u111 111) u125 125),Z3604⟩,⟨Z795,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3842⟩,⟨Z1043,(R u98 Z1943 98),Z2968,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3988,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),(R u56 Z2031 56),Z3017⟩,⟨⟨Z379,Z4072,Z379,Z379⟩,(R u82 Z1332 82),(R Z2218 u111 111),Z3415⟩,⟨(R u79 Z647 79),Z1501,Z2357,Z3704⟩,⟨(R u82 Z909 82),(R u103 Z1777 103),(R (R Z2696 u115 115) u120 120),Z3881⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,Z1187,Z2083,Z3177⟩,⟨⟨(R u1 Z424 1),Z4115,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1394,Z2243,Z3496⟩,⟨Z675,Z1527,(R u63 Z2385 63),Z3763⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z1828 98),Z2778,Z3911⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4032 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4133,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1414,Z2294,Z3574⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1606,Z2488,Z3823⟩,⟨(R u82 Z1009 82),Z1905,(R (R Z2933 u59 59) u61 61),(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z303,Z4051,Z303,Z303⟩,Z1285,Z2171,Z3324⟩,⟨⟨(R Z562 u76 76),Z4152,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1453,Z2332,Z3616⟩,⟨(R Z801 u15 15),(R u34 (R u1 Z1666 1) 34),Z2604,Z3854⟩,⟨(R (R Z1071 u87 87) u117 117),(R u98 Z1950 98),Z2975,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),(R u103 Z2044 103),Z3091⟩,⟨⟨(R Z400 u80 80),Z4077,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3434⟩,⟨Z652,Z1506,Z2363,Z3719⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R (R Z2722 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4017 u87 87),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u56 Z1192 56),Z2093,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z440 65),(R Z4119 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1399,Z2254,Z3524⟩,⟨Z694,Z1533,Z2446,Z3774⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R u56 Z2870 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,(R u34 Z2131 34),(R u63 Z3267 63)⟩,⟨⟨Z520,Z4138,Z520,Z520⟩,Z1425,(R Z2302 u61 61),Z3579⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1628 u31 31),Z2513,Z3829⟩,⟨Z1023,(R u34 Z1916 34),Z2948,(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4057,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u18 Z1293 18),Z2181,Z3331⟩,⟨⟨Z584,(R Z4157 u115 115),Z584,Z584⟩,(R (R Z1470 u31 31) u61 61),Z2338,Z3620⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3861⟩,⟨(R u18 Z1077 18),(R u119 (R u103 Z1990 103) 119),Z2990,(R Z3955 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3981 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),(R u119 (R u103 Z2003 103) 119),Z2997⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4063,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3341⟩,⟨⟨Z624,Z4166,Z624,Z624⟩,(R Z1494 u95 95),Z2344,Z3639⟩,⟨(R u18 Z890 18),(R u98 Z1742 98),(R u56 Z2654 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3113⟩,⟨⟨(R Z405 u80 80),Z4088,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1375,Z2233,Z3471⟩,⟨(R u79 Z658 79),Z1513,Z2370,Z3735⟩,⟨Z934,(R u34 Z1811 34),(R u56 Z2756 56),(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4024 u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1222,Z2106,Z3223⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1404,(R Z2271 u76 76),Z3540⟩,⟨(R Z718 u80 80),Z1540,Z2459,Z3799⟩,⟨(R u18 Z985 18),Z1860,(R u56 (R Z2880 u55 55) 56),(R (R Z3922 u76 76) u87 87)⟩⟩,⟨⟨⟨Z261,Z4043,Z261,Z261⟩,Z1268,(R u98 Z2152 98),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R u79 Z550 79),(R Z4143 u117 117),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1441 u76 76),(R (R Z2323 u111 111) u125 125),Z3594⟩,⟨Z792,Z1643,(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z1037,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),(R u56 Z2027 56),Z3007⟩,⟨⟨Z374,Z4069,Z374,Z374⟩,(R u82 Z1328 82),Z2205,Z3397⟩,⟨Z638,(R Z1498 u125 125),Z2351,Z3651⟩,⟨(R u82 Z903 82),Z1766,(R u56 Z2665 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4008 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2076,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1390 u95 95) u123 123),Z2240,Z3491⟩,⟨Z664,Z1519,Z2377,Z3758⟩,⟨Z940,(R u34 Z1815 34),(R u56 Z2768 56),Z3907⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4028 u87 87) u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,(R Z2115 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,Z1411,Z2281,Z3560⟩,⟨(R Z723 u80 80),Z1546,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3806⟩,⟨(R u82 Z1000 82),(R u103 Z1882 103),Z2912,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4048,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1280,(R u98 Z2160 98),Z3318⟩,⟨⟨(R u79 Z556 79),Z4149,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1446 u76 76),Z2329,Z3613⟩,⟨Z796,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3847⟩,⟨Z1044,(R u98 Z1944 98),Z2969,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),(R u103 Z2039 103),Z3071⟩,⟨⟨Z382,(R Z4073 u115 115),Z382,Z382⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3417⟩,⟨(R u79 Z648 79),Z1502,Z2358,Z3706⟩,⟨(R u82 Z910 82),(R u103 Z1779 103),Z2707,Z3882⟩⟩,⟨⟨⟨Z146,Z4014,Z146,Z146⟩,(R u56 Z1189 56),Z2086,Z3194⟩,⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1395,Z2247,Z3498⟩,⟨Z678,Z1528,(R u63 Z2388 63),Z3764⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z1829 98),Z2799,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4033 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1247,(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,Z1420,(R Z2297 u61 61),Z3575⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1617,Z2499,Z3826⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z306,Z4054,Z306,Z306⟩,Z1286,Z2175,Z3325⟩,⟨⟨Z568,(R (R Z4153 u115 115) u117 117),Z568,Z568⟩,Z1455,Z2333,Z3617⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2610,Z3858⟩,⟨(R (R Z1072 u87 87) u117 117),(R u103 Z1985 103),Z2977,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,(R u103 Z2046 103),(R Z3092 u59 59)⟩,⟨⟨(R Z401 u80 80),Z4078,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1364 u31 31) u59 59),Z2226,Z3437⟩,⟨Z653,Z1507,Z2365,Z3722⟩,⟨Z917,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z186,(R Z4018 u87 87),Z186,Z186⟩,(R u56 Z1197 56),Z2094,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1400,Z2255,Z3531⟩,⟨Z695,Z1535,Z2450,Z3784⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R u56 Z2871 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1259,(R u34 Z2134 34),(R u63 Z3268 63)⟩,⟨⟨Z521,Z4139,Z521,Z521⟩,Z1427,Z2307,Z3585⟩,⟨Z788,(R Z1629 u31 31),(R (R (R Z2537 u97 97) u115 115) u117 117),Z3830⟩,⟨Z1025,(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4058,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1297 18),Z2183,Z3333⟩,⟨⟨Z588,(R Z4159 u117 117),Z588,Z588⟩,(R (R Z1471 u31 31) u61 61),Z2339,Z3632⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3862⟩,⟨(R u18 Z1081 18),(R u119 (R u103 Z1994 103) 119),Z2991,(R Z3956 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1100,(R (R u103 Z2006 103) u111 111),Z2998⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3353⟩,⟨⟨Z626,Z4167,Z626,Z626⟩,(R (R Z1495 u95 95) u125 125),Z2345,Z3641⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4005 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u31 31) u55 55),Z2065,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z406,(R Z4091 u115 115),Z406,Z406⟩,Z1381,Z2235,Z3473⟩,⟨(R u79 Z659 79),Z1514,Z2371,Z3739⟩,⟨Z935,(R u34 Z1812 34),(R u56 Z2757 56),Z3901⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4025 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1225,Z2109,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4126,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1406,(R Z2273 u76 76),Z3543⟩,⟨(R Z719 u80 80),Z1541,Z2460,Z3800⟩,⟨(R u18 Z986 18),Z1872,(R u56 (R Z2881 u55 55) 56),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z275,(R Z4044 u115 115),Z275,Z275⟩,Z1273,(R u98 Z2154 98),(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨(R u79 Z551 79),(R Z4144 u117 117),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1443 u76 76),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z793,(R (R Z1653 u80 80) u95 95),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z1038,(R u98 Z1938 98),Z2965,(R Z3943 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3986,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),(R u56 Z2028 56),Z3015⟩,⟨⟨Z377,Z4070,Z377,Z377⟩,(R u82 Z1329 82),Z2211,Z3399⟩,⟨(R u79 Z645 79),(R (R Z1499 u95 95) u125 125),Z2354,Z3661⟩,⟨(R u82 Z906 82),(R Z1768 u39 39),Z2671,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1184,Z2077,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1392 u95 95) u123 123),Z2241,Z3493⟩,⟨Z669,Z1520,Z2380,Z3760⟩,⟨Z941,(R u98 Z1826 98),(R u56 Z2769 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4029 u87 87) u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1236,(R Z2116 u97 97),(R Z3228 u125 125)⟩,⟨⟨(R Z484 u2 2),Z4131,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1412,Z2285,Z3561⟩,⟨(R u79 Z761 79),Z1547,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3810⟩,⟨(R u82 Z1007 82),(R u103 Z1893 103),Z2921,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4049,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1282,(R u98 Z2161 98),Z3319⟩,⟨⟨(R u79 Z557 79),Z4150,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1447,Z2330,Z3614⟩,⟨Z797,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨Z1048,(R u98 Z1948 98),Z2971,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),(R u103 Z2041 103),Z3086⟩,⟨⟨Z383,(R Z4074 u117 117),Z383,Z383⟩,Z1343,(R (R Z2221 u111 111) u123 123),Z3418⟩,⟨Z650,Z1503,Z2359,Z3716⟩,⟨(R u82 Z912 82),(R u103 Z1790 103),Z2710,Z3883⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,Z1190,Z2088,Z3196⟩,⟨⟨(R u65 Z434 65),Z4117,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,Z2250,Z3506⟩,⟨Z690,Z1529,(R u63 Z2394 63),Z3765⟩,⟨(R (R Z969 u87 87) u115 115),(R u98 Z1836 98),(R (R Z2800 u117 117) u120 120),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1248,(R u34 Z2125 34),(R u63 Z3265 63)⟩,⟨⟨Z515,(R Z4135 u115 115),Z515,Z515⟩,Z1421,(R Z2299 u61 61),Z3577⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1618,Z2511,Z3827⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R (R Z322 u15 15) u39 39),Z4055,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,Z1288,Z2177,Z3327⟩,⟨⟨Z571,(R Z4155 u115 115),Z571,Z571⟩,Z1464,Z2335,Z3618⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3859⟩,⟨(R (R Z1075 u87 87) u117 117),(R u119 (R u103 Z1987 103) 119),Z2978,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1132,Z2052,(R Z3093 u59 59)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,(R (R Z1366 u31 31) u59 59),Z2229,Z3439⟩,⟨Z654,Z1508,Z2367,Z3724⟩,⟨Z922,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4019 u87 87),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u56 Z1198 56),Z2096,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1401,Z2257,Z3536⟩,⟨Z705,Z1536,Z2453,Z3786⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),(R u56 Z2872 56),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1260,(R u98 Z2145 98),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1429,Z2309,Z3589⟩,⟨Z789,(R Z1630 u31 31),Z2541,Z3831⟩,⟨Z1026,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u103 Z333 103),(R Z4059 u115 115),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1299 18),Z2185,Z3335⟩,⟨⟨Z589,(R Z4160 u117 117),Z589,Z589⟩,(R (R Z1473 u31 31) u61 61),Z2341,Z3633⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2647,Z3863⟩,⟨(R u18 Z1083 18),(R u119 (R u103 Z1996 103) 119),Z2992,Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
