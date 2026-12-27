import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1871700 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 123709085573321) (lf 12483076154) (lf 9518817198302440800262)) (node (lf 10537361547) (lf 63229100089443) (lf 10537361547) (lf 10537361547)) (node (lf 97318524510351) (lf 3522841) (lf 97318524510351) (lf 97318524510351)) (node (lf 12953551032) (lf 442392) (lf 12953551032) (lf 12953551032))) (node (node (lf 22541666230281) (lf 7852433429) (lf 138551351017536) (lf 22541666230281)) (node (lf 990878240020267148) (lf 129758144315562) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106114751733905) (lf 3539279) (lf 106114751733905) (lf 106114751733905)) (node (lf 47834057990151) (lf 11677319203) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 9731956871) (lf 121510733373595) (lf 9731956871) (lf 9731956871)) (node (lf 1859747) (lf 132507057856721) (lf 1859747) (lf 1859747)) (node (lf 103916399583387) (lf 3514795) (lf 103916399583387) (lf 103916399583387)) (node (lf 129207314784459) (lf 105564793733166) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 14161207443) (lf 139103322218715) (lf 14161207443) (lf 14161207443)) (node (lf 15637881001) (lf 1711436585126035516) (lf 15637881001) (lf 15637881001)) (node (lf 139100906021037) (lf 3416479) (lf 139100906021037) (lf 139100906021037)) (node (lf 1504246261309063238) (lf 13825065014) (lf 1504246261309063238) (lf 1504246261309063238)))) (node (node (node (lf 1204363) (lf 132506252353737) (lf 131953878499386) (lf 1204363)) (node (lf 12550627475) (lf 2007269) (lf 12550627475) (lf 12550627475)) (node (lf 96768768655502) (lf 3195173) (lf 96768768655502) (lf 96768768655502)) (node (lf 680003) (lf 14630469656) (lf 680003) (lf 680003))) (node (node (lf 10403045515) (lf 1540279456911474758) (lf 128656685744206) (lf 10403045515)) (node (lf 1261718) (lf 68727060930637) (lf 1261718) (lf 1261718)) (node (lf 98968060313746) (lf 3473751) (lf 98968060313746) (lf 98968060313746)) (node (lf 99135754527527676485877768) (lf 12482723875) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 11745222791) (lf 990912328639266970) (lf 11745222791) (lf 11745222791)) (node (lf 1482925) (lf 132506722107568) (lf 1482925) (lf 1482925)) (node (lf 103366643761306) (lf 3457387) (lf 103366643761306) (lf 103366643761306)) (node (lf 1053962173263995018) (lf 119858445107246) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 46731190542357) (lf 139103322218701) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167038635) (lf 139104060407996) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557073053) (lf 95667175669776) (lf 106115557073053) (lf 106115557073053)) (node (lf 114912858300559) (lf 827446) (lf 114912858300559) (lf 114912858300559)))) (node (node (node (lf 1105927) (lf 50033618231379) (lf 12885606464) (lf 1105927)) (node (lf 14698373275) (lf 16175145129) (lf 14698373275) (lf 14698373275)) (node (lf 106114751783085) (lf 3178821) (lf 106114751783085) (lf 106114751783085)) (node (lf 1876169) (lf 16912449560) (lf 1876169) (lf 1876169))) (node (node (lf 13624500363) (lf 1777753) (lf 15369715802) (lf 13624500363)) (node (lf 18143888220177) (lf 132507057873069) (lf 18143888220177) (lf 18143888220177)) (node (lf 12416622741) (lf 3473755) (lf 12416622741) (lf 12416622741)) (node (lf 1663051) (lf 14631067738) (lf 1663051) (lf 1663051))) (node (node (lf 9346855575561) (lf 53332555816989) (lf 9346855575561) (lf 9346855575561)) (node (lf 92370185240710) (lf 68727329415221) (lf 92370185240710) (lf 92370185240710)) (node (lf 68723570860061) (lf 3482023) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832738507) (lf 11677777966) (lf 14832738507) (lf 14832738507))) (node (node (lf 10134634630) (lf 1585320401323098192) (lf 10134634630) (lf 10134634630)) (node (lf 11879686315) (lf 3350935) (lf 11879686315) (lf 11879686315)) (node (lf 9298023808193998979228) (lf 113259361976336) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 114363102445710) (lf 16107044918) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 11208417415) (lf 50033618214931) (lf 12885737536) (lf 11208417415)) (node (lf 85837127537679366701088780) (lf 1630361895557480490) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 132504104607919) (lf 3359055) (lf 132504104607919) (lf 132504104607919)) (node (lf 125358554317000) (lf 105563585773596) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 918828891648401546) (lf 1794139) (lf 15705350250) (lf 918828891648401546)) (node (lf 53328528744465) (lf 9298226494919463764140) (lf 53328528744465) (lf 53328528744465)) (node (lf 11511056563710617616424) (lf 3408225) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 58829174300683) (lf 16107462768) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 1204243) (lf 68725718556701) (lf 1204243) (lf 1204243)) (node (lf 12416524455) (lf 134155989614776) (lf 12416524455) (lf 12416524455)) (node (lf 139101174472891) (lf 3187075) (lf 139101174472891) (lf 139101174472891)) (node (lf 14027432077) (lf 138550143057966) (lf 14027432077) (lf 14027432077))) (node (node (lf 1269787) (lf 12986944727638820388896) (lf 1269787) (lf 1269787)) (node (lf 15906250925) (lf 3490065) (lf 15906250925) (lf 15906250925)) (node (lf 483383) (lf 131951059927056) (lf 483383) (lf 483383)) (node (lf 53331750412305) (lf 113262180548666) (lf 53331750412305) (lf 53331750412305))))) (node (node (node (node (lf 1138823) (lf 132506252353743) (lf 15369453626) (lf 1138823)) (node (lf 12550643867) (lf 15302680738) (lf 12550643867) (lf 12550643867)) (node (lf 792729753094504590) (lf 3391773) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12953551024) (lf 12482723864) (lf 12953551024) (lf 12953551024))) (node (node (lf 40133852274697) (lf 14564368595) (lf 13825130574) (lf 40133852274697)) (node (lf 990895282651873428) (lf 129207784521898) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 132504104607913) (lf 3359063) (lf 132504104607913) (lf 132504104607913)) (node (lf 13423403142) (lf 11678277678) (lf 13423403142) (lf 13423403142))) (node (node (lf 11745239183) (lf 120960977617098) (lf 11745239183) (lf 11745239183)) (node (lf 10773348927599370633250) (lf 132507057660081) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 846779546229620890) (lf 3539297) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 129207314800843) (lf 11677491246) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 12013756563) (lf 123709890977949) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 139104597410012) (lf 1400875) (lf 1400875)) (node (lf 139100906021021) (lf 3383707) (lf 139100906021021) (lf 139100906021021)) (node (lf 1504246261309063182) (lf 704566) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 1335435) (lf 8855378520966094717072) (lf 12483182650) (lf 1335435)) (node (lf 14698111123) (lf 1908841) (lf 14698111123) (lf 14698111123)) (node (lf 96218677297294) (lf 3326245) (lf 96218677297294) (lf 96218677297294)) (node (lf 11953940565911115726914) (lf 1875992) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 11476787339) (lf 1540279456911474710) (lf 131955220676686) (lf 11476787339)) (node (lf 1261710) (lf 68727060930605) (lf 1261710) (lf 1261710)) (node (lf 1482805) (lf 3359067) (lf 1482805) (lf 1482805)) (node (lf 14564270279) (lf 12483584058) (lf 14564270279) (lf 14564270279))) (node (node (lf 13892706439) (lf 120410617757850) (lf 13892706439) (lf 13892706439)) (node (lf 1876141) (lf 64329148555347) (lf 1876141) (lf 1876141)) (node (lf 102816283967642) (lf 3375473) (lf 102816283967642) (lf 102816283967642)) (node (lf 1053962173398212746) (lf 123156980039726) (lf 1053962173398212746) (lf 1053962173398212746))) (node (node (lf 99516339626131) (lf 123709890863261) (lf 99516339626131) (lf 99516339626131)) (node (lf 129205167055019) (lf 1139544861982818492) (lf 129205167055019) (lf 129205167055019)) (node (lf 139101174472877) (lf 9664118800) (lf 139101174472877) (lf 139101174472877)) (node (lf 114363102478534) (lf 1876022) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 10134610055) (lf 63227757764691) (lf 119859653066816) (lf 10134610055)) (node (lf 8043618171440365453450) (lf 1925227) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106114751783081) (lf 3342661) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745101) (lf 95667980976156) (lf 1745101) (lf 1745101))) (node (node (lf 15944059559947) (lf 53332287348761) (lf 138553095848026) (lf 15944059559947)) (node (lf 35736342732825) (lf 139104127639757) (lf 35736342732825) (lf 35736342732825)) (node (lf 16443187381) (lf 3490139) (lf 16443187381) (lf 16443187381)) (node (lf 50033081294923) (lf 1876131) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 82209907429036952849072140) (lf 51133398294557) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1384489) (lf 2007257) (lf 1384489) (lf 1384489)) (node (lf 106115557187765) (lf 3506545) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906480331) (lf 128654538260526) (lf 15906480331) (lf 15906480331))) (node (node (lf 84628054144109948558278664) (lf 1585320401323098144) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12684992683) (lf 3482023) (lf 12684992683) (lf 12684992683)) (node (lf 532539) (lf 9664380944) (lf 532539) (lf 532539)) (node (lf 113813011087502) (lf 933942) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 13355901063) (lf 63227757748243) (lf 128655746220096) (lf 13355901063)) (node (lf 85837127663781805736280084) (lf 130307900137643) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 132503030849681) (lf 3408207) (lf 132503030849681) (lf 132503030849681)) (node (lf 1630279) (lf 119857237147676) (lf 1630279) (lf 1630279))) (node (node (lf 1171471) (lf 1558296054712647754) (lf 16913309820) (lf 1171471)) (node (lf 1368227) (lf 9298240007367613317292) (lf 1368227) (lf 1368227)) (node (lf 12953526453) (lf 3440993) (lf 12953526453) (lf 12953526453)) (node (lf 99740291233316286277107722) (lf 16912769148) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 10134659219) (lf 68725718491165) (lf 10134659219) (lf 10134659219)) (node (lf 15637749927) (lf 2072701) (lf 15637749927) (lf 15637749927)) (node (lf 103916399665309) (lf 3219847) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906611405) (lf 12482723894) (lf 15906611405) (lf 15906611405))) (node (node (lf 50029725442067) (lf 15101296856) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992653) (lf 3522833) (lf 12684992653) (lf 12684992653)) (node (lf 483375) (lf 10469212184) (lf 483375) (lf 483375)) (node (lf 62127843434513) (lf 12482953274) (lf 62127843434513) (lf 62127843434513))))) (node (node (node (node (lf 1204359) (lf 123709085573265) (lf 12483084346) (lf 1204359)) (node (lf 14698127515) (lf 1876195) (lf 14698127515) (lf 14698127515)) (node (lf 96768768688294) (lf 3522845) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953518256) (lf 12885426200) (lf 12953518256) (lf 12953518256))) (node (node (lf 5033287691) (lf 14832836821) (lf 119860592590926) (lf 5033287691)) (node (lf 990895282651824268) (lf 1941613) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8855234388183685070992) (lf 3408215) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7047028807) (lf 442403) (lf 7047028807) (lf 7047028807))) (node (node (lf 11745222795) (lf 120960977617050) (lf 11745222795) (lf 11745222795)) (node (lf 1417385) (lf 132506990739632) (lf 1417385) (lf 1417385)) (node (lf 103366643826858) (lf 3359083) (lf 103366643826858) (lf 103366643826858)) (node (lf 981897982156300426) (lf 113261375242286) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 14161240211) (lf 139103322218709) (lf 14161240211) (lf 14161240211)) (node (lf 102816082665643) (lf 139104597409980) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115557138589) (lf 9663873040) (lf 106115557138589) (lf 106115557138589)) (node (lf 1504246261309030414) (lf 14630469686) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 1335443) (lf 8855446076609772716176) (lf 138550948364346) (lf 1335443)) (node (lf 12550627467) (lf 62129454243913) (lf 12550627467) (lf 12550627467)) (node (lf 1450033) (lf 3211577) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 15704342552) (lf 1679561) (lf 1679561))) (node (node (lf 11476885643) (lf 1540279456911376406) (lf 138552290541646) (lf 11476885643)) (node (lf 1228942) (lf 139104396091627) (lf 1228942) (lf 1228942)) (node (lf 12416622771) (lf 3391835) (lf 12416622771) (lf 12416622771)) (node (lf 14564335817) (lf 12886237248) (lf 14564335817) (lf 14564335817))) (node (node (lf 13892968591) (lf 1810525) (lf 13892968591) (lf 13892968591)) (node (lf 1876149) (lf 2007157) (lf 1876149) (lf 1876149)) (node (lf 1548349) (lf 3408241) (lf 1548349) (lf 1548349)) (node (lf 1679437) (lf 11677769774) (lf 1679437) (lf 1679437))) (node (node (lf 1237015) (lf 9298154428528259072156) (lf 1237015) (lf 1237015)) (node (lf 8633859947400709554314) (lf 3162371) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 139101174472861) (lf 102264245534736) (lf 139101174472861) (lf 139101174472861)) (node (lf 936862535504150670) (lf 835638) (lf 936862535504150670) (lf 936862535504150670)))) (node (node (node (lf 11208351879) (lf 63228026200147) (lf 123158187999296) (lf 11208351879)) (node (lf 1286173) (lf 1630362445917470794) (lf 1286173) (lf 1286173)) (node (lf 132503030849705) (lf 3490121) (lf 132503030849705) (lf 132503030849705)) (node (lf 1876173) (lf 10469425180) (lf 1876173) (lf 1876173))) (node (node (lf 24740957921293) (lf 15101272277) (lf 15369764960) (lf 24740957921293)) (node (lf 53328528777241) (lf 139104127639725) (lf 53328528777241) (lf 53328528777241)) (node (lf 16443220149) (lf 3539291) (lf 16443220149) (lf 16443220149)) (node (lf 58829979639883) (lf 15704342563) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 82209907429036952849072136) (lf 68725718605853) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7046897705) (lf 2007225) (lf 7046897705) (lf 7046897705)) (node (lf 106115557187757) (lf 3539313) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832771277) (lf 131953073193006) (lf 14832771277) (lf 14832771277))) (node (node (lf 84628054252200188107210772) (lf 1585320401323032608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15906218155) (lf 3375377) (lf 15906218155) (lf 15906218155)) (node (lf 532535) (lf 15369109520) (lf 532535) (lf 532535)) (node (lf 1712209) (lf 16912449590) (lf 1712209) (lf 1712209)))) (node (node (node (lf 13356032135) (lf 63228026183699) (lf 131954281152576) (lf 13356032135)) (node (lf 85837127663781805736280076) (lf 129758144512202) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106114751766673) (lf 3440975) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834058006599) (lf 15369207836) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 43431850270731) (lf 1558296054712647706) (lf 138554169589866) (lf 43431850270731)) (node (lf 1400995) (lf 1657386792527724592) (lf 1400995) (lf 1400995)) (node (lf 12953526441) (lf 3473761) (lf 12953526441) (lf 12953526441)) (node (lf 120410416455883) (lf 11677384750) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 10403111059) (lf 123709890978005) (lf 10403111059) (lf 10403111059)) (node (lf 12416589993) (lf 1711436585663037500) (lf 12416589993) (lf 12416589993)) (node (lf 139100906021045) (lf 3375485) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832738445) (lf 12885426230) (lf 14832738445) (lf 14832738445))) (node (node (lf 50031738724379) (lf 15101296848) (lf 50031738724379) (lf 50031738724379)) (node (lf 15906349229) (lf 3408153) (lf 15906349229) (lf 15906349229)) (node (lf 450607) (lf 1335320) (lf 450607) (lf 450607)) (node (lf 62128917192721) (lf 119859250413626) (lf 62128917192721) (lf 62128917192721))))) (node (node (node (node (lf 1335431) (lf 132506252353741) (lf 128655343566906) (lf 1335431)) (node (lf 120407060603027) (lf 1941733) (lf 120407060603027) (lf 120407060603027)) (node (lf 96768768688270) (lf 3178789) (lf 96768768688270) (lf 96768768688270)) (node (lf 614467) (lf 13825064984) (lf 614467) (lf 614467))) (node (node (lf 10403029131) (lf 16443482325) (lf 15369617486) (lf 10403029131)) (node (lf 10403111055) (lf 68727060930667) (lf 10403111055) (lf 10403111055)) (node (lf 102816485367955) (lf 3424599) (lf 102816485367955) (lf 102816485367955)) (node (lf 4899528713) (lf 1335350) (lf 4899528713) (lf 4899528713))) (node (node (lf 13892706443) (lf 120960977551514) (lf 13892706443) (lf 13892706443)) (node (lf 1876137) (lf 132506990543024) (lf 1876137) (lf 1876137)) (node (lf 103366643826842) (lf 3391851) (lf 103366643826842) (lf 103366643826842)) (node (lf 1053955576194228362) (lf 11677646894) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 15944596496403) (lf 123709890928797) (lf 15944596496403) (lf 15944596496403)) (node (lf 129204361732267) (lf 139104597278908) (lf 129204361732267) (lf 129204361732267)) (node (lf 139101174472885) (lf 10939924496) (lf 139101174472885) (lf 139101174472885)) (node (lf 1504245711217672206) (lf 15033172022) (lf 1504245711217672206) (lf 1504245711217672206)))) (node (node (node (lf 89070240874630) (lf 1728595) (lf 113262583201856) (lf 89070240874630)) (node (lf 14698111115) (lf 62129454243881) (lf 14698111115) (lf 14698111115)) (node (lf 62126769446929) (lf 3547567) (lf 62126769446929) (lf 62126769446929)) (node (lf 1745097) (lf 16107044888) (lf 1745097) (lf 1745097))) (node (node (lf 13624369291) (lf 1540278906820018198) (lf 15704342614) (lf 13624369291)) (node (lf 10335993998) (lf 132507057873101) (lf 10335993998) (lf 10335993998)) (node (lf 12685090997) (lf 3440987) (lf 12685090997) (lf 12685090997)) (node (lf 15638077641) (lf 13825761358) (lf 15638077641) (lf 15638077641))) (node (node (lf 7600842263877932630150) (lf 68725987057755) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1026919682631073954) (lf 68727329415253) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 33539064438813) (lf 3457393) (lf 33539064438813) (lf 33539064438813)) (node (lf 14027432139) (lf 15369355310) (lf 14027432139) (lf 14027432139))) (node (node (lf 47832447000599) (lf 1843297) (lf 47832447000599) (lf 47832447000599)) (node (lf 8633913990596238000266) (lf 3187075) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9298010295745849426076) (lf 105562780467216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 114363102478478) (lf 15704342582) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 13355835527) (lf 63228026216531) (lf 15369502784) (lf 13355835527)) (node (lf 85835946946058649289785356) (lf 1630362445917274154) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106114751783057) (lf 3162443) (lf 106114751783057) (lf 106114751783057)) (node (lf 1876181) (lf 102265050841116) (lf 1876181) (lf 1876181))) (node (node (lf 42333143965709) (lf 15101272265) (lf 15704342629) (lf 42333143965709)) (node (lf 53328528777233) (lf 8855504637150434525356) (lf 53328528777233) (lf 53328528777233)) (node (lf 1515577) (lf 3375457) (lf 1515577) (lf 1515577)) (node (lf 50033081278475) (lf 15704809578) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 82209907429036952849055752) (lf 68725987057693) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879653543) (lf 1777849) (lf 11879653543) (lf 11879653543)) (node (lf 106115557187741) (lf 3449251) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906513101) (lf 11677876270) (lf 15906513101) (lf 15906513101))) (node (node (lf 84628054252200188107210760) (lf 1585320401054597152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685025453) (lf 3457297) (lf 12685025453) (lf 12685025453)) (node (lf 532527) (lf 128652524994576) (lf 532527) (lf 532527)) (node (lf 62128917192783) (lf 105565599039546) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 13745036271623) (lf 14228807826) (lf 12885835840) (lf 13745036271623)) (node (lf 846763051944411276) (lf 129758144512170) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 132504104607917) (lf 3457359) (lf 132504104607917) (lf 132504104607917)) (node (lf 56630687948871) (lf 138548935098396) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 43431850270727) (lf 1558296054712582170) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466531) (lf 1657386792259289136) (lf 1466531) (lf 1466531)) (node (lf 1531963) (lf 3490145) (lf 1531963) (lf 1531963)) (node (lf 129206509478091) (lf 102266258800686) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 12013723795) (lf 123709890977997) (lf 12013723795) (lf 12013723795)) (node (lf 15637815465) (lf 1711436585662906428) (lf 15637815465) (lf 15637815465)) (node (lf 103916399599773) (lf 3391869) (lf 103916399599773) (lf 103916399599773)) (node (lf 1695823) (lf 548918) (lf 1695823) (lf 1695823))) (node (node (lf 10537361555) (lf 15101264080) (lf 10537361555) (lf 10537361555)) (node (lf 1433647) (lf 3473689) (lf 1433647) (lf 1433647)) (node (lf 106115490054320) (lf 11677319192) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709085573325) (lf 123157785346106) (lf 123709085573325) (lf 123709085573325))))))
set_option maxRecDepth 65536 in
private def p1871700 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66221fc1f703c1 0x5d41de4441835a 0xd8c1a5444382ee 0xbe61a082f8888b) (w 0x2aa223c0eb0215 0xf6a224c0ad00ba 0xb92225c17302ea 0xce2226c0f301ea)) (q (w 0x51a227c35f06c2 0x134055416382c6 0xef402683e088a3 0x1156022800e88a7) (w 0xf6222bc3bd074e 0xc7a22ac3bb08aa 0x82413f431f86a2 0xcae1b1832a88b3))) (q (q (w 0xec4007445b866e 0xeb61d6800e8763 0x5ba1d5c3ab001d 0x11760c0818501ee) (w 0xc2c0c582f10625 0x97c100819888bf 0x9a4132819888c3 0x119607c818288c7)) (q (w 0x1092233c16b05d2 0x662212c3c9009a 0xecc00741ff83fe 0xc9e1ab83268767) (w 0x3a191c3630645 0x4440c14357874e 0xd841af43a782d6 0xf6408880ce86bf)))) (q (q (q (w 0xf621ddc43b0776 0x62a1ddc3bb0226 0xa24172443b8622 0x5f41dd4469850e) (w 0xbc418543bb87ea 0x11405542f18186 0x11ae0be83c08617 0x11b620783dd009a)) (q (w 0x11b40bb817508a5 0x10540ba83e688db 0x11c608c817e88df 0x9e21c7c119071d) (w 0x22c0544279889e 0x11ce1b18318889f 0x11de0f28475866e 0xc94196c3610659))) (q (q (w 0x5ac08f8182864b 0xe8e1d1800e88f3 0xd3a1d7c3af001d 0x75c15d42f385e6) (w 0xd8c1a2434f850e 0x7cc0e781c8868b 0x92c0e881c6839f 0x2240544363848a)) (q (w 0x11f614382b888f7 0xc1c23fc35905d9 0x2a2240c0c30002 0xbb4000448380be) (w 0x2403842ed85de 0x21405542ef8006 0xd361af834c890b 0x602057c2ef015d))))) (q (q (q (q (w 0x3c40774487829a 0x122e00c80ac8913 0x123608584890211 0x123e05d80bd0215) (w 0x184054448d891a 0x30414282828923 0xa1602580ac8507 0xd2218cc4450631)) (q (w 0x35c083434986a2 0x35c00c80d0888b 0x42a06bc1070216 0xd1a249c48d005a) (w 0xb0c15b434786c2 0xc5e1ac83168587 0x9ec13f825d08c1 0x12c02683a286b3))) (q (q (w 0xf1402483ae88c3 0xa4212808b08c2 0x92a212c0ad0152 0xa9c17044958386) (w 0x12e02581f2892f 0xaf2175c13305d5 0x97c0cc4499854e 0x127612f82428937)) (q (w 0x91224fc04d03dd 0x8dc0cc424583a2 0x128e0d581988943 0x2aa24dc25d0935) (w 0x7fa252c27d03d2 0x3f423241ff8402 0x1340f94201869e 0xdf61be800e869f)))) (q (q (q (w 0x11960c2812f0305 0x62c000847f0621 0x5640ab826c8003 0x82610481988623) (w 0x11fe13f81d504f5 0x30a253c05d0159 0x6b413d445f88be 0x88c12141ad84fa)) (q (w 0x12a60fe82768447 0x92a255c34106a5 0x6dc0004245848a 0x76c15c44ad8366) (w 0x78c23a82708573 0xa9c14a44af83ee 0x86410880008963 0x128611a84a08967))) (q (q (w 0x42a103c2070411 0xa40f74209888a 0xacc14e4445805e 0xcfe255833e8567) (w 0x62a255c1210309 0x8cc1bf418b8626 0x7bc00b81ea8627 0xc4e18983c6802f)) (q (w 0x68a025c04b0789 0x9d200bc1eb002e 0x2441df41a388b6 0xcec193822a88b7) (w 0x116e0bc845a8677 0x127225ac1bf002d 0x11d413a449d8382 0x11dc13b447583c6)))))) (q (q (q (q (q (w 0xcce1a0833288ef 0x71225bc179077d 0x12e614f829d0062 0x12ee13e822504fd) (w 0x12f60418157028d 0x10fa25fc19f03c1 0x2fc094443f833e 0x3be05e80ee8253)) (q (w 0x342076c0bd01d9 0xa1c15b40d18176 0xaee14382ba856f 0x1222023c04708c1) (w 0x5f422d4461817a 0x6ee0c381ba88b7 0x35a143c2870585 0x61c25640d7891e))) (q (q (w 0xb0e0c484b2830f 0x30a183c3070185 0xc540d440c38612 0xc0e1b083028353) (w 0x6a217bc35105ed 0xc3c17d41a98682 0xc06187830085f7 0x30a182c30f0609)) (q (w 0x2ec00740c386b6 0x306060800e8177 0x3a05ec0bd001d 0xee400740bf817e) (w 0xc3e1db800e8613 0x33a007c367001d 0x2c0674007800e 0x3600680ce8017)))) (q (q (q (w 0x12fa067c1d7050d 0xc561e28287836a 0xc521a0c32d0635 0xef218ac1f50406) (w 0x1c05f435182f2 0x1e4055435b8016 0x55401580ec86c3 0x3b605581470296)) (q (w 0xb7615e834d05b9 0x2c00680070745 0x16002809286cf 0x8fa14ac3470529) (w 0x12e40d881e906c2 0x8740c34361853a 0xede1a0823a843b 0xf140da8217062a))) (q (q (w 0xc9411543158406 0xa5418d4325847a 0xa041538287036a 0xf241e284b907a6) (w 0x60c09e8124852b 0x3a405581410302 0xee614e829f03d2 0x12260a280890251)) (q (w 0x494078848f8292 0x6040c1813d0276 0xf4c15382e1029a 0xf540bc83bf0772) (w 0x80414a8205077a 0xf5c1e383d507b2 0x110c1e0412583ea 0x3b2092c125040b))))) (q (q (q (q (w 0xd8414a804700be 0xefc10080a90156 0x110c0bc80790782 0x4941ae832b047a) (w 0xf541ec824d03ea 0xf241e38217077a 0xf4414184bb07ae 0xf3c0cc825d04ca)) (q (w 0x9961998352824b 0xf3c09d813d06cd 0xac416c8205052b 0xc541e984b90582) (w 0x12ec1e883c90406 0xa0c12e824d078e 0x6641138225024a 0xefa092c3d7079e))) (q (q (w 0x3d415d420386a2 0x496092827a840b 0xca2158c0150175 0xaa422f42c18692) (w 0x8d409242a98556 0xd9a092c3cf0332 0x74c0e34315879e 0xcce05a837e8653)) (q (w 0xabe15781c10539 0x7940f080250375 0x6ee1998392804b 0x522199c0910151) (w 0xcec139434982b2 0x91c032821e8677 0x97c0e0849d00cb 0x81c13e421f8326)))) (q (q (q (w 0xd860cf822886a3 0xa8c14e80e90575 0x554074814886cf 0xa8c0ed820481d3) (w 0x7542204205853a 0x19412141d5844a 0x90e0e082b280cb 0x18e0a480630251)) (q (w 0x4960c781930249 0xd820c7c2150439 0x6ac00b4215842e 0xcfc15e401783d6) (w 0x6360c684b48357 0x8a20f5c2170455 0x9b413e421d842e 0x8dc231827c8453))) (q (q (w 0xb4c17142b384fe 0x6d41db828685a7 0xcfe09982e485c7 0x6ae0fe81ab0951) (w 0x80a1b0c1b1087d 0x2dc1c943b782a6 0xf4414682a88773 0xafc16f82d1059e)) (q (w 0xcf419c82f306be 0x95c05b82730356 0xda40ab81fd0726 0xc5406981210406) (w 0xf5c0c2810d01ee 0xf541d083c3079a 0xedc0a6823107b2 0x34e16b83cb0302))))))) (q (q (q (q (q (q (w 0xc52146c1570405 0x3dc16c80df076e 0xb34154c181030a 0x53419c835f05be) (w 0x95c1468392859f 0xb3e0c082cf051b 0x80c13a81570771 0xc54090836903fa)) (q (w 0x61407b82a9026a 0x60414682cf0302 0x1f411e40f787aa 0xf2c07b83d880fb) (w 0x122407440d381a6 0x2e40d582a707a6 0x474078837f06d2 0x43410182950276))) (q (q (w 0x55414a40e98306 0xf5407480f78406 0xf2c1ec80d30626 0x3a603f835681a7) (w 0x93c1ca808507c9 0x204074411d84ae 0x3a611983e28103 0x46c1f842038702)) (q (w 0xd5a08dc1f706d6 0x7de1f5800d0016 0x21c1244275800e 0x93c12b83e5072a) (w 0x824068810a810f 0x92602681f08413 0x91412580eb038d 0x115c02f80610296)))) (q (q (q (w 0x24402680450092 0x112c04883330156 0x9220e3c44302ee 0xb0414c41cf839e) (w 0xfcc1f68281042a 0xf8410ac1b50462 0x38c07583ef039e 0xd5c00c801b0216)) (q (w 0x112c055808d00ba 0x71c1f183e50886 0x3ac10a83ee848b 0x29c02f814b01c6) (w 0x914229804908ae 0xf9422181770896 0x115a0e3c3e3038e 0x5dc225804908f6))) (q (q (w 0x71c05681c70886 0x234044835682ef 0xa7c0e981c4838f 0x641ab41c58546) (w 0x114c048808b091a 0x8561de83e5084a 0x128a122c3eb04e9 0x7be0f781f103a2)) (q (w 0x912124c1650301 0x1c213ac16902ca 0x5ec10a428d8036 0xf9404881c307b6) (w 0x7cc0d8802f047e 0x9cc19b832b051a 0x2ac02e8079023a 0x34208ec1df015a))))) (q (q (q (q (w 0x54c12240db81b6 0x3ec01c41f382aa 0xdaa07dc0a10146 0xfb210ac3f103f6) (w 0x79c146c3e3033e 0xfbc01d8453036a 0x174222835683cf 0x7f413c84968553)) (q (w 0x17c00980be84f3 0xb3e045824a8583 0x42a05fc05f017d 0x4a2168c0bd0176) (w 0xc4e0a4814b02a6 0xb62199c2a50541 0xb5c13d4227844e 0xce6094814485af))) (q (q (w 0xce01980350901 0x1ee03d80670135 0x51407a8269056d 0x18a07ac2e505ce) (w 0x3d415b80c9089a 0x74c151406385ca 0x7ec15f40f5853e 0x110c23583dc83a7)) (q (w 0x9440d1823e84d3 0x44c08880068347 0x2c00383aa867b 0x5e41d543b78806) (w 0x5e41f243b986ae 0x5f425b43c187fa 0x8fc1a081e28787 0x2f405d81048683)))) (q (q (q (w 0xac205dc00b000e 0xa608381050052 0x7cc0aa817d0629 0x95417483f48563) (w 0x3405d43d1849a 0x126418c81e28177 0xeb21e9c1fb036a 0x105c003800b001a)) (q (w 0x109602483ac882f 0xb1416481d708f9 0x6d40fc81a2887f 0x109602284248883) (w 0x110e0fc81b508e9 0x412222c12f0289 0x11b2226c0dd01b2 0x123a22fc03b0886))) (q (q (w 0x39c246446382c2 0x944221446b8216 0x10cc1cf842d087a 0x43e08783d2885b) (w 0xad607382b5053d 0xe7a21ec12d0889 0xca1cfc24f04a2 0x7e423b44458042)) (q (w 0xfdc0bc83dc88eb 0x1141dc444b8896 0x5e412243b98092 0x110c1b543b7876e) (w 0x11de1f783e107ce 0x3412281790805 0xab615682c488f7 0x78a23ec4930155)))))) (q (q (q (q (q (w 0xfba240c473030e 0xfc220dc41b02ea 0x95c23b410f821e 0xe541f283f507ce) (w 0xe74220843488ef 0x4ec09e80068913 0x10841278442891b 0x93c1fa44938826)) (q (w 0x10940ba8456893b 0xf92212c0ff0092 0x5f414a445782ea 0x128e09e813b048a) (w 0xf261e4817d07c9 0x12a61d1817d06ad 0xf2e1e5817d07cd 0xe7c1cd82570865))) (q (q (w 0x2ac01581488737 0x4a40a5439f811a 0x9ec23f826c8867 0xf5c0be83f2895b) (w 0x5f41ea44b3842e 0x5f41e343d587e2 0x4ec13443c787c6 0x9541188324896b)) (q (w 0x1e40418393095a 0x12de09283d90472 0x12e605582c10285 0xb0605582c1028d) (w 0xc9411984b70795 0xe4c1ec825500f2 0x3c418a44bb8106 0x4a40a2818301ba)))) (q (q (q (w 0xbbc13482c100ba 0x17409444bf896a 0x91407884b9028a 0x12fc0be818301ba) (w 0x4a61778269096a 0x15411e80230585 0xc8418d82fb065a 0xd040f281b70366)) (q (w 0x3e41f883d103f6 0x4341f483a5023e 0xe040cf848d0162 0xce207cc01107d6) (w 0xc86246813b01e2 0xf1c13480f907d9 0x20c1ca81c700f2 0xf841b5809107ca))) (q (q (w 0x2b4142803b0082 0x71c13481290306 0x1040aa848c8083 0x1061f58269038e) (w 0x2a409481550945 0x12a020c2690082 0x69c0cd81b1030e 0xcac03b822d047e)) (q (w 0xd0c19b83010646 0xc9413982190422 0xf3409b82330376 0xf1c1bf806f0742) (w 0x116c1e4808300f2 0x5f404683a30022 0x60a025c0890082 0x85c25b81590642))))) (q (q (q (q (w 0xdfc03783cf07ae 0x5f404683a3078e 0x10422d83c90112 0x12e02583cb04d2) (w 0x9541ec84670529 0xf241c9804b049a 0x5f4134845b0106 0x3dc094404b8082)) (q (w 0x1040be82690152 0xac18940418096 0x13a025c2690952 0x92c07681c30956) (w 0x12c004806100be 0x2a405580130082 0x9a40a98155062a 0x17e1cf82c08097))) (q (q (w 0x3b207bc2ef0151 0x2fc0278061092a 0x61409080f706ae 0x17c025817d03e6) (w 0x9a405480ab0026 0x75c0c6404b8082 0x48c1418367053a 0x12b207bc15903e6)) (q (w 0x34c09281ff002e 0x5f41e783150246 0x54c0aa815901ee 0x5e1348041030a) (w 0x3de13481530561 0x12f40908017009d 0x61407b80bf04d2 0x104134805f01da)))) (q (q (q (w 0x5e05480bf0096 0xf1c10184b30675 0x12c1e4825500da 0x9b202fc3810162) (w 0x129413f81d1044a 0xe5402f836a817f 0x2fc1e580d302fa 0x48c090804f03d2)) (q (w 0x2ac00b804b0776 0x9a40a9815902ae 0x104134818501ee 0x2a402082690302) (w 0x2a400980aa802f 0xac00484328097 0x5c13481530156 0x10413481810096))) (q (q (w 0xe9416183e2802f 0xf840d981b707d2 0xbcc19982bc8097 0xfbc025823d0662) (w 0x9a40c2810d07a6 0xdac0fd83410362 0x2b401d83e107aa 0x13e0ce83c68097)) (q (w 0xc6c1af833305c1 0x6c4025804f03ca 0xf4c0fd83ef0682 0xe541b583e104aa) (w 0xf541348185021a 0xafa025c0ad0076 0x11cc1a981e5034a 0x8c02a82f505f2)))))))) (q (q (q (q (q (q (q (w 0x63c1eb404f83f6 0x61a02fc3a1079a 0x1ec04d82df0442 0xcd4195830506ba) (w 0x2c4027805f047a 0x9540fd834106fe 0xe841c98369078a 0xec025817d079a)) (q (w 0x441e480ad050a 0x9a40c283bb021a 0x85c1eb401187aa 0x2441e4837f0976) (w 0x85c1f9404b802e 0x5f41ca8255064a 0x4403683c70096 0x48403c814d0282))) (q (q (w 0x48c04680890952 0x6141dd808301ee 0x9a40a981590082 0x13e00b80910792) (w 0xf2c256822704f5 0xf1c02782310466 0x5c041809101be 0x56407b8041030a)) (q (w 0x12c0be838104d2 0x484008806d078e 0x1e402081850246 0x23404484a90106) (w 0x54c0ac814d0122 0x3dc00b814104d2 0x4613480410302 0x5e0c181410205)))) (q (q (q (w 0x7ec11f82650579 0xe341c381b5054e 0xd9408580eb039e 0x5c0868117071e) (w 0xe4400d801904aa 0x2441c4838506f6 0xc05580ad00f2 0x1060ba80110092)) (q (w 0x3ac025c1db056d 0x4cc21e82e705ca 0x464088833d009f 0x640ac80170302) (w 0x2ac05683850716 0x440ba80410092 0x110408d81a2802f 0x5c1c04041836a))) (q (q (w 0x17e04680aa802f 0x340a981270285 0x1ee08081110226 0x3205bc0b70885) (w 0x4bc0aa80bf827a 0x22403d81850306 0x44022837d0716 0x5c1c08175070a)) (q (w 0x37e06c810881a7 0xdf2076c0890155 0x3b4069801700be 0x1ec0c1401781a6) (w 0x2ac024804506fa 0x5d41c2808302ae 0x5c00883810716 0x28c0ee8038802f))))) (q (q (q (q (w 0x1094055405f813e 0x52203dc0830022 0x2ac04fc1830202 0x44041807b02ae) (w 0x12403880a880f7 0xfb2041c0ab0022 0x912069c41902ea 0xe6207bc41702ea)) (q (w 0xfb207cc39502ea 0xcc40fa831f050e 0x6d4237823f04fe 0x4240bb83e10082) (w 0xf74059808d039e 0x64223841b0036 0xf8c04883e5015a 0x440e3801700f2))) (q (q (w 0x11bc0bb827a8083 0xf94020824d04a2 0x34a020c09107ba 0x8c413f81f5050e) (w 0x46e0f5841e8167 0x46c11980b30829 0xcc4197831f064e 0x6d403c8017047e)) (q (w 0xba4067827c8167 0x9541288421082a 0x3940a080b3049a 0x73c084810b081e) (w 0x234056801b0032 0x104c00b806f0526 0x1040ba84110122 0x122c22340b38022)))) (q (q (q (w 0xeb4059841b019f 0x109407c804102ea 0x20c046807b0022 0x54c21e81808083) (w 0x12406740b3867a 0x71402382d0819f 0x3fc07580cf0182 0x1240598102808f)) (q (w 0x30624681808167 0x2cc07281410872 0x10e402480ad0032 0x2340088047061e) (w 0x11e02080830122 0x54c0c081110919 0x2ce0088041067a 0x834244849f084d))) (q (q (w 0x33e1ba81950322 0x82c0a080630451 0x6c00c81cf0216 0x72405880cf015a) (w 0x65c1ce83750862 0x2cc0c88289032a 0x1ec00b81170232 0x20c048808d00f2)) (q (w 0x12402382930082 0x5040c140638022 0x10404180630052 0xb540c040638022) (w 0x1154126815905ce 0x6d40fd83d30682 0xb4401d804d075e 0x45c08c800f0612)))))) (q (q (q (q (q (w 0x1e400880ff021a 0x18c1d880470082 0x3e041808d0122 0x5540a9844d0175) (w 0xecc0c281830282 0x104031800f011a 0x104a007c0110106 0x11e1f2804182ea)) (q (w 0x18e210817507e9 0x1ee1b5817506dd 0x934043824f0081 0x20e076800e8083) (w 0x3ec23781d904f9 0x2412680410142 0x66411b827e8083 0x31c13e826704d6))) (q (q (w 0x107c10b82e2810f 0xf92046c4110826 0x34c0468175021e 0x7d40638267040e) (w 0x2840ec80fa8123 0x21e03d80870122 0x2e4249845f08ad 0x72c020808708de)) (q (w 0x2a4030805b06c6 0x56c07580f70836 0x5c0a3814b02be 0xec00780890012) (w 0x10c03d846d009a 0x10616d80110106 0x224020816300c5 0xa941694041801e)))) (q (q (q (w 0x78c18d8347052e 0x11bc13e827b03ea 0x93407c8251036a 0x24248836280b7) (w 0x2460ba83f2810f 0xa64069808d0502 0x7d40f1831b068e 0x11bc1598047036a)) (q (w 0x21c023805b016e 0x3ac07b841b018e 0x52c0b0815d01c6 0xec0078089028e) (w 0x10c03d846d009a 0x10407c80110106 0xb2c048841e80b7 0xd7c11d829905be))) (q (q (w 0x9f2046c32d068e 0x7ec20e82c70572 0x79c0f1817503ea 0x2dc237808d0636) (w 0x11c06681b504aa 0x40420d808702e2 0x53407180eb01ca 0x22407f81470296)) (q (w 0x11b4026803b001e 0x44041804300f6 0x16c031804101f2 0x10600780890906) (w 0x5641a481010305 0x16e044809e808f 0x10aa031c431017d 0x8cc0708279087e))))) (q (q (q (q (w 0x110c2138423001a 0x684240407b8172 0x11d41088337033a 0x8cc0fc833b04e6) (w 0x10a41da843700de 0x10b423b807b085e 0x1ee13780590172 0x12bc070843f06f1)) (q (w 0xdcc0da800d0466 0x1ec1bb837506e2 0xc4416b406380c6 0x16c0ca8197086a) (w 0x22402680eb010e 0x4040208185001e 0x1ee05f80110106 0x10c01d801700c6))) (q (q (w 0x55c0aa814d008e 0x3ac043805b02a6 0x6140078089009a 0x4404181010082) (w 0x5c1cd807a802f 0x3ac0808087030a 0x5540448047009a 0x20c02d815302ae)) (q (w 0x460208011001e 0x22400884830295 0x4f40c2400f801e 0xb9402582e68023) (w 0x8c413d40178266 0x54c02781808083 0x4c00c8108808f 0x42401580ee8027)))) (q (q (q (w 0x37406c80c5089a 0x24c12082048097 0x4640c0827502ce 0x4242468113067a) (w 0xb4400c846b08fa 0x2b405582ef00ba 0x7da027c3eb0506 0x39c16c80110276)) (q (w 0xb7c14f82cd0202 0x8041ca81af02a2 0x98c0cc820707ea 0xf0412e826106c6) (w 0x29c030822f042e 0x93423f83eb00da 0x1240b983dd04f6 0xd7c02683b9008a))) (q (q (w 0x79418e83270636 0x5e40bd84530076 0x1f202dc1f5027e 0x22c1ca83e5042e) (w 0xcb402d80a900fe 0x114c0cf81e50636 0x934027803b0772 0xf9c13f827b03ea)) (q (w 0xf741c080e907e6 0xef41f1828307da 0x5ec0b9813f0462 0x5ac0bf404f82f2) (w 0x3f405d405b8222 0x75411181fe80c3 0x24c1ab801b03da 0x17405383eb05de))))))) (q (q (q (q (q (q (w 0x6f42504063827e 0x254031802f0126 0x18e09f805d07d6 0xeda03dc00d06b5) (w 0x8940f7408388f6 0x11e06480468113 0x222043c08b010d 0xb3c1e0408983aa)) (q (w 0x23611581eb041e 0x113a048c17907e5 0x87411683c100da 0x67c0f2831d064e) (w 0x13c04883e307da 0xef41dc84530076 0x25609f817902f6 0x24c16c821f0941))) (q (q (w 0x9240168461026a 0xa2c09d80d70302 0x44408982bf0106 0x1741a583eb021a) (w 0x25422580ad0156 0x4fc0bc817b077a 0x42400c8070813f 0x46404f83f08143)) (q (w 0x5e40bd83bd0142 0x112c05680ab00ba 0x28204fc095027e 0x28605680ab00ba) (w 0x60c1f2816d0939 0xdac1ca8117090a 0x9dc1c080b9016a 0x25404f83e704e2)))) (q (q (q (w 0xef4225804f066e 0x2560bc813f02f6 0xfb414e836107c1 0xfbc14183e3023a) (w 0x20c0b383f5054e 0x6ac15281110226 0x13c08683810172 0x4641f8811706d6)) (q (w 0x4fc225817b077a 0x4ec0c0409f82f2 0x44c041809f014f 0x5ec1de844b0222) (w 0x2542398179027e 0x20c0798106813f 0x6140c1812f01be 0x5ec1de844b013e))) (q (q (w 0x79204fc179027e 0x11cc01d80b3851a 0x27c0bd8453012a 0xa8204fc17907ce) (w 0x5e40bd83bd0202 0x25423981e30362 0x1fc02f40b5854a 0x17e004816500d6)) (q (w 0xc8c027808d0121 0x25423981e30362 0x5e409f83e300da 0x14c00f844480d7) (w 0xaf41aa82fb00aa 0xf940da83ef016a 0x78c03580a90116 0x11cc1f483a507be))))) (q (q (q (q (w 0x4641f8810d012a 0x2c422480590256 0x44c041805f072a 0x112c08b836b0222) (w 0x5e40bd83bd027e 0x82a029c4490076 0x6b413e843b039a 0x25c011824d00d2)) (q (w 0xbec1828057013a 0xcfc0c040238162 0xa9415583f502ce 0x53c0118355057a) (w 0xe941ef83070066 0x45c1b5810d07d2 0x20c095811907e2 0x77c22581110226))) (q (q (w 0x14c1dc80ab00f2 0x27c0bc817b077a 0xa3c1f64023827e 0xfc40868355057e) (w 0x5e40bd83bd0232 0xf8a019c13f0896 0x10ec1a981a9033a 0xdc06a806903a6)) (q (w 0xc0402b807700e6 0x8c010803305f6 0xe941ef804f05da 0x4641f8810d07d2) (w 0x14c1dc80ad00da 0xdac058803d007e 0xef409f844b022e 0x1ca011c17902f6)))) (q (q (q (w 0x13c01080330602 0x4fc225811706d6 0x860bc817b077a 0x14409b8487012d) (w 0xc04182807300ea 0xc3409c40338162 0x59c1fa82ab0186 0xe940b981370302)) (q (w 0x4ac08c83f107d2 0xef408881130106 0x4fc225817902f6 0x60417583f4807b) (w 0x25c126814d02a2 0x1d417e83030132 0x44c0418051007a 0x45c1b580b10222))) (q (q (w 0x112c0bc817b077a 0xf6152804f027e 0x444089813b0105 0x112c0bc817b077a) (w 0x6940c54051827e 0x126412a8259004a 0x5340b3809b07ea 0xbc418b80510302)) (q (w 0x15c01b8035060e 0xbfc17e82f70606 0xaf415f803d00e6 0x19c010803306aa) (w 0xf7c02780b10046 0x25423983e9074a 0xfc408b836b021a 0x44c041812b0232)))))) (q (q (q (q (q (w 0x112c056806d0222 0x14c1dc80ab00f2 0x4fc0bc817b077a 0x59406080808043) (w 0x444089808307d6 0x2ac0bc817b077a 0x2ca011c13f0896 0xee401183950042)) (q (w 0x11cc0bd83bd00a6 0x5e41c0813f012a 0x24c03183588043 0x6040b282ef072a) (w 0x44c04183eb0276 0x5e40bd83bd0222 0x112c22480ab015a 0x841f08453027e))) (q (q (w 0x8604f817902f6 0xee2011c211030d 0x284229803b00d6 0x5ec1de813f0042) (w 0x94c03e402582f2 0xe541f281870046 0x94054807f0116 0x78c0ce81a100b2)) (q (w 0x114c1dc83e303ca 0xef401080a10076 0x4fc1f483a502f6 0x254195847302f2) (w 0xe00180048043 0xf9c13f808904f9 0x4641b583f103fa 0x7d41f58109022e)))) (q (q (q (w 0x45c08c8214800b 0x141f081090047 0x4fc0bd83bd0896 0x282002c02102f2) (w 0x5ec1de80210046 0x960bc813f0896 0x7405682a90155 0x1401283e103e2)) (q (w 0x1601081f502f2 0xb1c16480e100c1 0xfc40c2818308ca 0x10c011836b03f6) (w 0x840fa800508a6 0x4fc22583bd07d6 0xa2002c17902f6 0xfc02a401d805a))) (q (q (w 0xa7c07a82ba8043 0x2c00682d08047 0x960888113067a 0xa624b834d0931) (w 0xa200bc0c9002d 0x1c05e403383f6 0x5640a24007801a 0x28c0138038801b)) (q (w 0x3c1fc4027814a 0x141fd4035800a 0x9e0988026806f 0x36a01cc13b0491) (w 0x8d413d403b802a 0xab4025403d86a2 0x128422c403f81c2 0xfe08a803e8097))))) (q (q (q (q (w 0xca2003c00b000d 0x10fa005c0310536 0x2027c2c501fa 0x3f416240018426) (w 0x14e078800680a3 0x192003c0070019 0x360c981c1040a 0x1561c1823307f5)) (q (w 0x14608f80510305 0x3200bc12f002d 0x1ec003400d855e 0xdb405c8382800f) (w 0xff412a839680af 0x8e07e802280b3 0x17e0b4811102fd 0xcea030c1130309))) (q (q (w 0x92c123820f049a 0x610d800080c7 0x19622480710159 0x342033c0190509) (w 0x2ea00ac107002a 0x41a034c13d0276 0x102a01dc1050076 0x72035c005001e)) (q (w 0x3c1fb40098012 0x54082401d800a 0xde0078036802b 0x1b6002800f07b5) (w 0x60c0c080dd00a5 0x1c601c809280a7 0x612039c4a708a1 0xb41044075822e)))) (q (q (q (w 0x2b402e801b05a2 0x6e1a7804d08a2 0xb6119806f0459 0xeaa02ec0670755) (w 0x1144056802f0032 0x9a00cc04d000a 0x1144049824902ca 0xc423081c3037e)) (q (w 0x9408880190216 0x7408b804d0806 0x1ca00cc00502ea 0x6600c8027809a) (w 0x1144120802f00e1 0x740128019004e 0x14201804d02ea 0x424002805c8033))) (q (q (w 0x13400c81070062 0xd400d800f004e 0x6400783be8033 0x66036800502fa) (w 0x3200dc0c908c5 0x624000400d8486 0x56423480068003 0x960738014800f)) (q (w 0x9e007800506d9 0x1b2011c023053d 0xeaa00ec01d02ea 0xbe055830b0092) (w 0x3c018c3c300d9 0xcf401c8002806b 0x2ac20180650026 0xd4002800f015a))))))))) (q (q (q (q (q (w 0x712001c01d0472 0x77c11c81010506 0x940344013808a 0xc00981850022) (w 0x64002800f0806 0xea001c035003a 0x3cc00a401381e6 0x4ec04181110306)) (q (w 0xee00e8035027a 0xb6c064805f08b9 0x11601d801d006a 0xca024c0610105) (w 0x604013810d029a 0x101c00c8075030a 0x7401a803b0006 0x12401c8059000a))) (q (q (w 0x740028239008a 0x11c2013c03b006a 0x9c2048119009e 0xc01a800505b6) (w 0x2ba013c03b003a 0x4c077802b0012 0x4642388291002a 0x534019836c8013)) (q (w 0x6140c0810d022e 0x114024803900b2 0xec01380090812 0xd400e80190472) (w 0xe0028003080e 0x602004c01f0041 0x29c0294015825a 0x97c025849a803f)))) (q (q (q (w 0x39400d4021807a 0x44c02380068037 0x6c0ac81830232 0x11a400f8144800f) (w 0x14c247401b82b2 0x6c00a815908d2 0xc206401582b2 0x1012001c0050782)) (q (w 0xffa003c005000e 0x23c1d5401b80ae 0x3c04140278116 0xae06580c7019a) (w 0xac00f40218042 0x4e0098050803f 0x20a012c0c50049 0x11e42328185007e))) (q (q (w 0x6c031402b8232 0xb1404280430016 0x384226816f0212 0x640ef80c501b2) (w 0x141ff80550006 0x2c00980828017 0x11940c2803700de 0xe0c1ed81190306)) (q (w 0x1401580030042 0x20a005c035001e 0x6140b380138226 0xaf200dc05b0302) (w 0x6c415281e10632 0x8600c82a3053e 0x7ec0108167003d 0x67c086811706da))))) (q (q (q (q (w 0xa0c00c8037000e 0xc400580050812 0x1e0b38183002a 0xc401280110105) (w 0xad4009401f802a 0xc40038283003e 0x4440094007802a 0xe9c04140138062)) (q (w 0x5400980310022 0x4400380168023 0x54018801b0016 0x12c40dc8000800f) (w 0x8ac11682cb033a 0xffc004827b0462 0x95c17d8323068a 0xd541a5824d04b6))) (q (q (w 0xa9c24c802905ba 0x1c20684010752 0x7ec1ed803700de 0x2c00284090032) (w 0x1041ff40018162 0xc74193802d045a 0x2ac0d8824103c2 0x67c15d8101053a)) (q (w 0xa0c202800d0046 0x7ec1cb8001080e 0x45c009836d0492 0x6140a6810d0222) (w 0x102401880190302 0x1bc00380030016 0x141ed80370706 0x9c24581028003)))) (q (w 0x3cc043802f0772 0x4f400980830306 0xc400c81df0276 0x40038003000a) (w 0x4c01280828007 0x4001813b027a 0x74035800f0062 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871700 : (runProg 5 (evenMask 217) (s1871700,get4 s1871700 0) p1871700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h31 h55 h59 h61 h76 h79 h80 h91 h95 h97 h111 h123 h124 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s1871700 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2042,Z4057,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z646 79),Z2499,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1158,Z3439,Z1158,Z1158⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z3923 u76 76) u91 91),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z158,(R u34 Z2137 34),Z4078,Z158⟩,⟨(R Z719 u80 80),(R (R Z2750 u119 119) u125 125),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1225,Z3688,Z1225,Z1225⟩,⟨Z1764,Z3981,Z1764,Z1764⟩⟩,⟨⟨(R u79 Z331 79),Z2311,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2897,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1481,Z3763,Z1481,Z1481⟩,⟨Z1886,Z4019,Z1886,Z1886⟩⟩,⟨⟨(R u65 Z447 65),Z2358,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1011 82),(R (R Z3201 u61 61) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1535,Z3875,Z1535,Z1535⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4038 u91 91),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2054,Z4061,(R u65 Z28 65)⟩,⟨(R u79 Z656 79),(R u98 (R u82 Z2587 82) 98),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3489,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3930 u76 76),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2191 u47 47) u59 59),Z4109,(R u65 Z231 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2767,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1285 u91 91) u121 121),Z3721,(R (R Z1285 u91 91) u121 121),(R (R Z1285 u91 91) u121 121)⟩,⟨Z1824,Z3985,Z1824,Z1824⟩⟩,⟨⟨(R u79 Z343 79),(R Z2327 u125 125),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z910 82),(R (R Z2910 u119 119) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3806,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z1903 u97 97),Z4024,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨Z472,Z2369,Z472,Z472⟩,⟨Z1058,(R (R Z3227 u125 125) u128 128),Z1058,Z1058⟩,⟨Z1540,Z3900,Z1540,Z1540⟩,⟨Z1988,(R Z4042 u91 91),Z1988,Z1988⟩⟩⟩,⟨⟨⟨Z88,Z2065,(R Z4068 u107 107),Z88⟩,⟨(R u79 Z660 79),(R u124 Z2691 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1210,Z3632,Z1210,Z1210⟩,⟨(R u98 Z1737 98),(R Z3939 u76 76),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2223,Z4126,(R u65 Z239 65)⟩,⟨Z788,Z2783,Z788,Z788⟩,⟨(R u82 Z1328 82),Z3738,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1852,Z3998,Z1852,Z1852⟩⟩,⟨⟨Z354,Z2333,Z354,Z354⟩,⟨(R (R Z967 u91 91) u115 115),Z2972,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1510,Z3830,Z1510,Z1510⟩,⟨(R u98 Z1936 98),(R Z4028 u115 115),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R (R (R Z562 u76 76) u91 91) u107 107),(R (R Z2456 u47 47) u64 64),(R (R (R Z562 u76 76) u91 91) u107 107),(R (R (R Z562 u76 76) u91 91) u107 107)⟩,⟨(R u82 Z1103 82),Z3328,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1552,Z3906,Z1552,Z1552⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z4046 u91 91),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2077,(R Z4073 u115 115),(R u65 Z128 65)⟩,⟨Z693,(R (R Z2726 u55 55) u61 61),Z693,Z693⟩,⟨Z1217,Z3680,Z1217,Z1217⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3946,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R Z296 u66 66),Z2276,Z4144,(R Z296 u66 66)⟩,⟨Z795,Z2804,Z795,Z795⟩,⟨(R Z1416 u60 60),Z3759,(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨Z1868,Z4010,Z1868,Z1868⟩⟩,⟨⟨Z406,Z2348,Z406,Z406⟩,⟨(R u82 Z998 82),(R (R u124 Z3123 124) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1530,Z3866,Z1530,Z1530⟩,⟨(R u98 Z1944 98),Z4033,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩,⟨⟨Z618,(R Z2461 u64 64),Z618,Z618⟩,⟨(R u82 Z1115 82),Z3397,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3914,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2020,Z4053,Z2020,Z2020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2045,Z4058,(R u65 Z24 65)⟩,⟨(R u79 Z647 79),(R (R (R Z2538 u97 97) u115 115) u121 121),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1176 u95 95),Z3452,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3924 u76 76),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z159,(R u98 Z2145 98),(R Z4103 u107 107),Z159⟩,⟨(R Z720 u80 80),(R (R Z2752 u119 119) u125 125),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1226,Z3716,Z1226,Z1226⟩,⟨(R (R (R Z1796 u97 97) u107 107) u115 115),Z3982,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R (R Z1796 u97 97) u107 107) u115 115)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2323 u111 111) u125 125),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2901,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1494 u95 95),Z3764,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z1892,Z4020,Z1892,Z1892⟩⟩,⟨⟨(R u65 Z449 65),Z2359,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1023,(R (R Z3224 u125 125) u128 128),Z1023,Z1023⟩,⟨Z1536,Z3881,Z1536,Z1536⟩,⟨(R (R Z1982 u47 47) u55 55),(R (R Z4039 u91 91) u107 107),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2060,(R Z4062 u121 121),(R u65 Z29 65)⟩,⟨(R u79 Z657 79),Z2647,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3496,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3933 u76 76),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2193 u47 47) u59 59),Z4110,(R u65 Z232 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2768,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1288,Z3733,Z1288,Z1288⟩,⟨(R u98 Z1827 98),Z3986,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2328 u111 111) u125 125),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z912 82),Z2920,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3826,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z1904 u97 97),Z4025,(R Z1904 u97 97),(R Z1904 u97 97)⟩⟩,⟨⟨Z491,Z2370,Z491,Z491⟩,⟨Z1064,(R Z3229 u128 128),Z1064,Z1064⟩,⟨Z1541,(R Z3901 u91 91),Z1541,Z1541⟩,⟨(R (R Z2005 u111 111) u119 119),(R Z4043 u91 91),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2067,Z4069,(R u65 Z125 65)⟩,⟨Z669,Z2700,Z669,Z669⟩,⟨Z1213,Z3641,Z1213,Z1213⟩,⟨(R u98 Z1739 98),Z3943,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z249,Z2230,Z4132,Z249⟩,⟨Z789,Z2787,Z789,Z789⟩,⟨(R u82 Z1329 82),Z3739,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1854,Z4004,Z1854,Z1854⟩⟩,⟨⟨Z377,Z2336,Z377,Z377⟩,⟨Z970,(R u124 (R u123 Z3100 123) 124),Z970,Z970⟩,⟨Z1527,Z3831,Z1527,Z1527⟩,⟨(R u98 Z1937 98),Z4029,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z587,(R (R Z2458 u47 47) u64 64),Z587,Z587⟩,⟨(R u82 Z1107 82),Z3335,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z3907 u107 107),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R Z2010 u111 111) u119 119),(R (R Z4047 u91 91) u121 121),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2080,Z4074,(R u65 Z129 65)⟩,⟨Z694,Z2736,Z694,Z694⟩,⟨Z1218,Z3682,Z1218,Z1218⟩,⟨Z1746,Z3951,Z1746,Z1746⟩⟩,⟨⟨Z300,(R (R Z2297 u47 47) u61 61),Z4152,Z300⟩,⟨(R u82 (R u65 Z859 65) 82),Z2805,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u124 Z1433 124),Z3760,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z1877,Z4016,Z1877,Z1877⟩⟩,⟨⟨(R u65 Z434 65),Z2349,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1000 82),Z3177,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1532,Z3868,Z1532,Z1532⟩,⟨(R u98 Z1948 98),(R Z4034 u91 91),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z625,(R (R (R Z2484 u80 80) u111 111) u128 128),Z625,Z625⟩,⟨(R u82 Z1119 82),Z3399,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z3918 u76 76),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2021,(R Z4054 u107 107),Z2021,Z2021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2046,(R Z4059 u115 115),(R u65 Z25 65)⟩,⟨(R u79 Z648 79),(R u98 (R u82 Z2577 82) 98),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3458,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3925 u76 76),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z2154 98),Z4104,(R u1 Z207 1)⟩,⟨(R Z723 u80 80),Z2753,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1231,Z3718,Z1231,Z1231⟩,⟨(R u34 Z1802 34),(R Z3983 u91 91),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2325 u111 111) u125 125),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 Z906 82),(R (R Z2907 u119 119) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3801,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z1900 u97 97),Z4022,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u65 Z450 65),Z2367,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1051,(R (R Z3225 u125 125) u128 128),Z1051,Z1051⟩,⟨Z1538,(R Z3895 u76 76),Z1538,Z1538⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4040 u91 91),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2063,Z4064,(R u65 Z31 65)⟩,⟨(R u79 Z658 79),Z2653,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1182,Z3582,Z1182,Z1182⟩,⟨(R u98 Z1735 98),(R Z3935 u76 76),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2195 u47 47) u59 59),Z4113,(R u65 Z237 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2781,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1316 82),Z3735,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1836 98),Z3988,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 Z346 79),Z2329,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z914 82),Z2965,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1500,Z3827,Z1500,Z1500⟩,⟨Z1905,Z4026,Z1905,Z1905⟩⟩,⟨⟨Z512,Z2380,Z512,Z512⟩,⟨Z1072,Z3317,Z1072,Z1072⟩,⟨Z1542,Z3902,Z1542,Z1542⟩,⟨(R Z2006 u111 111),(R (R Z4044 u91 91) u115 115),(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2070,Z4070,(R u65 Z126 65)⟩,⟨Z671,(R (R Z2721 u55 55) u61 61),Z671,Z671⟩,⟨Z1215,Z3658,Z1215,Z1215⟩,⟨(R u98 Z1740 98),(R Z3944 u91 91),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z261,(R u124 Z2261 124),Z4134,Z261⟩,⟨Z790,Z2788,Z790,Z790⟩,⟨(R u82 Z1332 82),Z3741,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1866,Z4007,Z1866,Z1866⟩⟩,⟨⟨Z378,Z2339,Z378,Z378⟩,⟨(R u18 Z985 18),(R u124 (R u123 Z3101 123) 124),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1528,Z3832,Z1528,Z1528⟩,⟨(R u98 Z1942 98),Z4030,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z588,(R (R Z2459 u47 47) u64 64),Z588,Z588⟩,⟨(R u82 Z1109 82),Z3392,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3911,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2011,(R Z4049 u91 91),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2083,Z4075,(R u65 Z130 65)⟩,⟨Z695,(R (R Z2747 u119 119) u125 125),Z695,Z695⟩,⟨Z1222,Z3683,Z1222,Z1222⟩,⟨Z1751,Z3954,Z1751,Z1751⟩⟩,⟨⟨Z304,(R (R Z2299 u47 47) u61 61),Z4161,Z304⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2883 u55 55) u64 64),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u124 Z1438 124),Z3761,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z1880,(R Z4017 u91 91),Z1880,Z1880⟩⟩,⟨⟨(R u65 Z443 65),Z2356,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1007 82),(R (R Z3199 u61 61) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1533,Z3873,Z1533,Z1533⟩,⟨(R u98 Z1949 98),(R Z4035 u91 91),(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨Z628,(R (R (R Z2485 u80 80) u111 111) u128 128),Z628,Z628⟩,⟨(R u82 Z1120 82),Z3433,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z3921 u76 76),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2031,Z4055,Z2031,Z2031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2051,Z4060,(R u65 Z26 65)⟩,⟨Z651,(R u98 (R u82 Z2586 82) 98),Z651,Z651⟩,⟨(R (R Z1179 u95 95) u119 119),Z3488,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3928 u76 76),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z2160 98),Z4107,(R u65 Z225 65)⟩,⟨(R u79 Z761 79),Z2755,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1267,Z3719,Z1267,Z1267⟩,⟨(R u34 Z1803 34),(R Z3984 u91 91),(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2326 u111 111) u125 125),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 Z909 82),(R (R Z2909 u119 119) u128 128),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3803,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z1901 u97 97),(R Z4023 u107 107),(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨Z460,Z2368,Z460,Z460⟩,⟨Z1053,(R (R Z3226 u125 125) u128 128),Z1053,Z1053⟩,⟨Z1539,Z3899,Z1539,Z1539⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4041 u91 91),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2064,Z4067,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z659 79),Z2654,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1202,Z3620,Z1202,Z1202⟩,⟨(R u98 Z1736 98),(R Z3936 u76 76),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2196 u47 47) u59 59),(R Z4119 u107 107),(R u65 Z238 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2782,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1325 82),Z3737,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1837 98),Z3994,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z349,Z2332,Z349,Z349⟩,⟨(R u82 (R Z916 u66 66) 82),Z2971,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1508,Z3829,Z1508,Z1508⟩,⟨(R u98 Z1932 98),Z4027,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z522,Z2435,Z522,Z522⟩,⟨Z1074,Z3318,Z1074,Z1074⟩,⟨Z1551,Z3903,Z1551,Z1551⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4045 u91 91),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2076,Z4072,(R u65 Z127 65)⟩,⟨Z692,(R (R Z2724 u55 55) u61 61),Z692,Z692⟩,⟨Z1216,Z3661,Z1216,Z1216⟩,⟨(R u98 Z1742 98),Z3945,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z262,(R u124 Z2266 124),Z4143,Z262⟩,⟨Z792,Z2802,Z792,Z792⟩,⟨Z1394,Z3758,Z1394,Z1394⟩,⟨Z1867,Z4008,Z1867,Z1867⟩⟩,⟨⟨Z379,Z2345,Z379,Z379⟩,⟨(R u82 Z997 82),(R u124 (R u123 Z3107 123) 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1529,Z3861,Z1529,Z1529⟩,⟨(R u98 Z1943 98),(R Z4031 u121 121),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z590,(R (R Z2460 u47 47) u64 64),Z590,Z590⟩,⟨(R u82 Z1113 82),Z3395,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3913,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2019,Z4050,Z2019,Z2019⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z2114 u97 97) u107 107) u121 121),(R Z4076 u121 121),Z146⟩,⟨(R Z718 u80 80),(R (R Z2748 u119 119) u125 125),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1223,Z3684,Z1223,Z1223⟩,⟨Z1763,Z3960,Z1763,Z1763⟩⟩,⟨⟨Z307,(R (R Z2300 u47 47) u61 61),Z307,Z307⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2884 u55 55) u64 64),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1447,Z3762,Z1447,Z1447⟩,⟨Z1881,Z4018,Z1881,Z1881⟩⟩,⟨⟨(R u65 Z446 65),Z2357,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1009 82),(R (R Z3200 u61 61) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1534,Z3874,Z1534,Z1534⟩,⟨Z1958,(R Z4036 u91 91),Z1958,Z1958⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1129,Z3436,Z1129,Z1129⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3922 u76 76),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2039,Z4056,Z2039,Z2039⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871700 ok1871700)
