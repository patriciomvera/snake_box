import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2526951 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772813337) (lf 9298226494919463764140) (lf 16912769148)) (node (lf 10035389090457605750796) (lf 56630687948871) (lf 3227907) (lf 14630469718)) (node (lf 1876137) (lf 62127843434513) (lf 3473751) (lf 1876137)) (node (lf 8707709976289488486540) (lf 16980353237) (lf 524304) (lf 8707709976289488486540))) (node (node (lf 11208302727) (lf 103366643826842) (lf 132506990739632) (lf 548918)) (node (lf 12080816274) (lf 8560262142083443769480) (lf 3227941) (lf 1876070)) (node (lf 3825541159) (lf 63228026183699) (lf 3506535) (lf 3825541159)) (node (lf 96218677297294) (lf 860261) (lf 548888) (lf 96218677297294))) (node (node (lf 5033287691) (lf 139100906021045) (lf 16443416757) (lf 12483084346)) (node (lf 10404224881745549475850) (lf 981897982156300426) (lf 3408183) (lf 138554572243056)) (node (lf 32438747504683) (lf 12617996333166656798742) (lf 3482023) (lf 32438747504683)) (node (lf 131953275027628) (lf 13282160193960214593576) (lf 13825064988) (lf 131953275027628))) (node (node (lf 13691363466) (lf 11806492703664571351088) (lf 139104664395965) (lf 13825065027)) (node (lf 1237135) (lf 43435743043599) (lf 3473729) (lf 1237135)) (node (lf 8633859947400709554314) (lf 120410684874907) (lf 3391869) (lf 8633859947400709554314)) (node (lf 12416622771) (lf 1941613) (lf 1335360) (lf 12416622771)))) (node (node (node (lf 1204363) (lf 35737953542169) (lf 62129722695729) (lf 11677491246)) (node (lf 10134659219) (lf 113812943986823) (lf 3416479) (lf 15704342614)) (node (lf 1026919682631073954) (lf 132505178595529) (lf 3391835) (lf 1026919682631073954)) (node (lf 26941189316623) (lf 6376087631) (lf 835600) (lf 26941189316623))) (node (node (lf 13355835527) (lf 35738222026805) (lf 64329148424243) (lf 827446)) (node (lf 47832446984211) (lf 58829979639883) (lf 3162407) (lf 16108003440)) (node (lf 7046897705) (lf 1744981) (lf 3391851) (lf 7046897705)) (node (lf 35737416622097) (lf 1908965) (lf 827416) (lf 35737416622097))) (node (node (lf 10403029131) (lf 4362592315) (lf 1908953) (lf 138550948364346)) (node (lf 14698111115) (lf 6241755211) (lf 3522871) (lf 14698111115)) (node (lf 58827026554891) (lf 48934106505241) (lf 3424627) (lf 58827026554891)) (node (lf 63225610018867) (lf 1080992018976014504) (lf 1875996) (lf 63225610018867))) (node (node (lf 43433863553039) (lf 811075) (lf 139104597278908) (lf 16107044931)) (node (lf 352291) (lf 12322848423038629232654) (lf 3178821) (lf 352291)) (node (lf 3288703019) (lf 120960977551514) (lf 3383707) (lf 3288703019)) (node (lf 16443187381) (lf 68727060930637) (lf 1335382) (lf 16443187381)))) (node (node (node (lf 1105927) (lf 33539064487979) (lf 13577312604388730732592) (lf 15369355310)) (node (lf 14161207443) (lf 7047028807) (lf 3547567) (lf 14630559834)) (node (lf 56628540137479) (lf 1080978823360118984) (lf 3539291) (lf 56628540137479)) (node (lf 11142112670088899641358) (lf 1810641) (lf 16912449552) (lf 11142112670088899641358))) (node (node (lf 7305658333200028598407) (lf 33539064438813) (lf 1666395641519685682) (lf 16107044918)) (node (lf 48929945346057) (lf 120410416455883) (lf 3309867) (lf 15704342630)) (node (lf 15637749927) (lf 14832804051) (lf 3539307) (lf 15637749927)) (node (lf 62126769446957) (lf 57731273252903) (lf 16107044888) (lf 62126769446957))) (node (node (lf 11476787339) (lf 4228309039) (lf 2072701) (lf 14630469696)) (node (lf 981886983751221386) (lf 14027432139) (lf 3473723) (lf 981886983751221386)) (node (lf 90068884532266470469812234) (lf 51133398278171) (lf 3178869) (lf 90068884532266470469812234)) (node (lf 63225610002451) (lf 1630362445917470762) (lf 933916) (lf 63225610002451))) (node (node (lf 11745222791) (lf 1876169) (lf 1056831) (lf 119860592590926)) (node (lf 1400995) (lf 114363102478534) (lf 3408207) (lf 1400995)) (node (lf 7315267629) (lf 51133398294557) (lf 3506559) (lf 7315267629)) (node (lf 31339772698647) (lf 132507057873101) (lf 1335398) (lf 31339772698647)))) (node (node (node (lf 2617434119) (lf 11584834534455803985946) (lf 132507057856689) (lf 11677876270)) (node (lf 1220629) (lf 14564335817) (lf 3244315) (lf 131956025983066)) (node (lf 92370185240710) (lf 63227623530515) (lf 3359079) (lf 92370185240710)) (node (lf 792729753094504590) (lf 106993846205060452603936802) (lf 11677319192) (lf 792729753094504590))) (node (node (lf 11275411590) (lf 35738221912093) (lf 68727329415221) (lf 113262180548666)) (node (lf 1269787) (lf 129207314800843) (lf 3457327) (lf 131957099724906)) (node (lf 12416524425) (lf 16443482325) (lf 3285391) (lf 12416524425)) (node (lf 62126769446929) (lf 1612345298024710182) (lf 11677319196) (lf 62126769446929))) (node (node (lf 13624500363) (lf 96718788228421268288241712) (lf 14020102025498287898684) (lf 15704342592)) (node (lf 10478164998020038606860) (lf 15906513101) (lf 3162431) (lf 10478164998020038606860)) (node (lf 129205167055019) (lf 12765570287955624935450) (lf 3252619) (lf 129205167055019)) (node (lf 1482805) (lf 129758144512202) (lf 442403) (lf 1482805))) (node (node (lf 927837190347636870) (lf 125358554317000) (lf 8658067521) (lf 128656685744206)) (node (lf 1384611) (lf 113813011087502) (lf 3539279) (lf 1384611)) (node (lf 12685025453) (lf 14832853197) (lf 1335312) (lf 12685025453)) (node (lf 11437260579666835849238) (lf 139104396091597) (lf 16107462768) (lf 11437260579666835849238))))) (node (node (node (node (lf 1138823) (lf 35737953558569) (lf 9298240007367613317292) (lf 11677384750)) (node (lf 1204243) (lf 47834057990151) (lf 3293443) (lf 827478)) (node (lf 1482925) (lf 14027448525) (lf 3490135) (lf 1482925)) (node (lf 1433647) (lf 16980353229) (lf 13825064976) (lf 1433647))) (node (node (lf 13355786375) (lf 103366643761306) (lf 132506990543024) (lf 13825065014)) (node (lf 1237015) (lf 1663051) (lf 3260709) (lf 15704342629)) (node (lf 7046766631) (lf 120410819158163) (lf 3309929) (lf 7046766631)) (node (lf 1450033) (lf 893029) (lf 13825064984) (lf 1450033))) (node (node (lf 2885902347) (lf 139100906021037) (lf 1135041811574325428) (lf 128655343566906)) (node (lf 12550627475) (lf 1053955576194228362) (lf 3424567) (lf 16912449650)) (node (lf 58827026571307) (lf 12617996332616565440534) (lf 3539313) (lf 58827026571307)) (node (lf 131953275027624) (lf 16175145161) (lf 704540) (lf 131953275027624))) (node (node (lf 1171471) (lf 581699) (lf 139104127525053) (lf 704579)) (node (lf 10403111055) (lf 12322848423588720623686) (lf 3506497) (lf 10403111055)) (node (lf 8633913990596238000266) (lf 120960977617098) (lf 3416479) (lf 8633913990596238000266)) (node (lf 12685058227) (lf 68727060930667) (lf 13825064995) (lf 12685058227)))) (node (node (node (lf 1335435) (lf 35737953443865) (lf 70926084186193) (lf 113261375242286)) (node (lf 12013707411) (lf 13423403142) (lf 3449251) (lf 16107044950)) (node (lf 1368103) (lf 16174948559) (lf 3440987) (lf 1368103)) (node (lf 25841409253391) (lf 6376054863) (lf 15704342544) (lf 25841409253391))) (node (node (lf 11208417415) (lf 35738222026797) (lf 63228563054643) (lf 1876022)) (node (lf 47832446984199) (lf 50033081278475) (lf 3522857) (lf 933989)) (node (lf 89464347826477860678582280) (lf 7852433491) (lf 3441003) (lf 89464347826477860678582280)) (node (lf 62126769446959) (lf 1941733) (lf 1875992) (lf 62126769446959))) (node (node (lf 11476770955) (lf 4362592311) (lf 1777849) (lf 548928)) (node (lf 14698373275) (lf 7315497035) (lf 3359035) (lf 14698373275)) (node (lf 58827831861259) (lf 1777877) (lf 3473779) (lf 58827831861259)) (node (lf 63225475784723) (lf 1925227) (lf 835612) (lf 63225475784723))) (node (node (lf 11745222795) (lf 11953940565911115726914) (lf 139104060407996) (lf 933955)) (node (lf 417827) (lf 114912858300615) (lf 3227973) (lf 417827)) (node (lf 4094009387) (lf 990912328639266970) (lf 3408255) (lf 4094009387)) (node (lf 12685058197) (lf 68727060930605) (lf 14630469667) (lf 12685058197)))) (node (node (node (lf 1543626759) (lf 32439015923739) (lf 13577380161132188794928) (lf 11677777966)) (node (lf 12013756563) (lf 14027399367) (lf 3383707) (lf 15369715802)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 3318163) (lf 88859811084653856798556166)) (node (lf 11142112669538808283150) (lf 1777873) (lf 229400) (lf 11142112669538808283150))) (node (node (lf 13745036271623) (lf 68723570860061) (lf 1666395090623021106) (lf 933942)) (node (lf 48932092846103) (lf 129206509478091) (lf 3359023) (lf 16107044966)) (node (lf 12416589993) (lf 16443416787) (lf 3178861) (lf 12416589993)) (node (lf 35737416572945) (lf 1612345848116297798) (lf 933912) (lf 35737416572945))) (node (node (lf 13624270987) (lf 11732417495893935570990) (lf 68727329366077) (lf 827456)) (node (lf 51129237069837) (lf 14832738507) (lf 3506491) (lf 51129237069837)) (node (lf 102816082665643) (lf 50033349713947) (lf 3277173) (lf 102816082665643)) (node (lf 92487031319405306755432466) (lf 1630362445917274154) (lf 16912449564) (lf 92487031319405306755432466))) (node (node (lf 13892706439) (lf 1745101) (lf 778303) (lf 13825253454)) (node (lf 1466531) (lf 936862535504150670) (lf 3440975) (lf 1466531)) (node (lf 11879686315) (lf 51133398229021) (lf 3539327) (lf 11879686315)) (node (lf 34638307680295) (lf 132507057873069) (lf 15704342563) (lf 34638307680295)))) (node (node (node (lf 4764917767) (lf 11584834533905444192282) (lf 132507057660081) (lf 138550143057966)) (node (lf 15944596496403) (lf 15638077641) (lf 3375389) (lf 14630666330)) (node (lf 95668720124038) (lf 63228026216531) (lf 3408231) (lf 95668720124038)) (node (lf 96768768688294) (lf 128658163130530) (lf 442392) (lf 96768768688294))) (node (node (lf 13423149193) (lf 68723839311917) (lf 13724936101521842143284) (lf 12482953274)) (node (lf 50029725442067) (lf 120410416439435) (lf 3522863) (lf 15704408170)) (node (lf 15637881001) (lf 9003002018649834406036) (lf 3375473) (lf 15637881001)) (node (lf 132503030849709) (lf 1908841) (lf 442396) (lf 132503030849709))) (node (node (lf 15944059559947) (lf 11806492703664705601592) (lf 14020088509751603462204) (lf 16107044928)) (node (lf 10478164998020038557708) (lf 15906611405) (lf 3350935) (lf 10478164998020038557708)) (node (lf 129204361715851) (lf 12765570287405265141786) (lf 3449251) (lf 129204361715851)) (node (lf 7852171315) (lf 129758144512170) (lf 1335350) (lf 7852171315))) (node (node (lf 26939175854093) (lf 1630279) (lf 8657969217) (lf 131955220676686)) (node (lf 1482915) (lf 1712209) (lf 3359063) (lf 1482915)) (node (lf 11879686285) (lf 16980353243) (lf 11677319184) (lf 11879686285)) (node (lf 11437260579116744491030) (lf 139104396091565) (lf 933923) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204359) (lf 35737953558553) (lf 1974385) (lf 102266258800686)) (node (lf 5570224147) (lf 56630151012359) (lf 3326211) (lf 1876054)) (node (lf 1876141) (lf 132505178595533) (lf 3539287) (lf 1876141)) (node (lf 26941189349415) (lf 1135028616763703500) (lf 704528) (lf 26941189349415))) (node (node (lf 10134610055) (lf 102816283967642) (lf 132506722107568) (lf 704566)) (node (lf 47830433718291) (lf 50033081294923) (lf 3309861) (lf 15705350250)) (node (lf 3825606697) (lf 14228807826) (lf 3342697) (lf 3825606697)) (node (lf 35737416622125) (lf 958565) (lf 704536) (lf 35737416622125))) (node (node (lf 5033517067) (lf 103916332548268) (lf 2007273) (lf 131953878499386)) (node (lf 14698111123) (lf 1053962173263995018) (lf 3473719) (lf 14698111123)) (node (lf 58827831877675) (lf 1777753) (lf 3359091) (lf 58827831877675)) (node (lf 131953275011240) (lf 16175145129) (lf 14630469660) (lf 131953275011240))) (node (node (lf 43431850270731) (lf 614467) (lf 139104597410012) (lf 835651)) (node (lf 10335993998) (lf 12322848423588720623630) (lf 3522881) (lf 10335993998)) (node (lf 8633913991695749628042) (lf 990912328639266970) (lf 3539325) (lf 8633913991695749628042)) (node (lf 16443154611) (lf 68726792478797) (lf 13825761358) (lf 16443154611)))) (node (node (node (lf 1335443) (lf 12416614568) (lf 13577380161132188991568) (lf 11677646894)) (node (lf 10403111059) (lf 13826056326) (lf 3482023) (lf 933974)) (node (lf 56628540153895) (lf 16174948557) (lf 3473755) (lf 56628540153895)) (node (lf 11142112670088899674150) (lf 14832836817) (lf 16107044880) (lf 11142112670088899674150))) (node (node (lf 13355901063) (lf 35738222026781) (lf 1666395641519816786) (lf 835638)) (node (lf 10134634630) (lf 58829174300683) (lf 3162411) (lf 1876082)) (node (lf 11879653543) (lf 7852499029) (lf 3457387) (lf 11879653543)) (node (lf 62125695688721) (lf 2007269) (lf 835608) (lf 62125695688721))) (node (node (lf 13624254603) (lf 4362592303) (lf 16443580633) (lf 13825065024)) (node (lf 120409073868947) (lf 6241787981) (lf 3391803) (lf 120409073868947)) (node (lf 90067113590792198824411146) (lf 1777865) (lf 3506547) (lf 90067113590792198824411146)) (node (lf 32439284424723) (lf 59930564976683) (lf 15704342556) (lf 32439284424723))) (node (node (lf 13892706443) (lf 1679561) (lf 1139544861982818492) (lf 16912449603)) (node (lf 811043) (lf 114912858300559) (lf 3293509) (lf 811043)) (node (lf 7315234859) (lf 120410617757850) (lf 3441023) (lf 7315234859)) (node (lf 16443220149) (lf 110016824881924623227781164) (lf 14631067738) (lf 16443220149)))) (node (node (node (lf 2617368583) (lf 11584834534455804051498) (lf 13577380161131920359472) (lf 128654538260526)) (node (lf 14161240211) (lf 14564270279) (lf 3522833) (lf 14630568026)) (node (lf 96218610196615) (lf 50033618231379) (lf 3514795) (lf 96218610196615)) (node (lf 97318524510375) (lf 14765719760) (lf 286744) (lf 97318524510375))) (node (node (lf 22541666230281) (lf 35738221977629) (lf 2007157) (lf 16912449590)) (node (lf 10330573028832560988180) (lf 129207314784459) (lf 3408175) (lf 933990)) (node (lf 11879653513) (lf 14832836821) (lf 3244397) (lf 11879653513)) (node (lf 62126769446953) (lf 1612345848116297766) (lf 16912449560) (lf 62126769446953))) (node (node (lf 11476885643) (lf 35738222010417) (lf 14020102025498824900668) (lf 1876032)) (node (lf 10478164980977407000588) (lf 15906480331) (lf 3522875) (lf 10478164980977407000588)) (node (lf 129204361732267) (lf 12765570287955625001034) (lf 3309941) (lf 129204361732267)) (node (lf 102816485367955) (lf 1630361895557480490) (lf 11677319203) (lf 102816485367955))) (node (node (lf 113811198697607) (lf 1876173) (lf 210015311609918) (lf 15369617486)) (node (lf 1859747) (lf 114363102478478) (lf 3457359) (lf 1859747)) (node (lf 12684992683) (lf 68725718605853) (lf 196624) (lf 12684992683)) (node (lf 11437260579666835947558) (lf 139104127639757) (lf 15704809578) (lf 11437260579666835947558)))) (node (node (node (lf 4765048839) (lf 103916399583387) (lf 132506789224625) (lf 12482723894)) (node (lf 29139004497941) (lf 14027399305) (lf 3522845) (lf 138553095848026)) (node (lf 1384489) (lf 50033618214931) (lf 3424615) (lf 1384489)) (node (lf 96768768688270) (lf 15302680738) (lf 12482723864) (lf 96768768688270))) (node (node (lf 1812062219) (lf 68723839311901) (lf 16980549845) (lf 119859250413626)) (node (lf 50029725442059) (lf 129206509461643) (lf 3309875) (lf 138554169589866)) (node (lf 8560118009301034123400) (lf 12617996333166656897094) (lf 3408241) (lf 8560118009301034123400)) (node (lf 132503030849705) (lf 62129454243913) (lf 12482723868) (lf 132503030849705))) (node (node (lf 24740957921293) (lf 11806492703664705601584) (lf 139104664527069) (lf 933952)) (node (lf 1269911) (lf 8707854109071898132620) (lf 3375425) (lf 1269911)) (node (lf 129205167022219) (lf 121510733439179) (lf 3187075) (lf 129205167022219)) (node (lf 4094107701) (lf 129758144315562) (lf 12482723875) (lf 4094107701))) (node (node (lf 44531361898509) (lf 47834058006599) (lf 3162371) (lf 13825359950)) (node (lf 1417385) (lf 44535523155985) (lf 3408215) (lf 1417385)) (node (lf 15906250925) (lf 139103053766869) (lf 442384) (lf 15906250925)) (node (lf 1515577) (lf 139104127393965) (lf 1335410) (lf 1515577))))) (node (node (node (node (lf 1335431) (lf 31339772715033) (lf 70926084186217) (lf 11677466670)) (node (lf 3422773267) (lf 56630687883271) (lf 3350935) (lf 835670)) (node (lf 1876149) (lf 14027448521) (lf 3359067) (lf 1876149)) (node (lf 26941189349391) (lf 6376087639) (lf 14630469648) (lf 26941189349391))) (node (node (lf 11208351879) (lf 1548349) (lf 1085497268139327664) (lf 14630469686)) (node (lf 47832447000599) (lf 58829174317131) (lf 3326245) (lf 16107044965)) (node (lf 7046832169) (lf 14631461010) (lf 3359083) (lf 7046832169)) (node (lf 35737416622121) (lf 1876195) (lf 14630469656) (lf 35737416622121))) (node (node (lf 9597722763) (lf 138551150149804) (lf 2007257) (lf 12483182650)) (node (lf 12550627467) (lf 1679437) (lf 3506487) (lf 12550627467)) (node (lf 58827831894059) (lf 48934106603545) (lf 3391859) (lf 58827831894059)) (node (lf 1466419) (lf 15638012073) (lf 827420) (lf 1466419))) (node (node (lf 43431850270727) (lf 680003) (lf 139104597409980) (lf 15704342595)) (node (lf 319523) (lf 12322848423588720590862) (lf 3547567) (lf 319523)) (node (lf 1417261) (lf 120960977617050) (lf 3359103) (lf 1417261)) (node (lf 12685090997) (lf 68726792478765) (lf 704547) (lf 12685090997)))) (node (node (node (lf 89070240874630) (lf 1531963) (lf 13577380161132188991536) (lf 119858445107246)) (node (lf 12013723795) (lf 1646665) (lf 3514795) (lf 16912449622)) (node (lf 56628540203047) (lf 16174948553) (lf 3490139) (lf 56628540203047)) (node (lf 11142112670088899674126) (lf 1810649) (lf 933904) (lf 11142112670088899674126))) (node (node (lf 13356032135) (lf 68723839311931) (lf 1666395641519816754) (lf 15704342582)) (node (lf 48929945346069) (lf 58829979607051) (lf 3244331) (lf 16913309820)) (node (lf 12416524455) (lf 14564368595) (lf 3506539) (lf 12416524455)) (node (lf 35737416605713) (lf 57731273482279) (lf 15704342552) (lf 35737416605713))) (node (node (lf 10403045515) (lf 4228341815) (lf 134155989614776) (lf 704576)) (node (lf 120409073868939) (lf 7315628109) (lf 3440955) (lf 120409073868939)) (node (lf 90068884478223274941366282) (lf 1794139) (lf 3539315) (lf 90068884478223274941366282)) (node (lf 63225878470707) (lf 1630362445917470794) (lf 16107044892) (lf 63225878470707))) (node (node (lf 113811198697611) (lf 1745097) (lf 1056863) (lf 13825130574)) (node (lf 1368227) (lf 113813078204559) (lf 3342661) (lf 1368227)) (node (lf 4094042157) (lf 1810525) (lf 3473791) (lf 4094042157)) (node (lf 31339772796967) (lf 139104396091627) (lf 835619) (lf 31339772796967)))) (node (node (node (lf 4764852231) (lf 11584834534455804051482) (lf 132507057856721) (lf 131953073193006)) (node (lf 14161436819) (lf 15638012103) (lf 3522841) (lf 128657491050586)) (node (lf 783718705347707014) (lf 63228026200147) (lf 3162467) (lf 783718705347707014)) (node (lf 97318524510351) (lf 63229100089443) (lf 1335320) (lf 97318524510351))) (node (node (lf 40133852274697) (lf 68723839311925) (lf 68727329415253) (lf 12482773050)) (node (lf 10330573028832560988168) (lf 120410282221707) (lf 3440943) (lf 16912449638)) (node (lf 15637815465) (lf 16443449557) (lf 3342701) (lf 15637815465)) (node (lf 62125695639569) (lf 1612345848116068390) (lf 286748) (lf 62125695639569))) (node (node (lf 13624369291) (lf 11806208975238779568176) (lf 14020102025498824769596) (lf 835648)) (node (lf 10478164998020038606868) (lf 14832771277) (lf 3277117) (lf 10478164998020038606868)) (node (lf 102816082649227) (lf 12765570287955625000986) (lf 3342709) (lf 102816082649227)) (node (lf 98968060313746) (lf 130307900137643) (lf 11678277678) (lf 98968060313746))) (node (node (lf 13892968591) (lf 1876181) (lf 8658067569) (lf 13825261646)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 3490127) (lf 10773348927599370633250)) (node (lf 15906218155) (lf 14832853205) (lf 229392) (lf 15906218155)) (node (lf 11437260579666835947542) (lf 139104127639725) (lf 16107044899) (lf 11437260579666835947542)))) (node (node (node (lf 9597689991) (lf 103366643826858) (lf 132506990739664) (lf 524342)) (node (lf 46731190542357) (lf 15638143177) (lf 3178789) (lf 835685)) (node (lf 3288670247) (lf 63227757748243) (lf 3457383) (lf 3288670247)) (node (lf 96768768655502) (lf 827491) (lf 524312) (lf 96768768655502))) (node (node (lf 2885804043) (lf 95509714816837451367415836) (lf 16980549813) (lf 12483076154)) (node (lf 50031738724379) (lf 129207314768011) (lf 3359031) (lf 16107061360)) (node (lf 1400875) (lf 12617996333166656897046) (lf 3457393) (lf 1400875)) (node (lf 97318457409704) (lf 62129454243881) (lf 524316) (lf 97318457409704))) (node (node (lf 11543879818) (lf 11806492703664705568816) (lf 139104664527037) (lf 16912449600)) (node (lf 1269903) (lf 1695823) (lf 3408193) (lf 1269903)) (node (lf 6862972516324592599178) (lf 121510733373595) (lf 3375485) (lf 6862972516324592599178)) (node (lf 7852204085) (lf 129207784521898) (lf 524323) (lf 7852204085))) (node (node (lf 10035389073414974177288) (lf 56630151028807) (lf 3187075) (lf 138552290541646)) (node (lf 1482921) (lf 44535523123217) (lf 3424599) (lf 1482921)) (node (lf 15906349229) (lf 139103053766861) (lf 12482723856) (lf 15906349229)) (node (lf 35737953558581) (lf 8855504637150434525356) (lf 16912449571) (lf 35737953558581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b160d681b90c0d 0x1b142bd81ab0b01 0x1b1e14c82788d8b 0x1b2617c829305e9) (w 0x1372365c5690a31 0x124427246cd8ad2 0x1b3e0dc825e89cb 0x180a368c5690965)) (q (w 0x11d2369c24d0496 0x132a36ac4930ace 0x123428f46d78ad2 0x12ca36cc3b90a3f) (w 0xae41b146db8d9a 0x1b7e16886c68dbb 0x15a429d46e185ee 0x682372c5670dc7))) (q (q (w 0x43c0c646e782b2 0x1bae0d5825e8dd3 0x18722b8c57108e9 0xbe2376c2490496) (w 0x51c0c746e18dc2 0x96611782588ddf 0x1bc60ba817708cd 0x197a379c6d709b9)) (q (w 0x107a37ac65106f6 0xae42e646f787de 0xf6237cc5c50b82 0x1dc33746fb87de) (w 0x180c03b86228dfb 0x176c035800e8dff 0x92412e47018c06 0x13d62a084f48e07)))) (q (q (q (w 0x130a27bc51509ed 0x158c26f448b8916 0x1c1612e84c38ac2 0x134a283c5690a0d) (w 0x158c266448f891e 0x123e247850e89a7 0x1a3a2f6c5ed001d 0x3a383c69d070e)) (q (w 0x121c27747098bc2 0x9e2385c4a704d6 0x11d2386c379060e 0xe0413c456d8ada) (w 0x1dc338470f8706 0xe2c34047118c1e 0x123425c47138712 0x1c5e27081910e2b))) (q (q (w 0x193438cc30304f1 0xe1c313471b8caa 0xe1c349471d8c4a 0x324007471f8d0a) (w 0x17a43408721818a 0x12fa391c3890716 0x1c9e26e87258ad2 0xeb4232472983f2)) (q (w 0x156c27f472b8756 0x13ee2b484fa89ff 0x15ba2edc5db001d 0x12e623a84b90a82) (w 0x124425d472d8322 0x1cbe28281910977 0x9e2398c4ff09e5 0x158c2b0437f86fe))))) (q (q (q (q (w 0x1cd603b80e48e67 0x67239bc37704f1 0x17a4084473980ee 0x13a413545e98d0a) (w 0xeac1d684668e77 0x1abc30081088e7b 0x3dc24384a68c03 0x129e0488366890f)) (q (w 0x1c2239fc0cb01c9 0x30c2f6474180da 0x3923a1c0cb018e 0x19323a2c0c700d6) (w 0x94430347418e82 0x193430f80770e8f 0x93412586fe8e93 0x5641ee46ff8e92))) (q (q (w 0x85c26984c08e93 0x1c5c12e474b83f6 0x1d3e2b185088e9b 0x1d4e1ab875189fa) (w 0xedc3aac51f0a01 0x1d6639482568eaf 0x1a523adc55b09e5 0x174a3aec6b50636)) (q (w 0x159a3afc22f045a 0x159e23a825d0d9a 0x8b42e54761847a 0x8b432347638c82) (w 0xc6c32e47658ba2 0x8f430d47678ca2 0x175c00747698b72 0x3141c386508baf)))) (q (q (q (w 0x1c8e39187410c9e 0x45a2f2c5e5001d 0x123429f411781de 0x5d40bf83dc8ed7) (w 0xeac16c84028edb 0x1dc62b485268edf 0x97a3b9c1a904bd 0x11cc23781a90e2e)) (q (w 0x1dd62ad85488e2f 0xb441624777899e 0x1b8c293477985f2 0x15162b485448dc7) (w 0x149e12d86cd0a4d 0xd9c1b682d30585 0x1b3609981be8ad3 0x1dee22b84c304b5))) (q (q (w 0x1df6313810f0d29 0x157a38bc10f0e2d 0x1e061e7877f8ee2 0xf4a3c1c5630981) (w 0x1002371c4130dc6 0x79c11047858756 0x137412d478783c2 0x8940ba81608f13)) (q (w 0x157423e478b8442 0x3dc000849f0f1b 0x1e460a181490f1f 0x108a3c9c5630a8d) (w 0x158c28d47958346 0x8142d245478a8e 0x63c36d825c8f2f 0x11bc0d4822f0f33)))))) (q (q (q (q (q (w 0x11f4000479b88e6 0x43c343447d88fe 0x1e76149828a88ff 0x1e7e00180090159) (w 0x3923d0c7330a79 0xb417b47a38f3e 0x31425380e48f4b 0x1e9e06487a2894f)) (q (w 0x1e7617c879d05e9 0x7e425f84930f11 0x67c0b981628f13 0x89c12d47a98342) (w 0x3bc07881a08f57 0xd9a3d4c7a90f5b 0x43c0fc47af8196 0x1ece18482788f63))) (q (q (w 0x13523dac10f0325 0x43c1dc44918922 0x3d41d3839c89ab 0x15402b83de8f6f) (w 0x132c09f82188f73 0x67a3ddc4930342 0x5dc0af876f0836 0x1ef615c82f88edf)) (q (w 0x1dbe1ef876f07b1 0x1efe028805307bd 0xf6a3e0c0910649 0x123427047c387de) (w 0x1f1e21a84648f8b 0x6723e4c02f033d 0x1f1429f47cb82b2 0x10d411384688a7f)))) (q (q (q (w 0x1f361f784648f8b 0x57c231805506d1 0x57a3e7c3df07b2 0xdf41bf47d18442) (w 0xdfe23987b486fb 0x1ed612d872703ed 0x1f4e21683e10f8d 0xd9a3eac0a10675)) (q (w 0x150429647d7819a 0x11ac0f684648fb3 0x5dc0be819c8fb7 0x5d40bc819c8fbb) (w 0x1f863ee846b0fbf 0x4623f1c12d0339 0x6740d0812d0056 0x1ea402a81a08fcb))) (q (q (w 0x1fa60e782168fcf 0x1fae00787ad0bad 0x13043f6c5630a51 0x1fc61cb868c8fdf) (w 0xbda3f9c3330649 0x106c1ff47f58612 0x1fc63f886868fef 0xf4c11383e108d5)) (q (w 0x14a426684730432 0x15242ad852a8ff3 0x8522a4c42d079e 0xeec1d947fb8922) (w 0x1c361bb870c8ffb 0x175a3ffc30b0729 0xdb22ebc07300ee 0x67c30748018572))))) (q (q (q (q (w 0x194412f81a30352 0x200e239846f0b0e 0x68c0d4819f0c09 0x32c2bf863704be) (w 0x11cc23780df1006 0x181c3d58220900b 0x1eae239846f0c0a 0x1fcc07f8465048d)) (q (w 0xc2c3fb8367038a 0xbe417b82b10722 0x113a403c005005a 0x91c14b878703da) (w 0xdec1bc82f704f2 0x129c1c7839106ee 0x8840ac8807015a 0x5cc12f86370caa))) (q (q (w 0x11bc0d0819f0346 0xda2404c0e508e6 0x18da405c2f50722 0x11cc237857f0ee6) (w 0x894078878a901b 0x202c15c880d101f 0x200c3cf88090f56 0x1b3a3d5c80501ca)) (q (w 0x196a367c47308de 0x200e0d683bb084a 0x1632404c0770c0d 0x6ac406c6170352) (w 0x1b1440648118306 0x88c0cf8160901b 0x3fc08181e3038a 0x202c04782b903ae)))) (q (q (q (w 0x1eac402863701ca 0xe1c32887a70bc2 0x11623d5c38b0c9a 0x1bd4119880587c6) (w 0x1162409c46f06de 0x4fc11383d30efe 0x1bd4112822107c6 0x11bc253808f06de)) (q (w 0x1dfe32880cb01ca 0x105409b819f0d89 0x7f422783bb0792 0x101426f853d0f56) (w 0xbec015865508de 0xe441b383330726 0xb417b83070e36 0xae432c877f0e12))) (q (q (w 0x3943d3880b0546 0xe1c32886370196 0x89229ec38b0c9a 0x3fc1ea81d7027e) (w 0x113c32b83c9072e 0x19742f0865503fa 0x54c403819e902b 0x71c11282210f16)) (q (w 0x137424984bf03ee 0x122429488150f56 0x1c6c1b383330a7a 0xbdc18383930722) (w 0x1dfc384802b005a 0x187c15182b90cb2 0x32c072880b0146 0x195423984050c6e))))))) (q (q (q (q (q (q (w 0xe1c32887a70bc2 0x1c2229ec38b0c9a 0xd8c1b480950192 0x91c3e883de8eff) (w 0x3f407f80970f6e 0x1c8c3a0811706da 0xc1c17a807700da 0xddc1bc837b04f2)) (q (w 0x178432a802f0efe 0x19441c5864d0572 0x1dfa08bc64f070e 0x1cc18383030e6e) (w 0xae408b82f905e2 0x19441c5864d0caa 0xbc208bc64f070e 0xddc1bc8279060e))) (q (q (w 0xe2c32686550efe 0x1cde32783870ca2 0x193439b807305f1 0x196a39bc64f0716) (w 0x1eae1f083e3083e 0x1cdc01780770235 0x193c1c5864d0bc2 0xde413c830705ea)) (q (w 0xbc390836906ee 0xe2c32683870ca2 0x19542f087370c9e 0x104c1f1865e8e6f) (w 0x124c244853b0ff2 0x51c0c684b3096a 0x11cc23786070d8a 0x58c0e2819c8fa3)))) (q (q (q (w 0x201e0e7865c8ff3 0x1f8432f82330e96 0x45430f80a70ff2 0xbec185865b0fa2) (w 0x42c2f0847305ee 0xaec15181170cb2 0x2e4017838b0c9a 0x18dc2df873706be)) (q (w 0xe1c32880e50196 0x1f46015859f0c9e 0x3fc0b182470441 0x46c08c87e501fa) (w 0x244047836706f6 0x1f44390800f01ca 0x1cdc15d81170bc2 0xe1c328838b0c9a))) (q (q (w 0x178408d41178c9e 0x193408b807300ee 0x39208bc64f0716 0x39208dc0730056) (w 0xf8c209473786c2 0x156e2ad851c8fa3 0x1c6e32683070e35 0xd8a3fcc37904f1)) (q (w 0x8cc2df480b86f2 0x205e19a8278902b 0x1d0240cc07705e9 0xd9a3a0c64d00e6) (w 0xe3c1b3481b85a6 0x207e08181c4903b 0x11ac32f83e30dc5 0x3fc36283ff048a))))) (q (q (q (q (w 0xc2c01d865b01fa 0xbdc01882fb060e 0x51c08b865508de 0xee31b86590c0e) (w 0xbac13c834b0729 0xac43d4803b0512 0x1c841af80cb0572 0x394326865100ae)) (q (w 0x1954327838b070e 0xee15181170bc2 0xcbc175c34d04f1 0x208e14a82789043) (w 0x193a284c7830a11 0x1e523c1c651070e 0x11640c7865b07c2 0x12242af84b51026))) (q (q (w 0x11bc26584cd0926 0x8cc0a3836f08e6 0x73c30f47958dea 0x8cc3ca82150cba) (w 0x1bd432c8473028e 0xdfc32b47958b7e 0xdfe4048063096a 0x14a41ea83970cad)) (q (w 0xdfe151837f0912 0xf8c22c87a1081d 0xa8432d83bb0d8a 0x5e40bf80390846) (w 0x88c113824701fa 0x187c32e837f027e 0x1e5431b878b03aa 0x14c03185e108de)))) (q (q (q (w 0xdbc15c865905da 0xdec1a786f506be 0x1dc404837704f2 0x1e0c158874100e6) (w 0xb7c01d865505de 0x20841b3437f871e 0x1e0c158839501be 0xec176837f0caa)) (q (w 0x73c11286368077 0x37c1b3437f838e 0x1e2e1c5864e8a53 0x1d0201dc03b0c9a) (w 0xbc417c871b0646 0xe2c1b187958c9a 0xbc2404c03b0c9e 0x20243c148138e36))) (q (q (w 0x19441bb88129013 0x193c1c583870c9a 0xf42404c03b1012 0x14b4207818d075e) (w 0x1224246853b096a 0x132c26684d10926 0x11bc11983e30432 0x1fe21d7c14708e6)) (q (w 0x68c401440f86ee 0x12cc28c8191076e 0x1b141d743b788e6 0x8cc1108636875f) (w 0xf8c32d4489844e 0xf841ec841f0cb2 0xedc087861e891b 0x123422c855f0926)))))) (q (q (q (q (q (w 0xa5c32b87b70912 0xde42df809704f2 0x194437a836d06ee 0x16043278723070e) (w 0x11bc40c87410c0e 0x18c1b7827b0caa 0x1e2c32682f50052 0x1dfa1dbc8090076)) (q (w 0x193432882f50052 0xedc327838b070e 0x181a1dbc8090076 0x1dbc32c87e7075e) (w 0x2e408b85e108a2 0x7140cf43af8c6e 0x9141ff80ff0f9e 0x197c232846902fe))) (q (q (w 0x195c3db865b075e 0x16fc181830b0666 0x32c326871b0e82 0x254327838b0192) (w 0x178432a836306d2 0x1e0c1db803b022e 0x70c07e81c08077 0xedc1c8803a8383)) (q (w 0x70e0e382248077 0xebe32b83970cb1 0x6821dbc7d3079d 0x37401d448d82b6) (w 0x11bc3c084588967 0x132c1cb865c8997 0x195c04784890f56 0xbdc0168297001e)))) (q (q (q (w 0xae432c82a301c2 0xdbc2f0803b0576 0xddc13c871b0dea 0x19541c5864d0562) (w 0x194425983670b7e 0xf4a244c64f070e 0x51c37144b38fb2 0x83c3d486070d8a)) (q (w 0xc2c32d83e30a7a 0x45c23782f705f6 0x1d0415c86590546 0x122404880ad005a) (w 0x19441c5864d0576 0x45e01d864f070e 0x1194234817f07fd 0x1c6c185865f0666))) (q (q (w 0x1d0401682f7022e 0x1224048835d015a 0xec32a82b90562 0xe1c328838b0c9a) (w 0xb43ca41178c9e 0x45c328877f06c6 0xec327838b070e 0x2443a082f48913)) (q (w 0x12241bb871b0076 0xe2c32683870ca2 0xbca265c1170c9e 0x38e39080e3005a) (w 0x1c6c07184cb06d9 0xec2f0848906ee 0xe1c328838b0c9a 0x1c6201dc1170c9e))))) (q (q (q (q (w 0x1dc17c40e3860e 0x12262cb800e822f 0x9ac000878d09d1 0xce01b80330997) (w 0x2d405b809f0136 0x27e07c800e806f 0x19ba05ac30f04f1 0x2de3898671070e)) (q (w 0x3e6342838b0ce9 0x109a268c70b01ed 0xcdc23244e98346 0x19e41c58688866f) (w 0x16141c585828a33 0x182c1c5860c8a7b 0x1a2c1c5867a8b2f 0x18ec1c3863c8bc3))) (q (q (w 0x1a0405f85c28c7b 0x1ad408786188dc7 0x12fc0fb81f9039e 0x11bc12f84dd0926) (w 0xe1c34a449388e6 0xe1c30744bf8d0e 0xe1c2d3470b8c1a 0x8142cc47198b4a)) (q (w 0x43c2d647218c06 0x7dc0fd8721040a 0xdd422c472388e6 0x1a623b7c46f07c6) (w 0xe6a3bfc68b070e 0x244056439b874e 0x1e0e15c82f08f03 0x97a3c5c37b08d1)))) (q (q (q (w 0xdb2393c1f70e4e 0x1d3c2b5478d9036 0x1eae23a83550f2b 0x73c1ab850903ed) (w 0x132a284c24f0636 0xb0a152c2a50556 0x1f3e1b3836300ae 0x1f4e23c823d04b5)) (q (w 0x10ca200c2db0801 0xf3a109c3d50426 0xc54265480387c6 0xd2c1754315863a) (w 0x2d618680b485d7 0x109420f817d0801 0x14b42a0850c863b 0x15061ea83550a5b))) (q (q (w 0x20260f281ed043d 0xbd23f1c7e30341 0xf62409c057009e 0x166240dc2b307ea) (w 0x15ac23a4821814e 0x15842b1856a904b 0x13be277826a8ac3 0x3922b5c2fb0729)) (q (w 0x130c22c482780da 0x140e28a85028987 0x158623a856108b1 0x11d410d84910ae5) (w 0x132627384c89053 0x20ae23a81f70ae6 0xbc2416c6d30c0d 0x85a417c2f50052)))))))) (q (q (q (q (q (q (q (w 0x15bc23a48318466 0x20ce185882e8adf 0x20d6178882f0515 0x9e416d82d90729) (w 0x1b963728474906f 0x9aa41cc2a307bd 0x158c41244eb89d6 0x158e10c84cd899a)) (q (w 0x38c41dc2b31069 0xad4405483d84f2 0x9ae276826a9017 0xecc1dc81230781) (w 0x143e28a850e89db 0xf6c1ec80590581 0x133626682168a2b 0x119228ec75b0a39))) (q (q (w 0xa8c1ec475b8702 0x11d43ca8356907f 0x208641086028f2b 0xb8a420c70f08c9) (w 0x81412f48438502 0xe6e07a839a908b 0x75a221c3ad0885 0x3c40af41d781e6)) (q (w 0x58e078816282bf 0x4620b0c0f102c1 0x3c40b2411981de 0xffe1d583fe82cb) (w 0x100a1e4c3a90791 0x1b42eb44038756 0x3d607a839c8baf 0x5420a7c0e9029d)))) (q (q (q (w 0xe841e0415181d2 0xf061d2843a873b 0xfb20e9c0eb03a5 0x3a40a643ed8746) (w 0x44e0738112829b 0x1fda076c0ed0731 0x1ac24643998756 0x96612482588877)) (q (w 0x1e9a246c7ad0fc9 0x93c3a547ad80da 0x1e4607487908e97 0xc52132c2650549) (w 0x11e43b042a584ce 0x120e2418000862b 0x2242c4850001 0x127c07b40018902))) (q (q (w 0x127e25080f68903 0x3da250c4a301ed 0x12ac09540f7894a 0x94e26c82528257) (w 0x125223ac57308e9 0x139c24b449589ce 0x1276273849c892f 0x145a095c4e70255)) (q (w 0x157425444a38aba 0x12a62ae84ac894b 0x2129c55d04a5 0x156424f40018ab2) (w 0x12ae2ac84ea893f 0x120a250c5390941 0x144c13544838a26 0x121626d848484d7))))) (q (q (q (q (w 0x3a077c0ef001d 0x3c400740fb81f6 0x3ce079800e81e3 0x3a256c5f1001d) (w 0x17e400744d98bfa 0x139e2fa800e89b7 0x422007c579001d 0x2c0844007800e)) (q (w 0x3600681088017 0x3b61cf826901d9 0x962084c2d90731 0xe1c284425988f2) (w 0xe663aa83b284d3 0x3ba275c27b05e1 0xaa44214509805e 0x145e3a784f08a27))) (q (q (w 0x3ca29cc0bf1061 0x96a2acc00b000e 0x1d3c412455d845a 0x15e615487aa8ae7) (w 0x5822f8c2db0845 0x25440745f580aa 0x1b5426e45f98012 0x1d5637284128bfb)) (q (w 0x181a25ec4830979 0x1eae30d876188f2 0xba23f2c2b11069 0x1d441ad47f78e62) (w 0xbc402982c49063 0x5f43c2484385ee 0x15ba423c41f084a 0x185430b88030fb2)))) (q (q (q (w 0x11a40bf83fe9093 0xbec36284129097 0x8ee11d8486909b 0x213e362876904b9) (w 0x2146141827d0995 0x97a206c6e50819 0x130c12e46e58bfa 0x2156028816090a7)) (q (w 0x342372c7210dc9 0xf8c2b04721800a 0x1d522b0c6150c2e 0x20342b3475587c6) (w 0x181a42cc76910af 0xa14173485b88f6 0x145c1aa485d80ce 0x87c06181d690bf))) (q (q (w 0x8143e948618446 0x1b5426e85990c0e 0xe0430d8603105a 0x1c2c30882790b72) (w 0x218e308827906ee 0xecc1aa850f0a41 0x108a432c2a90502 0x1394130486787c2)) (q (w 0xa2c17b45658aca 0xb14434c0530006 0xd5a436c83510d7 0x10a622b85390852) (w 0x100a22bc3e107b1 0xf641ef853982ee 0x21c601380ee90df 0x1492135c26b0a45)))))) (q (q (q (q (q (w 0xfbc28a4485890a 0x21ce3ec85008a47 0xa041cb833d079e 0xda243ac31b0552) (w 0x21e615188778196 0xfa61f583e909a1 0x166427f80a70685 0xa0418d83eb8ada)) (q (w 0x182c30986030c1a 0x134630c860f105a 0x10f4425c84b08c9 0x181c36286e490f7) (w 0x13443ff887d8c2e 0x184413c834b10c6 0x10f423244d1905a 0xc4c151836290ff))) (q (q (w 0x13dc1a182e31103 0x29c2b6857109fe 0xbec30582810b32 0x180c309834b072a) (w 0xae443748838c1a 0x18541f1884c90df 0x114436a853b10de 0x8740af484d8c2e)) (q (w 0xae41b483df0f72 0x11a4232817f07fe 0x1ffc426861b087a 0x13441ca80f51106) (w 0x9e41a58863105a 0x8bc2b340f58c22 0xdd405f842889a3 0x20b629f84148853)))) (q (q (q (w 0x11cc11e87050edd 0x20b6416825c8edf 0xda40e382b9101d 0x181439280cb0e46) (w 0x29c367849309ba 0x166430386c5040a 0x1c2c301860d0f5a 0x165c3ff86170af6)) (q (w 0x9e4431834b01ea 0x7b423540f58c22 0x21363ba850a8e47 0xf62431c3bb083d) (w 0xe5c1e7488385a6 0xf841f786150552 0x221e2438536910b 0xf3a19bc335066d))) (q (q (w 0xa4c20f45278a4e 0xa6c2104889852e 0x4c174488b8846 0x1f3a009c2830682) (w 0xb8a141c3ef07f2 0xf62166c2cd0592 0x1492446c3f1056a 0xafc1b4488f890e)) (q (w 0x90c0b040cf819e 0x78c0eb4891844a 0x89444ac2231127 0xa6414f86f6912f) (w 0x226e26e825e9133 0x22761b480950649 0x9cc1bc82b51016 0x227e140833c9017))))) (q (q (q (q (w 0x181a2fcc0970bf1 0xc3407a484f909e 0x10c2450c395061e 0xb0c1b448a38626) (w 0xc940048095114b 0x1edc28a48a78f9e 0x121c2ab48a987de 0x22b60fe825a9157)) (q (w 0xf641ef82db0a71 0x127c257814e8a73 0x127e1fc8464829f 0xda418982a3076d) (w 0xfc41ec43b786ce 0xcd416b86c6895f 0x22be1f8841e8d8f 0x11aa44ec89d06c5))) (q (q (w 0x96a3b6c3f70eda 0x8bc38148b1845e 0xfdc121846a9167 0x10fc1208468916b) (w 0x1b1418a8606916f 0xa8c44e48b98b72 0xa0407a82e304de 0x186a45dc60d1016)) (q (w 0x228645086171172 0x10940d186e50c0d 0x18441e180b50dcb 0x22f445c8616917b) (w 0xde407a83770c36 0x532450c60f1142 0x184a45cc4810952 0xbec2b884f71176)))) (q (q (q (w 0x183c450837b072a 0x22f6168889c9177 0x22841bd839504e6 0x1dd421648bf8c1e) (w 0x9bc45348c18ada 0xdec45d88bf01ea 0x228630782df1142 0x109c14083970ff9)) (q (w 0x216418a81a30c26 0x15b42ad85b90c0e 0x1b7c16a861b0c2a 0x202c1bc834b113a) (w 0x1834307861105d6 0x97218ac6191142 0x89c303885709d2 0xb54232846b089a))) (q (q (w 0x137418a889d0dbe 0xbac1a583790daa 0xc56308860f1142 0x6fa274c1ed0885) (w 0x9cc07a46df82e6 0xa041f547fd84de 0xc5418d86130c06 0x200a18ac60d0c32)) (q (w 0xc6c44f43eb8ee2 0x216605a88ae90af 0x2f444fc3710995 0x22be0bf84689143) (w 0x22ee16d82d506c5 0x13aa45fc2d704f1 0x8cc21444eb8546 0xcf427583548853))))))) (q (q (q (q (q (q (w 0x2272275c4fb0a0e 0x13ee437853904e6 0x14e617882951069 0x57a461c2b11139) (w 0x76c1e048c582ee 0x1b720edc42d0866 0x9e2463c3390666 0x21fc13c487b90f6)) (q (w 0xae427d48c986fa 0x232e3b4885289f7 0xbd2466c435089d 0xacc25748cf80a2) (w 0x205e1698816895f 0x107a468c29705e1 0xc143d948d385aa 0xc241e188468f67))) (q (q (w 0x9b441d48d584f2 0x226419b82789077 0x234c423433787de 0x236609f83d491af) (w 0x1ed246dc32306cd 0x52c1ea48dd839e 0x237e281854c8297 0xbda2ebc0c50bad)) (q (w 0xc6c19f48e18512 0x239618d833c91c7 0x239e1aa87510685 0x68c1f084231019) (w 0x157c3b4825d08b2 0xc6c275860709ba 0x1ff407183450c1a 0xdd430883150c16)))) (q (q (q (w 0x13ae2dc861b0c1e 0x20d2247c48f0431 0xe541c282d304da 0x18443fe80e309d6) (w 0x213a275c3150c16 0x1da630b847509ca 0xa7c14a8783108d 0x18443fe80e301ea)) (q (w 0xa7c1bc88c2853f 0xc5430587fd0ed2 0x175c111429f89d6 0x1814151813f05ea) (w 0x89c119884907a2 0x18542b083e3072e 0x1edc41287ed09f6 0x185c1b785b90c26))) (q (q (w 0x18443fe80e3072a 0x13ac14f83150c16 0x232c30344fb8c36 0x107c21283e10346) (w 0x3d427d861b0786 0xa7c1ca836f06f2 0x182c3fe80e309d6 0x7e214fc611062a)) (q (w 0xa7c30c44eb814e 0xbac1bc889c853f 0x89c2b3860689f7 0x107c0d1844d08da) (w 0xbac38783f90846 0x18443fe80e3069a 0x21f418a860b053e 0x1c3c1e186e48ac3))))) (q (q (q (q (w 0x1ff40718561072a 0x182c43e829f0c22 0x186c3b0829f862a 0x9a605f8268862b) (w 0x11922b0c85b053d 0xbac226838f07ea 0x175e22384648b73 0x144a2b0c5610c2d)) (q (w 0xe62302c2a910be 0x18541408857072e 0x107c1dd85b90c26 0xbac1fc860d0c32) (w 0x113a2dcc611068a 0xfec372c45d0d9a 0x1da61e1841f084a 0x18442dc83950e1e))) (q (q (w 0x158418a860b0c1e 0x1ff620b84648b73 0x144c424c4f70a5d 0x1f3430688850c2a) (w 0x182c21e861308ca 0x184405a838105f6 0xc542b085b90c32 0x216c30b45b98c1e)) (q (w 0x9e416d841e8c1f 0x107c2268464909f 0x11ec30b885b87f2 0xbac38783030c0e) (w 0x16e414f8611069a 0x1da430b487d862a 0x1844387860708f6 0xc5414f887d072a)))) (q (q (q (w 0x1d2e0e7874a8ed3 0x1da4307c30b0c1d 0xc922dcc5b9053e 0x32c1b38225012e) (w 0x109c0bc8161048a 0x1134303847b0c2e 0xadc2358465087e 0xd2c405889d05aa)) (q (w 0x186c1bd861105d6 0xade14f85b90ec2 0xadc175834b1179 0x18443b0861b06f6) (w 0xbaa15bc5b9053e 0xdec3d544278606 0x16e414f8761872a 0x120c2aa4769856e))) (q (q (w 0x21740ed81d100ca 0x13d43c981f705ce 0x141428084fd0992 0x7f430188210686) (w 0x113c14083970626 0x186430986150f9e 0x15ec3e6860d082e 0xc3c194843d1192)) (q (w 0xdec2b080b5061a 0x1824308831508a2 0x182c15b85b90baa 0x1d8218ac76905f6) (w 0xdec3ff45558c1e 0xadc2aa83148ac3 0xd5a14fc29f0b72 0x12a40a842b7817e)))))) (q (q (q (q (q (w 0x4fc0c741518902 0x12a60ac8224862b 0x1f422aac15d0449 0x69c240453f8a7e) (w 0x82412d457b834a 0x32c1b642098452 0x175639f86ec8b73 0x182611181e30449)) (q (w 0x8943ef81e3000d 0x6740d0812d0446 0x3400585da825b 0x88a305c0070c56) (w 0x106c0ce460f82b2 0x682308c1590e92 0x11a2309c7e30232 0xc6c3a9461583c6))) (q (q (w 0xcd43fc473f91ca 0xda404a83628ea7 0xd2c42c82ea812b 0xcd419783668ec3) (w 0x1eae03b82f68ed3 0xa543fcc02d0515 0x188c37f87ab0baa 0xe3c1b448218da6)) (q (w 0x39403182e90546 0xe3c3e0836690b3 0x140427a88590ed2 0x1f0623986ed0196) (w 0x1f0419e83131039 0x32c23983450502 0xa643fc47c18dda 0x1bfc41085d50dc2)))) (q (q (q (w 0x1da431587c10c46 0x189431686ed0196 0x1b8414c828a8bab 0xa8c15486231032) (w 0xcfc28087d907aa 0x18cc316831b072e 0x1b4c23983450c56 0x28c31285d50c4e)) (q (w 0x4fc0ac834b0c5e 0x1bb4002808f044a 0x1de43d542998da6 0x215c43983d48dc3) (w 0xd14319862d072e 0x18bc37086230552 0x4b43bcc13f02b2 0xa640568003005a))) (q (q (w 0x1b4c37684730c56 0xa6631285d50c4e 0xac01687790341 0xa64063808d0bb6) (w 0x189c36986ed08e6 0xa6607085d50c4a 0x215a3bcc4690c69 0x18b43e0c2810fee)) (q (w 0x11cc1a280630c66 0x189c31182a90c4a 0x215a3fbc62f0baa 0xcf23fcc31b1062) (w 0x18ca40ec35b0ea2 0x39405c862d0ff2 0xd1431182a90fee 0x18942ea862708e6))))) (q (q (q (q (w 0x1de23fbc62f0532 0x1cfc223836f06ea 0xbc0d0821d0c66 0x1b842dd85db04f6) (w 0x39405c80c70186 0x11cc1a287f700ee 0x175431386d30dda 0x1eaa3bcc2990c4a)) (q (w 0x30c2ed802f0726 0x1dc07281a1018e 0x20e43fc47f782b2 0x4b405c862d0f6e) (w 0x4b60ac862b00e2 0x208606380c30bb5 0x18b43db88390f81 0xb541604831868a))) (q (q (w 0x20c241cc3df07b6 0x4b441080e500c6 0x11cc1a287f70c46 0xa6431285d50c4e) (w 0x1bb4369877902b2 0x18ac305412d8c66 0xbdc16988228533 0xb405645d585ea)) (q (w 0x1de609881188c17 0x24e1118093043d 0x10b23fbc1790845 0x7940eb45478a8e) (w 0x20c625d818e9047 0x11cc23782050f69 0x78e0f182468f6b 0x1c9a42cc22d0f69)))) (q (q (q (w 0x1ca412f4727840a 0x21f604780f28e53 0xdb41b48331117d 0x1e2245ec293110b) (w 0x11cc237822d040a 0x22fe0b5878e8f13 0x1c9a461c157112d 0x22ca393c47308de)) (q (w 0x68229fc1b90a7e 0x184a465c0f101de 0x81439448e980b2 0x23ae11687028e53) (w 0x1e22476c1cf0f69 0x43c0c84789814e 0xf7c46283d891df 0xbe445e82f4918b))) (q (q (w 0x23c61898432917b 0x1c1611e87051009 0x10c2479c1cf0861 0x12ec0c648f58f26) (w 0x23e60e781f491ef 0x632422c1ab1089 0x107c35446db8db6 0x13a247dc3a90756)) (q (w 0x5fc201446188c2 0x1e6e0a3879a89d3 0x23f60d4822f04b9 0x185c35c879b0d81) (w 0x39230bc6450b1a 0x88247fc0c50122 0xc5411248919122 0x1c9c26e81c70da2))))))))) (q (q (q (q (q (q (q (q (w 0x6ac239846f108a 0x24061988324862b 0xbda3fac2890fe9 0x211e1848847052e) (w 0x11cc23780a70e51 0x161c38c81a90e53 0x11aa481c3870076 0x73c42c43fd87fa)) (q (w 0x12fc087890290b3 0xe5c34b49038e3a 0x241e14b828a920b 0xa2a14ac2950515) (w 0x8940ac82c504da 0xbd434d88590c7a 0x21f438e80a301ba 0x1c4c38882f7005a))) (q (q (w 0xe1c2e2803b0e32 0x242605b89030e16 0x96c08587bb09b9 0x11cc237822d0f12) (w 0xe5c34d4789840a 0x97c26e877107aa 0x4fc0ac81a30d2e 0xbc25f81a1033e)) (q (w 0x8143c4863d0e86 0xec2e2847308de 0xbd415182f70e32 0x242407280b9016e) (w 0x1c2c38983870e22 0x1d0e1c386271206 0x1d0c02bc0570f45 0x240c389871105ea)))) (q (q (q (w 0x189a3a1c387016e 0x6e438c810b0e52 0x2dc3a1830b0efe 0x1e2601d83870b0e) (w 0x1dac0ac87d10d2d 0x97c42c84e10c7a 0x29c102869b0d3a 0x11bc227871d087a)) (q (w 0xbec38c85c508e6 0x6e41c9871f01c6 0x4cc01d85870efe 0x6840b981c5026e) (w 0x1e240cf87430616 0x240c38880b70e16 0x1e3a31ec713070e 0x10ba02dc05b00ba))) (q (q (w 0xf0c20f405d872e 0xf6c16a83de8e23 0x1d0e14082e68e27 0x187a25cc4b90325) (w 0x1cb2369c6d30e8e 0xde41b4472d821e 0xfcc1ed42b5856a 0x1e2623d86c08e8f)) (q (w 0x19ec359828105d1 0x1eee06582228f1f 0x1c4c1ed84e90445 0x1fee3fd847489d3) (w 0x120c2584903845e 0x1c26c414d829a 0x18c2258c6ad0016 0xbec18089098846))))) (q (q (q (q (w 0x243628b82e49217 0x6740cd804f10e1 0xdd42358634809f 0x24c027487186de) (w 0x24460a9890f8446 0x8f41ba85651009 0x244e00687088acb 0x19540a98157000e)) (q (w 0x1c0058912922b 0x1c438449138caa 0x109416c8784922f 0x1ac48b42d98842) (w 0x30c0638708922f 0x246e04b836c9233 0x247632b82810c9d 0x87a48fc21f0c6d))) (q (q (w 0x4bc0cd492183ce 0x90c43049238266 0x22be4578464924b 0x249e0d081550f51) (w 0x24a60aa83f707b5 0x24ae0a987df0445 0xe52490c1e11241 0x2d4212492d86de)) (q (w 0x18dc127861e925f 0xf84438424f8dda 0x24c61f784208ddb 0x66c038812f0231) (w 0xaa41714933833a 0x24de15482e4926b 0x1c448b824b0e01 0x21f407247018306)))) (q (q (q (w 0x11cc42f82e8922f 0x24e60eb822490bf 0x24ee31282510c19 0x20e21ffc2db07fd) (w 0x92c319493d82b2 0x9b41378384927f 0x24fe49f865c870b 0xffe23383ff08d1)) (q (w 0x2506012802b033d 0x10820aac1550e8d 0x1440b149438266 0x3f44918945833e) (w 0xb8a4a3c133025e 0x1f324a4c33d0e62 0x11aa391c3ef0e46 0x904233494b8e1e))) (q (q (w 0x17d43c3494d887e 0x2d41ca45f59242 0x25461f78466929f 0xd624a9c4bb0a09) (w 0x14741d949558552 0x151e2a383b28a3b 0x103623b83e30819 0xf424abc70f10f5)) (q (w 0xae417a4959828e 0xe5c36c856e92b7 0x257618d88e68db3 0xc424afc31b056d) (w 0x9cc188496180ee 0xb44453496384de 0x67c028819a92cb 0x238c46f843292cf)))))) (q (q (q (q (q (w 0x4c40cf48df8636 0x9b44234131826e 0x9b416286c8908f 0x25ae1e282d892d3) (w 0x3be07780c301c9 0x3be07780c701c9 0x884111815710f9 0x1894125864e92db)) (q (w 0x25c6122846a92df 0x1182084c17d0211 0xeac20044618672 0x4b6125812c8803) (w 0x22ca4b9c02f0231 0x11dc3e848b388f2 0x156600685588fa3 0x2012184c3090e21))) (q (q (w 0xe1c471480588ee 0x1c0638086d291c7 0x215a289c3890a25 0x92410448578712) (w 0x23f612688fc8413 0x175229fc47b0a7d 0x3a40a645d5866a 0x21161258844829b)) (q (w 0x4a4b5c0fd12d5 0x9b43f240138716 0x1dbe23b876e8fcb 0xfa23bdc4790ef5) (w 0xe243fc43e98746 0x20761c3881c8ff3 0x1e62473c38711cd 0x9242684799849a)))) (q (q (q (w 0x926124890289a3 0x25222b2c47b0ac9 0xd2c27d49038716 0x21961c5886489f7) (w 0x23f2472c38711c9 0x1b1c2ea48fd88f2 0x230e00488c28bab 0x15e2422c47b1089)) (q (w 0x9b445445798712 0x1cfe1c3873e9153 0x18123e0c38b0f81 0x1dc37046058716) (w 0x134623c84d09293 0x1592124c4790491 0xe1c4ae45658372 0x21d61c5887492bb))) (q (q (w 0xed24bac2810c59 0xc3904977872e 0x25e615c88bc8e43 0x58a4bdc20f049d) (w 0x25f60cd896702ee 0x25fe1d483ab0841 0x260633f82810d6d 0x25244c1c9690515)) (q (w 0x261e02c879c930b 0x9cc19883110729 0x1640af498984de 0x1fd24c5c3db07b2) (w 0x1d43d247f580e6 0xf6c3898402931b 0xdbc4af86f48807 0x263e00688ca92bf))))) (q (q (q (q (w 0xaf600182bd0f39 0xd6a4c8c2bb1179 0xaa41ea49938552 0x265e0ac890e932b) (w 0x11aa046c08d0441 0xc6c216499987f6 0x18603081809337 0x3a4022816b1171)) (q (w 0x135e25084d6808b 0xbe245cc3bb089d 0x23423e4c0750f92 0x14e2468c3c90536) (w 0x246c110499d8726 0x27402d491b819a 0x16e06c80d70136 0x26e40287a10fa1))) (q (q (w 0xf6a04ec76b0fa1 0x109206cc40302fa 0xae441a47a18616 0x11841c7844e933f) (w 0x26860e781f688c3 0x1d324d1c2410441 0x6b42cf810f047a 0x16ac46a85b10b36)) (q (w 0x18c2da847308de 0x16b42ba80770b32 0x8f40dc8852835b 0x16c42ba859f07c6) (w 0xae42d781ad108e 0x164c239846f06de 0xde42d5837704f2 0x16ba0d6c37b0b6a)))) (q (q (q (w 0x107c1ee85b107c6 0x137c399845907c2 0x6a43cc825d027e 0x18c2ba859f047a) (w 0xbc417a8599052e 0x11bc1b781ad1032 0xddc13c859308e6 0xdec2da83790b56)) (q (w 0x6e441641ad8e32 0x1666239846f047a 0x16920d6c3910359 0x6b43a6c5a30716) (w 0x2c0068488835b 0x20b62d580070b56 0x34005800709cd 0x54c04944e78d4a))) (q (q (w 0x3400380f0908f 0x2c00385e490a7 0x188a2f2c675001a 0x1a524d2c677021e) (w 0x1fbc0fa49a7872e 0x9441cb810f12b2 0xcac13547ef839e 0xa44093839d0596)) (q (w 0xee41ea8433085e 0x51c3f7818d076a 0x1f6428f8715072e 0x7d42608793098a) (w 0x9ae128810f039e 0x1306085813f0335 0x190a030c16500c1 0x25ec47c4165839e))))))) (q (q (q (q (q (q (w 0x9c0b1819c91f3 0x24dc31149a98006 0x1c25649378c5e 0x12b6350800b001a) (w 0x11d2258c00d0961 0xfc45f48f791ee 0x133245fc191031a 0x6ac12e44cd92f6)) (q (w 0x7360e681fa9357 0x1ac2479c31b11e5 0xb9c17282810552 0x2044362865a85cf) (w 0x18bc08786b09023 0x1d52377c1910dde 0xd624d6c4770602 0x4540cf448f891e))) (q (q (w 0x8ee11b823a935f 0xf42089c0190225 0x26ce09f89b18fb2 0x1f224dac2b91065) (w 0x25ec36a47c9838a 0x6f40dd85e8936f 0x26ee05c87349373 0x1b5c4d082170146)) (q (w 0x26f60e7897b0e4a 0x184c001802f1291 0x2e407249bf8342 0x106c49684589383) (w 0xf6c06c82eb07c2 0x24b622886851016 0x1a242b4839711e1 0x23c4496819a91e3)))) (q (q (q (w 0x2e409f80e500d6 0x85405b80a30216 0x1ccc4d088f9042e 0x1b5c2a286d5137a) (w 0x96c26e84df0e4a 0x73c117847912f6 0x1edc34386250d1a 0x4fc0d1819c91e3)) (q (w 0x193c3cb88f0925b 0xd62478c63b0c4a 0x1f921e6c459079a 0x222c1be47e58606) (w 0x1de601387789387 0xf024e2c0e30729 0x1294240432b8656 0xd9c21a88a28783))) (q (q (w 0xf0c49744a58f16 0x8b44bd85669147 0x1fa64bd87e8938f 0x1ac16a83ef0585) (w 0x3942328369038a 0x268405c86e30146 0x7b434687e9137a 0x1a3c0bc824501fe)) (q (w 0x137436b872511e2 0x25ec312820504ae 0x18ec2e1822d0b4a 0x1b8a0f6c64f0346) (w 0x73c3f480b9094a 0x23c434781ed0d1a 0x95c26e85450dae 0x16944bd8625040a))))) (q (q (q (q (w 0x68c31d85c3045a 0x3fc08c41ed8c9e 0x5fc4be89a9048a 0x23e42608214894b) (w 0x1c9436b868d039e 0x1694102825b09ba 0x170c116862512f6 0x13060f6864f0c76)) (q (w 0x151622f84450841 0x151423287cd0949 0x10f4223894e894b 0x11ec34584a508d2) (w 0x193c478868f0d0a 0x13320f6c4c103da 0x1fa434644a5839e 0x23ac260c4dd0dae))) (q (q (w 0x18940d1837b0dc6 0x8b40f688f10d1e 0x1336327863b0b86 0x1a2c0dc84c10e05) (w 0x170c11686851146 0xdec1c086e30b0a 0x18ec34284cd0e1e 0x193c478868f0c4a)) (q (w 0x130412b44cd83da 0x8b40d185a5040a 0xe042e186e31146 0x11ec345870f06f6) (w 0x18ec4bd8685099a 0x193c478868f0c4a 0x6ac26841ed83da 0x3243df88bc8983)))) (q (q (q (w 0xe72266c2b9118a 0x15161da83b90522 0x1fea371c1a90b09 0x10ca381c97b028e) (w 0x3b4195c42f0656 0x120424384a30aae 0x5060a0818c81db 0x170a251c3ef0845)) (q (w 0x11fc47c47fb845a 0x25ec12b84dd0e4a 0x1fec312860d0dc6 0x18ec327868d0f2e) (w 0x17a20f6c1ed0c4a 0x5f41ee447f878a 0x79c233463b82e6 0xe5c21941e983d2))) (q (q (w 0x221e44383ec8ff7 0xffa45ec2cb07d9 0x1fb41ea48f1887e 0x15124bec397104a) (w 0x13824dec4870a4a 0x12f40e9409d813a 0x8940ba824683a7 0x1d40cf44bd8442)) (q (w 0x6240cf829e9393 0x6260d180630216 0x74e075808703a5 0x170211fc4d7047d) (w 0x1d40d044d7847a 0x15f410285749397 0x273e10285b4939b 0x214a4e8c1ab0acd)))))) (q (q (q (q (q (w 0x1ab425848538016 0x6a403487988963 0x266612189988f33 0x274e32680690b01) (w 0x27562e7823d0d81 0x70a4ebc47d0a65 0x1bac4ea41c38172 0x11ec4e846eb84b6)) (q (w 0x424c80c093a3 0x1c00684da8003 0x5fc16c40c18016 0x1dc41ea44998842) (w 0xdae189836a93b3 0x4dc4edc17310a5 0x277e087897693bb 0x278632281470d71))) (q (q (w 0x3400580070bd9 0x30635480c08bdb 0x262a2f6c6930bd9 0x1efc15e498b87de) (w 0xce619c8442857b 0x9e2221c15d07bd 0x60c40847bf8676 0x85e4bd82169023)) (q (w 0x86a10cc97b0431 0x25ec10a421b92f6 0x94e4bd8252842b 0x24d23a1c38b0e85) (w 0x23c04649358712 0x1dce1268772811b 0x123a197c32f1311 0x9bc451448f92f6)))) (q (q (q (w 0x1cb6128872c9147 0x20a21d1c3a3110d 0x25ec377482992f6 0xb9e1c382e68ddf) (w 0x10a22b1c97b0ac5 0xec4af442992f6 0x257e4bd89a0910f 0x237a1c4c38912a9)) (q (w 0x11dc3aa4387870e 0xcc413988a48eab 0x174a452c569064a 0xa0434a48df817e) (w 0x1d0a4aac34111c6 0x5fc20149898602 0x172c05f86949343 0x27960cb82f493c7))) (q (q (w 0x25140cd43dd87ba 0x279e0a98852928b 0xaee15d80c906d1 0x17ce2f9866707d1) (w 0x199e11289a31229 0x136a36dc6db04b9 0x19324f4c0c70186 0x264e32c86511326)) (q (w 0x1dca4f5c74703c5 0x233a2fec24d0bfa 0xc6c3fd48cf80b2 0x1f0c0ba898a8ff7) (w 0x270e23189c293db 0x79430a497f92fe 0x185648e864c83cb 0x26524f7c05301c9))))) (q (q (q (q (w 0x27ce32689f1872e 0xc924fac2b105d5 0x1bcc10c432f865e 0x23124fbc8eb0de7) (w 0x27e600182b90f6e 0xf7c437821d0f15 0x4cc4f349fb8572 0x232a4f3c19f0342)) (q (w 0x1c3c1ca49fd80ee 0xe601c82a093ff 0x227246dc0c511b5 0x6fa500c27305aa) (w 0xeac20f4a0382b2 0x10042114a058752 0x51c4ec84dc940f 0x11bc46e48fd91fa))) (q (q (w 0x1ddc3f448dd88e6 0x22e60fe88b88eef 0x15f4301879b0c39 0x1e6e01d86350c5e) (w 0x19fa024c04900bd 0x204c3d149d98716 0xbbe42182c505de 0x1b2438580630e2d)) (q (w 0x18f42c2871d1032 0x6e404d46c98076 0x1c5e4ec868e8137 0x1e8e2e1838b0b81) (w 0x276604b84a900f1 0x2826346838b0cf9 0x29c42c83150c91 0x1a3c2e986c30c36)))) (q (q (q (w 0x201218ac03b0c6a 0xfac26e461b847a 0x29c39343eb872e 0x18941c586228e4f) (w 0xfa408687289417 0x17841e1831c87d3 0x3e41b78519100a 0xfa433b47298e2e)) (q (w 0x6e433085e30cde 0x7b40ac859687d3 0x17841f4838b0f32 0x1ca41ed813f0e22) (w 0x137c399845907c2 0x1dec12d84370872 0x103c11e8205051e 0x14f438b8a0b1412))) (q (q (w 0xdec3db80f90f46 0x11bc1b781ad016e 0x18e21f4c03b08e6 0x7b41c580a710b2) (w 0xf8c1e945979416 0x137423287710e2e 0x108c12d84470bc2 0x8940cb8227027e)) (q (w 0x25c47f85f90442 0xd9c50082a3064a 0x14642cb80cb06d2 0xd2c17582051016) (w 0x1e8c505874d1412 0xfa41ca80f9016e 0x3e601d847308de 0xfa607c82d305dd)))))))) (q (q (q (q (q (q (q (w 0x146607c86c91069 0x107c09b81731405 0x1f4a09bc42307b6 0xfbc383823d0986) (w 0x11cc237813707c2 0x18f42e181ed0076 0x183408786da8987 0xf841ed813f02b2)) (q (w 0x11cc237823d08b2 0x17862e181ed0076 0x1eac0ac82890c25 0x118c10f46c980ee) (w 0x7d409f81c707b6 0x1b24306810f031a 0x1ccc2f0868f0e1e 0x137426f86d10e4a))) (q (q (w 0x130c3bf81b90d9e 0x1614102851907d2 0x1894343871f03da 0xec239863d0f6e) (w 0xfa60d6836f01f2 0x25ca261ca0511a9 0x14663d4816301fa 0x24ac12381e708c1)) (q (w 0x1cd404785190442 0xa5c1af86131196 0x1dc3d588190512 0x3e41f487ad06f6) (w 0x16f430d86428d93 0x1e6c18a80a70926 0x1ccc03180df0c2e 0x11bc406825f09be)))) (q (q (q (w 0xc560f6803b08e6 0x190c322861b0c91 0xe5c47e46178b7a 0x18cc316857d0c06) (w 0x185c24986350c5e 0xa8c1af80e50146 0x6b41b7831505ea 0x203412f84df0e66)) (q (w 0xdec1bc83770986 0x11cc23780f907d2 0x186c34743158076 0x124e2e186890d16) (w 0x18c230bc7270075 0x18d431785bb0c36 0x203c0e384930c2e 0x137c39983150196))) (q (q (w 0xdbc239846f04be 0x130c40687ad035a 0xfa41bd837906ee 0x18c218ac03b01f2) (w 0x18d431785bb0e0a 0x11bc4068315040a 0x6b41b7803b08e6 0xdec1bc83770986)) (q (w 0x1cd20d6c0f907d2 0x1b24145835f005a 0x3e40d687ab1032 0x118448d41ad87d2) (w 0x228c0bb80f10d9a 0xf644628297140a 0x267c40c883307be 0x6b415c878310de))))) (q (q (q (q (w 0xdec1bc87ad0f6e 0x1c2a0bbc0f907d2 0xecc087827b0f56 0x12fc1dd8397076a) (w 0x1ccc22c83e1083e 0x137426f877f0d96 0xdd411e87d30aca 0x1a0407c847308de)) (q (w 0x18f42c285c30d1a 0xec38c871d040a 0x119416a899c835b 0xbac0d6868f088e) (w 0x3e431e871f0d12 0x149a0d6c177072a 0x8f410283e3072e 0x1cac35086a90c02))) (q (q (w 0x16ac50286a50d5a 0x404082862b0b92 0x227415189f5020e 0xec239846f035a) (w 0x5dc1ca834b01f2 0xc5638f883c835b 0x6b418a82b91139 0x5dc1ca834b069a)) (q (w 0x5de1c880f981f2 0xbec0dc809d0d9d 0x8f42c9409d81f2 0x1394367825d040a) (w 0x11cc23787d10a86 0x6b60dc80f905f6 0x1dba18ac1570c25 0x1a24340803b0372)))) (q (q (q (w 0x3e42c2830b0efe 0xfa631e80b70b86 0x1c7c1f489570d1d 0x2dc181830b060e) (w 0x191a1f4c0f90c7a 0x124e2c786bb0a7e 0x12fe2c7809d0d75 0x15fc102822f11b9)) (q (w 0x8f404d44c38aea 0x149e35482788137 0x23b22a1c1ad0ae9 0x19144ea86bf014e) (w 0x16ba2b2c6310b62 0x59430b45438a86 0x29c26181b9035a 0x18720b2c1ed0a86))) (q (q (w 0x594317857d0a7e 0x59607c82fb0926 0x1b0c2e980a710b1 0x59431a85b50c92) (w 0x28220b2c1ed0aca 0x29c102822f11ba 0x282c3a687170c72 0x5921c5c1ed0716)) (q (w 0x5961c580f90616 0xeb41d4820d089d 0xea1c5c1070202 0x1e7c4f7416582ca) (w 0xe441b482d10586 0x124e1f480cb01f2 0x1374112877111b1 0xe5c12d84c3838e)))))) (q (q (q (q (q (w 0x275435982050f6a 0x18c435c85b10d7e 0xa8c185847308de 0xbb407280a30076) (w 0x32c07c817706d2 0x15960b2849307d2 0x15dc2c483eb0fa5 0x104a0d6c473035a)) (q (w 0x13840e4876b0be6 0x1b3c1df83bd0c2e 0x173435885990372 0x12fc0d6858b0d12) (w 0xbec2378543040a 0xc94194803b0546 0x3e41b482ed11fe 0x32c249817706ce))) (q (q (w 0x6b62b283e902ca 0x16ec2cc88b90139 0xbec0d6862f0afa 0x23fc3f983930076) (w 0xd9c07c836905da 0x594065849302ee 0x185a04ec56507d2 0x6e436783970986)) (q (w 0x16d436186b7040a 0x18d435e868f0b22 0xa8c01d8565013a 0x594065817706d2) (w 0x165c504409d87d2 0x5963a687a30076 0xc0c185830710f5 0xfa41bd872b01f2)))) (q (q (q (w 0x6b42498164835b 0x56403c409d813a 0x8944f587ba835b 0x6321f4c0cb013a) (w 0x3d40d48799134a 0xc3c1f4813f02b2 0xad407c847308de 0x3d601d809d0196)) (q (w 0x13a400281ad094d 0x137436880f5065e 0x14f4102823d0fa6 0x282c3a687170f46) (w 0x5dc06783670076 0x5943db80b70196 0x39207ac09d08e6 0x18f40f6416580e6))) (q (q (w 0x5dc3db886e82ef 0x3d41858303013a 0x1edc2f0417781f2 0xdd426f86870e66) (w 0x170c10281b90d9e 0x1a04383877f0b0a 0xc2c01d85a50c4a 0x18f404e80f901ea)) (q (w 0x21bc1d38884835b 0x5dc0d680cb0572 0x3d4181830b060e 0xcba07ac09d01f2) (w 0xdec04e87f30f9a 0x129a0bbc0f5016e 0xd9c0bb800513b2 0xec2cb80cb019e))))) (q (q (q (q (w 0x2dc1bd809d0f46 0x2de3a68a0901ea 0x1dac20983e110fd 0x81436781b909c2) (w 0x189417d846f0076 0x38c2c2830b0efe 0x3e418386850e1e 0x18f407a85a5016e)) (q (w 0x7140cf89f88077 0x1ef407f80fb005e 0x231c3c580df048a 0xaec39580cb01c6) (w 0xdec04a83690eda 0x2dc185803b0572 0xee07c809d01ea 0x237c34e409d8daa))) (q (q (w 0x33e4bd88b0816f 0x15ca07ac03b09a1 0x8cc24740f98076 0x12e207dc03b017e) (w 0x17c20bbc03b021e 0xb4c31d81ad85ae 0x11dc23c865a8577 0xcbe01d89b685af)) (q (w 0x222a1f4c74f0711 0x135c33f43eb87de 0x11ce12689aa88df 0x1604154806905d1) (w 0x11de01d864d0cb2 0x124e34e84790ca1 0x15f225cc3010135 0x26ba25fc589021e)))) (q (q (q (w 0x1e2432f44c3837a 0x55c07842d785ae 0x68c113890e82af 0x21142da44d184b6) (w 0x1acc087863089af 0x138601d856c89bf 0x1e52268c4d104bd 0x24341aa453d8076)) (q (w 0xcf22a1c03b0552 0xec1ac433d8076 0xd5e01d835686b3 0xd021aac03b06a9) (w 0xec1a143418076 0xcfe01d833e8687 0xb921adc03b06b5 0xec17142e58076))) (q (q (w 0xba601d82e885c7 0x11d22b2c03b1055 0xec41244758076 0x15c601d85708adb) (w 0x20a22b7c03b0add 0xec21445738076 0x165e01d885c8853 0xa7a166c03b0599)) (q (w 0xec2a0429f8076 0x166601d878e8a83 0xada124c03b0491 0xec20642b78076) (w 0x172601d86d8881b 0x271a2f0c03b1181 0xec49b45f18076 0x123e01d848e8be7))))))) (q (q (q (q (q (q (w 0xf3230bc03b1359 0xec38143cd8076 0x18f601d87548c77 0x159a260c03b0981) (w 0xec4be45678076 0x1b2e01d88f68d93 0x622367c03b0e59 0xec2b141898076)) (q (w 0x1b5601d89d08ac7 0x2552252c03b0949 0xec2fe46d98076 0xee01d89928bfb) (w 0xbf403280670549 0xa04154851305d2 0x44405e81d2854b 0x7e40fb8389045a))) (q (q (w 0x1394264874f04ae 0x239c15284f909e2 0x19ac35582a90502 0x3920e9c4710bf6) (w 0x25a44678813091a 0x29c0e9867d00ee 0x7f435a86330b66 0x113c2c781d90d1a)) (q (w 0x68c0de86bb0962 0x174437b83fb08ba 0xc3c38883c31146 0x1a6c32e828f069a) (w 0x74e356837b0e1e 0x108c41a82d510d5 0xb542eb42a58616 0x19ae42d82ea8bf7)))) (q (q (q (w 0xf0c1a681d30dc9 0x19720e9c36f02fa 0x74c36dc6c308f2 0xd3445187110ffe) (w 0x234a372c30b0d5a 0x1c0e18582eb0892 0x1c0c3ff870f0db5 0xc2c35686e5106a)) (q (w 0x1c440e983948dcb 0x74e356834d1146 0x1c3c33586ad13fd 0x74e36d86ad03a6) (w 0x1a6c09f82a907a5 0xc4c14f87cf0336 0x13fc12b83430352 0x13c427984e50fda))) (q (q (w 0x1aec33e847109f2 0x1a44f3829e8cd7 0x29c335874300c6 0x12c4122812f0b66) (w 0x89c22781fd03ce 0xf84084841707f6 0x119423486330502 0x19f435684710d1a)) (q (w 0x1ad432e87cd05f6 0x1a40ce829e8963 0x10f4258466b80c6 0xc3418786e50e1e) (w 0x1ab405a834b0b1e 0xd020e9c6db03a6 0x11e432744b18a06 0xe6419e46db8d1e))))) (q (q (q (q (w 0x27d21ccc9810d6e 0x1b961858539140a 0x108c16e817b0091 0x18d423c861e8093) (w 0x167c23c85b48e0b 0x195a385c0a70e0f 0xcf238bc6b708f2 0x11e432a47198eae)) (q (w 0xdd407d46af8d5e 0x43c397834081f7 0x16421a0c471014e 0x274c23c867f00d2) (w 0xa0428e82e88e3b 0x19fc23c864c8a3b 0x1c9e0c487428e3f 0xe2394c4790d79))) (q (q (w 0x7c1504039851a 0x103c1ca401f8052 0x67401381188053 0xc3420b8514804f) (w 0x1cb63b0844e851b 0x1cbe0cd87790339 0xb9e15482e70d11 0x1cce34a87430d01)) (q (w 0x1746361823d0ba1 0x15523a6c3fb0fed 0x139423a4555818e 0x1d5e09f85628eab) (w 0x1b523b0c1590fc5 0x68c2b346d5849a 0x1dbe11e84728edb 0x19c2df80bb113d)))) (q (q (q (w 0xec01e858105fe 0x1d3c49a82e9059a 0x239c28084fd09ea 0x192c2ef86530686) (w 0xd3c1e582a905be 0x11dc12940678502 0xd24286873b09ea 0x167c01d881d014e)) (q (w 0x192c32980e50172 0x1fa129c0a3069e 0xe5417d859f0162 0xec19e80d3068a) (w 0x13cc24a874f09fe 0x18c17484f909e2 0xb7c1b9837104a6 0xaa42df834f06de))) (q (q (w 0x160403382810796 0x94c1a3859e8163 0x13fc19e858105fa 0x217c302850b00c6) (w 0xaa403380b106aa 0x19e14082df0796 0x35442f807d05c5 0xd0c05280af04ca)) (q (w 0x142c24e84f509fe 0xd1c1ab85110a1a 0x15ac171407d8692 0x71430883948163) (w 0x1d243f1819d02fa 0x1944154865902b2 0x215a06ac2a310ee 0xd5c28584ff00fa)))))) (q (q (q (q (q (w 0x194c32b86150636 0x1f6327864d0bbe 0x1f2129c0a70c3d 0x194432e80b90022) (w 0x15a203ec5810b3e 0x19a066c0cd0122 0x24f432c42cd8636 0x18dc1a7831b00ce)) (q (w 0x184a033c64d12f6 0x195c033898502b2 0x1944369897b0c6e 0x15ae1ba85be88ef) (w 0x24540978133033d 0x23c06182250f0e 0x25ec31b80e10da6 0x118414b87aa8e93))) (q (q (w 0x33432a870d081e 0x1f5c112822102b2 0x24404780c30012 0x1d244bd86370da6) (w 0x19741cd8476819b 0x30c2548009000a 0x3344bd86370da6 0x195a066c08f01c2)) (q (w 0x194432e8659059a 0x1c2401689490c9a 0xe6e3cf86d3019a 0x212c23bc1d70979) (w 0x7143d7833301fe 0x1f9418583910e36 0x1c0449582df131a 0x37446187091282)))) (q (q (q (w 0x2294369897b0c6e 0x37436980cd1186 0xe6e4bd86370736 0xe6c30788930951) (w 0x25ec31b86d301ba 0x21241e840cd819a 0x253a1cdc3e31312 0xf0c2248279035a)) (q (w 0x197c1cd865b05b2 0x160437f80630caa 0x15a432e83970646 0x1c04369873500d6) (w 0x196406680cb01ca 0x10820d6c97b0c6e 0xf1443b88a705aa 0x7cc1dc439b9386))) (q (q (w 0x1e4c2ad81f38866 0x196c4c484f109e6 0xe5c0d686670736 0x15a418983230cba) (w 0x4fc0a981970cb2 0x195411282210952 0x1ac380861f00c6 0x195c36985810e6a)) (q (w 0x32c07286ff123a 0x6b6066897b0c6e 0xf6c0bf846303c5 0x1f5c2b481590c1e) (w 0x1c040d680970f6e 0x1b4c39a80e500d6 0x25ec31b80cb019a 0x3bc21d41ad8ca2))))) (q (q (w 0xb3403380030cb2 0x25ec31b86570f6e 0x3be16f81ad019a 0x1edc077806b00cd) (w 0x19e32681ad0cae 0x13f428f879303e5 0xe5c13d83430a02 0xc6c1a786590dc2)) (w 0x18dc0668745035a 0x77c07712f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(9,103375480398456633684475911),(15,8560262142083443318919),(19,792729753094520999),(20,1026941126060933320),(25,16617053857904989653505839888341221385),(27,3122240455364105195389349438561857214248787978),(28,70125667467950320340238470),(29,104580717454789893650120730),(34,247610677466957843638193053736),(36,72846488485890479674179739),(39,792729753094414482),(43,13624262795),(45,3166841946425577600608726120151796729356886022),(46,13651113095330943262770),(48,4787228084062333391904306187575434),(51,7600846751530882695231),(62,539804122527234652640001908765),(70,103366643605651),(73,103366643761299),(74,120960977551507),(77,309519165923766788923356061713),(78,27717009470),(79,92918531571846),(88,12323415951908559994950),(90,132506453704913),(91,1135026961186775067),(96,1080962878159519856),(102,83018966892607),(103,11806492736650255753272),(106,544758906179697002503838720064),(108,9298240006267967250602),(113,125358554357967),(118,503638508409663170661393010583121042931746),(119,38884117768810519345832257938031829014),(120,94018043199622),(121,98416089710726),(122,68723839295536),(123,14905419600110310195234),(124,23287824446),(125,4612095886679368613917),(132,130307833077937),(137,10847144907794660253719),(139,113813011087535),(140,11275657350),(141,113810661916807),(149,130870057148278909912268808),(150,14563156031),(152,128104850071694),(155,8892393622247847887035),(160,91276187042908412123127846),(165,13355924648406880313355),(166,163425616307353245215308726278),(167,2150183021712667094620374800023562),(168,2150183023526277184971203076702218),(170,1085496717980590253),(171,842269349062525062),(175,837765199746654346),(176,1053937981860438154),(177,1053944578930204810),(178,113809789468807),(187,38689426536200734379425806),(196,34088149114895),(214,49483862245439),(224,16107577518),(225,102815746121755),(230,93694038682141518159069203),(233,16174293106),(235,12081062034),(237,112443752373284640605765714),(241,138551150141612),(242,139102986346675),(244,139104060121269),(246,1523798),(260,11806492703664504217625),(265,7505387856700126030729720984199195),(266,1414163272303001642),(267,1414163272303001626),(268,1414163272302936090),(269,1414162721943142426),(285,123617277192009961460531234),(287,2515266397298923014271456770277404),(292,562985691509047338),(295,1523775),(297,47833050980375),(300,11806479192865622130736),(306,2028466290842674116885172300431366),(308,2332704912893443004169322554957846),(309,19109924334234076596652248870003597359),(321,76473450488742895968469198),(326,72846451650959023888015566),(330,14564253830),(332,98967590600758),(335,11677450286),(338,8892384605701469175984),(346,129207314784410),(347,12765561280206010277917),(349,1085496717645291693),(350,129207784562827),(363,16913399937),(364,9298244509318241452204),(369,1504246261309063238),(370,1504246261309063182),(371,100953939423919584016162830),(372,1504245711217672206),(373,15302598860),(375,8634058125577939419339),(388,132506990534857),(394,842269347116310662),(398,76171219020335037466517712),(405,112443752373284640605503538),(407,27717009467),(411,9335137998015148269772),(412,138554908582068),(414,1540279456911474758),(415,1540279456911474710),(416,21435890738124688206222996670974730254),(417,1540278906820018198),(426,1558296054712647754),(427,1558296054712647706),(428,1558296054712582170),(429,1558295504352788506),(437,990912328102002771),(446,1139536064883155144),(447,6272586602630076620851),(450,138553297944777),(451,34760233285634986286137366),(452,12765628834750780792858),(453,1876184),(460,623984044054802770474847363154),(462,1621357445551554600),(465,307042983687456028022492430370),(471,128650578780224),(475,7505387898412236316570225952514146),(480,10884029392041627942946),(484,131957033337000),(486,63145347830456800377835441619514777626),(494,71335294263840300300902575),(500,15385066493217537122330),(501,1139543212648112304),(502,13429788193594314162220),(510,1139531665762648237),(511,9335151511563211866284),(512,1135037413930541228),(513,9298240006267967209642),(518,4612194984016132833342),(519,125359158419656),(531,125358889902287),(532,7708172398800220013494626989596701),(545,1058470170803527819),(555,129207784521837),(560,127558181429432),(567,1135020361030049853),(569,11806492730053185994799),(570,28992077886),(571,1135009922515419282),(574,14351864145614343323654),(575,1085495615381930070),(576,14315123789751604543522),(577,14942159955973048975366),(578,13318846477486608433158),(579,15089887040847405711394),(580,80273610948632),(581,3449143),(582,96218677174414),(583,27808651491857247890653210),(584,3547451),(585,138553095888986),(586,3547409),(587,3547417),(588,9298244509318241558704),(590,3547421),(591,1139544862318362829),(592,14794739135668052885538),(593,1139543212648169648),(594,4722884429816101527578),(595,120960977100942),(596,1058448728716075162),(597,14647165200672710262850),(598,98967590600806),(599,1085496717980852429),(600,1932092624492609558),(601,1914089222441615402),(604,309519165923766788373600247825),(605,3547439),(606,1135009922515615898),(607,3154436112),(608,563012080190840879),(609,1085463728806281351),(612,3547447),(613,2028448957264014187361744988487686),(614,71032804635591001771557038),(616,792338148881836467957459828792),(617,3416379),(618,13208332681418425950255),(619,96723363286691964153946159),(620,80273610948722),(621,1080944184179867760),(623,131948911910951),(624,28186771518),(626,3547457),(627,1053941280395296874),(628,76171182131347188388020378),(629,93694961032856553415557145),(630,891425031278863905493223014470),(631,15052993570294320398402),(634,3481935),(635,3514703),(637,125359024185546),(639,3449175),(641,3514711),(643,3383643),(644,109412615340170),(647,3514715),(649,100949254004974105169363023),(650,8707921672962785788108),(651,2842959),(652,70729503089362892556976266),(654,31435871780660140250316814),(655,3481959),(657,76473450479738995181469900),(659,1080980472493310064),(660,120960977617039),(662,2974043),(668,119310971953354),(670,4722780864068645797914),(671,37783101309046965024546833),(672,32342381650910976496189482),(673,32342160285473544417697806),(674,108816532138533191453835302),(675,35063091988392191936053318),(676,35063092006408789468790858),(682,129205167079563),(684,1026919683100868776),(685,3449191),(686,96718788228421268221132829),(688,1139543211574493391),(689,576493741612023834),(690,4722645736836559159318),(691,576496490592567344),(692,8634062630277010899082),(693,68725718605888),(694,27918336062),(695,28455206974),(696,28723642430),(697,576493191252230170),(700,38689574245281106435366974),(701,117269494144196338226946082),(715,12322888955985366491143),(716,100954161302780018401296398),(732,120410617757883),(740,38689869460746876463071270),(744,138546116042813),(746,1026942225639661710),(747,139104060408025),(749,80273610948662),(752,4722888963654916128830),(754,927840490828922958),(756,98967590600790),(758,981883686357368922),(760,576496490391142429),(761,100953939941839588544659470),(762,8633918501343362138284),(764,1053958323832209555),(765,1139531666568093899),(766,576496490189807633),(768,1135006073687965820),(770,264950301641537240492568870991),(772,102816485294234),(773,13355901074),(775,1058449279075868826),(776,72846451542859436610936974),(777,96218677100678),(778,13825007680),(779,37783101309046415067316241),(781,114852565058373786924490781),(797,4722848401019082522671),(798,4612194984014522073136),(821,6494019569317285339151),(855,16913309825),(866,11677868081),(867,125359158403281),(868,38689869460746876731506730),(869,4722645732437975711782),(870,101716705263788),(871,4722830383871055749134),(872,3383599),(873,1425471),(874,62126769537071),(875,3383611),(876,103371200875429273300230166),(877,16912490582),(878,1058466873409683663),(879,97318457401512),(880,70730204160225930346872970),(881,47283362471983),(882,132505849766095),(883,1058448728514674830),(884,91277699689437103546294314),(885,792357796324292749444623302703),(886,6936466715207572832285),(887,11142887295272188502030),(888,139104596893867),(889,1445688469694529562),(890,121504357105728),(891,1139543212648366288),(892,914289004512919580),(893,1139543212648317130),(894,96216864702542),(895,9597206591),(897,1085492869086175435),(898,16912490550),(899,16912490520),(900,80273610948672),(901,1134978030436278295),(902,1026942225773895887),(903,139103523545288),(904,132506990543049),(905,129207784546474),(906,3481903),(907,16912490598),(908,31435871735624144177905702),(909,116562258935872),(910,1135020364452454415),(911,138552290582606),(912,119859250946183),(913,1139543212648267957),(914,3383607),(915,826975079292582900564385734695),(916,1135035757615726657),(917,16980418780),(918,9003096604688644866232),(919,128104917229738),(920,2810191),(921,12323406875440139853838),(922,113811198787734),(923,986404330495197326),(924,113811266068650),(925,14315123807345938333762),(926,16980418748),(927,34760011924706101771681818),(928,80273946034240),(929,12322888959833724805134),(931,1085496717980573866),(933,34758831188952051053969430),(934,1139543210836074669),(935,3416411),(936,2842967),(937,1026942225773961416),(938,21542993982),(939,770185909051547674),(940,160950945671164983153164337174),(941,139104597410005),(942,119853613244499),(943,138542827675707),(944,1058448728514699406),(945,102261427019837),(946,102262232326205),(947,119852606578752),(948,120411087610010),(949,3481969),(950,797207507151339580),(951,96718788498665283812450333),(952,3383659),(953,11806492703664302841873),(954,3449203),(955,13688002049638943612954),(958,119852807610407),(960,14161207430),(962,1135037413930401964),(963,102816753819802),(965,139104597270716),(966,120410617782426),(968,2170465435547780508135207559380998),(969,3416435),(971,47283362537527),(972,38688541105998743982129169),(974,113813010628742),(975,1237131),(976,132506722099376),(978,936862532081139847),(979,14698004619),(980,8633913992245169733770),(981,114363102445743),(982,14698537099),(983,120960977617083),(984,93695551328666912121282582),(985,1085492868750647503),(987,227),(988,129207784136843),(990,1058466322848465038),(991,604183656060523893427858374804),(992,284757342233196325944452268046),(993,1139543212648317098),(994,139102985822269),(995,139104060407925),(996,72543187038747609777111175),(997,1058448728581857422),(998,1139544862318485724),(999,8634067138824709456076),(1000,13577366650333239574576),(1001,11806479192865823457309),(1002,73752592536779443454509202),(1003,990912328639144083),(1004,3481963),(1005,139104060407989),(1006,130303873360014),(1007,103915594293390),(1008,1139531663749259406),(1009,96218677321870),(1010,14698537165),(1011,8633913992245169840270),(1012,11585073225236054728730),(1013,657603620183785518),(1014,3416427),(1015,284758853980834193189330411567),(1016,7181459542),(1018,132505044328583),(1020,284757342233196325944452268058),(1021,111829881547431942942285874),(1022,9335151512112900833489),(1023,132505916866767),(1024,1058466323049865370),(1025,13356005721448725102666),(1027,35188331962419),(1028,134702725243050),(1029,15772377293),(1030,131953072807985),(1031,8633918497494601515146),(1032,16106528815),(1034,68723772203067),(1035,1026942225639629000),(1036,114363102478511),(1037,1139539913509298381),(1038,27506309415048039130251290),(1039,131953543487656),(1040,102814740168758),(1041,16443138194),(1043,113809789468811),(1046,98967590600728),(1047,114363102478471),(1048,15975159617400802197518),(1049,132505044336775),(1050,114363102478536),(1051,1067478470509625544),(1052,8670987648019868237962),(1053,129206576603341),(1054,1058471270986408136),(1055,129758144512075),(1056,1139544861982884040),(1057,8634058125577939419334),(1058,11806425149669825175577),(1059,846779546028318867),(1060,2974031),(1061,9335151511563212128460),(1062,3039579),(1063,72846340947973834312122568),(1064,16617114724944771795730637837180223498),(1065,1026919682631098536),(1066,1053937981860438159),(1067,103367400792108542938767439),(1069,9335137989768072790221),(1071,227808473316528056540720521230),(1072,103366643843242),(1073,132506990542953),(1074,2170475350252355925755882562535503),(1075,132505111232621),(1076,936862535571275915),(1077,70730204164734479723225288),(1078,8634058125577939419336),(1079,76171182131347190535807180),(1080,8707709930654252056605),(1081,2974039),(1082,284758853980834210783664201807),(1083,120960977551547),(1084,120960977428555),(1085,76473413581748347780825288),(1086,98416425255046),(1087,139104060408021),(1088,120960976576587),(1089,1062978719844114637),(1090,8412701700842472407194),(1091,856721304912327350562264145949),(1092,132506990485703),(1093,132506990485680),(1094,1085496717980950733),(1095,13318999609771288756258),(1096,76473192009122789901680778),(1097,12685041810),(1098,842271548018737298),(1099,102815746965650),(1100,1139543212648243401),(1101,15200693613227263066160),(1102,120960977633482),(1104,136128400889713847613745612530154444308486),(1105,132506453614768),(1106,8634062628074497917066),(1107,8634067138824843673804),(1108,9335137998014477091017),(1109,13761721467540317995042),(1110,11806749443478283337788),(1111,139104597278893),(1113,1441220604597854256),(1114,1139539913106481325),(1115,139102986395829),(1116,134154914963513),(1117,130306826453197),(1118,13429788193594314154028),(1119,27586958531725566733702461551460960173513735553030),(1121,102816082509963),(1124,9335115476168116633800),(1126,127557845844085),(1127,114363102224523),(1128,1080992017566744744),(1130,76171219020332837369405644),(1131,9298244509318241714379),(1133,120960977641619),(1136,936862535436583047),(1137,12618090910408166268950),(1138,12618090910408166268998),(1139,27808651550416138681237526),(1140,914326941154238598),(1141,11806492703664504176669),(1143,91277699689437103546294286),(1144,9335133493863080435884),(1145,111829918476942290041921591),(1146,1878064824006098994),(1148,11437499272096421175334),(1149,15369633904),(1151,120410684416142),(1152,14832787602),(1153,26599578134329822517215302),(1154,8634058074443668545626),(1155,15637995654),(1156,1062963873080803382),(1157,8707655880860848537617),(1160,846779546095444141),(1161,98967590600768),(1163,806229005225246854),(1164,102814740168768),(1165,986399381686542483),(1166,5302181952),(1167,846774597889556538),(1168,102816753819818),(1169,101716571013289),(1170,1139513522142945450),(1171,6862977020473640075402),(1172,1139539913509036205),(1173,842269349196808334),(1174,96216797290539),(1175,1085495068847669424),(1176,1139543212648366256),(1177,101716638163114),(1178,12322906976431257542726),(1180,842272097774551186),(1181,11677646911),(1182,71032730812578761746538634),(1183,933951),(1184,96768768532615),(1185,1085497268139139241),(1186,8633913992795529773222),(1187,1053944579802652841),(1188,8634058125027579388042),(1189,1139540463399272636),(1190,139104060137653),(1191,1085492869287575764),(1192,1139544862318485692),(1193,2810159),(1196,13355929156955920621615),(1197,1058466322915647630),(1198,34760011924705551143452694),(1199,11437499272096421175318),(1200,8855378519866314449039),(1201,131955691233486),(1202,70730278001253119577145547),(1203,96768768655499),(1204,8634058125027780444298),(1205,1135039612953428137),(1206,6936818041062713122950),(1207,704575),(1208,9335115471767855333548),(1209,13356040359),(1210,47834057990198),(1211,13208386729564038815782),(1212,8670996655768945770638),(1213,516155),(1215,9335137990317962666160),(1216,1135020364117237831),(1217,70730204160226477888061574),(1218,70730204160213283748528262),(1219,932339140640465030),(1220,100949475365900790123339790),(1221,76473450479738993033724076),(1222,936862533691826311),(1223,564555066033151200969620537478),(1224,8412701699739739078795),(1226,13355924648408021327914),(1227,1058449279075877039),(1228,1139543211641364653),(1229,13651113095330339184727),(1230,14564319434),(1232,76171182140359338062487722),(1233,1139513522210095258),(1234,113254932537383),(1235,981847947866824794),(1236,70729023428980979902242951),(1240,1914089222441812010),(1241,1914123857125269602),(1242,1085496717511090311),(1244,1085466478122491990),(1245,113811198754843),(1246,59485224696296469153607600217912557602),(1247,8634058125026035843214),(1248,10067492891),(1250,1026941675816779983),(1252,932341891634348167),(1253,932341341542989959),(1254,4362543120),(1255,1134975280180830263),(1257,113253993013263),(1259,13466420430076284846086),(1261,1026919682966642856),(1262,1049464069583937707),(1263,108203104088588605979025455),(1264,8855491099955487432747),(1265,119853613015067),(1266,7674777890848593273003),(1268,1080966725309087856),(1270,76473450479738993235148974),(1272,109412029908202684592807978),(1273,896330852365558551173745082410),(1275,316932297315501115712523706394),(1277,4949502225542595383057993164087451),(1278,932341339932147846),(1279,1139536064547520712),(1282,16175112400),(1283,76171219020328988810018988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526951,get4 s2526951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7417587ff0389 0xf6c38987cb0fc6 0x187c05380ef02b2 0x1edc03380770b3e) (w 0x25ec31b86550cae 0x1972077c65d0da6 0x334369873500ce 0xd3c16f807c80cf)) (q (w 0x2464077836f035a 0x25ec31b80670b7e 0x9ec129834280fb 0x1d041c8859f05ee) (w 0x142c27f807d0c9a 0x30c32e831b06ae 0x3bc1b780670172 0x19e4bd8637035a))) (q (q (w 0x13a203ec39105ed 0x193a066c3db07e6 0xc6c29e406780ce 0x6b617d82e281df) (w 0x23ca0f9c31b06b5 0xe5c43242cd8eee 0xb5c35787028737 0xbac186834d106a)) (q (w 0x1af221dc2d70d5e 0xeec1cc839707b2 0x107c18d86b70f6e 0x74c3a982db0926) (w 0xc3436d834d068a 0x10ec16b86af05d6 0x124c18d871885b7 0xc940d083650216)))) (q (q (q (w 0x6fc004806b0096 0xeec1e2817b00be 0x107c024842305ba 0x1b6c1a5834503a6) (w 0xb5c35782eb061a 0x21d427d84928093 0x1241f083f10d7a 0xd140e986b71302)) (q (w 0xb6c21d871f0db6 0x12616b86af05d6 0xfc025c9d707d9 0x4c1e783d502da) (w 0x146c27b85030fda 0xecc28e831f0a42 0xe5c20f83bb0732 0xd1420281d30d7a))) (q (q (w 0x1c7c33685ff058e 0xb544c086b70546 0x1abc175830d0092 0x17e21d86db05ae) (w 0x1fe405b81370c91 0x1edc02f880b0926 0x12415182d50d6e 0xd140e9843b0e3e)) (q (w 0x1abc175830d0db6 0x15ac1aa404985ae 0x215c27e874f0636 0xd341a5883d0e3e) (w 0x12423c8657068a 0xb5c0e9880b0926 0x17e36d86af05d6 0x17a0bdc4790ad5))))) (q (q (q (q (w 0xbac1f887b7107e 0x193202fc2d70d5e 0xb1e15182a9133a 0x1c1c1a2825311c5) (w 0x74c36d804908f2 0xb1c1aa42db85ae 0x5ec16d84fd0e9e 0x17c02484790cb2)) (q (w 0xb5c0e986db0636 0xb1e47f832482f7 0x42c30f80a70e95 0xd9405c80c90f52) (w 0x11e443b86370466 0xb7622488d685b7 0x1c7430382c705b6 0x1c1c36d834b00c6))) (q (q (w 0x5ec249840f0b7e 0x1abc175830d069a 0x74c024847900be 0x218c28e42db85ae) (w 0xb6c27d82a305aa 0x1b6c0e98657072e 0x12423c805f0cb2 0xbac186817b0926)) (q (w 0x1f9438f82d70d5e 0x1abc175817b0926 0x4cc19c872c8093 0x65c36f405f81fe) (w 0xae44ad817b87be 0x5ee0bd82f485b7 0x107c0be8077037d 0x1ffc3d0831d00be)))) (q (q (q (w 0xb5c024830b0d5e 0x25cc0d081be864b 0x5ec1eb832505ee 0x107c18e817d00be) (w 0x1ffc3db830b0f42 0x5ee16b80490d5e 0xc9638380a70e09 0x124c1b7827b12ba)) (q (w 0x1ffc41a840f0546 0xc2c02481d30d5e 0xb5c36d817b0786 0x6fc36f87468673) (w 0xbdc16b87b700ee 0x21a416283c50672 0x103c185883505a6 0x1ffc357817b0786))) (q (q (w 0xdfa1b2c04905ae 0x29c0fc81fb040a 0x1c1c14f8705021e 0x1c5c238807701be) (w 0xbda1bfc2d703a6 0x108c1eb837f0672 0xb1428884c906ca 0x21a4169831b06aa)) (q (w 0x103c41a84930546 0x1ffc1b7817b0786 0xb5c0e986af0616 0xb020bdc6db0092) (w 0x11e4324433985a6 0x2bc38343658c6e 0x127427f80d70686 0x2be39f85110a16)))))) (q (q (q (q (q (w 0x16fc05f82b70466 0xb5c0e9831b0cbe 0x2dc05782b681af 0x35c23c875f0ba6) (w 0xb5c0e984930636 0x63c4a98342815f 0x1c7438280a70352 0x11c423c87070b22)) (q (w 0x5ec38f87170502 0xb5c0e986db0636 0x12ec4e98192816f 0x43c38583430a0a) (w 0x1c7c38b828108e2 0x74c36d831b02f6 0x4fc38280b705ae 0xd9449e83df053e))) (q (q (w 0xdbc2388339015e 0x1c7c38b82810f6e 0x124c024839502f6 0x2bc1b240b78db6) (w 0x1c2c4ae82a30886 0x1c1416b81d30926 0xa043db836f016e 0x1c7c02483950e2e)) (q (w 0xb1a057c6db02f6 0x2de024839506ee 0x197c2df823308b5 0x1cb43838435040a) (w 0x122c2af895f03fa 0x2e410d84cf0dae 0xf7c09f80b706da 0x1c441f087b706de)))) (q (q (q (w 0x73c36d870b0786 0x2bc207870506ca 0x1240e983950d5e 0x25cc15040b785ae) (w 0x2da010c1190042 0x6fc0d086e707ae 0x228c1f9805f0042 0x2bc20783c30e22)) (q (w 0xb5c02486af072a 0x35e3948658816f 0x103c249831b0736 0x1b6c18e83bb0786) (w 0x1c5c1b7817b0e3e 0x1240e986af072a 0x17c01c437f85ae 0x103c1e188a3003e))) (q (q (w 0xe541bf80b7015e 0x5ec02482d70d5e 0x13fc1928342803f 0xa043a1805f89e6) (w 0x5ec38f86db0e2e 0x2be00f806305f6 0xc4c18d85290925 0xb5c0e98391015e)) (q (w 0x7a057c01f0db6 0x10d439640b78722 0x1e4c4af88f303fa 0xd0c28284fd0992) (w 0x1abc249828d0636 0x74c3db801f02f6 0x1b6c382870b05ae 0xb8c4408342851b))))) (q (q (q (q (w 0x131426384f50a06 0x214c220872c864b 0x5540d081bd083a 0x42c087829f033e) (w 0xc944af81fb03fa 0x1c7c23881cf051a 0x7c05a82fb02f6 0x1edc38b80af0d5e)) (q (w 0x1c1438582d703a6 0x1d0a0aac6db016e 0x140414f84f50e3a 0xc6c20d83430f96) (w 0x1c7c23884930a2a 0x7c18682fb02f6 0x74c3db8717015e 0x1b6c382870b05ae))) (q (q (w 0xa7a146c15506ca 0xb8c38e82a30c22 0x1c7c36d84710e86 0xdfe16b82fb02f6) (w 0x13fc1a183130f5d 0xd94146837f09e6 0x1c5c382870b02aa 0x2dc057801f0db6)) (q (w 0x2de1408716815f 0x5ec38f86db015e 0x2c003898e815f 0x10cc0e787048017) (w 0x1f3c43b831306ca 0xb8c24982a3081e 0x146c27b8793126a 0xa041cb83b30a42)))) (q (q (q (w 0x74c35783bb0e2e 0xbec0bd871f0db6 0xb5c00f830f061a 0xb8a0aac0af01ae) (w 0x257c27a836510f2 0x1c2c1a183250a02 0xccc22781fd0e0a 0x74c20787cf0626)) (q (w 0x5ec38f86db0092 0x2d4187830d05f6 0x2bc16b801f0d5e 0x17c49a404982aa) (w 0x74c02484930636 0x5ec38f86db05ae 0x2bc06b801f05f6 0x5ec38f86db016e))) (q (q (w 0x40c03b86cc803f 0x1d340df4049841a 0x2be03b861280bf 0x233c16289e502c1) (w 0x11ec29340b782e6 0xc2c18380d78e36 0x7c1c08383016e 0x10f406b415585be)) (q (w 0x65c0988133089e 0x7040e283070606 0x5cc0aa83950616 0x21ea098c2df003e) (w 0xc0c06b82770702 0x55616f801f060e 0x261a0bdc0b906ad 0x9de0b088550006))))))) (q (q (q (q (q (q (w 0x20d20aac30b02a9 0x233c1fc83c3058a 0x1972146c423084a 0x9da16bc6bf08f6) (w 0x9de00f86f11032 0xc96327831b0de9 0x11ec345831b0d31 0xc9600f8451064a)) (q (w 0x13b41a180190909 0xabc28f85030772 0x10b42a0854b0a9a 0x1a6435c86b3072e) (w 0x1a2c2fb86690d4e 0x152c20389b08033 0x195c1cb842d0a8e 0xc9400c847b0cb2))) (q (q (w 0x20c16b8277086a 0x20bc41a80f1051e 0x233c42182c504f6 0xe541c1836f027e) (w 0x7c0988155051a 0x1914116848e8033 0x4c623d86990b9e 0x167c30f80a711cd)) (q (w 0xdbc00f84510dea 0x173c05f864482ab 0x55423d81310d32 0x1eac40c827b0546) (w 0x4fc0ac81ed06de 0x55605383428263 0xa8c178827b0b3e 0x12dc3a784ff06aa)))) (q (q (q (w 0x187c087818d096a 0x11c432786570dea 0x9de00f836f08a2 0xbc413d81550b61) (w 0x1d3c27f83550546 0x43c0c684b5096e 0x1a2c34c86b30c62 0xa7c408827708f6)) (q (w 0xdbc16b83250262 0x6409f8471072a 0x55610285b08263 0x63436884dd04ae) (w 0x11c414f880d021e 0x2344227427788f6 0x56412280ff03ce 0x4fc31886b304ee))) (q (q (w 0x11ec113801f0de2 0xe04234846507ae 0x35c00f843d0032 0xb7c09883070606) (w 0x7e445c841084ef 0x1b44245853b051b 0x1b14087818d096e 0x1f22157c471053e)) (q (w 0x9143ce82f181fe 0x29c157815912c2 0x196c32b861f0b3e 0xf841eb82770c9e) (w 0xe04378846908ca 0xc1c18180d7087a 0x4fc16f813105f6 0x1f32098c01f0032))))) (q (q (q (q (w 0x20ec13c42778e1e 0x9da1b2c3090f66 0xfbc1848365087a 0x6600c801f0262) (w 0x641b2c30b1409 0x9c0cd40198262 0xf140998424804f 0xfe41e1886c8263)) (q (w 0xdfe2518423084a 0x210c14480490c25 0xc241fd83ef037e 0x4c43ff83830e1e) (w 0xc2c1bf83650032 0x11741ca4049803e 0x4c600f8419089e 0x1f0c16282d30729))) (q (q (w 0xc2441a87b710d2 0xc2c1bf80490262 0xbd2024c019003e 0x6040308047009a) (w 0xa5c227846108ba 0xe541c188430e1e 0x640e08925020a 0x2ba023c01f0092)) (q (w 0x11c421870f0512 0x4141ca83830032 0x1edc1ed4047803e 0x6402383f7009b) (w 0x11ec4894047803e 0x8b416640618182 0x21843188645017e 0xf1c2278461086a)))) (q (q (q (w 0x1a2c34c85270b9e 0x213415b413188f6 0x218430f863711e6 0xf1c2278461086a) (w 0x193c32885bf0e1e 0x11c03081010262 0xe0c1c0836f0032 0xe5400f82d7064a)) (q (w 0x1b1447740478092 0x144425d8739053e 0x194430f865706aa 0x23ba098c4710cb6) (w 0x12ec39c829f101a 0x18c435983550a22 0x18c098847b0d32 0xf24151829705ee))) (q (q (w 0x10fc0e2844f11a2 0xc9402380ff0206 0xdbc00c847105ae 0x11e024801f072a) (w 0x87c16b82690c89 0x79c2d88631014e 0x7f41b7801903c2 0x173c34c868b008e)) (q (w 0x4c6024839508f6 0x141414f84c90f61 0xc9415183431032 0xb5c4ae86b30303) (w 0x16c415080a704f6 0x30409c813b0c62 0x1a2c34c85270262 0xe041b7847108f6)))))) (q (q (q (q (q (w 0x7c02483950706 0x195a060c04703fa 0x9ec16b895d0302 0x4ec2cf82a1014e) (w 0x7f41b784710272 0x1c3c328864f008e 0x1241ca8655003e 0xb5c443891e8263)) (q (w 0x143c00f85bf08a2 0xa7c08781f9098e 0x6423886571266 0xe54327804703fa) (w 0x167c053861f0092 0x1840e281e103ce 0x193c023861f0262 0x11a060c0490182))) (q (q (w 0x30407e8103041a 0x68c39c880c808f 0xd6c0e186448183 0x1c94283895f03ee) (w 0xc6c151825709ba 0x30416b83df044e 0x11c43db884b08d2 0x1a641c0843d0032)) (q (w 0x7c2d880a7040a 0x11c183830301ae 0x11ec318868b05be 0x73c32240c18092) (w 0x89404788928263 0x2e405f80e50c6e 0x1b14087828c8273 0x22dc03087e3053e)))) (q (q (q (w 0x12443b587e90c6e 0xd6c288850d0992 0xc6c2cf80a70272 0xfdc11382a305da) (w 0x195c1ef82d707c2 0x212c23284690c3e 0xbec00c84710f6e 0x35c00f8381087a)) (q (w 0xb7c02383070606 0x1944024865b0c9e 0x71200cc0c10b7e 0xbc4122404781fe) (w 0xf7c4fd80f102be 0xfdc2348369012a 0x232421e82bd0572 0x1cac18380d710f6))) (q (q (w 0xb7c1bd83950fca 0x158400c87b7003e 0xd3400cc01f0032 0xdec39582ea8093) (w 0x18600f80190562 0x641bd834b1139 0x20d2030c061003e 0x35a060c0490616)) (q (w 0x4e616f80d78606 0x149c23d865504f1 0xd2c09c85388277 0x30606080190092) (w 0x34c1da818b0101 0x524052801b0002 0xd542058407028e 0xf5447188e506b6))))) (q (q (q (q (w 0x1f64281850f079e 0x152c2a684950a3e 0x61cb831b0a9e 0x4040c7c70859) (w 0xb5416b831b072e 0x196c40882eb0b3e 0x177c1518345003e 0x19442c0864f0c96)) (q (w 0x30432a881700c2 0x12a000c0490032 0x50c0a480a50036 0x238c4728355059e) (w 0x140c28783cf07aa 0xc6c2a5854d0fb2 0xf1402f846c8037 0xfe41bf841f089a))) (q (q (w 0x18400c801f060a 0x205c32b800105d6 0x12400c80c10caa 0xd2c09d40018306) (w 0x6400f82b3066e 0x26ea025c0c10092 0x9ec14a881d005a 0xc6c02fc3450f56)) (q (w 0x193c151842705ae 0x6406080610ca2 0x12c32c8001053e 0xb12052c4710caa) (w 0x18400f886910b6 0x12400c80c1102e 0x29432a81398096 0xb1400188e88293)))) (q (q (q (w 0x2940a4830505da 0x414f80c100c2 0x11c432a804b0cb2 0xa7c00d80808003) (w 0x1ae433485f708a2 0xc6c1cb805f0636 0x1acc2d886b905ae 0xb5409c868b0d32)) (q (w 0x11c440b804b05d6 0x1840248345003e 0x423d80c10546 0x423d88fb0032) (w 0x418580d68003 0x12400c82df0696 0x191423d86368003 0x173c23d85be8033))) (q (q (w 0x194423d86988037 0x16c423d859e8093 0x193c23d868a8097 0x18614b884280bf) (w 0xd440ed832d0a91 0x2061e7852b0eea 0x229a052c2530b3d 0x1d4442b40c186f6)) (q (w 0xaa418d86a106aa 0x1a14352869306de 0x30417586750e56 0xd2c1a28001003e) (w 0xe0c42d40c183a6 0x3061c9801f0182 0x1bdc1d4844d04ed 0xd341c9801f0182)))))))) (q (q (q (q (q (q (q (w 0x35e14083408183 0x1aca09cc45d083d 0x144c30a814988f6 0x17c1a280011206) (w 0x5320afc2a90182 0x84c0b68015010e 0xee401e838707aa 0x16641cb828110ea)) (q (w 0x147c27a86690d66 0xd6c3c985010fb2 0xc6c19f84fd0e9e 0x21d432b414d8552) (w 0x57c0a6847b0816 0x419f850109ea 0xb5c18d8183068a 0x195a0a6c0c100be))) (q (q (w 0x18c4e041498292 0x28c0a487c10ff2 0x17c1a282d7029a 0x187a0a6c2a90182) (w 0x440889d301ae 0xa7c025805f068a 0x3040a48471029a 0x1a43e082d681af)) (q (w 0x52406b847b0b1a 0x11c4154814d053e 0x35e060805f068a 0xd3409d83830bf5) (w 0x2274060801f0696 0xd341a5813b0706 0x7c06080d70092 0x193423d867a81af)))) (q (q (q (w 0xfd42eb414d8002 0xe0c23d86b902bf 0x7c1a6834b0276 0x606060814d01ae) (w 0x4ec00f838302bd 0x35c32c834d0696 0x3060c080c1029a 0x7ea06bc7310685)) (q (w 0x132430f80a5039e 0x42c30a80b109f2 0x1c2400c803100be 0x31406580c901ba) (w 0xa74151847101be 0xb4418882d70526 0x3041bd83950002 0x35c17240b1803e))) (q (q (w 0xb1c0318615014a 0xa8c4b182fb00be 0xc4c06083950002 0x7c1bd80b106ce) (w 0xdec1ca8963113a 0x2c60608001003e 0x6405f81cf0435 0xa7c1ef80d5027e)) (q (w 0x24d403189d30cb2 0x124427a874305c6 0x2941a185050a02 0x160418084710036) (w 0x52430f87b70cb6 0xb5c18d80010c2a 0x2c4328805f0182 0x1d3c443801881ab))))) (q (q (q (q (w 0xd0c15784fd02b2 0x6c32d80c108a2 0x1174052813f003e 0x19641ec83df07c2) (w 0xc6c06a836f0c0a 0x187c0a4861505ae 0x1944000805f0f6e 0x7c2c083010162)) (q (w 0x145c1aa40d58cb6 0x17c140831b05c6 0x196c2c083010ca2 0x354058836f0546) (w 0x15a06bc14905ae 0xe5416882c100a6 0x405880d501ae 0x1b9c14f40538182))) (q (q (w 0x43c00c80630d72 0x257c3a189350216 0x140426484f503f2 0x81405383430a0a) (w 0x14c23d863108e2 0x17c18d81490502 0x14c23d85b105ae 0x3041ca82fb00af)) (q (w 0x44b140b18092 0x6206ac0c1072a 0xd0c4af83130f5e 0x13fc0258205014e) (w 0xb8c27c84f30992 0xa0406a889d0546 0x18c40a4805f05ae 0x3041ca82fb0162)))) (q (q (q (w 0x12200cc05308f6 0x7c00c837b00ae 0x2c6140814880af 0xd1c0e8811104c9) (w 0x132401b81f703f2 0xd0c1558505092e 0x814053832512ba 0x11c4318814905ae)) (q (w 0xdbc35386690bee 0x6c1bd8049051e 0x12c2c682fd00be 0x7c00c870f00ae) (w 0x2c4029847b0d52 0x194265401980be 0x165c17182e504fe 0xdbc1b9839505f6))) (q (q (w 0xaa427b850f0712 0x148c16881368037 0x400f83ef07b2 0x2d421e844e806f) (w 0xf14210841f0266 0xf844a689250bd2 0x14bc1ea83cf027e 0x1a2415487f10036)) (q (w 0x1edc2c28687006e 0x1a142f386830b86 0x64060801f03da 0xc5c18d834f04ce) (w 0x4e44a7401b8642 0x12621e8445016a 0x113c09981e110a5 0xf0c45182230442)))))) (q (q (q (q (q (w 0x12e1fd870f08c6 0x95c172807b01b5 0xcec11382fb0132 0x12c4a78469072a) (w 0x14bc272849d09ee 0x14e1f083cf0a62 0x119438783910e21 0x1a243f8804900a6)) (q (w 0x1edc3128037040a 0x1a142e185850b4a 0x7c238864f03da 0xd4c1a880190182) (w 0xc4c18d801b0172 0x6e00c81d3069e 0x18c1e888490e85 0xe5c11280e5027e))) (q (q (w 0x1a04061808b0112 0x91405086970d2a 0xf841fd81eb0f9e 0xcec23284690f9a) (w 0xbec18680b50722 0x6c02481d30002 0x7c06080190626 0x8e4086888e806f)) (q (w 0x156c12b81f909da 0x14c429584e50992 0x1ea410f813f07a2 0x7640f0800300e2) (w 0x4cc2f680390042 0xa0410280a70d9a 0xfec23181a3072e 0x1714313844f07c2)))) (q (q (q (w 0x17ac2d386910d02 0x1c4445186970d2a 0x1bd414783c31152 0xdc1ca870f06f6) (w 0x422884710092 0x74c00f80c1080a 0x1a4a01bc0190036 0x7c01b872b06f6)) (q (w 0x16449c401b8036 0x5e421040378012 0xf0c20b89fe80a7 0xf423e40578756) (w 0x24d41728663050a 0x15441ca82fb0a26 0x3ac043808106de 0x143c219835b06aa))) (q (q (w 0x14ac297877509ee 0xf61548397079e 0xbec49a88510d0d 0xdbc1b88373072a) (w 0xd6c1aa80bb017a 0x1a7c15484f70a1e 0x17e33285cb0bde 0x117c04b808b0f7d)) (q (w 0x190411282231126 0x1961d580b913c6 0x143427a866b05c9 0xc3c20d806506b6) (w 0xfe41ca858905f6 0x834490876280cb 0x24bc0d1813304ae 0xe0422e844f03fa))))) (q (q (q (q (w 0x14bc1e9813f00ca 0xf432b805f09c6 0xeac22884710552 0x6c0e9805707c2) (w 0xf600f80c10032 0x1c428089b30341 0xa0401080390686 0x1a0409981bf014e)) (q (w 0x1174227892f0c4e 0x44a78279016a 0x15c1fc83fb07c2 0x74c34a83970036) (w 0x30400c83ab0b4e 0x7e202fc03d003e 0x132427a82570e4e 0xd0c282850109ca))) (q (q (w 0x19611380a70502 0xbec23486270d02 0xe04227839503fa 0x1a542d3805f087a) (w 0x15c238803d0ca2 0x7c06080190036 0x18bc0328688807b 0xe540fe82fb08d2)) (q (w 0x17e21e8381089e 0x1ea43a7817b0095 0xd0c001807109fa 0x29c14080210072) (w 0x18bc3448133037e 0xdbc22e844f125e 0x17c4a78279016a 0x196434b86b10b5e)))) (q (q (q (w 0xeac0008471007a 0x15c1f783f907f6 0x7c06080190036 0x21dc01b88a4807b) (w 0x113c0f382450196 0x253c21e88db0f16 0xfbc02b803d06f6 0x30400083ab07f6)) (q (w 0x1d6a01bc019003e 0xeb44a7403d887a 0x122025c03d08ca 0x7c0608019075a) (w 0x12b430284e680af 0xbec09985e90bda 0x107c210852300a6 0x15c22781e908ce))) (q (q (w 0x12c1b7837b0706 0x304000801f0f6e 0x6e01b80190036 0x11141e183a91081) (w 0x7c00c80370036 0xdec454870e8033 0xde43f894e8037 0x11a40f387fd089d)) (q (w 0xda025c43f072a 0x4060801f0cea 0xa7a01bc019029a 0x7f4107826b128e) (w 0x6a44d2875880a7 0x72445540578c46 0x95c0fb81db035e 0x139426487750636))))))) (q (q (q (q (q (q (w 0x2214298852b0ce2 0x4fc10e82c307a2 0x15c14f892312ce 0x168c05380530c72) (w 0x4740fe812f0c46 0x106c2f2844f0cde 0xdc1f083fb082e 0x19dc33c8227072e)) (q (w 0x10f42c187cd08d2 0x12c187830d0652 0x11442388395129e 0x11ec2f186610ce6) (w 0x433a81d30c9a 0x7c0608019029a 0xf442968356806f 0x6843c3813f0172))) (q (q (w 0xe400180710f52 0x113c33780210636 0x1c442f283e108ba 0x19c41b781bd0376) (w 0xf0c1c8842506f6 0x19e433b83970e1e 0x19d406080370036 0x53400081d3003e)) (q (w 0x17d431c40398032 0x7f409987ef0bca 0x1c4422783e107f6 0x19e41e186750092) (w 0x11c43118039053e 0x1c3c1e18391084a 0x3040e980370036 0x19dc00f814d0cea)))) (q (q (q (w 0x226a000c0010032 0x1b3c30e4019813a 0xd5a00dc6ef0c82 0x1c8439a401f8636) (w 0x65c17b8907005a 0x1f0c429894d13da 0x21a4169874d058a 0x106441a846508ce)) (q (w 0x28141e183c5088a 0x6a01bc37f0f6e 0x15bc22f80930e2a 0x1b340df844f013e) (w 0x1dc0368073053e 0x68c00080630dfe 0x6c17782f48037 0xc6c1a1401b816e))) (q (q (w 0xdfc1fd801a8073 0xdc37b841f07f2 0x1d5412d401b8ac2 0xf144a1844e806f) (w 0x12e1f7894a8093 0x6a029c6d3053d 0xb4428a401b8616 0x6ec488405787b2)) (q (w 0xaec0ba846a80bf 0x1382032c3fb0f86 0x1192036c42f0eea 0x8b4456407b8506) (w 0xdf41e185c1089e 0x19bc18d867100f6 0x10bc21984350626 0x13843ba8675039e))))) (q (q (q (q (w 0x188c125809d09ba 0x206000801b0c9a 0xc6c338837b00f5 0x6c337867d0626) (w 0x32c1db407b886a 0x1fb4270877506f6 0x188c12580010ada 0x19f404086390c9a)) (q (w 0x22b422740878036 0x89c12185e5078a 0x1792045c469116e 0x268c23182430092) (w 0xdbc07780b90442 0x71c04386710116 0x1dd421a807b0866 0x92c04e84dd09c2))) (q (q (w 0x18e4000864d0c46 0x6c337867d0102 0xc6c04386708093 0x92c33780490bc2) (w 0x19f400086230c9a 0x19dc33e83970036 0xdec19c40498036 0xf6402c87cd00f7)) (q (w 0x12433c87c307de 0x1db449840818036 0x89c0ba85e5078a 0x20421f807b08d6) (w 0x92c3e183d900b2 0xfbc00086230c9a 0x1edc00d80490cf2 0x1ee0ac84d08093)))) (q (q (q (w 0xff2040c5030685 0x6ac00c40878486 0x26617382e48117 0x159a04fc8f50ad9) (w 0x13d42b740a18002 0x159a05dc2e50163 0x12cc2b740c18372 0x35e3cb825e81ab)) (q (w 0x6206dc7d90add 0x5f44cb412f8f2e 0x4bc312413382fe 0x25c0eb412f9276) (w 0x4e608188f0826f 0x193c31281b901ad 0x1614000896f09ba 0x4ee000896f013a))) (q (q (w 0x526120880908cd 0x10820a6c1590f85 0xf441f0894d08fe 0x13420afc13f02a6) (w 0x7b4312815f0f2e 0x1f6404e84dd0c9e 0x1a2c000896f0ade 0x68c06b415f8276)) (q (w 0xe5c04e84dd02be 0x434486250d0e 0x1a340a6864f12de 0x35e09d868b03da) (w 0x248440484190e59 0x5364dc868507b6 0x14940afc1ef0a89 0x1dd4101823b085e)))))) (q (q (q (q (q (w 0x138400c85670a3e 0x1a0c34483970ade 0x5320bdc6870bce 0x1a2c0d1817b02b2) (w 0xa8c05d866e82f7 0x18c1ef82fb05da 0x1cbc0ce896b084a 0x2ee09d868b004e)) (q (w 0x3dc24182ad0df9 0x4341f381d1033e 0xf44217801d0216 0x1dd41d981d9076a) (w 0xeec2f4851f0fb2 0xe5c364856f09c2 0x54c34482d912d6 0x5ec05d813f02b2))) (q (q (w 0x1a0c000896f0c9e 0x1a3431286630bce 0x1a3c09d868b03da 0x19ba00ec68701ae) (w 0x121c277827f0616 0xf841f383e50846 0xecc1da83d1021a 0x15bc1dd851f0fb2)) (q (w 0x54c34482d9072e 0x7b405d813f02b2 0x189433185e70d06 0x10e4343813b0d16) (w 0x1a3c4b78001086e 0x1f6422983d08177 0x1a241cb856f0ace 0x3de343813f02b2)))) (q (q (q (w 0x114c1e7804507a1 0x642b387d90406 0x53434483970ade 0x193c05d81a301ee) (w 0x7421c800112de 0x1a0c06b868f0d0e 0x1a2c0f6820f0c4a 0x1edc0c1868d0276)) (q (w 0x193c371812e803b 0x76000801d0c1a 0xea022c2a901a9 0xaa41ad403b8ece) (w 0x189c311862f0636 0x18206ac6330177 0xb4c435406184da 0x13c30140d7906a))) (q (q (w 0x8640d1813f028e 0x124430f822d0be2 0x2e4317861d08ea 0x3de07e8118809f) (w 0x1b9c254802b10f9 0x25ec30e86d3021b 0x6c1bb88d4825f 0x18d200dc2df0c56)) (q (w 0x6c318861b06f6 0x17543b885bb0abe 0x1ebc15183d506de 0x26143ce83970f1a) (w 0x4fc30f862b0c5a 0x176c0488633044a 0x230c086862f10fa 0x6e410873500ee))))) (q (q (q (q (w 0x18c209dc3071191 0x4ec31a87d10616 0xe5c1ea87710a76 0x18b417d862b0c66) (w 0x43431786e10212 0xa8c16881a30e6a 0x18d209dc07705f2 0x38c2dd803d01f6)) (q (w 0x1ef41eb86270c56 0xa8c09d861d0f52 0x26344e582f9027e 0x1cd408d802d1282) (w 0x27da07dc00300ee 0x430f813b845a 0x4fc0d1861d0b76 0x2e44e5819f0dce))) (q (q (w 0x21820a6c07701f6 0x7140bdc1030fbe 0x4540ac87cb0616 0x1dc0a6802f0f56) (w 0x53401787bd01a2 0x1dc07d80050006 0x26a408487da829b 0x1ea408a87e10532)) (q (w 0x14fc30f417d8006 0x18d4185857d0c62 0x1b841af82fb02fa 0x1ea401782f90f56) (w 0x1dc07d80030c3a 0x187a0bec14d0c5e 0xbec18586310136 0x15f44a588710c6a)))) (q (q (q (w 0x16ec4b4862b0212 0x18bc03b819f0c4e 0x252401789cb043a 0x5f40a680030196) (w 0xe5c319409b81f6 0x14343ec818187aa 0xb54151887106b2 0x87404d80b705ea)) (q (w 0x18b44e5819f027e 0x189c4a485bb005e 0x534317817d0196 0x1dc00180fb0172) (w 0x2bc02c85188137 0x2de03b82f705ea 0x2402a860b104d 0x6c03b80af0a32))) (q (q (w 0x3dc3d440558136 0x15417c805902c6 0x184c04d801b00ee 0x2ba02ac09b00ee) (w 0x6e409d40af8136 0x15f431880010c3e 0x187405c85bb0616 0x26c057813f0036)) (q (w 0x23ac05f86f281ef 0x187c31381b9045a 0x16ec36e86310002 0x18741c8830b0afa) (w 0x6c07b87350122 0x2bc0ad85db027e 0x158a07bc09b00aa 0x187c2dd80bf045a))))))))) (q (q (q (q (q (q (q (q (w 0x3dc4ad86270002 0x187402a80af027e 0x6e03b809b0036 0x15605f87570c25) (w 0x187c000861d045a 0x21cc4ca409b8c4e 0x18cc18d83970686 0x4fc3168281015f)) (q (w 0x434112801d0c5e 0x208407280a310fa 0x6c31186270136 0x242c171409b8012) (w 0xf5c07a80b10346 0x1874316848d0502 0x18d4086812f0afa 0xdec00e85690546))) (q (q (w 0x129c47f836d01ca 0x430f809b018a 0x26e00d86230012 0x176c3d380550c4d) (w 0x187c11680010136 0x208446140558c3a 0x15604d85db00aa 0x26e00280031149)) (q (w 0xa0404d80af0c4d 0x188c086862f0c5a 0x26e00e80a30006 0x1874127822d0acd) (w 0x6840d1813f0136 0xac4a080010c3e 0x26e02a801b01ca 0x302057c5bb01ba)))) (q (q (q (w 0x8b412780b18002 0x25c2060c61f0c3a 0x30431883ef0e46 0x3062dd837b0fc2) (w 0x18d407a892d0ac5 0x344116804f0182 0x14001861d049e 0x16ec04d80b900aa)) (q (w 0x13e30f80010afa 0x82c01a81b30255 0x127416c805b0776 0xe2425c85110c62) (w 0x18a431a8375047a 0xd631785d90c42 0x1dc41c486ed07a5 0x22da060c2a90a0e))) (q (q (w 0x14bc287838906de 0xa6401a80d18302 0x18bc09f81530552 0x18b405c87cb033a) (w 0x1c3c1c78020806b 0x52423481090832 0xa640e288090482 0x860ca817b0c56)) (q (w 0x16e130820b00b5 0xe2428884e5093a 0x8431a8375047a 0x176431086290c5e) (w 0x68c30f80010afa 0x3de3db893c8043 0x42c08a80350042 0x2e400880030c46))))) (q (q (q (q (w 0x189c2cd861f0afa 0xd615480d08043 0x16e1ba823d00b5 0xf84278887107d1) (w 0xc04209827b126a 0x6f409a86310062 0x18d4316803513b6 0x137424d853b00b6)) (q (w 0x8740d1862f0182 0x6840cf86e7027e 0x13c06586270042 0x15f4000861f0b36) (w 0x4404d80b9015e 0x1884314862b00aa 0x16ec00d86230bb2 0xc611680a08043))) (q (q (w 0x15c201ac0df0041 0x20da027c2810962 0x109427784490652 0x242c17e82ff1146) (w 0x1d0c318848705f6 0x6e40d781b30412 0xc426e84f70346 0x18a4315832f0ae2)) (q (w 0x744bd85d90c42 0x187c000859b0c5a 0x242202ac0630c46 0xde431a87850972) (w 0x18bc1b7839106f6 0x21dc4b2839480b7 0x8940a9819700b6 0x188c2b48323012e)))) (q (q (q (w 0x187c038806b0bb6 0x15f401a80550c3a 0x16e00d85bb0042 0x2f4069803300fd) (w 0xdcc24a874f06b6 0x150c27c84f106e2 0x217a019c2a905ca 0xe541b7857912ea)) (q (w 0xc6c154803305f6 0x18a4317805b0c4e 0x18c31185d90c42 0x74000859b0106) (w 0x1c42ed85bb0afa 0xce00d802100d6 0x33202dc34f01ed 0xd9c1bd82470f6e))) (q (q (w 0x75404b805b0c4e 0xcc0ac860f0952 0x16ec2be80550c3a 0x1ac03885db006a) (w 0x2282019c01b0042 0x15e4009827d05fa 0xaa447285f301aa 0x1884314834f0636)) (q (w 0x13dc31986230bb2 0x18bc2b8850f0a06 0xb940cb890a8027 0x229c151822505aa) (w 0x15a43b48877012e 0x6c31180130c4e 0x176c041857d00c6 0xd1400e807100d6)))))) (q (q (q (q (q (w 0x189a009c57109ee 0x12a404b805b0f5e 0xcc096838f0026 0x187c02a861d0c66) (w 0x176c2be80350002 0x16ec010806b00e2 0x6e407a40138036 0x860d180188037)) (q (w 0xce35e83750b99 0x225201ac0db07a9 0x100202ac55502ba 0x92202dc17f08c6) (w 0x73c2b9407f827e 0x26e0d5818c8107 0x16ca057c3370091 0x30600c80bd840a))) (q (q (w 0x1b2068c1bb0ab1 0x1fec337406d872e 0x19c433e86790cee 0x3560d587d081a7) (w 0x21a01cc2810071 0x17434b40878706 0x1742e640db8d36 0x15c4126806680bb)) (q (w 0xc6c06d40f78002 0x1b6433840db8862 0x43611e857681f7 0x12ba095c15907b5) (w 0xf14212412d8f6e 0x4d61258066825f 0x4ee07188e11079 0x52636981350025)))) (q (q (q (w 0x53617c82d105ed 0x193c32e87fb0ca1 0x19720aec6590cae 0x432c865700da) (w 0x58e081892480db 0x2782046c08d01c9 0x9c4451417b8356 0x33e23c80ce82fb)) (q (w 0x1ba20bfc47b08e5 0xa6c030418184a2 0x62e23d876e80c3 0x26a0c6c97b0ab9) (w 0x4cc095409b849a 0x4ce502831c8257 0x53a0cac73d1295 0x25ec018414f81d2))) (q (q (w 0x6be03b89848063 0x1baa02ac00900a9 0x19c03641b3849a 0x6fe000825c80db) (w 0x3320bbc25102ed 0xb5416240cd82b2 0x1c408a81988387 0x6661d083b4822b)) (q (w 0x26520e9c2a30359 0x1cca0edc35b0856 0x262434a40998132 0x78634085870d32) (w 0x27c3c980db0eb9 0x108c4ee841e813f 0x148c38983f100ae 0x16f411e864880af))))) (q (q (q (q (w 0x6f406840db8ebe 0x79e140833c81a3 0x7a61b4890106d9 0x7ae06480c50e11) (w 0x1dc17a898d0e6d 0x1ea438687ae83db 0x1cd4400811b131a 0x7ea08dc0770caa)) (q (w 0x167c32780a7100e 0x1384245810b0c6e 0x32c03b87a90c3e 0x46e03380010236) (w 0x46c4ad870d0db9 0x1c3208dc0770caa 0x222402342098caa 0x1eac1bd840f097a))) (q (q (w 0x1f5c0a9805b0412 0x6843d4819f011a 0x23c40080770caa 0x46c0f587350e12) (w 0x1eac07f8972808f 0x1f5c1bd870d097a 0x1cd4384808f0caa 0x11e023811b03d6)) (q (w 0x20041b3870d016d 0x46c02381eb0caa 0x212c31e865e808f 0x38c18583330cb6) (w 0x1ef40d1835d0cb2 0xb44a08117029a 0xbec32a80670e6a 0x1dc47f870903da)))) (q (q (q (w 0x1e2c437405b808e 0xccc07f87b7048a 0x26d40718303038a 0x67c3d489270caa) (w 0xd840f682f9005e 0x32c0f580c9008e 0x264402d404780ee 0x11e03b8655008e)) (q (w 0x16e37380c30a11 0x213a05bc0a70b59 0x18b208dc3350d8e 0x2de0f3833f016e) (w 0x159a097c1bd025d 0x5a40a741a1901a 0x5a610b82150086 0xd0a014c6e50051))) (q (q (w 0x2ce18d88e50166 0x79e2b784f505d1 0xea0f5c2a905c9 0x23ca01dc00101f2) (w 0x1e4c26987e90f8a 0x169c102865081f3 0x1ae43fd86b283db 0x82634586bf0d32)) (q (w 0x1202105c0a7009d 0x7fc101857b0282 0x2a605481cc8283 0x7361a5834d1079) (w 0x48609481210769 0x83632183970c81 0x602107c077137d 0x24740f34213828e))))))) (q (q (q (q (q (q (w 0x196415480670002 0x220c29140678ca2 0xc2c40841e787de 0x196c40887d08437) (w 0x1aac4cd86828477 0x9161d2839f0d22 0x162a04fc09f0ad9 0x161c125c5890ff6)) (q (w 0x9601287a4849b 0x1be001806f0629 0xf6a07fc0ff103d 0x4ac201424f9342) (w 0x197c11d86588257 0x3f40a980268477 0x4ae0ac812a81fb 0x946038806b09b1))) (q (q (w 0x20e2129c93f08e9 0x43c2754257827e 0x1a3431986b5040a 0x186449f82530992) (w 0x94e2d9865d0002 0x18cc0d182050031 0x16cc129893f033a 0x183c06f86bf08f6)) (q (w 0x89c129876502b2 0x97432e419d8cba 0x12a12ec93f0346 0x222c0ca404b87d6) (w 0x54e0a9816284c3 0x19720b1c4410675 0x16437040bd817a 0x1644b4426585f2)))) (q (q (q (w 0x191a02cc28b0f3a 0x94c49f807b019e 0x1ab438785d080f7 0x24fc00080c084d3) (w 0x9ae0d1865d0183 0x302105c20b0cf9 0x1afc13bc58f0372 0x246c34d42798cba)) (q (w 0x7ac3b282510586 0x42c0c4819f12ce 0x132435d825303f2 0x19f42b884f708ea) (w 0x24fc01b82270032 0x624053868c8313 0xc2c18685b3040a 0x9ac000865d04f2))) (q (q (w 0x974433418985f6 0x1c3c13486c308b2 0x7ae00086ad06de 0x16cc34688350415) (w 0xf8409f83d30546 0x68c21284230e5e 0x7ac1ca83450182 0x15bc26e855f0fb2)) (q (w 0x1ad449f8001013a 0x197412981890d76 0x68c0be40c184f2 0x24fc2d982050032) (w 0x197406082770d7e 0x12c0ce40c18002 0x1ec11381a30d86 0x137405e80370032))))) (q (q (q (q (w 0x1ab4000865d013a 0x1cba03dc0c1127e 0x1ec31940bd8832 0x30605f85be80f7) (w 0x12ac0e583190865 0xe8c299853508fa 0x5c4093840907da 0x1b2c1488041002e)) (q (w 0x11d425d89770326 0x15b43c9856f0a3e 0x1061cb80350596 0x15d2018c0310b25) (w 0x61410a41718372 0x18c20c4c1cf11f2 0xd9a0cec5b1014e 0xdbc07c41cb86f6))) (q (q (w 0x7ae000847481f3 0x5a2105c0010ae1 0x49609281cf03fe 0x5a600080a30ac9) (w 0x94625f80691349 0x1162129c00104bd 0x422a425d8002 0x96e000825a84bf)) (q (w 0x1592134c0010829 0x404e426b8002 0x9de00084e0813b 0x15ba13cc0010ad9) (w 0x4214427d8002 0xa0e000832e84ff 0x1782142c0010b91 0x41e642898002)))) (q (q (q (w 0xa3e000863a851b 0x1dca149c0010d95 0x436742958002 0xa6e00087988533) (w 0x17f214ec0010949 0x40bb42a18002 0xabe00084d082ef 0x62077c00101dd)) (q (w 0x404140198002 0x636000818c8107 0xd2027c001009d 0x402240358002) (w 0x6ce00081b2808b 0xda0d0c0010341 0x401040378002 0x22e000808a8043))) (q (q (w 0x10204fc001013d 0x27cc32840018002 0xaa40ed40418cae 0xac6102803683b7) (w 0xdd4119828d0431 0x56c3094219817e 0x16fa035c00300d6 0x8142ce415b84fe)) (q (w 0x9f41cb89b08467 0x52433b8679051b 0x1144d383d0856f 0x1902022c27d0fb2) (w 0x187215dc643050a 0xaf6321864113be 0xb0630f81cf00d9 0xcaa161c9df0c3d)))))) (q (q (q (q (q (w 0xb0c32c42c58aa6 0x13fc13b42c38cae 0x4c30142c791c6 0x14c03482988027) (w 0x10ba034c1a30376 0x8344bb803703de 0x156c32086370c86 0xb2e09a82770eea)) (q (w 0xa7421880b906d5 0x1d3416882cb039e 0x4d413b8775086a 0x1f0c1e188c90776) (w 0x11ac11381750f6e 0x41403d899907f6 0x5e4210837b115e 0x5e61fd837b08d6))) (q (q (w 0x154c292815f0655 0x7fc10184a1090e 0xdc113826082bf 0x18fc2ee815f0042) (w 0xfec0b38451080a 0x4d413b87750ab6 0xb360d389bc8597 0x14c0878199021e)) (q (w 0x101400c802101fa 0x4d413b855b02ce 0x57c0f78198859f 0x10bc07581c9059e) (w 0xb2c1218467086a 0xfec0b38451080a 0x4d413b87750ab6 0x148c16f80ae8333)))) (q (q (q (w 0x46a032c10500ca 0x12433c844d0612 0x162a0f7c3fb020a 0x7bc1fd826100d2) (w 0x834121846b08ce 0x1941fd8199072e 0x2182034c1790f6e 0x66632c8995027e)) (q (w 0x66402486c7083d 0x17c02982c30776 0x1964121846b072e 0x19403486510c6e) (w 0x1edc1fd81050206 0x9f43ec82770ab6 0x98202fc179026a 0x8612183fb0042))) (q (q (w 0x84034c2050b59 0x4d402f86410cae 0x195c116829c8043 0x57a02fc9e30b96) (w 0x4fc34887c3120a 0x1fa410a80bf01d2 0x1144202822d031a 0x13940e787b702ce)) (q (w 0x1dd42ad81eb0922 0x8402f813504ee 0x10d4160419982f2 0x4fc11387c308ce) (w 0x194405f8083053a 0x1edc0bc83fb0332 0xe5c2e640bf8042 0x10d4032805c8333))))) (q (q (q (q (w 0x57a02ec3fb08ce 0x5d401b87c30332 0x16fc2e3805d044e 0x1dd402f80bf0b6e) (w 0x840e782770ab6 0x59c22884050f6e 0x1942010c179026a 0x8403d405d8182)) (q (w 0x7dc08981f48043 0x19623187d680bf 0x82a05fc0c71185 0x205432f40818102) (w 0xdd400f40c181b6 0x44e09a862a803f 0x1caa0b3c2c70d25 0xe3441a417586f6))) (q (q (w 0xe5c1e782a306c6 0xc4c35486a507c6 0x19d419f836510de 0x9e402784ff0fda) (w 0x59c0ba860104ee 0xe2c1a285ab014e 0x12b400e862b0226 0x9c41d3810700f6)) (q (w 0x40613a81050202 0x18da082c3e30519 0x75a083c6450116 0x225c40781610206) (w 0x30406d86368227 0x3fc23284768183 0xac4e487a90212 0x374056879f12f2)))) (q (q (q (w 0x38c19883330616 0x404048832700ee 0x1e0400181128057 0x25e419340db8122) (w 0x38406e80db01ff 0x36e080802b0122 0x374070809101fd 0x68411d40dd8202)) (q (w 0x27429d884b0182 0xc0c18582fb01ba 0xa7c07183310666 0x40406d81490056) (w 0xac01287808057 0x7ac12888308057 0x40438740db8526 0x2d608080b481bb))) (q (q (w 0x32070c10105d5 0x404003400d8202 0x38e08088c8800f 0x156207fc10110f5) (w 0x4044a741138202 0x5d6080870c82cf 0x2a0bcc101081d 0x4044ed400b8202)) (q (w 0x2be08080ae8333 0xa209dc1010275 0x40408d40298202 0x68608081cc8237) (w 0x15a068c10101a1 0x4044e240578202 0x7be08084cc839b 0x62025c1010095)))))))) (q (q (q (q (q (w 0x29c2d0410183e2 0x33c09288b283ef 0x98c040423b845e 0x198c0fb866304ce) (w 0x5460b5815083ef 0x59a09ac13503ed 0x7de137837b1132 0x193a09ac1350c41)) (q (w 0x7940eb403b8076 0x24ac304800a83cb 0x1c8a128c1590ec2 0x52410541e783ce) (w 0x7ae0a481ea8417 0x109202bc1e700ad 0x52404e41e7837a 0x9860a482b0813b))) (q (q (w 0x173a0cec19d0d15 0x18c432d8205031a 0x98e14184dd0b62 0x632133c2050529) (w 0x984318418d840a 0x30c2d88221044e 0x98e32d82630c8a 0x196c102819d04d5)) (q (w 0x16c413181c70c62 0x5240c8419d8292 0x63e0a4818e8323 0x94a0c9c1490325) (w 0x5240df42538292 0x7e60a481f8837f 0x7d212dc14904b5 0x5240fd41f58292)))) (q (q (q (w 0x98e09a879083f7 0x9da135c1490fa5 0x52413c426f8292 0x9d60a4827c84e3) (w 0x13ba13bc1350e75 0x4d423e4279826a 0xa0e0a4840c84fb 0xa22142c1490509)) (q (w 0x4d445f42898292 0x52430b42958292 0x2860a480a0853f 0xaba149c1490525) (w 0x52407742af8292 0x660a4801881df 0xd2027c149009d 0x52405840358292))) (q (q (w 0xde0a480368163 0x502054c1490151 0x52404541418292 0x27e0a4809e8117) (w 0x609a81490001 0x36a09ac14902d1 0x52408240db8292 0x2060a48080820b)) (q (w 0xa320b4c149058d 0x524022428d8292 0xac60a482ba808b 0x41a02fc14900bd) (w 0x52408041078292 0xee0a4803a8203 0x25120a4c09d09b9 0x24a406642bb9352))))) (q (q (q (q (w 0x16e02d8250819b 0x14a13bc27d04ed 0x147c13a42c78f52 0x3640cd42cb92ee) (w 0x52e156814a81b3 0x10e10a8043042d 0xa320cdc27d0901 0x4c431842178002)) (q (w 0xa3608581fa8263 0x2042156c0c10539 0x136a167c1a30846 0x121c13c42d1833a) (w 0x5400b828484f3 0x5e4958052802b 0x982169c76100a5 0xabc02942d7845e))) (q (q (w 0x9461288052855f 0x14a07dc16901f5 0x954092412f825e 0x3f60dd80fc824b) (w 0x9c43c981310411 0x27426e823a8263 0x17a0b4c27109a6 0x5ec0c8405f8782)) (q (w 0x51410a417b8326 0x11602282b68327 0x6ee0a283e707a1 0x8441e888bd0069) (w 0x121c29b85570656 0x9bc3ba82290456 0x49c08f82ca806b 0xe5c01b8019006a)))) (q (q (q (w 0x84614d85908413 0x94a0e1c1c308d5 0x12a0dac203036a 0x27b43e1898b02e6) (w 0x1a8c0b486bc8097 0x8ee12486b682e7 0xc4c42588bb08c9 0x94e2178433086a)) (q (w 0xa6e36082d70b61 0xade0e881c904c5 0x7a2000c00109a9 0x32600480c9057e) (w 0x14a000c00112b1 0x9fc2d342bf9032 0x3e4077427f8b26 0xb8e053859c81f3))) (q (q (w 0xa41ca83c30265 0x14a172c30b0dca 0x1d4029415982b2 0x1c6038805280eb) (w 0x14a03cc18300f1 0x6f4029419f833e 0x5860c18160837b 0x14a03bc07700a5)) (w 0x60c0e04197832e 0xb9e3f380528383 0x14a08bc11700a5 0x2e98fc6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,270913261951396899402534614981561110813514900795867170),(3,98967590600839),(5,810744151738220686),(6,98967590600851),(7,80273610948624),(9,442414),(10,517972787932028935),(11,842268248410013742),(12,4362534960),(13,563012080190840849),(14,86),(15,104576695600647841765367834),(16,139104395567159),(18,114363102060679),(19,96768768688296),(20,1085487920679870664),(21,14161666199),(24,35738087718936),(25,1135035756072116315),(26,4036603680097959908329012669650698692985159714),(27,4362567736),(28,103367400792108542871592982),(29,1053962173397073946),(30,16980476117),(32,109415830383344830013505578),(33,1414163272303001611),(34,70730204155676696490369066),(35,120410416209984),(36,139104395919438),(37,9335137998015013798062),(38,15839617194),(39,463919145969901590),(41,1425454),(42,129205166882955),(43,9335137998015014060238),(44,70730204160226479834251398),(45,8670866033785418399882),(46,119851062878235),(47,421967084667289578646179748031015021772834),(48,1053970420540760265),(50,76473302833720013427794067),(51,1053962164874248206),(52,56079455559735),(53,15772016779),(54,128650645602354),(55,113812004266123),(56,9597673518),(58,113809051148334),(59,13892706350),(60,927820147581829167),(61,114),(62,121509928026254),(63,770184260119650354),(64,47834259308566),(65,517946396431958042),(67,139101979762861),(69,62126769504303),(70,846779544618819726),(73,103366643761299),(74,120960977551507),(76,12323479003402921959438),(77,11142342363015744405542),(78,413),(79,8634058074994229567538),(80,4362567728),(82,5838995479),(84,11437373171306787553299),(87,1139543212648136782),(88,62126769537041),(89,103367400738063147178860569),(90,16174973137),(91,1540279456911474767),(93,856725237389638826925274611738),(94,1085497817961980074),(95,12550791307),(96,16912957501),(100,15772377227),(102,8670987630975357657242),(103,1441220604597854264),(104,1085466478256726191),(105,13651644576718465384498),(106,111225787599529898595065903),(107,8634071641874446803144),(108,76171182131347187582714022),(109,113252919271466),(110,16980353224),(112,1777868),(113,1139540462795325640),(118,503638508409663170661393010583121042931746),(119,517964540790104090),(120,94018043199622),(121,98416089710726),(122,68723839295536),(123,3506223),(124,1032518461565258786913173037082),(125,103371201285271682865094678),(126,132503701938349),(127,9335133493865228107976),(128,292764215570391063),(130,4612203994514123972650),(131,1080966169043075119),(132,130307833077937),(134,68723839311888),(137,98968060395688),(138,792729753094529159),(139,113813011087406),(140,11275657350),(141,1085495068377948360),(144,1612345298024603689),(146,52174531574135881825906638357912756270),(149,9298240006267967332527),(150,132506923425997),(151,132505111175214),(152,8855491117552640090224),(153,9298244509318241820880),(154,83016886444082),(155,14161445043),(156,1139542662825083061),(157,1058462474557309063),(160,64473683330876377718920003313610309666),(164,321),(165,13355924648407215857675),(166,113813212414094),(167,262473513392659557448776220682),(168,2150183024433192946639856491315210),(169,139100771705005),(170,1080925487582617655),(171,842269349062525062),(172,129205167022126),(173,940939013525403965817992249403),(174,1666460519617790002),(175,33801217365466830882112354177482867187114928603170),(176,1053936882281431087),(177,8117540287063797440660),(178,113809789468807),(179,132505916866772),(180,309519770349819128640803627054),(184,62126769446936),(185,623992506203507668607664840750),(186,121510733422799),(187,463901001343385614),(188,14832853192),(189,747788327911460495553596801038),(190,16174882992),(191,1441214007528095791),(192,11142297321521979711530),(196,6369444173129812637842476311650351),(197,11806479219254303776797),(198,11806208973589176360985),(199,1360113478899417102),(200,1360113478899384334),(201,11585037196439035723821),(202,139104060244156),(203,97318255845422),(204,98967926169768),(205,247603725516224686323537100806),(206,16107331696),(207,96768164479022),(208,15772360911),(214,1504317179809054790),(215,8634058125026035581062),(217,11807051246225968267311),(218,1441214007528054825),(221,13356005718149585920045),(222,132503030800430),(223,175926223011888),(224,16107577391),(225,76473192157763569783898250),(229,139102919475354),(230,120960776306895),(233,1504317188130594886),(235,12081062034),(237,7343088965789655503642497999257626),(240,12323506025001357271054),(241,138551150141612),(242,139102986330258),(243,1085495067505189033),(244,120410080493714),(245,432),(246,119852807692343),(247,8670987648569691291822),(249,12765664862997775466522),(250,1396146674501828646),(251,1139543212648259785),(252,1396146674501730326),(253,1396146124410372118),(260,492749472668207996622304618872361433104418),(261,428),(262,1053944575104409658),(263,1053962173465092266),(264,76166901784072026692378666),(265,91277847448039477437923375),(266,1414163272303001642),(267,20605366676720917908702815054700265506),(268,940939013525403961419945697309),(269,114912857038895),(281,837705268711596087),(285,9297618416049693540394),(287,2515266397298923014271456770277404),(290,24832065637),(292,562985691509047338),(293,111834271908543685496029200),(294,111834272372427641254723600),(295,9298240006267967348906),(296,1058448727105191982),(297,7505118023555179703296150748282930),(299,8670987648019867975723),(300,11806479192865622130736),(301,175926223011896),(302,1711436585126035516),(303,1711436585663037500),(304,35738154885145),(305,264949393471234821048244518918),(306,70730204160225930347110542),(307,11806208971389616201745),(308,1657386792259289136),(309,1441220604597829661),(311,420),(312,416),(314,424),(315,247613398103517339262421909510),(316,247613398103517349159771635746),(318,1751918947952836614),(319,940939013525822806082506416152),(321,563012083009781840),(322,517972787932479526),(324,63779392733266),(326,1396207697397170198),(327,481918149437308975),(329,26391433527334),(330,411077715827796721407849408258558233034758),(332,463901001410535438),(333,9298239938637196648503),(334,517946946456313882),(335,4612194984014454849553),(336,35737886384145),(338,8892384605701469175984),(342,9297996745906183397402),(343,11806758473767282212910),(344,8633913959253377761318),(346,129207314784410),(347,2332742053813524032056022133964806),(349,8633913992795529773191),(350,108207494769468566795665455),(351,114363102478382),(352,1053906092197150779),(353,13208922662317742096431),(354,120906233110587044828446770),(355,8633913987295756763182),(357,517972787999858726),(358,3991985854153201052113576856492454261295464482),(359,129756331122735),(360,131950657454192),(361,1058448728111824942),(363,562985691509088281),(364,9298244509318241452204),(365,71032730817083462227730600),(366,9298244509317235081419),(369,837717363339485207),(370,1135039612953780431),(371,8633913987296629211182),(372,93469830922286),(405,112443752373284640605503538),(412,995415378242396298),(417,1540278906820018198),(450,138553297944777),(462,1621357445551554600),(471,128650578780224),(494,71335294263840300300902575),(501,1139543212648112304),(511,9335151511563211866284),(555,129207784521837),(560,127558181429432),(567,1135020361030049853),(580,80273610948632),(584,3547451),(588,9298244509318241558704),(591,1139544862318362829),(592,14794739135668052885538),(596,1058448728716075162),(605,3547439),(606,1135009922515615898),(607,3154436112),(608,563012080190840879),(609,1085463728806281351),(612,3547447),(618,13208332681418425950255),(619,96723363286691964153946159),(623,131948911910951),(626,3547457),(635,3514703),(641,3514711),(647,3514715),(685,3449191),(688,1139543211574493391),(692,8634062630277010899082),(732,120410617757883),(764,1053958323832209555),(772,102816485294234),(775,1058449279075868826),(778,13825007680),(874,62126769537071),(880,70730204160225930346872970),(882,132505849766095),(890,121504357105728),(892,914289004512919580),(893,1139543212648317130),(904,132506990543049),(906,3481903),(912,119859250946183),(919,128104917229738),(922,113811198787734),(945,102261427019837),(954,3449203),(958,119852807610407),(963,102816753819802),(981,114363102445743),(982,14698537099),(983,120960977617083),(987,227),(988,129207784136843),(993,1139543212648317098),(997,1058448728581857422),(1002,73752592536779443454509202),(1004,3481963),(1013,657603620183785518),(1014,3416427),(1018,132505044328583),(1021,111829881547431942942285874),(1023,132505916866767),(1025,13356005721448725102666),(1029,15772377293),(1031,8633918497494601515146),(1032,16106528815),(1037,1139539913509298381),(1040,102814740168758),(1041,16443138194),(1046,98967590600728),(1049,132505044336775),(1050,114363102478536),(1052,8670987648019868237962),(1058,11806425149669825175577),(1059,846779546028318867),(1072,103366643843242),(1094,1085496717980950733),(1095,13318999609771288756258),(1096,76473192009122789901680778),(1099,102815746965650),(1106,8634062628074497917066),(1107,8634067138824843673804),(1114,1139539913106481325),(1115,139102986395829),(1121,102816082509963),(1126,127557845844085),(1131,9298244509318241714379),(1148,11437499272096421175334),(1151,120410684416142),(1161,98967590600768),(1163,806229005225246854),(1164,102814740168768),(1182,71032730812578761746538634),(1186,8633913992795529773222),(1188,8634058125027579388042),(1190,139104060137653),(1192,1139544862318485692),(1196,13355929156955920621615),(1199,11437499272096421175318),(1204,8634058125027780444298),(1205,1135039612953428137),(1206,6936818041062713122950),(1211,13208386729564038815782),(1215,9335137990317962666160),(1217,70730204160226477888061574),(1220,100949475365900790123339790),(1222,936862533691826311),(1230,14564319434),(1233,1139513522210095258),(1246,59485224696296469153607600217912557602),(1252,932341891634348167),(1254,4362543120),(1255,1134975280180830263),(1257,113253993013263),(1263,108203104088588605979025455),(1268,1080966725309087856),(1272,109412029908202684592807978),(1278,932341339932147846),(1283,76171219020328988810018988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14a175c1830bf1 0x230c02942ef9292 0xbde0c1889085e3 0x14a17ec93d00a5) (w 0x1cd402942ff92da 0xc1e3d580528607 0x14a184c98d00a5 0xaec02941af835e)) (q (w 0xc3642380528577 0x7ba187c3dd00a5 0x60c02541ef8306 0x60e0c1880e8097) (w 0x14a188c72f00a5 0x183c029400b8016 0xc5e2548052862b 0x14a18cc6e100a5))) (q (q (w 0x9c02940cd819a 0xc762618052804f 0x14a08ac11500a5 0x11c02943218f96) (w 0x3460688052808f 0x14a02dc05b00a5 0x1bc029420f841e 0x4ae095805280df)) (q (w 0x14a192c9c900a5 0x2f4029415382a6 0x9961328052817b 0x14a0abc15700a5) (w 0x1ac02940fd81fa 0xca64fe805280d7 0x14a05fc0bf00a5 0x79c029432d928a)))) (q (q (q (w 0x14e06c805283cf 0x67a06cc077033d 0x23e400c810b0346 0x282197c1eb0992) (w 0x29400e4331844e 0x42c17181f88667 0x132400c81a3033e 0x554197419f83d6)) (q (w 0x3a4055829485c7 0x43c0c081fb0152 0x60401f8150852b 0xfe2ee86410532) (w 0x8ac14a85ef01d9 0x22c0ee803f039e 0x13740d586d5036a 0x7ac26484bb013a))) (q (q (w 0x10ba045c26f0eea 0x9f2076c3a5073e 0x23e20a8c0a90156 0x19420aac4df02aa) (w 0x18dc023805d01f2 0x1dc0cf40f984e2 0x67e00e80f90466 0x23e40d1810b01b1)) (q (w 0x3660f584c90032 0xc610281250061 0x12440e780ed01b2 0x67c137877503d6) (w 0x3661e5801d01f2 0xd8a07cc0a512bd 0xd14189839503a6 0x13c04086510dea))))) (q (q (q (q (w 0x3e42cf80a50166 0x195c326801d0c2a 0x7ac26484510c6e 0x364105850309ee) (w 0x640dc857e809f 0x36632280b38466 0x29c2ba40f9809e 0x132400c895f0372)) (q (w 0x12441e5803103d6 0x1dd40e780ed03d6 0x1c4171403184de 0x3e4018806b05a2) (w 0xc603d804f003a 0x1b540da81ff007d 0x18dc32281070356 0x12ec04e84dd0c7e))) (q (q (w 0xccc0fd403f83d6 0x1324027c657021e 0x7207cc1cf03d6 0x9bc3ba80ed0116) (w 0xfc0e780f902aa 0x7ac26484510796 0x1642018c07b0062 0x135a045c0190372)) (q (w 0x49604e84dd0982 0x8520aac15b0ca1 0x42c029813f0182 0x18dc0e780a503f6) (w 0x7ac248801d0992 0x1672029c0310f6e 0x67e060815b84c2 0x22a06cc0d900a5)))) (q (q (q (w 0x3b40b486c1139e 0x3640e7826f0eea 0x14e02980310796 0x2a4055804304f9) (w 0x8bc067814103f6 0x1b042fb84df003a 0x12ec04e84dd024a 0x3b40f584910992)) (q (w 0x9bc3ba803f039e 0xf2c01f81cf009e 0x14c0f584c90062 0xfe1de82788063) (w 0x2ba018c03100f5 0x23e2027c2df1036 0x132435b810f139e 0xc3c211405383d6))) (q (q (w 0x22e1f883050566 0x2a612f80bd1199 0x5f2029c0530cbd 0xc2c097802905b6) (w 0x9439081648053 0xa418383850516 0x1ffc057830b0f6e 0xc416f808b01c2)) (q (w 0x3040ad86368053 0x17416b827e8117 0xa742af84910a1e 0x14c04e81eb0416) (w 0x13c0f780c10116 0x1ec01880290f6e 0x89c21f89508053 0xfac10a81bd0332)))))) (q (q (q (q (q (w 0xfbc3e180e3027e 0x5b4054404f911a 0x85409f814f07b6 0x1c4202ec3cb0086) (w 0x1bec07182a3035a 0x7ea054c88d07de 0x15a055c14102a2 0x80402e404f809e)) (q (w 0x3044af81fd040e 0x202c070859f014a 0x132404e855f0ca6 0x1244027865f003a) (w 0x1edc31b81cf03d6 0x197c0aa80310052 0x157c248850f009e 0x73c04e81eb0416))) (q (q (w 0x1edc01480310c6e 0x2a6054805680bb 0x67a05ec0c104c1 0x18e400e82810152) (w 0x1edc01480310c82 0x2a610584f700ba 0x5a405ec0bd0b69 0x2a40e780ed009e)) (q (w 0x7ac13784910eea 0xc43db80290796 0x12c045402980ba 0x13e01487b70062) (w 0x10c07481850155 0x8bc07a8249019e 0x3b407c801d00a6 0x12443ba804f039e)))) (q (q (q (w 0x9bc26e84bb0992 0xa4025809d03d6 0xa603d80310f6e 0x17a018c1b90031) (w 0x8ac114811f01ce 0x132401b801911f2 0x9bc3ba80ed03d6 0xae40f44043839e)) (q (w 0x12440c482588097 0x13e11784e50992 0x94a029c0c50605 0x8b41af86f9072e) (w 0xbc14e81170ec6 0x14c18183290172 0xb1c08581fb0146 0x13241a780470f5a))) (q (q (w 0xa4137877503d6 0x14e03b82df039e 0x2e4181802d00b1 0x83c09f82650106) (w 0x14e014807700a6 0xe5c02cc0690085 0x9bc3ba815c80bb 0x6c4114819a80bf)) (q (w 0xdc0738111010a 0x132447c895f0032 0x1dd40e780ed03d6 0x27426e81b504de) (w 0x20e05c82ac80d3 0xc0c16380a30519 0x22e01480770f5a 0x2a632280b30c6d))))) (q (q (q (q (w 0x1742d7818d0b99 0x13741bd8253075e 0xa41378775013a 0x22a02ec0a9039e) (w 0x73c0f584c90106 0xfa041c05d0152 0xa7c1538283036e 0x200c21c84370602)) (q (w 0xebc16085810376 0x197c32d864d0cb2 0x9c43f685df0cae 0x1adc00d8588807f) (w 0x52c10280688037 0x9c43f6867f0b6a 0x9bc3ba83970866 0x5c407a408b839e))) (q (q (w 0x5cc00d808b05ae 0x73c0768083007e 0xa402e826f0eea 0x20c01f829b0152) (w 0x2a40e780ed00ba 0x6e014826f0eea 0x2a201fc7fb0039 0xfc32c405380a6)) (q (w 0x9bc3ba86570ca2 0x83c03f80bc807f 0x6c0148053007e 0x57201fc0a9039e) (w 0x14e1378775039e 0x7401c80a70b5d 0x140c33c86b10d2e 0x1a202ec0290416)))) (q (q (q (w 0x34c3fd814b03da 0x1dd41cb8433003a 0x73c13887ed04de 0xfc029805d00b2) (w 0x4c4014801b0152 0x92a00dc0290036 0xfe04c81e10602 0xc7c09181110335)) (q (w 0x10cc21c82850766 0xb0430a81bb0296 0x197c3268659075e 0x1fb42ad85df0cae) (w 0x1dd40e780ed04e2 0x744162405384de 0x5402cc2630942 0x7fc0bd809b02d6))) (q (q (w 0x41c08783bf02fe 0xaf432186370c8a 0x177431f8641041a 0x7ac25d809d09ba) (w 0xa413787750ab6 0x10244ac405d8036 0x19641d782c30426 0x16ba034c6570cb6)) (q (w 0x1ae4422807f8052 0x174034809d09ba 0x156c13887ed0036 0xa40f584bb04de) (w 0x84c12a88f88107 0x22e0e7828f021e 0x1a4041828f0ec6 0x132425d805d039e))))))) (q (q (q (q (q (q (w 0x1fb4137855b03d6 0x114400d802904e2 0x12ec034863680bb 0x1fb4137855b03d6) (w 0x1a600d802904e2 0xbec03182f30c71 0x5ec13d82a305c2 0x43c26a880301aa)) (q (w 0x83432186450c92 0x12ec04e853b0c82 0x1fb4137855b03d6 0x1a400d802904e2) (w 0x49435c408380ba 0x174034801b0052 0x22c11d409b8106 0x26c054c1cf028e))) (q (q (w 0x6c034805d0106 0x1ec0f584bb0992 0x194410c85be8037 0x8c410a4047808e) (w 0xb9c181405d828a 0x68c196406980ee 0x72411f40838216 0x2ae447839c8137)) (q (w 0xac44bb811d0522 0xcb415d810b0232 0x6411c82350346 0x17740108405006e) (w 0x190431b86430c7e 0xa403d826f0ab6 0x16f431b82330036 0x5bc0d3809a8167)))) (q (q (q (w 0x132401b801903ea 0x6940c0409b83d6 0x8d416640bd8286 0x57c01b80190136) (w 0x114400d8405041a 0x156c087863f0bba 0x12ec05e826f0eea 0x190c31b864103d6)) (q (w 0x26e059807b0052 0x76413e85510655 0x6f432689130296 0x28c042832d00d2) (w 0x23e44af810b0222 0x7ac264802108a2 0x19642ef82710fda 0x1dd40e784330052))) (q (q (w 0x1282034c01b04de 0x484195855300ba 0xebc2df806903be 0x177c32c806d0cae) (w 0x7ac24884510052 0x1dd40e780ed0ab6 0x57a02ec09b04de 0x20c00c40698326)) (q (w 0x1324010802911f2 0x1fa010c01b03d6 0xd4034407f840a 0x156c0f58491072e) (w 0x73c07682710fda 0xd6101826f0eea 0x6c22884050b5a 0x1fc2ca8021040a))))) (q (q (q (q (w 0x26c02e8021040a 0x43c000402180f6 0x196432b83af028e 0x9c43f6855b0bbe) (w 0x9bc3ba81cf01da 0xa8408785888003 0x40f584c911f2 0xa4228809b0042)) (q (w 0x12ec04585ae80bb 0x1a610281eb0992 0x402e82050b5a 0x8404d84510052) (w 0x46c24f402180f6 0xd435b405d84da 0x25ac01340358bfe 0x3d412481a3027e))) (q (q (w 0x17fc1044027806a 0x27426e80cf0086 0x73c07682710fda 0x5cc013826f0eea) (w 0x6411b82cc804f 0x156c04e84dd04b6 0x80c4de403584de 0x43c05e803503fe)) (q (w 0x18dc10686410c92 0x10142ee863f0c86 0x156c0f584bb0036 0xd6014802104de) (w 0x4147845312b1 0x1fb432c806d075e 0x13a000c1cf04e2 0x2a435e86b100d2)))) (q (q (q (w 0x72000c0350002 0x196432f804700a6 0x124404e855f0c6e 0x84105850f03d6) (w 0x840cf40358052 0x73c0134043806a 0xa401084050086 0x200dc0350036)) (q (w 0x840f584c90976 0x603d801b0052 0x260c18c401b8026 0xb7c09680ae8043) (w 0xa646b82f4804f 0x168c2d380390b59 0x82c28180fa806b 0x2840d4857c8073))) (q (q (w 0x187c30e85bb045a 0x792000c01b0002 0x6e000889706be 0x6c049809700c9) (w 0x208c1ff401b8002 0xbc409b85688087 0x11e0008609044a 0x2027c1d50001)) (q (w 0x56400040538482 0x1a6065800080cb 0x2036c0c70001 0x87c000407f8186) (w 0x21611180008107 0x2045c2210001 0x90c000409b844a 0x2be10e80008153)))))) (q (q (q (q (q (w 0x2059c7870001 0x22d400040bd85d6 0x30e45b80008183 0x2062c8210001) (w 0xbc400040938126 0x32e17b8000818f 0x2067c9190001 0x5c00040d585fa)) (q (w 0x3664a68000802f 0x2073c2ff0001 0xc3400040e99346 0x3d6157800081db) (w 0x207cc4bd0001 0x60c00040fb93d2 0x42e4308000820f 0x2088c3150001))) (q (q (w 0x1ebc0004117862e 0x33606680008233 0x208dc2d30001 0x21c000405580aa) (w 0x4762dc8000810f 0x208fc3210001 0x225c000408d811a 0x16e02d80008243)) (q (w 0x2037c06f0001 0x54c00041238256 0x4ae3048000824b 0x2096c1570001) (w 0x2fc00040fd81fa 0x61288000817f 0x15f2005c2e90015 0x2c630f86310162)))) (q (q (q (w 0x79a098c0170015 0x2c1b6831105da 0x26c04b80d1001a 0x3f409080470256) (w 0x25416a88a68017 0x6f41e2897f0842 0x11e04580e9001a 0x1d4192802f0631)) (q (w 0x189c4f8862280eb 0x1ee406a40958c5a 0x24c0218082826f 0x4dc06380d48087) (w 0x71c04540938f6e 0x3405480ec81ab 0xafc06b81c2801b 0x652054c07712d2))) (q (q (w 0x1d44b480a90212 0x82054c0770042 0xc0c00082ef005a 0x24c000c07700de) (w 0x19e033864c8043 0xf8407780450d2d 0x11606180d906de 0x59a037c12b0261)) (q (w 0x1962049c0b5140e 0x41434b40418082 0x2d634c86950d3a 0x16ec31a823d037d) (w 0x25431740d98c3e 0x3b60a480d8812b 0x42617286e50ac1 0x17206ac22701a9))))) (q (q (q (q (w 0x1760708449088e 0x18606b80610265 0x1843ff82dd1339 0x1edc09140618616) (w 0x1f418581c50182 0x16c08d811f060e 0x6c0f1405b80ee 0x8406681170222)) (q (w 0x1943db83df009a 0x1a402d81368037 0x6e03587b70036 0x39c12380b308c1) (w 0x5e41838309052e 0x5c08c81cb02ea 0x1dc00083030056 0x19344c485808003))) (q (q (w 0x9840b840178cae 0x89c00b8021837e 0x23fc0ce808b00c6 0x15a44528013012e) (w 0x139410584f7018e 0x6c000801d03d6 0xb6422480928057 0x23fc1918047032e)) (q (w 0x3f400588a5012e 0x400d80bf0ad2 0x35409a400b8056 0x28c01a820504c2) (w 0x254020807101ca 0x74090813f025a 0x9d43ec820b0a06 0xae00d80010016)))) (q (q (q (w 0x2c4130813f0081 0x23c11380350136 0x140c072808d0146 0x11e13a87d90416) (w 0x4fc11380210129 0x7ac272809b0116 0x34a010c2750fb2 0x5c01081c7007e)) (q (w 0xac0ce804700c6 0x9bc3ba820b09ee 0x74000801b0016 0x984020401780f6) (w 0x28c113813f006a 0x140c072808d00de 0x8613a87d90416 0x4bc006804f01d1))) (q (q (w 0x174024809905f6 0x3600d820b09ee 0x16b42d781f10595 0x98412d83bb006a) (w 0x22c0cb82270932 0x139410585030136 0x3444b5403583d6 0x3401a804f0226)) (q (w 0x4c010806300ce 0x2c000801d0056 0x5c07e801b00f6 0x11bc13085a28003) (w 0x40414285ac8017 0x20401980a5014e 0x18405a831b01de 0x4fc05781a30152)))))))) (q (q (q (q (q (q (w 0x1ec009827b00ea 0x7417781af041e 0x6c034806d0172 0xc6c144400d8002) (w 0x19dc3388679072e 0x161c0f680308027 0xd1c13b40178d32 0xb2415585af0692)) (q (w 0x3bc0f981db016e 0x74400980170636 0x4421a809f01d6 0x4fc057812d07fe) (w 0x9d43ec850300fe 0xec105850f0176 0x9bc3ba82450172 0x400d800d00d2))) (q (q (w 0x452008c125003a 0x6fc41684890346 0x10c113805304c2 0x49400881eb09ca) (w 0x143c05d807f00da 0x1a405c803b0416 0x74000801b001a 0x7cc15480328023)) (q (w 0x7b4135401381de 0x4c00bc69d0b8a 0x1394105850f0016 0x7b407a400b83d6) (w 0x1141b7813f01de 0x1fac18e80070186 0x2c092801101be 0x2e400e80bb0076)))) (q (q (q (w 0x82c287807f00da 0x1a400681eb09ca 0x603d801b0002 0x3632f801f0ca1) (w 0x4630f80a503f5 0x4e0e481ff03e9 0x6e0e3813f0135 0xefc0fd8287056d)) (q (w 0xb0c0878105050a 0x195c329865f0cb2 0x860e38106803f 0x5dc09381430155) (w 0x43c149402b8532 0x9d438a818e8063 0xd6127810a8067 0xa1201fc0630065))) (q (q (w 0x4a402c4041842e 0x1dd400a81870032 0x50c137855b13be 0x132408780130082) (w 0x6ac015401583d6 0x12ec00980150322 0x277c14881eb0992 0x43c142826f0ab6)) (q (w 0x5602981388027 0x122200cc0f10241 0x31406780fb108a 0x245a015c07f00da) (w 0xfa020c00100f2 0x89c042808d027e 0x75c0818160807f 0x41a021c1070242))))) (q (q (q (q (w 0x282022c0010082 0x62c2c9403f807e 0x6cc10285b50b62 0x6602a8018808f) (w 0x189a026c1770cad 0x6a4198404f802e 0x71c0d4824c80a7 0x9bc3ba8107007e)) (q (w 0x16541cb801280b3 0x4e2d485af0b5a 0x14602180510241 0x19fa02dc07911fd) (w 0x274a030c65f0422 0xf5c1678033007e 0x10404d8391027e 0x6402d811d0232))) (q (q (w 0x2042019c0c90002 0x16e3db80db00ae 0x58c0b340638002 0xce422b825c80cb) (w 0xd14408806506de 0x157c3db803901b6 0x22404880a3013a 0x18c07c800100c2)) (q (w 0x23404d8227027e 0x7403c804101ca 0xcc000801900aa 0xd41f981e28067) (w 0x4ac04d810b07b6 0xc400d8010806b 0xfc30f8657021e 0x7ac26480271022)))) (q (q (q (w 0x195a008c01d0002 0x139406c803f0062 0xf5c41a401b83d6 0x20440d182cf02fa) (w 0x6c018c0010436 0x443db8035027e 0x4601980190002 0x164200cc4bf03f1)) (q (w 0x6e1508037021a 0xce408804701b1 0x44056805101c9 0x2402240358002) (w 0x17a01bc011006a 0x32c0e3801d00b2 0x405e81cb0012 0x67201cc0350022))) (q (q (w 0x13240008109003e 0x187c137855b03d6 0x7c010805e803f 0x740048001014a) (w 0xcc0848058803f 0x2401b8001003e 0x7ac2728039006a 0x36a004c01d0022)) (q (w 0xad407140119022 0x7e02b81f707de 0x36c00d81a91399 0x187c4e9804c8043) (w 0x4400f80218042 0x48409f87b70002 0x195a008c009000a 0xd0c01e83b10066)))))) (q (q (q (q (w 0x137c3be82690636 0xa4c28184e50a76 0xf5c10581eb013a 0x9417c82fb0616) (w 0x12c01880a3005a 0x4403981650276 0x140008121027e 0x4021801d0012)) (q (w 0xe00480050006 0x3c400780530105 0x16a002c0cf01e6 0x82004c7b704ae) (w 0x243db8839027e 0xc034806d0002 0x3600685be8013 0x99c10280a70031))) (q (q (w 0x114400e80bb0026 0xec0f584c909ca 0x1a400480f70a1e 0x3e00080030172) (w 0x6a4076800b0039 0xec007801b139a 0x400480690172 0x30c3ea40098006)) (q (w 0xac09d8381087a 0x37c19381eb09ca 0x1fc00080270342 0x2e004800300d2) (w 0x1603f806d0009 0xbc22584490279 0x5340e680070046 0x37407f8273010e)))) (q (q (q (w 0x1b400a81c112d2 0x2c004800501be 0x1e000800300d2 0x2416f805d0091) (w 0xcc0064007800e 0x3dc0f5850f09ca 0x1a405c8001003a 0x1942005c0070006)) (q (w 0xdbc26e80ef009e 0x68400e87ff013a 0xc03480070172 0x5a006c0090016) (w 0x156c16180ed03e6 0xeec0d1850f09ca 0x7407b81eb04de 0x20cc01482a50546))) (q (w 0x400280730fea 0xc03480070172 0x34004800b0616 0xf6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h61 h76 h79 h80 h91 h95 h97 h111 h112 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2526951 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1397,Z2804,Z4016⟩,⟨(R Z377 u16 16),Z1763,Z3321,(R Z4114 u107 107)⟩,⟨(R u82 Z909 82),Z2021,Z3721,(R u82 Z909 82)⟩,⟨Z1126,(R u112 Z2367 112),(R (R Z3903 u72 72) u96 96),Z1126⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1496 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),(R Z4036 u91 91)⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1850,Z3491,(R Z4142 u115 115)⟩,⟨(R u18 Z972 18),Z2083,Z3791,(R u18 Z972 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),(R Z3926 u76 76),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),Z1533,(R u124 Z3007 124),(R Z4059 u115 115)⟩,⟨(R Z639 u15 15),(R Z1900 u97 97),Z3574,Z4164⟩,⟨Z1025,(R Z2195 u59 59),Z3830,Z1025⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z2673 u60 60),(R Z3949 u78 78),(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z1632 u16 16),Z3222,Z4079⟩,⟨(R u80 (R u79 Z755 79) 80),Z1971,Z3617,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1072,Z2320,Z3874,Z1072⟩,⟨(R u82 Z1316 82),Z2753,(R Z3988 u96 96),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1406,Z2872,Z4020⟩,⟨(R u65 Z434 65),Z1779,Z3331,(R Z4119 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2043,Z3735,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1135,(R u63 Z2396 63),(R (R Z3912 u72 72) u115 115),Z1135⟩⟩,⟨⟨(R u65 Z127 65),Z1501,Z2922,(R Z4042 u91 91)⟩,⟨Z528,Z1866,Z3498,Z4146⟩,⟨(R u18 Z985 18),Z2117,Z3803,(R u18 Z985 18)⟩,⟨Z1190,(R u98 (R u82 Z2583 82) 98),(R Z3932 u76 76),Z1190⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1557 63),(R u124 (R u123 Z3105 123) 124),Z4064⟩,⟨(R u79 Z659 79),(R u34 Z1910 34),Z3579,(R u79 Z659 79)⟩,⟨Z1039,Z2232,Z3837,Z1039⟩,⟨Z1239,(R Z2696 u115 115),(R Z3954 u78 78),Z1239⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1669 1) 34),(R (R Z3226 u125 125) u128 128),Z4095⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1984 u55 55),Z3632,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1077 18),(R (R Z2326 u111 111) u125 125),Z3881,(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),Z2767,(R Z3996 u107 107),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨Z88,Z1452,(R Z2882 u55 55),Z4027⟩,⟨(R u65 Z447 65),(R u34 Z1802 34),Z3339,Z4125⟩,⟨Z937,(R Z2060 u72 72),Z3741,Z937⟩,⟨(R Z1154 u55 55),(R u112 (R u80 Z2476 80) 112),(R Z3917 u72 72),(R Z1154 u55 55)⟩⟩,⟨⟨Z139,Z1508,(R (R Z2935 u59 59) u61 61),(R Z4046 u91 91)⟩,⟨Z574,Z1880,Z3524,(R Z4153 u115 115)⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3809,(R u82 Z1000 82)⟩,⟨Z1197,Z2604,(R Z3936 u76 76),Z1197⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1571 63),Z3177,(R Z4069 u96 96)⟩,⟨(R Z669 u78 78),(R u98 Z1932 98),Z3594,(R Z669 u78 78)⟩,⟨Z1048,Z2283,Z3842,Z1048⟩,⟨Z1251,(R (R Z2722 u55 55) u61 61),(R (R Z3958 u78 78) u121 121),Z1251⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1737 98),(R u63 Z3236 63),Z4104⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),Z3682,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1089 18),Z2336,Z3885,(R u18 Z1089 18)⟩,⟨Z1349,Z2782,(R Z4006 u115 115),Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1471 u61 61),Z2898,(R Z4031 u121 121)⟩,⟨Z459,(R u98 Z1836 98),Z3445,Z4129⟩,⟨(R (R Z967 u91 91) u115 115),Z2074,Z3784,(R (R Z967 u91 91) u115 115)⟩,⟨(R Z1176 u95 95),Z2511,(R Z3922 u76 76),(R Z1176 u95 95)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1514,Z2972,Z4053⟩,⟨Z618,Z1892,Z3540,Z4158⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3823,(R u82 Z1010 82)⟩,⟨Z1202,(R (R Z2620 u55 55) u59 59),(R Z3943 u78 78),Z1202⟩⟩,⟨⟨(R u65 Z239 65),Z1628,(R Z3201 u61 61),(R Z4074 u96 96)⟩,⟨(R Z695 u16 16),(R u98 Z1943 98),Z3606,(R Z695 u16 16)⟩,⟨Z1064,(R Z2300 u61 61),Z3854,Z1064⟩,⟨Z1288,(R (R Z2747 u119 119) u125 125),(R Z3983 u91 91),Z1288⟩⟩,⟨⟨(R Z349 u72 72),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3268 63),Z4109⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),Z3688,(R u82 Z901 82)⟩,⟨(R u82 Z1113 82),(R u112 Z2357 112),(R Z3899 u72 72),(R u82 Z1113 82)⟩,⟨(R Z1366 u59 59),Z2793,Z4010,(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1399,Z2805,(R Z4017 u91 91)⟩,⟨Z406,Z1764,Z3325,(R Z4116 u107 107)⟩,⟨(R u82 Z910 82),(R u112 Z2039 112),Z3722,(R u82 Z910 82)⟩,⟨Z1129,(R u112 Z2369 112),(R Z3906 u72 72),Z1129⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1497 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R Z4038 u91 91)⟩,⟨Z512,Z1852,Z3493,Z4143⟩,⟨(R u18 Z974 18),Z2097,Z3799,(R u18 Z974 18)⟩,⟨Z1182,(R u34 (R u18 Z2560 18) 34),(R Z3928 u76 76),Z1182⟩⟩,⟨⟨(R u1 Z211 1),Z1535,(R Z3016 u121 121),Z4060⟩,⟨(R u79 Z656 79),(R Z1901 u97 97),Z3575,(R Z4166 u121 121)⟩,⟨Z1027,(R Z2196 u59 59),Z3832,Z1027⟩,⟨(R (R Z1233 u72 72) u96 96),(R u124 Z2690 124),(R (R Z3950 u78 78) u107 107),(R (R Z1233 u72 72) u96 96)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1663 1) 34),Z3223,(R Z4081 u107 107)⟩,⟨(R u79 Z761 79),(R Z1979 u55 55),Z3618,(R u79 Z761 79)⟩,⟨Z1074,(R (R Z2323 u111 111) u125 125),Z3875,Z1074⟩,⟨(R u82 Z1319 82),Z2755,Z3993,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1411,Z2873,Z4022⟩,⟨(R u65 Z440 65),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3333,(R Z4120 u107 107)⟩,⟨Z917,(R u112 Z2045 112),Z3737,Z917⟩,⟨Z1141,(R u63 Z2399 63),(R Z3913 u72 72),Z1141⟩⟩,⟨⟨(R u65 Z128 65),Z1502,Z2932,(R Z4043 u91 91)⟩,⟨Z532,Z1867,Z3515,(R Z4147 u121 121)⟩,⟨Z995,(R u34 Z2125 34),Z3805,Z995⟩,⟨Z1191,(R u98 (R u82 Z2586 82) 98),(R Z3933 u76 76),Z1191⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z1560 63),(R u124 (R u123 Z3107 123) 124),(R Z4065 u96 96)⟩,⟨(R u79 Z660 79),(R u34 Z1911 34),Z3589,(R u79 Z660 79)⟩,⟨Z1043,(R u124 (R u112 Z2261 112) 124),Z3839,Z1043⟩,⟨Z1245,Z2700,(R (R Z3955 u78 78) u115 115),Z1245⟩⟩,⟨⟨(R u79 Z340 79),(R u34 (R Z1729 u2 2) 34),(R (R Z3227 u125 125) u128 128),(R Z4097 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1985,Z3635,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1081 18),(R Z2327 u125 125),Z3882,(R u18 Z1081 18)⟩,⟨(R u82 Z1331 82),Z2768,Z3997,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1464,(R Z2883 u55 55),(R Z4028 u115 115)⟩,⟨(R u65 Z449 65),(R u98 Z1826 98),Z3341,Z4126⟩,⟨Z940,Z2064,Z3756,Z940⟩,⟨(R Z1155 u55 55),(R u112 (R u80 Z2479 80) 112),(R (R Z3918 u76 76) u78 78),(R Z1155 u55 55)⟩⟩,⟨⟨Z146,Z1510,(R (R Z2938 u59 59) u61 61),(R (R Z4047 u91 91) u121 121)⟩,⟨Z575,Z1881,Z3536,(R Z4154 u115 115)⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3810,(R u82 Z1007 82)⟩,⟨Z1199,(R (R Z2615 u55 55) u59 59),(R (R Z3937 u76 76) u121 121),Z1199⟩⟩,⟨⟨(R u65 Z233 65),(R Z1574 u15 15),Z3195,(R Z4071 u96 96)⟩,⟨Z680,(R u98 Z1936 98),Z3595,Z680⟩,⟨Z1051,Z2294,Z3847,Z1051⟩,⟨Z1260,(R (R Z2724 u55 55) u61 61),(R Z3960 u78 78),Z1260⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1739 98),(R u63 Z3246 63),Z4106⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2006 u111 111),Z3683,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1103 82),Z2338,Z3886,(R u82 Z1103 82)⟩,⟨Z1352,Z2783,Z4007,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1473 u61 61),Z2901,Z4033⟩,⟨Z460,(R u98 Z1837 98),Z3451,(R Z4130 u121 121)⟩,⟨(R (R Z969 u91 91) u115 115),Z2076,Z3786,(R (R Z969 u91 91) u115 115)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2537 u97 97) u115 115),(R (R Z3923 u76 76) u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1515,(R Z2991 u60 60),(R Z4054 u107 107)⟩,⟨Z625,Z1893,Z3543,(R Z4159 u121 121)⟩,⟨(R u82 Z1011 82),Z2166,Z3826,(R u82 Z1011 82)⟩,⟨Z1212,Z2647,(R (R Z3944 u78 78) u91 91),Z1212⟩⟩,⟨⟨Z249,(R Z1629 u16 16),(R Z3202 u61 61),(R Z4075 u96 96)⟩,⟨(R Z697 u16 16),(R u98 Z1948 98),Z3613,(R Z697 u16 16)⟩,⟨Z1065,(R Z2302 u61 61),Z3861,Z1065⟩,⟨(R u18 Z1297 18),(R (R Z2748 u119 119) u125 125),(R Z3984 u91 91),(R u18 Z1297 18)⟩⟩,⟨⟨Z356,Z1746,(R u63 Z3273 63),Z4110⟩,⟨(R u82 Z903 82),Z2011,Z3716,(R u82 Z903 82)⟩,⟨(R u82 Z1114 82),(R u112 Z2358 112),(R Z3900 u72 72),(R u82 Z1114 82)⟩,⟨(R Z1367 u59 59),Z2794,(R Z4011 u121 121),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1400,Z2859,Z4018⟩,⟨(R u1 Z421 1),Z1765,Z3327,(R Z4117 u107 107)⟩,⟨(R u82 Z912 82),Z2040,Z3724,(R u82 Z912 82)⟩,⟨Z1130,(R Z2380 u78 78),(R (R Z3907 u72 72) u107 107),Z1130⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R (R Z4039 u91 91) u107 107)⟩,⟨Z516,Z1854,Z3495,Z4144⟩,⟨(R u18 Z981 18),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3800,(R u18 Z981 18)⟩,⟨Z1184,(R u34 (R u18 Z2561 18) 34),(R (R Z3929 u76 76) u107 107),Z1184⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1547 u78 78) u96 96),(R u124 (R u123 Z3099 123) 124),Z4061⟩,⟨(R u79 Z657 79),(R Z1903 u97 97),Z3577,(R u79 Z657 79)⟩,⟨Z1032,Z2223,Z3833,Z1032⟩,⟨(R (R Z1234 u72 72) u96 96),(R u124 Z2691 124),(R Z3951 u78 78),(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨Z304,(R u34 (R u1 Z1666 1) 34),(R (R Z3224 u125 125) u128 128),(R Z4091 u115 115)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1982 u55 55),Z3619,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1075,(R Z2324 u111 111),Z3879,Z1075⟩,⟨(R u82 Z1323 82),Z2761,Z3994,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2880 u55 55),(R Z4023 u107 107)⟩,⟨(R u65 Z443 65),(R (R (R Z1798 u97 97) u107 107) u115 115),Z3335,(R (R Z4121 u107 107) u121 121)⟩,⟨Z926,(R u112 Z2051 112),Z3738,Z926⟩,⟨(R Z1151 u55 55),(R u112 Z2472 112),(R Z3914 u72 72),(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1503,(R (R Z2933 u59 59) u61 61),(R (R Z4044 u91 91) u115 115)⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1868,Z3517,(R Z4148 u121 121)⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3806,(R u82 Z997 82)⟩,⟨Z1192,(R u98 (R u82 Z2587 82) 98),(R (R Z3934 u76 76) u115 115),Z1192⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z1562 63),(R u124 Z3111 124),(R Z4067 u96 96)⟩,⟨Z663,(R u34 Z1916 34),Z3591,Z663⟩,⟨Z1044,(R u124 (R u112 Z2266 112) 124),Z3840,Z1044⟩,⟨Z1247,Z2710,(R Z3956 u78 78),Z1247⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1735 98),(R Z3229 u128 128),Z4101⟩,⟨(R u18 (R u1 Z840 1) 18),Z1988,Z3639,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1083 18),(R (R Z2328 u111 111) u125 125),Z3883,(R u18 Z1083 18)⟩,⟨(R u82 Z1332 82),Z2779,Z3998,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1469 u61 61),(R Z2884 u55 55),Z4029⟩,⟨(R u65 Z450 65),(R u98 Z1827 98),Z3399,(R Z4127 u115 115)⟩,⟨Z949,Z2065,Z3763,Z949⟩,⟨Z1156,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3920 u76 76),Z1156⟩⟩,⟨⟨Z158,Z1512,Z2965,(R Z4049 u91 91)⟩,⟨(R Z588 u16 16),Z1886,Z3538,(R (R Z4155 u115 115) u121 121)⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3813,(R u82 Z1008 82)⟩,⟨Z1200,(R (R Z2616 u55 55) u59 59),(R Z3939 u76 76),Z1200⟩⟩,⟨⟨(R u65 Z237 65),Z1617,(R Z3199 u61 61),(R Z4072 u96 96)⟩,⟨(R Z693 u16 16),(R u98 Z1937 98),Z3596,(R Z693 u16 16)⟩,⟨Z1053,(R Z2297 u61 61),Z3848,Z1053⟩,⟨Z1267,(R (R Z2726 u55 55) u61 61),Z3981,Z1267⟩⟩,⟨⟨Z345,(R u98 Z1740 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4107⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),Z3684,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1107 82),Z2339,(R (R Z3895 u72 72) u76 76),(R u82 Z1107 82)⟩,⟨(R Z1363 u59 59),Z2787,Z4008,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1481,Z2904,(R Z4034 u91 91)⟩,⟨Z471,(R u98 Z1838 98),Z3458,Z4132⟩,⟨Z970,Z2077,Z3787,Z970⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z3924 u76 76),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),Z1516,(R u124 Z3003 124),Z4055⟩,⟨Z627,Z1894,Z3560,Z4161⟩,⟨Z1021,(R Z2191 u59 59),Z3827,Z1021⟩,⟨Z1215,Z2653,(R Z3945 u78 78),Z1215⟩⟩,⟨⟨Z261,(R Z1630 u16 16),Z3220,(R (R Z4076 u96 96) u121 121)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1955,Z3614,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1069,Z2307,Z3866,Z1069⟩,⟨(R u18 Z1299 18),(R (R Z2750 u119 119) u125 125),Z3985,(R u18 Z1299 18)⟩⟩,⟨⟨Z357,Z1751,Z3317,(R Z4111 u121 121)⟩,⟨(R u82 Z906 82),Z2015,Z3718,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),Z2361,(R (R Z3901 u72 72) u91 91),(R u82 Z1115 82)⟩,⟨Z1394,Z2799,(R Z4012 u121 121),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1402,Z2870,(R Z4019 u96 96)⟩,⟨(R u1 Z423 1),Z1766,Z3328,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u82 Z914 82),(R u112 Z2042 112),Z3733,(R u82 Z914 82)⟩,⟨Z1132,(R u63 Z2394 63),(R Z3908 u72 72),Z1132⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R Z2911 u128 128),(R Z4040 u91 91)⟩,⟨Z522,Z1855,Z3496,Z4145⟩,⟨(R u18 Z983 18),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3801,(R u18 Z983 18)⟩,⟨Z1187,(R u98 (R u82 Z2577 82) 98),(R Z3930 u76 76),Z1187⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1552 u78 78) u96 96),(R u124 (R u123 Z3100 123) 124),(R Z4062 u121 121)⟩,⟨(R u79 Z658 79),Z1905,Z3578,(R u79 Z658 79)⟩,⟨Z1038,Z2227,Z3835,Z1038⟩,⟨Z1235,(R u124 Z2693 124),(R Z3953 u78 78),Z1235⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1668 1) 34),(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1983 u55 55),Z3620,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,(R (R Z2325 u111 111) u125 125),Z3880,Z1076⟩,⟨(R u82 Z1325 82),Z2762,(R Z3995 u107 107),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1447,(R Z2881 u55 55),Z4024⟩,⟨(R u65 Z446 65),Z1799,Z3337,(R Z4123 u107 107)⟩,⟨Z935,(R u112 Z2054 112),Z3739,Z935⟩,⟨(R Z1153 u55 55),(R u112 (R u80 Z2474 80) 112),(R (R Z3915 u72 72) u121 121),(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1504,(R (R Z2934 u59 59) u61 61),(R Z4045 u91 91)⟩,⟨Z569,Z1872,Z3521,Z4152⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3808,(R u82 Z998 82)⟩,⟨Z1196,Z2598,(R Z3935 u76 76),Z1196⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1566 63),(R (R u124 Z3123 124) u128 128),(R (R Z4068 u96 96) u107 107)⟩,⟨Z664,(R u34 Z1922 34),Z3593,Z664⟩,⟨Z1046,Z2276,Z3841,Z1046⟩,⟨Z1248,(R (R Z2721 u55 55) u61 61),(R Z3957 u78 78),Z1248⟩⟩,⟨⟨Z342,(R u98 Z1736 98),(R u63 Z3235 63),(R Z4103 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,Z3641,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1087 18),Z2329,Z3884,(R u18 Z1087 18)⟩,⟨Z1343,Z2781,(R Z4005 u115 115),Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1470 u61 61),Z2897,Z4030⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z3439,Z4128⟩,⟨(R Z966 u115 115),Z2070,Z3765,(R Z966 u115 115)⟩,⟨Z1158,Z2499,(R Z3921 u76 76),Z1158⟩⟩,⟨⟨Z159,Z1513,Z2971,(R Z4050 u96 96)⟩,⟨(R Z590 u16 16),Z1887,Z3539,(R Z4157 u115 115)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3817,(R u82 Z1009 82)⟩,⟨Z1201,(R (R Z2619 u55 55) u59 59),(R Z3941 u78 78),Z1201⟩⟩,⟨⟨(R u65 Z238 65),(R Z1627 u16 16),(R Z3200 u61 61),(R (R Z4073 u96 96) u115 115)⟩,⟨(R Z694 u16 16),(R u98 Z1942 98),Z3602,(R Z694 u16 16)⟩,⟨Z1063,(R Z2299 u61 61),Z3849,Z1063⟩,⟨(R (R Z1285 u91 91) u121 121),Z2736,Z3982,(R (R Z1285 u91 91) u121 121)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1742 98),(R u63 Z3266 63),(R Z4108 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),Z3686,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1109 82),(R u112 Z2356 112),(R (R Z3896 u72 72) u78 78),(R u82 Z1109 82)⟩,⟨(R Z1364 u59 59),Z2788,Z4009,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1495 u95 95) u125 125),(R (R Z2906 u119 119) u128 128),(R (R Z4035 u91 91) u96 96)⟩,⟨Z472,(R u98 Z1839 98),Z3488,(R Z4141 u115 115)⟩,⟨(R u18 Z971 18),Z2080,Z3789,(R u18 Z971 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R (R Z3925 u76 76) u96 96),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),Z1525,(R u124 Z3004 124),Z4057⟩,⟨Z628,Z1898,Z3572,(R Z4162 u121 121)⟩,⟨Z1023,(R Z2193 u59 59),Z3829,Z1023⟩,⟨(R (R Z1229 u72 72) u96 96),Z2654,(R (R Z3946 u78 78) u96 96),(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z1631 u16 16),Z3221,(R Z4078 u96 96)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1958,Z3615,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1070,Z2311,Z3873,Z1070⟩,⟨(R u18 Z1303 18),(R (R Z2752 u119 119) u125 125),(R Z3987 u96 96),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z375 u16 16),Z1752,Z3318,Z4113⟩,⟨(R u82 Z907 82),Z2018,Z3719,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2363,(R Z3902 u72 72),(R u82 Z1120 82)⟩,⟨Z1395,Z2802,Z4015,Z1395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
