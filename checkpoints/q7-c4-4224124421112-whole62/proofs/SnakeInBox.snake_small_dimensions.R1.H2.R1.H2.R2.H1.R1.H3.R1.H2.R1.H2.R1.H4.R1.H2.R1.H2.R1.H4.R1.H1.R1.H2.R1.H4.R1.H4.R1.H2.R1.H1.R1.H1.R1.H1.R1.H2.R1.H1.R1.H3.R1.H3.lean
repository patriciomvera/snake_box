import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577744 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 66524279136309) (lf 123709622395033) (lf 3473689)) (node (lf 29139004497941) (lf 11953940565911115726914) (lf 63229100089443) (lf 3318163)) (node (lf 1026919682631073954) (lf 8634058123378647646346) (lf 15772442795) (lf 117657408552976)) (node (lf 1433647) (lf 63227757748243) (lf 13724918087123332661300) (lf 15704809578))) (node (node (node (lf 1630343) (lf 14362124374) (lf 1630343) (lf 1630343)) (lf 9150418326558640242840) (lf 14698569931) (lf 3522863)) (node (lf 10330573015638421438472) (lf 47834057990151) (lf 2007269) (lf 3309929)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 1974503) (lf 113259898847256)) (node (lf 11879653521) (lf 5704933397) (lf 13872528070710125199416) (lf 128654538260526))) (node (node (node (lf 1155211) (lf 15369764960) (lf 1155211) (lf 1155211)) (lf 12685107373) (lf 14832853197) (lf 3178821)) (node (lf 51131384569877) (lf 7047159881) (lf 66528037642343) (lf 3391859)) (node (lf 1400875) (lf 44535523155985) (lf 13577380161132188794928) (lf 113260167282716)) (node (lf 133603213615283) (lf 1540282755446358086) (lf 16376496348) (lf 133053121708086))) (node (node (node (lf 5301985297) (lf 128658296356966) (lf 5301985297) (lf 5301985297)) (lf 12617973936) (lf 1843297) (lf 3162451)) (node (lf 417827) (lf 58829979639883) (lf 136904835670185) (lf 3359103)) (node (lf 8633913991695749628042) (lf 132505178579089) (lf 1666395641519816786) (lf 12483584058)) (node (lf 16443187381) (lf 53332287234073) (lf 3326211) (lf 13826023502)))) (node (node (node (node (lf 1335435) (lf 117661569302606) (lf 1335435) (lf 1335435)) (lf 66524279021593) (lf 8265118743802991411352) (lf 3391773)) (node (lf 116560313417877) (lf 1679561) (lf 133606435250403) (lf 3490145)) (node (lf 56628540153895) (lf 6241755211) (lf 62129722712109) (lf 15369109520)) (node (lf 11879702699) (lf 102158438020455122562727954) (lf 16443662549) (lf 16644333688))) (node (node (node (lf 9740205152083120300038) (lf 131955757547606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1414164371881812018) (lf 53332555817037) (lf 3424567)) (node (lf 14563877001) (lf 98531217821732469624815622) (lf 1612345848116297798) (lf 3506539)) (node (lf 7046766631) (lf 8707854109071898132620) (lf 1925327) (lf 10201374744)) (node (lf 1466419) (lf 14832804051) (lf 136905641238713) (lf 102266795671606))) (node (node (node (lf 15944059559947) (lf 133055940280416) (lf 15944059559947) (lf 15944059559947)) (lf 12685107357) (lf 15101305037) (lf 3293509)) (node (lf 10478164998020239958028) (lf 14564270279) (lf 66527500754985) (lf 3277173)) (node (lf 32438747488267) (lf 62127843434513) (lf 16175177905) (lf 10469810204)) (node (lf 1089973376486105250) (lf 14430134471) (lf 134156258083004) (lf 113262180548666))) (node (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (lf 1507504) (lf 106390194929471084095537232) (lf 3424599)) (node (lf 1466531) (lf 99739700883462732043010058) (lf 1925227) (lf 3473791)) (node (lf 7315267629) (lf 132506252353681) (lf 134706483716307) (lf 13825064995)) (node (lf 31339772796967) (lf 136903762043093) (lf 3514795) (lf 14631329882)))) (node (node (node (node (lf 2617319431) (lf 15369617486) (lf 2617319431) (lf 2617319431)) (lf 12416639129) (lf 51133398278219) (lf 3227941)) (node (lf 14429905049) (lf 1876173) (lf 1876069) (lf 3309923)) (node (lf 56628540137479) (lf 7315628109) (lf 16175177963) (lf 133050571571216)) (node (lf 1450033) (lf 133605361377491) (lf 16443416757) (lf 13087653934))) (node (node (node (lf 110511187435657) (lf 14630559834) (lf 110511187435657) (lf 110511187435657)) (lf 12685107379) (lf 53332555767837) (lf 3359035)) (node (lf 1286283) (lf 8486430125394151096454) (lf 15638257891) (lf 3342701)) (node (lf 12416524455) (lf 5436465223) (lf 1695919) (lf 131951596797976)) (node (lf 63225475784723) (lf 14564368533) (lf 136905574121656) (lf 117659958689846))) (node (node (node (lf 95118293082253) (lf 15704342629) (lf 95118293082253) (lf 95118293082253)) (lf 1548461) (lf 14832738461) (lf 3342663)) (node (lf 990895282651824268) (lf 15638077641) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 102816082665643) (lf 123709085573325) (lf 132507057660081) (lf 131951865233436)) (node (lf 4094107701) (lf 53332287348809) (lf 210015311609918) (lf 12483076154))) (node (node (node (lf 114910844559497) (lf 136355548954736) (lf 114910844559497) (lf 114910844559497)) (lf 614467) (lf 106390194929471083827036192) (lf 3211609)) (node (lf 1417379) (lf 129207314784459) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 11611234445) (lf 1728595) (lf 134156727894194) (lf 14630469667)) (node (lf 1396149973036711974) (lf 123709622509721) (lf 3227913) (lf 1597541)))) (node (node (node (node (lf 4765048839) (lf 133054732320846) (lf 4765048839) (lf 4765048839)) (lf 12416524441) (lf 1558297154224275530) (lf 3162407)) (node (lf 14429905031) (lf 47834058006599) (lf 958565) (lf 3457383)) (node (lf 100617059360903) (lf 15906480331) (lf 16175177901) (lf 95667712540696)) (node (lf 11879702673) (lf 1089990970954113218) (lf 66528306077753) (lf 123156980039726))) (node (node (node (lf 900812294652502150) (lf 131956025983066) (lf 900812294652502150) (lf 900812294652502150)) (lf 1548349) (lf 123709890977997) (lf 3506491)) (node (lf 1794187) (lf 5973286983) (lf 15504007367) (lf 3457393)) (node (lf 15637815465) (lf 14027448519) (lf 62129722695761) (lf 95667980976156)) (node (lf 63225878437907) (lf 48934106587207) (lf 16443613405) (lf 15369420854))) (node (node (node (lf 3154255883) (lf 16241279077) (lf 3154255883) (lf 3154255883)) (lf 4228341815) (lf 6510338127) (lf 3375437)) (node (lf 53328528744465) (lf 15638012041) (lf 136904835915945) (lf 3539321)) (node (lf 129205167055019) (lf 132506252353743) (lf 64329148555347) (lf 11678277678)) (node (lf 12685058227) (lf 66526963769429) (lf 3162371) (lf 131953878499386))) (node (node (lf 114361021636748) (lf 1663171) (lf 15101296856) (lf 3473755)) (node (lf 1876137) (lf 129206509461643) (lf 15906726059) (lf 102264245534736)) (node (lf 15906250925) (lf 63228026200147) (lf 2007157) (lf 1335397)) (node (lf 12282388647) (lf 136904298930389) (lf 3227925) (lf 15704342595))))) (node (node (node (node (node (lf 1138823) (lf 16241942642) (lf 1138823) (lf 1138823)) (lf 31339772715033) (lf 136904298930329) (lf 3490073)) (node (lf 46731190542357) (lf 1646787) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 1368103) (lf 8634058124478159274122) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 3288719403) (lf 63228026183699) (lf 16712114419) (lf 16107462768))) (node (node (node (lf 13745036271623) (lf 15369683030) (lf 13745036271623) (lf 13745036271623)) (lf 1531963) (lf 120960977617098) (lf 3162419)) (node (lf 10330573028833030774804) (lf 56630151012359) (lf 1892455) (lf 3359083)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 1974479) (lf 117657945423896)) (node (lf 16174686377) (lf 6241853525) (lf 13872528070710125068344) (lf 131953073193006))) (node (node (node (lf 13624254603) (lf 126458870415456) (lf 13624254603) (lf 13624254603)) (lf 12685107357) (lf 14832853149) (lf 3195205)) (node (lf 10478020867438799912972) (lf 7047028745) (lf 62129454243913) (lf 3424627)) (node (lf 32438747504683) (lf 53331750412361) (lf 13577380161131920359472) (lf 117658213859356)) (node (lf 133603213631667) (lf 119311441748167) (lf 16376496316) (lf 136351656640566))) (node (node (node (lf 5301985291) (lf 131956831289446) (lf 5301985291) (lf 5301985291)) (lf 12617973936) (lf 53332555800657) (lf 3277139)) (node (lf 811043) (lf 50033081278475) (lf 8855486620552901755048) (lf 3383707)) (node (lf 1417261) (lf 132506252353737) (lf 1666395641519816754) (lf 1597475)) (node (lf 12685058197) (lf 66526963769369) (lf 3350935) (lf 14362001475)))) (node (node (node (node (lf 1597579) (lf 119860592590926) (lf 1597579) (lf 1597579)) (lf 12416639157) (lf 9150562459341049888920) (lf 3522845)) (node (lf 1253511) (lf 1745097) (lf 8634112179769926238370) (lf 3514795)) (node (lf 30239724199943) (lf 7315497035) (lf 62129722466349) (lf 126453501706256)) (node (lf 11879702695) (lf 120410953392339) (lf 16443662517) (lf 100067235512366))) (node (node (node (lf 84122371432583) (lf 133055269191766) (lf 84122371432583) (lf 84122371432583)) (lf 1414164371881812010) (lf 53332555816989) (lf 3473719)) (node (lf 14564139161) (lf 118211393167559) (lf 1612345848116297766) (lf 3178861)) (node (lf 7046832169) (lf 1695823) (lf 1925295) (lf 15369175064)) (node (lf 32439284441139) (lf 16443416787) (lf 136905641107641) (lf 12214362166))) (node (node (node (lf 24740957888523) (lf 136354475212896) (lf 24740957888523) (lf 24740957888523)) (lf 12685058205) (lf 123709890863261) (lf 3342661)) (node (lf 12684861581) (lf 15638012103) (lf 66528037642313) (lf 3309941)) (node (lf 58827831894059) (lf 62128917192781) (lf 16175145169) (lf 15369207836)) (node (lf 1482805) (lf 118761685926086) (lf 1056863) (lf 117660227125306))) (node (node (node (lf 1140957193) (lf 133056611369066) (lf 1140957193) (lf 1140957193)) (lf 12617973936) (lf 106389051217826615441096736) (lf 3473751)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 59930565173291) (lf 3506559)) (node (lf 7315365933) (lf 8855446076609906966728) (lf 134706483716275) (lf 13825761358)) (node (lf 11437260579666835947558) (lf 119311441764505) (lf 3547567) (lf 15033172035)))) (node (node (node (node (lf 4764803079) (lf 126457662455886) (lf 4764803079) (lf 4764803079)) (lf 16711622839) (lf 12765570287955625001034) (lf 3260709)) (node (lf 1499271) (lf 1876181) (lf 827491) (lf 3342691)) (node (lf 88859811120682653817520134) (lf 100344827939109294114947084) (lf 15906726093) (lf 136349106503696)) (node (lf 62125695688721) (lf 981902380739748034) (lf 9150688575524852891828) (lf 113261375242286))) (node (node (node (lf 110512261177481) (lf 15369715802) (lf 110512261177481) (lf 110512261177481)) (lf 12685107371) (lf 53332555702301) (lf 3391803)) (node (lf 1532061) (lf 8486466154191170060422) (lf 128108608643271) (lf 3285391)) (node (lf 15637749927) (lf 5302214727) (lf 1080992568866095278) (lf 133051108442136)) (node (lf 32439284424723) (lf 16443482325) (lf 136905573990584) (lf 119858981978166))) (node (node (node (lf 112710479126669) (lf 15705350250) (lf 112710479126669) (lf 112710479126669)) (lf 1548445) (lf 8265136760400524181660) (lf 3490121)) (node (lf 18143888220177) (lf 14027399305) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 96218878664843) (lf 114912858316945) (lf 132506789224625) (lf 133051376877596)) (node (lf 3825639445) (lf 66526963769431) (lf 8658034801) (lf 15369453626))) (node (node (node (lf 96766755176584) (lf 136355683172466) (lf 96766755176584) (lf 96766755176584)) (lf 680003) (lf 123709890961617) (lf 3359067)) (node (lf 1482915) (lf 120410282221707) (lf 1630361895557480490) (lf 10939924496)) (node (lf 15906218155) (lf 50033618231379) (lf 134156727763122) (lf 14631067738)) (node (lf 101717107957927) (lf 136903762043081) (lf 3211535) (lf 1876163)))) (node (node (node (node (lf 1122439) (lf 136353267253326) (lf 1122439) (lf 1122439)) (lf 16711622825) (lf 121510733439179) (lf 3408175)) (node (lf 117659959230598) (lf 56630151028807) (lf 1876195) (lf 3506535)) (node (lf 127005875364007) (lf 13758980237) (lf 15906480301) (lf 100065759117336)) (node (lf 16174686383) (lf 1744981) (lf 70926621024345) (lf 11677769774))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 33539064504349) (lf 15101305051) (lf 3522875)) (node (lf 1794235) (lf 7047028807) (lf 15504007335) (lf 3482023)) (node (lf 12416524425) (lf 114363102478534) (lf 62129722695729) (lf 100066027552796)) (node (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 16443613373) (lf 126456051843126))) (node (node (node (lf 5301739531) (lf 16242221170) (lf 5301739531) (lf 5301739531)) (lf 4228341807) (lf 6376087639) (lf 3408207)) (node (lf 1297089471455658000) (lf 1663051) (lf 136905372803273) (lf 3187075)) (node (lf 6862972516324592599178) (lf 123709085573265) (lf 64329148555315) (lf 12214255651)) (node (lf 16443154611) (lf 53332287332377) (lf 3187075) (lf 133053390143546))) (node (node (lf 114361021636744) (lf 1728707) (lf 15101296848) (lf 3490139)) (node (lf 1482925) (lf 129207314768011) (lf 130307900334283) (lf 9664225296)) (node (lf 12684992653) (lf 63227623530515) (lf 66528306159701) (lf 1876131)) (node (lf 101167352135846) (lf 123709622493337) (lf 3375385) (lf 15705071722))))) (node (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 66524279136297) (lf 136903761928345) (lf 3522841)) (node (lf 10182981059645553156114) (lf 1679555) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 30239724216359) (lf 1679437) (lf 1941613) (lf 123154966773776)) (node (lf 3154468903) (lf 102157552558725185994768402) (lf 136905641320661) (lf 16241279011))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 33539064487979) (lf 1810525) (lf 3359031)) (node (lf 10330573028832560971784) (lf 56630687883271) (lf 57731273482311) (lf 3391851)) (node (lf 1384489) (lf 14832738445) (lf 1974447) (lf 119856968712216)) (node (lf 16174686353) (lf 7852499029) (lf 13872528070709319761976) (lf 133052584837166))) (node (node (node (lf 1400971) (lf 128657893703776) (lf 1400971) (lf 1400971)) (lf 1548475) (lf 15101305045) (lf 3227973)) (node (lf 10478164982626875768844) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3506547)) (node (lf 58827026571307) (lf 62128917192783) (lf 16175177961) (lf 119857237147676)) (node (lf 837769598330101922) (lf 14564384979) (lf 16376365244) (lf 12482797626))) (node (node (node (lf 5301985287) (lf 133056342933606) (lf 5301985287) (lf 5301985287)) (lf 1540280) (lf 53332555800609) (lf 3359063)) (node (lf 1368227) (lf 58829174300683) (lf 9150634525732254580904) (lf 3408255)) (node (lf 3288703019) (lf 123709085524113) (lf 1666395641519685682) (lf 1335363)) (node (lf 16443220149) (lf 103972048106303450790821912) (lf 3449251) (lf 14362894422)))) (node (node (node (node (lf 106663500660870) (lf 123159127523406) (lf 106663500660870) (lf 106663500660870)) (lf 136901614297269) (lf 9150593986187708924056) (lf 3244321)) (node (lf 1499289) (lf 1876169) (lf 8929260084949279064226) (lf 3539297)) (node (lf 56628540203047) (lf 6241787981) (lf 13429720636300764741676) (lf 128652524994576)) (node (lf 11745452199) (lf 133605092925651) (lf 16712114389) (lf 102266258800686))) (node (node (node (lf 92918464454791) (lf 136353804124246) (lf 92918464454791) (lf 92918464454791)) (lf 1414164371814629418) (lf 51133398294557) (lf 3506487)) (node (lf 119309428007061) (lf 127008023060679) (lf 1612345848116068390) (lf 3244397)) (node (lf 7046897705) (lf 44535523139655) (lf 1892559) (lf 126454038577176)) (node (lf 63225610018867) (lf 14832836821) (lf 136904835801273) (lf 13087719478))) (node (node (node (lf 24740957921293) (lf 15435874405) (lf 24740957921293) (lf 24740957921293)) (lf 1548469) (lf 15101304989) (lf 3162439)) (node (lf 14832345229) (lf 13490512009) (lf 66528037642281) (lf 3342709)) (node (lf 58827026554891) (lf 62128917192777) (lf 16175145137) (lf 126454307012636)) (node (lf 4094074931) (lf 1777753) (lf 1056831) (lf 119859250413626))) (node (node (node (lf 5436088337) (lf 136355146301546) (lf 5436088337) (lf 5436088337)) (lf 1597507) (lf 106390194929471084095537184) (lf 3490135)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 1630362445917470794) (lf 3539327)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 134706483585203) (lf 14362001443)) (node (lf 1396149973103861810) (lf 123709622509769) (lf 3383707) (lf 15033983072)))) (node (node (node (node (lf 319495) (lf 128656685744206) (lf 319495) (lf 319495)) (lf 12416622745) (lf 1558297154291458130) (lf 3309861)) (node (lf 1761415) (lf 1026937276964864194) (lf 860261) (lf 3359079)) (node (lf 100617059377319) (lf 14027432139) (lf 15906726061) (lf 85772107743256)) (node (lf 11879702701) (lf 1089988771796639938) (lf 2039929) (lf 117659421818926))) (node (node (node (lf 110512261243017) (lf 126458467762266) (lf 110512261243017) (lf 110512261243017)) (lf 12550824107) (lf 12839352759550854397980) (lf 3440955)) (node (lf 1794205) (lf 1646665) (lf 128108608643239) (lf 3375473)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 1974385) (lf 136349643374616)) (node (lf 63225878470707) (lf 14832803989) (lf 136904768684216) (lf 123157516910646))) (node (node (node (lf 918828891648401546) (lf 16107044965) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685058205) (lf 6510338139) (lf 3162443)) (node (lf 53328528777241) (lf 15638143177) (lf 136905372803303) (lf 3449251)) (node (lf 129205167038635) (lf 123709085573321) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 7852204085) (lf 53332287348761) (lf 8658034785) (lf 126456320278586))) (node (node (lf 114358941221000) (lf 811075) (lf 123709823844560) (lf 3391835)) (node (lf 1417385) (lf 129207314800843) (lf 15906726115) (lf 95667175669776)) (node (lf 12685025453) (lf 63227757764691) (lf 1099011914909499570) (lf 15033172003)) (node (lf 12416639155) (lf 119311441666201) (lf 3457297) (lf 15435874371)))) (node (node (node (node (lf 13355786375) (lf 119861129461846) (lf 13355786375) (lf 13355786375)) (lf 16711622809) (lf 14832853203) (lf 3440943)) (node (lf 1253401) (lf 56630687899719) (lf 1908965) (lf 3211625)) (node (lf 127005875298439) (lf 14832771277) (lf 8855504637150434525356) (lf 102264782405656)) (node (lf 11879686289) (lf 6241820755) (lf 66527500640313) (lf 15369355310))) (node (node (node (lf 352267) (lf 136354072559706) (lf 352267) (lf 352267)) (lf 33539064438813) (lf 123709890977949) (lf 3350935)) (node (lf 119859250954378) (lf 7047094345) (lf 1044962122311188646) (lf 3506545)) (node (lf 15637881001) (lf 1712209) (lf 13577380161132188991568) (lf 102265050841116)) (node (lf 102816619602099) (lf 1540282755513507922) (lf 16443482301) (lf 128655075131446))) (node (node (node (lf 3154255879) (lf 16643981413) (lf 3154255879) (lf 3154255879)) (lf 4228309039) (lf 6376087631) (lf 3457359)) (node (lf 319523) (lf 50033081294923) (lf 136905372803241) (lf 3219847)) (node (lf 8633859947400709554314) (lf 132506252353741) (lf 64329148424243) (lf 12215148598)) (node (lf 12685090997) (lf 66526426865689) (lf 3195139) (lf 136351925076026))) (node (node (lf 5570453523) (lf 1859779) (lf 15101264080) (lf 3539291)) (node (lf 1876141) (lf 8043708269824413548682) (lf 130307900334251) (lf 13087408144)) (node (lf 15906349229) (lf 63228026216531) (lf 66528306159669) (lf 15435874339)) (node (lf 1515577) (lf 136903762026649) (lf 3408153) (lf 16107044931))))) (node (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 66524279136281) (lf 9150593986187843240136) (lf 3375389)) (node (lf 99516339658901) (lf 1745091) (lf 106994141370980030466244642) (lf 3473761)) (node (lf 56628003282983) (lf 5436448843) (lf 62129722712141) (lf 9664503824)) (node (lf 11142112670088899674150) (lf 102158438002440724053245970) (lf 136905641320629) (lf 16241680498))) (node (node (node (lf 40133852274697) (lf 128657222615126) (lf 40133852274697) (lf 40133852274697)) (lf 11584834534455804051498) (lf 53332555817045) (lf 3408183)) (node (lf 10330573028833030774792) (lf 98530627489893313900199942) (lf 57731273252903) (lf 3457387)) (node (lf 3825541159) (lf 15906480269) (lf 1925351) (lf 123155503644696)) (node (lf 8855234388183685070992) (lf 14564368595) (lf 136905641238745) (lf 136351119769646))) (node (node (node (lf 1663115) (lf 131956428636256) (lf 1663115) (lf 1663115)) (lf 12685107373) (lf 123709890928797) (lf 3260741)) (node (lf 10478164998020239958036) (lf 14027399367) (lf 66527500755017) (lf 3178869)) (node (lf 58827831877675) (lf 53331750412305) (lf 16175177937) (lf 123155772080156)) (node (lf 1089971177462849698) (lf 14564384967) (lf 15839494332) (lf 13087752250))) (node (node (node (lf 1216014781417340934) (lf 136354877866086) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 1540272) (lf 53332287299617) (lf 3408215)) (node (lf 1400995) (lf 58829979607051) (lf 9150666052578913616040) (lf 3441023)) (node (lf 7315234859) (lf 132505178546321) (lf 1666395090623021106) (lf 1597603)) (node (lf 1499191) (lf 123709622509781) (lf 3482023) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 13825253454) (lf 1105927) (lf 1105927)) (lf 12416639145) (lf 1794139) (lf 3178789)) (node (lf 1761433) (lf 1745101) (lf 8929278099347788546210) (lf 3162467)) (node (lf 56628003266567) (lf 7315529805) (lf 13429734148748914294828) (lf 131951059927056)) (node (lf 96768768688294) (lf 133605361361107) (lf 16712114357) (lf 11677491246))) (node (node (node (lf 110510650499207) (lf 123159932829786) (lf 110510650499207) (lf 110510650499207)) (lf 103916399648939) (lf 51133398229021) (lf 3522871)) (node (lf 972878684850651272) (lf 127008023109831) (lf 1612345298024710182) (lf 3309933)) (node (lf 11879653543) (lf 5436465227) (lf 1892527) (lf 128653061865496)) (node (lf 63225878454323) (lf 16443449557) (lf 136905574121688) (lf 113261912113206))) (node (node (node (lf 42333143965709) (lf 15436914790) (lf 42333143965709) (lf 42333143965709)) (lf 12684992669) (lf 14832803997) (lf 3211591)) (node (lf 121508719730837) (lf 14564335817) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 58827831861259) (lf 62128917192721) (lf 132507057856721) (lf 128653330300956)) (node (lf 7852171315) (lf 53332287348821) (lf 778303) (lf 123157785346106))) (node (node (node (lf 82209907429036952849055752) (lf 133057014022256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 581699) (lf 106390194929471084095471648) (lf 3539287)) (node (lf 1384611) (lf 120410416455883) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 12684992683) (lf 8855446076609772716176) (lf 134156727894226) (lf 14362632278)) (node (lf 1396149973103861798) (lf 136904298930391) (lf 3211529) (lf 1876035)))) (node (node (node (node (lf 581639) (lf 131955220676686) (lf 581639) (lf 581639)) (lf 16711622837) (lf 1558297154291458122) (lf 3326245)) (node (lf 1761463) (lf 1630279) (lf 893029) (lf 3424615)) (node (lf 127005875314855) (lf 14832738507) (lf 16175177933) (lf 10939990040)) (node (lf 11879702697) (lf 1089990970819895490) (lf 70926621122665) (lf 119858445107246))) (node (node (node (lf 900812294115631238) (lf 128657491050586) (lf 900812294115631238) (lf 900812294115631238)) (lf 103366643826858) (lf 123709890978005) (lf 3473723)) (node (lf 1532043) (lf 5436416071) (lf 15638257863) (lf 3441009)) (node (lf 11879653513) (lf 14027448523) (lf 70926084186217) (lf 10940022812)) (node (lf 63225610002451) (lf 1761367) (lf 1121530463204868280) (lf 12214640694))) (node (node (node (lf 918828892453707914) (lf 16108003440) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992669) (lf 6510338135) (lf 3342667)) (node (lf 53328528777233) (lf 14564270217) (lf 136904835915977) (lf 3473785)) (node (lf 102816082649227) (lf 114912858284177) (lf 1990771) (lf 11677319203)) (node (lf 12416622771) (lf 66526426882073) (lf 8657969249) (lf 128655343566906))) (node (node (lf 936845489248239752) (lf 1630403) (lf 123709823844560) (lf 3440987)) (node (lf 1482921) (lf 120410416439435) (lf 15906726091) (lf 100065222246416)) (node (lf 11879686285) (lf 47834460741651) (lf 133605831098546) (lf 15033720928)) (node (lf 12416639143) (lf 136903762043033) (lf 3522833) (lf 15436636262)))) (node (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 136901614182553) (lf 14832853195) (lf 3457327)) (node (lf 48932092911641) (lf 56630687948871) (lf 1941733) (lf 3228009)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 1974507) (lf 13087473688)) (node (lf 16174686381) (lf 7852433491) (lf 13872528070710125199448) (lf 126455514972206))) (node (node (node (lf 614411) (lf 15033213024) (lf 614411) (lf 614411)) (lf 12685107381) (lf 14832853205) (lf 3547567)) (node (lf 1286173) (lf 5436416009) (lf 1908841) (lf 3539313)) (node (lf 15637749897) (lf 53331750412365) (lf 13577380161132188991536) (lf 13087506460)) (node (lf 133602945179827) (lf 1540282755513507910) (lf 15906611389) (lf 131953610063926))) (node (node (node (lf 5301739527) (lf 16644874360) (lf 5301739527) (lf 5301739527)) (lf 12685090993) (lf 6376054863) (lf 3490127)) (node (lf 352291) (lf 58829174317131) (lf 132506789159081) (lf 3416479)) (node (lf 8633913990596238000266) (lf 123709085556881) (lf 63228563054643) (lf 12482723875)) (node (lf 12416622741) (lf 66526963769417) (lf 3293443) (lf 13825065027))) (node (node (lf 15944596496403) (lf 630857) (lf 1859683) (lf 3244381)) (node (lf 1876149) (lf 8634004080183119200394) (lf 15772442827) (lf 113259361976336)) (node (lf 15906218125) (lf 50033618214931) (lf 13724904574675183108148) (lf 15436374118)) (node (lf 31339772813337) (lf 136904298930377) (lf 3424537) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6243ac3910795 0x143243bc7050326 0x116419a4879892e 0xb3c14a487b868a) (w 0x21fe371869490fb 0x1a5c440c6d50c39 0x210c260884a9107 0x221e1f1872c910b)) (q (w 0x21c442383e30e61 0x219c44388429113 0x222e36a86d2910f 0x223636986d50d6d) (w 0x1a12447c3f50529 0x224623886d30daa 0x13042cf48938b46 0x17b437085d0912b))) (q (q (w 0x226637186d0912f 0x1b8244dc6e30d05 0x1744341889d8dc6 0x1b42450c471113f) (w 0x130444a84a910fe 0x229637186309147 0x3b432486810c29 0x179c34c48a78502)) (q (w 0x1b42455c4af1153 0x22b62e8889d913a 0x226431248af912a 0x22c617a84229133) (w 0x1ad2459c31510f9 0x150c37088b58dc6 0xd5c14a48b78ba2 0x1b3c35648b986a6)))) (q (q (q (w 0x22ee140850d0c8a 0x1d4245ec10d030d 0x174245fc8390856 0x17ac37648c18dd6) (w 0x115c40e48c38ba2 0x116c41748c588aa 0x32462c8c5103e 0x1b6c31148c781d2)) (q (w 0x6ee07681bb0c1e 0x14f4311c8b50d29 0x23260eb81c4916b 0x232e0b781730b85) (w 0x15ca2fcc6cf0bf1 0x85408048cd8b06 0x2346200847c919f 0x234e3f2876f0019))) (q (q (w 0x197246ac68b0d11 0x68c134465d8d76 0x23661b1847c91af 0x18a232fc68b0cbd) (w 0x23760f788db8bca 0x1a0c339c6e30ce5 0x113412980d091bf 0x238e2f4863891c3)) (q (w 0x19ea472c6df0c65 0x1dcc00648e391c6 0x1fb400648e78fd2 0x1d8400648e98eee) (w 0x23b605888eb8f8e 0x1114477c3550529 0x23c623c847d0892 0x1742477c43911dd))))) (q (q (q (q (w 0xd4423d48f38dce 0xfec14a844911eb 0x18ba47bc8f10802 0x111414a48c39186) (w 0x99a47dc44911f3 0x23f612885c702f2 0x223a467c219119d 0x117c40e43eb87d6)) (q (w 0x179c30f488f88ba 0x116422f881e8c3f 0x24060fe81ee91ff 0x1eca481c3510529) (w 0x20ca482c7b108b6 0x32483c82308b6 0x242e14a89098ef6 0x2074486c0b90019))) (q (q (w 0x117422f87e50ede 0x9e413d8422921f 0x244e0d482289223 0x17022f4c5e90c59) (w 0x22cc48ac49f0942 0x245e21d847b0846 0x199248cc6d50cd1 0xefc368891b8dc6)) (q (w 0x164c18f85c0923b 0x1d74006491f852a 0x1aec37449218f5a 0x18862f586209247) (w 0x944492c19504cd 0x24a62208294924f 0x1ed43d883d30f85 0x24b648d86829257)))) (q (q (q (w 0x1f1c3e988f70f91 0x24c60ca8100925f 0x1ee43ae8241119d 0x6543c649338f52) (w 0x1f4c3d488cf04ba 0x2dc00647618ec2 0x1d763d6875d126b 0x24de411876f0201)) (q (w 0x8da49cc6410501 0x170a49dc0e701d2 0x233c49ec49f0942 0x94413348cf9276) (w 0x24fe05b88c69277 0x1eb449f49418f22 0x185a49fc94104ba 0xefa2f1c0ed0bc6))) (q (q (w 0x160c2d946178cca 0x24c60cb89309283 0x250e24d84a10ae1 0x25163e784570f95) (w 0x251e05d80b711cd 0x8a44a4c8e50c4d 0x160c2b8494b83e2 0x253e22b846e929b)) (q (w 0x199c4a8c6df0ce9 0x1f8440888fa92a7 0x16ba4aac35906c6 0x175c42549578b06) (w 0x17543e149598ba6 0x24c449d495b8f6a 0x1ddc42087990202 0x220644086288eef)))))) (q (q (q (q (q (w 0x99a49dc31708f5 0x257e128895d833e 0x258607280e903f5 0x78c1da80cf0111) (w 0x78e13b82b2819f 0x62c1dac1d903f5 0x24c24b1c9611262 0xed64b0811b076a)) (q (w 0x20d2498c2f70845 0x2596432896186fa 0x150a4b3c4c10959 0x1e4400646238c46) (w 0x1dac00649698eb2 0x1204422496b8fc2 0x210c2ea886692db 0x126c250856e92df))) (q (q (w 0x486072812092e3 0x21c24b9c68b0dd5 0x25664ac88470baa 0x25d611f81bd046d) (w 0x25de24e84a10b61 0x1e9a35cc5e70d71 0xdba4bcc79507a6 0x1a8a1b7c28b051e)) (q (w 0x22342d246a38dc6 0x17b4318822a92f7 0x25fe0a5822a92fb 0x260607a80fb0441) (w 0x18d4361c6d50d85 0x1ecc08688349307 0x261e36f8626930b 0x324c4c6d10b49)))) (q (q (q (w 0x4d449b498b812a 0x203422e882e931b 0x264636d85d8931f 0x264e07680010c1e) (w 0x168a0a2c145029a 0xf8c2d1414d8af6 0x265e36f86c0932b 0x17662ed85d90001)) (q (w 0x16922edc94903e1 0x186a44cc1ef1132 0x18ce31989998dbe 0x266e3ee814b0f4d) (w 0x263c22a84591015 0x173c0da822c931f 0x17ae2f5863a933b 0x12ba31dc2071329))) (q (q (w 0x126c2464995821a 0x115c404448d81d6 0x64c2a1499f901a 0x13042d249a1869e) (w 0x15e411c85c49347 0x269e4bd8542934b 0x17024d4c94903d5 0x6d42b349ab8a22)) (q (w 0x24a621f8928935b 0x23fc4cf49af8846 0x267e1d7859291ff 0x1712360c9990d81) (w 0x24a24ccc4250af2 0x252411349b18556 0x26d635d86a69367 0x267427989b78c6e))))) (q (q (q (q (w 0x26e642487cf0296 0x26ee2e381e50b81 0x171c2e081e50b25 0x26fe0da8228937b) (w 0x8aa4e0c14b09e1 0x270e0a584f1136e 0x189c352c6df0d49 0x23a422c896a938b)) (q (w 0x8ac4db84ee938f 0x27261d58394936f 0x1ca4e5c20f04c5 0x12044dc49cd8342) (w 0x15462a8851c9373 0x171a4e7c08b0019 0x17ac11349d18a0a 0x210c22a883493a7))) (q (q (w 0x275e1d985c693ab 0x1904330c6db0cc1 0x195636d865493b3 0x23ba4edc8070019) (w 0x9142e248ef886e 0x277e2e589a293bb 0x17224f0c91b0d69 0x1b5434b49e383c2)) (q (w 0x279621c82948d2f 0x14fa4f3c3e708f1 0x13ae0c384ab09d6 0xa524f4c3af0529) (w 0x61a4f5c3e707da 0x27b60f788819102 0x19d24f7c3ff0529 0x10dc4f24675930e)))) (q (q (q (w 0x27c61eb85a2930f 0x63a4dbc5cf136d 0x25240f649f382de 0x27d625f85b49293) (w 0x1ad430e869909d5 0x18ac2f685e50bce 0x13040f786250c52 0x4342e785cb040e)) (q (w 0x16cc09e84e289d7 0x4e42da45e78b5e 0x18a60c984ea8c4b 0x11ea4fbc3b308f1) (w 0x26d427849f9866e 0x27f621d842293f7 0xcea481c3551205 0x4343fb49ff86b6))) (q (q (w 0x1c7c31488069403 0x25c04783ef0f5a 0x14a41e587f70ff6 0x148c3ff82770a5a) (w 0x27fc37e853112d2 0x9dc3f4845b0fca 0x32501c0070016 0x9a238bc71f0e2e)) (q (w 0x8842758a058322 0x3cc3bf87830f02 0x280a275c59501de 0xf2a501c27904f6) (w 0xce44818a078752 0x1e241f7847d08f2 0x280c006877b09d6 0x14a44b487171242))))))) (q (q (q (q (q (q (w 0x25ac29685310a46 0x23c04b88e708ba 0x12840e2857089d7 0xa541cb80ff0936) (w 0x11e41aa83510752 0x1dee1e483c50676 0x282623e83390795 0x213c42b862910bd)) (q (w 0x1cac429879d0f72 0x27fc19d89030e12 0x28241f783c707ce 0x14a402389350ef6) (w 0x25c29685310a46 0x1dee0058009011e 0x2826408845d1065 0x7940e28577123d))) (q (q (w 0x14ac24585c10b8e 0x1843cb8a0b8a5e 0xa5418f845d0e06 0xa5418f8a0a941b) (w 0x26740da89489417 0x8e44be4a0f8b9e 0x15e42d185c70da2 0x173c2e581c50ae6)) (q (w 0x9a40ee826692fb 0x3dc07d81a71423 0x285635b85429427 0x1b4c40985e50982) (w 0x15e440a85a30a4e 0x172c4be85730296 0x247c0e2881b0f92 0x282c3c981931426)))) (q (q (q (w 0x1bfc40d8817040e 0x24d450687af0e42 0xa5418f833d0012 0xd7c1ae800b1412) (w 0xf34047809708e6 0x1dec504829507de 0xfb4275800b07ce 0x282e01c807492fb)) (q (w 0x1e5a506c0790342 0x26443204a1780c2 0x8c320c2810002 0x29c041807f004e) (w 0x11ea011c0d30146 0xfb44be899191f6 0x13ac3bd8a090016 0x81c0a58a0e92fb))) (q (q (w 0x1e4c40c87c91433 0x1ebc390881b102a 0x20ec50c87cc9437 0x1c9441e88370f2e) (w 0x24d450d845d0f66 0x12dc1d9856f0b5e 0xa54293852f0972 0xf2c163831d0562)) (q (w 0x25c4be847d08f2 0x28240058009011e 0x9924bec4eb0ef6 0x286646481c503b2) (w 0x286e297852b0915 0x28760d581b31325 0x130408686230955 0x15c450d8a168c47))))) (q (q (q (q (w 0x40250bc45d1432 0x9944c081e1026a 0x285c50fc5bd04ce 0x117441e4a178b2a) (w 0x286c2b84a219036 0x260411081a703ae 0x288e1338265026a 0x286c49a8a190ae1)) (q (w 0x188e2e58622944b 0x31c1ee807f0c81 0x17b42fd86070046 0x1d04318850701a6) (w 0x174058822b136e 0x204c29388150296 0x1e4c0c987c90c46 0x1c8437f8817040e))) (q (q (w 0x1da43ef880f0f5e 0x1c0a1eec03b0b9e 0x11fc1ee845d142e 0x28941228a190ae2) (w 0x288450f8a230472 0xd94168836312ae 0xc741cb8295056a 0x11e419e84250752)) (q (w 0x28244be83c508fa 0x13ac004800b0ef6 0x11e21eec097011e 0x3bc00644eb8752) (w 0x10741e2847881df 0x99409a82208c0f 0xd8c14a462384ce 0x181e30383dc8c63)))) (q (q (q (w 0x242a3b4c43b07b9 0xc5402382cf07ce 0x2444211847b08f2 0x2541ee86070ed2) (w 0x11f418e847887bb 0xa24147840b0c0f 0x202c22d88088ed3 0xb2419d477b911e)) (q (w 0x1702447c35508fa 0x242e14a83af0a3a 0x23ec47888fd06a2 0x11c44782b30676) (w 0x1dbc5018907001a 0x1dec291852d0a52 0xfe4416476f87ba 0xcec38089030c52))) (q (q (w 0x1dec501890713fe 0xc0419b893a92fb 0x223c271493b8a52 0x20b42d785b3027a) (w 0x240c23c86290766 0x27fc19d897d0e02 0x22c48287231276 0x1dbc00180210126)) (q (w 0x209c3ca88251052 0x148c298852d120e 0xf743bd8a030a52 0x1dec50188f08edf) (w 0x7ea4bec3dd120e 0x12ac4ef810303fa 0x24d434a86d30392 0x1adc04985ed0bca)))))) (q (q (q (q (q (w 0x150c48284810d6a 0x64c26086291076 0x1c0c392883d0ade 0xfe41d383af1426) (w 0xcf4481835b07f6 0x20e429887970b96 0x122c41a88370a46 0x14b43b7845b0ee6)) (q (w 0x241c3bd85291406 0x172e4be83cd07ba 0x11c44782b30675 0x24ec19d42b391ce) (w 0x172c15980030042 0x280c296876f08b6 0x2042159c3dd0ef6 0x11e22e5c82308be))) (q (q (w 0x9922f2c47b1166 0x1dbe13485ed82ea 0x1dce23d82cf08f1 0x8e42e3488f8876) (w 0x241e1d785c0920b 0x151e1ae8547052a 0x27f249ac3a70845 0x240a49dc41f083a)) (q (w 0xcdc4fe83a7122a 0x24ec488847b08f2 0x117c3ca493b8566 0x243c3b5497d8f26) (w 0x17023b5c9cf0116 0x108c1ca890f8b06 0xa3c18f83150ed2 0x24ec488876b08f6)))) (q (q (q (w 0x1dae1ee82b30172 0x108c17f84f70b81 0x1dac14a83a7075e 0x244423d8479059e) (w 0x24ec2e582b30172 0xb4423e43dd87ba 0xacc21d83dc8b97 0x1e5422d87968567)) (q (w 0x122e24d848a87bb 0xce07c80330529 0x1dae3c984590f31 0x1af249dc34f08e1) (w 0xecc2b749b78d16 0x277e21d85c4939f 0x27f627083f30b5d 0x27fe2d7813d0b65))) (q (q (w 0x11ea501c1c30aed 0x22742d14a0986be 0x227c236489d8ba2 0x287e4a886e4942f) (w 0x29a510c5d10826 0x7b2511c0250412 0xdf40da84150cea 0x5f42e0467584b2)) (q (w 0x108c02382fe944b 0x76c2b6859285ff 0x741668038944f 0xefc4968470803b) (w 0xdfc1b98640859b 0x10041fd8294925b 0x27be1fc89ee9453 0x19e2318c35d0c61))))) (q (q (q (q (w 0x13cc20986a70d76 0x22442d246a785c2 0x229a448c4c107c6 0x11b2515c375035a) (w 0x1b12516c41511be 0x28be33d85610d16 0xbac2f0863d0cad 0x26dc34442eb8002)) (q (w 0x130c1a6853c8caf 0x230e46181ec936f 0x14f22f4c5e90cd9 0x2c439c4a31868a) (w 0xd0c2384a3381aa 0x28de0d08268946b 0x99251cc12f0241 0x25cc3364a3b84a6))) (q (q (w 0x1b942e849738ba2 0x10ac12487388dcb 0x185e37186168493 0x28f621282490b89) (w 0xa0251fc24304c9 0x185c341464b8c96 0x290609d82688c2f 0x248c34c4a4380f6)) (q (w 0x130425489238ba2 0x22d42544a458f46 0x291e27a856e916b 0x1b86370889b08d1) (w 0x291a336c68b0cd9 0xebc4fb489b8b12 0x291e19e833493ef 0x8b4524c5eb0dd9)))) (q (q (q (w 0x1e444864a4b8ba2 0x223429e4a4d8eb2 0x1e7c3d184c1112a 0x964122878c911b) (w 0x29463c585d1149f 0x230a317c63f0c5d 0x841e54a53840e 0x1e8c1a2888c94ab)) (q (w 0x295e02b8078911b 0x9a252cc1fd04d1 0x1b5433b4a5b827a 0x11ea52ec4170da6) (w 0xf3423c4a5f867a 0x298e31781f094c3 0xac652a82b10795 0x226c532c5130529))) (q (q (w 0x11d244dc79d0f22 0x7c0904a6787de 0x237c237412183f6 0xe9c1d585e694d3) (w 0x1e443ce8513052a 0x27841dd4a6b9136 0x175c1a2829f0a7a 0x29b6294879293c3)) (q (w 0xe343ca897913c2 0x1e9c2608513052a 0x1e443ce87a314d6 0x1e7c44d83710a0a) (w 0x278628f879908aa 0x27843cb838f14c9 0x27863ce87911136 0x11ea532c0bb0f19)))))))) (q (q (q (q (q (q (q (w 0x27841918a6b863e 0x13ae1d384ea94df 0x1e443ce8a6f052a 0x1b2a44dc9e11136) (w 0xa042bf86490d02 0x16941a581d513c3 0x1b444db853d0b3e 0x26de26085d70d6a)) (q (w 0x7ea537c4c10951 0x149c44d4a71841e 0x29ce04787189137 0x29d62c381bf0ae1) (w 0x1e32322c6450501 0x24fe3c58259127e 0x1bac528c09714a1 0x109423486890d16))) (q (q (w 0x226c2c185c10b86 0x1e4415883cd08aa 0x14a43d18793068a 0x1e443ac898a94ef) (w 0x11843b585d09317 0x299612c8a6494f3 0x29943c580991219 0x1bac3c8875914f2)) (q (w 0xf3423486890d16 0x1e4c3b582b1068a 0xbc421184250a52 0xa542308a770f2e) (w 0x2663d1879d0f22 0x1e641f785290561 0x243a04cc7910132 0x1e742eb879911f6)))) (q (q (q (w 0x185c23446898f22 0xd1414f861788ae 0x24361e686068dd7 0x29de17884390845) (w 0xefa099c13309c5 0x1e4a334c6d50cd2 0xf3429487990dd6 0x243c2f384250892)) (q (w 0x1e4414a879f0b06 0x1a2404c87950f3a 0xa0204cc89b0f46 0x11fc2b746498c92) (w 0x29e604b878a8dd7 0x143436a81691429 0x167c44686ab0da6 0x15bc34785790db6))) (q (q (w 0x1d5c3c7847f090e 0x174c27485570f36 0x1e8c1a2879f0982 0x223621285c08a1b) (w 0x15e4371868308d2 0x174c25488a30d2a 0xd1422a879f0982 0x15e42e046958f46)) (q (w 0x2856047840c9147 0x2643c885290562 0x1b543738a5094f7 0x11741e6859f0da6) (w 0x15e429487930562 0x29ec47d85c10b8e 0x174c3ce87911136 0x1e8c04c87a70982))))) (q (q (q (q (w 0xbc44d746d38f3e 0xa7c28686948dcf 0x226c4bc85290f26 0x1e5c3d383050f3e) (w 0x1e743c886e70f2a 0x174c48e859e8a1b 0x29843ca87a70982 0x1e4c2e0829f0af2)) (q (w 0x14343cc852911f6 0x1e5c369879507ba 0xa543cf889b0dce 0x1e8c04c879d0f22) (w 0x14360b488ba8133 0x134a34ac6e90ba1 0x1b4e25484af0252 0x174204cc51f0131))) (q (q (w 0x276414046e18dc2 0x179c1d6890e8dcf 0x161444d879d0a3e 0x19ee345867a8b0b) (w 0x17422c2c5850131 0x22bc3d148bb9492 0x2766522879e923b 0x26248ec91d0f3d)) (q (w 0x19ac1df4a458b12 0xeb42e04a498d76 0x294644d8a450132 0x13042548a490d31) (w 0x1e32524c79f0f46 0x23449f4a6184b2 0x29241eb87190116 0x1a6435d86e90ba2)))) (q (q (q (w 0xa7c3d184c10952 0x15cc3d3879f0f2a 0x1e4c28f856f08fe 0xd1423446998a52) (w 0x14a415886988dd3 0x294452285850f22 0x25f41f382b08d33 0x1a6429487910ed6)) (q (w 0x22ec11446998132 0x22ee22285c08ed7 0x17543cc893f8b12 0x292644f846e948b) (w 0x16143d38a450d31 0x105204cc89b0132 0x11f22c2c5d1143e 0x22c234cc47b075a))) (q (q (w 0x293c3c54437886e 0x291609e8262943f 0x2762527c8fb0b81 0xa7c19a4a51853e) (w 0x29f614f887a94f7 0x29fe117816f02b5 0x13ac04cc5270131 0x2a0e3c883929503)) (q (w 0xc74542c3c508f9 0x2a0414a84391506 0x2a1e04c879d0f22 0x2a1c23c83c50131) (w 0x2a0604c8a811506 0x1e443ce8569149d 0xa52541c0991136 0x5b41334a878c0e)))))) (q (q (q (q (q (w 0x1d6411a8a7f02b6 0x10e423c4a7f808a 0x16ac00f81fa9513 0x1b8c36888950f4e) (w 0x2a241e683bb0cca 0x15e414f8a650f16 0x1b8e115878c8ccb 0xf34545c9730775)) (q (w 0x29fc2b886651512 0xbc42818045001a 0x1e544be8295053e 0x1d645408391071e) (w 0xdc444d87910f3a 0x14a43c9879f0132 0x266541851f0f46 0x199634485d30f4d))) (q (q (w 0x226c28f87a30132 0x1a2610985b28133 0x122a246c27d0919 0x3a40e4448b81d6) (w 0x47e072811e8393 0x164a1c9c27b0725 0x3ac24745938942 0x71e07481c6891f)) (q (w 0x56a1cbc27b072d 0x39c0af415b81ce 0x576073815c82bf 0xe5217ec27905f9) (w 0x9ec1cc439584f6 0x48e07281228733 0x5820e2c0e90389 0x9e4180416181ce)))) (q (q (q (w 0x147624f851c8603 0x22ca181c2790605 0x1274271475984f2 0x139e24e84e689c7) (w 0x2322272c49d09c9 0x9ec4e448b381d2 0x267e250899e9193 0x289a4e4c0eb1435)) (q (w 0x9745324a1b8942 0x22562e98894944f 0x15fa267c495099d 0x9bc154457f8932) (w 0xbb613882ec8553 0x1342174c27105d1 0x125426944d1892a 0x160624c858089a7))) (q (q (w 0xe22287c4970a1d 0x9cc1c2438984e6 0xe1e1398386870b 0xa9a089c0dd0225) (w 0x38c24242a784de 0x120e0718482890b 0x24ca243c0e3090d 0x175431d49338422)) (q (w 0x154624f85508c77 0x1d82467c245119d 0x1e244ed47618422 0x3a60748a188f13) (w 0x179249dc5d71275 0x3840dd45e584f2 0xed612f83b48377 0x252a175c27105d5))))) (q (q (q (q (w 0x37c0a2494b84b2 0x51622b82cc81bf 0x24b2166c4730a8d 0x1154516454784e6) (w 0x22462ea8890925b 0x28aa48fc915123d 0x177c00049db84e6 0x17862f080008bbf)) (q (w 0x3b2000c5dd0001 0x184407645dd8c1e 0x184630980ec8c1f 0xa02076c61501d9) (w 0x191c14046138c86 0xb1632982c48503 0x1742189c6590625 0x1b7c30445d18dda))) (q (q (w 0x17fe36a85fe8c13 0x180a2fac6bb0be9 0x1a2c16246038d16 0x17de31f85f6858b) (w 0x182a302c63f0c09 0x1b6c347460b8c7e 0x18fe36d864c8c2b 0x230cc6db0c31)) (q (w 0x1b7430940018dba 0x17c636785f08c27 0x183a321c6cf0d3d 0x1b3c322460f8d9e) (w 0x184635986108c8b 0x177a140c6b30501 0x1a0432445df8d02 0x178631e85e08c8f)))) (q (q (q (w 0x32072c0e50019 0x3ac00640f381e6 0x39e073800c81d7 0x32078c0f10019) (w 0x1de4006463d8eca 0x19363bf800c8c93 0x32329c7870019 0x1cdc00646598f06)) (q (w 0x1a2e3c0800c8d03 0x402006c6f30019 0x240804005800a 0x4063b381008013) (w 0x120a242c2750909 0x9d4243448384ea 0x12162498484890f 0x121a241c4930905))) (q (q (w 0x1fcc48444878926 0x1a7e13e848a8d1f 0x2722247c49b091d 0xeac50d46b38936) (w 0x3ae13e80ea8d77 0x192231ec26d0c79 0x1fcc08046498fe2 0x154618f85508203)) (q (w 0x194a326c7f70c99 0x1ffc32c46539006 0x1a0639f86808cb3 0x32345c7fb0d15) (w 0x97c4b1400d8dfa 0xb361b182cc8d9f 0x276a1b1c45b0ce9 0xc5c23a467581c2))))))) (q (q (q (q (q (q (w 0x26629380988dab 0x25a236dc2e114f5 0x84c3c546dd8162 0x29e2376c2590dbf) (w 0x7d445946f384b2 0x1d96245856e8e6f 0xa544fb80990f22 0xa5427587910f3a)) (q (w 0x231a3b3c7910f3a 0x1e4a3bcc009000a 0x2544372477f8676 0x1e0e1708a208f03) (w 0x11ec1ae83510a65 0x1d9e04c87670892 0x131e26384c9114d 0x28e2264c5a904c5))) (q (q (w 0x1fce0fd87878126 0x23ea484c04502b9 0x258e23d879d0f22 0x272637289510831) (w 0xc7c1ae86650f45 0x276e513878a8ccb 0x15da4e7c3a9139d 0x105a4fbc5710756)) (q (w 0xb8450cc8c10cf6 0x288629687929437 0x111423c88fd1215 0x2643c8879d052a) (w 0x2722515c7670a42 0x5f428e49c985c2 0x22ec532c5c5145b 0x29ee12782669177)))) (q (q (q (w 0x13b253fc35908f5 0x181c5154a8188fe 0x2a2617084169507 0x1e2a546c3930add) (w 0x24c3c54a8f811a 0x12142f086929523 0x2a562258a089527 0x2a5e004800512d1)) (q (w 0x99c10c8215033e 0x15ca54cc79d04ca 0x287a54dc1a906e2 0x11ec18f85c7011a) (w 0x102c5414a9d8892 0x2a0e5158a9d051e 0x11245418a6b121d 0x151c20c4a6b9456))) (q (q (w 0xcd400b805b0532 0x230417089510cbe 0xd4437a87930dca 0x1d5c3cd833d06be) (w 0x26423d87a1060a 0x29ac3ca8a2b0892 0x171c04b8a1e8133 0x112423d8449063e)) (q (w 0x29e4103889c943f 0x181c1e683f10e32 0x1e4418f8a4f0af2 0x26450f87a70f3a) (w 0x28ac224847b1456 0x243c18f8a66943f 0x28ac2248099143e 0x276c04687688133))))) (q (q (q (q (w 0x243c21c84230722 0x11ec21c8315063e 0x9142e349db8872 0x230433683bc943f) (w 0x1e5c4ed890d14d7 0xe443ca8a2b0132 0x10e418a842306e2 0x243651580990f2e)) (q (w 0x2643cb843908f5 0x1ce204cc90d1456 0x100c303490d816a 0x1e5c22e8a2093b7) (w 0x2a0e296897c94f3 0xe4421182f31315 0x26453c84391506 0x258a04cc7671456))) (q (q (w 0x26604c8a2b0cca 0xbce3c8879d11f1 0x1054332c9530779 0x23e628f87a08ecf) (w 0x1a6a4b1c1fd04c9 0xa7c25484130cf6 0x86c54b4a2b85c2 0x296253cc79d042e)) (q (w 0x1bcc3c64a838322 0x1bb6376878c8de7 0x25a254ec8cf04c9 0xbcc23c4a9f8126) (w 0x2a8e0fe82629543 0x2a962e085050a79 0xa7c1dd866b0d72 0x14a43cf87930982)))) (q (q (q (w 0x17040be890b0a4e 0xbcc23d833d0b8a 0xdf41d783cd0f46 0x1e7414a83e70f2a) (w 0x19ae04c87a50f22 0xf34553c37d14d5 0x19ac3d34aa98f2a 0x15e42b0466b9542)) (q (w 0x1a8632386a09557 0x1e743c882cd08f5 0x19ae33582f31542 0x2a7a357c6470d5d) (w 0x289c3c58423008e 0x1e7414a8aa1074e 0x19ac3cb82f30f22 0x2ab652a8968944f))) (q (q (w 0x24c3c581b514a5 0x11c05d89690f1a 0xe9c1fd87190846 0x19ac3cb8a271542) (w 0xbcc3c8879d052a 0x19ae04c87a50f4e 0xf7421189f912f9 0x19ac23c83e7074e)) (q (w 0xbcc3c8879d052a 0xb84332841885e7 0xdf41de43dd8f42 0x150a335c7950ccb) (w 0x7f42cc82690322 0x9940ba81a68b33 0x16642d2497d84d2 0x1b442cf86b50da2)))))) (q (q (q (q (q (w 0x27e611c82648b33 0x67c513c24104cd 0xbcc1fc8aa0955f 0xbce3c8879d052a) (w 0x1634550ca650b81 0x2ace2c685c09563 0xcd41b882db0845 0x230448c865f0782)) (q (w 0xfe423c4ab591e6 0x2ae610985b4956f 0x164a55dc60705e5 0x28bc2094abd83ca) (w 0x2afe0c88266945f 0x112423d831f1379 0xbcc14780990f3a 0x2b0e21285849583))) (q (q (w 0x2af62e08abd0b8d 0x22342e2889b1459 0x1e7414a8589084a 0x1e943708ac58f22) (w 0x151a563c7a3068a 0x13cc43d82a1007a 0x1d5c3cd82e11392 0x230432f86e50d4a)) (q (w 0x2b2629387a09393 0x1a444e4c4851392 0x11a426584270c8e 0x230444588d50b3e) (w 0x1e3c3cd879511e6 0x128c3c983450f4e 0x184c32782a89597 0x167c43d84cb002e)))) (q (q (q (w 0x23cc460888b0cbe 0x1e409b8074959b 0x162c12b83030012 0x14c2e085c70652) (w 0x1e6c2138acc80a7 0x128c18287a30f1e 0xb841db87a7123a 0x19cc20b43038f2e)) (q (w 0xb8418184690d06 0x1e5c56387a3068a 0x1e9c48e8acb1592 0x1e5c56383050f46) (w 0x94c39c43038f26 0x109421585c50653 0x230446a8469158f 0xf2a565c7a3068a))) (q (q (w 0x2b4614b8acf86e2 0x1e4c18185791595 0x14c37a43038f2e 0x1e7c36d833d068e) (w 0x109421587390a42 0x1e843cb87930f3a 0x1e5c17084170a2e 0x230432f86e512a2)) (q (w 0x133a029c7930f42 0x15bc34e848b0946 0xaf419f83710c26 0x162456384690826) (w 0x4b402982950736 0x222c4a888d50b3e 0x23cc37288c1113a 0x1e743c887a105c2))))) (q (q (q (q (w 0x1e5c3c9878f0f36 0x1e9c28f85350f4a 0x244c4fb40538f2a 0x8e4276829508fe) (w 0x171428285170f1a 0x1e44212888d147a 0x244e17085790f3a 0x13cc27681670a1d)) (q (w 0x191423f86ad158f 0xdcc1a1833f0ade 0x244c209846906e2 0x17ac4a886a511aa) (w 0xb842e886e51182 0x15e429a878f0f36 0x1e4c3ca805311f2 0x171a029c7a50f2e))) (q (q (w 0x109428b891384a6 0x2a02569c42b0e72 0xe34446856f0a0a 0x1e4456982950b12) (w 0x6942aa4a818f3a 0x11fc2c4856e95a7 0x141428b84ed052a 0xcf41a386f515a6)) (q (w 0x2a04209846906e2 0x1a9446a859f097e 0x1b94460888b12a2 0xb843ce879111e6) (w 0x2a5e3ce8a969503 0x1e921c3c6e7070d 0x1b9e3d388f91502 0xa541c685210ec9)))) (q (q (q (w 0x109444689ab0a2e 0x104a3b2c79d0f22 0xac43d0837105c2 0x1484372851f12a2) (w 0x15e43c987650f22 0x1e4c18180530dce 0x171a029c7a50f2e 0x1e52124c4250492)) (q (w 0x5c1544303954e 0x8aa373c87b0553 0x3b43c6823902ca 0x15e42be8a3d0b8a) (w 0x1d9621287570f36 0x120c3b284110ac1 0x193c34886e705c2 0x133426586130c8e))) (q (q (w 0x1e6c29e85410982 0xd1421384290f1e 0x23cc36185d10bd6 0x225c35a88c10cbe) (w 0x1d9628289128dcf 0x10941db87a70dce 0x1e7a4d5c42b0e72 0x13b42408a818a42)) (q (w 0x244a553c2e10a0a 0x10ac56ac739084a 0x144455387a095af 0x1b943528ad715b3) (w 0x1e4c3cc89ab0f46 0xd1437049ab8606 0x167c09684ce95b7 0x222c2408559113a))))))))) (q (q (q (q (q (q (q (q (w 0x1a743568ac711e6 0x1e0c1bc86130c8a 0x23e437286a505c2 0x23542348343067e) (w 0xcfe3c7879b1182 0x26ac3d38adb0f46 0x13b2267c7930f32 0x14443d082e10902)) (q (w 0x133c029469d8a0a 0x29ca029c7970f32 0x114414a44cf87c6 0x86454b48f9889e) (w 0x25e24d5c24d04d2 0x2b763d38ac7899e 0x2b6a029c79900a6 0x2b7e3d18799079a))) (q (q (w 0xc0a358c5e30d61 0x1e641e686e7076e 0x1b9e3c987a30f4e 0x141444683af1579) (w 0x1b9e21285570dce 0x2b2c4db85791599 0x1e8c3c7879b112e 0x141444d87a105c2)) (q (w 0x26de3d283b70f4e 0x2b34570c2e11591 0x109c214878f0f36 0x22342bc891d0946) (w 0xa3c20383b7136e 0x109c37387a5158a 0x1e643d18adf0852 0x1b9e1e687930f4e)))) (q (q (q (w 0x1e8437286a5154d 0x14d419f49b78a22 0x241e1d68906867f 0xf343d3833f0f31) (w 0x1a9437584ec954f 0x16241d382e10dca 0x226c28b87a1052a 0x1bae3ce87910a0a)) (q (w 0x241c206808f080d 0x1e4c55387a50dd6 0x1bae3cb80530dce 0x26dc44dc9071579) (w 0x94c2e249b78aae 0x145c14a8589154f 0x244c3d2879d0f22 0x10942158739136e))) (q (q (w 0x1e6402986e70dd6 0xaa2029c7970f26 0x118c30983350c9e 0xdf420c46e787be) (w 0x118419580528dd7 0x2b1c56d49b7881e 0x94c1334ac58f4e 0x14142a08191159b)) (q (w 0x1a5435c8557157a 0x10941a289b70516 0x26de562842b0e72 0xab456fc3970795) (w 0x1e9c56e833e95c7 0x99a19fc9b70f46 0x1ce41298ae5834a 0x2b9e06c80d50dea))))) (q (q (q (q (w 0x1a743d082e10dcd 0x10a43c7879b0a22 0x1a9456b83d3084e 0x1e9c46086e50cbe) (w 0x1a764db87a3067e 0xac2373c2cb15bd 0x170414589070756 0x1e4456c8521137a)) (q (w 0x19ac2ab832b0f3a 0x2304372866d0d4a 0x26dc3d1833f084a 0x85454b433f8d3a) (w 0xaa419a466b8432 0x1a7650d87a08553 0x2b144dbc51f0f45 0x19a44794ac58d3a))) (q (q (w 0xa841df4669853e 0x1e7c57082a895af 0x193c3d18345076e 0xaa63c7879b0c26) (w 0x7562d281d50afd 0x1b2415484c1112a 0x197c02982b50502 0x1e8c47988c11116)) (q (w 0x1e9c195878f0f36 0x109c214840f08c2 0x14e56e833f158a 0x14a154c38d0add) (w 0x16241544ad98a42 0x7560ea859e8553 0x2a9e44e8579154d 0x694135c25304d5)))) (q (q (q (w 0xd1c37a8aa703fa 0x1b240ea84a5066a 0xaa414a82b50502 0x1e8424582e109da) (w 0x1e4428285110a2e 0x1e943c7879b0f3a 0x1ce42138429084a 0x1a94479888b0856)) (q (w 0x1e7c460865f0dca 0x1e9c0298ad91226 0x2b142158739084a 0x21ea029cadd067e) (w 0x1e7a252c3bb0822 0x1e6c32386911392 0x129414c829f0f1e 0x23cc46089190cbe))) (q (q (w 0x1e8a252c4270852 0x1e5425289c99502 0xcfc5628add00a6 0x144427887a0954f) (w 0x8e43714ad98a0a 0xf456c85c70492 0x2b5c19a83430a8e 0x1a9432f83bb0822)) (q (w 0x1b9446085eb1232 0x2a9c14f85d111e6 0x14c3ca84a50f46 0x10a421287570f36) (w 0xf656e833f158a 0xcd2029c58b0ae1 0xbfa19fc30d0612 0x2af414784a58a3e)))))) (q (q (q (q (q (w 0x19a43ca46e38f22 0x26ac54c466992f2 0x1c6406b86f5034a 0xa641df49ab95ce) (w 0x10d433f86451533 0x19a63348a80954f 0x1b8c2e083ab1579 0x2a060d08a968dc7)) (q (w 0x9941348ac5849a 0x2b5e06b86f511fa 0x9ae2a0819104d5 0x1ce45538ad98622) (w 0x1e3c3cd81fd15ae 0x19aa56ec345084a 0x2b5c076871902c6 0x1e6c553864701aa))) (q (q (w 0x2a9e21287570f1e 0xef2570c255152d 0xc4418484ed0ab2 0x15f426684cb154e) (w 0x246456e889d0b4a 0x1b9435288f31116 0x235423886950d72 0x10d2553c3451182)) (q (w 0x2b6421ac6450cfe 0x7f433fcad70e72 0x2b66212878f0f36 0x72c10c88fd152d) (w 0x35456b857f0e32 0x1e6c32384350d96 0x15ba56ec4250f1e 0x11fc1de8ae986e2)))) (q (q (q (w 0x2b74188830909da 0x2a6456c889d0af2 0x149c3d08aa70f4a 0x1a9447989190f3e) (w 0x11c434a86b90dca 0x1e8c1a288c111aa 0x1e9c3ca89790cd2 0xa7c1df4669807a)) (q (w 0x25e43ca86691533 0xef2334c8f31232 0x23cc48c8669073a 0xe12334c79512f2) (w 0xe162b1856100fa 0xbb2553c1a504d1 0x11c2176c335007e 0xb7c21a89ab065e))) (q (q (w 0x12042b084ed0af6 0xa5415a85210f3e 0x1e8417f83710716 0x141428885190a2e) (w 0x1e6c3ce87910dc6 0x10943d3832b0f1e 0x1a9447986c30cd2 0x1e5c46088d50dca)) (q (w 0x19fa16fc557007a 0x22742cf81fd0996 0x222c212878f0f36 0x11c434a86b911e6) (w 0x1c6233fc8c111aa 0x19ae06a8ad70cd6 0x228c2e2817d0652 0x11c4212867f0af2))))) (q (q (q (q (w 0xca646088d5068a 0x1ce40fe850504d5 0xe6c218814d157a 0xb7c3d183450652) (w 0x222c21287a70aae 0xf434a86b911e6 0x108c023898a829b 0x10940a687a50722)) (q (w 0x133c01e87970cd2 0x143201ec6690f4e 0x53629e85430622 0xc24276426b8982) (w 0x190c35642df8622 0x2a6456d89c88653 0xf43ca88f31232 0x190e5738a728a1b))) (q (q (w 0x285a334c2ad0795 0xf456d87a30c86 0xf63d38ac70a1a 0x71a286c16f02b5) (w 0xe5453b464383b2 0x18c423d467f851e 0x26ae1ca84228dc7 0xeea4e4ca510f3d)) (q (w 0xdc41dd4a51853e 0x2b6618a89aa94e7 0x1e7a56ec16d1211 0x149c3cf4aeb9532) (w 0x99406780ae95db 0x279e4f386e2819f 0x2bbe14582c715bd 0x11f2571c28b15c5)))) (q (q (q (w 0x2b0c3cb4af195de 0x2b063b98ac09587 0x2bc2579c37d0b09 0x1e5c579879507da) (w 0x2b0421288fb0876 0xf43cc879d0f22 0xe5417f4ac18f4a 0x109428f869c95eb)) (q (w 0x2643b9843b0f2e 0x2bde01e87991582 0x185416e86ab10f1 0x272414f8487066a) (w 0x1e7c56085570f4e 0x1e545678ac29393 0x14f42a181691392 0x1e84293879f0982))) (q (q (w 0x11f419e82c71436 0x10ec3cb84250f4e 0x1e6456080990ee6 0x1a5435c865d007a) (w 0x2baa4e4caf70f46 0x286e47989190a4e 0xf341f687950d3a 0x10ec3cb84251392)) (q (w 0x1e6456080990ee6 0x70c0fd403d807a 0x22604480ae8d3b 0x2ad24a7c8d5129d) (w 0xd14293879f053e 0x27263cc851f0f46 0x1e8c1a2894f1181 0x874553494f8a3e))))))) (q (q (q (q (q (q (w 0x35c06a86f50e32 0x253c01e8ab5921a 0x22c526494f884a 0x1e8c56d83d50e32) (w 0x1e644e48425129e 0x1e5404a8a4c929f 0x195449c494f929e 0xd144db42ed85da)) (q (w 0xc410e80ce936f 0x3541e686f50e32 0x1e5a018c46901ae 0x1a84268494f929e) (w 0x2726109826289a3 0x1e8a560c17b00f1 0x170255ac345156a 0xdc42bc82ff0a2e))) (q (q (w 0x2a42561c5670ac6 0x29343c68a91836a 0x23cc3618ac30176 0x1e8c290879f0902) (w 0x1e841958791068a 0x4ac16088a69587 0x171c282853d0a82 0x8a411c823d0476)) (q (w 0x10cc049878b036a 0x293405a878d0e72 0xe8c29087a30176 0x1ae446a846f08e2) (w 0x1b9434a88c111ca 0x1e943ab878f0f36 0x26942b14aeb8f2e 0x29343c68a910452)))) (q (q (q (w 0x1b9436188e50176 0x2bac3cf848111e6 0x1e5c3d087a51586 0x19ae47e866a949b) (w 0x1e6452680b50e72 0x1c624a7c94f0f2e 0x2a462da8a4d843a 0x2b6c23783cd01aa)) (q (w 0xd1401e88c111aa 0x7f41e685b29587 0x16bc2dc8ad295d7 0xf343d186f509b6) (w 0x285c19e8345068e 0x235401e842508de 0x2ad40184ad39182 0x1ce446088d515a6))) (q (q (w 0x253c21289290886 0x1e6401e879d0f22 0xfa414a40318f2e 0x1140ad43e987e6) (w 0x10141fe8294929f 0x2b4e10e8268956b 0x21f61d6831d10f9 0x2a5a57bc1dd152d)) (q (w 0x16bc2da858f043e 0xf4438c814d097e 0x11bc23883a307aa 0x16d20a6c78f0f36) (w 0x4ac268421f843a 0x4c40fb811e89a3 0x2a9257cc4bd003e 0x16c2552c4bf0b4e))))) (q (q (q (q (w 0x171a57dc58f041a 0x140a57ec515048e 0xbc428985c70466 0x2c060e3823695ff) (w 0x26aa581c5270919 0x10ec23c4b0585b6 0x2c260188797160f 0x2c2e47986c30ac1)) (q (w 0x2c364d5875908f5 0x27bc1fc83ef0872 0x1e443cb80311612 0x12b2018c03d0f3a) (w 0x2bcc3d24b09897e 0x1e945798030961f 0x145412b85c695e7 0x17144ff8ae09623))) (q (q (w 0x2c4e10d85b495c3 0x1e8c282853d097e 0x1e8c1a289130a3e 0x2b842c78a970a3e) (w 0x109421587391622 0x225c35a803d0f32 0x29e42da49138062 0x145429e84bf15c3)) (q (w 0xf843574b158a0a 0x1c64182887907b6 0x14f4047829502d2 0x1e4425f84e10a86) (w 0x1ad43c7879b0f3a 0x225c1a28adb007a 0x163c2c68a9715c2 0x1b9c27146af807a)))) (q (q (q (w 0xb6c0b685028dcf 0x2b7c14b887b04ce 0x1b9c561873904ae 0x13a42c686af01ea) (w 0xd1458a88c10cbe 0x103c246851f0f46 0x1ad44898af30f2a 0x1e642938031112e)) (q (w 0xa2c37346af807a 0x1abc2d789ff0bce 0x244c57987950a3e 0x103c01e879d0a4e) (w 0xa3c17946af8062 0x19b41e046e78516 0x149c3cf829f1182 0x244e3d2803106fa))) (q (q (w 0xc42078af11575 0x1abe35789130f2a 0x95e12a8257152d 0x95c2e4858d15bd) (w 0x10ac39c86eb0f2a 0xa5c20787a5084a 0x14f428284171227 0x13643d1834510f6)) (q (w 0x1e64170803d09aa 0x197c44b86b5097e 0x1abc3d088c10cf6 0xe0c2f04abb8062) (w 0x192c3c68419029e 0x1e6c21484270492 0x141427987570f1e 0x2b3c3c14ac389da)))))) (q (q (q (q (q (w 0xa8c14d87951586 0x12042548297053e 0x1a5c3528abb0f3e 0x230447986e50cf6) (w 0x1abc3d082e10f4a 0x2aee25f87990062 0x150429e82bb09a1 0x14843d1834510f6)) (q (w 0x16543c7879b0a0a 0x4c425e44d18946 0x1e8c43d82971226 0x10a42da84d10a42) (w 0x6d436f44d1884e 0x16bc2da85790ac6 0x13b428282490f1a 0x1a94268879f0902))) (q (q (w 0x1ad432f867b0d86 0x225c46088f30dca 0xb843c8848f0f4a 0x1e6401886af0f42) (w 0xb8450c8abb007a 0x92601886af0f42 0xa5c14f8adf0f29 0x1b7e47d847889a3)) (q (w 0x135c12487910f3a 0x19ec3754913807a 0xc417087a51182 0x299a375c6af0f42) (w 0x2be447d8297148e 0x197c375879515c6 0x123c207879d1182 0x1abc3d082e10f22)))) (q (q (q (w 0x92448985b50062 0xca428746eb807a 0xc3c29c81670da6 0x12a427684f3057a) (w 0x197c34b86a5066a 0x134446088f30dca 0x1b9c375879f0902 0x1abc3d082e10492)) (q (w 0x103c01e85950f36 0x12f2124c7a50062 0x2c4439c430f878e 0x28ea194c4250856) (w 0x10ac39c8acb0b56 0xc429087a315b6 0x1e6401e8249079a 0x2b6c57387a28d5f))) (q (q (w 0xdf452846d388da 0x11a406a8ad48dd7 0x1e6428989b708e2 0x1e741f488970d06) (w 0x1e541fb87190f22 0x1e7c460866d0dd6 0x1e9401883cd0d5e 0x1e62489c249007a)) (q (w 0x1c6444b86830da6 0x19b4375879507ee 0xf34357879f1182 0xf412487a50062) (w 0xa8c14d8ac28da7 0x2b0a151c48105c2 0xcd42578343002a 0xb8424086d30546))))) (q (q (q (q (w 0x1a5c35289130f42 0x23cc372865f0cf6 0x1e64357879f1182 0x2aa2151c7a50062) (w 0x92401e82a307de 0x243a018c0310f4a 0x145c29942499252 0x14142e142a3911a)) (q (w 0x7741288a968687 0xc8c18c84228d5f 0x2236220890e8da7 0x244e1c886d307d1) (w 0x1af456b88d508e1 0x95c1a28aa50e72 0x16b426a84d90f46 0xf3450d4257879a))) (q (q (w 0xa7c539856e8b5b 0x285a4dbc79f0916 0x1094228873901aa 0xfdc2898719121e) (w 0x1e643ce879107d2 0x286e018803d079a 0x1e52523c3a70725 0x1e8a2d6ca1b0b5a)) (q (w 0xf343cc8adb0a42 0x1e642908aca9437 0xc401e8583079a 0xdc4151878294a3) (w 0xfa4528848b0ade 0x160c195879d0f22 0x16b43d08031007a 0x1e5452889b68547)))) (q (q (q (w 0x1e44460866d0546 0xc401e8583079a 0x244c44642a38b5a 0x29e42d8488d87d2) (w 0x243c2e2817d04ae 0x160c3cc8a1b084a 0x2a2a12bc03d0062 0x122c14f856f06e2)) (q (w 0x22343ca82570f3e 0x160c2d682a30f2e 0xc43ce8791079a 0xa7c5764257807a) (w 0x14f435783428547 0x1e641a288970d6a 0x16bc25f85b313fe 0xf401882570b06))) (q (q (w 0x16b628c85c28687 0x1e842458ae90f05 0xd0c3d184d50f22 0xc412b85830b5e) (w 0x145c487488d807a 0x244e1c78929052a 0x15bc489888d0f2d 0x135426d851f0916)) (q (w 0x1e743c883430f46 0xc412b85830b5e 0x5f457b4343807a 0xd0c212890f0b8a) (w 0x95c2c189ff0b66 0x98a12bc03d0062 0xb1c23e43438482 0x244e30a85dc911b)))))))) (q (q (q (q (q (q (q (w 0xffc2c185cb0b5d 0x95c01e80310132 0xf609c84e28063 0x262a12bc0d51219) (w 0xe9c45845cb9466 0x24362e58a169163 0xf343cc83f70e32 0xc0e1e687a50606)) (q (w 0x1c644dbc257142d 0x26aa50dc3cd07ee 0x24a414a8a3385de 0x26da202c40507fa) (w 0x286c2028719079a 0x1e743c883030f2e 0xc0e3cc80310f26 0x1016145858d0bcd))) (q (q (w 0x1e2a486c90d1521 0x84c2f089b78222 0x11bc29c84ed05ce 0x19c448683e50b96) (w 0xde41c1864b0c26 0xc142bc85b50ac2 0xa542f384bf0986 0xa5c15584a9095e)) (q (w 0x1e8c240840515be 0x14b429187a10f3e 0x1a5c36186a50a52 0x225c47986e50d06) (w 0x1e3c3cd879d0f22 0x165401887930eae 0xc0c1db87a5081e 0x12fc10f43798f32)))) (q (q (q (w 0x159c0e7858087cb 0x163414a44c38ac2 0x15e410e85b28ce3 0x14542e1490d8ac2) (w 0xde458787949437 0x2946558829486f3 0x2882533c28f1465 0xb442d74a738062)) (q (w 0xec0db85e09517 0x262c32885670f16 0xf2c15383710122 0x12ac14b82b90032) (w 0x1e543ab878f0952 0x11a412b871907ca 0xbdc4c5409188de 0x1e4c25482970676))) (q (q (w 0x23cc34b87950062 0xf2c4d8842285ef 0x15e416d856106e2 0x12fc29c85af09da) (w 0xcf429187a305ee 0x1a5c36186a50122 0x225c47986e50d06 0x1e5429487a10902)) (q (w 0xc43c9879d0f22 0xa52048c7a50f2e 0x1dfa17bc9291566 0x170a328c2970062) (w 0x1dfe28285b30d5e 0x7ec3c581090ce9 0x16a42b085630352 0x1424270877f0af2))))) (q (q (q (q (w 0xbbc27682950a0e 0xa74081865105b6 0x1e4425f84a90956 0xc43c9879b0f3a) (w 0x23cc36186970902 0x4263d286e50d4a 0x16a650b83d51499 0x16d42d482571499)) (q (w 0x148c3d184050212 0x24429487a10f3a 0xc43c987970f3e 0xee41f284a88213) (w 0x95c38c890d0773 0x42419e846f08d2 0x23cc34186970d86 0x14a43d08481112e))) (q (q (w 0x1e5c539879f0122 0x1e64018879306f2 0x1502048c3030f4a 0x4dc04441098cae) (w 0xc0e06b86f484af 0xde614a85131579 0x22c21f2c03114d9 0x193c15345a9875a)) (q (w 0x15ec25586130032 0x2474260834d0696 0x1e3c3cd87a313b2 0x23cc34b879f0062) (w 0xc43c984690a46 0x1e7c44b86830902 0x1e9c26783b70f4e 0x59427744cf8f4a)))) (q (q (q (w 0x49c07685090a7e 0x15f42d284ab0c8e 0x13041a6834b0af6 0x1e3c3cd87a3123a) (w 0x1b4435a84810eae 0x1a944798697112e 0x148c093c79f0dca 0x1e4c267897908d2)) (q (w 0x1e9c44b86830062 0x193a0b2c7a50f42 0x29cc0b244cf8c26 0x246048879907ca) (w 0x2b120b2c24d152d 0x1bd41348265033a 0x11a42d2834f03fa 0x59612881648c27))) (q (q (w 0x2a72327c28b08a5 0x84c1324651848a 0x1dfe10e82648ceb 0xb642e1817f00e9) (w 0x27fc2f38a790d5e 0x1bd41fb85b30b5e 0xcf41a787190a5a 0x227c23684690b96)) (q (w 0x1e8c01887930f3a 0x1e6404887a70b06 0x106c532890e8b97 0x29aa357c58305de) (w 0x29cc245856f06e2 0x160c1f285cb0f2a 0x172e04887910f4e 0x225c34186d10c25)))))) (q (q (q (q (q (w 0x29cc3d1879f0982 0x7aa2e5c7990b96 0x104c3cb461383fa 0x19ec19d82db0d5e) (w 0xdc401887931182 0x122c16582d10ade 0x16bc1f28a730bce 0x1e743c887a70b06)) (q (w 0x2462e583cd0122 0x1e642e58595158d 0x68c54b40918122 0xa2414784068b97) (w 0x1abe0ec81c4880f 0xc43c985230121 0xbae18382ea8123 0x1b2a458c4d70b5d))) (q (q (w 0x6a42b8490d8c8e 0x14f432b84709363 0x12ac00c84a894cb 0x10442768ac30a72) (w 0x1e7c24081270986 0x265c35288c10cf6 0x1b2c47986970dca 0x1e6c3d1834d0c8e)) (q (w 0x1e6421484270f1e 0xf943d04a6b8122 0x225c341847114d6 0x1e9453985230f32) (w 0x29ae01887930f2e 0x10445618097136d 0xb042d785790ac2 0x12a425787a7097e)))) (q (q (q (w 0xf34048879913b2 0x1a94460867b0902 0x23cc34b86e5132e 0x2b3c26142c18f3e) (w 0xa9c00c84ab0982 0x24e4323863f0d96 0x1e8c16082970572 0x109c214878f0f36)) (q (w 0xc43ca87990122 0x1b944cb8481079a 0x148c3cf88f30d2e 0x29ac1f287a10a5a) (w 0x1e5c3d280310f26 0xb0602383008573 0x18fe14785171579 0x225c34186b50299))) (q (q (w 0x13a419485230f46 0x2443cc80310f26 0x1b944cb84c2829b 0x1e7c0a687a10902) (w 0xf4432386cb14e6 0xf3423183d312f2 0xae41db837d14d6 0x1e6c3cb8429084e)) (q (w 0x1e9404887990f1e 0x17840a7878c829b 0x641c28381048a 0x170425484ab0af2) (w 0x13b428285390b8e 0x24e416d866109e6 0xdc41ce84230c96 0x10943ab878f0f36))))) (q (q (q (q (w 0xae624082df081e 0x15841d2890d0985 0xb7c093834d0572 0x1a944cb869708e2) (w 0x225c37288f30d06 0x148c3d087a30902 0x1e643c7879b0a52 0xc43c9814d0122)) (q (w 0x49e3d28a730f3e 0x1e9a15cc9311559 0xa5c15589d90bce 0x10842b0833b0af2) (w 0x1e4c3ce82b906e2 0xee426142ab8062 0xf5432387190d96 0x1e544bc83d307a2))) (q (q (w 0x12041e6878f0f36 0x28b2194c79f0f4a 0xe762e285c1063e 0xaac1b885610af2) (w 0x1a5c16f83290572 0x1b9447986a5132e 0x14a429187a10902 0x1e7c09383cd0746)) (q (w 0x1e4c3d2814d14e6 0x24421287990062 0x160c48e87a6824f 0x1d9429e414d8af2) (w 0x1e8c26088970d6a 0x118c2158739084a 0xaae04887990f3e 0x8e43c681a90ed5)))) (q (q (q (w 0x10942e28a3d0ae2 0x122c3cc8091024e 0xaac3d342b98f22 0xaae0938583029a) (w 0xae2194c28f0a39 0x14a429685230556 0xaae3cb80310f26 0x10941c889311315)) (q (w 0x1e4c15581270122 0x195c2a142ab8062 0xee61a7893b0573 0xf542c18a4d0b65) (w 0x118e3ca83cd12f2 0x6a4118876b0f19 0x5342e285710472 0xf942b0c48b0a46))) (q (q (w 0x49c1558a7308c6 0x1e6401887930f22 0x69a093c091084a 0x94c13282670432) (w 0x1bd406c871911fa 0xf9645685a48557 0x99c2e281e11501 0x118e12988fd04ca)) (q (w 0x1ce2325c08b12d1 0x1ce4155866b08c6 0x109409385230cd6 0xc43c987990122) (w 0x104c4a983c08123 0xaae471822a824f 0x27bc1f784391355 0x195e1ff899088c7))))))) (q (q (q (q (q (w 0xc43c986e71206 0x19ae04887910f3a 0xcea1bcc8fb06f1 0xbcc47d89bd0632) (w 0xc43c986e71206 0x1d9604887910f3a 0x1e2c456c1a903f5 0x1c641be82070ace)) (q (w 0x1d941f684010f2a 0x169414b810303fa 0x120426089d90956 0x1e7c34b86c31116) (w 0x14a429688f30f42 0x1e4c3d1866b0f4e 0x1e5c3d280910062 0xc43c98523079a))) (q (q (w 0x1e4c373890308fa 0x2443c8879d0062 0x122c0a68a8c8cd7 0xf341f685290a5a) (w 0x1b9c01887930f22 0x536048866b0132 0x11f2335c2db0675 0x1e4c3738903029a)) (q (w 0x2443c8879d0062 0x53601887930a46 0x3ec0be859313bd 0x10ec4f78abd0a3a) (w 0x108c1e1833a8ecb 0x11d43b282ef1356 0x240c0a6843b0a52 0x2443c8879d0dce)))) (q (q (q (w 0x1e4c29180310f26 0x14b42b043c38062 0x11d429483cd0786 0x1b9c481814d0876) (w 0x1e4401887930122 0x59413240318f3a 0x5362c785b28123 0xa540b283230b85)) (q (w 0x1e4416a84dd0b4e 0x19c21e1c3ad0f3a 0x5942e385c50a2e 0x1e743c884db09ba) (w 0x19c61d982948ac3 0x15840b2831d0b86 0x1e44168854f09ba 0x16ec131454f8f3a))) (q (q (w 0x59426485c28ecb 0x132626e85450a9a 0x2a5c2a2c58f0b61 0x15360cf81a314f2) (w 0x146453c87650b61 0x21f42d747658a9a 0x16ac13448e38b82 0x1e5248ec5d50f4e)) (q (w 0x28bc14a837d15de 0x5942e38425063a 0x120448e85b50436 0x15e42c1858d0f4a) (w 0x15343b2855511c6 0x1e7c3d082e10992 0x1e9c3d185210a3e 0x1e443cc85d50bae))))) (q (q (w 0x24763c987970f3a 0x1e4432bc65708f9 0x4e413449538f3a 0x262e2c585c492f3) (w 0x11e24c8c58b0b85 0x1e444dbc631088a 0x165c51749d98f3a 0xb84240837d1456)) (w 0xb2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(14,109412682498185),(17,381132868086438622484051445136945460682762),(24,783696710215385134),(25,7822338328240803946633),(30,1080992019110232241),(41,133605830860978),(68,65289816507438526236926088),(72,101166748074030),(76,1094498417932353582),(103,995414277253963912),(111,2170465435547780508135207559380998),(114,106663836205190),(115,106664104640646),(116,12483739827),(117,15234842758),(118,14905419600110310195234),(119,106663970422918),(120,106664238858374),(121,106664775729286),(128,107214464712872),(132,13023977838920902246448),(137,10847144912192706764806),(143,819750800968704134),(144,8486331036855090659496),(145,1035927981128999046),(147,28413151371728748513148998),(153,8855486620552901755047),(162,38689205292383034577305632),(166,136903694680245),(173,837765199746654346),(174,1053937981860438154),(175,1053944578930204810),(176,1053944579064422538),(178,103915527143470),(221,282280554095039643588122443794),(226,102266796671155),(227,133053122248883),(228,133053390684339),(234,931043344366741608341088960596),(241,1035945575462789254),(271,136904768684185),(292,75264598451605360051028162),(299,534854176828936418478844510361),(309,4103511361208363789542352484517682080536657986),(320,14794739153262386675778),(337,8670753388812709716014),(339,12027664488512367419398),(340,133605831139541),(341,1562783159585038378),(344,69521204589670402503540930),(345,1843295),(348,13023977838920633810992),(352,128657491853515),(354,129661131472797063147208712),(358,8892357587952666812610),(367,1630361895557636173),(372,12175256455500821782538),(373,262467771954377678683050688518),(374,3724368744495445259213762556098501381221564482),(377,8301953677456122576942),(379,75264340161154582289383618),(382,981897982156300426),(383,70730278001252019864174786),(384,1053962173263995018),(385,6420115509326666539037),(391,8560329705974532858022),(393,124523344331401877609070604),(404,1080994218402029740),(415,12322848430735546228806),(417,102816686669997),(433,34760011924705550136705079),(439,1080987070167130256),(444,614091408168631960482851913922),(450,916177787583101432530488442964),(451,2312442308819152052944432278290450),(452,12470512453668838203410),(457,119861130461395),(458,133055269994707),(459,133055538430163),(460,133055538446547),(462,1099010266179010769),(474,8523422686684984516783),(476,2596428235151942711924780267995153),(481,75264524651114417905582126),(494,4746514678801276656269123908132910),(498,38690090808160015501213752),(500,9187505488733838868674),(501,8412692696941886718105),(514,9187559539077065408725),(515,1117015867454570701),(538,247616118703174372530829410332),(539,8670983144970466771151),(561,5050919223205353798890578637308098),(577,194620672491619),(578,194621209362531),(579,194621209395299),(581,128658297348290),(582,16242229475),(583,133056612294850),(594,72845898185577620919910594),(609,112443752355270242096283730),(611,20106703344301110340738612848971055138),(612,1121528814004191278),(615,12064621030353373036610),(616,4908882931230649130755284426874926),(617,13282196226605859799080),(625,1080992019110232232),(626,1117020816129196200),(627,1117024664621220008),(629,15101239507),(646,851282595832750218),(647,1639371844329504812),(654,1080994218401956012),(674,136904768422069),(675,2028466291749516060052333485178886),(678,9187564043772781510702),(679,9187564044324684808238),(680,1067481768574460076),(688,9187564044325423005742),(703,1675403390463148084),(704,1675405039931916340),(706,4722789871818260496446),(713,1117027414004367540),(715,21436255888352361904460009154431082575),(716,124524082331787358938792016),(724,1058466323519676623),(726,134156593365165),(741,8892141388779387977774),(744,237503102304318),(748,14351864145614343323654),(749,1418667971173564454),(750,14315123789751604543522),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,1026944424864284875),(755,75264635363109006095352008),(756,2810167),(757,3547451),(758,12349481133),(760,3252489),(762,3481873),(763,3547409),(764,3252501),(767,3449113),(769,3514649),(770,3547417),(771,15101264077),(772,3416349),(773,3547421),(775,14647165183078376472610),(776,14794739135668052885538),(777,11437814525719537401894),(778,3187043),(779,38689205310397983312445510),(780,3186983),(783,3481903),(784,3547439),(785,1116996073896181912),(786,1121515066820534441),(788,2454451368833296749082463522988049),(791,3547447),(792,8892357587952331268290),(793,2580783),(797,13872496542762679066649),(798,9262121027),(799,1117025764669882573),(800,2028448957264014187361744988487686),(801,133053592027315),(802,14647165200672710262850),(803,14942313105852063088706),(804,9262121061),(805,95667780403246),(806,126453099315302),(807,8265136760399987286172),(808,12550766745),(809,133050169081970),(810,3187019),(811,1121521666642018498),(812,131950657454192),(814,3481935),(815,3514703),(816,3187027),(818,12618090912057635045463),(820,1040450275608510665),(821,114363102445643),(822,3514711),(824,9039931538342447481026),(825,3383643),(826,16711647415),(829,3514715),(831,8929282601297611768013),(832,85771169087516),(836,136905573990583),(837,128652122570858),(839,15369060486),(842,233105055793214),(843,3449191),(844,15101239504),(846,1094477526137757862),(847,15705358563),(848,13318999627365622546498),(849,3383659),(850,3416427),(851,264948790558054204299589312554),(855,103916332564659),(856,13466573562360965169186),(857,15235301551),(860,3481969),(861,136355885244595),(864,3039535),(865,3449203),(871,1026924631171670191),(873,130306826453197),(874,1013428677374484683),(877,826976288808761382545797021775),(878,95668048805934),(879,1026944424595751106),(880,38689205319407381657550910),(881,8892357587952868163778),(882,228707009282110),(883,1013427025824710702),(884,871548477452536443168008896591),(885,846785747288966696202599587919),(886,9187316319954550644782),(889,968376186143498286),(907,83572145831960),(923,12483764403),(940,1026940026280878283),(942,102816552108086),(944,6863022058668063973434),(946,9187564046525251567662),(947,3468402267056799146066),(948,1117016417008984216),(949,4722789855323505516594),(951,1507501),(953,15101296841),(955,1008905283852566574),(956,8412589094907325808808),(957,119861130412127),(959,16711647385),(960,190773858123838),(961,316944992291134308760995618878),(963,1035928531488850087),(964,136348703965304),(1017,8486331036855090684078),(1082,1094495120471548102),(1083,8264925050529462878257),(1084,1639370194860736556),(1085,12322934001327489499206),(1086,1026942225639678146),(1087,3383655),(1088,11474154063415671603238),(1089,2941231),(1090,9150621011627119288416),(1091,9150621011629736509529),(1092,9150666047626010296409),(1093,3449209),(1094,123709555286215),(1095,15101288649),(1096,2454451367624149564049094705676313),(1097,2596448045819348736853068325781536),(1098,13872496542763753201752),(1099,227057741840446),(1100,316949223900419811094125010982),(1101,1117025764334338265),(1102,38690090862203211029659704),(1103,194072393007166),(1104,38689205319405182097276960),(1105,15839494261),(1106,3383611),(1107,2028448957264014187371642338213922),(1108,3481959),(1109,1914086473058533414),(1110,101167352037427),(1111,316949224343254281396377288766),(1112,1121530463137759433),(1113,102266998014131),(1114,316946806196426614562297086022),(1115,38689795660254835611516976),(1116,8412670175645416308881),(1117,73753330487613782870368460),(1118,91277699689437103546294314),(1119,8855419025868775497821),(1120,235304079048766),(1121,4722789855323237048370),(1122,123159933796447),(1123,106664641511558),(1124,134706416500947),(1125,16375980203),(1126,136905506832562),(1127,102816753746073),(1128,123709018415257),(1129,117657006293078),(1130,3514721),(1131,16174743721),(1132,132506252411081),(1133,3449143),(1134,1896049531741986854),(1135,2892123),(1136,123705595429004),(1137,75264635345095707097440450),(1138,3416379),(1139,119856029548634),(1140,123154564431968),(1141,102263843504186),(1142,102265118572602),(1143,68917073748282960456048834),(1144,1026944424595808450),(1145,230906032537662),(1146,123709823770829),(1147,1026944423991722137),(1148,1026942224498704541),(1149,1026944424931295426),(1150,1802413),(1151,123159665295455),(1152,1396217593471623206),(1153,8412728724089973891266),(1154,15839494205),(1155,15839469781),(1156,128654538801323),(1157,4868357729731675722535571008536748),(1158,13761721485134651785282),(1159,136905507045596),(1160,14765744323),(1161,13097638680886774136866),(1162,1876188),(1163,8302021240798932779202),(1164,3449175),(1165,3383639),(1166,67707889606672560555802670),(1167,614091407615157571880629059764),(1168,100064820248630),(1169,197370927890494),(1170,12617900205),(1171,1433773),(1172,1026942225773822146),(1173,9150593984536427307062),(1174,38689205310399632647012384),(1175,1013412181008039994),(1176,990912328639307915),(1177,851282044666724406),(1178,990912329109119178),(1179,963869287847886934),(1180,14315123807345938333762),(1181,106389641527148872540094481),(1182,1876156),(1183,133606502310101),(1184,136905506881720),(1185,16309330098),(1186,1008923976758190138),(1187,12550455386),(1188,1418667971240714290),(1189,270248416926646310),(1190,136905506963634),(1191,102266259734699),(1192,3416411),(1193,1121520016233447470),(1194,1085491220087185486),(1195,136905507012824),(1196,136355549806721),(1197,1117015865105063990),(1198,16174776493),(1199,1974445),(1200,8486484121853924925523),(1201,1540153),(1202,8929260079443331440723),(1203,13208413754460270542886),(1204,95666773737518),(1205,113258959781966),(1206,8634085096041432768608),(1207,1117019166458519654),(1208,16309330130),(1209,188574834868286),(1210,102816619602090),(1211,16711983288),(1212,15637872809),(1213,13614273653677386039352),(1214,1080965077316993168),(1215,11585037197538614534191),(1216,1116994424628682904),(1217,3039547),(1218,8486484158686758821927),(1219,8412728729038447247554),(1220,15200693644016407478328),(1221,133605428265141),(1222,7896039728446677811286),(1223,123159933730911),(1224,133606502006965),(1225,2028404384168011861222355525255174),(1226,13208332681418425950255),(1227,3416435),(1228,12617424989),(1229,9150422825756194070571),(1230,11585073244477508214826),(1231,1117027414004408500),(1232,111225898279992692725637137),(1233,113643749955255696299327544),(1234,14764908605),(1235,316949224232533276310196650032),(1236,11621728020403931463718),(1237,8929215044004330766538),(1238,13651108582383788974135),(1239,8412701701392228221122),(1240,134156727894067),(1241,11474154070013546741802),(1242,3481963),(1243,8892357587952599703746),(1244,329430553336163355107800399277365603524655),(1245,15839494325),(1246,9150675061427435962580),(1247,11585073226335633498167),(1248,13355929156954310008879),(1249,32644945066127222874005551),(1250,2974007),(1251,1008919575490773087),(1252,136901815623856),(1253,103366375375017),(1254,92918464479368),(1255,133605831188693),(1256,14765490285),(1257,15975159623998677336106),(1258,1035951074228093023),(1259,134706013839548),(1260,8892344072205445218350),(1261,136904298832025),(1262,16376365243),(1263,134155519877308),(1264,289712427268365160154757873716),(1265,1062970470956474549),(1266,68917073748282960657318082),(1267,8892357587952868188354),(1268,9039931536143424225474),(1269,8412728726839155589314),(1270,18740416487087378616631334),(1271,9187505493132019597506),(1272,113643749955257344492765209),(1273,851277098341736614),(1274,136903694680169),(1275,133605831123122),(1276,1507389),(1277,1914089222441615402),(1278,1121530462063894697),(1279,136905573990569),(1280,1035935120370294823),(1281,1094498968359362743),(1282,1507377),(1283,995414279334830278),(1284,123709823754385),(1285,62871522074278510919254150),(1286,7674746338161263214726),(1287,4243179011357148635178),(1288,1482928),(1289,131953543463056),(1290,9150593986187910349000),(1291,38689205319407381657403424),(1292,4722789871818260430910),(1293,134156190711981),(1294,16616688732438838669006218255830958086),(1295,15839494331),(1296,127005270589486),(1297,84629271881429189285584913),(1298,134155184087213),(1299,12550799533),(1300,8412728726838417309849),(1304,111225898279994892219064399),(1305,73148129640483477639520461),(1306,871548476862227118711013711904),(1307,12349415569),(1308,1035925232752582790),(1309,1507485),(1311,12550865053),(1312,11812544649),(1313,114361021833361),(1314,128105722544297),(1315,119861331804371),(1316,38689205319407381120532512),(1317,4722789855323438333994),(1319,9003074082841747325122),(1320,616566683747399422821327765698),(1321,38690090763106424826773529),(1322,118761685926023),(1323,62871669684270893469147274),(1324,1441849),(1325,15637807273),(1326,1697908742739943498),(1327,15101296721),(1328,837765192430837806),(1329,1950092727203282982),(1330,2596428236361126799470541478166560),(1331,8929215044004330725581),(1332,104879037654952797627088928),(1335,13208413754460270772294),(1336,100617260703910),(1338,1121529913046130869),(1339,1058469622188753101),(1340,1121498023719174190),(1341,11812577437),(1342,100949475365906288218857546),(1343,132506252443855),(1345,466993),(1346,123709488259280),(1347,8412728726289198416066),(1348,12765628835850359627855),(1349,1121530462131069129),(1350,9003105606939157643476),(1351,95667779715118),(1353,282281160218219458583758716934),(1354,123708816728209),(1355,810743601982406702),(1356,12618036868861905264719),(1357,134156726722611),(1358,103366643777689),(1359,100616992014382),(1360,1099010266179010764),(1361,12617908281),(1363,16174743697),(1365,1666466560019808338),(1367,16174768301),(1370,9187505488733100589209),(1371,136904298954965),(1372,136904768684215),(1374,1117025764334338260),(1375,1540145),(1376,936852638154465425),(1380,127005270818862),(1382,1441949),(1384,118761684885575),(1385,16711549081),(1388,73148129640483477639536845),(1389,316946805790553202896428195902),(1390,128654740144299),(1391,8929206035155875692742),(1392,9187523502579840811054),(1394,16174776465),(1396,134156727894099),(1397,136905572950073),(1399,8929206035155875668169),(1402,4908922546521090517159659309727938),(1405,136904768413877),(1406,129207381745837),(1407,8670987649120252567739),(1408,8929070911221921120426),(1409,16242270435),(1410,8929215044004330766411),(1411,15101288664),(1412,1612416766616059942),(1413,38689906390261073732845630),(1414,599231896087867832412541731028),(1416,129207381631133),(1417,136904768684201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577744,get4 s2577744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15542e5c19f0b95 0x1e94546858b0b72 0xfb416a87950b2e 0x11ec212844511f6) (w 0x147c3cf87a10916 0x1e9c2e987a30a42 0x24743ce879112a6 0x11f43cb87930062)) (q (w 0x8aa2cbc031123a 0x19bc0a089538bd6 0x1e7c24686eb0a06 0x1e341ee87a50a4e) (w 0x171c1be8239048a 0xfbc18f83150f2a 0x1e942e987a713de 0x21f416680990f46))) (q (q (w 0x1e743c883cd059e 0x160c54543dd8062 0xf7423c46eb8132 0x24742cb87970f26) (w 0xb6c0934a2b8062 0x1e7c24684d10a06 0x1e5c3d2837d0a4e 0x134631781ee824f)) (q (w 0x104c0818a2d8cfa 0x123c29982e1097a 0x1e2c0b681270f42 0x84c53c837d04ce) (w 0x1e542dc85bd03fa 0xb4457785af0b6a 0x109422288fb058e 0x276437587a51456)))) (q (q (q (w 0x165c1ee879d0f22 0x1e5c3c98031123a 0x174c4db87a2824f 0x165c1ee81270f4e) (w 0x1e743c88793123a 0x1e8a093c7970062 0x165e2eb83dd8a46 0x23d2375c1270062)) (q (w 0x23d61ff89ef11f6 0x1e64093879d0f22 0x174c1ee491d8dd6 0x49c018891d0f4e) (w 0x24760da894a87bb 0x1e443ce83dd11e1 0x49e3758799024e 0xf762a687650aa9))) (q (q (w 0xf0c1ee45618ac2 0x1e8c2ea87a70ac2 0xe9c17f43c38bae 0x158628b8511052a) (w 0xc544d583c50845 0x158417b8907121e 0x1e8c1e182cf10fa 0x1e442ea85d70f4e)) (q (w 0xbde09380310f3a 0x1e4404c85611135 0x11ea1e1c43b0f3a 0xbdc3cc85618876) (w 0xfe456c46eb824e 0x1e8a3b2c9ef07de 0x1d943d383c30ba6 0x10ec37582cf0132))))) (q (q (q (q (w 0x1e743c882f70f32 0x28ca17bc1270062 0xfbc1fc843b0132 0x165c3cc83ff13de) (w 0x49c018879d0f22 0xd444f743c385ee 0x1e8c21d8a7e8b2f 0x1e9c2ea85d30f32)) (q (w 0x49c01882f70786 0x1e8c26483dc85ef 0xf0e2ea85d70f4e 0xc41e1847d0f31) (w 0x2c4c0b243c385ee 0x146457043dd8b8e 0x99a1eec54f07ba 0x15342d784c98b7a))) (q (q (w 0xf0c17b83dd0a9e 0x1e6401885d70f46 0xbdc58381268787 0x1e6217bc3c3024f) (w 0xbdc3d385d5024e 0x78413240318062 0xbde0bc85c2824f 0x98a1e1c1e10b85)) (q (w 0x42449d43dd8322 0x7942d84109869e 0x153e0e481fa8a9b 0x9643c580930db9) (w 0x133410485a48dbb 0x23c38d42098b9a 0x1d96030878a8dd7 0x1f0c49583e30dd5)))) (q (q (q (w 0x2c449049d988c2 0x112c22382949457 0x1ee40048920945f 0x28f622285c69467) (w 0x292519c0051465 0xe9c2b74085810a 0xeb44f240a5875e 0x2936445859e93cb)) (q (w 0x29ae164802103c5 0x8da4c4c91b1311 0x10942e24a6d8382 0x75648681d494e7) (w 0x11ea486c7b91465 0x8641344a3386b6 0x99253fc1a114f3 0x2a2e1258a81842a))) (q (q (w 0x99253dc19d14f5 0x4dc00e4a918496 0x1eba00ec07500f2 0x2dc0ae4aa580c2) (w 0x8fc4864aa9846e 0xd2437b4aad8482 0x8644864ab18f7e 0x8e41154ab3842a)) (q (w 0x2b0e0ed81c69577 0x23fc05c8095138d 0x25447449c7931e 0x2ec05b88c5158b) (w 0x2e44744ac78f9e 0x15bc0ed81c49597 0xe442bb4acf8aee 0x15bc0ed857695ab)))))) (q (q (q (q (q (w 0x7142bb4ad78722 0x271a56bc39115ae 0x2544734ad98a62 0x2b8e296898e95c3) (w 0x99a573c0971189 0x173c0c881831576 0x20dc0a581868307 0x23942e785290306)) (q (w 0x7bc31586270c3e 0x1e5c08685cf03fa 0x18cc1154aed8f9a 0x52c578c1870c67) (w 0x8e4294883715e7 0x2bb413482650322 0x43404a89470f9a 0x2b8c4ea8ae70f66))) (q (q (w 0x263c56c85cf0f2e 0x2bcc42248c5918a 0x9940c882390a52 0x1e644c785cf04d2) (w 0x231422a8ac715b2 0x52c0c18186928f 0x187c4728529108a 0x7f40f7862b0c4e)) (q (w 0x263c2e78ac7128e 0x231422a8799021a 0x52c422494795b2 0x2b9c4a387b4931f) (w 0x231422a8ae313aa 0x251e2e789ec918b 0x275646280931595 0x8a24c7c98f0f9d)))) (q (q (q (w 0x4d413249a99352 0x271a571c1a713db 0x25344254ae78a52 0x1c141b786291356) (w 0xdbe4238ad90f32 0x179c50782071095 0x27dc1d383ab1092 0xdbc1ab8353052a)) (q (w 0x52c3f68841083a 0xdbe4218ad90f32 0x176e0da85db1339 0x4341b785771092) (w 0x14b407488430916 0x1fb42e7833b0a46 0x2ec4e389d50f6a 0x2b643cc8ac70296))) (q (q (w 0x2540108ae7108a 0x2314565808b0e4e 0x15dc4dc884886df 0x14b407488430916) (w 0x1ed456c87990fda 0x2b9c42289c713aa 0xdbc21082db0176 0x23940c1436f918a)) (q (w 0x7bc0a58627128e 0x209405d810d128a 0x173c294852d104e 0x2b643ca88ff118a) (w 0x2bc20c1c36f08ae 0x209c412814b021a 0x644294852d128a 0x99413480bb0472))))) (q (q (q (q (w 0x23fc46285cf03fa 0xdbc22b8ad90f2a 0x234c04987b10306 0xdbc22b88c50172) (w 0x52c2ed86528307 0x2ec08688eb15ae 0x14a4296868b0c9a 0x2e44b4892101d6)) (q (w 0x271c04a80970b9e 0x60e4628ad90306 0x43e08781071325 0x17142e1832308a5) (w 0x115e0c986f886df 0xcea245c1b50ac9 0x25dc42f45db867a 0x9bc26782a68c53))) (q (q (w 0x133e4cb8564854f 0x7aa462c621030d 0x124c4c948ff836a 0x67c1a1494584ea) (w 0x26760308704928f 0x26e62bd857d114d 0x26a4e3c09311a5 0x24c46349d58006)) (q (w 0x4344214a0f83f6 0x2b6628d85c6958f 0x2b9e0a5848109dd 0xcea47ac8f511e1) (w 0x27bc18b8325003a 0xace159818295db 0x264a578c2c903c5 0x158a024c049009a)))) (q (q (q (w 0x8bc0e249938902 0x170c18b81d90a06 0x1712117c5130b82 0x16c4459841d0462) (w 0xa541f482d5151a 0x15c42b7822f04f6 0x170a117c0a50b06 0x127c0e28af3848a)) (q (w 0x160c2b8822f01fe 0x145412385c2845f 0x22cc0eb849d0ef2 0x8bc2d989ff0b5e) (w 0x8be2b8856f04f6 0x1843874af78b06 0xd242a14af9902e 0x175c1a28a64960f))) (q (q (w 0x2b1e56387b494cb 0x15bc05283c51519 0x2c5604a88c6961f 0x1742518c5d71461) (w 0x29a420b49d393a6 0x29a62e785cd0856 0x216c00480050ca5 0x65c0ca8004962f)) (q (w 0x65c0ca8b169633 0x65c0ca87789637 0x2c7e0b7815e963b 0x1f4c004800511d5) (w 0x248412c88ea9643 0x1f3412c87b29647 0x298612e8a60964b 0x2984499825b0f15))))))) (q (q (q (q (q (q (w 0x14bc09149338422 0x5bc0458123831e 0x24cc1088219164f 0x48a594c2670482) (w 0x39c0914b2b82ae 0x2cae0458b2b0202 0x2caa596c37d1259 0x86410a8211144e)) (q (w 0x90412e8a96944f 0x8445138267155a 0x99a513c219042a 0x2aca499ca271266) (w 0x99a556c2111652 0x2ab412c8b21164e 0x8541088a271266 0x6543c549338432))) (q (q (w 0x84412c825b1566 0x2ab64638236944f 0x40404580b701ce 0x97c10c8215032a) (w 0x2c9e4998a270ec2 0x171a325c0b70c95 0x22c3ae4b29884a 0x1d84593864b04ba)) (q (w 0x192e1088933144e 0x1d8620e83a9072d 0x24ce2e183b30b25 0x2bf2513c1dd046d) (w 0x24ce12385151266 0xe4a593c2471601 0x275c2c94b2b8752 0x2cbe119818e93af)))) (q (q (q (w 0x63a513c1d7144d 0x205a098c1350262 0x23a2598c347069e 0x2cd63e78b33816e) (w 0x173c2e681930211 0x1ce406a8718966f 0x2cee35985709673 0x2cf63aa83e30e29)) (q (w 0x2cfe41e83e30e49 0x1f225a0c34f1121 0x3645a04b4380c2 0x1e7c3cc87a31683) (w 0x2d163d387190dea 0x2d1e59082591219 0x63c0a980951645 0x85c10d8b47032a))) (q (q (w 0x10ac39e4b49812e 0x54c0914b4b8f9e 0x7c5a38b23032a 0x25c10b821b1692) (w 0x1bb412d87a89693 0x2d2604b8b4914c2 0x105c27685051651 0x150c35a86730d46)) (q (w 0xb8424084c10692 0x1ef43dd87af0f82 0x14ac29785311676 0x6640f087bf0dee) (w 0x8840c8825f0336 0x2e40988123164a 0x2544598b23008a 0x192c3d685cf0b9a))))) (q (q (q (q (w 0x96c3c58b490f86 0xcd2351c259012e 0xc840684b2385c2 0x882592c44b08f6) (w 0x1d840988b3b03c2 0x25445988eb008a 0x11f41b682c70796 0x2d2432584790c0e)) (q (w 0x14c429280690f8e 0x25c35187a914c2 0x4c4022815e8ec3 0x99c0ee8221169b) (w 0x1b5c35c85430322 0x17343b083cd0b4a 0x14ac325898103fa 0x1f7429787d50982))) (q (q (w 0x14c43e483491692 0x1ea453085250fb2 0x1f3a3b0c6a3012e 0x1f543ec87611682) (w 0x7f42e7852f0a4a 0x2d243ee864b0e3a 0x25c35187a914c2 0x2d0609881228ec3)) (q (w 0x66404a88eb008a 0x1ea453087610df2 0x99a351c0970d46 0x86c00242338466) (w 0x6241194761842e 0x289c08042338d46 0x48c12f8195155a 0x4c404a8097016e)))) (q (q (q (w 0x1bda091c6a30466 0x2a9437b423380c2 0x1e5c12e87b2954b 0x25a412e8920955b) (w 0x1c0c030880a92d3 0x2d3e030870c9693 0x25a25a8c0610ddd 0x48c05b8095012e)) (q (w 0x148434f41238d46 0x173c3b349698a3e 0x1e9412e87c08ecf 0x2d4e1b8837d0aea) (w 0x2d563d8825d0f29 0xdc41be85730f49 0x1d9a5abcaad16aa 0x1e9c1eb8b5714e6))) (q (q (w 0x2d5e5568b550e32 0x29cc3b3850116a5 0x97438d87c307ae 0x27545aa815d16ae) (w 0x85c11b80bb155a 0x192c07d81d703c2 0x160c17b4a738246 0x99c09a8221152e)) (q (w 0x5b454b4aad8c96 0x71c11b8267026a 0x170a556ca73155a 0x8dc0e38b538b06) (w 0x884486816d02f2 0x2ab412e8267026a 0x1eea539c64b14e6 0xc8402b4aad8902)))))) (q (q (q (q (q (w 0x29ca190c07300f6 0x9141324a73848a 0x99a539ca7316af 0x8fc1324b2f965e) (w 0xb8c16e854696b3 0x2d6e191851c85bb 0x2d762e285c302b2 0x2c645afc1e1144e)) (q (w 0x2cbc132819b032a 0x22c395801f048a 0x65c0804b6194e6 0x2d963258b5696c7) (w 0x2d845b280b70e2d 0x8fc513826496c3 0x2cba5b2c18f1632 0x91411b4b2f8312))) (q (q (w 0xa4c54681c716cf 0x2cbc5b280ff0942 0x1c3598095003e 0x26a539c0bb14e6) (w 0x2d8404e8b570246 0x86c1344a7394e6 0x170c5ad85c4965f 0x8fc5af826496b7)) (q (w 0x2d8620e8b2a96bf 0x2d961af83650529 0x16c42d982d50265 0x2da61a2846e8267) (w 0x98a5b5c4c10a7d 0x14842724b6d848a 0x1b0c2b344e58aaa 0x2dc610d8b6c96df)))) (q (q (q (w 0xa525b9c21b0b61 0x9542e2436786ce 0x2dd616a84e684ab 0x7ea5bbc14b09dd) (w 0x22ac34a4b798426 0x96c50c48ab8902 0x1f741eb871c9433 0x1f0c1eb871a96f7)) (q (w 0x24340ca84c896fb 0x16d42d7821b042e 0x132623e847905a2 0x16bc2a5852f0bcd) (w 0x11e426482950766 0x1eb43dc860708fa 0x4e40ba890c8993 0x16d4132826903ca))) (q (q (w 0xf543d886a30b66 0x1e2c1e684c90f6a 0x152e12c822304b6 0x2432273c2d109cd) (w 0x9a40cb8175049a 0x2df43d886a304ca 0x88c3c5871b0a96 0x63a2a5c25904b6)) (q (w 0xdb2351c26903ee 0x114351819b0332 0x25c4e3853116ff 0x84c36782689703) (w 0x1c5c34783d70f12 0x11f4049853116fe 0x1e225bfc3cd0c0e 0xdb25c1c71707ae))))) (q (q (q (q (w 0x99c0cd81990a62 0x11f42a58b8116fe 0x1a8a5bfc3cd0c0e 0x934132415382a6) (w 0x24da5c0c20b0d47 0x2e0458c80091706 0xa34132826902ea 0x240ca8152970b)) (q (w 0x54c5c188d282a7 0x2ae45c2820b0126 0x2dfc14682d1012e 0x2dfe2a583cd08fa) (w 0x245c2c0e5141d 0x7940ba8b190202 0x25dc2d9826504d2 0xf5c3934b878426))) (q (q (w 0xf544254b8987a6 0x20b25c5cb890e6a 0xf8c3914b8d812e 0x2e3404b8b8f903e) (w 0xf345bf8b871716 0x83c1344b7f8a96 0x2dfc5c8c197171b 0xb443384b7f8a96)) (q (w 0x19c623e860708f2 0x2e4e145828f06d9 0x20b25cac3710aed 0x7ea5c5cb8b171e) (w 0x65c0c74b9783b6 0xb2c1584b99822a 0xf5439742cb8796 0xf544244b9b908a)))) (q (q (q (w 0x9441314b9d8e66 0x25c3ca4b9f832a 0x2ae43d383d71743 0x181c23e829505a2) (w 0x1e743c883cd0dce 0x1e641ea8ba09747 0x152c5bf87191746 0x27622a5c25b0b9a)) (q (w 0x1ed448681e50b66 0x65c13283cd011a 0x2a3c3258269032a 0x2dfe2a5825904b6) (w 0x65c0cc82d3006d 0x11f423c8269019e 0x2dfc547864b0116 0x152c12c825b079a))) (q (q (w 0xa2451488d88a97 0x1d84004868a951f 0x2dfe10d821710a6 0x1ad421289d10a81) (w 0x27461a2889715b6 0x1eba5d0c2d700e9 0x15a5d1c7bf068a 0x68448640438086)) (q (w 0xf9c4814ba5833a 0x27ac23e4ba788f6 0x18c45b281a69753 0x27961f689e49757) (w 0x123a5d6c08b1241 0x9f4359448f84fa 0x15460bc85508d67 0x271a5d7c3c5148d)))))))) (q (q (q (q (q (q (q (w 0x84455949c7812e 0x2e265c48b8e9567 0x19925c7c08d1759 0x117436d445b88b6) (w 0x1b6e1678aee8ccb 0x2512532c45914c9 0x175c5b4494581c6 0x24ce07d893295df)) (q (w 0xe1a17fc91105fd 0xa4c202438784e6 0x2d7e07d8b5e880b 0x4ca338c49d0ce1) (w 0x174c457413392ee 0x28360018a0c915f 0x2b6a353c45d0d4d 0x175c0844adb8bae))) (q (q (w 0x43e06e810e8213 0x2d12263c495098d 0x244457a4b458306 0x118e1fc846295eb) (w 0x27422ccc5d30b31 0x4043bc49d188b2 0x2bbe22c8aee8ef3 0x2b6a57fc44115fd)) (q (w 0x11743c14adb88b2 0x9ae2e9826a8f07 0x14724e8c5d713a1 0x2a643d74b6982e6) (w 0x2eb629785310f76 0xc021a1c9810685 0x99220fc047083e 0x141412683c38786)))) (q (q (q (w 0x14ac58f818e9763 0x48c04d89d5003e 0x2c7e13482670c96 0x2ece3e182170a89) (w 0x2d1c5d8cbb10a81 0x2c7c0c88195032e 0x96c3c585250f7e 0x1ad42e682590446)) (q (w 0x2ede32586a2976b 0x1e2c0ca8197168e 0x2ee6111825904b6 0x2eee0cb824d168d) (w 0x88c12d878b032a 0x42428283c304b2 0x2d1c5dc871b01b2 0x6540cb86f70f7e))) (q (q (w 0x173c0c881990336 0x88c12d878b0a96 0x14ac5a64bb984b2 0x1e2c5dc8b1e977b) (w 0x1ed412c822304b6 0xc141b64bb984b2 0x20c3b9847b1272 0x3240618027084a)) (q (w 0x34c2fb860b00de 0x9c35f8bb0804f 0x17342ee8049047a 0x6443db875b0f56) (w 0x66c3df81990dee 0x6540cb8b470396 0x96412d878b0656 0x2eca013c2231772))))) (q (q (q (q (w 0x1b642a18209097e 0x6442a585cd0d7e 0x65c5a3819b0f7e 0x96412d878b032a) (w 0xfbc26442098446 0x1af416282990f62 0x1f0c0418b071272 0x288c050804f025a)) (q (w 0x17dc302806f014e 0x176401380250412 0x1d6c3d5854b0b9a 0x66c3df81910f6e) (w 0x34c02d805f1772 0x96c3c581990dee 0x1814050402784b2 0x1bdc2a580250412))) (q (q (w 0x96412d878b0332 0x7f44fc80c2804b 0x182c05080a300d6 0x1a8a096c0d30c0a) (w 0x6540cb8b4703fa 0x88c12c825b0f16 0x8e44f182648413 0x182406280c3084a)) (q (w 0x1ac10480a30bfa 0x34c0ca8197168e 0x96c3c581990dee 0x14142a5822304b2) (w 0x132c1bb864680d7 0x85c3d887c3077a 0x1eac2a585cf0246 0x2d1c0cd87bf0f6e)))) (q (q (q (w 0x96c3c58195032e 0x3b4351822304b2 0x17d4037804f009a 0x150c03580a10c02) (w 0x9409686bf0a82 0x1734069802700fe 0x246c3db875b0a96 0x66437b8191176a)) (q (w 0x2d1c0e5819b0f7e 0x96c3c58195032e 0x2382012c22304b2 0x1d840ef876900aa) (w 0x28ac0588265012a 0x2d1c0cc87b90496 0x96c3c58195032e 0x1cea013c22304b2))) (q (q (w 0x1c6c5dc8027004a 0x14c43d7402584b2 0x96412d878b004a 0x6540cb8b47176e) (w 0x88c12c825b0f16 0x88c12d878b163e 0x124064402584b2 0x1262158b2c804f)) (q (w 0x2f2026c4810955 0x66c558404f8006 0x14c43d78b1f0332 0x964111825b0f16) (w 0x9341314025804a 0x82c131406b8416 0x1fe4f7868880df 0x1e9a050c29f0959)))))) (q (q (q (q (q (w 0x30e0fe82130b4a 0x316107820b152d 0x9a4133820f02c9 0x149412d80c9804a) (w 0x77e109826881db 0x9208dc11b0265 0x404072413383be 0x27cc00442098012)) (q (w 0x284410780930cb2 0x9442b826904ce 0x1140c740ed81da 0x13044c483be84b3) (w 0xb162e785cd053e 0x271c4b587890c9a 0x964012854b0126 0x14bc099826903fa))) (q (q (w 0x9a2076c0ed0a62 0x3b601280ed03ee 0x322099c42b0e05 0x27e2064c25b01da) (w 0x20c45340ed83fa 0x234063871903a6 0x1ce40d086f501ae 0x1d5c132825302ca)) (q (w 0x14240fe878f0f36 0x1a3430580250a0e 0x133426580ed04b6 0x64434386b90a82) (w 0x17342e784690192 0x20e12d8ac90a96 0x2a7c38c803b0045 0x141c0d086f5011a)))) (q (q (q (w 0x149c2e187a102ca 0x14143c7879b0eae 0x1a3430280250e72 0x1a1444585a30af2) (w 0x11a434386b90a82 0x3240c8854b0b9e 0x170a011c25b0b9a 0x168c2bc802304a6)) (q (w 0x1414342888b0106 0x11a434386b90a82 0x3240c8854b0b9e 0x45c04840238b9a) (w 0x16c457d85830a9e 0x88c01187a70dda 0x8e25f802504b6 0x594041c0c504c9))) (q (q (w 0x7de0d0819d03a7 0x170212cc34f0dea 0x141414b84bd0ad6 0x1c6406c8109028a) (w 0x7ec379808d0f2a 0x69c07b812f0a9e 0x152c2e785cd018a 0x88c12c85350322)) (q (w 0x96c37a80250192 0x5d40bc8b28828b 0x8c21281f7028a 0x96c064802504b2) (w 0xb8452e4023897e 0x14b42bc87930b46 0x173c29387a10b86 0x10943d381fd0a96))))) (q (q (q (q (w 0xbcc3b9843b0f2e 0x84c32581230ed2 0x96c2e6802504ca 0x1e64064817502f2) (w 0x9a0a2c25b0046 0x4b402f860b0102 0xb841bf84170cfa 0x14b43cb87930ece)) (q (w 0x1e843ca84250876 0x149c37980d30ee6 0x2342a787190132 0x68409787390dea) (w 0x5941268a3b024a 0x1d5c064854b0b9e 0x8e4012878f0f36 0x9e12d822304ca))) (q (q (w 0x4b612d8025018a 0x4b20b2c12f0a9d 0x96c0118799028a 0x68c0e980248047) (w 0x32401187a3033e 0x9642a1402384b6 0x3240c880250b9a 0x30a096c02304b6)) (q (w 0x96c012854b0b9a 0x11c40fb83028187 0x96409686bd11aa 0x152c2e785cd0f46) (w 0x172c12d80c9004a 0x1ce406480270f32 0x3dc048402784b6 0x2882013c25b004e)))) (q (q (q (w 0x1bd43d186b9160e 0x30c0ce819f0dae 0x6442e68027018a 0x96c01180250192) (w 0x242011c25b0dba 0x3240cf80c50346 0x242013c25b004a 0x29ba048c0f70416)) (q (w 0x2c1c15186b510fe 0x1e9c29484c10f26 0x2a342d8847f0d3e 0x1b9c04c87730b7a) (w 0x1e8c3cf81910b9a 0x1e540d086f50272 0x4bc2a782650de6 0x32401180270122))) (q (q (w 0x4b6111825b004a 0xc2c152829d0a8d 0x24b40848a690c2e 0x173c2e6834f0856) (w 0x1d5c06481910a96 0x96c011879f0f36 0x42409687988213 0xec3ca871901a6)) (q (w 0x1bd450786f3011a 0x1e8c3c881a1025e 0x9406480270f2e 0x42612d87390446) (w 0x24408485ed152d 0x42612d80250192 0x2a5c09780b1141d 0x1e44084826502ea))))))) (q (q (q (q (q (q (w 0x96c01280c90122 0xb2433584168123 0x109419e879308fa 0x1ae43b98543160e) (w 0x1b4436b82f30ce6 0x1bd45a280c30ed2 0x48c3d3819d0982 0x7f43258213018a)) (q (w 0x942e785cd0122 0x8c3cf80c90322 0x96c3cb80270f46 0x192c1098b448123) (w 0x8c12d802503fa 0x160c3c3854e8187 0x13043d38afb0b62 0x1a1c35c8543097e))) (q (q (w 0x28ec39c80d71276 0x7dc37a834f0186 0x152c2e785cd0f32 0x88c0648191004a) (w 0x9c3d180230f3e 0xfbc4d5402384b6 0x11e43ac8099123e 0x10ec126847b0ee6)) (q (w 0x9e13287910f3a 0x48c3b4888f05e5 0x1b9c013864b0426 0x942e680910046) (w 0x464072402384b6 0x24c0064027941e 0x14c4049896a8123 0x8c01280910692)))) (q (q (q (w 0x24601180c90332 0x54c40883490e11 0x66401285311702 0x3240118091032e) (w 0x1c141a4880c8123 0x161c08d81fa8187 0x293435b40c5837e 0x2184260886c8213)) (q (w 0x173408485428233 0x24406481910a96 0x4b6004864c8213 0x5160cb81951632) (w 0x6442a585cd134d 0x512048c0910192 0x1e220a9c84f0416 0x74e42f80050012))) (q (q (w 0x4d40ca820b0426 0x7de01180c9004a 0x96601380070f11 0x99212dc47b11d1) (w 0x9644bb829d8d9e 0x8c0fb80250172 0x10ac12d42a38192 0x271c1be8767084a)) (q (w 0x31454886530d02 0x14c408088e706da 0x9c0038283050a 0x14d4012854b04b2) (w 0x65c0ca819903ee 0x31615180c90046 0x151427183b504c9 0x3140ca89770012))))) (q (q (q (q (w 0x14d40fb80c9032e 0x153212cc0250046 0x9645c3826505aa 0x7dc01289770012) (w 0x3240118197032a 0x7dc3514259818a 0x65412c885f0012 0x3240118197018a)) (q (w 0x8c0c580c8818b 0x7de05c8a8c8317 0x1b3c0e482930d1e 0x7ec359826503b2) (w 0x424048857903fa 0x31401180c90446 0x62c01280970126 0x54c427829c8123))) (q (q (w 0x32401180250a5e 0x24606280910982 0x992062c2e109e5 0x24c32c80090416) (w 0x215c36781891732 0x2440648195004a 0xe2011c0230a4a 0xc9c02b402585b2)) (q (w 0x3ec48489748123 0x4260d189ca8193 0x54e28c89d70b59 0x8da0c5c4c1160d) (w 0x3aa0f9c18f03e6 0x96624d80050012 0x98a0dec1bd0ef1 0x1a7a12dc21b032e)))) (q (q (q (w 0x2df43d8429d8a5e 0xb6626085a08547 0x2952181c3910add 0x2c0c28143278722) (w 0xed60e1823686ef 0x170a256c01f0d39 0xed449944c993ae 0x116a2a2c24102aa)) (q (w 0xca42c9454b87ae 0x224a194cb5b0992 0xca22d6c3e3069e 0x17342d645cb83c2) (w 0xb3c2da45ad8b9e 0x5e426445ed85a2 0x4dc06745f58652 0x22622fbc26908f2))) (q (q (w 0x7b22fec20707ae 0x85c12c41ed836a 0x1c72300c5b116e6 0x11f2302c02314e6) (w 0x2e438b460987de 0x25438b4617812a 0x1a7604987168cd7 0x1439580090e2d)) (q (w 0x28942e246a38e56 0x24002868a8d6f 0x1407346bd90a6 0x24002896a8d7f) (w 0x4343d746d79022 0x1844b546d99026 0xc4011878c8dbb 0x158c36081868dcf)))))) (q (q (q (q (q (w 0x12bc19984f28d83 0x89c31b88a9136a 0x1b5c240810d0296 0x148c54b864d0d7a) (w 0x8c29285210a3e 0x9145908239036a 0x9643bc894d162e 0x16543148009000a)) (q (w 0xcce132824d04a2 0x39419981fb1219 0x18a40048779000a 0x93412881010b2a) (w 0x160c2d8433384ca 0x1bce01189c28ddb 0x20ba37acb430df1 0x1ea239cc80d05c2))) (q (q (w 0x1be23abc02304ba 0x68c597476780c2 0x7aa199c3330f0f 0x1e460868b77138a) (w 0x14643c9c525152d 0x1e5e199821b042e 0x6d412e84810f21 0x1e445b38b208f23)) (q (w 0x39c3cb85210c9a 0x1435e894d0ca6 0x96408080090ef2 0x14142888519121a) (w 0x84c10b81fd093e 0x1a823cbc3330436 0x4ac269830b073e 0x13cc2b385630576)))) (q (q (q (w 0x1e440c384ab095e 0x22a430f84810296 0x189c4cb862b136a 0x97408681b503d6) (w 0x134c28f8b7e89a7 0x2c5c5b38b2109a7 0x192431e864d129a 0x165429a88c701ce)) (q (w 0x964109890d03fa 0xccc10b821b0202 0x25342698b168c7b 0x14d411184d39166) (w 0x84c48681fd0b2a 0xccc10b821b04b2 0x1a8457987d28d43 0x128424887ef109e))) (q (q (w 0x86c10b863d000a 0x2c8231ec7970666 0x1fbc4278af309a6 0x18f400484a10922) (w 0x1e5c0fe85950a6a 0x86c12c8213121a 0x1e4c2908333042e 0x257c199821b042e)) (q (w 0x1c4403088188667 0x1ea40a587bc8923 0x18f62ea8a4889a7 0x1c742ea83e3142d) (w 0x239a350c1830f9e 0x1e4634088e90856 0x1e4e004800511d1 0x1e5e34080d70019))))) (q (q (q (q (w 0x1e6e06b80d50ddd 0x156068804100a9 0x23fa3cec5d51141 0x8c450479f8046) (w 0x1e8e004800c8f43 0x19323c9c8410f25 0x1e9e4278009000a 0x17423f7c0090179)) (q (w 0x434433487f918a 0xb3c43a48938f86 0x8c3b54899858e 0x220644081ea8ed7) (w 0x1e4a453c1c100a5 0x5541da48c5826a 0x23fe4ce880c91c3 0x7c2440c10d1101))) (q (q (w 0x1364589491b8366 0x24b6030880c923f 0x16d2245c37d0915 0x19c620185b30ce2) (w 0x1276250849d0b5d 0x99a499c10d10c1 0x14ac4a749898332 0x1f224d3c50315fe)) (q (w 0x102a4e1c02314e6 0x67413349c5875e 0xaae15584169397 0x1c022ffc5ff0d09) (w 0x1b619e806d00f2 0x11da4f1c0b111a5 0x26c223bc425079a 0xf7c51a49b18af2)))) (q (q (q (w 0x61c00a811293e7 0x81410085e28227 0x177430c81128403 0x130408684aa8227) (w 0x248e49184aa8c33 0x1d0a4fcc9b509dd 0x8c44b4a218166 0x254e4a985d09447)) (q (w 0x2d92512c35b08f9 0x11f4223c479088e 0xcb619684a8946b 0x29362bb89f70725) (w 0x24da52ec19b04cd 0x99c134824f0432 0x14944144a699516 0x65c0ca89369563))) (q (q (w 0x16ca534ca691516 0x2bfe2c38ac9842e 0x28a2581c2171521 0x6a43b54b1986a2) (w 0x2ca65c5889c963f 0x1052596c31f1451 0xe7c2c04b458856 0x2ca60c18b2896e7)) (q (w 0x2d924dfc023137d 0x2df623c847b07f6 0x17125c3c9bf1055 0x6d43b54b998b06) (w 0x2ece4ea80bc9763 0x17125dacbb11055 0x18f25dbc24d024e 0x8c534872301b2))))))))) (q (q (q (q (q (q (q (q (w 0x29a62128701069e 0x1d0c06b80230c79 0x1c041a78183084a 0x2edc534881f1052) (w 0x65c49b8183103e 0x66c4148199032a 0x14ac28e4a69905a 0x9943b481e10b86)) (q (w 0x24dc1268a691502 0x1f2c0cd8197032a 0x9445de893694d3 0x29a4508826904ce) (w 0x2ede10b826494d3 0x65449b8bb9849a 0x10ac5244bbd832e 0x2cbc49b4bbf8046))) (q (q (w 0x2ef4133824d04a2 0x94449b4a6994d2 0x86c27085b6977b 0x93412885bd126e) (w 0x208c3f288fb07fe 0x2b262c78ac88b6f 0x2dda5e0c10d03dd 0x8c1154bc3890a)) (q (w 0x8c4d981ea978b 0x2f1e0cf89369367 0x52408581051439 0x184c1324bc98286) (w 0x8c0a589d28c27 0x5c24384ae93a7 0x80450e86931797 0x26a2100c1ef040a)))) (q (q (q (w 0x240413449a98046 0x1742480c1870322 0x2f3e3178bcd8566 0x8aa5e8c03f09e5) (w 0x8c3194bd391ca 0x24045e986268c67 0x52c319814b0046 0x2f4e03088088c67)) (q (w 0x274a5eac0231185 0x2bdc4a688270352 0x16c425f84ab08fe 0x23cc34b810d0b06) (w 0x20a25ebc0230f62 0x149c4134bd98a42 0x158c5b9856697b7 0x1854366848316e7))) (q (q (w 0x2bda241c5dd0bc6 0x50c10046cd8912 0x20843f18bc50292 0x80608680230eda) (w 0x7c24bfc02312fd 0x8025eec10d0046 0x1a5c4bf8bdd036a 0x174447988e50c5e)) (q (w 0x2ef2100c0230dca 0x25fc5ed4bbd849a 0x209401186e511ca 0x8aa4bfc5d50402) (w 0x1db441087e31792 0x7f451d422b8046 0x1ec44bf87ca97bb 0x20b40c18a690f2a))))) (q (q (q (q (w 0x145434f497f903e 0x24dc0d48b53129a 0x85c10d81eb177a 0x4342518bd703fa) (w 0x8c3d885d10c5e 0x8c37288e5170e 0xccc41485d70f62 0x2f5e26c8600970f)) (q (w 0x11a25efc251177a 0x23541e6846d00da 0x5fc26b86a90b5e 0x147414a8b7702f2) (w 0x109419183a90a0a 0x11fc5ef85c516a6 0x1f94411894d0ae6 0x209419988290bae))) (q (q (w 0x2d4a036c8270b06 0x11fc5ef8b770a0a 0x273c52846a98b06 0x17124e7c28b051e) (w 0x1bb412684d71252 0x273c54688b3038a 0x89c31b89b50d52 0x8c3f288230352)) (q (w 0x209c0a585830666 0x29a43ca87cb0d9a 0x2e1c41286cd00da 0x29a43ca8183103e) (w 0x1f2c5da897f0f96 0x20a42eb81830f62 0x1b640f897f0666 0x61c0c88aa303dd)))) (q (q (q (w 0x8e401188b3844a 0x188431781f1021a 0x8c41685d50ba2 0x25fe086881f0306) (w 0x1bb410b821b126d 0x145423f84ab097e 0x3ec0e249cf95ee 0x1a7c528c51d129a)) (q (w 0x175c4798697139e 0x2d4c5cc88290646 0x1f2c011897f0666 0x1b411c881f0306) (w 0x1e543d8810d0946 0x258c3cf497f94d2 0x20b42ea85d10c5e 0x17424e7c2390046))) (q (q (w 0x20a42eb8b8794c6 0x20ac0da89cf0666 0x1f2c011810d12fe 0x60c53487950f62) (w 0x22ca4bfc06d103e 0x1744310862f0472 0x1b4011882d0baa 0x29a43ca8183103e)) (q (w 0x1ec430987cb0f62 0x1744317806d0472 0x60c40f882d0baa 0x2a4a309c7cb0046) (w 0x5ac2788b77007e 0x18542428bd09167 0x209c4598a1d0bba 0x6ac0d982250a4e)))))) (q (q (q (q (q (w 0x20943b688210fc6 0x22ce2ab81050216 0x292a4e7c5890b89 0x52c5ed4a938046) (w 0x1a9441288b31526 0x292a459c0230dca 0x20ac0da80230baa 0x175430988b3030a)) (q (w 0x1e543d887cb105a 0x1b440f818314d2 0x1aa4413461392fe 0x6d441586cd129a) (w 0x29425dac7b10352 0x2e6441383230d52 0x1e543e586cd16a6 0xccc036823914d2))) (q (q (w 0x1aa64bf88250c26 0x29462eb8023170d 0x1b943528bb51495 0x7b2525c8250046) (w 0x52c0a1848303a2 0x20ac52881051496 0x265c3178bb50d52 0x208437285d10d4a)) (q (w 0x1ec43e580230eda 0x1654412806d0306 0x175c534879512fe 0x207c30983331052) (w 0x60e1b4847a80db 0x15020e8c5271049 0x4340e8448394be 0x1ec410081d08c27)))) (q (q (q (w 0x8aa0e8c8270566 0xacc01186e511ca 0x7463d881d10c66 0x18cc08685211049) (w 0x174c414851f104e 0x24020e8c7b103a2 0x8c115c6210c5e 0x20a42e98613179a)) (q (w 0x184e3d880230a3e 0x8ae5e6822b0f61 0x18ce08682b31165 0x89441580230456) (w 0x8ae3d881b503a2 0x2a041338219178d 0x14c11046a984ca 0x1484133869f026a))) (q (q (w 0x20a411c86a904ca 0x894309822b0ba6 0x20ac0d4882d03a2 0x1c020e8c7b1036a) (w 0x2ef40d0822580c2 0x20240fe896304d2 0x208c103872311ee 0x7443e5422b8fca)) (q (w 0x2f620e8ca690f2a 0x209415986e50ba6 0x89c4d988e5021a 0x802309c7b10046) (w 0x174c29388250566 0x52c413851f1052 0x1ec411587b10c26 0x8c31981ea8403))))) (q (q (q (q (w 0x8c5e782010f62 0x644440882483d7 0x209c0a582670a42 0x7ac2e988290a3e) (w 0x80411c87b10046 0x1f2c100823912c6 0x20b40368a690f2a 0x2cb444d41eb83a2)) (q (w 0x80621d847b08f2 0x8ae3d882b317a9 0x8a2309c9a90f61 0x18ce3d880231292) (w 0x694380852317a5 0x20a4319823904ce 0x20b43ca822b0ba6 0x68c2e988288457))) (q (q (w 0x8e45de877b0ed6 0x23dc4b182690402 0x8ac0fe82070e46 0x208c41681d103d6) (w 0x29a43d887cb0fca 0x22c434f41d180da 0x23ec2228a8d13de 0x2e644ef85150a36)) (q (w 0x86c5de893716a6 0x160c3f28823042e 0x1a7c0e2894c83d7 0x144c1268bbd09b2) (w 0xffc2248a4f1732 0x7ac4a086ed13de 0x1b43f288230b06 0x16ac23c41eb83a2)))) (q (q (q (w 0x2022115c5c50403 0x165c0d08225844a 0x2ef423c8b2f0a37 0x1f9441186570b6e) (w 0x149c24784bc8c67 0x23ec16882c7091f 0x209431982650456 0x6d43098103021a)) (q (w 0x1ec43f288230cae 0xd5411246139056 0x8ac49b88fb033a 0x99c13282170436) (w 0x208c32b86130472 0x146c23c42258fca 0x9a413285b7177a 0x7ac32b822503fa))) (q (q (w 0x1f2c3f2882303a2 0x1b60368a690f2a 0xd9a089c14b0225 0x52c11341d186c2) (w 0x7840ee85c283d7 0x8ae2408566844b 0x250437682d50079 0x2e6416a88f8807b)) (q (w 0x16ca1b0c9410dda 0x2bec2c784e305aa 0x146e0df805286cf 0x2aea2dbc6b10a1d) (w 0x130445b46138046 0x1aa601189528c67 0x1ac60ec81dd03f5 0x27023bdc29b0951))))))) (q (q (q (q (q (q (w 0x4542a7479585c2 0x20862f58bc48f63 0x11ec1af89ef08f1 0xd7c1b288fa86bf) (w 0x2a403a48818cae 0x22c61b288d08153 0x84c26a819b0241 0x24dc5de89ca89ab)) (q (w 0x22ce036820b041e 0x99413481a11779 0xa7c4ca48b39166 0xa5427085b4916f) (w 0x1bfc1a2870e89c3 0xb5420449019662 0x25262d985b1075a 0x1afe08080090d7d))) (q (q (w 0x22824a9c5831519 0x3940fd4963868a 0x2bba4bfc0050012 0x1d0215cc3450572) (w 0x270637889b380c2 0x167a08bc1170a9d 0x2c022cfc499092a 0xc1c20b4a4b82aa)) (q (w 0x10a43728a4912a2 0x297e0de812094a3 0x16ca3d1c0050f45 0x1de44bf4a698b1a) (w 0x266e4cd886c92ff 0x12ba050c10d0141 0x143404abb853e 0x1432c4afb8012)))) (q (q (q (w 0x2c43454b2d8012 0x138620284e09663 0x19025c3c5870b61 0x15ac2d8437586ea) (w 0x2ed60b686be8c83 0x1de25e3c10d0099 0x91449e83290346 0x2f3e12881528653)) (q (w 0x21b25e8c1a11641 0x29325e9c8690666 0xf4c44e4bd58ef2 0x2f6e030870a97b3) (w 0x1f543ec82d90fb9 0x2f8626080a097bf 0x2f8e128824d04b1 0x2f960fe857917b1))) (q (q (w 0x74a5f3c4d917c5 0x2d6a5f4c251049a 0x21a25f5c0fb049a 0x2a025f6c7d90296) (w 0x4044bf4bef849a 0x3dc07d81a692ff 0x115e22b87d897e3 0x2fce40b81930dfd)) (q (w 0x1d5e53987570dcd 0x98a5fac2411395 0x9645ea4bf7833e 0x2400288e697ab) (w 0x2cb642b8b2c97f3 0x206a5fdc29f10c5 0x2fe25fec72107c6 0xf8c3ee4bf99066))))) (q (q (q (q (w 0x1c4c1f186ee97ff 0x11b42378bfd068e 0x300e35f8b669803 0x1e8a602c93d037a) (w 0x3643784c078e12 0x2bea3cdc79b0e2a 0x272a604c6a301aa 0x2ffc38e4c0b84a2)) (q (w 0x30360d08b2e97ff 0x11bc5fe83451111 0x227e44f846108da 0x1cb246bc20f11ad) (w 0x3543a04c0f87aa 0x3543a84c118e42 0x304456d8c138e62 0x1a8c06a874a982b))) (q (q (w 0x1ac42a74c099812 0x305e31487788d63 0x2f8c60cc7791299 0x160c5cc86b7049a) (w 0x10245f180a49837 0x25044a482d51732 0x752204c5830dda 0xd34186888b074a)) (q (w 0x285c47984c1115e 0x3ec5e7479d8f3a 0x238612088e09293 0x12ee5bc84bb0aed) (w 0x21d2320c4b10c81 0xc3a25bcab9096e 0xc0c25b85a703f2 0x7e61c884bb0c82)))) (q (q (q (w 0x1c42181c28f0819 0x45a187c819068e 0x258c36b411781ee 0x9445fb44b7965a) (w 0x40400280e48977 0x7e45d740e58012 0x136425884090ade 0x7e62c186ed1282)) (q (w 0x250217bc2f716b5 0x286a204c583161e 0x13041f245a784a2 0x14544eb85a68c83) (w 0x2d2c3e6487584a2 0x83c25680e69437 0x146c50186bf04f6 0x24f429988e10a02))) (q (q (w 0x12b612283b5008a 0x19d2470c179034d 0x13044d04ab983ca 0x2c3e0b282689343) (w 0x1c32090c1c90241 0x2b4a0e4c6f913a6 0x306a5a5c211007a 0x15bc546827b1252)) (q (w 0x135c25883fd07ee 0x25042c18b4b09b2 0x2bea1fec2110dda 0x251c52f4afb8e96) (w 0x204a4a3c245127a 0xd3c3a84a5f80c2 0x2e6c4134b4b8de2 0x1c741ea87ca9737)))))) (q (q (q (q (q (w 0x1c541ea8742979f 0x2e1408e8a0e97ef 0x1a8635087dc941f 0x1cc03c82d30071) (w 0x130401183e48073 0x1e244758659170b 0x93c4ae4c1b8c9a 0x5ee0bd803892bb)) (q (w 0x307638980611035 0x9220fc317083d 0x5fc0484025827e 0x4fe047866a8123) (w 0x8a20bfc08d0d39 0x8c11642298046 0x89e0118226845b 0x512335c00b138d))) (q (q (w 0x11745914145909e 0x115622a8b448d3b 0x21d24a4c3331291 0xa0c547487581f6) (w 0x17de10c85f6951f 0x135222cc45913e5 0x174c5b544d589ba 0x26862e989a093e7)) (q (w 0x54a45dc4451175 0x8c155415381f6 0x16b606c85ac8557 0x16da591c0e11791) (w 0x175c1dc45b7892e 0x28760708a1c8773 0x7525a2c0f51699 0x12242b741d58b3e)))) (q (q (q (w 0x173e2e78756969b 0x7b23abc28d151d 0x175422c41ed8046 0x117622e8a8888b3) (w 0x22ea0f5c02303d5 0x175c15c48bb8b12 0x269e28989a68573 0x1e6a22fc45f1531)) (q (w 0x245074a89811a 0x3540bf4a0f8202 0xca411b417f8d02 0x324264817902ba) (w 0x5cc35f40c9848a 0x2d2c1a781328653 0x4ce50b88a1117e 0x1514547c7791805))) (q (q (w 0x19d4064820f0416 0x24f405b826504ce 0x17d2064c181048a 0x12457d4a9997e2) (w 0x1265fc8937162e 0x1be40c984c10771 0x2d2e3ec87d50fba 0x4cc0248023022e)) (q (w 0x1f744d086f88267 0x8c35c87d90faa 0x26862368a170d0e 0x12de25b80231641) (w 0x141c26584cd1371 0x2cdc1dc85ad02c6 0x1be438e8b210326 0x1f6c3af87d10fba))))) (q (q (q (q (w 0x8c3eb87d90f8a 0x12de29484b68773 0x32409981a10091 0x94412682691476) (w 0x2345c5404984ca 0x12623080490267 0x1094049891101dd 0x68408b89a10172)) (q (w 0x12602482690192 0x2c8435e814b0d51 0x8e406480490b5b 0x1261328251049a) (w 0x9a451d81a11511 0x26e40468c089373 0x94409980491373 0x118451d8265049a))) (q (q (w 0x141a7800c8093 0x23f448a8b2d0012 0x285c4508425166f 0x156c11643b98772) (w 0x14e42f586a516ee 0x52c2e886e51142 0x1af40118bd907ca 0x2cb459081d3162e)) (q (w 0x2e2c1dc88b31816 0x36438e43b988c2 0x2a64133455b8df2 0x2d6a54cc79b04a6) (w 0x8c5ec82530af2 0x302c59081d31812 0x8441dc8a991166 0x1240fe820f0416)))) (q (q (q (w 0x12da024c0c90302 0x324024887502ca 0x934230813304d2 0x99412689b904ca) (w 0xee602488751476 0x2c436b852d1835 0x99c0c889d10126 0x8c25b8c0904a6)) (q (w 0x8445968b211716 0xee40fe820f0416 0x324230804910ea 0x9340d185ac8093) (w 0x99425d82690472 0x1414573864c8773 0x24542e08009000a 0x15e435284250a42))) (q (q (w 0x8c5ec86e5142e 0x74c49b8b170d7a 0x82c10781fd1642 0x147c1dc82111716) (w 0x12de23080c90092 0x2b94385850515cd 0x36412985210b86 0x12dc2bc86a51812)) (q (w 0x1a8c0118bd90dca 0x74c49b8b170d7a 0x82c108895f1642 0x147c1dc81fd041e) (w 0x1ba024c0c90092 0x1bd225bc24d17e2 0x12ee23886831446 0x153c0978a0f0241)))))))) (q (q (q (q (q (q (q (w 0x19d4134824d04a2 0x324024821312ee 0x24ec43440498302 0x2052064c9d30392) (w 0x12ea0e4c70d00c2 0x1e8225dc52d1202 0x1a7a3d0cb4b1202 0x5b40ae49b989ea)) (q (w 0xed413380b71533 0x22b40644ae7848a 0x9941348239025e 0x10943418b37041e) (w 0x12dc4d088a1112e 0x1245738b4b0046 0x12457384bb0302 0x6845c640c98302))) (q (q (w 0x6a45ca83bc8977 0x8c4608a930cda 0x146c59086bd0296 0x1cf2456c8b30d3e) (w 0x156c06b82111476 0x28ec54449a18df2 0x1a7c0fa8a4c9513 0x14b448086e0966f)) (q (w 0x23f405a8425166e 0x1e6c1298267034e 0x8c544820f0422 0x118409980c91342) (w 0x3260c0804915ce 0x1b5c48a83470f45 0x228450b820f084a 0x8c4af8b810772)))) (q (q (q (w 0x60457385230dea 0x152413346e18092 0x1e8e12985c30a93 0x1b845ec879b0af2) (w 0xee41e981fd0422 0x24dc59081d30046 0x2e04064895f11ae 0x3260c0804915ce)) (q (w 0x1de45078be50ae1 0x1b5c56d8425122a 0x96459688ad0a5a 0x74c1e98b210046) (w 0x26c45ec46e19166 0xee411c81fd044e 0x52c2f586e115ca 0x74c35e80230ba2))) (q (q (w 0x302c25d8b2104b2 0x60457380c91166 0x3072064cb810092 0x11a4342888b0b46) (w 0x2c442d384250af2 0x1e6c1298267034e 0x2a240fe820f0422 0x14a425689010f42)) (q (w 0x32428f81330a4e 0xee60c084610092 0x109426089150259 0xd1444b8adb0b32) (w 0x2cb459086d70046 0x24c60584bb03a6 0x147c25681330772 0x60406485270a52))))) (q (q (q (q (w 0x3265c0804908c2 0x9a41fe81f90079 0x324109833312ee 0x99a024c4610092) (w 0x25c02440c991c2 0x141430985c28093 0x210c45789f30af2 0x17ac030880d0a5a)) (q (w 0x52c44b85d10d6a 0x24b2096c0231096 0x21dc09688450a52 0x2a32096c7050302) (w 0x9ec2b741338876 0xee605888e883f3 0x102a1fec20b16b1 0x1da41b6847d0d32))) (q (q (w 0x152c01189728ba3 0xddc29482fc8a97 0x1a165bd87ca8c27 0x306a34cc0230b09) (w 0x2e447546e19706 0x22b6514847c8f43 0x16c2496c3fb0dc5 0x84c0ec81e509aa)) (q (w 0x1240b2879289ab 0xa7c41a416584d2 0x120a4b9c3bf08b6 0x2c3a241c5050b7e) (w 0x268613282451702 0x10ec4d8c89b08f1 0x105421289b093e7 0x120c4f98bf906fa)))) (q (q (q (w 0x225c37286b512a2 0x2c8458b8b2d0046 0x6440b289a1177a 0x994134824504a2) (w 0x6f45b341659702 0x13242fa85150652 0x130408941bd927a 0x21142be861f099a)) (q (w 0x21d4594869507ca 0x1e4c5c5802302c6 0x20fc42488470f9e 0x2fe2089c84b0eea) (w 0x24dc3518b210a96 0x1712241c1d3162e 0xbda4d0c479133e 0x164c21d848310ea))) (q (q (w 0x6f408989a1088a 0x83c10882670322 0x79c024816503fa 0x149c60d41139702) (w 0x245428e80050012 0x152c5fc843b13e6 0x1a8c590876907ae 0x2fa45de8793162e)) (q (w 0x844089824504a2 0x1240b281fd041e 0x1a6459041139702 0x10ec5fc837d180a) (w 0x1243c989a1084a 0x2e0446b895f162e 0x91428f85ac82cb 0x235c49b81650472)))))) (q (q (q (q (q (w 0x44e5c0811312be 0x9442a7812f01c9 0x25dc33a8269048a 0x44e5c081130426) (w 0x2c1a0b2c52d1685 0x1f543e484c112f6 0x1f743ec8b7b0df2 0x62c39044838f96)) (q (w 0x1f3a0c5c6ef0e5a 0x2c7a2a5c84513a6 0x1bd40978a710472 0x209c1eb872e92f7) (w 0x10ec2de8a8c9343 0x1da405282950ee6 0x1f1c49780a591e2 0x23dc052492f8656))) (q (q (w 0x14cc49789d30ff6 0x91411c81810d3e 0x14b425d86f4814b 0x8e4122854b014a) (w 0x4bc53881a90092 0x3e4107826504d2 0x29c40d4876b0226 0x99411c8269025e)) (q (w 0x5b460240a5841e 0x2e0412283b504ce 0x2e240ce812c8a97 0x212c42387cf0f26) (w 0x10ec0b28b36825b 0x2c840ce88fd0df2 0x2942a58267025a 0x84402481131702)))) (q (q (q (w 0x24370416584ca 0x2cda370c937000a 0x7f437088fd0876 0x99c09682f70942) (w 0x44c5c080a50a96 0x1b8613282110092 0x140048b831139 0x6ea497c1d3126e)) (q (w 0x20240ddc1cd06fe 0x117454986a9082a 0x2d242d084950252 0x1b440a5887f183a) (w 0x8c3728951112e 0x21b44d0889c8253 0x23f4212843b0252 0x14b44978163033a))) (q (q (w 0x4b40b280230dc2 0x2e042ab804903ce 0x8440fe80a50a96 0x12842bc819104ca) (w 0x4a6089826705ee 0x4a411c82510b59 0x44c5c080a50a96 0x4a60c58730814b)) (q (w 0x12ec132897b04d1 0x149c29484ad041e 0x5960c08113014a 0x644590819d0905) (w 0x30744f881288317 0x20a416c88248253 0x1ad43688129105a 0x69c2d38579112e))))) (q (q (q (q (w 0x4a601181910302 0x17144ef84451519 0x2eac2b08a4c839b 0x73425085890ef2) (w 0x4a40ce82590202 0x7f4108812d0316 0x2e04024826504ce 0x2942938529095a)) (q (w 0x4a60b281810226 0x128414981331229 0x16f42f28502825b 0x1de44fb85710b76) (w 0x2f8c3c9812d0d7e 0x2940b2812904a2 0x2965c081130092 0x27dc526843b0dc5))) (q (q (w 0x1e4c080812d0ef2 0x2944af88d712d2 0x29608980491702 0x44e3e583d30f9d) (w 0x4a641283d70e59 0x1b9c11f8241152d 0x20e46b85250106 0xa9a096c24f1249)) (q (w 0x105200cc4ab0032 0x229433982291536 0x29dc4f582b08267 0x3dc3d841658722) (w 0x45e10781168317 0xa520e6c3910845 0x83c0c542d98cd2 0x99410781bc8317)))) (q (q (q (w 0x6f6122826707fa 0x14a40ae80f50a95 0x6f41da84ad008a 0x82c4a341bd848a) (w 0x9140848153180a 0x9140de81090a96 0x17d40c4897482a7 0xca40f94189848a)) (q (w 0x2db4037820f0992 0x14ac122893d0312 0x29c4602406f82a6 0x1a7c029818d02a2) (w 0x1bc29581c3076a 0x1be12281530a4a 0x96424f87790ae1 0x2920a9c5a70b86))) (q (q (w 0x1bc052c6e7012e 0x8c26089228313 0x2cb40e981030902 0x153c58b86bd1642) (w 0x62c5c08269028a 0x14ac0378189173e 0x7dc01341458312 0x1b3c08084a10526)) (q (w 0x146c1328269032e 0x2e7c0a2852b0d3e 0xf5c5c240278312 0x2c8459681d30f4e) (w 0x83c49386a3126e 0x9c0fe820b0422 0x1e4a013c18900de 0x1be49b81d307a6))))))) (q (q (q (w 0x21c441483d3108d 0x62e08987dc828b 0x16620c6c19704d1 0x10ac41e41bd868a) (w 0x2bbc46f845c8387 0x25c01341f38856 0x9c2928188804f 0x17d4107854a804f)) (q (w 0x2e04122826704ca 0x9c29380a50313 0x99c2a885c6814b 0x7de226825308f6) (w 0x296013852f0149 0x292105c8fb13cd 0x1afa013c0270a42 0x59c5e240a582a2))) (w 0x84605b8a9e82cf 0xa4e05b80b30d01 0x1e22194c38d0ae5 0x38d8162)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(12,487301631484064890391735115939970007236679),(14,936858134101762188),(17,516155),(18,128103306305670),(19,136351723815006),(24,95663820357678),(25,7822338328240803946633),(28,6494010602255776055430),(30,9187573055373639614641),(33,918845935957803149),(36,824229107063308335),(38,13208386729564038815782),(39,119859250954375),(41,133605830860978),(42,66498447197157976588845200),(53,12282405040),(54,117660227911766),(55,74961665921321318558793817),(63,75264635309063060177043639),(65,1085468127053725742),(66,46528578015425499835378630977015398408),(68,65289816507438526236926088),(72,130302598029450),(76,1094498417932353582),(80,108202698242195238399959087),(82,8412557569709665771688),(84,977395478617530508),(97,8265069165717538734161),(98,13355924648408021327914),(100,8855504611858042912912),(103,995414277253963912),(111,2170465435547780508135207559380998),(114,1026919682631073959),(115,106664104640646),(116,12483739827),(117,15234842758),(118,499769),(119,106663970422918),(120,106664238858374),(121,106664775729286),(128,107214464712872),(132,132503769112745),(135,2089335797133173826439968242941962),(137,8265105217604838694970),(139,1089998115900416169),(140,9150639029324163661929),(141,75264635363083714307678375),(143,819750800968704134),(144,599232499111769452597506064552),(145,14429921343),(147,16443211957),(148,8486466127797655748697),(150,11745468573),(152,101716571013289),(153,1022612225890261608217790873659),(159,14429536280),(162,9150666047630171045977),(166,136903694680245),(169,9003105611884946423976),(173,837765199746654346),(174,1053937981860438154),(175,1053944578930204810),(176,1053944579064422538),(178,40380067307745012927016967075641491650),(179,1414190210405064749),(189,57128239009920278980599942),(191,6752210968394861387809),(193,132506252443793),(196,1117024664688222391),(197,9150593984536695742522),(198,12349464745),(221,18943527406226800704871739053606010920),(222,124523824041336581714018383),(225,9150566911255912357917),(226,102266796671155),(227,133053122248883),(228,1053955572166901807),(230,1094495670428688586),(232,8892357580805304238225),(233,1116991675178483832),(234,62476312249936261170533370821792563266),(239,16711606448),(241,1035945575462789254),(245,11585037196439035723823),(246,1396179110363332663),(249,34156102444244244965359645),(251,15705317533),(252,134156727894211),(256,1121531012490952889),(260,8412526040113757872262),(261,8892357587952532521154),(264,102816619544622),(271,136904768684185),(274,15839207605),(275,1414163272303001642),(276,172627352576050),(277,13651108587333000773682),(278,172627285393450),(279,9187577560622870315190),(281,819734302320672815),(292,75264598451605360051028162),(298,134155184021661),(299,534854176828936418478844510361),(300,124806650757288),(301,136901815558313),(309,500915750973232424705161973518060919259202),(320,14794739153262386675778),(329,12550455324),(334,15705333935),(337,9150548930945954291766),(339,247614002861602096447494873094),(340,133605831139541),(341,28413151371721600211050538),(344,69521204589670402503540930),(345,95),(348,34155991763780352463994912),(352,128657491853515),(354,299615645461891783585207672888),(357,70428415467721786926940354),(358,8892357587952666812610),(364,571997214891525551191091675330),(366,2028466291749516073564784185065478),(367,1630361895557636173),(372,12175256455500821782538),(373,262467771954377678683050688518),(374,3724368744495445259213762556098501381221564482),(377,8301953677456122576942),(379,1099010266178748593),(382,981897982156300426),(383,8634067138824709456076),(384,1053962173263995018),(385,9150593986187239162008),(391,8929151952371149709393),(393,124523344331401877609070604),(400,6494028618853308776584),(403,1094495120471548039),(404,1099011914171326642),(406,108202698242201285848326219),(409,2040049),(415,12322848430735546228806),(417,9150427333757626589336),(431,9187505493132220842129),(432,75264598415557869253886109),(433,34760011924705550136705079),(435,75264487744095128357609640),(439,9003020034147788226716),(442,156546505898354161178027518096747805097990),(443,1090000867967975594),(444,614091408168631960482851913922),(450,916177787583101432530488442964),(451,282280555275775397087943393298),(452,12470512453668838203410),(454,136349979033720),(457,119861130461395),(458,133055269994707),(459,133055538430163),(460,133055538446547),(462,1099010266179010769),(476,123155839500384),(481,15839232181),(494,12617973809),(498,38690090808160015501213752),(500,9187505488733838868674),(501,8412692696941886718105),(514,1121528264047395029),(515,1117015867454570701),(516,1121529913046417592),(527,15705284811),(538,247616118703174372530829410332),(539,8670983144970466771151),(547,68917073725759463754014865),(554,1558298803491717149),(555,8855274904080005603375),(556,12987052816778052313120),(557,1540294300586934359),(558,1558304301117038671),(559,1540287703315832911),(561,616567287988934789903635005634),(571,123709017530457),(578,194621209362531),(579,194621209395299),(581,111829918476942290041921591),(582,16242229475),(583,1089998668676251814),(584,1089984369185931311),(590,16711983320),(594,72845898185577620919910594),(603,1080964528030990480),(605,12282306705),(609,112443752355270242096283730),(611,2454431560583041301546289728946210),(612,1117025764334076084),(615,1878064824006098994),(616,1950092727270432806),(617,8633913996085943459883),(618,9187564020133684224177),(624,5050914272049770234123288969674921),(625,1080992019110232232),(626,74962293209714411527602344),(627,1117024664621293736),(629,15101239507),(646,851282595832750218),(647,1639371844329504812),(653,133605830877365),(654,1080994218401956012),(674,1117021912755003565),(675,2028466291749516060052333485178886),(676,16175177916),(678,1121523863249158325),(679,8929061902373466046630),(680,130307833077937),(685,6862873421734660751393),(688,15101288656),(703,1675403390463148084),(704,1675405039931916340),(706,4722789871818260496446),(713,1117027414004367540),(715,75264044999737504878420162),(716,15200662114420969373776),(719,1693423836756484184),(723,16376488109),(724,1058466323519676623),(731,33853944681719847509622818),(741,614092315121305136628386701484),(743,12215238719),(744,614090803336724210853124178064),(748,14351864145614343323654),(749,113813011087441),(750,14315123789751604543522),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,1026944424864284875),(755,75264635363109006095352008),(756,2810167),(757,3547451),(758,136903225057464),(760,3252489),(763,123709555024025),(764,3252501),(766,316949223900415307494430392345),(767,2892057),(768,1121530463204958380),(769,3514649),(770,100065759191064),(771,15101264077),(772,136904298914000),(773,3547421),(775,14647165183078376472610),(776,14794739135668052885538),(777,73148720008353628869181578),(778,3187043),(779,120410952892440),(780,108203325476538538166509615),(783,3481903),(784,3547439),(785,1116996073896181912),(786,1121515066820534441),(788,15369437304),(791,3547447),(792,8892357587952331268290),(793,316949224232528776009104212016),(797,13872496542762679066649),(798,36573585135081780064796704),(799,1117025764669882573),(800,316949224232528776009641082936),(801,133053592027315),(802,14647165200672710262850),(803,14942313105852063088706),(804,9262121061),(805,12416393279),(806,126453099315302),(807,8265136760399987286172),(808,12550766745),(809,133050169081970),(810,3187019),(811,1121521666642018498),(812,131950657454192),(814,3481935),(815,3514703),(816,3187027),(818,100949254004974105169363023),(821,13087727702),(822,3514711),(824,1121520015294005401),(825,3383643),(826,16711647415),(829,3514715),(831,8929282601297611768013),(832,85771169087516),(834,9150548933144977547322),(836,136905573990583),(837,128652122570858),(839,15369060486),(842,233105055793214),(843,3449191),(844,4722789871818260496443),(846,12322906976431257542726),(847,15705358563),(848,614085966194320428728758779936),(850,3416427),(851,32342381650910976496230442),(852,576512433376944170),(855,103916332564659),(856,8929075414271926919334),(857,1859759),(859,16376365229),(860,3481969),(861,136355885244595),(862,1053941280395296874),(863,1026919682631098536),(864,2353044269853599608671035514503206),(865,3449203),(870,1121529913650503862),(873,130306826453197),(874,1013428677374484683),(875,927840490828922958),(876,8486430115490425069607),(877,1089990971021205705),(878,927817398533611537),(879,1026944424595751106),(881,8892357587952868163778),(882,228707009282110),(883,102266259095598),(884,871548477452536443168008896591),(885,118209714241560),(886,136905507012792),(889,3984978645767349035055),(890,927843787483856943),(907,83572145831960),(923,12483764403),(924,8265123242997524987979),(939,132506252288153),(940,1026940026280878283),(942,102816552108086),(944,1121521663957368967),(946,819750794995089425),(947,837748700830187567),(948,1117016417008984216),(949,576512433376944178),(951,1507501),(953,15101296841),(955,1008905283852566574),(956,1026919683100868776),(957,13208337187768711635017),(959,16711647385),(960,190773858123838),(961,38689574245281106435366974),(963,16712081577),(964,136348703965304),(968,8265123215511814979677),(969,1008905284121591904),(970,109411771653779054783848495),(971,5756032745219017154593),(973,702645114417979425),(974,1427412408315340722540740887767088166741721120),(975,11437499272096421175334),(976,120409006587962),(977,16376537245),(979,1035926881885814886),(1015,68916815336218498604269724),(1017,8486331036855090684078),(1040,238048294428714),(1082,136355684114605),(1083,8264925050529462878257),(1084,1639370194860736556),(1085,12322934001327489499206),(1086,1026942225639678146),(1087,38689094494803559316799526),(1088,1121521666641903761),(1089,2941231),(1090,9150621011627119288416),(1091,9150621011629736509529),(1092,9150666047626010296409),(1093,3449209),(1094,123709555286215),(1095,15101288649),(1096,2454451367624149564049094705676313),(1097,9150620988537844391975),(1098,13872496542763753201752),(1099,227057741840446),(1100,1094495120404390089),(1101,1117025764334338265),(1102,38690090862203211029659704),(1103,41210936157714508550445179092798521376),(1104,38689205319405182097276960),(1105,15839494261),(1107,133605830910133),(1108,3481959),(1109,316947410622438425180156444710),(1110,8412728721890614984857),(1111,36574286196931022201487422),(1112,123708548259985),(1113,117660227608662),(1114,316946806196426614562297086022),(1115,108202661326189092844003375),(1116,8412670175645416308881),(1117,8966198612391372693708),(1118,91277699689437103546294314),(1119,8855419025868775497821),(1120,235304079048766),(1121,4722789855323237048370),(1122,8264974609920868843616),(1123,106664641511558),(1124,134706416500947),(1125,16375980203),(1126,136905506832562),(1127,102816753746073),(1128,123709018415257),(1129,117657006293078),(1130,3514721),(1131,16174735529),(1132,132506252411081),(1133,3449143),(1134,1896049531741986854),(1136,8855504605810728960144),(1137,75264635345095707097440450),(1138,3416379),(1139,119856029548634),(1140,123154564431968),(1141,102263843504186),(1142,102265118572602),(1143,68917073748282960456048834),(1144,1026944424595808450),(1145,230906032537662),(1146,1121521666642010306),(1147,1026944423991722137),(1148,1026942224498704541),(1149,1026944424931295426),(1150,1802413),(1151,1008919575893114927),(1152,1080977169931051089),(1153,8412728724089973891266),(1154,15839494205),(1155,15839469781),(1156,128654538801323),(1157,4868357729731675722535571008536748),(1158,819754099772031030),(1159,136905507045596),(1160,14765744323),(1161,13097638680886774136866),(1162,1876188),(1163,8302021240798932779202),(1164,3449175),(1165,11437260581316103290899),(1166,517946946456313894),(1167,136904701575337),(1168,100064820248630),(1170,12617900205),(1171,1433773),(1172,1026942225773822146),(1173,9150593984536427307062),(1174,72846193360509896333213849),(1176,990912328639307915),(1177,8634112112688173015079),(1178,990912329109119178),(1179,963869287847886934),(1180,14315123807345938333762),(1181,106389641527148872540094481),(1182,1876156),(1183,133606502310101),(1184,136905506881720),(1185,16309330098),(1186,29922832695026112912244742),(1188,16242319533),(1189,270248416926646310),(1190,136905506963634),(1191,102266259734699),(1192,3416411),(1193,9187573047676253159636),(1194,1085491220087185486),(1195,136905507012824),(1196,136355549806721),(1197,1117015865105063990),(1198,16174653597),(1199,1974445),(1200,8486484121853924925523),(1201,316946805790553200696800821280),(1202,8929260079443331440723),(1203,13208413754460270542886),(1204,1974499),(1205,113258959781966),(1206,8634085096041432768608),(1207,1117019166458519654),(1208,16309330130),(1209,846820508149126330986011484239),(1211,16711983288),(1212,15637872809),(1214,1080965077316993168),(1215,8412544060560386654376),(1216,1116994424628682904),(1217,3039547),(1218,8486484158686758821927),(1219,8412728729038447247554),(1220,12617900177),(1221,133605428265141),(1222,7896039728446677811286),(1223,8634085135073625366571),(1224,133606502006965),(1225,13651113095330943262770),(1226,13208332681418425950255),(1227,3416435),(1228,12617424989),(1229,9150639005139001606187),(1230,1008885487811289135),(1231,1117027414004408500),(1233,113643749955255696299327544),(1234,14764908605),(1235,8670987648569557205164),(1236,2213875032013178028070),(1237,8929215044004330766538),(1238,13651108582383788974135),(1239,8412701701392228221122),(1241,927827288299634705),(1242,3481963),(1243,8892357587952599703746),(1244,15906685155),(1245,15839494325),(1246,9150675061427435962580),(1247,1414193508939948087),(1248,927827294809350172),(1249,113261912113215),(1250,9150688561780017922200),(1251,12282052694),(1252,136901815623856),(1253,12617883793),(1254,92918464479368),(1255,133605428469948),(1256,56823682922945777238523952),(1258,117659959230603),(1259,9150688575525389566132),(1260,1116992769656299574),(1261,136904298832025),(1262,16376365243),(1263,134155519877308),(1264,289712427268365160154757873716),(1265,117658281361494),(1266,68917073748282960992985282),(1267,8892357587952868188354),(1268,9039931536143424225474),(1269,8412728726839155589314),(1270,12617916585),(1271,9187505493132019597506),(1274,136903694680169),(1275,133605831123122),(1276,1914089222441812010),(1277,1914089222441615402),(1278,1121530462063894697),(1279,136905573990569),(1280,1035935120370294823),(1281,1094498968359362743),(1282,1507377),(1283,995414279334830278),(1284,123709823754385),(1285,62871522074278510919254150),(1286,7674746338161263214731),(1288,1482928),(1289,131953543463056),(1290,9150593986187910349000),(1291,38689205319407381657403424),(1292,38689094629935189449990191),(1293,8265123232005697019962),(1294,2028404386284037923462673126735878),(1295,15839494331),(1296,117660294234140),(1297,227057741840443),(1298,123709555335313),(1299,102816753819818),(1300,8412728726838417309849),(1301,100066095317046),(1302,1562783159316570150),(1303,8412728729037172129949),(1304,13577312604388730871887),(1305,123709823770769),(1306,8412728726287990104209),(1307,12349415569),(1308,1035925232752582790),(1309,1507485),(1310,129757473317052),(1311,12550865053),(1312,11812544649),(1313,114361021833361),(1314,128105722544297),(1315,119861331804371),(1316,38689205319407381120532512),(1317,73148682903179255057121453),(1319,9003074082841747325122),(1320,38689205319406831163392032),(1321,38690090763106424826773529),(1322,118761685926023),(1323,62871669684270893469147274),(1324,1441849),(1325,15637807273),(1326,16174776495),(1327,1035941170838364177),(1328,102266258841655),(1329,1950092727203282982),(1330,34156139369260888915304480),(1331,8929215044004330725581),(1332,136903694917816),(1333,126458401571015),(1334,1094478076094881962),(1335,13208413754460270772294),(1337,12550848575),(1338,1121529913046130869),(1339,1058469622188753101),(1340,11812544665),(1341,11611119761),(1342,100949475365906288218857546),(1343,11342651537),(1344,12617949337),(1345,466993),(1346,123709488259280),(1347,8412728726289198416066),(1349,12147990681),(1350,9003105606939157643476),(1351,1026923531458674856),(1352,12349513885),(1353,576512433309761578),(1354,123708816728209),(1356,1053939631262097546),(1358,103366643777689),(1360,1099010266179010764),(1361,12617908281),(1362,927841588460568623),(1363,16174743697),(1364,8633923006042299809964),(1365,1666466560019808338),(1366,8486321992267675230262),(1367,16174768301),(1368,117659489140822),(1369,101716369547318),(1370,9187505488733100589209),(1371,136904298954965),(1372,136905640829109),(1373,13208332681419566997542),(1374,1117025764334338260),(1375,1540145),(1376,936852638154465425),(1377,134706416238771),(1378,123159731847264),(1379,8486511180284925698087),(1380,16711876789),(1381,123160000249952),(1382,1441949),(1383,1094498968359354550),(1384,118761684885575),(1385,16711549081),(1386,1094498968963571890),(1387,8966135553749580988598),(1388,120960037912749),(1389,4169401060405654708286),(1390,128654740144299),(1391,8929206035155875692742),(1392,119861196963930),(1393,8855283929428987838608),(1394,16174776465),(1396,134156727894099),(1397,136905572950073),(1398,41376846315334957961766277215939657873),(1399,12987016787981905813536),(1400,1035947225669755014),(1401,16376496315),(1402,599233709292125307270466224332),(1403,1121529913650462902),(1404,1080977169931173935),(1405,810742502202245148),(1406,129207381745837),(1407,136905506881717),(1408,8929070911221921120426),(1409,16711590045),(1410,8929215044004330766411),(1411,111225898279992691517685777),(1412,1612416766616059942),(1413,38689906390261073732845630),(1414,599231896087867832412541731028),(1417,136904768684201),(1418,118210520572042),(1419,1089970077414260850),(1420,68917073730263064254103705),(1421,1089970077749862514),(1422,8412589094907325849775),(1424,837768498281513018),(1425,247607957310063223079140941863),(1426,1013422628717961364),(1427,8929066404873380405418),(1429,121510666354899),(1430,1080962878159519856),(1431,16711549097),(1432,128653397639274),(1433,123157852766304),(1434,123154295685178),(1436,6420169582762187407393),(1437,1099011912761753775),(1438,9150287705671201398812),(1439,9150566928848098377817),(1440,6826115059173484216454),(1442,1053944579802652841),(1443,6863008549519725232191),(1444,981897978128842799),(1446,1099011915513651410),(1447,1053921484756082735),(1448,684626313499500568),(1449,136905507045564),(1450,963870387493060671),(1451,1532088),(1452,12550865077),(1453,1099010266178748588),(1454,73753330280427306270163115),(1455,131953946173615),(1456,14832812243),(1457,878300895263449260),(1458,8412728724089973784721),(1459,12550815914),(1460,1080994218401956011),(1462,12550865072),(1463,1896078671618916402),(1464,136901748457641),(1465,112443752355270242096021554),(1466,1117024664621359272),(1467,13355929156955920621615),(1468,136901480038566),(1469,9150422813659485626426),(1470,8412728728487013326993),(1471,1121524962492252266),(1472,1499317),(1475,1121529913448792245),(1477,1117015867252736089),(1479,10268786742),(1480,12282355881),(1481,1080981022584717456),(1483,1103483076057931942),(1484,136905506914492),(1485,8634085150470546735193),(1486,8929233021562488823895),(1487,12349464749),(1488,977395481838755980),(1489,8855364996965891448886),(1490,819754100107386934),(1491,68917073743778261719703746),(1492,8412728725739174199490),(1493,4624946526731039330177480918401192),(1494,103369872980075242456801334),(1495,14631510227),(1496,4722884448507866341431),(1497,8043744288724418265240),(1498,1026919682966642856),(1499,16711647413),(1500,2039989),(1501,57128607985339099164016703),(1503,316941969976580762539573641245),(1504,11437445230550160171055),(1505,896375582583995310105178890287),(1506,172627352576042),(1507,108203104088588605979025455),(1509,108211921663782136047779847),(1510,28992077886),(1511,7896044216647773003834),(1512,6862999540671202861114),(1513,128650914431082),(1514,73450656238788712510881960),(1515,9187577554025263235241),(1517,1035907085978165295),(1518,1286201),(1519,7626800101776549144912080545464376),(1520,886401642303803698614343491631),(1521,15235260584),(1523,1121524415823896765),(1524,136352126795896),(1525,134156526633141),(1526,8855491099955487432747),(1527,1482905),(1528,1080963428250927248),(1529,8855364976073895190575),(1530,12550774929),(1531,7895909108658951888924),(1532,981883686357368922),(1533,8855473044873370263623),(1534,9150512885652569923662),(1535,9150422813660022513722),(1536,58491062362195244701993486051009331232),(1539,810742502202146832),(1540,54408008319310178454085665),(1541,1417361),(1542,16711491729),(1543,8486186877131357364311),(1544,7600761203479598972961),(1545,8855139800492855271457),(1546,4868288383326301690489291560960033),(1547,6789212565475876470904),(1548,75264598415575460902961320),(1550,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd2115c37d0455 0xbbc4f743758702 0xa242898a4e876b 0x120e09d807687fb) (w 0xf2a194c5890651 0x277a256c27b04ee 0x226c07d817d133e 0xc644d5454b8876)) (q (w 0x9e41da45a1851e 0xbfc17d8422876b 0x27ac18f889a8b5b 0x260c4df45f587de) (w 0xd4445d89028cd3 0x201c14a435986b2 0x1a8e1f783ed10be 0x1bda1eec3dd0a7d))) (q (q (w 0x1b74006453f8eca 0x27ac1c88a768d9f 0x1b761f3891506f2 0xe3e147838f05fd) (w 0x15a370c3d70e41 0x5de03a807b02ee 0x23c23b2c0b70ca5 0x25432c47b193d6)) (q (w 0x229605c86588f97 0x1e2246fc0b90ca5 0x1ffc14a4923812a 0x9ec567492f90ae) (w 0xea4158494784fa 0x25ee36d88fa92eb 0x1e0a4c1c2b3112d 0xacc3c0499f86e2)))) (q (q (q (w 0x2686011878188ba 0xaaa4d8cc0d1659 0x25c416c49d385c2 0x27c614b869c85b3) (w 0x11f24f9c95108b9 0x25d45b24a0f86ca 0x14ac3738b4906ca 0xacc419822308fa)) (q (w 0x21a45f689d286cb 0x253a4bac2b30446 0x12742f349d382de 0x3a425885708bcf) (w 0x288a526c6890b5e 0x85c0e24a238566 0x1a24538c5b30ae2 0x86c3128b2e9513))) (q (q (w 0xac41d48a868c4b 0x2a5e1598a48950f 0x1e0a54dc0270389 0x65c5974a9f95d2) (w 0x202c1a2883895cf 0x2c3e56d883895d3 0x2c0c6068a7b0f4d 0x63610c818c9623)) (q (w 0x2b3a58fc2b30829 0x254458f4b29812e 0x1a661598698966f 0xacc4178b3f142d) (w 0x193e144864e9687 0xb840a582390555 0x20cc40888530b86 0x7125a5c2b3093e))))) (q (q (q (q (w 0x23ec1b7824d012e 0x148434f85710552 0x88c29286e71696 0x193a5b5c2b3084a) (w 0x15c25b5cb6b11b2 0x126c42f85d31536 0x111447d892f01fe 0x203254dc2b30892)) (q (w 0x26864ac88451342 0x12e61e584b91651 0x2684480879b1491 0x2686159802312b2) (w 0x2684417879b1685 0x15c4075808f141a 0xc74192824d038a 0x12e41d4845306de))) (q (q (w 0x88c0118425012a 0x12e61598959004e 0xaa42b886af06dd 0x9c11184b90d3e) (w 0x88c54d82b312b2 0x52c35344b996d6 0x268634c8b488d4f 0x292640d85d3102d)) (q (w 0x2ca643685d310d1 0x2d0e41e85d31071 0x26845248b290d4e 0x15c459d847f0dce) (w 0x25c1e581c506e2 0x88c23e8b65058e 0xacc146828b17d6 0x26860e28b3a8d4f)))) (q (q (q (w 0x193a16cc2d90d3d 0x10945b584b90d4e 0x152612985488973 0x99a353c7a30971) (w 0x12e412987a385ee 0x175440d44b98d4e 0x29142aa46a7901a 0x17540e94a4589ca)) (q (w 0x23c3114b6b8f26 0x16f45c2c0971707 0x2b3a25cc4b90b16 0x175442242d985b2) (w 0x88c373814b1336 0x17544174b898566 0x67c2aa4b8d907a 0x2a6c2508294972b))) (q (q (w 0x28b254dc4450892 0x1cc40868415040e 0x8c43888630f7e 0x174c60e44158566) (w 0xdc41b28699082a 0x11f45b282c70796 0x149c295808f0dce 0x2a6c1468445084a)) (q (w 0xacc11184b90a3e 0x219c2e98862851b 0x10564ac869886cb 0x28360478a0d15c1) (w 0xc7419284151692 0xac41b883a908a6 0x147c146864f0a4e 0x12e429586e7084a)))))) (q (q (q (q (q (w 0x54a146c2b30446 0x105607f80f90942 0x3a411284f500a5 0xa341298a3b1706) (w 0xa3604b82230972 0x135c2598a070529 0x169c5a9869f0646 0x2a2410b825917c6)) (q (w 0x250424e85af13fe 0xa36111828d0b06 0x2852259c3ed11f5 0x214a25cc3ad0c9e) (w 0x25c64088971133e 0x2544422845d1019 0x10944b886e50966 0x2d2a4b8c2b30046))) (q (q (w 0x67c272499f8942 0x1e542db81250f26 0x19e41b789b50b16 0x117411c823d0476) (w 0x1ce418283230556 0x193c22987471712 0x12cc3ba880d108a 0x1b9c4b8899f10fa)) (q (w 0xeb411184250a4a 0x8ee1598535051a 0x28ec2a482250c45 0x14645ca454984a6) (w 0x42428d8792933f 0x113429085490d3e 0x21f416a899f04a6 0x114442083eb052a)))) (q (q (q (w 0xa341d6823b089a 0x8ee1f68a9a8213 0x42411d895912e1 0x8ea084c223051a) (w 0x11fc3bd423b8a3e 0x1b4434b856f03aa 0x225c4798579073e 0x22141828371115e)) (q (w 0x149c22986991086 0xf340118557084a 0x25643f5884b075a 0x8ec406851f108e) (w 0xacc111828d0212 0x170c28283dc83ab 0x225c2bc81fd0d6a 0x210c44288af0c82))) (q (q (w 0x211c0ea82530a4e 0x8ec425851f12b2 0xf3411180230212 0xa32084c2b3051a) (w 0x75608484610972 0x75411dc0970a91 0x94c49e845107d6 0xbda1eec28d03aa)) (q (w 0x94c13386230b16 0xfac1ee8959004e 0x7542288253127a 0xacc0848461051a) (w 0x75c27a857087bb 0x28ec311858b044a 0x256401384b984a6 0x10541f582b308c2))))) (q (q (q (q (w 0x75422882530a3e 0x426146810907ba 0x285c06b8a0d0e05 0x21f41e68023084a) (w 0x1d1441e882f0baa 0xeb422983250c9e 0xa3408488330966 0x8ec41c41d58566)) (q (w 0x11441f5882f15b6 0xf34011842503aa 0xa3441984b31016 0xa744a641098212) (w 0x17ac37382290352 0x1174155867d0296 0xfbc40688450e72 0x1a320eac2b30446))) (q (q (w 0x3044236814b1042 0x1a0a11dc2b3102a 0x304a14ec2b30266 0x8ec2368469068a) (w 0x25d440b423b8566 0x8ee14e823b0bae 0x14bc109869f0811 0x160c1998beb1342)) (q (w 0xf765eb869e853b 0xccc11d829d0dcd 0xf34111842503aa 0xeb41b7823907ee) (w 0xa3408483ef0b06 0xccc58741d58566 0x10940ea880b105e 0xa341f783cd0046)))) (q (q (q (w 0x94c49e41d58212 0xfcc0ea823b91f2 0x4ca0eac28d0212 0xf413441338566) (w 0x169c19987930436 0x26c448044098b06 0xacc236846b0bae 0x1e6c6068c08882b)) (q (w 0x10240998683082a 0xf3419985a7049a 0x8e41fb858307de 0x183c04080c68267) (w 0x2060b488790d5a 0x1ae425f8a310572 0x1a3434386ed0c16 0x2fe457781250436))) (q (q (w 0xccc2d3824d1072 0x20bc392874501aa 0x4cc41887711016 0x114c1b783050472) (w 0xfbc1d684250a4e 0xa3408483f70b06 0xfcc11d81d509d2 0x251a063c28d0212)) (q (w 0xedc11180c70cd6 0x139452d8554818f 0x4ce1038bc08213 0x756385810d0ded) (w 0x1a8211dc7670dcd 0xacc2c2428d811e 0x105605887168813 0xac20abc15701cd))))))) (q (q (q (q (q (q (w 0x1efa235c3a9075a 0x9a2272c863021a 0x1e0c58381910246 0x1f543ec85d30982) (w 0x8ea28dc52f0a4a 0x146c3ee423b8566 0x283c37c823b053a 0xb8420986790d72)) (q (w 0x109416c87d706e2 0x23ec22284490f9a 0x8ee15987d30966 0x14ac37380c70de9) (w 0x12cc11d8a0f0566 0x31c3e487d311f6 0x1f5c34f8a9e8477 0x354047871c8a37))) (q (q (w 0x14bc530828d0b0b 0xa3639e87cf0f52 0x23c3ec8bff0dd1 0x19cc53086830a4a) (w 0x2b3c1b884130f06 0xb84212828d0d3e 0x1ea43e487cd0fae 0x31c3e787dd0baa)) (q (w 0x1f62146c2b30476 0xf341f58adb0a92 0x1f4c3c1837105b2 0xb663ee85d50fae) (w 0x113c16c81231475 0x1f3c212828d08a2 0x31c3e487cd0476 0x302c5e88078851b)))) (q (q (q (w 0xfa443e86f5064a 0x1b9c530851b149a 0x1f343e98425053a 0x175c2c18beb0f92) (w 0xacc06383330fb2 0x8ec3e787a9051a 0x120c134428d818e 0x99c605824d1642)) (q (w 0xae214ec19108ae 0x13043ec829d0b0a 0xc74192851f0fb2 0x11ac29584530dce) (w 0x1f3c3ee87c9084a 0x149c3ea873d0c9e 0x8ec14682b3018e 0x12e410a8b82853b))) (q (q (w 0xa7414682531476 0xae40408a64853b 0x49410d86ed097e 0x8e45f180d50c16) (w 0xdbc38e83050d1a 0xeb41fb83e908d2 0x193c39e85e7079a 0x1f443af87d3084a)) (q (w 0x1f641a285d70b06 0x20615987cf0666 0x27f41b0821702a5 0x1b3404088f904a6) (w 0x13a414e858315ee 0x1f4c3e4823b051a 0xacc4794081818e 0xa36159889e8477))))) (q (q (q (q (w 0x1acc45382451705 0xbdc1a1429d8102 0x188a15cc24516b6 0x148412282b90b16) (w 0x2a3a16cc081011e 0xc8c52281a3033e 0x14cc4538453063a 0x24f447d869f08d6)) (q (w 0x20414e82d9048a 0xb665098622853b 0x14bc2908325811e 0x24f414489eb141e) (w 0x229c5c14343848a 0xa7432783430d3e 0x2bca14ec081048a 0x140427a8b670ad6))) (q (q (w 0x12cc50783248687 0x14ac122893d11f6 0xc96040829d0a3e 0x91454e82450c45) (w 0xc8c18b850302aa 0x229c19282a908a6 0x2cc040829d0686 0x4d401e41558102)) (q (w 0xaa612c8c18853b 0x27fc10b81530f45 0x24f419183e91282 0x204199824515e6) (w 0x20604b81550b06 0x188a0a9c2b31185 0x2ac51f415587e2 0x12b40aa8453081a)))) (q (q (q (w 0x160c14282870506 0x229c501856f0b7a 0x20413e827b0f8e 0xacc1dd4081818e) (w 0x5561598470818f 0x105a192c2b308d9 0xacc23743438566 0xeee159846886c3)) (q (w 0xf021dfc2b3077d 0xacc1de43c18566 0xfae1598418877b 0x285a19ac2b30669) (w 0xacc49d440d8566 0x105e15988908827 0x227220cc2b314a5 0xacc37244518566))) (q (q (w 0x11ae15988c088d3 0x2a4a236c2b30d29 0xacc19f446f8566 0xbb615982ec867f) (w 0x2282018c2b30061 0xacc50c44718566 0x12e615988aa8907 0x2eb2280c2b31615)) (q (w 0xacc457451b8566 0x161615986e68a93 0xaaa305c2b30ed5 0xacc31e42ab8566) (w 0x18f61598bbe8c1f 0x2942335c2b310fd 0xacc35446738566 0x1a361598c008d0f)))))) (q (q (q (q (q (w 0x1e7234ac2b31761 0xacc02446998566 0x190615986408093 0x20a350c2b312e5) (w 0xacc1f240838566 0x9e159802687cb 0x18ca354c2b312c5 0x17c2a342b38566)) (q (w 0x16e332834100b6 0xd062eb833310dd 0x1e92319c135162d 0x2c0c58b46e58922) (w 0x2c4a373c78712ba 0xb344db44dd89ba 0xb3642d88030cae 0xa540fcc27d03f1))) (q (q (w 0x245448785830a2e 0x1ce633683be8dd3 0x1ba20dfc1bf182d 0xb3455b847907fe) (w 0x10ec4b48a8c8dd3 0x23ea3b5c583088a 0xfbc24e85af09b6 0x1ba42c181f90ed6)) (q (w 0xfbc1e541f9859a 0x91410b8b00859b 0x24f405244db96da 0x9145b884db042e) (w 0x14b437240a596da 0x1b6a26dc0690a5e 0x25432946e98876 0x2e5c2d9476b8162)))) (q (q (q (w 0xc442a04771841a 0xd2c34186b506c2 0x18ce0b686328623 0x1dee04580b10ca5) (w 0xf4c23588d50775 0x22c32947838baa 0x1e760f085c48f0f 0x302c12987610c46)) (q (w 0x1c4442d84251476 0x2192410c73301b2 0x210632088318a5a 0x302c0fe876110e6) (w 0x2b94437885b1476 0x21bc2eb8adb1032 0x1dac4158b9d15ca 0x2cc3ed802308c2))) (q (q (w 0x32c4e68b1690f3 0x21e4065c24f0496 0x194c049801b1042 0x1e1c39980d90e22) (w 0x1e0c43948218162 0x21e603c8ad3067a 0x6740d08bef162d 0x10ac3ed802310f2)) (q (w 0x2e441d80b70082 0x1c4404787871056 0x1d4c06a80d70e66 0x85458b47879042) (w 0x28dc58b48218432 0x21243cca7b1522 0x132c1de802906e6 0x180c33681b3099a))))) (q (q (q (q (w 0x174c235815307ca 0x188c1eb886f0396 0x1f04065887315ca 0x24c00d87610046) (w 0x20ec32987db001e 0x1dac05a80b31056 0x17c42fc887903fa 0x36c058860d14f6)) (q (w 0x2fc399878710b6 0xb741a1408580d2 0x32e226847a817f 0x2c5a06dc7871092) (w 0x4b60968b0315ce 0x1dac16785310ba1 0x2143c38849025a 0x2192096c0db0a6a))) (q (q (w 0x21cc2e982b309b6 0x1e940c980db067a 0xdce0428711025a 0x1e1c42485970921) (w 0x1e9442d880301b6 0x1f6a06dc085025a 0x36c1b980230166 0xec4129805481b7)) (q (w 0x216c4f386e30ed2 0x21bc373895d1006 0x2143c3884901b6 0x1563c38849089a) (w 0x154042c44d08f1 0x1f6a02ac7871092 0x2fa06dc02314e6 0x19ec1df83bd0542)))) (q (q (q (w 0x20ec06d846b0cda 0x10ec01382b51056 0xf3421288fb0966 0x216c23e847b0cae) (w 0x21243c288591006 0x142c18940bf8f0e 0xe2402582e3085e 0x19842ec86110502)) (q (w 0x1b1c36482a100fa 0x73c2bf83bf077a 0x114433684cd0996 0x1064235898307ca) (w 0x20ac3e080db040e 0xfe41f38873004e 0xe6c2228479079a 0x216c05f833d16ca))) (q (q (w 0x1e1440088591006 0x34c38887871092 0x206439980550ea6 0x174c44088728097) (w 0x1e1c424880310b6 0x36c103884080fb 0x1ccc43980270f82 0x28945198aed079a)) (q (w 0x216c03e804b06b6 0x1c443c388491006 0x1ccc02a875301a6 0x1f62df85548097) (w 0x2c5a05fc269027a 0x284405f812d9582 0x6941b4818315ca 0x34c388804b10de)))))))) (q (q (q (q (q (q (q (w 0x212439980550ea6 0x249c372404b8f0e 0x200c42d88f11816 0x12c3c388490156) (w 0x68437240558ede 0x23dc1268b171636 0x994134880310b6 0x1e1c42480551042)) (q (w 0xc7c1bb404b8096 0x2fe1a2881880ab 0x21ca09ec14b08dd 0x107a171c5d50682) (w 0x1022189c33b0a52 0x17a41df434186fa 0xe261be83ea86e7 0x16cc1cdc1dd0b89))) (q (q (w 0x19a424543b18b1e 0xbf618b82fc883f 0x136e362867b163d 0x122a285ca271601) (w 0x6d43ec44db89b6 0x17c6294869e8b2f 0x173408681b50d81 0x183629280308bf3)) (q (w 0x11ea0b3c16b02cd 0x10ec57a416b8892 0x19a65b2847a8c23 0xc2360c4b10d3d) (w 0x283c36f46c58a56 0xbf602382fc8dcb 0x1f92333cb370ccd 0x236436f46e7895a)))) (q (q (q (w 0x1e1e34f8a8c8dbf 0x32420c51f0ff5 0xdf41e048798016 0x22460fe815290ff) (w 0x225e2c78a270b65 0x22762a189830d69 0x2b6244fc66d0781 0x19d40c448a1848e)) (q (w 0x133e26784688313 0x22c453c0b711a5 0x23ec0488ba09157 0x1b942e280b710fa) (w 0x9940f088230b86 0x2cc3f288b3047e 0x35451040919166 0x8543918091103e))) (q (q (w 0x246459823f04ca 0x1da405b805700e5 0x1d0c39180d5103e 0x9a412182190276) (w 0x24dc0d08b2f04ce 0x2464598bf50122 0x1d0a121c9fb08d9 0x271c036481f93c6)) (q (w 0x1c8c06987430166 0x24438080030116 0x1c8c069881e8e87 0x1d0c0488701011a) (w 0x1b43a188a68123 0x7742a640918122 0x1c0610b8b868a9b 0x1b2391c9b508d9))))) (q (q (q (q (w 0xd3c1b0474396ae 0x2df445888fa86c3 0x142c0b984c8903f 0x229e455806c82e7) (w 0x7845f584fd0ae1 0x188c0eb8225144e 0x22ae03682450a6a 0x150401f832f05d5)) (q (w 0x22be122826685d7 0xd0c35c838305d5 0x11ac33d846d0812 0x13a4469881d001e) (w 0x2fac05b80bb084a 0x8940f0850513ba 0x142c4578135176a 0x20b42e988ab1056))) (q (q (w 0x2d5429a88230eda 0x91455f88a70e86 0x2d4c285400f80da 0x99c175c16d02f2) (w 0x3c10d8217126e 0x3e3a1806d048a 0xe0e0fe84d11799 0xd0a268c34502a9)) (q (w 0x2d7c4c646b98856 0x1d0e1328267124e 0x28241c787730529 0x14d43a1476d9466) (w 0x1b4122800f00da 0x1d0e2bc8992801f 0x208e07d858f16b5 0x11aa416c00f1561)))) (q (q (q (w 0x81c22848a78cbe 0x144628889089157 0x994458c225144e 0x1b41228949105a) (w 0x2c02459c00f1052 0x91445984c90a22 0x1b441683331292 0x1b2264c00f1052)) (q (w 0x3c41481a3115e 0x2abc0364511926e 0x15ca007c00f1052 0x22ce4ee882d96c2) (w 0x3c28881c10b16 0x90a007c06d0992 0x29cc3d4406d85c2 0xc1c17442438046))) (q (q (w 0x174c4d187ba85d3 0x229c33243078f86 0x99409a8bb48993 0x1ce4235451184ce) (w 0x11ea460c29f0e73 0x11f453588c38626 0xf1c46148d38a5a 0x1b72461c47d11a6)) (q (w 0x1c8c27946dd87da 0x234e5318bcc8e47 0x6d423748d9821a 0x1bbc103871291e7) (w 0x9d427687f89213 0xb3c03b493784e2 0x2c5a03bc2950066 0x99c132813503c2)))))) (q (q (q (q (q (w 0x252601680729277 0x11145b28ae304cd 0x105e1a2841692c7 0x992017c02f00e9) (w 0x20220fac1f50462 0x206440a88130456 0x25b442149719016 0x25ce1ea86ee92db)) (q (w 0x10a43fc29f10fd 0x112445040438636 0x15618a80549143 0xdf441d8993106d) (w 0x1a8440545658aca 0x26361d5839692eb 0x29a24c9c05506d5 0x30c423499f87f2))) (q (q (w 0x2ce43cc40c39202 0x26860cc82689203 0x1654109862912fd 0x4bc14e854e92ff) (w 0x2e242ea87ce9347 0xccc35349b19336 0xadc15d853c8d4f 0x14f61ea83be856f)) (q (w 0x270a4dbc1e714e5 0x1e324e1c53103ce 0x79c12e89c314e6 0x8443c649c38046) (w 0x8464e1878b0046 0x9143e388f50f91 0x8c0498b350cea 0x9c10985950c52)))) (q (q (q (w 0x91433a46298b9a 0x173402486288f1b 0x8464e182110486 0x842314c9c30485) (w 0x2dc4b542118a62 0x18a410887c90126 0xf1c57842118046 0x9c1098b9e878f)) (q (w 0x46c55c86d68c53 0x18a40138213022a 0xb5429784e28237 0x2c743b881db0b62) (w 0x1f841098977032e 0x46c134802716f2 0x46e29880270426 0x84c2968a3904d1))) (q (q (w 0x8220edc01f004e 0x82625d826902ea 0x67433a81bf0d61 0x84c2ca82690342) (w 0x18a601381bf96f2 0x1bb23b8c58305ed 0x9a44be86b10272 0x84c0ed86290cea)) (q (w 0x5d460b41db804e 0x302c5c08c168c53 0x4bc4be46b18976 0x76431449c384d2) (w 0x165433a82690976 0x8e430541d98426 0x46c0ed87c90cea 0x2de2314c1a9004e))))) (q (q (q (q (w 0x9c10986291386 0xd0440546298236 0x206440484250872 0x12d453a83ef1412) (w 0x7942a6868900fe 0x7640ba87f30dae 0x19d413481bf0976 0x76c3f0880d0c52)) (q (w 0x25dc08d80310092 0x12610880270426 0x25dc5c082090ce9 0x2de400f807f8426) (w 0x2cb42e981d2803f 0x12ec5c08c0b0237 0x9440ce89c883b7 0x76c0ec801e8413))) (q (q (w 0x4544e1401f8092 0x1bb208ac20f003e 0x3dc08a854f12f2 0x1e1c2a74115841e) (w 0x12cc2de852d0a52 0x23c4481847b0ac2 0x22ec2a741d984ca 0x4bc0ec828f0a52)) (q (w 0x201c10780f704d2 0x4be2e980f912b2 0x14740ec893f0a9d 0x23dc04b87691386) (w 0x4bc3ff85310a52 0x83c08a8a4912b2 0x12407b80f501f2 0x11cc4614115803e)))) (q (q (q (w 0x2cb4097c8f111fa 0x25645c088570ffe 0x201c09781d283b3 0x2e040ec85d310be) (w 0x4540248a4912b2 0x45400f897c8093 0x2faa00fc0490426 0x2e7c36b812f8b1e)) (q (w 0x7c29585310426 0x1c4a00fc049022a 0x2daa024c7050baa 0xccc46b895f1702) (w 0x766291801e822b 0x235c4af8b810dad 0x292200fc1d9003e 0x7c3c680270a62))) (q (q (w 0x46c2a2818883b3 0x76c25b8245041e 0x9140ec8265004e 0x7d45bc4189803e) (w 0x7c3c6818883b3 0x2e0429186d68313 0x62400f88d7155e 0x62607d8b26803f)) (q (w 0xc920facb690a3a 0x22c077443987a6 0xebc2fa8b0c896b 0x98225bc4790ac2) (w 0x1a8a25dc1a10432 0x160c2b7454587ce 0x163e14788ba8adf 0x22f2314c4410c7d))))))) (q (q (q (q (q (q (w 0x175c1b0463f84ba 0x13462eb84d086c3 0x1682148c29107f9 0x24c42d643238646) (w 0xc462eb831087fb 0xac20dfc78d037d 0x12b416542b1895a 0xb1616282108597)) (q (w 0x22c22d0c2f1134d 0x5d417545ad81f6 0xace2e982b285d7 0xdd203bc0f900ed) (w 0x12b4543437584e6 0x5ce12381728d13 0x14b401083c71449 0xf1a123c35b0676))) (q (q (w 0xa14148435b8042 0xf1e2e986408523 0xd9a03fc07f037d 0x175c35441bf841a) (w 0xd9e1f786dc841b 0x5ca2fac4730be9 0x854002417381f6 0x4544ac46418432)) (q (w 0x137c2aa4115804e 0x1aa621d81148d47 0x1b7638985d30e1d 0x1b8c1ae83a70949) (w 0x12962b08911122a 0x17044e186bb03f5 0xc7c48b820f1722 0x76c1b68b930236)))) (q (q (q (w 0x11e45c08773094a 0x7c195856111fa 0x1aa408a8911004e 0x10bc216864683f7) (w 0x10b6126898a841f 0x91412980410179 0xda40d28ae500f2 0x1e60fd811503b6)) (q (w 0x20c0308b81180d 0x257c46b8079003e 0x2e44493811a8107 0x1b740308b810062) (w 0x7c2e680790106 0x24f4547401f804e 0x174c3a84027848a 0x174c3ee40798eaa))) (q (q (w 0x84c4d140838fb2 0x45a08ac0f7003e 0x7c10984d90dda 0x76e4bf801e822f) (w 0x2d4a08ac1170229 0x8242a7826311c2 0x3ec07a8251173e 0x76600f81d90426)) (q (w 0x7c07b852f037d 0x77e0ef801e83f7 0x6fc0ed8b9f0241 0x7c109803d022a) (w 0x48600f81df0f1a 0x25f20dfc78d003d 0x7c109811d00fe 0x1fe0df81150242))))) (q (q (q (q (w 0x2de40ec86b1034d 0x7c109859500fe 0x76a03fc1bf022a 0x45403f8b9f03f6) (w 0x1fe00f8213037e 0x2db4128811703b5 0x48403f89c900d6 0x2d8a035c01f0426)) (q (w 0x135433a407f832a 0x77c0cf81a303b6 0x259200fc06b003e 0x1ae26789970aca) (w 0x243a08ac20d10e1 0x105a08bcb9902fa 0x162c12a411d840e 0x5f614f80c68243))) (q (q (w 0xf020dfc0d908e1 0x205a0ecc1f10bd2 0x144c1f441db97f6 0xe9c02289ab06ee) (w 0xdda0efc2fb0846 0xbc428985c70a1a 0x2220efc44103be 0x2ad410f4035806a)) (q (w 0x7ee00f800e8113 0x8ba104c3450fb1 0x15da109c58714ea 0x295417d88c701d6) (w 0xbb210fc1cd0722 0x8be19a830904e2 0x2a545d489eb088d 0x28a401a88fa84ab)))) (q (q (q (w 0x113407b80f90432 0xc1a01ac449088a 0x7f400f8ab30546 0x80610085c88547) (w 0xbb6168855309c5 0x11f40ce852d06d9 0x11e4224852109ae 0xbc4176847c85e3)) (q (w 0x2b7c41542ed81ea 0x1ebc1be84da85e3 0x1242183c80b0f92 0x6540184309833a) (w 0xc26011832b0612 0x3f440188f51031 0xc240ba817916a6 0xc260ba817916a6))) (q (q (w 0xc243ed801f0311 0x5d40bc8b5302da 0x1b0c24582328613 0x2d241be8b1f0cee) (w 0xd8c3d644178656 0x105c183442f8fd2 0x16bc2bc842f11ea 0x3f40fe82230b0a)) (q (w 0xbb423c843b084a 0x16d40ca819d003e 0x62220bc30905da 0x5d40bc8b5302da) (w 0x23d40308306888f 0x16143e3857901fa 0x10940ce81950df2 0xbb422385af0876)))))) (q (q (q (q (q (w 0xc2420b801f08f2 0x223447d42ed83f6 0xbb41db86e715be 0x5d40bc80fd16a6) (w 0xbb623c843b088a 0x10ec07e84ad12f5 0x202183c47908fa 0x3f425683070f62)) (q (w 0xc1e23c843b0892 0xc2614f848114dd 0x11343a5873f11f5 0x1f4c3e388fa882f) (w 0x135653f8100888f 0x94413382ed0c45 0x1ea26cc01f01f6 0x23ea019c1a10066))) (q (q (w 0x160c4ff407b89ae 0x14360a5868689b7 0x122a2a7c5790a91 0x265c47289bf134a) (w 0x7c12986228917 0x159626d82a88aa7 0x20e4434822b10c5 0x20d22c3c82910de)) (q (w 0x20f441b881d0612 0x2dd4273847c8bd3 0x19d600f8a7289cf 0xe6a00cc0190951) (w 0x454425439b83c2 0x44425741159036 0x199c22d4111854a 0x85c5ac466786fa)))) (q (q (q (w 0x12740ee82a88cef 0x7765cc894109b6 0x1f52227c44f139d 0x1ef226dc7d70902) (w 0xf4c23846a9955a 0x1aee0a5863e8d63 0x29b208bc11703b9 0x2c8c34341dd847e)) (q (w 0xa745b8423f8c16 0x160c45981dd0ef2 0x6fe1a381be8f0f 0xef2035c06b08d1) (w 0x17545e9478d8cda 0x202605c86808fe7 0x207623d8b1908f1 0x1802414c1910d75))) (q (q (w 0x171435b869f17ce 0x160c22489530522 0x15ca1fcc9ef07f2 0x3235bc6af0b7a) (w 0x20e604a813f01b2 0x3aa42fcac104cd 0x210a446c0950172 0x298412148b1981e)) (q (w 0x22ee00f85ce9167 0x1ed439385fd1095 0x8541208a4a8bfb 0x1d92120c01f1042) (w 0x258c01748bd812a 0x147c2e28bf111f6 0x7840ac865310b6 0x18cc10b876900ae))))) (q (q (q (q (w 0x200c0598241117a 0x142c133816d016e 0x1172017c01f04ca 0x7c06d405788ee) (w 0x9060eb826481b7 0x71e00f8643038e 0x124223bc0db1799 0x22c3b246338342)) (q (w 0x2e7445e882a8c87 0x194e06d8461081a 0x20ea3b2cbb70a21 0x1d4a45ec42b0176) (w 0x12c32988bd0166 0x2a64133465385c6 0x71c5b38245005e 0x190c3298849016e))) (q (q (w 0x21cc47a8848805f 0x200c42d85d305c6 0x1414212889a838f 0x99c11c86f30556) (w 0x190c0d284908c87 0x216c170814b0dbe 0x148c40c81f91006 0x20ec3ed82e31092)) (q (w 0x7e428f886a83f3 0x17da0fcc02f0f4a 0x18cc59746438806 0x9341288b17038e) (w 0x21bc2e988730f4a 0x302c248465383f2 0x86c10b8b17038e 0x174c439865304ca)))) (q (q (q (w 0x7e63d281f910de 0x177c0b386911785 0x16423781b3143a 0x19ac35d810b020a) (w 0x1f0442c88010f0a 0x17ac310814b003e 0x36c23689b508ee 0x99c11c850c8bbf)) (q (w 0x1a462ef81910ca7 0x31403181671289 0x6cc296881900da 0x41443281cb08de) (w 0x19ac35d8b170216 0x194c0c881a1033a 0x7c3e086910e22 0x18843ed814b1076))) (q (q (w 0x11b44da84770bd6 0x8fc0f7446f81b6 0x9a411c81fd08ef 0x8e423b465384ce) (w 0x1ccc4398623040e 0x148c5f888f711ea 0x200c42d88591002 0x1f6c3d2801f0f82)) (q (w 0x7e45e6862f005e 0x2004329447781b6 0x1f6c00f87c110b2 0x11dc06d8bcd0c5e) (w 0x12443d2802f03f2 0x18bc32944778f4a 0x19c44394491979a 0x7f410182050e66))))))))) (q (q (q (q (q (q (q (q (w 0x8fc0a18a1d03de 0x18bc40186870c16 0x36c00f87c1179a 0x1712101c80110b2) (w 0x24ec04d86e50966 0x2c5c10182391502 0x13c24881a1033a 0x2164400806500c6)) (q (w 0x1f0406d880310b6 0x17ba027c7db003e 0x13341bf80290002 0xf941de80a70996) (w 0x21cc39981fd1056 0x2a44025876b079a 0x2c5c51a8b031516 0x18c0d281a110de))) (q (q (w 0x20043c2849100ca 0x1f04401885b10b2 0x19b43018069003e 0x13c06d846b14f6) (w 0x2062014c83b0fb6 0x11dc014804f8a52 0xbc3d2846f10d6 0x87451d402983f2)) (q (w 0x80e1e9875310e6 0xd3c209863d173a 0x43441842059092 0x93413281fd03de) (w 0x302c24881a1162e 0x148c43782050e22 0x11ac5e688d50c5e 0x1e9406d88591002)))) (q (q (q (w 0xbc3ed801f0f82 0x12c01481f91076 0x14a443542059032 0x6cc1c3437f9032) (w 0x216422a8673027a 0xe1e06d846b0cf6 0xe1c237c76b0ea5 0x7c3e083e107b6)) (q (w 0x20ec02587331056 0x1034215846e870f 0x12c06d837f070e 0x81441d882b011e) (w 0x7e401787db0f4a 0x18f2102c0291092 0x1d4c2158483065e 0xcbe415804b0ed6))) (q (q (w 0x2e7429e833108e1 0x36c235866d0e66 0x2a9a1bfc849065e 0xc3c4378c0b1042) (w 0x11c21c3c32b068a 0xdfc1c3863d0406 0x2124102832f0096 0x36c41d81f90052)) (q (w 0xa601787db0f4a 0x9a41268633162d 0x1e9447e882104ca 0x2b2458b41f9884a) (w 0xf8c439862511fa 0x10941e681f90e66 0x12c1958a9708e2 0x290a0fcc0db05c6))))) (q (q (q (q (w 0x2b94508812d034a 0xd14187886f034a 0x4b619581f9067a 0x68443985d30921) (w 0x21bc58b836d13de 0x12942fa824d0646 0x23f423c89df0b82 0x10ec25b85610ee6)) (q (w 0x200c42d88591002 0x1f6c00f87c101b6 0xa409688490656 0x13c014c7a5005e) (w 0x64c0e385de809f 0x21ba096c86b0fb6 0x2064027812d0a46 0x4b63d2802f0052))) (q (q (w 0x68449d8beb162d 0x2f142488239033a 0x20040e3846911ca 0x7c3e080db10b2) (w 0x148c437886b0296 0xbc3ed87a5009e 0x4b438880291032 0xbe212845c8053)) (q (w 0x13e14f83d3077d 0x21ba096c52b0051 0x81c0f741c78a4a 0x80e1eb83be83f3) (w 0x2b7a102c4110669 0x14c4202881913e2 0x21cc20780290a5e 0x1ccc5ce83e31056)))) (q (q (q (w 0x1d4c096886b0ef6 0x11b432e84610856 0x36c2388a97079a 0xc3e29a804b05c6) (w 0x20ec415809511bd 0x2c1453e432f861e 0x101440c832f076e 0xa4297853110ca)) (q (w 0x11c41e6846d0cba 0x12c06d8a97084a 0xc3c41d853505c6 0xf4c047882a861f) (w 0x11c443983e30e66 0xc3c02582e301b6 0x21bc29280288097 0x2fc437404b8096))) (q (q (w 0x12c01485250a62 0x2fe29780288097 0x2124401885b11f5 0x24ec2e442e38096) (w 0x65458b824d11f6 0x200c42d8551032e 0xc3e02588490052 0xf3443983c710dd)) (q (w 0x2c5c23c8b2f0a4a 0x200c42d892711f6 0x284405f886501b6 0x12c424826903fa) (w 0x230440c432f8052 0xc3e187832e86ff 0x12c42482e308f5 0x199417842e3861e)))))) (q (q (q (q (q (w 0xbc605f88651076 0x197c145886b111e 0xb3c19e80db08d6 0xb8c1aa8819058e) (w 0xdfa187c04b1092 0x2ea41e6882b0a62 0x219401480db08fa 0x12c4248289017e)) (q (w 0xb8c187885b1006 0x21cc2e981c6817f 0xa4401885b0cae 0x196a014c04b1092) (w 0x10ec41d82f113e6 0xb1c40c8773084a 0xa419e8355059e 0x21ac171828b017e))) (q (q (w 0xa6096804b1092 0x19140d8837b0acd 0x16dc35586ad0bb2 0x5a4095853b0a1e) (w 0x19ac15d803f002e 0x265c23688a9009a 0x1204391830b08d2 0x2fe29487208097)) (q (w 0x7ac38e801f0571 0x8e40d485310062 0x15e42f585c50ae2 0x8441e68549179a) (w 0xfb447d872f0d3e 0x1c8429187310ba6 0xfbc39a871f0e56 0x14144de40db8e5a)))) (q (q (q (w 0x6453788fb056e 0x11b42bd86b51152 0x174c26085491306 0xfb41e683b70e52) (w 0x1c7c10889eb060a 0xfbc39a83e70e56 0x120429187310052 0x1c8439680db0052)) (q (w 0x2fc390852d0e5e 0x28245a880988033 0xfb40b280810a56 0xcac395871f13d6) (w 0x1cac1bc40998032 0xf9c1f680990e3e 0x1bba04cc52707de 0x1c7c39580610cd2))) (q (q (w 0x14bc38c83e711f6 0xfb4395871f0032 0x2fe29780308033 0x17142b882b90d5d) (w 0x1cd41e6854f003e 0x6434f872d07de 0x1cac38f88fb0132 0x1c7200cc73107da)) (q (w 0x6404cc0230cea 0x23ec2fa847a8033 0x64395871f07da 0x36e1f6820a8033) (w 0x66395871f0032 0xea42b9412b88f2 0x229c34e412d8766 0x1c7c39586de82cb))))) (q (q (q (q (w 0x1ec4ab41698032 0x22644c3407b822e 0x136444b80268363 0x71e12287650c4a) (w 0x11e40d8c1b10101 0x7ae00c871f0e56 0x82e18e86e906d9 0x4ac1058a0f11f5)) (q (w 0x6438f872b03d6 0x169c34f412b82d2 0x1ec2c1856514e2 0x23c203dcaff003e) (w 0x4ac00c871f0e56 0x1e52095c01908fa 0xb7419a41698a0a 0x23041e083d108ce))) (q (q (w 0x11ac336865f053e 0x26d40b485c283d7 0x117415586790472 0xeea0b4c14b05c2) (w 0x25420a4205840a 0xae6293872e856f 0x1cc2163cad50051 0x17542eb87350666)) (q (w 0x1cc42eb889c859f 0x1cc19e8191034a 0x181425f802500ea 0x147c4c94025803e) (w 0x1cbc167816485c7 0xab400e833d05c6 0x1814393848f052e 0xae200ec721003e)))) (q (q (q (w 0x7c4316867b08ba 0x14b4390801d0206 0x6d4393842b0c0a 0x7600f871b0052) (w 0x1cc438c85d711b1 0x7c38d851f0a56 0x254416784688207 0x10ac081872f08ba)) (q (w 0x59600f871b036a 0x175c081813d0e5d 0x148c29887310e32 0x7439681650e42) (w 0x1c740da80450c0a 0x1c6c0148025016e 0x1c9c04a8041003e 0x1c6430c8734803b))) (q (q (w 0x25a435988cd0e62 0xdc456780e908fe 0x1c6c11d84090d2e 0x2dc00f872d0c0a) (w 0x1e0439740258e2e 0x9429685270e42 0xb3c00f8605003a 0x1c5c39387250856)) (q (w 0x7630b8715012a 0x2d72012c5cb16b5 0x65401381dd0b16 0x914457819b032e) (w 0x65c5af80268207 0x149401241658336 0x98c052850b02b2 0x40c122801f02ca))))))) (q (q (q (q (q (q (w 0x940a88188804b 0x1ed2012c01f0206 0x1c9a052c7bf0bae 0x14440c44103859e) (w 0x3ec122893d003e 0x99c175862282a3 0x3ec122801f04ca 0x59604588c682b3)) (q (w 0x47c25e82b30c99 0x1c13b87ff100e 0x47e539833d02ca 0x24bc40385d308a1) (w 0x11f446888ad079a 0x170c2bc856b023e 0xbac0bc823709ce 0x56422281fd0322))) (q (q (w 0x99c55780b70a22 0x228447e8a7304ca 0x94122893d003e 0x47e0a880f501f6) (w 0x1624229828502c9 0x5e405d82370b86 0x23f413380b70a22 0x3ec122893d0166)) (q (w 0x47e0ac811f02a2 0x1b3457b84fd0f0d 0x7c2c18b5316b6 0xccc08f8245127a) (w 0x24f43b2823682a3 0x14445804165848a 0x904122893d003e 0x5460a8824502ca)))) (q (q (q (w 0xb620b2c8ff0f31 0x941228179803e 0x16b4311418982a2 0x91400f818904ca) (w 0x2d6a0c4c151004a 0x7841128a2709f2 0x62457282650c46 0x54408f8245003e)) (q (w 0x211c26085fc82a3 0x25644258ac71086 0x7762ea81548313 0x91408f8a9d02a1) (w 0x2fb42eb898e823f 0x5462c289b10666 0x21a2112c5d70fe5 0x36c36f42378666))) (q (q (w 0x1b7c21d84a481b7 0xdcc0f742418a46 0x1484430810d053e 0x36c40a83cd001e) (w 0x173410385230dbe 0x214c3fd801f0f7a 0x24b2131c225108a 0x1cbc3ab86df11f6)) (q (w 0x60411b899b04c6 0x89442288530ff6 0x36c08f426390d2 0x89442288530ff6) (w 0x2d3a131c26310d2 0x99412686bd0342 0x23d440a82690ede 0x1fec29a8b2910a6))))) (q (q (q (q (w 0x802156c225108a 0x136413388e108e6 0x86c5bf82511816 0x214c32b8181055a) (w 0x98c3fd85351652 0x25f2156c225108a 0x100c40f8479006a 0x14d459482ad043a)) (q (w 0x214c112884504c6 0x542131c1810ff6 0xda43b341518302 0xab629187c908f6) (w 0x1f215cc01f1765 0x1d9c03ecae5034a 0xab447d847305aa 0x20c29186df0f92))) (q (q (w 0x98c0a587d30f8e 0x11145b28766855b 0x1d9a167c7d30f8e 0x195c3e482cf06be) (w 0x1f1c3e982ad11ea 0xc1a131c2630296 0x9c0ac82ad87e2 0x99c28581c1026a)) (q (w 0x91408f8b6704ca 0x7060a0801f04c6 0x9a131c061180d 0x9941338a27026a) (w 0x2c02167caaf048a 0x91441182670ee2 0x7040a882cf12b2 0x1f0a0a8c141003e)))) (q (q (q (w 0x70600f87bf0ba6 0x2f1a112c2251089 0x1de2167c63f1106 0x67c13281d7127a) (w 0x240c46142d98346 0x188c15688ce85c7 0xab608f801f04ca 0x24f43bf83ef038d)) (q (w 0x75c39b82ad023e 0x2b0c17b41c784ca 0x71c4ac8771003e 0xca0e3c26705b2) (w 0xab65b2847b0892 0xb66118801f0d5d 0x17543ee41c7838e 0x2a0c3cf42f18f9e))) (q (q (w 0x18d430f88db0c7e 0x4340da82270c6e 0x173446e8634860f 0xc3e2bb80288617) (w 0x1b7c18ec5230fc1 0x12cc08f82b8865f 0x112418e88ad065e 0xcbe4aa844d0876)) (q (w 0xcbe19785231021 0x90408f8a290571 0xd740fb80db0dbe 0xcbc48a831d08f6) (w 0x1fb42ea8806865f 0xda61228aa886bb 0x2daa1b9c58b0051 0x1a9a1bcc251049a)))))) (q (q (q (q (q (w 0x99a197c32f0a46 0x184024437b8346 0x4221aec35d03a2 0x27dc1ae855509be) (w 0x1a7c0d180f9038e 0x426199832f0a42 0xd7600f830712b5 0x25bc1ae81090051)) (q (w 0x91417882390a42 0x426199815106f6 0x71c2b885bb04cd 0x128c34f81090346) (w 0xd74290896e86bb 0x2e4190435d8666 0x18402482690276 0x18dc4da8795171a))) (q (q (w 0x94c17881b5044e 0xccc4ad8239048a 0x99c0d180f5003e 0x424282835d0052) (w 0x89419781510346 0x99c0d280488213 0xccc084837900c2 0x67c3f74049865e)) (q (w 0x1134040811f04ce 0x24f42e389910876 0x277c040882c8213 0x694131858b085a) (w 0x1240848519038e 0x426133832f0656 0x5745b381690f8d 0x60400587fb0fd2)))) (q (q (q (w 0x36c09dc32f038e 0x11ec15c84250b72 0x98c2a880cb1502 0x14640c081c71552) (w 0x12413381a5093e 0x16443084227865e 0x24444ef847513d6 0x154413182270876)) (q (w 0x146428b8267034a 0x124197832b093e 0xf0c2c942278212 0x4241998a3d0b86) (w 0xae2084c049044e 0x1b8c12089e707f6 0x89e080891508f2 0x10ec2de816917f1))) (q (q (w 0x1af45908227084a 0x9141298251049a 0x426024832f0212 0x4ec47d86310d45) (w 0x10ec22285bd0b7e 0x3e407a8049084a 0xae209dc1090346 0x68c07c8a7913ce)) (q (w 0x914084804902d3 0x1bca113c13b04a6 0x1fec3f487c705c2 0xcbc2e08505044e) (w 0x89e09d82450472 0x7c14389471579 0x89c2dd81690666 0x94c12281090092))))) (q (q (q (q (w 0x244412041698276 0x3e4024813b02d2 0x10ec48840498212 0x68c02482668277) (w 0x2b745b340498212 0x1f642eb87ce8213 0x89e3b8802882d3 0xdc423f855f061d)) (q (w 0x253436086ec84c7 0x1e4a178c029050f 0x2922197cb2d0bae 0xd441aec6dd00c2) (w 0x226a1a8c9591412 0xd4428e890b128e 0x1dcc47e847908f6 0x1244ac801f122a))) (q (q (w 0xdc4183830e86a3 0x14b458f869f06ca 0xb8431c8a490cf6 0x10ec5a182ab178a) (w 0x5440418351084a 0x256459481c1038e 0x42413342ab8092 0xb8c5244307848a)) (q (w 0x28f44eb8061128e 0xbdc0ce88e10dba 0x7c07d80f504ce 0xc1c1558239127a) (w 0x1240c081c712b2 0xd46093811a85c7 0x2d6c1a889ed04cd 0xc1c155823905c6)))) (q (q (q (w 0xaae02481c70302 0xb8e155821b04c9 0x9142de84b70179 0x275400381f7050e) (w 0x16c420183ef0136 0x71c00f81390c4a 0x9a4155821b01f2 0xa1e155821b05c6)) (q (w 0x267c4be8b650cad 0x236c0f681fd12ee 0xa40da822d0c6a 0x24340808259129a) (w 0xa1c09780271642 0x71c0a88181003e 0xbda143c2ab0092 0x94426c82670b56))) (q (q (w 0xaac024876f043a 0x6841974287850e 0x2cbc19742e3833a 0xcba171cc0b05c6) (w 0xc1e597826704a2 0xb3c352853709dd 0x18fc014861b12da 0x14b434f8843129a)) (q (w 0x21dc3828061101a 0x71c0a881810bae 0xb8c00f80a5044a 0x1241558287025e) (w 0xa1c097830686a3 0x1f621bcc0490556 0x238c2bc85f90212 0xb6c28282970676)))))))) (q (q (q (q (q (q (w 0x1a5c27984ef095e 0x186c30e84bf0d4a 0xde40c88187059e 0x218c4a680290902) (w 0x205c296869f09ca 0x215c3ff870f00c2 0x29409782e306a2 0x17341558287044a)) (q (w 0x71c0a88181003e 0x175c43140498092 0x175c40b41519086 0x10bc22341c7901a) (w 0xfbc1ff89ef001e 0xbb421284490876 0x23840d3820101fa 0x80600f81fd026a))) (q (q (w 0xa1e00783ef0dcd 0x25342c183dd0551 0x1ffc2eb87ec8557 0xa44a182aa859f) (w 0x3e407e811a85c7 0x162c5f542ed81fe 0x944126811a86a3 0xa7c1be81d886f3)) (q (w 0x4343f482870b9a 0x1fdc3f0813b036a 0x15dc29385290052 0x9f402487c701d2) (w 0x76600f87ad04f6 0x9ec14183ef0561 0x764166811e850f 0x99a0ecc27704f6)))) (q (q (q (w 0x138a0bdc19d02f6 0x2bfc10983ff0912 0x1592109c0f70e02 0x169c2e0865708e6) (w 0x160c109849b09ea 0x152109c01f15ee 0xfbc4f7811f129e 0x195c02482130302)) (q (w 0x1afc30942cd83b2 0xb3431286070012 0x220450980490426 0x258a166c18103b2) (w 0x144c4f784790b7e 0x195c0248181059a 0x80413342cd83b2 0xb34128876f02b2))) (q (q (w 0x12410980290302 0x25da0acc1d91102 0x8e40da89a903fa 0x213c0138b21021a) (w 0x3e407e87b9127a 0x84c014815901fe 0x764024801f0a4e 0x127c21d85c082b3)) (q (w 0x1d6423142018942 0x220447a84791726 0x804109843b0ac2 0x147c0ec804902b2) (w 0x174c39841598092 0x80628f804883b3 0x15d431683710f19 0x9940fe81d703de))))) (q (q (q (q (w 0x26e400f800f0b9a 0xa42c589910a4e 0x2ea41e6800f0cce 0x23ec5a18bab141e) (w 0x1094224843b088a 0x12407f80fb003e 0x2fc40ac81c1049a 0x84e50881810402)) (q (w 0x1dcc2e289eb1389 0x56410984791412 0x8045f8824d01fe 0x1ffa109ca110302) (w 0x80410988070ba6 0x21043ff421382b2 0xb3627488070ba6 0x704086852706c9))) (q (q (w 0x56410080490426 0x84c1bc86228427 0x12428f801f02b2 0xdee212848a8427) (w 0x1220ecc1d90e69 0x17436e437f8a4e 0x201442e81a1143a 0x4940fe820704d2)) (q (w 0xe1e0a181490382 0x28742ee86151795 0x124274880510ba 0x6d40d580e1021a) (w 0xece0a181490382 0x12bc2cd8013014d 0x287430a84870956 0x174c42a87fd0bba)))) (q (q (q (w 0x18b445486030766 0x17341c381ef0c56 0x434092804909d2 0x7040da81ab01c2) (w 0x22da009c1430292 0x292423f862b1152 0x28cc007857503de 0xca42c483a703fa)) (q (w 0xab43728269088a 0xb3400f85cd0342 0x434024821301f2 0x5640e0837f06ca) (w 0x7f4502863e855b 0x2f1431b830b0c3e 0xab436e80d30026 0x252c0d481b50052))) (q (q (w 0x7041bf8365021a 0x188c12280830472 0x3dc2a98079003e 0x147c0ec81590426) (w 0xd72009c04902b2 0x4c176881f11ee 0x29e203cc049059a 0x80403c41598346)) (q (w 0xb4c00d803680f3 0x11e423e80cf00e2 0x8742018ad30bee 0xcba009c01300f2) (w 0x23340144071842e 0xccc07d830680f3 0x86c03841a38026 0xccc0d1826900e3)))))) (q (q (q (q (q (w 0x20448741a38026 0x16d409c832e83b3 0x1c41f48139829a 0x12424f85150a26) (w 0x8060098333059e 0x5a209cc0710271 0x43411c8245123a 0x7c0098333014a)) (q (w 0x4c199807104ca 0x171c17e83768427 0xa4109825102da 0x5440d1820103b2) (w 0x4c02485290a4e 0xfa427041a38666 0x92424641d992ee 0x76414485130b42))) (q (q (w 0x934038832f12ee 0x4c19982cf04a2 0x84e0d180490a4e 0x106c17d8a5501e1) (w 0xfcc09c816d06ee 0x8042e38b531252 0x68c109893d04ce 0x1240098333059e)) (q (w 0x5942eb8af88273 0xccc0098181033a 0x944024852904ce 0x806366803c8347) (w 0x43413282391295 0x1c41008029036a 0x47c0b480490346 0x4c19980a50272)))) (q (q (q (w 0x149c0a840a5803e 0x4c1998049014a 0xccc0d1807104d2 0x147c4ac40a58026) (w 0x4e00980a50092 0x46c295812705ed 0x99c0cd8195032e 0x1262e680130062)) (q (w 0x173400989270061 0x2940388264814b 0x199a08dc0490666 0x277c2e28bf9084a) (w 0xf341f785ab001e 0x1b6c24e88fa824f 0x10ec5fc8363001e 0x49c23c847d084a))) (q (q (w 0x9c080890d1642 0x1dc40fe82170052 0x46c052826704ca 0x4c018825b003e) (w 0x12602483330b9a 0x2962e680130d89 0xfa40a640498092 0x40e53c81028237)) (q (w 0xfbc5fc841f001d 0x17043038579096e 0x17b42a8836d11f6 0x25dc01e86570052) (w 0xde4197852f0a62 0x65c0cc825f00fe 0x4c018801f0336 0x93412882390b9a))))) (q (q (w 0x2cea093c0a50092 0x26fc11480290352 0x2fe422e867d0bd6 0x8e421285bd0876) (w 0x1b5c05286bd0202 0x173400980310a62 0x4060248251049a 0x245435f80e5031d)) (q (w 0x173400980310202 0x1241268251024e 0x4040938b2e8203 0xc429283788203) (w 0x4e602485cd0026 0x1241228b4504d1 0xc40808139014a 0x40609385cd0026)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(7,14362787926),(9,1056815),(12,1013429227599626264),(14,8265109704713872482328),(15,183),(17,516155),(18,1532079),(19,102816418201768),(20,1982578),(23,1558366974286454863),(24,11677450286),(25,7822356348138549485713),(26,1013431425213735065),(28,6494010602255776055430),(30,9187573055373639614641),(33,111611974221965),(36,1540225),(37,11693295539877031347768708930210036045678702280738),(38,13208386729564038815782),(39,12618117938603604238415),(41,133605830860978),(42,1090000316467355818),(43,104580385368306145383096399),(45,454635022720153215127120197213664087130129),(53,40213893525859268897552254628077748274),(54,38689611206323248063561770),(55,74961665921321318558793817),(56,9187559535775644483713),(59,537330057645439991822052106380),(60,136903291977842),(61,75264598415574913563246778),(62,1085495068377874577),(63,107214464753839),(64,1094496220117393614),(65,1117024661466521658),(66,15101264029),(68,9187523509178924023961),(72,14362001441),(76,10201063448),(80,108202698242195238399959087),(82,1925249),(84,977395478617530508),(95,15502655534),(97,1080987069696835665),(98,13355924648408021327914),(99,1540279456911474758),(100,8855504611858042912912),(101,15101198493),(103,995414277253963912),(109,1085492869623111874),(111,2170465435547780508135207559380998),(114,1026919682631073959),(115,106664104640646),(116,12483739827),(117,15234842758),(118,499769),(119,106663970422918),(120,106664238858374),(121,106664775729286),(128,123703715651639),(129,1008903084896690200),(132,1053945129088721070),(135,2089335797133173826439968242941962),(136,13208332681419566800903),(137,8265105217604838694970),(138,614090803299794646622169186336),(139,136905506914520),(140,9150639029324163661929),(141,75264044954694360772313269),(142,299615645461932311582196629529),(143,1753275),(144,133605428207773),(145,14429921343),(147,97315436585015),(148,8486466127797655748697),(149,123709487775768),(150,133605495578802),(151,136905305702581),(152,101716571013289),(153,93696215596104448922214425),(157,15101288643),(158,576519580135342127),(159,14429536280),(162,9150666047630171045977),(168,1080990369439555686),(169,576494840922431538),(170,12987084341976047943712),(171,873801143792525446),(172,16174620825),(173,837765199746654346),(174,1053937981860438154),(175,1053944578930204810),(176,1053944579064422538),(178,1008919577906774112),(179,172630640910381),(181,15101198541),(185,9150675034486515089581),(187,7674764354758795935880),(188,9150666027836277719184),(189,779215104713564294),(190,12618036865563303231567),(191,6752210968394861387809),(193,132506252443793),(196,41210936217157393093392554652414230575),(197,9150593984536695742522),(198,11745435801),(216,601707776166443094362407157954),(221,18943527406226800704871739053606010920),(222,124523824041336581714018383),(223,38689205292378635322466321),(224,136355549028406),(225,9150566911255912357917),(226,102266796671155),(227,1080987069696712782),(228,1053955572166901807),(230,1094495670428688586),(232,8892357580805304238225),(233,1116991675178483832),(234,8486322008206566809616),(236,616566683599766914639731294377),(237,8855473096552094556231),(238,12987052816778656350240),(239,41377130293830325564871651168469074094),(241,1035945575462789254),(245,174241687702447372324172327209118883651590),(246,1396179110363332663),(249,34156102444244244965359645),(250,73148867591322213893497014),(251,15705317533),(252,11437526295343385591833),(253,1753174),(257,1540297598853234713),(258,58492806456285887931575897983376023622),(260,8855274878243026100282),(261,599235522865331177700133027984),(262,4169401058206027333664),(263,122407429003680743806222365),(264,639039),(271,73450914502215694894686402),(274,128657893892202),(275,9187559541273403990130),(276,172627352576050),(277,111829881547431942942285874),(278,172627285393450),(279,55497419007054343473973257905663180870),(281,819734302320672815),(283,136904902049898),(285,28186771518),(287,316942875637788182250130890791),(288,1085492869623144642),(289,12214329398),(291,123708951314577),(298,8412728725738234290321),(299,534854176828936418478844510361),(300,124806650757288),(301,136901815558313),(305,97863179329587),(309,500915750973232424705161973518060919259202),(320,14794739153262386675778),(323,9187514500331140137155),(326,5030631855189759344536764891512864),(328,134156191015117),(329,12550455324),(334,9187573055373639557289),(337,931005871429888219675993448502),(339,247614002861602096447494873094),(340,9187573048773214306472),(341,75264598442598158178861228),(344,8486475169637500305608),(345,4464621029225822404656),(347,118208037322776),(348,981902378994466968),(352,128657491853515),(354,36574175471422336863297592),(355,1017933926738837618),(357,8597218685024632193230),(359,131956429316225),(364,1548467),(366,2028466291749516073564784185065478),(367,1630361895557636173),(369,9187532489988154687602),(372,12175256457150223441930),(373,9187320823554715820205),(376,1121524962425192562),(377,8301953677456122576942),(379,1099010266178748593),(383,8634067138824709456076),(384,1053962173263995018),(385,9150593986187239162008),(388,886401642377635721902182555727),(391,124258908258418),(392,15200626076826045120544),(393,121509995208902),(398,16174833742),(400,6494028618853308776584),(401,1090001416650145997),(402,12987084341976316444704),(403,1094495120471548039),(404,133605092925618),(406,108202698242201285848326219),(407,8855446060664706367617),(409,2040049),(410,1504246261309063238),(415,1504253408134668358),(416,4722884447410435317822),(417,190221686366282),(424,133606770819253),(428,73450877644759642559602882),(429,15436816583),(431,9187505493132220842129),(432,12987016787981905428497),(433,34760011924705550136705079),(435,71032693928104962421350594),(436,1053945129088696492),(439,9003020034147788226716),(441,16443154546),(442,2332724718724998253256490438705158),(445,126034759864846843623465015),(449,833236303968919590),(450,916177787583101432530488442964),(452,1558308699096408138),(454,136349979033720),(455,8966171583096624423118),(457,119861130461395),(458,133055269994707),(459,133055538430163),(460,133055538446547),(461,14765465781),(462,1099010266179010769),(472,136903963377845),(474,75264044999738604926918859),(476,123155839500384),(477,12987084341976316444752),(478,188022394642514),(480,188022327492678),(483,4464621029226359275576),(498,4722911475605067776056),(500,9187505488733838868674),(501,190221619183690),(508,616567590220389693011172966594),(510,990912328639283339),(515,1117015867454570701),(516,576511335945879614),(518,4722803382616941117472),(521,12987016787981636993041),(523,123709890822172),(524,4722911452513108901913),(534,16309256373),(538,247616118703174372530829410332),(539,8670983144970466771151),(540,106390195037559124419862560),(547,1013431425616527418),(551,133604958503069),(552,4722911482202137542712),(554,1558298803491717149),(555,8855274904080005603375),(556,12987052816778052313120),(557,1540294300586934359),(558,1558304301117038671),(559,1540287703315832911),(564,27918336062),(565,28723642430),(566,28455206974),(568,4722803380417380991008),(577,4722780864068108902447),(578,194621209362531),(579,194621209395299),(582,16242229475),(584,435793583144327611304219435055),(598,14497276099),(601,8412728729038313152706),(602,106663970545802),(603,74055635702472137238077634),(604,38689869460746876463071270),(605,103365435662481),(609,112443752355270242096283730),(611,2454431560583041301546289728946210),(612,316944992623171196288982704190),(615,4722888963653842223154),(616,12987016787981637378080),(617,8633913996085943459883),(618,878300894927724689),(620,123709555056792),(621,8634112156672665083962),(622,136905372663977),(626,8855473083357954695207),(629,15101239507),(640,4722888963654916128830),(645,8929070911222122463402),(646,576519580202524719),(648,125356943507627),(653,12618392697762688458806),(654,1080994218401956012),(670,1540284404713701401),(671,819750799357370422),(674,1013429227600052344),(675,2028466291749516060052333485178886),(676,4464634545523806371902),(677,9150675055379518005421),(678,136904768463029),(680,130307833077937),(681,136351522726040),(685,6862873421734660751393),(688,15101288656),(695,136905506963666),(703,1675403390463148084),(704,1675405039931916340),(706,12483674158),(707,7505090788874315469965556129333298),(711,1094506666551681237),(713,1117027414004367540),(715,8855274888140710928435),(716,15200662114420969373776),(719,1693423836756484184),(720,1058470171944525996),(724,1058466323519676623),(743,12215238719),(744,614090803336724210853124178064),(748,14351864145614343323654),(749,113813011087441),(752,15089733908562725388294),(753,15089887040847405711394),(754,1026944424864284875),(755,9187577558973267247304),(756,59487983428382150590640564383324520527),(757,3547451),(760,15436898511),(762,73148424815411904225353922),(763,123709555024025),(767,2892057),(768,1121530463204958380),(769,3514649),(770,100065759191064),(771,15101264077),(772,136904298914000),(773,70372771192882),(774,16173744174),(775,4464548965584470523936),(778,3187043),(784,3547439),(785,1116996073896181912),(786,16711876777),(788,1117025764669874381),(791,3547447),(797,13872496542762679066649),(798,38689205305889983759122461),(799,11142297321521979711530),(800,1026922431410020487),(801,136904298537113),(803,14942313105852063088706),(804,9262121061),(805,12416393279),(806,126453099315302),(807,1008927827197239452),(808,12550766745),(810,3187019),(811,1121521666642018498),(812,131950657454192),(814,3481935),(815,3514703),(816,3187027),(819,517964540790112343),(820,8412728728488221622417),(821,4722645732437975711782),(822,3514711),(826,1531967),(827,16711639221),(829,3514715),(831,8929282601297611768013),(832,85771169087516),(834,9150548933144977547322),(835,70372771192874),(836,569521335145023207765188395208),(837,128652122570858),(838,7140022261010161706786314215194656),(839,15369060486),(842,576523978249035831),(843,3449191),(844,174244678749431240544524034147955868418080),(846,12322906976431257542726),(847,15705358563),(848,103371644061172647422779471),(850,3416427),(852,8634112154473641828406),(856,38690090776630969282052128),(857,1859759),(859,8966113030801896980662),(860,1558298803491651613),(861,91277847448039477437923375),(862,1053941280395296874),(863,1026919682631098536),(865,3449203),(871,927820697337643055),(873,130306826453197),(874,1013428677374484683),(875,927840490828922958),(876,8486430115490425069607),(877,1089990971021205705),(879,1085492869623120066),(880,7600743172038122463310),(881,8892357587952868163778),(882,1026944424595701905),(883,14497112150),(885,118209714241560),(890,927843787483856943),(907,83572145831960),(913,4722848421910810181674),(923,12483764403),(924,576509136654090302),(929,13651694059682874056754),(942,102816552108086),(944,1121521663957368967),(947,837748700830187567),(948,1117016417008984216),(950,601709589665870997896386068625),(951,1507501),(953,15101296841),(955,1008905283852566574),(956,1026919683100868776),(961,4464548965584940433470),(964,136348703965304),(966,235851150450770),(968,8265123215511814979677),(969,1008905284121591904),(970,109411771653779054783848495),(971,5756032745219017154593),(973,702645114417979425),(974,120958897037493),(976,120409006587962),(977,134156526633148),(979,1035926881885814886),(984,8412728725739107090626),(997,131955824869488),(1028,120406993322012),(1038,8412728728487886078105),(1039,1026944423118971025),(1044,91280430010248384808935471),(1052,968353093983674401),(1071,114361021866129),(1082,136355684114605),(1084,107212048482320),(1085,12322934001327489499206),(1086,1026942225639678146),(1087,12618090917005437362255),(1088,1121521666641903761),(1090,9150621011627119288416),(1091,9150621011629736509529),(1092,9150666047626010296409),(1093,3449209),(1094,15235506391),(1096,833236303968919602),(1097,9150620988537844391975),(1098,13872496542763753201752),(1100,1094495120404390089),(1101,1117025764334338265),(1102,4722875446807511941168),(1103,235851083300934),(1105,15839494261),(1106,131956093272176),(1108,3481959),(1109,38690090862199910749888537),(1111,1532080),(1112,8486511163792654278743),(1113,102266796621887),(1114,316946806196426614562297086022),(1115,108202661326189092844003375),(1116,8412670175645416308881),(1117,1425471),(1119,8855419025868775497821),(1120,4722830402015615115326),(1122,8264974609920868843616),(1123,106664641511558),(1124,134706416500947),(1125,16375980203),(1128,123709018415257),(1129,576494840855281702),(1130,3514721),(1133,3449143),(1137,75264635345095707097440450),(1138,3416379),(1139,119856029548634),(1140,123154564431968),(1141,102263843504186),(1142,102265118572602),(1143,68917073748282960456048834),(1144,1026944424595808450),(1145,576523978181894186),(1146,1121521666642010306),(1147,1026944423991722137),(1148,1026942224498704541),(1149,1026944424931295426),(1150,1802413),(1151,1008919575893114927),(1152,8264925057129149480993),(1153,8412728724089973891266),(1154,15839494205),(1155,15839469781),(1156,9150269686871960772624),(1158,819754099772031030),(1159,136905507045596),(1161,13097638680886774136866),(1163,8302021240798932779202),(1164,3449175),(1165,11437260581316103290899),(1167,136904701575337),(1168,100064820248630),(1169,136353871380600),(1170,12617900205),(1171,1433773),(1172,1026942225773822146),(1173,9150593984536427307062),(1177,8634112112688173015079),(1178,990912329109119178),(1179,199027308986435),(1180,14315123807345938333762),(1182,1876156),(1183,133606502310101),(1185,16309330098),(1187,133603750527158),(1188,792726452881686663),(1189,270248416926646310),(1190,136905506963634),(1191,102266259734699),(1192,3416411),(1196,136355549806721),(1198,16174653597),(1199,1974445),(1200,8486484121853924925523),(1203,13208413754460270542886),(1204,1974499),(1205,113258959781966),(1206,8634112177563386011744),(1208,7505090787060779112545627602010162),(1209,5608458770086332391440),(1210,846820508149536170097108516951),(1214,1080965077316993168),(1216,1116994424628682904),(1217,27717009470),(1218,8486484158686758821927),(1219,8412728729038447247554),(1220,12617900177),(1222,134706416533715),(1224,133606502006965),(1226,13208332681418425950255),(1227,3416435),(1228,12617424989),(1229,9150639005139001606187),(1230,1008885487811289135),(1232,12349464721),(1237,8929215044004330766538),(1238,13651108582383788974135),(1239,8412701701392228221122),(1241,927827288299634705),(1242,3481963),(1243,12549873719),(1244,15906685155),(1245,15839494325),(1247,1414193508939948087),(1248,927827294809350172),(1250,9150688561780017922200),(1251,12282052694),(1253,12617883793),(1256,56823682922945777238523952),(1257,103916332499115),(1258,117659959230603),(1260,1116992769656299574),(1261,136904298832025),(1262,16376365243),(1263,134155519877308),(1264,289712427268365160154757873716),(1266,68917073748282960992985282),(1268,9039931536143424225474),(1269,8412728726839155589314),(1271,9187505493132019597506),(1274,136903694680169),(1275,133605831123122),(1276,1914089222441812010),(1280,1035935120370294823),(1281,1094498968359362743),(1282,1507377),(1284,123709823754385),(1285,62871522074278510919254150),(1287,123709555286161),(1288,1482928),(1293,8265123232005697019962),(1294,2028404386284037923462673126735878),(1295,15839494331),(1297,27717009467),(1300,8412728726838417309849),(1301,100066095317046),(1303,8412728729037172129949),(1304,13577312604388730871887),(1305,123709823770769),(1306,8412728726287990104209),(1307,12349415569),(1309,1507485),(1312,11812544649),(1315,119861331804371),(1319,9003074082841747325122),(1323,62871669684270893469147274),(1324,1441849),(1326,16174776495),(1327,1035941170838364177),(1331,8929215044004330725581),(1335,13208413754460270772294),(1339,1058469622188753101),(1340,11812544665),(1341,11611119761),(1342,100949475365906288218857546),(1343,11342651537),(1346,123709488259280),(1349,12147990681),(1350,9003105606939157643476),(1354,123708816728209),(1355,4722803382616404246560),(1360,1099010266179010764),(1361,12617908281),(1362,927841588460568623),(1365,1666466560019808338),(1367,16174768301),(1369,101716369547318),(1370,9187505488733100589209),(1373,13208332681419566997542),(1378,123159731847264),(1379,8486511180284925698087),(1380,16711876789),(1381,123160000249952),(1382,1441949),(1383,1094498968359354550),(1384,118761684885575),(1385,16711549081),(1387,8966135553749580988598),(1389,4169401060405654708286),(1391,8929206035155875692742),(1394,16174776465),(1395,16711540905),(1396,8855419053355559501905),(1397,136905572950073),(1399,12987016787981905813536),(1401,16376496315),(1404,1080977169931173935),(1405,810742502202245148),(1406,129207381745837),(1408,8929070911221921120426),(1409,16711590045),(1412,1612416766616059942),(1416,1121522761589727334),(1418,118210520572042),(1423,190221686366290),(1424,837768498281513018),(1426,1013422628717961364),(1429,121510666354899),(1430,1080962878159519856),(1431,16711549097),(1432,128653397639274),(1433,123157852766304),(1434,123154295685178),(1437,1099011912761753775),(1438,9150287705671201398812),(1439,9150566928848098377817),(1440,6826115059173484216454),(1442,1053944579802652841),(1443,6863008549519725232191),(1444,981897978128842799),(1446,1099011915513651410),(1447,1053921484756082735),(1449,136905507045564),(1453,1099010266178748588),(1455,131953946173615),(1458,8412728724089973784721),(1459,12550815914),(1460,1080994218401956011),(1463,1896078671618916402),(1465,112443752355270242096021554),(1467,13355929156955920621615),(1469,9150422813659485626426),(1471,1121524962492252266),(1474,136353871790260),(1477,1117015867252736089),(1479,10268786742),(1481,1080981022584717456),(1485,8634085150470546735193),(1487,12349464749),(1489,8855364996965891448886),(1490,819754100107386934),(1491,68917073743778261719703746),(1492,8412728725739174199490),(1495,14631510227),(1497,8043744288724418265240),(1498,1026919682966642856),(1500,2039989),(1501,57128607985339099164016703),(1507,108203104088588605979025455),(1510,28992077886),(1511,7896044216647773003834),(1512,6862999540671202861114),(1513,128650914431082),(1514,73450656238788712510881960),(1517,1035907085978165295),(1518,1286201),(1519,7626800101776549144912080545464376),(1520,886401642303803698614343491631),(1521,15235260584),(1524,136352126795896),(1527,1482905),(1529,8855364976073895190575),(1530,12550774929),(1531,7895909108658951888924),(1532,981883686357368922),(1534,9150512885652569923662),(1535,9150422813660022513722),(1539,810742502202146832),(1540,54408008319310178454085665),(1541,1417361),(1542,16711491729),(1544,7600761203479598972961),(1545,8855139800492855271457),(1546,4868288383326301690489291560960033),(1550,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4080852512b1 0x160209cc5cd0026 0x191c0f686cb03fe 0x12a429881c70536) (w 0x7642d88305097e 0x18dc45482cf0b2a 0xe7c24c827311b6 0x158c2bc81030ace)) (q (w 0x12040da86350d86 0x26fc112852f02a2 0xb6407c82ab0052 0x4c0188239014a) (w 0xccc19780710b9a 0x93412881010272 0x71a038c1270092 0x53c279853105ca))) (q (q (w 0x7fc5b986c70bb2 0xe044a581ed01ba 0x40c038800f0222 0x236c361856704e6) (w 0x18dc31a88a9136a 0x165411c801f137e 0x54424081b5024e 0x173400980310a5e)) (q (w 0x3e41558029044a 0xccc16c8251065e 0x12412681390202 0x4c3064071814a) (w 0x2cbc0e040a58b9a 0x1c44868197014a 0x17340098031003e 0x1c6024824d04a2)))) (q (q (q (w 0x9341288ae71641 0x1c42e680130062 0x20a052c049048a 0x91403880a50a4a) (w 0x173400980310092 0x1ebc5d282328027 0x4c5e64049803e 0x20e009889c80e3)) (q (w 0x29600f89810545 0x2c843e4819d0ecd 0x6041328109026a 0x1840d086f88203) (w 0x91412887c91642 0x15b408f8ace8207 0x188c080808f0ad6 0x2bf2080c103003e))) (q (q (w 0x9c05d8b010102 0x4d408f801f176a 0x272c5e8410984ca 0x40c3e480610df2) (w 0xbac08082f68223 0x4d42858027155e 0x44408482650a22 0x40600f8103127a)) (q (w 0x40e009889104c9 0x234a084c01302a5 0x97447981b5030a 0x88c08041118026) (w 0x75403086d8824f 0x53607d81268273 0x19ac0828a1d0279 0x53437c81518296))))) (q (q (q (q (w 0x19438386fb0e1a 0x58c0c8806100c6 0x3ec024825d033a 0x5443e4414d8026) (w 0x205440787df04ba 0x4c37f805900ba 0x58c0c8814d024e 0x17607d8049033a)) (q (w 0x149c09c838304c9 0x12402e825d02ea 0x4c00f819d01f6 0x49e58485b480bb) (w 0xf8c45589990819 0xe44014414d8026 0x54e2b8802882a3 0xa20b1c5730051))) (q (q (w 0x122401441698aea 0x66e2ab8592830b 0xe5a0d1c5690051 0x4c0aa41c18aae) (w 0x71e009832482ab 0x168a0ffc5830051 0x4c2d242018026 0x86e2ab83948427)) (q (w 0x1502112c5570731 0x4c1dd42338026 0xa6e00985428493 0x1232151c5571191) (w 0x4c20642ab8aae 0xb365018028855b 0x1062167c90f0051 0x4c45a42d98026)))) (q (q (q (w 0xbb649f802885d7 0x2b7a17bc58f0051 0x4c17942fb8aae 0xbf6009898285e7) (w 0x8ea183c01308a1 0x4c234423b8026 0xc96009846a8617 0xa2197c01308d9)) (q (w 0x155c4d5435d93ee 0xdde2ab86da86cb 0x19fa1bcca8d0051 0x155c44d437f8aae) (w 0xe0e0098a228703 0x11c21c3cad70051 0x4c24143918026 0xe5e00984b8872b))) (q (q (w 0xa21ccc0130a01 0x2cec014439f929a 0xc9e19380288767 0xa21ddc013152d) (w 0x14c01443bf96a6 0xf0e567802880a7 0xa21edc0130c15 0xf401443dd9132)) (q (w 0xf86009863c807b 0x167a202c0130cd5 0x4c343440d8026 0x1056009868c8823) (w 0x1a5220cc01317bd 0x4c34c441f8026 0x11462ab8874885f 0xf92229cb4d0051)))))) (q (q (q (q (q (w 0xca401443e58026 0xc8e2ab83228653 0x17d2231c5570c51 0x155c2a544678aae) (w 0x206040802888d3 0xa21c7c38f0051 0x4c20441cd839a 0x11ae4a380288813)) (q (w 0xd0214ec29d0051 0x2f5401443418026 0x11be2ab8b0088db 0xa2238c56f0051) (w 0x4c47944738eda 0x5ce2ab817288ef 0x1c8a241c0131181 0x4c03644898026))) (q (q (w 0x122e2ab8a6680db 0x10e2246c0130991 0x155c0fa44398026 0x123e009873883eb) (w 0x15224cc55712e1 0x155c25b40558aae 0x127600984ce8937 0x2632252c9430051)) (q (w 0x155c2c344b78aae 0xa36009828c8973 0xa2154c2a90051 0x10b4014421f843e) (w 0x4860908028885b 0x22aa09ec0130279 0x155c0ef44bd8026 0x113e227802883bf)))) (q (q (q (w 0x1432248c0130921 0x4c11f44c98026 0x133635b8028847f 0x1ae2ab801300d5) (w 0xa208bc1170051 0x4c0df435986b2 0xfe61fc8028837f 0x12a267c0130d61)) (q (w 0x4b4014404b8026 0x6c60d88028825b 0xa2105c5570415 0x4c0f5407b80f6) (w 0x4e009820483d7 0xa2102c9910051 0x70c425402986a2 0xd464638b668387))) (q (q (w 0x1a3c00f851108dd 0x29745af446f848a 0x25405b846f048a 0x8d45a0826088df) (w 0x9ec03f830f0462 0x149401480eb003e 0x25429580b708de 0x1fc0ab835080ff)) (q (w 0xc2a03fc095016e 0x24820abc3eb12a2 0xd140414261812e 0xfae0da810886a3) (w 0x1094482446f91d6 0x1b603687ae89bf 0x1386197848113f1 0x1f52036c06d0f79))))) (q (q (q (q (w 0x132271c7d7072e 0x1e34192404d8982 0x1ea2277c37d09cf 0x13d63eb87d5178e) (w 0xee2273c3cd09cd 0x286c15643b9812a 0x8343e444f98f9e 0x1eba27ec7d90f9e)) (q (w 0x4f2280c7bf041a 0x254490450b836a 0x1cec0588b8e8a1b 0x69405582688a1f) (w 0x35c3df871b0dee 0x90c1568adb01aa 0x28a45d940ab879a 0x1ed421d84490966))) (q (q (w 0x1eb439d87af0156 0xd6a055c4250f72 0x15221adc3130a5a 0x1efc2048a6f0ab2) (w 0xb2449485230f66 0x10943d687b9052e 0x8ec34b87c3079a 0x21f418945178f76)) (q (w 0x101a189c7b90f5a 0x145c14a88fb055e 0x1eb405583130592 0x2ae12183ad0f72) (w 0x1c6c3da80d50559 0x109405583f707de 0x2ae39d8243079a 0x2ac157c0950eb9)))) (q (q (q (w 0x2ac233847a8157 0xc0a055c7ad0f72 0x131c19642c98512 0x53c0a3857d05d2) (w 0x1aa4270838509da 0x1b0c34b875b0f76 0x198c19789b50476 0x1edc49c86550502)) (q (w 0x1efa0a3c4e90f56 0x1484280414f841a 0xe441db81470a5a 0x14020a3c2b5079a) (w 0x51c3de851f0a52 0x147c2804147879a 0x1aa2174c3cd0b52 0x1ef455084ed0a42))) (q (q (w 0xe2c4d782db05d2 0xb240a38295075e 0x10c43d983810a0a 0x26d4212842b0866) (w 0x1ee43e1832f055a 0x1ea412183cd0f5a 0x1ed406a809d055e 0x130a0a3c73b0156)) (q (w 0x77c35482c986e2 0x14c4364852d0846 0xd343d7828105de 0xccc3d987bf041a) (w 0x1b0c212842b0862 0x1edc11d82ad0722 0xabc12183cd0f56 0x1cec05587b501aa))))))) (q (q (q (q (q (q (w 0x51c1f483050b2a 0x2ae37587b90f5a 0x26ec4868ba500ed 0x2a841d7851d0086) (w 0xebc1b28c0b0f5a 0x1bdc24585291542 0x14d410684130f5e 0x10ac3d984250486)) (q (w 0x1de05583cd0e76 0x13b426980bf0d51 0x14143de82db09e2 0x51e49a8364817f) (w 0x47c19789b5017e 0xccc1c080ab0486 0x109403b87bf0a3e 0x1de39d842b0f66))) (q (q (w 0x90c03b82fd0d05 0x2fe05c892080ef 0x77e06a871b0116 0x1cec21587b300ee) (w 0xf340ef82ac80ef 0x77e03b82430e76 0x1dc0ef83410f65 0x1de055800f0486)) (q (w 0x90c1e684ef0f65 0x24320efc0ab001e 0x8cc12681911292 0x2a843df84371726) (w 0x90448b833d13be 0xff449085610936 0x1ad433683bd06e2 0x141419182fd064a)))) (q (q (q (w 0x1ee423483810086 0x3c12183cd0f5a 0x1ed40ef843b028e 0xc2021c0ab00ee) (w 0xef41ba852f00c6 0x1eec33682a10532 0x1ebc2418325091e 0x10c4f783b5060a)) (q (w 0x1ed40ef843b028e 0x1ee43ad87b700ee 0x3c12183cd0f5a 0x13bc00740438156) (w 0x2d43d98a2b012a 0x1de1e680430486 0x87c1f3851f06d5 0x54418a82ff052a))) (q (q (w 0x1ed2055c1cd07ba 0x23e447d873b01aa 0x1eba0efc7ad0f72 0xf1c3dd8adb0a5a) (w 0x1efc58187c307c6 0x99c57281fd174a 0x1bdc39d8a3b04a6 0x109412180d901aa)) (q (w 0x149c36880a48533 0x93401482fd04ca 0xcc03e890d0f7e 0x2d9402184b305aa) (w 0x1bdc4408c0b141e 0x1ed4226873b01a6 0x77c144828b0532 0x90c3d687b90e36))))) (q (q (q (q (w 0x9941268ba480fb 0x77e6058ab304d2 0x249c133805d0f15 0xd45f7890d04a2) (w 0x1bdc06b87b511ee 0x1f43d687b903be 0x5a203ec07d0a1e 0x9a4175873708fe)) (q (w 0x1eec5d2829f0982 0x47c2828453085a 0xe9c17682f7001e 0xcf402189eb075e) (w 0x19a43d787bf0f86 0x220423d86e51412 0x3543da8a330306 0x1f43d687b90e76))) (q (q (w 0x2e920efc1df0e36 0x94c51d82670f3a 0x154a0efc1df00fa 0x2c942d581e1015a) (w 0x2b612984790b8a 0x78638d88fd1565 0x78406c80ad0f69 0x28ec0ef86f700fa)) (q (w 0x11e44f485c4815b 0x78214cc2530ee6 0x2b414c87b501b2 0x1f43d687b91476) (w 0x1e2a056c1df0dee 0x2434134818d0092 0x20745f788fd1566 0x34c06b871b0f6a)))) (q (q (q (w 0x77c37b80ad0e76 0x1263d687b900fa 0x33c169808b006d 0x190c201821d08fa) (w 0x1f609a890c806f 0x113a056c1a902c5 0x1dc5b281df84a6 0x32c3dc87ad146a)) (q (w 0x1dc0ef890283c3 0x1eb43dc80850196 0x32e5d3847880ef 0x28bc22583551751) (w 0x19b428d40cb8196 0x28ac04a8325001e 0xf34030878b0486 0x1dc3d781e10dee))) (q (q (w 0x27d414d4077810a 0x78621e808083bf 0x188c2e385131451 0x1134129847903ee) (w 0x1f3c50d83ba8487 0xa86454832e8533 0xf0a157c33d0491 0x219a169c1510176)) (q (w 0x12aa16ac7dd0d76 0x44c27c42e98542 0x70c3aa41138fba 0x1f52175c3bb099e) (w 0x2ba181c023004a 0x22015c6410056 0x202004c2150432 0xd0439240af8a52)))))) (q (q (q (q (q (w 0x1f32182c01f0c0a 0xc4e08484ef036a 0x173c4c4855b0f9d 0x1f3a18ac01f0046) (w 0x2f7418981ed07aa 0x12418a80710c5e 0xc1400f8253023e 0x109422684430122)) (q (w 0xc4e04f84ee860b 0x11ba18ac341105d 0x7f405880950166 0x7c0248a3b0246) (w 0x27540bb4305860a 0x1b945b282d713d6 0x7c182817791f6 0x199a16bc449088a))) (q (q (w 0x170a04fc363013e 0x2c840da83db0472 0x3e4250849f004e 0x302c00f804901fe) (w 0xbec16c85448647 0x2f2196c2770b9e 0xcb6005832d00fe 0x24408f809f088d)) (q (w 0xd5600f8049084a 0x644310863f0c99 0x1c417985270282 0x1fc1b48b6704ce) (w 0x6d422382450cea 0x111400f832d0352 0x1c605843b0892 0x1c7c1aa800b0506)))) (q (q (q (w 0xc1419182d70506 0x5da141c01f0092 0xc1414188330fd2 0x112421d8445003e) (w 0x1d14069872482ef 0x27c37c42838e06 0x7c0248091023e 0xddc5d4409f81a6)) (q (w 0x1bf447d809f05af 0x112421280d30e12 0x27e182843b0506 0x1d2c21d844905ad) (w 0x27c20b83050e7e 0x6d4189810885af 0x24408f873d0046 0x7c024809f05ae))) (q (q (w 0xc1421d81770506 0xb5e1a08090813f 0xa0c04f80990256 0x10ec182842502ee) (w 0x27e0fe81088133 0x1240bbc24d0205 0x74460a4283803e 0xa0c60480331172)) (q (w 0x2fdc39e8023036a 0x1d2c00f8049023e 0xa2c14480d50e7e 0x74404a868083a3) (w 0x302c212864f0172 0x74606a83050132 0x684179ca4100e5 0x8c0da82831812))))) (q (q (q (q (w 0x1a0405b80410e7a 0x302c00f8049012a 0x68452c431381aa 0x18bc60481ed0647) (w 0x8c0da866f0506 0x47c5fb873d08b6 0x24a43a283130122 0x3543a5873f03a2)) (q (w 0xc14605801f0092 0x68404f826883a3 0x27c0bb8792813f 0x47c3e78023036a) (w 0x744605801f0092 0x254565409f8132 0x124088890082ef 0x2d041344283803e))) (q (q (w 0xa0c196c1990627 0x2545628045166a 0x26400f81d1013e 0x18141a04045860a) (w 0x2e2c157409f803e 0x684597803311aa 0x9344df8c090c72 0x74600f80490472)) (q (w 0x74400f86050205 0x27c392843f0882 0x24408f871d036a 0x11438f8727003a) (w 0x7c02484251816 0x1d1a022c3050132 0x1c1404fc72701a6 0x26402281038f36)))) (q (q (q (w 0x22c5654045860a 0x47c3e78023062a 0x23c02284250122 0x35c57d4099808a) (w 0x107c37a41d1980e 0x1e5c005887d06b6 0x63409b80cf0b0a 0x9340e880f90116)) (q (w 0x9a411c8251048a 0x7c024804504ca 0x35c37c40cf8132 0x35c38641378e7a) (w 0x4dc0da813d0e9e 0x249c22881730b0a 0x86410e821503a2 0x7c0248099019e))) (q (q (w 0x11443d14099808a 0xb5a067c95f04a2 0xd42fb87e907e2 0xd621d8045084a) (w 0x33c01a81111641 0xdc2228bef0336 0x12412e80450132 0x23c0484035803e)) (q (w 0x6345fc8b470682 0x33c21280350b0a 0x7c2228bef0336 0x11404c843b006e) (w 0x2fbc0cd80cf0ca2 0x2642228045006e 0xde1268792806b 0x2660e680470a19)))))))) (q (q (q (q (q (q (q (w 0x262056c5790159 0x33e3d687b91252 0x1ea401180490519 0x1eb44f287b5084a) (w 0x26406783f507e6 0xb4c4b480bb0f72 0x26429685f08133 0xc9c05f409985a6)) (q (w 0x12fc1a840998132 0x6440d2854d1826 0x2fe10b8a1104ca 0x1243d7814f0f69) (w 0x53e2128414819f 0x13f20b9c6c30475 0x1c120cdc7cf179e 0x227c192428d92e6))) (q (q (w 0x3fc33a8b46855f 0x1292169c0fd01f2 0xf6a16bc0ff038a 0xb5a182c1b50472) (w 0x3fc07e8027003e 0x3b40f642d781f2 0x1f4c16b87b9083e 0x3e407f80fd004e)) (q (w 0x7c16980710c5e 0x9c45c833a804f 0xcac10882ae81f3 0x224c1e98ac681fb) (w 0x18bc1de892b03e2 0xc9403881a90cda 0x179c018869f06ba 0x844298852d0a52)))) (q (q (q (w 0x3fe145800f0656 0x120411d81b516dd 0xb4e345864d11d6 0xb5e19d86d50601) (w 0x9c13d84eb1205 0x11ec4c38a46862b 0x9ec04d88d108fa 0xc54542409b804e)) (q (w 0x11d420d82d6864f 0xc01084e70676 0x844193800f0136 0x14a418a83710656) (w 0xeac2f34003803e 0x3f61b880fc8137 0xe4c14785290601 0xe4a16bc9d50842))) (q (q (w 0xb5a177c28f05de 0x18ec5f442d7803e 0x8ec44585c7022e 0x54c18b83190af2) (w 0x248407780eb0602 0x8445628b15027e 0x7c001827b0656 0x11c21083c5012a)) (q (w 0x10841e283c905f6 0xa3c16042d785ae 0xb5e294842105ae 0x3c407780f308d9) (w 0x9ec17a82f9044a 0x9c16b808f0116 0x23c17782c085eb 0xb0621082f505ae))))) (q (q (q (q (w 0xb1c0a981ff00dd 0x3cc345850b0722 0x1e8456580f101de 0xc13d88c71242) (w 0x14c419582110062 0xcec19e80bb0172 0xb0429685290d3e 0x45c5c540f1803e)) (q (w 0xc9433683bd079a 0xb1e1b8832b0422 0x86c151828b0bcd 0xef41e68b8b058e) (w 0x22c00783250cda 0x148c29680f1012a 0xc1b8832b0422 0x3a078c41d003e))) (q (q (w 0x86e14b83c9055e 0xdc4195821101e2 0xa5c07e40f1803e 0x3f600f83c9001e) (w 0xbc44258a050565 0x7bc0f881fd0352 0x1ed44218ac7108e 0xa8e11d88db0062)) (q (w 0x6a40ea835d1171 0x64c52c810903de 0x236c294869f0322 0x9c19582110476) (w 0x1674264841883ab 0x287c16a85790472 0x141408c85c10b8e 0x14a40ea82330106)))) (q (q (q (w 0x1ad411d888b067a 0x844038862105fa 0x10941c880310656 0xcac108833d0776) (w 0x222404781448233 0x109408b89d90232 0x84415183bb0722 0xcf45d7827b0656)) (q (w 0x14b429185290676 0x3c416080fd0a62 0x3fa07ec003003e 0x2a8207fc3930756) (w 0xa3c25b85230a52 0x3c407e81c10752 0x20e40778a0a81e3 0xbbc0478095158a))) (q (q (w 0x11c18082890636 0x14a4078800304f6 0x78c1458392808f 0x11c19d83c90042) (w 0x86c19d40478a5a 0x7c1b8832b0422 0x1e5a023c0470842 0x23a4169835d1172)) (q (w 0x9ec1958211118e 0x1a7c024800306e2 0x2ec05a80b90a5a 0x7c07880470a52) (w 0x26c45c40fd804e 0x26e013827b06ae 0x26c3cd809f0519 0x3c1de83cd1716)))))) (q (q (q (q (q (w 0x3f4045809506e2 0x84405a83250cda 0x14b400f80030656 0x27e07880470a46) (w 0x210c59a88290921 0x18843f5883f108a 0xea455040fd80e2 0xd4c13d80f90756)) (q (w 0xcac10880fd0f36 0x124001808f012a 0x148c294852d003e 0xcac10885310062) (w 0x3c40238339066e 0xdc411280fe81f3 0x26c2a940fd8a46 0x2c4562883901e6))) (q (q (w 0x3f4047809501f2 0x148c023809f175e 0xc00f80f10a5a 0x704040400384f6) (w 0x26e0138254808f 0xa5204fc1390809 0x9c47b40f1804e 0x3f601388f081f3)) (q (w 0x240a07fc02711f5 0x9c4f54119804e 0x70601385e4828b 0x120eac0271451) (w 0x9c5274005804e 0x84601386e283c7 0x238a10dc02710f9 0x9c32b4225804e)))) (q (q (q (w 0xa2e0138ab484ab 0x2d92146c0270ef1 0x9c4774295804e 0xb0601387608547) (w 0x119a163c0270d7d 0x9c25942d3804e 0xb5e013898685ab 0x28ba177c0270f61)) (q (w 0x9c23642f1804e 0xbe601386e485eb 0x1a2217dc0270cd1 0x9c36f4301804e) (w 0xc5e0138ba8862b 0x144218cc02708e5 0x9c40f431b804e 0x39601380e4864f))) (q (q (w 0x23d219bc0270935 0x9c0444339804e 0xaa601382a88113 0xfe21a8c02706b1) (w 0x9c1af4353804e 0x1ee013807a86ab 0x220206dc02701b5 0x9c1204357804e)) (q (w 0x6c601381b08483 0x2aa08dc0270235 0x9c06540ab804e 0x90e01382428197) (w 0x22015c0270055 0x9c4f24009804e 0xa241788210804f 0x1322144c285051e))))) (q (q (q (q (w 0x1c14572828f8472 0x2114291880d00c2 0x1f3c29280230062 0x9a45a2877686b3) (w 0x14a1aec1811422 0x1ed435981ed01d2 0x236c3c987cf003e 0xd7411d8197032a)) (q (w 0x14e01287cf0046 0x9a41328197006d 0x14c0fe835d973e 0xf34212811680a7) (w 0x16140a58488822f 0x1f14011827504e2 0x9cc13a89ac86bf 0x9bc157417382e6))) (q (q (w 0xa84257436384e6 0x9d413782a1821a 0x97415043658fea 0x14843fa85250f1e) (w 0x2652150c27504de 0x1faa1b4c27504de 0x11ea1b5c33d0ac2 0xcf437d82f905aa)) (q (w 0x21ec19a80610fd6 0x9c4137832f0cba 0xa843fe825d04da 0xd96296836484db) (w 0x97408f826d0fbe 0x55c3f3426d8f1e 0xcd20abc27304e2 0x1a6c32f887b06d6)))) (q (q (q (w 0xe1c0c287f506d2 0x79c138826f02ae 0xa843fe878f04ba 0x5cc136835f0ff2) (w 0x9b43e2878f04ba 0x1e3c12e836282af 0xd920abc1570fc6 0x55c3ef878f04ba)) (q (w 0x24da0b9c53102af 0x12a419a85390a56 0xcbc34b865d136a 0x9d4138826f0476) (w 0x5cc3ef818582ae 0xa843fe87f50046 0x6143fa425d8f8a 0x5cc3ef82a10ffa))) (q (q (w 0x55c297825d136e 0x55c00f87aa82af 0x13bc2bc8aea82af 0x13220b9c49d0212) (w 0x616282839509be 0x149c08d81d90009 0x46e04a838c800b 0x27820ecc3e30559)) (q (w 0x9760ab8429084e 0x2ba2136ca090289 0x9be15683910856 0x9c600f85250b9d) (w 0x2d1a139c07f1175 0x2eec1344275832e 0xa865cf801f04ca 0x48e13981231176))))))) (q (q (q (q (q (q (w 0x7c459819504e9 0x2cbc4938b46832b 0x47c0ca801f1166 0x192c11042738246) (w 0x9d600f80f5173e 0x81c162852f0605 0x29e438e8685058b 0x9cc3ee8275168e)) (q (w 0x1f64459800f032a 0x48c08f87a904e2 0x1c720cac01f0046 0x3c3ee87a9058a) (w 0x1f6400f88b30d0a 0x9c40118123023e 0x22cc32582a08047 0x85c1504271803e))) (q (q (w 0x22cc0ca82710046 0x8e00f8123023e 0x1f3a091c08b0f41 0x13041094195979e) (w 0x38c55d877c84e3 0x22c4412427381ba 0xa8601182e884eb 0xb1601184cf1035)) (q (w 0x1c2174c0230649 0x8c17e40718046 0xc0e1ea815485fb 0x422192c0230721) (w 0x8c15641098046 0xcbe0118340855b 0xcd645f8c13038d 0xc5a099c0230265)))) (q (q (q (w 0x8c0c3416b82d6 0x7be01181ee830f 0x37a0f8c02303e1 0x8c16c40df82ae) (w 0xc1e011830685b3 0x8ea18bc02315b5 0x8c185423b8046 0xd060ab85e08617)) (q (w 0x10d2135c15704d5 0x55c140435f82ae 0xd8e0ab86468503 0x21b2c1571271) (w 0x8c018400182ae 0x43e0ab810e8063 0xe621b4c023072d 0x8c4e8436b8046))) (q (q (w 0xe2e01183ba8703 0x28721c6c0230c1d 0x8c202439182ae 0x55c011842e8727) (w 0xe5e01183c6872b 0x8321ccc02307c9 0x8c159420d8046 0xea601184088567)) (q (w 0x120a1d5c0230f05 0x8c24443ad8046 0xed6011848c875f 0x452107c157041d) (w 0x8c25e41158046 0xf1e011891a8777 0xf260ab80230921 0x1aa11fc157047d))))) (q (q (q (q (w 0x8c041406b8046 0x6fe01181be8107 0x12a0f5c02303d5 0x622025c1570046) (w 0x8c26741578046 0x536011814c8313 0x27a175c02305d5 0x8c05f409f8046)) (q (w 0x66e011819a817f 0xfaa157c023055d 0x8c27743d58046 0xf7601184f887b7) (w 0x13821f2c02309f9 0x8c27143e98046 0x1b6011806c87d7 0x33a089c0230225))) (q (q (w 0x8c14c40cf8046 0x7e601181f88533 0x7620b9c02302e5 0x8c13741d98046) (w 0x9be0fe81088047 0xcd21f9c9510615 0x2b408443359112 0xf341e280ad860e)) (q (w 0xfde00f8ba487eb 0x3a2120c13b0481 0xccc09740e9803e 0x11e0238b2a825f) (w 0x188a1fcc13b122d 0x9c1b343fd803e 0x6e60dc813c804f 0x11f21b3c33d0715)))) (q (q (q (w 0x1e32151c4790546 0xeec08482e90aba 0x19b41744403840e 0x1c2c06c872c880b) (w 0x89c28a82a8880f 0x94c5818333077e 0x1c82154ca3b026a 0x582204c81b040e)) (q (w 0x1ffa20ac52f0a4e 0x2ec3f4431d863a 0x10662128342882f 0x19ec170816f0b8e) (w 0x14bc174896b02ba 0x149c3458b690a5a 0x39c14288e70a42 0xc3a0aec4150176))) (q (q (w 0x39c13d80eb046a 0x10560c888ae846b 0xe4a20dc04b07d1 0x1934018810d082a) (w 0x105a20ac15d0282 0x7c3d6441785c2 0xeba20ac0e7082a 0x1a2c4b58481082e)) (q (w 0x8d420a852b0a62 0x57432680e70282 0x2bbc0bf87ac846b 0x110c2b188e9036a) (w 0x1fa42bc84250876 0x1b0c17088cb0b8e 0x120411d8683075e 0x57432681410706)))))) (q (q (q (q (q (w 0x1a2c298896b11d6 0xa142928b690cb2 0x14ac0af816f01ce 0x7c235415d846a) (w 0x8d4073815d02df 0x1bf4046803882bb 0x2482046c96b00c2 0x5b40b7808d08ee)) (q (w 0x56c29480f502e2 0x23ac0ae803102c2 0x2360738141046a 0x3d639881db0405) (w 0x1efa0adc43b0859 0x254404415d8b2e 0xecc1e4803082c3 0x1cf43a4873f01d2))) (q (q (w 0xff42bc81a1048a 0x20421683bb1812 0x2cf43aa8c0b02c2 0x7c02480d50f36) (w 0x58c05a804682c3 0x3a422783730736 0x28ec05982530aa6 0xe6c2a9404782c2)) (q (w 0x1140b6ca3b02c3 0x1cf20b8c04702df 0x15e402289dd03da 0x81c03883070c5e) (w 0x11c0b88b3d0eaa 0x11e00f804901aa 0x18bc0b8c10d03dd 0xc429680710e9a)))) (q (q (q (w 0x3543aa82070a62 0x5fe023801f0092 0xf8c10383d50159 0x25408d88eb0006) (w 0x12408dc0b10166 0x11e023817f003e 0xc20bfc1b503e1 0x3b408442359342)) (q (w 0x1e4076c1b5083e 0x1e6111800301d2 0x88e3cd80b11071 0x1e414988ed0e79) (w 0x35400f8049012a 0x19dc6044383808e 0xece606873d17ea 0x2c0c53d80b31641))) (q (q (w 0x11c60680d50766 0xdc4076830e8767 0xea600f80490752 0xe0613381910701) (w 0x11941998253165a 0x96405a88e70752 0x29ec058828d0dae 0x303404a83831606)) (q (w 0x2bea1d4c0470766 0x303404a80bf02f6 0x3541c18c11008e 0x5fa023c2230752) (w 0x5ee31780bf821a 0xadc230801d0f35 0x4ac393401d808e 0x4ae00e83b8808f))))) (q (q (q (q (w 0xdba111c0951665 0x1f3c141832906e6 0xe40cc80e9003a 0x1d1c069870501ee) (w 0x99207bc01d008e 0x3dc6058267118a 0x1041118177012a 0x4ac3a380d30e0a)) (q (w 0xda07bc01d008e 0xe201bc1a1033a 0x10407b803705e6 0x1d1c0698705012a) (w 0x2b1400e80470256 0xb541364037803a 0x5ec038403985f2 0x142c34585270c9a))) (q (q (w 0x1243d080eb070e 0xf341dd85448083 0x7840b484790af2 0x9ec13c824701da) (w 0x2a5447680eb01d2 0x12402080bd0136 0xdc00e8047003e 0x2345b34041812a)) (q (w 0x75c146409b812a 0x8c413382650342 0x1060208bf50136 0xdc020800b0071) (w 0x1be4069873c8083 0x64c31081868137 0x1d44038810d0296 0x14a4291874d0e9e)))) (q (q (q (w 0x3de37889b30a5a 0xfbc38989090159 0x3b423c83cd078a 0x4641ad847c8257) (w 0x34c0958081025a 0x2e404d80ed01ee 0x11c00f80490162 0x3a40058041003a)) (q (w 0x34c3a840f7806e 0xe5c385412b8e1e 0xfbc29687131212 0x2f2096c47d079a) (w 0x46608c83e70546 0x81c1cb412d825a 0x14b43aa874d02f7 0x46423e83cd07de))) (q (q (w 0x148c095812d01a6 0x74023801f0092 0x3de07b8041006e 0x46607b80411381) (w 0x11e423e80350361 0x78c2bc83ba806b 0x514389816b063e 0xd41e683ed07de)) (q (w 0x7c024811901a6 0x740238041006e 0x34c39f403581ee 0x11c01a80f78dfa) (w 0xf0a01ac041003a 0x9ec25683ef02de 0x46601b801f04fa 0x10440a181490721))))))))) (q (q (q (q (q (q (q (q (w 0x4ae03885eb0452 0x514144825302f1 0x464042818107de 0xd60208037006a) (w 0x25400680d30525 0x10400e8047016e 0x34c389400d806a 0x151437340358eaa)) (q (w 0x3da020c285076e 0x7c19640858232 0x34e0058007011a 0x1fc00e8047010a) (w 0x154a042c00d0062 0x2c41f7809501e6 0xbc421e837681e7 0x3cc23c847d03c2))) (q (q (w 0x1140d840cb8196 0xdc23c847d010a 0x21401b860705de 0x26c07683f481e7) (w 0xfbc01a820700fe 0x12400e80470196 0x3cc0068031003e 0xeea006c037010a)) (q (w 0x3200ec3cd1146 0x3601b80850072 0x7b201ac26d08f1 0x274c18d403794b2) (w 0x36047800c810b 0xc204dc579060d 0x1e408d40cb8a4a 0x1e604b8921027e)))) (q (q (q (w 0xf541c3808102d9 0x23ac4908789040e 0xaa41e440eb81d6 0x23c32480eb01da) (w 0x1e404b8921027e 0x3ce058809511d6 0xc40728199031d 0x3ac0798b03181a)) (q (w 0x25c047813f00f2 0x254058808d11d6 0x1e605983b914f6 0x1af204bc513059d) (w 0x396125824f14fe 0x12ec0288a8b0d79 0xac59840eb81ca 0x86c054402b8ede))) (q (q (w 0x1af404380d10056 0x39425d87fb0ede 0x29ec35e402b81d6 0x39425d802b042a) (w 0x154410286bc8057 0x1d409a819d04be 0x2c4345801b00e6 0x24405a883707b6)) (q (w 0xac230800d1736 0x3340b6401b9476 0x1440158a3b16fe 0x3242e4401b8036) (w 0xd3c1248425124e 0x93c4ae857910d2 0x21b435e83d30402 0x7f410e8219042a))))) (q (q (q (q (w 0x1cbc46a86d11476 0x1c3406c82e905fa 0x6e00680910036 0x302c0048a370d79) (w 0x354397800997de 0x6c3a780d70e1a 0x354397808b0d16 0xe2c00dc01b0e9e)) (q (w 0x1a2a015c8370856 0x1af2004c08b0012 0x1460ac8bef12be 0x6c192834f10d2) (w 0x77a004c0090e1a 0x1ce10e8ad30322 0x16cc31281e50d79 0x2b4c132817504ca))) (q (q (w 0x209c1e9886d043a 0x2600483cd011e 0x1a2a03ac20d1029 0x2e6c043c0b9012a) (w 0x21a2054c00908c2 0x6c292853100ea 0x1af2054c0a900eb 0x94c564825b124a)) (q (w 0x20541a2802b0e9e 0xf8c292886910da 0x1d41e680090e5e 0x49a03ac5310152) (w 0x7bc1e581fd052e 0x2a61e68b9b0006 0x4bc6058c0d0d79 0x1a5c05484130e1a)))) (q (q (q (w 0x434038862f0476 0x2443080750062 0x21a400d84610f7a 0x14b417e86830a46) (w 0x83411b40a9803e 0x2400d84611736 0x21c064c0a9102a 0xf3426e8868810f)) (q (w 0x205400d82ad15de 0x33605482fd0d06 0x1d3c2158aef17a5 0xbf434185951606) (w 0x2a440a8087106e 0x67c42f40d18036 0xd1c43486bd0e1a 0xac57780cd067a))) (q (q (w 0x20dc17e86830856 0x6c0548815010e 0x1e45a7402b81a2 0x2054064802b0e9e) (w 0x1d401884610152 0x1d3c00485530057 0xc341d2835e80eb 0x7740e3863b057e)) (q (w 0x17ec34186d1014e 0x103c17e83e3040e 0xac436801b10a2 0x7c3de80090e5e) (w 0xb0c1ea825c80f3 0x29c0e3863b0426 0xbf42fd86830da2 0x6c4288079106e)))))) (q (q (q (q (q (w 0xf8c00f87bd040e 0x24397802b10da 0x1d3a03ac0750396 0x1d603a87d70166) (w 0x1b2c2bf81cf0211 0x17fc053407986c6 0x1e415e82c302aa 0xf8c10380798732)) (q (w 0x24397802b10da 0x214400d801f0f7a 0xeec03a84330862 0x1cbc015886d07c6) (w 0xab400f87bd0012 0x1cbc015886d07c6 0x21b2043c01b0012 0x24397802b03b2))) (q (q (w 0x3044df40a98036 0x189c30188e50146 0x532060c1ed0c5a 0x2a406087d7048a) (w 0x81c1f18075010e 0x24397802b10da 0x2600d801f0f7a 0x5e00a801706d1)) (q (w 0x98a00dc0610061 0x43445b81f10352 0x24641ed89748057 0x89c13340758476) (w 0x57425c408784a2 0xc92054c30b132e 0x19b435040c1869a 0x62c1f240c985d2)))) (q (q (q (w 0x3461ba82ae819b 0x1f0a06cc3d30729 0x3963dd87b7072a 0x219c43683450769) (w 0x3ae40d883d10e2 0xd140be829f0025 0x206c41e887110ce 0x2bbc21c881a8027)) (q (w 0x121c1a0869281e7 0x426206885c81ef 0xc208cc52b0061 0x2b4434e411b8a5e) (w 0x10e40798870824f 0x125424b8a3081e7 0xcdc1ce8560825b 0x4d621d813b0482))) (q (q (w 0x9aa0a1c3510ac1 0x53635a83d907be 0x2bbc22c83d904d5 0x5560968345041a) (w 0x210c39683270e15 0xf34212821e82bb 0x218a0b7c4d115de 0x5d61e9804f09a2)) (q (w 0xbf4106814d0719 0x9fc186826a829b 0xa440d185a0830f 0x1634078418f94ee) (w 0x68e10487c8833f 0x2aaa0d4c2cb0b5d 0x6c615885e706e2 0xdc455086d30b81))))) (q (q (q (q (w 0x71e2b185670af2 0x72e23c8a0f05ad 0x206a0e7c0530061 0x100c38e41d78dc2) (w 0xd541ff82d683b3 0x1dcc1b641cb8396 0x2442241dd88f6 0x64455181ee8013)) (q (w 0x1e9a0efc6bb021a 0x63436b41e1831a 0xd2c0c3838a83c7 0x1efc49580e4830f) (w 0x38e07180f683cb 0x1b62060c3df0181 0x37a07bc89302ea 0x6dc0d6841b054a))) (q (q (w 0x13d40f883eb098a 0x1f543af87d1021a 0x1a5c46d87d70f52 0x1ad40c340df8476) (w 0x13ec0b4418785fa 0x10240eb827082d3 0x6b640b88131036 0x7c22681210485)) (q (w 0x1f3443f87c88243 0x75e20281b78faa 0x43438e81f90fb9 0x1c740bd87dc83e3) (w 0x17ca0bdc7d50fb2 0x2c82000c0670002 0x9940d0819d049a 0x14c4018406784d2)))) (q (q (q (w 0x43429687d4833b 0x18bc03381fd03de 0x244a100c19d00e2 0x13c4249848502ce) (w 0x4082803f075e 0x77c0c88393002a 0x6ac0d9823904ce 0x52c09e84c901c2)) (q (w 0xcac0ce82010a16 0x1c42f5862f0c42 0x24034830b0d4a 0x148c3ec40018a52) (w 0x2545e78413002b 0x235437c87a10116 0x2428587cf05d2 0xfe29485310062))) (q (q (w 0xe0748003061d 0x14a429680698d3e 0x265201fc001007e 0x23c5ff404b8096) (w 0x1f74026801481c3 0x37c15340158faa 0xd841888017084e 0x5419984570fb2)) (q (w 0x1f544ca84a70576 0xcac00f84db09ea 0x1a5c17488d505fa 0x1be43e687d10476) (w 0x1f3c29680310a16 0x14c401880090a16 0x601f80010a52 0x6000852900d1))))))) (q (q (q (q (q (q (w 0x200ac0e9073d 0x7f40f740018a5a 0x6441478266807f 0xc0a026c14b0726) (w 0x1c6c19d81fb067a 0x24840458021012a 0x8605c801f0f6a 0x1aa404c801503c9)) (q (w 0x235401082db075e 0x243da869f05d2 0x14a4298803109a6 0x4291852d003e) (w 0x17ac0d7822c8043 0x6e408741af80e2 0x13cc28482e7035e 0x1a943db86a907d2))) (q (q (w 0x392087c7bb0616 0x7c3df801513b2 0xc4269804d021e 0x14a4004869f0a62) (w 0x1efc3d987b50f52 0x84291852d003e 0xec459040218002 0x1f7421288fd0c4a)) (q (w 0x68c0a68aef079a 0x1f243ea87d907ca 0x39617488d50fa2 0x2bbc14f812d045d) (w 0x43e1e883cf068a 0x4b632c808b0e61 0x19320d7c0950c99 0x6bc13a81b38116)))) (q (q (q (w 0x1394086820d0172 0x5fc29580310db2 0x7c038862f01ca 0xd72072c02109d2) (w 0x5fc563803104de 0x1f3c0da80710c5e 0x23aa072c01f01ca 0x25405fc64d017e)) (q (w 0x3920d7c0710c5e 0x3ec4a740e58a3e 0x2ffc1f240fb810a 0x2bbc0588a1a8373) (w 0x6bc07687c90fb2 0xba446a852b0062 0x5fa058c02101ca 0x18bc00f87cd130a))) (q (q (w 0x5cc07b41af80e2 0x6dc1be81b502fe 0x7c2958031035e 0x18bc17488d50cda) (w 0x39405881fb00e2 0x2b1c08c40b18042 0x1c4317801f02fe 0x3de4ce803081cb)) (q (w 0x147c05880e50f9d 0x23c0dc40b18a4e 0x474047871681cb 0x254326865912d6) (w 0x47601080b91246 0x8408e80ed0199 0x6e607680e4823b 0x6d41e980c90931))))) (q (q (q (q (w 0x6e40fd80cd01d6 0x8411d86c3023a 0x3b43e440c98162 0x165416481a8823b) (w 0xdac09383848353 0x198436481a90af2 0x6c415a83650502 0x2bbc1e683a305be)) (q (w 0x1f6426d83e50346 0xba446a865f0fa2 0xc2c352823b0d86 0x32408e80ed076e) (w 0x32601080b10012 0x476493830516b5 0x120401885630af2 0x1f2440981b50a16))) (q (q (w 0x342093c23b0d86 0xf4419f82e5002e 0xf9414f8a7d15de 0x197c3e887d50fb2) (w 0x1a5c13982e911aa 0x7ec09380ed0476 0x2c401080090192 0x52c0258b76802f)) (q (w 0x210c4b68031158e 0x20fc3e7877500a6 0x8ec34b8009003e 0x2c400b830b0d4a) (w 0x12e07280cc802f 0x12c064c50b0235 0x840588009002e 0x1e8447682988097)))) (q (q (q (w 0x1cc0cd40cd812a 0xf940d183cd019a 0x1ce17e86b50fb2 0x12c03980c90011) (w 0x5e00b80b10042 0x1f3c029850b0061 0x5e0588009002e 0xcc41ac80e10649)) (q (w 0x1a5c2928031132a 0x136c3ea87c90476 0x12c02781fa8097 0x19b43e487d50fba) (w 0x32a025c35905d2 0xccc004804b0a16 0x5c05880210a42 0x5bc08781fa8097))) (q (q (w 0xf640c38364809f 0x121c30a80c1072a 0x14ac018810d0956 0x203c40b881b0982) (w 0x13a402580211026 0x5d2039c23b0d2e 0x2c617488d50cda 0x235405c816f0f95)) (q (w 0x5b419a40c185d2 0x23c44340cd811e 0x204066820d02aa 0x235427480210182) (w 0x7ec17e86b505d2 0x306039804b0162 0x34651d821902d9 0x13a41f0804f0385)))))) (q (q (q (q (q (w 0x1f7417e86b50cbe 0xba446a8aef068a 0x23f406881d2809f 0x13c3aa80e1885a) (w 0x219c4388aef084a 0x8403980c1022a 0x13e17488d50096 0x5dc0fd80a10231)) (q (w 0x2672039c80d1086 0xc43c981710646 0x204295842d11fa 0x1dda060c80d1086) (w 0x1c9c5f780e5831a 0xa7c05082030062 0x210c03980c103f6 0x211c4258885101a))) (q (q (w 0x19b43178697009e 0x8417480710476 0xdcc5c2404f8096 0x3a40e68163099a) (w 0x7c1c3815109fe 0x3065f781e280e7 0x3920a8cbef03c1 0x29fc3c940e58302)) (q (w 0x2fbc07281651816 0x2f8c14e8b2e81cb 0x55600a89b9077e 0x147c293804b009e) (w 0x58e4468386809f 0x203c40b80d91035 0x64404f40d99026 0x29e453f80311336)))) (q (q (q (w 0x74c5c5801f031a 0xa406c80b1022a 0x7ec079842511fa 0xeea058c2e911aa) (w 0x1c84204843100f2 0xd2c0688a7f0e82 0xb1436b83d30186 0xa440788171036)) (q (w 0x2354079842511fa 0x22c452407985d2 0x86412b40d9868a 0xf3403780e114f2) (w 0x23f406c83250312 0xba446a80f3084a 0x8e426487d881b3 0x3645c583fd041a))) (q (q (w 0x2c4297803100f2 0x7ec0798425071e 0x7c17488d502c6 0xb8a03cc0290012) (w 0x840748079010e 0x1e6025804f0052 0x8c0618a7f17f9 0x1b5c068874107c2)) (q (w 0x8e47e87c91016 0x154c59f81f31679 0x334011820d011e 0x235401480090102) (w 0xd1417540b185d2 0x8c17a80d1117e 0x7ec079842511fa 0xa417488d50162))))) (q (q (q (q (w 0x12c404386008047 0x5600a81ff02aa 0x5401080790045 0xc8203cc04b009e) (w 0xa3c1fe402d805a 0x1e4c066ca7f010f 0x203401880f71816 0x5403c87cf00a6)) (q (w 0x84004804b0052 0x4340264053809e 0x1e9c068c03100f3 0x5645f785251642) (w 0xdc41e140d992be 0x19b406c8b8b077a 0x7c1c381fb05d2 0x148434f83330012))) (q (q (w 0x1f2436c804c81c3 0x2ffc1ee40f3803e 0xc41fe82390992 0x204292842d02da) (w 0x3de29080d90666 0xc41fe828f0225 0x1094292842d02da 0x36407b8b8b055a)) (q (w 0x1484199800901c2 0x13c029835901c3 0xe2a027c04b0042 0x12029c20d022e) (w 0x5342d087c30582 0x149c3dd82ab1242 0x7c3df84e90f6e 0x161c5842511fa)))) (q (q (q (w 0x7ec08785270f75 0x197c46a86b5000a 0x33c17482fd0172 0x2e8c3df84e90f5e) (w 0x7c02780210f6a 0x1f41334005881e 0x1cec51d82530736 0x10943d988fd07c2)) (q (w 0x2e8c3d4838b000a 0x7c02780210f6a 0x14c0a687c2800b 0x1eec3df87b50f6e) (w 0x2e8c0028527003e 0x13c01087af0f6a 0x1628f84e9003e 0x14e3da89d9019d))) (q (q (w 0x2cbc60681970a7d 0x1ebc029812f121a 0x2e8c1c5842511fa 0xc92029c01f0f6a) (w 0x295a03ec7b513b2 0x2b940d280b904a6 0x7c19e83470dee 0x1ed4231807d12be)) (q (w 0x1f600f83330f5e 0x1c6c37b83e3037d 0x28ec1298ab315ca 0x1ecc17086b90e76) (w 0x1f0c174867b00fa 0x1ed4029833312be 0x13c00280090f5e 0x2c2029c01f0042)))))))) (q (q (q (q (q (q (w 0x1f0c0c481fb0132 0x7c3da8ba3002a 0x7ec495845e80fb 0xba433687bb0132) (w 0x1ebc03e83330a42 0x53c0b640b1803e 0x28ec1298ab315ca 0x1ecc17086b90e76)) (q (w 0xba433d88d50162 0x1ebc3da833312be 0x14c03e801f0012 0x160278021000a) (w 0x1ad41198191006d 0x1f1c03882fd0c5e 0x14a418787e1068a 0x9f428180e90a0a))) (q (q (w 0x2343f6827904f6 0x143ff80070016 0x14b4500804c8043 0x8a01bc5310062) (w 0xa1413d801505fe 0xdc3f08aef084a 0x1f1c17488d50fda 0x143ff80210012)) (q (w 0x147c0704017802e 0x1fb400b80010096 0xa7c1014001800a 0x1f1c19386f4802f) (w 0x14a401880ed0043 0x9c23c40238a56 0x582013c13b0876 0xc02025ca3b089a)))) (q (q (q (w 0xf3423e847906ee 0x7b43ec404f872e 0x8c0238207009e 0x1c4317852908c2) (w 0x3b43ee404f804e 0x13c0f687d480a7 0x1c43178053040e 0x13e0118461008e)) (q (w 0xcdc2e084f7028d 0x14e09d843b08f2 0x4340bf8b7b0779 0xba433681af06fa) (w 0x100a03ec0710c5e 0x1f4396886707ae 0x7ec295803100a6 0x4aa011c023009e))) (q (q (w 0x217440d871300be 0x96409283bb02f6 0x144c11c85790a06 0x5140bc81c10522) (w 0xf341f8801907ce 0x23f4216803101f6 0x14ac2358479006a 0x7c03980af0a52)) (q (w 0x5a421140198046 0x3c44e28907074e 0x23f40c781c503aa 0x10ec0ad84790ee6) (w 0x25f201ac01f0276 0x1c431785f7007e 0x11fc0ed8994807f 0x144c2bc8503112a))))) (q (q (q (q (w 0x75407f81c10522 0xfc1e6840107f6 0x14ac01880fb021a 0xbf4368832703f6) (w 0x46201fc23b0d2e 0xfc40d871300c2 0xfe19380190a52 0x6c027c92702a1)) (q (w 0xc9c01f870b1026 0x8c00f852908d6 0x259c07a401b8002 0xf1c03280e280a7) (w 0x22dc02987dd00c6 0xa7c2958031021a 0x18bc3688697035a 0x1c417e823b0cda))) (q (q (w 0x14e0fd84e905d2 0x15fc1a1820f0d95 0x7e400883a105ba 0x132c05380a3077a) (w 0x180c336867b0c5e 0xba403881ab0732 0x4a416c82070776 0x1cb443388351026)) (q (w 0x218c3a6877d109a 0x48400d80530faa 0x7ec294803508d6 0x4011801f0032) (w 0x4ec09a81428023 0x22c00580be8033 0x24cc0bf401b81f2 0x14e038862f0a16)))) (q (q (q (w 0x1f1c0bd83cd01f9 0x1c4317801b00a6 0x1fea00dc5310062 0xde201bc7c7006e) (w 0xff423d816b0b7a 0xa401b80f906a2 0x1a7c00c801b05ee 0x1af418481d28033)) (q (w 0x6e493818d0182 0x13a02fc0530de9 0x14c010401b8036 0x7ec054801b0062) (w 0x8ec34b8bef011e 0x6e09a8019003e 0x5ac09a837701fd 0x5ac169847880c7))) (q (q (w 0x1f622e886080e7 0x13d2031c06300e5 0x1f643ea87dd0982 0x8ec34b801f00a6) (w 0x34c01781dc80e7 0xa143f487e10ff6 0x11e4212832e805f 0x17a41be83bd079a)) (q (w 0x18c0fd80a9035a 0x6c0398031005e 0xba433d866d026a 0x8ec34b82fd0da2) (w 0x30200dc019003e 0x31c299804f053e 0xf341fc840b06e2 0x11e43b988fd03f6)))))) (q (q (q (q (q (w 0x19b434f843b070e 0x18e17b801f05d2 0x10440cb81410625 0x5ec18f801d17d2) (w 0x25411c83cd028a 0x11ac23c847b008e 0x204047853307fa 0x18c014801f08c2)) (q (w 0xed200ec0190036 0x2cb46038bf90692 0x63402780c10d7a 0x1340e44047924e) (w 0xc401081390103 0xc9a010c01f008e 0x860108c0b09aa 0x1cba046c68502f5))) (q (q (w 0x2c7a047c86d0406 0x1ca439286ef00b6 0x20f402d87128147 0x28c10183c110ba) (w 0x20d202dc29f011e 0xf341d6407d80fa 0x109403e805b141e 0x16e07882b50ee6)) (q (w 0x1c7c40380170fed 0x1da40d6827300b6 0x740fd80178042 0x6c17b802900c6) (w 0x19ec36886970032 0xbf411d865f0cda 0x46000801105d2 0x1ea00ec37b065d)))) (q (q (q (w 0xdfc04b402186a6 0x72c21d802703ba 0x82c03d40278276 0x18241f7803908f2) (w 0x14ac042405b850e 0x77428980551376 0xc419781ae80ab 0x9c02a84250a56)) (q (w 0x954294805b03f6 0x16c013802106ae 0x2fc08c40218a52 0x84003800b08d6) (w 0x2e00f80710c5e 0x1d2010c1b5038d 0x892013c479079a 0x112407f851d05a2))) (q (q (w 0x17c0188927004e 0x6dc0da806b0af2 0x4d4336835703f6 0x95419c805b002a) (w 0x7ea013c00b05d2 0x1043fd81b50456 0x9c3e387f70fd2 0x8ec3618015026a)) (q (w 0x400885950016 0x1f745f087c88023 0x27a02ac7d90faa 0xa945f980e30292) (w 0x13044b380a10542 0x4341e3823b0d2e 0x2be460e80710c5e 0x4cc260873080bf))))) (q (q (q (w 0x1934184878880d7 0x22c096896b0d16 0x27411d86970172 0x1ee0cc803080eb) (w 0x216086817f0de9 0xfbc304820b08f1 0x25e0938814811f 0x1cba04fc3ad0f91)) (q (w 0x144051c86d0266 0x1c4317809f00f2 0x842028c5250062 0x141403e82ed084a) (w 0x204c43080530f2a 0xc402887d5106a 0xc2c33d86a50a4a 0x148c1e681fb05d2))) (q (q (w 0x147c18a80db0482 0x1fea029c0110002 0x1fdc28f852501a2 0x14e00880530f8e) (w 0x4340f8804d0145 0x14a03ec0710c5e 0x1f72008c0110666 0x12c15c405383b2)) (q (w 0x7ec34280528097 0x28e0cb803080a7 0x69a053c1810a65 0x2d1401840af8302) (w 0x2fe5a080308163 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123157785010208),(1,124258706997362),(2,123158322954272),(4,15705309290),(5,75264487766638418080514103),(6,1761313),(7,14362787926),(8,126456319893536),(9,3925396716719636972610987755766758735925149783),(10,1121528264315584626),(11,1267264783391074625691487417557102437092733163290485732245803323023415),(12,614090803668837672219764539447),(13,614090803668837672218354671671),(14,15385102521464531673143),(15,183),(16,7505085835300253040592220368363575),(17,614090803705731160365773774903),(18,1532079),(19,75264487744117669084217399),(20,131957100290162),(21,886458763679773548575596142639),(22,53199082504199148437323911),(23,856727051368749684253498302639),(24,1425454),(25,7822356348138549485713),(26,74962071799251979365466226),(27,1053956125345923127),(28,123709488119953),(30,9187559539074112299122),(31,41210936229538608461584970350991302711),(32,123709488128120),(33,977381185167450166),(34,121506236358689),(35,39881586526913042807306641727628116055),(36,12214255649),(37,9150598490337226211480),(38,58827831894054),(39,126455582498918),(40,5030634339534311162171756198420535),(41,74961296860323657812492343),(42,59487983443237430619217153726664335407),(43,104580385368306145383096399),(45,75264487744117670493667514),(46,113261577347119),(47,22655951781146827786844056217542255833799566221359),(49,5030631863655118210830909520167026),(51,102266930602042),(52,1053968770534948978),(53,767595365514467839881828032559),(54,70729761325728686972256298),(55,74961665921321318558793817),(56,432),(57,614090803668837650773112709167),(58,5030631863655118183802161373012055),(59,123707273224246),(60,481941788937347119),(61,11879456814),(62,74962034730086605389226031),(63,14429937839),(64,8634004047188105486374),(65,62129386946608),(66,767585090899483300835080200239),(67,9150395792062929133615),(68,1121523864255873177),(70,614090803521191640591881420855),(71,75264487721594174194188403),(72,14362001441),(75,594281949503860105450231545911),(76,986406528108871734),(77,134698295296056),(79,7600896284529781301306),(80,108202698242195238399959087),(81,11879653422),(82,931005871429888219674651271222),(83,1080992568866095151),(84,4868357730336064831845895062315120),(85,66499000721097722068222066),(86,7748177509190992330807),(87,8855234387083904811055),(88,1053944579802603566),(95,6826115059173148377134),(97,1080987069696835665),(98,13355924648408021327914),(100,1040394743022313527),(101,1974318),(102,74960042405161603070124079),(108,8892366573707149008951),(109,132506252402882),(111,4746653355894327899029282692218927),(114,123159127990368),(115,106664104640646),(117,5030631863655118179298559530901591),(118,7718002743),(119,106663970422918),(121,8486430117691394736175),(124,123708951249049),(126,123709555335362),(128,927840491163566127),(129,1008892088639684641),(132,206724829847640),(136,63225878470703),(140,1925166),(141,1892398),(142,73753330487586288031981623),(143,1753275),(144,1117016415666413682),(145,120409006743610),(150,131950657273880),(151,16712024245),(152,101716571013289),(154,128657961738355),(155,6862891436133170233377),(157,15101288643),(158,58827831918639),(159,14429536280),(168,1035924133106622566),(169,134155586650226),(170,1121528264047149170),(171,5030631862445970836595770831593519),(174,8486376028315639283728),(175,1053944578930204810),(179,172630640910381),(182,136354207080600),(185,75259875432023019672231986),(190,12618036865563303231567),(191,1396179110363324454),(193,132506252443793),(194,4021872143261556498479),(197,9150593984536695742522),(198,11745435801),(202,8265105217606919069754),(206,1695790),(207,1121531011081502914),(209,8855364999164914704442),(214,7626800101776549234997265286414391),(215,69521278245990073559867439),(217,126454105981030),(221,18943527406226800704871739053606010920),(222,124523824041336581714018383),(226,102266796671155),(231,128657893621806),(232,54408008319310177917214753),(233,1116991675178483832),(235,69521278336101100448047162),(238,8855450586256848289936),(245,2089335806503787954654319904825350),(250,72544293987523164351414387),(251,15705317533),(281,1657386792527724592),(282,12349218862),(285,420),(287,3689619063158836944935),(288,16175079643),(291,123708951314577),(298,136904298856642),(300,124806650757288),(304,118206762106934),(325,1121515617918664857),(330,1013426478418247825),(333,1657386792259289136),(345,544997684231667760),(348,981902378994466968),(355,98967590625448),(358,1017928977057505394),(372,428),(378,8043744285425212391538),(379,1080992568530608242),(381,1013430876666085521),(382,413),(388,886401642377635721902182555727),(389,416),(394,132506252411074),(395,508960090381549647),(396,70730462473201303583596658),(398,13087146062),(403,123708078497937),(409,2040049),(412,136904298848450),(417,190221686366282),(427,136904298741905),(428,1085496168090648672),(435,114905475416096),(448,846738858862903375),(452,1558308699096408138),(453,53332488618016),(456,247605841542286926641138581510),(469,544988887400505424),(470,56630755123279),(474,3948067152569081397327),(477,544999332492271641),(478,188022394642514),(480,188022327492678),(481,1017928976990388338),(493,63228026224727),(505,347),(507,98967925956662),(510,136352059785368),(515,8486186900221437157409),(524,190230343409738),(554,1558298803491717149),(558,1558304301117038671),(565,107214867447922),(568,136904365981810),(578,194621209362531),(598,14497276099),(602,106663970545802),(612,58827899101231),(617,8633913996085943459883),(620,123709555056792),(645,517972784979566639),(670,1540284404713701401),(675,2028466291749516060052333485178886),(681,136351522726040),(688,15101288656),(716,15200662114420969373776),(744,614090803336724210853124178064),(749,113813011087441),(753,15089887040847405711394),(757,3547451),(791,3547447),(806,126453099315302),(812,131950657454192),(815,3514703),(822,3514711),(829,3514715),(843,3449191),(847,15705358563),(850,3416427),(860,1558298803491651613),(865,3449203),(871,927820697337643055),(875,927840490828922958),(890,927843787483856943),(929,13651694059682874056754),(948,1117016417008984216),(953,15101296841),(964,136348703965304),(968,8265123215511814979677),(970,109411771653779054783848495),(973,702645114417979425),(976,120409006587962),(979,1035926881885814886),(1084,107212048482320),(1087,12618090917005437362255),(1123,106664641511558),(1139,119856029548634),(1150,1802413),(1151,1008919575893114927),(1154,15839494205),(1158,819754099772031030),(1164,3449175),(1167,136904701575337),(1171,1433773),(1192,3416411),(1200,8486484121853924925523),(1203,13208413754460270542886),(1205,113258959781966),(1218,8486484158686758821927),(1220,12617900177),(1248,927827294809350172),(1251,12282052694),(1261,136904298832025),(1288,1482928),(1293,8265123232005697019962),(1309,1507485),(1327,1035941170838364177),(1340,11812544665),(1342,100949475365906288218857546),(1343,11342651537),(1362,927841588460568623),(1379,8486511180284925698087),(1380,16711876789),(1382,1441949),(1394,16174776465),(1395,16711540905),(1401,16376496315),(1404,1080977169931173935),(1416,1121522761589727334),(1424,837768498281513018),(1430,1080962878159519856),(1444,981897978128842799),(1447,1053921484756082735),(1459,12550815914),(1477,1117015867252736089),(1500,2039989),(1511,7896044216647773003834),(1517,1035907085978165295),(1520,886401642303803698614343491631),(1527,1482905),(1541,1417361),(1542,16711491729),(1550,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc2060c1310061 0x262401840c7924e 0x3460c68030819f 0xc203fc07f0061) (w 0x4740184025804a 0x3860a8803081a7 0xc2027c04f0061 0x11c018402f805e)) (q (w 0xc65738030808f 0xd0a048c00d0121 0x9440e840e38f22 0x3a65f7826714f2) (w 0x5b2027c04f080d 0x3d608180f18886 0x1b5c3c48be10cb1 0x2e45f7808b14fe))) (q (q (w 0xeb40d640f79816 0x1b4434b80f71716 0x24400682fd0476 0x5fc02f40f78002) (w 0x7c03886f50c5e 0x24407b805f821a 0x46429484e90002 0x3ee05c81b281ef)) (q (w 0x1cb406a80f10e99 0x210c07fc0fb01e3 0x6f207bc00101ee 0x2cb436b84c105fa) (w 0x39453f806f03a6 0x302c000800d17de 0x6b403580a081cb 0x246434b865f0026)))) (q (q (q (w 0xba434186d10c5e 0x55c17e80710476 0x39402f40139716 0x244006801f0026) (w 0x94c1c040138002 0xf4c18b842b0e9a 0x219c43188351026 0x46407b80131086)) (q (w 0x14a427480010122 0x2ee459040138a3e 0x1c4317815502fe 0x17e009810d0666) (w 0x1ae3a680d50e59 0x17c4218b1101f6 0x46058c0d0232 0xccc0aa40a18026))) (q (q (w 0x1c4317808481cb 0x87451d89c0810b 0x1c2c20380d701ef 0x46447f80e5010a) (w 0x4c00085290142 0x85c00e803c8143 0x1f5441a87a71422 0xc2c6058c0d00be)) (q (w 0x28408c80910666 0x3da00ec0010026 0x2144b0840708aa 0x7447f80e5035e) (w 0xc2c4a880a10232 0x4c00080910a52 0x14f4091871c8027 0x763e787c9053e))))) (q (q (q (q (w 0x8201ec37d02e5 0x3c404680450902 0x8ec361800d00ea 0x743ea40218122) (w 0x3040458220803b 0x7c03d8235017e 0x166426080e0808b 0x34409681d300de)) (q (w 0x11407a80c3013a 0x57c17e80210052 0x2400680c70196 0x2e4009819d039e) (w 0x1d0c3d340218002 0x5406380d3036a 0x1b0c01880cb025e 0x8ec48c801d0476))) (q (q (w 0x67400480910042 0x11200ec0130002 0x8d412680b1058e 0x25a010c0c7019e) (w 0x1a5c00f80a90612 0x5b43cd40318476 0x13c0188029008e 0x8406183ab084a)) (q (w 0x24048800d01d6 0x32c00e819d039e 0x75a010c0130002 0x32c010801501da) (w 0x40ce8091003a 0x148c039401d8026 0x2b1a001c69f0006 0x7c026807901fe)))) (q (q (q (w 0x4009801d0012 0x62c04f87d48043 0x24400680030042 0xe009801d0002) (w 0x8603080790df1 0x142c03980d900a5 0x2400e80690063 0x116000800d0026)) (q (w 0x29fc35c85530e99 0x261456387a705c2 0x154014804d00f2 0x254411d8697003e) (w 0x3cc00680310616 0x4048801d008a 0x302c00980030012 0x94c03e806a8007))) (q (q (w 0xc1ac8ae501b2 0x4c004801d0002 0xc0108bda8007 0x2400e804501e6) (w 0x37c3ec40038026 0x7c19980150a16 0x22c06a871c8043 0xa018c7a10e7a)) (q (w 0x4c004801d0042 0x149c001c0010122 0x7608d80028027 0xa2c26b819f0b65) (w 0x1f32010c21d0112 0x48c022c09107b6 0x34285818b00a6 0x400e80130012)))))) (q (q (q (q (q (w 0x1f3c05a8030808f 0x54c0f4809a8063 0x74c0378259027a 0xb4077404f801a) (w 0x2e4605804f0342 0x2e425a402d816a 0x15602e80af009f 0x3d402a80e911fd)) (q (w 0xc402680b5005a 0x400e8009038a 0xa400f846b0a5a 0x11c00980030a42) (w 0x286c0808acc805b 0x1f3c3ee81a30756 0x17417a40558122 0x94c2a9821904ce))) (q (q (w 0xbd202ec00d1476 0xef202fcc0b019a 0x132c283803b0a8e 0x8cc1e980bd092a) (w 0x2be45a48c1d0536 0x2443cd80e90322 0x17402f80c311fe 0x15402680dd0216)) (q (w 0xbf411d86b51232 0x14b42908029005a 0x740098009001a 0xb600180470002) (w 0x2400a850b0061 0x4c01680030a42 0x652018c001003a 0x28ec2858045043a)))) (q (q (q (w 0x1484004800d002a 0x74009802d0006 0xa01dc0310002 0x142c00a40458a5a) (w 0xc5c10e8bce808f 0x1f2409b8a1b00ce 0x148400687cf0fb2 0xc4000802d0006)) (q (w 0x148402380450076 0x740098009005a 0x12400240018006 0x600f80010f5a) (w 0xce4291852d0031 0x14a401b80010a52 0xfc52f815c8007 0x40018461013a))) (q (q (w 0xd409082b90232 0x4008800d0046 0x9a002c5270a3e 0x1429380010666) (w 0x7c011846a800b 0x149c28f80050002 0x4199800a800b 0x5a002c527000a)) (q (w 0x6c01482f700c6 0x197c17e86d10006 0x1a5c174867b0cda 0x3400080050476) (w 0x12a004c0110122 0xf34028886101b2 0xc0048241062a 0x2440068001000a))))) (q (q (q (q (w 0x32c01740098022 0x1fec3fb813b00f2 0x19ec00180090f8e 0x26000800505d2) (w 0x1dcc05581230ba1 0x4d421d85610632 0x46c004400b8002 0xc9c01c8052801b)) (q (w 0x400680610df2 0xbd2008c0030f92 0x302c14a87690066 0x1be419380138072) (w 0x46c01482f700c2 0xc3e4800b0022 0x2e00080050012 0xc7c0848905047d))) (q (q (w 0x11e40ee8081079a 0x10ec2b0811b0632 0xbf43688003026a 0x2c00080050012) (w 0x2c088800c8023 0x8f402c8390802f 0x1bfc40a823f027a 0x414085880f0e82)) (q (w 0x59c0d585e28033 0x125c2428693027a 0x52c5a48795018a 0x3740828019169e) (w 0x17ac00183270102 0x128c18586a500e2 0x7dc08d80110016 0x40028009002e)))) (q (q (q (w 0x642648b4e8037 0xff411c80130102 0xa417b81f70036 0x2c00880170236) (w 0x2400080050006 0x32004c0090a42 0x1f1c3fd83c30a16 0x14004827d04f6)) (q (w 0x276c0104009803e 0x1be4030811a8017 0xd5c01380030f92 0x20da006c0010012) (w 0x340da80c9007a 0x5409a808f001e 0x140018357004e 0xccc0048001003e))) (q (q (w 0x142c017400d8012 0x9f4001813b08e2 0x19ec3fd87c704f6 0x14006800905d2) (w 0x1e406540038002 0x1fec00185210fee 0xe002800d0f8e 0x9a4132824d07ed)) (q (w 0x1bdc1938039014a 0x1ebc17e80610da2 0x1efc3d681190a52 0x147c0008003003e) (w 0x1ecc22e87ae800b 0x11e4212813501fa 0x1ef403b87ad0086 0x2c41344009803e))))))) (q (q (q (q (q (w 0xa4063890d0146 0x7c174867b0012 0x3600280010006 0x1ef43d680f9010d) (w 0xa400680a7003e 0x14174867b0012 0x7c00180010f52 0x13240b381ba801b)) (q (w 0x41c036817d027a 0x1ecc1e684d3009a 0x90418a80cb001e 0x1eb43db87a901b6) (w 0xba433687bd0002 0x7c3d780710bd6 0x2400685230006 0x400282e90cf6))) (q (q (w 0x1600f80030f76 0x14a41ab8aa50231 0x7c00280010f5a 0xed43d9400d8006) (w 0x16c09a833d001e 0xce400a82550f5e 0x143dd80010f5a 0xc00f800d0f7a)) (q (w 0x149c002c0050666 0x261f98008801b 0x23f42e8804f1219 0x10ec04c877305f6) (w 0xbdc014801f0f5a 0xb840c2806c801f 0x3c3d987af0f7a 0x1408d852d09a6)))) (q (q (q (w 0x7c3d4800d0012 0x1429080010006 0x2b2426c890c8013 0x247c00f87ad0016) (w 0x5400f80770086 0x140048521001a 0x25aa000c0010006 0x2001c8e710fe)) (q (w 0x2dc00040058176 0x2e05980008013 0x2006c2450001 0x2bcc000400f859a) (w 0x4e5b380008023 0x200ac1f50001 0x1fc0004017823e 0x601280008033))) (q (q (w 0x24c4e380030c99 0x6e01583c08007 0x6a00ec3310565 0x39c009401b853e) (w 0x5c04a8009118e 0x4a00fc27d0027 0x9ec0094007800e 0x8e13b80128043)) (q (w 0x4a012c2790025 0x1d8c0094027850a 0xae3f880128053 0x2b42bc80150021) (w 0x4fc1e682070776 0x149c3f28041095a 0x84009802703ce 0x2c3c840118012))))) (q (q (q (q (w 0x19643f683450716 0x1c00480050fc2 0x2c07140158026 0x1fec17082e90cf6) (w 0x143f487e10a4e 0x9e00980070012 0x4400bc3b7002d 0x19ec1c44011804e)) (q (w 0x1eb43f2800f05d2 0x1fec170801104c2 0x143f487e10a4e 0x1c0098021003e) (w 0x1940f540118012 0x1f843f680150122 0x143f480110fee 0x56009802b0052))) (q (q (w 0x72006c00d04cd 0x1044b3800d0322 0x5432c87e10fca 0x1fdc086823b0d2e) (w 0x2400380130022 0xba433687e10036 0x8ec34b80710c5e 0x3600980110fee)) (q (w 0x343d68003001d 0x1400882e90cda 0x4c010801f0012 0x1fb402b83ac8007) (w 0x197c33d8a7d067a 0x1f9417482e1076a 0xc08c80190ff6 0x443fb80050fd2)))) (q (q (q (w 0x4c00387e10cb2 0x1e4422e40038012 0x19ec00287e90016 0xc28f87fb05d2) (w 0x4c00380090fc2 0x1b3c20c8182801b 0xb84174867b001a 0x1fec3f080050fd2)) (q (w 0x1c00480030a3e 0xe00180cb0026 0x1e441b3400d8656 0x1fb4002800b0676) (w 0x8c00180070012 0x20a002c013004a 0x130443c81930bb6 0x1418e8041048e))) (w 0x2443f2852d0fee 0x4c01280230006 0x400b800d000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2577744 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1398,Z2267,Z3436⟩,⟨Z471,(R u34 (R Z1729 u2 2) 34),Z2499,Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),Z1903,(R u119 Z2739 119),Z3907⟩,⟨Z1129,Z2080,(R Z2991 u62 62),Z4008⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4116,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1444,(R u77 Z2320 77),Z3543⟩,⟨(R Z587 u11 11),Z1764,(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨Z966,(R u98 Z1944 98),(R u127 (R u119 Z2837 119) 127),Z3928⟩,⟨(R u96 Z1225 96),(R u34 Z2126 34),(R Z3093 u59 59),Z4029⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4134,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u96 Z1528 96),(R u126 Z2363 126),Z3632⟩,⟨Z690,(R u34 Z1813 34),Z2652,Z3835⟩,⟨Z1023,Z2015,(R Z2883 u55 55),Z3949⟩,⟨Z1268,(R (R Z2196 u11 11) u59 59),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4047⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4153,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2435,Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2693,Z3880⟩,⟨Z1075,Z2053,(R (R Z2933 u59 59) u61 61),Z3986⟩,⟨(R u82 Z1329 82),Z2241,Z3327,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1414,Z2271,Z3452⟩,⟨(R (R Z510 u66 66) u73 73),(R u98 Z1735 98),Z2525,Z3762⟩,⟨Z926,(R u34 Z1910 34),Z2757,Z3911⟩,⟨(R u119 Z1159 119),Z2089,(R u126 Z2997 126),Z4014⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4120,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1470 u13 13) u61 61),Z2331,Z3575⟩,⟨(R u75 Z600 75),Z1770,(R (R Z2615 u55 55) u59 59),Z3808⟩,⟨(R u18 Z974 18),Z1955,(R u127 (R u119 Z2846 119) 127),Z3932⟩,⟨Z1235,(R u98 Z2148 98),Z3112,Z4034⟩⟩,⟨⟨⟨Z249,Z4138,Z249,Z249⟩,(R u126 Z1536 126),(R u126 Z2369 126),Z3639⟩,⟨(R Z695 u13 13),(R u98 Z1827 98),Z2656,Z3847⟩,⟨Z1037,Z2021,(R u119 Z2889 119),Z3953⟩,⟨(R Z1286 u73 73),(R u75 Z2211 75),(R (R u126 Z3229 126) u128 128),Z4053⟩⟩,⟨⟨⟨Z353,Z4158,Z353,Z353⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2456,Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1874,Z2700,Z3884⟩,⟨(R u18 Z1089 18),Z2057,Z2946,Z3993⟩,⟨Z1343,Z2252,Z3337,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4107,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1426 96),Z2281,Z3491⟩,⟨(R u75 Z548 75),(R u98 Z1740 98),Z2541,Z3773⟩,⟨Z937,(R u34 Z1922 34),(R u126 Z2781 126),Z3915⟩,⟨Z1182,Z2102,(R u126 Z3010 126),Z4021⟩⟩,⟨⟨⟨Z185,Z4125,Z185,Z185⟩,(R u77 Z1479 77),Z2342,Z3589⟩,⟨(R u79 (R u77 Z646 77) 79),Z1795,(R u119 Z2621 119),Z3817⟩,⟨(R u82 Z998 82),(R u7 Z1965 7),(R u127 (R u119 Z2852 119) 127),Z3936⟩,⟨Z1245,(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,(R u126 (R u96 Z1541 96) 126),(R u126 Z2375 126),Z3651⟩,⟨(R Z723 u80 80),(R u98 Z1837 98),Z2671,Z3858⟩,⟨Z1051,Z2039,Z2901,Z3957⟩,⟨(R u18 Z1299 18),Z2228,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4057⟩⟩,⟨⟨⟨Z398,Z4163,Z398,Z398⟩,(R u34 (R u1 Z1666 1) 34),Z2460,Z3726⟩,⟨(R u82 Z902 82),Z1886,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u82 Z1108 82),Z2064,(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨(R (R Z1367 u11 11) u59 59),Z2256,Z3353,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4111,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1437 96),(R (R Z2302 u13 13) u61 61),Z3498⟩,⟨(R u75 Z558 75),Z1751,(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z960,(R u98 Z1937 98),(R u126 Z2794 126),Z3922⟩,⟨(R u96 Z1216 96),(R Z2116 u73 73),Z3086,Z4025⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4129,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1500,Z2357,Z3595⟩,⟨(R u79 (R u77 Z659 77) 79),(R u34 Z1801 34),(R u119 Z2632 119),Z3829⟩,⟨(R u82 Z1009 82),(R u119 Z1990 119),Z2871,Z3943⟩,⟨Z1254,Z2172,(R u126 Z3220 126),Z4043⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4147,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u63 Z1566 63),(R u63 Z2390 63),Z3671⟩,⟨Z795,(R u98 Z1841 98),Z2682,Z3864⟩,⟨Z1064,Z2045,Z2920,Z3982⟩,⟨(R u82 Z1319 82),Z2235,Z3317,Z4061⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3738⟩,⟨(R u82 Z909 82),Z1894,(R u119 Z2730 119),Z3902⟩,⟨(R u82 Z1115 82),Z2070,Z2965,Z4003⟩,⟨(R u75 Z1381 75),Z2261,Z3415,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4098,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1402,Z2268,Z3437⟩,⟨Z472,(R u98 Z1730 98),Z2511,Z3758⟩,⟨Z917,Z1904,(R Z2751 u125 125),Z3908⟩,⟨(R u7 Z1132 7),Z2083,(R u126 Z2992 126),Z4010⟩⟩,⟨⟨⟨Z146,Z4117,Z146,Z146⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨(R Z588 u11 11),Z1765,Z2594,Z3801⟩,⟨Z967,(R u98 Z1948 98),(R u127 (R u119 Z2840 119) 127),Z3929⟩,⟨(R u96 Z1226 96),(R u34 Z2128 34),(R Z3094 u59 59),Z4030⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4135,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1529 96),(R u126 Z2365 126),Z3633⟩,⟨(R Z692 u13 13),(R u34 Z1815 34),Z2653,Z3837⟩,⟨Z1025,Z2016,(R Z2884 u55 55),Z3950⟩,⟨Z1274,Z2198,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4048⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4154,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2446,Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2696,Z3881⟩,⟨Z1076,Z2054,(R (R Z2934 u59 59) u61 61),Z3990⟩,⟨(R u82 Z1331 82),Z2242,Z3328,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1421 96),Z2273,Z3458⟩,⟨(R u79 (R u75 Z543 75) 79),(R u98 Z1736 98),Z2537,Z3763⟩,⟨Z934,(R u34 Z1911 34),Z2769,Z3912⟩,⟨(R u119 Z1162 119),Z2091,(R u126 Z2998 126),Z4017⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,(R (R Z1471 u13 13) u61 61),Z2333,Z3577⟩,⟨(R u75 Z601 75),Z1777,(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨(R u18 Z983 18),Z1958,(R u127 (R u119 Z2847 119) 127),Z3933⟩,⟨Z1236,(R u98 Z2151 98),Z3113,Z4036⟩⟩,⟨⟨⟨Z255,Z4139,Z255,Z255⟩,(R u96 Z1538 96),Z2370,Z3641⟩,⟨(R u77 Z705 77),(R u98 Z1828 98),Z2664,Z3848⟩,⟨Z1038,Z2025,(R u119 Z2891 119),Z3954⟩,⟨Z1288,(R (R Z2217 u111 111) u123 123),(R u63 Z3235 63),Z4054⟩⟩,⟨⟨⟨(R u7 Z354 7),Z4159,(R u7 Z354 7),(R u7 Z354 7)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2457,Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z2707,Z3885⟩,⟨(R u18 Z1094 18),Z2058,Z2947,Z3994⟩,⟨(R Z1363 u59 59),Z2253,Z3339,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1427 96),(R Z2297 u61 61),Z3493⟩,⟨(R u79 (R u75 Z555 75) 79),(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨Z941,Z1929,(R u126 Z2787 126),Z3916⟩,⟨Z1192,(R Z2112 u73 73),Z3015,Z4022⟩⟩,⟨⟨⟨Z186,Z4126,Z186,Z186⟩,(R u77 Z1481 77),Z2344,Z3591⟩,⟨(R u79 (R u77 Z647 77) 79),Z1796,Z2623,Z3823⟩,⟨(R u82 Z1000 82),(R u7 Z1971 7),(R u119 Z2855 119),Z3937⟩,⟨Z1247,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128),Z4040⟩⟩,⟨⟨⟨Z288,Z4144,Z288,Z288⟩,(R u126 (R u96 Z1542 96) 126),Z2377,Z3658⟩,⟨Z788,(R u98 Z1838 98),Z2673,Z3860⟩,⟨Z1052,Z2041,Z2904,Z3958⟩,⟨(R u18 Z1302 18),Z2229,(R u63 Z3269 63),Z4058⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u80 80),Z4165,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R u34 (R u1 Z1668 1) 34),Z2472,Z3733⟩,⟨(R u82 Z903 82),Z1887,(R (R Z2726 u55 55) u61 61),Z3899⟩,⟨(R u82 Z1109 82),Z2065,(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨Z1369,Z2257,Z3384,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4112,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u96 Z1438 96),Z2307,Z3538⟩,⟨(R u75 (R Z562 u73 73) 75),Z1752,(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨Z961,(R u98 Z1938 98),(R u126 Z2799 126),Z3923⟩,⟨(R u96 Z1217 96),Z2117,Z3088,Z4026⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,Z1506,(R u126 Z2358 126),Z3596⟩,⟨(R u79 (R u77 Z660 77) 79),(R u34 Z1802 34),(R u119 Z2633 119),Z3830⟩,⟨(R u82 Z1010 82),(R (R Z2006 u71 71) u111 111),Z2872,Z3944⟩,⟨Z1259,(R Z2191 u59 59),(R u126 Z3221 126),Z4044⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4148,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u63 Z1568 63),(R u63 Z2394 63),Z3682⟩,⟨(R (R Z801 u15 15) u32 32),Z1852,Z2690,Z3866⟩,⟨Z1070,Z2046,Z2921,Z3983⟩,⟨(R u82 Z1323 82),Z2236,Z3318,Z4062⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u98 (R u65 Z1694 65) 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3739⟩,⟨(R u82 Z910 82),Z1898,Z2732,Z3904⟩,⟨(R u82 Z1119 82),Z2074,Z2968,Z4004⟩,⟨(R (R Z1389 u95 95) u123 123),Z2262,Z3432,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1403,Z2269,Z3439⟩,⟨(R Z484 u2 2),(R u98 Z1731 98),Z2512,Z3760⟩,⟨Z922,Z1905,Z2753,Z3909⟩,⟨(R u7 Z1141 7),Z2086,Z2994,Z4011⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,Z1452,Z2329,Z3572⟩,⟨(R Z589 u11 11),Z1766,Z2597,Z3803⟩,⟨Z970,(R u98 Z1949 98),(R u127 (R u119 Z2841 119) 127),Z3930⟩,⟨(R u96 Z1228 96),(R u34 Z2134 34),(R Z3096 u59 59),Z4031⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4136,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u126 (R u96 Z1530 96) 126),(R u126 Z2367 126),Z3635⟩,⟨(R Z693 u13 13),Z1824,Z2654,Z3840⟩,⟨Z1027,Z2019,(R u119 Z2886 119),Z3951⟩,⟨(R Z1282 u73 73),(R u75 Z2200 75),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4051⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4155,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2448,Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,Z2697,Z3882⟩,⟨(R u18 Z1077 18),Z2055,(R (R Z2935 u59 59) u61 61),Z3991⟩,⟨(R u82 Z1332 82),Z2247,Z3333,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4105,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1424,Z2275,Z3471⟩,⟨(R u79 (R u75 Z544 75) 79),(R u98 Z1737 98),Z2538,Z3764⟩,⟨Z935,(R u34 Z1916 34),(R Z2778 u62 62),Z3913⟩,⟨(R u119 Z1168 119),Z2093,(R u126 Z3003 126),Z4018⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,(R (R Z1473 u13 13) u61 61),Z2336,Z3578⟩,⟨Z607,Z1780,(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨(R u18 Z985 18),Z1959,(R u127 (R u119 Z2849 119) 127),Z3934⟩,⟨Z1239,(R u98 Z2154 98),Z3117,Z4037⟩⟩,⟨⟨⟨Z261,Z4141,Z261,Z261⟩,(R u126 (R u96 Z1539 96) 126),(R u126 Z2371 126),Z3642⟩,⟨(R u77 Z706 77),(R u98 Z1829 98),Z2665,Z3849⟩,⟨Z1039,Z2028,(R u119 Z2892 119),Z3955⟩,⟨(R u18 Z1293 18),Z2223,(R u63 Z3236 63),Z4055⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4160,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1659,Z2458,Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u82 Z1103 82),Z2060,Z2948,Z3995⟩,⟨(R (R Z1364 u11 11) u59 59),Z2254,Z3341,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4109,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1432 96),(R (R Z2299 u13 13) u61 61),Z3495⟩,⟨(R u79 (R u75 Z556 75) 79),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨Z948,(R u98 Z1932 98),(R u126 Z2788 126),Z3918⟩,⟨(R u96 Z1210 96),(R Z2114 u73 73),Z3071,Z4023⟩⟩,⟨⟨⟨Z187,Z4127,Z187,Z187⟩,(R u77 Z1490 77),(R Z2354 u62 62),Z3593⟩,⟨(R u79 (R u77 Z648 77) 79),Z1799,Z2624,Z3826⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),Z2859,Z3938⟩,⟨Z1248,(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128),Z4041⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4145,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u126 Z1545 126),(R u63 Z2385 63),Z3661⟩,⟨Z790,(R u98 Z1839 98),Z2678,Z3861⟩,⟨Z1058,Z2042,(R Z2911 u128 128),Z3959⟩,⟨(R u18 Z1303 18),Z2230,(R u63 Z3270 63),Z4059⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2482 u111 111) u128 128),Z3735⟩,⟨(R u82 Z906 82),Z1892,(R u119 Z2727 119),Z3900⟩,⟨(R u82 Z1113 82),Z2067,(R Z2963 u125 125),Z3999⟩,⟨(R u75 Z1370 75),Z2258,Z3395,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1439 96),(R u77 Z2309 77),Z3539⟩,⟨Z565,Z1754,(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨Z963,(R u98 Z1942 98),Z2802,Z3924⟩,⟨(R u96 Z1222 96),(R u34 Z2122 34),Z3091,Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4131,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1508,Z2359,Z3613⟩,⟨(R u77 (R Z669 u73 73) 77),(R u34 Z1811 34),(R Z2644 u123 123),Z3831⟩,⟨(R u82 Z1011 82),Z2011,(R Z2880 u55 55),Z3945⟩,⟨Z1262,(R (R Z2193 u11 11) u59 59),(R u126 Z3222 126),Z4045⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4149,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u63 Z1571 63),(R u63 Z2396 63),Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z2691,Z3868⟩,⟨Z1072,Z2051,Z2922,Z3984⟩,⟨(R u82 Z1325 82),Z2239,Z3319,Z4063⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1695 65) 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3741⟩,⟨(R u82 Z912 82),Z1900,Z2733,Z3905⟩,⟨(R u82 Z1120 82),Z2076,Z2969,Z4005⟩,⟨Z1394,Z2265,Z3433,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1404,Z2270,Z3451⟩,⟨Z497,(R u98 Z1732 98),Z2513,Z3761⟩,⟨Z924,(R u34 Z1906 34),Z2756,Z3910⟩,⟨(R Z1151 u55 55),Z2088,Z2995,Z4012⟩⟩,⟨⟨⟨Z159,Z4119,Z159,Z159⟩,(R Z1469 u61 61),Z2330,Z3574⟩,⟨(R Z590 u11 11),Z1768,Z2604,Z3806⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R u127 (R u119 Z2843 119) 127),Z3931⟩,⟨Z1231,(R u98 Z2145 98),Z3111,Z4032⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4137,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u126 Z1535 126),Z2368,Z3637⟩,⟨(R Z694 u13 13),(R u98 Z1826 98),Z2655,Z3842⟩,⟨Z1032,Z2020,(R u119 Z2888 119),Z3952⟩,⟨(R Z1285 u73 73),(R u75 Z2205 75),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4052⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4156,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2453,Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2699,Z3883⟩,⟨(R u18 Z1083 18),Z2056,(R (R Z2938 u59 59) u61 61),Z3992⟩,⟨Z1341,Z2250,Z3335,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4106,Z88,Z88⟩,(R u96 Z1425 96),Z2276,Z3488⟩,⟨(R u79 (R u75 Z545 75) 79),(R u98 Z1739 98),Z2539,Z3765⟩,⟨Z936,(R u34 Z1917 34),(R Z2779 u62 62),Z3914⟩,⟨(R (R Z1176 u71 71) u95 95),Z2096,(R u126 Z3004 126),Z4020⟩⟩,⟨⟨⟨Z174,Z4124,Z174,Z174⟩,Z1478,Z2338,Z3579⟩,⟨(R Z617 u80 80),Z1789,(R (R Z2620 u55 55) u59 59),Z3816⟩,⟨(R u82 Z997 82),(R u7 Z1962 7),(R u127 (R u119 Z2850 119) 127),Z3935⟩,⟨Z1242,(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128),Z4038⟩⟩,⟨⟨⟨Z262,Z4142,Z262,Z262⟩,(R u96 Z1540 96),(R u126 Z2374 126),Z3644⟩,⟨Z716,(R u98 Z1836 98),Z2670,Z3854⟩,⟨Z1043,Z2031,Z2897,Z3956⟩,⟨(R u18 Z1297 18),Z2224,(R u63 Z3246 63),Z4056⟩⟩,⟨⟨⟨Z379,Z4162,Z379,Z379⟩,(R u34 (R u1 Z1663 1) 34),Z2459,Z3724⟩,⟨(R u82 Z901 82),Z1880,(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨(R u82 Z1107 82),Z2063,(R (R Z2959 u123 123) u125 125),Z3996⟩,⟨(R (R Z1366 u11 11) u59 59),Z2255,Z3352,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4110,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 Z1433 96),(R (R Z2300 u13 13) u61 61),Z3496⟩,⟨(R u79 (R u75 Z557 75) 79),Z1746,(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z952,(R u98 Z1936 98),(R u126 Z2793 126),Z3921⟩,⟨(R u96 Z1213 96),(R Z2115 u73 73),Z3082,Z4024⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4128,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1495 u95 95) u125 125),Z2356,Z3594⟩,⟨(R u79 (R u77 Z658 77) 79),(R u34 Z1800 34),(R u119 Z2626 119),Z3828⟩,⟨(R u82 Z1008 82),(R u119 Z1987 119),Z2870,Z3942⟩,⟨Z1251,Z2170,(R Z3123 u128 128),Z4042⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4146,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u126 Z1546 126),(R u63 Z2388 63),Z3670⟩,⟨Z792,(R u98 Z1840 98),Z2681,Z3862⟩,⟨Z1063,Z2044,Z2912,Z3981⟩,⟨(R u82 Z1316 82),Z2233,(R u63 Z3272 63),Z4060⟩⟩,⟨⟨(R Z402 u71 71),(R u98 (R u65 Z1689 65) 98),(R (R Z2483 u80 80) u111 111),Z3737⟩,⟨(R u82 Z907 82),Z1893,(R u119 Z2729 119),Z3901⟩,⟨(R u82 Z1114 82),Z2068,(R (R Z2964 u123 123) u125 125),Z4000⟩,⟨(R u75 Z1375 75),Z2259,Z3399,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4115,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1440,(R u77 Z2311 77),Z3540⟩,⟨Z584,Z1763,(R u98 (R u82 Z2586 82) 98),Z3795⟩,⟨Z964,(R u98 Z1943 98),(R u127 (R u119 Z2834 119) 127),Z3927⟩,⟨(R u96 Z1223 96),(R u34 Z2125 34),(R Z3092 u59 59),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4133,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u96 Z1527 96),(R u126 Z2361 126),Z3620⟩,⟨Z671,(R u34 Z1812 34),Z2647,Z3832⟩,⟨(R u82 Z1012 82),Z2013,(R Z2881 u55 55),Z3948⟩,⟨Z1265,(R (R Z2195 u11 11) u59 59),(R u126 Z3223 126),Z4046⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4150,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u96 Z1643 96),(R u63 Z2399 63),Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,Z2692,Z3875⟩,⟨Z1074,Z2052,Z2932,Z3985⟩,⟨(R u82 Z1328 82),Z2240,Z3325,Z4079⟩⟩,⟨⟨Z460,(R u34 Z1719 34),Z2488,Z3745⟩,⟨(R u82 Z914 82),Z1901,(R u119 Z2738 119),Z3906⟩,⟨(R u82 Z1121 82),Z2077,(R Z2990 u62 62),Z4006⟩,⟨Z1397,Z2266,Z3434,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
