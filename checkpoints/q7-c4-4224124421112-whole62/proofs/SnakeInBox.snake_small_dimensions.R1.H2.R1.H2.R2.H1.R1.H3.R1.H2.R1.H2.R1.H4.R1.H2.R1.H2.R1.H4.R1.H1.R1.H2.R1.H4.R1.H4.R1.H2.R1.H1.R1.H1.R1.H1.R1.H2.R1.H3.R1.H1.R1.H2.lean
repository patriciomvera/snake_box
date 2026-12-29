import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 106114751783057) (lf 48934106488855) (lf 3260741)) (node (lf 3422740499) (lf 12416639129) (lf 63229100089443) (lf 10201251864)) (node (lf 12550627467) (lf 811075) (lf 139104396091627) (lf 12214452278)) (node (lf 100617059360903) (lf 13758980237) (lf 66528238960696) (lf 15435874382))) (node (node (lf 11208302727) (lf 92487031301390908245950482) (lf 53332287332377) (lf 3293533)) (node (lf 30238247673875) (lf 103916399648939) (lf 57181517660198) (lf 13087506460)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 132507057660081) (lf 12482986042)) (node (lf 1400875) (lf 62127843434569) (lf 68727262249020) (lf 827482))) (node (node (lf 352267) (lf 4094074901) (lf 50033349713947) (lf 3342709)) (node (lf 819738705199775878) (lf 68723839311925) (lf 136905372803303) (lf 548899)) (node (lf 53330676293649) (lf 7047159881) (lf 134706483716275) (lf 126456722931776)) (node (lf 1053944579064422538) (lf 50033618231379) (lf 3350935) (lf 16107044965))) (node (node (lf 3154255883) (lf 100617260679318) (lf 53332555702301) (lf 9664503824)) (node (lf 7969822186296669536392) (lf 35738221944865) (lf 129758144512202) (lf 13087653934)) (node (lf 811043) (lf 99740291179273090748661770) (lf 112434676543674628493180980) (lf 15435874371)) (node (lf 11812593830) (lf 7852466261) (lf 3162407) (lf 136355683172466)))) (node (node (node (lf 1204359) (lf 16174817457) (lf 47834259308566) (lf 3211591)) (node (lf 10403094675) (lf 16711688377) (lf 133606435250403) (lf 126454038577176)) (node (lf 51129505521691) (lf 1859779) (lf 131957302051020) (lf 12214640694)) (node (lf 1035927981531652230) (lf 15906611405) (lf 136905641238713) (lf 16643981390))) (node (node (lf 891803995751907463) (lf 133602945163411) (lf 66526426767385) (lf 3260771)) (node (lf 47832447000599) (lf 103366643761306) (lf 127558852821190) (lf 10469769244)) (node (lf 1269911) (lf 47834057990151) (lf 132506722107568) (lf 128655343566906)) (node (lf 32438747488267) (lf 62128917192781) (lf 139104664527037) (lf 16241279066))) (node (node (lf 5033517067) (lf 31339772796951) (lf 50583642390554) (lf 83572547584016)) (node (lf 48932092846103) (lf 95509714830349899516968988) (lf 16712016103) (lf 737315)) (node (lf 10805813393) (lf 13490512009) (lf 134156727763122) (lf 136352327729216)) (node (lf 3288702989) (lf 50033618214931) (lf 3277079) (lf 128658296356966))) (node (node (lf 5301985287) (lf 66524279136309) (lf 139103053652125) (lf 133050571571216)) (node (lf 32437539397651) (lf 35738154827808) (lf 1941613) (lf 11677728814)) (node (lf 56628540203047) (lf 1679437) (lf 139104664576213) (lf 16107044931)) (node (lf 26941189365777) (lf 14564368595) (lf 3244337) (lf 26941189365777)))) (node (node (node (lf 1597587) (lf 1466419) (lf 48934106603545) (lf 3244369)) (node (lf 14161207443) (lf 33539064487979) (lf 827491) (lf 136349643374616)) (node (lf 121506572230805) (lf 1646787) (lf 62129722695729) (lf 133053121708086)) (node (lf 1908903) (lf 5436465227) (lf 136905574121656) (lf 827478))) (node (node (lf 10268844169) (lf 133053122240658) (lf 136903761928345) (lf 3309929)) (node (lf 10256777027746147745798) (lf 35738222026797) (lf 1908841) (lf 131951865233436)) (node (lf 35736342732825) (lf 109964519030918) (lf 64329148555315) (lf 138550948364346)) (node (lf 90067113590792198824411146) (lf 53331750363153) (lf 139104597278908) (lf 15435874400))) (node (node (lf 13624369291) (lf 30790016974870) (lf 53332555817037) (lf 102264245534736)) (node (lf 84122774184073) (lf 139101174472861) (lf 16712016073) (lf 16107044899)) (node (lf 12953329809) (lf 14564270217) (lf 68727597867123) (lf 704579)) (node (lf 26941189349415) (lf 102158438002440724053245970) (lf 3293473) (lf 138553901154406))) (node (node (lf 114910844559497) (lf 35737953542169) (lf 53332555800609) (lf 10200834072)) (node (lf 50031738707979) (lf 106115490054320) (lf 68726792478797) (lf 131953073193006)) (node (lf 10847144907794593103878) (lf 6241787981) (lf 138554908754132) (lf 16643981379)) (node (lf 62125695688721) (lf 14832836821) (lf 3277113) (lf 62125695688721)))) (node (node (node (lf 319495) (lf 32439284424723) (lf 66526426882121) (lf 3342675)) (node (lf 117108525703317) (lf 32989308665898) (lf 1892455) (lf 100066027552796)) (node (lf 6936696433977169445004) (lf 1745097) (lf 62129655578672) (lf 12482797626)) (node (lf 1515657) (lf 1712209) (lf 2072701) (lf 16241279062))) (node (node (lf 900803498022609030) (lf 7852171315) (lf 136354006106264) (lf 3342701)) (node (lf 12282175639) (lf 33539064438813) (lf 66528037642313) (lf 11677319203)) (node (lf 53330676293661) (lf 7047028807) (lf 63779392733234) (lf 12885606464)) (node (lf 129205167022219) (lf 132505178546321) (lf 3195139) (lf 16643981408))) (node (node (lf 112709673787531) (lf 100617327796375) (lf 68725718605853) (lf 9664315408)) (node (lf 119307280490633) (lf 138551351550108) (lf 59380809351210) (lf 100067235512366)) (node (lf 106113677861009) (lf 58829174317131) (lf 68727329415221) (lf 786499)) (node (lf 26391433527334) (lf 5973385299) (lf 3227941) (lf 138554169589866))) (node (node (lf 936845490254913672) (lf 11511308769138242387992) (lf 53332488683552) (lf 105563317338136)) (node (lf 12550643867) (lf 869298094524989600) (lf 110016824881924623630630956) (lf 102266795671606)) (node (lf 15503581351) (lf 3984911095072614334476) (lf 66528306077753) (lf 704590)) (node (lf 11216124835161333661712) (lf 14832803989) (lf 3350935) (lf 11216124835161333661712))))) (node (node (node (node (lf 548875) (lf 132504104607919) (lf 48384350765126) (lf 3293509)) (node (lf 5570224147) (lf 16711622839) (lf 106993846205060452603936802) (lf 10201284632)) (node (lf 837755303000948874) (lf 1630403) (lf 132507057873101) (lf 12214517814)) (node (lf 127005875364007) (lf 14832771277) (lf 66528238829624) (lf 15704342606))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 66526963769417) (lf 3318163)) (node (lf 47830433718291) (lf 102816351084699) (lf 57181517430822) (lf 10469621788)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 132506990739664) (lf 12483035194)) (node (lf 32438747504683) (lf 62128917192783) (lf 68727262117948) (lf 15435874394))) (node (node (lf 614411) (lf 7852236853) (lf 50583642456138) (lf 3252619)) (node (lf 1253401) (lf 68723839311917) (lf 132506789404873) (lf 1597475)) (node (lf 10625612834976674545680) (lf 14027399367) (lf 134706483585203) (lf 128655746220096)) (node (lf 4094009387) (lf 63227757764691) (lf 3244301) (lf 16241279077))) (node (node (lf 5301739527) (lf 1515577) (lf 68725987057693) (lf 126453501706256)) (node (lf 7969822190145161576584) (lf 35737953509409) (lf 129758144512170) (lf 11677581358)) (node (lf 1315106070263595042) (lf 99740291233316286277107722) (lf 112434676557187076642734132) (lf 15436636262)) (node (lf 11745444006) (lf 5973385237) (lf 3326247) (lf 138554706460786)))) (node (node (node (lf 1597575) (lf 16174686353) (lf 1777753) (lf 3342663)) (node (lf 12013707411) (lf 136902151184537) (lf 128658297348290) (lf 128653061865496)) (node (lf 3394471143134332141588) (lf 598083) (lf 138554371817676) (lf 126456051843126)) (node (lf 1450151) (lf 14832738445) (lf 136905641107641) (lf 16912449614))) (node (node (lf 84122371432583) (lf 133603213598867) (lf 103972048106303450790821912) (lf 3309923)) (node (lf 47832446984211) (lf 102816283967642) (lf 127558852821158) (lf 10469810204)) (node (lf 10738679958) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 131953878499386)) (node (lf 58827831894059) (lf 53331750395921) (lf 139104127525053) (lf 16643981402))) (node (node (lf 10403029131) (lf 31339772698647) (lf 50033282596890) (lf 85771570872336)) (node (lf 48932092911641) (lf 106115557187741) (lf 136905372803273) (lf 786467)) (node (lf 12953329821) (lf 14564335817) (lf 1099011914909499570) (lf 138551351017536)) (node (lf 7315267629) (lf 63227757748243) (lf 3293463) (lf 131956831289446))) (node (node (lf 1187857) (lf 35737953558553) (lf 138553297895628) (lf 136349106503696)) (node (lf 32437539397643) (lf 35737886392352) (lf 68727060930667) (lf 11677769774)) (node (lf 56628003266567) (lf 5436448843) (lf 139104933028053) (lf 16107724912)) (node (lf 62125695688749) (lf 14832804051) (lf 3326257) (lf 62125695688749)))) (node (node (node (lf 106662426919046) (lf 32439284441139) (lf 53332287348809) (lf 3162451)) (node (lf 12013756563) (lf 33539064487963) (lf 860261) (lf 138548666662936)) (node (lf 121506572230797) (lf 1679555) (lf 62129722499121) (lf 136351656640566)) (node (lf 1515697) (lf 5436465223) (lf 136905573990584) (lf 15435874390))) (node (node (lf 110511187435657) (lf 133053390676114) (lf 136354006204616) (lf 3342697)) (node (lf 10268893331) (lf 35738222026781) (lf 66528037642343) (lf 133051376877596)) (node (lf 53328528777241) (lf 1646665) (lf 64329148424243) (lf 12885450816)) (node (lf 102816082649227) (lf 62128917192721) (lf 139104060407996) (lf 15704342624))) (node (node (lf 13624500363) (lf 30790016876566) (lf 68725987057755) (lf 105562780467216)) (node (lf 119307280507029) (lf 105565801365660) (lf 1925227) (lf 16241279011)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 66528306159701) (lf 1597526)) (node (lf 3288719403) (lf 102158438020455122562727954) (lf 3326241) (lf 131957099724906))) (node (node (lf 792721505079361672) (lf 66524816023605) (lf 53332555735073) (lf 95667712540696)) (node (lf 10404224881745549475850) (lf 106115490054304) (lf 68726792478765) (lf 133052584837166)) (node (lf 10847144912192639614982) (lf 7315529805) (lf 138555110105300) (lf 16644595832)) (node (lf 35737416605713) (lf 16443449557) (lf 3309881) (lf 35737416605713)))) (node (node (node (lf 581639) (lf 63225878470707) (lf 48934106505241) (lf 3178841)) (node (lf 116558434312338) (lf 32989308665882) (lf 57731273482311) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 1745101) (lf 62129655382064) (lf 13087752250)) (node (lf 1908921) (lf 53331750412365) (lf 68727329235005) (lf 16643981398))) (node (node (lf 1138699) (lf 4094107701) (lf 51133398278219) (lf 3285391)) (node (lf 100615582834823) (lf 68723570860077) (lf 13282160193960349040712) (lf 12214255651)) (node (lf 35736342700049) (lf 5973352521) (lf 63779392602162) (lf 12885639232)) (node (lf 102266259726474) (lf 131955422757064) (lf 3227907) (lf 16912449632))) (node (node (lf 112710479126669) (lf 101167352135846) (lf 68725987057749) (lf 9664380944)) (node (lf 6789122479188201341064) (lf 1581121) (lf 59380809154602) (lf 102266258800686)) (node (lf 319523) (lf 58829979639883) (lf 68727597867093) (lf 1597536)) (node (lf 97318524510375) (lf 6241820755) (lf 3260709) (lf 133057014022256))) (node (node (lf 7674638256168252833928) (lf 12953526455) (lf 53332488618016) (lf 10201096216)) (node (lf 102814874558611) (lf 581699) (lf 110016382146554406048989228) (lf 105565330604086)) (node (lf 12282290311) (lf 14027432139) (lf 66528305946681) (lf 737358)) (node (lf 12953460911) (lf 16443416725) (lf 3178821) (lf 12953460911))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030849681) (lf 48384350765078) (lf 3342661)) (node (lf 3422773267) (lf 136901614297241) (lf 106994141352965631956762658) (lf 10201333784)) (node (lf 1286173) (lf 1663171) (lf 139104127639757) (lf 12214550582)) (node (lf 127005338427527) (lf 15906513101) (lf 66527433523256) (lf 16107044942))) (node (node (lf 13355901063) (lf 102816619585683) (lf 53332287234073) (lf 3162467)) (node (lf 30238247673863) (lf 103366643826858) (lf 56631426072614) (lf 10469687324)) (node (lf 1319067) (lf 56630687899719) (lf 132506990739632) (lf 12483076154)) (node (lf 58827026571307) (lf 53331750412305) (lf 68726725247036) (lf 15704342618))) (node (node (lf 2885902347) (lf 1499191) (lf 414381199000682522) (lf 3187075)) (node (lf 31338296188951) (lf 68723839311901) (lf 16175145191) (lf 639011)) (node (lf 10625756950164750401552) (lf 14564270279) (lf 134156727894226) (lf 131954281152576)) (node (lf 7315234859) (lf 63228026200147) (lf 3162391) (lf 16643981413))) (node (node (lf 5301985297) (lf 35737953558581) (lf 105181121517887267174711324) (lf 128652524994576)) (node (lf 7969822190145161560200) (lf 35738154893360) (lf 129758144315562) (lf 11677646894)) (node (lf 1368103) (lf 129206375243915) (lf 139104933028083) (lf 15704342595)) (node (lf 1450033) (lf 7852499029) (lf 3162411) (lf 138555109113976)))) (node (node (node (lf 1204363) (lf 132504104607889) (lf 53332287348821) (lf 3162443)) (node (lf 10403111059) (lf 16711622809) (lf 133056343859394) (lf 131951596797976)) (node (lf 3394471143134332141580) (lf 630851) (lf 138554573168844) (lf 128655075131446)) (node (lf 1515687) (lf 15906480269) (lf 136904835801273) (lf 737366))) (node (node (lf 9731907719) (lf 102266796662930) (lf 103972048137830297449857048) (lf 3342691)) (node (lf 47832446984199) (lf 1548349) (lf 127558852591782) (lf 126454307012636)) (node (lf 1318945) (lf 98531217821732469624815622) (lf 1990771) (lf 133053390143546)) (node (lf 58827026554891) (lf 62127843418129) (lf 139104597410012) (lf 16912449626))) (node (node (lf 11476770955) (lf 30239992635415) (lf 1810525) (lf 95667175669776)) (node (lf 3246879176145877778452) (lf 139101174472891) (lf 16712081641) (lf 15435874339)) (node (lf 10805780625) (lf 15638077641) (lf 133605831098546) (lf 639043)) (node (lf 7315365933) (lf 63228026183699) (lf 3244315) (lf 133056342933606))) (node (node (lf 5436088337) (lf 66524816023607) (lf 121510263619740) (lf 138548129792016)) (node (lf 50031738724379) (lf 106115557171377) (lf 62129722712141) (lf 126455514972206)) (node (lf 56628540137479) (lf 6241755211) (lf 138555110105330) (lf 16241279043)) (node (lf 35737416622097) (lf 16443416787) (lf 3162419) (lf 35737416622097)))) (node (node (node (lf 1105927) (lf 63225610018867) (lf 66526963769431) (lf 3277139)) (node (lf 14161436819) (lf 33539064422427) (lf 893029) (lf 10469269532)) (node (lf 121508719763613) (lf 1745091) (lf 62129454063665) (lf 138550679928886)) (node (lf 1450121) (lf 5302214727) (lf 136904768684216) (lf 15704342614))) (node (node (lf 13490069641) (lf 3825639475) (lf 119311240331416) (lf 3244397)) (node (lf 100615582834835) (lf 68723839311931) (lf 62129454243913) (lf 136349911810076)) (node (lf 35736342732817) (lf 5436416071) (lf 63228563054643) (lf 13087801408)) (node (lf 129205167055019) (lf 101553901350691461164236816) (lf 3162371) (lf 16107044960))) (node (node (lf 9887652997286160605194) (lf 30239925518358) (lf 53332555816989) (lf 9664225296)) (node (lf 119307817394327) (lf 138551351550138) (lf 59930565173291) (lf 16643981347)) (node (lf 106113677893785) (lf 1663051) (lf 66528306159669) (lf 737347)) (node (lf 3288719399) (lf 116562394103954) (lf 3178789) (lf 133056611369066))) (node (node (lf 936836693155217544) (lf 66524816023577) (lf 53332287299617) (lf 100065759117336)) (node (lf 10537361555) (lf 106115489988768) (lf 68727060930637) (lf 136351119769646)) (node (lf 12282355879) (lf 5436448781) (lf 2039929) (lf 16912449603)) (node (lf 62126769446957) (lf 14564368533) (lf 3277117) (lf 62126769446957)))) (node (node (node (lf 2617434119) (lf 63225610002451) (lf 66526426882073) (lf 3211609)) (node (lf 116558702747794) (lf 32989308600346) (lf 57731273482279) (lf 105563585773596)) (node (lf 8117414157133615939732) (lf 116561924391106) (lf 62129386946608) (lf 12482887738)) (node (lf 1908873) (lf 62127843434573) (lf 68726792364093) (lf 16912449622))) (node (node (lf 1812045835) (lf 3825639445) (lf 51133398278171) (lf 3277173)) (node (lf 12282159251) (lf 68723570860061) (lf 13282196222757368004680) (lf 12482723875)) (node (lf 53328528744465) (lf 7047094345) (lf 63228495937586) (lf 12885688384)) (node (lf 128654538793098) (lf 114912656949392) (lf 3293443) (lf 15435874405))) (node (node (lf 112159850864778) (lf 101167352135830) (lf 53332555767837) (lf 9664413712)) (node (lf 7969714099905612644488) (lf 35738222010417) (lf 58830449360938) (lf 105564793733166)) (node (lf 352291) (lf 50033081278475) (lf 68727597867061) (lf 827459)) (node (lf 96768768688294) (lf 7852433491) (lf 3309861) (lf 136355548954736))) (node (node (lf 1204243) (lf 106115288719513) (lf 53332220182560) (lf 13087473688)) (node (lf 102814874558603) (lf 614467) (lf 110016824868412175078228012) (lf 12214362166)) (node (lf 15503646887) (lf 14832738507) (lf 66527500640313) (lf 786510)) (node (lf 11879702673) (lf 48934106587207) (lf 3195205) (lf 11879702673))))) (node (node (node (node (lf 1138823) (lf 12953460881) (lf 48384350666774) (lf 3162439)) (node (lf 5570256915) (lf 12953526425) (lf 106994141370980030466244642) (lf 10201374744)) (node (lf 33537319477275) (lf 1728707) (lf 139104396091597) (lf 12214599734)) (node (lf 127005875298439) (lf 14027432077) (lf 136905641238745) (lf 16241279054))) (node (node (lf 13356032135) (lf 133603213631667) (lf 66526963769369) (lf 3228003)) (node (lf 47830433718279) (lf 103366643826842) (lf 128108608643239) (lf 10469720092)) (node (lf 1319063) (lf 56630687948871) (lf 132506990543024) (lf 126456320278586)) (node (lf 58827831877675) (lf 62127843434513) (lf 139104664527069) (lf 16107044954))) (node (node (lf 5033385995) (lf 31339772796967) (lf 50583642456090) (lf 3219847)) (node (lf 48930482233367) (lf 95509714816837451367415836) (lf 136904835915977) (lf 704547)) (node (lf 10805813401) (lf 15638012103) (lf 134156727894194) (lf 133053792796736)) (node (lf 4094042157) (lf 63228026216531) (lf 3211543) (lf 16912449637))) (node (node (lf 5301985291) (lf 31339772813337) (lf 139103053717661) (lf 131951059927056)) (node (lf 1269787) (lf 35738154893344) (lf 129207784521898) (lf 11677679662)) (node (lf 30239724199943) (lf 112163810721930) (lf 136905641320661) (lf 15705071722)) (node (lf 35737416622125) (lf 7852433429) (lf 3309867) (lf 35737416622125)))) (node (node (node (lf 1597579) (lf 1080969475564880016) (lf 66526426882133) (lf 3342667)) (node (lf 12013723795) (lf 1531963) (lf 133056612294850) (lf 133051108442136)) (node (lf 103914386186389) (lf 11953940565911115726914) (lf 1974385) (lf 131953610063926)) (node (lf 1368201) (lf 44535523139655) (lf 136905574121688) (lf 786518))) (node (node (lf 10268778631) (lf 133053390700723) (lf 136903762026649) (lf 3211625)) (node (lf 10256632912558071889926) (lf 35738222026805) (lf 127008761233574) (lf 128653330300956)) (node (lf 18143888220177) (lf 126457260597442) (lf 64329148555347) (lf 136351925076026)) (node (lf 58827831861259) (lf 62128917192777) (lf 139104597409980) (lf 827488))) (node (node (lf 11476885643) (lf 30790016974886) (lf 53332555817045) (lf 100065222246416)) (node (lf 3246879176145877778440) (lf 139100906021021) (lf 16175145161) (lf 15704342563)) (node (lf 12953329817) (lf 15638143177) (lf 2007157) (lf 1597518)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 3326235) (lf 136354877866086))) (node (node (lf 5436219409) (lf 66524279136281) (lf 53332555800657) (lf 85772107743256)) (node (lf 50031738707987) (lf 106115557171361) (lf 62129722712109) (lf 128654538260526)) (node (lf 10846928735012479320070) (lf 7315497035) (lf 136355885498580) (lf 16241942642)) (node (lf 62126769446959) (lf 14295916693) (lf 3309875) (lf 62126769446959)))) (node (node (node (lf 188423) (lf 63225878454323) (lf 53332287348761) (lf 3293523)) (node (lf 86321931657363) (lf 32439015923739) (lf 958565) (lf 95667980976156)) (node (lf 121508719730829) (lf 1679561) (lf 62129655578704) (lf 105565599039546)) (node (lf 1908913) (lf 43985767317574) (lf 1121530463204868280) (lf 16107044950))) (node (node (lf 13490135177) (lf 4094074931) (lf 136354006204568) (lf 3309933)) (node (lf 10268893319) (lf 68723570860085) (lf 66527500755017) (lf 138548935098396)) (node (lf 53328528777233) (lf 5973286983) (lf 63779392733266) (lf 12885540928)) (node (lf 129204361715851) (lf 132505178579089) (lf 3187075) (lf 16241279072))) (node (node (lf 86321394720907) (lf 101717107957911) (lf 68725718605901) (lf 13087408144)) (node (lf 119307280507017) (lf 138551150198940) (lf 59380809351242) (lf 16912449571)) (node (lf 106113677893777) (lf 50033081294923) (lf 68727329415253) (lf 1597530)) (node (lf 3154468903) (lf 1744981) (lf 3195173) (lf 136355146301546))) (node (node (lf 936845490254913676) (lf 11511308765289750364184) (lf 53332488683600) (lf 102264782405656)) (node (lf 10537361547) (lf 106115221553312) (lf 68727060930605) (lf 138550143057966)) (node (lf 11745419399) (lf 7315628109) (lf 66528306077785) (lf 16913031292)) (node (lf 62126769446929) (lf 16443482325) (lf 3326269) (lf 62126769446929)))) (node (node (node (lf 4764917767) (lf 63225878437907) (lf 66526963769429) (lf 3244381)) (node (lf 1237015) (lf 32438948806682) (lf 57181517660230) (lf 10469531676)) (node (lf 8117414157133615939724) (lf 1630279) (lf 132507057856721) (lf 12482953274)) (node (lf 1044936280432230536) (lf 53331750412361) (lf 68727262249052) (lf 786522))) (node (node (lf 221195) (lf 7852204085) (lf 51133398212635) (lf 3309941)) (node (lf 12282159239) (lf 35738221977629) (lf 13282196226605860028488) (lf 12885426211)) (node (lf 53330676293657) (lf 5436416009) (lf 134706483716307) (lf 12885729344)) (node (lf 128655344099466) (lf 1728595) (lf 3326211) (lf 15704342629))) (node (node (lf 112160656171146) (lf 101167352037526) (lf 68725987057741) (lf 9664462864)) (node (lf 7969822190145161576596) (lf 35738222010401) (lf 130307900334251) (lf 11677491246)) (node (lf 417827) (lf 58829174300683) (lf 112434528969722038816768052) (lf 1597541)) (node (lf 11812593834) (lf 6241853525) (lf 3326245) (lf 138554572243056))) (node (node (lf 1812127763) (lf 136902151184567) (lf 1859683) (lf 10201186328)) (node (lf 12550627475) (lf 680003) (lf 110016824881924623227781164) (lf 13087719478)) (node (lf 15503515783) (lf 15906480331) (lf 66528238960728) (lf 827470)) (node (lf 16174686383) (lf 48934106587159) (lf 3227973) (lf 16174686383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9e32f81f10dd1 0x1b723f4c49509f9 0x194a3f5c1f103ee 0x1fb63f5864d03de) (w 0x1e243f7c3a3072d 0xc723f8c7dd0f72 0x12cc3dc47f38696 0x122425447f58f62)) (q (w 0x1fe6259857e8fef 0x58c30186230bb9 0x9723fec30f0ff7 0x1fca3ffc261031a) (w 0x190c31a480186f6 0x58c27e85d91007 0x13f440185fe900b 0x6d40f144fd861e))) (q (q (w 0x201e0d082a89007 0x1ac2404c1ef05d5 0x972405c7a708aa 0x594130480d813e) (w 0x105423e480f894a 0x11540a386a49023 0x1054213878d0d02 0x204e096847d08f6)) (q (w 0xbac23e857d0a39 0x205e1158012902b 0x17542f6c6450bd9 0x93a110c1630442) (w 0xad4172481984da 0x157415b85a09037 0x207e2808522903b 0x1522410c1830955)))) (q (q (q (w 0xb2c39848238aca 0xb3c38b48258e96 0x4a412c82505a2 0x82417b48278ea6) (w 0x20ae3ab80129053 0x4a416c7770025 0x1d6c009482f8e6a 0x20ce38d80129063)) (q (w 0x1e6a41ac6ff0025 0x20de39c870304da 0x1c4a41cc18304c1 0x20ee3838703082a) (w 0x1c1c39e826d0f71 0x20fe142825c907b 0x177a420c5fb061d 0x1fea2e0c1630b82))) (q (q (w 0x164a11ec30f047a 0x6442ca45df8aca 0xa9c02782a48ff7 0x124c2c087c49087) (w 0x40407f882a908b 0x21260da81dc908f 0x138a425c5650a8d 0x60c0f0484d8912)) (q (w 0x1f4426087de909f 0x214e2b2858e90a3 0x21563cb84c10f25 0x12b242bc5070a4d) (w 0x60c0f148598306 0x1f341e387a290b7 0xad415986b690bb 0x218616282e890bf))))) (q (q (q (q (w 0x218e35982b30e59 0x21961818309095d 0x2241fc81110139 0x219e3a780128223) (w 0x77a434c4810f65 0x644294486b8366 0x21be0fd81e090db 0x89412e487182ea)) (q (w 0xd3c2944873816a 0x105437a48758696 0x11643cf48778dca 0xa7243cc6a90f76) (w 0xbaa43dc2bd0356 0x134039487d83da 0x2206274852490ff 0x14a429283850a15))) (q (q (w 0x1e8a442c19b1107 0xa92443c70502d2 0x16d2444c1a10422 0x142ea888b8c8a) (w 0x6940d6888d82c6 0x223e2588580834b 0x160a448c5530b05 0xab42d04893884e)) (q (w 0x225e1fa809c912b 0x16d62db85b50009 0x1a422dbc54f0b41 0xbc244cc26b04da) (w 0x6ac37a489b85ae 0x9b436e489d8e5e 0x15442d1489f8db2 0x224e13788929143)))) (q (q (q (w 0x1a12451c1690949 0x91441e826f029e 0x9b417548a58f72 0x22a628084e2914f) (w 0x77a455c1f70f69 0xab42d848ad836a 0x14042d648af8a9e 0x1cd413687729163)) (q (w 0x22d61f9856e9167 0x113445bc54f0b61 0x22ee0c581de9173 0x136a45ec21b0535) (w 0x53c34048bf8356 0x2306122883704de 0x16ca461c1fd03c1 0x130c29148c589d2))) (q (q (w 0x23262748522918f 0x184a465c3f70b65 0x153c2c146138c8a 0x233e258849e919b) (w 0x1a12306c6450c19 0x15443c548d18152 0x2356258858491a7 0x15ac2d848d78a52)) (q (w 0x236e294874491b3 0x237637881ed0ccd 0x237246fc1cf03de 0x59412948dd8fda) (w 0x238e27585a491c3 0x146a472c26f0e91 0xaf434e48e789d6 0x23ae1f8831c91d3)))))) (q (q (q (q (q (w 0x1cda476c04f03bd 0x65c29348ef80ca 0xd4418e48f18a46 0x84413048f387e6) (w 0x23de2b8858e91eb 0xaaa47cc41d0b05 0x12c42ca48fb8422 0x163c0cd859291fb)) (q (w 0x24060cb859491ff 0x4a481c1b703c5 0x222c2fd49058cfa 0x22322fdc30f000a) (w 0xbca445c2130432 0x151a483c2f50326 0x89c130490988fe 0x243611382aa9217))) (q (q (w 0x1e4a487c3f30b59 0x3b4352491182d2 0xd418e49138f1a 0x24561a28330806b) (w 0x151248bc3b308f9 0x16c437b491987ee 0x2476113854c9237 0x110a48fc5510b05)) (q (w 0xf1c223492188a6 0xd5c1ae85fa9247 0xd341a184ac924b 0x24a616282e6924f) (w 0x24ae38283c70e05 0x135a496c2090a49 0x1304294492f89d6 0x24ce0aa82f29263)))) (q (q (q (w 0x17ea49ac3910891 0x14a249bc3c90782 0x16140f289398962 0x137249dc27505d6) (w 0x109c2c2493d86b6 0x114c224493f8966 0x22ee45d81e29283 0x145a4a1c2e10b49)) (q (w 0x14324a2c4b5075e 0x62c15485290b52 0x15142a6817d045a 0xd1c1a183d50956) (w 0x122427183310632 0x25260c884ae928f 0x2536244894b8952 0x25324a7c12d05cd))) (q (q (w 0x139c1b28051128e 0x14600684890dc2 0x1442a681b90459 0x942028c00d0912) (w 0x2a420349478422 0x1b9436c867312a3 0x25560a6812a92a7 0x11f41d280310c99)) (q (w 0x101a4abc57510ee 0x1b944aa8959813e 0x65417b86dc92b7 0x4b44ad864d0282) (w 0x21dc193895312ae 0x14437686e90dca 0x254e0cc85750dc6 0x1b94193841d12a1))))) (q (q (q (q (w 0x1b6402886ed0ce6 0x1d429083ba92af 0x256e02b852180e6 0x1a5c143809901b5) (w 0x4b40a081370dba 0x255432683a508fa 0xc9c43b89590dd2 0x254c4ab86e50dd2)) (q (w 0x15d437180510dda 0x255e10686dc92a7 0x188c3158487093d 0x10bc054867292b3) (w 0x1b94193895d880e 0x1b642b388ff0816 0x254c37a495f8dda 0x254e02886e312be))) (q (q (w 0x25860ce81990b21 0x14824b1c3a30a2d 0x102c4ae45218062 0x257636c856711fe) (w 0x1a5c4b2c45508f1 0x19324b3c0f70dce 0x3dc34b81370a42 0x12c05485218ce6)) (q (w 0x3dc34b4969825a 0x25a4203496b8266 0x1ba4372887712ce 0xc6c372832712ba) (w 0x1bb437189530db2 0x1314255405180a2 0x14344aec17d12a7 0xc6c24485450ad2)))) (q (q (q (w 0x25b61cf847c92d3 0x1bc24b7c20705ed 0x1bdc280847d0746 0x1a5a4b8c47908a6) (w 0x4f4099864d12b6 0x25843738971025a 0x102c21786e90ce6 0x1b8c18d856711fe)) (q (w 0x25864b886e292b7 0x1b9a4b9c44d08f1 0x2586374887712c2 0x101c4bac09f0255) (w 0x1bb437286e3064e 0x25843748877025a 0x1444b4895b12c3 0x25ac4b886e680a3))) (q (q (w 0x102c21786e90ce6 0x259a4adc56711fe 0x14824b3c6e910ee 0x1ba4096804b12d6) (w 0x144371895b12ce 0xc9c203404b8636 0x19cc05486e300a3 0x23fc376840b085e)) (q (w 0x159c2a286e50912 0x256e229859e8a43 0x1b9a4b3c46308f1 0x15a437b86e912b6) (w 0x24c4b4c5490a9e 0x12c00984e912c2 0x6ea290c5210dc2 0x25862a684e7102e))))))) (q (q (q (q (q (q (w 0x148436c822912d1 0x4c27489610912 0xd9a290c6e10096 0xc6c29089618dc2) (w 0xb3c34b404b8096 0x148622984550dee 0x25ba48dc4531236 0x4fc32686dd04fe)) (q (w 0x1ba24b4c12d027a 0x25a437386e312e2 0x19cc371895f0dd2 0x159c47f840b085e) (w 0x19cc04f80de92bf 0x15a44ad86f692d3 0xa0412f496b8a9e 0x11e24bcc17b12ef))) (q (q (w 0x113448d497b88a6 0x25f616589329237 0xe6c302c605061d 0x178c1cb85f912ff) (w 0xf2425b816f124a 0x11fc201849f094a 0x1ae436f896b0a8a 0x260619383d70dd6)) (q (w 0x260e1cb84730891 0x5427489810dcd 0x1e24c0c6e30dca 0x1bc4326802b0416) (w 0xe641d183a50ce6 0x4b420384770152 0x25ac48d832712e2 0x25ac2a4822d09d2)))) (q (q (q (w 0x1b9400484e90dce 0x24ca4b8c2450dc6 0x25c44c0498585a2 0x257c37486f510ee) (w 0x254a4afc6ed0096 0x12aa0bfc50d02fe 0x15a40bf4953804e 0x257c18d84890a8a)) (q (w 0x12cc24f404b8096 0x257e0dc881682ff 0x25c6116800d0375 0x9424c0c399072d) (w 0x11e24c3c0a904de 0xa142c94989827e 0x263615e829a9317 0x16524c7c20905e1))) (q (q (w 0xe8c28d49918506 0x26562a7859e9327 0x11da4cbc6f70a8a 0x266e47f89998816) (w 0x266c37a84b30a2d 0x265c2a086e30746 0x1bdc22986ed0de2 0xc74282850309d2)) (q (w 0x15224cbc6e10096 0x13a42298997132a 0x12c18e85050dee 0x265637386e90dc2) (w 0x9c0be895f12e1 0x15cc26484a90956 0x12242a2854d09ce 0xc741bf8505132a))))) (q (q (q (q (w 0x100a025c6e10096 0x26563718971864e 0x18ac2ca8487119d 0xc3c3018623051a) (w 0x104c20b840d0ce6 0xc9c201840b10ee 0x1ae436f83690dc6 0xefc269852d0dd6)) (q (w 0x265e37286ed0096 0x1bd425989630dc5 0xc741f483ed11fe 0x12c27486e1132e) (w 0x97a4cbc6f10dda 0x265c374499b8326 0x26761f488fe932f 0x265c281831d07da))) (q (q (w 0x26524cbc04b0dc2 0x1b941df899710ee 0x265637486ed0096 0x1324255818d0b29) (w 0x267e0be84aa932f 0x267418e49a18992 0xc3a4cec5050aca 0x153c4ad45ff8bfe)) (q (w 0x12c4ce86f709d2 0xd54221495b8dc2 0xf5418d850c9347 0x12244ad8547012a) (w 0x1b84025899d132a 0xcc24adc6e70dd2 0x9e25484ab004e 0x21dc201499d8962)))) (q (q (q (w 0xc7c02583bf0dca 0x2654244895b1296 0x13042c7404b8dd2 0x2696262802692b7) (w 0x2654370804b0912 0x26562b285ac8097 0x10224d3c1410c99 0x5b449b89250156)) (q (w 0x188c3158487094a 0x10341ae830f0c06 0xc9c23b87ef0826 0xe8c23b49a98746) (w 0x2e43fd825e9357 0x153c2d149ad850a 0x26c64d586e2935f 0x1ae436f89a90db1))) (q (q (w 0x105c33989ad0dd6 0x1ba422989ab0816 0x1b8c37286f10dda 0xda4269852d1353) (w 0x26b637386e1063a 0x113420589b10dd1 0x1bdc2b2899511fe 0x26b6378804b135a)) (q (w 0x15124d8c603061d 0x15cc2a249b388fe 0x15142a7857e936b 0x1bc437684b308fe) (w 0x1bc40bf86ec936f 0x1b8c19389b71373 0x26ee0e584fc936f 0x1bd43768877136d)))))) (q (q (q (q (q (w 0x26b64d686e90dca 0x127a4dbc3b70a4d 0x133429149bd897e 0x180a4dfc9950706) (w 0x148c18784b112b2 0x100c1cc839f0782 0x1ae436f832708ee 0xda4269852d0dd6)) (q (w 0x26fc37b86e908a6 0x1b9402586e1063a 0x18c424389bc92b3 0xc3c30186230c56) (w 0xc9c4ac8413081a 0x1b7c37486e30dca 0x134c29686eb0d72 0x15d428783690dda))) (q (q (w 0x2566370831d135a 0x101c131880d113d 0xab436e814105ce 0x16b42d982d10a82) (w 0x114c22a86f70d2e 0x1b9443b832708ee 0x1b8c27086e90c9a 0xe641bd8383076e)) (q (w 0x12c4ac86f511e2 0x26b4370831d0dda 0xd5c3f7480d8dce 0x1bc437189a9064e) (w 0x256637286ed0a5a 0x148c2c783991331 0x1b8c193849f0962 0x11fc02584d312b2)))) (q (q (q (w 0x1b9440685670a8a 0x256637484530dda 0x1bdc4ca83f111fd 0x20342b3804b12b2) (w 0x1fe437849598dce 0x26b622989aa9353 0xd9a4d4c9a90dd9 0x26f627184e100a6)) (q (w 0x18dc27d81cd0b45 0xe6c18786030c46 0x1b8c4d68477073e 0x114c26986eb0dbe) (w 0x26b6193817e8c07 0xc9c2a2847f1371 0x16b437b49b98dda 0x27062268453137f))) (q (q (w 0xe6437389c388ee 0x1ba443b89b911e2 0x256437286f50dc6 0xd5427049b98096) (w 0x180c4b549c588fe 0x15a437b854f07ae 0x26e437488770dce 0x11ea301c959101a)) (q (w 0xb2c153480d889a 0xc9c1cb495981f2 0x26e619387ee92d7 0x15fa4e3c2a10375) (w 0x1b8401388770962 0x14c4b049c98dea 0x1224270884d0636 0xa624b0c6030096))))) (q (q (q (q (w 0x132401349cb856a 0x14c4e385b3136a 0xc741be884d0a9a 0x122427086e112c2) (w 0x148a301c6030096 0x9ac17549618982 0x974011825a938f 0x273e14e86da939b)) (q (w 0x272246c3090919 0xc1c1ea49d18116 0xcbe181832e87ab 0xd9a198c3030661) (w 0xc144004367860a 0x237616d88dc9003 0x12ea48ac3031229 0x125c2b044bb8926))) (q (q (w 0xcb617d832c8ac3 0xd821b1c2fd06c5 0x124c25e436185fa 0x12fe24984be897b) (w 0x157a2b1c4970ac5 0x57c111455f892e 0x5be0ad816e8447 0x13fa27cc49509f1)) (q (w 0x125427d44ff892a 0xf4e17f83d289f7 0xf421e7c2ff079d 0x5740d843d185fe) (w 0x5ce0ad81728363 0xcaa0b8c15b02e1 0x584242432b85f6 0x120e0b08482890b)))) (q (q (q (w 0x25e2243c161090d 0x23043cd49798176 0x8860af82209183 0x24920d2c15d0349) (w 0xbfc49b492585fa 0x254620b8950926f 0x122dec5bd0009 0x16e400245bf8b7e)) (q (w 0x162dd80048b73 0x58a2ddc5d502c5 0x17640b145d58bae 0x17662ed81628baf) (w 0xc3a0b1c5dd02c5 0x180418745db8bfa 0x17763228624861f 0x17122fec6450c0d))) (q (q (w 0x19142f045c58c8a 0x179632285e48bc3 0x17522dcc6470b71 0x191c2ed45d58c8e) (w 0x180632186268bb7 0x175a002c6430009 0x190c2ff45d78c86 0x181e31d86288bff)) (q (w 0xc3a2ecc63b0bb1 0x188c2e5430f8c76 0x174631185d08b97 0x188230bc6230c2d) (w 0x188c2de46218c46 0x188e31189b08b7b 0x174a2e7c5f90b9d 0x17e42f145d38bf2)))))))) (q (q (q (q (q (q (q (w 0x17ae2fc85ea8bc7 0x16fa2fbc5f90bed 0xc0424245bf8bf2 0x120e1808482890b) (w 0x1212243c301090d 0x124424144858922 0x121e24884868907 0x4a2fcc3090915)) (q (w 0x1b0c00946258612 0x18a63af80128c4f 0x4a31dc7630025 0x1dac00946438ede) (w 0x191e35080128c8b 0x4a350c7670025 0x103c31146c38cae 0x2541ea475f8832))) (q (q (w 0x25ae1ad896a9363 0xb9a4c6c0ed1319 0xd6c22149d38566 0x275e19d87fc93ab) (w 0x6f24ecc4b70ff9 0x6f415549db809e 0x17be2de85ee93bb 0x24624efc03f126d)) (q (w 0xfb42a6491987d6 0x3bc0d843ed8a8e 0x188c42085e70b6a 0xca419081c506ee) (w 0x1374221844b0082 0x1b7c375839709ae 0xa9a4f0c35b0d72 0xb0c2e049e381f2)))) (q (q (q (w 0x279e2b3895a93cb 0x27a619483210bf5 0x27ae05f80bd0c49 0x26ca4f6c4b90ff9) (w 0x11fc26b49ef877e 0x267623f899c93e3 0x18b24f9c18704bd 0x15224fac4850b7e)) (q (w 0x39c22549f7877e 0x27ee108890893f3 0x27f611480bd04b9 0x14a44ffc1e505d1) (w 0x153c2a24a018982 0x263429984469407 0x98c1784a058b46 0x28260548404940f))) (q (q (w 0x160a505c03f0895 0xc844924a0d84de 0x28462a78536941f 0x188c3184a1388fe) (w 0x13ec31186368c63 0x285e31784ba942b 0x13d43fe4a198baa 0x13ac28b4a1b89ee)) (q (w 0x287e1e386e4943b 0x15ac510c5090b59 0x28962a785929447 0x2812513c2b505d1) (w 0x127a502c45901da 0x9fc2ca4a29864e 0x153c2a889be9457 0x39c10882a6937f))))) (q (q (q (q (w 0x28be124853a945b 0x1422518c56f0b59 0xc742b489c10096 0x1bcc23b8a338dc2) (w 0x24da51ac6f10746 0x13743f783290082 0x1ae4375835b13c2 0x12244e449e18746)) (q (w 0x18ac24289e10dde 0x11dc25c844f0c46 0x1b7c37586e50afe 0x1b8c1d186f30dea) (w 0x1bc437a89a90932 0x1b8c3738a3506d2 0x79403b88dc9353 0xe14168851b0dba))) (q (q (w 0x16c434b84e9071a 0x11dc22684551382 0x138251bc6f10746 0x153c51b4a3986fa) (w 0x1b9c3718a351352 0xedc4d382e89353 0x269e292852303ca 0xab41688a358dba)) (q (w 0x113422a85b30d2e 0x148a51dc5070dce 0x28ec23b8a3d8732 0xc942014a3b8a0e) (w 0x17741df8623090a 0x9cc2dd854502c6 0x135c36e81a708fe 0x13a436d82d109b6)))) (q (q (q (w 0x270448d85b10d2e 0x1bac226845108aa 0x28fe37986b90dbe 0x18bc24584990975) (w 0xe6c1df85db0a8a 0x28fc23b8443067a 0x28ec18e83d70ad2 0xd6c2c1857f0962)) (q (w 0x1b7c37586e10dde 0x143c37986e70dc6 0x14840dd84e29477 0x11344e085b30a7e) (w 0x23c41cc89c2947f 0x270e301804b0a7e 0x13841b28a3f1345 0x180c1df89c3137a))) (q (q (w 0x1bd43708a3b0096 0xd9637286f30dce 0xa6c20180ef13d1 0xfb42a28211077e) (w 0x135c18e81af08fe 0x141c36d82ad09b6 0x270448d85b109d2 0x1b84226845107ca)) (q (w 0x153c35c86df0dd6 0x71427f491b86b6 0x18d451dc4dd09ae 0xe6c2a285ff08fe) (w 0x11dc1df83c1073e 0x1bac1ad891b0886 0x153c28786f70dbe 0x22c451c89bc9237)))))) (q (q (q (q (q (w 0x246c377804b1386 0x1b8437283650a9e 0x1bcc37b86e70dc6 0x270e27489f086cb) (w 0xb4436e84c5134d 0x113428385b3055a 0x11e24d3c4550d2e 0x131429149f18272)) (q (w 0x28e628385ad0706 0x26a637b83651351 0x148622685210b65 0x98c108825d113d) (w 0x16cc2c1853b05a2 0x1b94202809f137e 0x290603f85be947f 0xd6c26d844b008a))) (q (q (w 0x249450585be9487 0x290c241853d0102 0x1a5c3158a3f09d2 0x113c22a86230c0a) (w 0xc84194844d08a2 0x100c2028477064e 0x1b7c37586f10746 0x1b941e386e30d72)) (q (w 0x114452186049417 0x101422183210652 0x1bbc1eb835b0806 0x13a42838501063a) (w 0x1ae436f86eb0dc2 0x9d44b48404947f 0xb4436e858304c6 0x26fc2d9869707f6)))) (q (q (q (w 0x113422a89c11462 0x1bd41e38a3f0a5a 0x11da4b4c6e90dc6 0x26fe2018443071e) (w 0x1b941e38a0b12d2 0x25a637a86e30dd2 0x1fbc196c01b0659 0x14bc25d857e948b)) (q (w 0x18bc31a8a3b0902 0x27541e285db0bfe 0x25a437b452f86b6 0x28ee1e389be92d3) (w 0x1b9c37489691351 0x6c2df860a92d3 0x1fbc52283cd007e 0xc721e6c4430892))) (q (q (w 0x16cc305c46708d2 0x268e4d184e09353 0x291e3018489077e 0x29143f7849b0a2d) (w 0x21dc4b44a4989ae 0x102c4d549698dd2 0x18e2525c6f10dd2 0x102c5054a4d8b82)) (q (w 0x25da505c6f50dd2 0xc6c219497782fa 0x282c3798a33149f 0x1bdc37186e91496) (w 0x287e50f89d49417 0x28ce37b85010dde 0xe94326820b0a4d 0x243a525c4770732))))) (q (q (q (q (w 0x28cc525490f87e2 0x135a519c40b0dd2 0xfa44d9c35b1366 0x141c377831d0ad2) (w 0x294637084e90096 0x2944529c90f0865 0x1bdc3718a330de6 0x28ce37389691416)) (q (w 0x28fe37283c7147d 0x14b451f890f1461 0x102c1b24a3f8816 0x282c519844d147e) (w 0x1b9c37186e912d2 0x182419643658dee 0x108c23785db072e 0xe7c1cd852e865b))) (q (q (w 0x4fc173452f88ee 0x1604259848292d3 0x58c11b823b0a72 0x13dc27a86230c56) (w 0x108c20f859f0b46 0x167a505c5511356 0x15445058a3389d6 0x10ec1964a0b88a6)) (q (w 0x9cc29b8583078e 0x18ac0b184830aaa 0x12cc25c81f50c46 0x11441d185170a36) (w 0x282c1b2432d889e 0x1bac36f86b90dea 0x1b743f68814947f 0x1a5c339815502a6)))) (q (q (q (w 0x11ec23e8455084e 0x21dc4d54a51825a 0x295e16882f494ab 0x146c19681e50dba) (w 0xc642968a3109d2 0x11341d18a51147e 0x1bdc52a84550d2e 0x1b7c35c86f51416)) (q (w 0x15540b1432d8dd6 0x292452284ef0ff2 0xfc5204a0b8746 0x282c1e384050896) (w 0xcb41ad87ef0036 0x188c302860910ee 0x2954228844f0bb6 0xe8c5288a3f0666))) (q (q (w 0x1bd435c86df0dd6 0x13ee31a84fa865b 0x282e37b85011495 0x15fc2cf84b11191) (w 0x11dc1cc8a0b0aa2 0x8ec27981629417 0x247c311859f0b46 0x275429783c50aa2)) (q (w 0xe7c1cd8a0b0dde 0x1b7c375887708ee 0xcb437886f50d72 0xb4410682f48a5f) (w 0x4cc36e864d0d2e 0x282e096813f027a 0x255e293893b12ad 0x13a42808a430ddd))))))) (q (q (q (q (q (q (w 0x28c251fc6b90dbe 0x255c3394a318632 0xe641d2864d02a6 0x28c41b2812d08fa) (w 0xca41908605147e 0x1b941e384050806 0x1bd429686df0dd6 0x1a5c2278451089a)) (q (w 0x14bc22986f708aa 0xcb643b832d0de2 0xf421b2c3171379 0x14be4908941010e) (w 0x19361a383430a45 0x255e293834d0a49 0x1b842448365148d 0x28c6106852886cb))) (q (q (w 0x112251fc4891369 0x7449285b5007e 0x18ac2438407094a 0x11dc1cd86231082) (w 0xc9c4df83c10792 0x28fc521c6ed1483 0x140402583190666 0x1ae436f86eb09a6)) (q (w 0x2954378832d0de6 0x21dc37289bf077e 0xca400b8406947f 0xe7c1cd8937148b) (w 0x112426d8477008a 0x13a451f86ef06b6 0x1b944df86b90dd6 0x12243764a3f90ee)))) (q (q (q (w 0xc5c19989bd1482 0x1bac37084d30c06 0xefc37986b90dbe 0xfc2da4a41937e) (w 0xe6c4208a45148f 0xd6c2248477073e 0xf0451f8a410dde 0x1bac37289bf0792)) (q (w 0x21dc19686b90dbe 0x29063fb86ee947f 0x1582524c48909c1 0x12b2525c585047e) (w 0x292c2bf4a5182fa 0x100c21d87ee9497 0x12144f08a4094ab 0x188c31586f30dda))) (q (q (w 0x12c419386df0dd6 0xc84187863d1496 0x1b7c3758a55063e 0x2786227845308a2) (w 0x188c199891b1391 0x135c23f84850c56 0x13a428086ef06b6 0x113c22886df0dd6)) (q (w 0x1bb437984530dee 0x21dc37289e10de2 0x246e37a832d147e 0x131444f864d14a1) (w 0x153c2b48583063a 0x246c2d989c105a2 0x115434b844d0dc2 0x114c37b86f3134e))))) (q (q (q (q (w 0x1b944f086f10dda 0x1bd41968a3f10ee 0x140426d86ee913f 0xab44e7491b89d2) (w 0x10448d85b30a42 0x29141cb839f126e 0xc9c201843b087a 0x1b944f086f1113e)) (q (w 0x113437a86b90dd6 0x28fc22986f708a2 0xbca196c877065a 0xdb41cb46f58296) (w 0x5c2df436d86e2 0xf4a43bc3970086 0x227e20184070106 0x20c1e988770c31))) (q (q (w 0xbd21e9c403080e 0x187c232461982ae 0xb4437a461f8bfe 0x55c10682f69237) (w 0xe5c02183629393 0x14741bb89ba86c7 0x170431949bb8a2e 0x27861df8a02939f)) (q (w 0x12aa196c32d0dcd 0xaa21a3c4af068e 0x233c40f4a03859a 0x29241be89bc919f) (w 0x8c41554a3f8912 0xd2c1a7881e9483 0x3f607e82a894b3 0x24c12e4a5b8372)))) (q (q (q (w 0x297e274852a94bb 0x168a530c3bf0805 0x276c1534a638af6 0x29962ee848493b7) (w 0x1ba2533c50d09c1 0xca4492432d865a 0x26f4261848c94d3 0x96a4dec501103e)) (q (w 0x22bc1734a6b844e 0x17043204a6d8b06 0x29c613182e694df 0x2804539c39908f5) (w 0x29d61d1847a9403 0x98253bc6310979 0x2fc0c382618466 0x29ee205859294f3))) (q (q (w 0xb9c23c8a7d84c6 0x2a0613182ea94ff 0x2a0e22d840d08ed 0x2a162548345004d) (w 0x2a1e218842f0639 0x1fca544c28b05ed 0x16523f9c3f10706 0x1304545c5250326)) (q (w 0xa342ca4a8d8a02 0x26ec548c4b1151f 0xf7c20b84130ce6 0x1b7c375847b08fa) (w 0xa2c2ca4a938b32 0x2a5e0c98956952b 0x8c254cc2b505cd 0x2a6e15282a90126)))))) (q (q (q (q (q (w 0x17962dd85e50361 0xca41d188770811 0x2144ad89250de2 0x120c29b853d0a9e) (w 0x18141e386b90932 0x1bac1ab86230c56 0x12c4251495b8dbe 0x24942a7801d0b1e)) (q (w 0x1024274807f0b3e 0x1bb4246832709c2 0x24841aa844712b6 0xf1c51d8413081a) (w 0x1bcc19686b90dd6 0x1b9c37b845309a6 0x284254ec6e50dd2 0x12c4315858f0906))) (q (q (w 0x295419089bb0c46 0x11442278a9308e2 0x166426986df0dd6 0x1bc41d183c70932) (w 0x10344ad49bb951a 0x28ec22384430826 0x1b9c19683c71376 0x2a7437484d30de6)) (q (w 0x13244c8495b8dca 0x14ec2a788fe9377 0x104c30288770102 0xc9c201840908de) (w 0x1ae436f86eb078e 0x2a2a508c44f08a2 0x38a545c501099a 0x28443724a8d8062)))) (q (q (q (w 0x1bcc373832d0dd2 0x207a508c95b0dda 0xe8c25186f10962 0x249443b801d0732) (w 0x103403f83570c0a 0x111c22184090826 0x1bac1e383271476 0x1bcc37386b90dbe)) (q (w 0x256c3768a110dca 0x138a4adc6e9153a 0x287c3794a1188fe 0x1b9c2298a1f8dde) (w 0x2a4e4ad86e90dee 0x181401f80ef0b7d 0x6c1e383210896 0x113c29086db0dca))) (q (q (w 0x1bcc35c86df0dd6 0xf1c19b83cc953b 0x13b454e89d51356 0xe8c3f7851709d2) (w 0x1b7c24c84c10de2 0x1ba41ad832d0d72 0x256c37784b11526 0x1b921e6c6f30dce)) (q (w 0x1bb4240849f064e 0x256c37786f3079a 0x25a436e43cd8962 0x1b64142827f0ce6) (w 0x98c29c82910436 0x1b6c2c785950a9e 0x135c26e84e90a42 0x1bcc4cb86ed0902))))) (q (q (q (q (w 0x1bbc1ad86e1091e 0x2a4c37486e712b6 0x287a13fc3cd065a 0x9fe13f86e712b6) (w 0x102c3798a3b0dc9 0xf36373845304fe 0xcb2290c2b10b75 0x207c37846db8992)) (q (w 0x24524adc3990746 0x12b412f8a1f804a 0x1b6c13f828302fa 0x123c5424a93865a) (w 0x2a7e073812a953b 0x2a8e0968aa1813e 0x2a9623e84050896 0xab41688a350639))) (q (q (w 0x296428085b3121e 0x115434b844d0dc2 0x28d605589248d2f 0x1014553c3290642) (w 0x1a5c3788aa514aa 0x1b941e38a3b089e 0x1b9c35c86eb12b6 0x1bdc13f840b0de6)) (q (w 0x2a4c36c86db079a 0x9fc37086db153a 0xf1c4b843cd8dd2 0xf3437686e50d2f) (w 0x9fc37986e70816 0x1b842448a8484ff 0x256e1cc8526879b 0x131c0258a3f1329)))) (q (q (q (w 0x2ec4f9404b8dc2 0x28ee11382a693e7 0x25041cf839b13bd 0x1bbc1ad8477148a) (w 0x1bac1a7860313bf 0x26fc1df827f0d72 0x102c37484530dca 0xf341998a429527)) (q (w 0x1b7c37584d30c06 0xefc13f852d0d72 0x290e20586e9137e 0x1b944df8a9313be) (w 0x1ba435c86eb08a6 0xe8c50e49bf8816 0xc9c530854493bf 0x1b9a530c6ed0916))) (q (q (w 0x11e24dfc6f7137e 0xefc4b84a938266 0xd3c02586030dda 0x290a025c6e50816) (w 0xc9c20586e914aa 0x26fc02583cd0dda 0xf36372827f065a 0xf3422688b10de1)) (q (w 0xcb42b2804b1486 0x1b9c372827f137e 0x26ac51c86f08097 0xcb42b2840b0dd2) (w 0x1b721e6c27f137e 0xa2451b82ad129e 0xf3422689a70b62 0x1ba436d859104c6))))))))) (q (q (q (q (q (q (q (q (w 0x26fc19685650816 0x23244d943cd84fe 0x26ac1df83990de2 0x102c37489d508ee) (w 0x9fc4df832d0aca 0x253e36d804b0dde 0x19cc36e8a0b05cd 0xa3414482ad0a12)) (q (w 0x253c22689c10b62 0x1b6c1e6859104c6 0x26fc19685650dd2 0x1b94530804b04fe) (w 0xcb42b2840b0dc2 0x1b9c025827f137e 0x167c1cc88c88097 0xd921e6c45308ee))) (q (q (w 0x277c28b86ef09d2 0x12c426086f10746 0x1ba4229827f065a 0x4b417c86dc86cb) (w 0x147423d81e505c2 0x268a17cc2ad0746 0x14fe30183bf0a7e 0x1b6e13f8453152e)) (q (w 0x104c20683570c45 0x18ac1df84030886 0x14b426984870a8a 0x642fd46e188fe) (w 0xf241cf839b007e 0x27544b589410782 0x14fa464c45306b6 0xbe4378453f8996)))) (q (q (q (w 0x167c2d184e90a7e 0x1bbc370854f0b12 0xc9c24f84a31192 0x1bac25883650dda) (w 0xcb413f86b90dbe 0xcb217cc6e908a6 0x286a1b2c04b0b1e 0x19cc14586dd0582)) (q (w 0x26ac5418413082e 0x165436d86f10746 0xcb435c86df0dd6 0x167c27485a30096) (w 0x114c17c83650a9e 0xff44c0453f8dd2 0x167c27483cd0a46 0x84412743cd88a6))) (q (q (w 0x13ac1e686f08b13 0x14fc377835b13aa 0x114c1b2854f0b3e 0x1bdc37282f90dd2) (w 0x159447f42f98dce 0xbe413f804b06cb 0x26c42a3404b865a 0xbe623f827f8a8a)) (q (w 0x16ea196c07f0b79 0x28121e6c4870bba 0x140c18e453f857a 0x1b6e161888c8d73) (w 0x2822370c56b0639 0x288c18e46eb882e 0x165e2a785968ddb 0x1014201801f0655))))) (q (q (q (q (w 0x140452c8a528657 0x18262ed86088ddf 0x882378c1f50b81 0x18fc2af4221846a) (w 0xdf447546f78c46 0x23ae131824e9193 0x1bda4a7ca6f0abd 0x167c1d4824307c2)) (q (w 0x2142da49a38b4a 0x2964487831c934f 0x64c29449b18a02 0x26fe18b8a4e9367) (w 0x24b24e0c14b05e9 0x84429e49df898a 0x2826311863e940b 0x13724d3c03f134d))) (q (q (w 0x132454741af835e 0x288e1cc847c9417 0x170251bc48509b9 0xc6c2844a3984e6) (w 0x161428a82ea9487 0xf1c202451588fa 0x294e1e38402949f 0xa9a52ac2e30b09)) (q (w 0x169c2c74a59902e 0x17b62f682228b4f 0x163a025c04b0dc5 0x1652371c5ad0fe6) (w 0x161c2914a618512 0x15c2547c5070b5a 0x2a762c88a9787e6 0x96c12f80bd0465)))) (q (q (q (w 0x2aa623185a2954b 0x2aae2ae855b1435 0x111a556c8fd0a39 0x12c428e4aaf81da) (w 0x8c04880129563 0x7840c2848a9567 0xb3c34c448b836a 0x2ad622984550e2a)) (q (w 0x1c4a55bc0f51069 0x6d41554ab984ea 0x2af603286d89577 0x77a55fc48909cd) (w 0x3dc55b4ac18342 0x2b0e0dc82aa956f 0xb9a562c27505cd 0x168a563c2730582))) (q (q (w 0x2b2616082e7047e 0x13fa565c1e70b75 0x11544f84acd86e6 0xabc13882e6959f) (w 0x215e1db885695a3 0xba2569c1e702c5 0x154429b4ad58566 0x2b6622a844695af)) (q (w 0x2b6e1f983e90a89 0xaa256ec20503bd 0x122456d4adf836a 0x2b8e2a8857e95c3) (w 0x782572c1bf03c5 0x29bc2b04ae7840a 0x138c1bf836694df 0xc6421c4ae989ce)))))) (q (q (q (q (q (w 0x28245254437886e 0x282614382f68873 0x8ac1534a4b840e 0x47c044812295d7) (w 0x2a141a7831c95db 0xbda570c48915c2 0x5e40ee4aef82a2 0xaa404982a495e3)) (q (w 0x21ee076887a95e7 0x14e257ac16503c5 0x23ec29e4af78436 0x2bee47084ae95f3) (w 0x153257ec08f0025 0x70c4464aff845a 0x29060d98a409603 0x1a0a581c18304bd))) (q (q (w 0x6ac0ec4b05827e 0xacc09a82e8960f 0x2c2e04b80de9613 0x139a586c47f09b9) (w 0xd3c2564b0f8376 0x2c4e1d9865a9623 0x97258ac1690c75 0x986130818d0466)) (q (w 0x11b20b5c16b1119 0x86c29d4b178712 0x23ee0d088fa9633 0x2c6e2a7840b0b1d) (w 0x271a58ec21b049d 0x12444464b1f83de 0x74414c4b218602 0x197a592c24f1647)))) (q (q (q (w 0x12c428c4b2780ca 0x2fc05e88269653 0x1c00680c09657 0x2cbe46284da965b) (w 0x97c12d80bf15f9 0x2cce0b487b09663 0x24e259ac4c10955 0xadc14c49398732)) (q (w 0x2dc4154b378426 0x21d435c4b398166 0x2cee0b288f48d73 0x9fa59ec4cb0a45) (w 0x23fc56d8b3f8aca 0xdfc2734b418aca 0x2b6c13f437f89c6 0x2d161d3851c9687))) (q (q (w 0x1aa2599cb330e0d 0x64c2c84b47858a 0x2d0e5a188fe9693 0x2d2e00383311295) (w 0x2dc0144b4d86ce 0xe8c0f78736969f 0x179a28bc5170a32 0x1d1a0d8c1b10b7a)) (q (w 0x4aa2f3c6690402 0xaa25a8c0b301fe 0xfdc2b74b538202 0x151c1f6857296ab) (w 0x2d5e0c681e08ae7 0x102c06e4b598326 0x1ce420a873c96b7 0x2d7e1a3833096bb))))) (q (q (q (q (w 0x2d863a083270e71 0x1cda5b1c4890955 0x7725b2c739064e 0x12ba5b3c193031a) (w 0xfac1ea4b69863e 0x15ba5b5c5b10a92 0x1e122b6c56d1196 0x1ada465c3a50766)) (q (w 0x20c25b6c45308aa 0x2dbe391810101fe 0x1a0a5b8c18103c1 0x1c725b9c7ab084e) (w 0x115434d4b7580ca 0x115434c4b778e46 0x2dee280852496f3 0x2df62e0862d0909))) (q (q (w 0xa9a5bfc35b072d 0x118c3d64b818462 0x1dea5c1cb6d0d4e 0x2e1e32e8b8580ca) (w 0x16ba469c8d30f0d 0xe1c02f4b898aca 0x36a5c5c07300f2 0x2dc01780e3112e)) (q (w 0xd741ab8936912f 0x2e3e1c48508971b 0x78a5c8c17703c1 0xc403c4b93830a) (w 0x2e5e0da8ae8972b 0x27da5ccc1b509cd 0x2e0c43c49f78a9e 0x2e6e0da8b6690f3)))) (q (q (q (w 0x16c25cec28905ed 0x245a5c7c5af171e 0x7825cfc427027a 0x8c0f04ba1830a) (w 0x182c1c1846c9747 0x6442c84ba587ee 0x15c41f987fa974f 0xc6c1de4ba9974e)) (q (w 0x2eb625985189757 0x15042464baf83de 0x2ece16682f09763 0x2e962d78ba50b65) (w 0x2eca5dac4c10a49 0xa242c84bb78512 0x2eee1ad84489773 0x13625dec3b90639))) (q (q (w 0x13242554bbf8356 0x2f0e22685b29783 0x12924e3c13f138d 0x10743424bc58902) (w 0x105c3dc4bc7882a 0x1a025e4cbc70d22 0x1e6c5e5c78f084e 0x9ec17b4bcd9792)) (q (w 0x150c04a8232979f 0x19fc20b87788a87 0x1ecc20b868a97a3 0x1a3c20b87b697a7) (w 0x2f5e0db81de97ab 0x1ae202ec38d00b9 0x1654441859107e6 0x2f660c881e08d73))))))) (q (q (q (q (q (q (w 0x13344414bdb832e 0x2f7e0fb851a97bb 0x2f8620585951799 0x110a5f1c1790bf1) (w 0x6cc57e4be588de 0x29da5f3c2a70552 0x29de24982fb0642 0xa2e14582cb05e5)) (q (w 0x25ec2c182df0b45 0x231428d4be988a6 0xe8c4d588c5889a 0x2fb628285b297d7) (w 0xba25f7c4550891 0x2fce1598bf18272 0x2fd605980b71069 0xe3402d82d30b65))) (q (q (w 0xc5c18d843497ef 0x123e184848e97f3 0x292a559c3071565 0x2f1c5e54bfb82b2) (w 0x232618288c8978f 0x2fd2145c1550515 0x5845904bcb8172 0x29e60048a789643)) (q (w 0x6c237bc4970ded 0x4e44b341b182ba 0x29de1938a7697eb 0x26f250dc4951435) (w 0x125455549bd8622 0x5ae0ad816a9557 0xd9a4ecc49313b1 0x2ff627084e300a6)))) (q (q (q (w 0x225a520c00d1481 0xc5c4de48978012 0x26f609f8ac4862f 0x2fda245c00b0915) (w 0xf04492438b8716 0x2fde280870e958b 0x1fdc24489530661 0x2ffe24084a092a7)) (q (w 0x30063c583a50cd9 0x300e32583a50d45 0x128a602c17503c1 0xdec1b34c07864e) (w 0x1e2c19387d09813 0x100c21d84769817 0x303e099869c981b 0x30460ef804f0255))) (q (q (w 0x304e32f83a70ef9 0x9fa60ac4550cb9 0x14c0dd4c179232 0x138c60cc4e100a7) (w 0x21340298a489837 0x273e4e784bc80a7 0x2a9260ec3fb0135 0x13042c84c1f8316)) (q (w 0x2cc40c080129843 0x138c1bf850c9847 0x2d7e5af84ae8a1b 0x1e3a52ec0bd14b9) (w 0x1edc612c79f149e 0x1e642a8879c984f 0x1f3419387869853 0x30b611385729857))))) (q (q (q (q (w 0x29ac2b9817d0bf1 0xf1c29b4c2f844e 0x30ce0c58a6a9863 0xbc261ac5d90be9) (w 0x160261bc28903f6 0xc4c5334c398966 0x2ba533c309060a 0xa9261dc5b90b8e)) (q (w 0xe6403b4c3d844e 0x29ac011825c987f 0x1bc43024c41844e 0x31162a785ae9887) (w 0x15ba2b6c56d0b5d 0x290e5c7856d1486 0x311e1a6834b0b29 0x168a624c17d04bd))) (q (q (w 0x312e22389f793ee 0x2bc2515ca9d1455 0xc9c1e94a9d83f6 0x164454b859487a7) (w 0x313e14484c9189b 0x94254ec1b51539 0x2fc4824c518436 0x5d412f4c53817a)) (q (w 0x141c1de4c558502 0x149262bc5250a52 0x128262cc5910b52 0x6ac14c4c5b82d2) (w 0x16442d4892c98bb 0x1642496c98f099a 0x18c425f498f8aca 0x2dd65ba86508c63)))) (q (q (q (w 0x317e3be835b0f3d 0x2c72630c0650ca1 0xa244964c6382d2 0x319e20b8a4e98cb) (w 0x109c23c4c698152 0x31b63db868f18d7 0x191c41884551055 0x191c09b86c298df)) (q (w 0x4dc099864898e3 0x1c4c0b487ce98e7 0x7640208b0098eb 0x2c060a882f48083) (w 0x27ea63bc1b51175 0x160440c84a10a9e 0x31e6593877c93f7 0x95263dc1ef05d1))) (q (q (w 0x31fe03f8c7d8432 0x1aa2640c4c914c1 0x51c39e8b099612 0xf1c58c4c83829e) (w 0x160424e8b1c9633 0x29ee2a78a7a893b 0x1fb646f87ed0e89 0x237e3ec881b0e85)) (q (w 0x1d2642c4eb177d 0xbd2643c077032a 0xc544da4c898402 0x15224dac309060e) (w 0xe9c4734c8b844e 0x323e05b812a991b 0x72c2a8855d0799 0x16821e6c5a30b4a)))))) (q (q (q (q (q (w 0xb9c0b1857b0396 0x117c2388623158e 0xf36211841f079a 0x27922bdc45b0c45) (w 0x11cc47149e58582 0x239c15a8a271923 0x117c22d86049927 0x325e211896c992b)) (q (w 0xb9a2bdc45f0af5 0xcf42bf4c99906e 0x76400c81729937 0xea40e287e88033) (w 0x17020b9c51d0a32 0x7bc17482b1055e 0x327e5ed84aa993b 0x273a650c2690b81))) (q (q (w 0xd1c18e4ca38586 0x16ec2f08018994b 0x641f287f8994f 0x16ec20f85e108f2) (w 0x6ac64e82b10c0a 0x66404827305d2 0x2bda654c1831005 0x11ea655c7991852)) (q (w 0x5c22cec51b0b3a 0x32b600e85bb0bc2 0x9441738b1d055e 0xddc27e4caf8436) (w 0x32c6229847a89fb 0xb2c47184630d49 0x2dc44134cb3855a 0x298e531847896e3)))) (q (q (q (w 0xb9c64b85c1192a 0x298c1734ac7958e 0x32d60bc8bc094c7 0x175c27d4cb78912) (w 0x2206258888089f7 0x2d1265cc1e503bd 0x2f5c5594cbb83ee 0x15242fc81e10256)) (q (w 0x4b4073854f0a8e 0x114c1738c4b0b46 0x206c3c6878f03ca 0x2ace38f8739056a) (w 0x248423b838f093d 0x11fc1df840b0962 0x151c2a485930b22 0x1e3c22985a30a9e))) (q (q (w 0x98c41b878d0ef2 0x1ce415a87931566 0x3d40954ab38e3e 0xf5265fc0b3197b) (w 0x24821f6c54d07da 0xd6c4fbc45313ee 0x32fc1f684890f2a 0x4e43408cc18d4a)) (q (w 0xad4173812d027e 0x330e3c6878f0ef2 0xad45008a750f2d 0x4e46604a0188a6) (w 0x9ac3408a01025a 0x1de43c78cc3106e 0xad43818ab30f1a 0x32e2500c71f0e72))))) (q (q (q (q (w 0x2ace4e58a270342 0x22ea660c3a508f5 0x86c4e58cc38342 0x1e6439c871f0e06) (w 0x27c0b28254998b 0x3312663c12b03c6 0x29ec2d14a019402 0x33262298c4a998b)) (q (w 0x7820aac1551411 0xf9c37b4ccb82f2 0x42c2d183730676 0x118c23c85a508f6) (w 0x1bde0fd815487cf 0x11ea666cb5905ed 0x1e3c1d98ccf88c6 0x1e3c5e6847c99a3))) (q (q (w 0x33565e6858299a7 0x11e266bc1fb1401 0xe946694cd9979a 0xe943bc4cdb8f1e) (w 0x196c352846308f6 0x33760a8814b0f1e 0x337e5008cd7199a 0x337c66b812d1999)) (q (w 0x279c18e4a019402 0x24c41db83b9150e 0x333656483e693cf 0x280439c82111565) (w 0x6846634ab38e3e 0xad414d89cb01ce 0x280410887030e3e 0x2ace559812d0e72)))) (q (q (q (w 0xbd230cc2010c31 0x335e16b8cc783f6 0x8b404780930255 0x2acc500814b19bf) (w 0x335c66e8ab299c3 0x2ace6708ab30b32 0x2804559812d19bd 0x2ace2628b7a9403)) (q (w 0x263a66bc54f111d 0x310a66ec28d17b2 0xa4c1284cdf8752 0x338e22a8aae99c3) (w 0x245a1eec3dd0ac5 0x1e5c2ca865b0816 0x1e3c0ff819703fa 0x339e266852499cb))) (q (q (w 0x3142674c45108f5 0xac410d8819195a 0x1e6c41b849d055e 0x14e439c86c70f22) (w 0x32b638187990436 0x1334675ca870b29 0x1d4c676c28d0a0e 0x4840a9805c99df)) (q (w 0x34049808b023a 0x16cc2a0854315fe 0x20da02ec22f0b62 0xba417381e519ba) (w 0x1e6439c8a010f3a 0x48638f87030436 0x1a04117c26b05cd 0x48639c87030242)))))))) (q (q (q (q (q (q (q (w 0x27fc2a1cac10531 0x48609087390e3e 0xa6a4ffc1410f1d 0x4fc3c74cf181ce) (w 0x7f432d4cf38d02 0x94a67bc9ff19eb 0x337441b829d1542 0x7840b281df0342)) (q (w 0x1ce40908cf7025a 0x1c7c3818a010f3a 0x33e639c812119e6 0x33e43cc821b0a85) (w 0x1c0c38f812119ee 0x98c67241218e72 0x794453879b05d6 0x33a22a1c7390e06))) (q (q (w 0x17043028ce58736 0x20dc2c18423083e 0x1e443a88cdd0f36 0x1ce415782b10d8e) (w 0x153c3c7878d0e3e 0x48415685430b62 0x150e500879d0ef2 0x146c24d82dd195d)) (q (w 0xe8c4b1843b072e 0x14e429d879714ea 0x1e64656821b19de 0x1e3c2a784e90a86) (w 0x1e343bc85b10b66 0x73c38186c70f22 0xac41568a010f3a 0x126e39c871f0242)))) (q (q (q (w 0x9ac2a1c1e505d5 0x33543cd4cad8d02 0x1e742d8854f0aca 0x3c414f4caf9402) (w 0x7743c681a119bb 0x2c740b285bb0b6a 0x1d4412880a1014a 0x86c13586c70f22)) (q (w 0x9ac6568caf0f32 0xab4381849b0d02 0x1ce409082af0562 0x137c5f1449b8e3e) (w 0x2c743cc4cad87da 0x7840ef8165195a 0x1c0c02e8cbf0b66 0x33cc38f8a010f3a))) (q (q (w 0x126c09682df19ee 0x48639c8121055a 0x1a9224dc3b30a35 0x4e43c74cad95aa) (w 0x33a62b285b0995f 0x1ce409c82b31931 0x33ce45e879899df 0x33ca67bc12105a5)) (q (w 0x1e3c6778cf719d2 0x48435282b31226 0x28043ce87030e3e 0x27fc17541218e72) (w 0x136a679c1e519ea 0xd6c40c8449052e 0x14040f0879502ca 0x33d638f895709d2))))) (q (q (q (q (w 0x594089897504a5 0x196c01981e100e6 0x2f3423d814713fe 0x33d43cb89ab0746) (w 0x11343a9860b19e6 0x1a92089c79b0f1e 0x1c0c41b811319de 0x48439c8a010f3a)) (q (w 0x1c7c3c6878f0ef2 0x33be274851a8227 0x7f432d89ff08f5 0x11340ff87970746) (w 0x21d42d3895699e7 0xa3462345a78996 0x196c340803300f2 0x11ec09689ff027e))) (q (q (w 0x182c2d387970746 0x275a4ffc44d0ea6 0x9941f183750392 0x42c086847b08f2) (w 0xacc09c82e705d2 0x33cc4ff86a51226 0x11343bc878f0226 0x1e443a887390242)) (q (w 0x1e74381871f0d8e 0xe64669410d9402 0x4b40f081910a52 0x53c0868b5905ee) (w 0x44e0868b5905ee 0x26aa090c14f1411 0x1e5c0908455179a 0x1e3c16881130d4a)))) (q (q (q (w 0x28043ce810d03f6 0x3352089c78d0ef2 0x16c40a788c10a9e 0x1e6c381811305ea) (w 0x28043ce810d03f6 0x1a045e68a928227 0x113416886a50242 0x336c32d41c98f1e)) (q (w 0xbd4580812d029e 0x44c0fd87790392 0x44e500879d021a 0x11ea0e4c9170f1d) (w 0x115423d43758766 0x1e4c0b6825487c7 0x6842df8af1014a 0x22f414c80eb01d2))) (q (q (w 0x177c30287990436 0x102c212842108c2 0x1e443a8847d08f6 0x1a0432d83b30d8e) (w 0x484144812d02a2 0xab416886a5173a 0x1e3c61b8c650f2e 0x43408981fb0e06)) (q (w 0x29638f8a010f3a 0x1e5c42a86b91769 0x289a086c7930ea6 0x13a42db411383de) (w 0x2c22dbc84d1686 0x2b2c2e289d7802e 0x93c12982130432 0xedc5fe49ff82d2)))))) (q (q (q (q (q (w 0x114c2d284e90a4e 0x247a500c4890f1a 0x28043cc8cab079a 0x1b1c3c8875109a6) (w 0x206c0f2878f056a 0x1e321e6c7930f3a 0x17742428779127a 0x272c59b821b1596)) (q (w 0x196c1e687950356 0x1e3c4b489ff03da 0x1e5c3c886c7056a 0x20dc3ce881b03de) (w 0x29437287390f36 0x12fa1e6c71f0e06 0x1e34250897b0682 0x28062ba852d090e))) (q (q (w 0x86c549c1d31395 0x17743198a010f32 0x79c1328acb0b82 0x1b1c3c88a2705ce) (w 0xa6a500c169056a 0x16d43c6821901de 0x6a40d180690b76 0x1d4440d81d904ca)) (q (w 0x5a415a86c70f22 0x335417189fe99ab 0x33563638791027e 0x335451381ef1401) (w 0x28063c984d30ef2 0xfc2da80690ef1 0x2cdc14e82191596 0x1e540d581d91396)))) (q (q (q (w 0x1b1c3c887511402 0x28063c98169056a 0x12842528339097d 0x86463f829a99ab) (w 0x7bc131810c98ff 0xad451382e703ca 0xedc4b04cdb8f3a 0x21542ca8a870a06)) (q (w 0x33ce24c87530f2e 0xce423b845306c5 0x17044e7840b0c1e 0x12c427b84f50b2a) (w 0x33cc1d1851d0a36 0x1e4440d826304ca 0x134c24c85750d8e 0x7bc146810c8673))) (q (q (w 0x1a043bc833903ca 0x336c0a0865b027e 0x4363ce8a010932 0x206c19cc24703b1) (w 0x13a45df4cdb9396 0x1e5c2ee8bb5090a 0x336c0f281ef1596 0x6ac4e58b370436)) (q (w 0x1b1c3c8810d0f2a 0xf343ce8a010932 0x1b94381871f0f1e 0x2bda086c739014a) (w 0x12242db43cd8a9e 0x2806106865a8b6f 0x222a57bc4870941 0x33d60d181a902ce))))) (q (q (q (q (w 0x1a9467bcbcd12cd 0x4b40a5814f19f3 0x108c23b4cfb8f1e 0x27dc1c8892519fb) (w 0xa642d182110ab6 0xaec2dd4cff88a6 0x1a407785b519fe 0x1d4401f87790f1a)) (q (w 0x1e3c59b86c70f22 0x3406021888a99ff 0x7643c681671282 0xab415d82f503ca) (w 0x1d4467f829f053a 0x33fe3c786c70f22 0xd5430983d10885 0x156c2ae84e50b76))) (q (q (w 0x3bc2d285a309d2 0x1e4414a878d08a6 0x6843c7852d0d8e 0xf460d587950346) (w 0x332614d82111991 0xab414888eb05e5 0x23ae0eb878d1992 0x1c0c67d8cff07a2)) (q (w 0x43438f80a50dca 0xf463cd879d0f1e 0x52c35282bd1551 0x59c0584aa98f1e) (w 0x98c2e281d904a2 0xbd417985bb03ca 0x2cdc14c82ad0576 0x33ee229878c9993)))) (q (q (q (w 0x332414a8cff9142 0x1e3c3638791010e 0x12742414cc98436 0xbcc2dd82630bba) (w 0x6ac0d182ad056e 0x224c664829f117a 0x86c5548cab0a76 0x1e6c1e887991852)) (q (w 0x1b9438186c70f22 0x1e3c086871f014a 0x52c48943d18f3a 0x6c0e5888a893b) (w 0x11fc0b484a503b2 0x13a45248b430f26 0x168c2d283550a9e 0x1d4422980f113ee))) (q (q (w 0x84438186c70f22 0x2e72554c78d0532 0x238c3cb8cab8412 0x2aa43ca878d08a6) (w 0xfc03f888c9553 0x98c0ec825102ce 0xa4c17a82f303ca 0x2cdc55482ad0576)) (q (w 0x1c0c36387910ea2 0x33264ba82549553 0x1e542db879302d2 0x6840d58295052e) (w 0x1c0c073849d1552 0xa241794aa98f1e 0xaf4352814b1a07 0x341e14e8d05855a))))))) (q (q (q (q (q (q (w 0xf9c14d82390b45 0x52c35282bd08c6 0x341c4758751025a 0x1e3c38f87031552) (w 0x14b41e885750f3a 0xf9e05286e5021a 0x169414c81a31429 0x11ec21284210756)) (q (w 0x1d442698cd108f2 0x1a043c784630f22 0x52c0a7865b0d4a 0x31743ca812d02a2) (w 0x33240b3888c91d7 0xa640d185a30ab2 0x1e3422980f101de 0x86c36387910ea2))) (q (q (w 0x1e6410d88eb01ce 0x13a45da48eb8f1e 0x86c475829a9553 0xf441f38d050f32) (w 0x29437287030e3e 0x1292086c10d0f3a 0x6e316801b090e 0x1de21e8c04309b9)) (q (w 0x27fc17243e780ca 0x1e443cd8837137a 0x1c0c39c878f0d8e 0xb944b489fe91d7) (w 0x128423f8b409a0b 0x5a42b285910962 0x5c2de4d078e06 0x6a40d18d0982c6)))) (q (q (q (w 0x1e6410d829904aa 0x341413182651a0e 0x1b1c3c8875118fe 0x23ac38181690f1e) (w 0x43405286e50e3e 0x172c4eb48eb8e72 0x94c0f3821302c6 0x31fc4de82e51032)) (q (w 0x1c0c38f86c70f22 0x275e3c780a50dca 0x222c682c0f10f19 0x79c0e88299053a) (w 0x1b1c3c8875105ca 0x1b9438181670e3e 0x7441724d0b814a 0x20dc68589d69a1b))) (q (q (w 0x1e5a4ebc7390f36 0x13a40f281ef176a 0x1e540d584d903b2 0x343e5a0847f0912) (w 0x1e4a688c5070639 0x14144264d0f9a1e 0x31740d08a870f2a 0x91c14c85df0d02)) (q (w 0x1d4c685826304d6 0x4343c98d0f0e06 0x342e38f80a50dca 0xf7629c83dd0a79) (w 0x17042ee86410906 0x344e1328d0f8b76 0x68c6898d0d049d 0x1e6410d8c5d0532))))) (q (q (q (q (w 0x1c7c36387911a16 0x166405286e50e06 0x2d02685c575021a 0x342c4eb4d0d8912) (w 0x1582475c73911d6 0x109c449898907ca 0x7642e0864113fe 0x5a440c8b1d0522)) (q (w 0x1de24ebc2af0562 0x94c00b888b00ce 0x1b1c3c887511032 0x335c25549ff8562) (w 0x1e5266bc4890a8e 0xa444458cd707a2 0xac43c887510422 0x1745e64d0b8d8e))) (q (q (w 0xd1c258860b0b0a 0x1d4c2448cd70956 0x23ac15986a5055a 0x20dc3cd87390e3e) (w 0x11c196405d821a 0x1e540d584dd053e 0x1214685825100ba 0x59c0b185bb0bba)) (q (w 0xac429689ff02ca 0x20dc4eb8793055e 0x1e3c39c88eb0f36 0x294372810d0b32) (w 0x1e44363871f0e06 0x6a466e405d8ea2 0x154c04183cf0b7a 0xcb630b85390a7a)))) (q (q (q (w 0x334c58f8acd09b5 0x16f4061813f008e 0x6ac14f807f0162 0x177431c832d0906) (w 0x58c2dd85c10b96 0x86c1288b1d02ce 0x1d444eb805d0f32 0x1b9438186c70f22)) (q (w 0x1e3c0868599014a 0x1c7c47582af0562 0x11e41b879b0e72 0x7bc54389c70d01) (w 0x140425887970b1e 0x9fc23f85f90942 0x2e24674846708d2 0x12643c787530aca))) (q (q (w 0xf94223405d82d2 0x20c29d85630f1a 0x6a414a80170b7a 0x58c2e081d90c82) (w 0x86c58e825505ba 0x1d440b4805d0f32 0xab42cc86c70f22 0xacc35282af0562)) (q (w 0x2efc3ca405d8aea 0x119c13f847f0912 0x15945c48ce909d2 0x2c1c689432d8f26) (w 0x86c158824f05ba 0x16f4077878c879f 0x120c0d5829f1a0a 0x17042ee864107ba)))))) (q (q (q (w 0xf3c0b381630b76 0x17419687990436 0x166436387910ea2 0x1a9415782b1055a) (w 0x23ac02385750566 0x1b94381871f0e72 0x196a023c10d014a 0x222c0f4812b02a2)) (q (w 0x1e443a8809f002e 0x17601f80e70d8e 0x94c13781210d01 0x7640f2805d03d3) (w 0x6a02ec169053a 0x222c00b82531942 0x1d4402e81a90346 0x6e0b486c70f22))) (q (q (w 0x39c04f849d0255 0x7640f281e900bb 0x34220f4c1ab053a 0x9540d481a304d2) (w 0x1e443a88299049e 0x6a1e7c1690d8e 0x31fc0f483cf0436 0x794090401b82d2)) (w 0x3cf83b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(12,741812408192726993117202841955650102755032391075051618336),(13,477881428970616750385027014703),(19,1044962122311205058),(26,954875284208885897),(32,16616688737389692021116073640659664902),(35,105565600006230),(37,1425454),(40,463919145969901590),(41,8966180598543021457582),(46,869242011042144279),(82,102266796630102),(126,846779545692643467),(134,138550948839510),(136,14832328853),(137,4612194960923368480800),(144,12953452697),(170,106114684526745),(177,1819509228529090594),(181,2089335797133173826439968242941962),(183,1324087980348203014),(184,1324114368627269638),(185,901257829469606493030952861739),(191,544997684231815238),(210,264949393987766175309473398790),(215,481939041164943371),(216,163425616307353245215308726278),(228,508955142176112657),(244,3914804667336218238768770479153190),(272,34458075464566542386429970),(273,11289920815357093109778),(279,292766964819165209),(286,2028448957264014187374391117234197),(304,1089973376687194258),(319,134156727894228),(325,1121502422637977753),(380,134156727779427),(391,14794739153262386675778),(395,9335142504913780211913),(405,98531217830747915955060808),(406,5132066197312616961117213856063535),(407,15436677319),(408,13423403142),(412,2103176550423162380330),(419,127008761258150),(432,12175328513094859710474),(433,99740291233318485568880710),(434,139104933011672),(435,13691871370),(438,51132592922694),(442,508960090381090833),(447,129207784546474),(453,9334975844786243772557),(486,1103445137201520695),(487,869278843876491302),(488,58830449098763),(489,18943588250980033960444703679491620898),(490,14228807826),(494,112434676557185976996626482),(497,436899197002973213),(499,5771747345),(502,133605830836370),(539,16644776088),(540,20605488388510002600252167781001789506),(577,194620672491619),(578,194621209362531),(579,194621209395299),(581,8375664079363223412871),(582,16242229475),(583,16242262243),(589,508966138030718993),(605,1621357445551800392),(606,1621361843598311496),(607,1621361844068098120),(636,13429788193594314407980),(637,277331515939669825596508438562),(638,2515288693821595332952751874785324),(639,13429788193594314162220),(646,1135039063265132714),(650,36574175444400737622622240),(651,7084058690442968703023),(656,117269494144201286700400674),(663,836885249695074570996701364298),(671,563013181447299101),(673,97311141593120),(687,13724918087124272185396),(688,13724936101522781667380),(689,13724936103172250435636),(694,1139547061408858300),(697,1135043461848514738),(701,122408351372412926619615298),(708,98410049232934),(715,1121523865061097589),(718,37783101264010968482316320),(723,9335174030110232223920),(730,14351864145614343323654),(731,75264598447103406402150460),(732,14499438098204019736582),(733,1747451634491162658),(734,14942159955973048975366),(735,15089733908562725388294),(736,1842027226665943074),(738,3186967),(741,3318039),(743,3350811),(744,3318049),(745,3350817),(746,1769969632628015138),(747,1787984031137497122),(748,1805998429646979106),(749,14499591248083033849922),(750,3187043),(751,1139547611231617208),(752,3186983),(753,3350823),(754,247605539200129040543652265994),(755,8929021365024385925136),(757,3350833),(758,14352080331592878678034),(759,11326598117525976858630),(763,3350845),(764,15705358563),(765,2028448957264014187361744988487686),(766,3187015),(767,14647165200672710262850),(768,3252579),(769,8966176081197418266670),(770,15052993570294320398402),(771,3285347),(772,12064621030353373036610),(773,1139532215182966941),(774,3187019),(777,3187027),(779,3318099),(780,869298093920854161),(783,2515266406971510306941989988876316),(784,3318109),(785,14942313105852063088706),(786,124804368777350),(787,80273610948643),(788,80273610948709),(792,297139463225707137219013705794),(797,1035908187906162790),(801,1089951383434608754),(802,1080944184179867760),(803,702641815480746012),(806,132506990485703),(843,4243215057748501389391),(848,1053922586415644778),(860,623997044324500793411344203952),(865,657604719695413264),(877,20771215838527408162140296918876635142),(880,9335174032308114620610),(881,76473745668182069678317762),(885,436896998114123801),(886,626472924366164548418442690754),(887,1139547061341741273),(888,123616834470152191827386402),(890,106115490054301),(891,106114617417881),(943,122408203798455938494070850),(1011,783705507583754289),(1012,13429788191944845393964),(1013,864786793550454801),(1014,8855301942176215605295),(1015,508960089509019718),(1016,1117024657036886086),(1017,121510599205058),(1018,1117019159009239136),(1019,1094503917638443206),(1020,544999334170386520),(1021,136903694680231),(1022,247613398103517356856889933858),(1023,12282380438),(1024,119311240405195),(1025,129205167055014),(1026,307042076882518952194087419938),(1027,103366643630123),(1028,508942495779250208),(1029,1080949679992873053),(1030,121502545084448),(1031,6752310054181652938822),(1032,544988887064903712),(1033,88518807003216),(1034,36574175444396339576045600),(1035,8965991420966902775942),(1036,544971292731129894),(1037,562985691509096496),(1038,563016481123033141),(1039,1139543212648366288),(1040,1044962122311065775),(1041,1139547611231568050),(1042,851266649557827642),(1043,80273610948694),(1044,132504104665248),(1045,80273610948698),(1046,1134987379708313724),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1050,819735405792378934),(1051,1116998272918667321),(1052,1040432131183337622),(1053,136351656386614),(1054,1116998272918749241),(1055,1121496924475826326),(1056,14315123807345938333762),(1057,103366643826827),(1058,136347227299896),(1059,102814740168794),(1060,1058448728581857446),(1061,1139547611231699122),(1062,1094504467595583658),(1063,127005875372207),(1064,9298280537558256320614),(1065,1139547611231748312),(1066,1121524407836917846),(1067,1139543210634641553),(1068,1044962120432017583),(1069,127005875364010),(1070,1089997560506671187),(1071,1134992872366907451),(1072,562985690770702365),(1073,8929061886975671803965),(1074,15503745190),(1075,80273610948686),(1076,1053905541636317280),(1077,102816149790859),(1078,132505111232679),(1079,12953444518),(1080,12953510063),(1081,842274297670213779),(1082,132505715417264),(1083,1012659133566734209357168435218),(1084,16912711773),(1085,4612167953619255418909),(1086,292764765259038737),(1087,6494024117452704669832),(1088,132502963200105),(1089,1135039612953886896),(1090,1135039612953501872),(1091,1035927975893524519),(1092,103366642786347),(1093,2028404386284037923462672724082694),(1094,247607957051759257103510880262),(1095,128101225758776),(1096,544998782736703544),(1097,544999333096251417),(1098,103912238383212),(1099,828750302836629639),(1100,1116976274834137143),(1101,9298028310144627376284),(1102,9150422825756194070571),(1103,102158438020457321854566470),(1104,563016481593065532),(1105,463924642386993199),(1106,1116981224716836919),(1107,544971292731113504),(1108,1139543212648317098),(1109,1080916691489529873),(1110,129205167063215),(1111,139102985822269),(1112,1139544862318485724),(1113,1116999922856960055),(1114,136355885498585),(1115,139102986403957),(1116,139100838338653),(1117,1433770),(1118,517946946456313882),(1119,486447588594638895),(1120,1116981224045748279),(1121,11745411217),(1122,9334899240155627520048),(1123,1085497268072218825),(1124,121510599155912),(1125,131947905556497),(1126,134698295296056),(1127,76473450479729091858415686),(1128,684599925757370391),(1129,1135040155125456974),(1130,128101225529400),(1131,8892267489015641079864),(1132,1139547609688088764),(1133,8560226104488653357120),(1134,1080959577744744497),(1135,76170960576697540607934512),(1136,91812979466262),(1137,563012083009683516),(1138,9150449786876590481433),(1139,563012083009585200),(1140,7084252354570109820987),(1142,96768768565387),(1143,105557411618833),(1144,16175169744),(1145,1103501219409182857),(1146,100616455241779),(1147,9298280542513307254996),(1148,544999332425170969),(1149,102814672379947),(1150,136903694680169),(1151,16712106200),(1152,136903694680241),(1153,129204361674891),(1154,684627416971264024),(1155,12953551008),(1156,134156727500899),(1157,1094477526070509718),(1158,1094477526070542490),(1159,139104060383445),(1160,1035875196986581031),(1161,85767678812187),(1162,14564253830),(1163,508960090112655377),(1164,133605831188693),(1165,139101174431901),(1166,1094498968359362743),(1167,563016481593032760),(1168,563003285842837578),(1169,517964540790104090),(1170,2028466290842674116885172300431366),(1171,127007620407462),(1172,562985691307573277),(1173,100063276326966),(1174,1139547611097211064),(1175,563012083009732682),(1176,1121528813870252208),(1177,869298094524833945),(1178,414381198933614618),(1179,2028466291749516060052333485178886),(1180,132502963167313),(1181,72845455022300008735309849),(1182,481939042305957930),(1183,4464621029226963206169),(1184,563003285842771994),(1185,4612172457769041272865),(1186,508966138433773641),(1187,98410049232918),(1188,128108608635078),(1189,15503999174),(1190,133606435250374),(1191,297140974715023048830643175458),(1192,436896997308817433),(1193,1094503917638443208),(1194,84672664223889),(1195,132506990485680),(1196,106115422896285),(1197,132506990280785),(1198,132506655146167),(1199,73450914385104509913620614),(1200,1121528814205984976),(1201,508966138500882511),(1202,436899197539844125),(1203,563003285641101341),(1204,436884902009831449),(1205,3948067152569081397327),(1206,436897547668758560),(1207,106115221422225),(1208,463919145969926223),(1209,121502545149984),(1210,10738679831),(1211,127005875183766),(1212,12282175623),(1213,563003285842886688),(1214,869297544769020057),(1215,1010189298781407367250928271426),(1216,114904267309126),(1217,29319808788901229815406618),(1218,1139516820946133145),(1219,544983387359035417),(1220,436899747295928345),(1221,1121530462130856089),(1222,562999985160208413),(1223,1139547611231748280),(1224,136904768684215),(1225,508966138030972976),(1226,1139547611231781084),(1227,136904701657304),(1228,119303521927248),(1229,100617193570454),(1230,1040441478105342051),(1231,127558852821175),(1232,136904701657271),(1233,1393959929388077116453983849704481997908934722),(1234,1085494518957539522),(1235,14351864154961266040838),(1236,9335115460773275992221),(1237,508960090381549647),(1238,4464621029227030569039),(1239,134698563764284),(1240,9335137998014409965762),(1241,132506722107577),(1242,138555110088899),(1243,1085497266327126161),(1244,4169428084752130891850),(1245,136904701575351),(1246,544988885588344857),(1247,16644776141),(1248,106115489988765),(1249,130307362480202),(1250,129758143471691),(1251,436884901674221593),(1252,1085473625417687185),(1253,562985691509047338),(1254,101167352135815),(1255,297137347494842340577020051490),(1256,116560246309013),(1257,292766415130460189),(1258,481935743771099215),(1260,2454431560583041301546289728946210),(1261,8633923006042299809963),(1262,8633918497494601515146),(1263,132506990731457),(1264,133605830336595),(1265,103366643826845),(1266,15089999657227778498594),(1267,616567590700032047328494035089),(1268,16617114724944771795730637837180223498),(1269,124806851911818),(1270,20106865608529699711243525526577840162),(1271,134156726853715),(1272,436899747295928349),(1273,1040432681274515591),(1274,282281160218219458583758716934),(1275,73448811145482248806547516),(1276,85218258731082),(1277,601675432936124829964601581606),(1278,133603012305043),(1280,1085473624947343376),(1281,1139516821147566234),(1282,98414009008210),(1283,106115489988665),(1284,106114684551321),(1285,136904701575321),(1286,544999332492271641),(1287,16617195862012337906097615151594356742),(1288,129758144053347),(1289,134705409056850),(1290,2271899778577775247328590166507564),(1291,1765472633627656264),(1292,277330306866276256178634063906),(1293,309519165997517732023196090402),(1294,563012083009781840),(1295,14564253847),(1296,9335151511563212128460),(1297,114905475383328),(1298,136903694680181),(1299,562985691509030944),(1300,468430992672743503),(1301,76171514204269011489194167),(1302,103366642786331),(1303,4280162584141565976599),(1304,1085495067505336465),(1305,563013732679901276),(1306,136128068501605072126751667837006543773702),(1307,13060808273374600577066),(1308,123617129618057371515715618),(1309,1094478076094898330),(1310,132506990739537),(1311,8966180598543021744322),(1312,8929066404873044705419),(1313,9335169527061636006076),(1314,48384350740487),(1315,14351864145614947368966),(1316,1094504467595583690),(1317,106113610752145),(1318,1643868843061641250),(1319,517963990832963606),(1320,127558852591799),(1321,517963990832963654),(1322,4464580488581832122401),(1323,1139516820409286813),(1324,73449401725068866288173190),(1325,1058449279075721355),(1326,101167351947411),(1327,1085495067505197165),(1328,136904768684225),(1329,37783396411922745173442592),(1330,213862662848611),(1331,138554573152451),(1332,16617195862012337906097615703833329682),(1333,1094477526137757862),(1334,76472675203001665288863776),(1335,307044495029306091029836169250),(1336,101709188136992),(1337,114905475416096),(1338,508960090381475872),(1339,36271648796553706618847303),(1340,1089998115900416135),(1341,136901546647641),(1342,136905572950073),(1343,75264634719018382139031584),(1344,101709188038688),(1345,563003285574426704),(1346,1044962122311344322),(1347,1121515617918664857),(1348,1121502421899804825),(1349,1139547611097555160),(1350,7969822190145161576593),(1351,76473745654662473696542925),(1352,136903694426217),(1353,4611978784842115850287),(1354,1121523865061171353),(1355,138554908754137),(1356,562985691509096480),(1357,1089974476467519658),(1358,1058472918978617519),(1359,10738647067),(1360,10737639447),(1361,2214813719),(1362,1089973376754573478),(1363,16617195862012337906097615153003773975),(1364,1121528813869989997),(1365,309521584144435491191459954722),(1366,9187451427389522444336),(1367,414381199000559645),(1368,128100688592944),(1369,1139543212648358064),(1370,57128644878783260614418486),(1371,819741454247182390),(1372,9150404751430072582169),(1373,1058448728716075162),(1374,819750794995089425),(1375,1094503917571096746),(1376,11812593707),(1377,1058448728715903115),(1378,16617195862012035674642712044056494086),(1379,170161290062386623195773580339346346885152),(1380,563000535318700064),(1381,117269494144196338226946082),(1383,436899197540114461),(1384,292766414929133593),(1385,122105197422654854925770786),(1386,292766414593589277),(1387,563016481593114706),(1388,436899197137166362),(1389,133605831155925),(1390,132502896590993),(1391,1058449279075868826),(1392,8966176092743431454914),(1393,563016481593163864),(1394,1053944579131490442),(1395,132502896558225),(1396,129207784259722),(1397,1094478076094660755),(1398,8117414157133615882380),(1399,106115221553297),(1400,127005405601962),(1401,103366643761299),(1402,11745443879),(1403,13060808272824979218470),(1404,6899847980174138949714),(1405,8523413684425008275478),(1406,873796744135131270),(1407,8966135548799832473746),(1408,106115489988753),(1409,1040432681274695830),(1410,684600475714592801),(1412,5755816532299695390737),(1413,65288783381671362860073107),(1414,124801751007274),(1415,8670987639222433071242),(1416,1040450824424702118),(1417,648580475258585169),(1418,69518621698681120282239015),(1419,130306960687260),(1420,4280162589091381600311),(1421,136904767873113),(1422,517946396499173414),(1423,4169256924873861890073),(1424,3652689537965578338310),(1425,2213875028714240466983),(1426,18136064262251954406039599),(1427,79171280298031),(1428,128100688822320),(1429,100615448510550),(1430,100065759912075),(1431,9335043396576328892458),(1432,873799495061913738),(1433,1035927976296177703),(1434,1121528813870399654),(1435,562982392705753130),(1436,84122774093914),(1437,100615380688935),(1438,1121528814205796553),(1439,1139547611231699156),(1440,139104933011682),(1441,136905574211810),(1442,508963937799503889),(1443,702630267789516861),(1444,136905574121649),(1445,127008761249931),(1446,1040455772428394696),(1447,891803995953234055),(1448,102815075868819),(1449,103366643761291),(1450,136355885498589),(1451,12416581807),(1452,1515695),(1453,5903647236803349512281),(1454,105561237168192),(1455,127008760971398),(1456,1035933472713662528),(1457,1094503917638443174),(1458,105560029061184),(1459,12416573610),(1460,127008760971335),(1461,9335151513209392218258),(1462,1134992874514653275),(1463,85221144526906),(1464,6752301060729179553878),(1465,1116976276981891161),(1466,102264245534767),(1467,837755298839748666),(1468,6715317457704702402614),(1469,1139543212648366256),(1470,34458149445222360280301602),(1471,481935193277063238),(1472,8929070911221920907410),(1473,138548934877277),(1474,6040182801),(1475,9664413743),(1476,1139547611231781052),(1477,6493974575657780330632),(1478,2028466291749516073564784185065478),(1479,1139544862251368636),(1480,11812593799),(1481,127005338452103),(1482,936845490254979217),(1483,1058470169796796554),(1484,1058470170803527855),(1485,129205167136943),(1486,136902151110816),(1487,544997683828563985),(1488,127005405601927),(1489,96768768532615),(1490,9335115465721481019580),(1491,136905573728423),(1492,1135044011536875687),(1493,117112015749264),(1494,544997684567400496),(1495,4464621031976145002543),(1496,134705611301043),(1497,1139516821147680944),(1498,1121528814205984944),(1499,1139547607875936432),(1500,136905574121665),(1501,481935743771074586),(1502,8892285521561663324305),(1503,486447590205251631),(1504,136904701657254),(1505,139104060145757),(1506,517972787932479526),(1507,10201538649),(1508,136349643120727),(1509,84122774093878),(1510,16644243545),(1511,106115154444448),(1512,83569393999950),(1513,1053925882802675799),(1514,1089954680358510679),(1515,129204428857483),(1516,15637807279),(1517,1908911),(1518,1135044011470176432),(1519,508966136890007569),(1520,127555698098265),(1521,128658095595687),(1522,3579078226799514755146),(1523,58639839069350577686372486),(1524,37783396497493888617611329),(1525,76471494575357100204613680),(1526,1139539913106628796),(1527,436899196600295450),(1528,436884902009765917),(1529,436884901942657053),(1530,563003285641371677),(1531,9335119983613550919734),(1532,14564303000),(1533,12953264273),(1534,129758144512204),(1535,517972787999858726),(1536,1134986279256858705),(1537,702640713217220636),(1538,12282364079),(1539,468430991934480422),(1540,14027415690),(1541,1135033558256771143),(1542,29319808829440773958754374),(1543,7084252339176946802713),(1544,792729752423284875),(1545,79172421288017),(1546,648571678896660496),(1547,134156727894237),(1548,8707921672960638042283),(1549,1062978719843827886),(1550,134700376170642),(1551,1089973376754573489),(1552,1121530463808970936),(1553,7158165463547801387146),(1554,63228361768982),(1555,133047350132758),(1556,1135040155125456982),(1557,1089997561311977543),(1558,9298276039463032807607),(1559,76171477315285562806436023),(1560,522480785270988887),(1561,1094477526137757873),(1562,1427696060947857442),(1563,136902151209135),(1564,544999334170386488),(1565,163424406938721689829441093638),(1566,1094478076094898346),(1567,792721505079361617),(1568,1094477526137757831),(1569,18777373889419200718953653516160606242),(1570,139104060145781),(1571,136903225057464),(1572,127005942538390),(1573,73448811145479500027363354),(1574,1135044011537268920),(1575,1135044011537260737),(1576,517946396499173398),(1577,824242304827080728),(1578,100617059246230),(1579,9335137996364001443984),(1580,76473745654669068887064752),(1581,468430992672481327),(1582,481918149437308975),(1583,7181434955),(1584,837748700830187567),(1585,4243215040154167599151),(1586,139104932995265),(1587,4243188036150669549590),(1588,4243188036150669795353),(1589,544988887400054809),(1590,8928908745346887942176),(1591,702641815480746077),(1592,47153494062834282639663137),(1593,684626314707345437),(1594,9150620988537844391975),(1595,15772115119),(1596,9664462895),(1597,508942496047685664),(1598,265742617134940179),(1600,136904701575361),(1601,5940540695257981255697),(1602,4612194984015730008111),(1603,114359947894924),(1604,869298093920878737),(1605,1099011913835569335),(1606,4612194984014454849553),(1607,87971266240647),(1608,37783101309056311947132961),(1609,37783101309056310873382960),(1610,123315045737123898500644930),(1611,544988886527975456),(1612,74960485185533728843595808),(1613,544999332492484681),(1614,1012669107979486759298105884704),(1615,127008761045158),(1616,123617129618052973334986786),(1617,20771621583289988262575999413108768802),(1618,8523413692131522920614),(1619,2069053383902744701677382698090530),(1620,1058472918575931567),(1621,136905372475552),(1622,5755771496303421685792),(1623,47283362340893),(1624,563003285842821152),(1625,477901983808778872989948846166),(1626,136904701657263),(1627,1121529913650503855),(1628,11745443889),(1629,508963937799643153),(1630,87971467542675),(1631,87971467567251),(1632,436899746691678225),(1633,1433643),(1634,9187307279764444356668),(1635,106115489980576),(1636,720660606466015270),(1637,15503589551),(1638,170161124192840888461421767046269342294042),(1639,563003285104230429),(1640,4612194972466428485649),(1642,13282196226605725794342),(1643,73450914551732747451179064),(1644,1116976276981907488),(1645,37781330205429361757511722),(1647,153824247165813226898073070772647151149090),(1648,2250768520160596942870),(1649,436899197137412125),(1650,436899196936232992),(1651,136905372827824),(1652,1139547611231649980),(1653,9187523495984113320089),(1654,9335174030111305908377),(1655,130299711848496),(1656,85216178167858),(1657,616565172479246244871398096982),(1658,2028404386284037923464322595741730),(1659,9150269676429284474909),(1660,74959156884873875559202848),(1661,68725987057750),(1662,544988887400448073),(1663,4612231017210728595516),(1664,2028426671320512836604059111931910),(1665,136902151209120),(1666,47282959638539),(1667,626472924476619811981831618607),(1670,1139547611231772903),(1671,20605468108576883563903313594571653154),(1672,9335137999113586016450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2afc1aa844b0f19 0x1a041e781a1052e 0x151c1df854f1126 0x1e5424482110a9a) (w 0x7a600d879303d2 0xa6c1e7c05d04a9 0x249c46341e983d2 0x13bc2d987970c16)) (q (w 0x18ac2428bbf09d2 0xb4468285bd1116 0x335c14e87951226 0x84410c824719ea) (w 0x1d4c36387910ea2 0x59c0b287930a5a 0x12c428c8796893b 0x213425588a909d2))) (q (q (w 0x6840e888eb8912 0x127462e82990f2a 0x6c3c981e902ca 0x127610d83ce83d3) (w 0x58c24185550a71 0x98c48d49138c56 0x1fc352825113af 0x59c48985bd01d2)) (q (w 0xa640d481a3093a 0x1e6410d88bd18ba 0x1e443a8801b03d2 0x1b94381871f0d8e) (w 0x1e6c023810d014a 0x8245bd401b8f1e 0x7a625884b30f2e 0x107c303863d0ac1)))) (q (q (q (w 0x12842c08585090e 0x244e580865a893b 0x22f24ffc2891a0d 0x1e641e7c21b079e) (w 0x27fe381816913fe 0x1e4c55fc4c91771 0x159455f4acd8aca 0xc6c48c86ec960f)) (q (w 0x2b3263fc27f0632 0x1b94086804713fe 0x2b3600d871f014a 0x18dc0b984b11771) (w 0x14f42a780870b7a 0x1b1c3a8847f0a72 0x5ce63287970b32 0x138c25584e91651))) (q (q (w 0x5940b381d102e6 0xa640d081a9079e 0x86c62e829b0f2a 0x27fc3c98acd0f32) (w 0x29437287030e3e 0x43400d8c650f2e 0x328200dc78f008e 0xa4424e81d9038e)) (q (w 0x1284243862d0426 0x68c0ec417382d2 0x5ca24ec1c7079f 0x1b1c3c884d303d2) (w 0x11b20b9c52d0b32 0x152c1c483eb02aa 0x153c5e685b10b5e 0x5563cd85810b0a))))) (q (q (q (q (w 0x222c2f4806103f1 0x5c0aa84b30bae 0x1b1c3c8875104a6 0x8443cd816905b6) (w 0x17e450381e50426 0xa440ec81e502e6 0x1e3c3cd8499055a 0x2bda030c169093a)) (q (w 0x55629684d303d2 0x6ac0b9c05d053d 0x328431681550f2a 0x1274030824f04aa) (w 0x5a436387910f36 0x12c4144898e80c3 0x5565a0847f0942 0x18204ac0950459))) (q (q (w 0x11c086871f02aa 0x1b9438181690036 0x23041794061814a 0xab458e815584c6) (w 0x17c4050827883d3 0x5a400b85d90082 0x9540b981d30476 0x7a42ba849d163a)) (q (w 0x5a403087990436 0x1c7c36387910ea2 0xb6c05286e50e06 0x112a020c01b008e) (w 0xefc445878d0086 0x1e443a884890a9a 0x94c00b82110d8e 0x1372030c71f0e06)))) (q (q (q (w 0x224c05840a19a02 0x151c315854f0b96 0x1e54050847f090a 0x281c129801700c2) (w 0xa4c14881d903ca 0x1e443a882110432 0x1e6c24e82ad0d8e 0x1043c981e90f32)) (q (w 0x1b943c780470036 0x18638f8703014a 0x1c0c0308155049d 0x18600d82ad008e) (w 0x136c5df804313e9 0x12141e840a1839a 0x28444585bb0bba 0xa441238cd70f2a))) (q (q (w 0x1d4410882130432 0x5943c986c70f22 0x942050c52d02ce 0x24cc35240b180ba) (w 0xb220aac2ad0572 0x16d40f4c5f501d2 0x1a040aa85bb0bb2 0x556131826f04d2)) (q (w 0x1d4414f8d050162 0xb6c2cc86c70f22 0x74447587948163 0x28405881a10356) (w 0x2860b381650f26 0x34140aa805d18a1 0x1b1c3c88751053e 0x1e6410d82db0b32)))))) (q (q (q (q (q (w 0x1840b380a103ae 0x1b94381871f0f36 0x6c023810d014a 0x2c1c3cc40618082) (w 0x432050c7030436 0x1e4c0308047160e 0x6ac68740b18082 0x93c12a823b02e6)) (q (w 0x5563638791093a 0x170415c891b0d49 0x12f20b9c6c70f22 0x73428d8519067a) (w 0x7a45904269838e 0xf7468282690bb2 0x8ec0b986330c82 0xa7c02e8ce104c6))) (q (q (w 0x166438186c70f22 0x31943cb857505b6 0x314202ec7930142 0x18b42df823b0106) (w 0x90c29c853b0906 0x6ac0d481a31a1e 0x1e640aa816700ba 0x1e443a880a10162)) (q (w 0x1664381871f0d8e 0x1042ba87930036 0x43403080a50dca 0x3a42de401b808e) (w 0x17642fa82c901d6 0x1404293404182c6 0x12242b48ca4808f 0x7940f8891280bb)))) (q (q (q (w 0x286032865a80c3 0x1de2052cc5d0f29 0x2f5c5b840b18142 0x4b409c86a5197e) (w 0x1a0440d8a6303ca 0x1e3c38f82b5137a 0x2b044e540eb8036 0x206c4fb81e50422)) (q (w 0xad4075879506b6 0x1e3c22987790e3e 0x372075c79b0f1a 0x11dc04c840b033a) (w 0x14941cc83b7063a 0x1a94274852712ae 0x4e42d287970cb6 0x7940f781ed025a))) (q (q (w 0x1a043a9881b14c6 0x1e3c15a879b137a 0x114c4de86810172 0x6c07586e50f1a) (w 0x1c7c3ce82b50f1e 0x33fc3cc40eb8f36 0x3ac38f878f056a 0x2d7a075c79b0f3a)) (q (w 0x33c4095410d8912 0x114c531812d02ab 0x2e412e82110f1a 0x1e7415a878f0036) (w 0x9d434082630e3e 0x10aa075c79b01d6 0x2ef20b9c5db0c3a 0x2b244a741e9876e))))) (q (q (q (q (w 0x13a42d242698b46 0x289c0f28a730a4e 0xad43c7878d08a6 0x196a13cc71f0f3a) (w 0x88215cc0650416 0x88614e8299010a 0x4ac07b8979104d 0x1a0414280b913fa)) (q (w 0x4b409c813f0d4a 0x6c075878f04f2 0x289c0f28c0484f3 0xf463ce801b0e3e) (w 0x1c7c1e881130dc9 0x9e613c87970f3a 0x33c21e8c0f71845 0x10ae12e812b0422))) (q (q (w 0x12f6142849d8172 0x9e4096813f0d02 0x1c7c3ce82b50f1e 0x29fa13cc01b01d6) (w 0x114c15a854b935e 0x3ac3ce878f0f1a 0x4aa2e5c7390e3e 0xf4605c8cbf07a2)) (q (w 0x6842d284e909c5 0xad4679848d1396 0x8443c78cfb0e3e 0x6c14280b904ba) (w 0x84438f82b5014a 0x6c14280b904ba 0xe8c6628476814b 0xf4437280a5056a)))) (q (q (q (w 0x196c1428cfb0ef2 0x4fc0a086a50d02 0x9e42e5812d0272 0x1c7c3a9879d01d6) (w 0x2963c787390036 0x2f34075ca231275 0x9e63c7879b0d02 0x14f21e8c1ff1809)) (q (w 0x255c5d245cb8902 0xf4400d45e98a4e 0x11543c645f18f2e 0x187615682e88beb) (w 0xf5231bc1ff0f2d 0x177c2a28adb0452 0x209a114c5650a8e 0xea44024893816a))) (q (q (w 0x205415882af175a 0xe8c3bc480585d2 0x23ac462847a91d7 0x244e0f282e9055a) (w 0x182a499c197131d 0x177c4c78ce9069e 0x6c4898c04929f 0x20342d949138f1e)) (q (w 0x60c2a181e0935f 0x1b9448985f0937b 0xb9a2f8c0a50e72 0x255c5d28913855a) (w 0x1d4c2808193008e 0x20143c949f584c6 0x267a402c6c70f22 0x20243cb499f8336))))))) (q (q (q (q (q (q (w 0x1ce24fac26313ea 0xe644d789f78c3a 0x14043c78197103e 0x27da4d7c1e5014a) (w 0xc741db865b03da 0xb4c30588b10ad2 0x26bc0238957174a 0x29428087390ea6)) (q (w 0x306445449af8be2 0x73c4d789f7891a 0x26be05285010be2 0x27fe3a9860b1959) (w 0x14a463c3b9118d 0x27d460f40538a02 0x2acc0e780530036 0x1ce405285f1135e))) (q (q (w 0x1e3c402871e80a7 0x294269879b0b32 0x1ce4029879703de 0x141402e48058be2) (w 0x1a9430585b30b62 0xd1c17482ad0566 0x7bc38f875302fa 0x1763cb801b0912)) (q (w 0x107c29b83db08f1 0x18b430284830aa6 0x205464e83a9075e 0x201424c805d0f32) (w 0x134c029879703de 0x1c7c36387910ea2 0x17c405287390f1e 0x102c1a940538f36)))) (q (q (q (w 0x193426780370732 0x1134305847b08f2 0x1e202ec7530b66 0x54c018819f0a3e) (w 0x1741f3865b0416 0x76435282ad02ca 0x1c7c0d58ad505d2 0xb9a1a3c01b0502)) (q (w 0xf842b042218442 0x11921a9c5810b0a 0x11f41ad8359083e 0x14a41cc877908f6) (w 0x13a426d83530962 0x170402e86210c82 0xabc16e86a515a6 0x79c11082ad0566))) (q (q (w 0x1b1c3c8834703ca 0x6ac2cc801b048a 0x13fa02ec52d0e3e 0xac41578221949a) (w 0xc8c2ff434785d2 0x18d424f877907ae 0x13fc25883b7063a 0x149429389570cb6)) (q (w 0xd1c0f281ed03ce 0x2efc26e84e906de 0x9e402e87990902 0x1b1c3c887510a1e) (w 0x6ac3cd85990ea6 0x1763c7871f0f26 0x20541d483af0031 0x17400cc79703de))))) (q (q (q (q (w 0x91436387910ea2 0x1c7c3cd878f0036 0xabc653405d8f2a 0x1b1c3c882e90562) (w 0x1c7c0d5801b048a 0x11fc5df42798932 0x5f429284ab09d2 0xee42944347898a)) (q (w 0xd1c38f43538986 0x1e5413c81e50036 0x14c3ca801900ba 0x1b1c3c887510f36) (w 0x1ce400d82450e3e 0x662f880a50f1e 0x27dc280861d1711 0x13345bd40538a02))) (q (q (w 0x73c02981e500bb 0x1d4c141894e80a7 0x13741b7822084f3 0x1e64240836f977e) (w 0xacc15786a504f2 0xba415682b104f3 0x166400d86c70f22 0xf6e38f81ab0a1e)) (q (w 0x8a600d8a710451 0x120462e821706dd 0x1b1c3c882290f32 0x1c7c0d5850f0b32) (w 0x9e2114c3db03ce 0xf6c0f38229055a 0x14c3ca85f90356 0x1c7c36387910f26)))) (q (q (q (w 0x14e28785990036 0x13045bd82b90ef1 0x7941a3422980a6 0x1e5400d871f05d2) (w 0xcb424789a084f3 0x9e415682b30d4a 0x1c7c02984990452 0x7bc30e40538036)) (q (w 0x6402987970453 0x9e605285f10e72 0x181423c844f0f19 0xea42ca85c10816) (w 0x14644a2851b0962 0x253c2468c1b09d2 0xac415982af0d4a 0x1e443a8828305d2))) (q (q (w 0x1e3c38f87530d8e 0x7bc0e787930036 0x12b21a3c0530f2e 0x5f44dd836f868a) (w 0x6c2d989ff098e 0xdbc21a43db8e3e 0x16542b58a8702fa 0xdbe14187530b22)) (q (w 0x131c18e860b11b1 0x1a941ed850506de 0x1c7c3a982e90566 0x102c23c436f8036) (w 0x9e41b7834687b7 0x64029879703de 0x9e62f88739014a 0x170410f864107b9)))))) (q (q (q (q (q (w 0x13740ec804302d6 0x1e443a887990902 0x31fa0b5c1ab0d8e 0xac4157816b0aca) (w 0x1d4c3c985f905d2 0x1e5c0f785750b32 0x5940ec416b8f2a 0x14c3cb81ef0956)) (q (w 0xd1c26389a8868f 0x2ca425543478ea6 0xd1c27481d902ca 0xacc352832d091e) (w 0x8a40b5849918f6 0x7bc13c87950356 0x17c400c80530f2e 0x6605287390e3e))) (q (q (w 0xc406d810f0255 0x5ae05c80538502 0x3dc41381811185 0x8a605c8cbf0256) (w 0x16cc305820b12ad 0x147213cc7530a02 0xcb63cd87930966 0x16bc2d98a3f16a9)) (q (w 0xe8c6778753068f 0xcb43bc82790f2e 0x9e43cb81ef0746 0x6c11486e502d6) (w 0x23d414f432d8ef2 0x7640b2812b01ce 0x2a7c14e436f8356 0x4b41b782e107cf)))) (q (q (q (w 0x6c09f86810172 0x1b9438f81ab0f1e 0x13fe46389a888cb 0x8a419684650f29) (w 0x4fc34081410cb6 0x6c09681390d4a 0x102c585432d8f1e 0xa144a78beb0466)) (q (w 0x11963cb87530036 0xa1426384310b29 0x1e5c0f784648a3f 0x137213cc77904f2) (w 0x13a428b44658902 0x9c2d984b110aa 0x11943c9851f0c16 0x1e5424781ab06b6))) (q (q (w 0x253c12e879904f2 0x1b943c6832d050a 0x2e43bc816b0452 0x50435286810cb6) (w 0x640968139027e 0x1e3c00d871f0ea6 0x263a00cc0a50e72 0x102c55640a58962)) (q (w 0x8a61d18beb02d7 0x2a9213cc35b117d 0x1ae4292432d82ea 0x6c13d801888cb) (w 0x1ada28fc01912de 0x1c522f8c6b30aa2 0xb9a30ec74b1032 0x1d2c38a862184da))))) (q (q (q (q (w 0x20164bd873a8d73 0x9b434c48bf8e96 0x10546608788918f 0x4b443c88d988f2) (w 0x26864bd870491eb 0x1eaa111c5ef0445 0x58a2f7c7e508a6 0xb9c174826503e6)) (q (w 0x26be0f688a69353 0x23d207ec1b301f9 0x21e423c48f5828e 0x19ac20a812d028e) (w 0xb6415348f591ea 0x27de2de8ad293eb 0x24a247ac14d11e9 0x1eda4ffc73d107a))) (q (q (w 0x27fc4fa82271142 0x1aa4162812510f2 0x1ee439e812d028e 0x14ea47ac8f50f76) (w 0x133438749f587fe 0xbec17f840893ff 0x7540f0804a940f 0x88a526c1e502ca)) (q (w 0x167a111c15f010a 0x3254302847b06e6 0x26a2564c413081a 0xeac302862313ca) (w 0x25ec23d8413081a 0x30d416349a988a6 0x2b5619388a2959b 0x82c57bc4cd08c9)))) (q (q (q (w 0x102c4288594960f 0x3332585c47914ea 0xb641544b29858a 0x2a1c2c94b55836a) (w 0x2db423186a696e3 0x2ee6600847a96db 0x2ef643c812d029a 0x11ea5dfc4630a95)) (q (w 0x5340968c0316da 0x2db42a54c19858a 0x51c5de8c19025a 0x330439b4b6d91ea) (w 0x194c3a5869d08c6 0x2db40a68147025a 0x2ef653d853a96db 0x30661288263080a))) (q (q (w 0x9a260fc1ed05d1 0xba41e083c703e6 0x2d543d941f393aa 0xb1460f804b03e6) (w 0x1df435488790f3e 0x15d40968147024a 0x1b2c3d7873d11ea 0x5345b6865f0f76)) (q (w 0x30842a084aa83e7 0x23d61e387e084d3 0x11e45aac4150cd5 0x300c40848d991b2) (w 0x13043874b6d8d6a 0x82457b4c238e16 0x31fe4568bdc986b 0x232c32c83a30ccd)))))))) (q (q (q (q (q (q (q (w 0x9a626082689197 0x7ca5e0c4891781 0x132425641f3829e 0x328620b8678993b) (w 0x12c23c84531709 0x32961d2877a970b 0x329e23c847d08a6 0x11ec23c83a517a1)) (q (w 0xfc41a78434995b 0x168a662c5930b22 0x82c2944ccd88a6 0x19d266bc4cd19a7) (w 0x19e255cc8991572 0x25ea44cc89911ca 0xe9432e48e5882e 0x3386477865299bb))) (q (q (w 0x782677c1fd1809 0x33ce0ba8cf19336 0x33d63a187f70e8d 0x2e2267fc9730b65) (w 0x33fa58bcce9162e 0x2740704cff8a0a 0x341663d86b09a03 0x182c18e85070b65)) (q (w 0x164c2ca856b0996 0x2f0e2808bc29a0f 0x34263ee85010fad 0x342e33385010cc9) (w 0x343e22688b70a75 0x2bca689c28104b9 0x3456118800d037a 0x5a468bc3271789)))) (q (q (q (w 0x276e4ed82a49a33 0x149268dc4cd0b21 0x347e2668d1d8416 0x2a1a690c3a308f9) (w 0x9fc2fc83090a0a 0x23fc4c7842f0992 0x11f2691c565051a 0x33b42058d259196)) (q (w 0x16a4118801111fe 0x19645ef87849a4f 0x34ae032865c9a53 0x34ac28d83e30d61) (w 0x140446587ed1a52 0x12c2748d271a2a 0x1a741d283e29a4f 0x34a639b873b0ca6))) (q (q (w 0x23fa693cd231a4e 0xc241be8d2b950e 0x26542b28b4109ca 0x1cdc66086529a5b) (w 0x2654156844d14fe 0x1972697c5651712 0x339c46e4d31983e 0x2bcc15682e903ca)) (q (w 0x34ce118800d037a 0x138424683db1415 0x11341fb846d06fa 0x34121bec5b30b5e) (w 0x282c4b0840b12ca 0x138c1b3848d06f6 0xdf415682a109ca 0x8c40068d33170e))))) (q (q (q (q (w 0x34a40258d271a5e 0x16442668d2486fb 0x16a447f828d0816 0xd9422683da87ef) (w 0x19621edc12d132a 0xf1c4ea4d05983e 0x192c334866508aa 0xe640234d27983e)) (q (w 0xba423d81e511ba 0x19432584551a5f 0x12c5c38d051a4e 0xab41fb83db1a52) (w 0x7cc096837d054e 0x31e40a68125028e 0x347a1bec04b029a 0x11545b643db99da))) (q (q (w 0x26bc32e43f791b2 0x23661fb87ab0e0a 0x9b43274b6d8096 0x2db46704d298cd6) (w 0x51c0a68c790096 0xdf61be804b025a 0xc410584c5033d 0x954131816518ea)) (q (w 0x2db6389821104a2 0x34ce2c188b908f1 0x7624c9c1ef1325 0x349269ac65903da) (w 0x1654205843118ae 0x31e4142818b0322 0x49c0a6825f0096 0xdf40f9812d050a)))) (q (q (q (w 0x6e44c986449a6f 0x15b4274804b1486 0xc6443a8d009487 0x62c0c88a4318ae) (w 0x68469a817b031e 0x89c439804b0552 0x5ee12f816504ba 0x290e02587ed05d1)) (q (w 0x290a62bcd271a61 0x31242464a438a02 0x341462b8a4309c6 0x89c0bd82ad0542) (w 0x1cea0bdc04b04ba 0xa0463c817b07ee 0x51c0928127029a 0xdf402581f3025a))) (q (q (w 0x345c350417b9a6e 0x2720f9c6430c76 0x197204ec08907f6 0x2b4a1bec66d08a6) (w 0x11743024a438c46 0x27543b24c4988c2 0x1702680c2ff0eaa 0xe6c3fe4d05857e)) (q (w 0x5ec058804a9a2f 0x349e1cd862282f7 0x16d20bdc14d02f5 0xe442248443010e) (w 0x97a698c06900ce 0x21b6140820b10da 0x194439889a90e41 0x1c8c35e87190e4a)))))) (q (q (q (q (q (w 0x152c5dc49a98df2 0x4b40a3887910be 0x197c15a8c1e9773 0x4b44d48bb90f76) (w 0x19435149a98032 0x7b417482b31773 0x34bc2b28c569a6b 0x1964159845514fe)) (q (w 0x12c69a864b0cba 0x26a45ba812d028e 0x26a60bd804b0032 0x26a432f81ed1905) (w 0x26a60bd804b16ea 0x217c3c58bbf0d45 0x25fe206897e977f 0x1ee24d4c14d1351))) (q (q (w 0x51c46c865f135e 0x2b3c38248d9825a 0x1c1c41d81470d32 0x5ec00c804b11b2) (w 0x12a46cc14d1352 0x53446c865311de 0x5ec5ba804a91b3 0x1c9c0b28c0691df)) (q (w 0x177c25884c1154a 0x23ba4d4c2850b2a 0xc2413f48ef829a 0x177c2b2894f085e) (w 0x315e108829a96eb 0x1aba641c1ab053d 0xacc4318b890a02 0x2ee43254863855a)))) (q (q (q (w 0xa6a5dcc2e90566 0x192c32e82b301da 0x9741088bb903da 0xa140968147024e) (w 0x53402588d911de 0x23be1db8a8691b3 0x2a925dcc44f0ff9 0x10545674d2f82fa)) (q (w 0x125c249857e9a6b 0x1a8c567877a9a6f 0x2b3e3c48415028e 0x3186567814d18c1) (w 0x19ac3258d350cb9 0x20445f986b49a6b 0x4b40a38d35074a 0x6446c8c61159e))) (q (q (w 0x2b3e0a6817b0096 0x4b40a383f70cb9 0x312451c82e687ef 0x28e623e8479073e) (w 0x2b3c0f6814d07ed 0x23640bd80190096 0x197c1598c1e87ef 0x1c8c0a3814d0d52)) (q (w 0x5ec025812d07ee 0x5ec0a68ce082f7 0x9e4685417b8096 0x113c31143f789d2) (w 0x13042ca48d988a2 0x1f2452d863a959f 0x1c345e18478983f 0x34ca5e1c83b0e1e))))) (q (q (q (q (w 0xc0c2544c6184c6 0x11bc5564ce18612 0x10bc58b4aad8816 0xdac224442f8bbe) (w 0x2a5a58bc45108f6 0x30842ca843112a6 0x18941f64a978982 0x1aca620c2271882)) (q (w 0xc40394d0b88aa 0x36c1fa89d09a6b 0xe6403d4d3981c6 0x132426687ca9a77) (w 0x34f60b28169033e 0x34fe1538a5b102d 0x34e26a0c415123d 0x2ec4e6825f0042))) (q (q (w 0x27364bd87148043 0x2a1c18e84cb0b29 0x350e26685948997 0x252c41a8b1503e5) (w 0x441828b0f15fe 0x2c1838303001e 0x47a58ac04b0612 0x13443704d4585aa)) (q (w 0xa1454385950b26 0x177c0c88aa48dc3 0x63c12f4d478b2a 0x352e16e8d329a93) (w 0x1f5a6a6c05700e5 0x68c14c489d913a 0x9cc12e821102c6 0x1da44fb4d4f84c6)))) (q (q (q (w 0x28f24fbc1ef0f82 0x89c6894a3d8962 0x2a361408a8c9aa3 0x13fe1a98d1109fd) (w 0x298a688c30917f9 0x34343e54a6388a6 0x35560f788a69aa7 0x16826abc1d505c9)) (q (w 0x2d41f64d59847e 0x22e422340b584ba 0x197a45cc3c70a76 0x7bc0f687b513ce) (w 0xf6a4f3c75b03ca 0x6342554d5b8eb6 0x20f440d4d5d8336 0x99405581a49abf))) (q (q (w 0x8441278255034b 0x17e40b483ed03b2 0x1d543d0878d0f46 0xe8c4734d618f4a) (w 0x1a9c09c8b289ac7 0x1d5407380f91706 0x9a43d34b298f5a 0x5943d28d611ac6)) (q (w 0x94412a895f04c6 0xaa404f80b70422 0x1a4594812b054e 0x2d443d687570aea) (w 0x2ce409542698a5a 0x265a594c0f914b6 0x35962608d61950a 0x358c3d38d190f46))))))) (q (q (q (q (q (q (w 0x1d5c3c687a5091e 0x4e44304d678f52 0x359c59486a71ad3 0x1c8438287ad04d2) (w 0x27c4a342698ef6 0x251e07c812b054e 0x10545fa8d678d4e 0x1c143d687ab04da)) (q (w 0xb926b5c78d0e42 0x9442ae80ab0db6 0x35aa36dc26d0b06 0x9a60bd804b04d2) (w 0x95412780ad0349 0x7640d082a50422 0x14641608ca2834b 0x239c27588e3075e))) (q (q (w 0x4ac05b88669947 0x35ae5a880f914b6 0x4e409580f90d45 0xe64198847b016e) (w 0x136427489610c9a 0x130425584ad08fe 0x5a43c08ca30f0a 0x15d40d2816503ae)) (q (w 0xcc63bf86c50e9a 0xcc43518d6b0f05 0x3e435743319ad2 0x68424882a9034a) (w 0x5a419381d9094a 0x142e680f28c9b 0x27544a083c9000b 0x34043e486cd06b6)))) (q (q (q (w 0x34c5054ca388a6 0x2dc57e80570232 0x1abc07c82a70256 0x28da069c6650ece) (w 0xaa42e681a10c02 0xf1c1e480e701e6 0x34c1ad89d51282 0x114c680864d1946)) (q (w 0x4041b340d39ad2 0xaa41b3c4e706fe 0x76425281a108fe 0x307a2e6c169064e) (w 0x2d4435680f9191e 0x18940b28b5e8c03 0x4ac10880b71992 0x2d4407c8a5b054e))) (q (q (w 0x2b1420984768c9b 0x111c4a083c90722 0x2dc3234a3788a6 0x39c154812b0372) (w 0x193434a86ab146e 0x34c26985cd0c02 0xcc4033806900ca 0x34e2298b511ad2)) (q (w 0x2504043c0870009 0xd6c2298d6913aa 0x1b1c3a887950663 0x2dc4134ac58ef2) (w 0x307e07c8a5b0256 0x2b1460f8d690d49 0x34c3bc806700d2 0x1fbc42840d396a2))))) (q (q (q (q (w 0x11fc25784ab063e 0x75c0b484dd0fa2 0x1f1c1ad81a502ca 0x98c58548518eea) (w 0x2e0c35b813905d6 0x1f642e687d10c9a 0x34c3ce878b10a2 0x1bf435d833081a7)) (q (w 0x4aa428c7150e02 0x296e07c8a5b1796 0x1c3452d8d690d31 0x1c54033806910a2) (w 0x1d2069c0d30e02 0x264068846b0706 0x20cc02b8119023e 0x32fc073812b016e))) (q (q (w 0x35a4328869b146e 0x1c74398806900ca 0x34c00c86bd0e4a 0x346134817b0096) (w 0x1e24351826d128d 0x9b419887d681a7 0x27c664825102b6 0x3404153812b0422)) (q (w 0x21466b480d308a6 0x3e44a0835b0d5d 0x35a4069885101ce 0x2dc4da895e90a3) (w 0xa9c154812b0be2 0x28dc20a80e717d2 0x193434a86ab0d6a 0x214426985cd0c02)))) (q (q (q (w 0x35a4069806700d2 0x296c198870c8be3 0x1c0434c806700d2 0x18066b486bb0dfa) (w 0x1a43528c1f10a1 0x180406985f100ce 0x1ada069cb511ad2 0x9b44538139128e)) (q (w 0x34e06987e50e2a 0x157451b82230db5 0x10541368be9123e 0x1cc4397806700d2) (w 0x1c64392871d0df2 0x34406980190d7a 0x346134817b0096 0xe6c1c889370889))) (q (q (w 0x34e23c847b0826 0x3e409580b71a7d 0x9a652d86988447 0x2e22222c1ad0661) (w 0xe8c28e45f19a46 0x12c426087a70c03 0x1e8c2f8848f0956 0x1e340d2816502d2)) (q (w 0x1b6e3d287550f42 0x282c2058cff150d 0x4e43ab85cd0f46 0x1e3436d8b290d4e) (w 0x101c1c984768db7 0x4e46b34851889a 0x1b6c3d5826d05d6 0x1b6e3bd817b0096)))))) (q (q (q (q (q (w 0x1c124a3c28d112d 0x50432546db8db6 0x39c45c4a5b8272 0x94204812b049a) (w 0x1e042578b5f063e 0x6941e3816502d2 0x1d343bf87830f0e 0x34541534ac5891e)) (q (w 0x21741ad844b01ce 0x11540694b0b8f92 0x1efc36786af0272 0x11241e38d0a81a7) (w 0x3e4069835b0896 0x1a4594cb8101ce 0x2b165a88ac500ce 0xd6c18f87ef10a9))) (q (q (w 0x1e4c3ca84af0956 0x5940b48ac50ef2 0x219a42ac48f03b2 0x2d440dc8d6b128e) (w 0x217456c86ac958b 0x21944a3801295b3 0x6e407380f915b2 0x7642e681651702)) (q (w 0x17365628b510342 0x2dc09580f9128d 0x251c2e68826928f 0x2fb22e6c1b916a2) (w 0x2b162188a870c16 0x2a6c0d085cd10a9 0x5ec02586db0be2 0x215609c88a68b9b)))) (q (q (q (w 0x160a56cc7890d46 0x153c5f6c41504da 0x113422a85b10d6a 0x34e069835b0892) (w 0x34c3cd88550d49 0x3e456c806700d2 0x2c345af40d381ce 0x1e243eb87cf06b6)) (q (w 0x9440b2816904da 0x4ac04f80b703b2 0xa9c15482110342 0xfc406e40d381a6) (w 0xe24088846d005e 0x18942a085af0b62 0x4a407c810115d2 0x215615282a915e6))) (q (q (w 0x13a42808baf0c89 0x1dcc4a584e10c76 0xc240058303060a 0x37256ccb510446) (w 0x16cc017846d137e 0x15a404e84df0c4a 0x4a41518b6b07da 0xbaa04ec8550372)) (q (w 0x257c32388b30272 0x274153812b016e 0x21540dc8b5115b2 0x12c36d85cd01a6) (w 0x1154491409d82f6 0x34e3cd86b50fc2 0x105445c824d149d 0x229c09c86a50d66))))) (q (q (q (q (w 0x39c07c80d303b2 0x2a6c0d08b511702 0x5ec02585cd013a 0x2ca4380409d8db6) (w 0x6e44a3883481a7 0x19c0348b5101a6 0x1c0c36d85f11536 0x5ec025809d0e02)) (q (w 0x3e45bc844881a7 0x27c428424d81ce 0x136c274812b0b66 0xd6c12682a90342) (w 0x4e4134424d8e02 0x9343868beb1786 0x1c0c38080d31076 0x2760bd86db013a))) (q (q (w 0x113426b89ef13a9 0x15945c48ce909d2 0x33b428440d386b6 0x39c2d9811f071a) (w 0x2754225844d16ee 0xd6c069872d078e 0x34aa126c7210e52 0x9a62b28b890a0a)) (q (w 0x13a428089930e55 0x14dc4e284428a13 0x16bc2d9854f089a 0x9a439683c70a12) (w 0x122e6c721049a 0x112426d83c9035a 0x16bc22684e913aa 0xd6c2a78a450b62)))) (q (q (q (w 0x1c6435e87290b06 0x16ba36dc71d0e42 0x21462c1854f0a12 0x105417581390db6) (w 0x2c542e6872f04da 0x27400c86f90e3a 0x2760bd804b01a2 0x346010862515d1)) (q (w 0x1a8c34a86ab146d 0xbac09c86a70d6e 0x39c00a802104c6 0x35a432346db81f2) (w 0x3fc08086db105a 0x35a43ce46db81f2 0x4ac07c86db0d4a 0x2e409546db8172))) (q (q (w 0x22e41088d1290ab 0x211c32188271167 0x39c07c81010042 0xa142f888730256) (w 0x211e0bd80b90db6 0xfb42fc81870c49 0x242c153884301fe 0x31840104843844e)) (q (w 0x1a9c41584150272 0xd6c5f740218f56 0x1e1c3ea86b3128f 0x1a92010c0211166) (w 0x1e343bc8795128e 0x3e407f81010042 0x2e4421812b01ce 0x860bd86db108e))))))))) (q (q (q (q (q (q (q (q (w 0x3e408082a301a1 0x34605c825d10e6 0x4aa07fc28510aa 0x2e4010828101a2) (w 0x1a4222402182f6 0x3dc095444583b2 0x93638d824c8db7 0x3d407b89791065)) (q (w 0xd6c073844916ee 0x4ac38e87210e52 0x5ec04e80210172 0x4ac0738a36908f) (w 0x1c9435e894780d2 0x1cc438e895f8172 0x10c446449c58e42 0x14244d485b309ca))) (q (q (w 0x8a40ec872b0342 0xa1412f8165050a 0x446088812a9193 0x142437785b301be) (w 0x21445f582630e56 0x1054397871d0172 0x1c7405c88c90e5e 0x8400c8847138a)) (q (w 0x860bd804b013a 0x59c198803f1281 0x16c204ec35b088a 0x11342388331919a) (w 0x12840d08a10888b 0x762284c16903b2 0x33f2377c8191112 0x24e423b4847873e)))) (q (q (q (w 0x214669984450b0a 0x23261368889882a 0x26da4d4c28d1a85 0x2b2423c49b78a06) (w 0x153c66682e113ca 0x68426e847f0a8a 0x1f6c4a080e70552 0xd6c4ea83bf078e)) (q (w 0x1b443e0876908a6 0x1f4c3cb87850f4e 0x11ea4e2c1ef0fbe 0x14941cc84e91286) (w 0x301a4a1c1e50a52 0x24e44b549ef82d2 0x7945ee4a1193de 0x11345974a37938a))) (q (q (w 0xd6c1e38ac993aa 0x1e5c3c287a70fb6 0xf6c32c4ad98fa6 0xf6c32e4b0d8e9e) (w 0x1992597c7571653 0x2c2a5b5c76707b6 0xd6c50884db1552 0xf6c32d4aa9965e)) (q (w 0x24ac5644b0b8ea6 0x2aa4382871106b6 0x2b645868b6b1616 0x28dc2f88a9b0342) (w 0x12c0f681ef03ca 0x2aa62608726946f 0x1cc422989431422 0x1c7439087290b9a))))) (q (q (q (q (w 0x6437c871b0e56 0x840f781e5146e 0x250a2e6c17b0096 0x114c136841511aa) (w 0x1c043c58789146f 0x1f5a564c7790ef6 0x2b663d287d9146e 0x2c2e2bd8321113d)) (q (w 0x12c456989430c2e 0x160c2c2855d0ab6 0x1d543d5826d082a 0x2c363d687a10d92) (w 0x18b42a789e51999 0x12442428545165f 0x68426e847f02c2 0x25041df80e70552))) (q (q (w 0x9a5bcc52d1242 0x161425885251386 0x1f44136841506a6 0x28445bc866d0fca) (w 0x14b44da8b0d06b6 0x16124e1c1ed03ca 0x24825c0c26d082a 0x1f943f0835b078e)) (q (w 0x220c2588b810f56 0x2b240f28ad91386 0xb8c46a49c3938a 0x114c4bd8bc39286) (w 0x1c1438a883b0e26 0x20640b48b7897df 0xa9c2c082111852 0x25044a180e70962)))) (q (q (q (w 0x1e6c41b835b08a6 0x270c3c687950f3a 0x270e4e28ac917de 0x160c4e2c54f171d) (w 0x1f743cb826d082a 0xfe406e4b798e1e 0x27c2d8803107e2 0x136a5b6cb6d0ad2)) (q (w 0x22e427480e7100e 0xc745b687e10ada 0x1f3c4ed83530422 0x19ac1ad8a1110ae) (w 0x1e243d587730fae 0x236456948079192 0xb8c1398479192e 0x20ec38988d990a2))) (q (q (w 0x1aec37e87050e02 0x20625b6c1e50e12 0x1e6c4ed821103aa 0x7945bc8b6d100e) (w 0x12c4e181ed03de 0x28dc398480782f6 0x1cac390872f1192 0x173440380190df2)) (q (w 0x12c01081ef03ca 0xb041b484fa8b9b 0x159c666859f063a 0x12242638b430a9e) (w 0x79c25889ef0f96 0x114c3e086d109a6 0x2d0a263c1ef0e1e 0x134c23f8487165e)))))) (q (q (q (q (q (w 0xc9c25248078a5a 0x1f2c2448d609387 0x1e14263880715aa 0x1e5c38787c10da2) (w 0x2ac4fb44c783de 0x14ec60c8559015a 0xd7407382a70422 0x1f6c1e38921088e)) (q (w 0x1e9c3688453098e 0x299c3ef87970f0a 0x1e8a263c1ef0e1e 0x2a1c4d449f793de) (w 0x1974597c9b7146f 0x2de60f281ed0eae 0x13a42cf828d1449 0x5a4250847f17fa))) (q (q (w 0x2a1c25884c10f02 0x196422989b71286 0x7940f6874f0f16 0x2c0c4819e983f) (w 0x159c18e828d0062 0x2d0c33683850772 0x58440385290a4a 0x2b5424984b108fe)) (q (w 0x7940f6849913de 0x119454b87628313 0x7940c484cd051a 0x14a41c28a368313) (w 0x114c4a148078a4a 0x201c005882d152f 0xd545a884e70372 0x12c42948399072e)))) (q (q (q (w 0x126419389ef091a 0x201a273cc1f03ca 0x133454b87d119c2 0x2de460f818909ce) (w 0x128a0c4c4c703ca 0x12c4611832703aa 0x1c143808715152e 0x62626381ef0312)) (q (w 0x1e74273c4cd152d 0x62626381890f1a 0x211c23b8d2715a5 0x10542c1855d0ab6) (w 0x1f043b4845304da 0x1e5c3c287a70da2 0x7bc38787df0fba 0x105448f8b0c898f))) (q (q (w 0x1c143c687ab04da 0x254a403c77b0f5a 0x2e043e74b0d898a 0x10546064b7993de) (w 0xe643f28c0b072e 0x2de42588529152e 0x130c5864c0d83ca 0x9c1a9866c8987)) (q (w 0x26d424484c3152e 0x177456544c383ca 0x11441908a429847 0x160c23b8a530aaa) (w 0x1f8c13684151122 0x1b5c3e387750fca 0x13142948a970732 0x7b40f28c0d0986))))) (q (q (q (q (w 0x188c1ab852e8987 0x15442ad8ad30c2e 0x211c25885810aba 0x1e6c41b8453152e) (w 0x1d443c886c70f3a 0x201c5648bef0986 0xd4c58644c3898e 0x840c484c28a5f)) (q (w 0x6262e6817b0096 0x1a5c4f7840b1521 0x137c62285368987 0xc7c26484a908fe) (w 0x1f2c505840b14a6 0x1e9c3ed83c70986 0x17c438787970f0a 0x1762f88a9b00ba))) (q (q (w 0x5940b484ab0f95 0xaa410884df1032 0x1ac425880f9054e 0x153c09c8b810b5e) (w 0x105413685831a66 0x17438787dd0f2e 0x344202ec1e503de 0xd342d98ba50706)) (q (w 0xe0e5bd80470a02 0x794025818900ba 0x1cba02ec5cd0042 0x12c45c089ef1552) (w 0x6260f7872b152e 0x11c280834d1749 0x1c840c4873116f6 0x1be438d872b0e3a)))) (q (q (q (w 0x7942e6805d0032 0x176025802103de 0xd3617182dd158d 0x130e1e38a9f088d) (w 0x1e9c2298d510fb6 0x7bc39587df0f2e 0x3e409545cd8172 0x10541a6891e8be3)) (q (w 0x1b243aa87a90f56 0x185e3bd87ad0f42 0x1e1c3c4841515c5 0x10541a685849523) (w 0x1b4c3e187e11553 0x1b3c55487d6958f 0x2b1c1e389d50f7e 0x114c2588a911a02))) (q (q (w 0x25743e84a91952e 0x1f8c3f284150d2e 0x123c30b8a910f16 0x107c27886049523) (w 0x2fa42cf89e50846 0x1e646148cfb1142 0x1e343ca879d0f36 0x2a443a887910d8e)) (q (w 0x2e40f2884317ba 0x10541a688d4883f 0x2f74211c72f152e 0x1c9438e87210e62) (w 0x107c00c86bd0e32 0x1742e681e703ca 0x107e0bd804b0042 0x130e05c84c30fc1))))))) (q (q (q (q (q (q (w 0x10542c282e312f5 0x114c54b84b10986 0x302c2628a508987 0xf1c20a8403063e) (w 0x185c26187e30fca 0x2a5a261c0b91aa2 0x1e6c614834d111e 0x1b1c3c687790f3a)) (q (w 0x79c26187510f22 0x3fe07f80b91aa2 0x132c2c983fb01bd 0x108c1fdc285150e) (w 0x1c743908731136e 0x1c64392871b0ca2 0x107c07f80190d7a 0x79c0f280b90b9a))) (q (q (w 0x5ec025802103da 0x2a7c45940ff80ba 0x1e5c3d38d510fb6 0x107e05c81ef0e56) (w 0x1d5c32e88570dc1 0xf1c68789d48847 0x7ca261c6690cb2 0x3c3a784cd0952)) (q (w 0x215c1fd800b0606 0x8440b284230986 0x2dac439825d04be 0x21b2005c48f050a) (w 0x105442882e31446 0x7ce0f2865d0f56 0x19942618a2d1165 0x105446c44238cd2)))) (q (q (q (w 0x1db43e187e10987 0x17360f287870da6 0x22cc436c0e712a9 0x2c0f984230b9a) (w 0x2e05c81ed03ca 0x89400981010255 0x2e43a98d1312f2 0x2e05c88430016)) (q (w 0x1c8412684c30e5d 0x1af438c87250e3a 0x107c0f2800b0032 0x12c010805d01fe) (w 0x3fc20f838302f6 0x7940bd804b00ba 0x324463d400b8042 0x183c1b1402191ce))) (q (q (w 0x13dc27a8a770b82 0xb944c9851d04ca 0x861d180211506 0x1e9a02ec26d05c9) (w 0x3fe3bd87a51ac6 0x7ce3c184eb0f09 0x1b443e9809d0e1d 0x11dc0f98d010746)) (q (w 0x16942a785930816 0x98c07f8453199a 0x843d340ff85ca 0x863bd87a10d92) (w 0x1f2a0f9c4c90f01 0x14240f989ab0992 0x16442c984b10816 0x33342d2854f09d2))))) (q (q (q (q (w 0x98c2ba802108a6 0x26aa010c2ad05ca 0x1c0455a8ccd14f6 0x3fc01087050e1e) (w 0x8615682e504c6 0x3fe0ec88fb1991 0x29dc07f824b080d 0x102c23b8451089e)) (q (w 0x3e428e84b10b2a 0x1f7c3c586b70746 0x98c01087150f5a 0xab4174813905ca) (w 0x16c69a40218aea 0x8402541f3950e 0x102c558858e8043 0x33341d189ab0a9e))) (q (q (w 0x1de43cb879d08a6 0x8615680210f1a 0xc24126c1f311fd 0xefc1e387db0a8a) (w 0x153c229878513aa 0x9321b1c7a7199a 0x1ac41b187d314ce 0x33342a5854f0272)) (q (w 0x1f7c3cb87a708a6 0x840f281ef11ba 0x34f2010c2ad0096 0x3e407f80310416) (w 0x1c14353865d049b 0x27bc35643638a1e 0x33342a78d1a883f 0xb9413183630847)))) (q (q (q (w 0xab41748d690282 0x19b4131824c86c7 0x4e40a082e50d6e 0xab41b1871505d2) (w 0x5045c2424d8a1e 0x1194205820b0cba 0x1d5c14684cd1352 0x130e032866c86c7)) (q (w 0xd8a126c24d0095 0x7cc4d444e789ce 0x139c33682d90eee 0x12c12681ed03ca) (w 0x231c35a40218042 0x1c1413687aa83e7 0x1c041368788849b 0x104c4e7851c89cf))) (q (q (w 0x5a44d584f70746 0x9b407f86d50fba 0x1c3c41d89aa89ef 0x169424b823f09ee) (w 0x7cc07c8453199a 0xb9427382e90272 0x1c5413687e489ef 0xb9441b824d09ee)) (q (w 0xb9227bc4c7055a 0x183e6b485cd83e6 0x31d433584c51a39 0x11da392c0ff04da) (w 0x193c41d820b12b6 0x114c2d284e90e4a 0xba40a082e5049a 0x183e156860f01f2)))))) (q (q (q (q (q (w 0x183c38a805d0fc9 0x1054352460f855a 0x131460647258d6a 0xc7404c80e49087) (w 0x196c1db80310336 0x1c940f688430ea6 0x11ec23b81390816 0x13a429389570732)) (q (w 0x2fbc56485a5152e 0x794156880708a6 0x137c1e38af88e4b 0x9c07c87e308fe) (w 0x1adc441852512a6 0x1ae45c081390962 0x7941568c0d06a6 0x1ddc3c587150f3a))) (q (q (w 0x1eb40f6866d0fca 0x8427b860f0e4a 0x86005817b0096 0x14243958c210e4d) (w 0x164420584b11356 0x9b4274872f0b26 0x1ca417285a504c6 0x3334229809d0a9e)) (q (w 0x1c7439087310312 0x6435e87190df2 0x2c156804b0042 0x2765f886a68043) (w 0x102c1e38a2f149d 0x16442ca86b30a9e 0xe8c28e84b1131e 0xb9435886a304c6)))) (q (q (q (w 0x31ea0c4c2e90272 0x1c3c34c84f78272 0x13dc3524509855a 0x27428481890f2e) (w 0x17320c4c2cf055a 0x115453a44f797e2 0xab40c484f68a13 0xab404e4189859e)) (q (w 0x504174409d859e 0x16442d48d1f0c96 0xb3c15684cd051a 0x11e420589a88b9b) (w 0x173409c84550c1f 0xab427b409d813a 0x12c0c4809d059e 0x181413285c0813b))) (q (q (w 0x103423d839b05ce 0x1f04368870f0826 0x62635881390ed2 0x11e227bcad50f95) (w 0x202c35881390312 0x79c0f787970f0a 0x13341468c588313 0xb9a35cc1e50b9b)) (q (w 0x1a8c27387258272 0x1a9c12687249087 0x2e02439c2cf055a 0x223e20a84771272) (w 0x22ce1ad81d309b5 0x22c42d686af09d2 0x1134463c5830a9e 0x1a640f98415111e))))) (q (q (q (q (w 0x210e42181e50d6a 0x2dec55984b116f1 0xc4539807891ab 0x1f5a46cc4150cd6) (w 0x11e246ac26d11aa 0x210c09c845511b2 0xb3c0f281ed10e6 0x20dc3924843855a)) (q (w 0x62435c88430d4a 0x5ec02582cf013a 0x5ac4d5409d855a 0x294c396416b8746) (w 0x14742748a77132a 0x114422784711326 0xa3463d816b089a 0x6261d187210aea))) (q (q (w 0x62402ec05d0e5d 0x1c7439586f9055a 0x1a6c5bb89f08313 0x17438d83da8e4b) (w 0xab40c480650ca2 0x1ca202ec71d0df2 0x16b445884e91166 0x223c22685830a9e)) (q (w 0x1734397826d082a 0x1740f281ef0e56 0x6437c871d0e42 0x84005804b013a) (w 0x17626485908043 0xb6204ec565051a 0x2c0bd80b90be2 0x63c69c41898042)))) (q (q (q (w 0x2e4689828104be 0x2c0bd8189059e 0x257c39041898042 0x34c442042d98e3a) (w 0x211c23b839b0b9b 0xe2c03945f18ab6 0x1944370818b0062 0x1cc438e871b00ca)) (q (w 0x5ec025801905b2 0x62405c828504be 0x215c1fd42d98042 0x194402987248717) (w 0x1c8438e80b900ca 0x6416c872f082a 0x2c0bd804b0312 0xf04195400b8042))) (q (q (w 0x16ec2e085fd0c0a 0xac415780218966 0xb945c083af0752 0xbac3bd844508ee) (w 0x2ab2029c26d082a 0xe8c23d847d1502 0x157a0c4c1130f16 0xb6649083c70782)) (q (w 0x18f40d484f506c2 0x336c66685a50c1a 0x114c2dd85d91926 0x1dec362877f0f16) (w 0x16ec50385b486c3 0x6ac49e455f802a 0x2dfc1fe89d48bfb 0xd840d18cda8c1b)))))))) (q (q (q (q (q (w 0x157c31243618f16 0x6a40d182190492 0xa6c2b88aff02ba 0x39c07b83d5053a) (w 0x2a1c02d8d4515da 0x12c42c8859507e6 0x147424a844d06fa 0x2c541d1899302d6)) (q (w 0x98c16f826506c2 0x5042ba828f0032 0x2dfc46f42198312 0x6ec4008a7709ca) (w 0x48c07b80d900ea 0xfcc543805b1a8a 0x16542268377089e 0x15d4147816b0b22))) (q (q (w 0x12c427487770f5a 0xa343c583a30a3a 0x206c3c5866d1326 0x50414780190432) (w 0x5ec025800b0312 0x114c131816a80eb 0x1c1438087151036 0x2a1a03ac00b00ea)) (q (w 0x3662c984fb06d2 0x3334229854f0b4a 0x362091c7c10f4e 0x3660d581a30a9e) (w 0xad466d85a30b4a 0x1dfc3a7878b08a6 0x98c132877b0d8a 0x48c21183628313)))) (q (q (q (w 0x336c0ae81ab0346 0x48e005804b056a 0x48c3ef8b070985 0x98c1328189162a) (w 0x12c005828f0032 0x1ddc583412380ea 0x1f7c261828d0313 0x48c40d878b0433)) (q (w 0x48e03a804b0016 0x98c2a789ff0b21 0x114c15a881b0b46 0x1d409187050e2a) (w 0x114c2a540758016 0x25b2091c77b0f16 0x1d5452142498826 0x116c22f87a10d92))) (q (q (w 0x130a1b0c54b08a6 0x9241b087df0312 0xb7413282e30246 0x1e1a091c1ef04c6) (w 0x317463182110a8e 0x1e0c2fc854f0f02 0xad460f85a30982 0x1e2c3c28453152e)) (q (w 0x30fa1b0c1ef0ef6 0x102c543847700b6 0x114c666854f0b26 0x198a1b1c6670f4e) (w 0x2a5c25884c113de 0xd8c58381ed0cba 0xa340f681ef03ca 0x48c1b08b15056a))))) (q (q (q (q (w 0x2c147801900ea 0xd8410c817b0096 0x2c14780190246 0x48e025807503de) (w 0x1c5438789ff152d 0x1d40f781230e0a 0x4e435140758096 0x2c540b580d88247)) (q (w 0x336c2d185a504ca 0x1a6435586950d46 0xb9409c82630d6e 0x36642f828f05d2) (w 0x8663518139177d 0x250c5da84b1083d 0x13a409c86990d62 0x7bc0f285a50a96))) (q (q (w 0xb9c124823c86c3 0x4e458b810b0782 0x1eb435b80ed155e 0xd8436b87c70eea) (w 0x2e0c06c81e70432 0x64025807510be 0x131a03ac00b051e 0x1e2c273881b1592)) (q (w 0x13941aa82d881b3 0x68c2ec87d70c7a 0x9b40ae81a10356 0x333411f849719b6) (w 0x17c4389410b856a 0x42c35d86fd1076 0x33342d2849709d2 0xad440d824d08a6)))) (q (q (q (w 0x12e42288bb88217 0x5a450b42199356 0x1c5430e823d8baa 0x24d211fc7c70dae) (w 0x211c23b823f0526 0x1b5c3e387750432 0x86c1e3853c847f 0x9c3f1847f05b3)) (q (w 0xd861a9888312a6 0x113c4ec87d10416 0x8643ef823f08a2 0xb9425882b1055e) (w 0x1f9413684151702 0x1f1c3ba87ad0986 0x2c5408587150dae 0xa3c00c807501b2))) (q (w 0x2482085c04b0016 0x2ff41ab848911ea 0x104c3068ad9142a 0xe641db8a8308ee) (w 0x13a43b8866b0a4e 0x33342d2888f092e 0x8fe0f282b508a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,7084333434758779904058),(12,12886425686),(13,12483739734),(16,90553272462162998081794106120263878185722773827321890),(19,1044962122311205058),(26,954875284208885897),(32,168796670681530297930579578665281012326406),(35,1139543212648169648),(37,1425454),(40,463919145969901590),(41,189334250086883387279989932504063202107765248395444258),(46,136905574113464),(48,7121289951310011310127),(58,5111783772295161203236322226741313),(67,205517995937372217347250667526),(74,116010960470195),(78,1139547611231740057),(80,79170609209391),(82,1139547611231354985),(88,9664380975),(90,8966135534505979953305),(104,71031291813405978875093145),(105,76473745663652073382305871),(108,623996739915699500437438160943),(117,72842245180744792216436761),(126,846779546028187787),(127,56523185718672083380461606),(133,5111642645921535453301124387840048),(134,1094503917570801798),(136,121506773516437),(137,4612194960923368480800),(144,12953452697),(145,702614873418768417),(170,720658407778377778),(177,1819509228529090594),(181,75262421181789881621930032),(183,1324087980348203014),(184,1324114368627269638),(185,2434136767347830231678982132613144),(189,105564794527897),(191,544997684231815238),(196,9298280541960329633916),(210,255923412799412638828144482296189241647142),(215,481939041164943371),(216,163425616307353245215308726278),(228,508955142176112657),(244,1085484072456175761),(249,9150404801458388541468),(268,1349348909589096890073656330465431196623274018),(272,307042983687564127608225759266),(273,601709890642780653209315942553),(276,626472922447477925940227072048),(279,292766964819165209),(286,18611321841606976197252992740429717538),(287,12656157514474799239013218278588123548969197830650601392144400),(292,436896997912944672),(294,1116992769186340921),(304,1089973376687194258),(308,76473745663677917744824473),(316,3984978655114472939567),(319,134156727894228),(325,1121502422637977753),(348,1085464822747357231),(364,4243192539750297198647),(380,134156727779427),(391,14794739153262386675778),(395,9335142504913780211913),(405,98531217830747915955060808),(406,1089973376754573487),(407,15436677319),(408,9335043396577268531256),(412,2103176550423162380330),(419,76473708738664575417204924),(422,170161290062386623195773580337697415069730),(425,1085494517279621265),(432,2810221965768867895267216374458462445215637559),(434,139104933011672),(435,1058470169796755611),(438,51132592922694),(439,55314259881071643736801327),(442,508960090381090833),(446,1134986277444886544),(447,129207784546474),(449,1139543212648005808),(453,42041886283435012336624115646599446673),(486,1103445137201520695),(487,265738769448411174),(488,16174735535),(489,18943588250980033960444703679491620898),(490,14228807826),(493,9335174030108419891345),(494,112434676557185976996626482),(497,436899197002973213),(499,720658407778377770),(502,133605830836370),(507,5132036456827955874179118749048848),(509,616566984871896539324799459478),(533,6789226065827920838715),(535,76473745663652078550220953),(539,16644776088),(540,20605488388510002600252167781001789506),(546,76471494611385897558933537),(562,76171514199765411928932528),(577,194620672491619),(578,194621209362531),(579,194621209395299),(581,8375664079363223412871),(582,16242229475),(583,16242262243),(589,508966138030718993),(590,6789226065828122165307),(605,1621357445551800392),(606,9187302795410363875387),(607,1621361844068098120),(609,1134986279256711215),(611,623996742055904629401433022511),(613,75264524556529478338543769),(627,1116992768381034553),(635,594280736224122446237604962351),(636,13429788193594314407980),(637,277331515939669825596508438562),(638,2515288693821595332952751874785324),(639,5132046386646096546584937257738385),(644,4169401059855294529565),(646,1135039063265132714),(650,36574175444400737622622240),(651,7084058690442968703023),(655,102265319989334),(656,117269494144201286700400674),(663,8966203116541158228113),(671,563013181447299101),(673,97311141593120),(688,13724936101522781667380),(689,13724936103172250435636),(694,1139547061408858300),(697,1135043461848514738),(701,122408351372412926619615298),(708,98410049232934),(715,1121523865061097589),(718,37783101264010968482316320),(723,9335174030110232223920),(730,14351864145614343323654),(731,75264598447103406402150460),(732,14499438098204019736582),(733,1747451634491162658),(734,14942159955973048975366),(735,15089733908562725388294),(736,1842027226665943074),(738,3186967),(741,517972787932577842),(742,136128234736234184260452964292328853725218),(743,3350811),(744,3318049),(745,3350817),(746,1769969632628015138),(747,1787984031137497122),(748,1805998429646979106),(749,14499591248083033849922),(750,3187043),(751,1139547611231617208),(752,3186983),(753,3350823),(754,247605539200129040543652265994),(755,8929021365024385925136),(756,9335137998562622144688),(757,3350833),(758,14352080331592878678034),(759,1135043453593067613),(762,53332555776029),(763,3350845),(764,15705358563),(765,2028448957264014187361744988487686),(766,3948044634570407501871),(767,14647165200672710262850),(768,508963939007717424),(769,8966176081197418266670),(770,15052993570294320398402),(771,3285347),(772,12064621030353373036610),(773,1139532215182966941),(774,32342160285477393178165327),(775,9187564000336702832672),(777,3187027),(779,5111781311523297655858221594058796),(780,869298093920854161),(783,2515266406971510306941989988876316),(784,544971293066715168),(785,14942313105852063088706),(786,124804368777350),(787,80273610948643),(788,80273610948709),(792,297139463225707137219013705794),(795,97318524026966),(797,1035908187906162790),(801,1089951383434608754),(802,1080944184179867760),(803,702641815480746012),(806,581901640867029506854004924471),(843,4243215057748501389391),(848,1053922586415644778),(860,9335174030108084346929),(865,657604719695413264),(877,87971467542667),(881,76473745668182069678317762),(885,436896998114123801),(886,626472924366164548418442690754),(887,465521976517774797329270169638),(888,123616834470152191827386402),(890,106115490054301),(891,106114617417881),(943,122408203798455938494070850),(1011,783705507583754289),(1012,13429788191944845393964),(1013,864786793550454801),(1014,8855301942176215605295),(1015,508960089509019718),(1016,1117024657036886086),(1017,121510599205058),(1018,1117019159009239136),(1019,1094503917638443206),(1020,544999334170386520),(1021,136903694680231),(1022,247613398103517356856889933858),(1023,12282380438),(1025,129205167055014),(1026,7084112727590109184032),(1027,5111781311224202178973941583192111),(1028,508942495779250208),(1029,1080949679992873053),(1030,121502545084448),(1031,6752310054181652938822),(1032,544988887064903712),(1033,88518807003216),(1034,36574175444396339576045600),(1035,8965991420966902775942),(1036,544971292731129894),(1037,562985691509096496),(1038,563016481123033141),(1039,1139543212648366288),(1040,1044962122311065775),(1041,1139547611231568050),(1042,851266649557827642),(1043,80273610948694),(1044,132504104665248),(1045,80273610948698),(1046,1134987379708313724),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1050,819735405792378934),(1051,1116998272918667321),(1052,1040432131183337622),(1053,136351656386614),(1054,1116998272918749241),(1055,1121496924475826326),(1056,14315123807345938333762),(1058,136347227299896),(1059,544988887400439881),(1060,1058448728581857446),(1061,1139547611231699122),(1062,1094504467595583658),(1063,127005875372207),(1064,626470504595802672282905280568),(1065,1139547611231748312),(1066,100616052621465),(1067,1139543210634641553),(1068,1044962120432017583),(1069,127005875364010),(1070,1089997560506671187),(1071,1134992872366907451),(1072,562985690770702365),(1073,42041886283432593488581453538317017147),(1074,15503745190),(1075,80273610948686),(1076,1053905541636317280),(1077,102816149790859),(1078,84122707042331),(1079,12953444518),(1080,12953510063),(1082,132505715417264),(1083,1012659133566734209357168435218),(1084,16912711773),(1085,4612167953619255418909),(1086,292764765259038737),(1087,6494024117452704669832),(1088,132502963200105),(1089,1135039612953886896),(1090,1135039612953501872),(1091,1035927975893524519),(1092,626470504595802672282905272376),(1093,2028404386284037923462672724082694),(1094,247607957051759257103510880262),(1095,596740296136165301770005258295),(1096,544998782736703544),(1097,6752197464743073595478),(1098,103912238383212),(1099,828750302836629639),(1100,1116998270905163831),(1101,9298028310144627376284),(1102,9150639005139001606187),(1103,102158438020457321854566470),(1104,563016481593065532),(1105,463924642386993199),(1106,1116981224716836919),(1107,544971292731113504),(1108,1139543212648317098),(1109,1080916691489529873),(1110,129205167063215),(1111,139102985822269),(1112,1139544862318485724),(1114,136355885498585),(1115,139102986403957),(1116,76471494584361000857124890),(1117,1433770),(1118,517946946456313882),(1119,9298023757610289201184),(1120,1116981224045748279),(1121,11745411217),(1122,9334899240155627520048),(1123,2821372336372769851675399036493443356342738972),(1124,5132046373648815491341559991377975),(1125,131951059804241),(1126,134698295296056),(1127,76473450479729091858415686),(1128,684599925757370391),(1129,1135040155125456974),(1130,2821381867768672737943465384037954421822775343),(1131,8892267489015641079864),(1133,8560226104488653357120),(1136,91812979466262),(1137,563012083009683516),(1138,4612122917624860639257),(1139,563012083009585200),(1140,7084252354570109820987),(1141,62128917233745),(1142,96768768565387),(1143,75264524579050225254211729),(1144,16175169744),(1145,1103501219409182857),(1147,9298280542513307254996),(1148,544999332425170969),(1150,136903694680169),(1151,16712106200),(1152,136903694680241),(1153,129204361674891),(1154,684627416971264024),(1155,12953551008),(1156,134156727500899),(1157,1094477526070509718),(1158,1094477526070542490),(1159,139104060383445),(1160,1035875196986581031),(1161,103908211359776),(1162,14564253830),(1163,508960090112655377),(1164,133605831188693),(1165,139101174431901),(1166,1094498968359362743),(1167,563016481593032760),(1168,563003285842837578),(1169,517964540790104090),(1170,2028466290842674116885172300431366),(1171,127007620407462),(1172,562985691307573277),(1173,100063276326966),(1174,1139547611097211064),(1175,563012083009732682),(1176,1121528813870252208),(1177,1139547611231355057),(1179,2028466291749516060052333485178886),(1181,72845455022300008735309849),(1182,481939042305957930),(1183,4464621029226963206169),(1184,563003285842771994),(1185,72846340484034894917804081),(1186,508966138433773641),(1187,26587602586654101754553393447250026530),(1188,128108608635078),(1189,15503999174),(1190,133606435250374),(1191,76473745663655377353769117),(1192,436896997308817433),(1193,1094503917638443208),(1194,84672664223889),(1195,132506990485680),(1196,106115422896285),(1198,132506655146167),(1200,1121528814205984976),(1201,508966138500882511),(1202,436899197539844125),(1203,563003285641101341),(1204,436884902009831449),(1205,3948067152569081397327),(1206,436897547668758560),(1207,106115221422225),(1208,463919145969926223),(1209,121502545149984),(1210,10738679831),(1211,127005875183766),(1212,12282175623),(1213,563003285842886688),(1214,869297544769020057),(1215,8275470735617473646983039240699970),(1216,114904267309126),(1217,29319808788901229815406618),(1218,1139516820946133145),(1219,544983387359035417),(1220,436899747295928345),(1221,1121530462130856089),(1222,562999985160208413),(1223,1139547611231748280),(1224,136904768684215),(1225,4169450602749730758703),(1226,1139547611231781084),(1227,136904701657304),(1228,119303521927248),(1229,100617193570454),(1230,1040441478105342051),(1231,127008761127095),(1232,6715177846115918069792),(1233,1393959929388077116453983849704481997908934722),(1234,1085494518957539522),(1235,14351864154961266040838),(1236,136905372663961),(1237,508960090381549647),(1238,4464621029227030569039),(1239,4464404830053214715921),(1240,9335137998014409965762),(1241,132506722107577),(1242,138555110088899),(1243,1085496716571312273),(1244,4169428084752130891850),(1245,136904701575351),(1246,8523220016997251612704),(1247,16644776141),(1248,106115489988765),(1249,463924643528040486),(1250,1139542662825082997),(1251,436884901674221593),(1252,1085473625417687185),(1253,562985691509047338),(1254,76169041687463665823301664),(1255,297137347494842340577020051490),(1256,116560246309013),(1257,292766415130460189),(1258,481935743771099215),(1259,139101174210617),(1260,2454431560583041301546289728946210),(1261,1053945679448522926),(1262,8633918497494601515146),(1263,132506990731457),(1264,133605830336595),(1265,103366643826845),(1266,15089999657227778498594),(1267,616567590330745831199848407087),(1268,16617114724944771795730637837180223498),(1269,124806851911818),(1270,20106865608529699711243525526577840162),(1271,3837386685927263756335),(1273,1040432681274515591),(1274,4280162587991869898775),(1275,69517071955980309653545007),(1276,85218258731082),(1277,601675432936124829964601581606),(1278,133603012305043),(1279,1121524412534620214),(1280,1085473624947343376),(1281,1139516821147566234),(1282,98414009008210),(1283,5839020054),(1284,106114684551321),(1285,136904701575321),(1286,544999332492271641),(1287,16617195862012337906097615151594356742),(1288,4888496501716447139873966791254063),(1289,134705409056850),(1292,277330306866276256178634063906),(1293,309519165997517732023196090402),(1294,563012083009781840),(1295,14564253847),(1296,9335151511563212128460),(1297,114905475383328),(1298,136903694680181),(1299,562985691509030944),(1300,468430992672743503),(1301,76171514204269011489194167),(1303,4280162584141565976599),(1304,1085495067505336465),(1305,563013732679901276),(1306,136128068501605072126751667837006543773702),(1307,1121528812058198169),(1308,1349331213576545571999998492754861109274738717),(1309,1094478076094898330),(1310,132506989699153),(1311,8966180598543021744322),(1312,8929066404873044705419),(1313,16617053857906804223007045228454862882),(1314,48384350740487),(1315,14351864145614947368966),(1316,1094504467595583690),(1317,106113610752145),(1318,401447),(1319,517963990832963606),(1320,127558852591799),(1321,517963990832963654),(1322,4464580488581832122401),(1323,1139516820409286813),(1324,73449401725068866288173190),(1325,702640713217089569),(1326,101167351947411),(1327,1085495067505197165),(1328,136904768684225),(1329,37783396411922195417628704),(1330,213862662848611),(1332,16617195862012337906097615703833329682),(1333,1094477526137757862),(1334,76472675203001665288863776),(1335,307044495029306091029836169250),(1336,101709188136992),(1338,508960090381475872),(1339,36271648796553706618847303),(1340,1089998115900416135),(1342,136905572950073),(1343,75264634719018382139031584),(1346,1044962122311344322),(1347,1121515617918664857),(1348,1121502421899804825),(1349,1139547611097555160),(1350,7969817686545534206097),(1351,76473745654662473696542925),(1353,4611978784842115850287),(1354,1121523865061171353),(1356,562985691509096480),(1357,1089974476467519658),(1358,1058472918978617519),(1359,10738647067),(1360,10737639447),(1361,2214813719),(1362,1089973376754573478),(1363,16617195862012337906097615153003773975),(1365,309521584144435491191459954722),(1366,75262421181789881689120816),(1369,1139543212648358064),(1370,57128644878783260614418486),(1371,819741454247182390),(1372,1116992773347090489),(1373,1058448728716075162),(1374,819750794995089425),(1375,136905574113473),(1376,11812593707),(1377,1058448728715903115),(1378,626472924181620532192956620953),(1381,117269494144196338226946082),(1382,307039355139028688265558638620),(1383,1121528813870317752),(1384,292766414929133593),(1385,122105197422654854925770786),(1386,3800470679781707800623),(1387,563016481593114706),(1389,133605831155925),(1390,132502896590993),(1391,1058449279075868826),(1392,8966176092743431454914),(1394,1053944579131490442),(1395,132502896558225),(1396,129207784259722),(1397,1094478076094660755),(1399,106115221553297),(1400,127005405601962),(1401,103366643761299),(1402,11745443879),(1403,9298280541961001042096),(1405,8523413684425008275478),(1406,873796744135131270),(1407,8966135548799832473746),(1408,106115489988753),(1409,1040432681274695830),(1410,684600475714592801),(1411,9298280541961001042065),(1412,5755816532299695390737),(1413,36998029191037158780232007491029696980681595936834),(1415,8670987639222433071242),(1416,1040450824424702118),(1417,648580475258585169),(1418,7195067958344651825231),(1419,436899196801646618),(1420,4280162589091381600311),(1421,136904767873113),(1422,517946396499173414),(1423,4169256924873861890073),(1424,3652689537965578338310),(1425,2213875028714240466983),(1426,18136064262251954406039599),(1427,79171280298031),(1428,76473745654648175749447696),(1429,100615448510550),(1430,100065759912075),(1431,75264524660106771001712785),(1432,873799495061913738),(1433,1035927976296177703),(1434,1121528813870399654),(1435,562982392705753130),(1436,84122774093914),(1437,100615380688935),(1438,1121528814205796553),(1439,1139547611231699156),(1440,139104933011682),(1441,136905574211810),(1442,508963937799503889),(1443,702630267789516861),(1444,136905574121649),(1445,127008761249931),(1446,1040455772428394696),(1447,891803995953234055),(1448,102815075868819),(1449,103366643761291),(1450,9150233632238566301712),(1451,12416581807),(1452,1515695),(1453,5903647236803349512281),(1454,105561237168192),(1455,127008760971398),(1456,1035933472713662528),(1457,1094503917638443174),(1458,105560029061184),(1459,12416573610),(1460,127008760971335),(1462,42041866001023595258974945004157804591),(1463,85221144526906),(1464,9187577539179641766041),(1465,1116976276981891161),(1466,76473745663652078550229145),(1467,837755298839748666),(1468,5030607065559335910252632764506159),(1469,1139543212648366256),(1470,34458149445222360280301602),(1471,481935193277063238),(1472,4464580493531110973495),(1475,9664413743),(1476,1139547611231781052),(1477,6493974575657780330632),(1478,2028466291749516073564784185065478),(1479,1139544862251368636),(1480,11812593799),(1481,127005338452103),(1482,936845490254979217),(1483,1058470169796796554),(1484,1058470170803527855),(1485,129205167136943),(1486,136902151110816),(1487,544997683828563985),(1488,127005405601927),(1489,96768768532615),(1491,136905573728423),(1492,1135044011536875687),(1493,117112015749264),(1494,544997684567400496),(1495,4464621031976145002543),(1496,134705611301043),(1497,1139516821147680944),(1498,1121528814205984944),(1499,1139547607875936432),(1501,481935743771074586),(1502,9187307274266684833842),(1504,1121529913650503846),(1505,4888370236063459043312393121046561),(1506,517972787932479526),(1507,10201538649),(1508,136349643120727),(1509,84122774093878),(1510,16644243545),(1511,106115154444448),(1512,83569393999950),(1513,1053925882802675799),(1514,1089954680358510679),(1515,129204428857483),(1516,15637807279),(1517,1908911),(1518,1135044011470176432),(1519,508966136890007569),(1520,127555698098265),(1521,128658095595687),(1522,3579078226799514755146),(1523,58639839069350577686372486),(1525,76471494575357100204613680),(1526,4464634536726639419447),(1527,623996742092798117548852166705),(1529,436884901942657053),(1530,563003285641371677),(1531,9335119983613550919734),(1532,14564303000),(1533,12953264273),(1534,129758144512204),(1535,517972787999858726),(1536,1134986279256858705),(1537,702640713217220636),(1538,12282364079),(1539,468430991934480422),(1540,14027415690),(1541,1135033558256771143),(1542,2810231495170502654206560619238256500558667823),(1543,7084252339176946802713),(1544,792729752423284875),(1545,79172421288017),(1546,648571678896660496),(1547,134156727894237),(1548,75259875414005870571700246),(1549,1062978719843827886),(1550,134700376170642),(1552,1121530463808970936),(1553,107295856132375647535620130),(1554,63228361768982),(1555,133047350132758),(1556,1135040155125456982),(1557,1089997561311977543),(1558,9298276039463032807607),(1559,76171477315285562806436023),(1560,522480785270988887),(1561,1094477526137757873),(1562,9298280541961001115832),(1563,136902151209135),(1564,544999334170386488),(1565,163424406938721689829441093638),(1566,1094478076094898346),(1568,8965959894120512241802),(1569,18777373889419200718953653516160606242),(1571,136903225057464),(1572,123314123386407213708361757),(1573,73448811145479500027363354),(1574,1135044011537268920),(1575,1135044011537260737),(1576,517946396499173398),(1577,824242304827080728),(1578,100617059246230),(1579,98410317701146),(1581,468430992672481327),(1582,481918149437308975),(1583,7181434955),(1586,139104932995265),(1587,4243188036150669549590),(1588,4243188036150669795353),(1589,544988887400054809),(1590,8928908745346887942176),(1591,702641815480746077),(1592,47153494062834282639663137),(1593,684626314707345437),(1595,15772115119),(1596,9664462895),(1597,508942496047685664),(1598,265742617134940179),(1599,9298280541960531214511),(1600,136904701575361),(1601,481917599077490714),(1602,4612194984015730008111),(1603,114359947894924),(1604,869298093920878737),(1605,1099011913835569335),(1606,4612194984014454849553),(1607,87971266240647),(1610,123315045737123898500644930),(1611,544988886527975456),(1612,74960485185533728843595808),(1613,544999332492484681),(1614,136904701427878),(1615,127008761045158),(1616,7084234324780115484736),(1618,53332354408465),(1619,563003285641101329),(1620,1058472918575931567),(1621,136905372475552),(1622,684600475848540177),(1623,47283362340893),(1624,563003285842821152),(1625,477901983808778872989948846166),(1626,136904701657263),(1627,1121529913650503855),(1628,11745443889),(1629,508963937799643153),(1630,87971467542675),(1631,87971467567251),(1632,436899746691678225),(1633,1433643),(1634,1121530462466408600),(1635,106115489980576),(1637,15503589551),(1638,563013731606028348),(1639,563003285104230429),(1640,4612194972466428485649),(1641,132506722107537),(1642,13282196226605725794342),(1643,136905372598417),(1644,1116976276981907488),(1645,37781330205429361757511722),(1646,648571678695759951),(1647,153824247165813226898073070772647151149090),(1648,15571148995),(1649,436899197137412125),(1650,436899196936232992),(1651,136905372827824),(1652,1139547611231649980),(1653,9187523495984113320089),(1654,9335174030111305908377),(1655,12282355857),(1656,100617059352726),(1657,12282355862),(1658,70126220825228832932708416),(1659,9150269676429284474909),(1660,74959156884873875559202848),(1661,68725987057750),(1665,136902151209120),(1666,123616354697178088860827677),(1667,626472924402976957477844091037),(1668,9335169524304802873450),(1670,1139547611231772903),(1673,100617260572822),(1675,16617317549041412886029652667373289506),(1676,34760565381070958293868591),(1679,136905372827793),(1680,508960090113040416),(1682,1080943081916399648),(1684,9150404794861318774800),(1685,1121530461325639833),(1686,76473745663678470251954329),(1687,1089998115900424375),(1688,963145159215549246762631159842),(1689,76471494611385897223389216),(1691,8121000024),(1693,6493974569610130817105),(1696,4612231017210728603704),(1699,9335174016363987927223),(1700,101167351906441),(1701,5131915131752229028287354264494112),(1702,6493974576207536152712),(1703,549926714077301189170207503158583293763618),(1704,1094477526070403222),(1705,76473745663680669274734694),(1706,4464621008333423632416),(1707,292766964886396967),(1708,563009331076210741),(1709,9335174030105668362336),(1710,15503999161),(1711,614076294640067964114970304560),(1712,1121523866068074690),(1714,1121528813870399682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f945c084b106c1 0x201c606823f0986 0x79c0f684c717de 0x2c5408581e503de) (w 0xa3c00c807501b2 0x2c6203ac04b0016 0x1e1c31e840d0ac6 0xb7c4a785d908f2)) (q (w 0x1b142ba859904c6 0xabc158874f0efe 0x153c58c878681b3 0x13a42c78b890217) (w 0x11d428e851b0962 0x16c675423f8816 0x2e540c98c87032e 0x196411f84770732))) (q (q (w 0x1dec06c88090282 0x2c6206cc7850e9e 0x42c2d8423f8a9e 0xa34265436199d2) (w 0x11a4233844d01b2 0x3663a7877b06c2 0x98c4a7810b0b25 0x11a454380d905ca)) (q (w 0x1a8c3bd83610e9e 0x314206ccbf30e02 0x153c3d4821b13ea 0x98c27485af1712) (w 0x42e0b5899317d6 0x11e423d824912fd 0x2ca21b1c2df0b82 0x1e9c1b182eb0282)))) (q (q (q (w 0xac41478b150216 0x1d5436487a1055e 0x264c67687a68217 0x42c22685b309d2) (w 0xd8a085c28f162a 0x5ac36887c10ed2 0xa44127441f84c6 0x104c4e7429183b2)) (q (w 0x264c5f5851d092a 0xf402a44238746 0x13e41ab83790892 0x104c206860d0c0a) (w 0x34c423b403d88ea 0x17042e18635007a 0x1da402ac5bb0bae 0x56c0b484230f82))) (q (q (w 0x107c17581410522 0xac45f985750b32 0xb7c3074379855e 0xbec17e8396883f) (w 0x100a01ec475007a 0x34c4211c2fb05fe 0x170c31a803d08ee 0xf62dd85d70b82)) (q (w 0x56c01e83db0cc1 0x107c17582910282 0x2fcc2cc83790a1e 0xabc158828f162a) (w 0x14043ea44c38216 0x9e44c987db098f 0x16cc2a784e91632 0x130c2268ce90b62))))) (q (q (q (q (w 0xf6c3d3410b8216 0x2b459044c38cba 0x14f407880ef0346 0xf1c45c82991832) (w 0xf6c33444e58436 0x130c27287db09f3 0x152e1478b15129e 0x152c0b5847117d5)) (q (w 0xb940a0826304ca 0xf2085c10b05d2 0xd8c28782eb0282 0xac45f9859906f2) (w 0x8fc3594379855e 0x1aca2a5cce90b62 0x98c132842f09ca 0x152c226837905ca))) (q (q (w 0x1a9c35586950d3e 0x1c3a085cbf30216 0xde6131841f02d6 0x1c3a20fc28d02d5) (w 0x504327841f07b6 0x1c321bcc37905d6 0x13a413c899317ee 0xb9413184ca8a97)) (q (w 0x11a420f83790e1e 0x16bc2d9856b089a 0x42c38286990a96 0xa3c5f980d9162a) (w 0x3660bd804b0016 0x15ac09c82b314fd 0x1134305846d0d46 0x19641b085a710ae)))) (q (q (q (w 0x1dec3a787010f0a 0x1f043b487fc8217 0xe6c4d483618da2 0x11ec124840b081a) (w 0x7bc15782e108f2 0x34c3e9437983ce 0x99458e441f84d2 0x86c272829903a2)) (q (w 0x107e20f87da88db 0x107c146894f09f1 0x132e1478b150986 0x1db43e1840d1a2d) (w 0x11e423d82490da6 0x10be13182e3085e 0x1acc13480d30d5d 0xb9c132842e81a7))) (q (q (w 0x11b426580d30272 0x2c5426181e706f2 0x7bc0f6810b051e 0x131c20f40d383ca) (w 0x153c2748b1904f2 0x113467485b10b66 0xa3c58a84c301a6 0x7940f781ed0216)) (q (w 0x152c2f4870e81a7 0x42c58a84c301a6 0x3640f281ef03da 0x64005828f0096) (w 0x34e03a800b051e 0x14c15882af0479 0x11dc19e82e50522 0x2e0420a8d33088a)))))) (q (q (q (q (q (w 0x7bc464878480a7 0x1e24273805303ca 0x1d34362877f0e02 0x11fc56a87ce80a7) (w 0x1f5c3f08bfd147e 0x113430684691632 0x16cc3d586b50a9e 0x2fac27484150b5e)) (q (w 0x3665f983a31326 0xabc0b488471431 0xb9414884450562 0x1eac1268b81114e) (w 0xd8a085c7a10d92 0x9b43b887c50daa 0xf424b8844847b 0xbac148814102b6))) (q (q (w 0xabc1588bf3047a 0x9e45f68d08807b 0x16c42d9854f09d2 0xba45f98054847b) (w 0x1b543e2877104ca 0xf4172826d00ca 0x1562cc823d089a 0x9a60ec82470531)) (q (w 0xf417280550346 0x364085823d089a 0x11da01ec0530b32 0x153c226857f147a) (w 0x2fac2d785b30e1e 0x1c1441d87130a96 0x1e9a01ec053007a 0x290a02ac7ab1192)))) (q (q (q (w 0xe6c3b887c50daa 0x92420a80d9881a 0xabc170847908f6 0x11ec12480d88217) (w 0xb8c136826508f2 0xccc25f8b7881b3 0x119c305862f09fe 0x1f7433586b50baa)) (q (w 0x25c2148c7c50daa 0x18bc31184bb0782 0x1da456985d50736 0x211c69b84770da2) (w 0xa4420a8b811192 0x7b40f381ef03ca 0x84c5924291889a 0x36417381390522))) (q (q (w 0x15411e844d0216 0x1c3a02ac1ef03ca 0xf40f7805516da 0x34c1478053162a) (w 0xa3c00c804b00ea 0x2ec45d3403d8016 0x3dc574801313e6 0xad442f87770fb2)) (q (w 0x4ac0738a5d0536 0x5941b781d90342 0x2e412e821104be 0x6243364053850a) (w 0x7b425e82b50fbe 0x12c142805303de 0x14e01e800b02f6 0x1561d182190a39))))) (q (q (q (q (w 0x32fc07b89790025 0x217c3bb80b90256 0x98c2154075856a 0x2e403a80d385ca) (w 0x1144227860480eb 0x1e2c2e0810b0492 0x1b5c3e387750f5a 0x79c15782e1056a)) (q (w 0x298c20a8bc281b3 0x1e243c5878508a6 0x184c58541898ef6 0x12c42dd81631286) (w 0x160c2c2855d0ab6 0x1e9c1a684150a5a 0x1b243aa87ab0c2e 0x102c546423d8f42))) (q (q (w 0x1f74293839908ee 0xa4627484530cd6 0xe641cd852706c1 0x211c2ae855b08ee) (w 0x16942748291082a 0x79411e8453199a 0xa461cc88d6847b 0x79423c847705c6)) (q (w 0x353c1248622869b 0x25e4416424985c6 0x26408e80f501ee 0x14a41db83b9063a) (w 0x113c12485850962 0xd34226887908a2 0x1f9433687df082a 0x1f1c3ba87ad0eee)))) (q (q (q (w 0x3640c4823d0dae 0x7940f781e703da 0x12c02980b900ea 0x2c147801902f6) (w 0x842c24053807a 0x11dc16f83af0752 0x15fa010c41508f2 0x113c2d8854f13da)) (q (w 0x1054010844d08a2 0x1d65628d468043 0x2fcc1b786a30f06 0x1d3c05c8285051e) (w 0x1e141c5865881b3 0x3640f281ef03da 0x1f6a06cc0b90e9e 0x1e9c35888b916ea))) (q (q (w 0x1e945628d068313 0x8f614287570d4e 0x22e44318b750465 0x24c14d8189047a) (w 0xdbc114812b01ce 0x974108828f17e6 0x622114c0b9050a 0x8440aa82b3153e)) (q (w 0x7bc05c828504ba 0x1d5c1c5865c8313 0x1d9c1c586648467 0x16cc1cc880c847b) (w 0x2c821b1c501008e 0x137407880ef00d2 0x8f40d5835b053e 0x84415782e106c6))))))) (q (q (q (q (q (q (w 0x79c0f2828504ba 0x624119815503da 0x36411481e503da 0x2e4142825d0422) (w 0xac4157802081b3 0x160c16f84788043 0x16cc2a7844d02ab 0x843c285010b5e)) (q (w 0x1dfc3c48783082a 0x863bd874d0d8a 0x19ac019811101b9 0x16cc53a860b0282) (w 0x1dc43b986b509fa 0x104c20684e9092a 0x2fac4c9840b082a 0x1892019c0b90b32))) (q (q (w 0x32fc07b8ae912f2 0x5940ec81a10256 0x2e41b787d304be 0x1a82088c6b10502) (w 0x25e40958cbf01ee 0x1f820c4c6af0172 0x153c10885410a72 0x11a45fe8d1308fe)) (q (w 0x8a628080b90d6a 0x1134114841502a9 0x14042d785b30a9e 0x8401981110312) (w 0x2fcc1b780d30562 0x153c64d40218172 0x353c2d8847d0c46 0x114422782dd05c6)))) (q (q (q (w 0x10541a68851089a 0x1b143bf87890f0a 0x7bc0f2877b0e9a 0x4461708d4a8067) (w 0x4440aac2810939 0x4460f787dd082a 0x22243d582790fad 0xd8c22685b309d2)) (q (w 0x79417082dd0216 0x114422782488217 0x1b3c20a834d1112 0x1f5c3d287650f7e) (w 0xf9a0c4c10b03ca 0xe0c0c442298356 0xcc088810b0452 0x36405c802103ca))) (q (q (w 0x5ec025803d00a6 0x86005828f0032 0xce3ec84530f49 0x17ca01ec28f05a9) (w 0x91c13b86fd0b7a 0x1a40af8235010a 0x317414e81d900ce 0x27bc3e440538356)) (q (w 0x8401e800a81b3 0x6ac19c8c5c807b 0x44609c8a388217 0x6262d4850516e1) (w 0x34b4499887f0375 0x11fc16c87870377 0x1e0c01881891836 0x1d3c38086590216))))) (q (q (q (q (w 0x98c156828f0ef6 0x265452987d48467 0x113c22884e914ee 0x264c28e844d155a) (w 0xf6c3e983a302d6 0x5042ba87a50cca 0xab4172826305d2 0x12c44c78668847b)) (q (w 0x199c327851d05b2 0x1ea2124c65d1196 0x113468685ad079a 0x1e9c56a816b0f46) (w 0x10ec20142778e0a 0x114453b82e3872e 0x5ac28e8aad089e 0x1f6a19cc5750746))) (q (q (w 0x6ec19c870f05b2 0x11fc124803104ee 0x19a20ddc28f1836 0x1974327898f05b2) (w 0x11fc0dd8d1f099a 0xa3c58a81891836 0x8cc58a8053047a 0xba40a082e504c6)) (q (w 0xab4147804b0186 0x2e406940538aea 0x14e15680530377 0x1d3c32c83db0f09) (w 0x1f4c13c87a68467 0x8f42838d2a847b 0xa3c58a84e90b52 0x1f6c23f884a847b)))) (q (q (q (w 0xd6c108821b09ba 0x1e9c38781ab18ba 0x27dc38242498fa6 0x36606c870c84ef) (w 0x25ac24a888b0e15 0x27c50380d904f2 0xa64073815f0256 0x74c0338069053a)) (q (w 0x2ed4258839904ee 0x8f412485250a4e 0x3660f282ad0466 0xb6456a8d530fb5) (w 0x74458e42338e1e 0x86c0c4829904c6 0x11fc5a087db1836 0x1ae43d3870f0466))) (q (q (w 0x7bc156828f162a 0x62435c87848313 0x7b40f381ef01b2 0xa3c00c8053097a) (w 0x1c32029c04b055a 0x121206cc7d71702 0x16fc590862d042e 0x137417d832901e2)) (q (w 0x2dfc14e815f010a 0x6ac62e835b12d6 0x149c258839901b2 0x6260f381e50a4a) (w 0x8ce0b2809f04a5 0x2c7211ec19f01b6 0x151a124c21b1646 0xb8a13bc545012a)))))) (q (q (q (q (q (w 0x9dc2fc84ad063e 0x8f40c682490faa 0xee418e80310132 0xb9c23988c70a52) (w 0x223c13684b10222 0x1efc36780d9082a 0xfdc13c87d70eca 0x16a42d5854b0a0e)) (q (w 0xab4147818909d2 0x7940f681e703de 0xf941098a6e8133 0x223c2c1824918ba) (w 0x1eac12687a5082a 0x79438287a10d92 0x2c5404c411183ce 0x88426d4099851e))) (q (q (w 0xa741098451087e 0x1e240d58c5d111e 0x1b143bf87010f06 0x166415681110132) (w 0x2660f381ef03ca 0x13742a789090fb5 0xd6c2c182490422 0x105413681ab18ba)) (q (w 0x1e143e987a70e1e 0x7bc15680990fba 0xb6424487e08133 0x44623f8b8116f2) (w 0x20ec3898a5508f9 0x1eac08887888313 0x12c41cc81891702 0x14045bd80471836)))) (q (q (q (w 0x13da088c1e5051e 0x1f6c13b847f0912 0x9b42c182490a9e 0x1f743c2870f082a) (w 0xab414780990222 0x64156815503de 0xf4029804b051e 0x2660bd800b0042)) (q (w 0x3645bc896b0e15 0x149c25884c50732 0x9e446a40d98a4a 0x36606c84e90a96) (w 0x139c06c820b1a51 0x28a438540d9849a 0x2dec46a8ab30962 0x11fc60d411189a6))) (q (q (w 0x36410585010222 0x36669484e7051e 0xb94136810b0fad 0x15427789928217) (w 0x1c4c387870d04e6 0x1c2435d86fd1076 0x1f3a085c2e50216 0xb6456a87e1109a)) (q (w 0x264c2748c1b08fe 0x446147826d0fba 0xb9408881a104d1 0x1a42fd4111855a) (w 0xa7425c80ef01e2 0x113c22881a30a3a 0x26ac13980550746 0x1bf441d87130e1e))))) (q (q (q (q (w 0x42c08887090d76 0x6ec12684e701b2 0xab4174814105ca 0x8401e80530132) (w 0xa3c0bd804b0032 0x164039400b8016 0x1ed2010c0d7150e 0x7b432f81ef1ab6)) (q (w 0x16f2029c6e9007b 0x59c055805581e2 0x314415688b915a6 0x9242988555163a) (w 0x2dea02ccb1905b2 0x28444f787b30962 0x11fc48c85ac8133 0x6ac13c84dd09d2))) (q (q (w 0x15a43cf877d18be 0x14042448bfc81b3 0xd4c18e80d90f66 0x1643db80990f62) (w 0x1c1c02987b9107a 0x1d6c3ac86cb0f5e 0x215c3cf877d0f1e 0x7b432f81ef0f6a)) (q (w 0x14e0f2800b0dd2 0x13a428082790f65 0xc744878a8c80b3 0x14c05c805912ae) (w 0x7b43da865f10ae 0x1d6c0bd81e503de 0x2c3cf86e90efa 0x306c62e87b280a7)))) (q (q (q (w 0xa3c37485af055a 0x12c4543858e8133 0x1ed43d985190a0a 0x264274805904f2) (w 0xb6410d854f08fe 0x266374875b1632 0x159456a847f04ed 0x36417c84dc8217)) (q (w 0x34343d98c5f0356 0x1edc2b2810b0f62 0x1ba43be878f0132 0x266383879f051e) (w 0x58c2e880650289 0xacc15882af01b3 0x1ee441e88a705ca 0x1ebc06187070132))) (q (q (w 0x2c374877d0d96 0xa1403a409980a6 0x154c29b40758eb6 0xe742ee86230906) (w 0x146c0b185bb0742 0x13a402c87b5175e 0x1ebc3db83c70ada 0x1ee437487590d96)) (q (w 0x11fc5d8880e8217 0x11a43d88bfd064e 0x1d6c2d785b3147e 0x2b8454641118efa) (w 0x2ebc28d87b11826 0x13a402c85050f6a 0x1d43dc810b0222 0xac415787b30d52)))))))) (q (q (q (q (q (q (q (w 0x34c1b782ad0566 0x1ba43be878f0eb6 0x16605c879f051e 0x26203acd650f61) (w 0x2c0bd805300b2 0x22f45508c1880a7 0xad43c783c70436 0x2cbc3d940598f3e)) (q (w 0x1ed432f87b11422 0x7940f781ed13ce 0x26638386e90eb6 0x17743d8848715a9) (w 0x9943d985bb0b6e 0x206c0d081ab0346 0x1643db809919b6 0xad43c786cb0f5e))) (q (q (w 0x1c1c374877d0f3e 0x121c1098c2280b3 0x5a456a8a111032 0x174456940d383ca) (w 0x6ac43d8b37028a 0x2d2c587410b83da 0x1ecc24489b7169a 0x34c3d883530216)) (q (w 0x9243da865f0f6e 0xb9c0f281ef03da 0x1643dc883d1abe 0x1ebc0bd80c30e0e) (w 0xad4147878f0d96 0x1df4029879f0f76 0x13ea02cc00b0dd2 0x168422b853b042e)))) (q (q (q (w 0x34e2a888a1078e 0x42e2b982111525 0x42c23f81d50949 0x12244ae410b864e) (w 0x34c3db810b0f62 0x197c4db83fb0f72 0x79c0f687b30f6a 0x6ec11481e503de)) (q (w 0x1ebc0bd80590172 0x1df43c7875b0d96 0x1eec15a879f0dd2 0xd9a029c00b00a6) (w 0x3fc3d980598342 0x12340b48d1903b2 0x1edc3c7877d0f62 0x76402c80fe81a7))) (q (q (w 0x91c1258c1880b3 0x2a1450985908217 0x34c1468a0b0992 0x1e7c3ad87b7078e) (w 0x1ec2088c78f0e0e 0x12c4264814593de 0xf4088828d131e 0xf6383877d0f1e)) (q (w 0x1ecc2478d1900e9 0x1df43c786e90eb6 0x197c59780758f6e 0x7bc0f680990f6a) (w 0x1df43cf875b03ca 0x2663c787070dd2 0x13ac28c84b11ac1 0x123c03a81118f6a))))) (q (q (q (q (w 0x1d6383875b0f66 0xab4162864d0d51 0x164085815585ca 0x42e3c7879f078e) (w 0x286a0c4c28d1841 0x68e28c851d0742 0x12c40ddc28d0b21 0x155c0c487b50346)) (q (w 0x14f429b82150a9e 0xf1c03a810b08fe 0x1d6436587b701a6 0x1e7c01e87bb0132) (w 0x1e3c38386e90efa 0x3e443c85a480eb 0x76407f82ad09aa 0x34e0b48ad5034a))) (q (q (w 0x42e3ad8d650221 0x3fe49b89f901fd 0x2dfc194832103ae 0x1ed426085230732) (w 0x24bc27484f1035a 0x42c23f84d709ba 0x1ebc62f80d30f62 0x1eec04c87590d96)) (q (w 0x1ba43be879f007a 0x16201ec78f0e0e 0x34e0b48ad508fe 0x122402c81651781) (w 0xf43d980d30f62 0x1ba43be809900ea 0x263a01ec78f0e0e 0x5ec01e4059899a)))) (q (q (q (w 0xf600580530e46 0x137203ac75b1349 0x1ecc03a847f03a6 0x28443d881e506a6) (w 0x1df43cf87b318be 0x7bc3da81e50f1e 0x51203ac1ed0cbe 0x1e3c5bd84b11566)) (q (w 0xc741eb89248133 0x14a41cc83b9072e 0x12c425b8081015a 0x5a44f7881904a6) (w 0x267429b4081864e 0x1edc2a883c70b02 0x2043d883530a5e 0x1d44db80990f76))) (q (q (w 0x7bc0f687b50cbe 0x1d6c36587af03ca 0x1ee43c7877d0f3e 0xa942a085ae80eb) (w 0x137426b81a109d2 0x225a040c47f091e 0x2dc09580f90336 0x317c0408b5f0956)) (q (w 0xb0c06c40998f66 0x2643dd82c50582 0x1bbc0b281690f62 0x30c45382e5055a) (w 0x1ee43be86cb0f5e 0x266383883d00ea 0x1e3c3be80d30f61 0x1d6c1a340d980ea)))))) (q (q (q (q (q (w 0x122426f8a9a8217 0x1ed428c84b10956 0x59408584e90a02 0x1ee417282ad0dde) (w 0x1ba438380d900ea 0xdec262881e8217 0x12242808a4917fa 0x42e08587228223)) (q (w 0x36408581550f75 0xf441e80750132 0x1c8c374817b0e0e 0x38a01ec00b00a6) (w 0x1a5c20582811a92 0x1e3c3d88d510f6e 0x25dc05c879f0efa 0x14c391803d0172))) (q (q (w 0x1d12005c17b0016 0x7640f287ef1422 0x6ac01ec16906b6 0x14e37d873d0e2e) (w 0xe7c03481d301fd 0xf40d6896b0736 0xd6c39c86bf0e7e 0x14c0b487370e76)) (q (w 0x1bec39e874116c2 0x1d0c39d87370e72 0x14e54f844a807b 0x1fbc03ac31f1295) (w 0x734020409986b6 0x24842258c5d0aaa 0x1061e3821b1632 0x1d604f8075080d)))) (q (q (q (w 0xb2202ac0ef00a9 0x8dc0e684551282 0x15414e8449053e 0x1214315862d0bee) (w 0x1d245ae8a450082 0x11fc04c87451aca 0x1afc39f827909ba 0x1ce437d87350e66)) (q (w 0x126439b873b06b6 0x1d12020c6dd0356 0x1cec39a8d650132 0x27424740d98e6e) (w 0x13042a081ba813b 0x13ac07387450556 0x68404e874b1282 0x11fc24784dd09ae))) (q (q (w 0x1cec3a1835b01b2 0xf1c029409d8e6e 0x2a140c780e280a7 0x3666ae84c50956) (w 0x1d404c80ff8e8a 0x1cec39b87390e6a 0xe6c49b409996ba 0x42e42389d508ee)) (q (w 0x1d2c34e82cf0101 0x6b4085845308aa 0x291404c847f09ba 0x1c5c04e874916ba) (w 0x1d0c1ad803d0082 0x1cf435f873f02f6 0x1cec39b87390dba 0x2c6c58c403d8016))))) (q (q (q (q (w 0xadc2e040418d2e 0x1d2c2a78ccd0576 0x121c5a08b430c5a 0x1afc39f80410e8e) (w 0x12c456a847f09a6 0x16fa020c6fb13de 0xf24056862d00ce 0x100c2038081890e)) (q (w 0x1043a48b5d0d2e 0x1bec39986bf15aa 0x2d843a084d30e72 0x24da020c73b0e6e) (w 0x266034839b073e 0xf439e80410e2d 0xe5a020c00b0dba 0x2ac492809d97ca))) (q (q (w 0x1024209840d015a 0x7e2085c3c70d2e 0x33342cf81cd0a22 0x1d2c2a785eb08a6) (w 0x121c5a08b430c5a 0x27bc23f810b0e8e 0x1cfc069806515aa 0x1cdc39c86fb0d7e)) (q (w 0x2b52069c4d30e76 0x1a5c20184070102 0x1afc069874916ba 0x1cec39c86fb0e66) (w 0x1cdc5b0874109a6 0x1b7439e817b0082 0x265a020c03d0016 0x20660d8505150e)))) (q (q (q (w 0x26ac069c40b132d 0x204085c74b08a6 0x1cdc39a8d650e8a 0xb643a340818e76) (w 0x18120a2c47f0912 0x12e43f581430ba6 0x146c22a844f08a2 0xe8c4d5896308fa)) (q (w 0x306c27485010e8a 0x1cec39b87330e7e 0x114c4d580fe8287 0x2d7403a81430e96) (w 0x1c5c0a280810e92 0x1ce437d87350186 0x2a9a040c73b0e6e 0x294c5278053089e))) (q (q (w 0x34c07fc0751356 0x1afc39f8d0d0e8e 0x1cec39b87390df6 0x42c39a8d650e8a) (w 0x1cdc39a8d650e8a 0x1b8c40f40d38e76 0x1a72085c4c10a02 0x113422a85b1104a)) (q (w 0x102c50541438b32 0x1d140a181459356 0x42e14787350216 0x55661081931769) (w 0x137c0aa81450e89 0x114c22380e70556 0x8442a7810b0e96 0x1d1c1e3853d0a6e))))))) (q (q (q (q (q (q (w 0x1ce4069847f0912 0x34e040873b0e6e 0x1d1c270835500a5 0x1cec39c81110a02) (w 0x1a74167822280a7 0x3fc4d5874708aa 0x1cfc03a80530e8a 0x1ce437d87350d7e)) (q (w 0x2d74040873b0e6e 0xf402080d30e92 0x14e005817b0e7a 0x154c49281430885) (w 0xca419080ab0a9e 0xf1c5298a4f0a6e 0x14c23f84890e8e 0x1ce437d86bf0e7e))) (q (q (w 0x204147873b0e6e 0x104069874916ba 0x2c0bd873d007a 0x1cd403a80d880a7) (w 0x2b5a03acb5d0e72 0x11fc2448747078e 0x114c4d5874500ea 0x1cdc39c80530e96)) (q (w 0x34c3a48b5d0e76 0x5ec39e803d0082 0xab42d7403d8016 0x5945b440418a9e) (w 0xf1c10885ca80a7 0x2e439c873b04ba 0x1d601e82850016 0x89c0738c830e2d)))) (q (q (q (w 0x2e405a812b0422 0x1d43a380818dba 0x1d0401e817b050a 0x1d600585f90e86) (w 0x1ce405ac6970e75 0x112a069c73716ba 0xd6c073858313c2 0x2d74131873b0256)) (q (w 0x1d1c39b80810172 0x5ec03a874901a6 0x2c3a18741007a 0x34413040758bf2) (w 0x2e412e812b0126 0x1d401e817b050a 0x1d0420a80b480eb 0x1ce43a487470e6e))) (q (q (w 0x1d6005873d00ea 0x251c25180a50e95 0x1ce439d825f02ca 0x1afc39f80b916ca) (w 0x1642040c2850e6e 0x5ec04040938a82 0xf400586dd0e7a 0x100c0418c3a8103)) (q (w 0x2d945ae8739080e 0x1afc061806700d2 0x1d2439b82450e66 0xf436e80750102) (w 0x1a72005c00b0e82 0x2e44bb407588aa 0x2e005803d0103 0x246a01ec16917fd))))) (q (q (q (q (w 0xa1c1794083850e 0xa1c41440a5829e 0x346005814f016b 0x2a52069c8290015) (w 0x81c0cb88cb1332 0x366090828b10f2 0x28243be8207164d 0x42e05c825e81ff)) (q (w 0x53c13e82f70316 0x50e0c5825e8223 0x26aa0a2c0650095 0x197419c845516aa) (w 0x55603286670c96 0x19643bd813707c5 0x292c46581550d46 0x261417b81e50036))) (q (q (w 0x556005804b01a6 0x3fa0bdca4b164d 0x3fe005804b02aa 0xdf44d5816b16a9) (w 0x1e220aac0650cce 0x11dc2a784150b22 0x1e2c3bd8453199a 0x292c0cb88cb02aa)) (q (w 0x79417982ad0036 0x34c005804b05ee 0x5ec02540d381fe 0x53c069877d0016) (w 0x34e00582870016 0xa1c17982cd01b1 0x55405040d9829e 0x105409b847c81ff)))) (q (q (q (w 0x1e2435186590ef2 0x292c46580d901fe 0xb344be812103ca 0x31e4143814f05e6) (w 0x12c068814f1496 0x2c088800b01a6 0x34666285b08017 0x34e346813f0e89)) (q (w 0x3662b28cc519d1 0x5f4264898f1549 0x44628089de81ff 0x55633f84270f11) (w 0xe9433584270c91 0x5ae23c847b02aa 0x5ee1cc83a311b5 0xbcc17881270285))) (q (q (w 0x5444b7414384f6 0x196422a8cac8313 0x300a0d1c77b0d46 0x5ac23e83a5182a) (w 0x9ec0c4891b0346 0x34920d1c1cf0016 0x9ec0c481a3125a 0x102c6a38bcc8347)) (q (w 0x9ec0a182cd0346 0x196a0d1c1cf0016 0x192a0d2c681027a 0x6b6639866f027a) (w 0x9ec48d81bb8312 0x68e0e7800b0346 0x105c23e844508ed 0x12243a341d58e72)))))) (q (q (q (q (q (w 0x1d0410c899f0aaa 0x1d1428d84b303d6 0x13a413c874316f6 0x11dc2c2844d0b5a) (w 0x1a7441285830a9e 0x5ec0ea847d0266 0xa0c0c9819b0e92 0x1afc39b859904c6)) (q (w 0x105c39d873f0e66 0x1ce40e7800b0cf2 0x49c03c41d58346 0x5ec0c8819d04be) (w 0xe943a286530416 0x75e39b83990746 0x9e418f8cf516c1 0x7b639c8407149e))) (q (q (w 0xa9c08e82251839 0x294c3a341f981f2 0x160c3a48a7701b2 0x145c25881ed018a) (w 0x9e43a185010e8a 0x153c27481f90e2e 0x4b439b85b10b66 0x11dc2278451089a)) (q (w 0x11f4099869d0e76 0x7540eb8739082e 0x68c0e7800b0cf2 0x5f4259874081b3) (w 0x27c458825f0e8a 0x13a413c81ed0e86 0x16142c1854f0b5a 0xc7c5288b6083db)))) (q (q (q (w 0x1ce40f680c5080e 0x6746a68b3083db 0x1d020fcc1970322 0x263c07f87470d2e) (w 0x20940fc81ed0e92 0x1a7432980d9059e 0x4b4099813d089a 0x7540eb847d08ee)) (q (w 0x1cec39a87370b32 0x73c0058679082e 0x1f9206cc1a30e72 0x300207fc693084e) (w 0x68e23e847908a6 0x3fe0b5845301fd 0x75634984170f39 0x2e7207fc0ff0345))) (q (q (w 0xbda0d1c20702ae 0x28aa0f6c20702ae 0x9ec0c5819714d6 0x52c13d882883f3) (w 0x65c5f0847c8427 0x9ec0c482f71196 0x73c005814b0426 0x85e20b86888427)) (q (w 0x97c12e82271751 0x9ec0fc8b9d024e 0x50c16b8cd903f3 0x73c005821310f2) (w 0x19fc09986a28427 0x1a0c22986928433 0x11dc110c37d027a 0x4cc35842239196))))) (q (q (q (q (w 0x86610c89ab0d1a 0x11da114c0f90551 0x8240cb88cb17c2 0x9ec0c482f70442) (w 0x73c0058213025a 0x1e6c61485a28427 0xfe404d423d8f3a 0x5ea08cc119023e)) (q (w 0x11dc10581d70336 0x26ac09e87450ca6 0x1cdc2298417100a 0x1d2c33c873b0e72) (w 0x73c00580d90426 0x2b6c268843481b3 0x147a08fc98f0bbe 0x2dcc653417b82ae))) (q (q (w 0x5ac07f837d0f5a 0xebc210860481ff 0x15945d3416b8752 0x84e259858483af) (w 0x220a124cb770e41 0x986104824d898a 0x239a134c3a30cfd 0x65c25542798766)) (q (w 0x300a145c17d04f7 0x1e5a15bcc0108c6 0x1e5215dc68d082e 0x105c38f42c997a6) (w 0x105c35242e38cee 0x105c34142f98cde 0x4c0c38b308673 0x86610c8478868f)))) (q (q (q (w 0x1fb21a6c2db01b1 0x2e46294363839e 0x5ee0bd801886cf 0x273a1b7c147197d) (w 0x5742f243798926 0xe761418d468717 0x821d0cc651869 0x34dc21c4021801e)) (q (w 0x8606a80208773 0x4a06ac3191755 0x1d4205ec0bf017a 0xf3617d876d14a6) (w 0xf5e32e84550c95 0x1eca1edc207179d 0xc1c2a243e789d6 0xfe607686b687ef))) (q (q (w 0x101c52783270f45 0x20742488b7c87f7 0x212220fc4eb190a 0x1054391442b82ea) (w 0x10a450d442f8e3e 0x1eec20a879c8853 0x10fe5ec88828873 0xdf2024c0490715)) (q (w 0x9f417b438b8766 0x1e5c20a87b484fb 0x10bc39744458fba 0x11b60fd82f6885f) (w 0x194a24ac4550f55 0x4fc33b449d827a 0x279430244bb8e2e 0x130e24e8678897b))))))))) (q (q (q (q (q (q (q (q (w 0x29c203ac0750e75 0x8d462144c7855a 0x2c5c14d83af07b2 0xf8c67182e708f2) (w 0xacc22a8bf301da 0xf8e6ac82e687b3 0x14f2265c2b10b81 0x172a272c15f02c2)) (q (w 0x30ac20344f7878e 0x9d447c44f9949e 0x7fc0ba81dc89f7 0xd141a480e089fb) (w 0xd265b0873681c3 0x192227fcca50cb9 0x3332282c141027e 0x4e43234511856a))) (q (q (w 0x147e240893c8a2f 0x296c34e81370ca5 0x14c60c981e08a47 0x238a2a5c1ef0a31) (w 0x5b4446455d858a 0x15c62608a848abf 0x1e543cb855d0f39 0x62c5ee455d8d4a)) (q (w 0x2bfa255c4c10956 0x15fe18483070022 0x1bea2d3c50117f9 0x2eec3d645a99132) (w 0x1eb22d5c7d90f16 0x50432c43f987f2 0x1cea2dbc77d0e6e 0x19922e1c65d0282)))) (q (q (q (w 0xa5447145cb8282 0xd6c27584db1776 0x1746582873a852b 0x174e3a1813f0d15) (w 0x1eca2eacc571895 0x4ec32f45cb8b96 0x1eca09dc5050d0a 0x2642282c77d1776)) (q (w 0x3b42ea45d7899a 0x24045ce45d5857a 0xf9c3da45d98512 0x17960fd8b9c87cf) (w 0x17ae3bd83a30f4d 0x1eca2f8c28708d9 0x8141a945d38ba6 0x182e0f782e48be7))) (q (q (w 0x130e09d84c30e79 0x1ac2091c1230e6d 0x48c4d587450272 0xe8c069460d88f2) (w 0x184e55f85f88c1f 0x2e4430bc0fd14b1 0x18b640b89dc8c3b 0x4a31ac1791939)) (q (w 0x3ee07e861701f6 0x4a07ec3e70f75 0x65c0ee43e78366 0x18f613689fa8c2f) (w 0x192e3e581690e1d 0xbaa326c1a11279 0x48c3be46619972 0x1a7e1668b8e8247))))) (q (q (q (q (w 0x1aae0da81fb03bd 0x30f235cc1931265 0x1e22362ca3b009e 0x133453046c991a6) (w 0xfde18483f68da3 0x147428d81cd06f1 0x1084212860486f3 0x1b8e427804a8dc3)) (q (w 0xea423d83770a35 0xea647e851886ef 0xf8a377c1930659 0xf8e64a85c113ca) (w 0x190a38dc41508ed 0x1bca38fc0b70166 0x2b0a392c66900ca 0x3dc08d477f8202))) (q (q (w 0x2c347411b80ae 0x279417347bf827e 0x1acc52b87468f83 0x1efe3df87b68fd7) (w 0x1cf23f6cca10e79 0x293c39d480181b2 0x194c1028744900b 0x20360d988ba900f)) (q (w 0x12ba12ec28304b9 0x154447c480f8306 0x95402984089033 0x1654623843480a7) (w 0x14940ff81930016 0x12b43d8481d899a 0x14a2412c31f064e 0x112a414c4cd1692)))) (q (q (q (w 0x1304670482d878e 0x19e405486fa9087 0x16a655c85a8908b 0x9a424c21b053d) (w 0x2a2c247484d99c2 0x21462668853132e 0x1aa242bc3c70811 0x218e39e872313a6)) (q (w 0xdee270837b17f9 0x9e01383430951 0x1282273c4e70e6d 0x11642ea44a1949a) (w 0x17560fb88a688b3 0x1862439c3c70a75 0x287c2ca46198596 0x7fc578487b84be))) (q (q (w 0xac03c4889836a 0x6413e801a9117 0x1a04099878e84fb 0x1ce2446c6a5050e) (w 0x80413e488f995e 0xd34099804b0d02 0x4b40bd86a50036 0xb2c446417b8f1e)) (q (w 0x5ec10382f505ee 0x9f6447817b825a 0xdbc05b880d104d 0x1a0400580f90256) (w 0x9f4352878f027e 0x4b40bd80190e72 0x1a9437b800a82f7 0x50409b81a50e72)))))) (q (q (q (q (q (w 0x5ee0bd865b0f1e 0x25c072840b08f9 0xe640c681b3104e 0x1e40f081df1722) (w 0xc43c7815302f6 0x39600581fd0036 0x1a020a9c4c50a51 0x102c51141a581ca)) (q (w 0x5ec2b288531052 0x214e0bc886e84fb 0x10d2446c2890311 0x1d4c6b0488f8016) (w 0x68457848998992 0x13ac17481e509b2 0x1e74298898e9167 0x32d40bc847f1166))) (q (q (w 0xab40bd87950992 0x1432429c8530e72 0x214c2448d0d036a 0x2262429c50f0036) (w 0x31ec39c48998912 0x231e27585a09173 0xb342c8879d0a9e 0x132445c82ad0512)) (q (w 0x214c37288990f2a 0x214e00d817b055a 0x23263ce8565171d 0xebc27582c307c5) (w 0x1e74205847d08f2 0x98c4c785950f1e 0x22643ca8c7b05d6 0x1d44363879103de)))) (q (q (q (w 0x1362469c4c902f6 0xb04161892f0092 0x232402584eb1166 0x32dc65a879508fe) (w 0x5ec3c888d30096 0x6c39c850f051e 0x32343bc404990a6 0x79410387950cb6)) (q (w 0x263c17888990f3a 0x214c26480490512 0x177c5438cc48093 0x1e3c47588e68583) (w 0x326439c48538f2a 0x1a945d080fa9133 0x20dc0f789290096 0x6c0bd87530e72))) (q (q (w 0x2f32459c1e50092 0x245c02586a50dee 0x1e3c0bd81f119a2 0x5640ab8cf883e3) (w 0x22cc17a81f10cb6 0x1e3c0f2804902f6 0xab4659889882af 0x5ec429878f02ae)) (q (w 0x1e743ca80490036 0x2f34466869e82af 0x6c381814f1182 0x143c0ab80490f36) (w 0x55c00d82cd120e 0x2340448b5a82b3 0xc4009858315d6 0x196c5c78ba10a9e))))) (q (q (q (q (w 0x12c0f281f70366 0x5ec3a98d55114e 0x3554372408d8a1e 0x204c156808c83e3) (w 0x34845e682e70cc2 0x5ec3bc878f0746 0x1ce441b81f10f36 0x1c0c0bd815702b2)) (q (w 0x236024879b0036 0x1e3c0058bcd1a41 0x126024817b0ef2 0x6d40bc827b15e1) (w 0x234244804902af 0x20dc33040498036 0x14345a086ab0e72 0x143c00d817b036a))) (q (q (w 0x5ec41b82ea811b 0x102c0e441598e72 0x65c32d81590b2a 0x7940fe81fb0326) (w 0x2e4407d415982f6 0xba415682c50d4a 0x1ce400d817b0ea6 0x11e44d1847a8393)) (q (w 0x7d43c7894507c6 0x1b1c3c885750392 0x13ac296817b0ea2 0x187435241c98e72) (w 0x198449482a30542 0x1ce40e488370ae6 0x1e7400d817b0ea6 0x7c60c6886e8393)))) (q (q (q (w 0x8ac4358b910025 0x9ee0ac801b0ea6 0x151c61b854f1129 0x13ac0e4827b0ae6) (w 0x1e540ac87930f3a 0x2eca0e4c049011a 0x9ee00d81f183e2 0xa845b381d703b9)) (q (w 0x18762b2884b171e 0xb9c2c082ad1389 0x18743cd88370966 0x5640e4827b0e72) (w 0x1e4c287817b011a 0x200a046c01b0092 0x12404685f90316 0x17e40da81df0036))) (q (q (w 0x236024801b011a 0x1de403281890cb5 0x7bc4e341598dca 0x2c0ac86810e72) (w 0x56637287030f1e 0x22e20b5c16b08f5 0x7260bd82ad059a 0x29d213dcb9f0f35)) (q (w 0x5ec3bc878d08a6 0x1a9413581a48c3b 0x1c0c0bd886105d6 0x1b940bd8808834b) (w 0x1e3a34fc15904c6 0xb34580865b04f6 0x2c34081590326 0xa2434f87390036))))))) (q (q (q (q (q (q (w 0x9ee0ac869f0e72 0x186372806103b1 0x247a34fc28702b1 0x56413186ab978e) (w 0x1e4c02487990d3e 0x1e6a34fc27b0f3a 0x1c0c0b4869f0512 0x18434fc1590dca)) (q (w 0x1c0c2c482a480c3 0x1a7c00d815904c6 0x84a030c0610342 0xf7c21442a5978e) (w 0x8f448f82150b42 0x1e4c02487991852 0x1d44363824f054a 0x9ec3ce82630e06))) (q (q (w 0xbbc5ce879b055a 0x184143868105da 0x1aac3cc423d82b2 0x8f40b487930092) (w 0xbbc5ce82870f36 0x1b94381806105da 0x9ec3ce815904c6 0x12440487388093)) (q (w 0x5ec372815904c6 0x102c690878e8093 0x2343cc406182f6 0x282c24641598092) (w 0x12428781b50a1a 0x9ac34088370036 0xea211ec7390e06 0x164c2a785a105ba)))) (q (q (q (w 0x98c11e879509d6 0x14b43ce8739106e 0x1843bc423d82b2 0x1e4a11ec23d00c3) (w 0x18e43f48bc51416 0x258c28e81cb0de2 0x11f40b98341066e 0x117423087790746)) (q (w 0x5ec3a886c70f22 0x1842cc826504da 0x9ac3408159047a 0x5ce41b87390e06) (w 0x1e3c0b98a750ef1 0x1e3a0b9c6a502f6 0xba456681cd0936 0x414072865b03ee))) (q (q (w 0x1a0411e859902e6 0x1b1c3c8826b04ca 0x6c147870302f6 0x8dc12741738e72) (w 0xbac0e38acd0397 0x1b1c3c8810505ce 0x7362cc828f02f6 0x111c1d783c50c45)) (q (w 0x1e3c22a8b1708f6 0x84415380e70f1a 0x71c15f8163049e 0x1e4417382eb055a) (w 0x1a940bd87510d8e 0x1ce40ac8173039a 0x1e3a0acc01b0e06 0x5660ac879d0c3a))))) (q (q (q (q (w 0x1e3a0b9c9590035 0x5ec3bc878d0a12 0x93c10881730d4a 0x2eca0b9c1590e06) (w 0x239a0e6c26303f6 0xbc40f282011626 0x1e540e6879d1966 0x1240b9878f04c6)) (q (w 0x11ea0b9c1590036 0x1220e6c17b0bea 0x2a74246408d811a 0x8f60da82cd0a1a) (w 0x8f4663812515bd 0x143c0248173011a 0x122046c1590036 0x2340b2801b1006))) (q (q (w 0x52c0e686a482b3 0x1e3c0a8865b0766 0x1e3a0b9c049198e 0x5cc166879d1966) (w 0x56600d81590f2a 0x1a943ce84630ab9 0x1e4c24083dc82e7 0x1842ef8a0b0f32)) (q (w 0x3943c781730b32 0x1bc4340865b0c82 0x9b4132824703ee 0xba4131883704d6) (w 0x1b1c3c882ad05ce 0x234287870302f6 0x1860ac84d30e72 0x2340b288c30091)))) (q (q (q (w 0x5ae0b58988839b 0x8f61d7842508f9 0x7dc1d988c506e9 0x1ce40bd81cd0cb6) (w 0x9e2030c06102b2 0x8f41f141cd83ee 0x271c3e081f502d6 0x196c072868104d6)) (q (w 0x1e740b984eb039a 0x1d44363879100c2 0x1ce4287870302f6 0x1863c784d302b2) (w 0x59403088030f29 0x12600d8049011a 0x229a030c1ff1995 0x566381808d82f6))) (q (q (w 0x1e320b5c1b51151 0x5ce3bc84db06b6 0x77c0d0816b0f2a 0xb34101856d09d2) (w 0x56439c81cd8aea 0x56600d80490f2e 0x6c02481cd0f2d 0x5640f28cca839b)) (q (w 0x136427485e883eb 0xb9c33082ad0342 0x20dc0fa87930902 0x5640f281cd0e72) (w 0x1e640bd87530aea 0x1243cb816b0f2a 0x13a467341598036 0x1e5c0ef81a109b2)))))) (q (q (q (q (q (w 0x1e4c24081ff0092 0x32d402487970f2a 0x1e640b581590f36 0x56602487970036) (w 0x5ae02480610f2d 0x7362ba88370b01 0x7d610181b5087d 0x6c0fa820303bd)) (q (w 0x7320fac0490f2e 0x6c0da88830962 0x8f60ef80490f2e 0x1ce411e81e50119) (w 0x2360ac870303ea 0x14e4319824719a9 0x120417582e913ca 0x5ec36387910f2a))) (q (q (w 0x12c425041f58f26 0x1e5444181f50902 0x1ce431b81df036a 0x1e5c00d87990e06) (w 0x1e4c0ac879d0092 0x2f720fac08d02d6 0x80c0ef8203036a 0x6c046879b03ea)) (q (w 0x2360ac80490f2e 0x170430283230ef1 0x127c26c84f309e2 0x1e5444184810962) (w 0x6c0ef81a1036a 0x1e5c3a886c70f22 0x155c2ac87930092 0x5ac04681ff0f3a)))) (q (q (q (w 0x1e64024879702b2 0x1e5c444848c811b 0x6c046848f0092 0x5661748738811b) (w 0x21420b5c5430a4d 0x14042d9856d0fe6 0x123c24684c5103e 0x1b844f2896883eb)) (q (w 0x1a94072868104d6 0x1b1c3c8845f08c6 0x164a11ec7030ea2 0x91e2b585b1098e) (w 0x3943528d051891 0x20dc5e68c9705ce 0x8f43ce82470f36 0x1d44363879103ce))) (q (q (w 0x1d4c0f486e502f6 0x113402487970f1e 0x1e6a072c2db0816 0x694453879d048e) (w 0x1d4c0f4870301ca 0x11f4205847b089a 0x5ec02487970f1e 0x2f32072c08d0732)) (q (w 0x8f65d98c65050e 0x83411e8cfb0f39 0x11ec23e80e50e72 0x1e5c0bd801b0f1e) (w 0x1de405083990092 0x2802072c08d0dca 0x65c40f423d80ca 0x1243cb8247808e))))) (q (q (q (q (w 0xbc4614889484f3 0x1e74266819b0f36 0x8f429384e90a52 0x73661481cc847b) (w 0x12c40e684cd0f35 0x2820e6c0490f2e 0x73429481e5034a 0x1243cb823d0e72)) (q (w 0x23437282790f3a 0x1e5a050c0e50ef2 0x54c3c941cd8572 0x73429484b1007a) (w 0x1e6402487970e06 0x1de4050879501ca 0x34ca01ec08d0dca 0x98c143878f179a))) (q (q (w 0xb340bd820905e2 0x1e5c632879b0036 0xd6c26d408d8092 0x68427481728143) (w 0x7fc0ef81b50f2a 0x6c3a981ff0bd2 0x20a2072c0490f2e 0x1e3a0b9c8ff0fe6)) (q (w 0xf464c84cd04fa 0x5ec15680490f2e 0x396072808d0e72 0x5ac0f489af0cb5) (w 0x14a20b5c17b0ea6 0xbac32d81e503d2 0xc7426781cd935e 0x1e6c41b816b0a0e)))) (q (q (q (w 0x5ec3a985650ad2 0xf402487970e06 0x394372808d0e72 0x5ec3a981cc82d7) (w 0xe243a9831d099e 0x73637285af0b62 0x79412781531221 0x84423d88a70732)) (q (w 0x7341f5878f0a92 0x1b942d8844d02f6 0x1d4c0b9879a839b 0x5cc13681cc82e7) (w 0x1e5c01e89130b62 0x1ce40bd87030092 0x16441b4173811a 0x1e5c0b5817304c6))) (q (q (w 0x394046803d0092 0x5ec2668c9880b3 0xab439c80490f2e 0x48467b878e811b) (w 0x82426686a502f6 0x1643ce808d0596 0x6e00d80490f2e 0x5a4258863d0079)) (q (w 0x1e6c5ed86e50e06 0x1243cb84c50f26 0x6c0cd82f10e72 0x6c26687968037) (w 0x15ea00dc1970092 0x102c23c847d0762 0xb0c2ca878f02c6 0x196c3cd826304ca)))))))) (q (q (q (q (q (q (w 0x69445382eb05d2 0x5ec3a886c70f22 0x1e740f2801b0e06 0x82439c403d80b2) (w 0xf60248797007a 0x1e32046c17b05d1 0x14a41cc878f1962 0x1e74024879702f6)) (q (w 0x6e01e801b00b2 0xf620684130c09 0x12607682b30539 0x100a02cc2b50b49) (w 0x122457440e5926e 0x5ce0f781d882d7 0xbf418084d70ec9 0x7360f7851c834b))) (q (q (w 0x8f6167814b120d 0x224a114c2cf0451 0x4f42f340bb8176 0x17443cf4279827e) (w 0x9f616789e284f7 0x20c2152c1b916a5 0x27c321882b18ce 0x2cac1b38225044e)) (q (w 0x1e0427b87788573 0xafe3bd87870f06 0x1e7a161c8690f61 0x105c32442dd949e) (w 0xbbe193885685db 0x1d1c191c8050e71 0xae605f82b8866f 0xe428383b70a55)))) (q (q (q (w 0x67c1a880d711e6 0x35e0d984fc8073 0x1bcc3728a4f0dcd 0x198c028865a8367) (w 0x14442e840486cf 0x89c2668c4c86eb 0x5ec0ac43a984ae 0x22a40acc2bf06ea)) (q (w 0xab450f84ad091a 0x102c632809f0552 0xafc0328366876f 0x6e40fa895d0366) (w 0x79410583b70542 0x175c2c8840b0072 0x35c08083a9099a 0x95c04f82270422))) (q (q (w 0xae4007800704b2 0x1ed407e854a8073 0x28cc23780658e7a 0x19206bc599143a) (w 0xaec3da406583aa 0x14ec240885c86cf 0x50a1d4cbd50a72 0x5620a1c1f9059a)) (q (w 0x7e60f2819717c2 0x67c1f983510869 0x1bb20cfc5950b22 0x161c4478cc50636) (w 0x3640f7880a8637 0x6cc61381590c1a 0x12c1d481c882b3 0x153c0ac82c906ce))))) (q (q (q (q (w 0x67c268831b0b26 0x56615682cf03f2 0x2d1428e83a30cbd 0x65c03982bf06c6) (w 0x2f8402584b1033a 0x2fac15f419f86ce 0x183406c880b03de 0x4640cf81b3184e)) (q (w 0x3c0ac82a9009a 0x366247800716be 0x5ec08ccd210f2d 0x56661382bf06ea) (w 0x153c06b80d900c9 0x2f842c9804b0962 0x56420582c906ce 0x27c093880d16be))) (q (q (w 0x123c08080b9000e 0x89411382110286 0xae401c825904ae 0x35e1fd877a80cb) (w 0x9a2046c1ef0119 0x32c61340d9827e 0x12c45f041598d0a 0x174406c8a4f0a3a)) (q (w 0x31ec17287bf02b2 0xab402581ef011a 0x2ef419b408d854a 0x1d1c39c873b078e) (w 0xd9c527408d811a 0x2343ed87a70f2e 0x84403289030286 0x96412b809f044e)))) (q (q (q (w 0xe615c80b90072 0x1ed2032cb470e79 0x3222046c8cb1826 0x1f7a0a1c1ad05ae) (w 0xe8c5e841598746 0x52c16b419f86ce 0x31e40a883da8367 0x726438804b069a)) (q (w 0x1f9a0fcc98f08c9 0xe412f422595de 0x1894183891c8073 0x89c3ff42578026) (w 0xae65ed859484d3 0xe412d431b851a 0xcde26685288073 0x46a1a6c5650a89))) (q (q (w 0x3384542411b8292 0xdd614483a086c7 0x2862013cce1004d 0x79411243a18926) (w 0xea6061827a844b 0x15c21dbc13907b1 0x13242fc43c59086 0xf6e0f28b9087b3)) (q (w 0xe21eec0ed0d51 0x116435443e382ca 0xfae3dd87230f3e 0x10a60ea8ccf05f1) (w 0x11e222cc47d0e45 0x1a0a15bc47d056e 0x11ec20b81d508a6 0x12ec391445d88fa)))))) (q (q (w 0x140c1bd88f088bf 0x126e16780fa88c3 0xe061c6838109c1 0x266a1c6cb570b29) (w 0x3f405044a18316 0x131e3cf877d0f66 0x1d12230c4610b4d 0x1d043a48679127e)) (w 0x34843ee44cf8e7a 0x9b7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1425561),(12,12886425686),(13,1491030),(16,75263638950656313262219403),(19,127558852821201),(25,1135035756072149085),(26,954875284208885897),(28,1121499123901980838),(30,123314123386405015691821122),(32,139104059564093),(35,1139543212648169648),(36,409863304178384925),(37,1425454),(40,463919145969901590),(41,69823804402924402805981206),(42,122407096840672632358789126),(44,563009333223759931),(46,136905574113464),(48,16175128751),(50,864776898751496253),(58,864776896872423488),(64,15503646873),(65,139101174210713),(67,205517995937372217347250667526),(70,16107307089),(73,9187573050975391776947),(74,116010960470195),(76,16617317566374386972368890592535789578),(78,29319808833941624739938374),(80,486447589735653418),(82,12953551001),(88,9664380975),(90,132504104468633),(93,824242854582894678),(94,106664910053514),(104,9335174031757284933784),(105,8855301930079440609313),(106,14295900304),(107,8486020237347470893078),(108,5608319158497346854945),(112,7416487435122425118868),(114,16617195864489124568339110882378334214),(117,72842245180744792216436761),(125,73449401725068867697614982),(126,1135039063197065312),(127,9298275989429750079520),(133,101167352037529),(134,1094503917570801798),(136,1139543212648358081),(137,4612194960923368480800),(140,8854874052928723345440),(141,990878239617589387),(143,9335174031210079256728),(144,12953452697),(145,105563585888289),(157,83572547919905),(161,5111645121196892796788585840517153),(162,11677589521),(169,132506654998704),(170,1116976276981882958),(171,1058472921193210031),(172,9298239945236414079055),(177,1819509228529090594),(181,1094503917570834570),(183,1324087980348203014),(184,1324114368627269638),(185,508942495175229478),(189,704545),(191,544997684231815238),(196,12953518225),(207,1080947479962918993),(209,136902150955153),(210,15704358979),(214,702645114417979425),(215,481939041164943371),(216,163425616307353245215308726278),(217,1135013221654544545),(221,7121271960555431403553),(228,1581239),(229,274750367286599718),(230,508963937866752047),(234,1134990677303369817),(235,1139547611231355047),(244,1085484072456175761),(246,106115221397649),(248,1139516821147615407),(249,9150404801458388541468),(250,9335142504913243226300),(252,75264598474125555533283504),(265,544997684231733304),(267,8486186877131357364311),(268,8855139800491848597592),(272,9297843639464321851425),(273,76171181757503333299060769),(274,7121271970448418799665),(276,139100771664029),(279,292766964819165209),(281,91819354816567),(286,139101174456477),(287,9039422560108445917239),(291,139104396075216),(292,102265051127866),(294,1135039612953878704),(299,8965959893568273334406),(302,136901480038550),(304,1135039612953878721),(308,133603213631638),(315,1099011914909302966),(316,73146543022279771713445913),(317,105563317551137),(318,139100771729565),(319,134156727894228),(325,127008761110705),(328,8892123343588780810296),(330,37783101309053563839307835),(338,129205234262155),(347,9297861653862831292448),(348,136903694680239),(349,1080947480969617497),(351,1089999768119787570),(352,626472924513779033954521202872),(353,1053968764360220768),(356,128653061865561),(364,4243192539750297198647),(366,517966739612033046),(369,837753100084912186),(374,5608458770086332391440),(375,4243215057748434214934),(380,702645111263797276),(391,14794739153262386675778),(395,9335142504913780211913),(397,136903694606489),(401,864754356279836694),(405,98531217830747915955060808),(406,1089973376754573487),(407,15436677319),(408,9335043396577268531256),(411,136905372598448),(412,684600475714789463),(419,8523269561548874596490),(420,126456722677824),(422,1139547611231699154),(425,1085494517279621265),(432,72539681625894416395173932),(433,127558852821209),(434,139104933011672),(435,131951596798041),(438,51132592922694),(439,10537345171),(442,136905372483777),(443,508960089374588960),(444,2434168957717639150333346605039650),(445,129758144512209),(446,1134986277444886544),(447,129207784546474),(448,129207784546445),(449,1139543212648005808),(453,9297807593624872656977),(454,1121523865061032111),(462,1139547609419432119),(464,33853797224871843798024226),(468,105559156334617),(475,2292159902540304564310505339240477),(476,2515318406800537372743199611224130),(482,1121528813870399705),(486,133047014588483),(487,265738769448411174),(488,16174735535),(489,18943588250980033960444703679491620898),(490,14228807826),(491,702640713217318928),(492,136904903041251),(493,11745157169),(494,702614324535320603),(497,1121499123901980711),(499,7158178969948368552070),(501,1135040709243666528),(502,133605830836370),(507,16376553667),(508,1134992876326314011),(509,8486020236247892090902),(527,20771641887985837425776730260055097378),(529,5906292803),(532,76168082704473111034200096),(533,1058448729051627695),(535,136351924822074),(539,16644776088),(540,138546787590233),(543,1135039612953428143),(546,136355548889177),(556,837717914571718688),(558,9297843613625127403552),(559,864793393237540897),(560,139104396075234),(562,76171514199765411928932528),(566,106115221545120),(577,194620672491619),(578,194621209362531),(579,194621209395299),(581,8375664079363223412871),(582,16242229475),(583,16242262243),(586,1116958684795871261),(589,76473524082046261934661766),(590,7084198295981418356761),(592,12282372246),(597,9298280541963685781730),(605,7084387477404552478753),(606,2535548813854562320350264173240354),(607,1621361844068098120),(609,105563317993505),(611,1135039063196958762),(613,123616354697178089867608098),(615,74962256289195867029110840),(621,74962255793747676921192480),(626,7718191139),(627,1116998272918601785),(636,8929260009623403552790),(637,544999332425244697),(639,79171347497041),(642,1053895095537590298),(648,4612208489316584267835),(650,36574175444400737622622240),(651,47153494035810483368894497),(655,4243233078744281899050),(656,117269494144201286700400674),(657,864776900026572833),(663,8966203116541158228113),(664,12416573606),(671,563013181447299101),(687,17115838850115866865028371556230905866),(688,13724936101522781667380),(689,13724936103172250435636),(694,1139547061408858300),(697,1135043461848514738),(703,133603750527158),(708,98410049232934),(715,1121523865061097589),(718,37783101264010968482316320),(723,1139543212648317132),(724,1116998272919207993),(725,1135035757280067610),(730,14351864145614343323654),(731,105562780581921),(732,14499438098204019736582),(733,1747451634491162658),(734,14942159955973048975366),(735,15089733908562725388294),(736,1842027226665943074),(737,864770299802632225),(738,3186967),(741,1053921484755968033),(742,136128234736234184260452964292328853725218),(743,3350811),(744,864774697849143329),(745,1053947876122378273),(746,4464621008333423509521),(747,136905372663991),(748,136903694753952),(749,14499591248083033849922),(750,3187043),(752,3186983),(753,3350823),(754,136902151102624),(755,8929021365024385925136),(756,9335137998562622144688),(757,131947905630289),(758,14352080331592878678034),(759,1135043453593067613),(760,106114617442457),(761,1085494517279613073),(763,3350845),(764,15705358563),(765,2028448957264014187361744988487686),(766,3948044634570407501871),(767,14647165200672710262850),(768,508963939007717424),(769,8966176081197418266670),(770,15052993570294320398402),(771,3285347),(772,12064621030353373036610),(773,508942496047759407),(774,8855301932277457191000),(775,72542633411202530060918817),(777,1121530463339176129),(779,128104850079910),(780,869297544165040273),(783,2515266406971510306941989988876316),(784,544971293066715168),(785,14942313105852063088706),(786,124804368777350),(787,80273610948643),(788,80273610948709),(790,601709588411321238805166506118),(792,297139463225707137219013705794),(794,136904701427887),(797,1035908187906162790),(801,1089951383434608754),(802,1080944184179867760),(803,702641815480746012),(805,8855473083357954695207),(806,770174366729855055),(843,4243215057748501389391),(848,1053922586415644778),(860,139104933011633),(865,657604719695413264),(866,1094478076094898315),(868,1135043461780512846),(872,136905372664001),(877,87971467542667),(880,123314123386405014953541657),(881,127005875372078),(885,436896998114123801),(886,626472924366164548418442690754),(887,1089973376687415471),(888,123616834470152191827386402),(890,106115490054301),(909,544988887400505424),(911,1089955232597753970),(914,1089966776999886927),(943,122408203798455938494070850),(959,129205167079563),(1013,76473487107478473721511964),(1014,864774697312247872),(1015,508960089509019718),(1016,1117024657036886086),(1018,1117019159009239136),(1019,1094503917638443206),(1020,544999334170386520),(1021,136903694680231),(1022,247613398103517356856889933858),(1023,12282380438),(1024,105565397712943),(1025,129205167055014),(1027,7084346957653296545808),(1028,508942495779250208),(1029,1080949679992873053),(1030,12550791307),(1031,1040455772025577647),(1032,544988887064903712),(1034,36574175444396339576045600),(1035,8965991420966902775942),(1036,4612231017210057261081),(1037,562985691509096496),(1038,1121528814205829329),(1040,1044962122311065775),(1041,1139547611231568050),(1042,8560036900521772703815),(1043,80273610948694),(1044,136905574195408),(1045,80273610948698),(1046,517963990765748250),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1050,819735405792378934),(1052,1040432131183337622),(1053,136351656386614),(1054,1116998272918749241),(1055,1121496924475826326),(1056,14315123807345938333762),(1057,136905372786883),(1058,7084369463005371957271),(1059,544988887400439881),(1060,517946396431958042),(1061,1139547611231699122),(1062,127558852821192),(1063,127005875372207),(1064,1139547611097522392),(1066,100616052621465),(1068,1044962120432017583),(1069,127005875364010),(1071,1134992872366907451),(1073,7084387479603508609056),(1074,15503745190),(1075,80273610948686),(1078,84122707042331),(1081,522480784801194034),(1082,132505715417264),(1083,1012659133566734209357168435218),(1084,16912711773),(1085,9187523493234663153830),(1086,292764765259038737),(1087,6494024117452704669832),(1088,132502963200105),(1090,1135039612953501872),(1091,1035927975893524519),(1093,7674638256168789745799),(1094,16711688337),(1095,119311240331438),(1096,544998782736703544),(1099,828750302836629639),(1101,9298028310144627376284),(1102,9150639005139001606187),(1103,102158438020457321854566470),(1104,563016481593065532),(1105,463924642386993199),(1106,1116981224716836919),(1107,544971292731113504),(1109,1080916691489529873),(1110,129205167063215),(1111,139102985822269),(1112,1139544862318485724),(1114,136355885498585),(1115,139102986403957),(1117,1433770),(1118,517946946456313882),(1119,9298023757610289201184),(1121,11745411217),(1123,563013732679901244),(1127,76473450479729091858415686),(1128,684599925757370391),(1136,91812979466262),(1138,4612122917624860639257),(1139,563012083009585200),(1140,7084252354570109820987),(1142,96768768565387),(1143,75264524579050225254211729),(1144,16175169744),(1147,9298280542513307254996),(1151,16712106200),(1154,684627416971264024),(1155,12953551008),(1157,1094477526070509718),(1158,1094477526070542490),(1159,139104060383445),(1161,103908211359776),(1162,14564253830),(1163,508960090112655377),(1165,139101174431901),(1166,1094498968359362743),(1167,563016481593032760),(1168,563003285842837578),(1169,517964540790104090),(1170,2028466290842674116885172300431366),(1171,127007620407462),(1173,100063276326966),(1176,1121528813870252208),(1177,1139547611231355057),(1179,2028466291749516060052333485178886),(1181,72845455022300008735309849),(1182,481939042305957930),(1184,563003285842771994),(1188,128108608635078),(1190,133606435250374),(1192,436896997308817433),(1193,1094503917638443208),(1194,84672664223889),(1196,106115422896285),(1198,132506655146167),(1200,1121528814205984976),(1201,508966138500882511),(1202,436899197539844125),(1203,563003285641101341),(1204,436884902009831449),(1205,3948067152569081397327),(1206,436897547668758560),(1208,463919145969926223),(1209,121502545149984),(1210,10738679831),(1213,563003285842886688),(1216,114904267309126),(1217,29319808788901229815406618),(1219,544983387359035417),(1220,436899747295928345),(1221,1121530462130856089),(1222,562999985160208413),(1223,1139547611231748280),(1224,136904768684215),(1232,6715177846115918069792),(1235,14351864154961266040838),(1236,136905372663961),(1237,508960090381549647),(1238,4464621029227030569039),(1240,9335137998014409965762),(1241,132506722107577),(1242,138555110088899),(1244,4169428084752130891850),(1245,136904701575351),(1246,8523220016997251612704),(1247,16644776141),(1248,106115489988765),(1249,463924643528040486),(1251,436884901674221593),(1252,1085473625417687185),(1253,562985691509047338),(1254,76169041687463665823301664),(1256,116560246309013),(1257,292766415130460189),(1258,481935743771099215),(1259,139101174210617),(1260,2454431560583041301546289728946210),(1261,1053945679448522926),(1262,8633918497494601515146),(1263,132506990731457),(1266,15089999657227778498594),(1268,16617114724944771795730637837180223498),(1269,124806851911818),(1271,3837386685927263756335),(1278,133603012305043),(1279,1121524412534620214),(1281,1139516821147566234),(1282,98414009008210),(1284,106114684551321),(1286,544999332492271641),(1287,16617195862012337906097615151594356742),(1296,9335151511563212128460),(1297,114905475383328),(1298,136903694680181),(1299,562985691509030944),(1303,4280162584141565976599),(1304,1085495067505336465),(1305,563013732679901276),(1306,136128068501605072126751667837006543773702),(1307,1121528812058198169),(1309,1094478076094898330),(1312,8929066404873044705419),(1314,48384350740487),(1315,14351864145614947368966),(1316,1094504467595583690),(1317,106113610752145),(1318,401447),(1319,517963990832963606),(1321,517963990832963654),(1327,1085495067505197165),(1330,213862662848611),(1332,16617195862012337906097615703833329682),(1333,1094477526137757862),(1334,76472675203001665288863776),(1340,1089998115900416135),(1342,136905572950073),(1347,1121515617918664857),(1348,1121502421899804825),(1351,76473745654662473696542925),(1354,1121523865061171353),(1356,562985691509096480),(1357,1089974476467519658),(1360,10737639447),(1361,2214813719),(1365,309521584144435491191459954722),(1369,1139543212648358064),(1370,57128644878783260614418486),(1371,819741454247182390),(1372,1116992773347090489),(1373,1058448728716075162),(1374,819750794995089425),(1376,11812593707),(1381,117269494144196338226946082),(1382,307039355139028688265558638620),(1383,1121528813870317752),(1384,292766414929133593),(1385,122105197422654854925770786),(1386,3800470679781707800623),(1389,133605831155925),(1390,132502896590993),(1392,8966176092743431454914),(1394,1053944579131490442),(1395,132502896558225),(1396,129207784259722),(1399,106115221553297),(1400,127005405601962),(1401,103366643761299),(1402,11745443879),(1403,9298280541961001042096),(1405,8523413684425008275478),(1406,873796744135131270),(1407,8966135548799832473746),(1408,106115489988753),(1409,1040432681274695830),(1411,9298280541961001042065),(1412,5755816532299695390737),(1415,8670987639222433071242),(1416,1040450824424702118),(1420,4280162589091381600311),(1422,517946396499173414),(1423,4169256924873861890073),(1430,100065759912075),(1432,873799495061913738),(1433,1035927976296177703),(1434,1121528813870399654),(1436,84122774093914),(1437,100615380688935),(1438,1121528814205796553),(1439,1139547611231699156),(1447,891803995953234055),(1448,102815075868819),(1452,1515695),(1455,127008760971398),(1457,1094503917638443174),(1459,12416573610),(1463,85221144526906),(1469,1139543212648366256),(1471,481935193277063238),(1472,4464580493531110973495),(1475,9664413743),(1476,1139547611231781052),(1477,6493974575657780330632),(1478,2028466291749516073564784185065478),(1479,1139544862251368636),(1480,11812593799),(1481,127005338452103),(1482,936845490254979217),(1483,1058470169796796554),(1484,1058470170803527855),(1485,129205167136943),(1486,136902151110816),(1488,127005405601927),(1489,96768768532615),(1494,544997684567400496),(1497,1139516821147680944),(1498,1121528814205984944),(1499,1139547607875936432),(1501,481935743771074586),(1508,136349643120727),(1509,84122774093878),(1510,16644243545),(1512,83569393999950),(1514,1089954680358510679),(1515,129204428857483),(1516,15637807279),(1517,1908911),(1518,1135044011470176432),(1519,508966136890007569),(1520,127555698098265),(1521,128658095595687),(1523,58639839069350577686372486),(1530,563003285641371677),(1532,14564303000),(1533,12953264273),(1534,129758144512204),(1535,517972787999858726),(1537,702640713217220636),(1538,12282364079),(1539,468430991934480422),(1540,14027415690),(1541,1135033558256771143),(1543,7084252339176946802713),(1544,792729752423284875),(1547,134156727894237),(1552,1121530463808970936),(1554,63228361768982),(1555,133047350132758),(1558,9298276039463032807607),(1559,76171477315285562806436023),(1560,522480785270988887),(1561,1094477526137757873),(1563,136902151209135),(1564,544999334170386488),(1566,1094478076094898346),(1568,8965959894120512241802),(1569,18777373889419200718953653516160606242),(1571,136903225057464),(1575,1135044011537260737),(1576,517946396499173398),(1578,100617059246230),(1581,468430992672481327),(1586,139104932995265),(1588,4243188036150669795353),(1589,544988887400054809),(1590,8928908745346887942176),(1591,702641815480746077),(1592,47153494062834282639663137),(1595,15772115119),(1596,9664462895),(1597,508942496047685664),(1598,265742617134940179),(1599,9298280541960531214511),(1600,136904701575361),(1601,481917599077490714),(1605,1099011913835569335),(1607,87971266240647),(1611,544988886527975456),(1615,127008761045158),(1620,1058472918575931567),(1621,136905372475552),(1624,563003285842821152),(1627,1121529913650503855),(1629,508963937799643153),(1630,87971467542675),(1632,436899746691678225),(1633,1433643),(1634,1121530462466408600),(1637,15503589551),(1638,563013731606028348),(1641,132506722107537),(1643,136905372598417),(1644,1116976276981907488),(1646,648571678695759951),(1647,153824247165813226898073070772647151149090),(1648,15571148995),(1649,436899197137412125),(1650,436899196936232992),(1652,1139547611231649980),(1655,12282355857),(1656,100617059352726),(1657,12282355862),(1665,136902151209120),(1679,136905372827793),(1680,508960090113040416),(1687,1089998115900424375),(1691,8121000024),(1693,6493974569610130817105),(1696,4612231017210728603704),(1707,292766964886396967),(1710,15503999161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29aa270c1fd1721 0x10ae0ba842b0326 0x301412d81970125 0x25ea049c1750506) (w 0x5563bd878b02aa 0x1cc2275c4530f15 0xb1642f869b058a 0x13c6349893b0fbd)) (q (w 0xe82275c4eb0ef5 0x4f423e44f393b2 0x640e4801a89ef 0x11e430784768033) (w 0x1c2c054868889fb 0x197a281c971080a 0x148c354873d026a 0x1d141d18736826b))) (q (q (w 0xcde0ff83368a0f 0x1cda284c8250ef9 0x30f2286c74100a2 0x1022291c6c5037a) (w 0x3261e38a530192 0x1e229cc1fd1729 0x107449d4035806a 0x152e10481528a87)) (q (w 0x1cea2abc2d1120d 0x19a22acc68304d6 0x15763a387db1976 0x1a0c34786970d11) (w 0x1dec43987868ae3 0x13ec341457b8ef2 0x13ee3c6873b0f56 0x1ac435a87f90d59)))) (q (q (q (w 0xe9e1d38bde8bbf 0x9d434c81c90d39 0x136c3dc45f584de 0x50433544db8f12) (w 0x115427f460f8f72 0x13fe23c847d1806 0x18760a581511805 0x15140ff8bb50bf1)) (q (w 0x2b2c1e785ba8c67 0x2ac63e43cf84ca 0xdac1b984d68b77 0x2ed41c2893086d7) (w 0x1a1409c86788c6f 0x4c435446398cde 0x198640b8aba8c7b 0x1a7e59a818b1769))) (q (q (w 0xb02352c6b9176d 0x154458c42c18aca 0x1b1e229871a8d57 0x13da372c00d0135) (w 0xfa406e44f7874a 0x1f0c618879081bb 0x125e24b84910f42 0x309a37bc4150805)) (q (w 0x66c12f470388fa 0x1ed408987ba8ea7 0x245c3a241138e46 0x3723c8c73d0ca6) (w 0xb4c2d840dd87de 0xfb4048826887df 0x327a048c227123a 0xf7c2cf4795830a))))) (q (q (q (q (w 0x2794302855b0b06 0x146628c84b905ca 0x114c4a080870885 0x13344d98594810f) (w 0x85e10b87b08f7f 0x38618c89d101c1 0x19423e0c02516bd 0x4b40a687231982)) (q (w 0x1fa6054801a8fcf 0x10fe2cc8203087d 0x5740b0893d0d9d 0x1b3e5ea84f682bb) (w 0xe4c49b845108ed 0x1bac190832900ce 0x2c3478bd512a2 0x72438887c30da6))) (q (q (w 0x1ea43db87870f32 0xe6c27947f38de6 0x90c0e383e5067a 0xbac2c1858508fa) (w 0x1db436982e718da 0x109c3a38275027e 0x74405044f38d1e 0x2b3411b824f0f0e)) (q (w 0x1f544e382e703ce 0xb3c2d984e90a02 0x11343e186d3051e 0x114c3f184550d66) (w 0x1bcc13588090fb6 0x20163f98747027e 0x170431186e112d9 0xb9c0f382af15a6)))) (q (q (q (w 0x1e1c135813f138e 0x113c22888050e5a 0x1bcc3e1876d0da6 0x72a402c7f30e8e) (w 0x18143e685c102d2 0xe6c0f281e71262 0x1f8421084250732 0x11e423d89c705ce)) (q (w 0x1f0c3b686d309e6 0x1bcc13588090fb6 0x1fcc3a3868f027e 0x1a3c3d488050f0e) (w 0x1cb41f181728397 0xddc3fe82b10386 0x202463d826304e2 0x1f0c3b686d303de))) (q (q (w 0x1fcc3a3813f0de6 0x109c3f084250842 0x12fc0e88c0686ef 0x13a431780a10f32) (w 0xe7c3e6852b0bb6 0x11f44ae81e9089e 0x123c3ea856b08f2 0x175c5bd85910816)) (q (w 0x1dbc3e1876d099a 0x7943f0850f19ca 0x13cc3f082830de6 0x1c443c3813f0a1e) (w 0x1f8c34787a90396 0x7620e8c7f30e8e 0xac40e1872d07c6 0x70e3f987470de6)))))) (q (q (q (q (q (w 0x11f4227839f0c09 0xf8e67286e108f2 0x1bcc0f381c305d1 0x7420e1c7f30e8e) (w 0x9c4175896913ca 0x1f0c1f186d30b82 0x1ea414181c30eda 0x1e1c28784f30fc2)) (q (w 0x1a3c09f81cb0e22 0x34820e1c7f30e8e 0x1e1c0e187db06ee 0x1a3c09f81cb0e22) (w 0x21f20e1c7f30e8e 0x1c943c341cb84ea 0x101a0e1c7b70386 0x1c420e8c327082a))) (q (q (w 0x18c20f3c7e11702 0x70a1bbc3410afa 0xad414e41c38016 0x167414e44218e8e) (w 0x80c2f387db0766 0xb6c3db81c303ca 0xaf44e086b2884b 0x1084212829d055a)) (q (w 0x10860ff81c2857b 0x1ea2212c76f0bd1 0x14043ea87870142 0xab4210842509d2) (w 0xaf615e87e3053a 0x1db436983b70f6d 0x108639687a90f86 0x1d1a212c43b072d)))) (q (q (q (w 0x165454a826305d6 0x10ee2268a6c884f 0x1f8225fc1fd0385 0x102c5ea84151352) (w 0x2c0a279c7b70f32 0x13cc23e450f8172 0x13ce3db8787074a 0x1d1c34782031411)) (q (w 0x13cc0968141027a 0x17c2279c7b70386 0x15f60e1856b829e 0x34843f0840b084d) (w 0x7dc0a088150962 0x1ac2be87470aba 0x1e1c27987db074a 0x1b3c34744278f6e))) (q (q (w 0x1edc3cc8787084e 0x9e43f587e2884f 0x114c22a812d027e 0x1e1c0e189ab1a42) (w 0x2f5434787b70f52 0x63457742798f32 0x109c3348ae7040a 0x2843ea44f38386)) (q (w 0x1f8c293804709d2 0x1e1c23e897b0732 0x8143cc8bd50f52 0x19a40e18add0342) (w 0x13cc3a3813f084e 0x1a3c3db82790fb6 0x4ac07382bc808f 0x2f5c456871f0e5a))))) (q (q (q (q (w 0x6841028047029a 0x109c33481c315ba 0x1f345da87e084f3 0xe6423e896b082a) (w 0x1f5405084e90a4e 0x1e643d4878704f2 0x2b740d082050f6e 0x9e621386690386)) (q (w 0x1f340c18bb503cd 0x14941cc84b112d6 0x1f5405084e90a4e 0x1edc3cc87a90f0e) (w 0x2b740d08ae7040a 0x1d1c21386690386 0x2e4432141e789e6 0xdbc0f38bd7057b))) (q (q (w 0x1d1c13c81390d66 0x70c3db820509e6 0x79e2138669008e 0x4ac35980f50579) (w 0x22b43a3871f0842 0x11c0a68a0917ae 0x19a40e181e70fb6 0x109c33484bf084e)) (q (w 0x103422789aa808f 0x24f4242862b0c46 0x13b40f281df0342 0x12a425889630a3a) (w 0x2dfc3e6831f0642 0x11c24787d512d6 0x1edc0f387db0746 0x1db43c387a90f32)))) (q (q (q (w 0x24c2023c1c30f86 0x107453641c38732 0x15e417341e784ea 0x1b7465486ee84f3) (w 0x72436e884f0392 0x2d8c0cb884e857b 0x72436e82bd0306 0x10860038b5e857b)) (q (w 0xaf4247818315ca 0x2e8a213c1c90dba 0xa8c3a98be70516 0x60c39a84270542) (w 0x1b7415e848f1042 0x1f0441c42a18392 0xaf4247880f0542 0x216c0e486dd0306))) (q (q (w 0x242a150c1c90dba 0x72439a8ae5017a 0x13741ca8406884f 0x107439b8b5f08fe) (w 0x1d0c04f80b90cf2 0xa8421380070342 0xaf436e885b0306 0x33c215ec1c90e72)) (q (w 0x10760e486dd0306 0xaf43a480930515 0x60c0f082a1083a 0x2002049c1c90dba) (w 0x105c690428b8392 0x42408388a08543 0x4265ec8528820f 0x2b9a15ec20b16f5))))))) (q (q (q (q (q (q (w 0x25ac345441d82f2 0x13a42298058884f 0x12c415e85250d26 0x109c0da845f0946) (w 0xe6420e8689064e 0x19fc34082db0ba2 0x2b9c0b2820515ba 0x1e215ec13b0d0a)) (q (w 0x81415e8529033a 0x1e215ec13b025a 0x4ec09681e1031e 0x12d45c68408883b) (w 0x12b434483271372 0x1a1c338851d0962 0x4ec0fe841c884f 0x1a245f08050883b))) (q (q (w 0x1a045ed8179031a 0x4ec461809f0cfe 0x3dc07a8904897f 0x18e409684bf0256) (w 0xe1452444bf85b6 0x21241dd832f008e 0x128401486750686 0x78457281a100e2)) (q (w 0x1c60038c0903c6 0x12d42df803d01c9 0x26e4251804306ae 0x19d434483270b76) (w 0x1c40b28181030a 0x4ac07380f908be 0x18e4343867b0ce2 0x1a0416d85d1025a)))) (q (q (q (w 0xaf4346813b0cfe 0x12fc00a841d0d0a 0x940f284268087 0x10c04f8ba30046) (w 0x1a3406c84bf002a 0x1a0416d85d1057a 0xe5a021c6850cfe 0x10242098475171a)) (q (w 0x732038c32700a2 0x1a44260868d01b2 0x1a2425684b11702 0x8c012867500e2) (w 0x1a1c338809f017e 0x1a1433f86810ba2 0x5416d80430ce6 0x940168028804b))) (q (q (w 0x6840b540298276 0xb6641829f0d16 0x122406cc5fd0d15 0xb410883ed08fe) (w 0x11c4491402d8cfe 0xb40238a530303 0x1a0416d85d10d12 0x736096812b01ce)) (q (w 0x60602381810ae1 0xaf623883ff088d 0xaf44b88b8d1305 0x1264038832f0666) (w 0x19c4014831f039a 0x19fc34085d10d0e 0x2400380430ce6 0x3e422f80e7002a))))) (q (q (q (q (w 0x18e409680250256 0x121a014c68505b6 0x2bc64185c90c0e 0x2bfc1f682450422) (w 0x25c423f83bf0792 0x60429682bd094a 0x19c424c832700e2 0x22f20c0c6810d0e)) (q (w 0xb40238b1d05be 0x60434481870cea 0x3e422f802902ca 0x54012812b01ce) (w 0x4b431c80070012 0x19cc342867f0ba2 0x30200ac2db0086 0x241407b812b02fa))) (q (q (w 0x6ac0b5868a804b 0xb840ec40298342 0x2bc527402d853a 0x248c23f847105b2) (w 0x16e40238ae90b8e 0x6ac0d480290d16 0x3403e802d0342 0x4b433d8671004a)) (q (w 0x59434082db0ba2 0x11c41ca8a52804b 0x4aa014c82d1246 0xaac4868817165a) (w 0x63c43f862c805b 0x76434681e50a5e 0x11c01681a102e6 0x9425d80f90052)))) (q (q (q (w 0x1744096867d02ca 0xb6c339867f0d02 0xb4326868a804b 0xa633f867d021a) (w 0x114c108827d0d25 0x11c1e389230a7a 0x1f634080f90052 0x113c10f8a0f14a5)) (q (w 0x20b4491853d08e2 0x43406c40c1878e 0x1f422f80c1008e 0x19c40128b5f08fe) (w 0x19fc34085d10d0e 0x18e402180150ce6 0x1a14096813b05b6 0x10c339867f00d2))) (q (q (w 0x2d7c23f8028804b 0x6340fc868c8053 0x5940b981910316 0xb40d086730052) (w 0xf2420240298cfa 0x19c0958005013e 0x19c40148bc900d2 0x19cc33f86810cf6)) (q (w 0x293a002c28f01ce 0x14f2014c0e712ea 0x17740798483010a 0xd7401e88410b9e) (w 0x11c44ea844306ae 0xf1c09c8413081a 0x140238029005b 0x4e4343867b051e)))))) (q (q (q (q (q (w 0x19fc34085d1025a 0xb6c34280150086 0x355a002c689004a 0xa4c33a825b04c6) (w 0x11fc29e82d90422 0x11c1e3816516be 0x1a449240298d02 0x104c20684710886)) (q (w 0x2bc1e78b1c80cf 0xca42da85b90b8e 0xa40338a53149e 0x19ec3388047078e) (w 0x3bc33f86810d0e 0x1144420402981e2 0x2534345407d889e 0xc7c339867f0bfa))) (q (q (w 0x3661cd84768183 0x15431584850181 0x1a0433d86710652 0x30629686890cfe) (w 0x19c421e809908ed 0x1a0416d85d10d0e 0x96459640998cfe 0x2c3c00683ed0256)) (q (w 0xd6c345810d0912 0x100a079c67f06aa 0x3c434080c10132 0x174434486730052) (w 0xff4221409985b6 0x26423a8471072e 0x1422f802901e6 0x4b4344802501ce)))) (q (q (q (w 0x19cc33f86810ba2 0xb6c34280150086 0x102403f82bc800b 0x56193897100ce) (w 0x541ff806900e1 0xa62128476804b 0xe7c1cd84730b99 0x541e080250052)) (q (w 0x10c3398005064e 0x19c42e886810cfe 0x1a1416d86870cf6 0x46c1fa86e4800b) (w 0x9622880d8802b 0x2e62021c1fb03e1 0x193a033c309060a 0x31e40254069922e))) (q (q (w 0x192448b868c8133 0x1c3c63487a68183 0x2f84046870281b3 0x364054806881e7) (w 0x3cc5f080990182 0x81c096801b008e 0x241c5db8193032e 0xb340e48c650d4a)) (q (w 0xb3448340698086 0x1a34054870e8183 0x304096847c81b3 0x19fa079c069179a) (w 0x54432480f3074a 0xe9438040f38182 0x2a4327847d0392 0x1a45e6812d01e6))))) (q (q (q (q (w 0x3040e481510036 0x3cc468870681e7 0x94a079c1c90036 0x2ccc383868504de) (w 0x724034804b0f72 0x1e22086c0f30086 0x5a4028825304de 0x6c0348bcd0096)) (q (w 0x46e07980430392 0x46c33184f70f01 0x1a45e680c102a2 0x14433f410d821a) (w 0x2f34086868901e6 0x4360e4801b00d2 0x43438580510e01 0x1a400d8bcd01e6))) (q (q (w 0x72438040f38392 0x10c0e48abc821b 0x4360e4864f021a 0x30608681510181) (w 0xe140c689270779 0x8242a589df05e2 0x4360798151059a 0x46e48b83d708f1)) (q (w 0x4ee34280a9184d 0x4ec23c811b1015 0x3040e4801b047a 0x1a45e68151025a) (w 0x65c5b14069821a 0x12246ae8bb30316 0x6f40c584208183 0x4946ae8a031766)))) (q (q (q (w 0x276c5c785410086 0x10c16680690182 0xb34483810d01e6 0x123a034c2cd014a) (w 0x2962558c210a82 0x3064c783d90699 0x14d4079c54d008d 0x1d8a086c3bf08fe)) (q (w 0x1594309411b99c2 0x1012092c0471096 0x208c0234169877e 0x5ce13b804682d7) (w 0x6ea0c0c4890f29 0x241c16581878512 0x241a0d4c00b025a 0x1442241bb8596))) (q (q (w 0x1433c41cd8152 0x34c13180a483b3 0x1444d582510e82 0x1cdc22986fb108a) (w 0x76409f84170e96 0x5ec00581a90ba2 0x194a052c2270422 0x4fc09e882f09c2)) (q (w 0x4b42f281d9101a 0x7c60fd8a888353 0x203407c8c8f102d 0x1ac0a081350e6a) (w 0x4b411581a903e2 0x4ac15188ba80d7 0x19120f8c12d016e 0x153c2298d1f1466)))))))) (q (q (q (q (q (q (q (w 0x1d5c3b387770a16 0x3e007831307ee 0x8ac007880d102d 0x3c40686c2801f) (w 0x8ac0d4806b03e2 0x4b45a8400f814a 0x4ac07c889680d7 0x18940c280b70a62)) (q (w 0x203403583ed0bf2 0x2e72035c00f025a 0x4b44ac81ad0402 0x34c1028bdc814b) (w 0x1d2c32984531356 0x105c09e87370e76 0x1ac05281d9027e 0x21a035c00f02f6))) (q (q (w 0x3e44ee8a450076 0x1d2c399869d06b6 0x4cc39b873b0d7e 0x174c0ec813f082e) (w 0xee005828f02f6 0xec0058959030d 0x88a007c00f00d6 0x32ac2ec81a30816)) (q (w 0x1ae005803b825a 0x4b403582d71a05 0x11fc34f406b801e 0x13a426e80d30a1a) (w 0x114c1ad8295108a 0x1cec3a588010142 0x4fc20b81ab0e6e 0x1ac2e981d908be)))) (q (q (q (w 0x3c0bd804b0016 0xe7c078893680d7 0x11dc0128a451776 0x1cfc3a5845313aa) (w 0x105c39b873b0d7e 0x174c0ec845f027e 0xec0a1408782f6 0x3c043806b025a)) (q (w 0x21e05c8c548077 0x18ca052c03b00d6 0xefc333854f09d2 0xa5415a8ccd00b2) (w 0x1944336837d13aa 0x5042e585b70b86 0x166007806b05b6 0x24845bf83fd08ed))) (q (q (w 0x194c1ad8453074a 0x16dc2e187430e96 0x5ec09680590be2 0x2a2202cc03b00d6) (w 0xa543a241438402 0x1cdc39d8bdd08a6 0x61e3a1874b0e2e 0x17e425380210b29)) (q (w 0x2cc01183ed0026 0x84414e80e70256 0x94c12a826305be 0x2752010c165025a) (w 0x114c49e8211021a 0x1ca438e872104aa 0x6840c380210e62 0x15fc0f081df02ca))))) (q (q (q (q (w 0x3c096803b0286 0x860358059014a 0x8e03581fd00b1 0xdbc49e847f07d9) (w 0x1c044e586990422 0x1c3438a86f90e0a 0x6840c380210272 0x1640a1802303be)) (q (w 0x3c096806b0076 0x23b40df4021814a 0x77c010809f0256 0x4b4007806b0046) (w 0x115c27a859e801f 0x1b343de89248043 0x39c4ba82508047 0x1662058d208077))) (q (q (w 0x2c3bc80a90cfd 0x1c1c23189aa80d7 0x1c0438786990e2a 0x50e3648582814b) (w 0x11a0c3c547008d 0x152402341a98a8a 0x7e6244804683e3 0x123a111c52d0add)) (q (w 0x150402342598a5a 0x8c6296823084b7 0x11a13bc565008d 0x89c02342938ad2) (w 0xa562b38046844f 0x1232115c22b008d 0x14b445a429d8a5a 0xb3629688f68557)))) (q (q (q (w 0x11a16bc90b008d 0x27f402342db8fee 0xc26301804685c3 0x11a199c52d14f1) (w 0x14b418b427f84fe 0xd0e56d8046862f 0x11a1aac52d1481 0x15cc02343cf985a)) (q (w 0xfd64a9804687af 0x11a20ecc33008d 0x29ac0234421987a 0x109e6178046884b) (w 0x11a21ecb89008d 0x14b42b64457936a 0x12262968c4e8907 0x11a246cc8b008d))) (q (q (w 0x2bfc023448f931e 0x12ae6748046894f 0x11a1f6c3ed008d 0x310402344bb996e) (w 0x13b62968a9a897f 0x11a1e6c52d0799 0x75c023411f823e 0x13ce2968d2e83af)) (q (w 0x13e2196c52d0659 0x3ec02344f58a5a 0x13e6362804681f7 0x11a286c57f008d) (w 0x243402345278d72 0x14d659f80468a5f 0x11a1a6c34d008d 0x2d8c02343f787ee)))))) (q (q (q (q (q (w 0x150651d80468a7b 0x11a0fac52d03e9 0x14b415f4545982e 0x95e12b8046857f) (w 0x11a134c269008d 0x126c02343eb87d6 0x148e29180468937 0x11a2a3c52d0af5)) (q (w 0x10ac023436586ca 0xb0616080468857 0x125a2a4cae1008d 0x198402344978a5a) (w 0x24604880468a97 0x4ea2a6c52d0e05 0x304023413b8a5a 0x157649980468183))) (q (q (w 0x11a0c0c181008d 0x14b40a1400f801e 0x50e089873c808f 0x32ea24ec13f0939) (w 0x301c3c7452d8fea 0x14fc1f545658efa 0x1eec3cf8723020a 0x125624a87b887d7)) (q (w 0x22ea29fc2e90f21 0x9645af4567836e 0x2f8c1f64569836e 0x120426c456d845a) (w 0x1e7c20a87aa89b3 0x1ee467186b48adf 0x12435445718e5e 0xebc66f45738e46)))) (q (q (q (w 0x122bdc44f0af3 0xabc2bd457d827e 0xbac173847d08f2 0x1c8c690871c8af7) (w 0x3b4491457f8e56 0x1676099896681db 0x1c122dccd210e1d 0x1bea2ddc69908aa)) (q (w 0x11e437c813900d2 0x102c2dd870501da 0x16ee383801b0d32 0x193c544820d0149) (w 0x4b409c81370df6 0x1c1c2ce89670cea 0x16ec38a86990816 0x41c4918704814b))) (q (q (w 0x1a64205896708c6 0x1c4c00d85bb0e2a 0xcc2052c707014a 0x102c16882f304c6) (w 0x181426582e8820f 0x1812198c3af0af2 0x154c2aa82790996 0x4fc0d186fa84f3)) (q (w 0xebe0bc88c28347 0x118e34c81330e0d 0x1a64168820705e9 0x4f409986fb0c9e) (w 0x19d4383812d027e 0x193c09b87068997 0x1c1a2bcc4cb17f6 0x15e437d459d8272))))) (q (q (q (q (w 0x20c37d45798b3a 0x1a6438384cb0282 0x7f403940838af2 0x15e0958bcb00ae) (w 0x2c02b84e1156d 0x1bea02bc12d0062 0x15c34c859d17f6 0x15c231867480af)) (q (w 0xb441038b0088c7 0x1bec09f87068997 0x118c02b86750996 0x15c041864e80af) (w 0x4dc5fd864e80af 0x1a6438381330cea 0x20c2ce86fa8107 0x64c03940838d32))) (q (q (w 0x132e09685f088c7 0x22ec0fe887f1069 0x193c1b7803109c2 0x2c26586fb0282) (w 0x132e041812d0e0e 0x239a270c21103e1 0x169420f847303d6 0x14f425c8aab0e1a)) (q (w 0x1b6448f85850b06 0x1aec109870b075e 0x1c4c5e687150dfa 0x66c0c68263055a) (w 0x241c16586f905ee 0x4f432782070346 0x1c1c09f86fb025a 0x15c04184cb0cea)))) (q (q (q (w 0xe6436383d283d7 0x221429e85290e16 0x1bf435d85830ab6 0x1c4c5e6801b0e2a) (w 0x1c0402b818d04c6 0xbdc0cd81eb0e1e 0x4f432782070346 0x4fc37d8083025a)) (q (w 0x247c26586750e0e 0xbdc5e6871304c6 0x1bec32782070346 0x4b4383813f027a) (w 0x19d404180570e2a 0x183c3a440838996 0x1a6c09c87228347 0x11e43ad41eb8e2e))) (q (q (w 0x204424a86b487a7 0x2934175441f88f6 0x132e41e88628973 0x84a1eec3dd0f3d) (w 0xd145884213882a 0x1a0c01d89228ab7 0x15c13186770436 0x76411e81c91236)) (q (w 0x86c390403b825a 0x1c8a11ec251149e 0x275c11e8c51082e 0x72403480570152) (w 0x15e6226817b0076 0x31442ac80cb149d 0xc8c09f8c248197 0x9140e680ca8647))))))) (q (q (q (q (q (q (w 0x29a43be40cb82f6 0x1024223844301de 0x1e7c1e387af0d96 0xec20b841b0822) (w 0xec191844d02f6 0x9162bc844d02f6 0x34c3a181e9062d 0x174439b89ab13aa)) (q (w 0xf1c18e80d38e6a 0x4fc24e85d10e6a 0x1b6c65e8830862f 0x1df434b87b10666) (w 0x27c06383170f3e 0x117c0658083048a 0x11a40bd803b025a 0x31e2bc844d08ce))) (q (q (w 0x2bf415289d50f65 0x2fc11840cb8eb6 0x1df4095808f0196 0x3e413e812d0afa) (w 0x15e41d483c7059e 0x5ec226803b018e 0x105c069849c811f 0x23c39a873d063a)) (q (w 0xec2bc83a9078e 0x11a4233844d02f6 0x23e09f863c8077 0x7640478c0f0e79) (w 0x94205fc03b011f 0x2a452740c784c6 0x1a9c0bd82f90197 0xec0e480570266)))) (q (q (q (w 0x31c57740d3817e 0x2a4391821b040e 0x72402b817b00d2 0x1a0a02bc0d3017e) (w 0x5ec034867701da 0xec22680570cde 0x4bc3544057817e 0x15c0d6865f0d0a)) (q (w 0x4e4356403b8076 0x76202bc7b10e82 0x153c27040bf8016 0x102c04189a0818f) (w 0xf0c30f40d38e0e 0x1c2438585030d2e 0x26c412c83c50dfa 0x102c1d1839f0e1e))) (q (q (w 0xdc438380a5020a 0x1c5437f801b150e 0x11f423c80d30e02 0x34e383840b0106) (w 0x16c2082c3c70655 0x11343838ab50556 0x87c077829e825f 0x17140b180af034e)) (q (w 0xcd4386807d0c46 0x293c52989b1003e 0x9cc198801b0e1e 0x1bf435d870904ea) (w 0x1144227847d0dfe 0x1c5409786f90e26 0x1c1c23c80d312f6 0x1bec38280830816))))) (q (q (q (q (w 0x160c19e8278803f 0x1c2437d801f0b0a 0x114423e86fd0d76 0x1c5409786f90e26) (w 0x1c1c23c80d312f6 0x7e38280830816 0x29400f814b020d 0x34c3898479089a)) (q (w 0x1c14383897b0e2a 0x158a00fc0830816 0x3bc29d829b0486 0x2a3c38a40a5843e) (w 0x25ec387844d0732 0x1c04690847908fa 0x1c1c00f89bf0e0a 0x1c7200fc40b0106))) (q (q (w 0x2be108821b04fa 0xb7c0d08af5049d 0x34e10d88bd1092 0xa9c08e808b0461) (w 0x114c0a0874a8117 0xa62083c5c306fa 0x4be10d81e30342 0xb61e3802d088d)) (q (w 0x1aa210fc2b90015 0x4ec383423187d6 0x4b40e4801b09fe 0x9160a7814b02a2) (w 0x9142058c811799 0x17c40054245829e 0x19fc065870084e7 0x1c042dc870684f3)))) (q (q (q (w 0x9bc48f42a78106 0x2a452787ad0f56 0x1544517891e8557 0x1a4415cc3c7149e) (w 0xbe633a86830d26 0x1c1418bc9cd0e0d 0x2f3417c82ab0106 0x239438a42f98036)) (q (w 0xcae04187050e0e 0x724139848905f1 0x11540764331848a 0x19bc34286830cee) (w 0x64c4e0433384e6 0x6c19982d11236 0xcc403482450392 0x4ec0d684fe8667))) (q (q (w 0x8240cb8be1054e 0x6c17b891b0312 0x2a411e413b8392 0x2a462841ad854e) (w 0x96211ec7070e46 0x105c0d68d5d0222 0x91409d8263047a 0xccc061833100d2)) (q (w 0x2a088c1c90036 0xb4658413b96b2 0xb622983a31356 0x248a0d6c13b0ced) (w 0x8f652784791546 0x2e845eb836f0025 0x9163b9881b03ca 0xcc605580ad1249)))))) (q (q (q (q (q (w 0x263435a82450fad 0x8f420a883b0436 0x8f61e389d50016 0x44411e8d410e91) (w 0x1ee415a88a0847b 0xa34088823d0e7a 0x8f600c82630502 0x154c5298a0f0885)) (q (w 0x94429d80ef015a 0x3be10d83c71246 0x1c1c38a84530479 0x11fc6ae423d8502) (w 0x8f600c823d05b2 0x94414d8aa305cd 0x1eb410d82b50e76 0x44411e87050e76))) (q (q (w 0x1e2211ec28104c6 0x1c043c586ab051a 0x64140823d0ef6 0x19e454c8692847b) (w 0x98c088823d03b2 0x964013423d835a 0x9e26083831262 0x1a3469086f10079)) (q (w 0xabc0f28ce5004e 0x1a1c17382eb055a 0x1a14341867b0ce2 0x6413181d90cf2) (w 0x8f40d68111051a 0x6b64b98a6c804f 0x19e43428bcd0d22 0x444013813b03b2)))) (q (q (q (w 0x19fa013c23d04c6 0x962013c0270276 0x64c6ae8af1036a 0x117211ec00b0277) (w 0x2acc0a982458732 0x96433988090d1a 0x98c0c98d5d0276 0x76434286810cf2)) (q (w 0x9e0888027047a 0x2f3209dc97b0d25 0x1a344bd840b159e 0x1a1424c8693005a) (w 0x1a04343867b0d06 0x8f62648be0805b 0x1a32140c4c90b29 0x161c1b181f51a42))) (q (q (w 0x76411e828101a2 0x7d633e867f0d0a 0xa942768af3068d 0xc64426825909be) (w 0x1a32111c4830446 0x88c25884c512c6 0x13a423c844d0b62 0x1a140fa8bcd0906)) (q (w 0x19e433f802d0cfa 0x9c147811103b2 0x11540ec8cd883eb 0x8f423c42238d0a) (w 0xb3c33784550446 0x19fc341802d03ea 0x4440ec86790d0a 0x1472016c28f004e))))) (q (q (q (q (w 0x1cec3d3865d03ee 0x406080835483eb 0x2a030c0610015 0x88e00581791006) (w 0x88c12c8179193d 0x145c41742238016 0x88e111802c847b 0x4ac05980b70025)) (q (w 0x12c40fa4281828e 0x1eac2058595159e 0xe942e1881108fa 0x2a8442441f58cba) (w 0x2b740b281a104aa 0x1eaa152c21b15ce 0x3484408840b043e 0x4ba157c79f0ef6))) (q (q (w 0x954628816505be 0x34c0738955013e 0xa943d385eb055e 0x1cec3cf8019029a) (w 0x88c390821b0222 0x9c005850f0e0a 0x1dec3cf81f50186 0x88c00c8111004e)) (q (w 0x124351412f8186 0x1cf20fac7370e3a 0x338c3f342a58ae6 0x289458c42af88aa) (w 0x1a6c34c86b505bf 0x7d42058415055e 0x143c0d082a509fe 0xf1c08880270016)))) (q (q (q (w 0x30c1118019025e 0x202a0fac147025a 0x104c1328379159e 0xba423d841f0816) (w 0x126427f88a705d6 0x1a5434c8c0304cb 0xabe0f280190d3a 0x115407687e70e39)) (q (w 0x444013850f055e 0x4bc06182230032 0x7d40ef8147025a 0x2c2432f40ed8016) (w 0x794076873d0e46 0x4440a381f503be 0x3b6061800b0446 0x9920fac3a508f9))) (q (q (w 0xe9437c86bd03ca 0x1c5c32881410e3a 0xabe45d800a84cb 0xba643285690025) (w 0x16cc087802f01b5 0x36c26f8c9e81b7 0x76c22684530e62 0x39c2238007037e)) (q (w 0xdbc17480b70256 0x143c088872304ca 0x6409783c7004e 0x76c07680c30446) (w 0x38a06dc00b055e 0x212400f410f805e 0x22408782e884cb 0x4ac073826501be))))))))) (q (q (q (q (q (q (q (q (w 0x68406180270a1e 0xba2087c00b03b6 0x36c08780b3016e 0x3b400582af03b6) (w 0x2dc0bc82e881b7 0x87a059c00b0166 0x15c2087c0c3004e 0x4c04b82a5082a)) (q (w 0x38c0ce811b1822 0x126407680db01be 0xf1c013800b0222 0x30c1118019025e) (w 0x43e059810f0342 0x36c0a6802b01c5 0x9c005818503c2 0x212441941db8186))) (q (q (w 0x2240818ab7043f 0x255406f80e7009e 0xa92044c1a1029a 0x4c04b813509fe) (w 0x38c608819d0236 0x3b406d810f01be 0x444013800b0932 0x68409780c30446)) (q (w 0x76c04480b303b6 0x9c005850f0446 0x111a044c0b30186 0x87c07a88490492) (w 0x6841e380e7009e 0x2554076812a809f 0x4bc1118019009e 0x143c044801f0166)))) (q (q (q (w 0x13e06180270016 0x784044c1fd01b5 0x13e005804f030a 0x2c027808903bd) (w 0x210c31b831c809f 0xb8c2bf40898866 0x214416640978e46 0x2f34260893101aa)) (q (w 0x36e5e8877c8167 0xbac258826317c1 0x24a06fc1f71976 0xbb432f40939002) (w 0x3b64dd8bcc81c7 0x40e32f81cb0f71 0x11f41cc81530119 0x40c342410f8986))) (q (q (w 0x40e04984c3021e 0x43e046847d18f1 0x1b8c07689bb0205 0x19e2076c111009e) (w 0x38c20b82bb01be 0x6c26180b301b6 0x46e0fa86488207 0x13dc32e80cb0c9d)) (q (w 0x1dea065c01b0236 0x130c08180cb04f2 0x444076801b009e 0x1c1c05482dc8197) (w 0xd9a081c6850036 0x197c08180b301be 0x130c065873d0efa 0x2ce0768111009e))))) (q (q (q (q (w 0x1c1c32f826b10f9 0x32e261873d0d0a 0x3b61cc89310119 0x444261847d0205) (w 0x2cc21b80ed0816 0x35404440ed809e 0x12a044c8751262 0x3b4044884f021e)) (q (w 0x10dc20581110986 0x412044c04f0166 0x113c1e684970c12 0x11e41d283b10756) (w 0xe4c52940b388fa 0x126423e80b30cb2 0x2ce63c84c3170e 0x1c1439d89c70d05))) (q (q (w 0x2f340c98ace81ab 0x83c05880b30816 0x224088804f039e 0x38c06f87ec8163) (w 0x26ec00d40b38986 0x36c0ff83670166 0x13c088840b179a 0x2ce058804b0112)) (q (w 0x130c3c781190ef1 0x37e08880b3009e 0xbac0c188250191 0x1cf434281030962) (w 0x130c690851d0f3e 0x3b623e87b48193 0x3b4064847d0ef9 0x13c261808d01be)))) (q (q (q (w 0x12c04481e50222 0x12c0ff80b30162 0x25a044c0890162 0xebc044409788be) (w 0x19d420b82a68113 0x1640a140b18e0e 0x164c0e6806b01b2 0x11fc2a7805301a2)) (q (w 0x15641e382d91632 0x2c410d804b04c6 0x13c04480970036 0x202406c40598222) (w 0x1ae12881cd108a 0x7344228c7b01b1 0xb64156847f00a6 0x1ac2ac8059078e))) (q (q (w 0x2c402580970436 0x13c00d81110112 0xf1c375873c80a7 0x25e2ac826b00b3) (w 0x22a02cc0590e75 0x23c15680e7089a 0x182c4168443025a 0x10441b38925163e)) (q (w 0xf1c52780db0836 0x59c128821d02be 0x6c05880a904a6 0x174415087a68117) (w 0x164045877b0f3e 0x2c4029802d012e 0x12c00d804f092e 0x1532016c1110112)))))) (q (q (q (q (q (w 0x35420b81e50386 0x14e00d879f0ba2 0x2f84204818d1049 0xf1c52780db082e) (w 0x6c05480530036 0x8fc61040538982 0x9c11186830cee 0x44400d804f00a6)) (q (w 0x21441954053805a 0xb40298675003e 0x79a00fc01b009e 0x1c1c389802d92e6) (w 0x1baa029c6fb0106 0x9443cf84fb0a66 0x14c0548bcd149e 0x1a4421d80ee80a7))) (q (q (w 0x19c434386750cee 0x76433c867f0d06 0x16a45e6801b0446 0x13c088801f05f2) (w 0x2f342d482f900a6 0x13c088801b003e 0x1e2409f802c803f 0x9644ae402d8efa)) (q (w 0xbac15681e50706 0x964254405385ce 0x16142a784b11162 0x14c09f87b90b06) (w 0x1ee44488a0e80b3 0xec23c84430d96 0x28c18f8059089a 0xf1c5278a53014e)))) (q (q (q (w 0x1e7c2e8805280b3 0x79c26d405380b2 0x182c457858280b3 0x16409f87b50f72) (w 0x11e440487b480b3 0x14c02c844d0076 0xe4c23e4053805a 0x1eac3dc8a53027e)) (q (w 0x125c016805304ea 0x17bc3dc4053979a 0x202451184f080b3 0x9d440c87bb027e) (w 0x1ee402c89888117 0x14e5e680530116 0x1e6c69080eb0f2d 0x14c3c7817b0ef2))) (q (q (w 0xe42794053979a 0x13c029828302fa 0x13e088801f0126 0x13c013822309e5) (w 0x7e044801f0096 0x9e16288e90e95 0x13e13684150a29 0x1c5a029c4390fc9)) (q (w 0x17b2013c027058a 0x21403e8235052e 0x112c221825304aa 0xc41de405989ba) (w 0x1fa44704037806e 0x53c34281c90e0e 0x8cc095408983c2 0x77a045c70703c2))))) (q (q (q (q (w 0x25e0fd88ed037e 0x3e43cf88790a09 0x10e04b80e70086 0x72402181fb0115) (w 0x77c0d084c68087 0x1eec0f288e68117 0x2343da87b30116 0x22e0a887bb087e)) (q (w 0x10e02181fb0111 0x69c0b180630b79 0x22f414c804501d2 0x99c0fd82f1055a) (w 0x53c0a886850cbe 0x1aa43d787590d96 0x1ecc02182631236 0x1c8c0e487070436))) (q (q (w 0x254060408980d2 0x1df204ac1c9024a 0x11b445280950112 0x98c0e4870700d2) (w 0x98c236808b0086 0x23c17340438086 0x13242478263051a 0x22639e82ad059e)) (q (w 0x84420283bf02d5 0x1a1413180a904a2 0x10f41c48a870582 0x1d6c03480890956) (w 0x22620587070036 0x2e341c780ad080d 0x11cc1cf84470892 0x134c2cc82608117)))) (q (q (q (w 0x137204ac0690eea 0xc0417e804b0356 0x2b0426e40978e32 0x80c058c30105fa) (w 0x1dc204ac095012e 0x1b427488a712c2 0xbec1cb81a50732 0x25439984d305fa)) (q (w 0x2c40f282050caa 0x1d644e3867a812f 0xbf426e81d30016 0x25c02587330602) (w 0x188204ac74d012a 0x24843ba4097856a 0x7e43ac875508c2 0x2543b282ff05fa))) (q (q (w 0xcdc3b84095803e 0xbfc2018759082a 0x1d443a6898105f6 0x1b7a058c2fd05f6) (w 0xc0417d80b11146 0x1d6204ac0950ec2 0x2c617f82fd1242 0x2ce17f82fb0ded)) (q (w 0x55a060c7ef0eb1 0x3043a640c983f2 0x2543b482fd05f6 0x105c4c5867a812b) (w 0x30604a86fd0816 0x30206ac34304fd 0x394059877104ee 0x1d4405887750eb2))))))) (q (q (q (q (q (q (w 0x1b043ae830d05f6 0x1d5418580030002 0xe0a388548003 0x20fa058c4230ea1) (w 0x1dc433d80b9140a 0xc040588415082e 0x1d4404a86fd05fe 0x29f2000c7590002)) (q (w 0x14ec1288a4f0a9e 0x13ac2298158812b 0x131c23e84790bd6 0x160c2aa83a08163) (w 0x2f344c440b38b0a 0x11342be8cd88183 0x2f34155817a81bf 0x1d240e4871319b2))) (q (q (w 0x37e226869101be 0xaac34182b90d25 0x31448f874a81d3 0x7240ec83230182) (w 0x5ec06f80e90106 0x11345e684790076 0x3065ed848e8077 0x1a0c062c31b0015)) (q (w 0x3484205841701bf 0x3a63c6877b0f3e 0x94a075c4c90a79 0x1c1444385590152) (w 0x289c39040ed8d06 0x1eb423281e5083a 0x1e340768283091e 0x1e9c1ba873b099a)))) (q (q (q (w 0x2c373875701d2 0x156c14a888e81db 0x14a43df88290316 0xce423e40ef899a) (w 0xe643cf800b0207 0x1e9c3c680ed01de 0x28dc08140ed81d2 0x14941cc83850f3e)) (q (w 0x133407681ff066e 0x1e343ab80e90f4e 0x170c47789a881d3 0x1e7c3ab83750ba2) (w 0x1cc1c383ba81db 0x311c2e181fd0062 0x1e7c096828d0be2 0x14e42e140ed81da))) (q (q (w 0x179413d80ed0f3e 0x1e7a076c0e9025a 0xbdc103865d027a 0x2c341827b0512) (w 0x3a6074812d01da 0x33343c589ab0fbd 0xab420580990442 0x65c24785910a9e)) (q (w 0xbdc10382f30bca 0x3a41448cab0bb2 0x2fe401a40ed825a 0x130c447834b025a) (w 0x4fc36e403581da 0xc4401a40ef8dd2 0x2ccc2b24035911e 0x13240c887b11662))))) (q (q (q (q (w 0x942081c4b10b1a 0xa0c04181058152 0x5ec081859104c6 0x1d04131805c821f) (w 0x2114041805104a2 0x43c09f88010e6e 0xfcc00a81f10422 0xd418a83f107d2)) (q (w 0x130c047817b0816 0xd607681d901de 0x13f4264835307e9 0x3c02884530e82) (w 0x1cdc422874b082e 0x130c0bd873d1002 0x2e3426b405d83b2 0x4342e9824d01fa))) (q (q (w 0x101c20480eb0836 0x20941088b3302ce 0x634041825104a6 0x5ec2ca899104c6) (w 0x1df43d786cb03b2 0x4361b2805d0afa 0x16c0f78d3b0a39 0x13340ce831d0f6a)) (q (w 0x16e3ad84b109a2 0x264408681cd0105 0x23c0bd812d00b6 0x15f447f82950986) (w 0x3a401a836500ba 0xd607681d901de 0x101c1a4857d0a11 0x156c59880830152)))) (q (q (q (w 0x11ac44780150622 0x16442478bf9052a 0x64c0cb859517c2 0x130c0ec80350316) (w 0x56076817b011e 0x164462382950869 0x7840c7818d00f2 0x4b426181fd17b6)) (q (w 0xe3201ac01501da 0xd426181fd17b6 0x31400ac0ed002a 0xeec63f850c806b) (w 0x1cc2478387150e 0xc45ed8cef00f2 0x4b40058431051a 0x195a02dc015006a))) (q (q (w 0x1763ad87350282 0xf9c00981b70ad9 0x78445d836f02ee 0x4d402e8c0501db) (w 0x4b400585e500b6 0x3c263405b802a 0xcbc5a78012801f 0x68400784bb0ace)) (q (w 0x17424781e306de 0x7f40ca8197026a 0x179402d818b03fe 0xa3401a84310016) (w 0x1eea007c12d002a 0x11f429f873d056a 0x102c63b801588b2 0x7f40cb808d0b2a)))))) (q (q (q (q (q (w 0x3c0f281ff03f6 0x197a01ac00b051a 0x5423e873d1156 0x3b45c54015811a) (w 0x782018c031029a 0x5202dc28d0ff6 0x22b4286803115ee 0x484146800f0ace)) (q (w 0x2c01a805b0816 0x1760ba810a806b 0x2c02e80c10069 0xa340604035851a) (w 0x3c66180b080bb 0x17402d840b17ba 0x2c202dc00b006a 0x18d448a8b930342))) (q (q (w 0x2dbc15440c18816 0x2d3c14781a1055a 0x54058853f08fa 0x102c21880c1065e) (w 0x6540cb808d0b2a 0x62c0ff81fb03fa 0xd402e805b03ca 0xd6005828d001e)) (q (w 0x1d6c3dd80fb00c9 0xe2c3ef405b855a 0x17623e897b08f2 0xa0c0be887b0959) (w 0xc5421a40658992 0x824368887506ea 0x52c27f80988163 0x10a2060c1cf0312)))) (q (q (q (w 0x52c0608099011a 0xa2400782f70312 0x3060e780350162 0x2f840e7805d0131) (w 0x3a40608197040e 0xd40588289001e 0x62427f81028133 0xfa40b5822d001a)) (q (w 0x102c1fb84d1086a 0x3442ae8bb305a2 0x2641b28277091e 0xd414481c9001e) (w 0x16b426f81dc8133 0x75c2ae8cc50096 0x3061448277023e 0x12c61b81b30bc9))) (q (q (w 0x31dc04c80350182 0x146a04cc0990096 0x11ec3da822501fa 0xa240078879011a) (w 0x26401a80b1111a 0x30416586f48183 0x2f8410c40c18512 0x30dc165887917b6)) (q (w 0x2c414480c10086 0x172060c099006a 0x10c0fd8bd917c2 0x38a021c0b10512) (w 0x17422e83670766 0x6c021804b18f2 0x226a021c0b10392 0x304021820703da))))) (q (q (q (q (w 0xa2401a800f01d2 0x331451040438132 0x10c1b2827717f2 0xd414480b10132) (w 0x47c1ec848e8087 0x8b423e808880bb 0x20a41cc89150012 0xfc41f486ed02d6)) (q (w 0x3c256855b086a 0xfdc1b28bf90816 0x6340cd828304ee 0x14d202ec03500ba) (w 0x1742fc40898686 0x1bea02ec3650112 0xc24035c2e700d6 0x98c1418b670036))) (q (q (w 0xfdc4d88043001e 0xc6401a8bf904ee 0x22402e890f09be 0x8441f884ab055a) (w 0x2661b283e902d6 0x2c63a08c5b0df5 0x31ec346826b13fd 0x12c400d806b0162)) (q (w 0x1f2c028878480d7 0x200400c809f18f6 0xc24035848d04be 0x26424781d703ba) (w 0x5ac26f82ad0422 0xfc41f4890f0956 0x102c021800f0632 0x1524293808908fe)))) (q (q (q (w 0xd45fc805d1362 0x1ae1b2827707ee 0x192c38780d904a5 0x11f204cc01b1012) (w 0x26604c873d0a0e 0x45403d82e70f21 0x16b415682d3022e 0x2d9c5cd84df0b5e)) (q (w 0x98c14180990096 0xd2c1a78351091e 0x1524293806b086a 0xfdc044805d1362) (w 0xd9413b840b17f2 0x1760218035001e 0x1a4a035c1050d09 0xc5c035897b020a))) (q (q (w 0x10d41f481f10422 0x6c01a85f90ab6 0x162c06a818d04c6 0x3a4007805d0816) (w 0x90462187de80d7 0x33c0668829067e 0xbac228844f0732 0x11e423e80a912d2)) (q (w 0x1f1c3dd86930e96 0x1df203dc0010dae 0x1a143d880a900a2 0x3a403d897b0113) (w 0x17400d8035001e 0x152418b82630086 0x3a42c583f700d6 0x2fe4205805d001e)))))))) (q (q (q (q (q (q (w 0x102c18b406b806a 0x3c205897a80f7 0x2024025409981d2 0xd143da80b18c6a) (w 0xa5421a834b167a 0x13242a485910a16 0x1a1439e826b0112 0x2fe420580990eb6)) (q (w 0x174021806b00f6 0x6c074800f006a 0xd1405887de8113 0xa5421a834b167a) (w 0x13242a485910a16 0x1a4c135877717f2 0x1ac03d80890e96 0x3c01a805d0086))) (q (q (w 0x1443c5406b81d2 0x1a4c054806b0fa2 0x3a400d807b0112 0x102c02e8035001e) (w 0xf440a2866c80d7 0x1e2c69087df160e 0x1ac141840b001e 0x1ee02e87770f76)) (q (w 0x89c25f877f0bf1 0x44a044c2e10122 0x1e400a409992f6 0x26604c88008163) (w 0x12c60281fd0029 0xa0c044840b0132 0x174035807b00ca 0x56074800f0086)))) (q (q (q (w 0x47443c82c50b45 0x12c09481271002 0x5423283d10942 0x10d4235809b0622) (w 0x1ec2c8854f052a 0x19404482d505c2 0x1ac141803517f2 0x2c200ac04300ba)) (q (w 0x6441dd825f024e 0x1344266819d032e 0xa0c0328089002a 0x3c2058bf900d6) (w 0x5602e8043006a 0xb8a032c0990095 0xd9c0f78113144e 0x196025880100ca))) (q (q (w 0x19b435b814900f1 0x11f448b83b70732 0x1eec3ef873103aa 0x200403286d70f8e) (w 0x65c2128c050096 0x175c2ca87fb033a 0xd400780e90506 0x400a805d0086)) (q (w 0x1f1c36b857a80cb 0x2072035c0010e96 0x1aa03cc7bf070a 0x1cc43ef81d504d6) (w 0x1eec349874b0e2a 0x1c8c1358a9880d7 0x1ee34287070e7a 0x19e204cc06b12f6))))) (q (q (q (q (w 0x6c17184170a22 0x1ae035809900f6 0x32c439e8a990e45 0x1eec0ea847c80f7) (w 0x16541cc826300f6 0x153c03584cd0f7e 0x3ac605406b91fe 0x1654285818d12a2)) (q (w 0x23fc14a84cd00f2 0x1f7c690878a80f7 0x1c5400d807b0133 0x26440e87be80f7) (w 0x75447f829500f6 0x5403287bb0d26 0x1ee007803500ba 0xf204cc8e50035))) (q (q (w 0x11e466689e50042 0x1a1c33886790d1a 0x6c47f854f0132 0x1efa010c00108a6) (w 0x19400d8021048a 0xd4021805d002a 0x86074807b001e 0x142c5cd80cb0095)) (q (w 0x1e42ca881d03d2 0xf63ad84cd0f7e 0x6d43fd86170b29 0xf6c02d40799736) (w 0x1e43d988c705d6 0xf43da88090096 0x1a14383873d04d6 0x194035807b0042)))) (q (q (q (w 0x5447f854f052a 0x3c01a804300ba 0xeb432f400f81d2 0x7940fe851b0a32) (w 0x20f43da80fd1996 0x1b2c3d787bb0e7a 0x4c44e940158002 0x11f422a85ea8043)) (q (w 0x25c395403588f2 0x1f7c3a2870f0fba 0x10e01a85de807b 0x1e9c00f86970f95) (w 0x90c439405b8f0a 0xc9c4a8405d846e 0x2544d3807c80cb 0x1ef436687cf0896))) (q (q (w 0x25ac19484010e16 0x27541ad846f16fe 0x41e38413082a 0x1c9c14682de80d7) (w 0x1f243e78567172e 0x6c00f829d0d12 0x274272892480f3 0x102405580ad092e)) (q (w 0x10542058079064e 0xf1c20684170826 0x1e600d801f00d6 0x1e441d80c50ce9) (w 0x1e600d84170816 0x56c00e8a3502dd 0x178c3158487094a 0xd6c19386050c46)))))) (q (w 0x127a00ec00106ae 0x27400e84930922 0xc9c20684130812 0x7603c801b039e) (w 0xe6403dc1ff0211 0x1f5c1ad896b0fe2 0x4ac01b064e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,100615851294873),(2,83567246057496),(5,1425561),(7,2039922),(10,41875712499088505151425602325020876896),(12,1523798),(13,1491030),(14,450663068604952738471449608271),(15,1892467),(16,292766415130435609),(17,4665206776114060220146751226658822),(18,436899197540229197),(19,1135012671697158205),(20,29319808829438574935531590),(22,76473708072050456437202969),(24,480375747861562140291232776306),(25,1135035756072149085),(26,1080917242788708381),(27,114912656564361),(28,1121499123901980838),(29,1117014213824241761),(30,623996742055949714333826416672),(32,139104059564093),(33,614090803520930393326896218144),(35,76171476765780980680736824),(36,409863304178384925),(37,1425454),(39,36574175444400187866800160),(40,463919145969901590),(41,138555109113945),(42,122407096840672632358789126),(43,1035933477881298977),(44,10414392391980036459482138625895732662767664283670),(45,1080927140004429911),(46,517963990765641781),(48,16175128729),(50,3800466176182080430105),(51,129205704024239),(52,16980123835),(53,4665404853774749429979491301253199),(56,17115838926879030924528188660329398278),(58,864776896872423488),(60,55012581670858715361386575),(61,16174940335),(62,117269494288334069109948482),(64,15503646873),(65,12214255649),(67,12282355865),(68,1035930730981941362),(69,136129065503741455166650342113630207877146),(70,16107307089),(71,105563586494497),(72,124257364795506),(73,127006479409216),(74,614088988361399110899363176527),(78,29319808833941624739938374),(80,486447589735653418),(82,7545363417960181921466131981754387),(87,9334759629665683824691),(89,2454456322104574240117851230142498),(90,132504104468633),(93,824242854582894678),(94,106664910053514),(95,105564793479192),(99,115456573587507),(100,1058472918575865970),(105,52894747652043394653626394),(107,8486020237347470893078),(109,10201276494),(110,7859263322892843270280),(111,136903693910040),(112,60755865068537200627622038),(114,16617195864489124568339110882378334214),(118,58639617658882097472020594),(121,124258908258418),(126,1135039063197065312),(127,9298275989429750079520),(128,842273197621600371),(131,9298023783449416671265),(136,15503728755),(145,105563585888289),(154,105563586428961),(157,76167934882819243250024472),(170,9298275989426595807264),(174,128648968003619),(177,1819509228529090594),(180,116004383023126),(184,1324114368627269638),(185,1099002566376079474),(189,704545),(191,544997684231815238),(192,1058472917770231922),(195,134155586650226),(207,1080947479962918993),(209,1116998270368808993),(212,134155586912370),(214,76469022639588679740751904),(215,481939041164943371),(216,163425616307353245215308726278),(221,106115422748829),(228,1581239),(232,4464575989931483717654),(234,1134990677303369817),(236,105563317084184),(243,76472675203001115532853273),(244,1085484072456175761),(245,864793393505976353),(249,9150404801458388541468),(252,129208120270962),(265,4464621029226963460152),(267,1035911484024758359),(275,102816619585650),(276,139100771664029),(277,102816350888050),(279,292766964819165209),(280,138550948626528),(286,58034195383254618657792033),(291,139104396075216),(299,6899906522572792053874),(301,134705409581170),(302,136901480038550),(308,102816619348082),(313,12953321625),(315,139104933027954),(317,105563317551137),(318,139100771729565),(319,134155586928754),(320,873784649708675210),(325,12281446447),(328,8892123343588780810296),(329,139104664330354),(334,15436898419),(339,131953609867318),(341,76171476738744539442241561),(347,9297861653862831292448),(349,1080947480969617497),(350,29319808833944370431606807),(351,1053968764360048690),(353,1053968764360220768),(356,128653061865561),(363,842273746773524594),(364,4243192539750297198647),(365,1058473471284658290),(369,837753100084912186),(375,4243215057748434214934),(391,14794739153262386675778),(406,837770698043023475),(407,15436677319),(408,16617195862012337906097615702759587863),(420,126456722677824),(422,1139547610090717298),(432,72539681625894416395173932),(435,131951596798041),(437,58830449418317),(438,51132592922694),(439,10537345171),(443,277330306792439746886575341625),(445,129758144512209),(447,129207784546474),(448,129207784546445),(449,1139543212648005808),(462,1139547609419432119),(467,508966136822898705),(471,15503581329),(475,2292159902540304564310505339240477),(476,2515318406800537372743199611224130),(487,9298276030114566692978),(488,16174735535),(489,107208558444576),(490,14228807826),(491,1135043460707270770),(494,85768349900827),(497,1010189298781438891347935494169),(502,124256760512626),(503,9335151500565276999836),(506,1058473471284674674),(508,1134992876326314011),(509,8486020236247892090902),(527,9150287675433960472608),(528,846779546565165170),(530,842274297670320242),(531,76171477274727327435513970),(533,1058448729051619442),(535,136351924822074),(540,138546787590233),(541,76469022621574281231269920),(546,136355548889177),(555,138555109695602),(560,139104396075234),(561,833253901725696136),(578,194621209362531),(579,194621209395299),(581,8375664079363223412871),(586,136347495669789),(587,942181),(589,76471716269595242729095282),(595,8338874179505261527154),(604,35737886318624),(606,2535548813854562320350264173240354),(609,105563317993505),(613,74960485203600910018412576),(615,74962256289195867029110840),(620,517973337956999210),(621,1117024657037000736),(627,1116998272918601785),(629,138544975421518),(634,8486020237897226706966),(635,436897547668365329),(636,846779546564911218),(637,1116998270905647194),(639,702640713217277984),(641,69519949927279535533473871),(643,1080969470195408960),(646,107214867447922),(647,1040432681274695833),(650,36574175444400737622622240),(655,4243233078744281899050),(656,117269494144201286700400674),(657,8633923006042635354226),(662,74961886827340454978658321),(663,842273747041992818),(664,12416573606),(672,846779546565034098),(673,72845455022299458979495961),(674,134155587002482),(675,63779392569394),(677,581890458266250536891381235826),(683,139101174235293),(687,17115838850115866865028371556230905866),(688,13724936101522781667380),(689,13724936103172250435636),(690,57181517643814),(691,15772016779),(693,12953444505),(695,136345482371159),(703,1080966171056357408),(708,98410049232934),(715,1121523865061097589),(723,1139543212648317132),(724,1116998272919207993),(725,1135035757280067610),(730,14351864145614343323654),(731,105562780581921),(736,1842027226665943074),(737,864770299802632225),(741,1053921484755968033),(745,1053947876122378273),(746,4464621008333423509521),(750,3187043),(751,74962256289176073404088348),(752,3186983),(757,131947905630289),(761,1085494517279613073),(762,702628066148712473),(763,3350845),(764,15705358563),(765,2028448957264014187361744988487686),(766,3948044634570407501871),(767,14647165200672710262850),(768,508963939007717424),(770,15052993570294320398402),(774,8855301932277457191000),(780,869297544165040273),(782,869283245278765084),(783,2515266406971510306941989988876316),(785,14942313105852063088706),(786,124804368777350),(787,80273610948643),(788,80273610948709),(797,1035908187906162790),(803,702641815480746012),(806,770174366729855055),(843,4243215057748501389391),(848,1053922586415644778),(867,4612231007314721300560),(885,436896998114123801),(909,544988887400505424),(943,122408203798455938494070850),(959,129205167079563),(991,136905372664016),(1015,508960089509019718),(1016,1117024657036886086),(1018,1117019159009239136),(1020,544999334170386520),(1023,12282380438),(1025,129205167055014),(1027,7084346957653296545808),(1029,1080949679992873053),(1030,12550791307),(1032,544988887064903712),(1037,562985691509096496),(1043,80273610948694),(1045,80273610948698),(1046,517963990765748250),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1050,819735405792378934),(1054,1116998272918749241),(1056,14315123807345938333762),(1059,544988887400439881),(1062,127558852821192),(1068,1044962120432017583),(1075,80273610948686),(1078,84122707042331),(1081,522480784801194034),(1083,1012659133566734209357168435218),(1084,16912711773),(1088,132502963200105),(1093,7674638256168789745799),(1096,544998782736703544),(1102,9150639005139001606187),(1103,102158438020457321854566470),(1115,139102986403957),(1119,9298023757610289201184),(1121,11745411217),(1127,76473450479729091858415686),(1144,16175169744),(1151,16712106200),(1154,684627416971264024),(1161,103908211359776),(1165,139101174431901),(1167,563016481593032760),(1168,563003285842837578),(1169,517964540790104090),(1170,2028466290842674116885172300431366),(1173,100063276326966),(1179,2028466291749516060052333485178886),(1182,481939042305957930),(1188,128108608635078),(1192,436896997308817433),(1194,84672664223889),(1202,436899197539844125),(1205,3948067152569081397327),(1208,463919145969926223),(1213,563003285842886688),(1219,544983387359035417),(1224,136904768684215),(1237,508960090381549647),(1238,4464621029227030569039),(1244,4169428084752130891850),(1246,8523220016997251612704),(1249,463924643528040486),(1251,436884901674221593),(1252,1085473625417687185),(1253,562985691509047338),(1258,481935743771099215),(1268,16617114724944771795730637837180223498),(1269,124806851911818),(1271,3837386685927263756335),(1286,544999332492271641),(1304,1085495067505336465),(1314,48384350740487),(1315,14351864145614947368966),(1317,106113610752145),(1318,401447),(1319,517963990832963606),(1321,517963990832963654),(1327,1085495067505197165),(1330,213862662848611),(1334,76472675203001665288863776),(1348,1121502421899804825),(1372,1116992773347090489),(1373,1058448728716075162),(1384,292766414929133593),(1385,122105197422654854925770786),(1386,3800470679781707800623),(1390,132502896590993),(1394,1053944579131490442),(1395,132502896558225),(1396,129207784259722),(1405,8523413684425008275478),(1415,8670987639222433071242),(1420,4280162589091381600311),(1433,1035927976296177703),(1436,84122774093914),(1437,100615380688935),(1447,891803995953234055),(1448,102815075868819),(1455,127008760971398),(1463,85221144526906),(1469,1139543212648366256),(1471,481935193277063238),(1478,2028466291749516073564784185065478),(1479,1139544862251368636),(1483,1058470169796796554),(1494,544997684567400496),(1501,481935743771074586),(1510,16644243545),(1517,1908911),(1530,563003285641371677),(1533,12953264273),(1534,129758144512204),(1535,517972787999858726),(1538,12282364079),(1541,1135033558256771143),(1564,544999334170386488),(1578,100617059246230),(1589,544988887400054809),(1591,702641815480746077),(1592,47153494062834282639663137),(1595,15772115119),(1607,87971266240647),(1611,544988886527975456),(1615,127008761045158),(1624,563003285842821152),(1641,132506722107537),(1643,136905372598417),(1646,648571678695759951),(1648,15571148995),(1650,436899196936232992),(1657,12282355862),(1680,508960090113040416),(1691,8121000024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8ec15880f10abd 0xa6414f825104aa 0x2ba421782110342 0x25e0008c7701e6) (w 0x1fbc67283770971 0x12940b6892500e2 0x159c04b847f093e 0x1d243e286d5012a)) (q (w 0xf241ff800f0e26 0x1054193801d077e 0x1e400d840d0826 0x5e45af401d8002) (w 0x16204ac1f90302 0x17742f0848502e2 0x27403e83290802 0xd6c3e2841313aa))) (q (q (w 0x16600084150fae 0x18ac56e84850c99 0xe6c1d286230cd6 0x1641fe8b7f0fe2) (w 0x1f1404a87d706b6 0x10540e787130f9e 0x1e400d840d0826 0x1e40078001003a)) (q (w 0x197c0fe81de80b3 0x112c436808c80f3 0x27c20083ff16fe 0x2f3464f816504a6) (w 0x153c0c3409786b6 0x12c412785810422 0x17cc573884d02ca 0x1b403782ea8133)))) (q (q (q (w 0x100457d406d96fe 0x26432f806d063e 0x1be3d987b9012e 0x21402282970361) (w 0x10041fe82510896 0x1e2022c0010652 0x6840e2804500da 0xd6c0e784d7127a)) (q (w 0x2eb422240458f66 0x1e60ef8add03ca 0xb92042c1a109aa 0x144c61c85c10486) (w 0x17fc30883b509de 0x21405083730c0a 0xc9c4b5806d0cbe 0x11423f806f0f62))) (q (q (w 0x10643d786cb0f66 0x11600087b9081e 0x2ff431583690ebd 0x4269847f090e) (w 0xe040fe807680df 0x2160a6837b17fa 0x5fc0b28ae70889 0x7e43d88327094a)) (q (w 0x6c3d7806f010a 0x1ec2037cbcd0f72 0x1ee40fc84df00f2 0x8b41f6407989d2) (w 0x2f3402486a906de 0x16241f64085885e 0x2ba40f1800d02ca 0x1e463b80850342))))) (q (q (q (q (w 0x6c383804500de 0x169c40d8438801b 0xdfc0ef844503ca 0x1ee404281a1074e) (w 0x31dc217800d0cbe 0x13a400d8707008a 0x138c0d0808480df 0x1c1c0228c7700de)) (q (w 0x7fc292406f8036 0x5fc24f84450962 0x1e63d883270f72 0x167c2d0836d0979) (w 0x216000849f0aee 0x140422281f71759 0x1e4274808500a6 0x11fc0fc87b1064e))) (q (q (w 0x114006865f00de 0x1ee441e8419081e 0x1ebc365873d001e 0x3600d80590e0e) (w 0x112c01f836d0bf5 0x106420789250886 0x186a022c001078e 0x2494216844b148e)) (q (w 0x17429040538002 0x200c17285b50e46 0x5941258a4d06ba 0x127c25183970586) (w 0x1ebc36583410676 0xc9c20480ad0156 0x17600083c70f62 0x1ecc1088abb0e45)))) (q (q (q (w 0x27544398b1901ce 0x14c1ef83e11246 0x2ac056804500ba 0x1ec419384090152) (w 0x1ebc00683c7003e 0x164383873d0d96 0x2ccc129400d8036 0x1a14054873d04d6)) (q (w 0x3a022c01b0e0e 0x2f340258045003e 0x1802022c00d0016 0x27bc10b405383de) (w 0x12c402982bb0982 0x6c20b8675179a 0x2b4c672862280a7 0x3c439821505d6))) (q (q (w 0x163c2ca854f04c6 0x19d4343867100a6 0x105c20680bf0cf2 0x2c5e680450826) (w 0x6c205800d0096 0x4045cb400d8002 0x120438e8783008b 0x1e042a385370436)) (q (w 0x1c041e3801f053a 0x3c3c440538036 0x1e2414680da80b3 0x17600d877d082a) (w 0x1742c9854f00a5 0x2c20a878900b2 0x102c00680db0efa 0x37c3d5400d8036)))))) (q (q (q (q (q (w 0x343cf8415082e 0x1b32006c40b0036 0x14e0ad81611386 0x1e4a02cc00f1799) (w 0x291c03e405d842e 0xf1c4ea87bd0d9a 0xc841ad8a45105a 0x1e4c3e487a314a6)) (q (w 0x100404e406f8002 0x20b41e3807f00de 0x1e8c3c987b106b6 0xc02e406f8f92) (w 0x1ab403783fb00d6 0x20b407387b108aa 0xd6c3c983c713aa 0xe3e487810f46))) (q (q (w 0xa0c4c881910071 0x1ab42b382808073 0x1a2407384550016 0xc375882d0886) (w 0x1e4c1e3870b0ec6 0x1034011406b8f46 0x100c05680ab0826 0x1c2c03583950812)) (q (w 0x8e3d18793078e 0x44f4406b8f62 0x1e5c1b3805a80df 0x1f6000861e80f3) (w 0x188a03fc001061d 0x442040858002 0x2660008604812f 0x21da04dc0010b69)))) (q (q (q (w 0x41dc40ab8002 0x1560008054815b 0xf8a058c001076d 0x3e429740018002) (w 0x160c0638250817f 0x24e0e480928183 0xb5a04dc09b012d 0x148a062c731031a)) (q (w 0x26f43a540c79226 0x1d2c06385f90392 0x1cc41e782630392 0x1dfc4f580c4818f) (w 0x1cc411383cf018e 0x10940be8088818b 0x31c14180c4818f 0x4fc3dd40c5851e))) (q (q (w 0x1d2c13480b90d26 0x1012062c0c50392 0x2a450682510a66 0x5043dd40c784de) (w 0x3361af81ae8197 0xab42d2819b14bd 0x192410682f705ea 0x1a3423b8399074a)) (q (w 0x114c0ec812d1356 0x702067c6930d06 0x252467040d1961e 0x35600986250606) (w 0x209c48284170d2d 0x219c005882b1062 0x241206cc0d50c76 0x2c413883100ca))))) (q (q (q (q (w 0xc140688257106a 0x18ec06c86250026 0x196009874f01aa 0x105464b801701c9) (w 0x1ddc1a6877303a2 0xa64417803f056a 0x143410881c9053e 0x209c1938ce501e6)) (q (w 0x18a431381a11066 0x18ec43383070c4a 0xfe009882b01aa 0x81457381910a55) (w 0xe641d2876b0cae 0x2844b589b909d2 0x19c350882706b6 0x18ec43381a1007e))) (q (q (w 0x194009882b01aa 0x29201fc0130eb6 0xe44492863f1962 0x104c206809d010a) (w 0x5c4188ce5082a 0xc9c34b83c705de 0x20cc3148627104e 0xfc28f8767036a)) (q (w 0x35431d88670342 0x5e00980651056 0x143400e86190cad 0x1c4177805100c6) (w 0x18a43138831104e 0x20ac06a863b10ce 0x7603280170026 0xfe14f821101e5)))) (q (q (q (w 0x11041cb84751061 0xf1c12b8833007e 0x209c19380510812 0xc1c31281a1003a) (w 0x20ac06a863b10ce 0x1d6a00ec0170026 0x1ca01fc013047a 0x19f402f8077006e)) (q (w 0x20c463881330402 0xc4c00e8647007e 0x19400b812d0026 0xa8c14f8832803b) (w 0xaf434b80f30422 0x4ac0738831104e 0x18940d0801d013e 0x35431d8867060e))) (q (q (w 0x5c09680131056 0x22441cd807c802f 0x31ac23e8c97123e 0x30c3d58bcd04ea) (w 0x90c173401d8f42 0xe7201bc56304e2 0x32c336403f8072 0x5043d8405f8e96)) (q (w 0x11da031c7410cc6 0x20340054065820e 0x19c5a886a080cf 0x1f22033c0f9191e) (w 0x2c0068051075e 0x1e0c4aa809f0172 0x3dc07a86a080e3 0x3741ea407180e2))))))) (q (q (q (q (q (q (w 0x17e43e48697094e 0x3457287a5030a 0xac3c1800b19e6 0x1c40038009016e) (w 0x172c09c86af00ce 0x5ec09687430ba6 0x1c0968a4a800f 0x1f4c01989aa8013)) (q (w 0x1e0c164891b1392 0x1f5a015c009000e 0x1f2408880c10512 0xac0e4870d04c6) (w 0x2a4164878300a2 0x1c340bd86eb077e 0x2434580070392 0xecc01984768013))) (q (q (w 0x1a2c48d80b50fa6 0x19940968007027a 0x165c2d1402b8012 0x2a2417982ad032e) (w 0x102c20a84710fae 0x4b448d87d90056 0x199409e868b02f6 0x1a2c14380070012)) (q (w 0x1c0048665027a 0x19945fd868a8013 0x2435781370266 0xa4423e4009800e) (w 0xce04281628057 0x19e3418b190d01 0x19c17180690019 0x2f3401f86750d0a)))) (q (q (q (w 0x2f342a782770816 0x2f3447f868503aa 0x1efc0cf403f8816 0x7240ec8cb10732) (w 0x1a0c3428bcd0816 0xcc41774067807e 0x1a1c00f867f00ba 0x1a14209840d0ce2)) (q (w 0x248403386750d02 0x1a041e3803f0d0a 0x6201fc0590d06 0x102c20b801b0072) (w 0x26a02cc03f179a 0x20b422180f106da 0xbbc05180a7124a 0x1df400f805d064e))) (q (q (w 0x104420d87af0d96 0x1e3c3cf83c7007e 0x7c02e406780b2 0x10243c7877d064e) (w 0x1c8c01c87070152 0xfc3cf8067078e 0x102c5e680590f1e 0x2ca01ccbcd001e)) (q (w 0x145417582e7038e 0xd243d887cf04ea 0xfe52986970642 0x1cec13a80210039) (w 0xfc3cf87ab0e42 0x7600c801f00a6 0x740e4892b0a05 0xe400f83fb0152))))) (q (q (q (q (w 0xb40aa401d8032 0x7243be87370043 0xb600e80190072 0xb43c480c70e01) (w 0x7600c8039003a 0xb63be86970f61 0x7c5298349027e 0x1eaa02cc03904f6)) (q (w 0x20c05480c7149e 0x6400e80590392 0x10ec3ce401d8072 0x1ce44bd847904ea) (w 0x1763cd878f0f1a 0xe4033ca4f01ad 0xfe029803e80e3 0xd2401f80210ef9))) (q (q (w 0x72402e801f14a6 0x79c3d640218072 0x1eac39d85510076 0x17401084fb0f3e) (w 0x1c2a010c0390392 0xee38087050d2e 0x7c01d80a900e1 0x8601c80210036)) (q (w 0x72403482ab0105 0x74010817b00b2 0xe642a1401d8072 0x13a444e80a08043) (w 0x91c4788c050fae 0x1f941cc866b0416 0x1e244bd847d09ee 0x1d1201fc7ab09b6)))) (q (q (q (w 0x1cdc0258d2107a2 0xfc0e482750516 0x13dc403802a80bb 0x1cdc02584cf1a42) (w 0x1740d6828b0126 0x17601c803f0392 0xf941cf802b06c1 0x7940e3824306e2)) (q (w 0x145423c847d0b06 0x55413a82eb05ce 0xe401f805d117e 0x27ac3ff402b8392) (w 0x259435a403f8efe 0x1eac4bd80c504fa 0x22202ec2270072 0x1c613182750126))) (q (q (w 0xfe0488227007d 0xfc2fc81ad0125 0x1ce02e80910072 0x1a9c07c89130a81) (w 0x22fc062897b17ea 0xac02e807100e6 0xae0e4801d0072 0xb9a010c0211021)) (q (w 0x9d423c85830b36 0x1ed40fc87f480bb 0x1eec5368b7b0a8a 0x12c42a781e5056a) (w 0x16142c182eb05ce 0xe401f87b90e46 0x1cf43dc8275003a 0x15201fc02b0392)))))) (q (q (q (q (q (w 0xf942028447014e 0x90c15a85610782 0x2dbc24581bc80ab 0x24427c85410842) (w 0x58c32080550e46 0x71c15682430b82 0x160c17582e703ca 0x7401c879f007e)) (q (w 0x9d43c787af0d96 0x724015873d0f72 0x14404f8cf28057 0x1d0439b817b0072) (w 0x724145804b0126 0xfd418c827e807f 0xe64669405583f2 0x1ed40538b8d072e))) (q (q (w 0xc9c02884b712e2 0x1ebc36587b10fea 0x17f2038c4b10f72 0x2164254804b08fe) (w 0x3341b5893680e7 0xefc19e81a908fe 0x1cc18f840316fe 0x1c402a87b3148a)) (q (w 0x16142c184b10a9e 0x1df43dc87af0d96 0x130c0bd80390e46 0x4fc3dc827504f6) (w 0x7401581c9007e 0x109c0cc846280ab 0x9a405e81b9009a 0x15411380bf04fa)))) (q (q (q (w 0x23c01f813f0eb6 0x724015812d0986 0x14543ef402b803a 0x8602e81ad0042) (w 0x125435a861d0aad 0x25ec23c847d0fca 0xfe01c87ab0e92 0x115438a891b0be9)) (q (w 0x9bc2d4870512f6 0x824294405584c6 0x8e44c386fb054e 0x3fc51885ea80bb) (w 0x15842cc897b117e 0xf94042863f00ba 0x16142c184b1067a 0xdc41cc8d3700aa))) (q (q (w 0x7401c847908fa 0xfe01f802b0036 0x254456883350065 0x1b54389872f089e) (w 0x840e387ab0f8a 0xdc455c82eb05ce 0xe423c847d007e 0x2dea019c02b0036)) (q (w 0xb1a02ac20317b6 0x71c11b84950bee 0x271c12884790002 0x1e244bd80a9045e) (w 0x843d587c50e26 0xcc147801b0072 0x601f802b1572 0x2a4010c1690181))))) (q (q (q (q (w 0x43dc870704de 0xac00d801d0072 0xce01c80208003 0xb6a010c26f0041) (w 0x7e418f84af0322 0x1e2402887cf12a2 0x20c054801d0072 0x84000802b0036)) (q (w 0x20c054801d0072 0xfe000802b0036 0x24dc04b8a650199 0x9452283210782) (w 0x1cbc02889510dd6 0x1ad43a481bb0f12 0xe43d587c50daa 0x20c054812d003a))) (q (q (w 0x4fc099802b0036 0x84000803f0012 0x20c054801d0072 0x26015801b0002) (w 0x6c054801d0065 0x20c00487b904de 0x1a22000c02b0002 0x1a0401c8697003e)) (q (w 0x233a004c6830cfe 0x1a24193847d0732 0x1a34230847f03f2 0x1a1434080391a42) (w 0x2433f8679000a 0x1a1401c813b0002 0x43418679000a 0x12c56a8688803b)))) (q (q (q (w 0x118402a847f03f2 0x348400480218d1a 0x72433a86810072 0x19fc0008685003a) (w 0x155c337402b8002 0x26ac010403388aa 0xe434180090066 0x740e486750d02)) (q (w 0xac09680010d0a 0x25ea00ec0010cfe 0xe43418685019e 0x19fc000801d0d26) (w 0x4004401d8002 0x2b42588cd28043 0xe941cf844f0c92 0x11e434683990736))) (q (q (w 0xe43418d2108fa 0x1a142cc80210d22 0x19fc0008679000a 0xe4c44f40058002) (w 0xe7c22d807f0c2a 0x25ec23e84790736 0x8434086870072 0x19fc00080050d26)) (q (w 0x76400086850002 0x187401940058002 0x11f423c869308aa 0xe4342868312f6) (w 0x392010c001000a 0xe7c0788a4500de 0xf041e4808b0736 0x1a44ea871b0cee)))))))) (q (q (q (q (q (q (w 0x19fc34180cf0066 0x19d4010812d0d0a 0x7434580050392 0x1a1c33886810d22) (w 0x1e2000c0390002 0x348432d839919ae 0x1de43c784f708fa 0x302a002c0010072)) (q (w 0x25ec1cc805b048e 0x1ec4001847d1a42 0x17aa00eca530d2e 0x11f432e839919ae) (w 0xe400e879f09ee 0xea00ec0050002 0x21cc10886eb04ba 0x1144042863f006e))) (q (q (w 0x25ec04f8325089e 0xf1c5278a5308f2 0x1cdc3bd877d0f02 0xe424b8005003a) (w 0x1600f80010aea 0x1400ec00f0001 0x1402c817a800b 0x19a000c001001e)) (q (w 0xe400f803b0152 0x7400081c90036 0x3152000c01d0012 0x1600d80010176) (w 0x1c84217897b0e61 0x4043800a8013 0x272c34b87ac803b 0x11a010c8bf00d6)))) (q (q (q (w 0x86c010878909ce 0x3401d84610012 0x159c57481a10032 0xa7400e80010016) (w 0xb43cf4009803e 0x7c00680090057 0xcb2004c01d0032 0xb6000800b050a)) (q (w 0x1a5c390821b0041 0x11e2010c01900d6 0xa74230802109d6 0x68401580190076) (w 0xb4006856715d2 0x4005801f053a 0x112004c0090032 0x86000800b010e))) (q (q (w 0x2600f829d0012 0x151c22688b709d5 0xab40158d2108f2 0x2ba410d81a10532) (w 0x159c2bf803b00b6 0x4005801d001a 0x6400f8009053a 0x2600f829d0042)) (q (w 0x13aa010c69719b9 0x84015c2bf015e 0x8623e847909fe 0x81403b804d037d) (w 0xe64010814d15ba 0xc006803b08fa 0x2400f80010016 0x1e7a016c01d0036))))) (q (q (q (q (w 0x1c8c38382c305b2 0x6c004801f005a 0x2d4400b402d803a 0x53456e82051116) (w 0xec23e80210732 0x2400681010006 0x74000800b0036 0x1e7a010c01f005a)) (q (w 0x1df4016c00d0d2e 0xce3d8801d0036 0x1a8a010c01f0042 0xd423c8d210056) (w 0x84006803b00b6 0x7400d8009003e 0x1ec4016801a8013 0x1df400e8009003e))) (q (q (w 0x1a5c2e140098012 0x8c3c0401b8b6e 0x8e43680d28043 0x13d439b871d013e) (w 0x24041817b0d2e 0x2c00e800d003e 0x8c390402b8002 0x6c015873b1672)) (q (w 0x342b380450042 0x7c14e80010016 0x2400e808302f6 0x13644408bfe8043) (w 0x81457381a102ca 0x12d404c402395ba 0xf2c1e183590156 0xfec4dc83a3093e)))) (q (q (q (w 0x1204029832712e2 0x3e404f8954805b 0x48c3bd802b149e 0x6c011805b005a) (w 0x2c0068003092e 0x740bd801f0002 0xcc0048021000e 0x53c1394003803e)) (q (w 0xe00180010013 0xe9449b80f10ca1 0x1b1c69b8847148a 0x5744ea8bbb004a) (w 0x170c02f81a3020e 0x200dc0070b6e 0x13c358401f80c2 0xa9c01a84db0d3a))) (q (q (w 0x136c027803c8043 0x6c011c2a7117e 0x60c298850e8037 0xc04a402b8002) (w 0x141c13681ac805b 0xa9c26d847d0046 0x7c015800d0032 0x2a011c0010016)) (q (w 0x12b2019c001075e 0x113c05684b102f2 0x1664012831f0642 0x16dc0d18b7f08ee) (w 0x8c003801b0b86 0xcc0468019001a 0x4005802b005a 0xb92003c01f0006)))))) (q (q (q (q (q (w 0x160c27480fd0082 0x1ee43da83a703ee 0x197c39e883d0efa 0x340168033000e) (w 0x4005801f0056 0xc409a82b6800f 0x143400685670706 0xc16983d103fe)) (q (w 0x107a00dc0010016 0x1ec1cc81e9026a 0x5cc28680190526 0x17e4000800b07a2) (w 0x8e00180070036 0x168c0f583f90b55 0x8c43c802708f2 0xf4400681730a9e))) (q (q (w 0x2c001801b0bf2 0x132a00dc0070002 0x68456e813507a2 0x1e7c39186a90092) (w 0x4005801b0e7a 0x7fc28680ec8037 0x4005800307a2 0x84c35a401b8036)) (q (w 0x202c02b813903e6 0x86306802100ea 0x1ec43dc89ad0f69 0x1ad2010c0210efa) (w 0x1d243e286d50162 0x10bc2b78415088a 0x4e402140238032 0x1d41f7854f0bbe)))) (q (q (q (w 0x6c011860d089a 0x2cec2b24025800e 0xf7425982b30536 0x1c8c3dc87b50d52) (w 0x2e4012873d0f62 0x9e003801b0002 0x1ed2015c1fd0061 0x943d887b90ff2)) (q (w 0x8423f81730a9e 0x640018027001a 0x1832010c01b000e 0x8443c82310046) (w 0xc9c01440218036 0xac000402392e2 0x8c2e140258006 0x23423e80630b6e))) (q (q (w 0x8c0fe80ec8047 0xc00e850d001a 0x6c00380190016 0x197a00cc0010042) (w 0x15940b2852d1186 0x1ec43dc87b50966 0x6c00c873d0efa 0x24000800b000e)) (q (w 0x1e001800f0002 0x2004c003001d 0x23420f40198102 0x20341d78005026a) (w 0x1c000800b003e 0xb3c12d8b8e800b 0x11f200dc00304fa 0x34064801b00ca))))) (q (q (q (q (w 0x5e400c808d193e 0xc002801f075e 0x2400380010016 0x24421585f8800b) (w 0x31dc2fc40098006 0x8f463783d28037 0x24006880d0026 0x40058007000a)) (q (w 0x9409a84fe803b 0x2034004800d0022 0x40058007000a 0x2d3c070832e801b) (w 0x2dc0bb802f0a62 0x6c00683ed003a 0x1c000800b0006 0x126c1eb400d800a))) (q (q (w 0x2008c0110456 0x8a422b401d991e 0x440018013002e 0x2034007801b003a) (w 0x14006814701f2 0x1c000800b0006 0x1c1c2ea87b4800b 0x7c3dc81350cbe)) (q (w 0xc00783af0032 0x1439e80010016 0x1ee400f8014801b 0x126c2a5800f0032) (w 0x51c07c801d101a 0x40058003001a 0x36002875b000e 0x197c63b806d0f65)))) (q (q (w 0x3c0048025107a 0x1e7c3ad873d0006 0x1df43c787b1064e 0x1c006880d000a) (w 0x2c2b580010016 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h64 h79 h84 h86 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1216,Z2179,Z3637⟩,⟨(R u1 Z420 1),(R u84 Z1428 84),Z2499,(R Z3929 u107 107)⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),Z2781,(R Z4038 u103 103)⟩,⟨Z960,(R u98 Z1938 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),Z1259,Z2236,Z3747⟩,⟨Z515,Z1478,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3948⟩,⟨Z722,Z1751,Z2901,(R Z4055 u109 109)⟩,⟨Z1023,Z2017,(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z4125 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1305 18),Z2294,Z3849⟩,⟨(R Z562 u107 107),Z1513,Z2678,Z3989⟩,⟨Z797,(R u34 Z1813 34),Z2947,Z4073⟩,⟨(R Z1075 u81 81),Z2065,Z3328,Z4145⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1393 u95 95) u123 123),Z2344,Z3910⟩,⟨Z615,Z1620,(R (R Z2747 u119 119) u125 125),Z4021⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2990,Z4091⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2131 34),Z3498,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1226 84),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3644⟩,⟨(R u65 Z437 65),(R u84 Z1438 84),Z2525,Z3934⟩,⟨Z675,(R u98 (R u65 Z1695 65) 98),(R (R Z2802 u86 86) u114 114),Z4042⟩,⟨(R Z969 u81 81),(R u98 Z1948 98),Z3112,(R Z4112 u103 103)⟩⟩,⟨⟨(R Z139 u71 71),Z1277,Z2243,Z3771⟩,⟨Z522,(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨(R u111 (R u79 Z763 79) 111),Z1764,(R (R Z2910 u119 119) u128 128),Z4060⟩,⟨Z1037,Z2025,Z3221,(R Z4130 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1344,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3895⟩,⟨Z575,Z1526,(R u84 Z2682 84),(R Z3997 u109 109)⟩,⟨(R u79 Z805 79),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z4077⟩,⟨(R u18 Z1088 18),Z2077,Z3427,Z4153⟩⟩,⟨⟨(R u7 Z319 7),Z1398,Z2375,Z3915⟩,⟨Z624,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2753,(R Z4025 u112 112)⟩,⟨Z935,Z1905,Z2997,Z4095⟩,⟨Z1185,(R u98 Z2145 98),Z3547,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,Z2227,Z3691⟩,⟨(R u65 Z447 65),Z1452,(R u34 (R u18 Z2551 18) 34),Z3938⟩,⟨Z704,(R u98 Z1730 98),Z2872,Z4047⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u7 Z1962 7),(R (R Z3119 u123 123) u128 128),(R Z4116 u107 107)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1285 u81 81) u90 90),Z2269,Z3799⟩,⟨(R Z534 u15 15),Z1502,Z2647,Z3957⟩,⟨Z789,(R (R Z1794 u103 103) u107 107),Z2921,Z4064⟩,⟨Z1044,Z2029,(R (R Z3226 u125 125) u128 128),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2331,Z3902⟩,⟨Z593,Z1542,(R u84 Z2693 84),Z4009⟩,⟨(R u79 Z811 79),(R u98 Z1840 98),Z2966,(R Z4081 u107 107)⟩,⟨Z1130,Z2088,Z3473,Z4157⟩⟩,⟨⟨Z398,Z1406,Z2448,Z3920⟩,⟨Z638,(R (R Z1654 u95 95) u128 128),Z2761,Z4030⟩,⟨(R Z940 u20 20),(R u34 Z1916 34),(R (R Z3016 u90 90) u114 114),Z4099⟩,⟨Z1192,(R u98 Z2154 98),Z3585,Z1192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1247,Z2231,Z3706⟩,⟨Z498,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2594,Z3944⟩,⟨Z718,(R u98 Z1736 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4051⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2011,Z3177,(R Z4121 u107 107)⟩⟩,⟨⟨(R Z189 u66 66),(R u18 Z1297 18),(R (R Z2274 u107 107) u112 112),Z3817⟩,⟨(R u79 Z544 79),Z1508,Z2664,Z3981⟩,⟨Z793,(R u34 Z1802 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4068 u107 107)⟩,⟨Z1069,Z2056,Z3319,(R Z4139 u112 112)⟩⟩,⟨⟨Z277,Z1381,Z2339,(R Z3906 u103 103)⟩,⟨Z606,(R (R Z1552 u86 86) u90 90),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4017⟩,⟨Z820,Z1855,Z2972,(R Z4085 u112 112)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2119 34),Z3491,Z4161⟩⟩,⟨⟨(R Z404 u71 71),(R Z1420 u20 20),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3925⟩,⟨(R u79 Z647 79),(R Z1658 u128 128),Z2775,Z4034⟩,⟨(R u84 Z950 84),(R Z1929 u166 166),Z3086,(R (R Z4103 u103 103) u107 107)⟩,⟨(R Z1208 u20 20),(R u98 Z2161 98),Z3613,(R Z1208 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1217,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3639⟩,⟨(R u1 Z421 1),(R u84 Z1429 84),Z2511,(R Z3930 u109 109)⟩,⟨(R Z669 u109 109),(R u98 (R u65 Z1689 65) 98),Z2782,(R Z4039 u107 107)⟩,⟨Z961,(R u98 Z1942 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z1260,Z2240,Z3756⟩,⟨Z516,Z1490,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3949 u103 103)⟩,⟨Z723,Z1752,(R (R Z2906 u119 119) u128 128),(R Z4056 u112 112)⟩,⟨Z1025,Z2019,(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z4127 u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1306 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3854⟩,⟨Z565,Z1515,Z2679,Z3990⟩,⟨(R Z798 u15 15),(R u98 Z1826 98),Z2948,Z4074⟩,⟨(R u18 Z1081 18),Z2067,Z3375,Z4147⟩⟩,⟨⟨(R u7 Z307 7),Z1394,Z2345,Z3912⟩,⟨Z616,Z1623,(R (R Z2748 u119 119) u125 125),(R Z4022 u103 103)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z1877,Z2991,Z4092⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2132 34),Z3506,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u84 Z1227 84),Z2223,Z3651⟩,⟨(R u65 Z440 65),Z1439,(R (R Z2537 u81 81) u114 114),Z3935⟩,⟨(R Z694 u142 142),(R u34 Z1714 34),(R (R Z2804 u86 86) u114 114),Z4044⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z1949 98),Z3113,(R Z4113 u103 103)⟩⟩,⟨⟨Z172,Z1280,Z2247,Z3773⟩,⟨Z528,(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3953⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1769,(R Z2911 u128 128),Z4061⟩,⟨Z1038,Z2026,Z3223,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),Z1349,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3896⟩,⟨Z584,Z1529,Z2690,(R Z3999 u112 112)⟩,⟨(R u79 Z806 79),(R u98 Z1836 98),(R Z2963 u125 125),Z4078⟩,⟨(R u18 Z1089 18),Z2080,Z3428,Z4154⟩⟩,⟨⟨Z353,Z1400,(R (R Z2376 u109 109) u112 112),Z3916⟩,⟨Z626,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2755,Z4026⟩,⟨Z936,(R u34 Z1906 34),Z3003,Z4096⟩,⟨Z1186,(R u98 Z2148 98),Z3551,Z1186⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1236,Z2228,Z3697⟩,⟨(R u65 Z449 65),Z1453,(R u34 (R u18 Z2557 18) 34),Z3939⟩,⟨Z706,(R u98 Z1731 98),Z2875,Z4048⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u7 Z1965 7),(R (R Z3120 u123 123) u128 128),(R Z4118 u107 107)⟩⟩,⟨⟨Z185,(R (R Z1286 u81 81) u90 90),(R (R Z2270 u107 107) u112 112),Z3800⟩,⟨(R u79 Z539 79),Z1503,Z2652,Z3958⟩,⟨Z790,Z1799,Z2922,Z4065⟩,⟨Z1063,Z2031,(R (R Z3227 u125 125) u128 128),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2332,Z3903⟩,⟨Z595,(R (R Z1547 u86 86) u90 90),Z2700,Z4011⟩,⟨Z814,Z1850,Z2968,(R Z4082 u107 107)⟩,⟨(R u7 Z1132 7),Z2089,Z3475,Z4158⟩⟩,⟨⟨(R Z400 u71 71),Z1407,Z2450,Z3922⟩,⟨(R Z639 u15 15),(R (R Z1655 u95 95) u128 128),Z2762,Z4031⟩,⟨(R Z941 u20 20),(R u34 Z1917 34),(R (R Z3017 u90 90) u114 114),Z4100⟩,⟨Z1196,(R u98 Z2157 98),Z3586,Z1196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1248,Z2232,Z3725⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2597,Z3945⟩,⟨Z719,(R u98 Z1739 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4052⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2013,Z3196,(R Z4122 u107 107)⟩⟩,⟨⟨Z194,(R u18 Z1299 18),Z2281,Z3823⟩,⟨Z546,Z1509,(R Z2670 u20 20),Z3983⟩,⟨Z794,(R u34 Z1810 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4069 u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2058 u103 103) u112 112),Z3321,(R Z4140 u112 112)⟩⟩,⟨⟨Z288,(R (R Z1389 u95 95) u123 123),Z2341,(R Z3907 u107 107)⟩,⟨Z612,Z1606,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4018⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2977,(R Z4086 u112 112)⟩,⟨Z1156,(R u34 Z2122 34),Z3493,Z4162⟩⟩,⟨⟨Z405,(R u84 Z1425 84),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3926⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),Z2776,Z4035⟩,⟨(R u84 Z951 84),(R u98 Z1932 98),Z3087,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u84 Z1213 84),(R u98 Z2163 98),Z3632,(R u84 Z1213 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1218,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3641⟩,⟨(R u1 Z423 1),Z1430,Z2512,(R Z3931 u112 112)⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),Z2787,(R Z4040 u109 109)⟩,⟨Z962,(R u98 Z1943 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,Z2241,Z3765⟩,⟨Z520,(R (R Z1495 u95 95) u125 125),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3950 u107 107)⟩,⟨(R u111 (R u79 Z754 79) 111),Z1754,(R (R Z2907 u119 119) u128 128),Z4057⟩,⟨Z1027,Z2020,(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z4128 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,(R (R Z2298 u47 47) u173 173),Z3866⟩,⟨Z571,Z1516,(R u84 Z2680 84),(R Z3993 u103 103)⟩,⟨(R Z799 u15 15),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4075⟩,⟨(R u18 Z1083 18),Z2070,Z3422,Z4149⟩⟩,⟨⟨(R u7 Z310 7),Z1395,Z2354,Z3913⟩,⟨Z617,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2750 u119 119) u125 125),(R Z4023 u107 107)⟩,⟨Z917,Z1888,Z2992,Z4093⟩,⟨Z1182,(R u34 Z2134 34),Z3517,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1228,Z2224,Z3661⟩,⟨(R u65 Z443 65),(R u84 Z1440 84),(R (R Z2538 u81 81) u114 114),Z3936⟩,⟨(R Z695 u142 142),(R u34 Z1715 34),(R (R Z2805 u86 86) u114 114),Z4045⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z1950 98),Z3117,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1282 u81 81) u90 90),Z2249,Z3774⟩,⟨Z532,Z1500,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨Z777,Z1770,Z2912,Z4062⟩,⟨Z1039,Z2027,(R (R Z3224 u125 125) u128 128),(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),Z1355,Z2329,Z3900⟩,⟨(R Z588 u140 140),Z1530,(R u84 Z2691 84),Z4005⟩,⟨(R u79 Z808 79),(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),(R Z4079 u103 103)⟩,⟨(R u18 Z1094 18),Z2083,Z3445,Z4155⟩⟩,⟨⟨(R u7 Z362 7),Z1401,(R (R Z2377 u109 109) u112 112),Z3917⟩,⟨Z628,Z1643,Z2756,Z4028⟩,⟨Z937,(R u34 Z1910 34),(R (R Z3013 u90 90) u114 114),Z4097⟩,⟨Z1190,(R u98 Z2151 98),Z3553,Z1190⟩⟩⟩,⟨⟨⟨Z88,Z1239,Z2229,Z3703⟩,⟨(R u65 Z452 65),Z1455,(R u34 (R u18 Z2560 18) 34),Z3941⟩,⟨Z713,(R u98 Z1732 98),Z2878,Z4049⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u7 Z1971 7),(R (R Z3122 u123 123) u128 128),(R Z4119 u107 107)⟩⟩,⟨⟨(R u84 Z186 84),(R u18 Z1290 18),(R (R Z2271 u107 107) u112 112),Z3813⟩,⟨Z541,Z1504,Z2653,Z3959⟩,⟨Z791,(R u34 Z1800 34),Z2932,Z4066⟩,⟨Z1064,Z2037,Z3317,(R Z4137 u112 112)⟩⟩,⟨⟨(R Z268 u2 2),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2333,Z3904⟩,⟨Z598,(R (R Z1548 u86 86) u90 90),Z2707,Z4013⟩,⟨Z815,Z1852,Z2969,(R Z4083 u109 109)⟩,⟨(R u7 Z1135 7),(R (R Z2112 u107 107) u109 109),Z3488,Z4159⟩⟩,⟨⟨(R Z401 u71 71),Z1413,Z2453,Z3923⟩,⟨(R u79 Z645 79),(R (R Z1656 u95 95) u128 128),Z2767,Z4032⟩,⟨(R u84 Z948 84),(R u34 Z1918 34),Z3071,Z4101⟩,⟨Z1197,(R u98 Z2158 98),Z3602,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1251,Z2233,Z3726⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2598,Z3946⟩,⟨Z720,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4053 u103 103)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2014,Z3197,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1302 18),Z2283,Z3847⟩,⟨(R u79 Z550 79),Z1510,(R Z2671 u20 20),Z3985⟩,⟨Z795,(R u34 Z1811 34),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4070 u112 112)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2059 u103 103) u112 112),Z3325,Z4141⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1390 u95 95) u123 123),Z2342,(R Z3908 u109 109)⟩,⟨Z613,Z1617,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4019⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2978,Z4087⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3495,Z4163⟩⟩,⟨⟨Z406,Z1426,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3927⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2778,Z4036⟩,⟨(R u84 Z952 84),(R u98 Z1936 98),Z3091,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u84 Z1214 84),Z2172,Z3633,(R u84 Z1214 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1225 84),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3642⟩,⟨(R u1 Z424 1),(R u84 Z1437 84),Z2513,Z3932⟩,⟨Z674,(R u98 (R u65 Z1694 65) 98),Z2793,(R Z4041 u112 112)⟩,⟨Z963,(R u98 Z1944 98),Z3111,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),Z1274,Z2242,Z3769⟩,⟨Z521,(R (R Z1496 u95 95) u125 125),Z2624,(R Z3951 u109 109)⟩,⟨(R u111 (R u79 Z757 79) 111),Z1763,(R (R Z2909 u119 119) u128 128),Z4059⟩,⟨Z1032,Z2021,Z3220,(R Z4129 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1343,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3868⟩,⟨Z572,Z1525,Z2681,(R Z3995 u107 107)⟩,⟨(R u79 Z804 79),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4076⟩,⟨(R u18 Z1087 18),Z2076,Z3424,Z4151⟩⟩,⟨⟨(R u7 Z316 7),Z1397,Z2374,Z3914⟩,⟨Z618,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2752 u119 119) u125 125),(R Z4024 u109 109)⟩,⟨Z934,(R (R Z1900 u103 103) u109 109),Z2994,Z4094⟩,⟨Z1184,(R u34 Z2137 34),Z3524,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1232 u86 86),Z2226,Z3670⟩,⟨(R u65 Z446 65),Z1447,(R (R Z2539 u81 81) u114 114),Z3937⟩,⟨Z703,(R u34 (R Z1729 u2 2) 34),Z2859,Z4046⟩,⟨(R u84 (R u82 Z999 82) 84),Z1959,(R (R Z3118 u123 123) u128 128),(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1283 u81 81) u90 90),Z2265,Z3794⟩,⟨(R Z533 u15 15),Z1501,(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨Z788,(R (R Z1793 u103 103) u107 107),Z2920,Z4063⟩,⟨Z1043,Z2028,(R (R Z3225 u125 125) u128 128),(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2330,Z3901⟩,⟨(R Z590 u140 140),Z1536,(R u84 Z2692 84),Z4007⟩,⟨(R u79 Z809 79),(R u98 Z1839 98),Z2965,(R Z4080 u103 103)⟩,⟨Z1129,Z2086,Z3449,Z4156⟩⟩,⟨⟨(R u7 Z363 7),Z1404,Z2446,Z3918⟩,⟨Z637,Z1644,Z2757,Z4029⟩,⟨(R Z938 u20 20),(R u34 Z1911 34),(R (R Z3015 u90 90) u114 114),Z4098⟩,⟨Z1191,(R u98 Z2152 98),Z3560,Z1191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1242,Z2230,Z3704⟩,⟨Z486,Z1464,(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨Z717,(R u98 Z1735 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4050⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3123 u128 128),(R Z4120 u107 107)⟩⟩,⟨⟨(R u84 Z187 84),(R u18 Z1293 18),(R (R Z2272 u107 107) u112 112),Z3816⟩,⟨(R u79 Z543 79),Z1507,Z2655,Z3960⟩,⟨Z792,(R u34 Z1801 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4067 u103 103)⟩,⟨Z1065,Z2053,Z3318,(R Z4138 u112 112)⟩⟩,⟨⟨Z275,Z1370,Z2337,Z3905⟩,⟨Z600,(R (R Z1551 u86 86) u90 90),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4015⟩,⟨Z817,Z1854,Z2971,(R Z4084 u109 109)⟩,⟨(R u7 Z1141 7),Z2117,Z3489,Z4160⟩⟩,⟨⟨(R Z403 u71 71),(R Z1418 u20 20),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3924⟩,⟨(R u79 Z646 79),(R (R Z1657 u95 95) u128 128),Z2768,Z4033⟩,⟨(R u84 Z949 84),(R u34 Z1922 34),Z3085,Z4102⟩,⟨Z1202,(R u98 Z2160 98),Z3604,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1254,Z2235,Z3745⟩,⟨Z512,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3947⟩,⟨Z721,Z1746,Z2897,(R Z4054 u107 107)⟩,⟨(R u84 Z1021 84),Z2016,(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1303 18),Z2285,Z3848⟩,⟨(R u79 Z555 79),Z1512,(R Z2673 u20 20),Z3987⟩,⟨Z796,(R u34 Z1812 34),Z2946,Z4071⟩,⟨(R (R Z1074 u81 81) u86 86),Z2064,Z3327,Z4143⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1392 u95 95) u123 123),Z2343,(R Z3909 u112 112)⟩,⟨Z614,Z1618,Z2733,Z4020⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2989,Z4089⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2128 34),Z3496,Z4164⟩⟩,⟨⟨(R u1 Z417 1),Z1427,Z2488,(R Z3928 u103 103)⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1668 1) 34),Z2779,Z4037⟩,⟨(R u84 Z953 84),(R u98 Z1937 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4106 u103 103)⟩,⟨(R u84 Z1215 84),Z2174,Z3635,(R u84 Z1215 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
