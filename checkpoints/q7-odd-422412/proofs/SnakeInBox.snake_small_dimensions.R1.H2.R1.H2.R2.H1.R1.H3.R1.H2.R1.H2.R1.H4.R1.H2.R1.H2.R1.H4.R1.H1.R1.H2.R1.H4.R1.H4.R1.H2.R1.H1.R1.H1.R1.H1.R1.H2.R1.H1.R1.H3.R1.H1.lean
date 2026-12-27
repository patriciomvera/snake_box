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
private def s2564974 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1558297154291458130) (lf 1490998) (lf 141838208024582)) (node (lf 12684992683) (lf 59930565173291) (lf 12684992683) (lf 12684992683)) (node (lf 4228341815) (lf 13872528070710125199416) (lf 4228341815) (lf 4228341815)) (node (lf 132506252353741) (lf 3391835) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 5301985291) (lf 14832853197) (lf 1917034) (lf 5301985291)) (node (lf 63225878470707) (lf 132507057627309) (lf 63225878470707) (lf 63225878470707)) (node (lf 1035941177416278150) (lf 15839494332) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 133605361361107) (lf 3342697) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 1794205) (lf 1843297) (lf 128657893703776) (lf 1794205)) (node (lf 11437260579666835947558) (lf 13577380161132188991568) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 120410416455883) (lf 3383707) (lf 120410416455883) (lf 120410416455883)) (node (lf 1540282755513507910) (lf 3277173) (lf 1540282755513507910) (lf 1540282755513507910))) (node (node (lf 56628003266567) (lf 1612345848116068390) (lf 56628003266567) (lf 56628003266567)) (node (lf 833265998702641304) (lf 134156727894194) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1695823) (lf 3547567) (lf 1695823) (lf 1695823)) (node (lf 123709622509781) (lf 3539327) (lf 123709622509781) (lf 123709622509781)))) (node (node (node (lf 1630343) (lf 14832853203) (lf 126456051843126) (lf 1630343)) (node (lf 15906349229) (lf 1630361895557480490) (lf 15906349229) (lf 15906349229)) (node (lf 1679561) (lf 136905641107641) (lf 1679561) (lf 1679561)) (node (lf 123709085524113) (lf 3539291) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 114361021636748) (lf 15101305037) (lf 119860592590926) (lf 114361021636748)) (node (lf 102266796671155) (lf 1974479) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399367) (lf 778303) (lf 14027399367) (lf 14027399367)) (node (lf 133055538430163) (lf 3506539) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 14698373259) (lf 106390194929471084095471648) (lf 136355146301546) (lf 14698373259)) (node (lf 12416639155) (lf 16175177937) (lf 12416639155) (lf 12416639155)) (node (lf 1053955576194228362) (lf 3457327) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 14430134471) (lf 3375481) (lf 14430134471) (lf 14430134471))) (node (node (lf 7046832169) (lf 66527500754985) (lf 7046832169) (lf 7046832169)) (node (lf 1414164371881812010) (lf 2007157) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14027448519) (lf 3260741) (lf 14027448519) (lf 14027448519)) (node (lf 123709622509721) (lf 100065759117336) (lf 123709622509721) (lf 123709622509721)))) (node (node (node (lf 1138699) (lf 1810525) (lf 117660227125306) (lf 1138699)) (node (lf 96768768688294) (lf 62129722712141) (lf 96768768688294) (lf 96768768688294)) (node (lf 1630279) (lf 136904768684216) (lf 1630279) (lf 1630279)) (node (lf 1728595) (lf 3514795) (lf 1728595) (lf 1728595))) (node (node (lf 1761433) (lf 14832738461) (lf 123159664394326) (lf 1761433)) (node (lf 12416622771) (lf 1925295) (lf 12416622771) (lf 12416622771)) (node (lf 15638077641) (lf 8657969249) (lf 15638077641) (lf 15638077641)) (node (lf 14564368595) (lf 3375473) (lf 14564368595) (lf 14564368595))) (node (node (lf 434217) (lf 15101296856) (lf 434217) (lf 434217)) (node (lf 66524279136309) (lf 1085497268139327664) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241787981) (lf 3424567) (lf 6241787981) (lf 6241787981)) (node (lf 66526963769431) (lf 3219847) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 11879653513) (lf 136904835915977) (lf 11879653513) (lf 11879653513)) (node (lf 103366643826858) (lf 136905641320661) (lf 103366643826858) (lf 103366643826858)) (node (lf 62128917192783) (lf 3457359) (lf 62128917192783) (lf 62128917192783)) (node (lf 136904298930377) (lf 119856968712216) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 95117487743115) (lf 123709890978005) (lf 1753174) (lf 95117487743115)) (node (lf 97318524526737) (lf 15906726093) (lf 97318524526737) (lf 97318524526737)) (node (lf 56630687883271) (lf 15906611389) (lf 56630687883271) (lf 56630687883271)) (node (lf 63228026216531) (lf 3457383) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 1761463) (lf 6510338127) (lf 128657491050586) (lf 1761463)) (node (lf 16443187381) (lf 1080992568866095278) (lf 16443187381) (lf 16443187381)) (node (lf 50033081294923) (lf 3449251) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443449557) (lf 3424627) (lf 16443449557) (lf 16443449557))) (node (node (lf 1482925) (lf 63229100089443) (lf 1482925) (lf 1482925)) (node (lf 66524279021593) (lf 1666395641519816786) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906480331) (lf 3473723) (lf 15906480331) (lf 15906480331)) (node (lf 66526426865689) (lf 3408255) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 58827026554891) (lf 1080992019110232232) (lf 58827026554891) (lf 58827026554891)) (node (lf 12685107373) (lf 16712114357) (lf 12685107373) (lf 12685107373)) (node (lf 123709085573325) (lf 3473751) (lf 123709085573325) (lf 123709085573325)) (node (lf 9150562459341049888920) (lf 1277980) (lf 9150562459341049888920) (lf 9150562459341049888920))))) (node (node (node (node (lf 1138823) (lf 1558297154291458122) (lf 117659958689846) (lf 1138823)) (node (lf 15906218155) (lf 1630362445917470794) (lf 15906218155) (lf 15906218155)) (node (lf 4228341807) (lf 13872528070710125068344) (lf 4228341807) (lf 4228341807)) (node (lf 123709085556881) (lf 3440987) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 5301985287) (lf 14832853149) (lf 1966192) (lf 5301985287)) (node (lf 63225610002451) (lf 1080994218401956012) (lf 63225610002451) (lf 63225610002451)) (node (lf 1035945575462789254) (lf 134156258083004) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 133605361377491) (lf 3391851) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 1532043) (lf 53332287299617) (lf 136354475212896) (lf 1532043)) (node (lf 1396149973103861810) (lf 13577380161132188991536) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 113813212455051) (lf 3309861) (lf 113813212455051) (lf 113813212455051)) (node (lf 1540282755446358086) (lf 3309941) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 100617059377319) (lf 1612345298024710182) (lf 100617059377319) (lf 100617059377319)) (node (lf 1531963) (lf 134156727763122) (lf 1531963) (lf 1531963)) (node (lf 5302214727) (lf 3178821) (lf 5302214727) (lf 5302214727)) (node (lf 136903762043093) (lf 1179664) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 84122371432583) (lf 14832853195) (lf 131953610063926) (lf 84122371432583)) (node (lf 8707709976289488486540) (lf 15906726115) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745097) (lf 136905574121688) (lf 1745097) (lf 1745097)) (node (lf 132505178546321) (lf 3318163) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 114361021636744) (lf 123709890863261) (lf 123159127523406) (lf 114361021636744)) (node (lf 133053122248883) (lf 1974447) (lf 133053122248883) (lf 133053122248883)) (node (lf 14564270279) (lf 210015311609918) (lf 14564270279) (lf 14564270279)) (node (lf 133055538446547) (lf 3539307) (lf 133055538446547) (lf 133055538446547))) (node (node (lf 18143888220177) (lf 106390194929471083827036192) (lf 18143888220177) (lf 18143888220177)) (node (lf 12416639143) (lf 16175177905) (lf 12416639143) (lf 12416639143)) (node (lf 1053962173263995018) (lf 3522863) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 118761685926086) (lf 3424633) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 7046897705) (lf 13282160193960348811304) (lf 7046897705) (lf 7046897705)) (node (lf 1414164371814629418) (lf 66528306159669) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 114363102478534) (lf 3293509) (lf 114363102478534) (lf 114363102478534)) (node (lf 136903762043081) (lf 1245208) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 1155211) (lf 53332555816989) (lf 123157785346106) (lf 1155211)) (node (lf 1450033) (lf 62129722712109) (lf 1450033) (lf 1450033)) (node (lf 56630151028807) (lf 1121530463204868280) (lf 56630151028807) (lf 56630151028807)) (node (lf 50033618231379) (lf 3539297) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 14429905049) (lf 8265136760400524181660) (lf 136353804124246) (lf 14429905049)) (node (lf 12685058227) (lf 1892559) (lf 12685058227) (lf 12685058227)) (node (lf 15638143177) (lf 3162371) (lf 15638143177) (lf 15638143177)) (node (lf 14832804051) (lf 3457393) (lf 14832804051) (lf 14832804051))) (node (node (lf 160532187676712) (lf 15101296848) (lf 160532187676712) (lf 160532187676712)) (node (lf 66524279136297) (lf 1990771) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315628109) (lf 3473719) (lf 7315628109) (lf 7315628109)) (node (lf 53332287348761) (lf 3416479) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 15637881001) (lf 136905372803273) (lf 15637881001) (lf 15637881001)) (node (lf 1548349) (lf 16443662549) (lf 1548349) (lf 1548349)) (node (lf 53331750412305) (lf 3490127) (lf 53331750412305) (lf 53331750412305)) (node (lf 123709622395033) (lf 123155503644696) (lf 123709622395033) (lf 123709622395033)))) (node (node (node (lf 112709673787531) (lf 123709890977997) (lf 1785946) (lf 112709673787531)) (node (lf 132503030833297) (lf 15906726061) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211393167559) (lf 16376496348) (lf 118211393167559) (lf 118211393167559)) (node (lf 50033618214931) (lf 3506535) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 117659959230598) (lf 6376087639) (lf 131956025983066) (lf 117659959230598)) (node (lf 16443220149) (lf 1974385) (lf 16443220149) (lf 16443220149)) (node (lf 58829979623499) (lf 3482023) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443482325) (lf 3473779) (lf 16443482325) (lf 16443482325))) (node (node (lf 12081004712) (lf 15705358563) (lf 12081004712) (lf 12081004712)) (node (lf 136901614297269) (lf 1666395641519816754) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832771277) (lf 3506491) (lf 14832771277) (lf 14832771277)) (node (lf 66526963769417) (lf 3441023) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 96218878664843) (lf 1117020816129196200) (lf 96218878664843) (lf 96218878664843)) (node (lf 12685058205) (lf 1117027414004367540) (lf 12685058205) (lf 12685058205)) (node (lf 123709085573321) (lf 3490135) (lf 123709085573321) (lf 123709085573321)) (node (lf 9150593986187708924056) (lf 136349911810076) (lf 9150593986187708924056) (lf 9150593986187708924056))))) (node (node (node (node (lf 1130630) (lf 1558297154224275530) (lf 119858981978166) (lf 1130630)) (node (lf 12685025453) (lf 1630362445917470762) (lf 12685025453) (lf 12685025453)) (node (lf 4228309039) (lf 13872528070709319761976) (lf 4228309039) (lf 4228309039)) (node (lf 132505178579089) (lf 3473755) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 5436219409) (lf 15101305045) (lf 1982578) (lf 5436219409)) (node (lf 133602945179827) (lf 1974507) (lf 133602945179827) (lf 133602945179827)) (node (lf 1646665) (lf 1056863) (lf 1646665) (lf 1646665)) (node (lf 119861130461395) (lf 3441003) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 1794187) (lf 106390194929471084095537232) (lf 128658296356966) (lf 1794187)) (node (lf 1396149973103861798) (lf 13577380161131920359472) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 120410416439435) (lf 3326245) (lf 120410416439435) (lf 120410416439435)) (node (lf 14564384979) (lf 3342709) (lf 14564384979) (lf 14564384979))) (node (node (lf 1035923583082487942) (lf 1908841) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11584834534455804051498) (lf 1099011914909499570) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12322848423588720623686) (lf 3195205) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 123709622509769) (lf 119856431841296) (lf 123709622509769) (lf 123709622509769)))) (node (node (node (lf 92919001391241) (lf 14698569931) (lf 136351656640566) (lf 92919001391241)) (node (lf 1433647) (lf 1062978719843958954) (lf 1433647) (lf 1433647)) (node (lf 1745101) (lf 136905574121656) (lf 1745101) (lf 1745101)) (node (lf 132506252353681) (lf 3375457) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 1253511) (lf 15101304989) (lf 136353267253326) (lf 1253511)) (node (lf 133053390684339) (lf 1925351) (lf 133053390684339) (lf 133053390684339)) (node (lf 15638012103) (lf 8658034801) (lf 15638012103) (lf 15638012103)) (node (lf 7852433491) (lf 3244397) (lf 7852433491) (lf 7852433491))) (node (node (lf 53328528777241) (lf 123709890961617) (lf 53328528777241) (lf 53328528777241)) (node (lf 101167352135846) (lf 16175145169) (lf 101167352135846) (lf 101167352135846)) (node (lf 1679437) (lf 3359031) (lf 1679437) (lf 1679437)) (node (lf 1777753) (lf 3449251) (lf 1777753) (lf 1777753))) (node (node (lf 11879653543) (lf 13282196226605859799080) (lf 11879653543) (lf 11879653543)) (node (lf 103916399648939) (lf 1675403390463148084) (lf 103916399648939) (lf 103916399648939)) (node (lf 1712209) (lf 3408207) (lf 1712209) (lf 1712209)) (node (lf 136904298930389) (lf 113259898847256) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 1400971) (lf 51133398229021) (lf 136351925076026) (lf 1400971)) (node (lf 62125695688749) (lf 1639370194860736556) (lf 62125695688749) (lf 62125695688749)) (node (lf 56630687899719) (lf 16443613405) (lf 56630687899719) (lf 56630687899719)) (node (lf 63227757764691) (lf 3408231) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 1499271) (lf 6510338139) (lf 123159932829786) (lf 1499271)) (node (lf 16443154611) (lf 1892527) (lf 16443154611) (lf 16443154611)) (node (lf 14564270217) (lf 3326211) (lf 14564270217) (lf 14564270217)) (node (lf 16443416787) (lf 3482023) (lf 16443416787) (lf 16443416787))) (node (node (lf 1417385) (lf 15101264080) (lf 1417385) (lf 1417385)) (node (lf 66524279136281) (lf 64329148424243) (lf 66524279136281) (lf 66524279136281)) (node (lf 14027432139) (lf 3522871) (lf 14027432139) (lf 14027432139)) (node (lf 66526426882073) (lf 3359103) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1400875) (lf 136905372803241) (lf 1400875) (lf 1400875)) (node (lf 33539064438813) (lf 16443662517) (lf 33539064438813) (lf 33539064438813)) (node (lf 62127843434513) (lf 3408215) (lf 62127843434513) (lf 62127843434513)) (node (lf 136904298930329) (lf 126454038577176) (lf 136904298930329) (lf 136904298930329)))) (node (node (node (lf 3154255883) (lf 15101305051) (lf 1835104) (lf 3154255883)) (node (lf 132503030800529) (lf 16175177933) (lf 132503030800529) (lf 132503030800529)) (node (lf 127008023060679) (lf 16376496316) (lf 127008023060679) (lf 127008023060679)) (node (lf 63227757748243) (lf 3211625) (lf 63227757748243) (lf 63227757748243))) (node (node (lf 1286283) (lf 6376087631) (lf 136354072559706) (lf 1286283)) (node (lf 1499191) (lf 70926084186217) (lf 1499191) (lf 1499191)) (node (lf 58829979639883) (lf 3514795) (lf 58829979639883) (lf 58829979639883)) (node (lf 12617996333166656897094) (lf 3506547) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 56628540153895) (lf 1612345848116297798) (lf 56628540153895) (lf 56628540153895)) (node (lf 136901614297257) (lf 1666395090623021106) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906513101) (lf 3522875) (lf 15906513101) (lf 15906513101)) (node (lf 66526963769369) (lf 3473791) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1053937981860438154) (lf 1925227) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12684992669) (lf 2039929) (lf 12684992669) (lf 12684992669)) (node (lf 132506252353743) (lf 3539287) (lf 132506252353743) (lf 132506252353743)) (node (lf 1794139) (lf 1425454) (lf 1794139) (lf 1794139))))) (node (node (node (node (lf 319495) (lf 121510733439179) (lf 123157516910646) (lf 319495)) (node (lf 12684992653) (lf 1630362445917274154) (lf 12684992653) (lf 12684992653)) (node (lf 178126521466952) (lf 136905641238745) (lf 178126521466952) (lf 178126521466952)) (node (lf 132506252353737) (lf 3490139) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 114358941221000) (lf 123709890928797) (lf 2031736) (lf 114358941221000)) (node (lf 133603213631667) (lf 1974503) (lf 133603213631667) (lf 133603213631667)) (node (lf 7047028807) (lf 1056831) (lf 7047028807) (lf 7047028807)) (node (lf 133055269994707) (lf 3457387) (lf 133055269994707) (lf 133055269994707))) (node (node (lf 1794235) (lf 106390194929471084095537184) (lf 136354877866086) (lf 1794235)) (node (lf 1396149973036711974) (lf 16175177961) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 129206509461643) (lf 3440943) (lf 129206509461643) (lf 129206509461643)) (node (lf 14564384967) (lf 3252619) (lf 14564384967) (lf 14564384967))) (node (node (lf 7046766631) (lf 66528037642343) (lf 7046766631) (lf 7046766631)) (node (lf 1414164371881812018) (lf 133605831098546) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 14027448523) (lf 3227973) (lf 14027448523) (lf 14027448523)) (node (lf 136904298930391) (lf 136349106503696) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 900812294652502150) (lf 120960977617098) (lf 1523770) (lf 900812294652502150)) (node (lf 11142112670088899674150) (lf 1941613) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 14228750536) (lf 136905573990584) (lf 14228750536) (lf 14228750536)) (node (lf 8855378520966094717072) (lf 3490145) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 1499289) (lf 14832803997) (lf 119861129461846) (lf 1499289)) (node (lf 7852204085) (lf 1925327) (lf 7852204085) (lf 7852204085)) (node (lf 14564335817) (lf 8658034785) (lf 14564335817) (lf 14564335817)) (node (lf 7852499029) (lf 3285391) (lf 7852499029) (lf 7852499029))) (node (node (lf 53328528777233) (lf 123709823844560) (lf 53328528777233) (lf 53328528777233)) (node (lf 1515577) (lf 16175145137) (lf 1515577) (lf 1515577)) (node (lf 7315497035) (lf 3408183) (lf 7315497035) (lf 7315497035)) (node (lf 53332287348809) (lf 3187075) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 12416589993) (lf 136905372803303) (lf 12416589993) (lf 12416589993)) (node (lf 12685107379) (lf 16712114419) (lf 12685107379) (lf 12685107379)) (node (lf 53331750412361) (lf 3440975) (lf 53331750412361) (lf 53331750412361)) (node (lf 123709622493337) (lf 117657945423896) (lf 123709622493337) (lf 123709622493337)))) (node (node (node (lf 1663115) (lf 53332555767837) (lf 1687630) (lf 1663115)) (node (lf 62125695688721) (lf 16175177963) (lf 62125695688721) (lf 62125695688721)) (node (lf 56630687948871) (lf 16443482301) (lf 56630687948871) (lf 56630687948871)) (node (lf 63228026200147) (lf 3424615) (lf 63228026200147) (lf 63228026200147))) (node (node (lf 1761415) (lf 6510338135) (lf 126458467762266) (lf 1761415)) (node (lf 12685090997) (lf 1695919) (lf 12685090997) (lf 12685090997)) (node (lf 1663051) (lf 3350935) (lf 1663051) (lf 1663051)) (node (lf 14832836821) (lf 3391859) (lf 14832836821) (lf 14832836821))) (node (node (lf 1482921) (lf 1859683) (lf 1482921) (lf 1482921)) (node (lf 66524279119897) (lf 63228563054643) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832738507) (lf 3359035) (lf 14832738507) (lf 14832738507)) (node (lf 66526963769429) (lf 3383707) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 58827831894059) (lf 136904835670185) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685107381) (lf 16712114389) (lf 12685107381) (lf 12685107381)) (node (lf 62128917192777) (lf 3424599) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150593986187843240136) (lf 136349643374616) (lf 9150593986187843240136) (lf 9150593986187843240136)))) (node (node (node (lf 5301985297) (lf 14832853205) (lf 1884262) (lf 5301985297)) (node (lf 1466419) (lf 16175177901) (lf 1466419) (lf 1466419)) (node (lf 127008023109831) (lf 16376365244) (lf 127008023109831) (lf 127008023109831)) (node (lf 133605092925651) (lf 3309929) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 1532061) (lf 6376054863) (lf 126458870415456) (lf 1532061)) (node (lf 31339772796967) (lf 62129722695729) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033081278475) (lf 3547567) (lf 50033081278475) (lf 50033081278475)) (node (lf 1540282755513507922) (lf 3539315) (lf 1540282755513507922) (lf 1540282755513507922))) (node (node (lf 56628540203047) (lf 1612345848116297766) (lf 56628540203047) (lf 56628540203047)) (node (lf 136901614297241) (lf 134156727894226) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906611405) (lf 3350935) (lf 15906611405) (lf 15906611405)) (node (lf 66526426767385) (lf 3506559) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 7315267629) (lf 59930565173323) (lf 7315267629) (lf 7315267629)) (node (lf 851282596235411612) (lf 13872528070710125199448) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123709085573265) (lf 3359067) (lf 123709085573265) (lf 123709085573265)) (node (lf 12765570287955625001034) (lf 136351119769646) (lf 12765570287955625001034) (lf 12765570287955625001034))))))
set_option maxRecDepth 65536 in
private def p2564974 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff2225c1a30395 0x592226c3e3012e 0x43a227c1710472 0x4440e54451825e) (w 0xf2e1e683ca88a7 0xcaa22ac26705fd 0xe3222bc34107aa 0xf5c1ea445987ae)) (q (w 0x1176195838d08b7 0xf5c1ab445f8496 0xdac1c5834286af 0xe621a1c10700a6) (w 0x116c1e444618676 0x1154231c32b08b7 0x119e0aa845088cb 0xa541b383c70759))) (q (q (w 0x17c0474295820e 0xeb61ef832a86cf 0xf1e195833f07c1 0x2a2234c10307f9) (w 0x20c18e446b8162 0x87420e40818102 0x7cc12a40838836 0x11be139830a88db)) (q (w 0xdc21c7c391071d 0x61c12a4371876a 0xdce1c8837288e3 0xd6a1bfc3d706fd) (w 0x1219ec387067a 0x5ec087435b807a 0x94412a8229044a 0xf6e1ed832a87af)))) (q (q (q (w 0x8a4239c17904a5 0xf5c0f981ef021e 0xf1e1e3835488eb 0x11de1148225021d) (w 0x10621a4c33b0691 0xff223cc41d046e 0x11f620b847b856e 0x105c23fc179021d)) (q (w 0x120e02280048903 0xd2a1bbc3cd06ed 0xddc1b7434b867e 0x88408744858382) (w 0x100c0e8840c890f 0x10c0024489880e 0x14c19b83448917 0xcde245840e80a7))) (q (q (w 0xff21a2c2ef061d 0xbbc170448d820a 0xe061e98380891f 0x109a248c2ef0615) (w 0xcbc2134493865a 0xf341b74495883a 0x106c0cc8424892f 0x126e13382608933)) (q (w 0xeca1efc39107bd 0xf341dc43b38676 0x127e01b8004893b 0xeda199c3cf0665) (w 0xf4c1ca43cf87a6 0xcfc1ae4395876e 0xd7602f8262867f 0xc121dbc33b06a5))))) (q (q (q (q (w 0x87c24344a184ce 0x128e0dc82fa890f 0x129610882e9063d 0xd641d3c3b5074d) (w 0x2ec18d43598512 0xedc1cc43b58642 0xc6c05d82fa876f 0x1dc14340bb8642)) (q (w 0xe8e1e983a2894f 0x6d40d343d3869e 0xee41e683a48953 0x12ae16c82830773) (w 0x302072c33f01c9 0x6ec19044ad80be 0x12c6132830a895f 0xf8a259c0d5084d))) (q (q (w 0xf341cb44b5803e 0x105c0bd8480879b 0x12de10d810e8903 0xb0a25cc1e104a1) (w 0xa06047825f0502 0x43a161c01f082d 0x43a25dc1e103ca 0x1dc20744bd83e2)) (q (w 0x86610c84b6897f 0x108225bc045093d 0x312260c41f04b2 0xba418543b7876e) (w 0xd1c1cc82808987 0xd0419c833b0762 0x3141a6835106a6 0xca419280d504ce)))) (q (q (q (w 0x95420e428180be 0xc9625b841b046a 0x71c25d814302d5 0x8d420e8417064a) (w 0x12dc20d823d093e 0xc3c03982788287 0xa0421382798616 0xabc04b841f0842)) (q (w 0x72c0da847d0566 0xc41f580390802 0xf8c24081e102f6 0x50c0be842302fe) (w 0x8d420e823d082e 0x50c0b484b70836 0x12dc20d823d082e 0x82c0b38252812f))) (q (q (w 0x106c11f841708f2 0x50e04b84190476 0x12020b4c3a7050d 0x240b582510362) (w 0x105c0418483041e 0x8ec11b81430836 0x25c23c8419047e 0x50e0bd847e812f)) (q (w 0x41c000833306c5 0x78623b825282f7 0xad4140c2b104b5 0xcce0d98250864b) (w 0x94219cc187021d 0x7e419dc25502b6 0x9421a0c109021a 0xc821a3c253025e)))))) (q (q (q (q (q (w 0x6e418d434d81e6 0x604164810f06a3 0xe66177831a86c7 0xc3a23cc1bb05bd) (w 0x94a039c30b00e6 0x116c181447f8306 0x1174123445b8656 0x131e1c083d8898b)) (q (w 0xc6a264c32b03fe 0x5c0a444cb8112 0x64c0bd4149841e 0x7bc08741938336) (w 0x7b425e419b83e6 0xce60c0833883e7 0xe1c16c83910779 0x29e05382e0877b))) (q (q (w 0x92a061c3c70185 0x1b4032416f82de 0xcac1ef837a80cb 0xf1e1ec832a80db) (w 0xf561ea84590489 0xf821bdc39106f5 0xcac07583d9867e 0xd561b0835487bf)) (q (w 0x72a1b0c0090395 0xc42090c3610242 0x79c13c436181ba 0x12f60f3824e88b3) (w 0x13360af815d049d 0xcca267c15d04a5 0x99c12e43338362 0x134e137830a89a3)))) (q (q (q (w 0x41a26ac1b50615 0xc40fd436b86d6 0x1fe03f829483f7 0x9b214ac3dd0655) (w 0x19e12e826300ce 0xe1a1eac3d50655 0xf6419543878722 0x87e10f831a8723)) (q (w 0xe5a1c8c39101cd 0x89418d4397892e 0x9221eec2f307b3 0x131c100424988ba) (w 0x6dc12a445d8656 0x11dc18d449784a6 0x135e08b8164898f 0x95208fc11f0395))) (q (q (w 0xcec08744d9838a 0x1156196845489b7 0x2126c24d06c5 0xd940834001866a) (w 0x41e1b48106866b 0xcd2195c3e10655 0xebc083433587a2 0xd8e1c5836a820f)) (q (w 0x932000c35f0001 0x55c1274187830e 0xd7e09e84d6849b 0xd7a1b2c38106d9) (w 0x3242354369890a 0xe2e1c083c686d7 0x1921d7c13d0991 0x11e2032c0cd006a))))) (q (q (q (q (w 0x6d417343d18366 0xe1c10143e185c2 0x2241514479875a 0xf64264c31f090b) (w 0x135e01a800487b3 0xb7a26ec13d0405 0x8ac23f44df834a 0x27c0c882e28457)) (q (w 0x133e267839889c3 0x138e16c849d06dd 0xe6a1b2c36503fd 0x45c12e81ff070e) (w 0xd8c1cf439b827a 0x600083a0873f 0x6f414183a706f1 0x66409e811704b2))) (q (q (w 0xe860cc81be86f3 0xbdc264c4c90635 0x139e17b831a89cb 0xf520ffc3bd03fd) (w 0x1ac13543bd82e2 0x8bc118810e80d7 0xd460db83508463 0x6a40e543d58176)) (q (w 0x80208ec11d09d3 0x2bc17644eb8322 0xb82057c2ff060a 0xa940a444ed85ea) (w 0x58e0b1828289df 0x1ae17f806b0605 0x1fa181c017093d 0x99c16082c502a6)))) (q (q (q (w 0x54e19c825280ff 0x952162c1a7041d 0x45c0de44f18266 0x12e625c815289e7) (w 0x13d6085812909d1 0x52208ec10b0239 0x3e402d44f7834e 0x21e043802889f3)) (q (w 0x43a27dc29d0635 0x11420f1c1eb03c6 0x16a228c1b702b6 0x3dc18f44fd816e) (w 0x2ac07844ff85f2 0x140610e82508157 0xb16162846704a5 0x16a10dc1e70436))) (q (q (w 0x1bc188446781ba 0x141623b82508a07 0x1b6036819909e5 0xa84279c09b05a1) (w 0x57c0ac820e8543 0x141e110839882b3 0x14260d1815903c5 0x141a285c1b10349)) (q (w 0xc72283c1e30a12 0xa741cc4509853e 0x684243850d821e 0x44412c825c8343) (w 0x42c17b82788a1f 0x144e0e981be8a23 0x43a272c4e5021d 0x8ca273c48709ce))))))) (q (q (q (q (q (q (w 0x17412f45158216 0x4340fb405d84d2 0x2cc05441f78212 0xd8e1b183c284d3) (w 0x12121e1c0170295 0x121618f831b02ba 0x3a2182c4630609 0x7c40f0433d867a)) (q (w 0x118e0dd810e83c3 0x145e18d84510615 0xd7a0f0c1e104a9 0x9421b2c13d06ca) (w 0x3a228cc339044a 0x11dc239451b867e 0x94a239c1f103e6 0x5e40f9451d843a))) (q (q (w 0x6e40d882de82f3 0x1486059831e8a3f 0x148e09580090245 0xb62057c363015d) (w 0x2d40544363872a 0xb9a1cac2e705be 0x14960d182df016a 0x68c29280a905cd)) (q (w 0xc740af82328a4b 0xd2c0474527863e 0x14ae05080c08a53 0xea1acc25906b1) (w 0x17c21f452d8006 0x14c601680048a5f 0x14ce03b82590509 0x48a239c47307ad)))) (q (q (q (w 0xbbc05345358256 0xa3407680a88a6f 0xc6c18e81570166 0x3bc18f40ed8532) (w 0x137c186846b0412 0x3b408781e30266 0x147c17782e105be 0xa6c07c831c81db)) (q (w 0x1cc23580b100b6 0xbbc17080ed061e 0xa36246840081db 0xff214dc52f080d) (w 0x1bc1864407895a 0x123601880e080df 0x6a2072c0e50655 0x103a256c2090366))) (q (q (w 0x45c20c446988d2 0x2dc078452f883e 0x14e60d981a481e3 0xa8a17dc4af05f5) (w 0xc7403e815f0556 0x3c203ec081063e 0x122c20940818162 0x406080840081e3)) (q (w 0x4f40b244af881e 0x14f601c84ae8a77 0x14f429fc0370915 0xf9400f84288a7b) (w 0xa94153825a87cb 0x150e177831c8a83 0x4e609f81390325 0xaa09fc15f0545))))) (q (q (q (q (w 0x73412a400d801a 0x113c0e0816d083a 0xe0c1b8837702ca 0xda20afc203070a) (w 0x94412981cd02da 0xca41088213083a 0x45c0af82a3822e 0x11f4211841f027a)) (q (w 0x23419482ab056a 0x14fc20c80470836 0xac4210415f851a 0xfc14683f902be) (w 0x10940cc836482bf 0xa3619484190836 0x4fe18e813f063d 0xd960c18189021d))) (q (q (w 0x9ee16882a704f5 0x3de17c80f70639 0x43a1b4c339049d 0xe5c12e43838316) (w 0xd8e1b1825c870b 0xa1207dc0fb063d 0x3f4191439780ee 0x40c23c43238462)) (q (w 0x10340ea83e8889f 0x7440ea83f287d3 0xfdc0e9844288f3 0x7741f743f788f2) (w 0x9dc26d43ef8862 0x1074187836105e2 0x10640ea81d3084e 0x7340668039015a)))) (q (q (q (w 0x754213405780ae 0x15c29e80dd0832 0x694173405780c6 0x96c0648045051a) (w 0x14f400282b10842 0x2640c7810b083e 0x24415b847d056a 0xaac01a800500f6)) (q (w 0x94410880cb02da 0x36c02d82550676 0x7540e98427083a 0x18e0e6853d0832) (w 0xcec128813108c5 0x1ee187831104aa 0x7540e98427083a 0x15c03180390832))) (q (q (w 0x40c07181cd07d6 0xfbc21940578202 0x4b4090406387ee 0x15c23440918396) (w 0xbc257405781c6 0x11c202bc05701c6 0xc4204cc1090336 0x952056c1cb025a)) (q (w 0x71428540c98976 0x336179821e8197 0xe82096c1850541 0x8f41af418f8476) (w 0x4be09784f48337 0x1b2056c1eb0159 0xcb4232406d847a 0x87e19883bc838b)))))) (q (q (q (q (q (w 0x144a13bc23f0735 0x8e410f4237846e 0xa3611e83ae843f 0x1fa11fc23f06f1) (w 0x82c0a5407f865a 0x96412f420b802e 0xcee08b82608543 0x106c09e82a30405)) (q (w 0xca401e804507f2 0x45c0e083750702 0xd401c8419000a 0xad4158841f0842) (w 0x38c194846908fa 0x15e08080570206 0xfe2080c04509ad 0x4c0134103809a))) (q (q (w 0x45608a81928027 0xa220c9c13d0409 0x3641a142a3827a 0xca614f832081b3) (w 0xd7e14f82fb0a11 0x100a1bcc2b504b5 0x99c180439b87d2 0xbee17d831c8743)) (q (w 0xc7a1d7c2090349 0xee416d43bd8996 0x2841dcc259072e 0xfbe177830c87d3) (w 0xfde215813d0869 0x17c1cb83d30181 0xf4e050810504b2 0x9b40a781ad073d)))) (q (q (q (w 0xb7416d812700d2 0x23c12f82630512 0xd2412c807707a6 0xf3c1a983a708c2) (w 0x17c05080c1069e 0xcbc1244069820a 0x9b6197845e824f 0xcaa1a4c0570a55)) (q (w 0x17c223434f8a52 0x15c1c84353881a 0xe7e17c84948723 0x108a03dc1f500f5) (w 0x6e40fc41f5889a 0xcf619e8202879f 0x14a0b7c1db02dd 0xa12029c0d301a2))) (q (q (w 0x146c19540d3874e 0xf4e0bf8254850b 0x89e128822706c9 0x100e17383e10349) (w 0xd92218c2130401 0x10ce128825303de 0xe42226c2ef063d 0xcb41d044638142)) (q (w 0x15c10982488743 0x11a602f80c488cb 0x392074c05701d1 0xc7a072c05700ee) (w 0x15c1ef431f85e6 0x6360c6825287bf 0x11da23cc22d0641 0xe0a098c1e10262))))) (q (q (q (q (w 0x2dc18e4383830a 0x96416e40b98172 0x29605284ec88fb 0x129a142c0570509) (w 0xcfc07444a7827a 0x60c0f98250895f 0x62423b41f384a6 0x11b20f9c1e103e6)) (q (w 0x45c1ae44cb8312 0x12ce25983ea86bb 0x137a161c2c307c5 0xa7419044db85de) (w 0x16a276c231021e 0x117a04ec09b013a 0x3e419444f582e2 0xca607e83288a13))) (q (q (w 0xb8219dc05f0675 0x6540bd451388d6 0x6fc08a81c0832b 0x146e10983f8822b) (w 0x137a150c05f0541 0x6bc057451f8a3e 0x7140bb81510796 0x9b426283db04ce)) (q (w 0x6be133830482ef 0xc161f3801f0859 0x7d20abc1570415 0x15c07341f5811a) (w 0x3ae02b80ea81cf 0x10c2105c23d0a75 0x8e40b74235846a 0x8e611283d882df)))) (q (q (q (w 0xcf21afc05906bd 0x8ec08a433d80ae 0x5be197816e822b 0x8e211dc23d09b9) (w 0x994168423985e6 0x95424b81f8847b 0xf9e02b845c87b3 0x10da0f7c1ef02a5)) (q (w 0x10c60e0818f022e 0x104620881d10825 0xdfc07384e10401 0x11dc25c435786ae) (w 0x10e02184d6892f 0xcda019c03307d5 0x143c210433780ae 0x5b420b82af02d6))) (q (q (w 0x99c136817709ea 0x1062136c3db079a 0x9b40e881dd0066 0x5e0028017083e) (w 0xfe4017804d07d5 0xcdc0028017007a 0x67c17140178846 0x13628d841a8067)) (q (w 0x108420d8193082d 0x5e00b84268327 0x10820cfc19908f9 0x2d4290426d854a) (w 0xcde2978416816b 0x107c20785330849 0x964151447d8842 0x109420d8421082e)))))))) (q (q (q (q (q (q (q (w 0xfe402783e28973 0x6560ce8194809f 0x1162019c2f30065 0x5741ea445985e2) (w 0x5220aec1e70976 0x6ec17243d58362 0x12ec1eb42e58366 0x4be097847689bb)) (q (w 0x100222bc09708ad 0xe424644e18966 0xe2e04b838a8a1f 0x8ea28dc0570476) (w 0x9d41b04521870e 0x14a61c0823a86c3 0x922295c18904a9 0x25c1f34249812e))) (q (q (w 0x89419c825487cf 0x6441f3841a8a5f 0x84412a81290396 0x124c211412988ee) (w 0x4a6094852f07cf 0x105c20d851b0841 0x4a60948211092a 0x17c0c884530935)) (q (w 0x109c21184010402 0xf1c1c08097083e 0x25c02b83db079a 0xac41fe82a50072) (w 0x80609482ad0422 0x4a410082a507cd 0x806116841c8253 0x1452094c1290835)))) (q (q (q (w 0x4c418544538212 0x2dc246413185de 0xe423580330a4e 0x38c1778073068a) (w 0xb82019c1290262 0x8c4138825b06d6 0xc2c1a280e30066 0x2e2019c12905de)) (q (w 0xe407680e10516 0x3861988422816f 0xd140198031016d 0xce09482ef00e6) (w 0x11da05bc0390151 0x114c0fd40ed83ca 0x4a601980ed036e 0x95c1ca41318402))) (q (q (w 0x4f414682890322 0x38c2108077082e 0x15c1e383a30422 0xaac1fe8039012e) (w 0x106c094822d092a 0x87c20b4129854a 0x84409881cd0846 0x4a6094803300ae)) (q (w 0x39c04f8379091d 0xe2403b833f07fa 0x11041fb823b067a 0x39e04b81e70856) (w 0x96c24780b3016d 0xbbc29380e3054e 0xcc09481e7036e 0x1dc2578392816f))))) (q (q (q (q (w 0x105c0b884228263 0x25c070824503f7 0x4c609884208403 0xad412d84eb05bd) (w 0xe341bf813107fa 0x39c0e680b70402 0xbbc0db852701e6 0x844019812903ce)) (q (w 0xd5c1c640b7812e 0x2dc20d40e7812e 0xcc09481eb0462 0x4c60f3841c816f) (w 0x4c415280e70401 0x106c07982ef039a 0x2dc17781b70a4e 0xcc09481e70422))) (q (q (w 0xcc09481eb0462 0x2de06a84688067 0x1172073c1e904a9 0xcc2074129812e) (w 0x7a604b83da8263 0x30a098c53f0261 0x25c0de40c3812e 0x80604b824a837b)) (q (w 0x80a123c097048d 0x25c1224203812e 0x70604b81c0848b 0x6fa0e1c0970385) (w 0x25c10241bf812e 0x59604b8164840b 0x116a125c0970989 0x25c195428b812e)))) (q (q (q (w 0xd5e04b83c68657 0xa521b5c0970759 0x25c0ff4295812e 0xdfe04b83de83ff) (w 0x113a1c4c09708bd 0x25c0e24393812e 0xe4604b8390838b 0x49a19ec0970679)) (q (w 0x25c0724127812e 0xeb604b846481cb 0xa121a7c097069d 0x25c2314285812e) (w 0x5de04b8176878f 0x10c20d7c097035d 0x25c0c943db812e 0x5e04b80168327))) (q (q (w 0x146204bc09709e9 0x7020c3c1e1030e 0x150416f43df86f6 0xbbc237850c87ef) (w 0x8742a084de8863 0x11da220c2ef044a 0x11040f3830b04e6 0x13540a4444185de)) (q (w 0xda4127810d059a 0xd6a166c2a50552 0xe3c122444f805a 0x91619781d106d6) (w 0x106a197c07706fd 0x57c207418f831e 0x15c207804300ae 0x5ac157815682bf)))))) (q (q (q (q (q (w 0xdfe0cc812882af 0x9da22dc2c307f9 0xe04102427784b2 0x117e09e836d08bb) (w 0xf5c070c0e10839 0x1a420043d78552 0x1a620f8421084a 0x3de07b84f90639)) (q (w 0xf5c0f382a901c1 0x118c15483e688c7 0x119624080e088c7 0x382234c27501ed) (w 0x16a237c3e703e2 0x36e03480dd01b6 0x5aa232c16108c9 0x7b423282b30a46))) (q (q (w 0x118c15483e701c2 0x78407043d787ae 0xf5c154816707ce 0x97415e828282cf) (w 0x12e429083a883c3 0x106c0b38033082e 0xce21080770422 0x215ec167082d)) (q (w 0x19c0108007033a 0xddc1e6808f037a 0x11f41d583a50696 0x125417e832700ee) (w 0x96407180e10576 0x107c08b8421084a 0xbbc28f4001857a 0x73420d823f084a)))) (q (q (q (w 0x1e20c82bd092a 0x86177831509ed 0x2c402d80dd08d5 0x36c033c495091e) (w 0x125417e830d019e 0x150415282a70576 0x103c07082ab07fa 0x126024807c81b7)) (q (w 0x12404084670155 0x8414f84f70632 0x59c24a80e1054a 0xd5420384008093) (w 0x27c0c881bd06fa 0x12424782df014e 0x8418680db019e 0x7340b38327053e))) (q (q (w 0xaac2a082a5092a 0xa9c20f8419022e 0x3da010c2bd01c2 0x36a024c49500de) (w 0xbbc2a1806f810a 0x24c023840f0002 0x1064003802105a2 0x42c092813303d6)) (q (w 0x150424a81cd0212 0xa9421082a7083e 0x607082ab07fa 0xc6c1de82c701b5) (w 0x13ea010c0e1090e 0x8400381e30066 0xa9c20f8541092a 0xaac1fe82a50842))))) (q (q (q (q (w 0x1002010c40f01c2 0xee4168809f00ca 0x43c212829d07d2 0xbdc17783070612) (w 0x1254207802105d2 0xa9421082a7083e 0x407082ab07fa 0x8c089817a8043)) (q (w 0xf34047826300f2 0xeac1d281970696 0xc9c09e82830956 0x11c20d403384b2) (w 0xa9c20f82bd0066 0xaac1fe82a50842 0x28c04980e1029a 0xff4153841f00be))) (q (q (w 0x98a019c0e10556 0xeec23083a702c6 0x100402f803305b6 0xaac1fe82bd00ca) (w 0x1084153841f04b2 0xc82019c0e1054a 0x4f420d848701de 0xb6c1dd83a70506)) (q (w 0x9641688033013e 0xc240878425053a 0xba417b82ef060e 0xa9c20f82bd092a) (w 0x407082a50842 0xb2c02440338042 0xb42024c0e1059e 0x196070849508d2)))) (q (q (q (w 0x43c00381b707a9 0x124032829d03c6 0x59c00080210066 0xa9c20f8541092a) (w 0x607082a50842 0x106c03b813d0679 0x3cc1088221081e 0xc7418d8065021e)) (q (w 0x125416883070266 0xff41528421057a 0xa3c1a880e10556 0x1bc18e40078002) (w 0x8607082cf0092 0x3840b3809d0585 0x8417c82ab07fa 0x1254000828f000e))) (q (q (w 0x59c161400181c2 0x3a403b8420800f 0x103c07080f3054a 0x38416480008043) (w 0x384000838306a2 0xaac1fe4001800e 0x607080010067 0x59c1fe818d0585)) (q (w 0xdd2024c2ab0002 0x7040b384170a52 0x1064153841f022e 0x3b4152841b0842) (w 0x105c0248211043a 0x12600081cd02ce 0x7b40f3837909b5 0x9f4000804907ce))))))) (q (q (q (q (q (q (w 0x11741ba406583fa 0x10940cc81cd037e 0x79c20c813d00ca 0x196024800107ce) (w 0x12d4037c36504a5 0xf9c0f6810f0452 0xff4000804908de 0x86c087406580ca)) (q (w 0x12423783e703da 0x196032841b0002 0x7b40878229099d 0x4024846f07ce) (w 0xac41fe406580ca 0xac4037845a80f3 0x7b4087822902ce 0x194210846f07ce))) (q (q (w 0x60008049057a 0x1e2024c0e10a02 0x82c21080658586 0x59c032407d82ce) (w 0x4f412c81e080cb 0xe8c1e680650842 0x5d403e836d06de 0x13a420f83e30222)) (q (w 0x4c408e852b084a 0x40b38477044a 0x12420d842301c2 0x206070800104a2) (w 0x6640cd825909c5 0x108422f819a811f 0xf8c0ba841f00ca 0x106421281990846)))) (q (q (q (w 0x196024841b0102 0x1940b382b508b5 0x1f412b838480cb 0x144420f833709b6) (w 0x5d4024841b02ce 0x1244132842307c6 0x131a024c3e70002 0x9c423b84e5099a)) (q (w 0x12441778049055a 0x3841f3800100ca 0x14ac28240498102 0x4070804900cb) (w 0x59c03282c28093 0x1f615583fd0002 0x2b413180cf076d 0x107c090805f04b2))) (q (q (w 0xff40b38421054e 0x40e58111064e 0x1f424a8081854a 0xaac20c80390802) (w 0x1f60cc81910092 0x134c048c0910615 0x28e2388504813b 0xe420082ab0101)) (q (w 0x109417783f68103 0x194155845a814f 0x59c24a80490002 0x1240c8807d014e) (w 0x93c0aa84ee80fb 0x125420d821d041e 0xb32056c00102ce 0xf941fe40db843a))))) (q (q (q (q (w 0x59c03280db0556 0x64403e80ad0002 0xd6401040db8092 0x1dc2188321084a) (w 0x108420f810d053a 0x59c15282a70292 0x103c10781370002 0x37602382ab07fa)) (q (w 0xff4067810100d1 0xa9c15282ab0622 0x9cc24882fd0576 0x103c00080dd090e) (w 0xe7c05c831280d3 0x1c1fe40b98002 0x36c034841a800f 0x1240c8807d015a))) (q (q (w 0x1f603e841b008e 0x11c24a80690091 0x1254000830a80d3 0x10041f483fc815b) (w 0xd8420782ab083e 0xbe402d8047054e 0x124421280ad05d2 0xa7c14784950002)) (q (w 0x12416382970842 0xefc19f8020815b 0xaac12c83fd05b2 0xba4210805b01f2) (w 0xa941da8321084a 0x121c0d0841f09f6 0x9cc13a826f09ce 0xaac0034021892a)))) (q (q (q (w 0x143c1884007825a 0x12440b382a509ee 0x42c02a80b90002 0x12b424a800709ce) (w 0x1e24a80010922 0x125400084910959 0xc8402080fe819f 0x8405c8007019e)) (q (w 0x12403e8069015a 0x6a2003c047092a 0x1c1cc831b05ee 0x150426d4021892a) (w 0x840d981a90262 0x1c24a804902ce 0x403383448043 0xe1c1024067892a))) (q (q (w 0x109412c82830752 0x96c0d984ff00ce 0x9bc087805b083e 0x1254024827304ea) (w 0x12aa033c421027a 0x109409e82590986 0x1a624a80010922 0x1a4056c2a7083d)) (q (w 0xa7414b842100ce 0x124010828f053e 0x86003841b00fa 0xd8a033c2a70091) (w 0x16c08b8085047a 0xc6c1da841905d2 0x96403e80810642 0x19c20f82a50842)))))) (q (q (q (q (q (w 0x12424a8021014e 0x1064174808e8173 0x5b4047c0810636 0x108420f841b0172) (w 0x840538067054a 0x2e60248007092a 0x108420f808f0835 0x840538067054a)) (q (w 0x23e0248007092a 0x23c0b6850305a1 0x125400080b904ea 0x12c413b408f8092) (w 0x2040ff841905d2 0x4f412c808f0422 0x1f400082a50842 0x29c033841f0836))) (q (q (w 0x12400384950042 0x45c04e84188103 0xba41d283cd04ba 0x1a4255828304ca) (w 0xa5c210813d04b2 0x19c20f8081051e 0x1c20d8021014e 0x1240008167092a)) (q (w 0x12400080a300fa 0x6640e14001857a 0xb6c24e81e8800f 0x12615484168043) (w 0xa52033c37b0385 0xe9c14a406982d2 0x10cc265847680fb 0x23e0b882008103)))) (q (q (q (w 0x80a04ec00108ad 0xbe409f40a78426 0x35414540b980b2 0x1a609e8068819f) (w 0x64a06dc3af05cd 0x134420f40dd8932 0xcb4250840881c3 0xf7c1b540e9881a)) (q (w 0x1f414440ef822e 0x8612c802080fb 0x1442003c117000d 0x106207bc14302f2) (w 0x57c1b54109831e 0x4861ef811d8002 0x6a2096c3db0851 0x71c29a413f836a))) (q (q (w 0x5600a808a8293 0x1064212819f0835 0x1092045c421083e 0x4210841f0042) (w 0x5360e884548043 0xb120aac1d1048d 0x94428e81b902ba 0x58e17782de82bb)) (q (w 0xd9a0b3c10d0471 0xcc40474169820a 0x5c60858458811f 0x8206dc2e501b5) (w 0x5241e9402182be 0x5fc0b582b30012 0x526004814882f3 0x25a0bdc32d035d))))) (q (q (q (q (w 0x6c427740978662 0x54e28e81530302 0xe620bfc03d09ad 0x3ea044c44d0112) (w 0x35c06c40fb85ea 0x6fa06bc1d903be 0x13c20e40d98322 0x32425d8226809f)) (q (w 0xe6c07440c98456 0x894138810e81d3 0x41c941818452 0x63e0008356831b) (w 0x4a20cbc5430849 0x4a60cc800102be 0x94412a821d025d 0x4bc26e8130825f))) (q (q (w 0x4be128821d0452 0x66e08b825909a1 0x372039c2ef00e5 0xa1206ec0010716) (w 0xe9c141419d80ee 0x106c210813d052a 0x66c21b419f8002 0x68621e8439085e)) (q (w 0x11341a2807309f9 0x6be117831e80e7 0x10720d8c513061d 0x3fa081c3eb0206) (w 0x294044844d0a6e 0x3fe0e88388814b 0x1ca0b4c07702d1 0x99c15040738112)))) (q (q (q (w 0x71e1bd81be8373 0x72e134831705c5 0x7020ecc2110475 0x7020efc11703a2) (w 0xad41fe41c183aa 0x4860ea812083c3 0x12420f5c1e5092d 0x5920c0c0730302)) (q (w 0x70c0e782430272 0xdec1b9811701de 0x28a011c02306d6 0x8740a9413983d6) (w 0x7ba0a9c2a90146 0x26604c80a308ee 0x70e22582a90261 0xb5c0e7c2e70849))) (q (q (w 0x71a0f5c19104ae 0x4c41cc41ed8322 0x7fe000832a83df 0x30a070c0e10845) (w 0x129412540c38002 0x80600081dd019e 0x10920d1c1a30849 0xb7c212420585c2)) (q (w 0x83e17184248417 0x10920d4c2d30351 0xbcc212421b85de 0x8ae00082fe844f) (w 0x69a117c0010601 0xb4c0d541a785a6 0x8e600082c08357 0x12a211fc2f10849))))))))) (q (q (q (q (q (q (q (q (w 0xb4c251424385a6 0x92e000824a848f 0x109212ec3990849 0x59c212426387ba) (w 0x2ee16980ba82cf 0x1aa134c0010515 0x40f4406b8002 0x9be000836a83d3)) (q (w 0xa3213ac0010529 0xf4421242778002 0xa161f084248507 0x1092066c0cd0849) (w 0x403642898a0e 0xa2e292842480db 0x2ba146c0010711 0x123c21240af8002))) (q (q (w 0x9260008248852b 0xbea14bc2d306bd 0xfbc212429d85a6 0xac61ca84248543) (w 0x39215ac0010721 0x100c21240e58002 0xb0600083ac857b 0xf1a162c001069d)) (q (w 0x40bb42c98002 0x5c60b8842482ef 0x109200bc001002d 0x41bf41318262) (w 0x2ae16980aa8597 0x1092166c4db0849 0x1244212416382c6 0xb5e2208424859f)))) (q (q (q (w 0x1f2077c00101dd 0x36c212407d8002 0x1a6000806881b7 0x22a0aac00102a9) (w 0xb4c010408b85a6 0x576169815c8043 0x109209fc2d3027d 0xb4c06e40898112)) (q (w 0x3ee07d842481bb 0x33a169c001065d 0x6bc21240cf8002 0x676000819c835f) (w 0x10920e5c1cb0849 0x6c4212407380e6 0x29605284248363 0x109207fc00101fd))) (q (q (w 0x401141818302 0x8e0e184248003 0x9220e1c1ef0849 0xd320f7c41702e6) (w 0x96406942d98422 0x71c13740d384ea 0xb7a170c19905bf 0x28401042df839a)) (q (w 0xd6a171c4010043 0x28416942e5806e 0x83c174826885cf 0x7de11481f685df) (w 0x83a178c37703d1 0x74421342f3813e 0xbd6120804f0496 0x57c20e81d10495))))) (q (q (q (q (w 0x84404d804f084e 0x9d217bc21d0446 0xb44132833b08c2 0x41421683050316) (w 0xaa420c83ff088e 0x41614f82a70556 0xf340b6823d04c1 0x84408b81e9048a)) (q (w 0xaac1fe805f02be 0x107420b841f053e 0xbdc15482a7020a 0x416243821d0832) (w 0x4140d180470561 0x912082c0bd0a82 0xcdc0de423d82da 0x57c0f483770832))) (q (q (w 0x6f40e8841c837b 0x7341b442618832 0x68c21381bd04c2 0xaa42a082b10322) (w 0x41405e8509019a 0xb42066c2a7053e 0x21427382730a2e 0x22410d81970442)) (q (w 0xf8a066c29f019a 0x5b40b982d10136 0x41620e82730492 0x84410e84870092) (w 0x13ca0b9c15f053e 0x13c0b9418b8316 0xa7c24382730316 0x103a0b9c223043a)))) (q (q (q (w 0xa9c17482a50042 0x3340b98509077a 0x28407284208043 0xaac15283fd081e) (w 0x8414b80f901e6 0x10441344021819a 0x57c06180a1082a 0x39607e8452819b)) (q (w 0x2ea066c0a30199 0x42c14f829701ca 0x844122841c8177 0x26c13d816d077a) (w 0x154191804f084e 0x28c0af8419053e 0x28c05d80cd05d2 0x3f414b40a38042))) (q (q (w 0xb4404282968177 0x6dc0fb810f0266 0x91c1de829f08a2 0xa72051c0590146) (w 0xa7c051805901f2 0x10740e882688147 0xba420c815f084e 0x9ea066c29f063a)) (q (w 0x3961198453030a 0x43e13d84f105a1 0xce412a81cd04d1 0x89c0af80cd084e) (w 0x28c14f831d05d2 0x98c19c810e819b 0x21a087c29f00aa 0x6cc0e54087810a)))))) (q (q (q (q (q (w 0x21c1c182270636 0x3f4042810f009e 0x2f405180cd01f2 0xc40814085853e) (w 0x33609c80fd0147 0xa5c19082a90261 0x8404280cd053e 0x26c00c8014810b)) (q (w 0xf40274015853e 0x12cc0168005002a 0x2142598099010a 0x21c026823c802b) (w 0x264213841d009e 0x12cc0af80fd0042 0x540668419010a 0x106c000841e802b))) (q (q (w 0x70c20c841d02be 0xff420782c9082e 0x8414f82a90556 0x5407c82a701e6) (w 0xc82000c015030e 0xe0420d842103b2 0xaa420b815f031e 0xa7c0108001054a)) (q (w 0x5622783ea8003 0x6607e829f08f1 0x8c4024829f0209 0x84400c815f0002) (w 0x13e05d80198652 0x1064098811b0045 0x13b41258155039a 0x2741c681af083a)))) (q (q (q (w 0x13c1908211045a 0x8400080fd053e 0x6600c842702be 0x2aa011c2e7081d) (w 0x12421082a300ea 0x103c21080f904b2 0x16405e82a50836 0x840af8275074e)) (q (w 0xba41714049883e 0xb2407982a5063a 0xa9c024829f017a 0x92c0e681b08093) (w 0x224108821b0a82 0xff40ce826c809f 0x26c07240598556 0x3e419083e30506))) (q (q (w 0x103c20e804d03de 0x1504154829f00aa 0x57c00c80010042 0x106203ac0590092) (w 0x13c209408585ea 0x16403a819701f2 0x57c000829f017a 0xb5c04440018092)) (q (w 0x1d6284840e809f 0x30404f812f01b5 0x7fc1348355039a 0x107c02f82a504b6) (w 0x103c07c831d05d2 0x1d415382ab07fa 0x414f815f00b2 0x11b425940878092))))) (q (q (q (q (w 0x1d423b80870113 0x13c02c82630672 0x109c14f80010092 0x60248001009e) (w 0x9940c582a90585 0x7a41e58427045e 0xaac1fe82e902be 0x65c190831d08ee)) (q (w 0x12414f800101e6 0x65c23b83390112 0xc8418e81bb0092 0x13e14f800101e6) (w 0x57c15481310109 0x9ec04d841d0422 0xc740dd823302b6 0x84027845300aa))) (q (q (w 0x3cc0cb80190642 0x6024829f0002 0x15c0e982cb0869 0x844111841907d6) (w 0xbc40844019845a 0x103c11180570032 0x108200cc2e5007e 0x1b413b841f055a)) (q (w 0x105a010c19902be 0x1064108802102ae 0xd940e6812b0976 0x20c02583e30a56) (w 0x9041fc83eb08ee 0x640818229044a 0x8617482f28033 0x1260af806704dd)))) (q (q (q (w 0x31c1a981d10535 0xdec1aa81bf0912 0xa1413781ff013e 0xabc13c83fd04b6) (w 0x10640af82b70566 0x9340a5404f8216 0xccc0a1405582d6 0x94c10c850a80af)) (q (w 0xee01d846d04aa 0x15202cc05709b1 0xb7c0b5824f040e 0x106401d80030012) (w 0x15c0c8815f00b2 0x51426b4003855e 0x142c159814902d6 0xe001803904aa))) (q (q (w 0x261f58121084d 0x1322001c0570005 0x69429c810d036a 0x135c01c82af008a) (w 0x1560c880488077 0x52a01dc2a90075 0xec181852d041a 0x4340a081a480af)) (q (w 0x164157805680b3 0x51c00240578606 0xf0a033c057005a 0x19c02b803100b2) (w 0x1cc0314057841a 0x9bc1bd81bf039a 0x19e05a80a880b3 0x1660c8815f00b1))))))) (q (q (q (q (q (q (w 0x69c121810b04f1 0x6fc0e6806300b2 0xb420c826f06f6 0xaa41598483006e) (w 0x824001819102be 0x1064088805480b3 0xf402640558392 0x10740af816d0492)) (q (w 0x16402b805502d6 0x6d4027403d8006 0xdc154804f834a 0xc0c8803d000a) (w 0xf602c80cb0076 0x4fc15482af0991 0xf40d481b3021a 0xc051403d80b2))) (q (q (w 0x6ac027403d807a 0xf2027c2a90322 0x164065804f05ca 0x4c2001c0030076) (w 0x3cc0ce403b8352 0x13e001811e807b 0x9f40af84c100f9 0x15e1b284bc80ab)) (q (w 0x1660c682d90339 0x4f40af8069051e 0x4f402c406380ee 0x1a603782c280b3) (w 0x644108820f044e 0x64c101809f083a 0xcfc1c380eb014e 0xa3c25383ab0752)))) (q (q (q (w 0x7f41fc813d00b2 0x1660b0827d00ee 0x12ea036c0dd0831 0x142c288407588fe) (w 0x812042c163059a 0x7fa043c09f05d2 0x57c04e408982be 0x2760af828c8137)) (q (w 0x92a053c15f0185 0x57c05b40ab82be 0x2de0af80c4816b 0x31a05dc15f0181) (w 0x57c13440c182be 0x3160af821e8187 0x63a063c15f03d1 0x57c13a40cb82be))) (q (q (w 0x36e0af8248819b 0x49a06ec15f0389 0x57c16240e582be 0x3ce0af817681d7) (w 0x25a07cc15f02f5 0x57c077409782be 0x1f60af807c81df 0x33a07ec15f033d)) (q (w 0x57c07f40cf82be 0x4160af820081ff 0x34a085c15f05c1 0x57c17740d382be) (w 0x1b60af806c821b 0x860618021014d 0x3da01dc03b0a71 0xb540e340c382fa))))) (q (q (q (q (w 0x35406780a7023a 0x35625f8420819f 0x2da07bc1990091 0x30205bc35500be) (w 0x1d2087c05f0142 0xfe203ac06501da 0x1082025c3e30096 0x73402740ed80b2)) (q (w 0x28e17280a2809f 0x9c0148071001d 0x9e02583ea801f 0x192014c2e50062) (w 0x28c01481830976 0x12ec00d800e8097 0xdc073825503ca 0x28c014849f0096))) (q (q (w 0x6e14c825c801f 0x1cc1678271090d 0x30404f81ea8053 0x82025c05f06ba) (w 0x107a038c11d03da 0x39e20b80a381de 0x31c1bb810b0259 0x47e0e880f28237)) (q (w 0x1472027c04f0831 0x8740a9815d090a 0x75c0ed807e8243 0xd1c1ec407f8762) (w 0x8b404080c906ca 0x25c03f80e48193 0x78c039407f8136 0xa040b1401b8036)))) (q (q (q (w 0x86c144809081cb 0x56418d41278346 0xb7417481910992 0x644010412b85b6) (w 0x2ac0aa804e8043 0x5a2027c11d071e 0x74404b4025804a 0x45c02580488157)) (q (w 0x31c1e6808906aa 0x4be0c88090825b 0x222054c0a90529 0x75406740b7816e) (w 0x9441088128819f 0x4ce0cc81bf039a 0xff2046c08d0571 0x3941fe4139864a))) (q (q (w 0x4fe007841881cb 0x47403f837b03be 0x107421181fb082e 0x109c157827d083e) (w 0x6b40df407f854a 0x3bc20b414185da 0xd2404380ba8287 0xd5404d83c90742)) (q (w 0x17c12f82570112 0x21e06383cd04ce 0x138423a80810585 0x2f420f8423010e) (w 0x1fc20782a50177 0x2ec207407f80f2 0x5160e680648177 0x4c203fc07f084d)))))) (q (q (q (q (q (w 0x107a00dc01b024e 0x2241aa840f021e 0x107c0968416821f 0xabc087801b0832) (w 0x30200dc07f00f2 0x17e02f808906aa 0xfe203fc0070835 0x25c16081dd002a)) (q (w 0x108c0fd84170836 0x105a00ac427083a 0x109c20e84230156 0x6e156801a8157) (w 0x134160804f03f5 0x4aa027c3f90836 0x7ec26080db0422 0x284063849d083a))) (q (q (w 0x306207847b0036 0xb7417481cd025d 0x1304171808b011e 0x107400a8423082e) (w 0x31c24e809b071a 0x6c05e847b0182 0x40a00ac40f0142 0x10602280410a62)) (q (w 0x3c063849d0115 0x5420780410142 0x6c09040158036 0x79c0484041802a) (w 0xbac0898342811f 0x23c21384d100ba 0xa4c1488191035a 0x3f404582dd05d2)))) (q (q (q (w 0x105c21084c105c6 0xf3405e841f0846 0x6c063849d0142 0x11ec2078041002a) (w 0x28402f8444802b 0xb9c00d8015081e 0x560f08015081e 0x6c00a82e70841)) (q (w 0x2cc05c4015881e 0x2f4020c2950152 0x4e402ec0150036 0x1740f0825a80bf) (w 0x113c11a83f88117 0xac41f5841b0322 0x3cc20c81dd0516 0x107c20e8427023e))) (q (q (w 0xe1c12d8015017a 0x23e211801b023a 0x109c23d81df082d 0xdec09f841f083a) (w 0x502048c08f023a 0x34404a8053078a 0x21c0a6816903a2 0xf2420f841d084e)) (q (w 0xdec044834b0136 0x24409f8015023a 0x6c0478421081e 0x21e0f080538846) (w 0x103c17284b7009d 0x13e213841d00a6 0x13c20c82b30155 0xafc115404f80a6))))) (q (q (q (q (w 0x95c17480eb072e 0x4340e7820f017e 0x32c1d1809b0792 0xb4c06c809f00ee) (w 0xdec09f841d03a2 0x21c2138421023a 0x6c0278015081e 0x14e02f804f8846)) (q (w 0x13c02e82b304b5 0xa420d405f8036 0x105c062813d039a 0x84402f8423083a) (w 0xe8c1cb828f04ba 0x108403b80cb00fa 0x17412b825b00a6 0x103c00a801b009e))) (q (q (w 0x38413f81648053 0x5d411c8031066e 0x11d4040841707c6 0x108c0f0841f04ce) (w 0x4c4033404f884e 0x106423d828b040a 0xe8407c82e903aa 0x107c02783eb09c2)) (q (w 0x2f421381e104b6 0xa400a84210846 0xdcc04d83c90762 0x6c06383cd023a) (w 0x20a029c01b0116 0xf8c064806f00b2 0x2ec1598417003e 0x9042078421084e)))) (q (q (q (w 0x6c00a816700a6 0xe5c21040598052 0x6040f884c7051e 0x17410d825704b6) (w 0xe8c0148015081e 0x6c02980590196 0x8c014c033002b 0xf8a011c01b0842)) (q (w 0x5a40128093001a 0x3ec02d80ad02da 0x106407f81550422 0x109c20780010062) (w 0x2241a5811d071e 0x6c00a84210052 0x120a000c41d0046 0x24c1f1802b0016))) (q (q (w 0x2e0b68169004a 0x9ac035805105d9 0xcd405783c1073a 0xacc20b816f020e) (w 0x13410b800b083e 0x74407f815502a2 0x41fc80310832 0xe3c213840f0576)) (q (w 0xd2c04d83c9023a 0x5421080290112 0x620e80230036 0xa9c20f82a90285) (w 0x109c000813f03a2 0x8da000c41d002a 0x2e0ee813f0042 0xfac005803d0209)))))))) (q (q (q (q (q (q (w 0x1074011800109c2 0xdec2078427017a 0x6c2108029023a 0x109c05a841e8003) (w 0x2641f5808906aa 0x600a80290002 0x600082a70029 0xa82005c10f0051)) (q (w 0x2cc0588197058e 0x96c00582950152 0x400a801b017a 0x1004000c015054e) (w 0xa4409d82868017 0x1140ea841b022a 0x141f581190022 0xe420c802f0012))) (q (q (w 0x109c20f84210846 0x4741bd82af01aa 0x2c23d80cb0746 0x36154800b006a) (w 0x460bf802f0205 0x1ca006c2b30019 0x58a00ac50b0a72 0xacc12d80038006)) (q (w 0x8608080848037 0xfac02281d30211 0xe420c802f000a 0x4741bd8035083a) (w 0x10400640058016 0x8e157825b000a 0x8c00680390041 0x1600282af04b6)))) (q (q (q (w 0x860e9802f07d5 0x4a2002c2b30009 0xaa40024023809a 0x1240928194800b) (w 0x48c20c8061003a 0x5ac01c80eb0222 0x5e406181f507c6 0x1540698137029e)) (q (w 0x108406a841f006a 0x11ec00680010802 0x32002c005055e 0xaa400282af0036) (w 0x37c03d40058566 0x401c8400801b 0x105c01080968037 0x6c20c800b000a))) (q (q (w 0x108200dc41d0846 0x334230819b00f2 0x1420b841f084e 0x404005401d8832) (w 0x6c03c81208043 0x1403f8416804b 0xdec00580390832 0x9620f8025023a)) (q (w 0xa60b8813100ad 0x35a015c1670599 0xad406e83a101ea 0x73c105809f05d2) (w 0x8ec1f58191042a 0x5fc1fc804f0326 0x107c213841b0842 0x96c2078423082e))))) (q (q (q (q (w 0x33423083710766 0x4741c3809b0792 0x2c03c8031800a 0xf600d80250042) (w 0x3940b3803b0149 0x6c0bf807904b6 0x140058021004a 0x2040044025807a)) (q (w 0xf8c01c8419066e 0x2c0028417003e 0x107c0a280ee8013 0xe420c8005082e) (w 0xb0a00fc00b0036 0x9400f8039800a 0x1b2012c1e1003f 0x1408082ad00ea))) (q (q (w 0x7c005801b0586 0x3b200dc005004a 0x5fc080841b055a 0x7c012800b0036) (w 0x2e0028417081e 0x100401a80170839 0xbc20040178002 0x3c00e401b8002)) (q (w 0x404018401d8016 0x1e400e80010802 0x2600b8009002e 0x2c008c0110801) (w 0xab400440178002 0xd1c1e784c8803b 0x3c03280190682 0x100400b801d005e)))) (q (q (q (w 0x135a00cc0010016 0xd940fc81350026 0x6400d806502ce 0x10040078017003a) (w 0x782007c0010016 0x108c00780090072 0x3e00080108013 0x46005800903e6)) (q (w 0x9c000817f0801 0x240078011001a 0x6000800b0802 0xfb41f8800707e9) (w 0x10840318032800f 0x1420784170836 0x60108001054a 0x2002c01502c5))) (q (q (w 0x11c000400981c6 0x3601f80008017 0x3c2007c48b0001 0x10c00040098012) (w 0x629f80008023 0x4e21481a10875 0x26c1c6804d02a9 0xfec109823a802b)) (q (w 0x5421e8449085a 0x106408e8387001a 0x1e423d800b0002 0x70401683f2802b) (w 0x45c08e837b0012 0x5421f84430856 0x2623d80010832 0x40c00ac02d001d)))))) (q (q (q (q (w 0x46a004c009001a 0xdec016800703a6 0x2c23d811d001e 0x96c00280010832) (w 0x2c000800900f2 0x1e412d8004800f 0x45c07b8434800b 0x11ec002843f0856)) (q (w 0x420c800b000e 0x8fc13c40058012 0x4a003c3650312 0xdec20c847b0266) (w 0x1e40668461023a 0xcc00580050002 0x4e074840a8013 0x4c053809f0579))) (q (q (w 0x5404d83c909c2 0x96c00580090002 0x1b2004c03300f2 0x403c847b0016) (w 0x4c019802a8027 0x2400080050016 0x784008807904b6 0x10040dc8420800b)) (q (w 0x106a004c41f084e 0x1064006841d0046 0x4e005800f006e 0x10141f880cf0879) (w 0x660f98012802f 0x1940e6810b002d 0xd401b84190016 0xb0c00c800f0026)))) (q (q (q (w 0xabc007c015000a 0x3c2398012802f 0x108c15980088027 0x3c00280c7079a) (w 0x3a004c013002e 0x44004400f8552 0x340814009801e 0x10740e9809c801b)) (q (w 0xa9c051400f87d6 0x105c006800f03f6 0x1074000841903a6 0xa4161400d87d6) (w 0x2415280050016 0x1c12a400b855a 0x106416180e7039a 0x1415282ad0016))) (q (q (w 0x1a2003c00d0012 0x59c0c081f108ee 0x2e0028009011a 0x1241aa83cd0095) (w 0x107c19b8089018e 0x420c800b054e 0x10040028417000e 0x7540384007801a)) (q (w 0xfac00480010832 0x1c21384e10802 0x1e15980018022 0xa005c2af0001) (w 0x1c005825b0012 0x138405b40018002 0x107c00080110802 0xa8005000e))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2564974 : (runProg 5 (evenMask 217) (s2564974,get4 s2564974 0) p2564974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h7 h32 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2564974 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2299 u13 13) u61 61),(R (R Z4035 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z1107 82),Z2707,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 Z1566 63),(R Z3093 u59 59),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2051,Z3735,Z2051,Z2051⟩⟩,⟨⟨(R u7 Z316 7),(R u126 Z2363 126),(R (R Z4074 u32 32) u96 96),(R u7 Z316 7)⟩,⟨Z1248,Z2795,Z1248,Z1248⟩,⟨(R Z1795 u97 97),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z1795 u97 97),(R Z1795 u97 97)⟩,⟨Z2096,Z3800,Z2096,Z2096⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z2435,Z4136,(R u79 (R u77 Z648 77) 79)⟩,⟨(R Z1363 u59 59),(R Z2880 u55 55),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1880,Z3341,Z1880,Z1880⟩,⟨(R (R Z2195 u11 11) u59 59),Z3847,(R (R Z2195 u11 11) u59 59),(R (R Z2195 u11 11) u59 59)⟩⟩,⟨⟨Z936,(R (R Z2619 u55 55) u59 59),Z936,Z936⟩,⟨(R Z1441 u96 96),(R (R Z2960 u123 123) u125 125),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z1958,Z3620,Z1958,Z1958⟩,⟨Z2250,Z3886,Z2250,Z2250⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u77 Z2309 77),Z4044,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u82 Z1120 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1735 98),Z3113,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2055,Z3741,Z2055,Z2055⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u126 Z2369 126),Z4104,(R (R Z403 u71 71) u80 80)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u127 (R u119 Z2840 119) 127),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u98 Z1826 98),(R u63 Z3246 63),(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨(R (R Z2115 u73 73) u97 97),Z3808,(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩,⟨⟨(R u77 Z664 77),Z2459,Z4160,(R u77 Z664 77)⟩,⟨(R u75 Z1370 75),(R u119 Z2888 119),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z1901 u97 97),Z3540,(R Z1901 u97 97),(R Z1901 u97 97)⟩,⟨(R u75 Z2211 75),Z3858,(R u75 Z2211 75),(R u75 Z2211 75)⟩⟩,⟨⟨(R u18 Z983 18),Z2656,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R Z1471 u13 13) u61 61),Z2965,(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨(R u119 Z1990 119),Z3637,(R u119 Z1990 119),(R u119 Z1990 119)⟩,⟨Z2256,Z3923,Z2256,Z2256⟩⟩⟩,⟨⟨⟨Z194,Z2329,Z4054,Z194⟩,⟨(R (R Z1176 u71 71) u95 95),Z2756,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1746,(R (R Z3122 u123 123) u128 128),Z1746,Z1746⟩,⟨Z2064,Z3763,Z2064,Z2064⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u126 Z2375 126),Z4115,(R u79 (R u75 Z545 75) 79)⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2847 119) 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1837 98),(R u63 Z3272 63),(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R u98 Z2145 98),Z3826,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R u18 Z891 18),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1398,(R Z2911 u128 128),Z1398,Z1398⟩,⟨(R u34 Z1916 34),Z3575,(R u34 Z1916 34),(R u34 Z1916 34)⟩,⟨Z2229,Z3868,Z2229,Z2229⟩⟩,⟨⟨(R u82 Z1008 82),Z2681,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2994,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2019,Z3684,Z2019,Z2019⟩,⟨Z2266,Z3930,Z2266,Z2266⟩⟩⟩,⟨⟨⟨Z276,Z2356,(R (R Z4068 u32 32) u96 96),Z276⟩,⟨Z1211,(R u126 Z2787 126),Z1211,Z1211⟩,⟨Z1766,(R u126 Z3223 126),Z1766,Z1766⟩,⟨Z2076,Z3789,Z2076,Z2076⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R u63 Z2390 63),Z4128,(R u79 (R u75 Z557 75) 79)⟩,⟨(R u82 Z1329 82),(R u119 Z2855 119),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1854,Z3333,Z1854,Z1854⟩,⟨(R u98 Z2157 98),Z3837,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u82 Z910 82),Z2499,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1414,(R (R Z2933 u59 59) u61 61),Z1414,Z1414⟩,⟨(R u98 Z1937 98),Z3594,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨Z2239,Z3882,Z2239,Z2239⟩⟩,⟨⟨Z1039,(R Z2696 u114 114),Z1039,Z1039⟩,⟨(R u126 Z1535 126),(R u126 Z3004 126),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2039,Z3721,Z2039,Z2039⟩,⟨Z2273,(R (R Z3946 u32 32) u96 96),Z2273,Z2273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2300 u13 13) u61 61),Z4039,(R u65 Z24 65)⟩,⟨(R u82 Z1109 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u63 Z1568 63),(R Z3094 u59 59),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2052,Z3737,Z2052,Z2052⟩⟩,⟨⟨(R u7 Z319 7),(R u126 Z2365 126),(R (R Z4075 u32 32) u96 96),(R u7 Z319 7)⟩,⟨Z1251,(R Z2802 u114 114),Z1251,Z1251⟩,⟨(R Z1796 u97 97),(R (R u126 Z3229 126) u128 128),(R Z1796 u97 97),(R Z1796 u97 97)⟩,⟨Z2102,Z3803,Z2102,Z2102⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),Z2453,Z4139,(R u79 (R u77 Z658 77) 79)⟩,⟨(R (R Z1364 u11 11) u59 59),(R Z2881 u55 55),(R (R Z1364 u11 11) u59 59),(R (R Z1364 u11 11) u59 59)⟩,⟨Z1882,Z3495,Z1882,Z1882⟩,⟨(R (R Z2196 u11 11) u59 59),Z3848,(R (R Z2196 u11 11) u59 59),(R (R Z2196 u11 11) u59 59)⟩⟩,⟨⟨Z948,(R (R Z2620 u55 55) u59 59),Z948,Z948⟩,⟨Z1447,(R (R Z2961 u123 123) u125 125),Z1447,Z1447⟩,⟨(R u7 Z1971 7),Z3632,(R u7 Z1971 7),(R u7 Z1971 7)⟩,⟨Z2252,(R (R Z3903 u32 32) u96 96),Z2252,Z2252⟩⟩⟩,⟨⟨⟨Z172,(R u77 Z2311 77),Z4046,Z172⟩,⟨Z1126,(R u119 Z2727 119),Z1126,Z1126⟩,⟨(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2056,Z3756,Z2056,Z2056⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z2370,Z4105,(R (R Z404 u71 71) u80 80)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u127 (R u119 Z2841 119) 127),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u98 Z1827 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R (R Z2116 u73 73) u97 97),Z3809,(R (R Z2116 u73 73) u97 97),(R (R Z2116 u73 73) u97 97)⟩⟩,⟨⟨Z788,Z2460,Z788,Z788⟩,⟨(R u75 Z1375 75),(R u119 Z2889 119),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z1903 u97 97),Z3543,(R Z1903 u97 97),(R Z1903 u97 97)⟩,⟨(R (R Z2217 u111 111) u123 123),Z3860,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨(R u18 Z985 18),(R Z2670 u50 50),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1473 u13 13) u61 61),Z2969,(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨(R (R Z2006 u71 71) u111 111),Z3639,(R (R Z2006 u71 71) u111 111),(R (R Z2006 u71 71) u111 111)⟩,⟨Z2257,(R (R Z3925 u32 32) u96 96),Z2257,Z2257⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z2333,Z4056,(R u77 (R u65 Z225 65) 77)⟩,⟨Z1182,Z2757,Z1182,Z1182⟩,⟨Z1752,(R Z3123 u128 128),Z1752,Z1752⟩,⟨Z2065,Z3764,Z2065,Z2065⟩⟩,⟨⟨(R u75 Z548 75),Z2377,Z4122,(R u75 Z548 75)⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2849 119) 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1839 98),Z3317,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R u98 Z2148 98),Z3829,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1403,Z2912,Z1403,Z1403⟩,⟨(R u34 Z1922 34),Z3577,(R u34 Z1922 34),(R u34 Z1922 34)⟩,⟨Z2230,Z3875,Z2230,Z2230⟩⟩,⟨⟨(R u82 Z1011 82),Z2690,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1500,(R u126 Z2997 126),Z1500,Z1500⟩,⟨Z2020,Z3686,Z2020,Z2020⟩,⟨Z2267,Z3931,Z2267,Z2267⟩⟩⟩,⟨⟨⟨Z277,Z2357,(R (R Z4069 u32 32) u96 96),Z277⟩,⟨Z1224,(R u126 Z2788 126),Z1224,Z1224⟩,⟨Z1777,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1777,Z1777⟩,⟨Z2077,Z3791,Z2077,Z2077⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R u63 Z2394 63),Z4129,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u82 Z1332 82),Z2859,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1860,Z3335,Z1860,Z1860⟩,⟨(R u98 Z2160 98),Z3839,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1424,(R (R Z2934 u59 59) u61 61),Z1424,Z1424⟩,⟨(R u98 Z1942 98),Z3595,(R u98 Z1942 98),(R u98 Z1942 98)⟩,⟨Z2240,Z3883,Z2240,Z2240⟩⟩,⟨⟨Z1052,(R Z2697 u114 114),Z1052,Z1052⟩,⟨(R u126 Z1545 126),(R Z3015 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2042,Z3722,Z2042,Z2042⟩,⟨Z2275,Z3959,Z2275,Z2275⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R Z2302 u13 13) u61 61),Z4040,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u82 Z1113 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u63 Z1571 63),(R Z3096 u59 59),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2053,Z3738,Z2053,Z2053⟩⟩,⟨⟨(R u7 Z363 7),(R u126 Z2367 126),(R (R Z4076 u32 32) u96 96),(R u7 Z363 7)⟩,⟨Z1265,(R u127 (R u119 Z2834 119) 127),Z1265,Z1265⟩,⟨Z1799,(R u63 Z3235 63),Z1799,Z1799⟩,⟨(R (R Z2112 u73 73) u97 97),Z3805,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩,⟨⟨(R u79 (R u77 Z659 77) 79),Z2456,Z4153,(R u79 (R u77 Z659 77) 79)⟩,⟨(R (R Z1366 u11 11) u59 59),(R Z2884 u55 55),(R (R Z1366 u11 11) u59 59),(R (R Z1366 u11 11) u59 59)⟩,⟨Z1893,Z3496,Z1893,Z1893⟩,⟨(R u75 Z2200 75),Z3849,(R u75 Z2200 75),(R u75 Z2200 75)⟩⟩,⟨⟨(R Z966 u81 81),Z2647,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1469 u61 61),(R Z2962 u123 123),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z1979 u55 55),Z3633,(R Z1979 u55 55),(R Z1979 u55 55)⟩,⟨Z2254,Z3908,Z2254,Z2254⟩⟩⟩,⟨⟨⟨Z184,(R u77 Z2320 77),Z4048,Z184⟩,⟨Z1129,(R Z2751 u125 125),Z1129,Z1129⟩,⟨(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2057,Z3758,Z2057,Z2057⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R u126 Z2371 126),Z4112,(R u79 (R u75 Z543 75) 79)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u127 (R u119 Z2843 119) 127),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u98 Z1828 98),(R u63 Z3269 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R u34 Z2125 34),Z3813,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z790,Z2472,Z790,Z790⟩,⟨(R (R Z1389 u95 95) u123 123),(R u119 Z2891 119),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1905,Z3572,Z1905,Z1905⟩,⟨Z2223,Z3861,Z2223,Z2223⟩⟩,⟨⟨(R u82 Z997 82),(R Z2673 u50 50),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1478,(R (R Z2990 u50 50) u62 62),Z1478,Z1478⟩,⟨Z2011,Z3682,Z2011,Z2011⟩,⟨Z2261,Z3928,Z2261,Z2261⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z2338,Z4063,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1186,(R (R Z2778 u50 50) u62 62),Z1186,Z1186⟩,⟨Z1754,(R u126 Z3220 126),Z1754,Z1754⟩,⟨Z2067,Z3786,Z2067,Z2067⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),(R u63 Z2385 63),Z4124,(R u79 (R u75 Z555 75) 79)⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2850 119) 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1840 98),Z3327,(R u98 Z1840 98),(R u98 Z1840 98)⟩,⟨(R u98 Z2151 98),Z3830,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u82 Z906 82),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1404,Z2922,Z1404,Z1404⟩,⟨(R u98 Z1932 98),Z3579,(R u98 Z1932 98),(R u98 Z1932 98)⟩,⟨Z2233,Z3880,Z2233,Z2233⟩⟩,⟨⟨Z1023,Z2691,Z1023,Z1023⟩,⟨Z1508,(R u126 Z2998 126),Z1508,Z1508⟩,⟨Z2021,Z3718,Z2021,Z2021⟩,⟨Z2268,Z3934,Z2268,Z2268⟩⟩⟩,⟨⟨⟨(R u7 Z303 7),(R u126 Z2358 126),(R (R Z4070 u32 32) u96 96),(R u7 Z303 7)⟩,⟨Z1227,(R u126 Z2793 126),Z1227,Z1227⟩,⟨Z1780,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1780,Z1780⟩,⟨Z2080,Z3794,Z2080,Z2080⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R u63 Z2396 63),Z4131,(R u79 (R u77 Z646 77) 79)⟩,⟨Z1341,Z2870,Z1341,Z1341⟩,⟨Z1866,Z3337,Z1866,Z1866⟩,⟨(R Z2191 u59 59),Z3840,(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩,⟨⟨Z926,(R (R Z2615 u55 55) u59 59),Z926,Z926⟩,⟨Z1429,(R (R Z2938 u59 59) u61 61),Z1429,Z1429⟩,⟨(R u98 Z1943 98),Z3596,(R u98 Z1943 98),(R u98 Z1943 98)⟩,⟨Z2242,Z3884,Z2242,Z2242⟩⟩,⟨⟨(R Z1072 u81 81),Z2700,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u126 Z1546 126),Z3071,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2045,Z3724,Z2045,Z2045⟩,⟨Z2276,(R (R Z4019 u32 32) u96 96),Z2276,Z2276⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2307,Z4041,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1119 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3111,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2054,Z3739,Z2054,Z2054⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z2368,(R (R Z4077 u32 32) u96 96),(R (R Z401 u71 71) u80 80)⟩,⟨Z1274,(R u127 (R u119 Z2837 119) 127),Z1274,Z1274⟩,⟨(R u34 Z1802 34),(R u63 Z3236 63),(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨(R (R Z2114 u73 73) u97 97),Z3806,(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩,⟨⟨(R u79 (R u77 Z660 77) 79),Z2458,Z4156,(R u79 (R u77 Z660 77) 79)⟩,⟨(R (R Z1367 u11 11) u59 59),(R u119 Z2886 119),(R (R Z1367 u11 11) u59 59),(R (R Z1367 u11 11) u59 59)⟩,⟨Z1894,Z3539,Z1894,Z1894⟩,⟨(R u75 Z2205 75),Z3854,(R u75 Z2205 75),(R u75 Z2205 75)⟩⟩,⟨⟨(R u18 Z974 18),Z2652,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1470 u13 13) u61 61),(R (R Z2964 u123 123) u125 125),(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨(R u119 Z1987 119),Z3635,(R u119 Z1987 119),(R u119 Z1987 119)⟩,⟨Z2255,Z3916,Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z2323 u111 111) u125 125),(R (R Z4050 u32 32) u96 96),(R Z191 u66 66)⟩,⟨(R Z1151 u55 55),Z2753,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3120 u123 123) u128 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2060,Z3762,Z2060,Z2060⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u126 Z2374 126),Z4114,(R u79 (R u75 Z544 75) 79)⟩,⟨(R u18 Z1303 18),(R u127 (R u119 Z2846 119) 127),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1836 98),(R u63 Z3270 63),(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R u34 Z2134 34),Z3823,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨Z792,(R (R Z2482 u111 111) u128 128),Z792,Z792⟩,⟨Z1394,(R u119 Z2892 119),Z1394,Z1394⟩,⟨(R u34 Z1911 34),Z3574,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨Z2228,Z3866,Z2228,Z2228⟩⟩,⟨⟨(R u82 Z1007 82),Z2678,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u77 Z1479 77),(R u126 Z2992 126),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2016,Z3683,Z2016,Z2016⟩,⟨Z2262,Z3929,Z2262,Z2262⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z2342,(R (R Z4067 u32 32) u96 96),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1192,(R u126 Z2781 126),Z1192,Z1192⟩,⟨Z1763,(R u126 Z3222 126),Z1763,Z1763⟩,⟨Z2070,Z3787,Z2070,Z2070⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R u63 Z2388 63),Z4127,(R u79 (R u75 Z556 75) 79)⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2852 119) 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1852,Z3328,Z1852,Z1852⟩,⟨(R u98 Z2154 98),Z3835,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R u82 Z907 82),Z2488,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1410,Z2932,Z1410,Z1410⟩,⟨(R u98 Z1936 98),Z3589,(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨Z2235,Z3881,Z2235,Z2235⟩⟩,⟨⟨Z1038,Z2693,Z1038,Z1038⟩,⟨(R u126 Z1533 126),(R u126 Z3003 126),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2028,Z3719,Z2028,Z2028⟩,⟨Z2270,Z3938,Z2270,Z2270⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),(R u126 Z2361 126),(R (R Z4073 u32 32) u96 96),(R u7 Z310 7)⟩,⟨Z1235,(R u126 Z2794 126),Z1235,Z1235⟩,⟨Z1789,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1789,Z1789⟩,⟨Z2093,Z3799,Z2093,Z2093⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u63 Z2399 63),Z4135,(R u79 (R u77 Z647 77) 79)⟩,⟨Z1343,Z2872,Z1343,Z1343⟩,⟨Z1867,Z3339,Z1867,Z1867⟩,⟨(R (R Z2193 u11 11) u59 59),Z3841,(R (R Z2193 u11 11) u59 59),(R (R Z2193 u11 11) u59 59)⟩⟩,⟨⟨Z935,(R (R Z2616 u55 55) u59 59),Z935,Z935⟩,⟨Z1430,(R (R Z2959 u123 123) u125 125),Z1430,Z1430⟩,⟨(R u98 Z1948 98),Z3613,(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨Z2243,Z3885,Z2243,Z2243⟩⟩,⟨⟨(R u18 Z1089 18),Z2706,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R Z1547 u96 96),(R Z3092 u59 59),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2046,Z3733,Z2046,Z2046⟩,⟨(R Z2297 u61 61),Z4032,(R Z2297 u61 61),(R Z2297 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2564974 ok2564974)
