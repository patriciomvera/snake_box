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
private def s2067472 : Store4 := (node (node (node (node (node (lf 548871) (lf 1597507) (lf 136905574121688) (lf 16912449637)) (node (lf 6789122479188201341064) (lf 62128917192781) (lf 85771570872336) (lf 6789122479188201341064)) (node (lf 1400875) (lf 139103053717661) (lf 786467) (lf 1400875)) (node (lf 30239925518358) (lf 1941613) (lf 1597530) (lf 30239925518358))) (node (node (lf 11208302727) (lf 1745097) (lf 3187075) (lf 138555109113976)) (node (lf 12550627475) (lf 7852499029) (lf 138548129792016) (lf 12550627475)) (node (lf 3288719399) (lf 106994141370980030466244642) (lf 15369355310) (lf 3288719399)) (node (lf 94300641405253634983526424) (lf 1135039063399366860) (lf 16913031292) (lf 94300641405253634983526424))) (node (node (lf 5436088337) (lf 7047094345) (lf 3277117) (lf 5436088337)) (node (lf 53330676293661) (lf 47834259308566) (lf 10940022812) (lf 53330676293661)) (node (lf 62126769446929) (lf 57181517660198) (lf 138550679928886) (lf 62126769446929)) (node (lf 102816283967642) (lf 63779392733234) (lf 15435874390) (lf 102816283967642))) (node (node (lf 47830433718279) (lf 7315529805) (lf 3342691) (lf 47830433718279)) (node (lf 1400995) (lf 51133398212635) (lf 136349911810076) (lf 1400995)) (node (lf 133603213598867) (lf 136905372803303) (lf 13087801408) (lf 133603213598867)) (node (lf 138551150198940) (lf 112434676543674628493180980) (lf 1876064) (lf 138551150198940)))) (node (node (node (lf 1335431) (lf 811075) (lf 2072701) (lf 133056342933606)) (node (lf 1269787) (lf 132505178579089) (lf 105562780467216) (lf 1269787)) (node (lf 58827831894059) (lf 53332555800657) (lf 15704342563) (lf 58827831894059)) (node (lf 100617260679318) (lf 68727060930637) (lf 1876163) (lf 100617260679318))) (node (node (lf 1138699) (lf 1026937276964864194) (lf 3350935) (lf 1138699)) (node (lf 6936696433977169445004) (lf 14832836821) (lf 10201096216) (lf 6936696433977169445004)) (node (lf 96768768688294) (lf 8929278099347788546210) (lf 13087719478) (lf 96768768688294)) (node (lf 136902151184537) (lf 62129655578672) (lf 827470) (lf 136902151184537))) (node (node (lf 3422773267) (lf 14564335817) (lf 3293509) (lf 3422773267)) (node (lf 10805813401) (lf 53332287348809) (lf 10469531676) (lf 10805813401)) (node (lf 132504104607889) (lf 127558852821190) (lf 12482887738) (lf 132504104607889)) (node (lf 35738222026781) (lf 134156727894226) (lf 16643981398) (lf 35738222026781))) (node (node (lf 10256632912558071889926) (lf 15906480331) (lf 3244397) (lf 10256632912558071889926)) (node (lf 1867938) (lf 50583642390554) (lf 12215148598) (lf 1867938)) (node (lf 3825639475) (lf 1117020816129425608) (lf 12885688384) (lf 3825639475)) (node (lf 35738222010401) (lf 139104933028053) (lf 16643981408) (lf 35738222010401)))) (node (node (node (lf 1597579) (lf 1859779) (lf 68726725247036) (lf 133056611369066)) (node (lf 50031738724379) (lf 50033618231379) (lf 9664380944) (lf 50031738724379)) (node (lf 129205167022219) (lf 53332488683600) (lf 16241279011) (lf 129205167022219)) (node (lf 35737953558569) (lf 110016824868412175078228012) (lf 15705071722) (lf 35737953558569))) (node (node (lf 11476885643) (lf 56630687948871) (lf 3178789) (lf 11476885643)) (node (lf 1319067) (lf 14832803989) (lf 10201284632) (lf 1319067)) (node (lf 35737416622125) (lf 893029) (lf 12214599734) (lf 35737416622125)) (node (lf 32989308665882) (lf 132507057856689) (lf 16107044942) (lf 32989308665882))) (node (node (lf 10403111059) (lf 50033081294923) (lf 3342667) (lf 10403111059)) (node (lf 12953329809) (lf 66526426882073) (lf 10469720092) (lf 12953329809)) (node (lf 63225610018867) (lf 1908841) (lf 15369453626) (lf 63225610018867)) (node (lf 68723839311917) (lf 2007157) (lf 1876058) (lf 68723839311917))) (node (node (lf 100615582834823) (lf 5436465227) (lf 3285391) (lf 100615582834823)) (node (lf 30239724199943) (lf 53332555817037) (lf 548899) (lf 30239724199943)) (node (lf 7852236853) (lf 59380809351210) (lf 131954281152576) (lf 7852236853)) (node (lf 35738154893344) (lf 1135043461982748884) (lf 15704342629) (lf 35738154893344)))) (node (node (node (lf 1105927) (lf 1646787) (lf 139104597409980) (lf 136355548954736)) (node (lf 10537361555) (lf 63228026183699) (lf 128652524994576) (lf 10537361555)) (node (lf 7315365933) (lf 1859683) (lf 16912449571) (lf 7315365933)) (node (lf 66524279136281) (lf 139104127639757) (lf 16241942642) (lf 66524279136281))) (node (node (lf 112710479126669) (lf 109964519030918) (lf 3309861) (lf 112710479126669)) (node (lf 35736342732825) (lf 48934106488855) (lf 131951596797976) (lf 35736342732825)) (node (lf 62126769446959) (lf 1941733) (lf 128655075131446) (lf 62126769446959)) (node (lf 103916399648923) (lf 132506722107568) (lf 737366) (lf 103916399648923))) (node (node (lf 117108525703317) (lf 99740291233316286277107722) (lf 3318163) (lf 117108525703317)) (node (lf 352291) (lf 136903761928345) (lf 126454307012636) (lf 352291)) (node (lf 63225610002451) (lf 66528037642281) (lf 133053390143546) (lf 63225610002451)) (node (lf 139101174472891) (lf 68727329415221) (lf 16241279066) (lf 139101174472891))) (node (node (lf 31338296188951) (lf 53331750412365) (lf 3252619) (lf 31338296188951)) (node (lf 819750800901554310) (lf 68725987057749) (lf 704547) (lf 819750800901554310)) (node (lf 31339772698647) (lf 129758144512202) (lf 1597518) (lf 31339772698647)) (node (lf 106115490054320) (lf 66528238960728) (lf 16241279077) (lf 106115490054320))))) (node (node (node (node (lf 548875) (lf 581699) (lf 136905574121656) (lf 16913309820)) (node (lf 7969714099905612644488) (lf 53331750395921) (lf 10939924496) (lf 7969714099905612644488)) (node (lf 32438747504683) (lf 139103053652125) (lf 1335392) (lf 32438747504683)) (node (lf 101167352135846) (lf 68727060930667) (lf 786499) (lf 101167352135846))) (node (node (lf 11208417415) (lf 1876169) (lf 3227907) (lf 11208417415)) (node (lf 12550627467) (lf 7852433429) (lf 85772107743256) (lf 12550627467)) (node (lf 3154468903) (lf 133606435250403) (lf 131953073193006) (lf 3154468903)) (node (lf 106115288719513) (lf 1974385) (lf 704590) (lf 106115288719513))) (node (node (lf 936836693155217544) (lf 14027399367) (lf 3350935) (lf 936836693155217544)) (node (lf 53328528744465) (lf 1777753) (lf 100066027552796) (lf 53328528744465)) (node (lf 106114751783057) (lf 57181517430822) (lf 105565599039546) (lf 106114751783057)) (node (lf 1548349) (lf 63779392602162) (lf 15704342614) (lf 1548349))) (node (node (lf 47832447000599) (lf 7315628109) (lf 3211625) (lf 47832447000599)) (node (lf 1466531) (lf 50033349713947) (lf 138548935098396) (lf 1466531)) (node (lf 837769598262853778) (lf 132506789404873) (lf 12885540928) (lf 837769598262853778)) (node (lf 138551351550108) (lf 112434676557187076642734132) (lf 15435874400) (lf 138551351550108)))) (node (node (node (lf 1597575) (lf 1630403) (lf 68727329366077) (lf 136354877866086)) (node (lf 32437539397651) (lf 132505178546321) (lf 9664225296) (lf 32437539397651)) (node (lf 58827026554891) (lf 53332555800609) (lf 15704809578) (lf 58827026554891)) (node (lf 1515577) (lf 68727060930605) (lf 15435874371) (lf 1515577))) (node (node (lf 1812045835) (lf 1630279) (lf 3244301) (lf 1812045835)) (node (lf 8117414157133615939732) (lf 16443449557) (lf 13087473688) (lf 8117414157133615939732)) (node (lf 11812593834) (lf 1876069) (lf 12214452278) (lf 11812593834)) (node (lf 1531963) (lf 62129655382064) (lf 1876046) (lf 1531963))) (node (node (lf 5570256915) (lf 15638077641) (lf 3342661) (lf 5570256915)) (node (lf 12953329821) (lf 66526963769431) (lf 13087506460) (lf 12953329821)) (node (lf 131953275027600) (lf 127558852821158) (lf 12482986042) (lf 131953275027600)) (node (lf 68723839311931) (lf 134156727894194) (lf 16912449622) (lf 68723839311931))) (node (node (lf 10268893331) (lf 14832771277) (lf 3260781) (lf 10268893331)) (node (lf 1368103) (lf 50033282596890) (lf 12482723875) (lf 1368103)) (node (lf 7852171315) (lf 1117024664621449416) (lf 15369502784) (lf 7852171315)) (node (lf 35738221944865) (lf 1135043461982863588) (lf 16912449632) (lf 35738221944865)))) (node (node (node (lf 1335443) (lf 598083) (lf 139104664527069) (lf 136355146301546)) (node (lf 50031738707987) (lf 63228026200147) (lf 9664413712) (lf 50031738707987)) (node (lf 837765199679471754) (lf 53332488683552) (lf 16241680498) (lf 837765199679471754)) (node (lf 35737953558553) (lf 110016824881924623227781164) (lf 16107044931) (lf 35737953558553))) (node (node (lf 13624500363) (lf 47834057990151) (lf 3195173) (lf 13624500363)) (node (lf 1319063) (lf 16443416725) (lf 10201333784) (lf 1319063)) (node (lf 35737416622121) (lf 958565) (lf 12214640694) (lf 35737416622121)) (node (lf 32989308600346) (lf 132506990739664) (lf 16241279054) (lf 32989308600346))) (node (node (lf 12013723795) (lf 58829979639883) (lf 3162451) (lf 12013723795)) (node (lf 106113677893785) (lf 66526963769417) (lf 10469769244) (lf 106113677893785)) (node (lf 63225878454323) (lf 66528037642343) (lf 126456320278586) (lf 63225878454323)) (node (lf 68723839311901) (lf 68727597867123) (lf 15435874394) (lf 68723839311901))) (node (node (lf 12282159251) (lf 5436465223) (lf 3277173) (lf 12282159251)) (node (lf 56628540203047) (lf 68725987057755) (lf 1597603) (lf 56628540203047)) (node (lf 1499191) (lf 59380809154602) (lf 136352327729216) (lf 1499191)) (node (lf 35738154827808) (lf 2039929) (lf 15705350250) (lf 35738154827808)))) (node (node (node (lf 188423) (lf 1679555) (lf 139104597278908) (lf 138554572243056)) (node (lf 10537361547) (lf 102158438002440724053245970) (lf 131951059927056) (lf 10537361547)) (node (lf 1433647) (lf 63229100089443) (lf 16912769148) (lf 1433647)) (node (lf 66524816023605) (lf 139104396091597) (lf 16643981379) (lf 66524816023605))) (node (node (lf 5301985297) (lf 1646665) (lf 3326245) (lf 5301985297)) (node (lf 53328528777241) (lf 48384350765126) (lf 136349643374616) (lf 53328528777241)) (node (lf 62125695688721) (lf 2007269) (lf 131953610063926) (lf 62125695688721)) (node (lf 103366643826858) (lf 1990771) (lf 786518) (lf 103366643826858))) (node (node (lf 116558702747794) (lf 112163810721930) (lf 3228003) (lf 116558702747794)) (node (lf 417827) (lf 136354006204616) (lf 128653330300956) (lf 417827)) (node (lf 92487031319405306755432466) (lf 108807456308923179341512744) (lf 136351925076026) (lf 92487031319405306755432466)) (node (lf 139100906021021) (lf 68727597867093) (lf 16643981402) (lf 139100906021021))) (node (node (lf 48930482233367) (lf 53331750412361) (lf 3187075) (lf 48930482233367)) (node (lf 3825541159) (lf 68725987057741) (lf 1335382) (lf 3825541159)) (node (lf 30790016974886) (lf 129758144512170) (lf 704579) (lf 30790016974886)) (node (lf 106115490054304) (lf 66528238960696) (lf 16242221170) (lf 106115490054304))))) (node (node (node (node (lf 9518817198302440800262) (lf 614467) (lf 136905573990584) (lf 128658296356966)) (node (lf 7969822190145161576596) (lf 62128917192777) (lf 95667175669776) (lf 7969822190145161576596)) (node (lf 58827026571307) (lf 138553297895628) (lf 15435874339) (lf 58827026571307)) (node (lf 101167352135830) (lf 62129722712141) (lf 1597536) (lf 101167352135830))) (node (node (lf 13356032135) (lf 1876173) (lf 3293443) (lf 13356032135)) (node (lf 3394471143134332141588) (lf 14564368595) (lf 10939990040) (lf 3394471143134332141588)) (node (lf 26391433527334) (lf 8634112179769926238370) (lf 102266795671606) (lf 26391433527334)) (node (lf 136902151184567) (lf 62129454063665) (lf 737358) (lf 136902151184567))) (node (node (lf 1812127763) (lf 14564270279) (lf 3178821) (lf 1812127763)) (node (lf 53330676293657) (lf 53332287348821) (lf 102265050841116) (lf 53330676293657)) (node (lf 132504104607919) (lf 56631426072614) (lf 12482797626) (lf 132504104607919)) (node (lf 35738222026805) (lf 63228495937586) (lf 16107044950) (lf 35738222026805))) (node (node (lf 47832446984211) (lf 3984911095072614334476) (lf 3309929) (lf 47832446984211)) (node (lf 1859747) (lf 50583642456138) (lf 11678277678) (lf 1859747)) (node (lf 1089971177395601554) (lf 136904835915977) (lf 12885606464) (lf 1089971177395601554)) (node (lf 1581121) (lf 139104933028083) (lf 15704342624) (lf 1581121)))) (node (node (node (lf 1204363) (lf 1663171) (lf 68727262249052) (lf 138553901154406)) (node (lf 32437539397643) (lf 114912656949392) (lf 13087408144) (lf 32437539397643)) (node (lf 102816082649227) (lf 53332555735073) (lf 16107044899) (lf 102816082649227)) (node (lf 35737953558581) (lf 110016824881924623630630956) (lf 15436636262) (lf 35737953558581))) (node (node (lf 221195) (lf 47834058006599) (lf 3162391) (lf 221195)) (node (lf 8117414157133615939724) (lf 14564368533) (lf 10201186328) (lf 8117414157133615939724)) (node (lf 11745444006) (lf 827491) (lf 12214517814) (lf 11745444006)) (node (lf 33539064487979) (lf 62129386946608) (lf 15435874382) (lf 33539064487979))) (node (node (lf 10403094675) (lf 15638143177) (lf 3162439) (lf 10403094675)) (node (lf 10805780625) (lf 53332287348761) (lf 10469621788) (lf 10805780625)) (node (lf 1466419) (lf 127558852591782) (lf 12483035194) (lf 1466419)) (node (lf 68723570860061) (lf 134156727763122) (lf 786522) (lf 68723570860061))) (node (node (lf 10268893319) (lf 15906513101) (lf 3309933) (lf 10268893319)) (node (lf 30239724216359) (lf 1810525) (lf 12483584058) (lf 30239724216359)) (node (lf 3825639445) (lf 1925227) (lf 126456722931776) (lf 3825639445)) (node (lf 35737953509409) (lf 1117027414004498644) (lf 15435874405) (lf 35737953509409)))) (node (node (node (lf 1597587) (lf 630851) (lf 139104664527037) (lf 138554169589866)) (node (lf 50031738707979) (lf 63228026216531) (lf 9664462864) (lf 50031738707979)) (node (lf 1053937981793255562) (lf 53332488618016) (lf 16643981347) (lf 1053937981793255562)) (node (lf 66524816023607) (lf 139104396091627) (lf 16107724912) (lf 66524816023607))) (node (node (lf 9887652997286160605194) (lf 56630151012359) (lf 3227941) (lf 9887652997286160605194)) (node (lf 10738679958) (lf 48934106587207) (lf 15369175064) (lf 10738679958)) (node (lf 62125695688745) (lf 1876195) (lf 15369420854) (lf 62125695688745)) (node (lf 32438948806682) (lf 132506990739632) (lf 16643981390) (lf 32438948806682))) (node (node (lf 12013756563) (lf 50033081278475) (lf 3293523) (lf 12013756563)) (node (lf 106113677861009) (lf 66526963769369) (lf 10469810204) (lf 106113677861009)) (node (lf 32439284424723) (lf 66527500754985) (lf 128655343566906) (lf 32439284424723)) (node (lf 95509714830349899516968988) (lf 66528306159701) (lf 15704342618) (lf 95509714830349899516968988))) (node (node (lf 12282159239) (lf 43985767317574) (lf 3309941) (lf 12282159239)) (node (lf 127005875364007) (lf 53332555816989) (lf 639011) (lf 127005875364007)) (node (lf 31339772796967) (lf 58830449360938) (lf 138551351017536) (lf 31339772796967)) (node (lf 35737886392352) (lf 66528306077753) (lf 16107044965) (lf 35737886392352)))) (node (node (node (lf 581639) (lf 1745091) (lf 139104060407996) (lf 136355683172466)) (node (lf 12550643867) (lf 102158438020455122562727954) (lf 133050571571216) (lf 12550643867)) (node (lf 26941189349415) (lf 106993846205060452603936802) (lf 105564793733166) (lf 26941189349415)) (node (lf 66524816023593) (lf 1080994218402152652) (lf 16644595832) (lf 66524816023593))) (node (node (lf 5301985291) (lf 7047028807) (lf 3309875) (lf 5301985291)) (node (lf 35736342732817) (lf 48384350765078) (lf 138548666662936) (lf 35736342732817)) (node (lf 35737416605713) (lf 1892455) (lf 133053121708086) (lf 35737416605713)) (node (lf 103366643826842) (lf 64329148424243) (lf 827478) (lf 103366643826842))) (node (node (lf 1237015) (lf 1679437) (lf 3260771) (lf 1237015)) (node (lf 811043) (lf 119311240331416) (lf 131951865233436) (lf 811043)) (node (lf 102816619585683) (lf 108807751456828358694338600) (lf 138550948364346) (lf 102816619585683)) (node (lf 139101174472861) (lf 68727597867061) (lf 16912449626) (lf 139101174472861))) (node (node (lf 48932092911641) (lf 62128917192783) (lf 3219847) (lf 48932092911641)) (node (lf 7046832169) (lf 68725987057693) (lf 737315) (lf 7046832169)) (node (lf 30790016974870) (lf 129758144315562) (lf 1597526) (lf 30790016974870)) (node (lf 106115489988768) (lf 66528238829624) (lf 16643981413) (lf 106115489988768))))) (node (node (node (node (lf 1204359) (lf 680003) (lf 136904768684216) (lf 131956831289446)) (node (lf 7969822190145161576584) (lf 62128917192721) (lf 102264245534736) (lf 7969822190145161576584)) (node (lf 32438747488267) (lf 121510263619740) (lf 15436374118) (lf 32438747488267)) (node (lf 101167352037526) (lf 68726792478797) (lf 827459) (lf 101167352037526))) (node (node (lf 110511187435657) (lf 1876181) (lf 3326211) (lf 110511187435657)) (node (lf 121506572230805) (lf 16443416787) (lf 102264782405656) (lf 121506572230805)) (node (lf 97318524510375) (lf 8929260084949279064226) (lf 12214362166) (lf 97318524510375)) (node (lf 136901614297241) (lf 62129655578704) (lf 786510) (lf 136901614297241))) (node (node (lf 5570224147) (lf 15638012103) (lf 3227973) (lf 5570224147)) (node (lf 53330676293649) (lf 48934106603545) (lf 105563585773596) (lf 53330676293649)) (node (lf 132503030849681) (lf 128108608643239) (lf 13087752250) (lf 132503030849681)) (node (lf 35738222026797) (lf 134706483716275) (lf 16241279062) (lf 35738222026797))) (node (node (lf 47832446984199) (lf 14832738507) (lf 3342697) (lf 47832446984199)) (node (lf 10773348927599370633250) (lf 50583642456090) (lf 12214255651) (lf 10773348927599370633250)) (node (lf 1089973376418857106) (lf 136905372803273) (lf 12885639232) (lf 1089973376418857106)) (node (lf 35738222010417) (lf 136905641320661) (lf 16241279072) (lf 35738222010417)))) (node (node (node (lf 1335435) (lf 1728707) (lf 68727262117948) (lf 131957099724906)) (node (lf 50029725442059) (lf 1728595) (lf 9664315408) (lf 50029725442059)) (node (lf 129205167055019) (lf 53332287299617) (lf 16107462768) (lf 129205167055019)) (node (lf 66524279136309) (lf 110016382146554406048989228) (lf 15704342595) (lf 66524279136309))) (node (node (lf 614411) (lf 56630687899719) (lf 3244315) (lf 614411)) (node (lf 8117414157133615890572) (lf 16443482325) (lf 10201251864) (lf 8117414157133615890572)) (node (lf 1450033) (lf 860261) (lf 12214550582) (lf 1450033)) (node (lf 32989308665898) (lf 132507057856721) (lf 15704342606) (lf 32989308665898))) (node (node (lf 12013707411) (lf 1663051) (lf 3162443) (lf 12013707411)) (node (lf 12953329817) (lf 48934106505241) (lf 10469687324) (lf 12953329817)) (node (lf 32439284441139) (lf 127008761233574) (lf 12483076154) (lf 32439284441139)) (node (lf 68723839311925) (lf 133605831098546) (lf 827482) (lf 68723839311925))) (node (node (lf 12282175639) (lf 15906611405) (lf 3342701) (lf 12282175639)) (node (lf 56628540153895) (lf 53332555817045) (lf 12886237248) (lf 56628540153895)) (node (lf 7852204085) (lf 59380809351242) (lf 128655746220096) (lf 7852204085)) (node (lf 35738154893360) (lf 1135041812513980628) (lf 15436914790) (lf 35738154893360)))) (node (node (node (lf 873787397950750854) (lf 11953940565911115726914) (lf 139104597410012) (lf 133057014022256)) (node (lf 10404224881745549475850) (lf 50033618214931) (lf 15369109520) (lf 10404224881745549475850)) (node (lf 4094042157) (lf 53332220182560) (lf 16644333688) (lf 4094042157)) (node (lf 66524279136297) (lf 132507057873101) (lf 16241279043) (lf 66524279136297))) (node (node (lf 86321394720907) (lf 98531217785703672605851654) (lf 3260709) (lf 86321394720907)) (node (lf 1318945) (lf 48934106587159) (lf 126454038577176) (lf 1318945)) (node (lf 35737416622097) (lf 1908965) (lf 126456051843126) (lf 35737416622097)) (node (lf 103916399648939) (lf 132506990543024) (lf 16912449614) (lf 103916399648939))) (node (node (lf 14161436819) (lf 99740291179273090748661770) (lf 3244381) (lf 14161436819)) (node (lf 319523) (lf 136903762026649) (lf 15369207836) (lf 319523)) (node (lf 63225878470707) (lf 66528037642313) (lf 131953878499386) (lf 63225878470707)) (node (lf 106115557187741) (lf 66528306159669) (lf 16107044954) (lf 106115557187741))) (node (node (lf 1253401) (lf 1712209) (lf 3342709) (lf 1253401)) (node (lf 127005875298439) (lf 68725718605853) (lf 1335374) (lf 127005875298439)) (node (lf 31339772796951) (lf 130307900334251) (lf 639043) (lf 31339772796951)) (node (lf 106115557171377) (lf 66528305946681) (lf 16108003440) (lf 106115557171377)))) (node (node (node (lf 4764917767) (lf 1679561) (lf 3162371) (lf 138554706460786)) (node (lf 102814874558603) (lf 116562394103954) (lf 136349106503696) (lf 102814874558603)) (node (lf 3288719403) (lf 106994141352965631956762658) (lf 11677491246) (lf 3288719403)) (node (lf 66524816023577) (lf 1135037413930598604) (lf 16912449603) (lf 66524816023577))) (node (node (lf 5301985287) (lf 5973352521) (lf 3309881) (lf 5301985287)) (node (lf 53328528777233) (lf 48384350666774) (lf 10469269532) (lf 53328528777233)) (node (lf 35737416572945) (lf 57181517660230) (lf 136351656640566) (lf 35737416572945)) (node (lf 103366643761306) (lf 63779392733266) (lf 1876054) (lf 103366643761306))) (node (node (lf 47830433718291) (lf 5436448843) (lf 3309923) (lf 47830433718291)) (node (lf 1368227) (lf 51133398278219) (lf 133051376877596) (lf 1368227)) (node (lf 133603213631667) (lf 108807751488355205353373736) (lf 12885450816) (lf 133603213631667)) (node (lf 138551351550138) (lf 112434528969722038816768052) (lf 827488) (lf 138551351550138))) (node (node (lf 84122774184073) (lf 53331750412305) (lf 83572547584016) (lf 84122774184073)) (node (lf 7046897705) (lf 105181121517887267174711324) (lf 1335386) (lf 7046897705)) (node (lf 30790016876566) (lf 129207784521898) (lf 737347) (lf 30790016876566)) (node (lf 106115221553312) (lf 66527433523256) (lf 16644874360) (lf 106115221553312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ee09d81410a39 0x4ec24281390911 0x50613e82748277 0x10e2242c3230691) (w 0x1476073844908b2 0x11e42344623842e 0xe4610b8391088e 0x18962eb82f509b9)) (q (w 0x5a313c2cb062d 0x5ea0b0c0e302c2 0x72c0f74629832a 0x4d41ac83a88c57) (w 0x18b61ca83b2826b 0x5a317c0f50695 0x5a2bec57d09f6 0x5a27fc58109fe))) (q (q (w 0x5a318c51b0b42 0x5a277c56109de 0x5a281c5030b0a 0x7ea276c54709da) (w 0xcec20b463383c2 0x13a400b46358672 0x6542e444e98a52 0x14fa294c5650a5a)) (q (w 0x18de298852d0596 0x14c42b481950bd1 0x18ee0d381848c73 0x146e301851b01d1) (w 0x13ee2df84fb01d1 0x6ea31ec445042d 0x106231fc0e101c6 0x3a4320c3390676)))) (q (q (q (w 0x10a421d463f8c7e 0x5b428e442981ce 0xf94202416d842e 0xcbc1fd85fc8877) (w 0x190e0a281f88a3b 0x186a322c3e50795 0x1702323c60d06c2 0xeda324c5c506c2)) (q (w 0xa542e9464b8736 0x724271464d8c12 0x74c0f9464f8396 0x137c0e485588ca3) (w 0xac4053805a8ca7 0x13dc00b40a7809a 0xcec1e442b18af2 0x92c1b444f7866a))) (q (q (w 0x100a32ac3b7076a 0xee232bc3370676 0x173232cc249049a 0x196e26985eb05ee) (w 0x107a1cfc339073d 0x14218865d88f6 0x414085865f81ce 0xf561ea83fc820b)) (q (w 0x12330c2d507f9 0x103a20fc421083e 0x3cc1a2442187a6 0x39419a83268cc7) (w 0x19960ca81f4864f 0x106a333c39506f5 0x105a334c3d10386 0xf4420d466b872a))))) (q (q (q (q (w 0x4241b9466d85da 0x19c61c0841c8cdf 0xd8c1d946738386 0x19de157841c8ceb) (w 0xff2229c47b08a5 0x11ec227467987a2 0x19ee1a883fe889f 0x4dc24d467d8772)) (q (w 0x104209dc13b0a46 0xe0c1d5449b8706 0x19fe15482288a47 0x622340c03b0ac5) (w 0xfbc2004683829a 0x1a1e16883fc8d0b 0x101a344c14d0381 0x129400b468b86a2))) (q (q (w 0x4bc0ff44a58956 0x1432e84448957 0x55432f4445842e 0xc641e5465d829e) (w 0x1a3e15584168d1b 0xc5a192c3350649 0xf4c1fe4691850e 0x1a5617982e48d27)) (q (w 0x111234bc29505cd 0x7c234cc25104aa 0xa54296469b83a6 0xd841dc469d8a5e) (w 0x1a8606981fa8d3f 0x111614b82910889 0xba2351c3510771 0x57c1e546a585e6)))) (q (q (q (w 0x1aa60f584108d4f 0x139629084e501d1 0xe9a355c14d02f9 0x9ec18b43a784fa) (w 0x34606880b48d5b 0x2d2357c2ed0625 0xbf418946b180ba 0x1ad617983128d67)) (q (w 0x85a35bc1d70d41 0x1ae613c844b8896 0x58235dc0250695 0x31418941618222) (w 0x1afe0d384048d7b 0xeaa360c1cd0361 0x8c415d46c384fa 0x111e22382168d8b))) (q (q (w 0xd241a580250471 0x1b261b084008d8f 0xc42365c3e5082d 0xf4420746cd84fa) (w 0x85e22482168d9f 0xeda224c3f10791 0xbcc36646d18512 0xde4019825a8da7)) (q (w 0xbb418a46d586f6 0x1b6611882748daf 0xeca36dc1cb035d 0x28c0e046dd86c2) (w 0x1b860c981f48dbf 0x8e0c280230305 0x16a193c211064d 0x394192404f809e)))))) (q (q (q (q (q (w 0x59e071816680b7 0xa7a07cc0df01f1 0xcec1f6429f841e 0xfb619d83ee864b) (w 0x8e2194c0e50651 0x38c0b242398416 0x44e070811282cb 0x96a08ac0e10229)) (q (w 0xcec1f5425b841a 0x58e071816287d7 0xe721f7c33b07e1 0xcdc1b5439d8672) (w 0xe8619c83a086d7 0x4ea1b4c33706d1 0xcbc1ad413b83ca 0xf8619983e086b7))) (q (q (w 0x95a12cc20504b1 0xcbc1ae4257840a 0xd7e197835e86bb 0xf7a1f1c33307c5) (w 0x36c0ad43df8666 0xe36198838c82b7 0xe3a1c9c3310725 0x81c14e438f8662)) (q (w 0xa6e103829a853b 0xc7a11bc203046d 0x37418e431f81ba 0xc8606e8320863b) (w 0x4121f8c0e101d1 0x81434c410581b2 0x111610384448d33 0x12212c4250009)))) (q (q (q (w 0x108c0024427884e 0x108e21880e6800b 0x39a218c43301cd 0x10dc0734433886a) (w 0x39e21c80e6886b 0x10b221bc47b0899 0x11f4218442d88f6 0x10e623c845a8863)) (q (w 0x10ca002c4790009 0x11e4223443388f2 0x1136238845c888f 0x10d222dc47108d5) (w 0x116422a443588e2 0x109622c842488ab 0x109a10bc459042d 0x37c00b44278886))) (q (q (w 0x396072801681bf 0x5a070c0e1002d 0x141c00b40e381c6 0x116628980168887) (w 0x5a22ec50f002d 0x145c00b446b8982 0x11e6285801688e3 0x3a200bc483002d)) (q (w 0x3c07440098012 0x4e00980e8801f 0xc7a074c4f301d1 0x82418e431f8412) (w 0xc861048320863b 0xc7218fc32d063d 0xcb4190431d865a 0x16e108805a8643))))) (q (q (q (q (w 0x392194c3350651 0x162407440e58422 0x110e2c6844281d3 0x117222cc59908b1) (w 0x132c235445d8b2a 0x11c62ce847088d7 0x5a23cc59108f1 0x76431f4017891a)) (q (w 0x11f602b829e88f7 0x1b02241c2530db1 0x24071448d8122 0x7240f844c1801e) (w 0x13ce12982e48997 0x10f2018c0310229 0x274055443d884a 0xf2c15383ce8a0f))) (q (q (w 0x142e1cf83b2854f 0x10a2287c09d0379 0xf9c364451383a2 0xd5e1ab86228a2f) (w 0xf322c6c31906dd 0xa6434c43cd851e 0x12341de82e68533 0x6641fe448d881e)) (q (w 0x119610b84648b2b 0x11b61c7821708d9 0x1666218846306b5 0x7ca0a5c14b03fd) (w 0x24424646c18396 0x68c35042f785ee 0x1b260bb83c2891b 0x163236cc2770765)))) (q (q (q (w 0x304189458d8702 0xc0418182288dc7 0x11ba373c41d0dcb 0xaa4347446f8852) (w 0xe0c20642a985b6 0xe3e234838e85b7 0x1a54352804b0535 0x91c12183b28537)) (q (w 0xedc12583b48487 0x8cc00d82be8d1f 0x1ba6016841e8037 0xf82375c32306f1) (w 0x1bb61fc83ff02de 0xa72377c0cb03f5 0x11e15d82bf008e 0xa76223845705fd))) (q (q (w 0x7fa17fc1dd0ddd 0xbc12c44478292 0x10a4233402f84ea 0xd3c123834a84b3) (w 0x1bac13386d4848f 0x93431644578646 0x27c0df42498492 0xfdc207409f8222)) (q (w 0xc601881bc87ef 0x1a62233c3a106f1 0xd8c19346eb8466 0x18b61ca862d0daa) (w 0x19a61fe866903e1 0xc5223bc42908ed 0x11941ae46d584fa 0xd2401280f888cb))))))) (q (q (q (q (q (q (w 0x59c0c440258696 0x101207bc07501ee 0x1bc60c586ef8586 0x7d2379c1f10626) (w 0xb1418846f58316 0x91436346f785f2 0xb5c11442458692 0xabc34246f985b2)) (q (w 0x8841b386848df7 0x1a160d481fa8443 0x59237ec1a9080d 0x1bfe0dd81bf00aa) (w 0xdea380c3510691 0xa4c14c47038632 0xa6604480b48527 0xa54362470580ba))) (q (q (w 0xf2423e83ca8e0f 0xbde0e682f688fb 0xf8a384c1d10cbd 0x5ae1df83c502d6) (w 0xf8e20381a70049 0xaf415d801f046d 0xe5412482a8846f 0xd5407783408493)) (q (w 0x85c23a83de81df 0x99e133867e8553 0x107a1aac47707bd 0x1bc0c2467f8092) (w 0xf8e1b083e28e17 0x19e2386c14d0789 0xb433f470f8316 0x1c4618f83748cff)))) (q (q (q (w 0xc5c1ff83a503e9 0x1c4e14a82bc874b 0xffa38ac2950575 0x104c200471783da) (w 0x100c15583ec8827 0x61c03981668e33 0x1a2c1d640738306 0x1c6e04882e68d17)) (q (w 0x130a38ec3510759 0xbcc17a854103b6 0x4ae080812a8e3f 0x1c860cd81cf03e1) (w 0x73c0f8816f081d 0x1b8e17a86e28e47 0x39a325c2890c95 0x13a2392c1310266))) (q (q (w 0x1c9e29a8013001e 0x4a2394c3d3077d 0x24393472b828a 0xaac15283c88e4f) (w 0xf8623b83e0854b 0xdfc1bd826904b5 0x1c9e29a872688ef 0x136056804d015d)) (q (w 0x2be0df80550375 0x1002396c0490209 0x1a241e246fb8df6 0x1cc602980e28e5f) (w 0x4b2399c163079d 0xd3a096c0e101be 0x31425840f981f2 0x72405e81f28e6b))))) (q (q (q (q (w 0x1cde089837e817b 0xc1a39cc0f30885 0x55c1e1473b84de 0x1a2608086888e7b) (w 0x100239fc6570bfd 0x5ea3a0c3d10586 0xcb432f474382ae 0x4740d7465f8412)) (q (w 0x12523a3c17b0e8b 0x9dc35147498076 0x1ac03684fe8d47 0x1d3618d83c08e97) (w 0x1d3e15283e508f9 0x1d3c20083370981 0xf2c1e4820f00ae 0x9a41bf474f87ca))) (q (q (w 0xa9423e426986f6 0xf2c02b84c0854b 0xa942008337041e 0x2422c42a58792) (w 0x13b23a8c5fb001e 0x154400787538012 0x38406f81288eab 0x4a6074800f0012)) (q (w 0x1d5e03580a10169 0x11f23aac0130ea9 0x6fa3acc33b044e 0x4c094475b8146) (w 0x3c00984ee8253 0xfba277c56b0012 0xe7a1f7c3cb054e 0x9b61da83b904da)))) (q (q (q (w 0x15923aec2470471 0xc922b6c56d0462 0x138a1f5c3eb0cee 0x62233bc2f305ea) (w 0xec2a4475f81be 0x153417a84c48ec3 0x1d9617a84c28ec7 0x9d23b3c3950769)) (q (w 0xbf42ee476984a6 0x16923b5c67709a2 0x10623b6c4930076 0x9bc1ce476f87ca) (w 0xe761e883cc84df 0x106a1e6c76b0cb5 0x1a42137c41904de 0xc1a32dc2d50186))) (q (q (w 0xabe15786e504d6 0x1072348c3530751 0xed2157c419055e 0x94c174477186c2) (w 0x1dd614582288ee7 0x1b823bbc10906e1 0xc6c1a246e1818a 0xb2c16884b28ef3)) (q (w 0x12ec16685e88967 0xb5425744b38966 0x12ce25985c90b76 0x24007801308f1) (w 0xc24172477b8be6 0xcdc16e84008efb 0x8b423242dd844e 0x7ea232c32f0406)))))) (q (q (q (q (q (w 0x103a3bfc1a903ae 0xbcc35a83fd03d2 0xbb433883aa8f03 0x10721d5c27d0d9a) (w 0x3040f946718732 0x13a23c2c1c90f07 0xca23c3c06b00da 0x68c39343298422)) (q (w 0x99e10682668f13 0x1e1a069c0d30efd 0x4c260477f80de 0x88611182208983) (w 0x112232fc0dd0cbd 0x1c07b444989ee 0x3de19982a8800f 0x1192154c0c10d65))) (q (q (w 0x86431644658462 0xdec019825a8433 0x3a426044f786f2 0x86610f82188983) (w 0x1a62316c5510ea9 0xe5429d46b38522 0xc8c35d82388eab 0xc6c1a04485890a)) (q (w 0xcdc09484e48d77 0x9fc25047878772 0x9fc266478b8b6e 0x87c1cf478d8902) (w 0xe7e1188342843f 0xcd4112833909ed 0x1e4614a85a28f1f 0x1e4e19b83390769)))) (q (q (q (w 0x1e562db82310c19 0xc4210fc21f06d1 0x131a16fc2bb05be 0x91c1b543698176) (w 0xcc089436b8696 0xd72019c37b06f2 0xd84201411384b2 0xdec13483a084b3)) (q (w 0x18241a9861c86bb 0x3c009812c86f3 0xe86074812d8012 0x24007801308e1) (w 0xd3a3ccc5ff0f2f 0x1c4c2dd475d8eba 0x17bc1d0479b8b9a 0x171c1e985ca8f3b))) (q (q (w 0x1e860af83ee8f3f 0x180a1dfc295077d 0x1e8e2ff85fb07a6 0x11c431883d30ea1) (w 0x1e8c004800f0026 0x3c00980e488e3 0x119a3d1c3350012 0x86e108820d0436)) (q (w 0x6121f5c3eb0831 0x9b2233c1c100a2 0x3d40c1421f843e 0xe761ce840e8f4b) (w 0x12923d3c15702f9 0x2425a800f0026 0x2407044a5896a 0xfbe3d183ee8f53))))) (q (q (q (q (w 0x4c00780090561 0xec420147ab8b56 0x1dda3d6c1f90832 0x60c39347af8636) (w 0x1ece1b080248f63 0x55c3d9874d0885 0x37c3d187b102e6 0x1dec0dd84ed01d2)) (q (w 0x243a880e10cce 0x13040748013001e 0xf4419d83e50f46 0x6ba321c6430f5a) (w 0x1ed60ab87ad8212 0x1ed4395c72b09c9 0x18b40e186670ef6 0x19143a880e103b2))) (q (q (w 0x2406f87a30982 0xfcc39f8013001e 0x37c3d8864301d2 0x3c26080130012) (w 0x190e07483f30e7e 0x121a3d8c3e50805 0xec24347618ec2 0x18b43bb87868f6f)) (q (w 0xebc1d8838103b2 0x11641b084430636 0x191400780130012 0x1dec3d183390982) (w 0x1ddc27243af872a 0xebc0dd862d0252 0xec41b084430636 0x1dec07480e10702)))) (q (q (q (w 0x4c0048459072a 0xce42608645001e 0x37c39543af8f46 0x3a4007800901c2) (w 0x6ea1d8c3390026 0x1ebc316872b83b2 0xec408d80250886 0x191422c80e1075e)) (q (w 0x130400980090ef6 0xe543d180e9001e 0x190c0d283390702 0xec60798742875f) (w 0x19143a8872b0c5a 0x62c07180e10886 0x3a43d181a50e4e 0xec43a840e18c86))) (q (q (w 0x6ac071c1630c8a 0x1e8c0d287270316 0x76420c472b8c86 0x17bc39585510eef) (w 0xebc07080090676 0x1ddc071862c81c3 0x384007833b0bde 0x69439383af0316)) (q (w 0xb72070c6430f46 0x4c19d81a90446 0x46c3d9864301c2 0x38632187a3034a) (w 0x38e0a287930251 0x38607082dd89ca 0x140a1d7c2d50625 0x190e00780130012)))))))) (q (q (q (q (q (q (q (w 0x2fe05f80bb08fd 0x190a00bc00f002d 0x24221447f8bc2 0x190e2f7800f0026) (w 0x182a395c0130ea1 0x169a3a8c53f01e6 0x4e40f947498e92 0x15a405e84d28f0f)) (q (w 0x1cf205ec0cf0192 0xf44377473d852a 0xcec19b84008ddf 0x1ee60a181fc8f5f) (w 0x844107821d0891 0x112603680b4843b 0x144a3ddc2f9042d 0xc3424d4513839e))) (q (q (w 0x148c0e586c1061b 0xbec17c844a8f7b 0x1efe16986ac85f3 0xfe217dc2fb0f75) (w 0x74408947bb8482 0x98e131839083a3 0xc4a1c8c2f30629 0x10a417c83f787ee)) (q (w 0x1c8639081f10f7e 0xe3a1fbc3f703e1 0x26405a438f8866 0xa7a035c06b0f83) (w 0x1a521e7c3cf054e 0xc521cec2f3073a 0xa8c07b47c384fe 0x2942078261047e)))) (q (q (q (w 0xbf41898411062a 0x8fe259831281ef 0xa2c37c85170451 0x3da151c69f0512) (w 0xbd438d40f78e46 0x1a7e04481b08a2f 0x1a3a3e2c3e50835 0x104e1b386590826)) (q (w 0x1b0232cc2f50629 0x5d409246c18272 0x5ea36dc6db0c56 0xc420cbc19701da) (w 0x1ac40c042d385a6 0x19243d180248d63 0x8a23e3c5c10936 0xc8c3a747c98736))) (q (q (w 0x1f360c582fe8f97 0x109202bc05702c5 0x11040ea808d0116 0xeda045c0e7086a) (w 0xec248408d872a 0x1a7c05a41638b46 0x1dd614487748923 0xd56207872306a9)) (q (w 0x61405a814d0d3d 0x1c8e0d3806f0d3f 0xaba367c6cf0de5 0x1b92347c3b70d1e) (w 0x10ec3d887c5049a 0x19d61458674849b 0xee2237c46f0725 0x6d2145c3630516))))) (q (q (q (q (w 0x3ac05a80890d06 0x6ca341c109024a 0x19d437347cf8532 0x1b9e161868a8ceb) (w 0x19ba3e8c27d0756 0xf4c27147d384a6 0x6540f847d589be 0x130a3ebc5750a82)) (q (w 0xe1c22247d9832a 0xb2c3e185b4870f 0x2dc1e687db8626 0x56e21e815a8fbb) (w 0x6340c8813d01cd 0x199221ec1f103e6 0x3243ee47df826e 0x3241e683128fbb))) (q (q (w 0x1f7424f82cb016e 0x24007875e8fbb 0x1d7e26080e90026 0x1c923f0c1e30379) (w 0x1de430947e3884a 0x3343ee47e58462 0x15a431c869a8fbb 0x57c21085e68c73)) (q (w 0x2c41e686390fc2 0x2dc06484d303a6 0x1f742f585e90ad2 0xade15b83c28c73) (w 0x1a6e10182070581 0x56e06d804902b5 0x112c18a82610819 0x98616482c505f2)))) (q (q (q (w 0xbe60c8813f03e9 0x112c10b85130879 0xb24162828305f2 0xa0e17986b5062a) (w 0x101a17cc2310cc5 0xc4c36a82c30c8e 0x3de0e980f6887b 0x1f7608781e3037d)) (q (w 0x13423f0c6f90809 0xc523f3c67705fa 0x2dc066878b8f16 0xbf436747e9879a) (w 0x1e343f383148fd7 0x1fb60e980cd016e 0x1fb405b87e70d9d 0x1fa631c80c90fd2))) (q (q (w 0x131c17e87c30ac5 0x32405b84890aea 0xf0a3f4c7e9019a 0x5f40c582bd0dde) (w 0x1fbe09b81f28fdb 0xa5409f813d06a9 0x4f627981f30522 0x139409e87dd0bc9)) (q (w 0xf342e681d30fde 0x32405885a709a6 0x15a431c83f3016e 0x12542f585010bbe) (w 0xd2a09ec0cd0fd2 0x187209fc259078e 0xb2c24f41d3852a 0x189a1aac7db0626)))))) (q (q (q (q (q (w 0x14ea1e3c4e10f1a 0x4fa31cc53706c2 0x33c09e413f86c2 0x1e36179840e827b) (w 0x1dba3edc6810911 0x191239dc7c50e76 0xe6c20e47dd8f46 0xfa41b386e50452)) (q (w 0x184a1cdc405080e 0x1de23f4c619072a 0x1fce07987f18462 0x1be23fac0310375) (w 0x1caa3fbc40501d2 0xfc41bd47f98bf6 0x9f418b47fb8f46 0x1ffe19c84c08ffb))) (q (q (w 0x1224263827f0cb1 0x1222263c5630ace 0xbb437985630f86 0xf943b786cb0386) (w 0x1b2e3f784928cb3 0x70c3f784970981 0x342728115015e 0x1904260400d82ca)) (q (w 0x6dc3d1837a815f 0x1ffc32c800d015e 0x1fbc247400d898e 0xdee14a84f2822b) (w 0x120424e849905ea 0x9dc046449d8fde 0x7cc18a812f0276 0xec24082f50277)))) (q (q (q (w 0x13943b68115093a 0x6f40e187dd098e 0x32409e80b7001a 0x3343a480cd0162) (w 0xbd41e3400d89ca 0x1f7c24940b186aa 0x45605885db0a5e 0x1d2427287db09ca)) (q (w 0x139405b80c9019a 0x19b4189400d801a 0x4e4361435587fa 0x3c06f8182878f) (w 0x127436544c78012 0x196626081bc893b 0xc1c31a46c38c82 0x1d7c365c225044e))) (q (q (w 0x4f406480b30e93 0x1fc423c400d801a 0x182a09ec4590886 0x124a22cc61d0fca) (w 0x7023b6c4a105e6 0x85c39247c387e2 0x15fc279858e8fbb 0x58c27247e5840e)) (q (w 0x9e410b400d801a 0x36066800c82c7 0xba4172804b083d 0x1fc601f803d04e2) (w 0x121c2ae82830a95 0x153427585450a9e 0x1b3c3c542838a4a 0x2dc06483cd0c9e))))) (q (q (q (q (w 0x12540e587ee8f17 0x2dc141878b0bd6 0xec266428389f6 0x4dc0f981c90f17) (w 0x4ec1f2849c8fff 0x123c0e482f50de6 0x13943ff84810926 0xa0c3b080b70192)) (q (w 0x4ee00684e509f6 0x4ec24a81370179 0x2f600684e50ec2 0x193c2db87eb0999) (w 0xa0e16286b88277 0x17a205ec0cd0179 0x32408a84950fbe 0x1b8c2974115816e))) (q (q (w 0x14c431b80c90986 0x2f427d84e5022a 0x1a0427240bd819a 0x2f606680bd0912) (w 0x456006876109c9 0x1cc2a980eb073d 0x101c21d835106c2 0x33408a449d834e)) (q (w 0xb5c108847c822b 0x195c21d83e5049a 0x1dbc1ca84da8d03 0x194e0e181c90ca6) (w 0x1ae60e4878b0901 0x1d862d280910999 0x6c235cc6b903e5 0x120424981c90122)))) (q (q (q (w 0x6140a686b9026e 0x69c05b80c90166 0x33427280bd022a 0x2f616586e28167) (w 0x456199832f07f1 0x32426686e30b49 0x1eda35cc5b50596 0x124a371c6b9019a)) (q (w 0x2f624f8481017a 0x9fc313878509c1 0x1ae405b80c9017a 0x139427d80b30dc6) (w 0x124a05ec0cd001a 0x33405b80c90162 0x13ec27280bd026e 0x7243f740b18166))) (q (q (w 0x32406684d3092a 0x139405b80b10a9a 0x3343ed400d801a 0x85a006c4e5001a) (w 0x110a058c2f105de 0xd52059c605013e 0x82c1a440bd8316 0xe543fd40cd8422)) (q (w 0xb0c184868a84ff 0x10ec16b873a8693 0xc5412f82e885af 0xab4027425f85e2) (w 0x1a4a027c0870102 0x4c00b40818596 0x8402740178012 0x860388023030e))))))) (q (q (q (q (q (q (w 0x1e8c00787b30885 0x101a027c0090026 0x1c637c822906ce 0x3e427487390279) (w 0x5410687370e66 0x2c107820b0022 0x2b2008c4e50422 0x2406f401583be)) (q (w 0x195c21d8073001e 0x21e26084c680e7 0x6ba105c1e706a9 0x6140a680e70206) (w 0x6760c5819b033a 0x4e42fa85930fc5 0x83e1a886d8841b 0xab614587c90ce9))) (q (q (w 0xfda1b3c21109ed 0x1f2c30343f785e6 0xf0c33682e68877 0x1940824443852a) (w 0x60424ac191031a 0xf3c092814d02f6 0x16e42e9805b01e6 0x16e2ea857f0b9e)) (q (w 0x3da263c27d0a45 0x2743b584d10182 0x3de2ee857f0112 0x16c263813f0bad) (w 0x5840c580eb0baa 0x1b40a6817d0302 0x2d40de81bf00ba 0x16041f9803f01ee)))) (q (q (q (w 0x16e1dd87570bba 0x27404f874b0169 0xd8412283e2827f 0x175c3f985d3048b) (w 0x16e42ea8329098e 0x19421f1c5d90b02 0x4fc26884e98182 0x14bc2ee805b07c6)) (q (w 0x1aaa02dc5a50a96 0x27405a81bd00ba 0xb2c15484d1027f 0x14bc2ee85db032a) (w 0x7ba154c5b90a96 0x5f41ee80650e12 0xaa21f1c19507fa 0x16e00684e500b6))) (q (q (w 0x6040bd80670929 0x49408081bb029a 0xea40e781d08303 0x148c1c1849b050a) (w 0x2d403682b083a3 0xaa63ab809d013e 0x30405a809d0999 0x9dc11c831500da)) (q (w 0xdc41c086dd0486 0xd841a5834d0632 0x3b42d681d10b62 0x604075812301e6) (w 0x16a427a857707e6 0x133415485ae83a3 0x136a0e8c4e903a2 0xcb40df8181013a))))) (q (q (q (q (w 0x8c409283450202 0x10bc04b423981e6 0x3c3984005800a 0x2740de80b500da) (w 0x90e2c884db0be6 0x10bc08084390e21 0xa5c0448097037e 0x94c27986a5052a)) (q (w 0xbcc3f282390486 0x28c12d409789d2 0xc640df837f04d2 0x8c409283450202) (w 0x1124059423981e6 0x2ce3ab84d9013a 0x1ac407280eb0eb9 0x6f405a814d00da))) (q (q (w 0x90e3ab809d013e 0x9c435982c90621 0xbcc17386a5052e 0x444036846a84b7) (w 0x96c04481bf016a 0x2cc12184bf09aa 0xfc04b836d0472 0x1d5c27481d1007a)) (q (w 0x12c002409785e6 0xbcc27484f30d4a 0x15ec2e1800584a6 0x15f2025c5a309f2) (w 0x27404f80b500da 0x74427484ce83a3 0x168c01e803f0096 0x191a025c757012e)))) (q (q (q (w 0xd3c1a5822b0282 0x3cc1ba860d0632 0x94c0c080eb0246 0x10f204bc59f0c02) (w 0x138c06081f50316 0x8e430682430ed6 0x172c2db80970c2a 0x139c002404b8096)) (q (w 0x25e2a0852b0a4e 0x27404f877f0169 0x27c27484c2813f 0xf401f80970a72) (w 0x12e025852b0a82 0x1fc182826b0085 0xdc05480ad00b2 0x22405a806d09da))) (q (q (w 0x121c262825b00d6 0x157401f803b09d2 0x13ec275854f0a92 0x16c00684e50096) (w 0x13340ca813e806f 0x1430940438b6a 0x1ac40be80d7032a 0x6f405a814d00ba)) (q (w 0x13a402182f30fca 0x1a9412984da8097 0x10c0258089013a 0x8740b0404b89d2) (w 0x6fc05a87d500da 0xb2c0448781037a 0x12fc26a84e104b6 0xdb411c80b30486)))))) (q (q (q (q (q (w 0x10c01e803f0096 0x1429c407f89d2 0x130c01e803f013e 0x13a427385270a56) (w 0x133c0e8804a812f 0x10c03f803d007e 0x10e3ab84e9012e 0x1994060813f09c5)) (q (w 0x10c3108541032a 0x56c0cb83e28087 0x1e0434983dd04b6 0xf401f82cb032a) (w 0x1524292855d0ab6 0x13ec27585450a9e 0x3427280370086 0x42c002403780b6))) (q (q (w 0x1be437286708087 0x6541fe404b85b2 0x1d94174405b8596 0x1d3a03fc089013a) (w 0xf1c2ab40978f46 0x106404fc381072a 0x18b2054c3fd07a2 0x96a01bc0370c7e)) (q (w 0x138c26684bf09aa 0x62c0fa80c109a2 0x27404480190042 0x18c4274846a8043) (w 0x27405080a30042 0x133c27485ca8043 0x1bc05a809d0042 0x28603780b48043)))) (q (q (q (w 0x1bc01086410ebd 0xfc0214021801a 0x26c05a4043824a 0x26404d87528147) (w 0x154404482e90ec6 0x15242a5855504a6 0xdc010806f016a 0x22412d4099801a)) (q (w 0x153c275803f016a 0x152c2ae854900de 0xdf416c8266815b 0x40404f849d083a) (w 0x15443e881250aae 0x69c0c380eb034e 0x29e05380b48167 0x27c124841d010a))) (q (q (w 0x2a41d5818b0aae 0xb2c2ad854900de 0x152403780b30ab6 0x8427d8099015a) (w 0x8600684e5006e 0x3c4002802d0d49 0x106a002c2530086 0xb6176830b0cf2)) (q (w 0x4941a081010e05 0x9ec169403781e6 0xba414982e68087 0xffc35183108133) (w 0xb2c04fc355005a 0x1b42056c1950153 0x98418940b3872e 0xf443c681eb0a26))))) (q (q (q (q (w 0x4041ba83190792 0x185c3528089037e 0x94c279828f052a 0x14342fa859305e6) (w 0x183c2e285b10bae 0x3c609981390c36 0x1962085c0890cb1 0xc5207bc79301ee)) (q (w 0xed413b83810d52 0xe7a091c12f0772 0x56e027813f81e6 0x3dc179812306a2) (w 0x4bc1dd879307e6 0xa8c10887b282c3 0x5860b087aa8303 0x61e09f86a30905))) (q (q (w 0x18540c381810c19 0x1e4c0b085dd0942 0x58609781370f56 0x193427982f30c19) (w 0xd4409f86050ba6 0x58419487b304da 0x19620b0c12f0f56 0x14bc29c825300fe)) (q (w 0x4bc3c987ab02c2 0x7b4139831480ff 0x6f41a1814d02f6 0xd44324808901e6) (w 0xbcc129812305d2 0x168c29685c30b96 0x3c409c807f0b72 0x154a03fc4e50c7e)))) (q (q (q (w 0x1fc316416186c2 0x19ec091407f8042 0x60617981950596 0x169429585b70b6a) (w 0x60430941d18b46 0x11a108c5d50c2a 0x1154023c2fb045a 0xf6c1a887250246)) (q (w 0xb2c1fe83ff07ba 0x13f42bf85db032a 0x1e3211cc5dd0b9e 0x90e23083d10a26) (w 0x374196831f0792 0x6fc08083750632 0x1a54352828f0112 0x163436341bf8776))) (q (q (w 0xa2c1ff8351076a 0x188430681950596 0x94c0c381bf0942 0x4bc1dd821d0472) (w 0xffa124c133026e 0x1a5212dc1950596 0x188430e8253052a 0x9b41a8825b0bb6)) (q (w 0x74409782110492 0x7b433d424981e2 0xbcc35a82618246 0x14bc2a086370a7e) (w 0x18a407981be84cf 0x6f41fd814d0f3e 0x1a94091808906a2 0x1724294825305e6))))))))) (q (q (q (q (q (q (q (q (w 0x9242dc85c30b96 0x3c409981d104ce 0xff41e8826e81e3 0x18642e281950596) (w 0x2b43cc41bf8a76 0x1efc05887248493 0x27c0f6819b0626 0x14bc29586370a7e)) (q (w 0x4bc29984e70a4e 0x53409086288163 0x2c412485c90fea 0x3c409c812f037e) (w 0x6042ae40f189ca 0x155c2a5855b015a 0x1fc07884fb0a4a 0x13940108139025e))) (q (q (w 0x73c12e838e80ff 0xf9c3c6840d0452 0xc8c1b282a507a2 0x4c41a8813f0c0e) (w 0x14342fb836d0266 0x4e429d82f30bea 0xc8412182a481e3 0x6061dd836d0632)) (q (w 0x920cdc2310689 0x60417c86070646 0x14342d8813301e2 0x4e42e2853b0bea) (w 0x19c032820c81e3 0x5341e187ed07b2 0xb9c12a8089037a 0x3c430b82950d2a)))) (q (q (q (w 0x16c42eb850d05e6 0x14ec10d861b0b8a 0xeec07b40f18272 0xacc28340f787e6) (w 0x48c20086fb0fce 0x174a0dec12f0f26 0xd441b081bf827e 0x3dc1108229037a)) (q (w 0x160424980b30df2 0x1e4c09b85a50bba 0x60428d40f7825e 0x4fc17c832f01ba) (w 0x1e4c02741818266 0x1e4c0c0804e837b 0x1e4c3d44181825e 0x8361798122839f))) (q (q (w 0x4440e7800b0c62 0x9d4127875706fe 0xc9c1a883b904ee 0x4bc19e8231027e) (w 0x4bc0de400b8f56 0x3dc3d581810016 0x4841a1400b81e2 0x8341a886390462)) (q (w 0x2c297852b0a82 0x2e27d80f10272 0x10c18881630e49 0xb2c1fe83dd07b6) (w 0x17d42c982f3032a 0x17142d885d70a1a 0x4e429d861b0c32 0xb2c349823881e3))))) (q (q (q (q (w 0x14bc2dc85db032a 0xa9a07bc5a50bba 0x182a090c3230982 0xb7a0b1c13f04b6) (w 0x18843ca82750596 0xd441dc820d04ee 0x8a20c0c12f02c6 0x96c24f80b30242)) (q (w 0x2ce3c9835106c6 0x834363828b0941 0x4bc10e83230166 0xa5408582e68167) (w 0x96c310861d05e6 0x42e097879306a2 0xf5c178822d0fb9 0xf541fe83110e2a))) (q (q (w 0x188430f81950596 0x9dc28c86010b3e 0x2cc08583b9041a 0x2ce09b812f0302) (w 0x115410b82510535 0xf741e983db0e4a 0x834021835107f6 0x172c2e4852905e6)) (q (w 0x2cc2bd85bd09f2 0x3c407b81d104ce 0x3427280210016 0x9ac1b3400b80fe) (w 0xe54125841d055e 0x2a059c767011a 0x5842ad400b8c7e 0x8341a8825b027e)))) (q (q (q (w 0xaba085c1390aae 0x1d9c04683950496 0x15242a5810b0aba 0x154429285470aae) (w 0x4bc03f800b09f6 0x2e27280210272 0x1fe0f681e70e41 0x1bc09c85f70ebd)) (q (w 0x58604e80b48243 0x176c165807f0d25 0x173c27e857f0bb2 0x1d7a0dec5a50bba) (w 0x484037812f0f26 0x2e27280210016 0x1c420282b30109 0x1e1a010c1a70df2))) (q (q (w 0xba038c523061a 0xe24232842908a2 0xeb40c8818d0716 0x1c437b81ef078e) (w 0x131c2eb402f84fa 0x16c2038c5a50baa 0x14ea042c5af0706 0x9f4286860f000a)) (q (w 0xb0c18880850fca 0x1e3420883d1080a 0x7bc0c5807105e6 0x13f401785d680e3) (w 0x1fea017c5a50b9e 0xbc17984110702 0x7bc0c5865707e6 0x1bbc366402f8386)))))) (q (q (q (q (q (w 0x14ec295871f0f1a 0x62c038802f0a5e 0x1ac2017c1c303de 0xafa038c1250d12) (w 0xbbc232807102f2 0x101c161831105e2 0x9f404e83ad06a2 0x186c2db84e30322)) (q (w 0x62c01785410bba 0x70c0f980c103de 0x1e8c23b402f87e6 0xbe01784e4810b) (w 0xf44161871d0801 0xbcc3c6827d0d9a 0x16e42d185c50b96 0xe72017c1c3005e))) (q (q (w 0x13cc14a86170982 0xbcc2d885f704a6 0x1fec30741218bae 0xbcc20883810242) (w 0x17dc30d85c50bae 0x70c272802f0272 0x1c4079804e805f 0x195c29784d1013a)) (q (w 0x56e0ad87268243 0x13ea0bcc13f09b1 0x73e1a887ab02b6 0x4843c683d10806) (w 0x13a40f7818b0cae 0x212090c51b0386 0x1744042c3f1001e 0x87601d84a08437)))) (q (q (q (w 0x56a090c12109c9 0x16e410d826d06a2 0x8320adc7930b4a 0x4bc3c9815b039e) (w 0xbc27281210a36 0x4863ec84e0805f 0x73e29781950bb5 0x88629581950b69)) (q (w 0x8e639381950f31 0x3c4121c1c303de 0x92e09081ee8493 0x4bc3c9825b0f2d) (w 0x99c10684fb06a2 0xa54397420d81ee 0x27430f831906ee 0x9b41da84850d8e))) (q (q (w 0x96c060835109c6 0x70c0c0828b0fae 0x16dc2a085cb025e 0x4dc25086210b42) (w 0x924121820d0bba 0x2c00684e5005e 0x155c12c8552805f 0xb0c1a886cd006e)) (q (w 0xe042ad84050806 0x7bc208818b032a 0xbcc00283d10aaa 0x152c2ae810b0f1a) (w 0x13ac2a285250a92 0x70c272802f09f6 0x1e0c26840058016 0xa543648712805f))))) (q (q (q (q (w 0x101c26f83d10586 0xeb41a887b10806 0x1374266818b04fa 0xde0f980c103de) (w 0x130c085c0c10f0d 0x133a106c1c30a76 0x83401b85c50216 0xbe0ed81c3005e)) (q (w 0xbc01bc7830495 0x4f2017c1db0386 0x4c19e80f30c8a 0x1e8c260800f0012) (w 0x7ca085c04f010a 0x42c3d5413d818e 0x1b2c106c4fb0e4e 0x70c01b424383b6))) (q (q (w 0x1394017824303b6 0x112c0c68428805f 0xb1418a827903e2 0x17d4286853b0592) (w 0xde26e80c10b26 0xc4a121c2f90c0d 0x189426e80c1006e 0x4c409c85c50b62)) (q (w 0x42c39340378266 0x4bc3c9820c8217 0x92606081f0841b 0x922125c4cd0442) (w 0x76c0e184d1039e 0x24009846a84b3 0x1a8c12d4269801e 0xdca135c2cb0622)))) (q (q (q (w 0x136c1c08253023e 0xff41e8866b082e 0x484165826b05da 0x92c09784e10986) (w 0xc4c16587968243 0x96409080c105ea 0x70c0ed812f0f26 0x133c29482488243)) (q (w 0xbc01b820d0242 0xbe0e184e503b6 0xde13e86e70d99 0x14005802f0c59) (w 0x1bc0b081e2800b 0xbe002800b001a 0xbc0ed806f0e91 0x18f2002c0050016))) (q (q (w 0x10c18882790fe2 0x192c010400b87b6 0x16002862c8043 0x10dc2258291046d) (w 0xd4c1ac84230852 0xa040e381c5005f 0xc440f7825b050a 0xb2c0fa85a5005a)) (q (w 0x1bd41a44121832a 0x16dc13e8315062e 0xa441ef41618d82 0x95c0f1c695052a) (w 0x113c23981070712 0x1ef436d878d0822 0x16dc1798423086a 0x8de2d284f50b52))))))) (q (q (q (q (q (q (w 0x64211869b083d 0x1da415a84f28033 0x8dc08186da8493 0x6407242378b6e) (w 0x41c081815502ee 0x6c41f6873301b2 0x22404d829f0366 0x1be401c8015009a)) (q (w 0xd4420184070556 0xeb419882ed0eda 0x4413e83c7006e 0x6440c68657046e) (w 0x6ac27d818b03d2 0x560b080c707e6 0x5400cc62b0a35 0x5600684e5000a))) (q (q (w 0x18ac179818b006d 0x54297852b0a82 0x97437c4015800a 0x40c1e88405071e) (w 0x86c2ea40398212 0xe3c12e87f6809b 0x1e34208833307a2 0x424081804d05e6)) (q (w 0x13940e586db01b2 0x63428d8657000a 0x6400a818b0322 0x1ab200ac727000a) (w 0x4c22e40198592 0x1362fb800f0012 0x2140ad81870ef5 0x4bc0268793009e)))) (q (q (q (w 0x13ec00a87ab0272 0xe200ac72709ca 0x6440c68011006e 0x133436d840f0822) (w 0x135c26184d5097e 0x7bc060818b09c6 0xe632781ab03e6 0x13e26680c10275)) (q (w 0x48c3b8835102f1 0xe0406084c309ba 0x4e409784110d9e 0x7c400c816c81cb) (w 0x30412f80a50522 0x177427180910e36 0x39428c86010b3e 0xe40988133009e))) (q (q (w 0x139400a864f0ed6 0x3c200ac00509f6 0x16dc110862b03a2 0xdf412781e28073) (w 0x40c21a861308e6 0x65406c81010212 0x5bc19981910db6 0x14fa027c1cb0f1a)) (q (w 0x139c29386370016 0x10441998381009e 0x18ac0e782f30f1a 0xa541e2400b8396) (w 0x187c18c804f82ae 0xa2c13684850d8e 0xe4005851a814b 0x139400284fb002a))))) (q (q (q (q (w 0xc8c0e986948017 0x84423684f704a2 0x1bdc18882c90492 0x127c1db82770512) (w 0x9ac19983810b36 0x72c179878d0822 0xd4405240e5825e 0x39410e862104b6)) (q (w 0x3c413380f70302 0x4bc09c8131026e 0x5401c80110016 0x139400281ab09f6) (w 0xf4439e85b28017 0xe61e8873c802b 0x563e280150835 0x17640ab82b70f4d))) (q (q (w 0xe0420c876f07a2 0xdc1e383ab0316 0xc5400c8282814b 0x6440f484290626) (w 0x3c608585d681cb 0x3c2052c5d1014a 0xbb420e8381078e 0x392052c5d1014a)) (q (w 0xdc28685f50b26 0x6b40bd40f78316 0xb240894101824a 0xf1c1d583ad0662) (w 0xac01a410784fa 0xe34128826505d2 0xb2416282490896 0x1fc4188402b861e)))) (q (q (q (w 0x10a421584690056 0x164c01ac4230866 0x3cc07681070bea 0x7d4063810101ae) (w 0x1e141f9840901ee 0x42a07bc1c5038e 0x9d2083c18b0cae 0xc3c0158203040a)) (q (w 0x80c10382ba8057 0xac18887f10227 0x10cc214842b08d2 0xcac085402b8846) (w 0x31c06b80ed0056 0xe8c08381f50202 0x71c3c2840901ee 0x1842083c0a5038a))) (q (q (w 0xf1c30b813b872a 0xf441c0873d0fa6 0xbb43e2841b083a 0x3c2052c0a5020e) (w 0x19c32f41078cae 0xf1404a80930206 0xa5422181af0fda 0x42c30b415582ae)) (q (w 0x44126810702aa 0xeaa083c6570356 0x63408380370616 0x7cc0f7818b0322) (w 0x3b40154037814a 0xe8c0fa8101018e 0x1e1420480f701ca 0x137a052c1c5038e)))))) (q (q (q (q (q (w 0xe63e2841b0072 0x63416b815509bd 0x2940f7818b0322 0x12fc264803905da) (w 0x1e1401b84d109aa 0xf1c3aa8538806f 0x1c9a01cc3810fa6 0x139400287ab006e)) (q (w 0x3040e486f2806f 0x1b9418384cd07d2 0x54209864b05da 0x16ac29585b1091e) (w 0x188a00ac5a50af2 0x29628685f50b26 0xb1413c87af0216 0xc4c18a80190586))) (q (q (w 0x4c409c81c503d6 0x174407840f78266 0x4740c6874281e3 0x4cc0ab8155035e) (w 0x25e04b8616820f 0x41c04b87930215 0x4dc00a80f101ee 0x25a07bc12f0272)) (q (w 0xe0439e87d30276 0x1f1420d841d07a2 0x5407880f705da 0x25e0978139026e) (w 0xe429a868f0a75 0x5400880f1012e 0xdc0978139026e 0x13ec00281ab09ca)))) (q (q (q (w 0x3b42cc40158016 0x4840e381c501e6 0xc4412081ef0202 0x96c1658355005a) (w 0x4e405685b0806f 0x16d41108037025e 0x15dc27a85a90a56 0xc6417c860a806f)) (q (w 0x184c30e84f708ae 0xbb412483030e7a 0x10742ed84e107a2 0xeac1c082cb0832) (w 0x25e3c2827d078e 0x3cc07680430b31 0x40401681c7038a 0x73c12d866503de))) (q (q (w 0xb62e784fd0bb6 0x166c2fe851501c9 0xccc28e40e5832a 0x31c06b80ed0056) (w 0x1e1407281f50202 0xff2015c1c5038e 0x16c3f440e58596 0x10741e883810fa6)) (q (w 0x1e1401a405b8836 0x166c0c6819103e6 0x65401d85150bfa 0x16c176802b03de) (w 0x5d40d740358812 0x7bc01a8103024a 0xb402d82ed0056 0xae01b8409012e))))) (q (q (q (q (w 0xbb41fc820f0621 0x106420e853b07a2 0x18dc29f80390756 0xae01b802b0a5e) (w 0xb62ed80ad0bad 0x166c2fe85150fb9 0xb2c01ac2c504f2 0x7ac18983150032)) (q (w 0x6401a4039838a 0x6540c68313062a 0xd7c0b1403583da 0x1b9423182ad0476) (w 0x127c27084310602 0x17fc2fe85150c32 0xd6c14886c48077 0x10c413c8463042e))) (q (q (w 0xc4428685930e4a 0x96c0568043022a 0x4e4097803b0596 0xbb409981370262) (w 0xec0a787468077 0xe401a81f10182 0x4bc016805b05da 0x2c429d402d8272)) (q (w 0x440158139005a 0x2c00a81ab006e 0x2e00284fb09ca 0x6c400ac1cb0a35) (w 0x6140a680b50112 0x1400681a700de 0x62c34f402b8016 0x1bc00a802d83de)))) (q (q (q (w 0xbc4177844a802b 0x16dc21480390032 0x1464300859f0bba 0x4c40e281eb0396) (w 0xb2c13040358266 0x16dc2d882f307ee 0x11a01bc5a50b6a 0x108c073812308a6)) (q (w 0xffc1ee83db06a2 0x1fc16583bb07fa 0x15fc2ed81bd0bae 0x29201dc5cf09fa) (w 0xc4413b8279076e 0xb2c02183dd07b6 0x1e3420883810f32 0xee097803b05e6))) (q (q (w 0xc440f682770cf9 0x85a021c12f0626 0x660f6819d0032 0xd401b803b0a35) (w 0x5409c81310266 0x13ec00684e50056 0xffa00ac00b000a 0x7a41428281005e)) (q (w 0xae16583130622 0xe041fc813506ad 0xbbc20d841d07a2 0xb2c01582ed05e2) (w 0x12c03580728057 0x1e1434184cd0b5e 0x69c1f9873f0356 0x123a017c57900de)))))))) (q (q (q (q (q (q (q (w 0x4e409b85b10042 0x1bc2bc802f025e 0xbe0d383f30e7e 0x137422186810c2d) (w 0x12c1cd40358bae 0x1cfc2c084d10baa 0x59a01bc1a707e6 0xdc22186530d02)) (q (w 0x22402a81b1006a 0x1e1434187d1016a 0x69c0c2814d0356 0xa6401a403780de) (w 0x6140a684910392 0xd609c806f034e 0x1cfc2c080210925 0x126201dc1a707e6))) (q (q (w 0xfcc39f85910042 0x9dc36b4021834e 0x11e1ca808d083a 0x254049803f0cbd) (w 0x42412981b506ea 0x7140f580470042 0x4bc0d38185029a 0x124409981370262)) (q (w 0x4bc09b80350076 0x6140a6802f006e 0xaa010c06f034e 0xc4a015c1c7038a) (w 0xf4417683fd03d2 0x16c41ca8419083a 0x16d42d782cb0056 0x16942bb84f50b52)))) (q (q (q (w 0x9c05380828057 0x1b5437280c7093e 0x16742708263083a 0xe04198859b0bfe) (w 0xb0c16582c9058a 0x1bc20483ab078e 0x17dc042860e804f 0xd60378683005f)) (q (w 0x2d4035809b08f1 0x136c2f9806f0012 0x106419d8084806f 0x9c01a8037072a) (w 0x1a0c01681c70056 0x1eea013c06f0f0a 0x106c18b821707a2 0xbbc0f381ed033a))) (q (q (w 0x10c04f82ed05e2 0x16a42da85b10596 0x4bc2d2857709ea 0x7ac105402b8272) (w 0x10643878184806b 0x1f4c3d68381029a 0x175c1658035005e 0xd609c806f0c32)) (q (w 0x2a42ed87d30c25 0x11c176841d0702 0x4bc0f581e70072 0xbc41778018806f) (w 0x142416580430152 0x184c2ea858f0be2 0x1f3a00cc037025e 0x2cc00c40398212))))) (q (q (q (q (w 0xd43c980370072 0x1bc013812f0056 0x139400580150042 0x2e00284fb001a) (w 0x5630a82f30ba9 0x10fa00cc1ab03bd 0x3ec0d08527084a 0x36c0b4804902ea)) (q (w 0x6cc092803d007e 0x1812010c1090f5a 0x640024027827e 0xe643f040198016) (w 0x212015c657082a 0x1eac010877b0cae 0x139403b81ef0316 0xb2010c3f30386))) (q (q (w 0x70c010802d80de 0x183c3e985d68043 0xd619c83810216 0xdd430b83190c89) (w 0x1eb4129814d02ae 0x183c2eb853b0212 0xee0df852e806f 0x14da013c0270a71)) (q (w 0x1f4c24183310cba 0x2d402e869b004e 0x6cc0d7808901b6 0xec08f803d007e) (w 0xedc3b8835104ee 0x1eac01a8037076a 0x185a01ac12f0386 0x14ec02782f90876)))) (q (q (q (w 0x62c08e8742806f 0xcc0ab802b035e 0xdc18c874f0c2e 0x4410685d70a76) (w 0x4609c81c30356 0xd4008820d0b61 0x1c8c09981310272 0x13940e184fb0042)) (q (w 0x184c12d85388023 0x11840a9831e8043 0x8cc04a84270cbe 0x36c02483750406) (w 0x94c24187690366 0x9dc01081090f5a 0x4bc1da83b706a2 0x1d0a010c1330262))) (q (q (w 0xf2a015c1570e8a 0x1dea01ac3c900ae 0x70c01083810fa6 0xa840a783e08043) (w 0x9ac1fe802b0f5a 0x176c0e785d50596 0x4bc29785cf09fa 0xdca01bc1330262)) (q (w 0x53c17882e108de 0x4243d6826b0366 0x16a429585af0b6a 0x70c01b802109ea) (w 0x4c409c812f0812 0x1a3430b40218266 0xac0a6837507a2 0x4243d6825307fa)))))) (q (q (q (q (q (w 0x175c29d82cb032a 0x8430c85b10c1e 0x1872010c1390386 0x96c0b1804f0646) (w 0x1c5c18b40378632 0x10e31b853f0077 0x96c2ed80370b69 0xcc1a882770086)) (q (w 0x6ac1ca8767011a 0xc8c1214037825e 0xf4430b80350632 0xb2c0ca83fd0056) (w 0xdc30c85b10a76 0x4e40e181ab0042 0x62414a870c8043 0x195419183470c3a))) (q (q (w 0xea015c3190f26 0xac2ed40358596 0xcc1a88277006a 0x1dec1ca8767011a) (w 0x1bc01c802f025e 0x4e40e181ab0042 0x6400884e509f6 0x8600680050016)) (q (w 0x70c0f7802d0471 0x2c00c80110042 0x1092002c005001a 0x1423f400b812a) (w 0x360098086800b 0xbaa008c3f10ccd 0x3e4222806d0532 0x8ac119822d007a)))) (q (q (q (w 0x661298141070a 0x65c1eb81190115 0x1cf434a82eb0f5a 0x2a010c29502ae) (w 0x1c041d3400b8126 0x94c0a080190456 0x1c1c3a0873c8033 0x9e413d84448057)) (q (w 0x9d4172803d007e 0xbe3be8274805b 0xb1403380650d32 0xa5438382c10592) (w 0x1a4216863c806b 0xbac00d822d008a 0xbbc17887130e2a 0xde14a825309e6))) (q (q (w 0x6ca002c00509dd 0x1dec13481090122 0xe60e181d90c5a 0xee0ec80cf03f5) (w 0x179c2f187f30b75 0xf62d385e50a62 0x10e3a884590b69 0xbfc0fd86cb0071)) (q (w 0xe62728005019e 0x17642ea81c30f69 0x33c29781fb0a96 0x13940028039008f) (w 0x181201cc0050076 0x19ba01dc5af0e0e 0x94c2a985050042 0x80c08a8707006e))))) (q (q (q (q (w 0xb2c38a8713003e 0x14ac1d885ac8043 0xb2c01d80210a92 0x49409781868043) (w 0xde408480f30c2e 0x14f430485b30c22 0xb2c1ff80210ab2 0x174a010c4fb0086)) (q (w 0x13ec2ec85d50fe6 0x8601085a50a5e 0x179c2f183b10a99 0x11ec010c0210a62) (w 0x1dc01c818b0352 0xde272800503ca 0x16bc01383510055 0x4242a440278aaa))) (q (q (w 0x4bc09280270fe6 0x3cc06784fb03fe 0x94c2974027808e 0x14e4084831b06ea) (w 0x9c015c5250a56 0x33c2558124804f 0x14f4308810901e6 0x9e01380398ab2)) (q (w 0x70c0e686a109b1 0x182430681570f5a 0xee2a985370c0a 0x1e3426d81c30d41) (w 0x18541e9804705ee 0xf12021c5550c26 0x55c0da837505c6 0x1cb41e040498212)))) (q (q (q (w 0xfd4179809906ea 0x157411a8253031e 0x1242a484eb0ab6 0xcbc3bc823d0406) (w 0x3cc18d834101fe 0xe40158043008e 0x1dc01d80270042 0x8c401a402783ca)) (q (w 0x175428485f10b86 0x1c6437e402b8b5e 0x3cc35d802a806b 0xcfc118852c8073) (w 0xe429585390636 0x13cc14a85c08073 0x183426c82fd0ba6 0xe42d686050077))) (q (q (w 0x16cc09f85c68073 0xd4401c853d0c12 0xd627280d3006a 0xae29c802b0c09) (w 0x22417380990f21 0x494038801d01b2 0x3cc06781ff025e 0x3cc3bc86b70cee)) (q (w 0x16943f985b8803b 0x1de411e801d0087 0x1fd200ec32f01e6 0xf04207814d0386) (w 0x150426183d305fa 0xd418d801d0a7e 0x9c35b802b0072 0x762728005006e))))))) (q (q (q (q (q (w 0xac00e803b0b59 0x139401b80270d6e 0x12ac038401d800a 0x94c1748089019e) (w 0x137c07982fd0bb2 0x18242d986110c3e 0x9c35b801d0a7a 0x7601b84e5000a)) (q (w 0x9e0eb80310dfd 0x17241ba80ef0209 0x80c18d87f304a6 0x16da018c0f30ef2) (w 0xc42d185b50102 0x5640bf8779003e 0xd04197817b02a2 0xac021831b01e6))) (q (q (w 0xdc00e818b0352 0x743c4800509ca 0xb2c2e0401f800a 0x7c305860d0d26) (w 0x740c581a9006e 0x1dcc2ec401f800a 0x137c17e87c30112 0x3cc0bd814d004e)) (q (w 0x16cc2fd86110c3e 0x8400f853d0c12 0x1dc00e818b0352 0xdc272800503ca) (w 0xc9200ec4e5007a 0x6a420d80ab00b2 0x7e06782ff03ba 0x55c3e98673035d)))) (q (q (q (w 0x22400f84c50212 0x13cc17582ed05ea 0x139400284fb052a 0x3ac3a1402184a6) (w 0xbfc372818b048e 0x6d40448761003e 0x16ac2bc810902ae 0x7419480210a92)) (q (w 0x8627280050ef6 0xbb4044801f0985 0x1a7427982eb0a2e 0x84292852b04a6) (w 0x6d200fc0050ef6 0x4240ab87a70e0a 0x33c023854b0316 0x9e002877b0043))) (q (q (w 0x7c29784e5003e 0x1fb40338424803f 0x954049861308be 0x1a5417383d3063a) (w 0x163c14a873d009e 0x5427d81570a12 0x155429c85af0c2a 0xe4c22d8440802b)) (q (w 0x6bc08c817103aa 0x4240ab87d30e7a 0x1464300855d0032 0x13cc34a82f505e2) (w 0xae14a84e504a6 0xf4c0e186850b69 0x4240ab873d035e 0x13ec01585490b6e))))) (q (q (w 0x139400281e5019e 0x94c34e86948057 0x54015852b0a82 0x7c00e833d0652) (w 0x14bc2728027002b 0x11ec0024015802a 0x10842e4401f802a 0x13cc14a85cb0f8e)) (w 0x9e0e181d70ed6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,12886327449),(3,1089998115900416135),(4,1867911),(5,122407096840672632358789126),(6,125357346193591),(7,1867915),(8,1139543212648333538),(9,1867923),(10,599233708037580055077811282017),(11,15302000656),(12,1416195009664061645839015303643715272241357074857808224290),(13,48384350740487),(14,8929278100444280111257),(15,626470808524385081460058382433),(16,329432215013310763632985623759516433047599),(17,101167352135815),(18,1044962122311057582),(19,2810156624408926142004581403537085437236174927),(22,16617317568851476124324208414694957090),(23,29319808833941624739938374),(25,1062978719843827886),(38,1966192),(66,1925348),(80,100616052621465),(81,87971467542667),(87,16980082867),(94,76471494899629468118876192),(95,684626314707345437),(102,15571148995),(104,106113208074385),(111,873790146729820294),(112,139104932995265),(113,16174817455),(114,544999333096513592),(116,195),(137,5906292803),(148,15302262959),(149,11812593707),(150,15302410415),(158,436884902009765905),(160,508960089509019718),(165,8855306451275415290000),(178,133053122240658),(181,112434676557185976996888658),(205,463924643528040486),(267,14942313105852063088706),(268,9335142504913780211913),(271,76171477306280015973630128),(287,1116976276981907488),(290,75264524642109965886406809),(308,15302098972),(310,1135039612953886896),(311,1139544862251368636),(319,139104396075236),(334,2515266406971510306941989988876316),(365,563013732679901276),(366,16174817326),(383,139101174431901),(399,194621209362531),(403,16242229475),(404,16242262243),(430,1135039063265132714),(436,7084252339176946802713),(437,1117024664487215270),(445,4243233072696968011855),(451,170159296362377244315313933044409096552454),(456,563003285842821152),(464,1867951),(466,36574175444400737622622240),(471,544988887400054809),(479,522480785270988887),(486,16912711773),(487,133605830836370),(490,544998782736703544),(501,1139547061408858300),(503,138555110088882),(504,1867947),(527,14351864145614343323654),(528,563016481593065532),(546,2028466291749516060052333485178886),(547,1085473625417711761),(550,3285347),(563,6899911046516069187731),(568,138555110080629),(571,129207784259722),(573,16980123835),(574,134156727894228),(575,96),(577,3948067152569081397327),(582,869298094457725081),(589,563012083009683516),(594,1245208),(601,16644243545),(608,1867955),(613,292766415130460189),(626,1425454),(631,1572928),(633,481935743771099215),(635,129758144512204),(637,86),(639,80273610948698),(641,80273610948704),(645,9298244509318241714380),(647,103366643826845),(653,2064508),(694,1035933472713662528),(714,544999332492271641),(716,2271889873848535090615370251567138),(790,1523770),(791,1044962122311065775),(793,9298028310144627245212),(794,16980418780),(797,1121496924475826326),(798,14315123807345938333762),(800,16980418748),(801,1884262),(810,9150670557827942875312),(811,16711983288),(813,544997683828563985),(816,544999333096259609),(817,463924642386993199),(818,544971292731113504),(820,76472675203001665288863776),(831,14351864154961266040838),(835,544999332425170969),(840,544997684567400496),(841,563016481593032760),(842,563003285842837578),(843,517964540790104090),(846,100063276326966),(848,869298094524833945),(850,563003285842771994),(851,1099011914909311159),(855,121502545149984),(858,563003285842886688),(862,436899747295928345),(863,1121530462130856089),(865,139100838912154),(866,463919145969926223),(867,1044962122311205058),(868,4280162584141565976599),(869,16980418716),(870,508960090381549647),(873,4612194978517702344783),(878,1121528814205984976),(879,102816283967627),(880,436884901674221593),(884,14351864145614947368966),(885,16617195862012337906097615703833329682),(886,112434676561689027271131220),(888,136905572950073),(895,1089974476467519658),(899,4243215057748501389391),(901,101167352135833),(902,98414009008210),(903,134702590533720),(905,517963990832963606),(906,517963990832963654),(915,1490998),(916,563016481593114706),(917,16242212978),(920,873796744135131270),(922,684600475714592801),(926,4280162589091381600311),(927,15369437304),(934,522480785875066930),(940,16309330146),(941,103366643761291),(942,127008760971398),(943,15302320278),(948,481935193277063238),(949,138548934877277),(954,8892357580805304238225),(955,1139544861982597307),(957,1917034),(967,1925349),(969,16175112368),(970,1135033558256771143),(972,2031736),(973,63228361768982),(974,15436472422),(976,9298276039463032807607),(977,227),(978,1040432681274720431),(979,517946396499173398),(981,78),(982,481918149437308975),(985,9187564043226314096814),(988,869298093920878737),(991,544988886527975456),(992,87971467542675),(998,139101174210617),(1001,3984978655114472939567),(1020,1982578),(1022,508960090113040416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2067472,get4 s2067472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2067472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x9437f833707e1 0xac01387aa8057 0x75c0154027867a 0x7c013877a8063) (w 0x14194801d002a 0x175c12285da804f 0x1dac0e1849b0842 0xc401585dd0b02)) (q (w 0x7c3bd8027000a 0x5600e8329002a 0x1bb4005829105d5 0x9416583510036) (w 0x6430b80e10c3a 0x17e400280cf09f6 0x94c2ac85110b2e 0x11cc22f83290812))) (q (q (w 0x94c1ba831f089a 0x184427285590212 0xfc0054019867a 0x117c00c861f0d4a) (w 0xcf41298375063e 0x156408485110b2e 0x742ec84e50c22 0x1042005c0150b66)) (q (w 0x70c1168233070e 0x11ec015802d0c3e 0x13cc174808f0b8e 0x17e4272825305ea) (w 0xc426f86110a22 0x16cc00585d90652 0x2e00e8005002a 0x1cf41f5840b0bd5)))) (q (q (q (w 0x134c35085bb0352 0x179c3e980910702 0x1eb40da80210386 0x142a6810902ae) (w 0x14c427285e50b4e 0x13ca00ac00b0bce 0x16ec23d8295079a 0xc42e685e70bca)) (q (w 0x1400585a7002a 0xf3a005c01d0652 0x39200ac4c10026 0x1e8c00a401987a2) (w 0xcdc146850a802b 0x1d6200ec223044a 0xfba00fc0150f46 0x7c00540218982))) (q (q (w 0x6bc0a6870a8017 0x70c3bd862d0212 0x3200fc1a303f6 0x33c00f400d81d2) (w 0x7e002800b09ca 0x32012c0d5088d 0x33c0a54027803a 0x743af402b8346)) (q (w 0x68c012806f08f6 0x9600f80050016 0x7ec0c281b901a1 0x68c067806f0056) (w 0x14005801f004a 0x1e8c19c8032800b 0x1e3c042400b810a 0x1e62002c005003f))))) (q (q (q (q (w 0x15c200cc26f0032 0x13fa012c4b9018a 0xae009800f0012 0xb625682d50b69) (w 0x1e62015c5d10055 0x38400681dd017a 0xbd4026863504d2 0xc5c189827d05da)) (q (w 0x129401584fb059a 0xc63d5811b000a 0x30c00bc497002d 0xce08d8005094a) (w 0x52427d800b0031 0x6940c5811b0066 0xc405b81dd03fa 0x6404e86c28033))) (q (q (w 0x30c240401983ba 0x9a2019c0bf0946 0x1b2c01ac4a50176 0xc408d80050032) (w 0xbfc365800c8033 0x3200cc4ef0032 0x52402640318cae 0xc60d28030806f)) (q (w 0x75c01b800b004d 0xe8c06581fb03fe 0xac35a851a804f 0xc408d80050966) (w 0xe616684b6806f 0x146c3d586d30099 0x784013803b8056 0x12cc01b80b703f6)))) (q (q (q (w 0x9e08d80050062 0x8634980210e55 0x2c28d8799003a 0x46c00284b30292) (w 0x12cc05b81fd0076 0x1fe2005c11b000a 0x843cc401d8d26 0x1425987930a36)) (q (w 0x2c0fb803b0236 0xc425980270316 0x2e01b811b000a 0x1e8c3cc87a10039) (w 0x2dc0fd818b0a36 0x129405d84d6803b 0x12cc00e81d7006a 0x46c002800b0062))) (q (q (w 0x2e00c84ef006e 0xffa00cc73f0981 0xb34267401d86a6 0x79400540218946) (w 0x9e3c986548017 0xafc38982310ba5 0xde1c18690806b 0x3c00980df0eb9)) (q (w 0xdaa004c0e90012 0xdc3ce400f81ea 0x9e10f80268027 0x7fc09780130ef5) (w 0xde1e9874c8027 0x13ec3cc82cb08fd 0x60c09381ba8077 0x122201fc4c1007b)))))) (q (q (q (q (q (w 0x31425340438186 0x5740e040478a86 0x67c3434049821e 0x13e2b685628097) (w 0x159a02ac7350acd 0x57423340578e26 0x16e14a82ea80b3 0x7e2032c0cd0d8d)) (q (w 0x3f42cc403f807e 0x1a622282ba80cf 0x814104836f0b1d 0x1b602a85cc80d7) (w 0x1d6a038c1db0a1d 0x15c2b240738222 0x1fe01a85a480af 0x11fa040c1d9015d))) (q (q (w 0xec18b40838016 0x1342f08017050e 0x20c272803f0286 0xee0fc81fb016e) (w 0xfe23f800b09c9 0xee0fc803b028a 0x179c2f583cd0841 0x57c041c00b0bd2)) (q (w 0x13940eb81c30102 0xdc3bd408581c6 0x64007835d0bde 0x130428d87f90f46) (w 0x139201bc15f029a 0x75c04280370106 0x57c01d81c3036e 0x198425240378102)))) (q (q (q (w 0x68c23f879908e2 0x2040af80370316 0xfcc0d28018806f 0xb6c2fb4019806e) (w 0x12409380270ef6 0x180c238805100b2 0x9e19d83350d4e 0x9c06f810d0dbd)) (q (w 0x60c0eb84d705fa 0x180c2c48023030a 0x1e9419d83390eee 0x7e2011c00b0a42) (w 0x2c2908023007a 0xc400c800d0bc2 0x9e0a287928047 0x17bc013801d0bed))) (q (q (w 0x2c16a84e50c5e 0xcdc2ff85e1096a 0x68c0c58031066a 0x7dc0dd400b8046) (w 0x2c01f812907e2 0x32005c0190046 0x340d184b30e1e 0x3200cc6410832)) (q (w 0x1b2c00ec12903ee 0x129200cc01903ba 0x68c02680170cb6 0x4a400681450286) (w 0x5e3cc80190672 0x6605b81a30c65 0x6401981e10f71 0x1b343d54019816e))))) (q (q (q (q (w 0x1e3c009402385aa 0x129424681a3003a 0x146c05b82f30046 0xb743d1804d001e) (w 0x1eaa007c4e50032 0x1292009c31504fa 0x4c2fb4019875e 0x640d1800d004e)) (q (w 0x1e64007851b05e6 0xac00584e5002e 0xfc018847f0236 0x3619780668017) (w 0x1532007c07700d9 0xb435a4013808e 0x12da00bc5a50b6e 0x1b1415e853700c6))) (q (q (w 0x12c40c985668033 0x176c02584b0803b 0x134a011c5b90ace 0xefc2de40278172) (w 0xccc19685cf0bf2 0xc616582ba805b 0x9b2019c0390bc5 0xbb43344037828a)) (q (w 0x67c16886688073 0xbbc178863c8077 0xfe03184a4807b 0xca2023c3230ff1) (w 0xeec0b240498776 0x1361f287f88097 0x1a028c3bb064d 0x11f43fc40078776)))) (q (q (q (w 0x19e1dd821880b3 0xb200ac0150ff1 0x314021402d8776 0x20606284a48087) (w 0x1a5a041c4ef08fe 0xe8400240858122 0x1c4c0ab854a810f 0xb342a6408b82fa)) (q (w 0x18c3e6808b0f4e 0x1294005847b0e4e 0x1f4389408b89f6 0x1e6a00ec7a7003a) (w 0x7202bc057018a 0x169a00ec4fb007e 0xb9c17280930dd6 0xa542ef85010582))) (q (q (w 0xb3416782c70b9a 0x15c17684fb094a 0x19a01fc08b094a 0x13cc012856f0eea) (w 0x158402a85630d9a 0xa5411480258ad6 0x10c02a85610ad6 0x1f042814055818a)) (q (w 0x1c1c2f180070146 0x1ec02a85cd0b4e 0x74393803f00ba 0x13ec25280b70026) (w 0x22c17683010606 0x1cc27985e4800f 0x12a009c5850e62 0x2d4029801300ea))))))) (q (q (q (q (q (q (w 0x1c405b80810b4e 0x3c14a81db013a 0xbb425280070116 0x94021400789f6) (w 0x15ac2b48229059a 0x3c14a80070ac2 0xbb427d84a50116 0x9a003c3030602)) (q (w 0xda42b4400f818a 0x3e00384a5001e 0x13ec01080630e25 0x2c39380bb09a2) (w 0x4e23f800f000e 0x11ec25380850961 0xbb400984a309f6 0x1292003c00f000e))) (q (q (w 0xcdc032400f800a 0xdec3bd40138446 0x763d5801f0056 0x17742ed81990d25) (w 0x1a4a010c0630e26 0xa5438983d30d92 0x9e0108726804b 0x7c02480130011)) (q (w 0x314357803a8013 0x17ca009c5a70b6a 0xcd42d584f70906 0x7e2e88339044a) (w 0x51c1c880c7092d 0xcdc1d9879304ee 0x146c2f084ef0672 0x314007403f8ba2)))) (q (q (q (w 0xcdc1d982770722 0x146c2f084ef0672 0x12d2007c03f0ba2 0x13bc0f980c5000a) (w 0xfe3c9812f0bc2 0x4bc0a3813d092d 0x1784277803f0f26 0xfc0e18640807f)) (q (w 0xcd402c400f801e 0x7a01fc2270676 0x2432185ab04fa 0x16fc00785f70bc2) (w 0x774183400f807e 0x89c11286410c6a 0x7402c400f801e 0x89c19d833509f6))) (q (q (w 0x1744007851b05e6 0x7613f800f8bc2 0x5200fc00f07e1 0x3c0964015801e) (w 0x460078010807f 0x1eca007c00f010d 0x82439440438f46 0x11ec2cf8015040e)) (q (w 0xd8401b80428093 0x5cc024859b01c2 0x4241ba403786da 0x1514104820509ca) (w 0x81409583748087 0x10c0a280498412 0x1b742cd4037806e 0x9dc02083810cca))))) (q (q (q (q (w 0x814101827500d6 0x122c01b855f06da 0x106024812f028e 0x142c186e10951) (w 0x8241028375023e 0xdc02084e50abe 0x1a542cf40058aee 0x11c2c1857f0022)) (q (w 0x142c78207040a 0x80401f40058012 0x44331851e8023 0x142c582090406) (w 0x81434a8582800b 0x80c0184011840e 0x5042c14031840e 0x164c10282030aee))) (q (q (w 0x1afc2544005800a 0x1429382c3059a 0x1a4018859b009a 0x15ec008859f0b06) (w 0x13c42c382150406 0x15fc10980030002 0xe06480a08003 0x18ea008c1130af5)) (q (w 0x166c254806f0e1a 0x82400882cb059a 0x15ec0028527040e 0x1bc2000c5830002) (w 0xf0c0be871307a2 0xff41eb800c800b 0x12cc35e400d87fe 0xbb4040823e8023)))) (q (q (q (w 0x12cc01084fa8063 0xc42b9800b0a7e 0x9425e40318976 0x15d2010c0210962) (w 0x15c00880790d26 0x84393800b094a 0xc4c00384fb0062 0x132a003c2ed0966)) (q (w 0x1c1c30340118172 0x862d885d70012 0xbac002867f0079 0x14dc2f685050c16) (w 0x1da424182330572 0xb2c27982530612 0x1600082950592 0x141200fc01f08ed))) (q (q (w 0x9606b80dd0336 0xf2018c0330b81 0x13cc2f685050dd2 0x94c00d805b052a) (w 0x18142e98715045a 0xba00dc0010b82 0xa54022801b0572 0x17042f1825300b6)) (q (w 0xc200dc6050ba6 0x6c01a80050006 0x2242f182f509b2 0x170414a84f300b6) (w 0x18142d685d304a6 0x16000829c8007 0x107a00dc001042d 0x401e402f8002)))))) (q (q (q (q (w 0x5f41de82bc8003 0xc60cc80630b2a 0x1a4c1ea82790009 0x67c1d783170f7e) (w 0x173c03b85db0966 0x129416684fa800b 0x45c006403388fe 0x67c1d281f503e2)) (q (w 0x8b402785e30c16 0x12006c7150e0e 0x152c2b3819f0022 0x9400685cd0bb6) (w 0x62002c4fb0012 0x18c002800b0d3a 0x13ec0198009006a 0x460098016800b))) (q (q (w 0xcc00585a70ac6 0x14aa009c00509f6 0x1400985b50062 0x178a002c4fb0066) (w 0x13c06285a70e0e 0xcc03680090e2a 0xc438985da8027 0x4c005872700c6)) (q (w 0x1601984fb000a 0xc4c0cf80390b95 0x16ec2dc85650d6a 0x1c4c03f40178b92) (w 0x32018c0330033 0x442d3400d804a 0x2438a804f001a 0x36019800b002e)))) (q (q (q (w 0xf4c003803b0bb9 0x8c2e685db0ace 0xcc0058017001a 0x14bc3838536800f) (w 0x18c018400d8a56 0x1c27d8009001a 0x11ec01340078066 0x1c27d80130016)) (q (w 0x1600a8033000a 0xcc3838009096d 0x1e25884ad095e 0x1e52002c0050949) (w 0x1ff435a8021003a 0x1c5438385e30006 0xe27d80330056 0x5ac18d801f0b5d))) (q (q (w 0x6c01784750052 0x8bc17782f10002 0xc4c35a805f00c2 0x16b414a87130e2a) (w 0xc27a85a50b4e 0xfcc019802d09f6 0x540048051000a 0x18c00c40018106)) (w 0x13ec0198009001a 0x1c00a80010016 0xf002a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2067472 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1659,(R (R Z3118 u123 123) u128 128),Z4151⟩,⟨Z612,Z2025,Z3896,Z612⟩,⟨Z1023,Z2374,(R Z3999 u112 112),Z1023⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2753,(R Z4084 u109 109),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z117 65),(R u98 Z1736 98),Z3318,Z4167⟩,⟨(R u79 Z656 79),(R u34 Z2134 34),Z3917,(R u79 Z656 79)⟩,⟨(R u7 Z1135 7),Z2513,Z4027,(R u7 Z1135 7)⟩,⟨Z1418,(R Z2805 u86 86),Z4102,Z1418⟩⟩,⟨⟨(R u7 Z362 7),(R u34 Z1811 34),Z3602,(R u7 Z362 7)⟩,⟨Z793,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3942,Z793⟩,⟨Z1202,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4049,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4118 u107 107),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z521,(R u34 Z1917 34),Z3774,Z521⟩,⟨(R u82 (R u65 Z862 65) 82),Z2285,Z3959,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1280,Z2678,Z4066,Z1280⟩,⟨(R (R Z1551 u86 86) u90 90),Z2990,(R Z4134 u112 112),(R (R Z1551 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1669 1) 34),Z3177,Z4155⟩,⟨Z618,Z2053,Z3903,Z618⟩,⟨Z1038,Z2446,Z4007,Z1038⟩,⟨(R (R Z1393 u95 95) u123 123),Z2767,Z4090,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R u98 (R Z1745 u66 66) 98),Z3328,Z194⟩,⟨Z718,(R u98 Z2154 98),Z3926,Z718⟩,⟨(R (R Z1177 u95 95) u119 119),Z2539,Z4037,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4106 u103 103),Z1439⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1836 98),Z3639,(R u1 Z423 1)⟩,⟨(R u79 Z804 79),Z2228,Z3947,(R u79 Z804 79)⟩,⟨Z1228,(R (R Z2641 u119 119) u123 123),(R Z4053 u103 103),Z1228⟩,⟨Z1503,(R (R Z2959 u123 123) u125 125),(R Z4122 u107 107),Z1503⟩⟩,⟨⟨(R Z533 u15 15),(R u98 Z1937 98),Z3813,(R Z533 u15 15)⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3984,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R u18 Z1290 18),(R Z2697 u84 84),(R Z4070 u112 112),(R u18 Z1290 18)⟩,⟨Z1618,Z3003,(R Z4139 u112 112),Z1618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1695 65) 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z4159⟩,⟨Z628,Z2065,(R Z3907 u107 107),Z628⟩,⟨Z1069,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4011,Z1069⟩,⟨Z1399,Z2778,Z4094,Z1399⟩⟩,⟨⟨(R u65 Z237 65),Z1763,Z3488,(R u65 Z237 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z2161 98),(R Z3930 u109 109),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1184,(R u34 (R u18 Z2560 18) 34),(R Z4041 u112 112),Z1184⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z2898,(R Z4110 u103 103),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z443 65),Z1854,Z3670,(R u65 Z443 65)⟩,⟨(R u79 Z811 79),Z2233,(R Z3951 u109 109),(R u79 Z811 79)⟩,⟨Z1239,Z2647,Z4058,Z1239⟩,⟨Z1515,Z2965,(R Z4126 u109 109),Z1515⟩⟩,⟨⟨Z546,(R u7 Z1962 7),Z3823,Z546⟩,⟨Z934,Z2331,Z3989,Z934⟩,⟨(R u18 Z1306 18),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4075,(R u18 Z1306 18)⟩,⟨(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z3017 u90 90),Z4143,(R (R (R Z1629 u31 31) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1730 98),(R (R Z3225 u125 125) u128 128),Z4163⟩,⟨(R u79 Z645 79),Z2083,Z3913,(R u79 Z645 79)⟩,⟨(R u18 Z1094 18),Z2488,Z4015,(R u18 Z1094 18)⟩,⟨Z1404,Z2787,Z4098,Z1404⟩⟩,⟨⟨Z288,(R (R Z1794 u103 103) u107 107),Z3495,Z288⟩,⟨Z789,Z2179,Z3936,Z789⟩,⟨Z1191,(R u98 (R u82 Z2586 82) 98),Z4045,Z1191⟩,⟨Z1479,(R (R Z2910 u119 119) u128 128),(R (R Z4114 u107 107) u109 109),Z1479⟩⟩,⟨⟨Z498,Z1877,Z3756,Z498⟩,⟨(R u18 (R u1 Z836 1) 18),Z2269,Z3955,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1251,Z2665,Z4062,Z1251⟩,⟨Z1530,Z2972,(R Z4130 u109 109),Z1530⟩⟩,⟨⟨Z571,Z2013,Z3854,Z571⟩,⟨(R Z964 u84 84),Z2341,(R Z3995 u107 107),(R Z964 u84 84)⟩,⟨Z1349,(R (R Z2747 u119 119) u125 125),(R Z4080 u103 103),Z1349⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4147,(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),Z4152⟩,⟨Z613,Z2026,Z3899,Z613⟩,⟨Z1025,Z2375,(R Z4000 u112 112),Z1025⟩,⟨(R (R Z1389 u95 95) u123 123),Z2755,(R Z4085 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1737 98),Z3321,(R u65 Z128 65)⟩,⟨(R u79 Z658 79),(R u34 Z2137 34),Z3918,(R u79 Z658 79)⟩,⟨(R u7 Z1141 7),Z2525,Z4030,(R u7 Z1141 7)⟩,⟨Z1426,Z2859,(R (R Z4103 u103 103) u107 107),Z1426⟩⟩,⟨⟨(R Z401 u71 71),(R u98 Z1826 98),Z3613,(R Z401 u71 71)⟩,⟨Z795,Z2223,Z3944,Z795⟩,⟨Z1216,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4050,Z1216⟩,⟨Z1500,(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4119 u107 107),Z1500⟩⟩,⟨⟨Z522,(R u34 Z1922 34),Z3794,Z522⟩,⟨(R u82 (R u65 Z864 65) 82),Z2294,Z3960,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1282 u90 90),Z2679,(R Z4067 u103 103),(R Z1282 u90 90)⟩,⟨(R (R Z1552 u86 86) u90 90),Z2991,(R Z4135 u112 112),(R (R Z1552 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1689 65) 98),Z3195,Z4156⟩,⟨Z624,Z2056,Z3904,Z624⟩,⟨Z1039,Z2448,Z4008,Z1039⟩,⟨Z1394,Z2768,Z4091,Z1394⟩⟩,⟨⟨(R u1 Z199 1),Z1746,Z3375,(R u1 Z199 1)⟩,⟨Z720,(R u98 Z2157 98),Z3927,Z720⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2541,(R Z4038 u103 103),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1447,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4107 u103 103),Z1447⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1837 98),Z3641,(R u1 Z424 1)⟩,⟨(R u79 Z806 79),Z2229,Z3948,(R u79 Z806 79)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2642 u119 119) u123 123),(R Z4055 u109 109),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1504,(R (R Z2960 u123 123) u125 125),(R Z4123 u107 107),Z1504⟩⟩,⟨⟨(R u79 Z539 79),(R u98 Z1942 98),Z3814,(R u79 Z539 79)⟩,⟨Z917,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3985,Z917⟩,⟨(R u18 Z1297 18),(R Z2699 u84 84),Z4072,(R u18 Z1297 18)⟩,⟨Z1620,(R Z3013 u90 90),(R Z4140 u112 112),Z1620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 Z1714 34),Z3220,Z4160⟩,⟨Z637,Z2070,(R Z3908 u109 109),Z637⟩,⟨(R Z1070 u86 86),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4012,(R Z1070 u86 86)⟩,⟨Z1400,Z2779,Z4095,Z1400⟩⟩,⟨⟨(R u65 Z239 65),Z1764,Z3489,(R u65 Z239 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z2163 98),(R Z3931 u112 112),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1187,(R u34 (R u18 Z2561 18) 34),Z4042,Z1187⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2906 u119 119) u128 128),(R Z4111 u103 103),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z446 65),Z1866,Z3697,(R u65 Z446 65)⟩,⟨Z815,Z2240,(R Z3952 u112 112),Z815⟩,⟨Z1242,Z2652,Z4059,Z1242⟩,⟨Z1516,Z2966,(R Z4127 u109 109),Z1516⟩⟩,⟨⟨(R u79 Z550 79),(R u7 Z1965 7),Z3847,(R u79 Z550 79)⟩,⟨Z935,Z2332,Z3992,Z935⟩,⟨Z1341,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4077,Z1341⟩,⟨(R (R (R Z1630 u31 31) u64 64) u160 160),Z3071,Z4144,(R (R (R Z1630 u31 31) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u98 Z1731 98),(R (R Z3226 u125 125) u128 128),Z4164⟩,⟨(R u79 Z646 79),Z2088,Z3914,(R u79 Z646 79)⟩,⟨Z1129,Z2499,Z4016,Z1129⟩,⟨Z1407,Z2793,Z4099,Z1407⟩⟩,⟨⟨(R u7 Z310 7),Z1799,Z3496,(R u7 Z310 7)⟩,⟨Z790,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3938,Z790⟩,⟨Z1192,(R u98 (R u82 Z2587 82) 98),Z4046,Z1192⟩,⟨(R (R Z1495 u95 95) u125 125),Z2912,(R (R Z4115 u107 107) u112 112),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z1900 u103 103) u109 109),Z3769,(R (R Z510 u66 66) u90 90)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2270 u107 107) u112 112),Z3956,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1260,Z2670,Z4063,Z1260⟩,⟨Z1536,Z2977,(R Z4131 u109 109),Z1536⟩⟩,⟨⟨Z572,Z2016,Z3866,Z572⟩,⟨(R u18 Z972 18),Z2343,(R Z3996 u107 107),(R u18 Z972 18)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2748 u119 119) u125 125),(R Z4081 u107 107),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4148,(R (R Z1655 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1666 1) 34),(R (R Z3120 u123 123) u128 128),Z4153⟩,⟨Z614,Z2028,Z3900,Z614⟩,⟨Z1027,(R (R Z2376 u109 109) u112 112),Z4005,Z1027⟩,⟨(R (R Z1390 u95 95) u123 123),Z2756,(R Z4086 u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1740 98),Z3325,(R u65 Z130 65)⟩,⟨(R Z694 u142 142),(R u98 Z2145 98),Z3921,(R Z694 u142 142)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2537,Z4034,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1427,Z2878,(R (R Z4104 u103 103) u109 109),Z1427⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1827 98),Z3632,(R u1 Z417 1)⟩,⟨Z796,Z2224,Z3945,Z796⟩,⟨Z1217,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4051,Z1217⟩,⟨Z1501,(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4120 u107 107),Z1501⟩⟩,⟨⟨Z528,(R Z1929 u166 166),Z3799,Z528⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3982,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1285 u90 90),Z2681,(R Z4068 u107 107),(R Z1285 u90 90)⟩,⟨Z1606,Z2992,(R Z4136 u112 112),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1692 65) 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4157⟩,⟨Z626,(R (R Z2059 u103 103) u112 112),Z3905,Z626⟩,⟨Z1063,Z2450,Z4009,Z1063⟩,⟨Z1395,Z2775,Z4092,Z1395⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1751,Z3422,(R u7 (R u1 Z205 1) 7)⟩,⟨Z721,(R u98 Z2158 98),(R Z3928 u103 103),Z721⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R Z4039 u107 107),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1452,(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4108 u103 103),Z1452⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1839 98),Z3642,(R u65 Z437 65)⟩,⟨(R u79 Z808 79),Z2230,(R Z3949 u103 103),(R u79 Z808 79)⟩,⟨Z1235,(R (R Z2645 u119 119) u123 123),(R Z4056 u112 112),Z1235⟩,⟨Z1510,(R (R Z2961 u123 123) u125 125),(R (R Z4124 u109 109) u112 112),Z1510⟩⟩,⟨⟨(R u79 Z543 79),(R u98 Z1943 98),Z3816,(R u79 Z543 79)⟩,⟨Z922,Z2329,Z3986,Z922⟩,⟨(R u18 Z1302 18),Z2700,Z4073,(R u18 Z1302 18)⟩,⟨Z1623,(R Z3015 u90 90),Z4141,Z1623⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 Z1715 34),Z3221,Z4161⟩,⟨Z638,Z2076,(R Z3909 u112 112),Z638⟩,⟨(R Z1072 u86 86),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4013,(R Z1072 u86 86)⟩,⟨Z1401,Z2781,Z4096,Z1401⟩⟩,⟨⟨(R Z268 u2 2),Z1765,Z3491,(R Z268 u2 2)⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z2172,Z3933,(R (R u79 (R Z771 u71 71) 79) u95 95)⟩,⟨Z1189,(R u98 (R u82 Z2577 82) 98),Z4043,Z1189⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2907 u119 119) u128 128),(R Z4112 u103 103),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z449 65),Z1867,Z3704,(R u65 Z449 65)⟩,⟨Z820,Z2242,Z3953,Z820⟩,⟨Z1247,Z2656,Z4060,Z1247⟩,⟨Z1526,Z2968,(R Z4128 u109 109),Z1526⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3848,(R u79 Z555 79)⟩,⟨Z961,Z2333,(R Z3993 u103 103),Z961⟩,⟨Z1343,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4078,Z1343⟩,⟨(R (R (R Z1631 u31 31) u64 64) u160 160),Z3086,Z4145,(R (R (R Z1631 u31 31) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u98 Z1732 98),(R (R Z3227 u125 125) u128 128),Z4165⟩,⟨(R u79 Z647 79),Z2089,Z3915,(R u79 Z647 79)⟩,⟨Z1130,Z2511,Z4019,Z1130⟩,⟨Z1412,(R Z2802 u86 86),Z4100,Z1412⟩⟩,⟨⟨(R u7 Z316 7),(R u34 Z1802 34),Z3560,(R u7 Z316 7)⟩,⟨Z791,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3939,Z791⟩,⟨Z1196,Z2594,Z4047,Z1196⟩,⟨(R (R Z1496 u95 95) u125 125),Z2922,(R Z4116 u107 107),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z512,Z1905,Z3771,Z512⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2271 u107 107) u112 112),Z3957,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1273,Z2671,Z4064,Z1273⟩,⟨Z1542,Z2978,(R Z4132 u109 109),Z1542⟩⟩,⟨⟨Z584,Z2019,Z3868,Z584⟩,⟨(R u18 Z983 18),Z2345,(R Z3997 u109 109),(R u18 Z983 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2750 u119 119) u125 125),(R Z4082 u107 107),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4149,(R (R Z1656 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1668 1) 34),(R (R Z3122 u123 123) u128 128),Z4154⟩,⟨Z616,Z2031,Z3902,Z616⟩,⟨Z1037,(R (R Z2377 u109 109) u112 112),Z4006,Z1037⟩,⟨(R (R Z1392 u95 95) u123 123),Z2761,Z4087,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z185,(R u98 Z1742 98),Z3327,Z185⟩,⟨Z704,(R u98 Z2151 98),Z3924,Z704⟩,⟨Z1156,Z2538,Z4036,Z1156⟩,⟨Z1430,(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R Z4105 u103 103) u112 112),Z1430⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1828 98),Z3635,(R u1 Z421 1)⟩,⟨Z797,Z2227,Z3946,Z797⟩,⟨Z1218,Z2624,Z4052,Z1218⟩,⟨Z1502,Z2947,(R Z4121 u107 107),Z1502⟩⟩,⟨⟨Z532,(R u98 Z1936 98),Z3800,Z532⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3983,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1286 u90 90),Z2690,(R Z4069 u109 109),(R Z1286 u90 90)⟩,⟨Z1617,Z2994,(R Z4138 u112 112),Z1617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 (R u65 Z1694 65) 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4158⟩,⟨Z627,Z2064,(R Z3906 u103 103),Z627⟩,⟨Z1064,Z2453,Z4010,Z1064⟩,⟨Z1398,Z2776,Z4093,Z1398⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1754,Z3445,(R u7 (R u1 Z207 1) 7)⟩,⟨Z723,(R u98 Z2160 98),(R Z3929 u107 107),Z723⟩,⟨Z1182,(R u34 (R u18 Z2557 18) 34),(R Z4040 u109 109),Z1182⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z2897,(R Z4109 u103 103),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z440 65),Z1852,Z3661,(R u65 Z440 65)⟩,⟨(R u79 Z809 79),Z2232,(R Z3950 u107 107),(R u79 Z809 79)⟩,⟨Z1236,(R (R Z2646 u119 119) u123 123),Z4057,Z1236⟩,⟨Z1513,(R (R Z2964 u123 123) u125 125),(R Z4125 u109 109),Z1513⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z1948 98),Z3817,(R u79 Z544 79)⟩,⟨Z926,Z2330,Z3988,Z926⟩,⟨(R u18 Z1303 18),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4074,(R u18 Z1303 18)⟩,⟨(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z3016 u90 90),Z4142,(R (R (R Z1628 u31 31) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 (R Z1729 u2 2) 34),(R (R Z3224 u125 125) u128 128),Z4162⟩,⟨(R Z639 u15 15),Z2077,Z3911,(R Z639 u15 15)⟩,⟨(R u18 Z1087 18),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4014,(R u18 Z1087 18)⟩,⟨Z1403,Z2782,Z4097,Z1403⟩⟩,⟨⟨Z275,Z1769,Z3493,Z275⟩,⟨Z777,Z2174,Z3934,Z777⟩,⟨Z1190,(R u98 (R u82 Z2583 82) 98),Z4044,Z1190⟩,⟨Z1478,(R (R Z2909 u119 119) u128 128),(R Z4113 u103 103),Z1478⟩⟩,⟨⟨(R u65 Z452 65),Z1875,Z3745,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2265,Z3954,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1248,Z2664,Z4061,Z1248⟩,⟨Z1529,Z2969,(R Z4129 u109 109),Z1529⟩⟩,⟨⟨Z565,Z2011,Z3849,Z565⟩,⟨Z963,Z2339,(R Z3994 u103 103),Z963⟩,⟨Z1344,Z2733,(R Z4079 u103 103),Z1344⟩,⟨Z1643,Z3087,Z4146,Z1643⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1735 98),Z3317,Z4166⟩,⟨Z652,(R (R Z2112 u107 107) u109 109),Z3916,Z652⟩,⟨(R u7 Z1132 7),Z2512,Z4020,(R u7 Z1132 7)⟩,⟨Z1413,(R Z2804 u86 86),Z4101,Z1413⟩⟩,⟨⟨(R u7 Z319 7),(R u34 Z1810 34),Z3586,(R u7 Z319 7)⟩,⟨Z792,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3941,Z792⟩,⟨Z1199,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4048,Z1199⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4117 u107 107),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z516,(R u34 Z1906 34),Z3773,Z516⟩,⟨(R u82 (R u65 Z859 65) 82),Z2281,Z3958,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1274,Z2673,Z4065,Z1274⟩,⟨(R (R Z1548 u86 86) u90 90),Z2989,(R Z4133 u112 112),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨Z593,Z2020,Z3895,Z593⟩,⟨(R u18 Z985 18),Z2354,(R Z3998 u109 109),(R u18 Z985 18)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2752 u119 119) u125 125),(R Z4083 u109 109),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R (R Z3096 u59 59) u64 64) u188 188),Z4150,(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
